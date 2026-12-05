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

public import Papers.toc_v006a006.FastOr
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Threshold Filter `APXM(S, u)` via `FAST_OR` (Section 5.2)

This module formalizes the approximate comparison-threshold subroutine `APXM(S, u)` of Section 5.2
of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy Computation*, Theory of Computing 6(6),
2010, doi:10.4086/toc.2010.v006a006), built by wrapping `FAST_OR` (`FastOr.lean`) with comparison
queries `(u, i)` for `i ∈ S \ {u}` (and a single majority-filter round for small `|S|`).

## Main definitions

* `Papers.toc_v006a006.apxmTree`: deterministic PNCT `APXM(S, u)` returning a subset of
  `insert u S` approximating `{i ∈ S | y u ≤ y i}`.

## Main results

* `Papers.toc_v006a006.exists_apxm_params`: existence of `ε`-dependent constants giving
  `logStar (1/ε) |S| + 1` rounds, `O_ε(|S|)` comparisons, per-element retention failure
  `≤ 1 / 40000`, and size-overshoot probability `≤ 1 / 100` against any clairvoyant adversary.
* `Papers.toc_v006a006.apxmTree_bad_le`: combined clairvoyant failure bound `≤ 1 / 90`.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### Simultaneous Query and Output Remapping for Parallel Decision Trees -/

/-- Simultaneously remap queries via `fq` and leaf outputs via `fo`. -/
private def mapTree {ι κ α β : Type*} (fq : ι → κ) (fo : α → β) :
    ParallelDecisionTree ι α → ParallelDecisionTree κ β
  | .leaf a => .leaf (fo a)
  | .node m qs ch => .node m (fq ∘ qs) (fun ans => mapTree fq fo (ch ans))

private theorem rounds_mapTree {ι κ α β : Type*} (fq : ι → κ) (fo : α → β)
    (t : ParallelDecisionTree ι α) :
    (mapTree fq fo t).rounds = t.rounds := by
  induction t with
  | leaf _ => simp [mapTree]
  | node m qs ch ih =>
    simp [mapTree, ParallelDecisionTree.rounds_node, ih]

private theorem queries_mapTree {ι κ α β : Type*} (fq : ι → κ) (fo : α → β)
    (t : ParallelDecisionTree ι α) :
    (mapTree fq fo t).queries = t.queries := by
  induction t with
  | leaf _ => simp [mapTree]
  | node m qs ch ih =>
    simp [mapTree, ParallelDecisionTree.queries_node, ih]

/-- Bijection between noise sites of `t` and `mapTree fq fo t`. -/
private def siteMapTreeEquiv {ι κ α β : Type*} (fq : ι → κ) (fo : α → β) :
    (t : ParallelDecisionTree ι α) → t.Site ≃ (mapTree fq fo t).Site
  | .leaf _ => Equiv.refl Empty
  | .node _ _ ch =>
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun ans => siteMapTreeEquiv fq fo (ch ans))

private theorem evalWithNoise_mapTree {ι κ α β : Type*} (fq : ι → κ) (fo : α → β)
    (t : ParallelDecisionTree ι α) (x : κ → Bool) (η : (mapTree fq fo t).Site → Bool) :
    (mapTree fq fo t).evalWithNoise x η =
      fo (t.evalWithNoise (x ∘ fq) (η ∘ siteMapTreeEquiv fq fo t)) := by
  induction t with
  | leaf a =>
    dsimp only [mapTree] at η ⊢
    rw [ParallelDecisionTree.evalWithNoise_leaf, ParallelDecisionTree.evalWithNoise_leaf]
  | node m qs ch ih =>
    dsimp only [mapTree, siteMapTreeEquiv] at η ⊢
    rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_node]
    exact ih _ _

private theorem evalDist_mapTree {ι κ α β : Type*} (fq : ι → κ) (fo : α → β)
    (t : ParallelDecisionTree ι α) (x : κ → Bool) (μ : PMF ((mapTree fq fo t).Site → Bool)) :
    (mapTree fq fo t).evalDist x μ =
      (t.evalDist (x ∘ fq) (μ.map (fun η s => η (siteMapTreeEquiv fq fo t s)))).map fo := by
  rw [ParallelDecisionTree.evalDist_eq_map, ParallelDecisionTree.evalDist_eq_map,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext η
  exact evalWithNoise_mapTree fq fo t x η

/-! ### `APXM(S, u)` Definition and Clairvoyant Guarantees -/

/-- Approximate threshold filter `APXM(S, u)`: compares every `i ∈ S \ {u}` against `u` using
`fastOrTree` when `|S \ {u}| ≥ N₀` and a single majority-filter round with `K₀` repetitions
otherwise, outputting `insert u R`. -/
noncomputable def apxmTree (ε : ℝ) (C_or N₀ K₀ : ℕ) {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    ParallelDecisionTree (CompQuery n) (Finset (Fin n)) := by
  classical
  let S' := S.erase u
  let m := S'.card
  let e : Fin m ≃o S' := S'.orderIsoOfFin rfl
  let fq : Fin m → CompQuery n := fun idx =>
    ⟨(u, (e idx).1), fun h => (Finset.mem_erase.mp (e idx).2).1 h.symm⟩
  let fo : Finset (Fin m) → Finset (Fin n) := fun R =>
    insert u (R.image fun idx => (e idx).1)
  let r := logStar (1 / ε) (m : ℝ) - C_or
  let q := Nat.ceil (80 * iteratedLog (1 / ε) r (m : ℝ))
  let base : ParallelDecisionTree (Fin m) (Finset (Fin m)) :=
    if m < N₀ then majorityFilterRound (Finset.univ : Finset (Fin m)) K₀
    else fastOrTree m r q ε
  exact mapTree fq fo base

theorem apxmTree_subset {ε : ℝ} {C_or N₀ K₀ n : ℕ} (S : Finset (Fin n)) (u : Fin n)
    (x : CompQuery n → Bool) (η : (apxmTree ε C_or N₀ K₀ S u).Site → Bool) :
    (apxmTree ε C_or N₀ K₀ S u).evalWithNoise x η ⊆ insert u S := by
  classical
  revert η
  dsimp only [apxmTree]
  intro η
  rw [evalWithNoise_mapTree]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact Finset.mem_insert_self z S
  · rcases Finset.mem_image.mp hz' with ⟨idx, _, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ((S.erase u).orderIsoOfFin rfl idx).2)

/-- Existence of `ε`-dependent constants `(C_or, N₀, K₀, Q_apxm)` making `apxmTree` run in at most
`logStar (1/ε) |S| + 1` rounds and `Q_apxm * |S|` comparisons, with per-element retention failure
`≤ 1 / 40000` and size-overshoot probability `≤ 1 / 100` against any clairvoyant adversary. -/
theorem exists_apxm_params {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ C_or N₀ K₀ Q_apxm : ℕ, 0 < Q_apxm ∧
      ∀ (n : ℕ) (S : Finset (Fin n)) (u : Fin n),
        (apxmTree ε C_or N₀ K₀ S u).rounds ≤ logStar (1 / ε) (S.card : ℝ) + 1 ∧
        (apxmTree ε C_or N₀ K₀ S u).queries ≤ Q_apxm * S.card ∧
        ∀ {U : Type*} [LinearOrder U] {y : Fin n → U}, Function.Injective y →
          ∀ μ : PMF ((apxmTree ε C_or N₀ K₀ S u).Site → Bool), IsClairvoyantDist ε μ →
            (∀ target ∈ S, y u ≤ y target →
              ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
                |>.toOuterMeasure {R | target ∉ R}).toReal ≤ 1 / 40000) ∧
            ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
              |>.toOuterMeasure {R | (101 / 100 : ℝ) *
                ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}).toReal ≤
              1 / 100 := by
  classical
  obtain ⟨C_or, hCpos, hFast⟩ := theorem_3_1_fast_or hε0 hε16
  have hb_inv : 16 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hb_thr : Real.exp (1 / Real.exp 1) < 1 / ε := lt_trans exp_inv_exp_lt_two (by linarith)
  let Q_large : ℕ := Nat.ceil (80 * tower (1 / ε) C_or 1) + 1
  let N₀ : ℕ := max (Nat.ceil (tower (1 / ε) (C_or + 1) 1) + 1) Q_large
  have hN₀_pos : 0 < N₀ := by positivity
  let c : ℝ := 2 * Real.sqrt (ε * (1 - ε))
  have hc_lt1 : c < 1 := two_mul_sqrt_mul_one_sub_lt_one hε0.le (by linarith)
  have hc_nn : 0 ≤ c := by positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, (N₀ : ℝ) * c ^ K₀ ≤ 1 / 40000 := by
    have hpos : (0 : ℝ) < 1 / (40000 * (N₀ : ℝ)) := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hpos hc_lt1
    refine ⟨K, ?_⟩
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 40000 * (N₀ : ℝ))] at hK
    linarith
  let Q_apxm : ℕ := max Q_large K₀ + 1
  refine ⟨C_or, N₀, K₀, Q_apxm, by positivity, fun n S u => ?_⟩
  let S' := S.erase u
  let m := S'.card
  have hm_le_S : m ≤ S.card := Finset.card_erase_le
  let e : Fin m ≃o S' := S'.orderIsoOfFin rfl
  let fq : Fin m → CompQuery n := fun idx =>
    ⟨(u, (e idx).1), fun h => (Finset.mem_erase.mp (e idx).2).1 h.symm⟩
  let fo : Finset (Fin m) → Finset (Fin n) := fun R =>
    insert u (R.image fun idx => (e idx).1)
  let r := logStar (1 / ε) (m : ℝ) - C_or
  let q := Nat.ceil (80 * iteratedLog (1 / ε) r (m : ℝ))
  let base : ParallelDecisionTree (Fin m) (Finset (Fin m)) :=
    if m < N₀ then majorityFilterRound (Finset.univ : Finset (Fin m)) K₀
    else fastOrTree m r q ε
  have htree_eq : apxmTree ε C_or N₀ K₀ S u = mapTree fq fo base := rfl
  by_cases hsmall : m < N₀
  · -- Small regime: 1-round `majorityFilterRound`
    have hbase : base = majorityFilterRound (Finset.univ : Finset (Fin m)) K₀ :=
      ite_eq_left hsmall
    have hrounds : (apxmTree ε C_or N₀ K₀ S u).rounds ≤ logStar (1 / ε) (S.card : ℝ) + 1 := by
      rw [htree_eq, rounds_mapTree, hbase, rounds_majorityFilterRound]
      omega
    have hqueries : (apxmTree ε C_or N₀ K₀ S u).queries ≤ Q_apxm * S.card := by
      rw [htree_eq, queries_mapTree, hbase, queries_majorityFilterRound,
        Finset.card_univ, Fintype.card_fin]
      calc m * K₀ ≤ S.card * K₀ := Nat.mul_le_mul_right K₀ hm_le_S
        _ = K₀ * S.card := mul_comm _ _
        _ ≤ Q_apxm * S.card := Nat.mul_le_mul_right S.card (by omega)
    refine ⟨hrounds, hqueries, ?_⟩
    intro U _ y hy μ hμ
    let eSite := siteMapTreeEquiv fq fo base
    let μ₀ : PMF (base.Site → Bool) := μ.map (fun η s => η (eSite s))
    have hμ₀ : IsClairvoyantDist ε μ₀ := hμ.map_restrict eSite.toEmbedding
    have hdist : (apxmTree ε C_or N₀ K₀ S u).evalDist (compOracle y) μ =
        (base.evalDist (compOracle y ∘ fq) μ₀).map fo := evalDist_mapTree fq fo base _ μ
    simp_rw [hdist, PMF.toOuterMeasure_map_apply]
    let x : Fin m → Bool := compOracle y ∘ fq
    have hper_idx_all : ∀ (μ' : PMF (base.Site → Bool)), IsClairvoyantDist ε μ' → ∀ idx : Fin m,
        ((base.evalDist x μ').toOuterMeasure {R | (idx ∈ R) ≠ (x idx = true)}).toReal ≤
          c ^ K₀ := by
      rw [hbase]
      intro μ' hμ' idx
      exact majorityFilterRound_elem_error_le Finset.univ K₀ hε0.le (by linarith) x hμ'
        (Finset.mem_univ idx)
    have hper_idx : ∀ idx : Fin m,
        ((base.evalDist x μ₀).toOuterMeasure {R | (idx ∈ R) ≠ (x idx = true)}).toReal ≤
          c ^ K₀ := hper_idx_all μ₀ hμ₀
    constructor
    · intro target htS hyle
      by_cases htu : target = u
      · subst htu
        have hempty : fo ⁻¹' {R | target ∉ R} = ∅ := by
          ext R; simp [fo]
        rw [hempty]
        simp
      · have htS' : target ∈ S' := Finset.mem_erase.mpr ⟨htu, htS⟩
        let idx₀ : Fin m := e.symm ⟨target, htS'⟩
        have hlt : y u < y target := lt_of_le_of_ne hyle (fun h => htu (hy h).symm)
        have hxi : x idx₀ = true := by
          simp [x, compOracle_eq_true_iff, fq, idx₀, hlt]
        have hsub : fo ⁻¹' {R | target ∉ R} ⊆ {R | (idx₀ ∈ R) ≠ (x idx₀ = true)} := by
          intro R hR
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, fo] at hR ⊢
          rw [hxi]
          simp only [ne_eq, eq_iff_iff, iff_true]
          intro hmem
          apply hR
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx₀, hmem, by simp [idx₀]⟩)
        have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
          (toOuterMeasure_ne_top _ _)).mpr ((base.evalDist x μ₀).toOuterMeasure.mono hsub)
        have hc_le : c ^ K₀ ≤ 1 / 40000 := by
          have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_pos
          have : c ^ K₀ ≤ (N₀ : ℝ) * c ^ K₀ := le_mul_of_one_le_left (pow_nonneg hc_nn K₀) hN1
          linarith
        exact le_trans hmono (le_trans (hper_idx idx₀) hc_le)
    · -- Size overshoot implies at least one coordinate in `Fin m` was misclassified
      let A : Finset (Fin m) := Finset.univ.filter fun idx => x idx = true
      have hA_card : A.card = (S.filter fun i => y u < y i).card := by
        refine Finset.card_bij (fun idx _ => (e idx).1) ?_
          (fun a _ b _ h => e.injective (Subtype.ext h)) ?_
        · intro idx hidx
          have hx := (Finset.mem_filter.mp hidx).2
          have hmem := Finset.mem_of_mem_erase (e idx).2
          simp only [x, compOracle_eq_true_iff, fq, Function.comp_apply] at hx
          exact Finset.mem_filter.mpr ⟨hmem, hx⟩
        · intro i hi
          have hiS := (Finset.mem_filter.mp hi).1
          have hlt := (Finset.mem_filter.mp hi).2
          have hne : i ≠ u := fun h => lt_irrefl (y u) (h ▸ hlt)
          have hiS' : i ∈ S' := Finset.mem_erase.mpr ⟨hne, hiS⟩
          refine ⟨e.symm ⟨i, hiS'⟩, ?_, by simp⟩
          simp [A, x, compOracle_eq_true_iff, fq, hlt]
      have hsub :
          fo ⁻¹' {R | (101 / 100 : ℝ) * ((S.filter fun i => y u < y i).card : ℝ) + 1 <
              (R.card : ℝ)} ⊆
            ⋃ idx ∈ (Finset.univ : Finset (Fin m)), {R | (idx ∈ R) ≠ (x idx = true)} := by
        intro R hR
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hR
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists,
          not_not] at hnot
        have hRA : R = A := by
          ext idx
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hnot idx trivial).to_iff
        have hcard_fo : (fo R).card ≤ R.card + 1 := by
          calc (fo R).card ≤ (R.image fun idx => (e idx).1).card + 1 := Finset.card_insert_le _ _
            _ ≤ R.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        have hRcard : R.card = A.card := congrArg Finset.card hRA
        have hcard_r : ((fo R).card : ℝ) ≤ (A.card : ℝ) + 1 := by
          rw [hRcard] at hcard_fo
          exact_mod_cast hcard_fo
        rw [hA_card] at hcard_r
        have hnn : (0 : ℝ) ≤ ((S.filter fun i => y u < y i).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (toOuterMeasure_ne_top _ _)).mpr ((base.evalDist x μ₀).toOuterMeasure.mono hsub)
      have hunion := toOuterMeasure_toReal_biUnion_finset_le (base.evalDist x μ₀)
        (Finset.univ : Finset (Fin m)) (fun idx => {R | (idx ∈ R) ≠ (x idx = true)})
      have hsum :
          ∑ idx : Fin m,
              ((base.evalDist x μ₀).toOuterMeasure {R | (idx ∈ R) ≠ (x idx = true)}).toReal ≤
            1 / 100 := by
        calc _ ≤ ∑ _idx : Fin m, c ^ K₀ := Finset.sum_le_sum fun idx _ => hper_idx idx
          _ = (m : ℝ) * c ^ K₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
          _ ≤ (N₀ : ℝ) * c ^ K₀ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall.le) (pow_nonneg hc_nn K₀)
          _ ≤ 1 / 40000 := hK₀
          _ ≤ 1 / 100 := by norm_num
      exact le_trans (le_trans hmono hunion) hsum
  · -- Large regime: `N₀ ≤ m`, invoke `theorem_3_1_fast_or`
    push Not at hsmall
    have hbase : base = fastOrTree m r q ε := ite_eq_right (not_lt.mpr hsmall)
    have hm_pos : 0 < m := lt_of_lt_of_le hN₀_pos hsmall
    have hm_gt_tow : tower (1 / ε) (C_or + 1) 1 < (m : ℝ) := by
      have h1 : Nat.ceil (tower (1 / ε) (C_or + 1) 1) + 1 ≤ N₀ := le_max_left _ _
      have h2 : tower (1 / ε) (C_or + 1) 1 ≤ (Nat.ceil (tower (1 / ε) (C_or + 1) 1) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil (tower (1 / ε) (C_or + 1) 1) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast le_trans h1 hsmall
      linarith
    have hls_gt : C_or + 1 < logStar (1 / ε) (m : ℝ) := by
      by_contra hle
      have hle' := (logStar_le_iff hb_thr).mp (not_lt.mp hle)
      linarith
    have hr_pos : 0 < r := by dsimp only [r]; omega
    have hrc : r + C_or ≤ logStar (1 / ε) (m : ℝ) := by dsimp only [r]; omega
    have hrc_ge : logStar (1 / ε) (m : ℝ) ≤ r + C_or := by dsimp only [r]; omega
    have htow_r : tower (1 / ε) r 1 ≤ (m : ℝ) :=
      tower_le_of_add_le_logStar hb_thr hCpos hrc
    have hit_le : iteratedLog (1 / ε) r (m : ℝ) ≤ tower (1 / ε) C_or 1 :=
      iteratedLog_le_tower_of_logStar_le hb_thr htow_r hrc_ge
    have hq_le_Qlarge : q ≤ Q_large := by
      have hceil : Nat.ceil (80 * iteratedLog (1 / ε) r (m : ℝ)) ≤
          Nat.ceil (80 * tower (1 / ε) C_or 1) :=
        Nat.ceil_mono (by linarith)
      dsimp only [q, Q_large]
      omega
    have hq_le_m : q ≤ m := le_trans hq_le_Qlarge (le_trans (le_max_right _ _) hsmall)
    obtain ⟨hr_fast, hq_fast, herr_fast⟩ := hFast m r q hm_pos hr_pos hrc rfl hq_le_m
    have hrounds : (apxmTree ε C_or N₀ K₀ S u).rounds ≤ logStar (1 / ε) (S.card : ℝ) + 1 := by
      rw [htree_eq, rounds_mapTree, hbase]
      have hmono_ls : logStar (1 / ε) (m : ℝ) ≤ logStar (1 / ε) (S.card : ℝ) :=
        logStar_mono hb_thr (by exact_mod_cast hm_le_S)
      have hr_le_ls : r ≤ logStar (1 / ε) (m : ℝ) := Nat.sub_le _ _
      omega
    have hqueries : (apxmTree ε C_or N₀ K₀ S u).queries ≤ Q_apxm * S.card := by
      rw [htree_eq, queries_mapTree, hbase]
      calc (fastOrTree m r q ε).queries ≤ q * m := hq_fast
        _ ≤ Q_apxm * S.card := Nat.mul_le_mul (by omega) hm_le_S
    refine ⟨hrounds, hqueries, ?_⟩
    intro U _ y hy μ hμ
    let eSite := siteMapTreeEquiv fq fo base
    let μ₀ : PMF (base.Site → Bool) := μ.map (fun η s => η (eSite s))
    have hμ₀ : IsClairvoyantDist ε μ₀ := hμ.map_restrict eSite.toEmbedding
    have hdist : (apxmTree ε C_or N₀ K₀ S u).evalDist (compOracle y) μ =
        (base.evalDist (compOracle y ∘ fq) μ₀).map fo := evalDist_mapTree fq fo base _ μ
    simp_rw [hdist, PMF.toOuterMeasure_map_apply]
    let x : Fin m → Bool := compOracle y ∘ fq
    have hfast_pair_all : ∀ (μ' : PMF (base.Site → Bool)), IsClairvoyantDist ε μ' →
        (∀ idx : Fin m, x idx = true →
          ((base.evalDist x μ').toOuterMeasure {R | idx ∉ R}).toReal ≤ 1 / 40000) ∧
        99 / 100 ≤
          ((base.evalDist x μ').toOuterMeasure
            {R | ((symmDiff R (Finset.univ.filter fun i => x i = true)).card : ℝ) ≤
              ((Finset.univ.filter fun i => x i = true).card : ℝ) / 100}).toReal := by
      rw [hbase]
      intro μ' hμ'
      exact herr_fast x μ' hμ'
    have hfast_pair := hfast_pair_all μ₀ hμ₀
    constructor
    · intro target htS hyle
      by_cases htu : target = u
      · subst htu
        have hempty : fo ⁻¹' {R | target ∉ R} = ∅ := by ext R; simp [fo]
        rw [hempty]; simp
      · have htS' : target ∈ S' := Finset.mem_erase.mpr ⟨htu, htS⟩
        let idx₀ : Fin m := e.symm ⟨target, htS'⟩
        have hlt : y u < y target := lt_of_le_of_ne hyle (fun h => htu (hy h).symm)
        have hxi : x idx₀ = true := by simp [x, compOracle_eq_true_iff, fq, idx₀, hlt]
        have hsub : fo ⁻¹' {R | target ∉ R} ⊆ {R | idx₀ ∉ R} := by
          intro R hR hmem
          apply hR
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx₀, hmem, by simp [idx₀]⟩)
        have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
          (toOuterMeasure_ne_top _ _)).mpr ((base.evalDist x μ₀).toOuterMeasure.mono hsub)
        exact le_trans hmono (hfast_pair.1 idx₀ hxi)
    · let A : Finset (Fin m) := Finset.univ.filter fun idx => x idx = true
      have hA_card : A.card = (S.filter fun i => y u < y i).card := by
        refine Finset.card_bij (fun idx _ => (e idx).1) ?_
          (fun a _ b _ h => e.injective (Subtype.ext h)) ?_
        · intro idx hidx
          have hx := (Finset.mem_filter.mp hidx).2
          have hmem := Finset.mem_of_mem_erase (e idx).2
          simp only [x, compOracle_eq_true_iff, fq, Function.comp_apply] at hx
          exact Finset.mem_filter.mpr ⟨hmem, hx⟩
        · intro i hi
          have hiS := (Finset.mem_filter.mp hi).1
          have hlt := (Finset.mem_filter.mp hi).2
          have hne : i ≠ u := fun h => lt_irrefl (y u) (h ▸ hlt)
          have hiS' : i ∈ S' := Finset.mem_erase.mpr ⟨hne, hiS⟩
          refine ⟨e.symm ⟨i, hiS'⟩, ?_, by simp⟩
          simp [A, x, compOracle_eq_true_iff, fq, hlt]
      set Good : Set (Finset (Fin m)) :=
        {R | ((symmDiff R A).card : ℝ) ≤ (A.card : ℝ) / 100}
      have hsub :
          fo ⁻¹' {R | (101 / 100 : ℝ) * ((S.filter fun i => y u < y i).card : ℝ) + 1 <
              (R.card : ℝ)} ⊆ Goodᶜ := by
        intro R hR hG
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hR
        simp only [Good, Set.mem_ofPred_eq] at hG
        have hR_le : R.card ≤ A.card + (symmDiff R A).card := by
          have h1 : R ⊆ A ∪ (R \ A) := fun i hi => by
            by_cases h : i ∈ A
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
          have h2 : (R \ A).card ≤ (symmDiff R A).card := by
            rw [symmDiff_def]
            exact Finset.card_le_card Finset.subset_union_left
          calc R.card ≤ (A ∪ (R \ A)).card := Finset.card_le_card h1
            _ ≤ A.card + (R \ A).card := Finset.card_union_le _ _
            _ ≤ A.card + (symmDiff R A).card := Nat.add_le_add_left h2 _
        have hfo_le : (fo R).card ≤ R.card + 1 := by
          calc (fo R).card ≤ (R.image fun idx => (e idx).1).card + 1 := Finset.card_insert_le _ _
            _ ≤ R.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        have hfo_r : ((fo R).card : ℝ) ≤ (A.card : ℝ) + ((symmDiff R A).card : ℝ) + 1 := by
          have : (fo R).card ≤ A.card + (symmDiff R A).card + 1 := by omega
          exact_mod_cast this
        rw [hA_card] at hfo_r hG
        linarith
      have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
        (toOuterMeasure_ne_top _ _)).mpr ((base.evalDist x μ₀).toOuterMeasure.mono hsub)
      have hadd := toOuterMeasure_toReal_add_compl (base.evalDist x μ₀) Good
      linarith [hfast_pair.2]

/-- Combined clairvoyant failure bound for `apxmTree`: `target ∉ R` OR
`R.card > (101 / 100) * |{i ∈ S | y u < y i}| + 1` occurs with probability at most `1 / 90`. -/
theorem apxmTree_bad_le {ε : ℝ} {C_or N₀ K₀ n : ℕ} {S : Finset (Fin n)} {u : Fin n}
    {U : Type*} [LinearOrder U] {y : Fin n → U} {target : Fin n}
    {μ : PMF ((apxmTree ε C_or N₀ K₀ S u).Site → Bool)}
    (h1 : ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
      |>.toOuterMeasure {R | target ∉ R}).toReal ≤ 1 / 40000)
    (h2 : ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
      |>.toOuterMeasure {R | (101 / 100 : ℝ) *
        ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}).toReal ≤ 1 / 100) :
    ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
      |>.toOuterMeasure {R | target ∉ R ∨
        (101 / 100 : ℝ) * ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}).toReal ≤
      1 / 90 := by
  let P := ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ
  let E₁ : Set (Finset (Fin n)) := {R | target ∉ R}
  let E₂ : Set (Finset (Fin n)) :=
    {R | (101 / 100 : ℝ) * ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}
  have hunion : {R : Finset (Fin n) | target ∉ R ∨
      (101 / 100 : ℝ) * ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)} =
      E₁ ∪ E₂ := rfl
  rw [hunion]
  have hle := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top P (E₁ ∪ E₂))
    (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top P E₁, toOuterMeasure_ne_top P E₂⟩)).mpr
    (MeasureTheory.measure_union_le (μ := P.toOuterMeasure) E₁ E₂)
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top P E₁) (toOuterMeasure_ne_top P E₂)] at hle
  linarith

end Papers.toc_v006a006
