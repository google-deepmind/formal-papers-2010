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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Parallel Noisy Comparison Trees for `MAX_n` (Section 5.1 & Theorem 1.2)

This module formalizes Section 5.1 and Theorem 1.2 of Goyal and Saks (*Rounds vs. Queries Tradeoff
in Noisy Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006):

* `trivMaxTree`: the 1-round subroutine `TRIVMAX(S, k)` performing `k` comparisons per pair in `S`
  and selecting the unique Condorcet winner, with error at most `|S| * (2 √(ε(1-ε))) ^ k` against
  any clairvoyant adversary.
* `partitionTrivMaxRound`: a 1-round parallel tournament partitioning `S` into groups of size at
  most `g`, running `TRIVMAX` on every group in parallel, reducing `|S|` to `⌈|S| / g⌉`.
* `multiRoundMax`: multi-round composition of `partitionTrivMaxRound` via `bindTree`.
* **Theorem 1.2** (`theorem_1_2_det_max_upper_bound`): fault-tolerant Shiloach–Vishkin
  deterministic PNCT computing `MAX_n` in `O(log log n)` rounds and `O(n)` comparisons against any
  clairvoyant adversary (hence in all three noise models of Section 2.1).

## Main definitions

* `Papers.toc_v006a006.trivMaxTree`: 1-round pairwise majority tournament `TRIVMAX`.
* `Papers.toc_v006a006.partitionTrivMaxRound`: 1-round partitioned `TRIVMAX` elimination.
* `Papers.toc_v006a006.multiRoundMax`: multi-round deterministic PNCT schedule.

## Main results

* `Papers.toc_v006a006.trivMaxTree_error_le`: clairvoyant error bound for `TRIVMAX`.
* `Papers.toc_v006a006.theorem_1_2_det_max_upper_bound`: Theorem 1.2 for all three noise models.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### `TRIVMAX`: One-Round All-Pairs Majority Tournament -/

/-- Ordered pairs `(a, b)` of indices in `Fin s` with `a < b`. -/
private abbrev LtPair (s : ℕ) : Type :=
  {p : Fin s × Fin s // p.1 < p.2}

private theorem card_filter_add_card_filter_not {α : Type*} [Fintype α]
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

private theorem card_ltPair (s : ℕ) : Fintype.card (LtPair s) = s * (s - 1) / 2 := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
      (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion :
      (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) =
      Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hsym : (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun a _ b _ h => by cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun p hp => ⟨(p.2, p.1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
  have hne_card : (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2).card = s * (s - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2).card = s := by
      have hbij : (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2).card =
          (Finset.univ : Finset (Fin s)).card := by
        refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Prod.ext h (by rw [← ha', ← hb', h]))
          (fun i _ => ⟨(i, i), by simp, rfl⟩)
      simpa using hbij
    have htot := card_filter_add_card_filter_not (fun p : Fin s × Fin s => p.1 = p.2)
    simp only [Fintype.card_prod, Fintype.card_fin] at htot
    have hne' : (Finset.univ.filter fun p : Fin s × Fin s => ¬ p.1 = p.2) =
        Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2 := rfl
    rw [hne', hdiag] at htot
    rcases s with _ | s'
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul : (s' + 1) * (s' + 1) = (s' + 1) + (s' + 1) * s' := by ring
      omega
  have hcard_lt : Fintype.card (LtPair s) =
      (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  have h2 : 2 * Fintype.card (LtPair s) = s * (s - 1) := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hne_card, hsym, ← hcard_lt] at hu
    omega
  omega

/-- Condorcet winner extractor from pairwise majority answers over `LtPair s`. -/
private noncomputable def condorcetWinner {n s : ℕ} (e : Fin s → Fin n) (fallback : Fin n)
    (k : ℕ) (eP : Fin (Fintype.card (LtPair s)) ≃ LtPair s)
    (ans : Fin (Fintype.card (LtPair s) * k) → Bool) : Fin n := by
  classical
  let beats : Fin s → Fin s → Bool := fun a b =>
    if hab : a < b then
      decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
        ans (finProdFinEquiv (eP.symm ⟨(a, b), hab⟩, t)) = true).card)
    else if hba : b < a then
      decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
        ans (finProdFinEquiv (eP.symm ⟨(b, a), hba⟩, t)) = false).card)
    else false
  exact if h : ∃ w : Fin s, ∀ u : Fin s, u ≠ w → beats u w = true then
    e (Classical.choose h)
  else fallback

private theorem condorcetWinner_mem {n s : ℕ} {S : Finset (Fin n)} (e : Fin s → Fin n)
    (he : ∀ i, e i ∈ S) {fallback : Fin n} (hfb : fallback ∈ S) (k : ℕ)
    (eP : Fin (Fintype.card (LtPair s)) ≃ LtPair s)
    (ans : Fin (Fintype.card (LtPair s) * k) → Bool) :
    condorcetWinner e fallback k eP ans ∈ S := by
  unfold condorcetWinner
  dsimp only
  split_ifs with h
  · exact he _
  · exact hfb

/-- One-round all-pairs majority tournament `TRIVMAX(S, k)` on a subset `S ⊆ Fin n`. -/
noncomputable def trivMaxTree {n : ℕ} (S : Finset (Fin n)) (fallback : Fin n)
    (k : ℕ) : ParallelDecisionTree (CompQuery n) (Fin n) := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let eP : Fin (Fintype.card (LtPair S.card)) ≃ LtPair S.card :=
    (Fintype.equivFin (LtPair S.card)).symm
  let qs : Fin (Fintype.card (LtPair S.card) * k) → CompQuery n := fun idx =>
    let p := (eP (finProdFinEquiv.symm idx).1).1
    have hne : (e p.1).1 ≠ (e p.2).1 := by
      intro h
      have hp := (eP (finProdFinEquiv.symm idx).1).2
      have heq := e.injective (Subtype.ext h)
      exact ne_of_lt hp heq
    ⟨((e p.1).1, (e p.2).1), hne⟩
  exact .node (Fintype.card (LtPair S.card) * k) qs fun ans =>
    .leaf (condorcetWinner (fun i => (e i).1) fallback k eP ans)

theorem rounds_trivMaxTree {n : ℕ} (S : Finset (Fin n)) (fallback : Fin n) (k : ℕ) :
    (trivMaxTree S fallback k).rounds = 1 := by
  simp [trivMaxTree, ParallelDecisionTree.rounds_node]

theorem queries_trivMaxTree {n : ℕ} (S : Finset (Fin n)) (fallback : Fin n) (k : ℕ) :
    (trivMaxTree S fallback k).queries = (S.card * (S.card - 1) / 2) * k := by
  simp [trivMaxTree, ParallelDecisionTree.queries_node, card_ltPair]

theorem trivMaxTree_mem {n : ℕ} (S : Finset (Fin n)) {fallback : Fin n} (hfb : fallback ∈ S)
    (k : ℕ) (x : CompQuery n → Bool) (η : (trivMaxTree S fallback k).Site → Bool) :
    (trivMaxTree S fallback k).evalWithNoise x η ∈ S := by
  revert η
  dsimp only [trivMaxTree]
  intro η
  rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf]
  unfold condorcetWinner
  dsimp only
  split_ifs with h
  · exact (S.orderIsoOfFin rfl (Classical.choose h)).2
  · exact hfb

/-- Helper: if `w₀` beats every `u ≠ w₀` in `condorcetWinner`, then `condorcetWinner` outputs
`e w₀`. -/
private theorem condorcetWinner_eq_of_beats {n s : ℕ} (e : Fin s → Fin n) (fallback : Fin n)
    (k : ℕ) (eP : Fin (Fintype.card (LtPair s)) ≃ LtPair s)
    (ans : Fin (Fintype.card (LtPair s) * k) → Bool) (w₀ : Fin s)
    (hwin : ∀ u : Fin s, u ≠ w₀ →
      (if hab : u < w₀ then
        decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(u, w₀), hab⟩, t)) = true).card)
      else if hba : w₀ < u then
        decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(w₀, u), hba⟩, t)) = false).card)
      else false) = true) :
    condorcetWinner e fallback k eP ans = e w₀ := by
  classical
  unfold condorcetWinner
  dsimp only
  have hex : ∃ w : Fin s, ∀ u : Fin s, u ≠ w →
      (if hab : u < w then
        decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(u, w), hab⟩, t)) = true).card)
      else if hba : w < u then
        decide (k < 2 * (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(w, u), hba⟩, t)) = false).card)
      else false) = true := ⟨w₀, hwin⟩
  simp only [hex, dite_true]
  set w := Classical.choose hex with hw_def
  have hw := Classical.choose_spec hex
  rw [← hw_def] at hw
  have hweq : w = w₀ := by
    by_contra hne
    have h1 := hwin w hne
    have h2 := hw w₀ (Ne.symm hne)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, dite_true, decide_eq_true_eq] at h1
      have hnot : ¬ (w₀ < w) := not_lt.mpr hlt.le
      simp only [hnot, hlt, dite_false, dite_true, decide_eq_true_eq] at h2
      have htot := card_filter_add_card_filter_not
        (fun t : Fin k => ans (finProdFinEquiv (eP.symm ⟨(w, w₀), hlt⟩, t)) = true)
      simp only [Fintype.card_fin] at htot
      have hf : (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(w, w₀), hlt⟩, t)) = false) =
          Finset.univ.filter fun t : Fin k =>
            ¬ ans (finProdFinEquiv (eP.symm ⟨(w, w₀), hlt⟩, t)) = true := by
        ext t; simp
      rw [hf] at h2
      omega
    · have hnot : ¬ (w < w₀) := not_lt.mpr hgt.le
      simp only [hnot, hgt, dite_false, dite_true, decide_eq_true_eq] at h1
      simp only [hgt, dite_true, decide_eq_true_eq] at h2
      have htot := card_filter_add_card_filter_not
        (fun t : Fin k => ans (finProdFinEquiv (eP.symm ⟨(w₀, w), hgt⟩, t)) = true)
      simp only [Fintype.card_fin] at htot
      have hf : (Finset.univ.filter fun t : Fin k =>
          ans (finProdFinEquiv (eP.symm ⟨(w₀, w), hgt⟩, t)) = false) =
          Finset.univ.filter fun t : Fin k =>
            ¬ ans (finProdFinEquiv (eP.symm ⟨(w₀, w), hgt⟩, t)) = true := by
        ext t; simp
      rw [hf] at h1
      omega
  rw [hweq]

/-- Clairvoyant error bound for `trivMaxTree`: if `m_idx ∈ S` is the unique maximum of `y` on `S`,
then under ANY clairvoyant adversary `μ`, `Pr[TRIVMAX(S, k) ≠ m_idx] ≤ |S| * (2 √(ε(1-ε)))^k`. -/
theorem trivMaxTree_error_le {n : ℕ} (S : Finset (Fin n)) (fallback : Fin n) (k : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    {U : Type*} [LinearOrder U] {y : Fin n → U} (hy : Function.Injective y)
    {m_idx : Fin n} (hmS : m_idx ∈ S) (hmax : ∀ i ∈ S, y i ≤ y m_idx)
    {μ : PMF ((trivMaxTree S fallback k).Site → Bool)} (hμ : IsClairvoyantDist ε μ) :
    ((ParallelDecisionTree.evalDist (trivMaxTree S fallback k) (compOracle y) μ).toOuterMeasure
      {j | j ≠ m_idx}).toReal ≤ (S.card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let eP : Fin (Fintype.card (LtPair S.card)) ≃ LtPair S.card :=
    (Fintype.equivFin (LtPair S.card)).symm
  let w₀ : Fin S.card := e.symm ⟨m_idx, hmS⟩
  have hew₀ : (e w₀).1 = m_idx := by simp [w₀]
  -- For each `u ≠ w₀`, embed the `k` sites comparing `u` and `w₀`
  let pairOf : (u : Fin S.card) → u ≠ w₀ → LtPair S.card := fun u hu =>
    if hlt : u < w₀ then ⟨(u, w₀), hlt⟩
    else ⟨(w₀, u), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hu)⟩
  let embOf : (u : Fin S.card) → u ≠ w₀ → Fin k ↪ (trivMaxTree S fallback k).Site := fun u hu =>
    { toFun := fun t => Sum.inl (finProdFinEquiv (eP.symm (pairOf u hu), t))
      inj' := fun t₁ t₂ h => (Prod.mk.inj (finProdFinEquiv.injective (Sum.inl.inj h))).2 }
  let badAt : Fin S.card → Set ((trivMaxTree S fallback k).Site → Bool) := fun u =>
    if hu : u ≠ w₀ then
      {η | k ≤ 2 * (Finset.univ.filter fun t : Fin k => η (embOf u hu t) = true).card}
    else ∅
  have hsub_union :
      (trivMaxTree S fallback k).evalWithNoise (compOracle y) ⁻¹' {j | j ≠ m_idx} ⊆
        ⋃ u ∈ Finset.univ.erase w₀, badAt u := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists] at hnot
    apply hη
    -- Show `evalWithNoise = m_idx` using `condorcetWinner_eq_of_beats`
    have heq_m : ∀ η' : (trivMaxTree S fallback k).Site → Bool,
        (∀ u : Fin S.card, ∀ hu : u ≠ w₀,
          2 * (Finset.univ.filter fun t : Fin k => η' (embOf u hu t) = true).card < k) →
        (trivMaxTree S fallback k).evalWithNoise (compOracle y) η' = m_idx := by
      intro η' hall
      revert η'
      dsimp only [trivMaxTree]
      intro η' hall
      rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf, ← hew₀]
      refine condorcetWinner_eq_of_beats _ _ _ _ _ w₀ fun u hu => ?_
      have hnot_u := hall u hu
      have hlt_y : y (e u).1 < y m_idx := lt_of_le_of_ne (hmax _ (e u).2) (fun h => hu (by
        have h1 := hy h
        exact e.injective (Subtype.ext (by rw [h1, ← hew₀]))))
      by_cases hab : u < w₀
      · simp only [hab, dite_true, decide_eq_true_eq]
        have htot := card_filter_add_card_filter_not (fun t : Fin k => η' (embOf u hu t) = true)
        simp only [Fintype.card_fin] at htot
        have hgt : k < 2 * (Finset.univ.filter fun t : Fin k => ¬ η' (embOf u hu t) = true).card :=
          by omega
        convert hgt using 3
        ext t
        dsimp only [e, eP] at hew₀ hlt_y ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv.symm_apply_apply,
          Equiv.symm_symm, Equiv.symm_apply_apply, embOf, pairOf, hab, dite_true, hew₀, eP]
        rw [compOracle_of_lt hlt_y]
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff]
        exact Iff.rfl
      · have hba : w₀ < u := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hu)
        simp only [hab, hba, dite_false, dite_true, decide_eq_true_eq]
        have htot := card_filter_add_card_filter_not (fun t : Fin k => η' (embOf u hu t) = true)
        simp only [Fintype.card_fin] at htot
        have hgt : k < 2 * (Finset.univ.filter fun t : Fin k => ¬ η' (embOf u hu t) = true).card :=
          by omega
        convert hgt using 3
        ext t
        dsimp only [e, eP] at hew₀ hlt_y ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv.symm_apply_apply,
          Equiv.symm_symm, Equiv.symm_apply_apply, embOf, pairOf, hab, dite_false, hew₀, eP]
        rw [compOracle_of_le hlt_y.le]
        simp only [Bool.false_xor, Bool.eq_false_iff]
        exact Iff.rfl
    refine heq_m η fun u hu => ?_
    have hnot_u : η ∉ badAt u := hnot u hu
    dsimp only [badAt] at hnot_u
    split_ifs at hnot_u
    exact not_le.mp hnot_u
  rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply]
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
    (toOuterMeasure_ne_top _ _)).mpr (μ.toOuterMeasure.mono hsub_union)
  have hunion := toOuterMeasure_toReal_biUnion_finset_le μ (Finset.univ.erase w₀) badAt
  have hper : ∀ u ∈ Finset.univ.erase w₀,
      (μ.toOuterMeasure (badAt u)).toReal ≤ (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
    intro u hu'
    have hu : u ≠ w₀ := (Finset.mem_erase.mp hu').1
    have hμ_u : IsClairvoyantDist ε (μ.map (fun η t => η (embOf u hu t))) :=
      hμ.map_restrict (embOf u hu)
    have hmaj := clairvoyant_majority_error_le hε0 hε_half hμ_u
    rw [PMF.toOuterMeasure_map_apply] at hmaj
    dsimp only [badAt]
    split_ifs
    exact hmaj
  have hsum_le : ∑ u ∈ Finset.univ.erase w₀, (μ.toOuterMeasure (badAt u)).toReal ≤
      (S.card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
    calc ∑ u ∈ Finset.univ.erase w₀, (μ.toOuterMeasure (badAt u)).toReal
        ≤ ∑ _u ∈ Finset.univ.erase w₀, (2 * Real.sqrt (ε * (1 - ε))) ^ k :=
          Finset.sum_le_sum hper
      _ = ((Finset.univ.erase w₀).card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) k)
          have h1 : (Finset.univ.erase w₀).card ≤ (Finset.univ : Finset (Fin S.card)).card :=
            Finset.card_erase_le
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact_mod_cast h1
  exact le_trans (le_trans hmono hunion) hsum_le

/-! ### Partitioned One-Round Tournament `partitionTrivMaxRound` -/

/-- Ceiling division `⌈a / g⌉ = (a + g - 1) / g`. -/
private def ceilDiv (a g : ℕ) : ℕ :=
  (a + g - 1) / g

private theorem ceilDiv_zero (g : ℕ) : ceilDiv 0 g = 0 := by
  unfold ceilDiv
  cases g <;> simp

private theorem ceilDiv_pos {a g : ℕ} (ha : 0 < a) (hg : 0 < g) : 0 < ceilDiv a g := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hg

private theorem ceilDiv_mono {a b g : ℕ} (hab : a ≤ b) : ceilDiv a g ≤ ceilDiv b g := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

private theorem ceilDiv_ceilDiv (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ceilDiv (ceilDiv a b) c = ceilDiv a (b * c) := by
  unfold ceilDiv
  rcases eq_or_ne a 0 with rfl | ha
  · have h1 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + c - 1) / c = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + b * c - 1) / (b * c) = 0 := Nat.div_eq_of_lt (by
      have : 0 < b * c := Nat.mul_pos hb hc; omega)
    rw [h1, h2, h3]
  · have hsub1 : a + b - 1 = (a - 1) + b := by omega
    have hsub2 : a + b * c - 1 = (a - 1) + b * c := by omega
    have hpos : 0 < (a + b - 1) / b := Nat.div_pos (by omega) hb
    have hq : (a + b - 1) / b - 1 = (a - 1) / b := by
      rw [hsub1, Nat.add_div_right _ hb, Nat.add_sub_cancel]
    have hq2 : ((a + b - 1) / b + c - 1) / c = ((a + b - 1) / b - 1) / c + 1 := by
      have : (a + b - 1) / b + c - 1 = ((a + b - 1) / b - 1) + c := by omega
      rw [this, Nat.add_div_right _ hc]
    have hq3 : (a + b * c - 1) / (b * c) = (a - 1) / (b * c) + 1 := by
      rw [hsub2, Nat.add_div_right _ (Nat.mul_pos hb hc)]
    rw [hq2, hq, hq3, Nat.div_div_eq_div_mul]

/-- Group `b` of indices in `Fin s` under contiguous blocks of size `g`. -/
private def groupElems (s g : ℕ) (b : Fin (ceilDiv s g)) : Finset (Fin s) :=
  Finset.univ.filter fun i : Fin s => i.val / g = b.val

private theorem card_groupElems_le (s g : ℕ) (hg : 0 < g) (b : Fin (ceilDiv s g)) :
    (groupElems s g b).card ≤ g := by
  have hsub : groupElems s g b ⊆
      (Finset.range g).attach.image (fun r =>
        if h : b.val * g + r.1 < s then ⟨b.val * g + r.1, h⟩
        else ⟨0, by
          by_contra hs
          have hs0 : s = 0 := by omega
          subst hs0
          have hb : b.val < 0 := by simpa [ceilDiv_zero] using b.isLt
          omega⟩) := by
    intro i hi
    have hdiv : i.val / g = b.val := (Finset.mem_filter.mp hi).2
    have hrem : i.val % g < g := Nat.mod_lt _ hg
    have hrec : b.val * g + i.val % g = i.val := by
      rw [← hdiv, mul_comm]
      exact Nat.div_add_mod i.val g
    rw [Finset.mem_image]
    refine ⟨⟨i.val % g, Finset.mem_range.mpr hrem⟩, Finset.mem_attach _ _, ?_⟩
    have hlt : b.val * g + i.val % g < s := by rw [hrec]; exact i.isLt
    simp only [hlt, dite_true]
    exact Fin.ext hrec
  calc (groupElems s g b).card
      ≤ ((Finset.range g).attach.image _).card := Finset.card_le_card hsub
    _ ≤ (Finset.range g).attach.card := Finset.card_image_le
    _ = g := by simp

private theorem groupElems_nonempty {s g : ℕ} (hg : 0 < g) (b : Fin (ceilDiv s g)) :
    (groupElems s g b).Nonempty := by
  have hb : b.val < (s + g - 1) / g := b.isLt
  have hlt : b.val * g < s := by
    by_contra hge
    have hge' : s ≤ b.val * g := not_lt.mp hge
    have hle : s + g - 1 < (b.val + 1) * g := by
      have : (b.val + 1) * g = b.val * g + g := by ring
      omega
    have hdiv : (s + g - 1) / g < b.val + 1 := (Nat.div_lt_iff_lt_mul hg).mpr hle
    omega
  refine ⟨⟨b.val * g, hlt⟩, ?_⟩
  simp [groupElems, Nat.mul_div_cancel _ hg]

private theorem sum_card_groupElems (s g : ℕ) (hg : 0 < g) :
    ∑ b : Fin (ceilDiv s g), (groupElems s g b).card = s := by
  let f : Fin s → Fin (ceilDiv s g) := fun i =>
    ⟨i.val / g, by
      unfold ceilDiv
      have hi : i.val < s := i.isLt
      have h1 : i.val / g ≤ (s - 1) / g := Nat.div_le_div_right (by omega)
      have h2 : (s + g - 1) / g = (s - 1) / g + 1 := by
        have : s + g - 1 = (s - 1) + g := by omega
        rw [this, Nat.add_div_right _ hg]
      omega⟩
  have hfib : (Finset.univ : Finset (Fin s)).card =
      ∑ b : Fin (ceilDiv s g), (Finset.univ.filter fun i : Fin s => f i = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hfib
  conv_rhs => rw [hfib]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine congrArg Finset.card ?_
  ext i
  simp [groupElems, f, Fin.ext_iff]

/-- Non-dependent query extractor for a sigma pair `(b, p)` in `partitionTrivMaxRound`. -/
private noncomputable def partPairQuery {n : ℕ} (S : Finset (Fin n)) (g : ℕ)
    (ps : Σ b : Fin (ceilDiv S.card g), LtPair (groupElems S.card g b).card) : CompQuery n :=
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let eG : Fin (groupElems S.card g ps.1).card ≃o groupElems S.card g ps.1 :=
    (groupElems S.card g ps.1).orderIsoOfFin rfl
  let i₁ := (e (eG ps.2.1.1).1).1
  let i₂ := (e (eG ps.2.1.2).1).1
  have hne : i₁ ≠ i₂ := by
    intro h
    have h1 := e.injective (Subtype.ext h)
    have h2 := eG.injective (Subtype.ext h1)
    exact ne_of_lt ps.2.2 h2
  ⟨(i₁, i₂), hne⟩

/-- One-round parallel partitioned tournament: splits `S` into `⌈|S| / g⌉` groups of size `≤ g`,
runs `TRIVMAX(·, k)` on every group simultaneously in 1 round, and outputs the set of group
winners. -/
noncomputable def partitionTrivMaxRound {n : ℕ} (S : Finset (Fin n)) (g k : ℕ) :
    ParallelDecisionTree (CompQuery n) (Finset (Fin n)) := by
  classical
  let s := S.card
  let e : Fin s ≃o S := S.orderIsoOfFin rfl
  let B := ceilDiv s g
  let PairSite := Σ b : Fin B, LtPair (groupElems s g b).card
  let eAll : Fin (Fintype.card PairSite) ≃ PairSite := (Fintype.equivFin PairSite).symm
  let qs : Fin (Fintype.card PairSite * k) → CompQuery n := fun idx =>
    partPairQuery S g (eAll (finProdFinEquiv.symm idx).1)
  exact .node (Fintype.card PairSite * k) qs fun ans =>
    .leaf (Finset.univ.image fun b : Fin B =>
      let G := groupElems s g b
      let eG : Fin G.card ≃o G := G.orderIsoOfFin rfl
      let ePb : Fin (Fintype.card (LtPair G.card)) ≃ LtPair G.card :=
        (Fintype.equivFin (LtPair G.card)).symm
      let fallback : Fin n :=
        if hG : 0 < G.card then (e (eG ⟨0, hG⟩).1).1
        else if hS : 0 < s then (e ⟨0, hS⟩).1
        else ⟨0, by
          by_contra hn0
          have hn0' : n = 0 := by omega
          subst hn0'
          have hs0 : s = 0 := by simp [s, Finset.eq_empty_of_isEmpty]
          have hb : b.val < 0 := by simpa [B, hs0, ceilDiv_zero] using b.isLt
          omega⟩
      let ans_b : Fin (Fintype.card (LtPair G.card) * k) → Bool := fun j =>
        let p := finProdFinEquiv.symm j
        ans (finProdFinEquiv (eAll.symm ⟨b, ePb p.1⟩, p.2))
      condorcetWinner (fun i => (e (eG i).1).1) fallback k ePb ans_b)

theorem rounds_partitionTrivMaxRound {n : ℕ} (S : Finset (Fin n)) (g k : ℕ) :
    (partitionTrivMaxRound S g k).rounds = 1 := by
  simp [partitionTrivMaxRound, ParallelDecisionTree.rounds_node]

theorem queries_partitionTrivMaxRound_le {n : ℕ} (S : Finset (Fin n)) {g : ℕ} (hg : 0 < g)
    (k : ℕ) :
    (partitionTrivMaxRound S g k).queries ≤ k * (S.card * (g - 1) / 2) := by
  classical
  simp only [partitionTrivMaxRound, ParallelDecisionTree.queries_node,
    ParallelDecisionTree.queries_leaf, Finset.sup_const, Finset.univ_nonempty, add_zero]
  rw [Fintype.card_sigma]
  simp_rw [card_ltPair]
  have h2sum :
      2 * (∑ b : Fin (ceilDiv S.card g), (groupElems S.card g b).card *
        ((groupElems S.card g b).card - 1) / 2) ≤ S.card * (g - 1) := by
    rw [Finset.mul_sum]
    calc ∑ b : Fin (ceilDiv S.card g),
            2 * ((groupElems S.card g b).card * ((groupElems S.card g b).card - 1) / 2)
        ≤ ∑ b : Fin (ceilDiv S.card g),
            (groupElems S.card g b).card * ((groupElems S.card g b).card - 1) :=
          Finset.sum_le_sum fun b _ => Nat.mul_div_le _ 2
      _ ≤ ∑ b : Fin (ceilDiv S.card g), (groupElems S.card g b).card * (g - 1) := by
          refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ ?_
          have := card_groupElems_le S.card g hg b
          omega
      _ = (∑ b : Fin (ceilDiv S.card g), (groupElems S.card g b).card) * (g - 1) := by
          rw [Finset.sum_mul]
      _ = S.card * (g - 1) := by rw [sum_card_groupElems S.card g hg]
  have hdiv : (∑ b : Fin (ceilDiv S.card g), (groupElems S.card g b).card *
      ((groupElems S.card g b).card - 1) / 2) ≤ S.card * (g - 1) / 2 := by omega
  rw [mul_comm]
  exact Nat.mul_le_mul_left k hdiv

theorem partitionTrivMaxRound_subset_and_card {n : ℕ} (S : Finset (Fin n)) {g : ℕ} (hg : 0 < g)
    (k : ℕ) (x : CompQuery n → Bool) (η : (partitionTrivMaxRound S g k).Site → Bool) :
    (partitionTrivMaxRound S g k).evalWithNoise x η ⊆ S ∧
      ((partitionTrivMaxRound S g k).evalWithNoise x η).card ≤ (S.card + g - 1) / g := by
  classical
  revert η
  dsimp only [partitionTrivMaxRound]
  intro η
  rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf]
  constructor
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
    refine condorcetWinner_mem _ (fun _ => (S.orderIsoOfFin rfl _).2) ?_ k _ _
    have hGpos : 0 < (groupElems S.card g b).card :=
      Finset.card_pos.mpr (groupElems_nonempty hg b)
    simp only [hGpos, dite_true]
    exact (S.orderIsoOfFin rfl _).2
  · calc (Finset.univ.image _).card ≤ (Finset.univ : Finset (Fin (ceilDiv S.card g))).card :=
          Finset.card_image_le
      _ = (S.card + g - 1) / g := by rw [Finset.card_univ, Fintype.card_fin]; rfl

/-- Clairvoyant survival bound for `partitionTrivMaxRound`: the true maximum `m_idx ∈ S` fails to
advance to the next round with probability at most `g * (2 √(ε(1-ε))) ^ k` against ANY clairvoyant
adversary. -/
theorem partitionTrivMaxRound_miss_max_le {n : ℕ} (S : Finset (Fin n)) {g : ℕ} (hg : 0 < g)
    (k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    {U : Type*} [LinearOrder U] {y : Fin n → U} (hy : Function.Injective y)
    {m_idx : Fin n} (hmS : m_idx ∈ S) (hmax : ∀ i ∈ S, y i ≤ y m_idx)
    {μ : PMF ((partitionTrivMaxRound S g k).Site → Bool)} (hμ : IsClairvoyantDist ε μ) :
    ((ParallelDecisionTree.evalDist (partitionTrivMaxRound S g k) (compOracle y) μ).toOuterMeasure
      {S' | m_idx ∉ S'}).toReal ≤ (g : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
  classical
  let s := S.card
  let e : Fin s ≃o S := S.orderIsoOfFin rfl
  let B := ceilDiv s g
  let idx₀ : Fin s := e.symm ⟨m_idx, hmS⟩
  have heidx₀ : (e idx₀).1 = m_idx := by simp [idx₀]
  have hs_pos : 0 < s := Finset.card_pos.mpr ⟨m_idx, hmS⟩
  let b₀ : Fin B := ⟨idx₀.val / g, by
    unfold B ceilDiv
    have h1 : idx₀.val / g ≤ (s - 1) / g := Nat.div_le_div_right (by omega)
    have h2 : (s + g - 1) / g = (s - 1) / g + 1 := by
      have : s + g - 1 = (s - 1) + g := by omega
      rw [this, Nat.add_div_right _ hg]
    omega⟩
  let G₀ := groupElems s g b₀
  have hidx₀_mem : idx₀ ∈ G₀ := by simp [G₀, groupElems, b₀]
  let eG₀ : Fin G₀.card ≃o G₀ := G₀.orderIsoOfFin rfl
  let w₀ : Fin G₀.card := eG₀.symm ⟨idx₀, hidx₀_mem⟩
  have hew₀ : (e (eG₀ w₀).1).1 = m_idx := by simp [w₀, heidx₀]
  let PairSite := Σ b : Fin B, LtPair (groupElems s g b).card
  let eAll : Fin (Fintype.card PairSite) ≃ PairSite := (Fintype.equivFin PairSite).symm
  let eP₀ : Fin (Fintype.card (LtPair G₀.card)) ≃ LtPair G₀.card :=
    (Fintype.equivFin (LtPair G₀.card)).symm
  let pairOf : (u : Fin G₀.card) → u ≠ w₀ → LtPair G₀.card := fun u hu =>
    if hlt : u < w₀ then ⟨(u, w₀), hlt⟩
    else ⟨(w₀, u), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hu)⟩
  let embOf : (u : Fin G₀.card) → u ≠ w₀ → Fin k ↪ (partitionTrivMaxRound S g k).Site :=
    fun u hu =>
      { toFun := fun t => Sum.inl (finProdFinEquiv (eAll.symm ⟨b₀, pairOf u hu⟩, t))
        inj' := fun t₁ t₂ h => (Prod.mk.inj (finProdFinEquiv.injective (Sum.inl.inj h))).2 }
  let badAt : Fin G₀.card → Set ((partitionTrivMaxRound S g k).Site → Bool) := fun u =>
    if hu : u ≠ w₀ then
      {η | k ≤ 2 * (Finset.univ.filter fun t : Fin k => η (embOf u hu t) = true).card}
    else ∅
  have hsub_union :
      (partitionTrivMaxRound S g k).evalWithNoise (compOracle y) ⁻¹' {S' | m_idx ∉ S'} ⊆
        ⋃ u ∈ Finset.univ.erase w₀, badAt u := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hη
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists] at hnot
    apply hη
    -- Show `m_idx` is the image of `b₀`
    have hmem_b₀ : ∀ η' : (partitionTrivMaxRound S g k).Site → Bool,
        (∀ u : Fin G₀.card, ∀ hu : u ≠ w₀,
          2 * (Finset.univ.filter fun t : Fin k => η' (embOf u hu t) = true).card < k) →
        m_idx ∈ (partitionTrivMaxRound S g k).evalWithNoise (compOracle y) η' := by
      intro η' hall
      revert η'
      dsimp only [partitionTrivMaxRound]
      intro η' hall
      rw [ParallelDecisionTree.evalWithNoise_node, ParallelDecisionTree.evalWithNoise_leaf,
        Finset.mem_image]
      refine ⟨b₀, Finset.mem_univ b₀, ?_⟩
      rw [← hew₀]
      refine condorcetWinner_eq_of_beats _ _ _ _ _ w₀ fun u hu => ?_
      have hnot_u := hall u hu
      have hlt_y : y (e (eG₀ u).1).1 < y m_idx := lt_of_le_of_ne (hmax _ (e _).2) (fun h => hu (by
        have h1 : (e (eG₀ u).1).1 = m_idx := hy h
        have h2 : (eG₀ u).1 = (eG₀ w₀).1 := e.injective (Subtype.ext (by rw [h1, ← hew₀]))
        exact eG₀.injective (Subtype.ext h2)))
      by_cases hab : u < w₀
      · simp only [hab, dite_true, decide_eq_true_eq]
        have htot := card_filter_add_card_filter_not (fun t : Fin k => η' (embOf u hu t) = true)
        simp only [Fintype.card_fin] at htot
        have hgt : k < 2 * (Finset.univ.filter fun t : Fin k => ¬ η' (embOf u hu t) = true).card :=
          by omega
        convert hgt using 3
        ext t
        dsimp only [s, B, e, G₀, eG₀, PairSite, eAll, eP₀] at hew₀ hlt_y ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv.symm_apply_apply,
          Equiv.symm_symm, Equiv.symm_apply_apply]
        simp only [partPairQuery, embOf, pairOf, hab, dite_true,
          hew₀, eAll, s, B, PairSite, Equiv.symm_symm]
        rw [compOracle_of_lt hlt_y]
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff]
        exact Iff.rfl
      · have hba : w₀ < u := lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hu)
        simp only [hab, hba, dite_false, dite_true, decide_eq_true_eq]
        have htot := card_filter_add_card_filter_not (fun t : Fin k => η' (embOf u hu t) = true)
        simp only [Fintype.card_fin] at htot
        have hgt : k < 2 * (Finset.univ.filter fun t : Fin k => ¬ η' (embOf u hu t) = true).card :=
          by omega
        convert hgt using 3
        ext t
        dsimp only [s, B, e, G₀, eG₀, PairSite, eAll, eP₀] at hew₀ hlt_y ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv.symm_apply_apply,
          Equiv.symm_symm, Equiv.symm_apply_apply]
        simp only [partPairQuery, embOf, pairOf, hab, dite_false,
          hew₀, eAll, s, B, PairSite, Equiv.symm_symm]
        rw [compOracle_of_le hlt_y.le]
        simp only [Bool.false_xor, Bool.eq_false_iff]
        exact Iff.rfl
    refine hmem_b₀ η fun u hu => ?_
    have hnot_u : η ∉ badAt u := hnot u hu
    dsimp only [badAt] at hnot_u
    split_ifs at hnot_u
    exact not_le.mp hnot_u
  rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply]
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
    (toOuterMeasure_ne_top _ _)).mpr (μ.toOuterMeasure.mono hsub_union)
  have hunion := toOuterMeasure_toReal_biUnion_finset_le μ (Finset.univ.erase w₀) badAt
  have hper : ∀ u ∈ Finset.univ.erase w₀,
      (μ.toOuterMeasure (badAt u)).toReal ≤ (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
    intro u hu'
    have hu : u ≠ w₀ := (Finset.mem_erase.mp hu').1
    have hμ_u : IsClairvoyantDist ε (μ.map (fun η t => η (embOf u hu t))) :=
      hμ.map_restrict (embOf u hu)
    have hmaj := clairvoyant_majority_error_le hε0 hε_half hμ_u
    rw [PMF.toOuterMeasure_map_apply] at hmaj
    dsimp only [badAt]
    split_ifs
    exact hmaj
  have hsum_le : ∑ u ∈ Finset.univ.erase w₀, (μ.toOuterMeasure (badAt u)).toReal ≤
      (g : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
    calc ∑ u ∈ Finset.univ.erase w₀, (μ.toOuterMeasure (badAt u)).toReal
        ≤ ∑ _u ∈ Finset.univ.erase w₀, (2 * Real.sqrt (ε * (1 - ε))) ^ k :=
          Finset.sum_le_sum hper
      _ = ((Finset.univ.erase w₀).card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (g : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) k)
          have h1 : (Finset.univ.erase w₀).card ≤ G₀.card := by
            have hce := Finset.card_erase_le (s := (Finset.univ : Finset (Fin G₀.card))) (a := w₀)
            rw [Finset.card_univ, Fintype.card_fin] at hce
            exact hce
          have h2 : G₀.card ≤ g := card_groupElems_le s g hg b₀
          exact_mod_cast le_trans h1 h2
  exact le_trans (le_trans hmono hunion) hsum_le

/-! ### Multi-Round Deterministic Schedule `multiRoundMax` -/

/-- Pick the minimum element of a nonempty `Finset (Fin n)`, or `fallback` if empty. -/
private noncomputable def pickElem {n : ℕ} (fallback : Fin n) (S : Finset (Fin n)) : Fin n :=
  if h : 0 < S.card then (S.orderIsoOfFin rfl ⟨0, h⟩).1 else fallback

private theorem pickElem_eq_of_mem_of_card_le_one {n : ℕ} (fallback : Fin n)
    {S : Finset (Fin n)} {m : Fin n} (hm : m ∈ S) (hc : S.card ≤ 1) :
    pickElem fallback S = m := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨m, hm⟩
  have hc1 : S.card = 1 := by omega
  unfold pickElem
  simp only [hpos, dite_true]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
  have hm_a : m = a := Finset.mem_singleton.mp (ha ▸ hm)
  have hmem := (S.orderIsoOfFin rfl ⟨0, hpos⟩).2
  have heq_a : (S.orderIsoOfFin rfl ⟨0, hpos⟩).1 = a := Finset.mem_singleton.mp (ha ▸ hmem)
  rw [heq_a, hm_a]

/-- Multi-round deterministic PNCT executing a list of `(groupSize, repetitions)` tournament rounds,
halting as soon as at most 1 candidate remains. -/
noncomputable def multiRoundMax {n : ℕ} (fallback : Fin n) :
    List (ℕ × ℕ) → Finset (Fin n) → ParallelDecisionTree (CompQuery n) (Fin n)
  | [], S => .leaf (pickElem fallback S)
  | (g, k) :: rest, S =>
    if S.card ≤ 1 then .leaf (pickElem fallback S)
    else ParallelDecisionTree.bindTree (partitionTrivMaxRound S g k) fun S' =>
      multiRoundMax fallback rest S'

/-- Deterministic size upper bound after executing `sched` starting from `m` candidates. -/
private def schedFinalSize : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | (g, _) :: rest, m => schedFinalSize rest (ceilDiv m g)

/-- Deterministic query upper bound for `multiRoundMax` starting from at most `m` candidates. -/
private def schedQueryBound : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (g, k) :: rest, m =>
    (if m ≤ 1 then 0 else k * (m * (g - 1) / 2)) + schedQueryBound rest (ceilDiv m g)

/-- Deterministic clairvoyant error upper bound for `multiRoundMax`. -/
private noncomputable def schedErrBound (ε : ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (g, k) :: rest => (g : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k + schedErrBound ε rest

theorem rounds_multiRoundMax_le {n : ℕ} (fallback : Fin n) :
    ∀ (sched : List (ℕ × ℕ)) (S : Finset (Fin n)),
      (multiRoundMax fallback sched S).rounds ≤ sched.length
  | [], _ => by simp [multiRoundMax]
  | (g, k) :: rest, S => by
    simp only [multiRoundMax, List.length_cons]
    split_ifs
    · simp
    · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _ (r := rest.length)
        (fun S' => rounds_multiRoundMax_le fallback rest S')) ?_
      rw [rounds_partitionTrivMaxRound]
      omega

private theorem queries_bindTree_partition_le {n : ℕ} (S : Finset (Fin n)) {g : ℕ} (hg : 0 < g)
    (k : ℕ) (f : Finset (Fin n) → ParallelDecisionTree (CompQuery n) (Fin n)) {q : ℕ}
    (hf : ∀ S' : Finset (Fin n), S'.card ≤ ceilDiv S.card g → (f S').queries ≤ q) :
    (ParallelDecisionTree.bindTree (partitionTrivMaxRound S g k) f).queries ≤
      k * (S.card * (g - 1) / 2) + q := by
  classical
  have hq_node := queries_partitionTrivMaxRound_le S hg k
  dsimp only [partitionTrivMaxRound] at hq_node ⊢
  simp only [ParallelDecisionTree.bindTree_node, ParallelDecisionTree.bindTree_leaf,
    ParallelDecisionTree.queries_node, ParallelDecisionTree.queries_leaf,
    Finset.sup_const, Finset.univ_nonempty, add_zero] at hq_node ⊢
  refine Nat.add_le_add hq_node ?_
  refine Finset.sup_le fun ans _ => hf _ ?_
  calc (Finset.univ.image _).card ≤ (Finset.univ : Finset (Fin (ceilDiv S.card g))).card :=
        Finset.card_image_le
    _ = ceilDiv S.card g := by simp

private theorem multiRoundMax_queries_le {n : ℕ} (fallback : Fin n) :
    ∀ (sched : List (ℕ × ℕ)) (m : ℕ) (S : Finset (Fin n)),
      (∀ p ∈ sched, 0 < p.1) → S.card ≤ m →
      (multiRoundMax fallback sched S).queries ≤ schedQueryBound sched m
  | [], _, _, _, _ => by simp [multiRoundMax, schedQueryBound]
  | (g, k) :: rest, m, S, hg, hcard => by
    have hg0 : 0 < g := hg (g, k) (by simp)
    have hrest_g : ∀ p ∈ rest, 0 < p.1 := fun p hp => hg p (by simp [hp])
    simp only [multiRoundMax, schedQueryBound]
    split_ifs with hS1 hm1
    · simp
    · simp
    · omega
    · refine le_trans (queries_bindTree_partition_le S hg0 k _
        (q := schedQueryBound rest (ceilDiv m g))
        fun S' hS' => multiRoundMax_queries_le fallback rest (ceilDiv m g) S' hrest_g
          (le_trans hS' (ceilDiv_mono hcard))) ?_
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left k (Nat.div_le_div_right (Nat.mul_le_mul_right _ hcard))) _

private theorem schedErrBound_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ sched : List (ℕ × ℕ), 0 ≤ schedErrBound ε sched
  | [] => le_rfl
  | (g, k) :: rest =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg g) (pow_nonneg (by positivity) k))
      (schedErrBound_nonneg hε0 hε1 rest)

private theorem multiRoundMax_error_le {n : ℕ} (fallback : Fin n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    {U : Type*} [LinearOrder U] {y : Fin n → U} (hy : Function.Injective y)
    {m_idx : Fin n} :
    ∀ (sched : List (ℕ × ℕ)) (m : ℕ) (S : Finset (Fin n)),
      (∀ p ∈ sched, 0 < p.1) →
      S.card ≤ m → schedFinalSize sched m ≤ 1 →
      m_idx ∈ S → (∀ i ∈ S, y i ≤ y m_idx) →
      ∀ μ : PMF ((multiRoundMax fallback sched S).Site → Bool), IsClairvoyantDist ε μ →
        ((ParallelDecisionTree.evalDist (multiRoundMax fallback sched S) (compOracle y) μ)
          |>.toOuterMeasure {j | j ≠ m_idx}).toReal ≤ schedErrBound ε sched
  | [], m, S, _, hcard, hfin, hmS, _, μ, _ => by
    have htree : multiRoundMax fallback [] S = .leaf (pickElem fallback S) := by rfl
    revert μ
    rw [htree]
    intro μ _
    rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply]
    have hpick : pickElem fallback S = m_idx :=
      pickElem_eq_of_mem_of_card_le_one fallback hmS (le_trans hcard hfin)
    simp [schedErrBound, hpick]
  | (g, k) :: rest, m, S, hg, hcard, hfin, hmS, hmax, μ, hμ => by
    have hg0 : 0 < g := hg (g, k) (by simp)
    have hrest_g : ∀ p ∈ rest, 0 < p.1 := fun p hp => hg p (by simp [hp])
    by_cases hS1 : S.card ≤ 1
    · have htree : multiRoundMax fallback ((g, k) :: rest) S = .leaf (pickElem fallback S) := by
        simp [multiRoundMax, hS1]
      revert μ hμ
      rw [htree]
      intro μ _
      rw [ParallelDecisionTree.evalDist_leaf, PMF.toOuterMeasure_pure_apply]
      have hpick : pickElem fallback S = m_idx :=
        pickElem_eq_of_mem_of_card_le_one fallback hmS hS1
      simp only [Set.mem_ofPred_eq, hpick, ne_eq, not_true_eq_false, ite_false, ENNReal.toReal_zero]
      exact schedErrBound_nonneg hε0 (by linarith) ((g, k) :: rest)
    · have htree : multiRoundMax fallback ((g, k) :: rest) S =
          ParallelDecisionTree.bindTree (partitionTrivMaxRound S g k) fun S' =>
            multiRoundMax fallback rest S' := by
        simp [multiRoundMax, hS1]
      have hδ₂ : 0 ≤ schedErrBound ε rest := schedErrBound_nonneg hε0 (by linarith) rest
      let G : Finset (Fin n) → Prop := fun S' => m_idx ∈ S' ∧ S' ⊆ S ∧ S'.card ≤ ceilDiv S.card g
      have hstep : ∀ S' : Finset (Fin n), G S' →
          ∀ μ₂ : PMF ((multiRoundMax fallback rest S').Site → Bool), IsClairvoyantDist ε μ₂ →
            ((ParallelDecisionTree.evalDist (multiRoundMax fallback rest S') (compOracle y) μ₂)
              |>.toOuterMeasure {j | j ≠ m_idx}).toReal ≤ schedErrBound ε rest := by
        intro S' ⟨hm', hsub', hcard'⟩ μ₂ hμ₂
        exact multiRoundMax_error_le fallback hε0 hε_half hy rest (ceilDiv m g) S' hrest_g
          (le_trans hcard' (ceilDiv_mono hcard)) hfin hm' (fun i hi => hmax i (hsub' hi)) μ₂ hμ₂
      revert μ hμ
      rw [htree]
      intro μ hμ
      obtain ⟨μ₁, hμ₁, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le hδ₂
        (partitionTrivMaxRound S g k) (fun S' => multiRoundMax fallback rest S')
        (compOracle y) G (fun j => j ≠ m_idx) hμ hstep
      have hround1 :
          ((ParallelDecisionTree.evalDist (partitionTrivMaxRound S g k) (compOracle y) μ₁)
            |>.toOuterMeasure {S' | ¬ G S'}).toReal ≤
            (g : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
        have hsub :
            (partitionTrivMaxRound S g k).evalWithNoise (compOracle y) ⁻¹' {S' | ¬ G S'} ⊆
            (partitionTrivMaxRound S g k).evalWithNoise (compOracle y) ⁻¹' {S' | m_idx ∉ S'} := by
          intro η hη
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, G] at hη ⊢
          have hsc := partitionTrivMaxRound_subset_and_card S hg0 k (compOracle y) η
          intro hm'
          exact hη ⟨hm', hsc.1, hsc.2⟩
        have hmono :
            ((ParallelDecisionTree.evalDist (partitionTrivMaxRound S g k) (compOracle y) μ₁)
              |>.toOuterMeasure {S' | ¬ G S'}).toReal ≤
            ((ParallelDecisionTree.evalDist (partitionTrivMaxRound S g k) (compOracle y) μ₁)
              |>.toOuterMeasure {S' | m_idx ∉ S'}).toReal := by
          rw [ParallelDecisionTree.evalDist_eq_map, PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_map_apply]
          exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _)
            (toOuterMeasure_ne_top _ _)).mpr (μ₁.toOuterMeasure.mono hsub)
        exact le_trans hmono
          (partitionTrivMaxRound_miss_max_le S hg0 k hε0 hε_half hy hmS hmax hμ₁)
      simp only [schedErrBound]
      linarith

/-! ### Two-Stage Shiloach–Vishkin Schedule and Theorem 1.2 -/

private def stage1Sched (W₁ h : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * h)).map fun i => (2, W₁ * (i + 2))

private def stage2Sched (W₁ L h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).map fun i => (2 ^ (2 ^ i), W₁ * L)

private theorem schedFinalSize_append (s₁ s₂ : List (ℕ × ℕ)) (m : ℕ) :
    schedFinalSize (s₁ ++ s₂) m = schedFinalSize s₂ (schedFinalSize s₁ m) := by
  induction s₁ generalizing m with
  | nil => rfl
  | cons p rest ih => exact ih (ceilDiv m p.1)

private theorem schedQueryBound_append (s₁ s₂ : List (ℕ × ℕ)) (m : ℕ) :
    schedQueryBound (s₁ ++ s₂) m =
      schedQueryBound s₁ m + schedQueryBound s₂ (schedFinalSize s₁ m) := by
  induction s₁ generalizing m with
  | nil => simp [schedQueryBound, schedFinalSize]
  | cons p rest ih =>
    simp only [List.cons_append, schedQueryBound, schedFinalSize, ih, add_assoc]

private theorem schedErrBound_append (ε : ℝ) (s₁ s₂ : List (ℕ × ℕ)) :
    schedErrBound ε (s₁ ++ s₂) = schedErrBound ε s₁ + schedErrBound ε s₂ := by
  induction s₁ with
  | nil => simp [schedErrBound]
  | cons p rest ih =>
    simp only [List.cons_append, schedErrBound, ih, add_assoc]

private theorem schedFinalSize_stage1 (W₁ : ℕ) :
    ∀ (t m : ℕ), schedFinalSize ((List.range t).map fun i => (2, W₁ * (i + 2))) m =
      ceilDiv m (2 ^ t)
  | 0, m => by
    simp only [List.range_zero, List.map_nil, schedFinalSize, pow_zero, ceilDiv]
    cases m <;> simp
  | t + 1, m => by
    rw [List.range_succ, List.map_append, List.map_singleton, schedFinalSize_append,
      schedFinalSize_stage1 W₁ t m, schedFinalSize, schedFinalSize,
      ceilDiv_ceilDiv m (2 ^ t) 2 (by positivity) two_pos, pow_succ]

private theorem schedFinalSize_stage2 (W₁ L : ℕ) :
    ∀ (t m : ℕ), schedFinalSize ((List.range t).map fun i => (2 ^ (2 ^ i), W₁ * L)) m =
      ceilDiv m (2 ^ (2 ^ t - 1))
  | 0, m => by
    simp only [List.range_zero, List.map_nil, schedFinalSize, pow_zero, Nat.sub_self, ceilDiv]
    cases m <;> simp
  | t + 1, m => by
    rw [List.range_succ, List.map_append, List.map_singleton, schedFinalSize_append,
      schedFinalSize_stage2 W₁ L t m, schedFinalSize, schedFinalSize,
      ceilDiv_ceilDiv m (2 ^ (2 ^ t - 1)) (2 ^ (2 ^ t)) (by positivity) (by positivity),
      ← pow_add]
    congr 2
    have hge1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 two_pos
    rw [pow_succ]
    omega

private theorem sq_le_four_mul_two_pow : ∀ L : ℕ, 1 ≤ L → L ^ 2 ≤ 4 * 2 ^ (L - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | 3, _ => by norm_num
  | L + 4, _ => by
    have ih := sq_le_four_mul_two_pow (L + 3) (by omega)
    have hsub1 : L + 4 - 1 = (L + 3 - 1) + 1 := by omega
    rw [hsub1, pow_succ 2]
    have hsq : (L + 4) ^ 2 ≤ 2 * (L + 3) ^ 2 := by nlinarith
    omega

private theorem sum_arith_geom_le (T : ℕ) :
    ∑ i ∈ Finset.range T, ((i + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1) ≤ 3 := by
  have hid : ∀ t : ℕ,
      ∑ i ∈ Finset.range t, ((i + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1) =
        3 - ((t + 3 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have hne : (2 : ℝ) ^ t ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) t).ne'
      field_simp [hne]
      ring
  rw [hid T]
  have hnn : 0 ≤ ((T + 3 : ℕ) : ℝ) / (2 : ℝ) ^ T := by positivity
  linarith

private theorem stage1_queries_le (W₁ : ℕ) (n : ℕ) :
    ∀ t : ℕ, (schedQueryBound ((List.range t).map fun i => (2, W₁ * (i + 2))) n : ℝ) ≤
      (W₁ : ℝ) * (3 * (n : ℝ) + ((t + 1) ^ 2 : ℕ)) := by
  intro t
  have hsum_eq : ∀ u : ℕ,
      (schedQueryBound ((List.range u).map fun i => (2, W₁ * (i + 2))) n : ℝ) ≤
        (W₁ : ℝ) * ∑ i ∈ Finset.range u,
          (((i + 2 : ℕ) : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (i + 1) + 1)) := by
    intro u
    induction u with
    | zero => simp [schedQueryBound]
    | succ u ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, schedQueryBound_append,
        schedFinalSize_stage1 W₁ u n, Nat.cast_add]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      have hlast : (schedQueryBound [(2, W₁ * (u + 2))] (ceilDiv n (2 ^ u)) : ℝ) ≤
          (W₁ : ℝ) * (((u + 2 : ℕ) : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (u + 1) + 1)) := by
        simp only [schedQueryBound, add_zero]
        split_ifs
        · simp only [Nat.cast_zero]; positivity
        · have h1 : ceilDiv n (2 ^ u) * (2 - 1) / 2 ≤ n / 2 ^ (u + 1) + 1 := by
            simp only [Nat.reduceSub, mul_one, ceilDiv]
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
            have hadd : n + 2 ^ u - 1 ≤ n + 2 ^ (u + 1) := by
              rw [pow_succ]; omega
            calc (n + 2 ^ u - 1) / 2 ^ (u + 1)
                ≤ (n + 2 ^ (u + 1)) / 2 ^ (u + 1) := Nat.div_le_div_right hadd
              _ = n / 2 ^ (u + 1) + 1 := Nat.add_div_right n (by positivity)
          have h2 : ((ceilDiv n (2 ^ u) * (2 - 1) / 2 : ℕ) : ℝ) ≤
              (n : ℝ) / (2 : ℝ) ^ (u + 1) + 1 := by
            have hcast : ((ceilDiv n (2 ^ u) * (2 - 1) / 2 : ℕ) : ℝ) ≤
                ((n / 2 ^ (u + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            have hdiv : ((n / 2 ^ (u + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (u + 1) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self n (2 ^ (u + 1))
            rw [Nat.cast_add, Nat.cast_one] at hcast
            linarith
          have h3 : ((W₁ * (u + 2) * (ceilDiv n (2 ^ u) * (2 - 1) / 2) : ℕ) : ℝ) =
              (W₁ : ℝ) * (((u + 2 : ℕ) : ℝ) * ((ceilDiv n (2 ^ u) * (2 - 1) / 2 : ℕ) : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
          rw [h3]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (Nat.cast_nonneg W₁)
      linarith
  have hnat_sum : ∀ u : ℕ, ∑ i ∈ Finset.range u, (i + 2) ≤ (u + 1) ^ 2 := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  calc (schedQueryBound ((List.range t).map fun i => (2, W₁ * (i + 2))) n : ℝ)
      ≤ (W₁ : ℝ) * ∑ i ∈ Finset.range t,
          (((i + 2 : ℕ) : ℝ) * ((n : ℝ) / (2 : ℝ) ^ (i + 1) + 1)) := hsum_eq t
    _ = (W₁ : ℝ) * ((n : ℝ) * (∑ i ∈ Finset.range t, ((i + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) +
          ∑ i ∈ Finset.range t, ((i + 2 : ℕ) : ℝ)) := by
        congr 1
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (W₁ : ℝ) * (3 * (n : ℝ) + ((t + 1) ^ 2 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg W₁)
        have h1 := sum_arith_geom_le t
        have h2 : ∑ i ∈ Finset.range t, ((i + 2 : ℕ) : ℝ) ≤ (((t + 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat_sum t
        nlinarith

private theorem stage2_queries_le (W₁ L m₀ : ℕ) :
    ∀ t : ℕ, schedQueryBound ((List.range t).map fun i => (2 ^ (2 ^ i), W₁ * L)) m₀ ≤
      t * (W₁ * L * (2 * m₀)) := by
  intro t
  induction t with
  | zero => simp [schedQueryBound]
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, schedQueryBound_append,
      schedFinalSize_stage2 W₁ L t m₀]
    have hlast :
        schedQueryBound [(2 ^ (2 ^ t), W₁ * L)] (ceilDiv m₀ (2 ^ (2 ^ t - 1))) ≤
          W₁ * L * (2 * m₀) := by
      simp only [schedQueryBound, add_zero]
      split_ifs with hle1
      · exact Nat.zero_le _
      · let d := 2 ^ (2 ^ t - 1)
        have hd_pos : 0 < d := by positivity
        have hg_eq : 2 ^ (2 ^ t) = 2 * d := by
          have hge1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 two_pos
          have : 2 ^ t = (2 ^ t - 1) + 1 := by omega
          rw [this, pow_succ']
        have hm₀_gt : d < m₀ := by
          by_contra hle
          have hle' : m₀ ≤ d := not_lt.mp hle
          have hcd : ceilDiv m₀ d ≤ 1 := by
            unfold ceilDiv
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega))
          exact hle1 hcd
        have hprod_le : ceilDiv m₀ d * (2 * d - 1) / 2 ≤ 2 * m₀ := by
          have h1 : ceilDiv m₀ d * d ≤ 2 * m₀ := by
            have hmul := Nat.div_mul_le_self (m₀ + d - 1) d
            change (m₀ + d - 1) / d * d ≤ 2 * m₀
            omega
          have h2 : ceilDiv m₀ d * (2 * d - 1) ≤ 2 * (ceilDiv m₀ d * d) := by
            calc ceilDiv m₀ d * (2 * d - 1) ≤ ceilDiv m₀ d * (2 * d) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (ceilDiv m₀ d * d) := by ring
          omega
        rw [hg_eq]
        exact Nat.mul_le_mul_left (W₁ * L) hprod_le
    have : (t + 1) * (W₁ * L * (2 * m₀)) = t * (W₁ * L * (2 * m₀)) + W₁ * L * (2 * m₀) := by ring
    omega

/-- **Theorem 1.2** (Goyal–Saks): for every `ε ∈ [0, 1/2)`, there are constants `C_r, C_q`
(depending on `ε`) such that for every `n ≥ 1`, there exists a deterministic PNCT `t` computing
`MAX_n` with error at most `1 / 4` in at most `C_r * (log_2(log_2(max 4 n)) + 1)` rounds and at most
`C_q * n` comparisons against every clairvoyant adversary (hence also under static adversaries and
in the random noise model). -/
theorem theorem_1_2_det_max_upper_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) :
    ∃ C_r C_q : ℕ, 0 < C_r ∧ 0 < C_q ∧
      ∀ (n : ℕ) (hn : 0 < n),
        ∃ t : ParallelDecisionTree (CompQuery n) (Fin n),
          (t.rounds : ℝ) ≤ (C_r : ℝ) * (Real.logb 2 (Real.logb 2 (max 4 (n : ℝ))) + 1) ∧
          t.queries ≤ C_q * n ∧
          DetPNCTComputesMaxClairvoyant hn ε (1 / 4) t ∧
          DetPNCTComputesMaxStatic hn ε (1 / 4) t ∧
          DetPNCTComputesMaxRandom hn ε (1 / 4) t := by
  let c : ℝ := 2 * Real.sqrt (ε * (1 - ε))
  have hc_lt1 : c < 1 := two_mul_sqrt_mul_one_sub_lt_one hε0 hε_half
  have hc_nn : 0 ≤ c := by positivity
  obtain ⟨W₁, hW₁_pos, hW₁⟩ : ∃ W₁ : ℕ, 0 < W₁ ∧ c ^ W₁ ≤ 1 / 16 := by
    obtain ⟨W, hW⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 16 by norm_num) hc_lt1
    exact ⟨W + 1, by omega, le_trans (pow_le_pow_of_le_one hc_nn hc_lt1.le (Nat.le_succ W)) hW.le⟩
  refine ⟨12, 480 * W₁ + 1, by omega, by omega, fun n hn => ?_⟩
  let fb : Fin n := ⟨0, hn⟩
  by_cases hn16 : n ≤ 16
  · -- Small `n ≤ 16`: single `trivMaxTree` round with `4 * W₁` repetitions
    let t := trivMaxTree (Finset.univ : Finset (Fin n)) fb (4 * W₁)
    have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (max 4 (n : ℝ))) := by
      have h4 : (4 : ℝ) ≤ max 4 (n : ℝ) := le_max_left 4 _
      have h2 : (2 : ℝ) ≤ Real.logb 2 (max 4 (n : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
        calc (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          _ ≤ max 4 (n : ℝ) := h4
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_zero]
      linarith
    have hrounds : (t.rounds : ℝ) ≤
        (12 : ℝ) * (Real.logb 2 (Real.logb 2 (max 4 (n : ℝ))) + 1) := by
      rw [rounds_trivMaxTree]; push_cast; linarith
    have hqueries : t.queries ≤ (480 * W₁ + 1) * n := by
      rw [queries_trivMaxTree, Finset.card_univ, Fintype.card_fin]
      have hpair : n * (n - 1) / 2 ≤ 8 * n := by
        have h1 : n - 1 ≤ 16 := by omega
        have h2 : n * (n - 1) ≤ n * 16 := Nat.mul_le_mul_left n h1
        omega
      calc (n * (n - 1) / 2) * (4 * W₁) ≤ (8 * n) * (4 * W₁) := Nat.mul_le_mul_right _ hpair
        _ = 32 * W₁ * n := by ring
        _ ≤ (480 * W₁ + 1) * n := Nat.mul_le_mul_right n (by omega)
    have hclair : DetPNCTComputesMaxClairvoyant hn ε (1 / 4) t := by
      intro U _ y hy μ hμ
      have herr := trivMaxTree_error_le Finset.univ fb (4 * W₁) hε0 hε_half hy
        (Finset.mem_univ (maxIdx hn y)) (fun i _ => le_apply_maxIdx hn y i) hμ
      rw [Finset.card_univ, Fintype.card_fin] at herr
      have hpow : c ^ (4 * W₁) ≤ (1 / 16 : ℝ) ^ 4 := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ 4
      have hn_r : (n : ℝ) ≤ 16 := by exact_mod_cast hn16
      calc _ ≤ (n : ℝ) * c ^ (4 * W₁) := herr
        _ ≤ 16 * (1 / 16 : ℝ) ^ 4 :=
            mul_le_mul hn_r hpow (pow_nonneg hc_nn _) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    exact ⟨t, hrounds, hqueries, hclair, hclair.toStatic (by linarith),
      DetPNCTComputesMaxStatic.toRandom hε0 (hclair.toStatic (by linarith))⟩
  · -- Main case `n > 16`: 2-stage Shiloach–Vishkin schedule
    push Not at hn16
    let L : ℕ := Nat.clog 2 n
    have hL5 : 5 ≤ L := by
      have h16 : (2 : ℕ) ^ 4 < n := by norm_num; omega
      have hle : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
      by_contra hlt
      have hL4 : L ≤ 4 := by omega
      have : 2 ^ L ≤ 2 ^ 4 := Nat.pow_le_pow_right two_pos hL4
      omega
    have hn_le_2L : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
    have h2Lm1_lt : 2 ^ (L - 1) < n := by
      have hpred : L - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hpred
    let h : ℕ := Nat.clog 2 L
    have hh_pos : 1 ≤ h := Nat.clog_pos (by norm_num) (by omega)
    have hL_le_2h : L ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) L
    have h2hm1_lt : 2 ^ (h - 1) < L := by
      have hpred : h - 1 < Nat.clog 2 L := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hpred
    let sched : List (ℕ × ℕ) := stage1Sched W₁ h ++ stage2Sched W₁ L h
    let t := multiRoundMax fb sched Finset.univ
    have hsched_g : ∀ p ∈ sched, 0 < p.1 := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · simp only [stage1Sched, List.mem_map] at hp1
        rcases hp1 with ⟨_, _, rfl⟩; exact two_pos
      · simp only [stage2Sched, List.mem_map] at hp2
        rcases hp2 with ⟨i, _, rfl⟩; positivity
    -- 1. Rounds bound: `3 * h ≤ 12 * (log_2 (log_2 n) + 1)`
    have hrounds : (t.rounds : ℝ) ≤
        (12 : ℝ) * (Real.logb 2 (Real.logb 2 (max 4 (n : ℝ))) + 1) := by
      have hlen : t.rounds ≤ 3 * h := by
        calc t.rounds ≤ sched.length := rounds_multiRoundMax_le fb sched Finset.univ
          _ = 3 * h := by
              simp only [sched, List.length_append, stage1Sched, stage2Sched, List.length_map,
                List.length_range]
              omega
      have hmax_eq : max (4 : ℝ) (n : ℝ) = (n : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 4 ≤ n))
      rw [hmax_eq]
      have hlogn : (L - 1 : ℝ) < Real.logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (L - 1 : ℕ) < (n : ℝ) := by exact_mod_cast h2Lm1_lt
        have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rwa [← Real.rpow_natCast, hsub] at this
      have hL_le : (L : ℝ) ≤ 2 * ((L : ℝ) - 1) := by
        have : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
        linarith
      have h2hm2 : (2 : ℝ) ^ (h - 1 : ℕ) / 2 < Real.logb 2 (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (h - 1 : ℕ) < (L : ℝ) := by exact_mod_cast h2hm1_lt
        linarith
      have hloglog : ((h - 1 : ℕ) : ℝ) - 1 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        have hpos_logn : 0 < Real.logb 2 (n : ℝ) := by
          have : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
          linarith
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) hpos_logn]
        have hpow : (2 : ℝ) ^ (((h - 1 : ℕ) : ℝ) - 1) = (2 : ℝ) ^ (h - 1 : ℕ) / 2 := by
          rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
        rwa [hpow]
      have hh_cast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub hh_pos, Nat.cast_one]
      have hlen_r : (t.rounds : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast hlen
      have hh1_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
      have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
        have h2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
          calc (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
            _ ≤ (n : ℝ) := h4
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_zero]
        linarith
      linarith
    -- 2. Final size bound: `schedFinalSize sched n ≤ 1`
    have hm2h_eq : schedFinalSize (stage1Sched W₁ h) n = ceilDiv n (2 ^ (2 * h)) :=
      schedFinalSize_stage1 W₁ (2 * h) n
    have hL2_le_4h : L ^ 2 ≤ 2 ^ (2 * h) := by
      have : 2 ^ (2 * h) = (2 ^ h) ^ 2 := by rw [mul_comm, pow_mul]
      rw [this]
      exact Nat.pow_le_pow_left hL_le_2h 2
    have hm2h_le : ceilDiv n (2 ^ (2 * h)) ≤ ceilDiv n (L ^ 2) := by
      set qL := ceilDiv n (L ^ 2)
      have hle : n ≤ qL * L ^ 2 := by
        have hpos : 0 < L ^ 2 := by positivity
        have hdiv := Nat.lt_div_mul_add (a := n + L ^ 2 - 1) hpos
        change n ≤ (n + L ^ 2 - 1) / L ^ 2 * L ^ 2
        omega
      have hmul : qL * L ^ 2 ≤ qL * 2 ^ (2 * h) := Nat.mul_le_mul_left _ hL2_le_4h
      have hpos4 : 0 < 2 ^ (2 * h) := by positivity
      have hlt : n + 2 ^ (2 * h) - 1 < (qL + 1) * 2 ^ (2 * h) := by
        have hring : (qL + 1) * 2 ^ (2 * h) = qL * 2 ^ (2 * h) + 2 ^ (2 * h) := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos4).mpr hlt)
    have hfinal : schedFinalSize sched n ≤ 1 := by
      rw [schedFinalSize_append, hm2h_eq]
      dsimp only [stage2Sched]
      rw [schedFinalSize_stage2 W₁ L h]
      have hle_den : ceilDiv n (2 ^ (2 * h)) ≤ 2 ^ (2 ^ h - 1) := by
        have h2Lm1_le : 2 ^ (L - 1) ≤ 2 ^ (2 ^ h - 1) :=
          Nat.pow_le_pow_right two_pos (by omega)
        have hL2_ge2 : 2 ≤ L ^ 2 := by nlinarith
        have hcd_le : ceilDiv n (L ^ 2) ≤ 2 ^ (L - 1) := by
          have hn_le : n ≤ 2 ^ (L - 1) * L ^ 2 := by
            have h2L : 2 ^ L = 2 ^ (L - 1) * 2 := by
              have : L = (L - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            have := Nat.mul_le_mul_left (2 ^ (L - 1)) hL2_ge2
            omega
          have hposL2 : 0 < L ^ 2 := by positivity
          have hlt : n + L ^ 2 - 1 < (2 ^ (L - 1) + 1) * L ^ 2 := by
            have : (2 ^ (L - 1) + 1) * L ^ 2 = 2 ^ (L - 1) * L ^ 2 + L ^ 2 := by ring
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hposL2).mpr hlt)
        exact le_trans (le_trans hm2h_le hcd_le) h2Lm1_le
      set m1 := ceilDiv n (2 ^ (2 * h))
      have hle_den' : m1 ≤ 2 ^ (2 ^ h - 1) := hle_den
      unfold ceilDiv
      have hd_pos : 0 < 2 ^ (2 ^ h - 1) := by positivity
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega))
    -- 3. Queries bound: `t.queries ≤ (480 * W₁ + 1) * n`
    have hqueries : t.queries ≤ (480 * W₁ + 1) * n := by
      dsimp only [t]
      have hq := multiRoundMax_queries_le fb sched n Finset.univ hsched_g (by simp)
      rw [schedQueryBound_append, hm2h_eq] at hq
      have hL2_le_4n : L ^ 2 ≤ 4 * n := by
        have h1 := sq_le_four_mul_two_pow L (by omega)
        omega
      have hh_le_L : h ≤ L := by
        have h2 : h - 1 < 2 ^ (h - 1) := Nat.lt_two_pow_self
        omega
      have hq1 : schedQueryBound (stage1Sched W₁ h) n ≤ 20 * W₁ * n := by
        dsimp only [stage1Sched]
        have hr := stage1_queries_le W₁ n (2 * h)
        have hsq : (2 * h + 1) ^ 2 ≤ 16 * n := by
          have h2hL : 2 * h + 1 ≤ 2 * L := by
            have h2 : h - 1 < 2 ^ (h - 1) := Nat.lt_two_pow_self
            have h3 : h ≤ L - 1 := by
              by_cases hh1 : h = 1
              · omega
              · have hpow : 2 ≤ 2 ^ (h - 1) := by
                  have : 1 ≤ h - 1 := by omega
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right two_pos this
                omega
            omega
          have hsq1 : (2 * h + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left h2hL 2
          have hsq2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
          omega
        have hr_le : (W₁ : ℝ) * (3 * (n : ℝ) + (((2 * h + 1) ^ 2 : ℕ) : ℝ)) ≤
            ((20 * W₁ * n : ℕ) : ℝ) := by
          have hsq_r : (((2 * h + 1) ^ 2 : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast hsq
          have h20 : ((20 * W₁ * n : ℕ) : ℝ) = 20 * (W₁ : ℝ) * (n : ℝ) := by push_cast; ring
          rw [h20]
          nlinarith
        exact_mod_cast le_trans hr hr_le
      have hq2 : schedQueryBound (stage2Sched W₁ L h) (ceilDiv n (2 ^ (2 * h))) ≤
          10 * W₁ * n := by
        dsimp only [stage2Sched]
        have hst2 := stage2_queries_le W₁ L (ceilDiv n (2 ^ (2 * h))) h
        have hcd_le : ceilDiv n (L ^ 2) ≤ n / L ^ 2 + 1 := by
          unfold ceilDiv
          have : n + L ^ 2 - 1 ≤ n + L ^ 2 := by omega
          calc (n + L ^ 2 - 1) / L ^ 2 ≤ (n + L ^ 2) / L ^ 2 := Nat.div_le_div_right this
            _ = n / L ^ 2 + 1 := Nat.add_div_right n (by positivity)
        have hm2h_bound : ceilDiv n (2 ^ (2 * h)) ≤ n / L ^ 2 + 1 := le_trans hm2h_le hcd_le
        have hmul_bound : h * (W₁ * L * (2 * ceilDiv n (2 ^ (2 * h)))) ≤ 10 * W₁ * n := by
          have hstep2 : h * L * (n / L ^ 2) ≤ n := by
            have h1 : h * L ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right L hh_le_L
            calc h * L * (n / L ^ 2) ≤ L ^ 2 * (n / L ^ 2) := Nat.mul_le_mul_right _ h1
              _ ≤ n := Nat.mul_div_le n (L ^ 2)
          have hstep3 : h * L ≤ 4 * n := by
            have h1 : h * L ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right L hh_le_L
            omega
          have hrewrite : h * (W₁ * L * (2 * (n / L ^ 2 + 1))) =
              W₁ * (2 * (h * L * (n / L ^ 2)) + 2 * (h * L)) := by ring
          calc h * (W₁ * L * (2 * ceilDiv n (2 ^ (2 * h))))
              ≤ h * (W₁ * L * (2 * (n / L ^ 2 + 1))) :=
                Nat.mul_le_mul_left h (Nat.mul_le_mul_left (W₁ * L)
                  (Nat.mul_le_mul_left 2 hm2h_bound))
            _ = W₁ * (2 * (h * L * (n / L ^ 2)) + 2 * (h * L)) := hrewrite
            _ ≤ W₁ * (2 * n + 2 * (4 * n)) := Nat.mul_le_mul_left W₁ (by omega)
            _ = 10 * W₁ * n := by ring
        exact le_trans hst2 hmul_bound
      have htot_q : 20 * W₁ * n + 10 * W₁ * n ≤ (480 * W₁ + 1) * n := by nlinarith
      exact le_trans hq (le_trans (Nat.add_le_add hq1 hq2) htot_q)
    -- 4. Clairvoyant error bound: `schedErrBound ε sched ≤ 1 / 4`
    have herr_bound : schedErrBound ε sched ≤ 1 / 4 := by
      rw [schedErrBound_append]
      have herr1 : schedErrBound ε (stage1Sched W₁ h) ≤ 1 / 8 := by
        dsimp only [stage1Sched]
        have hgen : ∀ u : ℕ,
            schedErrBound ε ((List.range u).map fun i => (2, W₁ * (i + 2))) ≤
              2 * ∑ i ∈ Finset.range u, (1 / 16 : ℝ) ^ (i + 2) := by
          intro u
          induction u with
          | zero => simp [schedErrBound]
          | succ u ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, schedErrBound_append]
            conv_rhs => rw [Finset.sum_range_succ, mul_add]
            simp only [schedErrBound, add_zero]
            have hpow : c ^ (W₁ * (u + 2)) ≤ (1 / 16 : ℝ) ^ (u + 2) := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ (u + 2)
            have hterm : ((2 : ℕ) : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ (W₁ * (u + 2)) ≤
                2 * (1 / 16 : ℝ) ^ (u + 2) := by
              push_cast
              exact mul_le_mul_of_nonneg_left hpow zero_le_two
            linarith
        have hgeom : ∑ i ∈ Finset.range (2 * h), (1 / 16 : ℝ) ^ (i + 2) ≤ 1 / 16 := by
          have h1 : ∑ i ∈ Finset.range (2 * h), (1 / 16 : ℝ) ^ (i + 2) =
              (1 / 256 : ℝ) * ∑ i ∈ Finset.range (2 * h), (1 / 16 : ℝ) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
          rw [h1, geom_sum_eq (by norm_num)]
          have hnn : 0 ≤ (1 / 16 : ℝ) ^ (2 * h) := by positivity
          have heq : (1 / 256 : ℝ) * (((1 / 16 : ℝ) ^ (2 * h) - 1) / (1 / 16 - 1)) =
              (1 / 240 : ℝ) * (1 - (1 / 16 : ℝ) ^ (2 * h)) := by ring
          linarith
        have := hgen (2 * h)
        linarith
      have herr2 : schedErrBound ε (stage2Sched W₁ L h) ≤ 1 / 8 := by
        dsimp only [stage2Sched]
        have hgen : ∀ u : ℕ, u ≤ h →
            schedErrBound ε ((List.range u).map fun i => (2 ^ (2 ^ i), W₁ * L)) ≤
              (u : ℝ) * (2 : ℝ) ^ (2 ^ (h - 1)) * (1 / 16 : ℝ) ^ L := by
          intro u hu
          induction u with
          | zero => simp [schedErrBound]
          | succ u ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, schedErrBound_append]
            simp only [schedErrBound, add_zero]
            have hih := ih (by omega)
            have hpow_g : (2 : ℕ) ^ (2 ^ u) ≤ 2 ^ (2 ^ (h - 1)) :=
              Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
            have hpow_g_r : ((2 ^ (2 ^ u) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ (h - 1)) := by
              exact_mod_cast hpow_g
            have hpow_c : c ^ (W₁ * L) ≤ (1 / 16 : ℝ) ^ L := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ L
            have hterm : ((2 ^ (2 ^ u) : ℕ) : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ (W₁ * L) ≤
                (2 : ℝ) ^ (2 ^ (h - 1)) * (1 / 16 : ℝ) ^ L :=
              mul_le_mul hpow_g_r hpow_c (pow_nonneg hc_nn _) (by positivity)
            rw [Nat.cast_add, Nat.cast_one]
            linarith
        have h1 := hgen h le_rfl
        have h2hm1_le : (2 : ℝ) ^ (2 ^ (h - 1)) ≤ (2 : ℝ) ^ L :=
          pow_le_pow_right₀ (by norm_num) h2hm1_lt.le
        have hh_le_2L : (h : ℝ) ≤ (2 : ℝ) ^ L := by
          have : h ≤ 2 ^ L := by
            have h2' : h - 1 < 2 ^ (h - 1) := Nat.lt_two_pow_self
            have h3' : L < 2 ^ L := Nat.lt_two_pow_self
            omega
          exact_mod_cast this
        have hprod : (h : ℝ) * (2 : ℝ) ^ (2 ^ (h - 1)) * (1 / 16 : ℝ) ^ L ≤ (1 / 4 : ℝ) ^ L := by
          have h1' : (h : ℝ) * (2 : ℝ) ^ (2 ^ (h - 1)) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ L :=
            mul_le_mul hh_le_2L h2hm1_le (by positivity) (by positivity)
          have heq : (2 : ℝ) ^ L * (2 : ℝ) ^ L * (1 / 16 : ℝ) ^ L = (1 / 4 : ℝ) ^ L := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have hmul := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ (1 / 16 : ℝ) ^ L)
          linarith
        have h4L : (1 / 4 : ℝ) ^ L ≤ (1 / 4 : ℝ) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hL5
        linarith
      linarith
    have hclair : DetPNCTComputesMaxClairvoyant hn ε (1 / 4) t := by
      intro U _ y hy μ hμ
      have herr := multiRoundMax_error_le fb hε0 hε_half hy sched n Finset.univ hsched_g
        (by simp) hfinal (Finset.mem_univ (maxIdx hn y))
        (fun i _ => le_apply_maxIdx hn y i) μ hμ
      exact le_trans herr herr_bound
    exact ⟨t, hrounds, hqueries, hclair, hclair.toStatic (by linarith),
      DetPNCTComputesMaxStatic.toRandom hε0 (hclair.toStatic (by linarith))⟩

end Papers.toc_v006a006
