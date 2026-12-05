module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Dehghan Nezhad, Mehdi Nadjafikhah,
   Seyed Mohammad Moosavi Nejad, "The algebraic hyperstructure of elementary particles in
   physical theory", arXiv:1008.0772 (v1), https://arxiv.org/abs/1008.0772v1, DOI:
   https://doi.org/10.1007/s12648-012-0151-x. Original paper copyright (c) 2010 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1008_0772.Subgroups

import Mathlib.Tactic.FinCases

/-!
# Inclusion Lattice of $H_v$-Subgroups of Leptons (`arXiv:1008.0772v1`)

This module formalizes `Conclusion 5.7` of `arXiv:1008.0772v1`, proving all 467 proper inclusions
`L^k_i < L^m_j` across orders 1, 2, 3, 4, and 6, proving that these 467 pairs exhaust every proper
inclusion among all 75 $H_v$-subgroups of `(Lepton, leptonTableOp)`, and demonstrating the three
false inclusions under the printed `L^3_8 = {e^+, \nu_\mu, \nu_e}` entry.

## Main declarations
- `Papers.arxiv_1008_0772.order1InclusionPairs`,
  `Papers.arxiv_1008_0772.order2InclusionPairs`,
  `Papers.arxiv_1008_0772.order3InclusionPairs`,
  `Papers.arxiv_1008_0772.order4InclusionPairs`,
  `Papers.arxiv_1008_0772.order6InclusionPairs`,
  `Papers.arxiv_1008_0772.conclusion5_7Pairs`: exact lists of all 202 + 188 + 44 + 25 + 8 = 467
  proper inclusions in Conclusion 5.7.
- `Papers.arxiv_1008_0772.conclusion5_7Pairs_lengths`: exact counts (202, 188, 44, 25, 8, and 467)
  and duplicate-freeness of `conclusion5_7Pairs`.
- `Papers.arxiv_1008_0772.hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs`,
  `Papers.arxiv_1008_0772.hvSubgroup_lt_iff_mem_conclusion5_7Pairs`: complete iff
  characterization `hvSubgroupAt i < hvSubgroupAt j ↔ (i, j) ∈ conclusion5_7Pairs` across all
  `75 × 75 = 5625` pairs of $H_v$-subgroups.
- `Papers.arxiv_1008_0772.forall_mem_conclusion5_7Pairs_lt`: every listed pair `(i, j)`
  satisfies `hvSubgroupAt i < hvSubgroupAt j`.
- `Papers.arxiv_1008_0772.order1_inclusion_iff`,
  `Papers.arxiv_1008_0772.order2_inclusion_iff`,
  `Papers.arxiv_1008_0772.order3_inclusion_iff`,
  `Papers.arxiv_1008_0772.order4_inclusion_iff`,
  `Papers.arxiv_1008_0772.order6_inclusion_iff`,
  `Papers.arxiv_1008_0772.order12_not_lt`: order-by-order iff characterizations for parts
  (i)–(v) of Conclusion 5.7.
- `Papers.arxiv_1008_0772.conclusion5_7_printed_L3_8_counterexamples`: counterexamples showing
  that `L^1_{12} ⊂ L^3_8`, `L^2_9 ⊂ L^3_8`, and `L^2_{29} ⊂ L^3_8` fail under the printed
  `{e^+, \nu_\mu, \nu_e}` set, while all three hold under repaired `L^3_8`.

## Source correspondence
- `arXiv:1008.0772v1`, Section 5, Conclusion 5.7.

## Formalization Notes
- Under the printed `L^3_8 = {e^+, \nu_\mu, \nu_e}` of Theorem 5.6(4), the three inclusions
  `L^1_{12} ⊂ L^3_8`, `L^2_9 ⊂ L^3_8`, and `L^2_{29} ⊂ L^3_8` asserted in Conclusion 5.7 fail
  because `\nu_\tau ∉ {e^+, \nu_\mu, \nu_e}`. With `L^3_8 = {e^+, \nu_\mu, \nu_\tau}`,
  all 467 inclusions hold and exhaust all proper inclusions among the 75 $H_v$-subgroups.
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

open Hyperop

/-! ### Section 1: Explicit Inclusion Lists (Conclusion 5.7) -/

/-- First half of `order1InclusionPairs` (indices `0..5`). -/
def order1InclusionPairsLo : List (Fin 75 × Fin 75) :=
  [
    (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 41), (0, 42), (0, 43), (0, 44), (0, 57),
    (0, 58), (0, 59), (0, 60), (0, 66), (0, 67), (0, 68), (0, 69), (0, 70), (0, 74), (1, 17),
    (1, 18), (1, 19), (1, 20), (1, 45), (1, 46), (1, 47), (1, 48), (1, 61), (1, 71), (1, 72),
    (1, 73), (1, 74), (2, 12), (2, 21), (2, 22), (2, 23), (2, 24), (2, 41), (2, 42), (2, 49),
    (2, 50), (2, 57), (2, 62), (2, 63), (2, 66), (2, 67), (2, 68), (2, 74), (3, 17), (3, 25),
    (3, 26), (3, 27), (3, 28), (3, 45), (3, 46), (3, 51), (3, 52), (3, 58), (3, 61), (3, 64),
    (3, 65), (3, 69), (3, 70), (3, 71), (3, 72), (3, 73), (3, 74), (4, 13), (4, 21), (4, 29),
    (4, 30), (4, 31), (4, 41), (4, 43), (4, 49), (4, 53), (4, 59), (4, 62), (4, 64), (4, 66),
    (4, 67), (4, 69), (4, 71), (4, 74), (5, 18), (5, 25), (5, 32), (5, 33), (5, 34), (5, 45),
    (5, 47), (5, 51), (5, 54), (5, 60), (5, 63), (5, 65), (5, 68), (5, 70), (5, 72), (5, 73),
    (5, 74)
  ]

/-- Second half of `order1InclusionPairs` (indices `6..11`). -/
def order1InclusionPairsHi : List (Fin 75 × Fin 75) :=
  [
    (6, 22), (6, 29), (6, 35), (6, 36), (6, 49), (6, 50), (6, 53), (6, 55), (6, 61),
    (6, 66), (6, 71), (6, 72), (6, 74), (7, 14), (7, 26), (7, 30), (7, 35), (7, 37), (7, 43),
    (7, 44), (7, 53), (7, 55), (7, 58), (7, 61), (7, 64), (7, 65), (7, 66), (7, 69), (7, 70),
    (7, 71), (7, 72), (7, 74), (8, 15), (8, 23), (8, 32), (8, 36), (8, 37), (8, 42), (8, 44),
    (8, 50), (8, 55), (8, 60), (8, 63), (8, 65), (8, 66), (8, 68), (8, 70), (8, 72), (8, 74),
    (9, 16), (9, 27), (9, 33), (9, 38), (9, 39), (9, 51), (9, 52), (9, 54), (9, 56), (9, 57),
    (9, 58), (9, 59), (9, 60), (9, 67), (9, 68), (9, 69), (9, 70), (9, 73), (9, 74), (10, 19),
    (10, 24), (10, 34), (10, 38), (10, 40), (10, 47), (10, 48), (10, 54), (10, 56), (10, 57),
    (10, 62), (10, 63), (10, 67), (10, 68), (10, 73), (10, 74), (11, 20), (11, 28), (11, 31),
    (11, 39), (11, 40), (11, 46), (11, 48), (11, 52), (11, 56), (11, 59), (11, 62), (11, 64),
    (11, 67), (11, 69), (11, 71), (11, 73), (11, 74)
  ]

/-- All 202 proper inclusions `L^1_a < L^m_b` starting from order-1 $H_v$-subgroups. -/
def order1InclusionPairs : List (Fin 75 × Fin 75) :=
  order1InclusionPairsLo ++ order1InclusionPairsHi

/-- First half of `order2InclusionPairs` (indices `12..25`). -/
def order2InclusionPairsLo : List (Fin 75 × Fin 75) :=
  [
    (12, 41), (12, 42), (12, 57), (12, 66), (12, 67), (12, 68), (12, 74), (13, 41), (13, 43),
    (13, 59), (13, 66), (13, 67), (13, 69), (13, 74), (14, 43), (14, 44), (14, 58), (14, 66),
    (14, 69), (14, 70), (14, 74), (15, 42), (15, 44), (15, 60), (15, 66), (15, 68), (15, 70),
    (15, 74), (16, 57), (16, 58), (16, 59), (16, 60), (16, 67), (16, 68), (16, 69), (16, 70),
    (16, 74), (17, 45), (17, 46), (17, 61), (17, 71), (17, 72), (17, 73), (17, 74), (18, 45),
    (18, 47), (18, 72), (18, 73), (18, 74), (19, 47), (19, 48), (19, 73), (19, 74), (20, 46),
    (20, 48), (20, 71), (20, 73), (20, 74), (21, 41), (21, 49), (21, 62), (21, 66), (21, 67),
    (21, 74), (22, 49), (22, 50), (22, 66), (22, 74), (23, 42), (23, 50), (23, 63), (23, 66),
    (23, 68), (23, 74), (24, 57), (24, 62), (24, 63), (24, 67), (24, 68), (24, 74), (25, 45),
    (25, 51), (25, 65), (25, 70), (25, 72), (25, 73), (25, 74)
  ]

/-- Second half of `order2InclusionPairs` (indices `26..40`). -/
def order2InclusionPairsHi : List (Fin 75 × Fin 75) :=
  [
    (26, 58), (26, 61), (26, 64), (26, 65), (26, 69), (26, 70), (26, 71), (26, 72), (26, 74),
    (27, 51), (27, 52), (27, 58), (27, 69), (27, 70), (27, 73), (27, 74), (28, 46), (28, 52),
    (28, 64), (28, 69), (28, 71), (28, 73), (28, 74), (29, 49), (29, 53), (29, 66), (29, 71),
    (29, 74), (30, 43), (30, 53), (30, 64), (30, 66), (30, 69), (30, 71), (30, 74), (31, 59),
    (31, 62), (31, 64), (31, 67), (31, 69), (31, 71), (31, 74), (32, 60), (32, 63), (32, 65),
    (32, 68), (32, 70), (32, 72), (32, 74), (33, 51), (33, 54), (33, 60), (33, 68), (33, 70),
    (33, 73), (33, 74), (34, 47), (34, 54), (34, 63), (34, 68), (34, 73), (34, 74), (35, 53),
    (35, 55), (35, 61), (35, 66), (35, 71), (35, 72), (35, 74), (36, 50), (36, 55), (36, 66),
    (36, 72), (36, 74), (37, 44), (37, 55), (37, 65), (37, 66), (37, 70), (37, 72), (37, 74),
    (38, 54), (38, 56), (38, 57), (38, 67), (38, 68), (38, 73), (38, 74), (39, 52), (39, 56),
    (39, 59), (39, 67), (39, 69), (39, 73), (39, 74), (40, 48), (40, 56), (40, 62), (40, 67),
    (40, 73), (40, 74)
  ]

/-- All 188 proper inclusions `L^2_a < L^m_b` starting from order-2 $H_v$-subgroups. -/
def order2InclusionPairs : List (Fin 75 × Fin 75) :=
  order2InclusionPairsLo ++ order2InclusionPairsHi

/-- All 44 proper inclusions `L^3_a < L^m_b` starting from order-3 $H_v$-subgroups. -/
def order3InclusionPairs : List (Fin 75 × Fin 75) :=
  [
    (41, 66), (41, 67), (41, 74), (42, 66), (42, 68), (42, 74), (43, 66), (43, 69), (43, 74),
    (44, 66), (44, 70), (44, 74), (45, 72), (45, 73), (45, 74), (46, 71), (46, 73), (46, 74),
    (47, 73), (47, 74), (48, 73), (48, 74), (49, 66), (49, 74), (50, 66), (50, 74), (51, 70),
    (51, 73), (51, 74), (52, 69), (52, 73), (52, 74), (53, 66), (53, 71), (53, 74), (54, 68),
    (54, 73), (54, 74), (55, 66), (55, 72), (55, 74), (56, 67), (56, 73), (56, 74)
  ]

/-- All 25 proper inclusions `L^4_a < L^m_b` starting from order-4 $H_v$-subgroups. -/
def order4InclusionPairs : List (Fin 75 × Fin 75) :=
  [
    (57, 67), (57, 68), (57, 74), (58, 69), (58, 70), (58, 74), (59, 67), (59, 69), (59, 74),
    (60, 68), (60, 70), (60, 74), (61, 71), (61, 72), (61, 74), (62, 67), (62, 74), (63, 68),
    (63, 74), (64, 69), (64, 71), (64, 74), (65, 70), (65, 72), (65, 74)
  ]

/-- All 8 proper inclusions `L^6_a < L12` starting from order-6 $H_v$-subgroups. -/
def order6InclusionPairs : List (Fin 75 × Fin 75) :=
  [
    (66, 74), (67, 74), (68, 74), (69, 74), (70, 74), (71, 74), (72, 74), (73, 74)
  ]

/-- Complete list of all 467 proper inclusions `hvSubgroupAt i < hvSubgroupAt j`
asserted in Conclusion 5.7. -/
def conclusion5_7Pairs : List (Fin 75 × Fin 75) :=
  order1InclusionPairs ++
    (order2InclusionPairs ++
      (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs)))

/-- Boolean membership check for a pair `(i, j) : Fin 75 × Fin 75` in a list of pairs. -/
def inFinPairListBool (p : Fin 75 × Fin 75) : List (Fin 75 × Fin 75) → Bool
  | [] => false
  | q :: qs =>
    if (p.1.val == q.1.val) && (p.2.val == q.2.val) then true else inFinPairListBool p qs

@[simp] private lemma inFinPairListBool_eq_true {p : Fin 75 × Fin 75} :
    ∀ l : List (Fin 75 × Fin 75), inFinPairListBool p l = true ↔ p ∈ l
  | [] => by simp [inFinPairListBool]
  | q :: qs => by
    simp only [inFinPairListBool, List.mem_cons]
    by_cases hpq : ((p.1.val == q.1.val) && (p.2.val == q.2.val)) = true
    · have heq : p = q := by
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpq
        exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
      simp [heq]
    · have hne : p ≠ q := fun heq ↦ hpq (by simp [heq])
      simp [hpq, hne, inFinPairListBool_eq_true qs]

private lemma all_append_eq_true {α : Type*} (l₁ l₂ : List α) (p : α → Bool)
    (h1 : l₁.all p = true) (h2 : l₂.all p = true) : (l₁ ++ l₂).all p = true := by
  simp [List.all_append, h1, h2]

private lemma nodup_append_of_bounds {l₁ l₂ : List (Fin 75 × Fin 75)} (b : Nat)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hb1 : (l₁.all fun p ↦ decide (p.1.val < b)) = true)
    (hb2 : (l₂.all fun p ↦ decide (b ≤ p.1.val)) = true) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  rw [List.all_eq_true] at hb1 hb2
  have hlt : x.1.val < b := of_decide_eq_true (hb1 x hx)
  have hge : b ≤ x.1.val := of_decide_eq_true (hb2 x hy)
  omega

private lemma order1InclusionPairs_nodup : order1InclusionPairs.Nodup :=
  nodup_append_of_bounds 6 (by decide) (by decide) (by decide) (by decide)

private lemma order2InclusionPairs_nodup : order2InclusionPairs.Nodup :=
  nodup_append_of_bounds 26 (by decide) (by decide) (by decide) (by decide)

private lemma conclusion5_7Pairs_nodup : conclusion5_7Pairs.Nodup := by
  have h46 : (order4InclusionPairs ++ order6InclusionPairs).Nodup :=
    nodup_append_of_bounds 66 (by decide) (by decide) (by decide) (by decide)
  have h346 : (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs)).Nodup :=
    nodup_append_of_bounds 57 (by decide) h46 (by decide)
      (all_append_eq_true _ _ _ (by decide) (by decide))
  have h2346 : (order2InclusionPairs ++
      (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs))).Nodup :=
    nodup_append_of_bounds 41 order2InclusionPairs_nodup h346
      (all_append_eq_true _ _ _ (by decide) (by decide))
      (all_append_eq_true _ _ _ (by decide) (all_append_eq_true _ _ _ (by decide) (by decide)))
  exact nodup_append_of_bounds 12 order1InclusionPairs_nodup h2346
    (all_append_eq_true _ _ _ (by decide) (by decide))
    (all_append_eq_true _ _ _ (all_append_eq_true _ _ _ (by decide) (by decide))
      (all_append_eq_true _ _ _ (by decide) (all_append_eq_true _ _ _ (by decide) (by decide))))

/-- Exact counts of the five order-grouped inclusion lists (`202, 188, 44, 25, 8`) and
duplicate-freeness of all `467` proper inclusions. -/
theorem conclusion5_7Pairs_lengths :
    order1InclusionPairs.length = 202 ∧
    order2InclusionPairs.length = 188 ∧
    order3InclusionPairs.length = 44 ∧
    order4InclusionPairs.length = 25 ∧
    order6InclusionPairs.length = 8 ∧
    conclusion5_7Pairs.length = 467 ∧
    conclusion5_7Pairs.Nodup := by
  have hlo1 : order1InclusionPairsLo.length = 101 := by decide
  have hhi1 : order1InclusionPairsHi.length = 101 := by decide
  have ho1 : order1InclusionPairs.length = 202 := by
    rw [order1InclusionPairs, List.length_append, hlo1, hhi1]
  have hlo2 : order2InclusionPairsLo.length = 87 := by decide
  have hhi2 : order2InclusionPairsHi.length = 101 := by decide
  have ho2 : order2InclusionPairs.length = 188 := by
    rw [order2InclusionPairs, List.length_append, hlo2, hhi2]
  have ho3 : order3InclusionPairs.length = 44 := by decide
  have ho4 : order4InclusionPairs.length = 25 := by decide
  have ho6 : order6InclusionPairs.length = 8 := by decide
  have hconc : conclusion5_7Pairs.length = 467 := by
    rw [conclusion5_7Pairs, List.length_append, List.length_append, List.length_append,
      List.length_append, ho1, ho2, ho3, ho4, ho6]
  exact ⟨ho1, ho2, ho3, ho4, ho6, hconc, conclusion5_7Pairs_nodup⟩

/-! ### Section 2: Exhaustive Equivalence Across All `5625` Subgroup Pairs -/

/-- Order-dispatched Boolean membership check for `conclusion5_7Pairs`. -/
def inConclusion5_7Bool (p : Fin 75 × Fin 75) : Bool :=
  if p.1.val < 6 then inFinPairListBool p order1InclusionPairsLo
  else if p.1.val < 12 then inFinPairListBool p order1InclusionPairsHi
  else if p.1.val < 26 then inFinPairListBool p order2InclusionPairsLo
  else if p.1.val < 41 then inFinPairListBool p order2InclusionPairsHi
  else if p.1.val < 57 then inFinPairListBool p order3InclusionPairs
  else if p.1.val < 66 then inFinPairListBool p order4InclusionPairs
  else inFinPairListBool p order6InclusionPairs

private lemma not_mem_of_all_fst_lt {l : List (Fin 75 × Fin 75)} (b : Nat)
    (hb : (l.all fun q ↦ decide (q.1.val < b)) = true)
    {p : Fin 75 × Fin 75} (hp : b ≤ p.1.val) : p ∉ l := by
  rw [List.all_eq_true] at hb
  intro hmem
  have hlt : p.1.val < b := of_decide_eq_true (hb p hmem)
  omega

private lemma not_mem_of_all_fst_ge {l : List (Fin 75 × Fin 75)} (b : Nat)
    (hb : (l.all fun q ↦ decide (b ≤ q.1.val)) = true)
    {p : Fin 75 × Fin 75} (hp : p.1.val < b) : p ∉ l := by
  rw [List.all_eq_true] at hb
  intro hmem
  have hge : b ≤ p.1.val := of_decide_eq_true (hb p hmem)
  omega

private lemma ite_inFinPairListBool_append (l₁ l₂ : List (Fin 75 × Fin 75)) (b : Nat)
    (hb1 : (l₁.all fun q ↦ decide (q.1.val < b)) = true)
    (hb2 : (l₂.all fun q ↦ decide (b ≤ q.1.val)) = true)
    (p : Fin 75 × Fin 75) :
    (if p.1.val < b then inFinPairListBool p l₁ else inFinPairListBool p l₂) =
      inFinPairListBool p (l₁ ++ l₂) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hp : p.1.val < b
  · have hnot : p ∉ l₂ := not_mem_of_all_fst_ge b hb2 hp
    simp only [hp, ↓reduceIte, inFinPairListBool_eq_true, List.mem_append, hnot, or_false]
  · have hnot : p ∉ l₁ := not_mem_of_all_fst_lt b hb1 (by omega)
    simp only [hp, ↓reduceIte, inFinPairListBool_eq_true, List.mem_append, hnot, false_or]

private lemma inOrder1Bool_eq (p : Fin 75 × Fin 75) :
    (if p.1.val < 6 then inFinPairListBool p order1InclusionPairsLo
      else inFinPairListBool p order1InclusionPairsHi) =
      inFinPairListBool p order1InclusionPairs :=
  ite_inFinPairListBool_append order1InclusionPairsLo order1InclusionPairsHi
    6 (by decide) (by decide) p

private lemma inOrder2Bool_eq (p : Fin 75 × Fin 75) :
    (if p.1.val < 26 then inFinPairListBool p order2InclusionPairsLo
      else inFinPairListBool p order2InclusionPairsHi) =
      inFinPairListBool p order2InclusionPairs :=
  ite_inFinPairListBool_append order2InclusionPairsLo order2InclusionPairsHi
    26 (by decide) (by decide) p

private lemma inConclusion5_7Bool_eq_true (p : Fin 75 × Fin 75) :
    inConclusion5_7Bool p = true ↔ p ∈ conclusion5_7Pairs := by
  rw [← inFinPairListBool_eq_true]
  have hb46 : ((order4InclusionPairs ++ order6InclusionPairs).all
      fun q ↦ decide (57 ≤ q.1.val)) = true :=
    all_append_eq_true _ _ _ (by decide) (by decide)
  have hb346 : ((order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs)).all
      fun q ↦ decide (41 ≤ q.1.val)) = true :=
    all_append_eq_true _ _ _ (by decide) hb46
  have hb2 : (order2InclusionPairs.all fun q ↦ decide (12 ≤ q.1.val)) = true :=
    all_append_eq_true _ _ _ (by decide) (by decide)
  have hb2346 : ((order2InclusionPairs ++
      (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs))).all
      fun q ↦ decide (12 ≤ q.1.val)) = true :=
    all_append_eq_true _ _ _ hb2 hb346
  have hb1 : (order1InclusionPairs.all fun q ↦ decide (q.1.val < 12)) = true :=
    all_append_eq_true _ _ _ (by decide) (by decide)
  have hb2_lt : (order2InclusionPairs.all fun q ↦ decide (q.1.val < 41)) = true :=
    all_append_eq_true _ _ _ (by decide) (by decide)
  have h46 := ite_inFinPairListBool_append
    order4InclusionPairs order6InclusionPairs 66 (by decide) (by decide) p
  have h346 := ite_inFinPairListBool_append
    order3InclusionPairs (order4InclusionPairs ++ order6InclusionPairs)
    57 (by decide) hb46 p
  have h2346 := ite_inFinPairListBool_append
    order2InclusionPairs (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs))
    41 hb2_lt hb346 p
  have h12346 := ite_inFinPairListBool_append
    order1InclusionPairs
    (order2InclusionPairs ++
      (order3InclusionPairs ++ (order4InclusionPairs ++ order6InclusionPairs)))
    12 hb1 hb2346 p
  have hconc : inConclusion5_7Bool p = inFinPairListBool p conclusion5_7Pairs := by
    by_cases h1 : p.1.val < 6
    · have h1' : p.1.val < 12 := by omega
      have ho1 := inOrder1Bool_eq p
      simp only [inConclusion5_7Bool, h1, ↓reduceIte]
      simp only [h1, ↓reduceIte] at ho1
      simp only [h1', ↓reduceIte] at h12346
      exact ho1.trans h12346
    · by_cases h2 : p.1.val < 12
      · have ho1 := inOrder1Bool_eq p
        simp only [inConclusion5_7Bool, h1, h2, ↓reduceIte]
        simp only [h1, ↓reduceIte] at ho1
        simp only [h2, ↓reduceIte] at h12346
        exact ho1.trans h12346
      · by_cases h3 : p.1.val < 26
        · have h3' : p.1.val < 41 := by omega
          have ho2 := inOrder2Bool_eq p
          simp only [inConclusion5_7Bool, h1, h2, h3, ↓reduceIte]
          simp only [h3, ↓reduceIte] at ho2
          simp only [h3', ↓reduceIte] at h2346
          simp only [h2, ↓reduceIte] at h12346
          exact ho2.trans (h2346.trans h12346)
        · by_cases h4 : p.1.val < 41
          · have ho2 := inOrder2Bool_eq p
            simp only [inConclusion5_7Bool, h1, h2, h3, h4, ↓reduceIte]
            simp only [h3, ↓reduceIte] at ho2
            simp only [h4, ↓reduceIte] at h2346
            simp only [h2, ↓reduceIte] at h12346
            exact ho2.trans (h2346.trans h12346)
          · simp only [inConclusion5_7Bool, h1, h2, h3, h4, ↓reduceIte]
            simp only [h4, ↓reduceIte] at h2346
            simp only [h2, ↓reduceIte] at h12346
            rw [h46, h346, h2346, h12346]
            rfl
  rw [hconc]

private lemma lt_check_0 (j₁ : Fin 5) :
    ∀ i₂ j₂ : Fin 15,
      (isSubgroupSsubsetBool ⟨0 * 15 + i₂.val, by omega⟩
          ⟨j₁.val * 15 + j₂.val, by omega⟩ ==
        inConclusion5_7Bool (⟨0 * 15 + i₂.val, by omega⟩,
          ⟨j₁.val * 15 + j₂.val, by omega⟩)) = true := by
  fin_cases j₁ <;> decide

private lemma lt_check_1 (j₁ : Fin 5) :
    ∀ i₂ j₂ : Fin 15,
      (isSubgroupSsubsetBool ⟨1 * 15 + i₂.val, by omega⟩
          ⟨j₁.val * 15 + j₂.val, by omega⟩ ==
        inConclusion5_7Bool (⟨1 * 15 + i₂.val, by omega⟩,
          ⟨j₁.val * 15 + j₂.val, by omega⟩)) = true := by
  fin_cases j₁ <;> decide

private lemma lt_check_2 (j₁ : Fin 5) :
    ∀ i₂ j₂ : Fin 15,
      (isSubgroupSsubsetBool ⟨2 * 15 + i₂.val, by omega⟩
          ⟨j₁.val * 15 + j₂.val, by omega⟩ ==
        inConclusion5_7Bool (⟨2 * 15 + i₂.val, by omega⟩,
          ⟨j₁.val * 15 + j₂.val, by omega⟩)) = true := by
  fin_cases j₁ <;> decide

private lemma lt_check_3 (j₁ : Fin 5) :
    ∀ i₂ j₂ : Fin 15,
      (isSubgroupSsubsetBool ⟨3 * 15 + i₂.val, by omega⟩
          ⟨j₁.val * 15 + j₂.val, by omega⟩ ==
        inConclusion5_7Bool (⟨3 * 15 + i₂.val, by omega⟩,
          ⟨j₁.val * 15 + j₂.val, by omega⟩)) = true := by
  fin_cases j₁ <;> decide

private lemma lt_check_4 (j₁ : Fin 5) :
    ∀ i₂ j₂ : Fin 15,
      (isSubgroupSsubsetBool ⟨4 * 15 + i₂.val, by omega⟩
          ⟨j₁.val * 15 + j₂.val, by omega⟩ ==
        inConclusion5_7Bool (⟨4 * 15 + i₂.val, by omega⟩,
          ⟨j₁.val * 15 + j₂.val, by omega⟩)) = true := by
  fin_cases j₁ <;> decide

/-- Exhaustive iff characterization of strict inclusions among all 75 $H_v$-subgroups:
`hvSubgroupAt i < hvSubgroupAt j ↔ (i, j) ∈ conclusion5_7Pairs`. -/
theorem hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs (i j : Fin 75) :
    hvSubgroupAt i < hvSubgroupAt j ↔ (i, j) ∈ conclusion5_7Pairs := by
  rw [hvSubgroupAt_lt_iff_bool, ← inConclusion5_7Bool_eq_true]
  have hbool : ∀ a b : Fin 75,
      (isSubgroupSsubsetBool a b == inConclusion5_7Bool (a, b)) = true := by
    rw [forall_fin75_pair_iff]
    intro i₁ j₁
    fin_cases i₁
    · exact lt_check_0 j₁
    · exact lt_check_1 j₁
    · exact lt_check_2 j₁
    · exact lt_check_3 j₁
    · exact lt_check_4 j₁
  simpa using congrArg (· = true) (beq_iff_eq.mp (hbool i j))

/-- Bundled-subgroup form of Conclusion 5.7: for any `K₁ K₂ : HvSubgroup Lepton`,
`K₁ < K₂ ↔ (hvSubgroupEquivFin75 K₁, hvSubgroupEquivFin75 K₂) ∈ conclusion5_7Pairs`. -/
theorem hvSubgroup_lt_iff_mem_conclusion5_7Pairs (K₁ K₂ : HvSubgroup Lepton) :
    K₁ < K₂ ↔ (hvSubgroupEquivFin75 K₁, hvSubgroupEquivFin75 K₂) ∈ conclusion5_7Pairs := by
  obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K₁
  obtain ⟨j, rfl⟩ := exists_hvSubgroupAt_eq K₂
  rw [hvSubgroupEquivFin75_hvSubgroupAt, hvSubgroupEquivFin75_hvSubgroupAt,
    hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs]

/-- Every one of the 467 pairs `(i, j) ∈ conclusion5_7Pairs` satisfies
`hvSubgroupAt i < hvSubgroupAt j`. -/
theorem forall_mem_conclusion5_7Pairs_lt (p : Fin 75 × Fin 75)
    (hp : p ∈ conclusion5_7Pairs) :
    hvSubgroupAt p.1 < hvSubgroupAt p.2 :=
  (hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs p.1 p.2).mpr hp

/-- Order-1 inclusion equivalence (Conclusion 5.7(i)). -/
theorem order1_inclusion_iff (i : Fin 12) (j : Fin 75) :
    hvSubgroupAt ⟨i.val, by omega⟩ < hvSubgroupAt j ↔
      (⟨i.val, by omega⟩, j) ∈ order1InclusionPairs := by
  rw [hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs, ← inConclusion5_7Bool_eq_true,
    ← inFinPairListBool_eq_true, ← inOrder1Bool_eq, inConclusion5_7Bool]
  by_cases h6 : i.val < 6
  · simp only [h6, ↓reduceIte]
  · simp only [h6, i.isLt, ↓reduceIte]

/-- Order-2 inclusion equivalence (Conclusion 5.7(ii)). -/
theorem order2_inclusion_iff (i : Fin 29) (j : Fin 75) :
    hvSubgroupAt ⟨12 + i.val, by omega⟩ < hvSubgroupAt j ↔
      (⟨12 + i.val, by omega⟩, j) ∈ order2InclusionPairs := by
  have h1 : ¬ ((12 + i.val) < 6) := by omega
  have h2 : ¬ ((12 + i.val) < 12) := by omega
  have h3 : (12 + i.val) < 41 := by omega
  rw [hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs, ← inConclusion5_7Bool_eq_true,
    ← inFinPairListBool_eq_true, ← inOrder2Bool_eq, inConclusion5_7Bool]
  simp only [h1, h2, h3, ↓reduceIte]

/-- Order-3 inclusion equivalence (Conclusion 5.7(iii)). -/
theorem order3_inclusion_iff (i : Fin 16) (j : Fin 75) :
    hvSubgroupAt ⟨41 + i.val, by omega⟩ < hvSubgroupAt j ↔
      (⟨41 + i.val, by omega⟩, j) ∈ order3InclusionPairs := by
  have h1 : ¬ ((41 + i.val) < 6) := by omega
  have h2 : ¬ ((41 + i.val) < 12) := by omega
  have h3 : ¬ ((41 + i.val) < 26) := by omega
  have h4 : ¬ ((41 + i.val) < 41) := by omega
  have h5 : (41 + i.val) < 57 := by omega
  rw [hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs, ← inConclusion5_7Bool_eq_true,
    inConclusion5_7Bool]
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, inFinPairListBool_eq_true]

/-- Order-4 inclusion equivalence (Conclusion 5.7(iv)). -/
theorem order4_inclusion_iff (i : Fin 9) (j : Fin 75) :
    hvSubgroupAt ⟨57 + i.val, by omega⟩ < hvSubgroupAt j ↔
      (⟨57 + i.val, by omega⟩, j) ∈ order4InclusionPairs := by
  have h1 : ¬ ((57 + i.val) < 6) := by omega
  have h2 : ¬ ((57 + i.val) < 12) := by omega
  have h3 : ¬ ((57 + i.val) < 26) := by omega
  have h4 : ¬ ((57 + i.val) < 41) := by omega
  have h5 : ¬ ((57 + i.val) < 57) := by omega
  have h6 : (57 + i.val) < 66 := by omega
  rw [hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs, ← inConclusion5_7Bool_eq_true,
    inConclusion5_7Bool]
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, inFinPairListBool_eq_true]

/-- Order-6 inclusion equivalence (Conclusion 5.7(v)). -/
theorem order6_inclusion_iff (i : Fin 8) (j : Fin 75) :
    hvSubgroupAt ⟨66 + i.val, by omega⟩ < hvSubgroupAt j ↔
      (⟨66 + i.val, by omega⟩, j) ∈ order6InclusionPairs := by
  have h1 : ¬ ((66 + i.val) < 6) := by omega
  have h2 : ¬ ((66 + i.val) < 12) := by omega
  have h3 : ¬ ((66 + i.val) < 26) := by omega
  have h4 : ¬ ((66 + i.val) < 41) := by omega
  have h5 : ¬ ((66 + i.val) < 57) := by omega
  have h6 : ¬ ((66 + i.val) < 66) := by omega
  rw [hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs, ← inConclusion5_7Bool_eq_true,
    inConclusion5_7Bool]
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, inFinPairListBool_eq_true]

/-- No $H_v$-subgroup strictly contains `L12`. -/
theorem order12_not_lt (j : Fin 75) : ¬ (L12 < hvSubgroupAt j) :=
  not_lt_of_ge (hvSubgroup_le_L12 (hvSubgroupAt j))

/-! ### Section 3: Printed `L^3_8` Inclusion Counterexamples -/

/-- Counterexamples showing that `L1_12 ⊂ printedL3_8Set`, `L2_9 ⊂ printedL3_8Set`, and
`L2_29 ⊂ printedL3_8Set` all fail under the printed `L^3_8 = {e^+, \nu_\mu, \nu_e}` set,
whereas all three strict inclusions hold for the repaired `L3_8 = {e^+, \nu_\mu, \nu_\tau}`. -/
theorem conclusion5_7_printed_L3_8_counterexamples :
    (¬ ((L1_12 : Set Lepton) ⊂ printedL3_8Set) ∧
     ¬ ((L2_9 : Set Lepton) ⊂ printedL3_8Set) ∧
     ¬ ((L2_29 : Set Lepton) ⊂ printedL3_8Set)) ∧
    (L1_12 < L3_8 ∧ L2_9 < L3_8 ∧ L2_29 < L3_8) := by
  have hnu : Lepton.nu_tau ∉ printedL3_8Set := by
    simp
  have h1 : Lepton.nu_tau ∈ (L1_12 : Set Lepton) := by
    change Lepton.nu_tau ∈ (hvSubgroupAt 11 : Set Lepton)
    rw [coe_hvSubgroupAt, Finset.mem_coe, mem_maskToFinset_iff]
    decide
  have h2 : Lepton.nu_tau ∈ (L2_9 : Set Lepton) := by
    change Lepton.nu_tau ∈ (hvSubgroupAt 20 : Set Lepton)
    rw [coe_hvSubgroupAt, Finset.mem_coe, mem_maskToFinset_iff]
    decide
  have h3 : Lepton.nu_tau ∈ (L2_29 : Set Lepton) := by
    change Lepton.nu_tau ∈ (hvSubgroupAt 40 : Set Lepton)
    rw [coe_hvSubgroupAt, Finset.mem_coe, mem_maskToFinset_iff]
    decide
  refine ⟨⟨fun h ↦ hnu (h.1 h1), fun h ↦ hnu (h.1 h2), fun h ↦ hnu (h.1 h3)⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (hvSubgroupAt_lt_iff_bool 11 48).mpr (by decide)
  · exact (hvSubgroupAt_lt_iff_bool 20 48).mpr (by decide)
  · exact (hvSubgroupAt_lt_iff_bool 40 48).mpr (by decide)

end Papers.arxiv_1008_0772

end
