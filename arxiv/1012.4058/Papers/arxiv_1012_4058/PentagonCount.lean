module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "The number of convex
   pentagons and hexagons in an $n$-triangular net", arXiv:1012.4058 (v1),
   https://arxiv.org/abs/1012.4058v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1012_4058.BoxClassification
public import Papers.arxiv_1012_4058.SubNetRecurrence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Convex Pentagons in an $n$-Triangular Net (Section 2, Theorem 2.1)

This module formalizes Section 2 and proves Theorem 2.1 (Equation (1)) of Jun-Ming Zhu,
"The number of convex pentagons and hexagons in an $n$-triangular net" (`arXiv:1012.4058v1`).

By classifying the convex pentagons in the $n$-triangular net that have vertices on all three
boundary edges $O A_n$, $O B_n$, and $A_n B_n$ according to the position of their unique acute
($60^\circ$) vertex:
* When the acute vertex is one of the three triangle corners $A_n$, $B_n$, or $O$ (`r ∈ {1, 3, 5}`),
  each corner contributes $\sum_{i=1}^{n-2} i = \frac{(n - 1)(n - 2)}{2}$ pentagons, for a total of
  $(1 + 2 + \cdots + (n - 2)) \times 3$.
* When the acute vertex lies on the interior dividing points of one of the three sides
  (`r ∈ {0, 2, 4}`), each side contributes $(k - 1)^2$ pentagons when $n = 2k$ and $k(k - 1)$
  pentagons when $n = 2k + 1$.

Summing the first differences $f(n) - f(n - 1)$ yields the closed form of $f(n)$, summing
$(P(n) - P(n - 1)) - (P(n - 1) - P(n - 2)) = f(n)$ yields $P(n) - P(n - 1)$, and summing a third
time yields the piecewise fifth-degree polynomial formula for $P(n)$ in Theorem 2.1.

## Main declarations

* `Papers.arxiv_1012_4058.card_allThreeSidesPentagonBoxesOfDir_one`,
  `Papers.arxiv_1012_4058.card_allThreeSidesPentagonBoxesOfDir_three`,
  `Papers.arxiv_1012_4058.card_allThreeSidesPentagonBoxesOfDir_five`,
  `Papers.arxiv_1012_4058.sum_corner_allThreeSidesPentagonBoxes`: Corner-acute counts
  (`main.tex`, lines 278–283).
* `Papers.arxiv_1012_4058.card_allThreeSidesPentagonBoxesOfDir_zero_even` ..
  `card_allThreeSidesPentagonBoxesOfDir_four_odd`: Open-edge-acute counts (`main.tex`,
  lines 284–305).
* `Papers.arxiv_1012_4058.card_allThreeSidesPentagons_even`,
  `Papers.arxiv_1012_4058.card_allThreeSidesPentagons_odd`,
  `Papers.arxiv_1012_4058.bothSidesPentagonCount_even_step`,
  `Papers.arxiv_1012_4058.bothSidesPentagonCount_odd_step`,
  `Papers.arxiv_1012_4058.bothSidesPentagonCount_odd`,
  `Papers.arxiv_1012_4058.bothSidesPentagonCount_even`: First differences and closed form of
  $f(n)$ (`main.tex`, lines 308–325).
* `Papers.arxiv_1012_4058.pentagonCount_odd_sub_even`,
  `Papers.arxiv_1012_4058.pentagonCount_even_sub_odd`,
  `Papers.arxiv_1012_4058.pentagonCount_odd`,
  `Papers.arxiv_1012_4058.pentagonCount_even`,
  `Papers.arxiv_1012_4058.pentagonCount_formula`: First differences of $P(n)$ and Theorem 2.1
  (Equation (1), `main.tex`, lines 235–247, 330–344).

## Source correspondence

* Section 2, Theorem 2.1 and its proof (`main.tex`, lines 233–346).

## Formalization notes

* In the unnumbered intermediate display formulas on lines 289–305 of `main.tex`, the factor
  $\times 3$ for the three sides $O A_n$, $O B_n$, $A_n B_n$ is omitted from the open-edge sum and
  the $n = 2k$ and $n = 2k + 1$ single-side sums $(k - 1)^2$ and $k(k - 1)$ are transposed;
  lines 308–310 immediately restore the exact factor $3$ and unswapped formulas
  $f(2k) = f(2k - 1) + 3(3k^2 - 5k + 2)$ and $f(2k + 1) = f(2k) + 3(3k^2 - 2k)$. Counterexamples to
  lines 298–304 are proved in `card_allThreeSidesPentagons_four_ne_unnumbered_display` and
  `card_allThreeSidesPentagons_five_ne_unnumbered_display`.
-/

public section

namespace Papers.arxiv_1012_4058

open Finset

/-! ### Finite-direction helper lemmas -/

private lemma forall_ne_zero {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 0 → P d) ↔ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma forall_ne_one {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 1 → P d) ↔ P 0 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma forall_ne_two {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 2 → P d) ↔ P 0 ∧ P 1 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma forall_ne_three {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 3 → P d) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 4 (by decide), h 5 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma forall_ne_four {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 4 → P d) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 5 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma forall_ne_five {P : GridDir → Prop} :
    (∀ d : GridDir, d ≠ 5 → P d) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩,
   fun ⟨_, _, _, _, _⟩ d hd ↦ by fin_cases d <;> first | exact absurd rfl hd | assumption⟩

private lemma sum_gridDir {M : Type*} [AddCommMonoid M] (f : GridDir → M) :
    ∑ r : GridDir, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  change ∑ r : Fin 6, f r = _; rw [Fin.sum_univ_six]

/-! ### Part 1: Corner-acute pentagon counts (`r ∈ {1, 3, 5}`, `main.tex`, lines 278–283) -/

/-- Parameter pairs `(a, b) ∈ {1, ..., n - 1}²` with `n + 1 ≤ a + b` indexing three-side-touching
convex pentagons whose unique acute vertex is a fixed corner of $O A_n B_n$. -/
private def cornerAcutePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter (fun p ↦ n + 1 ≤ p.1 + p.2)

private lemma mem_cornerAcutePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ cornerAcutePairs n ↔ 1 ≤ p.1 ∧ p.1 < n ∧ 1 ≤ p.2 ∧ p.2 < n ∧ n + 1 ≤ p.1 + p.2 := by
  simp only [cornerAcutePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; tauto

private lemma mem_allThreeSidesPentagonBoxesOfDir_one_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 1 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.y₁ = n ∧ (B.x₁, B.z₁) ∈ cornerAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_one, mem_cornerAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma mem_allThreeSidesPentagonBoxesOfDir_three_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 3 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.z₁ = n ∧ (B.x₁, B.y₁) ∈ cornerAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_three, mem_cornerAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma mem_allThreeSidesPentagonBoxesOfDir_five_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 5 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.x₁ = n ∧ (B.y₁, B.z₁) ∈ cornerAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_five, mem_cornerAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma card_allThreeSidesPentagonBoxesOfDir_one_eq_cornerAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 1 n).card = (cornerAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.x₁, B.z₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_one_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_one_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hy1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_one_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hy1₂, _⟩
    rcases Prod.mk.inj h with ⟨hx1, hz1⟩; ext <;> omega
  · intro p hp
    rcases mem_cornerAcutePairs.mp hp with ⟨_, hx1, _, hz1, _⟩
    exact ⟨⟨0, p.1, 0, n, 0, p.2, ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩, ⟨by omega, by omega⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_one_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_allThreeSidesPentagonBoxesOfDir_three_eq_cornerAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 3 n).card = (cornerAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.x₁, B.y₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_three_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_three_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hz1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_three_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hz1₂, _⟩
    rcases Prod.mk.inj h with ⟨hx1, hy1⟩; ext <;> omega
  · intro p hp
    rcases mem_cornerAcutePairs.mp hp with ⟨_, hx1, _, hy1, _⟩
    exact ⟨⟨0, p.1, 0, p.2, 0, n, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_three_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_allThreeSidesPentagonBoxesOfDir_five_eq_cornerAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 5 n).card = (cornerAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.y₁, B.z₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_five_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_five_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hx1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_five_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hx1₂, _⟩
    rcases Prod.mk.inj h with ⟨hy1, hz1⟩; ext <;> omega
  · intro p hp
    rcases mem_cornerAcutePairs.mp hp with ⟨_, hy1, _, hz1, _⟩
    exact ⟨⟨0, n, 0, p.1, 0, p.2, ⟨by omega, le_rfl⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_five_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_cornerAcutePairs_succ (n : ℕ) :
    (cornerAcutePairs (n + 1)).card = (cornerAcutePairs n).card + (n - 1) := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := cornerAcutePairs (n + 1))
    (fun p : ℕ × ℕ ↦ p.2 = n)).symm
  have htop : ((cornerAcutePairs (n + 1)).filter (fun p ↦ p.2 = n)).card = n - 1 := by
    have hbij : ((cornerAcutePairs (n + 1)).filter (fun p ↦ p.2 = n)).card =
        (Finset.Ico 2 (n + 1)).card :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          rw [Finset.mem_filter, mem_cornerAcutePairs] at hp; rw [Finset.mem_Ico]; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext h (by omega))
        (fun a ha ↦ by
          rw [Finset.mem_Ico] at ha
          exact ⟨(a, n), by rw [Finset.mem_filter, mem_cornerAcutePairs]; omega, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hrest : ((cornerAcutePairs (n + 1)).filter (fun p ↦ ¬ p.2 = n)).card =
      (cornerAcutePairs n).card :=
    Finset.card_bij (fun p _ ↦ (p.1 - 1, p.2))
      (fun p hp ↦ by
        rw [Finset.mem_filter, mem_cornerAcutePairs] at hp; rw [mem_cornerAcutePairs]; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rw [Finset.mem_filter, mem_cornerAcutePairs] at hp₁ hp₂
        rcases Prod.mk.inj h with ⟨h1, h2⟩; ext <;> omega)
      (fun q hq ↦ by
        rw [mem_cornerAcutePairs] at hq
        exact ⟨(q.1 + 1, q.2), by rw [Finset.mem_filter, mem_cornerAcutePairs]; omega,
          by ext <;> simp⟩)
  omega

private lemma card_cornerAcutePairs_eq_sum (n : ℕ) :
    (cornerAcutePairs n).card = ∑ i ∈ Finset.Ico 1 (n - 1), i := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [card_cornerAcutePairs_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel]; exact (Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1) id).symm

private lemma two_mul_sum_Ico_one (m : ℕ) : 2 * (∑ i ∈ Finset.Ico 1 m, i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      simp only [Nat.add_sub_cancel]; ring

private lemma card_cornerAcutePairs_eq_div (n : ℕ) :
    (cornerAcutePairs n).card = (n - 1) * (n - 2) / 2 := by
  rw [card_cornerAcutePairs_eq_sum]
  have h := two_mul_sum_Ico_one (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h; omega

/-- The number of convex pentagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$ whose
unique acute vertex is $A_n$ (`r = 1`) equals $\sum_{i=1}^{n-2} i$
(`main.tex`, lines 278–283). -/
theorem card_allThreeSidesPentagonBoxesOfDir_one (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 1 n).card = ∑ i ∈ Finset.Ico 1 (n - 1), i := by
  rw [card_allThreeSidesPentagonBoxesOfDir_one_eq_cornerAcutePairs, card_cornerAcutePairs_eq_sum]

/-- The number of convex pentagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$ whose
unique acute vertex is $B_n$ (`r = 3`) equals $\sum_{i=1}^{n-2} i$
(`main.tex`, lines 278–283). -/
theorem card_allThreeSidesPentagonBoxesOfDir_three (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 3 n).card = ∑ i ∈ Finset.Ico 1 (n - 1), i := by
  rw [card_allThreeSidesPentagonBoxesOfDir_three_eq_cornerAcutePairs, card_cornerAcutePairs_eq_sum]

/-- The number of convex pentagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$ whose
unique acute vertex is $O$ (`r = 5`) equals $\sum_{i=1}^{n-2} i$
(`main.tex`, lines 278–283). -/
theorem card_allThreeSidesPentagonBoxesOfDir_five (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 5 n).card = ∑ i ∈ Finset.Ico 1 (n - 1), i := by
  rw [card_allThreeSidesPentagonBoxesOfDir_five_eq_cornerAcutePairs, card_cornerAcutePairs_eq_sum]

/-- The total number of convex pentagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$
whose unique acute vertex is one of $O$, $A_n$, and $B_n$ is
$(1 + 2 + \cdots + (n - 2)) \times 3$ (`main.tex`, lines 278–283). -/
theorem sum_corner_allThreeSidesPentagonBoxes (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 1 n).card +
      (GridBox.allThreeSidesPentagonBoxesOfDir 3 n).card +
      (GridBox.allThreeSidesPentagonBoxesOfDir 5 n).card =
        (∑ i ∈ Finset.Ico 1 (n - 1), i) * 3 := by
  rw [card_allThreeSidesPentagonBoxesOfDir_one, card_allThreeSidesPentagonBoxesOfDir_three,
    card_allThreeSidesPentagonBoxesOfDir_five]; ring

/-! ### Part 2: Edge-acute pentagon counts (`r ∈ {0, 2, 4}`, `main.tex`, lines 284–305) -/

/-- Parameter pairs `(a, c) ∈ {1, ..., n - 1}²` with `a + 1 ≤ c` and `n + 1 ≤ a + c` indexing
three-side-touching convex pentagons whose unique acute vertex lies on the interior dividing points
of a fixed boundary side of $O A_n B_n$. -/
private def edgeAcutePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter (fun p ↦ p.1 + 1 ≤ p.2 ∧ n + 1 ≤ p.1 + p.2)

private lemma mem_edgeAcutePairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ edgeAcutePairs n ↔
      1 ≤ p.1 ∧ p.1 < n ∧ 1 ≤ p.2 ∧ p.2 < n ∧ p.1 + 1 ≤ p.2 ∧ n + 1 ≤ p.1 + p.2 := by
  simp only [edgeAcutePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; tauto

private lemma mem_allThreeSidesPentagonBoxesOfDir_zero_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 0 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.y₁ = n - B.x₁ ∧ (B.x₁, B.z₁) ∈ edgeAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_zero, mem_edgeAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma mem_allThreeSidesPentagonBoxesOfDir_two_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 2 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.z₁ = n - B.y₁ ∧ (B.y₁, B.x₁) ∈ edgeAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_two, mem_edgeAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma mem_allThreeSidesPentagonBoxesOfDir_four_iff {n : ℕ} {B : GridBox n} :
    B ∈ GridBox.allThreeSidesPentagonBoxesOfDir 4 n ↔
      B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 ∧ B.z₁ = n - B.x₁ ∧ (B.x₁, B.y₁) ∈ edgeAcutePairs n := by
  rw [GridBox.mem_allThreeSidesPentagonBoxesOfDir, GridBox.isPentagonBoxOfDir_iff,
    forall_ne_four, mem_edgeAcutePairs]
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
    GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five]; omega

private lemma card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 0 n).card = (edgeAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.x₁, B.z₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_zero_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_zero_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hy1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_zero_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hy1₂, _⟩
    rcases Prod.mk.inj h with ⟨hx1, hz1⟩; ext <;> omega
  · intro p hp
    rcases mem_edgeAcutePairs.mp hp with ⟨_, hx1, _, hz1, _, _⟩
    exact ⟨⟨0, p.1, 0, n - p.1, 0, p.2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_zero_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_allThreeSidesPentagonBoxesOfDir_two_eq_edgeAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 2 n).card = (edgeAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.y₁, B.x₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_two_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_two_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hz1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_two_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hz1₂, _⟩
    rcases Prod.mk.inj h with ⟨hy1, hx1⟩; ext <;> omega
  · intro p hp
    rcases mem_edgeAcutePairs.mp hp with ⟨_, hy1, _, hx1, _, _⟩
    exact ⟨⟨0, p.2, 0, p.1, 0, n - p.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_two_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_allThreeSidesPentagonBoxesOfDir_four_eq_edgeAcutePairs (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 4 n).card = (edgeAcutePairs n).card := by
  refine Finset.card_bij (fun B _ ↦ (B.x₁, B.y₁))
    (fun B hB ↦ (mem_allThreeSidesPentagonBoxesOfDir_four_iff.mp hB).2.2.2.2) ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ h
    rcases mem_allThreeSidesPentagonBoxesOfDir_four_iff.mp hB₁ with ⟨hx0₁, hy0₁, hz0₁, hz1₁, _⟩
    rcases mem_allThreeSidesPentagonBoxesOfDir_four_iff.mp hB₂ with ⟨hx0₂, hy0₂, hz0₂, hz1₂, _⟩
    rcases Prod.mk.inj h with ⟨hx1, hy1⟩; ext <;> omega
  · intro p hp
    rcases mem_edgeAcutePairs.mp hp with ⟨_, hx1, _, hy1, _, _⟩
    exact ⟨⟨0, p.1, 0, p.2, 0, n - p.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩,
      mem_allThreeSidesPentagonBoxesOfDir_four_iff.mpr ⟨rfl, rfl, rfl, rfl, hp⟩, Prod.ext rfl rfl⟩

private lemma card_edgeAcutePairs_add_two (n : ℕ) :
    (edgeAcutePairs (n + 2)).card = (edgeAcutePairs n).card + (n - 1) := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := edgeAcutePairs (n + 2))
    (fun p : ℕ × ℕ ↦ p.2 = n + 1)).symm
  have htop : ((edgeAcutePairs (n + 2)).filter (fun p ↦ p.2 = n + 1)).card = n - 1 := by
    have hbij : ((edgeAcutePairs (n + 2)).filter (fun p ↦ p.2 = n + 1)).card =
        (Finset.Ico 2 (n + 1)).card :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          rw [Finset.mem_filter, mem_edgeAcutePairs] at hp; rw [Finset.mem_Ico]; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext h (by omega))
        (fun a ha ↦ by
          rw [Finset.mem_Ico] at ha
          exact ⟨(a, n + 1), by rw [Finset.mem_filter, mem_edgeAcutePairs]; omega, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hrest : ((edgeAcutePairs (n + 2)).filter (fun p ↦ ¬ p.2 = n + 1)).card =
      (edgeAcutePairs n).card :=
    Finset.card_bij (fun p _ ↦ (p.1 - 1, p.2 - 1))
      (fun p hp ↦ by
        rw [Finset.mem_filter, mem_edgeAcutePairs] at hp; rw [mem_edgeAcutePairs]; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rw [Finset.mem_filter, mem_edgeAcutePairs] at hp₁ hp₂
        rcases Prod.mk.inj h with ⟨h1, h2⟩; ext <;> omega)
      (fun q hq ↦ by
        rw [mem_edgeAcutePairs] at hq
        exact ⟨(q.1 + 1, q.2 + 1), by rw [Finset.mem_filter, mem_edgeAcutePairs]; omega,
          by ext <;> simp⟩)
  omega

private lemma card_edgeAcutePairs_even (k : ℕ) : (edgeAcutePairs (2 * k)).card = (k - 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have hstep := card_edgeAcutePairs_add_two (2 * (k + 1))
      have hmul : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by ring
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hmul, hstep, ih, hsub]; simp only [Nat.add_sub_cancel]; ring

private lemma card_edgeAcutePairs_odd (k : ℕ) :
    (edgeAcutePairs (2 * k + 1)).card = k * (k - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := card_edgeAcutePairs_add_two (2 * k + 1)
    have hmul : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
    rw [hmul, hstep, ih]; simp only [Nat.add_sub_cancel]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma card_edgeAcutePairs_even_eq_sum (k : ℕ) :
    (edgeAcutePairs (2 * k)).card =
      (∑ i ∈ Finset.Ico 1 k, i) + ∑ i ∈ Finset.Ico 1 (k - 1), i := by
  rw [card_edgeAcutePairs_even]
  have h1 := two_mul_sum_Ico_one k; have h2 := two_mul_sum_Ico_one (k - 1)
  rcases k with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel] at h1 h2 ⊢; linarith

private lemma card_edgeAcutePairs_odd_eq_sum (k : ℕ) :
    (edgeAcutePairs (2 * k + 1)).card =
      (∑ i ∈ Finset.Ico 1 k, i) + ∑ i ∈ Finset.Ico 1 k, i := by
  rw [card_edgeAcutePairs_odd]; have h1 := two_mul_sum_Ico_one k; omega

/-- For $r = 0$ and $n = 2k$, the number of three-side-touching convex pentagons with acute
vertex on the open edge $O A_n$ is $(k - 1)^2$ (`main.tex`, lines 284–295). -/
theorem card_allThreeSidesPentagonBoxesOfDir_zero_even (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 0 (2 * k)).card = (k - 1) ^ 2 := by
  rw [card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs, card_edgeAcutePairs_even]

/-- Sum form of `card_allThreeSidesPentagonBoxesOfDir_zero_even` (`main.tex`, line 294). -/
theorem card_allThreeSidesPentagonBoxesOfDir_zero_even_eq_sum (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 0 (2 * k)).card =
      (∑ i ∈ Finset.Ico 1 k, i) + ∑ i ∈ Finset.Ico 1 (k - 1), i := by
  rw [card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs, card_edgeAcutePairs_even_eq_sum]

/-- For $r = 0$ and $n = 2k + 1$, the number of three-side-touching convex pentagons with acute
vertex on the open edge $O A_n$ is $k(k - 1)$ (`main.tex`, lines 284–295). -/
theorem card_allThreeSidesPentagonBoxesOfDir_zero_odd (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 0 (2 * k + 1)).card = k * (k - 1) := by
  rw [card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs, card_edgeAcutePairs_odd]

/-- Sum form of `card_allThreeSidesPentagonBoxesOfDir_zero_odd` (`main.tex`, line 290). -/
theorem card_allThreeSidesPentagonBoxesOfDir_zero_odd_eq_sum (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 0 (2 * k + 1)).card =
      (∑ i ∈ Finset.Ico 1 k, i) + ∑ i ∈ Finset.Ico 1 k, i := by
  rw [card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs, card_edgeAcutePairs_odd_eq_sum]

/-- For $r = 2$ and $n = 2k$, the number of three-side-touching convex pentagons with acute vertex
on the open edge $A_n B_n$ is $(k - 1)^2$. -/
theorem card_allThreeSidesPentagonBoxesOfDir_two_even (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 2 (2 * k)).card = (k - 1) ^ 2 := by
  rw [card_allThreeSidesPentagonBoxesOfDir_two_eq_edgeAcutePairs, card_edgeAcutePairs_even]

/-- For $r = 2$ and $n = 2k + 1$, the number of three-side-touching convex pentagons with acute
vertex on the open edge $A_n B_n$ is $k(k - 1)$. -/
theorem card_allThreeSidesPentagonBoxesOfDir_two_odd (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 2 (2 * k + 1)).card = k * (k - 1) := by
  rw [card_allThreeSidesPentagonBoxesOfDir_two_eq_edgeAcutePairs, card_edgeAcutePairs_odd]

/-- For $r = 4$ and $n = 2k$, the number of three-side-touching convex pentagons with acute vertex
on the open edge $O B_n$ is $(k - 1)^2$. -/
theorem card_allThreeSidesPentagonBoxesOfDir_four_even (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 4 (2 * k)).card = (k - 1) ^ 2 := by
  rw [card_allThreeSidesPentagonBoxesOfDir_four_eq_edgeAcutePairs, card_edgeAcutePairs_even]

/-- For $r = 4$ and $n = 2k + 1$, the number of three-side-touching convex pentagons with acute
vertex on the open edge $O B_n$ is $k(k - 1)$. -/
theorem card_allThreeSidesPentagonBoxesOfDir_four_odd (k : ℕ) :
    (GridBox.allThreeSidesPentagonBoxesOfDir 4 (2 * k + 1)).card = k * (k - 1) := by
  rw [card_allThreeSidesPentagonBoxesOfDir_four_eq_edgeAcutePairs, card_edgeAcutePairs_odd]

/-! ### Part 3: First differences and closed form of $f(n)$ (`main.tex`, lines 308–325) -/

private lemma card_allThreeSidesPentagons_eq_three_mul (n : ℕ) :
    (allThreeSidesPentagons n).card =
      3 * ((cornerAcutePairs n).card + (edgeAcutePairs n).card) := by
  rw [card_allThreeSidesPentagons_eq_card_box, card_allThreeSidesPentagonBoxes_eq_sum,
    sum_gridDir, card_allThreeSidesPentagonBoxesOfDir_zero_eq_edgeAcutePairs,
    card_allThreeSidesPentagonBoxesOfDir_one_eq_cornerAcutePairs,
    card_allThreeSidesPentagonBoxesOfDir_two_eq_edgeAcutePairs,
    card_allThreeSidesPentagonBoxesOfDir_three_eq_cornerAcutePairs,
    card_allThreeSidesPentagonBoxesOfDir_four_eq_edgeAcutePairs,
    card_allThreeSidesPentagonBoxesOfDir_five_eq_cornerAcutePairs]; ring

/-- For $n = 4$ ($k = 2$), the number of convex pentagons touching all three sides is $12$. -/
@[simp]
theorem card_allThreeSidesPentagons_four : (allThreeSidesPentagons 4).card = 12 := by
  rw [card_allThreeSidesPentagons_eq_three_mul]; decide

/-- Counterexample to the unnumbered display on lines 298–300 of `main.tex` at $n = 4$. -/
theorem card_allThreeSidesPentagons_four_ne_unnumbered_display :
    (allThreeSidesPentagons 4).card ≠ (1 + 2) * 3 + (1 + 1) := by
  rw [card_allThreeSidesPentagons_four]; decide

/-- For $n = 5$ ($k = 2$), the number of convex pentagons touching all three sides is $24$. -/
@[simp]
theorem card_allThreeSidesPentagons_five : (allThreeSidesPentagons 5).card = 24 := by
  rw [card_allThreeSidesPentagons_eq_three_mul]; decide

/-- Counterexample to the unnumbered display on lines 302–304 of `main.tex` at $n = 5$. -/
theorem card_allThreeSidesPentagons_five_ne_unnumbered_display :
    (allThreeSidesPentagons 5).card ≠ (1 + 2 + 3) * 3 + 1 := by
  rw [card_allThreeSidesPentagons_five]; decide

/-- The number of convex pentagons in a $(2k)$-triangular net ($k \ge 1$) touching all three
boundary sides is $3(3k^2 - 5k + 2)$ (`main.tex`, line 308). -/
theorem card_allThreeSidesPentagons_even {k : ℕ} (hk : 1 ≤ k) :
    ((allThreeSidesPentagons (2 * k)).card : ℤ) =
      3 * (3 * (k : ℤ) ^ 2 - 5 * (k : ℤ) + 2) := by
  rw [card_allThreeSidesPentagons_eq_three_mul, card_cornerAcutePairs_eq_div,
    card_edgeAcutePairs_even]
  rcases k with _ | k
  · omega
  · have hdiv : (2 * (k + 1) - 1) * (2 * (k + 1) - 2) / 2 = (2 * k + 1) * k := by
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) - 2 = 2 * k := by omega
      have h3 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
      rw [h1, h2, h3, Nat.mul_div_right _ (by omega)]
    rw [hdiv]; simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Natural-number form of `card_allThreeSidesPentagons_even` (`main.tex`, line 308). -/
theorem card_allThreeSidesPentagons_even_nat {k : ℕ} (hk : 1 ≤ k) :
    (allThreeSidesPentagons (2 * k)).card = 3 * (3 * k ^ 2 + 2 - 5 * k) := by
  have hZ := card_allThreeSidesPentagons_even hk
  have hle : 5 * k ≤ 3 * k ^ 2 + 2 := by
    have : 0 ≤ (3 * (k : ℤ) - 2) * ((k : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    exact_mod_cast (by linarith : 5 * (k : ℤ) ≤ 3 * (k : ℤ) ^ 2 + 2)
  zify [hle]; linarith

/-- The number of convex pentagons in a $(2k + 1)$-triangular net touching all three boundary sides
is $3(3k^2 - 2k)$ (`main.tex`, lines 309–310). -/
theorem card_allThreeSidesPentagons_odd (k : ℕ) :
    ((allThreeSidesPentagons (2 * k + 1)).card : ℤ) =
      3 * (3 * (k : ℤ) ^ 2 - 2 * (k : ℤ)) := by
  rw [card_allThreeSidesPentagons_eq_three_mul, card_cornerAcutePairs_eq_div,
    card_edgeAcutePairs_odd]
  rcases k with _ | k
  · decide
  · have hdiv : (2 * (k + 1) + 1 - 1) * (2 * (k + 1) + 1 - 2) / 2 = (k + 1) * (2 * k + 1) := by
      have h1 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
      have h2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      rw [h1, h2, mul_assoc, Nat.mul_div_right _ (by omega)]
    rw [hdiv]; simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Natural-number form of `card_allThreeSidesPentagons_odd` (`main.tex`, lines 309–310). -/
theorem card_allThreeSidesPentagons_odd_nat (k : ℕ) :
    (allThreeSidesPentagons (2 * k + 1)).card = 3 * (3 * k ^ 2 - 2 * k) := by
  have hZ := card_allThreeSidesPentagons_odd k
  have hle : 2 * k ≤ 3 * k ^ 2 := by
    have : 2 * k ≤ 3 * k * k := by rcases k with _ | k <;> nlinarith
    simpa [sq, mul_assoc] using this
  zify [hle]; linarith

/-- Even recurrence step for $f(n)$ in $\mathbb{N}$ (`main.tex`, line 308). -/
theorem bothSidesPentagonCount_even_step_nat {k : ℕ} (hk : 1 ≤ k) :
    bothSidesPentagonCount (2 * k) =
      bothSidesPentagonCount (2 * k - 1) + 3 * (3 * k ^ 2 + 2 - 5 * k) := by
  have h := bothSidesPentagonCount_succ (2 * k - 1)
  have h1 : 2 * k - 1 + 1 = 2 * k := by omega
  rw [h1, card_allThreeSidesPentagons_even_nat hk] at h; exact h

/-- Even recurrence step for $f(n)$ in $\mathbb{Z}$ (`main.tex`, line 308). -/
theorem bothSidesPentagonCount_even_step {k : ℕ} (hk : 1 ≤ k) :
    (bothSidesPentagonCount (2 * k) : ℤ) =
      bothSidesPentagonCount (2 * k - 1) + 3 * (3 * (k : ℤ) ^ 2 - 5 * (k : ℤ) + 2) := by
  have h := bothSidesPentagonCount_succ (2 * k - 1)
  have h1 : 2 * k - 1 + 1 = 2 * k := by omega
  rw [h1] at h
  have hZ : (bothSidesPentagonCount (2 * k) : ℤ) =
      bothSidesPentagonCount (2 * k - 1) + (allThreeSidesPentagons (2 * k)).card := by
    exact_mod_cast h
  rw [hZ, card_allThreeSidesPentagons_even hk]

/-- Odd recurrence step for $f(n)$ in $\mathbb{N}$ (`main.tex`, lines 309–310). -/
theorem bothSidesPentagonCount_odd_step_nat (k : ℕ) :
    bothSidesPentagonCount (2 * k + 1) =
      bothSidesPentagonCount (2 * k) + 3 * (3 * k ^ 2 - 2 * k) := by
  rw [bothSidesPentagonCount_succ, card_allThreeSidesPentagons_odd_nat]

/-- Odd recurrence step for $f(n)$ in $\mathbb{Z}$ (`main.tex`, lines 309–310). -/
theorem bothSidesPentagonCount_odd_step (k : ℕ) :
    (bothSidesPentagonCount (2 * k + 1) : ℤ) =
      bothSidesPentagonCount (2 * k) + 3 * (3 * (k : ℤ) ^ 2 - 2 * (k : ℤ)) := by
  have h := bothSidesPentagonCount_succ (2 * k)
  have hZ : (bothSidesPentagonCount (2 * k + 1) : ℤ) =
      bothSidesPentagonCount (2 * k) + (allThreeSidesPentagons (2 * k + 1)).card := by
    exact_mod_cast h
  rw [hZ, card_allThreeSidesPentagons_odd]

/-- Base case $f(3) = 3$ (`main.tex`, lines 269–270). -/
@[simp]
theorem bothSidesPentagonCount_three : bothSidesPentagonCount 3 = 3 := by
  have h := bothSidesPentagonCount_odd_step_nat 1; rw [bothSidesPentagonCount_two] at h; exact h

/-- Base case $P(3) = 3$ (`main.tex`, lines 269–270). -/
@[simp]
theorem pentagonCount_three : pentagonCount 3 = 3 := by
  have h := pentagonCount_add_two 1
  rw [pentagonCount_one, pentagonCount_two, bothSidesPentagonCount_three] at h; omega

/-- Cleared-denominator integer form of $f(2k + 1) = \frac{3}{2}(4k^3 - k^2 - k)$
(`main.tex`, line 324). -/
theorem two_mul_bothSidesPentagonCount_odd (k : ℕ) :
    2 * (bothSidesPentagonCount (2 * k + 1) : ℤ) =
      3 * (4 * (k : ℤ) ^ 3 - (k : ℤ) ^ 2 - (k : ℤ)) := by
  induction k with
  | zero => simp [bothSidesPentagonCount_one]
  | succ k ih =>
    have hodd := bothSidesPentagonCount_odd_step (k + 1)
    have heven := bothSidesPentagonCount_even_step (by omega : 1 ≤ k + 1)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub] at heven; rw [hodd, heven]; push_cast; linarith

/-- Cleared-denominator integer form of $f(2k) = \frac{3}{2}(4k^3 - 7k^2 + 3k)$
(`main.tex`, line 325). -/
theorem two_mul_bothSidesPentagonCount_even (k : ℕ) :
    2 * (bothSidesPentagonCount (2 * k) : ℤ) =
      3 * (4 * (k : ℤ) ^ 3 - 7 * (k : ℤ) ^ 2 + 3 * (k : ℤ)) := by
  rcases k with _ | k
  · simp [bothSidesPentagonCount_zero]
  · have heven := bothSidesPentagonCount_even_step (by omega : 1 ≤ k + 1)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hodd := two_mul_bothSidesPentagonCount_odd k
    rw [hsub] at heven; rw [heven]; push_cast; linarith

/-- Closed form for $f(2k + 1)$ (`main.tex`, line 324). -/
theorem bothSidesPentagonCount_odd (k : ℕ) :
    (bothSidesPentagonCount (2 * k + 1) : ℚ) =
      (3 : ℚ) / 2 * (4 * (k : ℚ) ^ 3 - (k : ℚ) ^ 2 - (k : ℚ)) := by
  have h : (2 : ℚ) * (bothSidesPentagonCount (2 * k + 1) : ℚ) =
      3 * (4 * (k : ℚ) ^ 3 - (k : ℚ) ^ 2 - (k : ℚ)) := by
    exact_mod_cast two_mul_bothSidesPentagonCount_odd k
  linarith

/-- Closed form for $f(2k)$ (`main.tex`, line 325). -/
theorem bothSidesPentagonCount_even (k : ℕ) :
    (bothSidesPentagonCount (2 * k) : ℚ) =
      (3 : ℚ) / 2 * (4 * (k : ℚ) ^ 3 - 7 * (k : ℚ) ^ 2 + 3 * (k : ℚ)) := by
  have h : (2 : ℚ) * (bothSidesPentagonCount (2 * k) : ℚ) =
      3 * (4 * (k : ℚ) ^ 3 - 7 * (k : ℚ) ^ 2 + 3 * (k : ℚ)) := by
    exact_mod_cast two_mul_bothSidesPentagonCount_even k
  linarith

/-! ### Part 4: First differences of $P(n)$ and Theorem 2.1 (`main.tex`, lines 235–247, 327–344) -/

private lemma pentagonCount_diff_succ_int (n : ℕ) :
    ((pentagonCount (n + 2) : ℤ) - pentagonCount (n + 1)) =
      ((pentagonCount (n + 1) : ℤ) - pentagonCount n) + bothSidesPentagonCount (n + 2) := by
  have h := pentagonCount_add_two n
  have hZ : (pentagonCount (n + 2) : ℤ) + pentagonCount n =
      2 * (pentagonCount (n + 1) : ℤ) + bothSidesPentagonCount (n + 2) := by exact_mod_cast h
  linarith

/-- Cleared-denominator integer form of
$P(2k + 1) - P(2k) = 3k^4 + 2k^3 - \frac{3}{2}k^2 - \frac{1}{2}k$ (`main.tex`, line 335). -/
theorem two_mul_pentagonCount_odd_sub_even (k : ℕ) :
    2 * ((pentagonCount (2 * k + 1) : ℤ) - pentagonCount (2 * k)) =
      6 * (k : ℤ) ^ 4 + 4 * (k : ℤ) ^ 3 - 3 * (k : ℤ) ^ 2 - (k : ℤ) := by
  induction k with
  | zero => simp [pentagonCount_one, pentagonCount_zero]
  | succ k ih =>
    have h1 := pentagonCount_diff_succ_int (2 * k)
    have h2 := pentagonCount_diff_succ_int (2 * k + 1)
    have hm1 : 2 * k + 2 = 2 * (k + 1) := by ring
    have hm2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    have hm3 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hm1] at h1; rw [hm2, hm3] at h2
    have hf_even := two_mul_bothSidesPentagonCount_even (k + 1)
    have hf_odd := two_mul_bothSidesPentagonCount_odd (k + 1)
    push_cast at hf_even hf_odd ⊢; linarith

/-- Integer form of $P(2k) - P(2k - 1) = 3k^4 - 4k^3 + k$ (`main.tex`, line 336). -/
theorem pentagonCount_even_sub_odd_int {k : ℕ} (hk : 1 ≤ k) :
    (pentagonCount (2 * k) : ℤ) - pentagonCount (2 * k - 1) =
      3 * (k : ℤ) ^ 4 - 4 * (k : ℤ) ^ 3 + (k : ℤ) := by
  rcases k with _ | k
  · omega
  · have h1 := pentagonCount_diff_succ_int (2 * k)
    have hm1 : 2 * k + 2 = 2 * (k + 1) := by ring
    have hm2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hm1] at h1; rw [hm2]
    have ih := two_mul_pentagonCount_odd_sub_even k
    have hf_even := two_mul_bothSidesPentagonCount_even (k + 1)
    push_cast at hf_even ⊢; linarith

/-- Closed form for $P(2k + 1) - P(2k)$ (`main.tex`, line 335). -/
theorem pentagonCount_odd_sub_even (k : ℕ) :
    (pentagonCount (2 * k + 1) : ℚ) - pentagonCount (2 * k) =
      3 * (k : ℚ) ^ 4 + 2 * (k : ℚ) ^ 3 - (3 : ℚ) / 2 * (k : ℚ) ^ 2 -
        (1 : ℚ) / 2 * (k : ℚ) := by
  have h : (2 : ℚ) * ((pentagonCount (2 * k + 1) : ℚ) - pentagonCount (2 * k)) =
      6 * (k : ℚ) ^ 4 + 4 * (k : ℚ) ^ 3 - 3 * (k : ℚ) ^ 2 - (k : ℚ) := by
    exact_mod_cast two_mul_pentagonCount_odd_sub_even k
  linarith

/-- Closed form for $P(2k) - P(2k - 1)$ for $k \ge 1$ (`main.tex`, line 336). -/
theorem pentagonCount_even_sub_odd {k : ℕ} (hk : 1 ≤ k) :
    (pentagonCount (2 * k) : ℚ) - pentagonCount (2 * k - 1) =
      3 * (k : ℚ) ^ 4 - 4 * (k : ℚ) ^ 3 + (k : ℚ) := by
  exact_mod_cast pentagonCount_even_sub_odd_int hk

/-- Cleared-denominator integer form of Theorem 2.1 (Equation (1)) for odd $n = 2k + 1$:
$10 P(2k + 1) = 12k^5 + 25k^4 + 5k^3 - 10k^2 - 2k$ (`main.tex`, lines 238–240). -/
theorem ten_mul_pentagonCount_odd (k : ℕ) :
    10 * (pentagonCount (2 * k + 1) : ℤ) =
      12 * (k : ℤ) ^ 5 + 25 * (k : ℤ) ^ 4 + 5 * (k : ℤ) ^ 3 -
        10 * (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
  induction k with
  | zero => simp [pentagonCount_one]
  | succ k ih =>
    have heven := pentagonCount_even_sub_odd_int (by omega : 1 ≤ k + 1)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub] at heven
    have hodd := two_mul_pentagonCount_odd_sub_even (k + 1)
    push_cast at heven hodd ⊢; linarith

/-- Cleared-denominator integer form of Theorem 2.1 (Equation (1)) for even $n = 2k$:
$10 P(2k) = 12k^5 - 5k^4 - 15k^3 + 5k^2 + 3k$ (`main.tex`, lines 241–243). -/
theorem ten_mul_pentagonCount_even (k : ℕ) :
    10 * (pentagonCount (2 * k) : ℤ) =
      12 * (k : ℤ) ^ 5 - 5 * (k : ℤ) ^ 4 - 15 * (k : ℤ) ^ 3 +
        5 * (k : ℤ) ^ 2 + 3 * (k : ℤ) := by
  rcases k with _ | k
  · simp [pentagonCount_zero]
  · have heven := pentagonCount_even_sub_odd_int (by omega : 1 ≤ k + 1)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub] at heven
    have hodd := ten_mul_pentagonCount_odd k
    push_cast at heven ⊢; linarith

/-- Theorem 2.1 (Equation (1), odd case `n = 2k + 1`):
$P(2k + 1) = \frac{1}{10}(12k^5 + 25k^4 + 5k^3 - 10k^2 - 2k)$ (`main.tex`, lines 238–240). -/
theorem pentagonCount_odd (k : ℕ) :
    (pentagonCount (2 * k + 1) : ℚ) =
      (1 : ℚ) / 10 * (12 * (k : ℚ) ^ 5 + 25 * (k : ℚ) ^ 4 + 5 * (k : ℚ) ^ 3 -
        10 * (k : ℚ) ^ 2 - 2 * (k : ℚ)) := by
  have h : (10 : ℚ) * (pentagonCount (2 * k + 1) : ℚ) =
      12 * (k : ℚ) ^ 5 + 25 * (k : ℚ) ^ 4 + 5 * (k : ℚ) ^ 3 -
        10 * (k : ℚ) ^ 2 - 2 * (k : ℚ) := by exact_mod_cast ten_mul_pentagonCount_odd k
  linarith

/-- Theorem 2.1 (Equation (1), even case `n = 2k`):
$P(2k) = \frac{1}{10}(12k^5 - 5k^4 - 15k^3 + 5k^2 + 3k)$ (`main.tex`, lines 241–243). -/
theorem pentagonCount_even (k : ℕ) :
    (pentagonCount (2 * k) : ℚ) =
      (1 : ℚ) / 10 * (12 * (k : ℚ) ^ 5 - 5 * (k : ℚ) ^ 4 - 15 * (k : ℚ) ^ 3 +
        5 * (k : ℚ) ^ 2 + 3 * (k : ℚ)) := by
  have h : (10 : ℚ) * (pentagonCount (2 * k) : ℚ) =
      12 * (k : ℚ) ^ 5 - 5 * (k : ℚ) ^ 4 - 15 * (k : ℚ) ^ 3 +
        5 * (k : ℚ) ^ 2 + 3 * (k : ℚ) := by exact_mod_cast ten_mul_pentagonCount_even k
  linarith

/-- Expanded fraction form of $P(2k + 1)$ (`main.tex`, line 340). -/
theorem pentagonCount_odd_expanded (k : ℕ) :
    (pentagonCount (2 * k + 1) : ℚ) =
      (6 : ℚ) / 5 * (k : ℚ) ^ 5 + (5 : ℚ) / 2 * (k : ℚ) ^ 4 +
        (1 : ℚ) / 2 * (k : ℚ) ^ 3 - (k : ℚ) ^ 2 - (1 : ℚ) / 5 * (k : ℚ) := by
  rw [pentagonCount_odd]; ring

/-- Expanded fraction form of $P(2k)$ (`main.tex`, lines 341–342). -/
theorem pentagonCount_even_expanded (k : ℕ) :
    (pentagonCount (2 * k) : ℚ) =
      (6 : ℚ) / 5 * (k : ℚ) ^ 5 - (1 : ℚ) / 2 * (k : ℚ) ^ 4 -
        (3 : ℚ) / 2 * (k : ℚ) ^ 3 + (1 : ℚ) / 2 * (k : ℚ) ^ 2 +
        (3 : ℚ) / 10 * (k : ℚ) := by
  rw [pentagonCount_even]; ring

/-- Combined piecewise statement of Theorem 2.1 (Equation (1), `main.tex`, lines 235–247):
for every $n \in \mathbb{N}$ with $k = n / 2$, $P(n)$ is given by the odd formula when
$n \bmod 2 = 1$ and by the even formula when $n \bmod 2 = 0$. -/
theorem pentagonCount_formula (n : ℕ) :
    (pentagonCount n : ℚ) =
      if n % 2 = 1 then
        (1 : ℚ) / 10 * (12 * ((n / 2 : ℕ) : ℚ) ^ 5 + 25 * ((n / 2 : ℕ) : ℚ) ^ 4 +
          5 * ((n / 2 : ℕ) : ℚ) ^ 3 - 10 * ((n / 2 : ℕ) : ℚ) ^ 2 - 2 * ((n / 2 : ℕ) : ℚ))
      else
        (1 : ℚ) / 10 * (12 * ((n / 2 : ℕ) : ℚ) ^ 5 - 5 * ((n / 2 : ℕ) : ℚ) ^ 4 -
          15 * ((n / 2 : ℕ) : ℚ) ^ 3 + 5 * ((n / 2 : ℕ) : ℚ) ^ 2 + 3 * ((n / 2 : ℕ) : ℚ)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn]
    exact pentagonCount_even (n / 2)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn]
    exact pentagonCount_odd (n / 2)

end Papers.arxiv_1012_4058
