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

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Counting Formulae of Convex Hexagons in an $n$-Triangular Net

This module formalizes Section 3 and Theorem 3.1 (Equation (3)) of Jun-Ming Zhu,
"The number of convex pentagons and hexagons in an $n$-triangular net" (`arXiv:1012.4058v1`).

Using the inclusion-exclusion recurrence $H(n) = 2 H(n - 1) - H(n - 2) + g(n)$ (Equation (4))
from `SubNetRecurrence.lean` and the grid box classification of convex net hexagons from
`BoxClassification.lean`, we:
1. Reduce the boundary difference $g(n) - g(n - 1) = |\text{allThreeSidesHexagons } n|$ to the
   double-sum table $\sum_{a=1}^{n-2} \sum_{b=n-1-a}^{n-2} \min(a, b)$ and decompose each row as a
   square minus a triangular number;
2. Evaluate $g(2k + 1) - g(2k)$ and $g(2k) - g(2k - 1)$, the base cases $g(3) = 1$ and $H(3) = 1$,
   and the closed forms $g(2k) = \frac{1}{2} k (k - 1)(2k^2 - 2k + 1)$ and $g(2k + 1) = k^4$;
3. Derive the first differences $H(2k) - H(2k - 1)$ and $H(2k + 1) - H(2k)$ and sum them to obtain
   Theorem 3.1 (Equation (3)).

## Main declarations

* `Papers.arxiv_1012_4058.card_allThreeSidesHexagons_eq_sum_min`: The double-sum table formula
  for $g(n) - g(n - 1)$ (`main.tex`, lines 387–400, 409–421).
* `Papers.arxiv_1012_4058.card_allThreeSidesHexagons_add_sum_triangular`: The square-minus-
  triangular decomposition of $g(n) - g(n - 1)$ (`main.tex`,
  lines 401–405, 422–426).
* `Papers.arxiv_1012_4058.bothSidesHexagonCount_odd_step`,
  `Papers.arxiv_1012_4058.bothSidesHexagonCount_even_step`: The step identities for
  $g(2k + 1) - g(2k)$ and $g(2k) - g(2k - 1)$ (`main.tex`,
  lines 406, 427).
* `Papers.arxiv_1012_4058.bothSidesHexagonCount_three`,
  `Papers.arxiv_1012_4058.hexagonCount_three`: Base cases $g(3) = 1$ and $H(3) = 1$
  (`main.tex`, lines 381–382).
* `Papers.arxiv_1012_4058.bothSidesHexagonCount_even`,
  `Papers.arxiv_1012_4058.bothSidesHexagonCount_odd`: Closed forms for $g(2k)$ and $g(2k + 1)$
  (`main.tex`, lines 431–432).
* `Papers.arxiv_1012_4058.hexagonCount_even_sub_odd`,
  `Papers.arxiv_1012_4058.hexagonCount_odd_sub_even`: First differences $H(2k) - H(2k - 1)$ and
  $H(2k + 1) - H(2k)$ (`main.tex`, lines 436–437).
* `Papers.arxiv_1012_4058.hexagonCount_odd`,
  `Papers.arxiv_1012_4058.hexagonCount_even`,
  `Papers.arxiv_1012_4058.sixty_mul_hexagonCount_odd`,
  `Papers.arxiv_1012_4058.sixty_mul_hexagonCount_even`,
  `Papers.arxiv_1012_4058.hexagonCount_eq_of_odd_or_even`,
  `Papers.arxiv_1012_4058.hexagonCount_formula`: Theorem 3.1 (Equation (3),
  `main.tex`, lines 362–372, 439).

## Source correspondence

* Section 3, Theorem 3.1 and proof (`main.tex`, lines 360–440).
-/

public section

namespace Papers.arxiv_1012_4058

open Finset

/-! ### Reduction of `allThreeSidesHexagons` to the double-sum table -/

/-- The finite set of parameter triples `⟨a, b, z₁⟩` indexing convex net hexagons touching all
three sides of the $n$-triangular net, where $x_1 = a + 1$ and $y_1 = b + 1$. -/
private def hexTriples (n : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Finset.Ico 1 (n - 1)).sigma fun a ↦
    (Finset.Ico (n - 1 - a) (n - 1)).sigma fun b ↦
      Finset.Ico (n - min a b) n

private lemma card_hexTriples (n : ℕ) :
    (hexTriples n).card =
      ∑ a ∈ Finset.Ico 1 (n - 1), ∑ b ∈ Finset.Ico (n - 1 - a) (n - 1), min a b := by
  unfold hexTriples
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_Ico] at ha hb
  rw [Nat.card_Ico]
  omega

/-- The number of convex hexagons touching all three boundary sides $O A_n$, $O B_n$, and $A_n B_n$
equals the double sum $\sum_{a=1}^{n-2} \sum_{b=n-1-a}^{n-2} \min(a, b)$
(`main.tex`, lines 387–400, 409–421). -/
theorem card_allThreeSidesHexagons_eq_sum_min (n : ℕ) :
    (allThreeSidesHexagons n).card =
      ∑ a ∈ Finset.Ico 1 (n - 1), ∑ b ∈ Finset.Ico (n - 1 - a) (n - 1), min a b := by
  rw [card_allThreeSidesHexagons_eq_card_box, ← card_hexTriples]
  symm
  refine Finset.card_bij
    (fun p hp ↦
      ⟨0, p.1 + 1, 0, p.2.1 + 1, 0, p.2.2,
        by
          simp only [hexTriples, Finset.mem_sigma, Finset.mem_Ico] at hp
          omega,
        by
          simp only [hexTriples, Finset.mem_sigma, Finset.mem_Ico] at hp
          omega,
        by
          simp only [hexTriples, Finset.mem_sigma, Finset.mem_Ico] at hp
          omega⟩)
    ?_ ?_ ?_
  · intro p hp
    simp only [hexTriples, Finset.mem_sigma, Finset.mem_Ico] at hp
    rw [GridBox.mem_allThreeSidesHexagonBoxes, GridBox.isHexagonBox_iff]
    refine ⟨fun d ↦ ?_, rfl, rfl, rfl⟩
    fin_cases d <;> simp <;> omega
  · rintro ⟨a₁, b₁, z₁⟩ _ ⟨a₂, b₂, z₂⟩ _ h
    have hx := congrArg GridBox.x₁ h
    have hy := congrArg GridBox.y₁ h
    have hz := congrArg GridBox.z₁ h
    dsimp only at hx hy hz
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    subst ha hb hz
    rfl
  · intro B hB
    rw [GridBox.mem_allThreeSidesHexagonBoxes, GridBox.isHexagonBox_iff] at hB
    rcases hB with ⟨hside, hx0, hy0, hz0⟩
    have h0 := hside 0
    have h1 := hside 1
    have h2 := hside 2
    have h3 := hside 3
    have h4 := hside 4
    have h5 := hside 5
    simp only [GridBox.sideLength_zero, GridBox.sideLength_one, GridBox.sideLength_two,
      GridBox.sideLength_three, GridBox.sideLength_four, GridBox.sideLength_five,
      hx0, hy0, hz0] at h0 h1 h2 h3 h4 h5
    refine ⟨⟨B.x₁ - 1, B.y₁ - 1, B.z₁⟩, ?_, ?_⟩
    · simp only [hexTriples, Finset.mem_sigma, Finset.mem_Ico]
      omega
    · ext <;> dsimp only <;> omega

/-! ### Square-minus-triangular row decomposition -/

private lemma sum_Ico_min_add_sum_range_of_le {a r : ℕ} (har : a ≤ r) :
    (∑ b ∈ Finset.Ico r (a + r), min a b) + (∑ j ∈ Finset.range (a + 1 - r), j) = a ^ 2 := by
  have h1 : ∑ b ∈ Finset.Ico r (a + r), min a b = a ^ 2 := by
    have hcongr : ∑ b ∈ Finset.Ico r (a + r), min a b = ∑ _b ∈ Finset.Ico r (a + r), a := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_Ico] at hb
      omega
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hsub : a + r - r = a := by omega
    rw [hsub, sq]
  have h2 : ∑ j ∈ Finset.range (a + 1 - r), j = 0 := by
    have hle : a + 1 - r = 0 ∨ a + 1 - r = 1 := by omega
    rcases hle with h0 | h1'
    · simp [h0]
    · simp [h1']
  omega

private lemma sum_Ico_min_add_sum_range_step {a r : ℕ} (hra : r < a) :
    (∑ b ∈ Finset.Ico r (a + r), min a b) + (∑ j ∈ Finset.range (a + 1 - r), j) =
      (∑ b ∈ Finset.Ico (r + 1) (a + (r + 1)), min a b) +
        (∑ j ∈ Finset.range (a + 1 - (r + 1)), j) := by
  have hbot :
      ∑ b ∈ Finset.Ico r (a + r), min a b =
        min a r + ∑ b ∈ Finset.Ico (r + 1) (a + r), min a b := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have htop :
      ∑ b ∈ Finset.Ico (r + 1) (a + (r + 1)), min a b =
        (∑ b ∈ Finset.Ico (r + 1) (a + r), min a b) + min a (a + r) := by
    have hEq : a + (r + 1) = a + r + 1 := by omega
    rw [hEq, Finset.sum_Ico_succ_top (by omega)]
  have hrange :
      ∑ j ∈ Finset.range (a + 1 - r), j =
        (∑ j ∈ Finset.range (a + 1 - (r + 1)), j) + (a - r) := by
    have hEq1 : a + 1 - r = (a - r) + 1 := by omega
    have hEq2 : a + 1 - (r + 1) = a - r := by omega
    rw [hEq1, hEq2, Finset.sum_range_succ]
  have hmin1 : min a r = r := by omega
  have hmin2 : min a (a + r) = a := by omega
  omega

private lemma sum_Ico_min_add_sum_range_aux (a : ℕ) :
    ∀ k r : ℕ, a - r = k →
      (∑ b ∈ Finset.Ico r (a + r), min a b) + (∑ j ∈ Finset.range (a + 1 - r), j) = a ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro r hr
    exact sum_Ico_min_add_sum_range_of_le (by omega)
  | succ k ih =>
    intro r hr
    rw [sum_Ico_min_add_sum_range_step (by omega)]
    exact ih (r + 1) (by omega)

private lemma sum_Ico_min_add_sum_range (a r : ℕ) :
    (∑ b ∈ Finset.Ico r (a + r), min a b) + (∑ j ∈ Finset.range (a + 1 - r), j) = a ^ 2 :=
  sum_Ico_min_add_sum_range_aux a (a - r) r rfl

private lemma sum_Ico_one_eq_sum_range (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, j = ∑ j ∈ Finset.range m, j := by
  cases m with
  | zero => simp
  | succ m =>
    symm
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), zero_add]

/-- Square-minus-triangular decomposition of $g(n) - g(n - 1)$
(`main.tex`, lines 401–405, 422–426). -/
theorem card_allThreeSidesHexagons_add_sum_triangular (n : ℕ) :
    (allThreeSidesHexagons n).card +
        ∑ a ∈ Finset.Ico 1 (n - 1), ∑ j ∈ Finset.Ico 1 (2 * a + 2 - n), j =
      ∑ a ∈ Finset.Ico 1 (n - 1), a ^ 2 := by
  rw [card_allThreeSidesHexagons_eq_sum_min, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha
  rw [sum_Ico_one_eq_sum_range]
  have h1 : n - 1 = a + (n - 1 - a) := by omega
  have h2 : 2 * a + 2 - n = a + 1 - (n - 1 - a) := by omega
  rw [h2]
  nth_rw 2 [h1]
  exact sum_Ico_min_add_sum_range a (n - 1 - a)

/-! ### Base cases $g(3) = 1$ and $H(3) = 1$ -/

private lemma card_allThreeSidesHexagons_three : (allThreeSidesHexagons 3).card = 1 := by
  rw [card_allThreeSidesHexagons_eq_sum_min]
  decide

/-- Base case $g(3) = 1$ (`main.tex`, lines 381–382). -/
@[simp]
theorem bothSidesHexagonCount_three : bothSidesHexagonCount 3 = 1 := by
  have h := bothSidesHexagonCount_succ 2
  rw [bothSidesHexagonCount_two, card_allThreeSidesHexagons_three] at h
  exact h

/-- Base case $H(3) = 1$ (`main.tex`, lines 381–382). -/
@[simp]
theorem hexagonCount_three : hexagonCount 3 = 1 := by
  have h := hexagonCount_add_two 1
  rw [hexagonCount_one, hexagonCount_two, bothSidesHexagonCount_three] at h
  omega

/-! ### Evaluation of $g(2k + 1) - g(2k)$, $g(2k) - g(2k - 1)$, and closed form of $g(n)$ -/

private lemma two_mul_sum_Ico_one_id (m : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 m, j = m * (m - 1) := by
  rw [sum_Ico_one_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_sq_Ico_add_two {n : ℕ} (hn : 2 ≤ n) :
    (∑ a ∈ Finset.Ico 1 (n + 2 - 1), a ^ 2) =
      (∑ a ∈ Finset.Ico 1 (n - 1), a ^ 2) + (n - 1) ^ 2 + n ^ 2 := by
  have h1 : n + 2 - 1 = (n - 1) + 1 + 1 := by omega
  have h2 : (n - 1) + 1 = n := by omega
  rw [h1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), h2]

private lemma sum_triangular_Ico_add_two {n : ℕ} (hn : 2 ≤ n) :
    (∑ a ∈ Finset.Ico 1 (n + 2 - 1), ∑ j ∈ Finset.Ico 1 (2 * a + 2 - (n + 2)), j) =
      (∑ a ∈ Finset.Ico 1 (n - 1), ∑ j ∈ Finset.Ico 1 (2 * a + 2 - n), j) +
        ∑ j ∈ Finset.Ico 1 n, j := by
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hbot : ∑ j ∈ Finset.Ico 1 (2 * 1 + 2 - (n + 2)), j = 0 := by
    have h0 : 2 * 1 + 2 - (n + 2) = 0 := by omega
    simp [h0]
  rw [hbot, zero_add]
  have hshift :
      (∑ a ∈ Finset.Ico 2 (n + 1), ∑ j ∈ Finset.Ico 1 (2 * a + 2 - (n + 2)), j) =
        ∑ a ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 (2 * a + 2 - n), j := by
    have hEq : (2 : ℕ) = 1 + 1 := rfl
    rw [hEq, ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have harg : 2 * (a + 1) + 2 - (n + 2) = 2 * a + 2 - n := by omega
    rw [harg]
  rw [hshift]
  have hn1 : n = (n - 1) + 1 := by omega
  nth_rw 1 [hn1]
  rw [Finset.sum_Ico_succ_top (by omega)]
  have htop : 2 * (n - 1) + 2 - n = n := by omega
  rw [htop]

private lemma two_mul_card_allThreeSidesHexagons_add_two {n : ℕ} (hn : 2 ≤ n) :
    2 * ((allThreeSidesHexagons (n + 2)).card : ℤ) =
      2 * ((allThreeSidesHexagons n).card : ℤ) +
        2 * ((n : ℤ) - 1) ^ 2 + 2 * (n : ℤ) ^ 2 - (n : ℤ) * ((n : ℤ) - 1) := by
  have h1 := card_allThreeSidesHexagons_add_sum_triangular n
  have h2 := card_allThreeSidesHexagons_add_sum_triangular (n + 2)
  rw [sum_sq_Ico_add_two hn, sum_triangular_Ico_add_two hn] at h2
  have h3 := two_mul_sum_Ico_one_id n
  have h4 :
      2 * (allThreeSidesHexagons (n + 2)).card + n * (n - 1) =
        2 * (allThreeSidesHexagons n).card + 2 * (n - 1) ^ 2 + 2 * n ^ 2 := by
    omega
  have h4Z :
      ((2 * (allThreeSidesHexagons (n + 2)).card + n * (n - 1) : ℕ) : ℤ) =
        ((2 * (allThreeSidesHexagons n).card + 2 * (n - 1) ^ 2 + 2 * n ^ 2 : ℕ) : ℤ) :=
    congrArg Nat.cast h4
  have hn1 : 1 ≤ n := by omega
  push_cast [hn1] at h4Z
  linarith

/-- Closed-form polynomial for $2 \cdot |\text{allThreeSidesHexagons}(2k + 1)|$
(`main.tex`, line 406). -/
theorem card_allThreeSidesHexagons_odd (k : ℕ) :
    2 * ((allThreeSidesHexagons (2 * k + 1)).card : ℤ) =
      (k : ℤ) * (4 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1) := by
  induction k with
  | zero =>
    have h0 : (allThreeSidesHexagons 1).card = 0 := by
      rw [card_allThreeSidesHexagons_eq_sum_min]
      decide
    simp [h0]
  | succ k ih =>
    cases k with
    | zero =>
      simp [card_allThreeSidesHexagons_three]
    | succ k =>
      have hstep :=
        two_mul_card_allThreeSidesHexagons_add_two (n := 2 * (k + 1) + 1) (by omega)
      have hEq : 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 1 + 2 := by omega
      rw [hEq, hstep, ih]
      push_cast
      ring

/-- Closed-form polynomial for $2 \cdot |\text{allThreeSidesHexagons}(2k)|$ for $k \ge 1$
(`main.tex`, line 427). -/
theorem card_allThreeSidesHexagons_even {k : ℕ} (hk : 1 ≤ k) :
    2 * ((allThreeSidesHexagons (2 * k)).card : ℤ) =
      ((k : ℤ) - 1) * (4 * (k : ℤ) ^ 2 - 5 * (k : ℤ) + 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 : (allThreeSidesHexagons 2).card = 0 := by
      rw [card_allThreeSidesHexagons_eq_sum_min]
      decide
    simp [h2]
  | succ k hk ih =>
    have hstep := two_mul_card_allThreeSidesHexagons_add_two (n := 2 * k) (by omega)
    have hEq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hEq, hstep, ih]
    push_cast
    ring

/-- Integer form of the odd boundary step identity:
$2 g(2k + 1) = 2 g(2k) + k (4k^2 - 3k + 1)$
(`main.tex`, line 406). -/
theorem two_mul_bothSidesHexagonCount_odd_step (k : ℕ) :
    2 * (bothSidesHexagonCount (2 * k + 1) : ℤ) =
      2 * (bothSidesHexagonCount (2 * k) : ℤ) +
        (k : ℤ) * (4 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1) := by
  have hsucc : (bothSidesHexagonCount (2 * k + 1) : ℤ) =
      (bothSidesHexagonCount (2 * k) : ℤ) + (allThreeSidesHexagons (2 * k + 1)).card := by
    exact_mod_cast bothSidesHexagonCount_succ (2 * k)
  have hodd := card_allThreeSidesHexagons_odd k
  linarith

/-- Odd boundary step identity $g(2k + 1) = g(2k) + \frac{k}{2}(4k^2 - 3k + 1)$ over $\mathbb{Q}$
(`main.tex`, line 406). -/
theorem bothSidesHexagonCount_odd_step (k : ℕ) :
    (bothSidesHexagonCount (2 * k + 1) : ℚ) =
      bothSidesHexagonCount (2 * k) +
        ((k : ℚ) / 2) * (4 * (k : ℚ) ^ 2 - 3 * (k : ℚ) + 1) := by
  have h : 2 * (bothSidesHexagonCount (2 * k + 1) : ℚ) =
      2 * (bothSidesHexagonCount (2 * k) : ℚ) +
        (k : ℚ) * (4 * (k : ℚ) ^ 2 - 3 * (k : ℚ) + 1) := by
    exact_mod_cast two_mul_bothSidesHexagonCount_odd_step k
  linarith

/-- Integer form of the even boundary step identity for $k \ge 1$:
$2 g(2k) = 2 g(2k - 1) + (k - 1)(4k^2 - 5k + 2)$
(`main.tex`, line 427). -/
theorem two_mul_bothSidesHexagonCount_even_step {k : ℕ} (hk : 1 ≤ k) :
    2 * (bothSidesHexagonCount (2 * k) : ℤ) =
      2 * (bothSidesHexagonCount (2 * k - 1) : ℤ) +
        ((k : ℤ) - 1) * (4 * (k : ℤ) ^ 2 - 5 * (k : ℤ) + 2) := by
  have hEq : 2 * k - 1 + 1 = 2 * k := by omega
  have hsucc : (bothSidesHexagonCount (2 * k) : ℤ) =
      (bothSidesHexagonCount (2 * k - 1) : ℤ) + (allThreeSidesHexagons (2 * k)).card := by
    have h := bothSidesHexagonCount_succ (2 * k - 1)
    rw [hEq] at h
    exact_mod_cast h
  have heven := card_allThreeSidesHexagons_even hk
  linarith

/-- Even boundary step identity $g(2k) = g(2k - 1) + \frac{k - 1}{2}(4k^2 - 5k + 2)$ over
$\mathbb{Q}$ for $k \ge 1$ (`main.tex`, line 427). -/
theorem bothSidesHexagonCount_even_step {k : ℕ} (hk : 1 ≤ k) :
    (bothSidesHexagonCount (2 * k) : ℚ) =
      bothSidesHexagonCount (2 * k - 1) +
        (((k : ℚ) - 1) / 2) * (4 * (k : ℚ) ^ 2 - 5 * (k : ℚ) + 2) := by
  have h : 2 * (bothSidesHexagonCount (2 * k) : ℚ) =
      2 * (bothSidesHexagonCount (2 * k - 1) : ℚ) +
        ((k : ℚ) - 1) * (4 * (k : ℚ) ^ 2 - 5 * (k : ℚ) + 2) := by
    exact_mod_cast two_mul_bothSidesHexagonCount_even_step hk
  linarith

private lemma bothSidesHexagonCount_even_and_odd_int (k : ℕ) :
    2 * (bothSidesHexagonCount (2 * k) : ℤ) =
        (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1) ∧
      (bothSidesHexagonCount (2 * k + 1) : ℤ) = (k : ℤ) ^ 4 := by
  induction k with
  | zero =>
    simp [bothSidesHexagonCount_zero, bothSidesHexagonCount_one]
  | succ k ih =>
    have heven :
        2 * (bothSidesHexagonCount (2 * (k + 1)) : ℤ) =
          (k + 1 : ℤ) * ((k + 1 : ℤ) - 1) * (2 * (k + 1 : ℤ) ^ 2 - 2 * (k + 1 : ℤ) + 1) := by
      have hstep := two_mul_bothSidesHexagonCount_even_step (k := k + 1) (by omega)
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub, ih.2] at hstep
      push_cast at hstep ⊢
      linarith
    refine ⟨heven, ?_⟩
    have hstep := two_mul_bothSidesHexagonCount_odd_step (k + 1)
    rw [heven] at hstep
    push_cast at hstep ⊢
    linarith

/-- Integer form of the closed formula for $g(2k)$:
$2 g(2k) = k (k - 1)(2k^2 - 2k + 1)$ (`main.tex`, line 431). -/
theorem two_mul_bothSidesHexagonCount_even (k : ℕ) :
    2 * (bothSidesHexagonCount (2 * k) : ℤ) =
      (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1) :=
  (bothSidesHexagonCount_even_and_odd_int k).1

/-- Closed formula for $g(2k) = \frac{1}{2} k (k - 1)(2k^2 - 2k + 1)$ over $\mathbb{Q}$
(`main.tex`, line 431). -/
theorem bothSidesHexagonCount_even (k : ℕ) :
    (bothSidesHexagonCount (2 * k) : ℚ) =
      (1 : ℚ) / 2 * (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) ^ 2 - 2 * (k : ℚ) + 1) := by
  have h : 2 * (bothSidesHexagonCount (2 * k) : ℚ) =
      (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) ^ 2 - 2 * (k : ℚ) + 1) := by
    exact_mod_cast two_mul_bothSidesHexagonCount_even k
  linarith

/-- Closed formula for $g(2k + 1) = k^4$ over $\mathbb{Z}$
(`main.tex`, line 432). -/
theorem bothSidesHexagonCount_odd_int (k : ℕ) :
    (bothSidesHexagonCount (2 * k + 1) : ℤ) = (k : ℤ) ^ 4 :=
  (bothSidesHexagonCount_even_and_odd_int k).2

/-- Closed formula for $g(2k + 1) = k^4$ over $\mathbb{N}$
(`main.tex`, line 432). -/
theorem bothSidesHexagonCount_odd (k : ℕ) :
    bothSidesHexagonCount (2 * k + 1) = k ^ 4 := by
  exact_mod_cast bothSidesHexagonCount_odd_int k

/-- Closed formula for $g(2k + 1) = k^4$ over $\mathbb{Q}$
(`main.tex`, line 432). -/
theorem bothSidesHexagonCount_odd_rat (k : ℕ) :
    (bothSidesHexagonCount (2 * k + 1) : ℚ) = (k : ℚ) ^ 4 := by
  exact_mod_cast bothSidesHexagonCount_odd_int k

/-! ### First differences of $H(n)$ and Theorem 3.1 (Equation (3)) -/

private lemma thirty_mul_hexagonCount_diff_pair (k : ℕ) :
    30 * ((hexagonCount (2 * k + 1) : ℤ) - hexagonCount (2 * k)) =
        (k : ℤ) * (12 * (k : ℤ) ^ 4 + 15 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 - 2) ∧
      30 * ((hexagonCount (2 * (k + 1)) : ℤ) - hexagonCount (2 * k + 1)) =
        (k + 1 : ℤ) *
          (12 * (k + 1 : ℤ) ^ 4 - 15 * (k + 1 : ℤ) ^ 3 + 5 * (k + 1 : ℤ) ^ 2 - 2) := by
  induction k with
  | zero =>
    simp [hexagonCount_zero, hexagonCount_one, hexagonCount_two]
  | succ k ih =>
    have hrec1 :
        (hexagonCount (2 * (k + 1) + 1) : ℤ) - hexagonCount (2 * (k + 1)) =
          ((hexagonCount (2 * (k + 1)) : ℤ) - hexagonCount (2 * k + 1)) +
            bothSidesHexagonCount (2 * (k + 1) + 1) := by
      have h := hexagonCount_add_two (2 * k + 1)
      have h1 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, h2] at h
      have hZ : (hexagonCount (2 * (k + 1) + 1) : ℤ) + hexagonCount (2 * k + 1) =
          2 * (hexagonCount (2 * (k + 1)) : ℤ) + bothSidesHexagonCount (2 * (k + 1) + 1) := by
        exact_mod_cast h
      linarith
    have hodd_diff :
        30 * ((hexagonCount (2 * (k + 1) + 1) : ℤ) - hexagonCount (2 * (k + 1))) =
          (k + 1 : ℤ) *
            (12 * (k + 1 : ℤ) ^ 4 + 15 * (k + 1 : ℤ) ^ 3 + 5 * (k + 1 : ℤ) ^ 2 - 2) := by
      have hg_odd := bothSidesHexagonCount_odd_int (k + 1)
      have h30 :
          30 * ((hexagonCount (2 * (k + 1) + 1) : ℤ) - hexagonCount (2 * (k + 1))) =
            30 * ((hexagonCount (2 * (k + 1)) : ℤ) - hexagonCount (2 * k + 1)) +
              30 * (bothSidesHexagonCount (2 * (k + 1) + 1) : ℤ) := by
        linarith
      rw [h30, ih.2, hg_odd]
      push_cast
      ring
    refine ⟨hodd_diff, ?_⟩
    have hrec2 :
        (hexagonCount (2 * (k + 2)) : ℤ) - hexagonCount (2 * (k + 1) + 1) =
          ((hexagonCount (2 * (k + 1) + 1) : ℤ) - hexagonCount (2 * (k + 1))) +
            bothSidesHexagonCount (2 * (k + 2)) := by
      have h := hexagonCount_add_two (2 * (k + 1))
      have h1 : 2 * (k + 1) + 2 = 2 * (k + 2) := by omega
      rw [h1] at h
      have hZ : (hexagonCount (2 * (k + 2)) : ℤ) + hexagonCount (2 * (k + 1)) =
          2 * (hexagonCount (2 * (k + 1) + 1) : ℤ) + bothSidesHexagonCount (2 * (k + 2)) := by
        exact_mod_cast h
      linarith
    have hg_even := two_mul_bothSidesHexagonCount_even (k + 2)
    have h30 :
        30 * ((hexagonCount (2 * (k + 2)) : ℤ) - hexagonCount (2 * (k + 1) + 1)) =
          30 * ((hexagonCount (2 * (k + 1) + 1) : ℤ) - hexagonCount (2 * (k + 1))) +
            15 * (2 * (bothSidesHexagonCount (2 * (k + 2)) : ℤ)) := by
      linarith
    rw [h30, hodd_diff, hg_even]
    push_cast
    ring

/-- Integer form of the first difference $30 (H(2k) - H(2k - 1)) = k(12k^4 - 15k^3 + 5k^2 - 2)$
for $k \ge 1$ (`main.tex`, line 436). -/
theorem thirty_mul_hexagonCount_even_sub_odd {k : ℕ} (hk : 1 ≤ k) :
    30 * ((hexagonCount (2 * k) : ℤ) - hexagonCount (2 * k - 1)) =
      (k : ℤ) * (12 * (k : ℤ) ^ 4 - 15 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 - 2) := by
  rcases k with _ | k
  · omega
  · have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    simpa [Nat.cast_add, Nat.cast_one] using (thirty_mul_hexagonCount_diff_pair k).2

/-- First difference $H(2k) - H(2k - 1) = \frac{k}{30}(12k^4 - 15k^3 + 5k^2 - 2)$ over $\mathbb{Q}$
for $k \ge 1$ (`main.tex`, line 436). -/
theorem hexagonCount_even_sub_odd {k : ℕ} (hk : 1 ≤ k) :
    (hexagonCount (2 * k) : ℚ) - hexagonCount (2 * k - 1) =
      ((k : ℚ) / 30) * (12 * (k : ℚ) ^ 4 - 15 * (k : ℚ) ^ 3 + 5 * (k : ℚ) ^ 2 - 2) := by
  have h : 30 * ((hexagonCount (2 * k) : ℚ) - hexagonCount (2 * k - 1)) =
      (k : ℚ) * (12 * (k : ℚ) ^ 4 - 15 * (k : ℚ) ^ 3 + 5 * (k : ℚ) ^ 2 - 2) := by
    exact_mod_cast thirty_mul_hexagonCount_even_sub_odd hk
  linarith

/-- Integer form of the first difference $30 (H(2k + 1) - H(2k)) = k(12k^4 + 15k^3 + 5k^2 - 2)$
(`main.tex`, line 437). -/
theorem thirty_mul_hexagonCount_odd_sub_even (k : ℕ) :
    30 * ((hexagonCount (2 * k + 1) : ℤ) - hexagonCount (2 * k)) =
      (k : ℤ) * (12 * (k : ℤ) ^ 4 + 15 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 - 2) :=
  (thirty_mul_hexagonCount_diff_pair k).1

/-- First difference $H(2k + 1) - H(2k) = \frac{k}{30}(12k^4 + 15k^3 + 5k^2 - 2)$ over $\mathbb{Q}$
(`main.tex`, line 437). -/
theorem hexagonCount_odd_sub_even (k : ℕ) :
    (hexagonCount (2 * k + 1) : ℚ) - hexagonCount (2 * k) =
      ((k : ℚ) / 30) * (12 * (k : ℚ) ^ 4 + 15 * (k : ℚ) ^ 3 + 5 * (k : ℚ) ^ 2 - 2) := by
  have h : 30 * ((hexagonCount (2 * k + 1) : ℚ) - hexagonCount (2 * k)) =
      (k : ℚ) * (12 * (k : ℚ) ^ 4 + 15 * (k : ℚ) ^ 3 + 5 * (k : ℚ) ^ 2 - 2) := by
    exact_mod_cast thirty_mul_hexagonCount_odd_sub_even k
  linarith

/-- Cleared-denominator integer form of Theorem 3.1 (Equation (3)) for even $n = 2k$:
$60 H(2k) = 8k^6 - 5k^4 - 3k^2$ (`main.tex`, lines 365–371). -/
theorem sixty_mul_hexagonCount_even (k : ℕ) :
    60 * (hexagonCount (2 * k) : ℤ) =
      8 * (k : ℤ) ^ 6 - 5 * (k : ℤ) ^ 4 - 3 * (k : ℤ) ^ 2 := by
  induction k with
  | zero =>
    simp [hexagonCount_zero]
  | succ k ih =>
    have hdiff1 := thirty_mul_hexagonCount_odd_sub_even k
    have hdiff2 := thirty_mul_hexagonCount_even_sub_odd (k := k + 1) (by omega)
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub] at hdiff2
    have hstep :
        60 * (hexagonCount (2 * (k + 1)) : ℤ) =
          60 * (hexagonCount (2 * k) : ℤ) +
            2 * (30 * ((hexagonCount (2 * k + 1) : ℤ) - hexagonCount (2 * k))) +
            2 * (30 * ((hexagonCount (2 * (k + 1)) : ℤ) - hexagonCount (2 * k + 1))) := by
      linarith
    rw [hstep, ih, hdiff1, hdiff2]
    push_cast
    ring

/-- Cleared-denominator integer form of Theorem 3.1 (Equation (3)) for odd $n = 2k + 1$:
$60 H(2k + 1) = 8k^6 + 24k^5 + 25k^4 + 10k^3 - 3k^2 - 4k$
(`main.tex`, lines 365–371). -/
theorem sixty_mul_hexagonCount_odd (k : ℕ) :
    60 * (hexagonCount (2 * k + 1) : ℤ) =
      8 * (k : ℤ) ^ 6 + 24 * (k : ℤ) ^ 5 + 25 * (k : ℤ) ^ 4 +
        10 * (k : ℤ) ^ 3 - 3 * (k : ℤ) ^ 2 - 4 * (k : ℤ) := by
  have heven := sixty_mul_hexagonCount_even k
  have hdiff := thirty_mul_hexagonCount_odd_sub_even k
  have hstep :
      60 * (hexagonCount (2 * k + 1) : ℤ) =
        60 * (hexagonCount (2 * k) : ℤ) +
          2 * (30 * ((hexagonCount (2 * k + 1) : ℤ) - hexagonCount (2 * k))) := by
    linarith
  rw [hstep, heven, hdiff]
  ring

/-- Theorem 3.1 (Equation (3), odd case): for $n = 2k + 1$ ($k = 0, 1, 2, \dots$),
$H(2k + 1) = \frac{1}{60}(8k^6 + 24k^5 + 25k^4 + 10k^3 - 3k^2 - 4k)$
(`main.tex`, lines 365–371). -/
theorem hexagonCount_odd (k : ℕ) :
    (hexagonCount (2 * k + 1) : ℚ) =
      (1 : ℚ) / 60 *
        (8 * (k : ℚ) ^ 6 + 24 * (k : ℚ) ^ 5 + 25 * (k : ℚ) ^ 4 +
          10 * (k : ℚ) ^ 3 - 3 * (k : ℚ) ^ 2 - 4 * (k : ℚ)) := by
  have h : 60 * (hexagonCount (2 * k + 1) : ℚ) =
      8 * (k : ℚ) ^ 6 + 24 * (k : ℚ) ^ 5 + 25 * (k : ℚ) ^ 4 +
        10 * (k : ℚ) ^ 3 - 3 * (k : ℚ) ^ 2 - 4 * (k : ℚ) := by
    exact_mod_cast sixty_mul_hexagonCount_odd k
  linarith

/-- Theorem 3.1 (Equation (3), even case): for $n = 2k$,
$H(2k) = \frac{1}{60}(8k^6 - 5k^4 - 3k^2)$
(`main.tex`, lines 365–371). -/
theorem hexagonCount_even (k : ℕ) :
    (hexagonCount (2 * k) : ℚ) =
      (1 : ℚ) / 60 * (8 * (k : ℚ) ^ 6 - 5 * (k : ℚ) ^ 4 - 3 * (k : ℚ) ^ 2) := by
  have h : 60 * (hexagonCount (2 * k) : ℚ) =
      8 * (k : ℚ) ^ 6 - 5 * (k : ℚ) ^ 4 - 3 * (k : ℚ) ^ 2 := by
    exact_mod_cast sixty_mul_hexagonCount_even k
  linarith

/-- Theorem 3.1 (Equation (3)): the number $H(n)$ of convex hexagons in an $n$-triangular net
in the two cases $n = 2k + 1$ ($k \ge 0$) and $n = 2k$ ($k \ge 1$)
(`main.tex`, lines 362–372). -/
theorem hexagonCount_eq_of_odd_or_even (n : ℕ) :
    (∀ k : ℕ, n = 2 * k + 1 →
      (hexagonCount n : ℚ) =
        (1 : ℚ) / 60 *
          (8 * (k : ℚ) ^ 6 + 24 * (k : ℚ) ^ 5 + 25 * (k : ℚ) ^ 4 +
            10 * (k : ℚ) ^ 3 - 3 * (k : ℚ) ^ 2 - 4 * (k : ℚ))) ∧
    (∀ k : ℕ, 1 ≤ k → n = 2 * k →
      (hexagonCount n : ℚ) =
        (1 : ℚ) / 60 * (8 * (k : ℚ) ^ 6 - 5 * (k : ℚ) ^ 4 - 3 * (k : ℚ) ^ 2)) := by
  refine ⟨fun k hk ↦ ?_, fun k _ hk ↦ ?_⟩
  · subst hk
    exact hexagonCount_odd k
  · subst hk
    exact hexagonCount_even k

/-- Unified closed-form expression for the number $H(n)$ of convex hexagons in an $n$-triangular net
for all $n \in \mathbb{N}$ (Theorem 3.1, Equation (3),
`main.tex`, lines 362–372). -/
theorem hexagonCount_formula (n : ℕ) :
    (hexagonCount n : ℚ) =
      if n % 2 = 1 then
        let k : ℚ := (n / 2 : ℕ)
        (1 : ℚ) / 60 *
          (8 * k ^ 6 + 24 * k ^ 5 + 25 * k ^ 4 + 10 * k ^ 3 - 3 * k ^ 2 - 4 * k)
      else
        let k : ℚ := (n / 2 : ℕ)
        (1 : ℚ) / 60 * (8 * k ^ 6 - 5 * k ^ 4 - 3 * k ^ 2) := by
  split_ifs with h
  · have hn : n = 2 * (n / 2) + 1 := by omega
    nth_rw 1 [hn]
    exact hexagonCount_odd (n / 2)
  · have hn : n = 2 * (n / 2) := by omega
    nth_rw 1 [hn]
    exact hexagonCount_even (n / 2)

end Papers.arxiv_1012_4058
