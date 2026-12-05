module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Constantin Lalescu (C.C. Lalescu),
   "Patterns in the sine map bifurcation diagram", arXiv:1011.6552v1 (2010-11-30),
   https://arxiv.org/abs/1011.6552. Original paper copyright (c) 2010 Cristian Constantin
   Lalescu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1011_6552.BifurcationInvariant
public import Papers.arxiv_1011_6552.PatternIntersections

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Statement Discrepancies, Counterexamples, and Repaired Formulations

This module formalizes the three statement discrepancies in C. C. Lalescu, *Patterns in the sine
map bifurcation diagram* (`arXiv:1011.6552v1`), together with concrete counterexamples satisfying
all standing assumptions of the source text and the corresponding repaired formulations:

1. **Section 4 signed-branch notation (`sinemap.tex`, Eqs. (7)–(12), lines 90–109)**: the
   operators `psiPlus n (x, y) = psi^[n] (x, y)` and `psiMinus n (x, y) = psi^[n] (-x, y)` negate
   the first coordinate `x`, whereas points `(a, b) ∈ patternCurves n` have first coordinate `a`
   and arise from the vertical branches `psiYPlus n (a, a) = psi^[n] (a, a)` and
   `psiYMinus n (a, a) = psi^[n] (a, -a)`. We exhibit concrete counterexamples at
   `(3 * Real.pi / 2, 3 * Real.pi / 2)` and `(Real.pi / 2, Real.pi / 2)` for the literal `psiPlus` /
   `psiMinus` identities, and prove the repaired `psiYPlus` / `psiYMinus` identities.
2. **Section 5 invariance without continuity (`sinemap.tex`, Eqs. (13)–(14), lines 119–122)**:
   without continuity of `f : ℝ → ℝ`, merely assuming `f y ∈ [-1, 1]` for all `y` and
   `Set.range f = [-1, 1]` does not force
   `skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f`. We construct the explicit
   surjection `fDisc : ℝ → [-1, 1]` using the pairing-encoded chain `chainPt k j`, prove
   `(1, 0) ∈ fiberInvariantLimit fDisc` yet
   `(1, 0) ∉ skewFiberMap fDisc '' fiberInvariantLimit fDisc`, and record the repaired statement
   assuming continuity (`erratum2_repaired_continuous_invariance`).
3. **Section 5 pattern-curve intersections without parity symmetry (`sinemap.tex`, Eq. (15),
   lines 123–128)**: even for a smooth (`ContDiff ℝ ⊤`) surjection `f : ℝ → [-1, 1]`, cross-branch
   intersections in `fiberPatternCurves f n ∩ fiberPatternCurves f m` need not lie in
   `fiberInvariantLimit f` when neither `Function.Odd f` nor `Function.Even f` holds. Using
   `fShift y = -Real.cos (y - 1)`, we show
   `(1, -1) ∈ fiberPatternCurves fShift 0 ∩ fiberPatternCurves fShift 1` while
   `(1, -1) ∉ fiberIterateSet fShift 3`, hence `(1, -1) ∉ fiberInvariantLimit fShift`, and state
   the repaired theorem under continuity and parity symmetry
   (`erratum3_repaired_invariant_and_inter`).

## Main declarations

- `Papers.«arxiv-1011.6552».erratum1_line93_counterexample`,
  `Papers.«arxiv-1011.6552».erratum1_line106_counterexample`,
  `Papers.«arxiv-1011.6552».erratum1_repaired_mem_patternCurves_iff`,
  `Papers.«arxiv-1011.6552».erratum1_repaired_cross_step`,
  `Papers.«arxiv-1011.6552».erratum1_repaired_period_two_mul`.
- `Papers.«arxiv-1011.6552».chainPt`, `Papers.«arxiv-1011.6552».chainPt_def`,
  `Papers.«arxiv-1011.6552».chainPt_apply`, `Papers.«arxiv-1011.6552».chainPt_injective`,
  `Papers.«arxiv-1011.6552».chainPt_mem_Ico`.
- `Papers.«arxiv-1011.6552».fDisc`, `Papers.«arxiv-1011.6552».fDisc_def`,
  `Papers.«arxiv-1011.6552».fDisc_mem_Icc`, `Papers.«arxiv-1011.6552».range_fDisc`,
  `Papers.«arxiv-1011.6552».fDisc_eq_zero_iff`,
  `Papers.«arxiv-1011.6552».erratum2_mem_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».erratum2_notMem_image_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».erratum2_image_ne_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».erratum2_repaired_continuous_invariance`.
- `Papers.«arxiv-1011.6552».fShift`, `Papers.«arxiv-1011.6552».fShift_def`,
  `Papers.«arxiv-1011.6552».fShift_apply`, `Papers.«arxiv-1011.6552».contDiff_fShift`,
  `Papers.«arxiv-1011.6552».continuous_fShift`, `Papers.«arxiv-1011.6552».fShift_mem_Icc`,
  `Papers.«arxiv-1011.6552».range_fShift`,
  `Papers.«arxiv-1011.6552».erratum3_mem_fiberPatternCurves_inter`,
  `Papers.«arxiv-1011.6552».erratum3_notMem_fiberIterateSet_three`,
  `Papers.«arxiv-1011.6552».erratum3_notMem_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».erratum3_repaired_invariant_and_inter`.

## Source correspondence

- `sinemap.tex` (`arXiv:1011.6552v1`):
  - Section 4 (Exact results, Eqs. (7)–(12), lines 90–109): `erratum1_line93_counterexample`,
    `erratum1_line106_counterexample`, `erratum1_repaired_mem_patternCurves_iff`,
    `erratum1_repaired_cross_step`, `erratum1_repaired_period_two_mul`.
  - Section 5 (Generalization, Eqs. (13)–(14), lines 119–122): `chainPt`, `fDisc`,
    `erratum2_mem_fiberInvariantLimit`, `erratum2_notMem_image_fiberInvariantLimit`,
    `erratum2_image_ne_fiberInvariantLimit`, `erratum2_repaired_continuous_invariance`.
  - Section 5 (Generalization, Eq. (15), lines 123–128): `fShift`,
    `erratum3_mem_fiberPatternCurves_inter`, `erratum3_notMem_fiberIterateSet_three`,
    `erratum3_notMem_fiberInvariantLimit`, `erratum3_repaired_invariant_and_inter`.

## Formalization notes

All three compiled-source discrepancies from `sinemap.tex` (Section 4 Eqs. (7)–(12), lines
90–109; Section 5 Eqs. (13)–(14), lines 119–122; and Section 5 Eq. (15), lines 123–128) are
formalized in this module together with concrete counterexamples and repaired formulations.
-/

public section

namespace Papers.arxiv_1011_6552

section ErratumOne

private lemma sin_three_pi_div_two_eq : Real.sin (3 * Real.pi / 2) = -1 := by
  have hsplit : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [hsplit, Real.sin_add_pi_div_two, Real.cos_pi]

/-- Counterexample to the literal membership formula in Section 4 (`sinemap.tex`, line 93):
`(3 * Real.pi / 2, 3 * Real.pi / 2)` belongs to `patternCurves 0 ∩ patternCurves 1`, yet it does
not lie in
`{psiPlus 1 (3 * Real.pi / 2, 3 * Real.pi / 2), psiMinus 1 (3 * Real.pi / 2, 3 * Real.pi / 2)}`. -/
theorem erratum1_line93_counterexample :
    (3 * Real.pi / 2, 3 * Real.pi / 2) ∈ patternCurves 0 ∩ patternCurves 1 ∧
      (3 * Real.pi / 2, 3 * Real.pi / 2) ∉
        ({psiPlus 1 (3 * Real.pi / 2, 3 * Real.pi / 2),
          psiMinus 1 (3 * Real.pi / 2, 3 * Real.pi / 2)} : Set (ℝ × ℝ)) := by
  refine ⟨three_pi_div_two_mem_patternCurves_inter, ?_⟩
  rintro (h | h)
  · rw [psiPlus_apply, Function.iterate_one, psi_apply] at h
    have hsnd : 3 * Real.pi / 2 = 3 * Real.pi / 2 * Real.sin (3 * Real.pi / 2) :=
      congrArg Prod.snd h
    rw [sin_three_pi_div_two_eq] at hsnd
    linarith [Real.pi_pos]
  · rw [psiMinus_apply, Function.iterate_one, psi_apply] at h
    have hfst : 3 * Real.pi / 2 = -(3 * Real.pi / 2) := congrArg Prod.fst h
    linarith [Real.pi_pos]

/-- Counterexample to the sign-swap step in Section 4 (`sinemap.tex`, line 106):
`psiMinus 1 (psiPlus 1 (Real.pi / 2, Real.pi / 2))` differs from
`psiPlus 1 (psiMinus 1 (Real.pi / 2, Real.pi / 2))`. -/
theorem erratum1_line106_counterexample :
    psiMinus 1 (psiPlus 1 (Real.pi / 2, Real.pi / 2)) ≠
      psiPlus 1 (psiMinus 1 (Real.pi / 2, Real.pi / 2)) := by
  intro h
  simp only [psiMinus_apply, psiPlus_apply, Function.iterate_one, psi_apply,
    Real.sin_pi_div_two, mul_one, Real.sin_neg] at h
  have hsnd := congrArg Prod.snd h
  dsimp only at hsnd
  linarith [Real.pi_pos]

/-- Repaired Section 4 curve-membership identity using the vertical branch operators `psiYPlus`
and `psiYMinus`: `(a, b) ∈ patternCurves n` iff `(a, b) = psiYPlus n (a, a)` or
`(a, b) = psiYMinus n (a, a)`. -/
theorem erratum1_repaired_mem_patternCurves_iff (n : ℕ) (a b : ℝ) :
    (a, b) ∈ patternCurves n ↔
      (a, b) = psiYPlus n (a, a) ∨ (a, b) = psiYMinus n (a, a) :=
  mem_patternCurves_pair_iff n a b

/-- Repaired Section 4 sign-commutation identity: `psiYMinus p (psiYPlus n (a, a))` equals
`psiYPlus p (psiYMinus n (a, a))` for all `p, n : ℕ` and `a : ℝ`. -/
theorem erratum1_repaired_cross_step (p n : ℕ) (a : ℝ) :
    psiYMinus p (psiYPlus n (a, a)) = psiYPlus p (psiYMinus n (a, a)) := by
  rw [psiYMinus_apply, psiYPlus_apply, psiYPlus_apply, psiYMinus_apply,
    ← reflY_apply (psi^[n] (a, a)), ← iterate_psi_reflY, reflY_apply]

/-- Repaired Section 4 period-doubling deduction:
if `psiYPlus n (a, a) = psiYPlus p (psiYMinus n (a, a))`,
then `psiYPlus n (a, a)` has period `2 * p` under `psi`. -/
theorem erratum1_repaired_period_two_mul {n p : ℕ} {a : ℝ}
    (h : psiYPlus n (a, a) = psiYPlus p (psiYMinus n (a, a))) :
    Function.IsPeriodicPt psi (2 * p) (psiYPlus n (a, a)) := by
  have hstep : reflY (psi^[p] (psiYPlus n (a, a))) = psiYPlus n (a, a) := by
    rw [← iterate_psi_reflY, reflY_apply, ← psiYMinus_apply, erratum1_repaired_cross_step, ← h]
  have hhalf : psi^[p] (psiYPlus n (a, a)) = reflY (psiYPlus n (a, a)) := by
    calc
      psi^[p] (psiYPlus n (a, a))
          = reflY (reflY (psi^[p] (psiYPlus n (a, a)))) := (reflY_reflY _).symm
      _ = reflY (psiYPlus n (a, a)) := congrArg reflY hstep
  rw [Function.IsPeriodicPt, Function.IsFixedPt, two_mul, Function.iterate_add_apply, hhalf,
    reflY_apply, ← psiYMinus_apply, erratum1_repaired_cross_step, ← h]

end ErratumOne

section ErratumTwo

/-- Pairing-encoded point `-(1 / (Nat.pair k j + 2))` in `[-1 / 2, 0)` used to construct the
discontinuous surjection `fDisc : ℝ → [-1, 1]`. -/
@[expose] noncomputable def chainPt (k j : ℕ) : ℝ :=
  -(1 / ((Nat.pair k j : ℝ) + 2))

/-- Definitional characterization of `Papers.«arxiv-1011.6552».chainPt`. -/
theorem chainPt_def :
    chainPt = fun k j ↦ -(1 / ((Nat.pair k j : ℝ) + 2)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».chainPt`. -/
@[simp, grind =]
theorem chainPt_apply (k j : ℕ) :
    chainPt k j = -(1 / ((Nat.pair k j : ℝ) + 2)) := rfl

/-- `chainPt` is jointly injective in both natural-number arguments. -/
theorem chainPt_injective : Function.Injective2 chainPt := by
  intro k₁ k₂ j₁ j₂ h
  rw [chainPt_apply, chainPt_apply] at h
  have hpos₁ : (0 : ℝ) < (Nat.pair k₁ j₁ : ℝ) + 2 := by positivity
  have hpos₂ : (0 : ℝ) < (Nat.pair k₂ j₂ : ℝ) + 2 := by positivity
  have hinv : 1 / ((Nat.pair k₁ j₁ : ℝ) + 2) = 1 / ((Nat.pair k₂ j₂ : ℝ) + 2) := by
    linarith
  have hden : (Nat.pair k₁ j₁ : ℝ) + 2 = (Nat.pair k₂ j₂ : ℝ) + 2 := by
    rwa [one_div, one_div, inv_inj] at hinv
  have hpair : Nat.pair k₁ j₁ = Nat.pair k₂ j₂ := by
    exact_mod_cast add_right_cancel hden
  exact Nat.pair_eq_pair.mp hpair

private lemma chainPt_gt_neg_one (k j : ℕ) : -1 < chainPt k j := by
  rw [chainPt_apply]
  have hden : (2 : ℝ) ≤ (Nat.pair k j : ℝ) + 2 := by
    have hn : (0 : ℝ) ≤ (Nat.pair k j : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiv : 1 / ((Nat.pair k j : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

private lemma chainPt_lt_zero (k j : ℕ) : chainPt k j < 0 := by
  rw [chainPt_apply]
  have hpos : (0 : ℝ) < (Nat.pair k j : ℝ) + 2 := by positivity
  have hdiv : 0 < 1 / ((Nat.pair k j : ℝ) + 2) := one_div_pos.mpr hpos
  linarith

/-- Every `chainPt k j` belongs to `Set.Ico (-1 : ℝ) 0`. -/
theorem chainPt_mem_Ico (k j : ℕ) :
    chainPt k j ∈ Set.Ico (-1 : ℝ) 0 :=
  ⟨(chainPt_gt_neg_one k j).le, chainPt_lt_zero k j⟩

/-- Explicit discontinuous surjection `fDisc : ℝ → [-1, 1]` whose skew-product limit set
`fiberInvariantLimit fDisc` fails to satisfy `skewFiberMap fDisc '' S = S`. -/
@[expose] noncomputable def fDisc (y : ℝ) : ℝ := by
  classical
  exact
    if y ∈ Set.Ioo (0 : ℝ) 1 then 0
    else if h2 : ∃ k j : ℕ, j < k ∧ y = chainPt k j then
      chainPt (Classical.choose h2) (Classical.choose (Classical.choose_spec h2) + 1)
    else if h3 : ∃ k : ℕ, y = chainPt k k then
      1 / (((Classical.choose h3 : ℕ) : ℝ) + 2)
    else if y ∈ Set.Ico (-1 : ℝ) 0 then y
    else if y ∈ Set.Ioc (1 : ℝ) 3 then (y - 1) / 2
    else if h6 : ∃ k : ℕ, y = (k : ℝ) + 4 then
      chainPt (Classical.choose h6) 0
    else -1

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fDisc`. -/
theorem fDisc_def :
    fDisc = fun y ↦ by
      classical
      exact
        if y ∈ Set.Ioo (0 : ℝ) 1 then 0
        else if h2 : ∃ k j : ℕ, j < k ∧ y = chainPt k j then
          chainPt (Classical.choose h2) (Classical.choose (Classical.choose_spec h2) + 1)
        else if h3 : ∃ k : ℕ, y = chainPt k k then
          1 / (((Classical.choose h3 : ℕ) : ℝ) + 2)
        else if y ∈ Set.Ico (-1 : ℝ) 0 then y
        else if y ∈ Set.Ioc (1 : ℝ) 3 then (y - 1) / 2
        else if h6 : ∃ k : ℕ, y = (k : ℝ) + 4 then
          chainPt (Classical.choose h6) 0
        else -1 := rfl

private lemma fDisc_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    fDisc y = 0 := by
  rw [fDisc_def]
  exact ite_eq_left hy

private lemma fDisc_chainPt_of_lt {k j : ℕ} (hjk : j < k) :
    fDisc (chainPt k j) = chainPt k (j + 1) := by
  have hnot1 : chainPt k j ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    linarith [chainPt_lt_zero k j, hmem.1]
  have h2 : ∃ k' j' : ℕ, j' < k' ∧ chainPt k j = chainPt k' j' := ⟨k, j, hjk, rfl⟩
  rw [fDisc_def]
  dsimp only
  rw [ite_eq_right hnot1, dite_eq_left h2]
  have hspec := Classical.choose_spec (Classical.choose_spec h2)
  obtain ⟨hk, hj⟩ := chainPt_injective hspec.2
  congr 1
  · exact hk.symm
  · exact congrArg (· + 1) hj.symm

private lemma fDisc_chainPt_self (k : ℕ) :
    fDisc (chainPt k k) = 1 / ((k : ℝ) + 2) := by
  have hnot1 : chainPt k k ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    linarith [chainPt_lt_zero k k, hmem.1]
  have hnot2 : ¬ ∃ k' j' : ℕ, j' < k' ∧ chainPt k k = chainPt k' j' := by
    rintro ⟨k', j', hjk, heq⟩
    obtain ⟨hk, hj⟩ := chainPt_injective heq
    omega
  have h3 : ∃ k' : ℕ, chainPt k k = chainPt k' k' := ⟨k, rfl⟩
  rw [fDisc_def]
  dsimp only
  rw [ite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left h3]
  have hspec : chainPt k k = chainPt (Classical.choose h3) (Classical.choose h3) :=
    Classical.choose_spec h3
  obtain ⟨hk, _⟩ := chainPt_injective hspec
  rw [← hk]

private lemma fDisc_of_mem_Ico {y : ℝ} (hy : y ∈ Set.Ico (-1 : ℝ) 0)
    (hnot : ∀ k j : ℕ, j ≤ k → y ≠ chainPt k j) :
    fDisc y = y := by
  have hnot1 : y ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    linarith [hy.2, hmem.1]
  have hnot2 : ¬ ∃ k j : ℕ, j < k ∧ y = chainPt k j := by
    rintro ⟨k, j, hjk, heq⟩
    exact hnot k j hjk.le heq
  have hnot3 : ¬ ∃ k : ℕ, y = chainPt k k := by
    rintro ⟨k, heq⟩
    exact hnot k k le_rfl heq
  rw [fDisc_def]
  dsimp only
  rw [ite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3, ite_eq_left hy]

private lemma fDisc_of_mem_Ioc {y : ℝ} (hy : y ∈ Set.Ioc (1 : ℝ) 3) :
    fDisc y = (y - 1) / 2 := by
  have hnot1 : y ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    linarith [hy.1, hmem.2]
  have hnot2 : ¬ ∃ k j : ℕ, j < k ∧ y = chainPt k j := by
    rintro ⟨k, j, _, heq⟩
    linarith [hy.1, chainPt_lt_zero k j, heq]
  have hnot3 : ¬ ∃ k : ℕ, y = chainPt k k := by
    rintro ⟨k, heq⟩
    linarith [hy.1, chainPt_lt_zero k k, heq]
  have hnot4 : y ∉ Set.Ico (-1 : ℝ) 0 := by
    intro hmem
    linarith [hy.1, hmem.2]
  rw [fDisc_def]
  dsimp only
  rw [ite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3, ite_eq_right hnot4,
    ite_eq_left hy]

private lemma fDisc_nat_add_four (k : ℕ) :
    fDisc ((k : ℝ) + 4) = chainPt k 0 := by
  have hk_ge : (4 : ℝ) ≤ (k : ℝ) + 4 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hnot1 : (k : ℝ) + 4 ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    linarith [hk_ge, hmem.2]
  have hnot2 : ¬ ∃ k' j' : ℕ, j' < k' ∧ (k : ℝ) + 4 = chainPt k' j' := by
    rintro ⟨k', j', _, heq⟩
    linarith [hk_ge, chainPt_lt_zero k' j', heq]
  have hnot3 : ¬ ∃ k' : ℕ, (k : ℝ) + 4 = chainPt k' k' := by
    rintro ⟨k', heq⟩
    linarith [hk_ge, chainPt_lt_zero k' k', heq]
  have hnot4 : (k : ℝ) + 4 ∉ Set.Ico (-1 : ℝ) 0 := by
    intro hmem
    linarith [hk_ge, hmem.2]
  have hnot5 : (k : ℝ) + 4 ∉ Set.Ioc (1 : ℝ) 3 := by
    intro hmem
    linarith [hk_ge, hmem.2]
  have h6 : ∃ k' : ℕ, (k : ℝ) + 4 = (k' : ℝ) + 4 := ⟨k, rfl⟩
  rw [fDisc_def]
  dsimp only
  rw [ite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3, ite_eq_right hnot4,
    ite_eq_right hnot5, dite_eq_left h6]
  have hspec : (k : ℝ) + 4 = ((Classical.choose h6 : ℕ) : ℝ) + 4 := Classical.choose_spec h6
  have hk_eq : k = Classical.choose h6 := by
    exact_mod_cast add_right_cancel hspec
  rw [← hk_eq]

private lemma fDisc_branch_cases (y : ℝ) :
    (y ∈ Set.Ioo (0 : ℝ) 1 ∧ fDisc y = 0) ∨
      (∃ k j : ℕ, j < k ∧ y = chainPt k j ∧ fDisc y = chainPt k (j + 1)) ∨
      (∃ k : ℕ, y = chainPt k k ∧ fDisc y = 1 / ((k : ℝ) + 2)) ∨
      (y ∈ Set.Ico (-1 : ℝ) 0 ∧ (∀ k j : ℕ, j ≤ k → y ≠ chainPt k j) ∧ fDisc y = y) ∨
      (y ∈ Set.Ioc (1 : ℝ) 3 ∧ fDisc y = (y - 1) / 2) ∨
      (∃ k : ℕ, y = (k : ℝ) + 4 ∧ fDisc y = chainPt k 0) ∨
      (y ∉ Set.Ioo (0 : ℝ) 1 ∧ y ∉ Set.Ico (-1 : ℝ) 0 ∧ y ∉ Set.Ioc (1 : ℝ) 3 ∧
        (∀ k : ℕ, y ≠ (k : ℝ) + 4) ∧ fDisc y = -1) := by
  by_cases h1 : y ∈ Set.Ioo (0 : ℝ) 1
  · exact Or.inl ⟨h1, fDisc_of_mem_Ioo h1⟩
  · by_cases h2 : ∃ k j : ℕ, j < k ∧ y = chainPt k j
    · obtain ⟨k, j, hjk, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨k, j, hjk, rfl, fDisc_chainPt_of_lt hjk⟩)
    · by_cases h3 : ∃ k : ℕ, y = chainPt k k
      · obtain ⟨k, rfl⟩ := h3
        exact Or.inr (Or.inr (Or.inl ⟨k, rfl, fDisc_chainPt_self k⟩))
      · by_cases h4 : y ∈ Set.Ico (-1 : ℝ) 0
        · have hnot : ∀ k j : ℕ, j ≤ k → y ≠ chainPt k j := by
            intro k j hjk heq
            rcases lt_or_eq_of_le hjk with hlt | hjeq
            · exact h2 ⟨k, j, hlt, heq⟩
            · exact h3 ⟨j, hjeq ▸ heq⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hnot, fDisc_of_mem_Ico h4 hnot⟩)))
        · by_cases h5 : y ∈ Set.Ioc (1 : ℝ) 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, fDisc_of_mem_Ioc h5⟩))))
          · by_cases h6 : ∃ k : ℕ, y = (k : ℝ) + 4
            · obtain ⟨k, rfl⟩ := h6
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨k, rfl, fDisc_nat_add_four k⟩)))))
            · have h7 : fDisc y = -1 := by
                rw [fDisc_def]
                dsimp only
                rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, ite_eq_right h4,
                  ite_eq_right h5, dite_eq_right h6]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨h1, h4, h5, fun k hk ↦ h6 ⟨k, hk⟩, h7⟩)))))

/-- `fDisc` maps every real number into `[-1, 1]`. -/
theorem fDisc_mem_Icc (y : ℝ) :
    fDisc y ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases fDisc_branch_cases y with
    ⟨_, hy⟩ | ⟨k, j, _, _, hy⟩ | ⟨k, _, hy⟩ | ⟨hmem, _, hy⟩ | ⟨hmem, hy⟩ | ⟨k, _, hy⟩ |
      ⟨_, _, _, _, hy⟩
  · rw [hy]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hy]
    have hm := chainPt_mem_Ico k (j + 1)
    exact ⟨hm.1, by linarith [hm.2]⟩
  · rw [hy, Set.mem_Icc]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hge : (2 : ℝ) ≤ (k : ℝ) + 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hle1 : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    exact ⟨by linarith [one_div_pos.mpr hpos], hle1⟩
  · rw [hy]
    exact ⟨hmem.1, by linarith [hmem.2]⟩
  · rw [hy, Set.mem_Icc]
    constructor <;> linarith [hmem.1, hmem.2]
  · rw [hy]
    have hm := chainPt_mem_Ico k 0
    exact ⟨hm.1, by linarith [hm.2]⟩
  · rw [hy]
    exact ⟨le_rfl, by norm_num⟩

/-- The range of `fDisc` equals `[-1, 1]`. -/
theorem range_fDisc : Set.range fDisc = Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact fDisc_mem_Icc y
  · intro z hz
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · by_cases hchain : ∃ k j : ℕ, j ≤ k ∧ z = chainPt k j
      · obtain ⟨k, j, hjk, rfl⟩ := hchain
        cases j with
        | zero => exact ⟨(k : ℝ) + 4, fDisc_nat_add_four k⟩
        | succ j' => exact ⟨chainPt k j', fDisc_chainPt_of_lt (Nat.lt_of_succ_le hjk)⟩
      · have hnot : ∀ k j : ℕ, j ≤ k → z ≠ chainPt k j := fun k j hjk heq ↦
          hchain ⟨k, j, hjk, heq⟩
        exact ⟨z, fDisc_of_mem_Ico ⟨hz.1, hz_neg⟩ hnot⟩
    · exact ⟨1 / 2, fDisc_of_mem_Ioo ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨2 * z + 1, fDisc_of_mem_Ioc ⟨by linarith, by linarith [hz.2]⟩ |>.trans ?_⟩
      ring

/-- Zero-fiber characterization of `fDisc`: `fDisc y = 0` iff `y ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem fDisc_eq_zero_iff (y : ℝ) :
    fDisc y = 0 ↔ y ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro hy0
    rcases fDisc_branch_cases y with
      ⟨hmem, _⟩ | ⟨k, j, _, _, hy⟩ | ⟨k, _, hy⟩ | ⟨hmem, _, hy⟩ | ⟨hmem, hy⟩ | ⟨k, _, hy⟩ |
        ⟨_, _, _, _, hy⟩
    · exact hmem
    · linarith [chainPt_lt_zero k (j + 1)]
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by positivity)
      linarith
    · linarith [hmem.2]
    · linarith [hmem.1]
    · linarith [chainPt_lt_zero k 0]
    · linarith
  · exact fDisc_of_mem_Ioo

private lemma iterate_skewFiberMap_one (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    (skewFiberMap f)^[n] (1, y) = (1, f^[n] y) := by
  rw [iterate_skewFiberMap]
  simp only [one_mul]

private lemma iterate_fDisc_nat_add_four (k j : ℕ) (hjk : j ≤ k) :
    fDisc^[j + 1] ((k : ℝ) + 4) = chainPt k j := by
  induction j with
  | zero =>
    rw [Function.iterate_one, fDisc_nat_add_four]
  | succ m ih =>
    have hmk : m < k := Nat.lt_of_succ_le hjk
    rw [Function.iterate_succ_apply', ih hmk.le, fDisc_chainPt_of_lt hmk]

private lemma iterate_fDisc_nat_add_four_eq_zero (k : ℕ) :
    fDisc^[k + 3] ((k : ℝ) + 4) = 0 := by
  have h1 : fDisc^[k + 2] ((k : ℝ) + 4) = 1 / ((k : ℝ) + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply',
      iterate_fDisc_nat_add_four k k le_rfl, fDisc_chainPt_self]
  have hmem : 1 / ((k : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hpos]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact ⟨one_div_pos.mpr hpos, hlt1⟩
  rw [show k + 3 = (k + 2) + 1 by omega, Function.iterate_succ_apply', h1, fDisc_of_mem_Ioo hmem]

/-- `(1, 0)` belongs to `fiberInvariantLimit fDisc`. -/
theorem erratum2_mem_fiberInvariantLimit :
    (1, 0) ∈ fiberInvariantLimit fDisc := by
  rw [mem_fiberInvariantLimit_iff]
  intro n
  refine fiberIterateSet_subset_of_le fDisc (Nat.le_add_right n 3) ?_
  rw [mem_fiberIterateSet_iff]
  refine ⟨(1, (n : ℝ) + 4), ?_⟩
  rw [iterate_skewFiberMap_one, iterate_fDisc_nat_add_four_eq_zero]

private lemma iterate_fDisc_mem_Icc {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    fDisc^[n] z ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Function.iterate_succ_apply']
  exact fDisc_mem_Icc _

private lemma fiberInvariantLimit_one_mem_iterate_image {y : ℝ}
    (hy : (1, y) ∈ fiberInvariantLimit fDisc) (n : ℕ) :
    y ∈ fDisc^[n] '' Set.Icc (-1 : ℝ) 1 := by
  have hmem : (1, y) ∈ fiberIterateSet fDisc (n + 1) :=
    (mem_fiberInvariantLimit_iff fDisc (1, y)).mp hy (n + 1)
  have hcone : (1, y) ∈ (skewFiberMap fDisc)^[n] '' fiberCone :=
    fiberIterateSet_succ_subset_iterate_image_fiberCone fDisc_mem_Icc n hmem
  rcases hcone with ⟨⟨a, b⟩, hab, hpeq⟩
  have ha : a = 1 := by
    simpa [fst_iterate_skewFiberMap] using congrArg Prod.fst hpeq
  subst ha
  rw [mem_fiberCone_iff, abs_one] at hab
  rw [iterate_skewFiberMap_one] at hpeq
  exact ⟨b, abs_le.mp hab, congrArg Prod.snd hpeq⟩

private lemma fDisc_eq_chainPt_of_mem_Icc {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1)
    {k m : ℕ} (hm : m ≤ k) (hfw : fDisc w = chainPt k m) :
    ∃ j : ℕ, m = j + 1 ∧ w = chainPt k j := by
  rcases fDisc_branch_cases w with
    ⟨_, h0⟩ | ⟨k', j', hlt', rfl, hch⟩ | ⟨k', _, hinv⟩ | ⟨_, hnot, hself⟩ |
      ⟨hIoc, _⟩ | ⟨k', rfl, _⟩ | ⟨_, _, _, _, hneg⟩
  · linarith [chainPt_lt_zero k m]
  · rw [hch] at hfw
    obtain ⟨rfl, rfl⟩ := chainPt_injective hfw
    exact ⟨j', rfl, rfl⟩
  · have hpos : (0 : ℝ) < 1 / ((k' : ℝ) + 2) := one_div_pos.mpr (by positivity)
    linarith [chainPt_lt_zero k m]
  · exact False.elim (hnot k m hm (hself.symm.trans hfw))
  · linarith [hw.2, hIoc.1]
  · have hk0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
    linarith [hw.2]
  · linarith [chainPt_gt_neg_one k m]

private lemma chainPt_notMem_iterate_fDisc_Icc (k j : ℕ) (hjk : j ≤ k) :
    chainPt k j ∉ fDisc^[j + 1] '' Set.Icc (-1 : ℝ) 1 := by
  induction j with
  | zero =>
    rintro ⟨w, hw, hfw⟩
    obtain ⟨j', hj', _⟩ := fDisc_eq_chainPt_of_mem_Icc hw hjk hfw
    omega
  | succ m ih =>
    rintro ⟨w, hw, hfw⟩
    rw [Function.iterate_succ_apply'] at hfw
    have hw_mem : fDisc^[m + 1] w ∈ Set.Icc (-1 : ℝ) 1 :=
      iterate_fDisc_mem_Icc (Nat.succ_pos m) w
    obtain ⟨j', hj', hw_eq⟩ := fDisc_eq_chainPt_of_mem_Icc hw_mem hjk hfw
    have hm_eq : m = j' := by omega
    subst hm_eq
    exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hjk)) ⟨w, hw, hw_eq⟩

private lemma fDisc_mem_Ioo_of_mem_Icc {w y : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hfw : fDisc w = y) :
    ∃ k : ℕ, w = chainPt k k ∧ y = 1 / ((k : ℝ) + 2) := by
  rcases fDisc_branch_cases w with
    ⟨_, h0⟩ | ⟨k, j, _, _, hch⟩ | ⟨k, rfl, hinv⟩ | ⟨hIco, _, hself⟩ |
      ⟨hIoc, _⟩ | ⟨k, rfl, hch⟩ | ⟨_, _, _, _, hneg⟩
  · linarith [hy.1]
  · linarith [chainPt_lt_zero k (j + 1), hy.1]
  · exact ⟨k, rfl, hfw.symm.trans hinv⟩
  · linarith [hIco.2, hy.1]
  · linarith [hw.2, hIoc.1]
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hw.2]
  · linarith [hy.1]

/-- `(1, 0)` does not lie in the image `skewFiberMap fDisc '' fiberInvariantLimit fDisc`. -/
theorem erratum2_notMem_image_fiberInvariantLimit :
    (1, 0) ∉ skewFiberMap fDisc '' fiberInvariantLimit fDisc := by
  rintro ⟨⟨x, y⟩, hxy, hmap⟩
  rw [skewFiberMap_apply] at hmap
  dsimp only at hmap
  obtain ⟨hx1, hy0⟩ := Prod.ext_iff.mp hmap
  have hx : x = 1 := hx1
  subst hx
  rw [one_mul, fDisc_eq_zero_iff] at hy0
  obtain ⟨w, hw, hfw⟩ := fiberInvariantLimit_one_mem_iterate_image hxy 1
  rw [Function.iterate_one] at hfw
  obtain ⟨k, _, hy_eq⟩ := fDisc_mem_Ioo_of_mem_Icc hw hy0 hfw
  obtain ⟨u, hu, hu_eq⟩ := fiberInvariantLimit_one_mem_iterate_image hxy (k + 2)
  rw [Function.iterate_succ_apply'] at hu_eq
  have hu_mem : fDisc^[k + 1] u ∈ Set.Icc (-1 : ℝ) 1 :=
    iterate_fDisc_mem_Icc (Nat.succ_pos k) u
  have hu_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 := hy0
  rw [hy_eq] at hu_Ioo hu_eq
  obtain ⟨k', hk'_eq, hk'_val⟩ := fDisc_mem_Ioo_of_mem_Icc hu_mem hu_Ioo hu_eq
  have hden : (k : ℝ) + 2 = (k' : ℝ) + 2 := by
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpos' : (0 : ℝ) < (k' : ℝ) + 2 := by positivity
    rw [one_div, one_div, inv_inj] at hk'_val
    exact hk'_val
  have hk_eq : k = k' := by
    exact_mod_cast add_right_cancel hden
  subst hk_eq
  exact chainPt_notMem_iterate_fDisc_Icc k k le_rfl ⟨u, hu, hk'_eq⟩

/-- Without continuity of `f`, `fiberInvariantLimit f` need not be invariant under
`skewFiberMap f`: `skewFiberMap fDisc '' fiberInvariantLimit fDisc ≠ fiberInvariantLimit fDisc`. -/
theorem erratum2_image_ne_fiberInvariantLimit :
    skewFiberMap fDisc '' fiberInvariantLimit fDisc ≠ fiberInvariantLimit fDisc := by
  intro heq
  apply erratum2_notMem_image_fiberInvariantLimit
  rw [heq]
  exact erratum2_mem_fiberInvariantLimit

/-- Repaired Section 5 invariance theorem under continuity: if `f : ℝ → ℝ` is continuous and maps
into `[-1, 1]`, then `fiberInvariantLimit f` is closed, strictly invariant under `skewFiberMap f`,
and maximal among `skewFiberMap f`-invariant subsets of `ℝ × ℝ`. -/
theorem erratum2_repaired_continuous_invariance {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    IsClosed (fiberInvariantLimit f) ∧
      skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f ∧
      ∀ S : Set (ℝ × ℝ), skewFiberMap f '' S = S → S ⊆ fiberInvariantLimit f :=
  ⟨isClosed_fiberInvariantLimit hf_cont hf_bound,
    image_skewFiberMap_fiberInvariantLimit hf_cont hf_bound,
    fun _ hS ↦ subset_fiberInvariantLimit_of_image_eq hS⟩

end ErratumTwo

section ErratumThree

/-- Smooth surjection `ℝ → [-1, 1]` without odd or even symmetry:
`fShift y = -Real.cos (y - 1)`. -/
@[expose] noncomputable def fShift (y : ℝ) : ℝ :=
  -Real.cos (y - 1)

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fShift`. -/
theorem fShift_def :
    fShift = fun y ↦ -Real.cos (y - 1) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-1011.6552».fShift`. -/
@[simp, grind =]
theorem fShift_apply (y : ℝ) :
    fShift y = -Real.cos (y - 1) := rfl

/-- `fShift` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_fShift : ContDiff ℝ ⊤ fShift := by
  rw [fShift_def]
  exact (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).neg

/-- `fShift` is continuous on `ℝ`. -/
theorem continuous_fShift : Continuous fShift :=
  contDiff_fShift.continuous

/-- `fShift` maps every real number into `[-1, 1]`. -/
theorem fShift_mem_Icc (y : ℝ) :
    fShift y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [fShift_apply, Set.mem_Icc]
  have hlo : -1 ≤ Real.cos (y - 1) := Real.neg_one_le_cos (y - 1)
  have hhi : Real.cos (y - 1) ≤ 1 := Real.cos_le_one (y - 1)
  constructor <;> linarith

/-- The range of `fShift` equals `[-1, 1]`. -/
theorem range_fShift : Set.range fShift = Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact fShift_mem_Icc y
  · intro z hz
    refine ⟨1 + Real.arccos (-z), ?_⟩
    rw [fShift_apply, add_sub_cancel_left]
    have hneg : -z ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc] at hz ⊢
      constructor <;> linarith
    rw [Real.cos_arccos hneg.1 hneg.2, neg_neg]

/-- `(1, -1)` lies in `fiberPatternCurves fShift 0 ∩ fiberPatternCurves fShift 1`. -/
theorem erratum3_mem_fiberPatternCurves_inter :
    (1, -1) ∈ fiberPatternCurves fShift 0 ∩ fiberPatternCurves fShift 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_fiberPatternCurves_pair_iff]
    exact Or.inr (by rw [Function.iterate_zero_apply])
  · rw [mem_fiberPatternCurves_pair_iff]
    refine Or.inl ?_
    rw [Function.iterate_one, skewFiberMap_apply, fShift_apply, sub_self, Real.cos_zero,
      mul_neg_one]

/-- `(1, -1)` does not belong to the third iterate image `fiberIterateSet fShift 3`. -/
theorem erratum3_notMem_fiberIterateSet_three :
    (1, -1) ∉ fiberIterateSet fShift 3 := by
  intro hmem
  rw [mem_fiberIterateSet_iff] at hmem
  obtain ⟨⟨a, b⟩, hq⟩ := hmem
  rw [iterate_skewFiberMap] at hq
  obtain ⟨rfl, h3⟩ := Prod.ext_iff.mp hq
  simp only [one_mul, Function.iterate_succ_apply', Function.iterate_zero_apply] at h3
  set y₁ : ℝ := fShift b
  set y₂ : ℝ := fShift y₁
  have hy₁ : y₁ ∈ Set.Icc (-1 : ℝ) 1 := fShift_mem_Icc b
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1y₁_mem : 1 - y₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩
  have h1y₁_lt : 1 - y₁ < Real.pi := by linarith [hy₁.1]
  have hcos₁ : Real.cos Real.pi < Real.cos (1 - y₁) :=
    Real.strictAntiOn_cos h1y₁_mem ⟨Real.pi_pos.le, le_rfl⟩ h1y₁_lt
  have hcos₁' : -1 < Real.cos (y₁ - 1) := by
    have heq : Real.cos (y₁ - 1) = Real.cos (1 - y₁) := by
      rw [← Real.cos_neg (y₁ - 1)]
      congr 1
      ring
    rw [heq]
    linarith [Real.cos_pi]
  have hy₂_lt : y₂ < 1 := by
    dsimp only [y₂]
    rw [fShift_apply]
    linarith
  have hy₂_ge : -1 ≤ y₂ := (fShift_mem_Icc y₁).1
  have h1y₂_pos : 0 < 1 - y₂ := by linarith
  have h1y₂_mem : 1 - y₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨h1y₂_pos.le, by linarith⟩
  have hcos₂ : Real.cos (1 - y₂) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ h1y₂_mem h1y₂_pos
  have hcos₂' : Real.cos (y₂ - 1) < 1 := by
    have heq : Real.cos (y₂ - 1) = Real.cos (1 - y₂) := by
      rw [← Real.cos_neg (y₂ - 1)]
      congr 1
      ring
    rw [heq]
    linarith [Real.cos_zero]
  have hy₃ : -1 < fShift y₂ := by
    rw [fShift_apply]
    linarith
  linarith

/-- `(1, -1)` does not belong to `fiberInvariantLimit fShift`, showing that parity symmetry cannot
be omitted in the Section 5 intersection inclusion. -/
theorem erratum3_notMem_fiberInvariantLimit :
    (1, -1) ∉ fiberInvariantLimit fShift := by
  intro hmem
  rw [mem_fiberInvariantLimit_iff] at hmem
  exact erratum3_notMem_fiberIterateSet_three (hmem 3)

/-- Repaired Section 5 invariance and intersection theorem: when `f : ℝ → ℝ` is continuous, maps
into `[-1, 1]`, and is either odd or even, `fiberInvariantLimit f` is strictly invariant under
`skewFiberMap f` and `fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f`
holds for all `n ≠ m`. -/
theorem erratum3_repaired_invariant_and_inter {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1)
    (hf_par : Function.Odd f ∨ Function.Even f) :
    skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f ∧
      ∀ n m : ℕ, n ≠ m → fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f :=
  ⟨image_skewFiberMap_fiberInvariantLimit hf_cont hf_bound,
    fun _ _ hnm ↦ fiberPatternCurves_inter_subset_of_odd_or_even hf_par hnm⟩

end ErratumThree

end Papers.arxiv_1011_6552
