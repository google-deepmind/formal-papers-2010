module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoying Wang, Shugong Zhang, Tian Dong, "A
   Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm", arXiv:1001.1186v1,
   https://arxiv.org/abs/1001.1186. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_1186.GeneralPreprocessing
public import Mathlib.Algebra.Field.ZMod

/-!
# Worked Finite-Field Example over $\mathbb{F}_7$ (`\label{Application}`)

Formalizes Section 5 (`\label{Application}`, `WZD2009.tex`, lines 1079–1158) of Wang, Zhang, and
Dong (*"A Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm"*, `arXiv:1001.1186v1`)
under standard Lean axioms inside `namespace Papers.«arxiv-1001.1186»`.

* **Section 5, Example 4 (`WZD2009.tex`, line 1094, `arXiv:1001.1186v1`) note**: The printed
  initial escalier `N = {1, x, x^2, x^3, y, xy, x^2y, y^2}` (`egF7TypoN`, card `8`) omits `y^3`,
  whereas line 1096 includes `2y^3 + 5y` in `Q`, line 1097 includes `y^4` in `L`, and line 1121
  restores `y^3` in `N` (`egF7TypoN_ne_rowLowerSet_and_missing_y3`).
-/

public section
namespace Papers.arxiv_1001_1186
open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Ambient 20-point set, 9-point maximal Cartesian subset, and MCS trace -/

/-- 20-point ambient set $\Xi \subset \mathbb{F}_7^2$ (`WZD2009.tex`, lines 1082–1085). -/
def egF7Points : Finset (Fin 2 → ZMod 7) :=
  {![0, 0], ![0, 1], ![0, 4], ![0, 5], ![1, 0], ![1, 1], ![1, 4], ![1, 6], ![2, 1], ![2, 2],
   ![2, 6], ![3, 2], ![4, 2], ![4, 5], ![4, 6], ![5, 1], ![5, 5], ![5, 6], ![6, 0], ![6, 2]}
/-- Definitional formula for `egF7Points`. -/
theorem egF7Points_def : egF7Points =
    {![0, 0], ![0, 1], ![0, 4], ![0, 5], ![1, 0], ![1, 1], ![1, 4], ![1, 6], ![2, 1], ![2, 2],
     ![2, 6], ![3, 2], ![4, 2], ![4, 5], ![4, 6], ![5, 1], ![5, 5], ![5, 6], ![6, 0], ![6, 2]} :=
  by unfold egF7Points; rfl
/-- `egF7Points` has cardinality `20`. -/
@[simp] theorem card_egF7Points : egF7Points.card = 20 := by rw [egF7Points_def]; decide

/-- 9-point maximal Cartesian subset $\Xi' \subset \Xi$ (`WZD2009.tex`, line 1090). -/
def egF7Sub : Finset (Fin 2 → ZMod 7) :=
  {![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]}
/-- Definitional formula for `egF7Sub`. -/
theorem egF7Sub_def : egF7Sub =
    {![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]} := by
  unfold egF7Sub; rfl
/-- `egF7Sub` has cardinality `9`. -/
@[simp] theorem card_egF7Sub : egF7Sub.card = 9 := by rw [egF7Sub_def]; decide
/-- `egF7Sub` is contained in `egF7Points`. -/
theorem egF7Sub_subset : egF7Sub ⊆ egF7Points := by rw [egF7Sub_def, egF7Points_def]; decide

private lemma rowSlice_zmod7_eq (S : Finset (Fin 2 → ZMod 7)) (y : ZMod 7) :
    rowSlice S y = Finset.univ.filter fun x ↦ ![x, y] ∈ S := by
  classical ext x; simp [mem_rowSlice]
private lemma mcs_zmod7_step {S₁ S₂ R S_out : Finset (Fin 2 → ZMod 7)} (y₀ : ZMod 7)
    (hne : S₁.Nonempty)
    (hlt : ∀ y ∈ S₁.image (· 1),
      (Finset.univ.filter fun x : ZMod 7 ↦ ![x, y] ∈ S₁).card < (S₁.image (· 0)).card)
    (hy₀ : y₀ ∈ S₁.image (· 1))
    (hmax : ∀ y ∈ S₁.image (· 1),
      (Finset.univ.filter fun x : ZMod 7 ↦ ![x, y] ∈ S₁).card ≤
        (Finset.univ.filter fun x : ZMod 7 ↦ ![x, y₀] ∈ S₁).card)
    (hprune : mcsPrune S₁ y₀ = S₂) (hsub : MCSProduces S₂ R)
    (hrest : S_out = S₁.filter (· 1 = y₀) ∪ R) : MCSProduces S₁ S_out :=
  MCSProduces.step (rowLowerSet_ne_colLowerSet_of_rowSlice_lt hne fun y hy ↦ by
      rw [yCoords_def] at hy; simpa only [rowSlice_zmod7_eq, xCoords_def] using hlt y hy)
    (by rw [yCoords_def]; exact hy₀)
    (fun y hy ↦ by rw [yCoords_def] at hy; simp_rw [rowSlice_zmod7_eq]; exact hmax y hy)
    (by rw [hprune]; exact hsub) fun p ↦ by rw [mem_rowPointSet, hrest]; simp

/-- Explicit Algorithm MCS derivation (`\label{MaxSubset}`) of `egF7Sub` from `egF7Points` via
row choices `y₀ = 1`, `y₀ = 6`, `y₀ = 0`, closing at `{![1, 4]}`. -/
theorem mcsProduces_egF7Sub : MCSProduces egF7Points egF7Sub := by
  let P1 : Finset (Fin 2 → ZMod 7) :=
    {![0, 0], ![1, 0], ![2, 2], ![0, 4], ![1, 4], ![0, 5], ![5, 5], ![1, 6], ![2, 6], ![5, 6]}
  let P2 : Finset (Fin 2 → ZMod 7) := {![1, 0], ![2, 2], ![1, 4], ![5, 5]}
  let P3 : Finset (Fin 2 → ZMod 7) := {![1, 4]}
  have h3 : MCSProduces P3 P3 := MCSProduces.cartesian ⟨![1, 4], by simp [P3]⟩
    (isCartesian_iff_rowLowerSet_eq_colLowerSet.1 (isCartesian_singleton ![1, 4]))
  have h2 := mcs_zmod7_step 0 ⟨![1, 0], by simp [P2]⟩ (by decide) (by decide) (by decide)
    (by rw [mcsPrune_def]; simp_rw [rowSlice_zmod7_eq]; decide : mcsPrune P2 0 = P3) h3
    (by decide : ({![1, 0], ![1, 4]} : Finset _) = P2.filter (· 1 = 0) ∪ P3)
  have h1 := mcs_zmod7_step 6 ⟨![0, 0], by simp [P1]⟩ (by decide) (by decide) (by decide)
    (by rw [mcsPrune_def]; simp_rw [rowSlice_zmod7_eq]; decide : mcsPrune P1 6 = P2) h2
    (by decide : ({![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]} : Finset _) =
      P1.filter (· 1 = 6) ∪ {![1, 0], ![1, 4]})
  exact mcs_zmod7_step 1 ⟨![0, 0], by simp [egF7Points_def]⟩ (by rw [egF7Points_def]; decide)
    (by rw [egF7Points_def]; decide) (by rw [egF7Points_def]; decide)
    (by rw [mcsPrune_def]; simp_rw [rowSlice_zmod7_eq]; rw [egF7Points_def]; decide :
      mcsPrune egF7Points 1 = P1) h1
    (by rw [egF7Sub_def, egF7Points_def]; decide :
      egF7Sub = egF7Points.filter (· 1 = 1) ∪ {![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]})
/-- `egF7Sub` is a maximal Cartesian subset of `egF7Points`. -/
theorem isMaximalCartesianSubset_egF7Sub : IsMaximalCartesianSubset egF7Points egF7Sub :=
  mcsProduces_egF7Sub.isMaximalCartesianSubset

/-- Concrete `HorizontalIndexing` for `egF7Sub` with `rows = [1, 6, 0, 4]` and
`rowPoints = ![[0, 1, 2, 5], [1, 2, 5], [1], [1]]` (`WZD2009.tex`, lines 1095–1105). -/
def egF7HorizontalIndexing : HorizontalIndexing egF7Sub where
  rows := [1, 6, 0, 4]
  rows_nodup := by decide
  mem_rows_iff y := by rw [yCoords_def, egF7Sub_def]; revert y; decide
  antitone_card i j hij := by
    simp only [rowSlice_zmod7_eq, egF7Sub_def]
    fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  rowPoints := ![[0, 1, 2, 5], [1, 2, 5], [1], [1]]
  rowPoints_nodup j := by fin_cases j <;> decide
  mem_rowPoints_iff j x := by
    rw [rowSlice_zmod7_eq, egF7Sub_def]; revert x; fin_cases j <;> decide
/-- Explicit row list of `egF7HorizontalIndexing`. -/
@[simp] theorem egF7HorizontalIndexing_rows : egF7HorizontalIndexing.rows = [1, 6, 0, 4] := by
  unfold egF7HorizontalIndexing; rfl
/-- Explicit point lookup formula for `egF7HorizontalIndexing.point`. -/
@[simp] theorem egF7HorizontalIndexing_point (i j : ℕ) :
    egF7HorizontalIndexing.point i j =
      if hj : j < 4 then
        let r := (![[0, 1, 2, 5], [1, 2, 5], [1], [1]] : Fin 4 → List (ZMod 7)) ⟨j, hj⟩
        if hi : i < r.length then ![r[i], ([1, 6, 0, 4] : List (ZMod 7))[j]] else 0
      else 0 := by rw [HorizontalIndexing.point_def]; unfold egF7HorizontalIndexing; rfl
private lemma egF7_point_vals :
    egF7HorizontalIndexing.point 0 0 = ![0, 1] ∧ egF7HorizontalIndexing.point 1 0 = ![1, 1] ∧
    egF7HorizontalIndexing.point 2 0 = ![2, 1] ∧ egF7HorizontalIndexing.point 3 0 = ![5, 1] ∧
    egF7HorizontalIndexing.point 0 1 = ![1, 6] ∧ egF7HorizontalIndexing.point 1 1 = ![2, 6] ∧
    egF7HorizontalIndexing.point 2 1 = ![5, 6] ∧ egF7HorizontalIndexing.point 0 2 = ![1, 0] ∧
    egF7HorizontalIndexing.point 0 3 = ![1, 4] := by
  simp only [egF7HorizontalIndexing_point]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-! ### 2. Initial objects $N_0, Q_0, L_0, B$ and line 1094 typo disproof -/

/-- Correct 9-element initial escalier $N_0 = S_x(\Xi')$ (`WZD2009.tex`, line 1094 with $y^3$). -/
noncomputable def egF7InitialEscalier : Finset (Fin 2 →₀ ℕ) :=
  {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
   bivarExp 2 1, bivarExp 0 2, bivarExp 0 3}
/-- Definitional formula for `egF7InitialEscalier`. -/
theorem egF7InitialEscalier_def : egF7InitialEscalier =
    {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
     bivarExp 2 1, bivarExp 0 2, bivarExp 0 3} := by unfold egF7InitialEscalier; rfl

/-- `rowLowerSet egF7Sub` equals the 9-element `egF7InitialEscalier`. -/
theorem rowLowerSet_egF7Sub : rowLowerSet egF7Sub = egF7InitialEscalier := by
  classical ext α; rw [egF7HorizontalIndexing.mem_rowLowerSet_iff, egF7InitialEscalier_def]
  have hlen : egF7HorizontalIndexing.rows.length = 4 := by rw [egF7HorizontalIndexing_rows]; rfl
  have hcard : ∀ j : Fin 4,
      (egF7HorizontalIndexing.slice ⟨j.1, hlen.symm ▸ j.2⟩).card =
        (![4, 3, 1, 1] : Fin 4 → ℕ) j := fun j ↦ by
    rw [HorizontalIndexing.slice_def, show egF7HorizontalIndexing.rows[j.1] =
      ([1, 6, 0, 4] : List (ZMod 7))[j.1] by unfold egF7HorizontalIndexing; rfl]
    rw [rowSlice_zmod7_eq, egF7Sub_def]; fin_cases j <;> decide
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, h0⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hj4 : α 1 < 4 := hlen ▸ hj; rw [hcard ⟨α 1, hj4⟩] at h0
    rcases (by omega : α 1 = 0 ∨ α 1 = 1 ∨ α 1 = 2 ∨ α 1 = 3) with h1 | h1 | h1 | h1 <;>
      · simp only [h1] at h0; dsimp at h0
        interval_cases h0v : α 0 <;> simp [ext_fin_two, h1, h0v]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp, by rw [hcard ⟨_, by simp⟩]; simp⟩

/-- Erroneous 8-element set at `WZD2009.tex` line 1094 (`{1, x, x^2, x^3, y, xy, x^2y, y^2}`). -/
noncomputable def egF7TypoN : Finset (Fin 2 →₀ ℕ) :=
  {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
   bivarExp 2 1, bivarExp 0 2}
/-- Definitional formula for `egF7TypoN`. -/
theorem egF7TypoN_def : egF7TypoN =
    {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
     bivarExp 2 1, bivarExp 0 2} := by unfold egF7TypoN; rfl
/-- Initial border set $L = \{y^4, xy^2, xy^3, x^2y^2, x^3y, x^4\}$ (`WZD2009.tex`, line 1097). -/
noncomputable def egF7Border₀ : Finset (Fin 2 →₀ ℕ) :=
  {bivarExp 0 4, bivarExp 1 2, bivarExp 1 3, bivarExp 2 2, bivarExp 3 1, bivarExp 4 0}
/-- Definitional formula for `egF7Border₀`. -/
theorem egF7Border₀_def : egF7Border₀ =
    {bivarExp 0 4, bivarExp 1 2, bivarExp 1 3, bivarExp 2 2, bivarExp 3 1, bivarExp 4 0} := by
  unfold egF7Border₀; rfl

/-- Monomial border of `rowLowerSet egF7Sub` matches line 1097's `egF7Border₀`. -/
theorem monomialBorder_egF7Initial :
    MonomialOrder.monomialBorder (rowLowerSet egF7Sub) = egF7Border₀ := by
  classical rw [rowLowerSet_egF7Sub, egF7InitialEscalier_def, egF7Border₀_def]; ext α
  rw [MonomialOrder.mem_monomialBorder_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, ext_fin_two, bivarExp_zero, bivarExp_one]
  refine ⟨fun ⟨_, ⟨β, hβ, i, ⟨hα0, hα1⟩⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hβ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
      ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i <;> simp_all
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [h0, h1]
    exacts [⟨by norm_num, bivarExp 0 3, by simp, 1, by simp⟩,
      ⟨by norm_num, bivarExp 0 2, by simp, 0, by simp⟩,
      ⟨by norm_num, bivarExp 0 3, by simp, 0, by simp⟩,
      ⟨by norm_num, bivarExp 2 1, by simp, 1, by simp⟩,
      ⟨by norm_num, bivarExp 3 0, by simp, 1, by simp⟩,
      ⟨by norm_num, bivarExp 3 0, by simp, 0, by simp⟩]

/-- Disproof of the `WZD2009.tex` line 1094 typo omitting `y^3`. -/
theorem egF7TypoN_ne_rowLowerSet_and_missing_y3 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    egF7TypoN.card = 8 ∧ egF7TypoN ≠ rowLowerSet egF7Sub ∧
    bivarExp 0 3 ∈ rowLowerSet egF7Sub \ egF7TypoN ∧
    bivarExp 0 4 ∉ MonomialOrder.monomialBorder egF7TypoN ∧
    bivarExp 0 4 ∈ MonomialOrder.monomialBorder (rowLowerSet egF7Sub) ∧
    ¬ IsInterpolationSpace egF7Sub (bivarMonomialSubmodule (ZMod 7) egF7TypoN) := by
  intro _
  have hcard8 : egF7TypoN.card = 8 := by
    rw [egF7TypoN_def]; simp [-bivarExp_zero_zero, Finset.card_insert_of_notMem, bivarExp_inj]
  refine ⟨hcard8, fun h ↦ absurd (by
      have hc := congrArg Finset.card h; rwa [hcard8, card_rowLowerSet, card_egF7Sub] at hc)
      (by decide), ?_, ?_, ?_, fun h ↦ absurd (by
      have hf := h.finrank_eq_card
      rwa [finrank_bivarMonomialSubmodule, hcard8, card_egF7Sub] at hf) (by decide)⟩
  · rw [Finset.mem_sdiff, rowLowerSet_egF7Sub, egF7InitialEscalier_def, egF7TypoN_def]
    simp [-bivarExp_zero_zero, bivarExp_inj]
  · rw [MonomialOrder.mem_monomialBorder_iff, egF7TypoN_def]
    rintro ⟨-, α, hα, i, hadd⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hadd <;> simp at h1
  · rw [monomialBorder_egF7Initial, egF7Border₀_def]; simp

/-- Explicit Newton basis formulas for all 9 elements of $Q_0$ (`WZD2009.tex`, lines 1095–1096).
-/
theorem egF7_newtonPoly_values :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    egF7HorizontalIndexing.newtonPoly 0 0 = 1 ∧ egF7HorizontalIndexing.newtonPoly 1 0 = X 0 ∧
    egF7HorizontalIndexing.newtonPoly 2 0 = 4 * X 0 ^ 2 + 3 * X 0 ∧
    egF7HorizontalIndexing.newtonPoly 3 0 = 2 * X 0 ^ 3 + X 0 ^ 2 + 4 * X 0 ∧
    egF7HorizontalIndexing.newtonPoly 0 1 = 3 * X 1 + 4 ∧
    egF7HorizontalIndexing.newtonPoly 1 1 = 3 * X 0 * X 1 + 4 * X 0 + 4 * X 1 + 3 ∧
    egF7HorizontalIndexing.newtonPoly 2 1 =
      2 * X 0 ^ 2 * X 1 + 5 * X 0 ^ 2 + X 0 * X 1 + 6 * X 0 + 4 * X 1 + 3 ∧
    egF7HorizontalIndexing.newtonPoly 0 2 = 6 * X 1 ^ 2 + 1 ∧
    egF7HorizontalIndexing.newtonPoly 0 3 = 2 * X 1 ^ 3 + 5 * X 1 := by
  intro _
  obtain ⟨hp00, hp10, hp20, hp30, hp01, hp11, hp21, hp02, hp03⟩ := egF7_point_vals
  have h7 : (7 : MvPolynomial (Fin 2) (ZMod 7)) = 0 := by
    rw [← map_ofNat C 7, show (7 : ZMod 7) = 0 by decide, map_zero]
  have inv_eq : ∀ {a b : ZMod 7}, b * a = 1 → a⁻¹ = b :=
    fun h ↦ (eq_inv_of_mul_eq_one_left h).symm
  simp only [HorizontalIndexing.newtonPoly_def, HorizontalIndexing.newtonCoeff_def,
    HorizontalIndexing.newtonDenom_def, Finset.prod_range_succ, Finset.prod_range_zero,
    mul_one, one_mul, hp00, hp10, hp20, hp30, hp01, hp11, hp21, hp02, hp03,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inv_eq (b := 4) (by decide)]; simp only [map_zero, map_one, map_ofNat]
    linear_combination (-X 0) * h7
  · rw [inv_eq (b := 2) (by decide)]; simp only [map_zero, map_one, map_ofNat]
    linear_combination (-(X 0 ^ 2)) * h7
  · rw [inv_eq (b := 3) (by decide)]; simp only [map_one, map_ofNat]
    linear_combination (-1) * h7
  · rw [inv_eq (b := 3) (by decide)]; simp only [map_one, map_ofNat]
    linear_combination (-(X 0 + X 1)) * h7
  · rw [inv_eq (b := 2) (by decide)]; simp only [map_one, map_ofNat]
    linear_combination (-(X 0 ^ 2 + X 0 * X 1 + 1)) * h7
  · rw [inv_eq (b := 6) (by decide)]; simp only [map_one, map_ofNat]
    linear_combination (5 - 6 * X 1) * h7
  · rw [inv_eq (b := 2) (by decide)]; simp only [map_zero, map_one, map_ofNat]
    linear_combination (X 1 - 2 * X 1 ^ 2) * h7

private noncomputable def egF7InitExpSeq : Fin 9 → Fin 2 →₀ ℕ :=
  ![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
    bivarExp 2 1, bivarExp 0 2, bivarExp 0 3]
private lemma fin_eq_of_strictMono_of_mem_iff {n : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (hmem : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) (k : Fin n) : f k = g k := by
  suffices h : ∀ m (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ from h k.1 k.2
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm; obtain ⟨j, hj⟩ := (hmem (f ⟨m, hm⟩)).1 ⟨⟨m, hm⟩, rfl⟩
    obtain ⟨i, hi⟩ := (hmem (g ⟨m, hm⟩)).2 ⟨⟨m, hm⟩, rfl⟩
    rcases lt_trichotomy j ⟨m, hm⟩ with hjk | rfl | hkj
    · exact absurd (hj.symm.trans (ih j.1 hjk j.2).symm) (hf.injective.ne hjk.ne')
    · exact hj.symm
    · rcases lt_trichotomy i ⟨m, hm⟩ with hik | rfl | hki
      · exact absurd (hi.symm.trans (ih i.1 hik i.2)) (hg.injective.ne hik.ne')
      · exact absurd (hi.symm ▸ (hj ▸ hg hkj)) (lt_irrefl _)
      · exact absurd (hi.symm ▸ hf hki) (not_lt_of_gt (hj ▸ hg hkj))
private lemma rowLowerSetSeqEquiv_egF7Sub (r : Fin 9) :
    (rowLowerSetSeqEquiv egF7Sub ⟨r.1, lt_of_lt_of_eq r.2 card_egF7Sub.symm⟩).1 =
      egF7InitExpSeq r := by
  let e := rowLowerSetSeqEquiv egF7Sub
  let f : Fin 9 → bivarInlex.syn := fun k ↦
    bivarInlex.toSyn (e ⟨k.1, lt_of_lt_of_eq k.2 card_egF7Sub.symm⟩).1
  let g : Fin 9 → bivarInlex.syn := fun k ↦ bivarInlex.toSyn (egF7InitExpSeq k)
  have hf : StrictMono f := fun k₁ k₂ hk ↦ by
    dsimp only [f, e]; rw [rowLowerSetSeqEquiv_def]
    exact (strictMono_monomialOrderFinsetEquiv bivarInlex (rowLowerSet egF7Sub)
      (card_rowLowerSet egF7Sub)) (Fin.mk_lt_mk.2 hk)
  have hg : StrictMono g := fun k₁ k₂ hk ↦ by
    change egF7InitExpSeq k₁ ≺[bivarInlex] egF7InitExpSeq k₂
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd hk (by decide) |
      (rw [bivarInlex_lt_iff]; simp [egF7InitExpSeq])
  refine bivarInlex.toSyn.injective (fin_eq_of_strictMono_of_mem_iff hf hg (fun x ↦ ⟨?_, ?_⟩) r)
  · rintro ⟨i, rfl⟩
    have hm : (e ⟨i.1, lt_of_lt_of_eq i.2 card_egF7Sub.symm⟩).1 ∈ egF7InitialEscalier :=
      rowLowerSet_egF7Sub ▸ (e _).2
    rw [egF7InitialEscalier_def] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h | h | h | h
    exacts [⟨0, by simp [f, g, egF7InitExpSeq, h]⟩, ⟨1, by simp [f, g, egF7InitExpSeq, h]⟩,
      ⟨2, by simp [f, g, egF7InitExpSeq, h]⟩, ⟨3, by simp [f, g, egF7InitExpSeq, h]⟩,
      ⟨4, by simp [f, g, egF7InitExpSeq, h]⟩, ⟨5, by simp [f, g, egF7InitExpSeq, h]⟩,
      ⟨6, by simp [f, g, egF7InitExpSeq, h]⟩, ⟨7, by simp [f, g, egF7InitExpSeq, h]⟩,
      ⟨8, by simp [f, g, egF7InitExpSeq, h]⟩]
  · rintro ⟨j, rfl⟩
    have hm : egF7InitExpSeq j ∈ rowLowerSet egF7Sub := by
      rw [rowLowerSet_egF7Sub, egF7InitialEscalier_def]; fin_cases j <;> simp [egF7InitExpSeq]
    let i0 := e.symm ⟨egF7InitExpSeq j, hm⟩
    have hi0 : (e i0).1 = egF7InitExpSeq j := congrArg Subtype.val (e.apply_symm_apply _)
    exact ⟨⟨i0.1, lt_of_lt_of_eq i0.2 card_egF7Sub⟩, by simp [f, g, hi0]⟩
private lemma egF7_pointSeqEquiv_eq :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (List.ofFn fun r ↦ (egF7HorizontalIndexing.pointSeqEquiv r).1) =
      [![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]] := by
  intro _; obtain ⟨hp00, hp10, hp20, hp30, hp01, hp11, hp21, hp02, hp03⟩ := egF7_point_vals
  refine List.ext_getElem (by simp [card_egF7Sub]) fun i hi₁ hi₂ ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r : Fin 9, r.1 = i := ⟨⟨i, by simpa using hi₂⟩, rfl⟩
  rw [List.getElem_ofFn, HorizontalIndexing.coe_pointSeqEquiv_apply]
  obtain ⟨h0, h1⟩ := Prod.mk.inj <|
    congrArg (fun α : Fin 2 →₀ ℕ ↦ (α 0, α 1)) (rowLowerSetSeqEquiv_egF7Sub r)
  rw [show (⟨r.1, hi₁⟩ : Fin egF7Sub.card) = ⟨r.1, lt_of_lt_of_eq r.2 card_egF7Sub.symm⟩ from rfl,
    h0, h1]
  fin_cases r <;> simp [egF7InitExpSeq, hp00, hp10, hp20, hp30, hp01, hp11, hp21, hp02, hp03]

/-- Visible $3 \times 3$ leading block of `preprocessMatrix egF7HorizontalIndexing`
(`WZD2009.tex`, lines 1098–1105) and `(preprocessMatrix egF7HorizontalIndexing).det = 1`. -/
theorem egF7_matrix_topLeft :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ i j : Fin 3,
      preprocessMatrix egF7HorizontalIndexing
          ⟨i.1, by rw [card_egF7Sub]; omega⟩ ⟨j.1, by rw [card_egF7Sub]; omega⟩ =
        (![![1, 1, 1], ![0, 1, 2], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) (ZMod 7)) i j) ∧
      (preprocessMatrix egF7HorizontalIndexing).det = 1 := by
  intro _; refine ⟨fun i j ↦ ?_, det_preprocessMatrix egF7HorizontalIndexing⟩
  have hval : ∀ k : Fin 3,
      (rowLowerSetSeqEquiv egF7Sub ⟨k.1, lt_of_lt_of_eq (lt_trans k.2 (by decide))
        card_egF7Sub.symm⟩).1 = ![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0] k := fun k ↦ by
    rw [rowLowerSetSeqEquiv_egF7Sub ⟨k.1, lt_trans k.2 (by decide)⟩]; fin_cases k <;> rfl
  obtain ⟨hi0, hi1⟩ := Prod.mk.inj <| congrArg (fun α : Fin 2 →₀ ℕ ↦ (α 0, α 1)) (hval i)
  obtain ⟨hj0, hj1⟩ := Prod.mk.inj <| congrArg (fun α : Fin 2 →₀ ℕ ↦ (α 0, α 1)) (hval j)
  rw [preprocessMatrix_apply, HorizontalIndexing.coe_pointSeqEquiv_apply,
    HorizontalIndexing.newtonSeq_def,
    show (⟨i.1, _⟩ : Fin egF7Sub.card) =
      ⟨i.1, lt_of_lt_of_eq (lt_trans i.2 (by decide)) card_egF7Sub.symm⟩ from rfl,
    show (⟨j.1, _⟩ : Fin egF7Sub.card) =
      ⟨j.1, lt_of_lt_of_eq (lt_trans j.2 (by decide)) card_egF7Sub.symm⟩ from rfl,
    hi0, hi1, hj0, hj1]
  obtain ⟨hp00, hp10, hp20, -⟩ := egF7_point_vals
  obtain ⟨hq0, hq1, hq2, -⟩ := egF7_newtonPoly_values
  have hq : ∀ k : Fin 3, egF7HorizontalIndexing.newtonPoly
      ((![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0] k) 0)
      ((![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0] k) 1) =
      (![1, X 0, 4 * X 0 ^ 2 + 3 * X 0] : Fin 3 → MvPolynomial (Fin 2) (ZMod 7)) k := fun k ↦ by
    fin_cases k <;> simp [hq0, hq1, hq2]
  have hp : ∀ k : Fin 3, egF7HorizontalIndexing.point
      ((![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0] k) 0)
      ((![bivarExp 0 0, bivarExp 1 0, bivarExp 2 0] k) 1) =
      (![![0, 1], ![1, 1], ![2, 1]] : Fin 3 → Fin 2 → ZMod 7) k := fun k ↦ by
    fin_cases k <;> simp [hp00, hp10, hp20]
  rw [hq i, hp j]; fin_cases i <;> dsimp only <;>
    [(change aeval _ 1 = ![1, 1, 1] j; rw [map_one]);
     (change aeval _ (X 0) = ![0, 1, 2] j; rw [aeval_X]);
     (change aeval _ (4 * X 0 ^ 2 + 3 * X 0) = ![0, 0, 1] j
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat])] <;>
    fin_cases j <;> decide

/-! ### 3. Final `bivarTdinlex` outputs $N, q_1\dots q_{13}, G$ and GPBM correctness -/

/-- Final 20-element `bivarTdinlex` escalier $N$ (`WZD2009.tex`, lines 1121–1122). -/
noncomputable def egF7FinalEscalier : Finset (Fin 2 →₀ ℕ) :=
  {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
   bivarExp 2 1, bivarExp 0 2, bivarExp 0 3, bivarExp 1 2, bivarExp 0 4, bivarExp 1 3,
   bivarExp 2 2, bivarExp 3 1, bivarExp 4 0, bivarExp 0 5, bivarExp 1 4, bivarExp 2 3,
   bivarExp 3 2, bivarExp 4 1}
/-- Definitional formula for `egF7FinalEscalier`. -/
theorem egF7FinalEscalier_def : egF7FinalEscalier =
    {bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 3 0, bivarExp 0 1, bivarExp 1 1,
     bivarExp 2 1, bivarExp 0 2, bivarExp 0 3, bivarExp 1 2, bivarExp 0 4, bivarExp 1 3,
     bivarExp 2 2, bivarExp 3 1, bivarExp 4 0, bivarExp 0 5, bivarExp 1 4, bivarExp 2 3,
     bivarExp 3 2, bivarExp 4 1} := by unfold egF7FinalEscalier; rfl
/-- `egF7FinalEscalier` has cardinality `20`. -/
@[simp] theorem card_egF7FinalEscalier : egF7FinalEscalier.card = 20 := by
  rw [egF7FinalEscalier_def]
  simp [-bivarExp_zero_zero, Finset.card_insert_of_notMem, bivarExp_inj]
/-- `egF7InitialEscalier` is a subset of `egF7FinalEscalier`. -/
theorem egF7InitialEscalier_subset_final : egF7InitialEscalier ⊆ egF7FinalEscalier := by
  intro α hα; rw [egF7InitialEscalier_def] at hα; rw [egF7FinalEscalier_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα ⊢; tauto
private lemma mem_egF7FinalEscalier_iff {γ : Fin 2 →₀ ℕ} :
    γ ∈ egF7FinalEscalier ↔ γ 0 + γ 1 ≤ 4 ∨ (γ 0 + γ 1 = 5 ∧ γ 0 ≤ 4) := by
  rw [egF7FinalEscalier_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ⟨hγ0, hγ1⟩ : γ 0 ≤ 5 ∧ γ 1 ≤ 5 := ⟨by omega, by omega⟩
    interval_cases h0v : γ 0 <;> interval_cases h1v : γ 1 <;> (try omega) <;>
      · rw [← bivarExp_eta γ, h0v, h1v]; simp

/-- Visible 4 tail pivots `p₁₀, p₁₁, p₁₂, p₁₃` (`WZD2009.tex`, lines 1124–1126). -/
def egF7VisibleTailPivots : List (Fin 2 → ZMod 7) := [![0, 0], ![0, 5], ![0, 4], ![2, 2]]
/-- Definitional formula for `egF7VisibleTailPivots`. -/
theorem egF7VisibleTailPivots_def :
    egF7VisibleTailPivots = [![0, 0], ![0, 5], ![0, 4], ![2, 2]] := by
  unfold egF7VisibleTailPivots; rfl
/-- Visible 4 tail Newton polynomials `q₁₀, q₁₁, q₁₂, q₁₃` (`WZD2009.tex`, lines 1124–1126). -/
noncomputable def egF7VisibleTailQ : List (MvPolynomial (Fin 2) (ZMod 7)) :=
  [X 0 * X 1 ^ 2 + 6 * X 1 ^ 2 + 6 * X 0 + 1, X 1 ^ 4 + 3 * X 1 ^ 3 + 6 * X 1 ^ 2 + 4 * X 1,
   5 * X 0 * X 1 ^ 3 + 5 * X 1 ^ 4 + 3 * X 1 ^ 3 + 2 * X 0 * X 1 + 2 * X 1 ^ 2 + 4 * X 1,
   6 * X 0 ^ 2 * X 1 ^ 2 + X 0 * X 1 ^ 2 + X 0 ^ 2 + 6 * X 0]
/-- Definitional formula for `egF7VisibleTailQ`. -/
theorem egF7VisibleTailQ_def : egF7VisibleTailQ =
    [X 0 * X 1 ^ 2 + 6 * X 1 ^ 2 + 6 * X 0 + 1, X 1 ^ 4 + 3 * X 1 ^ 3 + 6 * X 1 ^ 2 + 4 * X 1,
     5 * X 0 * X 1 ^ 3 + 5 * X 1 ^ 4 + 3 * X 1 ^ 3 + 2 * X 0 * X 1 + 2 * X 1 ^ 2 + 4 * X 1,
     6 * X 0 ^ 2 * X 1 ^ 2 + X 0 * X 1 ^ 2 + X 0 ^ 2 + 6 * X 0] := by unfold egF7VisibleTailQ; rfl
/-- Complete `IsPreprocessOrdered` enumeration of `egF7Points`. -/
def egF7Enum : List (Fin 2 → ZMod 7) :=
  [![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]] ++
    egF7VisibleTailPivots ++ [![3, 2], ![4, 2], ![4, 5], ![4, 6], ![5, 5], ![6, 0], ![6, 2]]
/-- Definitional formula for `egF7Enum`. -/
theorem egF7Enum_def : egF7Enum =
    [![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4]] ++
      egF7VisibleTailPivots ++ [![3, 2], ![4, 2], ![4, 5], ![4, 6], ![5, 5], ![6, 0], ![6, 2]] :=
  by unfold egF7Enum; rfl

/-- `egF7Enum` extends the 9 preprocessed pivots + `egF7VisibleTailPivots` and is
`IsPreprocessOrdered` for `(egF7Points, egF7Sub, egF7HorizontalIndexing)`. -/
theorem egF7_enum_isPreprocessOrdered :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (List.ofFn fun r ↦ (egF7HorizontalIndexing.pointSeqEquiv r).1) ++
        egF7VisibleTailPivots <+: egF7Enum ∧
      IsPreprocessOrdered egF7Points egF7Sub egF7HorizontalIndexing egF7Enum := by
  intro _
  let rem : List (Fin 2 → ZMod 7) :=
    [![3, 2], ![4, 2], ![4, 5], ![4, 6], ![5, 5], ![6, 0], ![6, 2]]
  have hset : (egF7VisibleTailPivots ++ rem).toFinset = egF7Points \ egF7Sub := by
    rw [egF7VisibleTailPivots_def, egF7Points_def, egF7Sub_def]; decide
  refine ⟨⟨rem, by rw [egF7_pointSeqEquiv_eq, egF7Enum_def]⟩,
    (isPreprocessOrdered_iff_prefix_append egF7Sub_subset egF7Enum).2
      ⟨egF7VisibleTailPivots ++ rem, by rw [egF7VisibleTailPivots_def]; decide,
        fun x ↦ by rw [← List.mem_toFinset, hset],
        by rw [egF7_pointSeqEquiv_eq, egF7Enum_def, List.append_assoc]⟩⟩

private noncomputable def polyOfTerms (ts : List (ℕ × ℕ × ZMod 7)) :
    MvPolynomial (Fin 2) (ZMod 7) :=
  (ts.map fun t ↦ monomial (bivarExp t.1 t.2.1) t.2.2).sum
private lemma forall_support_polyOfTerms {P : (Fin 2 →₀ ℕ) → Prop}
    {ts : List (ℕ × ℕ × ZMod 7)} (hts : ∀ t ∈ ts, P (bivarExp t.1 t.2.1)) :
    ∀ γ ∈ (polyOfTerms ts).support, P γ := by
  classical induction ts with
  | nil => simp [polyOfTerms]
  | cons a ts ih =>
    intro γ hγ; simp only [polyOfTerms, List.map_cons, List.sum_cons] at hγ
    rcases Finset.mem_union.1 (support_add hγ) with h1 | h2
    · exact Finset.mem_singleton.1 (support_monomial_subset h1) ▸ hts a List.mem_cons_self
    · exact ih (fun t ht ↦ hts t (List.mem_cons_of_mem a ht)) γ h2
private lemma aeval_polyOfTerms (ts : List (ℕ × ℕ × ZMod 7)) (p : Fin 2 → ZMod 7) :
    aeval p (polyOfTerms ts) = (ts.map fun t ↦ t.2.2 * p 0 ^ t.1 * p 1 ^ t.2.1).sum := by
  induction ts with
  | nil => simp [polyOfTerms]
  | cons t ts ih =>
    simp only [polyOfTerms, List.map_cons, List.sum_cons, map_add, monomial_bivarExp, map_mul,
      map_pow, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at ih ⊢; rw [ih]
private lemma bivarTdinlex_degree_add_tail {α : Fin 2 →₀ ℕ} {c : ZMod 7}
    {tail : MvPolynomial (Fin 2) (ZMod 7)} (hc : c ≠ 0)
    (htail : ∀ γ ∈ tail.support, γ ≺[bivarTdinlex] α) :
    bivarTdinlex.degree (monomial α c + tail) = α := by
  classical
  have hcoeff : (monomial α c + tail).coeff α = c := by
    simp [AddMonoidAlgebra.coeff_add, coeff_monomial,
      notMem_support_iff.1 fun h ↦ lt_irrefl _ (htail α h)]
  refine bivarTdinlex.toSyn.injective (le_antisymm (bivarTdinlex.degree_le_iff.2 fun γ hγ ↦ ?_)
    (bivarTdinlex.le_degree (mem_support_iff.2 (hcoeff.symm ▸ hc))))
  rcases Finset.mem_union.1 (support_add hγ) with h1 | h2
  · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
  · exact (htail γ h2).le

private def egF7TailTerms : Fin 4 → List (ℕ × ℕ × ZMod 7)
  | 0 => [(0, 2, 6), (1, 0, 6), (0, 0, 1)] | 1 => [(0, 3, 3), (0, 2, 6), (0, 1, 4)]
  | 2 => [(0, 4, 5), (0, 3, 3), (1, 1, 2), (0, 2, 2), (0, 1, 4)]
  | 3 => [(1, 2, 1), (2, 0, 1), (1, 0, 6)]
private def egF7TailLead : Fin 4 → ℕ × ℕ × ZMod 7
  | 0 => (1, 2, 1) | 1 => (0, 4, 1) | 2 => (1, 3, 5) | 3 => (2, 2, 6)
private lemma egF7VisibleTailQ_eq_monomial_add (k : Fin 4) :
    egF7VisibleTailQ[k.1]'(by rw [egF7VisibleTailQ_def]; exact k.2) =
      monomial (bivarExp (egF7TailLead k).1 (egF7TailLead k).2.1) (egF7TailLead k).2.2 +
        polyOfTerms (egF7TailTerms k) := by
  fin_cases k <;> (simp [egF7VisibleTailQ_def, egF7TailLead, egF7TailTerms, polyOfTerms,
    monomial_bivarExp, map_ofNat]; ring)
private lemma egF7_tailQ_prop (k : Fin 4) :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (egF7VisibleTailQ[k.1]'(by rw [egF7VisibleTailQ_def]; exact k.2)) ∈
      bivarMonomialSubmodule (ZMod 7) egF7FinalEscalier ∧
    bivarTdinlex.degree (egF7VisibleTailQ[k.1]'(by rw [egF7VisibleTailQ_def]; exact k.2)) =
      bivarExp (egF7TailLead k).1 (egF7TailLead k).2.1 := by
  intro _; classical
  have htail_num : ∀ j : Fin 4, (egF7TailTerms j).all (fun t ↦ decide (
      (t.1 + t.2.1 ≤ 4 ∨ (t.1 + t.2.1 = 5 ∧ t.1 ≤ 4)) ∧
      (t.1 + t.2.1 < (egF7TailLead j).1 + (egF7TailLead j).2.1 ∨
        (t.1 + t.2.1 = (egF7TailLead j).1 + (egF7TailLead j).2.1 ∧
          t.1 < (egF7TailLead j).1)))) = true := by decide
  have hlead_num : ∀ j : Fin 4, ((egF7TailLead j).1 + (egF7TailLead j).2.1 ≤ 4 ∨
      ((egF7TailLead j).1 + (egF7TailLead j).2.1 = 5 ∧ (egF7TailLead j).1 ≤ 4)) ∧
      (egF7TailLead j).2.2 ≠ 0 := by decide
  rw [egF7VisibleTailQ_eq_monomial_add k]
  have hmem : ∀ γ ∈ (polyOfTerms (egF7TailTerms k)).support, γ ∈ egF7FinalEscalier ∧
      γ ≺[bivarTdinlex] bivarExp (egF7TailLead k).1 (egF7TailLead k).2.1 :=
    forall_support_polyOfTerms fun t ht ↦ by
      obtain ⟨h1, h2⟩ := decide_eq_true_iff.1 (List.all_eq_true.1 (htail_num k) t ht)
      exact ⟨mem_egF7FinalEscalier_iff.2 (by simpa using h1),
        bivarTdinlex_lt_iff.2 (by simpa using h2)⟩
  refine ⟨mem_bivarMonomialSubmodule_iff.2 fun γ hγ ↦ ?_,
    bivarTdinlex_degree_add_tail (hlead_num k).2 fun γ hγ ↦ (hmem γ hγ).2⟩
  rcases Finset.mem_union.1 (support_add hγ) with h1 | h2
  · exact Finset.mem_singleton.1 (support_monomial_subset h1) ▸
      mem_egF7FinalEscalier_iff.2 (by simpa using (hlead_num k).1)
  · exact (hmem γ h2).1
private def egF7Pivs13 : List (Fin 2 → ZMod 7) :=
  [![0, 1], ![1, 1], ![2, 1], ![5, 1], ![1, 6], ![2, 6], ![5, 6], ![1, 0], ![1, 4], ![0, 0],
   ![0, 5], ![0, 4], ![2, 2]]
private lemma egF7_evalTailQ_ok (i : Fin 13) (k : Fin 4) (hik : i.1 ≤ 9 + k.1) :
    let p := egF7Pivs13[i.1]
    (egF7TailLead k).2.2 * p 0 ^ (egF7TailLead k).1 * p 1 ^ (egF7TailLead k).2.1 +
        ((egF7TailTerms k).map fun t ↦ t.2.2 * p 0 ^ t.1 * p 1 ^ t.2.1).sum =
      if i.1 = 9 + k.1 then (1 : ZMod 7) else 0 := by revert i k hik; decide
private lemma aeval_append_of_isNewtonBasis {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H : HorizontalIndexing Ξ') (tailP : List (Fin 2 → F))
    (tailQ : List (MvPolynomial (Fin 2) F)) (hcard : Ξ'.card = 9)
    {i j : ℕ} (hi : i < ((List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP).length)
    (hj : j < (List.ofFn H.newtonSeq ++ tailQ).length) (hj9 : j < 9) (hij : i ≤ j) :
    aeval ((List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP)[i]
      (List.ofFn H.newtonSeq ++ tailQ)[j] = if i = j then 1 else 0 := by
  have hi' : i < Ξ'.card := by omega
  have hj' : j < Ξ'.card := by omega
  rw [List.getElem_append_left (by simpa using hi'),
    List.getElem_append_left (by simpa using hj'), List.getElem_ofFn, List.getElem_ofFn]
  simpa [Fin.ext_iff] using H.isNewtonBasis_rowLowerSet.aeval_le (i := ⟨i, hi'⟩) (j := ⟨j, hj'⟩)
    hij
private lemma aeval_append_tail {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H : HorizontalIndexing Ξ') (tailP : List (Fin 2 → F))
    (tailQ : List (MvPolynomial (Fin 2) F)) (L : List (Fin 2 → F)) (hcard : Ξ'.card = 9)
    (hL : (List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP = L) {i j : ℕ}
    (hi : i < ((List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP).length)
    (hj : j < (List.ofFn H.newtonSeq ++ tailQ).length) (hj9 : 9 ≤ j) :
    aeval ((List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP)[i]
      (List.ofFn H.newtonSeq ++ tailQ)[j] =
      aeval (L[i]'(hL ▸ hi)) (tailQ[j - 9]'(by simp [hcard] at hj; omega)) := by
  have hlen : (List.ofFn H.newtonSeq).length = 9 := by simp [hcard]
  rw [show ((List.ofFn fun r ↦ (H.pointSeqEquiv r).1) ++ tailP)[i]'hi = L[i]'(hL ▸ hi) by
      subst hL; rfl, List.getElem_append_right (by omega)]
  simp only [hlen]

/-- Unitriangularity of the first `13` Newton basis elements (`q₁..q₁₃` on `p₁..p₁₃`), membership
in `bivarMonomialSubmodule (ZMod 7) egF7FinalEscalier`, and `bivarTdinlex.degree`s
`(1,2), (0,4), (1,3), (2,2)` (`WZD2009.tex`, lines 1123–1126). -/
theorem egF7_visibleQ_unitriangular_and_degrees :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let pivs := (List.ofFn fun r ↦ (egF7HorizontalIndexing.pointSeqEquiv r).1) ++
      egF7VisibleTailPivots
    let qs := List.ofFn egF7HorizontalIndexing.newtonSeq ++ egF7VisibleTailQ
    pivs.length = 13 ∧ qs.length = 13 ∧
      (∀ (i j : Fin 13) (hi : i.1 < pivs.length) (hj : j.1 < qs.length), i ≤ j →
        aeval pivs[i.1] qs[j.1] = if i = j then 1 else 0) ∧
      (∀ q ∈ egF7VisibleTailQ, q ∈ bivarMonomialSubmodule (ZMod 7) egF7FinalEscalier) ∧
      egF7VisibleTailQ.map bivarTdinlex.degree =
        [bivarExp 1 2, bivarExp 0 4, bivarExp 1 3, bivarExp 2 2] := by
  intro _
  have hpivs_eq : (List.ofFn fun r ↦ (egF7HorizontalIndexing.pointSeqEquiv r).1) ++
      egF7VisibleTailPivots = egF7Pivs13 := by
    rw [egF7_pointSeqEquiv_eq, egF7VisibleTailPivots_def]; rfl
  refine ⟨by rw [hpivs_eq]; rfl, by simp [card_egF7Sub, egF7VisibleTailQ_def],
      fun i j hi hj hij ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · have hij' : i.1 ≤ j.1 := hij
    by_cases hj9 : j.1 < 9
    · simpa [Fin.ext_iff] using aeval_append_of_isNewtonBasis egF7HorizontalIndexing
        egF7VisibleTailPivots egF7VisibleTailQ card_egF7Sub hi hj hj9 hij'
    · push Not at hj9; have hk : j.1 - 9 < 4 := by omega
      rw [aeval_append_tail egF7HorizontalIndexing egF7VisibleTailPivots egF7VisibleTailQ
          egF7Pivs13 card_egF7Sub hpivs_eq hi hj hj9,
        egF7VisibleTailQ_eq_monomial_add ⟨j.1 - 9, hk⟩]
      simp only [map_add, monomial_bivarExp, map_mul, map_pow, aeval_C, aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, aeval_polyOfTerms]
      rw [egF7_evalTailQ_ok i ⟨j.1 - 9, hk⟩ (by dsimp; omega),
        if_congr (by omega : i.1 = 9 + (j.1 - 9) ↔ i = j) rfl rfl]
  · rw [egF7VisibleTailQ_def] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [(egF7_tailQ_prop 0).1, (egF7_tailQ_prop 1).1, (egF7_tailQ_prop 2).1,
      (egF7_tailQ_prop 3).1]
  · refine List.ext_getElem (by simp [egF7VisibleTailQ_def]) fun k hk _ ↦ ?_
    have hk4 : k < 4 := by simpa [egF7VisibleTailQ_def] using hk
    obtain ⟨r, rfl⟩ : ∃ r : Fin 4, r.1 = k := ⟨⟨k, hk4⟩, rfl⟩
    have hr := (egF7_tailQ_prop r).2; fin_cases r <;> simpa [egF7TailLead] using hr

private def egF7GLead : Fin 6 → ℕ × ℕ
  | 0 => (0, 6) | 1 => (1, 5) | 2 => (2, 4) | 3 => (3, 3) | 4 => (4, 2) | 5 => (5, 0)
private def egF7GTailTerms : Fin 6 → List (ℕ × ℕ × ZMod 7)
  | 0 => [(0, 5, 3), (0, 4, 2), (0, 3, 6), (0, 2, 4), (0, 1, 5)]
  | 1 => [(4, 1, 1), (3, 2, 6), (2, 3, 1), (1, 4, 5), (0, 5, 6), (4, 0, 6), (3, 1, 2),
      (2, 2, 6), (1, 3, 3), (0, 4, 3), (3, 0, 6), (2, 1, 6), (1, 2, 2), (0, 3, 6), (2, 0, 1),
      (1, 1, 2), (0, 2, 6), (1, 0, 1)]
  | 2 => [(4, 1, 1), (2, 3, 3), (1, 4, 3), (0, 5, 5), (4, 0, 1), (3, 1, 6), (2, 2, 3),
      (1, 3, 2), (0, 4, 4), (3, 0, 6), (0, 3, 4), (2, 0, 6), (1, 1, 2), (0, 2, 3), (1, 0, 1),
      (0, 1, 5)]
  | 3 => [(4, 1, 5), (3, 2, 6), (2, 3, 1), (1, 4, 6), (0, 5, 3), (3, 1, 5), (2, 2, 4),
      (1, 3, 3), (3, 0, 4), (2, 1, 3), (0, 3, 4), (1, 1, 1), (0, 2, 5), (1, 0, 3), (0, 1, 2)]
  | 4 => [(4, 1, 1), (3, 2, 3), (2, 3, 2), (1, 4, 1), (0, 5, 6), (4, 0, 1), (3, 1, 1),
      (2, 2, 2), (1, 3, 5), (0, 4, 5), (2, 1, 6), (1, 2, 1), (2, 0, 6), (1, 1, 5), (0, 2, 1),
      (0, 1, 2)]
  | 5 => [(4, 1, 2), (3, 2, 3), (2, 3, 6), (1, 4, 6), (0, 5, 5), (4, 0, 3), (3, 1, 3),
      (2, 2, 3), (1, 3, 1), (0, 4, 1), (3, 0, 5), (2, 1, 2), (1, 2, 1), (0, 3, 6), (2, 0, 4),
      (1, 1, 1), (1, 0, 1), (0, 1, 2)]

/-- Generating vector `g₀..g₅` of the unique reduced monic `bivarTdinlex`-Gröbner basis $G$ of
`vanishingIdeal (ZMod 7) ↑egF7Points` (`g₀, g₁, g₂` at `WZD2009.tex`, lines 1141–1145). -/
noncomputable def egF7GVec (k : Fin 6) : MvPolynomial (Fin 2) (ZMod 7) :=
  monomial (bivarExp (egF7GLead k).1 (egF7GLead k).2) 1 + polyOfTerms (egF7GTailTerms k)
/-- Explicit formula for `egF7GVec 0` (`WZD2009.tex`, line 1141). -/
theorem egF7GVec_0 :
    egF7GVec 0 = X 1 ^ 6 + 3 * X 1 ^ 5 + 2 * X 1 ^ 4 + 6 * X 1 ^ 3 + 4 * X 1 ^ 2 + 5 * X 1 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring
/-- Explicit formula for `egF7GVec 1` (`WZD2009.tex`, lines 1142–1143). -/
theorem egF7GVec_1 :
    egF7GVec 1 = X 0 * X 1 ^ 5 + X 0 ^ 4 * X 1 + 6 * X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 3 +
      5 * X 0 * X 1 ^ 4 + 6 * X 1 ^ 5 + 6 * X 0 ^ 4 + 2 * X 0 ^ 3 * X 1 + 6 * X 0 ^ 2 * X 1 ^ 2 +
      3 * X 0 * X 1 ^ 3 + 3 * X 1 ^ 4 + 6 * X 0 ^ 3 + 6 * X 0 ^ 2 * X 1 + 2 * X 0 * X 1 ^ 2 +
      6 * X 1 ^ 3 + X 0 ^ 2 + 2 * X 0 * X 1 + 6 * X 1 ^ 2 + X 0 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring
/-- Explicit formula for `egF7GVec 2` (`WZD2009.tex`, lines 1144–1145). -/
theorem egF7GVec_2 :
    egF7GVec 2 = X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 1 + 3 * X 0 ^ 2 * X 1 ^ 3 + 3 * X 0 * X 1 ^ 4 +
      5 * X 1 ^ 5 + X 0 ^ 4 + 6 * X 0 ^ 3 * X 1 + 3 * X 0 ^ 2 * X 1 ^ 2 + 2 * X 0 * X 1 ^ 3 +
      4 * X 1 ^ 4 + 6 * X 0 ^ 3 + 4 * X 1 ^ 3 + 6 * X 0 ^ 2 + 2 * X 0 * X 1 + 3 * X 1 ^ 2 +
      X 0 + 5 * X 1 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring
/-- Explicit formula for `egF7GVec 3` (`LM = x^3 y^3`). -/
theorem egF7GVec_3 :
    egF7GVec 3 = X 0 ^ 3 * X 1 ^ 3 + 5 * X 0 ^ 4 * X 1 + 6 * X 0 ^ 3 * X 1 ^ 2 +
      X 0 ^ 2 * X 1 ^ 3 + 6 * X 0 * X 1 ^ 4 + 3 * X 1 ^ 5 + 5 * X 0 ^ 3 * X 1 +
      4 * X 0 ^ 2 * X 1 ^ 2 + 3 * X 0 * X 1 ^ 3 + 4 * X 0 ^ 3 + 3 * X 0 ^ 2 * X 1 + 4 * X 1 ^ 3 +
      X 0 * X 1 + 5 * X 1 ^ 2 + 3 * X 0 + 2 * X 1 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring
/-- Explicit formula for `egF7GVec 4` (`LM = x^4 y^2`). -/
theorem egF7GVec_4 :
    egF7GVec 4 = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 4 * X 1 + 3 * X 0 ^ 3 * X 1 ^ 2 +
      2 * X 0 ^ 2 * X 1 ^ 3 + X 0 * X 1 ^ 4 + 6 * X 1 ^ 5 + X 0 ^ 4 + X 0 ^ 3 * X 1 +
      2 * X 0 ^ 2 * X 1 ^ 2 + 5 * X 0 * X 1 ^ 3 + 5 * X 1 ^ 4 + 6 * X 0 ^ 2 * X 1 +
      X 0 * X 1 ^ 2 + 6 * X 0 ^ 2 + 5 * X 0 * X 1 + X 1 ^ 2 + 2 * X 1 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring
/-- Explicit formula for `egF7GVec 5` (`LM = x^5`). -/
theorem egF7GVec_5 :
    egF7GVec 5 = X 0 ^ 5 + 2 * X 0 ^ 4 * X 1 + 3 * X 0 ^ 3 * X 1 ^ 2 + 6 * X 0 ^ 2 * X 1 ^ 3 +
      6 * X 0 * X 1 ^ 4 + 5 * X 1 ^ 5 + 3 * X 0 ^ 4 + 3 * X 0 ^ 3 * X 1 +
      3 * X 0 ^ 2 * X 1 ^ 2 + X 0 * X 1 ^ 3 + X 1 ^ 4 + 5 * X 0 ^ 3 + 2 * X 0 ^ 2 * X 1 +
      X 0 * X 1 ^ 2 + 6 * X 1 ^ 3 + 4 * X 0 ^ 2 + X 0 * X 1 + X 0 + 2 * X 1 := by
  simp [egF7GVec, egF7GLead, egF7GTailTerms, polyOfTerms, monomial_bivarExp, map_ofNat]; ring

/-- Reduced monic `bivarTdinlex`-Gröbner basis `G` of `vanishingIdeal (ZMod 7) ↑egF7Points`. -/
noncomputable def egF7GroebnerSet : Finset (MvPolynomial (Fin 2) (ZMod 7)) := by
  classical exact Finset.univ.image egF7GVec
/-- Definitional formula for `egF7GroebnerSet`. -/
theorem egF7GroebnerSet_def :
    egF7GroebnerSet = by classical exact Finset.univ.image egF7GVec := by
  unfold egF7GroebnerSet; rfl
/-- Membership characterization for `egF7GroebnerSet`. -/
@[simp] theorem mem_egF7GroebnerSet {g : MvPolynomial (Fin 2) (ZMod 7)} :
    g ∈ egF7GroebnerSet ↔ ∃ i : Fin 6, egF7GVec i = g := by
  classical simp [egF7GroebnerSet_def]

private lemma egF7GTail_support_prop (k : Fin 6) :
    ∀ γ ∈ (polyOfTerms (egF7GTailTerms k)).support,
      γ ∈ egF7FinalEscalier ∧ γ ≺[bivarTdinlex] bivarExp (egF7GLead k).1 (egF7GLead k).2 := by
  have hall : ∀ j : Fin 6, (egF7GTailTerms j).all (fun t ↦ decide (
      (t.1 + t.2.1 ≤ 4 ∨ (t.1 + t.2.1 = 5 ∧ t.1 ≤ 4)) ∧
      (t.1 + t.2.1 < (egF7GLead j).1 + (egF7GLead j).2 ∨
        (t.1 + t.2.1 = (egF7GLead j).1 + (egF7GLead j).2 ∧
          t.1 < (egF7GLead j).1)))) = true := by decide
  exact forall_support_polyOfTerms fun t ht ↦ by
    obtain ⟨h1, h2⟩ := decide_eq_true_iff.1 (List.all_eq_true.1 (hall k) t ht)
    exact ⟨mem_egF7FinalEscalier_iff.2 (by simpa using h1),
      bivarTdinlex_lt_iff.2 (by simpa using h2)⟩
private lemma egF7GVec_degree (k : Fin 6) :
    bivarTdinlex.degree (egF7GVec k) = bivarExp (egF7GLead k).1 (egF7GLead k).2 :=
  bivarTdinlex_degree_add_tail (by decide : (1 : ZMod 7) ≠ 0)
    fun γ hγ ↦ (egF7GTail_support_prop k γ hγ).2
private lemma egF7GVec_coeff_lead (k : Fin 6) :
    (egF7GVec k).coeff (bivarExp (egF7GLead k).1 (egF7GLead k).2) = 1 := by
  rw [egF7GVec]; simp [AddMonoidAlgebra.coeff_add, coeff_monomial,
    notMem_support_iff.1 fun h ↦ lt_irrefl _ (egF7GTail_support_prop k _ h).2]
private lemma egF7GVec_ne_zero (k : Fin 6) : egF7GVec k ≠ 0 := fun h0 ↦
  (by decide : (1 : ZMod 7) ≠ 0) (by simpa [h0] using (egF7GVec_coeff_lead k).symm)
private lemma egF7GVec_vanish (k : Fin 6) : ∀ p ∈ egF7Points, aeval p (egF7GVec k) = 0 := by
  intro p hp
  simp only [egF7GVec, map_add, monomial_bivarExp, map_mul, map_pow, aeval_X, map_one, one_mul,
    aeval_polyOfTerms]
  revert p hp; rw [egF7Points_def]; fin_cases k <;> decide
private lemma egF7_corner_cover {β : Fin 2 →₀ ℕ} (hβ : β ∉ egF7FinalEscalier) :
    ∃ k : Fin 6, bivarExp (egF7GLead k).1 (egF7GLead k).2 ≤ β := by
  rw [mem_egF7FinalEscalier_iff] at hβ
  rcases (by omega : 5 ≤ β 0 ∨ β 0 = 4 ∨ β 0 = 3 ∨ β 0 = 2 ∨ β 0 = 1 ∨ β 0 = 0) with
    h | h | h | h | h | h
  exacts [⟨5, le_fin_two_iff.2 ⟨by simpa [egF7GLead] using h, by simp [egF7GLead]⟩⟩,
    ⟨4, le_fin_two_iff.2 ⟨by simp [egF7GLead, h], by simp [egF7GLead]; omega⟩⟩,
    ⟨3, le_fin_two_iff.2 ⟨by simp [egF7GLead, h], by simp [egF7GLead]; omega⟩⟩,
    ⟨2, le_fin_two_iff.2 ⟨by simp [egF7GLead, h], by simp [egF7GLead]; omega⟩⟩,
    ⟨1, le_fin_two_iff.2 ⟨by simp [egF7GLead, h], by simp [egF7GLead]; omega⟩⟩,
    ⟨0, le_fin_two_iff.2 ⟨by simp [egF7GLead, h], by simp [egF7GLead]; omega⟩⟩]

/-- The `bivarTdinlex` Gröbner escalier of `egF7Points` equals `egF7FinalEscalier` (`20`
monomials). -/
theorem bivarTdinlex_standardMonomialsFinset_egF7 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    bivarTdinlex.standardMonomialsFinset egF7Points = egF7FinalEscalier := by
  intro _
  refine Finset.eq_of_subset_of_card_le (fun β hβ ↦ by_contra fun hnot ↦ ?_)
    (by rw [bivarTdinlex.card_standardMonomialsFinset, card_egF7Points, card_egF7FinalEscalier])
  obtain ⟨k, hk⟩ := egF7_corner_cover hnot
  exact (MonomialOrder.mem_standardMonomials_iff.1
    (MonomialOrder.mem_standardMonomialsFinset.1 hβ)) (egF7GVec k)
    (mem_vanishingIdeal_iff.2 fun p hp ↦ egF7GVec_vanish k p (Finset.mem_coe.1 hp))
    (egF7GVec_ne_zero k) (egF7GVec_degree k ▸ hk)

/-- `egF7GroebnerSet` is the unique reduced monic `bivarTdinlex`-Gröbner basis of
`vanishingIdeal (ZMod 7) ↑egF7Points`. -/
theorem isReducedGroebnerBasis_egF7 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    bivarTdinlex.IsReducedGroebnerBasis
      (egF7GroebnerSet : Set (MvPolynomial (Fin 2) (ZMod 7)))
      (vanishingIdeal (ZMod 7) (egF7Points : Set (Fin 2 → ZMod 7))) := by
  intro _; classical
  have hS := bivarTdinlex_standardMonomialsFinset_egF7
  have hmonic : ∀ k : Fin 6, bivarTdinlex.Monic (egF7GVec k) := fun k ↦ by
    rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, egF7GVec_degree k, egF7GVec_coeff_lead k]
  have hvan : ∀ k : Fin 6, egF7GVec k ∈ vanishingIdeal (ZMod 7) (egF7Points : Set _) :=
    fun k ↦ mem_vanishingIdeal_iff.2 fun p hp ↦ egF7GVec_vanish k p (Finset.mem_coe.1 hp)
  have hanti : ∀ i j : Fin 6, i ≠ j →
      ¬ bivarExp (egF7GLead j).1 (egF7GLead j).2 ≤
        bivarExp (egF7GLead i).1 (egF7GLead i).2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp [egF7GLead, bivarExp_le_bivarExp]
  refine ⟨(bivarTdinlex.isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).2
    ⟨?_, fun p hp hp0 ↦ ?_⟩, ?_, ?_, ?_⟩
  · rintro _ hg _; obtain ⟨k, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hg)
    rw [(hmonic k).leadingCoeff_eq_one]; exact isUnit_one
  · rintro _ hg; obtain ⟨k, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hg); exact hvan k
  · by_contra hnot; push Not at hnot
    have hdeg_std : bivarTdinlex.degree p ∈ egF7FinalEscalier := by_contra fun hnotS ↦
      let ⟨k, hk⟩ := egF7_corner_cover hnotS
      hnot (egF7GVec k) (Finset.mem_coe.2 (mem_egF7GroebnerSet.2 ⟨k, rfl⟩)) (egF7GVec_ne_zero k)
        (by rwa [egF7GVec_degree k])
    rw [← hS, MonomialOrder.mem_standardMonomialsFinset,
      MonomialOrder.mem_standardMonomials_iff] at hdeg_std
    exact hdeg_std p hp hp0 le_rfl
  · rintro _ hg; obtain ⟨k, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hg)
    exact egF7GVec_ne_zero k
  · rintro _ hg; obtain ⟨k, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hg); exact hmonic k
  · rintro _ hg c hc _ hh hne_gh hle
    obtain ⟨i, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hg)
    obtain ⟨j, rfl⟩ := mem_egF7GroebnerSet.1 (Finset.mem_coe.1 hh)
    rw [egF7GVec_degree j] at hle; rw [egF7GVec] at hc
    rcases Finset.mem_union.1 (support_add hc) with hc1 | hc2
    · exact hanti i j (fun h ↦ hne_gh (h.symm ▸ rfl))
        (Finset.mem_singleton.1 (support_monomial_subset hc1) ▸ hle)
    · exact (MonomialOrder.mem_standardMonomials_iff.1
        (MonomialOrder.isLowerSet_standardMonomials bivarTdinlex
          (vanishingIdeal (ZMod 7) (egF7Points : Set (Fin 2 → ZMod 7))) hle
          (MonomialOrder.mem_standardMonomialsFinset.1
            (hS ▸ (egF7GTail_support_prop i c hc2).1))))
        (egF7GVec j) (hvan j) (egF7GVec_ne_zero j) (egF7GVec_degree j).le

/-- **Section 5 (`\label{Application}`) GPBM Execution Theorem over $\mathbb{F}_7$:** running
`gpbmRun bivarTdinlex egF7HorizontalIndexing egF7Enum` produces `egF7FinalEscalier`,
`egF7GroebnerSet`, extends `Q₀`, verifies `IsMaximalCartesianSubset egF7Points egF7Sub`, and
has preprocessing determinant `1`. -/
theorem egF7_gpbm_correct :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let S_out := gpbmRun bivarTdinlex egF7HorizontalIndexing egF7Enum
    IsMaximalCartesianSubset egF7Points egF7Sub ∧
    IsPreprocessOrdered egF7Points egF7Sub egF7HorizontalIndexing egF7Enum ∧
    (preprocessMatrix egF7HorizontalIndexing).det = 1 ∧ S_out.border = ∅ ∧
    bivarTdinlex.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) (ZMod 7)))
      (vanishingIdeal (ZMod 7) (egF7Points : Set (Fin 2 → ZMod 7))) ∧
    S_out.groebner = egF7GroebnerSet ∧ (∀ i : Fin 6, egF7GVec i ∈ S_out.groebner) ∧
    S_out.escalier = egF7FinalEscalier ∧ rowLowerSet egF7Sub ⊆ S_out.escalier ∧
    (List.ofFn fun r ↦ (egF7HorizontalIndexing.pointSeqEquiv r).1) <+: S_out.pivots ∧
    List.ofFn egF7HorizontalIndexing.newtonSeq <+: S_out.newton ∧
    Submodule.span (ZMod 7) {q | q ∈ S_out.newton} =
      escalierSubmodule bivarTdinlex egF7Points := by
  intro _; have hmax := isMaximalCartesianSubset_egF7Sub
  have hne : egF7Sub.Nonempty := ⟨![0, 1], by rw [egF7Sub_def]; simp⟩
  have hord := egF7_enum_isPreprocessOrdered.2
  obtain ⟨hbord, hRGB, hred, _, hesc, hsub_esc, hpiv_pre, hnew_pre, _, _, _, hspan, _⟩ :=
    gpbmRun_correct bivarTdinlex hmax.subset hne hmax.isCartesian hord
  have hRGB_eg := isReducedGroebnerBasis_egF7; dsimp only at hRGB_eg
  have hG_eq : (gpbmRun bivarTdinlex egF7HorizontalIndexing egF7Enum).groebner =
      egF7GroebnerSet :=
    hred.trans (groebnerFinset_eq_reducedGroebnerFinset bivarTdinlex hRGB_eg).symm
  exact ⟨hmax, hord, det_preprocessMatrix egF7HorizontalIndexing, hbord, hRGB, hG_eq,
    fun i ↦ hG_eq ▸ mem_egF7GroebnerSet.2 ⟨i, rfl⟩,
    hesc.trans bivarTdinlex_standardMonomialsFinset_egF7, hsub_esc, hpiv_pre, hnew_pre, hspan⟩

end Papers.arxiv_1001_1186
