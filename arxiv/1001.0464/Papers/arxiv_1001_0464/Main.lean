module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.CirculantInterp
public import Papers.arxiv_1001_0464.Interpolation
public import Papers.arxiv_1001_0464.RealCaseAlgebra
public import Papers.arxiv_1001_0464.Tractable

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Complexity Dichotomies for Complex 3-Regular Holant Problems

Assembles the complete complexity dichotomy theorems of `arXiv:1001.0464` under standard Lean
axioms:

* `theorem_realCase_planar` / `theorem_realCase` (`Kowalczyk.tex:1201-1259`): `#P`-hardness when
  `X = ab ∈ ℝ` and `Y = a³ + b³ ∈ ℝ` outside the tractable and planar-curve exceptions.
* `theorem_complexHard_planar` / `theorem_complexHard` (`Kowalczyk.tex:1363-1367`): `#P`-hardness
  for all complex `(a, b)` with `X ≠ 1`, `4 X³ ≠ Y²`, and `(X, Y) ≠ (-1, 0)`.
* `lemma_planar_curve_dichotomy` (`Kowalczyk.tex:1404-1406`): dichotomy on the planar-tractable
  curve `4 X³ = Y²`.
* `theorem_dichotomy_XY` (`Kowalczyk.tex:1412-1426`): full `(X, Y)` dichotomy for general and
  planar 3-regular multigraphs.
* `theorem_main_intro` (`thm:main-intro`, `Kowalczyk.tex:167-190`): full `(X, Z)` dichotomy with
  `X = a * b` and `Z = ((a³ + b³) / 2)²` for general and planar 3-regular multigraphs.
* Concrete non-degenerate witnesses (`k4_nonvacuity`, `hol3_regimes_nonvacuous`) confirming
  joint-hypothesis non-vacuity on `K₄` and across all complexity regimes.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate
open scoped Matrix BigOperators

/-! ### Helper: Planar Binary Interpolation from `HasDistinctNormNonzeroEigs3` -/

private theorem mainBinary_planar_of_distinctNorm3 {a b : ℂ} (hab1 : a * b ≠ 1)
    (hcube : a ^ 3 ≠ b ^ 3) {S : RawBinaryStep} (hS : IsValidBinaryStep S)
    (hSym : IsSymBinaryStep a b S) {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hMat : binaryStepMat a b S = M)
    (hE : HasDistinctNormNonzeroEigs3 M)
    (hK : (krylovMatrix M (starterVec a b)).det ≠ 0) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  obtain ⟨hdet, α, β, hα, hβ, hnorm⟩ := hE
  have hroot_ne : ∀ μ : ℂ, M.charpoly.IsRoot μ → μ ≠ 0 := fun μ hμ h0 => by
    subst h0
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ
    have hsc : Matrix.scalar (Fin 3) (0 : ℂ) = 0 := by ext i j; simp
    rw [hsc, zero_sub, Matrix.det_neg, Fintype.card_fin] at hμ
    exact hdet (by simpa using hμ)
  have hα0 : α ≠ 0 := hroot_ne α hα
  have hβ0 : β ≠ 0 := hroot_ne β hβ
  have hMunit : IsUnit (binaryStepMat a b S).det := by rw [hMat]; exact isUnit_iff_ne_zero.mpr hdet
  exact theorem_mainBinary_planar hab1 hcube hS hSym hMunit (by rwa [hMat]) (by rwa [hMat])
    (ratio_not_root_of_unity_of_norm_ne hα0 hβ0 hnorm)
    (by rw [hMat]; exact lemma_starterCriterion M (starterVec a b) hK)

/-! ### `Theorem realCase` (`Kowalczyk.tex:1201-1259`) -/

/-- **Theorem `realCase`** (`Kowalczyk.tex:1201-1259`, planar):
If `X = a * b ∈ ℝ`, `Y = a³ + b³ ∈ ℝ`, `X ≠ 1`, `4 X³ ≠ Y²`, and `(X, Y) ≠ (-1, 0)`, then
`hol3Plane a b` is `#P`-hard. -/
theorem theorem_realCase_planar {a b : ℂ}
    (hXim : (a * b).im = 0) (hYim : (a ^ 3 + b ^ 3).im = 0)
    (hX1 : a * b ≠ 1) (hPlanar : 4 * (a * b) ^ 3 ≠ (a ^ 3 + b ^ 3) ^ 2)
    (hNeg1 : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0)) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  have hcube : a ^ 3 ≠ b ^ 3 := fun h => hPlanar ((coordinate_change_XZ a b).2.2.mpr h)
  rcases realCase_gadget_exhaustion hXim hYim hX1 hPlanar hNeg1 with
    ⟨hX0, hYm1⟩ | ⟨hE, hK⟩ | ⟨hE, hK⟩ | ⟨hE, hK⟩ | ⟨hE, hK⟩
  · have hEq : hol3Plane a b = hol3Plane 0 (-1) := funext fun p =>
      hol3Plane_eq_of_XY_eq (by rw [hX0]; ring) (by rw [hYm1]; ring) p
    rw [hEq]
    exact theorem_mainUnary_planar_of_distinctNorm (by norm_num) (by norm_num)
      isValidUnaryStep_stepU13 (by rw [unaryStepMat_stepU13]; exact M13_zero_neg_one_distinct_norms)
  · exact mainBinary_planar_of_distinctNorm3 hX1 hcube isValidBinaryStep_stepM4
      (stepM4_sig a b).1 (stepM4_sig a b).2 hE hK
  · exact mainBinary_planar_of_distinctNorm3 hX1 hcube isValidBinaryStep_stepM7
      (stepM7_sig a b).1 (stepM7_sig a b).2 hE hK
  · exact mainBinary_planar_of_distinctNorm3 hX1 hcube isValidBinaryStep_stepM8
      (stepM8_sig a b).1 (stepM8_sig a b).2 hE hK
  · exact mainBinary_planar_of_distinctNorm3 hX1 hcube isValidBinaryStep_stepM9
      (stepM9_sig a b).1 (stepM9_sig a b).2 hE hK

/-- **Theorem `realCase`** (`Kowalczyk.tex:1201-1259`, general 3-regular multigraphs). -/
theorem theorem_realCase {a b : ℂ}
    (hXim : (a * b).im = 0) (hYim : (a ^ 3 + b ^ 3).im = 0)
    (hX1 : a * b ≠ 1) (hPlanar : 4 * (a * b) ^ 3 ≠ (a ^ 3 + b ^ 3) ^ 2)
    (hNeg1 : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0)) :
    BSSSharpPHard encGraph (hol3 a b) :=
  bssSharpPHard_hol3_of_hol3Plane (theorem_realCase_planar hXim hYim hX1 hPlanar hNeg1)

/-! ### Complex `#P`-Hardness Theorem (`Kowalczyk.tex:1363-1367`) -/

/-- **Theorem (Complex `#P`-Hardness)** (`Kowalczyk.tex:1363-1367`, planar):
For every `a, b ∈ ℂ`, if `X = ab ≠ 1`, `4 X³ ≠ Y²`, and `(X, Y) ≠ (-1, 0)` (where `Y = a³ + b³`),
then `hol3Plane a b` is `#P`-hard. -/
theorem theorem_complexHard_planar {a b : ℂ}
    (hX1 : a * b ≠ 1) (hPlanar : 4 * (a * b) ^ 3 ≠ (a ^ 3 + b ^ 3) ^ 2)
    (hNeg1 : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0)) :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane a b) := by
  have hcube : a ^ 3 ≠ b ^ 3 := fun h => hPlanar ((coordinate_change_XZ a b).2.2.mpr h)
  by_cases hReal : (a * b).im = 0 ∧ (a ^ 3 + b ^ 3).im = 0
  · exact theorem_realCase_planar hReal.1 hReal.2 hX1 hPlanar hNeg1
  · have hNotReal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0 := by
      by_contra h; push Not at h; exact hReal h
    by_cases hQ : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) = 0
    · have hXim : (a * b).im ≠ 0 := by
        intro hXi
        obtain ⟨xr, hxr⟩ := (exists_real_iff_im_eq_zero (a * b)).mpr hXi
        have hYi : (a ^ 3 + b ^ 3).im = 0 := by
          have hYeq : a ^ 3 + b ^ 3 = (((-(xr ^ 2 + xr) : ℝ)) : ℂ) := by
            push_cast; linear_combination hQ + (a * b + xr + 1) * hxr
          rw [hYeq, Complex.ofReal_im]
        exact hReal ⟨hXi, hYi⟩
      exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU12
        (by rw [unaryStepMat_stepU12]; exact lemma_condition2 hQ hXim)
    · by_cases hXm1 : a * b = -1
      · have hXim0 : (a * b).im = 0 := by rw [hXm1]; simp
        have hYim : (a ^ 3 + b ^ 3).im ≠ 0 := fun hYi => hReal ⟨hXim0, hYi⟩
        have hY2i : a ^ 3 + b ^ 3 ≠ 2 * Complex.I := fun h => by
          apply hPlanar; rw [hXm1, h]; linear_combination -4 * Complex.I_sq
        have hYm2i : a ^ 3 + b ^ 3 ≠ -(2 * Complex.I) := fun h => by
          apply hPlanar; rw [hXm1, h]; linear_combination -4 * Complex.I_sq
        rcases lemma_condition3 hXm1 hY2i hYm2i hYim with h11 | h13
        · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU11
            (by rw [unaryStepMat_stepU11]; exact h11)
        · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU13
            (by rw [unaryStepMat_stepU13]; exact h13)
      · by_cases hR : 4 * (a * b - 1) ^ 2 * (a * b + 1) = (a ^ 3 + b ^ 3 + 2) ^ 2
        · by_cases hTU :
              (a * b) ^ 3 + 2 * (a * b) ^ 2 + a * b + 2 * (a ^ 3 + b ^ 3) = 0 ∨
              (a * b) ^ 3 + 4 * (a * b) ^ 2 + 2 * (a ^ 3 + b ^ 3) - 1 = 0
          · rcases lemma_condition4Part2 hQ hR hTU hNotReal with h15 | h16
            · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU15
                (by rw [unaryStepMat_stepU15]; exact h15)
            · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU16
                (by rw [unaryStepMat_stepU16]; exact h16)
          · push Not at hTU
            rcases lemma_condition4Part1 hR hTU.1 hTU.2 hNotReal with h13 | h14
            · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU13
                (by rw [unaryStepMat_stepU13]; exact h13)
            · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU14
                (by rw [unaryStepMat_stepU14]; exact h14)
        · rcases lemma_condition0 hX1 hXm1 hQ hR hNotReal with h10 | h11
          · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU10
              (by rw [unaryStepMat_stepU10]; exact h10)
          · exact theorem_mainUnary_planar_of_distinctNorm hX1 hcube isValidUnaryStep_stepU11
              (by rw [unaryStepMat_stepU11]; exact h11)

/-- **Theorem (Complex `#P`-Hardness)** (`Kowalczyk.tex:1363-1367`, general 3-regular multigraphs).
-/
theorem theorem_complexHard {a b : ℂ}
    (hX1 : a * b ≠ 1) (hPlanar : 4 * (a * b) ^ 3 ≠ (a ^ 3 + b ^ 3) ^ 2)
    (hNeg1 : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0)) :
    BSSSharpPHard encGraph (hol3 a b) :=
  bssSharpPHard_hol3_of_hol3Plane (theorem_complexHard_planar hX1 hPlanar hNeg1)

/-! ### Planar-Curve Dichotomy (`Kowalczyk.tex:1404-1406`) -/

/-- **Lemma (Planar-Curve Dichotomy)** (`Kowalczyk.tex:1404-1406`):
When `4 X³ = Y²` (`X = ab`, `Y = a³ + b³`), `hol3 a b` on general 3-regular multigraphs is in
`BSSPolyTime` if `X ∈ {0, 1, -1}` and `#P`-hard otherwise. -/
theorem lemma_planar_curve_dichotomy {a b : ℂ}
    (hPl : 4 * (a * b) ^ 3 = (a ^ 3 + b ^ 3) ^ 2) :
    (a * b = 0 ∨ a * b = 1 ∨ a * b = -1 → BSSPolyTime ℂ encGraph (hol3 a b)) ∧
    (a * b ≠ 0 ∧ a * b ≠ 1 ∧ a * b ≠ -1 → BSSSharpPHard encGraph (hol3 a b)) := by
  constructor
  · rintro (h0 | h1 | hm1)
    · have hY0 : a ^ 3 + b ^ 3 = 0 := by
        have hsq : (a ^ 3 + b ^ 3) ^ 2 = 0 := by rw [← hPl, h0]; ring
        exact sq_eq_zero_iff.mp hsq
      exact theorem_tractable_general (Or.inr (Or.inl ⟨h0, hY0⟩))
    · exact theorem_tractable_general (Or.inl h1)
    · have hY : a ^ 3 + b ^ 3 = 2 * Complex.I ∨ a ^ 3 + b ^ 3 = -(2 * Complex.I) := by
        have hsq : (a ^ 3 + b ^ 3 - 2 * Complex.I) * (a ^ 3 + b ^ 3 + 2 * Complex.I) = 0 := by
          have h4 : (a ^ 3 + b ^ 3) ^ 2 = -4 := by rw [← hPl, hm1]; ring
          linear_combination h4 - 4 * Complex.I_sq
        rcases mul_eq_zero.mp hsq with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      exact theorem_tractable_general (Or.inr (Or.inr ⟨hm1, Or.inr hY⟩))
  · rintro ⟨h0, h1, hm1⟩
    have hcube : a ^ 3 = b ^ 3 := (coordinate_change_XZ a b).2.2.mp hPl
    have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
    let ω := b / a
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [div_pow, hcube, div_self (by rw [← hcube]; exact pow_ne_zero 3 ha0)]
    let c := ω ^ 2 * a
    have hX : a * b = c * c := by
      have hb : b = ω * a := by dsimp only [ω]; field_simp [ha0]
      rw [hb]; dsimp only [c]; linear_combination -ω * a ^ 2 * hω3
    have hY : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3 := by
      rw [← hcube]; dsimp only [c]
      have hω6 : (ω ^ 2) ^ 3 = 1 := by
        calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hω3]
          _ = 1 := one_pow 2
      linear_combination -2 * a ^ 3 * hω6
    have hc0 : c ≠ 0 := fun h => h0 (by rw [hX, h]; ring)
    have hc1 : c ≠ 1 := fun h => h1 (by rw [hX, h]; ring)
    have hcm1 : c ≠ -1 := fun h => h1 (by rw [hX, h]; ring)
    have hcI : c ≠ Complex.I := fun h => hm1 (by rw [hX, h]; exact Complex.I_mul_I)
    have hcmI : c ≠ -Complex.I := fun h => hm1 (by rw [hX, h]; simp [Complex.I_mul_I])
    have hEq : hol3 a b = hol3 c c := funext fun G => hol3_eq_of_XY_eq hX hY G
    rw [hEq]
    exact lemma_abEqual hc0 hc1 hcm1 hcI hcmI

/-! ### Full `(X, Y)` Dichotomy (`Kowalczyk.tex:1412-1426`) and `Theorem 1` (`thm:main-intro`) -/

/-- **Main Dichotomy Theorem in `(X, Y)`** (`Kowalczyk.tex:1412-1426`):
Complete complexity classification of `hol3 a b` (general 3-regular multigraphs) and
`hol3Plane a b` (planar 3-regular multigraphs) for all `a, b ∈ ℂ`, where `X = a * b` and
`Y = a³ + b³`. -/
theorem theorem_dichotomy_XY (a b : ℂ) :
    let X := a * b
    let Y := a ^ 3 + b ^ 3
    let TractGen : Prop :=
      X = 1 ∨ (X = 0 ∧ Y = 0) ∨
        (X = -1 ∧ (Y = 0 ∨ Y = 2 * Complex.I ∨ Y = -(2 * Complex.I)))
    let TractPlane : Prop := TractGen ∨ 4 * X ^ 3 = Y ^ 2
    (TractGen → BSSPolyTime ℂ encGraph (hol3 a b)) ∧
    (¬ TractGen → BSSSharpPHard encGraph (hol3 a b)) ∧
    (TractPlane → BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane a b)) ∧
    (¬ TractPlane → BSSSharpPHard encGraphRotationCertificate (hol3Plane a b)) := by
  intro X Y TractGen TractPlane
  refine ⟨fun h => theorem_tractable_general h, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hPl : 4 * X ^ 3 = Y ^ 2
    · refine (lemma_planar_curve_dichotomy hPl).2 ⟨?_, ?_, ?_⟩
      · intro h0
        have hY0 : Y = 0 := sq_eq_zero_iff.mp (by rw [← hPl]; dsimp only [X]; rw [h0]; ring)
        exact h (Or.inr (Or.inl ⟨h0, hY0⟩))
      · intro h1; exact h (Or.inl h1)
      · intro hm1
        have hY : Y = 2 * Complex.I ∨ Y = -(2 * Complex.I) := by
          have hsq : (Y - 2 * Complex.I) * (Y + 2 * Complex.I) = 0 := by
            have h4 : Y ^ 2 = -4 := by rw [← hPl]; dsimp only [X]; rw [hm1]; ring
            linear_combination h4 - 4 * Complex.I_sq
          rcases mul_eq_zero.mp hsq with h' | h'
          · exact Or.inl (sub_eq_zero.mp h')
          · exact Or.inr (eq_neg_of_add_eq_zero_left h')
        exact h (Or.inr (Or.inr ⟨hm1, Or.inr hY⟩))
    · exact theorem_complexHard (fun h1 => h (Or.inl h1)) hPl
        (fun ⟨hm1, hY0⟩ => h (Or.inr (Or.inr ⟨hm1, Or.inl hY0⟩)))
  · rcases h with (h1 | h2 | h3) | h4
    · exact theorem_tractable_planar (Or.inl h1)
    · exact theorem_tractable_planar (Or.inr (Or.inl h2))
    · exact theorem_tractable_planar (Or.inr (Or.inr (Or.inl h3)))
    · exact theorem_tractable_planar (Or.inr (Or.inr (Or.inr h4)))
  · exact theorem_complexHard_planar
      (fun h1 => h (Or.inl (Or.inl h1)))
      (fun hPl => h (Or.inr hPl))
      (fun ⟨hm1, hY0⟩ => h (Or.inl (Or.inr (Or.inr ⟨hm1, Or.inl hY0⟩))))

/-- **Theorem 1 (`thm:main-intro`)** (`Kowalczyk.tex:167-190`):
Suppose `a, b ∈ ℂ`, `X = a * b`, and `Z = ((a³ + b³) / 2)²`.
1. On general 3-regular multigraphs, `hol3 a b` is `#P`-hard except when
   `X = 1`, `(X, Z) = (0, 0)`, `(X, Z) = (-1, 0)`, or `(X, Z) = (-1, -1)`, in which cases it is
   computable in polynomial time (`BSSPolyTime`).
2. On planar 3-regular multigraphs, `hol3Plane a b` is `#P`-hard except in the four general
   tractable cases above and on the curve `X³ = Z`, in which cases it is computable in polynomial
   time (`BSSPolyTime`). -/
theorem theorem_main_intro (a b : ℂ) :
    let X := a * b
    let Z := ((a ^ 3 + b ^ 3) / 2) ^ 2
    let TractGen : Prop :=
      X = 1 ∨ (X = 0 ∧ Z = 0) ∨ (X = -1 ∧ Z = 0) ∨ (X = -1 ∧ Z = -1)
    let TractPlane : Prop := TractGen ∨ X ^ 3 = Z
    (TractGen → BSSPolyTime ℂ encGraph (hol3 a b)) ∧
    (¬ TractGen → BSSSharpPHard encGraph (hol3 a b)) ∧
    (TractPlane → BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane a b)) ∧
    (¬ TractPlane → BSSSharpPHard encGraphRotationCertificate (hol3Plane a b)) := by
  intro X Z TractGen TractPlane
  obtain ⟨hGenIff, hPlIff, _⟩ := coordinate_change_XZ a b
  obtain ⟨hTG, hHG, hTP, hHP⟩ := theorem_dichotomy_XY a b
  refine ⟨fun h => hTG (hGenIff.mpr h), fun h => hHG (fun h' => h (hGenIff.mp h')),
    fun h => hTP ?_, fun h => hHP ?_⟩
  · rcases h with h1 | h2
    · exact Or.inl (hGenIff.mpr h1)
    · exact Or.inr (hPlIff.mpr h2)
  · rintro (h1 | h2)
    · exact h (Or.inl (hGenIff.mp h1))
    · exact h (Or.inr (hPlIff.mp h2))

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Complete graph `K₄` on `4` vertices and `6` edges (a connected planar 3-regular graph). -/
@[expose] def k4Graph : Graph :=
  { vertices := [0, 1, 2, 3]
    edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] }

/-- Explicit genus-zero planar rotation certificate for `K₄` (`4` vertices, `6` edges, `4` faces).
-/
@[expose] def k4Cert : RotationCertificate :=
  ⟨[2, 8, 4, 7, 0, 11, 1, 10, 6, 5, 3, 9]⟩

/-- Non-vacuity witness on `K₄`: `(k4Graph, k4Cert)` is a genuine connected planar 3-regular graph
(`4` vertices, `6` edges) with exact `hol3 0 1 k4Graph = hol3Plane 0 1 (k4Graph, k4Cert) = 5`
(its `5` vertex covers: all `4` vertices, or any `3` of the `4` vertices). -/
theorem k4_nonvacuity :
    IsPlaneReg3 (k4Graph, k4Cert) ∧
      k4Graph.vertices.length = 4 ∧
      k4Graph.edges.length = 6 ∧
      hol3 0 1 k4Graph = 5 ∧
      hol3Plane 0 1 (k4Graph, k4Cert) = 5 := by
  have hP : IsPlaneReg3 (k4Graph, k4Cert) :=
    (isPlaneReg3Bool_eq_true_iff (k4Graph, k4Cert)).mp (by decide)
  have hRaw : hol3Raw 0 1 1 k4Graph = 5 := by
    rw [hol3Raw_eq_sum]
    have hsum : ∀ f : (Fin 4 → Bool) → ℂ,
        (∑ σ : Fin 4 → Bool, f σ) =
          (f ![false, false, false, false] + f ![false, false, false, true] +
           f ![false, false, true, false] + f ![false, false, true, true]) +
          (f ![false, true, false, false] + f ![false, true, false, true] +
           f ![false, true, true, false] + f ![false, true, true, true]) +
          (f ![true, false, false, false] + f ![true, false, false, true] +
           f ![true, false, true, false] + f ![true, false, true, true]) +
          (f ![true, true, false, false] + f ![true, true, false, true] +
           f ![true, true, true, false] + f ![true, true, true, true]) := by
      intro f
      let e : (Bool × Bool) × (Bool × Bool) ≃ (Fin 4 → Bool) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2]
          invFun := fun σ => ((σ 0, σ 1), (σ 2, σ 3))
          left_inv := fun _ => rfl
          right_inv := fun σ => by ext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      change ((f ![true, true, true, true] + f ![true, true, true, false]) +
          (f ![true, true, false, true] + f ![true, true, false, false])) +
        ((f ![true, false, true, true] + f ![true, false, true, false]) +
          (f ![true, false, false, true] + f ![true, false, false, false])) +
        (((f ![false, true, true, true] + f ![false, true, true, false]) +
          (f ![false, true, false, true] + f ![false, true, false, false])) +
        ((f ![false, false, true, true] + f ![false, false, true, false]) +
          (f ![false, false, false, true] + f ![false, false, false, false]))) = _
      ring
    change (∑ σ : Fin 4 → Bool, _) = 5
    rw [hsum]
    have hprod : ∀ σ : Fin 4 → Bool,
        (∏ e : Fin k4Graph.edges.length,
          edgeWeight (0 : ℂ) 1 1 (assignAt k4Graph σ k4Graph.edges[e.val].1)
            (assignAt k4Graph σ k4Graph.edges[e.val].2)) =
        edgeWeight 0 1 1 (σ 0) (σ 1) * edgeWeight 0 1 1 (σ 0) (σ 2) *
        edgeWeight 0 1 1 (σ 0) (σ 3) * edgeWeight 0 1 1 (σ 1) (σ 2) *
        edgeWeight 0 1 1 (σ 1) (σ 3) * edgeWeight 0 1 1 (σ 2) (σ 3) := by
      intro σ
      have ha0 : assignAt k4Graph σ 0 = σ 0 := assignAt_getElem k4Graph hP.1.1 σ ⟨0, by decide⟩
      have ha1 : assignAt k4Graph σ 1 = σ 1 := assignAt_getElem k4Graph hP.1.1 σ ⟨1, by decide⟩
      have ha2 : assignAt k4Graph σ 2 = σ 2 := assignAt_getElem k4Graph hP.1.1 σ ⟨2, by decide⟩
      have ha3 : assignAt k4Graph σ 3 = σ 3 := assignAt_getElem k4Graph hP.1.1 σ ⟨3, by decide⟩
      change (∏ e : Fin 6, edgeWeight (0 : ℂ) 1 1
        (assignAt k4Graph σ k4Graph.edges[e.val].1)
        (assignAt k4Graph σ k4Graph.edges[e.val].2)) = _
      rw [Fin.prod_univ_six]
      change edgeWeight 0 1 1 (assignAt k4Graph σ 0) (assignAt k4Graph σ 1) *
        edgeWeight 0 1 1 (assignAt k4Graph σ 0) (assignAt k4Graph σ 2) *
        edgeWeight 0 1 1 (assignAt k4Graph σ 0) (assignAt k4Graph σ 3) *
        edgeWeight 0 1 1 (assignAt k4Graph σ 1) (assignAt k4Graph σ 2) *
        edgeWeight 0 1 1 (assignAt k4Graph σ 1) (assignAt k4Graph σ 3) *
        edgeWeight 0 1 1 (assignAt k4Graph σ 2) (assignAt k4Graph σ 3) = _
      rw [ha0, ha1, ha2, ha3]
    simp_rw [hprod]
    simp
    norm_num
  refine ⟨hP, rfl, rfl, ?_, ?_⟩
  · rw [hol3_of_isReg3Graph hP.1, hRaw]
  · rw [hol3Plane_of_isPlaneReg3 hP, hRaw]

/-- Non-vacuity across all three complexity regimes of `theorem_main_intro`:
1. `(a, b) = (1, 1)` is tractable on general 3-regular multigraphs (`X = 1`);
2. `(a, b) = (2, 2)` is `#P`-hard on general 3-regular multigraphs yet tractable on planar
   3-regular multigraphs (`X³ = Z`, `X = 4 ∉ {0, ±1}`);
3. `(a, b) = (2, 3)` (real) and `(a, b) = (i, 2)` (non-real complex) are `#P`-hard even on planar
   3-regular multigraphs. -/
theorem hol3_regimes_nonvacuous :
    BSSPolyTime ℂ encGraph (hol3 1 1) ∧
    (BSSSharpPHard encGraph (hol3 2 2) ∧
      BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane 2 2)) ∧
    BSSSharpPHard encGraphRotationCertificate (hol3Plane 2 3) ∧
    BSSSharpPHard encGraphRotationCertificate (hol3Plane Complex.I 2) := by
  refine ⟨(theorem_main_intro 1 1).1 (Or.inl (by norm_num)),
    ⟨(theorem_main_intro 2 2).2.1 (by norm_num),
      (theorem_main_intro 2 2).2.2.1 (Or.inr (by norm_num))⟩,
    (theorem_main_intro 2 3).2.2.2 (by norm_num),
    (theorem_main_intro Complex.I 2).2.2.2 ?_⟩
  rintro ((h1 | ⟨h0, _⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩) | hPl)
  · have := congrArg Complex.im h1; simp at this
  · have := congrArg Complex.im h0; simp at this
  · have := congrArg Complex.im hm1; simp at this
  · have := congrArg Complex.im hm1; simp at this
  · have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have h1 := congrArg Complex.re hPl
    have hlhs : (Complex.I * 2) ^ 3 = -(8 * Complex.I) := by
      calc (Complex.I * 2) ^ 3 = 8 * Complex.I ^ 3 := by ring
        _ = -(8 * Complex.I) := by rw [hI3]; ring
    have hrhs : ((Complex.I ^ 3 + 2 ^ 3) / 2) ^ 2 = (63 / 4 : ℂ) - 4 * Complex.I := by
      rw [hI3]; linear_combination (1 / 4 : ℂ) * Complex.I_sq
    rw [hlhs, hrhs] at h1
    simp at h1
    norm_num at h1

end Papers.arxiv_1001_0464
