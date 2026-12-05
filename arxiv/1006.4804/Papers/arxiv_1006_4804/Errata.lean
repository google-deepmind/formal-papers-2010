module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yimin Yan, "The General Solutions of Linear ODE and Riccati Equation by Integral Series",
arXiv:1006.4804v4 (staged 2011-08-15), https://arxiv.org/abs/1006.4804v4. Original paper
copyright (c) 2011 Yimin Yan, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PeanoBaker.RiccatiMobius

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1006_4804.IntegralSeries

/-!
# Formal Counterexamples and Repaired Statements for `arXiv:1006.4804v4`

This module provides machine-checked counterexamples on genuine `Matrix` carriers (satisfying all
standing boundedness and integrability hypotheses) documenting statement discrepancies in
Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation by Integral Series*
(`arXiv:1006.4804v4`, `LODE-dan.tex`), together with verification of
the repaired statements:

1. **Theorem 2.2 (Eqs. (6)–(10)) and Eq. (40)**:
   - `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_blowup`: without an invertibility
     hypothesis on the Radon denominator `W₂(x)` (`radonRightBot`) / `U₂(x)` (`radonLeftSnd`),
     global solutions on `[0, b]` need not exist under constant (hence bounded and integrable)
     coefficients, shown by both a rational blow-up (`A = B = Q = 0`, `P = 1`, `W₀ = -1`, singular
     at `x = 1`) and a trigonometric blow-up (`A = B = 0`, `P = 1`, `Q = -1`, `W₀ = 0`, singular
     at `x = π / 2`). Repaired by `Matrix.exists_isMatrixRiccatiSolOn_iff_forall_isUnit`.
   - `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_initial_block` &
     `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_rectangular`: in Eq. (10)
     and Eq. (40), the initial row block is written `[I, W₀]` rather than `[W₀, I_n]`; for
     `W₀ = 2 • 1` and zero coefficients, `[I, W₀]` gives `U₂⁻¹ U₁ = (1 / 2) • 1 ≠ W₀` (and fails
     column-dimension matching for rectangular `n ≠ m`), whereas `[W₀, I_n]`
     (`Matrix.radonLeftMat`) satisfies `U₂⁻¹ U₁ = W₀`.
2. **Theorem 4.1 (Eqs. (48)–(50)) and proof Eq. (61) (lines 762–766)**:
   - `Papers.arxiv_1006_4804.Matrix.erratum_r_ps_Y_nonexistence`: a particular zero-initial-value
     solution `Y` need not exist globally on `[0, b]` without a small-interval or
     denominator-invertibility hypothesis (`A = B = 0`, `P = 1`, `Q = -1` on `[0, 2]`).
   - `Papers.arxiv_1006_4804.Matrix.erratum_r_ps_singular_nonzero`: non-invertibility of
     `I_m + (∫₀ˣ R(t) dt) W₀` does not require it to vanish identically (Eq. (61), lines 762–766),
     shown in both `1 × 1` (`M(x) = (1 - x) • 1`, `M(0) = 1 ≠ 0`, `M(1) = 0`) and `1 × 2`
     (`(1 + (∫₀ˣ R) W₀).det = 1` at `x = 0` and `0` at `x = 1`). Repaired by
     `Matrix.exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius`.
3. **Proof Eqs. (15)–(16) (lines 315–322 inside proof of Theorem 3.1(2))**:
   - `Papers.arxiv_1006_4804.Matrix.erratum_able_omits_integral_and_initial`: Eqs. (15)–(16)
     write `W' = B W → det W = exp (tr B)`, omitting both the integral `∫₀ˣ` in the exponent
     (witnessed by `B = 1`, `W(x) = exp(x) • 1` at `x = 2`) and the initial determinant factor
     `det W(0)` (witnessed by `W(x) = 2 exp(x) • 1` even at `x = 1` and `x = 0`), while both
     witnesses satisfy the repaired formula `Matrix.abel_formula_det`.

## Main declarations

* `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_blowup`
* `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_initial_block`
* `Papers.arxiv_1006_4804.Matrix.erratum_th_Riccati_dual_rectangular`
* `Papers.arxiv_1006_4804.Matrix.erratum_r_ps_Y_nonexistence`
* `Papers.arxiv_1006_4804.Matrix.erratum_r_ps_singular_nonzero`
* `Papers.arxiv_1006_4804.Matrix.erratum_able_omits_integral_and_initial`

## Source correspondence

* `LODE-dan.tex`:
  - Section 2 Theorem 2.2 (Eqs. (6)–(10)) and Section 4.1 Eq. (40):
    `Matrix.erratum_th_Riccati_blowup`, `Matrix.erratum_th_Riccati_dual_initial_block`,
    `Matrix.erratum_th_Riccati_dual_rectangular`.
  - Section 3.1 proof Eqs. (15)–(16):
    `Matrix.erratum_able_omits_integral_and_initial`.
  - Section 4.2 Theorem 4.1 (Eqs. (48)–(50)) and proof Eq. (61):
    `Matrix.erratum_r_ps_Y_nonexistence`, `Matrix.erratum_r_ps_singular_nonzero`.

## Formalization notes

* All statement discrepancies and missing hypotheses above are formally verified by explicit
  counterexamples in this module.
-/

public section

namespace Papers.arxiv_1006_4804

open Filter MeasureTheory Set
open scoped Interval _root_.Matrix _root_.Matrix.Norms.Operator Nat Topology

noncomputable section

namespace Matrix

open _root_.Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Discrepancies in Theorem 2.2 and Eq. (40) -/

section ThRiccatiErrata

private lemma dysonSeries_zero_path {m : Type*} [Fintype m] [DecidableEq m] (t : ℝ) :
    TauCeti.dysonSeries (fun _ : ℝ ↦ (0 : Matrix m m ℝ)) t = 1 := by
  rw [PeanoBaker.dysonSeries_eq_tsum_dysonTerm, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [TauCeti.dysonTerm_succ]

private lemma dysonSeriesLeft_zero_path {m : Type*} [Fintype m] [DecidableEq m] (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ (0 : Matrix m m ℝ)) t = 1 := by
  rw [PeanoBaker.dysonSeriesLeft_eq_tsum_dysonTermLeft, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [PeanoBaker.dysonTermLeft_succ]

private lemma dysonSeriesLeft_trigRadon (x : ℝ) :
    TauCeti.dysonSeriesLeft
        (radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
          (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)) x =
      Real.cos x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) +
        Real.sin x • _root_.Matrix.fromBlocks 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 := by
  let J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := _root_.Matrix.fromBlocks 0 (-1) 1 0
  let Φ : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun t ↦ Real.cos t • 1 + Real.sin t • J
  have hbr : radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) = fun _ ↦ J := by
    ext _ (i | i) (j | j) <;> simp [J]
  have hm_cont : Continuous (radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hbr]
    exact continuous_const
  have hJ2 : J * J = -1 := by
    simp [J, _root_.Matrix.fromBlocks_multiply, ← _root_.Matrix.fromBlocks_one,
      _root_.Matrix.fromBlocks_neg]
  have hΦ_deriv : ∀ t : ℝ,
      HasDerivAt Φ (radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) t * Φ t) t := by
    intro t
    refine (((Real.hasDerivAt_cos t).smul_const 1).add
      ((Real.hasDerivAt_sin t).smul_const J)).congr_deriv ?_
    rw [hbr]
    dsimp only [Φ]
    rw [_root_.Matrix.mul_add, _root_.Matrix.mul_smul, _root_.Matrix.mul_smul,
      _root_.Matrix.mul_one, hJ2, smul_neg, neg_smul, add_comm]
  have heq := (TauCeti.eq_dysonSeriesLeft_mul hm_cont hΦ_deriv x).symm
  simpa [Φ] using heq

/-- **Statement discrepancy 1(a) — finite-time blow-up in Theorem 2.2 (Eqs. (6)–(10))**:
Theorem 2.2 asserts existence of a solution `W = W₁ W₂⁻¹ = U₂⁻¹ U₁`
on `[0, b]` for arbitrary bounded integrable coefficients `A, B, P, Q` and arbitrary `W₀`, without
requiring invertibility of the denominator block `W₂(x)` (`radonRightBot`) or `U₂(x)`
(`radonLeftSnd`) throughout `[0, b]`. Both constant-coefficient `1 × 1` examples on `[0, 2]` below
violate global existence:
1. Rational blow-up (`A = B = Q = 0`, `P = 1`, `W₀ = -1`): `radonRightBot` vanishes at `x = 1`,
   `radonLeftSnd` is non-invertible at `x = 1`, and no Carathéodory solution exists on `[0, 2]` (or
   even `[0, 1]`).
2. Trigonometric blow-up (`A = B = 0`, `P = 1`, `Q = -1`, `W₀ = 0`): `radonRightBot` vanishes at
   `x = π / 2 ∈ [0, 2]`, `radonLeftSnd` is non-invertible at `x = π / 2`, and no Carathéodory
   solution exists on `[0, 2]`. -/
theorem erratum_th_Riccati_blowup :
    (PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 ∧
      PeanoBaker.IsBoundedIntegrableOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 ∧
      PeanoBaker.IsBoundedIntegrableOn (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2) ∧
    (radonRightBot (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) 1 = 0 ∧
      ¬ IsUnit (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) 1) ∧
      (¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        W 0 = -1 ∧ IsMatrixRiccatiSolOn 0 0 1 0 W 2)) ∧
    (radonRightBot (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1) 0 (Real.pi / 2) = 0 ∧
      ¬ IsUnit (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1) 0 (Real.pi / 2)) ∧
      (¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        W 0 = 0 ∧ IsMatrixRiccatiSolOn 0 0 1 (-1) W 2)) := by
  have h0b : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h1b : PeanoBaker.IsBoundedIntegrableOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hm1b : PeanoBaker.IsBoundedIntegrableOn (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    h1b.neg
  have hbot1 : radonRightBot (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) 1 = 0 := by
    have hbr : radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 =
        fun _ ↦ _root_.Matrix.fromBlocks 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := rfl
    have hE : TauCeti.dysonSeriesLeft
        (radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
          (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0) 1 =
        _root_.Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 := by
      rw [hbr]
      have hnil := dysonSeriesLeft_fromBlocks_zero_zero_zero
        (R := (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)) h1b (by norm_num : (1 : ℝ) ∈ Icc 0 2)
      simpa using hnil
    rw [radonRightBot_def, radonRightMat_def, hE, _root_.Matrix.fromBlocks_mul_fromRows,
      _root_.Matrix.toRows₂_fromRows]
    simp
  have hnot_snd1 : ¬ IsUnit (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 (-1) 1) := by
    rw [isUnit_radonLeftSnd_iff_isUnit_radonRightBot (-1) h0b h0b h1b h0b (by norm_num), hbot1]
    exact not_isUnit_zero
  have hno1 : ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      W 0 = -1 ∧ IsMatrixRiccatiSolOn 0 0 1 0 W 2 := by
    intro ⟨W, hW0, hW⟩
    have hiff := (exists_isMatrixRiccatiSolOn_iff_forall_isUnit (b := 2) (x₀ := 2)
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) h0b h0b h1b h0b (by norm_num)).mp ⟨W, hW0, hW⟩
    have hu := hiff 1 (by norm_num)
    rw [hbot1] at hu
    exact not_isUnit_zero hu
  have hpi_mem : Real.pi / 2 ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
  have hbot2 : radonRightBot (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1) 0 (Real.pi / 2) = 0 := by
    ext i j
    simp [radonRightBot_def, radonRightMat_def, dysonSeriesLeft_trigRadon, Real.cos_pi_div_two,
      _root_.Matrix.fromBlocks_mul_fromRows]
  have hnot_snd2 : ¬ IsUnit (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
      (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (-1) 0 (Real.pi / 2)) := by
    rw [isUnit_radonLeftSnd_iff_isUnit_radonRightBot 0 h0b h0b h1b hm1b hpi_mem, hbot2]
    exact not_isUnit_zero
  have hno2 : ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      W 0 = 0 ∧ IsMatrixRiccatiSolOn 0 0 1 (-1) W 2 :=
    tanBlowup_smoothGlobal_riccatiWitness.1
  exact ⟨⟨h0b, h1b, hm1b⟩, ⟨hbot1, hnot_snd1, hno1⟩, ⟨hbot2, hnot_snd2, hno2⟩⟩

/-- **Statement discrepancy 1(b) — swapped dual initial row block in Eq. (10) and Eq. (40)**:
Eq. (10) writes `[U₁, U₂] = [I, W₀] * ℱ[[-B, P], [Q, -A]]`
and `W = U₂⁻¹ * U₁` (and Eq. (40) writes the derivative directly as `[I, W₀] * [[-B, P], [Q, -A]]`
rather than `[U₁, U₂] * [[-B, P], [Q, -A]]`). For `n = m = Fin 1`, `A = B = P = Q = 0`, and
`W₀ = 2 • 1`, multiplying `[I, W₀]` by `ℱ[radonBlockLeft]` yields `U₁ = 1`, `U₂ = W₀`, and
`U₂⁻¹ U₁ = (1 / 2) • 1 ≠ W₀` on `[0, 1]`, whereas the dimensionally consistent initial row
`[W₀, I_n]` (`Matrix.radonLeftMat`) yields `U₂⁻¹ U₁ = W₀` on `[0, 1]`. -/
theorem erratum_th_Riccati_dual_initial_block :
    let W₀ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let U_lit : ℝ → Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun x ↦
      _root_.Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) W₀ *
        TauCeti.dysonSeries (radonBlockLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 0 0) x
    (∀ x ∈ Icc (0 : ℝ) 1,
      (U_lit x).toCols₁ = 1 ∧ (U_lit x).toCols₂ = W₀ ∧
        (U_lit x).toCols₂⁻¹ * (U_lit x).toCols₁ = (1 / 2 : ℝ) • 1 ∧
        (U_lit x).toCols₂⁻¹ * (U_lit x).toCols₁ ≠ W₀) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 W₀ x)⁻¹ *
          radonLeftFst 0 0 0 0 W₀ x = W₀ := by
  intro W₀ U_lit
  have hzero_block :
      radonBlockLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
          (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
        fun _ : ℝ ↦ (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    ext _ (i | i) (j | j) <;> simp
  have hF : ∀ x : ℝ,
      TauCeti.dysonSeries (radonBlockLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 0) x = 1 :=
    fun x ↦ by rw [hzero_block]; exact dysonSeries_zero_path x
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hU : U_lit x = _root_.Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) W₀ := by
      simp [U_lit, hF]
    have h1 : (U_lit x).toCols₁ = 1 := by rw [hU, _root_.Matrix.toCols₁_fromCols]
    have h2 : (U_lit x).toCols₂ = W₀ := by rw [hU, _root_.Matrix.toCols₂_fromCols]
    have hinv : (U_lit x).toCols₂⁻¹ * (U_lit x).toCols₁ = (1 / 2 : ℝ) • 1 := by
      rw [h1, h2, _root_.Matrix.mul_one]
      ext i j
      simp [W₀, _root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
    have hne : (U_lit x).toCols₂⁻¹ * (U_lit x).toCols₁ ≠ W₀ := by
      rw [hinv]
      intro heq
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
      simp [W₀] at h00
      norm_num at h00
    exact ⟨h1, h2, hinv, hne⟩
  · have hL : radonLeftMat (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 W₀ x =
        _root_.Matrix.fromCols W₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [radonLeftMat_def, hF]
    rw [radonLeftSnd_def, radonLeftFst_def, hL, _root_.Matrix.toCols₂_fromCols,
      _root_.Matrix.toCols₁_fromCols]
    simp

/-- **Rectangular dimension check for Eq. (10)**: for `n = Fin 1`, `m = Fin 2`, and `n ≠ m`,
`Matrix.fromCols W₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)` (`Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ`) matches the
`Fin 2 ⊕ Fin 1` domain of `radonBlockLeft` and recovers `W₀` via `U₂⁻¹ U₁`, whereas the swapped
block `Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) W₀` has type
`Matrix (Fin 1) (Fin 1 ⊕ Fin 2) ℝ`, whose column index does not match `radonBlockLeft`'s
`Fin 2 ⊕ Fin 1` index. -/
theorem erratum_th_Riccati_dual_rectangular (W₀ : Matrix (Fin 1) (Fin 2) ℝ) (x : ℝ) :
    (radonLeftSnd (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 0 W₀ x)⁻¹ *
      radonLeftFst 0 0 0 0 W₀ x = W₀ := by
  have hzero_block : radonBlockLeft (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      fun _ : ℝ ↦ (0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) := by
    ext _ (i | i) (j | j) <;> simp
  have hL : radonLeftMat (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 0 W₀ x =
      _root_.Matrix.fromCols W₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [radonLeftMat_def, hzero_block, dysonSeries_zero_path]
  rw [radonLeftSnd_def, radonLeftFst_def, hL, _root_.Matrix.toCols₂_fromCols,
    _root_.Matrix.toCols₁_fromCols]
  simp

end ThRiccatiErrata

/-! ### 2. Discrepancies in Theorem 4.1 and proof Eq. (61) (lines 762–766) -/

section MobiusRiccatiErrata

/-- **Statement discrepancy 2(a) — non-existence of the particular solution `Y` in Theorem 4.1
(Eqs. (48)–(50))**: Theorem 4.1 assumes the existence of a
zero-initial-value solution `Y` (`Y(0) = 0`) on `[0, b]` for arbitrary bounded integrable
coefficients `A, B, P, Q` (via Theorem 2.2). For constant (hence bounded and
integrable) coefficients `A = B = 0`, `P = 1`, `Q = -1` on `[0, 2]`, no Carathéodory solution `Y`
with `Y 0 = 0` exists on `[0, 2]`. -/
theorem erratum_r_ps_Y_nonexistence :
    (PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 ∧
      PeanoBaker.IsBoundedIntegrableOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 ∧
      PeanoBaker.IsBoundedIntegrableOn (-1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2) ∧
    ¬ ∃ Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      Y 0 = 0 ∧ IsMatrixRiccatiSolOn 0 0 1 (-1) Y 2 :=
  ⟨erratum_th_Riccati_blowup.1, tanBlowup_smoothGlobal_riccatiWitness.1⟩

/-- **Statement discrepancy 2(b) — non-invertibility of `I_m + (∫₀ˣ R(t) dt) W₀` without identical
vanishing (Theorem 4.1, Eqs. (48)–(50), and proof Eq. (61), lines 762–766)**: Eq. (61) and lines
762–766 assert that `M(x) := I_m + (∫₀ˣ R(t) dt) W₀` must be invertible on `[0, b]` because
otherwise `M ≡ 0`, "which is clearly impossible". Both `1 × 1` and `1 × 2` constant-coefficient
examples below with `Y = 0` on `[0, 2]` have `M(0) = I_m ≠ 0` yet `M(1)` singular (and no
Carathéodory solution `W` with `W 0 = W₀` on `[0, 2]`):
1. Scalar `1 × 1` (`A = B = Q = 0`, `P = 1`, `W₀ = -1`, `Y = 0`): `M(x) = (1 - x) • 1` satisfies
   `M(0) = 1 ≠ 0` while `M(1) = 0`, so `¬ IsUnit (M 1)` and no solution exists on `[0, 2]`.
2. Rectangular `1 × 2` (`A = B = Q = 0`, `P = [[1], [0]]`, `W₀ = [[-1, 1]]`, `Y = 0`):
   `M_rect(0) = 1` has determinant `1 ≠ 0` while `(M_rect 1).det = 0`, so `¬ IsUnit (M_rect 1)` and
   no solution exists on `[0, 2]`. -/
theorem erratum_r_ps_singular_nonzero :
    let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦
      1 + (∫ t in (0 : ℝ)..x,
        riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 t) * (-1)
    let P_rect : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ _root_.Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W₀_rect : Matrix (Fin 1) (Fin 2) ℝ :=
      _root_.Matrix.of fun _ j ↦ if j = 0 then -1 else 1
    let M_rect : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      1 + (∫ t in (0 : ℝ)..x,
        riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P_rect 0 t) * W₀_rect
    (∀ x : ℝ, M x = (1 - x) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      M 0 = 1 ∧ M 0 ≠ 0 ∧ M 1 = 0 ∧ ¬ IsUnit (M 1) ∧
      (¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        W 0 = -1 ∧ IsMatrixRiccatiSolOn 0 0 1 0 W 2) ∧
      (M_rect 0 = 1 ∧ (M_rect 0).det = 1 ∧ M_rect 0 ≠ 0 ∧
        (M_rect 1).det = 0 ∧ ¬ IsUnit (M_rect 1) ∧
        ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 2) ℝ,
          W 0 = W₀_rect ∧ IsMatrixRiccatiSolOn 0 0 P_rect 0 W 2) := by
  intro M P_rect W₀_rect M_rect
  have hR_scalar : ∀ t : ℝ,
      riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 t = 1 := fun t ↦ by
    rw [riccatiMobiusKernel_def]
    simp only [Pi.zero_apply, Pi.one_apply, _root_.Matrix.mul_zero, _root_.Matrix.zero_mul,
      add_zero, sub_zero, neg_zero]
    rw [dysonSeries_zero_path, dysonSeriesLeft_zero_path]
    simp
  have hM_eq : ∀ x : ℝ, M x = (1 - x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    calc M x
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (∫ _ in (0 : ℝ)..x, (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-1) := by
          simp_rw [M, hR_scalar]
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-1) := by
          rw [intervalIntegral.integral_const, sub_zero]
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ) - x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          rw [smul_mul_assoc, one_mul, smul_neg, ← sub_eq_add_neg]
      _ = (1 - x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          rw [sub_smul, one_smul]
  have hM0 : M 0 = 1 := by simp [hM_eq]
  have hM0_ne : M 0 ≠ 0 := by rw [hM0]; exact one_ne_zero
  have hM1 : M 1 = 0 := by simp [hM_eq]
  have hM1_not_unit : ¬ IsUnit (M 1) := by rw [hM1]; exact not_isUnit_zero
  have hR_rect : ∀ t : ℝ,
      riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P_rect 0 t = P_rect t := fun t ↦ by
    rw [riccatiMobiusKernel_def]
    simp only [Pi.zero_apply, _root_.Matrix.mul_zero, _root_.Matrix.zero_mul, add_zero, sub_zero,
      neg_zero]
    rw [dysonSeries_zero_path, dysonSeriesLeft_zero_path]
    simp
  have hMr0 : M_rect 0 = 1 := by simp [M_rect]
  have hMr0_det : (M_rect 0).det = 1 := by rw [hMr0, _root_.Matrix.det_one]
  have hMr0_ne : M_rect 0 ≠ 0 := by rw [hMr0]; exact one_ne_zero
  have hint_rect1 : (∫ t in (0 : ℝ)..1,
      riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P_rect 0 t) = P_rect 0 := by
    have hfun : (fun t : ℝ ↦
        riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P_rect 0 t) =
          fun _ ↦ P_rect 0 := by
      ext t; rw [hR_rect]
    rw [hfun, intervalIntegral.integral_const]
    simp
  have hMr1_det : (M_rect 1).det = 0 := by
    dsimp only [M_rect]
    rw [hint_rect1, _root_.Matrix.det_fin_two]
    simp [P_rect, W₀_rect, _root_.Matrix.mul_apply]
  have hMr1_not_unit : ¬ IsUnit (M_rect 1) := by
    intro hu
    exact ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hMr1_det
  have h0_11 : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h0_22 : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hP_b : PeanoBaker.IsBoundedIntegrableOn P_rect 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hno_rect : ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 2) ℝ,
      W 0 = W₀_rect ∧ IsMatrixRiccatiSolOn 0 0 P_rect 0 W 2 := by
    intro ⟨W, hW0, hW⟩
    have hY0 : IsMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P_rect 0 0 2 :=
      (isMatrixRiccatiSolOn_zero_iff_ae_zero (by norm_num)).mpr EventuallyEq.rfl
    have hiff := (exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius
      (Y := (0 : ℝ → Matrix (Fin 1) (Fin 2) ℝ)) W₀_rect h0_11 h0_22 hP_b
      (by norm_num : (2 : ℝ) ∈ Icc 0 2) rfl hY0).mp ⟨W, hW0, hW⟩
    exact hMr1_not_unit (hiff 1 (by norm_num))
  exact ⟨hM_eq, hM0, hM0_ne, hM1, hM1_not_unit, erratum_th_Riccati_blowup.2.1.2.2,
    ⟨hMr0, hMr0_det, hMr0_ne, hMr1_det, hMr1_not_unit, hno_rect⟩⟩

end MobiusRiccatiErrata

/-! ### 3. Discrepancy in proof Eqs. (15)–(16) (lines 315–322) -/

section AbelFormulaErratum

/-- **Statement discrepancy 3 — omitted integral and initial determinant in Eqs. (15)–(16)
(lines 315–322)**: in the proof of Theorem 3.1(2), Eqs. (15)–(16) state that
`W' = B * W` implies `det W = exp (tr B)`, omitting both the integral `∫₀ˣ` in the exponent and the
initial determinant factor `det W(0)`. For `n = Fin 1` and `B = 1`:
1. Omitting `∫₀ˣ`: `W₁(x) = Real.exp x • 1` satisfies `W₁' = B * W₁` and `W₁(0) = 1`, yet
   `(W₁ 2).det = Real.exp 2 ≠ Real.exp 1 = Real.exp B.trace`.
2. Omitting `det W(0)` (even at `x = 1`): `W₂(x) = (2 * Real.exp x) • 1` satisfies `W₂' = B * W₂`,
   yet `(W₂ 1).det = 2 * Real.exp 1 ≠ Real.exp 1 = Real.exp B.trace` and
   `(W₂ 0).det = 2 ≠ Real.exp 1`.
Both witnesses satisfy the repaired formula `Matrix.abel_formula_det`:
`(W x).det = Real.exp (∫ t in 0..x, B.trace) * (W 0).det`. -/
theorem erratum_able_omits_integral_and_initial :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ Real.exp x • 1
    let W₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ (2 * Real.exp x) • 1
    ((∀ x : ℝ, HasDerivAt W₁ (B * W₁ x) x) ∧ W₁ 0 = 1 ∧
        (W₁ 2).det ≠ Real.exp B.trace ∧
        ∀ x ∈ Icc (0 : ℝ) 2,
          (W₁ x).det = Real.exp (∫ _ in (0 : ℝ)..x, B.trace) * (W₁ 0).det) ∧
      ((∀ x : ℝ, HasDerivAt W₂ (B * W₂ x) x) ∧
        (W₂ 1).det ≠ Real.exp B.trace ∧
        (W₂ 0).det ≠ Real.exp B.trace ∧
        ∀ x ∈ Icc (0 : ℝ) 2,
          (W₂ x).det = Real.exp (∫ _ in (0 : ℝ)..x, B.trace) * (W₂ 0).det) := by
  intro B W₁ W₂
  have hd1 : ∀ x : ℝ, HasDerivAt W₁ (B * W₁ x) x := fun x ↦ by
    have h := (Real.hasDerivAt_exp x).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
    simpa only [W₁, B, _root_.Matrix.one_mul] using h
  have hW1_0 : W₁ 0 = 1 := by simp [W₁]
  have htrB : B.trace = 1 := by simp [B]
  have hW1_2_ne : (W₁ 2).det ≠ Real.exp B.trace := by
    simp only [W₁, _root_.Matrix.det_smul, Fintype.card_fin, pow_one, _root_.Matrix.det_one,
      mul_one, htrB]
    exact ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))
  have hW1_rep : ∀ x ∈ Icc (0 : ℝ) 2,
      (W₁ x).det = Real.exp (∫ _ in (0 : ℝ)..x, B.trace) * (W₁ 0).det := fun x hx ↦
    abel_formula_det (B := fun _ ↦ B) (W := W₁) (b := 2) (by norm_num) continuousOn_const
      (fun t _ ↦ (hd1 t).hasDerivWithinAt) hx
  have hd2 : ∀ x : ℝ, HasDerivAt W₂ (B * W₂ x) x := fun x ↦ by
    have h :=
      ((Real.hasDerivAt_exp x).const_mul 2).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
    simpa only [W₂, B, _root_.Matrix.one_mul] using h
  have hW2_1_ne : (W₂ 1).det ≠ Real.exp B.trace := by
    simp only [W₂, _root_.Matrix.det_smul, Fintype.card_fin, pow_one, _root_.Matrix.det_one,
      mul_one, htrB]
    linarith [Real.exp_pos 1]
  have hW2_0_ne : (W₂ 0).det ≠ Real.exp B.trace := by
    simp only [W₂, Real.exp_zero, mul_one, _root_.Matrix.det_smul, Fintype.card_fin, pow_one,
      _root_.Matrix.det_one, htrB]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hW2_rep : ∀ x ∈ Icc (0 : ℝ) 2,
      (W₂ x).det = Real.exp (∫ _ in (0 : ℝ)..x, B.trace) * (W₂ 0).det := fun x hx ↦
    abel_formula_det (B := fun _ ↦ B) (W := W₂) (b := 2) (by norm_num) continuousOn_const
      (fun t _ ↦ (hd2 t).hasDerivWithinAt) hx
  exact ⟨⟨hd1, hW1_0, hW1_2_ne, hW1_rep⟩, ⟨hd2, hW2_1_ne, hW2_0_ne, hW2_rep⟩⟩

end AbelFormulaErratum

end Matrix

end

end Papers.arxiv_1006_4804

end
