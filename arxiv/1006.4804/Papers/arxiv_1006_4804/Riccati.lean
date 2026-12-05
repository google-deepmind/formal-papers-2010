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

/-!
# Rectangular Matrix Riccati Equations via Dual Radon Equivalence and Möbius Superposition

This module formalizes Section 2 (Theorem 2.2, Eqs. (6)–(10)) and Section 4 (Eqs. (31)–(62),
Theorem 4.1) of Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation by Integral
Series* (`arXiv:1006.4804v4`), built directly upon the reusable matrix Riccati theory in
`PaperLib.Analysis.ODE.PeanoBaker.MatrixRiccati` and
`PaperLib.Analysis.ODE.PeanoBaker.RiccatiMobius`:

1. **Repaired Theorem 2.2 (dual Radon linearization, local existence, global iff
   characterization, and classical $C^1$ regularity)**:
   - `Papers.arxiv_1006_4804.Matrix.th_Riccati_local`: given `0 < b` and bounded integrable
     `A, B, P, Q` on `[0, b]`, there exists `δ ∈ Ioc 0 b` on which both Radon denominators
     `W₂ = radonRightBot A B P Q W₀` and `U₂ = radonLeftSnd A B P Q W₀` are invertible,
     `W₁ * W₂⁻¹ = U₂⁻¹ * U₁` solves the matrix Riccati equation with initial value `W₀`, and is the
     unique Carathéodory solution on `[0, δ]`.
   - `Papers.arxiv_1006_4804.Matrix.th_Riccati_radon_iff`: full Carathéodory equivalence on
     `[0, x₀]` (`x₀ ∈ [0, b]`) with invertibility of `W₂` (equivalently `U₂`), algebraic
     compatibility `U₂ * W₁ - U₁ * W₂ = 0`, trace-determinant link
     `det U₂ = exp(-∫ (tr A + tr B)) * det W₂`, and uniqueness of both quotients `W₁ * W₂⁻¹` and
     `U₂⁻¹ * U₁`.
   - `Papers.arxiv_1006_4804.Matrix.th_Riccati_classical`: classical `C¹`
     (`IsClassicalMatrixRiccatiSolOn`) existence, dual representation, and uniqueness on `[0, x₀]`
     when `A, B, P, Q` are continuous and `W₂` is invertible on `[0, x₀]`.
2. **Repaired Theorem 4.1 (particular-solution Möbius superposition and zero-forcing dichotomy)**:
   - `Papers.arxiv_1006_4804.Matrix.th_r_ps_mobius_iff`: given a Carathéodory solution `Y` on
     `[0, x₀]` with `Y(0) = 0` and Möbius kernel `R = riccatiMobiusKernel A B P Y`, existence on
     `[0, x₀]` with `W(0) = W₀` is equivalent to invertibility of `1 + (∫₀ˣ R) * W₀` (equivalently
     `1 + W₀ * ∫₀ˣ R`) on `[0, x₀]`, and the unique solution equals both Möbius forms (and is `C¹`
     when `A, B, P, Q` are continuous).
   - `Papers.arxiv_1006_4804.Matrix.th_r_ps_zero_dichotomy`: `0` solves the Riccati equation on
     `[0, x₀]` iff `Q = 0` a.e. (and iff `EqOn Q 0 (Icc 0 x₀)` when `0 < x₀` and `Q` is
     continuous).
3. **Nondegenerate rectangular and trigonometric witnesses**:
   - `Papers.arxiv_1006_4804.Matrix.rect_global_riccati_witness`: non-constant `1 × 2` global
     solution uniting `th_Riccati_classical` and `th_r_ps_mobius_iff`.
   - `Papers.arxiv_1006_4804.Matrix.tanBlowup_smoothGlobal_witness`: blow-up of `Y = -tan x` vs.
     smooth global solution `(cos x - sin x) / (cos x + sin x)` on `[0, 2]`.

## Main declarations

* `Papers.arxiv_1006_4804.Matrix.th_Riccati_local`,
  `Papers.arxiv_1006_4804.Matrix.th_Riccati_radon_iff`,
  `Papers.arxiv_1006_4804.Matrix.th_Riccati_classical`.
* `Papers.arxiv_1006_4804.Matrix.th_r_ps_mobius_iff`,
  `Papers.arxiv_1006_4804.Matrix.th_r_ps_zero_dichotomy`.
* `Papers.arxiv_1006_4804.Matrix.rect_global_riccati_witness`,
  `Papers.arxiv_1006_4804.Matrix.tanBlowup_smoothGlobal_witness`.

## Source correspondence

* `LODE-dan.tex`:
  - Section 2 (Theorem 2.2, Eqs. (6)–(10)) and Section 4.1 (Eqs. (32)–(47)):
    `Matrix.th_Riccati_local`, `Matrix.th_Riccati_radon_iff`, `Matrix.th_Riccati_classical`.
  - Section 4.2 (Theorem 4.1, Eqs. (48)–(62)):
    `Matrix.th_r_ps_mobius_iff`, `Matrix.th_r_ps_zero_dichotomy`.

## Formalization notes

* **Missing local-invertibility / non-blow-up hypothesis in Theorem 2.2 and Theorem 4.1**
  (`LODE-dan.tex`, Eqs. (6)–(10), (32)–(47), (48)–(62)): the paper states Theorem 2.2 and
  Theorem 4.1 globally on `[0, b]` without requiring invertibility of the Radon denominator
  `W₂(x)` (equivalently `U₂(x)`) or of the Möbius denominator `1 + (∫₀ˣ R(t) dt) * W₀`, and claims
  in the proof of Theorem 4.1 (Eq. (61), lines 762–766) that `1 + (∫₀ˣ R) * W₀` is invertible. In
  reality, finite-time blow-up occurs whenever `det W₂(x) = 0` or `det(1 + (∫₀ˣ R) * W₀) = 0`
  (witnessed by `Matrix.scalarBlowup_riccatiWitness` and `Matrix.rectBlowup_riccatiWitness`), and
  the particular solution `Y` with `Y(0) = 0` can itself blow up on `[0, b]` even while a shifted
  initial value `W₀` yields a global smooth solution (witnessed by
  `Matrix.tanBlowup_smoothGlobal_witness`). We formalize the exact repaired local existence theorem
  (`Matrix.th_Riccati_local`) and full invertibility equivalences (`Matrix.th_Riccati_radon_iff`,
  `Matrix.th_Riccati_classical`, `Matrix.th_r_ps_mobius_iff`).
* **Incorrect dual initial row `[I, W₀]` in Theorem 2.2** (`LODE-dan.tex`, Eqs. (10) and (40)):
  Eq. (10) writes `[U₁ U₂] = [I, W|_{x=0}] * ℱ([[ -B, P ], [ Q, -A ]])`, and Eq. (40) similarly
  writes the constant swapped block `[I, W|_{x=0}]` on the right-hand side of the differential
  equation `d/dx [U₁ U₂] = [I, W|_{x=0}] * [[ -B, P ], [ Q, -A ]]` in place of `[U₁ U₂]`. This
  is dimensionally ill-typed for rectangular `n × m` matrices (`n ≠ m`) and gives
  `U₂(0)⁻¹ U₁(0) = W₀⁻¹` when `n = m`. The correct dual initial row is `[W₀, I_n]`
  (`Matrix.fromCols W₀ (1 : Matrix n n 𝕜)` in `Matrix.radonLeftMat`).
* **Typographical duplication** (`LODE-dan.tex`, Eqs. (49), (59)–(62)): `R(t) (t) dt` appears in
  place of `R(t) dt`.
-/

public section

namespace Papers.arxiv_1006_4804

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Topology

noncomputable section

namespace Matrix

open _root_.Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Repaired Theorem 2.2 (Dual Radon Linearization) -/

section ThRiccati

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

/-- **Repaired Theorem 2.2 (local Carathéodory existence and uniqueness)**: for
`0 < b` and bounded integrable `A, B, P, Q` on `[0, b]`, there exists `δ ∈ (0, b]` on which both
Radon denominators `W₂ = radonRightBot A B P Q W₀` and `U₂ = radonLeftSnd A B P Q W₀` are
everywhere invertible, `W₁ * W₂⁻¹ = U₂⁻¹ * U₁` on `[0, δ]`, and `x ↦ W₁ x * (W₂ x)⁻¹` is the
unique Carathéodory solution of the rectangular matrix Riccati equation on `[0, δ]` with
`W(0) = W₀`. -/
theorem th_Riccati_local {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b : ℝ} (hb : 0 < b)
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b) :
    ∃ δ ∈ Ioc 0 b,
      (∀ x ∈ Icc 0 δ, IsUnit (radonRightBot A B P Q W₀ x) ∧
        IsUnit (radonLeftSnd A B P Q W₀ x)) ∧
      (∀ x ∈ Icc 0 δ,
        radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹ =
          (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x) ∧
      let W_sol : ℝ → Matrix n m 𝕜 := fun x ↦
        radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹
      W_sol 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W_sol δ ∧
        ∀ W : ℝ → Matrix n m 𝕜,
          (W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W δ) → EqOn W W_sol (Icc 0 δ) := by
  obtain ⟨δ, hδ, hW₂⟩ := exists_pos_isUnit_radonRightBot W₀ hb hA hB hP hQ
  have hδ_icc : δ ∈ Icc 0 b := Ioc_subset_Icc_self hδ
  have hsub : Icc 0 δ ⊆ Icc 0 b := Icc_subset_Icc_right hδ.2
  obtain ⟨h0, hsol⟩ := isMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hδ_icc hW₂
  refine ⟨δ, hδ, fun x hx ↦ ⟨hW₂ x hx,
    (isUnit_radonLeftSnd_iff_isUnit_radonRightBot W₀ hA hB hP hQ (hsub hx)).mpr (hW₂ x hx)⟩,
    fun x hx ↦ radonRight_eq_radonLeft W₀ hA hB hP hQ (hsub hx) (hW₂ x hx), h0, hsol,
    fun W ⟨hW0, hW⟩ x hx ↦
      (eqOn_radonQuotient_of_isMatrixRiccatiSolOn W₀ hA hB hP hQ hδ_icc hW0 hW).2.1 x hx⟩

/-- **Repaired Theorem 2.2 (full Carathéodory Radon equivalence, compatibility,
and trace-determinant identity)**: on `[0, x₀]` (`x₀ ∈ [0, b]`), a Carathéodory solution `W` with
`W(0) = W₀` exists if and only if `radonRightBot` (equivalently `radonLeftSnd`) is invertible on
`[0, x₀]`. Whenever this holds, `W` is unique on `[0, x₀]` and equals both `W₁ * W₂⁻¹` and
`U₂⁻¹ * U₁`, alongside global compatibility `U₂ * W₁ - U₁ * W₂ = 0` and
`det U₂ = exp(-∫ (tr A + tr B)) * det W₂` on `[0, b]`. -/
theorem th_Riccati_radon_iff {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) :
    ((∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
        ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x)) ∧
      ((∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
        ∀ x ∈ Icc 0 x₀, IsUnit (radonLeftSnd A B P Q W₀ x)) ∧
      (∀ x ∈ Icc 0 b,
        radonLeftSnd A B P Q W₀ x * radonRightTop A B P Q W₀ x -
          radonLeftFst A B P Q W₀ x * radonRightBot A B P Q W₀ x = 0) ∧
      (∀ x ∈ Icc 0 b,
        (radonLeftSnd A B P Q W₀ x).det =
          NormedSpace.exp (-∫ t in (0 : ℝ)..x, ((A t).trace + (B t).trace)) *
            (radonRightBot A B P Q W₀ x).det) ∧
      ∀ W : ℝ → Matrix n m 𝕜, W 0 = W₀ → IsMatrixRiccatiSolOn A B P Q W x₀ →
        (∀ x ∈ Icc 0 x₀, W x = radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹) ∧
        (∀ x ∈ Icc 0 x₀, W x = (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x) := by
  have hiff_R := exists_isMatrixRiccatiSolOn_iff_forall_isUnit W₀ hA hB hP hQ hx₀
  have hsub : Icc 0 x₀ ⊆ Icc 0 b := Icc_subset_Icc_right hx₀.2
  have hiff_L : (∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
      ∀ x ∈ Icc 0 x₀, IsUnit (radonLeftSnd A B P Q W₀ x) := by
    rw [hiff_R]
    exact forall₂_congr fun x hx ↦
      (isUnit_radonLeftSnd_iff_isUnit_radonRightBot W₀ hA hB hP hQ (hsub hx)).symm
  refine ⟨hiff_R, hiff_L, fun x hx ↦ radon_compatibility W₀ hA hB hP hQ hx,
    fun x hx ↦ det_radonLeftSnd_eq W₀ hA hB hP hQ hx, fun W hW0 hW ↦ ?_⟩
  have hrec := eqOn_radonQuotient_of_isMatrixRiccatiSolOn W₀ hA hB hP hQ hx₀ hW0 hW
  exact ⟨hrec.2.1, hrec.2.2⟩

/-- **Repaired Theorem 2.2 (classical `C¹` form)**: when `A, B, P, Q` are
bounded integrable on `[0, b]` and continuous on `[0, x₀]` (`x₀ ∈ [0, b]`), and
`radonRightBot A B P Q W₀` is invertible on `[0, x₀]`, then `W_sol x = W₁ x * (W₂ x)⁻¹` (which
equals `(U₂ x)⁻¹ * U₁ x`) solves `IsClassicalMatrixRiccatiSolOn` on `[0, x₀]` with `W_sol 0 = W₀`
and uniquely characterizes all classical solutions on `[0, x₀]` with initial value `W₀`. -/
theorem th_Riccati_classical {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hQ : PeanoBaker.IsBoundedIntegrableOn Q 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hAc : ContinuousOn A (Icc 0 x₀)) (hBc : ContinuousOn B (Icc 0 x₀))
    (hPc : ContinuousOn P (Icc 0 x₀)) (hQc : ContinuousOn Q (Icc 0 x₀))
    (hunit : ∀ x ∈ Icc 0 x₀, IsUnit (radonRightBot A B P Q W₀ x)) :
    let W_sol : ℝ → Matrix n m 𝕜 := fun x ↦
      radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹
    W_sol 0 = W₀ ∧ IsClassicalMatrixRiccatiSolOn A B P Q W_sol x₀ ∧
      (∀ x ∈ Icc 0 x₀,
        W_sol x = (radonLeftSnd A B P Q W₀ x)⁻¹ * radonLeftFst A B P Q W₀ x) ∧
      ∀ W : ℝ → Matrix n m 𝕜,
        (W 0 = W₀ ∧ IsClassicalMatrixRiccatiSolOn A B P Q W x₀) ↔ EqOn W W_sol (Icc 0 x₀) := by
  intro W_sol
  have hsub : Icc 0 x₀ ⊆ Icc 0 b := Icc_subset_Icc_right hx₀.2
  have h0 : W_sol 0 = W₀ := (isMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hx₀ hunit).1
  have hcl : IsClassicalMatrixRiccatiSolOn A B P Q W_sol x₀ :=
    isClassicalMatrixRiccatiSolOn_radonQuotient W₀ hA hB hP hQ hx₀ hunit hAc hBc hPc hQc
  refine ⟨h0, hcl,
    fun x hx ↦ radonRight_eq_radonLeft W₀ hA hB hP hQ (hsub hx) (hunit x hx), fun W ↦ ?_⟩
  constructor
  · rintro ⟨hW0, hW⟩
    have hcar := hW.isMatrixRiccatiSolOn (hA.mono_Icc hx₀.1 hsub) (hB.mono_Icc hx₀.1 hsub)
      (hP.mono_Icc hx₀.1 hsub) (hQ.mono_Icc hx₀.1 hsub)
    exact fun x hx ↦
      (eqOn_radonQuotient_of_isMatrixRiccatiSolOn W₀ hA hB hP hQ hx₀ hW0 hcar).2.1 x hx
  · intro heq
    refine ⟨(heq (left_mem_Icc.mpr hx₀.1)).trans h0, ⟨hx₀.1, fun t ht ↦ ?_⟩⟩
    have hd := (hcl.2 t ht).congr heq (heq ht)
    rwa [← heq ht] at hd

end ThRiccati

/-! ### 2. Repaired Theorem 4.1 (Möbius Superposition & Zero-Forcing Dichotomy) -/

section ThMobius

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

/-- **Repaired Theorem 4.1 (particular-solution Möbius superposition)**: given bounded
integrable `A, B, P` on `[0, b]`, `x₀ ∈ [0, b]`, and a Carathéodory solution `Y` of the Riccati
equation on `[0, x₀]` with `Y(0) = 0`, let `R := riccatiMobiusKernel A B P Y`. A Carathéodory
solution `W` with `W(0) = W₀` exists on `[0, x₀]` iff `1 + (∫₀ˣ R) * W₀` (equivalently
`1 + W₀ * ∫₀ˣ R`) is invertible for all `x ∈ [0, x₀]`. Whenever this holds, `W` is unique on
`[0, x₀]`, equals both Möbius forms, and is a classical `C¹` solution when `A, B, P, Q` are
continuous on `[0, x₀]`. -/
theorem th_r_ps_mobius_iff {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜} {Y : ℝ → Matrix n m 𝕜}
    (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hY0 : Y 0 = 0) (hY : IsMatrixRiccatiSolOn A B P Q Y x₀) :
    let R : ℝ → Matrix m n 𝕜 := riccatiMobiusKernel A B P Y
    ((∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
        ∀ x ∈ Icc 0 x₀, IsUnit (1 + (∫ t in (0 : ℝ)..x, R t) * W₀)) ∧
      ((∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
        ∀ x ∈ Icc 0 x₀, IsUnit (1 + W₀ * ∫ t in (0 : ℝ)..x, R t)) ∧
      (∀ W : ℝ → Matrix n m 𝕜, W 0 = W₀ → IsMatrixRiccatiSolOn A B P Q W x₀ →
        (∀ x ∈ Icc 0 x₀, W x = riccatiMobiusSol A B P Y W₀ x) ∧
        (∀ x ∈ Icc 0 x₀,
          W x = Y x + TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x *
            (1 + W₀ * ∫ t in (0 : ℝ)..x, R t)⁻¹ * W₀ *
            TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x)) ∧
      (ContinuousOn A (Icc 0 x₀) → ContinuousOn B (Icc 0 x₀) →
        ContinuousOn P (Icc 0 x₀) → ContinuousOn Q (Icc 0 x₀) →
        (∀ x ∈ Icc 0 x₀, IsUnit (1 + (∫ t in (0 : ℝ)..x, R t) * W₀)) →
        IsClassicalMatrixRiccatiSolOn A B P Q (riccatiMobiusSol A B P Y W₀) x₀) := by
  intro R
  have hiff₁ := exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius W₀ hA hB hP hx₀ hY0 hY
  have hiff₂ : (∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
      ∀ x ∈ Icc 0 x₀, IsUnit (1 + W₀ * ∫ t in (0 : ℝ)..x, R t) := by
    rw [hiff₁]
    exact forall₂_congr fun x _ ↦ isUnit_one_add_mul_iff_comm (∫ t in (0 : ℝ)..x, R t) W₀
  refine ⟨hiff₁, hiff₂, fun W hW0 hW ↦ ?_, fun hAc hBc hPc hQc hunit ↦
    isClassicalMatrixRiccatiSolOn_riccatiMobiusSol W₀ hA hB hP hx₀ hY0 hY hunit hAc hBc hPc hQc⟩
  obtain ⟨hunit, heq⟩ := eqOn_riccatiMobiusSol_of_isMatrixRiccatiSolOn W₀ hA hB hP hx₀ hY0 hY hW0 hW
  refine ⟨fun x hx ↦ heq hx, fun x hx ↦ ?_⟩
  have hunit' : IsUnit (1 + W₀ * ∫ t in (0 : ℝ)..x, R t) :=
    (isUnit_one_add_mul_iff_comm (∫ t in (0 : ℝ)..x, R t) W₀).mp (hunit x hx)
  rw [heq hx, riccatiMobiusSol_def]
  dsimp only [R]
  simp only [_root_.Matrix.mul_assoc]
  rw [← _root_.Matrix.mul_assoc W₀ _ _, ← one_add_mul_inv_mul_eq hunit', _root_.Matrix.mul_assoc]

end ThMobius

section ZeroDichotomy

/-- **Repaired Theorem 4.1 (zero-forcing dichotomy, remark after Eq. (62))**: for `0 ≤ x₀`, `0`
is a Carathéodory solution on `[0, x₀]` iff `Q = 0` a.e. on `[0, x₀]`; when `0 < x₀` and `Q` is
continuous on `[0, x₀]`, this holds iff `Q` vanishes everywhere on `[0, x₀]`. -/
theorem th_r_ps_zero_dichotomy {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]
    (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜) (P : ℝ → Matrix m n 𝕜)
    (Q : ℝ → Matrix n m 𝕜) {x₀ : ℝ} :
    (0 ≤ x₀ → (IsMatrixRiccatiSolOn A B P Q 0 x₀ ↔ Q =ᵐ[volume.restrict (Icc 0 x₀)] 0)) ∧
      (0 < x₀ → ContinuousOn Q (Icc 0 x₀) →
        (IsMatrixRiccatiSolOn A B P Q 0 x₀ ↔ EqOn Q 0 (Icc 0 x₀))) :=
  ⟨fun hx₀ ↦ isMatrixRiccatiSolOn_zero_iff_ae_zero hx₀,
    fun hx₀ hQ ↦ isMatrixRiccatiSolOn_zero_iff_eqOn_zero hx₀ hQ⟩

end ZeroDichotomy

/-! ### 3. Nondegenerate Rectangular and Trigonometric Witnesses -/

section Witnesses

/-- **Nondegenerate `1 × 2` rectangular global witness**: for `A = 1`, `B = 0`,
`P = [[1], [0]]`, `Q = 0`, and `W₀ = [[2, 1]]`, on every `[0, b]` (`b ≥ 0`) both
`th_Riccati_classical` and `th_r_ps_mobius_iff` (with `Y = 0`) apply globally, yielding the
non-constant rectangular solution `W_ref x = [[2 eˣ / (2 eˣ - 1), eˣ / (2 eˣ - 1)]]` with
`W_ref 1 ≠ W_ref 0`. -/
theorem rect_global_riccati_witness (b : ℝ) (hb : 0 ≤ b) :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := 0
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ _root_.Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Q : ℝ → Matrix (Fin 1) (Fin 2) ℝ := 0
    let W₀ : Matrix (Fin 1) (Fin 2) ℝ := _root_.Matrix.of fun _ j ↦ if j = 0 then 2 else 1
    let W_ref : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun x ↦ _root_.Matrix.of fun _ j ↦
      if j = 0 then 2 * Real.exp x / (2 * Real.exp x - 1)
      else Real.exp x / (2 * Real.exp x - 1)
    (∀ x ∈ Icc 0 b, IsUnit (radonRightBot A B P Q W₀ x)) ∧
      (∀ x ∈ Icc 0 b, IsUnit (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P 0 t) * W₀)) ∧
      IsClassicalMatrixRiccatiSolOn A B P Q W_ref b ∧
      EqOn (fun x ↦ radonRightTop A B P Q W₀ x * (radonRightBot A B P Q W₀ x)⁻¹)
        W_ref (Icc 0 b) ∧
      EqOn (riccatiMobiusSol A B P 0 W₀) W_ref (Icc 0 b) ∧
      W_ref 1 ≠ W_ref 0 := by
  intro A B P Q W₀ W_ref
  obtain ⟨W, hW0, hW_cl, hW_eq⟩ := rectBlowup_riccatiWitness.2 b hb
  have h1c : ContinuousOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (Icc 0 b) := continuousOn_const
  have h0_22 : ContinuousOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Icc 0 b) := continuousOn_const
  have h0_12 : ContinuousOn (0 : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (Icc 0 b) := continuousOn_const
  have hP_c : ContinuousOn P (Icc 0 b) := continuousOn_const
  have hA_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb h1c
  have hB_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb h0_22
  have hP_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hP_c
  have hQ_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb h0_12
  have hW_car : IsMatrixRiccatiSolOn A B P Q W b :=
    hW_cl.isMatrixRiccatiSolOn hA_b hB_b hP_b hQ_b
  have hrad := th_Riccati_radon_iff W₀ hA_b hB_b hP_b hQ_b ⟨hb, le_rfl⟩
  have hunit_rad : ∀ x ∈ Icc 0 b, IsUnit (radonRightBot A B P Q W₀ x) :=
    hrad.1.mp ⟨W, hW0, hW_car⟩
  have hW_rad := (hrad.2.2.2.2 W hW0 hW_car).1
  have hY0 : IsMatrixRiccatiSolOn A B P Q 0 b :=
    (th_r_ps_zero_dichotomy A B P Q).1 hb |>.mpr EventuallyEq.rfl
  have hmob := th_r_ps_mobius_iff W₀ hA_b hB_b hP_b ⟨hb, le_rfl⟩ rfl hY0
  have hunit_mob : ∀ x ∈ Icc 0 b,
      IsUnit (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P 0 t) * W₀) :=
    hmob.1.mp ⟨W, hW0, hW_car⟩
  have hW_mob := (hmob.2.2.1 W hW0 hW_car).1
  have hcl_ref : IsClassicalMatrixRiccatiSolOn A B P Q W_ref b := by
    refine ⟨hb, fun x hx ↦ ?_⟩
    have hd := (hW_cl.2 x hx).congr (fun y hy ↦ (hW_eq y hy).symm) (hW_eq x hx).symm
    rwa [hW_eq x hx] at hd
  have hne : W_ref 1 ≠ W_ref 0 := by
    intro h
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) h
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hden : (0 : ℝ) < 2 * Real.exp 1 - 1 := by linarith
    have hval' : Real.exp 1 / (2 * Real.exp 1 - 1) = 1 := by
      have hw0 : W_ref 0 0 1 = 1 := by simp [W_ref]; norm_num
      simpa [W_ref] using hval.trans hw0
    have hmul := (div_eq_one_iff_eq hden.ne').mp hval'
    linarith
  exact ⟨hunit_rad, hunit_mob, hcl_ref, fun x hx ↦ (hW_rad x hx).symm.trans (hW_eq x hx),
    fun x hx ↦ (hW_mob x hx).symm.trans (hW_eq x hx), hne⟩

/-- **Trigonometric blow-up vs. smooth global solution witness**: for `W' + W^2 + 1 = 0` on
`[0, 2]`, the zero-initial solution `Y` blows up before `2` (`Y(x) = -tan x` fails at `π / 2`),
while for `W₀ = 1` the Radon denominator `W₂` is everywhere invertible on `[0, 2]` and the unique
classical global solution `W_glob x = ((cos x - sin x) / (cos x + sin x)) • 1` agrees with both
Radon quotients on `[0, 2]` and is non-constant (`W_glob 1 ≠ W_glob 0`). -/
theorem tanBlowup_smoothGlobal_witness :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := -1
    let W_glob : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦
      ((Real.cos x - Real.sin x) / (Real.cos x + Real.sin x)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (¬ ∃ Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ, Y 0 = 0 ∧ IsMatrixRiccatiSolOn A B P Q Y 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, IsUnit (radonRightBot A B P Q 1 x)) ∧
      W_glob 0 = 1 ∧ IsClassicalMatrixRiccatiSolOn A B P Q W_glob 2 ∧
      EqOn (fun x ↦ radonRightTop A B P Q 1 x * (radonRightBot A B P Q 1 x)⁻¹)
        W_glob (Icc 0 2) ∧
      EqOn (fun x ↦ (radonLeftSnd A B P Q 1 x)⁻¹ * radonLeftFst A B P Q 1 x)
        W_glob (Icc 0 2) ∧
      W_glob 1 ≠ W_glob 0 := by
  intro A B P Q W_glob
  obtain ⟨hno, hpos, hcl⟩ := tanBlowup_smoothGlobal_riccatiWitness
  have h0b : PeanoBaker.IsBoundedIntegrableOn A 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h1c : ContinuousOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (Icc 0 2) := continuousOn_const
  have h1b : PeanoBaker.IsBoundedIntegrableOn P 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) h1c
  have hQb : PeanoBaker.IsBoundedIntegrableOn Q 0 2 := h1b.neg
  have hW0 : W_glob 0 = 1 := by simp [W_glob]
  have hcar : IsMatrixRiccatiSolOn A B P Q W_glob 2 :=
    hcl.isMatrixRiccatiSolOn h0b h0b h1b hQb
  have hrad := th_Riccati_radon_iff (1 : Matrix (Fin 1) (Fin 1) ℝ) h0b h0b h1b hQb
    (by norm_num : (2 : ℝ) ∈ Icc 0 2)
  have hunit : ∀ x ∈ Icc (0 : ℝ) 2, IsUnit (radonRightBot A B P Q 1 x) :=
    hrad.1.mp ⟨W_glob, hW0, hcar⟩
  have hrec := hrad.2.2.2.2 W_glob hW0 hcar
  have hne : W_glob 1 ≠ W_glob 0 := by
    intro h
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    have hpos1 : 0 < Real.cos 1 + Real.sin 1 := hpos 1 (by norm_num)
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    have hlt : (Real.cos 1 - Real.sin 1) / (Real.cos 1 + Real.sin 1) < 1 :=
      (div_lt_one hpos1).mpr (by linarith)
    simp only [W_glob, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Real.cos_zero, Real.sin_zero, sub_zero, add_zero, div_one] at hval
    linarith
  exact ⟨hno, hunit, hW0, hcl, fun x hx ↦ (hrec.1 x hx).symm,
    fun x hx ↦ (hrec.2 x hx).symm, hne⟩

end Witnesses

end Matrix

end

end Papers.arxiv_1006_4804

end
