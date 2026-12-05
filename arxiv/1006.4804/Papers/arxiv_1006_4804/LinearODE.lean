module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yimin Yan, "The General Solutions of Linear ODE and Riccati Equation by Integral Series",
arXiv:1006.4804v4 (staged 2011-08-15), https://arxiv.org/abs/1006.4804v4. Original paper
copyright (c) 2011 Yimin Yan, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PeanoBaker.LinearSystem
public import Papers.arxiv_1006_4804.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.Wronskian

/-!
# General Solutions of Linear Matrix and Scalar ODEs via Integral Series

This module formalizes the constant-coefficient exponential solution formula (Section 1, item 1),
Theorem 2.1 (Section 2, Eq. (5); Section 3.2), the general solution of $n$-th order scalar linear
ODEs (Eq. (1)) via companion-matrix linearization (`Papers.arxiv_1006_4804.Defs`), and
Theorem 3.2 (Section 3.2, Eqs. (24)–(25)) of Yimin Yan, *The General Solutions of Linear ODE and
Riccati Equation by Integral Series* (`arXiv:1006.4804v4`).

## Main declarations

* **Constant-coefficient linear matrix ODEs** (Section 1, item 1):
  `Papers.arxiv_1006_4804.Matrix.constCoeff_matrixODE_caratheodory_iff`,
  `Papers.arxiv_1006_4804.Matrix.constCoeff_matrixODE_classical`.
* **First-order inhomogeneous linear matrix ODEs** (Theorem 2.1, Eq. (5)):
  `Papers.arxiv_1006_4804.Matrix.linearLeftSol_eq_add_mul`,
  `Papers.arxiv_1006_4804.Matrix.th_ODE_caratheodory_iff`,
  `Papers.arxiv_1006_4804.Matrix.th_ODE_classical`.
* **$n$-th order scalar linear ODEs** (Eq. (1) via Theorem 2.1 and `Defs.lean`):
  `Papers.arxiv_1006_4804.ODE.th_ODE_scalar_caratheodory_exists`,
  `Papers.arxiv_1006_4804.ODE.th_ODE_scalar_caratheodory_iff`,
  `Papers.arxiv_1006_4804.ODE.th_ODE_scalar_classical_exists`,
  `Papers.arxiv_1006_4804.ODE.th_ODE_scalar_classical_iff`.
* **Two-sided Sylvester matrix ODEs** (Theorem 3.2, Eqs. (24)–(25)):
  `Papers.arxiv_1006_4804.Matrix.sylvesterODESol_eq_paper_form`,
  `Papers.arxiv_1006_4804.Matrix.general_ODE_caratheodory_iff`,
  `Papers.arxiv_1006_4804.Matrix.general_ODE_classical`.
* **Non-constant `n = 2` forced scalar ODE witness**:
  `Papers.arxiv_1006_4804.ODE.isClassicalScalarODESolOn_one_sub_cos`,
  `Papers.arxiv_1006_4804.ODE.one_sub_cos_eq_linearLeftSol`.

## Source correspondence

* `LODE-dan.tex`:
  - Section 1 (item 1, unnumbered display): `Matrix.constCoeff_matrixODE_caratheodory_iff`,
    `Matrix.constCoeff_matrixODE_classical`.
  - Section 2 Theorem 2.1 (Eq. (5)) and Section 3.2:
    `Matrix.linearLeftSol_eq_add_mul`, `Matrix.th_ODE_caratheodory_iff`,
    `Matrix.th_ODE_classical`.
  - Section 1 Eq. (1) + Theorem 2.1:
    `ODE.th_ODE_scalar_caratheodory_exists`, `ODE.th_ODE_scalar_caratheodory_iff`,
    `ODE.th_ODE_scalar_classical_exists`, `ODE.th_ODE_scalar_classical_iff`.
  - Section 3.2 Theorem 3.2 (Eqs. (24)–(25)):
    `Matrix.sylvesterODESol_eq_paper_form`, `Matrix.general_ODE_caratheodory_iff`,
    `Matrix.general_ODE_classical`.
-/

public section

namespace Papers.arxiv_1006_4804

open Filter MeasureTheory Set
open scoped Interval _root_.Matrix _root_.Matrix.Norms.Operator
  _root_.Papers.arxiv_1006_4804.Matrix.Norms.Operator Topology

noncomputable section

namespace Matrix

open _root_.Matrix

/-! ### 1. Theorem 2.1 and constant-coefficient exponential formulas -/

section LinearMatrixODE

variable {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype r] [RCLike 𝕜]

/-- Two-term split of `Matrix.linearLeftSol` matching Theorem 2.1 (Eq. (5)):
`linearLeftSol A F C x = ℰ[A](x) * C + ℰ[A](x) * ∫₀ˣ ℱ[-A](s) * F(s) ds`. -/
theorem linearLeftSol_eq_add_mul (A : ℝ → Matrix n n 𝕜) (F : ℝ → Matrix n r 𝕜)
    (C : Matrix n r 𝕜) (x : ℝ) :
    linearLeftSol A F C x =
      TauCeti.dysonSeriesLeft A x * C +
        TauCeti.dysonSeriesLeft A x * ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-A) s * F s := by
  rw [linearLeftSol_def, _root_.Matrix.mul_add]

/-- **Theorem 2.1 (Carathéodory Volterra and AC / a.e. `HasDerivAt` forms)**: for a
bounded integrable matrix coefficient `A : ℝ → Matrix n n 𝕜` and Bochner integrable forcing
`F : ℝ → Matrix n r 𝕜` on `[0, b]`, both the Volterra integral system and the AC + a.e.
differential equation `U' = A U + F` with `U(0) = C` hold on `[0, b]` if and only if
`U x = ℰ[A](x) * C + ℰ[A](x) * ∫₀ˣ ℱ[-A](s) * F(s) ds` for every `x ∈ [0, b]`. -/
theorem th_ODE_caratheodory_iff {A : ℝ → Matrix n n 𝕜} {F U : ℝ → Matrix n r 𝕜} {b : ℝ}
    {C : Matrix n r 𝕜} (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b)
    (hF : IntegrableOn F (Icc 0 b) volume) :
    ((ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
        ∀ x ∈ Icc 0 b, U x = C + ∫ s in (0 : ℝ)..x, (A s * U s + F s)) ↔
        ∀ x ∈ Icc 0 b,
          U x = TauCeti.dysonSeriesLeft A x * C +
            TauCeti.dysonSeriesLeft A x * ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-A) s * F s) ∧
      ((AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt U (A x * U x + F x) x) ↔
        ∀ x ∈ Icc 0 b,
          U x = TauCeti.dysonSeriesLeft A x * C +
            TauCeti.dysonSeriesLeft A x * ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-A) s * F s) := by
  have heq : ∀ x,
      TauCeti.dysonSeriesLeft A x * C +
          TauCeti.dysonSeriesLeft A x * ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-A) s * F s =
        linearLeftSol A F C x :=
    fun x ↦ (linearLeftSol_eq_add_mul A F C x).symm
  simp_rw [heq]
  exact ⟨caratheodoryLinearLeft_iff hA hF, ac_ae_hasDerivAt_linearLeft_iff hA hF⟩

/-- **Theorem 2.1 (classical `ContinuousOn` / `HasDerivWithinAt` existence and
uniqueness on `[0, b]`)**: for continuous `A` and `F` on `[0, b]` (`0 ≤ b`), the two-term formula
`U_sol x = ℰ[A](x) * C + ℰ[A](x) * ∫₀ˣ ℱ[-A](s) * F(s) ds` is continuous on `[0, b]`, takes value
`C` at `0`, satisfies `HasDerivWithinAt U_sol (A x * U_sol x + F x) (Icc 0 b) x` for all
`x ∈ [0, b]`, and is the unique continuous solution of that boundary-value problem on `[0, b]`. -/
theorem th_ODE_classical {A : ℝ → Matrix n n 𝕜} {F : ℝ → Matrix n r 𝕜} {b : ℝ}
    (C : Matrix n r 𝕜) (hb : 0 ≤ b) (hA : ContinuousOn A (Icc 0 b))
    (hF : ContinuousOn F (Icc 0 b)) :
    let U_sol : ℝ → Matrix n r 𝕜 := fun x ↦
      TauCeti.dysonSeriesLeft A x * C +
        TauCeti.dysonSeriesLeft A x * ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-A) s * F s
    ContinuousOn U_sol (Icc 0 b) ∧ U_sol 0 = C ∧
      (∀ x ∈ Icc 0 b, HasDerivWithinAt U_sol (A x * U_sol x + F x) (Icc 0 b) x) ∧
      ∀ U : ℝ → Matrix n r 𝕜,
        (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
          ∀ x ∈ Icc 0 b, HasDerivWithinAt U (A x * U x + F x) (Icc 0 b) x) ↔
          EqOn U U_sol (Icc 0 b) := by
  intro U_sol
  have hfun : U_sol = linearLeftSol A F C :=
    funext fun x ↦ (linearLeftSol_eq_add_mul A F C x).symm
  rw [hfun]
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hA
  refine ⟨continuousOn_linearLeftSol C hbA hF.integrableOn_Icc, linearLeftSol_zero A F C,
    fun x hx ↦ hasDerivWithinAt_linearLeftSol_of_continuousOn C hA hF hx, fun U ↦ ?_⟩
  constructor
  · rintro ⟨hU_cont, hU0, hU_deriv⟩
    exact eqOn_linearLeftSol_of_hasDerivWithinAt hb hA hF hU_cont hU0 hU_deriv
  · intro heq
    refine ⟨(continuousOn_linearLeftSol C hbA hF.integrableOn_Icc).congr heq,
      (heq (left_mem_Icc.mpr hb)).trans (linearLeftSol_zero A F C), fun x hx ↦ ?_⟩
    have hd := hasDerivWithinAt_linearLeftSol_of_continuousOn C hA hF hx
    exact (hd.congr heq (heq hx)).congr_deriv (by rw [heq hx])

private lemma linearLeftSol_const_eq_exp (A : Matrix n n 𝕜) (F : ℝ → Matrix n r 𝕜)
    (C : Matrix n r 𝕜) (x : ℝ) :
    linearLeftSol (fun _ ↦ A) F C x =
      NormedSpace.exp (x • A) * C +
        NormedSpace.exp (x • A) * ∫ s in (0 : ℝ)..x, NormedSpace.exp ((-s) • A) * F s := by
  rw [linearLeftSol_eq_add_mul, TauCeti.dysonSeriesLeft_const]
  congr 2
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hneg : (-(fun _ : ℝ ↦ A)) = fun _ ↦ -A := rfl
  rw [hneg, TauCeti.dysonSeries_const, smul_neg, neg_smul]
  rfl

/-- **Constant-coefficient linear ODE formula (lines 126–130, Carathéodory form)**: for constant
`A : Matrix n n 𝕜` and Bochner integrable forcing `F : ℝ → Matrix n r 𝕜` on `[0, b]` (`0 ≤ b`),
both the Volterra integral equation and the AC + a.e. differential equation `U' = A * U + F` with
`U(0) = C` are equivalent on `[0, b]` to
`U x = exp (x • A) * C + exp (x • A) * ∫₀ˣ exp ((-s) • A) * F s ds`. -/
theorem constCoeff_matrixODE_caratheodory_iff {A : Matrix n n 𝕜} {F U : ℝ → Matrix n r 𝕜}
    {b : ℝ} {C : Matrix n r 𝕜} (hb : 0 ≤ b) (hF : IntegrableOn F (Icc 0 b) volume) :
    let expSol : ℝ → Matrix n r 𝕜 := fun x ↦
      NormedSpace.exp (x • A) * C +
        NormedSpace.exp (x • A) * ∫ s in (0 : ℝ)..x, NormedSpace.exp ((-s) • A) * F s
    ((ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
        ∀ x ∈ Icc 0 b, U x = C + ∫ s in (0 : ℝ)..x, (A * U s + F s)) ↔
        EqOn U expSol (Icc 0 b)) ∧
      ((AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt U (A * U x + F x) x) ↔
        EqOn U expSol (Icc 0 b)) := by
  intro expSol
  have hA : PeanoBaker.IsBoundedIntegrableOn (fun _ : ℝ ↦ A) 0 b :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb continuousOn_const
  have hfun : expSol = linearLeftSol (fun _ ↦ A) F C :=
    funext fun x ↦ (linearLeftSol_const_eq_exp A F C x).symm
  rw [hfun]
  exact ⟨caratheodoryLinearLeft_iff hA hF, ac_ae_hasDerivAt_linearLeft_iff hA hF⟩

/-- **Constant-coefficient linear ODE formula (lines 126–130, classical `ContinuousOn` /
`HasDerivWithinAt` form)**: for constant `A` and continuous `F` on `[0, b]` (`0 ≤ b`),
`expSol x = exp (x • A) * C + exp (x • A) * ∫₀ˣ exp ((-s) • A) * F s ds` is continuous on `[0, b]`,
satisfies `expSol 0 = C` and `HasDerivWithinAt expSol (A * expSol x + F x) (Icc 0 b) x` at every
`x ∈ [0, b]`, and uniquely characterizes classical solutions on `[0, b]`. -/
theorem constCoeff_matrixODE_classical (A : Matrix n n 𝕜) {F : ℝ → Matrix n r 𝕜} {b : ℝ}
    (C : Matrix n r 𝕜) (hb : 0 ≤ b) (hF : ContinuousOn F (Icc 0 b)) :
    let expSol : ℝ → Matrix n r 𝕜 := fun x ↦
      NormedSpace.exp (x • A) * C +
        NormedSpace.exp (x • A) * ∫ s in (0 : ℝ)..x, NormedSpace.exp ((-s) • A) * F s
    ContinuousOn expSol (Icc 0 b) ∧ expSol 0 = C ∧
      (∀ x ∈ Icc 0 b, HasDerivWithinAt expSol (A * expSol x + F x) (Icc 0 b) x) ∧
      ∀ U : ℝ → Matrix n r 𝕜,
        (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
          ∀ x ∈ Icc 0 b, HasDerivWithinAt U (A * U x + F x) (Icc 0 b) x) ↔
          EqOn U expSol (Icc 0 b) := by
  intro expSol
  have hfun : expSol = fun x ↦
      TauCeti.dysonSeriesLeft (fun _ ↦ A) x * C +
        TauCeti.dysonSeriesLeft (fun _ ↦ A) x *
          ∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-(fun _ : ℝ ↦ A)) s * F s := by
    ext x
    rw [← linearLeftSol_eq_add_mul, linearLeftSol_const_eq_exp]
  rw [hfun]
  exact th_ODE_classical C hb continuousOn_const hF

end LinearMatrixODE

/-! ### 2. Theorem 3.2 (two-sided Sylvester matrix ODEs) -/

section SylvesterMatrixODE

variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Rewritten form of `Matrix.sylvesterODESol` matching Eq. (25) of Theorem 3.2:
`sylvesterODESol A B P C x = ℰ(A)(x) * (∫₀ˣ ℱ(-A)(s) * P(s) * ℰ(-B)(s) ds + C) * ℱ(B)(x)`. -/
theorem sylvesterODESol_eq_paper_form (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix n m 𝕜) (C : Matrix n m 𝕜) (x : ℝ) :
    sylvesterODESol A B P C x =
      TauCeti.dysonSeriesLeft A x *
        ((∫ s in (0 : ℝ)..x,
          TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) + C) *
        TauCeti.dysonSeries B x := by
  rw [sylvesterODESol_def, add_comm]

/-- **Theorem 3.2 (Carathéodory Volterra and AC / a.e. `HasDerivAt` forms)**: for
bounded integrable `A : ℝ → Matrix n n 𝕜` and `B : ℝ → Matrix m m 𝕜`, and Bochner integrable
`P : ℝ → Matrix n m 𝕜` on `[0, b]`, both the Volterra integral equation and the AC + a.e.
differential equation `U' = A U + U B + P` (Eq. (24)) with `U(0) = C` are equivalent on `[0, b]`
to Eq. (25): `U x = ℰ(A)(x) * (∫₀ˣ ℱ(-A)(s) * P(s) * ℰ(-B)(s) ds + C) * ℱ(B)(x)`. -/
theorem general_ODE_caratheodory_iff {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P U : ℝ → Matrix n m 𝕜} {b : ℝ} {C : Matrix n m 𝕜}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : IntegrableOn P (Icc 0 b) volume) :
    let U_sol : ℝ → Matrix n m 𝕜 := fun x ↦
      TauCeti.dysonSeriesLeft A x *
        ((∫ s in (0 : ℝ)..x,
          TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) + C) *
        TauCeti.dysonSeries B x
    ((ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
        ∀ x ∈ Icc 0 b, U x = C + ∫ s in (0 : ℝ)..x, (A s * U s + U s * B s + P s)) ↔
        EqOn U U_sol (Icc 0 b)) ∧
      ((AbsolutelyContinuousOnInterval U 0 b ∧ U 0 = C ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt U (A x * U x + U x * B x + P x) x) ↔
        EqOn U U_sol (Icc 0 b)) := by
  intro U_sol
  have hfun : U_sol = sylvesterODESol A B P C :=
    funext fun x ↦ (sylvesterODESol_eq_paper_form A B P C x).symm
  rw [hfun]
  exact ⟨caratheodorySylvester_iff hA hB hP, ac_ae_hasDerivAt_sylvester_iff hA hB hP⟩

/-- **Theorem 3.2 (classical `ContinuousOn` / `HasDerivWithinAt` existence and
uniqueness on `[0, b]`)**: for continuous `A, B, P` on `[0, b]` (`0 ≤ b`), the general solution
formula in Eq. (25) is continuous on `[0, b]`, takes value `C` at `0`, satisfies
`HasDerivWithinAt U_sol (A x * U_sol x + U_sol x * B x + P x) (Icc 0 b) x` at every `x ∈ [0, b]`,
and uniquely characterizes classical solutions of Eq. (24) on `[0, b]`. -/
theorem general_ODE_classical {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix n m 𝕜} {b : ℝ} (C : Matrix n m 𝕜) (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (hP : ContinuousOn P (Icc 0 b)) :
    let U_sol : ℝ → Matrix n m 𝕜 := fun x ↦
      TauCeti.dysonSeriesLeft A x *
        ((∫ s in (0 : ℝ)..x,
          TauCeti.dysonSeries (-A) s * P s * TauCeti.dysonSeriesLeft (-B) s) + C) *
        TauCeti.dysonSeries B x
    ContinuousOn U_sol (Icc 0 b) ∧ U_sol 0 = C ∧
      (∀ x ∈ Icc 0 b, HasDerivWithinAt U_sol (A x * U_sol x + U_sol x * B x + P x) (Icc 0 b) x) ∧
      ∀ U : ℝ → Matrix n m 𝕜,
        (ContinuousOn U (Icc 0 b) ∧ U 0 = C ∧
          ∀ x ∈ Icc 0 b, HasDerivWithinAt U (A x * U x + U x * B x + P x) (Icc 0 b) x) ↔
          EqOn U U_sol (Icc 0 b) := by
  intro U_sol
  have hfun : U_sol = sylvesterODESol A B P C :=
    funext fun x ↦ (sylvesterODESol_eq_paper_form A B P C x).symm
  rw [hfun]
  have hbA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hA
  have hbB := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hB
  refine ⟨continuousOn_sylvesterODESol C hbA hbB hP.integrableOn_Icc,
    sylvesterODESol_zero A B P C,
    fun x hx ↦ hasDerivWithinAt_sylvesterODESol_of_continuousOn C hA hB hP hx, fun U ↦ ?_⟩
  constructor
  · rintro ⟨hU_cont, hU0, hU_deriv⟩
    exact eqOn_sylvesterODESol_of_hasDerivWithinAt hb hA hB hP hU_cont hU0 hU_deriv
  · intro heq
    refine ⟨(continuousOn_sylvesterODESol C hbA hbB hP.integrableOn_Icc).congr heq,
      (heq (left_mem_Icc.mpr hb)).trans (sylvesterODESol_zero A B P C), fun x hx ↦ ?_⟩
    have hd := hasDerivWithinAt_sylvesterODESol_of_continuousOn C hA hB hP hx
    exact (hd.congr heq (heq hx)).congr_deriv (by rw [heq hx])

end SylvesterMatrixODE

end Matrix

/-! ### 3. General solution of $n$-th order scalar ODEs (Eq. (1) via Theorem 2.1) -/

namespace ODE

section ScalarGeneralSolution

private lemma companionVector_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {u v : ℝ → 𝕜} {b : ℝ}
    (huv : EqOn u v (Icc 0 b)) :
    EqOn (companionVector n (Icc 0 b) u) (companionVector n (Icc 0 b) v) (Icc 0 b) := by
  intro x hx
  ext i c
  simp only [companionVector_apply]
  exact iteratedDerivWithin_congr huv hx

private lemma isScalarLinearODESolOn_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f u v : ℝ → 𝕜} {b : ℝ} (hb : 0 ≤ b) (huv : EqOn u v (Icc 0 b))
    (hv : IsScalarLinearODESolOn a f b v) :
    IsScalarLinearODESolOn a f b u := by
  rcases hv with ⟨hdiff, hac, hae⟩
  have hiter : ∀ k : ℕ, EqOn (iteratedDerivWithin k u (Icc 0 b))
      (iteratedDerivWithin k v (Icc 0 b)) (Icc 0 b) :=
    fun k ↦ iteratedDerivWithin_congr huv
  refine ⟨fun k hk ↦ (hdiff k hk).congr (hiter k),
    hac.congr (by rw [uIcc_of_le hb]; exact (hiter (n - 1)).symm), ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hae, hne0, hneb] with x hdx hx0 hxb hx
  have hx_Ioo : x ∈ Ioo 0 b := ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hxb⟩
  have hev : iteratedDerivWithin (n - 1) u (Icc 0 b) =ᶠ[𝓝 x]
      iteratedDerivWithin (n - 1) v (Icc 0 b) := by
    filter_upwards [Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2] with y hy
    exact hiter (n - 1) (Ioo_subset_Icc_self hy)
  have hrhs :
      f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x =
        f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) v (Icc 0 b) x := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hiter (n - 1 - (j : ℕ)) hx]
  exact ((hdx hx).congr_of_eventuallyEq hev).congr_deriv hrhs.symm

private lemma isClassicalScalarODESolOn_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f u v : ℝ → 𝕜} {b : ℝ} (huv : EqOn u v (Icc 0 b))
    (hv : IsClassicalScalarODESolOn a f b v) :
    IsClassicalScalarODESolOn a f b u := by
  rcases hv with ⟨hdiff, heq⟩
  have hiter : ∀ k : ℕ, EqOn (iteratedDerivWithin k u (Icc 0 b))
      (iteratedDerivWithin k v (Icc 0 b)) (Icc 0 b) :=
    fun k ↦ iteratedDerivWithin_congr huv
  refine ⟨fun k hk ↦ (hdiff k hk).congr (hiter k), fun x hx ↦ ?_⟩
  have heqx := heq x hx
  rw [← hiter n hx] at heqx
  refine Eq.trans ?_ heqx
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hiter (n - 1 - (j : ℕ)) hx]

/-- **Existence and companion reconstruction for $n$-th order scalar Carathéodory linear ODEs
(Eq. (1) via Theorem 2.1)**: for `0 < n`, `0 < b`, bounded integrable coefficients
`a j`, integrable forcing `f`, and any initial jet `C : Matrix (Fin n) (Fin 1) 𝕜`, the bottom entry
`u x := (ℰ[companionMatrix a](x) * C + ℰ[companionMatrix a](x) * ∫₀ˣ ℱ[-companionMatrix a](s) *
companionForcing f s ds)_{n-1, 0}` solves `ODE.IsScalarLinearODESolOn a f b u` with initial jet
`companionVector n (Icc 0 b) u 0 = C` and full column equal to
`_root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C` on `[0, b]`. -/
theorem th_ODE_scalar_caratheodory_exists {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (C : Matrix (Fin n) (Fin 1) 𝕜)
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume) :
    let U_sol : ℝ → Matrix (Fin n) (Fin 1) 𝕜 :=
      _root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C
    let u_sol : ℝ → 𝕜 := fun x ↦ U_sol x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0
    IsScalarLinearODESolOn a f b u_sol ∧
      companionVector n (Icc 0 b) u_sol 0 = C ∧
      EqOn (companionVector n (Icc 0 b) u_sol) U_sol (Icc 0 b) ∧
      ∀ x ∈ Icc 0 b,
        u_sol x = (TauCeti.dysonSeriesLeft (companionMatrix a) x * C +
          TauCeti.dysonSeriesLeft (companionMatrix a) x *
            (∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-companionMatrix a) s *
              companionForcing (n := n) f s)) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0 := by
  intro U_sol u_sol
  have hA := isBoundedIntegrableOn_companionMatrix hb.le ha
  have hF := integrableOn_companionForcing (n := n) hf
  have hU_cont := _root_.Matrix.continuousOn_linearLeftSol C hA hF
  have hU_int : ∀ x ∈ Icc 0 b,
      U_sol x = U_sol 0 +
        ∫ s in (0 : ℝ)..x, (companionMatrix a s * U_sol s + companionForcing f s) := by
    have hcar :=
      (_root_.Matrix.caratheodoryLinearLeft_iff hA hF).mpr (Set.eqOn_refl U_sol (Icc 0 b))
    intro x hx
    have h0 : U_sol 0 = C := _root_.Matrix.linearLeftSol_zero _ _ C
    rw [h0]
    exact hcar.2.2 x hx
  obtain ⟨heq_vec, hsol⟩ := companion_caratheodory_extract hn hb ha hf hU_cont hU_int
  have h0 : companionVector n (Icc 0 b) u_sol 0 = C := by
    rw [← heq_vec (left_mem_Icc.mpr hb.le)]
    exact _root_.Matrix.linearLeftSol_zero _ _ C
  refine ⟨hsol, h0, heq_vec.symm, fun x _ ↦ ?_⟩
  dsimp only [u_sol, U_sol]
  rw [Matrix.linearLeftSol_eq_add_mul]

/-- **Exact Carathéodory characterization of $n$-th order scalar linear ODEs (Eq. (1) via
Theorem 2.1)**: for `0 < n`, `0 < b`, bounded integrable `a j`, and integrable `f` on `[0, b]`,
`u` satisfies `ODE.IsScalarLinearODESolOn a f b u` with initial jet
`companionVector n (Icc 0 b) u 0 = C` if and only if `u` agrees on `[0, b]` with the bottom entry
of `_root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C`. -/
theorem th_ODE_scalar_caratheodory_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f u : ℝ → 𝕜} {b : ℝ} {C : Matrix (Fin n) (Fin 1) 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume) :
    (IsScalarLinearODESolOn a f b u ∧ companionVector n (Icc 0 b) u 0 = C) ↔
      EqOn u
        (fun x ↦ _root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C x
          ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0)
        (Icc 0 b) := by
  have hA := isBoundedIntegrableOn_companionMatrix hb.le ha
  have hF := integrableOn_companionForcing (n := n) hf
  obtain ⟨hsol_ex, h0_ex, _, _⟩ := th_ODE_scalar_caratheodory_exists a f b C hn hb ha hf
  constructor
  · rintro ⟨hu, h0⟩ x hx
    have hcomp := (isScalarLinearODESolOn_iff_companion hn hb ha hf).mp hu
    have hU := (_root_.Matrix.ac_ae_hasDerivAt_linearLeft_iff hA hF).mp ⟨hcomp.1, h0, hcomp.2⟩
    have hmat := congrArg (fun M : Matrix (Fin n) (Fin 1) 𝕜 ↦
      M ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0) (hU hx)
    simpa only [companionVector_last hn] using hmat
  · intro heq
    refine ⟨isScalarLinearODESolOn_congr hb.le heq hsol_ex, ?_⟩
    rw [companionVector_congr heq (left_mem_Icc.mpr hb.le)]
    exact h0_ex

/-- **Existence and companion reconstruction for classical $n$-th order scalar linear ODEs
(Eq. (1) via Theorem 2.1)**: for `0 < n`, `0 < b`, continuous `a j` and `f` on
`[0, b]`, and any initial jet `C`, the bottom entry of
`_root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C` solves
`ODE.IsClassicalScalarODESolOn a f b u` with initial jet `C` and full companion column equal to
`_root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C` on `[0, b]`. -/
theorem th_ODE_scalar_classical_exists {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (C : Matrix (Fin n) (Fin 1) 𝕜)
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, ContinuousOn (a j) (Icc 0 b)) (hf : ContinuousOn f (Icc 0 b)) :
    let U_sol : ℝ → Matrix (Fin n) (Fin 1) 𝕜 :=
      _root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C
    let u_sol : ℝ → 𝕜 := fun x ↦ U_sol x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0
    IsClassicalScalarODESolOn a f b u_sol ∧
      companionVector n (Icc 0 b) u_sol 0 = C ∧
      EqOn (companionVector n (Icc 0 b) u_sol) U_sol (Icc 0 b) ∧
      ∀ x ∈ Icc 0 b,
        u_sol x = (TauCeti.dysonSeriesLeft (companionMatrix a) x * C +
          TauCeti.dysonSeriesLeft (companionMatrix a) x *
            (∫ s in (0 : ℝ)..x, TauCeti.dysonSeries (-companionMatrix a) s *
              companionForcing (n := n) f s)) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0 := by
  intro U_sol u_sol
  have hA := continuousOn_companionMatrix ha
  have hF := continuousOn_companionForcing (n := n) hf
  have hU_deriv : ∀ x ∈ Icc 0 b,
      HasDerivWithinAt U_sol (companionMatrix a x * U_sol x + companionForcing f x) (Icc 0 b) x :=
    fun x hx ↦ _root_.Matrix.hasDerivWithinAt_linearLeftSol_of_continuousOn C hA hF hx
  obtain ⟨heq_vec, hsol⟩ := companion_hasDerivWithinAt_extract hn hb hU_deriv
  have h0 : companionVector n (Icc 0 b) u_sol 0 = C := by
    rw [← heq_vec (left_mem_Icc.mpr hb.le)]
    exact _root_.Matrix.linearLeftSol_zero _ _ C
  refine ⟨hsol, h0, heq_vec.symm, fun x _ ↦ ?_⟩
  dsimp only [u_sol, U_sol]
  rw [Matrix.linearLeftSol_eq_add_mul]

/-- **Exact classical characterization of $n$-th order scalar linear ODEs (Eq. (1) via
Theorem 2.1)**: for `0 < n`, `0 < b`, continuous coefficients `a j`, and continuous forcing `f`
on `[0, b]`, `u` satisfies `ODE.IsClassicalScalarODESolOn a f b u` with initial jet
`companionVector n (Icc 0 b) u 0 = C` if and only if `u` agrees on `[0, b]` with the bottom entry
of `_root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C`. -/
theorem th_ODE_scalar_classical_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f u : ℝ → 𝕜} {b : ℝ} {C : Matrix (Fin n) (Fin 1) 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, ContinuousOn (a j) (Icc 0 b)) (hf : ContinuousOn f (Icc 0 b)) :
    (IsClassicalScalarODESolOn a f b u ∧ companionVector n (Icc 0 b) u 0 = C) ↔
      EqOn u
        (fun x ↦ _root_.Matrix.linearLeftSol (companionMatrix a) (companionForcing f) C x
          ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0)
        (Icc 0 b) := by
  have hA := continuousOn_companionMatrix ha
  have hF := continuousOn_companionForcing (n := n) hf
  obtain ⟨hsol_ex, h0_ex, _, _⟩ := th_ODE_scalar_classical_exists a f b C hn hb ha hf
  constructor
  · rintro ⟨hu, h0⟩ x hx
    have hcomp := (isClassicalScalarODESolOn_iff_companion hn hb).mp hu
    have hU := _root_.Matrix.eqOn_linearLeftSol_of_hasDerivWithinAt hb.le hA hF
      (fun y hy ↦ (hcomp y hy).continuousWithinAt) h0 hcomp
    have hmat := congrArg (fun M : Matrix (Fin n) (Fin 1) 𝕜 ↦
      M ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0) (hU hx)
    simpa only [companionVector_last hn] using hmat
  · intro heq
    refine ⟨isClassicalScalarODESolOn_congr heq hsol_ex, ?_⟩
    rw [companionVector_congr heq (left_mem_Icc.mpr hb.le)]
    exact h0_ex

end ScalarGeneralSolution

/-! ### 4. Non-constant `n = 2` forced scalar ODE witness -/

section Witness

/-- Non-constant `n = 2` forced harmonic oscillator witness: `u(x) = 1 - Real.cos x` solves
`u'' + u = 1` on `[0, 1]` in the sense of `ODE.IsClassicalScalarODESolOn` with zero initial jet
`u(0) = 0`, `u'(0) = 0`. -/
theorem isClassicalScalarODESolOn_one_sub_cos :
    IsClassicalScalarODESolOn harmonicCompanionCoeff (fun _ ↦ (1 : ℝ)) 1
      (fun x ↦ 1 - Real.cos x) ∧
      companionVector 2 (Icc (0 : ℝ) 1) (fun x ↦ 1 - Real.cos x) 0 = 0 := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let u : ℝ → ℝ := fun x ↦ 1 - Real.cos x
  have h0 : EqOn (iteratedDerivWithin 0 u (Icc 0 1)) u (Icc 0 1) := fun _ _ ↦ rfl
  have h1 : EqOn (iteratedDerivWithin 1 u (Icc 0 1)) Real.sin (Icc 0 1) := by
    intro x hx
    rw [iteratedDerivWithin_one]
    have hd : HasDerivAt u (Real.sin x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by simp)
    exact hd.hasDerivWithinAt.derivWithin (hud x hx)
  have h2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) Real.cos (Icc 0 1) := by
    intro x hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
      derivWithin_congr h1 (h1 hx)]
    exact (Real.hasDerivAt_sin x).hasDerivWithinAt.derivWithin (hud x hx)
  refine ⟨⟨fun k hk ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · interval_cases k
    · exact ((differentiable_const (1 : ℝ)).sub Real.differentiable_cos).differentiableOn.congr h0
    · exact Real.differentiable_sin.differentiableOn.congr h1
  · rw [h2 hx, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, harmonicCompanionCoeff_apply, ↓reduceIte, one_ne_zero,
      Nat.sub_self, zero_mul, one_mul, zero_add, iteratedDerivWithin_zero]
    ring
  · ext i c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    fin_cases i
    · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      rw [companionVector_apply]
      simp only [Nat.sub_zero, _root_.Matrix.zero_apply]
      rw [h1 h01, Real.sin_zero]
    · rw [companionVector_apply]
      simp only [Nat.reduceSub, _root_.Matrix.zero_apply, iteratedDerivWithin_zero, Real.cos_zero,
        sub_self]

/-- Non-constant `n = 2` forced witness connected to `_root_.Matrix.linearLeftSol`: for all
`x ∈ [0, 1]`, `1 - Real.cos x` equals the bottom entry of
`_root_.Matrix.linearLeftSol (companionMatrix harmonicCompanionCoeff)
(companionForcing (fun _ ↦ 1)) 0 x` and takes distinct values at `0` and `1`. -/
theorem one_sub_cos_eq_linearLeftSol :
    (∀ x ∈ Icc (0 : ℝ) 1,
      1 - Real.cos x =
        _root_.Matrix.linearLeftSol (companionMatrix harmonicCompanionCoeff)
          (companionForcing (fun _ ↦ (1 : ℝ))) 0 x ⟨1, by decide⟩ 0) ∧
      (1 - Real.cos 1) ≠ (1 - Real.cos 0) := by
  have ha : ∀ j : Fin 2, ContinuousOn (harmonicCompanionCoeff j) (Icc (0 : ℝ) 1) := fun j ↦ by
    rw [show harmonicCompanionCoeff j = fun _ ↦ if (j : ℕ) = 0 then 0 else 1 from
      funext (harmonicCompanionCoeff_apply j)]
    exact continuousOn_const
  have heq := (th_ODE_scalar_classical_iff (by decide) zero_lt_one ha continuousOn_const).mp
    isClassicalScalarODESolOn_one_sub_cos
  refine ⟨fun x hx ↦ heq hx, ?_⟩
  have hle : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hlt : Real.cos 1 < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle zero_lt_one
  linarith

end Witness

end ODE

end

end Papers.arxiv_1006_4804

end
