module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.AlgebraicLemmas

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Theory of Gadgets 1–16, Complex-Curve Lemmas, and Real-Case Exhaustion

Formalizes all matrix identities, finisher/starter independence proofs, complex-curve eigenvalue
lemmas, real-case algebraic exhaustion, and the `a = b` counterexample + repair for
Kowalczyk and Cai (`arXiv:1001.0464`):

* Concrete matrices for the starter `s`, finisher `F`, Gadgets 1–3, binary recursive Gadgets 4–9
  (`M4`–`M9`), and unary recursive Gadgets 10–16 (`M10`–`M16`).
* Matrix identities for `Lemma mainLemma2` (`Kowalczyk.tex:638-692`) and the planar `#VertexCover`
  gadget (`Gadget 2`).
* Full-rank finisher triples (`F, F M₄, F M₄²` when `ab ≠ 0`; `F, F M₄, F M₅` when `ab = 0`) for
  `Theorem mainBinary` (`Kowalczyk.tex:726-795`) and pairwise linearly independent unary starters
  (`F s, F M₄ s, F M₆ s`) for `Theorem mainUnary` (`Kowalczyk.tex:844-877`).
* `lemma_condition0` (`Kowalczyk.tex:1133-1160`), `lemma_condition2` (`Kowalczyk.tex:1264-1280`),
  `lemma_condition3` (`Kowalczyk.tex:1285-1311`), `lemma_condition4Part1`
  (`Kowalczyk.tex:1316-1337`), and `lemma_condition4Part2` (`Kowalczyk.tex:1341-1360`).
* Kernel-verified `List ℤ` Bézout exhaustion for `Theorem realCase` (`Kowalczyk.tex:1201-1259`),
  avoiding any external CAS (`CylindricalDecomposition`).
* Counterexample to the Mathematica `Resolve` claim at `Kowalczyk.tex:1401` (`Lemma abEqual`) and
  repaired circulant interpolation proof via Gadgets 10 and 11 covering all `a ∈ ℂ \ {0, ±1, ±i}`.
-/

public section

namespace Papers.arxiv_1001_0464

open scoped Matrix ComplexConjugate

/-! ### Concrete Gadget Vectors and Recurrence Matrices -/

/-- Single-vertex binary starter signature vector `s = [a, 1, b]ᵀ`. -/
@[expose] def starterVec (a b : ℂ) : Fin 3 → ℂ := ![a, 1, b]

/-- Simplest binary finisher matrix `F = [[a, 0, 1], [1, 0, b]]`. -/
@[expose] def finisherMat (a b : ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![a, 0, 1; 1, 0, b]

/-- `2 × 2` symmetric edge transfer matrix `[[a, 1], [1, b]]` of `[a, 1, b]`. -/
@[expose] def edgeMat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, 1; 1, b]

/-- Signature matrix of Gadget 1 (`Kowalczyk.tex:678-684`, `figs/gadget1.ps`). -/
@[expose] def gadget1Sig (a b θ₀ θ₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  edgeMat a b * Matrix.diagonal ![θ₀, θ₁] * edgeMat a b

/-- Signature matrix of Gadget 2 (`Kowalczyk.tex:686-691`, `figs/gadget2.ps`). -/
@[expose] def gadget2Sig (a b γ₀ γ₁ θ₀ θ₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  edgeMat a b * Matrix.diagonal ![γ₀, γ₁] * edgeMat a b * Matrix.diagonal ![θ₀, θ₁] *
    edgeMat a b * Matrix.diagonal ![γ₀, γ₁] * edgeMat a b

/-- Signature matrix of Gadget 3 (`Kowalczyk.tex:669-676`, `figs/gadget3.ps`). -/
@[expose] def gadget3Sig (a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b * Matrix.diagonal ![γ₀, γ₁] *
    edgeMat a b * Matrix.diagonal ![θ₀, θ₁] * edgeMat a b * Matrix.diagonal ![γ₀, γ₁] *
    edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b

/-- Recurrence matrix `M₄` of binary recursive Gadget 4 (`Kowalczyk.tex:736-742`). -/
@[expose] def M4 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 3, 2 * a, b;
     a ^ 2, a * b + 1, b ^ 2;
     a, 2 * b, b ^ 3]

/-- Recurrence matrix `M₁₀` of unary recursive Gadget 10 (`Kowalczyk.tex:1141-1144`). -/
@[expose] def M10 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 3 + 1, a + b ^ 2;
     a ^ 2 + b, b ^ 3 + 1]

/-- Recurrence matrix `M₅` of binary recursive Gadget 5 (`Kowalczyk.tex:771-777`, general `(a,b)`
symmetric square of `M₁₀`). -/
@[expose] def M5 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let m00 := a ^ 3 + 1
  let m01 := a + b ^ 2
  let m10 := a ^ 2 + b
  let m11 := b ^ 3 + 1
  !![m00 ^ 2, 2 * m00 * m01, m01 ^ 2;
     m00 * m10, m00 * m11 + m01 * m10, m01 * m11;
     m10 ^ 2, 2 * m10 * m11, m11 ^ 2]

/-- Recurrence matrix `M₆` of binary recursive Gadget 6 (`Kowalczyk.tex:860-865`). -/
@[expose] def M6 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 3 + 1, 0, a ^ 2 + b;
     a ^ 2 + b, 0, a + b ^ 2;
     a + b ^ 2, 0, b ^ 3 + 1]

/-- Recurrence matrix `M₇` of binary recursive Gadget 7 (`Kowalczyk.tex:1209-1214`). -/
@[expose] def M7 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 6 + a ^ 4 * b + a ^ 3 + a ^ 2 * b ^ 2,
     2 * a ^ 4 + 4 * a ^ 2 * b + 2 * a * b ^ 3,
     a ^ 2 + a * b ^ 2 + b ^ 4 + b;
     a ^ 5 + a ^ 3 * b + a ^ 2 + a * b ^ 2,
     a ^ 4 * b + a ^ 3 + 2 * a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 3,
     a ^ 2 * b + a * b ^ 3 + b ^ 5 + b ^ 2;
     a ^ 4 + a ^ 2 * b + a + b ^ 2,
     2 * a ^ 3 * b + 4 * a * b ^ 2 + 2 * b ^ 4,
     a ^ 2 * b ^ 2 + a * b ^ 4 + b ^ 6 + b ^ 3]

/-- Recurrence matrix `M₈` of binary recursive Gadget 8 (`Kowalczyk.tex:1215-1220`). -/
@[expose] def M8 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 6 + 2 * a ^ 3 + 1, 2 * a ^ 4 + 4 * a ^ 2 * b + 2 * b ^ 2, a ^ 2 + 2 * a * b ^ 2 + b ^ 4;
     a ^ 5 + a ^ 3 * b + a ^ 2 + b, 2 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 2 * a * b + 2 * b ^ 3,
     a * b ^ 3 + a + b ^ 5 + b ^ 2;
     a ^ 4 + 2 * a ^ 2 * b + b ^ 2, 2 * a ^ 2 + 4 * a * b ^ 2 + 2 * b ^ 4, b ^ 6 + 2 * b ^ 3 + 1]

/-- Recurrence matrix `M₉` of binary recursive Gadget 9 (`Kowalczyk.tex:1221-1226`). -/
@[expose] def M9 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 6 + 2 * a ^ 3 + a ^ 2 * b ^ 2,
     2 * a ^ 4 + 2 * a ^ 2 * b + 2 * a * b ^ 3 + 2 * a,
     a ^ 2 + b ^ 4 + 2 * b;
     a ^ 5 + 2 * a ^ 2 + a * b ^ 2,
     a ^ 4 * b + a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 3 + 1,
     a ^ 2 * b + b ^ 5 + 2 * b ^ 2;
     a ^ 4 + 2 * a + b ^ 2,
     2 * a ^ 3 * b + 2 * a * b ^ 2 + 2 * b ^ 4 + 2 * b,
     a ^ 2 * b ^ 2 + b ^ 6 + 2 * b ^ 3]

/-- Recurrence matrix `M₁₁` of unary recursive Gadget 11 (`Kowalczyk.tex:1145-1148`). -/
@[expose] def M11 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 3 + a * b, a + b ^ 2;
     a ^ 2 + b, a * b + b ^ 3]

/-- Recurrence matrix `M₁₂` of unary recursive Gadget 12 (`Kowalczyk.tex:1271-1275`). -/
@[expose] def M12 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 6 + 2 * a ^ 4 * b + a ^ 3 + 3 * a ^ 2 * b ^ 2 + a * b ^ 4,
     a ^ 4 + 3 * a ^ 2 * b + 2 * a * b ^ 3 + b ^ 5 + b ^ 2;
     a ^ 5 + 2 * a ^ 3 * b + a ^ 2 + 3 * a * b ^ 2 + b ^ 4,
     a ^ 4 * b + 3 * a ^ 2 * b ^ 2 + 2 * a * b ^ 4 + b ^ 6 + b ^ 3]

/-- Recurrence matrix `M₁₃` of unary recursive Gadget 13 (`Kowalczyk.tex:1295-1299`). -/
@[expose] def M13 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 6 + 3 * a ^ 3 + 3 * a * b + b ^ 3,
     a ^ 4 + 2 * a ^ 2 * b + a * b ^ 3 + a + b ^ 5 + 2 * b ^ 2;
     a ^ 5 + a ^ 3 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + b ^ 4 + b,
     a ^ 3 + 3 * a * b + b ^ 6 + 3 * b ^ 3]

/-- Recurrence matrix `M₁₄` of unary recursive Gadget 14 (`Kowalczyk.tex:1329-1332`). -/
@[expose] def M14 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 6 + 3 * a ^ 3 + a ^ 2 * b ^ 2 + a * b + b ^ 3 + 1,
     a ^ 4 + 2 * a ^ 2 * b + a * b ^ 3 + a + b ^ 5 + 2 * b ^ 2;
     a ^ 5 + a ^ 3 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + b ^ 4 + b,
     a ^ 3 + a ^ 2 * b ^ 2 + a * b + b ^ 6 + 3 * b ^ 3 + 1]

/-- Recurrence matrix `M₁₅` of unary recursive Gadget 15 (`Kowalczyk.tex:1350-1353`). -/
@[expose] def M15 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 6 + a ^ 4 * b + 2 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a * b + b ^ 3,
     a ^ 4 + 3 * a ^ 2 * b + 2 * a * b ^ 3 + b ^ 5 + b ^ 2;
     a ^ 5 + 2 * a ^ 3 * b + a ^ 2 + 3 * a * b ^ 2 + b ^ 4,
     a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 6 + 2 * b ^ 3]

/-- Recurrence matrix `M₁₆` of unary recursive Gadget 16 (`Kowalczyk.tex:1354-1357`). -/
@[expose] def M16 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 6 + a ^ 4 * b + 2 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a * b + b ^ 3,
     a ^ 4 + a ^ 3 * b ^ 2 + a ^ 2 * b + 2 * a * b ^ 3 + a + b ^ 5 + b ^ 2;
     a ^ 5 + 2 * a ^ 3 * b + a ^ 2 * b ^ 3 + a ^ 2 + a * b ^ 2 + b ^ 4 + b,
     a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 6 + 2 * b ^ 3]

/-- The `2 × 2` symmetric restriction of Gadget 4 when `a = b` (`Kowalczyk.tex:1401`). -/
@[expose] def M4Sym (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a * (a ^ 2 + 1), 2 * a;
     2 * a ^ 2, a ^ 2 + 1]

@[simp] theorem starterVec_zero (a b : ℂ) : starterVec a b 0 = a := rfl
@[simp] theorem starterVec_one (a b : ℂ) : starterVec a b 1 = 1 := rfl
@[simp] theorem starterVec_two (a b : ℂ) : starterVec a b 2 = b := rfl

theorem finisherMat_row_zero (a b : ℂ) : finisherMat a b 0 = ![a, 0, 1] := rfl
theorem finisherMat_row_one (a b : ℂ) : finisherMat a b 1 = ![1, 0, b] := rfl

theorem edgeMat_row_zero (a b : ℂ) : edgeMat a b 0 = ![a, 1] := rfl
theorem edgeMat_row_one (a b : ℂ) : edgeMat a b 1 = ![1, b] := rfl

theorem gadget1Sig_eq_mul (a b θ₀ θ₁ : ℂ) :
    gadget1Sig a b θ₀ θ₁ = edgeMat a b * Matrix.diagonal ![θ₀, θ₁] * edgeMat a b := rfl

theorem gadget2Sig_eq_mul (a b γ₀ γ₁ θ₀ θ₁ : ℂ) :
    gadget2Sig a b γ₀ γ₁ θ₀ θ₁ =
      edgeMat a b * Matrix.diagonal ![γ₀, γ₁] * edgeMat a b * Matrix.diagonal ![θ₀, θ₁] *
        edgeMat a b * Matrix.diagonal ![γ₀, γ₁] * edgeMat a b := rfl

theorem gadget3Sig_eq_mul (a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ : ℂ) :
    gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ =
      edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b * Matrix.diagonal ![γ₀, γ₁] *
        edgeMat a b * Matrix.diagonal ![θ₀, θ₁] * edgeMat a b * Matrix.diagonal ![γ₀, γ₁] *
        edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b := rfl

theorem M4_row_zero (a b : ℂ) : M4 a b 0 = ![a ^ 3, 2 * a, b] := rfl
theorem M4_row_one (a b : ℂ) : M4 a b 1 = ![a ^ 2, a * b + 1, b ^ 2] := rfl
theorem M4_row_two (a b : ℂ) : M4 a b 2 = ![a, 2 * b, b ^ 3] := rfl

theorem M5_row_zero (a b : ℂ) :
    M5 a b 0 = ![(a ^ 3 + 1) ^ 2, 2 * (a ^ 3 + 1) * (a + b ^ 2), (a + b ^ 2) ^ 2] := rfl
theorem M5_row_one (a b : ℂ) :
    M5 a b 1 = ![(a ^ 3 + 1) * (a ^ 2 + b),
      (a ^ 3 + 1) * (b ^ 3 + 1) + (a + b ^ 2) * (a ^ 2 + b), (a + b ^ 2) * (b ^ 3 + 1)] := rfl
theorem M5_row_two (a b : ℂ) :
    M5 a b 2 = ![(a ^ 2 + b) ^ 2, 2 * (a ^ 2 + b) * (b ^ 3 + 1), (b ^ 3 + 1) ^ 2] := rfl

theorem M6_row_zero (a b : ℂ) : M6 a b 0 = ![a ^ 3 + 1, 0, a ^ 2 + b] := rfl
theorem M6_row_one (a b : ℂ) : M6 a b 1 = ![a ^ 2 + b, 0, a + b ^ 2] := rfl
theorem M6_row_two (a b : ℂ) : M6 a b 2 = ![a + b ^ 2, 0, b ^ 3 + 1] := rfl

theorem M7_row_zero (a b : ℂ) :
    M7 a b 0 = ![a ^ 6 + a ^ 4 * b + a ^ 3 + a ^ 2 * b ^ 2,
      2 * a ^ 4 + 4 * a ^ 2 * b + 2 * a * b ^ 3, a ^ 2 + a * b ^ 2 + b ^ 4 + b] := rfl
theorem M7_row_one (a b : ℂ) :
    M7 a b 1 = ![a ^ 5 + a ^ 3 * b + a ^ 2 + a * b ^ 2,
      a ^ 4 * b + a ^ 3 + 2 * a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 3,
      a ^ 2 * b + a * b ^ 3 + b ^ 5 + b ^ 2] := rfl
theorem M7_row_two (a b : ℂ) :
    M7 a b 2 = ![a ^ 4 + a ^ 2 * b + a + b ^ 2, 2 * a ^ 3 * b + 4 * a * b ^ 2 + 2 * b ^ 4,
      a ^ 2 * b ^ 2 + a * b ^ 4 + b ^ 6 + b ^ 3] := rfl

theorem M8_row_zero (a b : ℂ) :
    M8 a b 0 = ![a ^ 6 + 2 * a ^ 3 + 1, 2 * a ^ 4 + 4 * a ^ 2 * b + 2 * b ^ 2,
      a ^ 2 + 2 * a * b ^ 2 + b ^ 4] := rfl
theorem M8_row_one (a b : ℂ) :
    M8 a b 1 = ![a ^ 5 + a ^ 3 * b + a ^ 2 + b,
      2 * a ^ 3 + 2 * a ^ 2 * b ^ 2 + 2 * a * b + 2 * b ^ 3, a * b ^ 3 + a + b ^ 5 + b ^ 2] := rfl
theorem M8_row_two (a b : ℂ) :
    M8 a b 2 = ![a ^ 4 + 2 * a ^ 2 * b + b ^ 2, 2 * a ^ 2 + 4 * a * b ^ 2 + 2 * b ^ 4,
      b ^ 6 + 2 * b ^ 3 + 1] := rfl

theorem M9_row_zero (a b : ℂ) :
    M9 a b 0 = ![a ^ 6 + 2 * a ^ 3 + a ^ 2 * b ^ 2,
      2 * a ^ 4 + 2 * a ^ 2 * b + 2 * a * b ^ 3 + 2 * a, a ^ 2 + b ^ 4 + 2 * b] := rfl
theorem M9_row_one (a b : ℂ) :
    M9 a b 1 = ![a ^ 5 + 2 * a ^ 2 + a * b ^ 2,
      a ^ 4 * b + a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 3 + 1,
      a ^ 2 * b + b ^ 5 + 2 * b ^ 2] := rfl
theorem M9_row_two (a b : ℂ) :
    M9 a b 2 = ![a ^ 4 + 2 * a + b ^ 2, 2 * a ^ 3 * b + 2 * a * b ^ 2 + 2 * b ^ 4 + 2 * b,
      a ^ 2 * b ^ 2 + b ^ 6 + 2 * b ^ 3] := rfl

theorem M10_row_zero (a b : ℂ) : M10 a b 0 = ![a ^ 3 + 1, a + b ^ 2] := rfl
theorem M10_row_one (a b : ℂ) : M10 a b 1 = ![a ^ 2 + b, b ^ 3 + 1] := rfl

theorem M11_row_zero (a b : ℂ) : M11 a b 0 = ![a ^ 3 + a * b, a + b ^ 2] := rfl
theorem M11_row_one (a b : ℂ) : M11 a b 1 = ![a ^ 2 + b, a * b + b ^ 3] := rfl

theorem M12_row_zero (a b : ℂ) :
    M12 a b 0 = ![a ^ 6 + 2 * a ^ 4 * b + a ^ 3 + 3 * a ^ 2 * b ^ 2 + a * b ^ 4,
      a ^ 4 + 3 * a ^ 2 * b + 2 * a * b ^ 3 + b ^ 5 + b ^ 2] := rfl
theorem M12_row_one (a b : ℂ) :
    M12 a b 1 = ![a ^ 5 + 2 * a ^ 3 * b + a ^ 2 + 3 * a * b ^ 2 + b ^ 4,
      a ^ 4 * b + 3 * a ^ 2 * b ^ 2 + 2 * a * b ^ 4 + b ^ 6 + b ^ 3] := rfl

theorem M13_row_zero (a b : ℂ) :
    M13 a b 0 = ![a ^ 6 + 3 * a ^ 3 + 3 * a * b + b ^ 3,
      a ^ 4 + 2 * a ^ 2 * b + a * b ^ 3 + a + b ^ 5 + 2 * b ^ 2] := rfl
theorem M13_row_one (a b : ℂ) :
    M13 a b 1 = ![a ^ 5 + a ^ 3 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + b ^ 4 + b,
      a ^ 3 + 3 * a * b + b ^ 6 + 3 * b ^ 3] := rfl

theorem M14_row_zero (a b : ℂ) :
    M14 a b 0 = ![a ^ 6 + 3 * a ^ 3 + a ^ 2 * b ^ 2 + a * b + b ^ 3 + 1,
      a ^ 4 + 2 * a ^ 2 * b + a * b ^ 3 + a + b ^ 5 + 2 * b ^ 2] := rfl
theorem M14_row_one (a b : ℂ) :
    M14 a b 1 = ![a ^ 5 + a ^ 3 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + b ^ 4 + b,
      a ^ 3 + a ^ 2 * b ^ 2 + a * b + b ^ 6 + 3 * b ^ 3 + 1] := rfl

theorem M15_row_zero (a b : ℂ) :
    M15 a b 0 = ![a ^ 6 + a ^ 4 * b + 2 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a * b + b ^ 3,
      a ^ 4 + 3 * a ^ 2 * b + 2 * a * b ^ 3 + b ^ 5 + b ^ 2] := rfl
theorem M15_row_one (a b : ℂ) :
    M15 a b 1 = ![a ^ 5 + 2 * a ^ 3 * b + a ^ 2 + 3 * a * b ^ 2 + b ^ 4,
      a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 6 + 2 * b ^ 3] := rfl

theorem M16_row_zero (a b : ℂ) :
    M16 a b 0 = ![a ^ 6 + a ^ 4 * b + 2 * a ^ 3 + a ^ 2 * b ^ 2 + 2 * a * b + b ^ 3,
      a ^ 4 + a ^ 3 * b ^ 2 + a ^ 2 * b + 2 * a * b ^ 3 + a + b ^ 5 + b ^ 2] := rfl
theorem M16_row_one (a b : ℂ) :
    M16 a b 1 = ![a ^ 5 + 2 * a ^ 3 * b + a ^ 2 * b ^ 3 + a ^ 2 + a * b ^ 2 + b ^ 4 + b,
      a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 4 + 2 * a * b + b ^ 6 + 2 * b ^ 3] := rfl

theorem M4Sym_row_zero (a : ℂ) : M4Sym a 0 = ![a * (a ^ 2 + 1), 2 * a] := rfl
theorem M4Sym_row_one (a : ℂ) : M4Sym a 1 = ![2 * a ^ 2, a ^ 2 + 1] := rfl

theorem M4Sym_trace (a : ℂ) : (M4Sym a).trace = a * (a ^ 2 + 1) + (a ^ 2 + 1) := by
  simp [M4Sym, Matrix.trace_fin_two]

theorem M4Sym_det (a : ℂ) : (M4Sym a).det = a * (a ^ 2 + 1) * (a ^ 2 + 1) - 2 * a * (2 * a ^ 2) :=
  by simp [M4Sym, Matrix.det_fin_two]

/-! ### Gadget 1, 2, 3 Identities (`Lemma mainLemma2` and Planar `#VertexCover`) -/

private theorem mul_diag_edge (p q r s d₀ d₁ a b : ℂ) :
    (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![d₀, d₁] * !![a, 1; 1, b] =
      !![p * d₀ * a + q * d₁, p * d₀ + q * d₁ * b;
         r * d₀ * a + s * d₁, r * d₀ + s * d₁ * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem gadget1_case2 {b : ℂ} (hb : b ≠ 0) :
    gadget1Sig 0 b b b⁻¹ = !![b⁻¹, 1; 1, 2 * b] := by
  rw [gadget1Sig, edgeMat, mul_diag_edge]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb] ; ring

theorem gadget2_case3 {a b : ℂ} (hab : a * b = -1) :
    gadget2Sig a b (-3 / a) a (1 / (6 * a)) (-a / 24) = !![0, 1; 1, 5 / (2 * a)] := by
  have ha : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; norm_num at hab
  have hb : b = -1 / a := by
    rw [eq_div_iff ha]; linear_combination hab
  subst hb
  rw [gadget2Sig, edgeMat, mul_diag_edge, mul_diag_edge, mul_diag_edge]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha] <;> ring

theorem gadget3_case1 {a b : ℂ} (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1) (habm1 : a * b ≠ -1) :
    gadget3Sig a b (-b / (a * b - 1)) (a / (a * b - 1)) (-(a ^ 2)⁻¹)
      (b⁻¹ * (1 + a * b)⁻¹) ((a * b + 1) / (1 - a * b)) (-a ^ 2 * (a * b + 1) / (1 - a * b)) =
      !![0, 1; 1, 1] := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb : b ≠ 0 := right_ne_zero_of_mul hab0
  have h1 : a * b - 1 ≠ 0 := sub_ne_zero.mpr hab1
  have h1' : b * a - 1 ≠ 0 := by rw [mul_comm]; exact h1
  have h2 : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab1.symm
  have h2' : 1 - b * a ≠ 0 := by rw [mul_comm]; exact h2
  have h3 : 1 + a * b ≠ 0 := fun h => habm1 (by linear_combination h)
  have h3' : 1 + b * a ≠ 0 := by rw [mul_comm]; exact h3
  rw [gadget3Sig, edgeMat, mul_diag_edge, mul_diag_edge, mul_diag_edge, mul_diag_edge,
    mul_diag_edge]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha, hb, h1, h1', h2, h2', h3, h3'] <;> ring

/-- Gadget 2 on `[0, 1, 1]` realizing `[-1/3, 1, 0]` for the planar `#VertexCover` reduction from
`SharpDrawnPlanarPositiveOneInExactThreeSATThree`. -/
theorem gadget2_vc_reduction :
    gadget2Sig 0 1 (-7 / 4) 1 (3 / 7) (-16 / 21) = !![-1 / 3, 1; 1, 0] := by
  rw [gadget2Sig, edgeMat, mul_diag_edge, mul_diag_edge, mul_diag_edge]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-! ### Finisher Triples (`mainBinary`) and Unary Starters (`mainUnary`) -/

private def cross3 (x y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private theorem dotProduct_cross3_eq_zero_of_mem_rowSpace (F : Matrix (Fin 2) (Fin 3) ℂ)
    {u : Fin 3 → ℂ} (hu : u ∈ rowSpace F) :
    cross3 (fun j => F 0 j) (fun j => F 1 j) ⬝ᵥ u = 0 := by
  obtain ⟨w, rfl⟩ := (mem_rowSpace_iff F u).mp hu
  simp only [cross3, dotProduct, Matrix.vecMul, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private theorem rank_eq_two_of_cross3_ne_zero (F : Matrix (Fin 2) (Fin 3) ℂ)
    (hc : cross3 (fun j => F 0 j) (fun j => F 1 j) ≠ 0) :
    F.rank = 2 := by
  have hli : LinearIndependent ℂ (fun i : Fin 2 => fun j : Fin 3 => F i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 * F 0 0 + g 1 * F 1 0 = 0 := by
      simpa [Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 0 * F 0 1 + g 1 * F 1 1 = 0 := by
      simpa [Fin.sum_univ_two] using congrFun hg 1
    have h2 : g 0 * F 0 2 + g 1 * F 1 2 = 0 := by
      simpa [Fin.sum_univ_two] using congrFun hg 2
    have hne : F 0 1 * F 1 2 - F 0 2 * F 1 1 ≠ 0 ∨
        F 0 2 * F 1 0 - F 0 0 * F 1 2 ≠ 0 ∨
        F 0 0 * F 1 1 - F 0 1 * F 1 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc
      ext k; fin_cases k <;> simp [cross3, hall]
    fin_cases i
    · rcases hne with hd | hd | hd
      · have : g 0 * (F 0 1 * F 1 2 - F 0 2 * F 1 1) = 0 := by
          linear_combination F 1 2 * h1 - F 1 1 * h2
        exact (mul_eq_zero.mp this).resolve_right hd
      · have : g 0 * (F 0 2 * F 1 0 - F 0 0 * F 1 2) = 0 := by
          linear_combination F 1 0 * h2 - F 1 2 * h0
        exact (mul_eq_zero.mp this).resolve_right hd
      · have : g 0 * (F 0 0 * F 1 1 - F 0 1 * F 1 0) = 0 := by
          linear_combination F 1 1 * h0 - F 1 0 * h1
        exact (mul_eq_zero.mp this).resolve_right hd
    · rcases hne with hd | hd | hd
      · have : g 1 * (F 0 1 * F 1 2 - F 0 2 * F 1 1) = 0 := by
          linear_combination F 0 1 * h2 - F 0 2 * h1
        exact (mul_eq_zero.mp this).resolve_right hd
      · have : g 1 * (F 0 2 * F 1 0 - F 0 0 * F 1 2) = 0 := by
          linear_combination F 0 2 * h0 - F 0 0 * h2
        exact (mul_eq_zero.mp this).resolve_right hd
      · have : g 1 * (F 0 0 * F 1 1 - F 0 1 * F 1 0) = 0 := by
          linear_combination F 0 0 * h1 - F 0 1 * h0
        exact (mul_eq_zero.mp this).resolve_right hd
  rw [rank_eq_finrank_rowSpace, finrank_rowSpace_eq_of_linearIndependent hli]

private theorem rowSpace_inf_eq_bot_of_cross3_det_ne_zero (F₁ F₂ F₃ : Matrix (Fin 2) (Fin 3) ℂ)
    (hdet : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
      cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
      cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det ≠ 0) :
    rowSpace F₁ ⊓ rowSpace F₂ ⊓ rowSpace F₃ = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  simp only [Submodule.mem_inf, Submodule.mem_bot] at hu ⊢
  rcases hu with ⟨⟨h1, h2⟩, h3⟩
  let V : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
      cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
      cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]
  have hVu : V *ᵥ u = 0 := by
    ext i
    fin_cases i
    · exact dotProduct_cross3_eq_zero_of_mem_rowSpace F₁ h1
    · exact dotProduct_cross3_eq_zero_of_mem_rowSpace F₂ h2
    · exact dotProduct_cross3_eq_zero_of_mem_rowSpace F₃ h3
  by_contra hu0
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hVu⟩)

/-- When `a * b ≠ 0`, `a * b ≠ 1`, `a³ ≠ b³`, the finisher triple `(F, F M₄, F M₄²)` has full rank
`2` each and trivial row-space intersection (`Kowalczyk.tex:727-765`). -/
theorem finisher_triple_ab_ne_zero {a b : ℂ} (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1)
    (hcube : a ^ 3 ≠ b ^ 3) :
    let F₁ := finisherMat a b
    let F₂ := finisherMat a b * M4 a b
    let F₃ := finisherMat a b * M4 a b ^ 2
    F₁.rank = 2 ∧ F₂.rank = 2 ∧ F₃.rank = 2 ∧
      rowSpace F₁ ⊓ rowSpace F₂ ⊓ rowSpace F₃ = ⊥ := by
  intro F₁ F₂ F₃
  have h1 : a * b - 1 ≠ 0 := sub_ne_zero.mpr hab1
  have h3 : a ^ 3 - b ^ 3 ≠ 0 := sub_ne_zero.mpr hcube
  have ha : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb : b ≠ 0 := right_ne_zero_of_mul hab0
  have hdetV : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
      cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
      cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det =
      4 * a * b * (a * b - 1) ^ 7 * (a ^ 3 - b ^ 3) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, cross3, F₁, F₂, F₃, sq, finisherMat, M4,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hdet_ne : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
      cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
      cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det ≠ 0 := by
    rw [hdetV]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
      (pow_ne_zero 7 h1)) h3
  have hc1 : cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j) ≠ 0 := fun h =>
    hdet_ne (by
      rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 3)]
      intro j; simp [h])
  have hc2 : cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j) ≠ 0 := fun h =>
    hdet_ne (by
      rw [Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3)]
      intro j; simp [h])
  have hc3 : cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j) ≠ 0 := fun h =>
    hdet_ne (by
      rw [Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3)]
      intro j; simp [h])
  exact ⟨rank_eq_two_of_cross3_ne_zero F₁ hc1, rank_eq_two_of_cross3_ne_zero F₂ hc2,
    rank_eq_two_of_cross3_ne_zero F₃ hc3,
    rowSpace_inf_eq_bot_of_cross3_det_ne_zero F₁ F₂ F₃ hdet_ne⟩

/-- When `a * b = 0` and `a³ ≠ b³`, the finisher triple `(F, F M₄, F M₅)` has full rank `2` each
and trivial row-space intersection (`Kowalczyk.tex:766-795`). -/
theorem finisher_triple_ab_eq_zero {a b : ℂ} (hab0 : a * b = 0) (hcube : a ^ 3 ≠ b ^ 3) :
    let F₁ := finisherMat a b
    let F₂ := finisherMat a b * M4 a b
    let F₃ := finisherMat a b * M5 a b
    F₁.rank = 2 ∧ F₂.rank = 2 ∧ F₃.rank = 2 ∧
      rowSpace F₁ ⊓ rowSpace F₂ ⊓ rowSpace F₃ = ⊥ := by
  intro F₁ F₂ F₃
  have hdet_ne : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
      cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
      cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det ≠ 0 := by
    rcases mul_eq_zero.mp hab0 with rfl | rfl
    · have hb : b ≠ 0 := fun h => hcube (by simp [h])
      have hdetV : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
          cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
          cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det = 4 * b ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, cross3, F₁, F₂, F₃, finisherMat, M4, M5,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hdetV]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)
    · have ha : a ≠ 0 := fun h => hcube (by simp [h])
      have hdetV : (Matrix.of ![cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j),
          cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j),
          cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j)]).det = -4 * a ^ 3 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, cross3, F₁, F₂, F₃, finisherMat, M4, M5,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hdetV]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have hc1 : cross3 (fun j => F₁ 0 j) (fun j => F₁ 1 j) ≠ 0 := fun h =>
    hdet_ne (by rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 3)]; intro j; simp [h])
  have hc2 : cross3 (fun j => F₂ 0 j) (fun j => F₂ 1 j) ≠ 0 := fun h =>
    hdet_ne (by rw [Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3)]; intro j; simp [h])
  have hc3 : cross3 (fun j => F₃ 0 j) (fun j => F₃ 1 j) ≠ 0 := fun h =>
    hdet_ne (by rw [Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3)]; intro j; simp [h])
  exact ⟨rank_eq_two_of_cross3_ne_zero F₁ hc1, rank_eq_two_of_cross3_ne_zero F₂ hc2,
    rank_eq_two_of_cross3_ne_zero F₃ hc3,
    rowSpace_inf_eq_bot_of_cross3_det_ne_zero F₁ F₂ F₃ hdet_ne⟩

/-- The three universal unary starter vectors `F s`, `F M₄ s`, and `F M₆ s` are pairwise linearly
independent whenever `a * b ≠ 1` and `a³ ≠ b³` (`Kowalczyk.tex:867-871`). -/
theorem unary_starters_pairwiseLinIndep {a b : ℂ} (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3) :
    let u₁ := finisherMat a b *ᵥ starterVec a b
    let u₂ := finisherMat a b *ᵥ (M4 a b *ᵥ starterVec a b)
    let u₃ := finisherMat a b *ᵥ (M6 a b *ᵥ starterVec a b)
    PairwiseLinIndep u₂ u₁ ∧ PairwiseLinIndep u₃ u₁ ∧ PairwiseLinIndep u₂ u₃ := by
  intro u₁ u₂ u₃
  have h1 : a * b - 1 ≠ 0 := sub_ne_zero.mpr hab1
  have h3 : a ^ 3 - b ^ 3 ≠ 0 := sub_ne_zero.mpr hcube
  have hd1 : u₂ 0 * u₁ 1 - u₂ 1 * u₁ 0 = (a * b - 1) ^ 2 * (a ^ 3 - b ^ 3) := by
    simp only [u₁, u₂, finisherMat, M4, starterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hd2 : u₃ 0 * u₁ 1 - u₃ 1 * u₁ 0 = (a * b - 1) ^ 2 * (a ^ 3 - b ^ 3) := by
    simp only [u₁, u₃, finisherMat, M6, starterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hd3 : u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0 = (a * b - 1) ^ 3 * (a ^ 3 - b ^ 3) := by
    simp only [u₂, u₃, finisherMat, M4, M6, starterVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨(pairwiseLinIndep_fin2_iff u₂ u₁).mpr ?_,
    (pairwiseLinIndep_fin2_iff u₃ u₁).mpr ?_,
    (pairwiseLinIndep_fin2_iff u₂ u₃).mpr ?_⟩
  · rw [hd1]; exact mul_ne_zero (pow_ne_zero 2 h1) h3
  · rw [hd2]; exact mul_ne_zero (pow_ne_zero 2 h1) h3
  · rw [hd3]; exact mul_ne_zero (pow_ne_zero 3 h1) h3

/-- Any `2 × 2` matrix with distinct eigenvalues has at most two pairwise linearly independent
column eigenvectors; hence among three pairwise linearly independent vectors at least one is
nonzero and not a column eigenvector (`Kowalczyk.tex:871-876`). -/
theorem exists_non_eigenvector_of_three_pairwiseLinIndep {M : Matrix (Fin 2) (Fin 2) ℂ}
    {α β : ℂ} (hα : M.charpoly.IsRoot α) (hβ : M.charpoly.IsRoot β) (hne : α ≠ β)
    {u₁ u₂ u₃ : Fin 2 → ℂ}
    (h12 : PairwiseLinIndep u₁ u₂) (h13 : PairwiseLinIndep u₁ u₃)
    (h23 : PairwiseLinIndep u₂ u₃) :
    (u₁ ≠ 0 ∧ ∀ c : ℂ, M *ᵥ u₁ ≠ c • u₁) ∨
      (u₂ ≠ 0 ∧ ∀ c : ℂ, M *ᵥ u₂ ≠ c • u₂) ∨
      (u₃ ≠ 0 ∧ ∀ c : ℂ, M *ᵥ u₃ ≠ c • u₃) := by
  have hu1 : u₁ ≠ 0 := fun h => h12.ne_zero (0 : Fin 2) (by simp [h])
  have hu2 : u₂ ≠ 0 := fun h => h12.ne_zero (1 : Fin 2) (by simp [h])
  have hu3 : u₃ ≠ 0 := fun h => h13.ne_zero (1 : Fin 2) (by simp [h])
  have heig_root : ∀ (u : Fin 2 → ℂ) (c : ℂ), u ≠ 0 → M *ᵥ u = c • u → c = α ∨ c = β := by
    intro u c hu hmu
    obtain ⟨α', β', hfac, _, _⟩ := exists_eigenvalues_fin_two M
    have hdet0 : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmu, sub_self]
    have hcr : M.charpoly.IsRoot c := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin 2) c = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc, hdet0]
    have hroot_iff : ∀ z : ℂ, M.charpoly.IsRoot z ↔ z = α' ∨ z = β' := fun z => by
      simp [Polynomial.IsRoot, hfac, sub_eq_zero]
    have hα' := (hroot_iff α).mp hα
    have hβ' := (hroot_iff β).mp hβ
    have hc' := (hroot_iff c).mp hcr
    rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl
    · exact absurd rfl hne
    · exact hc'
    · exact hc'.symm
    · exact absurd rfl hne
  -- Two linearly independent eigenvectors for the same eigenvalue c would force M = c • 1,
  -- contradicting distinct eigenvalues α ≠ β.
  have hsame : ∀ (u v : Fin 2 → ℂ) (c : ℂ), PairwiseLinIndep u v →
      M *ᵥ u = c • u → M *ᵥ v = c • v → False := by
    intro u v c huv hmu hmv
    have hdetuv : u 0 * v 1 - u 1 * v 0 ≠ 0 := (pairwiseLinIndep_fin2_iff u v).mp huv
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![u 0, v 0; u 1, v 1]
    have hMP : M * P = c • P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        [have h := congrFun hmu 0; have h := congrFun hmv 0;
         have h := congrFun hmu 1; have h := congrFun hmv 1] <;>
        simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hPdet : IsUnit P.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      simpa [P, mul_comm (v 0) (u 1)] using hdetuv
    have hMeq : M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc M = M * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
        _ = (M * P) * P⁻¹ := by rw [Matrix.mul_assoc]
        _ = (c • P) * P⁻¹ := by rw [hMP]
        _ = c • (P * P⁻¹) := by rw [Matrix.smul_mul]
        _ = c • 1 := by rw [Matrix.mul_nonsing_inv P hPdet]
    have htrC : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 2 * c := by simp; ring
    have hdetC : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = c ^ 2 := by simp
    have hαc : α = c := by
      rw [Polynomial.IsRoot.def, charpoly_fin_two, hMeq, htrC, hdetC] at hα
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hα
      have hsq : (α - c) ^ 2 = 0 := by linear_combination hα
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hβc : β = c := by
      rw [Polynomial.IsRoot.def, charpoly_fin_two, hMeq, htrC, hdetC] at hβ
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hβ
      have hsq : (β - c) ^ 2 = 0 := by linear_combination hβ
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hne (hαc.trans hβc.symm)
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  obtain ⟨c₁, hc₁⟩ := h1 hu1
  obtain ⟨c₂, hc₂⟩ := h2 hu2
  obtain ⟨c₃, hc₃⟩ := h3 hu3
  rcases heig_root u₁ c₁ hu1 hc₁ with rfl | rfl <;>
    rcases heig_root u₂ c₂ hu2 hc₂ with rfl | rfl <;>
    rcases heig_root u₃ c₃ hu3 hc₃ with rfl | rfl
  · exact hsame u₁ u₂ _ h12 hc₁ hc₂
  · exact hsame u₁ u₂ _ h12 hc₁ hc₂
  · exact hsame u₁ u₃ _ h13 hc₁ hc₃
  · exact hsame u₂ u₃ _ h23 hc₂ hc₃
  · exact hsame u₂ u₃ _ h23 hc₂ hc₃
  · exact hsame u₁ u₃ _ h13 hc₁ hc₃
  · exact hsame u₁ u₂ _ h12 hc₁ hc₂
  · exact hsame u₁ u₂ _ h12 hc₁ hc₂

/-! ### Eigenvalue Norm-Separation Criteria (2 × 2 and 3 × 3) -/

/-- A `2 × 2` matrix is nonsingular and has two eigenvalues of distinct norm. -/
@[expose] def HasDistinctNormNonzeroEigs (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M.det ≠ 0 ∧ ∃ α β : ℂ, M.charpoly.IsRoot α ∧ M.charpoly.IsRoot β ∧ ‖α‖ ≠ ‖β‖

/-- A `3 × 3` matrix is nonsingular and has two eigenvalues of distinct norm. -/
@[expose] def HasDistinctNormNonzeroEigs3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M.det ≠ 0 ∧ ∃ α β : ℂ, M.charpoly.IsRoot α ∧ M.charpoly.IsRoot β ∧ ‖α‖ ≠ ‖β‖

/-- Distinct norms on nonzero complex numbers force their ratio to never be a root of unity. -/
theorem ratio_not_root_of_unity_of_norm_ne {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hnorm : ‖α‖ ≠ ‖β‖) : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1 := by
  intro k hk hpow
  have h1 : (‖α‖ / ‖β‖) ^ k = 1 := by
    have := congrArg norm hpow
    simpa [norm_pow, norm_div] using this
  have hpos : 0 < ‖α‖ / ‖β‖ := div_pos (norm_pos_iff.mpr hα) (norm_pos_iff.mpr hβ)
  have heq : ‖α‖ / ‖β‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (‖α‖ / ‖β‖) ^ k < 1 := pow_lt_one₀ hpos.le hlt (by omega)
      linarith
    · have : 1 < (‖α‖ / ‖β‖) ^ k := one_lt_pow₀ hgt (by omega)
      linarith
  exact hnorm ((div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp heq)

theorem hasDistinctNormNonzeroEigs_of_conj_ne {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det ≠ 0)
    (hne : M.trace ^ 2 * conj M.det ≠ conj M.trace ^ 2 * M.det) :
    HasDistinctNormNonzeroEigs M := by
  refine ⟨hdet, ?_⟩
  obtain ⟨α, β, hfac, htr, hdeteq⟩ := exists_eigenvalues_fin_two M
  refine ⟨α, β, by simp [Polynomial.IsRoot, hfac], by simp [Polynomial.IsRoot, hfac], ?_⟩
  intro hnorm
  have hrel := (lemma_relaxedUnary (B := -M.trace) (C := M.det) (by rw [htr]) hdeteq.symm hnorm).1.2
  apply hne
  simpa using hrel

theorem hasDistinctNormNonzeroEigs_of_norm_ne {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det ≠ 0)
    (hne : conj M.trace * M.det ≠ M.trace * (‖M.det‖ : ℂ)) :
    HasDistinctNormNonzeroEigs M := by
  refine ⟨hdet, ?_⟩
  obtain ⟨α, β, hfac, htr, hdeteq⟩ := exists_eigenvalues_fin_two M
  refine ⟨α, β, by simp [Polynomial.IsRoot, hfac], by simp [Polynomial.IsRoot, hfac], ?_⟩
  intro hnorm
  have hrel := (lemma_relaxedUnary (B := -M.trace) (C := M.det) (by rw [htr]) hdeteq.symm hnorm).1.1
  apply hne
  simpa using hrel.symm

theorem hasDistinctNormNonzeroEigs_of_arg_ne {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det ≠ 0) (htr : M.trace ≠ 0)
    (harg : Complex.arg (M.trace ^ 2) ≠ Complex.arg M.det) :
    HasDistinctNormNonzeroEigs M := by
  refine ⟨hdet, ?_⟩
  obtain ⟨α, β, hfac, htr_eq, hdet_eq⟩ := exists_eigenvalues_fin_two M
  refine ⟨α, β, by simp [Polynomial.IsRoot, hfac], by simp [Polynomial.IsRoot, hfac], ?_⟩
  intro hnorm
  have hrel := (lemma_relaxedUnary (B := -M.trace) (C := M.det) (by rw [htr_eq])
    hdet_eq.symm hnorm).2 (neg_ne_zero.mpr htr) hdet
  exact harg (by simpa using hrel)

/-- Explicit characteristic polynomial of a `3 × 3` matrix. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C (-M.trace) * Polynomial.X ^ 2 +
        Polynomial.C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) +
          (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * Polynomial.X +
        Polynomial.C (-M.det) := by
  rw [Matrix.charpoly, Matrix.det_fin_three,
    Matrix.charmatrix_apply_eq M 0, Matrix.charmatrix_apply_eq M 1, Matrix.charmatrix_apply_eq M 2,
    Matrix.charmatrix_apply_ne M 0 1 (by decide), Matrix.charmatrix_apply_ne M 0 2 (by decide),
    Matrix.charmatrix_apply_ne M 1 0 (by decide), Matrix.charmatrix_apply_ne M 1 2 (by decide),
    Matrix.charmatrix_apply_ne M 2 0 (by decide), Matrix.charmatrix_apply_ne M 2 1 (by decide)]
  simp only [Matrix.trace_fin_three, Matrix.det_fin_three, map_add, map_sub, map_mul, map_neg]
  ring

/-- Every `3 × 3` complex matrix splits its characteristic polynomial into three roots `μ₁, μ₂, μ₃`
with Vieta coefficients `B, C, D`. -/
theorem exists_eigenvalues_fin_three (M : Matrix (Fin 3) (Fin 3) ℂ)
    {B C D : ℂ}
    (hcp : M.charpoly = Polynomial.X ^ 3 + Polynomial.C B * Polynomial.X ^ 2 +
      Polynomial.C C * Polynomial.X + Polynomial.C D) :
    ∃ μ₁ μ₂ μ₃ : ℂ,
      M.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) *
        (Polynomial.X - Polynomial.C μ₃) ∧
      B = -(μ₁ + μ₂ + μ₃) ∧ C = μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ ∧ D = -(μ₁ * μ₂ * μ₃) := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim M]
    decide
  obtain ⟨μ₁, hμ₁⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  have h1 : μ₁ ^ 3 + B * μ₁ ^ 2 + C * μ₁ + D = 0 := by
    rw [Polynomial.IsRoot.def, hcp] at hμ₁
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hμ₁
  let Q : Polynomial ℂ :=
    Polynomial.X ^ 2 + Polynomial.C (B + μ₁) * Polynomial.X + Polynomial.C (C + μ₁ * (B + μ₁))
  have hQdeg : Q.degree ≠ 0 := by
    intro h0
    have hnd0 : Q.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hcoeff0 : Q.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff1 : Q.coeff 2 = 1 := by
      simp [Q]
    exact one_ne_zero (hcoeff1.symm.trans hcoeff0)
  obtain ⟨μ₂, hμ₂⟩ := IsAlgClosed.exists_root Q hQdeg
  have h2 : μ₂ ^ 2 + (B + μ₁) * μ₂ + (C + μ₁ * (B + μ₁)) = 0 := by
    rw [Polynomial.IsRoot.def] at hμ₂
    simpa [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hμ₂
  let μ₃ : ℂ := -(B + μ₁ + μ₂)
  have hB : B = -(μ₁ + μ₂ + μ₃) := by simp only [μ₃]; ring
  have hC : C = μ₁ * μ₂ + μ₂ * μ₃ + μ₃ * μ₁ := by simp only [μ₃]; linear_combination h2
  have hD : D = -(μ₁ * μ₂ * μ₃) := by
    simp only [μ₃]; linear_combination h1 - μ₁ * h2
  refine ⟨μ₁, μ₂, μ₃, ?_, hB, hC, hD⟩
  rw [hcp, hB, hC, hD]
  simp only [map_add, map_mul, map_neg]
  ring

/-- Real-coefficient cubic criterion (`Kowalczyk.tex:1245`): if `M ∈ ℂ^{3 × 3}` has real
characteristic-polynomial coefficients `B, C, D ∈ ℝ` with `D ≠ 0` and `B³ D - C³ ≠ 0`, then `M`
is nonsingular and has two eigenvalues of distinct norm. -/
theorem hasDistinctNormNonzeroEigs3_of_real_charpoly {M : Matrix (Fin 3) (Fin 3) ℂ}
    {B C D : ℝ}
    (hcp : M.charpoly = Polynomial.X ^ 3 + Polynomial.C (B : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (C : ℂ) * Polynomial.X + Polynomial.C (D : ℂ))
    (hD : D ≠ 0) (hR : B ^ 3 * D - C ^ 3 ≠ 0) :
    HasDistinctNormNonzeroEigs3 M := by
  have hdet : M.det = -(D : ℂ) := by
    have h0 := congrArg (Polynomial.eval 0) (hcp.symm.trans (charpoly_fin_three M))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h0
    linear_combination h0
  refine ⟨by rw [hdet]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hD), ?_⟩
  obtain ⟨μ₁, μ₂, μ₃, hfac, hB, hC, hD'⟩ := exists_eigenvalues_fin_three M hcp
  have hr1 : M.charpoly.IsRoot μ₁ := by simp [Polynomial.IsRoot, hfac]
  have hr2 : M.charpoly.IsRoot μ₂ := by simp [Polynomial.IsRoot, hfac]
  have hr3 : M.charpoly.IsRoot μ₃ := by simp [Polynomial.IsRoot, hfac]
  by_cases h12 : ‖μ₁‖ = ‖μ₂‖
  · by_cases h23 : ‖μ₂‖ = ‖μ₃‖
    · exfalso
      have hrel := lemma_relaxedBinary hB hC hD' h12 h23
      have hnormR : ∀ r : ℝ, ((‖(r : ℂ)‖ : ℂ) ^ 2) = ((r ^ 2 : ℝ) : ℂ) := fun r => by
        rw [Complex.norm_real, Real.norm_eq_abs]; norm_cast; exact sq_abs r
      rw [hnormR C, hnormR B, Complex.conj_ofReal] at hrel
      push_cast at hrel
      have hreal : C ^ 3 = B ^ 3 * D := by
        apply Complex.ofReal_injective
        push_cast
        linear_combination hrel
      exact hR (by linarith)
    · exact ⟨μ₂, μ₃, hr2, hr3, h23⟩
  · exact ⟨μ₁, μ₂, hr1, hr2, h12⟩

/-! ### Complex-Curve Lemmas (`condition0`, `condition2`, `condition3`, `condition4Part1/2`) -/

private theorem not_real_iff_im_ne_zero (z : ℂ) : (¬ ∃ r : ℝ, (r : ℂ) = z) ↔ z.im ≠ 0 := by
  constructor
  · intro h him
    exact h ⟨z.re, Complex.ext rfl (by simp [him])⟩
  · rintro him ⟨r, rfl⟩
    exact him (by simp)

theorem exists_real_iff_im_eq_zero (z : ℂ) : (∃ r : ℝ, (r : ℂ) = z) ↔ z.im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩; simp
  · intro him; exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

private theorem charpoly_nodup_fin_two_of_disc_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdisc : M.trace ^ 2 - 4 * M.det ≠ 0) : M.charpoly.roots.Nodup := by
  obtain ⟨α, β, hfac, htr, hdet⟩ := exists_eigenvalues_fin_two M
  have hne : α ≠ β := by
    intro heq
    apply hdisc
    rw [← htr, ← hdet, heq]
    ring
  rw [hfac, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero α) (Polynomial.X_sub_C_ne_zero β))]
  simp [Polynomial.roots_X_sub_C, hne]

/-- **Lemma `condition0`** (`Kowalczyk.tex:1133-1160`):
Suppose `X = a * b ≠ ±1`, `X² + X + Y ≠ 0`, and `4 (X - 1)² (X + 1) ≠ (Y + 2)²` (where
`Y = a³ + b³`), and not both `X, Y ∈ ℝ`. Then either `M₁₀` or `M₁₁` has nonzero eigenvalues of
distinct norm. -/
theorem lemma_condition0 {a b : ℂ}
    (hX1 : a * b ≠ 1) (hXm1 : a * b ≠ -1)
    (hQ : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) ≠ 0)
    (hDisc : 4 * (a * b - 1) ^ 2 * (a * b + 1) ≠ (a ^ 3 + b ^ 3 + 2) ^ 2)
    (hNotReal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    HasDistinctNormNonzeroEigs (M10 a b) ∨ HasDistinctNormNonzeroEigs (M11 a b) := by
  set X := a * b
  set Y := a ^ 3 + b ^ 3
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hXp1 : X + 1 ≠ 0 := fun h => hXm1 (by linear_combination h)
  have htr10 : (M10 a b).trace = Y + 2 := by
    simp only [M10, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Y]; ring
  have hdet10 : (M10 a b).det = (X - 1) ^ 2 * (X + 1) := by
    simp only [M10, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, X]; ring
  have hdet11 : (M11 a b).det = (X - 1) * (X ^ 2 + X + Y) := by
    simp only [M11, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, X, Y]; ring
  have hshift : M11 a b = M10 a b + (X - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M10, M11, X]
    ring
  have hdet10_ne : (M10 a b).det ≠ 0 := by rw [hdet10]; exact mul_ne_zero (pow_ne_zero 2 hX1') hXp1
  have hdet11_ne : (M11 a b).det ≠ 0 := by rw [hdet11]; exact mul_ne_zero hX1' hQ
  have hdisc10 : (M10 a b).trace ^ 2 - 4 * (M10 a b).det ≠ 0 := by
    rw [htr10, hdet10]; intro h; apply hDisc; linear_combination -h
  have hESP : IsEigenvalueShiftedPair (M10 a b) (M11 a b) (X - 1) :=
    { det_ne_zero := hdet10_ne
      det'_ne_zero := hdet11_ne
      shift_ne_zero := hX1'
      shift_eq := hshift
      distinct_eigenvalues := charpoly_nodup_fin_two_of_disc_ne_zero hdisc10 }
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h10, h11⟩
  have hNorm10 : ∀ α β, (M10 a b).charpoly.IsRoot α → (M10 a b).charpoly.IsRoot β → ‖α‖ = ‖β‖ := by
    intro α β hα hβ
    by_contra hne
    exact h10 ⟨hdet10_ne, α, β, hα, hβ, hne⟩
  have hNorm11 : ∀ α β, (M11 a b).charpoly.IsRoot α → (M11 a b).charpoly.IsRoot β → ‖α‖ = ‖β‖ := by
    intro α β hα hβ
    by_contra hne
    exact h11 ⟨hdet11_ne, α, β, hα, hβ, hne⟩
  obtain ⟨r, s, hr, hs⟩ := corollary_ESP hESP hNorm10 hNorm11
  rw [hdet10] at hs
  have hXeq : X = ((s - 1 : ℝ) : ℂ) := by
    have hmul : (X - 1) ^ 2 * ((X + 1) - (s : ℂ)) = 0 := by linear_combination hs
    have hsub := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hX1')
    push_cast; linear_combination hsub
  rw [htr10, hXeq] at hr
  have hYeq : Y = ((r * (s - 2) - 2 : ℝ) : ℂ) := by
    push_cast at hr ⊢; linear_combination hr
  rcases hNotReal with hXi | hYi
  · exact hXi (by rw [hXeq, Complex.ofReal_im])
  · exact hYi (by rw [hYeq, Complex.ofReal_im])

/-- **Lemma `condition2`** (`Kowalczyk.tex:1264-1280`):
If `X² + X + Y = 0` and `X ∉ ℝ`, then unary Gadget 12 (`M₁₂`) has nonzero eigenvalues with
distinct norm. -/
theorem lemma_condition2 {a b : ℂ}
    (hQ : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) = 0)
    (hXim : (a * b).im ≠ 0) :
    HasDistinctNormNonzeroEigs (M12 a b) := by
  set X := a * b
  set Y := a ^ 3 + b ^ 3
  have hX0 : X ≠ 0 := fun h => hXim (by simp [h])
  have hX1 : X - 1 ≠ 0 := fun h => hXim (by
    have : X = 1 := sub_eq_zero.mp h; simp [this])
  have htr12 : (M12 a b).trace = X * (X - 1) ^ 3 := by
    have hraw : (M12 a b).trace = -2 * X ^ 3 + 6 * X ^ 2 + 3 * X * Y + Y ^ 2 + Y := by
      simp only [M12, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y]; ring
    rw [hraw]
    linear_combination (Y - X ^ 2 + 2 * X + 1) * hQ
  have hdet12 : (M12 a b).det = -(X ^ 2 * (X - 1) ^ 5) := by
    have hraw : (M12 a b).det = X ^ 6 - 6 * X ^ 5 - X ^ 4 * Y + 16 * X ^ 4 + 11 * X ^ 3 * Y -
        10 * X ^ 3 + 5 * X ^ 2 * Y ^ 2 - 7 * X ^ 2 * Y - X ^ 2 + X * Y ^ 3 -
        4 * X * Y ^ 2 - 3 * X * Y - Y ^ 3 - Y ^ 2 := by
      simp only [M12, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y]; ring
    rw [hraw]
    linear_combination ((X - 1) * Y ^ 2 + (-X ^ 3 + 5 * X ^ 2 - 3 * X - 1) * Y +
      (X ^ 5 - 5 * X ^ 4 + 9 * X ^ 3 - 3 * X ^ 2 - 2 * X)) * hQ
  have hdet_ne : (M12 a b).det ≠ 0 := by
    rw [hdet12]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hX0) (pow_ne_zero 5 hX1))
  apply hasDistinctNormNonzeroEigs_of_conj_ne hdet_ne
  intro hEq
  have hrel : (1 - X) * (M12 a b).det = (M12 a b).trace ^ 2 := by
    rw [htr12, hdet12]; ring
  have hrelc : (1 - conj X) * conj (M12 a b).det = conj (M12 a b).trace ^ 2 := by
    have := congrArg conj hrel
    simpa [map_sub, map_mul, map_pow] using this
  have hprod : (M12 a b).det * conj (M12 a b).det * (conj X - X) = 0 := by
    linear_combination conj (M12 a b).det * hrel - (M12 a b).det * hrelc + hEq
  have hconj : conj X = X := by
    have h1 := (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero hdet_ne (star_ne_zero.mpr hdet_ne))
    exact sub_eq_zero.mp h1
  exact hXim (Complex.conj_eq_iff_im.mp hconj)

/-- **Lemma `condition3`** (`Kowalczyk.tex:1285-1311`):
If `X = -1`, `Y ≠ ±2i`, and `Y ∉ ℝ`, then either Gadget 11 (`M₁₁`) or Gadget 13 (`M₁₃`) has
nonzero eigenvalues with distinct norm. -/
theorem lemma_condition3 {a b : ℂ}
    (hXm1 : a * b = -1)
    (hY2i : a ^ 3 + b ^ 3 ≠ 2 * Complex.I)
    (hYm2i : a ^ 3 + b ^ 3 ≠ -(2 * Complex.I))
    (hYim : (a ^ 3 + b ^ 3).im ≠ 0) :
    HasDistinctNormNonzeroEigs (M11 a b) ∨ HasDistinctNormNonzeroEigs (M13 a b) := by
  set X := a * b
  set Y := a ^ 3 + b ^ 3
  have hY0 : Y ≠ 0 := fun h => hYim (by simp [h])
  by_cases hnorm : ‖Y‖ = 2
  · right
    have hdet13 : (M13 a b).det = -16 * Y := by
      have hraw : (M13 a b).det = (X - 1) ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 2 * Y) := by
        simp only [M13, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, X, Y]; ring
      rw [hraw, hXm1]; ring
    have htr13 : (M13 a b).trace = Y ^ 2 + 4 * Y - 4 := by
      have hraw : (M13 a b).trace = -2 * X ^ 3 + 6 * X + Y ^ 2 + 4 * Y := by
        simp only [M13, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, X, Y]; ring
      rw [hraw, hXm1]; ring
    have hdet_ne : (M13 a b).det ≠ 0 := by rw [hdet13]; exact mul_ne_zero (by norm_num) hY0
    apply hasDistinctNormNonzeroEigs_of_conj_ne hdet_ne
    intro hEq
    have hYconj : Y * conj Y = 4 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hYdiff : Y - conj Y ≠ 0 := by
      intro h
      exact hYim (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h).symm)
    have hconj_eq : conj Y = 4 / Y := by
      rw [eq_div_iff hY0, mul_comm]; exact hYconj
    have hfac' : (M13 a b).trace ^ 2 * conj (M13 a b).det -
        conj (M13 a b).trace ^ 2 * (M13 a b).det =
        -64 * (Y - 4 / Y) * (4 + Y ^ 2) * (4 + 8 * Y + Y ^ 2) / Y ^ 2 := by
      rw [htr13, hdet13]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hconj_eq]
      field_simp [hY0]
      ring
    rw [sub_eq_zero.mpr hEq] at hfac'
    have hnum : -64 * (Y - 4 / Y) * (4 + Y ^ 2) * (4 + 8 * Y + Y ^ 2) = 0 := by
      have := congrArg (· * Y ^ 2) hfac'.symm
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hY0), zero_mul] at this
      exact this
    have hY2ne : 4 + Y ^ 2 ≠ 0 := by
      intro h
      have hp : (Y - 2 * Complex.I) * (Y + 2 * Complex.I) = 0 := by
        linear_combination h - 4 * Complex.I_sq
      rcases mul_eq_zero.mp hp with h1 | h1
      · exact hY2i (sub_eq_zero.mp h1)
      · exact hYm2i (eq_neg_of_add_eq_zero_left h1)
    have hquad_ne : 4 + 8 * Y + Y ^ 2 ≠ 0 := by
      intro h
      have hre : (Y + 4) ^ 2 = 12 := by linear_combination h
      have him2 : ((Y + 4) ^ 2).im = 0 := by rw [hre]; simp
      have him_eq : 2 * (Y.re + 4) * Y.im = 0 := by
        simp [sq, Complex.mul_im] at him2
        linarith
      have hYre : Y.re = -4 := by
        have := (mul_eq_zero.mp him_eq).resolve_right hYim
        linarith
      have hre_eq : (Y.re + 4) ^ 2 - Y.im ^ 2 = 12 := by
        have := congrArg Complex.re hre
        simpa [sq, Complex.mul_re, Complex.add_re, Complex.add_im] using this
      rw [hYre] at hre_eq
      nlinarith
    have hYdiff' : Y - 4 / Y ≠ 0 := by rw [← hconj_eq]; exact hYdiff
    have hprod_ne : -64 * (Y - 4 / Y) * (4 + Y ^ 2) * (4 + 8 * Y + Y ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hYdiff') hY2ne) hquad_ne
    exact hprod_ne hnum
  · left
    have htr11 : (M11 a b).trace = Y - 2 := by
      simp only [M11, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y, hXm1]; ring
    have hdet11 : (M11 a b).det = -2 * Y := by
      have hraw : (M11 a b).det = (X - 1) * (X ^ 2 + X + Y) := by
        simp only [M11, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, X, Y]; ring
      rw [hraw, hXm1]; ring
    have hdet_ne : (M11 a b).det ≠ 0 := by rw [hdet11]; exact mul_ne_zero (by norm_num) hY0
    apply hasDistinctNormNonzeroEigs_of_norm_ne hdet_ne
    intro hEq
    have hnormDet : (‖(M11 a b).det‖ : ℂ) = 2 * (‖Y‖ : ℂ) := by
      rw [hdet11, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num]; push_cast; rfl
    have hYconj : Y * conj Y = ((‖Y‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnormDet, htr11, hdet11] at hEq
    simp only [map_sub, map_ofNat] at hEq
    have hfac : -2 * ((‖Y‖ : ℂ) - 2) * ((‖Y‖ : ℂ) + Y) = 0 := by
      linear_combination hEq + 2 * hYconj
    have hn2 : (‖Y‖ : ℂ) - 2 ≠ 0 := by
      intro h
      exact hnorm (Complex.ofReal_injective (by push_cast; linear_combination h))
    have hplus : (‖Y‖ : ℂ) + Y ≠ 0 := by
      intro h
      have h1 := congrArg Complex.im h
      exact hYim (by simpa using h1)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn2) hplus hfac

/-- **Lemma `condition4Part1`** (`Kowalczyk.tex:1316-1337`):
If `4 (X - 1)² (X + 1) = (Y + 2)²`, `X³ + 2 X² + X + 2 Y ≠ 0`, `X³ + 4 X² + 2 Y - 1 ≠ 0`, and
not both `X, Y ∈ ℝ`, then either Gadget 13 (`M₁₃`) or Gadget 14 (`M₁₄`) has nonzero eigenvalues
with distinct norm. -/
theorem lemma_condition4Part1 {a b : ℂ}
    (hR : 4 * (a * b - 1) ^ 2 * (a * b + 1) = (a ^ 3 + b ^ 3 + 2) ^ 2)
    (hT : (a * b) ^ 3 + 2 * (a * b) ^ 2 + a * b + 2 * (a ^ 3 + b ^ 3) ≠ 0)
    (hU : (a * b) ^ 3 + 4 * (a * b) ^ 2 + 2 * (a ^ 3 + b ^ 3) - 1 ≠ 0)
    (hNotReal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    HasDistinctNormNonzeroEigs (M13 a b) ∨ HasDistinctNormNonzeroEigs (M14 a b) := by
  set X := a * b
  set Y := a ^ 3 + b ^ 3
  have hX1 : X - 1 ≠ 0 := by
    intro h
    have hXeq : X = 1 := sub_eq_zero.mp h
    have hYeq : Y = -2 := by
      have hsq : (Y + 2) ^ 2 = 0 := by rw [← hR, hXeq]; ring
      linear_combination sq_eq_zero_iff.mp hsq
    rcases hNotReal with hXi | hYi
    · exact hXi (by rw [hXeq]; simp)
    · exact hYi (by rw [hYeq]; simp)
  have hshift : M14 a b = M13 a b + (X - 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M13, M14, X] <;> ring
  have hdet13 : (M13 a b).det = (X - 1) ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 2 * Y) := by
    simp only [M13, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, X, Y]; ring
  have htr13 : (M13 a b).trace = 2 * X * (X - 1) ^ 2 := by
    have hraw : (M13 a b).trace = -2 * X ^ 3 + 6 * X + Y ^ 2 + 4 * Y := by
      simp only [M13, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y]; ring
    rw [hraw]
    linear_combination -hR
  have hdet14 : (M14 a b).det = (X - 1) ^ 3 * (X ^ 3 + 4 * X ^ 2 + 2 * Y - 1) := by
    have hraw : (M14 a b).det = (M13 a b).det + (X - 1) ^ 2 * (M13 a b).trace + (X - 1) ^ 4 := by
      rw [hshift]; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    rw [hraw, hdet13, htr13]; ring
  have hdet13_ne : (M13 a b).det ≠ 0 := by rw [hdet13]; exact mul_ne_zero (pow_ne_zero 3 hX1) hT
  have hdet14_ne : (M14 a b).det ≠ 0 := by rw [hdet14]; exact mul_ne_zero (pow_ne_zero 3 hX1) hU
  have hdisc13 : (M13 a b).trace ^ 2 - 4 * (M13 a b).det ≠ 0 := by
    rw [htr13, hdet13]
    have hfac : (2 * X * (X - 1) ^ 2) ^ 2 - 4 * ((X - 1) ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 2 * Y)) =
        -4 * (X - 1) ^ 3 * (3 * X ^ 2 + X + 2 * Y) := by ring
    rw [hfac]
    intro h0
    have hlin : 3 * X ^ 2 + X + 2 * Y = 0 :=
      (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hX1))
    have hpoly : X * (X - 1) ^ 2 * (9 * X + 8) = 0 := by
      linear_combination (3 * X ^ 2 + X - 2 * Y - 8) * hlin - 4 * hR
    have hXreal : X.im = 0 := by
      rcases mul_eq_zero.mp hpoly with h1 | h1
      · rcases mul_eq_zero.mp h1 with hX0 | hX1sq
        · simp [hX0]
        · exact absurd (sq_eq_zero_iff.mp hX1sq) hX1
      · have : X = -8 / 9 := by linear_combination h1 / 9
        rw [this]; norm_num
    have hYreal : Y.im = 0 := by
      have hYeq : Y = -(3 * X ^ 2 + X) / 2 := by linear_combination hlin / 2
      obtain ⟨xr, hxr⟩ := (exists_real_iff_im_eq_zero X).mpr hXreal
      rw [hYeq, ← hxr]
      have : -(3 * (xr : ℂ) ^ 2 + (xr : ℂ)) / 2 = (((-(3 * xr ^ 2 + xr) / 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_im]
    rcases hNotReal with hXi | hYi
    · exact hXi hXreal
    · exact hYi hYreal
  have hESP : IsEigenvalueShiftedPair (M13 a b) (M14 a b) ((X - 1) ^ 2) :=
    { det_ne_zero := hdet13_ne
      det'_ne_zero := hdet14_ne
      shift_ne_zero := pow_ne_zero 2 hX1
      shift_eq := hshift
      distinct_eigenvalues := charpoly_nodup_fin_two_of_disc_ne_zero hdisc13 }
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h13, h14⟩
  have hNorm13 : ∀ α β, (M13 a b).charpoly.IsRoot α → (M13 a b).charpoly.IsRoot β → ‖α‖ = ‖β‖ :=
    fun α β hα hβ => by by_contra hne; exact h13 ⟨hdet13_ne, α, β, hα, hβ, hne⟩
  have hNorm14 : ∀ α β, (M14 a b).charpoly.IsRoot α → (M14 a b).charpoly.IsRoot β → ‖α‖ = ‖β‖ :=
    fun α β hα hβ => by by_contra hne; exact h14 ⟨hdet14_ne, α, β, hα, hβ, hne⟩
  obtain ⟨r, s, hr, hs⟩ := corollary_ESP hESP hNorm13 hNorm14
  rw [htr13] at hr
  have hXeq : X = ((r / 2 : ℝ) : ℂ) := by
    have h1 : (X - 1) ^ 2 * (2 * X - (r : ℂ)) = 0 := by linear_combination hr
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hX1)
    push_cast; linear_combination h2 / 2
  rw [hdet13] at hs
  have hYeq :
      Y = (((-((r / 2) ^ 3) - 2 * (r / 2) ^ 2 - (r / 2) + s * (r / 2 - 1)) / 2 : ℝ) : ℂ) := by
    have h1 : (X - 1) ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 2 * Y - (s : ℂ) * (X - 1)) = 0 := by
      linear_combination hs
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hX1)
    rw [hXeq] at h2
    push_cast at h2 ⊢
    linear_combination h2 / 2
  rcases hNotReal with hXi | hYi
  · exact hXi (by rw [hXeq, Complex.ofReal_im])
  · exact hYi (by rw [hYeq, Complex.ofReal_im])

/-- **Lemma `condition4Part2`** (`Kowalczyk.tex:1341-1360`):
If `X² + X + Y ≠ 0`, `4 (X - 1)² (X + 1) = (Y + 2)²`, either `X³ + 2 X² + X + 2 Y = 0` or
`X³ + 4 X² + 2 Y - 1 = 0`, and not both `X, Y ∈ ℝ`, then either Gadget 15 (`M₁₅`) or Gadget 16
(`M₁₆`) has nonzero eigenvalues with distinct norm. -/
theorem lemma_condition4Part2 {a b : ℂ}
    (hQ : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) ≠ 0)
    (hR : 4 * (a * b - 1) ^ 2 * (a * b + 1) = (a ^ 3 + b ^ 3 + 2) ^ 2)
    (hTU : (a * b) ^ 3 + 2 * (a * b) ^ 2 + a * b + 2 * (a ^ 3 + b ^ 3) = 0 ∨
      (a * b) ^ 3 + 4 * (a * b) ^ 2 + 2 * (a ^ 3 + b ^ 3) - 1 = 0)
    (hNotReal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    HasDistinctNormNonzeroEigs (M15 a b) ∨ HasDistinctNormNonzeroEigs (M16 a b) := by
  set X := a * b
  set Y := a ^ 3 + b ^ 3
  have hXim : X.im ≠ 0 := by
    intro hXi
    obtain ⟨xr, hxr⟩ := (exists_real_iff_im_eq_zero X).mpr hXi
    have hYi : Y.im = 0 := by
      rcases hTU with hT | hU
      · have hYeq : Y = (((-(xr ^ 3 + 2 * xr ^ 2 + xr) / 2 : ℝ)) : ℂ) := by
          rw [← hxr] at hT; push_cast; linear_combination hT / 2
        rw [hYeq, Complex.ofReal_im]
      · have hYeq : Y = (((-(xr ^ 3 + 4 * xr ^ 2 - 1) / 2 : ℝ)) : ℂ) := by
          rw [← hxr] at hU; push_cast; linear_combination hU / 2
        rw [hYeq, Complex.ofReal_im]
    rcases hNotReal with h1 | h2
    · exact h1 hXi
    · exact h2 hYi
  have hXneR : ∀ r : ℝ, X ≠ (r : ℂ) := fun r h => hXim (by rw [h]; simp)
  have hX0 : X ≠ 0 := by simpa using hXneR 0
  have hX1 : X - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hXneR 1)
  have hXp1 : X + 1 ≠ 0 := fun h => hXneR (-1) (by push_cast; linear_combination h)
  have hXp4 : X + 4 ≠ 0 := fun h => hXneR (-4) (by push_cast; linear_combination h)
  have htrEq : (M15 a b).trace = (M16 a b).trace := by
    simp [M15, M16, Matrix.trace_fin_two]
  have htr15_ne : (M15 a b).trace ≠ 0 := by
    have htrRaw : (M15 a b).trace = -2 * X ^ 3 + X * Y + 2 * X ^ 2 + 4 * X + Y ^ 2 + 3 * Y := by
      simp only [M15, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y]; ring
    rcases hTU with hT | hU
    · have htrSimp : (M15 a b).trace = -(X * (X - 1) ^ 3) / 2 := by
        rw [htrRaw]
        linear_combination -hR + (X - 1) / 2 * hT
      rw [htrSimp]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hX0 (pow_ne_zero 3 hX1))) (by norm_num)
    · have htrSimp : (M15 a b).trace = -((X - 1) * (X ^ 3 - 1)) / 2 := by
        rw [htrRaw]
        linear_combination -hR + (X - 1) / 2 * hU
      rw [htrSimp]
      intro h0
      have hprod : (X - 1) * (X ^ 3 - 1) = 0 := by linear_combination -2 * h0
      have hX3 : X ^ 3 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hX1)
      have hYeq : Y = -2 * X ^ 2 := by linear_combination (hU - hX3) / 2
      have hsq : (X - 1) ^ 2 * (X + 1) * X = 0 := by
        have h1 : 4 * (X - 1) ^ 2 * (X + 1) = (-2 * X ^ 2 + 2) ^ 2 := by rw [← hYeq]; exact hR
        linear_combination -h1 / 4
      have h2 := (mul_eq_zero.mp hsq).resolve_right hX0
      have h3 := (mul_eq_zero.mp h2).resolve_right hXp1
      exact hX1 (sq_eq_zero_iff.mp h3)
  have hdet16 : (M16 a b).det = (X - 1) ^ 3 * (X + 1) * (X ^ 2 + X + Y) := by
    simp only [M16, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, X, Y]; ring
  have hdet15 : (M15 a b).det = (X - 1) ^ 3 * (X + 4) * (X ^ 2 + X + Y) := by
    have hdiff : (M15 a b).det - (X - 1) ^ 3 * (X + 4) * (X ^ 2 + X + Y) =
        (X - 1) ^ 2 * ((Y + 2) ^ 2 - 4 * (X - 1) ^ 2 * (X + 1)) := by
      simp only [M15, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, X, Y]; ring
    linear_combination hdiff - (X - 1) ^ 2 * hR
  have hdet15_ne : (M15 a b).det ≠ 0 := by
    rw [hdet15]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hX1) hXp4) hQ
  have hdet16_ne : (M16 a b).det ≠ 0 := by
    rw [hdet16]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hX1) hXp1) hQ
  -- If both M15 and M16 fail norm separation, then tr^2 * conj det15 = conj tr^2 * det15 and
  -- tr^2 * conj det16 = conj tr^2 * det16, forcing det15 * conj det16 = conj det15 * det16,
  -- hence (X + 4) * conj (X + 1) = conj (X + 4) * (X + 1), forcing 3 * (conj X - X) = 0!
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h15, h16⟩
  have hEq15 : (M15 a b).trace ^ 2 * conj (M15 a b).det =
      conj (M15 a b).trace ^ 2 * (M15 a b).det := by
    by_contra hne
    exact h15 (hasDistinctNormNonzeroEigs_of_conj_ne hdet15_ne hne)
  have hEq16 : (M15 a b).trace ^ 2 * conj (M16 a b).det =
      conj (M15 a b).trace ^ 2 * (M16 a b).det := by
    by_contra hne
    exact h16 (hasDistinctNormNonzeroEigs_of_conj_ne hdet16_ne (by rwa [← htrEq]))
  have hcross : (M15 a b).trace ^ 2 *
      ((M15 a b).det * conj (M16 a b).det - conj (M15 a b).det * (M16 a b).det) = 0 := by
    have h1 : (M15 a b).trace ^ 2 * ((M15 a b).det * conj (M16 a b).det) =
        (M15 a b).det * ((M15 a b).trace ^ 2 * conj (M16 a b).det) := by ring
    have h2 : (M15 a b).trace ^ 2 * (conj (M15 a b).det * (M16 a b).det) =
        (M16 a b).det * ((M15 a b).trace ^ 2 * conj (M15 a b).det) := by ring
    rw [mul_sub, h1, h2, hEq16, hEq15]
    ring
  have hdetCross : (M15 a b).det * conj (M16 a b).det = conj (M15 a b).det * (M16 a b).det :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (pow_ne_zero 2 htr15_ne))
  rw [hdet15, hdet16] at hdetCross
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat] at hdetCross
  set C0 := (X - 1) ^ 3 * (X ^ 2 + X + Y)
  have hC0 : C0 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hX1) hQ
  have hfin : (C0 * conj C0) * (3 * (conj X - X)) = 0 := by
    simp only [C0, map_mul, map_pow, map_add, map_sub, map_one]
    linear_combination hdetCross
  have hconj : conj X = X := by
    have h1 := (mul_eq_zero.mp hfin).resolve_left (mul_ne_zero hC0 (star_ne_zero.mpr hC0))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
  exact hXim (Complex.conj_eq_iff_im.mp hconj)

end Papers.arxiv_1001_0464
