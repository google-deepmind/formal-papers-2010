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

public import Papers.arxiv_1001_0464.GadgetAlgebra

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-Case Algebraic Exhaustion and `a = b` Circulant Repair

Formalizes the kernel-verified `List ℤ` Bézout exhaustion for `Theorem realCase`
(`Kowalczyk.tex:1201-1259`), the counterexample to the Mathematica `Resolve` claim at
`Kowalczyk.tex:1401` (`Lemma abEqual`), and the repaired circulant interpolation algebra via
Gadgets 10 and 11 covering all `a ∈ ℂ \ {0, ±1, ±i}`.
-/

public section

namespace Papers.arxiv_1001_0464

open scoped Matrix ComplexConjugate

/-! ### Kernel-Verified `List ℤ` Polynomial Arithmetic & `Theorem realCase` Exhaustion -/

/-- Horner evaluation of an integer polynomial stored least-degree-first as `List ℤ`. -/
@[expose] def evalPoly (cs : List ℤ) (t : ℝ) : ℝ :=
  cs.foldr (fun c acc => (c : ℝ) + t * acc) 0

private def polyTrim (p : List ℤ) : List ℤ :=
  (p.reverse.dropWhile (· == 0)).reverse

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polySub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySub p q

private def polyScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private theorem evalPoly_nil (t : ℝ) : evalPoly [] t = 0 := rfl

private theorem evalPoly_cons (c : ℤ) (p : List ℤ) (t : ℝ) :
    evalPoly (c :: p) t = (c : ℝ) + t * evalPoly p t := rfl

private theorem evalPoly_append_zero (p : List ℤ) (t : ℝ) :
    evalPoly (p ++ [0]) t = evalPoly p t := by
  induction p with
  | nil => simp [evalPoly]
  | cons c ps ih => simp [evalPoly_cons, ih]

private theorem evalPoly_polyTrim (p : List ℤ) (t : ℝ) :
    evalPoly (polyTrim p) t = evalPoly p t := by
  unfold polyTrim
  have h : ∀ l : List ℤ, evalPoly (l.dropWhile (· == 0)).reverse t = evalPoly l.reverse t := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        by_cases ha : a = 0
        · subst ha
          simpa [List.dropWhile, List.reverse_cons, evalPoly_append_zero] using ih
        · have hne : (a == (0 : ℤ)) = false := beq_false_of_ne ha
          simp [List.dropWhile, hne]
  simpa using h p.reverse

private theorem evalPoly_polyAdd (p q : List ℤ) (t : ℝ) :
    evalPoly (polyAdd p q) t = evalPoly p t + evalPoly q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
      cases q with
      | nil => simp [polyAdd, evalPoly]
      | cons b q =>
          simp only [polyAdd, evalPoly_cons, ih q, Int.cast_add]
          ring

private theorem evalPoly_polyNeg (q : List ℤ) (t : ℝ) :
    evalPoly (q.map (- ·)) t = -evalPoly q t := by
  induction q with
  | nil => simp [evalPoly]
  | cons b q ih => simp [evalPoly_cons, ih]; ring

private theorem evalPoly_polySub (p q : List ℤ) (t : ℝ) :
    evalPoly (polySub p q) t = evalPoly p t - evalPoly q t := by
  induction p generalizing q with
  | nil => rw [polySub, evalPoly_polyNeg]; simp [evalPoly]
  | cons a p ih =>
      cases q with
      | nil => simp [polySub, evalPoly]
      | cons b q =>
          simp only [polySub, evalPoly_cons, ih q, Int.cast_sub]
          ring

private theorem evalPoly_polyScale (c : ℤ) (q : List ℤ) (t : ℝ) :
    evalPoly (polyScale c q) t = (c : ℝ) * evalPoly q t := by
  induction q with
  | nil => simp [polyScale, evalPoly]
  | cons b q ih =>
      simp only [polyScale, List.map_cons, evalPoly_cons, Int.cast_mul] at ih ⊢
      rw [ih]; ring

private theorem evalPoly_polyMul (p q : List ℤ) (t : ℝ) :
    evalPoly (polyMul p q) t = evalPoly p t * evalPoly q t := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
      simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_cons, Int.cast_zero,
        zero_add, ih]
      ring

private theorem evalPoly_polyPow (p : List ℤ) (k : ℕ) (t : ℝ) :
    evalPoly (polyPow p k) t = evalPoly p t ^ k := by
  induction k with
  | zero => simp [polyPow, evalPoly]
  | succ k ih => simp [polyPow, evalPoly_polyMul, ih, pow_succ']

private theorem bezout_contradiction (u p v q : List ℤ) (L : ℤ) (hL : L ≠ 0)
    (hbez : polyTrim (polyAdd (polyMul u p) (polyMul v q)) = [L])
    {t : ℝ} (hp : evalPoly p t = 0) (hq : evalPoly q t = 0) : False := by
  have hev := congrArg (fun r => evalPoly r t) hbez
  rw [evalPoly_polyTrim, evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyMul, hp, hq] at hev
  simp only [mul_zero, add_zero, evalPoly_cons, evalPoly_nil] at hev
  exact hL (Int.cast_injective (α := ℝ) (by simpa using hev.symm))

/-! #### Characteristic Polynomials and Krylov Determinants of Gadgets 4, 7, 8, 9 -/

/-- Characteristic-polynomial coefficient `B_4(X, Y)` of `M₄`. -/
@[expose] def B4 (X Y : ℝ) : ℝ := -(X + Y + 1)
/-- Characteristic-polynomial coefficient `C_4(X, Y)` of `M₄`. -/
@[expose] def C4 (X Y : ℝ) : ℝ := (X ^ 2 + X + Y) * (X - 1)
/-- Characteristic-polynomial coefficient `D_4(X, Y)` of `M₄`. -/
@[expose] def D4 (X _Y : ℝ) : ℝ := -X * (X - 1) ^ 3

/-- Characteristic-polynomial coefficient `B_7(X, Y)` of `M₇`. -/
@[expose] def B7 (X Y : ℝ) : ℝ := -(-2 * X ^ 3 + 4 * X ^ 2 + 2 * X * Y + 2 * X + Y ^ 2 + 2 * Y)
/-- Characteristic-polynomial coefficient `C_7(X, Y)` of `M₇`. -/
@[expose] def C7 (X Y : ℝ) : ℝ :=
  (X - 1) * (X ^ 5 - 4 * X ^ 4 - X ^ 3 * Y + 6 * X ^ 3 + 7 * X ^ 2 * Y + 4 * X ^ 2 +
    4 * X * Y ^ 2 + 5 * X * Y + X + Y ^ 3 + 2 * Y ^ 2 + Y)
/-- Characteristic-polynomial coefficient `D_7(X, Y)` of `M₇`. -/
@[expose] def D7 (X Y : ℝ) : ℝ :=
  -(X - 1) ^ 3 * (2 * X + Y) *
    (X ^ 4 - X ^ 3 + X ^ 2 * Y + 3 * X ^ 2 + 2 * X * Y + X + Y ^ 2 + Y)

/-- Characteristic-polynomial coefficient `B_8(X, Y)` of `M₈`. -/
@[expose] def B8 (X Y : ℝ) : ℝ := -(-2 * X ^ 3 + 2 * X ^ 2 + 2 * X + Y ^ 2 + 4 * Y + 2)
/-- Characteristic-polynomial coefficient `C_8(X, Y)` of `M₈`. -/
@[expose] def C8 (X Y : ℝ) : ℝ :=
  (X - 1) ^ 2 * (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 + 4 * X * Y + 6 * X + 2 * Y ^ 2 + 4 * Y + 1)
/-- Characteristic-polynomial coefficient `D_8(X, Y)` of `M₈`. -/
@[expose] def D8 (X _Y : ℝ) : ℝ := -2 * (X - 1) ^ 6 * X * (X + 1)

/-- Characteristic-polynomial coefficient `B_9(X, Y)` of `M₉`. -/
@[expose] def B9 (X Y : ℝ) : ℝ := -(-2 * X ^ 3 + 3 * X ^ 2 + X * Y + 2 * X + Y ^ 2 + 3 * Y + 1)
/-- Characteristic-polynomial coefficient `C_9(X, Y)` of `M₉`. -/
@[expose] def C9 (X Y : ℝ) : ℝ :=
  (X - 1) * (X ^ 5 - 3 * X ^ 4 - 2 * X ^ 3 * Y - X ^ 3 + 4 * X ^ 2 * Y + 7 * X ^ 2 +
    2 * X * Y ^ 2 + 6 * X * Y + 4 * X + Y ^ 3 + 4 * Y ^ 2 + 4 * Y)
/-- Characteristic-polynomial coefficient `D_9(X, Y)` of `M₉`. -/
@[expose] def D9 (X Y : ℝ) : ℝ :=
  -(X - 1) ^ 3 * (X + Y + 1) * (X ^ 4 - 2 * X ^ 3 + X ^ 2 + 2 * X * Y + 4 * X + Y ^ 2 + 2 * Y)

theorem charpoly_M4 {a b : ℂ} {X Y : ℝ} (hX : a * b = X) (hY : a ^ 3 + b ^ 3 = Y) :
    (M4 a b).charpoly = Polynomial.X ^ 3 + Polynomial.C (B4 X Y : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (C4 X Y : ℂ) * Polynomial.X + Polynomial.C (D4 X Y : ℂ) := by
  rw [charpoly_fin_three]
  have h1 : -(M4 a b).trace = (B4 X Y : ℂ) := by
    simp only [Matrix.trace_fin_three, M4_row_zero, M4_row_one, M4_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      B4]; push_cast; rw [← hX, ← hY]; ring
  have h2 : (M4 a b 0 0 * M4 a b 1 1 - M4 a b 0 1 * M4 a b 1 0) +
      (M4 a b 0 0 * M4 a b 2 2 - M4 a b 0 2 * M4 a b 2 0) +
      (M4 a b 1 1 * M4 a b 2 2 - M4 a b 1 2 * M4 a b 2 1) = (C4 X Y : ℂ) := by
    simp only [M4_row_zero, M4_row_one, M4_row_two, C4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; rw [← hX, ← hY]; ring
  have h3 : -(M4 a b).det = (D4 X Y : ℂ) := by
    simp only [Matrix.det_fin_three, M4_row_zero, M4_row_one, M4_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, D4]
    push_cast; rw [← hX]; ring
  rw [h1, h2, h3]

theorem charpoly_M7 {a b : ℂ} {X Y : ℝ} (hX : a * b = X) (hY : a ^ 3 + b ^ 3 = Y) :
    (M7 a b).charpoly = Polynomial.X ^ 3 + Polynomial.C (B7 X Y : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (C7 X Y : ℂ) * Polynomial.X + Polynomial.C (D7 X Y : ℂ) := by
  rw [charpoly_fin_three]
  have h1 : -(M7 a b).trace = (B7 X Y : ℂ) := by
    simp only [Matrix.trace_fin_three, M7_row_zero, M7_row_one, M7_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      B7]; push_cast; rw [← hX, ← hY]; ring
  have h2 : (M7 a b 0 0 * M7 a b 1 1 - M7 a b 0 1 * M7 a b 1 0) +
      (M7 a b 0 0 * M7 a b 2 2 - M7 a b 0 2 * M7 a b 2 0) +
      (M7 a b 1 1 * M7 a b 2 2 - M7 a b 1 2 * M7 a b 2 1) = (C7 X Y : ℂ) := by
    simp only [M7_row_zero, M7_row_one, M7_row_two, C7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; rw [← hX, ← hY]; ring
  have h3 : -(M7 a b).det = (D7 X Y : ℂ) := by
    simp only [Matrix.det_fin_three, M7_row_zero, M7_row_one, M7_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, D7]
    push_cast; rw [← hX, ← hY]; ring
  rw [h1, h2, h3]

theorem charpoly_M8 {a b : ℂ} {X Y : ℝ} (hX : a * b = X) (hY : a ^ 3 + b ^ 3 = Y) :
    (M8 a b).charpoly = Polynomial.X ^ 3 + Polynomial.C (B8 X Y : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (C8 X Y : ℂ) * Polynomial.X + Polynomial.C (D8 X Y : ℂ) := by
  rw [charpoly_fin_three]
  have h1 : -(M8 a b).trace = (B8 X Y : ℂ) := by
    simp only [Matrix.trace_fin_three, M8_row_zero, M8_row_one, M8_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      B8]; push_cast; rw [← hX, ← hY]; ring
  have h2 : (M8 a b 0 0 * M8 a b 1 1 - M8 a b 0 1 * M8 a b 1 0) +
      (M8 a b 0 0 * M8 a b 2 2 - M8 a b 0 2 * M8 a b 2 0) +
      (M8 a b 1 1 * M8 a b 2 2 - M8 a b 1 2 * M8 a b 2 1) = (C8 X Y : ℂ) := by
    simp only [M8_row_zero, M8_row_one, M8_row_two, C8, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; rw [← hX, ← hY]; ring
  have h3 : -(M8 a b).det = (D8 X Y : ℂ) := by
    simp only [Matrix.det_fin_three, M8_row_zero, M8_row_one, M8_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, D8]
    push_cast; rw [← hX]; ring
  rw [h1, h2, h3]

theorem charpoly_M9 {a b : ℂ} {X Y : ℝ} (hX : a * b = X) (hY : a ^ 3 + b ^ 3 = Y) :
    (M9 a b).charpoly = Polynomial.X ^ 3 + Polynomial.C (B9 X Y : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (C9 X Y : ℂ) * Polynomial.X + Polynomial.C (D9 X Y : ℂ) := by
  rw [charpoly_fin_three]
  have h1 : -(M9 a b).trace = (B9 X Y : ℂ) := by
    simp only [Matrix.trace_fin_three, M9_row_zero, M9_row_one, M9_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      B9]; push_cast; rw [← hX, ← hY]; ring
  have h2 : (M9 a b 0 0 * M9 a b 1 1 - M9 a b 0 1 * M9 a b 1 0) +
      (M9 a b 0 0 * M9 a b 2 2 - M9 a b 0 2 * M9 a b 2 0) +
      (M9 a b 1 1 * M9 a b 2 2 - M9 a b 1 2 * M9 a b 2 1) = (C9 X Y : ℂ) := by
    simp only [M9_row_zero, M9_row_one, M9_row_two, C9, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; rw [← hX, ← hY]; ring
  have h3 : -(M9 a b).det = (D9 X Y : ℂ) := by
    simp only [Matrix.det_fin_three, M9_row_zero, M9_row_one, M9_row_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, D9]
    push_cast; rw [← hX, ← hY]; ring
  rw [h1, h2, h3]

private theorem krylov_det_fin_three (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    (krylovMatrix M s).det =
      let v1 := M *ᵥ s
      let v2 := M *ᵥ v1
      s 0 * (v1 1 * v2 2 - v2 1 * v1 2) -
        v1 0 * (s 1 * v2 2 - v2 1 * s 2) +
        v2 0 * (s 1 * v1 2 - v1 1 * s 2) := by
  have h2 : M ^ 2 *ᵥ s = M *ᵥ (M *ᵥ s) := by rw [sq, Matrix.mulVec_mulVec]
  simp only [Matrix.det_fin_three, krylovMatrix_entry, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, Matrix.one_mulVec, pow_one, h2]
  ring

theorem krylov_det_M4 (a b : ℂ) :
    (krylovMatrix (M4 a b) (starterVec a b)).det = (a * b - 1) ^ 4 * (b ^ 3 - a ^ 3) := by
  rw [krylov_det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M4_row_zero, M4_row_one, M4_row_two,
    starterVec_zero, starterVec_one, starterVec_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem krylov_det_M7 (a b : ℂ) :
    (krylovMatrix (M7 a b) (starterVec a b)).det =
      (a * b - 1) ^ 5 * (b ^ 3 - a ^ 3) *
        ((a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3)) * (a * b + (a ^ 3 + b ^ 3) + 1) := by
  rw [krylov_det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M7_row_zero, M7_row_one, M7_row_two,
    starterVec_zero, starterVec_one, starterVec_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem krylov_det_M8 (a b : ℂ) :
    (krylovMatrix (M8 a b) (starterVec a b)).det =
      (a * b - 1) ^ 5 * (b ^ 3 - a ^ 3) *
        ((a * b) ^ 2 * (a ^ 3 + b ^ 3) + 4 * (a * b) ^ 2 + 2 * (a * b) * (a ^ 3 + b ^ 3) +
          (a ^ 3 + b ^ 3) ^ 2 + (a ^ 3 + b ^ 3)) := by
  rw [krylov_det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M8_row_zero, M8_row_one, M8_row_two,
    starterVec_zero, starterVec_one, starterVec_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem krylov_det_M9 (a b : ℂ) :
    (krylovMatrix (M9 a b) (starterVec a b)).det =
      (a * b - 1) ^ 6 * (b ^ 3 - a ^ 3) * (a * b + 1) * (a ^ 3 + b ^ 3 + 2) := by
  rw [krylov_det_fin_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M9_row_zero, M9_row_one, M9_row_two,
    starterVec_zero, starterVec_one, starterVec_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! #### Exact Bézout Exhaustion on Real `(X, Y)` -/

private def pD7s : List ℤ := [-1, 0, -1, -2, 0, -3, 1, -2, 1, -1]
private def pR7s : List ℤ :=
  [1, 3, -2, 9, 19, -15, 40, 34, -37, 93, -3, -25, 92, -43, 12, 18, -4, -6, 9, -4, 1]
private def pK8s : List ℤ := [1, 0, -1, 4, -1, 0, 1]
private def pR8s : List ℤ :=
  [-1, -6, -9, 9, -33, -45, 47, -45, -24, -77, 126, 6, -263, 306, -93, -113, 135, -51, -7, 15,
    -6, 1]

private def pB7t : List ℤ := [0, -2, -3, -4, -5, -6, -8, -4, -3, 0, -1]
private def pC7t : List ℤ :=
  [0, -1, -3, -6, -10, -14, -18, -18, -14, -8, 4, 12, 24, 19, 17, 6, 6, 2, 2]
private def pD7t : List ℤ :=
  [0, 0, 1, 3, 7, 9, 9, 4, -4, -13, -27, -29, -31, -2, 12, 41, 25, 23, -5, 0, -8, 1, -5, -3, -5,
    -2, -1]
private def pB8t : List ℤ := [-2, -4, -5, -4, -5, -6, -6, -2, -1, 0, -1]
private def pC8t : List ℤ :=
  [1, 4, 6, 8, 2, 0, -9, -8, -12, -8, -4, 0, 7, 4, 6, 0, 2, 0, 1]
private def pD8t : List ℤ :=
  [0, 0, 0, -2, 0, 0, 10, 0, 0, -18, 0, 0, 10, 0, 0, 10, 0, 0, -18, 0, 0, 10, 0, 0, -2]

private def pR7_0s : List ℤ := [1, 5, 2, -2, -1]
private def pR9_0s : List ℤ := [-2, -21, -24, 3, 15, 7, 1]

private theorem eval_pB7t (t : ℝ) :
    B7 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pB7t t := by
  simp only [B7, pB7t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
    Int.cast_one]; ring

private theorem eval_pC7t (t : ℝ) :
    C7 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pC7t t := by
  simp only [C7, pC7t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
    Int.cast_one]; ring

private theorem eval_pD7t (t : ℝ) :
    D7 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pD7t t := by
  simp only [D7, pD7t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
    Int.cast_one]; ring

private theorem eval_pB8t (t : ℝ) :
    B8 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pB8t t := by
  simp only [B8, pB8t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
    Int.cast_one]; ring

private theorem eval_pC8t (t : ℝ) :
    C8 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pC8t t := by
  simp only [C8, pC8t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
    Int.cast_one]; ring

private theorem eval_pD8t (t : ℝ) :
    D8 (t ^ 3) (t * (t + 1) * (t ^ 3 + 1)) = evalPoly pD8t t := by
  simp only [D8, pD8t, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg,
    Int.cast_zero]; ring

private theorem factor_D7t :
    polyTrim pD7t = polyTrim (polyMul (polyPow [0, 1] 2)
      (polyMul (polyPow [-1, 1] 3) (polyMul (polyPow [1, 1, 1] 6) pD7s))) := by
  decide

private theorem factor_R7t :
    polyTrim (polySub (polyMul (polyPow pB7t 3) pD7t) (polyPow pC7t 3)) =
      polyTrim (polyMul (polyPow [0, 1] 3) (polyMul (polyPow [-1, 1] 6)
        (polyMul [1, 1] (polyMul (polyPow [1, 1, 1] 12) (polyMul [1, -1, 1] pR7s))))) := by
  decide

private theorem factor_R8t :
    polyTrim (polySub (polyMul (polyPow pB8t 3) pD8t) (polyPow pC8t 3)) =
      polyTrim (polyMul (polyPow [-1, 1] 6) (polyMul [1, 1]
        (polyMul (polyPow [1, 1, 1] 12) (polyMul [1, -1, 1] pR8s)))) := by
  decide

private theorem bezout_X0 :
    polyTrim (polyAdd (polyMul [111, 111, -122, -65, 20, 9] pR7_0s)
      (polyMul [32, -3, -25, 9] pR9_0s)) = [47] := by
  decide

private theorem bezout_D7_K8 :
    polyTrim (polyAdd (polyMul [-11, 8, 28, -12, 4, 9] pD7s)
      (polyMul [-7, 8, 10, 10, 19, -2, 11, -5, 9] pK8s)) = [4] := by
  decide

private def uD7R8 : List ℤ :=
  [-4585599464, -7209163699, -2484809674, 39478091104, -18029171571, -41611238307, 80035692044,
    45802268264, -11747610995, -139470354368, 176410874796, 93791820106, -301652677762,
    191792781889, 43133347416, -126400425200, 64664992925, -1026160395, -13693913478, 6261327614,
    -1109437069]

private def vD7R8 : List ℤ :=
  [1314950632, -680540093, -680905992, -1052876000, -2140513122, 335418376, -1247705581,
    714142269, -1109437069]

private theorem bezout_D7_R8 :
    polyTrim (polyAdd (polyMul uD7R8 pD7s) (polyMul vD7R8 pR8s)) = [3270648832] := by
  decide

private def uR7K8 : List ℤ := [-7978, -31153, -37346, 8476, -13976, -13763]

private def vR7K8 : List ℤ :=
  [9210, 55087, 124059, 131305, 258736, 571150, 346817, 506820, 971301, 131271, 588006, 701322,
    -306919, 379086, 146418, -82106, 18328, 73250, -41076, 13763]

private theorem bezout_R7_K8 :
    polyTrim (polyAdd (polyMul uR7K8 pR7s) (polyMul vR7K8 pK8s)) = [1232] := by
  decide

private def uR7R8 : List ℤ :=
  [-15686351784376667286114371, -66318716230471156682559829, 133175073346462652436706888,
    -455179968429521659276029517, -795844098170587956519725608, 1182691407426656173390492153,
    -1199507601963922501111126634, -418840948654192906680492409, -1078768346539047228871966929,
    2001519640002769788331533928, 439968635166353775727775538, -5602560012083446751917194428,
    6461599468608668900914072271, -1904173216808561901622654091, -2530463576623704135328743914,
    2969112673618884493802033971, -1109079805436828435036423856, -165511643219038572780890753,
    334015807822225148740581562, -132574145091808403084237489, 21873446787367271347366141]

private def vR7R8 : List ℤ :=
  [-26540937343559221931712579, 45867852477754173049372532, -70747050550689523949565838,
    -291391287076264805308189505, 351089501921561100785658022, -560701455826114269551747461,
    -653654948040896411503936621, 900235740006766441910727501, -1723190958710881758506738244,
    21142348675653492708635341, 665464010139530749771676270, -1969028970359220020618947295,
    966752717475620661748582645, -265008638959260236428598042, -372529971993062988132825318,
    79672452348438982228618580, 139810770613867794373589576, -200108198362811970656303430,
    88827251517073860389505207, -21873446787367271347366141]

private theorem bezout_R7_R8 :
    polyTrim (polyAdd (polyMul uR7R8 pR7s) (polyMul vR7R8 pR8s)) =
      [10854585559182554645598208] := by
  decide

/-- Pure real-algebraic exhaustion (`Kowalczyk.tex:1246-1258`): for every `X, Y ∈ ℝ` avoiding the
tractable loci (`X = 1`, `4 X³ = Y²`, `(X, Y) = (-1, 0)`) and the isolated point `(0, -1)`, at
least one of Gadgets 4, 7, 8, 9 satisfies both its cubic eigenvalue-norm-separation condition and
its Krylov starter condition. -/
theorem realCase_polynomial_exhaustion (X Y : ℝ)
    (hX1 : X ≠ 1) (hPlanar : 4 * X ^ 3 ≠ Y ^ 2) (hNeg1 : ¬ (X = -1 ∧ Y = 0))
    (h0m1 : ¬ (X = 0 ∧ Y = -1)) :
    (D4 X Y ≠ 0 ∧ B4 X Y ^ 3 * D4 X Y - C4 X Y ^ 3 ≠ 0) ∨
      (D7 X Y ≠ 0 ∧ B7 X Y ^ 3 * D7 X Y - C7 X Y ^ 3 ≠ 0 ∧
        X ^ 2 + X + Y ≠ 0 ∧ X + Y + 1 ≠ 0) ∨
      (D8 X Y ≠ 0 ∧ B8 X Y ^ 3 * D8 X Y - C8 X Y ^ 3 ≠ 0 ∧
        X ^ 2 * Y + 4 * X ^ 2 + 2 * X * Y + Y ^ 2 + Y ≠ 0) ∨
      (D9 X Y ≠ 0 ∧ B9 X Y ^ 3 * D9 X Y - C9 X Y ^ 3 ≠ 0 ∧
        X + 1 ≠ 0 ∧ Y + 2 ≠ 0) := by
  have hXm1 : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  -- Case 1: X = 0
  by_cases hX0 : X = 0
  · subst hX0
    have hY0 : Y ≠ 0 := fun h => hPlanar (by simp [h])
    have hYm1 : Y ≠ -1 := fun h => h0m1 ⟨rfl, h⟩
    have hYp1 : Y + 1 ≠ 0 := fun h => hYm1 (by linarith)
    have hD7 : D7 0 Y = Y ^ 2 * (Y + 1) := by simp [D7]; ring
    have hR7 : B7 0 Y ^ 3 * D7 0 Y - C7 0 Y ^ 3 = Y ^ 3 * (Y + 1) * evalPoly pR7_0s Y := by
      simp only [B7, C7, D7, pR7_0s, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg,
        Int.cast_one]; ring
    have hD9 : D9 0 Y = Y * (Y + 1) * (Y + 2) := by simp [D9]; ring
    have hR9 : B9 0 Y ^ 3 * D9 0 Y - C9 0 Y ^ 3 = Y * evalPoly pR9_0s Y := by
      simp only [B9, C9, D9, pR9_0s, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg,
        Int.cast_one]; ring
    by_cases hR7s : evalPoly pR7_0s Y = 0
    · right; right; right
      have hYp2 : Y + 2 ≠ 0 := by
        intro h2
        have hYeq : Y = -2 := by linarith
        rw [hYeq] at hR7s
        simp only [pR7_0s, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg,
          Int.cast_one] at hR7s
        norm_num at hR7s
      have hR9s : evalPoly pR9_0s Y ≠ 0 := fun h9 =>
        bezout_contradiction _ pR7_0s _ pR9_0s 47 (by decide) bezout_X0 hR7s h9
      refine ⟨by rw [hD9]; exact mul_ne_zero (mul_ne_zero hY0 hYp1) hYp2,
        by rw [hR9]; exact mul_ne_zero hY0 hR9s, by norm_num, hYp2⟩
    · right; left
      refine ⟨by rw [hD7]; exact mul_ne_zero (pow_ne_zero 2 hY0) hYp1,
        by rw [hR7]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hY0) hYp1) hR7s,
        by simpa using hY0, by simpa using hYp1⟩
  · -- X ≠ 0: check Gadget 4 first
    have hD4 : D4 X Y ≠ 0 := by
      simp only [D4]
      exact mul_ne_zero (neg_ne_zero.mpr hX0) (pow_ne_zero 3 hXm1)
    have hR4_eq : B4 X Y ^ 3 * D4 X Y - C4 X Y ^ 3 =
        (X - 1) ^ 3 * ((X + Y + 1) ^ 3 * X - (X ^ 2 + X + Y) ^ 3) := by
      simp only [B4, C4, D4]; ring
    by_cases hQ4 : (X + Y + 1) ^ 3 * X - (X ^ 2 + X + Y) ^ 3 = 0
    · -- On Q4 = 0: first rule out X + Y + 1 = 0
      have hXY1 : X + Y + 1 ≠ 0 := by
        intro hsum
        have hYeq : Y = -(X + 1) := by linarith
        rw [hYeq] at hQ4
        have hpow : (X ^ 2 - 1) ^ 3 = 0 := by linear_combination -hQ4
        have hsq : (X - 1) * (X + 1) = 0 := by
          have := eq_zero_of_pow_eq_zero hpow; linear_combination this
        rcases mul_eq_zero.mp hsq with h1 | h1
        · exact hXm1 h1
        · have hXeq : X = -1 := by linarith
          exact hNeg1 ⟨hXeq, by linarith⟩
      -- Rational parameterization t = (X² + X + Y) / (X + Y + 1)
      let t : ℝ := (X ^ 2 + X + Y) / (X + Y + 1)
      have ht3 : X = t ^ 3 := by
        have h1 : (X + Y + 1) ^ 3 * X = (X ^ 2 + X + Y) ^ 3 := sub_eq_zero.mp hQ4
        dsimp only [t]
        rw [div_pow, eq_div_iff (pow_ne_zero 3 hXY1), mul_comm]
        exact h1
      have ht0 : t ≠ 0 := fun h => hX0 (by rw [ht3, h]; ring)
      have ht1 : t - 1 ≠ 0 := fun h => hXm1 (by
        have : t = 1 := sub_eq_zero.mp h; rw [ht3, this]; ring)
      have htm1 : t + 1 ≠ 0 := by
        intro h
        have ht_eq : t = -1 := by linarith
        have hX_eq : X = -1 := by rw [ht3, ht_eq]; ring
        have hnum : X ^ 2 + X + Y = -(X + Y + 1) := by
          have h1 : X ^ 2 + X + Y = t * (X + Y + 1) := (div_eq_iff hXY1).mp rfl
          rw [ht_eq] at h1; linear_combination h1
        have hY_eq : Y = 0 := by rw [hX_eq] at hnum; linarith
        exact hNeg1 ⟨hX_eq, hY_eq⟩
      have hY_eq : Y = t * (t + 1) * (t ^ 3 + 1) := by
        have h1 : X ^ 2 + X + Y = t * (X + Y + 1) := (div_eq_iff hXY1).mp rfl
        rw [ht3] at h1
        have h2 : (t - 1) * (Y - t * (t + 1) * (t ^ 3 + 1)) = 0 := by linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht1)
      have hqPos1 : t ^ 2 + t + 1 ≠ 0 := by nlinarith [sq_nonneg (t + 1 / 2)]
      have hqPos2 : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hev_t : evalPoly [0, 1] t = t := by simp [evalPoly_cons, evalPoly_nil]
      have hev_tm1 : evalPoly [-1, 1] t = t - 1 := by simp [evalPoly_cons, evalPoly_nil]; ring
      have hev_tp1 : evalPoly [1, 1] t = t + 1 := by simp [evalPoly_cons, evalPoly_nil]; ring
      have hev_q1 : evalPoly [1, 1, 1] t = t ^ 2 + t + 1 := by
        simp [evalPoly_cons, evalPoly_nil]; ring
      have hev_q2 : evalPoly [1, -1, 1] t = t ^ 2 - t + 1 := by
        simp [evalPoly_cons, evalPoly_nil]; ring
      -- Evaluate D7, K7, R7, D8, K8, R8 at (t^3, t*(t+1)*(t^3+1))
      have hD7_eq : D7 X Y =
          t ^ 2 * (t - 1) ^ 3 * (t ^ 2 + t + 1) ^ 6 * evalPoly pD7s t := by
        rw [ht3, hY_eq, eval_pD7t]
        have h := congrArg (fun p => evalPoly p t) factor_D7t
        rw [evalPoly_polyTrim, evalPoly_polyTrim] at h
        simp only [evalPoly_polyMul, evalPoly_polyPow, hev_t, hev_tm1, hev_q1] at h
        rw [h]; simp only [mul_assoc]
      have hK7_1 : X ^ 2 + X + Y = t * (t + 1) * (t ^ 2 + t + 1) * (t ^ 2 - t + 1) := by
        rw [ht3, hY_eq]; ring
      have hK7_2 : X + Y + 1 = (t + 1) * (t ^ 2 + t + 1) * (t ^ 2 - t + 1) := by
        rw [ht3, hY_eq]; ring
      have hR7_eq : B7 X Y ^ 3 * D7 X Y - C7 X Y ^ 3 =
          t ^ 3 * (t - 1) ^ 6 * (t + 1) * (t ^ 2 + t + 1) ^ 12 * (t ^ 2 - t + 1) *
            evalPoly pR7s t := by
        rw [ht3, hY_eq, eval_pB7t, eval_pC7t, eval_pD7t]
        have h := congrArg (fun p => evalPoly p t) factor_R7t
        rw [evalPoly_polyTrim, evalPoly_polyTrim] at h
        simp only [evalPoly_polySub, evalPoly_polyMul, evalPoly_polyPow,
          hev_t, hev_tm1, hev_tp1, hev_q1, hev_q2] at h
        rw [h]; simp only [mul_assoc]
      have hD8_eq : D8 X Y =
          -2 * t ^ 3 * (t - 1) ^ 6 * (t + 1) * (t ^ 2 + t + 1) ^ 6 * (t ^ 2 - t + 1) := by
        rw [ht3, D8]
        have h1 : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
        have h2 : t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) := by ring
        rw [h1, h2, mul_pow]
        generalize (t - 1) = a; generalize (t + 1) = b
        generalize (t ^ 2 + t + 1) = c; generalize (t ^ 2 - t + 1) = d
        ring
      have hK8_eq : X ^ 2 * Y + 4 * X ^ 2 + 2 * X * Y + Y ^ 2 + Y =
          t * (t ^ 2 + t + 1) ^ 2 * evalPoly pK8s t := by
        rw [ht3, hY_eq]
        simp only [pK8s, evalPoly_cons, evalPoly_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
          Int.cast_one]; ring
      have hR8_eq : B8 X Y ^ 3 * D8 X Y - C8 X Y ^ 3 =
          (t - 1) ^ 6 * (t + 1) * (t ^ 2 + t + 1) ^ 12 * (t ^ 2 - t + 1) * evalPoly pR8s t := by
        rw [ht3, hY_eq, eval_pB8t, eval_pC8t, eval_pD8t]
        have h := congrArg (fun p => evalPoly p t) factor_R8t
        rw [evalPoly_polyTrim, evalPoly_polyTrim] at h
        simp only [evalPoly_polySub, evalPoly_polyMul, evalPoly_polyPow,
          hev_tm1, hev_tp1, hev_q1, hev_q2] at h
        rw [h]; simp only [mul_assoc]
      -- Either Gadget 7 works or Gadget 8 works (by the 4 Bézout witnesses)!
      by_cases hD7z : evalPoly pD7s t = 0
      · right; right; left
        have hK8nz : evalPoly pK8s t ≠ 0 := fun h =>
          bezout_contradiction _ pD7s _ pK8s 4 (by decide) bezout_D7_K8 hD7z h
        have hR8nz : evalPoly pR8s t ≠ 0 := fun h =>
          bezout_contradiction _ pD7s _ pR8s 3270648832 (by decide) bezout_D7_R8 hD7z h
        refine ⟨?_, ?_, ?_⟩
        · rw [hD8_eq]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (by norm_num) (pow_ne_zero 3 ht0)) (pow_ne_zero 6 ht1)) htm1)
            (pow_ne_zero 6 hqPos1)) hqPos2
        · rw [hR8_eq]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 ht1) htm1)
            (pow_ne_zero 12 hqPos1)) hqPos2) hR8nz
        · rw [hK8_eq]
          exact mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero 2 hqPos1)) hK8nz
      · by_cases hR7z : evalPoly pR7s t = 0
        · right; right; left
          have hK8nz : evalPoly pK8s t ≠ 0 := fun h =>
            bezout_contradiction _ pR7s _ pK8s 1232 (by decide) bezout_R7_K8 hR7z h
          have hR8nz : evalPoly pR8s t ≠ 0 := fun h =>
            bezout_contradiction _ pR7s _ pR8s 10854585559182554645598208 (by decide)
              bezout_R7_R8 hR7z h
          refine ⟨?_, ?_, ?_⟩
          · rw [hD8_eq]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (by norm_num) (pow_ne_zero 3 ht0)) (pow_ne_zero 6 ht1)) htm1)
              (pow_ne_zero 6 hqPos1)) hqPos2
          · rw [hR8_eq]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 ht1) htm1)
              (pow_ne_zero 12 hqPos1)) hqPos2) hR8nz
          · rw [hK8_eq]
            exact mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero 2 hqPos1)) hK8nz
        · right; left
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hD7_eq]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0)
              (pow_ne_zero 3 ht1)) (pow_ne_zero 6 hqPos1)) hD7z
          · rw [hR7_eq]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (pow_ne_zero 3 ht0) (pow_ne_zero 6 ht1)) htm1) (pow_ne_zero 12 hqPos1)) hqPos2)
              hR7z
          · rw [hK7_1]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 htm1) hqPos1) hqPos2
          · rw [hK7_2]
            exact mul_ne_zero (mul_ne_zero htm1 hqPos1) hqPos2
    · left
      exact ⟨hD4, by rw [hR4_eq]; exact mul_ne_zero (pow_ne_zero 3 hXm1) hQ4⟩

/-- At the isolated real exception `(X, Y) = (0, -1)` (corresponding to `Hol(0, -1)` via
`Lemma transform`), unary Gadget 13 has eigenvalues `-1` and `-2`, giving distinct norms. -/
theorem M13_zero_neg_one_distinct_norms : HasDistinctNormNonzeroEigs (M13 0 (-1)) := by
  have hmat : M13 0 (-1) = !![-1, 1; 0, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M13_row_zero, M13_row_one] <;> norm_num
  rw [hmat]
  have hdet : (!![-1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ).det = 2 := by
    simp [Matrix.det_fin_two]
  have htr : (!![-1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ).trace = -3 := by
    simp [Matrix.trace_fin_two]; norm_num
  refine ⟨by rw [hdet]; norm_num, -1, -2, ?_, ?_, by norm_num⟩
  · rw [Polynomial.IsRoot.def, charpoly_fin_two, htr, hdet]
    simp; norm_num
  · rw [Polynomial.IsRoot.def, charpoly_fin_two, htr, hdet]
    simp; norm_num

/-- Full algebraic exhaustion for `Theorem realCase` (`Kowalczyk.tex:1201-1259`): for every
`a, b ∈ ℂ` with `X = ab ∈ ℝ`, `Y = a³ + b³ ∈ ℝ`, `X ≠ 1`, `4 X³ ≠ Y²`, `(X, Y) ≠ (-1, 0)`,
either `(X, Y) = (0, -1)` (handled via `Hol(0, -1)` and `M₁₃`) or one of binary Gadgets 4, 7, 8, 9
satisfies both the distinct-norm eigenvalue condition and the Krylov starter condition. -/
theorem realCase_gadget_exhaustion {a b : ℂ}
    (hXim : (a * b).im = 0) (hYim : (a ^ 3 + b ^ 3).im = 0)
    (hX1 : a * b ≠ 1) (hPlanar : 4 * (a * b) ^ 3 ≠ (a ^ 3 + b ^ 3) ^ 2)
    (hNeg1 : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0)) :
    (a * b = 0 ∧ a ^ 3 + b ^ 3 = -1) ∨
      (HasDistinctNormNonzeroEigs3 (M4 a b) ∧
        (krylovMatrix (M4 a b) (starterVec a b)).det ≠ 0) ∨
      (HasDistinctNormNonzeroEigs3 (M7 a b) ∧
        (krylovMatrix (M7 a b) (starterVec a b)).det ≠ 0) ∨
      (HasDistinctNormNonzeroEigs3 (M8 a b) ∧
        (krylovMatrix (M8 a b) (starterVec a b)).det ≠ 0) ∨
      (HasDistinctNormNonzeroEigs3 (M9 a b) ∧
        (krylovMatrix (M9 a b) (starterVec a b)).det ≠ 0) := by
  obtain ⟨X, hX⟩ := (exists_real_iff_im_eq_zero (a * b)).mpr hXim
  obtain ⟨Y, hY⟩ := (exists_real_iff_im_eq_zero (a ^ 3 + b ^ 3)).mpr hYim
  have hXeq : a * b = X := hX.symm
  have hYeq : a ^ 3 + b ^ 3 = Y := hY.symm
  have hcube : b ^ 3 - a ^ 3 ≠ 0 := by
    intro h
    apply hPlanar
    have hba : a ^ 3 = b ^ 3 := (sub_eq_zero.mp h).symm
    exact (coordinate_change_XZ a b).2.2.mpr hba
  have hXm1C : a * b - 1 ≠ 0 := sub_ne_zero.mpr hX1
  by_cases h0m1 : X = 0 ∧ Y = -1
  · left
    exact ⟨by rw [hXeq, h0m1.1]; simp, by rw [hYeq, h0m1.2]; simp⟩
  · right
    have hX1R : X ≠ 1 := fun h => hX1 (by rw [hXeq, h]; simp)
    have hPlR : 4 * X ^ 3 ≠ Y ^ 2 := fun h => hPlanar (by
      rw [hXeq, hYeq]; exact_mod_cast h)
    have hNeg1R : ¬ (X = -1 ∧ Y = 0) := fun ⟨h1, h2⟩ => hNeg1
      ⟨by rw [hXeq, h1]; simp, by rw [hYeq, h2]; simp⟩
    rcases realCase_polynomial_exhaustion X Y hX1R hPlR hNeg1R h0m1 with
      ⟨hD, hR⟩ | ⟨hD, hR, hK1, hK2⟩ | ⟨hD, hR, hK⟩ | ⟨hD, hR, hK1, hK2⟩
    · left
      refine ⟨hasDistinctNormNonzeroEigs3_of_real_charpoly (charpoly_M4 hXeq hYeq) hD hR, ?_⟩
      rw [krylov_det_M4]
      exact mul_ne_zero (pow_ne_zero 4 hXm1C) hcube
    · right; left
      refine ⟨hasDistinctNormNonzeroEigs3_of_real_charpoly (charpoly_M7 hXeq hYeq) hD hR, ?_⟩
      rw [krylov_det_M7, hXeq, hYeq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (by rw [← hXeq]; exact hXm1C))
        hcube) (by exact_mod_cast hK1)) (by exact_mod_cast hK2)
    · right; right; left
      refine ⟨hasDistinctNormNonzeroEigs3_of_real_charpoly (charpoly_M8 hXeq hYeq) hD hR, ?_⟩
      rw [krylov_det_M8, hXeq, hYeq]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (by rw [← hXeq]; exact hXm1C)) hcube)
        (by exact_mod_cast hK)
    · right; right; right
      refine ⟨hasDistinctNormNonzeroEigs3_of_real_charpoly (charpoly_M9 hXeq hYeq) hD hR, ?_⟩
      rw [krylov_det_M9, hXeq, hYeq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 (by rw [← hXeq]; exact hXm1C))
        hcube) (by exact_mod_cast hK1)) (by exact_mod_cast hK2)

/-! ### `Lemma abEqual`: Counterexample to `Kowalczyk.tex:1401` and Repaired Circulant Proof -/

/-- **Counterexample to the Mathematica `Resolve` claim at `Kowalczyk.tex:1401` (`Lemma abEqual`)**:
At `a = 1/2 + (√15 / 2) i ∉ ℝ` (with `a ≠ ±i`), the symmetric Gadget 4 matrix
`M = [[a(a²+1), 2a], [2a², a²+1]]` satisfies `tr(M) * ‖det(M)‖ = conj(tr(M)) * det(M)` (and its
eigenvalues have equal norm), refuting the intermediate inequality claimed at `Kowalczyk.tex:1401`.
-/
theorem abEqual_mathematica_claim_counterexample :
    ∃ a : ℂ, a.im ≠ 0 ∧ a ≠ Complex.I ∧ a ≠ -Complex.I ∧
      let M := M4Sym a
      M.trace * (‖M.det‖ : ℂ) = conj M.trace * M.det ∧
      ∀ α β : ℂ, M.charpoly.IsRoot α → M.charpoly.IsRoot β → ‖α‖ = ‖β‖ := by
  let a : ℂ := ⟨1 / 2, Real.sqrt 15 / 2⟩
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hpos15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have him : a.im ≠ 0 := by simp [a]
  have hneI : a ≠ Complex.I := fun h => by
    have := congrArg Complex.re h; simp [a] at this
  have hnemI : a ≠ -Complex.I := fun h => by
    have := congrArg Complex.re h; simp [a] at this
  have ha_sq : a ^ 2 = a - 4 := by
    apply Complex.ext
    · simp [sq, a]
      nlinarith [hsq15]
    · simp [sq, a]
      ring
  have htr : (M4Sym a).trace = (a + 1) * (a ^ 2 + 1) := by
    rw [M4Sym_trace]; ring
  have hdet : (M4Sym a).det = a * (a - 1) ^ 2 * (a + 1) ^ 2 := by
    rw [M4Sym_det]; ring
  -- Notice tr^2 / det = 5/4!
  have hratio' : 4 * (M4Sym a).trace ^ 2 = 5 * (M4Sym a).det := by
    rw [htr, hdet]
    have h1 : a ^ 2 + 1 = a - 3 := by linear_combination ha_sq
    have h2 : (a - 3) ^ 2 = -5 * a + 5 := by linear_combination ha_sq
    have h3 : a * (a - 1) ^ 2 = -4 * a + 4 := by linear_combination (a - 1) * ha_sq
    rw [h1]
    calc 4 * ((a + 1) * (a - 3)) ^ 2 = 4 * (a + 1) ^ 2 * (a - 3) ^ 2 := by ring
      _ = 4 * (a + 1) ^ 2 * (-5 * a + 5) := by rw [h2]
      _ = 5 * (-4 * a + 4) * (a + 1) ^ 2 := by ring
      _ = 5 * (a * (a - 1) ^ 2 * (a + 1) ^ 2) := by rw [← h3]; ring
  have hdet_ne : (M4Sym a).det ≠ 0 := by
    rw [hdet]
    have ha0 : a ≠ 0 := fun h => him (by simp [h])
    have ha1 : a - 1 ≠ 0 := fun h => him (by
      have : a = 1 := sub_eq_zero.mp h; simp [this])
    have hap1 : a + 1 ≠ 0 := fun h => him (by
      have : a = -1 := eq_neg_of_add_eq_zero_left h; simp [this])
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 ha1)) (pow_ne_zero 2 hap1)
  have htr_ne : (M4Sym a).trace ≠ 0 := fun h => by
    rw [h] at hratio'
    have : (M4Sym a).det = 0 := by linear_combination -hratio' / 5
    exact hdet_ne this
  have hnorm_det : (‖(M4Sym a).det‖ : ℂ) = 4 / 5 * ((‖(M4Sym a).trace‖ : ℂ) ^ 2) := by
    have h1 : 4 * ‖(M4Sym a).trace‖ ^ 2 = 5 * ‖(M4Sym a).det‖ := by
      have := congrArg norm hratio'
      simpa [norm_mul, norm_pow] using this
    have h2 : ‖(M4Sym a).det‖ = 4 / 5 * ‖(M4Sym a).trace‖ ^ 2 := by linarith
    have h3 := congrArg Complex.ofReal h2
    push_cast at h3
    exact h3
  have hconj_eq : (M4Sym a).trace * (‖(M4Sym a).det‖ : ℂ) =
      conj (M4Sym a).trace * (M4Sym a).det := by
    have htsq : (M4Sym a).trace * conj (M4Sym a).trace = ((‖(M4Sym a).trace‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnorm_det]
    linear_combination -(4 / 5 * (M4Sym a).trace) * htsq +
      (1 / 5 * conj (M4Sym a).trace) * hratio'
  refine ⟨a, him, hneI, hnemI, hconj_eq, ?_⟩
  -- Moreover its two eigenvalues satisfy (α/β)^2 + (3/4)*(α/β) + 1 = 0, so both lie on |z| = 1!
  intro α β hα hβ
  obtain ⟨μ₁, μ₂, hfac, htr_eq, hdet_eq⟩ := exists_eigenvalues_fin_two (M4Sym a)
  have hμ1_ne : μ₁ ≠ 0 := fun h => hdet_ne (by rw [← hdet_eq, h, zero_mul])
  have hμ2_ne : μ₂ ≠ 0 := fun h => hdet_ne (by rw [← hdet_eq, h, mul_zero])
  have hquad : (μ₁ / μ₂) ^ 2 + (3 / 4 : ℂ) * (μ₁ / μ₂) + 1 = 0 := by
    have h1 : 4 * (μ₁ + μ₂) ^ 2 = 5 * (μ₁ * μ₂) := by rw [htr_eq, hdet_eq]; exact hratio'
    field_simp [hμ2_ne]
    linear_combination h1
  have hnorm_eq : ‖μ₁‖ = ‖μ₂‖ := by
    set w := μ₁ / μ₂
    have hw_sq : (w + 3 / 8) ^ 2 = -55 / 64 := by linear_combination hquad
    have hw_re : w.re = -3 / 8 := by
      have him0 : ((w + 3 / 8) ^ 2).im = 0 := by rw [hw_sq]; norm_num
      have hprod : 2 * (w.re + 3 / 8) * w.im = 0 := by
        simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im] at him0
        norm_num at him0
        linarith
      by_cases hwi : w.im = 0
      · have hre0 : (w.re + 3 / 8) ^ 2 = -55 / 64 := by
          have := congrArg Complex.re hw_sq
          simpa [sq, Complex.mul_re, Complex.add_re, Complex.add_im, hwi] using this
        nlinarith [sq_nonneg (w.re + 3 / 8)]
      · have := (mul_eq_zero.mp hprod).resolve_right hwi
        linarith
    have hw_im2 : w.im ^ 2 = 55 / 64 := by
      have := congrArg Complex.re hw_sq
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, hw_re] at this
      norm_num at this
      linarith
    have hwnorm : ‖w‖ = 1 := by
      have hnsq : Complex.normSq w = 1 := by
        rw [Complex.normSq_apply, hw_re]; nlinarith [hw_im2]
      rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have : ‖μ₁‖ / ‖μ₂‖ = 1 := by simpa [w, norm_div] using hwnorm
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hμ2_ne)).mp this
  have hr : ∀ z, (M4Sym a).charpoly.IsRoot z → z = μ₁ ∨ z = μ₂ := fun z hz => by
    simpa [Polynomial.IsRoot, hfac, sub_eq_zero] using hz
  rcases hr α hα with rfl | rfl <;> rcases hr β hβ with rfl | rfl
  · rfl
  · exact hnorm_eq
  · exact hnorm_eq.symm
  · rfl

/-- Stronger counterexample at `Kowalczyk.tex:1401`: there exists `a ∈ ℂ \ (ℝ ∪ {±i})` where the
eigenvalues `α, β` of `M4Sym a` actually satisfy `(α / β)⁴ = 1` (a 4th root of unity), so Gadget 4
fails the eigenvalue-ratio hypothesis of `Lemma unaryConstruction` altogether. -/
theorem abEqual_gadget4_root_of_unity_counterexample :
    ∃ a : ℂ, a.im ≠ 0 ∧ a ≠ Complex.I ∧ a ≠ -Complex.I ∧
      let M := M4Sym a
      M.trace * (‖M.det‖ : ℂ) = conj M.trace * M.det ∧
      ∀ α β : ℂ, M.charpoly.IsRoot α → M.charpoly.IsRoot β → α ^ 4 = β ^ 4 := by
  let s : ℂ := 1 + Complex.I * Real.sqrt 3
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + 1
  have hPdeg : P.degree ≠ 0 := by
    intro h0
    have hnd0 : P.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hcoeff0 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff1 : P.coeff 2 = 1 := by simp [P, Polynomial.coeff_one]
    exact one_ne_zero (hcoeff1.symm.trans hcoeff0)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hPdeg
  have ha_eq : a ^ 2 - s * a + 1 = 0 := by
    rw [Polynomial.IsRoot.def] at ha
    simpa [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using ha
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha_eq; norm_num at ha_eq
  have hsim : s.im ≠ 0 := by simp [s]
  have him : a.im ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (exists_real_iff_im_eq_zero a).mpr h
    have hr0 : r ≠ 0 := fun h0 => ha0 (by rw [← hr, h0]; simp)
    have hseq : s = (((r ^ 2 + 1) / r : ℝ) : ℂ) := by
      rw [← hr] at ha_eq
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      push_cast; field_simp [hrc]; linear_combination -ha_eq
    exact hsim (by rw [hseq]; exact Complex.ofReal_im _)
  have hneI : a ≠ Complex.I := fun h => by
    rw [h] at ha_eq
    have : s * Complex.I = 0 := by linear_combination -ha_eq + Complex.I_sq
    have hs0 : s = 0 := (mul_eq_zero.mp this).resolve_right Complex.I_ne_zero
    exact hsim (by simp [hs0])
  have hnemI : a ≠ -Complex.I := fun h => by
    rw [h] at ha_eq
    have : s * Complex.I = 0 := by linear_combination ha_eq - Complex.I_sq
    have hs0 : s = 0 := (mul_eq_zero.mp this).resolve_right Complex.I_ne_zero
    exact hsim (by simp [hs0])
  have hs_rel : s ^ 2 = 2 * (s - 2) := by
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp only [s]
    linear_combination (Real.sqrt 3 : ℂ) ^ 2 * Complex.I_sq - h3
  have hratio : (M4Sym a).trace ^ 2 = 2 * (M4Sym a).det := by
    have htr : (M4Sym a).trace = (a + 1) * (a ^ 2 + 1) := by
      rw [M4Sym_trace]; ring
    have hdet : (M4Sym a).det = a * (a - 1) ^ 2 * (a + 1) ^ 2 := by
      rw [M4Sym_det]; ring
    rw [htr, hdet]
    have h1 : a ^ 2 + 1 = s * a := by linear_combination ha_eq
    have h2 : (a - 1) ^ 2 = (s - 2) * a := by linear_combination ha_eq
    rw [h1, h2]
    linear_combination (a + 1) ^ 2 * a ^ 2 * hs_rel
  have hdet_ne : (M4Sym a).det ≠ 0 := by
    have hdet : (M4Sym a).det = a * (a - 1) ^ 2 * (a + 1) ^ 2 := by
      rw [M4Sym_det]; ring
    rw [hdet]
    have ha1 : a - 1 ≠ 0 := fun h => him (by have := sub_eq_zero.mp h; simp [this])
    have hap1 : a + 1 ≠ 0 := fun h => him (by
      have := eq_neg_of_add_eq_zero_left h; simp [this])
    exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 ha1)) (pow_ne_zero 2 hap1)
  have hnorm_det : (‖(M4Sym a).det‖ : ℂ) = 1 / 2 * ((‖(M4Sym a).trace‖ : ℂ) ^ 2) := by
    have h1 : ‖(M4Sym a).trace‖ ^ 2 = 2 * ‖(M4Sym a).det‖ := by
      have := congrArg norm hratio
      simpa [norm_mul, norm_pow] using this
    have h2 : ‖(M4Sym a).det‖ = 1 / 2 * ‖(M4Sym a).trace‖ ^ 2 := by linarith
    have h3 := congrArg Complex.ofReal h2
    push_cast at h3
    exact h3
  have hconj_eq : (M4Sym a).trace * (‖(M4Sym a).det‖ : ℂ) =
      conj (M4Sym a).trace * (M4Sym a).det := by
    have htsq : (M4Sym a).trace * conj (M4Sym a).trace = ((‖(M4Sym a).trace‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hnorm_det]
    linear_combination -(1 / 2 * (M4Sym a).trace) * htsq +
      (1 / 2 * conj (M4Sym a).trace) * hratio
  refine ⟨a, him, hneI, hnemI, hconj_eq, ?_⟩
  intro α β hα hβ
  obtain ⟨μ₁, μ₂, hfac, htr_eq, hdet_eq⟩ := exists_eigenvalues_fin_two (M4Sym a)
  have hsq0 : μ₁ ^ 2 + μ₂ ^ 2 = 0 := by
    have h1 : (μ₁ + μ₂) ^ 2 = 2 * (μ₁ * μ₂) := by rw [htr_eq, hdet_eq]; exact hratio
    linear_combination h1
  have hpow4 : μ₁ ^ 4 = μ₂ ^ 4 := by linear_combination (μ₁ ^ 2 - μ₂ ^ 2) * hsq0
  have hr : ∀ z, (M4Sym a).charpoly.IsRoot z → z = μ₁ ∨ z = μ₂ := fun z hz => by
    simpa [Polynomial.IsRoot, hfac, sub_eq_zero] using hz
  rcases hr α hα with rfl | rfl <;> rcases hr β hβ with rfl | rfl
  · rfl
  · exact hpow4
  · exact hpow4.symm
  · rfl

/-- Symmetric circulant `2 × 2` matrices `!![p, q; q, p]` are closed under multiplication and
preserve the circulant form `M ^ k * edgeMat a a`. -/
theorem circulant_pow_mul_edgeMat {p q a : ℂ} (k : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![p, q; q, p]
    let v := M ^ k *ᵥ ![a, 1]
    M ^ k * edgeMat a a = !![v 0, v 1; v 1, v 0] := by
  intro M
  induction k with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [edgeMat_row_zero, edgeMat_row_one]
  | succ k ih =>
      have hstep : M ^ (k + 1) * edgeMat a a = M * (M ^ k * edgeMat a a) := by
        rw [pow_succ', Matrix.mul_assoc]
      have hv : M ^ (k + 1) *ᵥ ![a, 1] = M *ᵥ (M ^ k *ᵥ ![a, 1]) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hstep, ih, hv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **Repaired algebraic engine for `Lemma abEqual`**: for EVERY `a ∈ ℂ \ {0, ±1, ±i}` (including
all real and complex counterexamples to `Kowalczyk.tex:1401`), either unary Gadget 11 (`M₁₁(a,a)`)
or unary Gadget 10 (`M₁₀(a,a)`) is a symmetric circulant `2 × 2` matrix with nonzero eigenvalues of
distinct norm for which `![a, 1]` is NOT a column eigenvector. -/
theorem abEqual_repaired_circulant_gadget {a : ℂ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1)
    (haI : a ≠ Complex.I) (hamI : a ≠ -Complex.I) :
    (HasDistinctNormNonzeroEigs (M11 a a) ∧
      ∀ c : ℂ, M11 a a *ᵥ ![a, 1] ≠ c • ![a, 1]) ∨
    (HasDistinctNormNonzeroEigs (M10 a a) ∧
      ∀ c : ℂ, M10 a a *ᵥ ![a, 1] ≠ c • ![a, 1]) := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hp1 : a + 1 ≠ 0 := fun h => ham1 (eq_neg_of_add_eq_zero_left h)
  have hq_ne : a ^ 2 + a ≠ 0 := by
    have : a ^ 2 + a = a * (a + 1) := by ring
    rw [this]; exact mul_ne_zero ha0 hp1
  have hnonEig : ∀ p : ℂ, ∀ c : ℂ,
      (!![p, a ^ 2 + a; a ^ 2 + a, p] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![a, 1] ≠ c • ![a, 1] := by
    intro p c hc
    have h0 : p * a + (a ^ 2 + a) = c * a := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have h1' : (a ^ 2 + a) * a + p = c := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    have hmul : (a ^ 2 + a) * (a ^ 2 - 1) = 0 := by linear_combination a * h1' - h0
    have hsq := (mul_eq_zero.mp hmul).resolve_left hq_ne
    have hfac : (a - 1) * (a + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact h1 h'
    · exact hp1 h'
  by_cases hre : a.re = 0
  · right
    have hM10 : M10 a a = !![a ^ 3 + 1, a ^ 2 + a; a ^ 2 + a, a ^ 3 + 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M10_row_zero, M10_row_one, add_comm]
    have ha2p1 : a ^ 2 + 1 ≠ 0 := by
      intro h
      have hfac : (a - Complex.I) * (a + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact haI (sub_eq_zero.mp h')
      · exact hamI (eq_neg_of_add_eq_zero_left h')
    let μ₁ : ℂ := (a + 1) * (a ^ 2 + 1)
    let μ₂ : ℂ := (a - 1) ^ 2 * (a + 1)
    have htr : (M10 a a).trace = μ₁ + μ₂ := by
      simp only [Matrix.trace_fin_two, M10_row_zero, M10_row_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, μ₁, μ₂]; ring
    have hdet : (M10 a a).det = μ₁ * μ₂ := by
      simp only [Matrix.det_fin_two, M10_row_zero, M10_row_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, μ₁, μ₂]; ring
    have hfac : (M10 a a).charpoly =
        (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
      rw [charpoly_fin_two, htr, hdet]
      simp only [map_add, map_mul]
      ring
    have hdet_ne : (M10 a a).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero hp1 ha2p1) (mul_ne_zero (pow_ne_zero 2 h1) hp1)
    have hnorm_ne : ‖μ₁‖ ≠ ‖μ₂‖ := by
      intro hEq
      have h1' : ‖a + 1‖ * ‖a ^ 2 + 1‖ = ‖a - 1‖ ^ 2 * ‖a + 1‖ := by
        simpa [μ₁, μ₂, norm_mul, norm_pow] using hEq
      have h2' : ‖a ^ 2 + 1‖ = ‖a - 1‖ ^ 2 := by
        have hpos : ‖a + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hp1
        have hmul : (‖a ^ 2 + 1‖ - ‖a - 1‖ ^ 2) * ‖a + 1‖ = 0 := by linear_combination h1'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
      -- Since a.re = 0, write v = a.im ≠ 0: a = v*I, ‖a^2+1‖ = |1 - v^2|, ‖a-1‖^2 = 1 + v^2
      set v : ℝ := a.im
      have hv0 : v ≠ 0 := fun hv => ha0 (Complex.ext hre hv)
      have ha_eq : a = (v : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp [v])
      have hL : ‖a ^ 2 + 1‖ = |1 - v ^ 2| := by
        have : a ^ 2 + 1 = ((1 - v ^ 2 : ℝ) : ℂ) := by
          rw [ha_eq]; push_cast; linear_combination (v : ℂ) ^ 2 * Complex.I_sq
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      have hR : ‖a - 1‖ ^ 2 = 1 + v ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [hre, v]; ring
      rw [hL, hR] at h2'
      rcases abs_cases (1 - v ^ 2) with ⟨heq, _⟩ | ⟨heq, _⟩
      · nlinarith [sq_pos_of_ne_zero hv0]
      · nlinarith
    refine ⟨⟨hdet_ne, μ₁, μ₂, by simp [Polynomial.IsRoot, hfac], by simp [Polynomial.IsRoot, hfac],
      hnorm_ne⟩, ?_⟩
    rw [hM10]; exact hnonEig (a ^ 3 + 1)
  · left
    have hM11 : M11 a a = !![a ^ 3 + a ^ 2, a ^ 2 + a; a ^ 2 + a, a ^ 3 + a ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M11_row_zero, M11_row_one] <;> ring
    let μ₁ : ℂ := a * (a + 1) ^ 2
    let μ₂ : ℂ := a * (a - 1) * (a + 1)
    have htr : (M11 a a).trace = μ₁ + μ₂ := by
      simp only [Matrix.trace_fin_two, M11_row_zero, M11_row_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, μ₁, μ₂]; ring
    have hdet : (M11 a a).det = μ₁ * μ₂ := by
      simp only [Matrix.det_fin_two, M11_row_zero, M11_row_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, μ₁, μ₂]; ring
    have hfac : (M11 a a).charpoly =
        (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
      rw [charpoly_fin_two, htr, hdet]
      simp only [map_add, map_mul]
      ring
    have hdet_ne : (M11 a a).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 hp1))
        (mul_ne_zero (mul_ne_zero ha0 h1) hp1)
    have hnorm_ne : ‖μ₁‖ ≠ ‖μ₂‖ := by
      intro hEq
      have h1' : ‖a‖ * ‖a + 1‖ ^ 2 = ‖a‖ * ‖a - 1‖ * ‖a + 1‖ := by
        simpa [μ₁, μ₂, norm_mul, norm_pow] using hEq
      have h2' : ‖a + 1‖ = ‖a - 1‖ := by
        have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
        have hp_ne : ‖a + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hp1
        have hmul : (‖a + 1‖ - ‖a - 1‖) * (‖a‖ * ‖a + 1‖) = 0 := by linear_combination h1'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero ha_ne hp_ne))
      have hsq : Complex.normSq (a + 1) = Complex.normSq (a - 1) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h2']
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im] at hsq
      exact hre (by linarith)
    refine ⟨⟨hdet_ne, μ₁, μ₂, by simp [Polynomial.IsRoot, hfac], by simp [Polynomial.IsRoot, hfac],
      hnorm_ne⟩, ?_⟩
    rw [hM11]; exact hnonEig (a ^ 3 + a ^ 2)

end Papers.arxiv_1001_0464
