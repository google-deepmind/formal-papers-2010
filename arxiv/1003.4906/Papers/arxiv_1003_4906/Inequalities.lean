module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun Daochun, Gu Zhendong, Liu Weiqun, Yue
   Chao, "The order of complex numbers", arXiv:1003.4906 (v1), https://arxiv.org/abs/1003.4906.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1003_4906.SetOperations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solving Complex Inequalities via Lexicographic Order and Set Operations

Formalizes Section 4 of Sun, Gu, Liu, and Yue, *The order of complex numbers* (`arXiv:1003.4906v1`),
defining the solution set of a complex inequality `f(z) ≥ᶜ g(z)` and solving four canonical
classes of inequalities in `ℂ` in terms of rotated, inverted, square-root, and translated
lexicographic half-planes.

## Main declarations

- `Papers.arxiv_1003_4906.solSet`: the solution set `{z : ℂ | f z ≥ᶜ g z}` of a complex
  inequality (`Definition 7`), with `halfPlane_eq_solSet` relating it to `halfPlane`
  (`Definition 8`).
- `Papers.arxiv_1003_4906.solSet_linear`: solution of the single linear inequality
  `A * z - B ≥ᶜ 0` as `rotSet (-θ) (halfPlane (B / r))` (`Section 4, Problem 1`).
- `Papers.arxiv_1003_4906.solSet_linear_system`,
  `Papers.arxiv_1003_4906.problem2_source_counterexample`: solution of the system of two linear
  inequalities `A * z - B ≥ᶜ 0`, `C * z - D ≥ᶜ 0` as the intersection
  `rotSet (-θ) (halfPlane (B / r)) ∩ rotSet (-φ) (halfPlane (D / u))` (`Section 4, Problem 2`),
  together with a counterexample showing that using `B / u` in the second half-plane fails when
  `D ≠ B`.
- `Papers.arxiv_1003_4906.solSet_linear_fractional`: solution of the linear fractional
  inequality `(A * z + B) / (z + C) ≥ᶜ D` away from the pole `z = -C` (`Section 4, Problem 3`).
- `Papers.arxiv_1003_4906.solSet_quadratic`: solution of the quadratic complex inequality
  `A * z ^ 2 + B * z + C ≥ᶜ 0` (`Section 4, Problem 4`).

## Paper correspondence

- Section 4, Definition 7 (solution set of a complex inequality): `solSet`.
- Section 4, Definition 8 (lexicographic half-plane as solution set): `halfPlane_eq_solSet`.
- Section 4, Problem 1 (single linear inequality, explicitly requiring `0 < r`): `solSet_linear`.
- Section 4, Problem 2 (system of two linear inequalities, explicitly requiring `0 < r` and `0 < u`,
  and correcting the second half-plane constant from `B / u` to `D / u`): `solSet_linear_system`,
  `problem2_source_counterexample`.
- Section 4, Problem 3 (linear fractional inequality away from the pole `z = -C`, with `0 < r`):
  `solSet_linear_fractional`.
- Section 4, Problem 4 (quadratic complex inequality, with `0 < r`): `solSet_quadratic`.
-/

public section

namespace Papers.arxiv_1003_4906

/-! ### Solution Set of a Complex Inequality (Definitions 7 and 8) -/

/-- The solution set `{z ∈ ℂ | f z ≥ᶜ g z}` of the complex inequality `f(z) ≥ᶜ g(z)`
(Definition 7). -/
def solSet (f g : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | f z ≥ᶜ g z}

@[simp, grind =]
theorem mem_solSet_iff (z : ℂ) (f g : ℂ → ℂ) : z ∈ solSet f g ↔ (f z ≥ᶜ g z) :=
  Iff.rfl

/-- Characterization of `halfPlane A` as the solution set of `z ≥ᶜ A` (Definition 8). -/
theorem halfPlane_eq_solSet (A : ℂ) : halfPlane A = solSet id (fun _ ↦ A) := by
  ext z
  simp only [mem_halfPlane_iff, mem_solSet_iff, id_eq]

/-! ### Problem 1: Linear Inequality with One Unknown -/

/-- Solution of the single linear complex inequality `A * z - B ≥ᶜ 0`, where
`A = r * exp (i * θ)` with `r > 0` (Section 4, Problem 1). -/
theorem solSet_linear {r : ℝ} (hr : 0 < r) (θ : ℝ) {A : ℂ}
    (hA : A = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (B : ℂ) :
    solSet (fun z ↦ A * z - B) (fun _ ↦ 0) =
      rotSet (-θ) (halfPlane (B / (r : ℂ))) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [mem_solSet_iff, cge_iff_cle, ← mul_exp_mem_iff_mem_rotSet_neg, mem_halfPlane_iff]
  rw [cle_add_iff_right 0 (A * z - B) B, zero_add, sub_add_cancel, hA]
  have hmul :
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z =
        (r : ℂ) * (z * Complex.exp ((θ : ℂ) * Complex.I)) := by
    ring
  have hBr : B = (r : ℂ) * (B / (r : ℂ)) := by
    field_simp [hrc]
  rw [hmul]
  conv_lhs => rw [hBr]
  rw [← cle_iff_smul_cle_of_pos hr (B / (r : ℂ)) (z * Complex.exp ((θ : ℂ) * Complex.I))]

/-! ### Problem 2: System of Two Linear Inequalities with One Unknown -/

/-- Solution of the system of two linear complex inequalities `A * z - B ≥ᶜ 0` and
`C * z - D ≥ᶜ 0`, where `A = r * exp (i * θ)` and `C = u * exp (i * φ)` with `r, u > 0`
(Section 4, Problem 2, correcting the second half-plane constant from `B / u` to `D / u`). -/
theorem solSet_linear_system {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (θ φ : ℝ) {A C : ℂ}
    (hA : A = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (hC : C = (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) (B D : ℂ) :
    solSet (fun z ↦ A * z - B) (fun _ ↦ 0) ∩ solSet (fun z ↦ C * z - D) (fun _ ↦ 0) =
      rotSet (-θ) (halfPlane (B / (r : ℂ))) ∩ rotSet (-φ) (halfPlane (D / (u : ℂ))) := by
  rw [solSet_linear hr θ hA B, solSet_linear hu φ hC D]

/-- Counterexample to the misprinted solution `[e^{-iθ} 𝒟(B/r)] ∩ [e^{-iφ} 𝒟(B/u)]` in
Section 4, Problem 2 of the source paper: taking `A = 1`, `B = 0`, `C = 1`, `D = 1`
(`r = u = 1`, `θ = φ = 0`), `z = 0` belongs to that intersection but fails
`C * z - D ≥ᶜ 0`. -/
theorem problem2_source_counterexample :
    ∃ (r u : ℝ) (θ φ : ℝ) (A B C D z : ℂ),
      0 < r ∧ 0 < u ∧
      A = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∧
      C = (u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
      z ∈ rotSet (-θ) (halfPlane (B / (r : ℂ))) ∩ rotSet (-φ) (halfPlane (B / (u : ℂ))) ∧
      z ∉ solSet (fun w ↦ A * w - B) (fun _ ↦ 0) ∩ solSet (fun w ↦ C * w - D) (fun _ ↦ 0) := by
  refine ⟨1, 1, 0, 0, 1, 0, 1, 1, 0, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp [cle_def]

/-! ### Problem 3: Linear Fractional Inequality -/

/-- Solution of the linear fractional inequality `(A * z + B) / (z + C) ≥ᶜ D` away from the
pole `z = -C`, where `B - A * C = r * exp (i * θ)` with `r > 0` (Section 4, Problem 3). -/
theorem solSet_linear_fractional (A B C D : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hdet : B - A * C = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    solSet (fun z ↦ (A * z + B) / (z + C)) (fun _ ↦ D) \ {-C} =
      transSet (rotSet θ (invSet (halfPlane ((D - A) / (r : ℂ))))) (-C) \ {-C} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_solSet_iff, cge_iff_cle,
    mem_transSet_iff, mem_rotSet_iff_mul_neg, ← inv_mem_iff_mem_invSet, mem_halfPlane_iff]
  rw [and_comm, and_comm (b := z ≠ -C)]
  refine and_congr_right fun hz ↦ ?_
  have hzC : z + C ≠ 0 := by
    intro hzero
    exact hz (eq_neg_of_add_eq_zero_left hzero)
  have hfrac : (A * z + B) / (z + C) = A + (B - A * C) / (z + C) := by
    field_simp [hzC]
    ring
  rw [hfrac, cle_add_iff_left D (A + (B - A * C) / (z + C)) (-A)]
  have h1 : -A + D = D - A := by ring
  have h2 : -A + (A + (B - A * C) / (z + C)) = (B - A * C) / (z + C) := by ring
  have hexp_inv :
      (B - A * C) / (z + C) =
        (r : ℂ) * ((1 : ℂ) / ((z + C) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))) := by
    rw [hdet]
    have hexp_prod :
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have harg : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [harg, Complex.exp_zero]
    have hexp_ne : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hzC, hexp_ne]
    rw [mul_comm Complex.I, hexp_prod]
  rw [h1, h2, hexp_inv]
  conv_lhs => rw [← mul_div_cancel₀ (D - A) hrc]
  rw [← cle_iff_smul_cle_of_pos hr ((D - A) / (r : ℂ))
      ((1 : ℂ) / ((z + C) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)))]
  constructor
  · intro hle
    refine ⟨z + C, hle, ?_⟩
    ring
  · rintro ⟨w, hw, hweq⟩
    have hwz : w = z + C := by
      linear_combination hweq
    rwa [← hwz]

/-! ### Problem 4: Quadratic Complex Inequality -/

/-- Solution of the quadratic complex inequality `A * z ^ 2 + B * z + C ≥ᶜ 0`, where
`A = r * exp (i * θ)` with `r > 0` (Section 4, Problem 4). -/
theorem solSet_quadratic (A B C : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hA : A = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    solSet (fun z ↦ A * z ^ 2 + B * z + C) (fun _ ↦ 0) =
      transSet
        (rotSet (-θ / 2)
          (sqrtSet (halfPlane ((B ^ 2 - 4 * A * C) / (4 * (r : ℂ) * A)))))
        (-B / (2 * A)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hA0 : A ≠ 0 := by
    rw [hA]
    exact mul_ne_zero hrc (Complex.exp_ne_zero _)
  ext z
  simp only [mem_solSet_iff, cge_iff_cle, mem_transSet_iff]
  have hcomp :
      A * z ^ 2 + B * z + C =
        A * (z + B / (2 * A)) ^ 2 - (B ^ 2 - 4 * A * C) / (4 * A) := by
    field_simp [hA0]
    ring
  rw [hcomp, cle_add_iff_right 0 _ ((B ^ 2 - 4 * A * C) / (4 * A)), zero_add, sub_add_cancel]
  have hexp_sq :
      (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmul :
      A * (z + B / (2 * A)) ^ 2 =
        (r : ℂ) * ((z + B / (2 * A)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
    calc
      A * (z + B / (2 * A)) ^ 2 =
          (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (z + B / (2 * A)) ^ 2) := by
        rw [hA]
        ring
      _ = (r : ℂ) * ((z + B / (2 * A)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
        rw [← hexp_sq]
        ring
  have hdisc :
      (B ^ 2 - 4 * A * C) / (4 * A) =
        (r : ℂ) * ((B ^ 2 - 4 * A * C) / (4 * (r : ℂ) * A)) := by
    field_simp [hrc, hA0]
  have hneg_half : -(-θ / 2) = θ / 2 := by ring
  rw [hmul, hdisc, ← cle_iff_smul_cle_of_pos hr]
  constructor
  · intro hle
    refine ⟨z + B / (2 * A), ?_, by ring⟩
    rw [mem_rotSet_iff_mul_neg, hneg_half, ← sq_mem_iff_mem_sqrtSet, mem_halfPlane_iff,
      cge_iff_cle]
    exact hle
  · rintro ⟨w, hw, hweq⟩
    rw [mem_rotSet_iff_mul_neg, hneg_half, ← sq_mem_iff_mem_sqrtSet, mem_halfPlane_iff,
      cge_iff_cle] at hw
    have hwz : w = z + B / (2 * A) := by
      linear_combination hweq
    rwa [← hwz]

end Papers.arxiv_1003_4906

end
