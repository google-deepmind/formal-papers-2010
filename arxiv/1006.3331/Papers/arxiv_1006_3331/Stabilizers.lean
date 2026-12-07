module

public import Papers.arxiv_1006_3331.Defs

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Group Relations, Prism Vertices, and Side-Pairing Identities

This module proves the defining group relations of the Heisenberg stabilizer generators
$R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}$ for $d \in \{2, 7, 11\}$ in `IsomHeisenberg`, defines
the six explicit vertices of each fundamental triangular prism $\mathbf{\Sigma}_2,
\mathbf{\Sigma}_7, \mathbf{\Sigma}_{11}$ together with their convex-hull characterizations and
side-pairing action identities, and establishes the planar fundamental triangle covering theorems
in $\mathbb{C}$.

## Main declarations

- **Defining stabilizer group relations (`d = 2`)**: `Papers.arxiv_1006_3331.r1Heis2_sq`,
  `Papers.arxiv_1006_3331.r2Heis2_sq`, `Papers.arxiv_1006_3331.r3Heis2_sq`,
  `Papers.arxiv_1006_3331.commute_T_2_R1_2`,
  `Papers.arxiv_1006_3331.commute_T_2_R2_2`,
  `Papers.arxiv_1006_3331.commute_T_2_R3_2`,
  `Papers.arxiv_1006_3331.tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_sq`,
  `Papers.arxiv_1006_3331.r1Heis2_mul_R3_2_mul_R2_2_sq`.
- **Defining stabilizer group relations (`d = 7`)**: `Papers.arxiv_1006_3331.r1Heis7_sq`,
  `Papers.arxiv_1006_3331.r3Heis7_sq`,
  `Papers.arxiv_1006_3331.r2Heis7_sq_eq_T_7`,
  `Papers.arxiv_1006_3331.commute_T_7_R1_7`,
  `Papers.arxiv_1006_3331.commute_T_7_R2_7`,
  `Papers.arxiv_1006_3331.commute_T_7_R3_7`,
  `Papers.arxiv_1006_3331.r1Heis7_mul_R3_7_mul_R2_7_sq`.
- **Defining stabilizer group relations (`d = 11`)**:
  `Papers.arxiv_1006_3331.r1Heis11_sq`,
  `Papers.arxiv_1006_3331.r2Heis11_sq_eq_T_11`,
  `Papers.arxiv_1006_3331.r3Heis11_sq_eq_T_11`,
  `Papers.arxiv_1006_3331.commute_T_11_R1_11`,
  `Papers.arxiv_1006_3331.commute_T_11_R2_11`,
  `Papers.arxiv_1006_3331.commute_T_11_R3_11`,
  `Papers.arxiv_1006_3331.r1Heis11_mul_R3_11_mul_R2_11_sq_eq_T_11`.
- **Prism vertices, convex-hull characterizations, and planar covering**:
  `Papers.arxiv_1006_3331.prismSigma2_eq_convexHull_six`,
  `Papers.arxiv_1006_3331.prismSigma7_eq_convexHull_six`,
  `Papers.arxiv_1006_3331.prismSigma11_eq_convexHull_six`,
  `Papers.arxiv_1006_3331.exists_planar2_smul_mem_planarTriangle2`,
  `Papers.arxiv_1006_3331.exists_planar7_smul_mem_planarTriangle7`,
  `Papers.arxiv_1006_3331.exists_planar11_smul_mem_planarTriangle11`.

## Source correspondence

- Section 3 (`arXiv:1006.3331v2`, `generators-version.tex`,
  lines 336–558): defining relations of $(\Gamma_2)_\infty$, $(\Gamma_7)_\infty$, and
  $(\Gamma_{11})_\infty$, prism vertices and side-pairing involutions/screw rotations, and planar
  triangle tessellations.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate

/-! ### 1. Group Multiplication Helpers on `IsomHeisenberg` -/

section Helpers

private lemma isomHeisenberg_one_eq : IsomHeisenberg.mk 1 1 = 1 :=
  Subtype.ext <| by
    change PU21.mk (isomHeisMat 1 1) = 1
    rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]

private lemma isomHeisenberg_negCircle_mul_negCircle (ζ₁ ζ₂ : ℂ) (t₁ t₂ : ℝ) :
    IsomHeisenberg.mk negCircle ⟨ζ₁, t₁⟩ * IsomHeisenberg.mk negCircle ⟨ζ₂, t₂⟩ =
      IsomHeisenberg.mk 1 ⟨ζ₁ - ζ₂, t₁ + t₂ + 2 * (star ζ₁ * ζ₂).im⟩ := by
  rw [IsomHeisenberg_mul, negCircle_sq]
  congr 1
  apply Heisenberg.ext
  · simp [sub_eq_add_neg]
  · simp only [Heisenberg.t_mul, coe_negCircle, neg_one_mul, star_neg, mul_neg, Complex.neg_im,
      Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma isomHeisenberg_negCircle_sq (ζ : ℂ) (t : ℝ) :
    (IsomHeisenberg.mk negCircle ⟨ζ, t⟩) ^ 2 = IsomHeisenberg.mk 1 ⟨0, 2 * t⟩ := by
  rw [sq, isomHeisenberg_negCircle_mul_negCircle, sub_self]
  congr 2
  have him : (star ζ * ζ).im = 0 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    exact Complex.ofReal_im _
  rw [him]; ring

private lemma isomHeisenberg_negCircle_involution (ζ : ℂ) :
    (IsomHeisenberg.mk negCircle ⟨ζ, 0⟩) ^ 2 = 1 := by
  rw [isomHeisenberg_negCircle_sq, mul_zero]; exact isomHeisenberg_one_eq

private lemma commute_vert_mk (L : ℝ) (u : Circle) (p : Heisenberg) :
    Commute (IsomHeisenberg.mk 1 ⟨0, L⟩) (IsomHeisenberg.mk u p) := by
  change IsomHeisenberg.mk 1 ⟨0, L⟩ * IsomHeisenberg.mk u p =
    IsomHeisenberg.mk u p * IsomHeisenberg.mk 1 ⟨0, L⟩
  rw [IsomHeisenberg_mul, IsomHeisenberg_mul, one_mul, mul_one]
  congr 1
  apply Heisenberg.ext (by simp)
  simp [Heisenberg.t_mul, add_comm]

private lemma isomHeisenberg_vert_mul (L₁ L₂ : ℝ) :
    IsomHeisenberg.mk 1 ⟨0, L₁⟩ * IsomHeisenberg.mk 1 ⟨0, L₂⟩ =
      IsomHeisenberg.mk 1 ⟨0, L₁ + L₂⟩ := by
  rw [IsomHeisenberg_mul, one_mul]; congr 1; apply Heisenberg.ext (by simp); simp [Heisenberg.t_mul]

end Helpers

/-! ### 2. Defining Stabilizer Group Relations for `d = 2` -/

section Relations2

/-- Order-$2$ relation $(R_1^{(2)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r1Heis2_sq : r1Heis2 ^ 2 = 1 := by
  rw [r1Heis2_def]; exact isomHeisenberg_negCircle_involution 0

/-- Order-$2$ relation $(R_2^{(2)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r2Heis2_sq : r2Heis2 ^ 2 = 1 := by
  rw [r2Heis2_def]; exact isomHeisenberg_negCircle_involution 2

/-- Order-$2$ relation $(R_3^{(2)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r3Heis2_sq : r3Heis2 ^ 2 = 1 := by
  rw [r3Heis2_def]; exact isomHeisenberg_negCircle_involution _

/-- Centrality relation $[T^{(2)}, R_1^{(2)}] = 1$ expressed as `Commute tHeis2 r1Heis2`. -/
theorem commute_T_2_R1_2 : Commute tHeis2 r1Heis2 := by
  rw [tHeis2_def, r1Heis2_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(2)}, R_2^{(2)}] = 1$ expressed as `Commute tHeis2 r2Heis2`. -/
theorem commute_T_2_R2_2 : Commute tHeis2 r2Heis2 := by
  rw [tHeis2_def, r2Heis2_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(2)}, R_3^{(2)}] = 1$ expressed as `Commute tHeis2 r3Heis2`. -/
theorem commute_T_2_R3_2 : Commute tHeis2 r3Heis2 := by
  rw [tHeis2_def, r3Heis2_def]; exact commute_vert_mk _ _ _

/-- Explicit Heisenberg coordinates of $T^{(2)2} R_1^{(2)} R_3^{(2)} R_2^{(2)}$. -/
theorem tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_eq :
    tHeis2 ^ 2 * r1Heis2 * r3Heis2 * r2Heis2 =
      IsomHeisenberg.mk negCircle ⟨2 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩ := by
  have hT2 : tHeis2 ^ 2 = IsomHeisenberg.mk 1 ⟨0, 4 * Real.sqrt 2⟩ := by
    rw [tHeis2_def, sq, isomHeisenberg_vert_mul]; congr 2; ring
  have hR13 : r1Heis2 * r3Heis2 =
      IsomHeisenberg.mk 1 ⟨-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩ := by
    rw [r1Heis2_def, r3Heis2_def, isomHeisenberg_negCircle_mul_negCircle]; simp
  rw [mul_assoc (tHeis2 ^ 2), hR13, hT2, IsomHeisenberg_mul, one_mul, r2Heis2_def,
    IsomHeisenberg_mul, one_mul]
  congr 1
  apply Heisenberg.ext (by simp [sub_eq_add_neg, add_comm])
  simp [Heisenberg.t_mul]; ring

/-- Presentation relation $((T^{(2)})^2 R_1^{(2)} R_3^{(2)} R_2^{(2)})^2 = 1$ for $d = 2$. -/
theorem tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_sq :
    (tHeis2 ^ 2 * r1Heis2 * r3Heis2 * r2Heis2) ^ 2 = 1 := by
  rw [tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_eq]; exact isomHeisenberg_negCircle_involution _

/-- Equivalent presentation relation $(R_1^{(2)} R_3^{(2)} R_2^{(2)})^2 = (T^{(2)})^{-4}$. -/
theorem r1Heis2_mul_R3_2_mul_R2_2_sq :
    (r1Heis2 * r3Heis2 * r2Heis2) ^ 2 = tHeis2 ^ (-4 : ℤ) := by
  have hcomm : Commute (tHeis2 ^ 2) (r1Heis2 * r3Heis2 * r2Heis2) :=
    ((commute_T_2_R1_2.mul_right commute_T_2_R3_2).mul_right commute_T_2_R2_2).pow_left 2
  have hpow : (tHeis2 ^ 2) ^ 2 * (r1Heis2 * r3Heis2 * r2Heis2) ^ 2 = 1 := by
    rw [← hcomm.mul_pow, ← mul_assoc, ← mul_assoc, tHeis2_sq_mul_R1_2_mul_R3_2_mul_R2_2_sq]
  have h4 : (tHeis2 ^ 2) ^ 2 = tHeis2 ^ (4 : ℤ) := by group
  rw [h4] at hpow
  exact eq_inv_of_mul_eq_one_right hpow |>.trans (zpow_neg tHeis2 4).symm

end Relations2

/-! ### 3. Defining Stabilizer Group Relations for `d = 7` -/

section Relations7

/-- Order-$2$ relation $(R_1^{(7)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r1Heis7_sq : r1Heis7 ^ 2 = 1 := by
  rw [r1Heis7_def]; exact isomHeisenberg_negCircle_involution 0

/-- Order-$2$ relation $(R_3^{(7)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r3Heis7_sq : r3Heis7 ^ 2 = 1 := by
  rw [r3Heis7_def]; exact isomHeisenberg_negCircle_involution omega7

/-- Screw-square relation $(R_2^{(7)})^2 = T^{(7)}$ in `IsomHeisenberg`. -/
theorem r2Heis7_sq_eq_T_7 : r2Heis7 ^ 2 = tHeis7 := by
  rw [r2Heis7_def, isomHeisenberg_negCircle_sq, tHeis7_def]

/-- Centrality relation $[T^{(7)}, R_1^{(7)}] = 1$ expressed as `Commute tHeis7 r1Heis7`. -/
theorem commute_T_7_R1_7 : Commute tHeis7 r1Heis7 := by
  rw [tHeis7_def, r1Heis7_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(7)}, R_2^{(7)}] = 1$ expressed as `Commute tHeis7 r2Heis7`. -/
theorem commute_T_7_R2_7 : Commute tHeis7 r2Heis7 := by
  rw [tHeis7_def, r2Heis7_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(7)}, R_3^{(7)}] = 1$ expressed as `Commute tHeis7 r3Heis7`. -/
theorem commute_T_7_R3_7 : Commute tHeis7 r3Heis7 := by
  rw [tHeis7_def, r3Heis7_def]; exact commute_vert_mk _ _ _

/-- Explicit Heisenberg coordinates of $R_1^{(7)} R_3^{(7)} R_2^{(7)}$. -/
theorem r1Heis7_mul_R3_7_mul_R2_7_eq :
    r1Heis7 * r3Heis7 * r2Heis7 = IsomHeisenberg.mk negCircle ⟨1 - omega7, 0⟩ := by
  have h13 : r1Heis7 * r3Heis7 = IsomHeisenberg.mk 1 ⟨-omega7, 0⟩ := by
    rw [r1Heis7_def, r3Heis7_def, isomHeisenberg_negCircle_mul_negCircle]; simp
  rw [h13, r2Heis7_def, IsomHeisenberg_mul, one_mul]
  congr 1
  apply Heisenberg.ext (by simp [sub_eq_add_neg, add_comm])
  simp [Heisenberg.t_mul]; ring

/-- Presentation relation $(R_1^{(7)} R_3^{(7)} R_2^{(7)})^2 = 1$ for $d = 7$. -/
theorem r1Heis7_mul_R3_7_mul_R2_7_sq : (r1Heis7 * r3Heis7 * r2Heis7) ^ 2 = 1 := by
  rw [r1Heis7_mul_R3_7_mul_R2_7_eq]; exact isomHeisenberg_negCircle_involution (1 - omega7)

end Relations7

/-! ### 4. Defining Stabilizer Group Relations for `d = 11` -/

section Relations11

/-- Order-$2$ relation $(R_1^{(11)})^2 = 1$ in `IsomHeisenberg`. -/
@[simp] theorem r1Heis11_sq : r1Heis11 ^ 2 = 1 := by
  rw [r1Heis11_def]; exact isomHeisenberg_negCircle_involution 0

/-- Screw-square relation $(R_2^{(11)})^2 = T^{(11)}$ in `IsomHeisenberg`. -/
theorem r2Heis11_sq_eq_T_11 : r2Heis11 ^ 2 = tHeis11 := by
  rw [r2Heis11_def, isomHeisenberg_negCircle_sq, tHeis11_def]

/-- Screw-square relation $(R_3^{(11)})^2 = T^{(11)}$ in `IsomHeisenberg`. -/
theorem r3Heis11_sq_eq_T_11 : r3Heis11 ^ 2 = tHeis11 := by
  rw [r3Heis11_def, isomHeisenberg_negCircle_sq, tHeis11_def]

/-- Centrality relation $[T^{(11)}, R_1^{(11)}] = 1$ expressed as `Commute tHeis11 r1Heis11`. -/
theorem commute_T_11_R1_11 : Commute tHeis11 r1Heis11 := by
  rw [tHeis11_def, r1Heis11_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(11)}, R_2^{(11)}] = 1$ expressed as `Commute tHeis11 r2Heis11`. -/
theorem commute_T_11_R2_11 : Commute tHeis11 r2Heis11 := by
  rw [tHeis11_def, r2Heis11_def]; exact commute_vert_mk _ _ _

/-- Centrality relation $[T^{(11)}, R_3^{(11)}] = 1$ expressed as `Commute tHeis11 r3Heis11`. -/
theorem commute_T_11_R3_11 : Commute tHeis11 r3Heis11 := by
  rw [tHeis11_def, r3Heis11_def]; exact commute_vert_mk _ _ _

/-- Explicit Heisenberg coordinates of $R_1^{(11)} R_3^{(11)} R_2^{(11)}$. -/
theorem r1Heis11_mul_R3_11_mul_R2_11_eq :
    r1Heis11 * r3Heis11 * r2Heis11 = IsomHeisenberg.mk negCircle ⟨1 - omega11, Real.sqrt 11⟩ := by
  have h13 : r1Heis11 * r3Heis11 = IsomHeisenberg.mk 1 ⟨-omega11, Real.sqrt 11⟩ := by
    rw [r1Heis11_def, r3Heis11_def, isomHeisenberg_negCircle_mul_negCircle]; simp
  rw [h13, r2Heis11_def, IsomHeisenberg_mul, one_mul]
  congr 1
  apply Heisenberg.ext (by simp [sub_eq_add_neg, add_comm])
  simp [Heisenberg.t_mul]; ring

/-- Presentation relation $(R_1^{(11)} R_3^{(11)} R_2^{(11)})^2 = T^{(11)}$ for $d = 11$. -/
theorem r1Heis11_mul_R3_11_mul_R2_11_sq_eq_T_11 :
    (r1Heis11 * r3Heis11 * r2Heis11) ^ 2 = tHeis11 := by
  rw [r1Heis11_mul_R3_11_mul_R2_11_eq, isomHeisenberg_negCircle_sq, tHeis11_def]

end Relations11

/-! ### 5. Prism Vertices, Side-Pairing Actions, and Planar Triangle Covering -/

section PrismVerticesAndPlanarCover

/-- Lower vertex $v_1^- = (1 - \frac{i\sqrt{2}}{2}, -\sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v1Minus2 : Heisenberg :=
  ⟨1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2⟩
/-- Lower vertex $v_2^- = (1 + \frac{i\sqrt{2}}{2}, -\sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v2Minus2 : Heisenberg :=
  ⟨1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2⟩
/-- Lower vertex $v_3^- = (-1 + \frac{i\sqrt{2}}{2}, -\sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v3Minus2 : Heisenberg :=
  ⟨-1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2⟩
/-- Upper vertex $v_1^+ = (1 - \frac{i\sqrt{2}}{2}, \sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v1Plus2 : Heisenberg :=
  ⟨1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, Real.sqrt 2⟩
/-- Upper vertex $v_2^+ = (1 + \frac{i\sqrt{2}}{2}, \sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v2Plus2 : Heisenberg :=
  ⟨1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, Real.sqrt 2⟩
/-- Upper vertex $v_3^+ = (-1 + \frac{i\sqrt{2}}{2}, \sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def v3Plus2 : Heisenberg :=
  ⟨-1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, Real.sqrt 2⟩

/-- Lower vertex $v_1^- = (\frac{1 - i\sqrt{7}}{4}, -\sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v1Minus7 : Heisenberg := ⟨(1 - Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7⟩
/-- Lower vertex $v_2^- = (\frac{3 + i\sqrt{7}}{4}, -\sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v2Minus7 : Heisenberg := ⟨(3 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7⟩
/-- Lower vertex $v_4^- = (\frac{-1 + i\sqrt{7}}{4}, -\sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v4Minus7 : Heisenberg := ⟨(-1 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7⟩
/-- Upper vertex $v_1^+ = (\frac{1 - i\sqrt{7}}{4}, \sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v1Plus7 : Heisenberg := ⟨(1 - Complex.I * (Real.sqrt 7 : ℂ)) / 4, Real.sqrt 7⟩
/-- Upper vertex $v_2^+ = (\frac{3 + i\sqrt{7}}{4}, \sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v2Plus7 : Heisenberg := ⟨(3 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, Real.sqrt 7⟩
/-- Upper vertex $v_4^+ = (\frac{-1 + i\sqrt{7}}{4}, \sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def v4Plus7 : Heisenberg := ⟨(-1 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, Real.sqrt 7⟩

/-- Lower vertex $v_1^- = (\frac{1 - i\sqrt{11}}{4}, -\sqrt{11})$ of $\mathbf{\Sigma}_{11}$. -/
noncomputable def v1Minus11 : Heisenberg :=
  ⟨(1 - Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11⟩
/-- Lower vertex $v_2^- = (\frac{3 + i\sqrt{11}}{4}, -\frac{\sqrt{11}}{2})$ of
$\mathbf{\Sigma}_{11}$. -/
noncomputable def v2Minus11 : Heisenberg :=
  ⟨(3 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11 / 2⟩
/-- Lower vertex $v_3^- = (\frac{-1 + i\sqrt{11}}{4}, 0)$ of $\mathbf{\Sigma}_{11}$. -/
noncomputable def v3Minus11 : Heisenberg := ⟨(-1 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, 0⟩
/-- Upper vertex $v_1^+ = (\frac{1 - i\sqrt{11}}{4}, \sqrt{11})$ of $\mathbf{\Sigma}_{11}$. -/
noncomputable def v1Plus11 : Heisenberg := ⟨(1 - Complex.I * (Real.sqrt 11 : ℂ)) / 4, Real.sqrt 11⟩
/-- Upper vertex $v_2^+ = (\frac{3 + i\sqrt{11}}{4}, \frac{3\sqrt{11}}{2})$ of
$\mathbf{\Sigma}_{11}$. -/
noncomputable def v2Plus11 : Heisenberg :=
  ⟨(3 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, 3 * Real.sqrt 11 / 2⟩
/-- Upper vertex $v_3^+ = (\frac{-1 + i\sqrt{11}}{4}, 2\sqrt{11})$ of $\mathbf{\Sigma}_{11}$. -/
noncomputable def v3Plus11 : Heisenberg :=
  ⟨(-1 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, 2 * Real.sqrt 11⟩

private lemma prism_eq_convexHull_six_of_top {b₀ b₁ b₂ δ : ℂ × ℝ}
    {l₀ l₁ l₂ u₀ u₁ u₂ : Heisenberg}
    (hb₀ : b₀ = (l₀.zeta, l₀.t)) (hb₁ : b₁ = (l₁.zeta, l₁.t)) (hb₂ : b₂ = (l₂.zeta, l₂.t))
    (hu₀ : (l₀.zeta, l₀.t) + δ = (u₀.zeta, u₀.t))
    (hu₁ : (l₁.zeta, l₁.t) + δ = (u₁.zeta, u₁.t))
    (hu₂ : (l₂.zeta, l₂.t) + δ = (u₂.zeta, u₂.t)) :
    Convex.verticalPrismSet b₀ b₁ b₂ δ = convexHull ℝ
      {(l₀.zeta, l₀.t), (l₁.zeta, l₁.t), (l₂.zeta, l₂.t),
       (u₀.zeta, u₀.t), (u₁.zeta, u₁.t), (u₂.zeta, u₂.t)} := by
  rw [Convex.verticalPrismSet_eq_convexHull_six, hb₀, hb₁, hb₂, hu₀, hu₁, hu₂]

/-- Characterization of $\mathbf{\Sigma}_2$ as the convex hull of its six Heisenberg vertices. -/
theorem prismSigma2_eq_convexHull_six :
    Convex.verticalPrismSet prismBase2A prismBase2B prismBase2C prismDelta2 = convexHull ℝ
      {(v1Minus2.zeta, v1Minus2.t), (v2Minus2.zeta, v2Minus2.t), (v3Minus2.zeta, v3Minus2.t),
       (v1Plus2.zeta, v1Plus2.t), (v2Plus2.zeta, v2Plus2.t), (v3Plus2.zeta, v3Plus2.t)} :=
  prism_eq_convexHull_six_of_top prismBase2A_def prismBase2B_def prismBase2C_def
    (Prod.ext (by rw [prismDelta2_def]; simp [v1Minus2, v1Plus2])
      (by rw [prismDelta2_def]; simp [v1Minus2, v1Plus2]; ring))
    (Prod.ext (by rw [prismDelta2_def]; simp [v2Minus2, v2Plus2])
      (by rw [prismDelta2_def]; simp [v2Minus2, v2Plus2]; ring))
    (Prod.ext (by rw [prismDelta2_def]; simp [v3Minus2, v3Plus2])
      (by rw [prismDelta2_def]; simp [v3Minus2, v3Plus2]; ring))

/-- Characterization of $\mathbf{\Sigma}_7$ as the convex hull of its six Heisenberg vertices. -/
theorem prismSigma7_eq_convexHull_six :
    Convex.verticalPrismSet prismBase7A prismBase7B prismBase7C prismDelta7 = convexHull ℝ
      {(v1Minus7.zeta, v1Minus7.t), (v2Minus7.zeta, v2Minus7.t), (v4Minus7.zeta, v4Minus7.t),
       (v1Plus7.zeta, v1Plus7.t), (v2Plus7.zeta, v2Plus7.t), (v4Plus7.zeta, v4Plus7.t)} :=
  prism_eq_convexHull_six_of_top prismBase7A_def prismBase7B_def prismBase7C_def
    (Prod.ext (by rw [prismDelta7_def]; simp [v1Minus7, v1Plus7])
      (by rw [prismDelta7_def]; simp [v1Minus7, v1Plus7]; ring))
    (Prod.ext (by rw [prismDelta7_def]; simp [v2Minus7, v2Plus7])
      (by rw [prismDelta7_def]; simp [v2Minus7, v2Plus7]; ring))
    (Prod.ext (by rw [prismDelta7_def]; simp [v4Minus7, v4Plus7])
      (by rw [prismDelta7_def]; simp [v4Minus7, v4Plus7]; ring))

/-- Characterization of $\mathbf{\Sigma}_{11}$ as the convex hull of its six Heisenberg vertices. -/
theorem prismSigma11_eq_convexHull_six :
    Convex.verticalPrismSet prismBase11A prismBase11B prismBase11C prismDelta11 = convexHull ℝ
      {(v1Minus11.zeta, v1Minus11.t), (v2Minus11.zeta, v2Minus11.t),
       (v3Minus11.zeta, v3Minus11.t), (v1Plus11.zeta, v1Plus11.t),
       (v2Plus11.zeta, v2Plus11.t), (v3Plus11.zeta, v3Plus11.t)} :=
  prism_eq_convexHull_six_of_top prismBase11A_def prismBase11B_def prismBase11C_def
    (Prod.ext (by rw [prismDelta11_def]; simp [v1Minus11, v1Plus11])
      (by rw [prismDelta11_def]; simp [v1Minus11, v1Plus11]; ring))
    (Prod.ext (by rw [prismDelta11_def]; simp [v2Minus11, v2Plus11])
      (by rw [prismDelta11_def]; simp [v2Minus11, v2Plus11]; ring))
    (Prod.ext (by rw [prismDelta11_def]; simp [v3Minus11, v3Plus11])
      (by rw [prismDelta11_def]; simp [v3Minus11, v3Plus11]))

private lemma mem_prismSigma_of_eq {S : Set Heisenberg} {p : Heisenberg} {V : Set (ℂ × ℝ)}
    (hS : p ∈ S ↔ (p.zeta, p.t) ∈ V) {A : Set (ℂ × ℝ)} (hV : V = convexHull ℝ A)
    (hp : (p.zeta, p.t) ∈ A) : p ∈ S := hS.mpr (hV ▸ subset_convexHull ℝ A hp)

/-- `v1Minus2` belongs to `prismSigma2`. -/
theorem v1Minus2_mem_prismSigma2 : v1Minus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)
/-- `v2Minus2` belongs to `prismSigma2`. -/
theorem v2Minus2_mem_prismSigma2 : v2Minus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)
/-- `v3Minus2` belongs to `prismSigma2`. -/
theorem v3Minus2_mem_prismSigma2 : v3Minus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)
/-- `v1Plus2` belongs to `prismSigma2`. -/
theorem v1Plus2_mem_prismSigma2 : v1Plus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)
/-- `v2Plus2` belongs to `prismSigma2`. -/
theorem v2Plus2_mem_prismSigma2 : v2Plus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)
/-- `v3Plus2` belongs to `prismSigma2`. -/
theorem v3Plus2_mem_prismSigma2 : v3Plus2 ∈ prismSigma2 :=
  mem_prismSigma_of_eq mem_prismSigma2_iff prismSigma2_eq_convexHull_six (by simp)

/-- `v1Minus7` belongs to `prismSigma7`. -/
theorem v1Minus7_mem_prismSigma7 : v1Minus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)
/-- `v2Minus7` belongs to `prismSigma7`. -/
theorem v2Minus7_mem_prismSigma7 : v2Minus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)
/-- `v4Minus7` belongs to `prismSigma7`. -/
theorem v4Minus7_mem_prismSigma7 : v4Minus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)
/-- `v1Plus7` belongs to `prismSigma7`. -/
theorem v1Plus7_mem_prismSigma7 : v1Plus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)
/-- `v2Plus7` belongs to `prismSigma7`. -/
theorem v2Plus7_mem_prismSigma7 : v2Plus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)
/-- `v4Plus7` belongs to `prismSigma7`. -/
theorem v4Plus7_mem_prismSigma7 : v4Plus7 ∈ prismSigma7 :=
  mem_prismSigma_of_eq mem_prismSigma7_iff prismSigma7_eq_convexHull_six (by simp)

/-- `v1Minus11` belongs to `prismSigma11`. -/
theorem v1Minus11_mem_prismSigma11 : v1Minus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)
/-- `v2Minus11` belongs to `prismSigma11`. -/
theorem v2Minus11_mem_prismSigma11 : v2Minus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)
/-- `v3Minus11` belongs to `prismSigma11`. -/
theorem v3Minus11_mem_prismSigma11 : v3Minus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)
/-- `v1Plus11` belongs to `prismSigma11`. -/
theorem v1Plus11_mem_prismSigma11 : v1Plus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)
/-- `v2Plus11` belongs to `prismSigma11`. -/
theorem v2Plus11_mem_prismSigma11 : v2Plus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)
/-- `v3Plus11` belongs to `prismSigma11`. -/
theorem v3Plus11_mem_prismSigma11 : v3Plus11 ∈ prismSigma11 :=
  mem_prismSigma_of_eq mem_prismSigma11_iff prismSigma11_eq_convexHull_six (by simp)

/-- Vertical translation $T^{(2)}$ maps $v_1^-$ to $v_1^+$ on $\mathbf{\Sigma}_2$. -/
theorem tHeis2_smul_v1Minus2 : tHeis2 • v1Minus2 = v1Plus2 := by
  rw [tHeis2_smul]; refine Heisenberg.ext rfl ?_; simp [v1Minus2, v1Plus2]; ring
/-- Vertical translation $T^{(2)}$ maps $v_2^-$ to $v_2^+$ on $\mathbf{\Sigma}_2$. -/
theorem tHeis2_smul_v2Minus2 : tHeis2 • v2Minus2 = v2Plus2 := by
  rw [tHeis2_smul]; refine Heisenberg.ext rfl ?_; simp [v2Minus2, v2Plus2]; ring
/-- Vertical translation $T^{(2)}$ maps $v_3^-$ to $v_3^+$ on $\mathbf{\Sigma}_2$. -/
theorem tHeis2_smul_v3Minus2 : tHeis2 • v3Minus2 = v3Plus2 := by
  rw [tHeis2_smul]; refine Heisenberg.ext rfl ?_; simp [v3Minus2, v3Plus2]; ring

/-- Side-pairing involution $R_1^{(2)}$ exchanges $v_1^-$ and $v_3^-$ on $\mathbf{\Sigma}_2$. -/
theorem r1Heis2_smul_v1Minus2 : r1Heis2 • v1Minus2 = v3Minus2 := by
  rw [r1Heis2_smul]; refine Heisenberg.ext ?_ rfl; simp only [v1Minus2, v3Minus2]; ring
/-- Side-pairing involution $R_1^{(2)}$ exchanges $v_1^+$ and $v_3^+$ on $\mathbf{\Sigma}_2$. -/
theorem r1Heis2_smul_v1Plus2 : r1Heis2 • v1Plus2 = v3Plus2 := by
  rw [r1Heis2_smul]; refine Heisenberg.ext ?_ rfl; simp only [v1Plus2, v3Plus2]; ring

/-- Side-pairing involution $R_2^{(2)}$ maps $v_2^-$ to $v_1^+$ on $\mathbf{\Sigma}_2$. -/
theorem r2Heis2_smul_v2Minus2 : r2Heis2 • v2Minus2 = v1Plus2 := by
  rw [r2Heis2_smul]; apply Heisenberg.ext
  · simp only [v2Minus2, v1Plus2]; ring
  · dsimp only [v2Minus2, v1Plus2]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]; simp; ring

/-- Side-pairing involution $R_3^{(2)}$ maps $v_2^+$ to $v_3^-$ on $\mathbf{\Sigma}_2$. -/
theorem r3Heis2_smul_v2Plus2 : r3Heis2 • v2Plus2 = v3Minus2 := by
  rw [r3Heis2_smul]; apply Heisenberg.ext
  · simp only [v2Plus2, v3Minus2]; ring
  · dsimp only [v2Plus2, v3Minus2]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]; simp; ring

/-- Vertical translation $T^{(7)}$ maps $v_1^-$ to $v_1^+$ on $\mathbf{\Sigma}_7$. -/
theorem tHeis7_smul_v1Minus7 : tHeis7 • v1Minus7 = v1Plus7 := by
  rw [tHeis7_smul]; refine Heisenberg.ext rfl ?_; simp [v1Minus7, v1Plus7]; ring
/-- Vertical translation $T^{(7)}$ maps $v_2^-$ to $v_2^+$ on $\mathbf{\Sigma}_7$. -/
theorem tHeis7_smul_v2Minus7 : tHeis7 • v2Minus7 = v2Plus7 := by
  rw [tHeis7_smul]; refine Heisenberg.ext rfl ?_; simp [v2Minus7, v2Plus7]; ring
/-- Vertical translation $T^{(7)}$ maps $v_4^-$ to $v_4^+$ on $\mathbf{\Sigma}_7$. -/
theorem tHeis7_smul_v4Minus7 : tHeis7 • v4Minus7 = v4Plus7 := by
  rw [tHeis7_smul]; refine Heisenberg.ext rfl ?_; simp [v4Minus7, v4Plus7]; ring

/-- Side-pairing involution $R_1^{(7)}$ exchanges $v_1^-$ and $v_4^-$ on $\mathbf{\Sigma}_7$. -/
theorem r1Heis7_smul_v1Minus7 : r1Heis7 • v1Minus7 = v4Minus7 := by
  rw [r1Heis7_smul]; refine Heisenberg.ext ?_ rfl; simp only [v1Minus7, v4Minus7]; ring
/-- Side-pairing involution $R_1^{(7)}$ exchanges $v_1^+$ and $v_4^+$ on $\mathbf{\Sigma}_7$. -/
theorem r1Heis7_smul_v1Plus7 : r1Heis7 • v1Plus7 = v4Plus7 := by
  rw [r1Heis7_smul]; refine Heisenberg.ext ?_ rfl; simp only [v1Plus7, v4Plus7]; ring

/-- Vertical translation $T^{(11)}$ maps $v_1^-$ to $v_1^+$ on $\mathbf{\Sigma}_{11}$. -/
theorem tHeis11_smul_v1Minus11 : tHeis11 • v1Minus11 = v1Plus11 := by
  rw [tHeis11_smul]; refine Heisenberg.ext rfl ?_; simp [v1Minus11, v1Plus11]; ring
/-- Vertical translation $T^{(11)}$ maps $v_2^-$ to $v_2^+$ on $\mathbf{\Sigma}_{11}$. -/
theorem tHeis11_smul_v2Minus11 : tHeis11 • v2Minus11 = v2Plus11 := by
  rw [tHeis11_smul]; refine Heisenberg.ext rfl ?_; simp [v2Minus11, v2Plus11]; ring
/-- Vertical translation $T^{(11)}$ maps $v_3^-$ to $v_3^+$ on $\mathbf{\Sigma}_{11}$. -/
theorem tHeis11_smul_v3Minus11 : tHeis11 • v3Minus11 = v3Plus11 := by
  rw [tHeis11_smul]; refine Heisenberg.ext rfl ?_; simp [v3Minus11, v3Plus11]

/-- Order-$2$ rotation $R_1^{(11)}$ maps $v_1^-$ to
$(T^{(11)})^{-1}(w_3) = \bigl(\frac{-1 + i\sqrt{11}}{4}, -\sqrt{11}\bigr)$ on
$\mathbf{\Sigma}_{11}$. -/
theorem r1Heis11_smul_v1Minus11 : r1Heis11 • v1Minus11 = ⟨v3Minus11.zeta, -Real.sqrt 11⟩ := by
  rw [r1Heis11_smul]; refine Heisenberg.ext ?_ rfl; simp only [v1Minus11, v3Minus11]; ring

private lemma planar_smul_mem_convexHull_of_verticalPrism {b₀ b₁ b₂ δ : ℂ × ℝ}
    (hδ : δ.1 = 0) {q : Heisenberg} (hq : (q.zeta, q.t) ∈ Convex.verticalPrismSet b₀ b₁ b₂ δ) :
    q.zeta ∈ convexHull ℝ {b₀.1, b₁.1, b₂.1} := by
  rw [Convex.mem_verticalPrismSet_iff] at hq
  obtain ⟨α₀, α₁, α₂, s, h0, h1, h2, hsum, _, _, hp⟩ := hq
  have hz : q.zeta = α₀ • b₀.1 + α₁ • b₁.1 + α₂ • b₂.1 := by
    have hfst := congrArg Prod.fst hp; simpa [hδ] using hfst
  rw [hz]
  have hconv : Convex ℝ (convexHull ℝ {b₀.1, b₁.1, b₂.1}) := convex_convexHull ℝ _
  have hb₀ : b₀.1 ∈ convexHull ℝ {b₀.1, b₁.1, b₂.1} := subset_convexHull ℝ _ (by simp)
  have hb₁ : b₁.1 ∈ convexHull ℝ {b₀.1, b₁.1, b₂.1} := subset_convexHull ℝ _ (by simp)
  have hb₂ : b₂.1 ∈ convexHull ℝ {b₀.1, b₁.1, b₂.1} := subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with h01 | h01
  · have ha0 : α₀ = 0 := by linarith
    have ha1 : α₁ = 0 := by linarith
    have ha2 : α₂ = 1 := by linarith
    simpa [ha0, ha1, ha2] using hb₂
  · have hcomb01 : (α₀ / (α₀ + α₁)) • b₀.1 + (α₁ / (α₀ + α₁)) • b₁.1 ∈
        convexHull ℝ {b₀.1, b₁.1, b₂.1} :=
      hconv hb₀ hb₁ (div_nonneg h0 h01.le) (div_nonneg h1 h01.le)
        (by rw [← add_div, div_self h01.ne'])
    have hfinal := hconv hcomb01 hb₂ h01.le h2 (by linarith)
    have hrewrite :
        (α₀ + α₁) • ((α₀ / (α₀ + α₁)) • b₀.1 + (α₁ / (α₀ + α₁)) • b₁.1) + α₂ • b₂.1 =
          α₀ • b₀.1 + α₁ • b₁.1 + α₂ • b₂.1 := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01.ne', mul_div_cancel₀ _ h01.ne']
    rwa [hrewrite] at hfinal

private lemma piStar_mem_closure_planar {R1 R2 R3 T : IsomHeisenberg} {r1 r2 r3 : IsomC}
    (h1 : piStar R1 = r1) (h2 : piStar R2 = r2) (h3 : piStar R3 = r3) (hT : piStar T = 1)
    {S : IsomHeisenberg} (hS : S ∈ Subgroup.closure {R1, R2, R3, T}) :
    piStar S ∈ Subgroup.closure {r1, r2, r3} := by
  refine Subgroup.closure_induction ?_ (by simp)
    (fun _ _ _ _ ih1 ih2 ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2)
    (fun _ _ ih ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ih) hS
  rintro x (rfl | rfl | rfl | rfl)
  · rw [h1]; exact Subgroup.subset_closure (by simp)
  · rw [h2]; exact Subgroup.subset_closure (by simp)
  · rw [h3]; exact Subgroup.subset_closure (by simp)
  · rw [hT]; exact Subgroup.one_mem _

/-- Every point of $\mathbb{C}$ is moved into `planarTriangle2` by the planar group generated by
`{r1Planar2, r2Planar2, r3Planar2}`. -/
theorem exists_planar2_smul_mem_planarTriangle2 (z : ℂ) :
    ∃ g ∈ Subgroup.closure {r1Planar2, r2Planar2, r3Planar2}, g • z ∈ planarTriangle2 := by
  obtain ⟨S, hS, hmem⟩ := exists_smul_mem_prismSigma2 ⟨z, 0⟩
  refine ⟨piStar S, piStar_mem_closure_planar piStar_R1_2 piStar_R2_2 piStar_R3_2 piStar_T_2 hS, ?_⟩
  have hmem' := mem_prismSigma2_iff.mp hmem
  rw [prismBase2A_def, prismBase2B_def, prismBase2C_def, prismDelta2_def] at hmem'
  rw [← smul_zeta_eq_piStar S ⟨z, 0⟩, planarTriangle2_def]
  exact planar_smul_mem_convexHull_of_verticalPrism rfl hmem'

/-- Every point of $\mathbb{C}$ is moved into `planarTriangle7` by the planar group generated by
`{r1Planar7, r2Planar7, r3Planar7}`. -/
theorem exists_planar7_smul_mem_planarTriangle7 (z : ℂ) :
    ∃ g ∈ Subgroup.closure {r1Planar7, r2Planar7, r3Planar7}, g • z ∈ planarTriangle7 := by
  obtain ⟨S, hS, hmem⟩ := exists_smul_mem_prismSigma7 ⟨z, 0⟩
  refine ⟨piStar S, piStar_mem_closure_planar piStar_R1_7 piStar_R2_7 piStar_R3_7 piStar_T_7 hS, ?_⟩
  have hmem' := mem_prismSigma7_iff.mp hmem
  rw [prismBase7A_def, prismBase7B_def, prismBase7C_def, prismDelta7_def] at hmem'
  rw [← smul_zeta_eq_piStar S ⟨z, 0⟩, planarTriangle7_def]
  exact planar_smul_mem_convexHull_of_verticalPrism rfl hmem'

/-- Every point of $\mathbb{C}$ is moved into `planarTriangle11` by the planar group generated by
`{r1Planar11, r2Planar11, r3Planar11}`. -/
theorem exists_planar11_smul_mem_planarTriangle11 (z : ℂ) :
    ∃ g ∈ Subgroup.closure {r1Planar11, r2Planar11, r3Planar11}, g • z ∈ planarTriangle11 := by
  obtain ⟨S, hS, hmem⟩ := exists_smul_mem_prismSigma11 ⟨z, 0⟩
  refine ⟨piStar S,
    piStar_mem_closure_planar piStar_R1_11 piStar_R2_11 piStar_R3_11 piStar_T_11 hS, ?_⟩
  have hmem' := mem_prismSigma11_iff.mp hmem
  rw [prismBase11A_def, prismBase11B_def, prismBase11C_def, prismDelta11_def] at hmem'
  rw [← smul_zeta_eq_piStar S ⟨z, 0⟩, planarTriangle11_def]
  exact planar_smul_mem_convexHull_of_verticalPrism rfl hmem'

end PrismVerticesAndPlanarCover

end Papers.arxiv_1006_3331
