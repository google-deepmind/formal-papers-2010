module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Isometries
public import PaperLib.Geometry.Convex.TetrahedralCover

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Generators and Fundamental Prisms for Euclidean Picard Modular Groups

This module formalizes the quadratic integer generators $\omega_7$ and $\omega_{11}$, the planar
side-pairing involutions and planar fundamental triangles in $\mathbb{C}$, the explicit Heisenberg
stabilizer generators $R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}$ and their $U(2, 1)$ matrix lifts
for $d \in \{2, 7, 11\}$, and the fundamental triangular prisms
$\mathbf{\Sigma}_2, \mathbf{\Sigma}_7, \mathbf{\Sigma}_{11}$ in the Heisenberg group together with
proofs that the stabilizer subgroups translate every Heisenberg point into the corresponding prism.

## Main declarations

- **Quadratic algebraic constants**: `Papers.arxiv_1006_3331.omega7`,
  `Papers.arxiv_1006_3331.omega11`, `Papers.arxiv_1006_3331.star_omega7`,
  `Papers.arxiv_1006_3331.star_omega11`, `Papers.arxiv_1006_3331.norm_sq_omega7`,
  `Papers.arxiv_1006_3331.norm_sq_omega11`, `Papers.arxiv_1006_3331.omega7_sq`,
  `Papers.arxiv_1006_3331.omega11_sq`.
- **Planar side-pairing rotations and triangles**: `Papers.arxiv_1006_3331.negCircle`,
  `Papers.arxiv_1006_3331.r1Planar2`, `Papers.arxiv_1006_3331.r2Planar2`,
  `Papers.arxiv_1006_3331.r3Planar2`, `Papers.arxiv_1006_3331.r1Planar7`,
  `Papers.arxiv_1006_3331.r2Planar7`, `Papers.arxiv_1006_3331.r3Planar7`,
  `Papers.arxiv_1006_3331.r1Planar11`, `Papers.arxiv_1006_3331.r2Planar11`,
  `Papers.arxiv_1006_3331.r3Planar11`, `Papers.arxiv_1006_3331.planarTriangle2`,
  `Papers.arxiv_1006_3331.planarTriangle7`, `Papers.arxiv_1006_3331.planarTriangle11`.
- **Heisenberg stabilizer generators and matrix lifts**:
  `Papers.arxiv_1006_3331.r1Heis2`, `Papers.arxiv_1006_3331.r2Heis2`,
  `Papers.arxiv_1006_3331.r3Heis2`, `Papers.arxiv_1006_3331.tHeis2`,
  `Papers.arxiv_1006_3331.r1Heis7`, `Papers.arxiv_1006_3331.r2Heis7`,
  `Papers.arxiv_1006_3331.r3Heis7`, `Papers.arxiv_1006_3331.tHeis7`,
  `Papers.arxiv_1006_3331.r1Heis11`, `Papers.arxiv_1006_3331.r2Heis11`,
  `Papers.arxiv_1006_3331.r3Heis11`, `Papers.arxiv_1006_3331.tHeis11`, and their `U21`
  lifts `r1Heis2Mat`, `r2Heis2Mat`, `r3Heis2Mat`, `tHeis2Mat`, `r1Heis7Mat`, `r2Heis7Mat`,
  `r3Heis7Mat`, `tHeis7Mat`, `r1Heis11Mat`, `r2Heis11Mat`, `r3Heis11Mat`, `tHeis11Mat`.
- **Fundamental prisms and Heisenberg covering**:
  `Papers.arxiv_1006_3331.prismSigma2`, `Papers.arxiv_1006_3331.prismSigma7`,
  `Papers.arxiv_1006_3331.prismSigma11`, `Papers.arxiv_1006_3331.stabGenSubgroup2`,
  `Papers.arxiv_1006_3331.stabGenSubgroup7`, `Papers.arxiv_1006_3331.stabGenSubgroup11`,
  `Papers.arxiv_1006_3331.exists_smul_mem_prismSigma2`,
  `Papers.arxiv_1006_3331.exists_smul_mem_prismSigma7`,
  `Papers.arxiv_1006_3331.exists_smul_mem_prismSigma11`.

## Source correspondence

- Section 3 (`arXiv:1006.3331v1`, `generators-version.tex`,
  lines 279–575): planar side-pairing generators and fundamental triangles in $\mathbb{C}$,
  stabilizer generators, matrix representations, Heisenberg coordinate actions, and fundamental
  prisms $\mathbf{\Sigma}_2, \mathbf{\Sigma}_7, \mathbf{\Sigma}_{11}$.

## Formalization Notes

- In `generators-version.tex` (lines 340–343), prose states that $r_2^{(2)}(\zeta) = -\zeta + 2$
  fixes $1/2$; its fixed point is $1$, matching Figure 3.1(a) and the prism caption (line 411).
  Formalized as `r2Planar2_smul_inv_two_ne : r2Planar2 • (2⁻¹ : ℂ) ≠ 2⁻¹` and
  `r2Planar2_smul_one : r2Planar2 • (1 : ℂ) = 1`.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate Matrix

/-! ### 1. Algebraic Constants `ω₇` and `ω₁₁` -/

section OmegaConstants

/-- Generator $\omega_7 = \frac{1 + i\sqrt{7}}{2}$ of $\mathcal{O}_7$. -/
noncomputable def omega7 : ℂ := (1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 2
/-- Generator $\omega_{11} = \frac{1 + i\sqrt{11}}{2}$ of $\mathcal{O}_{11}$. -/
noncomputable def omega11 : ℂ := (1 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 2

theorem omega7_def : omega7 = (1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 2 := rfl
theorem omega11_def : omega11 = (1 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 2 := rfl

private lemma one_add_I_mul_ofReal_div_two_re (x : ℝ) :
    ((1 + Complex.I * (x : ℂ)) / 2).re = 1 / 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp

private lemma one_add_I_mul_ofReal_div_two_im (x : ℝ) :
    ((1 + Complex.I * (x : ℂ)) / 2).im = x / 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; simp

private lemma star_one_add_I_mul_ofReal_div_two (x : ℝ) :
    star ((1 + Complex.I * (x : ℂ)) / 2) = (1 - Complex.I * (x : ℂ)) / 2 := by
  apply Complex.ext <;> (rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]; simp)

@[simp, grind =] theorem omega7_re : omega7.re = 1 / 2 :=
  one_add_I_mul_ofReal_div_two_re (Real.sqrt 7)
@[simp, grind =] theorem omega7_im : omega7.im = Real.sqrt 7 / 2 :=
  one_add_I_mul_ofReal_div_two_im (Real.sqrt 7)
@[simp, grind =] theorem omega11_re : omega11.re = 1 / 2 :=
  one_add_I_mul_ofReal_div_two_re (Real.sqrt 11)
@[simp, grind =] theorem omega11_im : omega11.im = Real.sqrt 11 / 2 :=
  one_add_I_mul_ofReal_div_two_im (Real.sqrt 11)

/-- Complex conjugate $\overline{\omega}_7 = \frac{1 - i\sqrt{7}}{2}$. -/
theorem star_omega7 : star omega7 = (1 - Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 2 :=
  star_one_add_I_mul_ofReal_div_two (Real.sqrt 7)
/-- Complex conjugate $\overline{\omega}_{11} = \frac{1 - i\sqrt{11}}{2}$. -/
theorem star_omega11 : star omega11 = (1 - Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 2 :=
  star_one_add_I_mul_ofReal_div_two (Real.sqrt 11)

/-- Squared Euclidean norm $\|\omega_7\|^2 = 2$. -/
theorem norm_sq_omega7 : ‖omega7‖ ^ 2 = 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, omega7_re, omega7_im]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
/-- Squared Euclidean norm $\|\omega_{11}\|^2 = 3$. -/
theorem norm_sq_omega11 : ‖omega11‖ ^ 2 = 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply, omega11_re, omega11_im]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 11 by norm_num)]

/-- Minimal polynomial relation $\omega_7^2 = \omega_7 - 2$. -/
theorem omega7_sq : omega7 ^ 2 = omega7 - 2 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, omega7_re, omega7_im]
    norm_num; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
  · simp only [sq, Complex.mul_im, Complex.sub_im, omega7_re, omega7_im]; norm_num; ring

/-- Minimal polynomial relation $\omega_{11}^2 = \omega_{11} - 3$. -/
theorem omega11_sq : omega11 ^ 2 = omega11 - 3 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, omega11_re, omega11_im]
    norm_num; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 11 by norm_num)]
  · simp only [sq, Complex.mul_im, Complex.sub_im, omega11_re, omega11_im]; norm_num; ring

end OmegaConstants

/-! ### 2. Planar Side-Pairing Rotations and Planar Fundamental Triangles -/

section PlanarIsometriesAndTriangles

/-- The order-$2$ element $-1 \in S^1$ representing planar rotation through angle $\pi$. -/
def negCircle : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
theorem negCircle_def : negCircle = ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩ := rfl
@[simp, grind =] theorem coe_negCircle : ((negCircle : Circle) : ℂ) = -1 := rfl
/-- `negCircle` has order $2$ under multiplication: $(-1) \cdot (-1) = 1$ in `Circle`. -/
@[simp, grind =] theorem negCircle_sq : negCircle * negCircle = 1 := by ext; simp
@[simp] theorem negCircle_pow_two : negCircle ^ 2 = 1 := by rw [sq, negCircle_sq]
@[simp] theorem negCircle_inv : negCircle⁻¹ = negCircle := inv_eq_of_mul_eq_one_right negCircle_sq

private lemma isomC_ext {A B : IsomC}
    (h00 : A.1.val 0 0 = B.1.val 0 0) (h01 : A.1.val 0 1 = B.1.val 0 1) : A = B := by
  have hA := mem_IsomC_iff.mp A.2; have hB := mem_IsomC_iff.mp B.2
  apply Subtype.ext; apply Units.ext; ext i j; fin_cases i <;> fin_cases j
  exacts [h00, h01, hA.1.trans hB.1.symm, hA.2.1.trans hB.2.1.symm]

private lemma isomC_mk_one : IsomC.mk 1 0 = 1 := isomC_ext (by simp) (by simp)

private lemma isomC_mk_mul (u₁ u₂ : Circle) (ζ₁ ζ₂ : ℂ) :
    IsomC.mk u₁ ζ₁ * IsomC.mk u₂ ζ₂ = IsomC.mk (u₁ * u₂) ((u₁ : ℂ) * ζ₂ + ζ₁) := by
  have h2 := mem_IsomC_iff.mp (IsomC.mk u₂ ζ₂).2
  refine isomC_ext ?_ ?_
  · change ((IsomC.mk u₁ ζ₁).1.val * (IsomC.mk u₂ ζ₂).1.val) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, h2.1]
  · change ((IsomC.mk u₁ ζ₁).1.val * (IsomC.mk u₂ ζ₂).1.val) 0 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, h2.2.1]

private lemma isomC_mk_negCircle_sq (ζ : ℂ) : (IsomC.mk negCircle ζ) ^ 2 = 1 := by
  rw [sq, isomC_mk_mul, negCircle_sq, coe_negCircle, neg_one_mul, neg_add_cancel, isomC_mk_one]

private lemma isomC_trans_zpow (ζ : ℂ) (m : ℤ) :
    (IsomC.mk 1 ζ) ^ m = IsomC.mk 1 ((m : ℂ) * ζ) := by
  let φ : Multiplicative ℤ →* IsomC :=
    { toFun := fun k ↦ IsomC.mk 1 (((k.toAdd : ℤ) : ℂ) * ζ)
      map_one' := by change IsomC.mk 1 (((0 : ℤ) : ℂ) * ζ) = 1; simpa using isomC_mk_one
      map_mul' := fun a b ↦ by
        rw [isomC_mk_mul, mul_one, Circle.coe_one, one_mul]
        change IsomC.mk 1 (((a.toAdd + b.toAdd : ℤ) : ℂ) * ζ) = _
        rw [Int.cast_add, add_mul, add_comm] }
  have h1 : φ (Multiplicative.ofAdd (1 : ℤ)) = IsomC.mk 1 ζ := by simp [φ]
  have hm : φ (Multiplicative.ofAdd m) = IsomC.mk 1 ((m : ℂ) * ζ) := rfl
  rw [← h1, ← hm, ← φ.map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

private lemma isomC_rot_zpow (u : Circle) (j : ℤ) :
    (IsomC.mk u 0) ^ j = IsomC.mk (u ^ j) 0 := by
  let ψ : Circle →* IsomC := ⟨⟨fun v ↦ IsomC.mk v 0, isomC_mk_one⟩,
    fun _ _ ↦ by rw [isomC_mk_mul, mul_zero, add_zero]⟩
  exact (ψ.map_zpow u j).symm

/-- Planar $\pi$-rotation $r_1^{(2)}(\zeta) = -\zeta$ for $d = 2$. -/
noncomputable def r1Planar2 : IsomC := IsomC.mk negCircle 0
/-- Planar $\pi$-rotation $r_2^{(2)}(\zeta) = -\zeta + 2$ for $d = 2$. -/
noncomputable def r2Planar2 : IsomC := IsomC.mk negCircle 2
/-- Planar $\pi$-rotation $r_3^{(2)}(\zeta) = -\zeta + i\sqrt{2}$ for $d = 2$. -/
noncomputable def r3Planar2 : IsomC :=
  IsomC.mk negCircle (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
/-- Planar $\pi$-rotation $r_1^{(7)}(\zeta) = -\zeta$ for $d = 7$. -/
noncomputable def r1Planar7 : IsomC := IsomC.mk negCircle 0
/-- Planar $\pi$-rotation $r_2^{(7)}(\zeta) = -\zeta + 1$ for $d = 7$. -/
noncomputable def r2Planar7 : IsomC := IsomC.mk negCircle 1
/-- Planar $\pi$-rotation $r_3^{(7)}(\zeta) = -\zeta + \omega_7$ for $d = 7$. -/
noncomputable def r3Planar7 : IsomC := IsomC.mk negCircle omega7
/-- Planar $\pi$-rotation $r_1^{(11)}(\zeta) = -\zeta$ for $d = 11$. -/
noncomputable def r1Planar11 : IsomC := IsomC.mk negCircle 0
/-- Planar $\pi$-rotation $r_2^{(11)}(\zeta) = -\zeta + 1$ for $d = 11$. -/
noncomputable def r2Planar11 : IsomC := IsomC.mk negCircle 1
/-- Planar $\pi$-rotation $r_3^{(11)}(\zeta) = -\zeta + \omega_{11}$ for $d = 11$. -/
noncomputable def r3Planar11 : IsomC := IsomC.mk negCircle omega11

theorem r1Planar2_def : r1Planar2 = IsomC.mk negCircle 0 := rfl
theorem r2Planar2_def : r2Planar2 = IsomC.mk negCircle 2 := rfl
theorem r3Planar2_def :
    r3Planar2 = IsomC.mk negCircle (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) := rfl
theorem r1Planar7_def : r1Planar7 = IsomC.mk negCircle 0 := rfl
theorem r2Planar7_def : r2Planar7 = IsomC.mk negCircle 1 := rfl
theorem r3Planar7_def : r3Planar7 = IsomC.mk negCircle omega7 := rfl
theorem r1Planar11_def : r1Planar11 = IsomC.mk negCircle 0 := rfl
theorem r2Planar11_def : r2Planar11 = IsomC.mk negCircle 1 := rfl
theorem r3Planar11_def : r3Planar11 = IsomC.mk negCircle omega11 := rfl

@[simp, grind =] theorem r1Planar2_smul (z : ℂ) : r1Planar2 • z = -z := by simp [r1Planar2_def]
@[simp, grind =] theorem r2Planar2_smul (z : ℂ) : r2Planar2 • z = -z + 2 := by simp [r2Planar2_def]
@[simp, grind =] theorem r3Planar2_smul (z : ℂ) :
    r3Planar2 • z = -z + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) := by simp [r3Planar2_def]
@[simp, grind =] theorem r1Planar7_smul (z : ℂ) : r1Planar7 • z = -z := by simp [r1Planar7_def]
@[simp, grind =] theorem r2Planar7_smul (z : ℂ) : r2Planar7 • z = -z + 1 := by simp [r2Planar7_def]
@[simp, grind =] theorem r3Planar7_smul (z : ℂ) : r3Planar7 • z = -z + omega7 := by
  simp [r3Planar7_def]
@[simp, grind =] theorem r1Planar11_smul (z : ℂ) : r1Planar11 • z = -z := by simp [r1Planar11_def]
@[simp, grind =] theorem r2Planar11_smul (z : ℂ) : r2Planar11 • z = -z + 1 := by
  simp [r2Planar11_def]
@[simp, grind =] theorem r3Planar11_smul (z : ℂ) : r3Planar11 • z = -z + omega11 := by
  simp [r3Planar11_def]

/-- Order-$2$ relation $(r_1^{(2)})^2 = 1$. -/
@[simp] theorem r1Planar2_sq : r1Planar2 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_2^{(2)})^2 = 1$. -/
@[simp] theorem r2Planar2_sq : r2Planar2 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_3^{(2)})^2 = 1$. -/
@[simp] theorem r3Planar2_sq : r3Planar2 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_1^{(7)})^2 = 1$. -/
@[simp] theorem r1Planar7_sq : r1Planar7 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_2^{(7)})^2 = 1$. -/
@[simp] theorem r2Planar7_sq : r2Planar7 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_3^{(7)})^2 = 1$. -/
@[simp] theorem r3Planar7_sq : r3Planar7 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_1^{(11)})^2 = 1$. -/
@[simp] theorem r1Planar11_sq : r1Planar11 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_2^{(11)})^2 = 1$. -/
@[simp] theorem r2Planar11_sq : r2Planar11 ^ 2 = 1 := isomC_mk_negCircle_sq _
/-- Order-$2$ relation $(r_3^{(11)})^2 = 1$. -/
@[simp] theorem r3Planar11_sq : r3Planar11 ^ 2 = 1 := isomC_mk_negCircle_sq _

/-- `r1Planar2` fixes $0 \in \mathbb{C}$. -/
theorem r1Planar2_smul_zero : r1Planar2 • (0 : ℂ) = 0 := by simp
/-- `r2Planar2` fixes $1 \in \mathbb{C}$. -/
theorem r2Planar2_smul_one : r2Planar2 • (1 : ℂ) = 1 := by rw [r2Planar2_smul]; ring
/-- `r2Planar2` does not fix $\frac{1}{2} \in \mathbb{C}$ ($r_2^{(2)}(1/2) = 3/2 \ne 1/2$). -/
theorem r2Planar2_smul_inv_two_ne : r2Planar2 • (2⁻¹ : ℂ) ≠ 2⁻¹ := by
  rw [r2Planar2_smul]; norm_num
/-- `r3Planar2` fixes $\frac{i\sqrt{2}}{2} \in \mathbb{C}$. -/
theorem r3Planar2_smul_fixed : r3Planar2 • (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2) =
    Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by rw [r3Planar2_smul]; ring
/-- `r1Planar7` fixes $0 \in \mathbb{C}$. -/
theorem r1Planar7_smul_zero : r1Planar7 • (0 : ℂ) = 0 := by simp
/-- `r2Planar7` fixes $\frac{1}{2} \in \mathbb{C}$. -/
theorem r2Planar7_smul_inv_two : r2Planar7 • (2⁻¹ : ℂ) = 2⁻¹ := by rw [r2Planar7_smul]; norm_num
/-- `r3Planar7` fixes $\frac{\omega_7}{2} = \frac{1 + i\sqrt{7}}{4} \in \mathbb{C}$. -/
theorem r3Planar7_smul_half_omega7 : r3Planar7 • (omega7 / 2) = omega7 / 2 := by
  rw [r3Planar7_smul]; ring
/-- `r1Planar11` fixes $0 \in \mathbb{C}$. -/
theorem r1Planar11_smul_zero : r1Planar11 • (0 : ℂ) = 0 := by simp
/-- `r2Planar11` fixes $\frac{1}{2} \in \mathbb{C}$. -/
theorem r2Planar11_smul_inv_two : r2Planar11 • (2⁻¹ : ℂ) = 2⁻¹ := by rw [r2Planar11_smul]; norm_num
/-- `r3Planar11` fixes $\frac{\omega_{11}}{2} = \frac{1 + i\sqrt{11}}{4} \in \mathbb{C}$. -/
theorem r3Planar11_smul_half_omega11 : r3Planar11 • (omega11 / 2) = omega11 / 2 := by
  rw [r3Planar11_smul]; ring

private lemma isomC_pair_factorization {r1 r2 r3 : IsomC} {a b : ℂ}
    (hr1 : r1 = IsomC.mk negCircle 0) (hr2 : r2 = IsomC.mk negCircle a)
    (hr3 : r3 = IsomC.mk negCircle b) (m n : ℤ) :
    (r2 * r1) ^ m * (r3 * r1) ^ n = IsomC.mk 1 ((m : ℂ) * a + (n : ℂ) * b) := by
  have h21 : r2 * r1 = IsomC.mk 1 a := by
    rw [hr2, hr1, isomC_mk_mul, negCircle_sq, mul_zero, zero_add]
  have h31 : r3 * r1 = IsomC.mk 1 b := by
    rw [hr3, hr1, isomC_mk_mul, negCircle_sq, mul_zero, zero_add]
  rw [h21, h31, isomC_trans_zpow, isomC_trans_zpow, isomC_mk_mul, mul_one, Circle.coe_one, one_mul,
    add_comm]

private lemma isomC_full_factorization {t r1 : IsomC} {z : ℂ}
    (ht : t = IsomC.mk 1 z) (hr1 : r1 = IsomC.mk negCircle 0) (j : ℤ) :
    t * r1 ^ j = IsomC.mk (negCircle ^ j) z := by
  rw [ht, hr1, isomC_rot_zpow, isomC_mk_mul, one_mul, Circle.coe_one, mul_zero, zero_add]

/-- Factorization of even-real-part lattice translations in $\mathbb{Z}[i\sqrt{2}]$. -/
theorem planar2_translation_factorization (m n : ℤ) :
    (r2Planar2 * r1Planar2) ^ m * (r3Planar2 * r1Planar2) ^ n =
      IsomC.mk 1 (2 * (m : ℂ) + (n : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) := by
  rw [isomC_pair_factorization r1Planar2_def r2Planar2_def r3Planar2_def, mul_comm (m : ℂ) 2]
/-- Full factorization of elements of $\Delta \le \mathrm{Isom}(\mathcal{O}_2)$. -/
theorem planar2_isom_factorization (m n j : ℤ) :
    (r2Planar2 * r1Planar2) ^ m * (r3Planar2 * r1Planar2) ^ n * r1Planar2 ^ j =
      IsomC.mk (negCircle ^ j) (2 * (m : ℂ) + (n : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) :=
  isomC_full_factorization (planar2_translation_factorization m n) r1Planar2_def j

/-- Factorization of $\mathcal{O}_7$ lattice translations via $r_1^{(7)}, r_2^{(7)}, r_3^{(7)}$. -/
theorem planar7_translation_factorization (m n : ℤ) :
    (r2Planar7 * r1Planar7) ^ m * (r3Planar7 * r1Planar7) ^ n =
      IsomC.mk 1 ((m : ℂ) + (n : ℂ) * omega7) := by
  simpa using isomC_pair_factorization r1Planar7_def r2Planar7_def r3Planar7_def m n
/-- Full factorization of elements of $\mathrm{Isom}(\mathcal{O}_7)$. -/
theorem planar7_isom_factorization (m n j : ℤ) :
    (r2Planar7 * r1Planar7) ^ m * (r3Planar7 * r1Planar7) ^ n * r1Planar7 ^ j =
      IsomC.mk (negCircle ^ j) ((m : ℂ) + (n : ℂ) * omega7) :=
  isomC_full_factorization (planar7_translation_factorization m n) r1Planar7_def j

/-- Factorization of $\mathcal{O}_{11}$ lattice translations via
$r_1^{(11)}, r_2^{(11)}, r_3^{(11)}$. -/
theorem planar11_translation_factorization (m n : ℤ) :
    (r2Planar11 * r1Planar11) ^ m * (r3Planar11 * r1Planar11) ^ n =
      IsomC.mk 1 ((m : ℂ) + (n : ℂ) * omega11) := by
  simpa using isomC_pair_factorization r1Planar11_def r2Planar11_def r3Planar11_def m n
/-- Full factorization of elements of $\mathrm{Isom}(\mathcal{O}_{11})$. -/
theorem planar11_isom_factorization (m n j : ℤ) :
    (r2Planar11 * r1Planar11) ^ m * (r3Planar11 * r1Planar11) ^ n * r1Planar11 ^ j =
      IsomC.mk (negCircle ^ j) ((m : ℂ) + (n : ℂ) * omega11) :=
  isomC_full_factorization (planar11_translation_factorization m n) r1Planar11_def j

/-- Planar fundamental triangle in $\mathbb{C}$ for $\Delta = \pi_*((\Gamma_2)_\infty)$. -/
noncomputable def planarTriangle2 : Set ℂ := convexHull ℝ
  {1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, 1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2,
   -1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2}

/-- Planar fundamental triangle in $\mathbb{C}$ for $\mathrm{Isom}(\mathcal{O}_7)$. -/
noncomputable def planarTriangle7 : Set ℂ := convexHull ℝ
  {(1 - Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4, (3 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4,
   (-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4}

/-- Planar fundamental triangle in $\mathbb{C}$ for $\mathrm{Isom}(\mathcal{O}_{11})$. -/
noncomputable def planarTriangle11 : Set ℂ := convexHull ℝ
  {(1 - Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4, (3 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4,
   (-1 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4}

theorem planarTriangle2_def : planarTriangle2 = convexHull ℝ
    {1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, 1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2,
     -1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2} := rfl
theorem planarTriangle7_def : planarTriangle7 = convexHull ℝ
    {(1 - Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4, (3 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4,
     (-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4} := rfl
theorem planarTriangle11_def : planarTriangle11 = convexHull ℝ
    {(1 - Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4, (3 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4,
     (-1 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4} := rfl

end PlanarIsometriesAndTriangles

/-! ### 3. Explicit Heisenberg Stabilizer Generators and `U(2, 1)` Matrix Lifts -/

section StabilizerGenerators

/-- Heisenberg rotation $R_1^{(2)}(\zeta, t) = (-\zeta, t)$ for $d = 2$. -/
noncomputable def r1Heis2 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨0, 0⟩
/-- Heisenberg rotation $R_2^{(2)}(\zeta, t) = (-\zeta + 2, t + 4\,\mathrm{Im}\,\zeta)$ for
$d = 2$. -/
noncomputable def r2Heis2 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨2, 0⟩
/-- Heisenberg rotation $R_3^{(2)}(\zeta, t) = (-\zeta + i\sqrt{2}, t - 2\sqrt{2}\,\mathrm{Re}\,
\zeta)$ for $d = 2$. -/
noncomputable def r3Heis2 : IsomHeisenberg :=
  IsomHeisenberg.mk negCircle ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩
/-- Vertical Heisenberg translation $T^{(2)}(\zeta, t) = (\zeta, t + 2\sqrt{2})$ for $d = 2$. -/
noncomputable def tHeis2 : IsomHeisenberg := IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 2⟩
/-- Heisenberg rotation $R_1^{(7)}(\zeta, t) = (-\zeta, t)$ for $d = 7$. -/
noncomputable def r1Heis7 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨0, 0⟩
/-- Screw Heisenberg rotation $R_2^{(7)}(\zeta, t) = (-\zeta + 1, t + 2\,\mathrm{Im}\,\zeta +
\sqrt{7})$ for $d = 7$. -/
noncomputable def r2Heis7 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨1, Real.sqrt 7⟩
/-- Heisenberg rotation $R_3^{(7)}(\zeta, t) = (-\zeta + \omega_7, t + 2\,\mathrm{Im}(\overline{
\omega}_7 \zeta))$ for $d = 7$. -/
noncomputable def r3Heis7 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨omega7, 0⟩
/-- Vertical Heisenberg translation $T^{(7)}(\zeta, t) = (\zeta, t + 2\sqrt{7})$ for $d = 7$. -/
noncomputable def tHeis7 : IsomHeisenberg := IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 7⟩
/-- Heisenberg rotation $R_1^{(11)}(\zeta, t) = (-\zeta, t)$ for $d = 11$. -/
noncomputable def r1Heis11 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨0, 0⟩
/-- Screw Heisenberg rotation $R_2^{(11)}(\zeta, t) = (-\zeta + 1, t + 2\,\mathrm{Im}\,\zeta +
\sqrt{11})$ for $d = 11$. -/
noncomputable def r2Heis11 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨1, Real.sqrt 11⟩
/-- Screw Heisenberg rotation $R_3^{(11)}(\zeta, t) = (-\zeta + \omega_{11}, t +
2\,\mathrm{Im}(\overline{\omega}_{11}\zeta) + \sqrt{11})$ for $d = 11$. -/
noncomputable def r3Heis11 : IsomHeisenberg := IsomHeisenberg.mk negCircle ⟨omega11, Real.sqrt 11⟩
/-- Vertical Heisenberg translation $T^{(11)}(\zeta, t) = (\zeta, t + 2\sqrt{11})$ for $d = 11$. -/
noncomputable def tHeis11 : IsomHeisenberg := IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 11⟩

theorem r1Heis2_def : r1Heis2 = IsomHeisenberg.mk negCircle ⟨0, 0⟩ := rfl
theorem r2Heis2_def : r2Heis2 = IsomHeisenberg.mk negCircle ⟨2, 0⟩ := rfl
theorem r3Heis2_def :
    r3Heis2 = IsomHeisenberg.mk negCircle ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩ := rfl
theorem tHeis2_def : tHeis2 = IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 2⟩ := rfl
theorem r1Heis7_def : r1Heis7 = IsomHeisenberg.mk negCircle ⟨0, 0⟩ := rfl
theorem r2Heis7_def : r2Heis7 = IsomHeisenberg.mk negCircle ⟨1, Real.sqrt 7⟩ := rfl
theorem r3Heis7_def : r3Heis7 = IsomHeisenberg.mk negCircle ⟨omega7, 0⟩ := rfl
theorem tHeis7_def : tHeis7 = IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 7⟩ := rfl
theorem r1Heis11_def : r1Heis11 = IsomHeisenberg.mk negCircle ⟨0, 0⟩ := rfl
theorem r2Heis11_def : r2Heis11 = IsomHeisenberg.mk negCircle ⟨1, Real.sqrt 11⟩ := rfl
theorem r3Heis11_def : r3Heis11 = IsomHeisenberg.mk negCircle ⟨omega11, Real.sqrt 11⟩ := rfl
theorem tHeis11_def : tHeis11 = IsomHeisenberg.mk 1 ⟨0, 2 * Real.sqrt 11⟩ := rfl

/-- Canonical `U21` matrix lift of `r1Heis2`. -/
noncomputable def r1Heis2Mat : U21 := isomHeisMat negCircle ⟨0, 0⟩
/-- Canonical `U21` matrix lift of `r2Heis2`. -/
noncomputable def r2Heis2Mat : U21 := isomHeisMat negCircle ⟨2, 0⟩
/-- Canonical `U21` matrix lift of `r3Heis2`. -/
noncomputable def r3Heis2Mat : U21 :=
  isomHeisMat negCircle ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩
/-- Canonical `U21` matrix lift of `tHeis2`. -/
noncomputable def tHeis2Mat : U21 := isomHeisMat 1 ⟨0, 2 * Real.sqrt 2⟩
/-- Canonical `U21` matrix lift of `r1Heis7`. -/
noncomputable def r1Heis7Mat : U21 := isomHeisMat negCircle ⟨0, 0⟩
/-- Canonical `U21` matrix lift of `r2Heis7`. -/
noncomputable def r2Heis7Mat : U21 := isomHeisMat negCircle ⟨1, Real.sqrt 7⟩
/-- Canonical `U21` matrix lift of `r3Heis7`. -/
noncomputable def r3Heis7Mat : U21 := isomHeisMat negCircle ⟨omega7, 0⟩
/-- Canonical `U21` matrix lift of `tHeis7`. -/
noncomputable def tHeis7Mat : U21 := isomHeisMat 1 ⟨0, 2 * Real.sqrt 7⟩
/-- Canonical `U21` matrix lift of `r1Heis11`. -/
noncomputable def r1Heis11Mat : U21 := isomHeisMat negCircle ⟨0, 0⟩
/-- Canonical `U21` matrix lift of `r2Heis11`. -/
noncomputable def r2Heis11Mat : U21 := isomHeisMat negCircle ⟨1, Real.sqrt 11⟩
/-- Canonical `U21` matrix lift of `r3Heis11`. -/
noncomputable def r3Heis11Mat : U21 := isomHeisMat negCircle ⟨omega11, Real.sqrt 11⟩
/-- Canonical `U21` matrix lift of `tHeis11`. -/
noncomputable def tHeis11Mat : U21 := isomHeisMat 1 ⟨0, 2 * Real.sqrt 11⟩

theorem r1Heis2Mat_def : r1Heis2Mat = isomHeisMat negCircle ⟨0, 0⟩ := rfl
theorem r2Heis2Mat_def : r2Heis2Mat = isomHeisMat negCircle ⟨2, 0⟩ := rfl
theorem r3Heis2Mat_def :
    r3Heis2Mat = isomHeisMat negCircle ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 0⟩ := rfl
theorem tHeis2Mat_def : tHeis2Mat = isomHeisMat 1 ⟨0, 2 * Real.sqrt 2⟩ := rfl
theorem r1Heis7Mat_def : r1Heis7Mat = isomHeisMat negCircle ⟨0, 0⟩ := rfl
theorem r2Heis7Mat_def : r2Heis7Mat = isomHeisMat negCircle ⟨1, Real.sqrt 7⟩ := rfl
theorem r3Heis7Mat_def : r3Heis7Mat = isomHeisMat negCircle ⟨omega7, 0⟩ := rfl
theorem tHeis7Mat_def : tHeis7Mat = isomHeisMat 1 ⟨0, 2 * Real.sqrt 7⟩ := rfl
theorem r1Heis11Mat_def : r1Heis11Mat = isomHeisMat negCircle ⟨0, 0⟩ := rfl
theorem r2Heis11Mat_def : r2Heis11Mat = isomHeisMat negCircle ⟨1, Real.sqrt 11⟩ := rfl
theorem r3Heis11Mat_def : r3Heis11Mat = isomHeisMat negCircle ⟨omega11, Real.sqrt 11⟩ := rfl
theorem tHeis11Mat_def : tHeis11Mat = isomHeisMat 1 ⟨0, 2 * Real.sqrt 11⟩ := rfl

@[simp] theorem r1Heis2_coe : (r1Heis2 : PU21) = PU21.mk r1Heis2Mat := rfl
@[simp] theorem r2Heis2_coe : (r2Heis2 : PU21) = PU21.mk r2Heis2Mat := rfl
@[simp] theorem r3Heis2_coe : (r3Heis2 : PU21) = PU21.mk r3Heis2Mat := rfl
@[simp] theorem tHeis2_coe : (tHeis2 : PU21) = PU21.mk tHeis2Mat := rfl
@[simp] theorem r1Heis7_coe : (r1Heis7 : PU21) = PU21.mk r1Heis7Mat := rfl
@[simp] theorem r2Heis7_coe : (r2Heis7 : PU21) = PU21.mk r2Heis7Mat := rfl
@[simp] theorem r3Heis7_coe : (r3Heis7 : PU21) = PU21.mk r3Heis7Mat := rfl
@[simp] theorem tHeis7_coe : (tHeis7 : PU21) = PU21.mk tHeis7Mat := rfl
@[simp] theorem r1Heis11_coe : (r1Heis11 : PU21) = PU21.mk r1Heis11Mat := rfl
@[simp] theorem r2Heis11_coe : (r2Heis11 : PU21) = PU21.mk r2Heis11Mat := rfl
@[simp] theorem r3Heis11_coe : (r3Heis11 : PU21) = PU21.mk r3Heis11Mat := rfl
@[simp] theorem tHeis11_coe : (tHeis11 : PU21) = PU21.mk tHeis11Mat := rfl

private lemma isomHeisMat_negCircle_mat_eq (ζ c01 c02 : ℂ) (t : ℝ) (h01 : star ζ = c01)
    (h02 : (-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 = c02) :
    U21.mat (isomHeisMat negCircle ⟨ζ, t⟩) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => c01 | 0, 2 => c02 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => ζ
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rw [isomHeisMat_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, ← h02]

private lemma isomHeisMat_vert_mat_eq (r : ℝ) :
    U21.mat (isomHeisMat 1 ⟨0, 2 * r⟩) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => Complex.I * (r : ℂ) | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rw [isomHeisMat_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Explicit $3 \times 3$ matrix entries of `r1Heis2Mat`. -/
theorem r1Heis2Mat_mat : U21.mat r1Heis2Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_negCircle_mat_eq 0 0 0 0 (by simp) (by simp)
/-- Explicit $3 \times 3$ matrix entries of `r2Heis2Mat`. -/
theorem r2Heis2Mat_mat : U21.mat r2Heis2Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => -2 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_negCircle_mat_eq 2 2 (-2) 0 (by norm_num) (by norm_num)
/-- Explicit $3 \times 3$ matrix entries of `r3Heis2Mat`. -/
theorem r3Heis2Mat_mat : U21.mat r3Heis2Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) | 0, 2 => -1
    | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  refine isomHeisMat_negCircle_mat_eq _ _ _ 0 (by simp) ?_
  have hnorm : ‖Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  rw [hnorm]; norm_num
/-- Explicit $3 \times 3$ matrix entries of `tHeis2Mat`. -/
theorem tHeis2Mat_mat : U21.mat tHeis2Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_vert_mat_eq (Real.sqrt 2)

/-- Explicit $3 \times 3$ matrix entries of `r1Heis7Mat`. -/
theorem r1Heis7Mat_mat : U21.mat r1Heis7Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_negCircle_mat_eq 0 0 0 0 (by simp) (by simp)
/-- Explicit $3 \times 3$ matrix entries of `r2Heis7Mat`. -/
theorem r2Heis7Mat_mat : U21.mat r2Heis7Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -star omega7 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  refine isomHeisMat_negCircle_mat_eq 1 1 (-star omega7) (Real.sqrt 7) (by simp) ?_
  rw [star_omega7]; simp only [norm_one, one_pow, Complex.ofReal_one]; ring
/-- Explicit $3 \times 3$ matrix entries of `r3Heis7Mat`. -/
theorem r3Heis7Mat_mat : U21.mat r3Heis7Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => star omega7 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => omega7
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  refine isomHeisMat_negCircle_mat_eq omega7 (star omega7) (-1) 0 rfl ?_
  rw [norm_sq_omega7]; norm_num
/-- Explicit $3 \times 3$ matrix entries of `tHeis7Mat`. -/
theorem tHeis7Mat_mat : U21.mat tHeis7Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_vert_mat_eq (Real.sqrt 7)

/-- Explicit $3 \times 3$ matrix entries of `r1Heis11Mat`. -/
theorem r1Heis11Mat_mat : U21.mat r1Heis11Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_negCircle_mat_eq 0 0 0 0 (by simp) (by simp)
/-- Explicit $3 \times 3$ matrix entries of `r2Heis11Mat`. -/
theorem r2Heis11Mat_mat : U21.mat r2Heis11Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -star omega11 | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  refine isomHeisMat_negCircle_mat_eq 1 1 (-star omega11) (Real.sqrt 11) (by simp) ?_
  rw [star_omega11]; simp only [norm_one, one_pow, Complex.ofReal_one]; ring
/-- Explicit $3 \times 3$ matrix entries of `r3Heis11Mat`. -/
theorem r3Heis11Mat_mat : U21.mat r3Heis11Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => star omega11 | 0, 2 => -1 - star omega11
    | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => omega11 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  refine isomHeisMat_negCircle_mat_eq omega11 (star omega11) (-1 - star omega11) (Real.sqrt 11)
    rfl ?_
  rw [norm_sq_omega11, star_omega11]; push_cast; ring
/-- Explicit $3 \times 3$ matrix entries of `tHeis11Mat`. -/
theorem tHeis11Mat_mat : U21.mat tHeis11Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 :=
  isomHeisMat_vert_mat_eq (Real.sqrt 11)

@[simp, grind =] theorem piStar_R1_2 : piStar r1Heis2 = r1Planar2 := by
  rw [r1Heis2_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_R2_2 : piStar r2Heis2 = r2Planar2 := by
  rw [r2Heis2_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_R3_2 : piStar r3Heis2 = r3Planar2 := by
  rw [r3Heis2_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_T_2 : piStar tHeis2 = 1 := by
  rw [tHeis2_def, piStar_mk, isomC_mk_one]
@[simp, grind =] theorem piStar_R1_7 : piStar r1Heis7 = r1Planar7 := by
  rw [r1Heis7_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_R2_7 : piStar r2Heis7 = r2Planar7 := by
  rw [r2Heis7_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_R3_7 : piStar r3Heis7 = r3Planar7 := by
  rw [r3Heis7_def, piStar_mk]; rfl
@[simp, grind =] theorem piStar_T_7 : piStar tHeis7 = 1 := by
  rw [tHeis7_def, piStar_mk, isomC_mk_one]
@[simp, grind =] theorem piStar_R1_11 : piStar r1Heis11 = r1Planar11 := by
  rw [r1Heis11_def, piStar_mk, r1Planar11_def]
@[simp, grind =] theorem piStar_R2_11 : piStar r2Heis11 = r2Planar11 := by
  rw [r2Heis11_def, piStar_mk, r2Planar11_def]
@[simp, grind =] theorem piStar_R3_11 : piStar r3Heis11 = r3Planar11 := by
  rw [r3Heis11_def, piStar_mk, r3Planar11_def]
@[simp, grind =] theorem piStar_T_11 : piStar tHeis11 = 1 := by
  rw [tHeis11_def, piStar_mk, isomC_mk_one]

private lemma mk_negCircle_smul (ζ : ℂ) (t₀ : ℝ) (p : Heisenberg) :
    IsomHeisenberg.mk negCircle ⟨ζ, t₀⟩ • p =
      ⟨-p.zeta + ζ, p.t + 2 * (star ζ * p.zeta).im + t₀⟩ := by
  rw [IsomHeisenberg_mk_smul]; apply Heisenberg.ext (by simp [add_comm])
  simp only [Heisenberg.t_mul, coe_negCircle, neg_one_mul, star_neg, mul_neg, Complex.neg_im,
    Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma mk_vert_smul (t₀ : ℝ) (p : Heisenberg) :
    IsomHeisenberg.mk 1 ⟨0, t₀⟩ • p = ⟨p.zeta, p.t + t₀⟩ := by
  rw [IsomHeisenberg_mk_smul]; exact Heisenberg.ext (by simp) (by simp [add_comm])

@[simp, grind =] theorem r1Heis2_smul (p : Heisenberg) : r1Heis2 • p = ⟨-p.zeta, p.t⟩ := by
  rw [r1Heis2_def]; simpa using mk_negCircle_smul 0 0 p
@[simp, grind =] theorem r2Heis2_smul (p : Heisenberg) :
    r2Heis2 • p = ⟨-p.zeta + 2, p.t + 4 * p.zeta.im⟩ := by
  rw [r2Heis2_def, mk_negCircle_smul]; refine Heisenberg.ext rfl ?_
  dsimp only; simp only [star_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im]; ring
@[simp, grind =] theorem r3Heis2_smul (p : Heisenberg) : r3Heis2 • p =
    ⟨-p.zeta + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), p.t - 2 * Real.sqrt 2 * p.zeta.re⟩ := by
  rw [r3Heis2_def, mk_negCircle_smul]; refine Heisenberg.ext rfl ?_; dsimp only
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
@[simp, grind =] theorem tHeis2_smul (p : Heisenberg) :
    tHeis2 • p = ⟨p.zeta, p.t + 2 * Real.sqrt 2⟩ := mk_vert_smul (2 * Real.sqrt 2) p
@[simp, grind =] theorem r1Heis7_smul (p : Heisenberg) : r1Heis7 • p = ⟨-p.zeta, p.t⟩ := by
  rw [r1Heis7_def]; simpa using mk_negCircle_smul 0 0 p
@[simp, grind =] theorem r2Heis7_smul (p : Heisenberg) :
    r2Heis7 • p = ⟨-p.zeta + 1, p.t + 2 * p.zeta.im + Real.sqrt 7⟩ := by
  rw [r2Heis7_def, mk_negCircle_smul]; refine Heisenberg.ext rfl ?_; dsimp only; simp
@[simp, grind =] theorem r3Heis7_smul (p : Heisenberg) :
    r3Heis7 • p = ⟨-p.zeta + omega7, p.t + 2 * (star omega7 * p.zeta).im⟩ := by
  rw [r3Heis7_def]; simpa using mk_negCircle_smul omega7 0 p
@[simp, grind =] theorem tHeis7_smul (p : Heisenberg) :
    tHeis7 • p = ⟨p.zeta, p.t + 2 * Real.sqrt 7⟩ := mk_vert_smul (2 * Real.sqrt 7) p
@[simp, grind =] theorem r1Heis11_smul (p : Heisenberg) : r1Heis11 • p = ⟨-p.zeta, p.t⟩ := by
  rw [r1Heis11_def]; simpa using mk_negCircle_smul 0 0 p
@[simp, grind =] theorem r2Heis11_smul (p : Heisenberg) :
    r2Heis11 • p = ⟨-p.zeta + 1, p.t + 2 * p.zeta.im + Real.sqrt 11⟩ := by
  rw [r2Heis11_def, mk_negCircle_smul]; refine Heisenberg.ext rfl ?_; dsimp only; simp
@[simp, grind =] theorem r3Heis11_smul (p : Heisenberg) :
    r3Heis11 • p = ⟨-p.zeta + omega11, p.t + 2 * (star omega11 * p.zeta).im + Real.sqrt 11⟩ :=
  mk_negCircle_smul omega11 (Real.sqrt 11) p
@[simp, grind =] theorem tHeis11_smul (p : Heisenberg) :
    tHeis11 • p = ⟨p.zeta, p.t + 2 * Real.sqrt 11⟩ := mk_vert_smul (2 * Real.sqrt 11) p

end StabilizerGenerators

/-! ### 4. Fundamental Prisms `Σ₂`, `Σ₇`, `Σ₁₁` and `Heisenberg` Covering Theorems -/

section FundamentalPrismsAndCovering

/-- First base vertex of $\mathbf{\Sigma}_2$. -/
noncomputable def prismBase2A : ℂ × ℝ :=
  (1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2)
/-- Second base vertex of $\mathbf{\Sigma}_2$. -/
noncomputable def prismBase2B : ℂ × ℝ :=
  (1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2)
/-- Third base vertex of $\mathbf{\Sigma}_2$. -/
noncomputable def prismBase2C : ℂ × ℝ :=
  (-1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2)
/-- Vertical translation vector $(0, 2\sqrt{2})$ of $\mathbf{\Sigma}_2$. -/
noncomputable def prismDelta2 : ℂ × ℝ := (0, 2 * Real.sqrt 2)
/-- Fundamental triangular prism $\mathbf{\Sigma}_2 \subseteq \mathcal{N}$ for $(\Gamma_2)_\infty$.
-/
noncomputable def prismSigma2 : Set Heisenberg :=
  { p | (p.zeta, p.t) ∈ Convex.verticalPrismSet prismBase2A prismBase2B prismBase2C prismDelta2 }

/-- First base vertex of $\mathbf{\Sigma}_7$. -/
noncomputable def prismBase7A : ℂ × ℝ := ((1 - Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7)
/-- Second base vertex of $\mathbf{\Sigma}_7$. -/
noncomputable def prismBase7B : ℂ × ℝ := ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7)
/-- Third base vertex of $\mathbf{\Sigma}_7$. -/
noncomputable def prismBase7C : ℂ × ℝ := ((-1 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7)
/-- Vertical translation vector $(0, 2\sqrt{7})$ of $\mathbf{\Sigma}_7$. -/
noncomputable def prismDelta7 : ℂ × ℝ := (0, 2 * Real.sqrt 7)
/-- Fundamental triangular prism $\mathbf{\Sigma}_7 \subseteq \mathcal{N}$ for $(\Gamma_7)_\infty$.
-/
noncomputable def prismSigma7 : Set Heisenberg :=
  { p | (p.zeta, p.t) ∈ Convex.verticalPrismSet prismBase7A prismBase7B prismBase7C prismDelta7 }

/-- First base vertex of $\mathbf{\Sigma}_{11}$. -/
noncomputable def prismBase11A : ℂ × ℝ :=
  ((1 - Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11)
/-- Second base vertex of $\mathbf{\Sigma}_{11}$. -/
noncomputable def prismBase11B : ℂ × ℝ :=
  ((3 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11 / 2)
/-- Third base vertex of $\mathbf{\Sigma}_{11}$. -/
noncomputable def prismBase11C : ℂ × ℝ := ((-1 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, 0)
/-- Vertical translation vector $(0, 2\sqrt{11})$ of $\mathbf{\Sigma}_{11}$. -/
noncomputable def prismDelta11 : ℂ × ℝ := (0, 2 * Real.sqrt 11)
/-- Fundamental triangular prism $\mathbf{\Sigma}_{11} \subseteq \mathcal{N}$ for
$(\Gamma_{11})_\infty$. -/
noncomputable def prismSigma11 : Set Heisenberg :=
  { p | (p.zeta, p.t) ∈
      Convex.verticalPrismSet prismBase11A prismBase11B prismBase11C prismDelta11 }

theorem prismSigma2_def : prismSigma2 = { p | (p.zeta, p.t) ∈
    Convex.verticalPrismSet prismBase2A prismBase2B prismBase2C prismDelta2 } := rfl
theorem prismSigma7_def : prismSigma7 = { p | (p.zeta, p.t) ∈
    Convex.verticalPrismSet prismBase7A prismBase7B prismBase7C prismDelta7 } := rfl
theorem prismSigma11_def : prismSigma11 = { p | (p.zeta, p.t) ∈
    Convex.verticalPrismSet prismBase11A prismBase11B prismBase11C prismDelta11 } := rfl

@[simp, grind =] theorem mem_prismSigma2_iff {p : Heisenberg} : p ∈ prismSigma2 ↔
    (p.zeta, p.t) ∈
      Convex.verticalPrismSet prismBase2A prismBase2B prismBase2C prismDelta2 := Iff.rfl
@[simp, grind =] theorem mem_prismSigma7_iff {p : Heisenberg} : p ∈ prismSigma7 ↔
    (p.zeta, p.t) ∈
      Convex.verticalPrismSet prismBase7A prismBase7B prismBase7C prismDelta7 := Iff.rfl
@[simp, grind =] theorem mem_prismSigma11_iff {p : Heisenberg} : p ∈ prismSigma11 ↔
    (p.zeta, p.t) ∈
      Convex.verticalPrismSet prismBase11A prismBase11B prismBase11C prismDelta11 := Iff.rfl

theorem prismBase2A_def :
    prismBase2A = (1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2) := rfl
theorem prismBase2B_def :
    prismBase2B = (1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2) := rfl
theorem prismBase2C_def :
    prismBase2C = (-1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, -Real.sqrt 2) := rfl
theorem prismDelta2_def : prismDelta2 = (0, 2 * Real.sqrt 2) := rfl

theorem prismBase7A_def :
    prismBase7A = ((1 - Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7) := rfl
theorem prismBase7B_def :
    prismBase7B = ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7) := rfl
theorem prismBase7C_def :
    prismBase7C = ((-1 + Complex.I * (Real.sqrt 7 : ℂ)) / 4, -Real.sqrt 7) := rfl
theorem prismDelta7_def : prismDelta7 = (0, 2 * Real.sqrt 7) := rfl

theorem prismBase11A_def :
    prismBase11A = ((1 - Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11) := rfl
theorem prismBase11B_def :
    prismBase11B = ((3 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, -Real.sqrt 11 / 2) := rfl
theorem prismBase11C_def :
    prismBase11C = ((-1 + Complex.I * (Real.sqrt 11 : ℂ)) / 4, 0) := rfl
theorem prismDelta11_def : prismDelta11 = (0, 2 * Real.sqrt 11) := rfl

/-- Subgroup of `IsomHeisenberg` generated by $\{R_1^{(2)}, R_2^{(2)}, R_3^{(2)}, T^{(2)}\}$. -/
noncomputable def stabGenSubgroup2 : Subgroup IsomHeisenberg :=
  Subgroup.closure {r1Heis2, r2Heis2, r3Heis2, tHeis2}
/-- Subgroup of `IsomHeisenberg` generated by $\{R_1^{(7)}, R_2^{(7)}, R_3^{(7)}, T^{(7)}\}$. -/
noncomputable def stabGenSubgroup7 : Subgroup IsomHeisenberg :=
  Subgroup.closure {r1Heis7, r2Heis7, r3Heis7, tHeis7}
/-- Subgroup of `IsomHeisenberg` generated by
$\{R_1^{(11)}, R_2^{(11)}, R_3^{(11)}, T^{(11)}\}$. -/
noncomputable def stabGenSubgroup11 : Subgroup IsomHeisenberg :=
  Subgroup.closure {r1Heis11, r2Heis11, r3Heis11, tHeis11}

theorem stabGenSubgroup2_def :
    stabGenSubgroup2 = Subgroup.closure {r1Heis2, r2Heis2, r3Heis2, tHeis2} := rfl
theorem stabGenSubgroup7_def :
    stabGenSubgroup7 = Subgroup.closure {r1Heis7, r2Heis7, r3Heis7, tHeis7} := rfl
theorem stabGenSubgroup11_def :
    stabGenSubgroup11 = Subgroup.closure {r1Heis11, r2Heis11, r3Heis11, tHeis11} := rfl

private lemma vert_zpow_eq (L : ℝ) (k : ℤ) :
    (IsomHeisenberg.mk 1 ⟨0, L⟩) ^ k = IsomHeisenberg.mk 1 ⟨0, (k : ℝ) * L⟩ := by
  let ψ : Multiplicative ℤ →* IsomHeisenberg :=
    { toFun := fun m ↦ IsomHeisenberg.mk 1 ⟨0, ((m.toAdd : ℤ) : ℝ) * L⟩
      map_one' := Subtype.ext <| by
        change PU21.mk (isomHeisMat 1 ⟨0, ((0 : ℤ) : ℝ) * L⟩) = 1; rw [Int.cast_zero, zero_mul]
        change PU21.mk (isomHeisMat 1 1) = 1
        rw [isomHeisMat_def, map_one, map_one, mul_one, map_one]
      map_mul' := fun a b ↦ by
        rw [IsomHeisenberg_mul]; congr 1; · exact (mul_one 1).symm
        · apply Heisenberg.ext (by simp); change ((a.toAdd + b.toAdd : ℤ) : ℝ) * L = _
          simp only [Int.cast_add, Heisenberg.t_mul, star_zero, mul_zero, Complex.zero_im, add_zero]
          ring }
  have h1 : ψ (Multiplicative.ofAdd (1 : ℤ)) = IsomHeisenberg.mk 1 ⟨0, L⟩ := by simp [ψ]
  have hk : ψ (Multiplicative.ofAdd k) = IsomHeisenberg.mk 1 ⟨0, (k : ℝ) * L⟩ := rfl
  rw [← h1, ← hk, ← ψ.map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

private lemma exists_vert_shift_mem_verticalPrismSet
    {H : Subgroup IsomHeisenberg} {b₀ b₁ b₂ : ℂ × ℝ} {L : ℝ} (hL : 0 < L)
    (hT : IsomHeisenberg.mk 1 ⟨0, L⟩ ∈ H)
    {p : Heisenberg} {S₀ : IsomHeisenberg} (hS₀ : S₀ ∈ H)
    {α₀ α₁ α₂ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₀ + α₁ + α₂ = 1)
    (hzeta : (S₀ • p).zeta = α₀ • b₀.1 + α₁ • b₁.1 + α₂ • b₂.1) :
    ∃ S ∈ H, ((S • p).zeta, (S • p).t) ∈ Convex.verticalPrismSet b₀ b₁ b₂ (0, L) := by
  let q : Heisenberg := S₀ • p; let tBase : ℝ := α₀ * b₀.2 + α₁ * b₁.2 + α₂ * b₂.2
  let x : ℝ := (q.t - tBase) / L; let k : ℤ := -⌊x⌋; let s : ℝ := x + (k : ℝ)
  have hs₀ : 0 ≤ s := by dsimp only [s, k]; rw [Int.cast_neg]; linarith [Int.floor_le x]
  have hs₁ : s ≤ 1 := by dsimp only [s, k]; rw [Int.cast_neg]; linarith [Int.lt_floor_add_one x]
  let T : IsomHeisenberg := IsomHeisenberg.mk 1 ⟨0, L⟩
  refine ⟨T ^ k * S₀, H.mul_mem (H.zpow_mem hT k) hS₀, ?_⟩
  have hsmul : (T ^ k * S₀) • p = ⟨q.zeta, q.t + (k : ℝ) * L⟩ := by
    rw [mul_smul, vert_zpow_eq L k, mk_vert_smul]
  rw [hsmul, Convex.mem_verticalPrismSet_iff]
  refine ⟨α₀, α₁, α₂, s, hα₀, hα₁, hα₂, hα, hs₀, hs₁, Prod.ext (by simpa [q] using hzeta) ?_⟩
  change q.t + (k : ℝ) * L = α₀ * b₀.2 + α₁ * b₁.2 + α₂ * b₂.2 + s * L
  have hxL : x * L = q.t - tBase := div_mul_cancel₀ (q.t - tBase) hL.ne'
  calc q.t + (k : ℝ) * L = tBase + (x * L + (k : ℝ) * L) := by rw [hxL]; ring
    _ = α₀ * b₀.2 + α₁ * b₁.2 + α₂ * b₂.2 + s * L := by dsimp only [tBase, s]; ring

private lemma exists_smul_zeta_omega_triangle {H : Subgroup IsomHeisenberg} {d : ℝ} (hd : 0 < d)
    {R1 R2 R3 : IsomHeisenberg} (hR1 : R1 ∈ H) (hR2 : R2 ∈ H) (hR3 : R3 ∈ H)
    (hpi1 : piStar R1 = IsomC.mk negCircle 0) (hpi2 : piStar R2 = IsomC.mk negCircle 1)
    (hpi3 : piStar R3 = IsomC.mk negCircle ((1 + Complex.I * (Real.sqrt d : ℂ)) / 2))
    (p : Heisenberg) :
    ∃ S₀ ∈ H, ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      (S₀ • p).zeta = α₀ • ((1 - Complex.I * (Real.sqrt d : ℂ)) / 4) +
        α₁ • ((3 + Complex.I * (Real.sqrt d : ℂ)) / 4) +
        α₂ • ((-1 + Complex.I * (Real.sqrt d : ℂ)) / 4) := by
  let sd : ℝ := Real.sqrt d; have hsd : 0 < sd := Real.sqrt_pos.mpr hd
  let ω : ℂ := (1 + Complex.I * (sd : ℂ)) / 2; let v₀ : ℂ := (1 - Complex.I * (sd : ℂ)) / 4
  let v₁ : ℂ := (3 + Complex.I * (sd : ℂ)) / 4; let v₂ : ℂ := (-1 + Complex.I * (sd : ℂ)) / 4
  let w : ℂ := v₁ - p.zeta
  have hω_re : ω.re = 1 / 2 := one_add_I_mul_ofReal_div_two_re sd
  have hω_im : ω.im = sd / 2 := one_add_I_mul_ofReal_div_two_im sd
  let B : ℝ := 2 * w.im / sd; let A : ℝ := w.re - B / 2
  have hw_decomp : w = (A : ℂ) + (B : ℂ) * ω := Complex.ext
    (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, hω_re, A]
        ring)
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hω_im, B]
        field_simp [hsd.ne']; ring)
  let m : ℤ := ⌊A⌋; let n : ℤ := ⌊B⌋; let u : ℝ := A - (m : ℝ); let v : ℝ := B - (n : ℝ)
  have hu₀ : 0 ≤ u := sub_nonneg.mpr (Int.floor_le A)
  have hu₁ : u ≤ 1 := by linarith [Int.lt_floor_add_one A]
  have hv₀ : 0 ≤ v := sub_nonneg.mpr (Int.floor_le B)
  have hv₁ : v ≤ 1 := by linarith [Int.lt_floor_add_one B]
  let S_tr : IsomHeisenberg := (R2 * R1) ^ m * (R3 * R1) ^ n
  have hS_tr : S_tr ∈ H :=
    H.mul_mem (H.zpow_mem (H.mul_mem hR2 hR1) m) (H.zpow_mem (H.mul_mem hR3 hR1) n)
  have hpi_tr : piStar S_tr = IsomC.mk 1 ((m : ℂ) + (n : ℂ) * ω) := by
    rw [show S_tr = (R2 * R1) ^ m * (R3 * R1) ^ n from rfl, map_mul, map_zpow, map_zpow,
      map_mul, map_mul, isomC_pair_factorization hpi1 hpi2 hpi3, mul_one]
  have hzeta_tr : (S_tr • p).zeta = v₁ - (u : ℂ) - (v : ℂ) * ω := by
    rw [smul_zeta_eq_piStar, hpi_tr, IsomC.mk_smul, Circle.coe_one, one_mul]
    have hpz : p.zeta = v₁ - ((A : ℂ) + (B : ℂ) * ω) := by rw [← hw_decomp]; dsimp only [w]; ring
    rw [hpz]; dsimp only [u, v]; push_cast; ring
  rcases le_total (u + v) 1 with huv | huv
  · refine ⟨S_tr, hS_tr, v, 1 - u - v, u, hv₀, by linarith, hu₀, by ring, ?_⟩
    rw [hzeta_tr, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    dsimp only [v₀, v₁, v₂, ω]; push_cast; ring
  · refine ⟨R1 * S_tr, H.mul_mem hR1 hS_tr, 1 - v, u + v - 1, 1 - u,
      by linarith, by linarith, by linarith, by ring, ?_⟩
    rw [mul_smul, smul_zeta_eq_piStar, hpi1, IsomC.mk_smul, coe_negCircle, neg_one_mul, add_zero,
      hzeta_tr, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    dsimp only [v₀, v₁, v₂, ω]; push_cast; ring

/-- Every point of `Heisenberg` can be moved into $\mathbf{\Sigma}_2$ by an element of
`stabGenSubgroup2`. -/
theorem exists_smul_mem_prismSigma2 (p : Heisenberg) :
    ∃ S ∈ stabGenSubgroup2, S • p ∈ prismSigma2 := by
  let s2 : ℝ := Real.sqrt 2; have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let m : ℤ := -⌊(p.zeta.re + 1) / 2⌋; let n : ℤ := -⌊(p.zeta.im + s2 / 2) / s2⌋
  let S_tr : IsomHeisenberg := (r2Heis2 * r1Heis2) ^ m * (r3Heis2 * r1Heis2) ^ n
  have hR1 : r1Heis2 ∈ stabGenSubgroup2 := Subgroup.subset_closure (by simp)
  have hS_tr : S_tr ∈ stabGenSubgroup2 := stabGenSubgroup2.mul_mem
    (stabGenSubgroup2.zpow_mem (stabGenSubgroup2.mul_mem (Subgroup.subset_closure (by simp)) hR1) m)
    (stabGenSubgroup2.zpow_mem (stabGenSubgroup2.mul_mem (Subgroup.subset_closure (by simp)) hR1) n)
  have hpi_tr : piStar S_tr = IsomC.mk 1 (2 * (m : ℂ) + (n : ℂ) * (Complex.I * (s2 : ℂ))) := by
    simpa [S_tr, s2, map_mul, map_zpow] using planar2_translation_factorization m n
  let z : ℂ := (S_tr • p).zeta
  have hz_eq : z = p.zeta + 2 * (m : ℂ) + (n : ℂ) * (Complex.I * (s2 : ℂ)) := by
    dsimp only [z]; rw [smul_zeta_eq_piStar, hpi_tr, IsomC.mk_smul, Circle.coe_one, one_mul]; ring
  have hz_re : z.re = p.zeta.re + 2 * (m : ℝ) := by rw [hz_eq]; simp [s2]
  have hz_im : z.im = p.zeta.im + (n : ℝ) * s2 := by rw [hz_eq]; simp [s2]
  let u : ℝ := (z.re + 1) / 2; let v : ℝ := (z.im + s2 / 2) / s2
  have hu_eq : u = (p.zeta.re + 1) / 2 + (m : ℝ) := by dsimp only [u]; rw [hz_re]; ring
  have hv_eq : v = (p.zeta.im + s2 / 2) / s2 + (n : ℝ) := by
    dsimp only [v]; rw [hz_im]; field_simp [hs2.ne']; ring
  have hu₀ : 0 ≤ u := by
    rw [hu_eq]; dsimp only [m]; rw [Int.cast_neg]; linarith [Int.floor_le ((p.zeta.re + 1) / 2)]
  have hu₁ : u ≤ 1 := by
    rw [hu_eq]; dsimp only [m]; rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one ((p.zeta.re + 1) / 2)]
  have hv₀ : 0 ≤ v := by
    rw [hv_eq]; dsimp only [n]; rw [Int.cast_neg]
    linarith [Int.floor_le ((p.zeta.im + s2 / 2) / s2)]
  have hv₁ : v ≤ 1 := by
    rw [hv_eq]; dsimp only [n]; rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one ((p.zeta.im + s2 / 2) / s2)]
  have hz_uv : z = ((2 * u - 1 : ℝ) : ℂ) + Complex.I * (((2 * v - 1) * s2 / 2 : ℝ) : ℂ) :=
    Complex.ext
      (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, u]; ring)
      (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, v]; field_simp [hs2.ne']; ring)
  obtain ⟨S₀, hS₀, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hzeta⟩ :
      ∃ S₀ ∈ stabGenSubgroup2, ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        (S₀ • p).zeta = α₀ • prismBase2A.1 + α₁ • prismBase2B.1 + α₂ • prismBase2C.1 := by
    rcases le_total 1 (u + v) with huv | huv
    · refine ⟨S_tr, hS_tr, 1 - v, u + v - 1, 1 - u,
        by linarith, by linarith, by linarith, by ring, ?_⟩
      change z = _; rw [hz_uv, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      dsimp only [prismBase2A, prismBase2B, prismBase2C, s2]; push_cast; ring
    · refine ⟨r1Heis2 * S_tr, stabGenSubgroup2.mul_mem hR1 hS_tr, v, 1 - u - v, u,
        hv₀, by linarith, hu₀, by ring, ?_⟩
      rw [mul_smul, r1Heis2_smul]; change -z = _
      rw [hz_uv, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      dsimp only [prismBase2A, prismBase2B, prismBase2C, s2]; push_cast; ring
  exact exists_vert_shift_mem_verticalPrismSet (mul_pos two_pos hs2)
    (Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) hS₀ hα₀ hα₁ hα₂ hα hzeta

/-- Every point of `Heisenberg` can be moved into $\mathbf{\Sigma}_7$ by an element of
`stabGenSubgroup7`. -/
theorem exists_smul_mem_prismSigma7 (p : Heisenberg) :
    ∃ S ∈ stabGenSubgroup7, S • p ∈ prismSigma7 := by
  obtain ⟨S₀, hS₀, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hzeta⟩ :=
    exists_smul_zeta_omega_triangle (H := stabGenSubgroup7) (d := 7) (by norm_num)
      (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr (Or.inl rfl)))
      (Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl))))
      (by simp [r1Planar7_def]) (by simp [r2Planar7_def]) (by simp [r3Planar7_def, omega7_def]) p
  exact exists_vert_shift_mem_verticalPrismSet (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num)))
    (Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) hS₀ hα₀ hα₁ hα₂ hα hzeta

/-- Every point of `Heisenberg` can be moved into $\mathbf{\Sigma}_{11}$ by an element of
`stabGenSubgroup11`. -/
theorem exists_smul_mem_prismSigma11 (p : Heisenberg) :
    ∃ S ∈ stabGenSubgroup11, S • p ∈ prismSigma11 := by
  obtain ⟨S₀, hS₀, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hzeta⟩ :=
    exists_smul_zeta_omega_triangle (H := stabGenSubgroup11) (d := 11) (by norm_num)
      (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr (Or.inl rfl)))
      (Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl))))
      (by simp [r1Planar11_def]) (by simp [r2Planar11_def])
      (by simp [r3Planar11_def, omega11_def]) p
  exact exists_vert_shift_mem_verticalPrismSet (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num)))
    (Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) hS₀ hα₀ hα₁ hα₂ hα hzeta

end FundamentalPrismsAndCovering

end Papers.arxiv_1006_3331
