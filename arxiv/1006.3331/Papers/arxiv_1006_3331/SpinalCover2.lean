module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular
public import Papers.arxiv_1006_3331.Stabilizers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spinal-Sphere Covering of the Fundamental Prism for $\mathcal{O}_2$

This module formalizes the isometric-sphere and spinal-sphere geometry of the Picard modular group
$\Gamma_2 = \mathrm{PU}(2, 1; \mathcal{O}_2)$ in Heisenberg coordinates:

1. The standard spinal sphere $\mathcal{S}_0$ of $I_0$, its open Cygan-ball interior of radius
   $\sqrt{2}$ centered at $(0, 0)$, and equivariance of open Cygan balls under `IsomHeisenberg`.
2. Verification that all six vertices $v_1^\pm, v_2^\pm, v_3^\pm$ of the fundamental prism
   $\mathbf{\Sigma}_2$ lie outside the closed Cygan ball $\overline{B}_C((0, 0), \sqrt{2})$ and
   hence outside `openSpinalInterior (PU21.mk I0)`.
3. The neighboring Picard modular transformation $I_0 R_2^{(2)} I_0 \in \mathrm{U}(2, 1;
   \mathcal{O}_2)$, its explicit $3 \times 3$ matrix entries, its spinal sphere $\mathcal{S}_1$ and
   open Cygan-ball interior $B_C((1, 0), 1)$, and the exact interval characterization of the
   vertical prism edge $(v_1^+, v_1^-)$ inside the intersection of the open spinal interiors of
   $\mathcal{S}_0$ and $\mathcal{S}_1$.
4. The finite covering of $\mathbf{\Sigma}_2$ by the open spinal interiors of $\mathcal{S}_0$,
   $\mathcal{S}_1$, $T^{(2)}(\mathcal{S}_1)$, $(T^{(2)})^{-1}(\mathcal{S}_1)$,
   $R_1^{(2)}(\mathcal{S}_1)$, and $(T^{(2)})^{-1} R_1^{(2)}(\mathcal{S}_1)$, together with its
   indexed-union formulation over `spinalCover2Generators`.

## Main declarations

- **Standard spinal sphere, Cygan-ball equivariance, and gauge non-metricity**:
  `Papers.arxiv_1006_3331.spinalS0`,
  `Papers.arxiv_1006_3331.openSpinalInterior_I0_eq`,
  `Papers.arxiv_1006_3331.mem_spinalS0_iff`,
  `Papers.arxiv_1006_3331.smul_openCyganBall`,
  `Papers.arxiv_1006_3331.cyganSqDist_not_triangle`.
- **Exteriority of prism vertices**:
  `Papers.arxiv_1006_3331.v1Minus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v2Minus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v3Minus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v1Plus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v2Plus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v3Plus2_notMem_closedCyganBall`,
  `Papers.arxiv_1006_3331.v1Minus2_notMem_openSpinalInterior_I0`,
  `Papers.arxiv_1006_3331.v2Minus2_notMem_openSpinalInterior_I0`,
  `Papers.arxiv_1006_3331.v3Minus2_notMem_openSpinalInterior_I0`,
  `Papers.arxiv_1006_3331.v1Plus2_notMem_openSpinalInterior_I0`,
  `Papers.arxiv_1006_3331.v2Plus2_notMem_openSpinalInterior_I0`,
  `Papers.arxiv_1006_3331.v3Plus2_notMem_openSpinalInterior_I0`.
- **Neighboring spinal sphere $\mathcal{S}_1$ and vertical-edge intersection**:
  `Papers.arxiv_1006_3331.qMap2Mat`, `Papers.arxiv_1006_3331.qMap2`,
  `Papers.arxiv_1006_3331.qMap2Mat_mat`,
  `Papers.arxiv_1006_3331.qMap2Mat_mem_U21O`,
  `Papers.arxiv_1006_3331.mk_qMap2Mat`,
  `Papers.arxiv_1006_3331.qMap2_mem_picardModularGroup`,
  `Papers.arxiv_1006_3331.openSpinalInterior_qMap2_eq`,
  `Papers.arxiv_1006_3331.spinalS1`,
  `Papers.arxiv_1006_3331.mem_spinalS1_iff`,
  `Papers.arxiv_1006_3331.edge_v1_mem_openS0_inter_openS1_iff`.
- **Spinal-sphere covering of $\mathbf{\Sigma}_2$**:
  `Papers.arxiv_1006_3331.prismSigma2_subset_spinalCover2`,
  `Papers.arxiv_1006_3331.spinalCover2Generators`,
  `Papers.arxiv_1006_3331.spinalCover2Generators_subset_picardModularGroup`,
  `Papers.arxiv_1006_3331.prismSigma2_subset_iUnion_openSpinalInterior`.

## Source correspondence

- Section 5 and Subsection 5.1 (`arXiv:1006.3331v1`,
  `generators-version.tex`, lines 639–729):
  - Eq. (5.1) (line 644): `spinalS0`, `mem_spinalS0_iff`, `openSpinalInterior_I0_eq`.
  - Prism vertices outside $\mathcal{S}_0$ (line 653): `v1Minus2_notMem_closedCyganBall` through
    `v3Plus2_notMem_openSpinalInterior_I0`.
  - Eq. (5.2) (lines 658–664): `qMap2Mat`, `qMap2`, `qMap2Mat_mat`,
    `openSpinalInterior_qMap2_eq`, `spinalS1`, `mem_spinalS1_iff`.
  - Eq. (5.3) (lines 720–723): `edge_v1_mem_openS0_inter_openS1_iff`.
  - Proposition 5.1 (lines 701–703): `prismSigma2_subset_spinalCover2`,
    `prismSigma2_subset_iUnion_openSpinalInterior`.

## Formalization Notes

- In `arXiv:1006.3331v1`, Section 2.1 (`generators-version.tex`, lines 160–167), the displayed
  formulas for $\rho_0$ and $\tilde{\rho}_0$ omit the exponent $1/2$ (giving the squared Cygan
  gauge rather than the metric, compare lines 257, 582, and 748); `cyganSqDist_not_triangle` proves
  that the un-square-rooted gauge fails the triangle inequality along $(0, 0), (1, 0), (2, 0)$,
  while `cyganDist` (`PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Basic`) satisfies
  `cyganDist_triangle`.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate Matrix Pointwise

/-! ### 1. Standard Spinal Sphere `spinalS0` and `IsomHeisenberg` Action on Cygan Balls -/

section StandardSpinalSphere

private lemma I0Mat_entry (i j : Fin 3) :
    I0Mat i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma isometricCenter_I0 : isometricCenter I0 = ⟨0, 0⟩ := by
  rw [isometricCenter_def]
  exact Heisenberg.ext (by simp [I0Mat_entry]) (by simp [I0Mat_entry])

private lemma isometricRadius_I0 : isometricRadius I0 = Real.sqrt 2 := by
  rw [isometricRadius_def]; simp [I0Mat_entry]

private lemma mat_I0_two_zero_ne_zero : U21.mat I0 2 0 ≠ 0 := by
  simp [I0Mat_entry]

/-- The standard spinal sphere $\mathcal{S}_0 = \partial_\infty \mathcal{B}_0$ of the complex
hyperbolic inversion $I_0$ in Heisenberg coordinates. -/
noncomputable def spinalS0 : Set Heisenberg := spinalSphere (PU21.mk I0)

theorem spinalS0_def : spinalS0 = spinalSphere (PU21.mk I0) := rfl

/-- The open spinal interior of $I_0$ in `Heisenberg` coincides with the open Cygan ball of radius
$\sqrt{2}$ centered at $(0, 0)$. -/
theorem openSpinalInterior_I0_eq :
    openSpinalInterior (PU21.mk I0) = openCyganBall ⟨0, 0⟩ (Real.sqrt 2) := by
  rw [openSpinalInterior_eq_openCyganBall rfl mat_I0_two_zero_ne_zero, isometricCenter_I0,
    isometricRadius_I0]

/-- Explicit Heisenberg-coordinate equation $\||\zeta|^2 + i t\| = 2$ for membership in
`spinalS0`. -/
@[simp, grind =] theorem mem_spinalS0_iff {p : Heisenberg} :
    p ∈ spinalS0 ↔ ‖((‖p.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.t : ℂ)‖ = 2 := by
  rw [spinalS0_def, spinalSphere_eq_cyganSphere rfl mat_I0_two_zero_ne_zero, Set.mem_ofPred_eq,
    isometricCenter_I0, isometricRadius_I0, cyganDist_def,
    Real.sqrt_inj (cyganSqDist_nonneg _ _) (by norm_num), cyganSqDist_eq]
  simp

/-- The squared Cygan gauge `cyganSqDist` (without the square root) fails the triangle inequality
along the collinear Heisenberg points $(0, 0), (1, 0), (2, 0)$, where $1 + 1 < 4$. -/
theorem cyganSqDist_not_triangle :
    cyganSqDist ⟨0, 0⟩ ⟨1, 0⟩ + cyganSqDist ⟨1, 0⟩ ⟨2, 0⟩ < cyganSqDist ⟨0, 0⟩ ⟨2, 0⟩ := by
  rw [cyganSqDist_eq, cyganSqDist_eq, cyganSqDist_eq]; norm_num

/-- Heisenberg isometries map open Cygan balls to open Cygan balls of the same radius centered at
the image of the center. -/
theorem smul_openCyganBall (S : IsomHeisenberg) (c : Heisenberg) (r : ℝ) :
    S • openCyganBall c r = openCyganBall (S • c) r := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_openCyganBall_iff, mem_openCyganBall_iff,
    ← cyganDist_smul S c (S⁻¹ • p), smul_inv_smul]

end StandardSpinalSphere

/-! ### 2. All Six Vertices of `prismSigma2` Lie Outside `spinalS0` -/

section VerticesOutsideS0

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma vertex2_notMem_closedCyganBall {p : Heisenberg} {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (hz : p.zeta = (s₁ : ℂ) + (s₂ : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2)
    (ht : p.t = s₃ * Real.sqrt 2) :
    p ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hre : p.zeta.re = s₁ := by
    rw [hz]
    change ((s₁ : ℂ) + ((s₂ : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ)).re = s₁
    rw [Complex.add_re, Complex.div_ofReal_re]; simp
  have him : p.zeta.im = s₂ * Real.sqrt 2 / 2 := by
    rw [hz]
    change ((s₁ : ℂ) + ((s₂ : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ)).im = _
    rw [Complex.add_im, Complex.div_ofReal_im]; simp [mul_assoc]
  have hnorm_zeta : ‖p.zeta‖ ^ 2 = 3 / 2 := by
    rw [norm_sq_eq_re_im, hre, him]
    calc s₁ ^ 2 + (s₂ * Real.sqrt 2 / 2) ^ 2 = s₁ ^ 2 + s₂ ^ 2 * Real.sqrt 2 ^ 2 / 4 := by ring
      _ = 3 / 2 := by rw [hs₁, hs₂, hsq2]; norm_num
  have ht_sq : p.t ^ 2 = 2 := by
    rw [ht]
    calc (s₃ * Real.sqrt 2) ^ 2 = s₃ ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 2 := by rw [hs₃, hsq2]; ring
  rw [mem_closedCyganBall_iff_sq (Real.sqrt_nonneg 2)]
  intro hle
  simp only [sub_zero, star_zero, mul_zero, Complex.zero_im, add_zero, hnorm_zeta, hsq2] at hle
  rw [Complex.norm_eq_sqrt_sq_add_sq] at hle
  have hre_c : (((3 / 2 : ℝ) : ℂ) + Complex.I * (p.t : ℂ)).re = 3 / 2 := by simp
  have him_c : (((3 / 2 : ℝ) : ℂ) + Complex.I * (p.t : ℂ)).im = p.t := by simp
  rw [hre_c, him_c, ht_sq] at hle
  linarith [(Real.sqrt_le_iff.mp hle).2]

private lemma notMem_openSpinalInterior_I0_of_notMem_closed {p : Heisenberg}
    (hp : p ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2)) :
    p ∉ openSpinalInterior (PU21.mk I0) := by
  rw [openSpinalInterior_I0_eq, mem_openCyganBall_iff]
  exact fun hlt ↦ hp (mem_closedCyganBall_iff.mpr hlt.le)

/-- Lower vertex `v1Minus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v1Minus2_notMem_closedCyganBall : v1Minus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := 1) (s₂ := -1) (s₃ := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change 1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change -Real.sqrt 2 = _; ring)

/-- Lower vertex `v2Minus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v2Minus2_notMem_closedCyganBall : v2Minus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := 1) (s₂ := 1) (s₃ := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change 1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change -Real.sqrt 2 = _; ring)

/-- Lower vertex `v3Minus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v3Minus2_notMem_closedCyganBall : v3Minus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := -1) (s₂ := 1) (s₃ := -1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change -1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change -Real.sqrt 2 = _; ring)

/-- Upper vertex `v1Plus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v1Plus2_notMem_closedCyganBall : v1Plus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := 1) (s₂ := -1) (s₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change 1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change Real.sqrt 2 = _; ring)

/-- Upper vertex `v2Plus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v2Plus2_notMem_closedCyganBall : v2Plus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := 1) (s₂ := 1) (s₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change 1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change Real.sqrt 2 = _; ring)

/-- Upper vertex `v3Plus2` of $\mathbf{\Sigma}_2$ lies outside $\overline{B}_C((0, 0), \sqrt{2})$.
-/
theorem v3Plus2_notMem_closedCyganBall : v3Plus2 ∉ closedCyganBall ⟨0, 0⟩ (Real.sqrt 2) :=
  vertex2_notMem_closedCyganBall (s₁ := -1) (s₂ := 1) (s₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by change -1 + Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = _; push_cast; ring)
    (by change Real.sqrt 2 = _; ring)

/-- Lower vertex `v1Minus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`.
-/
theorem v1Minus2_notMem_openSpinalInterior_I0 : v1Minus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v1Minus2_notMem_closedCyganBall

/-- Lower vertex `v2Minus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`.
-/
theorem v2Minus2_notMem_openSpinalInterior_I0 : v2Minus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v2Minus2_notMem_closedCyganBall

/-- Lower vertex `v3Minus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`.
-/
theorem v3Minus2_notMem_openSpinalInterior_I0 : v3Minus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v3Minus2_notMem_closedCyganBall

/-- Upper vertex `v1Plus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`. -/
theorem v1Plus2_notMem_openSpinalInterior_I0 : v1Plus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v1Plus2_notMem_closedCyganBall

/-- Upper vertex `v2Plus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`. -/
theorem v2Plus2_notMem_openSpinalInterior_I0 : v2Plus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v2Plus2_notMem_closedCyganBall

/-- Upper vertex `v3Plus2` of $\mathbf{\Sigma}_2$ lies outside `openSpinalInterior (PU21.mk I0)`. -/
theorem v3Plus2_notMem_openSpinalInterior_I0 : v3Plus2 ∉ openSpinalInterior (PU21.mk I0) :=
  notMem_openSpinalInterior_I0_of_notMem_closed v3Plus2_notMem_closedCyganBall

end VerticesOutsideS0

/-! ### 3. Neighboring Spinal Sphere `spinalS1` and Vertical-Edge Intersection -/

section NeighboringSpinalSphere

/-- Unitary matrix representative $I_0 R_2^{(2)} I_0 \in \mathrm{U}(2, 1)$ whose isometric sphere
has center $(1, 0)$ and radius $1$. -/
noncomputable def qMap2Mat : U21 := I0 * r2Heis2Mat * I0

theorem qMap2Mat_def : qMap2Mat = I0 * r2Heis2Mat * I0 := rfl

/-- Projective unitary transformation $I_0 R_2^{(2)} I_0 \in \mathrm{PU}(2, 1)$ defining the
neighboring spinal sphere $\mathcal{S}_1$. -/
noncomputable def qMap2 : PU21 := PU21.mk I0 * (r2Heis2 : PU21) * PU21.mk I0

theorem qMap2_def : qMap2 = PU21.mk I0 * (r2Heis2 : PU21) * PU21.mk I0 := rfl

/-- Explicit $3 \times 3$ matrix entries of `qMap2Mat`:
$\begin{bmatrix} 1 & 0 & 0 \\ -2 & -1 & 0 \\ -2 & -2 & 1 \end{bmatrix}$. -/
theorem qMap2Mat_mat : U21.mat qMap2Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => -2 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => -2 | 2, 1 => -2 | 2, 2 => 1 := by
  rw [qMap2Mat_def, U21.mat_mul, U21.mat_mul, r2Heis2Mat_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, I0Mat_entry]

/-- `qMap2Mat` has entries in $\mathcal{O}_2$, hence lies in `U21O 2`. -/
theorem qMap2Mat_mem_U21O : qMap2Mat ∈ U21O 2 := fun i j ↦ by
  rw [qMap2Mat_mat]
  fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]

/-- Projective projection of `qMap2Mat` equals `qMap2`. -/
@[simp] theorem mk_qMap2Mat : PU21.mk qMap2Mat = qMap2 := by
  rw [qMap2Mat_def, qMap2_def, map_mul, map_mul, r2Heis2_coe]

/-- `qMap2` belongs to the Picard modular group $\Gamma_2 = \mathrm{PU}(2, 1; \mathcal{O}_2)$. -/
theorem qMap2_mem_picardModularGroup : qMap2 ∈ PicardModularGroup 2 :=
  ⟨qMap2Mat, qMap2Mat_mem_U21O, mk_qMap2Mat⟩

private lemma mat_qMap2Mat_two_zero_ne_zero : U21.mat qMap2Mat 2 0 ≠ 0 := by
  rw [qMap2Mat_mat]; norm_num

private lemma isometricCenter_qMap2Mat : isometricCenter qMap2Mat = ⟨1, 0⟩ := by
  rw [isometricCenter_def, qMap2Mat_mat]
  exact Heisenberg.ext (by norm_num) (by norm_num)

private lemma isometricRadius_qMap2Mat : isometricRadius qMap2Mat = 1 := by
  rw [isometricRadius_def, qMap2Mat_mat]; norm_num

/-- The open spinal interior of `qMap2` coincides with the open Cygan ball of radius $1$ centered
at $(1, 0) \in \mathcal{N}$. -/
theorem openSpinalInterior_qMap2_eq : openSpinalInterior qMap2 = openCyganBall ⟨1, 0⟩ 1 := by
  rw [openSpinalInterior_eq_openCyganBall mk_qMap2Mat mat_qMap2Mat_two_zero_ne_zero,
    isometricCenter_qMap2Mat, isometricRadius_qMap2Mat]

/-- The neighboring spinal sphere $\mathcal{S}_1 = \partial_\infty \mathcal{B}_1$ of `qMap2` in
Heisenberg coordinates. -/
noncomputable def spinalS1 : Set Heisenberg := spinalSphere qMap2

theorem spinalS1_def : spinalS1 = spinalSphere qMap2 := rfl

/-- Explicit Heisenberg-coordinate equation
$\||\zeta - 1|^2 + i t + 2 i\,\mathrm{Im}\,\zeta\| = 1$ for membership in `spinalS1`. -/
@[simp, grind =] theorem mem_spinalS1_iff {p : Heisenberg} :
    p ∈ spinalS1 ↔
      ‖((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.t : ℂ) +
        2 * Complex.I * (p.zeta.im : ℂ)‖ = 1 := by
  rw [spinalS1_def, spinalSphere_eq_cyganSphere mk_qMap2Mat mat_qMap2Mat_two_zero_ne_zero,
    Set.mem_ofPred_eq, isometricCenter_qMap2Mat, isometricRadius_qMap2Mat, cyganDist_def,
    Real.sqrt_eq_iff_eq_sq (cyganSqDist_nonneg _ _) zero_le_one, one_pow, cyganSqDist_eq]
  have him : ((1 : ℂ) * star p.zeta).im = -p.zeta.im := by simp
  suffices ((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p.t - 0 - 2 * ((1 : ℂ) * star p.zeta).im : ℝ) : ℂ) =
      ((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) + Complex.I * (p.t : ℂ) +
        2 * Complex.I * (p.zeta.im : ℂ) by rw [this]
  rw [sub_zero, him]; push_cast; ring

private lemma abs_lt_iff_sq_lt {x b : ℝ} (hb : 0 < b) :
    (-b < x ∧ x < b) ↔ x ^ 2 < b ^ 2 := by
  rw [← abs_lt, sq_lt_sq, abs_of_pos hb]

/-- Exact characterization of points along the vertical line $\zeta = 1 - \frac{i\sqrt{2}}{2}$
(containing the vertical edge $(v_1^+, v_1^-)$ of $\mathbf{\Sigma}_2$) that lie in the intersection
of the open spinal interiors of $I_0$ and `qMap2`:
$\sqrt{2} - \frac{\sqrt{3}}{2} < t < \frac{\sqrt{7}}{2}$. -/
theorem edge_v1_mem_openS0_inter_openS1_iff (t : ℝ) :
    (⟨1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2, t⟩ : Heisenberg) ∈
      openSpinalInterior (PU21.mk I0) ∩ openSpinalInterior qMap2 ↔
      Real.sqrt 2 - Real.sqrt 3 / 2 < t ∧ t < Real.sqrt 7 / 2 := by
  set ζ₁ : ℂ := 1 - Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) / 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hζ₁_re : ζ₁.re = 1 := by
    change (1 - (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ)).re = 1
    rw [Complex.sub_re, Complex.div_ofReal_re]; simp
  have hζ₁_im : ζ₁.im = -Real.sqrt 2 / 2 := by
    change (1 - (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ)).im = _
    rw [Complex.sub_im, Complex.div_ofReal_im]; simp; ring
  have hnorm0 : ‖ζ₁‖ ^ 2 = 3 / 2 := by
    rw [norm_sq_eq_re_im, hζ₁_re, hζ₁_im]; linear_combination (1 / 4) * hsq2
  have hnorm1 : ‖ζ₁ - 1‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_eq_re_im, Complex.sub_re, Complex.sub_im, hζ₁_re, hζ₁_im, Complex.one_re,
      Complex.one_im]
    linear_combination (1 / 4) * hsq2
  have hS0 : (⟨ζ₁, t⟩ : Heisenberg) ∈ openSpinalInterior (PU21.mk I0) ↔
      -(Real.sqrt 7 / 2) < t ∧ t < Real.sqrt 7 / 2 := by
    rw [openSpinalInterior_I0_eq, mem_openCyganBall_iff_sq (Real.sqrt_pos.mpr two_pos)]
    simp only [sub_zero, star_zero, mul_zero, Complex.zero_im, add_zero, hnorm0, hsq2]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2),
      abs_lt_iff_sq_lt (by positivity : (0 : ℝ) < Real.sqrt 7 / 2)]
    have hre_c : (((3 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)).re = 3 / 2 := by simp
    have him_c : (((3 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
    rw [hre_c, him_c]
    constructor <;> intro h <;> nlinarith
  have hS1 : (⟨ζ₁, t⟩ : Heisenberg) ∈ openSpinalInterior qMap2 ↔
      Real.sqrt 2 - Real.sqrt 3 / 2 < t ∧ t < Real.sqrt 2 + Real.sqrt 3 / 2 := by
    rw [openSpinalInterior_qMap2_eq, mem_openCyganBall_iff_sq zero_lt_one]
    simp only [sub_zero, star_one, mul_one, hζ₁_im, hnorm1, one_pow]
    have hlin : t + 2 * (-Real.sqrt 2 / 2) = t - Real.sqrt 2 := by ring
    rw [hlin, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' zero_lt_one]
    have hre_c : (((1 / 2 : ℝ) : ℂ) + Complex.I * ((t - Real.sqrt 2 : ℝ) : ℂ)).re = 1 / 2 := by
      simp
    have him_c : (((1 / 2 : ℝ) : ℂ) + Complex.I * ((t - Real.sqrt 2 : ℝ) : ℂ)).im =
        t - Real.sqrt 2 := by simp
    rw [hre_c, him_c]
    have hiff := abs_lt_iff_sq_lt (x := t - Real.sqrt 2)
      (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)
    refine ⟨fun h ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
    · obtain ⟨hl, hr⟩ := hiff.mpr (by nlinarith)
      exact ⟨by linarith, by linarith⟩
    · have hlt := hiff.mp ⟨by linarith [hl], by linarith [hr]⟩; nlinarith [hlt]
  rw [Set.mem_inter_iff, hS0, hS1]
  have hlow : -(Real.sqrt 7 / 2) < Real.sqrt 2 - Real.sqrt 3 / 2 := by
    have h32 : Real.sqrt 3 / 2 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    linarith [show (0 : ℝ) < Real.sqrt 7 / 2 by positivity]
  have hhigh : Real.sqrt 7 / 2 < Real.sqrt 2 + Real.sqrt 3 / 2 := by
    have hprod : 0 ≤ Real.sqrt 2 * Real.sqrt 3 :=
      mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 3)
    nlinarith [hprod, Real.sqrt_nonneg 7, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨h3, h2⟩,
    fun ⟨h3, h2⟩ ↦ ⟨⟨lt_trans hlow h3, h2⟩, ⟨h3, lt_trans h2 hhigh⟩⟩⟩

end NeighboringSpinalSphere

/-! ### 4. Subdivision-Tree Covering of `prismSigma2` by Six Open Spinal Interiors -/

section PrismSpinalCover

private def prismTree2A : Convex.TetTree 6 :=
  .split 0 3 1 1 (.split 0 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1
    (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.split
    1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))) (.split 0
    3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 0))
    (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 0) (.split 1 2 1 1 (.leaf 1) (.leaf 0))) (.leaf 0)) (.split 2 3 1 1 (.split 0 2 1 1
    (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 5) (.leaf 0)))) (.leaf 0))))
    (.split 1 3 2 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 1) (.leaf 0)) (.leaf 0))) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.split 1 2 1 1
    (.leaf 0) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 5) (.leaf 0)))) (.leaf 0))))
    (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.split 2 3 1 1 (.split 0
    2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.leaf 5))) (.leaf 0)))) (.split 1 3 1 1 (.leaf 0)
    (.split 0 3 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 0) (.leaf 4)))))))

private def prismTree2B : Convex.TetTree 6 :=
  .split 0 3 1 1 (.split 0 2 2 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1
    (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.split
    1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))) (.split 0
    3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 0))
    (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 1) (.leaf 0)) (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.split 1 2 1 1
    (.leaf 0) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 2) (.leaf 0)))) (.leaf 0)))))
    (.split 1 3 1 2 (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1
    (.split 1 3 1 1 (.leaf 1) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.split
    2 3 1 1 (.split 1 2 1 1 (.leaf 0) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 2) (.leaf
    0)))) (.leaf 0)))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0)
    (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.leaf 2))) (.leaf 0))))
    (.split 0 3 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 0) (.leaf 4))))))

private def prismTree2C : Convex.TetTree 6 :=
  .split 0 3 1 1 (.split 0 2 1 2 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1
    (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf
    0)) (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 1)) (.leaf 0))) (.split 2 3 1 1 (.split
    1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 1) (.leaf 0)))
    (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 0) (.leaf 2))
    (.leaf 0)))) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 1) (.leaf 0)) (.leaf 0)))) (.split 1 3 1
    1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 1) (.leaf
    0)) (.leaf 0))) (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 1) (.leaf 0)) (.leaf 0))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1
    (.leaf 0) (.leaf 2))) (.leaf 0)))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1
    (.leaf 0) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.leaf 2)) (.leaf 0)))) (.split 0 3 1 1
    (.leaf 0) (.split 1 3 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 0) (.leaf 4))))))

private def cover2BallParams : Fin 6 → ℤ × ℤ × ℤ × ℕ
  | 0 => (0, 0, 0, 4) | 1 => (4, 0, 0, 1) | 2 => (4, 0, 8, 1)
  | 3 => (4, 0, -8, 1) | 4 => (-4, 0, 0, 1) | 5 => (-4, 0, -8, 1)

private def cover2Pred (idx : Fin 6) (den : ℕ) (p : ℤ × ℤ × ℤ) : Bool :=
  let b := cover2BallParams idx
  checkCyganBallGrid 2 b.1 b.2.1 b.2.2.1 b.2.2.2 den p

private noncomputable def cover2Center : Fin 6 → Heisenberg
  | 0 => ⟨0, 0⟩ | 1 => ⟨1, 0⟩ | 2 => ⟨1, 2 * Real.sqrt 2⟩
  | 3 => ⟨1, -2 * Real.sqrt 2⟩ | 4 => ⟨-1, 0⟩ | 5 => ⟨-1, -2 * Real.sqrt 2⟩

private noncomputable def cover2Radius : Fin 6 → ℝ
  | 0 => Real.sqrt 2
  | _ => 1

private lemma checkPrismTrees_prism2 :
    Convex.checkPrismTrees cover2Pred 2 (2, -1, -2) (2, 1, -2) (-2, 1, -2) (0, 0, 4)
      prismTree2A prismTree2B prismTree2C = true := by decide

private lemma cover2Radius_pos (idx : Fin 6) : 0 < cover2Radius idx := by
  fin_cases idx
  · exact Real.sqrt_pos.mpr two_pos
  all_goals exact zero_lt_one

private lemma cover2Radius_pow_four (idx : Fin 6) :
    cover2Radius idx ^ 4 = ((cover2BallParams idx).2.2.2 : ℝ) := by
  fin_cases idx
  · change Real.sqrt 2 ^ 4 = (4 : ℝ)
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  all_goals norm_num [cover2Radius, cover2BallParams]

private lemma cover2Center_eq (idx : Fin 6) :
    let b := cover2BallParams idx
    (⟨((b.1 : ℝ) + (b.2.1 : ℝ) * Complex.I * ((Real.sqrt (2 : ℕ) : ℝ) : ℂ)) / 4,
      (b.2.2.1 : ℝ) * Real.sqrt (2 : ℕ) / 4⟩ : Heisenberg) = cover2Center idx := by
  fin_cases idx <;> dsimp [cover2BallParams, cover2Center] <;>
    exact Heisenberg.ext (by norm_num) (by push_cast; ring)

private lemma evalScaledPoint_mem_cover2_of_pred (idx : Fin 6) (den : ℕ) (p : ℤ × ℤ × ℤ)
    (hden : 0 < den) (hchk : cover2Pred idx den p = true) :
    Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) den p ∈
      { x : ℂ × ℝ | ⟨x.1, x.2⟩ ∈ openCyganBall (cover2Center idx) (cover2Radius idx) } := by
  have hmem := evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid
    (cover2Radius_pos idx) (cover2Radius_pow_four idx) hden hchk
  dsimp only at hmem
  rwa [cover2Center_eq idx] at hmem

private lemma evalScaledPoint_two_eq (a b c : ℤ) :
    Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (a, b, c) =
      (((a : ℂ) + (b : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) / 2,
        (c : ℝ) * Real.sqrt 2 / 2) := by
  rw [Convex.evalScaledPoint_def, quadBasis0_def, quadBasis1_def, quadBasis2_def]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_zero, add_zero, Complex.real_smul]
    push_cast; ring
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, zero_add]
    push_cast; ring

private lemma tHeis2_inv_smul (p : Heisenberg) :
    tHeis2⁻¹ • p = ⟨p.zeta, p.t - 2 * Real.sqrt 2⟩ := by
  apply inv_smul_eq_iff.mpr
  rw [tHeis2_smul]
  exact Heisenberg.ext rfl (by dsimp; ring)

private lemma cover2_ball_eq_spinal (idx : Fin 6) :
    openCyganBall (cover2Center idx) (cover2Radius idx) =
      match idx with
      | 0 => openSpinalInterior (PU21.mk I0)
      | 1 => openSpinalInterior qMap2
      | 2 => tHeis2 • openSpinalInterior qMap2
      | 3 => tHeis2⁻¹ • openSpinalInterior qMap2
      | 4 => r1Heis2 • openSpinalInterior qMap2
      | 5 => (tHeis2⁻¹ * r1Heis2) • openSpinalInterior qMap2 := by
  fin_cases idx <;> dsimp only [cover2Center, cover2Radius]
  · exact openSpinalInterior_I0_eq.symm
  · exact openSpinalInterior_qMap2_eq.symm
  · rw [openSpinalInterior_qMap2_eq, smul_openCyganBall, tHeis2_smul]
    congr 1; exact Heisenberg.ext rfl (by dsimp; ring)
  · rw [openSpinalInterior_qMap2_eq, smul_openCyganBall, tHeis2_inv_smul]
    congr 1; exact Heisenberg.ext rfl (by dsimp; ring)
  · rw [openSpinalInterior_qMap2_eq, smul_openCyganBall, r1Heis2_smul]; rfl
  · rw [openSpinalInterior_qMap2_eq, smul_openCyganBall, mul_smul, r1Heis2_smul, tHeis2_inv_smul]
    congr 1; exact Heisenberg.ext rfl (by dsimp; ring)

/-- Every point of the fundamental prism $\mathbf{\Sigma}_2$ lies in the union of the open spinal
interiors of $I_0$, `qMap2`, and the four stabilizer translates of `qMap2` by $T^{(2)}$,
$(T^{(2)})^{-1}$, $R_1^{(2)}$, and $(T^{(2)})^{-1} R_1^{(2)}$. -/
theorem prismSigma2_subset_spinalCover2 :
    prismSigma2 ⊆
      openSpinalInterior (PU21.mk I0) ∪
      openSpinalInterior qMap2 ∪
      tHeis2 • openSpinalInterior qMap2 ∪
      tHeis2⁻¹ • openSpinalInterior qMap2 ∪
      r1Heis2 • openSpinalInterior qMap2 ∪
      (tHeis2⁻¹ * r1Heis2) • openSpinalInterior qMap2 := by
  intro p hp
  have hp_vert : (p.zeta, p.t) ∈
      Convex.verticalPrismSet
        (Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (2, -1, -2))
        (Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (2, 1, -2))
        (Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (-2, 1, -2))
        (Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (0, 0, 4)) := by
    have hb0 : Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (2, -1, -2) =
        prismBase2A := by rw [evalScaledPoint_two_eq, prismBase2A_def]; ext <;> (push_cast; ring)
    have hb1 : Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (2, 1, -2) =
        prismBase2B := by rw [evalScaledPoint_two_eq, prismBase2B_def]; ext <;> (push_cast; ring)
    have hb2 : Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (-2, 1, -2) =
        prismBase2C := by rw [evalScaledPoint_two_eq, prismBase2C_def]; ext <;> (push_cast; ring)
    have hdel : Convex.evalScaledPoint quadBasis0 (quadBasis1 2) (quadBasis2 2) 2 (0, 0, 4) =
        prismDelta2 := by rw [evalScaledPoint_two_eq, prismDelta2_def]; ext <;> (push_cast; ring)
    rw [hb0, hb1, hb2, hdel]; exact mem_prismSigma2_iff.mp hp
  have hcov := Convex.verticalPrismSet_subset_iUnion_of_checkPrismTrees
    (fun idx ↦ convex_openCyganBall (cover2Center idx) (cover2Radius idx))
    evalScaledPoint_mem_cover2_of_pred checkPrismTrees_prism2 hp_vert
  obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hcov
  change p ∈ openCyganBall (cover2Center idx) (cover2Radius idx) at hidx
  rw [cover2_ball_eq_spinal idx] at hidx
  fin_cases idx
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hidx))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hidx))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hidx)))
  · exact Or.inl (Or.inl (Or.inr hidx))
  · exact Or.inl (Or.inr hidx)
  · exact Or.inr hidx

/-- Six-element finite family of elements of $\Gamma_2$ whose open spinal interiors cover the
fundamental prism $\mathbf{\Sigma}_2$. -/
noncomputable def spinalCover2Generators : Set PU21 :=
  {PU21.mk I0, qMap2, qMap2 * (tHeis2 : PU21)⁻¹, qMap2 * (tHeis2 : PU21),
    qMap2 * (r1Heis2 : PU21)⁻¹, qMap2 * ((tHeis2⁻¹ * r1Heis2 : IsomHeisenberg) : PU21)⁻¹}

theorem spinalCover2Generators_def :
    spinalCover2Generators =
      {PU21.mk I0, qMap2, qMap2 * (tHeis2 : PU21)⁻¹, qMap2 * (tHeis2 : PU21),
        qMap2 * (r1Heis2 : PU21)⁻¹,
        qMap2 * ((tHeis2⁻¹ * r1Heis2 : IsomHeisenberg) : PU21)⁻¹} := rfl

private lemma r1Heis2Mat_mem_U21O : r1Heis2Mat ∈ U21O 2 := fun i j ↦ by
  rw [r1Heis2Mat_mat]; fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]

private lemma tHeis2Mat_mem_U21O : tHeis2Mat ∈ U21O 2 := fun i j ↦ by
  rw [tHeis2Mat_mat]
  have hgen : Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) ∈ quadIntSubring 2 := by
    have hq := quadGen_of_mod_four_ne_three (d := 2) (by decide)
    norm_num at hq; rw [← hq]; exact quadGen_mem_quadIntSubring 2
  fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem, hgen]

/-- Every element of `spinalCover2Generators` belongs to `PicardModularGroup 2`. -/
theorem spinalCover2Generators_subset_picardModularGroup :
    spinalCover2Generators ⊆ PicardModularGroup 2 := by
  have hr1 : (r1Heis2 : PU21) ∈ PicardModularGroup 2 := ⟨r1Heis2Mat, r1Heis2Mat_mem_U21O, rfl⟩
  have ht : (tHeis2 : PU21) ∈ PicardModularGroup 2 := ⟨tHeis2Mat, tHeis2Mat_mem_U21O, rfl⟩
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact mk_I0_mem_picardModularGroup 2
  · exact qMap2_mem_picardModularGroup
  · exact mul_mem qMap2_mem_picardModularGroup (inv_mem ht)
  · exact mul_mem qMap2_mem_picardModularGroup ht
  · exact mul_mem qMap2_mem_picardModularGroup (inv_mem hr1)
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem qMap2_mem_picardModularGroup (inv_mem (mul_mem (inv_mem ht) hr1))

/-- Indexed-union form of the spinal-sphere covering of $\mathbf{\Sigma}_2$ over
`spinalCover2Generators`, ready for `picardModularGroup_eq_closure_of_spinal_cover`. -/
theorem prismSigma2_subset_iUnion_openSpinalInterior :
    prismSigma2 ⊆ ⋃ h ∈ spinalCover2Generators, openSpinalInterior h := by
  intro p hp
  have hmem := prismSigma2_subset_spinalCover2 hp
  rw [smul_openSpinalInterior, smul_openSpinalInterior, smul_openSpinalInterior,
    smul_openSpinalInterior] at hmem
  simp only [Subgroup.coe_inv, inv_inv] at hmem
  rw [Set.mem_iUnion₂]
  rcases hmem with ((((h0 | h1) | h2) | h3) | h4) | h5
  · exact ⟨PU21.mk I0, by simp [spinalCover2Generators_def], h0⟩
  · exact ⟨qMap2, by simp [spinalCover2Generators_def], h1⟩
  · exact ⟨qMap2 * (tHeis2 : PU21)⁻¹, by simp [spinalCover2Generators_def], h2⟩
  · exact ⟨qMap2 * (tHeis2 : PU21), by simp [spinalCover2Generators_def], h3⟩
  · exact ⟨qMap2 * (r1Heis2 : PU21)⁻¹, by simp [spinalCover2Generators_def], h4⟩
  · refine ⟨qMap2 * ((tHeis2⁻¹ * r1Heis2 : IsomHeisenberg) : PU21)⁻¹,
      by simp [spinalCover2Generators_def], ?_⟩
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h5

end PrismSpinalCover

end Papers.arxiv_1006_3331
