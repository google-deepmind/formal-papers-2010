module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular
public import Papers.arxiv_1006_3331.Stabilizers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spinal Sphere Cover of the Fundamental Prism for $\mathcal{O}_7$

This module constructs $Q = I_0 R_2^{(7)} I_0 \in \mathrm{PU}(2, 1; \mathcal{O}_7)$ and its
$\mathrm{U}(2, 1; \mathcal{O}_7)$ lift, computes the Cygan centers, radii, and Heisenberg equations
of $\mathcal{S}_2 = \partial_{\infty} \mathcal{B}_{Q^{-1}}$ and $\mathcal{S}_3 =
\partial_{\infty} \mathcal{B}_Q$, and proves that $\mathbf{\Sigma}_7$ is covered by the seven open
spinal balls $\mathcal{S}_0$, $\mathcal{S}_2$, $R_2^{(7)}(\mathcal{S}_0)$,
$(R_2^{(7)})^{-1}(\mathcal{S}_0)$, $(R_2^{(7)})^{-1}(\mathcal{S}_3)$,
$R_3^{(7)} R_2^{(7)}(\mathcal{S}_3)$, and $R_1^{(7)} R_3^{(7)} R_2^{(7)}(\mathcal{S}_3)$.

## Main declarations

- **Map $Q = I_0 R_2^{(7)} I_0$ and spinal spheres $\mathcal{S}_2, \mathcal{S}_3$**:
  `Papers.arxiv_1006_3331.qMap7Mat`, `Papers.arxiv_1006_3331.qMap7`,
  `Papers.arxiv_1006_3331.qMap7Mat_mat`, `Papers.arxiv_1006_3331.mk_qMap7Mat`,
  `Papers.arxiv_1006_3331.qMap7Mat_mem_U21O`,
  `Papers.arxiv_1006_3331.qMap7_mem_picardModularGroup`,
  `Papers.arxiv_1006_3331.spinalS2Seven`,
  `Papers.arxiv_1006_3331.spinalS3Seven`,
  `Papers.arxiv_1006_3331.openSpinalInterior_qMap7_eq`,
  `Papers.arxiv_1006_3331.openSpinalInterior_qMap7_inv_eq`,
  `Papers.arxiv_1006_3331.mem_spinalS2Seven_iff`,
  `Papers.arxiv_1006_3331.mem_spinalS3Seven_iff`.
- **Spinal-ball covering of $\mathbf{\Sigma}_7$**:
  `Papers.arxiv_1006_3331.prismSigma7_subset_spinalCover7`,
  `Papers.arxiv_1006_3331.spinalCover7Generators`,
  `Papers.arxiv_1006_3331.spinalCover7Generators_subset_picardModularGroup`,
  `Papers.arxiv_1006_3331.prismSigma7_subset_iUnion_openSpinalInterior`.
- **Statement discrepancy witnesses**:
  `Papers.arxiv_1006_3331.unsignedQMap7Matrix_not_unitary`,
  `Papers.arxiv_1006_3331.v4Minus7_not_mem_swapped_spinalCover7`,
  `Papers.arxiv_1006_3331.mem_r2Heis7_smul_spinalSphere_I0_iff`,
  `Papers.arxiv_1006_3331.mem_r2Heis7_inv_smul_spinalSphere_I0_iff`,
  `Papers.arxiv_1006_3331.origin_not_on_rhs_four_r2Heis7_S0`.

## Source correspondence

- Section 5.2 (`arXiv:1006.3331v2`, `generators-version.tex`,
  lines 732–855): definition of $Q = I_0 R_2^{(7)} I_0$, spinal sphere Eqs. (5.4) and (5.5),
  stabilizer translates of $\mathcal{S}_0$ and $\mathcal{S}_3$, and Proposition 5.2 (covering of
  $\mathbf{\Sigma}_7$ by seven open spinal balls).

## Formalization Notes

- In `arXiv:1006.3331v2`, Section 5.2 (lines 740–744), the displayed matrix
  `[[1, 0, 0], [1, 1, 0], [\bar{\omega}_7, 1, 1]]` for $Q = I_0 R_2^{(7)} I_0$ omits the minus
  signs in rows $1$ and $2$ and does not preserve $J_{2,1}$ (`unsignedQMap7Matrix_not_unitary`); the
  actual product is `[[1, 0, 0], [-1, -1, 0], [-\bar{\omega}_7, -1, 1]]` (`qMap7Mat_mat`).
- In `arXiv:1006.3331v2`, Section 5.2 (lines 746–748), prose assigns $\mathcal{B}_2, \mathcal{B}_3$
  to $Q, Q^{-1}$ (writing $+i\sqrt{7}/4$ with $+\sqrt{7}/2$ for $Q^{-1}(\infty)$), whereas
  Eqs. (5.4)–(5.5) give the spinal spheres of $Q^{-1}$ and $Q$.
  Proposition 5.2 holds under Eqs. (5.4)–(5.5) (`prismSigma7_subset_spinalCover7`), while swapping
  $Q^{-1}$ and $Q$ leaves $v_4^- \in \mathbf{\Sigma}_7$ uncovered
  (`v4Minus7_not_mem_swapped_spinalCover7`).
- In `arXiv:1006.3331v2`, Section 5.2 (lines 756–757), the displayed equations for
  $R_2^{(7)}(\mathcal{S}_0)$ and $(R_2^{(7)})^{-1}(\mathcal{S}_0)$ write right-hand side $= 4$
  instead of the squared Cygan radius $= 2$ (cf. Eq. (5.1) on line 644); see
  `origin_not_on_rhs_four_r2Heis7_S0`, `mem_r2Heis7_smul_spinalSphere_I0_iff`, and
  `mem_r2Heis7_inv_smul_spinalSphere_I0_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate Matrix Pointwise

/-! ### 1. Map `Q = I₀ R₂⁽⁷⁾ I₀` and Spinal Spheres `S₂`, `S₃` -/

section QMapAndSpinalSpheres

private lemma I0Mat_entry (i j : Fin 3) :
    I0Mat i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma omega7_mem_quadIntSubring : omega7 ∈ quadIntSubring 7 := by
  have heq : omega7 = quadGen 7 := by
    rw [omega7_def, quadGen_of_mod_four_eq_three (by decide)]; norm_num
  exact heq ▸ quadGen_mem_quadIntSubring 7

private lemma entry_mem_O7 {z : ℂ}
    (hz : z = 0 ∨ z = 1 ∨ z = -1 ∨ z = omega7 ∨ z = star omega7 ∨ z = -star omega7) :
    z ∈ quadIntSubring 7 := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [zero_mem _, one_mem _, neg_mem (one_mem _), omega7_mem_quadIntSubring,
    star_mem_quadIntSubring omega7_mem_quadIntSubring,
    neg_mem (star_mem_quadIntSubring omega7_mem_quadIntSubring)]

private lemma norm_omega7 : ‖omega7‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg omega7), norm_sq_omega7]

private lemma omega7_ne_zero : omega7 ≠ 0 := fun h ↦ by
  have hn := norm_omega7; rw [h, norm_zero] at hn
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma omega7_mul_star : omega7 * star omega7 = 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sq_omega7]; norm_num

private lemma inv_omega7 : omega7⁻¹ = star omega7 / 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination omega7_mul_star / 2)

private lemma inv_star_omega7 : (star omega7)⁻¹ = omega7 / 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination omega7_mul_star / 2)

/-- Canonical `U21` matrix lift $I_0 R_2^{(7)} I_0$ of $Q$ for $d = 7$. -/
noncomputable def qMap7Mat : U21 := I0 * r2Heis7Mat * I0
/-- Projective transformation $Q = I_0 R_2^{(7)} I_0 \in \mathrm{PU}(2, 1)$ for $d = 7$. -/
noncomputable def qMap7 : PU21 := PU21.mk I0 * (r2Heis7 : PU21) * PU21.mk I0

theorem qMap7Mat_def : qMap7Mat = I0 * r2Heis7Mat * I0 := rfl
theorem qMap7_def : qMap7 = PU21.mk I0 * (r2Heis7 : PU21) * PU21.mk I0 := rfl

/-- Explicit $3 \times 3$ matrix entries of `qMap7Mat = I0 * r2Heis7Mat * I0`. -/
theorem qMap7Mat_mat : U21.mat qMap7Mat = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => -star omega7 | 2, 1 => -1 | 2, 2 => 1 := by
  rw [qMap7Mat_def, U21.mat_mul, U21.mat_mul, r2Heis7Mat_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, I0Mat_entry]

@[simp] theorem mk_qMap7Mat : PU21.mk qMap7Mat = qMap7 := by
  rw [qMap7Mat_def, qMap7_def, map_mul, map_mul, r2Heis7_coe]

/-- The matrix lift `qMap7Mat` has entries in $\mathcal{O}_7$, hence lies in `U21O 7`. -/
theorem qMap7Mat_mem_U21O : qMap7Mat ∈ U21O 7 := fun i j ↦ by
  rw [qMap7Mat_mat]; fin_cases i <;> fin_cases j <;> exact entry_mem_O7 (by simp)

/-- The projective transformation `qMap7` belongs to `PicardModularGroup 7`. -/
theorem qMap7_mem_picardModularGroup : qMap7 ∈ PicardModularGroup 7 :=
  ⟨qMap7Mat, qMap7Mat_mem_U21O, mk_qMap7Mat⟩

private lemma qMap7Mat_inv_mat : U21.mat qMap7Mat⁻¹ = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 0
    | 2, 0 => -omega7 | 2, 1 => -1 | 2, 2 => 1 := by
  rw [U21.inv_val_eq, qMap7Mat_mat]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply]

/-- Spinal sphere $\mathcal{S}_2 = \mathrm{spinalSphere}(Q^{-1})$ in `Heisenberg` for $d = 7$. -/
noncomputable def spinalS2Seven : Set Heisenberg := spinalSphere qMap7⁻¹
/-- Spinal sphere $\mathcal{S}_3 = \mathrm{spinalSphere}(Q)$ in `Heisenberg` for $d = 7$. -/
noncomputable def spinalS3Seven : Set Heisenberg := spinalSphere qMap7

theorem spinalS2Seven_def : spinalS2Seven = spinalSphere qMap7⁻¹ := rfl
theorem spinalS3Seven_def : spinalS3Seven = spinalSphere qMap7 := rfl

private lemma two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 :=
  (div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))).mpr (Real.mul_self_sqrt (by norm_num)).symm

private lemma openSpinalInterior_mk_I0_eq :
    openSpinalInterior (PU21.mk I0) = openCyganBall ⟨0, 0⟩ (Real.sqrt 2) := by
  rw [openSpinalInterior_eq_openCyganBall rfl (by simp [I0Mat_entry])]
  congr 1
  · rw [isometricCenter_def]; exact Heisenberg.ext (by simp [I0Mat_entry]) (by simp [I0Mat_entry])
  · simp [isometricRadius_def, I0Mat_entry]

private lemma spinalSphere_mk_I0_eq :
    spinalSphere (PU21.mk I0) = { h | cyganDist ⟨0, 0⟩ h = Real.sqrt 2 } := by
  rw [spinalSphere_eq_cyganSphere rfl (by simp [I0Mat_entry])]
  have hc : isometricCenter I0 = ⟨0, 0⟩ := by
    rw [isometricCenter_def]; exact Heisenberg.ext (by simp [I0Mat_entry]) (by simp [I0Mat_entry])
  rw [hc, show isometricRadius I0 = Real.sqrt 2 by simp [isometricRadius_def, I0Mat_entry]]

private lemma qMap7Mat_center_rad :
    U21.mat qMap7Mat 2 0 ≠ 0 ∧ isometricCenter qMap7Mat = ⟨star omega7 / 2, Real.sqrt 7 / 2⟩ ∧
      isometricRadius qMap7Mat = Real.sqrt (Real.sqrt 2) := by
  refine ⟨by rw [qMap7Mat_mat]; simp only [Matrix.of_apply]
             exact neg_ne_zero.mpr (star_ne_zero.mpr omega7_ne_zero), ?_, ?_⟩
  · rw [isometricCenter_def, qMap7Mat_mat]; apply Heisenberg.ext
    · simp only [Matrix.of_apply, star_neg, star_one, star_star, neg_div_neg_eq, one_div,
        inv_omega7]
    · simp only [Matrix.of_apply, star_one, star_neg, star_star, div_neg, one_div, inv_omega7]
      rw [star_omega7, div_div, show (2 : ℂ) * 2 = ((4 : ℝ) : ℂ) by norm_num, ← neg_div,
        Complex.div_ofReal_im]
      simp only [Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · rw [isometricRadius_def, qMap7Mat_mat]
    simp only [Matrix.of_apply, norm_neg, norm_star, norm_omega7, two_div_sqrt_two]

private lemma qMap7Mat_inv_center_rad :
    U21.mat qMap7Mat⁻¹ 2 0 ≠ 0 ∧ isometricCenter qMap7Mat⁻¹ = ⟨omega7 / 2, -Real.sqrt 7 / 2⟩ ∧
      isometricRadius qMap7Mat⁻¹ = Real.sqrt (Real.sqrt 2) := by
  refine ⟨by rw [qMap7Mat_inv_mat]; simp only [Matrix.of_apply]
             exact neg_ne_zero.mpr omega7_ne_zero, ?_, ?_⟩
  · rw [isometricCenter_def, qMap7Mat_inv_mat]; apply Heisenberg.ext
    · simp only [Matrix.of_apply, star_neg, star_one, neg_div_neg_eq, one_div, inv_star_omega7]
    · simp only [Matrix.of_apply, star_one, star_neg, div_neg, one_div, inv_star_omega7]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← neg_div, Complex.div_ofReal_im,
        Complex.neg_im, omega7_im]; ring
  · rw [isometricRadius_def, qMap7Mat_inv_mat]
    simp only [Matrix.of_apply, norm_neg, norm_omega7, two_div_sqrt_two]

/-- Explicit Cygan-ball description of `openSpinalInterior qMap7`: center
$(\overline{\omega}_7 / 2, \sqrt{7} / 2)$ and radius $2^{1/4} = \sqrt{\sqrt{2}}$. -/
theorem openSpinalInterior_qMap7_eq :
    openSpinalInterior qMap7 =
      openCyganBall ⟨star omega7 / 2, Real.sqrt 7 / 2⟩ (Real.sqrt (Real.sqrt 2)) := by
  obtain ⟨h20, hc, hr⟩ := qMap7Mat_center_rad
  rw [openSpinalInterior_eq_openCyganBall mk_qMap7Mat h20, hc, hr]

/-- Explicit Cygan-ball description of `openSpinalInterior qMap7⁻¹`: center
$(\omega_7 / 2, -\sqrt{7} / 2)$ and radius $2^{1/4} = \sqrt{\sqrt{2}}$. -/
theorem openSpinalInterior_qMap7_inv_eq :
    openSpinalInterior qMap7⁻¹ =
      openCyganBall ⟨omega7 / 2, -Real.sqrt 7 / 2⟩ (Real.sqrt (Real.sqrt 2)) := by
  obtain ⟨h20, hc, hr⟩ := qMap7Mat_inv_center_rad
  rw [openSpinalInterior_eq_openCyganBall (by rw [map_inv, mk_qMap7Mat]) h20, hc, hr]

private lemma cyganDist_eq_iff_norm_eq {ζ₀ : ℂ} {t₀ r : ℝ} (hr : 0 ≤ r) {h : Heisenberg} :
    cyganDist ⟨ζ₀, t₀⟩ h = r ↔
      ‖((‖h.zeta - ζ₀‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t - t₀ + 2 * (h.zeta * star ζ₀).im : ℝ) : ℂ)‖ = r ^ 2 := by
  rw [cyganDist_def, Real.sqrt_eq_iff_eq_sq (cyganSqDist_nonneg _ _) hr, cyganSqDist_eq]
  rw [show h.t - t₀ - 2 * (ζ₀ * star h.zeta).im = h.t - t₀ + 2 * (h.zeta * star ζ₀).im by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring]

/-- Heisenberg coordinate characterization of the spinal sphere `spinalS2Seven`. -/
@[simp, grind =] theorem mem_spinalS2Seven_iff {h : Heisenberg} :
    h ∈ spinalS2Seven ↔
      ‖((‖h.zeta - omega7 / 2‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t + Real.sqrt 7 / 2 + (star omega7 * h.zeta).im : ℝ) : ℂ)‖ =
        Real.sqrt 2 := by
  obtain ⟨h20, hc, hr⟩ := qMap7Mat_inv_center_rad
  rw [spinalS2Seven_def, spinalSphere_eq_cyganSphere (by rw [map_inv, mk_qMap7Mat]) h20, hc, hr,
    Set.mem_ofPred_eq, cyganDist_eq_iff_norm_eq (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg 2)]
  have h2 : (h.zeta * star (omega7 / 2)).im = (star omega7 * h.zeta).im / 2 := by
    rw [show h.zeta * star (omega7 / 2) = (star omega7 * h.zeta) / ((2 : ℝ) : ℂ) by
      rw [star_div₀]; norm_num; ring, Complex.div_ofReal_im]
  rw [show h.t - -Real.sqrt 7 / 2 + 2 * (h.zeta * star (omega7 / 2)).im =
    h.t + Real.sqrt 7 / 2 + (star omega7 * h.zeta).im by rw [h2]; ring]

/-- Heisenberg coordinate characterization of the spinal sphere `spinalS3Seven`. -/
@[simp, grind =] theorem mem_spinalS3Seven_iff {h : Heisenberg} :
    h ∈ spinalS3Seven ↔
      ‖((‖h.zeta - star omega7 / 2‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t - Real.sqrt 7 / 2 + (omega7 * h.zeta).im : ℝ) : ℂ)‖ =
        Real.sqrt 2 := by
  obtain ⟨h20, hc, hr⟩ := qMap7Mat_center_rad
  rw [spinalS3Seven_def, spinalSphere_eq_cyganSphere mk_qMap7Mat h20, hc, hr, Set.mem_ofPred_eq,
    cyganDist_eq_iff_norm_eq (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg 2)]
  have h2 : (h.zeta * star (star omega7 / 2)).im = (omega7 * h.zeta).im / 2 := by
    rw [show h.zeta * star (star omega7 / 2) = (omega7 * h.zeta) / ((2 : ℝ) : ℂ) by
      rw [star_div₀, star_star]; norm_num; ring, Complex.div_ofReal_im]
  rw [show 2 * (h.zeta * star (star omega7 / 2)).im = (omega7 * h.zeta).im by rw [h2]; ring]

end QMapAndSpinalSpheres

/-! ### 2. Covering of `prismSigma7` by Seven Open Spinal Balls -/

section SpinalCover7

private lemma smul_openCyganBall (S : IsomHeisenberg) (c : Heisenberg) (r : ℝ) :
    S • openCyganBall c r = openCyganBall (S • c) r := by
  ext h; rw [Set.mem_smul_set_iff_inv_smul_mem, mem_openCyganBall_iff, mem_openCyganBall_iff,
    ← cyganDist_smul S c (S⁻¹ • h), smul_inv_smul]

private lemma smul_cyganSphere (S : IsomHeisenberg) (c : Heisenberg) (r : ℝ) :
    S • { h : Heisenberg | cyganDist c h = r } = { h : Heisenberg | cyganDist (S • c) h = r } := by
  ext h; rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← cyganDist_smul S c (S⁻¹ • h), smul_inv_smul]

private lemma r2Heis7_inv_smul (p : Heisenberg) :
    r2Heis7⁻¹ • p = ⟨-p.zeta + 1, p.t + 2 * p.zeta.im - Real.sqrt 7⟩ := by
  have hinv : r2Heis7⁻¹ = tHeis7⁻¹ * r2Heis7 :=
    inv_eq_of_mul_eq_one_left (by rw [mul_assoc, ← sq, r2Heis7_sq_eq_T_7, inv_mul_cancel])
  have ht : ∀ q : Heisenberg, tHeis7⁻¹ • q = ⟨q.zeta, q.t - 2 * Real.sqrt 7⟩ := fun q ↦ by
    calc tHeis7⁻¹ • q = tHeis7⁻¹ • (tHeis7 • ⟨q.zeta, q.t - 2 * Real.sqrt 7⟩) := by
          congr 1; rw [tHeis7_smul]; exact Heisenberg.ext rfl (by ring)
      _ = ⟨q.zeta, q.t - 2 * Real.sqrt 7⟩ := inv_smul_smul tHeis7 _
  rw [hinv, mul_smul, r2Heis7_smul, ht]; exact Heisenberg.ext rfl (by ring)

private def cover7Params : Fin 7 → ℤ × ℤ × ℤ × ℕ :=
  ![(0, 0, 0, 4), (1, 1, -2, 2), (4, 0, 4, 4), (4, 0, -4, 4),
    (3, 1, -4, 2), (-1, 1, 2, 2), (1, -1, 2, 2)]

private noncomputable def cover7Center (idx : Fin 7) : Heisenberg :=
  let q := cover7Params idx
  ⟨((q.1 : ℝ) + (q.2.1 : ℝ) * Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4,
    (q.2.2.1 : ℝ) * Real.sqrt 7 / 4⟩

private noncomputable def cover7Radius (idx : Fin 7) : ℝ :=
  if (cover7Params idx).2.2.2 = 4 then Real.sqrt 2 else Real.sqrt (Real.sqrt 2)

private def checkCover7Pred (idx : Fin 7) (den : ℕ) (p : ℤ × ℤ × ℤ) : Bool :=
  let q := cover7Params idx
  checkCyganBallGrid 7 q.1 q.2.1 q.2.2.1 q.2.2.2 den p

private def prismTree7A : Convex.TetTree 7 :=
  .split 0 3 2 1 (.split 2 3 2 1 (.split 0 2 1 1 (.leaf 3) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf
    3) (.split 0 2 1 1 (.leaf 3) (.leaf 1))) (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf 1))
    (.leaf 1)))) (.leaf 3)) (.split 1 3 2 1 (.split 0 1 1 1 (.leaf 1) (.split 2 3 1 1 (.split 0 2
    1 1 (.split 1 3 1 1 (.leaf 3) (.leaf 1)) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 3) (.leaf 1))
    (.leaf 1))) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 4) (.leaf 1)) (.leaf 0)))) (.split 2 3 1 1
    (.split 2 3 1 1 (.leaf 1) (.leaf 0)) (.split 0 3 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 0)
    (.leaf 5)))))

private def prismTree7B : Convex.TetTree 7 :=
  .split 0 3 2 1 (.split 0 2 2 1 (.leaf 3) (.split 1 2 1 1 (.split 1 2 1 1 (.split 1 3 1 1 (.leaf
    4) (.leaf 0)) (.leaf 0)) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 0) (.leaf 2)) (.leaf 0))))
    (.split 1 3 1 2 (.split 1 2 1 1 (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0)
    (.split 1 3 1 1 (.leaf 4) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.leaf
    2))) (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 0) (.leaf 5)) (.leaf 5)))

private def prismTree7C : Convex.TetTree 7 :=
  .split 0 3 1 2 (.split 0 2 1 2 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf
    0)) (.leaf 0)) (.leaf 6)) (.leaf 2)) (.split 0 1 1 1 (.leaf 5) (.split 1 3 1 1 (.leaf 2)
    (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 2) (.split 2 3 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf 2)
    (.leaf 5)))) (.split 2 3 1 1 (.leaf 2) (.split 0 3 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf 2)
    (.leaf 5)))))))

private lemma checkPrismTrees7_eq_true :
    Convex.checkPrismTrees checkCover7Pred 4 (1, -1, -4) (3, 1, -4) (-1, 1, -4) (0, 0, 8)
      prismTree7A prismTree7B prismTree7C = true := by decide

private lemma sqrt_two_pow_four : Real.sqrt 2 ^ 4 = ((4 : ℕ) : ℝ) := by
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num

private lemma fourth_root_two_pow_four : Real.sqrt (Real.sqrt 2) ^ 4 = ((2 : ℕ) : ℝ) := by
  rw [show Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]; norm_num

private lemma evalScaledPoint_mem_cover7Ball {idx : Fin 7} {den : ℕ} (hden : 0 < den)
    {p : ℤ × ℤ × ℤ} (hchk : checkCover7Pred idx den p = true) :
    let pt := Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) den p
    (⟨pt.1, pt.2⟩ : Heisenberg) ∈ openCyganBall (cover7Center idx) (cover7Radius idx) := by
  fin_cases idx <;> (first
    | exact evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid (by positivity)
        sqrt_two_pow_four hden hchk
    | exact evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid (by positivity)
        fourth_root_two_pow_four hden hchk)

private lemma eval_prism7_grid (p : ℤ × ℤ × ℤ) :
    Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) 4 p =
      (((p.1 : ℝ) + (p.2.1 : ℝ) * Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4,
        (p.2.2 : ℝ) * Real.sqrt 7 / 4) := by
  rw [Convex.evalScaledPoint_def, quadBasis0_def, quadBasis1_def, quadBasis2_def]
  exact Prod.ext (by simp only [Prod.smul_fst, Prod.fst_add, smul_zero, add_zero,
    Complex.real_smul]; push_cast; ring)
    (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, zero_add]
        push_cast; ring)

private lemma half_star_omega7_im : (star omega7 / 2).im = -Real.sqrt 7 / 4 := by
  rw [star_omega7, div_div, show (2 : ℂ) * 2 = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma r3_mul_r2_smul_qMap7_center :
    (r3Heis7 * r2Heis7) • (⟨star omega7 / 2, Real.sqrt 7 / 2⟩ : Heisenberg) =
      ⟨(-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4, Real.sqrt 7 / 2⟩ := by
  rw [mul_smul, r2Heis7_smul, r3Heis7_smul]
  apply Heisenberg.ext (by dsimp only; rw [star_omega7, omega7_def]; ring)
  dsimp only; rw [half_star_omega7_im]
  have hprod : star omega7 * (-(star omega7 / 2) + 1) =
      (5 - Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / ((4 : ℝ) : ℂ) := by
    have hsq : (Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) ^ 2 = -7 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [star_omega7]; norm_num; linear_combination -hsq / 8
  rw [hprod, Complex.div_ofReal_im]
  simp only [Complex.sub_im, Complex.im_ofNat, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma mem_openCyganBall_of_eq {h c₁ c₂ : Heisenberg} {r₁ r₂ : ℝ}
    (hh : h ∈ openCyganBall c₁ r₁) (hc : c₁ = c₂) (hr : r₁ = r₂) : h ∈ openCyganBall c₂ r₂ :=
  hc ▸ hr ▸ hh

private lemma mem_spinalCover7_of_cover7Ball {idx : Fin 7} {h : Heisenberg}
    (hidx : h ∈ openCyganBall (cover7Center idx) (cover7Radius idx)) :
    h ∈ openSpinalInterior (PU21.mk I0) ∪ openSpinalInterior qMap7⁻¹ ∪
      r2Heis7 • openSpinalInterior (PU21.mk I0) ∪ r2Heis7⁻¹ • openSpinalInterior (PU21.mk I0) ∪
      r2Heis7⁻¹ • openSpinalInterior qMap7 ∪ (r3Heis7 * r2Heis7) • openSpinalInterior qMap7 ∪
      (r1Heis7 * r3Heis7 * r2Heis7) • openSpinalInterior qMap7 := by
  fin_cases idx
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))); rw [openSpinalInterior_mk_I0_eq]
    exact mem_openCyganBall_of_eq hidx
      (Heisenberg.ext (by simp [cover7Center, cover7Params]) (by simp [cover7Center, cover7Params]))
      rfl
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    rw [openSpinalInterior_qMap7_inv_eq]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params, omega7_def]; push_cast; ring)
      (by simp only [cover7Center, cover7Params]; push_cast; ring)) rfl
  · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    rw [openSpinalInterior_mk_I0_eq, smul_openCyganBall, r2Heis7_smul]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params]; push_cast; ring)
      (by simp only [cover7Center, cover7Params, Complex.zero_im]; push_cast; ring)) rfl
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    rw [openSpinalInterior_mk_I0_eq, smul_openCyganBall, r2Heis7_inv_smul]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params]; push_cast; ring)
      (by simp only [cover7Center, cover7Params, Complex.zero_im]; push_cast; ring)) rfl
  · refine Or.inl (Or.inl (Or.inr ?_))
    rw [openSpinalInterior_qMap7_eq, smul_openCyganBall, r2Heis7_inv_smul]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params, star_omega7]; push_cast; ring)
      (by simp only [cover7Center, cover7Params, half_star_omega7_im]; push_cast; ring)) rfl
  · refine Or.inl (Or.inr ?_)
    rw [openSpinalInterior_qMap7_eq, smul_openCyganBall, r3_mul_r2_smul_qMap7_center]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params]; push_cast; ring)
      (by simp only [cover7Center, cover7Params]; push_cast; ring)) rfl
  · refine Or.inr ?_
    rw [mul_assoc, mul_smul, openSpinalInterior_qMap7_eq, smul_openCyganBall,
      r3_mul_r2_smul_qMap7_center, smul_openCyganBall, r1Heis7_smul]
    exact mem_openCyganBall_of_eq hidx (Heisenberg.ext
      (by simp only [cover7Center, cover7Params]; push_cast; ring)
      (by simp only [cover7Center, cover7Params]; push_cast; ring)) rfl

/-- **Spinal-ball covering of $\mathbf{\Sigma}_7$**: the fundamental prism `prismSigma7` is
contained in the union of the seven open spinal interiors $\mathcal{S}_0$, $\mathcal{S}_2$,
$R_2^{(7)}(\mathcal{S}_0)$, $(R_2^{(7)})^{-1}(\mathcal{S}_0)$, $(R_2^{(7)})^{-1}(\mathcal{S}_3)$,
$R_3^{(7)} R_2^{(7)}(\mathcal{S}_3)$, and $R_1^{(7)} R_3^{(7)} R_2^{(7)}(\mathcal{S}_3)$. -/
theorem prismSigma7_subset_spinalCover7 :
    prismSigma7 ⊆
      openSpinalInterior (PU21.mk I0) ∪ openSpinalInterior qMap7⁻¹ ∪
      r2Heis7 • openSpinalInterior (PU21.mk I0) ∪ r2Heis7⁻¹ • openSpinalInterior (PU21.mk I0) ∪
      r2Heis7⁻¹ • openSpinalInterior qMap7 ∪ (r3Heis7 * r2Heis7) • openSpinalInterior qMap7 ∪
      (r1Heis7 * r3Heis7 * r2Heis7) • openSpinalInterior qMap7 := by
  intro h hh
  have hcov := Convex.verticalPrismSet_subset_iUnion_of_checkPrismTrees
    (S := fun idx ↦ { x : ℂ × ℝ |
      (⟨x.1, x.2⟩ : Heisenberg) ∈ openCyganBall (cover7Center idx) (cover7Radius idx) })
    (fun idx ↦ convex_openCyganBall (cover7Center idx) (cover7Radius idx))
    (fun _ _ _ hden hchk ↦ evalScaledPoint_mem_cover7Ball hden hchk) checkPrismTrees7_eq_true
  have hb0 : Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) 4 (1, -1, -4) =
      prismBase7A := by rw [eval_prism7_grid, prismBase7A_def]; apply Prod.ext <;> (push_cast; ring)
  have hb1 : Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) 4 (3, 1, -4) =
      prismBase7B := by rw [eval_prism7_grid, prismBase7B_def]; apply Prod.ext <;> (push_cast; ring)
  have hb2 : Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) 4 (-1, 1, -4) =
      prismBase7C := by rw [eval_prism7_grid, prismBase7C_def]; apply Prod.ext <;> (push_cast; ring)
  have hdel : Convex.evalScaledPoint quadBasis0 (quadBasis1 7) (quadBasis2 7) 4 (0, 0, 8) =
      prismDelta7 := by rw [eval_prism7_grid, prismDelta7_def]; apply Prod.ext <;> (push_cast; ring)
  rw [hb0, hb1, hb2, hdel] at hcov
  obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hcov (mem_prismSigma7_iff.mp hh))
  exact mem_spinalCover7_of_cover7Ball hidx

/-- Explicit 7-element set of elements of $\mathrm{PU}(2, 1; \mathcal{O}_7)$ whose open spinal
interiors cover `prismSigma7`. -/
noncomputable def spinalCover7Generators : Set PU21 :=
  {PU21.mk I0, qMap7⁻¹, PU21.mk I0 * (r2Heis7 : PU21)⁻¹, PU21.mk I0 * (r2Heis7 : PU21),
   qMap7 * (r2Heis7 : PU21), qMap7 * ((r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹,
   qMap7 * ((r1Heis7 : PU21) * (r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹}

theorem spinalCover7Generators_def :
    spinalCover7Generators =
      {PU21.mk I0, qMap7⁻¹, PU21.mk I0 * (r2Heis7 : PU21)⁻¹, PU21.mk I0 * (r2Heis7 : PU21),
       qMap7 * (r2Heis7 : PU21), qMap7 * ((r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹,
       qMap7 * ((r1Heis7 : PU21) * (r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹} := rfl

@[simp, grind =] theorem mem_spinalCover7Generators_iff {g : PU21} :
    g ∈ spinalCover7Generators ↔
      g = PU21.mk I0 ∨ g = qMap7⁻¹ ∨ g = PU21.mk I0 * (r2Heis7 : PU21)⁻¹ ∨
      g = PU21.mk I0 * (r2Heis7 : PU21) ∨ g = qMap7 * (r2Heis7 : PU21) ∨
      g = qMap7 * ((r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹ ∨
      g = qMap7 * ((r1Heis7 : PU21) * (r3Heis7 : PU21) * (r2Heis7 : PU21))⁻¹ := by
  rw [spinalCover7Generators_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every element of `spinalCover7Generators` belongs to `PicardModularGroup 7`. -/
theorem spinalCover7Generators_subset_picardModularGroup :
    spinalCover7Generators ⊆ PicardModularGroup 7 := by
  have hI0 := mk_I0_mem_picardModularGroup 7; have hQ := qMap7_mem_picardModularGroup
  have hR1 : (r1Heis7 : PU21) ∈ PicardModularGroup 7 := ⟨r1Heis7Mat, fun i j ↦ by
    rw [r1Heis7Mat_mat]; fin_cases i <;> fin_cases j <;> exact entry_mem_O7 (by simp),
    r1Heis7_coe.symm⟩
  have hR2 : (r2Heis7 : PU21) ∈ PicardModularGroup 7 := ⟨r2Heis7Mat, fun i j ↦ by
    rw [r2Heis7Mat_mat]; fin_cases i <;> fin_cases j <;> exact entry_mem_O7 (by simp),
    r2Heis7_coe.symm⟩
  have hR3 : (r3Heis7 : PU21) ∈ PicardModularGroup 7 := ⟨r3Heis7Mat, fun i j ↦ by
    rw [r3Heis7Mat_mat]; fin_cases i <;> fin_cases j <;> exact entry_mem_O7 (by simp),
    r3Heis7_coe.symm⟩
  intro g hg
  rcases mem_spinalCover7Generators_iff.mp hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hI0, inv_mem hQ, mul_mem hI0 (inv_mem hR2), mul_mem hI0 hR2, mul_mem hQ hR2,
    mul_mem hQ (inv_mem (mul_mem hR3 hR2)), mul_mem hQ (inv_mem (mul_mem (mul_mem hR1 hR3) hR2))]

/-- Indexed-union form of `prismSigma7_subset_spinalCover7` over `spinalCover7Generators`, matching
the covering hypothesis of `picardModularGroup_eq_closure_of_spinal_cover`. -/
theorem prismSigma7_subset_iUnion_openSpinalInterior :
    prismSigma7 ⊆ ⋃ g ∈ spinalCover7Generators, openSpinalInterior g := by
  intro h hh; have hmem := prismSigma7_subset_spinalCover7 hh
  rw [smul_openSpinalInterior r2Heis7, smul_openSpinalInterior r2Heis7⁻¹,
    smul_openSpinalInterior r2Heis7⁻¹, smul_openSpinalInterior (r3Heis7 * r2Heis7),
    smul_openSpinalInterior (r1Heis7 * r3Heis7 * r2Heis7)] at hmem
  simp only [Subgroup.coe_inv, Subgroup.coe_mul, inv_inv] at hmem
  rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
  exacts [Set.mem_iUnion₂.mpr ⟨_, mem_spinalCover7Generators_iff.mpr (Or.inl rfl), h0⟩,
    Set.mem_iUnion₂.mpr ⟨_, mem_spinalCover7Generators_iff.mpr (Or.inr (Or.inl rfl)), h1⟩,
    Set.mem_iUnion₂.mpr ⟨_, mem_spinalCover7Generators_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), h2⟩,
    Set.mem_iUnion₂.mpr
      ⟨_, mem_spinalCover7Generators_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h3⟩,
    Set.mem_iUnion₂.mpr
      ⟨_, mem_spinalCover7Generators_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h4⟩,
    Set.mem_iUnion₂.mpr ⟨_, mem_spinalCover7Generators_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h5⟩,
    Set.mem_iUnion₂.mpr ⟨_, mem_spinalCover7Generators_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), h6⟩]

end SpinalCover7

/-! ### 3. Statement Discrepancy Counterexamples and Sharp Repaired Equations -/

section DiscrepancyWitnesses

/-- The $3 \times 3$ matrix `[[1, 0, 0], [1, 1, 0], [star omega7, 1, 1]]` without minus signs on
rows $1$ and $2$ does not preserve the signature-$(2, 1)$ Hermitian matrix `J21`. -/
theorem unsignedQMap7Matrix_not_unitary :
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => star omega7 | 2, 1 => 1 | 2, 2 => 1
    Mᴴ * J21 * M ≠ J21 := by
  intro M h; have h01 := congrFun (congrFun h 0) 1
  simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply] at h01

private lemma v4Minus7_not_mem_openCyganBall_of_coords {c : Heisenberg} {r : ℝ}
    (c₀ c₁ c₂ : ℝ) (hr : 0 < r)
    (hz : c.zeta = ((c₀ : ℂ) + (c₁ : ℂ) * Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4)
    (ht : c.t = c₂ * Real.sqrt 7 / 4)
    (hle : 256 * r ^ 4 ≤
      ((-1 - c₀) ^ 2 + 7 * (1 - c₁) ^ 2) ^ 2 + 28 * (c₀ + c₁ - 2 * c₂ - 8) ^ 2) :
    v4Minus7 ∉ openCyganBall c r := by
  intro hmem
  have hre : c.zeta.re = c₀ / 4 := by
    rw [hz, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp
  have him : c.zeta.im = c₁ * Real.sqrt 7 / 4 := by
    rw [hz, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; simp [mul_assoc]
  have hv4 : v4Minus7 = ⟨(-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4, -Real.sqrt 7⟩ := rfl
  rw [hv4, show c = ⟨c.zeta, c.t⟩ from rfl, mem_openCyganBall_iff_sq hr,
    Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (pow_pos hr 2)] at hmem
  set ζ₄ : ℂ := (-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hre4 : ζ₄.re = -1 / 4 := by
    change ((-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / ((4 : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re]; simp
  have him4 : ζ₄.im = Real.sqrt 7 / 4 := by
    change ((-1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / ((4 : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im]; simp
  have hdiff : ‖ζ₄ - c.zeta‖ ^ 2 = ((-1 - c₀) ^ 2 + 7 * (1 - c₁) ^ 2) / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre4, him4, hre, him]
    linear_combination (1 - c₁) ^ 2 * hsq7 / 16
  have hlin : -Real.sqrt 7 - c.t + 2 * (ζ₄ * star c.zeta).im =
      (c₀ + c₁ - 2 * c₂ - 8) * Real.sqrt 7 / 8 := by
    have him_mul : (ζ₄ * star c.zeta).im = ζ₄.im * c.zeta.re - ζ₄.re * c.zeta.im := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [him_mul, hre4, him4, hre, him, ht]; ring
  have hnorm_re : ∀ a b : ℝ, (((a : ℂ) + Complex.I * (b : ℂ)).re) = a := fun a b ↦ by simp
  have hnorm_im : ∀ a b : ℝ, (((a : ℂ) + Complex.I * (b : ℂ)).im) = b := fun a b ↦ by simp
  dsimp only at hmem
  rw [hnorm_re, hnorm_im, hdiff, hlin, show (r ^ 2) ^ 2 = r ^ 4 by ring] at hmem
  linarith [show (((-1 - c₀) ^ 2 + 7 * (1 - c₁) ^ 2) / 16) ^ 2 +
      ((c₀ + c₁ - 2 * c₂ - 8) * Real.sqrt 7 / 8) ^ 2 =
      (((-1 - c₀) ^ 2 + 7 * (1 - c₁) ^ 2) ^ 2 + 28 * (c₀ + c₁ - 2 * c₂ - 8) ^ 2) / 256 by
    linear_combination (c₀ + c₁ - 2 * c₂ - 8) ^ 2 * hsq7 / 64]

private lemma r3_mul_r2_smul_qMap7_inv_center :
    (r3Heis7 * r2Heis7) • (⟨omega7 / 2, -Real.sqrt 7 / 2⟩ : Heisenberg) =
      ⟨(-1 + 3 * Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 4, 0⟩ := by
  have half_im : (omega7 / 2).im = Real.sqrt 7 / 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, omega7_im]; ring
  rw [mul_smul, r2Heis7_smul, r3Heis7_smul]
  apply Heisenberg.ext (by dsimp only; rw [omega7_def]; ring)
  dsimp only; rw [half_im]
  have hprod : star omega7 * (-(omega7 / 2) + 1) =
      (-1 - Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) := by
    have hsq : (Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) ^ 2 = -7 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [star_omega7, omega7_def]; norm_num; linear_combination hsq / 8
  rw [hprod, Complex.div_ofReal_im]
  simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- The prism vertex `v4Minus7` belongs to `prismSigma7` yet lies outside the 7-ball union obtained
by swapping `qMap7⁻¹` and `qMap7`. -/
theorem v4Minus7_not_mem_swapped_spinalCover7 :
    v4Minus7 ∈ prismSigma7 ∧
      v4Minus7 ∉
        openSpinalInterior (PU21.mk I0) ∪ openSpinalInterior qMap7 ∪
        r2Heis7 • openSpinalInterior (PU21.mk I0) ∪ r2Heis7⁻¹ • openSpinalInterior (PU21.mk I0) ∪
        r2Heis7⁻¹ • openSpinalInterior qMap7⁻¹ ∪
        (r3Heis7 * r2Heis7) • openSpinalInterior qMap7⁻¹ ∪
        (r1Heis7 * r3Heis7 * r2Heis7) • openSpinalInterior qMap7⁻¹ := by
  refine ⟨v4Minus7_mem_prismSigma7, ?_⟩
  rintro ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
  · rw [openSpinalInterior_mk_I0_eq] at h0
    exact v4Minus7_not_mem_openCyganBall_of_coords 0 0 0 (by positivity) (by simp) (by simp)
      (by rw [sqrt_two_pow_four]; norm_num) h0
  · rw [openSpinalInterior_qMap7_eq] at h1
    exact v4Minus7_not_mem_openCyganBall_of_coords 1 (-1) 2 (by positivity)
      (by dsimp only; rw [star_omega7]; push_cast; ring) (by dsimp only; ring)
      (by rw [fourth_root_two_pow_four]; norm_num) h1
  · rw [openSpinalInterior_mk_I0_eq, smul_openCyganBall, r2Heis7_smul] at h2
    exact v4Minus7_not_mem_openCyganBall_of_coords 4 0 4 (by positivity)
      (by dsimp only; push_cast; ring) (by simp) (by rw [sqrt_two_pow_four]; norm_num) h2
  · rw [openSpinalInterior_mk_I0_eq, smul_openCyganBall, r2Heis7_inv_smul] at h3
    exact v4Minus7_not_mem_openCyganBall_of_coords 4 0 (-4) (by positivity)
      (by dsimp only; push_cast; ring) (by dsimp only; simp only [Complex.zero_im]; ring)
      (by rw [sqrt_two_pow_four]; norm_num) h3
  · rw [openSpinalInterior_qMap7_inv_eq, smul_openCyganBall, r2Heis7_inv_smul] at h4
    have him2 : (omega7 / 2).im = Real.sqrt 7 / 4 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, omega7_im]; ring
    exact v4Minus7_not_mem_openCyganBall_of_coords 3 (-1) (-4) (by positivity)
      (by dsimp only; rw [omega7_def]; push_cast; ring) (by dsimp only; rw [him2]; ring)
      (by rw [fourth_root_two_pow_four]; norm_num) h4
  · rw [openSpinalInterior_qMap7_inv_eq, smul_openCyganBall, r3_mul_r2_smul_qMap7_inv_center] at h5
    exact v4Minus7_not_mem_openCyganBall_of_coords (-1) 3 0 (by positivity)
      (by dsimp only; push_cast; ring) (by simp) (by rw [fourth_root_two_pow_four]; norm_num) h5
  · rw [mul_assoc, mul_smul, openSpinalInterior_qMap7_inv_eq, smul_openCyganBall,
      r3_mul_r2_smul_qMap7_inv_center, smul_openCyganBall, r1Heis7_smul] at h6
    exact v4Minus7_not_mem_openCyganBall_of_coords 1 (-3) 0 (by positivity)
      (by dsimp only; push_cast; ring) (by simp) (by rw [fourth_root_two_pow_four]; norm_num) h6

/-- Exact Heisenberg coordinate characterization of the translated spinal sphere
$R_2^{(7)}(\mathcal{S}_0)$ (with squared Cygan radius $2$). -/
@[simp, grind =] theorem mem_r2Heis7_smul_spinalSphere_I0_iff {h : Heisenberg} :
    h ∈ r2Heis7 • spinalSphere (PU21.mk I0) ↔
      ‖((‖h.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t - Real.sqrt 7 + 2 * h.zeta.im : ℝ) : ℂ)‖ = 2 := by
  have hc : r2Heis7 • (⟨0, 0⟩ : Heisenberg) = ⟨1, Real.sqrt 7⟩ := by
    rw [r2Heis7_smul]; exact Heisenberg.ext (by simp) (by simp)
  rw [spinalSphere_mk_I0_eq, smul_cyganSphere, hc, Set.mem_ofPred_eq,
    cyganDist_eq_iff_norm_eq (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  simp only [star_one, mul_one]

/-- Exact Heisenberg coordinate characterization of the translated spinal sphere
$(R_2^{(7)})^{-1}(\mathcal{S}_0)$ (with squared Cygan radius $2$). -/
@[simp, grind =] theorem mem_r2Heis7_inv_smul_spinalSphere_I0_iff {h : Heisenberg} :
    h ∈ r2Heis7⁻¹ • spinalSphere (PU21.mk I0) ↔
      ‖((‖h.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t + Real.sqrt 7 + 2 * h.zeta.im : ℝ) : ℂ)‖ = 2 := by
  have hc : r2Heis7⁻¹ • (⟨0, 0⟩ : Heisenberg) = ⟨1, -Real.sqrt 7⟩ := by
    rw [r2Heis7_inv_smul]; exact Heisenberg.ext (by simp) (by simp)
  rw [spinalSphere_mk_I0_eq, smul_cyganSphere, hc, Set.mem_ofPred_eq,
    cyganDist_eq_iff_norm_eq (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  simp only [star_one, mul_one, sub_neg_eq_add]

/-- Concrete witness on $R_2^{(7)}(\mathcal{S}_0)$: $R_2^{(7)}$ maps $(0, 0)$ to the center
$(1, \sqrt{7})$ (where the Cygan squared-distance gauge vanishes), and maps
$(\sqrt{2}, 0) \in \mathcal{S}_0$ to a point of $R_2^{(7)}(\mathcal{S}_0)$ where
$\bigl\| \|\zeta - 1\|^2 + i(t - \sqrt{7} + 2\,\mathrm{Im}\,\zeta) \bigr\| = 2 \ne 4$. -/
theorem origin_not_on_rhs_four_r2Heis7_S0 :
    let c : Heisenberg := r2Heis7 • ⟨0, 0⟩
    let p : Heisenberg := r2Heis7 • ⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩
    c = ⟨1, Real.sqrt 7⟩ ∧
      ‖((‖c.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((c.t - Real.sqrt 7 + 2 * c.zeta.im : ℝ) : ℂ)‖ = 0 ∧
      p ∈ r2Heis7 • spinalSphere (PU21.mk I0) ∧
      ‖((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - Real.sqrt 7 + 2 * p.zeta.im : ℝ) : ℂ)‖ = 2 ∧
      ‖((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - Real.sqrt 7 + 2 * p.zeta.im : ℝ) : ℂ)‖ ≠ 4 := by
  intro c p
  have hc : c = ⟨1, Real.sqrt 7⟩ := by
    change r2Heis7 • (⟨0, 0⟩ : Heisenberg) = _
    rw [r2Heis7_smul]; exact Heisenberg.ext (by simp) (by simp)
  have hp_mem : p ∈ r2Heis7 • spinalSphere (PU21.mk I0) := by
    refine ⟨⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩, ?_, rfl⟩
    rw [spinalSphere_mk_I0_eq, Set.mem_ofPred_eq, cyganDist_eq_iff_norm_eq (Real.sqrt_nonneg 2),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hnorm : ‖((Real.sqrt 2 : ℝ) : ℂ) - 0‖ ^ 2 = 2 := by
      rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        Real.sq_sqrt (by norm_num)]
    simp only [hnorm, star_zero, mul_zero, Complex.zero_im, add_zero]; norm_num
  have hp_val : ‖((‖p.zeta - 1‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((p.t - Real.sqrt 7 + 2 * p.zeta.im : ℝ) : ℂ)‖ = 2 :=
    mem_r2Heis7_smul_spinalSphere_I0_iff.mp hp_mem
  refine ⟨hc, ?_, hp_mem, hp_val, by rw [hp_val]; norm_num⟩
  rw [hc]; simp

end DiscrepancyWitnesses

end Papers.arxiv_1006_3331
