module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular
public import Papers.arxiv_1006_3331.Presentations
public import Papers.arxiv_1006_3331.SpinalCover11
public import Papers.arxiv_1006_3331.SpinalCover2
public import Papers.arxiv_1006_3331.SpinalCover7

/-!
# Generators for the Euclidean Picard Modular Groups ($d = 2, 7, 11$)

This module completes the formalization of Section 4 of Tiehong Zhao, *Generators for the Euclidean
Picard Modular Groups* (`arXiv:1006.3331v2`). Combining the cusp-stabilizer generation theorems of
`Presentations.lean`, the fundamental-prism covering theorems of `Defs.lean`, the spinal-sphere
covering certificates of `SpinalCover2.lean`, `SpinalCover7.lean`, and `SpinalCover11.lean`, and
the cusp-reduction norm-descent criterion `picardModularGroup_eq_closure_of_spinal_cover`, we prove
that the five explicit transformations $I_0, R_1^{(d)}, R_2^{(d)}, R_3^{(d)}, T^{(d)}$ generate the
full Picard modular group $\mathrm{PU}(2, 1; \mathcal{O}_d)$ for $d \in \{2, 7, 11\}$.

We also establish the intrinsic maximal-radius characterization of images of $\mathcal{B}_0$ under
$(\Gamma_d)_\infty$, the ring-of-integers characterizations of $\mathcal{O}_2, \mathcal{O}_7,
\mathcal{O}_{11}$ inside $\mathbb{Q}(i\sqrt{d})$, the general containment of the analogous
five-element generator family in $\mathrm{PU}(2, 1; \mathcal{O}_d)$ for all $d \equiv 3 \pmod 4$,
and strict containment $(\Gamma_d)_\infty \subsetneq \mathrm{PU}(2, 1; \mathcal{O}_d)$.

## Main declarations

- **Ring of integers specializations**:
  `Papers.arxiv_1006_3331.mem_quadIntSubring_two_iff`,
  `Papers.arxiv_1006_3331.mem_quadIntSubring_seven_iff`,
  `Papers.arxiv_1006_3331.mem_quadIntSubring_eleven_iff`,
  `Papers.arxiv_1006_3331.mem_quadIntSubring_two_iff_rep`,
  `Papers.arxiv_1006_3331.mem_quadIntSubring_seven_iff_omega7`,
  `Papers.arxiv_1006_3331.mem_quadIntSubring_eleven_iff_omega11`.
- **Largest isometric spheres and affine convexity of Cygan balls (Prop. 4.1, Lemma 4.2)**:
  `Papers.arxiv_1006_3331.largest_isometricSphere_iff_smul_I0`,
  `Papers.arxiv_1006_3331.largest_isometricSphere_nonvacuity_I0`,
  `Papers.arxiv_1006_3331.largest_isometricSphere_nonmaximal_qMap2`,
  `Papers.arxiv_1006_3331.openCyganBall_affinely_convex`,
  `Papers.arxiv_1006_3331.closedCyganBall_affinely_convex`.
- **Headline generation theorems ($d = 2, 7, 11$)**:
  `Papers.arxiv_1006_3331.picardModularGroup_two_eq_closure`,
  `Papers.arxiv_1006_3331.picardModularGroup_two_eq_closure_mk`,
  `Papers.arxiv_1006_3331.picardModularGroup_seven_eq_closure`,
  `Papers.arxiv_1006_3331.picardModularGroup_seven_eq_closure_mk`,
  `Papers.arxiv_1006_3331.picardModularGroup_eleven_eq_closure`,
  `Papers.arxiv_1006_3331.picardModularGroup_eleven_eq_closure_mk`.
- **General $d \equiv 3 \pmod 4$ generator integrality and strict cusp containment**:
  `Papers.arxiv_1006_3331.heisGenerators_mem_picardStabInf_of_mod_four_eq_three`,
  `Papers.arxiv_1006_3331.mk_I0_notMem_picardStabInf`,
  `Papers.arxiv_1006_3331.picardStabInf_ssubset_picardModularGroup`.

## Source correspondence

- Section 4 (`arXiv:1006.3331v2`, `generators-version.tex`,
  lines 576–636): characterization of largest isometric spheres (Prop. 4.1, lines 584–592), affine
  convexity of Cygan balls (Lemma 4.2, lines 599–600), full generation of
  $\mathrm{PU}(2, 1; \mathcal{O}_d)$ for $d = 2$ (Thm. 4.3, lines 605–611), $d = 7$ (Thm. 4.4,
  lines 615–621), and $d = 11$ (Thm. 4.5, lines 626–631), and the integrality observation for
  $d \equiv 3 \pmod 4$ (Remark, lines 634–635).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix Pointwise

/-! ### 1. Ring-of-Integers Specializations for $d = 2, 7, 11$ -/

section RingOfIntegers

private lemma squarefree_small {d : ℕ} (hd : d = 2 ∨ d = 7 ∨ d = 11) : Squarefree d := by
  intro x ⟨k, hk⟩
  rw [Nat.isUnit_iff]
  by_cases hx3 : x ≤ 3
  · rcases eq_or_ne x 0 with rfl | _
    · omega
    rcases eq_or_ne x 1 with rfl | _
    · rfl
    rcases eq_or_ne x 2 with rfl | _
    · omega
    have hx3_eq : x = 3 := by omega
    subst hx3_eq; omega
  · have hx4 : 4 ≤ x := by omega
    have hsq : 16 ≤ x * x := Nat.mul_le_mul hx4 hx4
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    have h16 : 16 ≤ x * x * k := le_trans hsq (Nat.le_mul_of_pos_right _ (by omega))
    omega

private lemma squarefree_two : Squarefree (2 : ℕ) := squarefree_small (Or.inl rfl)
private lemma squarefree_seven : Squarefree (7 : ℕ) := squarefree_small (Or.inr (Or.inl rfl))
private lemma squarefree_eleven : Squarefree (11 : ℕ) := squarefree_small (Or.inr (Or.inr rfl))

/-- $\mathcal{O}_2 = \mathbb{Z}[i\sqrt{2}]$ is the ring of algebraic integers of
$\mathbb{Q}(i\sqrt{2})$. -/
theorem mem_quadIntSubring_two_iff {z : ℂ} :
    z ∈ quadIntSubring 2 ↔
      z ∈ IntermediateField.adjoin ℚ {Complex.I * ((Real.sqrt (2 : ℕ) : ℝ) : ℂ)} ∧
        IsIntegral ℤ z :=
  mem_quadIntSubring_iff_mem_adjoin_and_isIntegral (by decide) squarefree_two

/-- $\mathcal{O}_7 = \mathbb{Z}[\omega_7]$ is the ring of algebraic integers of
$\mathbb{Q}(i\sqrt{7})$. -/
theorem mem_quadIntSubring_seven_iff {z : ℂ} :
    z ∈ quadIntSubring 7 ↔
      z ∈ IntermediateField.adjoin ℚ {Complex.I * ((Real.sqrt (7 : ℕ) : ℝ) : ℂ)} ∧
        IsIntegral ℤ z :=
  mem_quadIntSubring_iff_mem_adjoin_and_isIntegral (by decide) squarefree_seven

/-- $\mathcal{O}_{11} = \mathbb{Z}[\omega_{11}]$ is the ring of algebraic integers of
$\mathbb{Q}(i\sqrt{11})$. -/
theorem mem_quadIntSubring_eleven_iff {z : ℂ} :
    z ∈ quadIntSubring 11 ↔
      z ∈ IntermediateField.adjoin ℚ {Complex.I * ((Real.sqrt (11 : ℕ) : ℝ) : ℂ)} ∧
        IsIntegral ℤ z :=
  mem_quadIntSubring_iff_mem_adjoin_and_isIntegral (by decide) squarefree_eleven

/-- Explicit $\mathbb{Z}$-basis representation of $\mathcal{O}_2 = \mathbb{Z}[i\sqrt{2}]$. -/
theorem mem_quadIntSubring_two_iff_rep {z : ℂ} :
    z ∈ quadIntSubring 2 ↔
      ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) := by
  have hq : quadGen 2 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) := by
    simpa using quadGen_of_mod_four_ne_three (d := 2) (by decide)
  rw [mem_quadIntSubring_iff, hq]

/-- Explicit $\mathbb{Z}$-basis representation of $\mathcal{O}_7 = \mathbb{Z}[\omega_7]$. -/
theorem mem_quadIntSubring_seven_iff_omega7 {z : ℂ} :
    z ∈ quadIntSubring 7 ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega7 := by
  have hq : quadGen 7 = omega7 := by
    simpa [omega7_def] using quadGen_of_mod_four_eq_three (d := 7) (by decide)
  rw [mem_quadIntSubring_iff, hq]

/-- Explicit $\mathbb{Z}$-basis representation of $\mathcal{O}_{11} = \mathbb{Z}[\omega_{11}]$. -/
theorem mem_quadIntSubring_eleven_iff_omega11 {z : ℂ} :
    z ∈ quadIntSubring 11 ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega11 := by
  have hq : quadGen 11 = omega11 := by
    simpa [omega11_def] using quadGen_of_mod_four_eq_three (d := 11) (by decide)
  rw [mem_quadIntSubring_iff, hq]

end RingOfIntegers

/-! ### 2. Intrinsic Characterization of Largest Isometric Spheres -/

section LargestIsometricSpheres

/-- For $G \in \mathrm{PU}(2, 1; \mathcal{O}_d)$ with $G(q_\infty) \ne q_\infty$, the isometric
sphere of $G$ attains the largest radius among all elements of $\mathrm{U}(2, 1; \mathcal{O}_d)$
not fixing $q_\infty$ if and only if it is the image of $\mathcal{B}_0$ under an element of
$(\Gamma_d)_\infty$. -/
theorem largest_isometricSphere_iff_smul_I0 {d : ℕ} {G : PU21}
    (hG : G ∈ PicardModularGroup d) (hne : G • qInf ≠ qInf) :
    (∃ M ∈ U21O d, PU21.mk M = G ∧
      ∀ N ∈ U21O d, U21.mat N 2 0 ≠ 0 → isometricRadius N ≤ isometricRadius M) ↔
      ∃ T ∈ picardStabInf d, isometricSphere G = T • isometricSphere (PU21.mk I0) := by
  rw [← exists_picardStabInf_smul_isometricSphere_I0_iff hG hne]
  have hI0_20 : U21.mat I0 2 0 = 1 := rfl
  have hI0_rad : isometricRadius I0 = Real.sqrt 2 := by
    rw [isometricRadius_def, hI0_20, norm_one, div_one]
  constructor
  · rintro ⟨M, hMO, rfl, hmax⟩
    have hM20 : U21.mat M 2 0 ≠ 0 := (PU21_mk_smul_qInf_ne_iff M).mp hne
    refine ⟨M, hMO, rfl, le_antisymm (isometricRadius_le_sqrt_two_of_mem_U21O hMO hM20) ?_⟩
    rw [← hI0_rad]
    exact hmax I0 (I0_mem_U21O d) (by rw [hI0_20]; exact one_ne_zero)
  · rintro ⟨M, hMO, hMK, hrad⟩
    refine ⟨M, hMO, hMK, fun N hNO hN20 ↦ ?_⟩
    rw [hrad]
    exact isometricRadius_le_sqrt_two_of_mem_U21O hNO hN20

/-- Non-vacuity witness for `largest_isometricSphere_iff_smul_I0`: for every $d$, `PU21.mk I0`
satisfies the standing hypotheses and realizes the maximal isometric-sphere radius $\sqrt{2}$. -/
theorem largest_isometricSphere_nonvacuity_I0 (d : ℕ) :
    PU21.mk I0 ∈ PicardModularGroup d ∧ PU21.mk I0 • qInf ≠ qInf ∧
      ∃ T ∈ picardStabInf d,
        isometricSphere (PU21.mk I0) = T • isometricSphere (PU21.mk I0) :=
  ⟨mk_I0_mem_picardModularGroup d, by rw [I0_qInf]; exact qInf_ne_qZero.symm,
    1, one_mem _, (one_smul PU21 _).symm⟩

/-- Sharpness witness for `largest_isometricSphere_iff_smul_I0`: `qMap2 ∈ PicardModularGroup 2`
moves $q_\infty$ and has isometric radius $1 < \sqrt{2}$, so its isometric sphere is not a
$(\Gamma_2)_\infty$-translate of $\mathcal{B}_0$. -/
theorem largest_isometricSphere_nonmaximal_qMap2 :
    qMap2 ∈ PicardModularGroup 2 ∧ qMap2 • qInf ≠ qInf ∧
      ¬∃ T ∈ picardStabInf 2, isometricSphere qMap2 = T • isometricSphere (PU21.mk I0) := by
  have h20 : U21.mat qMap2Mat 2 0 ≠ 0 := by rw [qMap2Mat_mat]; norm_num
  have hne : qMap2 • qInf ≠ qInf := by
    rw [← mk_qMap2Mat]; exact (PU21_mk_smul_qInf_ne_iff qMap2Mat).mpr h20
  refine ⟨qMap2_mem_picardModularGroup, hne, ?_⟩
  rw [← exists_picardStabInf_smul_isometricSphere_I0_iff qMap2_mem_picardModularGroup hne]
  rintro ⟨M, _, hMmk, hrad⟩
  have hqrad : isometricRadius qMap2Mat = 1 := by rw [isometricRadius_def, qMap2Mat_mat]; norm_num
  have hM20 : U21.mat M 2 0 ≠ 0 := (PU21_mk_smul_qInf_ne_iff M).mp (hMmk.symm ▸ hne)
  have heq : isometricRadius M = isometricRadius qMap2Mat :=
    isometricRadius_eq_of_isometricSphere_eq hMmk mk_qMap2Mat hM20 h20 rfl
  have hsq : (Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [← hrad, heq, hqrad]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Lemma 4.2** (open Cygan balls): every open Cygan ball in the Heisenberg group is affinely
convex in $(\zeta, t) \in \mathbb{C} \times \mathbb{R}$. -/
theorem openCyganBall_affinely_convex (c : Heisenberg) (r : ℝ) :
    Convex ℝ { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ openCyganBall c r } :=
  convex_openCyganBall c r

/-- **Lemma 4.2** (closed Cygan balls): every closed Cygan ball in the Heisenberg group is affinely
convex in $(\zeta, t) \in \mathbb{C} \times \mathbb{R}$. -/
theorem closedCyganBall_affinely_convex (c : Heisenberg) (r : ℝ) :
    Convex ℝ { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ closedCyganBall c r } :=
  convex_closedCyganBall c r

end LargestIsometricSpheres

/-! ### 3. Headline Generation Theorems for $\mathrm{PU}(2, 1; \mathcal{O}_d)$ ($d = 2, 7, 11$) -/

section MainGenerationTheorems

private lemma fiveGen_closure_eq_picardModularGroup {d : ℕ}
    {R1 R2 R3 T : IsomHeisenberg} {F : Set PU21} {fundDom : Set Heisenberg}
    (hStab : picardStabInf d =
      Subgroup.closure {(R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)})
    (hDom : ∀ p : Heisenberg, ∃ S : IsomHeisenberg,
      (S : PU21) ∈ picardStabInf d ∧ S • p ∈ fundDom)
    (hCov : fundDom ⊆ ⋃ g ∈ F, openSpinalInterior g)
    (hF_in_five : F ⊆ (Subgroup.closure
      {PU21.mk I0, (R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)} : Set PU21)) :
    PicardModularGroup d = Subgroup.closure
      {PU21.mk I0, (R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)} := by
  let S_inf : Set PU21 := {(R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)}
  let H5 : Subgroup PU21 :=
    Subgroup.closure {PU21.mk I0, (R1 : PU21), (R2 : PU21), (R3 : PU21), (T : PU21)}
  have hS_sub_H5 : S_inf ⊆ (H5 : Set PU21) := by
    rintro x (rfl | rfl | rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
  have hS_sub_P : S_inf ⊆ (PicardModularGroup d : Set PU21) := by
    have hle : Subgroup.closure S_inf ≤ PicardModularGroup d := by
      rw [← hStab]; exact fun _ hg ↦ hg.1
    exact Subgroup.subset_closure.trans hle
  have hH5_le : H5 ≤ PicardModularGroup d := by
    rw [Subgroup.closure_le]
    rintro x (rfl | hx)
    · exact mk_I0_mem_picardModularGroup d
    · exact hS_sub_P hx
  have hF_sub_P : F ⊆ PicardModularGroup d := hF_in_five.trans hH5_le
  have hgen := picardModularGroup_eq_closure_of_spinal_cover hStab.symm hF_sub_P hDom hCov
  refine le_antisymm ?_ hH5_le
  rw [← hgen, Subgroup.closure_le, Set.union_subset_iff]
  exact ⟨hS_sub_H5, hF_in_five⟩

/-- The Euclidean Picard modular group $\mathrm{PU}(2, 1; \mathcal{O}_2)$ over
$\mathcal{O}_2 = \mathbb{Z}[i\sqrt{2}]$ is generated by
$I_0, R_1^{(2)}, R_2^{(2)}, R_3^{(2)}, T^{(2)}$. -/
theorem picardModularGroup_two_eq_closure :
    PicardModularGroup 2 = Subgroup.closure
      {PU21.mk I0, (r1Heis2 : PU21), (r2Heis2 : PU21), (r3Heis2 : PU21), (tHeis2 : PU21)} := by
  refine fiveGen_closure_eq_picardModularGroup picardStabInf_two_eq_closure
    exists_picardStabInf_smul_mem_prismSigma2 prismSigma2_subset_iUnion_openSpinalInterior ?_
  let H5 : Subgroup PU21 := Subgroup.closure
    {PU21.mk I0, (r1Heis2 : PU21), (r2Heis2 : PU21), (r3Heis2 : PU21), (tHeis2 : PU21)}
  have hI0 : PU21.mk I0 ∈ H5 := Subgroup.subset_closure (by simp)
  have hR1 : (r1Heis2 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hR2 : (r2Heis2 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hT : (tHeis2 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hQ : qMap2 ∈ H5 := by rw [qMap2_def]; exact mul_mem (mul_mem hI0 hR2) hI0
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hI0
  · exact hQ
  · exact mul_mem hQ (inv_mem hT)
  · exact mul_mem hQ hT
  · exact mul_mem hQ (inv_mem hR1)
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem hQ (inv_mem (mul_mem (inv_mem hT) hR1))

/-- Matrix-lift formulation of `picardModularGroup_two_eq_closure` using the explicit $3 \times 3$
matrices `I0`, `r1Heis2Mat`, `r2Heis2Mat`, `r3Heis2Mat`, `tHeis2Mat`. -/
theorem picardModularGroup_two_eq_closure_mk :
    PicardModularGroup 2 = Subgroup.closure
      {PU21.mk I0, PU21.mk r1Heis2Mat, PU21.mk r2Heis2Mat, PU21.mk r3Heis2Mat,
        PU21.mk tHeis2Mat} := by
  simpa only [r1Heis2_coe, r2Heis2_coe, r3Heis2_coe, tHeis2_coe] using
    picardModularGroup_two_eq_closure

/-- The Euclidean Picard modular group $\mathrm{PU}(2, 1; \mathcal{O}_7)$ over
$\mathcal{O}_7 = \mathbb{Z}[\omega_7]$ is generated by
$I_0, R_1^{(7)}, R_2^{(7)}, R_3^{(7)}, T^{(7)}$. -/
theorem picardModularGroup_seven_eq_closure :
    PicardModularGroup 7 = Subgroup.closure
      {PU21.mk I0, (r1Heis7 : PU21), (r2Heis7 : PU21), (r3Heis7 : PU21), (tHeis7 : PU21)} := by
  refine fiveGen_closure_eq_picardModularGroup picardStabInf_seven_eq_closure
    exists_picardStabInf_smul_mem_prismSigma7 prismSigma7_subset_iUnion_openSpinalInterior ?_
  let H5 : Subgroup PU21 := Subgroup.closure
    {PU21.mk I0, (r1Heis7 : PU21), (r2Heis7 : PU21), (r3Heis7 : PU21), (tHeis7 : PU21)}
  have hI0 : PU21.mk I0 ∈ H5 := Subgroup.subset_closure (by simp)
  have hR1 : (r1Heis7 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hR2 : (r2Heis7 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hR3 : (r3Heis7 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hQ : qMap7 ∈ H5 := by rw [qMap7_def]; exact mul_mem (mul_mem hI0 hR2) hI0
  intro g hg
  rcases mem_spinalCover7Generators_iff.mp hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hI0
  · exact inv_mem hQ
  · exact mul_mem hI0 (inv_mem hR2)
  · exact mul_mem hI0 hR2
  · exact mul_mem hQ hR2
  · exact mul_mem hQ (inv_mem (mul_mem hR3 hR2))
  · exact mul_mem hQ (inv_mem (mul_mem (mul_mem hR1 hR3) hR2))

/-- Matrix-lift formulation of `picardModularGroup_seven_eq_closure` using the explicit $3 \times 3$
matrices `I0`, `r1Heis7Mat`, `r2Heis7Mat`, `r3Heis7Mat`, `tHeis7Mat`. -/
theorem picardModularGroup_seven_eq_closure_mk :
    PicardModularGroup 7 = Subgroup.closure
      {PU21.mk I0, PU21.mk r1Heis7Mat, PU21.mk r2Heis7Mat, PU21.mk r3Heis7Mat,
        PU21.mk tHeis7Mat} := by
  simpa only [r1Heis7_coe, r2Heis7_coe, r3Heis7_coe, tHeis7_coe] using
    picardModularGroup_seven_eq_closure

/-- The Euclidean Picard modular group $\mathrm{PU}(2, 1; \mathcal{O}_{11})$ over
$\mathcal{O}_{11} = \mathbb{Z}[\omega_{11}]$ is generated by
$I_0, R_1^{(11)}, R_2^{(11)}, R_3^{(11)}, T^{(11)}$. -/
theorem picardModularGroup_eleven_eq_closure :
    PicardModularGroup 11 = Subgroup.closure
      {PU21.mk I0, (r1Heis11 : PU21), (r2Heis11 : PU21), (r3Heis11 : PU21), (tHeis11 : PU21)} := by
  refine fiveGen_closure_eq_picardModularGroup picardStabInf_eleven_eq_closure
    exists_picardStabInf_smul_mem_prismSigma11 prismSigma11_subset_iUnion_openSpinalInterior ?_
  let H5 : Subgroup PU21 := Subgroup.closure
    {PU21.mk I0, (r1Heis11 : PU21), (r2Heis11 : PU21), (r3Heis11 : PU21), (tHeis11 : PU21)}
  have hI0 : PU21.mk I0 ∈ H5 := Subgroup.subset_closure (by simp)
  have hR1 : (r1Heis11 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hR2 : (r2Heis11 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hR3 : (r3Heis11 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  have hT : (tHeis11 : PU21) ∈ H5 := Subgroup.subset_closure (by simp)
  intro g hg
  rw [spinalCover11Generators_def] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hI0
  · exact mul_mem hI0 (inv_mem hT)
  · exact mul_mem hI0 (inv_mem hR2)
  · simp only [Subgroup.coe_inv, inv_inv]; exact mul_mem hI0 hR2
  · exact mul_mem hI0 (inv_mem hR3)
  · simp only [Subgroup.coe_inv, inv_inv]; exact mul_mem hI0 hR3
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem hI0 (inv_mem (mul_mem (mul_mem hR1 (inv_mem hR3)) hR2))
  · simp only [Subgroup.coe_mul]
    exact mul_mem hI0 (inv_mem (mul_mem (mul_mem hR1 hR3) hR2))
  · simp only [Subgroup.coe_mul]
    exact mul_mem hI0 (inv_mem (mul_mem hR1 hR2))
  · simp only [Subgroup.coe_mul]
    exact mul_mem hI0 (inv_mem (mul_mem hR3 hR2))

/-- Matrix-lift formulation of `picardModularGroup_eleven_eq_closure` using the explicit
$3 \times 3$ matrices `I0`, `r1Heis11Mat`, `r2Heis11Mat`, `r3Heis11Mat`, `tHeis11Mat`. -/
theorem picardModularGroup_eleven_eq_closure_mk :
    PicardModularGroup 11 = Subgroup.closure
      {PU21.mk I0, PU21.mk r1Heis11Mat, PU21.mk r2Heis11Mat, PU21.mk r3Heis11Mat,
        PU21.mk tHeis11Mat} := by
  simpa only [r1Heis11_coe, r2Heis11_coe, r3Heis11_coe, tHeis11_coe] using
    picardModularGroup_eleven_eq_closure

end MainGenerationTheorems

/-! ### 4. General $d \equiv 3 \pmod 4$ Generator Integrality and Non-Degeneracy -/

section RemarkAndNonVacuity

/-- For every $d \equiv 3 \pmod 4$ (including the non-Euclidean class-number-one discriminants
$d \in \{19, 43, 67, 163\}$), `PU21.mk (isomHeisMat negCircle ⟨0, 0⟩)`,
`PU21.mk (isomHeisMat negCircle ⟨1, Real.sqrt d⟩)`, and
`PU21.mk (isomHeisMat 1 ⟨0, 2 * Real.sqrt d⟩)` belong to `picardStabInf d`, and there exists
$t_3 \in \mathbb{R}$ such that `PU21.mk (isomHeisMat negCircle ⟨quadGen d, t₃⟩) ∈ picardStabInf d`.
-/
theorem heisGenerators_mem_picardStabInf_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    PU21.mk (isomHeisMat negCircle ⟨0, 0⟩) ∈ picardStabInf d ∧
    PU21.mk (isomHeisMat negCircle ⟨1, Real.sqrt d⟩) ∈ picardStabInf d ∧
    PU21.mk (isomHeisMat 1 ⟨0, 2 * Real.sqrt d⟩) ∈ picardStabInf d ∧
    ∃ t₃ : ℝ, PU21.mk (isomHeisMat negCircle ⟨quadGen d, t₃⟩) ∈ picardStabInf d := by
  have h1 : PU21.mk (isomHeisMat negCircle ⟨0, 0⟩) ∈ picardStabInf d := by
    rw [mem_picardStabInf_isomHeisMat_iff, mem_U21O_iff]
    intro i j; rw [isomHeisMat_mat]; fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]
  have h2 : PU21.mk (isomHeisMat negCircle ⟨1, Real.sqrt d⟩) ∈ picardStabInf d := by
    rw [mem_picardStabInf_isomHeisMat_iff, mem_U21O_iff]
    intro i j; rw [isomHeisMat_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · simp [one_mem]
    · refine ⟨-1, 1, ?_⟩
      simp only [Matrix.of_apply, norm_one, one_pow, Complex.ofReal_one]
      rw [quadGen_of_mod_four_eq_three hd]; push_cast; ring
    · exact zero_mem _
    · simp [one_mem]
    · exact one_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact one_mem _
  have hT : PU21.mk (isomHeisMat 1 ⟨0, 2 * Real.sqrt d⟩) ∈ picardStabInf d := by
    rw [mem_picardStabInf_isomHeisMat_iff, mem_U21O_iff]
    intro i j; rw [isomHeisMat_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · simp [zero_mem]
    · refine ⟨-1, 2, ?_⟩
      simp only [Matrix.of_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Complex.ofReal_zero, neg_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [quadGen_of_mod_four_eq_three hd]; push_cast; ring
    · exact zero_mem _
    · exact one_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact zero_mem _
    · exact one_mem _
  have hmem : IsomC.mk negCircle (quadGen d) ∈ (picardPiStar d).range := by
    rw [range_picardPiStar_of_mod_four_eq_three hd, mem_IsomQuadInt_iff,
      IsomC.mk_apply_zero_zero, IsomC.mk_apply_zero_one]
    exact ⟨by simp [one_mem], quadGen_mem_quadIntSubring d⟩
  obtain ⟨G, hG⟩ := hmem
  let S : IsomHeisenberg := ⟨G.1, picardStabInf_le_isomHeisenberg d G.2⟩
  have hpi : piStar S = IsomC.mk negCircle (quadGen d) := hG
  have hrot : IsomHeisenberg.rotParam S = negCircle := by
    have h00 := congrArg (fun X : IsomC ↦ X.1.val 0 0) hpi
    conv_lhs at h00 => rw [← IsomHeisenberg.mk_rotParam_transParam S, piStar_mk]
    rw [IsomC.mk_apply_zero_zero, IsomC.mk_apply_zero_zero] at h00
    exact Subtype.ext h00
  have hzeta : (IsomHeisenberg.transParam S).zeta = quadGen d := by
    have h01 := congrArg (fun X : IsomC ↦ X.1.val 0 1) hpi
    conv_lhs at h01 => rw [← IsomHeisenberg.mk_rotParam_transParam S, piStar_mk]
    rwa [IsomC.mk_apply_zero_one, IsomC.mk_apply_zero_one] at h01
  refine ⟨h1, h2, hT, (IsomHeisenberg.transParam S).t, ?_⟩
  have hS_eq :
      PU21.mk (isomHeisMat negCircle ⟨quadGen d, (IsomHeisenberg.transParam S).t⟩) = G.1 := by
    rw [← hrot, ← hzeta, ← IsomHeisenberg.coe_eq_mk S]
  rw [hS_eq]
  exact G.2

/-- The inversion `PU21.mk I0` does not fix the cusp $q_\infty$ and therefore lies outside
`picardStabInf d` for every $d$. -/
theorem mk_I0_notMem_picardStabInf (d : ℕ) : PU21.mk I0 ∉ picardStabInf d := by
  rw [mem_picardStabInf_iff, I0_qInf]
  exact fun ⟨_, hq⟩ ↦ qInf_ne_qZero hq.symm

/-- Non-degeneracy: the cusp stabilizer $(\Gamma_d)_\infty$ is a proper subgroup of the full Picard
modular group $\mathrm{PU}(2, 1; \mathcal{O}_d)$ for every $d$. -/
theorem picardStabInf_ssubset_picardModularGroup (d : ℕ) :
    (picardStabInf d : Set PU21) ⊂ (PicardModularGroup d : Set PU21) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ hg ↦ hg.1, fun heq ↦ mk_I0_notMem_picardStabInf d
      ((Set.ext_iff.mp heq (PU21.mk I0)).mpr (mk_I0_mem_picardModularGroup d))⟩

end RemarkAndNonVacuity

end Papers.arxiv_1006_3331
