module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1011_0706.Triangles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Right Triangles in 2-Dimensional Cayley–Klein Planes and 9-Space Inhabitation

Formalization of right-triangle trigonometry in the 2-dimensional Cayley–Klein plane
$\mathbb{B}^2$ with characteristics $(k_1, 1)$ across elliptic ($k_1 = 1$), Euclidean ($k_1 = 0$),
and hyperbolic ($k_1 = -1$) geometries (`arXiv:1011.0706v1`, Section 2, Equations (26)–(35)),
together with explicit non-degenerate triangle witnesses across all 9 2-dimensional Cayley–Klein
spaces $k = (k_1, k_2) \in \{-1, 0, 1\}^2$.

## Main declarations

- `Papers.arxiv_1011_0706.IsCKRightTriangle`: right triangle $ABC$ in $\mathbb{B}^2$ with
  characteristics $(k_1, 1)$, catheti $a, b$, hypotenuse $c$, right angle at $C$, and acute
  interior angles $\alpha, \beta \in (0, \pi / 2)$.
- `Papers.arxiv_1011_0706.IsCKRightTriangle.pythagoras_tan`: unified Pythagorean tangent law
  $T_1^2(c) = T_1^2(a) + T_1^2(b) + k_1 T_1^2(a) T_1^2(b)$ (Eq. (26)).
- `Papers.arxiv_1011_0706.IsCKRightTriangle.tan_b_eq_tan_c_mul_cos_alpha`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.tan_a_eq_tan_c_mul_cos_beta`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.sin_a_eq_sin_c_mul_sin_alpha`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.sin_b_eq_sin_c_mul_sin_beta`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.tan_a_eq_sin_b_mul_tan_alpha`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.tan_b_eq_sin_a_mul_tan_beta`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.cos_alpha_eq_cos_a_mul_sin_beta`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.cos_beta_eq_cos_b_mul_sin_alpha`,
  `Papers.arxiv_1011_0706.IsCKRightTriangle.cos_c_eq_cot_alpha_mul_cot_beta`: unified
  right-triangle relations (Eqs. (27)–(35)).
- `Papers.arxiv_1011_0706.exists_isCKRightTriangle_of_k2_eq_one`,
  `Papers.arxiv_1011_0706.exists_isCKTriangle_of_k2_eq_neg_one`,
  `Papers.arxiv_1011_0706.exists_isCKTriangle_of_euclidean`,
  `Papers.arxiv_1011_0706.exists_isCKTriangle_of_galilean`,
  `Papers.arxiv_1011_0706.exists_isCKTriangle_of_coeuclidean`,
  `Papers.arxiv_1011_0706.exists_isCKTriangle`: unconditional non-degenerate triangle existence
  across all 9 2-dimensional Cayley–Klein planes.

## Source correspondence

- Section 2, right triangle laws, Equations (26)–(35) (`main.tex` lines 215–229).
-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

/-! ### 1. Right triangles in $\mathbb{B}^2$ with characteristics $(k_1, 1)$ -/

/-- A right triangle $ABC$ in the 2-dimensional Cayley–Klein plane $\mathbb{B}^2$ with
characteristics $(k_1, 1)$, catheti $a, b$, hypotenuse $c$, right angle at $C$ ($\gamma = \pi/2$),
and acute interior angles $\alpha, \beta \in (0, \pi/2)$ (exterior angle $\beta' = \pi - \beta$). -/
def IsCKRightTriangle (k₁ : ℝ) (A B C : Fin 3 → ℝ) (a b c α β : ℝ) : Prop :=
  IsCKTriangle ![k₁, 1] A B C a b c α (Real.pi - β) (Real.pi / 2) ∧
    0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2

theorem IsCKRightTriangle.isCKTriangle {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    IsCKTriangle ![k₁, 1] A B C a b c α (Real.pi - β) (Real.pi / 2) := hR.1

private lemma IsCKRightTriangle.cos_alpha_ne_zero {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β) : Real.cos α ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hR.2.1, Real.pi_pos], hR.2.2.1⟩).ne'

private lemma IsCKRightTriangle.sin_alpha_ne_zero {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β) : Real.sin α ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi hR.2.1 (by linarith [hR.2.2.1, Real.pi_pos])).ne'

private lemma IsCKRightTriangle.cos_beta_ne_zero {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β) : Real.cos β ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hR.2.2.2.1, Real.pi_pos], hR.2.2.2.2⟩).ne'

private lemma IsCKRightTriangle.sin_beta_ne_zero {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β) : Real.sin β ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi hR.2.2.2.1 (by linarith [hR.2.2.2.2, Real.pi_pos])).ne'

private lemma IsCKRightTriangle.cos_c_eq_cos_a_mul_cos_b {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    TauCeti.curvatureCosine k₁ c = TauCeti.curvatureCosine k₁ a * TauCeti.curvatureCosine k₁ b := by
  have hc := hR.isCKTriangle.cos_law_I_c
  simpa [curvatureCosine_one] using hc

/-! ### 2. The 10 Right-Triangle Laws (Equations (26)–(35)) -/

/-- **Right-triangle Law (Equation (26))**:
$T_1^2(c) = T_1^2(a) + T_1^2(b) + k_1 T_1^2(a) T_1^2(b)$. -/
theorem IsCKRightTriangle.pythagoras_tan {k₁ : ℝ} {A B C : Fin 3 → ℝ} {a b c α β : ℝ}
    (hR : IsCKRightTriangle k₁ A B C a b c α β)
    (ha : TauCeti.curvatureCosine k₁ a ≠ 0)
    (hb : TauCeti.curvatureCosine k₁ b ≠ 0) :
    ckTan k₁ c ^ 2 = ckTan k₁ a ^ 2 + ckTan k₁ b ^ 2 + k₁ * ckTan k₁ a ^ 2 * ckTan k₁ b ^ 2 := by
  have hc : TauCeti.curvatureCosine k₁ c ≠ 0 := by
    rw [hR.cos_c_eq_cos_a_mul_cos_b]; exact mul_ne_zero ha hb
  have ht := hR.isCKTriangle.tan_cos_law_I_c ha hb hc
  simpa [curvatureCosine_one, curvatureSine_one] using ht

/-- **Right-triangle Law (Equation (29))**: $S_1(a) = S_1(c) \sin \alpha$. -/
theorem IsCKRightTriangle.sin_a_eq_sin_c_mul_sin_alpha {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    TauCeti.curvatureSine k₁ a = TauCeti.curvatureSine k₁ c * Real.sin α := by
  have h1 := hR.isCKTriangle.sin_a_mul_sin_beta'
  have h2 := hR.isCKTriangle.sin_b_mul_sin_gamma
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, curvatureSine_one, Real.sin_pi_sub,
    Real.sin_pi_div_two, mul_one] at h1 h2
  have hsb : Real.sin β ≠ 0 := hR.sin_beta_ne_zero
  apply mul_right_cancel₀ hsb
  calc TauCeti.curvatureSine k₁ a * Real.sin β
      = TauCeti.curvatureSine k₁ b * Real.sin α := h1
    _ = (TauCeti.curvatureSine k₁ c * Real.sin β) * Real.sin α := by rw [h2]
    _ = TauCeti.curvatureSine k₁ c * Real.sin α * Real.sin β := by ring

/-- **Right-triangle Law (Equation (30))**: $S_1(b) = S_1(c) \sin \beta$. -/
theorem IsCKRightTriangle.sin_b_eq_sin_c_mul_sin_beta {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    TauCeti.curvatureSine k₁ b = TauCeti.curvatureSine k₁ c * Real.sin β := by
  have h2 := hR.isCKTriangle.sin_b_mul_sin_gamma
  simpa [curvatureSine_one] using h2

/-- **Right-triangle Law (Equation (33))**: $\cos \alpha = C_1(a) \sin \beta$. -/
theorem IsCKRightTriangle.cos_alpha_eq_cos_a_mul_sin_beta {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    Real.cos α = TauCeti.curvatureCosine k₁ a * Real.sin β := by
  have hc := hR.isCKTriangle.cos_law_II_alpha
  simpa [curvatureCosine_one, curvatureSine_one, mul_comm] using hc

/-- **Right-triangle Law (Equation (34))**: $\cos \beta = C_1(b) \sin \alpha$. -/
theorem IsCKRightTriangle.cos_beta_eq_cos_b_mul_sin_alpha {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    Real.cos β = TauCeti.curvatureCosine k₁ b * Real.sin α := by
  have hc := hR.isCKTriangle.cos_law_II_beta'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, curvatureCosine_one, curvatureSine_one,
    Real.cos_pi_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_sub, mul_one] at hc
  linarith

/-- **Right-triangle Law (Equation (27))**: $T_1(b) = T_1(c) \cos \alpha$. -/
theorem IsCKRightTriangle.tan_b_eq_tan_c_mul_cos_alpha {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β)
    (ha : TauCeti.curvatureCosine k₁ a ≠ 0)
    (hb : TauCeti.curvatureCosine k₁ b ≠ 0) :
    ckTan k₁ b = ckTan k₁ c * Real.cos α := by
  have hc : TauCeti.curvatureCosine k₁ c ≠ 0 := by
    rw [hR.cos_c_eq_cos_a_mul_cos_b]; exact mul_ne_zero ha hb
  rw [ckTan_def, ckTan_def, hR.sin_b_eq_sin_c_mul_sin_beta,
    hR.cos_alpha_eq_cos_a_mul_sin_beta, hR.cos_c_eq_cos_a_mul_cos_b]
  field_simp [ha, hb, hc]

/-- **Right-triangle Law (Equation (28))**: $T_1(a) = T_1(c) \cos \beta$. -/
theorem IsCKRightTriangle.tan_a_eq_tan_c_mul_cos_beta {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β)
    (ha : TauCeti.curvatureCosine k₁ a ≠ 0)
    (hb : TauCeti.curvatureCosine k₁ b ≠ 0) :
    ckTan k₁ a = ckTan k₁ c * Real.cos β := by
  have hc : TauCeti.curvatureCosine k₁ c ≠ 0 := by
    rw [hR.cos_c_eq_cos_a_mul_cos_b]; exact mul_ne_zero ha hb
  rw [ckTan_def, ckTan_def, hR.sin_a_eq_sin_c_mul_sin_alpha,
    hR.cos_beta_eq_cos_b_mul_sin_alpha, hR.cos_c_eq_cos_a_mul_cos_b]
  field_simp [ha, hb, hc]

/-- **Right-triangle Law (Equation (31))**: $T_1(a) = S_1(b) \tan \alpha$. -/
theorem IsCKRightTriangle.tan_a_eq_sin_b_mul_tan_alpha {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β)
    (ha : TauCeti.curvatureCosine k₁ a ≠ 0) :
    ckTan k₁ a = TauCeti.curvatureSine k₁ b * Real.tan α := by
  have hca : Real.cos α ≠ 0 := hR.cos_alpha_ne_zero
  have hsb : Real.sin β ≠ 0 := hR.sin_beta_ne_zero
  rw [ckTan_def, Real.tan_eq_sin_div_cos, hR.sin_a_eq_sin_c_mul_sin_alpha,
    hR.sin_b_eq_sin_c_mul_sin_beta, hR.cos_alpha_eq_cos_a_mul_sin_beta]
  field_simp [ha, hca, hsb]

/-- **Right-triangle Law (Equation (32))**: $T_1(b) = S_1(a) \tan \beta$. -/
theorem IsCKRightTriangle.tan_b_eq_sin_a_mul_tan_beta {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β)
    (hb : TauCeti.curvatureCosine k₁ b ≠ 0) :
    ckTan k₁ b = TauCeti.curvatureSine k₁ a * Real.tan β := by
  have hcb : Real.cos β ≠ 0 := hR.cos_beta_ne_zero
  have hsa : Real.sin α ≠ 0 := hR.sin_alpha_ne_zero
  rw [ckTan_def, Real.tan_eq_sin_div_cos, hR.sin_b_eq_sin_c_mul_sin_beta,
    hR.sin_a_eq_sin_c_mul_sin_alpha, hR.cos_beta_eq_cos_b_mul_sin_alpha]
  field_simp [hb, hcb, hsa]

/-- **Right-triangle Law (Equation (35))**: $C_1(c) = \cot \alpha \cot \beta$. -/
theorem IsCKRightTriangle.cos_c_eq_cot_alpha_mul_cot_beta {k₁ : ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β : ℝ} (hR : IsCKRightTriangle k₁ A B C a b c α β) :
    TauCeti.curvatureCosine k₁ c = (Real.tan α)⁻¹ * (Real.tan β)⁻¹ := by
  have hsa : Real.sin α ≠ 0 := hR.sin_alpha_ne_zero
  have hsb : Real.sin β ≠ 0 := hR.sin_beta_ne_zero
  have hca : Real.cos α ≠ 0 := hR.cos_alpha_ne_zero
  have hcb : Real.cos β ≠ 0 := hR.cos_beta_ne_zero
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div, inv_div,
    hR.cos_alpha_eq_cos_a_mul_sin_beta, hR.cos_beta_eq_cos_b_mul_sin_alpha,
    hR.cos_c_eq_cos_a_mul_cos_b]
  field_simp [hsa, hsb, hca, hcb]

/-! ### 3. Non-degenerate triangle existence across all 9 2-dimensional Cayley–Klein spaces -/

private def rawSide (P Q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![P 0, Q 0], ![P 1, Q 1], ![P 2, Q 2]]

private def triDet (A B C : Fin 3 → ℝ) : ℝ :=
  A 0 * (B 1 * C 2 - B 2 * C 1) - A 1 * (B 0 * C 2 - B 2 * C 0) +
    A 2 * (B 0 * C 1 - B 1 * C 0)

private lemma planeDot_lineFrame (k : Fin 2 → ℝ) (P₁ Q₁ P₂ Q₂ : Fin 3 → ℝ) :
    planeDot k (lineFrame k P₁ Q₁) (lineFrame k P₂ Q₂) =
      (vecCross k P₁ Q₁)⁻¹ * (vecCross k P₂ Q₂)⁻¹ *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide P₁ Q₁)) (pluckerVec2 (rawSide P₂ Q₂)) := by
  rw [planeDot_fin2_eq_vecDot_swap, pluckerVec2_lineFrame, pluckerVec2_lineFrame]
  simp [vecDot_def, Fin.sum_univ_three, rawSide]; ring

private lemma planeCrossSq_lineFrame (k : Fin 2 → ℝ) (P₁ Q₁ P₂ Q₂ : Fin 3 → ℝ) :
    planeCrossSq k (lineFrame k P₁ Q₁) (lineFrame k P₂ Q₂) =
      ((vecCross k P₁ Q₁)⁻¹) ^ 2 * ((vecCross k P₂ Q₂)⁻¹) ^ 2 *
        vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide P₁ Q₁)) (pluckerVec2 (rawSide P₂ Q₂)) := by
  have hdite : (0 : ℕ) < 2 := by decide
  rw [planeCrossSq_fin2_eq_vecCrossSq_swap, pluckerVec2_lineFrame, pluckerVec2_lineFrame]
  simp [vecCrossSq_def, hdite, relChar_def, cumChar_def, Fin.prod_univ_two,
    Fin.sum_univ_three, pluckerVec2_def, rawSide]
  ring

private lemma planeCross_lineFrame (k : Fin 2 → ℝ) (P₁ Q₁ P₂ Q₂ : Fin 3 → ℝ) :
    planeCross k (lineFrame k P₁ Q₁) (lineFrame k P₂ Q₂) =
      |(vecCross k P₁ Q₁)⁻¹| * |(vecCross k P₂ Q₂)⁻¹| *
        vecCross ![k 1, k 0] (pluckerVec2 (rawSide P₁ Q₁)) (pluckerVec2 (rawSide P₂ Q₂)) := by
  rw [planeCross_def, planeCrossSq_lineFrame, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  congr 1; exact (vecCross_def _ _ _).symm

private lemma vecCrossSq_rawSide_all (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
      vecDot k A A * triDet A B C ^ 2 ∧
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
      vecDot k B B * triDet A B C ^ 2 ∧
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
      vecDot k C C * triDet A B C ^ 2 := by
  have hdite : (0 : ℕ) < 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [vecCrossSq_def, hdite, vecDot_def, relChar_def, cumChar_def, Fin.prod_univ_two,
      Fin.sum_univ_three, pluckerVec2_def, rawSide, triDet]
    ring
  · simp [vecCrossSq_def, hdite, vecDot_def, relChar_def, cumChar_def, Fin.prod_univ_two,
      Fin.sum_univ_three, pluckerVec2_def, rawSide, triDet]
    ring
  · simp [vecCrossSq_def, hdite, vecDot_def, relChar_def, cumChar_def, Fin.prod_univ_two,
      Fin.sum_univ_three, pluckerVec2_def, rawSide, triDet]
    ring

private lemma vecCrossSq_rawSide_ac_ab (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
      vecDot k A A * triDet A B C ^ 2 := (vecCrossSq_rawSide_all k A B C).1

private lemma vecCrossSq_rawSide_ab_bc (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
      vecDot k B B * triDet A B C ^ 2 := (vecCrossSq_rawSide_all k A B C).2.1

private lemma vecCrossSq_rawSide_bc_ac (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
      vecDot k C C * triDet A B C ^ 2 := (vecCrossSq_rawSide_all k A B C).2.2

private lemma ckSin_one_pos {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1) :
    0 < TauCeti.curvatureSine k₁ 1 := by
  rcases hk₁ with rfl | rfl | rfl
  · rw [curvatureSine_neg_one]; exact Real.sinh_pos_iff.mpr one_pos
  · rw [curvatureSine_zero]; exact one_pos
  · rw [curvatureSine_one]
    exact Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

private lemma ckSin_two_pos {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1) :
    0 < TauCeti.curvatureSine k₁ 2 := by
  rcases hk₁ with rfl | rfl | rfl
  · rw [curvatureSine_neg_one]; exact Real.sinh_pos_iff.mpr two_pos
  · rw [curvatureSine_zero]; exact two_pos
  · rw [curvatureSine_one]
    exact Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])

private lemma ckCos_one_pos {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1) :
    0 < TauCeti.curvatureCosine k₁ 1 := by
  rcases hk₁ with rfl | rfl | rfl
  · rw [curvatureCosine_neg_one]; exact Real.cosh_pos 1
  · rw [curvatureCosine_zero]; exact one_pos
  · rw [curvatureCosine_one]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

private lemma vecCross_fin2_eq_sqrt (k : Fin 2 → ℝ) (u v : Fin 3 → ℝ) :
    vecCross k u v =
      Real.sqrt ((u 0 * v 1 - u 1 * v 0) ^ 2 + k 1 * (u 0 * v 2 - u 2 * v 0) ^ 2 +
        k 0 * k 1 * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  have hdite : (0 : ℕ) < 2 := by decide
  rw [vecCross_def]
  congr 1
  simp [vecCrossSq_def, hdite, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three]

/-- Non-degenerate right triangle existence for all three $k_2 = 1$ planes:
elliptic ($k = (1, 1)$), Euclidean ($k = (0, 1)$), and hyperbolic ($k = (-1, 1)$). -/
theorem exists_isCKRightTriangle_of_k2_eq_one {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1) :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β : ℝ), IsCKRightTriangle k₁ A B C a b c α β := by
  let k : Fin 2 → ℝ := ![k₁, 1]
  let C : Fin 3 → ℝ := ![1, 0, 0]
  let A : Fin 3 → ℝ := ![TauCeti.curvatureCosine k₁ 1, TauCeti.curvatureSine k₁ 1, 0]
  let B : Fin 3 → ℝ := ![TauCeti.curvatureCosine k₁ 1, 0, TauCeti.curvatureSine k₁ 1]
  have hs1 : 0 < TauCeti.curvatureSine k₁ 1 := ckSin_one_pos hk₁
  have hc1 : 0 < TauCeti.curvatureCosine k₁ 1 := ckCos_one_pos hk₁
  have hp1 : TauCeti.curvatureCosine k₁ 1 ^ 2 + k₁ * TauCeti.curvatureSine k₁ 1 ^ 2 = 1 :=
    ckCos_sq_add_mul_ckSin_sq k₁ 1
  have hC_dot : vecDot k C C = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, C]
  have hA_dot : vecDot k A A = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, A, k]
    linear_combination hp1
  have hB_dot : vecDot k B B = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, B, k]
    linear_combination hp1
  have hBC_dot : vecDot k B C = TauCeti.curvatureCosine k₁ 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, C]
  have hAC_dot : vecDot k A C = TauCeti.curvatureCosine k₁ 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, C]
  have hBC_cross : vecCross k B C = TauCeti.curvatureSine k₁ 1 := by
    rw [vecCross_fin2_eq_sqrt]; simp [B, C, k, Real.sqrt_sq hs1.le]
  have hAC_cross : vecCross k A C = TauCeti.curvatureSine k₁ 1 := by
    rw [vecCross_fin2_eq_sqrt]; simp [A, C, k, Real.sqrt_sq hs1.le]
  have hAB_dot : vecDot k A B = TauCeti.curvatureCosine k₁ 1 ^ 2 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, B]; ring
  have hAB_crossSq : vecCrossSq k A B =
      TauCeti.curvatureSine k₁ 1 ^ 2 * (1 + TauCeti.curvatureCosine k₁ 1 ^ 2) := by
    simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, A, B, k]
    linear_combination TauCeti.curvatureSine k₁ 1 ^ 2 * hp1
  have hcsq_nonneg : 0 ≤ vecCrossSq k A B := by rw [hAB_crossSq]; positivity
  have hc_ex : ∃ c : ℝ,
      TauCeti.curvatureCosine k₁ c = TauCeti.curvatureCosine k₁ 1 ^ 2 ∧
      TauCeti.curvatureSine k₁ c = vecCross k A B ∧ 0 < TauCeti.curvatureSine k₁ c := by
    have hsc_pos : 0 < vecCross k A B := by
      rw [vecCross_def, hAB_crossSq]; exact Real.sqrt_pos.mpr (by positivity)
    rcases hk₁ with rfl | rfl | rfl
    · have hge1 : 1 ≤ Real.cosh 1 ^ 2 := by nlinarith [Real.one_le_cosh 1]
      have hsum_ge1 : 1 ≤ Real.cosh 1 ^ 2 + vecCross k A B := by linarith
      have hsum_pos : 0 < Real.cosh 1 ^ 2 + vecCross k A B := by linarith
      have hdiff : Real.cosh 1 ^ 2 ^ 2 - vecCross k A B ^ 2 = 1 := by
        rw [vecCross_def, Real.sq_sqrt hcsq_nonneg, hAB_crossSq, curvatureCosine_neg_one,
          curvatureSine_neg_one]
        have hch := Real.cosh_sq_sub_sinh_sq 1
        linear_combination (Real.cosh 1 ^ 2 + 1) * hch
      have hinv : (Real.cosh 1 ^ 2 + vecCross k A B)⁻¹ =
          Real.cosh 1 ^ 2 - vecCross k A B :=
        inv_eq_of_mul_eq_one_right (by linear_combination hdiff)
      have hsinh_log : Real.sinh (Real.log (Real.cosh 1 ^ 2 + vecCross k A B)) =
          vecCross k A B := by
        rw [Real.sinh_eq, Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]
        ring
      refine ⟨Real.log (Real.cosh 1 ^ 2 + vecCross k A B), ?_, ?_, ?_⟩
      · rw [curvatureCosine_neg_one, curvatureCosine_neg_one, Real.cosh_eq,
          Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]
        ring
      · rw [curvatureSine_neg_one, hsinh_log]
      · rw [curvatureSine_neg_one, hsinh_log]; exact hsc_pos
    · have hsin0 : TauCeti.curvatureSine 0 (Real.sqrt 2) = vecCross k A B := by
        rw [curvatureSine_zero, vecCross_def, hAB_crossSq, curvatureSine_zero,
          curvatureCosine_zero]
        norm_num
      refine ⟨Real.sqrt 2, by simp, hsin0, by rw [hsin0]; exact hsc_pos⟩
    · have hle1 : Real.cos 1 ^ 2 ≤ 1 := by
        nlinarith [Real.cos_sq_add_sin_sq 1, sq_nonneg (Real.sin 1)]
      have hge_neg1 : -1 ≤ Real.cos 1 ^ 2 := by nlinarith [sq_nonneg (Real.cos 1)]
      have hsum1 : Real.cos 1 ^ 2 ^ 2 + vecCross k A B ^ 2 = 1 := by
        rw [vecCross_def, Real.sq_sqrt hcsq_nonneg, hAB_crossSq, curvatureCosine_one,
          curvatureSine_one]
        have hcs := Real.cos_sq_add_sin_sq 1
        linear_combination (Real.cos 1 ^ 2 + 1) * hcs
      have hsin_arc : Real.sin (Real.arccos (Real.cos 1 ^ 2)) = vecCross k A B := by
        rw [Real.sin_arccos,
          show 1 - (Real.cos 1 ^ 2) ^ 2 = vecCross k A B ^ 2 by linear_combination -hsum1,
          Real.sqrt_sq hsc_pos.le]
      refine ⟨Real.arccos (Real.cos 1 ^ 2), ?_, ?_, ?_⟩
      · rw [curvatureCosine_one, curvatureCosine_one, Real.cos_arccos hge_neg1 hle1]
      · rw [curvatureSine_one, hsin_arc]
      · rw [curvatureSine_one, hsin_arc]; exact hsc_pos
  rcases hc_ex with ⟨c, hcc, hsc, hsc_pos⟩
  have hsc_vec_pos : 0 < vecCross k A B := by rw [← hsc]; exact hsc_pos
  let q := TauCeti.curvatureSine k₁ 1 * TauCeti.curvatureCosine k₁ 1 / vecCross k A B
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [div_lt_one (by linarith)]
    have hsq : (TauCeti.curvatureSine k₁ 1 * TauCeti.curvatureCosine k₁ 1) ^ 2 <
        vecCross k A B ^ 2 := by
      rw [vecCross_def, Real.sq_sqrt hcsq_nonneg, hAB_crossSq]
      nlinarith [sq_pos_of_pos hs1]
    nlinarith [sq_nonneg
      (vecCross k A B - TauCeti.curvatureSine k₁ 1 * TauCeti.curvatureCosine k₁ 1)]
  let α := Real.arccos q
  have hα_pos : 0 < α := Real.arccos_pos.mpr hq_lt1
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hq_pos
  have hcos_α : Real.cos α = q := Real.cos_arccos (by linarith) hq_lt1.le
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_α : Real.sin α = TauCeti.curvatureSine k₁ 1 / vecCross k A B := by
    have hv : vecCross k A B ^ 2 =
        TauCeti.curvatureSine k₁ 1 ^ 2 * (1 + TauCeti.curvatureCosine k₁ 1 ^ 2) := by
      rw [vecCross_def, Real.sq_sqrt hcsq_nonneg, hAB_crossSq]
    have h1 : q ^ 2 + Real.sin α ^ 2 = 1 := by
      rw [← hcos_α]; exact Real.cos_sq_add_sin_sq α
    have hv_ne : vecCross k A B ^ 2 ≠ 0 := pow_ne_zero 2 hsc_vec_pos.ne'
    have hsq : Real.sin α ^ 2 = (TauCeti.curvatureSine k₁ 1 / vecCross k A B) ^ 2 := by
      rw [div_pow, eq_div_iff hv_ne, hv]
      dsimp only [q] at h1
      rw [div_pow] at h1
      have h2 : TauCeti.curvatureSine k₁ 1 ^ 2 * TauCeti.curvatureCosine k₁ 1 ^ 2 +
          Real.sin α ^ 2 * vecCross k A B ^ 2 = vecCross k A B ^ 2 := by
        have := congr_arg (· * vecCross k A B ^ 2) h1
        simp only [add_mul, div_mul_cancel₀ _ hv_ne, one_mul] at this
        linear_combination this
      rw [hv] at h2
      linear_combination h2
    have hrhs_pos : 0 < TauCeti.curvatureSine k₁ 1 / vecCross k A B := by positivity
    nlinarith [sq_nonneg (Real.sin α - TauCeti.curvatureSine k₁ 1 / vecCross k A B)]
  have hγ_dot : planeDot k (lineFrame k B C) (lineFrame k A C) = 0 := by
    rw [planeDot_lineFrame, hBC_cross, hAC_cross]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
  have hγ_cross : planeCross k (lineFrame k B C) (lineFrame k A C) = 1 := by
    rw [planeCross_lineFrame, hBC_cross, hAC_cross, abs_inv, abs_of_pos hs1, vecCross_def,
      vecCrossSq_rawSide_bc_ac, hC_dot, one_mul, Real.sqrt_sq_eq_abs]
    have hdet : triDet A B C = TauCeti.curvatureSine k₁ 1 ^ 2 := by
      simp [triDet, A, B, C]; ring
    rw [hdet, abs_of_nonneg (sq_nonneg _)]
    field_simp [hs1.ne']
  have hα_dot : planeDot k (lineFrame k A C) (lineFrame k A B) = Real.cos α := by
    rw [planeDot_lineFrame, hAC_cross, hcos_α]
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
      pluckerVec2_def, rawSide, A, B, C, k, q]
    field_simp [hs1.ne', hsc_vec_pos.ne']
  have hα_cross : planeCross k (lineFrame k A C) (lineFrame k A B) = Real.sin α := by
    rw [planeCross_lineFrame, hAC_cross, hsin_α, abs_inv, abs_of_pos hs1, abs_inv,
      abs_of_pos hsc_vec_pos]
    rw [show vecCross ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
      Real.sqrt (vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)))
      from vecCross_def _ _ _, vecCrossSq_rawSide_ac_ab, hA_dot, one_mul, Real.sqrt_sq_eq_abs]
    have hdet : triDet A B C = TauCeti.curvatureSine k₁ 1 ^ 2 := by
      simp [triDet, A, B, C]; ring
    rw [hdet, abs_of_nonneg (sq_nonneg _)]
    field_simp [hs1.ne', hsc_vec_pos.ne']
  have hβ_dot : planeDot k (lineFrame k A B) (lineFrame k B C) = Real.cos (Real.pi - α) := by
    rw [Real.cos_pi_sub, planeDot_lineFrame, hBC_cross, hcos_α]
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
      pluckerVec2_def, rawSide, A, B, C, k, q]
    field_simp [hs1.ne', hsc_vec_pos.ne']
  have hβ_cross : planeCross k (lineFrame k A B) (lineFrame k B C) = Real.sin (Real.pi - α) := by
    rw [Real.sin_pi_sub, planeCross_lineFrame, hBC_cross, hsin_α, abs_inv,
      abs_of_pos hsc_vec_pos, abs_inv, abs_of_pos hs1]
    rw [show vecCross ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
      Real.sqrt (vecCrossSq ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)))
      from vecCross_def _ _ _, vecCrossSq_rawSide_ab_bc, hB_dot, one_mul, Real.sqrt_sq_eq_abs]
    have hdet : triDet A B C = TauCeti.curvatureSine k₁ 1 ^ 2 := by
      simp [triDet, A, B, C]; ring
    rw [hdet, abs_of_nonneg (sq_nonneg _)]
    field_simp [hs1.ne', hsc_vec_pos.ne']
  refine ⟨A, B, C, 1, 1, c, α, α, ?_, hα_pos, hα_lt, hα_pos, hα_lt⟩
  exact ⟨hA_dot, hB_dot, hC_dot, hBC_dot, hBC_cross, hs1, hAC_dot, hAC_cross, hs1,
    by simpa [k] using hAB_dot.trans hcc.symm, by simpa [k] using hsc.symm, hsc_pos,
    by simpa [k, curvatureCosine_one] using hα_dot,
    by simpa [k, curvatureSine_one] using hα_cross,
    by simpa [k, curvatureCosine_one] using hβ_dot,
    by simpa [k, curvatureSine_one] using hβ_cross,
    by simpa [k, curvatureCosine_one] using hγ_dot,
    by simpa [k, curvatureSine_one] using hγ_cross⟩

private lemma cosh_quarter_bounds :
    1 < Real.cosh (1 / 4 : ℝ) ∧ Real.cosh (1 / 4 : ℝ) < 104 / 100 := by
  refine ⟨Real.one_lt_cosh.mpr (by norm_num), ?_⟩
  have h1 : Real.exp (1 / 4 : ℝ) < 129 / 100 := by
    have h := Real.exp_bound (show |(1 / 4 : ℝ)| ≤ 1 by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [abs_le] at h; linarith
  have h2 : Real.exp (-(1 / 4 : ℝ)) < 79 / 100 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  rw [Real.cosh_eq]; linarith

private lemma hyp_one_two_bounds :
    (153 / 100 : ℝ) < Real.cosh 1 ∧ Real.cosh 1 < 155 / 100 ∧
    (116 / 100 : ℝ) < Real.sinh 1 ∧ Real.sinh 1 < 118 / 100 ∧
    (373 / 100 : ℝ) < Real.cosh 2 ∧ Real.cosh 2 < 377 / 100 ∧
    (359 / 100 : ℝ) < Real.sinh 2 ∧ Real.sinh 2 < 364 / 100 := by
  have he1_gt : (2708 / 1000 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have he1_lt : Real.exp 1 < 2719 / 1000 := by
    have h := Real.exp_bound (show |(1 : ℝ)| ≤ 1 by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num [abs_le] at h; linarith
  have hem1_gt : (367 / 1000 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hem1_lt : Real.exp (-1) < 370 / 1000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he2_gt : (733 / 100 : ℝ) < Real.exp 2 := by
    rw [he2_eq]; nlinarith
  have he2_lt : Real.exp 2 < 740 / 100 := by
    rw [he2_eq]; nlinarith
  have hem2_gt : (135 / 1000 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hem2_lt : Real.exp (-2) < 137 / 1000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def negOneC : Fin 3 → ℝ := ![1, 0, 0]

private noncomputable def negOneA (k₁ : ℝ) : Fin 3 → ℝ :=
  ![TauCeti.curvatureCosine k₁ 2, TauCeti.curvatureSine k₁ 2, 0]

private noncomputable def negOneB (k₁ : ℝ) : Fin 3 → ℝ :=
  ![TauCeti.curvatureCosine k₁ 1,
    TauCeti.curvatureSine k₁ 1 * Real.cosh (1 / 4),
    TauCeti.curvatureSine k₁ 1 * Real.sinh (1 / 4)]

private lemma negOne_alpha_pos_dot {k₁ c : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1)
    (hAC_cross : vecCross ![k₁, -1] (negOneA k₁) negOneC = TauCeti.curvatureSine k₁ 2)
    (hAB_cross : vecCross ![k₁, -1] (negOneA k₁) (negOneB k₁) = TauCeti.curvatureSine k₁ c)
    (hsc_pos : 0 < TauCeti.curvatureSine k₁ c) :
    0 < planeDot ![k₁, -1] (lineFrame ![k₁, -1] (negOneA k₁) negOneC)
      (lineFrame ![k₁, -1] (negOneA k₁) (negOneB k₁)) := by
  have hs2 : 0 < TauCeti.curvatureSine k₁ 2 := ckSin_two_pos hk₁
  rw [planeDot_lineFrame, hAC_cross, hAB_cross]
  have hnum : 0 < vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneA k₁) negOneC))
      (pluckerVec2 (rawSide (negOneA k₁) (negOneB k₁))) := by
    have hnum_eq : vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneA k₁) negOneC))
        (pluckerVec2 (rawSide (negOneA k₁) (negOneB k₁))) =
        TauCeti.curvatureSine k₁ 2 * (TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1 -
          TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ)) := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide,
        negOneA, negOneB, negOneC]
      ring
    rw [hnum_eq]
    have hterm : 0 < TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1 -
        TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ) := by
      have hq : 1 < Real.cosh (4⁻¹ : ℝ) ∧ Real.cosh (4⁻¹ : ℝ) < 104 / 100 := by
        simpa only [one_div] using cosh_quarter_bounds
      rcases hk₁ with rfl | rfl | rfl
      · rw [curvatureSine_neg_one, curvatureCosine_neg_one, curvatureCosine_neg_one,
          curvatureSine_neg_one]
        have hb := hyp_one_two_bounds
        have hp_s : (359 / 100 : ℝ) * (153 / 100) < Real.sinh 2 * Real.cosh 1 := by
          nlinarith only [hb.1, hb.2.2.2.2.2.2.1]
        have hp_c1 : Real.cosh 2 * Real.sinh 1 < (377 / 100) * (118 / 100) := by
          nlinarith only [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1]
        have hp_c2 : (Real.cosh 2 * Real.sinh 1) * Real.cosh (4⁻¹ : ℝ) <
            ((377 / 100) * (118 / 100)) * (104 / 100) := by
          nlinarith only [hp_c1, hq.1, hq.2, hb.2.2.1, hb.2.2.2.2.1]
        linarith only [hp_s, hp_c2]
      · simp only [curvatureSine_zero, curvatureCosine_zero]
        linarith only [hq.2]
      · have hsub : Real.sin 2 * Real.cos 1 - Real.cos 2 * Real.sin 1 = Real.sin 1 := by
          have h := Real.sin_sub 2 1; norm_num at h; exact h.symm
        have hcos2_neg : Real.cos 2 < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [Real.pi_lt_four])
            (by linarith only [Real.pi_gt_three])
        have hsin1_pos : 0 < Real.sin 1 :=
          Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith only [Real.pi_gt_three])
        rw [curvatureSine_one, curvatureCosine_one, curvatureCosine_one, curvatureSine_one]
        have hpos : 0 < (-Real.cos 2) * Real.sin 1 := by nlinarith only [hcos2_neg, hsin1_pos]
        have h2 : (-Real.cos 2) * Real.sin 1 * 1 <
            (-Real.cos 2) * Real.sin 1 * Real.cosh (4⁻¹ : ℝ) := by
          nlinarith only [hpos, hq.1]
        linarith only [hsub, hsin1_pos, h2]
    exact mul_pos hs2 hterm
  exact mul_pos (mul_pos (inv_pos.mpr hs2) (inv_pos.mpr hsc_pos)) hnum

private lemma negOne_beta_pos_dot {k₁ c : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1)
    (hAB_cross : vecCross ![k₁, -1] (negOneA k₁) (negOneB k₁) = TauCeti.curvatureSine k₁ c)
    (hBC_cross : vecCross ![k₁, -1] (negOneB k₁) negOneC = TauCeti.curvatureSine k₁ 1)
    (hsc_pos : 0 < TauCeti.curvatureSine k₁ c) :
    0 < planeDot ![k₁, -1] (lineFrame ![k₁, -1] (negOneA k₁) (negOneB k₁))
      (lineFrame ![k₁, -1] (negOneB k₁) negOneC) := by
  have hs1 : 0 < TauCeti.curvatureSine k₁ 1 := ckSin_one_pos hk₁
  rw [planeDot_lineFrame, hAB_cross, hBC_cross]
  have hnum : 0 < vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneA k₁) (negOneB k₁)))
      (pluckerVec2 (rawSide (negOneB k₁) negOneC)) := by
    have hnum_eq : vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneA k₁) (negOneB k₁)))
        (pluckerVec2 (rawSide (negOneB k₁) negOneC)) =
        (-TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ)) *
          (TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ) -
            TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1) -
        (-TauCeti.curvatureSine k₁ 1 * Real.sinh (4⁻¹ : ℝ)) *
          (TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.sinh (4⁻¹ : ℝ)) := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide,
        negOneA, negOneB, negOneC]
      ring
    rw [hnum_eq]
    have hq : 1 < Real.cosh (4⁻¹ : ℝ) := by
      simpa only [one_div] using cosh_quarter_bounds.1
    have hch_inv : Real.cosh (4⁻¹ : ℝ) ^ 2 - Real.sinh (4⁻¹ : ℝ) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hterm : 0 < TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1 *
        Real.cosh (4⁻¹ : ℝ) - TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 := by
      rcases hk₁ with rfl | rfl | rfl
      · have hsub : Real.sinh 2 * Real.cosh 1 - Real.cosh 2 * Real.sinh 1 = Real.sinh 1 := by
          have h := Real.sinh_sub 2 1; norm_num at h; exact h.symm
        rw [curvatureSine_neg_one, curvatureCosine_neg_one, curvatureCosine_neg_one,
          curvatureSine_neg_one]
        have hb := hyp_one_two_bounds
        have hpos : 0 < Real.sinh 2 * Real.cosh 1 := by
          nlinarith only [hb.1, hb.2.2.2.2.2.2.1]
        have h1 : Real.sinh 2 * Real.cosh 1 * 1 <
            Real.sinh 2 * Real.cosh 1 * Real.cosh (4⁻¹ : ℝ) := by
          nlinarith only [hpos, hq]
        linarith only [hsub, hb.2.2.1, h1]
      · simp only [curvatureSine_zero, curvatureCosine_zero]
        linarith only [hq]
      · have hsub : Real.sin 2 * Real.cos 1 - Real.cos 2 * Real.sin 1 = Real.sin 1 := by
          have h := Real.sin_sub 2 1; norm_num at h; exact h.symm
        have hsin1_pos : 0 < Real.sin 1 :=
          Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith only [Real.pi_gt_three])
        have hsin2_pos : 0 < Real.sin 2 :=
          Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith only [Real.pi_gt_three])
        have hcos1_pos : 0 < Real.cos 1 :=
          Real.cos_pos_of_mem_Ioo
            ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_gt_three]⟩
        rw [curvatureSine_one, curvatureCosine_one, curvatureCosine_one, curvatureSine_one]
        have hpos : 0 < Real.sin 2 * Real.cos 1 := by nlinarith only [hsin2_pos, hcos1_pos]
        have h1 : Real.sin 2 * Real.cos 1 * 1 <
            Real.sin 2 * Real.cos 1 * Real.cosh (4⁻¹ : ℝ) := by
          nlinarith only [hpos, hq]
        linarith only [hsub, hsin1_pos, h1]
    have hid : (-TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ)) *
          (TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.cosh (4⁻¹ : ℝ) -
            TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1) -
        (-TauCeti.curvatureSine k₁ 1 * Real.sinh (4⁻¹ : ℝ)) *
          (TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.sinh (4⁻¹ : ℝ)) =
        TauCeti.curvatureSine k₁ 1 *
          (TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureCosine k₁ 1 * Real.cosh (4⁻¹ : ℝ) -
            TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1) := by
      linear_combination -(TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureSine k₁ 1 ^ 2) * hch_inv
    rw [hid]
    exact mul_pos hs1 hterm
  exact mul_pos (mul_pos (inv_pos.mpr hsc_pos) (inv_pos.mpr hs1)) hnum

private lemma negOne_gamma_pos_dot {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1)
    (hBC_cross : vecCross ![k₁, -1] (negOneB k₁) negOneC = TauCeti.curvatureSine k₁ 1)
    (hAC_cross : vecCross ![k₁, -1] (negOneA k₁) negOneC = TauCeti.curvatureSine k₁ 2) :
    0 < planeDot ![k₁, -1] (lineFrame ![k₁, -1] (negOneB k₁) negOneC)
      (lineFrame ![k₁, -1] (negOneA k₁) negOneC) := by
  have hs1 : 0 < TauCeti.curvatureSine k₁ 1 := ckSin_one_pos hk₁
  have hs2 : 0 < TauCeti.curvatureSine k₁ 2 := ckSin_two_pos hk₁
  have hq : 0 < Real.cosh (4⁻¹ : ℝ) := Real.cosh_pos _
  rw [planeDot_lineFrame, hBC_cross, hAC_cross]
  have hnum : 0 < vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneB k₁) negOneC))
      (pluckerVec2 (rawSide (negOneA k₁) negOneC)) := by
    have hnum_eq : vecDot ![-1, k₁] (pluckerVec2 (rawSide (negOneB k₁) negOneC))
        (pluckerVec2 (rawSide (negOneA k₁) negOneC)) =
        TauCeti.curvatureSine k₁ 1 * (TauCeti.curvatureSine k₁ 2 * Real.cosh (4⁻¹ : ℝ)) := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide,
        negOneA, negOneB, negOneC]
      ring
    rw [hnum_eq]
    exact mul_pos hs1 (mul_pos hs2 hq)
  exact mul_pos (mul_pos (inv_pos.mpr hs1) (inv_pos.mpr hs2)) hnum

private lemma negOne_csq_nonneg {k₁ : ℝ} :
    0 ≤ planeCrossSq ![k₁, -1] (lineFrame ![k₁, -1] (negOneA k₁) negOneC)
        (lineFrame ![k₁, -1] (negOneA k₁) (negOneB k₁)) ∧
    0 ≤ planeCrossSq ![k₁, -1] (lineFrame ![k₁, -1] (negOneA k₁) (negOneB k₁))
        (lineFrame ![k₁, -1] (negOneB k₁) negOneC) ∧
    0 ≤ planeCrossSq ![k₁, -1] (lineFrame ![k₁, -1] (negOneB k₁) negOneC)
        (lineFrame ![k₁, -1] (negOneA k₁) negOneC) := by
  have hp1 : TauCeti.curvatureCosine k₁ 1 ^ 2 + k₁ * TauCeti.curvatureSine k₁ 1 ^ 2 = 1 :=
    ckCos_sq_add_mul_ckSin_sq k₁ 1
  have hp2 : TauCeti.curvatureCosine k₁ 2 ^ 2 + k₁ * TauCeti.curvatureSine k₁ 2 ^ 2 = 1 :=
    ckCos_sq_add_mul_ckSin_sq k₁ 2
  have hch_inv : Real.cosh (4⁻¹ : ℝ) ^ 2 - Real.sinh (4⁻¹ : ℝ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hC_dot : vecDot ![k₁, -1] negOneC negOneC = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, negOneC]
  have hA_dot : vecDot ![k₁, -1] (negOneA k₁) (negOneA k₁) = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, negOneA]
    linear_combination hp2
  have hB_dot : vecDot ![k₁, -1] (negOneB k₁) (negOneB k₁) = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, negOneB]
    linear_combination hp1 + k₁ * TauCeti.curvatureSine k₁ 1 ^ 2 * hch_inv
  refine ⟨?_, ?_, ?_⟩
  · rw [planeCrossSq_lineFrame, vecCrossSq_rawSide_ac_ab, hA_dot]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, inv_pow, one_mul]
    positivity
  · rw [planeCrossSq_lineFrame, vecCrossSq_rawSide_ab_bc, hB_dot]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, inv_pow, one_mul]
    positivity
  · rw [planeCrossSq_lineFrame, vecCrossSq_rawSide_bc_ac, hC_dot]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, inv_pow, one_mul]
    positivity

/-- Non-degenerate triangle existence for all three $k_2 = -1$ planes:
anti-de Sitter ($k = (1, -1)$), Minkowski ($k = (0, -1)$), and
doubly hyperbolic ($k = (-1, -1)$). -/
theorem exists_isCKTriangle_of_k2_eq_neg_one {k₁ : ℝ} (hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1) :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle ![k₁, -1] A B C a b c α β' γ := by
  let k : Fin 2 → ℝ := ![k₁, -1]
  let C : Fin 3 → ℝ := negOneC
  let A : Fin 3 → ℝ := negOneA k₁
  let B : Fin 3 → ℝ := negOneB k₁
  have hs1 : 0 < TauCeti.curvatureSine k₁ 1 := ckSin_one_pos hk₁
  have hs2 : 0 < TauCeti.curvatureSine k₁ 2 := ckSin_two_pos hk₁
  have hp1 : TauCeti.curvatureCosine k₁ 1 ^ 2 + k₁ * TauCeti.curvatureSine k₁ 1 ^ 2 = 1 :=
    ckCos_sq_add_mul_ckSin_sq k₁ 1
  have hp2 : TauCeti.curvatureCosine k₁ 2 ^ 2 + k₁ * TauCeti.curvatureSine k₁ 2 ^ 2 = 1 :=
    ckCos_sq_add_mul_ckSin_sq k₁ 2
  have hch : Real.cosh (1 / 4 : ℝ) ^ 2 - Real.sinh (1 / 4 : ℝ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hch_inv : Real.cosh (4⁻¹ : ℝ) ^ 2 - Real.sinh (4⁻¹ : ℝ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  obtain ⟨hch_gt1, hch_lt⟩ := cosh_quarter_bounds
  obtain ⟨hc1_gt, hc1_lt, hs1_gt, hs1_lt, hc2_gt, hc2_lt, hs2_gt, hs2_lt⟩ := hyp_one_two_bounds
  have hk_char : IsCharTuple k := by
    rw [isCharTuple_iff]; intro i; fin_cases i
    · rcases hk₁ with rfl | rfl | rfl <;> simp [k]
    · simp [k]
  have hC_dot : vecDot k C C = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, C, negOneC]
  have hA_dot : vecDot k A A = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, A, negOneA, k]
    linear_combination hp2
  have hB_dot : vecDot k B B = 1 := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, B, negOneB, k]
    linear_combination hp1 + k₁ * TauCeti.curvatureSine k₁ 1 ^ 2 * hch_inv
  have hBC_dot : vecDot k B C = TauCeti.curvatureCosine k₁ 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, negOneB, C, negOneC]
  have hAC_dot : vecDot k A C = TauCeti.curvatureCosine k₁ 2 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, negOneA, C, negOneC]
  have hBC_cross : vecCross k B C = TauCeti.curvatureSine k₁ 1 := by
    have hsq : vecCrossSq k B C = TauCeti.curvatureSine k₁ 1 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, Fin.sum_univ_three, B, negOneB, C, negOneC, k]
      linear_combination TauCeti.curvatureSine k₁ 1 ^ 2 * hch_inv
    rw [vecCross_def, hsq, Real.sqrt_sq hs1.le]
  have hAC_cross : vecCross k A C = TauCeti.curvatureSine k₁ 2 := by
    rw [vecCross_fin2_eq_sqrt]; simp [A, negOneA, C, negOneC, k, Real.sqrt_sq hs2.le]
  have hAB_dot_val : vecDot k A B = TauCeti.curvatureCosine k₁ 2 * TauCeti.curvatureCosine k₁ 1 +
      k₁ * TauCeti.curvatureSine k₁ 2 * TauCeti.curvatureSine k₁ 1 * Real.cosh (1 / 4) := by
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three, A, negOneA, B, negOneB, k]
    ring
  have hlag : vecDot k A B ^ 2 + k₁ * vecCrossSq k A B = 1 := by
    have h := vecDot_sq_add_mul_vecCrossSq k A B
    rw [hA_dot, hB_dot, mul_one] at h
    simpa [k] using h
  have hdot_gt1_of_neg1 : k₁ = -1 → 1 < vecDot k A B := by
    rintro rfl
    rw [hAB_dot_val, curvatureCosine_neg_one, curvatureCosine_neg_one,
      curvatureSine_neg_one, curvatureSine_neg_one]
    have hc1_pos : 0 < Real.cosh 1 := by linarith
    have hc2_pos : 0 < Real.cosh 2 := by linarith
    have hs1_pos' : 0 < Real.sinh 1 := by linarith
    have hs2_pos' : 0 < Real.sinh 2 := by linarith
    have hp_c : (373 / 100 : ℝ) * (153 / 100) < Real.cosh 2 * Real.cosh 1 := by nlinarith
    have hp_s1 : Real.sinh 2 * Real.sinh 1 < (364 / 100) * (118 / 100) := by nlinarith
    have hp_s2 : (Real.sinh 2 * Real.sinh 1) * Real.cosh (1 / 4) <
        ((364 / 100) * (118 / 100)) * (104 / 100) := by
      nlinarith [mul_pos hs2_pos' hs1_pos']
    linarith
  have hdot_of_one : k₁ = 1 →
      vecDot k A B = Real.cos 2 * Real.cos 1 + Real.sin 2 * Real.sin 1 * Real.cosh (1 / 4) := by
    rintro rfl
    rw [hAB_dot_val, curvatureCosine_one, curvatureCosine_one,
      curvatureSine_one, curvatureSine_one]
    ring
  have hAB_cross_pos : 0 < vecCross k A B := by
    rw [vecCross_def, Real.sqrt_pos]
    rcases hk₁ with rfl | rfl | rfl
    · have hdot_gt1 := hdot_gt1_of_neg1 rfl
      nlinarith
    · have hcr : 0 < vecCross ![0, -1] (negOneA 0) (negOneB 0) := by
        have hcsq_eq : vecCrossSq ![0, -1] (negOneA 0) (negOneB 0) =
            (Real.cosh (4⁻¹ : ℝ) - 2) ^ 2 + -(Real.sinh (4⁻¹ : ℝ) ^ 2) := by
          simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, negOneA, negOneB]
        rw [vecCross_def, Real.sqrt_pos, hcsq_eq]
        have hlt_inv : Real.cosh (4⁻¹ : ℝ) < 104 / 100 := by simpa [one_div] using hch_lt
        have hid : (Real.cosh 4⁻¹ - 2) ^ 2 + -(Real.sinh 4⁻¹ ^ 2) =
            5 - 4 * Real.cosh 4⁻¹ := by linear_combination hch_inv
        linarith
      change 0 < vecCrossSq ![0, -1] (negOneA 0) (negOneB 0)
      by_contra hneg
      push Not at hneg
      have hzr : vecCross ![0, -1] (negOneA 0) (negOneB 0) = 0 := by
        rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg]
      linarith
    · have hdot_eq := hdot_of_one rfl
      have hsub : Real.cos 2 * Real.cos 1 + Real.sin 2 * Real.sin 1 = Real.cos 1 := by
        have h := Real.cos_sub 2 1; norm_num at h; exact h.symm
      have hcos1_pos : 0 < Real.cos 1 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hcos1_lt : Real.cos 1 < 3 / 4 := by
        have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 4) (y := 1)
          (by positivity) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
        rw [Real.cos_pi_div_four] at h
        have hsq2 : Real.sqrt 2 < 3 / 2 := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hsin1_pos : 0 < Real.sin 1 :=
        Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
      have hsin2_pos : 0 < Real.sin 2 :=
        Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])
      have hsin_prod_lt1 : Real.sin 2 * Real.sin 1 < 1 := by
        calc Real.sin 2 * Real.sin 1 ≤ 1 * Real.sin 1 :=
              mul_le_mul_of_nonneg_right (Real.sin_le_one 2) hsin1_pos.le
          _ < 1 * 1 := mul_lt_mul_of_pos_left (Real.sin_lt one_pos) zero_lt_one
          _ = 1 := one_mul 1
      have hsin_prod_pos : 0 < Real.sin 2 * Real.sin 1 := mul_pos hsin2_pos hsin1_pos
      have hdiff_lt : (Real.sin 2 * Real.sin 1) * (Real.cosh (1 / 4) - 1) < 4 / 100 := by
        calc (Real.sin 2 * Real.sin 1) * (Real.cosh (1 / 4) - 1) < 1 * (4 / 100) :=
              mul_lt_mul'' hsin_prod_lt1 (by linarith) hsin_prod_pos.le (by linarith)
          _ = 4 / 100 := one_mul _
      have hdiff_pos : 0 < (Real.sin 2 * Real.sin 1) * (Real.cosh (1 / 4) - 1) :=
        mul_pos hsin_prod_pos (by linarith)
      have hdot_split : vecDot k A B =
          Real.cos 1 + (Real.sin 2 * Real.sin 1) * (Real.cosh (1 / 4) - 1) := by
        linarith only [hdot_eq, hsub]
      have hdot_lt1 : vecDot k A B < 1 := by
        linarith only [hdot_split, hcos1_lt, hdiff_lt]
      have hdot_gt_neg1 : -1 < vecDot k A B := by
        linarith only [hdot_split, hcos1_pos, hdiff_pos]
      have hdot_sq_lt1 : vecDot k A B ^ 2 < 1 := by
        nlinarith only [hdot_lt1, hdot_gt_neg1]
      linarith only [hlag, hdot_sq_lt1]
  have hc_ex : ∃ c : ℝ,
      vecDot k A B = TauCeti.curvatureCosine k₁ c ∧
      vecCross k A B = TauCeti.curvatureSine k₁ c ∧ 0 < TauCeti.curvatureSine k₁ c := by
    have hcsq_nonneg : 0 ≤ vecCrossSq k A B := by
      by_contra hneg
      push Not at hneg
      have hzr : vecCross k A B = 0 := by
        rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
      exact absurd hzr hAB_cross_pos.ne'
    have hcsq_eq : vecCross k A B ^ 2 = vecCrossSq k A B := by
      rw [vecCross_def, Real.sq_sqrt hcsq_nonneg]
    rcases hk₁ with rfl | rfl | rfl
    · have hdot_gt1 := hdot_gt1_of_neg1 rfl
      have hsum_pos : 0 < vecDot k A B + vecCross k A B := by
        linarith only [hdot_gt1, hAB_cross_pos]
      have hdiff : vecDot k A B ^ 2 - vecCross k A B ^ 2 = 1 := by
        linarith only [hlag, hcsq_eq]
      have hinv : (vecDot k A B + vecCross k A B)⁻¹ = vecDot k A B - vecCross k A B :=
        inv_eq_of_mul_eq_one_right (by linear_combination hdiff)
      have hsinh_eq :
          Real.sinh (Real.log (vecDot k A B + vecCross k A B)) = vecCross k A B := by
        rw [Real.sinh_eq, Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]
        ring
      refine ⟨Real.log (vecDot k A B + vecCross k A B), ?_, ?_, ?_⟩
      · rw [curvatureCosine_neg_one, Real.cosh_eq, Real.exp_log hsum_pos, Real.exp_neg,
          Real.exp_log hsum_pos, hinv]
        ring
      · rw [curvatureSine_neg_one, hsinh_eq]
      · rw [curvatureSine_neg_one, hsinh_eq]
        exact hAB_cross_pos
    · refine ⟨vecCross k A B, ?_, ?_, ?_⟩
      · rw [curvatureCosine_zero, hAB_dot_val, curvatureCosine_zero, curvatureCosine_zero]
        ring
      · rw [curvatureSine_zero]
      · rw [curvatureSine_zero]
        exact hAB_cross_pos
    · have hsum1 : vecDot k A B ^ 2 + vecCross k A B ^ 2 = 1 := by
        linarith only [hlag, hcsq_eq]
      have hle1 : vecDot k A B ≤ 1 := by
        nlinarith only [hsum1, sq_nonneg (vecCross k A B)]
      have hge_neg1 : -1 ≤ vecDot k A B := by
        nlinarith only [hsum1, sq_nonneg (vecCross k A B)]
      have hsin_arc : Real.sin (Real.arccos (vecDot k A B)) = vecCross k A B := by
        rw [Real.sin_arccos,
          show 1 - vecDot k A B ^ 2 = vecCross k A B ^ 2 by linarith only [hsum1],
          Real.sqrt_sq hAB_cross_pos.le]
      refine ⟨Real.arccos (vecDot k A B), ?_, ?_, ?_⟩
      · rw [curvatureCosine_one, Real.cos_arccos hge_neg1 hle1]
      · rw [curvatureSine_one, hsin_arc]
      · rw [curvatureSine_one, hsin_arc]
        exact hAB_cross_pos
  rcases hc_ex with ⟨c, hAB_dot, hAB_cross, hsc_pos⟩
  have hAC_pf : IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k A C) :=
    isPlaneFrame_lineFrame hk_char hA_dot hC_dot (hAC_cross.symm ▸ hs2)
  have hAB_pf : IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k A B) :=
    isPlaneFrame_lineFrame hk_char hA_dot hB_dot (hAB_cross.symm ▸ hsc_pos)
  have hBC_pf : IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k B C) :=
    isPlaneFrame_lineFrame hk_char hB_dot hC_dot (hBC_cross.symm ▸ hs1)
  have hα_pos_dot : 0 < planeDot k (lineFrame k A C) (lineFrame k A B) :=
    negOne_alpha_pos_dot hk₁ hAC_cross hAB_cross hsc_pos
  have hβ_pos_dot : 0 < planeDot k (lineFrame k A B) (lineFrame k B C) :=
    negOne_beta_pos_dot hk₁ hAB_cross hBC_cross hsc_pos
  have hγ_pos_dot : 0 < planeDot k (lineFrame k B C) (lineFrame k A C) :=
    negOne_gamma_pos_dot hk₁ hBC_cross hAC_cross
  obtain ⟨hα_csq, hβ_csq, hγ_csq⟩ := negOne_csq_nonneg (k₁ := k₁)
  obtain ⟨α, _, hαd, hαc⟩ := exists_angle_of_isPlaneFrame (by decide : 1 < 2) hk_char
    hAC_pf hAB_pf hα_csq (fun _ ↦ hα_pos_dot)
  obtain ⟨β', _, hβd, hβc⟩ := exists_angle_of_isPlaneFrame (by decide : 1 < 2) hk_char
    hAB_pf hBC_pf hβ_csq (fun _ ↦ hβ_pos_dot)
  obtain ⟨γ, _, hγd, hγc⟩ := exists_angle_of_isPlaneFrame (by decide : 1 < 2) hk_char
    hBC_pf hAC_pf hγ_csq (fun _ ↦ hγ_pos_dot)
  exact ⟨A, B, C, 1, 2, c, α, β', γ,
    hA_dot, hB_dot, hC_dot, hBC_dot, hBC_cross, hs1, hAC_dot, hAC_cross, hs2,
    hAB_dot, hAB_cross, hsc_pos, hαd, hαc, hβd, hβc, hγd, hγc⟩

/-- **Non-degenerate triangle existence across all 6 non-degenerate-angle 2-dimensional
Cayley–Klein spaces** ($k_1 \in \{-1, 0, 1\}$, $k_2 \in \{-1, 1\}$): for every characteristic
tuple $k = (k_1, k_2) \in \{-1, 0, 1\}^2$ with $k_2 \neq 0$, there exists a non-degenerate
triangle $ABC \in \mathbb{B}^2$ satisfying `IsCKTriangle`. -/
theorem exists_isCKTriangle_of_k2_ne_zero {k : Fin 2 → ℝ} (hk : IsCharTuple k)
    (hk1_ne : k 1 ≠ 0) :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle k A B C a b c α β' γ := by
  have hk0 : k 0 = -1 ∨ k 0 = 0 ∨ k 0 = 1 := isCharTuple_iff.mp hk 0
  have hk1 : k 1 = -1 ∨ k 1 = 0 ∨ k 1 = 1 := isCharTuple_iff.mp hk 1
  have hk_eq : ![k 0, k 1] = k := by ext i; fin_cases i <;> rfl
  rw [← hk_eq]
  rcases hk1 with h1 | h1 | h1
  · rw [h1]; exact exists_isCKTriangle_of_k2_eq_neg_one hk0
  · exact absurd h1 hk1_ne
  · rw [h1]; obtain ⟨A, B, C, a, b, c, α, β, hR⟩ := exists_isCKRightTriangle_of_k2_eq_one hk0
    exact ⟨A, B, C, a, b, c, α, Real.pi - β, Real.pi / 2, hR.isCKTriangle⟩

/-- **Non-degenerate triangle existence in the co-Euclidean plane** ($k = (1, 0)$): the vertices
$C = (1, 0, 0)$, $A = (\cos 2, \sin 2, 0)$, $B = (\cos 1, \sin 1, 0)$ have side lengths
$(a, b, c) = (1, 2, 1)$ and parabolic angles $(\alpha, \beta', \gamma) = (0, 0, 0)$
satisfying `IsCKTriangle ![1, 0]`. -/
theorem exists_isCKTriangle_of_euclidean :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle ![1, 0] A B C a b c α β' γ := by
  let k : Fin 2 → ℝ := ![1, 0]
  let C : Fin 3 → ℝ := ![1, 0, 0]
  let A : Fin 3 → ℝ := ![Real.cos 2, Real.sin 2, 0]
  let B : Fin 3 → ℝ := ![Real.cos 1, Real.sin 1, 0]
  have hs1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith only [Real.pi_gt_three])
  have hs2 : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith only [Real.pi_gt_three])
  have hA_dot : vecDot k A A = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, k]
    linear_combination Real.cos_sq_add_sin_sq 2
  have hB_dot : vecDot k B B = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, k]
    linear_combination Real.cos_sq_add_sin_sq 1
  have hC_dot : vecDot k C C = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, C]
  have hBC_dot : vecDot k B C = TauCeti.curvatureCosine 1 1 := by
    rw [curvatureCosine_one]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, C]
  have hAC_dot : vecDot k A C = TauCeti.curvatureCosine 1 2 := by
    rw [curvatureCosine_one]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, C]
  have hAB_dot : vecDot k A B = TauCeti.curvatureCosine 1 1 := by
    rw [curvatureCosine_one]
    have hsub : Real.cos 2 * Real.cos 1 + Real.sin 2 * Real.sin 1 = Real.cos 1 := by
      have h := Real.cos_sub 2 1; norm_num at h; exact h.symm
    rw [← hsub]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, B, k]
  have hBC_cross : vecCross k B C = TauCeti.curvatureSine 1 1 := by
    rw [curvatureSine_one, vecCross_def]
    have hsq : vecCrossSq k B C = Real.sin 1 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, B, C, k]
    rw [hsq, Real.sqrt_sq hs1.le]
  have hAC_cross : vecCross k A C = TauCeti.curvatureSine 1 2 := by
    rw [curvatureSine_one, vecCross_def]
    have hsq : vecCrossSq k A C = Real.sin 2 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, C, k]
    rw [hsq, Real.sqrt_sq hs2.le]
  have hAB_cross : vecCross k A B = TauCeti.curvatureSine 1 1 := by
    rw [curvatureSine_one, vecCross_def]
    have hsub : Real.cos 2 * Real.sin 1 - Real.sin 2 * Real.cos 1 = -Real.sin 1 := by
      have h := Real.sin_sub 1 2; norm_num at h; linarith only [h]
    have hsq : vecCrossSq k A B = Real.sin 1 ^ 2 := by
      have h0 : vecCrossSq k A B = (Real.cos 2 * Real.sin 1 - Real.sin 2 * Real.cos 1) ^ 2 := by
        simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, B, k]
      rw [h0, hsub]; ring
    rw [hsq, Real.sqrt_sq hs1.le]
  have hk_rev : ![k 1, k 0] = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hα_dot : planeDot k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureCosine 0 0 := by
    rw [planeDot_lineFrame, hAC_cross, hAB_cross, curvatureSine_one, curvatureSine_one,
      curvatureCosine_zero]
    have hnum : vecDot ![0, 1] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
        Real.sin 2 * Real.sin 1 := by
      have h0 : vecDot ![0, 1] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
          -(Real.sin 2 * (Real.cos 2 * Real.sin 1 - Real.cos 1 * Real.sin 2)) := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
      have hsub : Real.cos 2 * Real.sin 1 - Real.cos 1 * Real.sin 2 = -Real.sin 1 := by
        have h := Real.sin_sub 1 2; norm_num at h; linarith only [h]
      rw [h0, hsub]; ring
    rw [hk_rev, hnum]
    field_simp [hs1.ne', hs2.ne']
  have hβ_dot : planeDot k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureCosine 0 0 := by
    rw [planeDot_lineFrame, hAB_cross, hBC_cross, curvatureSine_one, curvatureCosine_zero]
    have hnum : vecDot ![0, 1] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
        Real.sin 1 * Real.sin 1 := by
      have h0 : vecDot ![0, 1] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
          -((Real.cos 2 * Real.sin 1 - Real.cos 1 * Real.sin 2) * Real.sin 1) := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
      have hsub : Real.cos 2 * Real.sin 1 - Real.cos 1 * Real.sin 2 = -Real.sin 1 := by
        have h := Real.sin_sub 1 2; norm_num at h; linarith only [h]
      rw [h0, hsub]; ring
    rw [hk_rev, hnum]
    field_simp [hs1.ne']
  have hγ_dot : planeDot k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureCosine 0 0 := by
    rw [planeDot_lineFrame, hBC_cross, hAC_cross, curvatureSine_one, curvatureSine_one,
      curvatureCosine_zero]
    have hnum : vecDot ![0, 1] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
        Real.sin 1 * Real.sin 2 := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
    rw [hk_rev, hnum]
    field_simp [hs1.ne', hs2.ne']
  have hα_cross : planeCross k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureSine 0 0 := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A C) (lineFrame k A B) = 0 := by
      rw [planeCrossSq_lineFrame]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        rawSide, A, B, C, k]
    rw [h0, Real.sqrt_zero]
  have hβ_cross : planeCross k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureSine 0 0 := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A B) (lineFrame k B C) = 0 := by
      rw [planeCrossSq_lineFrame]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        rawSide, A, B, C, k]
    rw [h0, Real.sqrt_zero]
  have hγ_cross : planeCross k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureSine 0 0 := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k B C) (lineFrame k A C) = 0 := by
      rw [planeCrossSq_lineFrame]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        rawSide, A, B, C, k]
    rw [h0, Real.sqrt_zero]
  refine ⟨A, B, C, 1, 2, 1, 0, 0, 0,
    hA_dot, hB_dot, hC_dot, hBC_dot, hBC_cross, by simpa [k, curvatureSine_one] using hs1,
    hAC_dot, hAC_cross, by simpa [k, curvatureSine_one] using hs2,
    hAB_dot, hAB_cross, by simpa [k, curvatureSine_one] using hs1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [k] using hα_dot
  · simpa [k] using hα_cross
  · simpa [k] using hβ_dot
  · simpa [k] using hβ_cross
  · simpa [k] using hγ_dot
  · simpa [k] using hγ_cross

/-- **Non-degenerate triangle existence in the Galilean plane** ($k = (0, 0)$): the vertices
$A = (1, 0, 0)$, $B = (1, 1, 0)$, $C = (1, 2, 1)$ have side lengths $(a, b, c) = (1, 2, 1)$ and
Galilean angles $(\alpha, \beta', \gamma) = (1/2, 1, 1/2)$ satisfying `IsCKTriangle ![0, 0]`. -/
theorem exists_isCKTriangle_of_galilean :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle ![0, 0] A B C a b c α β' γ := by
  let k : Fin 2 → ℝ := ![0, 0]
  let A : Fin 3 → ℝ := ![1, 0, 0]
  let B : Fin 3 → ℝ := ![1, 1, 0]
  let C : Fin 3 → ℝ := ![1, 2, 1]
  have hA_dot : vecDot k A A = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, k]
  have hB_dot : vecDot k B B = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, k]
  have hC_dot : vecDot k C C = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, C, k]
  have hBC_dot : vecDot k B C = TauCeti.curvatureCosine 0 1 := by
    rw [curvatureCosine_zero]; simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, C, k]
  have hAC_dot : vecDot k A C = TauCeti.curvatureCosine 0 2 := by
    rw [curvatureCosine_zero]; simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, C, k]
  have hAB_dot : vecDot k A B = TauCeti.curvatureCosine 0 1 := by
    rw [curvatureCosine_zero]; simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, B, k]
  have hBC_cross : vecCross k B C = TauCeti.curvatureSine 0 1 := by
    rw [curvatureSine_zero, vecCross_def]
    have hsq : vecCrossSq k B C = 1 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, B, C, k]; norm_num
    rw [hsq, Real.sqrt_one]
  have hAC_cross : vecCross k A C = TauCeti.curvatureSine 0 2 := by
    rw [curvatureSine_zero, vecCross_def]
    have hsq : vecCrossSq k A C = 2 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, C, k]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hAB_cross : vecCross k A B = TauCeti.curvatureSine 0 1 := by
    rw [curvatureSine_zero, vecCross_def]
    have hsq : vecCrossSq k A B = 1 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, B, k]
    rw [hsq, Real.sqrt_one]
  have hk_rev : ![k 1, k 0] = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hα_dot :
      planeDot k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureCosine 0 (1 / 2) := by
    rw [planeDot_lineFrame, hAC_cross, hAB_cross, curvatureSine_zero, curvatureSine_zero,
      curvatureCosine_zero, hk_rev]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
  have hβ_dot :
      planeDot k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureCosine 0 1 := by
    rw [planeDot_lineFrame, hAB_cross, hBC_cross, curvatureSine_zero, curvatureCosine_zero, hk_rev]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]; norm_num
  have hγ_dot :
      planeDot k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureCosine 0 (1 / 2) := by
    rw [planeDot_lineFrame, hBC_cross, hAC_cross, curvatureSine_zero, curvatureSine_zero,
      curvatureCosine_zero, hk_rev]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]; norm_num
  have hα_cross :
      planeCross k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureSine 0 (1 / 2) := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A C) (lineFrame k A B) = (1 / 2) ^ 2 := by
      rw [planeCrossSq_lineFrame, hAC_cross, hAB_cross, curvatureSine_zero, curvatureSine_zero,
        hk_rev]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, A, B, C]
    rw [h0, Real.sqrt_sq (by norm_num)]
  have hβ_cross :
      planeCross k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureSine 0 1 := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A B) (lineFrame k B C) = 1 := by
      rw [planeCrossSq_lineFrame, hAB_cross, hBC_cross, curvatureSine_zero, hk_rev]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, A, B, C]
    rw [h0, Real.sqrt_one]
  have hγ_cross :
      planeCross k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureSine 0 (1 / 2) := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k B C) (lineFrame k A C) = (1 / 2) ^ 2 := by
      rw [planeCrossSq_lineFrame, hBC_cross, hAC_cross, curvatureSine_zero, curvatureSine_zero,
        hk_rev]
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, A, B, C]
    rw [h0, Real.sqrt_sq (by norm_num)]
  refine ⟨A, B, C, 1, 2, 1, 1 / 2, 1, 1 / 2,
    hA_dot, hB_dot, hC_dot, hBC_dot, hBC_cross, by simp,
    hAC_dot, hAC_cross, by simp,
    hAB_dot, hAB_cross, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [k] using hα_dot
  · simpa [k] using hα_cross
  · simpa [k] using hβ_dot
  · simpa [k] using hβ_cross
  · simpa [k] using hγ_dot
  · simpa [k] using hγ_cross

/-- **Non-degenerate triangle existence in the co-hyperbolic plane** ($k = (-1, 0)$): the vertices
$A = (1, 0, 0)$, $B = (\cosh 1, \sinh 1, 0)$, $C = (\cosh 2, \sinh 2, 1)$ have hyperbolic side
lengths $(a, b, c) = (1, 2, 1)$ and parabolic angles
$(\alpha, \beta', \gamma) = (1/\sinh 2, 1/\sinh 1, 1/\sinh 2)$
satisfying `IsCKTriangle ![-1, 0]`. -/
theorem exists_isCKTriangle_of_coeuclidean :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle ![-1, 0] A B C a b c α β' γ := by
  let k : Fin 2 → ℝ := ![-1, 0]
  let A : Fin 3 → ℝ := ![1, 0, 0]
  let B : Fin 3 → ℝ := ![Real.cosh 1, Real.sinh 1, 0]
  let C : Fin 3 → ℝ := ![Real.cosh 2, Real.sinh 2, 1]
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hs2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr two_pos
  have hA_dot : vecDot k A A = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, k]
  have hB_dot : vecDot k B B = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, k]
    linear_combination Real.cosh_sq_sub_sinh_sq 1
  have hC_dot : vecDot k C C = 1 := by
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, C, k]
    linear_combination Real.cosh_sq_sub_sinh_sq 2
  have hBC_dot : vecDot k B C = TauCeti.curvatureCosine (-1) 1 := by
    rw [curvatureCosine_neg_one]
    have hsub : Real.cosh 1 * Real.cosh 2 - Real.sinh 1 * Real.sinh 2 = Real.cosh 1 := by
      have h := Real.cosh_sub 2 1; norm_num at h; linarith only [h]
    simp [vecDot_def, cumChar_def, Fin.sum_univ_three, B, C, k]
    linarith only [hsub]
  have hAC_dot : vecDot k A C = TauCeti.curvatureCosine (-1) 2 := by
    rw [curvatureCosine_neg_one]; simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, C, k]
  have hAB_dot : vecDot k A B = TauCeti.curvatureCosine (-1) 1 := by
    rw [curvatureCosine_neg_one]; simp [vecDot_def, cumChar_def, Fin.sum_univ_three, A, B, k]
  have hsub_s : Real.cosh 1 * Real.sinh 2 - Real.sinh 1 * Real.cosh 2 = Real.sinh 1 := by
    have h := Real.sinh_sub 2 1; norm_num at h; linarith only [h]
  have hBC_cross : vecCross k B C = TauCeti.curvatureSine (-1) 1 := by
    rw [curvatureSine_neg_one, vecCross_def]
    have hsq : vecCrossSq k B C = Real.sinh 1 ^ 2 := by
      have h0 : vecCrossSq k B C = (Real.cosh 1 * Real.sinh 2 - Real.sinh 1 * Real.cosh 2) ^ 2 := by
        simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, B, C, k]
      rw [h0, hsub_s]
    rw [hsq, Real.sqrt_sq hs1.le]
  have hAC_cross : vecCross k A C = TauCeti.curvatureSine (-1) 2 := by
    rw [curvatureSine_neg_one, vecCross_def]
    have hsq : vecCrossSq k A C = Real.sinh 2 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, C, k]
    rw [hsq, Real.sqrt_sq hs2.le]
  have hAB_cross : vecCross k A B = TauCeti.curvatureSine (-1) 1 := by
    rw [curvatureSine_neg_one, vecCross_def]
    have hsq : vecCrossSq k A B = Real.sinh 1 ^ 2 := by
      simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.sum_univ_three, A, B, k]
    rw [hsq, Real.sqrt_sq hs1.le]
  have hk_rev : ![k 1, k 0] = ![0, -1] := by ext i; fin_cases i <;> rfl
  have hα_dot : planeDot k (lineFrame k A C) (lineFrame k A B) =
      TauCeti.curvatureCosine 0 (1 / Real.sinh 2) := by
    rw [planeDot_lineFrame, hAC_cross, hAB_cross, curvatureSine_neg_one, curvatureSine_neg_one,
      curvatureCosine_zero, hk_rev]
    have hnum : vecDot ![0, -1] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
        Real.sinh 2 * Real.sinh 1 := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]
    rw [hnum]; field_simp [hs1.ne', hs2.ne']
  have hβ_dot : planeDot k (lineFrame k A B) (lineFrame k B C) =
      TauCeti.curvatureCosine 0 (1 / Real.sinh 1) := by
    rw [planeDot_lineFrame, hAB_cross, hBC_cross, curvatureSine_neg_one,
      curvatureCosine_zero, hk_rev]
    have hnum : vecDot ![0, -1] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
        Real.sinh 1 * Real.sinh 1 := by
      have h0 : vecDot ![0, -1] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
          Real.sinh 1 * (Real.cosh 1 * Real.sinh 2 - Real.sinh 1 * Real.cosh 2) := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]; ring
      rw [h0, hsub_s]
    rw [hnum]; field_simp [hs1.ne']
  have hγ_dot : planeDot k (lineFrame k B C) (lineFrame k A C) =
      TauCeti.curvatureCosine 0 (1 / Real.sinh 2) := by
    rw [planeDot_lineFrame, hBC_cross, hAC_cross, curvatureSine_neg_one, curvatureSine_neg_one,
      curvatureCosine_zero, hk_rev]
    have hnum : vecDot ![0, -1] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
        Real.sinh 1 * Real.sinh 2 := by
      have h0 : vecDot ![0, -1] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
          (Real.cosh 1 * Real.sinh 2 - Real.sinh 1 * Real.cosh 2) * Real.sinh 2 := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, pluckerVec2_def, rawSide, A, B, C]; ring
      rw [h0, hsub_s]
    rw [hnum]; field_simp [hs1.ne', hs2.ne']
  have hα_cross : planeCross k (lineFrame k A C) (lineFrame k A B) =
      TauCeti.curvatureSine 0 (1 / Real.sinh 2) := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A C) (lineFrame k A B) = (1 / Real.sinh 2) ^ 2 := by
      rw [planeCrossSq_lineFrame, hAC_cross, hAB_cross, curvatureSine_neg_one,
        curvatureSine_neg_one, hk_rev]
      have hnum : vecCrossSq ![0, -1] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
          Real.sinh 1 ^ 2 := by
        simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
          pluckerVec2_def, rawSide, A, B, C]
      rw [hnum]; field_simp [hs1.ne', hs2.ne']
    rw [h0, Real.sqrt_sq (by positivity)]
  have hβ_cross : planeCross k (lineFrame k A B) (lineFrame k B C) =
      TauCeti.curvatureSine 0 (1 / Real.sinh 1) := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k A B) (lineFrame k B C) = (1 / Real.sinh 1) ^ 2 := by
      rw [planeCrossSq_lineFrame, hAB_cross, hBC_cross, curvatureSine_neg_one, hk_rev]
      have hnum : vecCrossSq ![0, -1] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
          Real.sinh 1 ^ 2 := by
        simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
          pluckerVec2_def, rawSide, A, B, C]
        linear_combination Real.sinh 1 ^ 2 * Real.cosh_sq_sub_sinh_sq 1
      rw [hnum]; field_simp [hs1.ne']
    rw [h0, Real.sqrt_sq (by positivity)]
  have hγ_cross : planeCross k (lineFrame k B C) (lineFrame k A C) =
      TauCeti.curvatureSine 0 (1 / Real.sinh 2) := by
    rw [curvatureSine_zero, planeCross_def]
    have h0 : planeCrossSq k (lineFrame k B C) (lineFrame k A C) = (1 / Real.sinh 2) ^ 2 := by
      rw [planeCrossSq_lineFrame, hBC_cross, hAC_cross, curvatureSine_neg_one,
        curvatureSine_neg_one, hk_rev]
      have hnum : vecCrossSq ![0, -1] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
          Real.sinh 1 ^ 2 := by
        simp [vecCrossSq_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
          pluckerVec2_def, rawSide, A, B, C]
        linear_combination Real.sinh 1 ^ 2 * Real.cosh_sq_sub_sinh_sq 2
      rw [hnum]; field_simp [hs1.ne', hs2.ne']
    rw [h0, Real.sqrt_sq (by positivity)]
  refine ⟨A, B, C, 1, 2, 1,
    1 / Real.sinh 2, 1 / Real.sinh 1, 1 / Real.sinh 2,
    hA_dot, hB_dot, hC_dot, hBC_dot, hBC_cross, by simp [curvatureSine_neg_one],
    hAC_dot, hAC_cross, by simp [curvatureSine_neg_one],
    hAB_dot, hAB_cross, by simp [curvatureSine_neg_one], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [k] using hα_dot
  · simpa [k] using hα_cross
  · simpa [k] using hβ_dot
  · simpa [k] using hβ_cross
  · simpa [k] using hγ_dot
  · simpa [k] using hγ_cross

/-- **Universal 9-space non-degenerate triangle existence**: for every characteristic tuple
$k = (k_1, k_2) \in \{-1, 0, 1\}^2$ across all 9 2-dimensional Cayley–Klein geometries, there exists
a non-degenerate triangle $ABC \in \mathbb{B}^2$ satisfying `IsCKTriangle`. -/
theorem exists_isCKTriangle {k : Fin 2 → ℝ} (hk : IsCharTuple k) :
    ∃ (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ), IsCKTriangle k A B C a b c α β' γ := by
  by_cases hk1_zero : k 1 = 0
  · have hk_eq : ![k 0, 0] = k := by
      ext i; fin_cases i
      · rfl
      · exact hk1_zero.symm
    rw [← hk_eq]
    rcases isCharTuple_iff.mp hk 0 with h0 | h0 | h0
    · rw [h0]; exact exists_isCKTriangle_of_coeuclidean
    · rw [h0]; exact exists_isCKTriangle_of_galilean
    · rw [h0]; exact exists_isCKTriangle_of_euclidean
  · exact exists_isCKTriangle_of_k2_ne_zero hk hk1_zero

end Papers.arxiv_1011_0706

end

end
