module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1011_0706.PlaneCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# General Triangles in 2-Dimensional Cayley–Klein Spaces

Formalization of general triangle trigonometry in the 2-dimensional Cayley–Klein unit ball
$\mathbb{B}^2 \subset \mathbb{PR}^2$ across all 9 combinations of characteristics
$k = (k_1, k_2) \in \{-1, 0, 1\}^2$ (`arXiv:1011.0706v1`, Section 2, Equations (13)–(25)).

## Main declarations

- `Papers.arxiv_1011_0706.lineFrame`: normalized oriented $3 \times 2$ line frame spanned by two
  points $P, Q \in \mathbb{B}^2$.
- `Papers.arxiv_1011_0706.pluckerVec2_lineFrame`,
  `Papers.arxiv_1011_0706.isPlaneFrame_lineFrame`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.lineFrame_mulVec`.
- `Papers.arxiv_1011_0706.IsCKTriangle`: triangle $ABC$ in $\mathbb{B}^2$ with side lengths
  $a, b, c$, interior angles $\alpha, \gamma$, and exterior angle $\beta'$.
- `Papers.arxiv_1011_0706.IsCKTriangle.law_of_sines`: universal Law of Sines (Eq. (13)).
- `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_I_a`,
  `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_I_b`,
  `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_I_c`: Cosine Law I (Eqs. (14)–(16)).
- `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_II_alpha`,
  `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_II_beta'`,
  `Papers.arxiv_1011_0706.IsCKTriangle.cos_law_II_gamma`: Cosine Law II (Eqs. (17)–(19)).
- `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_I_a`,
  `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_I_b`,
  `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_I_c`: Tangent Cosine Law I (Eqs. (20)–(22)).
- `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_II_alpha`,
  `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_II_beta'`,
  `Papers.arxiv_1011_0706.IsCKTriangle.tan_cos_law_II_gamma`:
  Tangent Cosine Law II (Eqs. (23)–(25)).
- `Papers.arxiv_1011_0706.printedCosLawII_gamma_false_in_elliptic`,
  `Papers.arxiv_1011_0706.printedTanCosLawI_a_false_in_hyperbolic`: explicit counterexamples to
  printed typos in Equations (19) and (20)–(22).

## Source correspondence

- Section 2, general triangle laws, Equations (13)–(25) (`main.tex` lines 179–213).

## Formalization notes

- In `main.tex` line 195 (Eq. (19)), the last factor is printed as $C_1(a)$ instead of $C_1(c)$
  (`cos_law_II_gamma`, refuted as printed in `printedCosLawII_gamma_false_in_elliptic`).
- In `main.tex` lines 199, 201, and 203 (Eqs. (20)–(22)), the final numerator terms are printed
  with $S_1^2(\alpha), S_1^2(\beta'), S_1^2(\gamma)$ instead of
  $S_2^2(\alpha), S_2^2(\beta'), S_2^2(\gamma)$ (`tan_cos_law_I_a`, `tan_cos_law_I_b`,
  `tan_cos_law_I_c`, refuted as printed in `printedTanCosLawI_a_false_in_hyperbolic`).
-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

/-! ### 1. Oriented line frames in $\mathbb{B}^2$ -/

/-- Normalized oriented $3 \times 2$ line frame spanned by two points $P, Q \in \mathbb{R}^3$
with respect to characteristic tuple $k = (k_1, k_2)$. -/
def lineFrame (k : Fin 2 → ℝ) (P Q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  let c := vecDot k P Q
  let s := vecCross k P Q
  Matrix.of ![![P 0, (Q 0 - c * P 0) / s],
              ![P 1, (Q 1 - c * P 1) / s],
              ![P 2, (Q 2 - c * P 2) / s]]

theorem lineFrame_def (k : Fin 2 → ℝ) (P Q : Fin 3 → ℝ) :
    lineFrame k P Q =
      let c := vecDot k P Q
      let s := vecCross k P Q
      Matrix.of ![![P 0, (Q 0 - c * P 0) / s],
                  ![P 1, (Q 1 - c * P 1) / s],
                  ![P 2, (Q 2 - c * P 2) / s]] := by rfl

/-- Plücker 3-vector of `lineFrame k P Q` equals `(vecCross k P Q)⁻¹` times the Plücker 3-vector
of the raw two-column matrix `[P | Q]`. -/
theorem pluckerVec2_lineFrame (k : Fin 2 → ℝ) (P Q : Fin 3 → ℝ) :
    pluckerVec2 (lineFrame k P Q) =
      (vecCross k P Q)⁻¹ • pluckerVec2 (Matrix.of ![![P 0, Q 0], ![P 1, Q 1], ![P 2, Q 2]]) := by
  ext i; fin_cases i <;>
    (simp [pluckerVec2_def, lineFrame_def]; ring)

/-- For two points $P, Q \in \mathbb{B}^2$ with $P \otimes Q > 0$, `lineFrame k P Q` is a valid
$1$-plane frame (`IsPlaneFrame`). -/
theorem isPlaneFrame_lineFrame {k : Fin 2 → ℝ} (hk : IsCharTuple k) {P Q : Fin 3 → ℝ}
    (hP : vecDot k P P = 1) (hQ : vecDot k Q Q = 1) (hs : 0 < vecCross k P Q) :
    IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k P Q) := by
  have hs_ne : vecCross k P Q ≠ 0 := hs.ne'
  have hsq0 : 0 ≤ vecCrossSq k P Q := by
    by_contra hneg
    push Not at hneg
    have hzr : vecCross k P Q = 0 := by
      rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
    linarith
  have hlag := vecDot_sq_add_mul_vecCross_sq k hsq0
  rw [hP, hQ, mul_one] at hlag
  rw [isPlaneFrame_def]
  refine ⟨fun r j hrj h0 ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases r <;> fin_cases j <;> (try exact absurd hrj (by decide))
    have hk0 : k 0 = 0 := by simpa [relChar_def] using h0
    have hP0 : P 0 ^ 2 = 1 := by
      simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0, sq] using hP
    have hc0 : vecDot k P Q = P 0 * Q 0 := by
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0]
    have hnum : Q 0 - vecDot k P Q * P 0 = 0 := by
      rw [hc0]; linear_combination -Q 0 * hP0
    simp [lineFrame_def, hnum]
  · fin_cases i <;> fin_cases j
    · simp [relChar_def, lineFrame_def, Fin.sum_univ_three]
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two] at hP
      linear_combination hP
    · simp [relChar_def, lineFrame_def, Fin.sum_univ_three]
      field_simp [hs_ne]
      have hdot : vecDot k P Q = P 0 * Q 0 + k 0 * (P 1 * Q 1) + k 0 * k 1 * (P 2 * Q 2) := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, mul_assoc]
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two] at hP
      linear_combination -hdot - vecDot k P Q * hP
    · simp [relChar_def, lineFrame_def, Fin.sum_univ_three]
      field_simp [hs_ne]
      have hdot : vecDot k P Q = P 0 * Q 0 + k 0 * (P 1 * Q 1) + k 0 * k 1 * (P 2 * Q 2) := by
        simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, mul_assoc]
      simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two] at hP
      linear_combination -hdot - vecDot k P Q * hP
    · simp [relChar_def, lineFrame_def, Fin.sum_univ_three]
      field_simp [hs_ne]
      have hlag0 : vecDot k P Q ^ 2 + k 0 * vecCross k P Q ^ 2 = 1 := by
        simpa [dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))] using hlag
      rcases isCharTuple_iff.mp hk 0 with hk0 | hk0 | hk0
      · have hP1 : P 0 * P 0 + -(P 1 * P 1) + -(k 1 * (P 2 * P 2)) = 1 := by
          simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0] using hP
        have hQ1 : Q 0 * Q 0 + -(Q 1 * Q 1) + -(k 1 * (Q 2 * Q 2)) = 1 := by
          simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0] using hQ
        have hc1 : vecDot k P Q = P 0 * Q 0 + -(P 1 * Q 1) + -(k 1 * (P 2 * Q 2)) := by
          simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0]
        rw [hk0] at hlag0 ⊢
        linear_combination -hQ1 - vecDot k P Q ^ 2 * hP1 - 2 * vecDot k P Q * hc1 + hlag0
      · have hP0 : P 0 ^ 2 = 1 := by
          simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0, sq] using hP
        have hc0 : vecDot k P Q = P 0 * Q 0 := by
          simp [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0]
        have hs2 : vecCross k P Q ^ 2 =
            (P 0 * Q 1 - P 1 * Q 0) ^ 2 + k 1 * (P 0 * Q 2 - P 2 * Q 0) ^ 2 := by
          rw [vecCross_def, Real.sq_sqrt hsq0, vecCrossSq_def]
          simp [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk0]
        rw [hk0, hc0, hs2]
        linear_combination
          ((P 1 ^ 2 * Q 0 ^ 2 - Q 1 ^ 2) + k 1 * (P 2 ^ 2 * Q 0 ^ 2 - Q 2 ^ 2)) * hP0
      · have hP1 : P 0 * P 0 + P 1 * P 1 + k 1 * (P 2 * P 2) = 1 := by
          simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0] using hP
        have hQ1 : Q 0 * Q 0 + Q 1 * Q 1 + k 1 * (Q 2 * Q 2) = 1 := by
          simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0] using hQ
        have hc1 : vecDot k P Q = P 0 * Q 0 + P 1 * Q 1 + k 1 * (P 2 * Q 2) := by
          simp [vecDot_def, cumChar_def, Fin.sum_univ_three, Fin.prod_univ_two, hk0]
        rw [hk0] at hlag0 ⊢
        linear_combination hQ1 + vecDot k P Q ^ 2 * hP1 + 2 * vecDot k P Q * hc1 - hlag0

/-- Left-multiplying two points by a generalized orthogonal matrix transforms `lineFrame` by left
matrix multiplication. -/
theorem IsGeneralizedOrthogonal.lineFrame_mulVec {k : Fin 2 → ℝ}
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsGeneralizedOrthogonal k G)
    (hk : IsCharTuple k) (P Q : Fin 3 → ℝ) :
    lineFrame k (G.mulVec P) (G.mulVec Q) = G * lineFrame k P Q := by
  rw [lineFrame_def, lineFrame_def, hG.vecDot_mulVec hk P Q, hG.vecCross_mulVec hk P Q]
  ext r j; fin_cases r <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### 2. General triangle predicate and Plücker identities -/

/-- A non-degenerate triangle $ABC$ in the 2-dimensional Cayley–Klein unit ball $\mathbb{B}^2$
with characteristics $k = (k_1, k_2)$, side lengths $a, b, c$ ($S_1(a), S_1(b), S_1(c) > 0$),
interior angles $\alpha$ (at $A$) and $\gamma$ (at $C$), and exterior angle $\beta'$ (at $B$). -/
@[expose] def IsCKTriangle (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) (a b c α β' γ : ℝ) : Prop :=
  vecDot k A A = 1 ∧ vecDot k B B = 1 ∧ vecDot k C C = 1 ∧
  vecDot k B C = TauCeti.curvatureCosine (k 0) a ∧
  vecCross k B C = TauCeti.curvatureSine (k 0) a ∧
  0 < TauCeti.curvatureSine (k 0) a ∧
  vecDot k A C = TauCeti.curvatureCosine (k 0) b ∧
  vecCross k A C = TauCeti.curvatureSine (k 0) b ∧
  0 < TauCeti.curvatureSine (k 0) b ∧
  vecDot k A B = TauCeti.curvatureCosine (k 0) c ∧
  vecCross k A B = TauCeti.curvatureSine (k 0) c ∧
  0 < TauCeti.curvatureSine (k 0) c ∧
  planeDot k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureCosine (k 1) α ∧
  planeCross k (lineFrame k A C) (lineFrame k A B) = TauCeti.curvatureSine (k 1) α ∧
  planeDot k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureCosine (k 1) β' ∧
  planeCross k (lineFrame k A B) (lineFrame k B C) = TauCeti.curvatureSine (k 1) β' ∧
  planeDot k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureCosine (k 1) γ ∧
  planeCross k (lineFrame k B C) (lineFrame k A C) = TauCeti.curvatureSine (k 1) γ

/-- The side line frame $BC$ of an `IsCKTriangle` is a valid $1$-plane frame. -/
theorem IsCKTriangle.isPlaneFrame_lineFrame_bc {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β' γ : ℝ} (hT : IsCKTriangle k A B C a b c α β' γ) (hk : IsCharTuple k) :
    IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k B C) := by
  rcases hT with ⟨_, hB, hC, _, hs_eq, hs_pos, _⟩
  exact isPlaneFrame_lineFrame hk hB hC (hs_eq.symm ▸ hs_pos)

/-- The side line frame $AC$ of an `IsCKTriangle` is a valid $1$-plane frame. -/
theorem IsCKTriangle.isPlaneFrame_lineFrame_ac {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β' γ : ℝ} (hT : IsCKTriangle k A B C a b c α β' γ) (hk : IsCharTuple k) :
    IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k A C) := by
  rcases hT with ⟨hA, _, hC, _, _, _, _, hs_eq, hs_pos, _⟩
  exact isPlaneFrame_lineFrame hk hA hC (hs_eq.symm ▸ hs_pos)

/-- The side line frame $AB$ of an `IsCKTriangle` is a valid $1$-plane frame. -/
theorem IsCKTriangle.isPlaneFrame_lineFrame_ab {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ}
    {a b c α β' γ : ℝ} (hT : IsCKTriangle k A B C a b c α β' γ) (hk : IsCharTuple k) :
    IsPlaneFrame (by decide : 1 ≤ 2) k (lineFrame k A B) := by
  rcases hT with ⟨hA, hB, _, _, _, _, _, _, _, _, hs_eq, hs_pos, _⟩
  exact isPlaneFrame_lineFrame hk hA hB (hs_eq.symm ▸ hs_pos)

/-- Generalized orthogonal transformations preserve `IsCKTriangle`. -/
theorem IsCKTriangle.map_mulVec {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk : IsCharTuple k)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsGeneralizedOrthogonal k G) :
    IsCKTriangle k (G.mulVec A) (G.mulVec B) (G.mulVec C) a b c α β' γ := by
  rcases hT with ⟨hA, hB, hC, hBCd, hBCc, hsa, hACd, hACc, hsb, hABd, hABc, hsc,
    hαd, hαc, hβd, hβc, hγd, hγc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hsa, ?_, ?_, hsb, ?_, ?_, hsc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecCross_mulVec hk]
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecCross_mulVec hk]
  · rwa [hG.vecDot_mulVec hk]
  · rwa [hG.vecCross_mulVec hk]
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeDot_mul hk]; exact hαd
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeCross_mul hk]; exact hαc
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeDot_mul hk]; exact hβd
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeCross_mul hk]; exact hβc
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeDot_mul hk]; exact hγd
  · rw [hG.lineFrame_mulVec hk, hG.lineFrame_mulVec hk, hG.planeCross_mul hk]; exact hγc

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

private lemma sin_angles_eq_abs_triDet {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 1) α =
        |triDet A B C| / (TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c) ∧
      TauCeti.curvatureSine (k 1) β' =
        |triDet A B C| / (TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c) ∧
      TauCeti.curvatureSine (k 1) γ =
        |triDet A B C| / (TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b) := by
  rcases hT with ⟨hA, hB, hC, _, hBCc, hsa, _, hACc, hsb, _, hABc, hsc,
    _, hαc, _, hβc, _, hγc⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hαc, planeCross_lineFrame, hACc, hABc, vecCross_def, vecCrossSq_rawSide_ac_ab, hA,
      one_mul, Real.sqrt_sq_eq_abs, abs_inv, abs_inv, abs_of_pos hsb, abs_of_pos hsc]
    ring
  · rw [← hβc, planeCross_lineFrame, hABc, hBCc, vecCross_def, vecCrossSq_rawSide_ab_bc, hB,
      one_mul, Real.sqrt_sq_eq_abs, abs_inv, abs_inv, abs_of_pos hsc, abs_of_pos hsa]
    ring
  · rw [← hγc, planeCross_lineFrame, hBCc, hACc, vecCross_def, vecCrossSq_rawSide_bc_ac, hC,
      one_mul, Real.sqrt_sq_eq_abs, abs_inv, abs_inv, abs_of_pos hsa, abs_of_pos hsb]
    ring

/-! ### 3. Universal Law of Sines (Equation (13)) -/

/-- Cross-multiplied Law of Sines $S_1(a) S_2(\beta') = S_1(b) S_2(\alpha)$. -/
theorem IsCKTriangle.sin_a_mul_sin_beta' {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 1) β' =
      TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 1) α := by
  obtain ⟨hα, hβ, _⟩ := sin_angles_eq_abs_triDet hT
  rcases hT with ⟨_, _, _, _, _, hsa, _, _, hsb, _, _, hsc, _⟩
  rw [hα, hβ]
  field_simp [hsa.ne', hsb.ne', hsc.ne']

/-- Cross-multiplied Law of Sines $S_1(b) S_2(\gamma) = S_1(c) S_2(\beta')$. -/
theorem IsCKTriangle.sin_b_mul_sin_gamma {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 1) γ =
      TauCeti.curvatureSine (k 0) c * TauCeti.curvatureSine (k 1) β' := by
  obtain ⟨_, hβ, hγ⟩ := sin_angles_eq_abs_triDet hT
  rcases hT with ⟨_, _, _, _, _, hsa, _, _, hsb, _, _, hsc, _⟩
  rw [hβ, hγ]
  field_simp [hsa.ne', hsb.ne', hsc.ne']

/-- **Universal Law of Sines (Equation (13))**:
$\frac{S_1(a)}{S_2(\alpha)} = \frac{S_1(b)}{S_2(\beta')} = \frac{S_1(c)}{S_2(\gamma)}$
across all 9 2-dimensional Cayley–Klein spaces. -/
theorem IsCKTriangle.law_of_sines {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (hα : TauCeti.curvatureSine (k 1) α ≠ 0)
    (hβ' : TauCeti.curvatureSine (k 1) β' ≠ 0)
    (hγ : TauCeti.curvatureSine (k 1) γ ≠ 0) :
    TauCeti.curvatureSine (k 0) a / TauCeti.curvatureSine (k 1) α =
      TauCeti.curvatureSine (k 0) b / TauCeti.curvatureSine (k 1) β' ∧
    TauCeti.curvatureSine (k 0) b / TauCeti.curvatureSine (k 1) β' =
      TauCeti.curvatureSine (k 0) c / TauCeti.curvatureSine (k 1) γ := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hα hβ']; exact hT.sin_a_mul_sin_beta'
  · rw [div_eq_div_iff hβ' hγ]; exact hT.sin_b_mul_sin_gamma

/-! ### 4. Universal Cosine Laws I and II (Equations (14)–(19)) -/

private lemma gram_identity_alpha (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot k A A * vecDot k B C - vecDot k A B * vecDot k A C =
      k 0 * vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide]
  ring

private lemma gram_identity_beta' (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot k B B * vecDot k A C - vecDot k A B * vecDot k B C =
      -k 0 * vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide]
  ring

private lemma gram_identity_gamma (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot k C C * vecDot k A B - vecDot k A C * vecDot k B C =
      k 0 * vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide]
  ring

/-- **Cosine Law I for side $a$ (Equation (14))**:
$C_1(a) = C_1(b) C_1(c) + k_1 S_1(b) S_1(c) C_2(\alpha)$. -/
theorem IsCKTriangle.cos_law_I_a {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 0) a =
      TauCeti.curvatureCosine (k 0) b * TauCeti.curvatureCosine (k 0) c +
        k 0 * TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 1) α := by
  have hg := gram_identity_alpha k A B C
  rcases hT with ⟨hA, _, _, hBCd, _, _, hACd, hACc, hsb, hABd, hABc, hsc, hαd, _⟩
  rw [← hαd, planeDot_lineFrame, hACc, hABc]
  rw [hA, one_mul, hBCd, hABd, hACd] at hg
  field_simp [hsb.ne', hsc.ne']
  linear_combination hg

/-- **Cosine Law I for side $b$ (Equation (15))**:
$C_1(b) = C_1(a) C_1(c) - k_1 S_1(a) S_1(c) C_2(\beta')$. -/
theorem IsCKTriangle.cos_law_I_b {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 0) b =
      TauCeti.curvatureCosine (k 0) a * TauCeti.curvatureCosine (k 0) c -
        k 0 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 1) β' := by
  have hg := gram_identity_beta' k A B C
  rcases hT with ⟨_, hB, _, hBCd, hBCc, hsa, hACd, _, _, hABd, hABc, hsc, _, _, hβd, _⟩
  rw [← hβd, planeDot_lineFrame, hABc, hBCc]
  rw [hB, one_mul, hACd, hABd, hBCd] at hg
  field_simp [hsa.ne', hsc.ne']
  linear_combination hg

/-- **Cosine Law I for side $c$ (Equation (16))**:
$C_1(c) = C_1(a) C_1(b) + k_1 S_1(a) S_1(b) C_2(\gamma)$. -/
theorem IsCKTriangle.cos_law_I_c {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 0) c =
      TauCeti.curvatureCosine (k 0) a * TauCeti.curvatureCosine (k 0) b +
        k 0 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b *
          TauCeti.curvatureCosine (k 1) γ := by
  have hg := gram_identity_gamma k A B C
  rcases hT with ⟨_, _, hC, hBCd, hBCc, hsa, hACd, hACc, hsb, hABd, _, _, _, _, _, _, hγd, _⟩
  rw [← hγd, planeDot_lineFrame, hBCc, hACc]
  rw [hC, one_mul, hABd, hACd, hBCd] at hg
  field_simp [hsa.ne', hsb.ne']
  linear_combination hg

private lemma dual_gram_alpha (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide B C)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) -
      vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
      k 1 * triDet A B C ^ 2 * vecDot k B C := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide, triDet]
  ring

private lemma dual_gram_beta' (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A C)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) -
      vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
      -k 1 * triDet A B C ^ 2 * vecDot k A C := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide, triDet]
  ring

private lemma dual_gram_gamma (k : Fin 2 → ℝ) (A B C : Fin 3 → ℝ) :
    vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide A B)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) -
      vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) *
        vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
      k 1 * triDet A B C ^ 2 * vecDot k A B := by
  simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide, triDet]
  ring

private lemma rawSide_norm_eq_vecCrossSq (k : Fin 2 → ℝ) (P Q : Fin 3 → ℝ) :
    vecDot ![k 1, k 0] (pluckerVec2 (rawSide P Q)) (pluckerVec2 (rawSide P Q)) =
      vecCrossSq k P Q := by
  rw [vecCrossSq_def]
  simp [vecDot_def, relChar_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
    pluckerVec2_def, rawSide]
  ring

private lemma rawSide_dots_of_isCKTriangle {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    vecDot ![k 1, k 0] (pluckerVec2 (rawSide A C)) (pluckerVec2 (rawSide A B)) =
        TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 1) α ∧
      vecDot ![k 1, k 0] (pluckerVec2 (rawSide A B)) (pluckerVec2 (rawSide B C)) =
        TauCeti.curvatureSine (k 0) c * TauCeti.curvatureSine (k 0) a *
          TauCeti.curvatureCosine (k 1) β' ∧
      vecDot ![k 1, k 0] (pluckerVec2 (rawSide B C)) (pluckerVec2 (rawSide A C)) =
        TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b *
          TauCeti.curvatureCosine (k 1) γ := by
  rcases hT with ⟨_, _, _, _, hBCc, hsa, _, hACc, hsb, _, hABc, hsc,
    hαd, _, hβd, _, hγd, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hαd, planeDot_lineFrame, hACc, hABc]; field_simp [hsb.ne', hsc.ne']
  · rw [← hβd, planeDot_lineFrame, hABc, hBCc]; field_simp [hsc.ne', hsa.ne']
  · rw [← hγd, planeDot_lineFrame, hBCc, hACc]; field_simp [hsa.ne', hsb.ne']

/-- **Cosine Law II for angle $\alpha$ (Equation (17))**:
$C_2(\alpha) = C_2(\beta') C_2(\gamma) + k_2 S_2(\beta') S_2(\gamma) C_1(a)$. -/
theorem IsCKTriangle.cos_law_II_alpha {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 1) α =
      TauCeti.curvatureCosine (k 1) β' * TauCeti.curvatureCosine (k 1) γ +
        k 1 * TauCeti.curvatureSine (k 1) β' * TauCeti.curvatureSine (k 1) γ *
          TauCeti.curvatureCosine (k 0) a := by
  obtain ⟨_, hβs, hγs⟩ := sin_angles_eq_abs_triDet hT
  obtain ⟨h1, h2, h3⟩ := rawSide_dots_of_isCKTriangle hT
  have hd := dual_gram_alpha k A B C
  rw [rawSide_norm_eq_vecCrossSq] at hd
  rcases hT with ⟨_, _, _, hBCd, hBCc, hsa, _, _, hsb, _, _, hsc, _⟩
  have hBCsq : vecCrossSq k B C = TauCeti.curvatureSine (k 0) a ^ 2 := by
    have h0 : 0 ≤ vecCrossSq k B C := by
      by_contra hneg
      push Not at hneg
      have hzr : vecCross k B C = 0 := by
        rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
      linarith [hBCc, hsa]
    rw [← hBCc, vecCross_def, Real.sq_sqrt h0]
  rw [hBCsq, hBCd, h1, h2, h3] at hd
  rw [hβs, hγs]
  have habs : |triDet A B C| ^ 2 = triDet A B C ^ 2 := sq_abs _
  field_simp [hsa.ne', hsb.ne', hsc.ne']
  rw [habs]
  linear_combination hd

/-- **Cosine Law II for exterior angle $\beta'$ (Equation (18))**:
$C_2(\beta') = C_2(\alpha) C_2(\gamma) - k_2 S_2(\alpha) S_2(\gamma) C_1(b)$. -/
theorem IsCKTriangle.cos_law_II_beta' {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 1) β' =
      TauCeti.curvatureCosine (k 1) α * TauCeti.curvatureCosine (k 1) γ -
        k 1 * TauCeti.curvatureSine (k 1) α * TauCeti.curvatureSine (k 1) γ *
          TauCeti.curvatureCosine (k 0) b := by
  obtain ⟨hαs, _, hγs⟩ := sin_angles_eq_abs_triDet hT
  obtain ⟨h1, h2, h3⟩ := rawSide_dots_of_isCKTriangle hT
  have hd := dual_gram_beta' k A B C
  rw [rawSide_norm_eq_vecCrossSq] at hd
  rcases hT with ⟨_, _, _, _, _, hsa, hACd, hACc, hsb, _, _, hsc, _⟩
  have hACsq : vecCrossSq k A C = TauCeti.curvatureSine (k 0) b ^ 2 := by
    have h0 : 0 ≤ vecCrossSq k A C := by
      by_contra hneg
      push Not at hneg
      have hzr : vecCross k A C = 0 := by
        rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
      linarith [hACc, hsb]
    rw [← hACc, vecCross_def, Real.sq_sqrt h0]
  rw [hACsq, hACd, h1, h2, h3] at hd
  rw [hαs, hγs]
  have habs : |triDet A B C| ^ 2 = triDet A B C ^ 2 := sq_abs _
  field_simp [hsa.ne', hsb.ne', hsc.ne']
  rw [habs]
  linear_combination hd

/-- **Cosine Law II for angle $\gamma$ (repaired Equation (19))**:
$C_2(\gamma) = C_2(\alpha) C_2(\beta') + k_2 S_2(\alpha) S_2(\beta') C_1(c)$. -/
theorem IsCKTriangle.cos_law_II_gamma {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureCosine (k 1) γ =
      TauCeti.curvatureCosine (k 1) α * TauCeti.curvatureCosine (k 1) β' +
        k 1 * TauCeti.curvatureSine (k 1) α * TauCeti.curvatureSine (k 1) β' *
          TauCeti.curvatureCosine (k 0) c := by
  obtain ⟨hαs, hβs, _⟩ := sin_angles_eq_abs_triDet hT
  obtain ⟨h1, h2, h3⟩ := rawSide_dots_of_isCKTriangle hT
  have hd := dual_gram_gamma k A B C
  rw [rawSide_norm_eq_vecCrossSq] at hd
  rcases hT with ⟨_, _, _, _, _, hsa, _, _, hsb, hABd, hABc, hsc, _⟩
  have hABsq : vecCrossSq k A B = TauCeti.curvatureSine (k 0) c ^ 2 := by
    have h0 : 0 ≤ vecCrossSq k A B := by
      by_contra hneg
      push Not at hneg
      have hzr : vecCross k A B = 0 := by
        rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
      linarith [hABc, hsc]
    rw [← hABc, vecCross_def, Real.sq_sqrt h0]
  rw [hABsq, hABd, h1, h2, h3] at hd
  rw [hαs, hβs]
  have habs : |triDet A B C| ^ 2 = triDet A B C ^ 2 := sq_abs _
  field_simp [hsa.ne', hsb.ne', hsc.ne']
  rw [habs]
  linear_combination hd

/-! ### 5. Universal Tangent Cosine Laws I and II (Equations (20)–(25)) -/

private lemma parabolic_side_sq {k : Fin 2 → ℝ} {X Y : Fin 3 → ℝ} {s : ℝ}
    (hk0 : k 0 = 0) (hXYc : vecCross k X Y = TauCeti.curvatureSine (k 0) s)
    (hs : 0 < TauCeti.curvatureSine (k 0) s) :
    TauCeti.curvatureSine (k 0) s ^ 2 =
      (X 0 * Y 1 - X 1 * Y 0) ^ 2 + k 1 * (X 0 * Y 2 - X 2 * Y 0) ^ 2 := by
  have h0 : 0 ≤ vecCrossSq k X Y := by
    by_contra hneg
    push Not at hneg
    have hzr : vecCross k X Y = 0 := by
      rw [vecCross_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
    linarith
  rw [← hXYc, vecCross_def, Real.sq_sqrt h0, vecCrossSq_def]
  simp [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk0]

private lemma parabolic_zero_coords {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk0 : k 0 = 0) :
    A 0 ^ 2 = 1 ∧ B 0 ^ 2 = 1 ∧ C 0 ^ 2 = 1 ∧
      B 0 * C 0 = 1 ∧ A 0 * C 0 = 1 ∧ A 0 * B 0 = 1 := by
  rcases hT with ⟨hA, hB, hC, hBCd, _, _, hACd, _, _, hABd, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0, sq] using hA
  · simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0, sq] using hB
  · simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0, sq] using hC
  · have : B 0 * C 0 = TauCeti.curvatureCosine 0 a := by
      simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0] using hBCd
    simpa [curvatureCosine_zero] using this
  · have : A 0 * C 0 = TauCeti.curvatureCosine 0 b := by
      simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0] using hACd
    simpa [curvatureCosine_zero] using this
  · have : A 0 * B 0 = TauCeti.curvatureCosine 0 c := by
      simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk0] using hABd
    simpa [curvatureCosine_zero] using this

private lemma parabolic_det_sq_law {k1 A0 B0 C0 A1 B1 C1 A2 B2 C2 : ℝ}
    (hA0 : A0 ^ 2 = 1) (hB0 : B0 ^ 2 = 1) (hC0 : C0 ^ 2 = 1) (hBC0 : B0 * C0 = 1) :
    (B0 * C1 - B1 * C0) ^ 2 + k1 * (B0 * C2 - B2 * C0) ^ 2 =
      ((A0 * C1 - A1 * C0) ^ 2 + k1 * (A0 * C2 - A2 * C0) ^ 2) +
        ((A0 * B1 - A1 * B0) ^ 2 + k1 * (A0 * B2 - A2 * B0) ^ 2) -
        2 * ((A0 * C1 - A1 * C0) * (A0 * B1 - A1 * B0) +
          k1 * ((A0 * C2 - A2 * C0) * (A0 * B2 - A2 * B0))) := by
  linear_combination
    (C1 ^ 2 + k1 * C2 ^ 2 - 2 * A0 * A1 * (C1 - B1) * C0 -
      2 * k1 * A0 * A2 * (C2 - B2) * C0 - A1 ^ 2 - k1 * A2 ^ 2) * hB0 +
    (B1 ^ 2 + k1 * B2 ^ 2 - A1 ^ 2 - k1 * A2 ^ 2) * hC0 +
    (-2 * (B1 * C1 + k1 * B2 * C2) + 2 * A0 * A1 * (C1 - B1) * B0 +
      2 * k1 * A0 * A2 * (C2 - B2) * B0 + 2 * (A1 ^ 2 + k1 * A2 ^ 2)) * hBC0 -
    ((C1 - B1) ^ 2 + k1 * (C2 - B2) ^ 2) * hA0

private lemma parabolic_sin_sq_a {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk0 : k 0 = 0) :
    TauCeti.curvatureSine (k 0) a ^ 2 =
      TauCeti.curvatureSine (k 0) b ^ 2 + TauCeti.curvatureSine (k 0) c ^ 2 -
        2 * TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 1) α := by
  obtain ⟨hA0, hB0, hC0, hBC0, _, _⟩ := parabolic_zero_coords hT hk0
  rcases hT with ⟨_, _, _, _, hBCc, hsa, _, hACc, hsb, _, hABc, hsc, hαd, _⟩
  have hBCsq := parabolic_side_sq hk0 hBCc hsa
  have hACsq := parabolic_side_sq hk0 hACc hsb
  have hABsq := parabolic_side_sq hk0 hABc hsc
  have hdot : TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c *
      TauCeti.curvatureCosine (k 1) α =
      (A 0 * C 1 - A 1 * C 0) * (A 0 * B 1 - A 1 * B 0) +
        k 1 * ((A 0 * C 2 - A 2 * C 0) * (A 0 * B 2 - A 2 * B 0)) := by
    have hp : planeDot k (lineFrame k A C) (lineFrame k A B) =
        ((A 0 * C 1 - A 1 * C 0) * (A 0 * B 1 - A 1 * B 0) +
          k 1 * ((A 0 * C 2 - A 2 * C 0) * (A 0 * B 2 - A 2 * B 0))) /
          (TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c) := by
      rw [planeDot_lineFrame, hACc, hABc]
      simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, hk0]
      ring
    rw [← hαd, hp]; field_simp [hsb.ne', hsc.ne']
  rw [hBCsq, hACsq, hABsq]
  linear_combination (parabolic_det_sq_law hA0 hB0 hC0 hBC0 :
    (B 0 * C 1 - B 1 * C 0) ^ 2 + k 1 * (B 0 * C 2 - B 2 * C 0) ^ 2 =
      ((A 0 * C 1 - A 1 * C 0) ^ 2 + k 1 * (A 0 * C 2 - A 2 * C 0) ^ 2) +
        ((A 0 * B 1 - A 1 * B 0) ^ 2 + k 1 * (A 0 * B 2 - A 2 * B 0) ^ 2) -
        2 * ((A 0 * C 1 - A 1 * C 0) * (A 0 * B 1 - A 1 * B 0) +
          k 1 * ((A 0 * C 2 - A 2 * C 0) * (A 0 * B 2 - A 2 * B 0)))) + 2 * hdot

private lemma parabolic_sin_sq_b {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk0 : k 0 = 0) :
    TauCeti.curvatureSine (k 0) b ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 + TauCeti.curvatureSine (k 0) c ^ 2 +
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 1) β' := by
  obtain ⟨hA0, hB0, hC0, _, hAC0, _⟩ := parabolic_zero_coords hT hk0
  rcases hT with ⟨_, _, _, _, hBCc, hsa, _, hACc, hsb, _, hABc, hsc, _, _, hβd, _⟩
  have hBCsq := parabolic_side_sq hk0 hBCc hsa
  have hACsq := parabolic_side_sq hk0 hACc hsb
  have hABsq := parabolic_side_sq hk0 hABc hsc
  have hdot : TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c *
      TauCeti.curvatureCosine (k 1) β' =
      (A 0 * B 1 - A 1 * B 0) * (B 0 * C 1 - B 1 * C 0) +
        k 1 * ((A 0 * B 2 - A 2 * B 0) * (B 0 * C 2 - B 2 * C 0)) := by
    have hp : planeDot k (lineFrame k A B) (lineFrame k B C) =
        ((A 0 * B 1 - A 1 * B 0) * (B 0 * C 1 - B 1 * C 0) +
          k 1 * ((A 0 * B 2 - A 2 * B 0) * (B 0 * C 2 - B 2 * C 0))) /
          (TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c) := by
      rw [planeDot_lineFrame, hABc, hBCc]
      simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, hk0]
      ring
    rw [← hβd, hp]; field_simp [hsa.ne', hsc.ne']
  rw [hBCsq, hACsq, hABsq]
  linear_combination (parabolic_det_sq_law hB0 hA0 hC0 hAC0 :
    (A 0 * C 1 - A 1 * C 0) ^ 2 + k 1 * (A 0 * C 2 - A 2 * C 0) ^ 2 =
      ((B 0 * C 1 - B 1 * C 0) ^ 2 + k 1 * (B 0 * C 2 - B 2 * C 0) ^ 2) +
        ((B 0 * A 1 - B 1 * A 0) ^ 2 + k 1 * (B 0 * A 2 - B 2 * A 0) ^ 2) -
        2 * ((B 0 * C 1 - B 1 * C 0) * (B 0 * A 1 - B 1 * A 0) +
          k 1 * ((B 0 * C 2 - B 2 * C 0) * (B 0 * A 2 - B 2 * A 0)))) - 2 * hdot

private lemma parabolic_sin_sq_c {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk0 : k 0 = 0) :
    TauCeti.curvatureSine (k 0) c ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 + TauCeti.curvatureSine (k 0) b ^ 2 -
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b *
          TauCeti.curvatureCosine (k 1) γ := by
  obtain ⟨hA0, hB0, hC0, _, _, hAB0⟩ := parabolic_zero_coords hT hk0
  rcases hT with ⟨_, _, _, _, hBCc, hsa, _, hACc, hsb, _, hABc, hsc, _, _, _, _, hγd, _⟩
  have hBCsq := parabolic_side_sq hk0 hBCc hsa
  have hACsq := parabolic_side_sq hk0 hACc hsb
  have hABsq := parabolic_side_sq hk0 hABc hsc
  have hdot : TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b *
      TauCeti.curvatureCosine (k 1) γ =
      (B 0 * C 1 - B 1 * C 0) * (A 0 * C 1 - A 1 * C 0) +
        k 1 * ((B 0 * C 2 - B 2 * C 0) * (A 0 * C 2 - A 2 * C 0)) := by
    have hp : planeDot k (lineFrame k B C) (lineFrame k A C) =
        ((B 0 * C 1 - B 1 * C 0) * (A 0 * C 1 - A 1 * C 0) +
          k 1 * ((B 0 * C 2 - B 2 * C 0) * (A 0 * C 2 - A 2 * C 0))) /
          (TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b) := by
      rw [planeDot_lineFrame, hBCc, hACc]
      simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
        pluckerVec2_def, rawSide, hk0]
      ring
    rw [← hγd, hp]; field_simp [hsa.ne', hsb.ne']
  rw [hBCsq, hACsq, hABsq]
  linear_combination (parabolic_det_sq_law hC0 hA0 hB0 hAB0 :
    (A 0 * B 1 - A 1 * B 0) ^ 2 + k 1 * (A 0 * B 2 - A 2 * B 0) ^ 2 =
      ((C 0 * B 1 - C 1 * B 0) ^ 2 + k 1 * (C 0 * B 2 - C 2 * B 0) ^ 2) +
        ((C 0 * A 1 - C 1 * A 0) ^ 2 + k 1 * (C 0 * A 2 - C 2 * A 0) ^ 2) -
        2 * ((C 0 * B 1 - C 1 * B 0) * (C 0 * A 1 - C 1 * A 0) +
          k 1 * ((C 0 * B 2 - C 2 * B 0) * (C 0 * A 2 - C 2 * A 0)))) + 2 * hdot

private lemma sin_sq_law_I_a {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 0) a ^ 2 =
      TauCeti.curvatureSine (k 0) b ^ 2 * TauCeti.curvatureCosine (k 0) c ^ 2 +
        TauCeti.curvatureCosine (k 0) b ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 -
        2 * TauCeti.curvatureSine (k 0) b * TauCeti.curvatureCosine (k 0) b *
          TauCeti.curvatureSine (k 0) c * TauCeti.curvatureCosine (k 0) c *
          TauCeti.curvatureCosine (k 1) α +
        k 0 * k 1 * TauCeti.curvatureSine (k 0) b ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 1) α ^ 2 := by
  by_cases hk0 : k 0 = 0
  · rw [parabolic_sin_sq_a hT hk0, hk0, curvatureCosine_zero, curvatureCosine_zero]; ring
  · have hcos := hT.cos_law_I_a
    have hpa := ckCos_sq_add_mul_ckSin_sq (k 0) a
    have hpb := ckCos_sq_add_mul_ckSin_sq (k 0) b
    have hpc := ckCos_sq_add_mul_ckSin_sq (k 0) c
    have hpα := ckCos_sq_add_mul_ckSin_sq (k 1) α
    apply mul_left_cancel₀ hk0
    linear_combination hpa -
      ((TauCeti.curvatureCosine (k 0) c ^ 2 + k 0 * TauCeti.curvatureSine (k 0) c ^ 2) *
        hpb + hpc) -
      (TauCeti.curvatureCosine (k 0) a + TauCeti.curvatureCosine (k 0) b *
        TauCeti.curvatureCosine (k 0) c + k 0 * TauCeti.curvatureSine (k 0) b *
        TauCeti.curvatureSine (k 0) c * TauCeti.curvatureCosine (k 1) α) * hcos -
      k 0 ^ 2 * TauCeti.curvatureSine (k 0) b ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 * hpα

private lemma sin_sq_law_I_b {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 0) b ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureCosine (k 0) c ^ 2 +
        TauCeti.curvatureCosine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 +
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureCosine (k 0) a *
          TauCeti.curvatureSine (k 0) c * TauCeti.curvatureCosine (k 0) c *
          TauCeti.curvatureCosine (k 1) β' +
        k 0 * k 1 * TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 1) β' ^ 2 := by
  by_cases hk0 : k 0 = 0
  · rw [parabolic_sin_sq_b hT hk0, hk0, curvatureCosine_zero, curvatureCosine_zero]; ring
  · have hcos := hT.cos_law_I_b
    have hpa := ckCos_sq_add_mul_ckSin_sq (k 0) a
    have hpb := ckCos_sq_add_mul_ckSin_sq (k 0) b
    have hpc := ckCos_sq_add_mul_ckSin_sq (k 0) c
    have hpβ := ckCos_sq_add_mul_ckSin_sq (k 1) β'
    apply mul_left_cancel₀ hk0
    linear_combination hpb -
      ((TauCeti.curvatureCosine (k 0) c ^ 2 + k 0 * TauCeti.curvatureSine (k 0) c ^ 2) *
        hpa + hpc) -
      (TauCeti.curvatureCosine (k 0) b + TauCeti.curvatureCosine (k 0) a *
        TauCeti.curvatureCosine (k 0) c - k 0 * TauCeti.curvatureSine (k 0) a *
        TauCeti.curvatureSine (k 0) c * TauCeti.curvatureCosine (k 1) β') * hcos -
      k 0 ^ 2 * TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) c ^ 2 * hpβ

private lemma sin_sq_law_I_c {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 0) c ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureCosine (k 0) b ^ 2 +
        TauCeti.curvatureCosine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) b ^ 2 -
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureCosine (k 0) a *
          TauCeti.curvatureSine (k 0) b * TauCeti.curvatureCosine (k 0) b *
          TauCeti.curvatureCosine (k 1) γ +
        k 0 * k 1 * TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) b ^ 2 *
          TauCeti.curvatureSine (k 1) γ ^ 2 := by
  by_cases hk0 : k 0 = 0
  · rw [parabolic_sin_sq_c hT hk0, hk0, curvatureCosine_zero, curvatureCosine_zero]; ring
  · have hcos := hT.cos_law_I_c
    have hpa := ckCos_sq_add_mul_ckSin_sq (k 0) a
    have hpb := ckCos_sq_add_mul_ckSin_sq (k 0) b
    have hpc := ckCos_sq_add_mul_ckSin_sq (k 0) c
    have hpγ := ckCos_sq_add_mul_ckSin_sq (k 1) γ
    apply mul_left_cancel₀ hk0
    linear_combination hpc -
      ((TauCeti.curvatureCosine (k 0) b ^ 2 + k 0 * TauCeti.curvatureSine (k 0) b ^ 2) *
        hpa + hpb) -
      (TauCeti.curvatureCosine (k 0) c + TauCeti.curvatureCosine (k 0) a *
        TauCeti.curvatureCosine (k 0) b + k 0 * TauCeti.curvatureSine (k 0) a *
        TauCeti.curvatureSine (k 0) b * TauCeti.curvatureCosine (k 1) γ) * hcos -
      k 0 ^ 2 * TauCeti.curvatureSine (k 0) a ^ 2 * TauCeti.curvatureSine (k 0) b ^ 2 * hpγ

/-- **Tangent Cosine Law I for side $a$ (repaired Equation (20))**:
$T_1^2(a) = \frac{T_1^2(b) + T_1^2(c) - 2 T_1(b) T_1(c) C_2(\alpha)
+ k_1 k_2 T_1^2(b) T_1^2(c) S_2^2(\alpha)}{(1 + k_1 T_1(b) T_1(c) C_2(\alpha))^2}$. -/
theorem IsCKTriangle.tan_cos_law_I_a {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (ha : TauCeti.curvatureCosine (k 0) a ≠ 0)
    (hb : TauCeti.curvatureCosine (k 0) b ≠ 0)
    (hc : TauCeti.curvatureCosine (k 0) c ≠ 0) :
    ckTan (k 0) a ^ 2 =
      (ckTan (k 0) b ^ 2 + ckTan (k 0) c ^ 2 -
        2 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α +
        k 0 * k 1 * ckTan (k 0) b ^ 2 * ckTan (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 1) α ^ 2) /
      (1 + k 0 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α) ^ 2 := by
  have hcos := hT.cos_law_I_a
  have hsin := sin_sq_law_I_a hT
  have hquot : 1 + k 0 * (TauCeti.curvatureSine (k 0) b / TauCeti.curvatureCosine (k 0) b) *
      (TauCeti.curvatureSine (k 0) c / TauCeti.curvatureCosine (k 0) c) *
      TauCeti.curvatureCosine (k 1) α =
      TauCeti.curvatureCosine (k 0) a /
        (TauCeti.curvatureCosine (k 0) b * TauCeti.curvatureCosine (k 0) c) := by
    rw [hcos]; field_simp [hb, hc]
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [ha, hb, hc]
  rw [hsin]; ring

/-- **Tangent Cosine Law I for side $b$ (repaired Equation (21))**. -/
theorem IsCKTriangle.tan_cos_law_I_b {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (ha : TauCeti.curvatureCosine (k 0) a ≠ 0)
    (hb : TauCeti.curvatureCosine (k 0) b ≠ 0)
    (hc : TauCeti.curvatureCosine (k 0) c ≠ 0) :
    ckTan (k 0) b ^ 2 =
      (ckTan (k 0) a ^ 2 + ckTan (k 0) c ^ 2 +
        2 * ckTan (k 0) a * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) β' +
        k 0 * k 1 * ckTan (k 0) a ^ 2 * ckTan (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 1) β' ^ 2) /
      (1 - k 0 * ckTan (k 0) a * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) β') ^ 2 := by
  have hcos := hT.cos_law_I_b
  have hsin := sin_sq_law_I_b hT
  have hquot : 1 - k 0 * (TauCeti.curvatureSine (k 0) a / TauCeti.curvatureCosine (k 0) a) *
      (TauCeti.curvatureSine (k 0) c / TauCeti.curvatureCosine (k 0) c) *
      TauCeti.curvatureCosine (k 1) β' =
      TauCeti.curvatureCosine (k 0) b /
        (TauCeti.curvatureCosine (k 0) a * TauCeti.curvatureCosine (k 0) c) := by
    rw [hcos]; field_simp [ha, hc]
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [ha, hb, hc]
  rw [hsin]; ring

/-- **Tangent Cosine Law I for side $c$ (repaired Equation (22))**. -/
theorem IsCKTriangle.tan_cos_law_I_c {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (ha : TauCeti.curvatureCosine (k 0) a ≠ 0)
    (hb : TauCeti.curvatureCosine (k 0) b ≠ 0)
    (hc : TauCeti.curvatureCosine (k 0) c ≠ 0) :
    ckTan (k 0) c ^ 2 =
      (ckTan (k 0) a ^ 2 + ckTan (k 0) b ^ 2 -
        2 * ckTan (k 0) a * ckTan (k 0) b * TauCeti.curvatureCosine (k 1) γ +
        k 0 * k 1 * ckTan (k 0) a ^ 2 * ckTan (k 0) b ^ 2 *
          TauCeti.curvatureSine (k 1) γ ^ 2) /
      (1 + k 0 * ckTan (k 0) a * ckTan (k 0) b * TauCeti.curvatureCosine (k 1) γ) ^ 2 := by
  have hcos := hT.cos_law_I_c
  have hsin := sin_sq_law_I_c hT
  have hquot : 1 + k 0 * (TauCeti.curvatureSine (k 0) a / TauCeti.curvatureCosine (k 0) a) *
      (TauCeti.curvatureSine (k 0) b / TauCeti.curvatureCosine (k 0) b) *
      TauCeti.curvatureCosine (k 1) γ =
      TauCeti.curvatureCosine (k 0) c /
        (TauCeti.curvatureCosine (k 0) a * TauCeti.curvatureCosine (k 0) b) := by
    rw [hcos]; field_simp [ha, hb]
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [ha, hb, hc]
  rw [hsin]; ring

private lemma parabolic_side_rels {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) (hk1 : k 1 = 0) :
    (TauCeti.curvatureSine (k 0) a ^ 2 =
      TauCeti.curvatureSine (k 0) b ^ 2 + TauCeti.curvatureSine (k 0) c ^ 2 -
        2 * TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 0) a) ∧
    (TauCeti.curvatureSine (k 0) b ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 + TauCeti.curvatureSine (k 0) c ^ 2 +
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c *
          TauCeti.curvatureCosine (k 0) b) ∧
    (TauCeti.curvatureSine (k 0) c ^ 2 =
      TauCeti.curvatureSine (k 0) a ^ 2 + TauCeti.curvatureSine (k 0) b ^ 2 -
        2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b *
          TauCeti.curvatureCosine (k 0) c) := by
  obtain ⟨hA, hB, hC, hBCd, hBCc, hsa, hACd, hACc, hsb, hABd, hABc, hsc,
    hαd, _, hβd, _, hγd, _⟩ := hT
  have hBCsq : (B 0 * C 1 - B 1 * C 0) ^ 2 = TauCeti.curvatureSine (k 0) a ^ 2 := by
    rw [← hBCc, vecCross_def, Real.sq_sqrt (by
      rw [vecCrossSq_def]
      simpa [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1] using
        sq_nonneg (B 0 * C 1 - B 1 * C 0)), vecCrossSq_def]
    simp [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1]
  have hACsq : (A 0 * C 1 - A 1 * C 0) ^ 2 = TauCeti.curvatureSine (k 0) b ^ 2 := by
    rw [← hACc, vecCross_def, Real.sq_sqrt (by
      rw [vecCrossSq_def]
      simpa [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1] using
        sq_nonneg (A 0 * C 1 - A 1 * C 0)), vecCrossSq_def]
    simp [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1]
  have hABsq : (A 0 * B 1 - A 1 * B 0) ^ 2 = TauCeti.curvatureSine (k 0) c ^ 2 := by
    rw [← hABc, vecCross_def, Real.sq_sqrt (by
      rw [vecCrossSq_def]
      simpa [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1] using
        sq_nonneg (A 0 * B 1 - A 1 * B 0)), vecCrossSq_def]
    simp [Fin.sum_univ_three, relChar_def, cumChar_def, Fin.prod_univ_two, hk1]
  set da := (B 0 * C 1 - B 1 * C 0) / TauCeti.curvatureSine (k 0) a
  set db := (A 0 * C 1 - A 1 * C 0) / TauCeti.curvatureSine (k 0) b
  set dc := (A 0 * B 1 - A 1 * B 0) / TauCeti.curvatureSine (k 0) c
  have hda2 : da ^ 2 = 1 := by
    dsimp [da]; rw [div_pow, hBCsq, div_self (pow_ne_zero 2 hsa.ne')]
  have hdb2 : db ^ 2 = 1 := by
    dsimp [db]; rw [div_pow, hACsq, div_self (pow_ne_zero 2 hsb.ne')]
  have hdc2 : dc ^ 2 = 1 := by
    dsimp [dc]; rw [div_pow, hABsq, div_self (pow_ne_zero 2 hsc.ne')]
  have hbc_prod : db * dc = 1 := by
    have hp := hαd
    rw [planeDot_lineFrame, hACc, hABc, hk1, curvatureCosine_zero] at hp
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
      pluckerVec2_def, rawSide] at hp
    dsimp [db, dc]; field_simp [hsb.ne', hsc.ne'] at hp ⊢; linear_combination hp
  have hab_prod : dc * da = 1 := by
    have hp := hβd
    rw [planeDot_lineFrame, hABc, hBCc, hk1, curvatureCosine_zero] at hp
    simp [vecDot_def, cumChar_def, Fin.prod_univ_two, Fin.sum_univ_three,
      pluckerVec2_def, rawSide] at hp
    dsimp [dc, da]; field_simp [hsc.ne', hsa.ne'] at hp ⊢; linear_combination hp
  have hda_eq : da = db := by linear_combination db * hab_prod - da * hbc_prod
  have hdc_eq : dc = db := by linear_combination db * hdc2 - dc * hbc_prod
  have hdet_a : B 0 * C 1 - B 1 * C 0 = db * TauCeti.curvatureSine (k 0) a := by
    rw [← hda_eq]; dsimp [da]; field_simp [hsa.ne']
  have hdet_b : A 0 * C 1 - A 1 * C 0 = db * TauCeti.curvatureSine (k 0) b := by
    dsimp [db]; field_simp [hsb.ne']
  have hdet_c : A 0 * B 1 - A 1 * B 0 = db * TauCeti.curvatureSine (k 0) c := by
    rw [← hdc_eq]; dsimp [dc]; field_simp [hsc.ne']
  have hlin0 : TauCeti.curvatureSine (k 0) b * B 0 =
      TauCeti.curvatureSine (k 0) a * A 0 + TauCeti.curvatureSine (k 0) c * C 0 := by
    have h2d : (A 0 * B 1 - A 1 * B 0) * C 0 + (B 0 * C 1 - B 1 * C 0) * A 0 =
        (A 0 * C 1 - A 1 * C 0) * B 0 := by ring
    rw [hdet_a, hdet_b, hdet_c] at h2d
    linear_combination -db * h2d - (TauCeti.curvatureSine (k 0) b * B 0 -
      TauCeti.curvatureSine (k 0) a * A 0 - TauCeti.curvatureSine (k 0) c * C 0) * hdb2
  have hlin1 : TauCeti.curvatureSine (k 0) b * B 1 =
      TauCeti.curvatureSine (k 0) a * A 1 + TauCeti.curvatureSine (k 0) c * C 1 := by
    have h2d : (A 0 * B 1 - A 1 * B 0) * C 1 + (B 0 * C 1 - B 1 * C 0) * A 1 =
        (A 0 * C 1 - A 1 * C 0) * B 1 := by ring
    rw [hdet_a, hdet_b, hdet_c] at h2d
    linear_combination -db * h2d - (TauCeti.curvatureSine (k 0) b * B 1 -
      TauCeti.curvatureSine (k 0) a * A 1 - TauCeti.curvatureSine (k 0) c * C 1) * hdb2
  have hA' : A 0 ^ 2 + k 0 * A 1 ^ 2 = 1 := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1, sq] using hA
  have hB' : B 0 ^ 2 + k 0 * B 1 ^ 2 = 1 := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1, sq] using hB
  have hC' : C 0 ^ 2 + k 0 * C 1 ^ 2 = 1 := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1, sq] using hC
  have hBC' : B 0 * C 0 + k 0 * (B 1 * C 1) = TauCeti.curvatureCosine (k 0) a := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1] using hBCd
  have hAC' : A 0 * C 0 + k 0 * (A 1 * C 1) = TauCeti.curvatureCosine (k 0) b := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1] using hACd
  have hAB' : A 0 * B 0 + k 0 * (A 1 * B 1) = TauCeti.curvatureCosine (k 0) c := by
    simpa [vecDot_def, cumChar_def, Fin.sum_univ_three, hk1] using hABd
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -TauCeti.curvatureSine (k 0) a ^ 2 * hA' +
      TauCeti.curvatureSine (k 0) b ^ 2 * hB' + TauCeti.curvatureSine (k 0) c ^ 2 * hC' -
      2 * TauCeti.curvatureSine (k 0) b * TauCeti.curvatureSine (k 0) c * hBC' -
      (TauCeti.curvatureSine (k 0) a * A 0 + TauCeti.curvatureSine (k 0) b * B 0 -
        TauCeti.curvatureSine (k 0) c * C 0) * hlin0 -
      k 0 * (TauCeti.curvatureSine (k 0) a * A 1 + TauCeti.curvatureSine (k 0) b * B 1 -
        TauCeti.curvatureSine (k 0) c * C 1) * hlin1
  · linear_combination TauCeti.curvatureSine (k 0) a ^ 2 * hA' -
      TauCeti.curvatureSine (k 0) b ^ 2 * hB' + TauCeti.curvatureSine (k 0) c ^ 2 * hC' +
      2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) c * hAC' +
      (TauCeti.curvatureSine (k 0) b * B 0 + TauCeti.curvatureSine (k 0) a * A 0 +
        TauCeti.curvatureSine (k 0) c * C 0) * hlin0 +
      k 0 * (TauCeti.curvatureSine (k 0) b * B 1 + TauCeti.curvatureSine (k 0) a * A 1 +
        TauCeti.curvatureSine (k 0) c * C 1) * hlin1
  · linear_combination TauCeti.curvatureSine (k 0) a ^ 2 * hA' +
      TauCeti.curvatureSine (k 0) b ^ 2 * hB' - TauCeti.curvatureSine (k 0) c ^ 2 * hC' -
      2 * TauCeti.curvatureSine (k 0) a * TauCeti.curvatureSine (k 0) b * hAB' -
      (TauCeti.curvatureSine (k 0) c * C 0 + TauCeti.curvatureSine (k 0) b * B 0 -
        TauCeti.curvatureSine (k 0) a * A 0) * hlin0 -
      k 0 * (TauCeti.curvatureSine (k 0) c * C 1 + TauCeti.curvatureSine (k 0) b * B 1 -
        TauCeti.curvatureSine (k 0) a * A 1) * hlin1

private lemma sin_sq_law_II_of_cos {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ}
    {x y z φx φy φz : ℝ} (s : ℝ) (hs : s ^ 2 = 1)
    (hx : TauCeti.curvatureSine (k 0) x ≠ 0)
    (hy : TauCeti.curvatureSine (k 0) y ≠ 0)
    (hz : TauCeti.curvatureSine (k 0) z ≠ 0)
    (hφx : TauCeti.curvatureSine (k 1) φx =
      |triDet A B C| / (TauCeti.curvatureSine (k 0) y * TauCeti.curvatureSine (k 0) z))
    (hφy : TauCeti.curvatureSine (k 1) φy =
      |triDet A B C| / (TauCeti.curvatureSine (k 0) x * TauCeti.curvatureSine (k 0) z))
    (hφz : TauCeti.curvatureSine (k 1) φz =
      |triDet A B C| / (TauCeti.curvatureSine (k 0) x * TauCeti.curvatureSine (k 0) y))
    (hside : k 1 = 0 → TauCeti.curvatureSine (k 0) x ^ 2 =
      TauCeti.curvatureSine (k 0) y ^ 2 + TauCeti.curvatureSine (k 0) z ^ 2 +
        2 * s * TauCeti.curvatureSine (k 0) y * TauCeti.curvatureSine (k 0) z *
          TauCeti.curvatureCosine (k 0) x)
    (hcos : TauCeti.curvatureCosine (k 1) φx =
      TauCeti.curvatureCosine (k 1) φy * TauCeti.curvatureCosine (k 1) φz -
        s * k 1 * TauCeti.curvatureSine (k 1) φy * TauCeti.curvatureSine (k 1) φz *
          TauCeti.curvatureCosine (k 0) x) :
    TauCeti.curvatureSine (k 1) φx ^ 2 =
      TauCeti.curvatureSine (k 1) φy ^ 2 * TauCeti.curvatureCosine (k 1) φz ^ 2 +
        TauCeti.curvatureCosine (k 1) φy ^ 2 * TauCeti.curvatureSine (k 1) φz ^ 2 +
        2 * s * TauCeti.curvatureSine (k 1) φy * TauCeti.curvatureCosine (k 1) φy *
          TauCeti.curvatureSine (k 1) φz * TauCeti.curvatureCosine (k 1) φz *
          TauCeti.curvatureCosine (k 0) x +
        k 0 * k 1 * TauCeti.curvatureSine (k 1) φy ^ 2 * TauCeti.curvatureSine (k 1) φz ^ 2 *
          TauCeti.curvatureSine (k 0) x ^ 2 := by
  by_cases hk1 : k 1 = 0
  · have h0 := hside hk1
    have habs : |triDet A B C| ^ 2 = triDet A B C ^ 2 := sq_abs _
    rw [hφx, hφy, hφz, hk1, curvatureCosine_zero, curvatureCosine_zero]
    field_simp [hx, hy, hz]
    rw [habs]
    linear_combination triDet A B C ^ 2 * h0
  · have hpφx := ckCos_sq_add_mul_ckSin_sq (k 1) φx
    have hpφy := ckCos_sq_add_mul_ckSin_sq (k 1) φy
    have hpφz := ckCos_sq_add_mul_ckSin_sq (k 1) φz
    have hpx := ckCos_sq_add_mul_ckSin_sq (k 0) x
    apply mul_left_cancel₀ hk1
    linear_combination hpφx -
      ((TauCeti.curvatureCosine (k 1) φz ^ 2 + k 1 * TauCeti.curvatureSine (k 1) φz ^ 2) *
        hpφy + hpφz) -
      (TauCeti.curvatureCosine (k 1) φx + TauCeti.curvatureCosine (k 1) φy *
        TauCeti.curvatureCosine (k 1) φz - s * k 1 * TauCeti.curvatureSine (k 1) φy *
        TauCeti.curvatureSine (k 1) φz * TauCeti.curvatureCosine (k 0) x) * hcos -
      k 1 ^ 2 * TauCeti.curvatureSine (k 1) φy ^ 2 * TauCeti.curvatureSine (k 1) φz ^ 2 * hpx -
      k 1 ^ 2 * TauCeti.curvatureSine (k 1) φy ^ 2 * TauCeti.curvatureSine (k 1) φz ^ 2 *
        TauCeti.curvatureCosine (k 0) x ^ 2 * hs

private lemma sin_sq_law_II_alpha {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 1) α ^ 2 =
      TauCeti.curvatureSine (k 1) β' ^ 2 * TauCeti.curvatureCosine (k 1) γ ^ 2 +
        TauCeti.curvatureCosine (k 1) β' ^ 2 * TauCeti.curvatureSine (k 1) γ ^ 2 -
        2 * TauCeti.curvatureSine (k 1) β' * TauCeti.curvatureCosine (k 1) β' *
          TauCeti.curvatureSine (k 1) γ * TauCeti.curvatureCosine (k 1) γ *
          TauCeti.curvatureCosine (k 0) a +
        k 0 * k 1 * TauCeti.curvatureSine (k 1) β' ^ 2 * TauCeti.curvatureSine (k 1) γ ^ 2 *
          TauCeti.curvatureSine (k 0) a ^ 2 := by
  obtain ⟨hαs, hβs, hγs⟩ := sin_angles_eq_abs_triDet hT
  have hcos := hT.cos_law_II_alpha
  have ⟨_, _, _, _, _, hsa, _, _, hsb, _, _, hsc, _⟩ := hT
  have h := sin_sq_law_II_of_cos (-1) (by norm_num) hsa.ne' hsb.ne' hsc.ne' hαs hβs hγs
    (fun hk1 => by have := (parabolic_side_rels hT hk1).1; linear_combination this)
    (by rw [hcos]; ring)
  linear_combination h

private lemma sin_sq_law_II_beta' {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 1) β' ^ 2 =
      TauCeti.curvatureSine (k 1) α ^ 2 * TauCeti.curvatureCosine (k 1) γ ^ 2 +
        TauCeti.curvatureCosine (k 1) α ^ 2 * TauCeti.curvatureSine (k 1) γ ^ 2 +
        2 * TauCeti.curvatureSine (k 1) α * TauCeti.curvatureCosine (k 1) α *
          TauCeti.curvatureSine (k 1) γ * TauCeti.curvatureCosine (k 1) γ *
          TauCeti.curvatureCosine (k 0) b +
        k 0 * k 1 * TauCeti.curvatureSine (k 1) α ^ 2 * TauCeti.curvatureSine (k 1) γ ^ 2 *
          TauCeti.curvatureSine (k 0) b ^ 2 := by
  obtain ⟨hαs, hβs, hγs⟩ := sin_angles_eq_abs_triDet hT
  have hcos := hT.cos_law_II_beta'
  have ⟨_, _, _, _, _, hsa, _, _, hsb, _, _, hsc, _⟩ := hT
  have h := sin_sq_law_II_of_cos 1 (by norm_num) hsb.ne' hsa.ne' hsc.ne'
    (by rw [hβs, mul_comm]) hαs (by rw [hγs, mul_comm])
    (fun hk1 => by have := (parabolic_side_rels hT hk1).2.1; linear_combination this)
    (by rw [hcos]; ring)
  linear_combination h

private lemma sin_sq_law_II_gamma {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ) :
    TauCeti.curvatureSine (k 1) γ ^ 2 =
      TauCeti.curvatureSine (k 1) α ^ 2 * TauCeti.curvatureCosine (k 1) β' ^ 2 +
        TauCeti.curvatureCosine (k 1) α ^ 2 * TauCeti.curvatureSine (k 1) β' ^ 2 -
        2 * TauCeti.curvatureSine (k 1) α * TauCeti.curvatureCosine (k 1) α *
          TauCeti.curvatureSine (k 1) β' * TauCeti.curvatureCosine (k 1) β' *
          TauCeti.curvatureCosine (k 0) c +
        k 0 * k 1 * TauCeti.curvatureSine (k 1) α ^ 2 * TauCeti.curvatureSine (k 1) β' ^ 2 *
          TauCeti.curvatureSine (k 0) c ^ 2 := by
  obtain ⟨hαs, hβs, hγs⟩ := sin_angles_eq_abs_triDet hT
  have hcos := hT.cos_law_II_gamma
  have ⟨_, _, _, _, _, hsa, _, _, hsb, _, _, hsc, _⟩ := hT
  have h := sin_sq_law_II_of_cos (-1) (by norm_num) hsc.ne' hsa.ne' hsb.ne'
    hγs (by rw [hαs, mul_comm]) (by rw [hβs, mul_comm])
    (fun hk1 => by have := (parabolic_side_rels hT hk1).2.2; linear_combination this)
    (by rw [hcos]; ring)
  linear_combination h

/-- **Tangent Cosine Law II for angle $\alpha$ (Equation (23))**:
$T_2^2(\alpha) = \frac{T_2^2(\beta') + T_2^2(\gamma) - 2 T_2(\beta') T_2(\gamma) C_1(a)
+ k_1 k_2 T_2^2(\beta') T_2^2(\gamma) S_1^2(a)}{(1 + k_2 T_2(\beta') T_2(\gamma) C_1(a))^2}$. -/
theorem IsCKTriangle.tan_cos_law_II_alpha {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (hα : TauCeti.curvatureCosine (k 1) α ≠ 0)
    (hβ' : TauCeti.curvatureCosine (k 1) β' ≠ 0)
    (hγ : TauCeti.curvatureCosine (k 1) γ ≠ 0) :
    ckTan (k 1) α ^ 2 =
      (ckTan (k 1) β' ^ 2 + ckTan (k 1) γ ^ 2 -
        2 * ckTan (k 1) β' * ckTan (k 1) γ * TauCeti.curvatureCosine (k 0) a +
        k 0 * k 1 * ckTan (k 1) β' ^ 2 * ckTan (k 1) γ ^ 2 *
          TauCeti.curvatureSine (k 0) a ^ 2) /
      (1 + k 1 * ckTan (k 1) β' * ckTan (k 1) γ * TauCeti.curvatureCosine (k 0) a) ^ 2 := by
  have hcos := hT.cos_law_II_alpha
  have hsin := sin_sq_law_II_alpha hT
  have hquot : 1 + k 1 * (TauCeti.curvatureSine (k 1) β' / TauCeti.curvatureCosine (k 1) β') *
      (TauCeti.curvatureSine (k 1) γ / TauCeti.curvatureCosine (k 1) γ) *
      TauCeti.curvatureCosine (k 0) a =
      TauCeti.curvatureCosine (k 1) α /
        (TauCeti.curvatureCosine (k 1) β' * TauCeti.curvatureCosine (k 1) γ) := by
    rw [hcos]; field_simp [hβ', hγ]
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [hα, hβ', hγ]
  rw [hsin]; ring

/-- **Tangent Cosine Law II for exterior angle $\beta'$ (Equation (24))**. -/
theorem IsCKTriangle.tan_cos_law_II_beta' {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (hα : TauCeti.curvatureCosine (k 1) α ≠ 0)
    (hβ' : TauCeti.curvatureCosine (k 1) β' ≠ 0)
    (hγ : TauCeti.curvatureCosine (k 1) γ ≠ 0) :
    ckTan (k 1) β' ^ 2 =
      (ckTan (k 1) α ^ 2 + ckTan (k 1) γ ^ 2 +
        2 * ckTan (k 1) α * ckTan (k 1) γ * TauCeti.curvatureCosine (k 0) b +
        k 0 * k 1 * ckTan (k 1) α ^ 2 * ckTan (k 1) γ ^ 2 *
          TauCeti.curvatureSine (k 0) b ^ 2) /
      (1 - k 1 * ckTan (k 1) α * ckTan (k 1) γ * TauCeti.curvatureCosine (k 0) b) ^ 2 := by
  have hcos := hT.cos_law_II_beta'
  have hsin := sin_sq_law_II_beta' hT
  have hquot : 1 - k 1 * (TauCeti.curvatureSine (k 1) α / TauCeti.curvatureCosine (k 1) α) *
      (TauCeti.curvatureSine (k 1) γ / TauCeti.curvatureCosine (k 1) γ) *
      TauCeti.curvatureCosine (k 0) b =
      TauCeti.curvatureCosine (k 1) β' /
        (TauCeti.curvatureCosine (k 1) α * TauCeti.curvatureCosine (k 1) γ) := by
    rw [hcos]; field_simp [hα, hγ]
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [hα, hβ', hγ]
  rw [hsin]; ring

/-- **Tangent Cosine Law II for angle $\gamma$ (Equation (25))**. -/
theorem IsCKTriangle.tan_cos_law_II_gamma {k : Fin 2 → ℝ} {A B C : Fin 3 → ℝ} {a b c α β' γ : ℝ}
    (hT : IsCKTriangle k A B C a b c α β' γ)
    (hα : TauCeti.curvatureCosine (k 1) α ≠ 0)
    (hβ' : TauCeti.curvatureCosine (k 1) β' ≠ 0)
    (hγ : TauCeti.curvatureCosine (k 1) γ ≠ 0) :
    ckTan (k 1) γ ^ 2 =
      (ckTan (k 1) α ^ 2 + ckTan (k 1) β' ^ 2 -
        2 * ckTan (k 1) α * ckTan (k 1) β' * TauCeti.curvatureCosine (k 0) c +
        k 0 * k 1 * ckTan (k 1) α ^ 2 * ckTan (k 1) β' ^ 2 *
          TauCeti.curvatureSine (k 0) c ^ 2) /
      (1 + k 1 * ckTan (k 1) α * ckTan (k 1) β' * TauCeti.curvatureCosine (k 0) c) ^ 2 := by
  have hcos := hT.cos_law_II_gamma
  have hsin := sin_sq_law_II_gamma hT
  have hquot : 1 + k 1 * (TauCeti.curvatureSine (k 1) α / TauCeti.curvatureCosine (k 1) α) *
      (TauCeti.curvatureSine (k 1) β' / TauCeti.curvatureCosine (k 1) β') *
      TauCeti.curvatureCosine (k 0) c =
      TauCeti.curvatureCosine (k 1) γ /
        (TauCeti.curvatureCosine (k 1) α * TauCeti.curvatureCosine (k 1) β') := by
    rw [hcos]; field_simp [hα, hβ']
  rw [ckTan_def, ckTan_def, ckTan_def, hquot]
  field_simp [hα, hβ', hγ]
  rw [hsin]; ring

/-! ### 6. Counterexamples to printed typos in Equations (19) and (20) -/

/-- Counterexample to printed Equation (19) (`main.tex` line 195), which prints $C_1(a)$ instead of
$C_1(c)$: in the elliptic plane $k = (1, 1)$, a right spherical triangle with $a = \pi/6$,
$b = \pi/4$, $\gamma = \pi/2$ has $C_2(\gamma) = 0$, whereas the printed RHS with $C_1(a)$ is
strictly positive. -/
theorem printedCosLawII_gamma_false_in_elliptic :
    ∃ (a c α β' γ : ℝ),
      TauCeti.curvatureCosine 1 γ = 0 ∧
      TauCeti.curvatureCosine 1 γ =
        TauCeti.curvatureCosine 1 α * TauCeti.curvatureCosine 1 β' +
          1 * TauCeti.curvatureSine 1 α * TauCeti.curvatureSine 1 β' *
            TauCeti.curvatureCosine 1 c ∧
      TauCeti.curvatureCosine 1 γ ≠
        TauCeti.curvatureCosine 1 α * TauCeti.curvatureCosine 1 β' +
          1 * TauCeti.curvatureSine 1 α * TauCeti.curvatureSine 1 β' *
            TauCeti.curvatureCosine 1 a := by
  obtain ⟨a, ha_eq⟩ : ∃ x, x = Real.pi / 6 := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ x, x = Real.pi / 4 := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ x, x = Real.arccos (Real.cos a * Real.cos b) := ⟨_, rfl⟩
  obtain ⟨α, hα_eq⟩ : ∃ x, x = Real.arccos (Real.cos a * Real.sin b / Real.sin c) := ⟨_, rfl⟩
  obtain ⟨β', hβ'_eq⟩ : ∃ x, x = Real.pi - Real.arccos (Real.cos b * Real.sin a / Real.sin c) :=
    ⟨_, rfl⟩
  obtain ⟨γ, hγ_eq⟩ : ∃ x, x = Real.pi / 2 := ⟨_, rfl⟩
  have hcos_a : Real.cos a = Real.sqrt 3 / 2 := ha_eq ▸ Real.cos_pi_div_six
  have hsin_a : Real.sin a = 1 / 2 := ha_eq ▸ Real.sin_pi_div_six
  have hcos_b : Real.cos b = Real.sqrt 2 / 2 := hb_eq ▸ Real.cos_pi_div_four
  have hsin_b : Real.sin b = Real.sqrt 2 / 2 := hb_eq ▸ Real.sin_pi_div_four
  have hcos_c_val : Real.cos a * Real.cos b = Real.sqrt 6 / 4 := by
    rw [hcos_a, hcos_b]
    have hsq : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    linear_combination (1 / 4 : ℝ) * hsq
  have hcos_c_bounds : -1 ≤ Real.cos a * Real.cos b ∧ Real.cos a * Real.cos b ≤ 1 := by
    rw [hcos_c_val]
    constructor <;> nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have hcos_c : Real.cos c = Real.sqrt 6 / 4 := by
    rw [hc_eq, Real.cos_arccos hcos_c_bounds.1 hcos_c_bounds.2, hcos_c_val]
  have hsin_c_sq : Real.sin c ^ 2 = 10 / 16 := by
    have h1 := Real.cos_sq_add_sin_sq c
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [hcos_c] at h1; linear_combination h1 - (1 / 16 : ℝ) * h6
  have hsin_c_pos : 0 < Real.sin c := by
    rw [hc_eq]; refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact Real.arccos_pos.mpr (by
        rw [hcos_c_val]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)])
    · exact Real.arccos_lt_pi.mpr (by
        rw [hcos_c_val]; nlinarith [Real.sqrt_nonneg 6])
  have hsin_c_ne : Real.sin c ≠ 0 := hsin_c_pos.ne'
  have hx_lt1 : Real.cos a * Real.sin b / Real.sin c < 1 := by
    rw [hcos_a, hsin_b, div_lt_one hsin_c_pos]
    nlinarith [sq_nonneg (Real.sin c - Real.sqrt 3 / 2 * (Real.sqrt 2 / 2)),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hx_gt_neg1 : -1 < Real.cos a * Real.sin b / Real.sin c := by
    have hpos : 0 < Real.cos a * Real.sin b / Real.sin c := by rw [hcos_a, hsin_b]; positivity
    linarith
  have hy_lt1 : Real.cos b * Real.sin a / Real.sin c < 1 := by
    rw [hcos_b, hsin_a, div_lt_one hsin_c_pos]
    nlinarith [sq_nonneg (Real.sin c - Real.sqrt 2 / 2 * (1 / 2)),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hy_gt_neg1 : -1 < Real.cos b * Real.sin a / Real.sin c := by
    have hpos : 0 < Real.cos b * Real.sin a / Real.sin c := by rw [hcos_b, hsin_a]; positivity
    linarith
  have hcos_α : Real.cos α = Real.cos a * Real.sin b / Real.sin c := by
    rw [hα_eq, Real.cos_arccos hx_gt_neg1.le hx_lt1.le]
  have hsin_α_pos : 0 < Real.sin α := by
    rw [hα_eq]
    exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hx_lt1)
      (Real.arccos_lt_pi.mpr hx_gt_neg1)
  have hsin_α_sq : Real.sin α ^ 2 = (Real.sin a / Real.sin c) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq α
    rw [hcos_α, hcos_a, hsin_b] at h1
    rw [hsin_a]
    field_simp [hsin_c_ne] at h1 ⊢
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsin_α : Real.sin α = Real.sin a / Real.sin c := by
    have hpos : 0 < Real.sin a / Real.sin c := by rw [hsin_a]; positivity
    nlinarith [sq_nonneg (Real.sin α - Real.sin a / Real.sin c)]
  have hcos_β' : Real.cos β' = -(Real.cos b * Real.sin a / Real.sin c) := by
    rw [hβ'_eq, Real.cos_pi_sub, Real.cos_arccos hy_gt_neg1.le hy_lt1.le]
  have hsin_β' : Real.sin β' = Real.sin b / Real.sin c := by
    rw [hβ'_eq, Real.sin_pi_sub]
    obtain ⟨θ, hθ_eq⟩ : ∃ x, x = Real.arccos (Real.cos b * Real.sin a / Real.sin c) := ⟨_, rfl⟩
    rw [← hθ_eq]
    have hcosθ : Real.cos θ = Real.cos b * Real.sin a / Real.sin c := by
      rw [hθ_eq, Real.cos_arccos hy_gt_neg1.le hy_lt1.le]
    have hsinθ_pos : 0 < Real.sin θ := by
      rw [hθ_eq]
      exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hy_lt1)
        (Real.arccos_lt_pi.mpr hy_gt_neg1)
    have hsinθ_sq : Real.sin θ ^ 2 = (Real.sin b / Real.sin c) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      rw [hcosθ, hcos_b, hsin_a] at h1
      rw [hsin_b]
      field_simp [hsin_c_ne] at h1 ⊢
      rw [hsin_c_sq] at h1 ⊢
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 4 : ℝ) * h1 - (5 / 4 : ℝ) * h2
    have hpos : 0 < Real.sin b / Real.sin c := by rw [hsin_b]; positivity
    have hprod : (Real.sin θ - Real.sin b / Real.sin c) *
        (Real.sin θ + Real.sin b / Real.sin c) = 0 := by
      linear_combination hsinθ_sq
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · linarith [hsinθ_pos, hpos]
  have hcos_γ : Real.cos γ = 0 := by rw [hγ_eq, Real.cos_pi_div_two]
  have htrue : Real.cos γ = Real.cos α * Real.cos β' + Real.sin α * Real.sin β' * Real.cos c := by
    rw [hcos_γ, hcos_α, hcos_β', hsin_α, hsin_β', hcos_c,
      hcos_a, hsin_a, hcos_b, hsin_b]
    field_simp [hsin_c_ne]
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    linear_combination 4 * Real.sqrt 2 * h6
  refine ⟨a, c, α, β', γ, by simp [curvatureCosine_one, hcos_γ], ?_, ?_⟩
  · simpa [curvatureCosine_one, curvatureSine_one] using htrue
  · simp only [curvatureCosine_one, curvatureSine_one, one_mul, ne_eq]
    intro hfalse
    have hdiff : Real.sin α * Real.sin β' * (Real.cos a - Real.cos c) = 0 := by
      linear_combination htrue - hfalse
    have hsin_β'_pos : 0 < Real.sin β' := by rw [hsin_β', hsin_b]; positivity
    have hne_cos : Real.cos a ≠ Real.cos c := by
      rw [hcos_a, hcos_c]
      intro heq
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hthree : (3 : ℝ) = 0 := by
        linear_combination (4 * Real.sqrt 3 + 2 * Real.sqrt 6) * heq - 2 * h3 + (1 / 2 : ℝ) * h6
      norm_num at hthree
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact hsin_α_pos.ne' h3
      · exact hsin_β'_pos.ne' h4
    · exact hne_cos (sub_eq_zero.mp h2)

/-- Counterexample to printed Equation (20) (`main.tex` line 199), which prints $S_1^2(\alpha)$
instead of $S_2^2(\alpha)$: in the hyperbolic plane $k = (-1, 1)$, for $b = c = 1$ and $\alpha = 1$,
$\sinh^2 1 \ne \sin^2 1$, so the printed formula differs from the repaired formula. -/
theorem printedTanCosLawI_a_false_in_hyperbolic :
    let k : Fin 2 → ℝ := ![-1, 1]
    let b : ℝ := 1
    let c : ℝ := 1
    let α : ℝ := 1
    (ckTan (k 0) b ^ 2 + ckTan (k 0) c ^ 2 -
        2 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α +
        k 0 * k 1 * ckTan (k 0) b ^ 2 * ckTan (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 1) α ^ 2) /
      (1 + k 0 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α) ^ 2 ≠
    (ckTan (k 0) b ^ 2 + ckTan (k 0) c ^ 2 -
        2 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α +
        k 0 * k 1 * ckTan (k 0) b ^ 2 * ckTan (k 0) c ^ 2 *
          TauCeti.curvatureSine (k 0) α ^ 2) /
      (1 + k 0 * ckTan (k 0) b * ckTan (k 0) c * TauCeti.curvatureCosine (k 1) α) ^ 2 := by
  intro k b c α
  have hk0 : k 0 = -1 := rfl
  have hk1 : k 1 = 1 := rfl
  rw [hk0, hk1, ckTan_neg_one, curvatureCosine_one, curvatureSine_one, curvatureSine_neg_one]
  have hth_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have hth_lt1 : Real.tanh 1 < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1)]
    exact Real.sinh_lt_cosh 1
  have hcos_lt1 : Real.cos 1 < 1 := by
    have h1 : Real.cos 1 ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_lt_four])
    rw [Real.cos_pi_div_four] at h1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hcos_gt0 : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hth_sq_lt1 : Real.tanh 1 * Real.tanh 1 < 1 := by nlinarith
  have hprod_lt1 : Real.tanh 1 * Real.tanh 1 * Real.cos 1 < 1 := by nlinarith
  have hden_ne : 1 + -1 * Real.tanh 1 * Real.tanh 1 * Real.cos 1 ≠ 0 := by linarith
  have hsin_lt : Real.sin 1 < 1 := Real.sin_lt one_pos
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hsh_gt : 1 < Real.sinh 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hexp_gt : (65 : ℝ) / 24 ≤ Real.exp 1 := by norm_num at hsum; linarith
    have hexp_neg : Real.exp (-1) ≤ 24 / 65 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    rw [Real.sinh_eq]; linarith
  intro heq
  rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 2 hden_ne)] at heq
  have hnum : -1 * 1 * Real.tanh 1 ^ 2 * Real.tanh 1 ^ 2 * Real.sin 1 ^ 2 =
      -1 * 1 * Real.tanh 1 ^ 2 * Real.tanh 1 ^ 2 * Real.sinh 1 ^ 2 := by
    have hc : (1 + -1 * Real.tanh 1 * Real.tanh 1 * Real.cos 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    exact mul_right_cancel₀ hc (by linear_combination heq)
  have hth4_ne : Real.tanh 1 ^ 2 * Real.tanh 1 ^ 2 ≠ 0 := by positivity
  have hss : Real.sin 1 ^ 2 = Real.sinh 1 ^ 2 := by
    apply mul_left_cancel₀ hth4_ne; linear_combination -hnum
  nlinarith

end Papers.arxiv_1011_0706

end

end
