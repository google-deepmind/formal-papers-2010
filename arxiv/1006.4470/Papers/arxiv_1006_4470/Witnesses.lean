module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soley Ersoy, Murat Tosun, Hiroo Matsuda,
   "Generalized Mannheim Curves in Minkowski space-time $E_1^4$", arXiv:1006.4470 (v1),
   https://arxiv.org/abs/1006.4470v1, DOI: https://doi.org/10.14492/hokmj/1351086223. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_4470.MannheimCurves
public import Papers.arxiv_1006_4470.ParametricRepresentation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Intended-Domain Witnesses and Formalization-Notes Counterexamples in $E_1^4$

Non-vacuity witnesses and compiling counterexamples for the parametric representation theorem and
repairable source discrepancies in Ersoy, Tosun, and Matsuda (`arXiv:1006.4470v1`), proved under
standard Lean axioms:

1. **Triangular-determinant criterion for nonvanishing third curvature**:
   `frenetK3_ne_zero_of_scaled_reparam_det_ne_zero` and its specialization
   `frenetK3_unitSpeedReparam_parametricMannheimCurve_ne_zero`, proving `frenetK3 cUnit s ≠ 0`
   from nonvanishing of the $4 \times 4$ Wronskian determinant of the curve direction field.
2. **Full intended-domain witness for the parametric representation (Theorem 3.4)**:
   `isSpecialSpacelikeFrenetCurveOn_linearParametric`,
   `frenetK1_k2_ne_zero_linearParametric`, and `witness_theorem34_timelikeFourth` establish all
   Frenet-frame hypotheses (including `frenetK3 ≠ 0`), the Case 1 curvature identity
   `k₁ = α(k₁² + k₂²)`, and strict non-constancy of both `k₁` and `k₂` for `α = 1`, `g(u) = 2u`,
   `h(u) = 2` on `Metric.ball 0 (1 / 2)`.
3. **Compiling counterexamples for formalization notes**:
   - `minkowskiInner_deriv_e2_e3_ne_k3_timelikeFourth` and
     `counterexample_k3_extraction_without_frameSign` (`main.tex` line 246: missing causal sign
     `ε₄ = -1` in `k₃ = ⟨e₃', e₄⟩` for Case 1 curves).
   - `counterexample_theorem34_neg_alpha` (`main.tex` lines 894–934 and 969–971: Case 1 parametric
     curve with `α = -1 < 0` refuting `k₁ = α(k₁² + k₂²)` without `α > 0`).
   - `counterexample_theorem34_timelikeThird` (`main.tex` lines 894–934 and 1114: Case 2
     `.timelikeThird` parametric curve with `α = 1 > 0` refuting `k₁ = α(k₁² + k₂²)` without
     restricting to Case 1).
   - `ne_remark31_formula_of_timelikeSecond` and `counterexample_remark31_timelikeSecond`
     (`main.tex` line 659: `μ₂ μ₃ k₂²` recall discrepancy in Remark 3.1 for Case 3).

## Main declarations

- `Papers.arxiv_1006_4470.frenetK3_ne_zero_of_scaled_reparam_det_ne_zero`
- `Papers.arxiv_1006_4470.frenetK3_unitSpeedReparam_parametricMannheimCurve_ne_zero`
- `Papers.arxiv_1006_4470.isSpecialSpacelikeFrenetCurveOn_linearParametric`
- `Papers.arxiv_1006_4470.frenetK1_k2_ne_zero_linearParametric`
- `Papers.arxiv_1006_4470.witness_theorem34_timelikeFourth`
- `Papers.arxiv_1006_4470.minkowskiInner_deriv_e2_e3_ne_k3_timelikeFourth`
- `Papers.arxiv_1006_4470.counterexample_k3_extraction_without_frameSign`
- `Papers.arxiv_1006_4470.counterexample_theorem34_neg_alpha`
- `Papers.arxiv_1006_4470.counterexample_theorem34_timelikeThird`
- `Papers.arxiv_1006_4470.ne_remark31_formula_of_timelikeSecond`
- `Papers.arxiv_1006_4470.counterexample_remark31_timelikeSecond`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 2 (line 246),
  Section 3 Remark 3.1 (lines 653–665), and Theorem 3.4 (lines 894–934, 969–971, 1114).

## Formalization notes

Compiles explicit counterexamples on genuine smooth special spacelike Frenet curves in $E_1^4$
for the Section 2 line 246 third-curvature sign omission, the Theorem 3.4 `α < 0` sign omission,
the Theorem 3.4 Case 2 causal-type omission, and the Remark 3.1 line 659 `μ₂ μ₃` recall typo.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_1006_4470

/-! ### 1. Triangular-Determinant Criterion for Nonvanishing Third Curvature -/

section WronskianCriterion

private lemma det_row_cycle4' (v₀ v₁ v₂ v₃ : Fin 4 → ℝ) :
    Matrix.det ![v₃, v₀, v₁, v₂] = -Matrix.det ![v₀, v₁, v₂, v₃] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
  have hσ_sign : Equiv.Perm.sign σ = -1 := by decide
  have hsub : Matrix.of ![v₃, v₀, v₁, v₂] =
      Matrix.submatrix (Matrix.of ![v₀, v₁, v₂, v₃]) σ id := by
    ext i j; fin_cases i
    · have h0 : σ 0 = 3 := by decide
      simp [h0]
    · have h1 : σ 1 = 0 := by decide
      simp [h1]
    · have h2 : σ 2 = 1 := by decide
      simp [h2]
    · have h3 : σ 3 = 2 := by decide
      simp [h3]
  change Matrix.det (Matrix.of ![v₃, v₀, v₁, v₂]) = -Matrix.det (Matrix.of ![v₀, v₁, v₂, v₃])
  rw [hsub, Matrix.det_permute, hσ_sign]; simp

private lemma det_fin4_expand (v₀ v₁ v₂ v₃ : Fin 4 → ℝ) :
    Matrix.det ![v₀, v₁, v₂, v₃] =
      v₀ 0 * (v₁ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1) +
        v₁ 3 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1)) -
      v₀ 1 * (v₁ 0 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₁ 2 * (v₂ 0 * v₃ 3 - v₂ 3 * v₃ 0) +
        v₁ 3 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0)) +
      v₀ 2 * (v₁ 0 * (v₂ 1 * v₃ 3 - v₂ 3 * v₃ 1) - v₁ 1 * (v₂ 0 * v₃ 3 - v₂ 3 * v₃ 0) +
        v₁ 3 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0)) -
      v₀ 3 * (v₁ 0 * (v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1) - v₁ 1 * (v₂ 0 * v₃ 2 - v₂ 2 * v₃ 0) +
        v₁ 2 * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0)) := by
  rw [← signedInner_signedCross4 isCausalSignVec_minkowski13Sign, ← minkowskiInner_def,
    minkowskiInner_apply, signedCross4_apply_zero, signedCross4_apply_one,
    signedCross4_apply_two, signedCross4_apply_three,
    minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  ring

private lemma det_lower_tri4 (d₀ a₁₀ d₁ a₂₀ a₂₁ d₂ a₃₀ a₃₁ a₃₂ d₃ : ℝ) :
    Matrix.det (Matrix.of ![
      ![d₀, 0, 0, 0],
      ![a₁₀, d₁, 0, 0],
      ![a₂₀, a₂₁, d₂, 0],
      ![a₃₀, a₃₁, a₃₂, d₃]]) = d₀ * d₁ * d₂ * d₃ := by
  change Matrix.det ![
      ![d₀, 0, 0, 0],
      ![a₁₀, d₁, 0, 0],
      ![a₂₀, a₂₁, d₂, 0],
      ![a₃₀, a₃₁, a₃₂, d₃]] = d₀ * d₁ * d₂ * d₃
  rw [det_fin4_expand]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma contDiffOn_minkowskiInner' {v w : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hv : ContDiffOn ℝ ∞ v L) (hw : ContDiffOn ℝ ∞ w L) :
    ContDiffOn ℝ ∞ (fun t ↦ minkowskiInner (v t) (w t)) L := by
  have hvi := contDiffOn_pi.mp hv; have hwi := contDiffOn_pi.mp hw
  exact (((((hvi 0).neg.mul (hwi 0)).add ((hvi 1).mul (hwi 1))).add
    ((hvi 2).mul (hwi 2))).add ((hvi 3).mul (hwi 3))).congr fun _ _ ↦ by
      simp [minkowskiInner_apply]

private lemma contDiffOn_smul_vec' {f : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f L) (hv : ContDiffOn ℝ ∞ v L) :
    ContDiffOn ℝ ∞ (fun t ↦ f t • v t) L :=
  contDiffOn_pi.mpr fun i ↦ hf.mul (contDiffOn_pi.mp hv i)

private lemma hasDerivAt_smul_comp {a φ : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ} {L I : Set ℝ} {s : ℝ}
    (hL_open : IsOpen L) (hI_open : IsOpen I) (ha : ContDiffOn ℝ ∞ a L)
    (hφ : ContDiffOn ℝ ∞ φ L) (hφ_maps : Set.MapsTo φ L I) (hv : ContDiffOn ℝ ∞ v I)
    (hs : s ∈ L) :
    HasDerivAt (fun t ↦ a t • v (φ t))
      (deriv a s • v (φ s) + (a s * deriv φ s) • deriv v (φ s)) s := by
  have hda : HasDerivAt a (deriv a s) s :=
    ((ha.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdφ : HasDerivAt φ (deriv φ s) s :=
    ((hφ.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdv : HasDerivAt v (deriv v (φ s)) (φ s) :=
    ((hv.contDiffAt (hI_open.mem_nhds (hφ_maps hs))).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ v (φ t)) (deriv φ s • deriv v (φ s)) s := hdv.scomp s hdφ
  convert hda.smul hcomp using 1
  rw [smul_smul, add_comm]

private lemma frenetEps4_sq_eq_one {cUnit : ℝ → Fin 4 → ℝ} {s : ℝ}
    (hde1_ne : minkowskiInner (deriv (frenetE1 cUnit) s) (deriv (frenetE1 cUnit) s) ≠ 0)
    (hrem2_ne : minkowskiInner (frenetRem2 cUnit s) (frenetRem2 cUnit s) ≠ 0) :
    frenetEps4 cUnit s ^ 2 = 1 := by
  have hnorm_sq (w : Fin 4 → ℝ) (hw : minkowskiInner w w ≠ 0) :
      minkowskiInner ((minkowskiNorm w)⁻¹ • w) ((minkowskiNorm w)⁻¹ • w) ^ 2 = 1 := by
    have hsq : minkowskiNorm w ^ 2 = |minkowskiInner w w| := by
      rw [minkowskiNorm_def, sq_signedNorm, ← minkowskiInner_def]
    rw [minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def]
    have hinv : ((minkowskiNorm w)⁻¹ * ((minkowskiNorm w)⁻¹ * minkowskiInner w w)) ^ 2 =
        (minkowskiInner w w) ^ 2 / (minkowskiNorm w ^ 2) ^ 2 := by ring
    rw [hinv, hsq, sq_abs, div_self (sq_pos_of_ne_zero hw).ne']
  rw [frenetEps4_def, frenetE2_def, frenetE3_def]
  have h1 := hnorm_sq (deriv (frenetE1 cUnit) s) hde1_ne
  have h2 := hnorm_sq (frenetRem2 cUnit s) hrem2_ne
  rw [← frenetK1_def] at h1
  rw [← frenetK2_def] at h2
  calc (-minkowskiInner ((frenetK1 cUnit s)⁻¹ • deriv (frenetE1 cUnit) s)
            ((frenetK1 cUnit s)⁻¹ • deriv (frenetE1 cUnit) s) *
          minkowskiInner ((frenetK2 cUnit s)⁻¹ • frenetRem2 cUnit s)
            ((frenetK2 cUnit s)⁻¹ • frenetRem2 cUnit s)) ^ 2
      = (minkowskiInner ((frenetK1 cUnit s)⁻¹ • deriv (frenetE1 cUnit) s)
            ((frenetK1 cUnit s)⁻¹ • deriv (frenetE1 cUnit) s)) ^ 2 *
        (minkowskiInner ((frenetK2 cUnit s)⁻¹ • frenetRem2 cUnit s)
            ((frenetK2 cUnit s)⁻¹ • frenetRem2 cUnit s)) ^ 2 := by ring
    _ = 1 := by rw [h1, h2, one_mul]

/-- **Triangular-determinant criterion for nonvanishing third curvature**: if `cUnit` is a smooth
curve on an open set `L ⊆ ℝ` whose tangent vector satisfies `frenetE1 cUnit t = lam₀ t • v₀ (φ t)`
for smooth `lam₀, φ` on `L` and smooth `v₀` on an open set `I ⊇ φ '' L` with `lam₀ t ≠ 0`,
`deriv φ t ≠ 0`, and non-null first two Frenet remainders on `L`, then nonvanishing of the
$4 \times 4$ Wronskian determinant `Matrix.det ![v₀ u, v₀' u, v₀'' u, v₀''' u]` at `u = φ s`
implies `frenetK3 cUnit s ≠ 0`. -/
theorem frenetK3_ne_zero_of_scaled_reparam_det_ne_zero
    {cUnit v₀ : ℝ → Fin 4 → ℝ} {lam₀ φ : ℝ → ℝ} {L I : Set ℝ} {s : ℝ}
    (hL_open : IsOpen L) (hI_open : IsOpen I) (hs : s ∈ L)
    (hc_cd : ContDiffOn ℝ ∞ cUnit L) (hlam_cd : ContDiffOn ℝ ∞ lam₀ L)
    (hφ_cd : ContDiffOn ℝ ∞ φ L) (hφ_maps : Set.MapsTo φ L I)
    (hv₀_cd : ContDiffOn ℝ ∞ v₀ I)
    (hlam_ne : ∀ t ∈ L, lam₀ t ≠ 0) (hdφ_ne : ∀ t ∈ L, deriv φ t ≠ 0)
    (he1_eq : ∀ t ∈ L, frenetE1 cUnit t = lam₀ t • v₀ (φ t))
    (hde1_ne : ∀ t ∈ L, minkowskiInner (deriv (frenetE1 cUnit) t) (deriv (frenetE1 cUnit) t) ≠ 0)
    (hrem2_ne : ∀ t ∈ L, minkowskiInner (frenetRem2 cUnit t) (frenetRem2 cUnit t) ≠ 0)
    (hdet : Matrix.det
      ![v₀ (φ s), deriv v₀ (φ s), deriv (deriv v₀) (φ s), deriv (deriv (deriv v₀)) (φ s)] ≠ 0) :
    frenetK3 cUnit s ≠ 0 := by
  let v₁ : ℝ → Fin 4 → ℝ := deriv v₀
  let v₂ : ℝ → Fin 4 → ℝ := deriv v₁
  let v₃ : ℝ → Fin 4 → ℝ := deriv v₂
  have hv₁_cd : ContDiffOn ℝ ∞ v₁ I := hv₀_cd.deriv_of_isOpen hI_open (by simp)
  have hv₂_cd : ContDiffOn ℝ ∞ v₂ I := hv₁_cd.deriv_of_isOpen hI_open (by simp)
  have hdφ_cd : ContDiffOn ℝ ∞ (deriv φ) L := hφ_cd.deriv_of_isOpen hL_open (by simp)
  have he1_cd : ContDiffOn ℝ ∞ (frenetE1 cUnit) L := hc_cd.deriv_of_isOpen hL_open (by simp)
  have hde1_cd : ContDiffOn ℝ ∞ (deriv (frenetE1 cUnit)) L :=
    he1_cd.deriv_of_isOpen hL_open (by simp)
  have hk1_cd : ContDiffOn ℝ ∞ (frenetK1 cUnit) L :=
    contDiffOn_minkowskiNorm_of_ne_zero hL_open hde1_cd hde1_ne
  have hk1_ne : ∀ t ∈ L, frenetK1 cUnit t ≠ 0 := fun t ht ↦
    ((signedNorm_pos_iff minkowski13Sign _).mpr (hde1_ne t ht)).ne'
  have he2_cd : ContDiffOn ℝ ∞ (frenetE2 cUnit) L :=
    contDiffOn_smul_vec' (hk1_cd.inv hk1_ne) hde1_cd
  have hmu1_cd : ContDiffOn ℝ ∞ (frenetMu1 cUnit) L :=
    (contDiffOn_minkowskiInner' he2_cd he2_cd).neg
  have hrem2_cd : ContDiffOn ℝ ∞ (frenetRem2 cUnit) L :=
    (he2_cd.deriv_of_isOpen hL_open (by simp)).sub
      (contDiffOn_smul_vec' (hmu1_cd.mul hk1_cd) he1_cd)
  have hk2_cd : ContDiffOn ℝ ∞ (frenetK2 cUnit) L :=
    contDiffOn_minkowskiNorm_of_ne_zero hL_open hrem2_cd hrem2_ne
  have hk2_ne : ∀ t ∈ L, frenetK2 cUnit t ≠ 0 := fun t ht ↦
    ((signedNorm_pos_iff minkowski13Sign _).mpr (hrem2_ne t ht)).ne'
  let a₁₀ : ℝ → ℝ := fun t ↦ (frenetK1 cUnit t)⁻¹ * deriv lam₀ t
  let a₁₁ : ℝ → ℝ := fun t ↦ (frenetK1 cUnit t)⁻¹ * (lam₀ t * deriv φ t)
  have ha₁₀_cd : ContDiffOn ℝ ∞ a₁₀ L :=
    (hk1_cd.inv hk1_ne).mul (hlam_cd.deriv_of_isOpen hL_open (by simp))
  have ha₁₁_cd : ContDiffOn ℝ ∞ a₁₁ L := (hk1_cd.inv hk1_ne).mul (hlam_cd.mul hdφ_cd)
  have ha₁₁_ne : ∀ t ∈ L, a₁₁ t ≠ 0 := fun t ht ↦
    mul_ne_zero (inv_ne_zero (hk1_ne t ht)) (mul_ne_zero (hlam_ne t ht) (hdφ_ne t ht))
  have he2_eq : ∀ t ∈ L, frenetE2 cUnit t = a₁₀ t • v₀ (φ t) + a₁₁ t • v₁ (φ t) := fun t ht ↦ by
    have hev : frenetE1 cUnit =ᶠ[𝓝 t] fun r ↦ lam₀ r • v₀ (φ r) :=
      Filter.eventually_of_mem (hL_open.mem_nhds ht) he1_eq
    have hd : deriv (frenetE1 cUnit) t =
        deriv lam₀ t • v₀ (φ t) + (lam₀ t * deriv φ t) • v₁ (φ t) := by
      rw [hev.deriv_eq]
      exact (hasDerivAt_smul_comp hL_open hI_open hlam_cd hφ_cd hφ_maps hv₀_cd ht).deriv
    rw [frenetE2_def, hd, smul_add, smul_smul, smul_smul]
  let a₂₀ : ℝ → ℝ := fun t ↦
    (frenetK2 cUnit t)⁻¹ * (deriv a₁₀ t - frenetMu1 cUnit t * frenetK1 cUnit t * lam₀ t)
  let a₂₁ : ℝ → ℝ := fun t ↦ (frenetK2 cUnit t)⁻¹ * (a₁₀ t * deriv φ t + deriv a₁₁ t)
  let a₂₂ : ℝ → ℝ := fun t ↦ (frenetK2 cUnit t)⁻¹ * (a₁₁ t * deriv φ t)
  have ha₂₀_cd : ContDiffOn ℝ ∞ a₂₀ L :=
    (hk2_cd.inv hk2_ne).mul ((ha₁₀_cd.deriv_of_isOpen hL_open (by simp)).sub
      ((hmu1_cd.mul hk1_cd).mul hlam_cd))
  have ha₂₁_cd : ContDiffOn ℝ ∞ a₂₁ L :=
    (hk2_cd.inv hk2_ne).mul ((ha₁₀_cd.mul hdφ_cd).add (ha₁₁_cd.deriv_of_isOpen hL_open (by simp)))
  have ha₂₂_cd : ContDiffOn ℝ ∞ a₂₂ L := (hk2_cd.inv hk2_ne).mul (ha₁₁_cd.mul hdφ_cd)
  have ha₂₂_ne : ∀ t ∈ L, a₂₂ t ≠ 0 := fun t ht ↦
    mul_ne_zero (inv_ne_zero (hk2_ne t ht)) (mul_ne_zero (ha₁₁_ne t ht) (hdφ_ne t ht))
  have he3_eq : ∀ t ∈ L,
      frenetE3 cUnit t = a₂₀ t • v₀ (φ t) + a₂₁ t • v₁ (φ t) + a₂₂ t • v₂ (φ t) := fun t ht ↦ by
    have hev : frenetE2 cUnit =ᶠ[𝓝 t] fun r ↦ a₁₀ r • v₀ (φ r) + a₁₁ r • v₁ (φ r) :=
      Filter.eventually_of_mem (hL_open.mem_nhds ht) he2_eq
    have hd : deriv (frenetE2 cUnit) t =
        (deriv a₁₀ t • v₀ (φ t) + (a₁₀ t * deriv φ t) • v₁ (φ t)) +
        (deriv a₁₁ t • v₁ (φ t) + (a₁₁ t * deriv φ t) • v₂ (φ t)) := by
      rw [hev.deriv_eq]
      exact ((hasDerivAt_smul_comp hL_open hI_open ha₁₀_cd hφ_cd hφ_maps hv₀_cd ht).fun_add
        (hasDerivAt_smul_comp hL_open hI_open ha₁₁_cd hφ_cd hφ_maps hv₁_cd ht)).deriv
    rw [frenetE3_def, frenetRem2_def, hd, he1_eq t ht]
    ext i
    simp only [a₂₀, a₂₁, a₂₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let a₃₀ : ℝ := deriv a₂₀ s
  let a₃₁ : ℝ := a₂₀ s * deriv φ s + deriv a₂₁ s
  let a₃₂ : ℝ := a₂₁ s * deriv φ s + deriv a₂₂ s
  let a₃₃ : ℝ := a₂₂ s * deriv φ s
  have ha₃₃_ne : a₃₃ ≠ 0 := mul_ne_zero (ha₂₂_ne s hs) (hdφ_ne s hs)
  have hde3_eq : deriv (frenetE3 cUnit) s =
      a₃₀ • v₀ (φ s) + a₃₁ • v₁ (φ s) + a₃₂ • v₂ (φ s) + a₃₃ • v₃ (φ s) := by
    have hev : frenetE3 cUnit =ᶠ[𝓝 s]
        fun r ↦ a₂₀ r • v₀ (φ r) + a₂₁ r • v₁ (φ r) + a₂₂ r • v₂ (φ r) :=
      Filter.eventually_of_mem (hL_open.mem_nhds hs) he3_eq
    have hd := (((hasDerivAt_smul_comp hL_open hI_open ha₂₀_cd hφ_cd hφ_maps hv₀_cd hs).fun_add
      (hasDerivAt_smul_comp hL_open hI_open ha₂₁_cd hφ_cd hφ_maps hv₁_cd hs)).fun_add
      (hasDerivAt_smul_comp hL_open hI_open ha₂₂_cd hφ_cd hφ_maps hv₂_cd hs)).deriv
    rw [hev.deriv_eq, hd]
    ext i
    simp only [a₃₀, a₃₁, a₃₂, a₃₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
    ![lam₀ s, 0, 0, 0],
    ![a₁₀ s, a₁₁ s, 0, 0],
    ![a₂₀ s, a₂₁ s, a₂₂ s, 0],
    ![a₃₀, a₃₁, a₃₂, a₃₃]]
  have hmat : Matrix.of ![frenetE1 cUnit s, frenetE2 cUnit s, frenetE3 cUnit s,
      deriv (frenetE3 cUnit) s] =
      M * Matrix.of ![v₀ (φ s), v₁ (φ s), v₂ (φ s), v₃ (φ s)] := by
    ext i j
    fin_cases i
    · change frenetE1 cUnit s j = _
      rw [he1_eq s hs, Matrix.mul_apply, Fin.sum_univ_four]
      simp [M]
    · change frenetE2 cUnit s j = _
      rw [he2_eq s hs, Matrix.mul_apply, Fin.sum_univ_four]
      simp [M]
    · change frenetE3 cUnit s j = _
      rw [he3_eq s hs, Matrix.mul_apply, Fin.sum_univ_four]
      simp [M]
    · change deriv (frenetE3 cUnit) s j = _
      rw [hde3_eq, Matrix.mul_apply, Fin.sum_univ_four]
      simp [M]
  have hdet_frame : Matrix.det ![frenetE1 cUnit s, frenetE2 cUnit s, frenetE3 cUnit s,
      deriv (frenetE3 cUnit) s] ≠ 0 := by
    change (Matrix.of ![frenetE1 cUnit s, frenetE2 cUnit s, frenetE3 cUnit s,
      deriv (frenetE3 cUnit) s]).det ≠ 0
    rw [hmat, Matrix.det_mul, det_lower_tri4]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hlam_ne s hs) (ha₁₁_ne s hs)) (ha₂₂_ne s hs)) ha₃₃_ne)
      hdet
  have hk3_eq : frenetK3 cUnit s =
      frenetEps4 cUnit s ^ 2 *
        Matrix.det ![frenetE1 cUnit s, frenetE2 cUnit s, frenetE3 cUnit s,
          deriv (frenetE3 cUnit) s] := by
    rw [frenetK3_def, frenetE4_def, minkowskiInner_def, signedInner_smul_right,
      signedInner_comm, lorentzCross4_def, signedInner_signedCross4 isCausalSignVec_minkowski13Sign,
      det_row_cycle4']
    ring
  rw [hk3_eq, frenetEps4_sq_eq_one (hde1_ne s hs) (hrem2_ne s hs), one_mul]
  exact hdet_frame

/-- Specialization of the triangular-determinant criterion to `parametricMannheimCurve α g h u₀`:
if `mannheimQuadN g h` never vanishes on `I` and the Wronskian determinant of
`u ↦ ![Real.sinh u, Real.cosh u, g u, h u]` is nonzero at `u ∈ I`, then `frenetK3` is nonzero at
`arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u`. -/
theorem frenetK3_unitSpeedReparam_parametricMannheimCurve_ne_zero
    {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hN_ne : ∀ t ∈ I, mannheimQuadN g h t ≠ 0) (hu : u ∈ I)
    (hdet : Matrix.det
      ![(fun t ↦ ![Real.sinh t, Real.cosh t, g t, h t]) u,
        deriv (fun t ↦ ![Real.sinh t, Real.cosh t, g t, h t]) u,
        deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, g t, h t])) u,
        deriv (deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, g t, h t]))) u] ≠ 0) :
    frenetK3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) ≠ 0 := by
  let c := parametricMannheimCurve α g h u₀
  let cUnit := unitSpeedReparam c I u₀
  let L := arcLengthMap c u₀ '' I
  let φ := Function.invFunOn (arcLengthMap c u₀) I
  let v₀ : ℝ → Fin 4 → ℝ := fun t ↦ ![Real.sinh t, Real.cosh t, g t, h t]
  let lam₀ : ℝ → ℝ := fun t ↦ (α / |α|) * (Real.sqrt (mannheimQuadA g h (φ t)))⁻¹
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hφ_cd := contDiffOn_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hφ_maps : Set.MapsTo φ L I := fun _ ht ↦ invFunOn_arcLengthMap_mem ht
  have hs : arcLengthMap c u₀ u ∈ L := ⟨u, hu, rfl⟩
  have hφs : φ (arcLengthMap c u₀ u) = u :=
    invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_cd hc_sp hu
  have hlam_cd : ContDiffOn ℝ ∞ lam₀ L := by
    have hA_cd : ContDiffOn ℝ ∞ (fun t ↦ mannheimQuadA g h (φ t)) L :=
      (contDiffOn_mannheimQuadA hg hh).comp hφ_cd hφ_maps
    have hsqrt_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (mannheimQuadA g h (φ t))) L :=
      fun t ht ↦ ((hA_cd.contDiffAt (hL_open.mem_nhds ht)).sqrt
        (mannheimQuadA_pos g h (φ t)).ne').contDiffWithinAt
    exact contDiffOn_const.mul (hsqrt_cd.inv fun t _ ↦
      (Real.sqrt_pos.mpr (mannheimQuadA_pos g h (φ t))).ne')
  have hv₀_cd : ContDiffOn ℝ ∞ v₀ I := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact Real.contDiff_sinh.contDiffOn
    · exact Real.contDiff_cosh.contDiffOn
    · exact hg
    · exact hh
  have hlam_ne : ∀ t ∈ L, lam₀ t ≠ 0 := fun t _ ↦
    mul_ne_zero (div_ne_zero hα (abs_ne_zero.mpr hα))
      (inv_ne_zero (Real.sqrt_pos.mpr (mannheimQuadA_pos g h (φ t))).ne')
  have hdφ_ne : ∀ t ∈ L, deriv φ t ≠ 0 := fun t ht ↦ by
    rw [(hasDerivAt_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp ht).deriv]
    exact inv_ne_zero (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_sp (hφ_maps ht)).ne'
  have he1_eq : ∀ t ∈ L, frenetE1 cUnit t = lam₀ t • v₀ (φ t) := fun t ht ↦ by
    have h1 := frenetE1_unitSpeedReparam_parametricMannheimCurve
      hI_open hI_conv hu₀ hα hg hh hf_pos (hφ_maps ht)
    rwa [arcLengthMap_invFunOn_apply ht] at h1
  have hde1_ne : ∀ t ∈ L,
      minkowskiInner (deriv (frenetE1 cUnit) t) (deriv (frenetE1 cUnit) t) ≠ 0 := fun t ht ↦ by
    have hu' := hφ_maps ht
    rw [← arcLengthMap_invFunOn_apply ht,
      minkowskiInner_deriv_frenetE1_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu']
    have hA_pos := mannheimQuadA_pos g h (φ t)
    exact mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hα)
        (hf_pos _ hu').ne') (Real.sqrt_pos.mpr hA_pos).ne')))
      (pow_ne_zero 2 (inv_ne_zero hA_pos.ne')))
      ((mannheimWeight_pos_iff g h (φ t)).mp (hf_pos _ hu')).1
  have hrem2_ne : ∀ t ∈ L,
      minkowskiInner (frenetRem2 cUnit t) (frenetRem2 cUnit t) ≠ 0 := fun t ht ↦ by
    have hu' := hφ_maps ht
    rw [← arcLengthMap_invFunOn_apply ht,
      minkowskiInner_frenetRem2_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu']
    have hQ_ne := ((mannheimWeight_pos_iff g h (φ t)).mp (hf_pos _ hu')).1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero (abs_ne_zero.mpr hα)
        (hf_pos _ hu').ne'))))
      (inv_ne_zero (abs_ne_zero.mpr hQ_ne)))
      (inv_ne_zero hQ_ne))
      (hN_ne _ hu')
  have hdet' : Matrix.det ![v₀ (φ (arcLengthMap c u₀ u)), deriv v₀ (φ (arcLengthMap c u₀ u)),
      deriv (deriv v₀) (φ (arcLengthMap c u₀ u)),
      deriv (deriv (deriv v₀)) (φ (arcLengthMap c u₀ u))] ≠ 0 := by
    have hmat : ![v₀ (φ (arcLengthMap c u₀ u)), deriv v₀ (φ (arcLengthMap c u₀ u)),
        deriv (deriv v₀) (φ (arcLengthMap c u₀ u)),
        deriv (deriv (deriv v₀)) (φ (arcLengthMap c u₀ u))] =
        ![v₀ u, deriv v₀ u, deriv (deriv v₀) u, deriv (deriv (deriv v₀)) u] := by
      ext i j; fin_cases i <;> simp [hφs]
    rwa [hmat]
  exact frenetK3_ne_zero_of_scaled_reparam_det_ne_zero hL_open hI_open hs
    (contDiffOn_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp)
    hlam_cd hφ_cd hφ_maps hv₀_cd hlam_ne hdφ_ne he1_eq hde1_ne hrem2_ne hdet'

end WronskianCriterion

/-! ### 2. Full Intended-Domain Witness for the Parametric Representation (Theorem 3.4) -/

section ParametricWitness

private lemma deriv_two_mul : deriv (fun u : ℝ ↦ 2 * u) = fun _ ↦ (2 : ℝ) :=
  funext fun u ↦ (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u).deriv

private lemma deriv2_two_mul : deriv (deriv (fun u : ℝ ↦ 2 * u)) = fun _ ↦ (0 : ℝ) := by
  rw [deriv_two_mul]; exact funext fun u ↦ deriv_const u (2 : ℝ)

private lemma deriv_const_two : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ (0 : ℝ) :=
  funext fun u ↦ deriv_const u (2 : ℝ)

private lemma deriv2_const_two : deriv (deriv (fun _ : ℝ ↦ (2 : ℝ))) = fun _ ↦ (0 : ℝ) := by
  rw [deriv_const_two]; exact funext fun u ↦ deriv_const u (0 : ℝ)

private lemma ball_half_sq_lt {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) (1 / 2)) : t ^ 2 < 1 / 4 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have h1 := sq_lt_sq' (by linarith [abs_nonneg t]) ht
  rw [sq_abs] at h1; linarith

/-- Explicit quadratic invariants for the benchmark parametric data `g(u) = 2u`, `h(u) = 2`. -/
theorem linearParametric_quad_formulas (t : ℝ) :
    mannheimQuadA (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t = 5 + 4 * t ^ 2 ∧
    mannheimQuadQ (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t = 15 - 4 * t ^ 2 ∧
    mannheimQuadN (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t = 4 * t ^ 2 - 12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mannheimQuadA_apply]; ring
  · rw [mannheimQuadQ_apply, deriv_two_mul, deriv_const_two]; ring
  · rw [mannheimQuadN_apply, deriv2_two_mul, deriv2_const_two, deriv_two_mul, deriv_const_two]; ring

/-- Domain sign inequalities (`0 < f`, `0 < Q`, `N < 0`) for `g(u) = 2u`, `h(u) = 2` on
`Metric.ball 0 (1 / 2)`. -/
theorem linearParametric_domain_pos {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    0 < mannheimWeight (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t ∧
    0 < mannheimQuadQ (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t ∧
    mannheimQuadN (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) t < 0 := by
  have htsq := ball_half_sq_lt ht
  obtain ⟨hA, hQ, hN⟩ := linearParametric_quad_formulas t
  have hA_pos : 0 < 5 + 4 * t ^ 2 := by nlinarith [sq_nonneg t]
  have hQ_pos : 0 < 15 - 4 * t ^ 2 := by linarith
  have hN_neg : 4 * t ^ 2 - 12 < 0 := by linarith
  have hD_pos : 0 < (15 - 4 * t ^ 2) ^ 3 - (5 + 4 * t ^ 2) ^ 3 * (4 * t ^ 2 - 12) := by
    have hneg := mul_neg_of_pos_of_neg (pow_pos hA_pos 3) hN_neg
    linarith [pow_pos hQ_pos 3]
  refine ⟨?_, by rw [hQ]; exact hQ_pos, by rw [hN]; exact hN_neg⟩
  rw [mannheimWeight_pos_iff, hA, hQ, hN]; exact ⟨hQ_pos.ne', hD_pos.ne'⟩

private lemma det_linearParametric_dir (u : ℝ) :
    Matrix.det
      ![(fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)]) u,
        deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)]) u,
        deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)])) u,
        deriv (deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)]))) u] = 4 := by
  have hv₁ : deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)]) =
      fun t ↦ ![Real.cosh t, Real.sinh t, 2, 0] := funext fun t ↦ by
    have hd : HasDerivAt (fun r ↦ ![Real.sinh r, Real.cosh r, 2 * r, (2 : ℝ)])
        ![Real.cosh t, Real.sinh t, 2, 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact Real.hasDerivAt_sinh t
      · exact Real.hasDerivAt_cosh t
      · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      · exact hasDerivAt_const t (2 : ℝ)
    exact hd.deriv
  have hv₂ : deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)])) =
      fun t ↦ ![Real.sinh t, Real.cosh t, 0, 0] := by
    rw [hv₁]; exact funext fun t ↦ by
      have hd : HasDerivAt (fun r ↦ ![Real.cosh r, Real.sinh r, (2 : ℝ), 0])
          ![Real.sinh t, Real.cosh t, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact Real.hasDerivAt_cosh t
        · exact Real.hasDerivAt_sinh t
        · exact hasDerivAt_const t (2 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
      exact hd.deriv
  have hv₃ : deriv (deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t, (2 : ℝ)]))) =
      fun t ↦ ![Real.cosh t, Real.sinh t, 0, 0] := by
    rw [hv₂]; exact funext fun t ↦ by
      have hd : HasDerivAt (fun r ↦ ![Real.sinh r, Real.cosh r, (0 : ℝ), 0])
          ![Real.cosh t, Real.sinh t, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact Real.hasDerivAt_sinh t
        · exact Real.hasDerivAt_cosh t
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
      exact hd.deriv
  rw [hv₃, hv₂, hv₁]
  have hdet_eq : Matrix.det
      ![![Real.sinh u, Real.cosh u, 2 * u, 2], ![Real.cosh u, Real.sinh u, 2, 0],
        ![Real.sinh u, Real.cosh u, 0, 0], ![Real.cosh u, Real.sinh u, 0, 0]] =
      4 * (Real.cosh u ^ 2 - Real.sinh u ^ 2) := by
    rw [det_fin4_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet_eq, Real.cosh_sq_sub_sinh_sq, mul_one]

/-- For every `α ≠ 0`, the unit-speed reparametrization of
`parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0` on `Metric.ball 0 (1 / 2)` is a
Case 1 (`.timelikeFourth`) special spacelike Frenet curve (with `frenetK3 ≠ 0` everywhere). -/
theorem isSpecialSpacelikeFrenetCurveOn_linearParametric {α : ℝ} (hα : α ≠ 0) :
    IsSpecialSpacelikeFrenetCurveOn .timelikeFourth
      (unitSpeedReparam (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0)
      (frenetFrame (unitSpeedReparam (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0))
      (frenetK1 (unitSpeedReparam (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0))
      (frenetK2 (unitSpeedReparam (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0))
      (frenetK3 (unitSpeedReparam (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0))
      (arcLengthMap (parametricMannheimCurve α (fun u ↦ 2 * u) (fun _ ↦ 2) 0) 0 ''
        Metric.ball 0 (1 / 2)) := by
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 2 * u) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  refine exist_isSpecialSpacelikeFrenetCurveOn_parametricMannheimCurve_timelikeFourth
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hα hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1)
    (fun t ht ↦ (linearParametric_domain_pos ht).2.1)
    (fun t ht ↦ (linearParametric_domain_pos ht).2.2) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact frenetK3_unitSpeedReparam_parametricMannheimCurve_ne_zero
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hα hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1)
    (fun t ht ↦ (linearParametric_domain_pos ht).2.2.ne) hu
    (by rw [det_linearParametric_dir u]; norm_num)

private lemma linearParametric_k1_formula {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    frenetK1 (unitSpeedReparam (parametricMannheimCurve 1 (fun u ↦ 2 * u) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0)
      (arcLengthMap (parametricMannheimCurve 1 (fun u ↦ 2 * u) (fun _ ↦ 2) 0) 0 u) =
      (15 - 4 * u ^ 2) ^ 3 /
        ((15 - 4 * u ^ 2) ^ 3 - (5 + 4 * u ^ 2) ^ 3 * (4 * u ^ 2 - 12)) := by
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 2 * u) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  rw [frenetK1_unitSpeedReparam_parametricMannheimCurve
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_ne_zero hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1) hu]
  obtain ⟨hA, hQ, hN⟩ := linearParametric_quad_formulas u
  obtain ⟨_, hQ_pos, hN_neg⟩ := linearParametric_domain_pos hu
  have hA_pos : 0 < 5 + 4 * u ^ 2 := by nlinarith [sq_nonneg u]
  rw [hQ] at hQ_pos; rw [hN] at hN_neg
  have hD_pos : 0 < (15 - 4 * u ^ 2) ^ 3 - (5 + 4 * u ^ 2) ^ 3 * (4 * u ^ 2 - 12) := by
    have hneg := mul_neg_of_pos_of_neg (pow_pos hA_pos 3) hN_neg
    linarith [pow_pos hQ_pos 3]
  rw [mannheimWeight_eq_quad, hA, hQ, hN, abs_one, one_mul, abs_of_pos hQ_pos, abs_of_pos hD_pos,
    Real.sqrt_eq_rpow]
  have hA_ne : (5 + 4 * u ^ 2) ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
  have hQ_rpow : (15 - 4 * u ^ 2) ^ (-(5 : ℝ) / 2) * (15 - 4 * u ^ 2) ^ (3 : ℝ) =
      (15 - 4 * u ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hQ_pos]; norm_num
  have hQ3 : ((15 - 4 * u ^ 2) ^ (3 : ℝ)) = (15 - 4 * u ^ 2) ^ (3 : ℕ) :=
    Real.rpow_natCast _ 3
  have hQ_pow_ne : (15 - 4 * u ^ 2) ^ (-(5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hQ_pos _).ne'
  rw [← hQ_rpow, hQ3]
  field_simp [hA_ne, hQ_pow_ne, hD_pos.ne']

/-- Strict non-constancy of both curvatures `k₁` and `k₂` at any nonzero `u ∈ Metric.ball 0 (1 / 2)`
for the Case 1 parametric benchmark curve `α = 1`, `g(u) = 2u`, `h(u) = 2`. -/
theorem frenetK1_k2_ne_zero_linearParametric {u : ℝ}
    (hu : u ∈ Metric.ball (0 : ℝ) (1 / 2)) (hu0 : u ≠ 0) :
    let c := parametricMannheimCurve 1 (fun u : ℝ ↦ 2 * u) (fun _ ↦ 2) 0
    let cUnit := unitSpeedReparam c (Metric.ball 0 (1 / 2)) 0
    frenetK1 cUnit (arcLengthMap c 0 u) ≠ frenetK1 cUnit (arcLengthMap c 0 0) ∧
    frenetK2 cUnit (arcLengthMap c 0 u) ≠ frenetK2 cUnit (arcLengthMap c 0 0) := by
  intro c cUnit
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 2 * x) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hk1_0 : frenetK1 cUnit (arcLengthMap c 0 0) = 9 / 13 := by
    rw [linearParametric_k1_formula hu₀]; norm_num
  have hk1_u := linearParametric_k1_formula hu
  have ht_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
  have ht_lt : u ^ 2 < 1 / 4 := ball_half_sq_lt hu
  set t := u ^ 2
  have hQ_pos : 0 < 15 - 4 * t := by linarith
  have hA_pos : 0 < 5 + 4 * t := by linarith
  have hN_neg : 4 * t - 12 < 0 := by linarith
  have hD_pos : 0 < (15 - 4 * t) ^ 3 - (5 + 4 * t) ^ 3 * (4 * t - 12) := by
    have hneg := mul_neg_of_pos_of_neg (pow_pos hA_pos 3) hN_neg
    linarith [pow_pos hQ_pos 3]
  have hlt : frenetK1 cUnit (arcLengthMap c 0 u) < 9 / 13 := by
    rw [hk1_u, div_lt_div_iff₀ hD_pos (by norm_num)]
    have hpoly : 4 * (15 - 4 * t) ^ 3 + 9 * (5 + 4 * t) ^ 3 * (4 * t - 12) =
        4 * t * (576 * t ^ 3 + 368 * t ^ 2 - 3060 * t - 9675) := by ring
    have hfac : 576 * t ^ 3 + 368 * t ^ 2 - 3060 * t - 9675 < 0 := by
      have ht2 : t ^ 2 < 1 / 16 := by nlinarith
      have ht3 : t ^ 3 < 1 / 64 := by nlinarith
      nlinarith
    have hprod : 4 * t * (576 * t ^ 3 + 368 * t ^ 2 - 3060 * t - 9675) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hfac
    linarith
  have hgt : (1 / 2 : ℝ) < frenetK1 cUnit (arcLengthMap c 0 u) := by
    rw [hk1_u, div_lt_div_iff₀ (by norm_num) hD_pos]
    have hpoly : 2 * (15 - 4 * t) ^ 3 - ((15 - 4 * t) ^ 3 - (5 + 4 * t) ^ 3 * (4 * t - 12)) =
        256 * t ^ 4 + 128 * t ^ 3 - 960 * t ^ 2 - 5800 * t + 1875 := by ring
    have hpos : 0 < 256 * t ^ 4 + 128 * t ^ 3 - 960 * t ^ 2 - 5800 * t + 1875 := by
      have ht2 : t ^ 2 < 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (t ^ 2), pow_nonneg ht_pos.le 3]
    linarith
  have hF := isSpecialSpacelikeFrenetCurveOn_linearParametric one_ne_zero
  have hrel := (curvature_relation_parametricMannheimCurve_timelikeFourth
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_pos hg hh
    (fun r hr ↦ (linearParametric_domain_pos hr).1) hF).2
  have hrel_u : frenetK1 cUnit (arcLengthMap c 0 u) =
      1 * (frenetK1 cUnit (arcLengthMap c 0 u) ^ 2 + frenetK2 cUnit (arcLengthMap c 0 u) ^ 2) :=
    hrel u hu
  have hrel_0 : frenetK1 cUnit (arcLengthMap c 0 0) =
      1 * (frenetK1 cUnit (arcLengthMap c 0 0) ^ 2 + frenetK2 cUnit (arcLengthMap c 0 0) ^ 2) :=
    hrel 0 hu₀
  refine ⟨by linarith, fun hk2_eq ↦ ?_⟩
  have hsq_eq : frenetK1 cUnit (arcLengthMap c 0 u) - frenetK1 cUnit (arcLengthMap c 0 u) ^ 2 =
      frenetK1 cUnit (arcLengthMap c 0 0) - frenetK1 cUnit (arcLengthMap c 0 0) ^ 2 := by
    rw [hk2_eq] at hrel_u; linarith
  nlinarith [hk1_0, hlt, hgt, hsq_eq]

/-- **Full intended-domain witness for the parametric representation (Theorem 3.4)**:
with `α = 1`, `g(u) = 2u`, `h(u) = 2` on `I = Metric.ball 0 (1 / 2)` (`u₀ = 0`), the unit-speed
reparametrization `cUnit` of `parametricMannheimCurve 1 g h 0` is a Case 1 (`.timelikeFourth`)
special spacelike Frenet curve satisfying `k₁(s) = α(k₁(s)² + k₂(s)²)` everywhere on its
arc-length domain `L`, with strictly non-constant curvatures `k₁` and `k₂`. -/
theorem witness_theorem34_timelikeFourth :
    ∃ (α : ℝ) (g h : ℝ → ℝ) (I : Set ℝ) (u₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ u₀ ∈ I ∧ 0 < α ∧
      ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, 0 < mannheimWeight g h t) ∧
      (let c := parametricMannheimCurve α g h u₀
       let cUnit := unitSpeedReparam c I u₀
       let L := arcLengthMap c u₀ '' I
       IsSpecialSpacelikeFrenetCurveOn .timelikeFourth cUnit
         (frenetFrame cUnit) (frenetK1 cUnit) (frenetK2 cUnit) (frenetK3 cUnit) L ∧
       (∀ s ∈ L, frenetK1 cUnit s = α * (frenetK1 cUnit s ^ 2 + frenetK2 cUnit s ^ 2)) ∧
       (∃ s₁ ∈ L, ∃ s₂ ∈ L, frenetK1 cUnit s₁ ≠ frenetK1 cUnit s₂) ∧
       (∃ s₁ ∈ L, ∃ s₂ ∈ L, frenetK2 cUnit s₁ ≠ frenetK2 cUnit s₂)) := by
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  have hu₁ : (1 / 4 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; norm_num
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 2 * u) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hF := isSpecialSpacelikeFrenetCurveOn_linearParametric one_ne_zero
  have hrel := (curvature_relation_parametricMannheimCurve_timelikeFourth
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_pos hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1) hF).1
  obtain ⟨hk1_ne, hk2_ne⟩ := frenetK1_k2_ne_zero_linearParametric hu₁ (by norm_num)
  exact ⟨1, fun u ↦ 2 * u, fun _ ↦ 2, Metric.ball 0 (1 / 2), 0,
    Metric.isOpen_ball, convex_ball 0 (1 / 2), hu₀, one_pos, hg, hh,
    fun t ht ↦ (linearParametric_domain_pos ht).1, hF, hrel,
    ⟨_, ⟨1 / 4, hu₁, rfl⟩, _, ⟨0, hu₀, rfl⟩, hk1_ne⟩,
    ⟨_, ⟨1 / 4, hu₁, rfl⟩, _, ⟨0, hu₀, rfl⟩, hk2_ne⟩⟩

end ParametricWitness

/-! ### 3. Compiling Counterexamples for Formalization Notes -/

section SourceErrataCounterexamples

/-- **Section 2 line 246 third-curvature sign discrepancy**: on any Case 1 (`.timelikeFourth`)
special spacelike Frenet curve `(c, e, k₁, k₂, k₃)` on `L`, `⟨e₃'(s), e₄(s)⟩ = -k₃(s)` and hence
`⟨e₃'(s), e₄(s)⟩ ≠ k₃(s)` for every `s ∈ L` (omitting the causal sign `ε₄ = -1`). -/
theorem minkowskiInner_deriv_e2_e3_ne_k3_timelikeFourth
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hC : IsSpecialSpacelikeFrenetCurveOn .timelikeFourth c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) = -k₃ s ∧
    minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) ≠ k₃ s := by
  have hk := hC.k₃_eq_frameSign_mul_minkowskiInner hs
  rw [frameSign_timelikeFourth, singleTimelikeSign_def] at hk
  simp only [Fin.isValue, ↓reduceIte, neg_one_mul] at hk
  have heq : minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) = -k₃ s := by linarith
  refine ⟨heq, fun hbad ↦ hC.k₃_ne_zero hs (by linarith)⟩

/-- **Concrete global counterexample to `k₃(s) = ⟨e₃'(s), e₄(s)⟩`** (`main.tex` line 246): there
exists a global smooth Case 1 (`.timelikeFourth`) special spacelike Frenet curve on `Set.univ` in
$E_1^4$ for which `minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) ≠ k₃ s` at every `s : ℝ`. -/
theorem counterexample_k3_extraction_without_frameSign :
    ∃ c e k₁ k₂ k₃,
      IsSpecialSpacelikeFrenetCurveOn .timelikeFourth c e k₁ k₂ k₃ Set.univ ∧
      ∀ s : ℝ, minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) = -k₃ s ∧
        minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) ≠ k₃ s := by
  obtain ⟨c, e, k₁, k₂, k₃, hM⟩ := exists_isGeneralizedMannheimCurveOn_univ
  have hC := hM.isSpecialSpacelikeFrenetCurveOn
  exact ⟨c, e, k₁, k₂, k₃, hC, fun s ↦ minkowskiInner_deriv_e2_e3_ne_k3_timelikeFourth hC trivial⟩

/-- **Theorem 3.4 negative-`α` counterexample** (`main.tex` lines 894–934 and 969–971): with
`α = -1 ≠ 0`, `g(u) = 2u`, `h(u) = 2` on `I = Metric.ball 0 (1 / 2)` (`u₀ = 0`), the parametric
curve is a genuine Case 1 (`.timelikeFourth`) special spacelike Frenet curve with strictly positive
smooth weight `mannheimWeight g h`, yet fails `k₁(s) = α(k₁(s)² + k₂(s)²)` at every point `s` of
its domain (satisfying `k₁(s) = |α|(k₁(s)² + k₂(s)²) = -(α(k₁(s)² + k₂(s)²))` instead). -/
theorem counterexample_theorem34_neg_alpha :
    ∃ (α : ℝ) (g h : ℝ → ℝ) (I : Set ℝ) (u₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ u₀ ∈ I ∧ α ≠ 0 ∧ α < 0 ∧
      ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, 0 < mannheimWeight g h t) ∧
      (let c := parametricMannheimCurve α g h u₀
       let cUnit := unitSpeedReparam c I u₀
       let L := arcLengthMap c u₀ '' I
       IsSpecialSpacelikeFrenetCurveOn .timelikeFourth cUnit
         (frenetFrame cUnit) (frenetK1 cUnit) (frenetK2 cUnit) (frenetK3 cUnit) L ∧
       (∀ s ∈ L, frenetK1 cUnit s ≠ α * (frenetK1 cUnit s ^ 2 + frenetK2 cUnit s ^ 2))) := by
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 2 * u) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hF := isSpecialSpacelikeFrenetCurveOn_linearParametric (α := -1) (by norm_num)
  refine ⟨-1, fun u ↦ 2 * u, fun _ ↦ 2, Metric.ball 0 (1 / 2), 0,
    Metric.isOpen_ball, convex_ball 0 (1 / 2), hu₀, by norm_num, by norm_num, hg, hh,
    fun t ht ↦ (linearParametric_domain_pos ht).1, hF, fun s hs ↦ ?_⟩
  have hk1 := hF.k₁_pos hs
  have hk2 := hF.k₂_pos hs
  nlinarith

private lemma deriv_case2G : deriv (fun u : ℝ ↦ 2 * u + u ^ 2) = fun u ↦ 2 + 2 * u :=
  funext fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact (h1.fun_add h2).deriv

private lemma deriv2_case2G : deriv (deriv (fun u : ℝ ↦ 2 * u + u ^ 2)) = fun _ ↦ (2 : ℝ) := by
  rw [deriv_case2G]; exact funext fun u ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 u := hasDerivAt_const u (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hadd := (h1.fun_add h2).deriv
    rwa [zero_add] at hadd

private lemma deriv_const_one : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) :=
  funext fun u ↦ deriv_const u (1 : ℝ)

private lemma deriv2_const_one : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ (0 : ℝ) := by
  rw [deriv_const_one]; exact funext fun u ↦ deriv_const u (0 : ℝ)

private lemma case2_domain_signs {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) (1 / 10)) :
    0 < mannheimWeight (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ∧
    0 < mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ∧
    0 < mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have habs := abs_lt.mp ht
  have ht2 : t ^ 2 < 1 / 100 := by nlinarith
  have hA : mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t =
      2 + (2 * t + t ^ 2) ^ 2 := by
    rw [mannheimQuadA_apply]; ring
  have hQ : mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t =
      2 * (2 + 2 * t) ^ 2 - 2 - (2 * t + t ^ 2) ^ 2 := by
    rw [mannheimQuadQ_apply, deriv_case2G, deriv_const_one]; ring
  have hN : mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t =
      (2 * t + t ^ 2 - 2) ^ 2 + 5 - (2 + 2 * t) ^ 2 := by
    rw [mannheimQuadN_apply, deriv2_case2G, deriv2_const_one, deriv_case2G, deriv_const_one]; ring
  have hg_lt : -(21 / 100 : ℝ) < 2 * t + t ^ 2 ∧ 2 * t + t ^ 2 < 21 / 100 := by
    constructor <;> nlinarith [sq_nonneg t]
  have hg_sq : (2 * t + t ^ 2) ^ 2 < 1 / 20 := by nlinarith
  have hQ_gt4 : 4 < mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t := by
    rw [hQ]; nlinarith
  have hN_pos : 0 < mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t := by
    rw [hN]; nlinarith
  have hN_lt7 : mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t < 7 := by
    rw [hN]; nlinarith
  have hA_pos : 0 < mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t :=
    mannheimQuadA_pos _ _ t
  have hA_tight : mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t < 41 / 20 := by
    rw [hA]; linarith
  have hQ3 : (64 : ℝ) < mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 := by
    have h1 : (4 : ℝ) ^ 3 < mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 := by
      gcongr
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  have hA3 : mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 < 9 := by
    have h1 : mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 < (41 / 20 : ℝ) ^ 3 := by
      gcongr
    linarith [show (41 / 20 : ℝ) ^ 3 < 9 by norm_num]
  have hD_pos : 0 < mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 -
      mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 *
        mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t := by
    have hmul : mannheimQuadA (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t ^ 3 *
        mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) t < 63 := by nlinarith
    linarith
  refine ⟨?_, by linarith, hN_pos⟩
  rw [mannheimWeight_pos_iff]
  exact ⟨by linarith, hD_pos.ne'⟩

private lemma det_case2_dir (u : ℝ) :
    Matrix.det
      ![(fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)]) u,
        deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)]) u,
        deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)])) u,
        deriv (deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)]))) u] =
      2 + 2 * u := by
  have hv₁ : deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)]) =
      fun t ↦ ![Real.cosh t, Real.sinh t, 2 + 2 * t, 0] := funext fun t ↦ by
    have hd : HasDerivAt (fun r ↦ ![Real.sinh r, Real.cosh r, 2 * r + r ^ 2, (1 : ℝ)])
        ![Real.cosh t, Real.sinh t, 2 + 2 * t, 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact Real.hasDerivAt_sinh t
      · exact Real.hasDerivAt_cosh t
      · have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact h1.fun_add h2
      · exact hasDerivAt_const t (1 : ℝ)
    exact hd.deriv
  have hv₂ : deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)])) =
      fun t ↦ ![Real.sinh t, Real.cosh t, 2, 0] := by
    rw [hv₁]; exact funext fun t ↦ by
      have hd : HasDerivAt (fun r ↦ ![Real.cosh r, Real.sinh r, 2 + 2 * r, (0 : ℝ)])
          ![Real.sinh t, Real.cosh t, 2, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact Real.hasDerivAt_cosh t
        · exact Real.hasDerivAt_sinh t
        · have h1 : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 t := hasDerivAt_const t (2 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
            simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          simpa using h1.fun_add h2
        · exact hasDerivAt_const t (0 : ℝ)
      exact hd.deriv
  have hv₃ : deriv (deriv (deriv (fun t ↦ ![Real.sinh t, Real.cosh t, 2 * t + t ^ 2, (1 : ℝ)]))) =
      fun t ↦ ![Real.cosh t, Real.sinh t, 0, 0] := by
    rw [hv₂]; exact funext fun t ↦ by
      have hd : HasDerivAt (fun r ↦ ![Real.sinh r, Real.cosh r, (2 : ℝ), 0])
          ![Real.cosh t, Real.sinh t, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact Real.hasDerivAt_sinh t
        · exact Real.hasDerivAt_cosh t
        · exact hasDerivAt_const t (2 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
      exact hd.deriv
  rw [hv₃, hv₂, hv₁]
  have hdet_eq : Matrix.det
      ![![Real.sinh u, Real.cosh u, 2 * u + u ^ 2, 1], ![Real.cosh u, Real.sinh u, 2 + 2 * u, 0],
        ![Real.sinh u, Real.cosh u, 2, 0], ![Real.cosh u, Real.sinh u, 0, 0]] =
      (2 + 2 * u) * (Real.cosh u ^ 2 - Real.sinh u ^ 2) := by
    rw [det_fin4_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet_eq, Real.cosh_sq_sub_sinh_sq, mul_one]

/-- **Theorem 3.4 Case 2 (`.timelikeThird`) counterexample with `α > 0`** (`main.tex` lines
894–934 and 1114): with `α = 1 > 0`, `g(u) = 2u + u²`, `h(u) = 1` on `I = Metric.ball 0 (1 / 10)`
(`u₀ = 0`), the parametric curve is a genuine Case 2 (`.timelikeThird`) special spacelike Frenet
curve with strictly positive smooth weight `mannheimWeight g h`, yet fails
`k₁(s) = α(k₁(s)² + k₂(s)²)` at every point `s` of its domain (satisfying
`k₁(s) = α |k₁(s)² - k₂(s)²| < α(k₁(s)² + k₂(s)²)` instead). -/
theorem counterexample_theorem34_timelikeThird :
    ∃ (α : ℝ) (g h : ℝ → ℝ) (I : Set ℝ) (u₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ u₀ ∈ I ∧ 0 < α ∧
      ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, 0 < mannheimWeight g h t) ∧
      (let c := parametricMannheimCurve α g h u₀
       let cUnit := unitSpeedReparam c I u₀
       let L := arcLengthMap c u₀ '' I
       IsSpecialSpacelikeFrenetCurveOn .timelikeThird cUnit
         (frenetFrame cUnit) (frenetK1 cUnit) (frenetK2 cUnit) (frenetK3 cUnit) L ∧
       (∀ s ∈ L, frenetK1 cUnit s ≠ α * (frenetK1 cUnit s ^ 2 + frenetK2 cUnit s ^ 2))) := by
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 10) := by simp [Metric.mem_ball]
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 2 * u + u ^ 2) (Metric.ball 0 (1 / 10)) :=
    ((contDiff_const.mul contDiff_id).add (contDiff_id.pow 2)).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) (Metric.ball 0 (1 / 10)) := contDiffOn_const
  let c := parametricMannheimCurve 1 (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) 0
  let cUnit := unitSpeedReparam c (Metric.ball 0 (1 / 10)) 0
  let L := arcLengthMap c 0 '' Metric.ball 0 (1 / 10)
  have hc_cd := contDiffOn_parametricMannheimCurve 1 Metric.isOpen_ball (convex_ball 0 (1 / 10))
    hu₀ hg hh (fun t ht ↦ (case2_domain_signs ht).1)
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve Metric.isOpen_ball
    (convex_ball 0 (1 / 10)) hu₀ one_ne_zero hg hh (fun t ht ↦ (case2_domain_signs ht).1)
  have hL_open := isOpen_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 10))
    hu₀ hc_cd hc_sp
  have hF : IsSpecialSpacelikeFrenetCurveOn .timelikeThird cUnit
      (frenetFrame cUnit) (frenetK1 cUnit) (frenetK2 cUnit) (frenetK3 cUnit) L := by
    refine isSpecialSpacelikeFrenetCurveOn_frenetFrame hL_open
      (contDiffOn_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 10)) hu₀ hc_cd hc_sp)
      (isUnitSpeedSpacelikeOn_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 10))
        hu₀ hc_cd hc_sp) ?_ ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only [cUnit, c]
      rw [minkowskiInner_deriv_frenetE1_unitSpeedReparam Metric.isOpen_ball
        (convex_ball 0 (1 / 10)) hu₀ one_ne_zero hg hh (fun t ht ↦ (case2_domain_signs ht).1) hu,
        frameSign_timelikeThird, singleTimelikeSign_def]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
      have hA_pos := mannheimQuadA_pos (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) u
      exact mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero
        (abs_ne_zero.mpr one_ne_zero) (case2_domain_signs hu).1.ne')
        (Real.sqrt_pos.mpr hA_pos).ne'))) (sq_pos_of_ne_zero (inv_ne_zero hA_pos.ne')))
        (case2_domain_signs hu).2.1
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only [cUnit, c]
      rw [minkowskiInner_frenetRem2_unitSpeedReparam Metric.isOpen_ball
        (convex_ball 0 (1 / 10)) hu₀ one_ne_zero hg hh (fun t ht ↦ (case2_domain_signs ht).1) hu,
        frameSign_timelikeThird, singleTimelikeSign_def]
      simp only [Fin.isValue, ↓reduceIte, neg_one_mul]
      have hQ_pos := (case2_domain_signs hu).2.1
      have hN_pos := (case2_domain_signs hu).2.2
      rw [abs_of_pos hQ_pos]
      have hpos : 0 < (|(1 : ℝ)| *
            mannheimWeight (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) u)⁻¹ ^ 2 *
          (mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) u)⁻¹ *
          (mannheimQuadQ (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) u)⁻¹ *
          mannheimQuadN (fun u : ℝ ↦ 2 * u + u ^ 2) (fun _ ↦ 1) u :=
        mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero
          (abs_ne_zero.mpr one_ne_zero) (case2_domain_signs hu).1.ne')))
          (inv_pos.mpr hQ_pos)) (inv_pos.mpr hQ_pos)) hN_pos
      linarith
    · rintro _ ⟨u, hu, rfl⟩
      refine frenetK3_unitSpeedReparam_parametricMannheimCurve_ne_zero Metric.isOpen_ball
        (convex_ball 0 (1 / 10)) hu₀ one_ne_zero hg hh (fun t ht ↦ (case2_domain_signs ht).1)
        (fun t ht ↦ (case2_domain_signs ht).2.2.ne') hu ?_
      rw [det_case2_dir u]
      have hu' := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
      linarith
  refine ⟨1, fun u ↦ 2 * u + u ^ 2, fun _ ↦ 1, Metric.ball 0 (1 / 10), 0,
    Metric.isOpen_ball, convex_ball 0 (1 / 10), hu₀, one_pos, hg, hh,
    fun t ht ↦ (case2_domain_signs ht).1, hF, fun s hs ↦ ?_⟩
  have habs := curvature_abs_relation_parametricMannheimCurve_timelikeThird
    Metric.isOpen_ball (convex_ball 0 (1 / 10)) hu₀ one_ne_zero hg hh
    (fun t ht ↦ (case2_domain_signs ht).1) hF s hs
  rw [abs_one, one_mul] at habs
  have hk1 := hF.k₁_pos hs
  have hk2 := hF.k₂_pos hs
  have hlt : |frenetK1 cUnit s ^ 2 - frenetK2 cUnit s ^ 2| <
      frenetK1 cUnit s ^ 2 + frenetK2 cUnit s ^ 2 := by
    rw [abs_lt]; constructor <;> nlinarith [sq_pos_of_pos hk1, sq_pos_of_pos hk2]
  linarith

/-- **Remark 3.1 line 659 `μ₂ μ₃` typographical recall note**: for any Case 3 (`.timelikeSecond`)
special spacelike Frenet curve satisfying Eq. (3.2) `k₁(s) = -α (μ₁ k₁(s)² + μ₂ k₂(s)²)`, the
Remark 3.1 formula `-α (μ₁ k₁(s)² + μ₂ μ₃ k₂(s)²)` differs from `k₁(s)` at every `s ∈ L`. -/
theorem ne_remark31_formula_of_timelikeSecond
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ} {α : ℝ}
    (hC : IsSpecialSpacelikeFrenetCurveOn .timelikeSecond c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign .timelikeSecond 0 * k₁ s ^ 2 +
      muSign .timelikeSecond 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    k₁ s ≠ -α * (muSign .timelikeSecond 0 * k₁ s ^ 2 +
      muSign .timelikeSecond 1 * muSign .timelikeSecond 2 * k₂ s ^ 2) := by
  have hα : α ≠ 0 := offset_ne_zero_of_curvature_relation hs hC hk
  have h1 := hk s hs
  simp only [muSign_timelikeSecond_zero, muSign_timelikeSecond_one,
    muSign_timelikeSecond_two] at h1 ⊢
  intro h2
  have hzero : α * k₂ s ^ 2 = 0 := by linarith
  exact (mul_ne_zero hα (sq_pos_of_pos (hC.k₂_pos hs)).ne') hzero

private noncomputable def case3Helix (s : ℝ) : Fin 4 → ℝ
  | 0 => (36 / 125 : ℝ) * Real.cosh ((25 / 12 : ℝ) * s)
  | 1 => (36 / 125 : ℝ) * Real.sinh ((25 / 12 : ℝ) * s)
  | 2 => (64 / 75 : ℝ) * Real.cos ((15 / 16 : ℝ) * s)
  | 3 => (64 / 75 : ℝ) * Real.sin ((15 / 16 : ℝ) * s)

private noncomputable def case3HelixFrame (s : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => (3 / 5 : ℝ) * Real.sinh ((25 / 12 : ℝ) * s)
  | 0, 1 => (3 / 5 : ℝ) * Real.cosh ((25 / 12 : ℝ) * s)
  | 0, 2 => -(4 / 5 : ℝ) * Real.sin ((15 / 16 : ℝ) * s)
  | 0, 3 => (4 / 5 : ℝ) * Real.cos ((15 / 16 : ℝ) * s)
  | 1, 0 => (5 / 4 : ℝ) * Real.cosh ((25 / 12 : ℝ) * s)
  | 1, 1 => (5 / 4 : ℝ) * Real.sinh ((25 / 12 : ℝ) * s)
  | 1, 2 => -(3 / 4 : ℝ) * Real.cos ((15 / 16 : ℝ) * s)
  | 1, 3 => -(3 / 4 : ℝ) * Real.sin ((15 / 16 : ℝ) * s)
  | 2, 0 => (4 / 5 : ℝ) * Real.sinh ((25 / 12 : ℝ) * s)
  | 2, 1 => (4 / 5 : ℝ) * Real.cosh ((25 / 12 : ℝ) * s)
  | 2, 2 => (3 / 5 : ℝ) * Real.sin ((15 / 16 : ℝ) * s)
  | 2, 3 => -(3 / 5 : ℝ) * Real.cos ((15 / 16 : ℝ) * s)
  | 3, 0 => (3 / 4 : ℝ) * Real.cosh ((25 / 12 : ℝ) * s)
  | 3, 1 => (3 / 4 : ℝ) * Real.sinh ((25 / 12 : ℝ) * s)
  | 3, 2 => -(5 / 4 : ℝ) * Real.cos ((15 / 16 : ℝ) * s)
  | 3, 3 => -(5 / 4 : ℝ) * Real.sin ((15 / 16 : ℝ) * s)

private lemma hasDerivAt_cosh_lin' (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cosh (b * t)) (a * b * Real.sinh (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).cosh).const_mul a using 1; ring

private lemma hasDerivAt_sinh_lin' (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sinh (b * t)) (a * b * Real.cosh (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).sinh).const_mul a using 1; ring

private lemma hasDerivAt_cos_lin' (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cos (b * t)) (-(a * b) * Real.sin (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).cos).const_mul a using 1; ring

private lemma hasDerivAt_sin_lin' (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sin (b * t)) (a * b * Real.cos (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).sin).const_mul a using 1; ring

/-- **Concrete global Case 3 witness refuting the Remark 3.1 `μ₂ μ₃` formula** (`main.tex` line
659): there exist an explicit smooth Case 3 (`.timelikeSecond`) special spacelike Frenet curve on
`Set.univ` and constant `α = -36864 / 268225` satisfying Eq. (3.2) everywhere on `ℝ`, yet failing
`k₁(s) = -α (μ₁ k₁(s)² + μ₂ μ₃ k₂(s)²)` at every `s : ℝ`. -/
theorem counterexample_remark31_timelikeSecond :
    ∃ (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (α : ℝ),
      IsSpecialSpacelikeFrenetCurveOn .timelikeSecond c e k₁ k₂ k₃ Set.univ ∧
      (∀ s : ℝ, k₁ s = -α * (muSign .timelikeSecond 0 * k₁ s ^ 2 +
        muSign .timelikeSecond 1 * k₂ s ^ 2)) ∧
      (∀ s : ℝ, k₁ s ≠ -α * (muSign .timelikeSecond 0 * k₁ s ^ 2 +
        muSign .timelikeSecond 1 * muSign .timelikeSecond 2 * k₂ s ^ 2)) := by
  have hC : IsSpecialSpacelikeFrenetCurveOn .timelikeSecond case3Helix case3HelixFrame
      (fun _ ↦ 1) (fun _ ↦ 481 / 192) (fun _ ↦ -125 / 64) Set.univ := by
    refine ⟨contDiffOn_pi.mpr fun j ↦ by fin_cases j <;> dsimp only [case3Helix] <;> fun_prop,
      fun i ↦ contDiffOn_pi.mpr fun j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only [case3HelixFrame] <;> fun_prop,
      contDiffOn_const, contDiffOn_const, contDiffOn_const,
      fun s _ ↦ ⟨isCausalSignVec_frameSign .timelikeSecond, fun u v ↦ ?_⟩,
      fun s _ ↦ ?_, fun _ _ ↦ by norm_num,
      fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
    · have hch := Real.cosh_sq_sub_sinh_sq ((25 / 12 : ℝ) * s)
      have hcs := Real.sin_sq_add_cos_sq ((15 / 16 : ℝ) * s)
      rw [← minkowskiInner_def, minkowskiInner_apply]
      match u, v with
      | 0, 0 =>
        dsimp only [case3HelixFrame]
        change _ = (1 : ℝ)
        linear_combination (9 / 25 : ℝ) * hch + (16 / 25 : ℝ) * hcs
      | 0, 2 | 2, 0 =>
        dsimp only [case3HelixFrame]
        change _ = (0 : ℝ)
        linear_combination (12 / 25 : ℝ) * hch - (12 / 25 : ℝ) * hcs
      | 1, 1 =>
        dsimp only [case3HelixFrame]
        change _ = (-1 : ℝ)
        linear_combination -(25 / 16 : ℝ) * hch + (9 / 16 : ℝ) * hcs
      | 1, 3 | 3, 1 =>
        dsimp only [case3HelixFrame]
        change _ = (0 : ℝ)
        linear_combination -(15 / 16 : ℝ) * hch + (15 / 16 : ℝ) * hcs
      | 2, 2 =>
        dsimp only [case3HelixFrame]
        change _ = (1 : ℝ)
        linear_combination (16 / 25 : ℝ) * hch + (9 / 25 : ℝ) * hcs
      | 3, 3 =>
        dsimp only [case3HelixFrame]
        change _ = (1 : ℝ)
        linear_combination -(9 / 16 : ℝ) * hch + (25 / 16 : ℝ) * hcs
      | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 2 =>
        dsimp only [case3HelixFrame]
        change _ = (0 : ℝ)
        ring
    · have hch := Real.cosh_sq_sub_sinh_sq ((25 / 12 : ℝ) * s)
      have hcs := Real.sin_sq_add_cos_sq ((15 / 16 : ℝ) * s)
      let B := case3HelixFrame s
      have hB_eq : Matrix.of B = Matrix.of ![B 0, B 1, B 2, B 3] := by
        ext i j; fin_cases i <;> rfl
      change (Matrix.of B).det = 1
      rw [hB_eq]; change Matrix.det ![B 0, B 1, B 2, B 3] = 1
      rw [det_fin4_expand]
      dsimp only [B, case3HelixFrame]
      linear_combination hch * (Real.sin ((15 / 16 : ℝ) * s) ^ 2 +
        Real.cos ((15 / 16 : ℝ) * s) ^ 2) + hcs
    · refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> dsimp only [case3Helix, case3HelixFrame]
      · convert hasDerivAt_cosh_lin' (36 / 125) (25 / 12) s using 1; ring
      · convert hasDerivAt_sinh_lin' (36 / 125) (25 / 12) s using 1; ring
      · convert hasDerivAt_cos_lin' (64 / 75) (15 / 16) s using 1; ring
      · convert hasDerivAt_sin_lin' (64 / 75) (15 / 16) s using 1; ring
    · refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> dsimp only [case3HelixFrame, Pi.smul_apply]
      · convert hasDerivAt_sinh_lin' (3 / 5) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cosh_lin' (3 / 5) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sin_lin' (-(4 / 5)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cos_lin' (4 / 5) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
    · refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> dsimp only [case3HelixFrame, Pi.add_apply, Pi.smul_apply] <;>
        rw [muSign_timelikeSecond_zero]
      · convert hasDerivAt_cosh_lin' (5 / 4) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sinh_lin' (5 / 4) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cos_lin' (-(3 / 4)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sin_lin' (-(3 / 4)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
    · refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> dsimp only [case3HelixFrame, Pi.add_apply, Pi.smul_apply] <;>
        rw [muSign_timelikeSecond_one]
      · convert hasDerivAt_sinh_lin' (4 / 5) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cosh_lin' (4 / 5) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sin_lin' (3 / 5) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cos_lin' (-(3 / 5)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
    · refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> dsimp only [case3HelixFrame, Pi.smul_apply] <;>
        rw [muSign_timelikeSecond_two]
      · convert hasDerivAt_cosh_lin' (3 / 4) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sinh_lin' (3 / 4) (25 / 12) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_cos_lin' (-(5 / 4)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
      · convert hasDerivAt_sin_lin' (-(5 / 4)) (15 / 16) s using 1; simp only [smul_eq_mul]; ring
  have hk : ∀ s ∈ (Set.univ : Set ℝ),
      (1 : ℝ) = -(-(36864 / 268225 : ℝ)) * (muSign .timelikeSecond 0 * (1 : ℝ) ^ 2 +
        muSign .timelikeSecond 1 * (481 / 192 : ℝ) ^ 2) := fun _ _ ↦ by
    rw [muSign_timelikeSecond_zero, muSign_timelikeSecond_one]; norm_num
  exact ⟨case3Helix, case3HelixFrame, fun _ ↦ 1, fun _ ↦ 481 / 192, fun _ ↦ -125 / 64,
    -(36864 / 268225 : ℝ), hC, fun s ↦ hk s (Set.mem_univ s),
    fun s ↦ ne_remark31_formula_of_timelikeSecond (s := s) hC hk (Set.mem_univ s)⟩

end SourceErrataCounterexamples

end Papers.arxiv_1006_4470
