module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Fatemeh Ahangari, Saeed
   Dodangeh, "Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation",
   arXiv:1007.1212, https://arxiv.org/abs/1007.1212. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1007_1212.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Non-Classical Symmetries and Group-Invariant Reductions of the BBM Equation

This module formalizes Section 4.1 ("Non-classical symmetries of the BBM equation") of
Nadjafikhah, Ahangari, and Dodangeh in Lean with standard Lean axioms, establishing the governing
prolongation equation, analyzing both branches (`η = 1` and `η = 0`) of the invariant surface
condition, and proving exact counterexamples and sharp repairs for the paper's determining-system,
ODE-reduction, and rational-solution claims.

## Main declarations

* `Papers.arxiv_1007_1212.prolongBBM_eq_zero_iff`,
  `Papers.arxiv_1007_1212.IsNonclassicalBBMSymmetryOn`: equivalence between vanishing of the
  third-order BBM prolongation and governing equation (4.6), and the conditional symmetry predicate.
* `Papers.arxiv_1007_1212.bbmSigma1`, `Papers.arxiv_1007_1212.bbmSigma2`,
  `Papers.arxiv_1007_1212.bbmSigma3`, `Papers.arxiv_1007_1212.prolongBBM_const_generator`:
  the three constant-coefficient generators of eq. (4.7) and vanishing of their BBM prolongations.
* `Papers.arxiv_1007_1212.bbmScalingEtaOne`,
  `Papers.arxiv_1007_1212.isNonclassicalBBMSymmetryOn_bbmScalingEtaOne`: the scaling generator
  `∂_t - ((u + 1)/t) ∂_u` with `η = 1` and `φ ≠ 0` that is a genuine non-classical symmetry of BBM
  on `{p | p.2 ≠ 0}`, refuting the paper's claim that `ξ = c₁, φ = 0` exhausts `η = 1`.
* `Papers.arxiv_1007_1212.isBBMSolution_sub_travelingWave_iff`,
  `Papers.arxiv_1007_1212.bbmSigma1FalseProfile_not_isBBMSolution`,
  `Papers.arxiv_1007_1212.bbmSolitonSubTravel_isBBMSolution`,
  `Papers.arxiv_1007_1212.isBBMSolution_timeOnly_iff`,
  `Papers.arxiv_1007_1212.isBBMSolution_spaceOnly_iff`,
  `Papers.arxiv_1007_1212.bbmSigma3FalseProfile_not_isBBMSolution`: group-invariant reductions,
  counterexamples, and sharp repairs for items 1), 2), and 3) of Case I (`η = 1`).
* `Papers.arxiv_1007_1212.not_isBBMSolutionOn_caseTwo_paperFormula`,
  `Papers.arxiv_1007_1212.bbmResidual_caseTwo_sharpAnsatz`,
  `Papers.arxiv_1007_1212.bbmLinearShiftSolution_isBBMSolutionOn`: counterexample to the paper's
  `η = 0` formula `u(x, t) = x/(c - 2t) + F(t)` and the sharp rational family `(x + k)/(t + c) - 1`.

## Source correspondence

* Section 4.1, eqs. (4.4)–(4.6) (`Ma-0901.tex:204–238`): `prolongBBM_eq_zero_iff`,
  `IsNonclassicalBBMSymmetryOn`.
* Section 4.1, Case I (`η = 1`), Proposition & eq. (4.7) (`Ma-0901.tex:248–261`) and items
  1)–3) (`Ma-0901.tex:266–275`): `bbmSigma1`, `bbmSigma2`, `bbmSigma3`,
  `isNonclassicalBBMSymmetryOn_bbmSigma1`, `isNonclassicalBBMSymmetryOn_bbmSigma2`,
  `isNonclassicalBBMSymmetryOn_bbmSigma3`, `bbmScalingEtaOne`,
  `isNonclassicalBBMSymmetryOn_bbmScalingEtaOne`, `isBBMSolution_sub_travelingWave_iff`,
  `isBBMSolution_timeOnly_iff`, `isBBMSolution_spaceOnly_iff`.
* Section 4.1, Case II (`η = 0`, `ξ = 1`, `Ma-0901.tex:276–289`):
  `not_isBBMSolutionOn_caseTwo_paperFormula`, `bbmResidual_caseTwo_sharpAnsatz`,
  `bbmLinearShiftSolution_isBBMSolutionOn`.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_1007_1212

/-! ### Private definitional equations for imported operators -/

private theorem bbmResidual_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bbmResidual u p = partialT u p + partialX u p + u p * partialX u p - partialXXT u p := rfl

private theorem satisfiesInvariantSurfaceOn_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) :
    SatisfiesInvariantSurfaceOn X u Ω =
      ∀ p ∈ Ω, X.η (p.1, p.2, u p) * partialT u p + X.ξ (p.1, p.2, u p) * partialX u p -
        X.φ (p.1, p.2, u p) = 0 := rfl

private theorem prolongX_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongX X u p =
      partialX (fun q ↦ X.φ (q.1, q.2, u q)) p -
        partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
        partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p := rfl

private theorem prolongT_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongT X u p =
      partialT (fun q ↦ X.φ (q.1, q.2, u q)) p -
        partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
        partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p := rfl

private theorem prolongXX_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongXX X u p =
      partialX (prolongX X u) p -
        partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXX u p -
        partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialXT u p := rfl

private theorem prolongXXT_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongXXT X u p =
      partialT (prolongXX X u) p -
        partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXXX u p -
        partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialXXT u p := rfl

private theorem prolongBBM_eq (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM X u p =
      prolongT X u p + prolongX X u p + X.φ (p.1, p.2, u p) * partialX u p +
        u p * prolongX X u p - prolongXXT X u p := rfl

private theorem sechSq_eq (r : ℝ) : sechSq r = 1 / Real.cosh r ^ 2 := rfl

/-! ### Governing prolongation equation (4.6) and non-classical symmetries -/

/-- Equivalence between vanishing of the third-order BBM prolongation `prolongBBM X u p` and the
governing equation (4.6): `φ^t = φ^{xxt} - (u + 1) φ^x - φ u_x`. -/
theorem prolongBBM_eq_zero_iff (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM X u p = 0 ↔
      prolongT X u p =
        prolongXXT X u p - (u p + 1) * prolongX X u p -
          X.φ (p.1, p.2, u p) * partialX u p := by
  rw [prolongBBM_eq]
  constructor <;> intro h <;> linarith

/-- A point vector field `X` is a non-classical (conditional) symmetry of the BBM equation on
`Ω ⊆ ℝ × ℝ` if the third-order BBM prolongation `prolongBBM X u` vanishes on `Ω` for every `C³`
BBM solution `u` on `Ω` satisfying the invariant surface condition `η u_t + ξ u_x - φ = 0` on `Ω`.
-/
@[expose] def IsNonclassicalBBMSymmetryOn (X : PointVectorField) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ u : ℝ × ℝ → ℝ, ContDiffOn ℝ 3 u Ω → IsBBMSolutionOn u Ω →
    SatisfiesInvariantSurfaceOn X u Ω → ∀ p ∈ Ω, prolongBBM X u p = 0

/-- Definitional unfolding of `IsNonclassicalBBMSymmetryOn`. -/
theorem isNonclassicalBBMSymmetryOn_def (X : PointVectorField) (Ω : Set (ℝ × ℝ)) :
    IsNonclassicalBBMSymmetryOn X Ω ↔
      ∀ u : ℝ × ℝ → ℝ, ContDiffOn ℝ 3 u Ω → IsBBMSolutionOn u Ω →
        SatisfiesInvariantSurfaceOn X u Ω → ∀ p ∈ Ω, prolongBBM X u p = 0 :=
  Iff.rfl

/-! ### Case I (`η = 1`): constant-coefficient generators (eq. 4.7) -/

/-- Generator `X₁ = ∂_x + ∂_t` corresponding to the characteristic `σ₁ = u_x + u_t` in eq. (4.7).
-/
@[expose] def bbmSigma1 : PointVectorField where
  ξ := fun _ ↦ 1
  η := fun _ ↦ 1
  φ := fun _ ↦ 0

/-- Generator `X₂ = ∂_x` corresponding to the characteristic `σ₂ = u_x` in eq. (4.7). -/
@[expose] def bbmSigma2 : PointVectorField where
  ξ := fun _ ↦ 1
  η := fun _ ↦ 0
  φ := fun _ ↦ 0

/-- Generator `X₃ = ∂_t` corresponding to the characteristic `σ₃ = u_t` in eq. (4.7). -/
@[expose] def bbmSigma3 : PointVectorField where
  ξ := fun _ ↦ 0
  η := fun _ ↦ 1
  φ := fun _ ↦ 0

@[simp] theorem bbmSigma1_ξ (z : ℝ × ℝ × ℝ) : bbmSigma1.ξ z = 1 := rfl
@[simp] theorem bbmSigma1_η (z : ℝ × ℝ × ℝ) : bbmSigma1.η z = 1 := rfl
@[simp] theorem bbmSigma1_φ (z : ℝ × ℝ × ℝ) : bbmSigma1.φ z = 0 := rfl

@[simp] theorem bbmSigma2_ξ (z : ℝ × ℝ × ℝ) : bbmSigma2.ξ z = 1 := rfl
@[simp] theorem bbmSigma2_η (z : ℝ × ℝ × ℝ) : bbmSigma2.η z = 0 := rfl
@[simp] theorem bbmSigma2_φ (z : ℝ × ℝ × ℝ) : bbmSigma2.φ z = 0 := rfl

@[simp] theorem bbmSigma3_ξ (z : ℝ × ℝ × ℝ) : bbmSigma3.ξ z = 0 := rfl
@[simp] theorem bbmSigma3_η (z : ℝ × ℝ × ℝ) : bbmSigma3.η z = 1 := rfl
@[simp] theorem bbmSigma3_φ (z : ℝ × ℝ × ℝ) : bbmSigma3.φ z = 0 := rfl

/-- `bbmSigma1` is the componentwise sum `X₁ = X₂ + X₃` of `bbmSigma2` and `bbmSigma3`. -/
theorem bbmSigma1_eq_sum :
    (∀ z, bbmSigma1.ξ z = bbmSigma2.ξ z + bbmSigma3.ξ z) ∧
      (∀ z, bbmSigma1.η z = bbmSigma2.η z + bbmSigma3.η z) ∧
      (∀ z, bbmSigma1.φ z = 0) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ rfl⟩

/-- Any constant-coefficient generator `X = c₁ ∂_x + c₂ ∂_t` (`φ = 0`) has identically vanishing
third-order BBM prolongation `prolongBBM X u p = 0`. -/
theorem prolongBBM_const_generator (c₁ c₂ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM { ξ := fun _ ↦ c₁, η := fun _ ↦ c₂, φ := fun _ ↦ 0 } u p = 0 := by
  let X : PointVectorField := { ξ := fun _ ↦ c₁, η := fun _ ↦ c₂, φ := fun _ ↦ 0 }
  have hX : ∀ q, prolongX X u q = 0 := fun q ↦ by
    rw [prolongX_eq]
    dsimp only [X]
    simp
  have hT : prolongT X u p = 0 := by
    rw [prolongT_eq]
    dsimp only [X]
    simp
  have hXX : ∀ q, prolongXX X u q = 0 := fun q ↦ by
    rw [prolongXX_eq, funext hX]
    dsimp only [X]
    simp
  have hXXT : prolongXXT X u p = 0 := by
    rw [prolongXXT_eq, funext hXX]
    dsimp only [X]
    simp
  rw [prolongBBM_eq, hT, hX p, hXXT]
  dsimp only [X]
  simp

/-- Any constant-`ξ`, `η = 1`, `φ = 0` generator has identically vanishing BBM prolongation. -/
theorem prolongBBM_constXi_etaOne (c₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM { ξ := fun _ ↦ c₁, η := fun _ ↦ 1, φ := fun _ ↦ 0 } u p = 0 :=
  prolongBBM_const_generator c₁ 1 u p

/-- `prolongBBM bbmSigma1 u p = 0` identically for all `u` and `p`. -/
@[simp]
theorem prolongBBM_bbmSigma1 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM bbmSigma1 u p = 0 :=
  prolongBBM_const_generator 1 1 u p

/-- `prolongBBM bbmSigma2 u p = 0` identically for all `u` and `p`. -/
@[simp]
theorem prolongBBM_bbmSigma2 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM bbmSigma2 u p = 0 :=
  prolongBBM_const_generator 1 0 u p

/-- `prolongBBM bbmSigma3 u p = 0` identically for all `u` and `p`. -/
@[simp]
theorem prolongBBM_bbmSigma3 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolongBBM bbmSigma3 u p = 0 :=
  prolongBBM_const_generator 0 1 u p

/-- `bbmSigma1` is a non-classical symmetry of the BBM equation on every domain `Ω`. -/
theorem isNonclassicalBBMSymmetryOn_bbmSigma1 (Ω : Set (ℝ × ℝ)) :
    IsNonclassicalBBMSymmetryOn bbmSigma1 Ω :=
  fun _ _ _ _ p _ ↦ prolongBBM_bbmSigma1 _ p

/-- `bbmSigma2` is a non-classical symmetry of the BBM equation on every domain `Ω`. -/
theorem isNonclassicalBBMSymmetryOn_bbmSigma2 (Ω : Set (ℝ × ℝ)) :
    IsNonclassicalBBMSymmetryOn bbmSigma2 Ω :=
  fun _ _ _ _ p _ ↦ prolongBBM_bbmSigma2 _ p

/-- `bbmSigma3` is a non-classical symmetry of the BBM equation on every domain `Ω`. -/
theorem isNonclassicalBBMSymmetryOn_bbmSigma3 (Ω : Set (ℝ × ℝ)) :
    IsNonclassicalBBMSymmetryOn bbmSigma3 Ω :=
  fun _ _ _ _ p _ ↦ prolongBBM_bbmSigma3 _ p

/-! ### Case I (`η = 1`): counterexample to the completeness claim `ξ = c₁, φ = 0` -/

/-- Scaling generator `X_scale = ∂_t - ((u + 1)/t) ∂_u` normalized to `η = 1` away from `t = 0`.
This generator has `η = 1` and `φ ≠ 0`, yet satisfies the non-classical symmetry condition on
`{p : ℝ × ℝ | p.2 ≠ 0}`, refuting the paper's claim that `ξ = c₁, φ = 0` exhausts `η = 1`. -/
@[expose] def bbmScalingEtaOne : PointVectorField where
  ξ := fun _ ↦ 0
  η := fun _ ↦ 1
  φ := fun z ↦ -(z.2.2 + 1) / z.2.1

@[simp] theorem bbmScalingEtaOne_ξ (z : ℝ × ℝ × ℝ) : bbmScalingEtaOne.ξ z = 0 := rfl
@[simp] theorem bbmScalingEtaOne_η (z : ℝ × ℝ × ℝ) : bbmScalingEtaOne.η z = 1 := rfl
@[simp] theorem bbmScalingEtaOne_φ (z : ℝ × ℝ × ℝ) :
    bbmScalingEtaOne.φ z = -(z.2.2 + 1) / z.2.1 := rfl

/-- `bbmScalingEtaOne` has `φ ≠ 0` (e.g. at `(0, 1, 0)` where `φ = -1`), so it does not belong to
the family `ξ = c₁, φ = 0`. -/
theorem bbmScalingEtaOne_phi_ne_zero :
    ∃ z : ℝ × ℝ × ℝ, z.2.1 ≠ 0 ∧ bbmScalingEtaOne.φ z ≠ 0 :=
  ⟨(0, 1, 0), one_ne_zero, by norm_num⟩

private theorem hasDerivAt_neg_add_one_div_const {f : ℝ → ℝ} {x d c : ℝ}
    (hf : HasDerivAt f d x) :
    HasDerivAt (fun y ↦ -(f y + 1) / c) (-d / c) x := by
  convert ((hf.add_const (1 : ℝ)).neg).div_const c using 1

private theorem bbmScalingEtaOne_prolongX {u : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, q.2)) q.1) :
    prolongX bbmScalingEtaOne u q = -partialX u q / q.2 := by
  rw [prolongX_eq]
  simp only [bbmScalingEtaOne_ξ, bbmScalingEtaOne_η, bbmScalingEtaOne_φ,
    partialX_const, zero_mul, sub_zero]
  have hd := hasDerivAt_neg_add_one_div_const (c := q.2) hu.hasDerivAt
  rw [partialX_def]
  exact hd.deriv

private theorem bbmScalingEtaOne_prolongT {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2) :
    prolongT bbmScalingEtaOne u p =
      -partialT u p / p.2 + (u p + 1) / p.2 ^ 2 := by
  rw [prolongT_eq]
  simp only [bbmScalingEtaOne_ξ, bbmScalingEtaOne_η, bbmScalingEtaOne_φ,
    partialT_const, zero_mul, sub_zero]
  have hnum : HasDerivAt (fun t ↦ -(u (p.1, t) + 1)) (-partialT u p) p.2 := by
    rw [partialT_def]
    convert (hu.hasDerivAt.add_const (1 : ℝ)).neg using 1
  have hq : HasDerivAt (fun t ↦ -(u (p.1, t) + 1) / t)
      ((-partialT u p * p.2 - -(u p + 1) * 1) / p.2 ^ 2) p.2 :=
    hnum.div (hasDerivAt_id p.2) hp
  rw [partialT_def, hq.deriv]
  field_simp [hp]
  ring

private theorem bbmScalingEtaOne_prolongXX {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    prolongXX bbmScalingEtaOne u p = -partialXX u p / p.2 := by
  rw [prolongXX_eq]
  simp only [bbmScalingEtaOne_ξ, bbmScalingEtaOne_η, partialX_const, zero_mul, sub_zero]
  have hev : prolongX bbmScalingEtaOne u =ᶠ[𝓝 p] fun q ↦ -partialX u q / q.2 := by
    filter_upwards [(hu.of_le one_le_two).eventually (by simp)] with q hq
    exact bbmScalingEtaOne_prolongX
      (differentiableAt_fst_slice (hq.differentiableAt one_ne_zero))
  rw [partialX_congr_nhds hev]
  have hux : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2)) p.1 :=
    differentiableAt_fst_slice ((partialX_contDiffAt hu).differentiableAt one_ne_zero)
  have hd : HasDerivAt (fun x ↦ -partialX u (x, p.2) / p.2)
      (-partialX (partialX u) p / p.2) p.1 := by
    rw [partialX_def]
    exact hux.hasDerivAt.neg.div_const p.2
  rw [partialX_def, hd.deriv, ← partialXX_apply]

private theorem bbmScalingEtaOne_prolongXXT {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hu : ContDiffAt ℝ 3 u p) :
    prolongXXT bbmScalingEtaOne u p =
      partialXX u p / p.2 ^ 2 - partialXXT u p / p.2 := by
  rw [prolongXXT_eq]
  simp only [bbmScalingEtaOne_ξ, bbmScalingEtaOne_η, partialT_const, zero_mul, sub_zero]
  have hev : prolongXX bbmScalingEtaOne u =ᶠ[𝓝 p] fun q ↦ -partialXX u q / q.2 := by
    filter_upwards [(hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with q hq
    exact bbmScalingEtaOne_prolongXX hq
  rw [partialT_congr_nhds hev]
  have huxx : DifferentiableAt ℝ (fun t ↦ partialXX u (p.1, t)) p.2 :=
    differentiableAt_snd_slice
      ((partialX_contDiffAt (partialX_contDiffAt hu)).differentiableAt one_ne_zero)
  have hnum : HasDerivAt (fun t ↦ -partialXX u (p.1, t)) (-partialXXT u p) p.2 := by
    rw [partialXXT_apply, partialT_def]
    exact huxx.hasDerivAt.neg
  have hd : HasDerivAt (fun t ↦ -partialXX u (p.1, t) / t)
      ((-partialXXT u p * p.2 - -partialXX u p * 1) / p.2 ^ 2) p.2 :=
    hnum.div (hasDerivAt_id p.2) hp
  rw [partialT_def, hd.deriv]
  field_simp [hp]
  ring

/-- Exact algebraic decomposition of `prolongBBM bbmScalingEtaOne u p` for any `C³` function `u`
at `p = (x, t)` with `t ≠ 0`. -/
theorem prolongBBM_bbmScalingEtaOne_eq {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hu : ContDiffAt ℝ 3 u p) :
    prolongBBM bbmScalingEtaOne u p =
      -(1 / p.2) * bbmResidual u p +
        (1 / p.2 ^ 2) * (u p + 1 - partialXX u p - p.2 * (u p + 1) * partialX u p) := by
  have hux : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1 :=
    differentiableAt_fst_slice
      ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero)
  have hut : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2 :=
    differentiableAt_snd_slice
      ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero)
  rw [prolongBBM_eq, bbmResidual_eq, bbmScalingEtaOne_φ,
    bbmScalingEtaOne_prolongX hux, bbmScalingEtaOne_prolongT hp hut,
    bbmScalingEtaOne_prolongXXT hp hu]
  field_simp [hp]
  ring

/-- `bbmScalingEtaOne` is a genuine non-classical symmetry of the BBM equation on
`{p : ℝ × ℝ | p.2 ≠ 0}`, proving that `ξ = c₁, φ = 0` is not complete in Case I (`η = 1`). -/
theorem isNonclassicalBBMSymmetryOn_bbmScalingEtaOne :
    IsNonclassicalBBMSymmetryOn bbmScalingEtaOne {p : ℝ × ℝ | p.2 ≠ 0} := by
  intro u hu hsol hinv p hp
  have hopen : IsOpen {q : ℝ × ℝ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hup : ContDiffAt ℝ 3 u p := hu.contDiffAt (hopen.mem_nhds hp)
  have hres : bbmResidual u p = 0 := hsol.2.2 p hp
  have hut_ev : partialT u =ᶠ[𝓝 p] fun q ↦ -(u q + 1) / q.2 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    have hqinv := hinv q hq
    simp only [bbmScalingEtaOne_ξ, bbmScalingEtaOne_η, bbmScalingEtaOne_φ,
      one_mul, zero_mul, add_zero] at hqinv
    linarith
  have hut : partialT u p = -(u p + 1) / p.2 := hut_ev.self_of_nhds
  have huxt_ev : partialX (partialT u) =ᶠ[𝓝 p] fun q ↦ -partialX u q / q.2 := by
    have h1 : partialX (partialT u) =ᶠ[𝓝 p] partialX (fun q ↦ -(u q + 1) / q.2) :=
      partialX_eventuallyEq hut_ev
    filter_upwards [h1,
      (hup.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)] with q hq1 hq2
    rw [hq1]
    have hqx : DifferentiableAt ℝ (fun x ↦ u (x, q.2)) q.1 :=
      differentiableAt_fst_slice (hq2.differentiableAt one_ne_zero)
    have hd := hasDerivAt_neg_add_one_div_const (c := q.2) hqx.hasDerivAt
    rw [partialX_def]
    exact hd.deriv
  have hxxt : partialXXT u p = -partialXX u p / p.2 := by
    rw [partialXXT_eq_partialXX_partialT hup, partialXX_apply, partialX_congr_nhds huxt_ev]
    have hux : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2)) p.1 :=
      differentiableAt_fst_slice
        ((partialX_contDiffAt (hup.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).differentiableAt
          one_ne_zero)
    have hd : HasDerivAt (fun x ↦ -partialX u (x, p.2) / p.2)
        (-partialX (partialX u) p / p.2) p.1 := by
      rw [partialX_def]
      exact hux.hasDerivAt.neg.div_const p.2
    rw [partialX_def, hd.deriv, ← partialXX_apply]
  have hred : u p + 1 - partialXX u p - p.2 * (u p + 1) * partialX u p = 0 := by
    have h0 := hres
    rw [bbmResidual_eq, hut, hxxt] at h0
    have hc1 : p.2 * (-(u p + 1) / p.2) = -(u p + 1) := by
      calc p.2 * (-(u p + 1) / p.2) = -(u p + 1) * (p.2 / p.2) := by ring
        _ = -(u p + 1) := by rw [div_self hp, mul_one]
    have hc2 : p.2 * (-partialXX u p / p.2) = -partialXX u p := by
      calc p.2 * (-partialXX u p / p.2) = -partialXX u p * (p.2 / p.2) := by ring
        _ = -partialXX u p := by rw [div_self hp, mul_one]
    have hmul : p.2 * (-(u p + 1) / p.2 + partialX u p + u p * partialX u p -
        -partialXX u p / p.2) = 0 := by rw [h0, mul_zero]
    linarith
  rw [prolongBBM_bbmScalingEtaOne_eq hp hup, hres, hred]
  ring

/-! ### Hyperbolic inequalities and scaled `sech²(r / 2)` derivative helpers -/

private theorem two_lt_cosh_two : (2 : ℝ) < Real.cosh 2 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp one_ne_zero
    linarith
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have hadd : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      have := Real.exp_add 1 1
      norm_num at this
      exact this
    nlinarith
  have heneg : 0 < Real.exp (-2) := Real.exp_pos (-2)
  rw [Real.cosh_eq 2]
  linarith

private theorem three_mul_sechSq_two_lt_one : 3 * sechSq 2 < 1 := by
  rw [sechSq_eq]
  have hc := two_lt_cosh_two
  have hsq : (4 : ℝ) < Real.cosh 2 ^ 2 := by nlinarith
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

private theorem zero_lt_tanh_two : (0 : ℝ) < Real.tanh 2 := by
  rw [Real.tanh_eq_sinh_div_cosh 2]
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 2)

private theorem sechSq_half_contDiff :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun r : ℝ ↦ sechSq ((1 / 2 : ℝ) * r)) :=
  sechSq_contDiff.comp (contDiff_const.mul contDiff_id)

private theorem deriv_sechSq_half (r : ℝ) :
    deriv (fun y : ℝ ↦ sechSq ((1 / 2 : ℝ) * y)) r =
      (1 / 2 : ℝ) * deriv sechSq ((1 / 2 : ℝ) * r) :=
  deriv_comp_mul_left (sechSq_contDiff.differentiable (by simp)) (1 / 2 : ℝ) r

private theorem deriv2_sechSq_half (r : ℝ) :
    deriv (deriv (fun y : ℝ ↦ sechSq ((1 / 2 : ℝ) * y))) r =
      (1 / 4 : ℝ) * deriv (deriv sechSq) ((1 / 2 : ℝ) * r) := by
  have hfn : deriv (fun y : ℝ ↦ sechSq ((1 / 2 : ℝ) * y)) =
      fun y ↦ (1 / 2 : ℝ) * deriv sechSq ((1 / 2 : ℝ) * y) := funext deriv_sechSq_half
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv sechSq) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt sechSq_contDiff.contDiffAt
  rw [hfn, deriv_const_mul_field,
    deriv_comp_mul_left (hcd1.differentiable (by simp)) (1 / 2 : ℝ) r]
  ring

private theorem deriv3_sechSq_half (r : ℝ) :
    deriv (deriv (deriv (fun y : ℝ ↦ sechSq ((1 / 2 : ℝ) * y)))) r =
      (1 / 8 : ℝ) * deriv (deriv (deriv sechSq)) ((1 / 2 : ℝ) * r) := by
  have hfn : deriv (deriv (fun y : ℝ ↦ sechSq ((1 / 2 : ℝ) * y))) =
      fun y ↦ (1 / 4 : ℝ) * deriv (deriv sechSq) ((1 / 2 : ℝ) * y) := funext deriv2_sechSq_half
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv sechSq) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt sechSq_contDiff.contDiffAt
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv (deriv sechSq)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hcd1.contDiffAt
  rw [hfn, deriv_const_mul_field,
    deriv_comp_mul_left (hcd2.differentiable (by simp)) (1 / 2 : ℝ) r]
  ring

private theorem contDiff_aff_sechSq_half (a b : ℝ) :
    ContDiff ℝ 3 (fun r : ℝ ↦ a + b * sechSq ((1 / 2 : ℝ) * r)) :=
  contDiff_const.add (contDiff_const.mul (sechSq_half_contDiff.of_le le_top))

private theorem deriv_aff_sechSq_half (a b : ℝ) :
    deriv (fun r : ℝ ↦ a + b * sechSq ((1 / 2 : ℝ) * r)) =
      fun y ↦ b * deriv (fun z ↦ sechSq ((1 / 2 : ℝ) * z)) y := by
  ext y
  have h0 : HasDerivAt (fun z ↦ a + b * sechSq ((1 / 2 : ℝ) * z))
      (0 + b * deriv (fun z ↦ sechSq ((1 / 2 : ℝ) * z)) y) y :=
    (hasDerivAt_const y a).add
      (((sechSq_half_contDiff.differentiable (by simp) y).hasDerivAt).const_mul b)
  rw [h0.deriv, zero_add]

private theorem deriv3_aff_sechSq_half (a b r : ℝ) :
    deriv (deriv (deriv (fun y : ℝ ↦ a + b * sechSq ((1 / 2 : ℝ) * y)))) r =
      b * deriv (deriv (deriv (fun z ↦ sechSq ((1 / 2 : ℝ) * z)))) r := by
  have hd2 : deriv (deriv (fun y : ℝ ↦ a + b * sechSq ((1 / 2 : ℝ) * y))) =
      fun y ↦ b * deriv (deriv (fun z ↦ sechSq ((1 / 2 : ℝ) * z))) y := by
    ext y
    rw [deriv_aff_sechSq_half, deriv_const_mul_field]
  rw [hd2, deriv_const_mul_field]

private theorem sechSq_two_d3_neg :
    ((-8 + 24 * sechSq 2) * Real.tanh 2 * sechSq 2) < 0 := by
  have hsech_pos : 0 < sechSq 2 := by rw [sechSq_eq]; positivity
  have hsech_lt := three_mul_sechSq_two_lt_one
  have h1 : -8 + 24 * sechSq 2 < 0 := by linarith
  have h2 : (-8 + 24 * sechSq 2) * Real.tanh 2 < 0 := mul_neg_of_neg_of_pos h1 zero_lt_tanh_two
  exact mul_neg_of_neg_of_pos h2 hsech_pos

/-! ### Case I (`η = 1`), Item 1: `σ₁ = u_x + u_t = 0` (`u(x, t) = F(x - t)`) -/

/-- The invariant surface condition for `bbmSigma1` is `u_t + u_x = 0`. -/
theorem satisfiesInvariantSurfaceOn_bbmSigma1_iff (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SatisfiesInvariantSurfaceOn bbmSigma1 u Ω ↔ ∀ p ∈ Ω, partialT u p + partialX u p = 0 := by
  rw [satisfiesInvariantSurfaceOn_eq]
  simp

/-- Any differentiable traveling-wave profile `u(x, t) = F(x - t)` satisfies `u_t + u_x = 0`. -/
theorem satisfiesInvariantSurfaceOn_sub_travelingWave {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (Ω : Set (ℝ × ℝ)) :
    SatisfiesInvariantSurfaceOn bbmSigma1 (fun q ↦ F (q.1 - q.2)) Ω := by
  rw [satisfiesInvariantSurfaceOn_bbmSigma1_iff]
  intro p _
  have hEq : (fun q : ℝ × ℝ ↦ F (q.1 - q.2)) = fun q ↦ F (q.1 - 1 * q.2) := by
    ext q; simp
  rw [hEq, partialT_travelingWave 1 (hF _), partialX_travelingWave 1 (hF _)]
  ring

/-- Exact BBM residual of `u(x, t) = F(x - t)` for `C³` `F`:
`bbmResidual u (x, t) = F'''(x - t) + F(x - t) F'(x - t)` (repairing the paper's `F F' - F'''`).
-/
theorem bbmResidual_sub_travelingWave {F : ℝ → ℝ} {x t : ℝ} (hF : ContDiffAt ℝ 3 F (x - t)) :
    bbmResidual (fun q ↦ F (q.1 - q.2)) (x, t) =
      deriv (deriv (deriv F)) (x - t) + F (x - t) * deriv F (x - t) := by
  have hEq : (fun q : ℝ × ℝ ↦ F (q.1 - q.2)) = fun q ↦ F (q.1 - 1 * q.2) := by
    ext q; simp
  have hF' : ContDiffAt ℝ 3 F (x - 1 * t) := by simpa using hF
  have hdiff : DifferentiableAt ℝ F (x - 1 * t) :=
    (hF'.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero
  rw [bbmResidual_eq, hEq, partialT_travelingWave 1 hdiff, partialX_travelingWave 1 hdiff,
    partialXXT_travelingWave 1 hF']
  simp only [one_mul, neg_mul, sub_neg_eq_add]
  ring

/-- A `C³` profile `u(x, t) = F(x - t)` is a global BBM solution if and only if
`F'''(r) + F(r) F'(r) = 0` for all `r : ℝ`. -/
theorem isBBMSolution_sub_travelingWave_iff {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    IsBBMSolution (fun q ↦ F (q.1 - q.2)) ↔
      ∀ r : ℝ, deriv (deriv (deriv F)) r + F r * deriv F r = 0 := by
  constructor
  · intro hsol r
    have h0 := hsol.2 (r, 0)
    rw [bbmResidual_sub_travelingWave (by simpa using hF.contDiffAt), sub_zero] at h0
    exact h0
  · intro hode
    refine ⟨hF.comp (contDiff_fst.sub contDiff_snd), fun p ↦ ?_⟩
    rw [bbmResidual_sub_travelingWave hF.contDiffAt]
    exact hode (p.1 - p.2)

/-- Counterexample profile `F_paper(r) = 1 - 3 sech²(r / 2)` solving the paper's erroneous ODE
`F F' - F''' = 0` in Item 1. -/
@[expose] def bbmSigma1FalseProfile (r : ℝ) : ℝ :=
  1 - 3 * sechSq (r / 2)

/-- Exact solitary-wave profile `F_true(r) = -1 + 3 sech²(r / 2)` solving the true reduced ODE
`F''' + F F' = 0` in Item 1. -/
@[expose] def bbmSolitonSubTravelProfile (r : ℝ) : ℝ :=
  -1 + 3 * sechSq (r / 2)

@[simp] theorem bbmSigma1FalseProfile_apply (r : ℝ) :
    bbmSigma1FalseProfile r = 1 - 3 * sechSq (r / 2) := rfl

@[simp] theorem bbmSolitonSubTravelProfile_apply (r : ℝ) :
    bbmSolitonSubTravelProfile r = -1 + 3 * sechSq (r / 2) := rfl

private theorem bbmSigma1FalseProfile_eq :
    bbmSigma1FalseProfile = fun r ↦ 1 + (-3) * sechSq ((1 / 2 : ℝ) * r) := by
  ext r; simp only [bbmSigma1FalseProfile]; ring_nf

private theorem bbmSolitonSubTravelProfile_eq :
    bbmSolitonSubTravelProfile = fun r ↦ -1 + 3 * sechSq ((1 / 2 : ℝ) * r) := by
  ext r; simp only [bbmSolitonSubTravelProfile]; ring_nf

/-- `bbmSigma1FalseProfile` satisfies the paper's ODE `F(r) F'(r) - F'''(r) = 0` for all `r : ℝ`.
-/
theorem bbmSigma1FalseProfile_satisfies_paperODE (r : ℝ) :
    bbmSigma1FalseProfile r * deriv bbmSigma1FalseProfile r -
      deriv (deriv (deriv bbmSigma1FalseProfile)) r = 0 := by
  rw [bbmSigma1FalseProfile_eq, deriv3_aff_sechSq_half, deriv_aff_sechSq_half]
  dsimp only
  rw [deriv_sechSq_half, deriv3_sechSq_half, deriv_sechSq, deriv3_sechSq]
  ring

/-- Counterexample to Item 1 of Section 4.1: `u(x, t) = bbmSigma1FalseProfile (x - t)` satisfies
the paper's ODE `F F' - F''' = 0`, yet fails to be a BBM solution. -/
theorem bbmSigma1FalseProfile_not_isBBMSolution :
    ¬ IsBBMSolution (fun q ↦ bbmSigma1FalseProfile (q.1 - q.2)) := by
  intro hsol
  have hF : ContDiff ℝ 3 bbmSigma1FalseProfile := by
    rw [bbmSigma1FalseProfile_eq]
    exact contDiff_aff_sechSq_half 1 (-3)
  have hode := (isBBMSolution_sub_travelingWave_iff hF).mp hsol 4
  have hpaper := bbmSigma1FalseProfile_satisfies_paperODE 4
  have hprod : bbmSigma1FalseProfile 4 * deriv bbmSigma1FalseProfile 4 = 0 := by linarith
  have hd1 : deriv bbmSigma1FalseProfile 4 =
      -3 * ((1 / 2 : ℝ) * (-2 * Real.tanh 2 * sechSq 2)) := by
    rw [bbmSigma1FalseProfile_eq, deriv_aff_sechSq_half]
    dsimp only
    rw [deriv_sechSq_half, deriv_sechSq]
    norm_num
  have hsech_pos : 0 < sechSq 2 := by rw [sechSq_eq]; positivity
  have hsech_lt := three_mul_sechSq_two_lt_one
  have hf_ne : bbmSigma1FalseProfile 4 ≠ 0 := by
    rw [bbmSigma1FalseProfile_apply]
    norm_num
    linarith
  have hdf_ne : deriv bbmSigma1FalseProfile 4 ≠ 0 := by
    rw [hd1]
    have : 0 < Real.tanh 2 * sechSq 2 := mul_pos zero_lt_tanh_two hsech_pos
    linarith
  exact mul_ne_zero hf_ne hdf_ne hprod

/-- `bbmSolitonSubTravelProfile` satisfies the repaired ODE `F''' + F F' = 0` and produces a
genuine global BBM solution `u(x, t) = -1 + 3 sech²((x - t)/2)`. -/
theorem bbmSolitonSubTravel_isBBMSolution :
    IsBBMSolution (fun q ↦ bbmSolitonSubTravelProfile (q.1 - q.2)) := by
  have hF : ContDiff ℝ 3 bbmSolitonSubTravelProfile := by
    rw [bbmSolitonSubTravelProfile_eq]
    exact contDiff_aff_sechSq_half (-1) 3
  rw [isBBMSolution_sub_travelingWave_iff hF]
  intro r
  rw [bbmSolitonSubTravelProfile_eq, deriv3_aff_sechSq_half, deriv_aff_sechSq_half]
  dsimp only
  rw [deriv_sechSq_half, deriv3_sechSq_half, deriv_sechSq, deriv3_sechSq]
  ring

/-! ### Case I (`η = 1`), Item 2: `σ₂ = u_x = 0` (`u(x, t) = F(t)`) -/

/-- Exact BBM residual of a spatially constant profile `u(x, t) = F(t)`:
`bbmResidual (fun q ↦ F q.2) (x, t) = F'(t)`. -/
@[simp]
theorem bbmResidual_timeOnly (F : ℝ → ℝ) (x t : ℝ) :
    bbmResidual (fun q : ℝ × ℝ ↦ F q.2) (x, t) = deriv F t := by
  have hx : ∀ q : ℝ × ℝ, partialX (fun r : ℝ × ℝ ↦ F r.2) q = 0 := fun q ↦ by
    rw [partialX_def]
    exact deriv_const q.1 (F q.2)
  have hxxt : partialXXT (fun q : ℝ × ℝ ↦ F q.2) (x, t) = 0 := by
    have h0 : partialX (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext (partialX_const 0)
    rw [partialXXT_apply, partialXX_def, funext hx, h0, partialT_const]
  rw [bbmResidual_eq, hx (x, t), hxxt, partialT_mk]
  ring

/-- Sharp characterization of Item 2 (`σ₂ = u_x = 0`, `u(x, t) = F(t)`): `u` is a global BBM
solution if and only if `F` is an arbitrary constant `c : ℝ` (repairing the paper's `u = 0`). -/
theorem isBBMSolution_timeOnly_iff {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    IsBBMSolution (fun q : ℝ × ℝ ↦ F q.2) ↔ ∃ c : ℝ, ∀ t : ℝ, F t = c := by
  constructor
  · intro hsol
    refine ⟨F 0, fun t ↦ ?_⟩
    have hdiff : Differentiable ℝ F :=
      (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiable one_ne_zero
    exact is_const_of_deriv_eq_zero hdiff
      (fun s ↦ (bbmResidual_timeOnly F 0 s).symm.trans (hsol.2 (0, s))) t 0
  · rintro ⟨c, hc⟩
    have hEq : (fun q : ℝ × ℝ ↦ F q.2) = fun _ ↦ c := funext fun q ↦ hc q.2
    rw [hEq]
    exact isBBMSolution_const c

/-- Counterexample to Item 2 of Section 4.1 (`u = 0`): the constant function `u(x, t) = 1`
satisfies `σ₂(u) = u_x = 0` and is a global BBM solution, yet `u ≠ 0`. -/
theorem one_isBBMSolution_sigma2_nonzero :
    SatisfiesInvariantSurfaceOn bbmSigma2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) Set.univ ∧
      IsBBMSolution (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
      (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ≠ 0 := by
  refine ⟨?_, isBBMSolution_const 1, fun h ↦ one_ne_zero (congr_fun h (0, 0))⟩
  rw [satisfiesInvariantSurfaceOn_eq]
  intro p _
  simp

/-! ### Case I (`η = 1`), Item 3: `σ₃ = u_t = 0` (`u(x, t) = F(x)`) -/

/-- Exact BBM residual of a time-independent profile `u(x, t) = F(x)`:
`bbmResidual (fun q ↦ F q.1) (x, t) = F'(x) + F(x) F'(x)` (repairing the paper's
`F' + F F' + F''' = 0`). -/
@[simp]
theorem bbmResidual_spaceOnly (F : ℝ → ℝ) (x t : ℝ) :
    bbmResidual (fun q : ℝ × ℝ ↦ F q.1) (x, t) = deriv F x + F x * deriv F x := by
  have ht : partialT (fun q : ℝ × ℝ ↦ F q.1) (x, t) = 0 := by
    rw [partialT_mk]
    exact deriv_const t (F x)
  have hxx : partialXX (fun q : ℝ × ℝ ↦ F q.1) = fun q ↦ deriv (deriv F) q.1 := by
    ext q
    rw [partialXX_apply, partialX_def]
    have h1 : partialX (fun r : ℝ × ℝ ↦ F r.1) = fun r ↦ deriv F r.1 := by
      ext r; rw [partialX_def]
    rw [h1]
  have hxxt : partialXXT (fun q : ℝ × ℝ ↦ F q.1) (x, t) = 0 := by
    rw [partialXXT_apply, hxx, partialT_mk]
    exact deriv_const t (deriv (deriv F) x)
  rw [bbmResidual_eq, ht, hxxt, partialX_mk]
  ring

/-- Sharp characterization of Item 3 (`σ₃ = u_t = 0`, `u(x, t) = F(x)`): `u` is a global BBM
solution if and only if `F'(x) + F(x) F'(x) = 0` for all `x : ℝ`. -/
theorem isBBMSolution_spaceOnly_iff {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    IsBBMSolution (fun q : ℝ × ℝ ↦ F q.1) ↔
      ∀ x : ℝ, deriv F x + F x * deriv F x = 0 := by
  refine ⟨fun hsol x ↦ ?_, fun hode ↦ ⟨hF.comp contDiff_fst, fun p ↦ ?_⟩⟩
  · exact (bbmResidual_spaceOnly F x 0).symm.trans (hsol.2 (x, 0))
  · rw [bbmResidual_spaceOnly]
    exact hode p.1

/-- Counterexample profile `F_3(x) = -2 + 3 sech²(x / 2)` solving the paper's erroneous ODE
`F' + F F' + F''' = 0` in Item 3. -/
@[expose] def bbmSigma3FalseProfile (x : ℝ) : ℝ :=
  -2 + 3 * sechSq (x / 2)

@[simp] theorem bbmSigma3FalseProfile_apply (x : ℝ) :
    bbmSigma3FalseProfile x = -2 + 3 * sechSq (x / 2) := rfl

private theorem bbmSigma3FalseProfile_eq :
    bbmSigma3FalseProfile = fun x ↦ -2 + 3 * sechSq ((1 / 2 : ℝ) * x) := by
  ext x; simp only [bbmSigma3FalseProfile]; ring_nf

/-- `bbmSigma3FalseProfile` satisfies the paper's ODE `F'(x) + F(x) F'(x) + F'''(x) = 0` for all
`x : ℝ`. -/
theorem bbmSigma3FalseProfile_satisfies_paperODE (x : ℝ) :
    deriv bbmSigma3FalseProfile x +
      bbmSigma3FalseProfile x * deriv bbmSigma3FalseProfile x +
      deriv (deriv (deriv bbmSigma3FalseProfile)) x = 0 := by
  rw [bbmSigma3FalseProfile_eq, deriv3_aff_sechSq_half, deriv_aff_sechSq_half]
  dsimp only
  rw [deriv_sechSq_half, deriv3_sechSq_half, deriv_sechSq, deriv3_sechSq]
  ring

/-- Counterexample to Item 3 of Section 4.1: `u(x, t) = bbmSigma3FalseProfile x` satisfies
the paper's ODE `F' + F F' + F''' = 0`, yet fails to be a BBM solution. -/
theorem bbmSigma3FalseProfile_not_isBBMSolution :
    ¬ IsBBMSolution (fun q : ℝ × ℝ ↦ bbmSigma3FalseProfile q.1) := by
  intro hsol
  have hF : ContDiff ℝ 3 bbmSigma3FalseProfile := by
    rw [bbmSigma3FalseProfile_eq]
    exact contDiff_aff_sechSq_half (-2) 3
  have hode := (isBBMSolution_spaceOnly_iff hF).mp hsol 4
  have hpaper := bbmSigma3FalseProfile_satisfies_paperODE 4
  have hd3_zero : deriv (deriv (deriv bbmSigma3FalseProfile)) 4 = 0 := by linarith
  have hd3 : deriv (deriv (deriv bbmSigma3FalseProfile)) 4 =
      3 * ((1 / 8 : ℝ) * ((-8 + 24 * sechSq 2) * Real.tanh 2 * sechSq 2)) := by
    rw [bbmSigma3FalseProfile_eq, deriv3_aff_sechSq_half, deriv3_sechSq_half, deriv3_sechSq]
    norm_num
  have hneg := sechSq_two_d3_neg
  linarith

/-! ### Case II (`η = 0`, `ξ = 1`): counterexample and sharp rational family -/

/-- Exact BBM residual of the paper's Case II formula `u(x, t) = x / (c - 2t) + F(t)` at any
`(x, t)` with `c - 2t ≠ 0` and `F` differentiable at `t`:
`bbmResidual u (x, t) = 3 x / (c - 2t)² + F'(t) + (F(t) + 1) / (c - 2t)`. -/
theorem bbmResidual_caseTwo_paperFormula (c : ℝ) {F : ℝ → ℝ} {x t : ℝ} (hc : c - 2 * t ≠ 0)
    (hF : DifferentiableAt ℝ F t) :
    bbmResidual (fun q : ℝ × ℝ ↦ q.1 / (c - 2 * q.2) + F q.2) (x, t) =
      3 * x / (c - 2 * t) ^ 2 + deriv F t + (F t + 1) / (c - 2 * t) := by
  let u : ℝ × ℝ → ℝ := fun q ↦ q.1 / (c - 2 * q.2) + F q.2
  have hux : ∀ q : ℝ × ℝ, partialX u q = 1 / (c - 2 * q.2) := fun q ↦ by
    have hd : HasDerivAt (fun y ↦ y / (c - 2 * q.2) + F q.2)
        (1 / (c - 2 * q.2)) q.1 := by
      convert ((hasDerivAt_id q.1).div_const (c - 2 * q.2)).add_const (F q.2) using 1
      ext y
      simp
    rw [partialX_def, hd.deriv]
  have hxxt : partialXXT u (x, t) = 0 := by
    rw [partialXXT_apply, partialXX_def, funext hux]
    have h0 : partialX (fun q : ℝ × ℝ ↦ 1 / (c - 2 * q.2)) = fun _ ↦ 0 := by
      ext q
      rw [partialX_def]
      exact deriv_const q.1 (1 / (c - 2 * q.2))
    rw [h0]
    simp
  have hut : partialT u (x, t) = 2 * x / (c - 2 * t) ^ 2 + deriv F t := by
    have hden : HasDerivAt (fun s ↦ c - 2 * s) (-2) t := by
      convert (hasDerivAt_const t c).sub ((hasDerivAt_id t).const_mul 2) using 1
      · ext s; simp
      · ring
    have hrat : HasDerivAt (fun s ↦ x / (c - 2 * s))
        ((0 * (c - 2 * t) - x * (-2)) / (c - 2 * t) ^ 2) t :=
      (hasDerivAt_const t x).div hden hc
    have hsum : HasDerivAt (fun s ↦ x / (c - 2 * s) + F s)
        ((0 * (c - 2 * t) - x * (-2)) / (c - 2 * t) ^ 2 + deriv F t) t := by
      convert hrat.add hF.hasDerivAt using 1
    rw [partialT_mk, hsum.deriv]
    field_simp [hc]
    ring
  rw [bbmResidual_eq, hut, hux (x, t), hxxt]
  dsimp [u]
  field_simp [hc]
  ring

/-- Counterexample to Case II of Section 4.1: for every `c : ℝ`, every `C³` function `F : ℝ → ℝ`,
and every nonempty open subset `Ω ⊆ {p : ℝ × ℝ | c - 2 * p.2 ≠ 0}`,
`u(x, t) = x / (c - 2t) + F(t)` is NOT a BBM solution on `Ω`. -/
theorem not_isBBMSolutionOn_caseTwo_paperFormula (c : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    {Ω : Set (ℝ × ℝ)} (hne : Ω.Nonempty) (hsub : Ω ⊆ {p : ℝ × ℝ | c - 2 * p.2 ≠ 0}) :
    ¬ IsBBMSolutionOn (fun q : ℝ × ℝ ↦ q.1 / (c - 2 * q.2) + F q.2) Ω := by
  intro hsol
  obtain ⟨p, hp⟩ := hne
  have hc : c - 2 * p.2 ≠ 0 := hsub hp
  have hFdiff : DifferentiableAt ℝ F p.2 :=
    (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiable one_ne_zero p.2
  have hslice_open : IsOpen {x : ℝ | (x, p.2) ∈ Ω} :=
    hsol.1.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hslice_open p.1 hp
  have hq_mem : (p.1 + r / 2, p.2) ∈ Ω := by
    apply hr_ball
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |p.1 + r / 2 - p.1| = r / 2 := by
      have : p.1 + r / 2 - p.1 = r / 2 := by ring
      rw [this, abs_of_pos (half_pos hr_pos)]
    linarith
  have hp_res := hsol.2.2 p hp
  have hq_res := hsol.2.2 (p.1 + r / 2, p.2) hq_mem
  rw [bbmResidual_caseTwo_paperFormula c hc hFdiff] at hp_res hq_res
  have hdiff : 3 * (r / 2) / (c - 2 * p.2) ^ 2 = 0 := by
    have hsub_eq : (3 * (p.1 + r / 2) / (c - 2 * p.2) ^ 2 + deriv F p.2 +
        (F p.2 + 1) / (c - 2 * p.2)) -
      (3 * p.1 / (c - 2 * p.2) ^ 2 + deriv F p.2 + (F p.2 + 1) / (c - 2 * p.2)) = 0 := by
      linarith
    convert hsub_eq using 1
    ring
  have hpos : 0 < 3 * (r / 2) / (c - 2 * p.2) ^ 2 := by positivity
  linarith

/-- Exact BBM residual of the sharp Case II ansatz `u(x, t) = x / (t + c) + F(t)` at any
`(x, t)` with `t + c ≠ 0` and `F` differentiable at `t`: the `x`-dependent terms cancel
identically, leaving `F'(t) + (F(t) + 1) / (t + c)`. -/
theorem bbmResidual_caseTwo_sharpAnsatz (c : ℝ) {F : ℝ → ℝ} {x t : ℝ} (hc : t + c ≠ 0)
    (hF : DifferentiableAt ℝ F t) :
    bbmResidual (fun q : ℝ × ℝ ↦ q.1 / (q.2 + c) + F q.2) (x, t) =
      deriv F t + (F t + 1) / (t + c) := by
  let u : ℝ × ℝ → ℝ := fun q ↦ q.1 / (q.2 + c) + F q.2
  have hux : ∀ q : ℝ × ℝ, partialX u q = 1 / (q.2 + c) := fun q ↦ by
    have hd : HasDerivAt (fun y ↦ y / (q.2 + c) + F q.2) (1 / (q.2 + c)) q.1 := by
      convert ((hasDerivAt_id q.1).div_const (q.2 + c)).add_const (F q.2) using 1
      ext y
      simp
    rw [partialX_def, hd.deriv]
  have hxxt : partialXXT u (x, t) = 0 := by
    rw [partialXXT_apply, partialXX_def, funext hux]
    have h0 : partialX (fun q : ℝ × ℝ ↦ 1 / (q.2 + c)) = fun _ ↦ 0 := by
      ext q
      rw [partialX_def]
      exact deriv_const q.1 (1 / (q.2 + c))
    rw [h0]
    simp
  have hut : partialT u (x, t) = -x / (t + c) ^ 2 + deriv F t := by
    have hden : HasDerivAt (fun s ↦ s + c) 1 t := (hasDerivAt_id t).add_const c
    have hrat : HasDerivAt (fun s ↦ x / (s + c))
        ((0 * (t + c) - x * 1) / (t + c) ^ 2) t :=
      (hasDerivAt_const t x).div hden hc
    have hsum : HasDerivAt (fun s ↦ x / (s + c) + F s)
        ((0 * (t + c) - x * 1) / (t + c) ^ 2 + deriv F t) t := by
      convert hrat.add hF.hasDerivAt using 1
    rw [partialT_mk, hsum.deriv]
    field_simp [hc]
    ring
  rw [bbmResidual_eq, hut, hux (x, t), hxxt]
  dsimp [u]
  field_simp [hc]
  ring

/-- Sharp two-parameter rational solution family `u(x, t) = (x + k) / (t + c) - 1` of the BBM
equation on `{p : ℝ × ℝ | p.2 + c ≠ 0}` arising from `u_x = 1 / (t + c)`. -/
@[expose] def bbmLinearShiftSolution (c k : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + k) / (p.2 + c) - 1

@[simp] theorem bbmLinearShiftSolution_apply (c k : ℝ) (p : ℝ × ℝ) :
    bbmLinearShiftSolution c k p = (p.1 + k) / (p.2 + c) - 1 := rfl

/-- For every `c k : ℝ`, `bbmLinearShiftSolution c k` is a genuine `C³` BBM solution on
`{p : ℝ × ℝ | p.2 + c ≠ 0}`. -/
theorem bbmLinearShiftSolution_isBBMSolutionOn (c k : ℝ) :
    IsBBMSolutionOn (bbmLinearShiftSolution c k) {p : ℝ × ℝ | p.2 + c ≠ 0} := by
  have hopen : IsOpen {p : ℝ × ℝ | p.2 + c ≠ 0} :=
    isOpen_ne.preimage (continuous_snd.add continuous_const)
  have hcd : ContDiffOn ℝ 3 (bbmLinearShiftSolution c k) {p : ℝ × ℝ | p.2 + c ≠ 0} := by
    have hEq : bbmLinearShiftSolution c k = fun p : ℝ × ℝ ↦ (p.1 + k) / (p.2 + c) - 1 := rfl
    rw [hEq]
    exact ((contDiffOn_fst.add contDiffOn_const).div
      (contDiffOn_snd.add contDiffOn_const) fun _ hp ↦ hp).sub contDiffOn_const
  refine ⟨hopen, hcd, fun p hp ↦ ?_⟩
  let F : ℝ → ℝ := fun t ↦ k / (t + c) - 1
  have hEq : bbmLinearShiftSolution c k = fun q : ℝ × ℝ ↦ q.1 / (q.2 + c) + F q.2 := by
    ext q
    simp only [bbmLinearShiftSolution_apply, F]
    ring
  have hden : HasDerivAt (fun s ↦ s + c) 1 p.2 := (hasDerivAt_id p.2).add_const c
  have hF : HasDerivAt F ((0 * (p.2 + c) - k * 1) / (p.2 + c) ^ 2) p.2 := by
    convert ((hasDerivAt_const p.2 k).div hden hp).sub_const (1 : ℝ) using 1
  rw [hEq, bbmResidual_caseTwo_sharpAnsatz c hp hF.differentiableAt, hF.deriv]
  dsimp [F]
  have hterm : (k / (p.2 + c) - 1 + 1) / (p.2 + c) = k / (p.2 + c) ^ 2 := by
    rw [sub_add_cancel, div_div, sq]
  rw [hterm]
  ring

end Papers.arxiv_1007_1212
end
end
