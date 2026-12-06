module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Saeed Dodangeh, "Group
   analysis for generalized reaction-diffusion convection equation", arXiv:1007.1113v1,
   https://arxiv.org/abs/1007.1113v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.EvolutionSymmetry.EvolutionPde
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# KPP Equation: Symmetry Classification and Similarity Solutions

Formalization of Section 5 ("Some Applications") of Mehdi Nadjafikhah and Saeed Dodangeh,
"Group analysis for generalized reaction-diffusion convection equation", `arXiv:1007.1113v1`
(`EG.tex`):

1. **KPP differential function and G-RDC bridge**: `kppEq` (`b u_t - u_{xx} + γ u u_x + f(u)`),
   its jet extension evaluation `kppEq_jet2Ext2D_eq`, second prolongation action
   `prolong2Action_kppEq`, and equivalence with `grdcDelta` when `b ≠ 0`
   (`kppEq_eq_mul_grdcDelta`, `isSecondOrderPdeSymmetryOn_kppEq_iff_grdc`).
2. **Symmetry classification of KPP**:
   * Universal translation symmetries `isSymmetry_kpp_transT`, `isSymmetry_kpp_transX`, and
     `isSymmetry_kpp_trans_comb` for all `b, γ : ℝ` and differentiable `f : ℝ → ℝ`.
   * Counterexample `not_isSymmetry_kppCaseIPaper` to the Case I formula stated in the paper,
     together with the repaired generator `kppCaseIFieldRepaired` (`isSymmetry_kppCaseIRepaired`
     and its specialization `isSymmetry_kppCaseIRepaired_spec`).
   * Full `C²` determining system `kppDetermining_of_isSymmetry` (`b ≠ 0, γ ≠ 0`) and rigidity
     `isTranslationOnly_kpp_of_nonAffine` / `eq_trans_comb_of_isSymmetry_kpp_of_nonAffine`,
     instantiated on the logistic reaction `f(u) = u (1 - u)`
     (`isTranslationOnly_kpp_logistic`, `not_exists_extra_symmetry_kpp_logistic`), plus sharp
     exception witnesses (`isSymmetry_kpp_cubic_scaling`, `isSymmetry_kpp_const_galilean`).
3. **Similarity reductions and quadrature solutions**:
   * Steady-state `∂_t`-reduction `kppReducedTransT` (`isInvariant_and_kpp_iff_reducedTransT`),
     first-order autonomous reduction `kppReducedTransT_of_firstOrder`, and bidirectional
     quadrature bridges (`quadrature_of_firstOrder_transT`, `kppReducedTransT_of_quadrature`).
   * Spatially homogeneous `∂_x`-reduction `kppReducedTransX`
     (`isInvariant_and_kpp_iff_reducedTransX`), repaired quadrature solution and converse
     (`quadrature_of_kppReducedTransX`, `kppReducedTransX_of_quadrature`), and counterexample
     `not_kppReducedTransX_of_paperSign` showing the sign discrepancy in the paper's quadrature
     formula.

## Main declarations

* `Papers.arxiv_1007_1113.kppEq`, `Papers.arxiv_1007_1113.kppEq_jet2Ext2D_eq`,
  `Papers.arxiv_1007_1113.kppEq_eq_mul_grdcDelta`,
  `Papers.arxiv_1007_1113.isSecondOrderPdeSymmetryOn_kppEq_iff_grdc`.
* `Papers.arxiv_1007_1113.isSymmetry_kpp_transT`,
  `Papers.arxiv_1007_1113.isSymmetry_kpp_transX`,
  `Papers.arxiv_1007_1113.isSymmetry_kpp_trans_comb`.
* `Papers.arxiv_1007_1113.kppCaseIFieldPaper`,
  `Papers.arxiv_1007_1113.not_isSymmetry_kppCaseIPaper`,
  `Papers.arxiv_1007_1113.kppCaseIFieldRepaired`,
  `Papers.arxiv_1007_1113.isSymmetry_kppCaseIRepaired`.
* `Papers.arxiv_1007_1113.kppDetermining_of_isSymmetry`,
  `Papers.arxiv_1007_1113.isTranslationOnly_kpp_of_nonAffine`,
  `Papers.arxiv_1007_1113.not_exists_extra_symmetry_kpp_logistic`.
* `Papers.arxiv_1007_1113.kppReducedTransT`,
  `Papers.arxiv_1007_1113.isInvariant_and_kpp_iff_reducedTransT`,
  `Papers.arxiv_1007_1113.kppReducedTransT_of_firstOrder`,
  `Papers.arxiv_1007_1113.quadrature_of_firstOrder_transT`.
* `Papers.arxiv_1007_1113.kppReducedTransX`,
  `Papers.arxiv_1007_1113.isInvariant_and_kpp_iff_reducedTransX`,
  `Papers.arxiv_1007_1113.quadrature_of_kppReducedTransX`,
  `Papers.arxiv_1007_1113.kppReducedTransX_of_quadrature`,
  `Papers.arxiv_1007_1113.not_kppReducedTransX_of_paperSign`.

## Source correspondence

* `EG.tex` Section 5: KPP equation Eq. (5.7), normalized G-RDC form Eq. (5.8), Case I
  Eqs. (5.9)–(5.10), Case II Eqs. (5.11)–(5.12), Theorem 5.1 (`EG.tex:295-299`, translation-
  invariant solutions: `isInvariant_and_kpp_iff_reducedTransT`,
  `isInvariant_and_kpp_iff_reducedTransX`), and Subsection 5.2 similarity reductions
  Eqs. (5.13)–(5.14) and Eqs. (5.15)–(5.16) (`EG.tex:301-331`).

## Formalization notes

* Section 5.1 Case I (`EG.tex`, lines 268–280): the stated linear reaction
  `f(u) = (1/2) γ κ α u / exp(α β) + s` and generator `kppCaseIFieldPaper` fail the KPP symmetry
  condition (`not_isSymmetry_kppCaseIPaper`); the corrected coefficient is `-α b = -α² γ / exp(α β)`
  with `ξ` scaled by `γ κ / (α b)` (`isSymmetry_kppCaseIRepaired`).
* Section 5.1 Case II (`EG.tex`, lines 282–289): excluding the Case I affine form does not by
  itself force symmetries to reduce to translations (e.g. `f(u) = c u³` admits scaling and
  `f(u) = s` admits a Galilean boost); translation-only rigidity holds under linear independence
  of `1`, `f'(u)`, and `3 f(u) - u f'(u)` (`isTranslationOnly_kpp_of_nonAffine`).
* Section 5.2 (`EG.tex`, line 329): the integrated quadrature for `w_r + f(w) / b = 0` is printed
  as `x - ∫^{w(x)} (b / f(c₁)) dc₁ + c₂ = 0` with a minus sign before the integral instead of a
  plus sign (`quadrature_of_kppReducedTransX`, `not_kppReducedTransX_of_paperSign`).
-/

public section

open Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-! ### Private calculus helpers -/

section Helpers

private lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * g p) z = c • fderiv ℝ g z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hg : DifferentiableAt ℝ g z
    · exact (hg.hasFDerivAt.const_mul c).fderiv
    · have hcg : ¬ DifferentiableAt ℝ (fun p ↦ c * g p) z := fun h ↦
        hg ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * g p)) = g) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcg, fderiv_zero_of_not_differentiableAt hg,
        smul_zero]

private lemma eq_at_zero_u_of_partialU_eq_zero {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hU : ∀ q, partialU F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (x, t, 0) := by
  let g : ℝ → ℝ := fun τ ↦ F (x, t, τ)
  have hg : Differentiable ℝ g :=
    hF.comp ((differentiable_const x).prodMk ((differentiable_const t).prodMk differentiable_id))
  have hg' : ∀ τ, deriv g τ = 0 := fun τ ↦ by
    have h := hU (x, t, τ)
    rw [partialU_def] at h
    exact h
  exact is_const_of_deriv_eq_zero hg hg' u 0

private lemma eq_at_zero_x_of_partialX_eq_zero {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hX : ∀ q, partialX F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (0, t, u) := by
  let g : ℝ → ℝ := fun τ ↦ F (τ, t, u)
  have hg : Differentiable ℝ g :=
    hF.comp (differentiable_id.prodMk (differentiable_const (t, u)))
  have hg' : ∀ τ, deriv g τ = 0 := fun τ ↦ by
    have h := hX (τ, t, u)
    rw [partialX_def] at h
    exact h
  exact is_const_of_deriv_eq_zero hg hg' x 0

private lemma eq_at_zero_t_of_partialT_eq_zero {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hT : ∀ q, partialT F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (x, 0, u) := by
  let g : ℝ → ℝ := fun τ ↦ F (x, τ, u)
  have hg : Differentiable ℝ g :=
    hF.comp ((differentiable_const x).prodMk (differentiable_id.prodMk (differentiable_const u)))
  have hg' : ∀ τ, deriv g τ = 0 := fun τ ↦ by
    have h := hT (x, τ, u)
    rw [partialT_def] at h
    exact h
  exact is_const_of_deriv_eq_zero hg hg' t 0

private lemma eq_const_of_partials_eq_zero {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hX : ∀ q, partialX F q = 0)
    (hT : ∀ q, partialT F q = 0) (hU : ∀ q, partialU F q = 0) (p : ℝ × ℝ × ℝ) :
    F p = F (0, 0, 0) := by
  have h1 := eq_at_zero_x_of_partialX_eq_zero hF hX p.1 p.2.1 p.2.2
  have h2 := eq_at_zero_t_of_partialT_eq_zero hF hT 0 p.2.1 p.2.2
  have h3 := eq_at_zero_u_of_partialU_eq_zero hF hU 0 0 p.2.2
  linarith

private lemma linear_in_u_of_partialUU_eq_zero {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hUU : ∀ q, partialU (partialU F) q = 0) :
    (∀ x t u : ℝ, partialU F (x, t, u) = partialU F (x, t, 0)) ∧
      (∀ x t u : ℝ, F (x, t, u) = F (x, t, 0) + partialU F (x, t, 0) * u) := by
  have hU_diff : Differentiable ℝ (partialU F) := fun q ↦
    (contDiffAt_partialU (hF.contDiffAt)).differentiableAt one_ne_zero
  have hU_indep : ∀ x t u : ℝ, partialU F (x, t, u) = partialU F (x, t, 0) :=
    eq_at_zero_u_of_partialU_eq_zero hU_diff hUU
  refine ⟨hU_indep, fun x t u ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ F (x, t, τ) - partialU F (x, t, 0) * τ
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g :=
    (hF_diff.comp ((differentiable_const x).prodMk
      ((differentiable_const t).prodMk differentiable_id))).sub
      (differentiable_id.const_mul _)
  have hg' : ∀ τ : ℝ, deriv g τ = 0 := fun τ ↦ by
    have hd1 : HasDerivAt (fun s ↦ F (x, t, s)) (partialU F (x, t, τ)) τ :=
      hasDerivAt_sliceU (hF_diff (x, t, τ))
    have hd2 : HasDerivAt (fun s ↦ partialU F (x, t, 0) * s) (partialU F (x, t, 0)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (partialU F (x, t, 0))
    have hsub := (hd1.sub hd2).deriv
    exact hsub.trans (sub_eq_zero.mpr (hU_indep x t τ))
  have hconst := is_const_of_deriv_eq_zero hg_diff hg' u 0
  dsimp only [g] at hconst
  linarith

private lemma deriv_mul_exp (a c : ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ c * Real.exp (a * τ)) (a * c * Real.exp (a * t)) t := by
  have hd : HasDerivAt (fun τ ↦ Real.exp (a * τ)) (Real.exp (a * t) * a) t :=
    (Real.hasDerivAt_exp (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
  convert hd.const_mul c using 1
  ring

end Helpers

/-! ### 1. KPP differential function and G-RDC bridge -/

/-- Second-order differential function `E(u) = b u_t - u_{xx} + γ u u_x + f(u)` for the
Kolmogorov-Petrovskii-Piskunov (KPP) equation. -/
def kppEq (b γ : ℝ) (f : ℝ → ℝ) (q2 : Jet2Pt2D) : ℝ :=
  b * q2.2.1.2 - q2.2.2.1 + γ * q2.1.2.2 * q2.2.1.1 + f q2.1.2.2

lemma kppEq_def (b γ : ℝ) (f : ℝ → ℝ) (q2 : Jet2Pt2D) :
    kppEq b γ f q2 =
      b * q2.2.1.2 - q2.2.2.1 + γ * q2.1.2.2 * q2.2.1.1 + f q2.1.2.2 := by
  rfl

lemma kppEq_eq_zero_iff (b γ : ℝ) (f : ℝ → ℝ) (q2 : Jet2Pt2D) :
    kppEq b γ f q2 = 0 ↔
      b * q2.2.1.2 - q2.2.2.1 + γ * q2.1.2.2 * q2.2.1.1 + f q2.1.2.2 = 0 := by
  rw [kppEq_def]

/-- Evaluation of `kppEq` on the second jet extension of `u : ℝ × ℝ → ℝ` at `(x, t)` yields
`b u_t - u_{xx} + γ u u_x + f(u)`. -/
theorem kppEq_jet2Ext2D_eq (b γ : ℝ) (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    kppEq b γ f (jet2Ext2D u x t) =
      b * deriv (fun τ ↦ u (x, τ)) t - deriv (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x +
        γ * u (x, t) * deriv (fun τ ↦ u (τ, t)) x + f (u (x, t)) := by
  rw [kppEq_def, jet2Ext2D_fst, jet2Ext2D_snd_fst, jet2Ext2D_snd_snd_fst]

/-- Exact second prolongation action `X^{(2)}(kppEq b γ f)` at any 2-jet point `q2` where `f`
is differentiable at `u = q2.1.2.2`. -/
theorem prolong2Action_kppEq (b γ : ℝ) {f : ℝ → ℝ} {X : PointVectorField2D} {q2 : Jet2Pt2D}
    (hf : DifferentiableAt ℝ f q2.1.2.2) :
    X.prolong2Action (kppEq b γ f) q2 =
      b * X.prolongT (j2ToJ1 q2) - X.prolongXX q2 +
        γ * X.phi q2.1 * q2.2.1.1 + γ * q2.1.2.2 * X.prolongX (j2ToJ1 q2) +
        deriv f q2.1.2.2 * X.phi q2.1 := by
  have hut := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).fst.snd
  have hux := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).fst.fst
  have huxx := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).snd.fst
  have hu := (hasFDerivAt_fst (𝕜 := ℝ) (p := q2)).snd.snd
  have hfcomp := hf.hasDerivAt.comp_hasFDerivAt q2 hu
  have hd : HasFDerivAt (kppEq b γ f) _ q2 :=
    (((hut.const_mul b).sub huxx).add ((hu.const_mul γ).mul hux)).add hfcomp
  rw [PointVectorField2D.prolong2Action_def, hd.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

private lemma prolong2Action_kppEq_coord (b γ : ℝ) {f : ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : DifferentiableAt ℝ f q2.1.2.2)
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi) :
    X.prolong2Action (kppEq b γ f) q2 =
      b * (partialT X.phi q2.1 - q2.2.1.1 * partialT X.xi q2.1 +
          q2.2.1.2 * (partialU X.phi q2.1 - partialT X.eta q2.1) -
          q2.2.1.1 * q2.2.1.2 * partialU X.xi q2.1 - q2.2.1.2 ^ 2 * partialU X.eta q2.1) -
        (partialX (partialX X.phi) q2.1 +
          q2.2.1.1 * (2 * partialX (partialU X.phi) q2.1 - partialX (partialX X.xi) q2.1) -
          q2.2.1.2 * partialX (partialX X.eta) q2.1 +
          q2.2.1.1 ^ 2 * (partialU (partialU X.phi) q2.1 - 2 * partialX (partialU X.xi) q2.1) -
          2 * q2.2.1.1 * q2.2.1.2 * partialX (partialU X.eta) q2.1 -
          q2.2.1.1 ^ 3 * partialU (partialU X.xi) q2.1 -
          q2.2.1.1 ^ 2 * q2.2.1.2 * partialU (partialU X.eta) q2.1 +
          q2.2.2.1 * (partialU X.phi q2.1 - 2 * partialX X.xi q2.1 -
            3 * q2.2.1.1 * partialU X.xi q2.1 - q2.2.1.2 * partialU X.eta q2.1) -
          2 * q2.2.2.2.1 * (partialX X.eta q2.1 + q2.2.1.1 * partialU X.eta q2.1)) +
        γ * X.phi q2.1 * q2.2.1.1 +
        γ * q2.1.2.2 * (partialX X.phi q2.1 +
          q2.2.1.1 * (partialU X.phi q2.1 - partialX X.xi q2.1) -
          q2.2.1.2 * partialX X.eta q2.1 - q2.2.1.1 ^ 2 * partialU X.xi q2.1 -
          q2.2.1.1 * q2.2.1.2 * partialU X.eta q2.1) +
        deriv f q2.1.2.2 * X.phi q2.1 := by
  rw [prolong2Action_kppEq b γ hf,
    PointVectorField2D.prolongT_eq_coord_sum (hxi.differentiable (by norm_num) _)
      (heta.differentiable (by norm_num) _) (hphi.differentiable (by norm_num) _),
    PointVectorField2D.prolongX_eq_coord_sum (hxi.differentiable (by norm_num) _)
      (heta.differentiable (by norm_num) _) (hphi.differentiable (by norm_num) _),
    PointVectorField2D.prolongXX_eq_coord_sum hxi.contDiffAt heta.contDiffAt hphi.contDiffAt,
    j2ToJ1_fst, j2ToJ1_snd]

/-- For `b ≠ 0`, `kppEq b γ f` equals `b` times the normalized G-RDC differential function with
diffusion `1 / b`, convection `-(γ / b) u`, and reaction `-(1 / b) f(u)`. -/
theorem kppEq_eq_mul_grdcDelta {b : ℝ} (hb : b ≠ 0) (γ : ℝ) (f : ℝ → ℝ) (q2 : Jet2Pt2D) :
    kppEq b γ f q2 = b * grdcDelta (fun _ ↦ 1 / b) (fun q ↦ -(γ / b) * q.2)
      (fun q ↦ -(1 / b) * f q.2) q2 := by
  rw [kppEq_def, grdcDelta_def, partial1_const, partial2_const]
  field_simp
  ring

/-- For `b ≠ 0`, point symmetries of the KPP equation coincide with point symmetries of its
normalized G-RDC representation on every base set `U`. -/
theorem isSecondOrderPdeSymmetryOn_kppEq_iff_grdc (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    {b : ℝ} (hb : b ≠ 0) (γ : ℝ) (f : ℝ → ℝ) :
    IsSecondOrderPdeSymmetryOn U X (kppEq b γ f) ↔
      IsSecondOrderPdeSymmetryOn U X
        (grdcDelta (fun _ ↦ 1 / b) (fun q ↦ -(γ / b) * q.2) (fun q ↦ -(1 / b) * f q.2)) := by
  let Δ := grdcDelta (fun _ ↦ 1 / b) (fun q ↦ -(γ / b) * q.2) (fun q ↦ -(1 / b) * f q.2)
  have heq : kppEq b γ f = fun q2 ↦ b * Δ q2 := funext (kppEq_eq_mul_grdcDelta hb γ f)
  have hact : ∀ q2 : Jet2Pt2D, X.prolong2Action (kppEq b γ f) q2 = b * X.prolong2Action Δ q2 := by
    intro q2
    rw [PointVectorField2D.prolong2Action_def, PointVectorField2D.prolong2Action_def, heq,
      fderiv_const_mul_uncond]
    rfl
  rw [isSecondOrderPdeSymmetryOn_iff, isSecondOrderPdeSymmetryOn_iff]
  constructor
  · intro h q2 hq2 hΔ
    have hk : kppEq b γ f q2 = 0 := by rw [kppEq_eq_mul_grdcDelta hb, hΔ, mul_zero]
    have h0 := h q2 hq2 hk
    rw [hact] at h0
    exact (mul_eq_zero.mp h0).resolve_left hb
  · intro h q2 hq2 hk
    have hΔ : Δ q2 = 0 := by
      rw [kppEq_eq_mul_grdcDelta hb] at hk
      exact (mul_eq_zero.mp hk).resolve_left hb
    rw [hact, h q2 hq2 hΔ, mul_zero]

/-! ### 2. Universal translation symmetries and Case I erratum/repair -/

/-- Time translation `∂_t` is a symmetry of the KPP equation for all `b, γ : ℝ` and every
differentiable `f : ℝ → ℝ`. -/
theorem isSymmetry_kpp_transT (b γ : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.transT (kppEq b γ f) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 _ _
  rw [prolong2Action_kppEq b γ (hf _)]
  simp

/-- Spatial translation `∂_x` is a symmetry of the KPP equation for all `b, γ : ℝ` and every
differentiable `f : ℝ → ℝ`. -/
theorem isSymmetry_kpp_transX (b γ : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.transX (kppEq b γ f) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 _ _
  rw [prolong2Action_kppEq b γ (hf _)]
  simp

/-- Every linear combination `c₁ ∂_t + c₂ ∂_x` is a symmetry of the KPP equation for all
`b, γ : ℝ` and every differentiable `f : ℝ → ℝ`. -/
theorem isSymmetry_kpp_trans_comb (b γ c₁ c₂ : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    IsSecondOrderPdeSymmetryOn Set.univ
      (c₁ • PointVectorField2D.transT + c₂ • PointVectorField2D.transX) (kppEq b γ f) := by
  refine IsSecondOrderPdeSymmetryOn.add
    ((isSymmetry_kpp_transT b γ hf).smul c₁) ((isSymmetry_kpp_transX b γ hf).smul c₂)
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro _ _
  · exact (funext fun _ ↦ by simp : (c₁ • PointVectorField2D.transT).xi = fun _ ↦ 0) ▸
      contDiffAt_const
  · exact (funext fun _ ↦ by simp : (c₂ • PointVectorField2D.transX).xi = fun _ ↦ c₂) ▸
      contDiffAt_const
  · exact (funext fun _ ↦ by simp : (c₁ • PointVectorField2D.transT).eta = fun _ ↦ c₁) ▸
      contDiffAt_const
  · exact (funext fun _ ↦ by simp : (c₂ • PointVectorField2D.transX).eta = fun _ ↦ 0) ▸
      contDiffAt_const
  · exact (funext fun _ ↦ by simp : (c₁ • PointVectorField2D.transT).phi = fun _ ↦ 0) ▸
      contDiffAt_const
  · exact (funext fun _ ↦ by simp : (c₂ • PointVectorField2D.transX).phi = fun _ ↦ 0) ▸
      contDiffAt_const

/-- Point vector field stated in the source paper for Case I of the KPP classification. -/
noncomputable def kppCaseIFieldPaper (α β κ c₁ c₂ : ℝ) : PointVectorField2D :=
  ⟨fun p ↦ Real.exp (α * p.2.1) * Real.exp (α * β) / α + c₂, fun _ ↦ c₁,
    fun p ↦ κ * Real.exp (α * p.2.1)⟩

lemma kppCaseIFieldPaper_def (α β κ c₁ c₂ : ℝ) :
    kppCaseIFieldPaper α β κ c₁ c₂ =
      ⟨fun p ↦ Real.exp (α * p.2.1) * Real.exp (α * β) / α + c₂, fun _ ↦ c₁,
        fun p ↦ κ * Real.exp (α * p.2.1)⟩ := by
  rfl

/-- Counterexample refuting the Case I formula of the source paper: for `α ≠ 0` and `γ ≠ 0`,
`kppCaseIFieldPaper α β κ c₁ c₂` is not a symmetry of the KPP equation with the paper's `b` and
linear reaction `f(u) = (1/2) γ κ α u / exp(α β) + s` (for any `β, κ, c₁, c₂, s`). -/
theorem not_isSymmetry_kppCaseIPaper {α β γ κ c₁ c₂ s : ℝ}
    (hα : α ≠ 0) (hγ : γ ≠ 0) :
    ¬ IsSecondOrderPdeSymmetryOn Set.univ (kppCaseIFieldPaper α β κ c₁ c₂)
      (kppEq (α * γ / Real.exp (β * α)) γ
        (fun u ↦ (1 / 2) * γ * κ * α * u / Real.exp (α * β) + s)) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro hsym
  let X := kppCaseIFieldPaper α β κ c₁ c₂
  let b := α * γ / Real.exp (β * α)
  let f : ℝ → ℝ := fun u ↦ (1 / 2) * γ * κ * α * u / Real.exp (α * β) + s
  let p₀ : ℝ × ℝ × ℝ := (0, 0, 0)
  have hfeq : f = fun u ↦ ((1 / 2) * γ * κ * α / Real.exp (α * β)) * u + s :=
    funext fun u ↦ by dsimp only [f]; ring
  have hf_diff : DifferentiableAt ℝ f 0 :=
    hfeq ▸ (differentiableAt_id.const_mul _).add_const s
  have hf_deriv : deriv f 0 = (1 / 2) * γ * κ * α / Real.exp (α * β) := by
    have hd : HasDerivAt f ((1 / 2) * γ * κ * α / Real.exp (α * β)) 0 := by
      rw [hfeq]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
        ((1 / 2) * γ * κ * α / Real.exp (α * β))).add_const s
    exact hd.deriv
  have hXxi_c2 : ContDiff ℝ 2 X.xi :=
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd.fst)).mul contDiff_const).div_const
      α).add contDiff_const
  have hXeta_c2 : ContDiff ℝ 2 X.eta := contDiff_const
  have hXphi_c2 : ContDiff ℝ 2 X.phi :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd.fst))
  have hpx_xi : ∀ q, partialX X.xi q = 0 := fun q ↦ by simp [partialX_def, X, kppCaseIFieldPaper]
  have hpu_xi : ∀ q, partialU X.xi q = 0 := fun q ↦ by simp [partialU_def, X, kppCaseIFieldPaper]
  have hpx_eta : ∀ q, partialX X.eta q = 0 := fun q ↦ partialX_const c₁ q
  have hpt_eta : ∀ q, partialT X.eta q = 0 := fun q ↦ partialT_const c₁ q
  have hpu_eta : ∀ q, partialU X.eta q = 0 := fun q ↦ partialU_const c₁ q
  have hpx_phi : ∀ q, partialX X.phi q = 0 := fun q ↦ by simp [partialX_def, X, kppCaseIFieldPaper]
  have hpu_phi : ∀ q, partialU X.phi q = 0 := fun q ↦ by simp [partialU_def, X, kppCaseIFieldPaper]
  have hpt_xi : partialT X.xi p₀ = Real.exp (α * β) := by
    rw [partialT_def]
    have hd : HasDerivAt (fun τ : ℝ ↦ X.xi (0, τ, 0)) (Real.exp (α * β)) 0 := by
      have hfun : (fun τ : ℝ ↦ X.xi (0, τ, 0)) =
          fun τ ↦ Real.exp (α * τ) * Real.exp (α * β) / α + c₂ := rfl
      rw [hfun]
      have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (α * τ)) (Real.exp (α * 0) * α) 0 :=
        (Real.hasDerivAt_exp (α * 0)).comp 0 (by simpa using (hasDerivAt_id 0).const_mul α)
      convert ((h1.mul_const (Real.exp (α * β))).div_const α).add_const c₂ using 1
      simp only [mul_zero, Real.exp_zero, one_mul]
      field_simp
    exact hd.deriv
  have hpt_phi : partialT X.phi p₀ = α * κ := by
    rw [partialT_def]
    simpa [X, kppCaseIFieldPaper] using (deriv_mul_exp α κ 0).deriv
  have hpxx_phi : partialX (partialX X.phi) p₀ = 0 := by
    rw [partialX_def, funext hpx_phi]; simp
  have hpxu_phi : partialX (partialU X.phi) p₀ = 0 := by
    rw [partialX_def, funext hpu_phi]; simp
  have hpuu_phi : partialU (partialU X.phi) p₀ = 0 := by
    rw [partialU_def, funext hpu_phi]; simp
  have hpxx_xi : partialX (partialX X.xi) p₀ = 0 := by
    rw [partialX_def, funext hpx_xi]; simp
  have hpxu_xi : partialX (partialU X.xi) p₀ = 0 := by
    rw [partialX_def, funext hpu_xi]; simp
  have hpuu_xi : partialU (partialU X.xi) p₀ = 0 := by
    rw [partialU_def, funext hpu_xi]; simp
  have hpxx_eta : partialX (partialX X.eta) p₀ = 0 := by
    rw [partialX_def, funext hpx_eta]; simp
  have hpxu_eta : partialX (partialU X.eta) p₀ = 0 := by
    rw [partialX_def, funext hpu_eta]; simp
  have hpuu_eta : partialU (partialU X.eta) p₀ = 0 := by
    rw [partialU_def, funext hpu_eta]; simp
  have hq0 := hsym (p₀, (0, 0), (s, 0, 0)) (Set.mem_univ _) (by simp [kppEq_def, p₀])
  have hq1 := hsym (p₀, (1, 0), (s, 0, 0)) (Set.mem_univ _) (by simp [kppEq_def, p₀])
  rw [prolong2Action_kppEq_coord b γ hf_diff hXxi_c2 hXeta_c2 hXphi_c2] at hq0 hq1
  simp only [hpx_xi p₀, hpu_xi p₀, hpx_eta p₀, hpt_eta p₀, hpu_eta p₀, hpx_phi p₀, hpu_phi p₀,
    hpxx_phi, hpxu_phi, hpuu_phi, hpxx_xi, hpxu_xi, hpuu_xi, hpxx_eta, hpxu_eta, hpuu_eta,
    hpt_xi, hpt_phi, show p₀.2.2 = 0 from rfl] at hq0 hq1
  have hκ_eq : κ = α := by
    have hdiff : γ * κ - b * Real.exp (α * β) = 0 := by
      have hphi0 : X.phi p₀ = κ := by simp [X, kppCaseIFieldPaper, p₀]
      rw [hphi0] at hq0 hq1
      linear_combination hq1 - hq0
    have hba : b * Real.exp (α * β) = α * γ := by
      dsimp only [b]
      rw [mul_comm β α, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
    rw [hba] at hdiff
    have hfac : γ * (κ - α) = 0 := by linear_combination hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hγ)
  have hconst : (3 / 2 : ℝ) * γ * α ^ 3 / Real.exp (α * β) = 0 := by
    have hexp : Real.exp (β * α) = Real.exp (α * β) := by rw [mul_comm β α]
    have hphi0 : X.phi p₀ = κ := by simp [X, kppCaseIFieldPaper, p₀]
    rw [hphi0, hf_deriv, hκ_eq] at hq0
    dsimp only [b] at hq0
    rw [hexp] at hq0
    linear_combination hq0
  have hnum : (3 / 2 : ℝ) * γ * α ^ 3 = 0 :=
    (div_eq_zero_iff.mp hconst).resolve_right (Real.exp_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 3 hα) hnum

/-- Repaired Case I symmetry generator for the KPP equation
`b u_t - u_{xx} + γ u u_x - α b u + s = 0` with `b ≠ 0` and `α ≠ 0`. -/
noncomputable def kppCaseIFieldRepaired (b γ α κ c₁ c₂ : ℝ) : PointVectorField2D :=
  ⟨fun p ↦ (γ * κ / (α * b)) * Real.exp (α * p.2.1) + c₂, fun _ ↦ c₁,
    fun p ↦ κ * Real.exp (α * p.2.1)⟩

lemma kppCaseIFieldRepaired_def (b γ α κ c₁ c₂ : ℝ) :
    kppCaseIFieldRepaired b γ α κ c₁ c₂ =
      ⟨fun p ↦ (γ * κ / (α * b)) * Real.exp (α * p.2.1) + c₂, fun _ ↦ c₁,
        fun p ↦ κ * Real.exp (α * p.2.1)⟩ := by
  rfl

/-- For `b ≠ 0` and `α ≠ 0`, `kppCaseIFieldRepaired b γ α κ c₁ c₂` is a symmetry of the KPP
equation with repaired linear reaction `f(u) = -α b u + s`. -/
theorem isSymmetry_kppCaseIRepaired {b : ℝ} (hb : b ≠ 0) {α : ℝ} (hα : α ≠ 0)
    (γ κ c₁ c₂ s : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ (kppCaseIFieldRepaired b γ α κ c₁ c₂)
      (kppEq b γ (fun u ↦ -α * b * u + s)) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 _ _
  let X := kppCaseIFieldRepaired b γ α κ c₁ c₂
  let f : ℝ → ℝ := fun u ↦ -α * b * u + s
  have hf_diff : DifferentiableAt ℝ f q2.1.2.2 :=
    (differentiableAt_id.const_mul _).add_const s
  have hf_deriv : deriv f q2.1.2.2 = -α * b := by
    have hd : HasDerivAt f (-α * b) q2.1.2.2 := by
      simpa [f] using ((hasDerivAt_id q2.1.2.2).const_mul (-α * b)).add_const s
    exact hd.deriv
  have hXxi_c2 : ContDiff ℝ 2 X.xi :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd.fst))).add
      contDiff_const
  have hXeta_c2 : ContDiff ℝ 2 X.eta := contDiff_const
  have hXphi_c2 : ContDiff ℝ 2 X.phi :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd.fst))
  have hpx_xi : ∀ q, partialX X.xi q = 0 := fun q ↦ by
    simp [partialX_def, X, kppCaseIFieldRepaired]
  have hpu_xi : ∀ q, partialU X.xi q = 0 := fun q ↦ by
    simp [partialU_def, X, kppCaseIFieldRepaired]
  have hpx_eta : ∀ q, partialX X.eta q = 0 := fun q ↦ partialX_const c₁ q
  have hpt_eta : ∀ q, partialT X.eta q = 0 := fun q ↦ partialT_const c₁ q
  have hpu_eta : ∀ q, partialU X.eta q = 0 := fun q ↦ partialU_const c₁ q
  have hpx_phi : ∀ q, partialX X.phi q = 0 := fun q ↦ by
    simp [partialX_def, X, kppCaseIFieldRepaired]
  have hpu_phi : ∀ q, partialU X.phi q = 0 := fun q ↦ by
    simp [partialU_def, X, kppCaseIFieldRepaired]
  have hpt_xi : partialT X.xi q2.1 = (γ * κ / b) * Real.exp (α * q2.1.2.1) := by
    rw [partialT_def]
    have hd : HasDerivAt (fun τ : ℝ ↦ X.xi (q2.1.1, τ, q2.1.2.2))
        ((γ * κ / b) * Real.exp (α * q2.1.2.1)) q2.1.2.1 := by
      have hfun : (fun τ : ℝ ↦ X.xi (q2.1.1, τ, q2.1.2.2)) =
          fun τ ↦ (γ * κ / (α * b)) * Real.exp (α * τ) + c₂ := rfl
      rw [hfun]
      convert (deriv_mul_exp α (γ * κ / (α * b)) q2.1.2.1).add_const c₂ using 1
      field_simp
    exact hd.deriv
  have hpt_phi : partialT X.phi q2.1 = α * κ * Real.exp (α * q2.1.2.1) := by
    rw [partialT_def]
    simpa [X, kppCaseIFieldRepaired] using (deriv_mul_exp α κ q2.1.2.1).deriv
  have hpxx_phi : partialX (partialX X.phi) q2.1 = 0 := by
    rw [partialX_def, funext hpx_phi]; simp
  have hpxu_phi : partialX (partialU X.phi) q2.1 = 0 := by
    rw [partialX_def, funext hpu_phi]; simp
  have hpuu_phi : partialU (partialU X.phi) q2.1 = 0 := by
    rw [partialU_def, funext hpu_phi]; simp
  have hpxx_xi : partialX (partialX X.xi) q2.1 = 0 := by
    rw [partialX_def, funext hpx_xi]; simp
  have hpxu_xi : partialX (partialU X.xi) q2.1 = 0 := by
    rw [partialX_def, funext hpu_xi]; simp
  have hpuu_xi : partialU (partialU X.xi) q2.1 = 0 := by
    rw [partialU_def, funext hpu_xi]; simp
  have hpxx_eta : partialX (partialX X.eta) q2.1 = 0 := by
    rw [partialX_def, funext hpx_eta]; simp
  have hpxu_eta : partialX (partialU X.eta) q2.1 = 0 := by
    rw [partialX_def, funext hpu_eta]; simp
  have hpuu_eta : partialU (partialU X.eta) q2.1 = 0 := by
    rw [partialU_def, funext hpu_eta]; simp
  rw [prolong2Action_kppEq_coord b γ hf_diff hXxi_c2 hXeta_c2 hXphi_c2]
  simp only [hpx_xi q2.1, hpu_xi q2.1, hpx_eta q2.1, hpt_eta q2.1, hpu_eta q2.1, hpx_phi q2.1,
    hpu_phi q2.1, hpxx_phi, hpxu_phi, hpuu_phi, hpxx_xi, hpxu_xi, hpuu_xi, hpxx_eta, hpxu_eta,
    hpuu_eta, hpt_xi, hpt_phi, hf_deriv]
  have hphi : X.phi q2.1 = κ * Real.exp (α * q2.1.2.1) := rfl
  rw [hphi]
  field_simp
  ring

/-- Specialization of `isSymmetry_kppCaseIRepaired` to `b = α γ / exp(β α)` and `κ = α`, yielding
`ξ = exp(α t + α β) / α + c₂`, `η = c₁`, `φ = α exp(α t)` for
`f(u) = -(α² γ / exp(α β)) u + s`. -/
theorem isSymmetry_kppCaseIRepaired_spec {α : ℝ} (hα : α ≠ 0) {γ : ℝ} (hγ : γ ≠ 0)
    (β c₁ c₂ s : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ
      ⟨fun p ↦ Real.exp (α * p.2.1 + α * β) / α + c₂, fun _ ↦ c₁,
        fun p ↦ α * Real.exp (α * p.2.1)⟩
      (kppEq (α * γ / Real.exp (β * α)) γ (fun u ↦ -(α ^ 2 * γ / Real.exp (α * β)) * u + s)) := by
  have hb : α * γ / Real.exp (β * α) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα hγ) (Real.exp_ne_zero _)
  have hXeq : kppCaseIFieldRepaired (α * γ / Real.exp (β * α)) γ α α c₁ c₂ =
      ⟨fun p ↦ Real.exp (α * p.2.1 + α * β) / α + c₂, fun _ ↦ c₁,
        fun p ↦ α * Real.exp (α * p.2.1)⟩ := by
    ext p
    · dsimp only [kppCaseIFieldRepaired]
      rw [Real.exp_add, mul_comm β α]
      field_simp
    · rfl
    · rfl
  have hfeq : (fun u ↦ -α * (α * γ / Real.exp (β * α)) * u + s) =
      fun u ↦ -(α ^ 2 * γ / Real.exp (α * β)) * u + s := by
    ext u
    rw [mul_comm β α]
    ring
  rw [← hXeq, ← hfeq]
  exact isSymmetry_kppCaseIRepaired hb hα γ α c₁ c₂ s

/-! ### 3. Full KPP determining system and Case II rigidity -/

/-- Full pointwise determining system deduced from
`IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ f)` for `b ≠ 0`, `γ ≠ 0`, differentiable `f`,
and `C²` vector field `X`. -/
theorem kppDetermining_of_isSymmetry {b γ : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi)
    (hsym : IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ f)) (p : ℝ × ℝ × ℝ) :
    partialX X.eta p = 0 ∧
    partialU X.eta p = 0 ∧
    partialU X.xi p = 0 ∧
    partialU (partialU X.phi) p = 0 ∧
    partialT X.eta p = 2 * partialX X.xi p ∧
    partialX (partialX X.xi) p = 0 ∧
    partialU X.phi p = -(1 / 2) * partialT X.eta p ∧
    partialX (partialU X.phi) p = 0 ∧
    X.phi p = -(1 / 2) * partialT X.eta p * p.2.2 + (b / γ) * partialT X.xi p ∧
    b * (partialT X.phi p + (1 / 2) * partialT (partialT X.eta) p * p.2.2) +
      ((b / γ) * partialT X.xi p) * deriv f p.2.2 +
      (1 / 2) * partialT X.eta p * (3 * f p.2.2 - p.2.2 * deriv f p.2.2) = 0 ∧
    ∀ u : ℝ, (b ^ 2 / γ) * partialT (partialT X.xi) p +
      ((b / γ) * partialT X.xi p) * deriv f u +
      ((1 / 2) * partialT X.eta p) * (3 * f u - u * deriv f u) = 0 := by
  let fg : ℝ × ℝ → ℝ := fun _ ↦ 1 / b
  let hg : ℝ × ℝ → ℝ := fun q ↦ -(γ / b) * q.2
  let kg : ℝ × ℝ → ℝ := fun q ↦ -(1 / b) * f q.2
  have hgrdc : IsSecondOrderPdeSymmetryOn Set.univ X (grdcDelta fg hg kg) :=
    (isSecondOrderPdeSymmetryOn_kppEq_iff_grdc Set.univ X hb γ f).mp hsym
  have hdet_univ := (isSecondOrderPdeSymmetryOn_grdcDelta_iff isOpen_univ
    (fun _ _ ↦ one_div_ne_zero hb) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ differentiableAt_snd.const_mul _)
    (fun q _ ↦ ((hf q.2.2).comp (q.1, q.2.2) differentiableAt_snd).const_mul _)
    (fun _ _ ↦ hxi.contDiffAt) (fun _ _ ↦ heta.contDiffAt)
    (fun _ _ ↦ hphi.contDiffAt)).mp hgrdc
  have hdet_all : ∀ q : ℝ × ℝ × ℝ, IsGrdcDeterminingAt fg hg kg X q := fun q ↦
    hdet_univ q (Set.mem_univ q)
  have hfg1 : ∀ x u : ℝ, partial1 fg (x, u) = 0 := fun x u ↦ partial1_const (1 / b) (x, u)
  have hfg2 : ∀ x u : ℝ, partial2 fg (x, u) = 0 := fun x u ↦ partial2_const (1 / b) (x, u)
  have hhg1 : ∀ x u : ℝ, partial1 hg (x, u) = 0 := fun x u ↦ by
    simp [partial1_def, hg]
  have hhg2 : ∀ x u : ℝ, partial2 hg (x, u) = -(γ / b) := fun x u ↦ by
    rw [partial2_def]
    simp [hg]
  have hkg1 : ∀ x u : ℝ, partial1 kg (x, u) = 0 := fun x u ↦ by
    simp [partial1_def, kg]
  have hkg2 : ∀ x u : ℝ, partial2 kg (x, u) = -(1 / b) * deriv f u := fun x u ↦ by
    rw [partial2_def]
    exact ((hf u).hasDerivAt.const_mul (-(1 / b))).deriv
  have hηX : ∀ q, partialX X.eta q = 0 := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    exact h.1
  have hηU : ∀ q, partialU X.eta q = 0 := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    exact h.2.1
  have hξU : ∀ q, partialU X.xi q = 0 := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    exact h.2.2.1
  have hφUU : ∀ q, partialU (partialU X.phi) q = 0 := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    exact h.2.2.2.1
  have hηT_eq : ∀ q, partialT X.eta q = 2 * partialX X.xi q := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    have h5 := h.2.2.2.2.1
    rw [hfg1, hfg2] at h5
    simp only [fg, zero_mul, zero_add] at h5
    have h0 := (mul_eq_zero.mp h5).resolve_left (one_div_ne_zero hb)
    linarith
  have hξX_eq : ∀ q, partialX X.xi q = (1 / 2) * partialT X.eta q := fun q ↦ by
    linarith [hηT_eq q]
  have hξXX : ∀ q, partialX (partialX X.xi) q = 0 := fun q ↦ by
    have hfun : partialX X.xi = fun r ↦ (1 / 2) * partialT X.eta r := funext hξX_eq
    rw [hfun, partialX_smul, partialX_partialT_eq heta.contDiffAt]
    have h0 : partialT (partialX X.eta) q = 0 := by
      rw [partialT_def, funext hηX]; simp
    rw [h0, mul_zero]
  have h7 : ∀ q, partialT X.xi q - (γ / b) * X.phi q -
      (γ / (2 * b)) * q.2.2 * partialT X.eta q +
      (2 / b) * partialX (partialU X.phi) q = 0 := fun q ↦ by
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    have hraw := h.2.2.2.2.2.2.1
    have hf11 : partial1 (partial1 fg) (q.1, q.2.2) = 0 := by
      rw [partial1_def]
      have hfun : (fun τ ↦ partial1 fg (τ, (q.1, q.2.2).2)) = fun _ ↦ 0 :=
        funext fun τ ↦ hfg1 τ q.2.2
      rw [hfun, deriv_const]
    have hf12 : partial1 (partial2 fg) (q.1, q.2.2) = 0 := by
      rw [partial1_def]
      have hfun : (fun τ ↦ partial2 fg (τ, (q.1, q.2.2).2)) = fun _ ↦ 0 :=
        funext fun τ ↦ hfg2 τ q.2.2
      rw [hfun, deriv_const]
    rw [hf11, hf12, hfg1, hfg2, hhg1, hhg2, hξXX q] at hraw
    have hηξ : partialT X.eta q - partialX X.xi q = (1 / 2) * partialT X.eta q := by
      linarith [hξX_eq q]
    rw [hηξ] at hraw
    dsimp only [fg, hg] at hraw
    linear_combination hraw
  have hξT_diff : Differentiable ℝ (partialT X.xi) := fun q ↦
    (contDiffAt_partialT hxi.contDiffAt).differentiableAt one_ne_zero
  have hηT_diff : Differentiable ℝ (partialT X.eta) := fun q ↦
    (contDiffAt_partialT heta.contDiffAt).differentiableAt one_ne_zero
  have hξT_u : ∀ x t u : ℝ, partialT X.xi (x, t, u) = partialT X.xi (x, t, 0) :=
    eq_at_zero_u_of_partialU_eq_zero hξT_diff fun q ↦ by
      rw [← partialT_partialU_eq hxi.contDiffAt, partialT_def, funext hξU]; simp
  have hηT_u : ∀ x t u : ℝ, partialT X.eta (x, t, u) = partialT X.eta (x, t, 0) :=
    eq_at_zero_u_of_partialU_eq_zero hηT_diff fun q ↦ by
      rw [← partialT_partialU_eq heta.contDiffAt, partialT_def, funext hηU]; simp
  have hφ_lin := linear_in_u_of_partialUU_eq_zero hphi hφUU
  have hφXU_u : ∀ x t u : ℝ,
      partialX (partialU X.phi) (x, t, u) = partialX (partialU X.phi) (x, t, 0) := by
    intro x t u
    rw [partialX_def, partialX_def]
    congr 1
    ext ξ
    exact hφ_lin.1 ξ t u
  have hφU_eq : ∀ q, partialU X.phi q = -(1 / 2) * partialT X.eta q := fun q ↦ by
    have hq1 := h7 (q.1, q.2.1, 1)
    have hq0 := h7 (q.1, q.2.1, 0)
    rw [hξT_u q.1 q.2.1 1, hηT_u q.1 q.2.1 1, hφXU_u q.1 q.2.1 1,
      hφ_lin.2 q.1 q.2.1 1, hφ_lin.2 q.1 q.2.1 0] at hq1
    rw [hξT_u q.1 q.2.1 0, hηT_u q.1 q.2.1 0, hφ_lin.2 q.1 q.2.1 0] at hq0
    have hdiff : -(γ / b) * (partialU X.phi (q.1, q.2.1, 0) +
        (1 / 2) * partialT X.eta (q.1, q.2.1, 0)) = 0 := by
      linear_combination hq1 - hq0
    have hsum : partialU X.phi (q.1, q.2.1, 0) + (1 / 2) * partialT X.eta (q.1, q.2.1, 0) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (neg_ne_zero.mpr (div_ne_zero hγ hb))
    rw [hφ_lin.1 q.1 q.2.1 q.2.2, hηT_u q.1 q.2.1 q.2.2]
    linarith
  have hφXU : ∀ q, partialX (partialU X.phi) q = 0 := fun q ↦ by
    have hfun : partialU X.phi = fun r ↦ -(1 / 2) * partialT X.eta r := funext hφU_eq
    rw [hfun, partialX_smul, partialX_partialT_eq heta.contDiffAt]
    have h0 : partialT (partialX X.eta) q = 0 := by rw [partialT_def, funext hηX]; simp
    rw [h0, mul_zero]
  have hφ_eq : ∀ q, X.phi q = -(1 / 2) * partialT X.eta q * q.2.2 +
      (b / γ) * partialT X.xi q := fun q ↦ by
    have h7q := h7 q
    rw [hφXU q] at h7q
    have hmul : (γ / b) * X.phi q = -(γ / (2 * b)) * q.2.2 * partialT X.eta q +
        partialT X.xi q := by linear_combination -h7q
    have hmul' := congrArg (fun t ↦ (b / γ) * t) hmul
    have h1 : (b / γ) * ((γ / b) * X.phi q) = X.phi q := by field_simp
    have h2 : (b / γ) * (-(γ / (2 * b)) * q.2.2 * partialT X.eta q + partialT X.xi q) =
        -(1 / 2) * partialT X.eta q * q.2.2 + (b / γ) * partialT X.xi q := by
      field_simp
    linarith
  have hφT_eq : ∀ q, partialT X.phi q =
      -(1 / 2) * partialT (partialT X.eta) q * q.2.2 + (b / γ) * partialT (partialT X.xi) q := by
    intro q
    have hfun : (fun τ ↦ X.phi (q.1, τ, q.2.2)) = fun τ ↦
        -(1 / 2) * partialT X.eta (q.1, τ, q.2.2) * q.2.2 +
          (b / γ) * partialT X.xi (q.1, τ, q.2.2) := by
      ext τ; exact hφ_eq (q.1, τ, q.2.2)
    have hd1 : HasDerivAt (fun τ ↦ -(1 / 2) * partialT X.eta (q.1, τ, q.2.2) * q.2.2)
        (-(1 / 2) * partialT (partialT X.eta) q * q.2.2) q.2.1 := by
      convert ((hasDerivAt_sliceT (hηT_diff q)).const_mul (-(1 / 2))).mul_const q.2.2 using 1
    have hd2 : HasDerivAt (fun τ ↦ (b / γ) * partialT X.xi (q.1, τ, q.2.2))
        ((b / γ) * partialT (partialT X.xi) q) q.2.1 :=
      (hasDerivAt_sliceT (hξT_diff q)).const_mul (b / γ)
    rw [partialT_def, hfun]
    exact (hd1.add hd2).deriv
  have hφX_eq : ∀ q, partialX X.phi q = (b / (2 * γ)) * partialT (partialT X.eta) q := by
    intro q
    have hfun : (fun ξ ↦ X.phi (ξ, q.2.1, q.2.2)) = fun ξ ↦
        -(1 / 2) * partialT X.eta (ξ, q.2.1, q.2.2) * q.2.2 +
          (b / γ) * partialT X.xi (ξ, q.2.1, q.2.2) := by
      ext ξ; exact hφ_eq (ξ, q.2.1, q.2.2)
    have hd1 : HasDerivAt (fun ξ ↦ -(1 / 2) * partialT X.eta (ξ, q.2.1, q.2.2) * q.2.2) 0 q.1 := by
      have h0 : partialX (partialT X.eta) q = 0 := by
        rw [partialX_partialT_eq heta.contDiffAt, partialT_def, funext hηX]; simp
      have hs := ((hasDerivAt_sliceX (hηT_diff q)).const_mul (-(1 / 2))).mul_const q.2.2
      rwa [h0, mul_zero, zero_mul] at hs
    have hd2 : HasDerivAt (fun ξ ↦ (b / γ) * partialT X.xi (ξ, q.2.1, q.2.2))
        ((b / (2 * γ)) * partialT (partialT X.eta) q) q.1 := by
      have h0 : partialX (partialT X.xi) q = (1 / 2) * partialT (partialT X.eta) q := by
        rw [partialX_partialT_eq hxi.contDiffAt, partialT_def, funext hξX_eq]
        exact ((hasDerivAt_sliceT (hηT_diff q)).const_mul (1 / 2)).deriv
      convert (hasDerivAt_sliceX (hξT_diff q)).const_mul (b / γ) using 1
      rw [h0]; ring
    rw [partialX_def, hfun]
    have hsum := (hd1.add hd2).deriv
    rw [zero_add] at hsum
    exact hsum
  have hηTX : ∀ q, partialX (partialT X.eta) q = 0 := fun q ↦ by
    rw [partialX_partialT_eq heta.contDiffAt, partialT_def, funext hηX]; simp
  have hηTT_x : ∀ x t u : ℝ,
      partialT (partialT X.eta) (x, t, u) = partialT (partialT X.eta) (0, t, u) := by
    intro x t u
    rw [partialT_def, partialT_def]
    congr 1; ext τ
    exact eq_at_zero_x_of_partialX_eq_zero hηT_diff hηTX x τ u
  have hφXX : ∀ q, partialX (partialX X.phi) q = 0 := fun q ↦ by
    rw [partialX_def, funext hφX_eq]
    have hconst : (fun τ ↦ (b / (2 * γ)) * partialT (partialT X.eta) (τ, q.2.1, q.2.2)) =
        fun _ ↦ (b / (2 * γ)) * partialT (partialT X.eta) (0, q.2.1, q.2.2) := by
      ext τ; rw [hηTT_x τ q.2.1 q.2.2]
    rw [hconst, deriv_const]
  have h8_u : ∀ u : ℝ, let q := (p.1, p.2.1, u)
      (b ^ 2 / γ) * partialT (partialT X.xi) q +
      ((b / γ) * partialT X.xi q) * deriv f u +
      ((1 / 2) * partialT X.eta q) * (3 * f u - u * deriv f u) = 0 := by
    intro u q
    have h := hdet_all q
    rw [isGrdcDeterminingAt_iff] at h
    have hraw := h.2.2.2.2.2.2.2
    rw [hfg1, hkg1, hkg2, hφXX q, hφT_eq q, hφX_eq q, hφU_eq q, hφ_eq q] at hraw
    dsimp only [fg, hg, kg] at hraw
    calc (b ^ 2 / γ) * partialT (partialT X.xi) q +
        ((b / γ) * partialT X.xi q) * deriv f u +
        ((1 / 2) * partialT X.eta q) * (3 * f u - u * deriv f u)
      _ = b * (-(1 / 2) * partialT (partialT X.eta) q * q.2.2 +
          (b / γ) * partialT (partialT X.xi) q -
          (0 + -(γ / b) * q.2.2) * ((b / (2 * γ)) * partialT (partialT X.eta) q) - 1 / b * 0 -
          0 * X.xi q -
          -(1 / b) * deriv f q.2.2 * (-(1 / 2) * partialT X.eta q * q.2.2 +
            (b / γ) * partialT X.xi q) +
          -(1 / b) * f q.2.2 * (-(1 / 2) * partialT X.eta q - partialT X.eta q)) := by
        dsimp only [q]
        field_simp
        ring
      _ = b * 0 := by rw [hraw]
      _ = 0 := mul_zero b
  have hξTT_u : ∀ u : ℝ,
      partialT (partialT X.xi) (p.1, p.2.1, u) = partialT (partialT X.xi) p := by
    intro u
    rw [partialT_def, partialT_def]
    congr 1; ext τ
    rw [hξT_u p.1 τ u, hξT_u p.1 τ p.2.2]
  have h8_all : ∀ u : ℝ, (b ^ 2 / γ) * partialT (partialT X.xi) p +
      ((b / γ) * partialT X.xi p) * deriv f u +
      ((1 / 2) * partialT X.eta p) * (3 * f u - u * deriv f u) = 0 := by
    intro u
    have hu := h8_u u
    dsimp only at hu
    rw [hξTT_u u, hξT_u p.1 p.2.1 u, hηT_u p.1 p.2.1 u,
      ← hξT_u p.1 p.2.1 p.2.2, ← hηT_u p.1 p.2.1 p.2.2] at hu
    exact hu
  have h8_p : b * (partialT X.phi p + (1 / 2) * partialT (partialT X.eta) p * p.2.2) +
      ((b / γ) * partialT X.xi p) * deriv f p.2.2 +
      (1 / 2) * partialT X.eta p * (3 * f p.2.2 - p.2.2 * deriv f p.2.2) = 0 := by
    have h0 := h8_all p.2.2
    have hid : b * (partialT X.phi p + (1 / 2) * partialT (partialT X.eta) p * p.2.2) =
        (b ^ 2 / γ) * partialT (partialT X.xi) p := by
      rw [hφT_eq p]
      field_simp
      ring
    linarith
  exact ⟨hηX p, hηU p, hξU p, hφUU p, hηT_eq p, hξXX p, hφU_eq p, hφXU p, hφ_eq p, h8_p, h8_all⟩

/-- Case II rigidity: whenever `1`, `f'(u)`, and `3 f(u) - u f'(u)` are linearly independent over
`ℝ`, every `C²` symmetry `X` of `kppEq b γ f` (`b ≠ 0, γ ≠ 0`) has `ξ_x = ξ_t = η_t = φ = 0`
everywhere. -/
theorem isTranslationOnly_kpp_of_nonAffine {b γ : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hnon : ∀ c₀ c₁ c₂ : ℝ,
      (∀ u : ℝ, c₀ + c₁ * deriv f u + c₂ * (3 * f u - u * deriv f u) = 0) →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {X : PointVectorField2D} (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta)
    (hphi : ContDiff ℝ 2 X.phi) (hsym : IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ f)) :
    partialX X.xi = 0 ∧ partialT X.xi = 0 ∧ partialT X.eta = 0 ∧ X.phi = 0 := by
  have hpt : ∀ p : ℝ × ℝ × ℝ,
      partialX X.xi p = 0 ∧ partialT X.xi p = 0 ∧ partialT X.eta p = 0 ∧ X.phi p = 0 := by
    intro p
    rcases kppDetermining_of_isSymmetry hb hγ hf hxi heta hphi hsym p with
      ⟨_, _, _, _, hηT, _, _, _, hφ, _, hpoly⟩
    rcases hnon _ _ _ hpoly with ⟨_, h1, h2⟩
    have hξT0 : partialT X.xi p = 0 := (mul_eq_zero.mp h1).resolve_left (div_ne_zero hb hγ)
    have hηT0 : partialT X.eta p = 0 := by linarith
    have hξX0 : partialX X.xi p = 0 := by linarith
    have hφ0 : X.phi p = 0 := by rw [hφ, hηT0, hξT0]; ring
    exact ⟨hξX0, hξT0, hηT0, hφ0⟩
  exact ⟨funext fun p ↦ (hpt p).1, funext fun p ↦ (hpt p).2.1,
    funext fun p ↦ (hpt p).2.2.1, funext fun p ↦ (hpt p).2.2.2⟩

/-- Under the linear-independence hypothesis of `isTranslationOnly_kpp_of_nonAffine`, every `C²`
symmetry of `kppEq b γ f` (`b ≠ 0, γ ≠ 0`) is a constant linear combination of `∂_t` and `∂_x`. -/
theorem eq_trans_comb_of_isSymmetry_kpp_of_nonAffine {b γ : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hnon : ∀ c₀ c₁ c₂ : ℝ,
      (∀ u : ℝ, c₀ + c₁ * deriv f u + c₂ * (3 * f u - u * deriv f u) = 0) →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {X : PointVectorField2D} (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta)
    (hphi : ContDiff ℝ 2 X.phi) (hsym : IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ f)) :
    X = X.eta (0, 0, 0) • PointVectorField2D.transT +
      X.xi (0, 0, 0) • PointVectorField2D.transX := by
  rcases isTranslationOnly_kpp_of_nonAffine hb hγ hf hnon hxi heta hphi hsym with
    ⟨hξX, hξT, hηT, hφ⟩
  have hξU : ∀ p, partialU X.xi p = 0 := fun p ↦
    (kppDetermining_of_isSymmetry hb hγ hf hxi heta hphi hsym p).2.2.1
  have hηX : ∀ p, partialX X.eta p = 0 := fun p ↦
    (kppDetermining_of_isSymmetry hb hγ hf hxi heta hphi hsym p).1
  have hηU : ∀ p, partialU X.eta p = 0 := fun p ↦
    (kppDetermining_of_isSymmetry hb hγ hf hxi heta hphi hsym p).2.1
  have hξc := eq_const_of_partials_eq_zero (hxi.differentiable (by norm_num))
    (fun p ↦ by rw [hξX]; rfl) (fun p ↦ by rw [hξT]; rfl) hξU
  have hηc := eq_const_of_partials_eq_zero (heta.differentiable (by norm_num))
    hηX (fun p ↦ by rw [hηT]; rfl) hηU
  ext p
  · simp [hξc p]
  · simp [hηc p]
  · simp [hφ]

/-- For the classical logistic reaction `f(u) = u (1 - u)` with `b ≠ 0, γ ≠ 0`, every `C²`
symmetry of the KPP equation satisfies `ξ_x = ξ_t = η_t = φ = 0`. -/
theorem isTranslationOnly_kpp_logistic {b γ : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    {X : PointVectorField2D} (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta)
    (hphi : ContDiff ℝ 2 X.phi)
    (hsym : IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ (fun u ↦ u * (1 - u)))) :
    partialX X.xi = 0 ∧ partialT X.xi = 0 ∧ partialT X.eta = 0 ∧ X.phi = 0 := by
  let f : ℝ → ℝ := fun u ↦ u * (1 - u)
  have hf : Differentiable ℝ f :=
    differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)
  have hderiv : ∀ u : ℝ, deriv f u = 1 - 2 * u := fun u ↦ by
    have hd : HasDerivAt f (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    rw [hd.deriv]; ring
  refine isTranslationOnly_kpp_of_nonAffine hb hγ hf ?_ hxi heta hphi hsym
  intro c₀ c₁ c₂ hall
  have h0 := hall 0
  have h1 := hall 1
  have hm1 := hall (-1)
  simp only [hderiv, f] at h0 h1 hm1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Negative witness: for the classical logistic reaction `f(u) = u (1 - u)` with `b ≠ 0, γ ≠ 0`,
no `C²` symmetry of the KPP equation exists outside the span of `∂_t` and `∂_x`. -/
theorem not_exists_extra_symmetry_kpp_logistic {b γ : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0) :
    ¬ ∃ X : PointVectorField2D, ContDiff ℝ 2 X.xi ∧ ContDiff ℝ 2 X.eta ∧ ContDiff ℝ 2 X.phi ∧
      IsSecondOrderPdeSymmetryOn Set.univ X (kppEq b γ (fun u ↦ u * (1 - u))) ∧
      ¬ ∃ c₁ c₂ : ℝ, X = c₁ • PointVectorField2D.transT + c₂ • PointVectorField2D.transX := by
  rintro ⟨X, hxi, heta, hphi, hsym, hnot⟩
  let f : ℝ → ℝ := fun u ↦ u * (1 - u)
  have hf : Differentiable ℝ f :=
    differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)
  have hderiv : ∀ u : ℝ, deriv f u = 1 - 2 * u := fun u ↦ by
    have hd : HasDerivAt f (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    rw [hd.deriv]; ring
  have heq := eq_trans_comb_of_isSymmetry_kpp_of_nonAffine hb hγ hf
    (fun c₀ c₁ c₂ hall ↦ by
      have h0 := hall 0
      have h1 := hall 1
      have hm1 := hall (-1)
      simp only [hderiv, f] at h0 h1 hm1
      exact ⟨by linarith, by linarith, by linarith⟩)
    hxi heta hphi hsym
  exact hnot ⟨X.eta (0, 0, 0), X.xi (0, 0, 0), heq⟩

/-- Sharpness witness for the `3 f(u) - u f'(u)` term: for cubic reaction `f(u) = c u³`, the
scaling generator `x ∂_x + 2 t ∂_t - u ∂_u` is a symmetry of `kppEq b γ f` for all `b, γ, c`. -/
theorem isSymmetry_kpp_cubic_scaling (b γ c : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ
      (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT -
        PointVectorField2D.scaleU)
      (kppEq b γ (fun u ↦ c * u ^ 3)) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 _ hq
  let X := PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT -
    PointVectorField2D.scaleU
  let f : ℝ → ℝ := fun u ↦ c * u ^ 3
  have hf_diff : DifferentiableAt ℝ f q2.1.2.2 :=
    (differentiableAt_id.pow 3).const_mul c
  have hf_deriv : deriv f q2.1.2.2 = 3 * c * q2.1.2.2 ^ 2 := by
    have hd : HasDerivAt f (3 * c * q2.1.2.2 ^ 2) q2.1.2.2 := by
      convert ((hasDerivAt_pow 3 q2.1.2.2).const_mul c) using 1
      simp; ring
    exact hd.deriv
  have hXxi_c2 : ContDiff ℝ 2 X.xi :=
    (funext fun p ↦ by simp [X] : X.xi = fun p ↦ p.1).symm ▸ contDiff_fst
  have hXeta_c2 : ContDiff ℝ 2 X.eta :=
    (funext fun p ↦ by simp [X] : X.eta = fun p ↦ 2 * p.2.1).symm ▸
      contDiff_const.mul contDiff_snd.fst
  have hXphi_c2 : ContDiff ℝ 2 X.phi :=
    (funext fun p ↦ by simp [X] : X.phi = fun p ↦ -p.2.2).symm ▸ contDiff_snd.snd.neg
  have hp_xi_x : partialX X.xi q2.1 = 1 := by rw [partialX_def]; simp [X]
  have hp_xi_t : partialT X.xi q2.1 = 0 := by rw [partialT_def]; simp [X]
  have hp_xi_u : partialU X.xi q2.1 = 0 := by rw [partialU_def]; simp [X]
  have hp_eta_x : partialX X.eta q2.1 = 0 := by rw [partialX_def]; simp [X]
  have hp_eta_t : partialT X.eta q2.1 = 2 := by
    rw [partialT_def]
    have hfun : (fun τ ↦ X.eta (q2.1.1, τ, q2.1.2.2)) = fun τ ↦ 2 * τ := by
      ext τ; simp [X]
    rw [hfun]
    simp
  have hp_eta_u : partialU X.eta q2.1 = 0 := by rw [partialU_def]; simp [X]
  have hp_phi_x : partialX X.phi q2.1 = 0 := by rw [partialX_def]; simp [X]
  have hp_phi_t : partialT X.phi q2.1 = 0 := by rw [partialT_def]; simp [X]
  have hp_phi_u : partialU X.phi q2.1 = -1 := by rw [partialU_def]; simp [X]
  have hpxx_xi : partialX (partialX X.xi) q2.1 = 0 := by
    have hfun : partialX X.xi = fun _ ↦ 1 := funext fun p ↦ by rw [partialX_def]; simp [X]
    rw [hfun]; simp
  have hpxu_xi : partialX (partialU X.xi) q2.1 = 0 := by
    have hfun : partialU X.xi = fun _ ↦ 0 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  have hpuu_xi : partialU (partialU X.xi) q2.1 = 0 := by
    have hfun : partialU X.xi = fun _ ↦ 0 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  have hpxx_eta : partialX (partialX X.eta) q2.1 = 0 := by
    have hfun : partialX X.eta = fun _ ↦ 0 := funext fun p ↦ by rw [partialX_def]; simp [X]
    rw [hfun]; simp
  have hpxu_eta : partialX (partialU X.eta) q2.1 = 0 := by
    have hfun : partialU X.eta = fun _ ↦ 0 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  have hpuu_eta : partialU (partialU X.eta) q2.1 = 0 := by
    have hfun : partialU X.eta = fun _ ↦ 0 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  have hpxx_phi : partialX (partialX X.phi) q2.1 = 0 := by
    have hfun : partialX X.phi = fun _ ↦ 0 := funext fun p ↦ by rw [partialX_def]; simp [X]
    rw [hfun]; simp
  have hpxu_phi : partialX (partialU X.phi) q2.1 = 0 := by
    have hfun : partialU X.phi = fun _ ↦ -1 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  have hpuu_phi : partialU (partialU X.phi) q2.1 = 0 := by
    have hfun : partialU X.phi = fun _ ↦ -1 := funext fun p ↦ by rw [partialU_def]; simp [X]
    rw [hfun]; simp
  rw [prolong2Action_kppEq_coord b γ hf_diff hXxi_c2 hXeta_c2 hXphi_c2]
  simp only [hp_xi_x, hp_xi_t, hp_xi_u, hp_eta_x, hp_eta_t, hp_eta_u, hp_phi_x, hp_phi_t,
    hp_phi_u, hpxx_xi, hpxu_xi, hpuu_xi, hpxx_eta, hpxu_eta, hpuu_eta, hpxx_phi, hpxu_phi,
    hpuu_phi, hf_deriv]
  have hphi : X.phi q2.1 = -q2.1.2.2 := by simp [X]
  rw [hphi]
  rw [kppEq_def] at hq
  linear_combination -3 * hq

/-- Sharpness witness for the `f'(u)` term: for constant reaction `f(u) = s`, the Galilean
boost `γ t ∂_x + b ∂_u` is a symmetry of `kppEq b γ (fun _ ↦ s)` for all `b, γ, s`. -/
theorem isSymmetry_kpp_const_galilean (b γ s : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ
      ⟨fun p ↦ γ * p.2.1, fun _ ↦ 0, fun _ ↦ b⟩
      (kppEq b γ (fun _ ↦ s)) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 _ _
  let X : PointVectorField2D := ⟨fun p ↦ γ * p.2.1, fun _ ↦ 0, fun _ ↦ b⟩
  have hXxi_c2 : ContDiff ℝ 2 X.xi := contDiff_const.mul contDiff_snd.fst
  have hXeta_c2 : ContDiff ℝ 2 X.eta := contDiff_const
  have hXphi_c2 : ContDiff ℝ 2 X.phi := contDiff_const
  have hp_xi_x : ∀ q, partialX X.xi q = 0 := fun q ↦ by simp [partialX_def, X]
  have hp_xi_u : ∀ q, partialU X.xi q = 0 := fun q ↦ by simp [partialU_def, X]
  have hp_xi_t : partialT X.xi q2.1 = γ := by
    rw [partialT_def]
    have hfun : (fun τ ↦ X.xi (q2.1.1, τ, q2.1.2.2)) = fun τ ↦ γ * τ := rfl
    rw [hfun]
    simp
  have hp_eta_x : ∀ q, partialX X.eta q = 0 := fun q ↦ partialX_zero q
  have hp_eta_t : ∀ q, partialT X.eta q = 0 := fun q ↦ partialT_zero q
  have hp_eta_u : ∀ q, partialU X.eta q = 0 := fun q ↦ partialU_zero q
  have hp_phi_x : ∀ q, partialX X.phi q = 0 := fun q ↦ partialX_const b q
  have hp_phi_t : ∀ q, partialT X.phi q = 0 := fun q ↦ partialT_const b q
  have hp_phi_u : ∀ q, partialU X.phi q = 0 := fun q ↦ partialU_const b q
  have hpxx_xi : partialX (partialX X.xi) q2.1 = 0 := by rw [partialX_def, funext hp_xi_x]; simp
  have hpxu_xi : partialX (partialU X.xi) q2.1 = 0 := by rw [partialX_def, funext hp_xi_u]; simp
  have hpuu_xi : partialU (partialU X.xi) q2.1 = 0 := by rw [partialU_def, funext hp_xi_u]; simp
  have hpxx_eta : partialX (partialX X.eta) q2.1 = 0 := by rw [partialX_def, funext hp_eta_x]; simp
  have hpxu_eta : partialX (partialU X.eta) q2.1 = 0 := by rw [partialX_def, funext hp_eta_u]; simp
  have hpuu_eta : partialU (partialU X.eta) q2.1 = 0 := by rw [partialU_def, funext hp_eta_u]; simp
  have hpxx_phi : partialX (partialX X.phi) q2.1 = 0 := by rw [partialX_def, funext hp_phi_x]; simp
  have hpxu_phi : partialX (partialU X.phi) q2.1 = 0 := by rw [partialX_def, funext hp_phi_u]; simp
  have hpuu_phi : partialU (partialU X.phi) q2.1 = 0 := by rw [partialU_def, funext hp_phi_u]; simp
  rw [prolong2Action_kppEq_coord b γ (differentiableAt_const s) hXxi_c2 hXeta_c2 hXphi_c2]
  simp only [hp_xi_x q2.1, hp_xi_t, hp_xi_u q2.1, hp_eta_x q2.1, hp_eta_t q2.1, hp_eta_u q2.1,
    hp_phi_x q2.1, hp_phi_t q2.1, hp_phi_u q2.1, hpxx_xi, hpxu_xi, hpuu_xi, hpxx_eta, hpxu_eta,
    hpuu_eta, hpxx_phi, hpxu_phi, hpuu_phi, deriv_const']
  have hphi : X.phi q2.1 = b := rfl
  rw [hphi]
  ring

/-! ### 4. Similarity solutions and quadrature reductions -/

/-- Reduced second-order ODE `w''(r) - γ w(r) w'(r) - f(w(r)) = 0` for `∂_t`-invariant
steady-state solutions `u(x, t) = w(x)` of the KPP equation. -/
noncomputable def kppReducedTransT (γ : ℝ) (f : ℝ → ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv w) r - γ * w r * deriv w r - f (w r)

lemma kppReducedTransT_def (γ : ℝ) (f : ℝ → ℝ) (w : ℝ → ℝ) (r : ℝ) :
    kppReducedTransT γ f w r = deriv (deriv w) r - γ * w r * deriv w r - f (w r) := by
  rfl

/-- Every steady-state profile `u(x, t) = w(x)` is a `∂_t`-invariant surface on `ℝ × ℝ`, and
satisfies `kppEq b γ f = 0` at `(x, t)` if and only if `kppReducedTransT γ f w x = 0`. -/
theorem isInvariant_and_kpp_iff_reducedTransT (b γ : ℝ) (f w : ℝ → ℝ) :
    PointVectorField2D.transT.IsInvariantSurfaceOn Set.univ (fun q : ℝ × ℝ ↦ w q.1) ∧
      ∀ x t : ℝ, kppEq b γ f (jet2Ext2D (fun q : ℝ × ℝ ↦ w q.1) x t) = 0 ↔
        kppReducedTransT γ f w x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PointVectorField2D.isInvariantSurfaceOn_iff]
    intro x t _
    have hdt : deriv (fun _ : ℝ ↦ w x) t = 0 := deriv_const t (w x)
    simp [hdt]
  · intro x t
    have hdt : deriv (fun _ : ℝ ↦ w x) t = 0 := deriv_const t (w x)
    rw [kppEq_jet2Ext2D_eq, kppReducedTransT_def]
    simp only [hdt, mul_zero, zero_sub]
    constructor <;> intro h <;> linear_combination -h

/-- First-order autonomous reduction of `kppReducedTransT`: if `w'(y) = F(w(y))` on a
neighborhood of `r`, then `w''(r) = F'(w(r)) F(w(r))` and `kppReducedTransT` reduces to
`F'(w(r)) F(w(r)) - γ w(r) F(w(r)) - f(w(r))`. -/
theorem kppReducedTransT_of_firstOrder {γ : ℝ} {f w F : ℝ → ℝ} {r : ℝ}
    (hw : DifferentiableAt ℝ w r) (hF : DifferentiableAt ℝ F (w r))
    (hode : ∀ᶠ y in 𝓝 r, deriv w y = F (w y)) :
    deriv (deriv w) r = deriv F (w r) * F (w r) ∧
      kppReducedTransT γ f w r = deriv F (w r) * F (w r) - γ * (w r * F (w r)) - f (w r) := by
  have h0 : deriv w r = F (w r) := hode.self_of_nhds
  have h1 : deriv (deriv w) r = deriv (fun y ↦ F (w y)) r := Filter.EventuallyEq.deriv_eq hode
  have h2 : deriv (fun y ↦ F (w y)) r = deriv F (w r) * deriv w r :=
    (hF.hasDerivAt.comp r hw.hasDerivAt).deriv
  have hdd : deriv (deriv w) r = deriv F (w r) * F (w r) := by rw [h1, h2, h0]
  refine ⟨hdd, ?_⟩
  rw [kppReducedTransT_def, hdd, h0]
  ring

/-- Inverse quadrature bridge for the `∂_t`-reduction: if `w'(y) = F(w(y))` on `uIcc r₀ r`
where `F` is continuous and nonzero on `w '' uIcc r₀ r`, then
`∫ s in w r₀..w r, (1 / F s) = r - r₀`. -/
theorem quadrature_of_firstOrder_transT {F w : ℝ → ℝ} {r₀ r : ℝ}
    (hw : ∀ y ∈ Set.uIcc r₀ r, HasDerivAt w (F (w y)) y)
    (hFcont : ContinuousOn F (w '' Set.uIcc r₀ r))
    (hFne : ∀ s ∈ w '' Set.uIcc r₀ r, F s ≠ 0) :
    ∫ s in w r₀..w r, (1 / F s) = r - r₀ := by
  have hw_cont : ContinuousOn w (Set.uIcc r₀ r) :=
    fun y hy ↦ (hw y hy).continuousAt.continuousWithinAt
  have hF_comp_cont : ContinuousOn (fun y ↦ F (w y)) (Set.uIcc r₀ r) :=
    hFcont.comp hw_cont (Set.mapsTo_image w _)
  have hg_cont : ContinuousOn (fun s ↦ 1 / F s) (w '' Set.uIcc r₀ r) :=
    continuousOn_const.div hFcont hFne
  have hsub := intervalIntegral.integral_deriv_smul_comp' hw hF_comp_cont hg_cont
  have hcongr : ∫ y in r₀..r, F (w y) • ((fun s ↦ 1 / F s) ∘ w) y = ∫ _ in r₀..r, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hne : F (w y) ≠ 0 := hFne (w y) (Set.mem_image_of_mem w hy)
    simp [smul_eq_mul, hne]
  rw [← hsub, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Converse quadrature bridge for the `∂_t`-reduction: if `w` is differentiable on an open set
`U ∋ r`, satisfies `∫ s in w r₀..w y, (1 / F s) = y - r₀` on `U` with `F` continuous and nonzero
on an open set `V ⊇ uIcc (w r₀) (w r)`, and `F` solves the reduced first-order ODE at `w(r)`, then
`kppReducedTransT γ f w r = 0`. -/
theorem kppReducedTransT_of_quadrature {γ : ℝ} {f w F : ℝ → ℝ} {U V : Set ℝ} {r₀ r : ℝ}
    (hU : IsOpen U) (hr : r ∈ U) (hV : IsOpen V) (hsub : Set.uIcc (w r₀) (w r) ⊆ V)
    (hFcont : ContinuousOn F V) (hFne : ∀ s ∈ V, F s ≠ 0)
    (hw_diff : ∀ y ∈ U, DifferentiableAt ℝ w y) (hF_diff : DifferentiableAt ℝ F (w r))
    (hquad : ∀ y ∈ U, ∫ s in w r₀..w y, (1 / F s) = y - r₀)
    (hF_ode : deriv F (w r) * F (w r) - γ * (w r * F (w r)) - f (w r) = 0) :
    kppReducedTransT γ f w r = 0 := by
  let g : ℝ → ℝ := fun s ↦ 1 / F s
  have hg_contV : ContinuousOn g V := continuousOn_const.div hFcont hFne
  have hwrV : w r ∈ V := hsub Set.right_mem_uIcc
  have hw_cont : ContinuousAt w r := (hw_diff r hr).continuousAt
  have hmem_nhds : ∀ᶠ y in 𝓝 r, y ∈ U ∧ w y ∈ V ∧ Set.uIcc (w r) (w y) ⊆ V := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (w r) hwrV
    have h1 : ∀ᶠ y in 𝓝 r, y ∈ U := hU.mem_nhds hr
    have h2 : ∀ᶠ y in 𝓝 r, w y ∈ Metric.ball (w r) δ :=
      hw_cont.eventually (Metric.ball_mem_nhds (w r) hδ)
    filter_upwards [h1, h2] with y hyU hyB
    refine ⟨hyU, hball hyB, fun z hz ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hyB ⊢
    obtain ⟨hy1, hy2⟩ := abs_lt.mp hyB
    rcases Set.mem_uIcc.mp hz with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hode : ∀ᶠ y in 𝓝 r, deriv w y = F (w y) := by
    filter_upwards [hmem_nhds] with y ⟨hyU, hyV, hball_sub⟩
    have hsub_y : Set.uIcc (w r₀) (w y) ⊆ V := by
      intro z hz
      have hmin : min (w r₀) (w r) ≤ z ∧ z ≤ max (w r₀) (w r) ∨
          min (w r) (w y) ≤ z ∧ z ≤ max (w r) (w y) := by
        rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hzr : z ≤ w r
          · exact Or.inl ⟨le_trans (min_le_left _ _) h1, le_trans hzr (le_max_right _ _)⟩
          · exact Or.inr ⟨le_trans (min_le_left _ _) (le_of_not_ge hzr),
              le_trans h2 (le_max_right _ _)⟩
        · by_cases hzr : w r ≤ z
          · exact Or.inl ⟨le_trans (min_le_right _ _) hzr, le_trans h2 (le_max_left _ _)⟩
          · exact Or.inr ⟨le_trans (min_le_right _ _) h1,
              le_trans (le_of_not_ge hzr) (le_max_left _ _)⟩
      rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsub ⟨h1, h2⟩
      · exact hball_sub ⟨h1, h2⟩
    have hg_int : IntervalIntegrable g MeasureTheory.volume (w r₀) (w y) :=
      (hg_contV.mono hsub_y).intervalIntegrable
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 (w y)) MeasureTheory.volume := by
      have hm := hg_contV.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
        hV.measurableSet (w y)
      rwa [hV.nhdsWithin_eq hyV] at hm
    have hg_at : ContinuousAt g (w y) := hg_contV.continuousAt (hV.mem_nhds hyV)
    have hG := intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at
    have hcomp := hG.comp y (hw_diff y hyU).hasDerivAt
    have h0 : HasDerivAt (fun τ ↦ τ - r₀) 1 y := (hasDerivAt_id y).sub_const r₀
    have hev : (fun τ ↦ τ - r₀) =ᶠ[𝓝 y] fun τ ↦ ∫ s in w r₀..w τ, g s :=
      (Filter.eventually_of_mem (hU.mem_nhds hyU) hquad).mono fun τ hτ ↦ hτ.symm
    have huniq := (hcomp.congr_of_eventuallyEq hev).unique h0
    have hne : F (w y) ≠ 0 := hFne (w y) hyV
    dsimp only [g] at huniq
    rw [one_div_mul_eq_div, div_eq_iff hne, one_mul] at huniq
    exact huniq
  rw [(kppReducedTransT_of_firstOrder (hw_diff r hr) hF_diff hode).2, hF_ode]

/-- Reduced first-order ODE `w'(r) + (1 / b) f(w(r)) = 0` for `∂_x`-invariant
(spatially homogeneous) solutions `u(x, t) = w(t)` of the KPP equation (`b ≠ 0`). -/
noncomputable def kppReducedTransX (b : ℝ) (f : ℝ → ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv w r + (1 / b) * f (w r)

lemma kppReducedTransX_def (b : ℝ) (f : ℝ → ℝ) (w : ℝ → ℝ) (r : ℝ) :
    kppReducedTransX b f w r = deriv w r + (1 / b) * f (w r) := by
  rfl

/-- Every spatially homogeneous profile `u(x, t) = w(t)` is a `∂_x`-invariant surface on
`ℝ × ℝ`, and for `b ≠ 0` satisfies `kppEq b γ f = 0` at `(x, t)` if and only if
`kppReducedTransX b f w t = 0`. -/
theorem isInvariant_and_kpp_iff_reducedTransX {b : ℝ} (hb : b ≠ 0) (γ : ℝ) (f w : ℝ → ℝ) :
    PointVectorField2D.transX.IsInvariantSurfaceOn Set.univ (fun q : ℝ × ℝ ↦ w q.2) ∧
      ∀ x t : ℝ, kppEq b γ f (jet2Ext2D (fun q : ℝ × ℝ ↦ w q.2) x t) = 0 ↔
        kppReducedTransX b f w t = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PointVectorField2D.isInvariantSurfaceOn_iff]
    intro x t _
    have hdx : deriv (fun _ : ℝ ↦ w t) x = 0 := deriv_const x (w t)
    simp [hdx]
  · intro x t
    have hdx : deriv (fun _ : ℝ ↦ w t) x = 0 := deriv_const x (w t)
    have hdxx : deriv (fun ξ ↦ deriv (fun _ : ℝ ↦ w t) ξ) x = 0 := by
      have h0 : (fun ξ : ℝ ↦ deriv (fun _ : ℝ ↦ w t) ξ) = fun _ ↦ 0 :=
        funext fun ξ ↦ deriv_const ξ (w t)
      rw [h0, deriv_const]
    rw [kppEq_jet2Ext2D_eq, kppReducedTransX_def]
    simp only [hdx, hdxx, mul_zero, sub_zero, add_zero]
    have hmul : b * deriv w t + f (w t) = b * (deriv w t + 1 / b * f (w t)) := by
      field_simp
    rw [hmul, mul_eq_zero]
    exact or_iff_right hb

/-- Repaired quadrature solution for `kppReducedTransX`: if `b ≠ 0`, `f` is continuous and
nonzero on `w '' uIcc t₀ t`, and `w'(τ) = -(1 / b) f(w(τ))` on `uIcc t₀ t`, then
`t + ∫ s in w t₀..w t, (b / f s) - t₀ = 0`. -/
theorem quadrature_of_kppReducedTransX {b : ℝ} (hb : b ≠ 0) {f w : ℝ → ℝ} {t₀ t : ℝ}
    (hw : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt w (-(1 / b) * f (w τ)) τ)
    (hfcont : ContinuousOn f (w '' Set.uIcc t₀ t))
    (hfne : ∀ s ∈ w '' Set.uIcc t₀ t, f s ≠ 0) :
    t + (∫ s in w t₀..w t, b / f s) - t₀ = 0 := by
  have hw_cont : ContinuousOn w (Set.uIcc t₀ t) :=
    fun τ hτ ↦ (hw τ hτ).continuousAt.continuousWithinAt
  have hcomp_cont : ContinuousOn (fun τ ↦ -(1 / b) * f (w τ)) (Set.uIcc t₀ t) :=
    continuousOn_const.mul (hfcont.comp hw_cont (Set.mapsTo_image w _))
  have hg_cont : ContinuousOn (fun s ↦ b / f s) (w '' Set.uIcc t₀ t) :=
    continuousOn_const.div hfcont hfne
  have hsub := intervalIntegral.integral_deriv_smul_comp' hw hcomp_cont hg_cont
  have hcongr : ∫ τ in t₀..t, (-(1 / b) * f (w τ)) • ((fun s ↦ b / f s) ∘ w) τ =
      ∫ _ in t₀..t, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hne : f (w τ) ≠ 0 := hfne (w τ) (Set.mem_image_of_mem w hτ)
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp
  rw [← hsub, hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Wrapper for `quadrature_of_kppReducedTransX` taking `DifferentiableAt` and
`kppReducedTransX b f w τ = 0` on `uIcc t₀ t`. -/
theorem quadrature_of_kppReducedTransX_eq_zero {b : ℝ} (hb : b ≠ 0) {f w : ℝ → ℝ} {t₀ t : ℝ}
    (hw : ∀ τ ∈ Set.uIcc t₀ t, DifferentiableAt ℝ w τ)
    (hode : ∀ τ ∈ Set.uIcc t₀ t, kppReducedTransX b f w τ = 0)
    (hfcont : ContinuousOn f (w '' Set.uIcc t₀ t))
    (hfne : ∀ s ∈ w '' Set.uIcc t₀ t, f s ≠ 0) :
    t + (∫ s in w t₀..w t, b / f s) - t₀ = 0 := by
  refine quadrature_of_kppReducedTransX hb (fun τ hτ ↦ ?_) hfcont hfne
  have hτ0 := hode τ hτ
  rw [kppReducedTransX_def] at hτ0
  have h0 : deriv w τ = -(1 / b) * f (w τ) := by linarith
  exact h0 ▸ (hw τ hτ).hasDerivAt

/-- Converse quadrature theorem for `kppReducedTransX`: if `b ≠ 0`, `w` is differentiable at `t`,
`f` is continuous and nonzero on an open set `V ⊇ uIcc (w t₀) (w t)`, and
`τ + ∫ s in w t₀..w τ, (b / f s) - t₀ = 0` holds on an open neighborhood `U` of `t`, then
`kppReducedTransX b f w t = 0`. -/
theorem kppReducedTransX_of_quadrature {b : ℝ} (hb : b ≠ 0) {f w : ℝ → ℝ} {U V : Set ℝ}
    {t₀ t : ℝ} (hU : IsOpen U) (ht : t ∈ U) (hV : IsOpen V)
    (hsub : Set.uIcc (w t₀) (w t) ⊆ V) (hfcont : ContinuousOn f V)
    (hfne : ∀ s ∈ V, f s ≠ 0) (hw : DifferentiableAt ℝ w t)
    (hquad : ∀ τ ∈ U, τ + (∫ s in w t₀..w τ, b / f s) - t₀ = 0) :
    kppReducedTransX b f w t = 0 := by
  let g : ℝ → ℝ := fun s ↦ b / f s
  have hwtV : w t ∈ V := hsub Set.right_mem_uIcc
  have hg_contV : ContinuousOn g V := continuousOn_const.div hfcont hfne
  have hg_int : IntervalIntegrable g MeasureTheory.volume (w t₀) (w t) :=
    (hg_contV.mono hsub).intervalIntegrable
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 (w t)) MeasureTheory.volume := by
    have hm := hg_contV.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
      hV.measurableSet (w t)
    rwa [hV.nhdsWithin_eq hwtV] at hm
  have hg_at : ContinuousAt g (w t) := hg_contV.continuousAt (hV.mem_nhds hwtV)
  have hG := intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at
  have hcomp : HasDerivAt (fun τ ↦ τ + (∫ s in w t₀..w τ, g s) - t₀)
      (1 + g (w t) * deriv w t) t :=
    ((hasDerivAt_id t).add (hG.comp t hw.hasDerivAt)).sub_const t₀
  have hconst : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] fun τ ↦ τ + (∫ s in w t₀..w τ, g s) - t₀ :=
    (Filter.eventually_of_mem (hU.mem_nhds ht) hquad).mono fun τ hτ ↦ hτ.symm
  have h0 : 1 + (b / f (w t)) * deriv w t = 0 :=
    (hcomp.congr_of_eventuallyEq hconst).unique (hasDerivAt_const t (0 : ℝ))
  have hne : f (w t) ≠ 0 := hfne (w t) hwtV
  rw [kppReducedTransX_def]
  have hmul : (b / f (w t)) * (deriv w t + 1 / b * f (w t)) = 0 := by
    have heq : (b / f (w t)) * (deriv w t + 1 / b * f (w t)) =
        1 + (b / f (w t)) * deriv w t := by
      field_simp
      ring
    rw [heq, h0]
  exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hb hne)

/-- Counterexample refuting the sign of the quadrature integral printed in the source paper for
`Y = ∂_x`: with `b = 1` and `f ≡ 1`, `w(t) = t + c₂` satisfies `t - ∫_0^{w(t)} (1/1) dc₁ + c₂ = 0`,
yet `kppReducedTransX 1 (fun _ ↦ 1) w t = 2 ≠ 0` (and `u(x, t) = t + c₂` fails `kppEq`). -/
theorem not_kppReducedTransX_of_paperSign (γ c₂ : ℝ) :
    (∀ t : ℝ, t - (∫ _ in (0 : ℝ)..(t + c₂), (1 : ℝ) / 1) + c₂ = 0) ∧
      (∀ t : ℝ, kppReducedTransX 1 (fun _ ↦ 1) (fun τ ↦ τ + c₂) t = 2 ∧
        kppReducedTransX 1 (fun _ ↦ 1) (fun τ ↦ τ + c₂) t ≠ 0) ∧
      (∀ x t : ℝ, kppEq 1 γ (fun _ ↦ 1)
        (jet2Ext2D (fun q : ℝ × ℝ ↦ q.2 + c₂) x t) = 2) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · simp [intervalIntegral.integral_const]
  · have hder : deriv (fun τ : ℝ ↦ τ + c₂) t = 1 :=
      ((hasDerivAt_id t).add_const c₂).deriv
    have hkpp : kppReducedTransX 1 (fun _ ↦ 1) (fun τ ↦ τ + c₂) t = 2 := by
      rw [kppReducedTransX_def, hder]
      norm_num
    exact ⟨hkpp, by rw [hkpp]; norm_num⟩
  · have hdx : deriv (fun _ : ℝ ↦ t + c₂) x = 0 := deriv_const x _
    have hdt : deriv (fun τ : ℝ ↦ τ + c₂) t = 1 :=
      ((hasDerivAt_id t).add_const c₂).deriv
    rw [kppEq_jet2Ext2D_eq]
    simp [hdx, hdt]
    norm_num

end Papers.arxiv_1007_1113
