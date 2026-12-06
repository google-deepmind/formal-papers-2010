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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Special-Case Group Classifications for the G-RDC Equation

Formalization of the four special-case Lie point symmetry classifications (Cases A, B, C, and D)
for the `(1+1)`-dimensional generalized reaction-diffusion-convection (G-RDC) equation
`u_t = (f(x, u) u_x)_x + h(x, u) u_x + k(x, u)` from `arXiv:1007.1113v1` (with full necessity,
exhaustiveness, and uniqueness theorems proved in `SpecialCasesClassification.lean`):

* **Case A** (`f(x, u) = x / u`, `h(x, u) = -2 / u`, `k(x, u) = a u + b` on
  `domainA = {p | 0 < p.1 ∧ p.2.2 ≠ 0}`): repaired generators `caseAX1Repaired`
  (`e^{a t} ∂_t + a u e^{a t} ∂_u`, valid for all `a, b`), `caseAX1A0` (`t ∂_t + u ∂_u` for
  `a = 0`), `caseAX2` (`∂_t`), and `caseAX3Repaired` (`x ∂_x - u ∂_u`, valid when `b = 0`);
  linear combinations; counterexamples for the paper's `caseAX1Paper`, `caseAX3Paper`, and
  `caseAX3Repaired` when `b ≠ 0`; and the necessary determining constraints for arbitrary `C²`
  symmetries on `domainA`.
* **Case B** (`f(x, u) = a x⁴ u`, `h(x, u) = b x / u`, `k(x, u) = x u` on
  `domainB = {p | p.2.2 ≠ 0}`): symmetry generators `caseBX1` (`-t ∂_t + x ∂_x - u ∂_u`),
  `caseBX2` (`∂_t`), and arbitrary linear combinations `caseB_comb`.
* **Case C** (`f(x, u) = a x exp(-u / b)`, `h(x, u) = x u`): `caseCX2` (`∂_t`) for both
  `caseCKPaper` and `caseCKRepaired`; counterexample `not_isSymmetry_caseCX1_paper` showing
  `caseCX1` fails for `k(x, u) = c - b u` (`b ≠ 0`); and repaired symmetries
  `isSymmetry_caseCX1_repaired` and `isSymmetry_caseC_repaired_comb` for `k(x, u) = c + b u`.
* **Case D** (`f(x, u) = a x² u`, `h(x, u) = x u`, `k(x, u) = u`): symmetry generators `caseDX1`
  (`∂_t`), `caseDX2` (`x ∂_x`), the missed third symmetry `caseDX3` (`e^{-t} ∂_t + u e^{-t} ∂_u`,
  excluded by Eq. (2.6)'s `φ_u = η_t` restriction), linear combinations `isSymmetry_caseD_comb3`,
  and on `{p | 0 < p.1}` when `a = -1`, the fourth symmetry `caseDX4` (`x ln x ∂_x + 2 u ∂_u`).

## Main declarations

* Case A: `domainA`, `isOpen_domainA`, `caseAF`, `caseAH`, `caseAK`, `caseAX1Repaired`,
  `caseAX1A0`, `caseAX2`, `caseAX3Repaired`, `caseAX1Paper`, `caseAX3Paper`,
  `isSymmetry_caseAX1_repaired`, `isSymmetry_caseAX1_a0`, `isSymmetry_caseAX2`,
  `isSymmetry_caseAX3_repaired`, `isSymmetry_caseA_comb`, `isSymmetry_caseA_comb_of_b_eq_zero`,
  `not_isSymmetry_caseAX1_paper`, `not_isSymmetry_caseAX3_paper`,
  `not_isSymmetry_caseAX3_repaired_of_b_ne_zero`, `caseA_symmetry_constraints`.
* Case B: `domainB`, `isOpen_domainB`, `caseBF`, `caseBH`, `caseBK`, `caseBX1`, `caseBX2`,
  `isSymmetry_caseBX1`, `isSymmetry_caseBX2`, `isSymmetry_caseB_comb`.
* Case C: `caseCF`, `caseCH`, `caseCKPaper`, `caseCKRepaired`, `caseCX1`, `caseCX2`,
  `isSymmetry_caseCX2_paper`, `isSymmetry_caseCX2_repaired`, `not_isSymmetry_caseCX1_paper`,
  `isSymmetry_caseCX1_repaired`, `isSymmetry_caseC_repaired_comb`.
* Case D: `caseDF`, `caseDH`, `caseDK`, `caseDX1`, `caseDX2`, `caseDX3`, `caseDX4`,
  `isSymmetry_caseDX1`, `isSymmetry_caseDX2`, `isSymmetry_caseDX3`,
  `not_isRestrictedGrdcDeterminingAt_caseDX3`, `isSymmetry_caseD_comb`,
  `isSymmetry_caseD_comb3`, `isSymmetry_caseDX4`, `not_isRestrictedGrdcDeterminingAt_caseDX4`.

## Source correspondence

* `EG.tex`, Section 3 (Cases A, B, C, and D; see also `SpecialCasesClassification.lean` for
  necessity, exhaustiveness, and uniqueness of each symmetry algebra).

## Formalization notes

* `EG.tex` (`arXiv:1007.1113v1`), Section 3, Case A: the printed generator
  `X₁ = e^{a t} ∂_t + a e^{a t} ∂_u` omits the factor `u` in the `∂_u` component (repaired by
  `caseAX1Repaired`), and the printed third generator `X₃ = √x ∂_x` is not a symmetry (nor is
  its corrected counterpart `x ∂_x - u ∂_u` when `b ≠ 0`). When `a = 0`, `caseAX1Repaired 0`
  degenerates to `∂_t`, while `caseAX1A0 = t ∂_t + u ∂_u` is a genuine independent symmetry.
* `EG.tex` (`arXiv:1007.1113v1`), Section 3, Case C: for `k(x, u) = c - b u` (`b ≠ 0`),
  `X₁ = -(1/b) x e^{b t} ∂_x + e^{b t} ∂_u` fails the determining system with constant-term
  residual `2 b e^{b t}`, whereas `k(x, u) = c + b u` restores `X₁` as a symmetry (note `EG.tex`
  also prints `-c₂/c` in the intermediate `ξ` formula before writing `-1/b` in `X₁`).
* `EG.tex` (`arXiv:1007.1113v1`), Section 3, Case D: besides `∂_t` and `x ∂_x`, Case D admits a
  third global symmetry `caseDX3 = e^{-t} ∂_t + u e^{-t} ∂_u` for every `a` (excluded by
  Eq. (2.6)'s `φ_u = η_t` restriction), and on `{x > 0}` when `a = -1` a fourth symmetry
  `caseDX4 = x ln x ∂_x + 2 u ∂_u`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-! ### Private calculus, smoothness, and symmetry helpers -/

section Helpers

private lemma eq_of_deriv_eq_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ τ ∈ Set.Icc a b, DifferentiableAt ℝ g τ)
    (hd : ∀ τ ∈ Set.Icc a b, deriv g τ = 0) : g a = g b := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
    (fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hg τ (Set.Ioo_subset_Icc_self hτ)).differentiableWithinAt)
  have h0 : (g b - g a) / (b - a) = 0 := by rw [← hslope, hd c (Set.Ioo_subset_Icc_self hc)]
  linarith [(div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')]
private lemma eq_of_deriv_eq_zero_uIcc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ τ ∈ Set.uIcc a b, DifferentiableAt ℝ g τ)
    (hd : ∀ τ ∈ Set.uIcc a b, deriv g τ = 0) : g a = g b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have hsub : Set.Icc a b ⊆ Set.uIcc a b := by rw [Set.uIcc_of_le hab.le]
    exact eq_of_deriv_eq_zero_Icc hab (fun τ h ↦ hg τ (hsub h)) (fun τ h ↦ hd τ (hsub h))
  · rfl
  · have hsub : Set.Icc b a ⊆ Set.uIcc a b := by rw [Set.uIcc_of_ge hab.le]
    exact (eq_of_deriv_eq_zero_Icc hab (fun τ h ↦ hg τ (hsub h)) (fun τ h ↦ hd τ (hsub h))).symm
private lemma contDiffAt_comb2 {U : Set (ℝ × ℝ × ℝ)} {X Y : PointVectorField2D} (c₁ c₂ : ℝ)
    (hXxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p) (hYxi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.xi p)
    (hXeta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p) (hYeta : ∀ p ∈ U, ContDiffAt ℝ 2 Y.eta p)
    (hXphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) (hYphi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.phi p) :
    (∀ p ∈ U, ContDiffAt ℝ 2 (c₁ • X + c₂ • Y).xi p) ∧
    (∀ p ∈ U, ContDiffAt ℝ 2 (c₁ • X + c₂ • Y).eta p) ∧
    (∀ p ∈ U, ContDiffAt ℝ 2 (c₁ • X + c₂ • Y).phi p) :=
  ⟨fun p hp ↦ (show (c₁ • X + c₂ • Y).xi = fun q ↦ c₁ * X.xi q + c₂ * Y.xi q from by
      ext; simp).symm ▸ (contDiffAt_const.mul (hXxi p hp)).add (contDiffAt_const.mul (hYxi p hp)),
   fun p hp ↦ (show (c₁ • X + c₂ • Y).eta = fun q ↦ c₁ * X.eta q + c₂ * Y.eta q from by
      ext; simp).symm ▸ (contDiffAt_const.mul (hXeta p hp)).add (contDiffAt_const.mul (hYeta p hp)),
   fun p hp ↦ (show (c₁ • X + c₂ • Y).phi = fun q ↦ c₁ * X.phi q + c₂ * Y.phi q from by
      ext; simp).symm ▸ (contDiffAt_const.mul (hXphi p hp)).add (contDiffAt_const.mul (hYphi p hp))⟩
private lemma isSymmetry_comb2 {U : Set (ℝ × ℝ × ℝ)} {Δ : Jet2Pt2D → ℝ}
    {X Y : PointVectorField2D} (c₁ c₂ : ℝ)
    (hX : IsSecondOrderPdeSymmetryOn U X Δ) (hY : IsSecondOrderPdeSymmetryOn U Y Δ)
    (hXxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p) (hYxi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.xi p)
    (hXeta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p) (hYeta : ∀ p ∈ U, ContDiffAt ℝ 2 Y.eta p)
    (hXphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) (hYphi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.phi p) :
    IsSecondOrderPdeSymmetryOn U (c₁ • X + c₂ • Y) Δ :=
  IsSecondOrderPdeSymmetryOn.add (hX.smul c₁) (hY.smul c₂)
    (fun p hp ↦ (funext (PointVectorField2D.smul_xi c₁ X)).symm ▸
      contDiffAt_const.mul (hXxi p hp))
    (fun p hp ↦ (funext (PointVectorField2D.smul_xi c₂ Y)).symm ▸
      contDiffAt_const.mul (hYxi p hp))
    (fun p hp ↦ (funext (PointVectorField2D.smul_eta c₁ X)).symm ▸
      contDiffAt_const.mul (hXeta p hp))
    (fun p hp ↦ (funext (PointVectorField2D.smul_eta c₂ Y)).symm ▸
      contDiffAt_const.mul (hYeta p hp))
    (fun p hp ↦ (funext (PointVectorField2D.smul_phi c₁ X)).symm ▸
      contDiffAt_const.mul (hXphi p hp))
    (fun p hp ↦ (funext (PointVectorField2D.smul_phi c₂ Y)).symm ▸
      contDiffAt_const.mul (hYphi p hp))
private lemma partial_zero_fns :
    partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧ partialT (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧
    partialU (0 : ℝ × ℝ × ℝ → ℝ) = 0 :=
  ⟨funext fun _ ↦ partialX_zero _, funext fun _ ↦ partialT_zero _,
    funext fun _ ↦ partialU_zero _⟩
private lemma contDiffAt_transT (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 PointVectorField2D.transT.xi p ∧
    ContDiffAt ℝ 2 PointVectorField2D.transT.eta p ∧
    ContDiffAt ℝ 2 PointVectorField2D.transT.phi p :=
  ⟨(funext PointVectorField2D.transT_xi).symm ▸ contDiffAt_const,
   (funext PointVectorField2D.transT_eta).symm ▸ contDiffAt_const,
   (funext PointVectorField2D.transT_phi).symm ▸ contDiffAt_const⟩
private lemma contDiffAt_scaleX (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 PointVectorField2D.scaleX.xi p ∧
    ContDiffAt ℝ 2 PointVectorField2D.scaleX.eta p ∧
    ContDiffAt ℝ 2 PointVectorField2D.scaleX.phi p :=
  ⟨(funext PointVectorField2D.scaleX_xi).symm ▸ contDiffAt_fst,
   (funext PointVectorField2D.scaleX_eta).symm ▸ contDiffAt_const,
   (funext PointVectorField2D.scaleX_phi).symm ▸ contDiffAt_const⟩
private lemma isSymmetry_grdc_transT {U : Set (ℝ × ℝ × ℝ)} {f h k : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2)) :
    IsSecondOrderPdeSymmetryOn U PointVectorField2D.transT (grdcDelta f h k) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted hU hf hh hk
    (fun p _ ↦ (contDiffAt_transT p).1) (fun p _ ↦ (contDiffAt_transT p).2.1)
    (fun p _ ↦ (contDiffAt_transT p).2.2) fun p _ ↦ ?_
  simp [show PointVectorField2D.transT.xi = 0 from funext PointVectorField2D.transT_xi,
    show PointVectorField2D.transT.eta = fun _ ↦ 1 from funext PointVectorField2D.transT_eta,
    show PointVectorField2D.transT.phi = 0 from funext PointVectorField2D.transT_phi,
    partial_zero_fns.1]

private lemma partial1_mul_coords (q : ℝ × ℝ) :
    partial1 (fun z : ℝ × ℝ ↦ z.1 * z.2) q = q.2 := by
  rw [partial1_def]; dsimp only; rw [((hasDerivAt_id' q.1).mul_const q.2).deriv]; ring
private lemma partial2_mul_coords (q : ℝ × ℝ) :
    partial2 (fun z : ℝ × ℝ ↦ z.1 * z.2) q = q.1 := by
  rw [partial2_def]; dsimp only; rw [((hasDerivAt_id' q.2).const_mul q.1).deriv]; ring
private lemma differentiableAt_mul_coords (q : ℝ × ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 * z.2) q :=
  differentiableAt_fst.fun_mul differentiableAt_snd
private lemma partial1_polyF (a : ℝ) (n : ℕ) (q : ℝ × ℝ) :
    partial1 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2) q = a * (n * q.1 ^ (n - 1)) * q.2 := by
  rw [partial1_def]; dsimp only; rw [(((hasDerivAt_pow n q.1).const_mul a).mul_const q.2).deriv]
private lemma partial2_polyF (a : ℝ) (n : ℕ) (q : ℝ × ℝ) :
    partial2 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2) q = a * q.1 ^ n := by
  rw [partial2_def]; dsimp only; rw [((hasDerivAt_id' q.2).const_mul (a * q.1 ^ n)).deriv]; ring
private lemma partial1_partial2_polyF (a : ℝ) (n : ℕ) (q : ℝ × ℝ) :
    partial1 (partial2 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2)) q = a * (n * q.1 ^ (n - 1)) := by
  rw [show partial2 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2) = fun z : ℝ × ℝ ↦ a * z.1 ^ n from
    funext (partial2_polyF a n), partial1_def]; dsimp only
  rw [((hasDerivAt_pow n q.1).const_mul a).deriv]
private lemma partial2_partial2_polyF (a : ℝ) (n : ℕ) (q : ℝ × ℝ) :
    partial2 (partial2 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2)) q = 0 := by
  rw [show partial2 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2) = fun z : ℝ × ℝ ↦ a * z.1 ^ n from
    funext (partial2_polyF a n), partial2_def]; simp
private lemma partial1_partial1_polyF (a : ℝ) (n : ℕ) (q : ℝ × ℝ) :
    partial1 (partial1 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2)) q =
      a * n * ((n - 1 : ℕ) * q.1 ^ (n - 2)) * q.2 := by
  rw [show partial1 (fun z : ℝ × ℝ ↦ a * z.1 ^ n * z.2) =
    fun z : ℝ × ℝ ↦ a * (n * z.1 ^ (n - 1)) * z.2 from funext (partial1_polyF a n), partial1_def]
  dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ a * (n * τ ^ (n - 1)) * q.2)
      (a * (n * ((n - 1 : ℕ) * q.1 ^ (n - 1 - 1))) * q.2) q.1 := by
    simpa [mul_assoc] using (((hasDerivAt_pow (n - 1) q.1).const_mul (a * n)).mul_const q.2)
  rw [hd.deriv]; simp only [Nat.sub_sub]; ring

end Helpers

/-! ### 1. Case A: `f(x, u) = x / u`, `h(x, u) = -2 / u`, `k(x, u) = a u + b` -/

section CaseA

/-- Open domain `{ (x, t, u) | x > 0 ∧ u ≠ 0 }` for Case A. -/
def domainA : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.2.2 ≠ 0}
lemma domainA_def : domainA = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.2.2 ≠ 0} := by rfl
@[simp, grind =]
lemma mem_domainA_iff (p : ℝ × ℝ × ℝ) : p ∈ domainA ↔ 0 < p.1 ∧ p.2.2 ≠ 0 := Iff.rfl
/-- `domainA` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_domainA : IsOpen domainA :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
/-- Diffusion coefficient `f(x, u) = x u⁻¹` for Case A. -/
noncomputable def caseAF (q : ℝ × ℝ) : ℝ := q.1 * q.2⁻¹
/-- Convection coefficient `h(x, u) = -2 / u` for Case A. -/
noncomputable def caseAH (q : ℝ × ℝ) : ℝ := -2 / q.2
/-- Reaction coefficient `k(x, u) = a u + b` for Case A. -/
noncomputable def caseAK (a b : ℝ) (q : ℝ × ℝ) : ℝ := a * q.2 + b
lemma caseAF_def (q : ℝ × ℝ) : caseAF q = q.1 * q.2⁻¹ := by rfl
lemma caseAH_def (q : ℝ × ℝ) : caseAH q = -2 / q.2 := by rfl
lemma caseAK_def (a b : ℝ) (q : ℝ × ℝ) : caseAK a b q = a * q.2 + b := by rfl
/-- Repaired first symmetry generator `e^{a t} ∂_t + a u e^{a t} ∂_u` for Case A. -/
noncomputable def caseAX1Repaired (a : ℝ) : PointVectorField2D :=
  ⟨0, fun p ↦ Real.exp (a * p.2.1), fun p ↦ a * p.2.2 * Real.exp (a * p.2.1)⟩
/-- Additional scaling-in-`(t, u)` symmetry generator `t ∂_t + u ∂_u` for Case A when `a = 0`. -/
def caseAX1A0 : PointVectorField2D := PointVectorField2D.scaleT + PointVectorField2D.scaleU
/-- Second symmetry generator `∂_t` for Case A. -/
def caseAX2 : PointVectorField2D := PointVectorField2D.transT
/-- Repaired third symmetry generator `x ∂_x - u ∂_u` for Case A (`b = 0`). -/
def caseAX3Repaired : PointVectorField2D :=
  PointVectorField2D.scaleX - PointVectorField2D.scaleU
/-- Printed first generator `e^{a t} ∂_t + a e^{a t} ∂_u` (missing the factor `u`). -/
noncomputable def caseAX1Paper (a : ℝ) : PointVectorField2D :=
  ⟨0, fun p ↦ Real.exp (a * p.2.1), fun p ↦ a * Real.exp (a * p.2.1)⟩
/-- Printed third generator `√x ∂_x` for Case A. -/
noncomputable def caseAX3Paper : PointVectorField2D := ⟨fun p ↦ Real.sqrt p.1, 0, 0⟩
lemma caseAX1Repaired_def (a : ℝ) :
    caseAX1Repaired a =
      ⟨0, fun p ↦ Real.exp (a * p.2.1), fun p ↦ a * p.2.2 * Real.exp (a * p.2.1)⟩ := by rfl
lemma caseAX1A0_def :
    caseAX1A0 = PointVectorField2D.scaleT + PointVectorField2D.scaleU := by rfl
lemma caseAX1Paper_def (a : ℝ) :
    caseAX1Paper a =
      ⟨0, fun p ↦ Real.exp (a * p.2.1), fun p ↦ a * Real.exp (a * p.2.1)⟩ := by rfl
lemma caseAX2_def : caseAX2 = PointVectorField2D.transT := by rfl
lemma caseAX3Repaired_def :
    caseAX3Repaired = PointVectorField2D.scaleX - PointVectorField2D.scaleU := by rfl
lemma caseAX3Paper_def :
    caseAX3Paper = ⟨fun p ↦ Real.sqrt p.1, 0, 0⟩ := by rfl

section CaseAHelpers
private lemma isOpen_uNeZero : IsOpen {q : ℝ × ℝ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
private lemma caseAF_ne_zero {q : ℝ × ℝ} (hx : q.1 ≠ 0) (hu : q.2 ≠ 0) :
    caseAF q ≠ 0 := mul_ne_zero hx (inv_ne_zero hu)
private lemma contDiffAt_caseAF {q : ℝ × ℝ} (hu : q.2 ≠ 0) : ContDiffAt ℝ 2 caseAF q :=
  contDiffAt_fst.mul (contDiffAt_snd.inv hu)
private lemma differentiableAt_caseAH {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    DifferentiableAt ℝ caseAH q := by
  change DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ -2 * z.2⁻¹) q
  exact (differentiableAt_const (-2)).fun_mul (differentiableAt_snd.fun_inv hu)
private lemma differentiableAt_caseAK (a b : ℝ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (caseAK a b) q :=
  ((differentiableAt_const a).fun_mul differentiableAt_snd).fun_add (differentiableAt_const b)
private lemma partial1_caseAF (q : ℝ × ℝ) : partial1 caseAF q = q.2⁻¹ := by
  rw [partial1_def]; change deriv (fun τ : ℝ ↦ τ * q.2⁻¹) q.1 = _
  rw [((hasDerivAt_id' q.1).mul_const q.2⁻¹).deriv]; ring
private lemma partial2_caseAF {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial2 caseAF q = -q.1 * (q.2 ^ 2)⁻¹ := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ q.1 * τ⁻¹) q.2 = _
  rw [((hasDerivAt_inv hu).const_mul q.1).deriv]; ring
private lemma partial1_partial1_caseAF (q : ℝ × ℝ) : partial1 (partial1 caseAF) q = 0 := by
  rw [show partial1 caseAF = fun z : ℝ × ℝ ↦ z.2⁻¹ from funext partial1_caseAF, partial1_def]; simp
private lemma partial1_partial2_caseAF {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial1 (partial2 caseAF) q = -(q.2 ^ 2)⁻¹ := by
  have hev : partial2 caseAF =ᶠ[𝓝 q] fun z : ℝ × ℝ ↦ -z.1 * (z.2 ^ 2)⁻¹ :=
    Filter.eventually_of_mem (isOpen_uNeZero.mem_nhds hu) fun _ hz ↦ partial2_caseAF hz
  rw [partial1_congr_nhds hev, partial1_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -τ * (q.2 ^ 2)⁻¹) (-1 * (q.2 ^ 2)⁻¹) q.1 := by
    simpa using (hasDerivAt_id' q.1).neg.mul_const (q.2 ^ 2)⁻¹
  rw [hd.deriv]; ring
private lemma partial2_partial2_caseAF {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial2 (partial2 caseAF) q = 2 * q.1 / q.2 ^ 3 := by
  have hev : partial2 caseAF =ᶠ[𝓝 q] fun z : ℝ × ℝ ↦ -z.1 * (z.2 ^ 2)⁻¹ :=
    Filter.eventually_of_mem (isOpen_uNeZero.mem_nhds hu) fun _ hz ↦ partial2_caseAF hz
  rw [partial2_congr_nhds hev, partial2_def]; dsimp only
  rw [(((hasDerivAt_pow 2 q.2).fun_inv (pow_ne_zero 2 hu)).const_mul (-q.1)).deriv]
  push_cast; field_simp
private lemma partial1_caseAH (q : ℝ × ℝ) : partial1 caseAH q = 0 := by
  rw [partial1_def]; simp [caseAH_def]
private lemma partial2_caseAH {q : ℝ × ℝ} (hu : q.2 ≠ 0) : partial2 caseAH q = 2 / q.2 ^ 2 := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ -2 / τ) q.2 = _
  rw [((hasDerivAt_const q.2 (-2 : ℝ)).fun_div (hasDerivAt_id' q.2) hu).deriv]; ring
private lemma partial1_caseAK (a b : ℝ) (q : ℝ × ℝ) : partial1 (caseAK a b) q = 0 := by
  rw [partial1_def]; simp [caseAK_def]
private lemma partial2_caseAK (a b : ℝ) (q : ℝ × ℝ) : partial2 (caseAK a b) q = a := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ a * τ + b) q.2 = _
  rw [(((hasDerivAt_id' q.2).const_mul a).add_const b).deriv]; ring
private lemma caseAX1_rep_xi (a : ℝ) : (caseAX1Repaired a).xi = 0 := rfl
private lemma caseAX1_rep_eta (a : ℝ) :
    (caseAX1Repaired a).eta = fun p ↦ Real.exp (a * p.2.1) := rfl
private lemma caseAX1_rep_phi (a : ℝ) :
    (caseAX1Repaired a).phi = fun p ↦ a * p.2.2 * Real.exp (a * p.2.1) := rfl
private lemma contDiffAt_caseAX1_repaired (a : ℝ) (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (caseAX1Repaired a).xi p ∧ ContDiffAt ℝ 2 (caseAX1Repaired a).eta p ∧
    ContDiffAt ℝ 2 (caseAX1Repaired a).phi p :=
  ⟨(caseAX1_rep_xi a).symm ▸ contDiffAt_const,
   (caseAX1_rep_eta a).symm ▸ (contDiffAt_const.mul contDiffAt_snd.fst).exp,
   (caseAX1_rep_phi a).symm ▸ (contDiffAt_const.mul contDiffAt_snd.snd).mul
     (contDiffAt_const.mul contDiffAt_snd.fst).exp⟩
private lemma caseAX3_repaired_comps :
    caseAX3Repaired.xi = (fun q : ℝ × ℝ × ℝ ↦ q.1) ∧ caseAX3Repaired.eta = 0 ∧
    caseAX3Repaired.phi = (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) :=
  ⟨by ext q; simp [caseAX3Repaired_def], by ext q; simp [caseAX3Repaired_def],
   by ext q; simp [caseAX3Repaired_def]⟩
private lemma contDiffAt_caseAX3_repaired (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseAX3Repaired.xi p ∧ ContDiffAt ℝ 2 caseAX3Repaired.eta p ∧
    ContDiffAt ℝ 2 caseAX3Repaired.phi p :=
  ⟨caseAX3_repaired_comps.1.symm ▸ contDiffAt_fst,
   caseAX3_repaired_comps.2.1.symm ▸ contDiffAt_const,
   caseAX3_repaired_comps.2.2.symm ▸ contDiffAt_snd.snd.neg⟩
private lemma partialT_exp_mul (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialT (fun q ↦ Real.exp (a * q.2.1)) p = a * Real.exp (a * p.2.1) := by
  rw [partialT_def, (((hasDerivAt_id' p.2.1).const_mul a).exp).deriv]; ring
private lemma partialT_exp_mul_u (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialT (fun q ↦ a * q.2.2 * Real.exp (a * q.2.1)) p =
      a * a * p.2.2 * Real.exp (a * p.2.1) := by
  rw [partialT_def, ((((hasDerivAt_id' p.2.1).const_mul a).exp).const_mul (a * p.2.2)).deriv]
  ring
private lemma partialU_exp_mul_u (a : ℝ) (p : ℝ × ℝ × ℝ) :
    partialU (fun q ↦ a * q.2.2 * Real.exp (a * q.2.1)) p = a * Real.exp (a * p.2.1) := by
  rw [partialU_def, (((hasDerivAt_id' p.2.2).const_mul a).mul_const (Real.exp (a * p.2.1))).deriv]
  ring

end CaseAHelpers

/-- `caseAX1Repaired a` (`e^{a t} ∂_t + a u e^{a t} ∂_u`) is a symmetry of Case A on `domainA`
for all real parameters `a` and `b`. -/
theorem isSymmetry_caseAX1_repaired (a b : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA (caseAX1Repaired a)
      (grdcDelta caseAF caseAH (caseAK a b)) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_domainA
    (fun _ hp ↦ contDiffAt_caseAF hp.2) (fun _ hp ↦ differentiableAt_caseAH hp.2)
    (fun _ _ ↦ differentiableAt_caseAK a b _)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.2) fun p hp ↦ ?_
  have hu : p.2.2 ≠ 0 := hp.2
  have hpx_phi : partialX (fun q : ℝ × ℝ × ℝ ↦ a * q.2.2 * Real.exp (a * q.2.1)) = 0 :=
    funext fun q ↦ by rw [partialX_def]; simp
  rw [isRestrictedGrdcDeterminingAt_iff, caseAX1_rep_xi, caseAX1_rep_eta, caseAX1_rep_phi]
  simp only [partial_zero_fns.1, partial_zero_fns.2.1, partial_zero_fns.2.2, Pi.zero_apply,
    show partialX (fun q : ℝ × ℝ × ℝ ↦ Real.exp (a * q.2.1)) p = 0 from by rw [partialX_def]; simp,
    show partialU (fun q : ℝ × ℝ × ℝ ↦ Real.exp (a * q.2.1)) p = 0 from by rw [partialU_def]; simp,
    hpx_phi, partialU_exp_mul_u, partialT_exp_mul, partialT_exp_mul_u,
    mul_zero, sub_zero, zero_add, add_zero, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partial2_caseAF (q := (p.1, p.2.2)) hu, caseAF_def]; field_simp; ring
  · rw [partial2_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAF (q := (p.1, p.2.2)) hu]
    field_simp; ring
  · rw [partial1_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAH (q := (p.1, p.2.2)) hu,
      partial1_caseAF, caseAH_def]; field_simp; ring
  · rw [partial2_caseAK]; ring

/-- `caseAX1A0` (`t ∂_t + u ∂_u`) is a symmetry of Case A on `domainA` when `a = 0`
(for all `b`). -/
theorem isSymmetry_caseAX1_a0 (b : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA caseAX1A0 (grdcDelta caseAF caseAH (caseAK 0 b)) := by
  have hxi : caseAX1A0.xi = 0 := by ext q; simp [caseAX1A0_def]
  have heta : caseAX1A0.eta = fun q : ℝ × ℝ × ℝ ↦ q.2.1 := by ext q; simp [caseAX1A0_def]
  have hphi : caseAX1A0.phi = fun q : ℝ × ℝ × ℝ ↦ q.2.2 := by ext q; simp [caseAX1A0_def]
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_determining isOpen_domainA
    (fun _ hp ↦ contDiffAt_caseAF hp.2) (fun _ hp ↦ differentiableAt_caseAH hp.2)
    (fun _ _ ↦ differentiableAt_caseAK 0 b _)
    (fun _ _ ↦ hxi.symm ▸ contDiffAt_const)
    (fun _ _ ↦ heta.symm ▸ contDiffAt_snd.fst)
    (fun _ _ ↦ hphi.symm ▸ contDiffAt_snd.snd) fun p hp ↦ ?_
  have hu : p.2.2 ≠ 0 := hp.2
  have hpu : partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2) = fun _ ↦ 1 := funext partialU_snd_snd
  have hpt : partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.1) = fun _ ↦ 1 := funext partialT_snd_fst
  have hpx0 : partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialX_zero _
  have hpu0 : partialU (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialU_zero _
  have hpx_phi : partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.2) = 0 := funext fun _ ↦ partialX_snd_snd _
  rw [isGrdcDeterminingAt_iff]
  simp only [hxi, heta, hphi, Pi.zero_apply, partialX_zero, partialU_zero, partialU_snd_fst,
    partialT_zero, partialT_snd_snd, partialX_snd_fst, partialX_snd_snd, hpu, hpt, hpx0,
    hpx_phi, partialX_const, partialU_const, mul_zero, sub_zero, zero_add, add_zero, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partial2_caseAF (q := (p.1, p.2.2)) hu, caseAF_def]; field_simp; ring
  · rw [partial2_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAF (q := (p.1, p.2.2)) hu]
    field_simp; ring
  · rw [partial1_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAH (q := (p.1, p.2.2)) hu,
      partial1_caseAF, caseAH_def]; field_simp; ring
  · rw [partial2_caseAK, caseAK_def]; ring

/-- `caseAX2` (`∂_t`) is a symmetry of Case A on `domainA` for all real parameters `a` and `b`. -/
theorem isSymmetry_caseAX2 (a b : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA caseAX2 (grdcDelta caseAF caseAH (caseAK a b)) :=
  isSymmetry_grdc_transT isOpen_domainA (fun _ hp ↦ contDiffAt_caseAF hp.2)
    (fun _ hp ↦ differentiableAt_caseAH hp.2) (fun _ _ ↦ differentiableAt_caseAK a b _)

/-- `caseAX3Repaired` (`x ∂_x - u ∂_u`) is a symmetry of Case A on `domainA` when `b = 0`. -/
theorem isSymmetry_caseAX3_repaired (a : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA caseAX3Repaired
      (grdcDelta caseAF caseAH (caseAK a 0)) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_determining isOpen_domainA
    (fun _ hp ↦ contDiffAt_caseAF hp.2) (fun _ hp ↦ differentiableAt_caseAH hp.2)
    (fun _ _ ↦ differentiableAt_caseAK a 0 _)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).1)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).2.2) fun p hp ↦ ?_
  have hu : p.2.2 ≠ 0 := hp.2
  rcases caseAX3_repaired_comps with ⟨hxi, heta, hphi⟩
  have hpx : partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) = fun _ ↦ 1 := funext partialX_fst
  have hpu : partialU (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) = fun _ ↦ -1 := funext fun q ↦ by
    rw [partialU_neg, partialU_snd_snd]
  have hpx_phi : partialX (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) = 0 := funext fun _ ↦ by simp
  rw [isGrdcDeterminingAt_iff]
  simp only [hxi, heta, hphi, Pi.zero_apply, partialX_zero, partialU_zero, partialU_fst,
    partialU_const, partialT_zero, partialT_fst, hpx, hpu, hpx_phi, partialX_const, partialT_neg,
    partialT_snd_snd, neg_zero, mul_zero, sub_zero, add_zero, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partial1_caseAF, partial2_caseAF (q := (p.1, p.2.2)) hu, caseAF_def]; field_simp; ring
  · rw [partial1_partial2_caseAF (q := (p.1, p.2.2)) hu,
      partial2_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAF (q := (p.1, p.2.2)) hu]
    field_simp; ring
  · rw [partial1_partial1_caseAF, partial1_caseAH,
      partial1_partial2_caseAF (q := (p.1, p.2.2)) hu, partial2_caseAH (q := (p.1, p.2.2)) hu,
      partial1_caseAF, caseAH_def]; field_simp; ring
  · rw [partial1_caseAK, partial2_caseAK, caseAK_def]; ring

/-- Every linear combination `c₁ • caseAX1Repaired a + c₂ • caseAX2` is a symmetry of Case A
on `domainA` for all `a` and `b`. -/
theorem isSymmetry_caseA_comb (a b c₁ c₂ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA (c₁ • caseAX1Repaired a + c₂ • caseAX2)
      (grdcDelta caseAF caseAH (caseAK a b)) :=
  isSymmetry_comb2 c₁ c₂ (isSymmetry_caseAX1_repaired a b) (isSymmetry_caseAX2 a b)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).1) (fun p _ ↦ (contDiffAt_transT p).1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.1) (fun p _ ↦ (contDiffAt_transT p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.2) (fun p _ ↦ (contDiffAt_transT p).2.2)

/-- Every linear combination `c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired` is
a symmetry of Case A on `domainA` when `b = 0`. -/
theorem isSymmetry_caseA_comb_of_b_eq_zero (a c₁ c₂ c₃ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainA
      (c₁ • caseAX1Repaired a + c₂ • caseAX2 + c₃ • caseAX3Repaired)
      (grdcDelta caseAF caseAH (caseAK a 0)) := by
  have hc := contDiffAt_comb2 (U := domainA) c₁ c₂
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).1) (fun p _ ↦ (contDiffAt_transT p).1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.1) (fun p _ ↦ (contDiffAt_transT p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX1_repaired a p).2.2) (fun p _ ↦ (contDiffAt_transT p).2.2)
  exact IsSecondOrderPdeSymmetryOn.add (isSymmetry_caseA_comb a 0 c₁ c₂)
    ((isSymmetry_caseAX3_repaired a).smul c₃) hc.1
    (fun p _ ↦ (funext (PointVectorField2D.smul_xi c₃ _)).symm ▸
      contDiffAt_const.mul (contDiffAt_caseAX3_repaired p).1)
    hc.2.1 (fun p _ ↦ (funext (PointVectorField2D.smul_eta c₃ _)).symm ▸
      contDiffAt_const.mul (contDiffAt_caseAX3_repaired p).2.1)
    hc.2.2 (fun p _ ↦ (funext (PointVectorField2D.smul_phi c₃ _)).symm ▸
      contDiffAt_const.mul (contDiffAt_caseAX3_repaired p).2.2)

/-- Counterexample for Case A: the printed generator `e^{a t} ∂_t + a e^{a t} ∂_u` (without `u`)
is not a symmetry on `domainA` whenever `a ≠ 0`. -/
theorem not_isSymmetry_caseAX1_paper {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ IsSecondOrderPdeSymmetryOn domainA (caseAX1Paper a)
      (grdcDelta caseAF caseAH (caseAK a b)) := by
  intro hsym
  have hiff := (isSecondOrderPdeSymmetryOn_grdcDelta_iff isOpen_domainA
    (fun _ hp ↦ caseAF_ne_zero hp.1.ne' hp.2) (fun _ hp ↦ contDiffAt_caseAF hp.2)
    (fun _ hp ↦ differentiableAt_caseAH hp.2) (fun _ _ ↦ differentiableAt_caseAK a b _)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ (contDiffAt_const.mul contDiffAt_snd.fst).exp)
    (fun _ _ ↦ contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_snd.fst).exp)).mp hsym
  have hp : ((1 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ domainA := ⟨by norm_num, by norm_num⟩
  have h5 := ((isGrdcDeterminingAt_iff _ _ _ _ _).mp (hiff _ hp)).2.2.2.2.1
  rw [show (caseAX1Paper a).xi = 0 from rfl,
    show (caseAX1Paper a).eta = fun q ↦ Real.exp (a * q.2.1) from rfl,
    show (caseAX1Paper a).phi = fun q ↦ a * Real.exp (a * q.2.1) from rfl,
    partialT_exp_mul, partial1_caseAF,
    partial2_caseAF (q := (1, 2)) (by norm_num : ((2 : ℝ) ≠ 0)), caseAF_def] at h5
  norm_num at h5; exact ha (by linarith)

/-- Counterexample for Case A: the printed generator `√x ∂_x` is not a symmetry on `domainA` for
any parameters `a` and `b`. -/
theorem not_isSymmetry_caseAX3_paper (a b : ℝ) :
    ¬ IsSecondOrderPdeSymmetryOn domainA caseAX3Paper
      (grdcDelta caseAF caseAH (caseAK a b)) := by
  intro hsym
  have hiff := (isSecondOrderPdeSymmetryOn_grdcDelta_iff isOpen_domainA
    (fun _ hp ↦ caseAF_ne_zero hp.1.ne' hp.2) (fun _ hp ↦ contDiffAt_caseAF hp.2)
    (fun _ hp ↦ differentiableAt_caseAH hp.2) (fun _ _ ↦ differentiableAt_caseAK a b _)
    (fun _ hp ↦ contDiffAt_fst.sqrt hp.1.ne') (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ contDiffAt_const)).mp hsym
  have hp : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ domainA := ⟨by norm_num, by norm_num⟩
  have h7 := ((isGrdcDeterminingAt_iff _ _ _ _ _).mp (hiff _ hp)).2.2.2.2.2.2.1
  have hxi_fn : caseAX3Paper.xi = fun q ↦ Real.sqrt q.1 := rfl
  have hxi_all : ∀ q ∈ domainA, partialX caseAX3Paper.xi q = 1 / (2 * Real.sqrt q.1) :=
    fun q hq ↦ by rw [hxi_fn, partialX_def]; exact (Real.hasDerivAt_sqrt hq.1.ne').deriv
  have hpxx : partialX (partialX caseAX3Paper.xi) (1, 0, 1) = -1 / 4 := by
    have hev : partialX caseAX3Paper.xi =ᶠ[𝓝 (1, 0, 1)] fun q ↦ 1 / (2 * Real.sqrt q.1) :=
      Filter.eventually_of_mem (isOpen_domainA.mem_nhds hp) hxi_all
    rw [partialX_congr_nhds hev, partialX_def]
    have hsq := (Real.hasDerivAt_sqrt one_ne_zero).const_mul 2
    rw [((hasDerivAt_const 1 (1 : ℝ)).fun_div hsq (by norm_num)).deriv]; norm_num
  rw [show caseAX3Paper.eta = 0 from rfl, show caseAX3Paper.phi = 0 from rfl,
    show partialX caseAX3Paper.xi (1, 0, 1) = 1 / 2 from by rw [hxi_all _ hp]; norm_num,
    hpxx, show partialT caseAX3Paper.xi (1, 0, 1) = 0 from by rw [hxi_fn, partialT_def]; simp,
    show caseAX3Paper.xi (1, 0, 1) = 1 from by simp [caseAX3Paper],
    partial_zero_fns.1, partial_zero_fns.2.1, partial_zero_fns.2.2, Pi.zero_apply,
    partial1_partial1_caseAF, partial1_caseAH, partial1_caseAF, caseAF_def, caseAH_def] at h7
  norm_num at h7

/-- Counterexample for Case A: `x ∂_x - u ∂_u` fails to be a symmetry on `domainA` whenever
`b ≠ 0`. -/
theorem not_isSymmetry_caseAX3_repaired_of_b_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ¬ IsSecondOrderPdeSymmetryOn domainA caseAX3Repaired
      (grdcDelta caseAF caseAH (caseAK a b)) := by
  intro hsym
  have hiff := (isSecondOrderPdeSymmetryOn_grdcDelta_iff isOpen_domainA
    (fun _ hp ↦ caseAF_ne_zero hp.1.ne' hp.2) (fun _ hp ↦ contDiffAt_caseAF hp.2)
    (fun _ hp ↦ differentiableAt_caseAH hp.2) (fun _ _ ↦ differentiableAt_caseAK a b _)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).1)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).2.1)
    (fun p _ ↦ (contDiffAt_caseAX3_repaired p).2.2)).mp hsym
  have hp : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ domainA := ⟨by norm_num, by norm_num⟩
  have h8 := ((isGrdcDeterminingAt_iff _ _ _ _ _).mp (hiff _ hp)).2.2.2.2.2.2.2
  rcases caseAX3_repaired_comps with ⟨hxi, heta, hphi⟩
  have hpu : partialU (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) (1, 0, 1) = -1 := by
    rw [partialU_neg, partialU_snd_snd]
  have hpx_phi_fn : partialX (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) = 0 := funext fun _ ↦ by simp
  rw [hxi, heta, hphi, hpu, hpx_phi_fn, partial1_caseAK, partial2_caseAK, caseAK_def] at h8
  simp only [partial_zero_fns.1, Pi.zero_apply, partialT_neg, partialT_snd_snd, partialT_zero,
    neg_zero, sub_zero, mul_neg, mul_one, sub_neg_eq_add] at h8
  exact hb (by linarith)

section CaseAConstraints

private lemma u_invariant_derivs {F : ℝ × ℝ × ℝ → ℝ}
    (hFd : ∀ q ∈ domainA, ContDiffAt ℝ 2 F q) (hFu : ∀ q ∈ domainA, partialU F q = 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ domainA) :
    F (p.1, p.2.1, 2 * p.2.2) = F p ∧ partialT F (p.1, p.2.1, 2 * p.2.2) = partialT F p ∧
    partialT (partialT F) (p.1, p.2.1, 2 * p.2.2) = partialT (partialT F) p ∧
    partialX F (p.1, p.2.1, 2 * p.2.2) = partialX F p ∧
    partialX (partialX F) (p.1, p.2.1, 2 * p.2.2) = partialX (partialX F) p := by
  have hconst : ∀ x t u : ℝ, 0 < x → u ≠ 0 → F (x, t, 2 * u) = F (x, t, u) := by
    intro x t u hx hu
    have hτ_ne : ∀ τ ∈ Set.uIcc u (2 * u), τ ≠ 0 := fun τ hτ ↦ by
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · rw [Set.uIcc_of_ge (by linarith)] at hτ; linarith [hτ.2]
      · rw [Set.uIcc_of_le (by linarith)] at hτ; linarith [hτ.1]
    refine (eq_of_deriv_eq_zero_uIcc (g := fun τ ↦ F (x, t, τ)) (a := u) (b := 2 * u) ?_ ?_).symm
    · exact fun τ hτ ↦ ((hFd (x, t, τ) ⟨hx, hτ_ne τ hτ⟩).differentiableAt (by norm_num)).comp τ
        ((differentiableAt_const x).prodMk ((differentiableAt_const t).prodMk differentiableAt_id))
    · intro τ hτ
      have hpu := partialU_def F (x, t, τ); dsimp only at hpu; rw [← hpu]
      exact hFu (x, t, τ) ⟨hx, hτ_ne τ hτ⟩
  have hpt : ∀ x : ℝ, 0 < x → ∀ t : ℝ,
      partialT F (x, t, 2 * p.2.2) = partialT F (x, t, p.2.2) := fun x hx t ↦ by
    rw [partialT_def, partialT_def,
      show (fun τ : ℝ ↦ F (x, τ, 2 * p.2.2)) = fun τ : ℝ ↦ F (x, τ, p.2.2) from
        funext fun τ ↦ hconst x τ p.2.2 hx hp.2]
  have hptt : partialT (partialT F) (p.1, p.2.1, 2 * p.2.2) = partialT (partialT F) p := by
    rw [partialT_def, partialT_def,
      show (fun τ : ℝ ↦ partialT F (p.1, τ, 2 * p.2.2)) =
        fun τ : ℝ ↦ partialT F (p.1, τ, p.2.2) from funext fun τ ↦ hpt p.1 hp.1 τ]
  have hpx : ∀ x : ℝ, 0 < x →
      partialX F (x, p.2.1, 2 * p.2.2) = partialX F (x, p.2.1, p.2.2) := fun x hx ↦ by
    have hev : (fun τ : ℝ ↦ F (τ, p.2.1, 2 * p.2.2)) =ᶠ[𝓝 x]
        fun τ : ℝ ↦ F (τ, p.2.1, p.2.2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun τ hτ ↦ hconst τ p.2.1 p.2.2 hτ hp.2
    rw [partialX_def, partialX_def]; exact hev.deriv_eq
  have hpxx : partialX (partialX F) (p.1, p.2.1, 2 * p.2.2) = partialX (partialX F) p := by
    have hev : (fun τ : ℝ ↦ partialX F (τ, p.2.1, 2 * p.2.2)) =ᶠ[𝓝 p.1]
        fun τ : ℝ ↦ partialX F (τ, p.2.1, p.2.2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hp.1) hpx
    rw [partialX_def, partialX_def]; exact hev.deriv_eq
  exact ⟨hconst p.1 p.2.1 p.2.2 hp.1 hp.2, hpt p.1 hp.1 p.2.1, hptt, hpx p.1 hp.1, hpxx⟩

private lemma differentiableAt_div_fst {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ G r / r.1) q := by
  simpa only [div_eq_mul_inv] using hG.fun_mul (differentiableAt_fst.fun_inv hx)
private lemma partialX_div_fst {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    partialX (fun r : ℝ × ℝ × ℝ ↦ G r / r.1) q = (partialX G q * q.1 - G q) / q.1 ^ 2 := by
  rw [partialX_def]; simpa using ((hasDerivAt_sliceX hG).fun_div (hasDerivAt_id' q.1) hx).deriv
private lemma partialX_div_fst_sq {G : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) (hx : q.1 ≠ 0) :
    partialX (fun r : ℝ × ℝ × ℝ ↦ G r / r.1 ^ 2) q =
      (partialX G q * q.1 ^ 2 - G q * (2 * q.1 ^ 1)) / (q.1 ^ 2) ^ 2 := by
  rw [partialX_def]
  simpa using ((hasDerivAt_sliceX hG).fun_div (hasDerivAt_pow 2 q.1) (pow_ne_zero 2 hx)).deriv
private lemma ev_domainA {q : ℝ × ℝ × ℝ} (hq : q ∈ domainA) {f g : ℝ × ℝ × ℝ → ℝ}
    (h : ∀ r ∈ domainA, f r = g r) : f =ᶠ[𝓝 q] g :=
  Filter.eventually_of_mem (isOpen_domainA.mem_nhds hq) h
private lemma partialX_partialT_zero_domainA {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ∀ r ∈ domainA, ContDiffAt ℝ 2 F r) (hFx : ∀ r ∈ domainA, partialX F r = 0)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domainA) : partialX (partialT F) q = 0 := by
  rw [partialX_partialT_eq (hF q hq)]
  exact (partialT_congr_nhds (ev_domainA hq hFx)).trans (by simp)
private lemma partialT_partialX_zero_domainA {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ∀ r ∈ domainA, ContDiffAt ℝ 2 F r) (hFt : ∀ r ∈ domainA, partialT F r = 0)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ domainA) : partialT (partialX F) q = 0 := by
  rw [← partialX_partialT_eq (hF q hq)]
  exact (partialX_congr_nhds (ev_domainA hq hFt)).trans (by simp)
end CaseAConstraints

/-- Necessary determining constraints satisfied by any `C²` symmetry `X` of Case A on `domainA`. -/
theorem caseA_symmetry_constraints {a b : ℝ} {X : PointVectorField2D}
    (hsym : IsSecondOrderPdeSymmetryOn domainA X (grdcDelta caseAF caseAH (caseAK a b)))
    (hxi : ∀ q ∈ domainA, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainA, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainA, ContDiffAt ℝ 2 X.phi q)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ domainA) :
    partialT X.xi p = 0 ∧
    X.phi p = (partialT X.eta p + X.xi p / p.1 - 2 * partialX X.xi p) * p.2.2 ∧
    p.1 ^ 2 * partialX (partialX X.xi) p + p.1 * partialX X.xi p - X.xi p = 0 ∧
    b * (X.xi p / p.1 - 2 * partialX X.xi p) = 0 := by
  have hdet0 := (isSecondOrderPdeSymmetryOn_grdcDelta_iff isOpen_domainA
    (fun _ hq ↦ caseAF_ne_zero hq.1.ne' hq.2) (fun _ hq ↦ contDiffAt_caseAF hq.2)
    (fun _ hq ↦ differentiableAt_caseAH hq.2) (fun _ _ ↦ differentiableAt_caseAK a b _)
    hxi heta hphi).mp hsym
  have hdet : ∀ q ∈ domainA, _ := fun q hq ↦
    (isGrdcDeterminingAt_iff caseAF caseAH (caseAK a b) X q).mp (hdet0 q hq)
  have hηx : ∀ q ∈ domainA, partialX X.eta q = 0 := fun q hq ↦ (hdet q hq).1
  have hηu : ∀ q ∈ domainA, partialU X.eta q = 0 := fun q hq ↦ (hdet q hq).2.1
  have hξu : ∀ q ∈ domainA, partialU X.xi q = 0 := fun q hq ↦ (hdet q hq).2.2.1
  have hφ_eq : ∀ q ∈ domainA,
      X.phi q = (partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q) * q.2.2 := fun q hq ↦ by
    have h5 := (hdet q hq).2.2.2.2.1
    rw [partial1_caseAF, partial2_caseAF (q := (q.1, q.2.2)) hq.2, caseAF_def] at h5
    have hx := hq.1.ne'; have hu := hq.2; field_simp at h5 ⊢; linarith
  have hφu_eq : ∀ q ∈ domainA,
      partialU X.phi q = partialT X.eta q + X.xi q / q.1 - 2 * partialX X.xi q := fun q hq ↦ by
    have h6 := (hdet q hq).2.2.2.2.2.1
    rw [partial1_partial2_caseAF (q := (q.1, q.2.2)) hq.2,
      partial2_partial2_caseAF (q := (q.1, q.2.2)) hq.2,
      partial2_caseAF (q := (q.1, q.2.2)) hq.2, hφ_eq q hq] at h6
    have hx := hq.1.ne'; have hu := hq.2; field_simp at h6 ⊢; linarith
  have hφxu_eq : ∀ q ∈ domainA, partialX (partialU X.phi) q =
      partialX X.xi q / q.1 - X.xi q / q.1 ^ 2 - 2 * partialX (partialX X.xi) q := fun q hq ↦ by
    have hx := hq.1.ne'
    have d1 := differentiableAt_partialT (heta q hq)
    have d2 := differentiableAt_div_fst ((hxi q hq).differentiableAt (by norm_num)) hx
    have d3 := (differentiableAt_partialX (hxi q hq)).const_mul 2
    rw [partialX_congr_nhds (ev_domainA hq hφu_eq), partialX_sub (d1.fun_add d2) d3,
      partialX_add d1 d2, partialX_smul, partialX_partialT_zero_domainA heta hηx hq,
      partialX_div_fst ((hxi q hq).differentiableAt (by norm_num)) hx]
    field_simp; ring
  have hφx_eq : ∀ q ∈ domainA, partialX X.phi q =
      (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2 - 2 * partialX (partialX X.xi) q) *
        q.2.2 := fun q hq ↦ by
    have hev := ev_domainA hq fun r hr ↦ show X.phi r = partialU X.phi r * r.2.2 by
      rw [hφ_eq r hr, hφu_eq r hr]
    rw [partialX_congr_nhds hev,
      partialX_mul (differentiableAt_partialU (hphi q hq)) differentiableAt_snd.snd,
      partialX_snd_snd, hφxu_eq q hq]; ring
  have hEq7 : ∀ q ∈ domainA, q.1 * q.2.2 * partialT X.xi q =
      q.1 ^ 2 * partialX (partialX X.xi) q + q.1 * partialX X.xi q - X.xi q := fun q hq ↦ by
    have h7 := (hdet q hq).2.2.2.2.2.2.1
    rw [partial1_partial1_caseAF, partial1_caseAH, partial1_partial2_caseAF (q := (q.1, q.2.2))
      hq.2, partial2_caseAH (q := (q.1, q.2.2)) hq.2, partial1_caseAF, caseAH_def,
      partial2_caseAF (q := (q.1, q.2.2)) hq.2, caseAF_def,
      hφ_eq q hq, hφx_eq q hq, hφxu_eq q hq] at h7
    have hx := hq.1.ne'; have hu := hq.2; field_simp at h7; linarith
  have hξt_all : ∀ q ∈ domainA, partialT X.xi q = 0 := fun q hq ↦ by
    have hinv := u_invariant_derivs hxi hξu hq
    have e1 := hEq7 q hq
    have e2 := hEq7 (q.1, q.2.1, 2 * q.2.2) ⟨hq.1, mul_ne_zero two_ne_zero hq.2⟩
    dsimp only at e2; rw [hinv.1, hinv.2.1, hinv.2.2.2.1, hinv.2.2.2.2] at e2
    exact (mul_eq_zero.mp (by linarith : q.1 * q.2.2 * partialT X.xi q = 0)).resolve_left
      (mul_ne_zero hq.1.ne' hq.2)
  have hEuler_all : ∀ q ∈ domainA,
      q.1 ^ 2 * partialX (partialX X.xi) q + q.1 * partialX X.xi q - X.xi q = 0 := fun q hq ↦ by
    have e1 := hEq7 q hq; rw [hξt_all q hq, mul_zero] at e1; linarith
  have hφx_simp : ∀ q ∈ domainA,
      partialX X.phi q = q.2.2 * (3 * partialX X.xi q / q.1 - 3 * X.xi q / q.1 ^ 2) :=
    fun q hq ↦ by
      have hx := hq.1.ne'
      have hxx : partialX (partialX X.xi) q = (X.xi q - q.1 * partialX X.xi q) / q.1 ^ 2 := by
        have he := hEuler_all q hq; field_simp; linarith
      rw [hφx_eq q hq, hxx]; field_simp; ring
  have hφxx_simp : ∀ q ∈ domainA, partialX (partialX X.phi) q =
      q.2.2 * (9 * X.xi q / q.1 ^ 3 - 9 * partialX X.xi q / q.1 ^ 2) := fun q hq ↦ by
    have hx := hq.1.ne'
    have d1 := differentiableAt_div_fst ((differentiableAt_partialX (hxi q hq)).const_mul 3) hx
    have d2 : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ 3 * X.xi r / r.1 ^ 2) q := by
      simpa only [div_eq_mul_inv] using
        (((hxi q hq).differentiableAt (by norm_num)).const_mul 3).fun_mul
          ((differentiableAt_fst.fun_pow 2).fun_inv (pow_ne_zero 2 hx))
    rw [partialX_congr_nhds (ev_domainA hq hφx_simp),
      partialX_mul differentiableAt_snd.snd (d1.fun_sub d2), partialX_snd_snd,
      partialX_sub d1 d2, partialX_div_fst ((differentiableAt_partialX (hxi q hq)).const_mul 3) hx,
      partialX_div_fst_sq (((hxi q hq).differentiableAt (by norm_num)).const_mul 3) hx,
      partialX_smul, partialX_smul]
    have he := hEuler_all q hq
    have hxx : partialX (partialX X.xi) q = (X.xi q - q.1 * partialX X.xi q) / q.1 ^ 2 := by
      field_simp; linarith
    rw [hxx]; field_simp; ring
  have hφt_simp : ∀ q ∈ domainA, partialT X.phi q = partialT (partialT X.eta) q * q.2.2 :=
    fun q hq ↦ by
      have hx := hq.1.ne'; have d1 := differentiableAt_partialT (heta q hq)
      have d2 := differentiableAt_div_fst ((hxi q hq).differentiableAt (by norm_num)) hx
      have d3 := (differentiableAt_partialX (hxi q hq)).const_mul 2
      have ht1 : partialT (fun r : ℝ × ℝ × ℝ ↦ X.xi r / r.1) q = 0 := by
        rw [partialT_def,
          ((hasDerivAt_sliceT ((hxi q hq).differentiableAt (by norm_num))).div_const q.1).deriv,
          hξt_all q hq, zero_div]
      rw [partialT_congr_nhds (ev_domainA hq hφ_eq),
        partialT_mul ((d1.fun_add d2).fun_sub d3) differentiableAt_snd.snd, partialT_snd_snd,
        partialT_sub (d1.fun_add d2) d3, partialT_add d1 d2, partialT_smul, ht1,
        partialT_partialX_zero_domainA hxi hξt_all hq]; ring
  have hEq8 : ∀ q ∈ domainA, q.2.2 * (partialT (partialT X.eta) q - a * partialT X.eta q) +
      12 * (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2) +
      b * (X.xi q / q.1 - 2 * partialX X.xi q) = 0 := fun q hq ↦ by
    have h8 := (hdet q hq).2.2.2.2.2.2.2
    rw [partial1_caseAF, caseAH_def, caseAF_def, partial1_caseAK, partial2_caseAK, caseAK_def,
      hφ_eq q hq, hφu_eq q hq, hφx_simp q hq, hφxx_simp q hq, hφt_simp q hq] at h8
    have hx := hq.1.ne'; have hu := hq.2; field_simp at h8 ⊢; linarith
  have hB_rel : ∀ q ∈ domainA,
      (12 * q.1 - 2 * b * q.1 ^ 2) * partialX X.xi q + (b * q.1 - 12) * X.xi q = 0 :=
    fun q hq ↦ by
      have invξ := u_invariant_derivs hxi hξu hq; have invη := u_invariant_derivs heta hηu hq
      have e1 := hEq8 q hq
      have e2 := hEq8 (q.1, q.2.1, 2 * q.2.2) ⟨hq.1, mul_ne_zero two_ne_zero hq.2⟩
      dsimp only at e2; rw [invξ.1, invξ.2.2.2.1, invη.2.1, invη.2.2.1] at e2
      have hlin : 12 * (partialX X.xi q / q.1 - X.xi q / q.1 ^ 2) +
          b * (X.xi q / q.1 - 2 * partialX X.xi q) = 0 := by linarith
      have hx := hq.1.ne'; field_simp at hlin; linarith
  have hbξx : ∀ q ∈ domainA, b * partialX X.xi q = 0 := fun q hq ↦ by
    have hd1 := (((hasDerivAt_id' q.1).const_mul 12).fun_sub
      ((hasDerivAt_pow 2 q.1).const_mul (2 * b))).fun_mul
        (hasDerivAt_sliceX (differentiableAt_partialX (hxi q hq)))
    have hd2 := (((hasDerivAt_id' q.1).const_mul b).sub_const 12).fun_mul
      (hasDerivAt_sliceX ((hxi q hq).differentiableAt (by norm_num)))
    have hder : partialX (fun r : ℝ × ℝ × ℝ ↦ (12 * r.1 - 2 * b * r.1 ^ 2) * partialX X.xi r +
        (b * r.1 - 12) * X.xi r) q = 0 :=
      (partialX_congr_nhds (ev_domainA (g := 0) hq hB_rel)).trans (by simp)
    rw [partialX_def] at hder; dsimp only at hder; rw [(hd1.fun_add hd2).deriv] at hder
    have hB2 : (-12 * q.1 - b * q.1 ^ 2) * partialX X.xi q + (12 - b * q.1) * X.xi q = 0 := by
      have he := hEuler_all q hq; have hmul := congrArg (fun z ↦ q.1 * z) hder
      linear_combination hmul - (12 - 2 * b * q.1) * he
    have hB1 := hB_rel q hq
    exact (mul_eq_zero.mp (by linarith : (-3 * q.1 ^ 2) * (b * partialX X.xi q) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq.1.ne'))
  have hb_term : b * (X.xi p / p.1 - 2 * partialX X.xi p) = 0 := by
    by_cases hb : b = 0
    · simp [hb]
    · have hξx0 : ∀ q ∈ domainA, partialX X.xi q = 0 := fun q hq ↦
        (mul_eq_zero.mp (hbξx q hq)).resolve_left hb
      have hder : partialX (fun r : ℝ × ℝ × ℝ ↦ (b * r.1 - 12) * X.xi r) p = 0 := by
        refine (partialX_congr_nhds (ev_domainA (g := 0) hp fun q hq ↦ ?_)).trans (by simp)
        have h1 := hB_rel q hq; rw [hξx0 q hq, mul_zero, zero_add] at h1; exact h1
      have hd := (((hasDerivAt_id' p.1).const_mul b).sub_const 12).fun_mul
        (hasDerivAt_sliceX ((hxi p hp).differentiableAt (by norm_num)))
      rw [partialX_def] at hder; dsimp only at hder; rw [hd.deriv, hξx0 p hp] at hder
      have hξ0 : X.xi p = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hb
      rw [hξ0, hξx0 p hp]; ring
  exact ⟨hξt_all p hp, hφ_eq p hp, hEuler_all p hp, hb_term⟩

end CaseA

/-! ### 2. Case B: `f(x, u) = a x⁴ u`, `h(x, u) = b x / u`, `k(x, u) = x u` -/

section CaseB

/-- Open domain `{ (x, t, u) | u ≠ 0 }` for Case B. -/
def domainB : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ≠ 0}
lemma domainB_def : domainB = {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} := by rfl
@[simp, grind =]
lemma mem_domainB_iff (p : ℝ × ℝ × ℝ) : p ∈ domainB ↔ p.2.2 ≠ 0 := Iff.rfl
/-- `domainB` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_domainB : IsOpen domainB :=
  isOpen_ne.preimage (continuous_snd.comp continuous_snd)
/-- Diffusion coefficient `f(x, u) = a x⁴ u` for Case B. -/
noncomputable def caseBF (a : ℝ) (q : ℝ × ℝ) : ℝ := a * q.1 ^ 4 * q.2
/-- Convection coefficient `h(x, u) = b x / u` for Case B. -/
noncomputable def caseBH (b : ℝ) (q : ℝ × ℝ) : ℝ := b * q.1 / q.2
/-- Reaction coefficient `k(x, u) = x u` for Case B. -/
noncomputable def caseBK (q : ℝ × ℝ) : ℝ := q.1 * q.2
lemma caseBF_def (a : ℝ) (q : ℝ × ℝ) : caseBF a q = a * q.1 ^ 4 * q.2 := by rfl
lemma caseBH_def (b : ℝ) (q : ℝ × ℝ) : caseBH b q = b * q.1 / q.2 := by rfl
lemma caseBK_def (q : ℝ × ℝ) : caseBK q = q.1 * q.2 := by rfl
/-- First symmetry generator `-t ∂_t + x ∂_x - u ∂_u` for Case B. -/
def caseBX1 : PointVectorField2D :=
  -PointVectorField2D.scaleT + PointVectorField2D.scaleX - PointVectorField2D.scaleU
/-- Second symmetry generator `∂_t` for Case B. -/
def caseBX2 : PointVectorField2D := PointVectorField2D.transT
lemma caseBX1_def : caseBX1 =
    -PointVectorField2D.scaleT + PointVectorField2D.scaleX - PointVectorField2D.scaleU := by rfl
lemma caseBX2_def : caseBX2 = PointVectorField2D.transT := by rfl

section CaseBHelpers
private lemma contDiffAt_caseBF (a : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseBF a) q :=
  (contDiffAt_const.mul (contDiffAt_fst.pow 4)).mul contDiffAt_snd
private lemma differentiableAt_caseBH (b : ℝ) {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    DifferentiableAt ℝ (caseBH b) q := by
  change DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (b * z.1) * z.2⁻¹) q
  exact ((differentiableAt_const b).fun_mul differentiableAt_fst).fun_mul
    (differentiableAt_snd.fun_inv hu)
private lemma partial1_caseBH (b : ℝ) (q : ℝ × ℝ) : partial1 (caseBH b) q = b / q.2 := by
  rw [partial1_def]; change deriv (fun τ : ℝ ↦ b * τ / q.2) q.1 = _
  rw [(((hasDerivAt_id' q.1).const_mul b).div_const q.2).deriv]; ring
private lemma partial2_caseBH (b : ℝ) {q : ℝ × ℝ} (hu : q.2 ≠ 0) :
    partial2 (caseBH b) q = -(b * q.1) / q.2 ^ 2 := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ b * q.1 / τ) q.2 = _
  rw [((hasDerivAt_const q.2 (b * q.1)).fun_div (hasDerivAt_id' q.2) hu).deriv]; ring
private lemma caseBX1_comps :
    caseBX1.xi = (fun q : ℝ × ℝ × ℝ ↦ q.1) ∧ caseBX1.eta = (fun q : ℝ × ℝ × ℝ ↦ -q.2.1) ∧
    caseBX1.phi = (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) :=
  ⟨by ext q; simp [caseBX1_def], by ext q; simp [caseBX1_def], by ext q; simp [caseBX1_def]⟩
private lemma contDiffAt_caseBX1 (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseBX1.xi p ∧ ContDiffAt ℝ 2 caseBX1.eta p ∧
    ContDiffAt ℝ 2 caseBX1.phi p :=
  ⟨caseBX1_comps.1.symm ▸ contDiffAt_fst, caseBX1_comps.2.1.symm ▸ contDiffAt_snd.fst.neg,
   caseBX1_comps.2.2.symm ▸ contDiffAt_snd.snd.neg⟩
end CaseBHelpers

/-- `caseBX1` (`-t ∂_t + x ∂_x - u ∂_u`) is a symmetry of Case B on `domainB` for all `a, b`. -/
theorem isSymmetry_caseBX1 (a b : ℝ) :
    IsSecondOrderPdeSymmetryOn domainB caseBX1 (grdcDelta (caseBF a) (caseBH b) caseBK) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_domainB
    (fun _ _ ↦ contDiffAt_caseBF a _) (fun _ hp ↦ differentiableAt_caseBH b hp)
    (fun _ _ ↦ differentiableAt_mul_coords _)
    (fun p _ ↦ (contDiffAt_caseBX1 p).1) (fun p _ ↦ (contDiffAt_caseBX1 p).2.1)
    (fun p _ ↦ (contDiffAt_caseBX1 p).2.2) fun p hp ↦ ?_
  have hu : p.2.2 ≠ 0 := hp
  rcases caseBX1_comps with ⟨hxi, heta, hphi⟩
  rw [isRestrictedGrdcDeterminingAt_iff]
  simp only [hxi, heta, hphi, partial_zero_fns.1, Pi.zero_apply, partialX_neg, partialX_snd_fst,
    partialX_snd_snd, partialU_neg, partialU_snd_fst, partialU_fst, neg_zero,
    show partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) = fun _ ↦ 1 from funext partialX_fst,
    show partialT (fun q : ℝ × ℝ × ℝ ↦ -q.2.1) p = -1 from by rw [partialT_neg, partialT_snd_fst],
    show partialU (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) p = -1 from by rw [partialU_neg, partialU_snd_snd],
    show partialX (fun q : ℝ × ℝ × ℝ ↦ -q.2.2) = 0 from funext fun _ ↦ by simp,
    partialT_neg, partialT_snd_snd, partialT_fst, partialX_const, mul_zero, sub_zero, true_and]
  have hf : caseBF a = fun z : ℝ × ℝ ↦ a * z.1 ^ 4 * z.2 := rfl
  have hk : caseBK = fun z : ℝ × ℝ ↦ z.1 * z.2 := rfl
  have h41 : (4 : ℕ) - 1 = 3 := rfl; have h42 : (4 : ℕ) - 2 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf, partial1_polyF, partial2_polyF, h41]; push_cast; ring
  · rw [hf, partial1_partial2_polyF, partial2_partial2_polyF, partial2_polyF, h41]; push_cast; ring
  · rw [hf, partial1_partial1_polyF, partial1_caseBH, partial1_partial2_polyF,
      partial2_caseBH b (q := (p.1, p.2.2)) hu, partial1_polyF, caseBH_def, h41, h42]
    push_cast; field_simp; ring
  · rw [hk, partial1_mul_coords, partial2_mul_coords]; ring

/-- `caseBX2` (`∂_t`) is a symmetry of Case B on `domainB` for all `a, b`. -/
theorem isSymmetry_caseBX2 (a b : ℝ) :
    IsSecondOrderPdeSymmetryOn domainB caseBX2 (grdcDelta (caseBF a) (caseBH b) caseBK) :=
  isSymmetry_grdc_transT isOpen_domainB (fun _ _ ↦ contDiffAt_caseBF a _)
    (fun _ hp ↦ differentiableAt_caseBH b hp) (fun _ _ ↦ differentiableAt_mul_coords _)

/-- Every linear combination `c₁ • caseBX1 + c₂ • caseBX2` is a symmetry of Case B on `domainB`
for all `a` and `b`. -/
theorem isSymmetry_caseB_comb (a b c₁ c₂ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainB (c₁ • caseBX1 + c₂ • caseBX2)
      (grdcDelta (caseBF a) (caseBH b) caseBK) :=
  isSymmetry_comb2 c₁ c₂ (isSymmetry_caseBX1 a b) (isSymmetry_caseBX2 a b)
    (fun p _ ↦ (contDiffAt_caseBX1 p).1) (fun p _ ↦ (contDiffAt_transT p).1)
    (fun p _ ↦ (contDiffAt_caseBX1 p).2.1) (fun p _ ↦ (contDiffAt_transT p).2.1)
    (fun p _ ↦ (contDiffAt_caseBX1 p).2.2) (fun p _ ↦ (contDiffAt_transT p).2.2)

end CaseB

/-! ### 3. Case C: `f(x, u) = a x exp(-u / b)`, `h(x, u) = x u`, `k(x, u) = c ± b u` -/

section CaseC

/-- Diffusion coefficient `f(x, u) = a x exp(-u / b)` for Case C. -/
noncomputable def caseCF (a b : ℝ) (q : ℝ × ℝ) : ℝ := a * q.1 * Real.exp (-q.2 / b)
/-- Convection coefficient `h(x, u) = x u` for Case C. -/
noncomputable def caseCH (q : ℝ × ℝ) : ℝ := q.1 * q.2
/-- Printed reaction coefficient `k(x, u) = c - b u` in Case C. -/
noncomputable def caseCKPaper (b c : ℝ) (q : ℝ × ℝ) : ℝ := c - b * q.2
/-- Repaired reaction coefficient `k(x, u) = c + b u` for Case C. -/
noncomputable def caseCKRepaired (b c : ℝ) (q : ℝ × ℝ) : ℝ := c + b * q.2
lemma caseCF_def (a b : ℝ) (q : ℝ × ℝ) : caseCF a b q = a * q.1 * Real.exp (-q.2 / b) := by rfl
lemma caseCH_def (q : ℝ × ℝ) : caseCH q = q.1 * q.2 := by rfl
lemma caseCKPaper_def (b c : ℝ) (q : ℝ × ℝ) : caseCKPaper b c q = c - b * q.2 := by rfl
lemma caseCKRepaired_def (b c : ℝ) (q : ℝ × ℝ) : caseCKRepaired b c q = c + b * q.2 := by rfl
/-- First generator `-(1/b) x exp(b t) ∂_x + exp(b t) ∂_u` for Case C. -/
noncomputable def caseCX1 (b : ℝ) : PointVectorField2D :=
  ⟨fun p ↦ -(1 / b) * p.1 * Real.exp (b * p.2.1), 0, fun p ↦ Real.exp (b * p.2.1)⟩
/-- Second generator `∂_t` for Case C. -/
def caseCX2 : PointVectorField2D := PointVectorField2D.transT
lemma caseCX1_def (b : ℝ) :
    caseCX1 b =
      ⟨fun p ↦ -(1 / b) * p.1 * Real.exp (b * p.2.1), 0, fun p ↦ Real.exp (b * p.2.1)⟩ := by rfl
lemma caseCX2_def : caseCX2 = PointVectorField2D.transT := by rfl

section CaseCHelpers
private lemma contDiffAt_caseCF (a b : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseCF a b) q :=
  (contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_snd.neg.div_const b).exp
private lemma differentiableAt_caseCK_paper (b c : ℝ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (caseCKPaper b c) q :=
  (differentiableAt_const c).fun_sub ((differentiableAt_const b).fun_mul differentiableAt_snd)
private lemma differentiableAt_caseCK_repaired (b c : ℝ) (q : ℝ × ℝ) :
    DifferentiableAt ℝ (caseCKRepaired b c) q :=
  (differentiableAt_const c).fun_add ((differentiableAt_const b).fun_mul differentiableAt_snd)
private lemma partial1_caseCF (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (caseCF a b) q = a * Real.exp (-q.2 / b) := by
  rw [partial1_def]; change deriv (fun τ : ℝ ↦ a * τ * Real.exp (-q.2 / b)) q.1 = _
  rw [(((hasDerivAt_id' q.1).const_mul a).mul_const (Real.exp (-q.2 / b))).deriv]; ring
private lemma partial2_caseCF (a b : ℝ) (q : ℝ × ℝ) :
    partial2 (caseCF a b) q = -(a * q.1 / b) * Real.exp (-q.2 / b) := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ a * q.1 * Real.exp (-τ / b)) q.2 = _
  have hd : HasDerivAt (fun τ : ℝ ↦ a * q.1 * Real.exp (-τ / b))
      (a * q.1 * (Real.exp (-q.2 / b) * (-1 / b))) q.2 := by
    simpa using ((hasDerivAt_id' q.2).neg.div_const b).exp.const_mul (a * q.1)
  rw [hd.deriv]; ring
private lemma partial1_partial1_caseCF (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (partial1 (caseCF a b)) q = 0 := by
  rw [show partial1 (caseCF a b) = fun z : ℝ × ℝ ↦ a * Real.exp (-z.2 / b) from
    funext (partial1_caseCF a b), partial1_def]; simp
private lemma partial1_partial2_caseCF (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (partial2 (caseCF a b)) q = -(a / b) * Real.exp (-q.2 / b) := by
  rw [show partial2 (caseCF a b) = fun z : ℝ × ℝ ↦ -(a * z.1 / b) * Real.exp (-z.2 / b) from
    funext (partial2_caseCF a b), partial1_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -(a * τ / b) * Real.exp (-q.2 / b))
      (-((a * 1) / b) * Real.exp (-q.2 / b)) q.1 := by
    simpa using ((((hasDerivAt_id' q.1).const_mul a).div_const b).neg).mul_const
      (Real.exp (-q.2 / b))
  rw [hd.deriv]; ring
private lemma partial2_partial2_caseCF (a b : ℝ) (q : ℝ × ℝ) :
    partial2 (partial2 (caseCF a b)) q = a * q.1 / b ^ 2 * Real.exp (-q.2 / b) := by
  rw [show partial2 (caseCF a b) = fun z : ℝ × ℝ ↦ -(a * z.1 / b) * Real.exp (-z.2 / b) from
    funext (partial2_caseCF a b), partial2_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -(a * q.1 / b) * Real.exp (-τ / b))
      (-(a * q.1 / b) * (Real.exp (-q.2 / b) * (-1 / b))) q.2 := by
    simpa using ((hasDerivAt_id' q.2).neg.div_const b).exp.const_mul (-(a * q.1 / b))
  rw [hd.deriv]; ring
private lemma partial1_caseCK_paper (b c : ℝ) (q : ℝ × ℝ) :
    partial1 (caseCKPaper b c) q = 0 := by rw [partial1_def]; simp [caseCKPaper_def]
private lemma partial2_caseCK_paper (b c : ℝ) (q : ℝ × ℝ) : partial2 (caseCKPaper b c) q = -b := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ c - b * τ) q.2 = _
  rw [((hasDerivAt_const q.2 c).fun_sub ((hasDerivAt_id' q.2).const_mul b)).deriv]; ring
private lemma partial1_caseCK_repaired (b c : ℝ) (q : ℝ × ℝ) :
    partial1 (caseCKRepaired b c) q = 0 := by rw [partial1_def]; simp [caseCKRepaired_def]
private lemma partial2_caseCK_repaired (b c : ℝ) (q : ℝ × ℝ) :
    partial2 (caseCKRepaired b c) q = b := by
  rw [partial2_def]; change deriv (fun τ : ℝ ↦ c + b * τ) q.2 = _
  rw [((hasDerivAt_const q.2 c).fun_add ((hasDerivAt_id' q.2).const_mul b)).deriv]; ring
private lemma caseCX1_xi (b : ℝ) :
    (caseCX1 b).xi = fun p ↦ -(1 / b) * p.1 * Real.exp (b * p.2.1) := rfl
private lemma caseCX1_eta (b : ℝ) : (caseCX1 b).eta = 0 := rfl
private lemma caseCX1_phi (b : ℝ) : (caseCX1 b).phi = fun p ↦ Real.exp (b * p.2.1) := rfl
private lemma contDiffAt_caseCX1 (b : ℝ) (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (caseCX1 b).xi p ∧ ContDiffAt ℝ 2 (caseCX1 b).eta p ∧
    ContDiffAt ℝ 2 (caseCX1 b).phi p :=
  ⟨(caseCX1_xi b).symm ▸ (contDiffAt_const.mul contDiffAt_fst).mul
      (contDiffAt_const.mul contDiffAt_snd.fst).exp,
   (caseCX1_eta b).symm ▸ contDiffAt_const,
   (caseCX1_phi b).symm ▸ (contDiffAt_const.mul contDiffAt_snd.fst).exp⟩
private lemma partialX_caseCX1_xi (b : ℝ) (p : ℝ × ℝ × ℝ) :
    partialX (caseCX1 b).xi p = -(1 / b) * Real.exp (b * p.2.1) := by
  rw [caseCX1_xi, partialX_def,
    (((hasDerivAt_id' p.1).const_mul (-(1 / b))).mul_const (Real.exp (b * p.2.1))).deriv]; ring
private lemma partialT_caseCX1_xi {b : ℝ} (_ : b ≠ 0) (p : ℝ × ℝ × ℝ) :
    partialT (caseCX1 b).xi p = -p.1 * Real.exp (b * p.2.1) := by
  rw [caseCX1_xi, partialT_def,
    ((((hasDerivAt_id' p.2.1).const_mul b).exp).const_mul (-(1 / b) * p.1)).deriv]; field_simp
private lemma partialX_partialX_caseCX1_xi (b : ℝ) (p : ℝ × ℝ × ℝ) :
    partialX (partialX (caseCX1 b).xi) p = 0 := by
  rw [show partialX (caseCX1 b).xi = fun q ↦ -(1 / b) * Real.exp (b * q.2.1) from
    funext (partialX_caseCX1_xi b), partialX_def]; simp
private lemma partialU_caseCX1_xi (b : ℝ) (p : ℝ × ℝ × ℝ) : partialU (caseCX1 b).xi p = 0 := by
  rw [caseCX1_xi, partialU_def]; simp
end CaseCHelpers

/-- `caseCX2` (`∂_t`) is a symmetry of Case C with the printed reaction term `c - b u` on
`ℝ × ℝ × ℝ`. -/
theorem isSymmetry_caseCX2_paper (a b c : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ caseCX2
      (grdcDelta (caseCF a b) caseCH (caseCKPaper b c)) :=
  isSymmetry_grdc_transT isOpen_univ (fun _ _ ↦ contDiffAt_caseCF a b _)
    (fun _ _ ↦ differentiableAt_mul_coords _) (fun _ _ ↦ differentiableAt_caseCK_paper b c _)

/-- `caseCX2` (`∂_t`) is a symmetry of Case C with the repaired reaction term `c + b u` on
`ℝ × ℝ × ℝ`. -/
theorem isSymmetry_caseCX2_repaired (a b c : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ caseCX2
      (grdcDelta (caseCF a b) caseCH (caseCKRepaired b c)) :=
  isSymmetry_grdc_transT isOpen_univ (fun _ _ ↦ contDiffAt_caseCF a b _)
    (fun _ _ ↦ differentiableAt_mul_coords _) (fun _ _ ↦ differentiableAt_caseCK_repaired b c _)

/-- Counterexample for Case C: for `b ≠ 0`, `caseCX1 b` fails to be a symmetry with the printed
reaction term `c - b u` (nonzero constant-term residual `2 * b` at `(0, 0, 0)`). -/
theorem not_isSymmetry_caseCX1_paper (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    ¬ IsSecondOrderPdeSymmetryOn Set.univ (caseCX1 b)
      (grdcDelta (caseCF a b) caseCH (caseCKPaper b c)) := by
  intro hsym; rw [isSecondOrderPdeSymmetryOn_iff] at hsym
  let q2 : Jet2Pt2D := ((0, 0, 0), (0, c), (0, 0, 0))
  have hΔ : grdcDelta (caseCF a b) caseCH (caseCKPaper b c) q2 = 0 := by
    rw [grdcDelta_def]; simp [q2, caseCF, caseCKPaper]
  have hact := hsym q2 (Set.mem_univ _) hΔ
  have hpu_xi : partialU (caseCX1 b).xi = 0 := funext (partialU_caseCX1_xi b)
  have hred := prolong2Action_grdcDelta_on_shell_reduced (h := caseCH)
    (contDiffAt_caseCF a b _) (differentiableAt_mul_coords _) (differentiableAt_caseCK_paper b c _)
    (contDiffAt_caseCX1 b q2.1).1 (contDiffAt_caseCX1 b q2.1).2.1
    (contDiffAt_caseCX1 b q2.1).2.2 hΔ
    (by rw [caseCX1_eta]; simp) (by rw [caseCX1_eta]; simp) (partialU_caseCX1_xi b _)
    (by rw [caseCX1_eta, partial_zero_fns.1]; simp)
    (by rw [caseCX1_eta, partial_zero_fns.2.2]; simp)
    (by rw [caseCX1_eta, partial_zero_fns.2.2]; simp)
    (by rw [hpu_xi]; simp) (by rw [hpu_xi]; simp)
  rw [hred] at hact
  have hφxx : partialX (partialX (caseCX1 b).phi) q2.1 = 0 := by
    have h : partialX (caseCX1 b).phi = 0 := funext fun _ ↦ by rw [caseCX1_phi, partialX_def]; simp
    rw [h]; simp
  rw [show partialT (caseCX1 b).phi q2.1 = b from by rw [caseCX1_phi, partialT_exp_mul]; simp [q2],
    show partialX (caseCX1 b).phi q2.1 = 0 from by rw [caseCX1_phi, partialX_def]; simp, hφxx,
    show partialU (caseCX1 b).phi q2.1 = 0 from by rw [caseCX1_phi, partialU_def]; simp,
    show partialT (caseCX1 b).eta q2.1 = 0 from by rw [caseCX1_eta]; simp,
    show (caseCX1 b).xi q2.1 = 0 from by rw [caseCX1_xi]; simp [q2],
    show (caseCX1 b).phi q2.1 = 1 from by rw [caseCX1_phi]; simp [q2],
    partial1_caseCK_paper, partial2_caseCK_paper] at hact
  simp only [q2, mul_zero, add_zero, sub_zero, zero_mul, sub_self] at hact; exact hb (by linarith)

/-- `caseCX1 b` (`-(1/b) x e^{b t} ∂_x + e^{b t} ∂_u`) is a symmetry of Case C with the repaired
reaction term `c + b u` on `ℝ × ℝ × ℝ` for all `a, c` and `b ≠ 0`. -/
theorem isSymmetry_caseCX1_repaired (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ (caseCX1 b)
      (grdcDelta (caseCF a b) caseCH (caseCKRepaired b c)) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_univ
    (fun _ _ ↦ contDiffAt_caseCF a b _) (fun _ _ ↦ differentiableAt_mul_coords _)
    (fun _ _ ↦ differentiableAt_caseCK_repaired b c _)
    (fun p _ ↦ (contDiffAt_caseCX1 b p).1) (fun p _ ↦ (contDiffAt_caseCX1 b p).2.1)
    (fun p _ ↦ (contDiffAt_caseCX1 b p).2.2) fun p _ ↦ ?_
  have hφx_fn : partialX (fun q : ℝ × ℝ × ℝ ↦ Real.exp (b * q.2.1)) = 0 :=
    funext fun _ ↦ by rw [partialX_def]; simp
  have hφu : partialU (fun q : ℝ × ℝ × ℝ ↦ Real.exp (b * q.2.1)) p = 0 := by
    rw [partialU_def]; simp
  have hpx_xi := partialX_caseCX1_xi b p; have hpt_xi := partialT_caseCX1_xi hb p
  have hpxx_xi := partialX_partialX_caseCX1_xi b p; have hpu_xi := partialU_caseCX1_xi b p
  rw [caseCX1_xi] at hpx_xi hpt_xi hpxx_xi hpu_xi
  rw [isRestrictedGrdcDeterminingAt_iff, caseCX1_xi, caseCX1_eta, caseCX1_phi]
  simp only [partial_zero_fns.1, partial_zero_fns.2.1, partial_zero_fns.2.2, Pi.zero_apply,
    hpx_xi, hpt_xi, hpxx_xi, hpu_xi, hφx_fn, hφu, partialT_exp_mul, mul_zero, sub_zero, zero_sub,
    add_zero, true_and]
  have hh : caseCH = fun z : ℝ × ℝ ↦ z.1 * z.2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partial1_caseCF, partial2_caseCF, caseCF]; ring
  · rw [partial1_partial2_caseCF, partial2_partial2_caseCF, partial2_caseCF]; ring
  · rw [partial1_partial1_caseCF, hh, partial1_mul_coords, partial2_mul_coords,
      partial1_partial2_caseCF, partial1_caseCF]; field_simp; ring
  · rw [partial1_caseCK_repaired, partial2_caseCK_repaired]; ring

/-- Every linear combination `c₁ • caseCX1 b + c₂ • caseCX2` is a symmetry of Case C with the
repaired reaction term `c + b u` on `ℝ × ℝ × ℝ` for all `a, c` and `b ≠ 0`. -/
theorem isSymmetry_caseC_repaired_comb (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c c₁ c₂ : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ (c₁ • caseCX1 b + c₂ • caseCX2)
      (grdcDelta (caseCF a b) caseCH (caseCKRepaired b c)) :=
  isSymmetry_comb2 c₁ c₂ (isSymmetry_caseCX1_repaired a hb c) (isSymmetry_caseCX2_repaired a b c)
    (fun p _ ↦ (contDiffAt_caseCX1 b p).1) (fun p _ ↦ (contDiffAt_transT p).1)
    (fun p _ ↦ (contDiffAt_caseCX1 b p).2.1) (fun p _ ↦ (contDiffAt_transT p).2.1)
    (fun p _ ↦ (contDiffAt_caseCX1 b p).2.2) (fun p _ ↦ (contDiffAt_transT p).2.2)

end CaseC

/-! ### 4. Case D: `f(x, u) = a x² u`, `h(x, u) = x u`, `k(x, u) = u` -/

section CaseD

/-- Diffusion coefficient `f(x, u) = a x² u` for Case D. -/
noncomputable def caseDF (a : ℝ) (q : ℝ × ℝ) : ℝ := a * q.1 ^ 2 * q.2
/-- Convection coefficient `h(x, u) = x u` for Case D. -/
noncomputable def caseDH (q : ℝ × ℝ) : ℝ := q.1 * q.2
/-- Reaction coefficient `k(x, u) = u` for Case D. -/
def caseDK (q : ℝ × ℝ) : ℝ := q.2
lemma caseDF_def (a : ℝ) (q : ℝ × ℝ) : caseDF a q = a * q.1 ^ 2 * q.2 := by rfl
lemma caseDH_def (q : ℝ × ℝ) : caseDH q = q.1 * q.2 := by rfl
lemma caseDK_def (q : ℝ × ℝ) : caseDK q = q.2 := by rfl
/-- First symmetry generator `∂_t` for Case D. -/
def caseDX1 : PointVectorField2D := PointVectorField2D.transT
/-- Second symmetry generator `x ∂_x` for Case D. -/
def caseDX2 : PointVectorField2D := PointVectorField2D.scaleX
/-- Missed third symmetry generator `e^{-t} ∂_t + u e^{-t} ∂_u` for Case D (excluded by `EG.tex`
Eq. (2.6)'s restricted condition `φ_u = η_t`). -/
noncomputable def caseDX3 : PointVectorField2D :=
  ⟨0, fun p ↦ Real.exp (-p.2.1), fun p ↦ p.2.2 * Real.exp (-p.2.1)⟩
/-- Fourth symmetry generator `x ln x ∂_x + 2 u ∂_u` for Case D on `{x > 0}` when `a = -1`. -/
noncomputable def caseDX4 : PointVectorField2D :=
  ⟨fun p ↦ p.1 * Real.log p.1, 0, fun p ↦ 2 * p.2.2⟩
lemma caseDX1_def : caseDX1 = PointVectorField2D.transT := by rfl
lemma caseDX2_def : caseDX2 = PointVectorField2D.scaleX := by rfl
lemma caseDX3_def :
    caseDX3 = ⟨0, fun p ↦ Real.exp (-p.2.1), fun p ↦ p.2.2 * Real.exp (-p.2.1)⟩ := by rfl
lemma caseDX4_def : caseDX4 = ⟨fun p ↦ p.1 * Real.log p.1, 0, fun p ↦ 2 * p.2.2⟩ := by rfl

section CaseDHelpers
private lemma contDiffAt_caseDF (a : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseDF a) q :=
  (contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul contDiffAt_snd
private lemma differentiableAt_caseDK (q : ℝ × ℝ) : DifferentiableAt ℝ caseDK q :=
  differentiableAt_snd
private lemma partial1_caseDK (q : ℝ × ℝ) : partial1 caseDK q = 0 := by
  rw [partial1_def]; simp [caseDK_def]
private lemma partial2_caseDK (q : ℝ × ℝ) : partial2 caseDK q = 1 := by
  rw [partial2_def]; simp [caseDK_def]
private lemma contDiffAt_caseDX3 (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 caseDX3.xi p ∧ ContDiffAt ℝ 2 caseDX3.eta p ∧
    ContDiffAt ℝ 2 caseDX3.phi p :=
  ⟨contDiffAt_const, (contDiffAt_snd.fst.neg).exp,
   contDiffAt_snd.snd.mul (contDiffAt_snd.fst.neg).exp⟩
private lemma contDiffAt_caseDX4 {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    ContDiffAt ℝ 2 caseDX4.xi p ∧ ContDiffAt ℝ 2 caseDX4.eta p ∧
    ContDiffAt ℝ 2 caseDX4.phi p :=
  ⟨contDiffAt_fst.mul (contDiffAt_fst.log hx.ne'), contDiffAt_const,
   contDiffAt_const.mul contDiffAt_snd.snd⟩
end CaseDHelpers

/-- `caseDX1` (`∂_t`) is a symmetry of Case D on `ℝ × ℝ × ℝ` for all `a`. -/
theorem isSymmetry_caseDX1 (a : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ caseDX1 (grdcDelta (caseDF a) caseDH caseDK) :=
  isSymmetry_grdc_transT isOpen_univ (fun _ _ ↦ contDiffAt_caseDF a _)
    (fun _ _ ↦ differentiableAt_mul_coords _) (fun _ _ ↦ differentiableAt_caseDK _)

/-- `caseDX2` (`x ∂_x`) is a symmetry of Case D on `ℝ × ℝ × ℝ` for all `a`. -/
theorem isSymmetry_caseDX2 (a : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ caseDX2 (grdcDelta (caseDF a) caseDH caseDK) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_univ
    (fun _ _ ↦ contDiffAt_caseDF a _) (fun _ _ ↦ differentiableAt_mul_coords _)
    (fun _ _ ↦ differentiableAt_caseDK _)
    (fun p _ ↦ (contDiffAt_scaleX p).1) (fun p _ ↦ (contDiffAt_scaleX p).2.1)
    (fun p _ ↦ (contDiffAt_scaleX p).2.2) fun p _ ↦ ?_
  rw [isRestrictedGrdcDeterminingAt_iff]
  simp only [show caseDX2.xi = fun q : ℝ × ℝ × ℝ ↦ q.1 from funext PointVectorField2D.scaleX_xi,
    show caseDX2.eta = 0 from funext PointVectorField2D.scaleX_eta,
    show caseDX2.phi = 0 from funext PointVectorField2D.scaleX_phi,
    partial_zero_fns.1, Pi.zero_apply, partialX_zero, partialU_zero, partialU_fst, partialT_zero,
    partialT_fst, show partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) = fun _ ↦ 1 from funext partialX_fst,
    partialX_const, mul_zero, sub_zero, add_zero, true_and]
  have hf : caseDF a = fun z : ℝ × ℝ ↦ a * z.1 ^ 2 * z.2 := rfl
  have hh : caseDH = fun z : ℝ × ℝ ↦ z.1 * z.2 := rfl
  have h21 : (2 : ℕ) - 1 = 1 := rfl; have h22 : (2 : ℕ) - 2 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf, partial1_polyF, h21]; push_cast; ring
  · rw [hf, partial1_partial2_polyF, partial2_polyF, h21]; push_cast; ring
  · rw [hf, partial1_partial1_polyF, partial1_polyF, hh, partial1_mul_coords, h21, h22]
    push_cast; ring
  · rw [partial1_caseDK]; ring

/-- Missed third symmetry `caseDX3 = e^{-t} ∂_t + u e^{-t} ∂_u` is a genuine Lie point symmetry
of Case D on `ℝ × ℝ × ℝ` for every real parameter `a`. -/
theorem isSymmetry_caseDX3 (a : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ caseDX3 (grdcDelta (caseDF a) caseDH caseDK) := by
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_determining isOpen_univ
    (fun _ _ ↦ contDiffAt_caseDF a _) (fun _ _ ↦ differentiableAt_mul_coords _)
    (fun _ _ ↦ differentiableAt_caseDK _)
    (fun p _ ↦ (contDiffAt_caseDX3 p).1) (fun p _ ↦ (contDiffAt_caseDX3 p).2.1)
    (fun p _ ↦ (contDiffAt_caseDX3 p).2.2) fun p _ ↦ ?_
  have hxi : caseDX3.xi = 0 := rfl
  have heta : caseDX3.eta = fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.2.1) := rfl
  have hphi : caseDX3.phi = fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-q.2.1) := rfl
  have hpx_eta : partialX caseDX3.eta p = 0 := by rw [heta, partialX_def]; simp
  have hpu_eta : partialU caseDX3.eta p = 0 := by rw [heta, partialU_def]; simp
  have hpt_eta : partialT (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.2.1)) p = -Real.exp (-p.2.1) := by
    rw [partialT_def]
    simpa using (((hasDerivAt_id' p.2.1).neg).exp).deriv
  have hpx_phi : partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-q.2.1)) = 0 :=
    funext fun q ↦ by rw [partialX_def]; simp
  have hpu_phi : partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-q.2.1)) =
      fun q ↦ Real.exp (-q.2.1) := funext fun q ↦ by
    rw [partialU_def]
    simp [((hasDerivAt_id' q.2.2).mul_const (Real.exp (-q.2.1))).deriv]
  have hpt_phi : partialT (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Real.exp (-q.2.1)) p =
      -p.2.2 * Real.exp (-p.2.1) := by
    rw [partialT_def]
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_id' p.2.1).neg).exp.const_mul p.2.2).deriv
  have hpx0 : partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialX_zero _
  have hpu0 : partialU (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialU_zero _
  have hpt0 : partialT (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialT_zero _
  have hpx_exp : partialX (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.2.1)) = 0 :=
    funext fun q ↦ by rw [partialX_def]; simp
  have hf : caseDF a = fun z : ℝ × ℝ ↦ a * z.1 ^ 2 * z.2 := rfl
  have hh : caseDH = fun z : ℝ × ℝ ↦ z.1 * z.2 := rfl
  rw [isGrdcDeterminingAt_iff]
  refine ⟨hpx_eta, hpu_eta, by rw [hxi]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hphi, hpu_phi, partialU_def]; simp
  · rw [hxi, heta, hphi, hf, partial2_polyF, hpt_eta, hpx0]
    simp only [Pi.zero_apply, mul_zero, zero_add]; ring
  · rw [hxi, heta, hphi, hf, partial2_partial2_polyF, partial2_polyF, hpu_phi, hpt_eta, hpx0]
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]; ring
  · rw [hxi, heta, hphi, hf, hh, partial1_partial2_polyF, partial1_polyF, partial2_mul_coords,
      hpx_phi, hpu_phi, hpx0, hpt0, hpx_exp, hpt_eta]
    simp only [Pi.zero_apply, partialX_zero, mul_zero, add_zero, sub_zero]; ring
  · rw [hxi, heta, hphi, hpx_phi, hpx0, partial1_caseDK, partial2_caseDK, caseDK_def, hpu_phi,
      hpt_phi, hpt_eta]
    simp only [Pi.zero_apply, mul_zero, sub_zero]; ring

/-- Why `EG.tex` missed `caseDX3`: at every `p ∈ ℝ³`, `caseDX3` violates the restricted
determining condition `φ_u = η_t` (`e^{-t} ≠ -e^{-t}`). -/
theorem not_isRestrictedGrdcDeterminingAt_caseDX3 (a : ℝ) (p : ℝ × ℝ × ℝ) :
    ¬ IsRestrictedGrdcDeterminingAt (caseDF a) caseDH caseDK caseDX3 p := by
  intro hres
  rw [isRestrictedGrdcDeterminingAt_iff] at hres
  have heq := hres.2.2.2.1
  have hpt : partialT caseDX3.eta p = -Real.exp (-p.2.1) := by
    rw [caseDX3_def, partialT_def]; simpa using (((hasDerivAt_id' p.2.1).neg).exp).deriv
  have hpu : partialU caseDX3.phi p = Real.exp (-p.2.1) := by
    rw [caseDX3_def, partialU_def]
    simp [((hasDerivAt_id' p.2.2).mul_const (Real.exp (-p.2.1))).deriv]
  rw [hpt, hpu] at heq
  exact (Real.exp_pos (-p.2.1)).ne' (by linarith)

/-- Every linear combination `c₁ • caseDX1 + c₂ • caseDX2` is a symmetry of Case D on
`ℝ × ℝ × ℝ` for all `a`. -/
theorem isSymmetry_caseD_comb (a c₁ c₂ : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ (c₁ • caseDX1 + c₂ • caseDX2)
      (grdcDelta (caseDF a) caseDH caseDK) :=
  isSymmetry_comb2 c₁ c₂ (isSymmetry_caseDX1 a) (isSymmetry_caseDX2 a)
    (fun p _ ↦ (contDiffAt_transT p).1) (fun p _ ↦ (contDiffAt_scaleX p).1)
    (fun p _ ↦ (contDiffAt_transT p).2.1) (fun p _ ↦ (contDiffAt_scaleX p).2.1)
    (fun p _ ↦ (contDiffAt_transT p).2.2) (fun p _ ↦ (contDiffAt_scaleX p).2.2)

/-- Every linear combination `c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3` is a symmetry of Case D
on `ℝ × ℝ × ℝ` for all `a`. -/
theorem isSymmetry_caseD_comb3 (a c₁ c₂ c₃ : ℝ) :
    IsSecondOrderPdeSymmetryOn Set.univ (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3)
      (grdcDelta (caseDF a) caseDH caseDK) := by
  have hc := contDiffAt_comb2 (U := Set.univ) c₁ c₂
    (fun p _ ↦ (contDiffAt_transT p).1) (fun p _ ↦ (contDiffAt_scaleX p).1)
    (fun p _ ↦ (contDiffAt_transT p).2.1) (fun p _ ↦ (contDiffAt_scaleX p).2.1)
    (fun p _ ↦ (contDiffAt_transT p).2.2) (fun p _ ↦ (contDiffAt_scaleX p).2.2)
  exact IsSecondOrderPdeSymmetryOn.add (isSymmetry_caseD_comb a c₁ c₂)
    ((isSymmetry_caseDX3 a).smul c₃) hc.1
    (fun p _ ↦ (funext (PointVectorField2D.smul_xi c₃ _)).symm ▸
      ((contDiffAt_caseDX3 p).1.const_smul c₃))
    hc.2.1
    (fun p _ ↦ (funext (PointVectorField2D.smul_eta c₃ _)).symm ▸
      ((contDiffAt_caseDX3 p).2.1.const_smul c₃))
    hc.2.2
    (fun p _ ↦ (funext (PointVectorField2D.smul_phi c₃ _)).symm ▸
      ((contDiffAt_caseDX3 p).2.2.const_smul c₃))

/-- When `a = -1`, Case D admits a fourth symmetry `caseDX4 = x ln x ∂_x + 2 u ∂_u` on
`{p : ℝ × ℝ × ℝ | 0 < p.1}` (also excluded by `φ_u = η_t`). -/
theorem isSymmetry_caseDX4 :
    IsSecondOrderPdeSymmetryOn {p : ℝ × ℝ × ℝ | 0 < p.1} caseDX4
      (grdcDelta (caseDF (-1)) caseDH caseDK) := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_determining hopen
    (fun _ _ ↦ contDiffAt_caseDF (-1) _) (fun _ _ ↦ differentiableAt_mul_coords _)
    (fun _ _ ↦ differentiableAt_caseDK _)
    (fun _ hp ↦ (contDiffAt_caseDX4 hp).1) (fun _ hp ↦ (contDiffAt_caseDX4 hp).2.1)
    (fun _ hp ↦ (contDiffAt_caseDX4 hp).2.2) fun p hp ↦ ?_
  have hx : p.1 ≠ 0 := hp.ne'
  have hxi : caseDX4.xi = fun q ↦ q.1 * Real.log q.1 := rfl
  have heta : caseDX4.eta = 0 := rfl
  have hphi : caseDX4.phi = fun q ↦ 2 * q.2.2 := rfl
  have hpx_xi : ∀ q : ℝ × ℝ × ℝ, 0 < q.1 →
      partialX (fun r : ℝ × ℝ × ℝ ↦ r.1 * Real.log r.1) q = Real.log q.1 + 1 := fun q hq ↦ by
    rw [partialX_def]; dsimp only
    have hd : HasDerivAt (fun τ : ℝ ↦ τ * Real.log τ)
        (1 * Real.log q.1 + q.1 * q.1⁻¹) q.1 :=
      (hasDerivAt_id' q.1).mul (Real.hasDerivAt_log hq.ne')
    have hq1 : q.1 * q.1⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
    linarith [hd.deriv]
  have hpxx_xi : partialX (partialX (fun r : ℝ × ℝ × ℝ ↦ r.1 * Real.log r.1)) p = p.1⁻¹ := by
    have hev : partialX (fun r : ℝ × ℝ × ℝ ↦ r.1 * Real.log r.1) =ᶠ[𝓝 p]
        fun q ↦ Real.log q.1 + 1 :=
      Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦ hpx_xi q hq
    rw [partialX_congr_nhds hev, partialX_def]
    exact ((Real.hasDerivAt_log hx).add_const 1).deriv
  have hpt_xi : partialT (fun r : ℝ × ℝ × ℝ ↦ r.1 * Real.log r.1) p = 0 := by
    rw [partialT_def]; simp
  have hpu_xi : partialU (fun r : ℝ × ℝ × ℝ ↦ r.1 * Real.log r.1) = 0 :=
    funext fun q ↦ by rw [partialU_def]; simp
  have hpx_phi : partialX (fun q : ℝ × ℝ × ℝ ↦ 2 * q.2.2) = 0 :=
    funext fun q ↦ by rw [partialX_def]; simp
  have hpt_phi : partialT (fun q : ℝ × ℝ × ℝ ↦ 2 * q.2.2) p = 0 := by
    rw [partialT_def]; simp
  have hpu_phi : partialU (fun q : ℝ × ℝ × ℝ ↦ 2 * q.2.2) = fun _ ↦ 2 := funext fun q ↦ by
    rw [partialU_def]
    simp [((hasDerivAt_id' q.2.2).const_mul 2).deriv]
  have hpx0 : partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialX_zero _
  have hpt0 : partialT (0 : ℝ × ℝ × ℝ → ℝ) = 0 := funext fun _ ↦ partialT_zero _
  have hf : caseDF (-1) = fun z : ℝ × ℝ ↦ (-1) * z.1 ^ 2 * z.2 := rfl
  have hh : caseDH = fun z : ℝ × ℝ ↦ z.1 * z.2 := rfl
  have h21 : (2 : ℕ) - 1 = 1 := rfl; have h22 : (2 : ℕ) - 2 = 0 := rfl
  rw [isGrdcDeterminingAt_iff]
  refine ⟨by rw [heta]; simp, by rw [heta]; simp, by rw [hxi, hpu_xi]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hphi, hpu_phi, partialU_def]; simp
  · rw [hxi, heta, hphi, hf, partial1_polyF, partial2_polyF, hpx_xi p hp, hpt0, h21]
    push_cast; simp only [Pi.zero_apply, zero_sub]; ring
  · rw [hxi, heta, hphi, hf, partial1_partial2_polyF, partial2_partial2_polyF, partial2_polyF,
      hpu_phi, hpx_xi p hp, hpt0, h21]
    push_cast; simp only [Pi.zero_apply, add_zero]; ring
  · rw [hxi, heta, hphi, hf, hh, partial1_partial1_polyF, partial1_mul_coords,
      partial1_partial2_polyF, partial2_mul_coords, partial1_polyF, partial2_polyF,
      hpt_xi, hpx_phi, hpu_phi, hpxx_xi, hpx_xi p hp, hpt0, h21, h22]
    push_cast; simp only [Pi.zero_apply, partialX_const, zero_sub, zero_add, mul_zero, add_zero]
    field_simp [hx]; ring
  · rw [hxi, heta, hphi, hpx_phi, hpt_phi, partial1_caseDK, partial2_caseDK, caseDK_def,
      hpu_phi, hpx0, hpt0]
    simp only [Pi.zero_apply, zero_sub, mul_zero, sub_zero]; ring

/-- At every `p`, `caseDX4` also violates the restricted determining condition `φ_u = η_t`
(`2 ≠ 0`). -/
theorem not_isRestrictedGrdcDeterminingAt_caseDX4 (a : ℝ) (p : ℝ × ℝ × ℝ) :
    ¬ IsRestrictedGrdcDeterminingAt (caseDF a) caseDH caseDK caseDX4 p := by
  intro hres
  rw [isRestrictedGrdcDeterminingAt_iff] at hres
  have heq := hres.2.2.2.1
  have hpu : partialU caseDX4.phi p = 2 := by
    rw [caseDX4_def, partialU_def]; simp [((hasDerivAt_id' p.2.2).const_mul 2).deriv]
  have hpt : partialT caseDX4.eta p = 0 := by rw [caseDX4_def]; simp
  rw [hpu, hpt] at heq
  norm_num at heq

end CaseD

end Papers.arxiv_1007_1113
