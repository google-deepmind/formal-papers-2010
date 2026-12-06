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

public import Papers.arxiv_1007_1113.SpecialCases

import Papers.arxiv_1007_1113.SpecialCasesHelpers
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Full Symmetry Classifications for Section 3 (Cases C and D)

Proves full necessity, sufficiency, and coefficient uniqueness (exhaustiveness) for the Lie point
symmetry algebras of Cases C and D of Section 3 (`EG.tex` lines 167–177), complementing the
sufficiency and counterexample results in `SpecialCases.lean` and the Case A/B classifications in
`SpecialCasesClassification.lean` and `SpecialCasesClassificationB.lean`.

## Main declarations

* `isSymmetry_caseC_repaired_iff`, `isSymmetry_caseC_paper_iff`, `caseC_comb_unique`:
  full classification of `C²` symmetries of Case C (`a ≠ 0`, `b ≠ 0`) on `ℝ × ℝ × ℝ`, showing
  exact 2D span `{caseCX1 b, caseCX2}` for `k(x, u) = c + b u` and 1D collapse `ℝ • caseCX2` for
  the source paper's printed `k(x, u) = c - b u`.
* `domainDPos`, `domainDNeg`, `isSymmetry_caseD_pos_iff_of_ne_neg_one`,
  `isSymmetry_caseD_pos_iff_of_neg_one`, `isSymmetry_caseD_iff`, `caseD_comb3_unique`,
  `caseD_comb4_unique_pos`: full classification of `C²` symmetries of Case D (`a ≠ 0`) on
  `domainDPos = {0 < x}` (3D for `a ≠ -1`, 4D including `caseDX4` for `a = -1`) and globally on
  `ℝ × ℝ × ℝ` (3D span `{caseDX1, caseDX2, caseDX3}` for all `a ≠ 0`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

/-! ### 1. Case C (`f = a x exp(-u/b)`, `h = x u`, `k = c ± b u`) -/

section CaseCClassification

private lemma contDiffAt_caseCF_c (a b : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseCF a b) q := by
  rw [show caseCF a b = fun z : ℝ × ℝ ↦ a * z.1 * Real.exp (-z.2 / b) from
    funext (caseCF_def a b)]
  exact (contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_snd.neg.div_const b).exp

private lemma differentiableAt_caseCH_c (q : ℝ × ℝ) : DifferentiableAt ℝ caseCH q := by
  rw [show caseCH = fun z : ℝ × ℝ ↦ z.1 * z.2 from funext caseCH_def]
  exact differentiableAt_fst.fun_mul differentiableAt_snd

private lemma partial1_caseCF_c (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (caseCF a b) q = a * Real.exp (-q.2 / b) := by
  rw [partial1_def]; simp only [caseCF_def]
  simp [((hasDerivAt_id' q.1).const_mul a |>.mul_const (Real.exp (-q.2 / b))).deriv]

private lemma partial2_caseCF_c (a b : ℝ) (q : ℝ × ℝ) :
    partial2 (caseCF a b) q = -(a * q.1 / b) * Real.exp (-q.2 / b) := by
  rw [partial2_def]; simp only [caseCF_def]
  have hd : HasDerivAt (fun τ : ℝ ↦ a * q.1 * Real.exp (-τ / b))
      (a * q.1 * (Real.exp (-q.2 / b) * (-1 / b))) q.2 :=
    (((hasDerivAt_id' q.2).neg.div_const b).exp).const_mul (a * q.1)
  rw [hd.deriv]; ring

private lemma partial1_partial1_caseCF_c (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (partial1 (caseCF a b)) q = 0 := by
  have hev : partial1 (caseCF a b) = fun z : ℝ × ℝ ↦ a * Real.exp (-z.2 / b) :=
    funext (partial1_caseCF_c a b)
  rw [hev, partial1_def]; simp

private lemma partial1_partial2_caseCF_c (a b : ℝ) (q : ℝ × ℝ) :
    partial1 (partial2 (caseCF a b)) q = -(a / b) * Real.exp (-q.2 / b) := by
  have hev : partial2 (caseCF a b) = fun z : ℝ × ℝ ↦ -(a * z.1 / b) * Real.exp (-z.2 / b) :=
    funext (partial2_caseCF_c a b)
  rw [hev, partial1_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -(a * τ / b) * Real.exp (-q.2 / b))
      (-(a * 1 / b) * Real.exp (-q.2 / b)) q.1 :=
    (((hasDerivAt_id' q.1).const_mul a).div_const b).neg.mul_const (Real.exp (-q.2 / b))
  rw [hd.deriv]; ring

private lemma partial2_partial2_caseCF_c (a b : ℝ) (q : ℝ × ℝ) :
    partial2 (partial2 (caseCF a b)) q = a * q.1 / b ^ 2 * Real.exp (-q.2 / b) := by
  have hev : partial2 (caseCF a b) = fun z : ℝ × ℝ ↦ -(a * z.1 / b) * Real.exp (-z.2 / b) :=
    funext (partial2_caseCF_c a b)
  rw [hev, partial2_def]; dsimp only
  have hd : HasDerivAt (fun τ : ℝ ↦ -(a * q.1 / b) * Real.exp (-τ / b))
      (-(a * q.1 / b) * (Real.exp (-q.2 / b) * (-1 / b))) q.2 :=
    (((hasDerivAt_id' q.2).neg.div_const b).exp).const_mul (-(a * q.1 / b))
  rw [hd.deriv]; ring

private lemma partial1_caseCH_c (q : ℝ × ℝ) : partial1 caseCH q = q.2 := by
  rw [partial1_def]; simp only [caseCH_def]
  simp [((hasDerivAt_id' q.1).mul_const q.2).deriv]

private lemma partial2_caseCH_c (q : ℝ × ℝ) : partial2 caseCH q = q.1 := by
  rw [partial2_def]; simp only [caseCH_def]
  simp [((hasDerivAt_id' q.2).const_mul q.1).deriv]

private lemma caseC_linear_solve {a b c s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi)
    (hsym : IsSecondOrderPdeSymmetryOn Set.univ X
      (grdcDelta (caseCF a b) caseCH (fun q : ℝ × ℝ ↦ c + s * q.2))) :
    ∃ c₁ c₂ : ℝ, (b - s) * c₁ = 0 ∧
      ∀ p : ℝ × ℝ × ℝ,
        X.xi p = -(1 / b) * c₁ * p.1 * Real.exp (b * p.2.1) ∧
        X.eta p = c₂ ∧
        X.phi p = c₁ * Real.exp (b * p.2.1) := by
  let k : ℝ × ℝ → ℝ := fun q ↦ c + s * q.2
  have hkd : ∀ q : ℝ × ℝ, DifferentiableAt ℝ k q := fun q ↦
    (differentiableAt_const c).fun_add ((differentiableAt_const s).fun_mul differentiableAt_snd)
  have hk1 : ∀ q : ℝ × ℝ, partial1 k q = 0 := fun q ↦ by
    rw [partial1_def]; simp [k]
  have hk2 : ∀ q : ℝ × ℝ, partial2 k q = s := fun q ↦ by
    rw [partial2_def]; simp [k]
  let U0 : Set (ℝ × ℝ × ℝ) := {p | p.1 ≠ 0}
  have hU0 : IsOpen U0 := isOpen_ne.preimage continuous_fst
  have hdet0 := (isSecondOrderPdeSymmetryOn_grdcDelta_iff hU0
    (fun p hp ↦ by
      rw [caseCF_def]
      exact mul_ne_zero (mul_ne_zero ha hp) (Real.exp_ne_zero _))
    (fun _ _ ↦ contDiffAt_caseCF_c a b _)
    (fun _ _ ↦ differentiableAt_caseCH_c _)
    (fun _ _ ↦ hkd _)
    (fun _ _ ↦ hxi.contDiffAt) (fun _ _ ↦ heta.contDiffAt) (fun _ _ ↦ hphi.contDiffAt)).mp
    (isSymmetry_mono (Set.subset_univ U0) hsym)
  have hdet : ∀ p : ℝ × ℝ × ℝ, p.1 ≠ 0 → _ := fun p hp ↦
    (isGrdcDeterminingAt_iff (caseCF a b) caseCH k X p).mp (hdet0 p hp)
  have hηx : ∀ p, partialX X.eta p = 0 :=
    eq_zero_of_eq_zero_dense_x
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialX (n := 1) heta.contDiffAt).continuous
      (fun p hp ↦ (hdet p hp).1)
  have hηu : ∀ p, partialU X.eta p = 0 :=
    eq_zero_of_eq_zero_dense_x
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialU (n := 1) heta.contDiffAt).continuous
      (fun p hp ↦ (hdet p hp).2.1)
  have hξu : ∀ p, partialU X.xi p = 0 :=
    eq_zero_of_eq_zero_dense_x
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialU (n := 1) hxi.contDiffAt).continuous
      (fun p hp ↦ (hdet p hp).2.2.1)
  have hφu : ∀ p, partialU X.phi p = 0 := by
    refine eq_zero_of_eq_zero_dense_x
      (contDiff_iff_contDiffAt.mpr fun _ ↦
        contDiffAt_partialU (n := 1) hphi.contDiffAt).continuous fun p hp ↦ ?_
    have h5 := (hdet p hp).2.2.2.2.1
    have h6 := (hdet p hp).2.2.2.2.2.1
    rw [partial1_caseCF_c, partial2_caseCF_c, caseCF_def] at h5
    rw [partial1_partial2_caseCF_c, partial2_partial2_caseCF_c, partial2_caseCF_c] at h6
    have hexp : Real.exp (-(p.2.2 / b)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hb] at h5 h6
    have hcomb : a * Real.exp (-(p.2.2 / b)) * b * p.1 * partialU X.phi p = 0 := by linarith
    exact (mul_eq_zero.mp hcomb).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hexp) hb) hp)
  have hφxu : ∀ p, partialX (partialU X.phi) p = 0 := fun p ↦ by
    rw [show partialU X.phi = 0 from funext hφu, partialX_zero]
  have hξ_u0 : ∀ p : ℝ × ℝ × ℝ, X.xi p = X.xi (p.1, p.2.1, 0) := fun p ↦
    eq_at_zero_u_of_partialU_eq_zero_univ (hxi.differentiable (by norm_num)) hξu p.1 p.2.1 p.2.2
  have hφ_u0 : ∀ p : ℝ × ℝ × ℝ, X.phi p = X.phi (p.1, p.2.1, 0) := fun p ↦
    eq_at_zero_u_of_partialU_eq_zero_univ (hphi.differentiable (by norm_num)) hφu p.1 p.2.1 p.2.2
  have hη_at_0 : ∀ p : ℝ × ℝ × ℝ, X.eta p = X.eta (0, p.2.1, 0) := fun p ↦
    (eq_at_zero_u_of_partialU_eq_zero_univ (heta.differentiable (by norm_num)) hηu
      p.1 p.2.1 p.2.2).trans
      (eq_at_zero_x_of_partialX_eq_zero_univ (heta.differentiable (by norm_num)) hηx
        p.1 p.2.1 0)
  let g : ℝ → ℝ := fun τ ↦ X.eta (0, τ, 0)
  have hg_c2 : ContDiff ℝ 2 g :=
    contDiff_iff_contDiffAt.mpr fun τ ↦ contDiffAt_sliceT heta.contDiffAt
  have hηt_eq : ∀ p : ℝ × ℝ × ℝ, partialT X.eta p = deriv g p.2.1 := fun p ↦ by
    have hev : X.eta =ᶠ[𝓝 p] fun q ↦ g q.2.1 := Filter.Eventually.of_forall hη_at_0
    rw [partialT_congr_nhds hev, partialT_def]
  have hξ_sub_u0 : ∀ p : ℝ × ℝ × ℝ,
      partialX X.xi p = partialX X.xi (p.1, p.2.1, 0) ∧
      partialT X.xi p = partialT X.xi (p.1, p.2.1, 0) ∧
      partialX (partialX X.xi) p = partialX (partialX X.xi) (p.1, p.2.1, 0) := fun p ↦ by
    have hev : X.xi =ᶠ[𝓝 p] fun q ↦ X.xi (q.1, q.2.1, 0) := Filter.Eventually.of_forall hξ_u0
    have hev0 : X.xi =ᶠ[𝓝 (p.1, p.2.1, 0)] fun q ↦ X.xi (q.1, q.2.1, 0) :=
      Filter.Eventually.of_forall hξ_u0
    have h1 : ∀ r, partialX X.xi r = deriv (fun z ↦ X.xi (z, r.2.1, 0)) r.1 := fun r ↦ by
      rw [partialX_congr_nhds (Filter.Eventually.of_forall hξ_u0), partialX_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [partialX_congr_nhds hev, partialX_congr_nhds hev0]; simp [partialX_def]
    · rw [partialT_congr_nhds hev, partialT_congr_nhds hev0]; simp [partialT_def]
    · rw [partialX_congr_nhds (Filter.Eventually.of_forall h1),
        partialX_congr_nhds (p := (p.1, p.2.1, 0)) (Filter.Eventually.of_forall h1)]
      simp [partialX_def]
  have hφ_sub_u0 : ∀ p : ℝ × ℝ × ℝ,
      partialX X.phi p = partialX X.phi (p.1, p.2.1, 0) := fun p ↦ by
    rw [partialX_congr_nhds (Filter.Eventually.of_forall hφ_u0),
      partialX_congr_nhds (p := (p.1, p.2.1, 0)) (Filter.Eventually.of_forall hφ_u0)]
    simp [partialX_def]
  have hEq5 : ∀ x t : ℝ, x ≠ 0 →
      b * X.xi (x, t, 0) - x * X.phi (x, t, 0) +
        b * x * (deriv g t - 2 * partialX X.xi (x, t, 0)) = 0 := fun x t hx ↦ by
    have h5 := (hdet (x, t, 0) hx).2.2.2.2.1
    rw [partial1_caseCF_c, partial2_caseCF_c, caseCF_def, hηt_eq] at h5
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one] at h5
    field_simp [hb] at h5
    have hmul : a * (b * X.xi (x, t, 0) - x * X.phi (x, t, 0) +
        b * x * (deriv g t - 2 * partialX X.xi (x, t, 0))) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha
  have hEq7_coeffs : ∀ x t : ℝ, x ≠ 0 →
      (partialT X.xi (x, t, 0) + x * X.phi (x, t, 0) = 0) ∧
      (X.xi (x, t, 0) + x * (deriv g t - partialX X.xi (x, t, 0)) = 0) ∧
      (-(a / b) * X.phi (x, t, 0) + a * (deriv g t - partialX X.xi (x, t, 0)) -
        2 * (a * x / b) * partialX X.phi (x, t, 0) -
        a * x * partialX (partialX X.xi) (x, t, 0) = 0) := fun x t hx ↦ by
    refine lin_indep_exp_u hb fun u ↦ ?_
    have h7 := (hdet (x, t, u) hx).2.2.2.2.2.2.1
    rw [partial1_partial1_caseCF_c, partial1_caseCH_c, partial1_partial2_caseCF_c,
      partial2_caseCH_c, partial1_caseCF_c, caseCH_def, partial2_caseCF_c, caseCF_def,
      hφxu, mul_zero, add_zero] at h7
    have hu_sub := hξ_sub_u0 (x, t, u)
    rw [hξ_u0 (x, t, u), hφ_u0 (x, t, u), hηt_eq (x, t, u),
      hu_sub.1, hu_sub.2.1, hu_sub.2.2, hφ_sub_u0 (x, t, u)] at h7
    dsimp only at h7
    linarith
  have hφ_eq_bξx : ∀ x t : ℝ, x ≠ 0 →
      X.phi (x, t, 0) = -b * partialX X.xi (x, t, 0) := fun x t hx ↦ by
    have e5 := hEq5 x t hx
    have c1 := (hEq7_coeffs x t hx).2.1
    have hmul : x * (X.phi (x, t, 0) + b * partialX X.xi (x, t, 0)) = 0 := by
      linear_combination b * c1 - e5
    linarith [(mul_eq_zero.mp hmul).resolve_left hx]
  have hηt_zero : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
    have hφx_1 : partialX X.phi (1, t, 0) = -b * partialX (partialX X.xi) (1, t, 0) := by
      have hev : X.phi =ᶠ[𝓝 (1, t, 0)] fun r ↦ -b * partialX X.xi r := by
        refine Filter.eventually_of_mem ((isOpen_ne.preimage continuous_fst).mem_nhds one_ne_zero)
          fun r hr ↦ ?_
        dsimp only
        rw [hφ_u0 r, (hξ_sub_u0 r).1]
        exact hφ_eq_bξx r.1 r.2.1 hr
      rw [partialX_congr_nhds hev, partialX_smul]
    have hxx_1 : partialX (partialX X.xi) (1, t, 0) = deriv g t := by
      have hrel : ∀ r : ℝ × ℝ × ℝ, r.1 ≠ 0 →
          r.1 * partialX X.xi r - X.xi r = r.1 * deriv g r.2.1 := fun r hr ↦ by
        rw [hξ_u0 r, (hξ_sub_u0 r).1]
        linarith [(hEq7_coeffs r.1 r.2.1 hr).2.1]
      have hev : (fun r : ℝ × ℝ × ℝ ↦ r.1 * partialX X.xi r - X.xi r) =ᶠ[𝓝 (1, t, 0)]
          fun r ↦ r.1 * deriv g r.2.1 :=
        Filter.eventually_of_mem ((isOpen_ne.preimage continuous_fst).mem_nhds one_ne_zero) hrel
      have heq_deriv := partialX_congr_nhds hev
      rw [partialX_def, partialX_def] at heq_deriv
      have hd_lhs := ((hasDerivAt_id' (1 : ℝ)).fun_mul (hasDerivAt_sliceX
        (differentiableAt_partialX (p := (1, t, 0)) hxi.contDiffAt))).fun_sub
        (hasDerivAt_sliceX (hxi.differentiable (by norm_num) (1, t, 0)))
      have hd_rhs := (hasDerivAt_id' (1 : ℝ)).mul_const (deriv g t)
      rw [hd_lhs.deriv, hd_rhs.deriv] at heq_deriv
      change 1 * partialX X.xi (1, t, 0) + 1 * partialX (partialX X.xi) (1, t, 0) -
        partialX X.xi (1, t, 0) = 1 * deriv g t at heq_deriv
      linarith
    have c2 := (hEq7_coeffs 1 t one_ne_zero).2.2
    rw [hφ_eq_bξx 1 t one_ne_zero, hφx_1] at c2
    have ha_sum : a * (deriv g t + 1 * partialX (partialX X.xi) (1, t, 0)) = 0 := by
      field_simp [hb] at c2 ⊢; linarith
    have hsum : deriv g t + partialX (partialX X.xi) (1, t, 0) = 0 := by
      linarith [(mul_eq_zero.mp ha_sum).resolve_left ha]
    linarith
  let c₂ : ℝ := g 0
  have hη_const : ∀ p : ℝ × ℝ × ℝ, X.eta p = c₂ := fun p ↦ by
    rw [hη_at_0 p]
    exact eq_const_of_deriv_eq_zero_univ (hg_c2.differentiable (by norm_num)) hηt_zero p.2.1
  let ψ : ℝ → ℝ := fun t ↦ -X.phi (0, t, 0) / b
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_sliceT hphi.contDiffAt).neg.div_const b
  have hφ_eq_ψ : ∀ p : ℝ × ℝ × ℝ, X.phi p = -b * ψ p.2.1 := fun p ↦ by
    rw [hφ_u0 p]
    have hpos : ∀ t : ℝ, ∀ x : ℝ, 0 < x → X.phi (x, t, 0) = -b * X.xi (1, t, 0) := fun t x hx ↦ by
      have heul : ∀ z : ℝ, 0 < z → z * deriv (fun τ ↦ X.xi (τ, t, 0)) z - X.xi (z, t, 0) = 0 :=
        fun z hz ↦ by
          have c1 := (hEq7_coeffs z t hz.ne').2.1
          rw [hηt_zero t, partialX_def] at c1; linarith
      have hξz : ∀ z : ℝ, 0 < z → X.xi (z, t, 0) = X.xi (1, t, 0) * z := fun z hz ↦
        ode_x_deriv_eq_self_Ioi
          (fun w _ ↦ ((hxi.differentiable (by norm_num) (w, t, 0)).comp w
            ((differentiableAt_id : DifferentiableAt ℝ id w).prodMk
              (differentiableAt_const (t, 0)))))
          heul hz
      have hξx : partialX X.xi (x, t, 0) = X.xi (1, t, 0) := by
        have hev : (fun τ ↦ X.xi (τ, t, 0)) =ᶠ[𝓝 x] fun τ ↦ X.xi (1, t, 0) * τ :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx) hξz
        rw [partialX_def, hev.deriv_eq]; simp [((hasDerivAt_id' x).const_mul _).deriv]
      rw [hφ_eq_bξx x t hx.ne', hξx]
    have hneg : ∀ t : ℝ, ∀ x : ℝ, x < 0 → X.phi (x, t, 0) = b * X.xi (-1, t, 0) := fun t x hx ↦ by
      have heul : ∀ z : ℝ, z < 0 → z * deriv (fun τ ↦ X.xi (τ, t, 0)) z - X.xi (z, t, 0) = 0 :=
        fun z hz ↦ by
          have c1 := (hEq7_coeffs z t hz.ne).2.1
          rw [hηt_zero t, partialX_def] at c1; linarith
      have hξz : ∀ z : ℝ, z < 0 → X.xi (z, t, 0) = -X.xi (-1, t, 0) * z := fun z hz ↦
        ode_x_deriv_eq_self_Iio
          (fun w _ ↦ ((hxi.differentiable (by norm_num) (w, t, 0)).comp w
            ((differentiableAt_id : DifferentiableAt ℝ id w).prodMk
              (differentiableAt_const (t, 0)))))
          heul hz
      have hξx : partialX X.xi (x, t, 0) = -X.xi (-1, t, 0) := by
        have hev : (fun τ ↦ X.xi (τ, t, 0)) =ᶠ[𝓝 x] fun τ ↦ -X.xi (-1, t, 0) * τ :=
          Filter.eventually_of_mem (Iio_mem_nhds hx) hξz
        rw [partialX_def, hev.deriv_eq]; simp [((hasDerivAt_id' x).const_mul _).deriv]
      rw [hφ_eq_bξx x t hx.ne, hξx]; ring
    have hlim_0 : ∀ t : ℝ, X.phi (0, t, 0) = -b * X.xi (1, t, 0) := fun t ↦ by
      have hlim := (hphi.continuous.continuousAt (x := (0, t, 0))).tendsto
      have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, t, (0 : ℝ))) atTop (𝓝 (0, t, 0)) :=
        tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
      have hc := hlim.comp ht
      have heq : (fun n : ℕ ↦ X.phi (((n : ℝ) + 1)⁻¹, t, 0)) = fun _ ↦ -b * X.xi (1, t, 0) := by
        ext n; exact hpos t _ (by positivity)
      change Tendsto (fun n : ℕ ↦ X.phi (((n : ℝ) + 1)⁻¹, t, 0)) atTop _ at hc
      rw [heq] at hc
      exact tendsto_nhds_unique hc tendsto_const_nhds
    have hmatch : ∀ t : ℝ, b * X.xi (-1, t, 0) = -b * X.xi (1, t, 0) := fun t ↦ by
      have hlim := (hphi.continuous.continuousAt (x := (0, t, 0))).tendsto
      have ht : Tendsto (fun n : ℕ ↦ (-(((n : ℝ) + 1)⁻¹), t, (0 : ℝ))) atTop (𝓝 (0, t, 0)) :=
        tendsto_neg_inv_nat_add_one.prodMk_nhds tendsto_const_nhds
      have hc := hlim.comp ht
      have heq : (fun n : ℕ ↦ X.phi (-(((n : ℝ) + 1)⁻¹), t, 0)) =
          fun _ ↦ b * X.xi (-1, t, 0) := by
        ext n; exact hneg t _ (neg_lt_zero.mpr (by positivity))
      change Tendsto (fun n : ℕ ↦ X.phi (-(((n : ℝ) + 1)⁻¹), t, 0)) atTop _ at hc
      rw [heq] at hc
      rw [← hlim_0 t]
      exact (tendsto_nhds_unique hc tendsto_const_nhds).symm
    have hψ_val : -b * ψ p.2.1 = X.phi (0, p.2.1, 0) := by
      dsimp only [ψ]; field_simp [hb]
    rw [hψ_val, hlim_0 p.2.1]
    rcases lt_trichotomy p.1 0 with hx | hx | hx
    · rw [hneg p.2.1 p.1 hx, hmatch p.2.1]
    · rw [hx, hlim_0 p.2.1]
    · rw [hpos p.2.1 p.1 hx]
  have hξ_eq_ψ : ∀ p : ℝ × ℝ × ℝ, X.xi p = ψ p.2.1 * p.1 := fun p ↦ by
    rw [hξ_u0 p]
    have hpos_fun : ∀ t : ℝ, ∀ z : ℝ, 0 < z → X.xi (z, t, 0) = ψ t * z := fun t z hz ↦ by
      have heul : ∀ w : ℝ, 0 < w → w * deriv (fun τ ↦ X.xi (τ, t, 0)) w -
          X.xi (w, t, 0) = 0 := fun w hw ↦ by
        have c1 := (hEq7_coeffs w t hw.ne').2.1
        rw [hηt_zero t, partialX_def] at c1; linarith
      have hξz := ode_x_deriv_eq_self_Ioi
        (fun w _ ↦ ((hxi.differentiable (by norm_num) (w, t, 0)).comp w
          ((differentiableAt_id : DifferentiableAt ℝ id w).prodMk
            (differentiableAt_const (t, 0)))))
        heul hz
      dsimp only [Function.comp_def] at hξz
      have h1 := hφ_eq_ψ (1, t, 0)
      rw [hφ_eq_bξx 1 t one_ne_zero] at h1
      have h2 := (hEq7_coeffs 1 t one_ne_zero).2.1
      rw [hηt_zero t] at h2
      have hξ1 : partialX X.xi (1, t, 0) = X.xi (1, t, 0) := by linarith
      rw [hξ1] at h1
      dsimp only at h1
      have hm : X.xi (1, t, 0) = ψ t := by
        linarith [(mul_eq_zero.mp (by linarith : b * (ψ t - X.xi (1, t, 0)) = 0)).resolve_left hb]
      rw [hξz, hm]
    rcases lt_trichotomy p.1 0 with hx | hx | hx
    · have heul : ∀ z : ℝ, z < 0 → z * deriv (fun τ ↦ X.xi (τ, p.2.1, 0)) z -
          X.xi (z, p.2.1, 0) = 0 := fun z hz ↦ by
        have c1 := (hEq7_coeffs z p.2.1 hz.ne).2.1
        rw [hηt_zero p.2.1, partialX_def] at c1; linarith
      have hξz := ode_x_deriv_eq_self_Iio
        (fun w _ ↦ ((hxi.differentiable (by norm_num) (w, p.2.1, 0)).comp w
          ((differentiableAt_id : DifferentiableAt ℝ id w).prodMk
            (differentiableAt_const (p.2.1, 0)))))
        heul hx
      dsimp only [Function.comp_def] at hξz
      have h1 := hφ_eq_ψ (-1, p.2.1, 0)
      have h2 := (hEq7_coeffs (-1) p.2.1 (by norm_num)).2.1
      rw [hφ_eq_bξx (-1) p.2.1 (by norm_num)] at h1
      rw [hηt_zero p.2.1] at h2
      have hξx : partialX X.xi (-1, p.2.1, 0) = -X.xi (-1, p.2.1, 0) := by linarith
      rw [hξx] at h1
      dsimp only at h1
      have hmatch : -X.xi (-1, p.2.1, 0) = ψ p.2.1 := by
        linarith [(mul_eq_zero.mp
          (by linarith : b * (ψ p.2.1 - (-X.xi (-1, p.2.1, 0))) = 0)).resolve_left hb]
      rw [hξz, hmatch]
    · have h0 : X.xi (0, p.2.1, 0) = 0 := by
        have hlim := (hxi.continuous.continuousAt (x := (0, p.2.1, 0))).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, p.2.1, (0 : ℝ))) atTop
            (𝓝 (0, p.2.1, 0)) :=
          tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, p.2.1, 0)) =
            fun n : ℕ ↦ ψ p.2.1 * ((n : ℝ) + 1)⁻¹ := by
          ext n; exact hpos_fun p.2.1 _ (by positivity)
        have hrhs : Tendsto (fun n : ℕ ↦ ψ p.2.1 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_nat_add_one_pos.const_mul (ψ p.2.1)
        change Tendsto (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, p.2.1, 0)) atTop _ at hc
        rw [heq] at hc
        exact tendsto_nhds_unique hc hrhs
      rw [hx, h0, mul_zero]
    · exact hpos_fun p.2.1 p.1 hx
  have hψ_ode : ∀ t : ℝ, deriv ψ t = b * ψ t := fun t ↦ by
    have c0 := (hEq7_coeffs 1 t one_ne_zero).1
    have hpt : partialT X.xi (1, t, 0) = deriv ψ t := by
      rw [partialT_congr_nhds (Filter.Eventually.of_forall hξ_eq_ψ), partialT_def]
      simp
    rw [hpt, hφ_eq_ψ (1, t, 0), one_mul] at c0
    linarith
  have hψ_sol : ∀ t : ℝ, ψ t = ψ 0 * Real.exp (b * t) :=
    ode_deriv_eq_mul_univ b (hψ_c2.differentiable (by norm_num)) hψ_ode
  have hEq8_0 : (b - s) * (-b * ψ 0) = 0 := by
    have h8 := (hdet (1, 0, 0) one_ne_zero).2.2.2.2.2.2.2
    have hφt : partialT X.phi (1, 0, 0) = -b * deriv ψ 0 := by
      rw [partialT_congr_nhds (Filter.Eventually.of_forall hφ_eq_ψ), partialT_def]; simp
    have hφx : partialX X.phi (1, 0, 0) = 0 := by
      rw [partialX_congr_nhds (Filter.Eventually.of_forall hφ_eq_ψ), partialX_def]; simp
    have hφxx : partialX (partialX X.phi) (1, 0, 0) = 0 := by
      have hpx : partialX X.phi = 0 := funext fun r ↦ by
        rw [partialX_congr_nhds (Filter.Eventually.of_forall hφ_eq_ψ), partialX_def]; simp
      rw [hpx, partialX_zero]
    rw [partial1_caseCF_c, caseCH_def, caseCF_def, hk1, hk2, hφt, hφx, hφxx, hφu,
      hηt_eq (1, 0, 0), hηt_zero 0, hφ_eq_ψ (1, 0, 0), hψ_ode 0] at h8
    dsimp only at h8
    linarith
  refine ⟨-b * ψ 0, c₂, hEq8_0, fun p ↦ ⟨?_, hη_const p, ?_⟩⟩
  · rw [hξ_eq_ψ p, hψ_sol p.2.1]; field_simp [hb]
  · rw [hφ_eq_ψ p, hψ_sol p.2.1]; ring

/-- Full classification of `C²` symmetries of Case C with the repaired reaction `k(x, u) = c + b u`
on `ℝ × ℝ × ℝ` (`a ≠ 0`, `b ≠ 0`). -/
theorem isSymmetry_caseC_repaired_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi) :
    IsSecondOrderPdeSymmetryOn Set.univ X (grdcDelta (caseCF a b) caseCH (caseCKRepaired b c)) ↔
      ∃ c₁ c₂ : ℝ, X = c₁ • caseCX1 b + c₂ • caseCX2 := by
  constructor
  · intro hsym
    have hsym' : IsSecondOrderPdeSymmetryOn Set.univ X
        (grdcDelta (caseCF a b) caseCH (fun q : ℝ × ℝ ↦ c + b * q.2)) := by
      convert hsym using 2; ext q2; simp [caseCKRepaired_def]
    obtain ⟨c₁, c₂, _, hform⟩ := caseC_linear_solve ha hb hxi heta hphi hsym'
    refine ⟨c₁, c₂, PointVectorField2D.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
      (funext fun p ↦ ?_)⟩
    · rw [(hform p).1]; simp [caseCX1_def, caseCX2_def]; ring
    · rw [(hform p).2.1]; simp [caseCX1_def, caseCX2_def]
    · rw [(hform p).2.2]; simp [caseCX1_def, caseCX2_def]
  · rintro ⟨c₁, c₂, rfl⟩
    exact isSymmetry_caseC_repaired_comb a hb c c₁ c₂

/-- Exhaustive classification of `C²` symmetries of Case C with the paper's printed reaction
`k(x, u) = c - b u` (`a ≠ 0`, `b ≠ 0`): the printed sign forces `c₁ = 0`, collapsing the symmetry
algebra to the 1D time-translation span `ℝ • caseCX2`. -/
theorem isSymmetry_caseC_paper_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi) :
    IsSecondOrderPdeSymmetryOn Set.univ X (grdcDelta (caseCF a b) caseCH (caseCKPaper b c)) ↔
      ∃ c₂ : ℝ, X = c₂ • caseCX2 := by
  constructor
  · intro hsym
    have hsym' : IsSecondOrderPdeSymmetryOn Set.univ X
        (grdcDelta (caseCF a b) caseCH (fun q : ℝ × ℝ ↦ c + (-b) * q.2)) := by
      convert hsym using 2; ext q2; simp [caseCKPaper_def, sub_eq_add_neg, neg_mul]
    obtain ⟨c₁, c₂, hc1, hform⟩ := caseC_linear_solve ha hb hxi heta hphi hsym'
    have hc1_eq : c₁ = 0 := by
      have h2b : b - (-b) = 2 * b := by ring
      rw [h2b] at hc1
      exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero two_ne_zero hb)
    refine ⟨c₂, PointVectorField2D.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
      (funext fun p ↦ ?_)⟩
    · rw [(hform p).1, hc1_eq]; simp [caseCX2_def]
    · rw [(hform p).2.1]; simp [caseCX2_def]
    · rw [(hform p).2.2, hc1_eq]; simp [caseCX2_def]
  · rintro ⟨c₂, rfl⟩
    exact (isSymmetry_caseCX2_paper a b c).smul c₂

/-- Coefficient uniqueness for Case C on `Set.univ` (`b ≠ 0`). -/
theorem caseC_comb_unique {b c₁ c₂ : ℝ}
    (heta : Set.EqOn (c₁ • caseCX1 b + c₂ • caseCX2).eta 0 Set.univ)
    (hphi : Set.EqOn (c₁ • caseCX1 b + c₂ • caseCX2).phi 0 Set.univ) :
    c₁ = 0 ∧ c₂ = 0 := by
  have ht := heta (Set.mem_univ ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
  have hp := hphi (Set.mem_univ ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
  simp only [Pi.zero_apply, PointVectorField2D.add_eta, PointVectorField2D.smul_eta,
    PointVectorField2D.add_phi, PointVectorField2D.smul_phi, caseCX1_def, caseCX2_def,
    PointVectorField2D.transT_eta, PointVectorField2D.transT_phi, mul_zero, zero_add, add_zero,
    mul_one, Real.exp_zero] at ht hp
  exact ⟨hp, ht⟩

end CaseCClassification

/-! ### 2. Case D (`f = a x² u`, `h = x u`, `k = u`) -/

section CaseDClassification

/-- Positive-`x` open half-space `{(x, t, u) | 0 < x}` for Case D (`caseDX4` when `a = -1`). -/
def domainDPos : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1}

/-- Negative-`x` open half-space `{(x, t, u) | x < 0}` for Case D. -/
def domainDNeg : Set (ℝ × ℝ × ℝ) := {p | p.1 < 0}

lemma domainDPos_def : domainDPos = {p : ℝ × ℝ × ℝ | 0 < p.1} := by rfl
lemma domainDNeg_def : domainDNeg = {p : ℝ × ℝ × ℝ | p.1 < 0} := by rfl
lemma mem_domainDPos_iff (p : ℝ × ℝ × ℝ) : p ∈ domainDPos ↔ 0 < p.1 := by rfl
lemma mem_domainDNeg_iff (p : ℝ × ℝ × ℝ) : p ∈ domainDNeg ↔ p.1 < 0 := by rfl

theorem isOpen_domainDPos : IsOpen domainDPos := isOpen_lt continuous_const continuous_fst
theorem isOpen_domainDNeg : IsOpen domainDNeg := isOpen_lt continuous_fst continuous_const

private lemma contDiffAt_caseDF_d (a : ℝ) (q : ℝ × ℝ) : ContDiffAt ℝ 2 (caseDF a) q := by
  rw [show caseDF a = fun z : ℝ × ℝ ↦ a * z.1 ^ 2 * z.2 from funext (caseDF_def a)]
  exact (contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul contDiffAt_snd

private lemma differentiableAt_caseDH_d (q : ℝ × ℝ) : DifferentiableAt ℝ caseDH q := by
  rw [show caseDH = fun z : ℝ × ℝ ↦ z.1 * z.2 from funext caseDH_def]
  exact differentiableAt_fst.fun_mul differentiableAt_snd

private lemma differentiableAt_caseDK_d (q : ℝ × ℝ) : DifferentiableAt ℝ caseDK q := by
  rw [show caseDK = fun z : ℝ × ℝ ↦ z.2 from funext caseDK_def]
  exact differentiableAt_snd

private lemma partial1_caseDF_d (a : ℝ) (q : ℝ × ℝ) :
    partial1 (caseDF a) q = 2 * a * q.1 * q.2 := by
  rw [partial1_def]; simp only [caseDF_def]
  rw [(((hasDerivAt_pow 2 q.1).const_mul a).mul_const q.2).deriv]; ring

private lemma partial2_caseDF_d (a : ℝ) (q : ℝ × ℝ) :
    partial2 (caseDF a) q = a * q.1 ^ 2 := by
  rw [partial2_def]; simp only [caseDF_def]
  rw [((hasDerivAt_id' q.2).const_mul (a * q.1 ^ 2)).deriv]; ring

private lemma partial1_partial1_caseDF_d (a : ℝ) (q : ℝ × ℝ) :
    partial1 (partial1 (caseDF a)) q = 2 * a * q.2 := by
  have hev : partial1 (caseDF a) = fun z : ℝ × ℝ ↦ 2 * a * z.1 * z.2 :=
    funext (partial1_caseDF_d a)
  rw [hev, partial1_def]; dsimp only
  rw [(((hasDerivAt_id' q.1).const_mul (2 * a)).mul_const q.2).deriv]; ring

private lemma partial1_partial2_caseDF_d (a : ℝ) (q : ℝ × ℝ) :
    partial1 (partial2 (caseDF a)) q = 2 * a * q.1 := by
  have hev : partial2 (caseDF a) = fun z : ℝ × ℝ ↦ a * z.1 ^ 2 := funext (partial2_caseDF_d a)
  rw [hev, partial1_def]; dsimp only
  rw [((hasDerivAt_pow 2 q.1).const_mul a).deriv]; ring

private lemma partial2_partial2_caseDF_d (a : ℝ) (q : ℝ × ℝ) :
    partial2 (partial2 (caseDF a)) q = 0 := by
  have hev : partial2 (caseDF a) = fun z : ℝ × ℝ ↦ a * z.1 ^ 2 := funext (partial2_caseDF_d a)
  rw [hev, partial2_def]; simp

private lemma partial1_caseDH_d (q : ℝ × ℝ) : partial1 caseDH q = q.2 := by
  rw [partial1_def]; simp only [caseDH_def]
  simp [((hasDerivAt_id' q.1).mul_const q.2).deriv]

private lemma partial2_caseDH_d (q : ℝ × ℝ) : partial2 caseDH q = q.1 := by
  rw [partial2_def]; simp only [caseDH_def]
  simp [((hasDerivAt_id' q.2).const_mul q.1).deriv]

private lemma partial1_caseDK_d (q : ℝ × ℝ) : partial1 caseDK q = 0 := by
  rw [partial1_def]; simp [caseDK_def]

private lemma partial2_caseDK_d (q : ℝ × ℝ) : partial2 caseDK q = 1 := by
  rw [partial2_def]; simp [caseDK_def]

private lemma caseD_half_constraints {U : Set (ℝ × ℝ × ℝ)} {a s0 : ℝ} {X : PointVectorField2D}
    (ha : a ≠ 0) (hs0 : s0 ≠ 0) (hU : IsOpen U)
    (hx_ne : ∀ p ∈ U, p.1 ≠ 0)
    (hU_u : ∀ {p : ℝ × ℝ × ℝ} (u : ℝ), p ∈ U → (p.1, p.2.1, u) ∈ U)
    (hU_t : ∀ {p : ℝ × ℝ × ℝ} (t : ℝ), p ∈ U → (p.1, t, p.2.2) ∈ U)
    (hs0_in : ∀ t u : ℝ, (s0, t, u) ∈ U)
    (hline_x : ∀ {p : ℝ × ℝ × ℝ}, p ∈ U → (∀ τ ∈ Set.uIcc p.1 s0, (τ, p.2.1, 0) ∈ U))
    (hsym : IsSecondOrderPdeSymmetryOn U X (grdcDelta (caseDF a) caseDH caseDK))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) :
    ∃ c₁ c₃ : ℝ,
      let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
      (∀ x : ℝ, (x, 0, 0) ∈ U →
        (7 * a * x * deriv (fun z ↦ z * deriv ξ₀ z - ξ₀ z) x =
          (6 * a - 1) * (x * deriv ξ₀ x - ξ₀ x)) ∧
        12 * (a + 1) ^ 2 * (x * deriv ξ₀ x - ξ₀ x) = 0) ∧
      ∀ p ∈ U,
        X.xi p = ξ₀ p.1 ∧
        X.eta p = c₁ + c₃ * Real.exp (-p.2.1) ∧
        X.phi p = (2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) / p.1 + c₃ * Real.exp (-p.2.1)) * p.2.2 := by
  let U0 : Set (ℝ × ℝ × ℝ) := {p ∈ U | p.2.2 ≠ 0}
  have hU0 : IsOpen U0 := hU.inter (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
  have hdet0 := (isSecondOrderPdeSymmetryOn_grdcDelta_iff hU0
    (fun p hp ↦ by
      rw [caseDF_def]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 (hx_ne p hp.1))) hp.2)
    (fun _ _ ↦ contDiffAt_caseDF_d a _)
    (fun _ _ ↦ differentiableAt_caseDH_d _)
    (fun _ _ ↦ differentiableAt_caseDK_d _)
    (fun p hp ↦ hxi p hp.1) (fun p hp ↦ heta p hp.1) (fun p hp ↦ hphi p hp.1)).mp
    (isSymmetry_mono (fun _ hp ↦ hp.1) hsym)
  have hdet : ∀ p ∈ U0, _ := fun p hp ↦
    (isGrdcDeterminingAt_iff (caseDF a) caseDH caseDK X p).mp (hdet0 p hp)
  have dense_u : ∀ {F : ℝ × ℝ × ℝ → ℝ},
      (∀ p ∈ U, ContinuousAt F p) → (∀ p ∈ U0, F p = 0) → ∀ p ∈ U, F p = 0 := by
    intro F hFc hF0 p hp
    by_cases hpu : p.2.2 = 0
    · have ht : Tendsto (fun n : ℕ ↦ (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop (𝓝 p) := by
        have hp' : (p.1, p.2.1, (0 : ℝ)) = p := by rw [← hpu]
        rw [← hp']
        exact tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one_pos)
      have hlim := (hFc p hp).tendsto.comp ht
      have hconst : (fun n : ℕ ↦ F (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
        ext n; exact hF0 _ ⟨hU_u _ hp, by positivity⟩
      change Tendsto (fun n : ℕ ↦ F (p.1, p.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hlim
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hF0 p ⟨hp, hpu⟩
  have hηx : ∀ p ∈ U, partialX X.eta p = 0 :=
    dense_u (fun p hp ↦ (contDiffAt_partialX (n := 1) (heta p hp)).continuousAt)
      fun p hp ↦ (hdet p hp).1
  have hηu : ∀ p ∈ U, partialU X.eta p = 0 :=
    dense_u (fun p hp ↦ (contDiffAt_partialU (n := 1) (heta p hp)).continuousAt)
      fun p hp ↦ (hdet p hp).2.1
  have hξu : ∀ p ∈ U, partialU X.xi p = 0 :=
    dense_u (fun p hp ↦ (contDiffAt_partialU (n := 1) (hxi p hp)).continuousAt)
      fun p hp ↦ (hdet p hp).2.2.1
  have hφuu : ∀ p ∈ U, partialU (partialU X.phi) p = 0 :=
    dense_u (fun p hp ↦ (contDiffAt_partialU (n := 0) (contDiffAt_partialU (n := 1)
      (hphi p hp))).continuousAt) fun p hp ↦ (hdet p hp).2.2.2.1
  have hη_at_s0 : ∀ p ∈ U, X.eta p = X.eta (s0, p.2.1, 0) := fun p hp ↦ by
    have h1 : X.eta p = X.eta (p.1, p.2.1, 0) :=
      (eq_of_deriv_eq_zero_uIcc_h (g := fun s ↦ X.eta (p.1, p.2.1, s)) (a := 0) (b := p.2.2)
        (fun s _ ↦ ((heta _ (hU_u s hp)).differentiableAt (by norm_num)).comp s
          ((differentiableAt_const p.1).prodMk ((differentiableAt_const p.2.1).prodMk
            (differentiableAt_id : DifferentiableAt ℝ id s))))
        (fun s _ ↦ by
          change deriv (fun τ ↦ X.eta (p.1, p.2.1, τ)) s = 0
          simpa [partialU_def] using hηu _ (hU_u s hp))).symm
    have h2 : X.eta (p.1, p.2.1, 0) = X.eta (s0, p.2.1, 0) :=
      eq_of_deriv_eq_zero_uIcc_h (g := fun τ ↦ X.eta (τ, p.2.1, 0)) (a := p.1) (b := s0)
        (fun τ hτ ↦ ((heta _ (hline_x hp τ hτ)).differentiableAt (by norm_num)).comp τ
          ((differentiableAt_id : DifferentiableAt ℝ id τ).prodMk
            (differentiableAt_const (p.2.1, 0))))
        (fun τ hτ ↦ by
          change deriv (fun s ↦ X.eta (s, p.2.1, 0)) τ = 0
          simpa [partialX_def] using hηx _ (hline_x hp τ hτ))
    exact h1.trans h2
  let g : ℝ → ℝ := fun τ ↦ X.eta (s0, τ, 0)
  have hg_c2 : ContDiff ℝ 2 g :=
    contDiff_iff_contDiffAt.mpr fun τ ↦ contDiffAt_sliceT (heta _ (hs0_in τ 0))
  have hηt_eq : ∀ p ∈ U, partialT X.eta p = deriv g p.2.1 := fun p hp ↦ by
    have hev : X.eta =ᶠ[𝓝 p] fun q ↦ g q.2.1 :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hη_at_s0
    rw [partialT_congr_nhds hev, partialT_def]
  have hξ_u0 : ∀ p ∈ U, X.xi p = X.xi (p.1, p.2.1, 0) := fun p hp ↦
    (eq_of_deriv_eq_zero_uIcc_h (g := fun s ↦ X.xi (p.1, p.2.1, s)) (a := 0) (b := p.2.2)
      (fun s _ ↦ ((hxi _ (hU_u s hp)).differentiableAt (by norm_num)).comp s
        ((differentiableAt_const p.1).prodMk ((differentiableAt_const p.2.1).prodMk
          (differentiableAt_id : DifferentiableAt ℝ id s))))
      (fun s _ ↦ by
        change deriv (fun τ ↦ X.xi (p.1, p.2.1, τ)) s = 0
        simpa [partialU_def] using hξu _ (hU_u s hp))).symm
  have hφ_lin : ∀ p ∈ U, X.phi p = X.phi (p.1, p.2.1, 1) * p.2.2 := fun p hp ↦ by
    let ψu : ℝ → ℝ := fun s ↦ X.phi (p.1, p.2.1, s)
    have hψu_c2 : ContDiff ℝ 2 ψu := contDiff_iff_contDiffAt.mpr fun s ↦
      (hphi _ (hU_u s hp)).comp s
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    have hode : ∀ s : ℝ, deriv (deriv ψu) s = 0 := fun s ↦ by
      have h1 : ∀ τ : ℝ, partialU X.phi (p.1, p.2.1, τ) = deriv ψu τ := fun τ ↦ by
        rw [partialU_def]
      have hφuu_s := hφuu (p.1, p.2.1, s) (hU_u s hp)
      have hpu_fn : deriv (fun τ ↦ partialU X.phi (p.1, p.2.1, τ)) s = deriv (deriv ψu) s := by
        rw [show (fun τ ↦ partialU X.phi (p.1, p.2.1, τ)) = deriv ψu from funext h1]
      rw [partialU_def, hpu_fn] at hφuu_s
      exact hφuu_s
    have hψ_sol := ode_second_deriv_eq_zero_univ hψu_c2 hode
    have hB0 : X.phi (p.1, p.2.1, 0) = 0 := by
      have h5 := (hdet (p.1, p.2.1, 1) ⟨hU_u 1 hp, one_ne_zero⟩).2.2.2.2.1
      have h6 := (hdet (p.1, p.2.1, 1) ⟨hU_u 1 hp, one_ne_zero⟩).2.2.2.2.2.1
      rw [partial1_caseDF_d, partial2_caseDF_d, caseDF_def] at h5
      rw [partial1_partial2_caseDF_d, partial2_partial2_caseDF_d, partial2_caseDF_d] at h6
      have hφ1 : X.phi (p.1, p.2.1, 1) = ψu 0 + deriv ψu 0 * 1 := hψ_sol 1
      have hφu1 : partialU X.phi (p.1, p.2.1, 1) = deriv ψu 0 := by
        have heq : ψu = fun s ↦ ψu 0 + deriv ψu 0 * s := funext hψ_sol
        rw [partialU_def]; change deriv ψu 1 = deriv ψu 0
        conv_lhs => rw [heq]
        simp [((hasDerivAt_id' (1 : ℝ)).const_mul (deriv ψu 0)).const_add (ψu 0) |>.deriv]
      dsimp only at h5 h6
      rw [hφ1] at h5 h6; rw [hφu1] at h6
      have hmul : a * p.1 ^ 2 * ψu 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha (pow_ne_zero 2 (hx_ne p hp)))
    have h1 := hψ_sol 1
    have hu := hψ_sol p.2.2
    dsimp only [ψu] at h1 hu hB0
    rw [hB0, zero_add, mul_one] at h1
    rw [hu, hB0, zero_add, ← h1]
  have hφu_eq : ∀ p ∈ U, partialU X.phi p = X.phi (p.1, p.2.1, 1) := fun p hp ↦ by
    have hev : X.phi =ᶠ[𝓝 p] fun q ↦ X.phi (q.1, q.2.1, 1) * q.2.2 :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hφ_lin
    rw [partialU_congr_nhds hev, partialU_def]
    simp [((hasDerivAt_id' p.2.2).const_mul (X.phi (p.1, p.2.1, 1))).deriv]
  have hξ_t0 : ∀ p ∈ U, partialT X.xi p = 0 := fun p hp ↦ by
    have h7_1 := (hdet (p.1, p.2.1, 1) ⟨hU_u 1 hp, one_ne_zero⟩).2.2.2.2.2.2.1
    have h7_2 := (hdet (p.1, p.2.1, 2) ⟨hU_u 2 hp, two_ne_zero⟩).2.2.2.2.2.2.1
    have e1 : X.xi =ᶠ[𝓝 (p.1, p.2.1, 2)] fun q ↦ X.xi (q.1, q.2.1, 0) :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 2 hp)) hξ_u0
    have e2 : X.xi =ᶠ[𝓝 (p.1, p.2.1, 1)] fun q ↦ X.xi (q.1, q.2.1, 0) :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 1 hp)) hξ_u0
    have hpx_eq : ∀ q ∈ U, partialX X.xi q = deriv (fun z ↦ X.xi (z, q.2.1, 0)) q.1 :=
      fun q hq ↦ by
        rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hq) hξ_u0), partialX_def]
    have ep1 : partialX X.xi =ᶠ[𝓝 (p.1, p.2.1, 2)]
        fun q ↦ deriv (fun z ↦ X.xi (z, q.2.1, 0)) q.1 :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 2 hp)) hpx_eq
    have ep2 : partialX X.xi =ᶠ[𝓝 (p.1, p.2.1, 1)]
        fun q ↦ deriv (fun z ↦ X.xi (z, q.2.1, 0)) q.1 :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 1 hp)) hpx_eq
    have ef1 : X.phi =ᶠ[𝓝 (p.1, p.2.1, 2)] fun q ↦ X.phi (q.1, q.2.1, 1) * q.2.2 :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 2 hp)) hφ_lin
    have ef2 : X.phi =ᶠ[𝓝 (p.1, p.2.1, 1)] fun q ↦ X.phi (q.1, q.2.1, 1) * q.2.2 :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 1 hp)) hφ_lin
    have eu1 : partialU X.phi =ᶠ[𝓝 (p.1, p.2.1, 2)] fun q ↦ X.phi (q.1, q.2.1, 1) :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 2 hp)) hφu_eq
    have eu2 : partialU X.phi =ᶠ[𝓝 (p.1, p.2.1, 1)] fun q ↦ X.phi (q.1, q.2.1, 1) :=
      Filter.eventually_of_mem (hU.mem_nhds (hU_u 1 hp)) hφu_eq
    have hi1 : partialX X.xi (p.1, p.2.1, 2) = partialX X.xi (p.1, p.2.1, 1) := by
      rw [partialX_congr_nhds e1, partialX_congr_nhds e2]; simp [partialX_def]
    have hi2 : partialT X.xi (p.1, p.2.1, 2) = partialT X.xi (p.1, p.2.1, 1) := by
      rw [partialT_congr_nhds e1, partialT_congr_nhds e2]; simp [partialT_def]
    have hi3 : partialX (partialX X.xi) (p.1, p.2.1, 2) =
        partialX (partialX X.xi) (p.1, p.2.1, 1) := by
      rw [partialX_congr_nhds ep1, partialX_congr_nhds ep2]; simp [partialX_def]
    have hi4 : partialX X.phi (p.1, p.2.1, 2) = 2 * partialX X.phi (p.1, p.2.1, 1) := by
      rw [partialX_congr_nhds ef1, partialX_congr_nhds ef2]
      simp [partialX_def, deriv_mul_const_field]; ring
    have hi5 : partialX (partialU X.phi) (p.1, p.2.1, 2) =
        partialX (partialU X.phi) (p.1, p.2.1, 1) := by
      rw [partialX_congr_nhds eu1, partialX_congr_nhds eu2]; simp [partialX_def]
    rw [partial1_partial1_caseDF_d, partial1_caseDH_d, partial1_partial2_caseDF_d,
      partial2_caseDH_d, partial1_caseDF_d, caseDH_def, partial2_caseDF_d, caseDF_def] at h7_1 h7_2
    rw [hξ_u0 (p.1, p.2.1, 1) (hU_u 1 hp), hφ_lin (p.1, p.2.1, 1) (hU_u 1 hp),
      hηt_eq (p.1, p.2.1, 1) (hU_u 1 hp)] at h7_1
    rw [hξ_u0 (p.1, p.2.1, 2) (hU_u 2 hp), hφ_lin (p.1, p.2.1, 2) (hU_u 2 hp),
      hηt_eq (p.1, p.2.1, 2) (hU_u 2 hp), hi1, hi2, hi3, hi4, hi5] at h7_2
    dsimp only at h7_1 h7_2
    have hξt1 : partialT X.xi (p.1, p.2.1, 1) = 0 := by linarith
    have e_p : X.xi =ᶠ[𝓝 p] fun q ↦ X.xi (q.1, q.2.1, 0) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hξ_u0
    rw [partialT_congr_nhds e_p]
    have : partialT (fun q ↦ X.xi (q.1, q.2.1, 0)) p =
        partialT (fun q ↦ X.xi (q.1, q.2.1, 0)) (p.1, p.2.1, 1) := by simp [partialT_def]
    rw [this, ← partialT_congr_nhds e2, hξt1]
  let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
  have hξ_const_t : ∀ p ∈ U, X.xi p = ξ₀ p.1 := fun p hp ↦ by
    have h1 := hξ_u0 p hp
    have h2 : X.xi (p.1, p.2.1, 0) = ξ₀ p.1 :=
      eq_at_zero_t_of_partialT_eq_zero_on
        (fun τ ↦ (hxi _ (hU_t τ (hU_u 0 hp))).differentiableAt (by norm_num))
        (fun τ ↦ hξ_t0 _ (hU_t τ (hU_u 0 hp))) p.2.1
    exact h1.trans h2
  have hξx_eq : ∀ p ∈ U, partialX X.xi p = deriv ξ₀ p.1 := fun p hp ↦ by
    have hev : X.xi =ᶠ[𝓝 p] fun q ↦ ξ₀ q.1 := Filter.eventually_of_mem (hU.mem_nhds hp) hξ_const_t
    rw [partialX_congr_nhds hev, partialX_def]
  have hξxx_eq : ∀ p ∈ U, partialX (partialX X.xi) p = deriv (deriv ξ₀) p.1 := fun p hp ↦ by
    have hev : partialX X.xi =ᶠ[𝓝 p] fun q ↦ deriv ξ₀ q.1 :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hξx_eq
    rw [partialX_congr_nhds hev, partialX_def]
  have hEq6_rel : ∀ p ∈ U, p.1 * X.phi (p.1, p.2.1, 1) =
      2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) - p.1 * deriv g p.2.1 := fun p hp ↦ by
    have h6 := (hdet (p.1, p.2.1, 1) ⟨hU_u 1 hp, one_ne_zero⟩).2.2.2.2.2.1
    rw [partial1_partial2_caseDF_d, partial2_partial2_caseDF_d, partial2_caseDF_d,
      hφu_eq _ (hU_u 1 hp), hηt_eq _ (hU_u 1 hp), hξx_eq _ (hU_u 1 hp),
      hξ_const_t _ (hU_u 1 hp)] at h6
    dsimp only at h6
    have hax : a * p.1 ≠ 0 := mul_ne_zero ha (hx_ne p hp)
    have hmul : a * p.1 * (p.1 * X.phi (p.1, p.2.1, 1) -
        (2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) - p.1 * deriv g p.2.1)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hax]
  have hEq8_split : ∀ {x t : ℝ}, (x, t, 1) ∈ U →
      (deriv (fun τ ↦ X.phi (x, τ, 1)) t - deriv g t = 0) ∧
      ((2 * a + 1) * x * deriv (fun z ↦ X.phi (z, t, 1)) x +
        a * x ^ 2 * deriv (deriv (fun z ↦ X.phi (z, t, 1))) x = 0) := by
    intro x t hxt
    have h_eval : ∀ u : ℝ, u ≠ 0 →
        (partialT X.phi (x, t, u) = u * deriv (fun τ ↦ X.phi (x, τ, 1)) t) ∧
        (partialX X.phi (x, t, u) = u * deriv (fun z ↦ X.phi (z, t, 1)) x) ∧
        (partialX (partialX X.phi) (x, t, u) =
          u * deriv (deriv (fun z ↦ X.phi (z, t, 1))) x) ∧
        (u * (deriv (fun τ ↦ X.phi (x, τ, 1)) t - deriv g t) +
          u ^ 2 * (-(2 * a + 1) * x * deriv (fun z ↦ X.phi (z, t, 1)) x -
            a * x ^ 2 * deriv (deriv (fun z ↦ X.phi (z, t, 1))) x) = 0) := by
      intro u hu
      have hum : (x, t, u) ∈ U := hU_u u hxt
      have eφ : X.phi =ᶠ[𝓝 (x, t, u)] fun q ↦ X.phi (q.1, q.2.1, 1) * q.2.2 :=
        Filter.eventually_of_mem (hU.mem_nhds hum) hφ_lin
      have hpt : partialT X.phi (x, t, u) = u * deriv (fun τ ↦ X.phi (x, τ, 1)) t := by
        rw [partialT_congr_nhds eφ, partialT_def]
        simp [deriv_mul_const_field]; ring
      have hpx : partialX X.phi (x, t, u) = u * deriv (fun z ↦ X.phi (z, t, 1)) x := by
        rw [partialX_congr_nhds eφ, partialX_def]
        simp [deriv_mul_const_field]; ring
      have hpx_fun : ∀ q ∈ U, partialX X.phi q =
          q.2.2 * deriv (fun z ↦ X.phi (z, q.2.1, 1)) q.1 := fun q hq ↦ by
        have eqq : X.phi =ᶠ[𝓝 q] fun r ↦ X.phi (r.1, r.2.1, 1) * r.2.2 :=
          Filter.eventually_of_mem (hU.mem_nhds hq) hφ_lin
        rw [partialX_congr_nhds eqq, partialX_def]
        simp [deriv_mul_const_field]; ring
      have hpxx : partialX (partialX X.phi) (x, t, u) =
          u * deriv (deriv (fun z ↦ X.phi (z, t, 1))) x := by
        have epx : partialX X.phi =ᶠ[𝓝 (x, t, u)]
            fun q ↦ q.2.2 * deriv (fun z ↦ X.phi (z, q.2.1, 1)) q.1 :=
          Filter.eventually_of_mem (hU.mem_nhds hum) hpx_fun
        rw [partialX_congr_nhds epx, partialX_def]
        simp [deriv_const_mul_field]
      have h8 := (hdet (x, t, u) ⟨hum, hu⟩).2.2.2.2.2.2.2
      rw [partial1_caseDF_d, caseDH_def, caseDF_def, partial1_caseDK_d, partial2_caseDK_d,
        caseDK_def, hφ_lin _ hum, hφu_eq _ hum, hηt_eq _ hum, hpt, hpx, hpxx] at h8
      dsimp only at h8
      exact ⟨hpt, hpx, hpxx, by linarith⟩
    have e1 := (h_eval 1 one_ne_zero).2.2.2
    have e2 := (h_eval 2 two_ne_zero).2.2.2
    refine ⟨by linarith, by linarith⟩
  have hAt_eq_g : ∀ x t : ℝ, (x, t, 1) ∈ U →
      X.phi (x, t, 1) - g t = X.phi (x, 0, 1) - g 0 := fun x t hxt ↦ by
    refine (eq_of_deriv_eq_zero_uIcc_h (g := fun τ ↦ X.phi (x, τ, 1) - g τ)
      (a := 0) (b := t) (fun τ _ ↦ ?_) (fun τ _ ↦ ?_)).symm
    · have h1 : DifferentiableAt ℝ (fun τ ↦ X.phi (x, τ, 1)) τ :=
        ((hphi _ (hU_t τ hxt)).differentiableAt (by norm_num)).comp τ
          ((differentiableAt_const x).prodMk
            ((differentiableAt_id : DifferentiableAt ℝ id τ).prodMk (differentiableAt_const 1)))
      exact h1.fun_sub (hg_c2.differentiable (by norm_num) τ)
    · have h1 : DifferentiableAt ℝ (fun τ ↦ X.phi (x, τ, 1)) τ :=
        ((hphi _ (hU_t τ hxt)).differentiableAt (by norm_num)).comp τ
          ((differentiableAt_const x).prodMk
            ((differentiableAt_id : DifferentiableAt ℝ id τ).prodMk (differentiableAt_const 1)))
      have h2 := hg_c2.differentiable (by norm_num) τ
      rw [deriv_fun_sub h1 h2, (hEq8_split (hU_t τ hxt)).1]
  have hg_ode : ∀ t : ℝ, deriv (deriv g) t + deriv g t = 0 := fun t ↦ by
    have hconst : ∀ τ : ℝ, deriv g τ + g τ =
        2 * (s0 * deriv ξ₀ s0 - ξ₀ s0) / s0 - X.phi (s0, 0, 1) + g 0 := fun τ ↦ by
      have h6 := hEq6_rel (s0, τ, 1) (hs0_in τ 1)
      have ha_t := hAt_eq_g s0 τ (hs0_in τ 1)
      dsimp only at h6
      field_simp [hs0]
      linarith [show s0 * X.phi (s0, τ, 1) - s0 * g τ = s0 * X.phi (s0, 0, 1) - s0 * g 0 by
        linear_combination s0 * ha_t]
    have hev : (fun τ ↦ deriv g τ + g τ) = fun _ ↦
        2 * (s0 * deriv ξ₀ s0 - ξ₀ s0) / s0 - X.phi (s0, 0, 1) + g 0 := funext hconst
    have hd1 : DifferentiableAt ℝ (deriv g) t := by
      have : deriv g = fun y ↦ fderiv ℝ g y 1 := by ext y; rfl
      rw [this]
      exact ((hg_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero t
    have hd2 := hg_c2.differentiable (by norm_num) t
    have hd_eq : deriv (fun τ ↦ deriv g τ + g τ) t = 0 := by rw [hev]; simp
    rw [deriv_fun_add hd1 hd2] at hd_eq
    exact hd_eq
  have hg_sol := ode_second_deriv_add_deriv_eq_zero_univ hg_c2 hg_ode
  let c₁ : ℝ := g 0 + deriv g 0
  let c₃ : ℝ := -deriv g 0
  have hdg_sol : ∀ t : ℝ, deriv g t = -c₃ * Real.exp (-t) := fun t ↦ by
    have heq : g = fun s ↦ (g 0 + deriv g 0) - deriv g 0 * Real.exp (-s) := funext hg_sol
    conv_lhs => rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ (g 0 + deriv g 0) - deriv g 0 * Real.exp (-s))
        (0 - deriv g 0 * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_const t (g 0 + deriv g 0)).sub
        (((hasDerivAt_id' t).neg.exp).const_mul (deriv g 0))
    rw [hd.deriv]; dsimp only [c₃]; ring
  have hφ_form : ∀ p ∈ U,
      X.phi p = (2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) / p.1 + c₃ * Real.exp (-p.2.1)) * p.2.2 :=
    fun p hp ↦ by
      have h6 := hEq6_rel p hp
      rw [hdg_sol p.2.1] at h6
      have h1 : X.phi (p.1, p.2.1, 1) =
          2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) / p.1 + c₃ * Real.exp (-p.2.1) := by
        have hx := hx_ne p hp
        field_simp [hx] at h6 ⊢; linarith
      rw [hφ_lin p hp, h1]
  have hW_rel : ∀ x : ℝ, (x, 0, 0) ∈ U →
      (7 * a * x * deriv (fun z ↦ z * deriv ξ₀ z - ξ₀ z) x =
        (6 * a - 1) * (x * deriv ξ₀ x - ξ₀ x)) ∧
      12 * (a + 1) ^ 2 * (x * deriv ξ₀ x - ξ₀ x) = 0 := by
    intro x hx0
    have hxt1 : (x, 0, 1) ∈ U := hU_u 1 hx0
    let α : ℝ → ℝ := fun z ↦ X.phi (z, 0, 1)
    let W : ℝ → ℝ := fun z ↦ z * deriv ξ₀ z - ξ₀ z
    have hα_c2 : ContDiffAt ℝ 2 α x :=
      (hphi _ hxt1).comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hξ0_c2 : ContDiffAt ℝ 2 ξ₀ x :=
      (hxi _ hx0).comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hW_ev : W =ᶠ[𝓝 x] fun z ↦ (z * α z - c₃ * z) / 2 := by
      refine Filter.eventually_of_mem ((hU.preimage (continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))))).mem_nhds hx0)
        fun z (hz : (z, 0, 0) ∈ U) ↦ ?_
      have h6 := hEq6_rel (z, 0, 0) hz
      dsimp only at h6
      have hdg0 : deriv g 0 = -c₃ := by simp [c₃]
      rw [hdg0] at h6
      dsimp only [W, α]; linarith
    have hW_c2 : ContDiffAt ℝ 2 W x :=
      (((contDiffAt_id.mul hα_c2).sub (contDiffAt_const.mul contDiffAt_id)).div_const
        2).congr_of_eventuallyEq hW_ev
    have hdW_diff : DifferentiableAt ℝ (deriv W) x := by
      have : deriv W = fun y ↦ fderiv ℝ W y 1 := by ext y; rfl
      rw [this]
      exact ((hW_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hdα_diff : DifferentiableAt ℝ (deriv α) x := by
      have : deriv α = fun y ↦ fderiv ℝ α y 1 := by ext y; rfl
      rw [this]
      exact ((hα_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hdW_val : deriv W x = x * deriv (deriv ξ₀) x := by
      have hd_ξ : DifferentiableAt ℝ ξ₀ x := hξ0_c2.differentiableAt (by norm_num)
      have hd_dξ : HasDerivAt (deriv ξ₀) (deriv (deriv ξ₀) x) x := by
        have hdd : DifferentiableAt ℝ (deriv ξ₀) x := by
          have : deriv ξ₀ = fun y ↦ fderiv ℝ ξ₀ y 1 := by ext y; rfl
          rw [this]
          exact ((hξ0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
            contDiffAt_const).differentiableAt one_ne_zero
        exact hdd.hasDerivAt
      have hd_mul : HasDerivAt (fun z : ℝ ↦ z * deriv ξ₀ z - ξ₀ z)
          (1 * deriv ξ₀ x + x * deriv (deriv ξ₀) x - deriv ξ₀ x) x :=
        ((hasDerivAt_id' x).mul hd_dξ).sub hd_ξ.hasDerivAt
      change deriv (fun z ↦ z * deriv ξ₀ z - ξ₀ z) x = _
      rw [hd_mul.deriv]; ring
    have hdW_α : x ^ 2 * deriv α x = 2 * x * deriv W x - 2 * W x := by
      have h6_0 : x * α x - c₃ * x = 2 * W x := by
        have h6 := hEq6_rel (x, 0, 0) hx0
        dsimp only at h6
        have hdg0 : deriv g 0 = -c₃ := by simp [c₃]
        rw [hdg0] at h6
        dsimp only [W, α]; linarith
      have hd_rhs : HasDerivAt (fun z : ℝ ↦ (z * α z - c₃ * z) / 2)
          ((1 * α x + x * deriv α x - c₃ * 1) / 2) x :=
        (((hasDerivAt_id' x).mul (hα_c2.differentiableAt (by norm_num)).hasDerivAt).sub
          ((hasDerivAt_id' x).const_mul c₃)).div_const 2
      have heq_d : deriv W x = (1 * α x + x * deriv α x - c₃ * 1) / 2 := by
        rw [hW_ev.deriv_eq, hd_rhs.deriv]
      linear_combination -x * (2 * heq_d) - h6_0
    have hEq7_0 : 7 * a * x * deriv W x = (6 * a - 1) * W x := by
      have h7 := (hdet (x, 0, 1) ⟨hxt1, one_ne_zero⟩).2.2.2.2.2.2.1
      have hpt : partialT X.xi (x, 0, 1) = 0 := hξ_t0 _ hxt1
      have hpxu : partialX (partialU X.phi) (x, 0, 1) = deriv α x := by
        rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hxt1) hφu_eq), partialX_def]
      have hpxφ : partialX X.phi (x, 0, 1) = deriv α x := by
        rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hxt1) hφ_lin), partialX_def]
        simp [α]
      rw [partial1_partial1_caseDF_d, partial1_caseDH_d, partial1_partial2_caseDF_d,
        partial2_caseDH_d, partial1_caseDF_d, caseDH_def, partial2_caseDF_d, caseDF_def,
        hpt, hξ_const_t _ hxt1, hξx_eq _ hxt1, hξxx_eq _ hxt1, hφ_lin _ hxt1, hηt_eq _ hxt1,
        hpxφ, hpxu] at h7
      dsimp only at h7
      have h6 := hEq6_rel (x, 0, 1) hxt1
      dsimp only at h6
      have hx2_xx : x ^ 2 * deriv (deriv ξ₀) x = x * deriv W x := by rw [hdW_val]; ring
      dsimp only [α, W] at hdW_α hdW_val h6 hx2_xx ⊢
      linear_combination h7 - (2 * a + 1) * h6 - 4 * a * hdW_α + a * hx2_xx
    have hα_rel_fn : ∀ z : ℝ, (z, 0, 0) ∈ U →
        7 * a * z ^ 2 * deriv α z = -2 * (a + 1) * W z := fun z hz ↦ by
      have hz1 : (z, 0, 1) ∈ U := hU_u 1 hz
      have h6_z := hEq6_rel (z, 0, 0) hz
      dsimp only at h6_z
      have h7_z := (hdet (z, 0, 1) ⟨hz1, one_ne_zero⟩).2.2.2.2.2.2.1
      have hpt : partialT X.xi (z, 0, 1) = 0 := hξ_t0 _ hz1
      have hpxu : partialX (partialU X.phi) (z, 0, 1) = deriv α z := by
        rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hz1) hφu_eq), partialX_def]
      have hpxφ : partialX X.phi (z, 0, 1) = deriv α z := by
        rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hz1) hφ_lin), partialX_def]
        simp [α]
      have hz_c2 : ContDiffAt ℝ 2 ξ₀ z :=
        (hxi _ hz).comp z (contDiffAt_id.prodMk contDiffAt_const)
      have hz_αc2 : ContDiffAt ℝ 2 α z :=
        (hphi _ hz1).comp z (contDiffAt_id.prodMk contDiffAt_const)
      have hW_ev_z : W =ᶠ[𝓝 z] fun w ↦ (w * α w - c₃ * w) / 2 := by
        refine Filter.eventually_of_mem ((hU.preimage (continuous_id.prodMk
          (continuous_const : Continuous fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))))).mem_nhds hz)
          fun w (hw : (w, 0, 0) ∈ U) ↦ ?_
        have h6w := hEq6_rel (w, 0, 0) hw
        dsimp only at h6w
        have hdg0 : deriv g 0 = -c₃ := by simp [c₃]
        rw [hdg0] at h6w
        dsimp only [W, α]; linarith
      have hdW_val_z : deriv W z = z * deriv (deriv ξ₀) z := by
        have hdd : DifferentiableAt ℝ (deriv ξ₀) z := by
          have : deriv ξ₀ = fun y ↦ fderiv ℝ ξ₀ y 1 := by ext y; rfl
          rw [this]
          exact ((hz_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
            contDiffAt_const).differentiableAt one_ne_zero
        have hd_mul : HasDerivAt (fun w : ℝ ↦ w * deriv ξ₀ w - ξ₀ w)
            (1 * deriv ξ₀ z + z * deriv (deriv ξ₀) z - deriv ξ₀ z) z :=
          ((hasDerivAt_id' z).mul hdd.hasDerivAt).sub
            (hz_c2.differentiableAt (by norm_num)).hasDerivAt
        change deriv (fun w ↦ w * deriv ξ₀ w - ξ₀ w) z = _
        rw [hd_mul.deriv]; ring
      have hd_rhs_z : HasDerivAt (fun w : ℝ ↦ (w * α w - c₃ * w) / 2)
          ((1 * α z + z * deriv α z - c₃ * 1) / 2) z :=
        (((hasDerivAt_id' z).mul (hz_αc2.differentiableAt (by norm_num)).hasDerivAt).sub
          ((hasDerivAt_id' z).const_mul c₃)).div_const 2
      have hdW_α_z : z ^ 2 * deriv α z = 2 * z * deriv W z - 2 * W z := by
        have heq_d : deriv W z = (1 * α z + z * deriv α z - c₃ * 1) / 2 := by
          rw [hW_ev_z.deriv_eq, hd_rhs_z.deriv]
        have hdg0 : deriv g 0 = -c₃ := by simp [c₃]
        rw [hdg0] at h6_z
        dsimp only [W, α] at *; linear_combination -z * (2 * heq_d) - h6_z
      rw [partial1_partial1_caseDF_d, partial1_caseDH_d, partial1_partial2_caseDF_d,
        partial2_caseDH_d, partial1_caseDF_d, caseDH_def, partial2_caseDF_d, caseDF_def,
        hpt, hξ_const_t _ hz1, hξx_eq _ hz1, hξxx_eq _ hz1, hφ_lin _ hz1, hηt_eq _ hz1,
        hpxφ, hpxu] at h7_z
      dsimp only at h7_z
      have h6_1 := hEq6_rel (z, 0, 1) hz1
      dsimp only at h6_1
      have hz2_xx : z ^ 2 * deriv (deriv ξ₀) z = z * deriv W z := by
        dsimp only [W] at hdW_val_z ⊢; rw [hdW_val_z]; ring
      have hEq7_z : 7 * a * z * deriv W z = (6 * a - 1) * W z := by
        dsimp only [α, W] at hdW_α_z hz2_xx h6_1 ⊢
        linear_combination h7_z - (2 * a + 1) * h6_1 - 4 * a * hdW_α_z + a * hz2_xx
      dsimp only [α, W] at hdW_α_z hEq7_z ⊢
      linear_combination 7 * a * hdW_α_z + 2 * hEq7_z
    have hev_rel : (fun z ↦ 7 * a * z ^ 2 * deriv α z) =ᶠ[𝓝 x] fun z ↦ -2 * (a + 1) * W z :=
      Filter.eventually_of_mem ((hU.preimage (continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))))).mem_nhds hx0)
        hα_rel_fn
    have hd_lhs : HasDerivAt (fun z ↦ 7 * a * z ^ 2 * deriv α z)
        (7 * a * (2 * x * deriv α x + x ^ 2 * deriv (deriv α) x)) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (7 * a)).mul hdα_diff.hasDerivAt) using 1; ring
    have hd_rhs : HasDerivAt (fun z ↦ -2 * (a + 1) * W z) (-2 * (a + 1) * deriv W x) x :=
      (hW_c2.differentiableAt (by norm_num)).hasDerivAt.const_mul (-2 * (a + 1))
    have hd_eq : 7 * a * (2 * x * deriv α x + x ^ 2 * deriv (deriv α) x) =
        -2 * (a + 1) * deriv W x := by
      rw [← hd_lhs.deriv, hev_rel.deriv_eq, hd_rhs.deriv]
    have h8_α := (hEq8_split hxt1).2
    have hα_rel_x := hα_rel_fn x hx0
    dsimp only [α, W] at h8_α hα_rel_x hd_eq hEq7_0 ⊢
    have h12 : 12 * (a + 1) ^ 2 * (x * deriv ξ₀ x - ξ₀ x) = 0 := by
      linear_combination 7 * a * x * hd_eq - 49 * a * x * h8_α +
        7 * hα_rel_x - 2 * (a + 1) * hEq7_0
    exact ⟨hEq7_0, h12⟩
  refine ⟨c₁, c₃, hW_rel, fun p hp ↦ ⟨hξ_const_t p hp, ?_, hφ_form p hp⟩⟩
  rw [hη_at_s0 p hp]
  change g p.2.1 = _
  rw [hg_sol p.2.1]
  dsimp only [c₁, c₃]; ring

private lemma isSymmetry_caseD_comb4 (c₁ c₂ c₃ c₄ : ℝ) :
    IsSecondOrderPdeSymmetryOn domainDPos
      (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4)
      (grdcDelta (caseDF (-1)) caseDH caseDK) := by
  have h13 : IsSecondOrderPdeSymmetryOn domainDPos
      (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3)
      (grdcDelta (caseDF (-1)) caseDH caseDK) :=
    isSymmetry_mono (Set.subset_univ domainDPos) (isSymmetry_caseD_comb3 (-1) c₁ c₂ c₃)
  have h4 : IsSecondOrderPdeSymmetryOn domainDPos (c₄ • caseDX4)
      (grdcDelta (caseDF (-1)) caseDH caseDK) := by
    have hsub : domainDPos ⊆ {p : ℝ × ℝ × ℝ | 0 < p.1} := fun p hp ↦ (mem_domainDPos_iff p).mp hp
    exact (isSymmetry_mono hsub isSymmetry_caseDX4).smul c₄
  refine IsSecondOrderPdeSymmetryOn.add h13 h4 ?_ ?_ ?_ ?_ ?_ ?_
  · intro p _
    rw [show (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).xi = fun q ↦ c₂ * q.1 from funext fun q ↦
      by simp [caseDX1_def, caseDX2_def, caseDX3_def]]
    exact contDiffAt_const.mul contDiffAt_fst
  · intro p hp
    rw [show (c₄ • caseDX4).xi = fun q ↦ c₄ * (q.1 * Real.log q.1) from funext fun q ↦
      by simp [caseDX4_def]]
    exact contDiffAt_const.mul (contDiffAt_fst.mul (contDiffAt_fst.log
      ((mem_domainDPos_iff p).mp hp).ne'))
  · intro p _
    rw [show (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).eta =
        fun q ↦ c₁ + c₃ * Real.exp (-q.2.1) from funext fun q ↦
      by simp [caseDX1_def, caseDX2_def, caseDX3_def]]
    exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd.fst.neg.exp)
  · intro p _
    rw [show (c₄ • caseDX4).eta = 0 from funext fun q ↦ by simp [caseDX4_def]]
    exact contDiffAt_const
  · intro p _
    rw [show (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).phi =
        fun q ↦ c₃ * (q.2.2 * Real.exp (-q.2.1)) from funext fun q ↦
      by simp [caseDX1_def, caseDX2_def, caseDX3_def]]
    exact contDiffAt_const.mul (contDiffAt_snd.snd.mul contDiffAt_snd.fst.neg.exp)
  · intro p _
    rw [show (c₄ • caseDX4).phi = fun q ↦ c₄ * (2 * q.2.2) from funext fun q ↦
      by simp [caseDX4_def]]
    exact contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_snd.snd)

private lemma caseD_pos_constraints_h {a : ℝ} (ha : a ≠ 0) {X : PointVectorField2D}
    (hsym : IsSecondOrderPdeSymmetryOn domainDPos X (grdcDelta (caseDF a) caseDH caseDK))
    (hxi : ∀ p ∈ domainDPos, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ domainDPos, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ domainDPos, ContDiffAt ℝ 2 X.phi p) :
    ∃ c₁ c₃ : ℝ,
      let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
      (∀ x : ℝ, (x, 0, 0) ∈ domainDPos →
        (7 * a * x * deriv (fun z ↦ z * deriv ξ₀ z - ξ₀ z) x =
          (6 * a - 1) * (x * deriv ξ₀ x - ξ₀ x)) ∧
        12 * (a + 1) ^ 2 * (x * deriv ξ₀ x - ξ₀ x) = 0) ∧
      ∀ p ∈ domainDPos,
        X.xi p = ξ₀ p.1 ∧
        X.eta p = c₁ + c₃ * Real.exp (-p.2.1) ∧
        X.phi p = (2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) / p.1 + c₃ * Real.exp (-p.2.1)) * p.2.2 :=
  caseD_half_constraints (s0 := (1 : ℝ)) ha one_ne_zero isOpen_domainDPos
    (fun p hp ↦ ((mem_domainDPos_iff p).mp hp).ne')
    (fun _ hp ↦ (mem_domainDPos_iff _).mpr ((mem_domainDPos_iff _).mp hp))
    (fun _ hp ↦ (mem_domainDPos_iff _).mpr ((mem_domainDPos_iff _).mp hp))
    (fun _ _ ↦ (mem_domainDPos_iff _).mpr one_pos)
    (fun {p} hp τ hτ ↦ by
      rw [mem_domainDPos_iff] at hp ⊢
      rcases le_total p.1 1 with hp1 | hp1
      · rw [Set.uIcc_of_le hp1] at hτ; exact lt_of_lt_of_le hp hτ.1
      · rw [Set.uIcc_of_ge hp1] at hτ; exact lt_of_lt_of_le one_pos hτ.1)
    hsym hxi heta hphi

/-- Full classification of `C²` symmetries of Case D on `domainDPos` (`0 < x`) when `a ≠ 0` and
`a ≠ -1`: exact 3D span `{caseDX1, caseDX2, caseDX3}`. -/
theorem isSymmetry_caseD_pos_iff_of_ne_neg_one {a : ℝ} (ha : a ≠ 0) (ha1 : a ≠ -1)
    {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainDPos X (grdcDelta (caseDF a) caseDH caseDK) ↔
      ∃ c₁ c₂ c₃ : ℝ,
        Set.EqOn X.xi (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).xi domainDPos ∧
        Set.EqOn X.eta (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).eta domainDPos ∧
        Set.EqOn X.phi (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).phi domainDPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₃, hW, hform⟩ := caseD_pos_constraints_h ha hsym hxi heta hphi
    let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
    have hW0 : ∀ x : ℝ, 0 < x → x * deriv ξ₀ x - ξ₀ x = 0 := fun x hx ↦ by
      have h12 := (hW x ((mem_domainDPos_iff _).mpr hx)).2
      have hne : (12 : ℝ) * (a + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (fun h ↦ ha1 (by linarith)))
      exact (mul_eq_zero.mp h12).resolve_left hne
    have hξ0_eq : ∀ x : ℝ, 0 < x → ξ₀ x = ξ₀ 1 * x := fun x hx ↦
      ode_x_deriv_eq_self_Ioi
        (fun z hz ↦ ((hxi _ ((mem_domainDPos_iff _).mpr hz)).differentiableAt (by norm_num)).comp z
          ((differentiableAt_id : DifferentiableAt ℝ id z).prodMk (differentiableAt_const (0, 0))))
        hW0 hx
    refine ⟨c₁, ξ₀ 1, c₃, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hpx := (mem_domainDPos_iff p).mp hp
      have h1 : X.xi p = ξ₀ p.1 := (hform p hp).1
      rw [h1, hξ0_eq p.1 hpx]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
    · rw [(hform p hp).2.1]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
    · have hpx := (mem_domainDPos_iff p).mp hp
      have h3 : X.phi p = (2 * (p.1 * deriv ξ₀ p.1 - ξ₀ p.1) / p.1 +
          c₃ * Real.exp (-p.2.1)) * p.2.2 := (hform p hp).2.2
      rw [h3, hW0 p.1 hpx, mul_zero, zero_div, zero_add]
      simp [caseDX1_def, caseDX2_def, caseDX3_def]; ring
  · rintro ⟨c₁, c₂, c₃, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainDPos h1 h2 h3
      (isSymmetry_mono (Set.subset_univ domainDPos) (isSymmetry_caseD_comb3 a c₁ c₂ c₃))

/-- Full classification of `C²` symmetries of Case D on `domainDPos` (`0 < x`) when `a = -1`:
exact 4D span `{caseDX1, caseDX2, caseDX3, caseDX4}`. -/
theorem isSymmetry_caseD_pos_iff_of_neg_one {X : PointVectorField2D}
    (hxi : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.xi q)
    (heta : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.eta q)
    (hphi : ∀ q ∈ domainDPos, ContDiffAt ℝ 2 X.phi q) :
    IsSecondOrderPdeSymmetryOn domainDPos X (grdcDelta (caseDF (-1)) caseDH caseDK) ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ,
        Set.EqOn X.xi (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4).xi
          domainDPos ∧
        Set.EqOn X.eta (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4).eta
          domainDPos ∧
        Set.EqOn X.phi (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4).phi
          domainDPos := by
  constructor
  · intro hsym
    obtain ⟨c₁, c₃, hW, hform⟩ :=
      caseD_pos_constraints_h (by norm_num : (-1 : ℝ) ≠ 0) hsym hxi heta hphi
    let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
    let W : ℝ → ℝ := fun x ↦ x * deriv ξ₀ x - ξ₀ x
    have hW_ode : ∀ x : ℝ, 0 < x → x * deriv W x - W x = 0 := fun x hx ↦ by
      have h7 := (hW x ((mem_domainDPos_iff _).mpr hx)).1; linarith
    have hξ0_diff : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 2 ξ₀ x := fun x hx ↦
      (hxi (x, 0, 0) ((mem_domainDPos_iff _).mpr hx)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x := fun x hx ↦ by
      have hc := hξ0_diff x hx
      have hdd : DifferentiableAt ℝ (deriv ξ₀) x := by
        have : deriv ξ₀ = fun y ↦ fderiv ℝ ξ₀ y 1 := by ext y; rfl
        rw [this]
        exact ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero
      exact ((differentiableAt_id : DifferentiableAt ℝ id x).fun_mul hdd).fun_sub
        (hc.differentiableAt (by norm_num))
    have hW_sol : ∀ x : ℝ, 0 < x → W x = W 1 * x := fun x hx ↦
      ode_x_deriv_eq_self_Ioi hW_diff hW_ode hx
    have hξ0_eq : ∀ x : ℝ, 0 < x → ξ₀ x = W 1 * x * Real.log x + ξ₀ 1 * x := fun x hx ↦
      ode_x_deriv_sub_self_eq_const_mul_Ioi (W 1)
        (fun z hz ↦ (hξ0_diff z hz).differentiableAt (by norm_num)) hW_sol hx
    refine ⟨c₁, ξ₀ 1, c₃, W 1, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hpx := (mem_domainDPos_iff p).mp hp
      have h1 : X.xi p = ξ₀ p.1 := (hform p hp).1
      rw [h1, hξ0_eq p.1 hpx]
      simp [caseDX1_def, caseDX2_def, caseDX3_def, caseDX4_def]; ring
    · rw [(hform p hp).2.1]; simp [caseDX1_def, caseDX2_def, caseDX3_def, caseDX4_def]
    · have hpx := (mem_domainDPos_iff p).mp hp
      have h3 : X.phi p = (2 * W p.1 / p.1 + c₃ * Real.exp (-p.2.1)) * p.2.2 := (hform p hp).2.2
      rw [h3, hW_sol p.1 hpx]
      have hne : p.1 ≠ 0 := hpx.ne'
      simp only [PointVectorField2D.add_phi, PointVectorField2D.smul_phi, caseDX1_def, caseDX2_def,
        caseDX3_def, caseDX4_def, PointVectorField2D.transT_phi, PointVectorField2D.scaleX_phi,
        mul_zero, add_zero, zero_add]
      field_simp [hne]; ring
  · rintro ⟨c₁, c₂, c₃, c₄, h1, h2, h3⟩
    exact isSymmetry_congr_open isOpen_domainDPos h1 h2 h3 (isSymmetry_caseD_comb4 c₁ c₂ c₃ c₄)

/-- Global classification of `C²` symmetries of Case D (`a ≠ 0`): every `C²` vector field `X`
on `ℝ × ℝ × ℝ` is a symmetry of Case D if and only if `X = c₁ • caseDX1 + c₂ • caseDX2 +
c₃ • caseDX3` (the `a = -1` generator `caseDX4 = x ln x ∂_x + 2 u ∂_u` fails `C²` at `x = 0`). -/
theorem isSymmetry_caseD_iff {a : ℝ} (ha : a ≠ 0) {X : PointVectorField2D}
    (hxi : ContDiff ℝ 2 X.xi) (heta : ContDiff ℝ 2 X.eta) (hphi : ContDiff ℝ 2 X.phi) :
    IsSecondOrderPdeSymmetryOn Set.univ X (grdcDelta (caseDF a) caseDH caseDK) ↔
      ∃ c₁ c₂ c₃ : ℝ, X = c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 := by
  constructor
  · intro hsym
    obtain ⟨c₁p, c₃p, hWp, hform_p⟩ :=
      caseD_pos_constraints_h ha (isSymmetry_mono (Set.subset_univ domainDPos) hsym)
        (fun _ _ ↦ hxi.contDiffAt) (fun _ _ ↦ heta.contDiffAt) (fun _ _ ↦ hphi.contDiffAt)
    obtain ⟨c₁n, c₃n, hWn, hform_n⟩ := caseD_half_constraints (s0 := (-1 : ℝ)) ha (by norm_num)
      isOpen_domainDNeg
      (fun p hp ↦ ((mem_domainDNeg_iff p).mp hp).ne)
      (fun _ hp ↦ (mem_domainDNeg_iff _).mpr ((mem_domainDNeg_iff _).mp hp))
      (fun _ hp ↦ (mem_domainDNeg_iff _).mpr ((mem_domainDNeg_iff _).mp hp))
      (fun _ _ ↦ (mem_domainDNeg_iff _).mpr (by norm_num))
      (fun {p} hp τ hτ ↦ by
        rw [mem_domainDNeg_iff] at hp ⊢
        rcases le_total p.1 (-1) with hp1 | hp1
        · rw [Set.uIcc_of_le hp1] at hτ; exact lt_of_le_of_lt hτ.2 (by norm_num)
        · rw [Set.uIcc_of_ge hp1] at hτ; exact lt_of_le_of_lt hτ.2 hp)
      (isSymmetry_mono (Set.subset_univ domainDNeg) hsym)
      (fun _ _ ↦ hxi.contDiffAt) (fun _ _ ↦ heta.contDiffAt) (fun _ _ ↦ hphi.contDiffAt)
    have hc_match : c₁n = c₁p ∧ c₃n = c₃p := by
      have heq_t : ∀ t : ℝ, c₁p + c₃p * Real.exp (-t) = c₁n + c₃n * Real.exp (-t) := fun t ↦ by
        have hlim := (heta.continuous.continuousAt (x := (0, t, 0))).tendsto
        have hp_lim : Tendsto (fun _ : ℕ ↦ c₁p + c₃p * Real.exp (-t)) atTop
            (𝓝 (X.eta (0, t, 0))) := by
          have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, t, (0 : ℝ))) atTop (𝓝 (0, t, 0)) :=
            tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
          have hc := hlim.comp ht
          have heq : (fun n : ℕ ↦ X.eta (((n : ℝ) + 1)⁻¹, t, 0)) =
              fun _ ↦ c₁p + c₃p * Real.exp (-t) := by
            ext n
            exact (hform_p _ ((mem_domainDPos_iff (((n : ℝ) + 1)⁻¹, t, (0 : ℝ))).mpr
              (by positivity))).2.1
          change Tendsto (fun n : ℕ ↦ X.eta (((n : ℝ) + 1)⁻¹, t, 0)) atTop _ at hc
          rwa [heq] at hc
        have hn_lim : Tendsto (fun _ : ℕ ↦ c₁n + c₃n * Real.exp (-t)) atTop
            (𝓝 (X.eta (0, t, 0))) := by
          have ht : Tendsto (fun n : ℕ ↦ (-(((n : ℝ) + 1)⁻¹), t, (0 : ℝ))) atTop (𝓝 (0, t, 0)) :=
            tendsto_neg_inv_nat_add_one.prodMk_nhds tendsto_const_nhds
          have hc := hlim.comp ht
          have heq : (fun n : ℕ ↦ X.eta (-(((n : ℝ) + 1)⁻¹), t, 0)) =
              fun _ ↦ c₁n + c₃n * Real.exp (-t) := by
            ext n
            exact (hform_n _ ((mem_domainDNeg_iff (-(((n : ℝ) + 1)⁻¹), t, (0 : ℝ))).mpr
              (neg_lt_zero.mpr (by positivity)))).2.1
          change Tendsto (fun n : ℕ ↦ X.eta (-(((n : ℝ) + 1)⁻¹), t, 0)) atTop _ at hc
          rwa [heq] at hc
        exact (tendsto_nhds_unique tendsto_const_nhds hp_lim).trans
          (tendsto_nhds_unique tendsto_const_nhds hn_lim).symm
      have h0 := heq_t 0; have h1 := heq_t (-1)
      simp only [neg_zero, Real.exp_zero, mul_one, neg_neg] at h0 h1
      have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
        have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
        linarith
      have hc3 : c₃n = c₃p := by
        have hmul : (c₃p - c₃n) * (Real.exp 1 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_right hexp_ne]
      exact ⟨by linarith, hc3⟩
    let ξ₀ : ℝ → ℝ := fun x ↦ X.xi (x, 0, 0)
    have hξ0_c2 : ContDiff ℝ 2 ξ₀ :=
      contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_sliceX hxi.contDiffAt
    let W : ℝ → ℝ := fun x ↦ x * deriv ξ₀ x - ξ₀ x
    have hW_pos : ∀ x : ℝ, 0 < x → W x = 0 := by
      by_cases ha1 : a = -1
      · have hW_ode : ∀ x : ℝ, 0 < x → x * deriv W x - W x = 0 := fun x hx ↦ by
          have h7 := (hWp x ((mem_domainDPos_iff _).mpr hx)).1
          rw [ha1] at h7; linarith
        have hW_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x := fun x hx ↦ by
          have hdd : DifferentiableAt ℝ (deriv ξ₀) x := by
            have : deriv ξ₀ = fun y ↦ fderiv ℝ ξ₀ y 1 := by ext y; rfl
            rw [this]
            exact ((hξ0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiff_const).differentiable one_ne_zero x
          exact ((differentiableAt_id : DifferentiableAt ℝ id x).fun_mul hdd).fun_sub
            (hξ0_c2.differentiable (by norm_num) x)
        have hW_sol : ∀ x : ℝ, 0 < x → W x = W 1 * x := fun x hx ↦
          ode_x_deriv_eq_self_Ioi hW_diff hW_ode hx
        have hξ0_sol : ∀ x : ℝ, 0 < x → ξ₀ x = W 1 * x * Real.log x + ξ₀ 1 * x := fun x hx ↦
          ode_x_deriv_sub_self_eq_const_mul_Ioi (W 1)
            (fun z _ ↦ hξ0_c2.differentiable (by norm_num) z) hW_sol hx
        have hW1 : W 1 = 0 := x_log_coeff_eq_zero_of_differentiableAt_zero
          (hξ0_c2.differentiable (by norm_num) 0) hξ0_sol
        intro x hx; rw [hW_sol x hx, hW1, zero_mul]
      · intro x hx
        have h12 := (hWp x ((mem_domainDPos_iff _).mpr hx)).2
        exact (mul_eq_zero.mp h12).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (fun h ↦ ha1 (by linarith))))
    have hW_neg : ∀ x : ℝ, x < 0 → W x = 0 := by
      by_cases ha1 : a = -1
      · let ξ₀r : ℝ → ℝ := fun y ↦ ξ₀ (-y)
        have hξ₀r_c2 : ContDiff ℝ 2 ξ₀r := hξ0_c2.comp contDiff_neg
        let Wr : ℝ → ℝ := fun y ↦ y * deriv ξ₀r y - ξ₀r y
        have hWr_eq : ∀ y : ℝ, 0 < y → Wr y = W (-y) := fun y _ ↦ by
          have hd1 : HasDerivAt ξ₀r (-deriv ξ₀ (-y)) y := by
            simpa [Function.comp_def, ξ₀r] using
              ((hξ0_c2.differentiable (by norm_num) (-y)).hasDerivAt.comp y
                (hasDerivAt_id' y).neg)
          dsimp only [Wr, W, ξ₀r]; rw [hd1.deriv]; ring
        have hWr_ode : ∀ y : ℝ, 0 < y → y * deriv Wr y - Wr y = 0 := fun y hy ↦ by
          have h7 := (hWn (-y) ((mem_domainDNeg_iff _).mpr (neg_lt_zero.mpr hy))).1
          rw [ha1] at h7
          have hd_neg : deriv Wr y = -deriv W (-y) := by
            have hev : Wr =ᶠ[𝓝 y] fun s ↦ W (-s) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hy) hWr_eq
            have hdW : DifferentiableAt ℝ W (-y) := by
              have hdd : DifferentiableAt ℝ (deriv ξ₀) (-y) := by
                have : deriv ξ₀ = fun z ↦ fderiv ℝ ξ₀ z 1 := by ext z; rfl
                rw [this]
                exact ((hξ0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
                  contDiff_const).differentiable one_ne_zero (-y)
              exact ((differentiableAt_id : DifferentiableAt ℝ id (-y)).fun_mul hdd).fun_sub
                (hξ0_c2.differentiable (by norm_num) (-y))
            rw [hev.deriv_eq]
            exact (hdW.hasDerivAt.comp y (hasDerivAt_id' y).neg).deriv.trans (by ring)
          rw [hd_neg, hWr_eq y hy]; linarith
        have hWr_diff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ Wr y := fun y hy ↦ by
          have hdd : DifferentiableAt ℝ (deriv ξ₀r) y := by
            have : deriv ξ₀r = fun z ↦ fderiv ℝ ξ₀r z 1 := by ext z; rfl
            rw [this]
            exact ((hξ₀r_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiff_const).differentiable one_ne_zero y
          exact ((differentiableAt_id : DifferentiableAt ℝ id y).fun_mul hdd).fun_sub
            (hξ₀r_c2.differentiable (by norm_num) y)
        have hWr_sol : ∀ y : ℝ, 0 < y → Wr y = Wr 1 * y := fun y hy ↦
          ode_x_deriv_eq_self_Ioi hWr_diff hWr_ode hy
        have hξ₀r_sol : ∀ y : ℝ, 0 < y → ξ₀r y = Wr 1 * y * Real.log y + ξ₀r 1 * y := fun y hy ↦
          ode_x_deriv_sub_self_eq_const_mul_Ioi (Wr 1)
            (fun z _ ↦ hξ₀r_c2.differentiable (by norm_num) z) hWr_sol hy
        have hWr1 : Wr 1 = 0 := x_log_coeff_eq_zero_of_differentiableAt_zero
          (hξ₀r_c2.differentiable (by norm_num) 0) hξ₀r_sol
        intro x hx
        have hpos : 0 < -x := neg_pos.mpr hx
        have h1 := hWr_eq (-x) hpos
        rw [neg_neg] at h1
        rw [← h1, hWr_sol (-x) hpos, hWr1, zero_mul]
      · intro x hx
        have h12 := (hWn x ((mem_domainDNeg_iff _).mpr hx)).2
        exact (mul_eq_zero.mp h12).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (fun h ↦ ha1 (by linarith))))
    have hξ0_pos : ∀ x : ℝ, 0 < x → ξ₀ x = ξ₀ 1 * x := fun x hx ↦
      ode_x_deriv_eq_self_Ioi (fun z _ ↦ hξ0_c2.differentiable (by norm_num) z) hW_pos hx
    have hξ0_neg : ∀ x : ℝ, x < 0 → ξ₀ x = (-ξ₀ (-1)) * x := fun x hx ↦
      ode_x_deriv_eq_self_Iio (fun z _ ↦ hξ0_c2.differentiable (by norm_num) z) hW_neg hx
    have hc₂_match : -ξ₀ (-1) = ξ₀ 1 := by
      have hdξ_cont : Continuous (deriv ξ₀) := by
        have : deriv ξ₀ = fun y ↦ fderiv ℝ ξ₀ y 1 := by ext y; rfl
        rw [this]
        exact ((hξ0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
      have hlim := (hdξ_cont.continuousAt (x := 0)).tendsto
      have hp_lim : Tendsto (fun _ : ℕ ↦ ξ₀ 1) atTop (𝓝 (deriv ξ₀ 0)) := by
        have hc := hlim.comp tendsto_inv_nat_add_one_pos
        have heq : (fun n : ℕ ↦ deriv ξ₀ (((n : ℝ) + 1)⁻¹)) = fun _ ↦ ξ₀ 1 := by
          ext n
          have hev : ξ₀ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹)] fun τ ↦ ξ₀ 1 * τ :=
            Filter.eventually_of_mem (Ioi_mem_nhds (by positivity)) hξ0_pos
          rw [hev.deriv_eq]; simp [((hasDerivAt_id' (((n : ℝ) + 1)⁻¹)).const_mul _).deriv]
        change Tendsto (fun n : ℕ ↦ deriv ξ₀ (((n : ℝ) + 1)⁻¹)) atTop _ at hc
        rw [heq] at hc; exact hc
      have hn_lim : Tendsto (fun _ : ℕ ↦ -ξ₀ (-1)) atTop (𝓝 (deriv ξ₀ 0)) := by
        have hc := hlim.comp tendsto_neg_inv_nat_add_one
        have heq : (fun n : ℕ ↦ deriv ξ₀ (-(((n : ℝ) + 1)⁻¹))) = fun _ ↦ -ξ₀ (-1) := by
          ext n
          have hev : ξ₀ =ᶠ[𝓝 (-(((n : ℝ) + 1)⁻¹))] fun τ ↦ (-ξ₀ (-1)) * τ :=
            Filter.eventually_of_mem (Iio_mem_nhds (neg_lt_zero.mpr (by positivity))) hξ0_neg
          rw [hev.deriv_eq]; simp [((hasDerivAt_id' (-(((n : ℝ) + 1)⁻¹))).const_mul _).deriv]
        change Tendsto (fun n : ℕ ↦ deriv ξ₀ (-(((n : ℝ) + 1)⁻¹))) atTop _ at hc
        rw [heq] at hc; exact hc
      exact (tendsto_nhds_unique tendsto_const_nhds hn_lim).trans
        (tendsto_nhds_unique tendsto_const_nhds hp_lim).symm
    refine ⟨c₁p, ξ₀ 1, c₃p, PointVectorField2D.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
      (funext fun p ↦ ?_)⟩
    · rcases lt_trichotomy p.1 0 with hx | hx | hx
      · have h : X.xi p = ξ₀ p.1 := (hform_n p ((mem_domainDNeg_iff p).mpr hx)).1
        rw [h, hξ0_neg p.1 hx, hc₂_match]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
      · have hlim := (hxi.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop (𝓝 p) := by
          have : ((0 : ℝ), p.2.1, p.2.2) = p := by rw [← hx]
          rw [← this]; exact tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) =
            fun n : ℕ ↦ ξ₀ 1 * ((n : ℝ) + 1)⁻¹ := by
          ext n
          have h : X.xi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2) = ξ₀ (((n : ℝ) + 1)⁻¹) :=
            (hform_p (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)
              ((mem_domainDPos_iff (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)).mpr (by positivity))).1
          rw [h, hξ0_pos _ (by positivity)]
        have hrhs : Tendsto (fun n : ℕ ↦ ξ₀ 1 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_nat_add_one_pos.const_mul (ξ₀ 1)
        change Tendsto (fun n : ℕ ↦ X.xi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop _ at hc
        rw [heq] at hc
        have h0 := tendsto_nhds_unique hc hrhs
        simp [hx, h0, caseDX1_def, caseDX2_def, caseDX3_def]
      · have h : X.xi p = ξ₀ p.1 := (hform_p p ((mem_domainDPos_iff p).mpr hx)).1
        rw [h, hξ0_pos p.1 hx]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
    · rcases lt_trichotomy p.1 0 with hx | hx | hx
      · have h := (hform_n p ((mem_domainDNeg_iff p).mpr hx)).2.1
        rw [h, hc_match.1, hc_match.2]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
      · have hlim := (heta.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop (𝓝 p) := by
          have : ((0 : ℝ), p.2.1, p.2.2) = p := by rw [← hx]
          rw [← this]; exact tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.eta (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) =
            fun _ ↦ c₁p + c₃p * Real.exp (-p.2.1) := by
          ext n
          exact (hform_p (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)
            ((mem_domainDPos_iff (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)).mpr (by positivity))).2.1
        change Tendsto (fun n : ℕ ↦ X.eta (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop _ at hc
        rw [heq] at hc
        simpa [caseDX1_def, caseDX2_def, caseDX3_def] using
          (tendsto_nhds_unique hc tendsto_const_nhds)
      · have h := (hform_p p ((mem_domainDPos_iff p).mpr hx)).2.1
        rw [h]; simp [caseDX1_def, caseDX2_def, caseDX3_def]
    · rcases lt_trichotomy p.1 0 with hx | hx | hx
      · have h : X.phi p = (2 * W p.1 / p.1 + c₃n * Real.exp (-p.2.1)) * p.2.2 :=
          (hform_n p ((mem_domainDNeg_iff p).mpr hx)).2.2
        rw [h, hW_neg p.1 hx, hc_match.2]; simp [caseDX1_def, caseDX2_def, caseDX3_def]; ring
      · have hlim := (hphi.continuous.continuousAt (x := p)).tendsto
        have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop (𝓝 p) := by
          have : ((0 : ℝ), p.2.1, p.2.2) = p := by rw [← hx]
          rw [← this]; exact tendsto_inv_nat_add_one_pos.prodMk_nhds tendsto_const_nhds
        have hc := hlim.comp ht
        have heq : (fun n : ℕ ↦ X.phi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) =
            fun _ ↦ c₃p * (p.2.2 * Real.exp (-p.2.1)) := by
          ext n
          have h : X.phi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2) =
              (2 * W (((n : ℝ) + 1)⁻¹) / ((n : ℝ) + 1)⁻¹ +
                c₃p * Real.exp (-p.2.1)) * p.2.2 :=
            (hform_p (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)
              ((mem_domainDPos_iff (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)).mpr (by positivity))).2.2
          rw [h, hW_pos _ (by positivity)]; simp; ring
        change Tendsto (fun n : ℕ ↦ X.phi (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop _ at hc
        rw [heq] at hc
        simpa [caseDX1_def, caseDX2_def, caseDX3_def] using
          (tendsto_nhds_unique hc tendsto_const_nhds)
      · have h : X.phi p = (2 * W p.1 / p.1 + c₃p * Real.exp (-p.2.1)) * p.2.2 :=
          (hform_p p ((mem_domainDPos_iff p).mpr hx)).2.2
        rw [h, hW_pos p.1 hx]; simp [caseDX1_def, caseDX2_def, caseDX3_def]; ring
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    exact isSymmetry_caseD_comb3 a c₁ c₂ c₃

/-- Coefficient uniqueness for the global 3D Case D algebra on `ℝ × ℝ × ℝ`. -/
theorem caseD_comb3_unique {c₁ c₂ c₃ : ℝ}
    (hxi : Set.EqOn (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).xi 0 Set.univ)
    (heta : Set.EqOn (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3).eta 0 Set.univ) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hx := hxi (Set.mem_univ ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
  have ht0 := heta (Set.mem_univ ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
  have ht1 := heta (Set.mem_univ ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))
  simp only [Pi.zero_apply, PointVectorField2D.add_xi, PointVectorField2D.smul_xi,
    PointVectorField2D.add_eta, PointVectorField2D.smul_eta, caseDX1_def, caseDX2_def,
    caseDX3_def, PointVectorField2D.transT_xi, PointVectorField2D.transT_eta,
    PointVectorField2D.scaleX_xi, PointVectorField2D.scaleX_eta, mul_zero, zero_add, add_zero,
    mul_one, neg_zero, Real.exp_zero, neg_neg] at hx ht0 ht1
  have hexp_ne : Real.exp 1 - 1 ≠ 0 := by have := Real.one_lt_exp_iff.mpr one_pos; linarith
  have hc3 : c₃ = 0 := (mul_eq_zero.mp (by linarith : c₃ * (Real.exp 1 - 1) = 0)).resolve_right
    hexp_ne
  exact ⟨by linarith, hx, hc3⟩

/-- Coefficient uniqueness for the 4D Case D algebra (`a = -1`) on `domainDPos` (`0 < x`). -/
theorem caseD_comb4_unique_pos {c₁ c₂ c₃ c₄ : ℝ}
    (hxi : Set.EqOn (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4).xi 0 domainDPos)
    (heta : Set.EqOn (c₁ • caseDX1 + c₂ • caseDX2 + c₃ • caseDX3 + c₄ • caseDX4).eta 0
      domainDPos) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hx1 := hxi ((mem_domainDPos_iff ((1 : ℝ), (0 : ℝ), (0 : ℝ))).mpr one_pos)
  have hxe := hxi ((mem_domainDPos_iff (Real.exp 1, (0 : ℝ), (0 : ℝ))).mpr (Real.exp_pos 1))
  have ht0 := heta ((mem_domainDPos_iff ((1 : ℝ), (0 : ℝ), (0 : ℝ))).mpr one_pos)
  have ht1 := heta ((mem_domainDPos_iff ((1 : ℝ), (-1 : ℝ), (0 : ℝ))).mpr one_pos)
  simp only [Pi.zero_apply, PointVectorField2D.add_xi, PointVectorField2D.smul_xi,
    PointVectorField2D.add_eta, PointVectorField2D.smul_eta, caseDX1_def, caseDX2_def,
    caseDX3_def, caseDX4_def, PointVectorField2D.transT_xi, PointVectorField2D.transT_eta,
    PointVectorField2D.scaleX_xi, PointVectorField2D.scaleX_eta, mul_zero, zero_add, add_zero,
    mul_one, Real.log_one, Real.log_exp, neg_zero, Real.exp_zero, neg_neg] at hx1 hxe ht0 ht1
  have hexp_ne : Real.exp 1 - 1 ≠ 0 := by have := Real.one_lt_exp_iff.mpr one_pos; linarith
  have hc3 : c₃ = 0 := (mul_eq_zero.mp (by linarith : c₃ * (Real.exp 1 - 1) = 0)).resolve_right
    hexp_ne
  rw [hx1, zero_mul, zero_add] at hxe
  exact ⟨by linarith, hx1, hc3, (mul_eq_zero.mp hxe).resolve_right (Real.exp_ne_zero 1)⟩

end CaseDClassification

end Papers.arxiv_1007_1113
