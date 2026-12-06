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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ODE, Partial-Constancy, and Linear-Independence Helpers for Section 3

Supporting calculus, continuity-propagation, linear-independence, and ordinary differential
equation lemmas (including limit helpers `tendsto_inv_nat_add_one_pos` and
`tendsto_neg_inv_nat_add_one`) used to prove necessity and uniqueness of the Lie point symmetry
algebras in `SpecialCases.lean`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1007_1113

open EvolutionSymmetry

private lemma eq_of_deriv_eq_zero_Icc_h {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ τ ∈ Set.Icc a b, DifferentiableAt ℝ g τ)
    (hd : ∀ τ ∈ Set.Icc a b, deriv g τ = 0) : g a = g b := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
    (fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hg τ (Set.Ioo_subset_Icc_self hτ)).differentiableWithinAt)
  have h0 : (g b - g a) / (b - a) = 0 := by rw [← hslope, hd c (Set.Ioo_subset_Icc_self hc)]
  linarith [(div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')]

lemma eq_of_deriv_eq_zero_uIcc_h {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ τ ∈ Set.uIcc a b, DifferentiableAt ℝ g τ)
    (hd : ∀ τ ∈ Set.uIcc a b, deriv g τ = 0) : g a = g b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have hsub : Set.Icc a b ⊆ Set.uIcc a b := by rw [Set.uIcc_of_le hab.le]
    exact eq_of_deriv_eq_zero_Icc_h hab (fun τ h ↦ hg τ (hsub h)) (fun τ h ↦ hd τ (hsub h))
  · rfl
  · have hsub : Set.Icc b a ⊆ Set.uIcc a b := by rw [Set.uIcc_of_ge hab.le]
    exact (eq_of_deriv_eq_zero_Icc_h hab (fun τ h ↦ hg τ (hsub h)) (fun τ h ↦ hd τ (hsub h))).symm

lemma eq_const_of_deriv_eq_zero_Ioi {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    (hd : ∀ x : ℝ, 0 < x → deriv g x = 0) {x : ℝ} (hx : 0 < x) : g x = g 1 := by
  refine (eq_of_deriv_eq_zero_uIcc_h (g := g) (a := 1) (b := x) ?_ ?_).symm <;>
  · intro τ hτ
    have hτpos : 0 < τ := by
      rcases Set.mem_uIcc.mp hτ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    first | exact hg τ hτpos | exact hd τ hτpos

lemma eq_const_of_deriv_eq_zero_Iio {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, x < 0 → DifferentiableAt ℝ g x)
    (hd : ∀ x : ℝ, x < 0 → deriv g x = 0) {x : ℝ} (hx : x < 0) : g x = g (-1) := by
  refine (eq_of_deriv_eq_zero_uIcc_h (g := g) (a := -1) (b := x) ?_ ?_).symm <;>
  · intro τ hτ
    have hτneg : τ < 0 := by
      rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    first | exact hg τ hτneg | exact hd τ hτneg

lemma eq_const_of_deriv_eq_zero_univ {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hd : ∀ x : ℝ, deriv g x = 0) (x : ℝ) : g x = g 0 :=
  (eq_of_deriv_eq_zero_uIcc_h (fun τ _ ↦ hg τ) (fun τ _ ↦ hd τ)).symm

lemma eq_at_zero_t_of_partialT_eq_zero_univ {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hT : ∀ q, partialT F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (x, 0, u) := by
  refine eq_const_of_deriv_eq_zero_univ (g := fun τ ↦ F (x, τ, u)) (fun τ ↦ ?_) (fun τ ↦ ?_) t
  · exact (hF (x, τ, u)).comp τ ((differentiableAt_const x).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const u)))
  · simpa [partialT_def] using hT (x, τ, u)

lemma eq_at_zero_x_of_partialX_eq_zero_univ {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hX : ∀ q, partialX F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (0, t, u) := by
  refine eq_const_of_deriv_eq_zero_univ (g := fun τ ↦ F (τ, t, u)) (fun τ ↦ ?_) (fun τ ↦ ?_) x
  · exact (hF (τ, t, u)).comp τ (differentiableAt_id.prodMk (differentiableAt_const (t, u)))
  · simpa [partialX_def] using hX (τ, t, u)

lemma eq_at_zero_u_of_partialU_eq_zero_univ {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hU : ∀ q, partialU F q = 0) (x t u : ℝ) :
    F (x, t, u) = F (x, t, 0) := by
  refine eq_const_of_deriv_eq_zero_univ (g := fun τ ↦ F (x, t, τ)) (fun τ ↦ ?_) (fun τ ↦ ?_) u
  · exact (hF (x, t, τ)).comp τ ((differentiableAt_const x).prodMk
      ((differentiableAt_const t).prodMk differentiableAt_id))
  · simpa [partialU_def] using hU (x, t, τ)

lemma eq_at_zero_t_of_partialT_eq_zero_on {F : ℝ × ℝ × ℝ → ℝ} {x u : ℝ}
    (hF : ∀ t : ℝ, DifferentiableAt ℝ F (x, t, u))
    (hT : ∀ t : ℝ, partialT F (x, t, u) = 0) (t : ℝ) :
    F (x, t, u) = F (x, 0, u) := by
  refine eq_const_of_deriv_eq_zero_univ (g := fun τ ↦ F (x, τ, u)) (fun τ ↦ ?_) (fun τ ↦ ?_) t
  · exact (hF τ).comp τ ((differentiableAt_const x).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const u)))
  · simpa [partialT_def] using hT τ

lemma eq_at_one_u_of_partialU_eq_zero_pos {F : ℝ × ℝ × ℝ → ℝ} {x t : ℝ}
    (hF : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ F (x, t, u))
    (hU : ∀ u : ℝ, 0 < u → partialU F (x, t, u) = 0) {u : ℝ} (hu : 0 < u) :
    F (x, t, u) = F (x, t, 1) := by
  refine eq_const_of_deriv_eq_zero_Ioi (g := fun τ ↦ F (x, t, τ)) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) hu
  · exact (hF τ hτ).comp τ ((differentiableAt_const x).prodMk
      ((differentiableAt_const t).prodMk differentiableAt_id))
  · simpa [partialU_def] using hU τ hτ

lemma eq_at_neg_one_u_of_partialU_eq_zero_neg {F : ℝ × ℝ × ℝ → ℝ} {x t : ℝ}
    (hF : ∀ u : ℝ, u < 0 → DifferentiableAt ℝ F (x, t, u))
    (hU : ∀ u : ℝ, u < 0 → partialU F (x, t, u) = 0) {u : ℝ} (hu : u < 0) :
    F (x, t, u) = F (x, t, -1) := by
  refine eq_const_of_deriv_eq_zero_Iio (g := fun τ ↦ F (x, t, τ)) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) hu
  · exact (hF τ hτ).comp τ ((differentiableAt_const x).prodMk
      ((differentiableAt_const t).prodMk differentiableAt_id))
  · simpa [partialU_def] using hU τ hτ

lemma eq_at_one_x_of_partialX_eq_zero_pos {F : ℝ × ℝ × ℝ → ℝ} {t u : ℝ}
    (hF : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ F (x, t, u))
    (hX : ∀ x : ℝ, 0 < x → partialX F (x, t, u) = 0) {x : ℝ} (hx : 0 < x) :
    F (x, t, u) = F (1, t, u) := by
  refine eq_const_of_deriv_eq_zero_Ioi (g := fun τ ↦ F (τ, t, u)) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) hx
  · exact (hF τ hτ).comp τ (differentiableAt_id.prodMk (differentiableAt_const (t, u)))
  · simpa [partialX_def] using hX τ hτ

lemma eq_at_neg_one_x_of_partialX_eq_zero_neg {F : ℝ × ℝ × ℝ → ℝ} {t u : ℝ}
    (hF : ∀ x : ℝ, x < 0 → DifferentiableAt ℝ F (x, t, u))
    (hX : ∀ x : ℝ, x < 0 → partialX F (x, t, u) = 0) {x : ℝ} (hx : x < 0) :
    F (x, t, u) = F (-1, t, u) := by
  refine eq_const_of_deriv_eq_zero_Iio (g := fun τ ↦ F (τ, t, u)) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) hx
  · exact (hF τ hτ).comp τ (differentiableAt_id.prodMk (differentiableAt_const (t, u)))
  · simpa [partialX_def] using hX τ hτ

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma eq_zero_of_eq_zero_dense_x {F : ℝ × ℝ × ℝ → ℝ}
    (hFc : Continuous F) (hF0 : ∀ p : ℝ × ℝ × ℝ, p.1 ≠ 0 → F p = 0)
    (p : ℝ × ℝ × ℝ) : F p = 0 := by
  by_cases hx : p.1 = 0
  · have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop
        (𝓝 (0, p.2.1, p.2.2)) :=
      tendsto_inv_nat_add_one.prodMk_nhds tendsto_const_nhds
    have hlim := (hFc.continuousAt.tendsto).comp ht
    have hconst : (fun n : ℕ ↦ F (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) = fun _ ↦ 0 := by
      ext n; exact hF0 _ (by positivity)
    change Tendsto (fun n : ℕ ↦ F (((n : ℝ) + 1)⁻¹, p.2.1, p.2.2)) atTop _ at hlim
    rw [hconst] at hlim
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    change F (p.1, p.2.1, p.2.2) = 0
    rw [hx]; exact h0
  · exact hF0 p hx

lemma eq_zero_of_eq_zero_dense_xu {F : ℝ × ℝ × ℝ → ℝ}
    (hFc : Continuous F) (hF0 : ∀ p : ℝ × ℝ × ℝ, p.1 ≠ 0 → p.2.2 ≠ 0 → F p = 0)
    (p : ℝ × ℝ × ℝ) : F p = 0 := by
  refine eq_zero_of_eq_zero_dense_x hFc (fun q hqx ↦ ?_) p
  by_cases hqu : q.2.2 = 0
  · have ht : Tendsto (fun n : ℕ ↦ (q.1, q.2.1, ((n : ℝ) + 1)⁻¹)) atTop
        (𝓝 (q.1, q.2.1, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_inv_nat_add_one)
    have hlim := (hFc.continuousAt.tendsto).comp ht
    have hconst : (fun n : ℕ ↦ F (q.1, q.2.1, ((n : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
      ext n; exact hF0 _ hqx (by positivity)
    change Tendsto (fun n : ℕ ↦ F (q.1, q.2.1, ((n : ℝ) + 1)⁻¹)) atTop _ at hlim
    rw [hconst] at hlim
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    change F (q.1, q.2.1, q.2.2) = 0
    rw [hqu]; exact h0
  · exact hF0 q hqx hqu

lemma ode_deriv_eq_mul_univ {g : ℝ → ℝ} (c : ℝ)
    (hg : Differentiable ℝ g) (hode : ∀ t : ℝ, deriv g t = c * g t) (t : ℝ) :
    g t = g 0 * Real.exp (c * t) := by
  let h : ℝ → ℝ := fun τ ↦ g τ * Real.exp (-c * τ)
  have hh_diff : Differentiable ℝ h := fun τ ↦
    (hg τ).mul (((differentiableAt_id (x := τ)).const_mul (-c)).exp)
  have hh_deriv : ∀ τ : ℝ, deriv h τ = 0 := fun τ ↦ by
    have hd := (hg τ).hasDerivAt.mul (((hasDerivAt_id' τ).const_mul (-c)).exp)
    have heq : deriv h τ = deriv g τ * Real.exp (-c * τ) + g τ * (Real.exp (-c * τ) * (-c * 1)) :=
      hd.deriv
    rw [heq, hode τ]; ring
  have heq := eq_const_of_deriv_eq_zero_univ hh_diff hh_deriv t
  simp only [h, mul_zero, Real.exp_zero, mul_one] at heq
  have hexp : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc g t = (g t * Real.exp (-c * t)) * Real.exp (c * t) := by
        rw [mul_assoc, mul_comm (Real.exp (-c * t)), hexp, mul_one]
    _ = g 0 * Real.exp (c * t) := by rw [heq]

private lemma differentiable_deriv_of_contDiff2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (deriv g) := by
  have h1 : ContDiff ℝ 1 (deriv g) := by
    have hev : deriv g = fun y ↦ fderiv ℝ g y 1 := by ext y; rfl
    rw [hev]
    exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact h1.differentiable one_ne_zero

lemma ode_second_deriv_eq_mul_univ {g : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hg : ContDiff ℝ 2 g) (hode : ∀ t : ℝ, deriv (deriv g) t = a * deriv g t) (t : ℝ) :
    g t = (deriv g 0 / a) * Real.exp (a * t) + (g 0 - deriv g 0 / a) := by
  have hdg : ∀ τ : ℝ, deriv g τ = deriv g 0 * Real.exp (a * τ) :=
    ode_deriv_eq_mul_univ a (differentiable_deriv_of_contDiff2 hg) hode
  let h : ℝ → ℝ := fun τ ↦ g τ - (deriv g 0 / a) * Real.exp (a * τ)
  have hh_diff : Differentiable ℝ h := fun τ ↦
    (hg.differentiable (by norm_num) τ).sub
      ((((hasDerivAt_id' τ).const_mul a).exp.const_mul (deriv g 0 / a)).differentiableAt)
  have hh_deriv : ∀ τ : ℝ, deriv h τ = 0 := fun τ ↦ by
    have h1 := (hg.differentiable (by norm_num) τ).hasDerivAt
    have h2 := ((hasDerivAt_id' τ).const_mul a).exp.const_mul (deriv g 0 / a)
    have heq : deriv h τ = deriv g τ - deriv g 0 / a * (Real.exp (a * τ) * (a * 1)) :=
      (h1.sub h2).deriv
    rw [heq, hdg τ]; field_simp; ring
  have heq := eq_const_of_deriv_eq_zero_univ hh_diff hh_deriv t
  simp only [h, mul_zero, Real.exp_zero, mul_one] at heq
  linarith

lemma ode_second_deriv_eq_zero_univ {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hode : ∀ t : ℝ, deriv (deriv g) t = 0) (t : ℝ) :
    g t = g 0 + deriv g 0 * t := by
  have hdg : ∀ τ : ℝ, deriv g τ = deriv g 0 :=
    eq_const_of_deriv_eq_zero_univ (differentiable_deriv_of_contDiff2 hg) hode
  let h : ℝ → ℝ := fun τ ↦ g τ - deriv g 0 * τ
  have hh_diff : Differentiable ℝ h := fun τ ↦
    (hg.differentiable (by norm_num) τ).sub (differentiableAt_id.const_mul _)
  have hh_deriv : ∀ τ : ℝ, deriv h τ = 0 := fun τ ↦ by
    have h1 := (hg.differentiable (by norm_num) τ).hasDerivAt
    have h2 := (hasDerivAt_id' τ).const_mul (deriv g 0)
    have heq : deriv h τ = deriv g τ - deriv g 0 * 1 := (h1.sub h2).deriv
    rw [heq, hdg τ]; ring
  have heq := eq_const_of_deriv_eq_zero_univ hh_diff hh_deriv t
  simp only [h, mul_zero, sub_zero] at heq
  linarith

lemma ode_second_deriv_add_deriv_eq_zero_univ {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hode : ∀ t : ℝ, deriv (deriv g) t + deriv g t = 0) (t : ℝ) :
    g t = (g 0 + deriv g 0) - deriv g 0 * Real.exp (-t) := by
  have hdg : ∀ τ : ℝ, deriv g τ = deriv g 0 * Real.exp (-τ) := fun τ ↦ by
    simpa using ode_deriv_eq_mul_univ (-1) (differentiable_deriv_of_contDiff2 hg)
      (fun s ↦ by linarith [hode s]) τ
  let h : ℝ → ℝ := fun τ ↦ g τ + deriv g 0 * Real.exp (-τ)
  have hh_diff : Differentiable ℝ h := fun τ ↦
    (hg.differentiable (by norm_num) τ).add
      (((hasDerivAt_id' τ).neg.exp.const_mul (deriv g 0)).differentiableAt)
  have hh_deriv : ∀ τ : ℝ, deriv h τ = 0 := fun τ ↦ by
    have h1 := (hg.differentiable (by norm_num) τ).hasDerivAt
    have h2 := (hasDerivAt_id' τ).neg.exp.const_mul (deriv g 0)
    have heq : deriv h τ = deriv g τ + deriv g 0 * (Real.exp (-τ) * -1) := (h1.add h2).deriv
    rw [heq, hdg τ]; ring
  have heq := eq_const_of_deriv_eq_zero_univ hh_diff hh_deriv t
  simp only [h, neg_zero, Real.exp_zero, mul_one] at heq
  linarith

lemma ode_x_deriv_eq_self_Ioi {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    (hode : ∀ x : ℝ, 0 < x → x * deriv g x - g x = 0) {x : ℝ} (hx : 0 < x) :
    g x = g 1 * x := by
  let h : ℝ → ℝ := fun τ ↦ g τ / τ
  have hh_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ h τ := fun τ hτ ↦
    (hg τ hτ).div differentiableAt_id hτ.ne'
  have hh_deriv : ∀ τ : ℝ, 0 < τ → deriv h τ = 0 := fun τ hτ ↦ by
    have hd := (hg τ hτ).hasDerivAt.div (hasDerivAt_id' τ) hτ.ne'
    have heq : deriv h τ = (deriv g τ * τ - g τ * 1) / τ ^ 2 := hd.deriv
    rw [heq]
    have h0 := hode τ hτ
    field_simp [hτ.ne']; linarith
  have heq := eq_const_of_deriv_eq_zero_Ioi hh_diff hh_deriv hx
  simp only [h, div_one] at heq
  exact (div_eq_iff hx.ne').mp heq

lemma ode_x_deriv_eq_self_Iio {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, x < 0 → DifferentiableAt ℝ g x)
    (hode : ∀ x : ℝ, x < 0 → x * deriv g x - g x = 0) {x : ℝ} (hx : x < 0) :
    g x = (-g (-1)) * x := by
  let h : ℝ → ℝ := fun τ ↦ g τ / τ
  have hh_diff : ∀ τ : ℝ, τ < 0 → DifferentiableAt ℝ h τ := fun τ hτ ↦
    (hg τ hτ).div differentiableAt_id hτ.ne
  have hh_deriv : ∀ τ : ℝ, τ < 0 → deriv h τ = 0 := fun τ hτ ↦ by
    have hd := (hg τ hτ).hasDerivAt.div (hasDerivAt_id' τ) hτ.ne
    have heq : deriv h τ = (deriv g τ * τ - g τ * 1) / τ ^ 2 := hd.deriv
    rw [heq]
    have h0 := hode τ hτ
    field_simp [hτ.ne]; linarith
  have heq := eq_const_of_deriv_eq_zero_Iio hh_diff hh_deriv hx
  simp only [h] at heq
  have h1 : g x / x = -g (-1) := by linarith
  exact (div_eq_iff hx.ne).mp h1

lemma ode_x_deriv_sub_self_eq_const_mul_Ioi {g : ℝ → ℝ} (C : ℝ)
    (hg : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ g x)
    (hode : ∀ x : ℝ, 0 < x → x * deriv g x - g x = C * x) {x : ℝ} (hx : 0 < x) :
    g x = C * x * Real.log x + g 1 * x := by
  let h : ℝ → ℝ := fun τ ↦ g τ / τ - C * Real.log τ
  have hh_diff : ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ h τ := fun τ hτ ↦
    ((hg τ hτ).div differentiableAt_id hτ.ne').sub
      ((Real.differentiableAt_log hτ.ne').const_mul C)
  have hh_deriv : ∀ τ : ℝ, 0 < τ → deriv h τ = 0 := fun τ hτ ↦ by
    have hd1 := (hg τ hτ).hasDerivAt.div (hasDerivAt_id' τ) hτ.ne'
    have hd2 := (Real.hasDerivAt_log hτ.ne').const_mul C
    have heq : deriv h τ = (deriv g τ * τ - g τ * 1) / τ ^ 2 - C * τ⁻¹ := (hd1.sub hd2).deriv
    rw [heq]
    have h0 := hode τ hτ
    field_simp [hτ.ne']; linarith
  have heq := eq_const_of_deriv_eq_zero_Ioi hh_diff hh_deriv hx
  simp only [h, div_one, Real.log_one, mul_zero, sub_zero] at heq
  have hdiv : g x / x = C * Real.log x + g 1 := by linarith
  calc g x = (g x / x) * x := (div_mul_cancel₀ (g x) hx.ne').symm
    _ = (C * Real.log x + g 1) * x := by rw [hdiv]
    _ = C * x * Real.log x + g 1 * x := by ring

lemma x_log_coeff_eq_zero_of_differentiableAt_zero {g : ℝ → ℝ} {C d : ℝ}
    (hg : DifferentiableAt ℝ g 0)
    (heq : ∀ x : ℝ, 0 < x → g x = C * x * Real.log x + d * x) : C = 0 := by
  by_contra hC
  have hlim : Tendsto (fun n : ℕ ↦ (g (Real.exp (-(n : ℝ))) - g 0) / Real.exp (-(n : ℝ)))
      atTop (𝓝 (deriv g 0)) := by
    have h0 : HasDerivAt g (deriv g 0) 0 := hg.hasDerivAt
    have hslope := h0.tendsto_slope_zero
    have hexp_pos : ∀ n : ℕ, Real.exp (-(n : ℝ)) ≠ 0 := fun n ↦ (Real.exp_pos _).ne'
    have htexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hexp_pos)
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp tendsto_natCast_atTop_atTop
    have hcomp := hslope.comp htexp
    simpa [Function.comp_def, slope, smul_eq_mul, div_eq_inv_mul, sub_zero] using hcomp
  have hg0 : g 0 = 0 := by
    have hc : ContinuousAt g 0 := hg.continuousAt
    have h0n : Tendsto (fun n : ℕ ↦ g (Real.exp (-(n : ℝ)))) atTop (𝓝 (g 0)) :=
      hc.tendsto.comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp tendsto_natCast_atTop_atTop)
    have hrhs : Tendsto (fun n : ℕ ↦ C * Real.exp (-(n : ℝ)) * (-(n : ℝ)) +
        d * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hcomb := (h1.const_mul (-C)).add (h2.const_mul d)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hcomb
    have hcongr : (fun n : ℕ ↦ g (Real.exp (-(n : ℝ)))) =
        (fun n : ℕ ↦ C * Real.exp (-(n : ℝ)) * (-(n : ℝ)) + d * Real.exp (-(n : ℝ))) := by
      ext n; rw [heq _ (Real.exp_pos _), Real.log_exp]
    rw [hcongr] at h0n
    exact tendsto_nhds_unique h0n hrhs
  have hcongr2 : (fun n : ℕ ↦ (g (Real.exp (-(n : ℝ))) - g 0) / Real.exp (-(n : ℝ))) =
      (fun n : ℕ ↦ d - C * (n : ℝ)) := by
    ext n
    have hexp := (Real.exp_pos (-(n : ℝ))).ne'
    rw [heq _ (Real.exp_pos _), hg0, sub_zero, Real.log_exp]
    field_simp [hexp]; ring
  rw [hcongr2] at hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let M : ℝ := |deriv g 0| + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ : ℝ) ((|d| + M + 1) / |C|))
  have hn₀ : N₀ ≤ n := by exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn))
  have hn1 : (|d| + M + 1) / |C| < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hspec : |d - C * (n : ℝ) - deriv g 0| < 1 := by
    rw [← Real.dist_eq]; exact hN₀ n hn₀
  have hbd : |d - C * (n : ℝ)| ≤ M := by
    have h1 := abs_sub_abs_le_abs_sub (d - C * (n : ℝ)) (deriv g 0)
    linarith [abs_le.mp hspec.le]
  have hCabs : 0 < |C| := abs_pos.mpr hC
  have hmul : |d| + M + 1 < |C| * (n : ℝ) := (div_lt_iff₀' hCabs).mp hn1
  have htri : |C * (n : ℝ)| - |d| ≤ |d - C * (n : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (C * (n : ℝ)) d
    simpa [abs_sub_comm] using this
  have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hcn : |C * (n : ℝ)| = |C| * (n : ℝ) := by
    rw [abs_mul, hnn]
  linarith

lemma lin_indep_inv_u_pos {c₀ c₁ c₂ : ℝ}
    (h : ∀ u : ℝ, 0 < u → c₀ + c₁ * u + c₂ * u⁻¹ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  norm_num at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

lemma lin_indep_inv_u_neg {c₀ c₁ c₂ : ℝ}
    (h : ∀ u : ℝ, u < 0 → c₀ + c₁ * u + c₂ * u⁻¹ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h1 := h (-1) (by norm_num)
  have h2 := h (-2) (by norm_num)
  have h3 := h (-3) (by norm_num)
  norm_num at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

lemma lin_indep_exp_u {b c₀ c₁ c₂ : ℝ} (hb : b ≠ 0)
    (h : ∀ u : ℝ, c₀ + c₁ * u + c₂ * Real.exp (-u / b) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h0 := h 0
  have h1 := h (-b)
  have h2 := h (-2 * b)
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, add_zero] at h0
  have h1' : c₀ - b * c₁ + c₂ * Real.exp 1 = 0 := by
    have hdiv : -(-b) / b = 1 := by field_simp
    rw [hdiv] at h1; linarith
  have h2' : c₀ - 2 * b * c₁ + c₂ * (Real.exp 1) ^ 2 = 0 := by
    have hdiv : -(-2 * b) / b = 2 := by field_simp
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    rw [hdiv, hexp2] at h2; linarith
  have hc2_sq : c₂ * (Real.exp 1 - 1) ^ 2 = 0 := by
    linear_combination h2' - 2 * h1' + h0
  have hexp_ne : Real.exp 1 - 1 ≠ 0 := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hc2 : c₂ = 0 := (mul_eq_zero.mp hc2_sq).resolve_right (pow_ne_zero 2 hexp_ne)
  have hc0 : c₀ = 0 := by linarith
  have hc1 : c₁ = 0 := by
    have hbc1 : b * c₁ = 0 := by rw [hc0, hc2] at h1'; linarith
    exact (mul_eq_zero.mp hbc1).resolve_left hb
  exact ⟨hc0, hc1, hc2⟩

lemma isSymmetry_mono {U V : Set (ℝ × ℝ × ℝ)} {X : PointVectorField2D}
    {Δ : Jet2Pt2D → ℝ} (hUV : U ⊆ V) (hV : IsSecondOrderPdeSymmetryOn V X Δ) :
    IsSecondOrderPdeSymmetryOn U X Δ := by
  rw [EvolutionSymmetry.isSecondOrderPdeSymmetryOn_iff]
  exact fun q2 hq hΔ ↦ (EvolutionSymmetry.isSecondOrderPdeSymmetryOn_iff V X Δ).mp hV q2 (hUV hq) hΔ

lemma isSymmetry_congr_open {U : Set (ℝ × ℝ × ℝ)} {X Y : PointVectorField2D}
    {Δ : Jet2Pt2D → ℝ} (hU : IsOpen U)
    (hxi : Set.EqOn X.xi Y.xi U) (heta : Set.EqOn X.eta Y.eta U)
    (hphi : Set.EqOn X.phi Y.phi U) (hY : IsSecondOrderPdeSymmetryOn U Y Δ) :
    IsSecondOrderPdeSymmetryOn U X Δ := by
  rw [EvolutionSymmetry.isSecondOrderPdeSymmetryOn_iff]
  intro q2 hq hΔ
  have hq1 : (EvolutionSymmetry.j2ToJ1 q2).1 ∈ U := by simpa using hq
  have ev_xi : X.xi =ᶠ[𝓝 q2.1] Y.xi := Filter.eventually_of_mem (hU.mem_nhds hq) hxi
  have ev_eta : X.eta =ᶠ[𝓝 q2.1] Y.eta := Filter.eventually_of_mem (hU.mem_nhds hq) heta
  have ev_phi : X.phi =ᶠ[𝓝 q2.1] Y.phi := Filter.eventually_of_mem (hU.mem_nhds hq) hphi
  have h1 : ∀ r : Jet1Pt2D, r.1 ∈ U → X.prolongX r = Y.prolongX r := fun r hr ↦ by
    have exi : X.xi =ᶠ[𝓝 r.1] Y.xi := Filter.eventually_of_mem (hU.mem_nhds hr) hxi
    have eeta : X.eta =ᶠ[𝓝 r.1] Y.eta := Filter.eventually_of_mem (hU.mem_nhds hr) heta
    have ephi : X.phi =ᶠ[𝓝 r.1] Y.phi := Filter.eventually_of_mem (hU.mem_nhds hr) hphi
    simp only [PointVectorField2D.prolongX_def, totalDerivBaseX_def, exi.fderiv_eq,
      eeta.fderiv_eq, ephi.fderiv_eq]
  have h1_nhds : X.prolongX =ᶠ[𝓝 (q2.1, q2.2.1)] Y.prolongX := by
    rw [← EvolutionSymmetry.j2ToJ1_def]
    exact Filter.eventually_of_mem ((hU.preimage continuous_fst).mem_nhds hq1) h1
  have hpx : X.prolongX (j2ToJ1 q2) = Y.prolongX (j2ToJ1 q2) := h1 (j2ToJ1 q2) hq1
  have hpt : X.prolongT (j2ToJ1 q2) = Y.prolongT (j2ToJ1 q2) := by
    simp only [PointVectorField2D.prolongT_def, totalDerivBaseT_def,
      EvolutionSymmetry.j2ToJ1_fst, ev_xi.fderiv_eq, ev_eta.fderiv_eq, ev_phi.fderiv_eq]
  have hpxx : X.prolongXX q2 = Y.prolongXX q2 := by
    simp only [PointVectorField2D.prolongXX_def, totalDerivJ1X_def, totalDerivBaseX_def,
      EvolutionSymmetry.j2ToJ1_fst, h1_nhds.fderiv_eq, ev_xi.fderiv_eq, ev_eta.fderiv_eq]
  have hpxt : X.prolongXT q2 = Y.prolongXT q2 := by
    simp only [PointVectorField2D.prolongXT_def, totalDerivJ1T_def, totalDerivBaseT_def,
      EvolutionSymmetry.j2ToJ1_fst, h1_nhds.fderiv_eq, ev_xi.fderiv_eq, ev_eta.fderiv_eq]
  have hptt : X.prolongTT q2 = Y.prolongTT q2 := by
    have h2 : ∀ r : Jet1Pt2D, r.1 ∈ U → X.prolongT r = Y.prolongT r := fun r hr ↦ by
      have exi : X.xi =ᶠ[𝓝 r.1] Y.xi := Filter.eventually_of_mem (hU.mem_nhds hr) hxi
      have eeta : X.eta =ᶠ[𝓝 r.1] Y.eta := Filter.eventually_of_mem (hU.mem_nhds hr) heta
      have ephi : X.phi =ᶠ[𝓝 r.1] Y.phi := Filter.eventually_of_mem (hU.mem_nhds hr) hphi
      simp only [PointVectorField2D.prolongT_def, totalDerivBaseT_def, exi.fderiv_eq,
        eeta.fderiv_eq, ephi.fderiv_eq]
    have h2_nhds : X.prolongT =ᶠ[𝓝 (q2.1, q2.2.1)] Y.prolongT := by
      rw [← EvolutionSymmetry.j2ToJ1_def]
      exact Filter.eventually_of_mem ((hU.preimage continuous_fst).mem_nhds hq1) h2
    simp only [PointVectorField2D.prolongTT_def, totalDerivJ1T_def, totalDerivBaseT_def,
      EvolutionSymmetry.j2ToJ1_fst, h2_nhds.fderiv_eq, ev_xi.fderiv_eq, ev_eta.fderiv_eq]
  have hvec : ((X.xi q2.1, X.eta q2.1, X.phi q2.1),
        (X.prolongX (j2ToJ1 q2), X.prolongT (j2ToJ1 q2)),
        (X.prolongXX q2, X.prolongXT q2, X.prolongTT q2)) =
      ((Y.xi q2.1, Y.eta q2.1, Y.phi q2.1),
        (Y.prolongX (j2ToJ1 q2), Y.prolongT (j2ToJ1 q2)),
        (Y.prolongXX q2, Y.prolongXT q2, Y.prolongTT q2)) := by
    rw [hxi hq, heta hq, hphi hq, hpx, hpt, hpxx, hpxt, hptt]
  rw [PointVectorField2D.prolong2Action_def, hvec, ← PointVectorField2D.prolong2Action_def]
  exact (EvolutionSymmetry.isSecondOrderPdeSymmetryOn_iff U Y Δ).mp hY q2 hq hΔ

lemma isSymmetry_smul_add {U : Set (ℝ × ℝ × ℝ)} {X Y : PointVectorField2D}
    {Δ : Jet2Pt2D → ℝ} (c₁ c₂ : ℝ)
    (hX : IsSecondOrderPdeSymmetryOn U X Δ) (hY : IsSecondOrderPdeSymmetryOn U Y Δ)
    (hXxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p) (hYxi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.xi p)
    (hXeta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p) (hYeta : ∀ p ∈ U, ContDiffAt ℝ 2 Y.eta p)
    (hXphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) (hYphi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.phi p) :
    IsSecondOrderPdeSymmetryOn U (c₁ • X + c₂ • Y) Δ := by
  refine IsSecondOrderPdeSymmetryOn.add (hX.smul c₁) (hY.smul c₂)
    (fun p hp ↦ (funext (PointVectorField2D.smul_xi c₁ X)).symm ▸ (hXxi p hp).const_smul c₁)
    (fun p hp ↦ (funext (PointVectorField2D.smul_xi c₂ Y)).symm ▸ (hYxi p hp).const_smul c₂)
    (fun p hp ↦ (funext (PointVectorField2D.smul_eta c₁ X)).symm ▸ (hXeta p hp).const_smul c₁)
    (fun p hp ↦ (funext (PointVectorField2D.smul_eta c₂ Y)).symm ▸ (hYeta p hp).const_smul c₂)
    (fun p hp ↦ (funext (PointVectorField2D.smul_phi c₁ X)).symm ▸ (hXphi p hp).const_smul c₁)
    (fun p hp ↦ (funext (PointVectorField2D.smul_phi c₂ Y)).symm ▸ (hYphi p hp).const_smul c₂)

lemma contDiffAt_sliceT {F : ℝ × ℝ × ℝ → ℝ} {x t u : ℝ}
    (hF : ContDiffAt ℝ 2 F (x, t, u)) :
    ContDiffAt ℝ 2 (fun τ : ℝ ↦ F (x, τ, u)) t :=
  hF.comp t (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma contDiffAt_sliceX {F : ℝ × ℝ × ℝ → ℝ} {x t u : ℝ}
    (hF : ContDiffAt ℝ 2 F (x, t, u)) :
    ContDiffAt ℝ 2 (fun τ : ℝ ↦ F (τ, t, u)) x :=
  hF.comp x (contDiffAt_id.prodMk contDiffAt_const)

lemma tendsto_inv_nat_add_one_pos :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma tendsto_neg_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
  simpa using tendsto_inv_nat_add_one_pos.neg

end Papers.arxiv_1007_1113
