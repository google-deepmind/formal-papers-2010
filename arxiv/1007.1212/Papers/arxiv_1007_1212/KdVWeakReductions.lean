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

public import Papers.arxiv_1007_1212.KdVSymmetries
public import Papers.arxiv_1007_1212.WeakSymmetry
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Weak Symmetry Reductions of the BBM Equation via KdV Generators

This module formalizes the two weak symmetry reduction examples of Section 4.2 of
Nadjafikhah, Ahangari, and Dodangeh (`arXiv:1007.1212v1`, `Ma-0901.tex:328–346`) in Lean with
standard Lean axioms:

* **Weak symmetry reduction 1 (`X₂ + X₃ = t ∂_x + ∂_t + ∂_u`, `Ma-0901.tex:328–336`)**:
  verifies the one-parameter flow and differential invariants `r = t² - 2x` and `w = u - t`
  (showing `u / t` is not invariant along `flowX2AddX3` and fails `IsGroupInvariantOn`), derives
  the exact BBM substitution identities for both `u(x, t) = t w(t² - 2x)` (with counterexample
  refuting equivalence with the paper's printed ODE) and `u(x, t) = t + w(t² - 2x)` (proving
  nonexistence of `C³` solutions on any nonempty open set).
* **Weak symmetry reduction 2 (`X₃ = t ∂_x + ∂_u`, `Ma-0901.tex:338–346`)**: verifies the
  one-parameter flow and differential invariants `r = t` and `w = u - x / t` (`t ≠ 0`), derives
  the exact BBM reduction `(t w'(t) + w(t) + 1) / t = 0`, constructs the sharp rational BBM
  solution `u(x, t) = (x + c) / t - 1`, and gives an explicit counterexample to the paper's printed
  formula `u(x, t) = (tx + x² + cx) / (t(x + c))`.

## Main declarations

* `Papers.arxiv_1007_1212.kdvX2AddX3`, `Papers.arxiv_1007_1212.flowX2AddX3`,
  `Papers.arxiv_1007_1212.groupX2AddX3`,
  `Papers.arxiv_1007_1212.invariant_r_flowX2AddX3`,
  `Papers.arxiv_1007_1212.invariant_w_flowX2AddX3`,
  `Papers.arxiv_1007_1212.not_invariant_paper_w_flowX2AddX3`,
  `Papers.arxiv_1007_1212.bbmResidual_paperAnsatz_X2AddX3`,
  `Papers.arxiv_1007_1212.paper_X2AddX3_ode_counterexample`,
  `Papers.arxiv_1007_1212.bbmResidual_invariantAnsatz_X2AddX3`,
  `Papers.arxiv_1007_1212.no_bbmSolution_invariantAnsatz_X2AddX3`: flow, invariants, exact
  residuals, counterexample, and nonexistence for `X₂ + X₃`.
* `Papers.arxiv_1007_1212.flowX3`, `Papers.arxiv_1007_1212.invariant_w_flowX3`,
  `Papers.arxiv_1007_1212.bbmResidual_invariantAnsatz_X3`,
  `Papers.arxiv_1007_1212.isBBMSolutionOn_invariantAnsatz_X3_iff`,
  `Papers.arxiv_1007_1212.sharp_X3_reduced_ode_solution`,
  `Papers.arxiv_1007_1212.isBBMSolutionOn_rational_X3`,
  `Papers.arxiv_1007_1212.paper_X3_solution_counterexample`: flow, invariants, exact reduced ODE,
  sharp rational solution, and counterexample for `X₃`.

## Source correspondence

* Section 4.2, Example 1 (`X₂ + X₃`, `Ma-0901.tex:328–336`): `kdvX2AddX3`, `flowX2AddX3`,
  `groupX2AddX3`, `invariant_r_flowX2AddX3`, `invariant_w_flowX2AddX3`,
  `not_invariant_paper_w_flowX2AddX3`, `bbmResidual_paperAnsatz_X2AddX3`,
  `paper_X2AddX3_ode_counterexample`, `bbmResidual_invariantAnsatz_X2AddX3`,
  `no_bbmSolution_invariantAnsatz_X2AddX3`.
* Section 4.2, Example 2 (`X₃`, `Ma-0901.tex:338–346`): `flowX3`, `invariant_w_flowX3`,
  `bbmResidual_invariantAnsatz_X3`, `isBBMSolutionOn_invariantAnsatz_X3_iff`,
  `sharp_X3_reduced_ode_solution`, `isBBMSolutionOn_rational_X3`,
  `paper_X3_solution_counterexample`.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_1007_1212

/-! ### Private definitional bridges -/

private theorem bbmResidual_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bbmResidual u p = partialT u p + partialX u p + u p * partialX u p - partialXXT u p := rfl

/-! ### Weak Symmetry Example 1 (`X₂ + X₃ = t ∂_x + ∂_t + ∂_u`) -/

/-- Infinitesimal generator `X₂ + X₃ = t ∂_x + ∂_t + ∂_u` (Section 4.2, Example 1,
`Ma-0901.tex:328–330`). -/
@[expose] def kdvX2AddX3 : PointVectorField := ⟨fun q ↦ q.2.1, fun _ ↦ 1, fun _ ↦ 1⟩
@[simp] theorem kdvX2AddX3_ξ (q : ℝ × ℝ × ℝ) : kdvX2AddX3.ξ q = q.2.1 := rfl
@[simp] theorem kdvX2AddX3_η (q : ℝ × ℝ × ℝ) : kdvX2AddX3.η q = 1 := rfl
@[simp] theorem kdvX2AddX3_φ (q : ℝ × ℝ × ℝ) : kdvX2AddX3.φ q = 1 := rfl

/-- One-parameter flow `Φ_λ(x, t, u) = (x + λ t + λ² / 2, t + λ, u + λ)` of `X₂ + X₃`. -/
@[expose] def flowX2AddX3 (lam : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + lam * q.2.1 + lam ^ 2 / 2, q.2.1 + lam, q.2.2 + lam)

@[simp] theorem flowX2AddX3_zero (q : ℝ × ℝ × ℝ) : flowX2AddX3 0 q = q := by
  cases q; simp [flowX2AddX3]

/-- Group composition law for `flowX2AddX3`. -/
theorem flowX2AddX3_add (lam mu : ℝ) (q : ℝ × ℝ × ℝ) :
    flowX2AddX3 (lam + mu) q = flowX2AddX3 mu (flowX2AddX3 lam q) := by
  simp only [flowX2AddX3]; ext <;> ring

/-- One-parameter point transformation group generated by `X₂ + X₃ = t ∂_x + ∂_t + ∂_u`. -/
@[expose] def groupX2AddX3 : OneParamPointGroup where
  act := flowX2AddX3
  act_zero := flowX2AddX3_zero
  act_add a b p := by rw [add_comm a b, flowX2AddX3_add]

@[simp] theorem groupX2AddX3_act_apply (lam : ℝ) (q : ℝ × ℝ × ℝ) :
    groupX2AddX3.act lam q = flowX2AddX3 lam q := rfl

/-- Infinitesimal generator property of `flowX2AddX3` at `λ = 0`. -/
theorem hasDerivAt_flowX2AddX3 (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun lam ↦ flowX2AddX3 lam q)
      (kdvX2AddX3.ξ q, kdvX2AddX3.η q, kdvX2AddX3.φ q) 0 := by
  have hb : HasDerivAt (fun lam : ℝ ↦ lam ^ 2 / 2) ((1 * (0 : ℝ) + (0 : ℝ) * 1) / 2) 0 := by
    simpa [sq] using (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).div_const 2)
  have h1 : HasDerivAt (fun lam : ℝ ↦ q.1 + lam * q.2.1 + lam ^ 2 / 2)
      (0 + 1 * q.2.1 + (1 * (0 : ℝ) + (0 : ℝ) * 1) / 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) q.1).add ((hasDerivAt_id (0 : ℝ)).mul_const q.2.1)).add hb
  have h2 : HasDerivAt (fun lam : ℝ ↦ q.2.1 + lam) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) q.2.1).add (hasDerivAt_id (0 : ℝ))
  have h3 : HasDerivAt (fun lam : ℝ ↦ q.2.2 + lam) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) q.2.2).add (hasDerivAt_id (0 : ℝ))
  exact (h1.prodMk (h2.prodMk h3)).congr_deriv
    (by ext <;> simp [kdvX2AddX3_ξ, kdvX2AddX3_η, kdvX2AddX3_φ])

/-- Invariance of `r(x, t) = t² - 2x` along the flow of `X₂ + X₃`. -/
theorem invariant_r_flowX2AddX3 (lam x t : ℝ) :
    (t + lam) ^ 2 - 2 * (x + lam * t + lam ^ 2 / 2) = t ^ 2 - 2 * x := by ring

/-- Invariance of `w(x, t, u) = u - t` along the flow of `X₂ + X₃`. -/
theorem invariant_w_flowX2AddX3 (lam t u : ℝ) : (u + lam) - (t + lam) = u - t := by ring

/-- Counterexample showing `u / t` is not invariant under `flowX2AddX3` (`Ma-0901.tex:332`),
and that `u(x, t) = t w(t² - 2x)` fails `IsGroupInvariantOn groupX2AddX3` whenever `w` takes any
value `≠ 1`: at `(x, t, u) = (0, 1, 0)` and `λ = 1`, `q.2.2 / q.2.1 = 1 / 2 ≠ 0 / 1`. -/
theorem not_invariant_paper_w_flowX2AddX3 :
    (let q := flowX2AddX3 1 (0, 1, 0)
     q.2.1 ≠ 0 ∧ q.2.2 / q.2.1 ≠ (0 : ℝ) / 1) ∧
    ∀ w : ℝ → ℝ, (∃ r : ℝ, w r ≠ 1) →
      ¬ IsGroupInvariantOn groupX2AddX3 (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) Set.univ := by
  refine ⟨?_, ?_⟩
  · dsimp only [flowX2AddX3]
    norm_num
  · rintro w ⟨r, hr⟩ hinv
    have h := hinv 1 (-r / 2, 0) (Set.mem_univ _) (Set.mem_univ _)
    simp only [groupX2AddX3_act_apply, flowX2AddX3] at h
    have hr' : (0 + 1 : ℝ) ^ 2 - 2 * (-r / 2 + 1 * 0 + 1 ^ 2 / 2) = r := by ring
    rw [hr'] at h
    apply hr
    linarith

private theorem continuousAt_invR (q : ℝ × ℝ) :
    ContinuousAt (fun r : ℝ × ℝ ↦ r.2 ^ 2 - 2 * r.1) q :=
  ((continuous_snd.pow 2).sub (continuous_const.mul continuous_fst)).continuousAt

private theorem hasDerivAt_invR_fst (x t : ℝ) : HasDerivAt (fun y : ℝ ↦ t ^ 2 - 2 * y) (-2) x :=
  ((hasDerivAt_const x (t ^ 2)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)

private theorem partialX_comp_invR {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (p.2 ^ 2 - 2 * p.1)) :
    partialX (fun q : ℝ × ℝ ↦ F (q.2 ^ 2 - 2 * q.1)) p = -2 * deriv F (p.2 ^ 2 - 2 * p.1) := by
  rw [partialX_comp_oneDim hF (hasDerivAt_invR_fst p.1 p.2).differentiableAt,
    partialX_def, (hasDerivAt_invR_fst p.1 p.2).deriv]; ring

private theorem partialT_comp_invR {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (p.2 ^ 2 - 2 * p.1)) :
    partialT (fun q : ℝ × ℝ ↦ F (q.2 ^ 2 - 2 * q.1)) p =
      2 * p.2 * deriv F (p.2 ^ 2 - 2 * p.1) := by
  have hg : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 * p.1) ((1 * p.2 + p.2 * 1) - 0) p.2 := by
    rw [show (fun t : ℝ ↦ t ^ 2 - 2 * p.1) = fun t : ℝ ↦ t * t - 2 * p.1 by ext t; ring]
    exact ((hasDerivAt_id p.2).mul (hasDerivAt_id p.2)).sub (hasDerivAt_const p.2 (2 * p.1))
  rw [partialT_comp_oneDim hF hg.differentiableAt, partialT_def, hg.deriv]; ring

private theorem differentiableAt_invR_snd (x t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2 - 2 * x) t := by
  rw [show (fun s : ℝ ↦ s ^ 2 - 2 * x) = fun s : ℝ ↦ s * s - 2 * x by ext s; ring]
  exact (differentiableAt_id.mul differentiableAt_id).sub (differentiableAt_const (2 * x))

private theorem partialX_snd_mul {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1) :
    partialX (fun q : ℝ × ℝ ↦ q.2 * f q) p = p.2 * partialX f p := by
  rw [partialX_def, partialX_def]; exact (hf.hasDerivAt.const_mul p.2).deriv

private theorem partialXX_comp_invR {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (p.2 ^ 2 - 2 * p.1)) :
    partialXX (fun q : ℝ × ℝ ↦ F (q.2 ^ 2 - 2 * q.1)) p =
      4 * deriv (deriv F) (p.2 ^ 2 - 2 * p.1) := by
  have hev : partialX (fun q : ℝ × ℝ ↦ F (q.2 ^ 2 - 2 * q.1)) =ᶠ[𝓝 p]
      fun r ↦ -2 * deriv F (r.2 ^ 2 - 2 * r.1) := by
    filter_upwards [(continuousAt_invR p).eventually (hF.eventually (by simp))] with r hr using
      partialX_comp_invR (hr.differentiableAt two_ne_zero)
  rw [partialXX_apply, partialX_congr_nhds hev, partialX_const_mul,
    partialX_comp_invR ((deriv_contDiffAt hF).differentiableAt one_ne_zero)]; ring

private theorem partialXXT_comp_invR {F : ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 3 F (t ^ 2 - 2 * x)) :
    partialXXT (fun p : ℝ × ℝ ↦ F (p.2 ^ 2 - 2 * p.1)) (x, t) =
      8 * t * deriv (deriv (deriv F)) (t ^ 2 - 2 * x) := by
  have hev : partialXX (fun p : ℝ × ℝ ↦ F (p.2 ^ 2 - 2 * p.1)) =ᶠ[𝓝 (x, t)]
      fun q ↦ 4 * deriv (deriv F) (q.2 ^ 2 - 2 * q.1) := by
    filter_upwards [(continuousAt_invR (x, t)).eventually (hF.eventually (by simp))] with q hq using
      partialXX_comp_invR (hq.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  rw [partialXXT_apply, partialT_congr_nhds hev, partialT_const_mul,
    partialT_comp_invR ((deriv_contDiffAt (deriv_contDiffAt hF)).differentiableAt one_ne_zero)]
  ring

/-- Exact BBM residual identity for `u(x, t) = t * w(t² - 2x)`:
`bbmResidual u (x, t) = (2 w'(r) - 2 w(r) w'(r) - 8 w'''(r)) t² - 2 w'(r) t - 4 w''(r) + w(r)`. -/
theorem bbmResidual_paperAnsatz_X2AddX3 {w : ℝ → ℝ} {x t : ℝ}
    (hw : ContDiffAt ℝ 3 w (t ^ 2 - 2 * x)) :
    bbmResidual (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      (2 * deriv w (t ^ 2 - 2 * x) -
        2 * w (t ^ 2 - 2 * x) * deriv w (t ^ 2 - 2 * x) -
        8 * deriv (deriv (deriv w)) (t ^ 2 - 2 * x)) * t ^ 2 -
      2 * deriv w (t ^ 2 - 2 * x) * t -
      4 * deriv (deriv w) (t ^ 2 - 2 * x) + w (t ^ 2 - 2 * x) := by
  have hux : ∀ q : ℝ × ℝ, DifferentiableAt ℝ w (q.2 ^ 2 - 2 * q.1) →
      partialX (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) q =
        -2 * q.2 * deriv w (q.2 ^ 2 - 2 * q.1) := fun q hwq ↦ by
    have hd := hwq.comp q.1 (hasDerivAt_invR_fst q.1 q.2).differentiableAt
    rw [partialX_snd_mul hd, partialX_comp_invR hwq]; ring
  have hut : partialT (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      w (t ^ 2 - 2 * x) + 2 * t ^ 2 * deriv w (t ^ 2 - 2 * x) := by
    rw [partialT_mul differentiableAt_id
      ((hw.differentiableAt three_ne_zero).comp t (differentiableAt_invR_snd x t)),
      partialT_snd, partialT_comp_invR (hw.differentiableAt three_ne_zero)]; ring
  have hev_ux : partialX (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) =ᶠ[𝓝 (x, t)]
      fun q ↦ -2 * q.2 * deriv w (q.2 ^ 2 - 2 * q.1) := by
    filter_upwards [(continuousAt_invR (x, t)).eventually (hw.eventually (by simp))] with q hq using
      hux q (hq.differentiableAt three_ne_zero)
  have huxx_eq : ∀ᶠ q in 𝓝 (x, t),
      partialXX (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) q =
        4 * q.2 * deriv (deriv w) (q.2 ^ 2 - 2 * q.1) := by
    filter_upwards [(continuousAt_invR (x, t)).eventually (hw.eventually (by simp))] with q hq
    have h_slice : partialX (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) =ᶠ[𝓝 q]
        fun r ↦ -2 * r.2 * deriv w (r.2 ^ 2 - 2 * r.1) := by
      filter_upwards [(continuousAt_invR q).eventually (hq.eventually (by simp))] with r hr using
        hux r (hr.differentiableAt three_ne_zero)
    rw [partialXX_apply, partialX_congr_nhds h_slice, partialX_def]
    have hd2 : HasDerivAt (fun y : ℝ ↦ -2 * q.2 * deriv w (q.2 ^ 2 - 2 * y))
        ((-2 * q.2) * (deriv (deriv w) (q.2 ^ 2 - 2 * q.1) * (-2))) q.1 :=
      (((deriv_contDiffAt hq).differentiableAt two_ne_zero).hasDerivAt.comp q.1
        (hasDerivAt_invR_fst q.1 q.2)).const_mul (-2 * q.2)
    rw [hd2.deriv]; ring
  have huxxt : partialXXT (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      4 * deriv (deriv w) (t ^ 2 - 2 * x) +
        8 * t ^ 2 * deriv (deriv (deriv w)) (t ^ 2 - 2 * x) := by
    rw [partialXXT_apply, partialT_congr_nhds huxx_eq]
    have hw3 : ContDiffAt ℝ 1 (deriv (deriv w)) (t ^ 2 - 2 * x) :=
      deriv_contDiffAt (deriv_contDiffAt hw)
    rw [partialT_mul (differentiableAt_id.const_mul 4)
      ((hw3.differentiableAt one_ne_zero).comp t (differentiableAt_invR_snd x t)),
      partialT_const_mul, partialT_snd, partialT_comp_invR (hw3.differentiableAt one_ne_zero)]
    ring
  rw [bbmResidual_apply, hut, hev_ux.self_of_nhds, huxxt]; ring

/-- Counterexample refuting equivalence between the paper's printed ODE
`(2 w_r - 2 w w_r - w_{rrr}) t² = 2 w_r t + 4 w_{rr} + w` (`Ma-0901.tex:333–335`) and the BBM
equation `bbmResidual u = 0` for `u(x, t) = t w(t² - 2x)`: for the `C³` profile
`w(r) = 1 - r³ / 6` at `(x, t) = (1 / 2, 1)` (`r = 0`), the printed ODE holds (`1 = 1`), whereas
`bbmResidual u (1 / 2, 1) = 9 ≠ 0`. -/
theorem paper_X2AddX3_ode_counterexample :
    let w : ℝ → ℝ := fun r ↦ 1 - r ^ 3 / 6
    let r : ℝ := (1 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ)
    ContDiff ℝ 3 w ∧
      (2 * deriv w r - 2 * w r * deriv w r - deriv (deriv (deriv w)) r) * (1 : ℝ) ^ 2 =
        2 * deriv w r * 1 + 4 * deriv (deriv w) r + w r ∧
      bbmResidual (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (1 / 2, 1) = 9 ∧
      bbmResidual (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (1 / 2, 1) ≠ 0 := by
  intro w r
  have hw_cont : ContDiff ℝ (⊤ : ℕ∞ω) w :=
    contDiff_const.sub ((contDiff_id.pow 3).div_const 6)
  have hd1 : deriv w = fun s : ℝ ↦ -(s ^ 2 / 2) := funext fun s ↦ by
    have h := (hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_id s).mul ((hasDerivAt_id s).mul (hasDerivAt_id s))).div_const 6)
    have hd : deriv w s = 0 - ((1 * (s * s) + s * (1 * s + s * 1)) / 6) := by
      convert h.deriv using 2
      · ext y; dsimp [w]; ring
      · simp
    rw [hd]; ring
  have hd2 : deriv (deriv w) = fun s : ℝ ↦ -s := funext fun s ↦ by
    have h := (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2).neg
    have hd : deriv (deriv w) s = -((1 * s + s * 1) / 2) := by
      rw [hd1]
      convert h.deriv using 2
      · ext y; simp [sq]
      · simp
    rw [hd]; ring
  have hd3 : deriv (deriv (deriv w)) = fun _ : ℝ ↦ (-1 : ℝ) := by
    ext s
    rw [hd2]
    exact (hasDerivAt_id s).neg.deriv
  have hres : bbmResidual (fun p : ℝ × ℝ ↦ p.2 * w (p.2 ^ 2 - 2 * p.1)) (1 / 2, 1) = 9 := by
    rw [bbmResidual_paperAnsatz_X2AddX3 (hw_cont.of_le le_top).contDiffAt, hd3, hd2, hd1]
    dsimp only [w]; norm_num
  refine ⟨hw_cont.of_le le_top, ?_, hres, by rw [hres]; norm_num⟩
  rw [hd3, hd2, hd1]
  dsimp only [w, r]
  norm_num

/-- Exact BBM residual identity for the true invariant ansatz `u(x, t) = t + w(t² - 2x)` of
`X₂ + X₃`: `bbmResidual u (x, t) = -8 w'''(r) t + (1 - 2 (1 + w(r)) w'(r))`. -/
theorem bbmResidual_invariantAnsatz_X2AddX3 {w : ℝ → ℝ} {x t : ℝ}
    (hw : ContDiffAt ℝ 3 w (t ^ 2 - 2 * x)) :
    bbmResidual (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      -8 * deriv (deriv (deriv w)) (t ^ 2 - 2 * x) * t +
        (1 - 2 * (1 + w (t ^ 2 - 2 * x)) * deriv w (t ^ 2 - 2 * x)) := by
  have hux : partialX (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      -2 * deriv w (t ^ 2 - 2 * x) := by
    rw [partialX_add (differentiableAt_const (x := x) (c := t))
      ((hw.differentiableAt three_ne_zero).comp x (hasDerivAt_invR_fst x t).differentiableAt),
      partialX_snd, zero_add, partialX_comp_invR (hw.differentiableAt three_ne_zero)]
  have hut : partialT (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      1 + 2 * t * deriv w (t ^ 2 - 2 * x) := by
    rw [partialT_add differentiableAt_id
      ((hw.differentiableAt three_ne_zero).comp t (differentiableAt_invR_snd x t)),
      partialT_snd, partialT_comp_invR (hw.differentiableAt three_ne_zero)]
  have hxx_eq : partialXX (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) =
      partialXX (fun p : ℝ × ℝ ↦ w (p.2 ^ 2 - 2 * p.1)) := by
    ext q; simp only [partialXX_apply, partialX_def]; congr 1; ext y; simp only [deriv_const_add']
  have huxxt : partialXXT (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) (x, t) =
      8 * t * deriv (deriv (deriv w)) (t ^ 2 - 2 * x) := by
    rw [partialXXT_apply, hxx_eq, ← partialXXT_apply, partialXXT_comp_invR hw]
  rw [bbmResidual_apply, hut, hux, huxxt]; ring

/-- Nonexistence theorem for the `X₂ + X₃` invariant ansatz: no `C³` profile `w : ℝ → ℝ`
makes `u(x, t) = t + w(t² - 2x)` a BBM solution on any nonempty open set `Ω ⊆ ℝ × ℝ`. -/
theorem no_bbmSolution_invariantAnsatz_X2AddX3 {w : ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hw : ContDiff ℝ 3 w) :
    ¬ IsBBMSolutionOn (fun p : ℝ × ℝ ↦ p.2 + w (p.2 ^ 2 - 2 * p.1)) Ω := by
  intro ⟨_, _, hres⟩; obtain ⟨⟨x₀, t₀⟩, hp₀⟩ := hne
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ (x₀, t₀) hp₀
  let r₀ := t₀ ^ 2 - 2 * x₀
  have hhalf_x : ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), |(t₀ ^ 2 - r) / 2 - x₀| < δ / 2 := fun r hr ↦ by
    rw [show (t₀ ^ 2 - r) / 2 - x₀ = (r₀ - r) / 2 by dsimp [r₀]; ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 : r₀ - r < δ := by linarith [hr.1]
    have h2 : r - r₀ < δ := by linarith [hr.2]
    linarith [abs_sub_lt_iff.mpr ⟨h1, h2⟩]
  have hdist_x : ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ),
      dist ((t₀ ^ 2 - r) / 2, t₀) (x₀, t₀) < δ := fun r hr ↦ by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; linarith [hhalf_x r hr]
  have hw'''_zero : ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ),
      deriv (deriv (deriv w)) r = 0 := fun r hr ↦ by
    let x₁ := (t₀ ^ 2 - r) / 2; let eps := min 1 (δ / (2 * (|t₀| + 1) + 2))
    have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have heps_le1 : eps ≤ 1 := min_le_left _ _
    have heps_le2 : eps ≤ δ / (2 * (|t₀| + 1) + 2) := min_le_right _ _
    let x₂ := x₁ + t₀ * eps + eps ^ 2 / 2; let t₂ := t₀ + eps
    have hp₂_dist : dist (x₂, t₂) (x₀, t₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]
        have h1 : |x₁ - x₀| < δ / 2 := hhalf_x r hr; have hsq : eps ^ 2 ≤ eps := by nlinarith
        have hbound : (|t₀| + 1) * eps < δ / 2 := by
          have hmul := mul_le_mul_of_nonneg_left heps_le2 (by positivity : (0 : ℝ) ≤ |t₀| + 1)
          have hlt : (|t₀| + 1) * (δ / (2 * (|t₀| + 1) + 2)) < δ / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (two_pos : (0 : ℝ) < 2)]
            nlinarith [abs_nonneg t₀]
          linarith
        have htri : |t₀ * eps + eps ^ 2 / 2| < δ / 2 := by
          calc |t₀ * eps + eps ^ 2 / 2| ≤ |t₀ * eps| + |eps ^ 2 / 2| := abs_add_le _ _
            _ = |t₀| * eps + eps ^ 2 / 2 := by
              rw [abs_mul, abs_of_pos heps_pos,
                abs_of_pos (by positivity : (0 : ℝ) < eps ^ 2 / 2)]
            _ < δ / 2 := by linarith
        rw [show x₂ - x₀ = (x₁ - x₀) + (t₀ * eps + eps ^ 2 / 2) by dsimp [x₂]; ring]
        linarith [abs_add_le (x₁ - x₀) (t₀ * eps + eps ^ 2 / 2)]
      · rw [Real.dist_eq, show t₂ - t₀ = eps by dsimp [t₂]; ring, abs_of_pos heps_pos]
        have hlt : δ / (2 * (|t₀| + 1) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg t₀]
        linarith
    have hres₁ := hres (x₁, t₀) (hball (hdist_x r hr))
    have hres₂ := hres (x₂, t₂) (hball hp₂_dist)
    rw [bbmResidual_invariantAnsatz_X2AddX3 hw.contDiffAt,
      show t₀ ^ 2 - 2 * x₁ = r by dsimp [x₁]; ring] at hres₁
    rw [bbmResidual_invariantAnsatz_X2AddX3 hw.contDiffAt,
      show t₂ ^ 2 - 2 * x₂ = r by dsimp [t₂, x₂, x₁]; ring] at hres₂
    have hsub : -8 * deriv (deriv (deriv w)) r * eps = 0 := by dsimp [t₂] at hres₂; linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right heps_pos.ne')).resolve_left
      (by norm_num)
  have hode : ∀ r ∈ Set.Ioo (r₀ - δ) (r₀ + δ), 2 * (1 + w r) * deriv w r = 1 := fun r hr ↦ by
    have hres₁ := hres ((t₀ ^ 2 - r) / 2, t₀) (hball (hdist_x r hr))
    rw [bbmResidual_invariantAnsatz_X2AddX3 hw.contDiffAt,
      show t₀ ^ 2 - 2 * ((t₀ ^ 2 - r) / 2) = r by ring, hw'''_zero r hr] at hres₁; linarith
  let g : ℝ → ℝ := fun r ↦ 2 * (1 + w r) * deriv w r
  have hg_ev : g =ᶠ[𝓝 r₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by linarith : r₀ - δ < r₀) (by linarith : r₀ < r₀ + δ)]
      with r hr using hode r hr
  have hw1 : ContDiff ℝ 2 (deriv w) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt (hw.contDiffAt.of_le (by norm_num))
  have hw2 : ContDiff ℝ 1 (deriv (deriv w)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt (hw1.contDiffAt.of_le le_rfl)
  have hg_deriv : deriv g = fun r ↦ 2 * deriv w r ^ 2 + 2 * (1 + w r) * deriv (deriv w) r :=
    funext fun r ↦ by
      have hd1 := ((hasDerivAt_const r (1 : ℝ)).add
        ((hw.differentiable three_ne_zero r).hasDerivAt)).const_mul 2
      have hd := hd1.mul (hw1.differentiable two_ne_zero r).hasDerivAt
      have hdg : deriv g r =
          2 * (0 + deriv w r) * deriv w r + 2 * (1 + w r) * deriv (deriv w) r := by
        convert hd.deriv using 2
      rw [hdg]; ring
  have hg'_ev : deriv g =ᶠ[𝓝 r₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg_ev.eventually_nhds] with r (hr : g =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ))
    rw [hr.deriv_eq, deriv_const']
  have hg''_formula : deriv (deriv g) r₀ =
      6 * deriv w r₀ * deriv (deriv w) r₀ + 2 * (1 + w r₀) * deriv (deriv (deriv w)) r₀ := by
    rw [hg_deriv]
    have hd_sq : HasDerivAt (fun s ↦ 2 * deriv w s ^ 2)
        (2 * (deriv (deriv w) r₀ * deriv w r₀ + deriv w r₀ * deriv (deriv w) r₀)) r₀ := by
      have hw'd := (hw1.differentiable two_ne_zero r₀).hasDerivAt
      simpa [sq] using (hw'd.mul hw'd).const_mul (2 : ℝ)
    have ha := ((hasDerivAt_const r₀ (1 : ℝ)).add
      ((hw.differentiable three_ne_zero r₀).hasDerivAt)).const_mul 2
    have hd2 := hd_sq.add (ha.mul (hw2.differentiable one_ne_zero r₀).hasDerivAt)
    have hdg2 : deriv (fun r ↦ 2 * deriv w r ^ 2 + 2 * (1 + w r) * deriv (deriv w) r) r₀ =
        2 * (deriv (deriv w) r₀ * deriv w r₀ + deriv w r₀ * deriv (deriv w) r₀) +
          (2 * (0 + deriv w r₀) * deriv (deriv w) r₀ +
            2 * (1 + w r₀) * deriv (deriv (deriv w)) r₀) := by
      convert hd2.deriv using 2
    rw [hdg2]; ring
  have hr₀_mem : r₀ ∈ Set.Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  rw [show deriv (deriv g) r₀ = 0 by rw [hg'_ev.deriv_eq, deriv_const'],
    hw'''_zero r₀ hr₀_mem] at hg''_formula
  have hg0 : g r₀ = 1 := hode r₀ hr₀_mem; have hg'0 : deriv g r₀ = 0 := hg'_ev.self_of_nhds
  rw [hg_deriv] at hg'0; dsimp only at hg'0
  rcases mul_eq_zero.mp (by linarith : deriv w r₀ * deriv (deriv w) r₀ = 0) with hw'0 | hw''0
  · dsimp [g] at hg0; rw [hw'0] at hg0; linarith
  · rw [hw''0, mul_zero, add_zero] at hg'0
    have hw'0 : deriv w r₀ = 0 := mul_self_eq_zero.mp (by linarith [sq (deriv w r₀)])
    dsimp [g] at hg0; rw [hw'0] at hg0; linarith

/-! ### Weak Symmetry Example 2 (`X₃ = t ∂_x + ∂_u`) -/

/-- One-parameter flow `Φ_λ(x, t, u) = (x + λ t, t, u + λ)` generated by `X₃ = t ∂_x + ∂_u`. -/
@[expose] def flowX3 (lam : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + lam * q.2.1, q.2.1, q.2.2 + lam)

@[simp] theorem flowX3_zero (q : ℝ × ℝ × ℝ) : flowX3 0 q = q := by cases q; simp [flowX3]

/-- Group composition law for `flowX3`. -/
theorem flowX3_add (lam mu : ℝ) (q : ℝ × ℝ × ℝ) :
    flowX3 (lam + mu) q = flowX3 mu (flowX3 lam q) := by simp only [flowX3]; ext <;> ring

/-- Infinitesimal generator property of `flowX3` at `λ = 0`. -/
theorem hasDerivAt_flowX3 (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun lam ↦ flowX3 lam q) (kdvX3.ξ q, kdvX3.η q, kdvX3.φ q) 0 := by
  have h1 := (hasDerivAt_const (0 : ℝ) q.1).add ((hasDerivAt_id (0 : ℝ)).mul_const q.2.1)
  have h3 := (hasDerivAt_const (0 : ℝ) q.2.2).add (hasDerivAt_id (0 : ℝ))
  exact (h1.prodMk ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk h3)).congr_deriv
    (by ext <;> simp [kdvX3_ξ, kdvX3_η, kdvX3_φ])

/-- Invariance of `w(x, t, u) = u - x / t` (`t ≠ 0`) along the flow of `X₃`. -/
theorem invariant_w_flowX3 (lam x u : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (u + lam) - (x + lam * t) / t = u - x / t := by field_simp [ht]; ring

/-- Exact BBM similarity reduction `bbmResidual (fun (x, t) ↦ x / t + w t) =`
`(t w'(t) + w(t) + 1) / t` (`t ≠ 0`), correcting the sign in `r w_r + w - 1 = 0`. -/
theorem bbmResidual_invariantAnsatz_X3 {w : ℝ → ℝ} {x t : ℝ} (ht : t ≠ 0)
    (hw : ContDiffAt ℝ 3 w t) :
    bbmResidual (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) (x, t) =
      (t * deriv w t + w t + 1) / t := by
  have hux : ∀ q : ℝ × ℝ, partialX (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) q = 1 / q.2 := fun q ↦ by
    have hd := ((hasDerivAt_id q.1).div_const q.2).add (hasDerivAt_const q.1 (w q.2))
    rw [partialX_def]; exact hd.deriv.trans (by ring)
  have hut : partialT (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) (x, t) = -x / t ^ 2 + deriv w t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ x / s) (x * (-(t ^ 2)⁻¹)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv ht).const_mul x
    rw [partialT_def]
    exact (hd1.add (hw.differentiableAt three_ne_zero).hasDerivAt).deriv.trans (by ring)
  have huxx : ∀ q : ℝ × ℝ, partialXX (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) q = 0 := fun q ↦ by
    rw [partialXX_apply, funext hux, partialX_def]; exact deriv_const q.1 (1 / q.2)
  have huxxt : partialXXT (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) (x, t) = 0 := by
    rw [partialXXT_apply, funext huxx, partialT_def, deriv_const']
  rw [bbmResidual_apply, hut, hux (x, t), huxxt]; field_simp [ht]; ring

/-- `u(x, t) = x / t + w(t)` solves BBM on `{t ≠ 0}` iff `t w'(t) + w(t) + 1 = 0`. -/
theorem isBBMSolutionOn_invariantAnsatz_X3_iff {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 3 w {t : ℝ | t ≠ 0}) :
    IsBBMSolutionOn (fun p : ℝ × ℝ ↦ p.1 / p.2 + w p.2) {p : ℝ × ℝ | p.2 ≠ 0} ↔
      ∀ t ≠ 0, t * deriv w t + w t + 1 = 0 := by
  have hopen1 : IsOpen {t : ℝ | t ≠ 0} := isOpen_ne
  constructor
  · intro ⟨_, _, hres⟩ t ht
    have h1 := hres (0, t) ht
    rw [bbmResidual_invariantAnsatz_X3 ht (hw.contDiffAt (hopen1.mem_nhds ht)), div_eq_zero_iff]
      at h1
    exact h1.resolve_right ht
  · intro hode
    refine ⟨isOpen_ne.preimage continuous_snd,
      (contDiffOn_fst.div contDiffOn_snd fun _ hp ↦ hp).add
        (hw.comp contDiffOn_snd fun _ hp ↦ hp), fun p hp ↦ ?_⟩
    rw [bbmResidual_invariantAnsatz_X3 hp (hw.contDiffAt (hopen1.mem_nhds hp)),
      hode p.2 hp, zero_div]

/-- General solution `w(t) = -1 + c / t` of the reduced ODE `t w'(t) + w(t) + 1 = 0` (`t ≠ 0`). -/
theorem sharp_X3_reduced_ode_solution (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t * deriv (fun s ↦ -1 + c / s) t + (-1 + c / t) + 1 = 0 := by
  have hd := (hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_inv ht).const_mul c)
  have hderiv : deriv (fun s ↦ -1 + c / s) t = 0 + c * -(t ^ 2)⁻¹ := by
    convert hd.deriv using 2
    ext s; simp [div_eq_mul_inv]
  rw [hderiv]; field_simp [ht]; ring

/-- Sharp family of rational BBM solutions `u(x, t) = (x + c) / t - 1` on `{p | p.2 ≠ 0}`. -/
theorem isBBMSolutionOn_rational_X3 (c : ℝ) :
    IsBBMSolutionOn (fun p : ℝ × ℝ ↦ (p.1 + c) / p.2 - 1) {p : ℝ × ℝ | p.2 ≠ 0} := by
  have hfn : (fun p : ℝ × ℝ ↦ (p.1 + c) / p.2 - 1) =
      fun p : ℝ × ℝ ↦ p.1 / p.2 + (-1 + c / p.2) := by
    ext p; by_cases ht : p.2 = 0; · simp [ht]
    · field_simp [ht]; ring
  rw [hfn]; exact (isBBMSolutionOn_invariantAnsatz_X3_iff
    (contDiffOn_const.add (contDiffOn_const.div contDiffOn_id fun _ ht ↦ ht))).mpr
    fun t ht ↦ sharp_X3_reduced_ode_solution c ht

/-- Counterexample to the paper's printed formula `u(x, t) = (t x + x² + c x) / (t (x + c))`:
at `c = 0` and `(x, t) = (1, 1)`, `bbmResidual u (1, 1) = 2 ≠ 0`. -/
theorem paper_X3_solution_counterexample :
    bbmResidual (fun p : ℝ × ℝ ↦ (p.2 * p.1 + p.1 ^ 2 + 0 * p.1) / (p.2 * (p.1 + 0))) (1, 1) =
      2 ∧ (2 : ℝ) ≠ 0 := by
  let u : ℝ × ℝ → ℝ := fun p ↦ (p.2 * p.1 + p.1 ^ 2 + 0 * p.1) / (p.2 * (p.1 + 0))
  have hev : u =ᶠ[𝓝 (1, 1)] fun p : ℝ × ℝ ↦ 1 + p.1 / p.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne one_ne_zero,
      continuous_snd.continuousAt.eventually_ne one_ne_zero] with p hx ht
    dsimp only [u]; field_simp [hx, ht]; ring
  have hux : partialX u (1, 1) = 1 := by
    have hd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (1 : ℝ)).div_const 1)
    rw [partialX_congr_nhds hev, partialX_def]
    exact hd.deriv.trans (by norm_num)
  have hut : partialT u (1, 1) = -1 := by
    have hd :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add ((hasDerivAt_inv one_ne_zero).const_mul (1 : ℝ))
    rw [partialT_congr_nhds hev, partialT_def]
    have hderiv : deriv (fun t : ℝ ↦ (1 : ℝ) + 1 / t) 1 = 0 + 1 * -(1 ^ 2)⁻¹ := by
      convert hd.deriv using 2
      ext t; simp [div_eq_mul_inv]
    rw [hderiv]; norm_num
  have hev_ux : partialX u =ᶠ[𝓝 (1, 1)] fun p : ℝ × ℝ ↦ 1 / p.2 := by
    filter_upwards [hev.eventually_nhds] with p (hp : u =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ 1 + q.1 / q.2)
    have hd := (hasDerivAt_const p.1 (1 : ℝ)).add ((hasDerivAt_id p.1).div_const p.2)
    rw [partialX_congr_nhds hp, partialX_def]
    exact hd.deriv.trans (by ring)
  have huxx_ev : partialXX u =ᶠ[𝓝 (1, 1)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev_ux.eventually_nhds] with p
      (hp : partialX u =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ 1 / q.2)
    rw [partialXX_apply, partialX_congr_nhds hp, partialX_def]; exact deriv_const p.1 (1 / p.2)
  have huxxt : partialXXT u (1, 1) = 0 := by
    rw [partialXXT_apply, partialT_congr_nhds huxx_ev, partialT_def, deriv_const']
  refine ⟨?_, two_ne_zero⟩
  rw [bbmResidual_apply, hut, hux, huxxt]; dsimp only [u]; norm_num

end Papers.arxiv_1007_1212
end
end
