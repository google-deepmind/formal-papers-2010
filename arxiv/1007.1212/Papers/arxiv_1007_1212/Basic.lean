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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Partial Differential Operators, Exact Solitons, and Jet Prolongations for BBM and KdV-Type PDEs

This module establishes the analytic foundation in Lean with standard Lean axioms for the group
analysis and weak symmetry study of the Benjamin-Bona-Mahony (BBM) equation and the companion
Korteweg-de Vries (KdV) type equation on real spacetime functions `u : ℝ × ℝ → ℝ`.

## Main declarations

* `Papers.arxiv_1007_1212.partialX`, `Papers.arxiv_1007_1212.partialT`,
  `Papers.arxiv_1007_1212.partialXX`, `Papers.arxiv_1007_1212.partialXT`,
  `Papers.arxiv_1007_1212.partialTT`, `Papers.arxiv_1007_1212.partialXXX`,
  `Papers.arxiv_1007_1212.partialXXT`, `Papers.arxiv_1007_1212.partialXTT`,
  `Papers.arxiv_1007_1212.partialTTT`: partial derivative operators on `ℝ × ℝ → ℝ`, together
  with `C^n` regularity, Schwarz mixed-partial symmetry, and profile chain-rule lemmas.
* `Papers.arxiv_1007_1212.bbmResidual`, `Papers.arxiv_1007_1212.IsBBMSolutionOn`,
  `Papers.arxiv_1007_1212.IsBBMSolution`, `Papers.arxiv_1007_1212.kdvTypeResidual`,
  `Papers.arxiv_1007_1212.IsKdVTypeSolutionOn`, `Papers.arxiv_1007_1212.IsKdVTypeSolution`:
  residuals and classical `C³` solution predicates for `u_t + u_x + u u_x - u_{xxt} = 0` and
  `u_t + u_x + u u_x + u_{xxx} = 0`.
* `Papers.arxiv_1007_1212.sechSq`, `Papers.arxiv_1007_1212.bbmSoliton`,
  `Papers.arxiv_1007_1212.kdvTypeSoliton`: non-constant smooth solitary-wave solutions
  inhabiting `IsBBMSolution` and `IsKdVTypeSolution`.
* `Papers.arxiv_1007_1212.PointVectorField`, `Papers.arxiv_1007_1212.lieChar`,
  `Papers.arxiv_1007_1212.SatisfiesInvariantSurfaceOn`: infinitesimal point generators on
  `ℝ × ℝ × ℝ`, Lie characteristic, and invariant surface condition.
* `Papers.arxiv_1007_1212.prolongX`, `Papers.arxiv_1007_1212.prolongT`,
  `Papers.arxiv_1007_1212.prolongXX`, `Papers.arxiv_1007_1212.prolongXXX`,
  `Papers.arxiv_1007_1212.prolongXXT`, `Papers.arxiv_1007_1212.prolongBBM`,
  `Papers.arxiv_1007_1212.prolongKdVType`: Olver's recursive third-order jet prolongations,
  total-derivative equivalence via the Lie characteristic, and PDE prolongations.

## Source correspondence

* Section 1, eq. (1.1) (`Ma-0901.tex:47–49`): `bbmResidual`, `IsBBMSolutionOn`, `IsBBMSolution`.
* Section 1, eq. (1.2) (`Ma-0901.tex:52–54`): `kdvTypeResidual`, `IsKdVTypeSolutionOn`,
  `IsKdVTypeSolution`.
* Section 4.1, eqs. (4.3)–(4.4) and prolongation formulas (`Ma-0901.tex:195–216`):
  `PointVectorField`, `SatisfiesInvariantSurfaceOn`, `lieChar`, `prolongX`, `prolongT`,
  `prolongXX`, `prolongXXX`, `prolongXXT`, `prolongX_eq_lieChar`, and `prolongT_eq_lieChar`.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_1007_1212

/-! ### Partial derivatives on `ℝ × ℝ → ℝ` -/

/-- Spatial partial derivative `u_x` of `u : ℝ × ℝ → ℝ` at `p = (x, t)`. -/
@[expose] def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2)) p.1

/-- Temporal partial derivative `u_t` of `u : ℝ × ℝ → ℝ` at `p = (x, t)`. -/
@[expose] def partialT (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (p.1, t)) p.2

/-- Second spatial partial derivative `u_{xx}`. -/
@[expose] def partialXX (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialX (partialX u)

/-- Mixed partial derivative `u_{xt} = ∂_t (∂_x u)`. -/
@[expose] def partialXT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialT (partialX u)

/-- Second temporal partial derivative `u_{tt}`. -/
@[expose] def partialTT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialT (partialT u)

/-- Third spatial partial derivative `u_{xxx}`. -/
@[expose] def partialXXX (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialX (partialXX u)

/-- Mixed third partial derivative `u_{xxt} = ∂_t (∂_{xx} u)`. -/
@[expose] def partialXXT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialT (partialXX u)

/-- Mixed third partial derivative `u_{xtt} = ∂_t (∂_{xt} u)`. -/
@[expose] def partialXTT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialT (partialXT u)

/-- Third temporal partial derivative `u_{ttt}`. -/
@[expose] def partialTTT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialT (partialTT u)

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := rfl

/-- Evaluation of `partialX` on a pair `(x, t)`. -/
theorem partialX_mk (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX u (x, t) = deriv (fun y ↦ u (y, t)) x := rfl

/-- Definitional unfolding of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT u p = deriv (fun t ↦ u (p.1, t)) p.2 := rfl

/-- Evaluation of `partialT` on a pair `(x, t)`. -/
theorem partialT_mk (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT u (x, t) = deriv (fun s ↦ u (x, s)) t := rfl

/-- Definitional unfolding of `partialXX`. -/
theorem partialXX_def (u : ℝ × ℝ → ℝ) : partialXX u = partialX (partialX u) := rfl

/-- Pointwise unfolding of `partialXX`. -/
theorem partialXX_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX u p = partialX (partialX u) p := rfl

/-- Definitional unfolding of `partialXT`. -/
theorem partialXT_def (u : ℝ × ℝ → ℝ) : partialXT u = partialT (partialX u) := rfl

/-- Pointwise unfolding of `partialXT`. -/
theorem partialXT_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXT u p = partialT (partialX u) p := rfl

/-- Definitional unfolding of `partialTT`. -/
theorem partialTT_def (u : ℝ × ℝ → ℝ) : partialTT u = partialT (partialT u) := rfl

/-- Pointwise unfolding of `partialTT`. -/
theorem partialTT_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTT u p = partialT (partialT u) p := rfl

/-- Definitional unfolding of `partialXXX`. -/
theorem partialXXX_def (u : ℝ × ℝ → ℝ) : partialXXX u = partialX (partialXX u) := rfl

/-- Pointwise unfolding of `partialXXX`. -/
theorem partialXXX_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXXX u p = partialX (partialXX u) p := rfl

/-- Definitional unfolding of `partialXXT`. -/
theorem partialXXT_def (u : ℝ × ℝ → ℝ) : partialXXT u = partialT (partialXX u) := rfl

/-- Pointwise unfolding of `partialXXT`. -/
theorem partialXXT_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXXT u p = partialT (partialXX u) p := rfl

/-- Definitional unfolding of `partialXTT`. -/
theorem partialXTT_def (u : ℝ × ℝ → ℝ) : partialXTT u = partialT (partialXT u) := rfl

/-- Pointwise unfolding of `partialXTT`. -/
theorem partialXTT_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXTT u p = partialT (partialXT u) p := rfl

/-- Definitional unfolding of `partialTTT`. -/
theorem partialTTT_def (u : ℝ × ℝ → ℝ) : partialTTT u = partialT (partialTT u) := rfl

/-- Pointwise unfolding of `partialTTT`. -/
theorem partialTTT_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTTT u p = partialT (partialTT u) p := rfl

/-- Computing `partialX u p` from `HasDerivAt` along the horizontal slice. -/
theorem hasDerivAt_partialX_eq {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun x ↦ u (x, p.2)) d p.1) : partialX u p = d :=
  h.deriv

/-- Computing `partialT u p` from `HasDerivAt` along the vertical slice. -/
theorem hasDerivAt_partialT_eq {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun t ↦ u (p.1, t)) d p.2) : partialT u p = d :=
  h.deriv

/-- Local germ invariance of `partialX` on neighborhoods. -/
theorem partialX_eventuallyEq {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u₁ =ᶠ[𝓝 p] u₂) :
    partialX u₁ =ᶠ[𝓝 p] partialX u₂ := by
  filter_upwards [h.eventually_nhds] with q hq
  have hslice : (fun x ↦ u₁ (x, q.2)) =ᶠ[𝓝 q.1] (fun x ↦ u₂ (x, q.2)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hq
  exact hslice.deriv_eq

/-- Local germ invariance of `partialT` on neighborhoods. -/
theorem partialT_eventuallyEq {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u₁ =ᶠ[𝓝 p] u₂) :
    partialT u₁ =ᶠ[𝓝 p] partialT u₂ := by
  filter_upwards [h.eventually_nhds] with q hq
  have hslice : (fun t ↦ u₁ (q.1, t)) =ᶠ[𝓝 q.2] (fun t ↦ u₂ (q.1, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hq
  exact hslice.deriv_eq

/-- Pointwise local invariance of `partialX`. -/
theorem partialX_congr_nhds {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u₁ =ᶠ[𝓝 p] u₂) :
    partialX u₁ p = partialX u₂ p :=
  (partialX_eventuallyEq h).self_of_nhds

/-- Pointwise local invariance of `partialT`. -/
theorem partialT_congr_nhds {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : u₁ =ᶠ[𝓝 p] u₂) :
    partialT u₁ p = partialT u₂ p :=
  (partialT_eventuallyEq h).self_of_nhds

/-- Spatial partial derivative of a constant function vanishes. -/
@[simp]
theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 :=
  deriv_const p.1 c

/-- Temporal partial derivative of a constant function vanishes. -/
@[simp]
theorem partialT_const (c : ℝ) (p : ℝ × ℝ) : partialT (fun _ ↦ c) p = 0 :=
  deriv_const p.2 c

/-- Second spatial partial derivative of a constant function vanishes. -/
@[simp]
theorem partialXX_const (c : ℝ) (p : ℝ × ℝ) : partialXX (fun _ ↦ c) p = 0 := by
  rw [partialXX_apply]
  have h : partialX (fun _ ↦ c) = fun _ ↦ 0 := funext (partialX_const c)
  rw [h, partialX_const]

/-- Mixed partial derivative `partialXT` of a constant function vanishes. -/
@[simp]
theorem partialXT_const (c : ℝ) (p : ℝ × ℝ) : partialXT (fun _ ↦ c) p = 0 := by
  rw [partialXT_apply]
  have h : partialX (fun _ ↦ c) = fun _ ↦ 0 := funext (partialX_const c)
  rw [h, partialT_const]

/-- Second temporal partial derivative of a constant function vanishes. -/
@[simp]
theorem partialTT_const (c : ℝ) (p : ℝ × ℝ) : partialTT (fun _ ↦ c) p = 0 := by
  rw [partialTT_apply]
  have h : partialT (fun _ ↦ c) = fun _ ↦ 0 := funext (partialT_const c)
  rw [h, partialT_const]

/-- Third spatial partial derivative of a constant function vanishes. -/
@[simp]
theorem partialXXX_const (c : ℝ) (p : ℝ × ℝ) : partialXXX (fun _ ↦ c) p = 0 := by
  rw [partialXXX_apply]
  have h : partialXX (fun _ ↦ c) = fun _ ↦ 0 := funext (partialXX_const c)
  rw [h, partialX_const]

/-- Mixed third partial derivative `partialXXT` of a constant function vanishes. -/
@[simp]
theorem partialXXT_const (c : ℝ) (p : ℝ × ℝ) : partialXXT (fun _ ↦ c) p = 0 := by
  rw [partialXXT_apply]
  have h : partialXX (fun _ ↦ c) = fun _ ↦ 0 := funext (partialXX_const c)
  rw [h, partialT_const]

/-- Spatial partial derivative of the first projection is `1`. -/
@[simp]
theorem partialX_fst (p : ℝ × ℝ) : partialX Prod.fst p = 1 :=
  deriv_id p.1

/-- Temporal partial derivative of the first projection is `0`. -/
@[simp]
theorem partialT_fst (p : ℝ × ℝ) : partialT Prod.fst p = 0 :=
  deriv_const p.2 p.1

/-- Spatial partial derivative of the second projection is `0`. -/
@[simp]
theorem partialX_snd (p : ℝ × ℝ) : partialX Prod.snd p = 0 :=
  deriv_const p.1 p.2

/-- Temporal partial derivative of the second projection is `1`. -/
@[simp]
theorem partialT_snd (p : ℝ × ℝ) : partialT Prod.snd p = 1 :=
  deriv_id p.2

/-- Joint differentiability implies differentiability along the spatial slice. -/
theorem differentiableAt_fst_slice {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1 :=
  hu.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

/-- Joint differentiability implies differentiability along the temporal slice. -/
theorem differentiableAt_snd_slice {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2 :=
  hu.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

/-- Negation commutes with `partialX`. -/
theorem partialX_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ -u q) p = -partialX u p :=
  deriv.neg

/-- Negation commutes with `partialT`. -/
theorem partialT_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT (fun q ↦ -u q) p = -partialT u p :=
  deriv.neg

/-- Scalar multiplication commutes with `partialX`. -/
theorem partialX_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * u q) p = c * partialX u p :=
  deriv_const_mul_field c

/-- Scalar multiplication commutes with `partialT`. -/
theorem partialT_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT (fun q ↦ c * u q) p = c * partialT u p :=
  deriv_const_mul_field c

/-- Additivity of `partialX` for spatially differentiable functions. -/
theorem partialX_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun x ↦ v (x, p.2)) p.1) :
    partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p :=
  deriv_add hu hv

/-- Additivity of `partialT` for temporally differentiable functions. -/
theorem partialT_add {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialT (fun q ↦ u q + v q) p = partialT u p + partialT v p :=
  deriv_add hu hv

/-- Subtraction rule for `partialX`. -/
theorem partialX_sub {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun x ↦ v (x, p.2)) p.1) :
    partialX (fun q ↦ u q - v q) p = partialX u p - partialX v p :=
  deriv_sub hu hv

/-- Subtraction rule for `partialT`. -/
theorem partialT_sub {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialT (fun q ↦ u q - v q) p = partialT u p - partialT v p :=
  deriv_sub hu hv

/-- Leibniz product rule for `partialX`. -/
theorem partialX_mul {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1)
    (hv : DifferentiableAt ℝ (fun x ↦ v (x, p.2)) p.1) :
    partialX (fun q ↦ u q * v q) p = partialX u p * v p + u p * partialX v p :=
  deriv_mul hu hv

/-- Leibniz product rule for `partialT`. -/
theorem partialT_mul {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hv : DifferentiableAt ℝ (fun t ↦ v (p.1, t)) p.2) :
    partialT (fun q ↦ u q * v q) p = partialT u p * v p + u p * partialT v p :=
  deriv_mul hu hv

/-- Chain rule for `partialX` applied to a 1D profile `F ∘ g`. -/
theorem partialX_comp_oneDim {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (g p))
    (hg : DifferentiableAt ℝ (fun x ↦ g (x, p.2)) p.1) :
    partialX (fun q ↦ F (g q)) p = deriv F (g p) * partialX g p :=
  deriv_comp p.1 hF hg

/-- Chain rule for `partialT` applied to a 1D profile `F ∘ g`. -/
theorem partialT_comp_oneDim {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (g p))
    (hg : DifferentiableAt ℝ (fun t ↦ g (p.1, t)) p.2) :
    partialT (fun q ↦ F (g q)) p = deriv F (g p) * partialT g p :=
  deriv_comp p.2 hF hg

/-! ### Smoothness and Schwarz mixed-partial symmetry -/

private theorem partialX_eventuallyEq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) :
    partialX u =ᶠ[𝓝 p] fun q ↦ fderiv ℝ u q (1, 0) := by
  obtain ⟨V, hV, huV⟩ := hu.contDiffOn (m := 1) le_rfl (by simp)
  filter_upwards [(huV.differentiableOn one_ne_zero).eventually_differentiableAt hV] with q hq
  have hsl : HasDerivAt (fun x ↦ (x, q.2)) (1, 0) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  exact (hq.hasFDerivAt.comp_hasDerivAt q.1 hsl).deriv

private theorem partialT_eventuallyEq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) :
    partialT u =ᶠ[𝓝 p] fun q ↦ fderiv ℝ u q (0, 1) := by
  obtain ⟨V, hV, huV⟩ := hu.contDiffOn (m := 1) le_rfl (by simp)
  filter_upwards [(huV.differentiableOn one_ne_zero).eventually_differentiableAt hV] with q hq
  have hsl : HasDerivAt (fun t ↦ (q.1, t)) (0, 1) q.2 :=
    HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2)
  exact (hq.hasFDerivAt.comp_hasDerivAt q.2 hsl).deriv

/-- If `u` is `C^(n + 1)` at `p`, then `partialX u` is `C^n` at `p`. -/
theorem partialX_contDiffAt {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + 1) u p) : ContDiffAt ℝ n (partialX u) p :=
  ((hu.fderiv_right (m := n) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (partialX_eventuallyEq_fderiv (hu.of_le le_add_self))

/-- If `u` is `C^(n + 1)` at `p`, then `partialT u` is `C^n` at `p`. -/
theorem partialT_contDiffAt {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + 1) u p) : ContDiffAt ℝ n (partialT u) p :=
  ((hu.fderiv_right (m := n) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (partialT_eventuallyEq_fderiv (hu.of_le le_add_self))

/-- Flexible-order `ContDiffAt` regularity for `partialX`. -/
theorem partialX_contDiffAt_of_le {m n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ m u p) (hmn : n + 1 ≤ m) : ContDiffAt ℝ n (partialX u) p :=
  partialX_contDiffAt (hu.of_le hmn)

/-- Flexible-order `ContDiffAt` regularity for `partialT`. -/
theorem partialT_contDiffAt_of_le {m n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ m u p) (hmn : n + 1 ≤ m) : ContDiffAt ℝ n (partialT u) p :=
  partialT_contDiffAt (hu.of_le hmn)

/-- If `u` is `C^(n + 1)` on an open set `Ω`, then `partialX u` is `C^n` on `Ω`. -/
theorem partialX_contDiffOn {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) : ContDiffOn ℝ n (partialX u) Ω :=
  fun _ hp ↦ (partialX_contDiffAt (hu.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt

/-- If `u` is `C^(n + 1)` on an open set `Ω`, then `partialT u` is `C^n` on `Ω`. -/
theorem partialT_contDiffOn {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) : ContDiffOn ℝ n (partialT u) Ω :=
  fun _ hp ↦ (partialT_contDiffAt (hu.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt

/-- If `u` is globally `C^(n + 1)`, then `partialX u` is globally `C^n`. -/
theorem partialX_contDiff {n : ℕ∞ω} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialX u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ partialX_contDiffAt hu.contDiffAt

/-- If `u` is globally `C^(n + 1)`, then `partialT u` is globally `C^n`. -/
theorem partialT_contDiff {n : ℕ∞ω} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialT u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ partialT_contDiffAt hu.contDiffAt

/-- Schwarz symmetry of mixed second partial derivatives for `C²` functions at `p`. -/
theorem partialT_partialX_eq {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) : partialT (partialX u) p = partialX (partialT u) p :=
  (deriv_deriv_comm (𝕜 := ℝ) (g := u) (t := p.1) (x := p.2) (hu.of_le (by simp))).symm

/-- `partialXT u p` equals `partialX (partialT u) p` when `u` is `C²` at `p`. -/
theorem partialXT_eq_partialX_partialT {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) : partialXT u p = partialX (partialT u) p :=
  partialT_partialX_eq hu

/-- Third-order mixed partial commutation `∂_x (∂_{xt} u) = ∂_{xxt} u` for `C³` functions. -/
theorem partialX_partialXT_eq_partialXXT {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u p) : partialX (partialXT u) p = partialXXT u p :=
  (partialT_partialX_eq (partialX_contDiffAt_of_le hu (by norm_num))).symm

/-- Third-order mixed partial commutation `u_{xxt} = ∂_{xx} (∂_t u)` for `C³` functions. -/
theorem partialXXT_eq_partialXX_partialT {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u p) : partialXXT u p = partialX (partialX (partialT u)) p := by
  have h1 : partialXXT u p = partialX (partialT (partialX u)) p :=
    partialT_partialX_eq (partialX_contDiffAt_of_le hu (by norm_num))
  have hev : partialT (partialX u) =ᶠ[𝓝 p] partialX (partialT u) := by
    filter_upwards [(hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with q hq
    exact partialT_partialX_eq hq
  exact h1.trans (partialX_congr_nhds hev)

/-! ### 1D derivative helpers and traveling-wave identities -/

/-- If `F : ℝ → ℝ` is `C^(n + 1)` at `x`, then `deriv F` is `C^n` at `x`. -/
theorem deriv_contDiffAt {n : ℕ∞ω} {F : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ (n + 1) F x) : ContDiffAt ℝ n (deriv F) x := by
  have hev : deriv F =ᶠ[𝓝 x] fun y ↦ fderiv ℝ F y 1 := by
    obtain ⟨V, hV, hFV⟩ := (hF.of_le le_add_self).contDiffOn (m := 1) le_rfl (by simp)
    filter_upwards [(hFV.differentiableOn one_ne_zero).eventually_differentiableAt hV] with y hy
    exact hy.hasFDerivAt.hasDerivAt.deriv
  exact ((hF.fderiv_right (m := n) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

/-- Chain rule for scaling the input of a 1D differentiable function:
`d/dr g(a * r) = a * g'(a * r)`. -/
theorem deriv_comp_mul_left {g : ℝ → ℝ} (hg : Differentiable ℝ g) (a r : ℝ) :
    deriv (fun y ↦ g (a * y)) r = a * deriv g (a * r) := by
  have h : HasDerivAt (fun y ↦ g (a * y)) (deriv g (a * r) * (a * 1)) r :=
    (hg (a * r)).hasDerivAt.comp r ((hasDerivAt_id r).const_mul a)
  rw [h.deriv]
  ring

/-- Spatial derivative of a traveling wave `u(x, t) = F(x - c * t)`. -/
theorem partialX_travelingWave {F : ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (p.1 - c * p.2)) :
    partialX (fun q ↦ F (q.1 - c * q.2)) p = deriv F (p.1 - c * p.2) := by
  have hg : HasDerivAt (fun x ↦ x - c * p.2) 1 p.1 := by
    simpa using (hasDerivAt_id p.1).sub_const (c * p.2)
  rw [partialX_comp_oneDim hF hg.differentiableAt, partialX_def, hg.deriv, mul_one]

/-- Temporal derivative of a traveling wave `u(x, t) = F(x - c * t)`. -/
theorem partialT_travelingWave {F : ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (p.1 - c * p.2)) :
    partialT (fun q ↦ F (q.1 - c * q.2)) p = -c * deriv F (p.1 - c * p.2) := by
  have hg : HasDerivAt (fun t ↦ p.1 - c * t) (-c) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p.1 - c * t) (0 - c * 1) p.2 :=
      (hasDerivAt_const p.2 p.1).sub ((hasDerivAt_id p.2).const_mul c)
    convert h1 using 1
    ring
  rw [partialT_comp_oneDim hF hg.differentiableAt, partialT_def, hg.deriv]
  ring

/-- Second spatial derivative of a traveling wave `u(x, t) = F(x - c * t)`. -/
theorem partialXX_travelingWave {F : ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (p.1 - c * p.2)) :
    partialXX (fun q ↦ F (q.1 - c * q.2)) p = deriv (deriv F) (p.1 - c * p.2) := by
  have hev : partialX (fun q ↦ F (q.1 - c * q.2)) =ᶠ[𝓝 p]
      fun q ↦ deriv F (q.1 - c * q.2) := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 - c * q.2) p :=
      (continuous_fst.sub (continuous_const.mul continuous_snd)).continuousAt
    filter_upwards [hcont.eventually (hF.eventually (by simp))] with q hq
    exact partialX_travelingWave c (hq.differentiableAt two_ne_zero)
  rw [partialXX_apply, partialX_congr_nhds hev]
  exact partialX_travelingWave c ((deriv_contDiffAt hF).differentiableAt one_ne_zero)

/-- Third spatial derivative of a traveling wave `u(x, t) = F(x - c * t)`. -/
theorem partialXXX_travelingWave {F : ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 3 F (p.1 - c * p.2)) :
    partialXXX (fun q ↦ F (q.1 - c * q.2)) p = deriv (deriv (deriv F)) (p.1 - c * p.2) := by
  have hev : partialXX (fun q ↦ F (q.1 - c * q.2)) =ᶠ[𝓝 p]
      fun q ↦ deriv (deriv F) (q.1 - c * q.2) := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 - c * q.2) p :=
      (continuous_fst.sub (continuous_const.mul continuous_snd)).continuousAt
    filter_upwards [hcont.eventually (hF.eventually (by simp))] with q hq
    exact partialXX_travelingWave c (hq.of_le (by norm_num))
  rw [partialXXX_apply, partialX_congr_nhds hev]
  have hF2 : ContDiffAt ℝ 2 (deriv F) (p.1 - c * p.2) := deriv_contDiffAt hF
  exact partialX_travelingWave c ((deriv_contDiffAt hF2).differentiableAt one_ne_zero)

/-- Mixed third derivative `u_{xxt}` of a traveling wave `u(x, t) = F(x - c * t)`. -/
theorem partialXXT_travelingWave {F : ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 3 F (p.1 - c * p.2)) :
    partialXXT (fun q ↦ F (q.1 - c * q.2)) p = -c * deriv (deriv (deriv F)) (p.1 - c * p.2) := by
  have hev : partialXX (fun q ↦ F (q.1 - c * q.2)) =ᶠ[𝓝 p]
      fun q ↦ deriv (deriv F) (q.1 - c * q.2) := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 - c * q.2) p :=
      (continuous_fst.sub (continuous_const.mul continuous_snd)).continuousAt
    filter_upwards [hcont.eventually (hF.eventually (by simp))] with q hq
    exact partialXX_travelingWave c (hq.of_le (by norm_num))
  rw [partialXXT_apply, partialT_congr_nhds hev]
  have hF2 : ContDiffAt ℝ 2 (deriv F) (p.1 - c * p.2) := deriv_contDiffAt hF
  exact partialT_travelingWave c ((deriv_contDiffAt hF2).differentiableAt one_ne_zero)

/-! ### BBM and KdV-type PDE residuals and classical solutions -/

/-- Residual of the Benjamin-Bona-Mahony (BBM) equation (eq. 1.1):
`u_t + u_x + u u_x - u_{xxt}`. -/
@[expose] def bbmResidual (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT u p + partialX u p + u p * partialX u p - partialXXT u p

/-- Classical `C³` solution predicate for the BBM equation on an open set `Ω ⊆ ℝ × ℝ`. -/
@[expose] def IsBBMSolutionOn (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 3 u Ω ∧ ∀ p ∈ Ω, bbmResidual u p = 0

/-- Global classical `C³` solution predicate for the BBM equation on `ℝ × ℝ`. -/
@[expose] def IsBBMSolution (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧ ∀ p, bbmResidual u p = 0

/-- Residual of the KdV-type equation (eq. 1.2):
`u_t + u_x + u u_x + u_{xxx}`. -/
@[expose] def kdvTypeResidual (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT u p + partialX u p + u p * partialX u p + partialXXX u p

/-- Classical `C³` solution predicate for the KdV-type equation on an open set `Ω ⊆ ℝ × ℝ`. -/
@[expose] def IsKdVTypeSolutionOn (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 3 u Ω ∧ ∀ p ∈ Ω, kdvTypeResidual u p = 0

/-- Global classical `C³` solution predicate for the KdV-type equation on `ℝ × ℝ`. -/
@[expose] def IsKdVTypeSolution (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧ ∀ p, kdvTypeResidual u p = 0

/-- Every global BBM solution restricts to a BBM solution on any open set `Ω`. -/
theorem IsBBMSolution.isBBMSolutionOn {u : ℝ × ℝ → ℝ} (hu : IsBBMSolution u)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) : IsBBMSolutionOn u Ω :=
  ⟨hΩ, hu.1.contDiffOn, fun p _ ↦ hu.2 p⟩

/-- Every constant function is a global BBM solution. -/
theorem isBBMSolution_const (c : ℝ) : IsBBMSolution (fun _ ↦ c) :=
  ⟨contDiff_const, fun p ↦ by simp [bbmResidual]⟩

/-! ### Hyperbolic secant squared and exact solitary-wave witnesses -/

/-- Squared hyperbolic secant `sech²(r) = 1 / cosh²(r)`. -/
@[expose] def sechSq (r : ℝ) : ℝ :=
  1 / Real.cosh r ^ 2

/-- Identity `sech²(r) = 1 - tanh²(r)`. -/
theorem sechSq_eq_one_sub_tanh_sq (r : ℝ) : sechSq r = 1 - Real.tanh r ^ 2 :=
  (Real.one_sub_tanh_sq r).symm

/-- `sechSq` is globally smooth (`C^⊤`). -/
theorem sechSq_contDiff : ContDiff ℝ (⊤ : ℕ∞ω) sechSq := by
  have h : sechSq = fun r ↦ 1 - Real.tanh r ^ 2 := funext sechSq_eq_one_sub_tanh_sq
  rw [h]
  exact contDiff_const.sub (Real.contDiff_tanh.pow 2)

/-- First derivative of `sech²(r)`: `(sech²)'(r) = -2 tanh(r) sech²(r)`. -/
theorem deriv_sechSq (r : ℝ) : deriv sechSq r = -2 * Real.tanh r * sechSq r := by
  have h : sechSq = fun y ↦ 1 - Real.tanh y ^ 2 := funext sechSq_eq_one_sub_tanh_sq
  have ht : HasDerivAt (fun y ↦ Real.tanh y ^ 2)
      (2 * Real.tanh r * (1 / Real.cosh r ^ 2)) r := by
    have hmul := (Real.hasDerivAt_tanh r).mul (Real.hasDerivAt_tanh r)
    convert hmul using 1
    · ext y; simp [sq]
    · ring
  have hd : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
      (-2 * Real.tanh r * (1 / Real.cosh r ^ 2)) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub ht using 1
    ring
  conv_lhs => rw [h]
  rw [hd.deriv, sechSq]

/-- Second derivative of `sech²(r)`: `(sech²)''(r) = 4 sech²(r) - 6 sech⁴(r)`. -/
theorem deriv2_sechSq (r : ℝ) :
    deriv (deriv sechSq) r = 4 * sechSq r - 6 * sechSq r ^ 2 := by
  have hfn : deriv sechSq = fun y ↦ -2 * Real.tanh y * sechSq y := funext deriv_sechSq
  have hsech : HasDerivAt sechSq (-2 * Real.tanh r * sechSq r) r := by
    rw [← deriv_sechSq r]
    exact (sechSq_contDiff.differentiable (by simp) r).hasDerivAt
  have hd : HasDerivAt (fun y ↦ -2 * Real.tanh y * sechSq y)
      (-2 * (1 / Real.cosh r ^ 2) * sechSq r +
        (-2 * Real.tanh r) * (-2 * Real.tanh r * sechSq r)) r :=
    ((Real.hasDerivAt_tanh r).const_mul (-2)).mul hsech
  rw [hfn, hd.deriv]
  have ht2 : Real.tanh r ^ 2 = 1 - sechSq r := by
    rw [sechSq_eq_one_sub_tanh_sq]; ring
  have hc : 1 / Real.cosh r ^ 2 = sechSq r := rfl
  rw [hc]
  calc -2 * sechSq r * sechSq r + -2 * Real.tanh r * (-2 * Real.tanh r * sechSq r)
      = -2 * sechSq r ^ 2 + 4 * Real.tanh r ^ 2 * sechSq r := by ring
    _ = -2 * sechSq r ^ 2 + 4 * (1 - sechSq r) * sechSq r := by rw [ht2]
    _ = 4 * sechSq r - 6 * sechSq r ^ 2 := by ring

/-- Third derivative of `sech²(r)`: `(sech²)'''(r) = (-8 + 24 sech²(r)) tanh(r) sech²(r)`. -/
theorem deriv3_sechSq (r : ℝ) :
    deriv (deriv (deriv sechSq)) r = (-8 + 24 * sechSq r) * Real.tanh r * sechSq r := by
  have hfn : deriv (deriv sechSq) = fun y ↦ 4 * sechSq y - 6 * sechSq y ^ 2 :=
    funext deriv2_sechSq
  have hsech : HasDerivAt sechSq (-2 * Real.tanh r * sechSq r) r := by
    rw [← deriv_sechSq r]
    exact (sechSq_contDiff.differentiable (by simp) r).hasDerivAt
  have hsq : HasDerivAt (fun y ↦ sechSq y ^ 2)
      (2 * sechSq r * (-2 * Real.tanh r * sechSq r)) r := by
    convert hsech.mul hsech using 1
    · ext y; simp [sq]
    · ring
  have hd : HasDerivAt (fun y ↦ 4 * sechSq y - 6 * sechSq y ^ 2)
      (4 * (-2 * Real.tanh r * sechSq r) -
        6 * (2 * sechSq r * (-2 * Real.tanh r * sechSq r))) r :=
    (hsech.const_mul 4).sub (hsq.const_mul 6)
  rw [hfn, hd.deriv]
  ring

/-- Exact solitary-wave solution of the BBM equation: `u(x, t) = sech²((x - (4/3) t) / 4)`. -/
@[expose] def bbmSoliton (p : ℝ × ℝ) : ℝ :=
  sechSq ((p.1 - (4 / 3 : ℝ) * p.2) / 4)

/-- `bbmSoliton` is a global smooth non-constant solution of the BBM equation. -/
theorem bbmSoliton_isBBMSolution : IsBBMSolution bbmSoliton := by
  let F : ℝ → ℝ := fun r ↦ sechSq ((1 / 4 : ℝ) * r)
  have hF : ContDiff ℝ (⊤ : ℕ∞ω) F := sechSq_contDiff.comp (contDiff_const.mul contDiff_id)
  have hEq : bbmSoliton = fun q ↦ F (q.1 - (4 / 3 : ℝ) * q.2) := by
    ext q; simp only [bbmSoliton, F]; ring_nf
  have hd1 : ∀ r, deriv F r = (1 / 4 : ℝ) * deriv sechSq ((1 / 4 : ℝ) * r) :=
    fun r ↦ deriv_comp_mul_left (sechSq_contDiff.differentiable (by simp)) (1 / 4 : ℝ) r
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv sechSq) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt sechSq_contDiff.contDiffAt
  have hd2 : ∀ r, deriv (deriv F) r = (1 / 16 : ℝ) * deriv (deriv sechSq) ((1 / 4 : ℝ) * r) := by
    intro r
    have hfn : deriv F = fun y ↦ (1 / 4 : ℝ) * deriv sechSq ((1 / 4 : ℝ) * y) := funext hd1
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd1.differentiable (by simp)) (1 / 4 : ℝ) r]
    ring
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv (deriv sechSq)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hcd1.contDiffAt
  have hd3 : ∀ r, deriv (deriv (deriv F)) r =
      (1 / 64 : ℝ) * deriv (deriv (deriv sechSq)) ((1 / 4 : ℝ) * r) := by
    intro r
    have hfn : deriv (deriv F) = fun y ↦ (1 / 16 : ℝ) * deriv (deriv sechSq) ((1 / 4 : ℝ) * y) :=
      funext hd2
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd2.differentiable (by simp)) (1 / 4 : ℝ) r]
    ring
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [hEq]
    exact (hF.of_le le_top).comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  · rw [bbmResidual, hEq,
      partialT_travelingWave (4 / 3 : ℝ) ((hF.of_le le_top).differentiable three_ne_zero _),
      partialX_travelingWave (4 / 3 : ℝ) ((hF.of_le le_top).differentiable three_ne_zero _),
      partialXXT_travelingWave (4 / 3 : ℝ) (hF.of_le le_top).contDiffAt]
    set r := p.1 - (4 / 3 : ℝ) * p.2
    rw [hd1 r, hd3 r, deriv_sechSq, deriv3_sechSq]
    dsimp [F]
    ring

/-- `bbmSoliton` is non-constant: its values at `(0, 0)` and `(4, 0)` differ. -/
theorem bbmSoliton_nonconst : bbmSoliton (0, 0) ≠ bbmSoliton (4, 0) := by
  simp only [bbmSoliton, sechSq, sub_zero, mul_zero, zero_div, Real.cosh_zero, one_pow, div_one]
  norm_num [div_self]
  have hgt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  constructor <;> linarith

/-- Exact solitary-wave solution of the KdV-type equation: `u(x, t) = 3 sech²((x - 2 t) / 2)`. -/
@[expose] def kdvTypeSoliton (p : ℝ × ℝ) : ℝ :=
  3 * sechSq ((p.1 - 2 * p.2) / 2)

/-- `kdvTypeSoliton` is a global smooth solution of the KdV-type equation. -/
theorem kdvTypeSoliton_isKdVTypeSolution : IsKdVTypeSolution kdvTypeSoliton := by
  let F : ℝ → ℝ := fun r ↦ 3 * sechSq ((1 / 2 : ℝ) * r)
  have hF : ContDiff ℝ (⊤ : ℕ∞ω) F :=
    contDiff_const.mul (sechSq_contDiff.comp (contDiff_const.mul contDiff_id))
  have hEq : kdvTypeSoliton = fun q ↦ F (q.1 - 2 * q.2) := by
    ext q; simp only [kdvTypeSoliton, F]; ring_nf
  have hd1 : ∀ r, deriv F r = (3 / 2 : ℝ) * deriv sechSq ((1 / 2 : ℝ) * r) := by
    intro r
    dsimp [F]
    rw [deriv_const_mul_field,
      deriv_comp_mul_left (sechSq_contDiff.differentiable (by simp)) (1 / 2 : ℝ) r]
    ring
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv sechSq) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt sechSq_contDiff.contDiffAt
  have hd2 : ∀ r, deriv (deriv F) r = (3 / 4 : ℝ) * deriv (deriv sechSq) ((1 / 2 : ℝ) * r) := by
    intro r
    have hfn : deriv F = fun y ↦ (3 / 2 : ℝ) * deriv sechSq ((1 / 2 : ℝ) * y) := funext hd1
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd1.differentiable (by simp)) (1 / 2 : ℝ) r]
    ring
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv (deriv sechSq)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hcd1.contDiffAt
  have hd3 : ∀ r, deriv (deriv (deriv F)) r =
      (3 / 8 : ℝ) * deriv (deriv (deriv sechSq)) ((1 / 2 : ℝ) * r) := by
    intro r
    have hfn : deriv (deriv F) = fun y ↦ (3 / 4 : ℝ) * deriv (deriv sechSq) ((1 / 2 : ℝ) * y) :=
      funext hd2
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd2.differentiable (by simp)) (1 / 2 : ℝ) r]
    ring
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [hEq]
    exact (hF.of_le le_top).comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  · rw [kdvTypeResidual, hEq,
      partialT_travelingWave 2 ((hF.of_le le_top).differentiable three_ne_zero _),
      partialX_travelingWave 2 ((hF.of_le le_top).differentiable three_ne_zero _),
      partialXXX_travelingWave 2 (hF.of_le le_top).contDiffAt]
    set r := p.1 - 2 * p.2
    rw [hd1 r, hd3 r, deriv_sechSq, deriv3_sechSq]
    dsimp [F]
    ring

/-! ### Point vector fields, Lie characteristic, and jet prolongations -/

/-- Infinitesimal generator `X = ξ(x,t,u) ∂_x + η(x,t,u) ∂_t + φ(x,t,u) ∂_u` on `ℝ × ℝ × ℝ`. -/
structure PointVectorField where
  /-- Spatial component `ξ(x, t, u)`. -/
  ξ : ℝ × ℝ × ℝ → ℝ
  /-- Temporal component `η(x, t, u)`. -/
  η : ℝ × ℝ × ℝ → ℝ
  /-- Dependent-variable component `φ(x, t, u)`. -/
  φ : ℝ × ℝ × ℝ → ℝ

/-- Lie characteristic `Q = φ - ξ u_x - η u_t` evaluated along `u` at `p = (x, t)`. -/
@[expose] def lieChar (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  X.φ (p.1, p.2, u p) - X.ξ (p.1, p.2, u p) * partialX u p -
    X.η (p.1, p.2, u p) * partialT u p

/-- Invariant surface condition (eq. 4.4): `η u_t + ξ u_x - φ = 0` on `Ω`. -/
@[expose] def SatisfiesInvariantSurfaceOn (X : PointVectorField) (u : ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, X.η (p.1, p.2, u p) * partialT u p + X.ξ (p.1, p.2, u p) * partialX u p -
    X.φ (p.1, p.2, u p) = 0

/-- First-order spatial prolongation coefficient `φ^x = D_x φ - (D_x ξ) u_x - (D_x η) u_t`. -/
@[expose] def prolongX (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (fun q ↦ X.φ (q.1, q.2, u q)) p -
    partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
    partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p

/-- First-order temporal prolongation coefficient `φ^t = D_t φ - (D_t ξ) u_x - (D_t η) u_t`. -/
@[expose] def prolongT (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT (fun q ↦ X.φ (q.1, q.2, u q)) p -
    partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p -
    partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p

/-- Second-order spatial prolongation coefficient
`φ^{xx} = D_x(φ^x) - (D_x ξ) u_{xx} - (D_x η) u_{xt}`. -/
@[expose] def prolongXX (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (prolongX X u) p -
    partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXX u p -
    partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialXT u p

/-- Third-order spatial prolongation coefficient
`φ^{xxx} = D_x(φ^{xx}) - (D_x ξ) u_{xxx} - (D_x η) u_{xxt}`. -/
@[expose] def prolongXXX (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (prolongXX X u) p -
    partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXXX u p -
    partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialXXT u p

/-- Mixed third-order prolongation coefficient
`φ^{xxt} = D_t(φ^{xx}) - (D_t ξ) u_{xxx} - (D_t η) u_{xxt}`. -/
@[expose] def prolongXXT (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT (prolongXX X u) p -
    partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialXXX u p -
    partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialXXT u p

/-- Third-order prolongation of `X` applied to the BBM equation:
`φ^t + φ^x + φ u_x + u φ^x - φ^{xxt}`. -/
@[expose] def prolongBBM (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  prolongT X u p + prolongX X u p + X.φ (p.1, p.2, u p) * partialX u p +
    u p * prolongX X u p - prolongXXT X u p

/-- Third-order prolongation of `X` applied to the KdV-type equation:
`φ^t + φ^x + φ u_x + u φ^x + φ^{xxx}`. -/
@[expose] def prolongKdVType (X : PointVectorField) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  prolongT X u p + prolongX X u p + X.φ (p.1, p.2, u p) * partialX u p +
    u p * prolongX X u p + prolongXXX X u p

/-- Olver's Lie-characteristic identity for `φ^x`:
`φ^x = D_x Q + ξ u_{xx} + η u_{xt}`. -/
theorem prolongX_eq_lieChar {X : PointVectorField} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hξ : ContDiffAt ℝ 1 X.ξ (p.1, p.2, u p))
    (hη : ContDiffAt ℝ 1 X.η (p.1, p.2, u p))
    (hφ : ContDiffAt ℝ 1 X.φ (p.1, p.2, u p))
    (hu : ContDiffAt ℝ 2 u p) :
    prolongX X u p = partialX (lieChar X u) p +
      X.ξ (p.1, p.2, u p) * partialXX u p + X.η (p.1, p.2, u p) * partialXT u p := by
  have hlift : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2, u q)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hu)
  have hdφ : DifferentiableAt ℝ (fun x ↦ X.φ (x, p.2, u (x, p.2))) p.1 :=
    differentiableAt_fst_slice ((hφ.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdξ : DifferentiableAt ℝ (fun x ↦ X.ξ (x, p.2, u (x, p.2))) p.1 :=
    differentiableAt_fst_slice ((hξ.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdη : DifferentiableAt ℝ (fun x ↦ X.η (x, p.2, u (x, p.2))) p.1 :=
    differentiableAt_fst_slice ((hη.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdux : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2)) p.1 :=
    differentiableAt_fst_slice ((partialX_contDiffAt hu).differentiableAt one_ne_zero)
  have hdut : DifferentiableAt ℝ (fun x ↦ partialT u (x, p.2)) p.1 :=
    differentiableAt_fst_slice ((partialT_contDiffAt hu).differentiableAt one_ne_zero)
  have hQ : partialX (lieChar X u) p =
      partialX (fun q ↦ X.φ (q.1, q.2, u q)) p -
      (partialX (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p +
        X.ξ (p.1, p.2, u p) * partialXX u p) -
      (partialX (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p +
        X.η (p.1, p.2, u p) * partialX (partialT u) p) := by
    change partialX (fun q ↦ X.φ (q.1, q.2, u q) -
      X.ξ (q.1, q.2, u q) * partialX u q - X.η (q.1, q.2, u q) * partialT u q) p = _
    rw [partialX_sub (hdφ.sub (hdξ.mul hdux)) (hdη.mul hdut),
      partialX_sub hdφ (hdξ.mul hdux), partialX_mul hdξ hdux, partialX_mul hdη hdut,
      partialXX_apply]
  rw [hQ, ← partialXT_eq_partialX_partialT hu, prolongX]
  ring

/-- Olver's Lie-characteristic identity for `φ^t`:
`φ^t = D_t Q + ξ u_{xt} + η u_{tt}`. -/
theorem prolongT_eq_lieChar {X : PointVectorField} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hξ : ContDiffAt ℝ 1 X.ξ (p.1, p.2, u p))
    (hη : ContDiffAt ℝ 1 X.η (p.1, p.2, u p))
    (hφ : ContDiffAt ℝ 1 X.φ (p.1, p.2, u p))
    (hu : ContDiffAt ℝ 2 u p) :
    prolongT X u p = partialT (lieChar X u) p +
      X.ξ (p.1, p.2, u p) * partialXT u p + X.η (p.1, p.2, u p) * partialTT u p := by
  have hlift : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2, u q)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hu)
  have hdφ : DifferentiableAt ℝ (fun t ↦ X.φ (p.1, t, u (p.1, t))) p.2 :=
    differentiableAt_snd_slice ((hφ.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdξ : DifferentiableAt ℝ (fun t ↦ X.ξ (p.1, t, u (p.1, t))) p.2 :=
    differentiableAt_snd_slice ((hξ.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdη : DifferentiableAt ℝ (fun t ↦ X.η (p.1, t, u (p.1, t))) p.2 :=
    differentiableAt_snd_slice ((hη.comp p (hlift.of_le one_le_two)).differentiableAt one_ne_zero)
  have hdux : DifferentiableAt ℝ (fun t ↦ partialX u (p.1, t)) p.2 :=
    differentiableAt_snd_slice ((partialX_contDiffAt hu).differentiableAt one_ne_zero)
  have hdut : DifferentiableAt ℝ (fun t ↦ partialT u (p.1, t)) p.2 :=
    differentiableAt_snd_slice ((partialT_contDiffAt hu).differentiableAt one_ne_zero)
  have hQ : partialT (lieChar X u) p =
      partialT (fun q ↦ X.φ (q.1, q.2, u q)) p -
      (partialT (fun q ↦ X.ξ (q.1, q.2, u q)) p * partialX u p +
        X.ξ (p.1, p.2, u p) * partialXT u p) -
      (partialT (fun q ↦ X.η (q.1, q.2, u q)) p * partialT u p +
        X.η (p.1, p.2, u p) * partialTT u p) := by
    change partialT (fun q ↦ X.φ (q.1, q.2, u q) -
      X.ξ (q.1, q.2, u q) * partialX u q - X.η (q.1, q.2, u q) * partialT u q) p = _
    rw [partialT_sub (hdφ.sub (hdξ.mul hdux)) (hdη.mul hdut),
      partialT_sub hdφ (hdξ.mul hdux), partialT_mul hdξ hdux, partialT_mul hdη hdut,
      partialXT_apply, partialTT_apply]
  rw [hQ, prolongT]
  ring

end Papers.arxiv_1007_1212
end
end
