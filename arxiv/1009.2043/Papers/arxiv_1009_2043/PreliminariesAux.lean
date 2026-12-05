module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aaron Bailey, "Sampling and
   Recovery of Multidimensional Bandlimited Functions via Frames", arXiv:1009.2043,
   https://arxiv.org/abs/1009.2043. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BeurlingFrame.Basic
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Fourier.ExponentialBasis.DomainLimit
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Preliminaries Auxiliary: Fourier Normalization, `PW_E`, and Sinc/Cube Setup

Foundational Fourier analysis, Paley–Wiener Hilbert space definitions, symmetric frequency cubes,
multidimensional sinc Fourier transform, and the `L²(E) ≃ PW_E` restriction isomorphism
supporting `Papers.«arxiv-1009.2043».Preliminaries`, formalizing the first part of Section 2
(`\label{S:1}`) of Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited
Functions via Frames*, `arXiv:1009.2043`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1009.2043».baileyFourier`, `Papers.«arxiv-1009.2043».baileyFourierInv`,
  `Papers.«arxiv-1009.2043».baileyFourierEquiv`: unnormalized angular Fourier transform and its
  inverse on $L^2(\mathbb{R}^d)$, with Plancherel scaling $(2\pi)^d$ (`norm_baileyFourierEquiv`,
  `inner_baileyFourierEquiv`) and $L^1 \cap L^2$ integral formulas
  (`coeFn_baileyFourierEquiv_toLp`, `coeFn_baileyFourierEquiv_symm_toLp`).
* `Papers.«arxiv-1009.2043».IsPaleyWienerOnLp`, `Papers.«arxiv-1009.2043».pwSubspaceLp`,
  `Papers.«arxiv-1009.2043».IsPaleyWienerOn`, `Papers.«arxiv-1009.2043».PaleyWienerSpace`:
  Paley–Wiener spaces $PW_E$, complete Hilbert space structure, continuous representatives
  `PaleyWienerSpace.eval`, Cauchy–Schwarz uniform bound (`PaleyWienerSpace.norm_eval_le`), uniform
  convergence from $L^2$ convergence (`PaleyWienerSpace.tendstoUniformly_of_tendsto`), `RKHS`
  instance for finite-measure $E$, and entire holomorphic extensions on $\mathbb{C}^d$ for bounded
  $E$ (`PaleyWienerSpace.exists_entire_extension`).
* `Papers.«arxiv-1009.2043».baileySINC`, `Papers.«arxiv-1009.2043».piCube`,
  `Papers.«arxiv-1009.2043».baileyFourier_indicator_piCube_exp`,
  `Papers.«arxiv-1009.2043».baileyFourierRestrictEquiv`,
  `Papers.«arxiv-1009.2043».baileyFourierRestrictIso`,
  `Papers.«arxiv-1009.2043».expRestrictLp`: multidimensional sinc kernel, frequency cube
  $[-\pi, \pi]^d$, exact sinc Fourier integral, and $L^2(E) \simeq PW_E$ isomorphism.

## Source correspondence

From `main.tex`, Section 2 (`\label{S:1}`):

* Fourier transform & inverse normalization (lines 143–151): `baileyFourier`,
  `baileyFourierInv`, `baileyFourierEquiv`.
* Definition of $PW_E$ and basic properties (lines 152–169): `IsPaleyWienerOnLp`,
  `pwSubspaceLp`, `IsPaleyWienerOn`, `PaleyWienerSpace`, `PaleyWienerSpace.eval`,
  `PaleyWienerSpace.norm_eval_le`, `PaleyWienerSpace.tendstoUniformly_of_tendsto`,
  `PaleyWienerSpace.exists_entire_extension`.
* Symmetric frequency cube, sinc integral, and $L^2(E) \simeq PW_E$ (lines 170–179, 204–208):
  `baileySINC`, `piCube`, `baileyFourier_indicator_piCube_exp`, `baileyFourierRestrictEquiv`,
  `baileyFourierRestrictIso`, `expRestrictLp`.

## Formalization Notes

None in this module (see `Papers/arxiv-1009.2043/README.md` for Section 2, `main.tex:218`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform InnerProductSpace
  Pointwise RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Fourier Transform Normalization on `ℝ^d` -/

section FourierNormalization

variable {d : ℕ}

/-- Unnormalized angular Fourier integral `t ↦ ∫ ξ, exp (-i ⟪t, ξ⟫) * f ξ` on
`EuclideanSpace ℝ (Fin d)`. -/
def baileyFourier (f : EuclideanSpace ℝ (Fin d) → ℂ) (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) * f ξ

/-- Definitional equation for `baileyFourier`. -/
theorem baileyFourier_def (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    baileyFourier f t =
      ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) * f ξ :=
  rfl

/-- Evaluation formula for `baileyFourier`. -/
@[simp, grind =]
theorem baileyFourier_apply (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    baileyFourier f t =
      ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) * f ξ :=
  rfl

/-- Unnormalized angular inverse Fourier integral `x ↦ (2π)^{-d} ∫ ξ, exp (i ⟪x, ξ⟫) * f ξ` on
`EuclideanSpace ℝ (Fin d)`. -/
def baileyFourierInv (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
    ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ

/-- Definitional equation for `baileyFourierInv`. -/
theorem baileyFourierInv_def (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    baileyFourierInv f x =
      ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
        ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ :=
  rfl

/-- Evaluation formula for `baileyFourierInv`. -/
@[simp, grind =]
theorem baileyFourierInv_apply (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    baileyFourierInv f x =
      ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
        ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ :=
  rfl

/-- Rescaling identity relating `baileyFourier` to `MeasureTheory.bochnerFourier`:
`baileyFourier f t = (2π)^{d/2} • bochnerFourier f t`. -/
theorem baileyFourier_eq_smul_bochnerFourier (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    baileyFourier f t = ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • bochnerFourier f t := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [baileyFourier_apply, bochnerFourier_apply, hfin, smul_smul, ← Real.rpow_add hpi]
  have hexp : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_comm t ξ, smul_eq_mul, neg_mul]

/-- Rescaling identity relating `baileyFourierInv` to `MeasureTheory.bochnerFourierInv`:
`baileyFourierInv f x = (2π)^{-d/2} • bochnerFourierInv f x`. -/
theorem baileyFourierInv_eq_smul_bochnerFourierInv (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    baileyFourierInv f x = ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) • bochnerFourierInv f x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [baileyFourierInv_apply, bochnerFourierInv_apply, hfin, smul_smul, ← Real.rpow_add hpi]
  have hexp : -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) := by ring
  rw [hexp]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_comm x ξ, smul_eq_mul]

/-- Pointwise bound `‖baileyFourier f t‖ ≤ ∫ ξ, ‖f ξ‖`. -/
theorem norm_baileyFourier_le (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖baileyFourier f t‖ ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖f ξ‖ := by
  rw [baileyFourier_apply]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  have hnorm : ‖Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := by
    rw [show -((⟪t, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  dsimp only
  rw [norm_mul, hnorm, one_mul]

/-- Continuity of `baileyFourier f` when `f` is integrable on `ℝ^d`. -/
theorem continuous_baileyFourier {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) : Continuous (baileyFourier f) := by
  let c : ℝ := (2 * Real.pi) ^
    (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 + (d : ℝ) / 2)
  have heq : baileyFourier f = fun t : EuclideanSpace ℝ (Fin d) ↦
      c • 𝓕 f (((2 * Real.pi)⁻¹ : ℝ) • t) := by
    ext t
    rw [baileyFourier_eq_smul_bochnerFourier, bochnerFourier_eq_smul_fourier, smul_smul,
      ← Real.rpow_add (by positivity)]
    congr 2
    ring
  rw [heq]
  exact ((hf.continuous_fourier).comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).const_smul c

/-- Continuity of `baileyFourierInv f` when `f` is integrable on `ℝ^d`. -/
theorem continuous_baileyFourierInv {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) : Continuous (baileyFourierInv f) := by
  have heq : baileyFourierInv f = fun x : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) • baileyFourier f (-x) := by
    ext x
    rw [baileyFourierInv_apply, baileyFourier_apply]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [inner_neg_left]
  rw [heq]
  exact ((continuous_baileyFourier hf).comp continuous_neg).const_smul
    ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ)

/-- The `L²(ℝ^d)` topological linear isomorphism extending `baileyFourier`. -/
def baileyFourierEquiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let c : ℂ := ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
  let hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ).toContinuousLinearEquiv.trans
    { toFun := fun g ↦ c • g
      invFun := fun g ↦ c⁻¹ • g
      left_inv := fun g ↦ by simp [smul_smul, inv_mul_cancel₀ hc]
      right_inv := fun g ↦ by simp [smul_smul, mul_inv_cancel₀ hc]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }

/-- Evaluation formula for `baileyFourierEquiv`. -/
theorem baileyFourierEquiv_apply (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    baileyFourierEquiv d f =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
        Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ f :=
  rfl

/-- Inverse formula for `baileyFourierEquiv`. -/
theorem baileyFourierEquiv_symm_apply (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (baileyFourierEquiv d).symm f =
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹) • f) :=
  rfl

/-- Alternative inverse formula pulling the scalar factor outside. -/
theorem baileyFourierEquiv_symm_apply' (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (baileyFourierEquiv d).symm f =
      ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ).symm f := by
  rw [baileyFourierEquiv_symm_apply, map_smul]

/-- Plancherel norm scaling `‖baileyFourierEquiv d f‖ = (2π)^{d/2} * ‖f‖`. -/
theorem norm_baileyFourierEquiv (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖baileyFourierEquiv d f‖ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖f‖ := by
  rw [baileyFourierEquiv_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Lp.norm_bochnerPlancherelEquiv]

/-- Inverse Plancherel norm scaling `‖(baileyFourierEquiv d).symm f‖ = (2π)^{-d/2} * ‖f‖`. -/
theorem norm_baileyFourierEquiv_symm (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖(baileyFourierEquiv d).symm f‖ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖f‖ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [baileyFourierEquiv_symm_apply', norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map,
    ← Real.rpow_neg hpi.le]
  congr 2
  ring

/-- Parseval inner-product scaling `⟪baileyFourierEquiv d f, baileyFourierEquiv d g⟫_ℂ =
(2π)^d * ⟪f, g⟫_ℂ`. -/
theorem inner_baileyFourierEquiv (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪baileyFourierEquiv d f, baileyFourierEquiv d g⟫_ℂ =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [baileyFourierEquiv_apply, baileyFourierEquiv_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Lp.inner_bochnerPlancherelEquiv, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hpi]
  have hexp : (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-- Inverse Parseval inner-product scaling `⟪(baileyFourierEquiv d).symm f,
(baileyFourierEquiv d).symm g⟫_ℂ = ((2π)^d)⁻¹ * ⟪f, g⟫_ℂ`. -/
theorem inner_baileyFourierEquiv_symm (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪(baileyFourierEquiv d).symm f, (baileyFourierEquiv d).symm g⟫_ℂ =
      ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) * ⟪f, g⟫_ℂ := by
  have h := inner_baileyFourierEquiv ((baileyFourierEquiv d).symm f) ((baileyFourierEquiv d).symm g)
  rw [(baileyFourierEquiv d).apply_symm_apply, (baileyFourierEquiv d).apply_symm_apply] at h
  have hne : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr h.symm

/-- Almost-everywhere agreement of `baileyFourierEquiv` with `baileyFourier` on `L¹ ∩ L²`. -/
theorem coeFn_baileyFourierEquiv_toLp {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑(baileyFourierEquiv d (hf₂.toLp f)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      baileyFourier f := by
  have hcoe := Lp.coeFn_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ (hf₂.toLp f))
  have hboch := hf.coeFn_bochnerPlancherelEquiv_toLp hf₂
  filter_upwards [hcoe, hboch] with t ht1 ht2
  rw [baileyFourierEquiv_apply, ht1, Pi.smul_apply, ht2, baileyFourier_eq_smul_bochnerFourier,
    Complex.coe_smul]

/-- Almost-everywhere agreement of `(baileyFourierEquiv d).symm` with `baileyFourierInv` on
`L¹ ∩ L²`. -/
theorem coeFn_baileyFourierEquiv_symm_toLp {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑((baileyFourierEquiv d).symm (hf₂.toLp f)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      baileyFourierInv f := by
  have hcoe := Lp.coeFn_smul ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)⁻¹)
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) ℂ).symm (hf₂.toLp f))
  have hboch := hf.coeFn_bochnerPlancherelEquiv_symm_toLp hf₂
  filter_upwards [hcoe, hboch] with x hx1 hx2
  rw [baileyFourierEquiv_symm_apply', hx1, Pi.smul_apply, hx2,
    baileyFourierInv_eq_smul_bochnerFourierInv]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Complex.ofReal_inv, ← Real.rpow_neg hpi.le, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
  rfl

end FourierNormalization

/-! ### 2. Paley–Wiener Spaces `PW_E` and Reproducing Kernel Hilbert Space Structure -/

section PaleyWienerDef

variable {d : ℕ}

/-- An `L²(ℝ^d)` element `f` lies in `PW_E` if `(baileyFourierEquiv d).symm f` vanishes almost
everywhere outside `E`. -/
def IsPaleyWienerOnLp (E : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ E →
    (((baileyFourierEquiv d).symm f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0

/-- Definitional equation for `IsPaleyWienerOnLp`. -/
theorem isPaleyWienerOnLp_def (E : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsPaleyWienerOnLp E f =
      (∀ᵐ ξ ∂volume, ξ ∉ E →
        (((baileyFourierEquiv d).symm f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :=
  rfl

/-- Characterization of `IsPaleyWienerOnLp`. -/
@[simp, grind =]
theorem isPaleyWienerOnLp_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    IsPaleyWienerOnLp E f ↔
      ∀ᵐ ξ ∂volume, ξ ∉ E →
        (((baileyFourierEquiv d).symm f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
  Iff.rfl

/-- Function predicate `f ∈ PW_E` for `f : ℝ^d → ℂ`. -/
def IsPaleyWienerOn (E : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ hf : MemLp f 2 volume, IsPaleyWienerOnLp E (hf.toLp f)

/-- Definitional equation for `IsPaleyWienerOn`. -/
theorem isPaleyWienerOn_def (E : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsPaleyWienerOn E f = (∃ hf : MemLp f 2 volume, IsPaleyWienerOnLp E (hf.toLp f)) :=
  rfl

/-- Characterization of `IsPaleyWienerOn`. -/
@[simp, grind =]
theorem isPaleyWienerOn_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsPaleyWienerOn E f ↔ ∃ hf : MemLp f 2 volume, IsPaleyWienerOnLp E (hf.toLp f) :=
  Iff.rfl

theorem isPaleyWienerOnLp_zero (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsPaleyWienerOnLp E (0 : Lp ℂ 2 volume) := by
  rw [isPaleyWienerOnLp_iff, map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ _
  exact hξ

theorem IsPaleyWienerOnLp.add {E : Set (EuclideanSpace ℝ (Fin d))} {f g : Lp ℂ 2 volume}
    (hf : IsPaleyWienerOnLp E f) (hg : IsPaleyWienerOnLp E g) :
    IsPaleyWienerOnLp E (f + g) := by
  rw [isPaleyWienerOnLp_iff, map_add]
  filter_upwards [hf, hg, Lp.coeFn_add ((baileyFourierEquiv d).symm f)
    ((baileyFourierEquiv d).symm g)] with ξ hξf hξg hadd hnot
  rw [hadd, Pi.add_apply, hξf hnot, hξg hnot, add_zero]

theorem IsPaleyWienerOnLp.smul {E : Set (EuclideanSpace ℝ (Fin d))} (c : ℂ)
    {f : Lp ℂ 2 volume} (hf : IsPaleyWienerOnLp E f) : IsPaleyWienerOnLp E (c • f) := by
  rw [isPaleyWienerOnLp_iff, map_smul]
  filter_upwards [hf, Lp.coeFn_smul c ((baileyFourierEquiv d).symm f)] with ξ hξf hsm hnot
  rw [hsm, Pi.smul_apply, hξf hnot, smul_zero]

theorem IsPaleyWienerOnLp.mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : E₁ ⊆ E₂)
    {f : Lp ℂ 2 volume} (hf : IsPaleyWienerOnLp E₁ f) : IsPaleyWienerOnLp E₂ f := by
  filter_upwards [hf] with ξ hξ hnot
  exact hξ fun hmem ↦ hnot (hsub hmem)

/-- The closed `ℂ`-linear subspace `PW_E ⊆ L²(ℝ^d)`. -/
def pwSubspaceLp (E : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  carrier := {f | IsPaleyWienerOnLp E f}
  zero_mem' := isPaleyWienerOnLp_zero E
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_pwSubspaceLp {E : Set (EuclideanSpace ℝ (Fin d))} {f : Lp ℂ 2 volume} :
    f ∈ pwSubspaceLp E ↔ IsPaleyWienerOnLp E f :=
  Iff.rfl

/-- `pwSubspaceLp E` is closed in `L²(ℝ^d)`. -/
theorem isClosed_pwSubspaceLp (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (pwSubspaceLp E : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hlim' : Tendsto (fun n ↦ (baileyFourierEquiv d).symm (u n)) atTop
      (𝓝 ((baileyFourierEquiv d).symm f)) :=
    ((baileyFourierEquiv d).symm.continuous.tendsto f).comp hlim
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim').exists_seq_tendsto_ae
  have hzero : ∀ᵐ ξ ∂volume, ∀ n : ℕ, ξ ∉ E →
      (((baileyFourierEquiv d).symm (u (φ n)) : Lp ℂ 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
    ae_all_iff.mpr fun n ↦ hu (φ n)
  rw [SetLike.mem_coe, mem_pwSubspaceLp, isPaleyWienerOnLp_iff]
  filter_upwards [hφ, hzero] with ξ hξ hξn hnot
  have hlim0 : Tendsto (fun n ↦ (((baileyFourierEquiv d).symm (u (φ n)) : Lp ℂ 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℂ) ξ) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr fun n ↦ (hξn n hnot).symm
  exact tendsto_nhds_unique hξ hlim0

/-- The Paley–Wiener Hilbert space `PW_E` associated to a frequency set `E ⊆ ℝ^d`. -/
@[ext]
structure PaleyWienerSpace {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Underlying `L²(ℝ^d)` element. -/
  toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Vanishing of the inverse Fourier transform a.e. outside `E`. -/
  isPaleyWiener : IsPaleyWienerOnLp E toLp

namespace PaleyWienerSpace

variable {E : Set (EuclideanSpace ℝ (Fin d))}

theorem toLp_injective : Function.Injective (toLp : PaleyWienerSpace E → Lp ℂ 2 volume) := by
  intro f g h
  ext1
  exact h

instance : Zero (PaleyWienerSpace E) := ⟨⟨0, isPaleyWienerOnLp_zero E⟩⟩
instance : Add (PaleyWienerSpace E) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, f.isPaleyWiener.add g.isPaleyWiener⟩⟩
instance : Neg (PaleyWienerSpace E) :=
  ⟨fun f ↦ ⟨-f.toLp, by simpa only [neg_one_smul] using f.isPaleyWiener.smul (-1)⟩⟩
instance : Sub (PaleyWienerSpace E) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      f.isPaleyWiener.add (g.isPaleyWiener.smul (-1))⟩⟩
instance : SMul ℕ (PaleyWienerSpace E) :=
  ⟨fun n f ↦ ⟨n • f.toLp, by
    simpa only [Nat.cast_smul_eq_nsmul ℂ] using f.isPaleyWiener.smul (n : ℂ)⟩⟩
instance : SMul ℤ (PaleyWienerSpace E) :=
  ⟨fun n f ↦ ⟨n • f.toLp, by
    simpa only [Int.cast_smul_eq_zsmul ℂ] using f.isPaleyWiener.smul (n : ℂ)⟩⟩
instance : SMul ℂ (PaleyWienerSpace E) :=
  ⟨fun c f ↦ ⟨c • f.toLp, f.isPaleyWiener.smul c⟩⟩
instance : Inner ℂ (PaleyWienerSpace E) := ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℂ⟩
instance : Norm (PaleyWienerSpace E) := ⟨fun f ↦ ‖f.toLp‖⟩
instance : Dist (PaleyWienerSpace E) := ⟨fun f g ↦ dist f.toLp g.toLp⟩
instance : EDist (PaleyWienerSpace E) := ⟨fun f g ↦ edist f.toLp g.toLp⟩

instance : NormedAddCommGroup (PaleyWienerSpace E) where
  add_assoc f g h := toLp_injective (add_assoc f.toLp g.toLp h.toLp)
  zero_add f := toLp_injective (zero_add f.toLp)
  add_zero f := toLp_injective (add_zero f.toLp)
  neg_add_cancel f := toLp_injective (neg_add_cancel f.toLp)
  add_comm f g := toLp_injective (add_comm f.toLp g.toLp)
  nsmul := (· • ·)
  nsmul_zero f := toLp_injective (zero_nsmul f.toLp)
  nsmul_succ n f := toLp_injective (succ_nsmul f.toLp n)
  zsmul := (· • ·)
  zsmul_zero' f := toLp_injective (zero_zsmul f.toLp)
  zsmul_succ' n f := toLp_injective (SubNegMonoid.zsmul_succ' n f.toLp)
  zsmul_neg' n f := toLp_injective (SubNegMonoid.zsmul_neg' n f.toLp)
  sub_eq_add_neg f g := toLp_injective (sub_eq_add_neg f.toLp g.toLp)
  dist_self f := dist_self f.toLp
  dist_comm f g := dist_comm f.toLp g.toLp
  dist_triangle f g h := dist_triangle f.toLp g.toLp h.toLp
  edist_dist f g := edist_dist f.toLp g.toLp
  eq_of_dist_eq_zero h := toLp_injective (eq_of_dist_eq_zero h)
  dist_eq f g := NormedAddCommGroup.dist_eq f.toLp g.toLp

instance : InnerProductSpace ℂ (PaleyWienerSpace E) where
  smul_zero c := toLp_injective (smul_zero c)
  smul_add c f g := toLp_injective (smul_add c f.toLp g.toLp)
  add_smul c₁ c₂ f := toLp_injective (add_smul c₁ c₂ f.toLp)
  zero_smul f := toLp_injective (zero_smul ℂ f.toLp)
  mul_smul c₁ c₂ f := toLp_injective (mul_smul c₁ c₂ f.toLp)
  one_smul f := toLp_injective (one_smul ℂ f.toLp)
  norm_smul_le c f := norm_smul_le c f.toLp
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) f.toLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toLp g.toLp
  add_left f g h := inner_add_left (𝕜 := ℂ) f.toLp g.toLp h.toLp
  smul_left f g c := inner_smul_left (𝕜 := ℂ) f.toLp g.toLp c

@[simp, grind =]
theorem toLp_zero : (0 : PaleyWienerSpace E).toLp = 0 := rfl

@[simp, grind =]
theorem toLp_add (f g : PaleyWienerSpace E) : (f + g).toLp = f.toLp + g.toLp := rfl

@[simp, grind =]
theorem toLp_sub (f g : PaleyWienerSpace E) : (f - g).toLp = f.toLp - g.toLp := rfl

@[simp, grind =]
theorem toLp_neg (f : PaleyWienerSpace E) : (-f).toLp = -f.toLp := rfl

@[simp, grind =]
theorem toLp_smul (c : ℂ) (f : PaleyWienerSpace E) : (c • f).toLp = c • f.toLp := rfl

@[simp, grind =]
theorem norm_toLp (f : PaleyWienerSpace E) : ‖f.toLp‖ = ‖f‖ := rfl

@[simp, grind =]
theorem inner_toLp (f g : PaleyWienerSpace E) : ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Isometric embedding of `PaleyWienerSpace E` into `L²(ℝ^d)`. -/
def toLpLI (E : Set (EuclideanSpace ℝ (Fin d))) :
    PaleyWienerSpace E →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem toLpLI_apply (E : Set (EuclideanSpace ℝ (Fin d))) (f : PaleyWienerSpace E) :
    toLpLI E f = f.toLp :=
  rfl

/-- `PaleyWienerSpace E` is a complete Hilbert space. -/
instance : CompleteSpace (PaleyWienerSpace E) := by
  have hrange : Set.range (toLpLI E) =
      (pwSubspaceLp E : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
    ext g
    exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ f.isPaleyWiener, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
  have hcomplete : IsComplete (Set.range (toLpLI E)) := by
    rw [hrange]
    exact (isClosed_pwSubspaceLp E).isComplete
  exact completeSpace_iff_isComplete_range (toLpLI E).isometry.isUniformInducing |>.mpr hcomplete

/-- Any `L²` function whose inverse Fourier transform vanishes a.e. outside a finite-measure
set `E` has an `L¹` inverse Fourier transform. -/
theorem integrable_symm_toLp (hE : volume E ≠ ⊤) (f : PaleyWienerSpace E) :
    Integrable
      (((baileyFourierEquiv d).symm f.toLp : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ)
      volume := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := toMeasurable volume E
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable volume E
  have hS_fin : volume S < ⊤ := by
    rw [measure_toMeasurable]
    exact lt_top_iff_ne_top.mpr hE
  have _ : Fact (volume S < ⊤) := ⟨hS_fin⟩
  let g : EuclideanSpace ℝ (Fin d) → ℂ := ((baileyFourierEquiv d).symm f.toLp : _)
  have hg_on : IntegrableOn g S volume :=
    ((Lp.memLp ((baileyFourierEquiv d).symm f.toLp)).restrict S).integrable one_le_two
  refine (hg_on.integrable_indicator hS_meas).congr ?_
  filter_upwards [f.isPaleyWiener] with ξ hξ
  by_cases hmem : ξ ∈ S
  · exact Set.indicator_of_mem hmem g
  · rw [Set.indicator_of_notMem hmem]
    exact (hξ fun hE_mem ↦ hmem (subset_toMeasurable volume E hE_mem)).symm

/-- Canonical continuous representative `f ↦ baileyFourier ((baileyFourierEquiv d).symm f.toLp)`
of `f : PaleyWienerSpace E`. -/
def eval (f : PaleyWienerSpace E) (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  baileyFourier (((baileyFourierEquiv d).symm f.toLp : Lp ℂ 2 volume) : _) t

theorem eval_def (f : PaleyWienerSpace E) (t : EuclideanSpace ℝ (Fin d)) :
    f.eval t = baileyFourier (((baileyFourierEquiv d).symm f.toLp : Lp ℂ 2 volume) : _) t :=
  rfl

/-- Almost-everywhere agreement of `f.toLp` with the continuous representative `f.eval`. -/
theorem coeFn_toLp_ae_eq_eval (hE : volume E ≠ ⊤) (f : PaleyWienerSpace E) :
    (⇑f.toLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] f.eval := by
  let gLp := (baileyFourierEquiv d).symm f.toLp
  have hg_int := integrable_symm_toLp hE f
  have hg_mem := Lp.memLp gLp
  have h1 := coeFn_baileyFourierEquiv_toLp hg_int hg_mem
  have h2 : baileyFourierEquiv d (hg_mem.toLp (gLp : _)) = f.toLp := by
    rw [Lp.toLp_coeFn gLp hg_mem, (baileyFourierEquiv d).apply_symm_apply]
  rw [h2] at h1
  exact h1

/-- Continuity of `f.eval` on `ℝ^d` whenever `volume E ≠ ⊤`. -/
theorem continuous_eval (hE : volume E ≠ ⊤) (f : PaleyWienerSpace E) :
    Continuous f.eval :=
  continuous_baileyFourier (integrable_symm_toLp hE f)

private lemma norm_exp_neg_inner_I (t ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := by
  rw [show -((⟪t, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_neg_mul_symm (hE : volume E ≠ ⊤) (f : PaleyWienerSpace E)
    (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((baileyFourierEquiv d).symm f.toLp : _) ξ) volume := by
  refine (integrable_symm_toLp hE f).norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable _)
  · rw [norm_mul, norm_exp_neg_inner_I, one_mul]

/-- Cauchy–Schwarz pointwise supremum bound `‖f.eval t‖ ≤ √(volume.real E / (2π)^d) * ‖f‖`. -/
theorem norm_eval_le (hE : volume E ≠ ⊤) (f : PaleyWienerSpace E)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖f.eval t‖ ≤ √(volume.real E / (2 * Real.pi) ^ d) * ‖f‖ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := toMeasurable volume E
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable volume E
  have hS_vol : volume S = volume E := measure_toMeasurable E
  have hS_real : volume.real S = volume.real E := by simp [Measure.real, hS_vol]
  have hS_fin : volume S < ⊤ := hS_vol.symm ▸ lt_top_iff_ne_top.mpr hE
  let gLp := (baileyFourierEquiv d).symm f.toLp
  let g : EuclideanSpace ℝ (Fin d) → ℂ := (gLp : _)
  have hg_zero : ∀ᵐ ξ ∂volume, ξ ∉ S → g ξ = 0 := by
    filter_upwards [f.isPaleyWiener] with ξ hξ hnot
    exact hξ fun hmem ↦ hnot (subset_toMeasurable volume E hmem)
  let uLp : Lp ℝ 2 volume := indicatorConstLp 2 hS_meas hS_fin.ne (1 : ℝ)
  have hv_mem : MemLp (fun ξ ↦ ‖g ξ‖) 2 volume := (Lp.memLp gLp).norm
  let vLp : Lp ℝ 2 volume := hv_mem.toLp (fun ξ ↦ ‖g ξ‖)
  have hnorm_uLp : ‖uLp‖ = √(volume.real S) := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  have hnorm_vLp : ‖vLp‖ = ‖gLp‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hv_mem.coeFn_toLp,
      eLpNorm_norm (g : _) (Lp.aestronglyMeasurable gLp)]
  have hinner_uv : ⟪uLp, vLp⟫_ℝ = ∫ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS_meas) (hμs := hS_fin.ne)
      (c := (1 : ℝ)), hv_mem.coeFn_toLp, hg_zero] with ξ hξu hξv hξz
    rw [hξu, hξv, real_inner_comm]
    by_cases hmem : ξ ∈ S
    · simp [hmem]
    · simp [hmem, hξz hmem]
  have hcs : ∫ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ ≤ √(volume.real E) * ‖gLp‖ := by
    rw [← hinner_uv, ← hS_real, ← hnorm_uLp, ← hnorm_vLp]
    exact (Real.le_norm_self _).trans (norm_inner_le_norm uLp vLp)
  have hnorm_gLp : ‖gLp‖ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖f‖ := by
    rw [← norm_toLp f]
    exact norm_baileyFourierEquiv_symm f.toLp
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  calc ‖f.eval t‖ ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ := norm_baileyFourier_le g t
    _ ≤ √(volume.real E) * ‖gLp‖ := hcs
    _ = √(volume.real E) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖f‖) := by rw [hnorm_gLp]
    _ = (√(volume.real E) / √((2 * Real.pi) ^ d)) * ‖f‖ := by
      have hr : (2 * Real.pi) ^ (-(d : ℝ) / 2) = (√((2 * Real.pi) ^ d))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1
        ring
      rw [hr, div_eq_mul_inv, mul_assoc]
    _ = √(volume.real E / (2 * Real.pi) ^ d) * ‖f‖ := by
      rw [Real.sqrt_div (by positivity)]

/-- In `PW_E` (`volume E ≠ ⊤`), `L²` convergence implies uniform convergence on `ℝ^d`. -/
theorem tendstoUniformly_of_tendsto (hE : volume E ≠ ⊤) {ι : Type*} {l : Filter ι}
    {u : ι → PaleyWienerSpace E} {f : PaleyWienerSpace E}
    (hu : Tendsto u l (𝓝 f)) :
    TendstoUniformly (fun i ↦ (u i).eval) f.eval l := by
  let C : ℝ := √(volume.real E / (2 * Real.pi) ^ d)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hC1 : 0 < C + 1 := by positivity
  have hlt : ∀ᶠ i in l, ‖u i - f‖ < ε / (C + 1) := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hu (ε / (C + 1)) (div_pos hε hC1)
  refine hlt.mono fun i hi t ↦ ?_
  have heval_sub : f.eval t - (u i).eval t = (f - u i).eval t := by
    rw [eval_def, eval_def, eval_def, toLp_sub, map_sub]
    have hcoe := Lp.coeFn_sub ((baileyFourierEquiv d).symm f.toLp)
      ((baileyFourierEquiv d).symm (u i).toLp)
    have hsub_int : ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (((baileyFourierEquiv d).symm f.toLp -
            (baileyFourierEquiv d).symm (u i).toLp : Lp ℂ 2 volume) : _) ξ =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
            (((baileyFourierEquiv d).symm f.toLp : _) ξ -
              ((baileyFourierEquiv d).symm (u i).toLp : _) ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      rw [hξ, Pi.sub_apply]
    rw [baileyFourier_apply, baileyFourier_apply, baileyFourier_apply, hsub_int]
    simp_rw [mul_sub]
    exact (integral_sub (integrable_exp_neg_mul_symm hE f t)
      (integrable_exp_neg_mul_symm hE (u i) t)).symm
  rw [dist_eq_norm, heval_sub]
  have hle := norm_eval_le hE (f - u i) t
  rw [norm_sub_rev f (u i)] at hle
  calc ‖(f - u i).eval t‖ ≤ C * ‖u i - f‖ := hle
    _ ≤ (C + 1) * ‖u i - f‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hi hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Point-evaluation continuous linear functional `f ↦ f.eval t` on `PaleyWienerSpace E`
for finite-measure `E`. -/
def evalCLM (hE : volume E ≠ ⊤) (t : EuclideanSpace ℝ (Fin d)) : PaleyWienerSpace E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.eval t
      map_add' := fun f g ↦ by
        rw [eval_def, eval_def, eval_def, toLp_add, map_add, baileyFourier_apply,
          baileyFourier_apply, baileyFourier_apply]
        have hcoe := Lp.coeFn_add ((baileyFourierEquiv d).symm f.toLp)
          ((baileyFourierEquiv d).symm g.toLp)
        have hadd_int : ∫ ξ : EuclideanSpace ℝ (Fin d),
            Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
              (((baileyFourierEquiv d).symm f.toLp +
                (baileyFourierEquiv d).symm g.toLp : Lp ℂ 2 volume) : _) ξ =
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
                (((baileyFourierEquiv d).symm f.toLp : _) ξ +
                  ((baileyFourierEquiv d).symm g.toLp : _) ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with ξ hξ
          rw [hξ, Pi.add_apply]
        rw [hadd_int]
        simp_rw [mul_add]
        exact integral_add (integrable_exp_neg_mul_symm hE f t)
          (integrable_exp_neg_mul_symm hE g t)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, eval_def, eval_def, toLp_smul, map_smul, baileyFourier_apply,
          baileyFourier_apply]
        have hcoe := Lp.coeFn_smul c ((baileyFourierEquiv d).symm f.toLp)
        have hsm_int : ∫ ξ : EuclideanSpace ℝ (Fin d),
            Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
              ((c • (baileyFourierEquiv d).symm f.toLp : Lp ℂ 2 volume) : _) ξ =
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              c * (Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) *
                ((baileyFourierEquiv d).symm f.toLp : _) ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with ξ hξ
          rw [hξ, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsm_int, integral_const_mul, smul_eq_mul] }
    √(volume.real E / (2 * Real.pi) ^ d)
    (fun f ↦ norm_eval_le hE f t)

@[simp, grind =]
theorem evalCLM_apply (hE : volume E ≠ ⊤) (t : EuclideanSpace ℝ (Fin d))
    (f : PaleyWienerSpace E) : evalCLM hE t f = f.eval t :=
  rfl

theorem eval_add (hE : volume E ≠ ⊤) (f g : PaleyWienerSpace E) (t : EuclideanSpace ℝ (Fin d)) :
    (f + g).eval t = f.eval t + g.eval t :=
  (evalCLM hE t).map_add f g

theorem eval_smul (hE : volume E ≠ ⊤) (c : ℂ) (f : PaleyWienerSpace E)
    (t : EuclideanSpace ℝ (Fin d)) : (c • f).eval t = c * f.eval t :=
  (evalCLM hE t).map_smul c f

theorem eval_zero (t : EuclideanSpace ℝ (Fin d)) : (0 : PaleyWienerSpace E).eval t = 0 := by
  rw [eval_def, toLp_zero, map_zero, baileyFourier_apply]
  calc
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) * ((0 : Lp ℂ 2 volume) : _) ξ
      = ∫ _ξ : EuclideanSpace ℝ (Fin d), (0 : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))]
            with ξ hξ
          rw [hξ, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero (EuclideanSpace ℝ (Fin d)) ℂ

theorem volume_ne_top_of_isFiniteMeasure (hfin : IsFiniteMeasure (volume.restrict E)) :
    volume E ≠ ⊤ := by
  have h : volume E < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
  exact h.ne

/-- `RKHS` instance on `PaleyWienerSpace E` for any finite-measure frequency domain `E ⊆ ℝ^d`. -/
instance [hfin : IsFiniteMeasure (volume.restrict E)] :
    RKHS ℂ (PaleyWienerSpace E) (EuclideanSpace ℝ (Fin d)) ℂ where
  coeCLM := ContinuousLinearMap.pi fun t ↦ evalCLM (volume_ne_top_of_isFiniteMeasure hfin) t
  coeCLM_injective f g h := by
    have hE := volume_ne_top_of_isFiniteMeasure hfin
    have hfun : f.eval = g.eval := h
    have hae : (⇑f.toLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] ⇑g.toLp :=
      (coeFn_toLp_ae_eq_eval hE f).trans (by rw [hfun]; exact (coeFn_toLp_ae_eq_eval hE g).symm)
    ext1
    exact Lp.ext hae

@[simp, grind =]
theorem coe_apply_eq_eval [IsFiniteMeasure (volume.restrict E)] (f : PaleyWienerSpace E)
    (t : EuclideanSpace ℝ (Fin d)) : f t = f.eval t :=
  rfl

private lemma continuous_finset_sum_aux {α M ι : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      have hi_cont : Continuous (f i) := hf i (Finset.mem_insert_self i s)
      have hs_cont : Continuous (fun a ↦ ∑ j ∈ s, f j a) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hadd : Continuous (fun a ↦ f i a + ∑ j ∈ s, f j a) := hi_cont.add hs_cont
      simpa only [Finset.sum_insert hi] using hadd

/-- For any bounded set `E ⊆ ℝ^d`, every `f ∈ PW_E` extends to an entire holomorphic function on
`Fin d → ℂ`. -/
theorem exists_entire_extension (hE : Bornology.IsBounded E) (f : PaleyWienerSpace E) :
    ∃ F : (Fin d → ℂ) → ℂ,
      Differentiable ℂ F ∧ ∀ t : EuclideanSpace ℝ (Fin d), F (fun j ↦ (t j : ℂ)) = f.eval t := by
  obtain ⟨R₀, hE_sub₀⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hE_sub₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hE_ne_top : volume E ≠ ⊤ :=
    (measure_mono hE_sub).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top |>.ne
  let gLp := (baileyFourierEquiv d).symm f.toLp
  let g : EuclideanSpace ℝ (Fin d) → ℂ := (gLp : _)
  have hg_int : Integrable g volume := integrable_symm_toLp hE_ne_top f
  have hg_van : ∀ᵐ ξ ∂volume, ξ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g ξ = 0 := by
    filter_upwards [f.isPaleyWiener] with ξ hξ hnot
    exact hξ fun hmem ↦ hnot (hE_sub hmem)
  let F : (Fin d → ℂ) → ℂ := fun z ↦
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) * g ξ
  refine ⟨F, fun z₀ ↦ ?_, fun t ↦ ?_⟩
  · let Lξ (ξ : EuclideanSpace ℝ (Fin d)) : (Fin d → ℂ) →L[ℂ] ℂ :=
      ∑ j : Fin d, (-(Complex.I * (ξ j : ℂ))) • ContinuousLinearMap.proj j
    let F' : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → (Fin d → ℂ) →L[ℂ] ℂ :=
      fun z ξ ↦ (Complex.exp (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) * g ξ) • Lξ ξ
    let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ ↦ ((d : ℝ) * R * Real.exp ((d : ℝ) * (‖z₀‖ + 1) * R)) * ‖g ξ‖
    have h_diff_pt : ∀ (z : Fin d → ℂ) (ξ : EuclideanSpace ℝ (Fin d)),
        HasFDerivAt (fun w : Fin d → ℂ ↦
          Complex.exp (-Complex.I * ∑ j : Fin d, w j * (ξ j : ℂ)) * g ξ)
          (F' z ξ) z := by
      intro z ξ
      let lin : (Fin d → ℂ) →L[ℂ] ℂ :=
        ∑ j : Fin d, ((ξ j : ℂ)) • ContinuousLinearMap.proj j
      have hlin_eq : (fun w : Fin d → ℂ ↦ ∑ j : Fin d, w j * (ξ j : ℂ)) = lin := by
        ext w; simp [lin, mul_comm]
      have hlin : HasFDerivAt (fun w : Fin d → ℂ ↦ ∑ j : Fin d, w j * (ξ j : ℂ)) lin z := by
        rw [hlin_eq]; exact lin.hasFDerivAt
      have hexp : HasFDerivAt
          (fun w : Fin d → ℂ ↦ Complex.exp (-Complex.I * ∑ j : Fin d, w j * (ξ j : ℂ)))
          (Complex.exp (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) • ((-Complex.I) • lin)) z :=
        (hlin.const_mul (-Complex.I)).cexp
      convert hexp.mul_const (g ξ) using 1
      ext h
      simp only [F', Lξ, lin, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) * g ξ) volume :=
      Eventually.of_forall fun _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable gLp)
    have hF_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)) * g ξ) volume := by
      refine (hg_int.norm.const_mul (Real.exp ((d : ℝ) * ‖z₀‖ * R))).mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable gLp)
      · filter_upwards [hg_van] with ξ hξ
        by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · have hξ_norm : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
          have harg_le : (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)).re ≤
              (d : ℝ) * ‖z₀‖ * R := by
            calc (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)).re
                ≤ ‖-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)‖ := Complex.re_le_norm _
              _ = ‖∑ j : Fin d, z₀ j * (ξ j : ℂ)‖ := by
                  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
              _ ≤ ∑ j : Fin d, ‖z₀ j * (ξ j : ℂ)‖ := norm_sum_le _ _
              _ ≤ ∑ _j : Fin d, ‖z₀‖ * R := Finset.sum_le_sum fun j _ ↦ by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (norm_le_pi_norm z₀ j)
                    ((Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le ξ j).trans hξ_norm)
                    (abs_nonneg _) (norm_nonneg _)
              _ = (d : ℝ) * ‖z₀‖ * R := by simp [mul_assoc]
          rw [norm_mul, Complex.norm_exp]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg_le) (norm_nonneg _)
        · simp [g, hξ hmem]
    have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
      have hcoordR : ∀ j : Fin d, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (ξ j : ℂ)) :=
        fun j ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
      have hexpC : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ))) :=
        Continuous.cexp (continuous_const.mul
          (continuous_finset_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hcoordR j)))
      have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)) • Lξ ξ) := by
        refine hexpC.smul ?_
        exact continuous_finset_sum_aux Finset.univ fun j _ ↦
          ((hcoordR j).const_mul Complex.I |>.neg).smul continuous_const
      have heq : F' z₀ = fun ξ ↦
          g ξ • (Complex.exp (-Complex.I * ∑ j : Fin d, z₀ j * (ξ j : ℂ)) • Lξ ξ) := by
        ext ξ h
        simp only [F', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (Lp.aestronglyMeasurable gLp).smul hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ ξ ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z ξ‖ ≤ bound ξ := by
      filter_upwards [hg_van] with ξ hξ z hz
      by_cases hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · have hξ_norm : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hLξ : ‖Lξ ξ‖ ≤ (d : ℝ) * R := by
          refine (norm_sum_le _ _).trans ?_
          have hproj : ∀ j : Fin d,
              ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)‖ ≤ 1 := fun j ↦
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
              simpa using norm_le_pi_norm x j
          calc ∑ j : Fin d, ‖(-(Complex.I * (ξ j : ℂ))) • ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : Fin d ↦ ℂ) j‖
              ≤ ∑ j : Fin d, ‖-(Complex.I * (ξ j : ℂ))‖ * 1 := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (hproj j) (norm_nonneg _)
            _ ≤ ∑ _j : Fin d, R := Finset.sum_le_sum fun j _ ↦ by
                rw [mul_one, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
                exact (Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le ξ j).trans hξ_norm
            _ = (d : ℝ) * R := by simp
        have harg_le : (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)).re ≤
            (d : ℝ) * (‖z₀‖ + 1) * R := by
          calc (-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)).re
              ≤ ‖-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)‖ := Complex.re_le_norm _
            _ = ‖∑ j : Fin d, z j * (ξ j : ℂ)‖ := by
                rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
            _ ≤ ∑ j : Fin d, ‖z j * (ξ j : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin d, (‖z₀‖ + 1) * R := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul ((norm_le_pi_norm z j).trans hz_norm)
                  ((Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le ξ j).trans hξ_norm)
                  (abs_nonneg _) (by positivity)
            _ = (d : ℝ) * (‖z₀‖ + 1) * R := by simp [mul_assoc]
        dsimp only [F', bound]
        rw [norm_smul, norm_mul, Complex.norm_exp]
        calc Real.exp ((-Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)).re) * ‖g ξ‖ * ‖Lξ ξ‖
            ≤ Real.exp ((d : ℝ) * (‖z₀‖ + 1) * R) * ‖g ξ‖ * ((d : ℝ) * R) := by gcongr
          _ = ((d : ℝ) * R * Real.exp ((d : ℝ) * (‖z₀‖ + 1) * R)) * ‖g ξ‖ := by ring
      · simp [F', bound, g, hξ hmem]
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
      (hg_int.norm.const_mul _) (.of_forall fun ξ z _ ↦ h_diff_pt z ξ)).differentiableAt
  · rw [eval_def, baileyFourier_apply]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hsum : ∑ j : Fin d, (t j : ℂ) * (ξ j : ℂ) = (⟪t, ξ⟫_ℝ : ℂ) := by
      rw [PiLp.inner_apply]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, Complex.ofReal_mul]
      exact mul_comm (t j : ℂ) (ξ j : ℂ)
    dsimp only [F]
    rw [hsum, neg_mul, mul_comm Complex.I (⟪t, ξ⟫_ℝ : ℂ)]

end PaleyWienerSpace

end PaleyWienerDef

/-! ### 2b. Sinc Kernel, `[-π, π]^d`, and `L²(E) ≃ PW_E` Isomorphism -/

section CubeAndRestrict

variable {d : ℕ}

/-- Multidimensional unnormalized sinc function `∏ j : Fin d, Real.sinc (x j)`. -/
def baileySINC (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, Real.sinc (x j)

theorem baileySINC_def (x : EuclideanSpace ℝ (Fin d)) :
    baileySINC x = ∏ j : Fin d, Real.sinc (x j) :=
  rfl

@[simp, grind =]
theorem baileySINC_apply (x : EuclideanSpace ℝ (Fin d)) :
    baileySINC x = ∏ j : Fin d, Real.sinc (x j) :=
  rfl

theorem baileySINC_zero : baileySINC (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [baileySINC_apply]

theorem baileySINC_neg (x : EuclideanSpace ℝ (Fin d)) : baileySINC (-x) = baileySINC x := by
  simp [baileySINC_apply, Real.sinc_neg]

private lemma sinc_pi_mul_int (k : ℤ) : Real.sinc (Real.pi * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [Real.sinc_of_ne_zero hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      mul_comm, Real.sin_int_mul_pi, zero_div]

theorem baileySINC_pi_smul_zLatticeVec [DecidableEq (Fin d → ℤ)] (n : Fin d → ℤ) :
    baileySINC (Real.pi • zLatticeVec n) = if n = 0 then 1 else 0 := by
  rw [baileySINC_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hex : ∃ j : Fin d, n j ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (funext h)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [sinc_pi_mul_int, hj]

/-- The symmetric frequency cube `[-π, π]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def piCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (-Real.pi) Real.pi}

theorem piCube_def (d : ℕ) :
    piCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (-Real.pi) Real.pi} :=
  rfl

@[simp, grind =]
theorem mem_piCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ piCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (-Real.pi) Real.pi :=
  Iff.rfl

theorem isCompact_piCube (d : ℕ) : IsCompact (piCube d) := by
  have hpre : piCube d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
    ext x
    simp only [piCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem isClosed_piCube (d : ℕ) : IsClosed (piCube d) :=
  (isCompact_piCube d).isClosed

theorem measurableSet_piCube (d : ℕ) : MeasurableSet (piCube d) :=
  (isClosed_piCube d).measurableSet

@[simp]
theorem volume_piCube (d : ℕ) :
    volume (piCube d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  have hpre : piCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
    ext x
    simp only [piCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_fin, Real.volume_Icc]
  rw [← ENNReal.ofReal_pow (by linarith [Real.pi_pos])]
  congr 2
  ring

@[simp]
theorem volume_real_piCube (d : ℕ) : volume.real (piCube d) = (2 * Real.pi) ^ d := by
  simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi) ^ d)]

instance instIsFiniteMeasureRestrictPiCube (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (piCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_piCube]; exact ENNReal.ofReal_lt_top⟩

/-- Half-open frequency cube `[-π, π)^d = (2π) • centeredCube d`. -/
def piCubeIco (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Ico (-Real.pi) Real.pi}

theorem piCubeIco_eq_smul_centeredCube (d : ℕ) :
    piCubeIco d = (2 * Real.pi) • centeredCube d := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinv : (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ h2pi
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ h2pi]
  change (∀ j : Fin d, x j ∈ Set.Ico (-Real.pi) Real.pi) ↔
    ∀ j : Fin d, ((2 * Real.pi)⁻¹ • x) j ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
  refine forall_congr' fun j ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, Set.mem_Ico, Set.mem_Ico]
  have hxy : x j = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * x j) := by
    rw [← mul_assoc, hinv, one_mul]
  constructor
  · rintro ⟨ha, hb⟩
    constructor <;> nlinarith [Real.pi_pos]
  · rintro ⟨ha, hb⟩
    constructor <;> nlinarith [Real.pi_pos]

theorem piCubeIco_ae_eq_piCube (d : ℕ) :
    (piCubeIco d : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] piCube d := by
  have hsub : piCubeIco d ⊆ piCube d := fun x hx j ↦ Set.Ico_subset_Icc_self (hx j)
  have hmeas_ico : MeasurableSet (piCubeIco d) := by
    have hpre : piCubeIco d =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Set.Ico (-Real.pi) Real.pi) := by
      ext x
      simp only [piCubeIco, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      rfl
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have hvol_ico : volume (piCubeIco d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    rw [piCubeIco_eq_smul_centeredCube]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [Measure.addHaar_smul _ (2 * Real.pi), hfin]
    have hcentered : volume (centeredCube d) = 1 := by simp
    rw [hcentered, mul_one, abs_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
  have hdiff : volume (piCube d \ piCubeIco d) = 0 := by
    rw [measure_sdiff hsub hmeas_ico.nullMeasurableSet
        (by rw [hvol_ico]; exact ENNReal.ofReal_ne_top),
      volume_piCube, hvol_ico, tsub_self]
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hdiff⟩

private lemma setIntegral_euclidean_piCube {𝕜 : Type*} [RCLike 𝕜] (g : Fin d → ℝ → 𝕜) :
    ∫ ξ : EuclideanSpace ℝ (Fin d) in piCube d, ∏ i, g i (ξ i) =
      ∏ i : Fin d, ∫ u in Set.Icc (-Real.pi) Real.pi, g i u := by
  rw [show piCube d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ ↦ Set.Icc (-Real.pi) Real.pi) by
      ext x
      simp only [piCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      rfl]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    |>.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ i, g i (x i))
    (Set.univ.pi fun _ ↦ Set.Icc (-Real.pi) Real.pi)).trans ?_
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    show (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi).indicator
        (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) =
        fun x ↦ ∏ i, (Set.Icc (-Real.pi) Real.pi).indicator (g i) (x i) by
      ext x
      by_cases hx : x ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i₀, hi₀⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm,
    integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc

private lemma integral_Icc_pi_exp (a : ℝ) :
    ∫ ξ in Set.Icc (-Real.pi) Real.pi, Complex.exp ((a : ℂ) * (ξ : ℂ) * Complex.I) =
      ((2 * Real.pi * Real.sinc (Real.pi * a) : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases ha : a = 0
  · subst ha; simp; ring
  · have haC : (a : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
    let F : ℝ → ℂ := fun ξ ↦ Complex.exp ((a : ℂ) * (ξ : ℂ) * Complex.I) / ((a : ℂ) * Complex.I)
    have hderiv : ∀ ξ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((a : ℂ) * (ξ : ℂ) * Complex.I)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * (t : ℂ) * Complex.I)
          ((a : ℂ) * Complex.I) ξ := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt.const_mul (a : ℂ)).mul_const Complex.I)
      simpa [F, mul_div_cancel_right₀ _ haC] using
        ((Complex.hasDerivAt_exp _).comp ξ hlin).div_const ((a : ℂ) * Complex.I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (-Real.pi) Real.pi)]
    have harg₁ : (a : ℂ) * (Real.pi : ℂ) * Complex.I = ((Real.pi * a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have harg₂ :
        (a : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I = ((-(Real.pi * a) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [F]
    rw [← sub_div, harg₁, harg₂, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    set z : ℂ := ((Real.pi * a : ℝ) : ℂ)
    rw [show (Complex.cos z + Complex.sin z * Complex.I) -
        (Complex.cos z + -Complex.sin z * Complex.I) =
        (2 : ℂ) * Complex.I * Complex.sin z by ring,
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha)]
    dsimp [z]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr ha,
      Complex.I_ne_zero]

/-- Exact multidimensional sinc Fourier integral over `[-π, π]^d`:
`(2π)^{-d} baileyFourier (1_{[-π, π]^d} * exp (i ⟪t, ·⟫)) x = baileySINC (π • (x - t))`. -/
theorem baileyFourier_indicator_piCube_exp (t x : EuclideanSpace ℝ (Fin d)) :
    ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
      baileyFourier ((piCube d).indicator (fun ξ ↦ Complex.exp ((⟪t, ξ⟫_ℝ : ℂ) * Complex.I))) x =
      (baileySINC (Real.pi • (x - t)) : ℂ) := by
  rw [baileyFourier_apply]
  have hint : ∫ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (piCube d).indicator (fun ξ ↦ Complex.exp ((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) ξ =
      ∫ ξ : EuclideanSpace ℝ (Fin d) in piCube d,
        ∏ j : Fin d, Complex.exp (((t j - x j : ℝ) : ℂ) * (ξ j : ℂ) * Complex.I) := by
    rw [← integral_indicator (measurableSet_piCube d)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hmem : ξ ∈ piCube d
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← Complex.exp_add]
      have hexp_eq : -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) + (⟪t, ξ⟫_ℝ : ℂ) * Complex.I =
          ∑ j : Fin d, ((t j - x j : ℝ) : ℂ) * (ξ j : ℂ) * Complex.I := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hexp_eq, Complex.exp_sum]
    · simp [hmem]
  rw [hint, setIntegral_euclidean_piCube
    (fun j u ↦ Complex.exp (((t j - x j : ℝ) : ℂ) * (u : ℂ) * Complex.I))]
  simp_rw [integral_Icc_pi_exp]
  rw [Complex.real_smul]
  have hprod : ∏ j : Fin d, ((2 * Real.pi * Real.sinc (Real.pi * (t j - x j)) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * (baileySINC (Real.pi • (x - t)) : ℂ) := by
    rw [← Complex.ofReal_prod, baileySINC_apply, ← Complex.ofReal_mul]
    congr 1
    calc ∏ j : Fin d, 2 * Real.pi * Real.sinc (Real.pi * (t j - x j))
        = (∏ _j : Fin d, 2 * Real.pi) * ∏ j : Fin d, Real.sinc (Real.pi * (t j - x j)) :=
          Finset.prod_mul_distrib
      _ = (2 * Real.pi) ^ d * ∏ j : Fin d, Real.sinc (Real.pi * (x j - t j)) := by
          rw [Finset.prod_const, Finset.card_fin]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show Real.pi * (t j - x j) = -(Real.pi * (x j - t j)) by ring, Real.sinc_neg]
      _ = (2 * Real.pi) ^ d * ∏ j : Fin d, Real.sinc ((Real.pi • (x - t)) j) := by
          simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [hprod, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

lemma memLp_indicator_univ {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (g : Lp ℂ 2 (volume.restrict E)) :
    MemLp (E.indicator (⇑g)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [memLp_indicator_iff_restrict hE.nullMeasurableSet]
  exact Lp.memLp g

/-- Isometric extension-by-zero operator `L²(E) →ₗᵢ[ℂ] L²(ℝ^d)` for measurable `E`. -/
def pwExtendByZeroLI (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    Lp ℂ 2 (volume.restrict E) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun g := (memLp_indicator_univ hE g).toLp (E.indicator (⇑g))
  map_add' g₁ g₂ := Lp.ext <| by
    have h1 := memLp_indicator_univ hE g₁
    have h2 := memLp_indicator_univ hE g₂
    have h12 := memLp_indicator_univ hE (g₁ + g₂)
    have h_ae : ∀ᵐ ξ ∂volume, ξ ∈ E →
        (⇑(g₁ + g₂) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = ⇑g₁ ξ + ⇑g₂ ξ :=
      (ae_restrict_iff' hE).mp (Lp.coeFn_add g₁ g₂)
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp _) (h2.toLp _),
      h1.coeFn_toLp, h2.coeFn_toLp, h_ae] with ξ ha hb hc hd he
    simp only [Pi.add_apply] at hb ⊢
    rw [ha, hb, hc, hd]
    by_cases hmem : ξ ∈ E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact he hmem
    · simp [hmem]
  map_smul' c g := Lp.ext <| by
    have hg := memLp_indicator_univ hE g
    have hcg := memLp_indicator_univ hE (c • g)
    have h_ae : ∀ᵐ ξ ∂volume, ξ ∈ E →
        (⇑(c • g) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = c • ⇑g ξ :=
      (ae_restrict_iff' hE).mp (Lp.coeFn_smul c g)
    filter_upwards [hcg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp, h_ae]
      with ξ ha hb hc hd
    simp only [RingHom.id_apply, Pi.smul_apply] at hb ⊢
    rw [ha, hb, hc]
    by_cases hmem : ξ ∈ E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact hd hmem
    · simp [hmem]
  norm_map' g := by
    change ‖(memLp_indicator_univ hE g).toLp (E.indicator (⇑g))‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet, Lp.norm_def]

lemma coeFn_pwExtendByZeroLI {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (g : Lp ℂ 2 (volume.restrict E)) :
    (⇑(pwExtendByZeroLI E hE g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] E.indicator (⇑g) :=
  (memLp_indicator_univ hE g).coeFn_toLp

/-- Contractive restriction operator `L²(ℝ^d) →L[ℂ] L²(E)`. -/
def pwRestrictCLM (E : Set (EuclideanSpace ℝ (Fin d))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] Lp ℂ 2 (volume.restrict E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u
      map_add' := fun u v ↦ Lp.ext <| by
        have hμ := Measure.restrict_le_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (s := E)
        filter_upwards
          [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_measure hμ),
            Lp.coeFn_add (((Lp.memLp u).mono_measure hμ).toLp u)
              (((Lp.memLp v).mono_measure hμ).toLp v),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ),
            MemLp.coeFn_toLp ((Lp.memLp v).mono_measure hμ),
            ae_restrict_of_ae (Lp.coeFn_add u v)] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5]
      map_smul' := fun c u ↦ Lp.ext <| by
        have hμ := Measure.restrict_le_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (s := E)
        filter_upwards
          [MemLp.coeFn_toLp ((Lp.memLp (c • u)).mono_measure hμ),
            Lp.coeFn_smul c (((Lp.memLp u).mono_measure hμ).toLp u),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ),
            ae_restrict_of_ae (Lp.coeFn_smul c u)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
    1 fun u ↦ by
      have hμ := Measure.restrict_le_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (s := E)
      change ‖((Lp.memLp u).mono_measure hμ).toLp u‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ hμ)

lemma coeFn_pwRestrictCLM (E : Set (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(pwRestrictCLM E u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict E] ⇑u :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure Measure.restrict_le_self)

/-- Canonical topological linear isomorphism `L²(E) ≃L[ℂ] PW_E` for measurable `E ⊆ ℝ^d`. -/
def baileyFourierRestrictEquiv (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    Lp ℂ 2 (volume.restrict E) ≃L[ℂ] PaleyWienerSpace E where
  toFun g := ⟨baileyFourierEquiv d (pwExtendByZeroLI E hE g), by
    rw [isPaleyWienerOnLp_iff, (baileyFourierEquiv d).symm_apply_apply]
    filter_upwards [coeFn_pwExtendByZeroLI hE g] with ξ hξ hnot
    rw [hξ, Set.indicator_of_notMem hnot]⟩
  invFun f := pwRestrictCLM E ((baileyFourierEquiv d).symm f.toLp)
  left_inv g := by
    dsimp only
    rw [(baileyFourierEquiv d).symm_apply_apply]
    refine Lp.ext ?_
    have h0 := coeFn_pwRestrictCLM E (pwExtendByZeroLI E hE g)
    have h1 : (⇑(pwExtendByZeroLI E hE g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict E]
        ⇑g := by
      filter_upwards [ae_restrict_of_ae (coeFn_pwExtendByZeroLI hE g), ae_restrict_mem hE]
        with ξ hξ hmem
      rw [hξ, Set.indicator_of_mem hmem]
    filter_upwards [h0, h1] with ξ hξ1 hξ2
    exact hξ1.trans hξ2
  right_inv f := by
    ext1
    have hsymm : pwExtendByZeroLI E hE (pwRestrictCLM E ((baileyFourierEquiv d).symm f.toLp)) =
        (baileyFourierEquiv d).symm f.toLp := by
      refine Lp.ext ?_
      have hres : ∀ᵐ ξ ∂volume, ξ ∈ E →
          (⇑(pwRestrictCLM E ((baileyFourierEquiv d).symm f.toLp)) : _) ξ =
            (⇑((baileyFourierEquiv d).symm f.toLp) : _) ξ :=
        (ae_restrict_iff' hE).mp (coeFn_pwRestrictCLM E _)
      filter_upwards [coeFn_pwExtendByZeroLI hE
          (pwRestrictCLM E ((baileyFourierEquiv d).symm f.toLp)),
        hres, f.isPaleyWiener] with ξ hξ1 hξ2 hξ3
      rw [hξ1]
      by_cases hmem : ξ ∈ E
      · rw [Set.indicator_of_mem hmem, hξ2 hmem]
      · rw [Set.indicator_of_notMem hmem, (hξ3 hmem).symm]
    exact congrArg (baileyFourierEquiv d) hsymm |>.trans ((baileyFourierEquiv d).apply_symm_apply _)
  map_add' g₁ g₂ := by ext1; simp [map_add]
  map_smul' c g := by ext1; simp [map_smul]
  continuous_toFun := by
    have hcomp : Continuous (fun g : Lp ℂ 2 (volume.restrict E) ↦
        baileyFourierEquiv d (pwExtendByZeroLI E hE g)) :=
      (baileyFourierEquiv d).continuous.comp (pwExtendByZeroLI E hE).continuous
    exact (PaleyWienerSpace.toLpLI E).isometry.isUniformInducing.isInducing.continuous_iff.mpr hcomp
  continuous_invFun :=
    (pwRestrictCLM E).continuous.comp
      ((baileyFourierEquiv d).symm.continuous.comp (PaleyWienerSpace.toLpLI E).continuous)

theorem norm_baileyFourierRestrictEquiv {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (g : Lp ℂ 2 (volume.restrict E)) :
    ‖baileyFourierRestrictEquiv E hE g‖ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖g‖ := by
  change ‖(baileyFourierEquiv d (pwExtendByZeroLI E hE g) : Lp ℂ 2 volume)‖ = _
  rw [norm_baileyFourierEquiv, (pwExtendByZeroLI E hE).norm_map]

theorem inner_baileyFourierRestrictEquiv {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (g₁ g₂ : Lp ℂ 2 (volume.restrict E)) :
    ⟪baileyFourierRestrictEquiv E hE g₁, baileyFourierRestrictEquiv E hE g₂⟫_ℂ =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * ⟪g₁, g₂⟫_ℂ := by
  change ⟪baileyFourierEquiv d (pwExtendByZeroLI E hE g₁),
      baileyFourierEquiv d (pwExtendByZeroLI E hE g₂)⟫_ℂ = _
  rw [inner_baileyFourierEquiv, (pwExtendByZeroLI E hE).inner_map_map]

theorem baileyFourierRestrictEquiv_eval {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (g : Lp ℂ 2 (volume.restrict E))
    (t : EuclideanSpace ℝ (Fin d)) :
    (baileyFourierRestrictEquiv E hE g).eval t =
      ∫ ξ in E, Complex.exp (-((⟪t, ξ⟫_ℝ : ℂ) * Complex.I)) * (g : _) ξ := by
  rw [PaleyWienerSpace.eval_def]
  change baileyFourier (((baileyFourierEquiv d).symm
      (baileyFourierEquiv d (pwExtendByZeroLI E hE g)) : Lp ℂ 2 volume) : _) t = _
  rw [(baileyFourierEquiv d).symm_apply_apply, baileyFourier_apply, ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_pwExtendByZeroLI hE g] with ξ hξ
  rw [hξ]
  by_cases hmem : ξ ∈ E <;> simp [hmem]

/-- Rescaled isometric isomorphism `L²(E) ≃ₗᵢ[ℂ] PW_E` multiplying norms by `1` (`(2π)^{-d/2}`
times `baileyFourierRestrictEquiv`). -/
def baileyFourierRestrictIso (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    Lp ℂ 2 (volume.restrict E) ≃ₗᵢ[ℂ] PaleyWienerSpace E :=
  let c : ℂ := ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
  let cInv : ℂ := ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
  let hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  { toFun := fun g ↦ c • baileyFourierRestrictEquiv E hE g
    invFun := fun f ↦ cInv • (baileyFourierRestrictEquiv E hE).symm f
    left_inv := fun g ↦ by
      dsimp only
      rw [map_smul, smul_smul, (baileyFourierRestrictEquiv E hE).symm_apply_apply,
        ← Complex.ofReal_mul, ← Real.rpow_add hpi, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one, one_smul]
    right_inv := fun f ↦ by
      dsimp only
      rw [map_smul, smul_smul, (baileyFourierRestrictEquiv E hE).apply_symm_apply,
        ← Complex.ofReal_mul, ← Real.rpow_add hpi, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one, one_smul]
    map_add' := fun g₁ g₂ ↦ by rw [map_add, smul_add]
    map_smul' := fun r g ↦ by rw [map_smul, smul_comm]; rfl
    norm_map' := fun g ↦ by
      change ‖c • baileyFourierRestrictEquiv E hE g‖ = ‖g‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_baileyFourierRestrictEquiv, ← mul_assoc, ← Real.rpow_add hpi,
        show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul] }

theorem baileyFourierRestrictIso_apply {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (g : Lp ℂ 2 (volume.restrict E)) :
    baileyFourierRestrictIso E hE g =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • baileyFourierRestrictEquiv E hE g :=
  rfl

/-- Positive-frequency exponential `ξ ↦ exp (i ⟪t, ξ⟫)` viewed in `L²(E)` for finite-measure
`E ⊆ ℝ^d`. -/
def expRestrictLp (E : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict E)] (t : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume.restrict E) :=
  expBasisLp E (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance)
    ((2 * Real.pi)⁻¹ • t)

theorem expRestrictLp_def (E : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict E)] (t : EuclideanSpace ℝ (Fin d)) :
    expRestrictLp E t =
      expBasisLp E (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance)
        ((2 * Real.pi)⁻¹ • t) :=
  rfl

theorem coeFn_expRestrictLp (E : Set (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict E)] (t : EuclideanSpace ℝ (Fin d)) :
    (⇑(expRestrictLp E t) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict E]
      fun ξ ↦ Complex.exp ((⟪t, ξ⟫_ℝ : ℂ) * Complex.I) := by
  filter_upwards [coeFn_expBasisLp E
    (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance)
    ((2 * Real.pi)⁻¹ • t)] with ξ hξ
  rw [expRestrictLp_def, hξ, expBasisFun_eq_exp]
  congr 1
  rw [real_inner_smul_left]
  push_cast
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

theorem baileyFourierRestrictEquiv_expRestrictLp_eval {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) [IsFiniteMeasure (volume.restrict E)]
    (t x : EuclideanSpace ℝ (Fin d)) :
    (baileyFourierRestrictEquiv E hE (expRestrictLp E t)).eval x =
      ∫ ξ in E, Complex.exp (-((⟪x - t, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  rw [baileyFourierRestrictEquiv_eval hE]
  refine setIntegral_congr_ae hE ?_
  filter_upwards [(ae_restrict_iff' hE).mp (coeFn_expRestrictLp E t)] with ξ hξ hmem
  rw [hξ hmem, ← Complex.exp_add]
  congr 1
  simp only [inner_sub_left, Complex.ofReal_sub]
  ring

end CubeAndRestrict

end Papers.arxiv_1009_2043
