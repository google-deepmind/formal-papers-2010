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
public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import Papers.arxiv_1009_2043.PreliminariesAux

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Module.Bases.Unconditional

/-!
# Preliminaries: Reproducing Kernels, WKS Sampling, and Frame Theory

Formalizes Section 2 (`\label{S:1}`) of Benjamin Aaron Bailey, *Sampling and Recovery of
Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard Lean
axioms. The foundational Fourier transform normalization, Paley–Wiener spaces `PW_E`,
multidimensional sinc function `baileySINC`, frequency cube `piCube`, and restriction isomorphism
`baileyFourierRestrictEquiv` are imported and re-exported from
`Papers.«arxiv-1009.2043».PreliminariesAux`.

## Main declarations

* Reproducing kernel (`\label{repker}`) and WKS sampling theorem:
  `Papers.«arxiv-1009.2043».sincShiftPW`, `Papers.«arxiv-1009.2043».scalarKer_apply_eq`,
  `Papers.«arxiv-1009.2043».scalarKer_piCube`, `Papers.«arxiv-1009.2043».sinc_repker_multi`,
  `Papers.«arxiv-1009.2043».sinc_repker`, `Papers.«arxiv-1009.2043».piCube_exp_hilbertBasis`,
  `Papers.«arxiv-1009.2043».pwPiCube_sinc_hilbertBasis`,
  `Papers.«arxiv-1009.2043».wks_sampling_hasSum_lp`,
  `Papers.«arxiv-1009.2043».wks_sampling_tendstoUniformly`,
  `Papers.«arxiv-1009.2043».wks_sampling_oneDim`.
* Frames, preframe/frame operators, dual biorthogonals, and `PW_{[-π, π]^d}` frame sampling:
  `Papers.«arxiv-1009.2043».biorthogonal_dual_schauder_basis`,
  `Papers.«arxiv-1009.2043».biorthogonal_unitary_invariance`,
  `Papers.«arxiv-1009.2043».frame_preframe_equivalences`,
  `Papers.«arxiv-1009.2043».frame_operator_properties`,
  `Papers.«arxiv-1009.2043».sampleSeq`, `Papers.«arxiv-1009.2043».sampleSeq_memℓp`,
  `Papers.«arxiv-1009.2043».frame_sampling_pw`,
  `Papers.«arxiv-1009.2043».frame_sampling_piCube`,
  `Papers.«arxiv-1009.2043».frame_sampling_recover_wks`.
* Exact frames, Riesz bases, and unconditional Schauder bases:
  `Papers.«arxiv-1009.2043».IsExactFrame`,
  `Papers.«arxiv-1009.2043».isExactFrame_iff_isHilbertFrame_and_isMinimalFamily`,
  `Papers.«arxiv-1009.2043».isExactFrame_iff_exists_isRieszBasis`,
  `Papers.«arxiv-1009.2043».exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis`,
  `Papers.«arxiv-1009.2043».unboundedUnconditionalBasis`,
  `Papers.«arxiv-1009.2043».upperUnboundedUnconditionalBasis`.
* Uniform separation & non-vacuity witnesses:
  `Papers.«arxiv-1009.2043».IsUniformlySeparated`,
  `Papers.«arxiv-1009.2043».isUniformlySeparated_iff_sInf_pos`,
  `Papers.«arxiv-1009.2043».zLatticeVec_isUniformlySeparated`,
  `Papers.«arxiv-1009.2043».piCube_pw_nontrivial`.

## Source correspondence

From `main.tex`, Section 2 (`\label{S:1}`):

* Sinc reproducing kernel (`\label{repker}`, lines 170–173): `scalarKer_piCube`,
  `sinc_repker_multi`, `sinc_repker`.
* WKS sampling theorem (lines 175–179): `piCube_exp_hilbertBasis`, `pwPiCube_sinc_hilbertBasis`,
  `wks_sampling_hasSum_lp`, `wks_sampling_tendstoUniformly`, `wks_sampling_oneDim`.
* Biorthogonals, Riesz bases, and frames (`\label{framedef}`, lines 181–213):
  `biorthogonal_dual_schauder_basis`, `biorthogonal_unitary_invariance`,
  `frame_preframe_equivalences`, `frame_operator_properties`, `frame_sampling_piCube`,
  `frame_sampling_pw`, `frame_sampling_recover_wks`.
* Exact frames, Riesz bases, and unconditional Schauder bases (lines 214–219):
  `IsExactFrame`, `isExactFrame_iff_isHilbertFrame_and_isMinimalFamily`,
  `isExactFrame_iff_exists_isRieszBasis`,
  `exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis`,
  `unboundedUnconditionalBasis`, `upperUnboundedUnconditionalBasis`.
* Uniform separation and sample sequences (`\label{seqdef}`, lines 220–231):
  `IsUniformlySeparated`, `isUniformlySeparated_iff_sInf_pos`, `sampleSeq`, `sampleSeq_memℓp`.

## Formalization Notes

* Section 2 (line 218 of `arXiv:1009.2043v1`) states that Riesz bases, exact frames, and
  unconditional Schauder bases coincide. While exact frames and Riesz bases coincide unconditionally
  (`isExactFrame_iff_exists_isRieszBasis`), an unconditional Schauder basis need not be a Riesz
  basis or an exact frame unless it is seminormalized
  ($0 < \inf_n \|f_n\| \le \sup_n \|f_n\| < \infty$): both $n \mapsto (n + 1)^{-1} e_n$
  (`unboundedUnconditionalBasis`) and $n \mapsto (n + 1) e_n$ (`upperUnboundedUnconditionalBasis`)
  are unconditional Schauder bases of $\ell^2(\mathbb{N}, \mathbb{C})$ that are neither Riesz bases
  nor exact frames. The sharp equivalence
  (`exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis`) holds for seminormalized
  unconditional Schauder bases.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform InnerProductSpace
  Pointwise RealInnerProductSpace lp

namespace Papers.arxiv_1009_2043

/-! ### 3. Reproducing Kernels and WKS Sampling Theorem -/

section RepKerAndWKS

variable {d : ℕ}

/-- Explicit reproducing kernel formula in `PW_E` for measurable finite-measure `E`:
`RKHS.scalarKer (PW_E) t = (2π)^{-d} • baileyFourierRestrictEquiv E hE (expRestrictLp E t)`. -/
theorem scalarKer_eq_baileyFourierRestrictEquiv {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) [hfin : IsFiniteMeasure (volume.restrict E)]
    (t : EuclideanSpace ℝ (Fin d)) :
    RKHS.scalarKer (PaleyWienerSpace E) t =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) •
        baileyFourierRestrictEquiv E hE (expRestrictLp E t) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [RKHS.inner_scalarKer_left, PaleyWienerSpace.coe_apply_eq_eval]
  let g := (baileyFourierRestrictEquiv E hE).symm f
  have hf_eq : f = baileyFourierRestrictEquiv E hE g :=
    ((baileyFourierRestrictEquiv E hE).apply_symm_apply f).symm
  have hinner : ⟪(((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) •
      baileyFourierRestrictEquiv E hE (expRestrictLp E t), f⟫_ℂ =
      ⟪expRestrictLp E t, g⟫_ℂ := by
    conv_lhs => rw [hf_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE]
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  rw [hinner, L2.inner_def, show f.eval t = (baileyFourierRestrictEquiv E hE g).eval t by
    rw [← hf_eq], baileyFourierRestrictEquiv_eval hE g t]
  refine setIntegral_congr_ae hE ?_
  filter_upwards [(ae_restrict_iff' hE).mp (coeFn_expRestrictLp E t)] with ξ hξ hmem
  rw [hξ hmem, RCLike.inner_apply, ← Complex.exp_conj, mul_comm]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Explicit integral formula for the reproducing kernel `RKHS.scalarKer (PW_E) t x`. -/
theorem scalarKer_apply_eq {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [hfin : IsFiniteMeasure (volume.restrict E)] (t x : EuclideanSpace ℝ (Fin d)) :
    (RKHS.scalarKer (PaleyWienerSpace E) t) x =
      ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
        ∫ ξ in E, Complex.exp (-((⟪x - t, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  have hE_ne := PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin
  rw [scalarKer_eq_baileyFourierRestrictEquiv hE t, PaleyWienerSpace.coe_apply_eq_eval,
    PaleyWienerSpace.eval_smul hE_ne, baileyFourierRestrictEquiv_expRestrictLp_eval hE t x,
    Complex.real_smul]

/-- Exact reproducing kernel of `PW_{[-π, π]^d}`:
`(RKHS.scalarKer (PW_{piCube d}) t) x = baileySINC (π • (x - t))`. -/
theorem scalarKer_piCube (t x : EuclideanSpace ℝ (Fin d)) :
    (RKHS.scalarKer (PaleyWienerSpace (piCube d)) t) x =
      (baileySINC (Real.pi • (x - t)) : ℂ) := by
  rw [scalarKer_apply_eq (measurableSet_piCube d) t x,
    ← baileyFourier_indicator_piCube_exp t x, baileyFourier_apply,
    ← integral_indicator (measurableSet_piCube d)]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  by_cases hmem : ξ ∈ piCube d
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← Complex.exp_add]
    congr 1
    simp only [inner_sub_left, Complex.ofReal_sub]
    ring
  · simp [hmem]

/-- Reproducing kernel vector `sincShiftPW t := RKHS.scalarKer (PaleyWienerSpace (piCube d)) t`,
whose continuous representative is `x ↦ baileySINC (π • (x - t))`. -/
def sincShiftPW (t : EuclideanSpace ℝ (Fin d)) : PaleyWienerSpace (piCube d) :=
  RKHS.scalarKer (PaleyWienerSpace (piCube d)) t

theorem sincShiftPW_def (t : EuclideanSpace ℝ (Fin d)) :
    sincShiftPW t = RKHS.scalarKer (PaleyWienerSpace (piCube d)) t :=
  rfl

theorem sincShiftPW_apply (t x : EuclideanSpace ℝ (Fin d)) :
    (sincShiftPW t) x = (baileySINC (Real.pi • (x - t)) : ℂ) :=
  scalarKer_piCube t x

@[simp, grind =]
theorem sincShiftPW_eval (t x : EuclideanSpace ℝ (Fin d)) :
    (sincShiftPW t).eval x = (baileySINC (Real.pi • (x - t)) : ℂ) := by
  rw [← PaleyWienerSpace.coe_apply_eq_eval, sincShiftPW_apply]

/-- Multidimensional sinc reproducing kernel integral identity on `PW_{[-π, π]^d}`:
`f t = ∫ τ, f τ * baileySINC (π • (t - τ))`. -/
theorem sinc_repker_multi (f : PaleyWienerSpace (piCube d)) (t : EuclideanSpace ℝ (Fin d)) :
    f t = ∫ τ : EuclideanSpace ℝ (Fin d),
      f τ * (baileySINC (Real.pi • (t - τ)) : ℂ) := by
  have h1 : f t = ⟪RKHS.scalarKer (PaleyWienerSpace (piCube d)) t, f⟫_ℂ :=
    (RKHS.inner_scalarKer_left t f).symm
  rw [h1, ← PaleyWienerSpace.inner_toLp, L2.inner_def]
  have hE : volume (piCube d) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  refine integral_congr_ae ?_
  filter_upwards [PaleyWienerSpace.coeFn_toLp_ae_eq_eval hE (RKHS.scalarKer _ t),
    PaleyWienerSpace.coeFn_toLp_ae_eq_eval hE f] with τ hτ1 hτ2
  rw [hτ1, hτ2, ← PaleyWienerSpace.coe_apply_eq_eval, ← PaleyWienerSpace.coe_apply_eq_eval,
    RCLike.inner_apply, scalarKer_piCube t τ, Complex.conj_ofReal]
  have hneg : baileySINC (Real.pi • (τ - t)) = baileySINC (Real.pi • (t - τ)) := by
    rw [show Real.pi • (τ - t) = -(Real.pi • (t - τ)) by rw [← smul_neg, neg_sub],
      baileySINC_neg]
  rw [hneg, mul_comm]

/-- 1D sinc reproducing kernel identity:
`f (e₀ t) = ∫ τ : ℝ, f (e₀ τ) * Real.sinc (π * (t - τ))`. -/
theorem sinc_repker (f : PaleyWienerSpace (piCube 1)) (t : ℝ) :
    f (EuclideanSpace.single 0 t) =
      ∫ τ : ℝ, f (EuclideanSpace.single 0 τ) * (Real.sinc (Real.pi * (t - τ)) : ℂ) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have he_eq : ∀ τ : ℝ, e τ = EuclideanSpace.single 0 τ := fun τ ↦ by
    ext i
    fin_cases i
    change ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ τ)).ofLp 0 =
      (EuclideanSpace.single (0 : Fin 1) τ).ofLp 0
    simp
  rw [sinc_repker_multi f (EuclideanSpace.single 0 t), ← he_mp.integral_comp']
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [he_eq τ]
  congr 1
  simp [baileySINC_apply, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, smul_eq_mul]

/-- Canonical Fourier orthonormal basis (`HilbertBasis`) of `L²([-π, π]^d)` given by
`n ↦ (2π)^{-d/2} • expRestrictLp (piCube d) (zLatticeVec n)`. -/
def piCube_exp_hilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume.restrict (piCube d))) :=
  HilbertBasis.mk
    (v := fun n : Fin d → ℤ ↦
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (zLatticeVec n))
    (by
      rw [orthonormal_iff_ite]
      intro n m
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
      have hinner : ⟪expRestrictLp (piCube d) (zLatticeVec n),
          expRestrictLp (piCube d) (zLatticeVec m)⟫_ℂ =
          ∫ ξ in piCube d,
            Complex.exp ((⟪zLatticeVec m - zLatticeVec n, ξ⟫_ℝ : ℂ) * Complex.I) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_expRestrictLp (piCube d) (zLatticeVec n),
          coeFn_expRestrictLp (piCube d) (zLatticeVec m)] with ξ hξn hξm
        rw [hξn, hξm, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_left, Complex.ofReal_sub]
        ring
      have hbailey := baileyFourier_indicator_piCube_exp (zLatticeVec m) (zLatticeVec n)
      rw [baileyFourier_apply] at hbailey
      have hbailey_int :
          (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
            ∫ ξ in piCube d,
              Complex.exp ((⟪zLatticeVec m - zLatticeVec n, ξ⟫_ℝ : ℂ) * Complex.I) =
            (baileySINC (Real.pi • (zLatticeVec n - zLatticeVec m)) : ℂ) := by
        have hint_eq :
            ∫ ξ in piCube d,
              Complex.exp ((⟪zLatticeVec m - zLatticeVec n, ξ⟫_ℝ : ℂ) * Complex.I) =
            ∫ ξ : EuclideanSpace ℝ (Fin d),
              Complex.exp (-((⟪zLatticeVec n, ξ⟫_ℝ : ℂ) * Complex.I)) *
                (piCube d).indicator
                  (fun ξ ↦ Complex.exp ((⟪zLatticeVec m, ξ⟫_ℝ : ℂ) * Complex.I)) ξ := by
          rw [← integral_indicator (measurableSet_piCube d)]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          by_cases hmem : ξ ∈ piCube d
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← Complex.exp_add]
            congr 1
            simp only [inner_sub_left, Complex.ofReal_sub]
            ring
          · simp [hmem]
        rw [hint_eq]
        simpa only [Complex.real_smul] using hbailey
      rw [hinner, hbailey_int, ← zLatticeVec_sub, baileySINC_pi_smul_zLatticeVec]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
        simp [hnm, hsub])
    (by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hrb0 := (isRieszBasis_expBasisLp_smul_iff (Ω := centeredCube d) (by simp) h2pi
        (fun n : Fin d → ℤ ↦ zLatticeVec n) 1 1).mpr (isRieszBasis_expBasisLp_centeredCube d)
      have hae : ((2 * Real.pi) • centeredCube d : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
          piCube d :=
        (piCubeIco_eq_smul_centeredCube d) ▸ (piCubeIco_ae_eq_piCube d)
      have hrb := (isRieszBasis_expBasisLp_congr_ae_iff
        (volume_smul_ne_top (by simp) (2 * Real.pi))
        (by rw [volume_piCube]; exact ENNReal.ofReal_ne_top) hae
        (fun n : Fin d → ℤ ↦ (2 * Real.pi)⁻¹ • zLatticeVec n)
        (|2 * Real.pi| ^ d * 1) (|2 * Real.pi| ^ d * 1)).mp hrb0
      have hd : Dense (Submodule.span ℂ
          (Set.range fun n : Fin d → ℤ ↦ expRestrictLp (piCube d) (zLatticeVec n)) :
          Set (Lp ℂ 2 (volume.restrict (piCube d)))) :=
        (InnerProductSpace.isRieszBasis_iff.mp hrb).2
      have hspan : Submodule.span ℂ (Set.range fun n : Fin d → ℤ ↦
          (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
            expRestrictLp (piCube d) (zLatticeVec n)) =
          Submodule.span ℂ
            (Set.range fun n : Fin d → ℤ ↦ expRestrictLp (piCube d) (zLatticeVec n)) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨n, rfl⟩
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
        · rintro _ ⟨n, rfl⟩
          have hne : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by positivity)
          have hmem := Submodule.smul_mem
            (Submodule.span ℂ (Set.range fun k : Fin d → ℤ ↦
              (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
                expRestrictLp (piCube d) (zLatticeVec k)))
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)⁻¹)
            (Submodule.subset_span ⟨n, rfl⟩)
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem
          exact hmem
      rw [hspan]
      intro x _
      exact SetLike.mem_coe.mp <| by
        rw [Submodule.topologicalClosure_coe, hd.closure_eq]
        exact Set.mem_univ _)

@[simp]
theorem piCube_exp_hilbertBasis_apply (d : ℕ) (n : Fin d → ℤ) :
    piCube_exp_hilbertBasis d n =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (zLatticeVec n) :=
  congrFun (HilbertBasis.coe_mk _ _) n

/-- Canonical orthonormal basis of `PW_{[-π, π]^d}` formed by the integer-shifted sinc kernels
`n ↦ sincShiftPW (zLatticeVec n)`. -/
def pwPiCube_sinc_hilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (PaleyWienerSpace (piCube d)) :=
  HilbertBasis.mk
    (v := fun n : Fin d → ℤ ↦
      baileyFourierRestrictIso (piCube d) (measurableSet_piCube d)
        (piCube_exp_hilbertBasis d n))
    (by
      rw [orthonormal_iff_ite]
      intro n m
      rw [(baileyFourierRestrictIso (piCube d) (measurableSet_piCube d)).inner_map_map]
      exact (orthonormal_iff_ite.mp (piCube_exp_hilbertBasis d).orthonormal) n m)
    (by
      let Φ := baileyFourierRestrictIso (piCube d) (measurableSet_piCube d)
      intro f _
      have hhas := (((piCube_exp_hilbertBasis d).hasSum_repr (Φ.symm f)).map Φ Φ.continuous)
      rw [Φ.apply_symm_apply] at hhas
      have hhas' : HasSum (fun n : Fin d → ℤ ↦
          ((piCube_exp_hilbertBasis d).repr (Φ.symm f) n) • Φ (piCube_exp_hilbertBasis d n)) f :=
        hhas.congr_fun fun n ↦ by dsimp only [Function.comp_def]; rw [map_smul]
      change f ∈ closure
        (Submodule.span ℂ (Set.range fun n : Fin d → ℤ ↦ Φ (piCube_exp_hilbertBasis d n)) :
          Set (PaleyWienerSpace (piCube d)))
      refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
      obtain ⟨s, hs⟩ := (hhas'.eventually hU).exists
      refine ⟨∑ n ∈ s, ((piCube_exp_hilbertBasis d).repr (Φ.symm f) n) •
        Φ (piCube_exp_hilbertBasis d n), hs, ?_⟩
      exact SetLike.mem_coe.mpr (Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)))

@[simp]
theorem pwPiCube_sinc_hilbertBasis_apply (d : ℕ) (n : Fin d → ℤ) :
    pwPiCube_sinc_hilbertBasis d n = sincShiftPW (zLatticeVec n) := by
  have hcoe : pwPiCube_sinc_hilbertBasis d n =
      baileyFourierRestrictIso (piCube d) (measurableSet_piCube d)
        (piCube_exp_hilbertBasis d n) := by
    rw [pwPiCube_sinc_hilbertBasis, HilbertBasis.coe_mk]
  rw [hcoe, baileyFourierRestrictIso_apply, piCube_exp_hilbertBasis_apply,
    map_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
  exact (scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube d) (zLatticeVec n)).symm

/-- Multidimensional WKS sampling theorem in `PW_{[-π, π]^d}` norm:
`HasSum (fun n ↦ f (zLatticeVec n) • sincShiftPW (zLatticeVec n)) f`. -/
theorem wks_sampling_hasSum_lp (f : PaleyWienerSpace (piCube d)) :
    HasSum (fun n : Fin d → ℤ ↦ f (zLatticeVec n) • sincShiftPW (zLatticeVec n)) f := by
  have hrepr := (pwPiCube_sinc_hilbertBasis d).hasSum_repr f
  refine hrepr.congr_fun fun n ↦ ?_
  rw [HilbertBasis.repr_apply_apply, pwPiCube_sinc_hilbertBasis_apply, sincShiftPW,
    RKHS.inner_scalarKer_left]

/-- Multidimensional WKS sampling theorem with uniform convergence on `ℝ^d`. -/
theorem wks_sampling_tendstoUniformly (f : PaleyWienerSpace (piCube d)) :
    TendstoUniformly
      (fun (F : Finset (Fin d → ℤ)) (t : EuclideanSpace ℝ (Fin d)) ↦
        ∑ n ∈ F, f (zLatticeVec n) * (baileySINC (Real.pi • (t - zLatticeVec n)) : ℂ))
      f.eval atTop := by
  have hE : volume (piCube d) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  have htu := PaleyWienerSpace.tendstoUniformly_of_tendsto hE (wks_sampling_hasSum_lp f)
  refine (tendstoUniformly_congr (Eventually.of_forall fun F ↦ funext fun t ↦ ?_)).mp htu
  dsimp only
  rw [← PaleyWienerSpace.coe_apply_eq_eval]
  let hclm := PaleyWienerSpace.evalCLM hE t
  calc (∑ n ∈ F, f (zLatticeVec n) • sincShiftPW (zLatticeVec n)) t
      = hclm (∑ n ∈ F, f (zLatticeVec n) • sincShiftPW (zLatticeVec n)) := by
          rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.evalCLM_apply]
    _ = ∑ n ∈ F, f (zLatticeVec n) * hclm (sincShiftPW (zLatticeVec n)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ n ∈ F, f (zLatticeVec n) * (baileySINC (Real.pi • (t - zLatticeVec n)) : ℂ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [PaleyWienerSpace.evalCLM_apply, ← PaleyWienerSpace.coe_apply_eq_eval,
          sincShiftPW_apply]

/-- 1D WKS sampling theorem on `PW_{[-π, π]}`: unconditional `PW_{[-π, π]}` convergence and
uniform convergence on `ℝ` of `∑' n : ℤ, f (e₀ n) * sinc (π * (t - n))`. -/
theorem wks_sampling_oneDim (f : PaleyWienerSpace (piCube 1)) :
    HasSum (fun n : ℤ ↦ f (EuclideanSpace.single 0 (n : ℝ)) •
        sincShiftPW (EuclideanSpace.single 0 (n : ℝ))) f ∧
      TendstoUniformly
        (fun (F : Finset ℤ) (t : ℝ) ↦
          ∑ n ∈ F, f (EuclideanSpace.single 0 (n : ℝ)) *
            (Real.sinc (Real.pi * (t - n)) : ℂ))
        (fun t ↦ f (EuclideanSpace.single 0 t)) atTop := by
  let σ : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hσ_vec : ∀ n : ℤ, zLatticeVec (σ n) = EuclideanSpace.single 0 (n : ℝ) := fun n ↦ by
    ext i
    fin_cases i
    change (σ n 0 : ℝ) = (EuclideanSpace.single (0 : Fin 1) (n : ℝ)).ofLp 0
    simp [σ, EuclideanSpace.single]
  have h1 : HasSum (fun n : ℤ ↦ f (EuclideanSpace.single 0 (n : ℝ)) •
      sincShiftPW (EuclideanSpace.single 0 (n : ℝ))) f := by
    have hs := (Equiv.hasSum_iff σ (f := fun k : Fin 1 → ℤ ↦
      f (zLatticeVec k) • sincShiftPW (zLatticeVec k))).mpr (wks_sampling_hasSum_lp f)
    exact hs.congr_fun fun n ↦ by dsimp only [Function.comp_def]; rw [hσ_vec n]
  have hE : volume (piCube 1) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  have h2 : TendstoUniformly
      (fun (F : Finset ℤ) (t : ℝ) ↦
        ∑ n ∈ F, f (EuclideanSpace.single 0 (n : ℝ)) * (Real.sinc (Real.pi * (t - n)) : ℂ))
      (fun t ↦ f (EuclideanSpace.single 0 t)) atTop := by
    have htu := (PaleyWienerSpace.tendstoUniformly_of_tendsto hE h1).comp
      (fun t : ℝ ↦ EuclideanSpace.single 0 t)
    refine (tendstoUniformly_congr (Eventually.of_forall fun F ↦ funext fun t ↦ ?_)).mp htu
    let hclm := PaleyWienerSpace.evalCLM hE (EuclideanSpace.single 0 t)
    dsimp only [Function.comp_def]
    rw [← PaleyWienerSpace.coe_apply_eq_eval]
    calc (∑ n ∈ F, f (EuclideanSpace.single 0 (n : ℝ)) •
            sincShiftPW (EuclideanSpace.single 0 (n : ℝ))) (EuclideanSpace.single 0 t)
        = hclm (∑ n ∈ F, f (EuclideanSpace.single 0 (n : ℝ)) •
            sincShiftPW (EuclideanSpace.single 0 (n : ℝ))) := by
            rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.evalCLM_apply]
      _ = ∑ n ∈ F, f (EuclideanSpace.single 0 (n : ℝ)) *
            (Real.sinc (Real.pi * (t - n)) : ℂ) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [PaleyWienerSpace.evalCLM_apply, ← PaleyWienerSpace.coe_apply_eq_eval,
            sincShiftPW_apply, baileySINC_apply, Fin.prod_univ_one]
          simp [PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, smul_eq_mul]
  exact ⟨h1, h2⟩

end RepKerAndWKS

/-! ### 4. Frames, Preframe & Frame Operators, Duals, and `PW_E` Sampling -/

section FramesAndSampling

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Biorthogonal dual Schauder basis theorem: if `v : ℕ → H` is a conditional Hilbert Schauder
basis of `H` and `(v, g)` is biorthogonal, then `(g, v)` is also a dual Hilbert Schauder basis
pair. -/
theorem biorthogonal_dual_schauder_basis [CompleteSpace H] {v g : ℕ → H}
    (hb : InnerProductSpace.IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v)
    (hbio : InnerProductSpace.IsBiorthogonal 𝕜 v g) :
    InnerProductSpace.IsDualHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) v g ∧
      InnerProductSpace.IsHilbertSchauderBasis 𝕜 (SummationFilter.conditional ℕ) g :=
  let hd := hb.isDualHilbertSchauderBasis_nat hbio
  ⟨hd, hd.isHilbertSchauderBasis⟩

/-- Unitary (linear-isometry) preservation of biorthogonality. -/
theorem biorthogonal_unitary_invariance {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v g : ι → H}
    (hbio : InnerProductSpace.IsBiorthogonal 𝕜 v g) (U : H →ₗᵢ[𝕜] H') :
    InnerProductSpace.IsBiorthogonal 𝕜 (fun i ↦ U (v i)) (fun i ↦ U (g i)) := by
  classical
  rw [InnerProductSpace.isBiorthogonal_iff_ite] at hbio ⊢
  intro i j
  rw [U.inner_map_map, hbio i j]

/-- Preframe/synthesis operator equivalences for frames: `v : ι → H` is a Hilbert frame iff its
synthesis operator `T : ℓ²(ι, 𝕜) →L[𝕜] H` exists and is surjective, equivalently `v` is Bessel
and its analysis operator `T^*` is an isomorphic embedding (bounded below). -/
theorem frame_preframe_equivalences [CompleteSpace H] {v : ι → H} :
    ((∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ↔
      ∃ T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H, Function.Surjective T ∧
        ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) ∧
    ((∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ↔
      ∃ (B : ℝ) (hv : InnerProductSpace.IsBesselFamily 𝕜 v B),
        ∃ A > 0, ∀ x : H, A * ‖x‖ ^ 2 ≤ ‖hv.analysisCLM x‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨A, B, hf⟩
      refine ⟨hf.isBesselFamily.synthesisCLM, ?_, hf.isBesselFamily.hasSum_synthesisCLM⟩
      exact hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
    · rintro ⟨T, hsurj, hsum⟩
      rw [InnerProductSpace.isHilbertFrame_iff_synthesis_surjective]
      refine ⟨fun c ↦ ⟨T c, hsum c⟩, fun x ↦ ?_⟩
      obtain ⟨c, hc⟩ := hsurj x
      exact ⟨c, hc ▸ hsum c⟩
  · constructor
    · rintro ⟨A, B, hf⟩
      obtain ⟨hA, _, hx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
      refine ⟨B, hf.isBesselFamily, A, hA, fun x ↦ ?_⟩
      rw [hf.isBesselFamily.norm_analysisCLM_apply_sq]
      exact (hx x).2.1
    · rintro ⟨B, hv, A, hA, hlow⟩
      refine ⟨min A (max B 1), max A (max B 1), InnerProductSpace.isHilbertFrame_iff.mpr
        ⟨lt_min hA (by positivity), le_max_iff.mpr (Or.inl (min_le_left _ _)), fun x ↦ ?_⟩⟩
      refine ⟨hv.summable x, ?_, ?_⟩
      · rw [← hv.norm_analysisCLM_apply_sq]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hlow x)
      · exact (hv.tsum_le x).trans
          (mul_le_mul_of_nonneg_right ((le_max_left B 1).trans (le_max_right _ _)) (sq_nonneg _))

/-- Frame operator and canonical dual frame properties: for an `(A, B)`-Hilbert frame `v`, the
frame operator `S = T^* ∘ T` (`hf.isBesselFamily.frameCLM`) is bounded, positive, self-adjoint,
satisfies `A ‖x‖² ≤ Re ⟪S x, x⟫ ≤ B ‖x‖²`, induces an invertible topological isomorphism
`hf.frameEquiv : H ≃L[𝕜] H`, yields the `(B⁻¹, A⁻¹)`-dual frame `hf.dualFamily`, and gives
unconditional dual reconstructions of every `x : H`. -/
theorem frame_operator_properties [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    ContinuousLinearMap.IsPositive hf.isBesselFamily.frameCLM ∧
      IsSelfAdjoint hf.isBesselFamily.frameCLM ∧
      (∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜 ∧
        RCLike.re ⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) ∧
      (∀ x : H, hf.frameEquiv x = hf.isBesselFamily.frameCLM x) ∧
      InnerProductSpace.IsHilbertFrame 𝕜 hf.dualFamily B⁻¹ A⁻¹ ∧
      (∀ x : H, HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x) ∧
      (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x) :=
  ⟨hf.isBesselFamily.isPositive_frameCLM, hf.isBesselFamily.isSelfAdjoint_frameCLM,
    fun x ↦ by
      rw [hf.isBesselFamily.re_inner_frameCLM_self]
      exact ((InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 x).2,
    fun x ↦ hf.frameEquiv_apply x, hf.isHilbertFrame_dualFamily,
    fun x ↦ hf.hasSum_inner_dualFamily_smul x, fun x ↦ hf.hasSum_inner_smul_dualFamily x⟩

/-- Sampling sequence `f_S := (f (S k))_k` along a sampling sequence `S : ι → X`. -/
def sampleSeq {X Y ι : Type*} (S : ι → X) (f : X → Y) : ι → Y :=
  fun k ↦ f (S k)

theorem sampleSeq_def {X Y ι : Type*} (S : ι → X) (f : X → Y) :
    sampleSeq S f = fun k ↦ f (S k) :=
  rfl

@[simp, grind =]
theorem sampleSeq_apply {X Y ι : Type*} (S : ι → X) (f : X → Y) (k : ι) :
    sampleSeq S f k = f (S k) :=
  rfl

/-- Sampling on a Bessel exponential family places `sampleSeq S f` in `ℓ²(ι, ℂ)`. -/
theorem sampleSeq_memℓp {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)] {S : ι → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ expRestrictLp E (S k)) B)
    (f : PaleyWienerSpace E) :
    Memℓp (sampleSeq S (fun t ↦ f t)) 2 := by
  let g := (baileyFourierRestrictEquiv E hE).symm f
  have hf_eq : f = baileyFourierRestrictEquiv E hE g :=
    ((baileyFourierRestrictEquiv E hE).apply_symm_apply f).symm
  have hinner : ∀ k : ι, sampleSeq S (fun t ↦ f t) k = ⟪expRestrictLp E (S k), g⟫_ℂ := fun k ↦ by
    rw [sampleSeq_apply, ← RKHS.inner_scalarKer_left (S k) f,
      scalarKer_eq_baileyFourierRestrictEquiv hE (S k)]
    conv_lhs => rw [hf_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE]
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  have hseq : sampleSeq S (fun t ↦ f t) = fun k ↦ ⟪expRestrictLp E (S k), g⟫_ℂ := funext hinner
  rw [hseq]
  exact hv.memℓp g

/-- Frame sampling bridge on `PW_E`: for any measurable finite-measure `E ⊆ ℝ^d`, if
`k ↦ expRestrictLp E (t k)` is an `((2π)^d A, (2π)^d B)`-frame for `L²(E)` with frame operator
`S`, then every `f ∈ PW_E` satisfies the sampling reconstruction
`f = ∑' k, f (t k) • baileyFourierRestrictEquiv E hE (S⁻¹ (expRestrictLp E (t k)))`. -/
theorem frame_sampling_pw {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)] {t : ι → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ expRestrictLp E (t k))
      ((2 * Real.pi) ^ d * A) ((2 * Real.pi) ^ d * B))
    (f : PaleyWienerSpace E) :
    HasSum (fun k : ι ↦ f (t k) • baileyFourierRestrictEquiv E hE (hf.dualFamily k)) f := by
  let g := (baileyFourierRestrictEquiv E hE).symm f
  have hf_eq : f = baileyFourierRestrictEquiv E hE g :=
    ((baileyFourierRestrictEquiv E hE).apply_symm_apply f).symm
  have h_sum_L2 : HasSum (fun k : ι ↦ f (t k) • hf.dualFamily k) g := by
    have hs := hf.hasSum_inner_smul_dualFamily g
    refine hs.congr_fun fun k ↦ ?_
    congr 1
    rw [← RKHS.inner_scalarKer_left (t k) f, scalarKer_eq_baileyFourierRestrictEquiv hE (t k)]
    conv_lhs => rw [hf_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE]
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  have h_map := h_sum_L2.map (baileyFourierRestrictEquiv E hE)
    (baileyFourierRestrictEquiv E hE).continuous
  rw [← hf_eq] at h_map
  exact h_map.congr_fun fun k ↦ by
    dsimp only [Function.comp_def]
    rw [map_smul]

/-- Equivalence between exponential frames in `L²([-π, π]^d)` and sinc-kernel frames in
`PW_{[-π, π]^d}`: `(expRestrictLp (piCube d) (t k))` is an `((2π)^d A, (2π)^d B)`-frame iff
`(sincShiftPW (t k))` is an `(A, B)`-frame for `PW_{[-π, π]^d}` (i.e., `t` is an
`(A, B)`-sampling family). -/
theorem frame_sampling_piCube {d : ℕ} (t : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ sincShiftPW (t k)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ expRestrictLp (piCube d) (t k))
        ((2 * Real.pi) ^ d * A) ((2 * Real.pi) ^ d * B) := by
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  let Φ := baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d)
  have h_inner_eq : ∀ (g : Lp ℂ 2 (volume.restrict (piCube d))) (k : ι),
      ⟪sincShiftPW (t k), Φ g⟫_ℂ = ⟪expRestrictLp (piCube d) (t k), g⟫_ℂ := fun g k ↦ by
    rw [sincShiftPW, RKHS.inner_scalarKer_left,
      ← RKHS.inner_scalarKer_left (t k) (Φ g),
      scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube d) (t k),
      inner_smul_left, inner_baileyFourierRestrictEquiv (measurableSet_piCube d),
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
      one_mul]
  have h_norm_eq : ∀ g : Lp ℂ 2 (volume.restrict (piCube d)),
      ‖Φ g‖ ^ 2 = (2 * Real.pi) ^ d * ‖g‖ ^ 2 := fun g ↦ by
    rw [norm_baileyFourierRestrictEquiv (measurableSet_piCube d) g, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by ring, Real.rpow_natCast]
  rw [InnerProductSpace.isHilbertFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  constructor
  · rintro ⟨hA, hAB, hf⟩
    refine ⟨mul_pos h2pi_pos hA, mul_le_mul_of_nonneg_left hAB h2pi_pos.le, fun g ↦ ?_⟩
    obtain ⟨hsum, hlow, hup⟩ := hf (Φ g)
    have hsum' : Summable (fun k ↦ ‖⟪expRestrictLp (piCube d) (t k), g⟫_ℂ‖ ^ 2) := by
      simpa only [h_inner_eq g] using hsum
    have htsum : (∑' k, ‖⟪expRestrictLp (piCube d) (t k), g⟫_ℂ‖ ^ 2) =
        ∑' k, ‖⟪sincShiftPW (t k), Φ g⟫_ℂ‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [h_inner_eq g k]
    refine ⟨hsum', ?_, ?_⟩
    · rw [htsum]
      calc ((2 * Real.pi) ^ d * A) * ‖g‖ ^ 2 = A * ((2 * Real.pi) ^ d * ‖g‖ ^ 2) := by ring
        _ = A * ‖Φ g‖ ^ 2 := by rw [h_norm_eq g]
        _ ≤ ∑' k, ‖⟪sincShiftPW (t k), Φ g⟫_ℂ‖ ^ 2 := hlow
    · rw [htsum]
      calc ∑' k, ‖⟪sincShiftPW (t k), Φ g⟫_ℂ‖ ^ 2 ≤ B * ‖Φ g‖ ^ 2 := hup
        _ = B * ((2 * Real.pi) ^ d * ‖g‖ ^ 2) := by rw [h_norm_eq g]
        _ = ((2 * Real.pi) ^ d * B) * ‖g‖ ^ 2 := by ring
  · rintro ⟨hA, hAB, hg⟩
    have hA' : 0 < A := pos_of_mul_pos_right hA h2pi_pos.le
    have hAB' : A ≤ B := le_of_mul_le_mul_left hAB h2pi_pos
    refine ⟨hA', hAB', fun f ↦ ?_⟩
    let g := Φ.symm f
    have hf_eq : f = Φ g := (Φ.apply_symm_apply f).symm
    obtain ⟨hsum, hlow, hup⟩ := hg g
    have hsum' : Summable (fun k ↦ ‖⟪sincShiftPW (t k), f⟫_ℂ‖ ^ 2) := by
      simpa only [hf_eq, h_inner_eq g] using hsum
    have htsum : (∑' k, ‖⟪sincShiftPW (t k), f⟫_ℂ‖ ^ 2) =
        ∑' k, ‖⟪expRestrictLp (piCube d) (t k), g⟫_ℂ‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [hf_eq, h_inner_eq g k]
    refine ⟨hsum', ?_, ?_⟩
    · rw [htsum, hf_eq]
      have h1 : A * ‖Φ g‖ ^ 2 = ((2 * Real.pi) ^ d * A) * ‖g‖ ^ 2 := by rw [h_norm_eq g]; ring
      rw [h1]
      exact hlow
    · rw [htsum, hf_eq]
      have h2 : B * ‖Φ g‖ ^ 2 = ((2 * Real.pi) ^ d * B) * ‖g‖ ^ 2 := by rw [h_norm_eq g]; ring
      rw [h2]
      exact hup

/-- Recovering the WKS sampling series from `frame_sampling_pw` at `t n = zLatticeVec n`. -/
theorem frame_sampling_recover_wks {d : ℕ} :
    let hf : InnerProductSpace.IsHilbertFrame ℂ
        (fun n : Fin d → ℤ ↦ expRestrictLp (piCube d) (zLatticeVec n))
        ((2 * Real.pi) ^ d * 1) ((2 * Real.pi) ^ d * 1) :=
      (frame_sampling_piCube (fun n : Fin d → ℤ ↦ zLatticeVec n) 1 1).mp <| by
        rw [← show (⇑(pwPiCube_sinc_hilbertBasis d)) = fun n : Fin d → ℤ ↦
            sincShiftPW (zLatticeVec n) from funext (pwPiCube_sinc_hilbertBasis_apply d)]
        exact InnerProductSpace.isParsevalFrame_iff.mp
          (pwPiCube_sinc_hilbertBasis d).isParsevalFrame
    ∀ n : Fin d → ℤ,
      baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d) (hf.dualFamily n) =
        sincShiftPW (zLatticeVec n) := by
  classical
  intro hf n
  have h1 : HasSum (fun k : Fin d → ℤ ↦
      (sincShiftPW (zLatticeVec n)) (zLatticeVec k) •
        baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d) (hf.dualFamily k))
      (sincShiftPW (zLatticeVec n)) :=
    frame_sampling_pw (measurableSet_piCube d) hf (sincShiftPW (zLatticeVec n))
  have hterm : ∀ k : Fin d → ℤ,
      (if k = n then
        baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d) (hf.dualFamily n)
      else 0) =
      (sincShiftPW (zLatticeVec n)) (zLatticeVec k) •
        baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d)
          (hf.dualFamily k) := fun k ↦ by
    rw [sincShiftPW_apply, ← zLatticeVec_sub, baileySINC_pi_smul_zLatticeVec]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hsub : k - n ≠ 0 := sub_ne_zero.mpr hkn
      simp [hkn, hsub]
  have h1' := h1.congr_fun hterm
  exact (hasSum_ite_eq n _).unique h1'

end FramesAndSampling

/-! ### 5. Exact Frames, Riesz Bases, Lorch's Theorem, and Counterexamples -/

section ExactFramesAndLorch

/-- An exact frame: a Hilbert frame that ceases to be a frame whenever any single element is
removed. -/
def IsExactFrame (𝕜 : Type*) [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (v : ι → H) : Prop :=
  (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ∧
    ∀ i : ι, ¬ ∃ A' B' : ℝ,
      InnerProductSpace.IsHilbertFrame 𝕜 (fun j : {j : ι // j ≠ i} ↦ v j.1) A' B'

theorem isExactFrame_def (𝕜 : Type*) [RCLike 𝕜] {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (v : ι → H) :
    IsExactFrame 𝕜 v =
      ((∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ∧
        ∀ i : ι, ¬ ∃ A' B' : ℝ,
          InnerProductSpace.IsHilbertFrame 𝕜 (fun j : {j : ι // j ≠ i} ↦ v j.1) A' B') :=
  rfl

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

@[simp, grind =]
theorem isExactFrame_iff {v : ι → H} :
    IsExactFrame 𝕜 v ↔
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ∧
        ∀ i : ι, ¬ ∃ A' B' : ℝ,
          InnerProductSpace.IsHilbertFrame 𝕜 (fun j : {j : ι // j ≠ i} ↦ v j.1) A' B' :=
  Iff.rfl

/-- Characterization of exact frames as minimal Hilbert frames (`v` is a frame and minimal). -/
theorem isExactFrame_iff_isHilbertFrame_and_isMinimalFamily [CompleteSpace H] {v : ι → H} :
    IsExactFrame 𝕜 v ↔
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B) ∧
        InnerProductSpace.IsMinimalFamily 𝕜 v := by
  classical
  constructor
  · rintro ⟨⟨A, B, hf⟩, hrem⟩
    refine ⟨⟨A, B, hf⟩, InnerProductSpace.isMinimalFamily_iff.mpr fun i hmem ↦ ?_⟩
    let y : H := hf.dualFamily i
    let w₁ : lp (fun _ : ι ↦ 𝕜) 2 := hf.isBesselFamily.analysisCLM y
    let c₀ : lp (fun _ : ι ↦ 𝕜) 2 := lp.single 2 i (1 : 𝕜)
    have hc₀_syn : hf.isBesselFamily.synthesisCLM c₀ = v i := by
      simp [c₀]
    have hw₁_eq : w₁ = hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM (v i) := by
      dsimp only [w₁, y]
      rw [InnerProductSpace.IsHilbertFrame.dualFamily_apply, hf.analysisCLM_dualFamily]
      rfl
    have hpyth := hf.norm_sq_eq_add_norm_sub_dual_sq hc₀_syn
    rw [← hw₁_eq, show ‖c₀‖ = 1 by simp [c₀], one_pow] at hpyth
    have hne : c₀ - w₁ ≠ 0 := by
      intro hzero
      have heq : c₀ = w₁ := sub_eq_zero.mp hzero
      have h_orth : ∀ x ∈ (Submodule.span 𝕜 (v '' {j : ι | j ≠ i})).topologicalClosure,
          ⟪x, y⟫_𝕜 = 0 := by
        have hcl : IsClosed {x : H | ⟪x, y⟫_𝕜 = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        have hsub : (Submodule.span 𝕜 (v '' {j : ι | j ≠ i}) : Set H) ⊆ {x : H | ⟪x, y⟫_𝕜 = 0} := by
          intro x hx
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb ↦ by
              change ⟪a, y⟫_𝕜 = 0 at ha; change ⟪b, y⟫_𝕜 = 0 at hb
              change ⟪a + b, y⟫_𝕜 = 0; rw [inner_add_left, ha, hb, add_zero])
            (fun r a _ ha ↦ by
              change ⟪a, y⟫_𝕜 = 0 at ha
              change ⟪r • a, y⟫_𝕜 = 0; rw [inner_smul_left, ha, mul_zero]) hx
          rintro _ ⟨j, hj, rfl⟩
          have hj' : j ≠ i := hj
          have hj1 : c₀ j = w₁ j := congrArg (fun u : lp (fun _ : ι ↦ 𝕜) 2 ↦ (u : ι → 𝕜) j) heq
          have hjc : c₀ j = 0 := by simp [c₀, lp.single_apply, hj']
          have hjw : w₁ j = ⟪v j, y⟫_𝕜 := by
            dsimp only [w₁]
            rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply]
          change ⟪v j, y⟫_𝕜 = 0
          rw [← hjw, ← hj1, hjc]
        exact fun x hx ↦ closure_minimal hsub hcl hx
      have hvi_zero : ⟪v i, y⟫_𝕜 = 0 := h_orth (v i) hmem
      have hi1 : c₀ i = w₁ i := congrArg (fun u : lp (fun _ : ι ↦ 𝕜) 2 ↦ (u : ι → 𝕜) i) heq
      have hic : c₀ i = 1 := by simp [c₀]
      have hiw : w₁ i = ⟪v i, y⟫_𝕜 := by
        dsimp only [w₁]
        rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply]
      rw [← hiw, ← hi1, hic] at hvi_zero
      exact one_ne_zero hvi_zero
    have hw₁_lt : ‖w₁‖ ^ 2 < 1 := by
      have hpos : 0 < ‖c₀ - w₁‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne)
      linarith
    have hcs_x : ∀ x : H, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ ‖w₁‖ ^ 2 * ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
      intro x
      let w₂ : lp (fun _ : ι ↦ 𝕜) 2 := hf.isBesselFamily.analysisCLM x
      have h_in : ⟪w₁, w₂⟫_𝕜 = ⟪v i, x⟫_𝕜 := by
        dsimp only [w₁, w₂]
        rw [← hf.isBesselFamily.inner_frameCLM_left y x,
          show hf.isBesselFamily.frameCLM y = v i by
            dsimp only [y]; rw [InnerProductSpace.IsHilbertFrame.dualFamily_apply,
              hf.frameCLM_frameEquiv_symm]]
      have hle : ‖⟪w₁, w₂⟫_𝕜‖ ≤ ‖w₁‖ * ‖w₂‖ := norm_inner_le_norm w₁ w₂
      rw [h_in] at hle
      calc ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ (‖w₁‖ * ‖w₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := mul_pow _ _ _
        _ = ‖w₁‖ ^ 2 * ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 :=
            congrArg (‖w₁‖ ^ 2 * ·) (hf.isBesselFamily.norm_analysisCLM_apply_sq x)
    let δ : ℝ := 1 - ‖w₁‖ ^ 2
    have hδ : 0 < δ := sub_pos.mpr hw₁_lt
    have hδ_le : δ ≤ 1 := sub_le_self 1 (sq_nonneg _)
    obtain ⟨hA, hAB, hxf⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
    refine hrem i ⟨δ * A, B, InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨mul_pos hδ hA, (mul_le_of_le_one_left hA.le hδ_le).trans hAB, fun x ↦ ?_⟩⟩
    have hsum_full := (hxf x).1
    have hsum_sub : Summable (fun j : {j : ι // j ≠ i} ↦ ‖⟪v j.1, x⟫_𝕜‖ ^ 2) :=
      hsum_full.subtype (fun j : ι ↦ j ≠ i)
    have hsplit : (∑' j : {j : ι // j ≠ i}, ‖⟪v j.1, x⟫_𝕜‖ ^ 2) + ‖⟪v i, x⟫_𝕜‖ ^ 2 =
        ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
      have hs := hsum_full.tsum_subtype_add_tsum_subtype_compl (s := {j : ι | j ≠ i})
      have hcompl : {j : ι | j ≠ i}ᶜ = {i} := by ext j; simp
      rw [hcompl] at hs
      have hsing : (∑' x_1 : ↑({i} : Set ι), ‖⟪v x_1.1, x⟫_𝕜‖ ^ 2) = ‖⟪v i, x⟫_𝕜‖ ^ 2 :=
        (tsum_fintype _).trans (by simp)
      rw [hsing] at hs
      change (∑' j : ↑{j : ι | j ≠ i}, ‖⟪v j.1, x⟫_𝕜‖ ^ 2) + ‖⟪v i, x⟫_𝕜‖ ^ 2 = _
      exact hs
    refine ⟨hsum_sub, ?_, ?_⟩
    · have h1 : (∑' j : {j : ι // j ≠ i}, ‖⟪v j.1, x⟫_𝕜‖ ^ 2) =
          (∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2) - ‖⟪v i, x⟫_𝕜‖ ^ 2 := eq_sub_of_add_eq hsplit
      rw [h1]
      calc (δ * A) * ‖x‖ ^ 2 = δ * (A * ‖x‖ ^ 2) := by ring
        _ ≤ δ * ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 := mul_le_mul_of_nonneg_left (hxf x).2.1 hδ.le
        _ = (∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2) - ‖w₁‖ ^ 2 * ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by
            dsimp only [δ]; ring
        _ ≤ (∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2) - ‖⟪v i, x⟫_𝕜‖ ^ 2 :=
            sub_le_sub_left (hcs_x x) _
    · calc (∑' j : {j : ι // j ≠ i}, ‖⟪v j.1, x⟫_𝕜‖ ^ 2)
          ≤ ∑' j : ι, ‖⟪v j, x⟫_𝕜‖ ^ 2 := by linarith [sq_nonneg ‖⟪v i, x⟫_𝕜‖]
        _ ≤ B * ‖x‖ ^ 2 := (hxf x).2.2
  · rintro ⟨⟨A, B, hf⟩, hm⟩
    refine ⟨⟨A, B, hf⟩, fun i ⟨A', B', hrem⟩ ↦ ?_⟩
    have hd := hrem.dense_span_range
    have hrng : Set.range (fun j : {j : ι // j ≠ i} ↦ v j.1) = v '' {j : ι | j ≠ i} := by
      ext x; simp
    rw [hrng] at hd
    exact (InnerProductSpace.isMinimalFamily_iff.mp hm) i <| SetLike.mem_coe.mp <| by
      rw [Submodule.topologicalClosure_coe, hd.closure_eq]
      exact Set.mem_univ _

/-- Exact frames and Riesz bases coincide. -/
theorem isExactFrame_iff_exists_isRieszBasis [CompleteSpace H] {v : ι → H} :
    IsExactFrame 𝕜 v ↔ ∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 v A B := by
  rw [isExactFrame_iff_isHilbertFrame_and_isMinimalFamily]
  constructor
  · rintro ⟨⟨A, B, hf⟩, hm⟩
    exact ⟨A, B, InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mpr ⟨hf, hm⟩⟩
  · rintro ⟨A, B, hrb⟩
    obtain ⟨hf, hm⟩ := InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp hrb
    exact ⟨⟨A, B, hf⟩, hm⟩

private def signBool (𝕜 : Type*) [Ring 𝕜] (b : Bool) : 𝕜 :=
  if b then 1 else -1

@[simp]
private lemma signBool_true (𝕜 : Type*) [Ring 𝕜] : signBool 𝕜 true = 1 := rfl

@[simp]
private lemma signBool_false (𝕜 : Type*) [Ring 𝕜] : signBool 𝕜 false = -1 := rfl

private lemma norm_add_sq_add_neg_add_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (w u : F) :
    ‖w + u‖ ^ 2 + ‖(-w) + u‖ ^ 2 = 2 * (‖w‖ ^ 2 + ‖u‖ ^ 2) := by
  have h1 := norm_add_sq (𝕜 := 𝕜) w u
  have h2 := norm_sub_sq (𝕜 := 𝕜) u w
  have hsymm : RCLike.re ⟪u, w⟫_𝕜 = RCLike.re ⟪w, u⟫_𝕜 := inner_re_symm (𝕜 := 𝕜) u w
  rw [show (-w) + u = u - w by abel]
  linarith

private lemma rademacher_sum_sq_fin {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    ∀ (n : ℕ) (y : Fin n → F),
      ∑ ε : Fin n → Bool, ‖∑ j : Fin n, signBool 𝕜 (ε j) • y j‖ ^ 2 =
        (2 : ℝ) ^ n * ∑ j : Fin n, ‖y j‖ ^ 2
  | 0, y => by simp
  | n + 1, y => by
      let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun ε ↦ (ε 0, fun j ↦ ε j.succ)
          left_inv := fun ⟨b, ε'⟩ ↦ Prod.ext rfl (funext fun j ↦ by simp)
          right_inv := fun ε ↦ by
            ext i
            refine Fin.cases (by simp) (fun j ↦ by simp) i }
      rw [← Fintype.sum_equiv e _
        (fun ε ↦ ‖∑ j : Fin (n + 1), signBool 𝕜 (ε j) • y j‖ ^ 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ ε' : Fin n → Bool,
          ‖∑ j : Fin (n + 1), signBool 𝕜 (e (true, ε') j) • y j‖ ^ 2 +
            ‖∑ j : Fin (n + 1), signBool 𝕜 (e (false, ε') j) • y j‖ ^ 2 =
          2 * (‖y 0‖ ^ 2 + ‖∑ j : Fin n, signBool 𝕜 (ε' j) • y j.succ‖ ^ 2) := fun ε' ↦ by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, signBool_true,
          signBool_false, one_smul, neg_one_smul]
        exact norm_add_sq_add_neg_add_sq (𝕜 := 𝕜) (y 0)
          (∑ j : Fin n, signBool 𝕜 (ε' j) • y j.succ)
      have hsplit : (∑ ε' : Fin n → Bool,
            ‖∑ j : Fin (n + 1), signBool 𝕜 (e (true, ε') j) • y j‖ ^ 2) +
          (∑ ε' : Fin n → Bool,
            ‖∑ j : Fin (n + 1), signBool 𝕜 (e (false, ε') j) • y j‖ ^ 2) =
          ∑ ε' : Fin n → Bool,
            2 * (‖y 0‖ ^ 2 + ‖∑ j : Fin n, signBool 𝕜 (ε' j) • y j.succ‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ε' _ ↦ hterm ε'
      rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
        rademacher_sum_sq_fin n (fun j ↦ y j.succ), Fin.sum_univ_succ]
      push_cast
      ring

/-- **Lorch's theorem** (sharp form): a family `v : ι → H` in a complete Hilbert space is a Riesz
basis (equivalently, an exact frame) if and only if `v` is an unconditional Schauder basis of `H`
whose norms are bounded away from `0` and `∞`. -/
theorem exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis [CompleteSpace H] {v : ι → H} :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 v A B) ↔
      ∃ b : UnconditionalSchauderBasis ι 𝕜 H, (⇑b = v) ∧
        ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ ∀ i : ι, p ≤ ‖v i‖ ∧ ‖v i‖ ≤ q := by
  classical
  constructor
  · rintro ⟨A, B, hrb⟩
    have hsb := hrb.isHilbertSchauderBasis (L := SummationFilter.unconditional ι)
    obtain ⟨b, hb_eq⟩ := InnerProductSpace.isHilbertSchauderBasis_iff_exists_generalSchauderBasis.mp
      hsb
    obtain ⟨p, q, hp, hpq, hpq_bound⟩ := hrb.exists_pos_lt_norm_lt
    refine ⟨b, hb_eq, p, q, hp, hpq.le, fun i ↦ ⟨(hpq_bound i).1.le, (hpq_bound i).2.le⟩⟩
  · rintro ⟨b, rfl, p, q, hp, hpq, hnorm⟩
    let K : ℝ := max (4 * (b.nnNormProjBound : ℝ)) 1
    have hK_pos : 0 < K := by positivity
    have hK_one : 1 ≤ K := le_max_right _ _
    have hK_mul : 4 * (b.nnNormProjBound : ℝ) ≤ K := le_max_left _ _
    have hA_pos : 0 < (p / K) ^ 2 := by positivity
    have hAB : (p / K) ^ 2 ≤ (K * q) ^ 2 := by
      have hpK_le : p / K ≤ p := div_le_self hp.le hK_one
      have hq_le : q ≤ K * q := le_mul_of_one_le_left (hp.trans_le hpq).le hK_one
      exact pow_le_pow_left₀ (by positivity) (hpK_le.trans (hpq.trans hq_le)) 2
    refine ⟨(p / K) ^ 2, (K * q) ^ 2, InnerProductSpace.isRieszBasis_iff.mpr
      ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun s c ↦ ?_⟩,
        b.dense_span⟩⟩
    let e : s ≃ Fin s.card := s.equivFin
    let y : Fin s.card → H := fun j ↦ c (e.symm j).1 • b (e.symm j).1
    have hradem : ∑ ε : Fin s.card → Bool, ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ^ 2 =
        (2 : ℝ) ^ s.card * ∑ i ∈ s, ‖c i‖ ^ 2 * ‖b i‖ ^ 2 := by
      rw [rademacher_sum_sq_fin s.card y]
      congr 1
      rw [Fintype.sum_equiv e.symm _ (fun i : s ↦ ‖c i.1 • b i.1‖ ^ 2) (fun _ ↦ rfl),
        Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ ‖c i • b i‖ ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, mul_pow]
    have h_mult_bounds : ∀ ε : Fin s.card → Bool,
        K⁻¹ * ‖∑ i ∈ s, c i • b i‖ ≤ ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ∧
          ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ≤ K * ‖∑ i ∈ s, c i • b i‖ := by
      intro ε
      let fε : ι → 𝕜 := fun i ↦ if hi : i ∈ s then signBool 𝕜 (ε (e ⟨i, hi⟩)) else 1
      have hfε_mem : Memℓp fε ⊤ := memℓp_infty ⟨1, by
        rintro _ ⟨i, rfl⟩
        dsimp only [fε]
        split_ifs with hi
        · cases ε (e ⟨i, hi⟩) <;> simp
        · simp⟩
      let aε : ℓ^∞(ι, 𝕜) := ⟨fε, hfε_mem⟩
      have haε_norm : ‖aε‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
        change ‖fε i‖ ≤ 1
        dsimp only [fε]
        split_ifs with hi
        · cases ε (e ⟨i, hi⟩) <;> simp
        · simp
      have haε_sq : aε * aε = 1 := by
        ext i
        rw [lp.infty_coeFn_mul, Pi.mul_apply, lp.infty_coeFn_one]
        change fε i * fε i = 1
        dsimp only [fε]
        split_ifs with hi
        · cases ε (e ⟨i, hi⟩) <;> simp
        · simp
      have hM_norm : ‖b.multiplier aε‖ ≤ K :=
        (b.norm_multiplier_le aε).trans
          ((mul_le_of_le_one_right (by positivity) haε_norm).trans hK_mul)
      let x₀ : H := ∑ i ∈ s, c i • b i
      let zε : H := ∑ j : Fin s.card, signBool 𝕜 (ε j) • y j
      have hMz : b.multiplier aε x₀ = zε := by
        dsimp only [x₀]
        rw [map_sum]
        have hsum_s : ∑ i ∈ s, b.multiplier aε (c i • b i) =
            ∑ i : s, (signBool 𝕜 (ε (e i)) * c i.1) • b i.1 := by
          rw [← Finset.sum_attach s (fun i ↦ b.multiplier aε (c i • b i))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, b.multiplier_apply_basis, smul_smul]
          congr 1
          change c i.1 * fε i.1 = signBool 𝕜 (ε (e i)) * c i.1
          simp [fε, i.2, mul_comm]
        rw [hsum_s]
        exact (Fintype.sum_equiv e.symm (fun j : Fin s.card ↦ signBool 𝕜 (ε j) • y j)
          (fun i : s ↦ (signBool 𝕜 (ε (e i)) * c i.1) • b i.1) fun j ↦ by
            dsimp only [y]
            rw [Equiv.apply_symm_apply, smul_smul]).symm
      have hMx : b.multiplier aε zε = x₀ := by
        rw [← hMz, ← ContinuousLinearMap.comp_apply, ← b.multiplier_mul, haε_sq, b.multiplier_one,
          ContinuousLinearMap.id_apply]
      refine ⟨?_, ?_⟩
      · have h1 : ‖x₀‖ ≤ K * ‖zε‖ := by
          calc ‖x₀‖ = ‖b.multiplier aε zε‖ := by rw [hMx]
            _ ≤ ‖b.multiplier aε‖ * ‖zε‖ := (b.multiplier aε).le_opNorm zε
            _ ≤ K * ‖zε‖ := mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _)
        exact (inv_mul_le_iff₀ hK_pos).mpr h1
      · calc ‖zε‖ = ‖b.multiplier aε x₀‖ := by rw [hMz]
          _ ≤ ‖b.multiplier aε‖ * ‖x₀‖ := (b.multiplier aε).le_opNorm x₀
          _ ≤ K * ‖x₀‖ := mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _)
    have h2pow : (0 : ℝ) < (2 : ℝ) ^ s.card := by positivity
    have h_low_sum : (2 : ℝ) ^ s.card * (K⁻¹ * ‖∑ i ∈ s, c i • b i‖) ^ 2 ≤
        ∑ ε : Fin s.card → Bool, ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ^ 2 := by
      calc (2 : ℝ) ^ s.card * (K⁻¹ * ‖∑ i ∈ s, c i • b i‖) ^ 2
          = ∑ _ε : Fin s.card → Bool, (K⁻¹ * ‖∑ i ∈ s, c i • b i‖) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ε : Fin s.card → Bool, ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ^ 2 :=
              Finset.sum_le_sum fun ε _ ↦
                pow_le_pow_left₀ (by positivity) (h_mult_bounds ε).1 2
    have h_up_sum : ∑ ε : Fin s.card → Bool, ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ^ 2 ≤
        (2 : ℝ) ^ s.card * (K * ‖∑ i ∈ s, c i • b i‖) ^ 2 := by
      calc ∑ ε : Fin s.card → Bool, ‖∑ j : Fin s.card, signBool 𝕜 (ε j) • y j‖ ^ 2
          ≤ ∑ _ε : Fin s.card → Bool, (K * ‖∑ i ∈ s, c i • b i‖) ^ 2 :=
              Finset.sum_le_sum fun ε _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (h_mult_bounds ε).2 2
        _ = (2 : ℝ) ^ s.card * (K * ‖∑ i ∈ s, c i • b i‖) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    rw [hradem] at h_low_sum h_up_sum
    have h_low_cancel : (K⁻¹ * ‖∑ i ∈ s, c i • b i‖) ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * ‖b i‖ ^ 2 :=
      le_of_mul_le_mul_left h_low_sum h2pow
    have h_up_cancel : ∑ i ∈ s, ‖c i‖ ^ 2 * ‖b i‖ ^ 2 ≤ (K * ‖∑ i ∈ s, c i • b i‖) ^ 2 :=
      le_of_mul_le_mul_left h_up_sum h2pow
    refine ⟨?_, ?_⟩
    · have h1 : p ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * ‖b i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_comm (p ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (hnorm i).1 2) (sq_nonneg _)
      have h2 := h1.trans h_up_cancel
      rw [mul_pow] at h2
      have hKsq : 0 < K ^ 2 := by positivity
      calc (p / K) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 = (K ^ 2)⁻¹ * (p ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2) := by
            ring
        _ ≤ (K ^ 2)⁻¹ * (K ^ 2 * ‖∑ i ∈ s, c i • b i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hKsq.le)
        _ = ‖∑ i ∈ s, c i • b i‖ ^ 2 := inv_mul_cancel_left₀ hKsq.ne' _
    · have h1 : ∑ i ∈ s, ‖c i‖ ^ 2 * ‖b i‖ ^ 2 ≤ q ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_comm (q ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm i).2 2)
          (sq_nonneg _)
      have h2 := h_low_cancel.trans h1
      rw [mul_pow, inv_pow] at h2
      have hKsq : 0 < K ^ 2 := by positivity
      calc ‖∑ i ∈ s, c i • b i‖ ^ 2
          = K ^ 2 * ((K ^ 2)⁻¹ * ‖∑ i ∈ s, c i • b i‖ ^ 2) :=
            (mul_inv_cancel_left₀ hKsq.ne' _).symm
        _ ≤ K ^ 2 * (q ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hKsq.le
        _ = (K * q) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring

/-- Lower-unbounded counterexample: `n ↦ (n + 1)⁻¹ • lp.single 2 n 1` is an unconditional
Schauder basis of `ℓ²(ℕ, ℂ)` that is neither a Riesz basis nor an exact frame. -/
def unboundedUnconditionalBasis : UnconditionalSchauderBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  basis n := (((n + 1 : ℂ))⁻¹) • lp.single 2 n (1 : ℂ)
  coord n := (n + 1 : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
  ortho i j := by
    have hne : (i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    have hev : lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) =
        Pi.single (M := fun _ : ℕ ↦ ℂ) j (1 : ℂ) i := by
      change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) : ℕ → ℂ) i = _
      rw [lp.single_apply]
    rw [hev]
    by_cases hij : i = j
    · subst hij; simp [hne]
    · simp [hij]
  expansion x := by
    have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) h2 x
    refine hs.congr_fun fun n ↦ ?_
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change ((n + 1 : ℂ) * x n) • (((n + 1 : ℂ))⁻¹ •
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n)
    rw [smul_smul, mul_assoc, mul_comm (x n), ← mul_assoc, mul_inv_cancel₀ hne, one_mul,
      ← lp.single_smul, smul_eq_mul, mul_one]

@[simp]
theorem unboundedUnconditionalBasis_apply (n : ℕ) :
    unboundedUnconditionalBasis n = (((n + 1 : ℂ))⁻¹) • lp.single 2 n (1 : ℂ) :=
  rfl

theorem unboundedUnconditionalBasis_not_isRieszBasis (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (⇑unboundedUnconditionalBasis) A B := by
  intro hrb
  have hlow : ∀ n : ℕ, √A ≤ ‖unboundedUnconditionalBasis n‖ :=
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1.sqrt_le_norm
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1).1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hA)
  have hle := hlow N
  have hnorm : ‖unboundedUnconditionalBasis N‖ = 1 / ((N : ℝ) + 1) := by
    rw [unboundedUnconditionalBasis_apply, norm_smul, lp.norm_single (by norm_num), norm_one,
      mul_one, norm_inv]
    have hnat : ‖(N + 1 : ℂ)‖ = (N : ℝ) + 1 := by
      rw [show (N + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hnat, one_div]
  rw [hnorm] at hle
  linarith

theorem unboundedUnconditionalBasis_not_isExactFrame :
    ¬ IsExactFrame ℂ (⇑unboundedUnconditionalBasis) := fun hex ↦
  let ⟨A, B, hrb⟩ := isExactFrame_iff_exists_isRieszBasis.mp hex
  unboundedUnconditionalBasis_not_isRieszBasis A B hrb

/-- Upper-unbounded counterexample: `n ↦ (n + 1) • lp.single 2 n 1` is an unconditional
Schauder basis of `ℓ²(ℕ, ℂ)` that is neither a Riesz basis nor an exact frame. -/
def upperUnboundedUnconditionalBasis :
    UnconditionalSchauderBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  basis n := (n + 1 : ℂ) • lp.single 2 n (1 : ℂ)
  coord n := (((n + 1 : ℂ))⁻¹) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
  ortho i j := by
    have hne : (i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    have hev : lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) =
        Pi.single (M := fun _ : ℕ ↦ ℂ) j (1 : ℂ) i := by
      change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ) : ℕ → ℂ) i = _
      rw [lp.single_apply]
    rw [hev]
    by_cases hij : i = j
    · subst hij; simp [hne]
    · simp [hij]
  expansion x := by
    have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) h2 x
    refine hs.congr_fun fun n ↦ ?_
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change ((((n + 1 : ℂ))⁻¹ * x n)) • ((n + 1 : ℂ) •
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n)
    rw [smul_smul, mul_assoc, mul_comm (x n), ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      ← lp.single_smul, smul_eq_mul, mul_one]

@[simp]
theorem upperUnboundedUnconditionalBasis_apply (n : ℕ) :
    upperUnboundedUnconditionalBasis n = (n + 1 : ℂ) • lp.single 2 n (1 : ℂ) :=
  rfl

theorem upperUnboundedUnconditionalBasis_not_isRieszBasis (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (⇑upperUnboundedUnconditionalBasis) A B := by
  intro hrb
  have hup : ∀ n : ℕ, ‖upperUnboundedUnconditionalBasis n‖ ≤ √B :=
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1.norm_le_sqrt
  obtain ⟨N, hN⟩ := exists_nat_gt (√B)
  have hle := hup N
  have hnorm : ‖upperUnboundedUnconditionalBasis N‖ = (N : ℝ) + 1 := by
    rw [upperUnboundedUnconditionalBasis_apply, norm_smul, lp.norm_single (by norm_num), norm_one,
      mul_one]
    rw [show (N + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm] at hle
  linarith

theorem upperUnboundedUnconditionalBasis_not_isExactFrame :
    ¬ IsExactFrame ℂ (⇑upperUnboundedUnconditionalBasis) := fun hex ↦
  let ⟨A, B, hrb⟩ := isExactFrame_iff_exists_isRieszBasis.mp hex
  upperUnboundedUnconditionalBasis_not_isRieszBasis A B hrb

end ExactFramesAndLorch

/-! ### 6. Uniform Separation and Non-Vacuity Witnesses -/

section UniformSeparationAndWitnesses

/-- A subset `S ⊆ X` of a metric space is uniformly separated if there is `δ > 0` such that
`δ ≤ dist x y` for all distinct `x, y ∈ S`. -/
def IsUniformlySeparated {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  Metric.IsUniformlyDiscrete S

theorem isUniformlySeparated_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    IsUniformlySeparated S = Metric.IsUniformlyDiscrete S :=
  rfl

@[simp, grind =]
theorem isUniformlySeparated_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    IsUniformlySeparated S ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y := by
  simp only [IsUniformlySeparated, Metric.isUniformlyDiscrete_iff]

/-- Equivalence with `0 < sInf {r | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = dist x y}` whenever `S` has
at least two distinct elements. -/
theorem isUniformlySeparated_iff_sInf_pos {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hne : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) :
    IsUniformlySeparated S ↔ 0 < sInf {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = dist x y} := by
  let D : Set ℝ := {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = dist x y}
  have hD_nonempty : D.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    exact ⟨dist x y, x, hx, y, hy, hxy, rfl⟩
  have hD_bdd : BddBelow D := ⟨0, by rintro r ⟨x, _, y, _, _, rfl⟩; exact dist_nonneg⟩
  rw [isUniformlySeparated_iff]
  constructor
  · rintro ⟨δ, hδ, hdist⟩
    refine lt_of_lt_of_le hδ (le_csInf hD_nonempty ?_)
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact hdist x hx y hy hxy
  · intro hinf
    refine ⟨sInf D, hinf, fun x hx y hy hxy ↦ csInf_le hD_bdd ⟨x, hx, y, hy, hxy, rfl⟩⟩

/-- Non-vacuity witness: `Set.range (zLatticeVec (d := d))` is uniformly separated in
`EuclideanSpace ℝ (Fin d)`. -/
theorem zLatticeVec_isUniformlySeparated (d : ℕ) :
    IsUniformlySeparated (Set.range (zLatticeVec (d := d))) :=
  ⟨1, isUniformlyDiscreteWith_zLattice_range d⟩

/-- Non-vacuity witness: `PW_{[-π, π]^d}` is nontrivial (`sincShiftPW 0 ≠ 0`). -/
theorem piCube_pw_nontrivial (d : ℕ) : Nontrivial (PaleyWienerSpace (piCube d)) := by
  refine ⟨⟨sincShiftPW 0, 0, fun h ↦ ?_⟩⟩
  have hev := congrArg (fun f : PaleyWienerSpace (piCube d) ↦ f 0) h
  rw [sincShiftPW_apply, sub_zero, smul_zero, baileySINC_zero, Complex.ofReal_one,
    PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.eval_zero] at hev
  exact one_ne_zero hev

end UniformSeparationAndWitnesses

end Papers.arxiv_1009_2043
