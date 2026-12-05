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

public import PaperLib.Analysis.Fourier.BeurlingFrame.Sampling
public import PaperLib.Analysis.Fourier.BeurlingFrame.Witnesses
public import Papers.arxiv_1009_2043.Section3a

import Mathlib.Basic.Denumerable

/-!
# Section 3 (Part 2): The Multidimensional Oversampling Theorem and Non-Oversampling Theorem

Formalizes the main sampling reconstruction theorems of Section 3 (`\label{S:2}`, lines 244–451)
of Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
Frames*, `arXiv:1009.2043`, under standard Lean axioms.

## Main declarations

* Dual-frame Gram operator `B` on `ℓ²(ι, 𝕜)` and sample sequences:
  `Papers.«arxiv-1009.2043».frameDualGramEntry`,
  `Papers.«arxiv-1009.2043».frameDualGramCLM`,
  `Papers.«arxiv-1009.2043».isUnit_frameDualGramCLM_iff_exists_isRieszBasis`,
  `Papers.«arxiv-1009.2043».sampleSeqLp`.
* Multidimensional oversampling theorem (`\label{main}`, `\label{biggie}`, `\label{convenient}`),
  non-oversampling `PW_{[-π, π]^d}` frame theorem (`\label{hmm}`, `\label{nonoversampling}`),
  and Beurling lattice non-vacuity witness:
  `Papers.«arxiv-1009.2043».multidimensional_oversampling_theorem`,
  `Papers.«arxiv-1009.2043».nonoversampling_piCube_theorem`,
  `Papers.«arxiv-1009.2043».beurlingSeparationRadius`,
  `Papers.«arxiv-1009.2043».beurlingCoveringRadius`,
  `Papers.«arxiv-1009.2043».beurling_multidimensional_frame_theorem`,
  `Papers.«arxiv-1009.2043».beurling_multidimensional_frame_theorem_radii`,
  `Papers.«arxiv-1009.2043».beurling_lattice_oversampling_witness`.

## Source correspondence

From `main.tex`, Section 3 (`\label{S:2}`, lines 244–451):

* Theorem 3.1 (`\label{main}`, equations `\label{biggie}` and `\label{convenient}`, lines
  244–388): `frameDualGramEntry`, `frameDualGramCLM`,
  `isUnit_frameDualGramCLM_iff_exists_isRieszBasis`, `multidimensional_oversampling_theorem`.
* Theorem 3.3 (`\label{hmm}`, equation `\label{nonoversampling}`, lines 424–437):
  `nonoversampling_piCube_theorem`.
* Beurling's Theorem 3.4 and lattice witness (lines 441–450):
  `beurlingSeparationRadius`, `beurlingCoveringRadius`,
  `beurling_multidimensional_frame_theorem`, `beurling_multidimensional_frame_theorem_radii`,
  `beurling_lattice_oversampling_witness`.

## Formalization Notes

* Section 3, Theorem 3.3 (`\label{hmm}`, line 425) writes `f ∈ PW_E` instead of `f ∈ PW_{[-π,π]^d}`;
  formalized for `f : PaleyWienerSpace (piCube d)` in `nonoversampling_piCube_theorem`.
* Section 3, Theorem 3.4 (line 447) contains the copy-paste typo
  `R(Λ) := sup_{ξ ∈ ℝ^d} inf_{λ ∈ Λ} ‖λ - μ‖_2` instead of `‖λ - ξ‖_2`; formalized with the
  intended distance `‖λ - ξ‖` in `beurlingCoveringRadius` and `Metric.HasCoveringRadiusLe`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  NNReal Pointwise RealInnerProductSpace SchwartzMap lp

namespace Papers.arxiv_1009_2043

/-! ### 1. Dual-Frame Gram Matrix Operator `B` on `ℓ²` -/

section DualFrameGramOperator

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Matrix entry `B_{kn} = ⟪S⁻¹ f_k, S⁻¹ f_n⟫` of the dual-frame Gram operator (`main.tex:249`).
In Lean's inner product convention (conjugate-linear in the first slot),
`(B y)_k = ∑' n, frameDualGramEntry hf k n * y n`. -/
def frameDualGramEntry {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (k n : ι) : 𝕜 :=
  ⟪hf.dualFamily k, hf.dualFamily n⟫_𝕜

theorem frameDualGramEntry_def {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (k n : ι) :
    frameDualGramEntry hf k n = ⟪hf.dualFamily k, hf.dualFamily n⟫_𝕜 :=
  rfl

@[simp, grind =]
theorem frameDualGramEntry_apply {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (k n : ι) :
    frameDualGramEntry hf k n = ⟪hf.dualFamily k, hf.dualFamily n⟫_𝕜 :=
  rfl

/-- Bounded linear dual-frame Gram operator `B = T_{\tilde{v}} ∘ T_{\tilde{v}}^* : ℓ² →L[𝕜] ℓ²`
(`main.tex:335–342`). -/
def frameDualGramCLM {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.comp
    hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM

theorem frameDualGramCLM_def {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    frameDualGramCLM hf =
      hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM.comp
        hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM :=
  rfl

/-- Frame reconstruction identity in `H` via `frameDualGramCLM`:
`T (B (T^* u)) = u` for every `u ∈ H`. -/
theorem synthesisCLM_frameDualGramCLM_analysisCLM {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (u : H) :
    hf.isBesselFamily.synthesisCLM
      (frameDualGramCLM hf (hf.isBesselFamily.analysisCLM u)) = u := by
  rw [frameDualGramCLM_def, ContinuousLinearMap.comp_apply,
    hf.dualFamily_synthesisCLM_analysisCLM, hf.synthesisCLM_dualFamily_analysisCLM]

/-- Unconditional series representation `HasSum (fun n ↦ B_{kn} * y n) ((B y) k)`. -/
theorem hasSum_frameDualGramEntry_mul {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (y : lp (fun _ : ι ↦ 𝕜) 2) (k : ι) :
    HasSum (fun n : ι ↦ frameDualGramEntry hf k n * y n) ((frameDualGramCLM hf y) k) := by
  let hv_dual := hf.isHilbertFrame_dualFamily.isBesselFamily
  have hsyn := hv_dual.hasSum_synthesisCLM y
  let L : H →L[𝕜] 𝕜 := InnerProductSpace.toDual 𝕜 H (hf.dualFamily k)
  have hmap := hsyn.map L L.continuous
  rw [frameDualGramCLM_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply]
  refine hmap.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def, L]
  rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, frameDualGramEntry_apply, mul_comm]

/-- Coordinate evaluation `(frameDualGramCLM hf y) k = ∑' n, frameDualGramEntry hf k n * y n`. -/
@[simp, grind =]
theorem frameDualGramCLM_apply {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (y : lp (fun _ : ι ↦ 𝕜) 2) (k : ι) :
    (frameDualGramCLM hf y) k = ∑' n : ι, frameDualGramEntry hf k n * y n :=
  (hasSum_frameDualGramEntry_mul hf y k).tsum_eq.symm

/-- `frameDualGramCLM hf` is self-adjoint on `ℓ²(ι, 𝕜)` (`main.tex:335`). -/
theorem isSelfAdjoint_frameDualGramCLM {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    IsSelfAdjoint (frameDualGramCLM hf) := by
  let U := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  have heq : frameDualGramCLM hf = U.adjoint.comp U := by
    rw [frameDualGramCLM_def,
      hf.isHilbertFrame_dualFamily.isBesselFamily.adjoint_synthesisCLM]
  rw [heq]
  exact (ContinuousLinearMap.isPositive_adjoint_comp_self U).isSelfAdjoint

/-- `frameDualGramCLM hf` is positive on `ℓ²(ι, 𝕜)`. -/
theorem isPositive_frameDualGramCLM {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    ContinuousLinearMap.IsPositive (frameDualGramCLM hf) := by
  let U := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  have heq : frameDualGramCLM hf = U.adjoint.comp U := by
    rw [frameDualGramCLM_def,
      hf.isHilbertFrame_dualFamily.isBesselFamily.adjoint_synthesisCLM]
  rw [heq]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self U

/-- **Step 4 of Theorem 3.1 (`main.tex:249, 342`)**: for any `(A, B)`-Hilbert frame `v`,
`frameDualGramCLM hf : ℓ²(ι, 𝕜) →L[𝕜] ℓ²(ι, 𝕜)` is an onto isomorphism (`IsUnit`) if and only
if `v` is a Riesz basis of `H`. -/
theorem isUnit_frameDualGramCLM_iff_exists_isRieszBasis {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) :
    IsUnit (frameDualGramCLM hf) ↔
      ∃ A' B' : ℝ, InnerProductSpace.IsRieszBasis 𝕜 v A' B' := by
  let T := hf.isBesselFamily.synthesisCLM
  let T_dual := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  have hB_eq : frameDualGramCLM hf = T_dual.adjoint.comp T_dual := by
    rw [frameDualGramCLM_def,
      hf.isHilbertFrame_dualFamily.isBesselFamily.adjoint_synthesisCLM]
  have hT_dual_eq : T_dual = (hf.frameEquiv.symm : H →L[𝕜] H).comp T := by
    apply LinearIsometryEquiv.injective ContinuousLinearMap.adjoint
    rw [hf.isHilbertFrame_dualFamily.isBesselFamily.adjoint_synthesisCLM,
      ContinuousLinearMap.adjoint_comp, hf.isBesselFamily.adjoint_synthesisCLM,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hf.isSelfAdjoint_frameEquiv_symm,
      hf.analysisCLM_dualFamily]
  constructor
  · intro hu
    let W : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := ↑(hu.unit⁻¹)
    have hW_mul : W.comp (frameDualGramCLM hf) = ContinuousLinearMap.id 𝕜 _ :=
      ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun (Units.inv_mul hu.unit) y
    let C : ℝ := max (‖W‖ * ‖T_dual.adjoint‖ * A⁻¹) 1
    have hC_pos : 0 < C := by positivity
    have hlow : ∀ y : lp (fun _ : ι ↦ 𝕜) 2, (C⁻¹) ^ 2 * ‖y‖ ^ 2 ≤ ‖T y‖ ^ 2 := fun y ↦ by
      have hy_bound : ‖y‖ ≤ C * ‖T y‖ := by
        have h1 : ‖y‖ ≤ ‖W‖ * ‖T_dual.adjoint‖ * ‖T_dual y‖ := by
          have hwy := DFunLike.congr_fun hW_mul y
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hB_eq,
            ContinuousLinearMap.comp_apply] at hwy
          calc ‖y‖ = ‖W (T_dual.adjoint (T_dual y))‖ := by rw [hwy]
            _ ≤ ‖W‖ * ‖T_dual.adjoint (T_dual y)‖ := W.le_opNorm _
            _ ≤ ‖W‖ * (‖T_dual.adjoint‖ * ‖T_dual y‖) :=
                mul_le_mul_of_nonneg_left (T_dual.adjoint.le_opNorm _) (norm_nonneg W)
            _ = ‖W‖ * ‖T_dual.adjoint‖ * ‖T_dual y‖ := by ring
        have h2 : ‖T_dual y‖ ≤ A⁻¹ * ‖T y‖ := by
          rw [hT_dual_eq, ContinuousLinearMap.comp_apply]
          exact ((hf.frameEquiv.symm : H →L[𝕜] H).le_opNorm (T y)).trans
            (mul_le_mul_of_nonneg_right hf.norm_frameEquiv_symm_le (norm_nonneg (T y)))
        calc ‖y‖ ≤ ‖W‖ * ‖T_dual.adjoint‖ * (A⁻¹ * ‖T y‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = (‖W‖ * ‖T_dual.adjoint‖ * A⁻¹) * ‖T y‖ := by ring
          _ ≤ C * ‖T y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (T y))
      have hdiv : C⁻¹ * ‖y‖ ≤ ‖T y‖ := (inv_mul_le_iff₀ hC_pos).mpr hy_bound
      calc (C⁻¹) ^ 2 * ‖y‖ ^ 2 = (C⁻¹ * ‖y‖) ^ 2 := by ring
        _ ≤ ‖T y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    obtain ⟨hA_pos, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
    have hAB_pos : 0 < B := hA_pos.trans_le hAB
    classical
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hCinv_le_B : (C⁻¹) ^ 2 ≤ B := by
        have hy₀ := hlow (lp.single 2 i₀ (1 : 𝕜))
        have hnorm1 : ‖(lp.single (E := fun _ : ι ↦ 𝕜) 2 i₀ (1 : 𝕜))‖ = 1 := by
          simp [lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2)]
        have hT1 : ‖T (lp.single 2 i₀ (1 : 𝕜))‖ ≤ √B := by
          have h := hf.isBesselFamily.norm_synthesisCLM_le
          calc ‖T (lp.single 2 i₀ (1 : 𝕜))‖
              ≤ ‖T‖ * ‖(lp.single (E := fun _ : ι ↦ 𝕜) 2 i₀ (1 : 𝕜))‖ := T.le_opNorm _
            _ = ‖T‖ := by rw [hnorm1, mul_one]
            _ ≤ √B := h
        rw [hnorm1, one_pow, mul_one] at hy₀
        exact hy₀.trans ((pow_le_pow_left₀ (norm_nonneg _) hT1 2).trans_eq
          (Real.sq_sqrt hAB_pos.le))
      refine ⟨(C⁻¹) ^ 2, B, InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, hf.dense_span_range⟩⟩
      rw [InnerProductSpace.isRieszSequence_iff_finset]
      refine ⟨by positivity, hCinv_le_B, fun s b ↦ ?_⟩
      let y : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (b i)
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hy_norm : ‖y‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
        have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) b s
        rw [h2] at hn
        simpa [y, Real.rpow_two] using hn
      have hTy : T y = ∑ i ∈ s, b i • v i := hf.isBesselFamily.synthesisCLM_sum_single s b
      refine ⟨?_, ?_⟩
      · have h := hlow y
        rwa [hy_norm, hTy] at h
      · calc ‖∑ i ∈ s, b i • v i‖ ^ 2 = ‖T y‖ ^ 2 := by rw [hTy]
          _ ≤ (‖T‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm y) 2
          _ ≤ (√B * ‖y‖) ^ 2 := by gcongr; exact hf.isBesselFamily.norm_synthesisCLM_le
          _ = B * ∑ i ∈ s, ‖b i‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hAB_pos.le, hy_norm]
    · have h_empty : IsEmpty ι := not_nonempty_iff.mp hι
      refine ⟨1, 1, InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, hf.dense_span_range⟩⟩
      rw [InnerProductSpace.isRieszSequence_iff_finset]
      refine ⟨zero_lt_one, le_rfl, fun s b ↦ ?_⟩
      have hs_empty : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ h_empty.false x
      subst hs_empty
      simp
  · rintro ⟨A', B', hrb⟩
    obtain ⟨hrseq, _⟩ := InnerProductSpace.isRieszBasis_iff.mp hrb
    have hA' : 0 < A' := (InnerProductSpace.isRieszSequence_iff_finset.mp hrseq).1
    obtain ⟨hA_pos, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
    have hB_pos : 0 < B := hA_pos.trans_le hAB
    have hlow_T : ∀ y : lp (fun _ : ι ↦ 𝕜) 2, A' * ‖y‖ ^ 2 ≤ ‖T y‖ ^ 2 := fun y ↦ by
      have hTy : hrseq.isBesselFamily.synthesisCLM y = T y :=
        (hrseq.isBesselFamily.hasSum_synthesisCLM y).unique
          (hf.isBesselFamily.hasSum_synthesisCLM y)
      rw [← hTy]
      exact hrseq.le_norm_synthesisCLM_sq y
    have hlow_dual : ∀ y : lp (fun _ : ι ↦ 𝕜) 2,
        (A' / B ^ 2) * ‖y‖ ^ 2 ≤ ‖T_dual y‖ ^ 2 := fun y ↦ by
      have hTy_le : ‖T y‖ ≤ B * ‖T_dual y‖ := by
        have hS_eq : T y = hf.isBesselFamily.frameCLM (T_dual y) := by
          rw [hT_dual_eq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ← hf.frameEquiv_apply, hf.frameEquiv.apply_symm_apply]
        rw [hS_eq]
        exact (hf.isBesselFamily.frameCLM.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_frameCLM_le (norm_nonneg _))
      have hsq : ‖T y‖ ^ 2 ≤ B ^ 2 * ‖T_dual y‖ ^ 2 := by
        calc ‖T y‖ ^ 2 ≤ (B * ‖T_dual y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTy_le 2
          _ = B ^ 2 * ‖T_dual y‖ ^ 2 := by ring
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hB_pos)]
      linarith [hlow_T y]
    let c₀ : ℝ≥0 := ⟨A' / B ^ 2, div_nonneg hA'.le (sq_nonneg B)⟩
    rw [hB_eq]
    exact ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T_dual.adjoint.comp T_dual)
      (c := c₀) (by exact_mod_cast div_pos hA' (sq_pos_of_pos hB_pos)) fun y ↦ by
        calc ‖y‖ ^ 2 * (c₀ : ℝ) = (A' / B ^ 2) * ‖y‖ ^ 2 := by
              change ‖y‖ ^ 2 * (A' / B ^ 2) = (A' / B ^ 2) * ‖y‖ ^ 2
              ring
          _ ≤ ‖T_dual y‖ ^ 2 := hlow_dual y
          _ = RCLike.re ⟪(T_dual.adjoint.comp T_dual) y, y⟫_𝕜 :=
              T_dual.apply_norm_sq_eq_inner_adjoint_left y
          _ ≤ ‖⟪(T_dual.adjoint.comp T_dual) y, y⟫_𝕜‖ := RCLike.re_le_norm _

/-- Packaged `ℓ²(ι, ℂ)` sample sequence `sampleSeqLp hE hv f` for `f : PaleyWienerSpace E`. -/
def sampleSeqLp {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)] {S : ι → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ expRestrictLp E (S k)) B)
    (f : PaleyWienerSpace E) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨sampleSeq S (fun t ↦ f t), sampleSeq_memℓp hE hv f⟩

theorem sampleSeqLp_def {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)] {S : ι → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ expRestrictLp E (S k)) B)
    (f : PaleyWienerSpace E) :
    sampleSeqLp hE hv f = ⟨sampleSeq S (fun t ↦ f t), sampleSeq_memℓp hE hv f⟩ :=
  rfl

@[simp, grind =]
theorem sampleSeqLp_apply {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    [IsFiniteMeasure (volume.restrict E)] {S : ι → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun k ↦ expRestrictLp E (S k)) B)
    (f : PaleyWienerSpace E) (k : ι) :
    (sampleSeqLp hE hv f) k = f (S k) :=
  rfl

end DualFrameGramOperator

/-! ### 2. Multidimensional Oversampling Theorem, `PW_{[-π,π]^d}` Theorem, and Witness -/

section OversamplingAndNonOversampling

variable {d : ℕ}

private lemma memLp_mulMeasurableBoundedLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm_meas : Measurable m)
    {C : ℝ} (hm_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ C)
    (φ : Lp ℂ 2 (volume.restrict Ω)) :
    MemLp (fun ξ ↦ m ξ * (φ : _) ξ) 2 (volume.restrict Ω) :=
  (Lp.memLp φ).norm.const_mul C |>.mono'
    (hm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ))
    (.of_forall fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bound ξ) (norm_nonneg _))

private def mulMeasurableBoundedLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm_meas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ C) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ).toLp _
      map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
        have hmem₁ := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ₁
        have hmem₂ := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ₂
        have hmem₁₂ := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound (φ₁ + φ₂)
        filter_upwards [hmem₁₂.coeFn_toLp, Lp.coeFn_add (hmem₁.toLp _) (hmem₂.toLp _),
          hmem₁.coeFn_toLp, hmem₂.coeFn_toLp, Lp.coeFn_add φ₁ φ₂] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun r φ ↦ Lp.ext <| by
        have hmem := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ
        have hmemr := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound (r • φ)
        filter_upwards [hmemr.coeFn_toLp, Lp.coeFn_smul r (hmem.toLp _), hmem.coeFn_toLp,
          Lp.coeFn_smul r φ] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    C
    (fun φ ↦ by
      have hmem := memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ
      change ‖hmem.toLp _‖ ≤ C * ‖φ‖
      have hae : ∀ᵐ ξ ∂volume.restrict Ω,
          ‖(⇑(hmem.toLp _) : _) ξ‖ ≤ ‖(⇑((C : ℂ) • φ) : _) ξ‖ := by
        filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul (C : ℂ) φ] with ξ h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hm_bound ξ) (norm_nonneg _)
      have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable (hmem.toLp _)) hae
      have hle : ‖hmem.toLp _‖ ≤ ‖(C : ℂ) • φ‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hle
      exact hle)

private lemma coeFn_mulMeasurableBoundedLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm_meas : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ C)
    (φ : Lp ℂ 2 (volume.restrict Ω)) :
    (⇑(mulMeasurableBoundedLp Ω m hm_meas hC hm_bound φ) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun ξ ↦ m ξ * (φ : _) ξ :=
  (memLp_mulMeasurableBoundedLp Ω m hm_meas hm_bound φ).coeFn_toLp

private lemma inner_mulMeasurableBoundedLp_real (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (hm_meas : Measurable m)
    (hm_real : ∀ ξ : EuclideanSpace ℝ (Fin d), (m ξ).im = 0)
    {C : ℝ} (hC : 0 ≤ C) (hm_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ C)
    (φ₁ φ₂ : Lp ℂ 2 (volume.restrict Ω)) :
    ⟪mulMeasurableBoundedLp Ω m hm_meas hC hm_bound φ₁, φ₂⟫_ℂ =
      ⟪φ₁, mulMeasurableBoundedLp Ω m hm_meas hC hm_bound φ₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulMeasurableBoundedLp Ω m hm_meas hC hm_bound φ₁,
    coeFn_mulMeasurableBoundedLp Ω m hm_meas hC hm_bound φ₂] with ξ hξ1 hξ2
  rw [hξ1, hξ2, RCLike.inner_apply, RCLike.inner_apply, map_mul, starRingEnd_apply]
  have hstar : star (m ξ) = m ξ := Complex.ext rfl (by simp [hm_real ξ])
  rw [hstar]
  ring

/-- **Theorem 3.1 (`\label{main}`, equations `\label{biggie}` and `\label{convenient}`,
`main.tex:244–388`)**: Multidimensional nonuniform oversampling theorem on a compact star-shaped
domain `0 ∈ E ⊆ ℝ^d` (`E ⊆ interior (μ • E)` for all `μ > 1`).

For any `(A, B)`-Hilbert frame `f_n(ξ) = e^{i ⟪ξ, t_n⟫}` of `L²(E)`, any Schwartz kernel `g`
whose inverse Fourier transform `baileyFourierInv g` is `1` on `E` and `0` off `lam₀ • E`
(`lam₀ > 1`), any oversampling factor `r ≥ lam₀`, and every `f ∈ PW_E`:
1. The oversampling series
   `∑' k, (r^{-d} * (B y)_k) • g(· - t_k / r)` (where `y_n = f(t_n / r)`) converges
   unconditionally in `PW_{r • E}` (and hence in `L²(ℝ^d)`),
2. its `N`-th partial sums converge in `L²(ℝ^d)` to `f`,
3. its partial sums converge uniformly on `ℝ^d` to `f`,
4. pointwise for every `x ∈ ℝ^d`,
   `f(x) = r^{-d} * ∑' k, (∑' n, B_{kn} f(t_n / r)) g(x - t_k / r)`, and
5. the dual-frame Gram operator `B = frameDualGramCLM hf : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` is bounded
   linear, self-adjoint, positive, and invertible (`IsUnit`) iff `(f_n)_n` is a Riesz basis of
   `L²(E)`. -/
theorem multidimensional_oversampling_theorem
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    [IsFiniteMeasure (volume.restrict E)]
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ E)
    (hsub : ∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E))
    {t : ℕ → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp E (t n)) A B)
    {lam₀ : ℝ} (hlam₀ : 1 < lam₀)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hg_real : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ).im = 0)
    (hg_one : ∀ ξ ∈ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1)
    (hg_zero : ∀ ξ ∉ lam₀ • E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    {r : ℝ} (hr : lam₀ ≤ r)
    (f : PaleyWienerSpace E) :
    have : IsFiniteMeasure (volume.restrict (r • E)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hE.smul r).measure_lt_top⟩
    let hr_pos : 0 < r := (zero_lt_one.trans hlam₀).trans_le hr
    let hE_sub : E ⊆ r • E := (subset_interior_smul_of_ge h0 hsub hlam₀ hr).trans interior_subset
    let hE_r_meas : MeasurableSet (r • E) := (hE.smul r).measurableSet
    let hf_r := isHilbertFrame_expRestrictLp_smul hr_pos hf
    let y_sample := sampleSeqLp hE_r_meas hf_r.isBesselFamily
      (⟨f.toLp, f.isPaleyWiener.mono hE_sub⟩ : PaleyWienerSpace (r • E))
    let hg_zero_r : ∀ ξ ∉ r • E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
      fun ξ hnot ↦ hg_zero ξ fun hmem ↦ hnot
        (smul_subset_smul_of_starConvex_zero (starConvex_zero_of_subset_interior_smul h0 hsub)
          (zero_lt_one.trans hlam₀).le hr hmem)
    let gPW := schwartzToPW g (r • E) hg_zero_r
    let coeff : ℕ → ℂ := fun k ↦
      (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * (frameDualGramCLM hf y_sample) k
    HasSum (fun k : ℕ ↦ coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k))
      (⟨f.toLp, f.isPaleyWiener.mono hE_sub⟩ : PaleyWienerSpace (r • E)) ∧
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, coeff k • (translatePW hE_r_meas gPW (r⁻¹ • t k)).toLp)
      atTop (𝓝 f.toLp) ∧
    TendstoUniformly
      (fun (F : Finset ℕ) (x : EuclideanSpace ℝ (Fin d)) ↦
        ∑ k ∈ F, coeff k * g (x - r⁻¹ • t k))
      f.eval atTop ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      f.eval x = (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) *
        ∑' k : ℕ, (∑' n : ℕ, frameDualGramEntry hf k n * f.eval (r⁻¹ • t n)) *
          g (x - r⁻¹ • t k)) ∧
    (IsSelfAdjoint (frameDualGramCLM hf) ∧
      ContinuousLinearMap.IsPositive (frameDualGramCLM hf) ∧
      (IsUnit (frameDualGramCLM hf) ↔
        ∃ A' B' : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun n ↦ expRestrictLp E (t n)) A' B')) := by
  intro _ hr_pos hE_sub hE_r_meas hf_r y_sample hg_zero_r gPW coeff
  have hE_r_vol : volume (r • E) ≠ ⊤ := (hE.smul r).measure_lt_top.ne
  let f_r : PaleyWienerSpace (r • E) := ⟨f.toLp, f.isPaleyWiener.mono hE_sub⟩
  let m : EuclideanSpace ℝ (Fin d) → ℂ := baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)
  have hm_cont : Continuous m := continuous_baileyFourierInv g.integrable
  let C_m : ℝ := ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) * ∫ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖
  have hCm_nonneg : 0 ≤ C_m := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hm_bound : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ C_m := fun ξ ↦ by
    dsimp only [m, C_m]
    rw [baileyFourierInv_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun η ↦ ?_)))
      (by positivity)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let M_g : Lp ℂ 2 (volume.restrict (r • E)) →L[ℂ] Lp ℂ 2 (volume.restrict (r • E)) :=
    mulMeasurableBoundedLp (r • E) m hm_cont.measurable hCm_nonneg hm_bound
  let Φ_r := baileyFourierRestrictEquiv (r • E) hE_r_meas
  let L_g : Lp ℂ 2 (volume.restrict (r • E)) →L[ℂ] PaleyWienerSpace (r • E) :=
    Φ_r.toContinuousLinearMap.comp M_g
  have hLg_exp : ∀ k : ℕ, L_g (expRestrictLp (r • E) (r⁻¹ • t k)) =
      translatePW hE_r_meas gPW (r⁻¹ • t k) := fun k ↦ by
    dsimp only [L_g, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Φ_r]
    rw [translatePW_def]
    congr 1
    refine Lp.ext ?_
    have h1 := coeFn_mulMeasurableBoundedLp (r • E) m hm_cont.measurable hCm_nonneg hm_bound
      (expRestrictLp (r • E) (r⁻¹ • t k))
    have h2 := coeFn_expMulRestrictLp (r • E) (r⁻¹ • t k)
      ((baileyFourierRestrictEquiv (r • E) hE_r_meas).symm gPW)
    have h3 := coeFn_expRestrictLp (r • E) (r⁻¹ • t k)
    have h4 : (⇑((baileyFourierRestrictEquiv (r • E) hE_r_meas).symm gPW) : _) =ᵐ[
        volume.restrict (r • E)] m := by
      have hr1 := coeFn_pwRestrictCLM (r • E) ((baileyFourierEquiv d).symm gPW.toLp)
      have hr2 := ae_restrict_of_ae (μ := volume) (s := r • E)
        (coeFn_baileyFourierEquiv_symm_toLp g.integrable (g.memLp 2))
      filter_upwards [hr1, hr2] with ξ hξ1 hξ2
      exact hξ1.trans hξ2
    filter_upwards [h1, h2, h3, h4] with ξ hξ1 hξ2 hξ3 hξ4
    rw [hξ1, hξ2, hξ3, hξ4, mul_comm]
  let c_lp : lp (fun _ : ℕ ↦ ℂ) 2 :=
    (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) • frameDualGramCLM hf y_sample
  have hc_apply : ∀ k : ℕ, c_lp k = coeff k := fun _ ↦ rfl
  let S_sum : PaleyWienerSpace (r • E) := L_g (hf_r.isBesselFamily.synthesisCLM c_lp)
  have hhas_S : HasSum (fun k : ℕ ↦ coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k)) S_sum := by
    have hs := (hf_r.isBesselFamily.hasSum_synthesisCLM c_lp).map L_g L_g.continuous
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_smul, hc_apply k, hLg_exp k]
  have hS_eq_fr : S_sum = f_r := by
    refine RKHS.coeCLM_injective (𝕜 := ℂ) (H := PaleyWienerSpace (r • E)) ?_
    ext x
    change S_sum.eval x = f_r.eval x
    have hsum_x : HasSum (fun k : ℕ ↦ coeff k * g (x - r⁻¹ • t k)) (S_sum.eval x) := by
      have hmap := hhas_S.map (PaleyWienerSpace.evalCLM hE_r_vol x)
        (PaleyWienerSpace.evalCLM hE_r_vol x).continuous
      refine hmap.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [PaleyWienerSpace.evalCLM_apply, PaleyWienerSpace.eval_smul hE_r_vol, translatePW_eval,
        schwartzToPW_eval hE_r_vol]
    let w_x : Lp ℂ 2 (volume.restrict (r • E)) := M_g (expRestrictLp (r • E) x)
    let z_x : lp (fun _ : ℕ ↦ ℂ) 2 := hf_r.isBesselFamily.analysisCLM w_x
    have hgk_inner : ∀ k : ℕ, g (x - r⁻¹ • t k) = star (z_x k) := fun k ↦ by
      have hev : g (x - r⁻¹ • t k) = (L_g (expRestrictLp (r • E) (r⁻¹ • t k))).eval x := by
        rw [hLg_exp k, translatePW_eval, schwartzToPW_eval hE_r_vol]
      rw [hev, ← PaleyWienerSpace.coe_apply_eq_eval,
        ← RKHS.inner_scalarKer_left x (L_g (expRestrictLp (r • E) (r⁻¹ • t k))),
        scalarKer_eq_baileyFourierRestrictEquiv hE_r_meas x]
      dsimp only [L_g, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Φ_r]
      rw [inner_smul_left, inner_baileyFourierRestrictEquiv hE_r_meas,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
        one_mul, ← inner_mulMeasurableBoundedLp_real (r • E) m hm_cont.measurable hg_real
          hCm_nonneg hm_bound]
      dsimp only [z_x, w_x, M_g]
      rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.star_def, inner_conj_symm]
    have hS_inner : S_sum.eval x = ⟪z_x, c_lp⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      refine hsum_x.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
      rw [hgk_inner k, hc_apply k, RCLike.inner_apply, RCLike.star_def, mul_comm]
    have hB_self := isSelfAdjoint_frameDualGramCLM hf
    have hBadj : (frameDualGramCLM hf).adjoint = frameDualGramCLM hf := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using hB_self.star_eq
    have hS_adj : S_sum.eval x =
        (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * ⟪frameDualGramCLM hf z_x, y_sample⟫_ℂ := by
      rw [hS_inner]
      dsimp only [c_lp]
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, hBadj]
    have hBz_apply : ∀ n : ℕ,
        (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * (frameDualGramCLM hf z_x) n =
          ⟪hf_r.dualFamily n, w_x⟫_ℂ := fun n ↦ by
      rw [frameDualGramCLM_apply, ← tsum_mul_left]
      have hhas_w := hf_r.hasSum_inner_smul_dualFamily w_x
      have hhas_conj : HasSum (fun k : ℕ ↦ ⟪hf_r.dualFamily n, hf_r.dualFamily k⟫_ℂ * z_x k)
          ⟪hf_r.dualFamily n, w_x⟫_ℂ := by
        let L : Lp ℂ 2 (volume.restrict (r • E)) →L[ℂ] ℂ :=
          InnerProductSpace.toDual ℂ _ (hf_r.dualFamily n)
        have hmap := hhas_w.map L L.continuous
        refine hmap.congr_fun fun k ↦ ?_
        dsimp only [Function.comp_def, L, z_x]
        rw [InnerProductSpace.toDual_apply_apply, inner_smul_right,
          InnerProductSpace.IsBesselFamily.analysisCLM_apply, mul_comm]
      refine (tsum_congr fun k ↦ ?_).trans hhas_conj.tsum_eq
      rw [frameDualGramEntry_apply, ← mul_assoc,
        ← inner_dualFamily_expRestrictLp_smul hr_pos hf n k]
    have hMg_fr : M_g (Φ_r.symm f_r) = Φ_r.symm f_r := by
      refine Lp.ext ?_
      have h1 := coeFn_mulMeasurableBoundedLp (r • E) m hm_cont.measurable hCm_nonneg hm_bound
        (Φ_r.symm f_r)
      have h2 := coeFn_pwRestrictCLM (r • E) ((baileyFourierEquiv d).symm f_r.toLp)
      have h3 := ae_restrict_of_ae (μ := volume) (s := r • E) f.isPaleyWiener
      filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
      rw [hξ1]
      by_cases hmem : ξ ∈ E
      · have hm1 : m ξ = 1 := hg_one ξ hmem
        rw [hm1, one_mul]
      · have hf0 : (⇑(Φ_r.symm f_r) : _) ξ = 0 := by
          change (⇑(pwRestrictCLM (r • E) ((baileyFourierEquiv d).symm f_r.toLp)) : _) ξ = 0
          rw [hξ2]
          exact hξ3 hmem
        rw [hf0, mul_zero]
    rw [hS_adj, lp.inner_eq_tsum]
    have h_inner_fr : ⟪w_x, Φ_r.symm f_r⟫_ℂ = f_r.eval x := by
      dsimp only [w_x]
      rw [inner_mulMeasurableBoundedLp_real (r • E) m hm_cont.measurable hg_real
          hCm_nonneg hm_bound, hMg_fr, ← PaleyWienerSpace.coe_apply_eq_eval,
        ← RKHS.inner_scalarKer_left x f_r, scalarKer_eq_baileyFourierRestrictEquiv hE_r_meas x]
      have hfr_eq : f_r = Φ_r (Φ_r.symm f_r) := (Φ_r.apply_symm_apply f_r).symm
      conv_rhs => rw [hfr_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE_r_meas]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
        one_mul]
    have hy_inner : ∀ n : ℕ, y_sample n = ⟪expRestrictLp (r • E) (r⁻¹ • t n), Φ_r.symm f_r⟫_ℂ :=
      fun n ↦ by
        change f_r (r⁻¹ • t n) = _
        rw [← RKHS.inner_scalarKer_left (r⁻¹ • t n) f_r,
          scalarKer_eq_baileyFourierRestrictEquiv hE_r_meas (r⁻¹ • t n)]
        have hfr_eq : f_r = Φ_r (Φ_r.symm f_r) := (Φ_r.apply_symm_apply f_r).symm
        conv_lhs => rw [hfr_eq, inner_smul_left, inner_baileyFourierRestrictEquiv hE_r_meas]
        rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
          ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
          one_mul]
    have hhas_final : HasSum (fun n : ℕ ↦
        star ((((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * (frameDualGramCLM hf z_x) n) * y_sample n)
        ⟪w_x, Φ_r.symm f_r⟫_ℂ := by
      have hs := hf_r.hasSum_inner_smul_dualFamily (Φ_r.symm f_r)
      let L : Lp ℂ 2 (volume.restrict (r • E)) →L[ℂ] ℂ := InnerProductSpace.toDual ℂ _ w_x
      have hmap := hs.map L L.continuous
      refine hmap.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_def, L]
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, hBz_apply n, hy_inner n,
        RCLike.star_def, inner_conj_symm, mul_comm]
    calc (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) *
          ∑' n : ℕ, ⟪(frameDualGramCLM hf z_x) n, y_sample n⟫_ℂ
        = ∑' n : ℕ,
            star ((((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * (frameDualGramCLM hf z_x) n) * y_sample n := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [RCLike.inner_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
          ring
      _ = ⟪w_x, Φ_r.symm f_r⟫_ℂ := hhas_final.tsum_eq
      _ = f_r.eval x := h_inner_fr
  have hhas_fr : HasSum (fun k : ℕ ↦ coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k)) f_r :=
    hS_eq_fr ▸ hhas_S
  refine ⟨hhas_fr, ?_, ?_, ?_,
    isSelfAdjoint_frameDualGramCLM hf, isPositive_frameDualGramCLM hf,
    isUnit_frameDualGramCLM_iff_exists_isRieszBasis hf⟩
  · have hlp := (hhas_fr.map (PaleyWienerSpace.toLpLI (r • E))
      (PaleyWienerSpace.toLpLI (r • E)).continuous).tendsto_sum_nat
    refine hlp.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    simp only [PaleyWienerSpace.toLpLI_apply, PaleyWienerSpace.toLp_smul]
  · have htu := PaleyWienerSpace.tendstoUniformly_of_tendsto hE_r_vol hhas_fr
    refine (tendstoUniformly_congr (Eventually.of_forall fun F ↦ funext fun x ↦ ?_)).mp htu
    dsimp only
    rw [← PaleyWienerSpace.coe_apply_eq_eval]
    let hclm := PaleyWienerSpace.evalCLM hE_r_vol x
    calc (∑ k ∈ F, coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k)) x
        = hclm (∑ k ∈ F, coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k)) := by
            rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.evalCLM_apply]
      _ = ∑ k ∈ F, coeff k * hclm (translatePW hE_r_meas gPW (r⁻¹ • t k)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ k ∈ F, coeff k * g (x - r⁻¹ • t k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [PaleyWienerSpace.evalCLM_apply, translatePW_eval, schwartzToPW_eval hE_r_vol]
  · intro x
    have hmap := hhas_fr.map (PaleyWienerSpace.evalCLM hE_r_vol x)
      (PaleyWienerSpace.evalCLM hE_r_vol x).continuous
    have hsum_pt : HasSum (fun k : ℕ ↦ coeff k * g (x - r⁻¹ • t k)) (f.eval x) := by
      refine hmap.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [PaleyWienerSpace.evalCLM_apply, PaleyWienerSpace.eval_smul hE_r_vol, translatePW_eval,
        schwartzToPW_eval hE_r_vol]
    rw [← hsum_pt.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [coeff]
    rw [frameDualGramCLM_apply, mul_assoc]
    rfl

/-- **Theorem 3.3 (`\label{hmm}`, equation `\label{nonoversampling}`, `main.tex:424–437`)**:
Non-oversampling frame reconstruction on `PW_{[-π, π]^d}`: if
`f_n(ξ) = (2π)^{-d/2} e^{i ⟪ξ, t_n⟫}` is a Hilbert frame for `L²([-π, π]^d)`, then every
`f ∈ PW_{[-π, π]^d}` satisfies
`f(x) = ∑_{k ∈ ℕ} (∑_{n ∈ ℕ} B_{kn} f(t_n)) SINC(π(x - t_k))`
with unconditional convergence in `PW_{[-π, π]^d}`, `L²(ℝ^d)` convergence of partial sums, and
uniform convergence on `ℝ^d`. -/
theorem nonoversampling_piCube_theorem
    {t : ℕ → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : ℕ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        expRestrictLp (piCube d) (t n)) A B)
    (f : PaleyWienerSpace (piCube d)) :
    let hv_exp : InnerProductSpace.IsBesselFamily ℂ
        (fun n : ℕ ↦ expRestrictLp (piCube d) (t n)) ((2 * Real.pi) ^ d * B) := by
      have hterm : ∀ x (n : ℕ),
          ‖⟪(((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (t n), x⟫_ℂ‖ ^ 2 =
            (2 * Real.pi) ^ (-d : ℝ) * ‖⟪expRestrictLp (piCube d) (t n), x⟫_ℂ‖ ^ 2 := fun x n ↦ by
        rw [inner_smul_left, norm_mul, mul_pow, Complex.conj_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      have hB_nn : 0 ≤ B :=
        (InnerProductSpace.isHilbertFrame_iff.mp hf).1.le.trans
          (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
      refine InnerProductSpace.isBesselFamily_iff.mpr ⟨by positivity, fun x ↦ ⟨?_, ?_⟩⟩
      · have hs := (hf.isBesselFamily.summable x).mul_left ((2 * Real.pi) ^ d)
        refine hs.congr fun n ↦ ?_
        rw [hterm x n, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
          add_neg_cancel, Real.rpow_zero, one_mul]
      · have h := hf.isBesselFamily.tsum_le x
        simp_rw [hterm x, tsum_mul_left] at h
        have hsum_eq : (∑' n : ℕ, ‖⟪expRestrictLp (piCube d) (t n), x⟫_ℂ‖ ^ 2) =
            (2 * Real.pi) ^ d *
              ((2 * Real.pi) ^ (-d : ℝ) *
                ∑' n : ℕ, ‖⟪expRestrictLp (piCube d) (t n), x⟫_ℂ‖ ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), add_neg_cancel,
            Real.rpow_zero, one_mul]
        rw [hsum_eq]
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    let y_sample := sampleSeqLp (measurableSet_piCube d) hv_exp f
    HasSum (fun k : ℕ ↦ (frameDualGramCLM hf y_sample) k • sincShiftPW (t k)) f ∧
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (frameDualGramCLM hf y_sample) k • (sincShiftPW (t k)).toLp)
      atTop (𝓝 f.toLp) ∧
    TendstoUniformly
      (fun (F : Finset ℕ) (x : EuclideanSpace ℝ (Fin d)) ↦
        ∑ k ∈ F, (frameDualGramCLM hf y_sample) k * (baileySINC (Real.pi • (x - t k)) : ℂ))
      f.eval atTop ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      f.eval x = ∑' k : ℕ,
        (∑' n : ℕ, frameDualGramEntry hf k n * f.eval (t n)) *
          (baileySINC (Real.pi • (x - t k)) : ℂ)) ∧
    (IsSelfAdjoint (frameDualGramCLM hf) ∧
      ContinuousLinearMap.IsPositive (frameDualGramCLM hf) ∧
      (IsUnit (frameDualGramCLM hf) ↔
        ∃ A' B' : ℝ, InnerProductSpace.IsRieszBasis ℂ
          (fun n : ℕ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
            expRestrictLp (piCube d) (t n)) A' B')) := by
  intro hv_exp y_sample
  let Φ := baileyFourierRestrictEquiv (piCube d) (measurableSet_piCube d)
  let c_scale : ℂ := (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  let c_inv : ℂ := (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  have hc_mul : c_scale * c_inv = 1 := by
    dsimp only [c_scale, c_inv]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  let f_frame : ℕ → Lp ℂ 2 (volume.restrict (piCube d)) :=
    fun n ↦ c_scale • expRestrictLp (piCube d) (t n)
  have hΦ_fk : ∀ k : ℕ, Φ (f_frame k) = c_inv • sincShiftPW (t k) := fun k ↦ by
    dsimp only [f_frame, Φ]
    rw [map_smul, sincShiftPW_def,
      scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube d) (t k), smul_smul]
    dsimp only [c_scale, c_inv]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) = -(d : ℝ) / 2 by ring]
  let L_sinc : Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] PaleyWienerSpace (piCube d) :=
    c_scale • Φ.toContinuousLinearMap
  have hLsinc_fk : ∀ k : ℕ, L_sinc (f_frame k) = sincShiftPW (t k) := fun k ↦ by
    dsimp only [L_sinc]
    rw [smul_apply, ContinuousLinearEquiv.coe_coe, hΦ_fk k, smul_smul, hc_mul, one_smul]
  let b_lp : lp (fun _ : ℕ ↦ ℂ) 2 := frameDualGramCLM hf y_sample
  let S_sum : PaleyWienerSpace (piCube d) := L_sinc (hf.isBesselFamily.synthesisCLM b_lp)
  have hhas_S : HasSum (fun k : ℕ ↦ b_lp k • sincShiftPW (t k)) S_sum := by
    have hs := (hf.isBesselFamily.hasSum_synthesisCLM b_lp).map L_sinc L_sinc.continuous
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_smul, hLsinc_fk k]
  have hS_eq_f : S_sum = f := by
    have hy_eq : y_sample = c_inv • hf.isBesselFamily.analysisCLM (Φ.symm f) := by
      ext n
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.IsBesselFamily.analysisCLM_apply, sampleSeqLp_apply, inner_smul_left]
      dsimp only [c_scale, c_inv, Φ]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul,
        ← RKHS.inner_scalarKer_left (t n) f,
        scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube d) (t n)]
      have hf_eq : f = Φ (Φ.symm f) := (Φ.apply_symm_apply f).symm
      conv_lhs =>
        rw [hf_eq, inner_smul_left, inner_baileyFourierRestrictEquiv (measurableSet_piCube d)]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
        one_mul]
    dsimp only [S_sum, b_lp, L_sinc]
    rw [hy_eq, map_smul, map_smul, synthesisCLM_frameDualGramCLM_analysisCLM hf (Φ.symm f),
      smul_apply, ContinuousLinearEquiv.coe_coe, map_smul, Φ.apply_symm_apply, smul_smul, hc_mul,
      one_smul]
  have hhas_f : HasSum (fun k : ℕ ↦ b_lp k • sincShiftPW (t k)) f := hS_eq_f ▸ hhas_S
  have hE_vol : volume (piCube d) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  refine ⟨hhas_f, ?_, ?_, ?_,
    isSelfAdjoint_frameDualGramCLM hf, isPositive_frameDualGramCLM hf,
    isUnit_frameDualGramCLM_iff_exists_isRieszBasis hf⟩
  · have hlp := (hhas_f.map (PaleyWienerSpace.toLpLI (piCube d))
      (PaleyWienerSpace.toLpLI (piCube d)).continuous).tendsto_sum_nat
    refine hlp.congr fun N ↦ ?_
    dsimp only [Function.comp_def, b_lp]
    simp only [PaleyWienerSpace.toLpLI_apply, PaleyWienerSpace.toLp_smul]
  · have htu := PaleyWienerSpace.tendstoUniformly_of_tendsto hE_vol hhas_f
    rw [SummationFilter.unconditional_filter] at htu
    refine (tendstoUniformly_congr (Eventually.of_forall fun F ↦ funext fun x ↦ ?_)).mp htu
    rw [← PaleyWienerSpace.evalCLM_apply hE_vol x, map_sum (PaleyWienerSpace.evalCLM hE_vol x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PaleyWienerSpace.evalCLM_apply, PaleyWienerSpace.eval_smul hE_vol, sincShiftPW_eval]
  · intro x
    have hmap := hhas_f.map (PaleyWienerSpace.evalCLM hE_vol x)
      (PaleyWienerSpace.evalCLM hE_vol x).continuous
    have hsum_pt : HasSum
        (fun k : ℕ ↦ b_lp k * (baileySINC (Real.pi • (x - t k)) : ℂ)) (f.eval x) := by
      refine hmap.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [PaleyWienerSpace.evalCLM_apply, PaleyWienerSpace.eval_smul hE_vol, sincShiftPW_eval]
    rw [← hsum_pt.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    congr 1
    dsimp only [b_lp]
    rw [← (hasSum_frameDualGramEntry_mul hf y_sample k).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [sampleSeqLp_apply, PaleyWienerSpace.coe_apply_eq_eval]

/-- **Beurling lattice non-vacuity witness (`main.tex:441–450`)**: for `0 < d`, any compact
`0 ∈ E ⊆ Metric.closedBall 0 1` satisfying `∀ μ > 1, E ⊆ interior (μ • E)`, and any `r > 1`, the
scaled Beurling lattice `t_n = (π / (2√d)) • z_n` (`z : ℕ ≃ (Fin d → ℤ)`) is uniformly
separated, produces a Hilbert frame `(expRestrictLp E (t n))` of `L²(E)`, and admits a smooth
Schwartz kernel `g` reconstructing every `f : PaleyWienerSpace E` via Theorem 3.1. -/
theorem beurling_lattice_oversampling_witness {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ E)
    (hsub : ∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E))
    (hE_ball : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {r : ℝ} (hr : 1 < r) :
    have : IsFiniteMeasure (volume.restrict E) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (r • E)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hE.smul r).measure_lt_top⟩
    ∃ (t : ℕ → EuclideanSpace ℝ (Fin d)) (A B : ℝ)
      (hf : InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp E (t n)) A B)
      (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (hg_zero : ∀ ξ ∉ r • E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0),
      IsUniformlySeparated (Set.range t) ∧
      (∀ ξ ∈ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1) ∧
      ∀ f : PaleyWienerSpace E,
        let hE_sub : E ⊆ r • E := (hsub r hr).trans interior_subset
        let hE_r_meas : MeasurableSet (r • E) := (hE.smul r).measurableSet
        let hf_r := isHilbertFrame_expRestrictLp_smul (zero_lt_one.trans hr) hf
        let y_sample := sampleSeqLp hE_r_meas hf_r.isBesselFamily
          (⟨f.toLp, f.isPaleyWiener.mono hE_sub⟩ : PaleyWienerSpace (r • E))
        let gPW := schwartzToPW g (r • E) hg_zero
        let coeff : ℕ → ℂ := fun k ↦
          (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * (frameDualGramCLM hf y_sample) k
        HasSum (fun k : ℕ ↦ coeff k • translatePW hE_r_meas gPW (r⁻¹ • t k))
          (⟨f.toLp, f.isPaleyWiener.mono hE_sub⟩ : PaleyWienerSpace (r • E)) := by
  intro hfin_E hfin_rE
  have : IsFiniteMeasure (volume.restrict E) := hfin_E
  have : IsFiniteMeasure (volume.restrict (r • E)) := hfin_rE
  obtain ⟨hsep_Z, _, hframe_Z⟩ := MeasureTheory.beurling_lattice_witness hd
  obtain ⟨A, B, hf_Z⟩ := hframe_Z hE.measurableSet hE_ball
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let e : ℕ ≃ (Fin d → ℤ) := (Classical.choice (nonempty_denumerable (Fin d → ℤ))).eqv.symm
  let t : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec (e n)
  have hrange_eq : Set.range t =
      Set.range (fun k : Fin d → ℤ ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec k) := by
    ext x
    simp only [Set.mem_range, t]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simp [hk]⟩⟩
  have hf : InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp E (t n)) A B := by
    have hcomp := (InnerProductSpace.isHilbertFrame_comp_equiv_iff
      (v := fun k : Fin d → ℤ ↦ expRestrictLp E ((Real.pi / (2 * Real.sqrt d)) • zLatticeVec k))
      e).mpr hf_Z
    exact hcomp
  obtain ⟨g, _, hg_props, hg_one, hg_tsupp⟩ :=
    exists_schwartz_baileyFourierInv_bump hE hr (hsub r hr)
  have hg_zero : ∀ ξ ∉ r • E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0 :=
    fun ξ hnot ↦ image_eq_zero_of_notMem_tsupport
      (fun hmem ↦ hnot (interior_subset (hg_tsupp hmem)))
  refine ⟨t, A, B, hf, g, hg_zero, ?_, hg_one, fun f ↦ ?_⟩
  · rw [isUniformlySeparated_def, hrange_eq]
    exact hsep_Z
  · exact (multidimensional_oversampling_theorem hE h0 hsub hf hr g
      (fun ξ ↦ (hg_props ξ).2.1) hg_one hg_zero le_rfl f).1

/-- Beurling half-separation radius `r(Λ) := (1/2) inf_{λ ≠ μ ∈ Λ} ‖λ - μ‖_2` (`main.tex:446`). -/
def beurlingSeparationRadius {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2 : ℝ) * ⨅ p : {p : Λ × Λ // p.1 ≠ p.2},
    ‖(p.1.1 : EuclideanSpace ℝ (Fin d)) - (p.1.2 : EuclideanSpace ℝ (Fin d))‖

theorem beurlingSeparationRadius_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    beurlingSeparationRadius Λ =
      (1 / 2 : ℝ) * ⨅ p : {p : Λ × Λ // p.1 ≠ p.2},
        ‖(p.1.1 : EuclideanSpace ℝ (Fin d)) - (p.1.2 : EuclideanSpace ℝ (Fin d))‖ :=
  rfl

/-- Beurling covering radius `R(Λ) := sup_{ξ ∈ ℝ^d} inf_{λ ∈ Λ} ‖λ - ξ‖_2` (`main.tex:447`, with
the typographical `μ` corrected to `ξ`). -/
def beurlingCoveringRadius {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ ξ : EuclideanSpace ℝ (Fin d), ⨅ x : Λ, ‖(x : EuclideanSpace ℝ (Fin d)) - ξ‖

theorem beurlingCoveringRadius_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    beurlingCoveringRadius Λ =
      ⨆ ξ : EuclideanSpace ℝ (Fin d), ⨅ x : Λ, ‖(x : EuclideanSpace ℝ (Fin d)) - ξ‖ :=
  rfl

/-- **Theorem 3.4** (`main.tex:443–450`, Beurling's multidimensional exponential frame theorem):
if `Λ ⊆ ℝ^d` is uniformly discrete and has covering radius `ρ < π / 2`, then for every measurable
subset `E ⊆ Metric.closedBall 0 1` (in particular, when `0 < volume E`), the family
`{expRestrictLp E λ}_{λ ∈ Λ}` (`ξ ↦ e^{i ⟪ξ, λ⟫}`) is a Hilbert frame for `L²(E)`. -/
theorem beurling_multidimensional_frame_theorem {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ : ρ < Real.pi / 2)
    (hΛ_ud : Metric.IsUniformlyDiscrete Λ) (hΛ_cov : Metric.HasCoveringRadiusLe ρ Λ)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    have : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr
          (ne_top_of_le_ne_top (MeasureTheory.volume_closedBall_ne_top d 0 1)
            (measure_mono hE_sub))⟩
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun x : Λ ↦ expRestrictLp E (x : EuclideanSpace ℝ (Fin d))) A B := by
  intro hfin
  have : IsFiniteMeasure (volume.restrict E) := hfin
  obtain ⟨A, B, hA, hAB, hframe⟩ :=
    InnerProductSpace.exists_isHilbertFrame_expBasisLp_of_hasCoveringRadiusLe hρ hΛ_ud hΛ_cov
  exact ⟨A, B, hA, hAB, hframe E hE_meas hE_sub⟩

/-- **Theorem 3.4 (Infimum/supremum radii formulation, `main.tex:443–450`)**: if `Λ ⊆ ℝ^d` is
nonempty, satisfies `r(Λ) > 0` whenever `Λ` has at least two points (`Λ.Subsingleton ∨ 0 < r(Λ)`),
has bounded-above point-to-set distances with `R(Λ) < π / 2`, and `E ⊆ Metric.closedBall 0 1` is a
measurable subset with `0 < volume E`, then `{expRestrictLp E λ}_{λ ∈ Λ}` is a Hilbert frame for
`L²(E)`. -/
theorem beurling_multidimensional_frame_theorem_radii {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ_ne : Λ.Nonempty)
    (hsep : Λ.Subsingleton ∨ 0 < beurlingSeparationRadius Λ)
    (hbdd : BddAbove (Set.range fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ⨅ x : Λ, ‖(x : EuclideanSpace ℝ (Fin d)) - ξ‖))
    (hcov : beurlingCoveringRadius Λ < Real.pi / 2)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (_hE_pos : 0 < volume E) :
    have : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr
          (ne_top_of_le_ne_top (MeasureTheory.volume_closedBall_ne_top d 0 1)
            (measure_mono hE_sub))⟩
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun x : Λ ↦ expRestrictLp E (x : EuclideanSpace ℝ (Fin d))) A B := by
  intro hfin
  have : IsFiniteMeasure (volume.restrict E) := hfin
  have : Nonempty Λ := hΛ_ne.to_subtype
  have hΛ_ud : Metric.IsUniformlyDiscrete Λ := by
    rcases hsep with hsub | hr_pos
    · exact ⟨1, zero_lt_one, fun x hx y hy hne ↦ absurd (hsub hx hy) hne⟩
    · refine ⟨2 * beurlingSeparationRadius Λ, by positivity, fun x hx y hy hne ↦ ?_⟩
      have hp_ne : (⟨x, hx⟩ : Λ) ≠ ⟨y, hy⟩ := Subtype.coe_ne_coe.mp hne
      have hbdd_inf : BddBelow (Set.range fun p : {p : Λ × Λ // p.1 ≠ p.2} ↦
          ‖(p.1.1 : EuclideanSpace ℝ (Fin d)) - (p.1.2 : EuclideanSpace ℝ (Fin d))‖) :=
        ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
      have hle := ciInf_le hbdd_inf ⟨(⟨x, hx⟩, ⟨y, hy⟩), hp_ne⟩
      change 2 * beurlingSeparationRadius Λ ≤ dist x y
      rw [dist_eq_norm]
      have hr_def : 2 * beurlingSeparationRadius Λ =
          ⨅ p : {p : Λ × Λ // p.1 ≠ p.2},
            ‖(p.1.1 : EuclideanSpace ℝ (Fin d)) - (p.1.2 : EuclideanSpace ℝ (Fin d))‖ := by
        rw [beurlingSeparationRadius_def]; ring
      exact hr_def.trans_le hle
  have hR_nn : 0 ≤ beurlingCoveringRadius Λ := by
    rw [beurlingCoveringRadius_def]
    refine Real.iSup_nonneg fun ξ ↦ le_ciInf fun x ↦ norm_nonneg _
  let ρ : ℝ := (beurlingCoveringRadius Λ + Real.pi / 2) / 2
  have hρ_lt : ρ < Real.pi / 2 := by dsimp only [ρ]; linarith
  have hR_lt_ρ : beurlingCoveringRadius Λ < ρ := by dsimp only [ρ]; linarith
  have hΛ_cov : Metric.HasCoveringRadiusLe ρ Λ := by
    refine ⟨by linarith, fun ξ ↦ ?_⟩
    have hinf_le : (⨅ x : Λ, ‖(x : EuclideanSpace ℝ (Fin d)) - ξ‖) ≤
        beurlingCoveringRadius Λ := le_ciSup hbdd ξ
    have hinf_lt : (⨅ x : Λ, ‖(x : EuclideanSpace ℝ (Fin d)) - ξ‖) < ρ :=
      hinf_le.trans_lt hR_lt_ρ
    obtain ⟨x, hx_lt⟩ := (ciInf_lt_iff ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩).mp hinf_lt
    refine ⟨x.1, x.2, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hx_lt.le
  exact beurling_multidimensional_frame_theorem hρ_lt hΛ_ud hΛ_cov hE_meas hE_sub

end OversamplingAndNonOversampling

end Papers.arxiv_1009_2043
