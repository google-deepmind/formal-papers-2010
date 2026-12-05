module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1010_0337.Defs
public import Papers.arxiv_1010_0337.MultisymplecticForms
public import Papers.arxiv_1010_0337.MultisymplecticComponents
public import Papers.arxiv_1010_0337.MultisymplecticForwardPDEs
public import Papers.arxiv_1010_0337.MultisymplecticDiscrepancyPDEs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local Potential Construction for Multisymplectic Hamiltonian Vector Fields

This module proves the forward integrability theorem on coordinate balls for Theorem 1
of Forger and Salles (`arXiv:1010.0337v1`): when `2 ≤ n = k + 2` and `0 < N`, any
smooth locally multihamiltonian vector field `X` on `Metric.ball z₀ r` admits smooth potential
functions `f₀^μ(x, q)` independent of `(p_i^μ, p)` satisfying the repaired component equations.

## Main declarations

- `exists_components_of_locallyMultihamiltonianOn_ball`: constructs smooth potentials `f₀^μ` on
  `Metric.ball z₀ r` via the Poincaré lemma in the fiber coordinates `q^i` followed by an FTC
  quadrature in `x^0`.

## Source correspondence

- Section 2 (`main.tex`, lines 321–364): Theorem 1,
  forward direction.
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap

/-! ### Private Ball Geometry and Unit-Interval Quadrature Helpers -/

private lemma mem_ball_ext {n N : ℕ} {z z₀ : ExtendedMultiphaseCoord n N} {r : ℝ} :
    z ∈ Metric.ball z₀ r ↔
      z.1 ∈ Metric.ball z₀.1 r ∧ z.2.1 ∈ Metric.ball z₀.2.1 r ∧
      z.2.2.1 ∈ Metric.ball z₀.2.2.1 r ∧ z.2.2.2 ∈ Metric.ball z₀.2.2.2 r := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

private noncomputable def unitIntervalMeasure : MeasureTheory.Measure unitInterval :=
  MeasureTheory.volume.comap Subtype.val

private lemma unitIntervalMeasure_isFinite :
    MeasureTheory.IsFiniteMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype]
  exact Real.volume_Icc.symm ▸ by norm_num

private lemma integral_unitIntervalMeasure_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    (∫ t : unitInterval, g (t : ℝ) ∂unitIntervalMeasure) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.integral_subtype_comap measurableSet_Icc g

private lemma fderiv_apply_const_along_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    {v : E} (hv : ∀ y ∈ U, fderiv ℝ g y v = 0) {z : E} (hz : z ∈ U) (w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) z w = 0 := by
  have hev : (fun y ↦ fderiv ℝ g y v) =ᶠ[nhds z] 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy; exact hv y hy
  rw [hev.fderiv_eq]; simp

/-! ### Independence of `multiQDiscrepancy` and `multiEDiscrepancy` from `(p_i^μ, p)` -/

private lemma multiQDiscrepancy_eq_at_p₀ {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X)
    (i : Fin N) (μ : Fin (k + 2)) {z : ExtendedMultiphaseCoord (k + 2) N}
    (hz : z ∈ Metric.ball z₀ r) :
    multiQDiscrepancy X i μ (z.1, z.2.1, z₀.2.2) = multiQDiscrepancy X i μ z := by
  have hz_mem := mem_ball_ext.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  have hstep1 : multiQDiscrepancy X i μ (z.1, z.2.1, z₀.2.2.1, z.2.2.2) =
      multiQDiscrepancy X i μ z := by
    let ψ : (Fin N × Fin (k + 2) → ℝ) → ℝ :=
      fun p ↦ multiQDiscrepancy X i μ (z.1, z.2.1, p, z.2.2.2)
    have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.2.1 r) := fun p hp ↦ by
      have hslice : ContDiff ℝ (⊤ : ℕ∞)
          (fun p' : Fin N × Fin (k + 2) → ℝ ↦ (z.1, z.2.1, p', z.2.2.2)) :=
        contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have hd := (multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX i μ).comp hslice.contDiffOn
        (fun p' hp' ↦ mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, hp', hz_mem.2.2.2⟩)
      exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
        |>.differentiableWithinAt
    have hψ_const : ∀ p ∈ Metric.ball z₀.2.2.1 r,
        fderivWithin ℝ ψ (Metric.ball z₀.2.2.1 r) p = 0 := by
      intro p hp
      have hzp : (z.1, z.2.1, p, z.2.2.2) ∈ Metric.ball z₀ r :=
        mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, hp, hz_mem.2.2.2⟩
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hp]
      let emb : (Fin N × Fin (k + 2) → ℝ) →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
        (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
          ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) _).comp
            (ContinuousLinearMap.inl ℝ (Fin N × Fin (k + 2) → ℝ) ℝ))
      have hψ_comp : ψ = multiQDiscrepancy X i μ ∘ fun p' ↦ (z.1, z.2.1, 0, z.2.2.2) + emb p' := by
        ext p'; simp [ψ, emb]
      have hpt : (z.1, z.2.1, 0, z.2.2.2) + emb p = (z.1, z.2.1, p, z.2.2.2) := by
        ext <;> simp [emb]
      have hdiff : DifferentiableAt ℝ (multiQDiscrepancy X i μ)
          ((z.1, z.2.1, 0, z.2.2.2) + emb p) := by
        rw [hpt]
        exact ((multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX i μ).contDiffAt
          (Metric.isOpen_ball.mem_nhds hzp)).differentiableAt (by simp)
      have hshift : HasFDerivAt (fun p' ↦ (z.1, z.2.1, 0, z.2.2.2) + emb p') emb p := by
        simpa using emb.hasFDerivAt.const_add (z.1, z.2.1, 0, z.2.2.2)
      rw [hψ_comp, (hdiff.hasFDerivAt.comp p hshift).fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, zero_apply]
      have hemb : emb v = ∑ i : Fin N, ∑ κ : Fin (k + 2),
          v (i, κ) • basisP (n := k + 2) i κ := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext μ; simp [emb, basisP_def, Prod.fst_sum]
        · ext j; simp [emb, basisP_def, Prod.fst_sum, Prod.snd_sum]
        · ext ⟨j, κ⟩
          simp [emb, basisP_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, ite_and]
        · simp [emb, basisP_def, Prod.snd_sum]
      rw [hpt, hemb, _root_.map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [_root_.map_sum]
      refine Finset.sum_eq_zero fun κ _ ↦ ?_
      rw [map_smul, smul_eq_mul,
        multiQDiscrepancy_fderiv_p hN Metric.isOpen_ball hX hloc hzp _ i μ κ, mul_zero]
    exact (convex_ball z₀.2.2.1 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const
      (Metric.mem_ball_self hr) hz_mem.2.2.1
  have hstep2 : multiQDiscrepancy X i μ (z.1, z.2.1, z₀.2.2.1, z₀.2.2.2) =
      multiQDiscrepancy X i μ (z.1, z.2.1, z₀.2.2.1, z.2.2.2) := by
    let ψ : ℝ → ℝ := fun e ↦ multiQDiscrepancy X i μ (z.1, z.2.1, z₀.2.2.1, e)
    have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.2.2 r) := fun e he ↦ by
      have hslice : ContDiff ℝ (⊤ : ℕ∞)
          (fun e' : ℝ ↦ (z.1, z.2.1, z₀.2.2.1, e')) :=
        contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hd := (multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX i μ).comp hslice.contDiffOn
        (fun e' he' ↦ mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, he'⟩)
      exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds he)).differentiableAt (by simp)
        |>.differentiableWithinAt
    have hψ_const : ∀ e ∈ Metric.ball z₀.2.2.2 r,
        fderivWithin ℝ ψ (Metric.ball z₀.2.2.2 r) e = 0 := by
      intro e he
      have hze : (z.1, z.2.1, z₀.2.2.1, e) ∈ Metric.ball z₀ r :=
        mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, he⟩
      rw [fderivWithin_of_isOpen Metric.isOpen_ball he]
      let emb : ℝ →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
        (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
          ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) _).comp
            (ContinuousLinearMap.inr ℝ (Fin N × Fin (k + 2) → ℝ) ℝ))
      have hψ_comp : ψ = multiQDiscrepancy X i μ ∘ fun e' ↦ (z.1, z.2.1, z₀.2.2.1, 0) + emb e' := by
        ext e'; simp [ψ, emb]
      have hpt : (z.1, z.2.1, z₀.2.2.1, 0) + emb e = (z.1, z.2.1, z₀.2.2.1, e) := by
        ext <;> simp [emb]
      have hdiff : DifferentiableAt ℝ (multiQDiscrepancy X i μ)
          ((z.1, z.2.1, z₀.2.2.1, 0) + emb e) := by
        rw [hpt]
        exact ((multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX i μ).contDiffAt
          (Metric.isOpen_ball.mem_nhds hze)).differentiableAt (by simp)
      have hshift : HasFDerivAt (fun e' ↦ (z.1, z.2.1, z₀.2.2.1, 0) + emb e') emb e := by
        simpa using emb.hasFDerivAt.const_add (z.1, z.2.1, z₀.2.2.1, 0)
      rw [hψ_comp, (hdiff.hasFDerivAt.comp e hshift).fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, zero_apply]
      have hemb : emb v = v • basisE (k + 2) N := by
        ext m <;> simp [emb, basisE_def]
      rw [hpt, hemb, map_smul, smul_eq_mul,
        multiQDiscrepancy_fderiv_e hN Metric.isOpen_ball hX hloc hze i μ, mul_zero]
    exact (convex_ball z₀.2.2.2 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const
      (Metric.mem_ball_self hr) hz_mem.2.2.2
  exact hstep2.trans hstep1

private lemma multiEDiscrepancy_eq_at_p₀ {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ Metric.ball z₀ r) :
    multiEDiscrepancy X (z.1, z.2.1, z₀.2.2) = multiEDiscrepancy X z := by
  have hz_mem := mem_ball_ext.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  have hstep1 : multiEDiscrepancy X (z.1, z.2.1, z₀.2.2.1, z.2.2.2) =
      multiEDiscrepancy X z := by
    let ψ : (Fin N × Fin (k + 2) → ℝ) → ℝ :=
      fun p ↦ multiEDiscrepancy X (z.1, z.2.1, p, z.2.2.2)
    have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.2.1 r) := fun p hp ↦ by
      have hslice : ContDiff ℝ (⊤ : ℕ∞)
          (fun p' : Fin N × Fin (k + 2) → ℝ ↦ (z.1, z.2.1, p', z.2.2.2)) :=
        contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have hd := (multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).comp hslice.contDiffOn
        (fun p' hp' ↦ mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, hp', hz_mem.2.2.2⟩)
      exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
        |>.differentiableWithinAt
    have hψ_const : ∀ p ∈ Metric.ball z₀.2.2.1 r,
        fderivWithin ℝ ψ (Metric.ball z₀.2.2.1 r) p = 0 := by
      intro p hp
      have hzp : (z.1, z.2.1, p, z.2.2.2) ∈ Metric.ball z₀ r :=
        mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, hp, hz_mem.2.2.2⟩
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hp]
      let emb : (Fin N × Fin (k + 2) → ℝ) →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
        (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
          ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) _).comp
            (ContinuousLinearMap.inl ℝ (Fin N × Fin (k + 2) → ℝ) ℝ))
      have hψ_comp : ψ = multiEDiscrepancy X ∘ fun p' ↦ (z.1, z.2.1, 0, z.2.2.2) + emb p' := by
        ext p'; simp [ψ, emb]
      have hpt : (z.1, z.2.1, 0, z.2.2.2) + emb p = (z.1, z.2.1, p, z.2.2.2) := by
        ext <;> simp [emb]
      have hdiff : DifferentiableAt ℝ (multiEDiscrepancy X)
          ((z.1, z.2.1, 0, z.2.2.2) + emb p) := by
        rw [hpt]
        exact ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
          (Metric.isOpen_ball.mem_nhds hzp)).differentiableAt (by simp)
      have hshift : HasFDerivAt (fun p' ↦ (z.1, z.2.1, 0, z.2.2.2) + emb p') emb p := by
        simpa using emb.hasFDerivAt.const_add (z.1, z.2.1, 0, z.2.2.2)
      rw [hψ_comp, (hdiff.hasFDerivAt.comp p hshift).fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, zero_apply]
      have hemb : emb v = ∑ i : Fin N, ∑ κ : Fin (k + 2),
          v (i, κ) • basisP (n := k + 2) i κ := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext μ; simp [emb, basisP_def, Prod.fst_sum]
        · ext j; simp [emb, basisP_def, Prod.fst_sum, Prod.snd_sum]
        · ext ⟨j, κ⟩
          simp [emb, basisP_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, ite_and]
        · simp [emb, basisP_def, Prod.snd_sum]
      rw [hpt, hemb, _root_.map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [_root_.map_sum]
      refine Finset.sum_eq_zero fun κ _ ↦ ?_
      rw [map_smul, smul_eq_mul,
        multiEDiscrepancy_fderiv_p hN Metric.isOpen_ball hX hloc hzp i κ, mul_zero]
    exact (convex_ball z₀.2.2.1 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const
      (Metric.mem_ball_self hr) hz_mem.2.2.1
  have hstep2 : multiEDiscrepancy X (z.1, z.2.1, z₀.2.2.1, z₀.2.2.2) =
      multiEDiscrepancy X (z.1, z.2.1, z₀.2.2.1, z.2.2.2) := by
    let ψ : ℝ → ℝ := fun e ↦ multiEDiscrepancy X (z.1, z.2.1, z₀.2.2.1, e)
    have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.2.2 r) := fun e he ↦ by
      have hslice : ContDiff ℝ (⊤ : ℕ∞)
          (fun e' : ℝ ↦ (z.1, z.2.1, z₀.2.2.1, e')) :=
        contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have hd := (multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).comp hslice.contDiffOn
        (fun e' he' ↦ mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, he'⟩)
      exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds he)).differentiableAt (by simp)
        |>.differentiableWithinAt
    have hψ_const : ∀ e ∈ Metric.ball z₀.2.2.2 r,
        fderivWithin ℝ ψ (Metric.ball z₀.2.2.2 r) e = 0 := by
      intro e he
      have hze : (z.1, z.2.1, z₀.2.2.1, e) ∈ Metric.ball z₀ r :=
        mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, he⟩
      rw [fderivWithin_of_isOpen Metric.isOpen_ball he]
      let emb : ℝ →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
        (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
          ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) _).comp
            (ContinuousLinearMap.inr ℝ (Fin N × Fin (k + 2) → ℝ) ℝ))
      have hψ_comp : ψ = multiEDiscrepancy X ∘ fun e' ↦ (z.1, z.2.1, z₀.2.2.1, 0) + emb e' := by
        ext e'; simp [ψ, emb]
      have hpt : (z.1, z.2.1, z₀.2.2.1, 0) + emb e = (z.1, z.2.1, z₀.2.2.1, e) := by
        ext <;> simp [emb]
      have hdiff : DifferentiableAt ℝ (multiEDiscrepancy X)
          ((z.1, z.2.1, z₀.2.2.1, 0) + emb e) := by
        rw [hpt]
        exact ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
          (Metric.isOpen_ball.mem_nhds hze)).differentiableAt (by simp)
      have hshift : HasFDerivAt (fun e' ↦ (z.1, z.2.1, z₀.2.2.1, 0) + emb e') emb e := by
        simpa using emb.hasFDerivAt.const_add (z.1, z.2.1, z₀.2.2.1, 0)
      rw [hψ_comp, (hdiff.hasFDerivAt.comp e hshift).fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, zero_apply]
      have hemb : emb v = v • basisE (k + 2) N := by
        ext m <;> simp [emb, basisE_def]
      rw [hpt, hemb, map_smul, smul_eq_mul,
        multiEDiscrepancy_fderiv_e hN Metric.isOpen_ball hX hloc hze, mul_zero]
    exact (convex_ball z₀.2.2.2 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const
      (Metric.mem_ball_self hr) hz_mem.2.2.2
  exact hstep2.trans hstep1

/-! ### Fiber Poincaré Potential `multiQPotential` -/

private noncomputable def multiQPotential {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z₀ : ExtendedMultiphaseCoord (m + 1) N) (μ : Fin (m + 1))
    (z : ExtendedMultiphaseCoord (m + 1) N) : ℝ :=
  ∫ t : unitInterval, (∑ i : Fin N,
    multiQDiscrepancy X i μ (z.1, AffineMap.lineMap z₀.2.1 z.2.1 (t : ℝ), z₀.2.2) *
      (z.2.1 i - z₀.2.1 i)) ∂unitIntervalMeasure

private lemma multiQPotential_contDiffOn {m N : ℕ}
    {z₀ : ExtendedMultiphaseCoord (m + 1) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) (μ : Fin (m + 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiQPotential X z₀ μ) (Metric.ball z₀ r) := by
  have := unitIntervalMeasure_isFinite
  let φ : ExtendedMultiphaseCoord (m + 1) N × ℝ → ExtendedMultiphaseCoord (m + 1) N :=
    fun p ↦ (p.1.1, AffineMap.lineMap z₀.2.1 p.1.2.1 p.2, z₀.2.2)
  let W : Set (ExtendedMultiphaseCoord (m + 1) N × ℝ) := φ ⁻¹' Metric.ball z₀ r
  have hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hx : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hq : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
    have ht : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.2) :=
      contDiff_snd
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦
        (1 - p.2) • z₀.2.1 + p.2 • p.1.2.1) :=
      ((contDiff_const.sub ht).smul contDiff_const).add (ht.smul hq)
    have hφ_eq : φ = fun p ↦ (p.1.1, (1 - p.2) • z₀.2.1 + p.2 • p.1.2.1, z₀.2.2) := by
      ext p i <;> simp [φ, AffineMap.lineMap_apply_module]
    rw [hφ_eq]
    exact hx.prodMk (hline.prodMk contDiff_const)
  have hW_open : IsOpen W := Metric.isOpen_ball.preimage hφ_cont.continuous
  let F : ExtendedMultiphaseCoord (m + 1) N × ℝ → ℝ := fun p ↦
    ∑ i : Fin N, multiQDiscrepancy X i μ (φ p) * (p.1.2.1 i - z₀.2.1 i)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F W := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hdisc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ multiQDiscrepancy X i μ (φ p)) W :=
      (multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX i μ).comp hφ_cont.contDiffOn
        fun _ h ↦ h
    have hq : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.2.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    exact hdisc.mul (hq.sub contDiff_const).contDiffOn
  have hUW : ∀ z ∈ Metric.ball z₀ r, ∀ t : unitInterval, (z, (t : ℝ)) ∈ W := by
    intro z hz t
    have hz_mem := mem_ball_ext.mp hz
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
    refine mem_ball_ext.mpr ⟨hz_mem.1, ?_, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    exact (convex_ball z₀.2.1 r).lineMap_mem (Metric.mem_ball_self hr) hz_mem.2.1 t.2
  have hpot : multiQPotential X z₀ μ =
      fun z ↦ ∫ t : unitInterval, (1 : ℝ) • F (z, (t : ℝ)) ∂unitIntervalMeasure := by
    ext z; simp [multiQPotential, F, φ]
  rw [hpot]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (MeasureTheory.integrable_const 1)
    continuous_subtype_val hW_open hF_smooth hUW

private lemma multiQPotential_fderiv_vert {m N : ℕ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (z₀ : ExtendedMultiphaseCoord (m + 1) N) (μ : Fin (m + 1))
    (z : ExtendedMultiphaseCoord (m + 1) N) {v : ExtendedMultiphaseCoord (m + 1) N}
    (hv1 : v.1 = 0) (hv2 : v.2.1 = 0) :
    fderiv ℝ (multiQPotential X z₀ μ) z v = 0 := by
  have hconst : (fun t : ℝ ↦ multiQPotential X z₀ μ (z + t • v)) =
      fun _ ↦ multiQPotential X z₀ μ z := by
    ext t; simp [multiQPotential, hv1, hv2]
  have hderiv : deriv (fun t : ℝ ↦ multiQPotential X z₀ μ (z + t • v)) 0 = 0 := by
    rw [hconst, deriv_const]
  by_cases hdiff : DifferentiableAt ℝ (multiQPotential X z₀ μ) z
  · have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hpt : z + (0 : ℝ) • v = z := by simp
    have hdiff' : DifferentiableAt ℝ (multiQPotential X z₀ μ) (z + (0 : ℝ) • v) := by
      rw [hpt]; exact hdiff
    have hcomp := (hdiff'.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
    rw [hpt] at hcomp
    change deriv (fun t : ℝ ↦ multiQPotential X z₀ μ (z + t • v)) 0 =
      fderiv ℝ (multiQPotential X z₀ μ) z v at hcomp
    rw [← hcomp, hderiv]
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma multiQPotential_fderiv_q {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X)
    (μ : Fin (k + 2)) (i : Fin N) {z : ExtendedMultiphaseCoord (k + 2) N}
    (hz : z ∈ Metric.ball z₀ r) :
    fderiv ℝ (multiQPotential X z₀ μ) z (basisQ i) = multiQDiscrepancy X i μ z := by
  have hz_mem := mem_ball_ext.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  let coordForm : Fin N → (Fin N → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun j ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
  have hcoordForm : ∀ (j : Fin N) (v : Fin 1 → Fin N → ℝ), coordForm j v = v 0 j := by
    intro j v
    change ((ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)).toAlternatingMap) v = _
    rw [ContinuousAlternatingMap.ofSubsingleton_toAlternatingMap]
    rfl
  let α : (Fin N → ℝ) → (Fin N → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun q ↦
    ∑ j : Fin N, multiQDiscrepancy X j μ (z.1, q, z₀.2.2) • coordForm j
  have hα_smooth : ContDiffOn ℝ (⊤ : ℕ∞) α (Metric.ball z₀.2.1 r) := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin N → ℝ ↦ (z.1, q, z₀.2.2)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hmap : Set.MapsTo (fun q : Fin N → ℝ ↦ (z.1, q, z₀.2.2))
        (Metric.ball z₀.2.1 r) (Metric.ball z₀ r) := fun q hq ↦
      mem_ball_ext.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    exact ((multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX j μ).comp hslice.contDiffOn
      hmap).smul contDiff_const.contDiffOn
  have hα_closed : ∀ q ∈ Metric.ball z₀.2.1 r, extDeriv α q = 0 := by
    intro q hq
    have hzq : (z.1, q, z₀.2.2) ∈ Metric.ball z₀ r :=
      mem_ball_ext.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    have hα_diff : DifferentiableAt ℝ α q :=
      (hα_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)
    ext u
    rw [show u = ![u 0, u 1] by funext l; fin_cases l <;> rfl]
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hα_diff (u 0) (u 1),
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    have hα_eval : ∀ w : Fin N → ℝ,
        (fun q' : Fin N → ℝ ↦ α q' (fun _ ↦ w)) =
          fun q' ↦ ∑ j : Fin N, multiQDiscrepancy X j μ (z.1, q', z₀.2.2) * w j := by
      intro w; ext q'
      simp only [α, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, hcoordForm]
    have hdisc_diff : ∀ j : Fin N,
        DifferentiableAt ℝ (fun q' : Fin N → ℝ ↦ multiQDiscrepancy X j μ (z.1, q', z₀.2.2)) q := by
      intro j
      have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Fin N → ℝ ↦ (z.1, q', z₀.2.2)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hmap : Set.MapsTo (fun q' : Fin N → ℝ ↦ (z.1, q', z₀.2.2))
          (Metric.ball z₀.2.1 r) (Metric.ball z₀ r) := fun q' hq' ↦
        mem_ball_ext.mpr ⟨hz_mem.1, hq', Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      exact (((multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX j μ).comp hslice.contDiffOn
        hmap).contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)
    have hslice_deriv : ∀ (j : Fin N) (v : Fin N → ℝ),
        fderiv ℝ (fun q' ↦ multiQDiscrepancy X j μ (z.1, q', z₀.2.2)) q v =
          ∑ l : Fin N, v l * fderiv ℝ (multiQDiscrepancy X j μ) (z.1, q, z₀.2.2) (basisQ l) := by
      intro j v
      let emb : (Fin N → ℝ) →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
        (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
          (ContinuousLinearMap.inl ℝ (Fin N → ℝ) _)
      have hcomp : (fun q' ↦ multiQDiscrepancy X j μ (z.1, q', z₀.2.2)) =
          multiQDiscrepancy X j μ ∘ fun q' ↦ (z.1, 0, z₀.2.2) + emb q' := by
        ext q'; simp [emb]
      have hshift : HasFDerivAt (fun q' ↦ (z.1, 0, z₀.2.2) + emb q') emb q := by
        simpa using emb.hasFDerivAt.const_add (z.1, 0, z₀.2.2)
      have hpt : (z.1, 0, z₀.2.2) + emb q = (z.1, q, z₀.2.2) := by ext <;> simp [emb]
      have hd : DifferentiableAt ℝ (multiQDiscrepancy X j μ) ((z.1, 0, z₀.2.2) + emb q) := by
        rw [hpt]
        exact ((multiQDiscrepancy_contDiffOn Metric.isOpen_ball hX j μ).contDiffAt
          (Metric.isOpen_ball.mem_nhds hzq)).differentiableAt (by simp)
      rw [hcomp, (hd.hasFDerivAt.comp q hshift).fderiv, hpt, ContinuousLinearMap.comp_apply]
      have hv : emb v = ∑ l : Fin N, v l • basisQ (n := k + 2) (N := N) l := by
        ext m <;> simp [emb, basisQ_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
      rw [hv, _root_.map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hterm : ∀ w dir : Fin N → ℝ,
        fderiv ℝ (fun q' ↦ α q' (fun _ ↦ w)) q dir =
          ∑ j : Fin N, ∑ l : Fin N,
            w j * dir l * fderiv ℝ (multiQDiscrepancy X j μ) (z.1, q, z₀.2.2) (basisQ l) := by
      intro w dir
      rw [hα_eval w, fderiv_fun_sum fun j _ ↦ (hdisc_diff j).mul_const (w j), _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_mul_const (hdisc_diff j), _root_.smul_apply, smul_eq_mul,
        hslice_deriv j dir, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hterm (u 1) (u 0), hterm (u 0) (u 1)]
    have hswap : (∑ j : Fin N, ∑ l : Fin N,
          u 0 j * u 1 l * fderiv ℝ (multiQDiscrepancy X j μ) (z.1, q, z₀.2.2) (basisQ l)) =
        ∑ j : Fin N, ∑ l : Fin N,
          u 1 j * u 0 l * fderiv ℝ (multiQDiscrepancy X l μ) (z.1, q, z₀.2.2) (basisQ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [multiQDiscrepancy_fderiv_q_symm hN Metric.isOpen_ball hX hloc hzq j l μ, sub_self]
  have hstar : StarConvex ℝ z₀.2.1 (Metric.ball z₀.2.1 r) :=
    (convex_ball z₀.2.1 r).starConvex (Metric.mem_ball_self hr)
  have hpoinc := StarConvex.extDeriv_poincareHomotopy hstar Metric.isOpen_ball
    (hα_smooth.of_le (by simp)) hα_closed hz_mem.2.1
  have hpot_eq : ∀ q ∈ Metric.ball z₀.2.1 r,
      (TauCeti.poincareHomotopy z₀.2.1 α q) ![] = multiQPotential X z₀ μ (z.1, q, z₀.2.2) := by
    intro q hq
    rw [TauCeti.poincareHomotopy_apply]
    simp_rw [pow_zero, one_smul]
    let eval0 := ContinuousAlternatingMap.apply ℝ (Fin N → ℝ) ℝ
      (![] : Fin 0 → Fin N → ℝ)
    have hint_g : IntervalIntegrable (fun t : ℝ ↦
        (α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have ht_ball : AffineMap.lineMap z₀.2.1 q t ∈ Metric.ball z₀.2.1 r :=
        (convex_ball z₀.2.1 r).lineMap_mem (Metric.mem_ball_self hr) hq ht
      have hα_cont : ContinuousAt α (AffineMap.lineMap z₀.2.1 q t) :=
        hα_smooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)
      have hline_cont : Continuous (fun s : ℝ ↦ AffineMap.lineMap z₀.2.1 q s) := by
        simp_rw [AffineMap.lineMap_apply_module]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let hclm := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ)
        (n := 0)).toContinuousLinearMap).flip (q - z₀.2.1)
      have hcomp_fun : (fun s : ℝ ↦
          (α (AffineMap.lineMap z₀.2.1 q s)).curryLeft (q - z₀.2.1)) =
          hclm ∘ α ∘ (fun s ↦ AffineMap.lineMap z₀.2.1 q s) := by
        funext s; dsimp [hclm]; rfl
      rw [hcomp_fun]
      exact (hclm.continuous.continuousAt.comp
        (hα_cont.comp hline_cont.continuousAt)).continuousWithinAt
    have hcomm := eval0.intervalIntegral_comp_comm hint_g
    change eval0 (∫ t in (0 : ℝ)..1,
      (α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1)) = _
    have hrhs_eq := integral_unitIntervalMeasure_eq_intervalIntegral
      (fun s : ℝ ↦ ∑ j : Fin N,
        multiQDiscrepancy X j μ (z.1, AffineMap.lineMap z₀.2.1 q s, z₀.2.2) * (q j - z₀.2.1 j))
    rw [← hcomm, multiQPotential]
    change (∫ t in (0 : ℝ)..1, eval0
      ((α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1))) = _
    rw [hrhs_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [eval0, ContinuousAlternatingMap.apply_apply, α,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.curryLeft_apply_apply, hcoordForm,
      Matrix.cons_val_zero, Pi.sub_apply]
  have hev : (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) =ᶠ[nhds z.2.1]
      fun q ↦ multiQPotential X z₀ μ (z.1, q, z₀.2.2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_mem.2.1] with q hq
    exact hpot_eq q hq
  have hP_diff : DifferentiableAt ℝ (TauCeti.poincareHomotopy z₀.2.1 α) z.2.1 :=
    ((hstar.contDiffOn_poincareHomotopy Metric.isOpen_ball (r := (⊤ : ℕ∞))
      hα_smooth).contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem.2.1)).differentiableAt
      (by simp)
  have h1 : fderiv ℝ (fun q : Fin N → ℝ ↦ multiQPotential X z₀ μ (z.1, q, z₀.2.2)) z.2.1
      (Pi.single i 1) =
      fderiv ℝ (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) z.2.1
        (Pi.single i 1) :=
    congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hev.symm.fderiv_eq
  have h2 : fderiv ℝ (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) z.2.1
      (Pi.single i 1) =
      (extDeriv (TauCeti.poincareHomotopy z₀.2.1 α) z.2.1) ![Pi.single i 1] := by
    let eval0 := ContinuousAlternatingMap.apply ℝ (Fin N → ℝ) ℝ
      (![] : Fin 0 → Fin N → ℝ)
    have hcomp : (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) =
        eval0 ∘ TauCeti.poincareHomotopy z₀.2.1 α := rfl
    rw [hcomp, fderiv_comp z.2.1 eval0.differentiableAt hP_diff, ContinuousLinearMap.comp_apply,
      eval0.fderiv, TauCeti.extDeriv_apply_fin_one]; rfl
  have h3 : fderiv ℝ (multiQPotential X z₀ μ) z (basisQ i) =
      fderiv ℝ (fun q : Fin N → ℝ ↦ multiQPotential X z₀ μ (z.1, q, z₀.2.2)) z.2.1
        (Pi.single i 1) := by
    have hzp : (z.1, z.2.1, z₀.2.2) ∈ Metric.ball z₀ r :=
      mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    let π₀CLM : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
      (ContinuousLinearMap.fst ℝ (Fin (k + 2) → ℝ) _).prod
        (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin (k + 1 + 1) → ℝ) _)).prod 0)
    let π₀ : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N :=
      fun y ↦ (y.1, y.2.1, z₀.2.2)
    have hπ₀_deriv : HasFDerivAt π₀ π₀CLM z := by
      have hπ₀_eq : π₀ = fun y ↦ (0, 0, z₀.2.2) + π₀CLM y := by
        ext y <;> simp [π₀, π₀CLM]
      rw [hπ₀_eq]
      simpa using π₀CLM.hasFDerivAt.const_add (0, 0, z₀.2.2)
    have hdiff_p₀ : DifferentiableAt ℝ (multiQPotential X z₀ μ) (π₀ z) :=
      ((multiQPotential_contDiffOn hX μ).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzp)).differentiableAt (by simp)
    have hcomp_p₀ : multiQPotential X z₀ μ ∘ π₀ = multiQPotential X z₀ μ := rfl
    have hfd_p₀ := (hdiff_p₀.hasFDerivAt.comp z hπ₀_deriv).fderiv
    rw [hcomp_p₀] at hfd_p₀
    have hπ₀_q : π₀CLM (basisQ (n := k + 2) (N := N) i) = basisQ i := by
      ext <;> simp [π₀CLM, basisQ_def]
    rw [hfd_p₀, ContinuousLinearMap.comp_apply, hπ₀_q]
    let emb : (Fin N → ℝ) →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
      (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) _)
    have hcomp : (fun q : Fin N → ℝ ↦ multiQPotential X z₀ μ (z.1, q, z₀.2.2)) =
        multiQPotential X z₀ μ ∘ fun q ↦ (z.1, 0, z₀.2.2) + emb q := by ext q; simp [emb]
    have hshift' : HasFDerivAt (fun q ↦ (z.1, 0, z₀.2.2) + emb q) emb z.2.1 := by
      simpa using emb.hasFDerivAt.const_add (z.1, 0, z₀.2.2)
    have hpt : (z.1, 0, z₀.2.2) + emb z.2.1 = (z.1, z.2.1, z₀.2.2) := by ext <;> simp [emb]
    have hpot_diff : DifferentiableAt ℝ (multiQPotential X z₀ μ)
        ((z.1, 0, z₀.2.2) + emb z.2.1) := by
      rw [hpt]; exact hdiff_p₀
    have hfd := (hpot_diff.hasFDerivAt.comp z.2.1 hshift').fderiv
    rw [hcomp, hfd, hpt, ContinuousLinearMap.comp_apply]
    congr 1; ext <;> simp [emb, basisQ_def]
  rw [h3, h1, h2, hpoinc]
  simp only [α, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hcoordForm, Matrix.cons_val_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact multiQDiscrepancy_eq_at_p₀ hN hX hloc i μ hz

/-! ### Base Remainder `multiXRemainder` and `x^0`-Quadrature Potential `multiXPotential` -/

private noncomputable def multiXRemainder {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z₀ : ExtendedMultiphaseCoord (m + 1) N) (x : Fin (m + 1) → ℝ) : ℝ :=
  multiEDiscrepancy X (x, z₀.2.1, z₀.2.2) -
    ∑ μ : Fin (m + 1), fderiv ℝ (multiQPotential X z₀ μ) (x, z₀.2.1, z₀.2.2) (basisX μ)

private lemma multiXRemainder_contDiffOn {m N : ℕ}
    {z₀ : ExtendedMultiphaseCoord (m + 1) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiXRemainder X z₀) (Metric.ball z₀.1 r) := by
  intro x hx
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hx
  have hxz : (x, z₀.2.1, z₀.2.2) ∈ Metric.ball z₀ r :=
    mem_ball_ext.mpr ⟨hx, Metric.mem_ball_self hr, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hslice : ContDiff ℝ (⊤ : ℕ∞)
      (fun x' : Fin (m + 1) → ℝ ↦ (x', z₀.2.1, z₀.2.2)) :=
    contDiff_id.prodMk contDiff_const
  have hE_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x' ↦ multiEDiscrepancy X (x', z₀.2.1, z₀.2.2)) x :=
    ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
      (Metric.isOpen_ball.mem_nhds hxz)).comp x hslice.contDiffAt
  have hQ_at : ∀ μ : Fin (m + 1), ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x' ↦ fderiv ℝ (multiQPotential X z₀ μ) (x', z₀.2.1, z₀.2.2) (basisX μ)) x := by
    intro μ
    have hpot_at := (multiQPotential_contDiffOn hX μ).contDiffAt (Metric.isOpen_ball.mem_nhds hxz)
    let app := ContinuousLinearMap.apply ℝ ℝ (basisX (n := m + 1) (N := N) μ)
    have hfd_at := app.contDiff.contDiffAt.comp
      (x, z₀.2.1, z₀.2.2) (hpot_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    exact hfd_at.comp x hslice.contDiffAt
  exact (hE_at.sub (ContDiffAt.sum fun μ _ ↦ hQ_at μ)).contDiffWithinAt

private lemma multiXRemainder_eq_slice {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ Metric.ball z₀ r) :
    multiXRemainder X z₀ z.1 =
      multiEDiscrepancy X z -
        ∑ μ : Fin (k + 2), fderiv ℝ (multiQPotential X z₀ μ) z (basisX μ) := by
  have hz_mem := mem_ball_ext.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  let ψ : (Fin N → ℝ) → ℝ := fun q ↦
    multiEDiscrepancy X (z.1, q, z₀.2.2) -
      ∑ μ : Fin (k + 2), fderiv ℝ (multiQPotential X z₀ μ) (z.1, q, z₀.2.2) (basisX μ)
  have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.1 r) := fun q hq ↦ by
    have hzq : (z.1, q, z₀.2.2) ∈ Metric.ball z₀ r :=
      mem_ball_ext.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Fin N → ℝ ↦ (z.1, q', z₀.2.2)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hE_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' ↦ multiEDiscrepancy X (z.1, q', z₀.2.2)) q :=
      ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzq)).comp q hslice.contDiffAt
    have hQ_at : ∀ μ : Fin (k + 2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q' ↦ fderiv ℝ (multiQPotential X z₀ μ) (z.1, q', z₀.2.2) (basisX μ)) q := by
      intro μ
      have hpot_at := (multiQPotential_contDiffOn hX μ).contDiffAt (Metric.isOpen_ball.mem_nhds hzq)
      let app := ContinuousLinearMap.apply ℝ ℝ (basisX (n := k + 2) (N := N) μ)
      have hfd_at := app.contDiff.contDiffAt.comp
        (z.1, q, z₀.2.2) (hpot_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      exact hfd_at.comp q hslice.contDiffAt
    exact ((hE_at.sub (ContDiffAt.sum fun μ _ ↦ hQ_at μ)).differentiableAt
      (by simp)).differentiableWithinAt
  have hψ_const : ∀ q ∈ Metric.ball z₀.2.1 r, fderivWithin ℝ ψ (Metric.ball z₀.2.1 r) q = 0 := by
    intro q hq
    have hzq : (z.1, q, z₀.2.2) ∈ Metric.ball z₀ r :=
      mem_ball_ext.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hq]
    let emb : (Fin N → ℝ) →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
      (ContinuousLinearMap.inr ℝ (Fin (k + 2) → ℝ) _).comp
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) _)
    let Ψ : ExtendedMultiphaseCoord (k + 2) N → ℝ := fun y ↦
      multiEDiscrepancy X y -
        ∑ μ : Fin (k + 2), fderiv ℝ (multiQPotential X z₀ μ) y (basisX μ)
    have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ ((z.1, 0, z₀.2.2) + emb q) := by
      have hpt : (z.1, 0, z₀.2.2) + emb q = (z.1, q, z₀.2.2) := by ext <;> simp [emb]
      rw [hpt]
      refine ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzq)).sub (ContDiffAt.sum fun μ _ ↦ ?_)
      have hpot_at := (multiQPotential_contDiffOn hX μ).contDiffAt (Metric.isOpen_ball.mem_nhds hzq)
      let app := ContinuousLinearMap.apply ℝ ℝ (basisX (n := k + 2) (N := N) μ)
      exact app.contDiff.contDiffAt.comp (z.1, q, z₀.2.2)
        (hpot_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hψ_comp : ψ = Ψ ∘ fun q' ↦ (z.1, 0, z₀.2.2) + emb q' := by ext q'; simp [ψ, Ψ, emb]
    have hshift : HasFDerivAt (fun q' ↦ (z.1, 0, z₀.2.2) + emb q') emb q := by
      simpa using emb.hasFDerivAt.const_add (z.1, 0, z₀.2.2)
    have hpt : (z.1, 0, z₀.2.2) + emb q = (z.1, q, z₀.2.2) := by ext <;> simp [emb]
    rw [hψ_comp, ((hΨ_at.differentiableAt (by simp)).hasFDerivAt.comp q hshift).fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    have hv : emb v = ∑ i : Fin N, v i • basisQ (n := k + 2) (N := N) i := by
      ext m <;> simp [emb, basisQ_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [hpt, hv, _root_.map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    suffices hdir : fderiv ℝ Ψ (z.1, q, z₀.2.2) (basisQ i) = 0 by rw [hdir, mul_zero]
    have hE_diff : DifferentiableAt ℝ (multiEDiscrepancy X) (z.1, q, z₀.2.2) :=
      ((multiEDiscrepancy_contDiffOn Metric.isOpen_ball hX).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzq)).differentiableAt (by simp)
    have hQ_diff : ∀ μ : Fin (k + 2), DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (multiQPotential X z₀ μ) y (basisX μ)) (z.1, q, z₀.2.2) := by
      intro μ
      have hpot_at := (multiQPotential_contDiffOn hX μ).contDiffAt (Metric.isOpen_ball.mem_nhds hzq)
      let app := ContinuousLinearMap.apply ℝ ℝ (basisX (n := k + 2) (N := N) μ)
      exact (app.contDiff.contDiffAt.comp (z.1, q, z₀.2.2)
        (hpot_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).differentiableAt (by simp)
    have hΨ_eq : Ψ = (fun y ↦ multiEDiscrepancy X y) -
        fun y ↦ ∑ μ : Fin (k + 2), fderiv ℝ (multiQPotential X z₀ μ) y (basisX μ) := rfl
    rw [hΨ_eq, fderiv_sub hE_diff (DifferentiableAt.fun_sum fun μ _ ↦ hQ_diff μ),
      _root_.sub_apply, fderiv_fun_sum fun μ _ ↦ hQ_diff μ, _root_.sum_apply]
    have hcomm_sum : (∑ μ : Fin (k + 2),
          fderiv ℝ (fun y ↦ fderiv ℝ (multiQPotential X z₀ μ) y (basisX μ))
            (z.1, q, z₀.2.2) (basisQ i)) =
        ∑ μ : Fin (k + 2), fderiv ℝ (multiQDiscrepancy X i μ) (z.1, q, z₀.2.2) (basisX μ) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hpot_at := (multiQPotential_contDiffOn hX μ).contDiffAt (Metric.isOpen_ball.mem_nhds hzq)
      rw [TauCeti.fderiv_fderiv_apply_comm hpot_at (by simp) (basisX μ) (basisQ i)]
      have hev : (fun y ↦ fderiv ℝ (multiQPotential X z₀ μ) y (basisQ i)) =ᶠ[nhds (z.1, q, z₀.2.2)]
          multiQDiscrepancy X i μ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzq] with y hy
        exact multiQPotential_fderiv_q hN hX hloc μ i hy
      rw [hev.fderiv_eq]
    rw [hcomm_sum, multiEDiscrepancy_fderiv_q hN Metric.isOpen_ball hX hloc hzq i, sub_self]
  have hconst := (convex_ball z₀.2.1 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const
    (Metric.mem_ball_self hr) hz_mem.2.1
  dsimp only [ψ] at hconst
  have hzp : (z.1, z.2.1, z₀.2.2) ∈ Metric.ball z₀ r :=
    mem_ball_ext.mpr ⟨hz_mem.1, hz_mem.2.1, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hsum_eq : (∑ μ : Fin (k + 2),
        fderiv ℝ (multiQPotential X z₀ μ) (z.1, z.2.1, z₀.2.2) (basisX μ)) =
      ∑ μ : Fin (k + 2), fderiv ℝ (multiQPotential X z₀ μ) z (basisX μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    let π₀CLM : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ExtendedMultiphaseCoord (k + 2) N :=
      (ContinuousLinearMap.fst ℝ (Fin (k + 2) → ℝ) _).prod
        (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin (k + 1 + 1) → ℝ) _)).prod 0)
    let π₀ : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N :=
      fun y ↦ (y.1, y.2.1, z₀.2.2)
    have hπ₀_deriv : HasFDerivAt π₀ π₀CLM z := by
      have hπ₀_eq : π₀ = fun y ↦ (0, 0, z₀.2.2) + π₀CLM y := by
        ext y <;> simp [π₀, π₀CLM]
      rw [hπ₀_eq]
      simpa using π₀CLM.hasFDerivAt.const_add (0, 0, z₀.2.2)
    have hdiff_p₀ : DifferentiableAt ℝ (multiQPotential X z₀ μ) (π₀ z) :=
      ((multiQPotential_contDiffOn hX μ).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzp)).differentiableAt (by simp)
    have hcomp_p₀ : multiQPotential X z₀ μ ∘ π₀ = multiQPotential X z₀ μ := rfl
    have hfd_p₀ := (hdiff_p₀.hasFDerivAt.comp z hπ₀_deriv).fderiv
    rw [hcomp_p₀] at hfd_p₀
    have hπ₀_x : π₀CLM (basisX (n := k + 2) (N := N) μ) = basisX μ := by
      ext <;> simp [π₀CLM, basisX_def]
    rw [hfd_p₀, ContinuousLinearMap.comp_apply, hπ₀_x]
  unfold multiXRemainder
  rw [hconst, hsum_eq, multiEDiscrepancy_eq_at_p₀ hN hX hloc hz]

private noncomputable def multiXPotential {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z₀ : ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) : ℝ :=
  ∫ t : unitInterval,
    multiXRemainder X z₀
      (Function.update z.1 0 ((1 - (t : ℝ)) * z₀.1 0 + (t : ℝ) * z.1 0)) *
      (z.1 0 - z₀.1 0) ∂unitIntervalMeasure

private lemma multiXPotential_contDiffOn {m N : ℕ}
    {z₀ : ExtendedMultiphaseCoord (m + 1) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiXPotential X z₀) (Metric.ball z₀ r) := by
  have := unitIntervalMeasure_isFinite
  let φ : ExtendedMultiphaseCoord (m + 1) N × ℝ → (Fin (m + 1) → ℝ) := fun p ↦
    Function.update p.1.1 0 ((1 - p.2) * z₀.1 0 + p.2 * p.1.1 0)
  let W : Set (ExtendedMultiphaseCoord (m + 1) N × ℝ) := φ ⁻¹' Metric.ball z₀.1 r
  have hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ := by
    refine contDiff_pi.mpr fun μ ↦ ?_
    by_cases hμ : μ = 0
    · subst hμ
      have hx0 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.1 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) 0).contDiff.comp
          (contDiff_fst.comp contDiff_fst)
      have ht : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.2) := contDiff_snd
      have heq : (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ φ p 0) =
          fun p ↦ (1 - p.2) * z₀.1 0 + p.2 * p.1.1 0 := by
        ext p; simp [φ]
      rw [heq]
      exact ((contDiff_const.sub ht).mul contDiff_const).add (ht.mul hx0)
    · have hxμ : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.1 μ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) μ).contDiff.comp
          (contDiff_fst.comp contDiff_fst)
      have heq : (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ φ p μ) =
          fun p ↦ p.1.1 μ := by
        ext p; simp [φ, hμ]
      rw [heq]; exact hxμ
  have hW_open : IsOpen W := Metric.isOpen_ball.preimage hφ_cont.continuous
  let F : ExtendedMultiphaseCoord (m + 1) N × ℝ → ℝ := fun p ↦
    multiXRemainder X z₀ (φ p) * (p.1.1 0 - z₀.1 0)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F W := by
    have hrem : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ multiXRemainder X z₀ (φ p)) W :=
      (multiXRemainder_contDiffOn hX).comp hφ_cont.contDiffOn fun _ h ↦ h
    have hx0 : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ExtendedMultiphaseCoord (m + 1) N × ℝ ↦ p.1.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) 0).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    exact hrem.mul (hx0.sub contDiff_const).contDiffOn
  have hUW : ∀ z ∈ Metric.ball z₀ r, ∀ t : unitInterval, (z, (t : ℝ)) ∈ W := by
    intro z hz t
    have hz1 : z.1 ∈ Metric.ball z₀.1 r := (mem_ball_ext.mp hz).1
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz1
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz1
    have hline : AffineMap.lineMap (z₀.1 0) (z.1 0) (t : ℝ) ∈ Metric.ball (z₀.1 0) r :=
      (convex_ball (z₀.1 0) r).lineMap_mem
        (Metric.mem_ball_self hr) (by simpa [Metric.mem_ball] using hz1 0) t.2
    change φ (z, (t : ℝ)) ∈ Metric.ball z₀.1 r
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have h0 : φ (z, (t : ℝ)) 0 = AffineMap.lineMap (z₀.1 0) (z.1 0) (t : ℝ) := by
        simp [φ, AffineMap.lineMap_apply_module, smul_eq_mul]
      rw [h0]
      simpa [Metric.mem_ball] using hline
    · simpa only [φ, Function.update_of_ne hμ] using hz1 μ
  have hpot : multiXPotential X z₀ =
      fun z ↦ ∫ t : unitInterval, (1 : ℝ) • F (z, (t : ℝ)) ∂unitIntervalMeasure := by
    ext z; simp [multiXPotential, F, φ]
  rw [hpot]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (MeasureTheory.integrable_const 1)
    continuous_subtype_val hW_open hF_smooth hUW

private lemma multiXPotential_fderiv_vert {m N : ℕ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (z₀ : ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) {v : ExtendedMultiphaseCoord (m + 1) N}
    (hv1 : v.1 = 0) :
    fderiv ℝ (multiXPotential X z₀) z v = 0 := by
  have hconst : (fun t : ℝ ↦ multiXPotential X z₀ (z + t • v)) =
      fun _ ↦ multiXPotential X z₀ z := by
    ext t; simp [multiXPotential, hv1]
  have hderiv : deriv (fun t : ℝ ↦ multiXPotential X z₀ (z + t • v)) 0 = 0 := by
    rw [hconst, deriv_const]
  by_cases hdiff : DifferentiableAt ℝ (multiXPotential X z₀) z
  · have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hpt : z + (0 : ℝ) • v = z := by simp
    have hdiff' : DifferentiableAt ℝ (multiXPotential X z₀) (z + (0 : ℝ) • v) := by
      rw [hpt]; exact hdiff
    have hcomp := (hdiff'.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
    rw [hpt] at hcomp
    change deriv (fun t : ℝ ↦ multiXPotential X z₀ (z + t • v)) 0 =
      fderiv ℝ (multiXPotential X z₀) z v at hcomp
    rw [← hcomp, hderiv]
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma unitInterval_quadrature_eq_intervalIntegral (g : ℝ → ℝ) (a s : ℝ) :
    (∫ t in (0 : ℝ)..1, g ((1 - t) * a + t * s) * (s - a)) = ∫ u in a..s, g u := by
  by_cases hsa : s = a
  · subst hsa; simp
  · have hc : s - a ≠ 0 := sub_ne_zero.mpr hsa
    have hlin : (fun t : ℝ ↦ g ((1 - t) * a + t * s) * (s - a)) =
        fun t ↦ (s - a) • g ((s - a) * t + a) := by
      ext t; rw [smul_eq_mul]; ring_nf
    rw [hlin, intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_add _ hc,
      smul_smul, mul_inv_cancel₀ hc, one_smul, mul_zero, zero_add, mul_one, sub_add_cancel]

private lemma multiXPotential_fderiv_basisX_zero {m N : ℕ}
    {z₀ : ExtendedMultiphaseCoord (m + 1) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    {z : ExtendedMultiphaseCoord (m + 1) N} (hz : z ∈ Metric.ball z₀ r) :
    fderiv ℝ (multiXPotential X z₀) z (basisX 0) = multiXRemainder X z₀ z.1 := by
  have hz1 : z.1 ∈ Metric.ball z₀.1 r := (mem_ball_ext.mp hz).1
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz1
  let g : ℝ → ℝ := fun s ↦ multiXRemainder X z₀ (Function.update z.1 0 s)
  have hg_cont : ContinuousOn g (Metric.ball (z₀.1 0) r) := by
    intro s hs
    have hupd_mem : Function.update z.1 0 s ∈ Metric.ball z₀.1 r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz1 ⊢
      intro μ
      by_cases hμ : μ = 0
      · subst hμ; simpa [Metric.mem_ball] using hs
      · simpa [hμ] using hz1 μ
    have hupd_cont : Continuous (fun s' : ℝ ↦ Function.update z.1 0 s') := by
      refine continuous_pi fun μ ↦ ?_
      by_cases hμ : μ = 0
      · subst hμ; exact continuous_id
      · simpa [hμ] using continuous_const
    exact ((multiXRemainder_contDiffOn hX).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds hupd_mem) |>.comp hupd_cont.continuousAt).continuousWithinAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + (s - z.1 0) • basisX 0) (basisX 0) (z.1 0) := by
    have h0 := ((hasDerivAt_id (z.1 0)).sub_const (z.1 0)).smul_const
      (basisX (n := m + 1) (N := N) 0)
    simpa using h0.const_add z
  have hpt : z + (z.1 0 - z.1 0) • basisX 0 = z := by simp
  have hpot_diff : DifferentiableAt ℝ (multiXPotential X z₀)
      (z + (z.1 0 - z.1 0) • basisX 0) := by
    rw [hpt]
    exact ((multiXPotential_contDiffOn hX).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hcomp := (hpot_diff.hasFDerivAt.comp_hasDerivAt (z.1 0) hline).deriv
  rw [hpt] at hcomp
  change deriv (fun s : ℝ ↦ multiXPotential X z₀ (z + (s - z.1 0) • basisX 0)) (z.1 0) =
    fderiv ℝ (multiXPotential X z₀) z (basisX 0) at hcomp
  have hev : (fun s : ℝ ↦ multiXPotential X z₀ (z + (s - z.1 0) • basisX 0)) =
      fun s ↦ ∫ u in (z₀.1 0)..s, g u := by
    ext s
    unfold multiXPotential
    have hupd : ∀ t : ℝ,
        Function.update (z + (s - z.1 0) • basisX 0).1 0
          ((1 - t) * z₀.1 0 + t * (z + (s - z.1 0) • basisX 0).1 0) =
        Function.update z.1 0 ((1 - t) * z₀.1 0 + t * s) := by
      intro t; ext μ
      by_cases hμ : μ = 0
      · subst hμ; simp [basisX_def]
      · simp [hμ, basisX_def]
    have hx0 : (z + (s - z.1 0) • basisX 0).1 0 - z₀.1 0 = s - z₀.1 0 := by
      simp [basisX_def]
    simp_rw [hupd, hx0]
    rw [integral_unitIntervalMeasure_eq_intervalIntegral
      (fun t : ℝ ↦ g ((1 - t) * z₀.1 0 + t * s) * (s - z₀.1 0))]
    exact unitInterval_quadrature_eq_intervalIntegral g (z₀.1 0) s
  have hftc : HasDerivAt (fun s : ℝ ↦ ∫ u in (z₀.1 0)..s, g u) (g (z.1 0)) (z.1 0) := by
    have hz0_ball : z.1 0 ∈ Metric.ball (z₀.1 0) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hz1
      simpa [Metric.mem_ball] using hz1 0
    have hint_ab : IntervalIntegrable g MeasureTheory.volume (z₀.1 0) (z.1 0) :=
      (hg_cont.mono ((convex_ball (z₀.1 0) r).ordConnected.uIcc_subset
        (Metric.mem_ball_self hr) hz0_ball)).intervalIntegrable
    have hint_nhds : ∀ᶠ s in nhds (z.1 0),
        IntervalIntegrable g MeasureTheory.volume (z₀.1 0) s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz0_ball] with s hs
      exact (hg_cont.mono ((convex_ball (z₀.1 0) r).ordConnected.uIcc_subset
        (Metric.mem_ball_self hr) hs)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_ab
      ⟨Metric.ball (z₀.1 0) r, Metric.isOpen_ball.mem_nhds hz0_ball,
        hg_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet⟩
      (hg_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz0_ball))
  rw [hev] at hcomp
  have hg_val : g (z.1 0) = multiXRemainder X z₀ z.1 := by
    dsimp only [g]; rw [Function.update_eq_self]
  rw [← hcomp, hftc.deriv, hg_val]

/-! ### Combined Multisymplectic Potential `multiPotential` and Forward Integrability -/

private noncomputable def multiPotential {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z₀ : ExtendedMultiphaseCoord (m + 1) N) (μ : Fin (m + 1))
    (z : ExtendedMultiphaseCoord (m + 1) N) : ℝ :=
  multiQPotential X z₀ μ z + if μ = 0 then multiXPotential X z₀ z else 0

public section

/-- Forward integrability on a coordinate ball (Theorem 1): when `2 ≤ n = k + 2` and `0 < N`,
every smooth locally multihamiltonian vector field `X` on `Metric.ball z₀ r` satisfies the repaired
component equations (Equations (13) and (14)). -/
theorem exists_components_of_locallyMultihamiltonianOn_ball {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X) :
    IsMultihamiltonianComponentsOn (Metric.ball z₀ r) X := by
  rw [isMultihamiltonianComponentsOn_iff]
  refine ⟨fun μ ↦ multiPotential X z₀ μ, (isMultihamiltonianComponentsWithOn_iff _ _ _).mpr ?_⟩
  have hf₀_smooth : ∀ μ, ContDiffOn ℝ (⊤ : ℕ∞) (multiPotential X z₀ μ) (Metric.ball z₀ r) := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have heq : multiPotential X z₀ 0 =
          fun z ↦ multiQPotential X z₀ 0 z + multiXPotential X z₀ z := by
        ext z; simp [multiPotential]
      rw [heq]; exact (multiQPotential_contDiffOn hX 0).add (multiXPotential_contDiffOn hX)
    · have heq : multiPotential X z₀ μ = multiQPotential X z₀ μ := by
        ext z; simp [multiPotential, hμ]
      rw [heq]; exact multiQPotential_contDiffOn hX μ
  refine ⟨hf₀_smooth, fun z hz ↦ ?_⟩
  have hpot_diff : ∀ μ, DifferentiableAt ℝ (multiPotential X z₀ μ) z := fun μ ↦
    ((hf₀_smooth μ).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hQ_diff : ∀ μ, DifferentiableAt ℝ (multiQPotential X z₀ μ) z := fun μ ↦
    ((multiQPotential_contDiffOn hX μ).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hX_diff : DifferentiableAt ℝ (multiXPotential X z₀) z :=
    ((multiXPotential_contDiffOn hX).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hf_deriv : ∀ μ v, fderiv ℝ (multiPotential X z₀ μ) z v =
      fderiv ℝ (multiQPotential X z₀ μ) z v +
        if μ = 0 then fderiv ℝ (multiXPotential X z₀) z v else 0 := by
    intro μ v
    by_cases hμ : μ = 0
    · subst hμ
      have heq : multiPotential X z₀ 0 =
          (fun y ↦ multiQPotential X z₀ 0 y) + fun y ↦ multiXPotential X z₀ y := by
        ext y; simp [multiPotential]
      rw [heq, fderiv_add (hQ_diff 0) hX_diff, _root_.add_apply]; simp
    · have heq : multiPotential X z₀ μ = multiQPotential X z₀ μ := by
        ext y; simp [multiPotential, hμ]
      rw [heq]; simp [hμ]
  refine ⟨fun μ r' κ ↦ multi_x_p_indep_of_loc Metric.isOpen_ball hX hloc hz μ r' κ,
    fun μ ↦ multi_x_e_indep_of_loc hN Metric.isOpen_ball hX hloc hz μ,
    fun i r' κ ↦ multi_q_p_indep_of_loc Metric.isOpen_ball hX hloc hz i r' κ,
    fun i ↦ (multi_q_e_and_x_p_diag_of_loc Metric.isOpen_ball hX hloc hz i 0).1,
    fun μ r' κ ↦ ?_, fun μ ↦ ?_,
    fun hN1 μ j ↦ multi_x_q_indep_of_loc hN1 Metric.isOpen_ball hX hloc hz μ j,
    fun i μ ↦ ?_, ?_⟩
  · rw [hf_deriv, multiQPotential_fderiv_vert z₀ μ z (by simp [basisP_def]) (by simp [basisP_def]),
      multiXPotential_fderiv_vert z₀ z (by simp [basisP_def])]
    simp
  · rw [hf_deriv, multiQPotential_fderiv_vert z₀ μ z (by simp [basisE_def]) (by simp [basisE_def]),
      multiXPotential_fderiv_vert z₀ z (by simp [basisE_def])]
    simp
  · rw [hf_deriv, multiQPotential_fderiv_q hN hX hloc μ i hz,
      multiXPotential_fderiv_vert z₀ z (by simp [basisQ_def]),
      multiQDiscrepancy_def]
    simp only [ite_self, add_zero]
    ring
  · simp_rw [hf_deriv]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      multiXPotential_fderiv_basisX_zero hX hz, multiXRemainder_eq_slice hN hX hloc hz,
      multiEDiscrepancy_def]
    ring

end

end Papers.arxiv_1010_0337
