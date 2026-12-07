module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yong Wu, "Gradient estimates for a
   nonlinear diffusion equation on complete manifolds", arXiv:1003.2670 (v1),
   https://arxiv.org/abs/1003.2670, DOI: https://doi.org/10.4208/jpde.v23.n1.4. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1003_2670.BochnerLemma

import PaperLib.Geometry.Riemannian.BarrierLaplacian
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.PLaplaceBochner
import PaperLib.Geometry.Riemannian.WeightedDistanceBarrier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Section 3: Main Localized Hamilton-Type Gradient Estimate (Theorem 1.2, Theorem C, Remark 1.3(ii))

Formalization of Section 3 of Jia-Yong Wu (`arXiv:1003.2670v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using Calabi smooth distance barriers
(`WeightedDistanceBarrier`), the cutoff product Bochner inequality (`cutoff_product_ineq`), and
parabolic space-time maximization on compact cylinders.

## Main declarations

* `Papers.arxiv_1003_2670.wuMainCTilde`, `wuMainCDelta`, `wuMainCADM`: explicit positive
  constants appearing in Eq. (1.8).
* `Papers.arxiv_1003_2670.theorem_main_log_repaired`: localized Hamilton-type gradient estimate
  for smooth solutions of the logarithmic equation Eq. (2.2) (`∀ a : ℝ`).
* `Papers.arxiv_1003_2670.theorem_main_repaired`: repaired Theorem 1.2 (Eq. (1.8))
  under the shift-adjusted bound `δ ≤ α - b / a - log u` (see `README.md` `## Formalization Notes`).
* `Papers.arxiv_1003_2670.theorem_main_repaired_of_div_nonpos`: corollary under `b / a ≤ 0` and
  the original bound `δ ≤ α - log u`.
* `Papers.arxiv_1003_2670.theorem_C_wu2008_repaired`: Theorem C (Eq. (1.7)) / Remark 1.3(iii)
  for constant weight `φ ≡ c₀` (`m = dim M`).
* `Papers.arxiv_1003_2670.theorem_main_infty_bakryEmery`: Remark 1.3(ii) repaired under
  `Ric_∞(L) ≥ -K` together with the gradient bound `‖∇φ‖ ≤ B` on `B(x₀, R)` (yielding
  `m = dim M + 1` and curvature constant `K + B²`).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open Geometry.Riemannian Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1003_2670

/-! ### 1. Constants for Theorem 1.2 and cutoff derivative positivity -/

section MainConstants

private lemma deriv_eq_zero_on_Iic {f : ℝ → ℝ} {R c : ℝ}
    (hf : Differentiable ℝ f) (hconst : ∀ r ≤ R, f r = c) {r : ℝ} (hr : r ≤ R) :
    deriv f r = 0 :=
  UniqueDiffWithinAt.eq_deriv (Set.Iic r) (uniqueDiffWithinAt_Iic r)
    (hf r).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const r _ c).congr (fun s hs ↦ hconst s (hs.trans hr)) (hconst r hr))

private lemma cutoff_consts_ge_one :
    1 ≤ radialDerivConst ∧ 1 < radialSecondDerivConst ∧ 1 ≤ temporalDerivConst := by
  have hsm : ContDiff ℝ ∞ (radialCutoff 1) := radialCutoff_contDiff 1
  have hdiff : Differentiable ℝ (radialCutoff 1) := hsm.differentiable (by simp)
  have hdiff' : Differentiable ℝ (deriv (radialCutoff 1)) :=
    ((hsm.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv').differentiable (by simp)
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (radialCutoff 1) (deriv (radialCutoff 1))
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) hdiff.continuous.continuousOn
    fun x _ ↦ (hdiff x).hasDerivAt
  rw [radialCutoff_eq_zero one_pos (by norm_num), radialCutoff_eq_one one_pos (by norm_num),
    show (0 - 1 : ℝ) / (3 / 4 - 1 / 2) = -4 by norm_num] at hc
  have hbd1 := radialCutoff_deriv_bound one_pos c
  rw [hc, div_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hbd1
  have hpow1_nn : 0 ≤ radialCutoff 1 c ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (radialCutoff_nonneg _ _) _
  have hpos1 : 0 < 4 * radialDerivConst := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hpow1_nn]
  have hc1 : 1 ≤ radialDerivConst := by
    linarith [hbd1.trans (mul_le_of_le_one_right hpos1.le
      (Real.rpow_le_one (radialCutoff_nonneg _ _) (radialCutoff_le_one _ _) (by norm_num)))]
  have hd0 : deriv (radialCutoff 1) (1 / 2) = 0 :=
    deriv_eq_zero_on_Iic hdiff (fun r hr ↦ radialCutoff_eq_one one_pos (by linarith)) le_rfl
  obtain ⟨c₂, -, hc₂⟩ := exists_hasDerivAt_eq_slope (deriv (radialCutoff 1))
    (deriv (deriv (radialCutoff 1))) hc_mem.1 hdiff'.continuous.continuousOn
    fun x _ ↦ (hdiff' x).hasDerivAt
  rw [hc, hd0] at hc₂
  have hc_sub_pos : 0 < c - 1 / 2 := sub_pos.mpr hc_mem.1
  have h16_lt : 16 < |deriv (deriv (radialCutoff 1)) c₂| := by
    rw [hc₂, show (-4 - 0 : ℝ) / (c - 1 / 2) = -(4 / (c - 1 / 2)) by ring, abs_neg,
      abs_of_pos (div_pos (by norm_num) hc_sub_pos), lt_div_iff₀ hc_sub_pos]
    linarith [hc_mem.2]
  have hbd2 := radialCutoff_second_deriv_bound one_pos c₂
  rw [one_pow, div_one] at hbd2
  have hpow2_nn : 0 ≤ radialCutoff 1 c₂ ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (radialCutoff_nonneg _ _) _
  have hpos2 : 0 < 16 * radialSecondDerivConst := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hpow2_nn]
  have hc2 : 1 < radialSecondDerivConst := by
    linarith [h16_lt.trans_le (hbd2.trans (mul_le_of_le_one_right hpos2.le
      (Real.rpow_le_one (radialCutoff_nonneg _ _) (radialCutoff_le_one _ _) (by norm_num))))]
  have htsm : ContDiff ℝ ∞ (temporalCutoff 0 1) := temporalCutoff_contDiff 0 1
  have htdiff : Differentiable ℝ (temporalCutoff 0 1) := htsm.differentiable (by simp)
  obtain ⟨ct, -, hct⟩ := exists_hasDerivAt_eq_slope (temporalCutoff 0 1)
    (deriv (temporalCutoff 0 1)) (by norm_num : (-3 / 4 : ℝ) < -1 / 2)
    htdiff.continuous.continuousOn fun x _ ↦ (htdiff x).hasDerivAt
  rw [temporalCutoff_eq_one one_pos (by norm_num),
    temporalCutoff_eq_zero one_pos (by norm_num),
    show (1 - 0 : ℝ) / (-1 / 2 - -3 / 4) = 4 by norm_num] at hct
  have htbd := temporalCutoff_deriv_bound (t₀ := 0) one_pos ct
  rw [hct, div_one, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htbd
  have htpow_nn : 0 ≤ temporalCutoff 0 1 ct ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (temporalCutoff_nonneg _ _ _) _
  have htpos : 0 < 4 * temporalDerivConst := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle htpow_nn]
  have hct_le : 1 ≤ temporalDerivConst := by
    linarith [htbd.trans (mul_le_of_le_one_right htpos.le
      (Real.rpow_le_one (temporalCutoff_nonneg _ _ _) (temporalCutoff_le_one _ _ _) (by norm_num)))]
  exact ⟨hc1, hc2, hct_le⟩

private lemma one_le_radialDerivConst : 1 ≤ radialDerivConst := cutoff_consts_ge_one.1

private lemma one_lt_radialSecondDerivConst : 1 < radialSecondDerivConst := cutoff_consts_ge_one.2.1

private lemma one_le_temporalDerivConst : 1 ≤ temporalDerivConst := cutoff_consts_ge_one.2.2

/-- Universal constant `c̃ = 8 * radialDerivConst` in Theorem 1.2 (Eq. (1.8)). -/
def wuMainCTilde : ℝ := 8 * radialDerivConst

theorem wuMainCTilde_def : wuMainCTilde = 8 * radialDerivConst := by rw [wuMainCTilde]

theorem wuMainCTilde_pos : 0 < wuMainCTilde := by
  have hc1 := one_le_radialDerivConst
  rw [wuMainCTilde_def]; linarith

/-- Constant `c(δ)` in Theorem 1.2 (Eq. (1.8)), depending only on `δ > 0`. -/
def wuMainCDelta (δ : ℝ) : ℝ :=
  Real.sqrt (10 * temporalDerivConst + 5) / Real.sqrt δ

theorem wuMainCDelta_def (δ : ℝ) :
    wuMainCDelta δ = Real.sqrt (10 * temporalDerivConst + 5) / Real.sqrt δ := by
  rw [wuMainCDelta]

theorem wuMainCDelta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < wuMainCDelta δ := by
  have ht1 := one_le_temporalDerivConst
  rw [wuMainCDelta_def]
  positivity

private def wuMainCADMInner (α δ m : ℝ) : ℝ :=
  (2 / δ) *
      (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / δ ^ 3 +
        (12 / δ) * (4 * radialDerivConst) ^ 4 +
        (6 / δ) * (8 * radialDerivConst * max 0 (m - 1) + 16 * radialSecondDerivConst) ^ 2) +
    (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2)

/-- Constant `c(α, δ, m)` in Theorem 1.2 (Eq. (1.8)). -/
def wuMainCADM (α δ m : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt
    ((2 / δ) *
        (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / δ ^ 3 +
          (12 / δ) * (4 * radialDerivConst) ^ 4 +
          (6 / δ) * (8 * radialDerivConst * max 0 (m - 1) + 16 * radialSecondDerivConst) ^ 2) +
      (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2))) + 1

theorem wuMainCADM_def (α δ m : ℝ) :
    wuMainCADM α δ m = Real.sqrt (Real.sqrt
      ((2 / δ) *
          (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / δ ^ 3 +
            (12 / δ) * (4 * radialDerivConst) ^ 4 +
            (6 / δ) * (8 * radialDerivConst * max 0 (m - 1) + 16 * radialSecondDerivConst) ^ 2) +
        (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2))) + 1 := by
  rw [wuMainCADM]

theorem wuMainCADM_pos (α δ m : ℝ) : 0 < wuMainCADM α δ m := by
  rw [wuMainCADM_def]
  linarith [Real.sqrt_nonneg (Real.sqrt
    ((2 / δ) *
        (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / δ ^ 3 +
          (12 / δ) * (4 * radialDerivConst) ^ 4 +
          (6 / δ) * (8 * radialDerivConst * max 0 (m - 1) + 16 * radialSecondDerivConst) ^ 2) +
      (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2)))]

private lemma wuMainCADM_pow_four {α δ m : ℝ} :
    wuMainCADMInner α δ m ≤ wuMainCADM α δ m ^ 4 := by
  rw [wuMainCADM_def]
  change wuMainCADMInner α δ m ≤ (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m)) + 1) ^ 4
  have hs_nn : 0 ≤ Real.sqrt (wuMainCADMInner α δ m) := Real.sqrt_nonneg _
  have hs4 : Real.sqrt (Real.sqrt (wuMainCADMInner α δ m)) ^ 4 ≤
      (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m)) + 1) ^ 4 := by
    gcongr; linarith
  by_cases hnn : 0 ≤ wuMainCADMInner α δ m
  · have hsq2 : (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m))) ^ 4 = wuMainCADMInner α δ m := by
      calc (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m))) ^ 4
          = ((Real.sqrt (Real.sqrt (wuMainCADMInner α δ m))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (wuMainCADMInner α δ m)) ^ 2 := by rw [Real.sq_sqrt hs_nn]
        _ = wuMainCADMInner α δ m := Real.sq_sqrt hnn
    calc wuMainCADMInner α δ m
        = (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m))) ^ 4 := hsq2.symm
      _ ≤ (Real.sqrt (Real.sqrt (wuMainCADMInner α δ m)) + 1) ^ 4 := hs4
  · push Not at hnn
    exact hnn.le.trans (by positivity)

end MainConstants

/-! ### 2. Space-time continuity of `‖∇f‖²` and weighted Calabi cutoff barrier -/

section ContinuityAndBarrier

private lemma mgradient_eq_zero_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hn0 : Module.finrank ℝ E = 0) (f : M → ℝ) (x : M) : mgradient I f x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have _ : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
    rw [TauCeti.finrank_tangentSpace (I := I) x, hn0]; infer_instance
  rw [← b.sum_repr' (mgradient I f x), Finset.sum_eq_zero fun i _ ↦ (IsEmpty.false i).elim]

private lemma mgradient_norm_sq_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ y) :
    ‖mgradient I φ y‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        chartInvGramMatrix (I := I) α y ((finCongr hdim).symm i) ((finCongr hdim).symm j) *
          fderiv ℝ (φ ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
            (EuclideanSpace.single j 1) *
          fderiv ℝ (φ ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
            (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) α
  have hy_base : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hy
  have hexp := e.eq_sum_localFrameCoeff_smul (I := I) (b := Module.finBasis ℝ E)
    (s := mgradient I φ) hy_base
  have h1 : ‖mgradient I φ y‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        (e.localFrameCoeff I (Module.finBasis ℝ E) i y (mgradient I φ y)) *
          inner ℝ (chartLocalFrame (I := I) α i y) (mgradient I φ y) := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => lhs; rw [hexp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, ← chartLocalFrame_def]
  rw [h1, ← (finCongr hdim).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localFrameCoeff_mgradient α hy]
  conv_lhs => lhs; rw [← (finCongr hdim).symm.sum_comp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm, inner_mgradient, mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hφ i,
      mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hφ j]

private lemma contDiffAt_coord_spaceTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {f : M → ℝ → ℝ} {x₀ : M} {t₀ : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (x₀, t₀)) :
    ContDiffAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ f (coordFromEuc I hdim x₀ q.2) q.1)
      (t₀, coordToEuc I hdim x₀ x₀) := by
  have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hψ_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (coordFromEuc I hdim x₀) (coordToEuc I hdim x₀ x₀) :=
    (contMDiffOn_coordFromEuc hdim x₀).contMDiffAt
      ((isOpen_coordTarget hdim x₀).mem_nhds (coordToEuc_mem_coordTarget hdim hx₀_src))
  have hpair_at : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) (I.prod 𝓘(ℝ)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ (coordFromEuc I hdim x₀ q.2, q.1))
      (t₀, coordToEuc I hdim x₀ x₀) :=
    (hψ_at.comp (t₀, coordToEuc I hdim x₀ x₀) contDiffAt_snd.contMDiffAt).prodMk
      contDiffAt_fst.contMDiffAt
  rw [← contMDiffAt_iff_contDiffAt]
  exact hf.comp_of_eq hpair_at (Prod.ext (coordFromEuc_coordToEuc hdim hx₀_src) rfl)

private lemma continuousAt_norm_sq_mgradient_spaceTime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {f : M → ℝ → ℝ} {y₀ : M} {s₀ : ℝ}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) (y₀, s₀)) :
    ContinuousAt (fun q : M × ℝ ↦ ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2) (y₀, s₀) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set φ := coordToEuc I hdim y₀
  set ψ := coordFromEuc I hdim y₀
  let g : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun q ↦ f (ψ q.2) q.1
  have hg_cd : ContDiffAt ℝ ∞ g (s₀, φ y₀) := contDiffAt_coord_spaceTime hdim hf
  obtain ⟨U, hU_nhds, hg_on⟩ := hg_cd.contDiffOn (m := (2 : ℕ∞)) (by simp) (by simp)
  obtain ⟨W, hWU, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hg_W : ContDiffOn ℝ (2 : ℕ∞) g W := hg_on.mono hWU
  have hφ_cont : ContinuousAt φ y₀ := (contMDiffOn_coordToEuc hdim y₀).continuousOn.continuousAt
    ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have hφ_fst : ContinuousAt (fun q : M × ℝ ↦ φ q.1) (y₀, s₀) := hφ_cont.comp continuousAt_fst
  have hchart_nhds : ∀ᶠ q : M × ℝ in 𝓝 (y₀, s₀), q.1 ∈ (chartAt H y₀).source :=
    continuousAt_fst.eventually ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have hW_nhds : ∀ᶠ q : M × ℝ in 𝓝 (y₀, s₀), (q.2, φ q.1) ∈ W :=
    (continuousAt_snd.prodMk hφ_fst).eventually (hW_open.mem_nhds hW_mem)
  have h_grad_eq : (fun q : M × ℝ ↦ ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2) =ᶠ[𝓝 (y₀, s₀)]
      fun q : M × ℝ ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        chartInvGramMatrix (I := I) y₀ q.1 ((finCongr hdim).symm i) ((finCongr hdim).symm j) *
          fderiv ℝ g (q.2, φ q.1) (0, EuclideanSpace.single j 1) *
          fderiv ℝ g (q.2, φ q.1) (0, EuclideanSpace.single i 1) := by
    filter_upwards [hchart_nhds, hW_nhds] with ⟨y, s⟩ hy hW
    have hfz_sm : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ f z s) y := by
      have hg_w : ContDiffAt ℝ (2 : ℕ∞) (fun w ↦ g (s, w)) (φ y) :=
        (hg_W.contDiffAt (hW_open.mem_nhds hW)).comp (φ y) (contDiffAt_const.prodMk contDiffAt_id)
      have hcomp := contMDiffAt_comp_coordToEuc hdim hy hg_w
      have hev : (fun z ↦ f z s) =ᶠ[𝓝 y] ((fun w ↦ g (s, w)) ∘ φ) := by
        filter_upwards [(chartAt H y₀).open_source.mem_nhds hy] with z hz
        dsimp only [Function.comp_apply, g, ψ, φ]
        rw [coordFromEuc_coordToEuc hdim hz]
      exact (hcomp.congr_of_eventuallyEq hev).mdifferentiableAt (by simp)
    rw [mgradient_norm_sq_coord hdim y₀ hy hfz_sm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff := (hg_W.contDiffAt (hW_open.mem_nhds hW)).differentiableAt (by simp)
    rw [show (fun z ↦ f z s) ∘ ψ = fun z ↦ g (s, z) from rfl, fderiv_timeSlice (F := g) hdiff,
      spatialFDeriv_apply, spatialFDeriv_apply]
  have hfd_cont : ContinuousAt (fun q : M × ℝ ↦ fderiv ℝ g (q.2, φ q.1)) (y₀, s₀) :=
    ContinuousAt.comp (f := fun q : M × ℝ ↦ (q.2, φ q.1))
      ((hg_cd.fderiv_right (m := 1) (by simp)).continuousAt) (continuousAt_snd.prodMk hφ_fst)
  have h_met_cont : ∀ i j, ContinuousAt
      (fun q : M × ℝ ↦ chartInvGramMatrix (I := I) y₀ q.1
        ((finCongr hdim).symm i) ((finCongr hdim).symm j)) (y₀, s₀) := fun i j ↦
    ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 1) y₀
      ((finCongr hdim).symm i) ((finCongr hdim).symm j)).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) y₀).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using
          mem_chart_source H y₀))).comp_of_eq
      (continuousAt_fst : ContinuousAt Prod.fst (y₀, s₀)) rfl
  have hsum_cont : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → M × ℝ → ℝ),
      (∀ i ∈ s, ContinuousAt (F i) (y₀, s₀)) →
        ContinuousAt (fun q ↦ ∑ i ∈ s, F i q) (y₀, s₀) := by
    intro s F hF; induction s using Finset.induction with
    | empty => simp [continuousAt_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  exact ContinuousAt.congr_of_eventuallyEq
    (hsum_cont _ _ fun i _ ↦ hsum_cont _ _ fun j _ ↦
      ((h_met_cont i j).mul (hfd_cont.clm_apply continuousAt_const)).mul
        (hfd_cont.clm_apply continuousAt_const)) h_grad_eq

private lemma exists_radialCutoff_weightedBarrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 1 ≤ Module.finrank ℝ E) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K : ℝ} (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K) {x₀ x₁ : M} {R : ℝ} (hR : 0 < R) (hx₁ : dist x₀ x₁ < 3 * R / 4)
    (hRic : ∀ x ∈ Metric.ball x₀ R, ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v) :
    ∃ rhoBar : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) ∞ rhoBar x₁ ∧
      rhoBar x₁ = radialCutoff R (dist x₀ x₁) ∧
      (∀ᶠ y in 𝓝 x₁, 0 ≤ rhoBar y ∧ rhoBar y ≤ radialCutoff R (dist x₀ y)) ∧
      ‖mgradient I rhoBar x₁‖ ^ 4 ≤ (4 * radialDerivConst / R) ^ 4 * rhoBar x₁ ^ 3 ∧
      (0 ≤ -(weightedLaplacian I φ rhoBar x₁) →
        (-(weightedLaplacian I φ rhoBar x₁)) ^ 2 ≤
          (2 * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
            2 * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2) * rhoBar x₁) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrc1_pos : 0 < radialDerivConst := lt_of_lt_of_le one_pos one_le_radialDerivConst
  have hrc2_pos : 0 < radialSecondDerivConst := lt_trans one_pos one_lt_radialSecondDerivConst
  have hm1 : 0 ≤ m - 1 := by
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hxx₀ : x₁ = x₀
  · subst hxx₀
    refine ⟨fun _ ↦ 1, contMDiffAt_const,
      by rw [dist_self, radialCutoff_eq_one hR (by linarith)], ?_, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds x₁ (by positivity : 0 < R / 2)] with y hy
      rw [Metric.mem_ball, dist_comm] at hy
      rw [radialCutoff_eq_one hR hy.le]; exact ⟨zero_le_one, le_rfl⟩
    · rw [mgradient_const, Pi.zero_apply, norm_zero, zero_pow (by norm_num)]
      positivity
    · intro _
      rw [weightedLaplacian_const_right, neg_zero, zero_pow two_ne_zero]
      positivity
  · have hRic_cb : ∀ x ∈ Metric.closedBall x₀ (dist x₀ x₁), ∀ v : TangentSpace I x,
        -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v := by
      intro x hx v
      rw [Metric.mem_closedBall, dist_comm] at hx
      exact hRic x (Metric.mem_ball.mpr (by rw [dist_comm]; linarith)) v
    obtain ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap⟩ :=
      exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall
        hφ hm hm_eq hK hxx₀ hRic_cb
    let η : ℝ → ℝ := radialCutoff R
    have hη_sm : ContDiff ℝ ∞ η := radialCutoff_contDiff R
    have hη_diff : Differentiable ℝ η := hη_sm.differentiable (by simp)
    have hη'_diff : Differentiable ℝ (deriv η) :=
      (hη_sm.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.differentiable (by simp)
    refine ⟨η ∘ g, hη_sm.contDiffAt.contMDiffAt.comp x₁ hg_sm, by rw [comp_apply, hg_p],
      hg_ge.mono fun y hy ↦ ⟨radialCutoff_nonneg _ _, radialCutoff_antitone hR hy⟩, ?_, ?_⟩
    · have hgnorm : ‖mgradient I (η ∘ g) x₁‖ = |deriv η (dist x₀ x₁)| := by
        rw [mgradient_comp_deriv (hη_diff (g x₁)) (hg_sm.mdifferentiableAt (by simp)),
          norm_smul, Real.norm_eq_abs, hg_grad, mul_one, hg_p]
      rw [hgnorm]
      have h1 := radialCutoff_deriv_bound hR (dist x₀ x₁)
      have hpow4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
      have hrp : (η (dist x₀ x₁) ^ (3 / 4 : ℝ)) ^ 4 = η (dist x₀ x₁) ^ 3 := by
        dsimp only [η]
        rw [← Real.rpow_natCast (radialCutoff R (dist x₀ x₁) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (radialCutoff_nonneg _ _)]
        norm_num
      rw [mul_pow, show radialCutoff R (dist x₀ x₁) = η (dist x₀ x₁) from rfl, hrp] at hpow4
      simpa only [comp_apply, hg_p] using hpow4
    · intro hneg_nn
      have hcomp := weightedLaplacian_comp_of_contDiffAt I φ
        ((hη_sm.of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 η (g x₁))
        (hg_sm.of_le (by simp))
      rw [hcomp, hg_p, hg_grad, one_pow, mul_one] at hneg_nn ⊢
      rcases le_or_gt (dist x₀ x₁) (R / 2) with hr_le | hr_gt
      · have hd1 : deriv η (dist x₀ x₁) = 0 := deriv_eq_zero_on_Iic hη_diff
          (fun r hr ↦ radialCutoff_eq_one hR hr) hr_le
        have hd2 : deriv (deriv η) (dist x₀ x₁) = 0 := deriv_eq_zero_on_Iic hη'_diff
          (fun r hr ↦ deriv_eq_zero_on_Iic hη_diff
            (fun s hs ↦ radialCutoff_eq_one hR hs) hr) hr_le
        rw [hd1, hd2, zero_mul, zero_add, neg_zero, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (radialCutoff_nonneg _ _)
      · have hder_nonpos : deriv η (dist x₀ x₁) ≤ 0 := deriv_radialCutoff_nonpos hR (dist x₀ x₁)
        have hlap_le : weightedLaplacian I φ g x₁ ≤
            2 * (m - 1) / R + Real.sqrt ((m - 1) * K) := by
          have hinv : (m - 1) / dist x₀ x₁ ≤ 2 * (m - 1) / R := by
            rw [div_le_div_iff₀ (dist_pos.mpr (Ne.symm hxx₀)) hR]
            nlinarith
          linarith [hg_lap]
        have h_term1 : -(deriv η (dist x₀ x₁) * weightedLaplacian I φ g x₁) ≤
            |deriv η (dist x₀ x₁)| * (2 * (m - 1) / R + Real.sqrt ((m - 1) * K)) := by
          rw [← neg_mul, ← abs_of_nonpos hder_nonpos]
          exact mul_le_mul_of_nonneg_left hlap_le (abs_nonneg _)
        have h_bd1 := radialCutoff_deriv_bound_half hR (dist x₀ x₁)
        have h_bd2 := radialCutoff_second_deriv_bound hR (dist x₀ x₁)
        have h_lin : -(deriv η (dist x₀ x₁) * weightedLaplacian I φ g x₁ +
              deriv (deriv η) (dist x₀ x₁)) ≤
            ((8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) / R ^ 2 +
              4 * radialDerivConst * Real.sqrt ((m - 1) * K) / R) *
              (η (dist x₀ x₁) ^ (1 / 2 : ℝ)) := by
          have h1 : |deriv η (dist x₀ x₁)| * (2 * (m - 1) / R + Real.sqrt ((m - 1) * K)) ≤
              ((4 * radialDerivConst) / R * η (dist x₀ x₁) ^ (1 / 2 : ℝ)) *
                (2 * (m - 1) / R + Real.sqrt ((m - 1) * K)) :=
            mul_le_mul_of_nonneg_right h_bd1 (by positivity)
          have h2 : -deriv (deriv η) (dist x₀ x₁) ≤
              16 * radialSecondDerivConst / R ^ 2 * η (dist x₀ x₁) ^ (1 / 2 : ℝ) :=
            (neg_le_abs _).trans h_bd2
          linarith only [h_term1, h1, h2, show ((4 * radialDerivConst) / R *
              η (dist x₀ x₁) ^ (1 / 2 : ℝ)) * (2 * (m - 1) / R + Real.sqrt ((m - 1) * K)) +
              16 * radialSecondDerivConst / R ^ 2 * η (dist x₀ x₁) ^ (1 / 2 : ℝ) =
            ((8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) / R ^ 2 +
              4 * radialDerivConst * Real.sqrt ((m - 1) * K) / R) *
              η (dist x₀ x₁) ^ (1 / 2 : ℝ) by ring]
        have hsq := pow_le_pow_left₀ hneg_nn h_lin 2
        have hrp_sq : (η (dist x₀ x₁) ^ (1 / 2 : ℝ)) ^ 2 = η (dist x₀ x₁) := by
          dsimp only [η]
          rw [← Real.rpow_natCast (radialCutoff R (dist x₀ x₁) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (radialCutoff_nonneg _ _)]
          norm_num
        have h_sum_sq : ∀ A B : ℝ, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := fun A B ↦ by
          nlinarith [sq_nonneg (A - B)]
        have hrt_sq : Real.sqrt ((m - 1) * K) ^ 2 = (m - 1) * K :=
          Real.sq_sqrt (mul_nonneg hm1 hK)
        rw [mul_pow, hrp_sq] at hsq
        have hpoly : ((8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) / R ^ 2 +
              4 * radialDerivConst * Real.sqrt ((m - 1) * K) / R) ^ 2 ≤
            2 * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
              2 * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 := by
          have hs := h_sum_sq
            ((8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) / R ^ 2)
            (4 * radialDerivConst * Real.sqrt ((m - 1) * K) / R)
          refine hs.trans_eq ?_
          rw [div_pow, div_pow, mul_pow, mul_pow, hrt_sq]
          ring
        refine hsq.trans ?_
        rw [comp_apply, hg_p]
        exact mul_le_mul_of_nonneg_right hpoly (radialCutoff_nonneg _ _)

end ContinuityAndBarrier

/-! ### 3. Algebraic Young-inequality closure for Eq. (3.2)–Eq. (1.8) -/

section MainAlgebra

private lemma young_four_three {a c : ℝ} :
    2 * a ^ 3 * c ≤ a ^ 4 + (27 / 16 : ℝ) * c ^ 4 := by
  have h1 : 0 ≤ (a - (3 / 2 : ℝ) * c) ^ 2 *
      (3 * a ^ 2 + 2 * a * ((3 / 2 : ℝ) * c) + ((3 / 2 : ℝ) * c) ^ 2) := by
    have hq : 0 ≤ 3 * a ^ 2 + 2 * a * ((3 / 2 : ℝ) * c) + ((3 / 2 : ℝ) * c) ^ 2 := by
      nlinarith [sq_nonneg (a + (3 / 2 : ℝ) * c), sq_nonneg a]
    exact mul_nonneg (sq_nonneg _) hq
  nlinarith

private lemma young_two_two {δ A B : ℝ} (hδ : 0 < δ) :
    A * B ≤ (δ / 12) * A ^ 2 + (3 / δ) * B ^ 2 := by
  have h1 : 0 ≤ (δ * A - 6 * B) ^ 2 := sq_nonneg _
  have hdiff : (δ / 12) * A ^ 2 + (3 / δ) * B ^ 2 - A * B =
      (δ * A - 6 * B) ^ 2 / (12 * δ) := by
    field_simp [hδ.ne']
    ring
  have hnn : 0 ≤ (δ * A - 6 * B) ^ 2 / (12 * δ) := div_nonneg h1 (by positivity)
  linarith

private lemma main_pointwise_algebra
    {α δ m K a R T ψ₁ ω₁ f₁ gnormψ gnormf ip Lψ dtψ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hm1 : 0 ≤ m - 1) (hK : 0 ≤ K) (hR : 0 < R) (hT : 0 < T)
    (hψ_pos : 0 < ψ₁) (hψ_le : ψ₁ ≤ 1) (hω_nn : 0 ≤ ω₁) (hD : δ ≤ α - f₁)
    (hgf : gnormf ^ 2 / (α - f₁) ^ 2 = ω₁)
    (hgf_nn : 0 ≤ gnormf)
    (hip : |ip| ≤ gnormf * gnormψ)
    (hgψ : gnormψ ^ 4 ≤ (4 * radialDerivConst / R) ^ 4 * ψ₁ ^ 3)
    (hLψ : 0 ≤ -Lψ → -Lψ ≤ 0 ∨
      (-Lψ) ^ 2 ≤ (2 * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
        2 * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2) * ψ₁)
    (hdtψ : dtψ ^ 2 ≤ (4 * temporalDerivConst / T) ^ 2 * ψ₁)
    (hineq : 2 * ψ₁ * (α - f₁) * ω₁ ^ 2 ≤
      ((2 * (1 - α) + 2 * f₁) / (α - f₁) * ip) * ω₁ +
        2 * (gnormψ ^ 2 / ψ₁) * ω₁ - Lψ * ω₁ + dtψ * ω₁ -
        2 * (a - K) * ψ₁ * ω₁ - 2 * (a * f₁ / (α - f₁)) * ψ₁ * ω₁) :
    ψ₁ * ω₁ ^ 2 ≤
      (wuMainCTilde / R * wuBeta α δ) ^ 4 +
        (wuMainCADM α δ m / R) ^ 4 +
        (wuMainCDelta δ / Real.sqrt T) ^ 4 +
        (wuMainCDelta δ * Real.sqrt (|a| + K)) ^ 4 +
        (wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) ^ 4 := by
  have hrc1 := one_le_radialDerivConst
  have hrc2 := one_lt_radialSecondDerivConst
  have htc1 := one_le_temporalDerivConst
  set D : ℝ := α - f₁
  have hD_pos : 0 < D := lt_of_lt_of_le hδ hD
  have hsqrt_ω : Real.sqrt ω₁ = gnormf / D := by
    rw [← hgf, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hgf_nn, Real.sqrt_sq hD_pos.le]
  set u : ℝ := Real.sqrt ω₁
  have hu2 : u ^ 2 = ω₁ := Real.sq_sqrt hω_nn
  have hu4 : u ^ 4 = ω₁ ^ 2 := by rw [← hu2]; ring
  -- Term 1a: (2 * f₁ / D * ip) * ω₁
  have ht1a : (2 * f₁ / D * ip) * ω₁ ≤
      ψ₁ * D * ω₁ ^ 2 +
        (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D := by
    set s : ℝ := Real.sqrt (Real.sqrt (ψ₁ * D))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos hψ_pos hD_pos))
    have hs4 : s ^ 4 = ψ₁ * D := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (ψ₁ * D)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = ψ₁ * D := Real.sq_sqrt (mul_pos hψ_pos hD_pos).le
    have hbound1 : (2 * f₁ / D * ip) * ω₁ ≤ 2 * |f₁| * (gnormf / D) * gnormψ * ω₁ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hD_pos, abs_of_nonneg hω_nn]
      have hle : 2 * |f₁| / D * |ip| * ω₁ ≤ 2 * |f₁| / D * (gnormf * gnormψ) * ω₁ := by
        gcongr
      exact hle.trans_eq (by ring)
    have heq1 : 2 * |f₁| * (gnormf / D) * gnormψ * ω₁ =
        2 * (s * u) ^ 3 * (|f₁| * gnormψ / s ^ 3) := by
      rw [← hsqrt_ω, ← hu2]
      field_simp [hs_pos.ne']
    have hy1 := young_four_three (a := s * u) (c := |f₁| * gnormψ / s ^ 3)
    have hpow4 : (s * u) ^ 4 = ψ₁ * D * ω₁ ^ 2 := by rw [mul_pow, hs4, hu4]
    have hc4 : (|f₁| * gnormψ / s ^ 3) ^ 4 ≤
        (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D := by
      have hs12 : (s ^ 3) ^ 4 = ψ₁ ^ 3 * D ^ 3 := by
        calc (s ^ 3) ^ 4 = (s ^ 4) ^ 3 := by ring
          _ = (ψ₁ * D) ^ 3 := by rw [hs4]
          _ = ψ₁ ^ 3 * D ^ 3 := by ring
      have hf4 : |f₁| ^ 4 = f₁ ^ 4 := by
        calc |f₁| ^ 4 = (|f₁| ^ 2) ^ 2 := by ring
          _ = (f₁ ^ 2) ^ 2 := by rw [sq_abs]
          _ = f₁ ^ 4 := by ring
      rw [div_pow, mul_pow, hs12, hf4]
      have hmul := mul_le_mul_of_nonneg_left hgψ
        ((pow_nonneg (sq_nonneg f₁) 2).trans_eq (by ring : (f₁ ^ 2) ^ 2 = f₁ ^ 4))
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ ψ₁ ^ 3 * D ^ 3)
      refine hdiv.trans_eq ?_
      rw [div_pow]
      field_simp [hψ_pos.ne', hD_pos.ne', hR.ne']
    have h27 : (27 / 16 : ℝ) * (|f₁| * gnormψ / s ^ 3) ^ 4 ≤
        (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D :=
      (mul_le_mul_of_nonneg_left hc4 (by norm_num)).trans_eq (by ring)
    calc (2 * f₁ / D * ip) * ω₁
        ≤ 2 * |f₁| * (gnormf / D) * gnormψ * ω₁ := hbound1
      _ = 2 * (s * u) ^ 3 * (|f₁| * gnormψ / s ^ 3) := heq1
      _ ≤ (s * u) ^ 4 + (27 / 16 : ℝ) * (|f₁| * gnormψ / s ^ 3) ^ 4 := hy1
      _ ≤ ψ₁ * D * ω₁ ^ 2 +
            (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D := by
          rw [hpow4]
          exact add_le_add le_rfl h27
  -- Term 1b: (2 * (1 - α) / D * ip) * ω₁
  have ht1b : (2 * (1 - α) / D * ip) * ω₁ ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 +
        2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) := by
    set p : ℝ := Real.sqrt (Real.sqrt ((δ / 12) * ψ₁))
    have hp_pos : 0 < p := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hp4 : p ^ 4 = (δ / 12) * ψ₁ := by
      calc p ^ 4 = (p ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((δ / 12) * ψ₁)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (δ / 12) * ψ₁ := Real.sq_sqrt (by positivity)
    have hbound1 : (2 * (1 - α) / D * ip) * ω₁ ≤ 2 * |1 - α| * (gnormf / D) * gnormψ * ω₁ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hD_pos, abs_of_nonneg hω_nn]
      have hle : 2 * |1 - α| / D * |ip| * ω₁ ≤ 2 * |1 - α| / D * (gnormf * gnormψ) * ω₁ := by
        gcongr
      exact hle.trans_eq (by ring)
    have heq1 : 2 * |1 - α| * (gnormf / D) * gnormψ * ω₁ =
        2 * (p * u) ^ 3 * (|1 - α| * gnormψ / p ^ 3) := by
      rw [← hsqrt_ω, ← hu2]
      field_simp [hp_pos.ne']
    have hy1 := young_four_three (a := p * u) (c := |1 - α| * gnormψ / p ^ 3)
    have hpow4 : (p * u) ^ 4 = (δ / 12) * ψ₁ * ω₁ ^ 2 := by rw [mul_pow, hp4, hu4]
    have hc4 : (27 / 16 : ℝ) * (|1 - α| * gnormψ / p ^ 3) ^ 4 ≤
        2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) := by
      have hp12 : (p ^ 3) ^ 4 = (δ / 12) ^ 3 * ψ₁ ^ 3 := by
        calc (p ^ 3) ^ 4 = (p ^ 4) ^ 3 := by ring
          _ = ((δ / 12) * ψ₁) ^ 3 := by rw [hp4]
          _ = (δ / 12) ^ 3 * ψ₁ ^ 3 := by ring
      rw [div_pow, mul_pow, hp12]
      have hmul := mul_le_mul_of_nonneg_left hgψ (pow_nonneg (abs_nonneg (1 - α)) 4)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (δ / 12) ^ 3 * ψ₁ ^ 3)
      refine (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq ?_
      rw [div_pow]
      field_simp [hδ.ne', hψ_pos.ne', hR.ne']
      ring
    calc (2 * (1 - α) / D * ip) * ω₁
        ≤ 2 * |1 - α| * (gnormf / D) * gnormψ * ω₁ := hbound1
      _ = 2 * (p * u) ^ 3 * (|1 - α| * gnormψ / p ^ 3) := heq1
      _ ≤ (p * u) ^ 4 + (27 / 16 : ℝ) * (|1 - α| * gnormψ / p ^ 3) ^ 4 := hy1
      _ ≤ (δ / 12) * ψ₁ * ω₁ ^ 2 +
            2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) := by
          rw [hpow4]
          exact add_le_add le_rfl hc4
  -- Quadratic Young helper in `(√ψ₁ * ω₁)` and `M / √ψ₁`
  have hquad : ∀ M : ℝ, M * ω₁ ≤ (δ / 12) * ψ₁ * ω₁ ^ 2 + (3 / δ) * (M ^ 2 / ψ₁) := by
    intro M
    have hy := young_two_two hδ (A := Real.sqrt ψ₁ * ω₁) (B := M / Real.sqrt ψ₁)
    have hLHS : (Real.sqrt ψ₁ * ω₁) * (M / Real.sqrt ψ₁) = M * ω₁ := by
      field_simp [(Real.sqrt_pos.mpr hψ_pos).ne']
    have hA2 : (Real.sqrt ψ₁ * ω₁) ^ 2 = ψ₁ * ω₁ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hψ_pos.le]
    have hB2 : (M / Real.sqrt ψ₁) ^ 2 = M ^ 2 / ψ₁ := by
      rw [div_pow, Real.sq_sqrt hψ_pos.le]
    rw [hLHS, hA2, hB2] at hy
    exact hy.trans_eq (by ring)
  -- Term 2: 2 * (gnormψ ^ 2 / ψ₁) * ω₁
  have ht2 : 2 * (gnormψ ^ 2 / ψ₁) * ω₁ ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 + (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 := by
    have hq := hquad (2 * (gnormψ ^ 2 / ψ₁))
    have hsq : (2 * (gnormψ ^ 2 / ψ₁)) ^ 2 / ψ₁ ≤ 4 * (4 * radialDerivConst) ^ 4 / R ^ 4 := by
      have heq : (2 * (gnormψ ^ 2 / ψ₁)) ^ 2 / ψ₁ = 4 * (gnormψ ^ 4 / ψ₁ ^ 3) := by
        field_simp [hψ_pos.ne']; ring
      rw [heq]
      have hdiv := div_le_div_of_nonneg_right hgψ (pow_nonneg hψ_pos.le 3)
      refine (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq ?_
      rw [div_pow]
      field_simp [hψ_pos.ne', hR.ne']
    have h3d : (3 / δ) * ((2 * (gnormψ ^ 2 / ψ₁)) ^ 2 / ψ₁) ≤
        (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 / δ)).trans_eq (by ring)
    exact hq.trans (add_le_add le_rfl h3d)
  -- Term 3: -Lψ * ω₁
  have ht3 : -Lψ * ω₁ ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 +
        (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
        (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 := by
    rcases le_or_gt (-Lψ) 0 with hL_le | hL_gt
    · have h1 : -Lψ * ω₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL_le hω_nn
      have h2 : 0 ≤ (δ / 12) * ψ₁ * ω₁ ^ 2 +
          (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
          (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 := by positivity
      linarith only [h1, h2]
    · have hq := hquad (-Lψ)
      have hLsq : (-Lψ) ^ 2 / ψ₁ ≤
          2 * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
            2 * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 := by
        rcases hLψ hL_gt.le with h0 | hbd
        · linarith only [h0, hL_gt]
        · exact (div_le_iff₀ hψ_pos).mpr hbd
      have h3d : (3 / δ) * ((-Lψ) ^ 2 / ψ₁) ≤
          (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
            (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 :=
        (mul_le_mul_of_nonneg_left hLsq (by positivity : 0 ≤ 3 / δ)).trans_eq (by ring)
      exact hq.trans ((add_le_add le_rfl h3d).trans_eq (by ring))
  -- Term 4: dtψ * ω₁
  have ht4 : dtψ * ω₁ ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 + (3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2 := by
    have hq := hquad dtψ
    have hdt : dtψ ^ 2 / ψ₁ ≤ (4 * temporalDerivConst) ^ 2 / T ^ 2 := by
      rw [div_le_iff₀ hψ_pos]
      exact hdtψ.trans_eq (by rw [div_pow])
    have h3d : (3 / δ) * (dtψ ^ 2 / ψ₁) ≤ (3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2 :=
      (mul_le_mul_of_nonneg_left hdt (by positivity : 0 ≤ 3 / δ)).trans_eq (by ring)
    exact hq.trans (add_le_add le_rfl h3d)
  -- Term 5: -2 * (a - K) * ψ₁ * ω₁
  have ht5 : -(2 * (a - K) * ψ₁ * ω₁) ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 + (12 / δ) * (|a| + K) ^ 2 := by
    have hM : -(2 * (a - K) * ψ₁) ≤ 2 * (|a| + K) * ψ₁ := by
      have ha_le : -a ≤ |a| := neg_le_abs a
      calc -(2 * (a - K) * ψ₁) = 2 * ((-a) + K) * ψ₁ := by ring
        _ ≤ 2 * (|a| + K) * ψ₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add ha_le le_rfl) (by norm_num)) hψ_pos.le
    have h1 : -(2 * (a - K) * ψ₁ * ω₁) ≤ (2 * (|a| + K) * ψ₁) * ω₁ := by
      calc -(2 * (a - K) * ψ₁ * ω₁) = (-(2 * (a - K) * ψ₁)) * ω₁ := by ring
        _ ≤ (2 * (|a| + K) * ψ₁) * ω₁ := mul_le_mul_of_nonneg_right hM hω_nn
    have hq := hquad (2 * (|a| + K) * ψ₁)
    have hsq : (2 * (|a| + K) * ψ₁) ^ 2 / ψ₁ ≤ 4 * (|a| + K) ^ 2 := by
      have heq : (2 * (|a| + K) * ψ₁) ^ 2 / ψ₁ = 4 * (|a| + K) ^ 2 * ψ₁ := by
        field_simp [hψ_pos.ne']
        ring
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hψ_le
    have h3d : (3 / δ) * ((2 * (|a| + K) * ψ₁) ^ 2 / ψ₁) ≤ (12 / δ) * (|a| + K) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 / δ)).trans_eq (by ring)
    exact h1.trans (hq.trans (add_le_add le_rfl h3d))
  -- Term 6: -2 * (a * f₁ / D) * ψ₁ * ω₁
  have ht6 : -(2 * (a * f₁ / D) * ψ₁ * ω₁) ≤
      (δ / 12) * ψ₁ * ω₁ ^ 2 + (12 / δ) * a ^ 2 * (f₁ / D) ^ 2 := by
    have hM : -(2 * (a * f₁ / D) * ψ₁) ≤ 2 * |a| * |f₁ / D| * ψ₁ := by
      have hle : -(a * (f₁ / D)) ≤ |a| * |f₁ / D| := by
        calc -(a * (f₁ / D)) ≤ |a * (f₁ / D)| := neg_le_abs _
          _ = |a| * |f₁ / D| := abs_mul _ _
      calc -(2 * (a * f₁ / D) * ψ₁) = 2 * (-(a * (f₁ / D))) * ψ₁ := by ring
        _ ≤ 2 * (|a| * |f₁ / D|) * ψ₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hψ_pos.le
        _ = 2 * |a| * |f₁ / D| * ψ₁ := by ring
    have h1 : -(2 * (a * f₁ / D) * ψ₁ * ω₁) ≤ (2 * |a| * |f₁ / D| * ψ₁) * ω₁ := by
      calc -(2 * (a * f₁ / D) * ψ₁ * ω₁) = (-(2 * (a * f₁ / D) * ψ₁)) * ω₁ := by ring
        _ ≤ (2 * |a| * |f₁ / D| * ψ₁) * ω₁ := mul_le_mul_of_nonneg_right hM hω_nn
    have hq := hquad (2 * |a| * |f₁ / D| * ψ₁)
    have hsq : (2 * |a| * |f₁ / D| * ψ₁) ^ 2 / ψ₁ ≤ 4 * a ^ 2 * (f₁ / D) ^ 2 := by
      have heq : (2 * |a| * |f₁ / D| * ψ₁) ^ 2 / ψ₁ = 4 * a ^ 2 * (f₁ / D) ^ 2 * ψ₁ := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, div_pow]
        field_simp [hψ_pos.ne', hD_pos.ne']
        ring
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hψ_le
    have h3d : (3 / δ) * ((2 * |a| * |f₁ / D| * ψ₁) ^ 2 / ψ₁) ≤
        (12 / δ) * a ^ 2 * (f₁ / D) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 / δ)).trans_eq (by ring)
    exact h1.trans (hq.trans (add_le_add le_rfl h3d))
  -- Combine all bounds
  have h_sum : 2 * ψ₁ * D * ω₁ ^ 2 ≤
      ψ₁ * D * ω₁ ^ 2 + (δ / 2) * ψ₁ * ω₁ ^ 2 +
        (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D +
        (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) +
          (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 +
          (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
          (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 +
          (3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2 +
          (12 / δ) * (|a| + K) ^ 2 +
          (12 / δ) * a ^ 2 * (f₁ / D) ^ 2) := by
    have hsplit : ((2 * (1 - α) + 2 * f₁) / D * ip) * ω₁ =
        (2 * f₁ / D * ip) * ω₁ + (2 * (1 - α) / D * ip) * ω₁ := by ring
    linarith only [hineq, hsplit, ht1a, ht1b, ht2, ht3, ht4, ht5, ht6]
  have hδ_le_D : (δ / 2) * ψ₁ * ω₁ ^ 2 ≤ (1 / 2 : ℝ) * ψ₁ * D * ω₁ ^ 2 := by
    calc (δ / 2) * ψ₁ * ω₁ ^ 2 = ((1 / 2 : ℝ) * (ψ₁ * ω₁ ^ 2)) * δ := by ring
      _ ≤ ((1 / 2 : ℝ) * (ψ₁ * ω₁ ^ 2)) * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (1 / 2 : ℝ) * ψ₁ * D * ω₁ ^ 2 := by ring
  have h_half : (1 / 2 : ℝ) * ψ₁ * D * ω₁ ^ 2 ≤
      (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D +
        (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) +
          (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 +
          (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
          (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 +
          (3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2 +
          (12 / δ) * (|a| + K) ^ 2 +
          (12 / δ) * a ^ 2 * (f₁ / D) ^ 2) := by
    linarith only [h_sum, hδ_le_D]
  set Rrest : ℝ :=
    2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) +
      (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 +
      (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
      (6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2 +
      (3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2 +
      (12 / δ) * (|a| + K) ^ 2 +
      (12 / δ) * a ^ 2 * (f₁ / D) ^ 2
  have hRrest_nn : 0 ≤ Rrest := by positivity
  have hmul2 : ψ₁ * ω₁ ^ 2 ≤
      (27 / 8 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 + (2 / δ) * Rrest := by
    have hdivD := div_le_div_of_nonneg_right h_half hD_pos.le
    have hdiv_lhs : (1 / 2 : ℝ) * ψ₁ * D * ω₁ ^ 2 / D = (1 / 2 : ℝ) * ψ₁ * ω₁ ^ 2 := by
      field_simp [hD_pos.ne']
    have hdiv_t1 : (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 * D / D =
        (27 / 16 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 := by
      field_simp [hD_pos.ne']
    have hdiv_r : Rrest / D ≤ Rrest / δ := by
      rw [div_le_div_iff₀ hD_pos hδ]
      exact mul_le_mul_of_nonneg_left hD hRrest_nn
    rw [add_div, hdiv_lhs, hdiv_t1] at hdivD
    exact (mul_le_mul_of_nonneg_left (hdivD.trans (add_le_add le_rfl hdiv_r))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq' (by ring) |>.trans_eq (by ring)
  -- Bound `|f₁ / D| ≤ wuBeta α δ`
  have hfD_le_beta : |f₁ / D| ≤ wuBeta α δ := by
    rcases le_or_gt f₁ 0 with hf_le | hf_gt
    · have hnum : |f₁| ≤ D := by
        rw [abs_of_nonpos hf_le]
        dsimp only [D]; linarith only [hα]
      have hle1 : |f₁| / D ≤ 1 := (div_le_one hD_pos).mpr hnum
      rw [abs_div, abs_of_pos hD_pos]
      exact hle1.trans (one_le_wuBeta α δ)
    · have hf_le_sub : f₁ ≤ α - δ := by dsimp only [D] at hD; linarith only [hD]
      have hdiv : f₁ / D ≤ α / δ - 1 := by
        calc f₁ / D ≤ f₁ / δ := div_le_div_of_nonneg_left hf_gt.le hδ hD
          _ ≤ (α - δ) / δ := div_le_div_of_nonneg_right hf_le_sub hδ.le
          _ = α / δ - 1 := by field_simp [hδ.ne']
      rw [abs_of_nonneg (div_nonneg hf_gt.le hD_pos.le)]
      exact (hdiv.trans (le_abs_self _)).trans (abs_div_sub_one_le_wuBeta α δ)
  have hfD_sq : (f₁ / D) ^ 2 ≤ wuBeta α δ ^ 2 := by
    rw [← sq_abs (f₁ / D)]
    exact pow_le_pow_left₀ (abs_nonneg _) hfD_le_beta 2
  have hfD_pow4 : (f₁ / D) ^ 4 ≤ wuBeta α δ ^ 4 := by
    rw [show (f₁ / D) ^ 4 = ((f₁ / D) ^ 2) ^ 2 by ring,
      show wuBeta α δ ^ 4 = (wuBeta α δ ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hfD_sq 2
  -- Absorb `K / R^2`
  have hm_max : m - 1 = max 0 (m - 1) := (max_eq_right hm1).symm
  have habsorb : (2 / δ) * ((6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2) ≤
      (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2 * R ^ 4) +
        (1 / δ ^ 2) * K ^ 2 := by
    have hlhs_eq : (2 / δ) * ((6 / δ) * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2) =
        (192 * radialDerivConst ^ 2 * max 0 (m - 1)) * K / (δ ^ 2 * R ^ 2) := by
      rw [← hm_max]; ring
    have hd : (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2 * R ^ 4) +
          (1 / δ ^ 2) * K ^ 2 -
        (192 * radialDerivConst ^ 2 * max 0 (m - 1)) * K / (δ ^ 2 * R ^ 2) =
        (192 * radialDerivConst ^ 2 * max 0 (m - 1) - 2 * K * R ^ 2) ^ 2 / (4 * δ ^ 2 * R ^ 4) := by
      field_simp [hδ.ne', hR.ne']
      ring
    have hnn : 0 ≤
        (192 * radialDerivConst ^ 2 * max 0 (m - 1) - 2 * K * R ^ 2) ^ 2 / (4 * δ ^ 2 * R ^ 4) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith only [hlhs_eq, hd, hnn]
  have hK_le : K ^ 2 ≤ (|a| + K) ^ 2 :=
    pow_le_pow_left₀ hK (le_add_of_nonneg_left (abs_nonneg a)) 2
  -- Compare each of the five terms to the fourth powers
  have ht_beta4 : (27 / 8 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 ≤
      (wuMainCTilde / R * wuBeta α δ) ^ 4 := by
    have h1 : (27 / 8 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 ≤
        16 * (4 * radialDerivConst) ^ 4 * wuBeta α δ ^ 4 / R ^ 4 := by
      gcongr
      norm_num
    refine h1.trans_eq ?_
    rw [wuMainCTilde_def]
    ring
  have ht_adm4 : (2 / δ) *
        (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) +
          (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 +
          (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4) +
        (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2 * R ^ 4) ≤
      (wuMainCADM α δ m / R) ^ 4 := by
    have heq : (2 / δ) *
          (2916 * |1 - α| ^ 4 * (4 * radialDerivConst) ^ 4 / (δ ^ 3 * R ^ 4) +
            (12 / δ) * (4 * radialDerivConst) ^ 4 / R ^ 4 +
            (6 / δ) * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 /
              R ^ 4) +
          (192 * radialDerivConst ^ 2 * max 0 (m - 1)) ^ 2 / (4 * δ ^ 2 * R ^ 4) =
        wuMainCADMInner α δ m / R ^ 4 := by
      rw [wuMainCADMInner, ← hm_max]
      field_simp [hδ.ne', hR.ne']
    rw [heq, div_pow]
    exact div_le_div_of_nonneg_right wuMainCADM_pow_four (by positivity)
  have hCdelta_pow4 : (wuMainCDelta δ) ^ 4 = (10 * temporalDerivConst + 5) ^ 2 / δ ^ 2 := by
    rw [wuMainCDelta_def, div_pow,
      show Real.sqrt (10 * temporalDerivConst + 5) ^ 4 =
        (Real.sqrt (10 * temporalDerivConst + 5) ^ 2) ^ 2 by ring,
      show Real.sqrt δ ^ 4 = (Real.sqrt δ ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by linarith only [htc1]), Real.sq_sqrt hδ.le]
  have ht_T4 : (2 / δ) * ((3 / δ) * (4 * temporalDerivConst) ^ 2 / T ^ 2) ≤
      (wuMainCDelta δ / Real.sqrt T) ^ 4 := by
    rw [div_pow, hCdelta_pow4, show Real.sqrt T ^ 4 = T ^ 2 by
      rw [show Real.sqrt T ^ 4 = (Real.sqrt T ^ 2) ^ 2 by ring, Real.sq_sqrt hT.le]]
    have hnum : 96 * temporalDerivConst ^ 2 ≤ (10 * temporalDerivConst + 5) ^ 2 := by
      nlinarith only [htc1]
    have h1 : 96 * temporalDerivConst ^ 2 / (δ ^ 2 * T ^ 2) ≤
        (10 * temporalDerivConst + 5) ^ 2 / (δ ^ 2 * T ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    refine (le_of_eq ?_).trans (h1.trans_eq ?_) <;> ring
  have ht_aK4 : (2 / δ) * ((12 / δ) * (|a| + K) ^ 2) + (1 / δ ^ 2) * K ^ 2 ≤
      (wuMainCDelta δ * Real.sqrt (|a| + K)) ^ 4 := by
    rw [mul_pow, hCdelta_pow4, show Real.sqrt (|a| + K) ^ 4 = (|a| + K) ^ 2 by
      rw [show Real.sqrt (|a| + K) ^ 4 = (Real.sqrt (|a| + K) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]]
    have h25 : (25 : ℝ) ≤ (10 * temporalDerivConst + 5) ^ 2 := by nlinarith only [htc1]
    have h1 : 25 / δ ^ 2 * (|a| + K) ^ 2 ≤
        (10 * temporalDerivConst + 5) ^ 2 / δ ^ 2 * (|a| + K) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h25 (by positivity)) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 1 / δ ^ 2), h1,
      show (2 / δ) * ((12 / δ) * (|a| + K) ^ 2) + (1 / δ ^ 2) * (|a| + K) ^ 2 =
        25 / δ ^ 2 * (|a| + K) ^ 2 by ring]
  have ht_aB4 : (2 / δ) * ((12 / δ) * a ^ 2 * (f₁ / D) ^ 2) ≤
      (wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) ^ 4 := by
    have hβ_pos := wuBeta_pos α δ
    rw [mul_pow, mul_pow, hCdelta_pow4,
      show Real.sqrt |a| ^ 4 = a ^ 2 by
        rw [show Real.sqrt |a| ^ 4 = (Real.sqrt |a| ^ 2) ^ 2 by ring,
          Real.sq_sqrt (abs_nonneg a), sq_abs],
      show Real.sqrt (wuBeta α δ) ^ 4 = wuBeta α δ ^ 2 by
        rw [show Real.sqrt (wuBeta α δ) ^ 4 = (Real.sqrt (wuBeta α δ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hβ_pos.le]]
    have h25 : (24 : ℝ) ≤ (10 * temporalDerivConst + 5) ^ 2 := by nlinarith only [htc1]
    have h1 : 24 / δ ^ 2 * a ^ 2 * (f₁ / D) ^ 2 ≤
        (10 * temporalDerivConst + 5) ^ 2 / δ ^ 2 * a ^ 2 * wuBeta α δ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h25 (by positivity))
        (sq_nonneg a)) hfD_sq (sq_nonneg _) (by positivity)
    exact (le_of_eq (by ring)).trans h1
  calc ψ₁ * ω₁ ^ 2
      ≤ (27 / 8 : ℝ) * (4 * radialDerivConst) ^ 4 * (f₁ / D) ^ 4 / R ^ 4 + (2 / δ) * Rrest := hmul2
    _ ≤ (wuMainCTilde / R * wuBeta α δ) ^ 4 +
          (wuMainCADM α δ m / R) ^ 4 +
          (wuMainCDelta δ / Real.sqrt T) ^ 4 +
          (wuMainCDelta δ * Real.sqrt (|a| + K)) ^ 4 +
          (wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) ^ 4 := by
        dsimp only [Rrest]
        linarith only [ht_beta4, ht_adm4, ht_T4, ht_aK4, ht_aB4, habsorb]

end MainAlgebra

/-! ### 4. Main gradient estimates (Theorem 1.2, Theorem C, Remark 1.3(ii)) -/

section MainTheorems

private lemma fourth_root_of_sum_pow_four {X A B C D E : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hineq : X ^ 4 ≤ A ^ 4 + B ^ 4 + C ^ 4 + D ^ 4 + E ^ 4) :
    X ≤ A + B + C + D + E := by
  have hcross : A ^ 4 + B ^ 4 + C ^ 4 + D ^ 4 + E ^ 4 ≤ (A + B + C + D + E) ^ 4 := by
    have hp2 : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ^ 4 + V ^ 4 ≤ (U + V) ^ 4 := fun U V hU hV ↦ by
      have hnon : 0 ≤ 4 * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 + 4 * U * V ^ 3 := by positivity
      linarith [show (U + V) ^ 4 = U ^ 4 + V ^ 4 + (4 * U ^ 3 * V + 6 * U ^ 2 * V ^ 2 +
        4 * U * V ^ 3) by ring]
    have h1 := hp2 A B hA hB
    have h2 := hp2 (A + B) C (by positivity) hC
    have h3 := hp2 (A + B + C) D (by positivity) hD
    have h4 := hp2 (A + B + C + D) E (by positivity) hE
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hineq.trans hcross)

private theorem theorem_main_log_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a : ℝ} {x₀ : M} {t₀ R T m K α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K)
    (hRic : ∀ x ∈ Metric.ball x₀ R, ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v)
    {f : M → ℝ → ℝ} (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ f y p.2) p.1‖ / (α - f p.1 p.2) ≤
        wuMainCTilde / R * wuBeta α δ + wuMainCADM α δ m / R +
          wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
          wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ) := by
  have _ := wuMainCTilde_pos
  have _ := wuMainCDelta_pos hδ
  have _ := wuMainCADM_pos α δ m
  have _ := wuBeta_pos α δ
  intro ⟨x, t⟩ hxt
  have hrhs_nn : 0 ≤ wuMainCTilde / R * wuBeta α δ + wuMainCADM α δ m / R +
      wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
      wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ) := by positivity
  by_cases hn0 : Module.finrank ℝ E = 0
  · rw [mgradient_eq_zero_of_finrank_eq_zero hn0, norm_zero, zero_div]
    exact hrhs_nn
  · have hn_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm1 : 0 ≤ m - 1 := by
      have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hRic_inf : ∀ y ∈ Metric.ball x₀ R, ∀ v : TangentSpace I y,
        -K * ‖v‖ ^ 2 ≤ bakryEmeryRicci I φ y v v := fun y hy v ↦ by
      rcases eq_or_lt_of_le hm with h_eq | h_lt
      · have hm0 : m - (Module.finrank ℝ E : ℝ) = 0 := by linarith
        have hge := hRic y hy v
        rwa [hm0, bakryEmeryRicciDim_apply, inv_zero, zero_mul, sub_zero] at hge
      · exact (hRic y hy v).trans (bakryEmeryRicciDim_le_bakryEmeryRicci (sub_pos.mpr h_lt) y v)
    let ρ : M → ℝ := fun y ↦ radialCutoff R (dist x₀ y)
    let τ : ℝ → ℝ := temporalCutoff t₀ T
    let ψ : M × ℝ → ℝ := fun q ↦ ρ q.1 * τ q.2
    let ωfn : M × ℝ → ℝ := fun q ↦ wuOmega I α f q.1 q.2
    let G : M × ℝ → ℝ := fun q ↦ ψ q * ωfn q
    let S : Set (M × ℝ) := Metric.closedBall x₀ (3 * R / 4) ×ˢ Set.Icc (t₀ - 3 * T / 4) t₀
    have hS_sub : S ⊆ parabolicCylinder x₀ t₀ R T := by
      rintro ⟨y, s⟩ ⟨hy, hs1, hs2⟩
      rw [Metric.mem_closedBall] at hy
      exact mem_parabolicCylinder.mpr ⟨by linarith, by linarith, hs2⟩
    have hS_comp : IsCompact S := isCompact_closedCylinder (I := I) x₀ t₀ (3 * R / 4) (3 * T / 4)
    have hρ_cont : Continuous ρ :=
      (radialCutoff_contDiff R).continuous.comp (continuous_const.dist continuous_id)
    have hτ_cont : Continuous τ := (temporalCutoff_contDiff t₀ T).continuous
    have hψ_cont : Continuous ψ := (hρ_cont.comp continuous_fst).mul (hτ_cont.comp continuous_snd)
    have hf_cont : ContinuousOn (uncurry f) S := fun q hq ↦
      (hf.smooth q (hS_sub hq)).continuousAt.continuousWithinAt
    have hng_cont : ContinuousOn
        (fun q : M × ℝ ↦ ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2) S := fun q hq ↦
      (continuousAt_norm_sq_mgradient_spaceTime hd (hf.smooth q (hS_sub hq))).continuousWithinAt
    have hden_cont : ContinuousOn (fun q : M × ℝ ↦ (α - f q.1 q.2) ^ 2) S :=
      (continuousOn_const.sub hf_cont).pow 2
    have hω_cont : ContinuousOn ωfn S := by
      have heq : ωfn = fun q : M × ℝ ↦
          ‖mgradient I (fun z ↦ f z q.2) q.1‖ ^ 2 / (α - f q.1 q.2) ^ 2 := by
        ext q; exact wuOmega_apply I α f q.1 q.2
      rw [heq]
      exact hng_cont.div hden_cont fun q hq ↦
        pow_ne_zero 2 (lt_of_lt_of_le hδ (hbound q (hS_sub hq))).ne'
    have hG_cont : ContinuousOn G S := hψ_cont.continuousOn.mul hω_cont
    have hxt_S : (x, t) ∈ S := by
      rw [mem_parabolicCylinder] at hxt
      exact ⟨Metric.mem_closedBall.mpr (by linarith [hxt.1]),
        ⟨by linarith [hxt.2.1], hxt.2.2⟩⟩
    obtain ⟨⟨x₁, t₁⟩, hx₁_mem, hx₁_max⟩ := hS_comp.exists_isMaxOn ⟨(x, t), hxt_S⟩ hG_cont
    have hψ_xt : ψ (x, t) = 1 := by
      rw [mem_parabolicCylinder] at hxt
      have hrx : ρ x = 1 := radialCutoff_eq_one hR (by rw [dist_comm]; linarith [hxt.1])
      have htx : τ t = 1 := temporalCutoff_eq_one hT hxt.2.1
      dsimp only [ψ]; rw [hrx, htx, mul_one]
    have hxt_cyl : (x, t) ∈ parabolicCylinder x₀ t₀ R T :=
      parabolicCylinder_half_subset hR hT hxt
    have hD_xt : 0 < α - f x t := lt_of_lt_of_le hδ (hbound (x, t) hxt_cyl)
    by_cases hG_nonpos : G (x₁, t₁) ≤ 0
    · have hω_xt_le : ωfn (x, t) ≤ 0 := by
        calc ωfn (x, t) = G (x, t) := by dsimp only [G]; rw [hψ_xt, one_mul]
          _ ≤ G (x₁, t₁) := hx₁_max hxt_S
          _ ≤ 0 := hG_nonpos
      have hω_xt_eq : ωfn (x, t) = 0 := le_antisymm hω_xt_le (wuOmega_nonneg I α f x t)
      rw [show ωfn (x, t) = ‖mgradient I (fun y ↦ f y t) x‖ ^ 2 / (α - f x t) ^ 2 from
        wuOmega_apply I α f x t, div_eq_zero_iff] at hω_xt_eq
      rcases hω_xt_eq with hn0' | hd0'
      · have hgn0 : ‖mgradient I (fun y ↦ f y t) x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hn0'
        rw [hgn0, zero_div]
        exact hrhs_nn
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hd0') hD_xt.ne'
    · push Not at hG_nonpos
      set ψ₁ : ℝ := ψ (x₁, t₁)
      set ω₁ : ℝ := ωfn (x₁, t₁)
      have hρ₁_nn : 0 ≤ ρ x₁ := radialCutoff_nonneg _ _
      have hρ₁_le : ρ x₁ ≤ 1 := radialCutoff_le_one _ _
      have hτ₁_nn : 0 ≤ τ t₁ := temporalCutoff_nonneg _ _ _
      have hτ₁_le : τ t₁ ≤ 1 := temporalCutoff_le_one _ _ _
      have hψ₁_nn : 0 ≤ ψ₁ := mul_nonneg hρ₁_nn hτ₁_nn
      have hψ₁_le : ψ₁ ≤ 1 := (mul_le_of_le_one_left hτ₁_nn hρ₁_le).trans hτ₁_le
      have hψ₁_pos : 0 < ψ₁ := lt_of_le_of_ne hψ₁_nn fun h ↦ by
        have : G (x₁, t₁) = 0 := by change ψ₁ * ω₁ = 0; rw [← h, zero_mul]
        linarith
      have hω₁_pos : 0 < ω₁ := lt_of_not_ge fun h ↦
        absurd (mul_nonpos_of_nonneg_of_nonpos hψ₁_nn h) (not_le_of_gt hG_nonpos)
      have hρ₁_pos : 0 < ρ x₁ := lt_of_le_of_ne hρ₁_nn fun h ↦ by
        have : ψ₁ = 0 := by change ρ x₁ * τ t₁ = 0; rw [← h, zero_mul]
        linarith
      have hτ₁_pos : 0 < τ t₁ := lt_of_le_of_ne hτ₁_nn fun h ↦ by
        have : ψ₁ = 0 := by change ρ x₁ * τ t₁ = 0; rw [← h, mul_zero]
        linarith
      have hx₁_ball : dist x₀ x₁ < 3 * R / 4 := by
        by_contra hge; push Not at hge
        have : ρ x₁ = 0 := radialCutoff_eq_zero hR hge
        linarith
      have ht₁_gt : t₀ - 3 * T / 4 < t₁ := by
        by_contra hle; push Not at hle
        have : τ t₁ = 0 := temporalCutoff_eq_zero hT hle
        linarith
      have hx₁_cyl : (x₁, t₁) ∈ parabolicCylinder x₀ t₀ R T := hS_sub hx₁_mem
      have hD₁ : δ ≤ α - f x₁ t₁ := hbound (x₁, t₁) hx₁_cyl
      have hD₁_pos : 0 < α - f x₁ t₁ := lt_of_lt_of_le hδ hD₁
      obtain ⟨rhoBar, hrho_sm, hrho_eq, hrho_le, hrho_grad4, hrho_lap⟩ :=
        exists_radialCutoff_weightedBarrier hn_pos hφ hm hm_eq hK hR hx₁_ball hRic
      let ψBar_st : M → ℝ → ℝ := fun y s ↦ τ s * rhoBar y
      have hψBar_eq : ψBar_st x₁ t₁ = ψ₁ := by
        dsimp only [ψBar_st, ψ₁, ψ, ρ]; rw [hrho_eq, mul_comm]
      have hψBar_space : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ψBar_st y t₁) x₁ :=
        contMDiffAt_const.mul hrho_sm
      have hτ_diff : DifferentiableAt ℝ τ t₁ :=
        (temporalCutoff_contDiff t₀ T).differentiable (by simp) t₁
      have hψBar_time : DifferentiableAt ℝ (fun s ↦ ψBar_st x₁ s) t₁ :=
        hτ_diff.mul_const (rhoBar x₁)
      have h_lmax_space : IsLocalMax (fun y ↦ ψBar_st y t₁ * wuOmega I α f y t₁) x₁ := by
        filter_upwards [hrho_le, Metric.isOpen_ball.mem_nhds
          (by rwa [Metric.mem_ball, dist_comm] : x₁ ∈ Metric.ball x₀ (3 * R / 4))] with y hyρ hyb
        have hyS : (y, t₁) ∈ S := ⟨Metric.ball_subset_closedBall hyb, hx₁_mem.2⟩
        have hG_le : G (y, t₁) ≤ G (x₁, t₁) := hx₁_max hyS
        have hωy_nn : 0 ≤ wuOmega I α f y t₁ := wuOmega_nonneg I α f y t₁
        have h1 : ψBar_st y t₁ * wuOmega I α f y t₁ ≤ ψ (y, t₁) * wuOmega I α f y t₁ := by
          have h2 : ψBar_st y t₁ ≤ ψ (y, t₁) := by
            dsimp only [ψBar_st, ψ, ρ]
            rw [mul_comm (τ t₁)]
            exact mul_le_mul_of_nonneg_right hyρ.2 hτ₁_nn
          exact mul_le_mul_of_nonneg_right h2 hωy_nn
        have h3 : ψBar_st x₁ t₁ * wuOmega I α f x₁ t₁ = G (x₁, t₁) := by
          dsimp only [G]; rw [hψBar_eq]
        rw [h3]
        exact h1.trans hG_le
      have hx₁_not_bdy : x₁ ∉ I.boundary M := by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
        exact Set.notMem_empty x₁
      have hω_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ wuOmega I α f y t₁) x₁ :=
        contMDiffAt_wuOmega I (hf.smooth (x₁, t₁) hx₁_cyl) hD₁_pos.ne'
      have hprod_space : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ψBar_st y t₁ * wuOmega I α f y t₁) x₁ :=
        (hψBar_space.of_le (by simp)).mul hω_space
      have hprod_grad : mgradient I (fun y ↦ ψBar_st y t₁ * wuOmega I α f y t₁) x₁ = 0 :=
        mgradient_eq_zero_of_isLocalMax_of_not_mem_boundary hx₁_not_bdy
          (hprod_space.of_le (by simp)) h_lmax_space
      have hprod_lap :
          weightedLaplacian I φ (fun y ↦ ψBar_st y t₁ * wuOmega I α f y t₁) x₁ ≤ 0 := by
        let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        rw [weightedLaplacian_def, hprod_grad, inner_zero_right, sub_zero]
        exact laplaceBeltrami_nonpos_of_isLocalMax hprod_space h_lmax_space
      have hω_time_hd :=
        hasDerivAt_wuOmega I ((hf.smooth (x₁, t₁) hx₁_cyl).of_le (by simp)) hD₁_pos.ne'
      have h_lmax_time : IsLocalMaxOn (fun s ↦ ψBar_st x₁ s * wuOmega I α f x₁ s)
          (Set.Iic t₁) t₁ := by
        filter_upwards [inter_mem_nhdsWithin (Set.Iic t₁)
          (isOpen_Ioo.mem_nhds ⟨ht₁_gt, lt_add_one t₁⟩)] with s hs
        have hsS : (x₁, s) ∈ S := ⟨hx₁_mem.1, ⟨hs.2.1.le, hs.1.trans hx₁_mem.2.2⟩⟩
        have heq_s : ψBar_st x₁ s * wuOmega I α f x₁ s = G (x₁, s) := by
          dsimp only [G, ψBar_st, ψ, ρ, ωfn]; rw [hrho_eq]; ring
        have heq_t₁ : ψBar_st x₁ t₁ * wuOmega I α f x₁ t₁ = G (x₁, t₁) := by
          dsimp only [G]; rw [hψBar_eq]
        rw [heq_s, heq_t₁]
        exact hx₁_max hsS
      have hprod_dt : 0 ≤ deriv (fun s ↦ ψBar_st x₁ s * wuOmega I α f x₁ s) t₁ := by
        have hdiff := hψBar_time.hasDerivAt.mul hω_time_hd
        exact (h_lmax_time.hasDerivWithinAt_Iic_nonneg hdiff.hasDerivWithinAt).trans_eq
          hdiff.deriv.symm
      have hboch := cutoff_product_ineq_of_bakryEmeryRicci I hφ hRic_inf hf hx₁_cyl hD₁_pos.ne'
        (hψBar_space.of_le (by simp)) hψBar_time (hψBar_eq.symm ▸ hψ₁_pos)
      rw [hprod_grad, inner_zero_right, inner_zero_right, mul_zero, mul_zero,
        sub_zero, sub_zero, hψBar_eq] at hboch
      have hineq_eval : 2 * ψ₁ * (α - f x₁ t₁) * ω₁ ^ 2 ≤
          ((2 * (1 - α) + 2 * f x₁ t₁) / (α - f x₁ t₁) *
              inner ℝ (mgradient I (fun y ↦ f y t₁) x₁)
                (mgradient I (fun y ↦ ψBar_st y t₁) x₁)) * ω₁ +
            2 * (‖mgradient I (fun y ↦ ψBar_st y t₁) x₁‖ ^ 2 / ψ₁) * ω₁ -
            weightedLaplacian I φ (fun y ↦ ψBar_st y t₁) x₁ * ω₁ +
            deriv (fun s ↦ ψBar_st x₁ s) t₁ * ω₁ -
            2 * (a - K) * ψ₁ * ω₁ -
            2 * (a * f x₁ t₁ / (α - f x₁ t₁)) * ψ₁ * ω₁ := by
        change _ ≥ _ at hboch
        linarith only [hboch, hprod_lap, hprod_dt]
      have hgrad_ψBar_eq : mgradient I (fun y ↦ ψBar_st y t₁) x₁ =
          τ t₁ • mgradient I rhoBar x₁ := by
        dsimp only [ψBar_st]
        exact congrFun (mgradient_smul (I := I) (τ t₁) (f := rhoBar)) x₁
      have hgnψ : ‖mgradient I (fun y ↦ ψBar_st y t₁) x₁‖ ^ 4 ≤
          (4 * radialDerivConst / R) ^ 4 * ψ₁ ^ 3 := by
        rw [hgrad_ψBar_eq, norm_smul, Real.norm_of_nonneg hτ₁_nn, mul_pow]
        have hτ43 : τ t₁ ^ 4 ≤ τ t₁ ^ 3 := by
          have : τ t₁ ^ 4 = τ t₁ ^ 3 * τ t₁ := by ring
          rw [this]
          exact mul_le_of_le_one_right (pow_nonneg hτ₁_nn 3) hτ₁_le
        have h1 : τ t₁ ^ 4 * ‖mgradient I rhoBar x₁‖ ^ 4 ≤
            τ t₁ ^ 3 * ((4 * radialDerivConst / R) ^ 4 * rhoBar x₁ ^ 3) :=
          mul_le_mul hτ43 hrho_grad4 (pow_nonneg (norm_nonneg _) 4) (pow_nonneg hτ₁_nn 3)
        refine h1.trans_eq ?_
        have hψ₁_eq : ψ₁ = rhoBar x₁ * τ t₁ := by dsimp only [ψ₁, ψ, ρ]; rw [hrho_eq]
        rw [hψ₁_eq]
        ring
      have hLψ_eq : weightedLaplacian I φ (fun y ↦ ψBar_st y t₁) x₁ =
          τ t₁ * weightedLaplacian I φ rhoBar x₁ := by
        let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        exact weightedLaplacian_smul_of_contMDiffAt I φ (τ t₁) (hrho_sm.of_le (by simp))
      have hLψ_bd : 0 ≤ -weightedLaplacian I φ (fun y ↦ ψBar_st y t₁) x₁ →
          -weightedLaplacian I φ (fun y ↦ ψBar_st y t₁) x₁ ≤ 0 ∨
            (-weightedLaplacian I φ (fun y ↦ ψBar_st y t₁) x₁) ^ 2 ≤
              (2 * (8 * radialDerivConst * (m - 1) + 16 * radialSecondDerivConst) ^ 2 / R ^ 4 +
                2 * (4 * radialDerivConst) ^ 2 * ((m - 1) * K) / R ^ 2) * ψ₁ := by
        intro hneg
        right
        rw [hLψ_eq] at hneg ⊢
        have hneg_rho : 0 ≤ -weightedLaplacian I φ rhoBar x₁ := by
          have : τ t₁ * (-weightedLaplacian I φ rhoBar x₁) =
              -(τ t₁ * weightedLaplacian I φ rhoBar x₁) := by ring
          rw [← this] at hneg
          exact nonneg_of_mul_nonneg_right hneg hτ₁_pos
        have h2 := hrho_lap hneg_rho
        rw [show -(τ t₁ * weightedLaplacian I φ rhoBar x₁) =
          τ t₁ * (-weightedLaplacian I φ rhoBar x₁) by ring, mul_pow]
        have hτ21 : τ t₁ ^ 2 ≤ τ t₁ := by rw [sq]; exact mul_le_of_le_one_right hτ₁_nn hτ₁_le
        have h3 := mul_le_mul hτ21 h2 (sq_nonneg _) hτ₁_nn
        refine h3.trans_eq ?_
        have hψ₁_eq : ψ₁ = rhoBar x₁ * τ t₁ := by dsimp only [ψ₁, ψ, ρ]; rw [hrho_eq]
        rw [hψ₁_eq]; ring
      have hdtψ_bd : deriv (fun s ↦ ψBar_st x₁ s) t₁ ^ 2 ≤
          (4 * temporalDerivConst / T) ^ 2 * ψ₁ := by
        have heq : deriv (fun s ↦ ψBar_st x₁ s) t₁ = rhoBar x₁ * deriv τ t₁ := by
          have hd := (hτ_diff.hasDerivAt.mul_const (rhoBar x₁)).deriv
          change deriv (fun s ↦ τ s * rhoBar x₁) t₁ = _ at hd
          linarith [hd]
        rw [heq, mul_pow, show deriv τ t₁ ^ 2 = |deriv τ t₁| ^ 2 by rw [sq_abs]]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (temporalCutoff_deriv_bound (t₀ := t₀) hT t₁) 2
        have hτpow : (τ t₁ ^ (1 / 2 : ℝ)) ^ 2 = τ t₁ := by
          rw [← Real.rpow_natCast (τ t₁ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ₁_nn]
          norm_num
        rw [mul_pow, hτpow, div_pow] at h1
        have hρ_eq' : rhoBar x₁ = ρ x₁ := hrho_eq
        have hρ21 : rhoBar x₁ ^ 2 ≤ rhoBar x₁ := by
          rw [hρ_eq', sq]; exact mul_le_of_le_one_right hρ₁_nn hρ₁_le
        have h2 := mul_le_mul hρ21 h1 (sq_nonneg _) (hρ_eq' ▸ hρ₁_nn)
        refine h2.trans_eq ?_
        have hψ₁_eq : ψ₁ = rhoBar x₁ * τ t₁ := by dsimp only [ψ₁, ψ, ρ]; rw [hrho_eq]
        rw [hψ₁_eq, div_pow]; ring
      have hmain_pow := main_pointwise_algebra hα hδ hm1 hK hR hT hψ₁_pos hψ₁_le hω₁_pos.le hD₁
        (wuOmega_apply I α f x₁ t₁).symm (norm_nonneg _)
        (abs_real_inner_le_norm _ _) hgnψ hLψ_bd hdtψ_bd hineq_eval
      have hωxt_pow : (‖mgradient I (fun y ↦ f y t) x‖ / (α - f x t)) ^ 4 ≤ ψ₁ * ω₁ ^ 2 := by
        have hωxt_sq : ωfn (x, t) ^ 2 ≤ ψ₁ * ω₁ ^ 2 := by
          have hG_le : G (x, t) ≤ G (x₁, t₁) := hx₁_max hxt_S
          have hG_nn : 0 ≤ G (x, t) := by
            dsimp only [G]; rw [hψ_xt, one_mul]; exact wuOmega_nonneg I α f x t
          have hsq := pow_le_pow_left₀ hG_nn hG_le 2
          dsimp only [G] at hsq
          rw [hψ_xt, one_mul, mul_pow] at hsq
          have hψ21 : ψ₁ ^ 2 ≤ ψ₁ := by rw [sq]; exact mul_le_of_le_one_right hψ₁_nn hψ₁_le
          exact hsq.trans (mul_le_mul_of_nonneg_right hψ21 (sq_nonneg ω₁))
        have heq_xt : (‖mgradient I (fun y ↦ f y t) x‖ / (α - f x t)) ^ 4 = ωfn (x, t) ^ 2 := by
          change _ = wuOmega I α f x t ^ 2
          rw [wuOmega_apply, div_pow,
            show ‖mgradient I (fun y ↦ f y t) x‖ ^ 4 =
              (‖mgradient I (fun y ↦ f y t) x‖ ^ 2) ^ 2 by ring,
            show (α - f x t) ^ 4 = ((α - f x t) ^ 2) ^ 2 by ring, ← div_pow]
        exact heq_xt ▸ hωxt_sq
      exact fourth_root_of_sum_pow_four (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (hωxt_pow.trans hmain_pow)

/-- **Logarithmic gradient estimate (Eq. (3.16), label: `conclus1.`, `main.tex:689-696`)**,
valid for all `a : ℝ` (including `a = 0`). -/
theorem theorem_main_log_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a : ℝ} {x₀ : M} {t₀ R T m K α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {f : M → ℝ → ℝ} (hf : IsLogDiffusionSol I φ a x₀ t₀ R T f)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ f y p.2) p.1‖ / (α - f p.1 p.2) ≤
        wuMainCTilde / R * wuBeta α δ + wuMainCADM α δ m / R +
          wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
          wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ) :=
  theorem_main_log_on_ball hφ hR hT hα hδ hm_ric.finrank_le
    hm_ric.mgradient_eq_zero_of_eq hm_ric.K_nonneg (fun y _ v ↦ hm_ric.ricci_ge y v) hf hbound

/-- **Theorem 1.2 (Eq. (1.8), label: `main`, label: `theor2`, `main.tex:224-243`, repaired
under the shift-adjusted bound)** of Jia-Yong Wu (`arXiv:1003.2670v1`): for any complete
boundaryless Riemannian manifold `(M, g)` with `C²` weight `φ` satisfying `Ric_φ^{m - n} ≥ -K g`
(`K ≥ 0`, `m ≥ n`) and any positive smooth solution `u` to `u_t = Δ_φ u - a u log u - b u`
(`a ≠ 0`) on `Q_{R,T}` satisfying `α - b / a - log u ≥ δ > 0` (`α ≥ 0`), `u` satisfies Eq. (1.8)
on `Q_{R/2, T/2}`. -/
theorem theorem_main_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a b : ℝ} (ha : a ≠ 0) {x₀ : M} {t₀ R T m K α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - b / a - Real.log (u p.1 p.2)) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuMainCTilde / R * wuBeta α δ + wuMainCADM α δ m / R +
            wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
            wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) *
          (α - b / a - Real.log (u p.1 p.2)) := by
  let f : M → ℝ → ℝ := fun x t ↦ Real.log (u x t) + b / a
  have hf : IsLogDiffusionSol I φ a x₀ t₀ R T f := isLogDiffusionSol_shift I φ ha hu
  have hbound_f : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2 := fun p hp ↦ by
    dsimp only [f]; linarith [hbound p hp]
  have hlog := theorem_main_log_repaired hφ hR hT hα hδ hm_ric hf hbound_f
  intro ⟨x, t⟩ hxt
  have hxt_cyl : (x, t) ∈ parabolicCylinder x₀ t₀ R T := parabolicCylinder_half_subset hR hT hxt
  have hu_pos : 0 < u x t := hu.pos (x, t) hxt_cyl
  have hD_pos : 0 < α - b / a - Real.log (u x t) :=
    lt_of_lt_of_le hδ (hbound (x, t) hxt_cyl)
  have hu_sp : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y t) x :=
    (contMDiffAt_slice_space (hu.smooth (x, t) hxt_cyl)).mdifferentiableAt (by simp)
  have hlog_sm : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.log (u y t)) x :=
    (Real.contDiffAt_log.mpr hu_pos.ne').contMDiffAt.comp x
      ((contMDiffAt_slice_space (hu.smooth (x, t) hxt_cyl)).of_le (by simp))
  have hgrad_eq : mgradient I (fun y ↦ f y t) x = (u x t)⁻¹ • mgradient I (fun y ↦ u y t) x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hadd := mgradient_add_of_mdifferentiableAt I (hlog_sm.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const (c := b / a))
    rw [mgradient_const, Pi.zero_apply, add_zero] at hadd
    dsimp only [f]
    rw [hadd, mgradient_log hu_sp]
  have hnorm_eq : ‖mgradient I (fun y ↦ f y t) x‖ =
      ‖mgradient I (fun y ↦ u y t) x‖ / u x t := by
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_eq_div]
  have hpt := hlog (x, t) hxt
  rw [hnorm_eq, show α - f x t = α - b / a - Real.log (u x t) by dsimp only [f]; ring] at hpt
  exact (div_le_iff₀ hD_pos).mp hpt

/-- **Theorem 1.2 (Eq. (1.8), label: `main`, label: `theor2`, `main.tex:224-243`) when
`b / a ≤ 0`**: in the parameter regime `b / a ≤ 0`, the original preprint hypothesis `δ ≤ α - log u`
implies `δ ≤ α - b / a - log u` and yields Eq. (1.8). -/
theorem theorem_main_repaired_of_div_nonpos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a b : ℝ} (ha : a ≠ 0) (hba : b / a ≤ 0) {x₀ : M} {t₀ R T m K α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hm_ric : BakryEmeryRicciLowerBound I φ m K)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - Real.log (u p.1 p.2)) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuMainCTilde / R * wuBeta α δ + wuMainCADM α δ m / R +
            wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
            wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) *
          (α - b / a - Real.log (u p.1 p.2)) :=
  theorem_main_repaired hφ ha hR hT hα hδ hm_ric hu fun p hp ↦ by linarith [hbound p hp, hba]

/-- **Theorem C (Eq. (1.7), label: `theor`, `main.tex:167-184`, Wu 2008) / Remark 1.3(iii),
repaired under `δ ≤ α - b/a - log u`**: when `φ ≡ c₀` is constant and `Ric ≥ -K`, Theorem 1.2
specializes with `m = dim M` to the unweighted estimate Eq. (1.7). -/
theorem theorem_C_wu2008_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (c₀ : ℝ) {a b : ℝ} (ha : a ≠ 0) {x₀ : M} {t₀ R T K α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 ≤ K) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I (fun _ ↦ c₀) a b x₀ t₀ R T u)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - b / a - Real.log (u p.1 p.2)) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuMainCTilde / R * wuBeta α δ +
            wuMainCADM α δ (Module.finrank ℝ E : ℝ) / R +
            wuMainCDelta δ / Real.sqrt T + wuMainCDelta δ * Real.sqrt (|a| + K) +
            wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) *
          (α - b / a - Real.log (u p.1 p.2)) := by
  have hm_ric : BakryEmeryRicciLowerBound I (fun _ ↦ c₀) (Module.finrank ℝ E : ℝ) K :=
    { finrank_le := le_rfl
      mgradient_eq_zero_of_eq := fun _ x ↦ congrFun (mgradient_const (I := I) c₀) x
      K_nonneg := hK
      ricci_ge := fun x v ↦ by
        rw [sub_self, bakryEmeryRicciDim_apply, bakryEmeryRicci_const, inv_zero, zero_mul, sub_zero]
        exact hRic x v }
  exact theorem_main_repaired (contMDiff_const (c := c₀)) ha hR hT hα hδ hm_ric hu hbound

/-- **Remark 1.3(ii) (`main.tex:255-258`), repaired (`∞`-Bakry–Émery Ricci curvature bound with
bounded `‖∇φ‖`)**: under `Ric_∞(L) ≥ -K` and `∀ x ∈ B(x₀, R), ‖∇φ(x)‖ ≤ B`, choosing synthetic
dimension `m = dim M + 1` gives `Ric_φ^1 ≥ -(K + B²) g` on `B(x₀, R)`, yielding the gradient
estimate with dimensional constant `wuMainCADM α δ (dim M + 1)` and curvature constant
`K + B²`. -/
theorem theorem_main_infty_bakryEmery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {a b : ℝ} (ha : a ≠ 0) {x₀ : M} {t₀ R T K B α δ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 ≤ K) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hRic : ∀ x ∈ Metric.ball x₀ R, ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicci I φ x v v)
    (hgradφ : ∀ x ∈ Metric.ball x₀ R, ‖mgradient I φ x‖ ≤ B)
    {u : M → ℝ → ℝ} (hu : IsNonlinearDiffusionSol I φ a b x₀ t₀ R T u)
    (hbound : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - b / a - Real.log (u p.1 p.2)) :
    ∀ p ∈ parabolicCylinder x₀ t₀ (R / 2) (T / 2),
      ‖mgradient I (fun y ↦ u y p.2) p.1‖ / u p.1 p.2 ≤
        (wuMainCTilde / R * wuBeta α δ +
            wuMainCADM α δ ((Module.finrank ℝ E : ℝ) + 1) / R +
            wuMainCDelta δ / Real.sqrt T +
            wuMainCDelta δ * Real.sqrt (|a| + (K + B ^ 2)) +
            wuMainCDelta δ * Real.sqrt |a| * Real.sqrt (wuBeta α δ)) *
          (α - b / a - Real.log (u p.1 p.2)) := by
  let m : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have hm : (Module.finrank ℝ E : ℝ) ≤ m := by dsimp [m]; linarith
  have hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0 := fun h _ ↦ by
    dsimp [m] at h; linarith
  have hRic_m : ∀ x ∈ Metric.ball x₀ R, ∀ v : TangentSpace I x,
      -(K + B ^ 2) * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v := by
    intro x hx v
    rw [show m - (Module.finrank ℝ E : ℝ) = 1 by dsimp [m]; ring,
      bakryEmeryRicciDim_apply, inv_one, one_mul, ← inner_mgradient]
    have hcs : |inner ℝ (mgradient I φ x) v| ≤ B * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgradφ x hx) (norm_nonneg v))
    have hsq : inner ℝ (mgradient I φ x) v * inner ℝ (mgradient I φ x) v ≤ B ^ 2 * ‖v‖ ^ 2 := by
      rw [← sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (mul_pow B ‖v‖ 2)
    linarith [hRic x hx v]
  let f : M → ℝ → ℝ := fun x t ↦ Real.log (u x t) + b / a
  have hf : IsLogDiffusionSol I φ a x₀ t₀ R T f := isLogDiffusionSol_shift I φ ha hu
  have hbound_f : ∀ p ∈ parabolicCylinder x₀ t₀ R T, δ ≤ α - f p.1 p.2 := fun p hp ↦ by
    dsimp only [f]; linarith [hbound p hp]
  have hlog := theorem_main_log_on_ball hφ hR hT hα hδ hm hm_eq (by positivity) hRic_m hf hbound_f
  intro ⟨x, t⟩ hxt
  have hxt_cyl : (x, t) ∈ parabolicCylinder x₀ t₀ R T := parabolicCylinder_half_subset hR hT hxt
  have hu_pos : 0 < u x t := hu.pos (x, t) hxt_cyl
  have hD_pos : 0 < α - b / a - Real.log (u x t) :=
    lt_of_lt_of_le hδ (hbound (x, t) hxt_cyl)
  have hu_sp : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y t) x :=
    (contMDiffAt_slice_space (hu.smooth (x, t) hxt_cyl)).mdifferentiableAt (by simp)
  have hlog_sm : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.log (u y t)) x :=
    (Real.contDiffAt_log.mpr hu_pos.ne').contMDiffAt.comp x
      ((contMDiffAt_slice_space (hu.smooth (x, t) hxt_cyl)).of_le (by simp))
  have hgrad_eq : mgradient I (fun y ↦ f y t) x = (u x t)⁻¹ • mgradient I (fun y ↦ u y t) x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hadd := mgradient_add_of_mdifferentiableAt I (hlog_sm.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const (c := b / a))
    rw [mgradient_const, Pi.zero_apply, add_zero] at hadd
    dsimp only [f]
    rw [hadd, mgradient_log hu_sp]
  have hnorm_eq : ‖mgradient I (fun y ↦ f y t) x‖ =
      ‖mgradient I (fun y ↦ u y t) x‖ / u x t := by
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_eq_div]
  have hpt := hlog (x, t) hxt
  rw [hnorm_eq, show α - f x t = α - b / a - Real.log (u x t) by dsimp only [f]; ring] at hpt
  exact (div_le_iff₀ hD_pos).mp hpt

end MainTheorems

end Papers.arxiv_1003_2670

end
