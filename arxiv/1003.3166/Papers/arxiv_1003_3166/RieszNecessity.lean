module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "On the necessity of the
   assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities",
   arXiv:1003.3166 (v1), https://arxiv.org/abs/1003.3166. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_3166.Supermodularity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Necessity of Supermodularity and Kernel Monotonicity for the Riesz Inequality

This module formalizes Propositions 3.2 and 3.3 and Remark 2 of Hichem Hajaiej's paper
`arXiv:1003.3166v1` under standard Lean axioms, establishing both necessary conditions for the
two-function generalized Riesz rearrangement inequality on `EuclideanSpace ℝ (Fin n)`:

1. **Supermodularity of the integrand (`prop_3_2`, `remark_2`)**: If the Riesz inequality holds
   for all bounded compactly supported nonnegative measurable functions with a nontrivial, locally
   integrable, nonincreasing radial kernel `j` satisfying `r ^ (n - 1) * j r → 0` as `r → ∞` (in
   particular for the indicator of a centered ball), then the axis-vanishing integrand `Ψ` must be
   supermodular on the nonnegative quadrant. Measurability of `Ψ` is omitted because the
   test-function proofs evaluate `Ψ` only on finite-measure step functions.
2. **Radial nonincreasing monotonicity of the kernel (`prop_3_3`)**: Conversely, if the Riesz
   inequality holds for a nontrivial, supermodular, axis-vanishing integrand `Ψ` and a continuous
   kernel `h`, then `h` is radial and radially nonincreasing away from the origin.

## Main declarations

* `prop_3_2`: necessity of bivariate supermodularity for generalized Riesz rearrangement
  inequalities with decaying, locally integrable, nonincreasing radial kernels.
* `remark_2`: specialization to centered ball indicator kernels.
* `prop_3_3`: necessity of radial nonincreasing kernel structure for continuous kernels.

## Source correspondence

* Proposition 3.2 (`main.tex:325-358`): `prop_3_2`.
* Remark 2 (`main.tex:443-446`): `remark_2`.
* Proposition 3.3 (`main.tex:447-459`): `prop_3_3`.

## Formalization notes

* `prop_3_2` adds the standard local integrability hypothesis `x ↦ j ‖x‖ ∈ L¹_loc(ℝⁿ)` near the
  origin (`hj_loc`), which is required for the integral `H(x) = ∫_{B_ε(0)} j(|x - y|) dy` and the
  Riesz integrals to be finite (see `README.md`, `## Formalization Notes`, and
  `prop_3_2_counterexample_without_local_integrability`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1003_3166

/-! ### Dimension and Kernel Preliminaries -/

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩⟩

private lemma tendsto_zero_of_pow_mul_tendsto_zero {n : ℕ} {j : ℝ → ℝ}
    (hj_lim : Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) atTop (𝓝 0)) :
    Tendsto j atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hj_lim.norm)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hpow : 1 ≤ r ^ (n - 1) := one_le_pow₀ hr
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
  exact le_mul_of_one_le_left (abs_nonneg _) hpow

private lemma nonneg_of_antitoneOn_tendsto_zero {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_zero : Tendsto j atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : 0 ≤ j r := by
  by_contra hlt
  push Not at hlt
  have hle : 0 ≤ j r := by
    refine le_of_tendsto hj_zero ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hj_anti hr (hr.trans_le hs) hs
  exact hlt.not_ge hle

private lemma exists_measurable_radial_profile {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r) :
    ∃ j' : ℝ → ℝ, Measurable j' ∧ (∀ r : ℝ, 0 ≤ j' r) ∧ (∀ {r : ℝ}, 0 < r → j' r = j r) := by
  let j_exp : ℝ → ℝ := fun t ↦ j (Real.exp t)
  have hj_exp_anti : Antitone j_exp := fun s t hst ↦
    hj_anti (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.2 hst)
  have hj_exp_meas : Measurable j_exp := hj_exp_anti.measurable
  refine ⟨fun r ↦ if 0 < r then j_exp (Real.log r) else 0, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Ioi (hj_exp_meas.comp Real.measurable_log) measurable_const
  · intro r
    dsimp only
    split_ifs with hr
    · exact hj_nn _ (Real.exp_pos _)
    · exact le_rfl
  · intro r hr
    simp [j_exp, hr, Real.exp_log hr]

private lemma ae_ne_prod_volume {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      p.1 ≠ p.2 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  let diag : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag_null : (volume.prod volume) diag = 0 := by
    refine Measure.measure_prod_null_of_ae_null hdiag_meas ?_
    refine Eventually.of_forall fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' diag = ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
      ext y
      simp [diag, eq_comm]
    dsimp only
    rw [hpre, measure_singleton]
    rfl
  have hmem : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      p ∉ diag := compl_mem_ae_iff.2 hdiag_null
  exact hmem

private lemma measurePreserving_subLeft {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ z - y) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) z).comp
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  simpa only [Function.comp_def, LinearIsometryEquiv.coe_neg, Pi.neg_apply, ← sub_eq_add_neg]
    using h

private lemma integrableOn_ball_comp_norm {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    {j' : ℝ → ℝ} (hj'_meas : Measurable j') (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    (M : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j' ‖x‖) (ball 0 M) volume := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ j' ‖x‖) =ᵐ[volume]
      (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) := by
    have h0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 :=
      compl_mem_ae_iff.2 (measure_singleton 0)
    exact h0.mono fun x hx ↦ hj'_eq (norm_pos_iff.2 hx)
  have hj'_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j' ‖x‖) (ball 0 1) volume :=
    hj_loc.congr_fun_ae (ae_restrict_of_ae hae.symm)
  rcases le_or_gt M 1 with hM | hM
  · exact hj'_loc.mono_set (ball_subset_ball hM)
  · have hsplit : ball (0 : EuclideanSpace ℝ (Fin n)) M =
        ball 0 1 ∪ (ball 0 M \ ball 0 1) :=
      (union_sdiff_cancel (ball_subset_ball hM.le)).symm
    rw [hsplit]
    refine hj'_loc.union ?_
    have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) M \ ball 0 1) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ j 1)
        (ball 0 M \ ball 0 1) volume := integrableOn_const hfin.ne
    refine hconst.mono' (hj'_meas.comp measurable_norm).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    have hx1 : 1 ≤ ‖x‖ := by
      have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hx.2
      rwa [mem_ball_zero_iff, not_lt] at hnot
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    rw [hj'_eq hxpos, Real.norm_of_nonneg (hj_nn _ hxpos)]
    exact hj_anti zero_lt_one hxpos hx1

private lemma preimage_subLeft_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' ball 0 R = ball x R := by
  ext y
  simp [mem_ball, dist_comm, dist_eq_norm]

private lemma integrableOn_ball_subLeft {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    {j' : ℝ → ℝ} (hj'_meas : Measurable j') (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ j' ‖x - y‖) (ball x R) volume := by
  have hball_int := integrableOn_ball_comp_norm hn hj_anti hj_nn hj_loc hj'_meas hj'_eq R
  rw [← preimage_subLeft_ball x R]
  exact ((measurePreserving_subLeft x).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft x).measurableEmbedding).2 hball_int

private lemma integrableOn_sub_norm_prod {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    {j' : ℝ → ℝ} (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    {s₁ s₂ : Set (EuclideanSpace ℝ (Fin n))} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    {M₁ M₂ : ℝ}
    (hs₁_sub : s₁ ⊆ ball 0 M₁) (hs₂_sub : s₂ ⊆ ball 0 M₂) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ j ‖p.1 - p.2‖)
      (s₁ ×ˢ s₂) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hae_prod : (fun p : E × E ↦ j' ‖p.1 - p.2‖) =ᵐ[volume.prod volume]
      (fun p : E × E ↦ j ‖p.1 - p.2‖) :=
    (ae_ne_prod_volume hn).mono fun p hp ↦ hj'_eq (norm_sub_pos_iff.2 hp)
  suffices h : IntegrableOn (fun p : E × E ↦ j' ‖p.1 - p.2‖) (s₁ ×ˢ s₂) (volume.prod volume) by
    exact h.congr_fun_ae (ae_restrict_of_ae hae_prod)
  rw [IntegrableOn, ← Measure.prod_restrict]
  let μ₁ : Measure E := volume.restrict s₁
  let μ₂ : Measure E := volume.restrict s₂
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    dsimp [μ₁]; rw [Measure.restrict_apply_univ]
    exact (measure_mono hs₁_sub).trans_lt measure_ball_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
    dsimp [μ₂]; rw [Measure.restrict_apply_univ]
    exact (measure_mono hs₂_sub).trans_lt measure_ball_lt_top⟩
  have hF_meas : AEStronglyMeasurable (fun p : E × E ↦ j' ‖p.1 - p.2‖) (μ₁.prod μ₂) :=
    (hj'_meas.comp (continuous_fst.sub continuous_snd).norm.measurable).aestronglyMeasurable
  rw [integrable_prod_iff hF_meas]
  constructor
  · refine (ae_restrict_mem hs₁).mono fun x hx ↦ ?_
    have hball_x := integrableOn_ball_subLeft hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x (M₁ + M₂)
    refine hball_x.mono_set fun y hy ↦ ?_
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact (norm_sub_le x y).trans_lt
      (add_lt_add (mem_ball_zero_iff.1 (hs₁_sub hx)) (mem_ball_zero_iff.1 (hs₂_sub hy)))
  · let C : ℝ := ∫ z in ball (0 : E) (M₁ + M₂), j' ‖z‖
    have hC_int : Integrable (fun _ : E ↦ C) μ₁ := integrable_const C
    refine hC_int.mono' (hF_meas.norm.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem hs₁] with x hx
    have hx_pos : ∀ y, ‖j' ‖x - y‖‖ = j' ‖x - y‖ := fun y ↦ Real.norm_of_nonneg (hj'_nn _)
    simp_rw [hx_pos]
    have hx_nn : 0 ≤ ∫ y in s₂, j' ‖x - y‖ :=
      setIntegral_nonneg hs₂ fun y _ ↦ hj'_nn _
    rw [Real.norm_of_nonneg hx_nn]
    have hball_x := integrableOn_ball_subLeft hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x (M₁ + M₂)
    have hs₂_x : s₂ ⊆ ball x (M₁ + M₂) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact (norm_sub_le x y).trans_lt
        (add_lt_add (mem_ball_zero_iff.1 (hs₁_sub hx)) (mem_ball_zero_iff.1 (hs₂_sub hy)))
    calc ∫ y in s₂, j' ‖x - y‖
        ≤ ∫ y in ball x (M₁ + M₂), j' ‖x - y‖ :=
          setIntegral_mono_set hball_x (ae_of_all _ fun y ↦ hj'_nn _) (Eventually.of_forall hs₂_x)
      _ = ∫ z in ball (0 : E) (M₁ + M₂), j' ‖z‖ := by
          rw [← preimage_subLeft_ball x (M₁ + M₂)]
          exact (measurePreserving_subLeft x).setIntegral_preimage_emb
            (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ j' ‖z‖) (ball 0 (M₁ + M₂))

private lemma integrableOn_sub_norm_ball {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    {j' : ℝ → ℝ} (hj'_meas : Measurable j')
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ j ‖x - y‖) (ball 0 ε) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  have hae : (fun y : E ↦ j' ‖x - y‖) =ᵐ[volume] (fun y : E ↦ j ‖x - y‖) := by
    have hx0 : ∀ᵐ y : E ∂volume, y ≠ x := compl_mem_ae_iff.2 (measure_singleton x)
    exact hx0.mono fun y hy ↦ hj'_eq (norm_sub_pos_iff.2 (Ne.symm hy))
  have hball_x := integrableOn_ball_subLeft hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x (‖x‖ + ε)
  have hball_s := hball_x.mono_set fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact (norm_sub_le x y).trans_lt (add_lt_add_of_le_of_lt le_rfl (mem_ball_zero_iff.1 hy))
  exact hball_s.congr_fun_ae (ae_restrict_of_ae hae)

private lemma indicator_prod_setIntegral {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n),
      (A.indicator (fun _ ↦ (1 : ℝ)) x * B.indicator (fun _ ↦ (1 : ℝ)) y) * F (x, y)) =
      ∫ x in A, ∫ y in B, F (x, y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 : ∀ x : E,
      (∫ y : E, (A.indicator (fun _ ↦ (1 : ℝ)) x * B.indicator (fun _ ↦ (1 : ℝ)) y) * F (x, y)) =
        A.indicator (fun x' ↦ ∫ y in B, F (x', y)) x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, one_mul]
      have hfun : (fun y : E ↦ B.indicator (fun _ ↦ (1 : ℝ)) y * F (x, y)) =
          B.indicator (fun y ↦ F (x, y)) := by
        ext y
        by_cases hy : y ∈ B <;> simp [hy]
      rw [hfun, integral_indicator hB]
    · simp [hx]
  calc (∫ x : E, ∫ y : E,
        (A.indicator (fun _ ↦ (1 : ℝ)) x * B.indicator (fun _ ↦ (1 : ℝ)) y) * F (x, y))
      = ∫ x : E, A.indicator (fun x' ↦ ∫ y in B, F (x', y)) x :=
          integral_congr_ae (.of_forall h1)
    _ = ∫ x in A, ∫ y in B, F (x, y) := integral_indicator hA

private lemma pow_sub_pow_le_mul {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hb : 0 ≤ b := ha.trans hab
    have hid : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by ring
    rw [hid]
    have h1 : a * (b ^ k - a ^ k) ≤ b * ((k : ℝ) * (b - a) * b ^ (k - 1)) :=
      mul_le_mul hab ih (sub_nonneg.2 (pow_le_pow_left₀ ha hab k)) (by positivity)
    have hk_pow : b * ((k : ℝ) * (b - a) * b ^ (k - 1)) = (k : ℝ) * (b - a) * b ^ k := by
      rcases k with _ | k'
      · exact absurd hk (Nat.not_lt_zero 0)
      · simp [pow_succ']
        ring
    rw [hk_pow] at h1
    calc (b - a) * b ^ k + a * (b ^ k - a ^ k)
        ≤ (b - a) * b ^ k + (k : ℝ) * (b - a) * b ^ k := add_le_add_right h1 _
      _ = ((k + 1 : ℕ) : ℝ) * (b - a) * b ^ ((k + 1) - 1) := by
          rw [show (k + 1) - 1 = k from Nat.add_sub_cancel k 1]
          push_cast
          ring

private lemma bivariate_step_decomp {E : Type*} {Ψ : ℝ → ℝ → ℝ} (hΨ_zero : VanishesOnAxes Ψ)
    {a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (x y : E) :
    Ψ (A₂.indicator (fun _ ↦ a) x + A₁.indicator (fun _ ↦ a') x)
        (B₂.indicator (fun _ ↦ b) y + B₁.indicator (fun _ ↦ b') y) =
      (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) *
        (A₁.indicator (fun _ ↦ (1 : ℝ)) x * B₁.indicator (fun _ ↦ (1 : ℝ)) y) +
      (Ψ (a + a') b - Ψ a b) *
        (A₁.indicator (fun _ ↦ (1 : ℝ)) x * B₂.indicator (fun _ ↦ (1 : ℝ)) y) +
      (Ψ a (b + b') - Ψ a b) *
        (A₂.indicator (fun _ ↦ (1 : ℝ)) x * B₁.indicator (fun _ ↦ (1 : ℝ)) y) +
      Ψ a b * (A₂.indicator (fun _ ↦ (1 : ℝ)) x * B₂.indicator (fun _ ↦ (1 : ℝ)) y) := by
  by_cases hx₁ : x ∈ A₁
  · have hx₂ : x ∈ A₂ := hA hx₁
    by_cases hy₁ : y ∈ B₁
    · have hy₂ : y ∈ B₂ := hB hy₁
      simp [hx₁, hx₂, hy₁, hy₂]
      ring
    · by_cases hy₂ : y ∈ B₂
      · simp [hx₁, hx₂, hy₁, hy₂]
      · simp [hx₁, hx₂, hy₁, hy₂, hΨ_zero.1 (a + a') (add_nonneg ha ha')]
  · by_cases hx₂ : x ∈ A₂
    · by_cases hy₁ : y ∈ B₁
      · have hy₂ : y ∈ B₂ := hB hy₁
        simp [hx₁, hx₂, hy₁, hy₂]
      · by_cases hy₂ : y ∈ B₂
        · simp [hx₁, hx₂, hy₁, hy₂]
        · simp [hx₁, hx₂, hy₁, hy₂, hΨ_zero.1 a ha]
    · by_cases hy₁ : y ∈ B₁
      · have hy₂ : y ∈ B₂ := hB hy₁
        simp [hx₁, hx₂, hy₁, hy₂, hΨ_zero.2 (b + b') (add_nonneg hb hb')]
      · by_cases hy₂ : y ∈ B₂
        · simp [hx₁, hx₂, hy₁, hy₂, hΨ_zero.2 b hb]
        · simp [hx₁, hx₂, hy₁, hy₂, hΨ_zero.2 0 le_rfl]

/-! ### Supermodularity Necessity for Riesz-Type Integrals -/

private lemma prop_3_2_H_neg {n : ℕ} {j : ℝ → ℝ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖(-v) - y‖) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖v - y‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpre : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) ⁻¹' ball (0 : E) ε = ball (0 : E) ε := by
    ext y; simp
  have hmp := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
  have hemb := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toMeasurableEquiv.measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun y : E ↦ j ‖-v - y‖) (ball 0 ε)
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
  simp only [LinearIsometryEquiv.coe_neg]
  change j ‖-v - -u‖ = j ‖v - u‖
  rw [show -v - -u = -(v - u) by abel, norm_neg]

private lemma prop_3_2_H_nonneg {n : ℕ} {j' : ℝ → ℝ} {j : ℝ → ℝ}
    (hj'_nn : ∀ r : ℝ, 0 ≤ j' r) (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    (hn : 0 < n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  have hae_y : (fun y : E ↦ j' ‖x - y‖) =ᵐ[volume.restrict (ball 0 ε)]
      (fun y : E ↦ j ‖x - y‖) := by
    refine ae_restrict_of_ae ?_
    have hx0 : ∀ᵐ y : E ∂volume, y ≠ x := compl_mem_ae_iff.2 (measure_singleton x)
    exact hx0.mono fun y hy ↦ hj'_eq (norm_sub_pos_iff.2 (Ne.symm hy))
  have hH_eq : (∫ y in ball (0 : E) ε, j ‖x - y‖) = ∫ y in ball (0 : E) ε, j' ‖x - y‖ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [ae_imp_of_ae_restrict hae_y] with y hy hy_mem
    exact (hy hy_mem).symm
  rw [hH_eq]
  exact setIntegral_nonneg measurableSet_ball fun y _ ↦ hj'_nn _

private lemma prop_3_2_H_int_ball {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    {j' : ℝ → ℝ} (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r) (ε M : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖) (ball 0 M) volume := by
  have hprod := integrableOn_sub_norm_prod hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
    measurableSet_ball measurableSet_ball (M₁ := M) (M₂ := ε) Subset.rfl Subset.rfl
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  exact hprod.integral_prod_left

private lemma prop_3_2_shift_ball {n : ℕ} {j : ℝ → ℝ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) t, ∫ y in ball z ε, j ‖x - y‖) =
      ∫ x in ball z t, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E → ℝ := fun x ↦ ∫ y in ball (0 : E) ε, j ‖x - y‖
  have hinner : ∀ x : E, (∫ y in ball z ε, j ‖x - y‖) = H (x - z) := by
    intro x
    have hpre : (fun u : E ↦ u + z) ⁻¹' ball z ε = ball (0 : E) ε := by
      ext u; simp [mem_ball]
    have he := (measurePreserving_add_right (volume : Measure E) z).setIntegral_preimage_emb
      (MeasurableEquiv.addRight z).measurableEmbedding (fun y ↦ j ‖x - y‖) (ball z ε)
    rw [hpre] at he
    rw [← he]
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
    rw [show x - (u + z) = (x - z) - u by abel]
  simp_rw [hinner]
  have hpre_x : (fun w : E ↦ z - w) ⁻¹' ball (0 : E) t = ball z t := by
    ext w
    simp [mem_ball, dist_eq_norm, norm_sub_rev]
  have he := (measurePreserving_subLeft z).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft z).measurableEmbedding (fun x ↦ H (x - z)) (ball 0 t)
  rw [hpre_x] at he
  rw [← he]
  refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  rw [show (z - w) - z = -w by abel]
  exact prop_3_2_H_neg ε w

private lemma prop_3_2_I_eps_pos {n : ℕ} (hn : 0 < n) {j j' : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    {r₀ R₀ ε t₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    (hε_eq : ε = r₀ / 2) (ht₀_eq : t₀ = R₀ + 4 * ε)
    (hR₀_lt : ∀ r : ℝ, R₀ ≤ r → j r < j r₀) {z : EuclideanSpace ℝ (Fin n)} (hz_norm : ‖z‖ = t₀) :
    0 < (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ε,
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖) -
      ∫ x in ball z ε, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E → ℝ := fun x ↦ ∫ y in ball (0 : E) ε, j ‖x - y‖
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  have hε : 0 < ε := by rw [hε_eq]; exact half_pos hr₀_pos
  have hH_int_ball : ∀ M : ℝ, IntegrableOn H (ball (0 : E) M) volume :=
    prop_3_2_H_int_ball hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq ε
  have hH_int_ball_z : IntegrableOn H (ball z ε) volume :=
    (hH_int_ball (ε + t₀)).mono_set fun x hx ↦ by
      rw [mem_ball] at hx
      rw [mem_ball_zero_iff]
      calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
        _ ≤ dist x z + dist z 0 := dist_triangle x z 0
        _ < ε + t₀ := by rw [dist_zero_right, hz_norm]; linarith
  have hlow : ∀ x ∈ ball (0 : E) ε, volume.real (ball (0 : E) ε) * j r₀ ≤ H x := by
    intro x hx
    have hint_y := integrableOn_sub_norm_ball hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x ε
    have hae_le : ∀ᵐ y ∂(volume.restrict (ball (0 : E) ε)), j r₀ ≤ j ‖x - y‖ := by
      have hx0 : ∀ᵐ y : E ∂volume, y ≠ x := compl_mem_ae_iff.2 (measure_singleton x)
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hx0] with y hy hyne
      have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hyne)
      have hlt : ‖x - y‖ < r₀ := by
        rw [mem_ball_zero_iff] at hx hy
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < ε + ε := add_lt_add hx hy
          _ = r₀ := by rw [hε_eq]; ring
      exact hj_anti hpos hr₀_pos hlt.le
    calc volume.real (ball (0 : E) ε) * j r₀
        = ∫ _ in ball (0 : E) ε, j r₀ := by simp [smul_eq_mul]
      _ ≤ ∫ y in ball (0 : E) ε, j ‖x - y‖ :=
          setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne) hint_y hae_le
  have hlow_int : volume.real (ball (0 : E) ε) ^ 2 * j r₀ ≤ ∫ x in ball (0 : E) ε, H x := by
    calc volume.real (ball (0 : E) ε) ^ 2 * j r₀
        = ∫ _ in ball (0 : E) ε, (volume.real (ball (0 : E) ε) * j r₀) := by
          simp [smul_eq_mul]; ring
      _ ≤ ∫ x in ball (0 : E) ε, H x :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hH_int_ball ε) measurableSet_ball hlow
  have hhi : ∀ x ∈ ball z ε, H x ≤ volume.real (ball (0 : E) ε) * j (R₀ + 2 * ε) := by
    intro x hx
    have hint_y := integrableOn_sub_norm_ball hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x ε
    have hpos_R : 0 < R₀ + 2 * ε := by linarith [hr₀_pos.trans hr₀R₀]
    have hle_y : ∀ y ∈ ball (0 : E) ε, j ‖x - y‖ ≤ j (R₀ + 2 * ε) := by
      intro y hy
      rw [mem_ball] at hx
      rw [mem_ball_zero_iff] at hy
      have htri : t₀ ≤ ‖x - y‖ + dist x z + ‖y‖ := by
        have h1 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_add_le x (z - x); simpa [add_sub_cancel] using this
        have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          have := norm_add_le (x - y) y; simpa [sub_add_cancel] using this
        rw [hz_norm, norm_sub_rev z x] at h1
        rw [dist_eq_norm]
        linarith
      have hgt : R₀ + 2 * ε < ‖x - y‖ := by rw [ht₀_eq] at htri; linarith
      exact hj_anti hpos_R (hpos_R.trans hgt) hgt.le
    calc H x ≤ ∫ _ in ball (0 : E) ε, j (R₀ + 2 * ε) :=
          setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball hle_y
      _ = volume.real (ball (0 : E) ε) * j (R₀ + 2 * ε) := by simp [smul_eq_mul]
  have hhi_int : ∫ x in ball z ε, H x ≤ volume.real (ball (0 : E) ε) ^ 2 * j (R₀ + 2 * ε) := by
    calc ∫ x in ball z ε, H x
        ≤ ∫ _ in ball z ε, (volume.real (ball (0 : E) ε) * j (R₀ + 2 * ε)) :=
          setIntegral_mono_on hH_int_ball_z
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hhi
      _ = volume.real (ball (0 : E) ε) ^ 2 * j (R₀ + 2 * ε) := by
          simp [smul_eq_mul, Measure.addHaar_real_ball_center]; ring
  have hw_pos : 0 < volume.real (ball (0 : E) ε) := Metric.measureReal_ball_pos volume 0 hε
  have hj_lt : j (R₀ + 2 * ε) < j r₀ := hR₀_lt (R₀ + 2 * ε) (by linarith)
  have hstrict : volume.real (ball (0 : E) ε) ^ 2 * j (R₀ + 2 * ε) <
      volume.real (ball (0 : E) ε) ^ 2 * j r₀ :=
    mul_lt_mul_of_pos_left hj_lt (sq_pos_of_pos hw_pos)
  linarith

private lemma prop_3_2_bound_tendsto_zero {n : ℕ} {j : ℝ → ℝ}
    (hj_lim : Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) atTop (𝓝 0))
    (ε t₀ C : ℝ) :
    Tendsto (fun t : ℝ ↦ C * ((t + t₀) ^ (n - 1) * j (t - t₀ - ε))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ (t + t₀) / (t - t₀ - ε)) atTop (𝓝 1) := by
    have h_eq : ∀ᶠ t : ℝ in atTop,
        (t + t₀) / (t - t₀ - ε) = (1 + t₀ * t⁻¹) / (1 - (t₀ + ε) * t⁻¹) := by
      filter_upwards [eventually_gt_atTop (max 0 (t₀ + ε))] with t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
      field_simp [ht_pos.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun t : ℝ ↦ 1 + t₀ * t⁻¹) atTop (𝓝 (1 + t₀ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hden : Tendsto (fun t : ℝ ↦ 1 - (t₀ + ε) * t⁻¹) atTop (𝓝 (1 - (t₀ + ε) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    convert hnum.div hden (by norm_num) using 1
    simp
  have hpow : Tendsto (fun t : ℝ ↦ ((t + t₀) / (t - t₀ - ε)) ^ (n - 1)) atTop (𝓝 1) := by
    simpa using hdiv.pow (n - 1)
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀ - ε) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(t₀ + ε)) tendsto_id).congr
      fun t ↦ by dsimp; ring
  have htail : Tendsto (fun t : ℝ ↦ (t - t₀ - ε) ^ (n - 1) * j (t - t₀ - ε)) atTop (𝓝 0) :=
    hj_lim.comp hshift
  have hprod : Tendsto (fun t : ℝ ↦ ((t + t₀) / (t - t₀ - ε)) ^ (n - 1) *
      ((t - t₀ - ε) ^ (n - 1) * j (t - t₀ - ε))) atTop (𝓝 (1 * 0)) := hpow.mul htail
  rw [mul_zero] at hprod
  have hev : ∀ᶠ t : ℝ in atTop,
      C * ((t + t₀) ^ (n - 1) * j (t - t₀ - ε)) =
        C * (((t + t₀) / (t - t₀ - ε)) ^ (n - 1) *
          ((t - t₀ - ε) ^ (n - 1) * j (t - t₀ - ε))) := by
    filter_upwards [eventually_gt_atTop (t₀ + ε)] with t ht
    have hden_ne : t - t₀ - ε ≠ 0 := by linarith
    rw [div_pow]
    conv_rhs => rw [← mul_assoc _ _ (j _), div_mul_cancel₀ _ (pow_ne_zero _ hden_ne)]
  exact Tendsto.congr' (EventuallyEq.symm hev) (by simpa using tendsto_const_nhds.mul hprod)

private lemma prop_3_2_I_tendsto_zero {n : ℕ} (hn : 0 < n) {j j' : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_lim : Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) atTop (𝓝 0))
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀_pos : 0 < t₀) {z : EuclideanSpace ℝ (Fin n)} (hz_norm : ‖z‖ = t₀) :
    Tendsto (fun t : ℝ ↦
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) t,
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖) -
      ∫ x in ball z t, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E → ℝ := fun x ↦ ∫ y in ball (0 : E) ε, j ‖x - y‖
  let I : ℝ → ℝ := fun t ↦ (∫ x in ball (0 : E) t, H x) - ∫ x in ball z t, H x
  change Tendsto I atTop (𝓝 0)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  have hH_nonneg : ∀ x : E, 0 ≤ H x := prop_3_2_H_nonneg hj'_nn hj'_eq hn ε
  have hH_int_ball : ∀ M : ℝ, IntegrableOn H (ball (0 : E) M) volume :=
    prop_3_2_H_int_ball hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq ε
  have hH_int_ball_z : ∀ t : ℝ, IntegrableOn H (ball z t) volume := fun t ↦
    (hH_int_ball (t + t₀)).mono_set fun x hx ↦ by
      rw [mem_ball] at hx
      rw [mem_ball_zero_iff]
      calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
        _ ≤ dist x z + dist z 0 := dist_triangle x z 0
        _ < t + t₀ := by rw [dist_zero_right, hz_norm]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ω : ℝ := volume.real (ball (0 : E) 1)
  let wε : ℝ := volume.real (ball (0 : E) ε)
  let C : ℝ := (n : ℝ) * (2 * t₀) * ω * wε
  let bound : ℝ → ℝ := fun t ↦ C * ((t + t₀) ^ (n - 1) * j (t - t₀ - ε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (prop_3_2_bound_tendsto_zero hj_lim ε t₀ C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (t₀ + 2 * ε)] with t ht
  have ht_sub_pos : 0 < t - t₀ := by linarith
  have ht_ker_pos : 0 < t - t₀ - ε := by linarith
  let S : Set E := ball 0 (t + t₀) \ ball 0 (t - t₀)
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hS_int : IntegrableOn H S volume := (hH_int_ball (t + t₀)).mono_set sdiff_subset
  have hsub₁ : ball (0 : E) t \ ball z t ⊆ S := by
    intro x ⟨hx0, hxz⟩
    rw [mem_ball_zero_iff] at hx0
    rw [mem_ball, not_lt] at hxz
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun hx_inner ↦ ?_⟩
    rw [mem_ball_zero_iff] at hx_inner
    have htri : dist x z ≤ ‖x‖ + ‖z‖ := by simpa [dist_zero_right] using dist_triangle x 0 z
    rw [hz_norm] at htri
    linarith
  have hsub₂ : ball z t \ ball (0 : E) t ⊆ S := by
    intro x ⟨hxz, hx0⟩
    rw [mem_ball] at hxz
    rw [mem_ball_zero_iff, not_lt] at hx0
    refine ⟨?_, fun hx_inner ↦ ?_⟩
    · rw [mem_ball_zero_iff]
      have htri : ‖x‖ ≤ dist x z + ‖z‖ := by simpa [dist_zero_right] using dist_triangle x z 0
      rw [hz_norm] at htri
      linarith
    · rw [mem_ball_zero_iff] at hx_inner
      linarith
  have hsplit₀ : (∫ x in ball (0 : E) t, H x) =
      (∫ x in ball (0 : E) t ∩ ball z t, H x) + ∫ x in ball (0 : E) t \ ball z t, H x :=
    (integral_inter_add_sdiff measurableSet_ball (hH_int_ball t)).symm
  have hsplit_z : (∫ x in ball z t, H x) =
      (∫ x in ball (0 : E) t ∩ ball z t, H x) + ∫ x in ball z t \ ball (0 : E) t, H x := by
    rw [inter_comm]
    exact (integral_inter_add_sdiff measurableSet_ball (hH_int_ball_z t)).symm
  have hI_diff : I t =
      (∫ x in ball (0 : E) t \ ball z t, H x) - ∫ x in ball z t \ ball (0 : E) t, H x := by
    dsimp [I]; rw [hsplit₀, hsplit_z]; ring
  have hnonneg₁ : 0 ≤ ∫ x in ball (0 : E) t \ ball z t, H x :=
    setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ hH_nonneg x
  have hnonneg₂ : 0 ≤ ∫ x in ball z t \ ball (0 : E) t, H x :=
    setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ hH_nonneg x
  have hle₁ : (∫ x in ball (0 : E) t \ ball z t, H x) ≤ ∫ x in S, H x :=
    setIntegral_mono_set hS_int (ae_of_all _ hH_nonneg) (Eventually.of_forall hsub₁)
  have hle₂ : (∫ x in ball z t \ ball (0 : E) t, H x) ≤ ∫ x in S, H x :=
    setIntegral_mono_set hS_int (ae_of_all _ hH_nonneg) (Eventually.of_forall hsub₂)
  have hnorm_I : ‖I t‖ ≤ ∫ x in S, H x := by
    rw [Real.norm_eq_abs, hI_diff, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hH_S : ∀ x ∈ S, H x ≤ wε * j (t - t₀ - ε) := by
    intro x ⟨_, hx_in⟩
    rw [mem_ball_zero_iff, not_lt] at hx_in
    have hint_y := integrableOn_sub_norm_ball hn hj_anti hj_nn hj_loc hj'_meas hj'_eq x ε
    have hle_y : ∀ y ∈ ball (0 : E) ε, j ‖x - y‖ ≤ j (t - t₀ - ε) := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      have hlt : t - t₀ - ε < ‖x - y‖ := by
        have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          have := norm_add_le (x - y) y; simpa [sub_add_cancel] using this
        linarith
      exact hj_anti ht_ker_pos (ht_ker_pos.trans hlt) hlt.le
    calc H x ≤ ∫ _ in ball (0 : E) ε, j (t - t₀ - ε) :=
          setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball hle_y
      _ = wε * j (t - t₀ - ε) := by simp [wε, smul_eq_mul]
  have hS_fin : volume S ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hvol_S : volume.real S ≤ (n : ℝ) * (2 * t₀) * (t + t₀) ^ (n - 1) * ω := by
    have hsub_ball : ball (0 : E) (t - t₀) ⊆ ball (0 : E) (t + t₀) := ball_subset_ball (by linarith)
    rw [show S = ball (0 : E) (t + t₀) \ ball (0 : E) (t - t₀) from rfl,
      measureReal_sdiff hsub_ball measurableSet_ball measure_ball_lt_top.ne,
      volume.addHaar_real_ball_of_pos 0 (by linarith : 0 < t + t₀),
      volume.addHaar_real_ball_of_pos 0 ht_sub_pos,
      finrank_euclideanSpace_fin, ← sub_mul]
    have hpow := pow_sub_pow_le_mul hn ht_sub_pos.le (by linarith : t - t₀ ≤ t + t₀)
    rw [show (t + t₀) - (t - t₀) = 2 * t₀ by ring] at hpow
    exact mul_le_mul_of_nonneg_right hpow measureReal_nonneg
  calc ‖I t‖ ≤ ∫ x in S, H x := hnorm_I
    _ ≤ ∫ _ in S, wε * j (t - t₀ - ε) :=
        setIntegral_mono_on hS_int (integrableOn_const hS_fin) hS_meas hH_S
    _ = volume.real S * (wε * j (t - t₀ - ε)) := by simp [smul_eq_mul]
    _ ≤ ((n : ℝ) * (2 * t₀) * (t + t₀) ^ (n - 1) * ω) * (wε * j (t - t₀ - ε)) :=
        mul_le_mul_of_nonneg_right hvol_S (mul_nonneg measureReal_nonneg (hj_nn _ ht_ker_pos))
    _ = bound t := by dsimp [bound, C]; ring

private lemma prop_3_2_twoBall_eval {n : ℕ} (hn : 0 < n) {j j' : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    {Ψ : ℝ → ℝ → ℝ} (hΨ_zero : VanishesOnAxes Ψ)
    {ε ρ R a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hR : ε < R) (w : EuclideanSpace ℝ (Fin n))
    (hw : ball w ε ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ a) p.1 +
          (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ a') p.1)
        ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) p.2 +
          (ball w ε).indicator (fun _ ↦ b') p.2) * j ‖p.1 - p.2‖) (volume.prod volume) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n),
      Ψ ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ a) x +
          (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ a') x)
        ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y +
          (ball w ε).indicator (fun _ ↦ b') y) * j ‖x - y‖) =
      (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ∫ y in ball w ε, j ‖x - y‖) +
      (Ψ (a + a') b - Ψ a b) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ε,
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, j ‖x - y‖) +
      (Ψ a (b + b') - Ψ a b) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ∫ y in ball w ε, j ‖x - y‖) +
      Ψ a b *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, j ‖x - y‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  let c₁₁ : ℝ := Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b
  let c₁₂ : ℝ := Ψ (a + a') b - Ψ a b
  let c₂₁ : ℝ := Ψ a (b + b') - Ψ a b
  let c₂₂ : ℝ := Ψ a b
  let term : ℝ → Set E → Set E → E × E → ℝ := fun c s₁ s₂ p ↦
    c * ((s₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * s₂.indicator (fun _ ↦ (1 : ℝ)) p.2) *
      j ‖p.1 - p.2‖)
  have hterm_int : ∀ (c : ℝ) (s₁ s₂ : Set E) {M₁ M₂ : ℝ},
      MeasurableSet s₁ → MeasurableSet s₂ → s₁ ⊆ ball 0 M₁ → s₂ ⊆ ball 0 M₂ →
      Integrable (term c s₁ s₂) (volume.prod volume) := by
    intro c s₁ s₂ M₁ M₂ hs₁ hs₂ hs₁_sub hs₂_sub
    have hprod := integrableOn_sub_norm_prod hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
      hs₁ hs₂ hs₁_sub hs₂_sub
    rw [← integrable_indicator_iff (hs₁.prod hs₂)] at hprod
    have hint : Integrable (fun p : E × E ↦
        (s₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * s₂.indicator (fun _ ↦ (1 : ℝ)) p.2) *
          j ‖p.1 - p.2‖) (volume.prod volume) := by
      refine hprod.congr (.of_forall fun p ↦ ?_)
      by_cases hp₁ : p.1 ∈ s₁ <;> by_cases hp₂ : p.2 ∈ s₂ <;> simp [hp₁, hp₂]
    exact hint.const_mul c
  have ht₁ := hterm_int c₁₁ (ball 0 ε) (ball w ε) measurableSet_ball measurableSet_ball
    Subset.rfl hw
  have ht₂ := hterm_int c₁₂ (ball 0 ε) (ball 0 ρ) measurableSet_ball measurableSet_ball
    Subset.rfl Subset.rfl
  have ht₃ := hterm_int c₂₁ (ball 0 R) (ball w ε) measurableSet_ball measurableSet_ball
    Subset.rfl hw
  have ht₄ := hterm_int c₂₂ (ball 0 R) (ball 0 ρ) measurableSet_ball measurableSet_ball
    Subset.rfl Subset.rfl
  have hεR_sub : ball (0 : E) ε ⊆ ball (0 : E) R := ball_subset_ball hR.le
  have hdecomp : ∀ x y : E,
      Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x + (ball (0 : E) ε).indicator (fun _ ↦ a') x)
        ((ball (0 : E) ρ).indicator (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y) *
          j ‖x - y‖ =
      ((term c₁₁ (ball 0 ε) (ball w ε) (x, y) + term c₁₂ (ball 0 ε) (ball 0 ρ) (x, y)) +
        term c₂₁ (ball 0 R) (ball w ε) (x, y)) + term c₂₂ (ball 0 R) (ball 0 ρ) (x, y) := by
    intro x y
    have hst := bivariate_step_decomp hΨ_zero ha ha' hb hb' hεR_sub hw x y
    dsimp [term]
    rw [hst]
    ring
  have h12 : Integrable (fun p : E × E ↦
      term c₁₁ (ball 0 ε) (ball w ε) p + term c₁₂ (ball 0 ε) (ball 0 ρ) p)
      (volume.prod volume) := ht₁.add ht₂
  have h123 : Integrable (fun p : E × E ↦
      (term c₁₁ (ball 0 ε) (ball w ε) p + term c₁₂ (ball 0 ε) (ball 0 ρ) p) +
        term c₂₁ (ball 0 R) (ball w ε) p)
      (volume.prod volume) := h12.add ht₃
  have hsum : Integrable (fun p : E × E ↦
      ((term c₁₁ (ball 0 ε) (ball w ε) p + term c₁₂ (ball 0 ε) (ball 0 ρ) p) +
        term c₂₁ (ball 0 R) (ball w ε) p) + term c₂₂ (ball 0 R) (ball 0 ρ) p)
      (volume.prod volume) := h123.add ht₄
  have hterm_eval : ∀ (c : ℝ) (s₁ s₂ : Set E), MeasurableSet s₁ → MeasurableSet s₂ →
      (∫ x : E, ∫ y : E, term c s₁ s₂ (x, y)) = c * ∫ x in s₁, ∫ y in s₂, j ‖x - y‖ := by
    intro c s₁ s₂ hs₁ hs₂
    calc (∫ x : E, ∫ y : E, term c s₁ s₂ (x, y))
        = ∫ x : E, c * ∫ y : E,
            (s₁.indicator (fun _ ↦ (1 : ℝ)) x * s₂.indicator (fun _ ↦ (1 : ℝ)) y) *
              j ‖x - y‖ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            exact integral_const_mul c _
      _ = c * ∫ x : E, ∫ y : E,
            (s₁.indicator (fun _ ↦ (1 : ℝ)) x * s₂.indicator (fun _ ↦ (1 : ℝ)) y) *
              j ‖x - y‖ := integral_const_mul c _
      _ = c * ∫ x in s₁, ∫ y in s₂, j ‖x - y‖ := by
            rw [indicator_prod_setIntegral hs₁ hs₂ (fun p : E × E ↦ j ‖p.1 - p.2‖)]
  refine ⟨hsum.congr (.of_forall fun p ↦ (hdecomp p.1 p.2).symm), ?_⟩
  calc (∫ x : E, ∫ y : E,
        Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x + (ball (0 : E) ε).indicator (fun _ ↦ a') x)
          ((ball (0 : E) ρ).indicator (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y) *
            j ‖x - y‖)
      = ∫ x : E, ∫ y : E,
          ((term c₁₁ (ball 0 ε) (ball w ε) (x, y) + term c₁₂ (ball 0 ε) (ball 0 ρ) (x, y)) +
            term c₂₁ (ball 0 R) (ball w ε) (x, y)) + term c₂₂ (ball 0 R) (ball 0 ρ) (x, y) :=
        integral_congr_ae (.of_forall fun x ↦
          integral_congr_ae (.of_forall fun y ↦ hdecomp x y))
    _ = ∫ p : E × E,
          ((term c₁₁ (ball 0 ε) (ball w ε) p + term c₁₂ (ball 0 ε) (ball 0 ρ) p) +
            term c₂₁ (ball 0 R) (ball w ε) p) + term c₂₂ (ball 0 R) (ball 0 ρ) p
          ∂(volume.prod volume) := (integral_prod _ hsum).symm
    _ = (((∫ p : E × E, term c₁₁ (ball 0 ε) (ball w ε) p ∂(volume.prod volume)) +
          (∫ p : E × E, term c₁₂ (ball 0 ε) (ball 0 ρ) p ∂(volume.prod volume))) +
          (∫ p : E × E, term c₂₁ (ball 0 R) (ball w ε) p ∂(volume.prod volume))) +
          (∫ p : E × E, term c₂₂ (ball 0 R) (ball 0 ρ) p ∂(volume.prod volume)) := by
        rw [integral_add h123 ht₄, integral_add h12 ht₃, integral_add ht₁ ht₂]
    _ = (((∫ x : E, ∫ y : E, term c₁₁ (ball 0 ε) (ball w ε) (x, y)) +
          (∫ x : E, ∫ y : E, term c₁₂ (ball 0 ε) (ball 0 ρ) (x, y))) +
          (∫ x : E, ∫ y : E, term c₂₁ (ball 0 R) (ball w ε) (x, y))) +
          (∫ x : E, ∫ y : E, term c₂₂ (ball 0 R) (ball 0 ρ) (x, y)) := by
        rw [integral_prod _ ht₁, integral_prod _ ht₂,
          integral_prod _ ht₃, integral_prod _ ht₄]
    _ = c₁₁ * (∫ x in ball (0 : E) ε, ∫ y in ball w ε, j ‖x - y‖) +
        c₁₂ * (∫ x in ball (0 : E) ε, ∫ y in ball (0 : E) ρ, j ‖x - y‖) +
        c₂₁ * (∫ x in ball (0 : E) R, ∫ y in ball w ε, j ‖x - y‖) +
        c₂₂ * (∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ρ, j ‖x - y‖) := by
        rw [hterm_eval c₁₁ _ _ measurableSet_ball measurableSet_ball,
          hterm_eval c₁₂ _ _ measurableSet_ball measurableSet_ball,
          hterm_eval c₂₁ _ _ measurableSet_ball measurableSet_ball,
          hterm_eval c₂₂ _ _ measurableSet_ball measurableSet_ball]

private lemma prop_3_2_step_ineq {n : ℕ} (hn : 0 < n) {j j' : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Ioi 0)) (hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r)
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume)
    (hj'_meas : Measurable j') (hj'_nn : ∀ r : ℝ, 0 ≤ j' r)
    (hj'_eq : ∀ {r : ℝ}, 0 < r → j' r = j r)
    {Ψ : ℝ → ℝ → ℝ} (hΨ_zero : VanishesOnAxes Ψ)
    (hRiesz : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖)
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖)
    {z : EuclideanSpace ℝ (Fin n)} {ε ρ R a a' b b' : ℝ}
    (hρ : ‖z‖ + ε < ρ) (hR : ε < R)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    let H : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, j ‖x - y‖
    let I : ℝ → ℝ := fun t ↦
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) t, H x) - ∫ x in ball z t, H x
    0 ≤ (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) * I ε +
      (Ψ a (b + b') - Ψ a b) * I R := by
  intro H I
  let E := EuclideanSpace ℝ (Fin n)
  let f : E → ℝ := fun x ↦
    (ball (0 : E) R).indicator (fun _ ↦ a) x + (ball (0 : E) ε).indicator (fun _ ↦ a') x
  let g_z : E → ℝ := fun y ↦
    (ball (0 : E) ρ).indicator (fun _ ↦ b) y + (ball z ε).indicator (fun _ ↦ b') y
  let g_0 : E → ℝ := fun y ↦
    (ball (0 : E) ρ).indicator (fun _ ↦ b) y + (ball (0 : E) ε).indicator (fun _ ↦ b') y
  have hf_meas : Measurable f :=
    (measurable_const.indicator measurableSet_ball).add
      (measurable_const.indicator measurableSet_ball)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    add_nonneg (indicator_nonneg (fun _ _ ↦ ha) x) (indicator_nonneg (fun _ _ ↦ ha') x)
  have hf_bdd : BddAbove (Set.range f) := ⟨a + a', by
    rintro _ ⟨x, rfl⟩
    exact add_le_add (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ ha) x)
      (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ ha') x)⟩
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hxR : x ∉ ball (0 : E) R := fun h ↦ hnot (ball_subset_closedBall h)
    have hxε : x ∉ ball (0 : E) ε := fun h ↦ hxR (ball_subset_ball hR.le h)
    exact hx (by simp [f, hxR, hxε])
  have hg_meas : Measurable g_z :=
    (measurable_const.indicator measurableSet_ball).add
      (measurable_const.indicator measurableSet_ball)
  have hg_nn : ∀ y, 0 ≤ g_z y := fun y ↦
    add_nonneg (indicator_nonneg (fun _ _ ↦ hb) y) (indicator_nonneg (fun _ _ ↦ hb') y)
  have hg_bdd : BddAbove (Set.range g_z) := ⟨b + b', by
    rintro _ ⟨y, rfl⟩
    exact add_le_add (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb) y)
      (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb') y)⟩
  have hball_z_sub : ball z ε ⊆ ball (0 : E) ρ := fun y hy ↦ by
    rw [mem_ball] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ < ε + ‖z‖ := by rw [dist_zero_right]; linarith
      _ < ρ := by linarith
  have hball_0_sub : ball (0 : E) ε ⊆ ball (0 : E) ρ :=
    ball_subset_ball (by linarith [norm_nonneg z])
  have hg_supp : HasCompactSupport g_z := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ρ) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hyρ : y ∉ ball (0 : E) ρ := fun h ↦ hnot (ball_subset_closedBall h)
    have hyε : y ∉ ball z ε := fun h ↦ hyρ (hball_z_sub h)
    exact hy (by simp [g_z, hyρ, hyε])
  have hf_rearr : schwarzRearrReal f = f :=
    schwarzRearrReal_twoBall_eq ha ha' (by simpa using hR)
  have hg_rearr : schwarzRearrReal g_z = g_0 :=
    schwarzRearrReal_twoBall_eq hb hb' hρ
  obtain ⟨hint_z, heval_z⟩ := prop_3_2_twoBall_eval hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
    hΨ_zero ha ha' hb hb' hR z hball_z_sub
  obtain ⟨hint_0, heval_0⟩ := prop_3_2_twoBall_eval hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
    hΨ_zero ha ha' hb hb' hR 0 hball_0_sub
  have hriesz_fg := hRiesz f g_z hf_meas hf_nn hf_bdd hf_supp hg_meas hg_nn hg_bdd hg_supp
    hint_z (by simpa [hf_rearr, hg_rearr] using hint_0)
  rw [hf_rearr, hg_rearr] at hriesz_fg
  change _ ≤ _ at hriesz_fg
  rw [heval_z, heval_0] at hriesz_fg
  have hdiff_eps : (∫ x in ball (0 : E) ε, ∫ y in ball (0 : E) ε, j ‖x - y‖) -
      (∫ x in ball (0 : E) ε, ∫ y in ball z ε, j ‖x - y‖) = I ε :=
    prop_3_2_shift_ball ε z ε ▸ rfl
  have hdiff_R : (∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, j ‖x - y‖) -
      (∫ x in ball (0 : E) R, ∫ y in ball z ε, j ‖x - y‖) = I R :=
    prop_3_2_shift_ball ε z R ▸ rfl
  have hsub_le : 0 ≤ (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) *
        ((∫ x in ball (0 : E) ε, ∫ y in ball (0 : E) ε, j ‖x - y‖) -
          ∫ x in ball (0 : E) ε, ∫ y in ball z ε, j ‖x - y‖) +
      (Ψ a (b + b') - Ψ a b) *
        ((∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, j ‖x - y‖) -
          ∫ x in ball (0 : E) R, ∫ y in ball z ε, j ‖x - y‖) := by linarith
  rwa [hdiff_eps, hdiff_R] at hsub_le

/-- Necessity of bivariate supermodularity for the generalized Riesz rearrangement inequality
(Proposition 3.2, `main.tex:325-358`, Eqs. (3.2)–(3.5)): if the Riesz inequality holds for all
bounded, compactly supported, nonnegative measurable functions with a nonincreasing, nontrivial
radial kernel `j` satisfying `r ^ (n - 1) * j r → 0` at infinity and local integrability near `0`,
and `Ψ` vanishes on the nonnegative coordinate axes, then `Ψ` is supermodular on
`[0, ∞) × [0, ∞)`. -/
theorem prop_3_2 {n : ℕ} (hn : 0 < n) {j : ℝ → ℝ}
    (hj_anti : AntitoneOn j (Set.Ioi 0))
    (hj_ne : ∃ r ∈ Set.Ioi (0 : ℝ), j r ≠ 0)
    (hj_lim : Filter.Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) Filter.atTop (𝓝 0))
    (hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (Metric.ball 0 1) volume)
    {Ψ : ℝ → ℝ → ℝ}
    (hΨ_zero : VanishesOnAxes Ψ)
    (hRiesz : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (f p.1) (g p.2) * j ‖p.1 - p.2‖) (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * j ‖p.1 - p.2‖)
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) * j ‖x - y‖) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * j ‖x - y‖) :
    IsSupermodularBivariate Ψ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hj_zero : Tendsto j atTop (𝓝 0) := tendsto_zero_of_pow_mul_tendsto_zero hj_lim
  have hj_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ j r := fun _ hr ↦
    nonneg_of_antitoneOn_tendsto_zero hj_anti hj_zero hr
  obtain ⟨j', hj'_meas, hj'_nn, hj'_eq⟩ := exists_measurable_radial_profile hj_anti hj_nn
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := hj_ne
  have hr₀_gt : 0 < j r₀ := lt_of_le_of_ne (hj_nn r₀ hr₀_pos) hr₀_ne.symm
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hj_zero.eventually (gt_mem_nhds hr₀_gt))
  let R₀ : ℝ := max (r₀ + 1) R₁
  have hr₀R₀ : r₀ < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₀_lt : ∀ r : ℝ, R₀ ≤ r → j r < j r₀ := fun r hr ↦ hR₁ r ((le_max_right _ _).trans hr)
  let ε : ℝ := r₀ / 2
  have hε : 0 < ε := half_pos hr₀_pos
  let t₀ : ℝ := R₀ + 4 * ε
  have ht₀_gt : 4 * ε < t₀ := by dsimp [t₀]; linarith [hr₀_pos.trans hr₀R₀]
  have ht₀_pos : 0 < t₀ := (mul_pos (by norm_num) hε).trans ht₀_gt
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
  let z : E := t₀ • e₀
  have hz_norm : ‖z‖ = t₀ := by simp [z, norm_smul, he₀, abs_of_pos ht₀_pos]
  let H : E → ℝ := fun x ↦ ∫ y in ball (0 : E) ε, j ‖x - y‖
  let I : ℝ → ℝ := fun t ↦ (∫ x in ball (0 : E) t, H x) - ∫ x in ball z t, H x
  have hI_eps_pos : 0 < I ε :=
    prop_3_2_I_eps_pos hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
      hr₀_pos hr₀R₀ rfl rfl hR₀_lt hz_norm
  have hI_tendsto : Tendsto I atTop (𝓝 0) :=
    prop_3_2_I_tendsto_zero hn hj_anti hj_nn hj_lim hj_loc hj'_meas hj'_nn hj'_eq
      hε ht₀_pos hz_norm
  intro a a' b b' ha ha' hb hb'
  let ρ : ℝ := t₀ + 2 * ε
  have hρ : ‖z‖ + ε < ρ := by rw [hz_norm]; dsimp [ρ]; linarith
  have hlim_le : 0 ≤ (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) * I ε := by
    let G : ℝ → ℝ := fun R ↦
      (Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) * I ε +
        (Ψ a (b + b') - Ψ a b) * I R
    have hG_tend : Tendsto G atTop (𝓝
        ((Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) * I ε)) := by
      have h0 : Tendsto (fun R : ℝ ↦ (Ψ a (b + b') - Ψ a b) * I R) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hI_tendsto
      simpa [G] using tendsto_const_nhds.add h0
    refine ge_of_tendsto hG_tend ?_
    filter_upwards [eventually_gt_atTop ε] with R hR
    exact prop_3_2_step_ineq hn hj_anti hj_nn hj_loc hj'_meas hj'_nn hj'_eq
      hΨ_zero hRiesz hρ hR ha ha' hb hb'
  exact nonneg_of_mul_nonneg_left hlim_le hI_eps_pos

/-- Specialization of `prop_3_2` to centered ball indicator kernels (Remark 2, `main.tex:443-446`):
if the Riesz rearrangement inequality holds for `j = 1_{B_R(0)}` with some `R > 0`, and `Ψ`
vanishes on the nonnegative coordinate axes, then `Ψ` is supermodular. -/
theorem remark_2 {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) {Ψ : ℝ → ℝ → ℝ}
    (hΨ_zero : VanishesOnAxes Ψ)
    (hRiesz : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (f p.1) (g p.2) *
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
        (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) *
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (p.1 - p.2))
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) *
        (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (x - y)) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) *
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) (x - y)) :
    IsSupermodularBivariate Ψ := by
  let j : ℝ → ℝ := fun r ↦ if r < R then 1 else 0
  have hj_anti : AntitoneOn j (Ioi 0) := by
    intro r _ s _ hrs
    dsimp [j]
    by_cases hr : r < R <;> by_cases hs : s < R
    · simp [hr, hs]
    · simp [hr, hs]
    · exact absurd (hrs.trans_lt hs) hr
    · simp [hr, hs]
  have hj_ne : ∃ r ∈ Ioi (0 : ℝ), j r ≠ 0 :=
    ⟨R / 2, half_pos hR, by simp [j, half_lt_self hR]⟩
  have hj_lim : Tendsto (fun r : ℝ ↦ r ^ (n - 1) * j r) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    simp [j, not_lt.2 hr]
  have hj_loc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) (ball 0 1) volume := by
    have hj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) := by
      have : (fun x : EuclideanSpace ℝ (Fin n) ↦ j ‖x‖) =
          (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hx : ‖x‖ < R <;> simp [j, hx]
      rw [this]
      exact measurable_const.indicator measurableSet_ball
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      hj_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp [j]
    split_ifs <;> norm_num
  have hind_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℝ)) z = j ‖z‖ := by
    intro z
    by_cases hz : ‖z‖ < R <;> simp [j, hz]
  refine prop_3_2 hn hj_anti hj_ne hj_lim hj_loc hΨ_zero ?_
  intro f g hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4 hi1 hi2
  simp_rw [← hind_eq] at hi1 hi2 ⊢
  exact hRiesz f g hf1 hf2 hf3 hf4 hg1 hg2 hg3 hg4 hi1 hi2

/-! ### Radial Nonincreasing Kernel Monotonicity -/

private lemma tendsto_ball_double_average {n : ℕ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε : ℝ ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ε) ^ 2)⁻¹ *
      ∫ x in ball z ε, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, h (x - y))
      (𝓝[>] 0) (𝓝 (h z)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨η, hη, hη_dist⟩ := Metric.continuousAt_iff.1 hh_cont.continuousAt (δ / 2) (half_pos hδ)
  refine ⟨η / 2, half_pos hη, fun ε hε_gt hε_dist ↦ ?_⟩
  have hε : 0 < ε := hε_gt
  have hε_lt : ε < η / 2 := by
    simpa [Real.dist_eq, abs_of_pos hε] using hε_dist
  have hw_pos : 0 < volume.real (ball (0 : E) ε) :=
    Metric.measureReal_ball_pos volume 0 hε
  have hprod_int : IntegrableOn (fun p : E × E ↦ h (p.1 - p.2))
      (ball z ε ×ˢ ball (0 : E) ε) (volume.prod volume) := by
    refine ((hh_cont.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
      ((isCompact_closedBall z ε).prod (isCompact_closedBall (0 : E) ε))).mono_set ?_
    exact Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
  have houter_int : IntegrableOn (fun x : E ↦ ∫ y in ball (0 : E) ε, h (x - y))
      (ball z ε) volume := by
    simpa [IntegrableOn] using hprod_int.integral_prod_left
  have hinner_int : ∀ x : E, IntegrableOn (fun y : E ↦ h (x - y)) (ball (0 : E) ε) volume := by
    intro x
    exact (hh_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ε) |>.mono_set ball_subset_closedBall
  have hpt : ∀ x ∈ ball z ε, ∀ y ∈ ball (0 : E) ε,
      h z - δ / 2 ≤ h (x - y) ∧ h (x - y) ≤ h z + δ / 2 := by
    intro x hx y hy
    have hdist : dist (x - y) z < η := by
      rw [mem_ball] at hx
      rw [mem_ball_zero_iff] at hy
      calc dist (x - y) z = ‖(x - z) - y‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖x - z‖ + ‖y‖ := norm_sub_le _ _
        _ < ε + ε := add_lt_add (by simpa [dist_eq_norm] using hx) hy
        _ < η := by linarith
    have hdz := hη_dist hdist
    rw [Real.dist_eq, abs_lt] at hdz
    exact ⟨by linarith, by linarith⟩
  have hup_x : ∀ x ∈ ball z ε,
      (∫ y in ball (0 : E) ε, h (x - y)) ≤
        volume.real (ball (0 : E) ε) * (h z + δ / 2) := by
    intro x hx
    calc ∫ y in ball (0 : E) ε, h (x - y)
        ≤ ∫ _ in ball (0 : E) ε, (h z + δ / 2) :=
          setIntegral_mono_on (hinner_int x) (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun y hy ↦ (hpt x hx y hy).2
      _ = volume.real (ball (0 : E) ε) * (h z + δ / 2) := by
          simp [smul_eq_mul]
  have hlo_x : ∀ x ∈ ball z ε,
      volume.real (ball (0 : E) ε) * (h z - δ / 2) ≤
        ∫ y in ball (0 : E) ε, h (x - y) := by
    intro x hx
    calc volume.real (ball (0 : E) ε) * (h z - δ / 2)
        = ∫ _ in ball (0 : E) ε, (h z - δ / 2) := by
          simp [smul_eq_mul]
      _ ≤ ∫ y in ball (0 : E) ε, h (x - y) :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hinner_int x)
            measurableSet_ball fun y hy ↦ (hpt x hx y hy).1
  have hup : (∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y)) ≤
      volume.real (ball (0 : E) ε) ^ 2 * (h z + δ / 2) := by
    calc ∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y)
        ≤ ∫ _ in ball z ε, (volume.real (ball (0 : E) ε) * (h z + δ / 2)) :=
          setIntegral_mono_on houter_int (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball hup_x
      _ = volume.real (ball (0 : E) ε) ^ 2 * (h z + δ / 2) := by
          simp [smul_eq_mul, Measure.addHaar_real_ball_center]; ring
  have hlo : volume.real (ball (0 : E) ε) ^ 2 * (h z - δ / 2) ≤
      ∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y) := by
    calc volume.real (ball (0 : E) ε) ^ 2 * (h z - δ / 2)
        = ∫ _ in ball z ε, (volume.real (ball (0 : E) ε) * (h z - δ / 2)) := by
          simp [smul_eq_mul, Measure.addHaar_real_ball_center]; ring
      _ ≤ ∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y) :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) houter_int
            measurableSet_ball hlo_x
  have hw2_pos : 0 < volume.real (ball (0 : E) ε) ^ 2 := sq_pos_of_pos hw_pos
  have hdiv_up : (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
      (∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y)) ≤ h z + δ / 2 := by
    calc (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
          (∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y))
        ≤ (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
            (volume.real (ball (0 : E) ε) ^ 2 * (h z + δ / 2)) :=
          mul_le_mul_of_nonneg_left hup (inv_nonneg.2 hw2_pos.le)
      _ = h z + δ / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hw2_pos.ne', one_mul]
  have hdiv_lo : h z - δ / 2 ≤ (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
      (∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y)) := by
    calc h z - δ / 2
        = (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
            (volume.real (ball (0 : E) ε) ^ 2 * (h z - δ / 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw2_pos.ne', one_mul]
      _ ≤ (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
            (∫ x in ball z ε, ∫ y in ball (0 : E) ε, h (x - y)) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hw2_pos.le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma prop_3_3_termH_int_eval {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    {a b ε K : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hS_sub : S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) K) :
    let E := EuclideanSpace ℝ (Fin n)
    let termH : Set E → E × E → ℝ := fun S' p ↦
      Ψ a b * ((S'.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) p.2) * h (p.1 - p.2))
    Integrable (termH S) (volume.prod volume) ∧
      (∫ x : E, ∫ y : E, termH S (x, y)) =
        Ψ a b * ∫ x in S, ∫ y in ball (0 : E) ε, h (x - y) := by
  intro E termH
  have hcont_int : IntegrableOn (fun p : E × E ↦ h (p.1 - p.2))
      (S ×ˢ ball (0 : E) ε) (volume.prod volume) := by
    have hhc : Continuous (fun p : E × E ↦ h (p.1 - p.2)) :=
      hh_cont.comp (continuous_fst.sub continuous_snd)
    refine (hhc.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : E) K).prod (isCompact_closedBall (0 : E) ε))).mono_set ?_
    exact Set.prod_mono hS_sub ball_subset_closedBall
  rw [← integrable_indicator_iff (hS.prod measurableSet_ball)] at hcont_int
  have hint : Integrable (termH S) (volume.prod volume) := by
    refine (hcont_int.const_mul (Ψ a b)).congr (.of_forall fun p ↦ ?_)
    by_cases hp₁ : p.1 ∈ S <;> by_cases hp₂ : p.2 ∈ ball (0 : E) ε <;> simp [termH, hp₁, hp₂]
  have heval : (∫ x : E, ∫ y : E, termH S (x, y)) =
      Ψ a b * ∫ x in S, ∫ y in ball (0 : E) ε, h (x - y) := by
    have h1 : (∫ x : E, ∫ y : E, termH S (x, y)) =
        Ψ a b * ∫ x : E, ∫ y : E,
          (S.indicator (fun _ ↦ (1 : ℝ)) x * (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) y) *
            h (x - y) := by
      calc (∫ x : E, ∫ y : E, termH S (x, y))
          = ∫ x : E, ∫ y : E, Ψ a b * ((S.indicator (fun _ ↦ (1 : ℝ)) x *
              (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) y) * h (x - y)) := rfl
        _ = ∫ x : E, Ψ a b * ∫ y : E, (S.indicator (fun _ ↦ (1 : ℝ)) x *
              (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) y) * h (x - y) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            exact integral_const_mul (Ψ a b) _
        _ = Ψ a b * ∫ x : E, ∫ y : E, (S.indicator (fun _ ↦ (1 : ℝ)) x *
              (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) y) * h (x - y) :=
            integral_const_mul (Ψ a b) _
    rw [h1, indicator_prod_setIntegral hS measurableSet_ball (fun p : E × E ↦ h (p.1 - p.2))]
  exact ⟨hint, heval⟩

private lemma prop_3_3_annular_eval {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    (hΨ_zero : VanishesOnAxes Ψ) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < (‖z₂‖ - ‖z₁‖) / 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let R : ℝ := (‖z₁‖ + ‖z₂‖) / 2
    let M : Set E := (ball (0 : E) R \ ball z₁ ε) ∪ ball z₂ ε
    let f : E → ℝ := M.indicator fun _ ↦ a
    let g : E → ℝ := (ball (0 : E) ε).indicator fun _ ↦ b
    Integrable (fun p : E × E ↦ Ψ (f p.1) (g p.2) * h (p.1 - p.2)) (volume.prod volume) ∧
    Integrable (fun p : E × E ↦
      Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) p.1) (g p.2) * h (p.1 - p.2))
      (volume.prod volume) ∧
    (∫ x : E, ∫ y : E, Ψ (f x) (g y) * h (x - y)) =
      Ψ a b * ((∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y)) +
        (∫ x in ball z₂ ε, ∫ y in ball (0 : E) ε, h (x - y)) -
        (∫ x in ball z₁ ε, ∫ y in ball (0 : E) ε, h (x - y))) ∧
    (∫ x : E, ∫ y : E,
      Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x) (g y) * h (x - y)) =
      Ψ a b * (∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y)) := by
  intro E R M f g
  have hsub₁ : ball z₁ ε ⊆ ball (0 : E) R := fun y hy ↦ by
    rw [mem_ball] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z₁ + dist z₁ 0 := dist_triangle y z₁ 0
      _ < ε + ‖z₁‖ := by rw [dist_zero_right]; linarith
      _ < R := by dsimp [R]; linarith
  have hdisj₂ : Disjoint (ball (0 : E) R) (ball z₂ ε) := by
    refine disjoint_left.2 fun y hyR hy₂ ↦ ?_
    rw [mem_ball_zero_iff] at hyR
    rw [mem_ball] at hy₂
    have htri : ‖z₂‖ ≤ ‖y‖ + dist y z₂ := by
      have := dist_triangle z₂ y 0
      rw [dist_zero_right, dist_zero_right, dist_comm z₂ y] at this
      linarith
    dsimp [R] at hyR
    linarith
  have hM_meas : MeasurableSet M :=
    (measurableSet_ball.diff measurableSet_ball).union measurableSet_ball
  have hM_sub : M ⊆ closedBall (0 : E) (‖z₂‖ + ε) := by
    intro y hy
    rcases hy with ⟨hyR, _⟩ | hy₂
    · exact ball_subset_closedBall (ball_subset_ball (by dsimp [R]; linarith) hyR)
    · rw [mem_ball] at hy₂
      rw [mem_closedBall_zero_iff]
      have htri : ‖y‖ ≤ dist y z₂ + ‖z₂‖ := by
        simpa [dist_zero_right] using dist_triangle y z₂ 0
      linarith
  have hΨ_ind : ∀ (S : Set E) (x y : E),
      Ψ (S.indicator (fun _ ↦ a) x) (g y) =
        Ψ a b * (S.indicator (fun _ ↦ (1 : ℝ)) x *
          (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) y) := by
    intro S x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ ball (0 : E) ε
    · simp [g, hx, hy]
    · simp [g, hx, hy, hΨ_zero.1 a ha]
    · simp [g, hx, hy, hΨ_zero.2 b hb]
    · simp [g, hx, hy, hΨ_zero.2 0 le_rfl]
  let termH : Set E → E × E → ℝ := fun S p ↦
    Ψ a b * ((S.indicator (fun _ ↦ (1 : ℝ)) p.1 *
      (ball (0 : E) ε).indicator (fun _ ↦ (1 : ℝ)) p.2) * h (p.1 - p.2))
  obtain ⟨hint_M, _⟩ := prop_3_3_termH_int_eval (Ψ := Ψ) (a := a) (b := b) (ε := ε)
    hh_cont hM_meas hM_sub
  obtain ⟨hint_R, heval_R⟩ := prop_3_3_termH_int_eval (Ψ := Ψ) (a := a) (b := b) (ε := ε)
    hh_cont (S := ball (0 : E) R) measurableSet_ball ball_subset_closedBall
  obtain ⟨hint_z₁, heval_z₁⟩ := prop_3_3_termH_int_eval (Ψ := Ψ) (a := a) (b := b) (ε := ε)
    hh_cont (S := ball z₁ ε) measurableSet_ball fun y hy ↦ ball_subset_closedBall (hsub₁ hy)
  obtain ⟨hint_z₂, heval_z₂⟩ := prop_3_3_termH_int_eval (Ψ := Ψ) (a := a) (b := b) (ε := ε)
    hh_cont (S := ball z₂ ε) measurableSet_ball fun y hy ↦ hM_sub (Or.inr hy)
  have hint_fg : Integrable (fun p : E × E ↦ Ψ (f p.1) (g p.2) * h (p.1 - p.2))
      (volume.prod volume) := by
    refine hint_M.congr (.of_forall fun p ↦ ?_)
    dsimp [termH]
    rw [hΨ_ind M p.1 p.2]
    ring
  have hint_fg_rearr : Integrable (fun p : E × E ↦
      Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) p.1) (g p.2) * h (p.1 - p.2))
      (volume.prod volume) := by
    refine hint_R.congr (.of_forall fun p ↦ ?_)
    dsimp [termH]
    rw [hΨ_ind (ball 0 R) p.1 p.2]
    ring
  have hLHS_eq : (∫ x : E, ∫ y : E, Ψ (f x) (g y) * h (x - y)) =
      Ψ a b * ((∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y)) +
        (∫ x in ball z₂ ε, ∫ y in ball (0 : E) ε, h (x - y)) -
        (∫ x in ball z₁ ε, ∫ y in ball (0 : E) ε, h (x - y))) := by
    have hdecomp : ∀ x y : E, Ψ (f x) (g y) * h (x - y) =
        (termH (ball 0 R) (x, y) + termH (ball z₂ ε) (x, y)) - termH (ball z₁ ε) (x, y) := by
      intro x y
      rw [hΨ_ind M x y]
      have hind := annularBall_indicator_eq (1 : ℝ) hsub₁ hdisj₂ x
      dsimp [M] at hind ⊢
      rw [hind]
      dsimp [termH]
      ring
    have hRz₂ : Integrable (fun p : E × E ↦ termH (ball 0 R) p + termH (ball z₂ ε) p)
        (volume.prod volume) := hint_R.add hint_z₂
    have hsum_int : Integrable (fun p : E × E ↦
        (termH (ball 0 R) p + termH (ball z₂ ε) p) - termH (ball z₁ ε) p)
        (volume.prod volume) := hRz₂.sub hint_z₁
    calc (∫ x : E, ∫ y : E, Ψ (f x) (g y) * h (x - y))
        = ∫ x : E, ∫ y : E,
            (termH (ball 0 R) (x, y) + termH (ball z₂ ε) (x, y)) -
              termH (ball z₁ ε) (x, y) :=
          integral_congr_ae (.of_forall fun x ↦
            integral_congr_ae (.of_forall fun y ↦ hdecomp x y))
      _ = ∫ p : E × E,
            (termH (ball 0 R) p + termH (ball z₂ ε) p) - termH (ball z₁ ε) p
            ∂(volume.prod volume) := (integral_prod _ hsum_int).symm
      _ = ((∫ p : E × E, termH (ball 0 R) p ∂(volume.prod volume)) +
            (∫ p : E × E, termH (ball z₂ ε) p ∂(volume.prod volume))) -
            (∫ p : E × E, termH (ball z₁ ε) p ∂(volume.prod volume)) := by
          rw [integral_sub hRz₂ hint_z₁, integral_add hint_R hint_z₂]
      _ = ((∫ x : E, ∫ y : E, termH (ball 0 R) (x, y)) +
            (∫ x : E, ∫ y : E, termH (ball z₂ ε) (x, y))) -
            (∫ x : E, ∫ y : E, termH (ball z₁ ε) (x, y)) := by
          rw [integral_prod _ hint_R, integral_prod _ hint_z₂, integral_prod _ hint_z₁]
      _ = Ψ a b * ((∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y)) +
            (∫ x in ball z₂ ε, ∫ y in ball (0 : E) ε, h (x - y)) -
            (∫ x in ball z₁ ε, ∫ y in ball (0 : E) ε, h (x - y))) := by
          rw [heval_R, heval_z₂, heval_z₁]
          ring
  have hRHS_eq : (∫ x : E, ∫ y : E,
      Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x) (g y) * h (x - y)) =
      Ψ a b * (∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y)) := by
    have hdecomp : ∀ x y : E,
        Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x) (g y) * h (x - y) =
          termH (ball 0 R) (x, y) := by
      intro x y
      dsimp [termH]
      rw [hΨ_ind (ball 0 R) x y]
      ring
    calc (∫ x : E, ∫ y : E,
          Ψ ((ball (0 : E) R).indicator (fun _ ↦ a) x) (g y) * h (x - y))
        = ∫ x : E, ∫ y : E, termH (ball 0 R) (x, y) :=
          integral_congr_ae (.of_forall fun x ↦
            integral_congr_ae (.of_forall fun y ↦ hdecomp x y))
      _ = Ψ a b * ∫ x in ball (0 : E) R, ∫ y in ball (0 : E) ε, h (x - y) := heval_R
  exact ⟨hint_fg, hint_fg_rearr, hLHS_eq, hRHS_eq⟩

private lemma prop_3_3_ball_double_integral_le {n : ℕ} {Ψ : ℝ → ℝ → ℝ}
    (hΨ_zero : VanishesOnAxes Ψ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    (hRiesz : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (f p.1) (g p.2) * h (p.1 - p.2)) (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * h (p.1 - p.2))
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) * h (x - y)) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * h (x - y))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab_pos : 0 < Ψ a b)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε₀ : 0 < ε) (hε_lt : ε < (‖z₂‖ - ‖z₁‖) / 2) :
    (∫ x in ball z₂ ε, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, h (x - y)) ≤
      ∫ x in ball z₁ ε, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ε, h (x - y) := by
  let E := EuclideanSpace ℝ (Fin n)
  let R : ℝ := (‖z₁‖ + ‖z₂‖) / 2
  let M : Set E := (ball (0 : E) R \ ball z₁ ε) ∪ ball z₂ ε
  let f : E → ℝ := M.indicator fun _ ↦ a
  let g : E → ℝ := (ball (0 : E) ε).indicator fun _ ↦ b
  have hM_meas : MeasurableSet M :=
    (measurableSet_ball.diff measurableSet_ball).union measurableSet_ball
  have hM_sub : M ⊆ closedBall (0 : E) (‖z₂‖ + ε) := by
    intro y hy
    rcases hy with ⟨hyR, _⟩ | hy₂
    · exact ball_subset_closedBall (ball_subset_ball (by dsimp [R]; linarith) hyR)
    · rw [mem_ball] at hy₂
      rw [mem_closedBall_zero_iff]
      have htri : ‖y‖ ≤ dist y z₂ + ‖z₂‖ := by
        simpa [dist_zero_right] using dist_triangle y z₂ 0
      linarith
  have hf_meas : Measurable f := measurable_const.indicator hM_meas
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ ha) x
  have hf_bdd : BddAbove (Set.range f) :=
    ⟨a, by rintro _ ⟨x, rfl⟩; exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ ha) x⟩
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (‖z₂‖ + ε)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    exact hM_sub (by by_contra hxM; exact hx (by simp [f, hxM]))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_ball
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ indicator_nonneg (fun _ _ ↦ hb) y
  have hg_bdd : BddAbove (Set.range g) :=
    ⟨b, by rintro _ ⟨y, rfl⟩; exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb) y⟩
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hyε : y ∉ ball (0 : E) ε := fun h ↦ hnot (ball_subset_closedBall h)
    exact hy (by simp [g, hyε])
  have hf_rearr : schwarzRearrReal f = (ball (0 : E) R).indicator fun _ ↦ a :=
    schwarzRearrReal_annularBall_eq ha hε_lt
  have hg_rearr : schwarzRearrReal g = g := schwarzRearrReal_indicator_eq_ball hb rfl
  obtain ⟨hint_fg, hint_fg_rearr, hLHS_eq, hRHS_eq⟩ :=
    prop_3_3_annular_eval hΨ_zero hh_cont ha hb hε₀ hε_lt
  have hriesz_fg := hRiesz f g hf_meas hf_nn hf_bdd hf_supp hg_meas hg_nn hg_bdd hg_supp
    hint_fg (by simpa [hf_rearr, hg_rearr] using hint_fg_rearr)
  rw [hf_rearr, hg_rearr] at hriesz_fg
  change _ ≤ _ at hriesz_fg
  rw [hLHS_eq, hRHS_eq] at hriesz_fg
  have hdiff_nn : 0 ≤ Ψ a b *
      ((∫ x in ball z₁ ε, ∫ y in ball (0 : E) ε, h (x - y)) -
        ∫ x in ball z₂ ε, ∫ y in ball (0 : E) ε, h (x - y)) := by linarith
  have hsub := nonneg_of_mul_nonneg_right hdiff_nn hab_pos
  linarith

/-- Necessity of radial nonincreasing kernel monotonicity (Proposition 3.3, `main.tex:447-459`,
Eq. (3.11)): if the generalized Riesz rearrangement inequality holds for a nontrivial,
supermodular, axis-vanishing integrand `Ψ` and a continuous kernel `h`, then `h` is radial and
radially nonincreasing away from the origin. -/
theorem prop_3_3 {n : ℕ} (hn : 0 < n) {Ψ : ℝ → ℝ → ℝ}
    (hΨ_ne : ∃ u ≥ (0 : ℝ), ∃ v ≥ (0 : ℝ), Ψ u v ≠ 0)
    (hΨ_sup : IsSupermodularBivariate Ψ)
    (hΨ_zero : VanishesOnAxes Ψ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    (hRiesz : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → BddAbove (Set.range f) → HasCompactSupport f →
      Measurable g → (∀ x, 0 ≤ g x) → BddAbove (Set.range g) → HasCompactSupport g →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (f p.1) (g p.2) * h (p.1 - p.2)) (volume.prod volume) →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Ψ (schwarzRearrReal f p.1) (schwarzRearrReal g p.2) * h (p.1 - p.2))
        (volume.prod volume) →
      (∫ x, ∫ y, Ψ (f x) (g y) * h (x - y)) ≤
        ∫ x, ∫ y, Ψ (schwarzRearrReal f x) (schwarzRearrReal g y) * h (x - y)) :
    ∃ j : ℝ → ℝ, AntitoneOn j (Set.Ioi 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → h x = j ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨a, ha, b, hb, hab_ne⟩ := hΨ_ne
  have hab_nn : 0 ≤ Ψ a b := by
    have hs := hΨ_sup (a := 0) (a' := a) (b := 0) (b' := b) le_rfl ha le_rfl hb
    have h1 := hΨ_zero.1 a ha
    have h2 := hΨ_zero.2 b hb
    have h3 := hΨ_zero.1 0 le_rfl
    rw [zero_add, zero_add] at hs
    linarith
  have hab_pos : 0 < Ψ a b := lt_of_le_of_ne hab_nn hab_ne.symm
  have hstrict_anti : ∀ z₁ z₂ : E, 0 < ‖z₁‖ → ‖z₁‖ < ‖z₂‖ → h z₂ ≤ h z₁ := by
    intro z₁ z₂ hz₁ hz₁₂
    have hev_ineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
          (∫ x in ball z₂ ε, ∫ y in ball (0 : E) ε, h (x - y)) ≤
        (volume.real (ball (0 : E) ε) ^ 2)⁻¹ *
          (∫ x in ball z₁ ε, ∫ y in ball (0 : E) ε, h (x - y)) := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (‖z₂‖ - ‖z₁‖) / 2)] with ε ⟨hε₀, hε⟩
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
      exact prop_3_3_ball_double_integral_le hΨ_zero hh_cont hRiesz ha hb hab_pos hε₀ hε
    exact le_of_tendsto_of_tendsto
      (tendsto_ball_double_average hn hh_cont z₂)
      (tendsto_ball_double_average hn hh_cont z₁) hev_ineq
  have hle_anti : ∀ x y : E, x ≠ 0 → ‖x‖ ≤ ‖y‖ → h y ≤ h x := by
    intro x y hx hxy
    have hy : y ≠ 0 := norm_ne_zero_iff.1 ((norm_pos_iff.2 hx).trans_le hxy).ne'
    let seq : ℕ → E := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) • y
    have hseq_tend : Tendsto seq atTop (𝓝 y) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using h1.smul_const y
    have hh_tend : Tendsto (fun k : ℕ ↦ h (seq k)) atTop (𝓝 (h y)) :=
      (hh_cont.tendsto y).comp hseq_tend
    refine le_of_tendsto hh_tend (Eventually.of_forall fun k ↦ ?_)
    have hk_gt : 1 < 1 + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hnorm_lt : ‖x‖ < ‖seq k‖ := by
      dsimp [seq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ‖x‖ ≤ ‖y‖ := hxy
        _ = 1 * ‖y‖ := (one_mul _).symm
        _ < (1 + 1 / ((k : ℝ) + 1)) * ‖y‖ :=
            mul_lt_mul_of_pos_right hk_gt (norm_pos_iff.2 hy)
    exact hstrict_anti x (seq k) (norm_pos_iff.2 hx) hnorm_lt
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
  let j : ℝ → ℝ := fun r ↦ h (r • e₀)
  refine ⟨j, ?_, ?_⟩
  · intro r hr s hs hrs
    have hr_ne : r • e₀ ≠ 0 := by
      rw [ne_eq, smul_eq_zero]
      rintro (hr0 | h0)
      · exact (hr : 0 < r).ne' hr0
      · simp [h0] at he₀
    have hnorm_le : ‖r • e₀‖ ≤ ‖s • e₀‖ := by
      rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg (hr : 0 < r).le, Real.norm_of_nonneg (hs : 0 < s).le]
      exact hrs
    exact hle_anti (r • e₀) (s • e₀) hr_ne hnorm_le
  · intro x hx
    have hnorm_eq : ‖x‖ = ‖‖x‖ • e₀‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    have hx'_ne : ‖x‖ • e₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hnorm_eq]
      exact norm_ne_zero_iff.2 hx
    exact le_antisymm
      (hle_anti (‖x‖ • e₀) x hx'_ne hnorm_eq.ge)
      (hle_anti x (‖x‖ • e₀) hx hnorm_eq.le)

end Papers.arxiv_1003_3166

end

