module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Grover, Aaron B. Wagner, Anant
   Sahai, "Information embedding meets distributed control", arXiv:1003.0520 (v1),
   https://arxiv.org/abs/1003.0520, DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1003_0520.CodebookSelection
public import Papers.arxiv_1003_0520.CodebookTypicality
public import Papers.arxiv_1003_0520.Defs

import Papers.arxiv_1003_0520.Diagonalization
import Papers.arxiv_1003_0520.GaussianTypicality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Deterministic Codebook Existence for Linear-plus-Dirty-Paper-Coding

This module applies the first-moment method to the random-coding typicality probability bound of
`Papers.«arxiv-1003.0520».CodebookSelection` to extract a deterministic Linear+DPC codebook
satisfying uniform per-message power, error probability, and mean-squared error bounds, formalized
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».setIntegral_prod_snd_bound`: product-measure Fubini inequality from
  fiberwise set-integral bounds.
- `Papers.«arxiv-1003.0520».exists_good_dpc_codebook`: first-moment existence of a deterministic
  Linear+DPC codebook achieving exponentially small decoding error probability and MSE within
  `O(δ_Z)` of `dpcDistortion`.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.2 (Eq. (28), lines 353–367): deterministic codebook selection from the random
  Linear+DPC ensemble.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_1003_0520

/-! ### First-moment deterministic codebook existence -/

section CodebookExistence

/-- Product-measure Fubini bound from fiberwise set-integral inequalities. -/
theorem setIntegral_prod_snd_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {B : Set (Ω₁ × Ω₂)} (hB : MeasurableSet B)
    {g : Ω₂ → ℝ} (hg : Integrable g μ₂)
    {C₁ C₂ : ℝ}
    (hfiber : ∀ x : Ω₁, ∫ y in Prod.mk x ⁻¹' B, g y ∂μ₂ ≤ C₁ * μ₂.real (Prod.mk x ⁻¹' B) + C₂) :
    ∫ p in B, g p.2 ∂(μ₁.prod μ₂) ≤ C₁ * (μ₁.prod μ₂).real B + C₂ := by
  have hint_g : Integrable (B.indicator (fun p : Ω₁ × Ω₂ ↦ g p.2)) (μ₁.prod μ₂) :=
    (hg.comp_snd μ₁).indicator hB
  have hint_1 : Integrable (B.indicator (fun _ : Ω₁ × Ω₂ ↦ (1 : ℝ))) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).indicator hB
  have hfib_g : ∀ x : Ω₁,
      ∫ y, B.indicator (fun p : Ω₁ × Ω₂ ↦ g p.2) (x, y) ∂μ₂ =
        ∫ y in Prod.mk x ⁻¹' B, g y ∂μ₂ := by
    intro x
    have h1 : (fun y ↦ B.indicator (fun p : Ω₁ × Ω₂ ↦ g p.2) (x, y)) =
        (Prod.mk x ⁻¹' B).indicator g := by
      ext y; by_cases h : (x, y) ∈ B <;> simp [h]
    rw [h1, integral_indicator (measurable_prodMk_left hB)]
  have hfib_1 : ∀ x : Ω₁,
      ∫ y, B.indicator (fun _ : Ω₁ × Ω₂ ↦ (1 : ℝ)) (x, y) ∂μ₂ =
        μ₂.real (Prod.mk x ⁻¹' B) := by
    intro x
    have h1 : (fun y ↦ B.indicator (fun _ : Ω₁ × Ω₂ ↦ (1 : ℝ)) (x, y)) =
        (Prod.mk x ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases h : (x, y) ∈ B <;> simp [h]
    rw [h1, integral_indicator (measurable_prodMk_left hB), setIntegral_const, smul_eq_mul, mul_one]
  have hmeas_eq : (μ₁.prod μ₂).real B = ∫ x, μ₂.real (Prod.mk x ⁻¹' B) ∂μ₁ := by
    rw [← mul_one ((μ₁.prod μ₂).real B), ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator hB, integral_prod _ hint_1]
    exact integral_congr_ae (Eventually.of_forall hfib_1)
  rw [← integral_indicator hB, integral_prod _ hint_g]
  simp_rw [hfib_g]
  calc ∫ x, (∫ y in Prod.mk x ⁻¹' B, g y ∂μ₂) ∂μ₁
      ≤ ∫ x, (C₁ * μ₂.real (Prod.mk x ⁻¹' B) + C₂) ∂μ₁ := by
        refine integral_mono_ae (hint_g.integral_prod_left.congr (Eventually.of_forall hfib_g))
          ((hint_1.integral_prod_left.congr (Eventually.of_forall hfib_1)).const_mul C₁ |>.add
            (integrable_const C₂)) (Eventually.of_forall hfiber)
    _ = C₁ * (∫ x, μ₂.real (Prod.mk x ⁻¹' B) ∂μ₁) + C₂ := by
        rw [integral_add ((hint_1.integral_prod_left.congr
          (Eventually.of_forall hfib_1)).const_mul C₁) (integrable_const C₂),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = C₁ * (μ₁.prod μ₂).real B + C₂ := by rw [← hmeas_eq]

/-- Existence of a deterministic Linear+DPC codebook satisfying power, error, and MSE bounds. -/
theorem exists_good_dpc_codebook {m : ℕ} (hm1 : 1 ≤ m) {σ P_lin p α R δ_enc δ_Z ΔP : ℝ}
    (hσ : 0 < σ) (hPlin : 0 ≤ P_lin) (hp : 0 < p) (hR0 : 0 ≤ R)
    (hR : R < dpcRate σ P_lin p α) (hδ_enc : 0 < δ_enc) (hδ_Z : 0 < δ_Z)
    (hδ_le : δ_enc ≤ δ_Z) (hδZ1 : δ_Z ≤ 1)
    (hslack : (linScale σ P_lin ^ 2 + 2 * |linScale σ P_lin| + 1) * δ_enc ≤ ΔP)
    (hδ_enc_rate : 3 * scaleCEnc σ P_lin p α hp.le * δ_enc ≤
      scaleCZ σ P_lin p α δ_Z hp.le / 4)
    (hδZ_rate : (scaleCDec σ P_lin p α hp.le + 1) * δ_Z ≤
      ((dpcRate σ P_lin p α - R) * Real.log 2) / 2)
    (hm_tail : 4 * Real.exp (-(m : ℝ) *
      min (δ_enc ^ 2 / (4 * p * (p + δ_enc))) (δ_enc ^ 2 / (2 * p * (σ ^ 2 + 1)))) ≤ 1 / 2) :
    let A := messageCountPNat m R
    let c_Z := scaleCZ σ P_lin p α δ_Z hp.le
    let c_decay := min (δ_enc ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ_enc)))
      (min (c_Z / 4) (((dpcRate σ P_lin p α - R) * Real.log 2) / 2))
    let K_S := 4 * (2 * (1 - linScale σ P_lin) ^ 2 + 1) * (1 + 2 * estCoeffY σ P_lin p α ^ 2)
    let K_Z := 8 * estCoeffY σ P_lin p α ^ 2
    let K_0 := 8 * (p + 1) * (1 + 2 * estCoeffY σ P_lin p α ^ 2) +
      4 * estCoeffV σ P_lin p α ^ 2 * ((varV σ P_lin p α hp.le : ℝ) + scaleKV σ P_lin α)
    let C_mse :=
      (K_S * (4 * σ ^ 2 * (1 + Real.log 2)) + K_Z * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) +
      K_0 * (2 / c_decay)) * 67 + K_S * (4 * σ ^ 2) + K_Z * (4 * (1 : ℝ) ^ 2)
    let c_exp := min (c_decay / 2) 1
    0 < c_exp ∧ 0 ≤ C_mse ∧
    ∃ (L : ℕ+) (C : CodebookSpace m A L),
      let enc := dpcEnc m A L σ P_lin p α δ_enc C
      let dec := dpcDec m A L σ P_lin p α δ_Z hp.le C
      Measurable enc ∧ Measurable dec ∧
      Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
        (experimentMeasure m A σ) ∧
      (∀ i : Fin A, msgAvgPowerENNReal m σ enc i ≤ ENNReal.ofReal ((m : ℝ) * (P_lin + p + ΔP))) ∧
      errorProb m A σ enc dec ≤ 201 * Real.exp (-(m : ℝ) * c_exp) ∧
      blockMSE m A σ enc dec ≤
        dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z +
          3 * (C_mse + 1) * Real.exp (-(m : ℝ) * c_exp) := by
  intro A c_Z c_decay K_S K_Z K_0 C_mse c_exp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hδ_enc1 : δ_enc ≤ 1 := hδ_le.trans hδZ1
  obtain ⟨hc_decay_pos, hgood_prob⟩ := good_event_compl_prob hm1 hσ hp hR0 hR
    hδ_enc hδ_Z hδ_le hδZ1 hδ_enc_rate hδZ_rate hm_tail
  have hc_exp_pos : 0 < c_exp := lt_min (half_pos hc_decay_pos) zero_lt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKS_nn : 0 ≤ K_S := by dsimp only [K_S]; positivity
  have hKZ_nn : 0 ≤ K_Z := by dsimp only [K_Z]; positivity
  have hK0_nn : 0 ≤ K_0 := by
    dsimp only [K_0]; have := (varV σ P_lin p α hp.le).2; have := (scaleKV_pos σ P_lin α).le
    positivity
  have hCmse_nn : 0 ≤ C_mse := by dsimp only [C_mse]; positivity
  refine ⟨hc_exp_pos, hCmse_nn, ?_⟩
  let v_V := varV σ P_lin p α hp.le
  let L_real := 2 * ((v_V : ℝ) / p) ^ ((m : ℝ) / 2) *
    Real.exp ((m : ℝ) * (scaleCEnc σ P_lin p α hp.le * δ_enc + c_Z / 4))
  let L : ℕ+ := ⟨max 1 ⌈L_real⌉₊, by positivity⟩
  refine ⟨L, ?_⟩
  let μ_CB := codebookMeasure m A L v_V
  let μ_S := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  let μ_Z := iidGaussian m 1
  let μ_SZ := μ_S.prod μ_Z
  let μ_prod := μ_CB.prod μ_SZ
  let _ : IsProbabilityMeasure μ_S := instIsProbabilityMeasureIidGaussian m _
  let _ : IsProbabilityMeasure μ_Z := instIsProbabilityMeasureIidGaussian m 1
  let _ : IsProbabilityMeasure μ_SZ := Measure.prod.instIsProbabilityMeasure μ_S μ_Z
  let _ : IsProbabilityMeasure μ_prod := Measure.prod.instIsProbabilityMeasure μ_CB μ_SZ
  let B : Fin A →
      Set (CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    fun i ↦ {q | ¬ GoodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i q}
  have hB_meas : ∀ i : Fin A, MeasurableSet (B i) :=
    fun i ↦ (measurableSet_goodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i).compl
  let env : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun sz ↦ K_S * ‖sz.1‖ ^ 2 + K_Z * ‖sz.2‖ ^ 2 + (m : ℝ) * K_0
  have hint_env : Integrable env μ_SZ :=
    (((integrable_norm_sq_iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).comp_fst μ_Z).const_mul K_S |>.add
      (((integrable_norm_sq_iidGaussian m 1).comp_snd μ_S).const_mul K_Z)).add
      (integrable_const ((m : ℝ) * K_0))
  have hint_B_env : ∀ i : Fin A,
      Integrable ((B i).indicator (fun q ↦ env q.2)) μ_prod :=
    fun i ↦ (hint_env.comp_snd μ_CB).indicator (hB_meas i)
  have hint_B_1 : ∀ i : Fin A,
      Integrable ((B i).indicator (fun _ ↦ (1 : ℝ))) μ_prod :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hB_meas i)
  let f₁ : CodebookSpace m A L → ℝ := fun C ↦
    (A : ℝ)⁻¹ * ∑ i : Fin A, ∫ sz, (B i).indicator (fun _ ↦ (1 : ℝ)) (C, sz) ∂μ_SZ
  let f₂ : CodebookSpace m A L → ℝ := fun C ↦
    (m : ℝ)⁻¹ * ((A : ℝ)⁻¹ * ∑ i : Fin A, ∫ sz, (B i).indicator (fun q ↦ env q.2) (C, sz) ∂μ_SZ)
  have hf₁_int : Integrable f₁ μ_CB :=
    (integrable_finsetSum _ fun i _ ↦ (hint_B_1 i).integral_prod_left).const_mul _
  have hf₂_int : Integrable f₂ μ_CB :=
    ((integrable_finsetSum _ fun i _ ↦ (hint_B_env i).integral_prod_left).const_mul _).const_mul _
  have hf₁_nn : ∀ C, 0 ≤ f₁ C := fun C ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg A))
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun sz ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (C, sz))
  have hf₂_nn : ∀ C, 0 ≤ f₂ C := fun C ↦ mul_nonneg (inv_nonneg.mpr hm)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg A))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun sz ↦
        Set.indicator_nonneg (fun q _ ↦ by dsimp only [env]; positivity) (C, sz)))
  have hA_avg_one : (A : ℝ)⁻¹ * ∑ _ : Fin A, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr A.pos.ne')]
  have hf₁_exp : ∫ C, f₁ C ∂μ_CB ≤ 67 * Real.exp (-(m : ℝ) * c_exp) := by
    have heq : ∫ C, f₁ C ∂μ_CB = (A : ℝ)⁻¹ * ∑ i : Fin A, μ_prod.real (B i) := by
      dsimp only [f₁]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint_B_1 i).integral_prod_left]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_prod _ (hint_B_1 i), integral_indicator (hB_meas i), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [heq]
    have hexp_le : Real.exp (-(m : ℝ) * c_decay) ≤ Real.exp (-(m : ℝ) * c_exp) := by
      rw [neg_mul, neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (half_le_self hc_decay_pos.le)) hm))
    calc (A : ℝ)⁻¹ * ∑ i : Fin A, μ_prod.real (B i)
        ≤ (A : ℝ)⁻¹ * ∑ _ : Fin A, (67 * Real.exp (-(m : ℝ) * c_exp)) := by
          gcongr with i _; exact (hgood_prob i).trans (by gcongr)
      _ = 67 * Real.exp (-(m : ℝ) * c_exp) * ((A : ℝ)⁻¹ * ∑ _ : Fin A, (1 : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 67 * Real.exp (-(m : ℝ) * c_exp) := by rw [hA_avg_one, mul_one]
  have hf₂_exp : ∫ C, f₂ C ∂μ_CB ≤ C_mse * Real.exp (-(m : ℝ) * c_exp) := by
    have heq : ∫ C, f₂ C ∂μ_CB =
        (m : ℝ)⁻¹ * ((A : ℝ)⁻¹ * ∑ i : Fin A, ∫ q in B i, env q.2 ∂μ_prod) := by
      dsimp only [f₂]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ (hint_B_env i).integral_prod_left]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_prod _ (hint_B_env i), integral_indicator (hB_meas i)]
    rw [heq]
    have hBi_bound : ∀ i : Fin A, (m : ℝ)⁻¹ * ∫ q in B i, env q.2 ∂μ_prod ≤
        C_mse * Real.exp (-(m : ℝ) * c_exp) := by
      intro i
      -- Bound ∫_{B i} ‖z‖^2 via Fubini on (μ_CB.prod μ_S).prod μ_Z
      have hz_int : ∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod ≤
          (m : ℝ) * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) * μ_prod.real (B i) +
            4 * (1 : ℝ) ^ 2 * Real.exp (-(m : ℝ)) := by
        let e := (MeasurableEquiv.prodAssoc (α := CodebookSpace m A L)
          (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m))).symm
        have hmp_e : MeasurePreserving e μ_prod ((μ_CB.prod μ_S).prod μ_Z) :=
          (measurePreserving_prodAssoc μ_CB μ_S μ_Z).symm
        let B_e := e.symm ⁻¹' B i
        have hBe_meas : MeasurableSet B_e := e.symm.measurable (hB_meas i)
        have hrew : ∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod =
            ∫ p in B_e, ‖p.2‖ ^ 2 ∂((μ_CB.prod μ_S).prod μ_Z) := by
          rw [← hmp_e.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ ‖p.2‖ ^ 2) B_e]
          have : e ⁻¹' B_e = B i := by ext q; simp [B_e]
          rw [this]; rfl
        have hmeas_eq : ((μ_CB.prod μ_S).prod μ_Z).real B_e = μ_prod.real (B i) := by
          rw [Measure.real, Measure.real,
            ← hmp_e.measure_preimage hBe_meas.nullMeasurableSet]
          have : e ⁻¹' B_e = B i := by ext q; simp [B_e]
          rw [this]
        rw [hrew, ← hmeas_eq]
        exact setIntegral_prod_snd_bound hBe_meas
          (integrable_norm_sq_iidGaussian m 1)
          (fun cs ↦ by
            have h1_nn : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
            have h1 := iidGaussian_setIntegral_norm_sq_le m (by norm_num : (0 : ℝ) < 1)
              (measurable_prodMk_left (x := cs) hBe_meas)
            rwa [h1_nn] at h1)
      -- Bound ∫_{B i} ‖s‖^2 via Fubini on (μ_CB.prod μ_Z).prod μ_S
      have hs_int : ∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod ≤
          (m : ℝ) * (4 * σ ^ 2 * (1 + Real.log 2)) * μ_prod.real (B i) +
            4 * σ ^ 2 * Real.exp (-(m : ℝ)) := by
        let e_sw : CodebookSpace m A L × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ≃ᵐ
            (CodebookSpace m A L × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) :=
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
            (MeasurableEquiv.prodAssoc.symm)
        have hmp_sw : MeasurePreserving e_sw μ_prod ((μ_CB.prod μ_Z).prod μ_S) :=
          ((MeasurePreserving.id μ_CB).prod ⟨measurable_swap, Measure.prod_swap⟩).trans
            (measurePreserving_prodAssoc μ_CB μ_Z μ_S).symm
        let B_sw := e_sw.symm ⁻¹' B i
        have hBsw_meas : MeasurableSet B_sw := e_sw.symm.measurable (hB_meas i)
        have hrew : ∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod =
            ∫ p in B_sw, ‖p.2‖ ^ 2 ∂((μ_CB.prod μ_Z).prod μ_S) := by
          rw [← hmp_sw.setIntegral_preimage_emb e_sw.measurableEmbedding (fun p ↦ ‖p.2‖ ^ 2) B_sw]
          have : e_sw ⁻¹' B_sw = B i := by ext q; simp [B_sw]
          rw [this]; rfl
        have hmeas_eq : ((μ_CB.prod μ_Z).prod μ_S).real B_sw = μ_prod.real (B i) := by
          rw [Measure.real, Measure.real,
            ← hmp_sw.measure_preimage hBsw_meas.nullMeasurableSet]
          have : e_sw ⁻¹' B_sw = B i := by ext q; simp [B_sw]
          rw [this]
        rw [hrew, ← hmeas_eq]
        exact setIntegral_prod_snd_bound hBsw_meas
          (integrable_norm_sq_iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)
          (fun cz ↦ iidGaussian_setIntegral_norm_sq_le m hσ
            (measurable_prodMk_left (x := cz) hBsw_meas))
      have hint_s_prod : Integrable (fun q : CodebookSpace m A L ×
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ K_S * ‖q.2.1‖ ^ 2) μ_prod :=
        ((integrable_norm_sq_iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).comp_fst μ_Z).comp_snd μ_CB
          |>.const_mul K_S
      have hint_z_prod : Integrable (fun q : CodebookSpace m A L ×
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ K_Z * ‖q.2.2‖ ^ 2) μ_prod :=
        ((integrable_norm_sq_iidGaussian m 1).comp_snd μ_S).comp_snd μ_CB |>.const_mul K_Z
      have hint_c_prod : Integrable (fun _ : CodebookSpace m A L ×
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ (m : ℝ) * K_0) μ_prod :=
        integrable_const _
      have hset_sum : ∫ q in B i, env q.2 ∂μ_prod =
          K_S * (∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod) +
            K_Z * (∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod) +
            (m : ℝ) * K_0 * μ_prod.real (B i) := by
        have hint_sz : Integrable (fun q : CodebookSpace m A L ×
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
            K_S * ‖q.2.1‖ ^ 2 + K_Z * ‖q.2.2‖ ^ 2) μ_prod := hint_s_prod.add hint_z_prod
        dsimp only [env]
        rw [integral_add hint_sz.integrableOn hint_c_prod.integrableOn,
          integral_add hint_s_prod.integrableOn hint_z_prod.integrableOn,
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
          mul_comm (μ_prod.real (B i))]
      have hm_exp : (m : ℝ) * Real.exp (-(m : ℝ) * c_decay) ≤
          (2 / c_decay) * Real.exp (-(m : ℝ) * c_exp) := by
        have h1 : (c_decay / 2) * (m : ℝ) ≤ Real.exp ((c_decay / 2) * (m : ℝ)) := by
          linarith [Real.add_one_le_exp ((c_decay / 2) * (m : ℝ))]
        have h2 : (c_decay / 2) * (m : ℝ) * Real.exp (-(m : ℝ) * c_decay) ≤
            Real.exp (-(m : ℝ) * (c_decay / 2)) := by
          calc _ ≤ Real.exp ((c_decay / 2) * (m : ℝ)) * Real.exp (-(m : ℝ) * c_decay) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
            _ = Real.exp ((c_decay / 2) * (m : ℝ) + (-(m : ℝ) * c_decay)) :=
                (Real.exp_add _ _).symm
            _ = Real.exp (-(m : ℝ) * (c_decay / 2)) := by congr 1; ring
        have h3 : (m : ℝ) * Real.exp (-(m : ℝ) * c_decay) ≤
            (2 / c_decay) * Real.exp (-(m : ℝ) * (c_decay / 2)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc_decay_pos]
          linarith
        have h4 : Real.exp (-(m : ℝ) * (c_decay / 2)) ≤ Real.exp (-(m : ℝ) * c_exp) := by
          rw [neg_mul, neg_mul]
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hm))
        exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      have hm_inv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm1)
      have hexp_m_le : Real.exp (-(m : ℝ)) ≤ Real.exp (-(m : ℝ) * c_exp) := by
        rw [neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hm (min_le_right _ _)))
      have hexp_dec_le : Real.exp (-(m : ℝ) * c_decay) ≤ Real.exp (-(m : ℝ) * c_exp) := by
        rw [neg_mul, neg_mul]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (half_le_self hc_decay_pos.le)) hm))
      have hBi_dec := hgood_prob i
      have hBi_exp : μ_prod.real (B i) ≤ 67 * Real.exp (-(m : ℝ) * c_exp) :=
        hBi_dec.trans (by gcongr)
      rw [hset_sum, mul_add, mul_add]
      have ht1 : (m : ℝ)⁻¹ * (K_S * ∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod) ≤
          (K_S * (4 * σ ^ 2 * (1 + Real.log 2)) * 67 + K_S * (4 * σ ^ 2)) *
            Real.exp (-(m : ℝ) * c_exp) := by
        calc (m : ℝ)⁻¹ * (K_S * ∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod)
            ≤ (m : ℝ)⁻¹ * (K_S * ((m : ℝ) * (4 * σ ^ 2 * (1 + Real.log 2)) * μ_prod.real (B i) +
                4 * σ ^ 2 * Real.exp (-(m : ℝ)))) := by gcongr
          _ = K_S * (4 * σ ^ 2 * (1 + Real.log 2)) * μ_prod.real (B i) +
                (m : ℝ)⁻¹ * (K_S * (4 * σ ^ 2) * Real.exp (-(m : ℝ))) := by
              rw [mul_add]
              field_simp [hm_pos.ne']
          _ ≤ K_S * (4 * σ ^ 2 * (1 + Real.log 2)) * (67 * Real.exp (-(m : ℝ) * c_exp)) +
                1 * (K_S * (4 * σ ^ 2) * Real.exp (-(m : ℝ) * c_exp)) := by
              gcongr
          _ = _ := by ring
      have ht2 : (m : ℝ)⁻¹ * (K_Z * ∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod) ≤
          (K_Z * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) * 67 + K_Z * (4 * (1 : ℝ) ^ 2)) *
            Real.exp (-(m : ℝ) * c_exp) := by
        calc (m : ℝ)⁻¹ * (K_Z * ∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod)
            ≤ (m : ℝ)⁻¹ * (K_Z * ((m : ℝ) * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) *
                μ_prod.real (B i) +
                4 * (1 : ℝ) ^ 2 * Real.exp (-(m : ℝ)))) := by gcongr
          _ = K_Z * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) * μ_prod.real (B i) +
                (m : ℝ)⁻¹ * (K_Z * (4 * (1 : ℝ) ^ 2) * Real.exp (-(m : ℝ))) := by
              rw [mul_add]
              field_simp [hm_pos.ne']
          _ ≤ K_Z * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) * (67 * Real.exp (-(m : ℝ) * c_exp)) +
                1 * (K_Z * (4 * (1 : ℝ) ^ 2) * Real.exp (-(m : ℝ) * c_exp)) := by
              gcongr
          _ = _ := by ring
      have ht3 : (m : ℝ)⁻¹ * ((m : ℝ) * K_0 * μ_prod.real (B i)) ≤
          K_0 * (2 / c_decay) * 67 * Real.exp (-(m : ℝ) * c_exp) := by
        calc (m : ℝ)⁻¹ * ((m : ℝ) * K_0 * μ_prod.real (B i))
            = K_0 * μ_prod.real (B i) := by
              rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          _ ≤ K_0 * (67 * Real.exp (-(m : ℝ) * c_decay)) :=
              mul_le_mul_of_nonneg_left hBi_dec hK0_nn
          _ ≤ K_0 * (67 * ((m : ℝ) * Real.exp (-(m : ℝ) * c_decay))) := by
              have h1m : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
              have hmul_m :
                  Real.exp (-(m : ℝ) * c_decay) ≤ (m : ℝ) * Real.exp (-(m : ℝ) * c_decay) :=
                le_mul_of_one_le_left (Real.exp_nonneg _) h1m
              gcongr
          _ ≤ K_0 * (67 * ((2 / c_decay) * Real.exp (-(m : ℝ) * c_exp))) := by gcongr
          _ = _ := by ring
      calc (m : ℝ)⁻¹ * (K_S * ∫ q in B i, ‖q.2.1‖ ^ 2 ∂μ_prod) +
            (m : ℝ)⁻¹ * (K_Z * ∫ q in B i, ‖q.2.2‖ ^ 2 ∂μ_prod) +
            (m : ℝ)⁻¹ * ((m : ℝ) * K_0 * μ_prod.real (B i))
          ≤ (K_S * (4 * σ ^ 2 * (1 + Real.log 2)) * 67 + K_S * (4 * σ ^ 2)) *
              Real.exp (-(m : ℝ) * c_exp) +
            (K_Z * (4 * (1 : ℝ) ^ 2 * (1 + Real.log 2)) * 67 + K_Z * (4 * (1 : ℝ) ^ 2)) *
              Real.exp (-(m : ℝ) * c_exp) +
            K_0 * (2 / c_decay) * 67 * Real.exp (-(m : ℝ) * c_exp) := by gcongr
        _ = C_mse * Real.exp (-(m : ℝ) * c_exp) := by dsimp only [C_mse]; ring
    calc (m : ℝ)⁻¹ * ((A : ℝ)⁻¹ * ∑ i : Fin A, ∫ q in B i, env q.2 ∂μ_prod)
        = (A : ℝ)⁻¹ * ∑ i : Fin A, ((m : ℝ)⁻¹ * ∫ q in B i, env q.2 ∂μ_prod) := by
          rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (A : ℝ)⁻¹ * ∑ _ : Fin A, (C_mse * Real.exp (-(m : ℝ) * c_exp)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hBi_bound i)
            (inv_nonneg.mpr (Nat.cast_nonneg A))
      _ = C_mse * Real.exp (-(m : ℝ) * c_exp) * ((A : ℝ)⁻¹ * ∑ _ : Fin A, (1 : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = C_mse * Real.exp (-(m : ℝ) * c_exp) := by rw [hA_avg_one, mul_one]
  let d₁ := 3 * (67 * Real.exp (-(m : ℝ) * c_exp))
  let d₂ := 3 * ((C_mse + 1) * Real.exp (-(m : ℝ) * c_exp))
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; positivity
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; positivity
  let g : CodebookSpace m A L → ℝ := fun C ↦ f₁ C / d₁ + f₂ C / d₂
  have hg_int : Integrable g μ_CB := (hf₁_int.div_const d₁).add (hf₂_int.div_const d₂)
  obtain ⟨C₀, hC₀⟩ := exists_le_integral hg_int
  have hg_le1 : g C₀ ≤ 1 := by
    have hint_g : ∫ C, g C ∂μ_CB = (∫ C, f₁ C ∂μ_CB) / d₁ + (∫ C, f₂ C ∂μ_CB) / d₂ := by
      dsimp only [g]; rw [integral_add (hf₁_int.div_const d₁) (hf₂_int.div_const d₂),
        integral_div, integral_div]
    have h1 : (∫ C, f₁ C ∂μ_CB) / d₁ ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hd₁_pos (by norm_num)]
      dsimp only [d₁]; linarith [hf₁_exp]
    have h2 : (∫ C, f₂ C ∂μ_CB) / d₂ ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hd₂_pos (by norm_num)]
      dsimp only [d₂]
      have hexp_pos : 0 < Real.exp (-(m : ℝ) * c_exp) := Real.exp_pos _
      linarith [hf₂_exp]
    linarith [hC₀, hint_g]
  have hf₁_C₀ : f₁ C₀ ≤ 201 * Real.exp (-(m : ℝ) * c_exp) := by
    have hdiv : f₁ C₀ / d₁ ≤ 1 := by
      linarith [div_nonneg (hf₂_nn C₀) hd₂_pos.le]
    have hmul := (div_le_one hd₁_pos).mp hdiv
    dsimp only [d₁] at hmul; linarith
  have hf₂_C₀ : f₂ C₀ ≤ 3 * (C_mse + 1) * Real.exp (-(m : ℝ) * c_exp) := by
    have hdiv : f₂ C₀ / d₂ ≤ 1 := by
      linarith [div_nonneg (hf₁_nn C₀) hd₁_pos.le]
    have hmul := (div_le_one hd₂_pos).mp hdiv
    dsimp only [d₂] at hmul; linarith
  let enc₀ := dpcEnc m A L σ P_lin p α δ_enc C₀
  let dec₀ := dpcDec m A L σ P_lin p α δ_Z hp.le C₀
  have henc₀ : Measurable enc₀ := measurable_dpcEnc m A L σ P_lin p α δ_enc C₀
  have hdec₀ : Measurable dec₀ := measurable_dpcDec m A L σ P_lin p α δ_Z hp.le C₀
  have hint_mse : Integrable (fun ω ↦ ‖modifiedHostRV enc₀ ω - decodedHostRV enc₀ dec₀ ω‖ ^ 2)
      (experimentMeasure m A σ) := by
    have hmeas_diff : Measurable
        (fun ω ↦ ‖modifiedHostRV enc₀ ω - decodedHostRV enc₀ dec₀ ω‖ ^ 2) :=
      (continuous_norm.measurable.comp
        ((measurable_modifiedHostRV henc₀).sub (measurable_decodedHostRV henc₀ hdec₀))).pow_const 2
    have hint_dom : Integrable
        (fun ω : (Fin A × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          env (ω.1.2, ω.2)) (experimentMeasure m A σ) := by
      have hmp := (measurePreserving_experimentAssoc m A σ).symm
      have hcomp : (fun ω : (Fin A × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
          env (ω.1.2, ω.2)) =
          (fun x : Fin A × (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ env x.2) ∘
            MeasurableEquiv.prodAssoc := rfl
      rw [hcomp, ← hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding]
      exact hint_env.comp_snd (PMF.uniformFintype (Fin A)).toMeasure
    refine hint_dom.mono' hmeas_diff.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact dpc_pointwise_mse_envelope hp hδ_enc1 hδZ1 C₀ ω.1.1 ω.1.2 ω.2
  refine ⟨C₀, henc₀, hdec₀, ?_,
    fun i ↦ dpcEnc_msgAvgPowerENNReal_le hσ hPlin hp.le hδ_enc hslack C₀ i, ?_, ?_⟩
  · exact hint_mse
  · rw [errorProb_eq_avg_condErr m A σ henc₀ hdec₀]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg A))).trans hf₁_C₀
    rw [condErr_def]
    have hsub_i : {sz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
        (dec₀ (enc₀ (i, sz.1) + sz.2)).1 ≠ i} ⊆ Prod.mk C₀ ⁻¹' B i := by
      intro sz hsz hgood
      exact hsz (goodEvent_consequences hσ hp hδ_enc hδ_Z hδ_le hδZ1 hgood).1
    have hmeas_sec : MeasurableSet (Prod.mk C₀ ⁻¹' B i) := measurable_prodMk_left (hB_meas i)
    calc μ_SZ.real {sz | (dec₀ (enc₀ (i, sz.1) + sz.2)).1 ≠ i}
        ≤ μ_SZ.real (Prod.mk C₀ ⁻¹' B i) := measureReal_mono hsub_i
      _ = ∫ sz, (B i).indicator (fun _ ↦ (1 : ℝ)) (C₀, sz) ∂μ_SZ := by
          have h1 : (fun sz ↦ (B i).indicator (fun _ ↦ (1 : ℝ)) (C₀, sz)) =
              (Prod.mk C₀ ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) := by
            ext sz; by_cases h : (C₀, sz) ∈ B i <;> simp [h]
          rw [h1, integral_indicator hmeas_sec, setIntegral_const, smul_eq_mul, mul_one]
  · rw [blockMSE_eq_avg_condDist m A σ hint_mse]
    let D₀ := dpcDistortion σ P_lin p α + scaleKDist σ P_lin p α * δ_Z
    have hD₀_nn : 0 ≤ D₀ := add_nonneg (dpcDistortion_nonneg hp.le α)
      (mul_nonneg (scaleKDist_pos σ P_lin p α).le hδ_Z.le)
    have hcond_le : ∀ i : Fin A, condDist m A σ enc₀ dec₀ i ≤
        D₀ + (m : ℝ)⁻¹ * ∫ sz, (B i).indicator (fun q ↦ env q.2) (C₀, sz) ∂μ_SZ := by
      intro i
      rw [condDist_def]
      have hpt : ∀ sz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
          ‖enc₀ (i, sz.1) - (dec₀ (enc₀ (i, sz.1) + sz.2)).2‖ ^ 2 ≤
            (m : ℝ) * D₀ + (B i).indicator (fun q ↦ env q.2) (C₀, sz) := by
        intro sz
        by_cases hgood : GoodEvent m A L σ P_lin p α δ_enc δ_Z hp.le i (C₀, sz)
        · have hnotB : (C₀, sz) ∉ B i := fun h ↦ h hgood
          rw [Set.indicator_of_notMem hnotB, add_zero]
          exact (goodEvent_consequences hσ hp hδ_enc hδ_Z hδ_le hδZ1 hgood).2
        · have hinB : (C₀, sz) ∈ B i := hgood
          rw [Set.indicator_of_mem hinB]
          linarith [dpc_pointwise_mse_envelope (σ := σ) (P_lin := P_lin) (α := α)
              hp hδ_enc1 hδZ1 C₀ i sz.1 sz.2,
            show 0 ≤ (m : ℝ) * D₀ by positivity]
      have hint_lhs : Integrable (fun sz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          ‖enc₀ (i, sz.1) - (dec₀ (enc₀ (i, sz.1) + sz.2)).2‖ ^ 2) μ_SZ := by
        have hmeas_l : Measurable (fun sz : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            ‖enc₀ (i, sz.1) - (dec₀ (enc₀ (i, sz.1) + sz.2)).2‖ ^ 2) :=
          (continuous_norm.measurable.comp
            ((henc₀.comp (measurable_const.prodMk measurable_fst)).sub
              (measurable_snd.comp (hdec₀.comp
                ((henc₀.comp (measurable_const.prodMk measurable_fst)).add measurable_snd)))))
            |>.pow_const 2
        refine hint_env.mono' hmeas_l.aestronglyMeasurable (Eventually.of_forall fun sz ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact dpc_pointwise_mse_envelope hp hδ_enc1 hδZ1 C₀ i sz.1 sz.2
      have hint_ind : Integrable (fun sz ↦ (B i).indicator (fun q ↦ env q.2) (C₀, sz)) μ_SZ := by
        have heq : (fun sz ↦ (B i).indicator (fun q ↦ env q.2) (C₀, sz)) =
            (Prod.mk C₀ ⁻¹' B i).indicator env := by
          ext sz; by_cases h : (C₀, sz) ∈ B i <;> simp [h]
        rw [heq]; exact hint_env.indicator (measurable_prodMk_left (hB_meas i))
      have hint_rhs :
          Integrable (fun sz ↦ (m : ℝ) * D₀ + (B i).indicator (fun q ↦ env q.2) (C₀, sz)) μ_SZ :=
        (integrable_const ((m : ℝ) * D₀)).add hint_ind
      calc (m : ℝ)⁻¹ * ∫ sz, ‖enc₀ (i, sz.1) - (dec₀ (enc₀ (i, sz.1) + sz.2)).2‖ ^ 2 ∂μ_SZ
          ≤ (m : ℝ)⁻¹ *
              ∫ sz, ((m : ℝ) * D₀ + (B i).indicator (fun q ↦ env q.2) (C₀, sz)) ∂μ_SZ := by
            gcongr
            exact hpt
        _ = (m : ℝ)⁻¹ *
              ((m : ℝ) * D₀ + ∫ sz, (B i).indicator (fun q ↦ env q.2) (C₀, sz) ∂μ_SZ) := by
            rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ = D₀ + (m : ℝ)⁻¹ * ∫ sz, (B i).indicator (fun q ↦ env q.2) (C₀, sz) ∂μ_SZ := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    calc (A : ℝ)⁻¹ * ∑ i : Fin A, condDist m A σ enc₀ dec₀ i
        ≤ (A : ℝ)⁻¹ * ∑ i : Fin A,
            (D₀ + (m : ℝ)⁻¹ * ∫ sz, (B i).indicator (fun q ↦ env q.2) (C₀, sz) ∂μ_SZ) := by
          gcongr with i _; exact hcond_le i
      _ = D₀ * ((A : ℝ)⁻¹ * ∑ _ : Fin A, (1 : ℝ)) + f₂ C₀ := by
          dsimp only [f₂]
          rw [Finset.sum_add_distrib, mul_add]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ = D₀ + f₂ C₀ := by rw [hA_avg_one, mul_one]
      _ ≤ D₀ + 3 * (C_mse + 1) * Real.exp (-(m : ℝ) * c_exp) := by linarith

end CodebookExistence

end Papers.arxiv_1003_0520
