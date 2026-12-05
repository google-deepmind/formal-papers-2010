module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre J. Chorin, Matthias Morzfeld,
   Xuemin Tu, "Implicit particle filters for data assimilation", arXiv:1005.4002 (v1),
   https://arxiv.org/abs/1005.4002. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_4002.Framework

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Two-Step Sparse-Observation Joint Implicit Sampling

This module formalizes the sparse-observation construction in Section 4 (*"Backward sampling and
sparse observations"*, `CMT10.tex`, lines 439–450) of Chorin, Morzfeld, and Tu, *Implicit particle
filters for data assimilation* (`arXiv:1005.4002v1`), under standard Lean axioms:

1. **`2m`-dimensional block splitting and Gaussian reference decomposition**: coordinate projections
   `twoStepFst`, `twoStepSnd`, concatenation `joinTwoStep`, continuous linear equivalence
   `splitTwoStepCLE`, measurable equivalence `splitTwoStepEquiv`, Euclidean norm decomposition
   `norm_sq_splitTwoStep`, Lebesgue volume preservation `measurePreserving_splitTwoStepEquiv`, and
   independent `m`-dimensional standard Gaussian splitting `map_stdRefMeasure_splitTwoStepEquiv`.
2. **Joint two-step sparse-observation potential and unbiased implicit sampling**: unnormalized
   joint density `sparseTwoStepUnnormPDF`, log-potential `sparseTwoStepPotential`, normalized
   conditional density `sparseTwoStepCondPDF`, Fubini partition-function identity
   `integral_sparseTwoStepUnnormPDF_eq_double`, self-normalized implicit-sampling unbiasedness
   `selfNormalized_sparseTwoStepPotential_eq`, and concrete Euler–Maruyama / Gaussian observation
   positivity and integrability (`sparseTwoStepUnnormPDF_euler_pos_and_integrable`).

## Main declarations

* `twoStepFst`, `twoStepSnd`, `joinTwoStep`, `splitTwoStepCLE`, `splitTwoStepEquiv`: block
  decomposition of `EuclideanSpace ℝ (Fin (m + m))` into `ℝ^m × ℝ^m`.
* `norm_sq_splitTwoStep`, `measurePreserving_splitTwoStepEquiv`,
  `map_stdRefMeasure_splitTwoStepEquiv`: norm, volume, and Gaussian reference splitting.
* `sparseTwoStepUnnormPDF`, `sparseTwoStepPotential`, `sparseTwoStepCondPDF`,
  `integral_sparseTwoStepUnnormPDF_eq_double`, `selfNormalized_sparseTwoStepPotential_eq`,
  `sparseTwoStepUnnormPDF_euler_pos_and_integrable`: two-step joint sparse-observation implicit
  sampling and Euler–Maruyama instantiation.

## Source correspondence

* `CMT10.tex` (`arXiv:1005.4002v1`), Section 4 (lines 439–450).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_1005_4002

/-! ### Section 1: `2m`-Dimensional Coordinate Splitting and Gaussian Reference Decomposition -/

section TwoStepSplitting

/-- First `m`-dimensional state block `x^n` extracted from a concatenated vector
`z = (x^n, x^{n+1}) ∈ ℝ^{m + m}`. -/
def twoStepFst {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ z (Fin.castAdd m i)

theorem twoStepFst_def {m : ℕ} :
    twoStepFst (m := m) =
      fun z : EuclideanSpace ℝ (Fin (m + m)) ↦ WithLp.toLp 2 fun i : Fin m ↦ z (Fin.castAdd m i) :=
  by rfl

@[simp, grind =]
theorem twoStepFst_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    twoStepFst z i = z (Fin.castAdd m i) := by rfl

/-- Second `m`-dimensional state block `x^{n+1}` extracted from a concatenated vector
`z = (x^n, x^{n+1}) ∈ ℝ^{m + m}`. -/
def twoStepSnd {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ z (Fin.natAdd m i)

theorem twoStepSnd_def {m : ℕ} :
    twoStepSnd (m := m) =
      fun z : EuclideanSpace ℝ (Fin (m + m)) ↦ WithLp.toLp 2 fun i : Fin m ↦ z (Fin.natAdd m i) :=
  by rfl

@[simp, grind =]
theorem twoStepSnd_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    twoStepSnd z i = z (Fin.natAdd m i) := by rfl

/-- Concatenation `joinTwoStep xCurr xNext ∈ ℝ^{m + m}` of consecutive state blocks
`(x^n, x^{n+1}) ∈ ℝ^m × ℝ^m`. -/
def joinTwoStep {m : ℕ} (xCurr xNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + m)) :=
  WithLp.toLp 2 (Fin.addCases xCurr.ofLp xNext.ofLp)

theorem joinTwoStep_def {m : ℕ} :
    joinTwoStep (m := m) =
      fun xCurr xNext ↦ WithLp.toLp 2 (Fin.addCases xCurr.ofLp xNext.ofLp) := by rfl

@[simp, grind =]
theorem joinTwoStep_apply_castAdd {m : ℕ} (xCurr xNext : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    joinTwoStep xCurr xNext (Fin.castAdd m i) = xCurr i := by
  simp [joinTwoStep_def]

@[simp, grind =]
theorem joinTwoStep_apply_natAdd {m : ℕ} (xCurr xNext : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    joinTwoStep xCurr xNext (Fin.natAdd m i) = xNext i := by
  change Fin.addCases xCurr.ofLp xNext.ofLp (Fin.natAdd m i) = xNext.ofLp i
  exact Fin.addCases_right i

@[simp, grind =]
theorem twoStepFst_joinTwoStep {m : ℕ} (xCurr xNext : EuclideanSpace ℝ (Fin m)) :
    twoStepFst (joinTwoStep xCurr xNext) = xCurr := by
  ext i; simp

@[simp, grind =]
theorem twoStepSnd_joinTwoStep {m : ℕ} (xCurr xNext : EuclideanSpace ℝ (Fin m)) :
    twoStepSnd (joinTwoStep xCurr xNext) = xNext := by
  ext i; simp

@[simp, grind =]
theorem joinTwoStep_twoStepFst_twoStepSnd {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) :
    joinTwoStep (twoStepFst z) (twoStepSnd z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp
  · rw [joinTwoStep_apply_natAdd, twoStepSnd_apply]

/-- Continuous linear equivalence splitting `ℝ^{m + m}` into `ℝ^m × ℝ^m`. -/
def splitTwoStepCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (twoStepFst z, twoStepSnd z)
      invFun := fun p ↦ joinTwoStep p.1 p.2
      left_inv := joinTwoStep_twoStepFst_twoStepSnd
      right_inv := fun p ↦ by ext i <;> simp
      map_add' := fun z₁ z₂ ↦ by ext i <;> simp
      map_smul' := fun c z ↦ by ext i <;> simp }

/-- Measurable equivalence splitting `ℝ^{m + m}` into `ℝ^m × ℝ^m`. -/
def splitTwoStepEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + m)) ≃ᵐ EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) where
  toFun z := (twoStepFst z, twoStepSnd z)
  invFun p := joinTwoStep p.1 p.2
  left_inv := joinTwoStep_twoStepFst_twoStepSnd
  right_inv p := by ext i <;> simp
  measurable_toFun := (splitTwoStepCLE m).continuous.measurable
  measurable_invFun := (splitTwoStepCLE m).symm.continuous.measurable

@[simp, grind =]
theorem splitTwoStepEquiv_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) :
    splitTwoStepEquiv m z = (twoStepFst z, twoStepSnd z) := by rfl

@[simp, grind =]
theorem splitTwoStepEquiv_symm_apply {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    (splitTwoStepEquiv m).symm p = joinTwoStep p.1 p.2 := by rfl

/-- Pythagorean Euclidean norm decomposition `‖z‖² = ‖twoStepFst z‖² + ‖twoStepSnd z‖²`. -/
theorem norm_sq_splitTwoStep {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + m))) :
    ‖z‖ ^ 2 = ‖twoStepFst z‖ ^ 2 + ‖twoStepSnd z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  rfl

private lemma measurePreserving_finAddArrow (m : ℕ) :
    MeasurePreserving
      (fun f : Fin (m + m) → ℝ ↦ (fun i : Fin m ↦ f (Fin.castAdd m i),
        fun i : Fin m ↦ f (Fin.natAdd m i)))
      (volume : Measure (Fin (m + m) → ℝ))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → ℝ))) := by
  let g : (Fin (m + m) → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun f ↦ (fun i ↦ f (Fin.castAdd m i), fun i ↦ f (Fin.natAdd m i))
  let gInv : (Fin m → ℝ) × (Fin m → ℝ) → (Fin (m + m) → ℝ) :=
    fun p ↦ Fin.addCases p.1 p.2
  have hgMeas : Measurable g :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hgInvMeas : Measurable gInv := Measurable.of_eval fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · have hEq : (fun c : (Fin m → ℝ) × (Fin m → ℝ) ↦ gInv c (Fin.castAdd m i)) =
          fun c ↦ c.1 i := funext fun c ↦ by simp [gInv, Fin.addCases]
      rw [hEq]; exact (measurable_pi_apply i).comp measurable_fst
    · have hEq : (fun c : (Fin m → ℝ) × (Fin m → ℝ) ↦ gInv c (Fin.natAdd m i)) =
          fun c ↦ c.2 i := funext fun c ↦ by simp [gInv, Fin.addCases]
      rw [hEq]; exact (measurable_pi_apply i).comp measurable_snd
  have hMapInv : ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → ℝ))).map gInv =
      (volume : Measure (Fin (m + m) → ℝ)) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hgInvMeas (MeasurableSet.univ_pi hs)]
    have hPre : gInv ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun i : Fin m ↦ s (Fin.castAdd m i)) ×ˢ
          (Set.univ.pi fun i : Fin m ↦ s (Fin.natAdd m i)) := by
      ext p
      simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left, gInv]
      constructor
      · intro hp
        exact ⟨fun i ↦ by simpa [Fin.addCases] using hp (Fin.castAdd m i),
          fun i ↦ by simpa [Fin.addCases] using hp (Fin.natAdd m i)⟩
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
        · simpa [Fin.addCases] using h1 i
        · simpa [Fin.addCases] using h2 i
    rw [hPre, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
    exact (Fin.prod_univ_add fun k ↦ (volume : Measure ℝ) (s k)).symm
  refine ⟨hgMeas, ?_⟩
  have hCompId : g ∘ gInv = id := by
    ext p i <;> simp [g, gInv, Fin.addCases]
  rw [← hMapInv, Measure.map_map hgMeas hgInvMeas, hCompId, Measure.map_id]

private lemma measurePreserving_toLp_prod (m : ℕ) :
    MeasurePreserving
      (Prod.map (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → ℝ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  (PiLp.volume_preserving_toLp (Fin m)).prod (PiLp.volume_preserving_toLp (Fin m))

private lemma measurePreserving_ofLp_fin (n : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) volume volume := by
  have hMeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    Measurable.of_eval fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  refine ⟨hMeas, ?_⟩
  have hId : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ∘ WithLp.toLp 2 = id :=
    funext fun _ ↦ rfl
  rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq,
    Measure.map_map hMeas (PiLp.volume_preserving_toLp (Fin n)).measurable, hId, Measure.map_id]

/-- Splitting `ℝ^{m + m}` into `ℝ^m × ℝ^m` preserves Lebesgue volume. -/
theorem measurePreserving_splitTwoStepEquiv (m : ℕ) :
    MeasurePreserving (splitTwoStepEquiv m) volume (volume.prod volume) := by
  refine ((measurePreserving_toLp_prod m).comp
    ((measurePreserving_finAddArrow m).comp (measurePreserving_ofLp_fin (m + m)))).congr
      (splitTwoStepEquiv m).measurable (Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, splitTwoStepEquiv_apply, twoStepFst_def, twoStepSnd_def,
    Prod.map_apply]

private lemma withDensity_prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) := by
  have hfg : Measurable (fun p : α × β ↦ f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hfg.indicator hs).aemeasurable]
  have hInner : ∀ x : α,
      (ν.withDensity g) (Prod.mk x ⁻¹' s) = ∫⁻ y, (Prod.mk x ⁻¹' s).indicator g y ∂ν := fun x ↦ by
    rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
  have hSliceMeas : Measurable (fun x : α ↦ ∫⁻ y, (Prod.mk x ⁻¹' s).indicator g y ∂ν) := by
    have hEq : (fun x : α ↦ ∫⁻ y, (Prod.mk x ⁻¹' s).indicator g y ∂ν) =
        fun x : α ↦ ∫⁻ y, (s.indicator (fun p : α × β ↦ g p.2)) (x, y) ∂ν :=
      funext fun x ↦ lintegral_congr fun y ↦ by by_cases h : (x, y) ∈ s <;> simp [h]
    rw [hEq]
    exact Measurable.lintegral_prod_right' ((hg.comp measurable_snd).indicator hs)
  simp_rw [hInner]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hSliceMeas]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (hg.indicator (hs.preimage measurable_prodMk_left))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : (x, y) ∈ s
  · have hy' : y ∈ Prod.mk x ⁻¹' s := hy
    simp [hy, hy']
  · have hy' : y ∉ Prod.mk x ⁻¹' s := hy
    simp [hy, hy']

/-- Under `splitTwoStepEquiv m`, the `2m`-dimensional standard Gaussian reference measure pushes
forward to the product of two independent `m`-dimensional standard Gaussian reference measures. -/
theorem map_stdRefMeasure_splitTwoStepEquiv (m : ℕ) :
    (stdRefMeasure (m + m)).map (splitTwoStepEquiv m) =
      (stdRefMeasure m).prod (stdRefMeasure m) := by
  let f1 : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  let f2 : EuclideanSpace ℝ (Fin (m + m)) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-((m + m : ℕ) : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))
  have hf1Meas : Measurable f1 := by dsimp [f1]; fun_prop
  have hStd1 : stdRefMeasure m = volume.withDensity f1 := by
    rw [stdRefMeasure_def, TauCeti.Probability.stdGaussian_eq_withDensity]
    simp only [Fintype.card_fin]
    rfl
  have hStd2 : stdRefMeasure (m + m) = volume.withDensity f2 := by
    rw [stdRefMeasure_def, TauCeti.Probability.stdGaussian_eq_withDensity]
    simp only [Fintype.card_fin]
    rfl
  have hDens : ∀ z : EuclideanSpace ℝ (Fin (m + m)),
      f2 z = f1 (twoStepFst z) * f1 (twoStepSnd z) := by
    intro z
    dsimp only [f1, f2]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [norm_sq_splitTwoStep z, Nat.cast_add]
    have hPow : (2 * Real.pi) ^ (-((m : ℝ) + (m : ℝ)) / 2) =
        (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hExp : Real.exp (-(‖twoStepFst z‖ ^ 2 + ‖twoStepSnd z‖ ^ 2) / 2) =
        Real.exp (-‖twoStepFst z‖ ^ 2 / 2) * Real.exp (-‖twoStepSnd z‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hPow, hExp]; ring
  rw [hStd1, hStd2, withDensity_prod_withDensity volume volume hf1Meas hf1Meas,
    ← Measure.volume_eq_prod]
  have hProdMeas : Measurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      f1 p.1 * f1 p.2) := (hf1Meas.comp measurable_fst).mul (hf1Meas.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply (splitTwoStepEquiv m).measurable hs,
    withDensity_apply _ ((splitTwoStepEquiv m).measurable hs), withDensity_apply _ hs]
  have hMap := setLIntegral_map (μ := volume) hs hProdMeas (splitTwoStepEquiv m).measurable
  rw [(measurePreserving_splitTwoStepEquiv m).map_eq, ← Measure.volume_eq_prod] at hMap
  rw [hMap]
  refine setLIntegral_congr_fun ((splitTwoStepEquiv m).measurable hs) (fun z _ ↦ ?_)
  simp only [splitTwoStepEquiv_apply, hDens z]

end TwoStepSplitting

/-! ### Section 2: Joint Two-Step Sparse-Observation Potential & Unbiased Sampling -/

section SparseTwoStep

variable {m : ℕ} {βNext : Type*}

/-- Unnormalized two-step joint conditional density
`P(x^n | x^{n-1}) * P(x^{n+1} | x^n) * P(b^{n+1} | x^{n+1})` for `z = (x^n, x^{n+1}) ∈ ℝ^{m + m}`
when an observation `b^{n+1}` arrives at `t^{n+1}` with no observation at `t^n` (line 446). -/
def sparseTwoStepUnnormPDF
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) : ℝ :=
  pTransPrev xPrev (twoStepFst z) *
    pTransNext (twoStepFst z) (twoStepSnd z) *
    pObsNext (twoStepSnd z) bNext

theorem sparseTwoStepUnnormPDF_def
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext) :
    sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext =
      fun z ↦ pTransPrev xPrev (twoStepFst z) *
        pTransNext (twoStepFst z) (twoStepSnd z) *
        pObsNext (twoStepSnd z) bNext := by rfl

@[simp, grind =]
theorem sparseTwoStepUnnormPDF_apply
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) :
    sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z =
      pTransPrev xPrev (twoStepFst z) *
        pTransNext (twoStepFst z) (twoStepSnd z) *
        pObsNext (twoStepSnd z) bNext := by rfl

/-- Two-step sparse-observation negative log-potential `F(z) = -log P_unnorm(z)` on `ℝ^{m + m}`
(line 446). -/
def sparseTwoStepPotential
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) : ℝ :=
  -Real.log (sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z)

theorem sparseTwoStepPotential_def
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext) :
    sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext =
      fun z ↦ -Real.log (sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z) :=
  by rfl

@[simp, grind =]
theorem sparseTwoStepPotential_apply
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) :
    sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext z =
      -Real.log (sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z) := by rfl

/-- Normalized joint two-step conditional density `P(x^n, x^{n+1} | x^{n-1}, b^{n+1})` on
`ℝ^{m + m}`. -/
def sparseTwoStepCondPDF
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) : ℝ :=
  sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z /
    ∫ w, sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext w

theorem sparseTwoStepCondPDF_def
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext) :
    sparseTwoStepCondPDF pTransPrev pTransNext pObsNext xPrev bNext =
      fun z ↦ sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z /
        ∫ w, sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext w := by rfl

@[simp, grind =]
theorem sparseTwoStepCondPDF_apply
    (pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin m)) (bNext : βNext)
    (z : EuclideanSpace ℝ (Fin (m + m))) :
    sparseTwoStepCondPDF pTransPrev pTransNext pObsNext xPrev bNext z =
      sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z /
        ∫ w, sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext w := by rfl

/-- When all transition and observation densities are strictly positive, `sparseTwoStepUnnormPDF`
is strictly positive and `exp(-sparseTwoStepPotential z) = sparseTwoStepUnnormPDF z`. -/
theorem exp_neg_sparseTwoStepPotential
    {pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bNext : βNext}
    {z : EuclideanSpace ℝ (Fin (m + m))}
    (hPrev : 0 < pTransPrev xPrev (twoStepFst z))
    (hNext : 0 < pTransNext (twoStepFst z) (twoStepSnd z))
    (hObs : 0 < pObsNext (twoStepSnd z) bNext) :
    0 < sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z ∧
      Real.exp (-sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext z) =
        sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z := by
  have hPos : 0 < sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z := by
    rw [sparseTwoStepUnnormPDF_apply]; positivity
  refine ⟨hPos, ?_⟩
  rw [sparseTwoStepPotential_apply, neg_neg, Real.exp_log hPos]

/-- Fubini partition-function identity for the two-step sparse-observation joint density:
integrating `sparseTwoStepUnnormPDF` over `ℝ^{m + m}` equals the iterated integral over `x^n ∈ ℝ^m`
and `x^{n+1} ∈ ℝ^m`. -/
theorem integral_sparseTwoStepUnnormPDF_eq_double
    {pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bNext : βNext}
    (hInt : Integrable (sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext) volume) :
    ∫ z, sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z =
      ∫ xCurr, pTransPrev xPrev xCurr *
        ∫ xNext, pTransNext xCurr xNext * pObsNext xNext bNext := by
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    pTransPrev xPrev p.1 * pTransNext p.1 p.2 * pObsNext p.2 bNext
  have hComp : g ∘ splitTwoStepEquiv m =
      sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext := by
    ext z; simp [g]
  have hIntProd : Integrable g (volume.prod volume) := by
    rw [← (measurePreserving_splitTwoStepEquiv m).integrable_comp_emb
      (splitTwoStepEquiv m).measurableEmbedding, hComp]
    exact hInt
  calc ∫ z, sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z
      = ∫ z, g (splitTwoStepEquiv m z) := by simp [g]
    _ = ∫ p, g p ∂(volume.prod volume) :=
        (measurePreserving_splitTwoStepEquiv m).integral_comp
          (splitTwoStepEquiv m).measurableEmbedding g
    _ = ∫ xCurr, ∫ xNext, g (xCurr, xNext) := integral_prod g hIntProd
    _ = ∫ xCurr, pTransPrev xPrev xCurr *
          ∫ xNext, pTransNext xCurr xNext * pObsNext xNext bNext := by
        refine integral_congr_ae (Eventually.of_forall fun xCurr ↦ ?_)
        simp_rw [g, mul_assoc]
        rw [integral_const_mul]

/-- Exact self-normalized implicit-sampling unbiasedness for two-step sparse observations: any
`2m`-dimensional `IsImplicitSampleMap` solving `sparseTwoStepPotential (X ξ) - φ(ξ) = ‖ξ‖² / 2`
under `stdRefMeasure (m + m)` produces exact expectations against `sparseTwoStepCondPDF`
(lines 446–447). -/
theorem selfNormalized_sparseTwoStepPotential_eq
    {pTransPrev : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pTransNext : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {pObsNext : EuclideanSpace ℝ (Fin m) → βNext → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin m)} {bNext : βNext}
    {φ : EuclideanSpace ℝ (Fin (m + m)) → ℝ}
    {X : EuclideanSpace ℝ (Fin (m + m)) → EuclideanSpace ℝ (Fin (m + m))}
    {U : Set (EuclideanSpace ℝ (Fin (m + m)))}
    (hPrev : ∀ xCurr, 0 < pTransPrev xPrev xCurr)
    (hNext : ∀ xCurr xNext, 0 < pTransNext xCurr xNext)
    (hObs : ∀ xNext, 0 < pObsNext xNext bNext)
    (hInt : Integrable (sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext) volume)
    (hX : IsImplicitSampleMap
      (sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext) φ X U)
    (ψ : EuclideanSpace ℝ (Fin (m + m)) → ℝ) :
    0 < ∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure (m + m)) ∧
      (∫ ξ, ψ (X ξ) * implicitWeight φ X ξ ∂(stdRefMeasure (m + m))) /
          (∫ ξ, implicitWeight φ X ξ ∂(stdRefMeasure (m + m))) =
        ∫ z, ψ z * sparseTwoStepCondPDF pTransPrev pTransNext pObsNext xPrev bNext z := by
  have hExpEq : (fun z ↦ Real.exp
      (-sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext z)) =
      sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext :=
    funext fun z ↦ (exp_neg_sparseTwoStepPotential
      (hPrev (twoStepFst z)) (hNext (twoStepFst z) (twoStepSnd z)) (hObs (twoStepSnd z))).2
  have hIntExp : Integrable (fun z ↦ Real.exp
      (-sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext z)) volume :=
    hExpEq ▸ hInt
  obtain ⟨hWPos, hRatio⟩ := selfNormalized_implicitWeight_eq hX hIntExp ψ
  refine ⟨hWPos, ?_⟩
  have hNumEq : (fun z ↦ ψ z * Real.exp
      (-sparseTwoStepPotential pTransPrev pTransNext pObsNext xPrev bNext z)) =
      fun z ↦ ψ z * sparseTwoStepUnnormPDF pTransPrev pTransNext pObsNext xPrev bNext z :=
    funext fun z ↦ by rw [congr_fun hExpEq z]
  rw [hRatio, hNumEq, hExpEq]
  simp_rw [sparseTwoStepCondPDF_apply, ← mul_div_assoc, integral_div]

private lemma multivariateGaussianPDFReal_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hQuadNonneg : 0 ≤ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    have hPosSemidef := hS.inv.posSemidef.re_dotProduct_nonneg (x - μ).ofLp
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hPosSemidef
  have hExpLe : Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hPrefNonneg :
      0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  nlinarith

private lemma eulerTransitionPDF_le_of_gMin
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    {δ t : ℝ} (hδ : 0 < δ) {gMin : ℝ} (hgMinPos : 0 < gMin)
    (hgMin : ∀ x i, gMin ≤ |gDiag x t i|)
    (x xNext : EuclideanSpace ℝ (Fin m)) :
    eulerTransitionPDF f gDiag δ t x xNext ≤ (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := by
  have hgNe : ∀ i, gDiag x t i ≠ 0 := fun i h0 ↦ by
    have hle := hgMin x i; rw [h0, abs_zero] at hle; linarith
  have hDetGe : (δ * gMin ^ 2) ^ m ≤ (eulerTransitionCov gDiag δ t x).det := by
    rw [eulerTransitionCov_def, Matrix.det_diagonal]
    calc (δ * gMin ^ 2) ^ m
        = ∏ _ ∈ (Finset.univ : Finset (Fin m)), δ * gMin ^ 2 := by simp
      _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin m)), δ * (gDiag x t i) ^ 2 := by
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have hSq : gMin ^ 2 ≤ (gDiag x t a) ^ 2 := by
                nlinarith [hgMin x a, abs_nonneg (gDiag x t a), sq_abs (gDiag x t a)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hSq hδ.le) ih
                (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hDetPowLe : ((eulerTransitionCov gDiag δ t x).det) ^ (-(1 : ℝ) / 2) ≤
      ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hDetGe (by norm_num)
  have hPrefEq : (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast (δ * gMin ^ 2) m, ← Real.rpow_mul (by positivity),
      show (m : ℝ) * (-(1 : ℝ) / 2) = -(m : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  calc eulerTransitionPDF f gDiag δ t x xNext
      ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
          ((eulerTransitionCov gDiag δ t x).det) ^ (-(1 : ℝ) / 2) := by
        rw [eulerTransitionPDF_apply]
        exact multivariateGaussianPDFReal_le_const _ (posDef_eulerTransitionCov hδ hgNe) xNext
    _ ≤ (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((δ * gMin ^ 2) ^ m) ^ (-(1 : ℝ) / 2) := by
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left hDetPowLe (Real.rpow_nonneg (by positivity) _)
    _ = (2 * Real.pi * δ * gMin ^ 2) ^ (-(m : ℝ) / 2) := hPrefEq

private lemma continuous_obsGaussianPDF_fst {k l : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) (hContH : Continuous h)
    (G : Matrix (Fin k) (Fin l) ℝ) (b : EuclideanSpace ℝ (Fin k)) :
    Continuous fun x ↦ obsGaussianPDF h G x b := by
  let S : Matrix (Fin k) (Fin k) ℝ := obsNoiseCov G
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hEq : (fun x ↦ obsGaussianPDF h G x b) = fun x ↦
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪b - h x, L (b - h x)⟫ / 2) := by
    ext x; rw [obsGaussianPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Fintype.card_fin]; rfl
  rw [hEq]; fun_prop

private lemma inner_inv_diagonal_toEuclideanLin {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (Matrix.diagonal d)⁻¹.toEuclideanLin v⟫ = ∑ i : Fin m, (d i)⁻¹ * (v i) ^ 2 := by
  have hInv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]
  rw [hInv, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hApp : ((Matrix.diagonal fun i ↦ (d i)⁻¹).toEuclideanLin v) i = (d i)⁻¹ * v i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hApp, RCLike.inner_apply, conj_trivial]; ring

private lemma continuous_eulerTransitionPDF_uncurry
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    (hContF : Continuous f.uncurry)
    (hContG : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ gDiag p.1 p.2)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (hg : ∀ x i, gDiag x t i ≠ 0) :
    Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      eulerTransitionPDF f gDiag δ t p.1 p.2 := by
  let d : EuclideanSpace ℝ (Fin m) → Fin m → ℝ := fun x i ↦ δ * (gDiag x t i) ^ 2
  have hdPos : ∀ x i, 0 < d x i := fun x i ↦ by
    have := sq_pos_of_ne_zero (hg x i); dsimp [d]; positivity
  have hdCont : ∀ i, Continuous fun x ↦ d x i := fun i ↦ by
    have hGi : Continuous fun x ↦ gDiag x t i :=
      (continuous_apply i).comp (hContG.comp (continuous_id.prodMk continuous_const))
    dsimp [d]; fun_prop
  let v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ p.2 - (p.1 + δ • f p.1 t)
  have hvCont : Continuous v := by
    have hfCont : Continuous fun x ↦ f x t := hContF.comp (continuous_id.prodMk continuous_const)
    change Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      p.2 - (p.1 + δ • f p.1 t)
    fun_prop
  have hDetCont : Continuous fun x ↦ (eulerTransitionCov gDiag δ t x).det := by
    have hDetEq : (fun x ↦ (eulerTransitionCov gDiag δ t x).det) = fun x ↦ ∏ i : Fin m, d x i := by
      ext x; rw [eulerTransitionCov_def, Matrix.det_diagonal]
    have hProd : ∀ s : Finset (Fin m), Continuous fun x ↦ ∏ i ∈ s, d x i := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a u ha ih => simp_rw [Finset.prod_insert ha]; exact (hdCont a).mul ih
    rw [hDetEq]; exact hProd Finset.univ
  have hQuadCont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ⟪v p, (eulerTransitionCov gDiag δ t p.1)⁻¹.toEuclideanLin (v p)⟫ := by
    have hQuadEq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        ⟪v p, (eulerTransitionCov gDiag δ t p.1)⁻¹.toEuclideanLin (v p)⟫) =
        fun p ↦ ∑ i : Fin m, (d p.1 i)⁻¹ * (v p i) ^ 2 := by
      ext p; rw [eulerTransitionCov_def]
      exact inner_inv_diagonal_toEuclideanLin (fun i ↦ (hdPos p.1 i).ne') (v p)
    have hSum : ∀ s : Finset (Fin m),
        Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          ∑ i ∈ s, (d p.1 i)⁻¹ * (v p i) ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a u ha ih =>
        have haCont : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
            (d p.1 a)⁻¹ * (v p a) ^ 2 :=
          (((hdCont a).comp continuous_fst).inv₀ fun p ↦ (hdPos p.1 a).ne').mul
            (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hvCont).pow 2)
        simp_rw [Finset.sum_insert ha]; exact haCont.add ih
    rw [hQuadEq]; exact hSum Finset.univ
  have hEq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      eulerTransitionPDF f gDiag δ t p.1 p.2) = fun p ↦
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * ((eulerTransitionCov gDiag δ t p.1).det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪v p, (eulerTransitionCov gDiag δ t p.1)⁻¹.toEuclideanLin (v p)⟫ / 2) := by
    ext p; rw [eulerTransitionPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Fintype.card_fin]
  rw [hEq]
  exact (continuous_const.mul ((hDetCont.comp continuous_fst).rpow_const fun p ↦
    Or.inl (posDef_eulerTransitionCov hδ (hg p.1)).det_pos.ne')).mul
    (Real.continuous_exp.comp (hQuadCont.neg.div_const 2))

/-- Concrete instantiation of `sparseTwoStepUnnormPDF` on Euler–Maruyama SDE transitions and
nonlinear Gaussian observations, establishing strict positivity and Lebesgue integrability on
`ℝ^{m + m}` under uniform non-degeneracy `gMin ≤ |gDiag x tNext i|` (`0 < gMin`). -/
theorem sparseTwoStepUnnormPDF_euler_pos_and_integrable {k l : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    {gDiag : EuclideanSpace ℝ (Fin m) → ℝ → Fin m → ℝ}
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (hContF : Continuous f.uncurry)
    (hContG : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ gDiag p.1 p.2)
    (hContH : Continuous h) {G : Matrix (Fin k) (Fin l) ℝ} (hG : (obsNoiseCov G).PosDef)
    {δ : ℝ} (hδ : 0 < δ) {tPrev tNext : ℝ}
    {gMin : ℝ} (hgMinPos : 0 < gMin) (hgMin : ∀ x i, gMin ≤ |gDiag x tNext i|)
    {xPrev : EuclideanSpace ℝ (Fin m)} (hgPrev : ∀ i, gDiag xPrev tPrev i ≠ 0)
    (bNext : EuclideanSpace ℝ (Fin k)) :
    (∀ z, 0 < sparseTwoStepUnnormPDF
      (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v)
      (fun u v ↦ eulerTransitionPDF f gDiag δ tNext u v)
      (obsGaussianPDF h G) xPrev bNext z) ∧
    Integrable (sparseTwoStepUnnormPDF
      (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v)
      (fun u v ↦ eulerTransitionPDF f gDiag δ tNext u v)
      (obsGaussianPDF h G) xPrev bNext) volume := by
  have hgNext : ∀ x i, gDiag x tNext i ≠ 0 := fun x i h0 ↦ by
    have hle := hgMin x i; rw [h0, abs_zero] at hle; linarith
  let pUnnorm := sparseTwoStepUnnormPDF
    (fun u v ↦ eulerTransitionPDF f gDiag δ tPrev u v)
    (fun u v ↦ eulerTransitionPDF f gDiag δ tNext u v)
    (obsGaussianPDF h G) xPrev bNext
  have hPosAll : ∀ z, 0 < pUnnorm z := fun z ↦
    (exp_neg_sparseTwoStepPotential (eulerTransitionPDF_pos f hδ hgPrev (twoStepFst z))
      (eulerTransitionPDF_pos f hδ (hgNext (twoStepFst z)) (twoStepSnd z))
      (obsGaussianPDF_pos h hG (twoStepSnd z) bNext)).1
  refine ⟨hPosAll, ?_⟩
  change Integrable pUnnorm volume
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    eulerTransitionPDF f gDiag δ tPrev xPrev p.1 *
      eulerTransitionPDF f gDiag δ tNext p.1 p.2 *
      obsGaussianPDF h G p.2 bNext
  have hComp : g ∘ splitTwoStepEquiv m = pUnnorm := by ext z; simp [g, pUnnorm]
  rw [← hComp, (measurePreserving_splitTwoStepEquiv m).integrable_comp_emb
    (splitTwoStepEquiv m).measurableEmbedding]
  have hMeasGPure : Measurable g := by
    have hM1 : Measurable fun xCurr ↦ eulerTransitionPDF f gDiag δ tPrev xPrev xCurr := by
      rw [eulerTransitionPDF_def]
      exact TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
    have hM2 := (continuous_eulerTransitionPDF_uncurry f hContF hContG hδ tNext hgNext).measurable
    have hM3 := (continuous_obsGaussianPDF_fst h hContH G bNext).measurable
    exact ((hM1.comp measurable_fst).mul hM2).mul (hM3.comp measurable_snd)
  have hMeasG : AEStronglyMeasurable g (volume.prod volume) := hMeasGPure.aestronglyMeasurable
  rw [integrable_prod_iff hMeasG]
  let cObs : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2) * (obsNoiseCov G).det ^ (-(1 : ℝ) / 2)
  have hcObsNonneg : 0 ≤ cObs :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hG.det_pos.le _)
  have hSliceInt : ∀ xCurr, Integrable (fun xNext ↦ g (xCurr, xNext)) volume := fun xCurr ↦ by
    have hSliceMeas : AEStronglyMeasurable (fun xNext ↦ g (xCurr, xNext)) volume :=
      (hMeasGPure.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine ((integrable_eulerTransitionPDF f hδ (hgNext xCurr)).const_mul
      (eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs)).mono' hSliceMeas
      (Eventually.of_forall fun xNext ↦ ?_)
    have hPosG : 0 ≤ g (xCurr, xNext) := by
      have := hPosAll (joinTwoStep xCurr xNext)
      simpa [g, pUnnorm] using this.le
    rw [Real.norm_of_nonneg hPosG]
    dsimp only [g]
    have hObsLe : obsGaussianPDF h G xNext bNext ≤ cObs := by
      rw [obsGaussianPDF_apply]
      simpa [cObs] using multivariateGaussianPDFReal_le_const (h xNext) hG bNext
    calc eulerTransitionPDF f gDiag δ tPrev xPrev xCurr *
          eulerTransitionPDF f gDiag δ tNext xCurr xNext * obsGaussianPDF h G xNext bNext
        ≤ eulerTransitionPDF f gDiag δ tPrev xPrev xCurr *
            eulerTransitionPDF f gDiag δ tNext xCurr xNext * cObs :=
          mul_le_mul_of_nonneg_left hObsLe
            (mul_nonneg (eulerTransitionPDF_nonneg _ _ _ _ _ _)
              (eulerTransitionPDF_nonneg _ _ _ _ _ _))
      _ = eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs *
            eulerTransitionPDF f gDiag δ tNext xCurr xNext := by ring
  refine ⟨Eventually.of_forall hSliceInt, ?_⟩
  have hOutMeas : AEStronglyMeasurable
      (fun xCurr ↦ ∫ xNext, ‖g (xCurr, xNext)‖) volume :=
    hMeasG.norm.integral_prod_right'
  refine ((integrable_eulerTransitionPDF f hδ hgPrev).const_mul cObs).mono' hOutMeas
    (Eventually.of_forall fun xCurr ↦ ?_)
  have hIntNormNonneg : 0 ≤ ∫ xNext, ‖g (xCurr, xNext)‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hIntNormNonneg]
  have hLeSlice : (fun xNext ↦ ‖g (xCurr, xNext)‖) ≤
      fun xNext ↦ eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs *
        eulerTransitionPDF f gDiag δ tNext xCurr xNext := fun xNext ↦ by
    dsimp only
    have hPosG : 0 ≤ g (xCurr, xNext) := by
      have := hPosAll (joinTwoStep xCurr xNext)
      simpa [g, pUnnorm] using this.le
    rw [Real.norm_of_nonneg hPosG]
    dsimp only [g]
    have hObsLe : obsGaussianPDF h G xNext bNext ≤ cObs := by
      rw [obsGaussianPDF_apply]
      simpa [cObs] using multivariateGaussianPDFReal_le_const (h xNext) hG bNext
    calc eulerTransitionPDF f gDiag δ tPrev xPrev xCurr *
          eulerTransitionPDF f gDiag δ tNext xCurr xNext * obsGaussianPDF h G xNext bNext
        ≤ eulerTransitionPDF f gDiag δ tPrev xPrev xCurr *
            eulerTransitionPDF f gDiag δ tNext xCurr xNext * cObs :=
          mul_le_mul_of_nonneg_left hObsLe
            (mul_nonneg (eulerTransitionPDF_nonneg _ _ _ _ _ _)
              (eulerTransitionPDF_nonneg _ _ _ _ _ _))
      _ = eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs *
            eulerTransitionPDF f gDiag δ tNext xCurr xNext := by ring
  calc ∫ xNext, ‖g (xCurr, xNext)‖
      ≤ ∫ xNext, eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs *
          eulerTransitionPDF f gDiag δ tNext xCurr xNext :=
        integral_mono (hSliceInt xCurr).norm
          ((integrable_eulerTransitionPDF f hδ (hgNext xCurr)).const_mul _) hLeSlice
    _ = eulerTransitionPDF f gDiag δ tPrev xPrev xCurr * cObs *
          ∫ xNext, eulerTransitionPDF f gDiag δ tNext xCurr xNext := integral_const_mul _ _
    _ = cObs * eulerTransitionPDF f gDiag δ tPrev xPrev xCurr := by
        rw [integral_eulerTransitionPDF f hδ (hgNext xCurr)]; ring

end SparseTwoStep

end Papers.arxiv_1005_4002
