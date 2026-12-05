module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran Hadzi-Velkov, Nikola Zlatanov,
   "Outage rates and outage durations of opportunistic relaying systems", arXiv:1005.0732 (v1),
   https://arxiv.org/abs/1005.0732, DOI: https://doi.org/10.1109/LCOMM.2010.02.091683. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_0732.SystemModel
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

/-!
# General Average Outage Rate and Average Outage Duration for Opportunistic Relaying

Formalizes Section III-A (Equations 9–12) of Zoran Hadzi-Velkov and Nikola Zlatanov,
*Outage Rates and Outage Durations of Opportunistic Relaying Systems* (`arXiv:1005.0732v1`).

## Main declarations

- `otherBranchesOutageProb`: product `P_k(w) = ∏_{i ≠ k} F_{W_i}(w)` of other-branch cumulative
  distribution functions (Equation 10).
- `measureReal_otherBranches_le_eq_otherBranchesOutageProb`: measure-theoretic derivation showing
  that for mutually independent relay selection variables `(W_i)_{1 ≤ i ≤ M}`, the simultaneous
  domination probability `Pr{∀ i ≠ k, W_i ≤ w}` equals `P_k(w)`.
- `exists_cond_iic_given_isMax_ne_otherBranchesOutageProb`: counterexample on independent
  identically distributed Rayleigh selection variables (`M = 2`, `Ω = 1`, `w = 1`) showing that
  the literal conditional probability `Pr{W_k ≤ w | W_k = W_max}` written in the middle display
  of Equation 10 equals `(1 - e^{-1})²`, strictly less than `P_k(1) = 1 - e^{-1}` because `P_k(w)`
  is the conditional probability `Pr{∀ i ≠ k, W_i ≤ W_k | W_k = w}` given `W_k = w`.
- `maxOutageProb`, `measureReal_maxSelectionVar_le_eq_maxOutageProb`: exact outage probability
  `Pr{W_max ≤ Z} = ∏_{k=1}^M F_{W_k}(Z)` of the maximum selection variable.
- `maxJointPDF`, `map_maxSelectionVar_deriv_eq_withDensity_maxJointPDF`: joint density
  `f_{W_max, Ẇ_max}(w, ẇ) = ∑_{k=1}^M f_{W_k, Ẇ_k}(w, ẇ) P_k(w)` (Equation 9), derived from
  differentiable independent relay selection trajectories `(W_k, Ẇ_k)` with branch joint
  densities.
- `riceLevelCrossingRate`, `branchOutageRate`, `systemOutageRate`,
  `systemOutageRate_eq_sum`: Rice downward level-crossing rate integral and identity
  `N(Z) = ∫_0^∞ ẇ f_{W_max, Ẇ_max}(Z, ẇ) dẇ = ∑_{k=1}^M P_k(Z) N_k(Z)` (Equation 11).
- `systemOutageDuration`, `systemOutageDuration_eq_inv_mul_prod`,
  `systemOutageDuration_eq_inv_sum_div`: average outage duration `T(Z) = Pr{W_max ≤ Z} / N(Z)`
  and reciprocal-sum identity `T(Z) = (∑_{k=1}^M N_k(Z) / F_{W_k}(Z))⁻¹` (Equation 12).

## Source correspondence

- `Outage_Rates_Opportunistic_Relaying_Arxiv.tex`, Section III-A (Equations 9–12: `\label{7}`,
  `\label{8}`, `\label{9}`, `\label{10}`).

## Formalization notes

- In Equation 10 (`\label{8}`), the middle notation `Pr{W_k ≤ w | W_k is max}` reverses the
  conditioning event relative to the right-hand side `∏_{i ≠ k} F_{W_i}(w)`: for `M = 2`
  independent Rayleigh branches, `Pr{W_1 ≤ w | W_1 ≥ W_2} = F_W(w)² ≠ F_W(w)` whenever
  `0 < w`. The right-hand side `P_k(w) = ∏_{i ≠ k} F_{W_i}(w)` is the conditional probability
  `Pr{W_k is max | W_k = w} = Pr{∀ i ≠ k, W_i ≤ w}` that enters the joint-PDF derivation in
  Equation 9; see `exists_cond_iic_given_isMax_ne_otherBranchesOutageProb` and `README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_1005_0732

noncomputable section

/-! ### Other-branch and system outage probabilities (Equation 10) -/

/-- Product `P_k(w) = ∏_{i ≠ k} F_{W_i}(w)` of cumulative distribution functions of all relay
branches other than `k` (right-hand side of Equation 10). -/
def otherBranchesOutageProb {M : ℕ} (μW : Fin M → Measure ℝ) (k : Fin M) (w : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.erase k, cdf (μW i) w

/-- Unfolding equation for `otherBranchesOutageProb`. -/
theorem otherBranchesOutageProb_def {M : ℕ} (μW : Fin M → Measure ℝ) (k : Fin M) (w : ℝ) :
    otherBranchesOutageProb μW k w = ∏ i ∈ Finset.univ.erase k, cdf (μW i) w := by
  unfold otherBranchesOutageProb
  rfl

/-- `otherBranchesOutageProb` is nonnegative because every CDF is nonnegative. -/
theorem otherBranchesOutageProb_nonneg {M : ℕ} (μW : Fin M → Measure ℝ) (k : Fin M) (w : ℝ) :
    0 ≤ otherBranchesOutageProb μW k w := by
  unfold otherBranchesOutageProb
  exact Finset.prod_nonneg fun i _ ↦ cdf_nonneg (μW i) w

/-- `otherBranchesOutageProb` is bounded above by `1`. -/
theorem otherBranchesOutageProb_le_one {M : ℕ} (μW : Fin M → Measure ℝ) (k : Fin M) (w : ℝ) :
    otherBranchesOutageProb μW k w ≤ 1 := by
  unfold otherBranchesOutageProb
  exact Finset.prod_le_one₀ (fun i _ ↦ cdf_nonneg (μW i) w) (fun i _ ↦ cdf_le_one (μW i) w)

/-- System outage probability `Pr{W_max ≤ Z} = ∏_{k=1}^M F_{W_k}(Z)` (numerator of Equation 12). -/
def maxOutageProb {M : ℕ} (μW : Fin M → Measure ℝ) (Z : ℝ) : ℝ :=
  ∏ k : Fin M, cdf (μW k) Z

/-- Unfolding equation for `maxOutageProb`. -/
theorem maxOutageProb_def {M : ℕ} (μW : Fin M → Measure ℝ) (Z : ℝ) :
    maxOutageProb μW Z = ∏ k : Fin M, cdf (μW k) Z := by
  unfold maxOutageProb
  rfl

/-- `maxOutageProb` is nonnegative. -/
theorem maxOutageProb_nonneg {M : ℕ} (μW : Fin M → Measure ℝ) (Z : ℝ) :
    0 ≤ maxOutageProb μW Z := by
  unfold maxOutageProb
  exact Finset.prod_nonneg fun k _ ↦ cdf_nonneg (μW k) Z

/-- Factorization `∏_{i=1}^M F_{W_i}(w) = F_{W_k}(w) * P_k(w)` relating `maxOutageProb` and
`otherBranchesOutageProb`. -/
theorem maxOutageProb_eq_cdf_mul_otherBranchesOutageProb {M : ℕ}
    (μW : Fin M → Measure ℝ) (k : Fin M) (w : ℝ) :
    maxOutageProb μW w = cdf (μW k) w * otherBranchesOutageProb μW k w := by
  unfold maxOutageProb otherBranchesOutageProb
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ cdf (μW i) w) (Finset.mem_univ k)]

/-- Quotient identity `P_k(Z) / Pr{W_max ≤ Z} = 1 / F_{W_k}(Z)` when `Pr{W_max ≤ Z} ≠ 0`, used to
pass between the two expressions in Equation 12. -/
theorem otherBranchesOutageProb_div_maxOutageProb {M : ℕ} (μW : Fin M → Measure ℝ) (k : Fin M)
    {Z : ℝ} (hprod : maxOutageProb μW Z ≠ 0) :
    otherBranchesOutageProb μW k Z / maxOutageProb μW Z = (cdf (μW k) Z)⁻¹ := by
  have hfac := maxOutageProb_eq_cdf_mul_otherBranchesOutageProb μW k Z
  rw [hfac] at hprod ⊢
  have hcdf : cdf (μW k) Z ≠ 0 := left_ne_zero_of_mul hprod
  have hother : otherBranchesOutageProb μW k Z ≠ 0 := right_ne_zero_of_mul hprod
  field_simp [hcdf, hother]

/-- Helper converting an `ENNReal` finite product of probability-measure evaluations to a real
product of `.real` evaluations. -/
private lemma toReal_prod_measure_eq_prod_measureReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (A : ι → Set Ω) :
    (∏ i ∈ s, P (A i)).toReal = ∏ i ∈ s, P.real (A i) := by
  rw [ENNReal.toReal_prod]
  rfl

/-- For mutually independent relay selection variables `W : Fin M → Ω → ℝ` with laws `μW`, the
probability that all branches other than `k` lie at or below `w` equals `otherBranchesOutageProb`
(the true probabilistic meaning `Pr{∀ i ≠ k, W_i ≤ w}` of `P_k(w)` in Equation 10). -/
theorem measureReal_otherBranches_le_eq_otherBranchesOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {W : Fin M → Ω → ℝ} {μW : Fin M → Measure ℝ}
    (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (μW i) P) (k : Fin M) (w : ℝ) :
    P.real {ω | ∀ i : Fin M, i ≠ k → W i ω ≤ w} = otherBranchesOutageProb μW k w := by
  have hprob : ∀ i, IsProbabilityMeasure (μW i) := fun i ↦ (hlaw i).isProbabilityMeasure_iff.mp ‹_›
  have hset : {ω | ∀ i : Fin M, i ≠ k → W i ω ≤ w} =
      ⋂ i ∈ Finset.univ.erase k, W i ⁻¹' Iic w := by
    ext ω
    simp [Finset.mem_erase]
  have hind_iff := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hindep
    (Finset.univ.erase k) (sets := fun _ ↦ Iic w) (fun _ _ ↦ measurableSet_Iic)
  rw [hset, measureReal_def, hind_iff, toReal_prod_measure_eq_prod_measureReal]
  unfold otherBranchesOutageProb
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap : P.real (W i ⁻¹' Iic w) = (μW i).real (Iic w) := by
    rw [← (hlaw i).map_eq,
      map_measureReal_apply_of_aemeasurable (hlaw i).aemeasurable measurableSet_Iic]
  rw [hmap, ← cdf_eq_real (μW i) w]

/-- For mutually independent relay selection variables `W : Fin M → Ω → ℝ` with laws `μW` (`M ≥ 1`),
the capacity outage probability `Pr{W_max ≤ Z}` equals `maxOutageProb μW Z = ∏_{k=1}^M F_{W_k}(Z)`
(Equation 12). -/
theorem measureReal_maxSelectionVar_le_eq_maxOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] {W : Fin M → Ω → ℝ} {μW : Fin M → Measure ℝ}
    (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (μW i) P) (Z : ℝ) :
    P.real {ω | maxSelectionVar (fun k ↦ W k ω) ≤ Z} = maxOutageProb μW Z := by
  have hprob : ∀ i, IsProbabilityMeasure (μW i) := fun i ↦ (hlaw i).isProbabilityMeasure_iff.mp ‹_›
  have hset : {ω | maxSelectionVar (fun k ↦ W k ω) ≤ Z} =
      ⋂ i ∈ (Finset.univ : Finset (Fin M)), W i ⁻¹' Iic Z := by
    ext ω
    simp [maxSelectionVar_le_iff]
  have hind_iff := (iIndepFun_iff_measure_inter_preimage_eq_mul).mp hindep
    Finset.univ (sets := fun _ ↦ Iic Z) (fun _ _ ↦ measurableSet_Iic)
  rw [hset, measureReal_def, hind_iff, toReal_prod_measure_eq_prod_measureReal]
  unfold maxOutageProb
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap : P.real (W i ⁻¹' Iic Z) = (μW i).real (Iic Z) := by
    rw [← (hlaw i).map_eq,
      map_measureReal_apply_of_aemeasurable (hlaw i).aemeasurable measurableSet_Iic]
  rw [hmap, ← cdf_eq_real (μW i) Z]

/-! ### Counterexample to the literal conditional-probability notation in Equation 10 -/

/-- Exchangeability shows that for two independent identically distributed atomless real measures
`μ`, the probability of `{x : Fin 2 → ℝ | x 1 ≤ x 0}` under `Measure.pi (fun _ ↦ μ)` is `1 / 2`. -/
private lemma pi_fin_two_le_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ).real {x : Fin 2 → ℝ | x 1 ≤ x 0} = 1 / 2 := by
  let P2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ μ
  let MP := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  have hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hmeas]
    have hsec : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hpre, measure_singleton]
    simp_rw [hsec]
    simp
  have hdiag_pi : P2 {x : Fin 2 → ℝ | x 0 = x 1} = 0 := by
    have hpre : {x : Fin 2 → ℝ | x 0 = x 1} =
        (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext x; simp
    rw [hpre, MP.measure_preimage
      (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet]
    exact hdiag
  have hswap : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1))
      P2 P2 := measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ μ) (Equiv.swap 0 1)
  let S : Set (Fin 2 → ℝ) := {x | x 1 ≤ x 0}
  let T : Set (Fin 2 → ℝ) := {x | x 0 ≤ x 1}
  have hS_meas : MeasurableSet S := measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hT_meas : MeasurableSet T := measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hST_eq : P2 S = P2 T := by
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1)) ⁻¹' T = S := by
      ext x
      change x ((Equiv.swap 0 1).symm 0) ≤ x ((Equiv.swap 0 1).symm 1) ↔ x 1 ≤ x 0
      simp
    rw [← hpre, hswap.measure_preimage hT_meas.nullMeasurableSet]
  have hunion : S ∪ T = univ := by
    ext x
    simp [S, T, le_total]
  have hinter : P2 (S ∩ T) = 0 := by
    have hsub : S ∩ T = {x : Fin 2 → ℝ | x 0 = x 1} := by
      ext x
      simp only [S, T, mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
    rw [hsub, hdiag_pi]
  have hsum : P2.real S + P2.real T = 1 := by
    have hu := measureReal_union_add_inter (μ := P2) (s := S) hT_meas
    rw [hunion, measureReal_def (μ := P2) (s := univ), measure_univ, ENNReal.toReal_one,
      measureReal_def (μ := P2) (s := S ∩ T), hinter, ENNReal.toReal_zero, add_zero] at hu
    exact hu.symm
  have hreal_eq : P2.real S = P2.real T := by
    simp only [measureReal_def, hST_eq]
  linarith

/-- Atomlessness of `rayleighMeasure Ω` for `0 < Ω`. -/
private lemma nullSingletonClass_rayleighMeasure {Ω : ℝ} :
    NullSingletonClass (rayleighMeasure Ω) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  infer_instance

/-- **Conditioning-order discrepancy in Equation 10 (`\label{8}`)**: on a genuine `2`-relay
opportunistic relaying probability space with independent Rayleigh selection variables (`Ω = 1`) at
positive threshold `w = 1`, the literal conditional probability `Pr{W_0 ≤ w | W_0 = W_max}` equals
`(1 - e^{-1})²`, whereas `otherBranchesOutageProb μW 0 w = ∏_{i ≠ 0} F_{W_i}(w) = 1 - e^{-1}`.
In particular, the middle display `Pr{W_k ≤ w | W_k is max}` in Equation 10 does not equal its
right-hand side `∏_{i ≠ k} F_{W_i}(w)` on non-degenerate multi-relay Rayleigh channels. -/
theorem exists_cond_iic_given_isMax_ne_otherBranchesOutageProb :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ rayleighMeasure 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi μ
    let W : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      iIndepFun W P ∧
      (∀ i, HasLaw (W i) (rayleighMeasure 1) P) ∧
      (P[| {ω | W 0 ω = maxSelectionVar (fun k ↦ W k ω)}]).real {ω | W 0 ω ≤ 1} =
        (1 - Real.exp (-1)) ^ 2 ∧
      otherBranchesOutageProb μ 0 1 = 1 - Real.exp (-1) ∧
      (P[| {ω | W 0 ω = maxSelectionVar (fun k ↦ W k ω)}]).real {ω | W 0 ω ≤ 1} ≠
        otherBranchesOutageProb μ 0 1 := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ rayleighMeasure 1
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  let W : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hprob1 : IsProbabilityMeasure (rayleighMeasure 1) :=
    isProbabilityMeasure_rayleighMeasure one_pos
  have hprob_i : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun _ ↦ hprob1
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun W P := by
    simpa [W] using iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin 2, HasLaw (W i) (rayleighMeasure 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval μ i).map_eq }
  have hnull : NullSingletonClass (rayleighMeasure 1) := nullSingletonClass_rayleighMeasure
  have hmax_iff : ∀ ω : Fin 2 → ℝ, W 0 ω = maxSelectionVar (fun k ↦ W k ω) ↔ ω 1 ≤ ω 0 := by
    intro ω
    constructor
    · intro h
      have hle := le_maxSelectionVar (fun k ↦ W k ω) 1
      simpa [W, ← h] using hle
    · intro h
      apply le_antisymm
      · exact le_maxSelectionVar (fun k ↦ W k ω) 0
      · rw [maxSelectionVar_le_iff]
        intro k
        fin_cases k
        · exact le_rfl
        · exact h
  have hE_eq : {ω : Fin 2 → ℝ | W 0 ω = maxSelectionVar (fun k ↦ W k ω)} =
      {ω : Fin 2 → ℝ | ω 1 ≤ ω 0} := by
    ext ω; exact hmax_iff ω
  have hE_meas : MeasurableSet {ω : Fin 2 → ℝ | ω 1 ≤ ω 0} :=
    measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hPE_real : P.real {ω : Fin 2 → ℝ | ω 1 ≤ ω 0} = 1 / 2 :=
    pi_fin_two_le_prob (μ := rayleighMeasure 1)
  have hinter_eq :
      {ω : Fin 2 → ℝ | ω 1 ≤ ω 0} ∩ {ω : Fin 2 → ℝ | W 0 ω ≤ 1} =
        {ω : Fin 2 → ℝ | ω 1 ≤ ω 0} ∩ {ω : Fin 2 → ℝ | ∀ k : Fin 2, W k ω ≤ 1} := by
    ext ω
    simp only [mem_inter_iff, Set.mem_ofPred_eq, W]
    refine ⟨fun ⟨h10, h01⟩ ↦ ⟨h10, fun k ↦ ?_⟩, fun ⟨h10, hall⟩ ↦ ⟨h10, hall 0⟩⟩
    fin_cases k
    · exact h01
    · exact h10.trans h01
  let B : Set (Fin 2 → ℝ) := {ω | ∀ k : Fin 2, W k ω ≤ 1}
  have hB_meas : MeasurableSet B := by
    have hb : B = ⋂ k : Fin 2, (fun ω : Fin 2 → ℝ ↦ ω k) ⁻¹' Iic 1 := by
      ext ω; simp [B, W]
    rw [hb]
    exact MeasurableSet.iInter fun k ↦ measurable_pi_apply k measurableSet_Iic
  have hswap : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1))
      P P := measurePreserving_piCongrLeft μ (Equiv.swap 0 1)
  let S1 : Set (Fin 2 → ℝ) := {ω | ω 1 ≤ ω 0} ∩ B
  let S2 : Set (Fin 2 → ℝ) := {ω | ω 0 ≤ ω 1} ∩ B
  have hS1_meas : MeasurableSet S1 := hE_meas.inter hB_meas
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)).inter hB_meas
  have hS12_eq : P S1 = P S2 := by
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1)) ⁻¹' S2 = S1 := by
      ext ω
      simp only [S1, S2, B, W, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq,
        MeasurableEquiv.coe_piCongrLeft]
      have h0 : Equiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1) ω 0 = ω 1 := by
        change ω ((Equiv.swap 0 1).symm 0) = ω 1; simp
      have h1 : Equiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1) ω 1 = ω 0 := by
        change ω ((Equiv.swap 0 1).symm 1) = ω 0; simp
      rw [h0, h1]
      refine ⟨fun ⟨hle, hall⟩ ↦ ⟨hle, fun k ↦ ?_⟩, fun ⟨hle, hall⟩ ↦ ⟨hle, fun k ↦ ?_⟩⟩
      · fin_cases k
        · simpa [h1] using hall 1
        · simpa [h0] using hall 0
      · fin_cases k
        · simpa [h0] using hall 1
        · simpa [h1] using hall 0
    rw [← hpre, hswap.measure_preimage hS2_meas.nullMeasurableSet]
  have hS12_union : S1 ∪ S2 = B := by
    ext ω
    simp only [S1, S2, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hB⟩ | ⟨_, hB⟩) <;> exact hB
    · intro hB
      rcases le_total (ω 1) (ω 0) with h | h
      · exact Or.inl ⟨h, hB⟩
      · exact Or.inr ⟨h, hB⟩
  have hS12_inter : P (S1 ∩ S2) = 0 := by
    have hsub : S1 ∩ S2 ⊆ {ω : Fin 2 → ℝ | ω 0 = ω 1} := by
      intro ω ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact le_antisymm h2 h1
    apply measure_mono_null hsub
    have hpre : {ω : Fin 2 → ℝ | ω 0 = ω 1} =
        (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω; simp
    rw [hpre, (measurePreserving_piFinTwo μ).measure_preimage
      (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet]
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsec : ∀ x : ℝ, μ 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have hp : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hp, measure_singleton]
    simp_rw [hsec]
    simp
  have hB_real : P.real B = (1 - Real.exp (-1)) ^ 2 := by
    have hmaxB : B = {ω | maxSelectionVar (fun k ↦ W k ω) ≤ 1} := by
      ext ω; simp [B, maxSelectionVar_le_iff]
    rw [hmaxB, measureReal_maxSelectionVar_le_eq_maxOutageProb hindep hlaw 1]
    unfold maxOutageProb
    rw [Fin.prod_univ_two]
    have hc : cdf (rayleighMeasure 1) 1 = 1 - Real.exp (-1) := by
      rw [cdf_rayleighMeasure_eq one_pos]
      norm_num
    simp only [hc, sq]
  have hS1_real : P.real S1 = (1 / 2) * (1 - Real.exp (-1)) ^ 2 := by
    have hu := measureReal_union_add_inter (μ := P) (s := S1) hS2_meas
    rw [hS12_union, hB_real, measureReal_def (μ := P) (s := S1 ∩ S2), hS12_inter,
      ENNReal.toReal_zero, add_zero] at hu
    have heq : P.real S1 = P.real S2 := by simp only [measureReal_def, hS12_eq]
    linarith
  have hcond_real :
      (P[| {ω | W 0 ω = maxSelectionVar (fun k ↦ W k ω)}]).real {ω | W 0 ω ≤ 1} =
        (1 - Real.exp (-1)) ^ 2 := by
    rw [hE_eq, measureReal_def, cond_apply hE_meas, ENNReal.toReal_mul, hinter_eq]
    have hinv : (P {ω | ω 1 ≤ ω 0})⁻¹.toReal = (P.real {ω | ω 1 ≤ ω 0})⁻¹ := by
      rw [ENNReal.toReal_inv, measureReal_def]
    rw [hinv, hPE_real, ← measureReal_def, show {ω | ω 1 ≤ ω 0} ∩ B = S1 from rfl, hS1_real]
    ring
  have hother_val : otherBranchesOutageProb μ 0 1 = 1 - Real.exp (-1) := by
    unfold otherBranchesOutageProb
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.prod_singleton]
    have hc : cdf (rayleighMeasure 1) 1 = 1 - Real.exp (-1) := by
      rw [cdf_rayleighMeasure_eq one_pos]
      norm_num
    exact hc
  have hne : (1 - Real.exp (-1)) ^ 2 ≠ 1 - Real.exp (-1) := by
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    intro heq
    nlinarith
  refine ⟨hprobP, hindep, hlaw, hcond_real, hother_val, ?_⟩
  rw [hcond_real, hother_val]
  exact hne

/-! ### Joint PDF of `W_max` and `Ẇ_max` (Equation 9) and Rice level-crossing rate (Equation 11) -/

/-- Joint probability density function of `(W_max, Ẇ_max)` (Equation 9):
`f_{W_max, Ẇ_max}(w, ẇ) = ∑_{k=1}^M f_{W_k, Ẇ_k}(w, ẇ) P_k(w)`. -/
def maxJointPDF {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (p : ℝ × ℝ) : ℝ :=
  ∑ k : Fin M, f_joint k p * otherBranchesOutageProb μW k p.1

/-- Unfolding equation for `maxJointPDF`. -/
theorem maxJointPDF_def {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (p : ℝ × ℝ) :
    maxJointPDF f_joint μW p =
      ∑ k : Fin M, f_joint k p * otherBranchesOutageProb μW k p.1 := by
  unfold maxJointPDF
  rfl

/-- `maxJointPDF` is nonnegative whenever each branch joint PDF `f_joint k` is nonnegative. -/
theorem maxJointPDF_nonneg {M : ℕ} {f_joint : Fin M → ℝ × ℝ → ℝ}
    (hf : ∀ k p, 0 ≤ f_joint k p) (μW : Fin M → Measure ℝ) (p : ℝ × ℝ) :
    0 ≤ maxJointPDF f_joint μW p := by
  unfold maxJointPDF
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hf k p) (otherBranchesOutageProb_nonneg μW k p.1)

/-- `maxJointPDF` is measurable when each branch joint density `f_joint k` is measurable. -/
@[fun_prop]
theorem measurable_maxJointPDF {M : ℕ} {f_joint : Fin M → ℝ × ℝ → ℝ}
    (hf : ∀ k, Measurable (f_joint k)) (μW : Fin M → Measure ℝ) :
    Measurable (maxJointPDF f_joint μW) := by
  unfold maxJointPDF
  refine Finset.measurable_sum Finset.univ fun k _ ↦ (hf k).mul ?_
  unfold otherBranchesOutageProb
  refine Finset.measurable_prod (Finset.univ.erase k) fun i _ ↦ ?_
  exact (monotone_cdf (μW i)).measurable.comp measurable_fst

/-- Downward Rice level-crossing rate `∫_{ẇ > 0} ẇ f(Z, ẇ) dẇ` at threshold `Z` associated to a
joint state-derivative density `f : ℝ × ℝ → ℝ` (left-hand integral in Equation 11; note that the
downward crossing rate equals the upward crossing rate for stationary zero-mean-derivative
processes and is written `∫_0^∞ ẇ f(Z, ẇ) dẇ` in Equation 11). -/
def riceLevelCrossingRate (f : ℝ × ℝ → ℝ) (Z : ℝ) : ℝ :=
  ∫ w_dot in Ioi (0 : ℝ), w_dot * f (Z, w_dot)

/-- Unfolding equation for `riceLevelCrossingRate`. -/
theorem riceLevelCrossingRate_def (f : ℝ × ℝ → ℝ) (Z : ℝ) :
    riceLevelCrossingRate f Z = ∫ w_dot in Ioi (0 : ℝ), w_dot * f (Z, w_dot) := by
  unfold riceLevelCrossingRate
  rfl

/-- `riceLevelCrossingRate` is nonnegative whenever the joint density `f` is nonnegative on
`{Z} × (0, ∞)`. -/
theorem riceLevelCrossingRate_nonneg {f : ℝ × ℝ → ℝ} {Z : ℝ}
    (hf : ∀ w_dot > 0, 0 ≤ f (Z, w_dot)) :
    0 ≤ riceLevelCrossingRate f Z := by
  unfold riceLevelCrossingRate
  refine setIntegral_nonneg measurableSet_Ioi fun w_dot hw ↦ ?_
  exact mul_nonneg (le_of_lt hw) (hf w_dot hw)

/-- Average outage rate (AOR) `N_k(Z) = ∫_0^∞ ẇ f_{W_k, Ẇ_k}(Z, ẇ) dẇ` of the `k`-th dual-hop
relay branch (Equation 11). -/
def branchOutageRate {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (k : Fin M) (Z : ℝ) : ℝ :=
  riceLevelCrossingRate (f_joint k) Z

/-- Unfolding equation for `branchOutageRate`. -/
theorem branchOutageRate_def {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (k : Fin M) (Z : ℝ) :
    branchOutageRate f_joint k Z = ∫ w_dot in Ioi (0 : ℝ), w_dot * f_joint k (Z, w_dot) := by
  unfold branchOutageRate riceLevelCrossingRate
  rfl

/-- System average outage rate (AOR)
`N(Z) = ∫_0^∞ ẇ f_{W_max, Ẇ_max}(Z, ẇ) dẇ` defined via Rice's formula applied to `maxJointPDF`
(first equality in Equation 11). -/
def systemOutageRate {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (Z : ℝ) : ℝ :=
  riceLevelCrossingRate (maxJointPDF f_joint μW) Z

/-- Unfolding equation for `systemOutageRate`. -/
theorem systemOutageRate_def {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (Z : ℝ) :
    systemOutageRate f_joint μW Z =
      ∫ w_dot in Ioi (0 : ℝ), w_dot * maxJointPDF f_joint μW (Z, w_dot) := by
  unfold systemOutageRate riceLevelCrossingRate
  rfl

/-- **Equation 11 (`\label{9}`)**: Under integrability of each branch Rice integrand
`ẇ ↦ ẇ f_{W_k, Ẇ_k}(Z, ẇ)` on `(0, ∞)`, the system average outage rate decomposes as
`N(Z) = ∑_{k=1}^M P_k(Z) N_k(Z)`. -/
theorem systemOutageRate_eq_sum {M : ℕ} {f_joint : Fin M → ℝ × ℝ → ℝ}
    (μW : Fin M → Measure ℝ) {Z : ℝ}
    (hint : ∀ k : Fin M, IntegrableOn (fun w_dot : ℝ ↦ w_dot * f_joint k (Z, w_dot)) (Ioi 0)) :
    systemOutageRate f_joint μW Z =
      ∑ k : Fin M, otherBranchesOutageProb μW k Z * branchOutageRate f_joint k Z := by
  rw [systemOutageRate_def]
  have hcongr :
      (fun w_dot : ℝ ↦ w_dot * maxJointPDF f_joint μW (Z, w_dot)) =
        fun w_dot : ℝ ↦ ∑ k : Fin M,
          otherBranchesOutageProb μW k Z * (w_dot * f_joint k (Z, w_dot)) := by
    ext w_dot
    rw [maxJointPDF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr, integral_finsetSum Finset.univ
    (fun k _ ↦ (hint k).const_mul (otherBranchesOutageProb μW k Z))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, branchOutageRate_def]

/-! ### Measure-theoretic derivation of Equation 9 (`maxJointPDF`) -/

/-- Pairwise distinct branch selection values occur almost everywhere when each branch marginal law
has no atoms (`NullSingletonClass`). -/
private lemma ae_pairwise_ne_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {X : Fin M → Ω → ℝ × ℝ} {μW : Fin M → Measure ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (X k ω).1) (μW k) P)
    [∀ k, NullSingletonClass (μW k)] :
    ∀ᵐ ω ∂P, ∀ i j : Fin M, i ≠ j → (X i ω).1 ≠ (X j ω).1 := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Filter.Eventually.of_forall fun _ hne ↦ (hne rfl).elim
  · rw [ae_iff]
    have hset : {ω : Ω | ¬(i ≠ j → (X i ω).1 ≠ (X j ω).1)} =
        {ω : Ω | (X i ω).1 = (X j ω).1} := by
      ext ω; simp [hij]
    rw [hset]
    have hind_ij : IndepFun (fun ω ↦ (X i ω).1) (fun ω ↦ (X j ω).1) P :=
      (hindep.indepFun hij).comp measurable_fst measurable_fst
    have hmap_prod :
        P.map (fun ω ↦ ((X i ω).1, (X j ω).1)) = (μW i).prod (μW j) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hlaw i).aemeasurable (hlaw j).aemeasurable]
        at hind_ij
      rwa [(hlaw i).map_eq, (hlaw j).map_eq] at hind_ij
    have hprob_i : IsProbabilityMeasure (μW i) := (hlaw i).isProbabilityMeasure_iff.mp ‹_›
    have hprob_j : IsProbabilityMeasure (μW j) := (hlaw j).isProbabilityMeasure_iff.mp ‹_›
    have hpre : {ω : Ω | (X i ω).1 = (X j ω).1} =
        (fun ω ↦ ((X i ω).1, (X j ω).1)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable
      ((hlaw i).aemeasurable.prodMk (hlaw j).aemeasurable)
      (measurableSet_eq_fun measurable_fst measurable_snd), hmap_prod,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsec : ∀ x : ℝ, μW j (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have hp : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hp, measure_singleton]
    simp_rw [hsec]
    simp

/-- Local constancy of the argmax implies that at any time `t₀` where the branch values `g k t₀`
are strictly dominated by `g k₀ t₀` for all `k ≠ k₀` and each branch has derivative `g' k`, the
pointwise maximum `t ↦ maxSelectionVar (fun k ↦ g k t)` has derivative `g' k₀` at `t₀`. -/
theorem hasDerivAt_maxSelectionVar_of_strict_max {M : ℕ} [NeZero M]
    {g : Fin M → ℝ → ℝ} {g' : Fin M → ℝ} {t₀ : ℝ} {k₀ : Fin M}
    (hderiv : ∀ k, HasDerivAt (g k) (g' k) t₀)
    (hstrict : ∀ k, k ≠ k₀ → g k t₀ < g k₀ t₀) :
    HasDerivAt (fun t ↦ maxSelectionVar (fun k ↦ g k t)) (g' k₀) t₀ := by
  have hcont : ∀ k, ContinuousAt (g k) t₀ := fun k ↦ (hderiv k).continuousAt
  have hev_all : ∀ᶠ t in 𝓝 t₀, ∀ k : Fin M, k ≠ k₀ → g k t < g k₀ t := by
    rw [eventually_all]
    intro k
    by_cases hk : k = k₀
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hk).elim
    · exact (Tendsto.eventually_lt (hcont k) (hcont k₀) (hstrict k hk)).mono fun _ ht _ ↦ ht
  have heq : (fun t ↦ maxSelectionVar (fun k ↦ g k t)) =ᶠ[𝓝 t₀] g k₀ := by
    filter_upwards [hev_all] with t ht
    apply le_antisymm
    · rw [maxSelectionVar_le_iff]
      intro k
      by_cases hk : k = k₀
      · subst hk; exact le_rfl
      · exact (ht k hk).le
    · exact le_maxSelectionVar (fun k ↦ g k t) k₀
  exact (hderiv k₀).congr_of_eventuallyEq heq

/-- **Probabilistic derivation of Equation 9 (`\label{7}`)**: Let `(W_k(t), Ẇ_k(t))` be
differentiable relay selection trajectories on a probability space `(Ω, P)` whose instantaneous
state-derivative pairs `(W_k(t₀), Ẇ_k(t₀))` are mutually independent across relays `k : Fin M`
(`M ≥ 1`), with branch state marginal laws `μW k` and branch joint PDFs `f_joint k` (so
`P.map (W_k(t₀), Ẇ_k(t₀)) = volume.withDensity (ENNReal.ofReal ∘ f_joint k)`). Then the maximum
selection process `W_max(t) = max_k W_k(t)` is almost surely differentiable at `t₀`, and the pair
`(W_max(t₀), deriv W_max(t₀))` has joint Lebesgue PDF `maxJointPDF f_joint μW`:
`f_{W_max, Ẇ_max}(w, ẇ) = ∑_{k=1}^M f_{W_k, Ẇ_k}(w, ẇ) P_k(w)`. -/
theorem map_maxSelectionVar_deriv_eq_withDensity_maxJointPDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] {Wproc Wdot : Fin M → Ω → ℝ → ℝ} {t₀ : ℝ}
    {f_joint : Fin M → ℝ × ℝ → ℝ} {μW : Fin M → Measure ℝ}
    (hderiv : ∀ ω k, HasDerivAt (Wproc k ω) (Wdot k ω t₀) t₀)
    (hmeas : ∀ k, Measurable (fun ω ↦ (Wproc k ω t₀, Wdot k ω t₀)))
    (hindep : iIndepFun (fun k ω ↦ (Wproc k ω t₀, Wdot k ω t₀)) P)
    (hf_meas : ∀ k, Measurable (f_joint k))
    (hf_nn : ∀ k p, 0 ≤ f_joint k p)
    (hlaw_joint : ∀ k,
      P.map (fun ω ↦ (Wproc k ω t₀, Wdot k ω t₀)) =
        (volume : Measure (ℝ × ℝ)).withDensity (fun p ↦ ENNReal.ofReal (f_joint k p)))
    (hlaw_fst : ∀ k, HasLaw (fun ω ↦ Wproc k ω t₀) (μW k) P) :
    (∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t ↦ maxSelectionVar (fun k ↦ Wproc k ω t)) t₀) ∧
      P.map (fun ω ↦
        (maxSelectionVar (fun k ↦ Wproc k ω t₀),
          deriv (fun t ↦ maxSelectionVar (fun k ↦ Wproc k ω t)) t₀)) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun p ↦ ENNReal.ofReal (maxJointPDF f_joint μW p)) := by
  have hnull : ∀ k, NullSingletonClass (μW k) := by
    intro k
    constructor
    intro x
    rw [← (hlaw_fst k).map_eq]
    have hcomp : (fun ω ↦ Wproc k ω t₀) = Prod.fst ∘ fun ω ↦ (Wproc k ω t₀, Wdot k ω t₀) := rfl
    rw [hcomp, Measure.map_apply (measurable_fst.comp (hmeas k)) (measurableSet_singleton x)]
    have hpre : ((Prod.fst ∘ fun ω ↦ (Wproc k ω t₀, Wdot k ω t₀)) ⁻¹' ({x} : Set ℝ)) =
        (fun ω ↦ (Wproc k ω t₀, Wdot k ω t₀)) ⁻¹' ({x} ×ˢ (univ : Set ℝ)) := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (hmeas k) ((measurableSet_singleton x).prod MeasurableSet.univ),
      hlaw_joint k]
    have hvol0 : (volume : Measure (ℝ × ℝ)) ({x} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact withDensity_absolutelyContinuous _ _ hvol0
  let X : Fin M → Ω → ℝ × ℝ := fun k ω ↦ (Wproc k ω t₀, Wdot k ω t₀)
  have hae_distinct : ∀ᵐ ω ∂P, ∀ i j : Fin M, i ≠ j → (X i ω).1 ≠ (X j ω).1 :=
    ae_pairwise_ne_of_iIndepFun hindep hlaw_fst
  let Y : Ω → ℝ × ℝ := fun ω ↦
    (maxSelectionVar (fun k ↦ Wproc k ω t₀),
      deriv (fun t ↦ maxSelectionVar (fun k ↦ Wproc k ω t)) t₀)
  have hae_diff :
      ∀ᵐ ω ∂P, DifferentiableAt ℝ (fun t ↦ maxSelectionVar (fun k ↦ Wproc k ω t)) t₀ := by
    filter_upwards [hae_distinct] with ω hdist
    let k₀ := bestRelay (fun k ↦ (X k ω).1)
    have hstrict : ∀ k, k ≠ k₀ → Wproc k ω t₀ < Wproc k₀ ω t₀ := by
      intro k hk
      exact lt_of_le_of_ne (le_bestRelay (fun j ↦ (X j ω).1) k) (hdist k k₀ hk)
    exact (hasDerivAt_maxSelectionVar_of_strict_max (fun k ↦ hderiv ω k) hstrict).differentiableAt
  let E : Fin M → Set Ω := fun k ↦ {ω | ∀ i : Fin M, i ≠ k → (X i ω).1 < (X k ω).1}
  have hE_meas : ∀ k, MeasurableSet (E k) := by
    intro k
    have heq : E k = ⋂ i ∈ Finset.univ.erase k,
        {ω | (X i ω).1 < (X k ω).1} := by
      ext ω; simp [E, Finset.mem_erase]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      measurableSet_lt (measurable_fst.comp (hmeas i)) (measurable_fst.comp (hmeas k))
  have hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact lt_asymm (h1 k₂ hne.symm) (h2 k₁ hne)
  let Y₀ : Ω → ℝ × ℝ := fun ω ↦
    (∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').1) ω,
      ∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').2) ω)
  have hY₀_meas : Measurable Y₀ := by
    refine Measurable.prodMk ?_ ?_
    · exact Finset.measurable_sum _ fun k _ ↦
        (measurable_fst.comp (hmeas k)).indicator (hE_meas k)
    · exact Finset.measurable_sum _ fun k _ ↦
        (measurable_snd.comp (hmeas k)).indicator (hE_meas k)
  have hY_ae_Y₀ : Y =ᵐ[P] Y₀ := by
    filter_upwards [hae_distinct] with ω hdist
    let k₀ := bestRelay (fun k ↦ (X k ω).1)
    have hstrict : ∀ i, i ≠ k₀ → (X i ω).1 < (X k₀ ω).1 := by
      intro i hi
      exact lt_of_le_of_ne (le_bestRelay (fun j ↦ (X j ω).1) i) (hdist i k₀ hi)
    have hmem_k₀ : ω ∈ E k₀ := hstrict
    have hnot_mem : ∀ k, k ≠ k₀ → ω ∉ E k := by
      intro k hk hmem
      exact Set.disjoint_left.mp (hE_disj hk) hmem hmem_k₀
    have hd := hasDerivAt_maxSelectionVar_of_strict_max (fun k ↦ hderiv ω k) hstrict
    have hy : Y ω = X k₀ ω :=
      Prod.ext (maxSelectionVar_eq_bestRelay (fun k ↦ Wproc k ω t₀)) hd.deriv
    have hsum1 : (∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').1) ω) = (X k₀ ω).1 := by
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hmem_k₀ _
      · intro k _ hk
        exact Set.indicator_of_notMem (hnot_mem k hk) _
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    have hsum2 : (∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').2) ω) = (X k₀ ω).2 := by
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hmem_k₀ _
      · intro k _ hk
        exact Set.indicator_of_notMem (hnot_mem k hk) _
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    rw [hy]
    exact Prod.ext hsum1.symm hsum2.symm
  refine ⟨hae_diff, ?_⟩
  rw [Measure.map_congr hY_ae_Y₀]
  ext S hS
  rw [Measure.map_apply hY₀_meas hS, withDensity_apply _ hS]
  have hunion_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ k : Fin M, E k := by
    filter_upwards [hae_distinct] with ω hdist
    rw [mem_iUnion]
    refine ⟨bestRelay (fun k ↦ (X k ω).1), fun i hi ↦ ?_⟩
    exact lt_of_le_of_ne (le_bestRelay (fun j ↦ (X j ω).1) i) (hdist i _ hi)
  have hpre_ae : (Y₀ ⁻¹' S : Set Ω) =ᵐ[P] ⋃ k : Fin M, E k ∩ X k ⁻¹' S := by
    refine hunion_ae.mono fun ω hmemU ↦ ?_
    rcases mem_iUnion.mp hmemU with ⟨k₀, hk₀⟩
    have hY₀_eq : Y₀ ω = X k₀ ω := by
      have hnot : ∀ k, k ≠ k₀ → ω ∉ E k := fun k hk hm ↦
        Set.disjoint_left.mp (hE_disj hk) hm hk₀
      have hs1 : (∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').1) ω) = (X k₀ ω).1 := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (hnot k hk) _)
          (fun h ↦ (h (Finset.mem_univ k₀)).elim), Set.indicator_of_mem hk₀]
      have hs2 : (∑ k : Fin M, (E k).indicator (fun ω' ↦ (X k ω').2) ω) = (X k₀ ω).2 := by
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (hnot k hk) _)
          (fun h ↦ (h (Finset.mem_univ k₀)).elim), Set.indicator_of_mem hk₀]
      exact Prod.ext hs1 hs2
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hYS
      refine ⟨k₀, hk₀, ?_⟩
      rwa [← hY₀_eq]
    · rintro ⟨k, hk, hXS⟩
      have hkk₀ : k = k₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (hE_disj hne) hk hk₀
      subst hkk₀
      rwa [hY₀_eq]
  rw [measure_congr hpre_ae, measure_iUnion
    (fun k₁ k₂ hne ↦ (hE_disj hne).mono inter_subset_left inter_subset_left)
    (fun k ↦ (hE_meas k).inter (hmeas k hS)), tsum_fintype]
  have hterm : ∀ k : Fin M,
      P (E k ∩ X k ⁻¹' S) =
        ∫⁻ p in S, ENNReal.ofReal (f_joint k p * otherBranchesOutageProb μW k p.1) := by
    intro k
    let W_other : Ω → ({i : Fin M // i ≠ k} → ℝ) := fun ω i ↦ (X i.1 ω).1
    have hWo_meas : Measurable W_other :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (hmeas i.1)
    have hind_k_other : IndepFun (X k) W_other P := by
      have hind_finset := hindep.indepFun_finset ({k} : Finset (Fin M)) (Finset.univ.erase k)
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k Finset.univ)) hmeas
      let φ₁ : (({j : Fin M // j ∈ ({k} : Finset (Fin M))} → ℝ × ℝ)) → ℝ × ℝ :=
        fun g ↦ g ⟨k, Finset.mem_singleton_self k⟩
      let φ₂ : (({j : Fin M // j ∈ Finset.univ.erase k} → ℝ × ℝ)) →
          ({i : Fin M // i ≠ k} → ℝ) :=
        fun g i ↦ (g ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩⟩).1
      have hφ₁ : Measurable φ₁ := measurable_pi_apply _
      have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (measurable_pi_apply _)
      exact hind_finset.comp hφ₁ hφ₂
    let A : Set ((ℝ × ℝ) × ({i : Fin M // i ≠ k} → ℝ)) :=
      {q | q.1 ∈ S ∧ ∀ i : {i : Fin M // i ≠ k}, q.2 i < q.1.1}
    have hA_meas : MeasurableSet A := by
      have heqA : A = (Prod.fst ⁻¹' S) ∩
          ⋂ i : {i : Fin M // i ≠ k},
            {q : (ℝ × ℝ) × ({i : Fin M // i ≠ k} → ℝ) | q.2 i < q.1.1} := by
        ext q; simp [A]
      rw [heqA]
      refine (hS.preimage measurable_fst).inter (MeasurableSet.iInter fun i ↦ ?_)
      exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
        (measurable_fst.comp measurable_fst)
    have hpreA : (E k ∩ X k ⁻¹' S) = (fun ω ↦ (X k ω, W_other ω)) ⁻¹' A := by
      ext ω
      simp only [E, W_other, A, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, Subtype.forall]
      exact and_comm
    rw [hpreA, ← Measure.map_apply ((hmeas k).prodMk hWo_meas) hA_meas,
      (indepFun_iff_map_prod_eq_prod_map_map (hmeas k).aemeasurable hWo_meas.aemeasurable).mp
        hind_k_other,
      Measure.prod_apply hA_meas]
    have hsec : ∀ p : ℝ × ℝ,
        (P.map W_other) (Prod.mk p ⁻¹' A) =
          S.indicator (fun q ↦ ENNReal.ofReal (otherBranchesOutageProb μW k q.1)) p := by
      intro p
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS]
        have hpre_p : Prod.mk p ⁻¹' A = {u : {i : Fin M // i ≠ k} → ℝ | ∀ i, u i < p.1} := by
          ext u; simp [A, hpS]
        have hu_meas : MeasurableSet {u : {i : Fin M // i ≠ k} → ℝ | ∀ i, u i < p.1} := by
          have hequ : {u : {i : Fin M // i ≠ k} → ℝ | ∀ i, u i < p.1} =
              ⋂ i : {i : Fin M // i ≠ k}, (fun u : {i : Fin M // i ≠ k} → ℝ ↦ u i) ⁻¹' Iio p.1 := by
            ext u; simp
          rw [hequ]
          exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Iio
        rw [hpre_p, Measure.map_apply hWo_meas hu_meas]
        have hlt_eq_le :
            ({ω : Ω | ∀ i : {i : Fin M // i ≠ k}, (X i.1 ω).1 < p.1} : Set Ω) =ᵐ[P]
              {ω : Ω | ∀ i : {i : Fin M // i ≠ k}, (X i.1 ω).1 ≤ p.1} := by
          have hex : ∀ i : {i : Fin M // i ≠ k}, ∀ᵐ ω ∂P, (X i.1 ω).1 ≠ p.1 := by
            intro i
            rw [ae_iff]
            have hsing : {ω : Ω | ¬(X i.1 ω).1 ≠ p.1} = (fun ω ↦ (X i.1 ω).1) ⁻¹' {p.1} := by
              ext ω; simp
            rw [hsing, ← Measure.map_apply_of_aemeasurable (hlaw_fst i.1).aemeasurable
              (measurableSet_singleton p.1), (hlaw_fst i.1).map_eq, measure_singleton]
          refine (eventually_all.mpr hex).mono fun ω hne ↦ ?_
          exact ⟨fun h i ↦ (h i).le, fun h i ↦ lt_of_le_of_ne (h i) (hne i)⟩
        have hpre_w : W_other ⁻¹' {u : {i : Fin M // i ≠ k} → ℝ | ∀ i, u i < p.1} =
            {ω : Ω | ∀ i : {i : Fin M // i ≠ k}, (X i.1 ω).1 < p.1} := rfl
        rw [hpre_w, measure_congr hlt_eq_le]
        have hsub : {ω : Ω | ∀ i : {i : Fin M // i ≠ k}, (X i.1 ω).1 ≤ p.1} =
            {ω : Ω | ∀ i : Fin M, i ≠ k → (X i ω).1 ≤ p.1} := by
          ext ω; simp
        rw [hsub]
        have hind_fst : iIndepFun (fun i ω ↦ (X i ω).1) P :=
          hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
        have hreal := measureReal_otherBranches_le_eq_otherBranchesOutageProb
          hind_fst hlaw_fst k p.1
        rw [← hreal, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
      · rw [Set.indicator_of_notMem hpS]
        have hpre_p : Prod.mk p ⁻¹' A = ∅ := by ext u; simp [A, hpS]
        rw [hpre_p, measure_empty]
    simp_rw [hsec]
    rw [hlaw_joint k, lintegral_withDensity_eq_lintegral_mul _
      (Measurable.ennreal_ofReal (hf_meas k))
      ((Measurable.ennreal_ofReal (by
        unfold otherBranchesOutageProb
        exact Finset.measurable_prod _ fun i _ ↦
          (monotone_cdf (μW i)).measurable.comp measurable_fst)).indicator hS)]
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun p ↦ ?_
    by_cases hpS : p ∈ S
    · rw [Pi.mul_apply, Set.indicator_of_mem hpS, Set.indicator_of_mem hpS,
        ← ENNReal.ofReal_mul (hf_nn k p)]
    · rw [Pi.mul_apply, Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS, mul_zero]
  calc
    (∑ k : Fin M, P (E k ∩ X k ⁻¹' S))
        = ∑ k : Fin M,
            ∫⁻ p in S, ENNReal.ofReal (f_joint k p * otherBranchesOutageProb μW k p.1) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∫⁻ p in S,
          ∑ k : Fin M, ENNReal.ofReal (f_joint k p * otherBranchesOutageProb μW k p.1) :=
          (lintegral_finsetSum Finset.univ
            (f := fun (k : Fin M) (p : ℝ × ℝ) ↦
              ENNReal.ofReal (f_joint k p * otherBranchesOutageProb μW k p.1))
            fun k _ ↦ Measurable.ennreal_ofReal
              ((hf_meas k).mul (by
                unfold otherBranchesOutageProb
                exact Finset.measurable_prod _ fun i _ ↦
                  (monotone_cdf (μW i)).measurable.comp measurable_fst))).symm
    _ = ∫⁻ p in S, ENNReal.ofReal (maxJointPDF f_joint μW p) := by
          refine setLIntegral_congr_fun hS (fun p _ ↦ ?_)
          rw [maxJointPDF_def, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
            mul_nonneg (hf_nn k p) (otherBranchesOutageProb_nonneg μW k p.1))]

/-! ### Average Outage Duration (AOD, Equation 12) -/

/-- Average outage duration (AOD) `T(Z) = Pr{W_max ≤ Z} / N(Z)` defined as the ratio of the
system outage probability `maxOutageProb μW Z` to the system outage rate `N_sys` (first equality
in Equation 12). -/
def systemOutageDuration {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (Z : ℝ) : ℝ :=
  maxOutageProb μW Z / systemOutageRate f_joint μW Z

/-- Unfolding equation for `systemOutageDuration`. -/
theorem systemOutageDuration_def {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ) (μW : Fin M → Measure ℝ)
    (Z : ℝ) :
    systemOutageDuration f_joint μW Z =
      maxOutageProb μW Z / systemOutageRate f_joint μW Z := by
  unfold systemOutageDuration
  rfl

/-- **Equation 12, middle expression (`\label{10}`)**:
`T(Z) = N(Z)⁻¹ * ∏_{k=1}^M F_{W_k}(Z)`. -/
theorem systemOutageDuration_eq_inv_mul_prod {M : ℕ} (f_joint : Fin M → ℝ × ℝ → ℝ)
    (μW : Fin M → Measure ℝ) (Z : ℝ) :
    systemOutageDuration f_joint μW Z =
      (systemOutageRate f_joint μW Z)⁻¹ * ∏ k : Fin M, cdf (μW k) Z := by
  rw [systemOutageDuration_def, maxOutageProb_def, div_eq_inv_mul]

/-- **Equation 12, reciprocal-sum identity (`\label{10}`)**: When each branch CDF `F_{W_k}(Z)` is
nonzero and each branch Rice integrand is integrable on `(0, ∞)`, the average outage duration
satisfies
`T(Z) = (∑_{k=1}^M N_k(Z) / F_{W_k}(Z))⁻¹`. -/
theorem systemOutageDuration_eq_inv_sum_div {M : ℕ} {f_joint : Fin M → ℝ × ℝ → ℝ}
    {μW : Fin M → Measure ℝ} {Z : ℝ}
    (hint : ∀ k : Fin M, IntegrableOn (fun w_dot : ℝ ↦ w_dot * f_joint k (Z, w_dot)) (Ioi 0))
    (hcdf : ∀ k : Fin M, cdf (μW k) Z ≠ 0) :
    systemOutageDuration f_joint μW Z =
      (∑ k : Fin M, branchOutageRate f_joint k Z / cdf (μW k) Z)⁻¹ := by
  have hprod_ne : maxOutageProb μW Z ≠ 0 := by
    rw [maxOutageProb_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hcdf k
  rw [systemOutageDuration_def, systemOutageRate_eq_sum μW hint]
  have hsum_eq :
      (∑ k : Fin M, otherBranchesOutageProb μW k Z * branchOutageRate f_joint k Z) =
        maxOutageProb μW Z * ∑ k : Fin M, branchOutageRate f_joint k Z / cdf (μW k) Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [maxOutageProb_eq_cdf_mul_otherBranchesOutageProb μW k Z]
    have hck := hcdf k
    field_simp [hck]
  rw [hsum_eq, div_mul_eq_div_div, div_self hprod_ne, one_div]

end

end Papers.arxiv_1005_0732
