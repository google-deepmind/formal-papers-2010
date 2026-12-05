module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.VariationalAndResolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Simple-Logit Monopoly Model, Extended $\zeta$-Map, and Optimal Scalar Price (`VIExample`)

Model definitions, regularity properties, closed-form extended $\zeta$-markup map, global
continuity and uniform bounds, and existence/uniqueness of the scalar equilibrium price for the
$J$-product and 2-product simple-Logit monopoly of Example `VIExample` (`othermethods.tex`,
Section 5.1, lines 36–111) in Morrow & Skerlos (`arXiv:1012.5836v1`). Companion modules:
- `Papers/arxiv_1012_5836/VIMonopolyOptimality.lean`: fixed-point uniqueness of `c + ζ`, diagonal
  profit Hessian negative-definiteness, and strict global monopoly profit optimality.
- `Papers/arxiv_1012_5836/VIExample.lean`: two-product sub-equilibria and classification of all
  four distinct variational inequality solutions vs. the unique profit-maximizing fixed point.

## Main declarations
- `Papers.arxiv_1012_5836.viMonopolyModel`, `Papers.arxiv_1012_5836.viExampleModel`,
  `Papers.arxiv_1012_5836.viMonopolyModel_subModel`: general $J$-product and 2-product (`J = 2`)
  simple-Logit monopoly models and sub-market restriction.
- `Papers.arxiv_1012_5836.viMonopolyModel_isMixedLogitUtility`,
  `Papers.arxiv_1012_5836.viMonopolyModel_hasStrictlyNegUtilityDeriv`,
  `Papers.arxiv_1012_5836.viMonopolyModel_hasDominatedVanishingLambda`: regularity assumptions.
- `Papers.arxiv_1012_5836.viMonopolyModel_zetaExt_apply`,
  `Papers.arxiv_1012_5836.viMonopolyModel_continuous_and_bounded_zetaExt`: closed-form formula
  $\zeta_k(\mathbf{p}) = \pi(\mathbf{p}) + \max((\varsigma - p_k)/\alpha, 0)$, global continuity,
  and uniform boundedness on $[0, \infty)^J$.
- `Papers.arxiv_1012_5836.viMonopolyScalarEq`,
  `Papers.arxiv_1012_5836.existsUnique_viMonopolyScalarEq_zero`,
  `Papers.arxiv_1012_5836.viMonopolyOptPrice`, `Papers.arxiv_1012_5836.viMonopolyOptVec`,
  `Papers.arxiv_1012_5836.viMonopolyOptPrice_spec`: scalar equilibrium equation and unique root
  $q^* \in (c, \varsigma)$.

## Source correspondence
- `othermethods.tex`, Section 5.1 (lines 36–80):
  Example `\label{VIExample}` model setup, $\bsym{\zeta}$-map extension, and scalar root equation.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section VIMonopolyModel

/-- General `J`-product simple-Logit monopoly with uniform marginal cost `c ≥ 0`, finite
reservation price `ς > c`, price sensitivity `α`, product shifts `v : Fin J → ℝ`, and outside-good
utility `ϑ`. -/
noncomputable def viMonopolyModel (J : ℕ) (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς)
    (v : Fin J → ℝ) (ϑ : ℝ) : MixedLogitModel Unit J 1 :=
  simpleLogitModel (fun _ ↦ 0) (fun _ ↦ c) (fun _ ↦ hc)
    (fun _ p ↦ α * Real.log (ς - p)) v ϑ (ENNReal.ofReal ς)
    (ENNReal.ofReal_pos.mpr (lt_of_le_of_lt hc hς))

/-- Two-product (`J = 2`) simple-Logit monopoly of Example `VIExample`. -/
noncomputable def viExampleModel (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς)
    (v : Fin 2 → ℝ) (ϑ : ℝ) : MixedLogitModel Unit 2 1 :=
  viMonopolyModel 2 c ς α hc hς v ϑ

lemma viMonopolyModel_def (J : ℕ) (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    viMonopolyModel J c ς α hc hς v ϑ =
      simpleLogitModel (fun _ ↦ 0) (fun _ ↦ c) (fun _ ↦ hc)
        (fun _ p ↦ α * Real.log (ς - p)) v ϑ (ENNReal.ofReal ς)
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_lt hc hς)) := rfl

lemma viExampleModel_def (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς) (v : Fin 2 → ℝ) (ϑ : ℝ) :
    viExampleModel c ς α hc hς v ϑ = viMonopolyModel 2 c ς α hc hς v ϑ := rfl

/-- Restricting `viMonopolyModel` to a subset of products via `e : Fin J' ↪ Fin J` yields
`viMonopolyModel J'` with restricted utility shifts `v ∘ e`. -/
theorem viMonopolyModel_subModel {J J' : ℕ} (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς)
    (v : Fin J → ℝ) (ϑ : ℝ) (e : Fin J' ↪ Fin J) :
    (viMonopolyModel J c ς α hc hς v ϑ).subModel e =
      viMonopolyModel J' c ς α hc hς (fun i ↦ v (e i)) ϑ := rfl

/-- Derivative of `x ↦ α * log (ς - x)` at `q < ς`. -/
lemma vi_hasDerivAt_log {α ς q : ℝ} (hq : q < ς) :
    HasDerivAt (fun x ↦ α * Real.log (ς - x)) (-α / (ς - q)) q := by
  have hlin : HasDerivAt (fun x ↦ ς - x) (-1) q := by
    simpa using (hasDerivAt_const q ς).fun_sub (hasDerivAt_id' q)
  convert (hlin.log (sub_pos.mpr hq).ne').const_mul α using 1; ring

/-- Equivalence `ENNReal.ofReal q < ENNReal.ofReal ς ↔ q < ς` when `0 < ς`. -/
lemma vi_ofReal_lt_iff {ς : ℝ} (hς_pos : 0 < ς) (q : ℝ) :
    ENNReal.ofReal q < ENNReal.ofReal ς ↔ q < ς := by
  by_cases hq : 0 < q
  · exact ENNReal.ofReal_lt_ofReal_iff hς_pos
  · have hle : q ≤ 0 := not_lt.mp hq
    simp [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.ofReal_pos.mpr hς_pos,
      lt_of_le_of_lt hle hς_pos]

/-- Reservation price bound `ςStar = ENNReal.ofReal ς` for `viMonopolyModel`. -/
theorem viMonopolyModel_ςStar (J : ℕ) (c ς α : ℝ) (hc : 0 ≤ c) (hς : c < ς)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    m.ςStar = ENNReal.ofReal ς ∧ m.ςStar ≠ ⊤ ∧ m.ςStar.toReal = ς := by
  dsimp only
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have h1 : (viMonopolyModel J c ς α hc hς v ϑ).ςStar = ENNReal.ofReal ς :=
    simpleLogitModel_ςStar _ _ _ _ _ _ _ _
  exact ⟨h1, h1 ▸ ENNReal.ofReal_ne_top, h1 ▸ ENNReal.toReal_ofReal hς_pos.le⟩

/-- Closed-form `expUtil` for `viMonopolyModel` (`0 < α`):
`m.expUtil j () q = exp (v j) * (max (ς - q) 0) ^ α`. -/
theorem viMonopolyModel_expUtil {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς) (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) (j : Fin J) (q : ℝ) :
    (viMonopolyModel J c ς α hc hς v ϑ).expUtil j () q =
      Real.exp (v j) * (max (ς - q) 0) ^ α := by
  set m := viMonopolyModel J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  by_cases hq : q < ς
  · have hlt : ENNReal.ofReal q < m.ς () := (vi_ofReal_lt_iff hς_pos q).mpr hq
    have hpos : 0 < ς - q := sub_pos.mpr hq
    rw [m.expUtil_of_lt hlt, max_eq_left hpos.le]
    change Real.exp (α * Real.log (ς - q) + v j) = _
    rw [Real.exp_add, mul_comm α, ← Real.rpow_def_of_pos hpos, mul_comm]
  · have hge : ς ≤ q := not_lt.mp hq
    have hle : m.ς () ≤ ENNReal.ofReal q := not_lt.mp (mt (vi_ofReal_lt_iff hς_pos q).mp hq)
    rw [m.expUtil_of_le hle, max_eq_right (sub_nonpos.mpr hge), Real.zero_rpow hα.ne', mul_zero]

/-- Standing utility assumption `IsMixedLogitUtility` for `viMonopolyModel` (`0 < α`). -/
theorem viMonopolyModel_isMixedLogitUtility {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    (viMonopolyModel J c ς α hc hς v ϑ).IsMixedLogitUtility := by
  let m := viMonopolyModel J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have hset : ∀ j : Fin J, {p : ℝ | 0 < p ∧ ENNReal.ofReal p < m.ς ()} = Set.Ioo 0 ς := by
    intro _; ext p; simp [m, viMonopolyModel_def, vi_ofReal_lt_iff hς_pos]
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun j ↦ ⟨fun _ ↦
    (measurable_of_finite _).aestronglyMeasurable,
    Eventually.of_forall fun _ ↦ ⟨?_, ?_, fun htop ↦ absurd htop ENNReal.ofReal_ne_top,
      fun _ ↦ ?_⟩⟩⟩
  · rw [hset j]
    exact ContDiffOn.const_smul α (ContDiffOn.log
      (contDiff_const.sub contDiff_id).contDiffOn fun x hx ↦ (sub_pos.mpr hx.2).ne')
  · rw [hset j]
    intro x hx y hy hxy
    change α * Real.log (ς - y) < α * Real.log (ς - x)
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (sub_pos.mpr hy.2) (by linarith)) hα
  · change Tendsto (fun p ↦ α * Real.log (ς - p))
      (𝓝[<] (ENNReal.ofReal ς).toReal) atBot
    rw [ENNReal.toReal_ofReal hς_pos.le]
    have hsub : Tendsto (fun p : ℝ ↦ ς - p) (𝓝[<] ς) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc_sub : Continuous (fun p : ℝ ↦ ς - p) := continuous_const.sub continuous_id
        have h0 := hc_sub.continuousWithinAt (x := ς) (s := Set.Iio ς)
        rwa [ContinuousWithinAt, sub_self] at h0,
        by filter_upwards [self_mem_nhdsWithin] with p hp; exact sub_pos.mpr hp⟩
    exact Filter.Tendsto.const_mul_atBot hα (Real.tendsto_log_nhdsGT_zero.comp hsub)

/-- Standing utility assumption `HasStrictlyNegUtilityDeriv` for `viMonopolyModel` (`0 < α`). -/
theorem viMonopolyModel_hasStrictlyNegUtilityDeriv {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    (viMonopolyModel J c ς α hc hς v ϑ).HasStrictlyNegUtilityDeriv := by
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  intro j
  refine Eventually.of_forall fun _ p _ hpς ↦ ?_
  have hp_lt : p < ς := (vi_ofReal_lt_iff hς_pos p).mp hpς
  change deriv (fun x ↦ α * Real.log (ς - x)) p < 0
  rw [(vi_hasDerivAt_log hp_lt).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (sub_pos.mpr hp_lt)

/-- For `1 < α`, `viMonopolyModel` satisfies `HasDominatedVanishingLambda` (and hence
`HasVanishingLambdaAssump` and `HasLeibnizRuleCondition`). -/
theorem viMonopolyModel_hasDominatedVanishingLambda {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 1 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    (viMonopolyModel J c ς α hc hς v ϑ).HasDominatedVanishingLambda := by
  set m := viMonopolyModel J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hςStar := (viMonopolyModel_ςStar J c ς α hc hς v ϑ).1
  have hbound : ∀ (j : Fin J) (q : ℝ),
      m.psiDom j () q ≤ α * Real.exp (v j - ϑ) * (max (ς - q) 0) ^ (α - 1) := by
    intro j q
    by_cases hq : q < ς
    · have hlt : ENNReal.ofReal q < m.ς () := (vi_ofReal_lt_iff hς_pos q).mpr hq
      have hpos : 0 < ς - q := sub_pos.mpr hq
      rw [m.psiDom_of_lt hlt, viMonopolyModel_expUtil hc hς hα_pos v ϑ j q, max_eq_left hpos.le]
      have hdw : deriv (m.w j ()) q = -α / (ς - q) := (vi_hasDerivAt_log hq).deriv
      have hϑ : m.ϑ () = ϑ := rfl
      rw [hdw, hϑ, abs_div, abs_neg, abs_of_pos hα_pos, abs_of_pos hpos]
      have hdiv_le : Real.exp (v j) * (ς - q) ^ α /
          (Real.exp ϑ + Real.exp (v j) * (ς - q) ^ α) ≤
          Real.exp (v j - ϑ) * (ς - q) ^ α := by
        rw [Real.exp_sub, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le α)) (Real.exp_pos _)
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le α)))
      calc α / (ς - q) * (Real.exp (v j) * (ς - q) ^ α /
            (Real.exp ϑ + Real.exp (v j) * (ς - q) ^ α))
          ≤ α / (ς - q) * (Real.exp (v j - ϑ) * (ς - q) ^ α) :=
            mul_le_mul_of_nonneg_left hdiv_le (div_pos hα_pos hpos).le
        _ = α * Real.exp (v j - ϑ) * ((ς - q) ^ α / (ς - q) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = α * Real.exp (v j - ϑ) * (ς - q) ^ (α - 1) := by rw [← Real.rpow_sub hpos]
    · have hle : m.ς () ≤ ENNReal.ofReal q := not_lt.mp (mt (vi_ofReal_lt_iff hς_pos q).mp hq)
      rw [m.psiDom_of_le hle]
      exact mul_nonneg (mul_nonneg hα_pos.le (Real.exp_pos _).le)
        (Real.rpow_nonneg (le_max_right _ _) _)
  rw [m.hasDominatedVanishingLambda_def]
  intro j
  refine ⟨Eventually.of_forall fun _ ↦ ⟨fun htop ↦ absurd htop ENNReal.ofReal_ne_top, fun _ ↦ ?_⟩,
    fun _ ↦ ς * (α * Real.exp (v j - ϑ) * ς ^ (α - 1)), 0, le_rfl,
    by rw [hςStar, ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hς_pos,
    Integrable.of_finite,
    fun _ ↦ mul_nonneg hς_pos.le (mul_nonneg (mul_nonneg hα_pos.le (Real.exp_pos _).le)
      (Real.rpow_nonneg hς_pos.le _)),
    fun _ _ _ ↦ (measurable_of_finite _).aestronglyMeasurable,
    Eventually.of_forall fun _ q hq0 hqς ↦ ?_⟩
  · change Tendsto (fun q ↦ q * m.psiDom j () q)
      (𝓝[<] (ENNReal.ofReal ς).toReal) (nhds 0)
    rw [ENNReal.toReal_ofReal hς_pos.le]
    have hrpow0 : Tendsto (fun q : ℝ ↦ (max (ς - q) 0) ^ (α - 1)) (𝓝[<] ς) (nhds 0) := by
      have hcont : Continuous (fun q : ℝ ↦ (max (ς - q) 0) ^ (α - 1)) :=
        ((continuous_const.sub continuous_id).max continuous_const).rpow_const
          fun _ ↦ Or.inr (sub_pos.mpr hα).le
      have hcwa := hcont.continuousWithinAt (x := ς) (s := Set.Iio ς)
      rw [ContinuousWithinAt, sub_self, max_self, Real.zero_rpow (sub_pos.mpr hα).ne'] at hcwa
      exact hcwa
    have hupper : Tendsto (fun q : ℝ ↦ q * (α * Real.exp (v j - ϑ) * (max (ς - q) 0) ^ (α - 1)))
        (𝓝[<] ς) (nhds 0) := by
      have hmul_c := (tendsto_const_nhds (x := α * Real.exp (v j - ϑ))).mul hrpow0
      simpa using Tendsto.mul continuous_id.continuousWithinAt hmul_c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (by filter_upwards [Ioo_mem_nhdsLT hς_pos] with q hq
          exact mul_nonneg hq.1.le (m.psiDom_nonneg j () q)) ?_
    filter_upwards [Ioo_mem_nhdsLT hς_pos] with q hq
    exact mul_le_mul_of_nonneg_left (hbound j q) hq.1.le
  · have hq_lt : q < ς := by rw [hςStar] at hqς; exact (vi_ofReal_lt_iff hς_pos q).mp hqς
    have hmax_le : max (ς - q) 0 ≤ ς := max_le (by linarith) hς_pos.le
    have hc_nn : 0 ≤ α * Real.exp (v j - ϑ) := mul_nonneg hα_pos.le (Real.exp_pos _).le
    calc q * m.psiDom j () q
        ≤ q * (α * Real.exp (v j - ϑ) * (max (ς - q) 0) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hbound j q) hq0.le
      _ ≤ ς * (α * Real.exp (v j - ϑ) * ς ^ (α - 1)) :=
          mul_le_mul hq_lt.le
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (le_max_right _ _) hmax_le (sub_pos.mpr hα).le) hc_nn)
            (mul_nonneg hc_nn (Real.rpow_nonneg (le_max_right _ _) _)) hς_pos.le

/-- Pointwise diagonal scaling, $\zeta$-markup, profit partial derivative, and combined gradient
formulas for `viMonopolyModel` whenever `p k < ς`. -/
lemma viMonopolyModel_top_identities {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ} {k : Fin J} (hpk : p k < ς) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    m.lambdaDiag p k = (-α / (ς - p k)) * m.choiceProb k p ∧
      m.lambdaDiag p k < 0 ∧
      m.zetaComp p k = m.profit 0 p + (ς - p k) / α ∧
      HasDerivAt (fun t ↦ m.profit 0 (Function.update p k t))
        (m.lambdaDiag p k * (p k - c - m.profit 0 p - (ς - p k) / α)) (p k) ∧
      m.combinedGrad p k = m.lambdaDiag p k * (p k - c - m.profit 0 p - (ς - p k) / α) := by
  dsimp only
  set m := viMonopolyModel J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have hlt : ENNReal.ofReal (p k) < m.ς () := (vi_ofReal_lt_iff hς_pos (p k)).mpr hpk
  have hact : () ∈ m.activeSet (p k) := m.mem_activeSet_iff.mpr hlt
  have hdw : deriv (m.w k ()) (p k) = -α / (ς - p k) := (vi_hasDerivAt_log hpk).deriv
  have hcp_eq : ∀ j : Fin J, m.choiceProb j p = m.logitProb j () p :=
    fun j ↦ simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p
  have hlam : m.lambdaDiag p k = (-α / (ς - p k)) * m.choiceProb k p := by
    rw [m.lambdaDiag_apply,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun θ hθ ↦ by cases θ; exact absurd hact hθ)]
    have hμ : m.μ = MeasureTheory.Measure.dirac () := by
      simp [m, viMonopolyModel_def]
    rw [hμ, MeasureTheory.integral_dirac, hdw, hcp_eq k]
  have hprob_pos : 0 < m.choiceProb k p := by
    rw [hcp_eq k]; exact m.logitProb_pos_of_mem_activeSet hact
  have hdw_neg : -α / (ς - p k) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (sub_pos.mpr hpk)
  have hlam_neg : m.lambdaDiag p k < 0 := by
    rw [hlam]; exact mul_neg_of_neg_of_pos hdw_neg hprob_pos
  have hgam : ∀ j : Fin J, m.gammaMat p j k =
      m.choiceProb j p * m.choiceProb k p * (-α / (ς - p k)) := by
    intro j
    rw [m.gammaMat_apply, hcp_eq j, hcp_eq k]
    have hμ : m.μ = MeasureTheory.Measure.dirac () := by
      simp [m, viMonopolyModel_def]
    by_cases hj : () ∈ m.activeSet (p j)
    · rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun θ hθ ↦ by cases θ; exact absurd ⟨hj, hact⟩ hθ),
        hμ, MeasureTheory.integral_dirac, hdw]
    · have hp0 : m.logitProb j () p = 0 := m.logitProb_eq_zero_of_notMem_activeSet hj
      have hempty : m.activeSet (p j) ∩ m.activeSet (p k) = ∅ := by
        ext θ; cases θ; simp [hj]
      rw [hempty, MeasureTheory.setIntegral_empty, hp0, zero_mul, zero_mul]
  have hprof_sum : m.profit 0 p = ∑ j : Fin J, m.choiceProb j p * (p j - c) := by
    simp [m, viMonopolyModel_def, MixedLogitModel.profit_def]
  have hzeta : m.zetaComp p k = m.profit 0 p + (ς - p k) / α := by
    rw [m.zetaComp_apply, hlam, hprof_sum]
    have hsum : (∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j)
        else 0) = ((-α / (ς - p k)) * m.choiceProb k p) *
          ∑ j : Fin J, m.choiceProb j p * (p j - c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj : m.firm j = 0 := rfl
      have hfk : m.firm k = 0 := rfl
      have hcj : m.cost j = c := rfl
      simp only [hfj, hfk, ↓reduceIte, hcj, hgam j]; ring
    rw [hsum]
    have hsub_ne : ς - p k ≠ 0 := (sub_pos.mpr hpk).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hcp_ne : m.choiceProb k p ≠ 0 := hprob_pos.ne'
    field_simp [hsub_ne, hα_ne, hcp_ne]; ring
  have hcp_hd : ∀ j : Fin J, HasDerivAt (fun t ↦ m.choiceProb j (Function.update p k t))
      ((if j = k then m.lambdaDiag p k else 0) - m.gammaMat p j k) (p k) := by
    intro j
    have hfun : (fun t ↦ m.choiceProb j (Function.update p k t)) =
        fun t ↦ m.logitProb j () (Function.update p k t) := by
      ext t; exact simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j _
    rw [hfun]
    have hd := m.hasDerivAt_logitProb_of_mem_activeSet (j := j) hact (vi_hasDerivAt_log hpk)
    refine hd.congr_deriv ?_
    rw [hlam, hgam j, hcp_eq j, hcp_eq k]; split_ifs <;> ring
  have hprof_hd := m.hasDerivAt_profit_of_hasDerivAt_choiceProb (f := 0) (k := k) (p := p)
    rfl (fun j _ ↦ hcp_hd j)
  have hderiv_eq : ((∑ j : Fin J, if m.firm j = 0 then
      ((if j = k then m.lambdaDiag p k else 0) - m.gammaMat p j k) * (p j - m.cost j) else 0) +
      m.choiceProb k p) = m.lambdaDiag p k * (p k - c - m.profit 0 p - (ς - p k) / α) := by
    have hsplit : (∑ j : Fin J, if m.firm j = 0 then
        ((if j = k then m.lambdaDiag p k else 0) - m.gammaMat p j k) * (p j - m.cost j) else 0) =
        m.lambdaDiag p k * (p k - c) -
          ∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j) else 0 := by
      have h1 : (∑ x : Fin J, if m.firm x = 0 then
          ((if x = k then m.lambdaDiag p k else 0) - m.gammaMat p x k) * (p x - m.cost x) else 0) =
          (∑ x : Fin J, if x = k then m.lambdaDiag p k * (p x - c) else 0) -
            ∑ x : Fin J, if m.firm x = m.firm k then
              m.gammaMat p x k * (p x - m.cost x) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfx : m.firm x = 0 := rfl
        have hfk : m.firm k = 0 := rfl
        have hcx : m.cost x = c := rfl
        simp only [hfx, hfk, hcx, ↓reduceIte]; split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq' Finset.univ k]; simp
    rw [hsplit]
    have hlam_ne : m.lambdaDiag p k ≠ 0 := hlam_neg.ne
    have hmul : (∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j)
        else 0) - m.choiceProb k p = m.lambdaDiag p k * (m.profit 0 p + (ς - p k) / α) := by
      calc (∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j) else 0) -
            m.choiceProb k p
          = m.lambdaDiag p k * m.zetaComp p k := by rw [m.zetaComp_apply]; field_simp [hlam_ne]
        _ = m.lambdaDiag p k * (m.profit 0 p + (ς - p k) / α) := by rw [hzeta]
    linarith
  have hprof_hd' := hprof_hd.congr_deriv hderiv_eq
  have hgrad : m.combinedGrad p k =
      m.lambdaDiag p k * (p k - c - m.profit 0 p - (ς - p k) / α) := by
    have hfk0 : m.firm k = 0 := rfl
    rw [m.combinedGrad_apply, hfk0, partialDeriv_def, hprof_hd'.deriv]
  exact ⟨hlam, hlam_neg, hzeta, hprof_hd', hgrad⟩

/-- Global continuity of choice probabilities and monopoly profit on `ℝ^J` for `viMonopolyModel`
(`0 < α`). -/
theorem viMonopolyModel_continuous_profit {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    (∀ j : Fin J, Continuous (m.choiceProb j)) ∧ Continuous (m.profit 0) := by
  dsimp only
  let m := viMonopolyModel J c ς α hc hς v ϑ
  have hexp_cont : ∀ j : Fin J, Continuous (fun p : Fin J → ℝ ↦ m.expUtil j () (p j)) := by
    intro j
    have hfn : (fun p : Fin J → ℝ ↦ m.expUtil j () (p j)) =
        fun p : Fin J → ℝ ↦ Real.exp (v j) * (max (ς - p j) 0) ^ α := by
      ext p; exact viMonopolyModel_expUtil hc hς hα v ϑ j (p j)
    rw [hfn]
    exact continuous_const.mul
      (((continuous_const.sub (continuous_apply j)).max continuous_const).rpow_const
        fun _ ↦ Or.inr hα.le)
  have hden_cont : Continuous (fun p : Fin J → ℝ ↦ m.denom () p) := by
    have hfn : (fun p : Fin J → ℝ ↦ m.denom () p) =
        fun p : Fin J → ℝ ↦ Real.exp ϑ + ∑ i : Fin J, m.expUtil i () (p i) := by
      ext p; exact m.denom_def () p
    rw [hfn]
    exact continuous_const.add
      (continuous_iff_continuousAt.mpr fun p ↦
        tendsto_finsetSum _ fun i _ ↦ (hexp_cont i).continuousAt)
  have hcp_cont : ∀ j : Fin J, Continuous (m.choiceProb j) := by
    intro j
    have hfn : m.choiceProb j = fun p : Fin J → ℝ ↦ m.expUtil j () (p j) / m.denom () p := by
      ext p
      rw [show m.choiceProb j p = m.logitProb j () p from
        simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p, m.logitProb_def]
    rw [hfn]; exact (hexp_cont j).div hden_cont fun p ↦ (m.denom_pos () p).ne'
  refine ⟨hcp_cont, ?_⟩
  have hfn : m.profit 0 = fun p : Fin J → ℝ ↦ ∑ j : Fin J, m.choiceProb j p * (p j - c) := by
    ext p; simp [m, viMonopolyModel_def, MixedLogitModel.profit_def]
  rw [hfn]
  exact continuous_iff_continuousAt.mpr fun p ↦
    tendsto_finsetSum _ fun j _ ↦
      ((hcp_cont j).mul ((continuous_apply j).sub continuous_const)).continuousAt

/-- Closed-form extended $\zeta$-map on all of `ℝ^J` for `viMonopolyModel` (`0 < α`):
`m.zetaExt p k = m.profit 0 p + max ((ς - p k) / α) 0`. -/
theorem viMonopolyModel_zetaExt_apply {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) (p : Fin J → ℝ) (k : Fin J) :
    (viMonopolyModel J c ς α hc hς v ϑ).zetaExt p k =
      (viMonopolyModel J c ς α hc hς v ϑ).profit 0 p + max ((ς - p k) / α) 0 := by
  let m := viMonopolyModel J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  obtain ⟨hςStar, _, hς_toReal⟩ := viMonopolyModel_ςStar J c ς α hc hς v ϑ
  by_cases hpk : p k < ς
  · have hlt : ENNReal.ofReal (p k) < m.ςStar := by
      rw [hςStar]; exact (vi_ofReal_lt_iff hς_pos (p k)).mpr hpk
    rw [m.zetaExt_apply_of_lt hlt,
      (viMonopolyModel_top_identities hc hς hα v ϑ hpk).2.2.1,
      max_eq_left (div_pos (sub_pos.mpr hpk) hα).le]
  · have hge : ς ≤ p k := not_lt.mp hpk
    have hle : m.ςStar ≤ ENNReal.ofReal (p k) := by
      rw [hςStar]; exact ENNReal.ofReal_le_ofReal hge
    rw [m.zetaExt_apply_of_le hle, hς_toReal,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hα.le), add_zero]
    have hcont_upd : Continuous (fun q : ℝ ↦ Function.update p k q) :=
      continuous_pi fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact continuous_id'
        · simpa [Function.update_of_ne hjk] using continuous_const
    have hcont_rhs : Continuous
        (fun q : ℝ ↦ m.profit 0 (Function.update p k q) + (ς - q) / α) :=
      ((viMonopolyModel_continuous_profit hc hς hα v ϑ).2.comp hcont_upd).add
        ((continuous_const.sub continuous_id).div_const α)
    have htend : Tendsto (fun q ↦ m.zetaComp (Function.update p k q) k) (𝓝[<] ς)
        (nhds (m.profit 0 (Function.update p k ς))) := by
      have hcwa := hcont_rhs.continuousWithinAt (x := ς) (s := Set.Iio ς)
      rw [ContinuousWithinAt, sub_self, zero_div, add_zero] at hcwa
      refine hcwa.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hqk : Function.update p k q k < ς := by simpa using hq
      have hid := (viMonopolyModel_top_identities hc hς hα v ϑ (p := Function.update p k q)
        (k := k) hqk).2.2.1
      simpa using hid.symm
    have hprof_eq : m.profit 0 (Function.update p k ς) = m.profit 0 p := by
      rw [m.profit_def, m.profit_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · have hle_ς : m.ςStar ≤ ENNReal.ofReal ς := by rw [hςStar]
        by_cases hjk : j = k
        · subst hjk
          have hc1 : m.choiceProb j (Function.update p j ς) = 0 :=
            m.choiceProb_eq_zero_of_ςStar_le (by simpa using hle_ς)
          have hc2 : m.choiceProb j p = 0 := m.choiceProb_eq_zero_of_ςStar_le hle
          rw [hc1, hc2, zero_mul, zero_mul]
        · simp only [Function.update_of_ne hjk]
          have hupd_p : m.choiceProb j p = m.choiceProb j (Function.update p k (p k)) := by
            rw [Function.update_eq_self]
          rw [hupd_p, m.choiceProb_update_eq_of_ςStar_le hle_ς hle]
      · rfl
    rw [htend.limUnder_eq, hprof_eq]

/-- Continuity and uniform bounds on `[0, ∞)^J` for `m.zetaExt`: on `[0, ∞)^J`,
`-c ≤ m.profit 0 p ≤ ς - c`, `-c ≤ m.zetaExt p k ≤ (ς - c) + ς / α`, and
`0 ≤ c + m.zetaExt p k`. -/
theorem viMonopolyModel_continuous_and_bounded_zetaExt {J : ℕ} {c ς α : ℝ}
    (hc : 0 ≤ c) (hς : c < ς) (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    Continuous m.zetaExt ∧
      ∀ p : Fin J → ℝ, (∀ j, 0 ≤ p j) → ∀ k : Fin J,
        -c ≤ m.profit 0 p ∧ m.profit 0 p ≤ ς - c ∧
          -c ≤ m.zetaExt p k ∧ m.zetaExt p k ≤ (ς - c) + ς / α ∧
          0 ≤ c + m.zetaExt p k := by
  dsimp only
  let m := viMonopolyModel J c ς α hc hς v ϑ
  obtain ⟨hςStar, _, _⟩ := viMonopolyModel_ςStar J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have hcont : Continuous m.zetaExt := by
    refine continuous_pi fun k ↦ ?_
    have hfn : (fun p : Fin J → ℝ ↦ m.zetaExt p k) =
        fun p : Fin J → ℝ ↦ m.profit 0 p + max ((ς - p k) / α) 0 := by
      ext p; exact viMonopolyModel_zetaExt_apply hc hς hα v ϑ p k
    rw [hfn]
    have hmax_cont : Continuous (fun p : Fin J → ℝ ↦ max ((ς - p k) / α) 0) :=
      (((continuous_const.sub continuous_id).div_const α).max continuous_const).comp
        (continuous_apply k)
    exact (viMonopolyModel_continuous_profit hc hς hα v ϑ).2.add hmax_cont
  refine ⟨hcont, fun p hp0 k ↦ ?_⟩
  have hsum_le1 : ∑ j : Fin J, m.choiceProb j p ≤ 1 := by
    have hcp : ∀ j, m.choiceProb j p = m.logitProb j () p :=
      fun j ↦ simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p
    simp_rw [hcp, m.logitProb_def]
    rw [← Finset.sum_div]
    refine (div_le_one (m.denom_pos () p)).mpr ?_
    rw [m.denom_def]; linarith [Real.exp_pos (m.ϑ ())]
  have hprof_sum : m.profit 0 p = ∑ j : Fin J, m.choiceProb j p * (p j - c) := by
    simp [m, viMonopolyModel_def, MixedLogitModel.profit_def]
  have hcp_nn : ∀ j, 0 ≤ m.choiceProb j p := fun j ↦ by
    rw [show m.choiceProb j p = m.logitProb j () p from
      simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p]
    exact m.logitProb_nonneg j () p
  have hprof_lb : -c ≤ m.profit 0 p := by
    calc -c ≤ -c * ∑ j : Fin J, m.choiceProb j p := by nlinarith
      _ = ∑ j : Fin J, m.choiceProb j p * (-c) := by rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ ∑ j : Fin J, m.choiceProb j p * (p j - c) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hp0 j]) (hcp_nn j)
      _ = m.profit 0 p := hprof_sum.symm
  have hprof_ub : m.profit 0 p ≤ ς - c := by
    calc m.profit 0 p = ∑ j : Fin J, m.choiceProb j p * (p j - c) := hprof_sum
      _ ≤ ∑ j : Fin J, m.choiceProb j p * (ς - c) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : p j < ς
          · exact mul_le_mul_of_nonneg_left (by linarith) (hcp_nn j)
          · have h0 : m.choiceProb j p = 0 := m.choiceProb_eq_zero_of_ςStar_le (by
              rw [hςStar]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hj))
            rw [h0, zero_mul, zero_mul]
      _ = (∑ j : Fin J, m.choiceProb j p) * (ς - c) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ς - c) := mul_le_mul_of_nonneg_right hsum_le1 (sub_pos.mpr hς).le
      _ = ς - c := one_mul _
  have hmax_nn : 0 ≤ max ((ς - p k) / α) 0 := le_max_right _ _
  have hmax_ub : max ((ς - p k) / α) 0 ≤ ς / α :=
    max_le (div_le_div_of_nonneg_right (by linarith [hp0 k]) hα.le) (div_pos hς_pos hα).le
  rw [viMonopolyModel_zetaExt_apply hc hς hα v ϑ p k]
  exact ⟨hprof_lb, hprof_ub, by linarith, by linarith, by linarith⟩

/-- Scalar equation `(q - c) e^ϑ - ((ς - q) / α) (e^ϑ + V (max (ς - q) 0)^α) = 0` governing the
common monopoly equilibrium price across active products. -/
noncomputable def viMonopolyScalarEq (c ς α V ϑ q : ℝ) : ℝ :=
  (q - c) * Real.exp ϑ - ((ς - q) / α) * (Real.exp ϑ + V * (max (ς - q) 0) ^ α)

lemma viMonopolyScalarEq_def (c ς α V ϑ q : ℝ) :
    viMonopolyScalarEq c ς α V ϑ q =
      (q - c) * Real.exp ϑ - ((ς - q) / α) * (Real.exp ϑ + V * (max (ς - q) 0) ^ α) := rfl

/-- Strict monotonicity of `viMonopolyScalarEq` on `(-∞, ς]` when `0 < α` and `0 ≤ V`. -/
lemma strictMonoOn_viMonopolyScalarEq {c ς α V ϑ : ℝ} (hα : 0 < α) (hV : 0 ≤ V) :
    StrictMonoOn (viMonopolyScalarEq c ς α V ϑ) (Set.Iic ς) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rw [viMonopolyScalarEq_def, viMonopolyScalarEq_def]
  have h1 : (q₁ - c) * Real.exp ϑ < (q₂ - c) * Real.exp ϑ :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos ϑ)
  have hs₂_nn : 0 ≤ ς - q₂ := sub_nonneg.mpr hq₂
  have hs_lt : ς - q₂ < ς - q₁ := by linarith
  have hdiv_lt : (ς - q₂) / α < (ς - q₁) / α := div_lt_div_of_pos_right hs_lt hα
  have hrpow_le : (max (ς - q₂) 0) ^ α ≤ (max (ς - q₁) 0) ^ α := by
    rw [max_eq_left hs₂_nn, max_eq_left (lt_of_le_of_lt hs₂_nn hs_lt).le]
    exact Real.rpow_le_rpow hs₂_nn hs_lt.le hα.le
  have hden₂_pos : 0 < Real.exp ϑ + V * (max (ς - q₂) 0) ^ α :=
    add_pos_of_pos_of_nonneg (Real.exp_pos ϑ)
      (mul_nonneg hV (Real.rpow_nonneg (le_max_right _ _) _))
  have hden_le : Real.exp ϑ + V * (max (ς - q₂) 0) ^ α ≤ Real.exp ϑ + V * (max (ς - q₁) 0) ^ α :=
    add_le_add_right (mul_le_mul_of_nonneg_left hrpow_le hV) _
  have hprod_lt : ((ς - q₂) / α) * (Real.exp ϑ + V * (max (ς - q₂) 0) ^ α) <
      ((ς - q₁) / α) * (Real.exp ϑ + V * (max (ς - q₁) 0) ^ α) :=
    calc ((ς - q₂) / α) * (Real.exp ϑ + V * (max (ς - q₂) 0) ^ α)
        < ((ς - q₁) / α) * (Real.exp ϑ + V * (max (ς - q₂) 0) ^ α) :=
          mul_lt_mul_of_pos_right hdiv_lt hden₂_pos
      _ ≤ ((ς - q₁) / α) * (Real.exp ϑ + V * (max (ς - q₁) 0) ^ α) :=
          mul_le_mul_of_nonneg_left hden_le (div_pos (lt_of_le_of_lt hs₂_nn hs_lt) hα).le
  linarith

/-- Existence and uniqueness of the root `q* ∈ (c, ς)` of `viMonopolyScalarEq`. -/
theorem existsUnique_viMonopolyScalarEq_zero {c ς α V ϑ : ℝ} (hς : c < ς) (hα : 0 < α)
    (hV : 0 ≤ V) :
    ∃! q : ℝ, c < q ∧ q < ς ∧ viMonopolyScalarEq c ς α V ϑ q = 0 := by
  have hsmono := strictMonoOn_viMonopolyScalarEq (c := c) (ς := ς) (ϑ := ϑ) hα hV
  have hcont : Continuous (viMonopolyScalarEq c ς α V ϑ) :=
    ((continuous_id.sub continuous_const).mul continuous_const).sub
      (((continuous_const.sub continuous_id).div_const α).mul
        (continuous_const.add (continuous_const.mul
          (((continuous_const.sub continuous_id).max continuous_const).rpow_const
            fun _ ↦ Or.inr hα.le))))
  have hgc : viMonopolyScalarEq c ς α V ϑ c < 0 := by
    rw [viMonopolyScalarEq_def, sub_self, zero_mul, zero_sub, neg_lt_zero]
    exact mul_pos (div_pos (sub_pos.mpr hς) hα)
      (add_pos_of_pos_of_nonneg (Real.exp_pos ϑ)
        (mul_nonneg hV (Real.rpow_nonneg (le_max_right _ _) _)))
  have hgς : 0 < viMonopolyScalarEq c ς α V ϑ ς := by
    rw [viMonopolyScalarEq_def, sub_self, zero_div, zero_mul, sub_zero]
    exact mul_pos (sub_pos.mpr hς) (Real.exp_pos ϑ)
  obtain ⟨q, hq_Icc, hq_zero⟩ := intermediate_value_Icc hς.le hcont.continuousOn ⟨hgc.le, hgς.le⟩
  have hqc : c < q := lt_of_le_of_ne hq_Icc.1 fun heq ↦ by
    rw [← heq] at hq_zero; exact hgc.ne hq_zero
  have hqς : q < ς := lt_of_le_of_ne hq_Icc.2 fun heq ↦ by
    rw [heq] at hq_zero; exact hgς.ne' hq_zero
  refine ⟨q, ⟨hqc, hqς, hq_zero⟩, fun r ⟨_, hrς, hr_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy r q with hlt | rfl | hgt
  · exact absurd (hr_zero.trans hq_zero.symm) (hsmono hrς.le hqς.le hlt).ne
  · rfl
  · exact absurd (hq_zero.trans hr_zero.symm) (hsmono hqς.le hrς.le hgt).ne

/-- Unique optimal scalar price `q* ∈ (c, ς)` of `viMonopolyModel`. -/
noncomputable def viMonopolyOptPrice (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) : ℝ :=
  Classical.choose (existsUnique_viMonopolyScalarEq_zero
    (V := ∑ i : Fin J, Real.exp (v i)) (ϑ := ϑ) hς hα
    (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (v i)).le)).exists

lemma viMonopolyOptPrice_def (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    viMonopolyOptPrice J c ς α hς hα v ϑ =
      Classical.choose (existsUnique_viMonopolyScalarEq_zero
        (V := ∑ i : Fin J, Real.exp (v i)) (ϑ := ϑ) hς hα
        (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (v i)).le)).exists := rfl

/-- Uniform equilibrium price vector `(q*, …, q*)` of `viMonopolyModel`. -/
noncomputable def viMonopolyOptVec (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) : Fin J → ℝ :=
  fun _ ↦ viMonopolyOptPrice J c ς α hς hα v ϑ

lemma viMonopolyOptVec_def (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    viMonopolyOptVec J c ς α hς hα v ϑ = fun _ ↦ viMonopolyOptPrice J c ς α hς hα v ϑ := rfl

lemma viMonopolyOptVec_apply (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) (k : Fin J) :
    viMonopolyOptVec J c ς α hς hα v ϑ k = viMonopolyOptPrice J c ς α hς hα v ϑ := rfl

/-- `viMonopolyOptPrice` lies strictly between `c` and `ς` and solves `viMonopolyScalarEq = 0`. -/
theorem viMonopolyOptPrice_spec (J : ℕ) (c ς α : ℝ) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    let q := viMonopolyOptPrice J c ς α hς hα v ϑ
    c < q ∧ q < ς ∧ viMonopolyScalarEq c ς α (∑ i : Fin J, Real.exp (v i)) ϑ q = 0 :=
  Classical.choose_spec (existsUnique_viMonopolyScalarEq_zero
    (V := ∑ i : Fin J, Real.exp (v i)) (ϑ := ϑ) hς hα
    (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (v i)).le)).exists

end VIMonopolyModel

end Papers.arxiv_1012_5836
end
