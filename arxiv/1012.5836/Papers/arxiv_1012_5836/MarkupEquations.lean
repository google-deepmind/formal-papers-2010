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

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.JacobianNonsingularity

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_1012_5836.GMRESHookstep

/-!
# Markup Equations, Condition Numbers, Growth Bounds, and Existence of Stationary Prices

Formalization of Sections 2.6–2.8 (`framework.tex`, lines 724–1121) and the firm-block markup
equations and conditioning bounds (`extendednummethods.tex`, lines 520–530) of Morrow & Skerlos
(`arXiv:1012.5836v1`):
- **Section 2.6 (The BLP-Markup Equation)**: equivalence of simultaneous stationarity with the
  $\eta$-fixed-point equation, linear systems `(I - \tilde{\Omega}) \eta = -\Lambda^{-1} P`
  (`EtaEqn`) and firm-block `(I - \Omega_f) \eta_f = -\Lambda_f^{-1} P_f`, strict positivity of
  mixed-logit markups (`PositiveMixedLogitMarkups`), repaired two-sided $\ell_2$ condition-number
  bounds (`EtaCondition` and firm-block analogue), norm sandwich bounds (`EtaBounds`), and
  boundedness of $\eta$ (`BoundedEta`).
- **Section 2.7 (The $\zeta$-Markup Equation)**: equivalence of simultaneous stationarity with the
  $\zeta$-fixed-point equation, algebraic comparison of $\zeta$ and $\eta$ (`ZetaEtaDistinct`),
  sublinear growth of $\zeta$ (`ZetaGrowth`), and characterization of boundedness of $\zeta$.
- **Section 2.8 (Existence of Simultaneously Stationary Prices)**: fixed-point existence for all
  $c \ge 0$ under `HasBoundedEtaAssump` (`Existence`), componentwise outward-pointing of
  `residualZeta` (`EventuallyPointsOutward`), eventual negativity of own-price profit derivatives,
  and Poincaré–Miranda existence on $[c, \bar{q}]$ under `HasBoundedOmegaProducts` and
  `HasComponentwiseWeakLPBound`.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.isSimultaneouslyStationary_iff_eq_cost_add_etaMap`,
  `one_sub_omegaMat_mulVec_etaMap`, `one_sub_omegaFirm_mulVec_firmVec_etaMap`, `etaMap_pos`,
  `cost_lt_of_isLocalEquilibrium`.
- `Papers.arxiv_1012_5836.MixedLogitModel.l2CondNumber_one_sub_omegaMat_le`,
  `l2CondNumber_intraFirmJac_transpose_le`, `l2CondNumber_one_sub_omegaFirm_le`,
  `l2CondNumber_choiceJacFirm_transpose_le`.
- `Papers.arxiv_1012_5836.MixedLogitModel.etaMap_norm_bounds`,
  `norm_omegaMat_le_of_hasUniformOmegaBound`, `norm_etaMap_le_of_hasBoundedEtaAssump`,
  `norm_inv_lambdaMat_mulVec_le_two_mul_of_etaMap_bounded`.
- `Papers.arxiv_1012_5836.MixedLogitModel.combinedGrad_eq_lambdaMat_mulVec_residualZeta`,
  `isSimultaneouslyStationary_iff_eq_cost_add_zetaMap`, `zetaMap_eq_omegaMat_mulVec_add`,
  `residualZeta_eq_one_sub_omegaMat_mulVec_residualEta`, `zetaMap_eq_etaMap_iff`,
  `norm_zetaMap_lt_norm_sub_cost`, `tendsto_norm_sub_cost_sub_norm_zetaMap_atTop`,
  `zetaMap_bounded_iff`, `zetaMap_bounded_on_pos_iff`,
  `sum_abs_omegaMat_le_div_of_hasBoundedOmegaProducts`,
  `hasUniformOmegaBound_of_excessUtility_le`.
- `Papers.arxiv_1012_5836.MixedLogitModel.eventuallyPointsOutward`,
  `exists_simultaneouslyStationary_of_hasBoundedEtaAssump`,
  `exists_combinedGrad_neg_of_hasComponentwiseWeakLPBound`,
  `exists_simultaneouslyStationary_of_hasComponentwiseWeakLPBound`,
  `Papers.arxiv_1012_5836.twoFirmLinearLogit_exists_simultaneouslyStationary`.

## Source correspondence
- `framework.tex`, Sections 2.6–2.8 (lines 724–1121):
  `MarkupEquation`, `EtaEqn`, `PositiveMixedLogitMarkups`, `EtaCondition`, `EtaBounds`,
  `BoundedEta`, `ZetaMap`, `ZetaEtaDistinct`, `ZetaGrowth`, `LGBound2ImpliesLGBound`, `Existence`,
  `EventuallyPointsOutward`, and corollaries.
- `extendednummethods.tex` (lines 520–530): firm-block linear
  system `(I - \Omega_f) \eta_f = -\Lambda_f^{-1} P_f` and conditioning bounds.

## Formalization Notes
- `framework.tex` lines 756–775 (`EtaCondition`) and `extendednummethods.tex` lines 526–530:
  the compiled text inverts $\kappa_2(\Lambda^{-1}) = \max_j |\lambda_j| / \min_j |\lambda_j| \ge 1$
  as $\min_j |\lambda_j| / \max_j |\lambda_j|$ (refuted by `etaCondCounterexample` in
  `Papers/arxiv_1012_5836/Counterexamples.lean`). Repaired as sharp two-sided submultiplicative
  $\ell_2$ condition-number inequalities.
- `framework.tex` lines 982–1002 (`LGBound2ImpliesLGBound`): `HasBoundedOmegaProducts` alone does
  not prevent $\|\tilde{\Omega}(p)\|_\infty \to 1$ as $p \downarrow 0$ when utilities diverge at
  $0$ (refuted by `logBarrierLogitModel` in `Papers/arxiv_1012_5836/Counterexamples.lean`).
  Repaired via `sum_abs_omegaMat_le_div_of_hasBoundedOmegaProducts` (strict uniform row-sum
  contraction away from the lower boundary) and `hasUniformOmegaBound_of_excessUtility_le` (global
  `HasUniformOmegaBound` when consumer excess utilities are bounded above).
- `framework.tex` lines 1028–1034 (`Existence`) and lines 1105–1118: line 1033 writes the Brouwer
  box as $[0, M/\varepsilon]^J$ (omitting $+ c$ and touching $0 \notin (0, \infty)^J$), whereas
  Corollary `Existence` holds for all $c \ge 0$ via Poincaré–Miranda on
  $\prod_j [\max(c_j, a_j), B] \subset (0, \infty)^J$; by contrast, the alternative existence
  corollary at lines 1105–1118 genuinely requires $c > 0$ (refuted at $c = 0$ by
  `zeroCostNonExistenceModel` in `Papers/arxiv_1012_5836/Counterexamples.lean`).
- `framework.tex` lines 1039–1085 (`EventuallyPointsOutward`): componentwise outward pointing uses
  the componentwise bound `HasComponentwiseWeakLPBound` rather than normwise `HasWeakLPBound`
  (refuted by `weakLPNonOutwardModel` in `Papers/arxiv_1012_5836/AsymptoticCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1012_5836
namespace MixedLogitModel

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix

section BLPMarkupEquation

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- On `priceDomain`, `(D~P)(p)ᵀ *ᵥ η(p) = -P(p)`. -/
theorem intraFirmJac_transpose_mulVec_etaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (m.intraFirmJac p)ᵀ *ᵥ m.etaMap p = -m.choiceProbVec p := by
  have hdet : IsUnit ((m.intraFirmJac p)ᵀ).det :=
    ((m.intraFirmJac p)ᵀ).isUnit_iff_isUnit_det.mp (m.isUnit_intraFirmJac_transpose hm hl hsneg hp)
  rw [etaMap_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- On `priceDomain`, `combinedGrad p = (D~P)(p)ᵀ *ᵥ (p - c - η(p))`. -/
theorem combinedGrad_eq_intraFirmJac_transpose_mulVec_residualEta (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.combinedGrad p = (m.intraFirmJac p)ᵀ *ᵥ m.residualEta p := by
  rw [m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
      (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp]
  nth_rw 1 [residualEta_def]
  rw [Matrix.mulVec_sub _ (p - m.cost) (m.etaMap p),
    m.intraFirmJac_transpose_mulVec_etaMap hm hl hsneg hp, sub_neg_eq_add]

/-- On `priceDomain`, simultaneous stationarity is equivalent to `residualEta p = 0`. -/
theorem isSimultaneouslyStationary_iff_residualEta_eq_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.IsSimultaneouslyStationary p ↔ m.residualEta p = 0 := by
  rw [m.isSimultaneouslyStationary_iff,
    m.combinedGrad_eq_intraFirmJac_transpose_mulVec_residualEta hm hl hsneg hp]
  exact ⟨fun h ↦ Matrix.mulVec_injective_iff_isUnit.mpr
    (m.isUnit_intraFirmJac_transpose hm hl hsneg hp) (h.trans (Matrix.mulVec_zero _).symm),
    fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- BLP-markup fixed-point characterization (`MarkupEquation`): on `priceDomain`, `p` is
simultaneously stationary if and only if `p = c + η(p)`. -/
theorem isSimultaneouslyStationary_iff_eq_cost_add_etaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.IsSimultaneouslyStationary p ↔ p = m.cost + m.etaMap p := by
  rw [m.isSimultaneouslyStationary_iff_residualEta_eq_zero hm hl hsneg hp, residualEta_def,
    sub_eq_zero, sub_eq_iff_eq_add']

/-- Rescaled BLP-markup linear system (`EtaEqn`):
`(I - Ω~(p)) *ᵥ η(p) = -(Λ(p)⁻¹ *ᵥ P(p))` on `priceDomain`. -/
theorem one_sub_omegaMat_mulVec_etaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (1 - m.omegaMat p) *ᵥ m.etaMap p = -((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p) := by
  have hdetL : IsUnit (m.lambdaMat p).det :=
    (m.lambdaMat p).isUnit_iff_isUnit_det.mp (m.isUnit_lambdaMat_of_mem_priceDomain hm hl hsneg hp)
  have h1 := congrArg ((m.lambdaMat p)⁻¹ *ᵥ ·)
    (m.intraFirmJac_transpose_mulVec_etaMap hm hl hsneg hp)
  rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mul, Matrix.mulVec_neg] at h1
  exact h1

/-- Explicit rescaled inverse representation `η(p) = -((I - Ω~(p))⁻¹ *ᵥ (Λ(p)⁻¹ *ᵥ P(p)))`. -/
theorem etaMap_eq_inv_one_sub_omegaMat_mulVec (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.etaMap p = -((1 - m.omegaMat p)⁻¹ *ᵥ ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) := by
  have hdetO : IsUnit (1 - m.omegaMat p).det :=
    (1 - m.omegaMat p).isUnit_iff_isUnit_det.mp (m.isUnit_one_sub_omegaMat hm hl hsneg hp)
  have h1 := congrArg ((1 - m.omegaMat p)⁻¹ *ᵥ ·)
    (m.one_sub_omegaMat_mulVec_etaMap hm hl hsneg hp)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetO, Matrix.one_mulVec,
    Matrix.mulVec_neg] at h1

/-- Firm-block BLP-markup linear system (`extendednummethods.tex`, lines 520–524):
`(I - Ω_f(p)) *ᵥ η_f(p) = -(Λ_f(p)⁻¹ *ᵥ P_f(p))` on `priceDomain`. -/
theorem one_sub_omegaFirm_mulVec_firmVec_etaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (f : Fin F) :
    (1 - m.omegaFirm f p) *ᵥ m.firmVec f (m.etaMap p) =
      -((m.lambdaFirm f p)⁻¹ *ᵥ m.firmVec f (m.choiceProbVec p)) := by
  have hlam_ne := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  have hintra_O : ∀ j k : Fin J, m.firm j ≠ m.firm k → (1 - m.omegaMat p) j k = 0 := by
    intro j k hne
    have hjk : j ≠ k := fun h ↦ hne (h ▸ rfl)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hjk, m.omegaMat_apply_of_ne hlam_ne hne.symm,
      sub_zero]
  have hintra_L : ∀ j k : Fin J, m.firm j ≠ m.firm k →
      Matrix.diagonal (fun i ↦ (m.lambdaDiag p i)⁻¹) j k = 0 := by
    intro j k hne; exact Matrix.diagonal_apply_ne _ fun h ↦ hne (h ▸ rfl)
  have h1 := congrArg (m.firmVec f) (m.one_sub_omegaMat_mulVec_etaMap hm hl hsneg hp)
  have hneg : m.firmVec f (-((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) =
      -m.firmVec f ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p) := rfl
  rw [m.firmBlock_mulVec_of_intraFirm f hintra_O (m.etaMap p), m.firmBlock_sub, m.firmBlock_one,
    ← m.omegaFirm_eq_firmBlock_omegaMat f hlam_ne, hneg, m.inv_lambdaMat_eq_diagonal hlam_ne,
    m.firmBlock_mulVec_of_intraFirm f hintra_L (m.choiceProbVec p), m.firmBlock_diagonal] at h1
  rw [m.inv_lambdaFirm_eq_diagonal f (fun j ↦ hlam_ne j.1)]
  exact h1

/-- Solved firm-block BLP-markup formula `η_f(p) = -((I - Ω_f(p))⁻¹ *ᵥ (Λ_f(p)⁻¹ *ᵥ P_f(p)))`. -/
theorem firmVec_etaMap_eq_inv_one_sub_omegaFirm_mulVec (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (f : Fin F) :
    m.firmVec f (m.etaMap p) =
      -((1 - m.omegaFirm f p)⁻¹ *ᵥ ((m.lambdaFirm f p)⁻¹ *ᵥ m.firmVec f (m.choiceProbVec p))) := by
  have hdetO : IsUnit (1 - m.omegaFirm f p).det :=
    (1 - m.omegaFirm f p).isUnit_iff_isUnit_det.mp (m.isUnit_one_sub_omegaFirm hm hl hsneg f hp)
  have h1 := congrArg ((1 - m.omegaFirm f p)⁻¹ *ᵥ ·)
    (m.one_sub_omegaFirm_mulVec_firmVec_etaMap hm hl hsneg hp f)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetO, Matrix.one_mulVec,
    Matrix.mulVec_neg] at h1

private lemma neg_inv_lambdaMat_mulVec_choiceProbVec_apply
    {p : Fin J → ℝ} (hlam_neg : ∀ i : Fin J, m.lambdaDiag p i < 0) (k : Fin J) :
    (-((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) k = m.choiceProb k p / |m.lambdaDiag p k| := by
  rw [Pi.neg_apply, m.inv_lambdaMat_eq_diagonal fun i ↦ (hlam_neg i).ne, Matrix.mulVec_diagonal,
    choiceProbVec_apply, abs_of_neg (hlam_neg k), div_eq_inv_mul, inv_neg, neg_mul]

/-- Componentwise lower bound `P_k(p) / |λ_k(p)| ≤ η_k(p)` on `priceDomain`. -/
theorem div_abs_lambdaDiag_le_etaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    m.choiceProb k p / |m.lambdaDiag p k| ≤ m.etaMap p k := by
  have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp
  let v : Fin J → ℝ := -((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)
  have hv_pos : ∀ i : Fin J, 0 < v i := fun i ↦ by
    dsimp only [v]; rw [m.neg_inv_lambdaMat_mulVec_choiceProbVec_apply hlam_neg i]
    exact div_pos (m.choiceProb_pos_of_mem_priceDomain hm hp i) (abs_pos.mpr (hlam_neg i).ne)
  have heq : m.etaMap p = (1 - m.omegaMat p)⁻¹ *ᵥ v := by
    rw [m.etaMap_eq_inv_one_sub_omegaMat_mulVec hm hl hsneg hp, Matrix.mulVec_neg]
  rw [← m.neg_inv_lambdaMat_mulVec_choiceProbVec_apply hlam_neg k, heq]
  exact m.le_inv_one_sub_omegaMat_mulVec hm hl hsneg hp hv_pos k

/-- Strict positivity of BLP markups (`PositiveMixedLogitMarkups`): `0 < η_k(p)` on
`priceDomain`. -/
theorem etaMap_pos (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (k : Fin J) : 0 < m.etaMap p k :=
  lt_of_lt_of_le (div_pos (m.choiceProb_pos_of_mem_priceDomain hm hp k)
    (abs_pos.mpr (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp k)))
    (m.div_abs_lambdaDiag_le_etaMap hm hl hsneg hp k)

/-- Every simultaneously stationary price vector `p ∈ priceDomain` strictly exceeds marginal cost
componentwise: `c_k < p_k`. -/
theorem cost_lt_of_isSimultaneouslyStationary (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (hstat : m.IsSimultaneouslyStationary p)
    (k : Fin J) : m.cost k < p k := by
  have heq := (m.isSimultaneouslyStationary_iff_eq_cost_add_etaMap hm hl hsneg hp).mp hstat
  have hk := congrFun heq k
  simp only [Pi.add_apply] at hk
  linarith [m.etaMap_pos hm hl hsneg hp k]

/-- Positive equilibrium markups (`PositiveMixedLogitMarkups`): every local Bertrand-Nash
equilibrium `p ∈ priceDomain` satisfies `c_k < p_k` for all `k`. -/
theorem cost_lt_of_isLocalEquilibrium (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (heq : m.IsLocalEquilibrium p) (k : Fin J) :
    m.cost k < p k :=
  m.cost_lt_of_isSimultaneouslyStationary hm hl hsneg hp
    (m.isSimultaneouslyStationary_of_isLocalEquilibrium_of_contDiffOn heq
      (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp).1 k

section ConditioningBounds

open scoped Matrix.Norms.L2Operator

private lemma l2CondNumber_diagonal_subtype_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d).l2CondNumber =
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |d i|)) := by
  have hsup : ∀ v : ι → ℝ, ‖Matrix.diagonal v‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := fun v ↦ by
    rw [Matrix.l2_opNorm_diagonal]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (Finset.le_sup'_of_le (fun i ↦ |v i|)
      (Finset.mem_univ i₀) (abs_nonneg _))).mpr fun i ↦
        Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := ι) (α := ℝ) using 2
      ext i; exact inv_mul_cancel₀ (hd i))
  rw [Matrix.l2CondNumber_def, hsup d, hinv, hsup]
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |d i|) :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hd i)
  have hsup_inv : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(d i)⁻¹|) =
      (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |d i|))⁻¹ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [abs_inv]; exact inv_anti₀ hinf_pos (Finset.inf'_le (fun k ↦ |d k|) (Finset.mem_univ i))
    · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |d i|)
      rw [hi₁, ← abs_inv]; exact Finset.le_sup' (fun i ↦ |(d i)⁻¹|) (Finset.mem_univ i₁)
  rw [hsup_inv, div_eq_mul_inv]

/-- Repaired `EtaCondition` upper bound on `κ₂(I - Ω~(p))`:
`κ₂(I - Ω~(p)) ≤ (max_j |λ_j(p)| / min_j |λ_j(p)|) * κ₂((D~P)(p)ᵀ)` on `priceDomain`. -/
theorem l2CondNumber_one_sub_omegaMat_le [NeZero J] (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (1 - m.omegaMat p).l2CondNumber ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|) /
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)) *
        ((m.intraFirmJac p)ᵀ).l2CondNumber := by
  have hdetL : IsUnit (m.lambdaMat p).det :=
    (m.lambdaMat p).isUnit_iff_isUnit_det.mp (m.isUnit_lambdaMat_of_mem_priceDomain hm hl hsneg hp)
  have hid : 1 - m.omegaMat p = (m.lambdaMat p)⁻¹ * (m.intraFirmJac p)ᵀ := by
    rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mul]
  calc (1 - m.omegaMat p).l2CondNumber
      ≤ ((m.lambdaMat p)⁻¹).l2CondNumber * ((m.intraFirmJac p)ᵀ).l2CondNumber :=
        hid ▸ Matrix.l2CondNumber_mul_le _ _
    _ = _ := by
        rw [Matrix.l2CondNumber_inv, lambdaMat_def, l2CondNumber_diagonal_eq_div
          (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)]

/-- Repaired `EtaCondition` upper bound on `κ₂((D~P)(p)ᵀ)`:
`κ₂((D~P)(p)ᵀ) ≤ (max_j |λ_j(p)| / min_j |λ_j(p)|) * κ₂(I - Ω~(p))` on `priceDomain`. -/
theorem l2CondNumber_intraFirmJac_transpose_le [NeZero J] (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ((m.intraFirmJac p)ᵀ).l2CondNumber ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|) /
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)) *
        (1 - m.omegaMat p).l2CondNumber := by
  calc ((m.intraFirmJac p)ᵀ).l2CondNumber
      ≤ (m.lambdaMat p).l2CondNumber * (1 - m.omegaMat p).l2CondNumber :=
        m.intraFirmJac_transpose_eq hm hl hsneg hp ▸ Matrix.l2CondNumber_mul_le _ _
    _ = _ := by
        rw [lambdaMat_def, l2CondNumber_diagonal_eq_div
          (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)]

/-- Repaired firm-block conditioning bound on `κ₂(I - Ω_f(p))`
(`extendednummethods.tex`, lines 526–530). -/
theorem l2CondNumber_one_sub_omegaFirm_le (f : Fin F) [Nonempty {i : Fin J // m.firm i = f}]
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    (1 - m.omegaFirm f p).l2CondNumber ≤
      (Finset.univ.sup' Finset.univ_nonempty
          (fun j : {i : Fin J // m.firm i = f} ↦ |m.lambdaDiag p j.1|) /
        Finset.univ.inf' Finset.univ_nonempty
          (fun j : {i : Fin J // m.firm i = f} ↦ |m.lambdaDiag p j.1|)) *
        ((m.choiceJacFirm f p)ᵀ).l2CondNumber := by
  have hdetL : IsUnit (m.lambdaFirm f p).det :=
    (m.lambdaFirm f p).isUnit_iff_isUnit_det.mp
      (m.isUnit_lambdaFirm_of_mem_priceDomain hm hl hsneg f hp)
  have hid : 1 - m.omegaFirm f p = (m.lambdaFirm f p)⁻¹ * (m.choiceJacFirm f p)ᵀ := by
    rw [m.choiceJacFirm_transpose_eq hm hl hsneg f hp, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mul]
  calc (1 - m.omegaFirm f p).l2CondNumber
      ≤ ((m.lambdaFirm f p)⁻¹).l2CondNumber * ((m.choiceJacFirm f p)ᵀ).l2CondNumber :=
        hid ▸ Matrix.l2CondNumber_mul_le _ _
    _ = _ := by
        rw [Matrix.l2CondNumber_inv, m.lambdaFirm_eq_diagonal,
          l2CondNumber_diagonal_subtype_eq_div (d := m.firmVec f (m.lambdaDiag p))
            fun j ↦ m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j.1]; rfl

/-- Repaired firm-block conditioning bound on `κ₂((D_f P_f)(p)ᵀ)`
(`extendednummethods.tex`, lines 526–530). -/
theorem l2CondNumber_choiceJacFirm_transpose_le (f : Fin F)
    [Nonempty {i : Fin J // m.firm i = f}] (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ((m.choiceJacFirm f p)ᵀ).l2CondNumber ≤
      (Finset.univ.sup' Finset.univ_nonempty
          (fun j : {i : Fin J // m.firm i = f} ↦ |m.lambdaDiag p j.1|) /
        Finset.univ.inf' Finset.univ_nonempty
          (fun j : {i : Fin J // m.firm i = f} ↦ |m.lambdaDiag p j.1|)) *
        (1 - m.omegaFirm f p).l2CondNumber := by
  calc ((m.choiceJacFirm f p)ᵀ).l2CondNumber
      ≤ (m.lambdaFirm f p).l2CondNumber * (1 - m.omegaFirm f p).l2CondNumber :=
        m.choiceJacFirm_transpose_eq hm hl hsneg f hp ▸ Matrix.l2CondNumber_mul_le _ _
    _ = _ := by
        rw [m.lambdaFirm_eq_diagonal,
          l2CondNumber_diagonal_subtype_eq_div (d := m.firmVec f (m.lambdaDiag p))
            fun j ↦ m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp j.1]; rfl

end ConditioningBounds

section EtaNormBounds

open scoped Matrix.Norms.Operator

/-- Two-sided `ℓ_∞` norm sandwich for BLP markups (`EtaBounds`):
`‖Λ(p)⁻¹ P(p)‖ / (1 + ‖Ω~(p)‖) ≤ ‖η(p)‖ ≤ ‖Λ(p)⁻¹ P(p)‖ / (1 - ‖Ω~(p)‖)` on `priceDomain`. -/
theorem etaMap_norm_bounds (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ / (1 + ‖m.omegaMat p‖) ≤ ‖m.etaMap p‖ ∧
      ‖m.etaMap p‖ ≤ ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ / (1 - ‖m.omegaMat p‖) := by
  have hlt1 : ‖m.omegaMat p‖ < 1 := m.norm_omegaMat_lt_one hm hl hsneg hp
  have hsys := m.one_sub_omegaMat_mulVec_etaMap hm hl hsneg hp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsys
  have hmul_le : ‖m.omegaMat p *ᵥ m.etaMap p‖ ≤ ‖m.omegaMat p‖ * ‖m.etaMap p‖ :=
    Matrix.linfty_opNorm_mulVec _ _
  refine ⟨(div_le_iff₀ (by linarith [norm_nonneg (m.omegaMat p)])).mpr ?_,
    (le_div_iff₀ (sub_pos.mpr hlt1)).mpr ?_⟩
  · have hnorm_b : ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤
        ‖m.etaMap p‖ + ‖m.omegaMat p *ᵥ m.etaMap p‖ := by
      rw [← norm_neg ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p), ← hsys]
      exact norm_sub_le (m.etaMap p) (m.omegaMat p *ᵥ m.etaMap p)
    linarith
  · have heta_eq : m.etaMap p =
        m.omegaMat p *ᵥ m.etaMap p - (m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p := by
      ext k; have hk := congrFun hsys k
      simp only [Pi.sub_apply, Pi.neg_apply] at hk ⊢; linarith
    have hnorm_eta : ‖m.etaMap p‖ ≤
        ‖m.omegaMat p *ᵥ m.etaMap p‖ + ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ := by
      nth_rw 1 [heta_eq]
      exact norm_sub_le (m.omegaMat p *ᵥ m.etaMap p) ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)
    linarith

/-- Under `HasUniformOmegaBound ε`, `‖m.omegaMat p‖ ≤ 1 - ε` in the `ℓ_∞` operator norm on
`priceDomain`. -/
lemma norm_omegaMat_le_of_hasUniformOmegaBound {ε : ℝ} (hω : m.HasUniformOmegaBound ε)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : ‖m.omegaMat p‖ ≤ 1 - ε := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hω.2.1.le
  rw [Matrix.linfty_opNorm_def]
  refine (NNReal.coe_le_coe.mpr (Finset.sup_le (a := ⟨1 - ε, h1ε⟩) fun k _ ↦ ?_)).trans_eq rfl
  refine NNReal.coe_le_coe.mp ?_
  have hsum : ((∑ j : Fin J, ‖m.omegaMat p k j‖₊ : NNReal) : ℝ) =
      ∑ j : Fin J, |m.omegaMat p k j| := by
    simp [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  exact hsum.trans_le (hω.2.2 p hp k)

/-- Under `HasBoundedEtaAssump M ε`, `‖m.omegaMat p‖ ≤ 1 - ε` in the `ℓ_∞` operator norm on
`priceDomain`. -/
theorem norm_omegaMat_le_of_hasBoundedEtaAssump {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) : ‖m.omegaMat p‖ ≤ 1 - ε :=
  m.norm_omegaMat_le_of_hasUniformOmegaBound hη.hasUniformOmegaBound hp

/-- `BoundedEta` part (i): under `HasBoundedEtaAssump M ε`, `‖η(p)‖ ≤ M / ε` for all
`p ∈ priceDomain`. -/
theorem norm_etaMap_le_of_hasBoundedEtaAssump {M ε : ℝ} (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    (hη : m.HasBoundedEtaAssump M ε) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.etaMap p‖ ≤ M / ε := by
  have hub := (m.etaMap_norm_bounds hm hl hsneg hp).2
  have homega := m.norm_omegaMat_le_of_hasBoundedEtaAssump hη hp
  have hε_pos : 0 < ε := hη.2.1
  calc ‖m.etaMap p‖
      ≤ ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ / (1 - ‖m.omegaMat p‖) := hub
    _ ≤ M / (1 - ‖m.omegaMat p‖) :=
        div_le_div_of_nonneg_right (hη.2.2.2.1 p hp) (by linarith)
    _ ≤ M / ε := div_le_div_of_nonneg_left hη.1.le hε_pos (by linarith)

/-- `BoundedEta` part (ii): if `‖η(q)‖ ≤ N` across `priceDomain`, then
`‖Λ(p)⁻¹ P(p)‖ ≤ 2 * N` for all `p ∈ priceDomain`. -/
theorem norm_inv_lambdaMat_mulVec_le_two_mul_of_etaMap_bounded (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) {N : ℝ}
    (hN : ∀ q ∈ m.priceDomain, ‖m.etaMap q‖ ≤ N) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ 2 * N := by
  have hlb := (m.etaMap_norm_bounds hm hl hsneg hp).1
  have hlt1 : ‖m.omegaMat p‖ < 1 := m.norm_omegaMat_lt_one hm hl hsneg hp
  have h1pos : 0 < 1 + ‖m.omegaMat p‖ := by linarith [norm_nonneg (m.omegaMat p)]
  have hle : ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤
      ‖m.etaMap p‖ * (1 + ‖m.omegaMat p‖) := (div_le_iff₀ h1pos).mp hlb
  have hN_nonneg : 0 ≤ N := (norm_nonneg _).trans (hN p hp)
  nlinarith [hN p hp, norm_nonneg (m.etaMap p)]

end EtaNormBounds

end BLPMarkupEquation

section ZetaMarkupEquation

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Diagonal rescaling identity `combinedGrad p = Λ(p) *ᵥ (p - c - ζ(p))` on `priceDomain`. -/
theorem combinedGrad_eq_lambdaMat_mulVec_residualZeta (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.combinedGrad p = m.lambdaMat p *ᵥ m.residualZeta p := by
  have hdetL : IsUnit (m.lambdaMat p).det :=
    (m.lambdaMat p).isUnit_iff_isUnit_det.mp (m.isUnit_lambdaMat_of_mem_priceDomain hm hl hsneg hp)
  rw [m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
      (m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl) hp,
    m.intraFirmJac_transpose_eq hm hl hsneg hp, residualZeta_def, zetaMap_def,
    Matrix.mulVec_sub (m.lambdaMat p) (p - m.cost) _,
    Matrix.mulVec_sub (m.lambdaMat p) (m.omegaMat p *ᵥ (p - m.cost)) _,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mulVec]
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Componentwise rescaling identity `combinedGrad p k = λ_k(p) * residualZeta p k` on
`priceDomain`. -/
theorem combinedGrad_apply_eq_lambdaDiag_mul_residualZeta (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J) :
    m.combinedGrad p k = m.lambdaDiag p k * m.residualZeta p k := by
  have hk := congrFun (m.combinedGrad_eq_lambdaMat_mulVec_residualZeta hm hl hsneg hp) k
  rwa [lambdaMat_def, Matrix.mulVec_diagonal] at hk

/-- On `priceDomain`, simultaneous stationarity is equivalent to `residualZeta p = 0`. -/
theorem isSimultaneouslyStationary_iff_residualZeta_eq_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.IsSimultaneouslyStationary p ↔ m.residualZeta p = 0 := by
  rw [m.isSimultaneouslyStationary_iff,
    m.combinedGrad_eq_lambdaMat_mulVec_residualZeta hm hl hsneg hp]
  exact ⟨fun h ↦ Matrix.mulVec_injective_iff_isUnit.mpr
    (m.isUnit_lambdaMat_of_mem_priceDomain hm hl hsneg hp) (h.trans (Matrix.mulVec_zero _).symm),
    fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- `ζ`-markup fixed-point characterization (`ZetaMap`): on `priceDomain`, `p` is simultaneously
stationary if and only if `p = c + ζ(p)`. -/
theorem isSimultaneouslyStationary_iff_eq_cost_add_zetaMap (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.IsSimultaneouslyStationary p ↔ p = m.cost + m.zetaMap p := by
  rw [m.isSimultaneouslyStationary_iff_residualZeta_eq_zero hm hl hsneg hp, residualZeta_def,
    sub_eq_zero, sub_eq_iff_eq_add']

/-- `ZetaEtaDistinct` markup comparison:
`ζ(p) = Ω~(p) *ᵥ (p - c) + (I - Ω~(p)) *ᵥ η(p)` on `priceDomain`. -/
theorem zetaMap_eq_omegaMat_mulVec_add (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.zetaMap p = m.omegaMat p *ᵥ (p - m.cost) + (1 - m.omegaMat p) *ᵥ m.etaMap p := by
  rw [m.one_sub_omegaMat_mulVec_etaMap hm hl hsneg hp, ← sub_eq_add_neg, zetaMap_def]

/-- `ZetaEtaDistinct` residual comparison:
`p - c - ζ(p) = (I - Ω~(p)) *ᵥ (p - c - η(p))` on `priceDomain`. -/
theorem residualZeta_eq_one_sub_omegaMat_mulVec_residualEta (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.residualZeta p = (1 - m.omegaMat p) *ᵥ m.residualEta p := by
  rw [residualZeta_def, m.zetaMap_eq_omegaMat_mulVec_add hm hl hsneg hp, residualEta_def]
  ext k; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
    Pi.add_apply]; ring

/-- Difference formula `ζ(p) - η(p) = Ω~(p) *ᵥ (p - c - η(p))` on `priceDomain`. -/
theorem zetaMap_sub_etaMap_eq (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.zetaMap p - m.etaMap p = m.omegaMat p *ᵥ m.residualEta p := by
  rw [m.zetaMap_eq_omegaMat_mulVec_add hm hl hsneg hp, residualEta_def]
  ext k; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
    Pi.add_apply]; ring

/-- Null-space characterization of `ζ(p) = η(p)` in terms of `residualEta`:
`ζ(p) = η(p) ↔ Ω~(p) *ᵥ (p - c - η(p)) = 0`. -/
theorem zetaMap_eq_etaMap_iff (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.zetaMap p = m.etaMap p ↔ m.omegaMat p *ᵥ m.residualEta p = 0 := by
  rw [← sub_eq_zero, m.zetaMap_sub_etaMap_eq hm hl hsneg hp]

/-- Null-space characterization of `ζ(p) = η(p)` in terms of `residualZeta`:
`ζ(p) = η(p) ↔ Ω~(p) *ᵥ (p - c - ζ(p)) = 0`. -/
theorem zetaMap_eq_etaMap_iff_omegaMat_mulVec_residualZeta_eq_zero (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.zetaMap p = m.etaMap p ↔ m.omegaMat p *ᵥ m.residualZeta p = 0 := by
  rw [m.zetaMap_eq_etaMap_iff hm hl hsneg hp,
    m.residualZeta_eq_one_sub_omegaMat_mulVec_residualEta hm hl hsneg hp, Matrix.mulVec_mulVec]
  have hcomm : m.omegaMat p * (1 - m.omegaMat p) = (1 - m.omegaMat p) * m.omegaMat p := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hcomm, ← Matrix.mulVec_mulVec]
  exact ⟨fun h ↦ by rw [h, Matrix.mulVec_zero], fun h ↦
    Matrix.mulVec_injective_iff_isUnit.mpr (m.isUnit_one_sub_omegaMat hm hl hsneg hp)
      (h.trans (Matrix.mulVec_zero _).symm)⟩

/-- If `Ω~(p)` is nonsingular at `p ∈ priceDomain`, then `ζ(p) = η(p)` if and only if `p` is
simultaneously stationary. -/
theorem zetaMap_eq_etaMap_iff_isSimultaneouslyStationary_of_isUnit (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (hunit : IsUnit (m.omegaMat p)) :
    m.zetaMap p = m.etaMap p ↔ m.IsSimultaneouslyStationary p := by
  rw [m.zetaMap_eq_etaMap_iff hm hl hsneg hp,
    m.isSimultaneouslyStationary_iff_residualEta_eq_zero hm hl hsneg hp]
  exact ⟨fun h ↦ Matrix.mulVec_injective_iff_isUnit.mpr hunit (h.trans (Matrix.mulVec_zero _).symm),
    fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

section ZetaGrowthAndBoundedness

open scoped Matrix.Norms.Operator

/-- Affine `ℓ_∞` upper bound `‖ζ(p)‖ ≤ (1 - ε) * ‖p - c‖ + M` under `HasBoundedEtaAssump M ε`. -/
theorem norm_zetaMap_le_of_hasBoundedEtaAssump {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.zetaMap p‖ ≤ (1 - ε) * ‖p - m.cost‖ + M := by
  rw [zetaMap_def]
  calc ‖m.omegaMat p *ᵥ (p - m.cost) - (m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖
      ≤ ‖m.omegaMat p *ᵥ (p - m.cost)‖ + ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ :=
        norm_sub_le (m.omegaMat p *ᵥ (p - m.cost)) ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)
    _ ≤ ‖m.omegaMat p‖ * ‖p - m.cost‖ + M :=
        add_le_add (Matrix.linfty_opNorm_mulVec _ _) (hη.2.2.2.1 p hp)
    _ ≤ (1 - ε) * ‖p - m.cost‖ + M :=
        add_le_add (mul_le_mul_of_nonneg_right
          (m.norm_omegaMat_le_of_hasBoundedEtaAssump hη hp) (norm_nonneg _)) le_rfl

/-- `ZetaGrowth` part 1: under `HasBoundedEtaAssump M ε`, `‖ζ(p)‖ < ‖p - c‖` whenever
`p ∈ priceDomain` and `M / ε < ‖p - c‖`. -/
theorem norm_zetaMap_lt_norm_sub_cost {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (hgt : M / ε < ‖p - m.cost‖) :
    ‖m.zetaMap p‖ < ‖p - m.cost‖ := by
  have hM_lt : M < ε * ‖p - m.cost‖ := by
    have h := (div_lt_iff₀ hη.2.1).mp hgt; linarith
  linarith [m.norm_zetaMap_le_of_hasBoundedEtaAssump hη hp]

/-- `ZetaGrowth` part 2: under `HasBoundedEtaAssump M ε`, `‖p - c‖ - ‖ζ(p)‖ → ∞` as
`‖p - c‖ → ∞` within `priceDomain`. -/
theorem tendsto_norm_sub_cost_sub_norm_zetaMap_atTop {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) :
    Tendsto (fun p : m.priceDomain ↦ ‖p.1 - m.cost‖ - ‖m.zetaMap p.1‖)
      (Filter.comap (fun p : m.priceDomain ↦ ‖p.1 - m.cost‖) atTop) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨(b + M) / ε, fun r hr p hp_eq ↦ ?_⟩
  have hε_pos : 0 < ε := hη.2.1
  have hbm : b + M ≤ ε * ‖p.1 - m.cost‖ := by
    have h1 := (div_le_iff₀ hε_pos).mp (hp_eq ▸ hr); linarith
  linarith [m.norm_zetaMap_le_of_hasBoundedEtaAssump hη p.2]

/-- Characterization of boundedness of `ζ` on `priceDomain` (`framework.tex`, lines 974–979):
`ζ` is bounded on `priceDomain` if and only if `(Λ(p)⁻¹ P(p))` is bounded on `priceDomain` and
`HasBoundedOmegaProducts L` holds for some `L`. -/
theorem zetaMap_bounded_iff (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) :
    (∃ B : ℝ, ∀ p ∈ m.priceDomain, ‖m.zetaMap p‖ ≤ B) ↔
      (∃ M : ℝ, ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M) ∧
      (∃ L : ℝ, m.HasBoundedOmegaProducts L) := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨⟨M, hM⟩, ⟨L, hL⟩⟩ ↦ ⟨M + L, fun p hp ↦ ?_⟩⟩
  · obtain ⟨p₀, hp₀⟩ := m.priceDomain_nonempty
    have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB p₀ hp₀)
    have hbounds : ∀ p ∈ m.priceDomain,
        ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ B + ‖m.cost‖ ∧
          ‖m.omegaMat p *ᵥ (p - m.cost)‖ ≤ B + 2 * ‖m.cost‖ := fun p hp ↦ by
      have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp
      let dPos : Fin J → ℝ := fun j ↦ max (p j - m.cost j) 0
      let dNeg : Fin J → ℝ := fun j ↦ max (m.cost j - p j) 0
      have hd_split : p - m.cost = dPos - dNeg := by
        ext j; simp only [Pi.sub_apply, dPos, dNeg]
        rcases le_total (m.cost j) (p j) with hle | hle
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), zero_sub,
            neg_sub]
      have hdNeg_le : ‖dNeg‖ ≤ ‖m.cost‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
          have hpj : 0 < p j := ((m.mem_priceDomain_iff.mp hp) j).1
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact (max_le (by linarith) (m.cost_nonneg j)).trans
            (by simpa [Real.norm_eq_abs, abs_of_nonneg (m.cost_nonneg j)] using
              norm_le_pi_norm m.cost j)
      have homega_dNeg : ‖m.omegaMat p *ᵥ dNeg‖ ≤ ‖m.cost‖ :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          ((mul_le_mul (m.norm_omegaMat_lt_one hm hl hsneg hp).le hdNeg_le
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have homega_dPos_nonneg : ∀ k : Fin J, 0 ≤ (m.omegaMat p *ᵥ dPos) k := fun k ↦ by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (m.omegaMat_nonneg hm hl hsneg hp k j) (le_max_right _ _)
      have hv_nonneg : ∀ k : Fin J, 0 ≤ (-((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) k := fun k ↦ by
        rw [m.neg_inv_lambdaMat_mulVec_choiceProbVec_apply hlam_neg k]
        exact div_nonneg (m.choiceProb_nonneg k p) (abs_nonneg _)
      have hsum_le : ∀ k : Fin J, (m.omegaMat p *ᵥ dPos) k +
          (-((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) k ≤ B + ‖m.cost‖ := fun k ↦ by
        have hzk : m.zetaMap p k = (m.omegaMat p *ᵥ dPos) k - (m.omegaMat p *ᵥ dNeg) k +
            (-((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)) k := by
          have h := congrFun (m.zetaMap_def p) k
          rw [hd_split, Matrix.mulVec_sub] at h
          simp only [Pi.sub_apply, Pi.neg_apply] at h ⊢; linarith
        have hzk_le : m.zetaMap p k ≤ B := by
          have h1 : |m.zetaMap p k| ≤ ‖m.zetaMap p‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.zetaMap p) k
          exact (le_abs_self _).trans (h1.trans (hB p hp))
        have hneg_k : (m.omegaMat p *ᵥ dNeg) k ≤ ‖m.cost‖ := by
          have h1 : |(m.omegaMat p *ᵥ dNeg) k| ≤ ‖m.omegaMat p *ᵥ dNeg‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.omegaMat p *ᵥ dNeg) k
          exact (le_abs_self _).trans (h1.trans homega_dNeg)
        linarith
      refine ⟨?_, ?_⟩
      · rw [← norm_neg ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p)]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hv_nonneg k)]
          linarith [hsum_le k, homega_dPos_nonneg k]
      · rw [hd_split, Matrix.mulVec_sub]
        have hdPos_bound : ‖m.omegaMat p *ᵥ dPos‖ ≤ B + ‖m.cost‖ :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (homega_dPos_nonneg k)]
            linarith [hsum_le k, hv_nonneg k]
        linarith [norm_sub_le (m.omegaMat p *ᵥ dPos) (m.omegaMat p *ᵥ dNeg)]
    exact ⟨⟨B + ‖m.cost‖, fun p hp ↦ (hbounds p hp).1⟩,
      ⟨B + 2 * ‖m.cost‖, by positivity, fun p hp ↦ (hbounds p hp).2⟩⟩
  · rw [zetaMap_def]
    linarith [norm_sub_le (m.omegaMat p *ᵥ (p - m.cost))
      ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p), hL.2 p hp, hM p hp]

/-- Specialization of `zetaMap_bounded_iff` to `(0, ∞)^J` when `m.ςStar = ⊤`. -/
theorem zetaMap_bounded_on_pos_iff (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤) :
    (∃ B : ℝ, ∀ p : Fin J → ℝ, (∀ j, 0 < p j) → ‖m.zetaMap p‖ ≤ B) ↔
      (∃ M : ℝ, ∀ p : Fin J → ℝ, (∀ j, 0 < p j) →
        ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M) ∧
      (∃ L : ℝ, m.HasBoundedOmegaProducts L) := by
  have hmem : ∀ p : Fin J → ℝ, p ∈ m.priceDomain ↔ ∀ j, 0 < p j := fun p ↦ by
    simp [m.mem_priceDomain_iff, hς, ENNReal.ofReal_lt_top]
  simpa only [hmem] using m.zetaMap_bounded_iff hm hl hsneg

/-- Strict uniform row-sum contraction away from the lower boundary (`LGBound2ImpliesLGBound`
repair): under `HasBoundedOmegaProducts L` with `L < r`, `∑_j |Ω~_{k,j}(p)| ≤ L / r < 1` whenever
`p ∈ priceDomain` and `c + r · 1 ≤ p`. -/
theorem sum_abs_omegaMat_le_div_of_hasBoundedOmegaProducts (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) {L r : ℝ}
    (hω : m.HasBoundedOmegaProducts L) (hr : L < r) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hge : ∀ j : Fin J, m.cost j + r ≤ p j) (k : Fin J) :
    ∑ j : Fin J, |m.omegaMat p k j| ≤ L / r ∧ L / r < 1 := by
  have hr_pos : 0 < r := lt_of_le_of_lt hω.1 hr
  have hmul : (∑ j : Fin J, |m.omegaMat p k j|) * r ≤ L := by
    rw [Finset.sum_mul]
    have h1 : |(m.omegaMat p *ᵥ (p - m.cost)) k| ≤ ‖m.omegaMat p *ᵥ (p - m.cost)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.omegaMat p *ᵥ (p - m.cost)) k
    have hvec : (m.omegaMat p *ᵥ (p - m.cost)) k ≤ L := (le_abs_self _).trans (h1.trans (hω.2 p hp))
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (by simpa [Matrix.mulVec, dotProduct] using hvec)
    have honn := m.omegaMat_nonneg hm hl hsneg hp k j
    rw [abs_of_nonneg honn]; exact mul_le_mul_of_nonneg_left (by linarith [hge j]) honn
  exact ⟨(le_div_iff₀ hr_pos).mpr hmul, (div_lt_one hr_pos).mpr hr⟩

/-- Global `HasUniformOmegaBound (1 / (2 + J · exp U))` on `priceDomain` (`LGBound2ImpliesLGBound`
repair) when excess utilities `w_i(θ, q) + v_i(θ) - ϑ(θ) ≤ U` on `(0, ς(θ))` for a.e. `θ`. -/
theorem hasUniformOmegaBound_of_excessUtility_le (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) {U : ℝ}
    (hU : ∀ i : Fin J, ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ς θ →
      m.w i θ q + m.v i θ - m.ϑ θ ≤ U) :
    m.HasUniformOmegaBound (1 / (2 + (J : ℝ) * Real.exp U)) := by
  let D : ℝ := 2 + (J : ℝ) * Real.exp U
  have hD_gt1 : 1 < D := by dsimp [D]; linarith [mul_nonneg (Nat.cast_nonneg J) (Real.exp_pos U).le]
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt1
  refine ⟨div_pos zero_lt_one hD_pos, (div_lt_one hD_pos).mpr hD_gt1, fun p hp k ↦ ?_⟩
  have hlam := m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp
  have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp k
  let f (j : Fin J) (θ : Θ) :=
    (if m.firm j = m.firm k then m.logitProb j θ p else 0) * (-m.lambdaIntegrand k θ p)
  have hf_int (j : Fin J) : Integrable (f j) m.μ := by
    by_cases hjk : m.firm j = m.firm k
    · simpa [f, hjk, mul_neg] using (m.integrable_gammaIntegrand hm hl hp j k).neg
    · simp [f, hjk]
  have hsum_eq : ∑ j : Fin J, |m.omegaMat p k j| =
      (-m.lambdaDiag p k)⁻¹ * ∫ θ, (∑ j : Fin J, f j θ) ∂m.μ := by
    have hj (j : Fin J) : |m.omegaMat p k j| = (-m.lambdaDiag p k)⁻¹ * ∫ θ, f j θ ∂m.μ := by
      rw [abs_of_nonneg (m.omegaMat_nonneg hm hl hsneg hp k j), m.omegaMat_apply_of_inv hlam k j]
      by_cases hjk : m.firm j = m.firm k
      · simp only [f, hjk, ↓reduceIte, m.gammaMat_eq_integral hm p j k, mul_neg, integral_neg,
          inv_neg]; ring
      · simp [f, hjk]
    simp_rw [hj, ← Finset.mul_sum, ← integral_finsetSum _ fun j _ ↦ hf_int j]
  have hle_ae : ∀ᵐ θ ∂m.μ, (∑ j : Fin J, f j θ) ≤ (1 - 1 / D) * (-m.lambdaIntegrand k θ p) := by
    filter_upwards [ae_all_iff.mpr hU, hsneg k] with θ hUθ hθ
    rw [show (∑ j : Fin J, f j θ) = (∑ j : Fin J,
        if m.firm j = m.firm k then m.logitProb j θ p else 0) * (-m.lambdaIntegrand k θ p) from
      (Finset.sum_mul _ _ _).symm]
    have hlam_nn : 0 ≤ -m.lambdaIntegrand k θ p := by
      by_cases hk : θ ∈ m.activeSet (p k)
      · rw [m.lambdaIntegrand_of_mem hk, neg_mul_eq_neg_mul]
        exact mul_nonneg (neg_nonneg.mpr (hθ (p k) ((m.mem_priceDomain_iff.mp hp) k).1
          ((m.mem_activeSet_iff).mp hk)).le) (m.logitProb_nonneg k θ p)
      · rw [m.lambdaIntegrand_of_notMem hk, neg_zero]
    refine mul_le_mul_of_nonneg_right ?_ hlam_nn
    have hexp_le (i : Fin J) : m.expUtil i θ (p i) ≤ Real.exp (m.ϑ θ) * Real.exp U := by
      by_cases hi : ENNReal.ofReal (p i) < m.ς θ
      · rw [m.expUtil_of_lt hi, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hUθ i (p i) ((m.mem_priceDomain_iff.mp hp) i).1 hi])
      · rw [m.expUtil_of_le (not_lt.mp hi)]; positivity
    have hden_le : m.denom θ p ≤ Real.exp (m.ϑ θ) * D := by
      rw [denom_def]
      have hsum_exp : ∑ i : Fin J, m.expUtil i θ (p i) ≤
          (J : ℝ) * (Real.exp (m.ϑ θ) * Real.exp U) :=
        (Finset.sum_le_sum fun i _ ↦ hexp_le i).trans_eq (by simp [Finset.sum_const])
      dsimp [D]; nlinarith [Real.exp_pos (m.ϑ θ)]
    have hdiv_ge : 1 / D ≤ Real.exp (m.ϑ θ) / m.denom θ p := by
      rwa [div_le_div_iff₀ hD_pos (m.denom_pos θ p), one_mul]
    exact (Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> [exact le_rfl; exact m.logitProb_nonneg j θ p]).trans
      ((m.sum_logitProb_eq_one_sub θ p).trans_le (by linarith))
  rw [hsum_eq, inv_mul_le_iff₀ (neg_pos.mpr hlam_neg), mul_comm (-m.lambdaDiag p k),
    m.lambdaDiag_eq_integral_lambdaIntegrand hm p k, ← integral_neg, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ fun j _ ↦ hf_int j)
    ((m.integrable_lambdaIntegrand hm hl hp k).neg.const_mul _) hle_ae

end ZetaGrowthAndBoundedness

end ZetaMarkupEquation

section StationaryPriceExistence

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

private lemma expUtil_antitone_of_strictAntiOn {θ : Θ} {i : Fin J}
    (hw_anti : StrictAntiOn (m.w i θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    m.expUtil i θ r₂ ≤ m.expUtil i θ r₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_cases h₂ : ENNReal.ofReal r₂ < m.ς θ
    · have h₁ : ENNReal.ofReal r₁ < m.ς θ :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) h₂
      rw [m.expUtil_of_lt h₂, m.expUtil_of_lt h₁]
      exact Real.exp_le_exp.mpr (by linarith [hw_anti ⟨hr₁, h₁⟩ ⟨hr₁.trans hlt, h₂⟩ hlt])
    · rw [m.expUtil_of_le (not_lt.mp h₂)]; exact m.expUtil_nonneg i θ r₁

private lemma abs_lambdaIntegrand_le_psiDom_aux (k : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    |m.lambdaIntegrand k θ p| ≤ m.psiDom k θ (p k) := by
  by_cases hact : θ ∈ m.activeSet (p k)
  · rw [m.lambdaIntegrand_of_mem hact, m.psiDom_of_lt ((m.mem_activeSet_iff).mp hact), abs_mul,
      abs_of_nonneg (m.logitProb_nonneg k θ p), logitProb_def]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (m.expUtil_nonneg k θ (p k))
      (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg k θ (p k))) ?_) (abs_nonneg _)
    rw [denom_def]
    linarith [Finset.single_le_sum (fun i _ ↦ m.expUtil_nonneg i θ (p i)) (Finset.mem_univ k)]
  · rw [m.lambdaIntegrand_of_notMem hact, abs_zero,
      m.psiDom_of_le (not_lt.mp fun h ↦ hact ((m.mem_activeSet_iff).mpr h))]

private noncomputable def logDenomRatio (p₀ q : Fin J → ℝ) (θ : Θ) : ℝ :=
  m.inclusiveValueL θ q - m.inclusiveValueL θ p₀

private lemma aestronglyMeasurable_logDenomRatio (hm : m.IsMixedLogitUtility)
    (p₀ q : Fin J → ℝ) : AEStronglyMeasurable (m.logDenomRatio p₀ q) m.μ := by
  have hlog : ∀ r : Fin J → ℝ,
      AEStronglyMeasurable (fun θ ↦ Real.log (1 - ∑ j : Fin J, m.logitProb j θ r)) m.μ := fun r ↦
    (Real.measurable_log.comp_aemeasurable (aestronglyMeasurable_const.sub
      (Finset.aestronglyMeasurable_fun_sum _
        fun j _ ↦ aestronglyMeasurable_logitProb hm j r)).aemeasurable).aestronglyMeasurable
  refine ((hlog p₀).sub (hlog q)).congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hrel : ∀ r : Fin J → ℝ,
      Real.log (1 - ∑ j : Fin J, m.logitProb j θ r) = m.ϑ θ - m.inclusiveValueL θ r := fun r ↦ by
    rw [show 1 - ∑ j : Fin J, m.logitProb j θ r = Real.exp (m.ϑ θ) / m.denom θ r by
        linarith [m.sum_logitProb_eq_one_sub θ r],
      Real.log_div (Real.exp_pos _).ne' (m.denom_pos θ r).ne', Real.log_exp, inclusiveValueL_def]
  dsimp only [Pi.sub_apply, logDenomRatio]
  linarith [hrel p₀, hrel q]

private lemma hasDerivAt_logDenomRatio_good (p₀ : Fin J → ℝ) {θ : Θ} (k : Fin J)
    (hw_cd : ContDiffOn ℝ 1 (m.w k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : m.ς θ ≠ ⊤ → Tendsto (m.w k θ) (𝓝[<] (m.ς θ).toReal) atBot)
    (hpsi : ContinuousOn (m.psiDom k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ςStar})
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    HasDerivAt (fun t ↦ m.logDenomRatio p₀ (Function.update p k t) θ)
      (m.lambdaIntegrand k θ p) (p k) := by
  let rest : ℝ := Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i)
  have hrest_pos : 0 < rest := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun i _ ↦ m.expUtil_nonneg i θ (p i))
  have hident : ∀ t : ℝ, m.logDenomRatio p₀ (Function.update p k t) θ =
      Real.log rest - Real.log (1 - m.logitProb k θ (Function.update p k t)) -
        m.inclusiveValueL θ p₀ := fun t ↦ by
    have hden : m.denom θ (Function.update p k t) = rest + m.expUtil k θ t := by
      rw [denom_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), Finset.sum_congr rfl
        fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
        Function.update_self]; ring
    have h1sub : 1 - m.logitProb k θ (Function.update p k t) =
        rest / m.denom θ (Function.update p k t) := by
      rw [logitProb_def, Function.update_self, one_sub_div (m.denom_pos θ _).ne', hden,
        add_sub_cancel_right]
    have hlt1 := sub_pos.mpr (m.logitProb_lt_one k θ (Function.update p k t))
    rw [logDenomRatio, inclusiveValueL_def, show m.denom θ (Function.update p k t) =
        rest / (1 - m.logitProb k θ (Function.update p k t)) by
      rw [h1sub, div_div_cancel₀ hrest_pos.ne'], Real.log_div hrest_pos.ne' hlt1.ne']
  have hd := m.hasDerivAt_logitProb_good k k hw_cd hw_bot hpsi hp
  have hlt1_p : 0 < 1 - m.logitProb k θ p := sub_pos.mpr (m.logitProb_lt_one k θ p)
  have hne1 : 1 - m.logitProb k θ (Function.update p k (p k)) ≠ 0 := by
    rw [Function.update_eq_self]; exact hlt1_p.ne'
  have hdiv : m.lambdaIntegrand k θ p = m.logitDerivFormula k k θ p / (1 - m.logitProb k θ p) := by
    by_cases hact : θ ∈ m.activeSet (p k)
    · rw [m.lambdaIntegrand_of_mem hact, m.logitDerivFormula_of_mem hact]
      simp only [↓reduceIte]; field_simp [hlt1_p.ne']
    · rw [m.lambdaIntegrand_of_notMem hact, m.logitDerivFormula_of_notMem hact, zero_div]
  refine (((((hasDerivAt_const (p k) (Real.log rest)).fun_sub
      (((hasDerivAt_const (p k) (1 : ℝ)).fun_sub hd).log hne1)).sub_const
      (m.inclusiveValueL θ p₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hident))).congr_deriv ?_
  rw [Function.update_eq_self, hdiv]; ring

private lemma integrable_and_hasDerivAt_logDenomRatio (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hς : m.ςStar = ⊤) {B : ℝ} (hB : 0 < B) (i : Fin J)
    {s : ℝ} (hs : 0 < s) :
    Integrable (m.logDenomRatio (fun _ ↦ B) (Function.update (fun _ ↦ B) i s)) m.μ ∧
    HasDerivAt (fun t ↦ ∫ θ, m.logDenomRatio (fun _ ↦ B) (Function.update (fun _ ↦ B) i t) θ ∂m.μ)
      (m.lambdaDiag (Function.update (fun _ ↦ B) i s) i) s := by
  let pB : Fin J → ℝ := fun _ ↦ B
  have hdom_pos : ∀ r : ℝ, 0 < r → Function.update pB i r ∈ m.priceDomain := fun r hr ↦
    m.mem_priceDomain_iff.mpr fun j ↦ ⟨by
      by_cases hj : j = i
      · subst hj; simpa [pB] using hr
      · simpa [pB, hj] using hB, hς ▸ ENNReal.ofReal_lt_top⟩
  let I : Set ℝ := Set.uIcc s B
  have hI_pos : ∀ x ∈ I, 0 < x := fun x hx ↦ lt_of_lt_of_le (lt_min hs hB) hx.1
  have hex : ∀ x : I, ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
      ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - x.1| < δ →
        m.psiDom i θ q ≤ φ θ :=
    fun x ↦ (hl i).2 x.1 (hI_pos x.1 x.2) (hς ▸ ENNReal.ofReal_lt_top)
  let φ : I → Θ → ℝ := fun x ↦ Classical.choose (hex x)
  let δ : I → ℝ := fun x ↦ Classical.choose (Classical.choose_spec (hex x))
  have hspec : ∀ x : I, 0 < δ x ∧ Integrable (φ x) m.μ ∧ (∀ θ, 0 ≤ φ x θ) ∧
      ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - x.1| < δ x →
        m.psiDom i θ q ≤ φ x θ :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hex x))
  obtain ⟨t, ht⟩ := isCompact_uIcc.elim_nhds_subcover'
    (fun x hx ↦ Metric.ball x (δ ⟨x, hx⟩))
    (fun x hx ↦ Metric.ball_mem_nhds x (hspec ⟨x, hx⟩).1)
  let Φ_dom : Θ → ℝ := fun θ ↦ ∑ x ∈ t, φ x θ
  have hΦ_int : Integrable Φ_dom m.μ := integrable_finsetSum t fun x _ ↦ (hspec x).2.1
  have ht_ae : ∀ᵐ θ ∂m.μ, ∀ x ∈ t, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar →
      |q - x.1| < δ x → m.psiDom i θ q ≤ φ x θ :=
    (Filter.eventually_all_finset t).mpr fun x _ ↦ (hspec x).2.2.2
  have hint : Integrable (m.logDenomRatio pB (Function.update pB i s)) m.μ := by
    refine (hΦ_int.const_mul ‖s - B‖).mono'
      (m.aestronglyMeasurable_logDenomRatio hm pB (Function.update pB i s)) ?_
    filter_upwards [m.goodTheta_ae hm hl, ht_ae] with θ ⟨_, _, hw, hpsi⟩ hdom_θ
    have hderiv_I : ∀ r ∈ I, HasDerivWithinAt
        (fun u ↦ m.logDenomRatio pB (Function.update pB i u) θ)
        (m.lambdaIntegrand i θ (Function.update pB i r)) I r := fun r hr ↦ by
      have hd := m.hasDerivAt_logDenomRatio_good pB i (hw i).1 (hw i).2.2.2 (hpsi i)
        (hdom_pos r (hI_pos r hr))
      have hfn : (fun u ↦ m.logDenomRatio pB (Function.update (Function.update pB i r) i u) θ) =
          fun u ↦ m.logDenomRatio pB (Function.update pB i u) θ := by
        ext u; rw [Function.update_idem]
      rw [hfn, Function.update_self] at hd
      exact hd.hasDerivWithinAt
    have hbd_I : ∀ r ∈ I, ‖m.lambdaIntegrand i θ (Function.update pB i r)‖ ≤ Φ_dom θ :=
      fun r hr ↦ by
        obtain ⟨x, hx_mem, hball⟩ := Set.mem_iUnion₂.mp (ht hr)
        have hpsi_le : m.psiDom i θ r ≤ φ x θ := hdom_θ x hx_mem r (hI_pos r hr)
          (hς ▸ ENNReal.ofReal_lt_top) (by simpa [Metric.mem_ball, Real.dist_eq] using hball)
        have habs := m.abs_lambdaIntegrand_le_psiDom_aux i θ (Function.update pB i r)
        rw [Function.update_self] at habs
        rw [Real.norm_eq_abs]
        exact habs.trans (hpsi_le.trans
          (Finset.single_le_sum (fun y _ ↦ (hspec y).2.2.1 θ) hx_mem))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_I hbd_I
      (convex_uIcc s B) Set.right_mem_uIcc Set.left_mem_uIcc
    have hpB_upd : Function.update pB i B = pB := by
      ext j; by_cases hj : j = i <;> simp [pB, hj]
    have hzero : m.logDenomRatio pB (Function.update pB i B) θ = 0 := by
      rw [hpB_upd, logDenomRatio, sub_self]
    rw [hzero, sub_zero, mul_comm] at hmvt
    exact hmvt
  refine ⟨hint, ?_⟩
  have hps_dom := hdom_pos s hs
  have hderiv := m.hasDerivAt_integral_of_psiDom hl hps_dom i
    (fun q θ ↦ m.logDenomRatio pB q θ) (fun q θ ↦ m.lambdaIntegrand i θ q)
    (fun u ↦ m.aestronglyMeasurable_logDenomRatio hm pB _) hint
    (m.integrable_lambdaIntegrand hm hl hps_dom i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ q _ ↦ by
      rw [Real.norm_eq_abs]; exact m.abs_lambdaIntegrand_le_psiDom_aux i θ q)
    (by
      filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, hpsi⟩ q hq
      exact m.hasDerivAt_logDenomRatio_good pB i (hw i).1 (hw i).2.2.2 (hpsi i) hq)
  have hfn : (fun u ↦ ∫ θ, m.logDenomRatio pB
      (Function.update (Function.update pB i s) i u) θ ∂m.μ) =
      fun u ↦ ∫ θ, m.logDenomRatio pB (Function.update pB i u) θ ∂m.μ := by
    ext u; rw [Function.update_idem]
  rw [hfn, ← m.lambdaDiag_eq_integral_lambdaIntegrand hm (Function.update pB i s) i] at hderiv
  simpa [Function.update_self] using hderiv

private lemma logDenomRatio_integral_le_inv_eps (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤)
    {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) {B : ℝ} (hB : 0 < B) (i : Fin J)
    {s : ℝ} (hs0 : 0 < s) (hsB : s ≤ B) :
    ∫ θ, m.logDenomRatio (fun _ ↦ B) (Function.update (fun _ ↦ B) i s) θ ∂m.μ ≤ 1 / ε := by
  let pB : Fin J → ℝ := fun _ ↦ B
  let Φ : ℝ → ℝ := fun r ↦ ∫ θ, m.logDenomRatio pB (Function.update pB i r) θ ∂m.μ
  let g : ℝ → ℝ := fun r ↦ m.choiceProb i (Function.update pB i r)
  let ψ : ℝ → ℝ := fun r ↦ ε * Φ r - g r
  have hdom_pos : ∀ r : ℝ, 0 < r → Function.update pB i r ∈ m.priceDomain := fun r hr ↦
    m.mem_priceDomain_iff.mpr fun j ↦ ⟨by
      by_cases hj : j = i
      · subst hj; simpa [pB] using hr
      · simpa [pB, hj] using hB, hς ▸ ENNReal.ofReal_lt_top⟩
  have hψ_deriv : ∀ r : ℝ, 0 < r → HasDerivAt ψ
      (ε * m.lambdaDiag (Function.update pB i r) i -
        partialDeriv (m.choiceProb i) i (Function.update pB i r)) r := fun r hr ↦ by
    have hΦ := (m.integrable_and_hasDerivAt_logDenomRatio hm hl hς hB i hr).2
    have hq_dom := hdom_pos r hr
    have hg := m.hasDerivAt_choiceProb_leibniz hm hl hq_dom i i
    rw [← m.partialDeriv_choiceProb_eq_integral hm hl hq_dom i i] at hg
    have hg' : HasDerivAt g (partialDeriv (m.choiceProb i) i (Function.update pB i r)) r := by
      have hfn : (fun u ↦ m.choiceProb i (Function.update (Function.update pB i r) i u)) = g := by
        ext u; simp [g, Function.update_idem]
      rw [hfn, Function.update_self] at hg
      exact hg
    exact (hΦ.const_mul ε).fun_sub hg'
  have hψ_nonneg : ∀ r : ℝ, 0 < r →
      0 ≤ ε * m.lambdaDiag (Function.update pB i r) i -
        partialDeriv (m.choiceProb i) i (Function.update pB i r) := fun r hr ↦ by
    let q := Function.update pB i r
    have hq_dom := hdom_pos r hr
    have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hq_dom i
    have hfac := congr_fun (congr_fun (m.intraFirmJac_transpose_eq hm hl hsneg hq_dom) i) i
    simp only [Matrix.transpose_apply, m.intraFirmJac_apply_of_eq rfl, lambdaMat_def,
      Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply_eq] at hfac
    have hom_le : m.omegaMat q i i ≤ 1 - ε :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (hη.2.2.2.2 q hq_dom i))
    have hpd_le : partialDeriv (m.choiceProb i) i q ≤ ε * m.lambdaDiag q i := by
      rw [hfac]
      nlinarith [hlam_neg, hom_le]
    linarith
  have hmono : MonotoneOn ψ (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr ↦ (hψ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hψ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hψ_deriv r (interior_subset hr)).deriv]
        exact hψ_nonneg r (interior_subset hr))
  have hle := hmono hs0 hB hsB
  have hpB_upd : Function.update pB i B = pB := by
    ext j; by_cases hj : j = i <;> simp [pB, hj]
  have hΦB : Φ B = 0 := by
    simp [Φ, hpB_upd, logDenomRatio]
  have hgB_nn : 0 ≤ g B := m.choiceProb_nonneg i _
  have hgs_le : g s ≤ 1 := m.choiceProb_le_one i _
  have hε_pos : 0 < ε := hη.2.1
  have hmul_le : ε * Φ s ≤ 1 := by
    dsimp only [ψ] at hle
    rw [hΦB, mul_zero, zero_sub] at hle
    linarith
  exact (le_div_iff₀' hε_pos).mpr hmul_le

private lemma exists_pos_lower_bound_choiceProb_on_box (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤)
    {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) {B : ℝ} (hB : 0 < B) :
    ∃ pMin : Fin J → ℝ, (∀ k, 0 < pMin k) ∧
      ∀ p : Fin J → ℝ, (∀ j, 0 < p j ∧ p j ≤ B) → ∀ k, pMin k ≤ m.choiceProb k p := by
  let pB : Fin J → ℝ := fun _ ↦ B
  have hpB_dom : pB ∈ m.priceDomain := m.mem_priceDomain_iff.mpr fun _ ↦
    ⟨hB, hς ▸ ENNReal.ofReal_lt_top⟩
  let sn : ℕ → ℝ := fun n ↦ B / (n + 1 : ℝ)
  have hsn_pos : ∀ n : ℕ, 0 < sn n := fun n ↦ div_pos hB (by positivity)
  have hsn_le_B : ∀ n : ℕ, sn n ≤ B := fun n ↦
    div_le_self hB.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hsn_anti : Antitone sn := fun a b hab ↦
    div_le_div_of_nonneg_left hB.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1)
  let fn : Fin J → ℕ → Θ → ℝ≥0∞ := fun i n θ ↦
    ENNReal.ofReal (m.logDenomRatio pB (Function.update pB i (sn n)) θ)
  let W : Fin J → Θ → ℝ≥0∞ := fun i θ ↦ ⨆ n : ℕ, fn i n θ
  have hfn_meas : ∀ i n, AEMeasurable (fn i n) m.μ := fun i n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (m.aestronglyMeasurable_logDenomRatio hm pB _).aemeasurable
  have hW_meas : ∀ i, AEMeasurable (W i) m.μ := fun i ↦ AEMeasurable.iSup (hfn_meas i)
  have hdenom_upd : ∀ (θ : Θ) (i : Fin J) (r : ℝ),
      m.denom θ (Function.update pB i r) =
        (Real.exp (m.ϑ θ) + ∑ l ∈ Finset.univ.erase i, m.expUtil l θ B) + m.expUtil i θ r :=
    fun θ i r ↦ by
      rw [denom_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_congr rfl
        fun l hl' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')],
        Function.update_self]; ring
  have hW_lt_top : ∀ i : Fin J, ∀ᵐ θ ∂m.μ, W i θ < ⊤ := fun i ↦ by
    have hmono_ae : ∀ᵐ θ ∂m.μ, Monotone (fun n ↦ fn i n θ) := by
      filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, _⟩ a b hab
      apply ENNReal.ofReal_le_ofReal
      dsimp only [logDenomRatio, inclusiveValueL_def]
      refine sub_le_sub_right (Real.log_le_log (m.denom_pos θ _) ?_) _
      rw [hdenom_upd, hdenom_upd]
      linarith [m.expUtil_antitone_of_strictAntiOn (hw i).2.1 (hsn_pos b) (hsn_anti hab)]
    have hlint_le : ∀ n : ℕ, ∫⁻ θ, fn i n θ ∂m.μ ≤ ENNReal.ofReal (1 / ε) := fun n ↦ by
      have hint_n := (m.integrable_and_hasDerivAt_logDenomRatio hm hl hς hB i (hsn_pos n)).1
      have hnn_n : 0 ≤ᵐ[m.μ] m.logDenomRatio pB (Function.update pB i (sn n)) := by
        filter_upwards [m.goodTheta_ae hm hl] with θ ⟨_, _, hw, _⟩
        dsimp only [Pi.zero_apply, logDenomRatio, inclusiveValueL_def]
        refine sub_nonneg.mpr (Real.log_le_log (m.denom_pos θ pB) ?_)
        have hpB_upd : pB = Function.update pB i B := by
          ext j; by_cases hj : j = i <;> simp [pB, hj]
        conv_lhs => rw [hpB_upd]
        rw [hdenom_upd, hdenom_upd]
        linarith [m.expUtil_antitone_of_strictAntiOn (hw i).2.1 (hsn_pos n) (hsn_le_B n)]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
      exact ENNReal.ofReal_le_ofReal
        (m.logDenomRatio_integral_le_inv_eps hm hl hsneg hς hη hB i (hsn_pos n) (hsn_le_B n))
    have hlint_W : ∫⁻ θ, W i θ ∂m.μ ≠ ⊤ := by
      rw [MeasureTheory.lintegral_iSup' (hfn_meas i) hmono_ae]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hlint_le)
    exact MeasureTheory.ae_lt_top' (hW_meas i) hlint_W
  let L : Fin J → Θ → ℝ := fun k θ ↦
    m.logitProb k θ pB / (1 + ∑ i : Fin J, Real.exp ((W i θ).toReal))
  have hL_int : ∀ k : Fin J, Integrable (L k) m.μ := fun k ↦ by
    have hden_meas : AEStronglyMeasurable
        (fun θ ↦ 1 + ∑ i : Fin J, Real.exp ((W i θ).toReal)) m.μ :=
      aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (Real.continuous_exp.measurable.comp_aemeasurable
          (ENNReal.measurable_toReal.comp_aemeasurable (hW_meas i))).aestronglyMeasurable)
    have hL_meas : AEStronglyMeasurable (L k) m.μ :=
      (aestronglyMeasurable_logitProb hm k pB).div₀ hden_meas
    refine Integrable.of_bound hL_meas 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hden_ge : 1 ≤ 1 + ∑ i : Fin J, Real.exp ((W i θ).toReal) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hL_nn : 0 ≤ L k θ :=
      div_nonneg (m.logitProb_nonneg k θ pB) (zero_lt_one.trans_le hden_ge).le
    rw [Real.norm_of_nonneg hL_nn]
    exact (div_le_self (m.logitProb_nonneg k θ pB) hden_ge).trans (m.logitProb_le_one k θ pB)
  let pMin : Fin J → ℝ := fun k ↦ ∫ θ, L k θ ∂m.μ
  have hpMin_pos : ∀ k : Fin J, 0 < pMin k := fun k ↦ by
    have hL_nn : ∀ θ, 0 ≤ L k θ := fun θ ↦ div_nonneg (m.logitProb_nonneg k θ pB)
      (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).le
    have hsplit : ∫ θ in m.activeSet (pB k), L k θ ∂m.μ ≤ pMin k :=
      MeasureTheory.setIntegral_le_integral (hL_int k) (Filter.Eventually.of_forall hL_nn)
    have hsetpos : 0 < ∫ θ in m.activeSet (pB k), L k θ ∂m.μ := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hL_nn) (hL_int k).integrableOn]
      have hsub : m.activeSet (pB k) ⊆ Function.support (L k) ∩ m.activeSet (pB k) :=
        fun θ hθ ↦ ⟨Function.mem_support.mpr (div_pos (m.logitProb_pos_of_mem_activeSet hθ)
          (add_pos_of_pos_of_nonneg zero_lt_one
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))).ne', hθ⟩
      exact lt_of_lt_of_le (m.activeSet_pos_measure_of_mem_priceDomain hpB_dom k)
        (MeasureTheory.measure_mono hsub)
    exact lt_of_lt_of_le hsetpos hsplit
  refine ⟨pMin, hpMin_pos, fun p hp k ↦ ?_⟩
  have hle_ae : ∀ᵐ θ ∂m.μ, L k θ ≤ m.logitProb k θ p := by
    filter_upwards [m.goodTheta_ae hm hl, ae_all_iff.mpr hW_lt_top] with θ ⟨_, _, hw, _⟩ hW_fin
    have hexp_ub : ∀ i : Fin J,
        m.expUtil i θ (p i) ≤ m.denom θ pB * Real.exp ((W i θ).toReal) := fun i ↦ by
      let n : ℕ := ⌈B / p i⌉₊
      have hn_le : sn n ≤ p i := by
        have h1 : B / p i ≤ (n : ℝ) + 1 :=
          (Nat.le_ceil (B / p i)).trans (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by have := (div_le_iff₀ (hp i).1).mp h1; linarith)
      have hexp_sn : m.expUtil i θ (p i) ≤ m.expUtil i θ (sn n) :=
        m.expUtil_antitone_of_strictAntiOn (hw i).2.1 (hsn_pos n) hn_le
      have hden_ge_exp : m.expUtil i θ (sn n) ≤ m.denom θ (Function.update pB i (sn n)) := by
        rw [hdenom_upd]
        exact le_add_of_nonneg_left (add_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun l _ ↦ m.expUtil_nonneg l θ B))
      have hratio_ge1 : 1 ≤ m.denom θ (Function.update pB i (sn n)) / m.denom θ pB := by
        rw [one_le_div (m.denom_pos θ pB)]
        have hpB_upd : pB = Function.update pB i B := by
          ext j; by_cases hj : j = i <;> simp [pB, hj]
        conv_lhs => rw [hpB_upd]
        rw [hdenom_upd, hdenom_upd]
        linarith [m.expUtil_antitone_of_strictAntiOn (hw i).2.1 (hsn_pos n) (hsn_le_B n)]
      have hlog_eq : m.logDenomRatio pB (Function.update pB i (sn n)) θ =
          Real.log (m.denom θ (Function.update pB i (sn n)) / m.denom θ pB) := by
        rw [logDenomRatio, inclusiveValueL_def, inclusiveValueL_def,
          Real.log_div (m.denom_pos θ _).ne' (m.denom_pos θ pB).ne']
      have hlog_nn : 0 ≤ m.logDenomRatio pB (Function.update pB i (sn n)) θ := by
        rw [hlog_eq]; exact Real.log_nonneg hratio_ge1
      have hlog_le_W : m.logDenomRatio pB (Function.update pB i (sn n)) θ ≤ (W i θ).toReal := by
        have htr := ENNReal.toReal_mono (hW_fin i).ne (le_iSup (fun m' ↦ fn i m' θ) n)
        rwa [ENNReal.toReal_ofReal hlog_nn] at htr
      have hdiv_le : m.denom θ (Function.update pB i (sn n)) / m.denom θ pB ≤
          Real.exp ((W i θ).toReal) := by
        have hexp_le := Real.exp_le_exp.mpr hlog_le_W
        rwa [hlog_eq, Real.exp_log (div_pos (m.denom_pos θ _) (m.denom_pos θ pB))] at hexp_le
      exact hexp_sn.trans (hden_ge_exp.trans ((div_le_iff₀' (m.denom_pos θ pB)).mp hdiv_le))
    have hden_p_le : m.denom θ p ≤ m.denom θ pB * (1 + ∑ i : Fin J, Real.exp ((W i θ).toReal)) := by
      rw [denom_def]
      calc Real.exp (m.ϑ θ) + ∑ i : Fin J, m.expUtil i θ (p i)
          ≤ m.denom θ pB + ∑ i : Fin J, m.denom θ pB * Real.exp ((W i θ).toReal) :=
            add_le_add (m.exp_ϑ_le_denom θ pB) (Finset.sum_le_sum fun i _ ↦ hexp_ub i)
        _ = m.denom θ pB * (1 + ∑ i : Fin J, Real.exp ((W i θ).toReal)) := by
            rw [← Finset.mul_sum]; ring
    have hnum_ge : m.expUtil k θ B ≤ m.expUtil k θ (p k) :=
      m.expUtil_antitone_of_strictAntiOn (hw k).2.1 (hp k).1 (hp k).2
    calc L k θ = m.expUtil k θ B /
          (m.denom θ pB * (1 + ∑ i : Fin J, Real.exp ((W i θ).toReal))) := by
            dsimp only [L]; rw [logitProb_def, div_div]
      _ ≤ m.expUtil k θ B / m.denom θ p :=
          div_le_div_of_nonneg_left (m.expUtil_nonneg k θ B) (m.denom_pos θ p) hden_p_le
      _ ≤ m.expUtil k θ (p k) / m.denom θ p :=
          div_le_div_of_nonneg_right hnum_ge (m.denom_pos θ p).le
      _ = m.logitProb k θ p := (m.logitProb_def k θ p).symm
  rw [choiceProb_def]
  exact MeasureTheory.integral_mono_ae (hL_int k)
    (m.integrable_logitProb_of_isMixedLogitUtility hm k p) hle_ae

private lemma exists_small_price_mul_abs_lambdaDiag_le (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤)
    {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) {B : ℝ} (hB1 : 1 ≤ B) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (k : Fin J) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, a * |m.lambdaDiag (Function.update (fun _ ↦ B) k a) k| ≤ c₀ := by
  by_contra hno; push Not at hno
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let pB : Fin J → ℝ := fun _ ↦ B
  let Φ : ℝ → ℝ := fun r ↦ ∫ θ, m.logDenomRatio pB (Function.update pB k r) θ ∂m.μ
  let Ψ : ℝ → ℝ := fun r ↦ Φ r + c₀ * Real.log r
  have hΨ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Ψ (m.lambdaDiag (Function.update pB k r) k + c₀ * r⁻¹) r := fun r hr ↦
    ((m.integrable_and_hasDerivAt_logDenomRatio hm hl hς hB k hr.1).2).add
      ((Real.hasDerivAt_log hr.1.ne').const_mul c₀)
  have hΨ_neg : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      m.lambdaDiag (Function.update pB k r) k + c₀ * r⁻¹ ≤ 0 := fun r hr ↦ by
    have hgt := hno r hr
    have hr_dom : Function.update pB k r ∈ m.priceDomain := m.mem_priceDomain_iff.mpr fun j ↦ ⟨by
      by_cases hj : j = k
      · subst hj; simpa [pB] using hr.1
      · simpa [pB, hj] using hB, hς ▸ ENNReal.ofReal_lt_top⟩
    rw [abs_of_neg (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hr_dom k)] at hgt
    have hdiv : c₀ * r⁻¹ < -m.lambdaDiag (Function.update pB k r) k := by
      have := (div_lt_iff₀' hr.1).mpr hgt; rwa [div_eq_mul_inv] at this
    linarith
  have hanti : AntitoneOn Ψ (Set.Ioo 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun r hr ↦ (hΨ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hΨ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hΨ_deriv r (interior_subset hr)).deriv]; exact hΨ_neg r (interior_subset hr))
  let C₀ : ℝ := Ψ (1 / 2)
  let s₀ : ℝ := min (1 / 2) (Real.exp ((C₀ - 1 / ε - 1) / c₀))
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_left _ _
  have hge : C₀ ≤ Ψ s₀ :=
    hanti ⟨hs₀_pos, by linarith⟩ (by constructor <;> norm_num) hs₀_le_half
  have hΦ_ub : Φ s₀ ≤ 1 / ε :=
    m.logDenomRatio_integral_le_inv_eps hm hl hsneg hς hη hB k hs₀_pos (by linarith)
  have hlog_ub : c₀ * Real.log s₀ ≤ C₀ - 1 / ε - 1 := by
    have hl_le : Real.log s₀ ≤ (C₀ - 1 / ε - 1) / c₀ :=
      (Real.log_le_iff_le_exp hs₀_pos).mpr (min_le_right _ _)
    have := (le_div_iff₀' hc₀).mp hl_le; linarith
  dsimp only [Ψ] at hge; linarith

private lemma abs_lambdaDiag_le_update_const (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤)
    {B : ℝ} (hB : 0 < B) {p : Fin J → ℝ} (hp : ∀ j, 0 < p j ∧ p j ≤ B) (k : Fin J) :
    |m.lambdaDiag p k| ≤ |m.lambdaDiag (Function.update (fun _ ↦ B) k (p k)) k| := by
  let q : Fin J → ℝ := Function.update (fun _ ↦ B) k (p k)
  have hp_dom : p ∈ m.priceDomain := m.mem_priceDomain_iff.mpr fun j ↦
    ⟨(hp j).1, hς ▸ ENNReal.ofReal_lt_top⟩
  have hq_dom : q ∈ m.priceDomain := m.mem_priceDomain_iff.mpr fun j ↦ ⟨by
    by_cases hj : j = k
    · subst hj; simpa [q] using (hp j).1
    · simpa [q, hj] using hB, hς ▸ ENNReal.ofReal_lt_top⟩
  rw [abs_of_neg (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp_dom k),
    abs_of_neg (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hq_dom k),
    m.lambdaDiag_eq_integral_lambdaIntegrand hm p k,
    m.lambdaDiag_eq_integral_lambdaIntegrand hm q k,
    ← MeasureTheory.integral_neg, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_mono_ae (m.integrable_lambdaIntegrand hm hl hp_dom k).neg
    (m.integrable_lambdaIntegrand hm hl hq_dom k).neg ?_
  filter_upwards [m.goodTheta_ae hm hl, hsneg k] with θ ⟨_, _, hw, _⟩ hdw
  have hqk : q k = p k := by simp [q]
  by_cases hact : θ ∈ m.activeSet (p k)
  · have hact_q : θ ∈ m.activeSet (q k) := hqk ▸ hact
    rw [m.lambdaIntegrand_of_mem hact, m.lambdaIntegrand_of_mem hact_q, hqk]
    have hden_le : m.denom θ q ≤ m.denom θ p := by
      rw [denom_def, denom_def]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hi : i = k
      · subst hi; rw [hqk]
      · simp only [q, Function.update_of_ne hi]
        exact m.expUtil_antitone_of_strictAntiOn (hw i).2.1 (hp i).1 (hp i).2
    have hprob_le : m.logitProb k θ p ≤ m.logitProb k θ q := by
      rw [logitProb_def, logitProb_def, hqk]
      exact div_le_div_of_nonneg_left (m.expUtil_nonneg k θ (p k)) (m.denom_pos θ q) hden_le
    have hdw_neg : deriv (m.w k θ) (p k) < 0 := hdw (p k) (hp k).1 hact
    nlinarith
  · have hact_q : θ ∉ m.activeSet (q k) := hqk ▸ hact
    rw [m.lambdaIntegrand_of_notMem hact, m.lambdaIntegrand_of_notMem hact_q]

/-- Fixed-point existence of simultaneously stationary prices for all nonnegative costs
(`Existence`, `framework.tex` lines 1028–1034): when `ς_* = ∞` and `HasBoundedEtaAssump M ε`
holds, there exists a simultaneously stationary price vector `p ∈ priceDomain` satisfying
`c < p ≤ c + (M / ε) · 1`. -/
theorem exists_simultaneouslyStationary_of_hasBoundedEtaAssump (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) (hς : m.ςStar = ⊤)
    {M ε : ℝ} (hη : m.HasBoundedEtaAssump M ε) :
    ∃ p ∈ m.priceDomain, m.IsSimultaneouslyStationary p ∧
      ∀ j : Fin J, m.cost j < p j ∧ p j ≤ m.cost j + M / ε := by
  rcases isEmpty_or_nonempty (Fin J) with _ | _
  · exact ⟨0, m.mem_priceDomain_iff.mpr fun j ↦ isEmptyElim j,
      funext fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩
  have hR_pos : 0 < M / ε := div_pos hη.1 hη.2.1
  let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty m.cost
  have hcMax_nn : 0 ≤ cMax :=
    (m.cost_nonneg (Classical.arbitrary (Fin J))).trans
      (Finset.le_sup' m.cost (Finset.mem_univ _))
  let B : ℝ := cMax + M / ε + 1
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨pMin, hpMin_pos, hpMin_le⟩ :=
    m.exists_pos_lower_bound_choiceProb_on_box hm hl hsneg hς hη hB_pos
  choose a ha_mem ha_le using fun k : Fin J ↦
    m.exists_small_price_mul_abs_lambdaDiag_le hm hl hsneg hς hη hB1 (hpMin_pos k) k
  let lo : Fin J → ℝ := fun j ↦ max (m.cost j) (a j)
  have hlo_lt_B : ∀ j : Fin J, lo j < B := fun j ↦ by
    have hcj : m.cost j ≤ cMax := Finset.le_sup' m.cost (Finset.mem_univ j)
    have haj : a j < 1 := (ha_mem j).2
    exact max_lt (by dsimp only [B]; linarith) (by linarith)
  let φ : (Fin J → ℝ) → Fin J → ℝ := fun y j ↦ ((1 - y j) / 2) * lo j + ((1 + y j) / 2) * B
  have hφ_cont : Continuous φ := continuous_pi fun j ↦
    ((((continuous_const.sub (continuous_apply j)).div_const 2).mul continuous_const).add
      (((continuous_const.add (continuous_apply j)).div_const 2).mul continuous_const))
  have hφ_bounds : ∀ y ∈ unitCube J, ∀ j : Fin J, lo j ≤ φ y j ∧ φ y j ≤ B := fun y hy j ↦ by
    have hyj := mem_unitCube.mp hy j
    have hlt := hlo_lt_B j
    exact ⟨by dsimp only [φ]; nlinarith [hyj.1, hyj.2],
      by dsimp only [φ]; nlinarith [hyj.1, hyj.2]⟩
  have hφ_pos_B : ∀ y ∈ unitCube J, ∀ j : Fin J, 0 < φ y j ∧ φ y j ≤ B := fun y hy j ↦
    ⟨lt_of_lt_of_le (lt_of_lt_of_le (ha_mem j).1 (le_max_right _ _)) (hφ_bounds y hy j).1,
      (hφ_bounds y hy j).2⟩
  have hφ_dom : Set.MapsTo φ (unitCube J) m.priceDomain := fun y hy ↦
    m.mem_priceDomain_iff.mpr fun j ↦ ⟨(hφ_pos_B y hy j).1, hς ▸ ENNReal.ofReal_lt_top⟩
  let F : (Fin J → ℝ) → Fin J → ℝ := fun y ↦ m.residualEta (φ y)
  have hres_cont : ContinuousOn m.residualEta m.priceDomain :=
    (continuousOn_id.sub continuousOn_const).sub (m.continuousOn_etaMap hm hl hsneg)
  have hF_cont : ContinuousOn F (unitCube J) := hres_cont.comp hφ_cont.continuousOn hφ_dom
  obtain ⟨yStar, hyStar, hF0⟩ := exists_zero_poincare_miranda_unitCube hF_cont
    (fun y hy k hyk ↦ by
      have hp_dom := hφ_dom hy
      have hpk : φ y k = lo k := by dsimp only [φ]; rw [hyk]; ring
      change m.residualEta (φ y) k ≤ 0
      rw [residualEta_apply, hpk]
      rcases le_or_gt (a k) (m.cost k) with hle | hgt
      · have hlo_eq : lo k = m.cost k := max_eq_left hle
        rw [hlo_eq, sub_self, zero_sub]
        linarith [m.etaMap_pos hm hl hsneg hp_dom k]
      · have hlo_eq : lo k = a k := max_eq_right hgt.le
        rw [hlo_eq]
        have hpk_a : φ y k = a k := hpk.trans hlo_eq
        have hlam_pos : 0 < |m.lambdaDiag (φ y) k| :=
          abs_pos.mpr (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp_dom k)
        have hlam_ub : |m.lambdaDiag (φ y) k| ≤
            |m.lambdaDiag (Function.update (fun _ ↦ B) k (a k)) k| := by
          have h := m.abs_lambdaDiag_le_update_const hm hl hsneg hς hB_pos (hφ_pos_B y hy) k
          rwa [hpk_a] at h
        have hlam_ub_pos : 0 < |m.lambdaDiag (Function.update (fun _ ↦ B) k (a k)) k| :=
          lt_of_lt_of_le hlam_pos hlam_ub
        have hak_le : a k ≤ pMin k / |m.lambdaDiag (Function.update (fun _ ↦ B) k (a k)) k| :=
          (le_div_iff₀ hlam_ub_pos).mpr (ha_le k)
        have hdiv_le : pMin k / |m.lambdaDiag (Function.update (fun _ ↦ B) k (a k)) k| ≤
            m.choiceProb k (φ y) / |m.lambdaDiag (φ y) k| :=
          (div_le_div_of_nonneg_left (hpMin_pos k).le hlam_pos hlam_ub).trans
            (div_le_div_of_nonneg_right (hpMin_le (φ y) (hφ_pos_B y hy) k) hlam_pos.le)
        have heta_ge := m.div_abs_lambdaDiag_le_etaMap hm hl hsneg hp_dom k
        linarith [m.cost_nonneg k])
    (fun y hy k hyk ↦ by
      have hp_dom := hφ_dom hy
      have hpk : φ y k = B := by dsimp only [φ]; rw [hyk]; ring
      change 0 ≤ m.residualEta (φ y) k
      rw [residualEta_apply, hpk]
      have h1 : |m.etaMap (φ y) k| ≤ ‖m.etaMap (φ y)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.etaMap (φ y)) k
      have hub : m.etaMap (φ y) k ≤ M / ε := (le_abs_self _).trans
        (h1.trans (m.norm_etaMap_le_of_hasBoundedEtaAssump hm hl hsneg hη hp_dom))
      have hck : m.cost k ≤ cMax := Finset.le_sup' m.cost (Finset.mem_univ k)
      dsimp only [B]
      linarith)
  have hp_dom := hφ_dom hyStar
  have hstat : m.IsSimultaneouslyStationary (φ yStar) :=
    (m.isSimultaneouslyStationary_iff_residualEta_eq_zero hm hl hsneg hp_dom).mpr hF0
  have heq := (m.isSimultaneouslyStationary_iff_eq_cost_add_etaMap hm hl hsneg hp_dom).mp hstat
  refine ⟨φ yStar, hp_dom, hstat, fun j ↦
    ⟨m.cost_lt_of_isSimultaneouslyStationary hm hl hsneg hp_dom hstat j, ?_⟩⟩
  have hj := congrFun heq j
  simp only [Pi.add_apply] at hj
  have h1 : |m.etaMap (φ yStar) j| ≤ ‖m.etaMap (φ yStar)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.etaMap (φ yStar)) j
  have hub : m.etaMap (φ yStar) j ≤ M / ε := (le_abs_self _).trans
    (h1.trans (m.norm_etaMap_le_of_hasBoundedEtaAssump hm hl hsneg hη hp_dom))
  linarith

/-- Repaired outward-pointing lemma (`EventuallyPointsOutward`, `framework.tex` lines 1039–1085):
under `HasBoundedOmegaProducts L` and `HasComponentwiseWeakLPBound δ`, for every product `k`
there exists `qBar > c_k` such that `p_k - c_k - ζ_k(p) > 0` whenever `p ∈ priceDomain` and
`p_k ≥ qBar`. -/
theorem eventuallyPointsOutward (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {L δ : ℝ} (hω : m.HasBoundedOmegaProducts L)
    (hlp : m.HasComponentwiseWeakLPBound δ) (k : Fin J) :
    ∃ qBar : ℝ, m.cost k < qBar ∧ ∀ p ∈ m.priceDomain, qBar ≤ p k → 0 < m.residualZeta p k := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hlp.2.2.1
  have hhalf_pos : 0 < (1 - δ) / 2 := half_pos h1δ_pos
  obtain ⟨R, _, hR⟩ := hlp.2.2.2 k ((1 - δ) / 2) hhalf_pos
  let qBar : ℝ := max R (m.cost k + 2 * (m.cost k + L + 1) / (1 - δ))
  have hnum_pos : 0 < m.cost k + L + 1 := by linarith [m.cost_nonneg k, hω.1]
  have hshift_pos : 0 < 2 * (m.cost k + L + 1) / (1 - δ) := div_pos (by linarith) h1δ_pos
  refine ⟨qBar, lt_of_lt_of_le (by linarith) (le_max_right _ _), fun p hp hqp ↦ ?_⟩
  have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp
  have hlp_k : m.choiceProb k p / |m.lambdaDiag p k| ≤ ((1 + δ) / 2) * p k := by
    have h := hR p hp ((le_max_left _ _).trans hqp)
    linarith
  have homega_k : (m.omegaMat p *ᵥ (p - m.cost)) k ≤ L := by
    have h1 : |(m.omegaMat p *ᵥ (p - m.cost)) k| ≤ ‖m.omegaMat p *ᵥ (p - m.cost)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (m.omegaMat p *ᵥ (p - m.cost)) k
    exact (le_abs_self _).trans (h1.trans (hω.2 p hp))
  have hres_eq : m.residualZeta p k =
      p k - m.cost k - (m.omegaMat p *ᵥ (p - m.cost)) k -
        m.choiceProb k p / |m.lambdaDiag p k| := by
    have hz := congrFun (m.zetaMap_def p) k
    have hv := m.neg_inv_lambdaMat_mulVec_choiceProbVec_apply hlam_neg k
    rw [residualZeta_apply]
    simp only [Pi.sub_apply, Pi.neg_apply] at hz hv
    linarith
  have hp_ge : 2 * (m.cost k + L + 1) / (1 - δ) ≤ p k := by
    linarith [le_max_right R (m.cost k + 2 * (m.cost k + L + 1) / (1 - δ)), m.cost_nonneg k]
  have hprod_ge : m.cost k + L + 1 ≤ ((1 - δ) / 2) * p k := by
    have h1 := (div_le_iff₀ h1δ_pos).mp hp_ge; linarith
  linarith

/-- Eventual negativity of own-price marginal profit (`framework.tex`, Corollary, lines 1091–1102):
under `HasBoundedOmegaProducts L` and `HasComponentwiseWeakLPBound δ`, for each `k` there exists
`qBar > c_k` such that `(D_k \hat{\pi}_{f(k)})(p) < 0` whenever `p ∈ priceDomain` and
`p_k ≥ qBar`. -/
theorem exists_combinedGrad_neg_of_hasComponentwiseWeakLPBound (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) {L δ : ℝ}
    (hω : m.HasBoundedOmegaProducts L) (hlp : m.HasComponentwiseWeakLPBound δ) (k : Fin J) :
    ∃ qBar : ℝ, m.cost k < qBar ∧ ∀ p ∈ m.priceDomain, qBar ≤ p k → m.combinedGrad p k < 0 := by
  obtain ⟨qBar, hqBar_gt, hqBar⟩ := m.eventuallyPointsOutward hm hl hsneg hω hlp k
  refine ⟨qBar, hqBar_gt, fun p hp hqp ↦ ?_⟩
  rw [m.combinedGrad_apply_eq_lambdaDiag_mul_residualZeta hm hl hsneg hp k]
  exact mul_neg_of_neg_of_pos (m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp k)
    (hqBar p hp hqp)

/-- Lower-boundary sign of `residualZeta` (`framework.tex`, lines 1112–1117): if `p ∈ priceDomain`,
`p ≥ c` componentwise, and `p_k = c_k`, then `p_k - c_k - ζ_k(p) < 0`. -/
theorem residualZeta_neg_of_eq_cost (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (hge : ∀ j : Fin J, m.cost j ≤ p j) {k : Fin J} (hpk : p k = m.cost k) :
    m.residualZeta p k < 0 := by
  have hlam_neg := m.lambdaDiag_neg_of_mem_priceDomain hm hl hsneg hp
  have homega_nonneg : 0 ≤ (m.omegaMat p *ᵥ (p - m.cost)) k := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (m.omegaMat_nonneg hm hl hsneg hp k j) (sub_nonneg.mpr (hge j))
  have hdiv_pos : 0 < m.choiceProb k p / |m.lambdaDiag p k| :=
    div_pos (m.choiceProb_pos_of_mem_priceDomain hm hp k) (abs_pos.mpr (hlam_neg k).ne)
  have hz := congrFun (m.zetaMap_def p) k
  have hv := m.neg_inv_lambdaMat_mulVec_choiceProbVec_apply hlam_neg k
  rw [residualZeta_apply, hpk, sub_self, zero_sub]
  simp only [Pi.sub_apply, Pi.neg_apply] at hz hv
  linarith

/-- Alternative existence theorem via Poincaré–Miranda (`framework.tex`, Corollary,
lines 1105–1118): under `HasBoundedOmegaProducts L`, `HasComponentwiseWeakLPBound δ`, and `c > 0`,
there exists a simultaneously stationary price vector `p ∈ priceDomain` with `c < p`. -/
theorem exists_simultaneouslyStationary_of_hasComponentwiseWeakLPBound (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv) {L δ : ℝ}
    (hω : m.HasBoundedOmegaProducts L) (hlp : m.HasComponentwiseWeakLPBound δ)
    (hcost : ∀ j : Fin J, 0 < m.cost j) :
    ∃ p ∈ m.priceDomain, m.IsSimultaneouslyStationary p ∧ ∀ j : Fin J, m.cost j < p j := by
  choose qBar hqBar_gt hqBar_pos using m.eventuallyPointsOutward hm hl hsneg hω hlp
  let φ : (Fin J → ℝ) → Fin J → ℝ := fun y j ↦
    ((1 - y j) / 2) * m.cost j + ((1 + y j) / 2) * qBar j
  have hφ_cont : Continuous φ := continuous_pi fun j ↦
    ((((continuous_const.sub (continuous_apply j)).div_const 2).mul continuous_const).add
      (((continuous_const.add (continuous_apply j)).div_const 2).mul continuous_const))
  have hφ_bounds : ∀ y ∈ unitCube J, ∀ j : Fin J, m.cost j ≤ φ y j ∧ φ y j ≤ qBar j := by
    intro y hy j
    have hyj := mem_unitCube.mp hy j
    have hlt := hqBar_gt j
    refine ⟨?_, ?_⟩ <;> dsimp only [φ] <;> nlinarith [hyj.1, hyj.2]
  have hφ_dom : Set.MapsTo φ (unitCube J) m.priceDomain := fun y hy ↦
    m.mem_priceDomain_iff.mpr fun j ↦
      ⟨lt_of_lt_of_le (hcost j) (hφ_bounds y hy j).1, hlp.1 ▸ ENNReal.ofReal_lt_top⟩
  let F : (Fin J → ℝ) → Fin J → ℝ := fun y ↦ m.residualZeta (φ y)
  have hres_cont : ContinuousOn m.residualZeta m.priceDomain :=
    (continuousOn_id.sub continuousOn_const).sub (m.continuousOn_zetaMap hm hl hsneg)
  have hF_cont : ContinuousOn F (unitCube J) := hres_cont.comp hφ_cont.continuousOn hφ_dom
  obtain ⟨yStar, hyStar, hF0⟩ := exists_zero_poincare_miranda_unitCube hF_cont
    (fun y hy k hyk ↦ by
      have hp_dom := hφ_dom hy
      have hpk : φ y k = m.cost k := by dsimp only [φ]; rw [hyk]; ring
      exact (m.residualZeta_neg_of_eq_cost hm hl hsneg hp_dom
        (fun j ↦ (hφ_bounds y hy j).1) hpk).le)
    (fun y hy k hyk ↦ by
      have hp_dom := hφ_dom hy
      have hpk : φ y k = qBar k := by dsimp only [φ]; rw [hyk]; ring
      exact (hqBar_pos k (φ y) hp_dom hpk.ge).le)
  have hp_dom := hφ_dom hyStar
  have hstat : m.IsSimultaneouslyStationary (φ yStar) :=
    (m.isSimultaneouslyStationary_iff_residualZeta_eq_zero hm hl hsneg hp_dom).mpr hF0
  exact ⟨φ yStar, hp_dom, hstat, fun j ↦
    m.cost_lt_of_isSimultaneouslyStationary hm hl hsneg hp_dom hstat j⟩

end StationaryPriceExistence

end MixedLogitModel

/-- Concrete existence witness: the canonical two-firm linear logit benchmark `twoFirmLinearLogit`
admits a simultaneously stationary price vector strictly above unit marginal cost. -/
theorem twoFirmLinearLogit_exists_simultaneouslyStationary :
    ∃ p ∈ twoFirmLinearLogit.priceDomain, twoFirmLinearLogit.IsSimultaneouslyStationary p ∧
      ∀ j : Fin 2, twoFirmLinearLogit.cost j < p j := by
  obtain ⟨p, hp, hstat, hbounds⟩ :=
    twoFirmLinearLogit.exists_simultaneouslyStationary_of_hasBoundedEtaAssump
      twoFirmLinearLogit_isMixedLogitUtility twoFirmLinearLogit_hasLeibnizRuleCondition
      twoFirmLinearLogit_hasStrictlyNegUtilityDeriv
      (by simp [twoFirmLinearLogit_def]) twoFirmLinearLogit_hasBoundedEtaAssump
  exact ⟨p, hp, hstat, fun j ↦ (hbounds j).1⟩

end Papers.arxiv_1012_5836
end
