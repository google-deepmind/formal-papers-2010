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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mixed-Logit Bertrand Pricing Model, Jacobians, Markup Maps, and Structural Assumptions

Core carriers, choice probabilities, firm profit objectives, Jacobian decomposition matrices
($\Lambda$, $\Gamma$, $\tilde{\Gamma}$, $\tilde{\Omega}$), markup maps ($\eta$, $\zeta$),
residual operators ($F_\pi$, $F_\eta$, $F_\zeta$), and paper assumptions (both original and
repaired) for Bertrand-Nash pricing under mixed-logit demand. Concrete model constructors and
Section 1.1 examples live in `Papers/arxiv_1012_5836/ConcreteModels.lean`.

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel`: mixed-logit Bertrand pricing model over a measurable
  demographic space `Θ` with `J` products and `F` firms.
- `Papers.arxiv_1012_5836.partialDeriv`: coordinatewise partial derivative on `Fin J → ℝ`.
- `Papers.arxiv_1012_5836.MixedLogitModel.ςStar`, `priceDomain`, `activeSet`, `expUtil`, `denom`,
  `logitProb`, `choiceProb`, `choiceProbVec`, `logitProfit`, `profit`, `combinedGrad`,
  `IsSimultaneouslyStationary`, `IsLocalEquilibrium`: domains, logit and mixed-logit choice
  probabilities, firm profits, combined gradient, and equilibrium notions.
- `Papers.arxiv_1012_5836.MixedLogitModel.choiceJac`, `intraFirmJac`, `lambdaDiag`, `lambdaMat`,
  `gammaMat`, `intraFirmGamma`, `omegaMat`, `firmBlock`, `firmVec`, `choiceJacFirm`,
  `lambdaFirm`, `gammaFirm`, `omegaFirm`: choice-probability Jacobians, decomposition matrices,
  and firm-level subblocks.
- `Papers.arxiv_1012_5836.MixedLogitModel.etaMap`, `zetaMap`, `residualPi`, `residualEta`,
  `residualZeta`, `psiDom`, `inclusiveValueL`, `inclusiveValue`: BLP and $\zeta$ markup maps,
  residual systems, Leibniz dominance kernel, and inclusive values.
- `Papers.arxiv_1012_5836.MixedLogitModel.IsMixedLogitUtility`, `HasStrictlyNegUtilityDeriv`,
  `HasBoundedProfitsAssump`, `HasVanishingProfitsTail`, `HasLeibnizRuleCondition`, `HasLPBound`,
  `HasUniformOmegaBound`, `HasBoundedEtaAssump`, `HasBoundedOmegaProducts`,
  `HasVanishingLambdaAssump`, `HasDominatedVanishingLambda`, `HasWeakLPBound`,
  `HasComponentwiseWeakLPBound`, `hasWeakLPBound_of_lpBound`,
  `hasComponentwiseWeakLPBound_of_lpBound`: standing and analytical assumptions and asymptotic
  implications.

## Source correspondence
- `framework.tex`, Section 1.1–1.3 (lines 42–365):
  `MixedLogitModel`, `IsMixedLogitUtility`, `HasBoundedProfitsAssump`, `logitProb`, `choiceProb`,
  `profit`.
- `framework.tex`, Section 1.4–1.7 (lines 429–545, 724–805, 901–975):
  `combinedGrad`, `IsSimultaneouslyStationary`, `IsLocalEquilibrium`, `choiceJac`, `intraFirmJac`,
  `lambdaDiag`, `lambdaMat`, `gammaMat`, `intraFirmGamma`, `omegaMat`, `firmBlock`, `psiDom`,
  `HasLeibnizRuleCondition`, `etaMap`, `zetaMap`, `HasLPBound`, `HasUniformOmegaBound`,
  `HasBoundedEtaAssump`, `HasBoundedOmegaProducts`.
- `extendednummethods.tex`, Section 2.2–2.3 (lines 95–280):
  `HasVanishingLambdaAssump`, `residualPi`, `residualEta`, `residualZeta`, `HasWeakLPBound`,
  `hasWeakLPBound_of_lpBound`, `hasComponentwiseWeakLPBound_of_lpBound`.

## Formalization Notes
- `framework.tex` (lines 350–414, Assumption `BoundedProfitsAssump`):
  requiring $\sup \{p \mu(\bar{p}_j > p) : p \in (0, \varsigma_*)\} < \infty$ bounds profits,
  whereas vanishing of profits as $p_j \uparrow \varsigma_*$ when $\varsigma_* = \infty$ requires
  $p \mu(\bar{p}_j > p) \to 0$ (`HasVanishingProfitsTail`).
- `extendednummethods.tex` (lines 97–118, Assumption `LVA`): uniform
  $L^1$ boundedness $p_k \int \psi_k(\theta, p_k)\,d\mu(\theta) \le M$ together with pointwise a.e.
  convergence does not yield Dominated Convergence in Lemma `LambdaVanishes`;
  `HasDominatedVanishingLambda` provides the uniform integrable dominating function $\varphi$.
- `extendednummethods.tex` (lines 197–208, `BoundedAssumption2`) and
  `framework.tex` (lines 1039–1085, Lemma `EventuallyPointsOutward`): the norm-ratio bound
  `HasWeakLPBound` does not bound the single-component ratio $P_k(\vec{p}) / (|\lambda_k(\vec{p})|
  p_k)$ uniformly in competitor prices when $\|\vec{p}\|_\infty \gg p_k$;
  `HasComponentwiseWeakLPBound` states the componentwise bound used by `EventuallyPointsOutward`.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix

section GeneralDefs

/-- Partial derivative of `g : (Fin J → ℝ) → ℝ` with respect to coordinate `k` at price vector
`p`. -/
noncomputable def partialDeriv {J : ℕ} (g : (Fin J → ℝ) → ℝ) (k : Fin J)
    (p : Fin J → ℝ) : ℝ :=
  deriv (fun t ↦ g (Function.update p k t)) (p k)

lemma partialDeriv_def {J : ℕ} (g : (Fin J → ℝ) → ℝ) (k : Fin J) (p : Fin J → ℝ) :
    partialDeriv g k p = deriv (fun t ↦ g (Function.update p k t)) (p k) := rfl

@[simp]
lemma partialDeriv_const {J : ℕ} (c : ℝ) (k : Fin J) (p : Fin J → ℝ) :
    partialDeriv (fun _ ↦ c) k p = 0 := by simp [partialDeriv]

lemma partialDeriv_eq_of_eventuallyEq {J : ℕ} {g₁ g₂ : (Fin J → ℝ) → ℝ} {k : Fin J}
    {p : Fin J → ℝ} (h : (fun t ↦ g₁ (Function.update p k t)) =ᶠ[𝓝 (p k)]
      (fun t ↦ g₂ (Function.update p k t))) :
    partialDeriv g₁ k p = partialDeriv g₂ k p :=
  Filter.EventuallyEq.deriv_eq h

end GeneralDefs

/-- A mixed-logit Bertrand pricing model over a measurable demographic space `Θ`, with `J`
products partitioned among `F` firms, fixed nonnegative unit costs, price-dependent and
non-price utilities, outside-good utility, and individual reservation prices `ς`. -/
@[ext]
structure MixedLogitModel (Θ : Type*) [MeasurableSpace Θ] (J F : ℕ) where
  /-- Probability distribution over consumer demographics. -/
  μ : MeasureTheory.Measure Θ
  /-- Proof that `μ` is a probability measure. -/
  isProbabilityMeasure : MeasureTheory.IsProbabilityMeasure μ
  /-- Assignment of each product `j : Fin J` to the firm `firm j : Fin F` offering it. -/
  firm : Fin J → Fin F
  /-- Fixed unit cost of each product. -/
  cost : Fin J → ℝ
  /-- Nonnegativity of unit costs. -/
  cost_nonneg : ∀ j, 0 ≤ cost j
  /-- Price-dependent systematic utility component on `(0, ς θ)`. -/
  w : Fin J → Θ → ℝ → ℝ
  /-- Non-price systematic utility component. -/
  v : Fin J → Θ → ℝ
  /-- Outside-good utility valuation. -/
  ϑ : Θ → ℝ
  /-- Individual-specific reservation price in `[0, ∞]`. -/
  ς : Θ → ℝ≥0∞
  /-- Almost sure positivity of individual reservation prices. -/
  ς_pos : ∀ᵐ θ ∂μ, 0 < ς θ

instance instIsProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) : MeasureTheory.IsProbabilityMeasure m.μ :=
  m.isProbabilityMeasure

namespace MixedLogitModel

section CoreDefs

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Essential supremum $\varsigma_* = \mathrm{ess\,sup}_\mu \varsigma$ of individual reservation
prices. -/
noncomputable def ςStar : ℝ≥0∞ := essSup m.ς m.μ

lemma ςStar_def : m.ςStar = essSup m.ς m.μ := rfl
lemma ae_le_ςStar : ∀ᵐ θ ∂m.μ, m.ς θ ≤ m.ςStar := ae_le_essSup

lemma ςStar_pos : 0 < m.ςStar := by
  by_contra h
  have h0 : m.ςStar = 0 := le_antisymm (not_lt.mp h) bot_le
  have hle : ∀ᵐ θ ∂m.μ, m.ς θ ≤ 0 := m.ae_le_ςStar.mono fun _ hθ ↦ hθ.trans_eq h0
  have hfalse : ∀ᵐ θ ∂m.μ, False := (m.ς_pos.and hle).mono fun _ ⟨hp, hl⟩ ↦ hp.not_ge hl
  rw [Filter.eventually_false_iff_eq_bot, MeasureTheory.ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero m.μ hfalse

/-- Open price domain $(0, \varsigma_*)^J$ in `Fin J → ℝ`. -/
def priceDomain : Set (Fin J → ℝ) := {p | ∀ j, 0 < p j ∧ ENNReal.ofReal (p j) < m.ςStar}
lemma priceDomain_def :
    m.priceDomain = {p | ∀ j, 0 < p j ∧ ENNReal.ofReal (p j) < m.ςStar} := rfl
@[simp] lemma mem_priceDomain_iff {p : Fin J → ℝ} :
    p ∈ m.priceDomain ↔ ∀ j, 0 < p j ∧ ENNReal.ofReal (p j) < m.ςStar := Iff.rfl

lemma priceDomain_nonempty : m.priceDomain.Nonempty := by
  by_cases htop : m.ςStar = ⊤
  · refine ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, ?_⟩⟩
    rw [htop]; exact ENNReal.ofReal_lt_top
  · have hpos : 0 < m.ςStar.toReal := ENNReal.toReal_pos m.ςStar_pos.ne' htop
    refine ⟨fun _ ↦ m.ςStar.toReal / 2, fun _ ↦ ⟨half_pos hpos, ?_⟩⟩
    calc ENNReal.ofReal (m.ςStar.toReal / 2)
        < ENNReal.ofReal m.ςStar.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
      _ = m.ςStar := ENNReal.ofReal_toReal htop

/-- Set of consumer types $\mathcal{L}(p) = \{\theta : \varsigma(\theta) > p\}$ willing to
consider purchasing at price `p`. -/
def activeSet (p : ℝ) : Set Θ := {θ | ENNReal.ofReal p < m.ς θ}
lemma activeSet_def (p : ℝ) : m.activeSet p = {θ | ENNReal.ofReal p < m.ς θ} := rfl
@[simp] lemma mem_activeSet_iff {p : ℝ} {θ : Θ} :
    θ ∈ m.activeSet p ↔ ENNReal.ofReal p < m.ς θ := Iff.rfl
lemma activeSet_anti {p q : ℝ} (hpq : p ≤ q) : m.activeSet q ⊆ m.activeSet p := fun _ hq ↦
  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hpq) hq

lemma activeSet_pos_measure_of_mem_priceDomain {p : Fin J → ℝ} (hp : p ∈ m.priceDomain)
    (j : Fin J) : 0 < m.μ (m.activeSet (p j)) := by
  have hlt : ENNReal.ofReal (p j) < essSup m.ς m.μ := (hp j).2
  rw [essSup_eq_sInf] at hlt
  have hne : m.μ {θ | ENNReal.ofReal (p j) < m.ς θ} ≠ 0 :=
    fun hzero ↦ hlt.not_ge (csInf_le (OrderBot.bddBelow _) hzero)
  exact pos_iff_ne_zero.mpr hne

/-- Exponential systematic utility $\exp(w_j(\theta, p) + v_j(\theta))$ for $p < \varsigma(\theta)$
and $0$ otherwise. -/
noncomputable def expUtil (j : Fin J) (θ : Θ) (p : ℝ) : ℝ :=
  @ite ℝ (ENNReal.ofReal p < m.ς θ) (Classical.propDecidable _)
    (Real.exp (m.w j θ p + m.v j θ)) 0
lemma expUtil_def (j : Fin J) (θ : Θ) (p : ℝ) :
    m.expUtil j θ p = @ite ℝ (ENNReal.ofReal p < m.ς θ) (Classical.propDecidable _)
      (Real.exp (m.w j θ p + m.v j θ)) 0 := rfl
lemma expUtil_of_lt {j : Fin J} {θ : Θ} {p : ℝ} (h : ENNReal.ofReal p < m.ς θ) :
    m.expUtil j θ p = Real.exp (m.w j θ p + m.v j θ) := by simp only [expUtil_def, h, ↓reduceIte]
@[simp] lemma expUtil_of_le {j : Fin J} {θ : Θ} {p : ℝ} (h : m.ς θ ≤ ENNReal.ofReal p) :
    m.expUtil j θ p = 0 := by simp only [expUtil_def, not_lt.mpr h, ↓reduceIte]
lemma expUtil_nonneg (j : Fin J) (θ : Θ) (p : ℝ) : 0 ≤ m.expUtil j θ p := by
  by_cases h : ENNReal.ofReal p < m.ς θ
  · rw [m.expUtil_of_lt h]; exact (Real.exp_pos _).le
  · rw [m.expUtil_of_le (not_lt.mp h)]
lemma expUtil_pos {j : Fin J} {θ : Θ} {p : ℝ} (h : ENNReal.ofReal p < m.ς θ) :
    0 < m.expUtil j θ p := by rw [m.expUtil_of_lt h]; exact Real.exp_pos _

/-- Individual logit denominator $\exp(\vartheta(\theta)) + \sum_{k=1}^J \exp(u_k(\theta, p_k))$. -/
noncomputable def denom (θ : Θ) (p : Fin J → ℝ) : ℝ :=
  Real.exp (m.ϑ θ) + ∑ k : Fin J, m.expUtil k θ (p k)
lemma denom_def (θ : Θ) (p : Fin J → ℝ) :
    m.denom θ p = Real.exp (m.ϑ θ) + ∑ k : Fin J, m.expUtil k θ (p k) := rfl

lemma denom_pos (θ : Θ) (p : Fin J → ℝ) : 0 < m.denom θ p :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun k _ ↦ m.expUtil_nonneg k θ (p k))

lemma exp_ϑ_le_denom (θ : Θ) (p : Fin J → ℝ) : Real.exp (m.ϑ θ) ≤ m.denom θ p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ m.expUtil_nonneg k θ (p k))

lemma expUtil_lt_denom (j : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.expUtil j θ (p j) < m.denom θ p := by
  rw [denom_def]
  have hle : m.expUtil j θ (p j) ≤ ∑ k : Fin J, m.expUtil k θ (p k) :=
    Finset.single_le_sum (fun k _ ↦ m.expUtil_nonneg k θ (p k)) (Finset.mem_univ j)
  linarith [Real.exp_pos (m.ϑ θ)]

/-- Conditional logit choice probability $P_j^L(\theta, \vec{p})$ for individual `θ`. -/
noncomputable def logitProb (j : Fin J) (θ : Θ) (p : Fin J → ℝ) : ℝ :=
  m.expUtil j θ (p j) / m.denom θ p
lemma logitProb_def (j : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.logitProb j θ p = m.expUtil j θ (p j) / m.denom θ p := rfl
lemma logitProb_nonneg (j : Fin J) (θ : Θ) (p : Fin J → ℝ) : 0 ≤ m.logitProb j θ p :=
  div_nonneg (m.expUtil_nonneg j θ (p j)) (m.denom_pos θ p).le
lemma logitProb_pos_of_mem_activeSet {j : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (h : θ ∈ m.activeSet (p j)) : 0 < m.logitProb j θ p :=
  div_pos (m.expUtil_pos h) (m.denom_pos θ p)
@[simp] lemma logitProb_eq_zero_of_notMem_activeSet {j : Fin J} {θ : Θ} {p : Fin J → ℝ}
    (h : θ ∉ m.activeSet (p j)) : m.logitProb j θ p = 0 := by
  rw [logitProb_def, m.expUtil_of_le (not_lt.mp h), zero_div]
lemma logitProb_lt_one (j : Fin J) (θ : Θ) (p : Fin J → ℝ) : m.logitProb j θ p < 1 :=
  (div_lt_one (m.denom_pos θ p)).mpr (m.expUtil_lt_denom j θ p)
lemma logitProb_le_one (j : Fin J) (θ : Θ) (p : Fin J → ℝ) : m.logitProb j θ p ≤ 1 :=
  (m.logitProb_lt_one j θ p).le

lemma sum_logitProb_eq_one_sub (θ : Θ) (p : Fin J → ℝ) :
    ∑ j : Fin J, m.logitProb j θ p = 1 - Real.exp (m.ϑ θ) / m.denom θ p := by
  have hd : m.denom θ p ≠ 0 := (m.denom_pos θ p).ne'
  simp only [logitProb_def, ← Finset.sum_div]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm (∑ j : Fin J, m.expUtil j θ (p j)),
    ← denom_def, div_self hd]

lemma sum_logitProb_lt_one (θ : Θ) (p : Fin J → ℝ) : ∑ j : Fin J, m.logitProb j θ p < 1 := by
  rw [m.sum_logitProb_eq_one_sub]
  exact sub_lt_self 1 (div_pos (Real.exp_pos (m.ϑ θ)) (m.denom_pos θ p))

/-- Mixed-logit choice probability $P_j(\vec{p}) = \int P_j^L(\theta, \vec{p})\,d\mu(\theta)$. -/
noncomputable def choiceProb (j : Fin J) (p : Fin J → ℝ) : ℝ := ∫ θ, m.logitProb j θ p ∂m.μ
lemma choiceProb_def (j : Fin J) (p : Fin J → ℝ) :
    m.choiceProb j p = ∫ θ, m.logitProb j θ p ∂m.μ := rfl
lemma integrable_logitProb {j : Fin J} {p : Fin J → ℝ}
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.logitProb j θ p) m.μ) :
    MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ :=
  MeasureTheory.Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (m.logitProb_nonneg j θ p)]; exact m.logitProb_le_one j θ p)
lemma choiceProb_nonneg (j : Fin J) (p : Fin J → ℝ) : 0 ≤ m.choiceProb j p :=
  MeasureTheory.integral_nonneg fun θ ↦ m.logitProb_nonneg j θ p

lemma choiceProb_le_one (j : Fin J) (p : Fin J → ℝ) : m.choiceProb j p ≤ 1 := by
  by_cases hint : MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ
  · calc m.choiceProb j p ≤ ∫ _ : Θ, (1 : ℝ) ∂m.μ :=
          MeasureTheory.integral_mono hint (MeasureTheory.integrable_const (1 : ℝ))
            fun θ ↦ m.logitProb_le_one j θ p
      _ = 1 := by simp
  · rw [choiceProb_def, MeasureTheory.integral_undef hint]; exact zero_le_one

lemma sum_choiceProb_lt_one {p : Fin J → ℝ}
    (hint : ∀ j : Fin J, MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ) :
    ∑ j : Fin J, m.choiceProb j p < 1 := by
  rw [show (∑ j : Fin J, m.choiceProb j p) = ∫ θ, (∑ j : Fin J, m.logitProb j θ p) ∂m.μ from
    (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j).symm]
  have hsum_int : MeasureTheory.Integrable (fun θ ↦ ∑ j : Fin J, m.logitProb j θ p) m.μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint j
  have hdiff_int : MeasureTheory.Integrable (fun θ ↦ 1 - ∑ j : Fin J, m.logitProb j θ p) m.μ :=
    (MeasureTheory.integrable_const (1 : ℝ)).sub hsum_int
  have hpos : 0 < ∫ θ, (1 - ∑ j : Fin J, m.logitProb j θ p) ∂m.μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun θ ↦ sub_nonneg.mpr (m.sum_logitProb_lt_one θ p).le) hdiff_int]
    have hsupp : Function.support (fun θ ↦ 1 - ∑ j : Fin J, m.logitProb j θ p) = Set.univ := by
      ext θ; simp [sub_ne_zero.mpr (m.sum_logitProb_lt_one θ p).ne']
    rw [hsupp, MeasureTheory.measure_univ]; exact zero_lt_one
  rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const (1 : ℝ)) hsum_int] at hpos
  simpa using hpos

/-- Vector of mixed-logit choice probabilities $\vec{P}(\vec{p}) \in [0, 1]^J$. -/
noncomputable def choiceProbVec (p : Fin J → ℝ) : Fin J → ℝ := fun j ↦ m.choiceProb j p
lemma choiceProbVec_def (p : Fin J → ℝ) : m.choiceProbVec p = fun j ↦ m.choiceProb j p := rfl
@[simp] lemma choiceProbVec_apply (p : Fin J → ℝ) (j : Fin J) :
    m.choiceProbVec p j = m.choiceProb j p := rfl

/-- Conditional profit $\hat{\pi}_f^L(\theta, \vec{p})$ of firm `f` for demographic `θ`. -/
noncomputable def logitProfit (f : Fin F) (θ : Θ) (p : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, if m.firm j = f then m.logitProb j θ p * (p j - m.cost j) else 0
lemma logitProfit_def (f : Fin F) (θ : Θ) (p : Fin J → ℝ) :
    m.logitProfit f θ p =
      ∑ j : Fin J, if m.firm j = f then m.logitProb j θ p * (p j - m.cost j) else 0 := rfl
lemma logitProfit_eq_sum_filter (f : Fin F) (θ : Θ) (p : Fin J → ℝ) :
    m.logitProfit f θ p =
      ∑ j ∈ Finset.univ.filter (fun j ↦ m.firm j = f),
        m.logitProb j θ p * (p j - m.cost j) := by rw [logitProfit_def, Finset.sum_filter]

lemma integrable_logitProfit {f : Fin F} {p : Fin J → ℝ}
    (hint : ∀ j : Fin J, m.firm j = f →
      MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ) :
    MeasureTheory.Integrable (fun θ ↦ m.logitProfit f θ p) m.μ := by
  simp only [logitProfit_def]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hj : m.firm j = f
  · simp only [hj, ↓reduceIte]; exact (hint j hj).mul_const (p j - m.cost j)
  · simp [hj]

/-- Expected gross normalized profit $\hat{\pi}_f(\vec{p})$ of firm `f`. -/
noncomputable def profit (f : Fin F) (p : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, if m.firm j = f then m.choiceProb j p * (p j - m.cost j) else 0
lemma profit_def (f : Fin F) (p : Fin J → ℝ) :
    m.profit f p =
      ∑ j : Fin J, if m.firm j = f then m.choiceProb j p * (p j - m.cost j) else 0 := rfl

lemma profit_eq_integral_logitProfit {f : Fin F} {p : Fin J → ℝ}
    (hint : ∀ j : Fin J, m.firm j = f →
      MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ) :
    m.profit f p = ∫ θ, m.logitProfit f θ p ∂m.μ := by
  simp only [profit_def, logitProfit_def]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : m.firm j = f
    · simp only [hj, ↓reduceIte, choiceProb_def]
      exact (MeasureTheory.integral_mul_const (p j - m.cost j) _).symm
    · simp [hj]
  · intro j _
    by_cases hj : m.firm j = f
    · simp only [hj, ↓reduceIte]; exact (hint j hj).mul_const (p j - m.cost j)
    · simp [hj]

/-- Combined profit gradient $(\tilde{\nabla}\hat{\pi})(\vec{p}) \in \mathbb{R}^J$ with $k$-th
component $(D_k \hat{\pi}_{f(k)})(\vec{p})$. -/
noncomputable def combinedGrad (p : Fin J → ℝ) : Fin J → ℝ :=
  fun k ↦ partialDeriv (m.profit (m.firm k)) k p
lemma combinedGrad_def (p : Fin J → ℝ) :
    m.combinedGrad p = fun k ↦ partialDeriv (m.profit (m.firm k)) k p := rfl
@[simp] lemma combinedGrad_apply (p : Fin J → ℝ) (k : Fin J) :
    m.combinedGrad p k = partialDeriv (m.profit (m.firm k)) k p := rfl

/-- Simultaneous stationarity condition $(\tilde{\nabla}\hat{\pi})(\vec{p}) = 0$. -/
def IsSimultaneouslyStationary (p : Fin J → ℝ) : Prop := m.combinedGrad p = 0
@[simp] lemma isSimultaneouslyStationary_iff {p : Fin J → ℝ} :
    m.IsSimultaneouslyStationary p ↔ m.combinedGrad p = 0 := Iff.rfl

/-- Local Bertrand-Nash equilibrium: every firm's price subvector locally maximizes its profit
holding competitors' prices fixed. -/
def IsLocalEquilibrium (p : Fin J → ℝ) : Prop :=
  ∀ f : Fin F,
    IsLocalMax (fun q : Fin J → ℝ ↦ m.profit f (fun j ↦ if m.firm j = f then q j else p j)) p
lemma isLocalEquilibrium_iff {p : Fin J → ℝ} :
    m.IsLocalEquilibrium p ↔
      ∀ f : Fin F, IsLocalMax
        (fun q : Fin J → ℝ ↦ m.profit f (fun j ↦ if m.firm j = f then q j else p j)) p :=
  Iff.rfl

end CoreDefs

section JacobiansAndBlocks

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Jacobian matrix $(D\vec{P})(\vec{p})$ of choice probabilities with `(j, k)` entry
`(D_k P_j)(p)`. -/
noncomputable def choiceJac (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦ partialDeriv (m.choiceProb j) k p
lemma choiceJac_def (p : Fin J → ℝ) :
    m.choiceJac p = Matrix.of fun j k ↦ partialDeriv (m.choiceProb j) k p := rfl
@[simp] lemma choiceJac_apply (p : Fin J → ℝ) (j k : Fin J) :
    m.choiceJac p j k = partialDeriv (m.choiceProb j) k p := rfl

/-- Intra-firm Jacobian $(\tilde{D}\vec{P})(\vec{p})$ retaining `(D_k P_j)(p)` when
`firm j = firm k` and `0` otherwise. -/
noncomputable def intraFirmJac (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦ if m.firm j = m.firm k then partialDeriv (m.choiceProb j) k p else 0
lemma intraFirmJac_def (p : Fin J → ℝ) :
    m.intraFirmJac p =
      Matrix.of fun j k ↦ if m.firm j = m.firm k then partialDeriv (m.choiceProb j) k p else 0 :=
  rfl
@[simp] lemma intraFirmJac_apply (p : Fin J → ℝ) (j k : Fin J) :
    m.intraFirmJac p j k =
      if m.firm j = m.firm k then partialDeriv (m.choiceProb j) k p else 0 := rfl
lemma intraFirmJac_apply_of_eq {p : Fin J → ℝ} {j k : Fin J} (h : m.firm j = m.firm k) :
    m.intraFirmJac p j k = partialDeriv (m.choiceProb j) k p := by simp [h]
lemma intraFirmJac_apply_of_ne {p : Fin J → ℝ} {j k : Fin J} (h : m.firm j ≠ m.firm k) :
    m.intraFirmJac p j k = 0 := by simp [h]

/-- Diagonal entries $\lambda_j(\vec{p}) = \int_{\mathcal{L}(p_j)} (Dw_j)(\theta, p_j)
P_j^L(\theta, \vec{p})\,d\mu(\theta)$. -/
noncomputable def lambdaDiag (p : Fin J → ℝ) : Fin J → ℝ :=
  fun j ↦ ∫ θ in m.activeSet (p j), deriv (m.w j θ) (p j) * m.logitProb j θ p ∂m.μ
lemma lambdaDiag_def (p : Fin J → ℝ) :
    m.lambdaDiag p =
      fun j ↦ ∫ θ in m.activeSet (p j), deriv (m.w j θ) (p j) * m.logitProb j θ p ∂m.μ := rfl
@[simp] lemma lambdaDiag_apply (p : Fin J → ℝ) (j : Fin J) :
    m.lambdaDiag p j =
      ∫ θ in m.activeSet (p j), deriv (m.w j θ) (p j) * m.logitProb j θ p ∂m.μ := rfl

/-- Diagonal matrix $\bsym{\Lambda}(\vec{p}) = \mathrm{diag}(\bsym{\lambda}(\vec{p}))$. -/
noncomputable def lambdaMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.diagonal (m.lambdaDiag p)
lemma lambdaMat_def (p : Fin J → ℝ) : m.lambdaMat p = Matrix.diagonal (m.lambdaDiag p) := rfl
@[simp] lemma lambdaMat_apply (p : Fin J → ℝ) (j k : Fin J) :
    m.lambdaMat p j k = if j = k then m.lambdaDiag p j else 0 :=
  Matrix.diagonal_apply (m.lambdaDiag p) j k

@[simp] lemma lambdaMat_transpose (p : Fin J → ℝ) : (m.lambdaMat p)ᵀ = m.lambdaMat p :=
  Matrix.diagonal_transpose (m.lambdaDiag p)

lemma inv_lambdaMat_eq_diagonal {p : Fin J → ℝ} (h : ∀ j, m.lambdaDiag p j ≠ 0) :
    (m.lambdaMat p)⁻¹ = Matrix.diagonal (fun j ↦ (m.lambdaDiag p j)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [lambdaMat_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin J) (α := ℝ) using 2
  ext j; exact inv_mul_cancel₀ (h j)

/-- Full cross-price matrix $\bsym{\Gamma}(\vec{p})$ with entries $\gamma_{j,k}(\vec{p})$. -/
noncomputable def gammaMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦
    ∫ θ in m.activeSet (p j) ∩ m.activeSet (p k),
      m.logitProb j θ p * m.logitProb k θ p * deriv (m.w k θ) (p k) ∂m.μ

lemma gammaMat_def (p : Fin J → ℝ) :
    m.gammaMat p = Matrix.of fun j k ↦
      ∫ θ in m.activeSet (p j) ∩ m.activeSet (p k),
        m.logitProb j θ p * m.logitProb k θ p * deriv (m.w k θ) (p k) ∂m.μ := rfl

@[simp] lemma gammaMat_apply (p : Fin J → ℝ) (j k : Fin J) :
    m.gammaMat p j k =
      ∫ θ in m.activeSet (p j) ∩ m.activeSet (p k),
        m.logitProb j θ p * m.logitProb k θ p * deriv (m.w k θ) (p k) ∂m.μ := rfl

/-- Intra-firm cross-price matrix $\tilde{\bsym{\Gamma}}(\vec{p})$. -/
noncomputable def intraFirmGamma (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦ if m.firm j = m.firm k then m.gammaMat p j k else 0

lemma intraFirmGamma_def (p : Fin J → ℝ) :
    m.intraFirmGamma p =
      Matrix.of fun j k ↦ if m.firm j = m.firm k then m.gammaMat p j k else 0 := rfl

@[simp] lemma intraFirmGamma_apply (p : Fin J → ℝ) (j k : Fin J) :
    m.intraFirmGamma p j k = if m.firm j = m.firm k then m.gammaMat p j k else 0 := rfl

lemma intraFirmGamma_apply_of_eq {p : Fin J → ℝ} {j k : Fin J} (h : m.firm j = m.firm k) :
    m.intraFirmGamma p j k = m.gammaMat p j k := by simp [h]

lemma intraFirmGamma_apply_of_ne {p : Fin J → ℝ} {j k : Fin J} (h : m.firm j ≠ m.firm k) :
    m.intraFirmGamma p j k = 0 := by simp [h]

/-- Scaled intra-firm cross-price matrix $\tilde{\bsym{\Omega}}(\vec{p}) =
\bsym{\Lambda}(\vec{p})^{-1} \tilde{\bsym{\Gamma}}(\vec{p})^\top$. -/
noncomputable def omegaMat (p : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  (m.lambdaMat p)⁻¹ * (m.intraFirmGamma p)ᵀ

lemma omegaMat_def (p : Fin J → ℝ) :
    m.omegaMat p = (m.lambdaMat p)⁻¹ * (m.intraFirmGamma p)ᵀ := rfl

lemma omegaMat_apply_of_inv {p : Fin J → ℝ} (h : ∀ i, m.lambdaDiag p i ≠ 0) (k j : Fin J) :
    m.omegaMat p k j =
      if m.firm j = m.firm k then (m.lambdaDiag p k)⁻¹ * m.gammaMat p j k else 0 := by
  rw [omegaMat_def, m.inv_lambdaMat_eq_diagonal h, Matrix.diagonal_mul]
  dsimp only [Matrix.of_apply, Matrix.transpose_apply]
  rw [intraFirmGamma_apply]
  split_ifs with hjk
  · rfl
  · exact mul_zero _

lemma omegaMat_apply_of_ne {p : Fin J → ℝ} (h : ∀ i, m.lambdaDiag p i ≠ 0) {k j : Fin J}
    (hfk : m.firm j ≠ m.firm k) : m.omegaMat p k j = 0 := by
  rw [m.omegaMat_apply_of_inv h k j]; simp [hfk]

/-- Submatrix block `A_{f,f}` indexed by products `{j : Fin J // m.firm j = f}` of firm `f`. -/
def firmBlock (f : Fin F) (A : Matrix (Fin J) (Fin J) ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  A.submatrix Subtype.val Subtype.val

lemma firmBlock_def (f : Fin F) (A : Matrix (Fin J) (Fin J) ℝ) :
    m.firmBlock f A = A.submatrix Subtype.val Subtype.val := rfl

@[simp] lemma firmBlock_apply (f : Fin F) (A : Matrix (Fin J) (Fin J) ℝ)
    (j k : {i : Fin J // m.firm i = f}) : m.firmBlock f A j k = A j.1 k.1 := rfl
@[simp] lemma firmBlock_transpose (f : Fin F) (A : Matrix (Fin J) (Fin J) ℝ) :
    m.firmBlock f Aᵀ = (m.firmBlock f A)ᵀ := rfl
@[simp] lemma firmBlock_one (f : Fin F) :
    m.firmBlock f (1 : Matrix (Fin J) (Fin J) ℝ) = 1 := by
  ext j k; simp [Matrix.one_apply, Subtype.ext_iff]
@[simp] lemma firmBlock_add (f : Fin F) (A B : Matrix (Fin J) (Fin J) ℝ) :
    m.firmBlock f (A + B) = m.firmBlock f A + m.firmBlock f B := rfl
@[simp] lemma firmBlock_sub (f : Fin F) (A B : Matrix (Fin J) (Fin J) ℝ) :
    m.firmBlock f (A - B) = m.firmBlock f A - m.firmBlock f B := rfl
@[simp] lemma firmBlock_smul (f : Fin F) (c : ℝ) (A : Matrix (Fin J) (Fin J) ℝ) :
    m.firmBlock f (c • A) = c • m.firmBlock f A := rfl

/-- Restriction of a vector `x : Fin J → ℝ` to the products `{j : Fin J // m.firm j = f}` of firm
`f`. -/
def firmVec (f : Fin F) (x : Fin J → ℝ) : {j : Fin J // m.firm j = f} → ℝ := fun j ↦ x j.1

lemma firmVec_def (f : Fin F) (x : Fin J → ℝ) : m.firmVec f x = fun j ↦ x j.1 := rfl
@[simp] lemma firmVec_apply (f : Fin F) (x : Fin J → ℝ) (j : {i : Fin J // m.firm i = f}) :
    m.firmVec f x j = x j.1 := rfl
@[simp] lemma firmVec_add (f : Fin F) (x y : Fin J → ℝ) :
    m.firmVec f (x + y) = m.firmVec f x + m.firmVec f y := rfl
@[simp] lemma firmVec_sub (f : Fin F) (x y : Fin J → ℝ) :
    m.firmVec f (x - y) = m.firmVec f x - m.firmVec f y := rfl

@[simp] lemma firmBlock_diagonal (f : Fin F) (d : Fin J → ℝ) :
    m.firmBlock f (Matrix.diagonal d) = Matrix.diagonal (m.firmVec f d) := by
  ext j k; simp [Matrix.diagonal_apply, Subtype.ext_iff]

lemma firmBlock_mul_of_intraFirm (f : Fin F) {A B : Matrix (Fin J) (Fin J) ℝ}
    (hA : ∀ j k, m.firm j ≠ m.firm k → A j k = 0) :
    m.firmBlock f (A * B) = m.firmBlock f A * m.firmBlock f B := by
  ext j k
  simp only [firmBlock_apply, Matrix.mul_apply]
  have hzero : ∀ i : Fin J, i ∉ Finset.univ.filter (fun i ↦ m.firm i = f) →
      A j.1 i * B i k.1 = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hA j.1 i (fun hc ↦ hi (j.2 ▸ hc.symm)), zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ m.firm i = f) fun i _ hne ↦ by
    by_contra hc; exact hne (hzero i (by simpa using hc))]
  exact Finset.sum_subtype (Finset.univ.filter fun i ↦ m.firm i = f)
    (p := fun i ↦ m.firm i = f) (fun _ ↦ by simp) (fun i ↦ A j.1 i * B i k.1)

lemma firmBlock_mulVec_of_intraFirm (f : Fin F) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : ∀ j k, m.firm j ≠ m.firm k → A j k = 0) (x : Fin J → ℝ) :
    m.firmVec f (A *ᵥ x) = m.firmBlock f A *ᵥ m.firmVec f x := by
  ext j
  simp only [firmVec_apply, Matrix.mulVec, dotProduct, firmBlock_apply]
  have hzero : ∀ i : Fin J, i ∉ Finset.univ.filter (fun i ↦ m.firm i = f) →
      A j.1 i * x i = 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hA j.1 i (fun hc ↦ hi (j.2 ▸ hc.symm)), zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ m.firm i = f) fun i _ hne ↦ by
    by_contra hc; exact hne (hzero i (by simpa using hc))]
  exact Finset.sum_subtype (Finset.univ.filter fun i ↦ m.firm i = f)
    (p := fun i ↦ m.firm i = f) (fun _ ↦ by simp) (fun i ↦ A j.1 i * x i)

/-- Firm-level choice probability Jacobian $(D_f \vec{P}_f)(\vec{p})$ indexed by firm `f`'s
products. -/
noncomputable def choiceJacFirm (f : Fin F) (p : Fin J → ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  m.firmBlock f (m.choiceJac p)

lemma choiceJacFirm_def (f : Fin F) (p : Fin J → ℝ) :
    m.choiceJacFirm f p = m.firmBlock f (m.choiceJac p) := rfl
@[simp] lemma choiceJacFirm_apply (f : Fin F) (p : Fin J → ℝ)
    (j k : {i : Fin J // m.firm i = f}) :
    m.choiceJacFirm f p j k = partialDeriv (m.choiceProb j.1) k.1 p := rfl
lemma choiceJacFirm_eq_firmBlock_intraFirmJac (f : Fin F) (p : Fin J → ℝ) :
    m.choiceJacFirm f p = m.firmBlock f (m.intraFirmJac p) := by ext j k; simp [j.2, k.2]

/-- Firm-level diagonal matrix $\bsym{\Lambda}_f(\vec{p})$. -/
noncomputable def lambdaFirm (f : Fin F) (p : Fin J → ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  m.firmBlock f (m.lambdaMat p)

lemma lambdaFirm_def (f : Fin F) (p : Fin J → ℝ) :
    m.lambdaFirm f p = m.firmBlock f (m.lambdaMat p) := rfl
@[simp] lemma lambdaFirm_apply (f : Fin F) (p : Fin J → ℝ)
    (j k : {i : Fin J // m.firm i = f}) :
    m.lambdaFirm f p j k = if j = k then m.lambdaDiag p j.1 else 0 := by
  simp [lambdaFirm_def, Subtype.ext_iff]
lemma lambdaFirm_eq_diagonal (f : Fin F) (p : Fin J → ℝ) :
    m.lambdaFirm f p = Matrix.diagonal (m.firmVec f (m.lambdaDiag p)) :=
  m.firmBlock_diagonal f (m.lambdaDiag p)

lemma inv_lambdaFirm_eq_diagonal (f : Fin F) {p : Fin J → ℝ}
    (h : ∀ j : {i : Fin J // m.firm i = f}, m.lambdaDiag p j.1 ≠ 0) :
    (m.lambdaFirm f p)⁻¹ = Matrix.diagonal (fun j ↦ (m.lambdaDiag p j.1)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [lambdaFirm_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := {i : Fin J // m.firm i = f}) (α := ℝ) using 2
  ext j; exact inv_mul_cancel₀ (h j)

/-- Firm-level cross-price matrix $\bsym{\Gamma}_f(\vec{p})$. -/
noncomputable def gammaFirm (f : Fin F) (p : Fin J → ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  m.firmBlock f (m.gammaMat p)

lemma gammaFirm_def (f : Fin F) (p : Fin J → ℝ) :
    m.gammaFirm f p = m.firmBlock f (m.gammaMat p) := rfl
@[simp] lemma gammaFirm_apply (f : Fin F) (p : Fin J → ℝ)
    (j k : {i : Fin J // m.firm i = f}) : m.gammaFirm f p j k = m.gammaMat p j.1 k.1 := rfl
lemma gammaFirm_eq_firmBlock_intraFirmGamma (f : Fin F) (p : Fin J → ℝ) :
    m.gammaFirm f p = m.firmBlock f (m.intraFirmGamma p) := by ext j k; simp [j.2, k.2]

/-- Firm-level scaled matrix $\bsym{\Omega}_f(\vec{p}) =
\bsym{\Lambda}_f(\vec{p})^{-1} \bsym{\Gamma}_f(\vec{p})^\top$. -/
noncomputable def omegaFirm (f : Fin F) (p : Fin J → ℝ) :
    Matrix {j : Fin J // m.firm j = f} {j : Fin J // m.firm j = f} ℝ :=
  (m.lambdaFirm f p)⁻¹ * (m.gammaFirm f p)ᵀ

lemma omegaFirm_def (f : Fin F) (p : Fin J → ℝ) :
    m.omegaFirm f p = (m.lambdaFirm f p)⁻¹ * (m.gammaFirm f p)ᵀ := rfl

lemma omegaFirm_apply_of_inv (f : Fin F) {p : Fin J → ℝ}
    (h : ∀ j : {i : Fin J // m.firm i = f}, m.lambdaDiag p j.1 ≠ 0)
    (k j : {i : Fin J // m.firm i = f}) :
    m.omegaFirm f p k j = (m.lambdaDiag p k.1)⁻¹ * m.gammaMat p j.1 k.1 := by
  rw [omegaFirm_def, m.inv_lambdaFirm_eq_diagonal f h, Matrix.diagonal_mul]
  rfl

lemma omegaFirm_eq_firmBlock_omegaMat (f : Fin F) {p : Fin J → ℝ}
    (h : ∀ i : Fin J, m.lambdaDiag p i ≠ 0) :
    m.omegaFirm f p = m.firmBlock f (m.omegaMat p) := by
  ext k j
  rw [m.omegaFirm_apply_of_inv f (fun i ↦ h i.1), firmBlock_apply,
    m.omegaMat_apply_of_inv h k.1 j.1]
  have hj : m.firm j.1 = m.firm k.1 := j.2.trans k.2.symm
  simp [hj]

end JacobiansAndBlocks

section MarkupMapsAndInclusiveValue

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- BLP markup function $\bsym{\eta}(\vec{p}) = -(\tilde{D}\vec{P})(\vec{p})^{-\top}
\vec{P}(\vec{p})$. -/
noncomputable def etaMap (p : Fin J → ℝ) : Fin J → ℝ :=
  -((m.intraFirmJac p)ᵀ)⁻¹ *ᵥ m.choiceProbVec p

lemma etaMap_def (p : Fin J → ℝ) :
    m.etaMap p = -((m.intraFirmJac p)ᵀ)⁻¹ *ᵥ m.choiceProbVec p := rfl

/-- $\bsym{\zeta}$-markup function $\bsym{\zeta}(\vec{p}) = \tilde{\bsym{\Omega}}(\vec{p})(\vec{p} -
\vec{c}) - \bsym{\Lambda}(\vec{p})^{-1} \vec{P}(\vec{p})$. -/
noncomputable def zetaMap (p : Fin J → ℝ) : Fin J → ℝ :=
  m.omegaMat p *ᵥ (p - m.cost) - (m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p

lemma zetaMap_def (p : Fin J → ℝ) :
    m.zetaMap p = m.omegaMat p *ᵥ (p - m.cost) - (m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p := rfl

lemma zetaMap_apply (p : Fin J → ℝ) (k : Fin J) :
    m.zetaMap p k =
      (m.omegaMat p *ᵥ (p - m.cost)) k - ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p) k := rfl

lemma zetaMap_apply_of_inv {p : Fin J → ℝ} (h : ∀ i, m.lambdaDiag p i ≠ 0) (k : Fin J) :
    m.zetaMap p k =
      (∑ j : Fin J, m.omegaMat p k j * (p j - m.cost j)) -
        (m.lambdaDiag p k)⁻¹ * m.choiceProb k p := by
  rw [zetaMap_apply, m.inv_lambdaMat_eq_diagonal h, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-- Combined-gradient residual operator $\vec{F}_\pi(\vec{p}) = (\tilde{\nabla}\hat{\pi})(\vec{p})$.
-/
noncomputable def residualPi (p : Fin J → ℝ) : Fin J → ℝ := m.combinedGrad p

lemma residualPi_def (p : Fin J → ℝ) : m.residualPi p = m.combinedGrad p := rfl
@[simp] lemma residualPi_apply (p : Fin J → ℝ) (k : Fin J) :
    m.residualPi p k = m.combinedGrad p k := rfl

/-- BLP-markup residual operator $\vec{F}_\eta(\vec{p}) = \vec{p} - \vec{c} -
\bsym{\eta}(\vec{p})$. -/
noncomputable def residualEta (p : Fin J → ℝ) : Fin J → ℝ := p - m.cost - m.etaMap p
lemma residualEta_def (p : Fin J → ℝ) : m.residualEta p = p - m.cost - m.etaMap p := rfl
@[simp] lemma residualEta_apply (p : Fin J → ℝ) (k : Fin J) :
    m.residualEta p k = p k - m.cost k - m.etaMap p k := rfl

/-- $\bsym{\zeta}$-markup residual operator $\vec{F}_\zeta(\vec{p}) = \vec{p} - \vec{c} -
\bsym{\zeta}(\vec{p})$. -/
noncomputable def residualZeta (p : Fin J → ℝ) : Fin J → ℝ := p - m.cost - m.zetaMap p
lemma residualZeta_def (p : Fin J → ℝ) : m.residualZeta p = p - m.cost - m.zetaMap p := rfl
@[simp] lemma residualZeta_apply (p : Fin J → ℝ) (k : Fin J) :
    m.residualZeta p k = p k - m.cost k - m.zetaMap p k := rfl

/-- Leibniz dominance kernel $\psi_k(\theta, p) = |(Dw_k)(\theta, p)| \cdot
e^{u_k(\theta, p)} / (e^{\vartheta(\theta)} + e^{u_k(\theta, p)})$ on $p < \varsigma(\theta)$,
and `0` otherwise. -/
noncomputable def psiDom (k : Fin J) (θ : Θ) (p : ℝ) : ℝ :=
  @ite ℝ (ENNReal.ofReal p < m.ς θ) (Classical.propDecidable _)
    (|deriv (m.w k θ) p| * (m.expUtil k θ p / (Real.exp (m.ϑ θ) + m.expUtil k θ p))) 0

lemma psiDom_def (k : Fin J) (θ : Θ) (p : ℝ) :
    m.psiDom k θ p = @ite ℝ (ENNReal.ofReal p < m.ς θ) (Classical.propDecidable _)
      (|deriv (m.w k θ) p| * (m.expUtil k θ p / (Real.exp (m.ϑ θ) + m.expUtil k θ p))) 0 := rfl

lemma psiDom_of_lt {k : Fin J} {θ : Θ} {p : ℝ} (h : ENNReal.ofReal p < m.ς θ) :
    m.psiDom k θ p =
      |deriv (m.w k θ) p| * (m.expUtil k θ p / (Real.exp (m.ϑ θ) + m.expUtil k θ p)) := by
  simp only [psiDom_def, h, ↓reduceIte]

@[simp] lemma psiDom_of_le {k : Fin J} {θ : Θ} {p : ℝ} (h : m.ς θ ≤ ENNReal.ofReal p) :
    m.psiDom k θ p = 0 := by simp only [psiDom_def, not_lt.mpr h, ↓reduceIte]

lemma psiDom_nonneg (k : Fin J) (θ : Θ) (p : ℝ) : 0 ≤ m.psiDom k θ p := by
  by_cases h : ENNReal.ofReal p < m.ς θ
  · rw [m.psiDom_of_lt h]
    exact mul_nonneg (abs_nonneg _)
      (div_nonneg (m.expUtil_nonneg k θ p) (add_pos_of_pos_of_nonneg (Real.exp_pos _)
        (m.expUtil_nonneg k θ p)).le)
  · rw [m.psiDom_of_le (not_lt.mp h)]

/-- Conditional inclusive value $\iota^L(\theta, \vec{p}) = \log(e^{\vartheta(\theta)} +
\sum_k e^{u_k(\theta, p_k)})$. -/
noncomputable def inclusiveValueL (θ : Θ) (p : Fin J → ℝ) : ℝ := Real.log (m.denom θ p)
lemma inclusiveValueL_def (θ : Θ) (p : Fin J → ℝ) :
    m.inclusiveValueL θ p = Real.log (m.denom θ p) := rfl

/-- Aggregate inclusive value $\iota(\vec{p}) = \int \iota^L(\theta, \vec{p})\,d\mu(\theta)$. -/
noncomputable def inclusiveValue (p : Fin J → ℝ) : ℝ := ∫ θ, m.inclusiveValueL θ p ∂m.μ
lemma inclusiveValue_def (p : Fin J → ℝ) :
    m.inclusiveValue p = ∫ θ, m.inclusiveValueL θ p ∂m.μ := rfl

end MarkupMapsAndInclusiveValue

section PaperAssumptions

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Mixed-logit utility specification: active sets are measurable, conditional logit choice
probabilities are a.e. strongly measurable, and for all `j` and `μ`-a.e. `θ`, `w j θ` is `C^1`,
strictly decreasing on `(0, ς θ)`, and diverges to `-∞` as `p ↑ ς θ`. -/
def IsMixedLogitUtility : Prop :=
  (∀ r : ℝ, MeasurableSet (m.activeSet r)) ∧
  ∀ j : Fin J,
    (∀ p : Fin J → ℝ, MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.logitProb j θ p) m.μ) ∧
    ∀ᵐ θ ∂m.μ,
      ContDiffOn ℝ 1 (m.w j θ) {p | 0 < p ∧ ENNReal.ofReal p < m.ς θ} ∧
      StrictAntiOn (m.w j θ) {p | 0 < p ∧ ENNReal.ofReal p < m.ς θ} ∧
      (m.ς θ = ⊤ → Filter.Tendsto (m.w j θ) Filter.atTop Filter.atBot) ∧
      (m.ς θ ≠ ⊤ → Filter.Tendsto (m.w j θ) (𝓝[<] (m.ς θ).toReal) Filter.atBot)

lemma isMixedLogitUtility_def :
    m.IsMixedLogitUtility ↔ (∀ r : ℝ, MeasurableSet (m.activeSet r)) ∧ ∀ j : Fin J,
      (∀ p : Fin J → ℝ, MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.logitProb j θ p) m.μ) ∧
      ∀ᵐ θ ∂m.μ, ContDiffOn ℝ 1 (m.w j θ) {p | 0 < p ∧ ENNReal.ofReal p < m.ς θ} ∧
        StrictAntiOn (m.w j θ) {p | 0 < p ∧ ENNReal.ofReal p < m.ς θ} ∧
        (m.ς θ = ⊤ → Filter.Tendsto (m.w j θ) Filter.atTop Filter.atBot) ∧
        (m.ς θ ≠ ⊤ → Filter.Tendsto (m.w j θ) (𝓝[<] (m.ς θ).toReal) Filter.atBot) := Iff.rfl

lemma measurableSet_activeSet {m : MixedLogitModel Θ J F} (hm : m.IsMixedLogitUtility)
    (r : ℝ) : MeasurableSet (m.activeSet r) := hm.1 r
lemma aestronglyMeasurable_logitProb {m : MixedLogitModel Θ J F} (hm : m.IsMixedLogitUtility)
    (j : Fin J) (p : Fin J → ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.logitProb j θ p) m.μ := (hm.2 j).1 p
lemma integrable_logitProb_of_isMixedLogitUtility {m : MixedLogitModel Θ J F}
    (hm : m.IsMixedLogitUtility) (j : Fin J) (p : Fin J → ℝ) :
    MeasureTheory.Integrable (fun θ ↦ m.logitProb j θ p) m.μ :=
  m.integrable_logitProb (aestronglyMeasurable_logitProb hm j p)

lemma choiceProb_pos_of_mem_priceDomain {m : MixedLogitModel Θ J F}
    (hm : m.IsMixedLogitUtility) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (j : Fin J) :
    0 < m.choiceProb j p := by
  have hint := m.integrable_logitProb_of_isMixedLogitUtility hm j p
  have hpos_meas := m.activeSet_pos_measure_of_mem_priceDomain hp j
  have hnonneg : ∀ θ, 0 ≤ m.logitProb j θ p := fun θ ↦ m.logitProb_nonneg j θ p
  have hsplit : ∫ θ in m.activeSet (p j), m.logitProb j θ p ∂m.μ ≤ m.choiceProb j p := by
    rw [choiceProb_def]
    exact MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hnonneg)
  have hsetpos : 0 < ∫ θ in m.activeSet (p j), m.logitProb j θ p ∂m.μ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) hint.integrableOn]
    have hsub : m.activeSet (p j) ⊆ Function.support (fun θ ↦ m.logitProb j θ p) ∩
        m.activeSet (p j) := fun θ hθ ↦
      ⟨Function.mem_support.mpr (m.logitProb_pos_of_mem_activeSet hθ).ne', hθ⟩
    exact lt_of_lt_of_le hpos_meas (MeasureTheory.measure_mono hsub)
  exact lt_of_lt_of_le hsetpos hsplit

/-- Strict negativity of the price derivative `(Dw_j)(θ, p)` on `(0, ς θ)` for `μ`-a.e. `θ`. -/
def HasStrictlyNegUtilityDeriv : Prop :=
  ∀ j, ∀ᵐ θ ∂m.μ, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ς θ → deriv (m.w j θ) p < 0

lemma hasStrictlyNegUtilityDeriv_def : m.HasStrictlyNegUtilityDeriv ↔
    ∀ j, ∀ᵐ θ ∂m.μ, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ς θ → deriv (m.w j θ) p < 0 := Iff.rfl

/-- Bounded-profits hypothesis: superlogarithmic utility decay above a random threshold `pBar`
whose tail satisfies `sup {p * μ(pBar > p) : p ∈ (0, ς_*)} < ∞`. -/
def HasBoundedProfitsAssump : Prop :=
  ∀ j : Fin J, ∃ (r : Θ → ℝ) (pBar : Θ → ℝ),
    Measurable pBar ∧ (∀ θ, 1 < r θ) ∧ (∀ θ, 0 ≤ pBar θ) ∧
    (∃ C : ℝ, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
      p * (m.μ {θ | p < pBar θ}).toReal ≤ C) ∧
    ∀ᵐ θ ∂m.μ, ∀ p : ℝ, pBar θ ≤ p → 0 < p → ENNReal.ofReal p < m.ς θ →
      m.w j θ p + m.v j θ ≤ -(r θ) * Real.log p + m.ϑ θ

lemma hasBoundedProfitsAssump_def :
    m.HasBoundedProfitsAssump ↔ ∀ j : Fin J, ∃ (r : Θ → ℝ) (pBar : Θ → ℝ),
      Measurable pBar ∧ (∀ θ, 1 < r θ) ∧ (∀ θ, 0 ≤ pBar θ) ∧
      (∃ C : ℝ, ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
        p * (m.μ {θ | p < pBar θ}).toReal ≤ C) ∧
      ∀ᵐ θ ∂m.μ, ∀ p : ℝ, pBar θ ≤ p → 0 < p → ENNReal.ofReal p < m.ς θ →
        m.w j θ p + m.v j θ ≤ -(r θ) * Real.log p + m.ϑ θ := Iff.rfl

/-- Vanishing-profits tail condition strengthening boundedness of `p * μ(pBar > p)` to
`p * μ(pBar > p) → 0` as `p ↑ ς_*`. -/
def HasVanishingProfitsTail : Prop :=
  ∀ j : Fin J, ∃ (r : Θ → ℝ) (pBar : Θ → ℝ),
    Measurable pBar ∧ (∀ θ, 1 < r θ) ∧ (∀ θ, 0 ≤ pBar θ) ∧
    (m.ςStar = ⊤ → Filter.Tendsto (fun p : ℝ ↦ p * (m.μ {θ | p < pBar θ}).toReal)
      Filter.atTop (nhds 0)) ∧
    (m.ςStar ≠ ⊤ → Filter.Tendsto (fun p : ℝ ↦ p * (m.μ {θ | p < pBar θ}).toReal)
      (𝓝[<] m.ςStar.toReal) (nhds 0)) ∧
    ∀ᵐ θ ∂m.μ, ∀ p : ℝ, pBar θ ≤ p → 0 < p → ENNReal.ofReal p < m.ς θ →
      m.w j θ p + m.v j θ ≤ -(r θ) * Real.log p + m.ϑ θ

lemma hasVanishingProfitsTail_def :
    m.HasVanishingProfitsTail ↔ ∀ j : Fin J, ∃ (r : Θ → ℝ) (pBar : Θ → ℝ),
      Measurable pBar ∧ (∀ θ, 1 < r θ) ∧ (∀ θ, 0 ≤ pBar θ) ∧
      (m.ςStar = ⊤ → Filter.Tendsto (fun p : ℝ ↦ p * (m.μ {θ | p < pBar θ}).toReal)
        Filter.atTop (nhds 0)) ∧
      (m.ςStar ≠ ⊤ → Filter.Tendsto (fun p : ℝ ↦ p * (m.μ {θ | p < pBar θ}).toReal)
        (𝓝[<] m.ςStar.toReal) (nhds 0)) ∧
      ∀ᵐ θ ∂m.μ, ∀ p : ℝ, pBar θ ≤ p → 0 < p → ENNReal.ofReal p < m.ς θ →
        m.w j θ p + m.v j θ ≤ -(r θ) * Real.log p + m.ϑ θ := Iff.rfl

lemma HasVanishingProfitsTail.hasBoundedProfitsAssump {m : MixedLogitModel Θ J F}
    (h : m.HasVanishingProfitsTail) : m.HasBoundedProfitsAssump := by
  intro j
  obtain ⟨r, pBar, hm, hr, hpBar, htop, _, hbound⟩ := h j
  refine ⟨r, pBar, hm, hr, hpBar, ?_, hbound⟩
  by_cases hς : m.ςStar = ⊤
  · obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (htop hς) 1 zero_lt_one
    refine ⟨max 1 (max R 0), fun p hp _ ↦ ?_⟩
    by_cases hpR : R ≤ p
    · have hdist := hR p hpR; rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans (hdist.le.trans (le_max_left _ _))
    · have hle : (m.μ {θ | p < pBar θ}).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (MeasureTheory.prob_le_one (μ := m.μ))
      exact (mul_le_mul_of_nonneg_left hle hp.le).trans
        (by nlinarith [le_max_right 1 (max R 0), le_max_left R (0 : ℝ)])
  · refine ⟨m.ςStar.toReal, fun p hp hpς ↦ ?_⟩
    have hlt : p < m.ςStar.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos m.ςStar_pos.ne' hς),
        ENNReal.ofReal_toReal hς]; exact hpς
    have hle : (m.μ {θ | p < pBar θ}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (MeasureTheory.prob_le_one (μ := m.μ))
    exact (mul_le_mul_of_nonneg_left hle hp.le).trans (by linarith)

/-- Leibniz rule condition: for every product `k`, `psiDom k θ` is continuous on `(0, ς_*)` for
`μ`-a.e. `θ` and locally uniformly dominated by an integrable function around each
`p ∈ (0, ς_*)`. -/
def HasLeibnizRuleCondition : Prop :=
  ∀ k : Fin J,
    (∀ᵐ θ ∂m.μ, ContinuousOn (m.psiDom k θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) ∧
    ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
      ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
        ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - p| < δ →
          m.psiDom k θ q ≤ φ θ

lemma hasLeibnizRuleCondition_def :
    m.HasLeibnizRuleCondition ↔ ∀ k : Fin J,
      (∀ᵐ θ ∂m.μ, ContinuousOn (m.psiDom k θ) {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar}) ∧
      ∀ p : ℝ, 0 < p → ENNReal.ofReal p < m.ςStar →
        ∃ (φ : Θ → ℝ) (δ : ℝ), 0 < δ ∧ MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
          ∀ᵐ θ ∂m.μ, ∀ q : ℝ, 0 < q → ENNReal.ofReal q < m.ςStar → |q - p| < δ →
            m.psiDom k θ q ≤ φ θ := Iff.rfl

/-- Uniform bound `‖Λ(p)⁻¹ P(p)‖_∞ ≤ M` on `priceDomain` (`LPBound`). -/
def HasLPBound (M : ℝ) : Prop :=
  0 < M ∧ ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M

lemma hasLPBound_def (M : ℝ) :
    m.HasLPBound M ↔
      0 < M ∧ ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M := Iff.rfl

/-- Uniform strict row-sum contraction `∑_j |Ω~_{k,j}(p)| ≤ 1 - ε` on `priceDomain` (`LGBound`). -/
def HasUniformOmegaBound (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∀ p ∈ m.priceDomain, ∀ k : Fin J, ∑ j : Fin J, |m.omegaMat p k j| ≤ 1 - ε

lemma hasUniformOmegaBound_def (ε : ℝ) :
    m.HasUniformOmegaBound ε ↔
      0 < ε ∧ ε < 1 ∧
        ∀ p ∈ m.priceDomain, ∀ k : Fin J, ∑ j : Fin J, |m.omegaMat p k j| ≤ 1 - ε := Iff.rfl

/-- Uniform bounds on `Λ⁻¹ P` and `‖Ω~‖_∞` on `priceDomain` (`BoundedAssumption`). -/
def HasBoundedEtaAssump (M ε : ℝ) : Prop :=
  0 < M ∧ 0 < ε ∧ ε < 1 ∧
  (∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M) ∧
  (∀ p ∈ m.priceDomain, ∀ k : Fin J, ∑ j : Fin J, |m.omegaMat p k j| ≤ 1 - ε)

lemma hasBoundedEtaAssump_def (M ε : ℝ) :
    m.HasBoundedEtaAssump M ε ↔ 0 < M ∧ 0 < ε ∧ ε < 1 ∧
      (∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M) ∧
      (∀ p ∈ m.priceDomain, ∀ k : Fin J, ∑ j : Fin J, |m.omegaMat p k j| ≤ 1 - ε) := Iff.rfl

lemma HasBoundedEtaAssump.hasLPBound {m : MixedLogitModel Θ J F} {M ε : ℝ}
    (hη : m.HasBoundedEtaAssump M ε) : m.HasLPBound M :=
  ⟨hη.1, hη.2.2.2.1⟩

lemma HasBoundedEtaAssump.hasUniformOmegaBound {m : MixedLogitModel Θ J F} {M ε : ℝ}
    (hη : m.HasBoundedEtaAssump M ε) : m.HasUniformOmegaBound ε :=
  ⟨hη.2.1, hη.2.2.1, hη.2.2.2.2⟩

/-- Uniform bound on `Ω~(p)(p - c)` over `priceDomain`. -/
def HasBoundedOmegaProducts (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ p ∈ m.priceDomain, ‖m.omegaMat p *ᵥ (p - m.cost)‖ ≤ L

lemma hasBoundedOmegaProducts_def (L : ℝ) :
    m.HasBoundedOmegaProducts L ↔
      0 ≤ L ∧ ∀ p ∈ m.priceDomain, ‖m.omegaMat p *ᵥ (p - m.cost)‖ ≤ L := Iff.rfl

/-- Vanishing-`λ` assumption (`LVA`): `q * ψ_k(θ, q) → 0` as `q ↑ ς θ` a.e. and
`q * ∫ ψ_k(θ, q) dμ(θ)` is bounded near `ς_*`. -/
def HasVanishingLambdaAssump : Prop :=
  ∀ k : Fin J,
    (∀ᵐ θ ∂m.μ,
      (m.ς θ = ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) Filter.atTop (nhds 0)) ∧
      (m.ς θ ≠ ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) (𝓝[<] (m.ς θ).toReal) (nhds 0))) ∧
    ∃ (M pBar : ℝ), 0 ≤ M ∧ 0 ≤ pBar ∧ ENNReal.ofReal pBar < m.ςStar ∧
      ∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar →
        MeasureTheory.Integrable (fun θ ↦ m.psiDom k θ q) m.μ ∧
        q * ∫ θ, m.psiDom k θ q ∂m.μ ≤ M

lemma hasVanishingLambdaAssump_def :
    m.HasVanishingLambdaAssump ↔ ∀ k : Fin J,
      (∀ᵐ θ ∂m.μ,
        (m.ς θ = ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) Filter.atTop (nhds 0)) ∧
        (m.ς θ ≠ ⊤ →
          Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) (𝓝[<] (m.ς θ).toReal) (nhds 0))) ∧
      ∃ (M pBar : ℝ), 0 ≤ M ∧ 0 ≤ pBar ∧ ENNReal.ofReal pBar < m.ςStar ∧
        ∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar →
          MeasureTheory.Integrable (fun θ ↦ m.psiDom k θ q) m.μ ∧
          q * ∫ θ, m.psiDom k θ q ∂m.μ ≤ M := Iff.rfl

/-- Dominated vanishing-`λ` condition supplying a uniform integrable dominating function `φ` for
`q * ψ_k(θ, q)` near `ς_*`. -/
def HasDominatedVanishingLambda : Prop :=
  ∀ k : Fin J,
    (∀ᵐ θ ∂m.μ,
      (m.ς θ = ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) Filter.atTop (nhds 0)) ∧
      (m.ς θ ≠ ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) (𝓝[<] (m.ς θ).toReal) (nhds 0))) ∧
    ∃ (φ : Θ → ℝ) (pBar : ℝ), 0 ≤ pBar ∧ ENNReal.ofReal pBar < m.ςStar ∧
      MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
      (∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar →
        MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.psiDom k θ q) m.μ) ∧
      ∀ᵐ θ ∂m.μ, ∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar → q * m.psiDom k θ q ≤ φ θ

lemma hasDominatedVanishingLambda_def :
    m.HasDominatedVanishingLambda ↔ ∀ k : Fin J,
      (∀ᵐ θ ∂m.μ,
        (m.ς θ = ⊤ → Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) Filter.atTop (nhds 0)) ∧
        (m.ς θ ≠ ⊤ →
          Filter.Tendsto (fun q ↦ q * m.psiDom k θ q) (𝓝[<] (m.ς θ).toReal) (nhds 0))) ∧
      ∃ (φ : Θ → ℝ) (pBar : ℝ), 0 ≤ pBar ∧ ENNReal.ofReal pBar < m.ςStar ∧
        MeasureTheory.Integrable φ m.μ ∧ (∀ θ, 0 ≤ φ θ) ∧
        (∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar →
          MeasureTheory.AEStronglyMeasurable (fun θ ↦ m.psiDom k θ q) m.μ) ∧
        ∀ᵐ θ ∂m.μ, ∀ q : ℝ, pBar < q → ENNReal.ofReal q < m.ςStar →
          q * m.psiDom k θ q ≤ φ θ := Iff.rfl

lemma HasDominatedVanishingLambda.hasVanishingLambdaAssump {m : MixedLogitModel Θ J F}
    (h : m.HasDominatedVanishingLambda) : m.HasVanishingLambdaAssump := by
  intro k
  obtain ⟨htend, φ, pBar, hpBar, hpBarς, hφ_int, hφ_nonneg, hmeas, hdom⟩ := h k
  refine ⟨htend, ∫ θ, φ θ ∂m.μ, pBar, MeasureTheory.integral_nonneg hφ_nonneg, hpBar, hpBarς, ?_⟩
  intro q hq hqς
  have hq_pos : 0 < q := lt_of_le_of_lt hpBar hq
  have hpsi_int : MeasureTheory.Integrable (fun θ ↦ m.psiDom k θ q) m.μ := by
    have hq_le : ∀ᵐ θ ∂m.μ, ‖m.psiDom k θ q‖ ≤ q⁻¹ * φ θ := by
      refine hdom.mono fun θ hθ ↦ ?_
      rw [Real.norm_of_nonneg (m.psiDom_nonneg k θ q), inv_mul_eq_div, le_div_iff₀ hq_pos, mul_comm]
      exact hθ q hq hqς
    exact (hφ_int.const_mul q⁻¹).mono' (hmeas q hq hqς) hq_le
  refine ⟨hpsi_int, ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono_ae (hpsi_int.const_mul q) hφ_int
    (hdom.mono fun θ hθ ↦ hθ q hq hqς)

/-- Weak `Λ⁻¹ P` asymptotic bound (`BoundedAssumption2`): `ς_* = ∞` and
`‖Λ(p)⁻¹ P(p)‖_∞ ≤ (δ + ε) * ‖p‖_∞` for all large `‖p‖_∞` with `δ ∈ [0, 1)`. -/
def HasWeakLPBound (δ : ℝ) : Prop :=
  m.ςStar = ⊤ ∧ 0 ≤ δ ∧ δ < 1 ∧
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ p ∈ m.priceDomain, R ≤ ‖p‖ → ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ (δ + ε) * ‖p‖

lemma hasWeakLPBound_def (δ : ℝ) :
    m.HasWeakLPBound δ ↔ m.ςStar = ⊤ ∧ 0 ≤ δ ∧ δ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ p ∈ m.priceDomain, R ≤ ‖p‖ →
          ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ (δ + ε) * ‖p‖ := Iff.rfl

/-- Componentwise weak `Λ⁻¹ P` asymptotic bound: for each `k` and `ε > 0`,
`P_k(p) / |λ_k(p)| ≤ (δ + ε) * p_k` once `p_k` is sufficiently large, uniformly in competitor
prices `p_{-k}`. -/
def HasComponentwiseWeakLPBound (δ : ℝ) : Prop :=
  m.ςStar = ⊤ ∧ 0 ≤ δ ∧ δ < 1 ∧
  ∀ k : Fin J, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ p ∈ m.priceDomain, R ≤ p k → m.choiceProb k p / |m.lambdaDiag p k| ≤ (δ + ε) * p k

lemma hasComponentwiseWeakLPBound_def (δ : ℝ) :
    m.HasComponentwiseWeakLPBound δ ↔ m.ςStar = ⊤ ∧ 0 ≤ δ ∧ δ < 1 ∧
      ∀ k : Fin J, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ p ∈ m.priceDomain, R ≤ p k →
          m.choiceProb k p / |m.lambdaDiag p k| ≤ (δ + ε) * p k := Iff.rfl

/-- Uniform boundedness of `Λ(p)⁻¹ P(p)` on `priceDomain` with `ς_* = ∞` implies
`HasWeakLPBound 0`. -/
theorem hasWeakLPBound_of_lpBound {m : MixedLogitModel Θ J F} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M)
    (hς : m.ςStar = ⊤) : m.HasWeakLPBound 0 := by
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨hς, le_rfl, zero_lt_one, fun ε hε ↦ ⟨(M + 1) / ε, div_pos hM1 hε, fun p hp hRp ↦ ?_⟩⟩
  calc ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M := hbound p hp
    _ ≤ M + 1 := le_add_of_nonneg_right zero_le_one
    _ = ε * ((M + 1) / ε) := by field_simp [hε.ne']
    _ ≤ (0 + ε) * ‖p‖ := by rw [zero_add]; exact mul_le_mul_of_nonneg_left hRp hε.le

/-- Componentwise weak `Λ⁻¹ P` bound from uniform boundedness of `Λ(p)⁻¹ P(p)` on `priceDomain`
with `ς_* = ∞`. -/
theorem hasComponentwiseWeakLPBound_of_lpBound {m : MixedLogitModel Θ J F} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ m.priceDomain, ‖(m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p‖ ≤ M)
    (hς : m.ςStar = ⊤) (hlam : ∀ p ∈ m.priceDomain, ∀ k : Fin J, m.lambdaDiag p k ≠ 0) :
    m.HasComponentwiseWeakLPBound 0 := by
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨hς, le_rfl, zero_lt_one,
    fun k ε hε ↦ ⟨(M + 1) / ε, div_pos hM1 hε, fun p hp hRp ↦ ?_⟩⟩
  have hcomp : |((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p) k| ≤ M :=
    (norm_le_pi_norm ((m.lambdaMat p)⁻¹ *ᵥ m.choiceProbVec p) k).trans (hbound p hp)
  rw [m.inv_lambdaMat_eq_diagonal (hlam p hp), Matrix.mulVec_diagonal, choiceProbVec_apply,
    abs_mul, abs_inv, inv_mul_eq_div, abs_of_nonneg (m.choiceProb_nonneg k p)] at hcomp
  calc m.choiceProb k p / |m.lambdaDiag p k| ≤ M := hcomp
    _ ≤ M + 1 := le_add_of_nonneg_right zero_le_one
    _ = ε * ((M + 1) / ε) := by field_simp [hε.ne']
    _ ≤ (0 + ε) * p k := by rw [zero_add]; exact mul_le_mul_of_nonneg_left hRp hε.le

lemma HasLPBound.hasWeakLPBound {m : MixedLogitModel Θ J F} {M : ℝ}
    (hLP : m.HasLPBound M) (hς : m.ςStar = ⊤) : m.HasWeakLPBound 0 :=
  m.hasWeakLPBound_of_lpBound hLP.1.le hLP.2 hς

lemma HasLPBound.hasComponentwiseWeakLPBound {m : MixedLogitModel Θ J F} {M : ℝ}
    (hLP : m.HasLPBound M) (hς : m.ςStar = ⊤)
    (hlam : ∀ p ∈ m.priceDomain, ∀ k : Fin J, m.lambdaDiag p k ≠ 0) :
    m.HasComponentwiseWeakLPBound 0 :=
  m.hasComponentwiseWeakLPBound_of_lpBound hLP.1.le hLP.2 hς hlam

lemma HasBoundedEtaAssump.hasWeakLPBound {m : MixedLogitModel Θ J F} {M ε₀ : ℝ}
    (hη : m.HasBoundedEtaAssump M ε₀) (hς : m.ςStar = ⊤) : m.HasWeakLPBound 0 :=
  hη.hasLPBound.hasWeakLPBound hς

lemma HasBoundedEtaAssump.hasComponentwiseWeakLPBound {m : MixedLogitModel Θ J F} {M ε₀ : ℝ}
    (hη : m.HasBoundedEtaAssump M ε₀) (hς : m.ςStar = ⊤)
    (hlam : ∀ p ∈ m.priceDomain, ∀ k : Fin J, m.lambdaDiag p k ≠ 0) :
    m.HasComponentwiseWeakLPBound 0 :=
  hη.hasLPBound.hasComponentwiseWeakLPBound hς hlam

end PaperAssumptions

end MixedLogitModel

end Papers.arxiv_1012_5836
