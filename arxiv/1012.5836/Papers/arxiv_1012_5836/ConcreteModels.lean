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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1012_5836.Model
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Concrete Mixed-Logit Models and Literature Demand Specifications

Concrete constructors, benchmark instances, and Section 1.1 literature specifications from Morrow
and Skerlos (`arXiv:1012.5836v1`, `framework.tex`, Section 1.1, lines 209–263):
1. `simpleLogitModel`: single-type deterministic logit model (`Θ = Unit`).
2. `finiteSampleMeasure` and `finiteSampleModel`: uniform $S$-sample simulation model
   (`EX:Simulation`).
3. `twoFirmLinearLogit`: verified 2-product, 2-firm linear logit witness satisfying all standing
   assumptions simultaneously.
4. `bm80Measure`, `bm80ChoiceProb`, `bm80ApproxModel`: Boyd–Mellman (1980) lognormal
   random-coefficient specification with no outside good (`\vartheta = -\infty`, `EX:BM80Example`),
   realized as the `\vartheta_0 \to -\infty` limit of `bm80ApproxModel`.
5. `blpMeasure`, `blpModel`: Berry–Levinsohn–Pakes (1995) income-constrained log-utility model
   (`EX:BLPExample`), satisfying `IsMixedLogitUtility`, `HasStrictlyNegUtilityDeriv`, and
   `ςStar = ⊤` when income has positive variance.
6. `nevoMeasure`, `nevoModel`: Nevo (2000b) demographic-interactive linear model (`EX:NevoExample`),
   with explicit sign characterization of the price coefficient illustrating why random normal
   price coefficients violate `HasStrictlyNegUtilityDeriv` with positive probability.

## Main declarations
- `Papers.arxiv_1012_5836.simpleLogitModel` and `simpleLogitModel_*` API lemmas.
- `Papers.arxiv_1012_5836.finiteSampleMeasure`, `finiteSampleModel`, and `finiteSampleModel_*`
  API lemmas (`EX:Simulation`).
- `Papers.arxiv_1012_5836.twoFirmLinearLogit` and `twoFirmLinearLogit_satisfies_assumptions`.
- `Papers.arxiv_1012_5836.bm80Measure`, `bm80LogitProb`, `bm80ChoiceProb`, `bm80ApproxModel`,
  `tendsto_bm80ApproxModel_choiceProb_atBot` (`EX:BM80Example`).
- `Papers.arxiv_1012_5836.blpMeasure`, `blpModel`, `blpModel_ςStar_eq_top`,
  `blpModel_isMixedLogitUtility`, `blpModel_hasStrictlyNegUtilityDeriv` (`EX:BLPExample`).
- `Papers.arxiv_1012_5836.nevoMeasure`, `nevoModel`, `nevoModel_deriv_w`,
  `nevoModel_not_hasStrictlyNegUtilityDeriv` (`EX:NevoExample`).

## Source correspondence
- `framework.tex`, Section 1.1 (lines 209–263): `EX:BM80Example`,
  `EX:BLPExample`, `EX:NevoExample`, and `EX:Simulation`.

## Formalization Notes
- `framework.tex` (line 243, `EX:NevoExample`): the text writes that
  individuals prefer higher prices when $\alpha + \boldsymbol{\pi}_p^\top \vec{d} +
  \boldsymbol{\sigma}_p^\top \boldsymbol{\nu} > 0$, whereas the displayed utility $u = (\alpha +
  \boldsymbol{\pi}_p^\top \vec{d} + \boldsymbol{\sigma}_p^\top \boldsymbol{\nu})(\phi - p) +
  \dots$ (line 237) has price derivative $-(\alpha + \boldsymbol{\pi}_p^\top \vec{d} +
  \boldsymbol{\sigma}_p^\top \boldsymbol{\nu})$, which is positive when $\alpha +
  \boldsymbol{\pi}_p^\top \vec{d} + \boldsymbol{\sigma}_p^\top \boldsymbol{\nu} < 0$. Whenever
  $\boldsymbol{\sigma}_p \neq 0$, both signs occur with positive Gaussian probability.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section SimpleLogit

/-- Simple logit model over `Θ = Unit` with Dirac measure, deterministic utilities `w`, `v`,
outside-good value `ϑ`, and common reservation price `ς > 0`. -/
noncomputable def simpleLogitModel {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (w : Fin J → ℝ → ℝ) (v : Fin J → ℝ) (ϑ : ℝ)
    (ς : ℝ≥0∞) (hς : 0 < ς) : MixedLogitModel Unit J F where
  μ := MeasureTheory.Measure.dirac ()
  isProbabilityMeasure := inferInstance
  firm := firm
  cost := cost
  cost_nonneg := hcost
  w := fun j _ p ↦ w j p
  v := fun j _ ↦ v j
  ϑ := fun _ ↦ ϑ
  ς := fun _ ↦ ς
  ς_pos := Filter.Eventually.of_forall fun _ ↦ hς

section SimpleLogitAPI

variable {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
  (w : Fin J → ℝ → ℝ) (v : Fin J → ℝ) (ϑ : ℝ) (ς : ℝ≥0∞) (hς : 0 < ς)

@[simp] lemma simpleLogitModel_μ :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).μ = MeasureTheory.Measure.dirac () := rfl
@[simp] lemma simpleLogitModel_firm :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).firm = firm := rfl
@[simp] lemma simpleLogitModel_cost :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).cost = cost := rfl
@[simp] lemma simpleLogitModel_w (j : Fin J) (θ : Unit) (p : ℝ) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).w j θ p = w j p := rfl
@[simp] lemma simpleLogitModel_v (j : Fin J) (θ : Unit) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).v j θ = v j := rfl
@[simp] lemma simpleLogitModel_ϑ (θ : Unit) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).ϑ θ = ϑ := rfl
@[simp] lemma simpleLogitModel_ς (θ : Unit) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).ς θ = ς := rfl
@[simp] lemma simpleLogitModel_ςStar :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).ςStar = ς := by
  simp [MixedLogitModel.ςStar_def]
@[simp] lemma simpleLogitModel_choiceProb (j : Fin J) (p : Fin J → ℝ) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).choiceProb j p =
      (simpleLogitModel firm cost hcost w v ϑ ς hς).logitProb j () p := by
  rw [MixedLogitModel.choiceProb_def, simpleLogitModel_μ, MeasureTheory.integral_dirac]

lemma simpleLogitModel_lambdaDiag_of_mem {p : Fin J → ℝ}
    (hp : p ∈ (simpleLogitModel firm cost hcost w v ϑ ς hς).priceDomain) (j : Fin J) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).lambdaDiag p j =
      deriv (w j) (p j) * (simpleLogitModel firm cost hcost w v ϑ ς hς).logitProb j () p := by
  have hmem : () ∈ (simpleLogitModel firm cost hcost w v ϑ ς hς).activeSet (p j) := by
    simpa [MixedLogitModel.activeSet_def] using (hp j).2
  rw [MixedLogitModel.lambdaDiag_apply, simpleLogitModel_μ,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [MeasureTheory.integral_dirac]; rfl
  · intro θ hθ; cases θ; exact absurd hmem hθ

lemma simpleLogitModel_gammaMat_of_mem {p : Fin J → ℝ}
    (hp : p ∈ (simpleLogitModel firm cost hcost w v ϑ ς hς).priceDomain) (j k : Fin J) :
    (simpleLogitModel firm cost hcost w v ϑ ς hς).gammaMat p j k =
      (simpleLogitModel firm cost hcost w v ϑ ς hς).logitProb j () p *
        (simpleLogitModel firm cost hcost w v ϑ ς hς).logitProb k () p * deriv (w k) (p k) := by
  have hmem : () ∈
      (simpleLogitModel firm cost hcost w v ϑ ς hς).activeSet (p j) ∩
        (simpleLogitModel firm cost hcost w v ϑ ς hς).activeSet (p k) := by
    refine ⟨?_, ?_⟩ <;> simpa [MixedLogitModel.activeSet_def] using (hp _).2
  rw [MixedLogitModel.gammaMat_apply, simpleLogitModel_μ,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [MeasureTheory.integral_dirac]; rfl
  · intro θ hθ; cases θ; exact absurd hmem hθ

end SimpleLogitAPI

end SimpleLogit

section FiniteSample

/-- Uniform empirical probability measure on `Fin S`. -/
noncomputable def finiteSampleMeasure (S : ℕ) : MeasureTheory.Measure (Fin S) :=
  ProbabilityTheory.uniformOn Set.univ

lemma finiteSampleMeasure_def (S : ℕ) :
    finiteSampleMeasure S = ProbabilityTheory.uniformOn Set.univ := rfl

instance instIsProbabilityMeasure_finiteSampleMeasure (S : ℕ) [NeZero S] :
    MeasureTheory.IsProbabilityMeasure (finiteSampleMeasure S) := by
  rw [finiteSampleMeasure_def]; infer_instance

lemma integral_finiteSampleMeasure {S : ℕ} (f : Fin S → ℝ) :
    ∫ s, f s ∂(finiteSampleMeasure S) = (S : ℝ)⁻¹ * ∑ s : Fin S, f s := by
  rw [finiteSampleMeasure_def, ProbabilityTheory.uniformOn, ProbabilityTheory.cond,
    MeasureTheory.Measure.restrict_univ, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_count]
  simp [MeasureTheory.Measure.count_apply_finite _ Set.finite_univ, ENNReal.toReal_inv]

/-- Finite-sample mixed-logit model (`EX:Simulation`) on `S` equiprobable draws in `Fin S`. -/
noncomputable def finiteSampleModel {S : ℕ} [NeZero S] {J F : ℕ} (firm : Fin J → Fin F)
    (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j) (w : Fin J → Fin S → ℝ → ℝ)
    (v : Fin J → Fin S → ℝ) (ϑ : Fin S → ℝ) (ς : Fin S → ℝ≥0∞)
    (hς : ∀ s, 0 < ς s) : MixedLogitModel (Fin S) J F where
  μ := finiteSampleMeasure S
  isProbabilityMeasure := inferInstance
  firm := firm
  cost := cost
  cost_nonneg := hcost
  w := w
  v := v
  ϑ := ϑ
  ς := ς
  ς_pos := Filter.Eventually.of_forall hς

section FiniteSampleAPI

variable {S : ℕ} [NeZero S] {J F : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
  (hcost : ∀ j, 0 ≤ cost j) (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ)
  (ϑ : Fin S → ℝ) (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s)

@[simp] lemma finiteSampleModel_μ :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).μ = finiteSampleMeasure S := rfl
@[simp] lemma finiteSampleModel_firm :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).firm = firm := rfl
@[simp] lemma finiteSampleModel_cost :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).cost = cost := rfl
@[simp] lemma finiteSampleModel_w :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).w = w := rfl
@[simp] lemma finiteSampleModel_v :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).v = v := rfl
@[simp] lemma finiteSampleModel_ϑ :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ϑ = ϑ := rfl
@[simp] lemma finiteSampleModel_ς :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ς = ς := rfl

@[simp] lemma finiteSampleModel_ςStar :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ςStar = ⨆ s : Fin S, ς s := by
  rw [MixedLogitModel.ςStar_def, finiteSampleModel_μ, finiteSampleMeasure_def, finiteSampleModel_ς]
  exact essSup_uniformOn_eq_ciSup (OrderTop.bddAbove _)

lemma finiteSampleModel_choiceProb (j : Fin J) (p : Fin J → ℝ) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).choiceProb j p =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb j s p := by
  rw [MixedLogitModel.choiceProb_def, finiteSampleModel_μ, integral_finiteSampleMeasure]

lemma finiteSampleModel_lambdaDiag (p : Fin J → ℝ) (j : Fin J) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).lambdaDiag p j =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        if ENNReal.ofReal (p j) < ς s then
          deriv (w j s) (p j) * (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb j s p
        else 0 := by
  classical
  rw [MixedLogitModel.lambdaDiag_apply, finiteSampleModel_μ,
    ← MeasureTheory.integral_indicator (MeasurableSet.of_discrete), integral_finiteSampleMeasure]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Set.indicator_apply, MixedLogitModel.mem_activeSet_iff]
  by_cases h : ENNReal.ofReal (p j) < ς s <;> simp [h]

lemma finiteSampleModel_gammaMat (p : Fin J → ℝ) (j k : Fin J) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).gammaMat p j k =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        if ENNReal.ofReal (p j) < ς s ∧ ENNReal.ofReal (p k) < ς s then
          (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb j s p *
            (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb k s p *
            deriv (w k s) (p k)
        else 0 := by
  classical
  rw [MixedLogitModel.gammaMat_apply, finiteSampleModel_μ,
    ← MeasureTheory.integral_indicator (MeasurableSet.of_discrete), integral_finiteSampleMeasure]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Set.indicator_apply]
  by_cases h : ENNReal.ofReal (p j) < ς s ∧ ENNReal.ofReal (p k) < ς s <;> simp [h]

end FiniteSampleAPI

end FiniteSample

section TwoFirmWitness

/-- Nontrivial 2-product, 2-firm simple linear Logit model with positive unit costs `1`,
linear price utility `w(p) = -p`, zero non-price utility, outside good `ϑ = 0`, and infinite
reservation price `ς = ⊤`. -/
noncomputable def twoFirmLinearLogit : MixedLogitModel Unit 2 2 :=
  simpleLogitModel id (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ p ↦ -p) (fun _ ↦ 0) 0 ⊤
    bot_lt_top

lemma twoFirmLinearLogit_def :
    twoFirmLinearLogit =
      simpleLogitModel id (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ p ↦ -p) (fun _ ↦ 0) 0 ⊤
        bot_lt_top := rfl

@[simp] lemma twoFirmLinearLogit_ςStar : twoFirmLinearLogit.ςStar = ⊤ := by
  rw [twoFirmLinearLogit_def, simpleLogitModel_ςStar]

lemma twoFirmLinearLogit_mem_priceDomain_iff {p : Fin 2 → ℝ} :
    p ∈ twoFirmLinearLogit.priceDomain ↔ ∀ j : Fin 2, 0 < p j := by
  simp [MixedLogitModel.mem_priceDomain_iff, ENNReal.ofReal_lt_top]

private lemma twoFirmLinearLogit_deriv_neg (j : Fin 2) (θ : Unit) (p : ℝ) :
    deriv (twoFirmLinearLogit.w j θ) p = -1 := by
  change deriv (fun x : ℝ ↦ -x) p = -1; exact (hasDerivAt_neg p).deriv

private lemma twoFirmLinearLogit_expUtil (k : Fin 2) (θ : Unit) (q : ℝ) :
    twoFirmLinearLogit.expUtil k θ q = Real.exp (-q) := by
  rw [twoFirmLinearLogit.expUtil_of_lt ENNReal.ofReal_lt_top]; simp [twoFirmLinearLogit_def]

private lemma twoFirmLinearLogit_psiDom (k : Fin 2) (θ : Unit) (q : ℝ) :
    twoFirmLinearLogit.psiDom k θ q = Real.exp (-q) / (1 + Real.exp (-q)) := by
  rw [twoFirmLinearLogit.psiDom_of_lt ENNReal.ofReal_lt_top, twoFirmLinearLogit_deriv_neg,
    abs_neg, abs_one, one_mul, twoFirmLinearLogit_expUtil]
  simp [twoFirmLinearLogit_def]

private lemma twoFirmLinearLogit_lambdaDiag {p : Fin 2 → ℝ}
    (hp : p ∈ twoFirmLinearLogit.priceDomain) (j : Fin 2) :
    twoFirmLinearLogit.lambdaDiag p j = -twoFirmLinearLogit.logitProb j () p := by
  have h := simpleLogitModel_lambdaDiag_of_mem id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ x ↦ -x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp j
  rw [twoFirmLinearLogit_def, h, (hasDerivAt_neg (p j)).deriv, neg_one_mul]

private lemma twoFirmLinearLogit_logitProb_ne_zero (j : Fin 2) (p : Fin 2 → ℝ) :
    twoFirmLinearLogit.logitProb j () p ≠ 0 := by
  have hmem : () ∈ twoFirmLinearLogit.activeSet (p j) := by
    simp [twoFirmLinearLogit_def, ENNReal.ofReal_lt_top]
  exact (twoFirmLinearLogit.logitProb_pos_of_mem_activeSet hmem).ne'

private lemma twoFirmLinearLogit_lambdaDiag_ne_zero {p : Fin 2 → ℝ}
    (hp : p ∈ twoFirmLinearLogit.priceDomain) (j : Fin 2) :
    twoFirmLinearLogit.lambdaDiag p j ≠ 0 := by
  rw [twoFirmLinearLogit_lambdaDiag hp j]
  exact neg_ne_zero.mpr (twoFirmLinearLogit_logitProb_ne_zero j p)

private lemma twoFirmLinearLogit_omegaMat_diag {p : Fin 2 → ℝ}
    (hp : p ∈ twoFirmLinearLogit.priceDomain) (k : Fin 2) :
    twoFirmLinearLogit.omegaMat p k k = twoFirmLinearLogit.logitProb k () p := by
  have hlam := twoFirmLinearLogit_lambdaDiag_ne_zero hp
  have hgam := simpleLogitModel_gammaMat_of_mem id (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ x ↦ -x) (fun _ ↦ 0) 0 ⊤ bot_lt_top hp k k
  rw [twoFirmLinearLogit.omegaMat_apply_of_inv hlam k k]
  simp only [↓reduceIte]
  rw [twoFirmLinearLogit_def, hgam, ← twoFirmLinearLogit_def, twoFirmLinearLogit_lambdaDiag hp k,
    (hasDerivAt_neg (p k)).deriv]
  have hpos := twoFirmLinearLogit_logitProb_ne_zero k p
  field_simp [hpos]

lemma twoFirmLinearLogit_isMixedLogitUtility :
    twoFirmLinearLogit.IsMixedLogitUtility := by
  refine ⟨fun r ↦ ?_, fun j ↦ ⟨fun p ↦ (measurable_of_finite _).aestronglyMeasurable, ?_⟩⟩
  · have hact : twoFirmLinearLogit.activeSet r = Set.univ := by
      ext θ; simp [twoFirmLinearLogit_def, ENNReal.ofReal_lt_top]
    rw [hact]; exact MeasurableSet.univ
  · refine Filter.Eventually.of_forall fun θ ↦
      ⟨contDiff_neg.contDiffOn, fun _ _ _ _ hxy ↦ neg_lt_neg hxy,
        fun _ ↦ Filter.tendsto_neg_atTop_atBot, fun hne ↦ absurd rfl hne⟩

lemma twoFirmLinearLogit_hasStrictlyNegUtilityDeriv :
    twoFirmLinearLogit.HasStrictlyNegUtilityDeriv := by
  intro j
  refine Filter.Eventually.of_forall fun θ p _ _ ↦ ?_
  rw [twoFirmLinearLogit_deriv_neg]; norm_num

lemma twoFirmLinearLogit_hasLeibnizRuleCondition :
    twoFirmLinearLogit.HasLeibnizRuleCondition := by
  intro k
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_, fun p _ _ ↦ ?_⟩
  · have hcont : Continuous (fun q : ℝ ↦ twoFirmLinearLogit.psiDom k θ q) := by
      simp_rw [twoFirmLinearLogit_psiDom]
      exact (Real.continuous_exp.comp continuous_neg).div
        (continuous_const.add (Real.continuous_exp.comp continuous_neg)) fun _ ↦ by positivity
    exact hcont.continuousOn
  · refine ⟨fun _ ↦ 1, 1, zero_lt_one, MeasureTheory.integrable_const _, fun _ ↦ zero_le_one,
      Filter.Eventually.of_forall fun θ q _ _ _ ↦ ?_⟩
    rw [twoFirmLinearLogit_psiDom, div_le_one (by positivity)]; linarith

lemma twoFirmLinearLogit_hasBoundedEtaAssump :
    twoFirmLinearLogit.HasBoundedEtaAssump 1 (1 / 2) := by
  refine ⟨zero_lt_one, by norm_num, by norm_num, fun p hp ↦ ?_, fun p hp k ↦ ?_⟩
  · have hlam := twoFirmLinearLogit_lambdaDiag_ne_zero hp
    rw [twoFirmLinearLogit.inv_lambdaMat_eq_diagonal hlam, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Matrix.mulVec_diagonal, MixedLogitModel.choiceProbVec_apply, twoFirmLinearLogit_def,
      simpleLogitModel_choiceProb, ← twoFirmLinearLogit_def,
      twoFirmLinearLogit_lambdaDiag hp j, inv_neg, neg_mul, norm_neg,
      inv_mul_cancel₀ (twoFirmLinearLogit_logitProb_ne_zero j p), norm_one]
  · have hlam := twoFirmLinearLogit_lambdaDiag_ne_zero hp
    have hsum : ∑ j : Fin 2, |twoFirmLinearLogit.omegaMat p k j| =
        twoFirmLinearLogit.logitProb k () p := by
      rw [Finset.sum_eq_single k]
      · rw [twoFirmLinearLogit_omegaMat_diag hp k,
          abs_of_nonneg (twoFirmLinearLogit.logitProb_nonneg k () p)]
      · intro j _ hjk
        rw [twoFirmLinearLogit.omegaMat_apply_of_ne hlam
          (by simpa [twoFirmLinearLogit_def] using hjk), abs_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    have hpk : 0 < p k := (twoFirmLinearLogit_mem_priceDomain_iff.mp hp) k
    have hexp_lt : Real.exp (-p k) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpk)
    have hdenom_gt : 2 * Real.exp (-p k) < twoFirmLinearLogit.denom () p := by
      have hle_sum : Real.exp (-p k) ≤ ∑ i : Fin 2, twoFirmLinearLogit.expUtil i () (p i) := by
        rw [← twoFirmLinearLogit_expUtil k () (p k)]
        exact Finset.single_le_sum (fun i _ ↦ twoFirmLinearLogit.expUtil_nonneg i () (p i))
          (Finset.mem_univ k)
      rw [MixedLogitModel.denom_def]
      have hϑ : Real.exp (twoFirmLinearLogit.ϑ ()) = 1 := by simp [twoFirmLinearLogit_def]
      linarith
    have hle_half : twoFirmLinearLogit.logitProb k () p ≤ 1 / 2 := by
      rw [MixedLogitModel.logitProb_def, div_le_iff₀ (twoFirmLinearLogit.denom_pos () p),
        twoFirmLinearLogit_expUtil]
      linarith
    linarith

lemma twoFirmLinearLogit_hasVanishingProfitsTail :
    twoFirmLinearLogit.HasVanishingProfitsTail := by
  intro j
  refine ⟨fun _ ↦ 2, fun _ ↦ 0, measurable_const, fun _ ↦ one_lt_two, fun _ ↦ le_rfl,
    fun _ ↦ ?_, fun hne ↦ absurd twoFirmLinearLogit_ςStar hne, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    have hempty : {θ : Unit | p < 0} = ∅ := by ext _; simp [hp.not_gt]
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero, mul_zero]
  · refine Filter.Eventually.of_forall fun θ p _ hp _ ↦ ?_
    simp only [twoFirmLinearLogit_def, simpleLogitModel_w, simpleLogitModel_v,
      simpleLogitModel_ϑ, add_zero]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_half : Real.log (p / 2) ≤ p / 2 - 1 :=
      Real.log_le_sub_one_of_pos (half_pos hp)
    rw [Real.log_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog_half
    linarith

lemma twoFirmLinearLogit_hasBoundedProfitsAssump :
    twoFirmLinearLogit.HasBoundedProfitsAssump :=
  twoFirmLinearLogit_hasVanishingProfitsTail.hasBoundedProfitsAssump

lemma twoFirmLinearLogit_hasBoundedOmegaProducts :
    twoFirmLinearLogit.HasBoundedOmegaProducts 1 := by
  refine ⟨zero_le_one, fun p hp ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have hlam := twoFirmLinearLogit_lambdaDiag_ne_zero hp
  have hrow : (twoFirmLinearLogit.omegaMat p *ᵥ (p - twoFirmLinearLogit.cost)) k =
      twoFirmLinearLogit.logitProb k () p * (p k - 1) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · rw [twoFirmLinearLogit_omegaMat_diag hp k]; simp [twoFirmLinearLogit_def]
    · intro j _ hjk
      rw [twoFirmLinearLogit.omegaMat_apply_of_ne hlam
        (by simpa [twoFirmLinearLogit_def] using hjk), zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hrow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (twoFirmLinearLogit.logitProb_nonneg k () p)]
  have hpk : 0 < p k := (twoFirmLinearLogit_mem_priceDomain_iff.mp hp) k
  have hprob_le : twoFirmLinearLogit.logitProb k () p ≤ Real.exp (-p k) := by
    rw [MixedLogitModel.logitProb_def, twoFirmLinearLogit_expUtil]
    have hdenom_ge : 1 ≤ twoFirmLinearLogit.denom () p := by
      have h1 := twoFirmLinearLogit.exp_ϑ_le_denom () p
      simpa [twoFirmLinearLogit_def] using h1
    exact div_le_self (Real.exp_pos _).le hdenom_ge
  have habs_le : |p k - 1| ≤ p k + 1 := by rw [abs_le]; constructor <;> linarith
  have hexp_bound : Real.exp (-p k) * (p k + 1) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos (p k)), mul_one]
    linarith [Real.add_one_le_exp (p k)]
  exact (mul_le_mul hprob_le habs_le (abs_nonneg _) (Real.exp_pos _).le).trans hexp_bound

lemma twoFirmLinearLogit_hasDominatedVanishingLambda :
    twoFirmLinearLogit.HasDominatedVanishingLambda := by
  intro k
  refine ⟨Filter.Eventually.of_forall fun θ ↦ ⟨fun _ ↦ ?_, fun hne ↦ absurd rfl hne⟩,
    fun _ ↦ 1, 0, le_rfl, by simp, MeasureTheory.integrable_const _, fun _ ↦ zero_le_one,
    fun _ _ _ ↦ (measurable_of_finite _).aestronglyMeasurable,
    Filter.Eventually.of_forall fun θ q hq _ ↦ ?_⟩
  · have hzero : (fun q : ℝ ↦ q * twoFirmLinearLogit.psiDom k θ q) =
        fun q ↦ q * Real.exp (-q) / (1 + Real.exp (-q)) := by
      ext q; rw [twoFirmLinearLogit_psiDom, mul_div_assoc']
    rw [hzero]
    have hnum : Filter.Tendsto (fun q : ℝ ↦ q * Real.exp (-q)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hden : Filter.Tendsto (fun q : ℝ ↦ 1 + Real.exp (-q)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
    have hdiv : Filter.Tendsto (fun q : ℝ ↦ q * Real.exp (-q) / (1 + Real.exp (-q)))
        Filter.atTop (nhds (0 / 1)) := hnum.div hden one_ne_zero
    rwa [zero_div] at hdiv
  · rw [twoFirmLinearLogit_psiDom]
    have hle1 : Real.exp (-q) / (1 + Real.exp (-q)) ≤ Real.exp (-q) :=
      div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-q)])
    have hmul : q * (Real.exp (-q) / (1 + Real.exp (-q))) ≤ q * Real.exp (-q) :=
      mul_le_mul_of_nonneg_left hle1 hq.le
    have hexp : q * Real.exp (-q) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos q), one_mul]
      linarith [Real.add_one_le_exp q]
    exact hmul.trans hexp

lemma twoFirmLinearLogit_hasWeakLPBound : twoFirmLinearLogit.HasWeakLPBound 0 :=
  twoFirmLinearLogit_hasBoundedEtaAssump.hasWeakLPBound twoFirmLinearLogit_ςStar

lemma twoFirmLinearLogit_hasComponentwiseWeakLPBound :
    twoFirmLinearLogit.HasComponentwiseWeakLPBound 0 :=
  twoFirmLinearLogit_hasBoundedEtaAssump.hasComponentwiseWeakLPBound twoFirmLinearLogit_ςStar
    (fun _ hp ↦ twoFirmLinearLogit_lambdaDiag_ne_zero hp)

/-- Joint satisfiability certificate showing that `twoFirmLinearLogit` satisfies all core and
repaired standing hypotheses of the paper simultaneously. -/
theorem twoFirmLinearLogit_satisfies_assumptions :
    twoFirmLinearLogit.IsMixedLogitUtility ∧
    twoFirmLinearLogit.HasStrictlyNegUtilityDeriv ∧
    twoFirmLinearLogit.HasLeibnizRuleCondition ∧
    twoFirmLinearLogit.HasBoundedEtaAssump 1 (1 / 2) ∧
    twoFirmLinearLogit.HasBoundedProfitsAssump ∧
    twoFirmLinearLogit.HasVanishingProfitsTail ∧
    twoFirmLinearLogit.HasBoundedOmegaProducts 1 ∧
    twoFirmLinearLogit.HasDominatedVanishingLambda ∧
    twoFirmLinearLogit.HasWeakLPBound 0 ∧
    twoFirmLinearLogit.HasComponentwiseWeakLPBound 0 :=
  ⟨twoFirmLinearLogit_isMixedLogitUtility,
   twoFirmLinearLogit_hasStrictlyNegUtilityDeriv,
   twoFirmLinearLogit_hasLeibnizRuleCondition,
   twoFirmLinearLogit_hasBoundedEtaAssump,
   twoFirmLinearLogit_hasBoundedProfitsAssump,
   twoFirmLinearLogit_hasVanishingProfitsTail,
   twoFirmLinearLogit_hasBoundedOmegaProducts,
   twoFirmLinearLogit_hasDominatedVanishingLambda,
   twoFirmLinearLogit_hasWeakLPBound,
   twoFirmLinearLogit_hasComponentwiseWeakLPBound⟩

end TwoFirmWitness

section LiteratureExamples

section BM80Example

/-- Demographic product measure for the Boyd–Mellman (`EX:BM80Example`) model on
`ℝ × (Fin K → ℝ)`, with `α` lognormal and each component `β_k` independently signed lognormal. -/
noncomputable def bm80Measure (K : ℕ) (mα : ℝ) (vα : ℝ≥0) (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0)
    (sβ : Fin K → ℝ) : MeasureTheory.Measure (ℝ × (Fin K → ℝ)) :=
  (TauCeti.Probability.logNormalMeasure mα vα).prod
    (MeasureTheory.Measure.pi fun k ↦
      (TauCeti.Probability.logNormalMeasure (mβ k) (vβ k)).map (fun y ↦ sβ k * y))

lemma bm80Measure_def (K : ℕ) (mα : ℝ) (vα : ℝ≥0) (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0)
    (sβ : Fin K → ℝ) :
    bm80Measure K mα vα mβ vβ sβ =
      (TauCeti.Probability.logNormalMeasure mα vα).prod
        (MeasureTheory.Measure.pi fun k ↦
          (TauCeti.Probability.logNormalMeasure (mβ k) (vβ k)).map (fun y ↦ sβ k * y)) := rfl

lemma isProbabilityMeasure_bm80Measure (K : ℕ) (mα : ℝ) (vα : ℝ≥0) (mβ : Fin K → ℝ)
    (vβ : Fin K → ℝ≥0) (sβ : Fin K → ℝ) :
    MeasureTheory.IsProbabilityMeasure (bm80Measure K mα vα mβ vβ sβ) := by
  have : ∀ k : Fin K, MeasureTheory.IsProbabilityMeasure
      ((TauCeti.Probability.logNormalMeasure (mβ k) (vβ k)).map (fun y ↦ sβ k * y)) :=
    fun k ↦ (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      (measurable_const_mul _).aemeasurable).mpr inferInstance
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.pi fun k : Fin K ↦
        (TauCeti.Probability.logNormalMeasure (mβ k) (vβ k)).map (fun y ↦ sβ k * y)) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  rw [bm80Measure_def]
  exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _

/-- Conditional logit probability in the Boyd–Mellman (`EX:BM80Example`) model with no outside good
(`ϑ = -∞`, i.e. `exp ϑ = 0`). -/
noncomputable def bm80LogitProb {J K : ℕ} (x : Fin J → Fin K → ℝ) (j : Fin J)
    (θ : ℝ × (Fin K → ℝ)) (p : Fin J → ℝ) : ℝ :=
  Real.exp (-θ.1 * p j + dotProduct θ.2 (x j)) /
    ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k))

lemma bm80LogitProb_def {J K : ℕ} (x : Fin J → Fin K → ℝ) (j : Fin J)
    (θ : ℝ × (Fin K → ℝ)) (p : Fin J → ℝ) :
    bm80LogitProb x j θ p =
      Real.exp (-θ.1 * p j + dotProduct θ.2 (x j)) /
        ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) := rfl

/-- Aggregate choice probability in the Boyd–Mellman (`EX:BM80Example`) model with no outside good.
-/
noncomputable def bm80ChoiceProb {J K : ℕ} (μ : MeasureTheory.Measure (ℝ × (Fin K → ℝ)))
    (x : Fin J → Fin K → ℝ) (j : Fin J) (p : Fin J → ℝ) : ℝ :=
  ∫ θ, bm80LogitProb x j θ p ∂μ

lemma bm80ChoiceProb_def {J K : ℕ} (μ : MeasureTheory.Measure (ℝ × (Fin K → ℝ)))
    (x : Fin J → Fin K → ℝ) (j : Fin J) (p : Fin J → ℝ) :
    bm80ChoiceProb μ x j p = ∫ θ, bm80LogitProb x j θ p ∂μ := rfl

lemma bm80LogitProb_nonneg {J K : ℕ} (x : Fin J → Fin K → ℝ) (j : Fin J)
    (θ : ℝ × (Fin K → ℝ)) (p : Fin J → ℝ) : 0 ≤ bm80LogitProb x j θ p := by
  rw [bm80LogitProb_def]
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

lemma bm80LogitProb_le_one {J K : ℕ} (x : Fin J → Fin K → ℝ) (j : Fin J)
    (θ : ℝ × (Fin K → ℝ)) (p : Fin J → ℝ) : bm80LogitProb x j θ p ≤ 1 := by
  rw [bm80LogitProb_def]
  have hden : 0 < ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  exact (div_le_one hden).mpr (Finset.single_le_sum
    (f := fun k ↦ Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))

lemma continuous_bm80LogitProb {J K : ℕ} (x : Fin J → Fin K → ℝ) (j : Fin J) (p : Fin J → ℝ) :
    Continuous fun θ : ℝ × (Fin K → ℝ) ↦ bm80LogitProb x j θ p := by
  have hterm : ∀ k : Fin J, Continuous fun θ : ℝ × (Fin K → ℝ) ↦
      Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) := fun k ↦
    Real.continuous_exp.comp (((continuous_fst.neg).mul continuous_const).add
      (continuous_finset_sum' Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_snd
        |>.mul continuous_const))
  simp_rw [bm80LogitProb_def]
  exact (hterm j).div (continuous_finset_sum' Finset.univ fun k _ ↦ hterm k) fun θ ↦
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'

lemma bm80ChoiceProb_nonneg {J K : ℕ} (μ : MeasureTheory.Measure (ℝ × (Fin K → ℝ)))
    (x : Fin J → Fin K → ℝ) (j : Fin J) (p : Fin J → ℝ) : 0 ≤ bm80ChoiceProb μ x j p :=
  MeasureTheory.integral_nonneg fun θ ↦ bm80LogitProb_nonneg x j θ p

lemma bm80ChoiceProb_le_one {J K : ℕ} (μ : MeasureTheory.Measure (ℝ × (Fin K → ℝ)))
    [MeasureTheory.IsProbabilityMeasure μ] (x : Fin J → Fin K → ℝ) (j : Fin J)
    (p : Fin J → ℝ) : bm80ChoiceProb μ x j p ≤ 1 := by
  have hint : MeasureTheory.Integrable (fun θ ↦ bm80LogitProb x j θ p) μ :=
    MeasureTheory.Integrable.of_bound (continuous_bm80LogitProb x j p).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (bm80LogitProb_nonneg x j θ p)]
        exact bm80LogitProb_le_one x j θ p)
  calc bm80ChoiceProb μ x j p
      ≤ ∫ _ : ℝ × (Fin K → ℝ), (1 : ℝ) ∂μ :=
        MeasureTheory.integral_mono hint (MeasureTheory.integrable_const (1 : ℝ))
          fun θ ↦ bm80LogitProb_le_one x j θ p
    _ = 1 := by simp

lemma sum_bm80ChoiceProb_eq_one {J K : ℕ} [NeZero J]
    (μ : MeasureTheory.Measure (ℝ × (Fin K → ℝ))) [MeasureTheory.IsProbabilityMeasure μ]
    (x : Fin J → Fin K → ℝ) (p : Fin J → ℝ) :
    ∑ j : Fin J, bm80ChoiceProb μ x j p = 1 := by
  have hint : ∀ j : Fin J, MeasureTheory.Integrable (fun θ ↦ bm80LogitProb x j θ p) μ := fun j ↦
    MeasureTheory.Integrable.of_bound (continuous_bm80LogitProb x j p).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (bm80LogitProb_nonneg x j θ p)]
        exact bm80LogitProb_le_one x j θ p)
  rw [show (∑ j : Fin J, bm80ChoiceProb μ x j p) =
      ∫ θ, ∑ j : Fin J, bm80LogitProb x j θ p ∂μ from
    (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j).symm]
  have hsum : ∀ θ : ℝ × (Fin K → ℝ), ∑ j : Fin J, bm80LogitProb x j θ p = 1 := fun θ ↦ by
    simp_rw [bm80LogitProb_def, ← Finset.sum_div]
    have hden : ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) ≠ 0 :=
      (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    exact div_self hden
  simp_rw [hsum]
  simp

/-- Outside-good `MixedLogitModel` approximation to Boyd–Mellman (`EX:BM80Example`) with
outside-good valuation `ϑ₀ : ℝ`. -/
noncomputable def bm80ApproxModel {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (mα : ℝ) (vα : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (sβ : Fin K → ℝ) (ϑ₀ : ℝ) :
    MixedLogitModel (ℝ × (Fin K → ℝ)) J F where
  μ := bm80Measure K mα vα mβ vβ sβ
  isProbabilityMeasure := isProbabilityMeasure_bm80Measure K mα vα mβ vβ sβ
  firm := firm
  cost := cost
  cost_nonneg := hcost
  w := fun _ θ p ↦ -θ.1 * p
  v := fun j θ ↦ dotProduct θ.2 (x j)
  ϑ := fun _ ↦ ϑ₀
  ς := fun _ ↦ ⊤
  ς_pos := Filter.Eventually.of_forall fun _ ↦ bot_lt_top

lemma bm80ApproxModel_isMixedLogitUtility {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (mα : ℝ) (vα : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (sβ : Fin K → ℝ) (ϑ₀ : ℝ) :
    (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).IsMixedLogitUtility := by
  let m := bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀
  have hpos_α : ∀ᵐ θ ∂m.μ, 0 < θ.1 :=
    TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mα vα)
  refine ⟨fun r ↦ ?_, fun j ↦ ⟨fun p ↦ ?_, ?_⟩⟩
  · have hact : m.activeSet r = Set.univ := by
      ext θ; simp [m, bm80ApproxModel, ENNReal.ofReal_lt_top]
    rw [hact]; exact MeasurableSet.univ
  · have hexp : ∀ k : Fin J, Continuous fun θ : ℝ × (Fin K → ℝ) ↦ m.expUtil k θ (p k) := fun k ↦ by
      have hfn : (fun θ : ℝ × (Fin K → ℝ) ↦ m.expUtil k θ (p k)) =
          fun θ ↦ Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) := by
        ext θ; rw [m.expUtil_of_lt (by simp [m, bm80ApproxModel, ENNReal.ofReal_lt_top])]; rfl
      rw [hfn]
      exact Real.continuous_exp.comp (((continuous_fst.neg).mul continuous_const).add
        (continuous_finset_sum' Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_snd
          |>.mul continuous_const))
    have hcont : Continuous fun θ : ℝ × (Fin K → ℝ) ↦ m.logitProb j θ p := by
      have hϑ : ∀ θ : ℝ × (Fin K → ℝ), m.ϑ θ = ϑ₀ := fun _ ↦ rfl
      simp_rw [MixedLogitModel.logitProb_def, MixedLogitModel.denom_def, hϑ]
      exact (hexp j).div
        ((continuous_const (y := Real.exp ϑ₀)).fun_add
          (continuous_finset_sum' Finset.univ fun k _ ↦ hexp k))
        fun θ ↦ (m.denom_pos θ p).ne'
    exact hcont.aestronglyMeasurable
  · filter_upwards [hpos_α] with θ hθ_pos
    have hw : m.w j θ = fun p ↦ -θ.1 * p := rfl
    refine ⟨?_, ?_, ?_, fun hne ↦ absurd rfl hne⟩
    · rw [hw]; exact (contDiff_const.mul contDiff_id).contDiffOn
    · intro a _ b _ hab; rw [hw]; dsimp only; nlinarith
    · intro _
      rw [hw]
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ_pos) Filter.tendsto_id

lemma bm80ApproxModel_hasStrictlyNegUtilityDeriv {J F K : ℕ} (firm : Fin J → Fin F)
    (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (mα : ℝ) (vα : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (sβ : Fin K → ℝ) (ϑ₀ : ℝ) :
    (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).HasStrictlyNegUtilityDeriv := by
  let m := bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀
  have hpos_α : ∀ᵐ θ ∂m.μ, 0 < θ.1 :=
    TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mα vα)
  intro j
  filter_upwards [hpos_α] with θ hθ_pos p _ _
  have hw : m.w j θ = fun q : ℝ ↦ -θ.1 * q := rfl
  rw [hw, show deriv (fun q : ℝ ↦ -θ.1 * q) p = -θ.1 from by simp]
  linarith

/-- As the outside-good valuation `ϑ₀ → -∞`, `bm80ApproxModel`'s choice probabilities converge
to `bm80ChoiceProb` (matching `EX:BM80Example`, `framework.tex` lines 209–212). -/
theorem tendsto_bm80ApproxModel_choiceProb_atBot {J F K : ℕ} (firm : Fin J → Fin F)
    (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (mα : ℝ) (vα : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (sβ : Fin K → ℝ) (j : Fin J) (p : Fin J → ℝ) :
    Filter.Tendsto (fun ϑ₀ : ℝ ↦
      (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).choiceProb j p)
      Filter.atBot (nhds (bm80ChoiceProb (bm80Measure K mα vα mβ vβ sβ) x j p)) := by
  let μ := bm80Measure K mα vα mβ vβ sβ
  have : MeasureTheory.IsProbabilityMeasure μ :=
    isProbabilityMeasure_bm80Measure K mα vα mβ vβ sβ
  have hμ : ∀ ϑ₀ : ℝ,
      (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).μ = μ := fun _ ↦ rfl
  have hpt : ∀ θ : ℝ × (Fin K → ℝ), Filter.Tendsto (fun ϑ₀ : ℝ ↦
      (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).logitProb j θ p)
      Filter.atBot (nhds (bm80LogitProb x j θ p)) := by
    intro θ
    have hnum_eq : ∀ ϑ₀ : ℝ,
        (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).expUtil j θ (p j) =
          Real.exp (-θ.1 * p j + dotProduct θ.2 (x j)) := fun ϑ₀ ↦ by
      rw [(bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).expUtil_of_lt
        (by simp [bm80ApproxModel, ENNReal.ofReal_lt_top])]; rfl
    have hden_eq : ∀ ϑ₀ : ℝ,
        (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).denom θ p =
          Real.exp ϑ₀ + ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) := fun ϑ₀ ↦ by
      rw [MixedLogitModel.denom_def]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [(bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).expUtil_of_lt
          (by simp [bm80ApproxModel, ENNReal.ofReal_lt_top])]; rfl
    have hden_lim : Filter.Tendsto (fun ϑ₀ : ℝ ↦
        Real.exp ϑ₀ + ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)))
        Filter.atBot (nhds (0 + ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)))) :=
      Real.tendsto_exp_atBot.add tendsto_const_nhds
    rw [zero_add] at hden_lim
    have hden_pos : ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)) ≠ 0 :=
      (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'
    have hdiv : Filter.Tendsto (fun ϑ₀ : ℝ ↦
        Real.exp (-θ.1 * p j + dotProduct θ.2 (x j)) /
          (Real.exp ϑ₀ + ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k))))
        Filter.atBot
        (nhds (Real.exp (-θ.1 * p j + dotProduct θ.2 (x j)) /
          ∑ k : Fin J, Real.exp (-θ.1 * p k + dotProduct θ.2 (x k)))) :=
      tendsto_const_nhds.div hden_lim hden_pos
    simpa only [MixedLogitModel.logitProb_def, hnum_eq, hden_eq, bm80LogitProb_def] using hdiv
  have hmeas : ∀ ϑ₀ : ℝ, MeasureTheory.AEStronglyMeasurable
      (fun θ ↦ (bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).logitProb j θ p) μ :=
    fun ϑ₀ ↦ ((bm80ApproxModel_isMixedLogitUtility firm cost hcost x mα vα mβ vβ sβ ϑ₀).2 j).1 p
  have hbound : ∀ ϑ₀ : ℝ, ∀ᵐ θ ∂μ,
      ‖(bm80ApproxModel firm cost hcost x mα vα mβ vβ sβ ϑ₀).logitProb j θ p‖ ≤ 1 := fun ϑ₀ ↦
    Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (MixedLogitModel.logitProb_nonneg _ j θ p)]
      exact MixedLogitModel.logitProb_le_one _ j θ p
  simp_rw [MixedLogitModel.choiceProb_def, hμ, bm80ChoiceProb_def]
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbound)
    (MeasureTheory.integrable_const (1 : ℝ)) (Filter.Eventually.of_forall hpt)

end BM80Example

section BLPExample

/-- Demographic product measure for the Berry–Levinsohn–Pakes (`EX:BLPExample`) model on
`ℝ × (Fin K → ℝ) × ℝ`: lognormal income `φ`, independent multivariate normal `β`, and independent
normal `β₀`. -/
noncomputable def blpMeasure (K : ℕ) (mφ : ℝ) (vφ : ℝ≥0) (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0)
    (m0 : ℝ) (v0 : ℝ≥0) : MeasureTheory.Measure (ℝ × (Fin K → ℝ) × ℝ) :=
  (TauCeti.Probability.logNormalMeasure mφ vφ).prod
    ((MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)).prod
      (ProbabilityTheory.gaussianReal m0 v0))

lemma blpMeasure_def (K : ℕ) (mφ : ℝ) (vφ : ℝ≥0) (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0)
    (m0 : ℝ) (v0 : ℝ≥0) :
    blpMeasure K mφ vφ mβ vβ m0 v0 =
      (TauCeti.Probability.logNormalMeasure mφ vφ).prod
        ((MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)).prod
          (ProbabilityTheory.gaussianReal m0 v0)) := rfl

lemma isProbabilityMeasure_blpMeasure (K : ℕ) (mφ : ℝ) (vφ : ℝ≥0) (mβ : Fin K → ℝ)
    (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    MeasureTheory.IsProbabilityMeasure (blpMeasure K mφ vφ mβ vβ m0 v0) := by
  have hpi : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hprod2 : MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)).prod
        (ProbabilityTheory.gaussianReal m0 v0)) :=
    MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _
  rw [blpMeasure_def]
  exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _

/-- Berry–Levinsohn–Pakes (`EX:BLPExample`) income-constrained mixed-logit pricing model. -/
noncomputable def blpModel {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (α : ℝ) (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    MixedLogitModel (ℝ × (Fin K → ℝ) × ℝ) J F where
  μ := blpMeasure K mφ vφ mβ vβ m0 v0
  isProbabilityMeasure := isProbabilityMeasure_blpMeasure K mφ vφ mβ vβ m0 v0
  firm := firm
  cost := cost
  cost_nonneg := hcost
  w := fun _ θ p ↦ α * Real.log (θ.1 - p)
  v := fun j θ ↦ dotProduct θ.2.1 (x j)
  ϑ := fun θ ↦ α * Real.log θ.1 + θ.2.2
  ς := fun θ ↦ ENNReal.ofReal θ.1
  ς_pos := by
    have hae : ∀ᵐ θ ∂(blpMeasure K mφ vφ mβ vβ m0 v0), 0 < θ.1 :=
      TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mφ vφ)
    filter_upwards [hae] with θ hθ
    exact ENNReal.ofReal_pos.mpr hθ

lemma blpModel_ςStar_eq_top {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) (α : ℝ) (mφ : ℝ) {vφ : ℝ≥0}
    (hvφ : vφ ≠ 0) (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).ςStar = ⊤ := by
  let m := blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0
  have : MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)).prod
        (ProbabilityTheory.gaussianReal m0 v0)) := by
    have : MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.pi fun k ↦ ProbabilityTheory.gaussianReal (mβ k) (vβ k)) :=
      MeasureTheory.Measure.pi.instIsProbabilityMeasure _
    exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _
  rw [MixedLogitModel.ςStar_def, essSup_eq_sInf, sInf_eq_top]
  intro b hb
  by_contra hb_ne
  let R : ℝ := max b.toReal 1
  have hmem_supp : R + 1 ∈ (TauCeti.Probability.logNormalMeasure mφ vφ).support := by
    rw [TauCeti.Probability.support_logNormalMeasure mφ hvφ]
    exact le_trans zero_le_one (by dsimp [R]; linarith [le_max_right b.toReal (1 : ℝ)])
  have hpos_open : 0 < TauCeti.Probability.logNormalMeasure mφ vφ (Set.Ioi (b.toReal)) :=
    (MeasureTheory.Measure.mem_support_iff_forall (R + 1)).mp hmem_supp (Set.Ioi b.toReal)
      (isOpen_Ioi.mem_nhds (lt_of_le_of_lt (le_max_left b.toReal 1) (lt_add_one _)))
  have hmeas_lt : 0 < m.μ {θ | b < m.ς θ} := by
    have hsub : Set.Ioi b.toReal ⊆ {φ : ℝ | b < ENNReal.ofReal φ} := fun φ hφ ↦ by
      rw [Set.mem_Ioi] at hφ
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_toReal hb_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hφ)).mpr hφ
    have hfst : m.μ.map Prod.fst = TauCeti.Probability.logNormalMeasure mφ vφ := by
      dsimp [m, blpModel, blpMeasure]
      exact MeasureTheory.Measure.fst_prod
    have hpre : (TauCeti.Probability.logNormalMeasure mφ vφ) {φ : ℝ | b < ENNReal.ofReal φ} =
        m.μ (Prod.fst ⁻¹' {φ : ℝ | b < ENNReal.ofReal φ}) := by
      rw [← hfst, MeasureTheory.Measure.map_apply measurable_fst
        (measurableSet_lt measurable_const ENNReal.continuous_ofReal.measurable)]
    rw [show {θ | b < m.ς θ} = Prod.fst ⁻¹' {φ : ℝ | b < ENNReal.ofReal φ} from rfl, ← hpre]
    exact lt_of_lt_of_le hpos_open (MeasureTheory.measure_mono hsub)
  exact hmeas_lt.ne' hb

lemma blpModel_isMixedLogitUtility {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) {α : ℝ} (hα : 0 < α) (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).IsMixedLogitUtility := by
  let m := blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0
  have hae : ∀ᵐ θ ∂m.μ, 0 < θ.1 :=
    TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mφ vφ)
  refine ⟨fun r ↦ ?_, fun j ↦ ⟨fun p ↦ ?_, ?_⟩⟩
  · exact measurableSet_lt measurable_const
      (ENNReal.continuous_ofReal.comp continuous_fst).measurable
  · have hm_exp : ∀ k : Fin J, Measurable fun θ : ℝ × (Fin K → ℝ) × ℝ ↦ m.expUtil k θ (p k) := by
      intro k
      refine Measurable.ite
        (measurableSet_lt measurable_const
          (ENNReal.continuous_ofReal.comp continuous_fst).measurable)
        ?_ measurable_const
      refine Real.continuous_exp.measurable.comp ?_
      refine (measurable_const.mul
        (Real.measurable_log.comp (continuous_fst.sub continuous_const).measurable)).add ?_
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).measurable.mul
          measurable_const
    have hm_den : Measurable fun θ : ℝ × (Fin K → ℝ) × ℝ ↦ m.denom θ p :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (Real.measurable_log.comp continuous_fst.measurable)).add
          (continuous_snd.comp continuous_snd).measurable)).add
        (Finset.measurable_sum Finset.univ fun k _ ↦ hm_exp k)
    exact ((hm_exp j).div hm_den).aestronglyMeasurable
  · filter_upwards [hae] with θ hθ_pos
    have hς_eq : m.ς θ = ENNReal.ofReal θ.1 := rfl
    have hς_ne : m.ς θ ≠ ⊤ := by rw [hς_eq]; exact ENNReal.ofReal_ne_top
    have hς_toReal : (m.ς θ).toReal = θ.1 := by rw [hς_eq, ENNReal.toReal_ofReal hθ_pos.le]
    have hdom_eq : {p : ℝ | 0 < p ∧ ENNReal.ofReal p < m.ς θ} = Set.Ioo 0 θ.1 := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hς_eq,
        ENNReal.ofReal_lt_ofReal_iff hθ_pos]
    rw [hdom_eq]
    have hw_eq : m.w j θ = fun p ↦ α * Real.log (θ.1 - p) := rfl
    refine ⟨?_, ?_, fun htop ↦ absurd htop hς_ne, fun _ ↦ ?_⟩
    · rw [hw_eq]
      have hlin : ContDiffOn ℝ 1 (fun p : ℝ ↦ θ.1 - p) (Set.Ioo 0 θ.1) :=
        (contDiff_const.sub contDiff_id).contDiffOn
      have hlog : ContDiffOn ℝ 1 (fun p : ℝ ↦ Real.log (θ.1 - p)) (Set.Ioo 0 θ.1) :=
        hlin.log fun p hp ↦ sub_ne_zero.mpr hp.2.ne'
      exact hlog.const_smul α
    · intro a ha b hb hab
      rw [hw_eq]
      dsimp only
      exact mul_lt_mul_of_pos_left
        (Real.log_lt_log (sub_pos.mpr hb.2) (sub_lt_sub_left hab θ.1)) hα
    · rw [hς_toReal, hw_eq]
      have hcont_sub : Filter.Tendsto (fun p : ℝ ↦ θ.1 - p) (𝓝[<] θ.1) (nhds 0) := by
        have h1 : Filter.Tendsto (fun p : ℝ ↦ θ.1 - p) (𝓝 θ.1) (nhds (θ.1 - θ.1)) :=
          continuousAt_const.sub continuousAt_id
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hsub : Filter.Tendsto (fun p : ℝ ↦ θ.1 - p) (𝓝[<] θ.1) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hcont_sub, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact sub_pos.mpr hp
      exact Filter.Tendsto.const_mul_atBot hα (Real.tendsto_log_nhdsGT_zero.comp hsub)

lemma blpModel_hasStrictlyNegUtilityDeriv {J F K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ) {α : ℝ} (hα : 0 < α) (mφ : ℝ) (vφ : ℝ≥0)
    (mβ : Fin K → ℝ) (vβ : Fin K → ℝ≥0) (m0 : ℝ) (v0 : ℝ≥0) :
    (blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0).HasStrictlyNegUtilityDeriv := by
  let m := blpModel firm cost hcost x α mφ vφ mβ vβ m0 v0
  have hae : ∀ᵐ θ ∂m.μ, 0 < θ.1 :=
    TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_logNormalMeasure mφ vφ)
  intro j
  filter_upwards [hae] with θ hθ_pos p _ hpς
  have hp_lt : p < θ.1 := (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp hpς
  have hsub_pos : 0 < θ.1 - p := sub_pos.mpr hp_lt
  have hhd : HasDerivAt (fun q ↦ α * Real.log (θ.1 - q)) (α * ((-1) / (θ.1 - p))) p := by
    have h1 : HasDerivAt (fun q ↦ θ.1 - q) (-1) p := by
      simpa using (hasDerivAt_const p θ.1).fun_sub (hasDerivAt_id p)
    exact (h1.log hsub_pos.ne').const_mul α
  have hderiv : deriv (m.w j θ) p = α * ((-1) / (θ.1 - p)) := hhd.deriv
  rw [hderiv]
  exact mul_neg_of_pos_of_neg hα (div_neg_of_neg_of_pos (by norm_num) hsub_pos)

end BLPExample

section NevoExample

/-- Demographic and standard normal product measure for the Nevo (`EX:NevoExample`) model on
`(ℝ × (Fin D → ℝ)) × (Fin (K + 2) → ℝ)`. -/
noncomputable def nevoMeasure {D : ℕ} (K : ℕ) (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) :
    MeasureTheory.Measure ((ℝ × (Fin D → ℝ)) × (Fin (K + 2) → ℝ)) :=
  μDem.prod (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦ ProbabilityTheory.gaussianReal 0 1)

lemma nevoMeasure_def {D : ℕ} (K : ℕ) (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) :
    nevoMeasure K μDem =
      μDem.prod
        (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦ ProbabilityTheory.gaussianReal 0 1) :=
  rfl

lemma isProbabilityMeasure_nevoMeasure {D : ℕ} (K : ℕ)
    (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) [MeasureTheory.IsProbabilityMeasure μDem] :
    MeasureTheory.IsProbabilityMeasure (nevoMeasure K μDem) := by
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦ ProbabilityTheory.gaussianReal 0 1) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  rw [nevoMeasure_def]
  exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _

/-- Nevo (`EX:NevoExample`) mixed-logit model with demographic interactions and standard normal
random coefficients. -/
noncomputable def nevoModel {J F D K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ)
    (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) [MeasureTheory.IsProbabilityMeasure μDem]
    (α : ℝ) (β : Fin K → ℝ) (πp π0 : Fin D → ℝ) (piMat : Matrix (Fin K) (Fin D) ℝ)
    (σp σ0 : Fin (K + 2) → ℝ) (sigmaMat : Matrix (Fin K) (Fin (K + 2)) ℝ) :
    MixedLogitModel ((ℝ × (Fin D → ℝ)) × (Fin (K + 2) → ℝ)) J F where
  μ := nevoMeasure K μDem
  isProbabilityMeasure := isProbabilityMeasure_nevoMeasure K μDem
  firm := firm
  cost := cost
  cost_nonneg := hcost
  w := fun _ θ p ↦ -(α + dotProduct πp θ.1.2 + dotProduct σp θ.2) * p
  v := fun j θ ↦
    (α + dotProduct πp θ.1.2 + dotProduct σp θ.2) * θ.1.1 +
      dotProduct (β + piMat *ᵥ θ.1.2 + sigmaMat *ᵥ θ.2) (x j)
  ϑ := fun θ ↦
    (α + dotProduct πp θ.1.2 + dotProduct σp θ.2) * θ.1.1 +
      dotProduct π0 θ.1.2 + dotProduct σ0 θ.2
  ς := fun _ ↦ ⊤
  ς_pos := Filter.Eventually.of_forall fun _ ↦ bot_lt_top

lemma nevoModel_deriv_w {J F D K : ℕ} (firm : Fin J → Fin F) (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ)
    (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) [MeasureTheory.IsProbabilityMeasure μDem]
    (α : ℝ) (β : Fin K → ℝ) (πp π0 : Fin D → ℝ) (piMat : Matrix (Fin K) (Fin D) ℝ)
    (σp σ0 : Fin (K + 2) → ℝ) (sigmaMat : Matrix (Fin K) (Fin (K + 2)) ℝ)
    (j : Fin J) (θ : (ℝ × (Fin D → ℝ)) × (Fin (K + 2) → ℝ)) (p : ℝ) :
    deriv ((nevoModel firm cost hcost x μDem α β πp π0 piMat σp σ0 sigmaMat).w j θ) p =
      -(α + dotProduct πp θ.1.2 + dotProduct σp θ.2) := by
  change deriv (fun q : ℝ ↦ -(α + dotProduct πp θ.1.2 + dotProduct σp θ.2) * q) p = _
  simp

/-- In the Nevo (`EX:NevoExample`) specification, whenever `σp ≠ 0`, consumers have positive
probability of preferring higher prices (`deriv (w j θ) p > 0`), so `HasStrictlyNegUtilityDeriv`
fails. -/
theorem nevoModel_not_hasStrictlyNegUtilityDeriv {J F D K : ℕ} [NeZero J] (firm : Fin J → Fin F)
    (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j) (x : Fin J → Fin K → ℝ)
    (μDem : MeasureTheory.Measure (ℝ × (Fin D → ℝ))) [MeasureTheory.IsProbabilityMeasure μDem]
    (α : ℝ) (β : Fin K → ℝ) (πp π0 : Fin D → ℝ) (piMat : Matrix (Fin K) (Fin D) ℝ)
    {σp : Fin (K + 2) → ℝ} (hσp : σp ≠ 0) (σ0 : Fin (K + 2) → ℝ)
    (sigmaMat : Matrix (Fin K) (Fin (K + 2)) ℝ) :
    ¬ (nevoModel firm cost hcost x μDem α β πp π0 piMat
        σp σ0 sigmaMat).HasStrictlyNegUtilityDeriv := by
  let m := nevoModel firm cost hcost x μDem α β πp π0 piMat σp σ0 sigmaMat
  intro hsneg
  let j0 : Fin J := 0
  have hae := hsneg j0
  have hpi_open : (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦
      ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure := by
    have : ∀ _ : Fin (K + 2),
        (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).IsOpenPosMeasure := fun _ ↦
      ⟨fun U hU ⟨x, hx⟩ ↦ by
        have hmem : x ∈ (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)).support := by
          rw [TauCeti.Probability.support_gaussianReal]; simp
        exact ((MeasureTheory.Measure.mem_support_iff_forall x).mp hmem U
          (hU.mem_nhds hx)).ne'⟩
    infer_instance
  let U : Set ((ℝ × (Fin D → ℝ)) × (Fin (K + 2) → ℝ)) :=
    {θ | 0 < -(α + dotProduct πp θ.1.2 + dotProduct σp θ.2)}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (((continuous_const.add (continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).add
      (continuous_finset_sum' Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_snd))).neg)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hσ_ne : ∃ k : Fin (K + 2), σp k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hσp (funext hall)
  obtain ⟨k0, hk0⟩ := hσ_ne
  have hfiber_pos : ∀ (φd : ℝ × (Fin D → ℝ)),
      0 < (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦
        ProbabilityTheory.gaussianReal 0 1) (Prod.mk φd ⁻¹' U) := fun φd ↦ by
    have hopen : IsOpen (Prod.mk φd ⁻¹' U) :=
      hU_open.preimage (continuous_const.prodMk continuous_id)
    let c := (α + dotProduct πp φd.2 + 1) / σp k0
    let ν₀ : Fin (K + 2) → ℝ := Function.update 0 k0 (-c)
    have hmem : ν₀ ∈ Prod.mk φd ⁻¹' U := by
      change 0 < -(α + dotProduct πp φd.2 + dotProduct σp ν₀)
      have hdot : dotProduct σp ν₀ = -(α + dotProduct πp φd.2 + 1) := by
        rw [dotProduct, Finset.sum_eq_single k0]
        · simp only [ν₀, Function.update_self, c]; field_simp [hk0]
        · intro i _ hik; simp [ν₀, Function.update_of_ne hik]
        · intro hk; exact absurd (Finset.mem_univ k0) hk
      rw [hdot]; linarith
    exact hopen.measure_pos _ ⟨ν₀, hmem⟩
  have hU_pos : 0 < m.μ U := by
    have : MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦ ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.Measure.pi.instIsProbabilityMeasure _
    change 0 < (nevoMeasure K μDem) U
    rw [nevoMeasure_def, MeasureTheory.Measure.prod_apply hU_meas]
    rw [MeasureTheory.lintegral_pos_iff_support
      (measurable_measure_prodMk_left hU_meas)]
    have hsupp : Function.support (fun φd ↦ (MeasureTheory.Measure.pi fun _ : Fin (K + 2) ↦
        ProbabilityTheory.gaussianReal 0 1) (Prod.mk φd ⁻¹' U)) = Set.univ := by
      ext φd; simp [(hfiber_pos φd).ne']
    rw [hsupp, MeasureTheory.measure_univ]; exact zero_lt_one
  have hnull : m.μ U = 0 := by
    refine MeasureTheory.measure_mono_null (fun θ hθ ↦ ?_) (MeasureTheory.ae_iff.mp hae)
    rw [Set.mem_ofPred_eq]
    intro hneg
    have h1 := hneg 1 zero_lt_one (by simp [nevoModel])
    rw [nevoModel_deriv_w] at h1
    exact (lt_asymm hθ h1).elim
  exact hU_pos.ne' hnull

end NevoExample

end LiteratureExamples

end Papers.arxiv_1012_5836
