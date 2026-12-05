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
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_1012_5836.SecondDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_1012_5836.JacobianNonsingularity
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Variational Inequality Formulations, Extended $\zeta$-Map, and Gauss-Newton Normal Equations

Formalization of Section 4.3.4 (`gnhs.tex`, directional finite-difference approximation of
Jacobian-vector products), Section 5.1 (`othermethods.tex`, variational inequality formulation,
`InfinitySolvesVI`, `SubEquilibriaSolveVI`, and extended $\zeta$-markup map), and Section 5.3
(`othermethods.tex`, least-squares merit function and Gauss-Newton normal equations) in Morrow &
Skerlos (`arXiv:1012.5836v1`). Companion modules in `Papers/arxiv_1012_5836/` cover:
- `ResolutionOfEquilibria.lean`: Section 5.1.3 (`EX:ResolutionExample`, finite-sample resolution of
  equilibria at and above $\varsigma_S$, and repaired Claim `MustBeSubQuadratic`).
- `VIExample.lean`: Example `VIExample` (two-product simple-Logit monopoly with four distinct
  variational inequality solutions and unique profit-maximizing fixed point of `c + ζ`).

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.viBox`, `IsVISolution`, `isVISolution_def`,
  `isVISolution_iff`, `isVISolution_of_isSimultaneouslyStationary`.
- `Papers.arxiv_1012_5836.MixedLogitModel.choiceProb_eq_zero_of_ςStar_le`,
  `logitProb_update_eq_of_ς_le`, `choiceProb_update_eq_of_ςStar_le`,
  `continuousOn_logitProb_update_Icc`, `hasDerivAt_choiceProb_eq_zero_of_ςStar_le`,
  `combinedGrad_apply_eq_zero_of_ςStar_le`, `combinedGrad_const_ςStar_eq_zero`.
- `Papers.arxiv_1012_5836.MixedLogitModel.infinitySolvesVI`, `profit_const_ςStar_eq_zero`,
  `exists_mem_viBox_profit_gt_const_ςStar`.
- `Papers.arxiv_1012_5836.MixedLogitModel.subModel`, `extendFromSub`,
  `profit_extendFromSub_eq`, `combinedGrad_extendFromSub_emb`, `subEquilibriaSolveVI`.
- `Papers.arxiv_1012_5836.MixedLogitModel.zetaComp`, `zetaExt`,
  `zetaComp_eq_zetaMap_of_lambdaDiag_ne_zero`, `zetaExt_eq_zetaMap_of_mem_priceDomain`.
- `Papers.arxiv_1012_5836.directionalFiniteDiff`, `tendsto_directionalFiniteDiff_eq_mulVec`.
- `Papers.arxiv_1012_5836.meritLeastSquares`, `partialDeriv_meritLeastSquares_eq`,
  `IsGaussNewtonNormalStep`, `isGaussNewtonNormalStep_iff_mulVec_eq_neg`,
  `gaussNewton_normalMat_l2CondNumber_eq_sq`.

## Source correspondence
- `gnhs.tex`, Section 4.3.4 (lines 308–316):
  `\label{ECSUBSEC:DirectionalFiniteDerivatives}` first-order directional finite-difference limit.
- `othermethods.tex`, Section 5.1 (lines 14–35, 130–179, 204–210):
  Eqn. `\label{VI}`, Proposition `\label{InfinitySolvesVI}`,
  Proposition `\label{SubEquilibriaSolveVI}`, and boundary extension of $\bsym{\zeta}$.
- `othermethods.tex`, Section 5.3 (lines 415–418):
  least-squares merit minimization and Gauss-Newton normal equations.

## Formalization Notes
- `othermethods.tex` (lines 134–157, `InfinitySolvesVI` and
  `SubEquilibriaSolveVI`): boundary vanishing of `(D_k \hat{\pi}_{f(k)})(\vec{p})` at
  `p_k = \varsigma_*` uses `HasDominatedVanishingLambda` (repaired Assumption `LVA`).
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

namespace MixedLogitModel

section VariationalInequality

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Closed box `[0, ς_*]^J` of price vectors `p` with `0 ≤ p_j` and `ENNReal.ofReal (p_j) ≤ ς_*`. -/
def viBox : Set (Fin J → ℝ) :=
  {p | ∀ j, 0 ≤ p j ∧ ENNReal.ofReal (p j) ≤ m.ςStar}

lemma viBox_def :
    m.viBox = {p | ∀ j, 0 ≤ p j ∧ ENNReal.ofReal (p j) ≤ m.ςStar} := rfl

@[simp]
lemma mem_viBox_iff {p : Fin J → ℝ} :
    p ∈ m.viBox ↔ ∀ j, 0 ≤ p j ∧ ENNReal.ofReal (p j) ≤ m.ςStar := Iff.rfl

lemma mem_viBox_iff_of_ne_top (hς : m.ςStar ≠ ⊤) {p : Fin J → ℝ} :
    p ∈ m.viBox ↔ ∀ j, 0 ≤ p j ∧ p j ≤ m.ςStar.toReal := by
  rw [mem_viBox_iff]
  refine forall_congr' fun j ↦ and_congr_right fun _ ↦ ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hς]
  exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg

/-- Variational inequality formulation: `p ∈ [0, ς_*]^J` solves the Stampacchia variational
inequality `GameTheory.IsVariationalInequalitySol` on `[0, ς_*]^J` for `-(\tilde{\nabla}\hat{\pi})`,
equivalently `(\tilde{\nabla}\hat{\pi})(p)ᵀ (p - q) ≥ 0` for all `q ∈ [0, ς_*]^J`. -/
def IsVISolution (p : Fin J → ℝ) : Prop :=
  GameTheory.IsVariationalInequalitySol
    {q : EuclideanSpace ℝ (Fin J) | WithLp.ofLp q ∈ m.viBox}
    (fun q ↦ WithLp.toLp 2 (-m.combinedGrad (WithLp.ofLp q)))
    (WithLp.toLp 2 p)

lemma isVISolution_def (p : Fin J → ℝ) :
    m.IsVISolution p =
      GameTheory.IsVariationalInequalitySol
        {q : EuclideanSpace ℝ (Fin J) | WithLp.ofLp q ∈ m.viBox}
        (fun q ↦ WithLp.toLp 2 (-m.combinedGrad (WithLp.ofLp q)))
        (WithLp.toLp 2 p) := rfl

@[simp]
lemma isVISolution_iff {p : Fin J → ℝ} :
    m.IsVISolution p ↔
      p ∈ m.viBox ∧ ∀ q ∈ m.viBox, 0 ≤ dotProduct (m.combinedGrad p) (p - q) := by
  rw [isVISolution_def, GameTheory.isVariationalInequalitySol_iff]
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h y hy ↦ ?_⟩
  · have hq' := h (WithLp.toLp 2 q) hq
    have heq : inner ℝ (WithLp.toLp 2 (-m.combinedGrad p)) (WithLp.toLp 2 q - WithLp.toLp 2 p) =
        dotProduct (m.combinedGrad p) (p - q) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
      ring
    rwa [heq] at hq'
  · have hy' := h (WithLp.ofLp y) hy
    have heq : inner ℝ (WithLp.toLp 2 (-m.combinedGrad p)) (y - WithLp.toLp 2 p) =
        dotProduct (m.combinedGrad p) (p - WithLp.ofLp y) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
      ring
    rwa [heq]

/-- Every simultaneously stationary price vector in `viBox` solves the variational inequality. -/
theorem isVISolution_of_isSimultaneouslyStationary {p : Fin J → ℝ} (hp : p ∈ m.viBox)
    (hstat : m.IsSimultaneouslyStationary p) : m.IsVISolution p := by
  rw [isVISolution_iff]
  refine ⟨hp, fun q _ ↦ ?_⟩
  rw [m.isSimultaneouslyStationary_iff.mp hstat, zero_dotProduct]

private lemma isOpen_activeSet_real (θ : Θ) : IsOpen {q : ℝ | ENNReal.ofReal q < m.ς θ} :=
  isOpen_Iio.preimage ENNReal.continuous_ofReal

/-- Aggregate choice probability `P_k(p)` vanishes whenever `ς_* ≤ ENNReal.ofReal (p_k)`. -/
theorem choiceProb_eq_zero_of_ςStar_le {k : Fin J} {p : Fin J → ℝ}
    (hk : m.ςStar ≤ ENNReal.ofReal (p k)) : m.choiceProb k p = 0 := by
  rw [choiceProb_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [m.ae_le_ςStar] with θ hθ
  exact m.logitProb_eq_zero_of_notMem_activeSet (not_lt.mpr (hθ.trans hk))

/-- Individual Logit probabilities are invariant to updates of coordinate `k` above `ς(θ)`. -/
theorem logitProb_update_eq_of_ς_le {j k : Fin J} {θ : Θ} {p : Fin J → ℝ} {t₁ t₂ : ℝ}
    (h₁ : m.ς θ ≤ ENNReal.ofReal t₁) (h₂ : m.ς θ ≤ ENNReal.ofReal t₂) :
    m.logitProb j θ (Function.update p k t₁) = m.logitProb j θ (Function.update p k t₂) := by
  have hden : m.denom θ (Function.update p k t₁) = m.denom θ (Function.update p k t₂) := by
    simp only [denom_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [m.expUtil_of_le h₁, m.expUtil_of_le h₂]
    · simp [Function.update_of_ne hik]
  by_cases hjk : j = k
  · subst hjk
    simp [logitProb_def, m.expUtil_of_le h₁, m.expUtil_of_le h₂]
  · simp [logitProb_def, Function.update_of_ne hjk, hden]

/-- Aggregate choice probabilities are invariant to updates of coordinate `k` at or above `ς_*`. -/
theorem choiceProb_update_eq_of_ςStar_le {j k : Fin J} {p : Fin J → ℝ} {t₁ t₂ : ℝ}
    (h₁ : m.ςStar ≤ ENNReal.ofReal t₁) (h₂ : m.ςStar ≤ ENNReal.ofReal t₂) :
    m.choiceProb j (Function.update p k t₁) = m.choiceProb j (Function.update p k t₂) := by
  simp only [choiceProb_def]
  refine integral_congr_ae ?_
  filter_upwards [m.ae_le_ςStar] with θ hθ
  exact m.logitProb_update_eq_of_ς_le (hθ.trans h₁) (hθ.trans h₂)

private lemma abs_logitDeriv_le_psiDom {j k : Fin J} {θ : Θ} {r : Fin J → ℝ}
    (hact : θ ∈ m.activeSet (r k)) :
    |deriv (m.w k θ) (r k) * m.logitProb k θ r *
      ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ r)| ≤ m.psiDom k θ (r k) := by
  rw [m.psiDom_of_lt (m.mem_activeSet_iff.mp hact), abs_mul, abs_mul,
    abs_of_nonneg (m.logitProb_nonneg k θ r)]
  have hdiff : |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ r| ≤ 1 := by
    have h0 := m.logitProb_nonneg j θ r; have h1 := m.logitProb_le_one j θ r
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hprob : m.logitProb k θ r ≤
      m.expUtil k θ (r k) / (Real.exp (m.ϑ θ) + m.expUtil k θ (r k)) := by
    rw [logitProb_def]
    refine div_le_div_of_nonneg_left (m.expUtil_nonneg k θ (r k))
      (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg k θ (r k))) ?_
    rw [denom_def]
    linarith [Finset.single_le_sum (fun i _ ↦ m.expUtil_nonneg i θ (r i)) (Finset.mem_univ k)]
  have hmid : 0 ≤ |deriv (m.w k θ) (r k)| *
      (m.expUtil k θ (r k) / (Real.exp (m.ϑ θ) + m.expUtil k θ (r k))) :=
    mul_nonneg (abs_nonneg _) (div_nonneg (m.expUtil_nonneg k θ (r k))
      (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg k θ (r k))).le)
  calc |deriv (m.w k θ) (r k)| * m.logitProb k θ r *
        |(if j = k then (1 : ℝ) else 0) - m.logitProb j θ r|
      ≤ (|deriv (m.w k θ) (r k)| *
          (m.expUtil k θ (r k) / (Real.exp (m.ϑ θ) + m.expUtil k θ (r k)))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprob (abs_nonneg _)) hdiff (abs_nonneg _) hmid
    _ = |deriv (m.w k θ) (r k)| *
          (m.expUtil k θ (r k) / (Real.exp (m.ϑ θ) + m.expUtil k θ (r k))) := mul_one _

/-- Continuity of `q ↦ logitProb j θ (update p k q)` on `[t, ς(θ).toReal]` up to the finite
reservation boundary `ς(θ).toReal`. -/
theorem continuousOn_logitProb_update_Icc {j k : Fin J} {θ : Θ} {p : Fin J → ℝ} {t : ℝ}
    (ht0 : 0 < t) (hς_ne : m.ς θ ≠ ⊤) (hts : t < (m.ς θ).toReal)
    (hw_cd : ContDiffOn ℝ 1 (m.w k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : Tendsto (m.w k θ) (𝓝[<] (m.ς θ).toReal) atBot) :
    ContinuousOn (fun q ↦ m.logitProb j θ (Function.update p k q))
      (Set.Icc t (m.ς θ).toReal) := by
  set s := (m.ς θ).toReal
  have hs_pos : 0 < s := lt_trans ht0 hts
  have hexp_cont : ContinuousOn (m.expUtil k θ) (Set.Icc t s) := by
    intro q hq
    rcases lt_or_eq_of_le hq.2 with hqs | rfl
    · have hq0 : 0 < q := lt_of_lt_of_le ht0 hq.1
      have hq_lt : ENNReal.ofReal q < m.ς θ := by
        rw [← ENNReal.ofReal_toReal hς_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hqs
      have hnhds : {r : ℝ | 0 < r ∧ ENNReal.ofReal r < m.ς θ} ∈ 𝓝 q :=
        (isOpen_Ioi.inter (m.isOpen_activeSet_real θ)).mem_nhds ⟨hq0, hq_lt⟩
      have hw_at : ContinuousAt (m.w k θ) q := hw_cd.continuousOn.continuousAt hnhds
      have hexp_at : ContinuousAt (fun r ↦ Real.exp (m.w k θ r + m.v k θ)) q :=
        Real.continuous_exp.continuousAt.comp (hw_at.add continuousAt_const)
      refine (hexp_at.congr ?_).continuousWithinAt
      filter_upwards [hnhds] with r hr; exact (m.expUtil_of_lt hr.2).symm
    · have hs_le : m.ς θ ≤ ENNReal.ofReal s := by rw [ENNReal.ofReal_toReal hς_ne]
      rw [ContinuousWithinAt, m.expUtil_of_le hs_le]
      have hleft : Tendsto (m.expUtil k θ) (𝓝[<] s) (nhds 0) := by
        have hsum : Tendsto (fun r ↦ m.w k θ r + m.v k θ) (𝓝[<] s) atBot :=
          hw_bot.atBot_add tendsto_const_nhds
        refine (Real.tendsto_exp_atBot.comp hsum).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hs_pos] with r hr
        have hr_lt : ENNReal.ofReal r < m.ς θ := by
          rw [← ENNReal.ofReal_toReal hς_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hr.2
        exact (m.expUtil_of_lt hr_lt).symm
      have hright : Tendsto (m.expUtil k θ) (𝓝[≥] s) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (m.expUtil_of_le (hs_le.trans (ENNReal.ofReal_le_ofReal hr))).symm
      have hboth : Tendsto (m.expUtil k θ) (𝓝 s) (nhds 0) := by
        rw [← nhdsLT_sup_nhdsGE s, tendsto_sup]; exact ⟨hleft, hright⟩
      exact hboth.mono_left nhdsWithin_le_nhds
  have hden_cont : ContinuousOn (fun q ↦ m.denom θ (Function.update p k q)) (Set.Icc t s) := by
    have hfun : (fun q ↦ m.denom θ (Function.update p k q)) = fun q ↦
        (Real.exp (m.ϑ θ) + ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i)) +
          m.expUtil k θ q := by
      ext q
      rw [denom_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hsum : (∑ i ∈ Finset.univ.erase k, m.expUtil i θ (Function.update p k q i)) =
          ∑ i ∈ Finset.univ.erase k, m.expUtil i θ (p i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hsum]; ring
    rw [hfun]; exact continuousOn_const.add hexp_cont
  by_cases hjk : j = k
  · subst hjk
    have hfun : (fun q ↦ m.logitProb j θ (Function.update p j q)) =
        fun q ↦ m.expUtil j θ q / m.denom θ (Function.update p j q) := by
      ext q; simp [logitProb_def]
    rw [hfun]
    exact hexp_cont.div hden_cont fun q _ ↦ (m.denom_pos θ _).ne'
  · have hfun : (fun q ↦ m.logitProb j θ (Function.update p k q)) =
        fun q ↦ m.expUtil j θ (p j) / m.denom θ (Function.update p k q) := by
      ext q; simp [logitProb_def, Function.update_of_ne hjk]
    rw [hfun]
    exact continuousOn_const.div hden_cont fun q _ ↦ (m.denom_pos θ _).ne'

private lemma logitProb_slope_bound_of_lt_ςStar {j k : Fin J} {θ : Θ} {p : Fin J → ℝ} {t : ℝ}
    (hς : m.ςStar ≠ ⊤) (ht0 : 0 < t) (htς : t < m.ςStar.toReal)
    (hθ_pos : 0 < m.ς θ) (hθ_le : m.ς θ ≤ m.ςStar)
    (hw_cd : ContDiffOn ℝ 1 (m.w k θ) {q | 0 < q ∧ ENNReal.ofReal q < m.ς θ})
    (hw_bot : m.ς θ ≠ ⊤ → Tendsto (m.w k θ) (𝓝[<] (m.ς θ).toReal) atBot) :
    ((m.ς θ).toReal ≤ t ∧
      (m.logitProb j θ (Function.update p k t) -
        m.logitProb j θ (Function.update p k m.ςStar.toReal)) / (t - m.ςStar.toReal) = 0) ∨
    (t < (m.ς θ).toReal ∧ ∃ ξ ∈ Set.Ioo t (m.ς θ).toReal,
      |(m.logitProb j θ (Function.update p k t) -
        m.logitProb j θ (Function.update p k m.ςStar.toReal)) / (t - m.ςStar.toReal)| ≤
        m.psiDom k θ ξ) := by
  have hθ_ne : m.ς θ ≠ ⊤ := ne_top_of_le_ne_top hς hθ_le
  set s := (m.ς θ).toReal
  have hs_le_ς : s ≤ m.ςStar.toReal := ENNReal.toReal_mono hς hθ_le
  rcases le_or_gt s t with hst | hts
  · left
    refine ⟨hst, ?_⟩
    have h1 : m.ς θ ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal hθ_ne]; exact ENNReal.ofReal_le_ofReal hst
    have h2 : m.ς θ ≤ ENNReal.ofReal m.ςStar.toReal := by
      rw [ENNReal.ofReal_toReal hς]; exact hθ_le
    rw [m.logitProb_update_eq_of_ς_le h1 h2, sub_self, zero_div]
  · right
    refine ⟨hts, ?_⟩
    have hs_pos : 0 < s := ENNReal.toReal_pos hθ_pos.ne' hθ_ne
    let h : ℝ → ℝ := fun q ↦ m.logitProb j θ (Function.update p k q)
    have hcont : ContinuousOn h (Set.Icc t s) :=
      m.continuousOn_logitProb_update_Icc ht0 hθ_ne hts hw_cd (hw_bot hθ_ne)
    have hderiv : ∀ q ∈ Set.Ioo t s, HasDerivAt h
        (deriv (m.w k θ) q * m.logitProb k θ (Function.update p k q) *
          ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ (Function.update p k q))) q := by
      intro q hq
      have hq0 : 0 < q := lt_trans ht0 hq.1
      have hq_lt : ENNReal.ofReal q < m.ς θ := by
        rw [← ENNReal.ofReal_toReal hθ_ne]; exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hq.2
      have hnhds : {r : ℝ | 0 < r ∧ ENNReal.ofReal r < m.ς θ} ∈ 𝓝 q :=
        (isOpen_Ioi.inter (m.isOpen_activeSet_real θ)).mem_nhds ⟨hq0, hq_lt⟩
      have hw_diff : DifferentiableAt ℝ (m.w k θ) q :=
        (hw_cd.contDiffAt hnhds).differentiableAt one_ne_zero
      have hact : θ ∈ m.activeSet (Function.update p k q k) := by
        simpa [Function.update_self] using hq_lt
      have hw_hd : HasDerivAt (m.w k θ) (deriv (m.w k θ) q) (Function.update p k q k) := by
        rw [Function.update_self]; exact hw_diff.hasDerivAt
      have hd := m.hasDerivAt_logitProb_of_mem_activeSet (j := j) (p := Function.update p k q)
        hact hw_hd
      have hfn : (fun r ↦ m.logitProb j θ (Function.update (Function.update p k q) k r)) = h := by
        ext r; simp [h, Function.update_idem]
      rwa [hfn, Function.update_self] at hd
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope h _ hts hcont hderiv
    refine ⟨ξ, hξ_mem, ?_⟩
    have hs_eq_ς : h s = h m.ςStar.toReal := by
      refine m.logitProb_update_eq_of_ς_le ?_ ?_
      · rw [ENNReal.ofReal_toReal hθ_ne]
      · rw [ENNReal.ofReal_toReal hς]; exact hθ_le
    have hξ_act : θ ∈ m.activeSet (Function.update p k ξ k) := by
      simp only [Function.update_self, mem_activeSet_iff]
      rw [← ENNReal.ofReal_toReal hθ_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hξ_mem.2
    have hpsi_le : |deriv (m.w k θ) ξ * m.logitProb k θ (Function.update p k ξ) *
        ((if j = k then (1 : ℝ) else 0) - m.logitProb j θ (Function.update p k ξ))| ≤
        m.psiDom k θ ξ := by
      simpa [Function.update_self] using m.abs_logitDeriv_le_psiDom (j := j) hξ_act
    change |(h t - h m.ςStar.toReal) / (t - m.ςStar.toReal)| ≤ m.psiDom k θ ξ
    rw [← hs_eq_ς, abs_div, abs_sub_comm (h t) (h s),
      show |t - m.ςStar.toReal| = m.ςStar.toReal - t from
        (abs_of_neg (sub_neg.mpr htς)).trans (neg_sub _ _)]
    have hdiv_le : |h s - h t| / (m.ςStar.toReal - t) ≤ |h s - h t| / (s - t) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr hts) (by linarith)
    have hslope_abs : |h s - h t| / (s - t) = |(h s - h t) / (s - t)| := by
      rw [abs_div, abs_of_pos (sub_pos.mpr hts)]
    exact hdiv_le.trans ((hslope_abs.trans (congrArg abs hξ_eq.symm)).trans_le hpsi_le)

/-- When `ς_* < ∞`, under `IsMixedLogitUtility` and `HasDominatedVanishingLambda`, every choice
probability has zero partial derivative in coordinate `k` at any `p` with `ς_* ≤ p_k`. -/
theorem hasDerivAt_choiceProb_eq_zero_of_ςStar_le (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hlva : m.HasDominatedVanishingLambda) {j k : Fin J} {p : Fin J → ℝ}
    (hk : m.ςStar.toReal ≤ p k) :
    HasDerivAt (fun t ↦ m.choiceProb j (Function.update p k t)) 0 (p k) := by
  have hς_pos : 0 < m.ςStar.toReal := ENNReal.toReal_pos m.ςStar_pos.ne' hς
  rcases lt_or_eq_of_le hk with hgt | heq
  · refine (hasDerivAt_const (p k)
        (m.choiceProb j (Function.update p k m.ςStar.toReal))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    refine m.choiceProb_update_eq_of_ςStar_le ?_ ?_
    · rw [← ENNReal.ofReal_toReal hς]; exact ENNReal.ofReal_le_ofReal ht.le
    · rw [ENNReal.ofReal_toReal hς]
  · rw [← heq, hasDerivAt_iff_tendsto_slope_left_right]
    let F : ℝ → ℝ := fun t ↦ m.choiceProb j (Function.update p k t)
    refine ⟨?_, ?_⟩
    · rw [Filter.tendsto_iff_seq_tendsto]
      intro u hu
      obtain ⟨htend_psi, φ, pBar, hpBar_nn, hpBar_lt, hφ_int, hφ_nn, _, hdom⟩ := hlva k
      have hpBar_lt_real : pBar < m.ςStar.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hς_pos, ENNReal.ofReal_toReal hς]; exact hpBar_lt
      set a := max pBar (m.ςStar.toReal / 2)
      have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hς_pos) (le_max_right _ _)
      have ha_lt : a < m.ςStar.toReal := max_lt hpBar_lt_real (half_lt_self hς_pos)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (Ioo_mem_nhdsLT ha_lt))
      rw [← tendsto_add_atTop_iff_nat N]
      let v : ℕ → ℝ := fun n ↦ u (n + N)
      have hv_mem : ∀ n, v n ∈ Set.Ioo a m.ςStar.toReal := fun n ↦ hN (n + N) (Nat.le_add_left N n)
      have hv_tend : Tendsto v atTop (𝓝[<] m.ςStar.toReal) := hu.comp (tendsto_add_atTop_nat N)
      let Q : ℕ → Θ → ℝ := fun n θ ↦
        (m.logitProb j θ (Function.update p k (v n)) -
          m.logitProb j θ (Function.update p k m.ςStar.toReal)) / (v n - m.ςStar.toReal)
      have hQ_meas : ∀ n, AEStronglyMeasurable (Q n) m.μ := fun n ↦
        (((m.integrable_logitProb_of_isMixedLogitUtility hm j _).sub
          (m.integrable_logitProb_of_isMixedLogitUtility hm j _)).div_const _).aestronglyMeasurable
      have hQ_bound : ∀ n, ∀ᵐ θ ∂m.μ, ‖Q n θ‖ ≤ a⁻¹ * φ θ := fun n ↦ by
        filter_upwards [m.ς_pos, m.ae_le_ςStar, (hm.2 k).2, hdom] with θ hθ0 hθle hθw hθdom
        rcases m.logitProb_slope_bound_of_lt_ςStar (j := j) (p := p) hς
            (lt_trans ha_pos (hv_mem n).1) (hv_mem n).2 hθ0 hθle hθw.1 hθw.2.2.2 with
            ⟨_, hzero⟩ | ⟨_, ξ, hξ_mem, hξ_le⟩
        · rw [Real.norm_eq_abs]; dsimp only [Q]; rw [hzero, abs_zero]
          exact mul_nonneg (inv_nonneg.mpr ha_pos.le) (hφ_nn θ)
        · rw [Real.norm_eq_abs]
          have hξ_gt_a : a < ξ := lt_trans (hv_mem n).1 hξ_mem.1
          have hξ_pos : 0 < ξ := lt_trans ha_pos hξ_gt_a
          have hξ_pBar : pBar < ξ := lt_of_le_of_lt (le_max_left _ _) hξ_gt_a
          have hξ_lt_ς : ENNReal.ofReal ξ < m.ςStar := by
            refine lt_of_lt_of_le ?_ hθle
            rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hς hθle)]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hξ_pos hξ_mem.2)).mpr hξ_mem.2
          have hmul := hθdom ξ hξ_pBar hξ_lt_ς
          calc |Q n θ| ≤ m.psiDom k θ ξ := hξ_le
            _ ≤ ξ⁻¹ * φ θ := by
                rw [inv_mul_eq_div, le_div_iff₀ hξ_pos, mul_comm]; exact hmul
            _ ≤ a⁻¹ * φ θ :=
                mul_le_mul_of_nonneg_right (inv_anti₀ ha_pos hξ_gt_a.le) (hφ_nn θ)
      have hQ_ae : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ Q n θ) atTop (nhds 0) := by
        filter_upwards [m.ς_pos, m.ae_le_ςStar, (hm.2 k).2, htend_psi] with θ hθ0 hθle hθw hθpsi
        have hθ_ne : m.ς θ ≠ ⊤ := ne_top_of_le_ne_top hς hθle
        rcases lt_or_eq_of_le (ENNReal.toReal_mono hς hθle) with hlt | hs_eq
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [(hv_tend.mono_right nhdsWithin_le_nhds).eventually
            (eventually_gt_nhds hlt)] with n hn
          rcases m.logitProb_slope_bound_of_lt_ςStar (j := j) (p := p) hς
              (lt_trans ha_pos (hv_mem n).1) (hv_mem n).2 hθ0 hθle hθw.1 hθw.2.2.2 with
              ⟨_, hzero⟩ | ⟨hts, _⟩
          · exact hzero.symm
          · exact absurd hts hn.le.not_gt
        · rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop]
          intro ε hε
          have hpsi_zero : Tendsto (m.psiDom k θ) (𝓝[<] m.ςStar.toReal) (nhds 0) := by
            have h1 := hθpsi.2 hθ_ne
            rw [hs_eq] at h1
            have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[<] m.ςStar.toReal)
                (nhds m.ςStar.toReal⁻¹) :=
              (continuousAt_inv₀ hς_pos.ne').continuousWithinAt
            have hprod := hinv.mul h1
            rw [mul_zero] at hprod
            refine hprod.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hς_pos] with q hq
            rw [inv_mul_cancel_left₀ hq.1.ne']
          obtain ⟨b, hb_lt, hb_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
            (hpsi_zero.eventually (Metric.ball_mem_nhds 0 hε))
          obtain ⟨M, hM⟩ := eventually_atTop.mp (hv_tend (Ioo_mem_nhdsLT hb_lt))
          refine ⟨M, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero]
          dsimp only [Function.comp_apply]
          rw [abs_abs]
          rcases m.logitProb_slope_bound_of_lt_ςStar (j := j) (p := p) hς
              (lt_trans ha_pos (hv_mem n).1) (hv_mem n).2 hθ0 hθle hθw.1 hθw.2.2.2 with
              ⟨_, hzero⟩ | ⟨_, ξ, hξ_mem, hξ_le⟩
          · dsimp only [Q]; rw [hzero, abs_zero]; exact hε
          · have hξ_in : ξ ∈ Set.Ioo b m.ςStar.toReal :=
              ⟨lt_trans (hM n hn).1 hξ_mem.1, hs_eq ▸ hξ_mem.2⟩
            have hball : dist (m.psiDom k θ ξ) 0 < ε := hb_sub hξ_in
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (m.psiDom_nonneg k θ ξ)] at hball
            exact lt_of_le_of_lt hξ_le hball
      have hint_tend := tendsto_integral_of_dominated_convergence (fun θ ↦ a⁻¹ * φ θ)
        hQ_meas (hφ_int.const_mul a⁻¹) hQ_bound hQ_ae
      simp only [integral_zero] at hint_tend
      refine hint_tend.congr fun n ↦ ?_
      change ∫ θ, Q n θ ∂m.μ = slope F m.ςStar.toReal (v n)
      dsimp only [Q, F]
      rw [slope_def_field, choiceProb_def, choiceProb_def,
        ← integral_sub (m.integrable_logitProb_of_isMixedLogitUtility hm j _)
          (m.integrable_logitProb_of_isMixedLogitUtility hm j _), integral_div]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (0 : ℝ) = slope F m.ςStar.toReal t
      dsimp only [F]
      rw [slope_def_field]
      have hsame : m.choiceProb j (Function.update p k t) =
          m.choiceProb j (Function.update p k m.ςStar.toReal) := by
        refine m.choiceProb_update_eq_of_ςStar_le ?_ ?_
        · rw [← ENNReal.ofReal_toReal hς]; exact ENNReal.ofReal_le_ofReal ht.le
        · rw [ENNReal.ofReal_toReal hς]
      rw [hsame, sub_self, zero_div]

/-- When `ς_* < ∞`, under `IsMixedLogitUtility` and `HasDominatedVanishingLambda`, the `k`-th
component of the combined profit gradient vanishes whenever `ς_* ≤ p_k`. -/
theorem combinedGrad_apply_eq_zero_of_ςStar_le (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hlva : m.HasDominatedVanishingLambda) {k : Fin J} {p : Fin J → ℝ}
    (hk : m.ςStar.toReal ≤ p k) : m.combinedGrad p k = 0 := by
  rw [combinedGrad_apply, partialDeriv_def]
  have hd := m.hasDerivAt_profit_of_hasDerivAt_choiceProb (f := m.firm k) (k := k) (p := p)
    (d := fun _ ↦ 0) rfl fun j _ ↦ m.hasDerivAt_choiceProb_eq_zero_of_ςStar_le hς hm hlva hk
  have hk_enn : m.ςStar ≤ ENNReal.ofReal (p k) := by
    rw [← ENNReal.ofReal_toReal hς]; exact ENNReal.ofReal_le_ofReal hk
  simp only [zero_mul, ite_self, Finset.sum_const_zero, zero_add,
    m.choiceProb_eq_zero_of_ςStar_le hk_enn] at hd
  exact hd.deriv

/-- The boundary price vector `ς_* \mathbf{1}` has zero combined gradient when `ς_* < ∞`. -/
theorem combinedGrad_const_ςStar_eq_zero (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hlva : m.HasDominatedVanishingLambda) :
    m.combinedGrad (fun _ ↦ m.ςStar.toReal) = 0 := by
  ext k
  exact m.combinedGrad_apply_eq_zero_of_ςStar_le hς hm hlva le_rfl

/-- Proposition `InfinitySolvesVI`: when `ς_* < ∞` and `IsMixedLogitUtility` and
`HasDominatedVanishingLambda` hold, `ς_* \mathbf{1}` always solves the variational inequality. -/
theorem infinitySolvesVI (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hlva : m.HasDominatedVanishingLambda) :
    m.IsVISolution (fun _ ↦ m.ςStar.toReal) := by
  refine m.isVISolution_of_isSimultaneouslyStationary ?_ ?_
  · rw [m.mem_viBox_iff_of_ne_top hς]
    exact fun _ ↦ ⟨ENNReal.toReal_nonneg, le_rfl⟩
  · rw [m.isSimultaneouslyStationary_iff]
    exact m.combinedGrad_const_ςStar_eq_zero hς hm hlva

/-- Every firm earns zero profit at `ς_* \mathbf{1}` when `ς_* < ∞`. -/
theorem profit_const_ςStar_eq_zero (hς : m.ςStar ≠ ⊤) (f : Fin F) :
    m.profit f (fun _ ↦ m.ςStar.toReal) = 0 := by
  rw [profit_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have hk : m.ςStar ≤ ENNReal.ofReal m.ςStar.toReal := by rw [ENNReal.ofReal_toReal hς]
    rw [m.choiceProb_eq_zero_of_ςStar_le (k := j) hk, zero_mul]
  · rfl

/-- When `ς_* < ∞` and firm `f` offers a product `j` with `cost j < ς_*`, `ς_* \mathbf{1}` is not
profit-maximizing on `viBox` for firm `f`: deviating on product `j` to `(cost j + ς_*) / 2` yields
strictly positive profit. -/
theorem exists_mem_viBox_profit_gt_const_ςStar (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    {f : Fin F} {j : Fin J} (hf : m.firm j = f) (hc : m.cost j < m.ςStar.toReal) :
    ∃ p ∈ m.viBox, (∀ i, m.firm i ≠ f → p i = m.ςStar.toReal) ∧
      m.profit f (fun _ ↦ m.ςStar.toReal) < m.profit f p := by
  have hς_pos : 0 < m.ςStar.toReal := ENNReal.toReal_pos m.ςStar_pos.ne' hς
  let q : ℝ := (m.cost j + m.ςStar.toReal) / 2
  have hq_gt_c : m.cost j < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := lt_of_le_of_lt (m.cost_nonneg j) hq_gt_c
  have hq_lt_ς : q < m.ςStar.toReal := by dsimp [q]; linarith
  let p : Fin J → ℝ := Function.update (fun _ ↦ m.ςStar.toReal) j q
  refine ⟨p, ?_, fun i hi ↦ ?_, ?_⟩
  · rw [m.mem_viBox_iff_of_ne_top hς]
    intro i
    by_cases hij : i = j
    · subst hij; simp [p, hq_pos.le, hq_lt_ς.le]
    · simp [p, hij, hς_pos.le]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hf)
    simp [p, hij]
  · rw [m.profit_const_ςStar_eq_zero hς f, profit_def, Finset.sum_eq_single j]
    · simp only [hf, ↓reduceIte, p, Function.update_self]
      have hq_dom : (fun _ : Fin J ↦ q) ∈ m.priceDomain := by
        rw [m.mem_priceDomain_iff]
        intro _; rw [← ENNReal.ofReal_toReal hς]
        exact ⟨hq_pos, (ENNReal.ofReal_lt_ofReal_iff hς_pos).mpr hq_lt_ς⟩
      have hact_pos : 0 < m.μ (m.activeSet (p j)) := by
        simpa [p] using m.activeSet_pos_measure_of_mem_priceDomain hq_dom j
      have hint := m.integrable_logitProb_of_isMixedLogitUtility hm j p
      have hcp_pos : 0 < m.choiceProb j p := by
        have hset : 0 < ∫ θ in m.activeSet (p j), m.logitProb j θ p ∂m.μ := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae
            (Eventually.of_forall fun θ ↦ m.logitProb_nonneg j θ p) hint.integrableOn]
          refine lt_of_lt_of_le hact_pos (measure_mono fun θ hθ ↦
            ⟨Function.mem_support.mpr (m.logitProb_pos_of_mem_activeSet hθ).ne', hθ⟩)
        exact lt_of_lt_of_le hset
          (setIntegral_le_integral hint (Eventually.of_forall fun θ ↦ m.logitProb_nonneg j θ p))
      exact mul_pos hcp_pos (sub_pos.mpr hq_gt_c)
    · intro i _ hij
      split_ifs
      · have hi_le : m.ςStar ≤ ENNReal.ofReal (p i) := by
          simp [p, hij, ENNReal.ofReal_toReal hς]
        rw [m.choiceProb_eq_zero_of_ςStar_le hi_le, zero_mul]
      · rfl
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Sub-market `MixedLogitModel` obtained by restricting offered products along an embedding
`e : Fin J' ↪ Fin J`. -/
def subModel {J' : ℕ} (e : Fin J' ↪ Fin J) : MixedLogitModel Θ J' F where
  μ := m.μ
  isProbabilityMeasure := m.isProbabilityMeasure
  firm := fun i ↦ m.firm (e i)
  cost := fun i ↦ m.cost (e i)
  cost_nonneg := fun i ↦ m.cost_nonneg (e i)
  w := fun i ↦ m.w (e i)
  v := fun i ↦ m.v (e i)
  ϑ := m.ϑ
  ς := m.ς
  ς_pos := m.ς_pos

@[simp] lemma subModel_μ {J' : ℕ} (e : Fin J' ↪ Fin J) : (m.subModel e).μ = m.μ := rfl
@[simp] lemma subModel_firm {J' : ℕ} (e : Fin J' ↪ Fin J) (i : Fin J') :
    (m.subModel e).firm i = m.firm (e i) := rfl
@[simp] lemma subModel_cost {J' : ℕ} (e : Fin J' ↪ Fin J) (i : Fin J') :
    (m.subModel e).cost i = m.cost (e i) := rfl
@[simp] lemma subModel_w {J' : ℕ} (e : Fin J' ↪ Fin J) (i : Fin J') :
    (m.subModel e).w i = m.w (e i) := rfl
@[simp] lemma subModel_v {J' : ℕ} (e : Fin J' ↪ Fin J) (i : Fin J') :
    (m.subModel e).v i = m.v (e i) := rfl
@[simp] lemma subModel_ϑ {J' : ℕ} (e : Fin J' ↪ Fin J) : (m.subModel e).ϑ = m.ϑ := rfl
@[simp] lemma subModel_ς {J' : ℕ} (e : Fin J' ↪ Fin J) : (m.subModel e).ς = m.ς := rfl
@[simp] lemma subModel_ςStar {J' : ℕ} (e : Fin J' ↪ Fin J) : (m.subModel e).ςStar = m.ςStar := rfl

/-- Lift a sub-market price vector `pSub : Fin J' → ℝ` to `Fin J → ℝ` by assigning `pSub i` to
each retained product `e i` and `ς_*` to all excluded products outside `Set.range e`. -/
noncomputable def extendFromSub {J' : ℕ} (e : Fin J' ↪ Fin J) (pSub : Fin J' → ℝ) : Fin J → ℝ :=
  fun k ↦
    @dite ℝ (k ∈ Set.range e) (Classical.propDecidable _)
      (fun hk ↦ pSub (Exists.choose hk))
      (fun _ ↦ m.ςStar.toReal)

lemma extendFromSub_def {J' : ℕ} (e : Fin J' ↪ Fin J) (pSub : Fin J' → ℝ) (k : Fin J) :
    m.extendFromSub e pSub k =
      @dite ℝ (k ∈ Set.range e) (Classical.propDecidable _)
        (fun hk ↦ pSub (Exists.choose hk))
        (fun _ ↦ m.ςStar.toReal) := rfl

@[simp]
lemma extendFromSub_apply_emb {J' : ℕ} (e : Fin J' ↪ Fin J) (pSub : Fin J' → ℝ) (i : Fin J') :
    m.extendFromSub e pSub (e i) = pSub i := by
  have hk : e i ∈ Set.range e := ⟨i, rfl⟩
  simp only [extendFromSub_def, hk, ↓reduceDIte]
  rw [e.injective (Exists.choose_spec hk)]

@[simp]
lemma extendFromSub_apply_of_notMem {J' : ℕ} (e : Fin J' ↪ Fin J) (pSub : Fin J' → ℝ)
    {k : Fin J} (hk : k ∉ Set.range e) :
    m.extendFromSub e pSub k = m.ςStar.toReal := by
  simp [extendFromSub_def, hk]

private lemma update_extendFromSub_emb {J' : ℕ} (e : Fin J' ↪ Fin J) (pSub : Fin J' → ℝ)
    (i : Fin J') (t : ℝ) :
    Function.update (m.extendFromSub e pSub) (e i) t =
      m.extendFromSub e (Function.update pSub i t) := by
  ext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨l, rfl⟩ := hk
    by_cases hli : l = i
    · subst hli; simp
    · have heli : e l ≠ e i := fun h ↦ hli (e.injective h)
      simp [Function.update_of_ne heli, Function.update_of_ne hli]
  · have hkei : k ≠ e i := fun h ↦ hk ⟨i, h.symm⟩
    simp [Function.update_of_ne hkei, hk]

/-- When `ς_* < ∞`, firm profits at `m.extendFromSub e pSub` agree identically with firm profits
in `m.subModel e` at `pSub`. -/
theorem profit_extendFromSub_eq (hς : m.ςStar ≠ ⊤) {J' : ℕ} (e : Fin J' ↪ Fin J)
    (pSub : Fin J' → ℝ) (f : Fin F) :
    m.profit f (m.extendFromSub e pSub) = (m.subModel e).profit f pSub := by
  have hden : ∀ᵐ θ ∂m.μ,
      m.denom θ (m.extendFromSub e pSub) = (m.subModel e).denom θ pSub := by
    filter_upwards [m.ae_le_ςStar] with θ hθ
    rw [denom_def, denom_def, subModel_ϑ]
    congr 1
    classical
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
      Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hact : ENNReal.ofReal (pSub i) < m.ς θ
      · rw [m.expUtil_of_lt (by simpa using hact),
          (m.subModel e).expUtil_of_lt (by simpa using hact)]
        simp
      · rw [m.expUtil_of_le (by simpa using not_lt.mp hact),
          (m.subModel e).expUtil_of_le (by simpa using not_lt.mp hact)]
    · intro k _ hk
      have hnot : k ∉ Set.range e := fun ⟨i, hi⟩ ↦
        hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      have hle : m.ς θ ≤ ENNReal.ofReal (m.extendFromSub e pSub k) := by
        rw [m.extendFromSub_apply_of_notMem e pSub hnot, ENNReal.ofReal_toReal hς]
        exact hθ
      exact m.expUtil_of_le hle
  have hcp_emb : ∀ i : Fin J',
      m.choiceProb (e i) (m.extendFromSub e pSub) = (m.subModel e).choiceProb i pSub := by
    intro i
    rw [choiceProb_def, choiceProb_def, subModel_μ]
    refine integral_congr_ae ?_
    filter_upwards [hden] with θ hθ_den
    rw [logitProb_def, logitProb_def, hθ_den]
    congr 1
    by_cases hact : ENNReal.ofReal (pSub i) < m.ς θ
    · rw [m.expUtil_of_lt (by simpa using hact),
        (m.subModel e).expUtil_of_lt (by simpa using hact)]
      simp
    · rw [m.expUtil_of_le (by simpa using not_lt.mp hact),
        (m.subModel e).expUtil_of_le (by simpa using not_lt.mp hact)]
  classical
  rw [profit_def, profit_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hf_eq : m.firm (e i) = f
    · simp [hf_eq, hcp_emb i]
    · simp [hf_eq]
  · intro k _ hk
    have hnot : k ∉ Set.range e := fun ⟨i, hi⟩ ↦
      hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    split_ifs
    · have hle : m.ςStar ≤ ENNReal.ofReal (m.extendFromSub e pSub k) := by
        rw [m.extendFromSub_apply_of_notMem e pSub hnot, ENNReal.ofReal_toReal hς]
      rw [m.choiceProb_eq_zero_of_ςStar_le hle, zero_mul]
    · rfl

/-- On retained coordinates `e i`, `combinedGrad` of `m.extendFromSub e pSub` agrees with
`combinedGrad` of `m.subModel e` at `pSub`. -/
theorem combinedGrad_extendFromSub_emb (hς : m.ςStar ≠ ⊤) {J' : ℕ} (e : Fin J' ↪ Fin J)
    (pSub : Fin J' → ℝ) (i : Fin J') :
    m.combinedGrad (m.extendFromSub e pSub) (e i) = (m.subModel e).combinedGrad pSub i := by
  simp only [combinedGrad_apply, partialDeriv_def, subModel_firm, extendFromSub_apply_emb]
  congr 1
  ext t
  rw [m.update_extendFromSub_emb e pSub i t, m.profit_extendFromSub_eq hς e]

/-- Proposition `SubEquilibriaSolveVI`: when `ς_* < ∞` and `IsMixedLogitUtility` and
`HasDominatedVanishingLambda` hold, extending any variational inequality solution `pSub` of
`m.subModel e` by `p_k = ς_*` on excluded products solves the full variational inequality. -/
theorem subEquilibriaSolveVI (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (hlva : m.HasDominatedVanishingLambda) {J' : ℕ} (e : Fin J' ↪ Fin J) {pSub : Fin J' → ℝ}
    (hpSub : (m.subModel e).IsVISolution pSub) :
    m.IsVISolution (m.extendFromSub e pSub) := by
  rw [isVISolution_iff] at hpSub ⊢
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [m.mem_viBox_iff_of_ne_top hς]
    have hpSub_box := ((m.subModel e).mem_viBox_iff_of_ne_top hς).mp hpSub.1
    intro k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      simpa using hpSub_box i
    · simp [hk, ENNReal.toReal_nonneg]
  · have hqSub : (fun i ↦ q (e i)) ∈ (m.subModel e).viBox := fun i ↦ hq (e i)
    have hvi := hpSub.2 (fun i ↦ q (e i)) hqSub
    classical
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
      Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
    · convert hvi using 1
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, Pi.sub_apply, m.extendFromSub_apply_emb,
        m.combinedGrad_extendFromSub_emb hς e pSub i]
    · intro k _ hk
      have hnot : k ∉ Set.range e := fun ⟨i, hi⟩ ↦
        hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      have hgrad0 : m.combinedGrad (m.extendFromSub e pSub) k = 0 :=
        m.combinedGrad_apply_eq_zero_of_ςStar_le hς hm hlva
          (by rw [m.extendFromSub_apply_of_notMem e pSub hnot])
      rw [hgrad0, zero_mul]

end VariationalInequality

section ExtendedZetaMap

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Componentwise $\bsym{\zeta}$-markup map $\zeta_k(\vec{p}) = \lambda_k(\vec{p})^{-1}
(\sum_{j : f(j) = f(k)} \gamma_{j,k}(\vec{p})(p_j - c_j) - P_k(\vec{p}))$, agreeing with
`zetaMap` whenever `∀ i, lambdaDiag p i ≠ 0` without requiring invertibility of competitor
entries `λ_j(p)` (`j ≠ k`). -/
noncomputable def zetaComp (p : Fin J → ℝ) : Fin J → ℝ :=
  fun k ↦ (m.lambdaDiag p k)⁻¹ *
    ((∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j) else 0) -
      m.choiceProb k p)

lemma zetaComp_def (p : Fin J → ℝ) :
    m.zetaComp p = fun k ↦ (m.lambdaDiag p k)⁻¹ *
      ((∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j) else 0) -
        m.choiceProb k p) := rfl

@[simp]
lemma zetaComp_apply (p : Fin J → ℝ) (k : Fin J) :
    m.zetaComp p k = (m.lambdaDiag p k)⁻¹ *
      ((∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat p j k * (p j - m.cost j) else 0) -
        m.choiceProb k p) := rfl

/-- When all diagonal scaling entries `lambdaDiag p i` are nonzero, `zetaComp` agrees with
`zetaMap`. -/
theorem zetaComp_eq_zetaMap_of_lambdaDiag_ne_zero {p : Fin J → ℝ}
    (h : ∀ i, m.lambdaDiag p i ≠ 0) : m.zetaComp p = m.zetaMap p := by
  ext k
  rw [zetaComp_apply, m.zetaMap_apply_of_inv h k, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [m.omegaMat_apply_of_inv h k j]
  split_ifs <;> ring

/-- Extended $\bsym{\zeta}$-markup map on `[0, ∞)^J` when `ς_* < ∞`, matching `zetaComp` for
`p_k < ς_*` and taking the left-hand limit `lim_{q ↑ ς_*} ζ_k(update p k q)` for `p_k ≥ ς_*`. -/
noncomputable def zetaExt (p : Fin J → ℝ) : Fin J → ℝ :=
  fun k ↦
    @ite ℝ (ENNReal.ofReal (p k) < m.ςStar) (Classical.propDecidable _)
      (m.zetaComp p k)
      (limUnder (𝓝[<] m.ςStar.toReal) (fun q ↦ m.zetaComp (Function.update p k q) k))

lemma zetaExt_def (p : Fin J → ℝ) :
    m.zetaExt p = fun k ↦
      @ite ℝ (ENNReal.ofReal (p k) < m.ςStar) (Classical.propDecidable _)
        (m.zetaComp p k)
        (limUnder (𝓝[<] m.ςStar.toReal) (fun q ↦ m.zetaComp (Function.update p k q) k)) := rfl

lemma zetaExt_apply_of_lt {p : Fin J → ℝ} {k : Fin J} (hk : ENNReal.ofReal (p k) < m.ςStar) :
    m.zetaExt p k = m.zetaComp p k := by
  simp only [zetaExt_def, hk, ↓reduceIte]

lemma zetaExt_apply_of_le {p : Fin J → ℝ} {k : Fin J} (hk : m.ςStar ≤ ENNReal.ofReal (p k)) :
    m.zetaExt p k =
      limUnder (𝓝[<] m.ςStar.toReal) (fun q ↦ m.zetaComp (Function.update p k q) k) := by
  simp only [zetaExt_def, not_lt.mpr hk, ↓reduceIte]

/-- On the open `priceDomain`, `zetaExt` coincides with `zetaMap` under standing nonsingularity
assumptions. -/
theorem zetaExt_eq_zetaMap_of_mem_priceDomain (hm : m.IsMixedLogitUtility)
    (hl : m.HasLeibnizRuleCondition) (hsneg : m.HasStrictlyNegUtilityDeriv)
    {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.zetaExt p = m.zetaMap p := by
  ext k
  rw [m.zetaExt_apply_of_lt ((m.mem_priceDomain_iff.mp hp k).2),
    m.zetaComp_eq_zetaMap_of_lambdaDiag_ne_zero
      (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)]

end ExtendedZetaMap

end MixedLogitModel

section DirectionalFiniteDifferences

/-- First-order directional finite difference `h⁻¹ • (F (x + h • s) - F x)` approximating
`(DF)(x) s` (`gnhs.tex`, Section 4.3.4 `ECSUBSEC:DirectionalFiniteDerivatives`). -/
noncomputable def directionalFiniteDiff {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ)
    (x s : Fin J → ℝ) (h : ℝ) : Fin J → ℝ :=
  h⁻¹ • (F (x + h • s) - F x)

lemma directionalFiniteDiff_def {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ)
    (x s : Fin J → ℝ) (h : ℝ) :
    directionalFiniteDiff F x s h = h⁻¹ • (F (x + h • s) - F x) := rfl

@[simp]
lemma directionalFiniteDiff_apply {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ)
    (x s : Fin J → ℝ) (h : ℝ) (j : Fin J) :
    directionalFiniteDiff F x s h j = h⁻¹ * (F (x + h • s) j - F x j) := rfl

/-- First-order convergence of `directionalFiniteDiff`: whenever `HasFDerivAt F f' x`,
`directionalFiniteDiff F x s h → f' s` as `h → 0` (`h ≠ 0`), and `f' s` equals the Jacobian-vector
product `(DF(x)) *ᵥ s`. -/
theorem tendsto_directionalFiniteDiff_eq_mulVec {J : ℕ} {F : (Fin J → ℝ) → Fin J → ℝ}
    {f' : (Fin J → ℝ) →L[ℝ] (Fin J → ℝ)} {x : Fin J → ℝ} (hF : HasFDerivAt F f' x)
    (s : Fin J → ℝ) :
    f' s = (Matrix.of fun j l ↦ partialDeriv (fun q ↦ F q j) l x) *ᵥ s ∧
      Tendsto (directionalFiniteDiff F x s) (𝓝[≠] 0) (nhds (f' s)) := by
  have hline : ∀ (v : Fin J → ℝ) (t₀ : ℝ),
      HasDerivAt (fun t : ℝ ↦ x + (t - t₀) • v) v t₀ := fun v t₀ ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ (t - t₀) • v) v t₀ := by
      simpa using ((hasDerivAt_id' t₀).sub_const t₀).smul_const v
    exact hsub.const_add x
  have hFj : ∀ j : Fin J,
      HasFDerivAt (fun q ↦ F q j) ((ContinuousLinearMap.proj (R := ℝ) j).comp f') x :=
    hasFDerivAt_pi.mp hF
  have hpd : ∀ j l : Fin J, partialDeriv (fun q ↦ F q j) l x = f' (Pi.single l 1) j := by
    intro j l
    have hx_eq : x + (x l - x l) • Pi.single l (1 : ℝ) = x := by simp
    have hproj := HasFDerivAt.comp_hasDerivAt (x l)
      (by rw [hx_eq]; exact hFj j) (hline (Pi.single l 1) (x l))
    have hupd : (fun t : ℝ ↦ F (Function.update x l t) j) =
        ((fun q ↦ F q j) ∘ fun t : ℝ ↦ x + (t - x l) • Pi.single l 1) := by
      ext t; dsimp only [Function.comp_apply]; congr 1; ext i
      by_cases hi : i = l
      · subst hi; simp
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [partialDeriv_def, hupd, hproj.deriv]; rfl
  refine ⟨?_, ?_⟩
  · have hs : s = ∑ l : Fin J, s l • Pi.single l 1 := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hs, map_sum]
    ext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply, hpd j]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  · refine tendsto_pi_nhds.mpr fun j ↦ ?_
    have hx0 : x + ((0 : ℝ) - 0) • s = x := by simp
    have hcomp_j := HasFDerivAt.comp_hasDerivAt 0 (by rw [hx0]; exact hFj j) (hline s 0)
    exact hcomp_j.tendsto_slope_zero.congr fun h ↦ by
      simp [directionalFiniteDiff_apply, zero_add, sub_zero]

end DirectionalFiniteDifferences

section GaussNewton

open scoped Matrix.Norms.L2Operator

/-- Least-squares merit function $f(\vec{p}) = \frac{1}{2} \|\vec{F}(\vec{p})\|_2^2 =
\frac{1}{2} \sum_j F_j(\vec{p})^2$ (`othermethods.tex`, Section 5.3). -/
noncomputable def meritLeastSquares {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ) (p : Fin J → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (F p) (F p)

lemma meritLeastSquares_def {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ) (p : Fin J → ℝ) :
    meritLeastSquares F p = (1 / 2 : ℝ) * dotProduct (F p) (F p) := rfl

lemma meritLeastSquares_nonneg {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ) (p : Fin J → ℝ) :
    0 ≤ meritLeastSquares F p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (F p j))

@[simp]
lemma meritLeastSquares_eq_zero_iff {J : ℕ} {F : (Fin J → ℝ) → Fin J → ℝ} {p : Fin J → ℝ} :
    meritLeastSquares F p = 0 ↔ F p = 0 := by
  rw [meritLeastSquares_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (F p j))]
  simp [funext_iff]

/-- Coordinate gradient formula for `meritLeastSquares`:
`(D_k f)(p) = ((DF(p))ᵀ *ᵥ F(p))_k`. -/
theorem partialDeriv_meritLeastSquares_eq {J : ℕ} (F : (Fin J → ℝ) → Fin J → ℝ)
    (p : Fin J → ℝ) (k : Fin J)
    (hdiff : ∀ j : Fin J, DifferentiableAt ℝ (fun t ↦ F (Function.update p k t) j) (p k)) :
    partialDeriv (meritLeastSquares F) k p =
      ((Matrix.of fun j l ↦ partialDeriv (fun q ↦ F q j) l p)ᵀ *ᵥ F p) k := by
  rw [partialDeriv_def]
  have hfun : (fun t ↦ meritLeastSquares F (Function.update p k t)) = fun t ↦
      (1 / 2 : ℝ) * ∑ j : Fin J, F (Function.update p k t) j * F (Function.update p k t) j := by
    ext t; simp [meritLeastSquares_def, dotProduct]
  rw [hfun]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      HasDerivAt (fun t ↦ F (Function.update p k t) j * F (Function.update p k t) j)
        (2 * F p j * partialDeriv (fun q ↦ F q j) k p) (p k) := by
    intro j _
    have hd := (hdiff j).hasDerivAt.fun_mul (hdiff j).hasDerivAt
    rw [Function.update_eq_self] at hd
    refine hd.congr_deriv ?_
    rw [partialDeriv_def]; ring
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  rw [hsum.deriv]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetric Gauss-Newton normal equation `(DFᵀ * DF) *ᵥ s = -(DFᵀ *ᵥ Fp)` (`othermethods.tex`,
Section 5.3). -/
def IsGaussNewtonNormalStep {J : ℕ} (DF : Matrix (Fin J) (Fin J) ℝ) (Fp s : Fin J → ℝ) : Prop :=
  (DFᵀ * DF) *ᵥ s = -(DFᵀ *ᵥ Fp)

lemma isGaussNewtonNormalStep_def {J : ℕ} (DF : Matrix (Fin J) (Fin J) ℝ) (Fp s : Fin J → ℝ) :
    IsGaussNewtonNormalStep DF Fp s = ((DFᵀ * DF) *ᵥ s = -(DFᵀ *ᵥ Fp)) := rfl

@[simp]
lemma isGaussNewtonNormalStep_iff {J : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ} {Fp s : Fin J → ℝ} :
    IsGaussNewtonNormalStep DF Fp s ↔ (DFᵀ * DF) *ᵥ s = -(DFᵀ *ᵥ Fp) := Iff.rfl

/-- Symmetry of the Gauss-Newton normal matrix `DFᵀ * DF` and equivalence with the standard Newton
system `DF *ᵥ s = -Fp` whenever `DF` is nonsingular. -/
theorem isGaussNewtonNormalStep_iff_mulVec_eq_neg {J : ℕ} {DF : Matrix (Fin J) (Fin J) ℝ}
    (hDF : IsUnit DF) (Fp s : Fin J → ℝ) :
    (DFᵀ * DF)ᵀ = DFᵀ * DF ∧
      (IsGaussNewtonNormalStep DF Fp s ↔ DF *ᵥ s = -Fp) := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], ?_⟩
  rw [isGaussNewtonNormalStep_iff]
  constructor
  · intro hgn
    have hdetT : IsUnit DFᵀ.det := by
      rw [Matrix.det_transpose]; exact DF.isUnit_iff_isUnit_det.mp hDF
    have hmul : (DFᵀ)⁻¹ *ᵥ ((DFᵀ * DF) *ᵥ s) = (DFᵀ)⁻¹ *ᵥ (-(DFᵀ *ᵥ Fp)) :=
      congrArg ((DFᵀ)⁻¹ *ᵥ ·) hgn
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT,
      Matrix.one_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec] at hmul
  · intro hnewt
    rw [← Matrix.mulVec_mulVec, hnewt, Matrix.mulVec_neg]

/-- Exact squaring of the Euclidean condition number in the Gauss-Newton normal matrix:
`(DFᵀ * DF).l2CondNumber = DF.l2CondNumber ^ 2`, and `DF.l2CondNumber ≤ (DFᵀ * DF).l2CondNumber`
whenever `IsUnit DF` and `0 < J`. -/
theorem gaussNewton_normalMat_l2CondNumber_eq_sq {J : ℕ} (DF : Matrix (Fin J) (Fin J) ℝ) :
    (DFᵀ * DF).l2CondNumber = DF.l2CondNumber ^ 2 ∧
      (0 < J → IsUnit DF → DF.l2CondNumber ≤ (DFᵀ * DF).l2CondNumber) := by
  have hsq : (DFᵀ * DF).l2CondNumber = DF.l2CondNumber ^ 2 := by
    by_cases hDF : IsUnit DF
    · have hdet : IsUnit DF.det := DF.isUnit_iff_isUnit_det.mp hDF
      have hdetT : IsUnit DFᵀ.det := by rw [Matrix.det_transpose]; exact hdet
      have hstar : DFᵀ = star DF := by ext i j; simp
      have hnorm1 : ‖DFᵀ * DF‖ = ‖DF‖ ^ 2 := by
        rw [hstar, CStarRing.norm_star_mul_self, sq]
      have hinv_eq : (DFᵀ * DF)⁻¹ = DF⁻¹ * star (DF⁻¹) := by
        have hleft : (DF⁻¹ * (DFᵀ)⁻¹) * (DFᵀ * DF) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (DFᵀ)⁻¹, Matrix.nonsing_inv_mul _ hdetT,
            Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
        rw [Matrix.inv_eq_left_inv hleft]
        congr 1
        have hT : (DF⁻¹)ᵀ * DFᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
        rw [Matrix.inv_eq_left_inv hT]
        ext i j; simp
      have hnorm2 : ‖(DFᵀ * DF)⁻¹‖ = ‖DF⁻¹‖ ^ 2 := by
        rw [hinv_eq, CStarRing.norm_self_mul_star, sq]
      rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hnorm1, hnorm2, mul_pow]
    · have hdet0 : DF.det = 0 := by
        by_contra hne; exact hDF (DF.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
      have hdet_prod : (DFᵀ * DF).det = 0 := by
        rw [Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul]
      rw [Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet_prod,
        Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet0, zero_pow two_ne_zero]
  refine ⟨hsq, fun hJ hDF ↦ ?_⟩
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hge1 : 1 ≤ DF.l2CondNumber := Matrix.one_le_l2CondNumber hDF
  rw [hsq]; nlinarith

end GaussNewton

end Papers.arxiv_1012_5836
end
