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

public import Papers.arxiv_1012_5836.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Domain Openness, Bounded/Vanishing Profits, and Simultaneous Stationarity

Formalization of Sections 2.3–2.4 of Morrow & Skerlos (`arXiv:1012.5836v1`, `framework.tex`):
openness of `priceDomain`, boundedness of profits under `HasBoundedProfitsAssump`,
tail-vanishing of profits (`profit_tendsto_zero_of_ςStar_lt_top` and
`profit_tendsto_zero_of_hasVanishingProfitsTail`), neighborhood-uniform profit bounds, and the
Simultaneous Stationarity Condition (`SSCProp`).

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.isOpen_priceDomain`, `mem_priceDomain_update`.
- `Papers.arxiv_1012_5836.MixedLogitModel.profit_bounded_of_hasBoundedProfitsAssump`,
  `profit_tendsto_zero_of_ςStar_lt_top`, `profit_tendsto_zero_of_hasVanishingProfitsTail`,
  `exists_norm_profit_lt_of_ςStar_eq_top`, `exists_norm_profit_lt_of_ςStar_ne_top`.
- `Papers.arxiv_1012_5836.MixedLogitModel.hasDerivAt_profit_of_hasDerivAt_choiceProb`,
  `partialDeriv_profit_eq`, `combinedGrad_eq_intraFirmJac_transpose_mulVec_add`,
  `isSimultaneouslyStationary_of_isLocalEquilibrium`.

## Source correspondence
- `framework.tex`, Section 2.3–2.4 (lines 350–545):
  `BoundedProfitsAssump` and `SSCProp`.

## Formalization Notes
- `framework.tex` (lines 350–414, `BoundedProfitsAssump`):
  when $\varsigma_* = \infty$, $\sup_p p\mu(\bar{p}_j > p) < \infty$ bounds profits, while
  vanishing profits require the repaired tail decay $p\mu(\bar{p}_j > p) \to 0$
  (`HasVanishingProfitsTail`). For $\varsigma_* < \infty$, `IsMixedLogitUtility` alone suffices.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836
namespace MixedLogitModel

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section DomainHelpers
/-- Openness of `(0, r)` in `ℝ` for any extended nonnegative bound `r : ℝ≥0∞`. -/
lemma isOpen_priceInterval (r : ℝ≥0∞) :
    IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < r} := by
  by_cases hr : r = ⊤
  · subst hr; have hset : {q : ℝ | 0 < q ∧ ENNReal.ofReal q < ⊤} = Set.Ioi 0 := by
      ext q; simp [ENNReal.ofReal_lt_top]
    rw [hset]; exact isOpen_Ioi
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
      have hset : {q : ℝ | 0 < q ∧ ENNReal.ofReal q < r} = Set.Ioo 0 r.toReal := by
        ext q; rw [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]; intro _
        rw [← ENNReal.ofReal_lt_ofReal_iff hr_pos, ENNReal.ofReal_toReal hr]
      rw [hset]; exact isOpen_Ioo
variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- The open price domain `(0, ς_*)^J` is open in `Fin J → ℝ`. -/
lemma isOpen_priceDomain : IsOpen m.priceDomain := by
  have hpi : m.priceDomain =
      Set.pi Set.univ fun _ : Fin J ↦ {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} := by
    ext p; simp [priceDomain_def]
  rw [hpi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_priceInterval m.ςStar

/-- Updating one coordinate of `p ∈ priceDomain` within `(0, ς_*)` stays in `priceDomain`. -/
lemma mem_priceDomain_update {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) (k : Fin J)
    {q : ℝ} (hq0 : 0 < q) (hqς : ENNReal.ofReal q < m.ςStar) :
    Function.update p k q ∈ m.priceDomain := by
  rw [m.mem_priceDomain_iff] at hp ⊢; intro j; by_cases hjk : j = k
  · subst hjk; simpa using ⟨hq0, hqς⟩
  · simpa [Function.update_of_ne hjk] using hp j
end DomainHelpers

section BoundedAndVanishingProfits
variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)
/-- Single-product logit upper bound `exp(u_j(θ, q)) / (exp(ϑ(θ)) + exp(u_j(θ, q)))`. -/
noncomputable def singleLogitUpper (j : Fin J) (θ : Θ) (q : ℝ) : ℝ :=
  m.expUtil j θ q / (Real.exp (m.ϑ θ) + m.expUtil j θ q)
lemma singleLogitUpper_def (j : Fin J) (θ : Θ) (q : ℝ) :
    m.singleLogitUpper j θ q = m.expUtil j θ q / (Real.exp (m.ϑ θ) + m.expUtil j θ q) := rfl
private lemma singleLogitUpper_nonneg (j : Fin J) (θ : Θ) (q : ℝ) :
    0 ≤ m.singleLogitUpper j θ q := div_nonneg (m.expUtil_nonneg j θ q)
  (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg j θ q)).le
private lemma singleLogitUpper_le_one (j : Fin J) (θ : Θ) (q : ℝ) :
    m.singleLogitUpper j θ q ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg j θ q))).mpr
    (by linarith [Real.exp_pos (m.ϑ θ)])
private lemma singleLogitUpper_le_exp_sub (j : Fin J) (θ : Θ) (q : ℝ)
    (hq : ENNReal.ofReal q < m.ς θ) :
    m.singleLogitUpper j θ q ≤ Real.exp (m.w j θ q + m.v j θ - m.ϑ θ) := by
  rw [singleLogitUpper, m.expUtil_of_lt hq]
  have hden : Real.exp (m.ϑ θ) ≤ Real.exp (m.ϑ θ) + Real.exp (m.w j θ q + m.v j θ) := by
    linarith [Real.exp_pos (m.w j θ q + m.v j θ)]
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden).trans_eq
    (by rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← sub_eq_add_neg])
/-- Pointwise bound `P_j^L(θ, p) ≤ singleLogitUpper j θ (p j)`. -/
lemma logitProb_le_singleLogitUpper (j : Fin J) (θ : Θ) (p : Fin J → ℝ) :
    m.logitProb j θ p ≤ m.singleLogitUpper j θ (p j) := by
  rw [logitProb_def, singleLogitUpper]
  refine div_le_div_of_nonneg_left (m.expUtil_nonneg j θ (p j))
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg j θ (p j))) ?_
  rw [denom_def]; linarith [Finset.single_le_sum (fun k _ ↦ m.expUtil_nonneg k θ (p k))
    (Finset.mem_univ j)]
private lemma integrable_singleLogitUpper (hm : m.IsMixedLogitUtility) (j : Fin J) (q : ℝ) :
    Integrable (fun θ ↦ m.singleLogitUpper j θ q) m.μ := by
  set p₀ : Fin J → ℝ := Function.update (fun _ : Fin J ↦ (0 : ℝ)) j q
  have heq : (fun θ ↦ m.singleLogitUpper j θ q) =
      fun θ ↦ m.logitProb j θ p₀ / (1 - ∑ k ∈ Finset.univ.erase j, m.logitProb k θ p₀) := by
    ext θ; have hden_pos := m.denom_pos θ p₀
    have hadd := Finset.sum_erase_add (s := Finset.univ)
      (f := fun k ↦ m.logitProb k θ p₀) (Finset.mem_univ j)
    have hsum : 1 - ∑ k ∈ Finset.univ.erase j, m.logitProb k θ p₀ =
        (Real.exp (m.ϑ θ) + m.expUtil j θ q) / m.denom θ p₀ := by
      have hdiff : 1 - ∑ k ∈ Finset.univ.erase j, m.logitProb k θ p₀ =
          (1 - ∑ k : Fin J, m.logitProb k θ p₀) + m.logitProb j θ p₀ := by linarith
      rw [hdiff, m.sum_logitProb_eq_one_sub, sub_sub_cancel, m.logitProb_def]
      simp only [p₀, Function.update_self]; rw [add_div]
    rw [hsum, m.logitProb_def]; simp only [p₀, Function.update_self, singleLogitUpper]
    rw [div_div_div_cancel_right₀ hden_pos.ne']
  have hmeas : AEStronglyMeasurable (fun θ ↦ m.singleLogitUpper j θ q) m.μ := by
    rw [heq]; exact (aestronglyMeasurable_logitProb hm j p₀).div₀ (aestronglyMeasurable_const.sub
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ aestronglyMeasurable_logitProb hm k p₀))
  exact Integrable.of_bound hmeas 1 (Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (m.singleLogitUpper_nonneg j θ q)]
    exact m.singleLogitUpper_le_one j θ q)
private lemma singleLogitUpper_mul_le_one_of_bound {j : Fin J} {r : Θ → ℝ} {pBar : Θ → ℝ}
    (hr : ∀ θ, 1 < r θ)
    (hbound : ∀ᵐ θ ∂m.μ, ∀ q : ℝ, pBar θ ≤ q → 0 < q → ENNReal.ofReal q < m.ς θ →
      m.w j θ q + m.v j θ ≤ -(r θ) * Real.log q + m.ϑ θ) {q : ℝ} (hq1 : 1 ≤ q) :
    ∀ᵐ θ ∂m.μ, pBar θ ≤ q → q * m.singleLogitUpper j θ q ≤ 1 := by
  filter_upwards [hbound] with θ hθ hqp; by_cases hact : ENNReal.ofReal q < m.ς θ
  · have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hw : m.w j θ q + m.v j θ - m.ϑ θ ≤ -Real.log q := by
      have h1 := hθ q hqp hq0 hact
      have h2 := mul_le_mul_of_nonneg_right (neg_le_neg (hr θ).le) (Real.log_nonneg hq1); linarith
    have hexp : m.singleLogitUpper j θ q ≤ q⁻¹ := (m.singleLogitUpper_le_exp_sub j θ q hact).trans
      ((Real.exp_le_exp.mpr hw).trans_eq (by rw [Real.exp_neg, Real.exp_log hq0]))
    exact (mul_le_mul_of_nonneg_left hexp hq0.le).trans_eq (mul_inv_cancel₀ hq0.ne')
  · rw [singleLogitUpper, m.expUtil_of_le (not_lt.mp hact), zero_div, mul_zero]; exact zero_le_one

/-- Under Assumption 2.1 (`IsMixedLogitUtility`) and Assumption 2.2 (`HasBoundedProfitsAssump`),
every firm's expected profit is bounded on `(0, ς_*)^J`. -/
theorem profit_bounded_of_hasBoundedProfitsAssump (hm : m.IsMixedLogitUtility)
    (hbp : m.HasBoundedProfitsAssump) (f : Fin F) :
    ∃ B : ℝ, ∀ p ∈ m.priceDomain, |m.profit f p| ≤ B := by
  have hterm : ∀ j : Fin J, ∃ B_j : ℝ, ∀ p ∈ m.priceDomain,
      |m.choiceProb j p * (p j - m.cost j)| ≤ B_j := fun j ↦ by
    obtain ⟨r, pBar, hm_pBar, hr, _, ⟨C, hC⟩, hbound⟩ := hbp j
    refine ⟨max 1 (max C 0 + 1) + m.cost j, fun p hp ↦ ?_⟩
    have hq_pos : 0 < p j := ((m.mem_priceDomain_iff.mp hp) j).1
    have hq_lt : ENNReal.ofReal (p j) < m.ςStar := ((m.mem_priceDomain_iff.mp hp) j).2
    have hprod_le : p j * m.choiceProb j p ≤ max 1 (max C 0 + 1) := by
      by_cases hq1 : p j ≤ 1
      · exact (mul_le_mul hq1 (m.choiceProb_le_one j p) (m.choiceProb_nonneg j p)
          zero_le_one).trans (by rw [one_mul]; exact le_max_left _ _)
      · have hq1' : 1 ≤ p j := (not_le.mp hq1).le
        let A : Set Θ := {θ | p j < pBar θ}
        have hAm : MeasurableSet A := measurableSet_lt measurable_const hm_pBar
        have hint := m.integrable_singleLogitUpper hm j (p j)
        have hI1 : p j * ∫ θ in A, m.singleLogitUpper j θ (p j) ∂m.μ ≤ max C 0 := by
          have hle1 : ∫ θ in A, m.singleLogitUpper j θ (p j) ∂m.μ ≤ ∫ _ in A, (1 : ℝ) ∂m.μ :=
            setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top m.μ A))
              hAm fun θ _ ↦ m.singleLogitUpper_le_one j θ (p j)
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle1
          exact ((mul_le_mul_of_nonneg_left hle1 hq_pos.le).trans (hC (p j) hq_pos hq_lt)).trans
            (le_max_left _ _)
        have hI2 : p j * ∫ θ in Aᶜ, m.singleLogitUpper j θ (p j) ∂m.μ ≤ 1 := by
          rw [← integral_const_mul]
          have h_ae : ∀ᵐ θ ∂(m.μ.restrict Aᶜ), p j * m.singleLogitUpper j θ (p j) ≤ 1 := by
            rw [ae_restrict_iff' hAm.compl]
            filter_upwards [m.singleLogitUpper_mul_le_one_of_bound hr hbound hq1'] with θ hθ hm
            exact hθ (not_lt.mp hm)
          have hle2 := integral_mono_ae (hint.integrableOn.const_mul _)
            (integrableOn_const (hs := measure_ne_top m.μ Aᶜ)) h_ae
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle2
          exact hle2.trans (by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := m.μ)))
        have hcp : m.choiceProb j p ≤ ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ := by
          rw [choiceProb_def]
          exact integral_mono (integrable_logitProb_of_isMixedLogitUtility hm j p)
            hint fun θ ↦ m.logitProb_le_singleLogitUpper j θ p
        calc p j * m.choiceProb j p ≤ p j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ :=
              mul_le_mul_of_nonneg_left hcp hq_pos.le
          _ = p j * ∫ θ in A, m.singleLogitUpper j θ (p j) ∂m.μ +
              p j * ∫ θ in Aᶜ, m.singleLogitUpper j θ (p j) ∂m.μ := by
              rw [← integral_add_compl hAm hint, mul_add]
          _ ≤ max C 0 + 1 := add_le_add hI1 hI2
          _ ≤ max 1 (max C 0 + 1) := le_max_right _ _
    calc |m.choiceProb j p * (p j - m.cost j)|
        = m.choiceProb j p * |p j - m.cost j| := by
          rw [abs_mul, abs_of_nonneg (m.choiceProb_nonneg j p)]
      _ ≤ m.choiceProb j p * (p j + m.cost j) := mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [m.cost_nonneg j], by linarith [m.cost_nonneg j]⟩)
          (m.choiceProb_nonneg j p)
      _ = p j * m.choiceProb j p + m.choiceProb j p * m.cost j := by ring
      _ ≤ max 1 (max C 0 + 1) + m.cost j :=
          add_le_add hprod_le (mul_le_of_le_one_left (m.cost_nonneg j) (m.choiceProb_le_one j p))
  choose B hB using hterm
  refine ⟨∑ j : Fin J, B j, fun p hp ↦ ?_⟩
  rw [profit_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs <;> [exact hB j p hp; (rw [abs_zero]; exact (abs_nonneg _).trans (hB j p hp))]

private lemma tendsto_integral_singleLogitUpper_nhdsWithin (hς : m.ςStar ≠ ⊤)
    (hm : m.IsMixedLogitUtility) (j : Fin J) :
    Tendsto (fun q : ℝ ↦ ∫ θ, m.singleLogitUpper j θ q ∂m.μ) (𝓝[<] m.ςStar.toReal) (nhds 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro u hu
  have h_ae : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ m.singleLogitUpper j θ (u n)) atTop (nhds 0) := by
    filter_upwards [m.ς_pos, m.ae_le_ςStar, (hm.2 j).2] with θ _ hθ_le hθ_w
    have hθ_ne_top : m.ς θ ≠ ⊤ := ne_top_of_le_ne_top hς hθ_le
    rcases lt_or_eq_of_le (ENNReal.toReal_mono hς hθ_le) with hlt | heq
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hu.mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds hlt)]
        with n hn
      have hle_ς : m.ς θ ≤ ENNReal.ofReal (u n) := by
        rw [← ENNReal.ofReal_toReal hθ_ne_top]; exact ENNReal.ofReal_le_ofReal hn.le
      rw [singleLogitUpper, m.expUtil_of_le hle_ς, zero_div]
    · have hw := (hθ_w.2.2.2 hθ_ne_top).comp (heq ▸ hu)
      have hexp : Tendsto (fun n ↦ Real.exp (m.w j θ (u n) + m.v j θ - m.ϑ θ)) atTop (nhds 0) := by
        simp_rw [sub_eq_add_neg]; exact Real.tendsto_exp_atBot.comp
          ((hw.atBot_add tendsto_const_nhds).atBot_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
        (fun n ↦ m.singleLogitUpper_nonneg j θ (u n)) fun n ↦ ?_
      by_cases hact : ENNReal.ofReal (u n) < m.ς θ
      · exact m.singleLogitUpper_le_exp_sub j θ (u n) hact
      · rw [singleLogitUpper, m.expUtil_of_le (not_lt.mp hact), zero_div]; exact (Real.exp_pos _).le
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (m.integrable_singleLogitUpper hm j (u n)).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (m.singleLogitUpper_nonneg j θ (u n))]
      exact m.singleLogitUpper_le_one j θ (u n)) h_ae
  simpa [Function.comp_def] using ht

private lemma tendsto_mul_integral_singleLogitUpper_atTop (hς : m.ςStar = ⊤)
    (hm : m.IsMixedLogitUtility) (hv : m.HasVanishingProfitsTail) (j : Fin J) :
    Tendsto (fun q : ℝ ↦ q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ) atTop (nhds 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro u hu
  obtain ⟨r, pBar, hm_pBar, hr, _, htop, _, hbound⟩ := hv j
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (Ici_mem_atTop (1 : ℝ)))
  rw [← tendsto_add_atTop_iff_nat N]; let v : ℕ → ℝ := fun n ↦ u (n + N)
  have hv1 : ∀ n, 1 ≤ v n := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hv_top : Tendsto v atTop atTop := hu.comp (tendsto_add_atTop_nat N)
  let g : ℕ → Θ → ℝ := fun n ↦
    Set.indicator {θ | pBar θ ≤ v n} (fun θ ↦ v n * m.singleLogitUpper j θ (v n))
  have hg_nonneg : ∀ n θ, 0 ≤ g n θ := fun n θ ↦ by
    by_cases hmem : pBar θ ≤ v n
    · have hmem' : θ ∈ {θ | pBar θ ≤ v n} := hmem; simp only [g, Set.indicator_of_mem hmem']
      exact mul_nonneg (lt_of_lt_of_le zero_lt_one (hv1 n)).le (m.singleLogitUpper_nonneg j θ (v n))
    · have hmem' : θ ∉ {θ | pBar θ ≤ v n} := hmem; simp [g, hmem']
  have hg_ae : ∀ᵐ θ ∂m.μ, Tendsto (fun n ↦ g n θ) atTop (nhds 0) := by
    filter_upwards [m.ς_pos, hbound] with θ _ hθ_bound; by_cases hθ_top : m.ς θ = ⊤
    · have hexp_lim : Tendsto (fun n ↦ Real.exp ((1 - r θ) * Real.log (v n))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((Real.tendsto_log_atTop.comp hv_top).const_mul_atTop_of_neg (sub_neg.mpr (hr θ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
        (Eventually.of_forall fun n ↦ hg_nonneg n θ) ?_
      filter_upwards [hv_top.eventually (Ici_mem_atTop (max 1 (pBar θ)))] with n hn
      have hpB : pBar θ ≤ v n := (le_max_right _ _).trans hn
      have hpB' : θ ∈ {θ | pBar θ ≤ v n} := hpB
      have hv0 : 0 < v n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn)
      have hact : ENNReal.ofReal (v n) < m.ς θ := by rw [hθ_top]; exact ENNReal.ofReal_lt_top
      have hw := hθ_bound (v n) hpB hv0 hact; simp only [g, Set.indicator_of_mem hpB']
      calc v n * m.singleLogitUpper j θ (v n)
          ≤ v n * Real.exp (m.w j θ (v n) + m.v j θ - m.ϑ θ) :=
            mul_le_mul_of_nonneg_left (m.singleLogitUpper_le_exp_sub j θ (v n) hact) hv0.le
        _ ≤ v n * Real.exp (-(r θ) * Real.log (v n)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv0.le
        _ = Real.exp (Real.log (v n)) * Real.exp (-(r θ) * Real.log (v n)) := by
            rw [Real.exp_log hv0]
        _ = Real.exp ((1 - r θ) * Real.log (v n)) := by rw [← Real.exp_add]; congr 1; ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv_top.eventually (Ici_mem_atTop (m.ς θ).toReal)] with n hn
      have hle_ς : m.ς θ ≤ ENNReal.ofReal (v n) := by
        rw [← ENNReal.ofReal_toReal hθ_top]; exact ENNReal.ofReal_le_ofReal hn
      by_cases hmem : pBar θ ≤ v n
      · have hmem' : θ ∈ {θ | pBar θ ≤ v n} := hmem
        simp [g, Set.indicator_of_mem hmem', singleLogitUpper, m.expUtil_of_le hle_ς]
      · have hmem' : θ ∉ {θ | pBar θ ≤ v n} := hmem; simp [g, hmem']
  have hI2 : Tendsto (fun n ↦ ∫ θ, g n θ ∂m.μ) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((m.integrable_singleLogitUpper hm j (v n)).aestronglyMeasurable).const_mul
        (v n)).indicator (measurableSet_le hm_pBar measurable_const))
      (integrable_const (1 : ℝ)) (fun n ↦ by
        filter_upwards [m.singleLogitUpper_mul_le_one_of_bound hr hbound (hv1 n)] with θ hθ
        rw [Real.norm_of_nonneg (hg_nonneg n θ)]; by_cases hmem : pBar θ ≤ v n
        · have hmem' : θ ∈ {θ | pBar θ ≤ v n} := hmem
          simp only [g, Set.indicator_of_mem hmem']; exact hθ hmem
        · have hmem' : θ ∉ {θ | pBar θ ≤ v n} := hmem; simp [g, hmem']) hg_ae
  have hI1 : Tendsto (fun n ↦ v n * (m.μ {θ | v n < pBar θ}).toReal) atTop (nhds 0) :=
    (htop hς).comp hv_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hI1.add hI2) (fun n ↦ mul_nonneg (lt_of_lt_of_le zero_lt_one (hv1 n)).le
      (integral_nonneg fun θ ↦ m.singleLogitUpper_nonneg j θ (v n))) fun n ↦ ?_
  dsimp only [Function.comp_def]; let A : Set Θ := {θ | v n < pBar θ}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hm_pBar
  have hint := m.integrable_singleLogitUpper hm j (v n)
  have hpart1 : v n * ∫ θ in A, m.singleLogitUpper j θ (v n) ∂m.μ ≤ v n * (m.μ A).toReal := by
    have hle := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_ne_top m.μ A)) hAm
      fun θ _ ↦ m.singleLogitUpper_le_one j θ (v n)
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle
    exact mul_le_mul_of_nonneg_left hle (lt_of_lt_of_le zero_lt_one (hv1 n)).le
  have hpart2 : v n * ∫ θ in Aᶜ, m.singleLogitUpper j θ (v n) ∂m.μ = ∫ θ, g n θ ∂m.μ := by
    have hAc : Aᶜ = {θ | pBar θ ≤ v n} := by ext θ; simp [A]
    rw [← integral_const_mul, ← integral_indicator hAm.compl, hAc]
  change v n * ∫ θ, m.singleLogitUpper j θ (v n) ∂m.μ ≤ v n * (m.μ A).toReal + ∫ θ, g n θ ∂m.μ
  rw [← integral_add_compl hAm hint, mul_add, hpart2]; exact add_le_add hpart1 le_rfl

private lemma tendsto_integral_singleLogitUpper_atTop (hς : m.ςStar = ⊤)
    (hm : m.IsMixedLogitUtility) (hv : m.HasVanishingProfitsTail) (j : Fin J) :
    Tendsto (fun q : ℝ ↦ ∫ θ, m.singleLogitUpper j θ q ∂m.μ) atTop (nhds 0) := by
  have hprod : Tendsto (fun q : ℝ ↦ q⁻¹ * (q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ))
      atTop (nhds (0 * 0)) :=
    tendsto_inv_atTop_zero.mul (m.tendsto_mul_integral_singleLogitUpper_atTop hς hm hv j)
  rw [mul_zero] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]

private lemma abs_profit_le_sum_upper (hm : m.IsMixedLogitUtility) (f : Fin F)
    (p : Fin J → ℝ) (hp : p ∈ m.priceDomain) :
    |m.profit f p| ≤ ∑ j : Fin J, if m.firm j = f then
        p j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ else 0 := by
  rw [profit_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs
  · have hq0 : 0 < p j := ((m.mem_priceDomain_iff.mp hp) j).1
    have hprob : m.choiceProb j p ≤ ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ := by
      rw [choiceProb_def]; exact integral_mono (integrable_logitProb_of_isMixedLogitUtility hm j p)
        (m.integrable_singleLogitUpper hm j (p j)) fun θ ↦ m.logitProb_le_singleLogitUpper j θ p
    calc |m.choiceProb j p * (p j - m.cost j)|
        = m.choiceProb j p * |p j - m.cost j| := by
          rw [abs_mul, abs_of_nonneg (m.choiceProb_nonneg j p)]
      _ ≤ m.choiceProb j p * (p j + m.cost j) := mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [m.cost_nonneg j], by linarith [m.cost_nonneg j]⟩)
          (m.choiceProb_nonneg j p)
      _ = p j * m.choiceProb j p + m.cost j * m.choiceProb j p := by ring
      _ ≤ p j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ :=
          add_le_add (mul_le_mul_of_nonneg_left hprob hq0.le)
            (mul_le_mul_of_nonneg_left hprob (m.cost_nonneg j))
  · simp

private lemma profit_tendsto_zero_of_term_tendsto (hm : m.IsMixedLogitUtility) {f : Fin F}
    {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (hterm : ∀ j, m.firm j = f → Tendsto (fun n ↦ p n j * ∫ θ, m.singleLogitUpper j θ (p n j) ∂m.μ +
      m.cost j * ∫ θ, m.singleLogitUpper j θ (p n j) ∂m.μ) atTop (nhds 0)) :
    Tendsto (fun n ↦ m.profit f (p n)) atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ ∑ j : Fin J, if m.firm j = f then
      p n j * ∫ θ, m.singleLogitUpper j θ (p n j) ∂m.μ +
        m.cost j * ∫ θ, m.singleLogitUpper j θ (p n j) ∂m.μ else 0) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _ : Fin J, 0 by simp]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    by_cases hj : m.firm j = f <;> [simpa [hj] using hterm j hj; simp [hj]]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ abs_nonneg _) (fun n ↦ m.abs_profit_le_sum_upper hm f (p n) (hp n))

/-- When `ς_* < ∞`, Assumption 2.1 (`IsMixedLogitUtility`) alone implies that firm `f`'s profit
vanishes whenever all its prices approach `ς_*` from below. -/
theorem profit_tendsto_zero_of_ςStar_lt_top (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    {f : Fin F} {p : ℕ → Fin J → ℝ} (hp : ∀ n, p n ∈ m.priceDomain)
    (htend : ∀ j, m.firm j = f → Tendsto (fun n ↦ p n j) atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ m.profit f (p n)) atTop (nhds 0) :=
  m.profit_tendsto_zero_of_term_tendsto hm hp fun j hj ↦ by
    have hI := (m.tendsto_integral_singleLogitUpper_nhdsWithin hς hm j).comp (htend j hj)
    simpa using (((htend j hj).mono_right nhdsWithin_le_nhds).mul hI).add
      (tendsto_const_nhds.mul hI)

/-- Repaired vanishing-profits lemma for arbitrary `ς_* ∈ (0, ∞]` under `IsMixedLogitUtility`
and `HasVanishingProfitsTail`. -/
theorem profit_tendsto_zero_of_hasVanishingProfitsTail (hm : m.IsMixedLogitUtility)
    (hv : m.HasVanishingProfitsTail) {f : Fin F} {p : ℕ → Fin J → ℝ}
    (hp : ∀ n, p n ∈ m.priceDomain)
    (htop : m.ςStar = ⊤ → ∀ j, m.firm j = f → Tendsto (fun n ↦ p n j) atTop atTop)
    (hlt : m.ςStar ≠ ⊤ →
      ∀ j, m.firm j = f → Tendsto (fun n ↦ p n j) atTop (𝓝[<] m.ςStar.toReal)) :
    Tendsto (fun n ↦ m.profit f (p n)) atTop (nhds 0) := by
  by_cases hς : m.ςStar = ⊤
  · exact m.profit_tendsto_zero_of_term_tendsto hm hp fun j hj ↦ by
      have h1 := (m.tendsto_mul_integral_singleLogitUpper_atTop hς hm hv j).comp (htop hς j hj)
      have h2 := (m.tendsto_integral_singleLogitUpper_atTop hς hm hv j).comp (htop hς j hj)
      simpa using h1.add (tendsto_const_nhds.mul h2)
  · exact m.profit_tendsto_zero_of_ςStar_lt_top hς hm hp (hlt hς)

private lemma profit_lt_of_upper_lt (hm : m.IsMixedLogitUtility) (f : Fin F) {p : Fin J → ℝ}
    (hp : p ∈ m.priceDomain) {ε : ℝ} (hε : 0 < ε) (hJ : J ≠ 0)
    (hbound : ∀ j : Fin J, m.firm j = f →
      p j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ +
        m.cost j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ < ε / (J + 1 : ℝ)) :
    |m.profit f p| < ε := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, Finset.mem_univ _⟩
  refine (m.abs_profit_le_sum_upper hm f p hp).trans_lt ?_
  have hlt_sum : (∑ j : Fin J, if m.firm j = f then
        p j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ (p j) ∂m.μ else 0) <
      ∑ _ : Fin J, ε / (J + 1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ by
      split_ifs with hj <;> [exact hbound j hj; exact div_pos hε (by positivity)]
  refine hlt_sum.trans_le ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- Neighborhood-uniform vanishing profits when `ς_* = ∞`. -/
theorem exists_norm_profit_lt_of_ςStar_eq_top (hς : m.ςStar = ⊤) (hm : m.IsMixedLogitUtility)
    (hv : m.HasVanishingProfitsTail) (f : Fin F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ p ∈ m.priceDomain, (∀ j, m.firm j = f → R ≤ p j) → |m.profit f p| < ε := by
  rcases eq_or_ne J 0 with rfl | hJ
  · exact ⟨0, fun p _ _ ↦ by simp [profit_def, hε]⟩
  · have hterm : ∀ j : Fin J, ∃ R_j : ℝ, ∀ q : ℝ, R_j ≤ q →
        q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ q ∂m.μ < ε / (J + 1 : ℝ) := fun j ↦ by
      have hlim : Tendsto (fun q : ℝ ↦ q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ q ∂m.μ) atTop (nhds 0) := by
        simpa using (m.tendsto_mul_integral_singleLogitUpper_atTop hς hm hv j).add
          (tendsto_const_nhds.mul (m.tendsto_integral_singleLogitUpper_atTop hς hm hv j))
      exact eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos hε (by positivity))))
    choose R hR using hterm
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.sup' hne (fun j : Fin J ↦ max (R j) 0), fun p hp hge ↦
      m.profit_lt_of_upper_lt hm f hp hε hJ fun j hj ↦
        hR j (p j) (((le_max_left _ _).trans (Finset.le_sup' (fun i ↦ max (R i) 0)
          (Finset.mem_univ j))).trans (hge j hj))⟩

/-- Neighborhood-uniform vanishing profits when `ς_* < ∞`. -/
theorem exists_norm_profit_lt_of_ςStar_ne_top (hς : m.ςStar ≠ ⊤) (hm : m.IsMixedLogitUtility)
    (f : Fin F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ m.priceDomain,
      (∀ j, m.firm j = f → m.ςStar.toReal - δ < p j) → |m.profit f p| < ε := by
  have hς_pos : 0 < m.ςStar.toReal := ENNReal.toReal_pos m.ςStar_pos.ne' hς
  rcases eq_or_ne J 0 with rfl | hJ
  · exact ⟨1, zero_lt_one, fun p _ _ ↦ by simp [profit_def, hε]⟩
  · have hterm : ∀ j : Fin J, ∃ δ_j : ℝ, 0 < δ_j ∧ ∀ q : ℝ, m.ςStar.toReal - δ_j < q →
        q < m.ςStar.toReal → q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ q ∂m.μ < ε / (J + 1 : ℝ) := fun j ↦ by
      have hI := m.tendsto_integral_singleLogitUpper_nhdsWithin hς hm j
      have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] m.ςStar.toReal) (nhds m.ςStar.toReal) :=
        continuous_id.continuousWithinAt
      have h2 : Tendsto (fun q : ℝ ↦ m.cost j * ∫ θ, m.singleLogitUpper j θ q ∂m.μ)
          (𝓝[<] m.ςStar.toReal) (nhds (m.cost j * 0)) := tendsto_const_nhds.mul hI
      have hlim : Tendsto (fun q : ℝ ↦ q * ∫ θ, m.singleLogitUpper j θ q ∂m.μ +
          m.cost j * ∫ θ, m.singleLogitUpper j θ q ∂m.μ) (𝓝[<] m.ςStar.toReal) (nhds 0) := by
        simpa using (hid.mul hI).add h2
      obtain ⟨a, ha_lt, ha_mem⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hς_pos).mp
        (hlim.eventually (gt_mem_nhds (div_pos hε (by positivity : (0 : ℝ) < J + 1))))
      exact ⟨m.ςStar.toReal - a, sub_pos.mpr ha_lt, fun q hq1 hq2 ↦ ha_mem ⟨by linarith, hq2⟩⟩
    choose δ hδ_pos hδ_lt using hterm
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, Finset.mem_univ _⟩
    let δ₀ : ℝ := Finset.univ.inf' hne δ
    exact ⟨δ₀, (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j, fun p hp hgt ↦
      m.profit_lt_of_upper_lt hm f hp hε hJ fun j hj ↦ by
        have hδj : δ₀ ≤ δ j := Finset.inf'_le δ (Finset.mem_univ j)
        have hpj_lt : p j < m.ςStar.toReal := by
          rw [← ENNReal.ofReal_lt_ofReal_iff hς_pos, ENNReal.ofReal_toReal hς]
          exact ((m.mem_priceDomain_iff.mp hp) j).2
        exact hδ_lt j (p j) (by linarith [hgt j hj]) hpj_lt⟩
end BoundedAndVanishingProfits

section SimultaneousStationarity
variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Differentiating firm `f`'s profit with respect to one of its own prices `p_k`. -/
theorem hasDerivAt_profit_of_hasDerivAt_choiceProb {f : Fin F} {k : Fin J} {p : Fin J → ℝ}
    {d : Fin J → ℝ} (hk : m.firm k = f)
    (hd : ∀ j : Fin J, m.firm j = f →
      HasDerivAt (fun t ↦ m.choiceProb j (Function.update p k t)) (d j) (p k)) :
    HasDerivAt (fun t ↦ m.profit f (Function.update p k t))
      ((∑ j : Fin J, if m.firm j = f then d j * (p j - m.cost j) else 0) +
        m.choiceProb k p) (p k) := by
  have hfun : (fun t ↦ m.profit f (Function.update p k t)) = fun t ↦ ∑ j : Fin J,
      if m.firm j = f then m.choiceProb j (Function.update p k t) *
        (Function.update p k t j - m.cost j) else 0 := by ext t; simp [profit_def]
  rw [hfun]; have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      HasDerivAt (fun t ↦ if m.firm j = f then m.choiceProb j (Function.update p k t) *
        (Function.update p k t j - m.cost j) else 0)
        ((if m.firm j = f then d j * (p j - m.cost j) else 0) +
          (if j = k then m.choiceProb k p else 0)) (p k) := by
    intro j _; by_cases hj : m.firm j = f
    · simp only [hj, ↓reduceIte]; by_cases hjk : j = k
      · subst hjk; have hlin : HasDerivAt (fun t ↦ Function.update p j t j - m.cost j) 1 (p j) := by
          simpa using (hasDerivAt_id (p j)).sub_const (m.cost j)
        simpa [Function.update_self, mul_one] using (hd j hj).fun_mul hlin
      · have hconst : (fun t ↦ Function.update p k t j - m.cost j) = fun _ ↦ p j - m.cost j := by
          ext t; simp [Function.update_of_ne hjk]
        simpa [hjk, hconst] using (hd j hj).mul_const (p j - m.cost j)
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk); simpa [hj, hjk] using hasDerivAt_const (p k) (0 : ℝ)
  convert HasDerivAt.fun_sum hterm using 1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Partial derivative formula `(D_k \hat{\pi}_f)(p) = ∑_{j ∈ J_f} (D_k P_j)(p)(p_j - c_j) + P_k(p)`
for `m.firm k = f`. -/
theorem partialDeriv_profit_eq {f : Fin F} {k : Fin J} {p : Fin J → ℝ} (hk : m.firm k = f)
    (hdiff : ∀ j : Fin J, m.firm j = f →
      DifferentiableAt ℝ (fun t ↦ m.choiceProb j (Function.update p k t)) (p k)) :
    partialDeriv (m.profit f) k p =
      (∑ j : Fin J, if m.firm j = f then
        partialDeriv (m.choiceProb j) k p * (p j - m.cost j) else 0) + m.choiceProb k p := by
  rw [partialDeriv_def]; exact (m.hasDerivAt_profit_of_hasDerivAt_choiceProb hk
    fun j hj ↦ (hdiff j hj).hasDerivAt).deriv

/-- Matrix expression `(\tilde{\nabla}\hat{\pi})(p) = (\tilde{D}P)(p)ᵀ (p - c) + P(p)`. -/
theorem combinedGrad_eq_intraFirmJac_transpose_mulVec_add {p : Fin J → ℝ}
    (hdiff : ∀ j k : Fin J, m.firm j = m.firm k →
      DifferentiableAt ℝ (fun t ↦ m.choiceProb j (Function.update p k t)) (p k)) :
    m.combinedGrad p = (m.intraFirmJac p)ᵀ *ᵥ (p - m.cost) + m.choiceProbVec p := by
  ext k; rw [combinedGrad_apply, m.partialDeriv_profit_eq rfl (fun j hj ↦ hdiff j k hj)]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    intraFirmJac_apply, choiceProbVec_apply, Pi.sub_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

private lemma differentiableAt_update_of_contDiffOn {g : (Fin J → ℝ) → Fin J → ℝ}
    {s : Set (Fin J → ℝ)} (hs : IsOpen s) (hc : ContDiffOn ℝ 1 g s) {p : Fin J → ℝ}
    (hp : p ∈ s) (j k : Fin J) :
    DifferentiableAt ℝ (fun t ↦ g (Function.update p k t) j) (p k) := by
  have hg : DifferentiableAt ℝ g p :=
    (hc.differentiableOn one_ne_zero p hp).differentiableAt (hs.mem_nhds hp)
  have hproj : DifferentiableAt ℝ (fun q : Fin J → ℝ ↦ q j) (g p) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin J) (φ := fun _ ↦ ℝ) j).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun q : Fin J → ℝ ↦ g q j) (Function.update p k (p k)) := by
    rw [Function.update_eq_self]; exact hproj.comp p hg
  exact hcomp.comp (p k) (hasDerivAt_update p k (p k)).differentiableAt

/-- Matrix expression for `combinedGrad` when `choiceProbVec` is `C^1` on `priceDomain`. -/
theorem combinedGrad_eq_intraFirmJac_transpose_mulVec_add_of_contDiffOn
    (hc : ContDiffOn ℝ 1 m.choiceProbVec m.priceDomain) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    m.combinedGrad p = (m.intraFirmJac p)ᵀ *ᵥ (p - m.cost) + m.choiceProbVec p :=
  m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add fun j k _ ↦
    differentiableAt_update_of_contDiffOn m.isOpen_priceDomain hc hp j k

/-- Simultaneous Stationarity Condition (`SSCProp`): every local Bertrand-Nash equilibrium with
coordinate-differentiable choice probabilities is simultaneously stationary and satisfies
`(\tilde{D}P)(p)ᵀ (p - c) + P(p) = 0`. -/
theorem isSimultaneouslyStationary_of_isLocalEquilibrium {p : Fin J → ℝ}
    (heq : m.IsLocalEquilibrium p)
    (hdiff : ∀ j k : Fin J, m.firm j = m.firm k →
      DifferentiableAt ℝ (fun t ↦ m.choiceProb j (Function.update p k t)) (p k)) :
    m.IsSimultaneouslyStationary p ∧
      (m.intraFirmJac p)ᵀ *ᵥ (p - m.cost) + m.choiceProbVec p = 0 := by
  have hstat : m.IsSimultaneouslyStationary p := by
    rw [m.isSimultaneouslyStationary_iff]; ext k; rw [combinedGrad_apply, partialDeriv_def,
      Pi.zero_apply]
    have hcont : Continuous (Function.update p k) := continuous_pi fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using (continuous_id' : Continuous fun t : ℝ ↦ t)
      · simpa [Function.update_of_ne hjk] using (continuous_const : Continuous fun _ : ℝ ↦ p j)
    have htend : Tendsto (Function.update p k) (𝓝 (p k)) (𝓝 p) := by
      have hcat : ContinuousAt (Function.update p k) (p k) := hcont.continuousAt
      rwa [ContinuousAt, Function.update_eq_self] at hcat
    obtain ⟨U, hU_sub, hU_open, hp_U⟩ :=
      mem_nhds_iff.mp (m.isLocalEquilibrium_iff.mp heq (m.firm k)).out
    have hmax : IsLocalMax (fun t : ℝ ↦ m.profit (m.firm k) (Function.update p k t)) (p k) := by
      rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
      refine ⟨(Function.update p k) ⁻¹' U, htend (hU_open.mem_nhds hp_U), fun t ht ↦ ?_⟩
      have hle : m.profit (m.firm k) (fun j ↦ if m.firm j = m.firm k then
          Function.update p k t j else p j) ≤
          m.profit (m.firm k) (fun j ↦ if m.firm j = m.firm k then p j else p j) := hU_sub ht
      have hsame1 : (fun j ↦ if m.firm j = m.firm k then Function.update p k t j else p j) =
          Function.update p k t := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp
        · simp [Function.update_of_ne hjk]
      have hsame2 : (fun j ↦ if m.firm j = m.firm k then p j else p j) = p := by ext j; simp
      rw [hsame1, hsame2] at hle; simpa [Function.update_eq_self] using hle
    exact hmax.deriv_eq_zero
  refine ⟨hstat, ?_⟩; rw [← m.combinedGrad_eq_intraFirmJac_transpose_mulVec_add hdiff]
  exact m.isSimultaneouslyStationary_iff.mp hstat

/-- `C^1`-version of the Simultaneous Stationarity Condition on `priceDomain`. -/
theorem isSimultaneouslyStationary_of_isLocalEquilibrium_of_contDiffOn {p : Fin J → ℝ}
    (heq : m.IsLocalEquilibrium p) (hc : ContDiffOn ℝ 1 m.choiceProbVec m.priceDomain)
    (hp : p ∈ m.priceDomain) :
    m.IsSimultaneouslyStationary p ∧
      (m.intraFirmJac p)ᵀ *ᵥ (p - m.cost) + m.choiceProbVec p = 0 :=
  m.isSimultaneouslyStationary_of_isLocalEquilibrium heq fun j k _ ↦
    differentiableAt_update_of_contDiffOn m.isOpen_priceDomain hc hp j k

end SimultaneousStationarity

end MixedLogitModel
end Papers.arxiv_1012_5836
