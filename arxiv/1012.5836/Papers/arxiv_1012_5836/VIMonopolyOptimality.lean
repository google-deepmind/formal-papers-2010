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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1012_5836.VIMonopolyModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Monopoly $\zeta$-Fixed-Point Uniqueness, Hessian Negative-Definiteness, and Global Optimality

Fixed-point characterization, diagonal profit Hessian negative-definiteness, and strict global
profit optimality for the $J$-product simple-Logit monopoly `viMonopolyModel` of Example `VIExample`
(`othermethods.tex`, Section 5.1, lines 36–111) in Morrow & Skerlos (`arXiv:1012.5836v1`).
Companion modules:
- `Papers/arxiv_1012_5836/VIMonopolyModel.lean`: model definitions, regularity, extended
  $\zeta$-map, and scalar root existence/uniqueness.
- `Papers/arxiv_1012_5836/VIExample.lean`: two-product sub-equilibria and classification of all four
  distinct variational inequality solutions vs. the unique profit-maximizing fixed point.

## Main declarations
- `Papers.arxiv_1012_5836.viMonopolyModel_fixedPoint_iff`: exact characterization of fixed points
  $\mathbf{p} = \mathbf{c} + \bsym{\zeta}(\mathbf{p})$ on $\mathbb{R}^J$ as
  $\mathbf{p}^* = (q^*, \dots, q^*) \in (c, \varsigma)^J$, with simultaneous stationarity
  $\tilde{\nabla}\pi(\mathbf{p}^*) = 0$.
- `Papers.arxiv_1012_5836.viMonopolyModel_combinedGradJac_stationary`: diagonal profit Hessian
  $(D^2 \pi)(\mathbf{p}^*) = \mathrm{diag}((1 + \alpha^{-1}) \lambda_k(\mathbf{p}^*))$ and strict
  negative-definiteness (`Matrix.PosDef (- m.combinedGradJac p)`).
- `Papers.arxiv_1012_5836.viMonopolyModel_profit_lt_opt`: strict global monopoly profit optimality
  $\pi(\mathbf{p}) < \pi(\mathbf{p}^*)$ for all $\mathbf{p} \neq \mathbf{p}^*$.

## Source correspondence
- `othermethods.tex`, Section 5.1 (lines 65–111):
  Example `\label{VIExample}` fixed-point uniqueness, Hessian negative-definiteness, and strict
  monopoly profit optimality.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix ContDiff

section VIMonopolyOptimality

private lemma viMonopolyModel_uniform_profit {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {q : ℝ} (hq : q < ς) :
    (viMonopolyModel J c ς α hc hς v ϑ).profit 0 (fun _ ↦ q) =
      ((∑ i : Fin J, Real.exp (v i)) * (ς - q) ^ α * (q - c)) /
        (Real.exp ϑ + (∑ i : Fin J, Real.exp (v i)) * (ς - q) ^ α) := by
  let m := viMonopolyModel J c ς α hc hς v ϑ
  let V := ∑ i : Fin J, Real.exp (v i)
  have hpos : 0 < ς - q := sub_pos.mpr hq
  have hexp : ∀ i : Fin J, m.expUtil i () q = Real.exp (v i) * (ς - q) ^ α := fun i ↦ by
    rw [viMonopolyModel_expUtil hc hς hα v ϑ i q, max_eq_left hpos.le]
  have hden : m.denom () (fun _ ↦ q) = Real.exp ϑ + V * (ς - q) ^ α := by
    have hϑ : m.ϑ () = ϑ := rfl
    rw [m.denom_def, hϑ]
    simp_rw [hexp]
    rw [← Finset.sum_mul]
  have hprof : m.profit 0 (fun _ ↦ q) =
      ∑ j : Fin J, (m.expUtil j () q / m.denom () (fun _ ↦ q)) * (q - c) := by
    simp [m, viMonopolyModel_def, MixedLogitModel.profit_def, MixedLogitModel.logitProb_def]
  rw [hprof, hden]
  simp_rw [hexp, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Exact characterization of fixed points of `c + m.zetaExt` for `viMonopolyModel` (`0 < α`):
`p = (fun _ ↦ c) + m.zetaExt p` on `ℝ^J` (or `[0, ∞)^J`) holds if and only if
`p = viMonopolyOptVec J c ς α hς hα v ϑ`, in which case `p ∈ m.priceDomain` and `p` is
simultaneously stationary (`m.combinedGrad p = 0`). -/
theorem viMonopolyModel_fixedPoint_iff {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c) (hς : c < ς)
    (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) (p : Fin J → ℝ) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    let pStar := viMonopolyOptVec J c ς α hς hα v ϑ
    (p = (fun _ ↦ c) + m.zetaExt p ↔ p = pStar) ∧
      pStar ∈ m.priceDomain ∧ m.IsSimultaneouslyStationary pStar := by
  dsimp only
  let m := viMonopolyModel J c ς α hc hς v ϑ
  let qStar := viMonopolyOptPrice J c ς α hς hα v ϑ
  let pStar : Fin J → ℝ := viMonopolyOptVec J c ς α hς hα v ϑ
  let V := ∑ i : Fin J, Real.exp (v i)
  obtain ⟨hqc, hqς, hq_eq⟩ := viMonopolyOptPrice_spec J c ς α hς hα v ϑ
  obtain ⟨hςStar, _, _⟩ := viMonopolyModel_ςStar J c ς α hc hς v ϑ
  have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (v i)).le
  have hpStar_dom : pStar ∈ m.priceDomain := by
    rw [m.mem_priceDomain_iff]
    intro j
    rw [show pStar j = qStar from viMonopolyOptVec_apply J c ς α hς hα v ϑ j]
    exact ⟨lt_of_le_of_lt hc hqc, by rw [hςStar]; exact (vi_ofReal_lt_iff hς_pos qStar).mpr hqς⟩
  have hpStar_fp : pStar = (fun _ ↦ c) + m.zetaExt pStar := by
    ext k
    rw [Pi.add_apply, show pStar = (fun _ ↦ qStar) from viMonopolyOptVec_def J c ς α hς hα v ϑ,
      viMonopolyModel_zetaExt_apply hc hς hα v ϑ (fun _ ↦ qStar) k,
      max_eq_left (div_pos (sub_pos.mpr hqς) hα).le,
      viMonopolyModel_uniform_profit hc hς hα v ϑ hqς]
    have hden_pos : 0 < Real.exp ϑ + V * (ς - qStar) ^ α :=
      add_pos_of_pos_of_nonneg (Real.exp_pos ϑ)
        (mul_nonneg hV_nn (Real.rpow_nonneg (sub_pos.mpr hqς).le α))
    rw [viMonopolyScalarEq_def, max_eq_left (sub_pos.mpr hqς).le] at hq_eq
    suffices hdiv : (V * (ς - qStar) ^ α * (qStar - c)) /
        (Real.exp ϑ + V * (ς - qStar) ^ α) = qStar - c - (ς - qStar) / α by
      dsimp only [V] at hdiv; linarith
    rw [div_eq_iff hden_pos.ne']; dsimp only [qStar, V]; linear_combination -hq_eq
  have hpStar_stat : m.IsSimultaneouslyStationary pStar := by
    rw [m.isSimultaneouslyStationary_iff]
    ext k
    have hpk_lt : pStar k < ς := by
      rw [show pStar k = qStar from viMonopolyOptVec_apply J c ς α hς hα v ϑ k]; exact hqς
    have hid := (viMonopolyModel_top_identities hc hς hα v ϑ (p := pStar) (k := k) hpk_lt).2.2.2.2
    have hk := congr_fun hpStar_fp k
    change pStar k = c + (viMonopolyModel J c ς α hc hς v ϑ).zetaExt pStar k at hk
    rw [viMonopolyModel_zetaExt_apply hc hς hα v ϑ pStar k,
      max_eq_left (div_pos (sub_pos.mpr hpk_lt) hα).le] at hk
    rw [show m.combinedGrad pStar k = _ from hid, Pi.zero_apply]
    have h0 : pStar k - c - (viMonopolyModel J c ς α hc hς v ϑ).profit 0 pStar -
        (ς - pStar k) / α = 0 := by linarith
    rw [h0, mul_zero]
  refine ⟨⟨fun hfp ↦ ?_, fun heq ↦ heq ▸ hpStar_fp⟩, hpStar_dom, hpStar_stat⟩
  have hlt_all : ∀ k : Fin J, p k < ς := by
    intro k
    by_contra hge_not
    have hge : ς ≤ p k := not_lt.mp hge_not
    have hk := congr_fun hfp k
    simp only [Pi.add_apply, viMonopolyModel_zetaExt_apply hc hς hα v ϑ p k,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hα.le), add_zero] at hk
    have hsum_lt1 : ∑ j : Fin J, m.choiceProb j p < 1 := by
      have hcp : ∀ j, m.choiceProb j p = m.logitProb j () p :=
        fun j ↦ simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p
      simp_rw [hcp, m.logitProb_def]
      rw [← Finset.sum_div, div_lt_one (m.denom_pos () p), m.denom_def]
      linarith [Real.exp_pos (m.ϑ ())]
    have hprof_lt : m.profit 0 p < ς - c := by
      have hprof_sum : m.profit 0 p = ∑ j : Fin J, m.choiceProb j p * (p j - c) := by
        simp [m, viMonopolyModel_def, MixedLogitModel.profit_def]
      calc m.profit 0 p = ∑ j : Fin J, m.choiceProb j p * (p j - c) := hprof_sum
        _ ≤ ∑ j : Fin J, m.choiceProb j p * (ς - c) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : p j < ς
            · have hnn : 0 ≤ m.choiceProb j p := by
                rw [show m.choiceProb j p = m.logitProb j () p from
                  simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ j p]
                exact m.logitProb_nonneg j () p
              exact mul_le_mul_of_nonneg_left (by linarith) hnn
            · have h0 : m.choiceProb j p = 0 := m.choiceProb_eq_zero_of_ςStar_le (by
                rw [hςStar]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hj))
              rw [h0, zero_mul, zero_mul]
        _ = (∑ j : Fin J, m.choiceProb j p) * (ς - c) := (Finset.sum_mul _ _ _).symm
        _ < 1 * (ς - c) := mul_lt_mul_of_pos_right hsum_lt1 (sub_pos.mpr hς)
        _ = ς - c := one_mul _
    dsimp only [m] at hprof_lt
    linarith
  let q := (α * (c + m.profit 0 p) + ς) / (α + 1)
  have hp_unif : p = fun _ ↦ q := by
    ext k
    have hk := congr_fun hfp k
    simp only [Pi.add_apply, viMonopolyModel_zetaExt_apply hc hς hα v ϑ p k,
      max_eq_left (div_pos (sub_pos.mpr (hlt_all k)) hα).le] at hk
    have hα_ne : α ≠ 0 := hα.ne'
    have hα1_ne : α + 1 ≠ 0 := by linarith
    dsimp only [q, m]
    field_simp [hα_ne, hα1_ne] at hk ⊢
    linarith
  by_cases hJ : J = 0
  · subst hJ; ext i; exact Fin.elim0 i
  · have k₀ : Fin J := ⟨0, Nat.pos_of_ne_zero hJ⟩
    have hq_lt : q < ς := by
      have hk₀_lt := hlt_all k₀
      rwa [congr_fun hp_unif k₀] at hk₀_lt
    have hk₀ : q = c + (viMonopolyModel J c ς α hc hς v ϑ).zetaExt (fun _ ↦ q) k₀ := by
      have h := congr_fun hfp k₀
      have h1 : p k₀ = q := congr_fun hp_unif k₀
      have h2 : (viMonopolyModel J c ς α hc hς v ϑ).zetaExt p k₀ =
          (viMonopolyModel J c ς α hc hς v ϑ).zetaExt (fun _ ↦ q) k₀ :=
        congrArg (fun r ↦ (viMonopolyModel J c ς α hc hς v ϑ).zetaExt r k₀) hp_unif
      dsimp only [Pi.add_apply] at h
      rwa [h1, h2] at h
    rw [viMonopolyModel_zetaExt_apply hc hς hα v ϑ (fun _ ↦ q) k₀,
      max_eq_left (div_pos (sub_pos.mpr hq_lt) hα).le,
      viMonopolyModel_uniform_profit hc hς hα v ϑ hq_lt] at hk₀
    have hden_pos : 0 < Real.exp ϑ + V * (ς - q) ^ α :=
      add_pos_of_pos_of_nonneg (Real.exp_pos ϑ)
        (mul_nonneg hV_nn (Real.rpow_nonneg (sub_pos.mpr hq_lt).le α))
    have hroot : viMonopolyScalarEq c ς α V ϑ q = 0 := by
      have hdiv : (V * (ς - q) ^ α * (q - c)) / (Real.exp ϑ + V * (ς - q) ^ α) =
          q - c - (ς - q) / α := by dsimp only [V]; linarith
      rw [div_eq_iff hden_pos.ne'] at hdiv
      rw [viMonopolyScalarEq_def, max_eq_left (sub_pos.mpr hq_lt).le]
      linear_combination -hdiv
    have hqc' : c < q := by
      by_contra hle
      have hneg := (strictMonoOn_viMonopolyScalarEq (c := c) (ς := ς) (ϑ := ϑ) hα hV_nn).monotoneOn
        (le_trans (not_lt.mp hle) hς.le) hς.le (not_lt.mp hle)
      have hgc : viMonopolyScalarEq c ς α V ϑ c < 0 := by
        rw [viMonopolyScalarEq_def, sub_self, zero_mul, zero_sub, neg_lt_zero]
        exact mul_pos (div_pos (sub_pos.mpr hς) hα)
          (add_pos_of_pos_of_nonneg (Real.exp_pos ϑ)
            (mul_nonneg hV_nn (Real.rpow_nonneg (le_max_right _ _) _)))
      linarith
    have huniq := (existsUnique_viMonopolyScalarEq_zero (V := V) (ϑ := ϑ) hς hα hV_nn).unique
      ⟨hqc', hq_lt, hroot⟩ ⟨hqc, hqς, hq_eq⟩
    rw [hp_unif, huniq]
    exact (viMonopolyOptVec_def J c ς α hς hα v ϑ).symm

/-- Profit Hessian at the stationary point `p` (`p = (fun _ ↦ c) + m.zetaExt p`):
`m.combinedGradJac p = Matrix.diagonal (fun k ↦ (1 + α⁻¹) * m.lambdaDiag p k)`, and
`- m.combinedGradJac p` is strictly positive definite (`Matrix.PosDef`). -/
theorem viMonopolyModel_combinedGradJac_stationary {J : ℕ} {c ς α : ℝ} (hc : 0 ≤ c)
    (hς : c < ς) (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hfp : p = (fun _ ↦ c) + (viMonopolyModel J c ς α hc hς v ϑ).zetaExt p) :
    let m := viMonopolyModel J c ς α hc hς v ϑ
    m.combinedGradJac p = Matrix.diagonal (fun k ↦ (1 + α⁻¹) * m.lambdaDiag p k) ∧
      Matrix.PosDef (- m.combinedGradJac p) := by
  dsimp only
  let m := viMonopolyModel J c ς α hc hς v ϑ
  obtain ⟨hfp_iff, hpStar_dom, hpStar_stat⟩ := viMonopolyModel_fixedPoint_iff hc hς hα v ϑ p
  have hp_eq := hfp_iff.mp hfp
  subst hp_eq
  let pStar := viMonopolyOptVec J c ς α hς hα v ϑ
  have hqς := (viMonopolyOptPrice_spec J c ς α hς hα v ϑ).2.1
  have hpStar_lt : ∀ i : Fin J, pStar i < ς := fun i ↦ by
    rw [show pStar i = _ from viMonopolyOptVec_apply J c ς α hς hα v ϑ i]; exact hqς
  have hstat_zero : m.combinedGrad pStar = 0 := m.isSimultaneouslyStationary_iff.mp hpStar_stat
  have hjac : m.combinedGradJac pStar =
      Matrix.diagonal (fun k ↦ (1 + α⁻¹) * m.lambdaDiag pStar k) := by
    ext k l
    rw [m.combinedGradJac_apply, partialDeriv_def]
    let res : (Fin J → ℝ) → ℝ := fun q ↦ q k - c - m.profit 0 q - (ς - q k) / α
    have hres_zero : res pStar = 0 := by
      have hk := congr_fun hfp k
      change pStar k = c + (viMonopolyModel J c ς α hc hς v ϑ).zetaExt pStar k at hk
      rw [viMonopolyModel_zetaExt_apply hc hς hα v ϑ pStar k,
        max_eq_left (div_pos (sub_pos.mpr (hpStar_lt k)) hα).le] at hk
      dsimp only [res, m]; linarith
    have hlam_diff : DifferentiableAt ℝ (fun t ↦ m.lambdaDiag (Function.update pStar l t) k)
        (pStar l) := by
      have hev : (fun t ↦ m.lambdaDiag (Function.update pStar l t) k) =ᶠ[𝓝 (pStar l)]
          fun t ↦ (-α / (ς - Function.update pStar l t k)) *
            m.choiceProb k (Function.update pStar l t) := by
        filter_upwards [isOpen_Iio.mem_nhds (hpStar_lt l)] with t ht
        have htk : Function.update pStar l t k < ς := by
          by_cases hkl : k = l
          · subst hkl; simpa using ht
          · simp [Function.update_of_ne hkl, hpStar_lt k]
        exact (viMonopolyModel_top_identities hc hς hα v ϑ htk).1
      have hcp_hd : HasDerivAt (fun t ↦ m.choiceProb k (Function.update pStar l t))
          ((if k = l then m.lambdaDiag pStar l else 0) - m.gammaMat pStar k l) (pStar l) := by
        have hς_pos : 0 < ς := lt_of_le_of_lt hc hς
        have hact : () ∈ m.activeSet (pStar l) :=
          m.mem_activeSet_iff.mpr ((vi_ofReal_lt_iff hς_pos _).mpr (hpStar_lt l))
        have hfn : (fun t ↦ m.choiceProb k (Function.update pStar l t)) =
            fun t ↦ m.logitProb k () (Function.update pStar l t) := by
          ext t; exact simpleLogitModel_choiceProb _ _ _ _ _ _ _ _ k _
        rw [hfn]
        refine (m.hasDerivAt_logitProb_of_mem_activeSet hact
          (vi_hasDerivAt_log (hpStar_lt l))).congr_deriv ?_
        have hlam_l := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ (0 : Fin 1)) (fun _ ↦ c)
          (fun _ ↦ hc) (fun _ p ↦ α * Real.log (ς - p)) v ϑ (ENNReal.ofReal ς)
          (ENNReal.ofReal_pos.mpr hς_pos) hpStar_dom l
        have hgam_kl := simpleLogitModel_gammaMat_of_mem (fun _ ↦ (0 : Fin 1)) (fun _ ↦ c)
          (fun _ ↦ hc) (fun _ p ↦ α * Real.log (ς - p)) v ϑ (ENNReal.ofReal ς)
          (ENNReal.ofReal_pos.mpr hς_pos) hpStar_dom k l
        have hdw : deriv (fun x ↦ α * Real.log (ς - x)) (pStar l) = -α / (ς - pStar l) :=
          (vi_hasDerivAt_log (hpStar_lt l)).deriv
        change _ * (_ - _) = (if k = l then m.lambdaDiag pStar l else 0) - m.gammaMat pStar k l
        rw [show m.lambdaDiag pStar l = _ from hlam_l,
          show m.gammaMat pStar k l = _ from hgam_kl,
          show deriv (fun x ↦ α * Real.log (ς - x)) (viMonopolyOptVec J c ς α hς hα v ϑ l) =
            -α / (ς - pStar l) from hdw]
        dsimp only [m, pStar]
        rw [viMonopolyModel_def]
        split_ifs <;> ring
      have hrat_diff : DifferentiableAt ℝ (fun t ↦ -α / (ς - Function.update pStar l t k))
          (pStar l) := by
        by_cases hkl : k = l
        · subst hkl; simp only [Function.update_self]
          exact differentiableAt_const (-α) |>.div
            (differentiableAt_const ς |>.sub differentiableAt_id) (sub_pos.mpr (hpStar_lt k)).ne'
        · simp [Function.update_of_ne hkl]
      exact (hrat_diff.mul hcp_hd.differentiableAt).congr_of_eventuallyEq hev
    have hprof_hd_l : HasDerivAt (fun t ↦ m.profit 0 (Function.update pStar l t)) 0 (pStar l) := by
      have hd := (viMonopolyModel_top_identities hc hς hα v ϑ
        (p := pStar) (k := l) (hpStar_lt l)).2.2.2.1
      have hg := (viMonopolyModel_top_identities hc hς hα v ϑ
        (p := pStar) (k := l) (hpStar_lt l)).2.2.2.2
      have h0 : m.combinedGrad pStar l = 0 := by rw [hstat_zero]; rfl
      exact hd.congr_deriv (hg.symm.trans h0)
    have hres_hd : HasDerivAt (fun t ↦ res (Function.update pStar l t))
        (if k = l then 1 + α⁻¹ else 0) (pStar l) := by
      by_cases hkl : k = l
      · subst hkl
        have h1 : HasDerivAt (fun t : ℝ ↦ t - c) 1 (pStar k) := by
          simpa using (hasDerivAt_id' (pStar k)).sub_const c
        have h2 : HasDerivAt (fun t : ℝ ↦ (ς - t) / α) (-α⁻¹) (pStar k) := by
          have hl : HasDerivAt (fun t : ℝ ↦ ς - t) (-1) (pStar k) := by
            simpa using (hasDerivAt_const (pStar k) ς).fun_sub (hasDerivAt_id' (pStar k))
          convert hl.div_const α using 1; ring
        have hcomb := (h1.fun_sub hprof_hd_l).fun_sub h2
        refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv (by simp)
        filter_upwards with t; simp [res]
      · have hcomb := ((hasDerivAt_const (pStar l) (pStar k - c)).fun_sub hprof_hd_l).fun_sub
          (hasDerivAt_const (pStar l) ((ς - pStar k) / α))
        refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv (by simp [hkl])
        filter_upwards with t; simp [res, Function.update_of_ne hkl]
    have hprod_hd : HasDerivAt
        (fun t ↦ m.lambdaDiag (Function.update pStar l t) k * res (Function.update pStar l t))
        (if k = l then (1 + α⁻¹) * m.lambdaDiag pStar k else 0) (pStar l) := by
      have hm_hd := hlam_diff.hasDerivAt.fun_mul hres_hd
      rw [Function.update_eq_self, hres_zero, mul_zero, zero_add] at hm_hd
      exact hm_hd.congr_deriv (by split_ifs <;> ring)
    have hev_grad : (fun t ↦ m.combinedGrad (Function.update pStar l t) k) =ᶠ[𝓝 (pStar l)]
        fun t ↦ m.lambdaDiag (Function.update pStar l t) k *
          res (Function.update pStar l t) := by
      filter_upwards [isOpen_Iio.mem_nhds (hpStar_lt l)] with t ht
      have htk : Function.update pStar l t k < ς := by
        by_cases hkl : k = l
        · subst hkl; simpa using ht
        · simp [Function.update_of_ne hkl, hpStar_lt k]
      exact (viMonopolyModel_top_identities hc hς hα v ϑ htk).2.2.2.2
    rw [(hprod_hd.congr_of_eventuallyEq hev_grad).deriv, Matrix.diagonal_apply]
  refine ⟨hjac, ?_⟩
  have hneg_diag : -Matrix.diagonal (fun k ↦ (1 + α⁻¹) * m.lambdaDiag pStar k) =
      Matrix.diagonal (fun k ↦ -((1 + α⁻¹) * m.lambdaDiag pStar k)) := by
    ext i j; simp only [Matrix.neg_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hjac, hneg_diag, Matrix.posDef_diagonal_iff]
  intro k
  have hlam_neg := (viMonopolyModel_top_identities hc hς hα v ϑ
    (p := pStar) (k := k) (hpStar_lt k)).2.1
  have h1_pos : 0 < 1 + α⁻¹ := add_pos one_pos (inv_pos.mpr hα)
  exact neg_pos.mpr (mul_neg_of_pos_of_neg h1_pos hlam_neg)

private lemma rpow_tangent_strict {α x₀ x : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀) (hx : 0 ≤ x)
    (hne : x ≠ x₀) :
    (α + 1) * x₀ * x ^ α - x₀ ^ (α + 1) < α * x ^ (α + 1) := by
  let φ : ℝ → ℝ := fun t ↦ α * t ^ (α + 1) - (α + 1) * x₀ * t ^ α + x₀ ^ (α + 1)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).add
      continuous_const |>.continuousOn
  have hφ_x₀ : φ x₀ = 0 := by
    dsimp only [φ]
    have hr : x₀ * x₀ ^ α = x₀ ^ (α + 1) := by rw [mul_comm, ← Real.rpow_add_one hx₀.ne']
    calc α * x₀ ^ (α + 1) - (α + 1) * x₀ * x₀ ^ α + x₀ ^ (α + 1)
        = α * x₀ ^ (α + 1) - (α + 1) * (x₀ * x₀ ^ α) + x₀ ^ (α + 1) := by ring
      _ = α * x₀ ^ (α + 1) - (α + 1) * x₀ ^ (α + 1) + x₀ ^ (α + 1) := by rw [hr]
      _ = 0 := by ring
  have hφ_hd : ∀ t : ℝ, 0 < t →
      t * deriv φ t = α * (α + 1) * t ^ α * (t - x₀) := by
    intro t ht
    have hd1 : HasDerivAt (fun r ↦ α * r ^ (α + 1)) (α * ((α + 1) * t ^ α)) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht.ne')).const_mul α
      rwa [add_sub_cancel_right] at h1
    have hd2 : HasDerivAt (fun r ↦ (α + 1) * x₀ * r ^ α)
        ((α + 1) * x₀ * (α * t ^ (α - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul ((α + 1) * x₀)
    have hd : HasDerivAt φ (α * ((α + 1) * t ^ α) - (α + 1) * x₀ * (α * t ^ (α - 1))) t := by
      simpa [φ] using (hd1.fun_sub hd2).add_const (x₀ ^ (α + 1))
    rw [hd.deriv]
    have ht1 : t * t ^ (α - 1) = t ^ α := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    calc t * (α * ((α + 1) * t ^ α) - (α + 1) * x₀ * (α * t ^ (α - 1)))
        = α * (α + 1) * t ^ α * t - α * (α + 1) * x₀ * (t * t ^ (α - 1)) := by ring
      _ = α * (α + 1) * t ^ α * t - α * (α + 1) * x₀ * t ^ α := by rw [ht1]
      _ = α * (α + 1) * t ^ α * (t - x₀) := by ring
  have hpos : 0 < φ x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn φ (Set.Icc 0 x₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 x₀)
          (hφ_cont.mono fun r hr ↦ hr.1) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hmul := hφ_hd t ht.1
        have hc_pos : 0 < α * (α + 1) * t ^ α :=
          mul_pos (mul_pos hα (by linarith)) (Real.rpow_pos_of_pos ht.1 α)
        have hneg : t * deriv φ t < 0 := by
          rw [hmul]; exact mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr ht.2)
        by_contra hge
        have hnn : 0 ≤ t * deriv φ t := mul_nonneg ht.1.le (not_lt.mp hge)
        linarith
      rw [← hφ_x₀]
      exact hanti ⟨hx, hlt.le⟩ ⟨hx₀.le, le_rfl⟩ hlt
    · have hsmono : StrictMonoOn φ (Set.Ici x₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
          (hφ_cont.mono fun r (hr : x₀ ≤ r) ↦ le_trans hx₀.le hr) fun t ht ↦ ?_
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans hx₀ ht
        have hmul := hφ_hd t ht_pos
        have hc_pos : 0 < α * (α + 1) * t ^ α :=
          mul_pos (mul_pos hα (by linarith)) (Real.rpow_pos_of_pos ht_pos α)
        have hpos_m : 0 < t * deriv φ t := by
          rw [hmul]; exact mul_pos hc_pos (sub_pos.mpr ht)
        by_contra hle
        have hnp : t * deriv φ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hle)
        linarith
      rw [← hφ_x₀]
      exact hsmono (le_rfl : x₀ ≤ x₀) hgt.le hgt
  dsimp only [φ] at hpos
  linarith

/-- Strict global profit optimality of `viMonopolyOptVec`: for `[NeZero J]` and `0 < α`, every
price vector `p ≠ viMonopolyOptVec` earns strictly less monopoly profit than `viMonopolyOptVec`. -/
theorem viMonopolyModel_profit_lt_opt {J : ℕ} [NeZero J] {c ς α : ℝ} (hc : 0 ≤ c)
    (hς : c < ς) (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hne : p ≠ viMonopolyOptVec J c ς α hς hα v ϑ) :
    (viMonopolyModel J c ς α hc hς v ϑ).profit 0 p <
      (viMonopolyModel J c ς α hc hς v ϑ).profit 0 (viMonopolyOptVec J c ς α hς hα v ϑ) := by
  let m := viMonopolyModel J c ς α hc hς v ϑ
  let qStar := viMonopolyOptPrice J c ς α hς hα v ϑ
  let pStar := viMonopolyOptVec J c ς α hς hα v ϑ
  let V := ∑ i : Fin J, Real.exp (v i)
  obtain ⟨hqc, hqς, hq_eq⟩ := viMonopolyOptPrice_spec J c ς α hς hα v ϑ
  obtain ⟨hςStar, _, _⟩ := viMonopolyModel_ςStar J c ς α hc hς v ϑ
  have hV_pos : 0 < V := Finset.sum_pos (fun i _ ↦ Real.exp_pos (v i)) Finset.univ_nonempty
  have hpStar_unif : pStar = fun _ ↦ qStar := viMonopolyOptVec_def J c ς α hς hα v ϑ
  have hpStar_pos : 0 < m.profit 0 pStar := by
    rw [hpStar_unif, viMonopolyModel_uniform_profit hc hς hα v ϑ hqς]
    have hpos : 0 < ς - qStar := sub_pos.mpr hqς
    exact div_pos (mul_pos (mul_pos hV_pos (Real.rpow_pos_of_pos hpos α)) (sub_pos.mpr hqc))
      (add_pos (Real.exp_pos ϑ) (mul_pos hV_pos (Real.rpow_pos_of_pos hpos α)))
  by_cases hall_ge : ∀ j : Fin J, ς ≤ p j
  · have hp0 : m.profit 0 p = 0 := by
      rw [m.profit_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs
      · have h0 : m.choiceProb j p = 0 := m.choiceProb_eq_zero_of_ςStar_le (by
          rw [hςStar]; exact ENNReal.ofReal_le_ofReal (hall_ge j))
        rw [h0, zero_mul]
      · rfl
    rwa [hp0]
  · push Not at hall_ge
    obtain ⟨j₀, hj₀_lt⟩ := hall_ge
    let x : Fin J → ℝ := fun j ↦ max (ς - p j) 0
    have hx_nn : ∀ j, 0 ≤ x j := fun j ↦ le_max_right _ _
    have hx_j₀ : 0 < x j₀ := lt_max_of_lt_left (sub_pos.mpr hj₀_lt)
    let E : ℝ := ∑ j : Fin J, Real.exp (v j) * (x j) ^ α
    have hE_pos : 0 < E := by
      refine lt_of_lt_of_le (mul_pos (Real.exp_pos (v j₀)) (Real.rpow_pos_of_pos hx_j₀ α)) ?_
      exact Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Real.exp_pos (v j)).le (Real.rpow_nonneg (hx_nn j) α))
        (Finset.mem_univ j₀)
    let x₀ : ℝ := (E / V) ^ (1 / α)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (div_pos hE_pos hV_pos) _
    have hx₀_rpow : x₀ ^ α = E / V := by
      dsimp only [x₀]
      rw [← Real.rpow_mul (div_pos hE_pos hV_pos).le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hVx₀ : V * x₀ ^ α = E := by rw [hx₀_rpow, mul_div_cancel₀ _ hV_pos.ne']
    let q₀ : ℝ := ς - x₀
    have hq₀_lt : q₀ < ς := by dsimp [q₀]; linarith
    have hς_sub_q₀ : ς - q₀ = x₀ := by dsimp [q₀]; ring
    have hprof_p : m.profit 0 p =
        (E * (ς - c) - ∑ j : Fin J, Real.exp (v j) * (x j) ^ (α + 1)) /
          (Real.exp ϑ + E) := by
      have hexp : ∀ j, m.expUtil j () (p j) = Real.exp (v j) * (x j) ^ α :=
        fun j ↦ viMonopolyModel_expUtil hc hς hα v ϑ j (p j)
      have hden : m.denom () p = Real.exp ϑ + E := by
        rw [m.denom_def]; simp_rw [hexp]; rfl
      have hsum : m.profit 0 p =
          (∑ j : Fin J, m.expUtil j () (p j) * (p j - c)) / m.denom () p := by
        simp only [m, viMonopolyModel_def, MixedLogitModel.profit_def, simpleLogitModel_firm,
          simpleLogitModel_cost, simpleLogitModel_choiceProb, MixedLogitModel.logitProb_def,
          ↓reduceIte, div_mul_eq_mul_div, Finset.sum_div]
      rw [hsum, hden]
      congr 1
      have hterm : ∀ j : Fin J, m.expUtil j () (p j) * (p j - c) =
          Real.exp (v j) * (x j) ^ α * (ς - c) - Real.exp (v j) * (x j) ^ (α + 1) := by
        intro j
        rw [hexp j]
        by_cases hj : p j < ς
        · have hpos : 0 < ς - p j := sub_pos.mpr hj
          have hxj : x j = ς - p j := max_eq_left hpos.le
          have hrp : (x j) ^ (α + 1) = (x j) ^ α * x j := Real.rpow_add_one (hxj ▸ hpos).ne' α
          rw [hrp, hxj]; ring
        · have hxj : x j = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hj))
          rw [hxj, Real.zero_rpow hα.ne', Real.zero_rpow (by positivity)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    have hprof_unif : m.profit 0 (fun _ ↦ q₀) =
        (E * (ς - c) - V * x₀ ^ (α + 1)) / (Real.exp ϑ + E) := by
      rw [viMonopolyModel_uniform_profit hc hς hα v ϑ hq₀_lt, hς_sub_q₀, hVx₀]
      congr 1
      have hrp : x₀ ^ (α + 1) = x₀ ^ α * x₀ := Real.rpow_add_one hx₀_pos.ne' α
      rw [hrp, ← mul_assoc, hVx₀]; dsimp [q₀]; ring
    have h1D_le_star : ∀ q : ℝ, q < ς → q ≠ qStar →
        m.profit 0 (fun _ ↦ q) < m.profit 0 pStar := by
      intro q hq hq_ne
      let P1 : ℝ → ℝ := fun r ↦ ((V * (ς - r) ^ α * (r - c)) / (Real.exp ϑ + V * (ς - r) ^ α))
      have hP1_eq : ∀ r : ℝ, r < ς → m.profit 0 (fun _ ↦ r) = P1 r :=
        fun r hr ↦ viMonopolyModel_uniform_profit hc hς hα v ϑ hr
      have hP1_hd : ∀ r : ℝ, r < ς → HasDerivAt P1
          ((-α * V * (ς - r) ^ (α - 1) * viMonopolyScalarEq c ς α V ϑ r) /
            (Real.exp ϑ + V * (ς - r) ^ α) ^ 2) r := by
        intro r hr
        have hpos : 0 < ς - r := sub_pos.mpr hr
        have hsub : HasDerivAt (fun t : ℝ ↦ ς - t) (-1) r := by
          simpa using (hasDerivAt_const r ς).fun_sub (hasDerivAt_id' r)
        have hrp_hd : HasDerivAt (fun t : ℝ ↦ V * (ς - t) ^ α)
            (-α * V * (ς - r) ^ (α - 1)) r := by
          have h1 := ((Real.hasDerivAt_rpow_const (p := α)
            (Or.inl hpos.ne')).comp r hsub).const_mul V
          exact h1.congr_deriv (by ring)
        have hnum_hd : HasDerivAt (fun t : ℝ ↦ V * (ς - t) ^ α * (t - c))
            ((-α * V * (ς - r) ^ (α - 1)) * (r - c) + V * (ς - r) ^ α) r := by
          have hlin : HasDerivAt (fun t : ℝ ↦ t - c) 1 r := by
            simpa using (hasDerivAt_id' r).sub_const c
          simpa [mul_one] using hrp_hd.fun_mul hlin
        have hden_hd : HasDerivAt (fun t : ℝ ↦ Real.exp ϑ + V * (ς - t) ^ α)
            (-α * V * (ς - r) ^ (α - 1)) r := by
          simpa using (hasDerivAt_const r (Real.exp ϑ)).fun_add hrp_hd
        have hden_pos : 0 < Real.exp ϑ + V * (ς - r) ^ α :=
          add_pos (Real.exp_pos ϑ) (mul_pos hV_pos (Real.rpow_pos_of_pos hpos α))
        refine (hnum_hd.div hden_hd hden_pos.ne').congr_deriv ?_
        congr 1
        rw [viMonopolyScalarEq_def, max_eq_left hpos.le]
        have hr1 : (ς - r) ^ α = (ς - r) ^ (α - 1) * (ς - r) := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        calc ((-α * V * (ς - r) ^ (α - 1) * (r - c) + V * (ς - r) ^ α) *
              (Real.exp ϑ + V * (ς - r) ^ α) -
              V * (ς - r) ^ α * (r - c) * (-α * V * (ς - r) ^ (α - 1)))
            = -α * V * (ς - r) ^ (α - 1) * (r - c) * Real.exp ϑ +
                V * (ς - r) ^ α * (Real.exp ϑ + V * (ς - r) ^ α) := by ring
          _ = -α * V * (ς - r) ^ (α - 1) * (r - c) * Real.exp ϑ +
                V * ((ς - r) ^ (α - 1) * (ς - r)) * (Real.exp ϑ + V * (ς - r) ^ α) := by
                rw [← hr1]
          _ = -α * V * (ς - r) ^ (α - 1) *
                ((r - c) * Real.exp ϑ -
                  (ς - r) / α * (Real.exp ϑ + V * (ς - r) ^ α)) := by
                field_simp [hα.ne']; ring
      have hsmono_g := strictMonoOn_viMonopolyScalarEq (c := c) (ς := ς) (ϑ := ϑ) hα hV_pos.le
      rw [hP1_eq q hq, hpStar_unif, hP1_eq qStar hqς]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · have hsmono_P1 : StrictMonoOn P1 (Set.Iic qStar) := by
          refine strictMonoOn_of_deriv_pos (convex_Iic qStar)
            (fun r hr ↦ (hP1_hd r (lt_of_le_of_lt hr hqς)).continuousAt.continuousWithinAt)
            fun r hr ↦ ?_
          rw [interior_Iic] at hr
          have hr_ς : r < ς := lt_trans hr hqς
          rw [(hP1_hd r hr_ς).deriv]
          have hg_neg : viMonopolyScalarEq c ς α V ϑ r < 0 := by
            rw [← hq_eq]; exact hsmono_g hr_ς.le hqς.le hr
          have hpos : 0 < ς - r := sub_pos.mpr hr_ς
          have hden_pos : 0 < Real.exp ϑ + V * (ς - r) ^ α :=
            add_pos (Real.exp_pos ϑ) (mul_pos hV_pos (Real.rpow_pos_of_pos hpos α))
          refine div_pos ?_ (sq_pos_of_pos hden_pos)
          have hfac_neg : -α * V * (ς - r) ^ (α - 1) < 0 :=
            mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hV_pos)
              (Real.rpow_pos_of_pos hpos _)
          exact mul_pos_of_neg_of_neg hfac_neg hg_neg
        exact hsmono_P1 hlt.le le_rfl hlt
      · have hanti_P1 : StrictAntiOn P1 (Set.Ico qStar ς) := by
          refine strictAntiOn_of_deriv_neg (convex_Ico qStar ς)
            (fun r hr ↦ (hP1_hd r hr.2).continuousAt.continuousWithinAt)
            fun r hr ↦ ?_
          rw [interior_Ico] at hr
          rw [(hP1_hd r hr.2).deriv]
          have hg_pos : 0 < viMonopolyScalarEq c ς α V ϑ r := by
            rw [← hq_eq]; exact hsmono_g hqς.le hr.2.le hr.1
          have hpos : 0 < ς - r := sub_pos.mpr hr.2
          have hden_pos : 0 < Real.exp ϑ + V * (ς - r) ^ α :=
            add_pos (Real.exp_pos ϑ) (mul_pos hV_pos (Real.rpow_pos_of_pos hpos α))
          refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden_pos)
          have hfac_neg : -α * V * (ς - r) ^ (α - 1) < 0 :=
            mul_neg_of_neg_of_pos
              (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hV_pos)
              (Real.rpow_pos_of_pos hpos _)
          exact mul_neg_of_neg_of_pos hfac_neg hg_pos
        exact hanti_P1 ⟨le_rfl, hqς⟩ ⟨hgt.le, hq⟩ hgt
    by_cases hx_all : ∀ j : Fin J, x j = x₀
    · have hp_eq_unif : p = fun _ ↦ q₀ := by
        ext j
        have hxj := hx_all j
        dsimp only [x] at hxj
        have hpos : 0 < ς - p j := by
          by_contra hle
          rw [max_eq_right (not_lt.mp hle)] at hxj
          exact hx₀_pos.ne hxj
        rw [max_eq_left hpos.le] at hxj
        dsimp [q₀]; linarith
      have hq₀_ne : q₀ ≠ qStar := fun heq ↦ hne (by rw [hp_eq_unif, heq]; exact hpStar_unif.symm)
      rw [hp_eq_unif]
      exact h1D_le_star q₀ hq₀_lt hq₀_ne
    · push Not at hx_all
      obtain ⟨j₁, hj₁_ne⟩ := hx_all
      have hsum_gt : V * x₀ ^ (α + 1) < ∑ j : Fin J, Real.exp (v j) * (x j) ^ (α + 1) := by
        have hα_mul : α * (V * x₀ ^ (α + 1)) <
            α * ∑ j : Fin J, Real.exp (v j) * (x j) ^ (α + 1) := by
          have hlin_sum : (∑ j : Fin J, Real.exp (v j) *
              ((α + 1) * x₀ * (x j) ^ α - x₀ ^ (α + 1))) = α * (V * x₀ ^ (α + 1)) := by
            have h1 : (∑ j : Fin J, Real.exp (v j) *
                ((α + 1) * x₀ * (x j) ^ α - x₀ ^ (α + 1))) =
                (α + 1) * x₀ * (∑ j : Fin J, Real.exp (v j) * (x j) ^ α) -
                  (∑ j : Fin J, Real.exp (v j)) * x₀ ^ (α + 1) := by
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
            have hrp : x₀ * x₀ ^ α = x₀ ^ (α + 1) := by
              rw [mul_comm, ← Real.rpow_add_one hx₀_pos.ne']
            calc (∑ j : Fin J, Real.exp (v j) * ((α + 1) * x₀ * (x j) ^ α - x₀ ^ (α + 1)))
                = (α + 1) * x₀ * E - V * x₀ ^ (α + 1) := h1
              _ = (α + 1) * V * (x₀ * x₀ ^ α) - V * x₀ ^ (α + 1) := by rw [← hVx₀]; ring
              _ = (α + 1) * V * x₀ ^ (α + 1) - V * x₀ ^ (α + 1) := by rw [hrp]
              _ = α * (V * x₀ ^ (α + 1)) := by ring
          rw [← hlin_sum, Finset.mul_sum]
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
          · by_cases hj : x j = x₀
            · rw [hj]
              have hrp : x₀ * x₀ ^ α = x₀ ^ (α + 1) := by
                rw [mul_comm, ← Real.rpow_add_one hx₀_pos.ne']
              have h0 : (α + 1) * x₀ * x₀ ^ α - x₀ ^ (α + 1) = α * x₀ ^ (α + 1) := by
                calc (α + 1) * x₀ * x₀ ^ α - x₀ ^ (α + 1)
                    = (α + 1) * (x₀ * x₀ ^ α) - x₀ ^ (α + 1) := by ring
                  _ = (α + 1) * x₀ ^ (α + 1) - x₀ ^ (α + 1) := by rw [hrp]
                  _ = α * x₀ ^ (α + 1) := by ring
              rw [h0]; linarith
            · have hlt := mul_lt_mul_of_pos_left
                (rpow_tangent_strict hα hx₀_pos (hx_nn j) hj) (Real.exp_pos (v j))
              linarith
          · have hlt := mul_lt_mul_of_pos_left
              (rpow_tangent_strict hα hx₀_pos (hx_nn j₁) hj₁_ne) (Real.exp_pos (v j₁))
            linarith
        exact (mul_lt_mul_iff_right₀ hα).mp hα_mul
      have hp_lt_unif : m.profit 0 p < m.profit 0 (fun _ ↦ q₀) := by
        rw [hprof_p, hprof_unif]
        exact div_lt_div_of_pos_right (by linarith) (add_pos (Real.exp_pos ϑ) hE_pos)
      by_cases hq₀_eq : q₀ = qStar
      · exact hp_lt_unif.trans_eq (by rw [hq₀_eq]; exact congrArg (m.profit 0) hpStar_unif.symm)
      · exact hp_lt_unif.trans (h1D_le_star q₀ hq₀_lt hq₀_eq)

end VIMonopolyOptimality

end Papers.arxiv_1012_5836
end
