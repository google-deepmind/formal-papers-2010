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

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1012_5836.ComputationalMethods
public import Papers.arxiv_1012_5836.SecondDerivatives

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1012_5836.CoercivityAndFPI
import Papers.arxiv_1012_5836.JacobianNonsingularity
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Multi-Product Monopoly Markup Jacobians and Spectral-Radius Comparison (`EX:ConvExam`)

Formalization of Example `EX:ConvExam` in Section 3.4.1 of Morrow and Skerlos (`arXiv:1012.5836v1`,
`extendednummethods.tex`, lines 373–420): for the multi-product monopoly linear simple Logit model
(`monopolyLinearLogitModel`), we derive closed-form formulas for the BLP markup `etaMap`, its
rank-one Jacobian `etaJac`, and its exact spectral radius, contrast these with the
constant-across-`k` `zetaMap` whose Jacobian `zetaJac` vanishes identically at every stationary
price, and prove unique stationary-price existence together with regimes where `ρ(Dη(p_*)) > 1`
while `ρ(Dζ(p_*)) = 0`.

## Main declarations
- `Papers.arxiv_1012_5836.monopolyLinearLogitModel`,
  `monopolyLinearLogitModel_etaMap_eq`, `monopolyLinearLogitModel_etaJac_eq`,
  `monopolyLinearLogitModel_spectralRadius_etaJac`:
  multi-product monopoly linear simple Logit model, closed-form BLP markup, rank-one Jacobian, and
  exact spectral radius (`EX:ConvExam`).
- `Papers.arxiv_1012_5836.monopolyLinearLogitModel_zetaMap_eq`,
  `monopolyLinearLogitModel_zetaJac_eq_zero`,
  `monopolyLinearLogitModel_existsUnique_stationary`:
  `ζ`-markup formula, vanishing Jacobian `Dζ(p_*) = 0` at stationary prices, and unique stationary
  price with `ρ(Dη(p_*)) > 1` when outside-good valuation `ϑ` is sufficiently negative.

## Source correspondence
- `extendednummethods.tex`, Section 3.4.1 (lines 373–420):
  `EX:ConvExam`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix

section MonopolyConvergenceExample

/-- Multi-product monopoly simple logit model with `F = 1`, linear utility `w(p) = -α * p`,
product intercepts `v : Fin J → ℝ`, and outside-good utility `ϑ : ℝ` (`EX:ConvExam`). -/
noncomputable def monopolyLinearLogitModel {J : ℕ} (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) : MixedLogitModel Unit J 1 :=
  linearSimpleLogitModel (fun _ ↦ 0) cost hcost α v ϑ

lemma monopolyLinearLogitModel_def {J : ℕ} (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) :
    monopolyLinearLogitModel cost hcost α v ϑ =
      linearSimpleLogitModel (fun _ ↦ 0) cost hcost α v ϑ := rfl

@[simp] lemma monopolyLinearLogitModel_ςStar {J : ℕ} (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) :
    (monopolyLinearLogitModel cost hcost α v ϑ).ςStar = ⊤ := by
  rw [monopolyLinearLogitModel_def, linearSimpleLogitModel_ςStar]

lemma mem_priceDomain_monopolyLinearLogitModel_iff {J : ℕ} {cost : Fin J → ℝ}
    {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} {v : Fin J → ℝ} {ϑ : ℝ} {p : Fin J → ℝ} :
    p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain ↔ ∀ j, 0 < p j := by
  rw [monopolyLinearLogitModel_def, mem_priceDomain_linearSimpleLogitModel_iff]

private lemma monopolyLinearLogitModel_deriv {α : ℝ} (p : ℝ) :
    deriv (fun x : ℝ ↦ -α * x) p = -α := by
  simp

private lemma monopolyLinearLogitModel_expUtil {J : ℕ} (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) (j : Fin J) (q : ℝ) :
    (monopolyLinearLogitModel cost hcost α v ϑ).expUtil j () q = Real.exp (-α * q + v j) := by
  rw [(monopolyLinearLogitModel cost hcost α v ϑ).expUtil_of_lt (by
    rw [monopolyLinearLogitModel_def, linearSimpleLogitModel_def]; simp [ENNReal.ofReal_lt_top])]
  rw [monopolyLinearLogitModel_def, linearSimpleLogitModel_def]
  simp

private lemma monopolyLinearLogitModel_sum_prob_lt_one {J : ℕ} (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) (p : Fin J → ℝ) :
    ∑ j : Fin J, (monopolyLinearLogitModel cost hcost α v ϑ).logitProb j () p < 1 := by
  let m := monopolyLinearLogitModel cost hcost α v ϑ
  have hden_pos : 0 < m.denom () p := lt_of_lt_of_le (Real.exp_pos _) (m.exp_ϑ_le_denom () p)
  have hsum : ∑ j : Fin J, m.logitProb j () p =
      (∑ j : Fin J, m.expUtil j () (p j)) / m.denom () p := by
    simp_rw [m.logitProb_def, ← Finset.sum_div]
  rw [hsum, div_lt_one hden_pos, m.denom_def]
  have hϑ_eq : m.ϑ () = ϑ := rfl
  rw [hϑ_eq]
  linarith [Real.exp_pos ϑ]

private lemma monopolyLinearLogitModel_outside_eq {J : ℕ} (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (α : ℝ) (v : Fin J → ℝ) (ϑ : ℝ) (p : Fin J → ℝ) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    1 - ∑ j : Fin J, m.logitProb j () p = Real.exp ϑ / m.denom () p := by
  intro m
  have hden_pos : 0 < m.denom () p := lt_of_lt_of_le (Real.exp_pos _) (m.exp_ϑ_le_denom () p)
  have hsum : ∑ j : Fin J, m.logitProb j () p =
      (∑ j : Fin J, m.expUtil j () (p j)) / m.denom () p := by
    simp_rw [m.logitProb_def, ← Finset.sum_div]
  rw [hsum, m.denom_def]
  have hϑ_eq : m.ϑ () = ϑ := rfl
  rw [hϑ_eq]
  have hden_ne : Real.exp ϑ + ∑ j : Fin J, m.expUtil j () (p j) ≠ 0 := by
    simpa [m.denom_def, hϑ_eq] using hden_pos.ne'
  field_simp [hden_ne]; ring

private lemma eq_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {x y b : n → ℝ} (hA : A * A⁻¹ = 1) (hAx : A *ᵥ x = b) (hAy : A *ᵥ y = b) : x = y := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hA
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet
    (by rw [Matrix.mulVec_sub, hAx, hAy, sub_self]))

private lemma monopolyLinearLogitModel_hypotheses {J : ℕ} (cost : Fin J → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) :
    (monopolyLinearLogitModel cost hcost α v ϑ).IsMixedLogitUtility ∧
    (monopolyLinearLogitModel cost hcost α v ϑ).HasLeibnizRuleCondition ∧
    (monopolyLinearLogitModel cost hcost α v ϑ).HasStrictlyNegUtilityDeriv :=
  ⟨linearSimpleLogitModel_isMixedLogitUtility (firm := fun _ : Fin J ↦ (0 : Fin 1))
    (cost := cost) (hcost := hcost) hα v ϑ,
   linearSimpleLogitModel_hasLeibnizRuleCondition (firm := fun _ : Fin J ↦ (0 : Fin 1))
    (cost := cost) (hcost := hcost) hα v ϑ,
   linearSimpleLogitModel_hasStrictlyNegUtilityDeriv (firm := fun _ : Fin J ↦ (0 : Fin 1))
    (cost := cost) (hcost := hcost) hα v ϑ⟩

/-- Exact BLP markup formula for `monopolyLinearLogitModel` (`EX:ConvExam`):
`etaMap p k = α⁻¹ * (1 - ∑ j, P_j^L(p))⁻¹` for every `k` and `p ∈ priceDomain`. -/
theorem monopolyLinearLogitModel_etaMap_eq {J : ℕ} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hp : p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain) (k : Fin J) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    m.etaMap p k = α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () p)⁻¹ := by
  intro m
  obtain ⟨hm, hl, hsneg⟩ := monopolyLinearLogitModel_hypotheses cost hcost hα v ϑ
  let c : ℝ := α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () p)⁻¹
  have hsum_ne : 1 - ∑ j : Fin J, m.logitProb j () p ≠ 0 :=
    (sub_pos.mpr (monopolyLinearLogitModel_sum_prob_lt_one cost hcost α v ϑ p)).ne'
  have hsolve : (m.intraFirmJac p)ᵀ *ᵥ (fun _ ↦ c) = -m.choiceProbVec p := by
    ext i
    rw [m.intraFirmJac_transpose_eq hm hl hsneg hp, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    have hlam : m.lambdaDiag p i = -α * m.logitProb i () p := by
      have h := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ 0) cost hcost (fun _ x ↦ -α * x)
        v ϑ ⊤ bot_lt_top hp i
      simpa [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def,
        monopolyLinearLogitModel_deriv] using h
    have hom : ∀ j, m.omegaMat p i j = m.logitProb j () p := fun j ↦ by
      have hgam := simpleLogitModel_gammaMat_of_mem (fun _ ↦ 0) cost hcost (fun _ x ↦ -α * x)
        v ϑ ⊤ bot_lt_top hp j i
      have hprob_pos : 0 < m.logitProb i () p := m.logitProb_pos_of_mem_activeSet (by
        simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def, ENNReal.ofReal_lt_top])
      rw [m.omegaMat_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)]
      simp only [show m.firm i = m.firm j from rfl, ↓reduceIte]
      have hgam' : m.gammaMat p j i = -α * m.logitProb j () p * m.logitProb i () p := by
        simpa [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def,
          monopolyLinearLogitModel_deriv, mul_assoc, mul_comm, mul_left_comm] using hgam
      rw [hgam', hlam]
      field_simp [hα.ne', hprob_pos.ne']
    have hcp : m.choiceProb i p = m.logitProb i () p := by
      simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def]
    have hom_sum : ((m.omegaMat p) *ᵥ (fun _ ↦ c)) i =
        (∑ j : Fin J, m.logitProb j () p) * c := by
      simp only [Matrix.mulVec, dotProduct, hom]
      exact (Finset.sum_mul _ _ _).symm
    have hlam_i : ((m.lambdaMat p) *ᵥ (fun _ ↦ c)) i = m.lambdaDiag p i * c := by
      rw [MixedLogitModel.lambdaMat_def, Matrix.mulVec_diagonal]
    have hlam_om : ((m.lambdaMat p) *ᵥ ((m.omegaMat p) *ᵥ (fun _ ↦ c))) i =
        m.lambdaDiag p i * ((∑ j : Fin J, m.logitProb j () p) * c) := by
      rw [MixedLogitModel.lambdaMat_def, Matrix.mulVec_diagonal, hom_sum]
    simp only [Pi.sub_apply, hlam_i, hlam_om, hlam, Pi.neg_apply,
      MixedLogitModel.choiceProbVec_apply, hcp]
    dsimp [c]
    field_simp [hα.ne', hsum_ne]; ring
  have hunit : IsUnit (m.intraFirmJac p)ᵀ.det :=
    isUnit_iff_ne_zero.mpr (m.det_intraFirmJac_transpose_ne_zero hm hl hsneg hp)
  have heta : m.etaMap p = fun _ ↦ c := by
    rw [m.etaMap_def, Matrix.neg_mulVec]
    have hinv : (m.intraFirmJac p)ᵀ * ((m.intraFirmJac p)ᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hunit
    refine eq_of_mulVec_eq hinv ?_ hsolve
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact congr_fun heta k

/-- Exact rank-one Jacobian of `etaMap` for `monopolyLinearLogitModel` (`EX:ConvExam`):
`(etaJac p) k l = -exp(u_l(p_l) - ϑ) = -P_l^L(p) / (1 - ∑ j, P_j^L(p))`. -/
theorem monopolyLinearLogitModel_etaJac_eq {J : ℕ} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hp : p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain) (k l : Fin J) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    m.etaJac p k l = -(m.logitProb l () p / (1 - ∑ j : Fin J, m.logitProb j () p)) ∧
    m.etaJac p k l = -Real.exp (-α * p l + v l - ϑ) := by
  intro m
  have hform : ∀ q : Fin J → ℝ, q ∈ m.priceDomain →
      m.etaMap q k = α⁻¹ * (Real.exp ϑ)⁻¹ * m.denom () q := fun q hq ↦ by
    have heta := monopolyLinearLogitModel_etaMap_eq hα v ϑ hq k
    have hout := monopolyLinearLogitModel_outside_eq cost hcost α v ϑ q
    change m.etaMap q k = _ at heta
    change 1 - ∑ j : Fin J, m.logitProb j () q = Real.exp ϑ / m.denom () q at hout
    rw [heta, hout]
    have hden_pos : 0 < m.denom () q := lt_of_lt_of_le (Real.exp_pos _) (m.exp_ϑ_le_denom () q)
    field_simp [hα.ne', (Real.exp_pos ϑ).ne', hden_pos.ne']
  have hnhds : {t : ℝ | Function.update p l t ∈ m.priceDomain} ∈ 𝓝 (p l) := by
    have hopen : IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
      isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)
    filter_upwards [hopen.mem_nhds ((m.mem_priceDomain_iff.mp hp) l)] with t ht
    exact m.mem_priceDomain_update hp l ht.1 ht.2
  have hev : (fun t ↦ m.etaMap (Function.update p l t) k) =ᶠ[𝓝 (p l)]
      fun t ↦ α⁻¹ * (Real.exp ϑ)⁻¹ *
        (Real.exp ϑ + Real.exp (-α * t + v l) +
          ∑ j ∈ Finset.univ.erase l, m.expUtil j () (p j)) := by
    filter_upwards [hnhds] with t ht
    rw [hform _ ht, m.denom_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
    have hsum_er : (∑ j ∈ Finset.univ.erase l, m.expUtil j () (Function.update p l t j)) =
        ∑ j ∈ Finset.univ.erase l, m.expUtil j () (p j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hϑ_eq : m.ϑ () = ϑ := rfl
    rw [hsum_er, hϑ_eq, Function.update_self, monopolyLinearLogitModel_expUtil]
    ring
  have hexp_t : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t + v l))
      (-α * Real.exp (-α * p l + v l)) (p l) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -α * t + v l) (-α) (p l) := by
      simpa using ((hasDerivAt_id (p l)).const_mul (-α)).add_const (v l)
    simpa [mul_comm] using hlin.exp
  have hden_d : HasDerivAt (fun t : ℝ ↦
        α⁻¹ * (Real.exp ϑ)⁻¹ * (Real.exp ϑ + Real.exp (-α * t + v l) +
          ∑ j ∈ Finset.univ.erase l, m.expUtil j () (p j)))
      (α⁻¹ * (Real.exp ϑ)⁻¹ * (-α * Real.exp (-α * p l + v l))) (p l) := by
    have hd := ((hasDerivAt_const (p l) (Real.exp ϑ)).add hexp_t).add_const
      (∑ j ∈ Finset.univ.erase l, m.expUtil j () (p j))
    simpa using hd.const_mul (α⁻¹ * (Real.exp ϑ)⁻¹)
  have hjac : m.etaJac p k l = -Real.exp (-α * p l + v l - ϑ) := by
    rw [MixedLogitModel.etaJac_apply, partialDeriv_def, (hden_d.congr_of_eventuallyEq hev).deriv]
    rw [show -α * p l + v l - ϑ = (-α * p l + v l) - ϑ by ring, Real.exp_sub, Real.exp_add]
    field_simp [hα.ne', (Real.exp_pos ϑ).ne']
  refine ⟨?_, hjac⟩
  rw [hjac, monopolyLinearLogitModel_outside_eq, m.logitProb_def, monopolyLinearLogitModel_expUtil]
  have hden_pos : 0 < m.denom () p := lt_of_lt_of_le (Real.exp_pos _) (m.exp_ϑ_le_denom () p)
  rw [show -α * p l + v l - ϑ = (-α * p l + v l) + (-ϑ) by ring, Real.exp_add, Real.exp_neg]
  change -_ = -(Real.exp (-α * p l + v l) / m.denom () p / (Real.exp ϑ / m.denom () p))
  field_simp [hden_pos.ne', (Real.exp_pos ϑ).ne']

/-- Exact spectral radius of `etaJac p` for `monopolyLinearLogitModel` (`EX:ConvExam`):
`spectralRadius ℂ ((m.etaJac p).map Complex.ofRealHom)` equals
`ENNReal.ofReal ((∑ j, P_j^L(p)) / (1 - ∑ j, P_j^L(p)))` and
`ENNReal.ofReal (∑ j, exp (-α * p j + v j - ϑ))`. -/
theorem monopolyLinearLogitModel_spectralRadius_etaJac {J : ℕ} [NeZero J] {cost : Fin J → ℝ}
    {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hp : p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    spectralRadius ℂ ((m.etaJac p).map Complex.ofRealHom) =
      ENNReal.ofReal ((∑ j : Fin J, m.logitProb j () p) /
        (1 - ∑ j : Fin J, m.logitProb j () p)) ∧
    spectralRadius ℂ ((m.etaJac p).map Complex.ofRealHom) =
      ENNReal.ofReal (∑ j : Fin J, Real.exp (-α * p j + v j - ϑ)) := by
  intro m
  let w : Fin J → ℝ := fun l ↦ -Real.exp (-α * p l + v l - ϑ)
  let s : ℝ := ∑ l : Fin J, w l
  have hw_neg : ∀ l, w l < 0 := fun l ↦ neg_neg_iff_pos.mpr (Real.exp_pos _)
  have hs_neg : s < 0 :=
    Finset.sum_neg' (fun l _ ↦ (hw_neg l).le) ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩,
      Finset.mem_univ _, hw_neg _⟩
  have hjac_eq : m.etaJac p = Matrix.of fun _ l ↦ w l := by
    ext k l; exact (monopolyLinearLogitModel_etaJac_eq hα v ϑ hp k l).2
  have heig_s : (s : ℂ) ∈ spectrum ℂ ((m.etaJac p).map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩),
      ?_⟩
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hjac_eq, Matrix.of_apply,
      Complex.ofRealHom_eq_coe, mul_one, Pi.smul_apply, smul_eq_mul, s]
    push_cast; rfl
  have heig_only : ∀ μ ∈ spectrum ℂ ((m.etaJac p).map Complex.ofRealHom),
      ‖μ‖ ≤ |s| := fun μ hμ ↦ by
    obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · have hrow : ∀ k : Fin J, μ * z k = ∑ l : Fin J, (w l : ℂ) * z l := fun k ↦ by
        have hk := congr_fun hAz k
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hjac_eq, Matrix.of_apply,
          Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul] at hk
        exact hk.symm
      have hk₀ : Fin J := ⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩
      have hz_const : ∀ k : Fin J, z k = z hk₀ := fun k ↦ by
        have h1 := hrow k
        have h2 := hrow hk₀
        exact mul_left_cancel₀ hμ0 (h1.trans h2.symm)
      have hz0 : z hk₀ ≠ 0 := fun h0 ↦ hz (funext fun k ↦ (hz_const k).trans h0)
      have hsum_eq : μ * z hk₀ = (s : ℂ) * z hk₀ := by
        calc μ * z hk₀ = ∑ l : Fin J, (w l : ℂ) * z l := hrow hk₀
          _ = ∑ l : Fin J, (w l : ℂ) * z hk₀ := Finset.sum_congr rfl fun l _ ↦ by rw [hz_const l]
          _ = (∑ l : Fin J, (w l : ℂ)) * z hk₀ := (Finset.sum_mul _ _ _).symm
          _ = (s : ℂ) * z hk₀ := by simp [s]
      have hμ_eq : μ = (s : ℂ) := mul_right_cancel₀ hz0 hsum_eq
      rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs]
  have hrad_s : spectralRadius ℂ ((m.etaJac p).map Complex.ofRealHom) = ENNReal.ofReal |s| := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      simpa [← NNReal.coe_le_coe] using heig_only μ hμ
    · refine le_iSup₂_of_le (s : ℂ) heig_s ?_
      rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
      simp
  have hs_abs : |s| = ∑ j : Fin J, Real.exp (-α * p j + v j - ϑ) := by
    have hsum_neg : s = -∑ j : Fin J, Real.exp (-α * p j + v j - ϑ) := by
      dsimp [s, w]; rw [Finset.sum_neg_distrib]
    rw [hsum_neg, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
  have hprob_eq : (∑ j : Fin J, m.logitProb j () p) / (1 - ∑ j : Fin J, m.logitProb j () p) =
      ∑ j : Fin J, Real.exp (-α * p j + v j - ϑ) := by
    have hterm : ∀ j : Fin J, m.logitProb j () p / (1 - ∑ i : Fin J, m.logitProb i () p) =
        Real.exp (-α * p j + v j - ϑ) := fun j ↦ by
      have h := monopolyLinearLogitModel_etaJac_eq hα v ϑ hp j j
      change m.etaJac p j j = _ ∧ m.etaJac p j j = _ at h
      linarith
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hrad_s, hs_abs]
  exact ⟨by rw [hprob_eq], rfl⟩

/-- Exact `ζ`-markup identity for `monopolyLinearLogitModel` (`EX:ConvExam`):
`zetaMap p k = m.profit 0 p + α⁻¹` for every `k` and `p ∈ priceDomain`. -/
theorem monopolyLinearLogitModel_zetaMap_eq {J : ℕ} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hp : p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain) (k : Fin J) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    m.zetaMap p k = m.profit 0 p + α⁻¹ := by
  intro m
  obtain ⟨hm, hl, hsneg⟩ := monopolyLinearLogitModel_hypotheses cost hcost hα v ϑ
  have hlam : m.lambdaDiag p k = -α * m.logitProb k () p := by
    have h := simpleLogitModel_lambdaDiag_of_mem (fun _ ↦ 0) cost hcost (fun _ x ↦ -α * x)
      v ϑ ⊤ bot_lt_top hp k
    simpa [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def,
      monopolyLinearLogitModel_deriv] using h
  have hom : ∀ j, m.omegaMat p k j = m.logitProb j () p := fun j ↦ by
    have hgam := simpleLogitModel_gammaMat_of_mem (fun _ ↦ 0) cost hcost (fun _ x ↦ -α * x)
      v ϑ ⊤ bot_lt_top hp j k
    have hprob_pos : 0 < m.logitProb k () p := m.logitProb_pos_of_mem_activeSet (by
      simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def, ENNReal.ofReal_lt_top])
    rw [m.omegaMat_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp)]
    simp only [show m.firm k = m.firm j from rfl, ↓reduceIte]
    have hgam' : m.gammaMat p j k = -α * m.logitProb j () p * m.logitProb k () p := by
      simpa [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def,
        monopolyLinearLogitModel_deriv, mul_assoc, mul_comm, mul_left_comm] using hgam
    rw [hgam', hlam]
    field_simp [hα.ne', hprob_pos.ne']
  have hcp : m.choiceProb k p = m.logitProb k () p := by
    simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def]
  have hprob_pos : 0 < m.logitProb k () p := m.logitProb_pos_of_mem_activeSet (by
    simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def, ENNReal.ofReal_lt_top])
  rw [m.zetaMap_apply_of_inv (m.lambdaDiag_ne_zero_of_mem_priceDomain hm hl hsneg hp) k]
  simp_rw [hom]
  rw [m.profit_def, hlam, hcp]
  have hsum : (∑ j : Fin J, if m.firm j = 0 then m.choiceProb j p * (p j - m.cost j) else 0) =
      ∑ j : Fin J, m.logitProb j () p * (p j - m.cost j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfj : m.firm j = 0 := Subsingleton.elim _ _
    have hcpj : m.choiceProb j p = m.logitProb j () p := by
      simp [m, monopolyLinearLogitModel_def, linearSimpleLogitModel_def]
    simp [hfj, hcpj]
  rw [hsum]
  field_simp [hα.ne', hprob_pos.ne']; ring

/-- At any stationary price `p_* ∈ priceDomain` of `monopolyLinearLogitModel`, `(Dζ)(p_*) = 0`
and hence `spectralRadius ℂ ((Dζ)(p_*).map Complex.ofRealHom) = 0` (`EX:ConvExam`). -/
theorem monopolyLinearLogitModel_zetaJac_eq_zero {J : ℕ} {cost : Fin J → ℝ}
    {hcost : ∀ j, 0 ≤ cost j} {α : ℝ} (hα : 0 < α) (v : Fin J → ℝ) (ϑ : ℝ) {p : Fin J → ℝ}
    (hp : p ∈ (monopolyLinearLogitModel cost hcost α v ϑ).priceDomain)
    (hstat : (monopolyLinearLogitModel cost hcost α v ϑ).IsSimultaneouslyStationary p) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    m.zetaJac p = 0 ∧ spectralRadius ℂ ((m.zetaJac p).map Complex.ofRealHom) = 0 := by
  intro m
  obtain ⟨hm, hl, _⟩ := monopolyLinearLogitModel_hypotheses cost hcost hα v ϑ
  have hjac0 : m.zetaJac p = 0 := by
    ext k l
    have hnhds_l : {t : ℝ | Function.update p l t ∈ m.priceDomain} ∈ 𝓝 (p l) := by
      have hopen : IsOpen {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ςStar} :=
        isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)
      filter_upwards [hopen.mem_nhds ((m.mem_priceDomain_iff.mp hp) l)] with t ht
      exact m.mem_priceDomain_update hp l ht.1 ht.2
    have hev : (fun t ↦ m.zetaMap (Function.update p l t) k) =ᶠ[𝓝 (p l)]
        fun t ↦ m.profit 0 (Function.update p l t) + α⁻¹ := by
      filter_upwards [hnhds_l] with t ht
      exact monopolyLinearLogitModel_zetaMap_eq hα v ϑ ht k
    have hdiff_cp : ∀ j : Fin J, m.firm j = 0 →
        DifferentiableAt ℝ (fun t ↦ m.choiceProb j (Function.update p l t)) (p l) := fun j _ ↦ by
      have hc := m.contDiffOn_choiceProbVec_of_hasLeibnizRuleCondition hm hl
      have h1 : DifferentiableAt ℝ m.choiceProbVec p :=
        (hc.differentiableOn one_ne_zero p hp).differentiableAt (m.isOpen_priceDomain.mem_nhds hp)
      have h2 : DifferentiableAt ℝ (fun q : Fin J → ℝ ↦ m.choiceProbVec q j)
          (Function.update p l (p l)) := by
        rw [Function.update_eq_self]
        exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin J) (φ := fun _ ↦ ℝ)
          j).differentiableAt.comp p h1
      have hupd : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p l t) (p l) :=
        differentiableAt_pi.mpr fun i ↦ by
          by_cases hi : i = l
          · subst hi; simp
          · simp [hi]
      exact h2.comp (p l) hupd
    have hdiff : HasDerivAt (fun t ↦ m.profit 0 (Function.update p l t))
        (partialDeriv (m.profit 0) l p) (p l) := by
      rw [partialDeriv_def]
      exact (m.hasDerivAt_profit_of_hasDerivAt_choiceProb (Subsingleton.elim _ _)
        fun j hj ↦ (hdiff_cp j hj).hasDerivAt).differentiableAt.hasDerivAt
    have hdz : HasDerivAt (fun t ↦ m.zetaMap (Function.update p l t) k)
        (partialDeriv (m.profit 0) l p) (p l) :=
      (hdiff.add_const α⁻¹).congr_of_eventuallyEq hev
    rw [MixedLogitModel.zetaJac_apply, partialDeriv_def, hdz.deriv, Matrix.zero_apply]
    have hfl : m.firm l = 0 := Subsingleton.elim _ _
    have hst : m.combinedGrad p l = 0 := congr_fun hstat l
    rw [MixedLogitModel.combinedGrad_apply, hfl] at hst
    exact hst
  refine ⟨hjac0, ?_⟩
  rw [hjac0]
  have hmap0 : ((0 : Matrix (Fin J) (Fin J) ℝ).map Complex.ofRealHom) = 0 := by
    ext i j; simp
  rw [hmap0, spectrum.spectralRadius_zero]

/-- Existence and uniqueness of stationary prices `p_*` for `monopolyLinearLogitModel` with
`ρ(Dη(p_*)) > 1` when `ϑ < log (∑ j, exp(-α c_j + v_j)) - 2` (`EX:ConvExam`). -/
theorem monopolyLinearLogitModel_existsUnique_stationary {J : ℕ} [NeZero J]
    {cost : Fin J → ℝ} (hcost : ∀ j, 0 ≤ cost j) {α : ℝ} (hα : 0 < α)
    (v : Fin J → ℝ) (ϑ : ℝ) :
    let m := monopolyLinearLogitModel cost hcost α v ϑ
    (∃! p : Fin J → ℝ, p ∈ m.priceDomain ∧ m.IsSimultaneouslyStationary p ∧
      (∀ k, p k = m.cost k + α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () p)⁻¹)) ∧
    (ϑ < Real.log (∑ j : Fin J, Real.exp (-α * cost j + v j)) - 2 →
      ∃ p ∈ m.priceDomain, m.IsSimultaneouslyStationary p ∧
        (1 : ℝ≥0∞) < spectralRadius ℂ ((m.etaJac p).map Complex.ofRealHom)) := by
  intro m
  obtain ⟨hm, hl, hsneg⟩ := monopolyLinearLogitModel_hypotheses cost hcost hα v ϑ
  let S : ℝ := ∑ j : Fin J, Real.exp (-α * cost j + v j)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let g : ℝ → ℝ := fun r ↦ r - α⁻¹ - α⁻¹ * (S * Real.exp (-ϑ)) * Real.exp (-α * r)
  have hg_cont : Continuous g := by
    refine (continuous_id.sub continuous_const).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hg_mono : StrictMono g := fun x y hxy ↦ by
    have hexp : Real.exp (-α * y) < Real.exp (-α * x) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hcoeff : 0 < α⁻¹ * (S * Real.exp (-ϑ)) := mul_pos (inv_pos.mpr hα)
      (mul_pos hS_pos (Real.exp_pos _))
    dsimp [g]; linarith [mul_lt_mul_of_pos_left hexp hcoeff]
  have hg_at0 : g (α⁻¹) < 0 := by
    dsimp [g]; rw [sub_self, zero_sub]
    exact neg_neg_iff_pos.mpr (mul_pos (mul_pos (inv_pos.mpr hα)
      (mul_pos hS_pos (Real.exp_pos _))) (Real.exp_pos _))
  let U : ℝ := α⁻¹ + α⁻¹ * (S * Real.exp (-ϑ)) + 1
  have hU_gt : α⁻¹ < U := by
    have : 0 < α⁻¹ * (S * Real.exp (-ϑ)) := mul_pos (inv_pos.mpr hα)
      (mul_pos hS_pos (Real.exp_pos _))
    dsimp [U]; linarith
  have hg_atU : 0 < g U := by
    have hU_nonneg : 0 ≤ U := by
      have : 0 < α⁻¹ * (S * Real.exp (-ϑ)) := mul_pos (inv_pos.mpr hα)
        (mul_pos hS_pos (Real.exp_pos _))
      dsimp [U]; positivity
    have hexp_le : Real.exp (-α * U) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, hU_nonneg])
    have hcoeff : 0 < α⁻¹ * (S * Real.exp (-ϑ)) := mul_pos (inv_pos.mpr hα)
      (mul_pos hS_pos (Real.exp_pos _))
    have hmul : (α⁻¹ * (S * Real.exp (-ϑ))) * Real.exp (-α * U) ≤ α⁻¹ * (S * Real.exp (-ϑ)) :=
      mul_le_of_le_one_right hcoeff.le hexp_le
    dsimp [g, U] at *; linarith
  obtain ⟨rStar, hrStar_mem, hrStar_eq⟩ := intermediate_value_Icc hU_gt.le hg_cont.continuousOn
    ⟨hg_at0.le, hg_atU.le⟩
  have hrStar_gt : α⁻¹ < rStar := by
    rcases eq_or_lt_of_le hrStar_mem.1 with rfl | hlt
    · exact absurd hrStar_eq hg_at0.ne
    · exact hlt
  have hrStar_fixed : rStar - α⁻¹ = α⁻¹ * S * Real.exp (-α * rStar - ϑ) := by
    have h0 : rStar - α⁻¹ = α⁻¹ * (S * Real.exp (-ϑ)) * Real.exp (-α * rStar) :=
      sub_eq_zero.mp hrStar_eq
    rw [h0, show -α * rStar - ϑ = (-ϑ) + (-α * rStar) by ring, Real.exp_add]
    ring
  have hsum_exp_fn : ∀ r : ℝ, ∑ j : Fin J, m.expUtil j () (cost j + r) = S * Real.exp (-α * r) :=
    fun r ↦ by
      calc ∑ j : Fin J, m.expUtil j () (cost j + r)
          = ∑ j : Fin J, Real.exp (-α * cost j + v j) * Real.exp (-α * r) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [monopolyLinearLogitModel_expUtil, ← Real.exp_add]; congr 1; ring
        _ = S * Real.exp (-α * r) := (Finset.sum_mul _ _ _).symm
  have hη_at_r : ∀ r : ℝ, (∀ j, 0 < cost j + r) →
      α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () (fun j ↦ cost j + r))⁻¹ =
        α⁻¹ + α⁻¹ * S * Real.exp (-α * r - ϑ) := fun r _ ↦ by
    rw [monopolyLinearLogitModel_outside_eq, m.denom_def]
    have hϑ_eq : m.ϑ () = ϑ := rfl
    rw [hϑ_eq, hsum_exp_fn r, show -α * r - ϑ = (-α * r) + (-ϑ) by ring, Real.exp_add,
      Real.exp_neg]
    field_simp [hα.ne', (Real.exp_pos ϑ).ne']
  let pStar : Fin J → ℝ := fun j ↦ cost j + rStar
  have hpStar_dom : pStar ∈ m.priceDomain := mem_priceDomain_monopolyLinearLogitModel_iff.mpr
    fun j ↦ add_pos_of_nonneg_of_pos (hcost j) (lt_trans (inv_pos.mpr hα) hrStar_gt)
  have hpStar_eq : ∀ k, pStar k = m.cost k + α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () pStar)⁻¹ :=
    fun k ↦ by
      have hcost_eq : m.cost k = cost k := rfl
      rw [hcost_eq, hη_at_r rStar fun j ↦
        add_pos_of_nonneg_of_pos (hcost j) (lt_trans (inv_pos.mpr hα) hrStar_gt)]
      change cost k + rStar = cost k + (α⁻¹ + α⁻¹ * S * Real.exp (-α * rStar - ϑ))
      linarith [hrStar_fixed]
  have hpStar_stat : m.IsSimultaneouslyStationary pStar := by
    rw [m.isSimultaneouslyStationary_iff]
    ext k
    have hres0 : m.residualEta pStar = 0 := funext fun j ↦ by
      rw [MixedLogitModel.residualEta_apply]
      have heta_j := monopolyLinearLogitModel_etaMap_eq hα v ϑ hpStar_dom j
      change m.etaMap pStar j = _ at heta_j
      have hp_j := hpStar_eq j
      rw [heta_j, hp_j]
      change m.cost j + α⁻¹ * (1 - ∑ i : Fin J, m.logitProb i () pStar)⁻¹ - m.cost j -
        α⁻¹ * (1 - ∑ i : Fin J, m.logitProb i () pStar)⁻¹ = 0
      ring
    have hpi := congr_fun (m.residualPi_eq_intraFirmJac_transpose_mulVec_residualEta
      hm hl hsneg hpStar_dom) k
    rw [hres0, Matrix.mulVec_zero] at hpi
    simpa [MixedLogitModel.residualPi_apply] using hpi
  have hp_stat_iff : ∀ p ∈ m.priceDomain, m.IsSimultaneouslyStationary p →
      ∃ r : ℝ, (∀ j, p j = cost j + r) ∧ g r = 0 := fun p hp hstat ↦ by
    have hres0 : m.residualEta p = 0 := by
      have hpi0 : m.residualPi p = 0 := hstat
      exact (m.residualPi_eq_zero_iff_residualEta_eq_zero hm hl hsneg hp).mp hpi0
    let r : ℝ := α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () p)⁻¹
    refine ⟨r, fun j ↦ ?_, ?_⟩
    · have h0 := congr_fun hres0 j
      rw [MixedLogitModel.residualEta_apply, monopolyLinearLogitModel_etaMap_eq hα v ϑ hp j,
        Pi.zero_apply] at h0
      have hcost_eq : m.cost j = cost j := rfl
      linarith [h0]
    · have hp_eq : p = fun j ↦ cost j + r := funext fun j ↦ by
        have h0 := congr_fun hres0 j
        rw [MixedLogitModel.residualEta_apply, monopolyLinearLogitModel_etaMap_eq hα v ϑ hp j,
          Pi.zero_apply] at h0
        have hcost_eq : m.cost j = cost j := rfl
        linarith [h0]
      have hr_eq : r = α⁻¹ * (1 - ∑ j : Fin J, m.logitProb j () (fun j ↦ cost j + r))⁻¹ := by
        rw [← hp_eq]
      have hpos_r : ∀ j, 0 < cost j + r := fun j ↦ by
        have hmem := (mem_priceDomain_monopolyLinearLogitModel_iff.mp hp) j
        simpa [hp_eq] using hmem
      rw [hη_at_r r hpos_r] at hr_eq
      dsimp [g]
      rw [show -α * r - ϑ = (-ϑ) + (-α * r) by ring, Real.exp_add] at hr_eq
      linarith [hr_eq]
  refine ⟨⟨pStar, ⟨hpStar_dom, hpStar_stat, hpStar_eq⟩, fun p ⟨hp, hstat, _⟩ ↦ ?_⟩, fun hϑ ↦ ?_⟩
  · obtain ⟨r, hpr, hgr⟩ := hp_stat_iff p hp hstat
    have hr_eq : r = rStar := hg_mono.injective (hgr.trans hrStar_eq.symm)
    ext j; rw [hpr j, hr_eq]
  · refine ⟨pStar, hpStar_dom, hpStar_stat, ?_⟩
    rw [(monopolyLinearLogitModel_spectralRadius_etaJac hα v ϑ hpStar_dom).2,
      ENNReal.one_lt_ofReal]
    have hsum_prob : (∑ j : Fin J, Real.exp (-α * pStar j + v j - ϑ)) =
        S * Real.exp (-α * rStar - ϑ) := by
      calc ∑ j : Fin J, Real.exp (-α * pStar j + v j - ϑ)
          = ∑ j : Fin J, Real.exp (-α * cost j + v j) * Real.exp (-α * rStar - ϑ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Real.exp_add]; congr 1; dsimp [pStar]; ring
        _ = S * Real.exp (-α * rStar - ϑ) := (Finset.sum_mul _ _ _).symm
    rw [hsum_prob]
    have hexp_gt : Real.exp 2 < S * Real.exp (-ϑ) := by
      have hlog : 2 < Real.log S - ϑ := by linarith
      rw [← Real.exp_lt_exp, Real.exp_sub, Real.exp_log hS_pos, div_eq_mul_inv,
        ← Real.exp_neg] at hlog
      exact hlog
    have hval : α * rStar - 1 = S * Real.exp (-α * rStar - ϑ) := by
      have hmul := congrArg (α * ·) hrStar_fixed
      rw [mul_sub, mul_inv_cancel₀ hα.ne', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα.ne',
        one_mul] at hmul
      exact hmul
    by_contra hle
    have hle' : α * rStar - 1 ≤ 1 := by linarith [not_lt.mp hle]
    have hr_le : α * rStar ≤ 2 := by linarith
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-α * rStar) := Real.exp_le_exp.mpr (by linarith)
    have hS_prod : Real.exp 2 * Real.exp (-2) < (S * Real.exp (-ϑ)) * Real.exp (-α * rStar) :=
      mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hexp_gt hexp_ge (Real.exp_pos _)
        (mul_nonneg hS_pos.le (Real.exp_pos _).le)
    have hS_eq : (S * Real.exp (-ϑ)) * Real.exp (-α * rStar) = S * Real.exp (-α * rStar - ϑ) := by
      rw [show -α * rStar - ϑ = (-ϑ) + (-α * rStar) by ring, Real.exp_add]; ring
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, hS_eq] at hS_prod
    linarith [not_lt.mp hle]

end MonopolyConvergenceExample

end Papers.arxiv_1012_5836
end
