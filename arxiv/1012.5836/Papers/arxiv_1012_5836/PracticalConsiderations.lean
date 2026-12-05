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
public import Papers.arxiv_1012_5836.SecondDerivatives

import Papers.arxiv_1012_5836.CoercivityAndFPI
import Papers.arxiv_1012_5836.JacobianNonsingularity

/-!
# Practical Considerations: Finite-Sample Matrices, Truncation Singularity, and Termination

Formalization of Section 3.4.3 of Morrow and Skerlos (`arXiv:1012.5836v1`,
`extendednummethods.tex`, lines 487–556): finite-sample matrix representations (`sampleLogitMat`,
`sampleDerivMat`, `sampleVelMat`) for choice probabilities, diagonal sensitivities `Λ`, and
cross-derivative matrices `Γ̃` (`TAB:FlopCounts`), truncation-induced singularities when choice
probabilities vanish or prices exceed `ς_*` (`SUBSEC:Truncation`), and termination residual
inequalities bounding `‖combinedGrad p‖_∞` by `‖residualEta p‖_∞` and `‖residualZeta p‖_∞`
(`TermInequalities`, `SUBSEC:Termination`).

## Main declarations
- `Papers.arxiv_1012_5836.MixedLogitModel.sampleLogitMat`, `sampleDerivMat`, `sampleVelMat`,
  `finiteSample_choiceProbVec_eq`, `finiteSample_lambdaDiag_eq`, `finiteSample_gammaMat_eq`:
  finite-sample matrix evaluation identities (`TAB:FlopCounts`).
- `Papers.arxiv_1012_5836.MixedLogitModel.singularity_of_choiceProb_eq_zero`,
  `combinedGradJac_eq_zero_of_ςStar_lt`:
  truncation singularity of `Λ`, second-derivative blocks, and `combinedGradJac`
  (`SUBSEC:Truncation`).
- `Papers.arxiv_1012_5836.MixedLogitModel.norm_combinedGrad_le_of_norm_residualEta`,
  `norm_combinedGrad_le_of_norm_residualZeta`:
  `ℓ_∞` termination residual bounds (`TermInequalities`, `SUBSEC:Termination`).

## Source correspondence
- `extendednummethods.tex`, Section 3.4.3 (lines 487–556):
  `SUBSEC:PreliminaryConsiderations`, `TAB:FlopCounts`, `SUBSEC:Truncation`,
  `SUBSEC:Termination`, `TermInequalities`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix

section PracticalConsiderations

namespace MixedLogitModel

section FiniteSampleMatrices

variable {J F S : ℕ} [NeZero S] (firm : Fin J → Fin F) (cost : Fin J → ℝ)
  (hcost : ∀ j, 0 ≤ cost j) (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ)
  (ϑ : Fin S → ℝ) (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s)

/-- The `S × J` sample logit probability matrix `L(p)` with entry `L(p)_{s, j} = P_j^L(s, p)`
(`TAB:FlopCounts`). -/
noncomputable def sampleLogitMat (p : Fin J → ℝ) : Matrix (Fin S) (Fin J) ℝ :=
  let m := finiteSampleModel firm cost hcost w v ϑ ς hς
  Matrix.of fun s j ↦ m.logitProb j s p

theorem sampleLogitMat_def (p : Fin J → ℝ) :
    sampleLogitMat firm cost hcost w v ϑ ς hς p =
      Matrix.of fun s j ↦ (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb j s p := rfl

@[simp] theorem sampleLogitMat_apply (p : Fin J → ℝ) (s : Fin S) (j : Fin J) :
    sampleLogitMat firm cost hcost w v ϑ ς hς p s j =
      (finiteSampleModel firm cost hcost w v ϑ ς hς).logitProb j s p := rfl

/-- The `S × J` sample utility-derivative matrix `D(p)` with entry
`D(p)_{s, j} = 1_{p_j < ς_s} (D w_j)(s, p_j)` (`TAB:FlopCounts`). -/
noncomputable def sampleDerivMat (w : Fin J → Fin S → ℝ → ℝ) (ς : Fin S → ℝ≥0∞)
    (p : Fin J → ℝ) : Matrix (Fin S) (Fin J) ℝ :=
  Matrix.of fun s j ↦ if ENNReal.ofReal (p j) < ς s then deriv (w j s) (p j) else 0

omit [NeZero S] in
theorem sampleDerivMat_def (w : Fin J → Fin S → ℝ → ℝ) (ς : Fin S → ℝ≥0∞) (p : Fin J → ℝ) :
    sampleDerivMat w ς p =
      Matrix.of fun s j ↦ if ENNReal.ofReal (p j) < ς s then deriv (w j s) (p j) else 0 := rfl

omit [NeZero S] in
@[simp] theorem sampleDerivMat_apply (w : Fin J → Fin S → ℝ → ℝ) (ς : Fin S → ℝ≥0∞)
    (p : Fin J → ℝ) (s : Fin S) (j : Fin J) :
    sampleDerivMat w ς p s j =
      if ENNReal.ofReal (p j) < ς s then deriv (w j s) (p j) else 0 := rfl

/-- The `S × J` Hadamard-product velocity matrix `V(p) = L(p) ⊙ D(p)` (`TAB:FlopCounts`). -/
noncomputable def sampleVelMat (p : Fin J → ℝ) : Matrix (Fin S) (Fin J) ℝ :=
  Matrix.of fun s j ↦
    sampleLogitMat firm cost hcost w v ϑ ς hς p s j * sampleDerivMat w ς p s j

theorem sampleVelMat_def (p : Fin J → ℝ) :
    sampleVelMat firm cost hcost w v ϑ ς hς p =
      Matrix.of fun s j ↦
        sampleLogitMat firm cost hcost w v ϑ ς hς p s j * sampleDerivMat w ς p s j := rfl

@[simp] theorem sampleVelMat_apply (p : Fin J → ℝ) (s : Fin S) (j : Fin J) :
    sampleVelMat firm cost hcost w v ϑ ς hς p s j =
      sampleLogitMat firm cost hcost w v ϑ ς hς p s j * sampleDerivMat w ς p s j := rfl

/-- Finite-sample identity `P(p) = S⁻¹ L(p)ᵀ 1` (`TAB:FlopCounts`). -/
theorem finiteSample_choiceProbVec_eq (p : Fin J → ℝ) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).choiceProbVec p =
      (S : ℝ)⁻¹ • ((sampleLogitMat firm cost hcost w v ϑ ς hς p)ᵀ *ᵥ fun _ ↦ 1) := by
  let m := finiteSampleModel firm cost hcost w v ϑ ς hς
  ext j
  rw [choiceProbVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hint : m.choiceProb j p = (S : ℝ)⁻¹ * ∑ s : Fin S, m.logitProb j s p :=
    finiteSampleModel_choiceProb firm cost hcost w v ϑ ς hς j p
  rw [hint]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [m]

/-- Finite-sample identity `λ_j(p) = S⁻¹ (V(p)ᵀ 1)_j` (`TAB:FlopCounts`). -/
theorem finiteSample_lambdaDiag_eq (p : Fin J → ℝ) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).lambdaDiag p =
      (S : ℝ)⁻¹ • ((sampleVelMat firm cost hcost w v ϑ ς hς p)ᵀ *ᵥ fun _ ↦ 1) := by
  ext j
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [finiteSampleModel_lambdaDiag firm cost hcost w v ϑ ς hς p j]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : ENNReal.ofReal (p j) < ς s
  · simp only [Matrix.transpose_apply, sampleVelMat_apply, sampleLogitMat_apply,
      sampleDerivMat_apply, hs, ↓reduceIte, mul_one]
    ring
  · simp only [Matrix.transpose_apply, sampleVelMat_apply, sampleLogitMat_apply,
      sampleDerivMat_apply, hs, ↓reduceIte, mul_zero, zero_mul]

/-- Finite-sample identity `Γ̃(p)_{k,l} = S⁻¹ (L(p)ᵀ V(p))_{k,l}` (`TAB:FlopCounts`). -/
theorem finiteSample_gammaMat_eq (p : Fin J → ℝ) (k l : Fin J) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).gammaMat p k l =
      (S : ℝ)⁻¹ * ((sampleLogitMat firm cost hcost w v ϑ ς hς p)ᵀ *
        sampleVelMat firm cost hcost w v ϑ ς hς p) k l := by
  let m := finiteSampleModel firm cost hcost w v ϑ ς hς
  rw [finiteSampleModel_gammaMat firm cost hcost w v ϑ ς hς p k l, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsl : ENNReal.ofReal (p l) < ς s
  · by_cases hsk : ENNReal.ofReal (p k) < ς s
    · simp only [Matrix.transpose_apply, sampleVelMat_apply, sampleLogitMat_apply,
        sampleDerivMat_apply, hsk, hsl, and_self, ↓reduceIte]
      ring
    · have h0 : m.logitProb k s p = 0 :=
        m.logitProb_eq_zero_of_notMem_activeSet (by simpa [m, activeSet_def] using hsk)
      have hnot : ¬(ENNReal.ofReal (p k) < ς s ∧ ENNReal.ofReal (p l) < ς s) := fun h ↦ hsk h.1
      simp only [Matrix.transpose_apply, sampleVelMat_apply, sampleLogitMat_apply,
        sampleDerivMat_apply, hnot, ↓reduceIte]
      change 0 = m.logitProb k s p * _
      rw [h0, zero_mul]
  · simp only [Matrix.transpose_apply, sampleVelMat_apply, sampleLogitMat_apply,
      sampleDerivMat_apply, hsl, and_false, ↓reduceIte, mul_zero]

end FiniteSampleMatrices

section TruncationAndTermination

variable {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ} (m : MixedLogitModel Θ J F)

/-- Truncation singularity (`SUBSEC:Truncation`): whenever `m.choiceProb j p = 0`,
`m.lambdaDiag p j = 0`, `(m.lambdaMat p).det = 0`, and both row `j` and column `j` of
`m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ` vanish identically. -/
theorem singularity_of_choiceProb_eq_zero (hm : m.IsMixedLogitUtility)
    {p : Fin J → ℝ} {j : Fin J} (hj : m.choiceProb j p = 0) :
    m.lambdaDiag p j = 0 ∧ (m.lambdaMat p).det = 0 ∧
      ∀ l : Fin J,
        (m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ) j l = 0 ∧
          (m.xiMat p + (2 : ℝ) • m.psiMat p + (m.intraFirmXi p)ᵀ) l j = 0 := by
  have hae : (fun θ ↦ m.logitProb j θ p) =ᵐ[m.μ] 0 :=
    m.logitProb_ae_eq_zero_of_choiceProb_eq_zero hm hj
  have hlam : m.lambdaDiag p j = 0 := by
    rw [lambdaDiag_apply]
    exact MeasureTheory.integral_eq_zero_of_ae (by
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with θ hθ; simp [hθ])
  refine ⟨hlam, ?_, m.zeroSecondDers_of_choiceProb_eq_zero hm hj⟩
  rw [lambdaMat_def, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hlam

/-- Truncation singularity for `m.combinedGradJac p` (`SUBSEC:Truncation`): when `p` prices
product `j` strictly past the essential reservation-price supremum `m.ςStar < ENNReal.ofReal (p j)`,
`m.choiceProb j` and `m.combinedGrad` vanish on a neighborhood of `p`, so row `j` and column `j`
of `m.combinedGradJac p` vanish identically. -/
theorem combinedGradJac_eq_zero_of_ςStar_lt {p : Fin J → ℝ} {j : Fin J}
    (hj : m.ςStar < ENNReal.ofReal (p j)) (l : Fin J) :
    m.choiceProb j p = 0 ∧ m.combinedGradJac p j l = 0 ∧ m.combinedGradJac p l j = 0 := by
  have hj_zero_of : ∀ q : Fin J → ℝ, m.ςStar < ENNReal.ofReal (q j) →
      m.choiceProb j q = 0 := fun q hqj ↦ by
    rw [choiceProb_def]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [m.ae_le_ςStar] with θ hθ
    exact m.logitProb_eq_zero_of_notMem_activeSet (not_lt.mpr (hθ.trans hqj.le))
  have hcp0 : m.choiceProb j p = 0 := hj_zero_of p hj
  have hcol : ∀ q : Fin J → ℝ, m.ςStar < ENNReal.ofReal (q j) →
      m.combinedGrad q j = 0 := fun q hqj ↦ by
    rw [combinedGrad_apply, partialDeriv_def]
    have hev : (fun t ↦ m.profit (m.firm j) (Function.update q j t)) =ᶠ[𝓝 (q j)]
        fun _ ↦ ∑ i ∈ Finset.univ.erase j,
          if m.firm i = m.firm j then m.choiceProb i q * (q i - m.cost i) else 0 := by
      have hopen : IsOpen {t : ℝ | m.ςStar < ENNReal.ofReal t} :=
        isOpen_Ioi.preimage ENNReal.continuous_ofReal
      filter_upwards [hopen.mem_nhds hqj] with t ht
      rw [profit_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self]
      have hcp_t : m.choiceProb j (Function.update q j t) = 0 :=
        hj_zero_of _ (by simpa [Function.update_self] using ht)
      have hsum_er : (∑ i ∈ Finset.univ.erase j,
            if m.firm i = m.firm j then
              m.choiceProb i (Function.update q j t) * (Function.update q j t i - m.cost i)
            else 0) =
          ∑ i ∈ Finset.univ.erase j,
            if m.firm i = m.firm j then m.choiceProb i q * (q i - m.cost i) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        by_cases hfi : m.firm i = m.firm j
        · simp only [hfi, ↓reduceIte, Function.update_of_ne hij]
          have hcp_i : m.choiceProb i (Function.update q j t) = m.choiceProb i q := by
            rw [choiceProb_def, choiceProb_def]
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [m.ae_le_ςStar] with θ hθ
            have hexp_eq : m.expUtil j θ t = 0 := m.expUtil_of_le (hθ.trans ht.le)
            have hexp_q : m.expUtil j θ (q j) = 0 := m.expUtil_of_le (hθ.trans hqj.le)
            have hden : m.denom θ (Function.update q j t) = m.denom θ q := by
              rw [denom_def, denom_def,
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                Function.update_self, hexp_eq, hexp_q]
              congr 2
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
            rw [logitProb_def, logitProb_def, Function.update_of_ne hij, hden]
          rw [hcp_i]
        · simp [hfi]
      simp [hcp_t, hsum_er]
    rw [hev.deriv_eq, deriv_const]
  have hrow_j : m.combinedGradJac p j l = 0 := by
    rw [combinedGradJac_apply, partialDeriv_def]
    by_cases hlj : l = j
    · subst hlj
      have hev : (fun t ↦ m.combinedGrad (Function.update p l t) l) =ᶠ[𝓝 (p l)] fun _ ↦ 0 := by
        have hopen : IsOpen {t : ℝ | m.ςStar < ENNReal.ofReal t} :=
          isOpen_Ioi.preimage ENNReal.continuous_ofReal
        filter_upwards [hopen.mem_nhds hj] with t ht
        exact hcol (Function.update p l t) (by simpa [Function.update_self] using ht)
      rw [hev.deriv_eq, deriv_const]
    · have hev : (fun t ↦ m.combinedGrad (Function.update p l t) j) =ᶠ[𝓝 (p l)] fun _ ↦ 0 :=
        Filter.Eventually.of_forall fun t ↦
          hcol (Function.update p l t) (by simpa [Function.update_of_ne (Ne.symm hlj)] using hj)
      rw [hev.deriv_eq, deriv_const]
  have hcol_j : m.combinedGradJac p l j = 0 := by
    rw [combinedGradJac_apply, partialDeriv_def]
    by_cases hlj : l = j
    · subst hlj
      have hev : (fun t ↦ m.combinedGrad (Function.update p l t) l) =ᶠ[𝓝 (p l)] fun _ ↦ 0 := by
        have hopen : IsOpen {t : ℝ | m.ςStar < ENNReal.ofReal t} :=
          isOpen_Ioi.preimage ENNReal.continuous_ofReal
        filter_upwards [hopen.mem_nhds hj] with t ht
        exact hcol (Function.update p l t) (by simpa [Function.update_self] using ht)
      rw [hev.deriv_eq, deriv_const]
    · have hopen : IsOpen {t : ℝ | m.ςStar < ENNReal.ofReal t} :=
        isOpen_Ioi.preimage ENNReal.continuous_ofReal
      have hconst_grad : (fun t ↦ m.combinedGrad (Function.update p j t) l) =ᶠ[𝓝 (p j)]
          fun _ ↦ m.combinedGrad p l := by
        filter_upwards [hopen.mem_nhds hj] with t ht
        have hprof_eq : (fun r ↦ m.profit (m.firm l) (Function.update (Function.update p j t) l r))
            =ᶠ[𝓝 (p l)] fun r ↦ m.profit (m.firm l) (Function.update p l r) := by
          refine Filter.Eventually.of_forall fun r ↦ ?_
          dsimp only
          rw [profit_def, profit_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hfi : m.firm i = m.firm l
          · simp only [hfi, ↓reduceIte]
            by_cases hij : i = j
            · subst hij
              have h1 : m.choiceProb i (Function.update (Function.update p i t) l r) = 0 :=
                hj_zero_of _ (by
                  rw [Function.update_of_ne (Ne.symm hlj), Function.update_self]; exact ht)
              have h2 : m.choiceProb i (Function.update p l r) = 0 :=
                hj_zero_of _ (by rw [Function.update_of_ne (Ne.symm hlj)]; exact hj)
              simp [h1, h2]
            · have hupd : Function.update (Function.update p j t) l r =
                  Function.update (Function.update p l r) j t :=
                Function.update_comm (Ne.symm hlj) t r p
              have hcp : m.choiceProb i (Function.update (Function.update p j t) l r) =
                  m.choiceProb i (Function.update p l r) := by
                rw [hupd, choiceProb_def, choiceProb_def]
                refine MeasureTheory.integral_congr_ae ?_
                filter_upwards [m.ae_le_ςStar] with θ hθ
                have hden : m.denom θ (Function.update (Function.update p l r) j t) =
                    m.denom θ (Function.update p l r) := by
                  rw [denom_def, denom_def,
                    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                    Function.update_self, Function.update_of_ne (Ne.symm hlj),
                    m.expUtil_of_le (hθ.trans ht.le), m.expUtil_of_le (hθ.trans hj.le)]
                  congr 2
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
                rw [logitProb_def, logitProb_def, Function.update_of_ne hij, hden]
              rw [hcp, hupd, Function.update_of_ne hij]
          · simp [hfi]
        rw [combinedGrad_apply, combinedGrad_apply, partialDeriv_def, partialDeriv_def,
          Function.update_of_ne hlj]
        exact hprof_eq.deriv_eq
      rw [hconst_grad.deriv_eq, deriv_const]
  exact ⟨hcp0, hrow_j, hcol_j⟩

section TerminationWithLinftyNorm

open scoped Matrix.Norms.Operator

/-- Termination inequality relating BLP residual norm `‖residualEta p‖` to `‖combinedGrad p‖`
(`TermInequalities`, `SUBSEC:Termination`). -/
theorem norm_combinedGrad_le_of_norm_residualEta [NeZero J]
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.combinedGrad p‖ ≤ 2 * (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |m.lambdaDiag p j|) *
      ‖m.residualEta p‖ := by
  have hrel := m.residualPi_eq_intraFirmJac_transpose_mulVec_residualEta hm hl hsneg hp
  have hpi : m.combinedGrad p = (m.intraFirmJac p)ᵀ *ᵥ m.residualEta p := by
    ext j; simpa [residualPi_apply] using congr_fun hrel j
  rw [hpi, m.intraFirmJac_transpose_eq hm hl hsneg hp, ← Matrix.mulVec_mulVec]
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
  have hlamMax_nn : 0 ≤ lamMax :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ (0 : Fin J)))
  have hrow1 : ‖(1 - m.omegaMat p) *ᵥ m.residualEta p‖ ≤ 2 * ‖m.residualEta p‖ := by
    have hle := Matrix.linfty_opNorm_mulVec (1 - m.omegaMat p) (m.residualEta p)
    have hmat : ‖(1 : Matrix (Fin J) (Fin J) ℝ) - m.omegaMat p‖ ≤ 2 := by
      have htri := norm_sub_le (1 : Matrix (Fin J) (Fin J) ℝ) (m.omegaMat p)
      have h1 : ‖(1 : Matrix (Fin J) (Fin J) ℝ)‖ ≤ 1 := norm_one.le
      have h2 := m.norm_omegaMat_lt_one hm hl hsneg hp
      linarith
    exact hle.trans (mul_le_mul_of_nonneg_right hmat (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlamMax_nn) (norm_nonneg _))]
  intro j
  rw [lambdaMat_def, Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
  have hlam_j : |m.lambdaDiag p j| ≤ lamMax :=
    Finset.le_sup' (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ j)
  have hvec_j : |((1 - m.omegaMat p) *ᵥ m.residualEta p) j| ≤ 2 * ‖m.residualEta p‖ :=
    (norm_le_pi_norm ((1 - m.omegaMat p) *ᵥ m.residualEta p) j).trans hrow1
  calc |m.lambdaDiag p j| * |((1 - m.omegaMat p) *ᵥ m.residualEta p) j|
      ≤ lamMax * (2 * ‖m.residualEta p‖) :=
        mul_le_mul hlam_j hvec_j (abs_nonneg _) (le_trans (abs_nonneg _) hlam_j)
    _ = 2 * lamMax * ‖m.residualEta p‖ := by ring

end TerminationWithLinftyNorm

/-- Termination inequality relating `ζ`-residual norm `‖residualZeta p‖` to `‖combinedGrad p‖`
(`TermInequalities`, `SUBSEC:Termination`). -/
theorem norm_combinedGrad_le_of_norm_residualZeta [NeZero J]
    (hm : m.IsMixedLogitUtility) (hl : m.HasLeibnizRuleCondition)
    (hsneg : m.HasStrictlyNegUtilityDeriv) {p : Fin J → ℝ} (hp : p ∈ m.priceDomain) :
    ‖m.combinedGrad p‖ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |m.lambdaDiag p j|) *
      ‖m.residualZeta p‖ := by
  have hrel := m.residualPi_eq_lambdaMat_mulVec_residualZeta hm hl hsneg hp
  have hpi : m.combinedGrad p = m.lambdaMat p *ᵥ m.residualZeta p := by
    ext j; simpa [residualPi_apply] using congr_fun hrel j
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |m.lambdaDiag p j|)
  have hlamMax_nn : 0 ≤ lamMax :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ (0 : Fin J)))
  rw [hpi, pi_norm_le_iff_of_nonneg (mul_nonneg hlamMax_nn (norm_nonneg _))]
  intro j
  rw [lambdaMat_def, Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (Finset.le_sup' (fun i ↦ |m.lambdaDiag p i|) (Finset.mem_univ j))
    (norm_le_pi_norm (m.residualZeta p) j) (abs_nonneg _) hlamMax_nn

end TruncationAndTermination

end MixedLogitModel

end PracticalConsiderations

end Papers.arxiv_1012_5836
end
