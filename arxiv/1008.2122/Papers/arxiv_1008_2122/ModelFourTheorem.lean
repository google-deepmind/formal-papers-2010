module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxuan Ye, Prakash Narayan, "Secret Key
   and Private Key Constructions for Simple Multiterminal Source Models", arXiv:1008.2122 (v1),
   https://arxiv.org/abs/1008.2122. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1008_2122.ModelFourProtocol

import PaperLib.InformationTheory.Coding.RandomLinearBSC
import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model 4: Theorem 4, Strong PK Achievability, and eq. (31) Integrality Check

Formalization of Theorem 4 for general additive-channel sources (`theorem_4_general_repaired`)
and Model 4 (`theorem_4_repaired`), strong PK achievability for all rates
`0 ≤ R < I₂(X₁ ∧ X₂ | X₃)` (`isStronglyAchievablePKRate_general`,
`isStronglyAchievablePKRate_modelFour`), integrality checks for the unfloored equality `(31)`
(`theorem_4_general_literal_eq_disproof`, `theorem_4_literal_eq_disproof`), and a non-vacuity
witness (`theorem_4_nonvacuous`).

## Main declarations

- `Papers.arxiv_1008_2122.theorem_4_general_repaired`
- `Papers.arxiv_1008_2122.theorem_4_repaired`
- `Papers.arxiv_1008_2122.stronglyAchievablePKRate_witness_general`
- `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_general`
- `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_modelFour_zero`
- `Papers.arxiv_1008_2122.stronglyAchievablePKRate_witness_modelFour`
- `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_modelFour`
- `Papers.arxiv_1008_2122.theorem_4_general_literal_eq_disproof`
- `Papers.arxiv_1008_2122.theorem_4_literal_eq_disproof`
- `Papers.arxiv_1008_2122.theorem_4_nonvacuous`

## Source correspondence

In `paper-final.tex` (`arXiv:1008.2122v1`):
- Section III (`paper-final.tex:918-939`): Theorem 4 `(28)`–`(31)` and general additive-channel
  Remark.
- Section IV (`paper-final.tex:1125-1238`): proof of Theorem 4.

## Formalization notes

- Theorem 4 eq. `(31)` (`paper-final.tex:933`): the unfloored equality `(1 / n) * H(K₁) = I - ε'`
  with `H(K₁) = log₂ |𝒦₁|` cannot hold with integer alphabet sizes for all sufficiently large `n`
  whenever `0 < I - ε' < 1` (`theorem_4_literal_eq_disproof`). Taking the integer floor
  `M = ⌊2^(n(I - ε'))⌋` yields `I - ε' - 1 / n < (1 / n) * H₂(K₁) ≤ I - ε'`
  (`theorem_4_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set InformationTheory TauCeti

/-! ### Private asymptotic and coset-leader helpers -/

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (e.symm_apply_eq.mpr h).symm ha, ite_eq_left_iff.mpr fun h ↦
    absurd (e.apply_symm_apply b).symm h]

private lemma pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, tsum_prod', tsum_eq_single a fun _ hx ↦ by
    rw [tsum_congr fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, tsum_zero],
    tsum_congr fun _ ↦ ite_eq_left_iff.mpr fun _ ↦ absurd rfl ‹_›]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

private lemma pmf_pi_map_comp {ι : Type*} [Fintype ι]
    {α β : Type*} [Finite α] (Q : PMF α) (f : α → β) :
    (PMF.pi fun _ : ι ↦ Q).map (fun x i ↦ f (x i)) = PMF.pi fun _ : ι ↦ Q.map f := by
  classical
  let _ := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  simp_rw [PMF.pi_apply, PMF.map_apply, tsum_fintype, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (fun i ↦ f (x i)) = y
  · have hi : ∀ i, y i = f (x i) := fun i ↦ (congrFun h i).symm
    split_ifs with h'
    · exact (Finset.prod_congr rfl fun i _ ↦ by
        split_ifs with h''
        · rfl
        · exact absurd (hi i) h'').symm
    · exact absurd h.symm h'
  · have ⟨i, hi⟩ : ∃ i, y i ≠ f (x i) := by
      by_contra hall; push Not at hall; exact h (funext fun i ↦ (hall i).symm)
    split_ifs with h'
    · exact absurd h'.symm h
    · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
        split_ifs with h''
        · exact absurd h'' hi
        · rfl)).symm

private lemma eventually_pow_add_one_mul_rpow_two_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℝ) ^ d) * (2 : ℝ) ^ (-(n : ℝ) * r) ≤ (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) := by
  have hc : 0 < (r / 2) * Real.log 2 := mul_pos (half_pos hr) (Real.log_pos (by norm_num))
  have ht : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * ((r / 2) * Real.log 2)) ^ d *
      Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2)))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        hc)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)))
      Filter.atTop (nhds 0) := by
    have ht' := ht.mul_const ((((r / 2) * Real.log 2) ^ d * Real.exp (-((r / 2) * Real.log 2)))⁻¹)
    rw [zero_mul] at ht'
    refine ht'.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hexp : Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2))) =
        (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * Real.exp (-((r / 2) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hexp]
    field_simp [(pow_pos hc d).ne', (Real.exp_pos _).ne']
  filter_upwards [hdiv.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [show (2 : ℝ) ^ (-(n : ℝ) * r) =
      (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq
    (one_mul _)

private lemma cosetLeader_section_mk {ι σ : Type*} [Fintype ι] (P : Matrix σ ι (ZMod 2))
    (e : (σ → ZMod 2) → (ι → ZMod 2)) (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s)) :
    let dec : ((ι → ZMod 2) ⧸ P.checkedBy) → (ι → ZMod 2) :=
      fun u ↦ e (P.isParityCheckMatrix_checkedBy.syndromeQuotientEquiv u : σ → ZMod 2)
    (∀ v, dec (Submodule.Quotient.mk v) = e (P *ᵥ v)) ∧
      (∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) := by
  intro dec
  have hmk (v) : dec (Submodule.Quotient.mk v) = e (P *ᵥ v) := by
    simp [dec, LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk]
  refine ⟨hmk, fun u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P.checkedBy u
  rw [hmk]
  exact ⟨by rw [Submodule.Quotient.eq, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub,
    (he _).1, sub_self], (he _).2⟩

/-! ### 1. Theorem 4 (General + Model 4), strong PK achievability, and eq. (31) integrality -/

section TheoremFour

/-- **Theorem 4 (General additive source / Remark, repaired)**: for any
`IsModelFourAdditiveSource p P₀` and parameters `0 < ξ`, `0 < ε`, `2 * ξ + ε < ε' < I`, there
exist `η' > 0` and `N₀` such that for all `n ≥ N₀` the conditioned regular-subset PK scheme with
`M = ⌊2 ^ (n * (I - ε'))⌋` achieves exponential agreement `< 2 ^ (-n * η')`, zero secrecy leakage
from `(X₃, P *ᵥ X₁)`, uniform key entropy `log₂ M`, rate bounds `I - ε' - 1 / n < (1 / n) * H₂(K₁)
≤ I - ε'`, and `IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3))`. -/
theorem theorem_4_general_repaired {p : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) {ξ ε ε' : ℝ}
    (hξ : 0 < ξ) (hε : 0 < ε) (hε'1 : 2 * ξ + ε < ε')
    (hε'2 : ε' < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) :
    let I := bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
        (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
        (_ : ∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)),
        m < n ∧ Pmat.rank = m ∧ (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) ∧
        let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (I - ε')))
        ∃ hM : 1 ≤ M,
          let Qₙ := (modelFourSamplePMF P₀ n M hM).toMeasure
          let K₁ := modelFourKey1 P₀ Pmat ξ M
          let K₂ := modelFourKey2 P₀ e Pmat ξ M
          Qₙ.real {ω | K₁ ω ≠ K₂ ω} < (2 : ℝ) ^ (-(n : ℝ) * η') ∧
          bitMutualInfoRV K₁ (fun ω ↦ (termObs 2 ω.1, Pmat *ᵥ termObs 0 ω.1)) Qₙ = 0 ∧
          bitEntropyRV K₁ Qₙ = Real.logb 2 M ∧
          (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ = (1 / (n : ℝ)) * Real.logb 2 M ∧
          I - ε' - 1 / (n : ℝ) < (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ ∧
          (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ ≤ I - ε' ∧
          IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3)) ((2 : ℝ) ^ (-(n : ℝ) * η')) Qₙ K₁ := by
  classical
  intro I
  obtain ⟨hp0, hp1, _, _, _⟩ := (isModelFourAdditiveSource_iff p P₀).mp hS
  let g13 : (Fin 3 → ZMod 2) → ZMod 2 × ZMod 2 := fun x ↦ (x 0, x 2)
  let P₁₃ := P₀.map g13
  obtain ⟨η, hη_pos, N₁, hN₁⟩ := exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  obtain ⟨c₁, hc₁_pos, htyp_ev⟩ := eventually_weakJointTypicalSet_prob_ge_one_sub_exp P₁₃
    (forall_pos_marginal13_of_isModelFourAdditiveSource hS) hξ
  have hsdiff_ev := eventually_pow_add_one_mul_rpow_two_le 4 (by linarith : 0 < ε' - 2 * ξ - ε)
  let c₂ : ℝ := (ε' - 2 * ξ - ε) / 2
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; linarith
  let c₀ : ℝ := min η (min c₁ c₂)
  have hc₀_pos : 0 < c₀ := lt_min hη_pos (lt_min hc₁_pos hc₂_pos)
  let η' : ℝ := c₀ / 2
  have hη'_pos : 0 < η' := half_pos hc₀_pos
  have h3_ev : ∀ᶠ n : ℕ in Filter.atTop, (3 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c₀) <
      (2 : ℝ) ^ (-(n : ℝ) * η') := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η'))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-η')) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      simpa [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul
        (hpow.congr fun n ↦ by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le]; ring_nf)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hsplit : (2 : ℝ) ^ (-(n : ℝ) * c₀) =
        (2 : ℝ) ^ (-(n : ℝ) * η') * (2 : ℝ) ^ (-(n : ℝ) * η') := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp only [η']; ring
    rw [hsplit, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq (one_mul _)
  have hev_all := ((Filter.eventually_ge_atTop (max N₁ 1)).and htyp_ev).and (hsdiff_ev.and h3_ev)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨η', hη'_pos, N₀, fun n hn ↦ ?_⟩
  obtain ⟨⟨hn_ge, htyp_n⟩, hsdiff_n, h3_n⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
  refine ⟨hn1, ?_⟩
  obtain ⟨m, Pmat, hm_lt, hrank, hm_bound, hdec⟩ := hN₁ n hnN1
  obtain ⟨e, he⟩ := exists_cosetLeader_syndrome_map Pmat hrank
  rw [← bitBinaryEntropy_def] at hm_bound
  let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (I - ε')))
  have hM : 1 ≤ M := Nat.le_floor <| by
    exact_mod_cast Real.one_le_rpow one_le_two
      (mul_nonneg (Nat.cast_nonneg n) (by linarith))
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨m, Pmat, e, he, hm_lt, hrank, hm_bound, hM, ?_⟩
  let Q := modelFourSamplePMF P₀ n M hM
  let Qₙ := Q.toMeasure
  have _ : IsProbabilityMeasure Qₙ := PMF.toMeasure.isProbabilityMeasure Q
  let K₁ := modelFourKey1 P₀ Pmat ξ M
  let K₂ := modelFourKey2 P₀ e Pmat ξ M
  have hst := modelFourKey1_stats P₀ Pmat ξ hM
  have herr_lt : Qₙ.real {ω | K₁ ω ≠ K₂ ω} < (2 : ℝ) ^ (-(n : ℝ) * η') := by
    have hsub : {ω | K₁ ω ≠ K₂ ω} ⊆
        (Prod.fst ⁻¹' {ω₀ | swEstimate e Pmat (termObs 1 ω₀ + termObs 2 ω₀)
            (Pmat *ᵥ termObs 0 ω₀) ≠ termObs 0 ω₀}) ∪
        ((Prod.fst ⁻¹' {ω₀ | (termObs 0 ω₀, termObs 2 ω₀) ∉ weakJointTypicalSet P₁₃ n ξ}) ∪
         (Prod.fst ⁻¹' {ω₀ | termObs 0 ω₀ ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω₀) \
            modelFourKeep P₀ Pmat ξ M (termObs 2 ω₀)})) := by
      intro ω hne
      by_cases hsw : swEstimate e Pmat (termObs 1 ω.1 + termObs 2 ω.1)
          (Pmat *ᵥ termObs 0 ω.1) = termObs 0 ω.1
      · right
        by_cases hmem : termObs 0 ω.1 ∈ modelFourKeep P₀ Pmat ξ M (termObs 2 ω.1)
        · exfalso; apply hne
          obtain ⟨_, hsome⟩ := (mem_modelFourKeep_iff P₀ Pmat ξ M _ _).mp hmem
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
          dsimp only [K₁, K₂]
          rw [modelFourKey1_apply, modelFourKey2_apply, hsw]
          change (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ (termObs 2 ω.1))
              (modelFourTypeKey Pmat (termObs 2 ω.1)) M (termObs 0 ω.1)).getD ω.2.1 =
            (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ (termObs 2 ω.1))
              (modelFourTypeKey Pmat (termObs 2 ω.1)) M (termObs 0 ω.1)).getD ω.2.2
          rw [hk]; rfl
        · by_cases hj : (termObs 0 ω.1, termObs 2 ω.1) ∈ weakJointTypicalSet P₁₃ n ξ
          · right; exact Finset.mem_sdiff.mpr ⟨mem_weakCondTypicalSet_iff.mpr hj, hmem⟩
          · left; exact hj
      · left; exact hsw
    have hfst_law : Qₙ.map Prod.fst = (iidSourceLaw P₀ n).toMeasure := by
      rw [show Qₙ = Q.toMeasure from rfl, PMF.toMeasure_map _ _ Measurable.of_discrete,
        show Q = modelFourSamplePMF P₀ n M hM from rfl, modelFourSamplePMF_def, pmf_prod_map_fst]
    have hpre (S : Set (Fin n → Fin 3 → ZMod 2)) :
        Qₙ.real (Prod.fst ⁻¹' S) = (iidSourceLaw P₀ n).toMeasure.real S := by
      rw [Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        hfst_law, ← Measure.real_def]
    have hb1 : (iidSourceLaw P₀ n).toMeasure.real
        {ω₀ | swEstimate e Pmat (termObs 1 ω₀ + termObs 2 ω₀) (Pmat *ᵥ termObs 0 ω₀) ≠
          termObs 0 ω₀} < (2 : ℝ) ^ (-(n : ℝ) * η) := by
      rw [modelFour_sw_error_eq_bscCosetDecodingError hS Pmat e he]
      obtain ⟨_, hsec⟩ := cosetLeader_section_mk Pmat e he
      rw [← bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy p _ hsec]
      simp_rw [bscNoiseProb_def, Fintype.card_fin]
      exact hdec _ hsec
    have hb2 : (iidSourceLaw P₀ n).toMeasure.real
        {ω₀ | (termObs 0 ω₀, termObs 2 ω₀) ∉ weakJointTypicalSet P₁₃ n ξ} ≤
        (2 : ℝ) ^ (-(n : ℝ) * c₁) := by
      let π : (Fin n → Fin 3 → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
        fun ω₀ ↦ (termObs 0 ω₀, termObs 2 ω₀)
      let e₁₃ : (Fin n → ZMod 2 × ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
        ⟨fun z ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2), fun p t ↦ (p.1 t, p.2 t),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hlaw : (iidSourceLaw P₀ n).map π = (PMF.pi fun _ : Fin n ↦ P₁₃).map e₁₃ := by
        rw [iidSourceLaw_def, show P₁₃ = P₀.map g13 from rfl,
          show π = e₁₃ ∘ (fun ω t ↦ g13 (ω t)) from
            funext fun ω ↦ Prod.ext (funext fun t ↦ termObs_apply 0 ω t)
              (funext fun t ↦ termObs_apply 2 ω t),
          ← PMF.map_comp, pmf_pi_map_comp P₀ g13]
      have hmem : (iidSourceLaw P₀ n).toMeasure.real
          {ω₀ | π ω₀ ∈ (weakJointTypicalSet P₁₃ n ξ : Set _)} =
          ∑ z ∈ weakJointTypicalSet P₁₃ n ξ,
            (PMF.pi (fun _ : Fin n ↦ P₁₃) (fun i ↦ (z.1 i, z.2 i))).toReal := by
        rw [show {ω₀ | π ω₀ ∈ (weakJointTypicalSet P₁₃ n ξ : Set _)} =
            π ⁻¹' (weakJointTypicalSet P₁₃ n ξ : Set _) from rfl,
          Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          PMF.toMeasure_map _ _ Measurable.of_discrete, hlaw, PMF.toMeasure_apply_fintype,
          ENNReal.toReal_sum fun a _ ↦
            ne_top_of_le_ne_top (PMF.apply_ne_top _ a) (Set.indicator_le_self _ _ a)]
        trans ∑ z ∈ Finset.univ.filter (fun z ↦ z ∈ weakJointTypicalSet P₁₃ n ξ),
            ((PMF.pi fun _ : Fin n ↦ P₁₃).map e₁₃ z).toReal
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z ∈ weakJointTypicalSet P₁₃ n ξ <;> simp [hz]
        · rw [show Finset.univ.filter (fun z ↦ z ∈ weakJointTypicalSet P₁₃ n ξ) =
              weakJointTypicalSet P₁₃ n ξ by ext _; simp]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [pmf_map_equiv_apply]; rfl
      have hcompl : {(ω₀ : Fin n → Fin 3 → ZMod 2) |
            (termObs 0 ω₀, termObs 2 ω₀) ∉ weakJointTypicalSet P₁₃ n ξ} =
          ({(ω₀ : Fin n → Fin 3 → ZMod 2) |
            π ω₀ ∈ (weakJointTypicalSet P₁₃ n ξ : Set _)})ᶜ := by
        ext _; simp [π]
      rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ, hmem]
      linarith
    have hb3 : (iidSourceLaw P₀ n).toMeasure.real
        {ω₀ | termObs 0 ω₀ ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω₀) \
          modelFourKeep P₀ Pmat ξ M (termObs 2 ω₀)} < (2 : ℝ) ^ (-(n : ℝ) * c₂) :=
      (prob_condTypicalSet_sdiff_keep_lt hS Pmat hm_bound hε'2.le).trans_le hsdiff_n
    have hpow_le {a b : ℝ} (h : a ≤ b) :
        (2 : ℝ) ^ (-(n : ℝ) * b) ≤ (2 : ℝ) ^ (-(n : ℝ) * a) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have h1' : _ < (2 : ℝ) ^ (-(n : ℝ) * c₀) :=
      hb1.trans_le (hpow_le (min_le_left _ _))
    have h2' : _ ≤ (2 : ℝ) ^ (-(n : ℝ) * c₀) :=
      hb2.trans (hpow_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h3' : _ < (2 : ℝ) ^ (-(n : ℝ) * c₀) :=
      hb3.trans_le (hpow_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hu1 := (measureReal_mono (μ := Qₙ) hsub).trans (measureReal_union_le (μ := Qₙ) _ _)
    have hu2 := measureReal_union_le (μ := Qₙ)
      (Prod.fst ⁻¹' {ω₀ | (termObs 0 ω₀, termObs 2 ω₀) ∉ weakJointTypicalSet P₁₃ n ξ})
      (Prod.fst ⁻¹' {ω₀ | termObs 0 ω₀ ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω₀) \
        modelFourKeep P₀ Pmat ξ M (termObs 2 ω₀)})
    rw [hpre] at hu1
    rw [hpre, hpre] at hu2
    linarith
  have hent_eq : bitEntropyRV K₁ Qₙ = Real.logb 2 M := by
    simpa [Fintype.card_fin] using hst.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrate_lo : I - ε' - 1 / (n : ℝ) < (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ := by
    rw [hent_eq]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlt_mul : (2 : ℝ) ^ ((n : ℝ) * (I - ε')) < 2 * (M : ℝ) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) * (I - ε')) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hlog : (n : ℝ) * (I - ε') < 1 + Real.logb 2 (M : ℝ) := by
      have hlog' := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hlt_mul
      rw [Real.logb_rpow zero_lt_two (by norm_num), Real.logb_mul (by norm_num) hM_pos.ne',
        Real.logb_self_eq_one (by norm_num)] at hlog'
      exact hlog'
    rw [one_div, inv_mul_eq_div, sub_sub, lt_div_iff₀ hn_pos]
    have hlin : (I - (ε' + (n : ℝ)⁻¹)) * (n : ℝ) = (n : ℝ) * (I - ε') - 1 := by
      field_simp [hn_pos.ne']; ring
    rw [hlin]; linarith
  have hrate_hi : (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ ≤ I - ε' := by
    rw [hent_eq, one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (I - ε')) :=
      Nat.floor_le (Real.rpow_pos_of_pos zero_lt_two _).le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlog := Real.logb_le_logb_of_le one_lt_two hM_pos hM_le
    rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
    linarith
  have hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤ Qₙ.real {ω | K₁ ω = K₂ ω} := by
    rw [show {ω | K₁ ω = K₂ ω} = ({ω | K₁ ω ≠ K₂ ω})ᶜ by ext _; simp,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  refine ⟨herr_lt, hst.2.2.2, hent_eq, by rw [hent_eq], hrate_lo, hrate_hi,
    modelFourKey1_isRealizableEpsPK P₀ hn1 Pmat e ξ hM hagree (by positivity)⟩

/-- **Theorem 4 (Model 4, repaired)** (`paper-final.tex:918-935`): specialization of
`theorem_4_general_repaired` to `modelFourSourcePMF p q`. -/
theorem theorem_4_repaired {p q ξ ε ε' : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hξ : 0 < ξ) (hε : 0 < ε) (hε'1 : 2 * ξ + ε < ε')
    (hε'2 : ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    let P₀ := modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
    let I := bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
        (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
        (_ : ∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)),
        m < n ∧ Pmat.rank = m ∧ (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) ∧
        let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (I - ε')))
        ∃ hM : 1 ≤ M,
          let Qₙ := (modelFourSamplePMF P₀ n M hM).toMeasure
          let K₁ := modelFourKey1 P₀ Pmat ξ M
          let K₂ := modelFourKey2 P₀ e Pmat ξ M
          Qₙ.real {ω | K₁ ω ≠ K₂ ω} < (2 : ℝ) ^ (-(n : ℝ) * η') ∧
          bitMutualInfoRV K₁ (fun ω ↦ (termObs 2 ω.1, Pmat *ᵥ termObs 0 ω.1)) Qₙ = 0 ∧
          bitEntropyRV K₁ Qₙ = Real.logb 2 M ∧
          (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ = (1 / (n : ℝ)) * Real.logb 2 M ∧
          I - ε' - 1 / (n : ℝ) < (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ ∧
          (1 / (n : ℝ)) * bitEntropyRV K₁ Qₙ ≤ I - ε' ∧
          IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3)) ((2 : ℝ) ^ (-(n : ℝ) * η')) Qₙ K₁ := by
  intro P₀ I
  have hS := isModelFourAdditiveSource_modelFourSourcePMF hp0 hp1 hq0 hq1
  have hI_eq : bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure = I :=
    bitCondMutualInfoRV_modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
  have hres := theorem_4_general_repaired hS hξ hε hε'1 (hI_eq.symm ▸ hε'2)
  dsimp only [P₀, I] at hI_eq ⊢
  exact hI_eq ▸ hres

/-- **Strong PK achievability witness (general Remark)**: every rate `0 ≤ R < I₂(X₁ ∧ X₂ | X₃)`
is strongly achievable for terminals `A = {0, 1}` under any `IsModelFourAdditiveSource p P₀`. -/
theorem stronglyAchievablePKRate_witness_general {p R : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) (hR0 : 0 ≤ R)
    (hR : R < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) :
    0 ≤ R ∧
      ∃ (ε : ℕ → ℝ) (η : ℝ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
        (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
        (κ : ℕ → Type) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
        (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
        (KP : ∀ n, Ω n → κ n), 0 < η ∧
        (∀ᶠ n in atTop, @IsRealizableEpsPK 3 (fun _ ↦ ZMod 2) _ P₀ n
          ({0, 1} : Set (Fin 3)) (ε n) (Ω n) (κ n) (mΩ n) (P n) _ (mκ n) (KP n)) ∧
        (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧ Tendsto ε atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
          atTop (nhds R) := by
  classical
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · simpa [isStronglyAchievablePKRate_def] using
      isStronglyAchievablePKRate_zero P₀ ({0, 1} : Set (Fin 3))
  · let I := bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure
    let ξ : ℝ := (I - R) / 4
    let ε : ℝ := (I - R) / 4
    let ε' : ℝ := I - R
    have hξ : 0 < ξ := by dsimp only [ξ, I]; linarith
    have hε : 0 < ε := by dsimp only [ε, I]; linarith
    have hε'1 : 2 * ξ + ε < ε' := by dsimp only [ξ, ε, ε', I]; linarith
    have hε'2 : ε' < I := by dsimp only [ε', I]; linarith
    obtain ⟨η', hη'_pos, N₀, hN₀⟩ := theorem_4_general_repaired hS hξ hε hε'1 hε'2
    let M (n : ℕ) : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (I - ε')))
    have hM_ge (n : ℕ) : 1 ≤ M n := Nat.le_floor <| by
      exact_mod_cast Real.one_le_rpow one_le_two
        (mul_nonneg (Nat.cast_nonneg n) (by dsimp only [ε', I]; linarith))
    let Ω (n : ℕ) := (Fin n → Fin 3 → ZMod 2) × Fin (M n) × Fin (M n)
    let P (n : ℕ) : Measure (Ω n) := (modelFourSamplePMF P₀ n (M n) (hM_ge n)).toMeasure
    have hP_prob (n : ℕ) : IsProbabilityMeasure (P n) := PMF.toMeasure.isProbabilityMeasure _
    let κ (n : ℕ) := Fin (M n)
    have hne (n : ℕ) : Nonempty (κ n) := ⟨⟨0, hM_ge n⟩⟩
    have hex (n : ℕ) (hn : N₀ ≤ n) : ∃ KP : Ω n → κ n,
        IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3)) ((2 : ℝ) ^ (-(n : ℝ) * η')) (P n) KP ∧
        R - 1 / (n : ℝ) < (1 / (n : ℝ)) * bitEntropyRV KP (P n) ∧
        (1 / (n : ℝ)) * bitEntropyRV KP (P n) ≤ R := by
      obtain ⟨_, _, Pmat, _, _, _, _, _, _, _, _, _, _, h5, h6, h7⟩ := hN₀ n hn
      have h5' : R - 1 / (n : ℝ) < (1 / (n : ℝ)) *
          bitEntropyRV (modelFourKey1 P₀ Pmat ξ (M n)) (P n) := by
        dsimp only [ε'] at h5; linarith
      have h6' : (1 / (n : ℝ)) * bitEntropyRV (modelFourKey1 P₀ Pmat ξ (M n)) (P n) ≤ R := by
        dsimp only [ε'] at h6; linarith
      exact ⟨modelFourKey1 P₀ Pmat ξ (M n), h7, h5', h6'⟩
    let KP (n : ℕ) : Ω n → κ n :=
      if h : N₀ ≤ n then Classical.choose (hex n h) else fun ω ↦ ω.2.1
    have hev : ∀ᶠ n in atTop,
        IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3)) ((2 : ℝ) ^ (-(n : ℝ) * η')) (P n) (KP n) ∧
        R - 1 / (n : ℝ) < (1 / (n : ℝ)) * bitEntropyRV (KP n) (P n) ∧
        (1 / (n : ℝ)) * bitEntropyRV (KP n) (P n) ≤ R :=
      (eventually_ge_atTop N₀).mono fun n hn ↦ by
        have hKP : KP n = Classical.choose (hex n hn) := by
          dsimp only [KP]
          split_ifs with h'
          · rfl
          · exact absurd hn h'
        rw [hKP]
        exact Classical.choose_spec (hex n hn)
    have hinv : Tendsto (fun n : ℕ ↦ R - (1 : ℝ) / (n : ℝ)) atTop (nhds R) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ⟨hR0, fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * η'), η', Ω, fun _ ↦ inferInstance, P, hP_prob,
      κ, fun _ ↦ inferInstance, hne, fun _ ↦ inferInstance, fun _ ↦ inferInstance, KP,
      hη'_pos, hev.mono fun _ h ↦ h.1, Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_, ?_⟩
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith) :
          (2 : ℝ) ^ (-η') < 1)).congr fun n ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η')), ← Real.rpow_mul zero_lt_two.le]; ring_nf
    · refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
        (hev.mono fun n h ↦ h.2.1.le) (hev.mono fun n h ↦ h.2.2)).congr'
        (Filter.Eventually.of_forall fun n ↦ by rw [one_div, inv_mul_eq_div])

/-- Every rate `0 ≤ R < I₂(X₁ ∧ X₂ | X₃)` is strongly achievable for `A = {0, 1}` under any
`IsModelFourAdditiveSource p P₀`. -/
theorem isStronglyAchievablePKRate_general {p R : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) (hR0 : 0 ≤ R)
    (hR : R < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) :
    IsStronglyAchievablePKRate P₀ ({0, 1} : Set (Fin 3)) R := by
  rw [isStronglyAchievablePKRate_def]
  exact stronglyAchievablePKRate_witness_general hS hR0 hR

/-- Rate `0` is strongly achievable for Model 4 (`A = {0, 1}`). -/
theorem isStronglyAchievablePKRate_modelFour_zero {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStronglyAchievablePKRate (modelFourSourcePMF p q hp0 hp1 hq0 hq1)
      ({0, 1} : Set (Fin 3)) 0 :=
  isStronglyAchievablePKRate_zero _ _

/-- **Strong PK achievability witness for Model 4** (`0 < p < 1 / 2`, `0 < q < 1`,
`0 ≤ R < h(p + q - 2pq) - h(p)`). -/
theorem stronglyAchievablePKRate_witness_modelFour {p q R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hR0 : 0 ≤ R)
    (hR : R < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    let P₀ := modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
    0 ≤ R ∧
      ∃ (ε : ℕ → ℝ) (η : ℝ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
        (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
        (κ : ℕ → Type) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
        (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
        (KP : ∀ n, Ω n → κ n), 0 < η ∧
        (∀ᶠ n in atTop, @IsRealizableEpsPK 3 (fun _ ↦ ZMod 2) _ P₀ n
          ({0, 1} : Set (Fin 3)) (ε n) (Ω n) (κ n) (mΩ n) (P n) _ (mκ n) (KP n)) ∧
        (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧ Tendsto ε atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
          atTop (nhds R) := by
  intro P₀
  have hS := isModelFourAdditiveSource_modelFourSourcePMF hp0 hp1 hq0 hq1
  have hI_eq : bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p :=
    bitCondMutualInfoRV_modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
  exact stronglyAchievablePKRate_witness_general hS hR0 (hI_eq.symm ▸ hR)

/-- Every rate `0 ≤ R < h(p + q - 2pq) - h(p)` is strongly achievable for Model 4 (`A = {0, 1}`). -/
theorem isStronglyAchievablePKRate_modelFour {p q R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hR0 : 0 ≤ R)
    (hR : R < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    IsStronglyAchievablePKRate (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le)
      ({0, 1} : Set (Fin 3)) R := by
  rw [isStronglyAchievablePKRate_def]
  exact stronglyAchievablePKRate_witness_modelFour hp0 hp1 hq0 hq1 hR0 hR

private lemma not_forall_pow_two_eq_nat_of_Ioo {α : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1) :
    ¬ ∃ (N₀ : ℕ) (M : ℕ → ℕ), (∀ n ≥ N₀, 1 ≤ M n ∧
        (M n : ℝ) = (2 : ℝ) ^ ((n : ℝ) * α)) := by
  rintro ⟨N₀, M, hM⟩
  let n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn0 : N₀ ≤ n := le_max_left _ _
  have hn0' : N₀ ≤ n + 1 := hn0.trans (Nat.le_succ n)
  obtain ⟨han_ge1, han⟩ := hM n hn0
  obtain ⟨_, han1⟩ := hM (n + 1) hn0'
  have han_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast han_ge1
  let r : ℚ := (M (n + 1) : ℚ) / (M n : ℚ)
  have hr_real : (r : ℝ) = (2 : ℝ) ^ α := by
    push_cast [r]
    rw [han1, han, div_eq_iff (han ▸ han_pos).ne', ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by
    rw [hr_real]; exact Real.one_lt_rpow one_lt_two hα_pos
  have hr_lt2 : (r : ℝ) < 2 := by
    rw [hr_real]
    calc (2 : ℝ) ^ α < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα_lt1
      _ = 2 := Real.rpow_one 2
  have hr_pow : (r : ℝ) ^ n = (M n : ℝ) := by
    rw [hr_real, ← Real.rpow_natCast ((2 : ℝ) ^ α) n, ← Real.rpow_mul zero_lt_two.le,
      mul_comm, han]
  have hr_pos : 0 < r := by exact_mod_cast (zero_lt_one.trans hr_gt1)
  let u : ℕ := r.num.natAbs
  let v : ℕ := r.den
  have hv_pos : 0 < v := r.den_nz.bot_lt
  have hr_eq_uv : (r : ℝ) = (u : ℝ) / (v : ℝ) := by
    have hu : (u : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr_pos.le)
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hu.symm
  have huv_pow : u ^ n = M n * v ^ n := by
    have hr_pow' : ((u : ℝ) / (v : ℝ)) ^ n = (M n : ℝ) := by rwa [← hr_eq_uv]
    rw [div_pow] at hr_pow'
    have hreal : (u : ℝ) ^ n = (M n : ℝ) * (v : ℝ) ^ n :=
      (div_eq_iff (pow_ne_zero n (Nat.cast_ne_zero.mpr hv_pos.ne'))).mp hr_pow'
    exact_mod_cast hreal
  have hv_dvd_pow : v ∣ u ^ n := by
    rw [huv_pow]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _
  have hv_eq_one : v = 1 := by
    have hcop_pow : Nat.Coprime (u ^ n) v := r.reduced.pow_left n
    have hdvd_gcd : v ∣ Nat.gcd (u ^ n) v := Nat.dvd_gcd hv_dvd_pow dvd_rfl
    rw [hcop_pow.gcd_eq_one] at hdvd_gcd
    exact Nat.dvd_one.mp hdvd_gcd
  have hu_bounds : 1 < u ∧ u < 2 := by
    have hru : (r : ℝ) = (u : ℝ) := by rw [hr_eq_uv, hv_eq_one, Nat.cast_one, div_one]
    rw [hru] at hr_gt1 hr_lt2
    exact ⟨by exact_mod_cast hr_gt1, by exact_mod_cast hr_lt2⟩
  omega

/-- **Integrality check for unfloored Theorem 4 eq. `(31)` (general Remark)**: for any
`IsModelFourAdditiveSource p P₀` and `0 ≤ ε' < I₂(X₁ ∧ X₂ | X₃)`, the unfloored equality
`(1 / n) * H₂(K₁) = I - ε'` with `H₂(K₁) = log₂ |κ n|` cannot hold for all sufficiently large
`n` (since `0 < I - ε' < 1`). -/
theorem theorem_4_general_literal_eq_disproof {p ε' : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) (hε'0 : 0 ≤ ε')
    (hε'1 : ε' < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) :
    ¬ ∃ (N₀ : ℕ) (Ω : ℕ → Type*) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (κ : ℕ → Type*) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (_ : ∀ n, MeasurableSpace (κ n)) (K₁ : ∀ n, Ω n → κ n),
      ∀ n ≥ N₀,
        bitEntropyRV (K₁ n) (P n) = Real.logb 2 (Fintype.card (κ n)) ∧
        (1 / (n : ℝ)) * bitEntropyRV (K₁ n) (P n) =
          bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
            (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure - ε' := by
  let I := bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
    (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure
  have hI_lt : I < 1 := bitCondMutualInfoRV_lt_one_of_isModelFourAdditiveSource hS
  rintro ⟨N₀, Ω, _, P, _, κ, _, _, _, K₁, hK⟩
  apply not_forall_pow_two_eq_nat_of_Ioo (α := I - ε') (by linarith) (by linarith)
  refine ⟨max N₀ 1, fun n ↦ Fintype.card (κ n), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hlog, hrate⟩ := hK n hn0
  refine ⟨Fintype.card_pos, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_eq : Real.logb 2 (Fintype.card (κ n) : ℝ) = (n : ℝ) * (I - ε') := by
    rw [← hlog]; rw [one_div, inv_mul_eq_div, div_eq_iff hn_pos.ne'] at hrate
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (κ n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow := congrArg (fun t : ℝ ↦ (2 : ℝ) ^ t) hlog_eq
  rwa [Real.rpow_logb zero_lt_two (by norm_num) hcard_pos] at hpow

/-- **Integrality check for unfloored Theorem 4 eq. `(31)` (Model 4)** (`paper-final.tex:933`):
for any `0 < p < 1 / 2`, `0 < q < 1`, and `0 ≤ ε' < h(p + q - 2pq) - h(p)`, no sequence of finite
uniform keys `(K₁ n)` can satisfy `(1 / n) * H₂(K₁ n) = I - ε'` with `H₂(K₁ n) = log₂ |κ n|`
for all sufficiently large `n`. -/
theorem theorem_4_literal_eq_disproof {p q ε' : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hε'0 : 0 ≤ ε')
    (hε'1 : ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    ¬ ∃ (N₀ : ℕ) (Ω : ℕ → Type*) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (κ : ℕ → Type*) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (_ : ∀ n, MeasurableSpace (κ n)) (K₁ : ∀ n, Ω n → κ n),
      ∀ n ≥ N₀,
        bitEntropyRV (K₁ n) (P n) = Real.logb 2 (Fintype.card (κ n)) ∧
        (1 / (n : ℝ)) * bitEntropyRV (K₁ n) (P n) =
          bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p - ε' := by
  let P₀ := modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
  have hS := isModelFourAdditiveSource_modelFourSourcePMF hp0 hp1 hq0 hq1
  have hI_eq : bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p :=
    bitCondMutualInfoRV_modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
  have hres := theorem_4_general_literal_eq_disproof hS hε'0 (hI_eq.symm ▸ hε'1)
  dsimp only [P₀] at hI_eq
  simpa only [hI_eq] using hres

/-- Non-vacuity witness for the hypotheses of Model 4 Theorem 4 and eq. `(31)` integrality check. -/
theorem theorem_4_nonvacuous :
    ∃ (p q ξ ε ε' : ℝ),
      0 < p ∧ p < 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < ξ ∧ 0 < ε ∧ 2 * ξ + ε < ε' ∧
      ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p ∧
      0 ≤ ε' := by
  let I : ℝ := bitBinaryEntropy ((1 / 4 : ℝ) + (1 / 2 : ℝ) - 2 * (1 / 4 : ℝ) * (1 / 2 : ℝ)) -
    bitBinaryEntropy (1 / 4 : ℝ)
  have hpos : 0 < I := by
    have h := bitCondMutualInfoRV_modelFourSourcePMF_pos (p := 1 / 4) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [bitCondMutualInfoRV_modelFourSourcePMF] at h
  refine ⟨1 / 4, 1 / 2, I / 8, I / 8, I / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by linarith, ?_, by linarith⟩
  dsimp only [I] at hpos ⊢; linarith

end TheoremFour

end Papers.arxiv_1008_2122

end
