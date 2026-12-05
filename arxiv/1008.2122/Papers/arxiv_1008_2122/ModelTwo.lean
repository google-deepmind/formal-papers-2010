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

public import Papers.arxiv_1008_2122.Typicality
public import Papers.arxiv_1008_2122.ModelOne
import PaperLib.InformationTheory.Coding.RandomLinearBSC
import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity

/-!
# Model 2: Asymmetric Binary Source Model, Regular-Subset SK Construction, and Theorem 2

Formalization of Model 2 (`paper-final.tex:617-701`, `986-1085`) from Ye and Narayan (2010):
`modelTwoPMF`, `modelTwoSourcePMF`, virtual `BSC(p)` with `Bern(q)` input, capacity
`h(p + q - 2pq) - h(p)`, regular-subset key construction (`modelTwoTypeKey`, `modelTwoKey1`,
`modelTwoKey2`), Theorem 2 (`theorem_2_repaired`, `theorem_2_of_pos`), strong SK achievability
(`stronglyAchievableSKRate_witness_modelTwo`, `isStronglyAchievableSKRate_modelTwo`), and the
integrality check for unfloored eq. `(19)` (`theorem_2_literal_eq_disproof`).

## Formalization notes

The unfloored exponent in eq. `(19)` (`paper-final.tex:699`) is formalized using the integer
key-alphabet floor `M = ⌊2^(n(I(X₁ ∧ X₂) - ε'))⌋` (`theorem_2_repaired`), accompanied by the
integrality verification `theorem_2_literal_eq_disproof`.
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set InformationTheory TauCeti

/-! ### Private utilities -/

private lemma zmod2_sum_univ {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (e.symm_apply_eq.mpr h).symm ha, ite_eq_left_iff.mpr fun h ↦
    absurd (e.apply_symm_apply b).symm h]

private lemma pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a fun _ hx ↦ by
    rw [tsum_congr fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, tsum_zero],
    tsum_congr fun _ ↦ ite_eq_left_iff.mpr fun _ ↦ absurd rfl ‹_›]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  rw [show (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β from rfl, ← PMF.map_comp,
    show (p.prod q).map (Equiv.prodComm α β) = q.prod p by
      ext ⟨_, _⟩; rw [pmf_map_equiv_apply]; simp [PMF.prod_apply, mul_comm], pmf_prod_map_fst]

private lemma pmf_prod_toMeasure_prod {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) (A : Set α) (B : Set β) :
    (p.prod q).toMeasure (A ×ˢ B) = p.toMeasure A * q.toMeasure B := by
  classical
  have _ := Fintype.ofFinite α; have _ := Fintype.ofFinite β
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [Set.mem_prod, ha, hb, PMF.prod_apply]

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

private lemma modelTwo_pair_row_sum (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x₂ : ZMod 2) :
    ∑ x₁ : ZMod 2, ENNReal.ofReal
        ((if x₂ = 0 then 1 - q else q) * (if x₁ = x₂ then 1 - p else p)) =
      ENNReal.ofReal (if x₂ = 0 then 1 - q else q) := by
  rw [zmod2_sum_univ]
  rcases (by fin_cases x₂ <;> [left; right] <;> rfl : x₂ = 0 ∨ x₂ = 1) with rfl | rfl <;>
    simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]
  · rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hp1))
        (mul_nonneg (sub_nonneg.mpr hq1) hp0)]
    congr 1; ring
  · rw [← ENNReal.ofReal_add (mul_nonneg hq0 hp0) (mul_nonneg hq0 (sub_nonneg.mpr hp1))]
    congr 1; ring

private lemma floor_two_rpow_rate_bounds {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))
    r - 1 / (n : ℝ) < Real.logb 2 (Fintype.card (Fin M)) / (n : ℝ) ∧
      Real.logb 2 (Fintype.card (Fin M)) / (n : ℝ) ≤ r := by
  intro M
  have hM : 1 ≤ M := Nat.le_floor ((Nat.cast_one (R := ℝ)).symm ▸
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hr))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
    Nat.floor_le (Real.rpow_pos_of_pos zero_lt_two _).le
  have hlt : (2 : ℝ) ^ ((n : ℝ) * r) < 2 * (M : ℝ) := by
    have hfl : (2 : ℝ) ^ ((n : ℝ) * r) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlog_hi : Real.logb 2 (M : ℝ) ≤ (n : ℝ) * r :=
    (Real.logb_le_logb_of_le one_lt_two hM_pos hM_le).trans_eq
      (Real.logb_rpow zero_lt_two (by norm_num))
  have hlog_lo : (n : ℝ) * r - 1 < Real.logb 2 (M : ℝ) := by
    have hlog2 : Real.logb 2 (2 * (M : ℝ)) = 1 + Real.logb 2 (M : ℝ) := by
      rw [Real.logb_mul (by norm_num) hM_pos.ne', Real.logb_self_eq_one one_lt_two]
    have hlt_log : (n : ℝ) * r < Real.logb 2 (2 * (M : ℝ)) := by
      rw [← Real.logb_rpow zero_lt_two (by norm_num) (x := (n : ℝ) * r),
        Real.logb_lt_logb_iff one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) (by positivity)]
      exact hlt
    linarith
  rw [Fintype.card_fin]
  refine ⟨?_, (div_le_iff₀ hn_pos).mpr (by rwa [mul_comm])⟩
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]; linarith

private lemma map_termObs_zero_iidSourceLaw_eq_pi (P₀ : PMF (Fin 2 → ZMod 2)) (n : ℕ) :
    (iidSourceLaw P₀ n).map (termObs 0) = PMF.pi fun _ : Fin n ↦ P₀.map (fun x ↦ x 0) := by
  classical
  let φ : (Fin n → ZMod 2) × (Fin n → ZMod 2) ≃ (Fin n → Fin 2 → ZMod 2) :=
    ⟨fun uv t ↦ ![uv.1 t, uv.2 t], fun ω ↦ (fun t ↦ ω t 0, fun t ↦ ω t 1),
      fun _ ↦ by ext _ <;> rfl, fun _ ↦ by ext _ i; fin_cases i <;> rfl⟩
  ext x₁
  rw [iidSourceLaw_def, termObs_def, PMF.map_apply, tsum_fintype, ← φ.sum_comp,
    Fintype.sum_prod_type]
  trans ∑ v : Fin n → ZMod 2, PMF.pi (fun _ ↦ P₀) (φ (x₁, v))
  · rw [Finset.sum_eq_single x₁]
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [φ]
    · intro u _ hux; exact Finset.sum_eq_zero fun v _ ↦ by simp [φ, Ne.symm hux]
    · intro hx; exact absurd (Finset.mem_univ x₁) hx
  · simp_rw [PMF.pi_apply, φ, Equiv.coe_fn_mk]
    rw [← Fintype.prod_sum fun (t : Fin n) (b : ZMod 2) ↦ P₀ ![x₁ t, b]]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, ← pairEquivFinTwo.sum_comp, Fintype.sum_prod_type,
      zmod2_sum_univ]
    have hx : x₁ t = 0 ∨ x₁ t = 1 := by
      have hv : (x₁ t).val = 0 ∨ (x₁ t).val = 1 := by
        have hlt := ZMod.val_lt (x₁ t)
        omega
      rcases hv with h | h <;> [left; right] <;>
        exact ZMod.val_injective 2 (by simp [h, show (1 : ZMod 2).val = 1 by decide])
    rcases hx with h | h <;> simp [h, zmod2_sum_univ]

private lemma eventually_mul_rpow_two_lt_one {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (2 : ℝ) ^ (-(n : ℝ) * c) < 1 := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-c)) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos zero_lt_two _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have h0 : Filter.Tendsto (fun n : ℕ ↦ C * (2 : ℝ) ^ (-(n : ℝ) * c)) Filter.atTop (nhds 0) := by
    simpa [← Real.rpow_natCast ((2 : ℝ) ^ (-c)), ← Real.rpow_mul zero_lt_two.le,
      mul_comm, neg_mul] using ht.const_mul C
  exact h0.eventually (gt_mem_nhds one_pos)

private lemma eventually_sq_add_one_mul_rpow_two_le {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * r) ≤ (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) := by
  have hc : 0 < (r / 2) * Real.log 2 := mul_pos (half_pos hr) (Real.log_pos one_lt_two)
  have ht : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * ((r / 2) * Real.log 2)) ^ 2 *
      Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2)))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        hc)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)))
      Filter.atTop (nhds 0) := by
    have ht' := ht.mul_const ((((r / 2) * Real.log 2) ^ 2 * Real.exp (-((r / 2) * Real.log 2)))⁻¹)
    rw [zero_mul] at ht'
    refine ht'.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hexp : Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2))) =
        (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * Real.exp (-((r / 2) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hexp]; field_simp [(pow_pos hc 2).ne', (Real.exp_pos _).ne']
  filter_upwards [hdiv.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [show (2 : ℝ) ^ (-(n : ℝ) * r) =
      (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq
    (one_mul _)

/-! ### 1. Model 2 single-letter distribution, virtual BSC, and capacity -/

/-- Single-letter joint PMF of Model 2 on `ZMod 2 × ZMod 2` for `p, q ∈ [0, 1]`. -/
def modelTwoPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (ZMod 2 × ZMod 2) :=
  PMF.ofFintype
    (fun x : ZMod 2 × ZMod 2 ↦
      ENNReal.ofReal ((if x.2 = 0 then 1 - q else q) * (if x.1 = x.2 then 1 - p else p))) <| by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [modelTwo_pair_row_sum p q hp0 hp1 hq0 hq1, zmod2_sum_univ]
    simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]

/-- Definitional unfolding of `modelTwoPMF`. -/
lemma modelTwoPMF_def (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : ZMod 2 × ZMod 2) :
    modelTwoPMF p q hp0 hp1 hq0 hq1 x =
      ENNReal.ofReal ((if x.2 = 0 then 1 - q else q) * (if x.1 = x.2 then 1 - p else p)) := by
  rw [modelTwoPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `modelTwoPMF`. -/
@[simp] theorem modelTwoPMF_apply (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ZMod 2 × ZMod 2) :
    modelTwoPMF p q hp0 hp1 hq0 hq1 x =
      ENNReal.ofReal ((if x.2 = 0 then 1 - q else q) * (if x.1 = x.2 then 1 - p else p)) :=
  modelTwoPMF_def p q hp0 hp1 hq0 hq1 x

/-- Model 2 single-letter source law packaged as `PMF (Fin 2 → ZMod 2)` for `iidSourceLaw`. -/
def modelTwoSourcePMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (Fin 2 → ZMod 2) :=
  (modelTwoPMF p q hp0 hp1 hq0 hq1).map pairEquivFinTwo

/-- Definitional unfolding of `modelTwoSourcePMF`. -/
lemma modelTwoSourcePMF_def (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    modelTwoSourcePMF p q hp0 hp1 hq0 hq1 =
      (modelTwoPMF p q hp0 hp1 hq0 hq1).map pairEquivFinTwo := by
  rw [modelTwoSourcePMF]

/-- Pointwise evaluation of `modelTwoSourcePMF`. -/
@[simp] theorem modelTwoSourcePMF_apply (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Fin 2 → ZMod 2) :
    modelTwoSourcePMF p q hp0 hp1 hq0 hq1 x =
      modelTwoPMF p q hp0 hp1 hq0 hq1 (x 0, x 1) := by
  rw [modelTwoSourcePMF_def, pmf_map_equiv_apply, pairEquivFinTwo_symm_apply]

/-- Specialization of `modelTwoPMF` at `q = 1 / 2` recovers `modelOnePMF`. -/
theorem modelTwoPMF_half_eq_modelOnePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    modelTwoPMF p (1 / 2) hp0 hp1 (by norm_num) (by norm_num) = modelOnePMF p hp0 hp1 := by
  ext ⟨x₁, x₂⟩
  rw [modelTwoPMF_apply, modelOnePMF_apply]
  dsimp only
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ite_self]
  by_cases h : x₁ = x₂ <;> simp [h]

/-- Specialization of `modelTwoSourcePMF` at `q = 1 / 2` recovers `modelOneSourcePMF`. -/
theorem modelTwoSourcePMF_half_eq_modelOneSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    modelTwoSourcePMF p (1 / 2) hp0 hp1 (by norm_num) (by norm_num) =
      modelOneSourcePMF p hp0 hp1 := by
  rw [modelTwoSourcePMF_def, modelOneSourcePMF_def, modelTwoPMF_half_eq_modelOnePMF]

/-- The second marginal of `modelTwoPMF` is `Bern(q)`. -/
theorem modelTwoPMF_marginal_snd (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelTwoPMF p q hp0 hp1 hq0 hq1).map Prod.snd = modelOneNoisePMF q hq0 hq1 := by
  ext x₂
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  dsimp only
  trans ∑ x₁ : ZMod 2, modelTwoPMF p q hp0 hp1 hq0 hq1 (x₁, x₂)
  · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [zmod2_sum_univ]
    rcases (by fin_cases x₂ <;> [left; right] <;> rfl : x₂ = 0 ∨ x₂ = 1) with rfl | rfl <;>
      simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  · simp_rw [modelTwoPMF_apply]
    rw [modelTwo_pair_row_sum p q hp0 hp1 hq0 hq1 x₂, modelOneNoisePMF_apply]

/-- The first marginal of `modelTwoPMF` is `Bern(p + q - 2 * p * q)`. -/
theorem modelTwoPMF_marginal_fst (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelTwoPMF p q hp0 hp1 hq0 hq1).map Prod.fst =
      modelOneNoisePMF (p + q - 2 * p * q) (by nlinarith) (by nlinarith) := by
  ext x₁
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, modelOneNoisePMF_apply]
  rcases (by fin_cases x₁ <;> [left; right] <;> rfl : x₁ = 0 ∨ x₁ = 1) with rfl | rfl
  · simp only [zmod2_sum_univ, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide, modelTwoPMF_apply, add_zero]
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hp1))
        (mul_nonneg hq0 hp0)]
    congr 1; ring
  · simp only [zmod2_sum_univ, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide,
      modelTwoPMF_apply, zero_add, add_zero]
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq1) hp0)
        (mul_nonneg hq0 (sub_nonneg.mpr hp1))]
    congr 1; ring

/-- First coordinate marginal of `modelTwoSourcePMF` equals `Bern(p + q - 2 * p * q)`. -/
theorem modelTwoSourcePMF_map_zero (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map (fun x : Fin 2 → ZMod 2 ↦ x 0) =
      modelOneNoisePMF (p + q - 2 * p * q) (by nlinarith) (by nlinarith) := by
  rw [modelTwoSourcePMF_def, PMF.map_comp,
    show (fun x : Fin 2 → ZMod 2 ↦ x 0) ∘ pairEquivFinTwo = Prod.fst from
      funext fun _ ↦ by simp [pairEquivFinTwo_apply]]
  exact modelTwoPMF_marginal_fst p q hp0 hp1 hq0 hq1

/-- Virtual `BSC(p)` representation: `(x₂, v) ↦ (x₂ + v, x₂)` pushes `Bern(q) × Bern(p)` to
`modelTwoPMF p q`. -/
theorem modelTwoPMF_eq_map_add (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((modelOneNoisePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1)).map
        (fun xv : ZMod 2 × ZMod 2 ↦ (xv.1 + xv.2, xv.1)) =
      modelTwoPMF p q hp0 hp1 hq0 hq1 := by
  let φ : ZMod 2 × ZMod 2 ≃ ZMod 2 × ZMod 2 :=
    ⟨fun xv ↦ (xv.1 + xv.2, xv.1), fun y ↦ (y.2, y.1 - y.2),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by ext <;> [ring; rfl]⟩
  ext ⟨x₁, x₂⟩
  change (((modelOneNoisePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1)).map φ) (x₁, x₂) = _
  rw [pmf_map_equiv_apply, PMF.prod_apply, modelOneNoisePMF_apply, modelOneNoisePMF_apply,
    modelTwoPMF_apply, ← ENNReal.ofReal_mul (by split_ifs <;> linarith)]
  congr 2; by_cases h12 : x₁ = x₂ <;> simp [h12, sub_ne_zero.mpr, φ]

private lemma pi_modelTwoSourcePMF_map_snd_sub {ι : Type*} [Fintype ι]
    (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (PMF.pi fun _ : ι ↦ modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map
        (fun ω ↦ (fun t ↦ ω t 1, fun t ↦ ω t 0 - ω t 1)) =
      (PMF.pi fun _ : ι ↦ modelOneNoisePMF q hq0 hq1).prod
        (PMF.pi fun _ : ι ↦ modelOneNoisePMF p hp0 hp1) := by
  classical
  let φ : (ι → ZMod 2) × (ι → ZMod 2) ≃ (ι → Fin 2 → ZMod 2) :=
    ⟨fun xv t ↦ ![xv.1 t + xv.2 t, xv.1 t], fun ω ↦ (fun t ↦ ω t 1, fun t ↦ ω t 0 - ω t 1),
      fun _ ↦ by ext _ <;> simp, fun _ ↦ by ext _ i; fin_cases i <;> simp⟩
  ext ⟨x₂, v⟩
  change ((PMF.pi fun _ : ι ↦ modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map φ.symm) (x₂, v) = _
  rw [pmf_map_equiv_apply, Equiv.symm_symm, PMF.pi_apply, PMF.prod_apply,
    PMF.pi_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [φ, Equiv.coe_fn_mk, modelTwoSourcePMF_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, modelTwoPMF_apply, modelOneNoisePMF_apply,
    ← ENNReal.ofReal_mul (by split_ifs <;> linarith :
      0 ≤ (if x₂ t = 0 then 1 - q else q))]
  congr 2; by_cases hv : v t = 0 <;> simp [hv]

/-- Virtual `BSC(p)` block law for Model 2: `(X₂, X₁ - X₂)` is distributed as
`Bern(q)ⁿ × Bern(p)ⁿ`. -/
theorem iidSourceLaw_modelTwo_eq_prod_noise (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).map
        (fun ω ↦ (termObs 1 ω, termObs 0 ω - termObs 1 ω)) =
      (PMF.pi fun _ : Fin n ↦ modelOneNoisePMF q hq0 hq1).prod
        (PMF.pi fun _ : Fin n ↦ modelOneNoisePMF p hp0 hp1) := by
  rw [iidSourceLaw_def, termObs_def 0, termObs_def 1]
  exact pi_modelTwoSourcePMF_map_snd_sub p q hp0 hp1 hq0 hq1

/-- Under `iidSourceLaw (modelTwoSourcePMF p q) n`, `X₂` and `X₁ - X₂` are independent. -/
theorem indepFun_termObs_one_sub_modelTwo (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (termObs (n := n) (X := fun _ : Fin 2 ↦ ZMod 2) 1) ⟂ᵢ[
        (iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).toMeasure]
      (fun ω ↦ termObs 0 ω - termObs 1 ω) := by
  let Pₙ := iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n
  have hj := iidSourceLaw_modelTwo_eq_prod_noise p q hp0 hp1 hq0 hq1 n
  have h1 : Pₙ.map (termObs 1) = PMF.pi fun _ : Fin n ↦ modelOneNoisePMF q hq0 hq1 := by
    have h := congrArg (PMF.map Prod.fst) hj; rwa [PMF.map_comp, pmf_prod_map_fst] at h
  have h2 : Pₙ.map (fun ω ↦ termObs 0 ω - termObs 1 ω) =
      PMF.pi fun _ : Fin n ↦ modelOneNoisePMF p hp0 hp1 := by
    have h := congrArg (PMF.map Prod.snd) hj; rwa [PMF.map_comp, pmf_prod_map_snd] at h
  refine (indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_
  simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [hj, h1, h2]
  exact Measure.ext_of_singleton fun ⟨_, _⟩ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Difference vector `V = X₁ - X₂` under Model 2 has exact `BSC(p)` law `bscNoiseProb`. -/
theorem map_termObs_sub_iidSourceLaw_modelTwo (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (v : Fin n → ZMod 2) :
    ((iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).map
        (fun ω ↦ termObs 0 ω - termObs 1 ω)) v =
      ENNReal.ofReal (bscNoiseProb (Fin n) p v) := by
  have h := congrArg (PMF.map Prod.snd) (iidSourceLaw_modelTwo_eq_prod_noise p q hp0 hp1 hq0 hq1 n)
  rw [PMF.map_comp, pmf_prod_map_snd] at h
  dsimp only [Function.comp_def] at h
  rw [congrArg (fun q' : PMF (Fin n → ZMod 2) ↦ q' v) h, PMF.pi_apply, bscNoiseProb_eq_prod]
  simp_rw [modelOneNoisePMF_apply]
  exact (ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by split_ifs <;> linarith).symm

/-- Terminal 1's block observation under Model 2 has i.i.d. product law `PMF.pi (fun _ ↦ P₁)`. -/
theorem map_termObs_zero_iidSourceLaw_modelTwo (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).map (termObs 0) =
      PMF.pi fun _ : Fin n ↦
        (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ x 0) :=
  map_termObs_zero_iidSourceLaw_eq_pi _ n

/-- Base-2 entropy of `modelOneNoisePMF r` equals `bitBinaryEntropy r`. -/
theorem pmfBitEntropy_modelOneNoisePMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pmfBitEntropy (modelOneNoisePMF r hr0 hr1) = bitBinaryEntropy r := by
  rw [pmfBitEntropy_eq_div_log_two, pmfShannonEntropyReal_def, zmod2_sum_univ]
  have h0 : (modelOneNoisePMF r hr0 hr1 0).toReal = 1 - r := by
    rw [modelOneNoisePMF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]
  have h1 : (modelOneNoisePMF r hr0 hr1 1).toReal = r := by
    rw [modelOneNoisePMF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h
        (by decide : (1 : ZMod 2) ≠ 0)),
      ENNReal.toReal_ofReal hr0]
  rw [h0, h1, bitBinaryEntropy_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two,
    Nat.cast_ofNat, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring_nf

/-- Joint base-2 entropy of Model 2 equals `bitBinaryEntropy q + bitBinaryEntropy p`. -/
theorem pmfBitEntropy_modelTwoPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmfBitEntropy (modelTwoPMF p q hp0 hp1 hq0 hq1) =
      bitBinaryEntropy q + bitBinaryEntropy p := by
  have htr (x₁ x₂ : ZMod 2) : (modelTwoPMF p q hp0 hp1 hq0 hq1 (x₁, x₂)).toReal =
      (if x₂ = 0 then 1 - q else q) * (if x₁ = x₂ then 1 - p else p) := by
    rw [modelTwoPMF_apply, ENNReal.toReal_ofReal]; split_ifs <;> positivity
  rw [pmfBitEntropy_eq_div_log_two, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp only [zmod2_sum_univ, htr, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide, Real.negMulLog_mul,
    bitBinaryEntropy_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  field_simp [(Real.log_pos one_lt_two).ne']; ring

/-- SK capacity of Model 2: $I_2(X_1 \wedge X_2) = h(p + q - 2pq) - h(p)$. -/
theorem bitMutualInfoRV_modelTwoPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitMutualInfoRV Prod.fst Prod.snd (modelTwoPMF p q hp0 hp1 hq0 hq1).toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p := by
  rw [bitMutualInfoRV_eq_add_sub_joint measurable_fst.aemeasurable measurable_snd.aemeasurable,
    bitEntropyRV_pmf_map _ measurable_fst, modelTwoPMF_marginal_fst,
    pmfBitEntropy_modelOneNoisePMF, bitEntropyRV_pmf_map _ measurable_snd,
    modelTwoPMF_marginal_snd, pmfBitEntropy_modelOneNoisePMF,
    show (fun ω : ZMod 2 × ZMod 2 ↦ (ω.1, ω.2)) = id from rfl,
    bitEntropyRV_toMeasure_id, pmfBitEntropy_modelTwoPMF]
  ring

/-- Single-letter SK capacity on `modelTwoSourcePMF`. -/
theorem bitMutualInfoRV_modelTwoSourcePMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitMutualInfoRV (fun x : Fin 2 → ZMod 2 ↦ x 0) (fun x : Fin 2 → ZMod 2 ↦ x 1)
        (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p := by
  rw [← bitMutualInfoRV_modelTwoPMF p q hp0 hp1 hq0 hq1, bitMutualInfoRV_def, bitMutualInfoRV_def,
    mutualInfoRV_def, mutualInfoRV_def, modelTwoSourcePMF_def]
  simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [PMF.map_comp,
    show ((fun ω : Fin 2 → ZMod 2 ↦ (ω 0, ω 1)) ∘ ⇑pairEquivFinTwo) =
        fun ω : ZMod 2 × ZMod 2 ↦ (ω.1, ω.2) from
      funext fun ⟨_, _⟩ ↦ by simp [pairEquivFinTwo_apply]]

/-- For `0 < p < 1 / 2` and `0 < q < 1`, the Model 2 SK capacity lies strictly in `(0, 1)`. -/
theorem modelTwoCapacity_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p ∧
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p < 1 := by
  let r := p + q - 2 * p * q
  have hpr : p < r := by dsimp [r]; nlinarith
  have hrp : r < 1 - p := by dsimp [r]; nlinarith
  have hlt : bitBinaryEntropy p < bitBinaryEntropy r := by
    by_cases hr_half : r ≤ 1 / 2
    · exact bitBinaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨by linarith, hr_half⟩ hpr
    · rw [← bitBinaryEntropy_symm p]
      exact bitBinaryEntropy_strictAntiOn ⟨le_of_not_ge hr_half, by linarith⟩
        ⟨by linarith, by linarith⟩ hrp
  have hp_pos : 0 < bitBinaryEntropy p := bitBinaryEntropy_pos hp0 (by linarith)
  have hr_le : bitBinaryEntropy r ≤ 1 := bitBinaryEntropy_le_one (by linarith) (by linarith)
  exact ⟨sub_pos.mpr hlt, by linarith⟩

/-! ### 2. Regular-subset secret-key construction -/

/-- Type-and-coset key `(Pmat *ᵥ x, empiricalCounts x)` partitioning typical sequences in each
coset into regular subsets of equal type. -/
def modelTwoTypeKey {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    (Fin m → ZMod 2) × (ZMod 2 → Fin (n + 1)) :=
  (Pmat *ᵥ x, fun a ↦
    ⟨(Finset.univ.filter fun t : Fin n ↦ x t = a).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩)

/-- Definitional unfolding of `modelTwoTypeKey`. -/
lemma modelTwoTypeKey_def {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    modelTwoTypeKey Pmat = fun x : Fin n → ZMod 2 ↦
      (Pmat *ᵥ x, fun a ↦
        ⟨(Finset.univ.filter fun t : Fin n ↦ x t = a).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩) := by
  funext _; rw [modelTwoTypeKey]

/-- Pointwise evaluation of `modelTwoTypeKey`. -/
@[simp] theorem modelTwoTypeKey_apply {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    modelTwoTypeKey Pmat x =
      (Pmat *ᵥ x, fun a ↦
        ⟨(Finset.univ.filter fun t : Fin n ↦ x t = a).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩) := by
  rw [modelTwoTypeKey]

/-- Joint probability law `P₀^n × Unif(Fin M) × Unif(Fin M)` pairing the `n`-block source with
independent fallback uniform keys at Terminals 1 and 2. -/
def modelTwoJointPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n M : ℕ) (hM : 1 ≤ M) : PMF ((Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) :=
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  (iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).prod
    ((PMF.uniformFintype (Fin M)).prod (PMF.uniformFintype (Fin M)))

/-- Definitional unfolding of `modelTwoJointPMF`. -/
lemma modelTwoJointPMF_def (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n M : ℕ) (hM : 1 ≤ M) :
    modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM =
      let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      (iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n).prod
        ((PMF.uniformFintype (Fin M)).prod (PMF.uniformFintype (Fin M))) := by
  rw [modelTwoJointPMF]

/-- Pointwise evaluation of `modelTwoJointPMF`. -/
@[simp] theorem modelTwoJointPMF_apply (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n M : ℕ) (hM : 1 ≤ M)
    (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) :
    modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM ω =
      iidSourceLaw (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) n ω.1 *
        ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [modelTwoJointPMF_def, PMF.prod_apply, PMF.prod_apply]
  simp_rw [PMF.uniformFintype_apply, Fintype.card_fin]

/-- Terminal 1's key `K₁` in Model 2: regular-subset bin index of `X₁`, or fallback `ω.2.1`. -/
def modelTwoKey1 {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (M : ℕ)
    (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) : Fin M :=
  (regularFiberAssign T (modelTwoTypeKey Pmat) M (termObs 0 ω.1)).getD ω.2.1

/-- Definitional unfolding of `modelTwoKey1`. -/
lemma modelTwoKey1_def {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (M : ℕ) :
    modelTwoKey1 T Pmat M = fun ω ↦
      (regularFiberAssign T (modelTwoTypeKey Pmat) M (termObs 0 ω.1)).getD ω.2.1 := by
  funext _; rw [modelTwoKey1]

/-- Pointwise evaluation of `modelTwoKey1`. -/
@[simp] theorem modelTwoKey1_apply {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (M : ℕ)
    (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) :
    modelTwoKey1 T Pmat M ω =
      (regularFiberAssign T (modelTwoTypeKey Pmat) M (termObs 0 ω.1)).getD ω.2.1 := by
  rw [modelTwoKey1]

/-- Terminal 2's key `K₂` in Model 2: regular-subset bin index of `swEstimate`, or `ω.2.2`. -/
def modelTwoKey2 {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (M : ℕ)
    (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) : Fin M :=
  (regularFiberAssign T (modelTwoTypeKey Pmat) M
    (swEstimate e Pmat (termObs 1 ω.1) (Pmat *ᵥ termObs 0 ω.1))).getD ω.2.2

/-- Definitional unfolding of `modelTwoKey2`. -/
lemma modelTwoKey2_def {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (M : ℕ) :
    modelTwoKey2 T Pmat e M = fun ω ↦
      (regularFiberAssign T (modelTwoTypeKey Pmat) M
        (swEstimate e Pmat (termObs 1 ω.1) (Pmat *ᵥ termObs 0 ω.1))).getD ω.2.2 := by
  funext _; rw [modelTwoKey2]

/-- Pointwise evaluation of `modelTwoKey2`. -/
@[simp] theorem modelTwoKey2_apply {m n : ℕ} (T : Finset (Fin n → ZMod 2))
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (M : ℕ)
    (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) :
    modelTwoKey2 T Pmat e M ω =
      (regularFiberAssign T (modelTwoTypeKey Pmat) M
        (swEstimate e Pmat (termObs 1 ω.1) (Pmat *ᵥ termObs 0 ω.1))).getD ω.2.2 := by
  rw [modelTwoKey2]

/-! ### 3. Regular-subset tail, key statistics, Theorem 2, and strong SK achievability -/

/-- Exponential tail bound on `T \ F` for regular-subset extraction in Model 2. -/
theorem modelTwo_sdiff_regularFiberKeep_prob_le {p q ξ ε ε' : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m n M : ℕ} (hM : 1 ≤ M) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (hm : (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε))
    (hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
      ((bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) - ε'))) :
    let P₁ := (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ x 0)
    let T := weakTypicalSet P₁ n ξ
    let F := regularFiberKeep T (modelTwoTypeKey Pmat) M
    (∑ x ∈ T \ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) ≤
      ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - ξ - ε)) := by
  intro P₁ T F
  have hP1_ent : pmfBitEntropy P₁ = bitBinaryEntropy (p + q - 2 * p * q) := by
    rw [show P₁ = (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ x 0) from rfl,
      modelTwoSourcePMF_map_zero, pmfBitEntropy_modelOneNoisePMF]
  have hsum_le : (∑ x ∈ T \ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) ≤
      ((T \ F).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P₁ - ξ)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun x hx ↦
      (mem_weakTypicalSet_iff.mp (Finset.mem_sdiff.mp hx).1).2
  have hcard : ((T \ F).card : ℝ) ≤ ((2 : ℝ) ^ m * (n + 1 : ℝ) ^ 2) * (M : ℝ) := by
    have hc := card_sdiff_regularFiberKeep_le T (modelTwoTypeKey Pmat) hM
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hm_rpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((n : ℝ) * (bitBinaryEntropy p + ε)) := by
    rw [← Real.rpow_natCast (2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hm.le
  have hexp : ((2 : ℝ) ^ ((n : ℝ) * (bitBinaryEntropy p + ε)) * (n + 1 : ℝ) ^ 2) *
        (2 : ℝ) ^ ((n : ℝ) *
          ((bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) - ε')) *
        (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P₁ - ξ)) =
      ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - ξ - ε)) := by
    rw [hP1_ent, show ∀ a b c d : ℝ, (a * b) * c * d = b * (a * c * d) from fun _ _ _ _ ↦ by ring,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 2; ring
  refine hsum_le.trans ((mul_le_mul_of_nonneg_right hcard
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hm_rpow (by positivity))
    hM_le (Nat.cast_nonneg M) (by positivity))
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq hexp

/-- Upper bound on the key disagreement probability `Pr{K₁ ≠ K₂}` by the Slepian–Wolf
decoding error plus the probability of falling outside the regular-subset keep set `F`. -/
theorem modelTwoKey_error_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)) :
    let P₀ := modelTwoSourcePMF p q hp0 hp1 hq0 hq1
    let P₁ := P₀.map (fun x ↦ x 0)
    let F := regularFiberKeep T (modelTwoTypeKey Pmat) M
    let Pjoint := modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM
    Pjoint.toMeasure.real
        {ω | modelTwoKey1 T Pmat M ω ≠ modelTwoKey2 T Pmat e M ω} ≤
      bscCosetDecodingError Pmat.checkedBy p +
        (1 - ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) := by
  intro P₀ P₁ F Pjoint
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let A : Set ((Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) :=
    {ω | swEstimate e Pmat (termObs 1 ω.1) (Pmat *ᵥ termObs 0 ω.1) ≠ termObs 0 ω.1}
  let B : Set ((Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) := {ω | termObs 0 ω.1 ∉ F}
  have hsub : {ω | modelTwoKey1 T Pmat M ω ≠ modelTwoKey2 T Pmat e M ω} ⊆ A ∪ B := by
    intro ω hne
    by_cases hA : ω ∈ A
    · exact Or.inl hA
    · right
      intro hF
      apply hne
      have hsw : swEstimate e Pmat (termObs 1 ω.1) (Pmat *ᵥ termObs 0 ω.1) = termObs 0 ω.1 :=
        not_ne_iff.mp hA
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (mem_regularFiberKeep_iff.mp hF).2
      rw [modelTwoKey1_apply, modelTwoKey2_apply, hsw, hk]; rfl
  have hmap_fst : Pjoint.map Prod.fst = iidSourceLaw P₀ n := by
    dsimp only [Pjoint]; rw [modelTwoJointPMF_def]; exact pmf_prod_map_fst _ _
  have h1 : Pjoint.toMeasure.real A = bscCosetDecodingError Pmat.checkedBy p := by
    let A₀ : Set (Fin n → Fin 2 → ZMod 2) :=
      {η | swEstimate e Pmat (termObs 1 η) (Pmat *ᵥ termObs 0 η) ≠ termObs 0 η}
    rw [show A = Prod.fst ⁻¹' A₀ from rfl, Measure.real_def,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete, hmap_fst]
    obtain ⟨hmk, hsec⟩ := cosetLeader_section_mk Pmat e he
    let V : (Fin n → Fin 2 → ZMod 2) → (Fin n → ZMod 2) := fun η ↦ termObs 0 η - termObs 1 η
    have hset : A₀ = V ⁻¹' {v | e (Pmat *ᵥ v) ≠ v} := by
      ext η; simp only [A₀, Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, swEstimate_eq_iff, V]
    rw [← bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy p _ hsec]
    simp_rw [hmk]
    rw [hset, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_map V _ Measurable.of_discrete, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum fun v _ ↦
        ne_top_of_le_ne_top (PMF.apply_ne_top _ v) (Set.indicator_le_self _ _ v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [Set.indicator_of_mem (s := {v | e (Pmat *ᵥ v) ≠ v}) hv]
      dsimp only [P₀, V]
      rw [map_termObs_sub_iidSourceLaw_modelTwo p q hp0 hp1 hq0 hq1 n v,
        ENNReal.toReal_ofReal (bscNoiseProb_nonneg ⟨hp0, hp1⟩ v)]
    · rw [Set.indicator_of_notMem (s := {v | e (Pmat *ᵥ v) ≠ v}) hv, ENNReal.toReal_zero]
  have h2 : Pjoint.toMeasure.real B = 1 - ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal := by
    have hmap_x1 : Pjoint.map (fun ω ↦ termObs 0 ω.1) = PMF.pi fun _ : Fin n ↦ P₁ := by
      rw [show (fun ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M ↦ termObs 0 ω.1) =
          termObs 0 ∘ Prod.fst from rfl, ← PMF.map_comp, hmap_fst]
      exact map_termObs_zero_iidSourceLaw_modelTwo p q hp0 hp1 hq0 hq1 n
    rw [show B = (fun ω ↦ termObs 0 ω.1) ⁻¹' (F : Set (Fin n → ZMod 2))ᶜ from rfl,
      Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete, hmap_x1, ← Measure.real_def,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, Measure.real_def,
      PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦
        ne_top_of_le_ne_top (PMF.apply_ne_top _ x) (Set.indicator_le_self _ _ x)]
    congr 1
    simp_rw [Set.indicator_apply, Finset.mem_coe]
    rw [show (∑ x : Fin n → ZMod 2,
          (if x ∈ F then PMF.pi (fun _ : Fin n ↦ P₁) x else 0).toReal) =
          ∑ x : Fin n → ZMod 2,
            if x ∈ F then (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal else 0 from
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ F <;> simp [hx],
      Finset.sum_ite_mem, Finset.univ_inter]
  exact (measureReal_mono hsub).trans ((measureReal_union_le A B).trans_eq (by rw [h1, h2]))

/-- Exact conditional uniformity and joint product law for `(Pmat *ᵥ X₁, K₁)`: on every
syndrome coset `s`, `K₁` is uniformly distributed on `Fin M` and independent of `Pmat *ᵥ X₁`. -/
theorem modelTwoKey1_joint_syndrome {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    let P₀ := modelTwoSourcePMF p q hp0 hp1 hq0 hq1
    let Q₁ := PMF.pi fun _ : Fin n ↦ P₀.map (fun x ↦ x 0)
    let Pjoint := modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    Pjoint.map (fun ω ↦ (Pmat *ᵥ termObs 0 ω.1, modelTwoKey1 T Pmat M ω)) =
      (Q₁.map (fun x ↦ Pmat *ᵥ x)).prod (PMF.uniformFintype (Fin M)) := by
  intro P₀ Q₁ Pjoint
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let U := PMF.uniformFintype (Fin M)
  let F := regularFiberKeep T (modelTwoTypeKey Pmat) M
  let key := modelTwoTypeKey Pmat
  let g : (Fin n → ZMod 2) × Fin M → (Fin m → ZMod 2) × Fin M :=
    fun xu ↦ (Pmat *ᵥ xu.1, (regularFiberAssign T key M xu.1).getD xu.2)
  have hmarg : Pjoint.map (fun ω ↦ (termObs 0 ω.1, ω.2.1)) = Q₁.prod U := by
    have hfst : Pjoint.map (fun ω ↦ (ω.1, ω.2.1)) = (iidSourceLaw P₀ n).prod U := by
      ext ⟨η, u₁⟩
      dsimp only [Pjoint]
      rw [modelTwoJointPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      trans ∑ u₂ : Fin M, iidSourceLaw P₀ n η * (U u₁ * U u₂)
      · rw [Finset.sum_eq_single η]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
          · exact Finset.sum_congr rfl fun u₂ _ ↦ by
              simp only [↓reduceIte, PMF.prod_apply]; rfl
          · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun v₂ _ ↦ by
              simp [Prod.ext_iff, Ne.symm hv₁]
          · intro hu; exact absurd (Finset.mem_univ u₁) hu
        · intro ω₁ _ hω₁; exact Finset.sum_eq_zero fun ω₂ _ ↦ by
            simp [Prod.ext_iff, Ne.symm hω₁]
        · intro hη; exact absurd (Finset.mem_univ η) hη
      · rw [← Finset.mul_sum, ← Finset.mul_sum,
          show (∑ u₂ : Fin M, U u₂) = 1 from (tsum_fintype U).symm.trans U.tsum_coe,
          mul_one, PMF.prod_apply]
    have hcomp : (fun ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M ↦
          (termObs 0 ω.1, ω.2.1)) =
        Prod.map (termObs 0) id ∘ (fun ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M ↦
          (ω.1, ω.2.1)) := rfl
    rw [hcomp, ← PMF.map_comp, hfst]
    ext ⟨x₁, u₁⟩
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ η : Fin n → Fin 2 → ZMod 2,
        (if x₁ = termObs 0 η then iidSourceLaw P₀ n η else 0) * U u₁
    · refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.sum_eq_single u₁]
      · by_cases hx : x₁ = termObs 0 η <;> simp [Prod.map, hx, PMF.prod_apply]
      · intro v₁ _ hv₁; simp [Prod.map, Ne.symm hv₁]
      · intro hu; exact absurd (Finset.mem_univ u₁) hu
    · rw [← Finset.sum_mul,
        show (∑ η : Fin n → Fin 2 → ZMod 2,
            if x₁ = termObs 0 η then iidSourceLaw P₀ n η else 0) = Q₁ x₁ by
          dsimp only [Q₁, P₀]
          rw [← map_termObs_zero_iidSourceLaw_modelTwo p q hp0 hp1 hq0 hq1 n,
            PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun η _ ↦ by
            by_cases h : x₁ = termObs 0 η <;> simp [h],
        PMF.prod_apply]
  have hcomp_g : (fun ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M ↦
        (Pmat *ᵥ termObs 0 ω.1, modelTwoKey1 T Pmat M ω)) =
      g ∘ (fun ω ↦ (termObs 0 ω.1, ω.2.1)) := by
    ext ω <;> simp [g, modelTwoKey1_apply, key]
  rw [hcomp_g, ← PMF.map_comp, hmarg]
  ext ⟨s, k⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hU_toReal : ∀ u : Fin M, (U u).toReal = (M : ℝ)⁻¹ := fun u ↦ by
    simp [U, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hU_sum : ∑ u : Fin M, (U u).toReal = 1 := by
    simp [hU_toReal, Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hM_ne]
  have hw : ∀ x ∈ T, ∀ y ∈ T, key x = key y → (Q₁ x).toReal = (Q₁ y).toReal :=
    fun x _ y _ hxy ↦ congrArg ENNReal.toReal <| pmf_pi_const_eq_of_counts_eq _ fun a ↦
      congrArg Fin.val (congrFun (congrArg Prod.snd hxy) a)
  have hinner : ∀ x : Fin n → ZMod 2,
      (∑ u : Fin M, (if (s, k) = g (x, u) then (Q₁.prod U) (x, u) else 0)).toReal =
        if x ∈ F then
          (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
        else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0) := fun x ↦ by
    rw [ENNReal.toReal_sum (fun u _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    have hterm : ∀ u : Fin M,
        (if (s, k) = g (x, u) then (Q₁.prod U) (x, u) else 0).toReal =
          if (s, k) = g (x, u) then (Q₁ x).toReal * (U u).toReal else 0 := fun u ↦ by
      split_ifs <;> simp [PMF.prod_apply, ENNReal.toReal_mul]
    simp_rw [hterm]
    by_cases hxF : x ∈ F
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxF h)]
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (mem_regularFiberKeep_iff.mp hxF).2
      change regularFiberAssign T key M x = some j at hj
      have hgj : ∀ u : Fin M, g (x, u) = (Pmat *ᵥ x, j) := fun u ↦ by simp [g, hj]
      simp_rw [hgj, Prod.ext_iff, eq_comm]
      by_cases hps : Pmat *ᵥ x = s <;> by_cases hjk : j = k <;>
        simp [hps, hjk, hj, ← Finset.mul_sum, hU_sum]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxF)]
      have hnone : regularFiberAssign T key M x = none := by
        by_cases hxT : x ∈ T
        · exact Option.not_isSome_iff_eq_none.mp fun hs ↦
            hxF (mem_regularFiberKeep_iff.mpr ⟨hxT, hs⟩)
        · rw [regularFiberAssign_def]; split_ifs <;> rfl
      have hgn : ∀ u : Fin M, g (x, u) = (Pmat *ᵥ x, u) := fun u ↦ by simp [g, hnone]
      simp_rw [hgn, Prod.ext_iff]
      by_cases hps : Pmat *ᵥ x = s
      · simp only [hps, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single k (fun u _ huk ↦ by simp [Ne.symm huk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp [hU_toReal]
      · simp [hps, Ne.symm hps]
  have hsum_inner :
      (∑ x : Fin n → ZMod 2,
          (∑ u : Fin M, (if (s, k) = g (x, u) then (Q₁.prod U) (x, u) else 0)).toReal) =
        ∑ x : Fin n → ZMod 2,
          if x ∈ F then
            (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
          else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by convert hinner x
  trans ∑ x : Fin n → ZMod 2,
      if x ∈ F then
        (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
      else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0)
  · rw [← hsum_inner]
    exact Finset.sum_congr rfl fun x _ ↦ by convert rfl
  have hsplit_F := (Finset.sum_add_sum_compl F (fun x ↦ if x ∈ F then
    (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
    else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0))).symm
  have hF_simp : (∑ x ∈ F, if x ∈ F then
        (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
        else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0)) =
      ∑ x ∈ F, if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then
        (Q₁ x).toReal else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hFc_simp : (∑ x ∈ Fᶜ, if x ∈ F then
        (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0)
        else (if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0)) =
      ∑ x ∈ Fᶜ, if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hx)]
  have hF_part : (∑ x ∈ F, if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then
        (Q₁ x).toReal else 0) =
      ∑ x ∈ F, if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0 := by
    have hdiv := sum_regularFiberAssign_eq_div hM (Prod.fst :
      (Fin m → ZMod 2) × (ZMod 2 → Fin (n + 1)) → Fin m → ZMod 2) s hw k
    have hdiv' : (M : ℝ) * ∑ x ∈ F,
          (if Pmat *ᵥ x = s ∧ regularFiberAssign T key M x = some k then (Q₁ x).toReal else 0) =
        ∑ x ∈ F, if Pmat *ᵥ x = s then (Q₁ x).toReal else 0 := by
      simpa [F, key, modelTwoTypeKey_apply] using hdiv
    rw [← mul_left_inj' hM_ne, mul_comm _ (M : ℝ), hdiv', Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hps <;> [field_simp [hM_ne]; simp]
  rw [hsplit_F, hF_simp, hFc_simp, hF_part, Finset.sum_add_sum_compl F]
  rw [show (∑ x : Fin n → ZMod 2,
        if Pmat *ᵥ x = s then (Q₁ x).toReal * (M : ℝ)⁻¹ else 0) =
        ∑ x : Fin n → ZMod 2,
          (if s = Pmat *ᵥ x then (Q₁ x).toReal else 0) * (M : ℝ)⁻¹ from
      Finset.sum_congr rfl fun x _ ↦ by
        by_cases h : Pmat *ᵥ x = s
        · simp [h]
        · simp [h, Ne.symm h]]
  rw [← Finset.sum_mul, PMF.prod_apply, ENNReal.toReal_mul, hU_toReal k, PMF.map_apply,
    tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- Under `modelTwoJointPMF`, `K₁` is uniformly distributed on `Fin M`. -/
theorem map_modelTwoKey1_eq_uniformFintype {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM).map (modelTwoKey1 T Pmat M) =
      PMF.uniformFintype (Fin M) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have h := congrArg (PMF.map Prod.snd)
    (modelTwoKey1_joint_syndrome hp0 hp1 hq0 hq1 hM T Pmat)
  rwa [PMF.map_comp, pmf_prod_map_snd] at h

/-- Base-2 entropy of `K₁` equals `Real.logb 2 (Fintype.card (Fin M))`. -/
theorem bitEntropyRV_modelTwoKey1 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    bitEntropyRV (modelTwoKey1 T Pmat M)
        (modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM).toMeasure =
      Real.logb 2 (Fintype.card (Fin M)) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [bitEntropyRV_pmf_map _ Measurable.of_discrete,
    map_modelTwoKey1_eq_uniformFintype hp0 hp1 hq0 hq1 hM T Pmat,
    pmfBitEntropy_uniformFintype]

/-- `K₁` is independent of the public syndrome `F = Pmat *ᵥ X₁`. -/
theorem indepFun_modelTwoKey1_syndrome {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    modelTwoKey1 T Pmat M ⟂ᵢ[(modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM).toMeasure]
      (fun ω ↦ Pmat *ᵥ termObs 0 ω.1) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let Pjoint := modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM
  let Q₁ := PMF.pi fun _ : Fin n ↦ (modelTwoSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ x 0)
  have hj := modelTwoKey1_joint_syndrome hp0 hp1 hq0 hq1 hM T Pmat
  have hF : Pjoint.map (fun ω ↦ Pmat *ᵥ termObs 0 ω.1) = Q₁.map (fun x ↦ Pmat *ᵥ x) := by
    have h := congrArg (PMF.map Prod.fst) hj; rwa [PMF.map_comp, pmf_prod_map_fst] at h
  have hK := map_modelTwoKey1_eq_uniformFintype hp0 hp1 hq0 hq1 hM T Pmat
  refine ((indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_).symm
  simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [hj, hF, hK]
  exact Measure.ext_of_singleton fun ⟨_, _⟩ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Zero secrecy leakage for Model 2: $I_2(K_1 \wedge \mathbf{F}) = 0$. -/
theorem bitMutualInfoRV_modelTwoKey1_syndrome {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) :
    bitMutualInfoRV (modelTwoKey1 T Pmat M) (fun ω ↦ Pmat *ᵥ termObs 0 ω.1)
        (modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM).toMeasure = 0 :=
  (bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr
    (indepFun_modelTwoKey1_syndrome hp0 hp1 hq0 hq1 hM T Pmat)

/-- **Theorem 2 (Repaired)**: for `0 < p < 1 / 2`, `0 < q < 1`, and `0 < ξ`, `0 < ε`,
`ξ + ε < ε' < I(X₁ ∧ X₂)`, the regular-subset scheme with key size `M = ⌊2^(n(I - ε'))⌋`
achieves exponential agreement, zero leakage, uniformity `H₂(K₁) = log₂ M`, and rate
`I - ε' - 1/n < H₂(K₁)/n ≤ I - ε'`. -/
theorem theorem_2_repaired {p q ξ ε ε' : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hξ : 0 < ξ) (hε : 0 < ε) (hξe : ξ + ε < ε')
    (hε' : ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    let cap := bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p
    let P₀ := modelTwoSourcePMF p q hp0.le
      (hp1.le.trans (div_le_self zero_le_one one_le_two)) hq0.le hq1.le
    let P₁ := P₀.map (fun x : Fin 2 → ZMod 2 ↦ x 0)
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
        (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        m < n ∧ Pmat.rank = m ∧ (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) ∧
        (∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)) ∧
        let T := weakTypicalSet P₁ n ξ
        let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (cap - ε')))
        ∃ hM : 1 ≤ M,
          let Pjoint := modelTwoJointPMF p q hp0.le
            (hp1.le.trans (div_le_self zero_le_one one_le_two)) hq0.le hq1.le n M hM
          1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤
            Pjoint.toMeasure.real {ω | modelTwoKey1 T Pmat M ω = modelTwoKey2 T Pmat e M ω} ∧
          bitMutualInfoRV (modelTwoKey1 T Pmat M) (fun ω ↦ Pmat *ᵥ termObs 0 ω.1)
            Pjoint.toMeasure = 0 ∧
          bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure =
            Real.logb 2 (Fintype.card (Fin M)) ∧
          cap - ε' - 1 / (n : ℝ) <
            bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure / (n : ℝ) ∧
          bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure / (n : ℝ) ≤ cap - ε' := by
  intro cap P₀ P₁
  have hp_le1 : p ≤ 1 := by linarith
  have hP₁_pos : ∀ a : ZMod 2, 0 < P₁ a := fun a ↦ by
    have hr0 : 0 < p + q - 2 * p * q := by nlinarith
    have hr1 : p + q - 2 * p * q < 1 := by nlinarith
    dsimp [P₁, P₀]; rw [modelTwoSourcePMF_map_zero, modelOneNoisePMF_apply]
    rcases (by fin_cases a <;> [left; right] <;> rfl : a = 0 ∨ a = 1) with rfl | rfl <;>
      simp [ENNReal.ofReal_pos, sub_pos.mpr hr1, hr0]
  obtain ⟨η_sw, hη_sw_pos, N_sw, hN_sw⟩ :=
    exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  obtain ⟨c₁, hc₁_pos, hT_ev⟩ := eventually_weakTypicalSet_prob_ge_one_sub_exp P₁ hP₁_pos hξ
  have hgap_pos : 0 < ε' - ξ - ε := by linarith
  let r₀ : ℝ := min η_sw (min c₁ ((ε' - ξ - ε) / 2))
  have hr₀_pos : 0 < r₀ := lt_min hη_sw_pos (lt_min hc₁_pos (half_pos hgap_pos))
  let η' : ℝ := r₀ / 2
  have hη'_pos : 0 < η' := half_pos hr₀_pos
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ N_sw ≤ n ∧
      1 - (2 : ℝ) ^ (-(n : ℝ) * c₁) ≤
        ∑ x ∈ weakTypicalSet P₁ n ξ, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal ∧
      ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - ξ - ε)) ≤
        (2 : ℝ) ^ (-(n : ℝ) * ((ε' - ξ - ε) / 2)) ∧
      (3 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η') < 1 :=
    (Filter.eventually_ge_atTop 1).and <| (Filter.eventually_ge_atTop N_sw).and <|
      hT_ev.and <| (eventually_sq_add_one_mul_rpow_two_le hgap_pos).and
        (eventually_mul_rpow_two_lt_one hη'_pos 3)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨η', hη'_pos, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn_sw, hT_prob, hsq_tail, h3_lt⟩ := hN₀ n hn
  obtain ⟨m, Pmat, hm_lt, hrank, hm_rate, hdec⟩ := hN_sw n hn_sw
  obtain ⟨e, he⟩ := exists_cosetLeader_syndrome_map Pmat hrank
  have hm_rate' : (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) := by
    simpa [bitBinaryEntropy_def] using hm_rate
  let T := weakTypicalSet P₁ n ξ
  let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (cap - ε')))
  have hM : 1 ≤ M := Nat.le_floor ((Nat.cast_one (R := ℝ)).symm ▸
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith)))
  let F := regularFiberKeep T (modelTwoTypeKey Pmat) M
  let Pjoint := modelTwoJointPMF p q hp0.le hp_le1 hq0.le hq1.le n M hM
  let K₁ := modelTwoKey1 T Pmat M
  let K₂ := modelTwoKey2 T Pmat e M
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (cap - ε')) :=
    Nat.floor_le (Real.rpow_pos_of_pos zero_lt_two _).le
  have hsdiff : (∑ x ∈ T \ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) ≤
      ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - ξ - ε)) :=
    modelTwo_sdiff_regularFiberKeep_prob_le hp0.le hp_le1 hq0.le hq1.le hM Pmat hm_rate' hM_le
  have hF_sum : ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal =
      ∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal -
        ∑ x ∈ T \ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal := by
    have hsplit := Finset.sum_sdiff (regularFiberKeep_subset T (modelTwoTypeKey Pmat) M)
      (f := fun x ↦ (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal)
    linarith
  have hsw_err : bscCosetDecodingError Pmat.checkedBy p < (2 : ℝ) ^ (-(n : ℝ) * η_sw) := by
    obtain ⟨_, hsec⟩ := cosetLeader_section_mk Pmat e he
    have hbound := hdec _ hsec
    have hcoset := bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy p _ hsec
    simp_rw [bscNoiseProb_def, Fintype.card_fin] at hcoset
    rwa [← hcoset]
  have hdis_le : Pjoint.toMeasure.real {ω | K₁ ω ≠ K₂ ω} ≤ (2 : ℝ) ^ (-(n : ℝ) * η') := by
    have h1 := modelTwoKey_error_le hp0.le hp_le1 hq0.le hq1.le hM T Pmat e he
    change Pjoint.toMeasure.real {ω | K₁ ω ≠ K₂ ω} ≤
      bscCosetDecodingError Pmat.checkedBy p +
        (1 - ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) at h1
    have hr_sw : (2 : ℝ) ^ (-(n : ℝ) * η_sw) ≤ (2 : ℝ) ^ (-(n : ℝ) * r₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left (min_le_left _ _) (by linarith))
    have hr_c1 : (2 : ℝ) ^ (-(n : ℝ) * c₁) ≤ (2 : ℝ) ^ (-(n : ℝ) * r₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
    have hr_gap : (2 : ℝ) ^ (-(n : ℝ) * ((ε' - ξ - ε) / 2)) ≤ (2 : ℝ) ^ (-(n : ℝ) * r₀) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
    have hsum3 : bscCosetDecodingError Pmat.checkedBy p +
          (1 - ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ P₁) x).toReal) ≤
        (3 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * r₀) := by linarith
    have hr0_split : (2 : ℝ) ^ (-(n : ℝ) * r₀) =
        (2 : ℝ) ^ (-(n : ℝ) * η') * (2 : ℝ) ^ (-(n : ℝ) * η') := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp [η']; ring
    have h3_le : (3 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * r₀) ≤ (2 : ℝ) ^ (-(n : ℝ) * η') := by
      rw [hr0_split, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h3_lt.le
        (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq (one_mul _)
    exact h1.trans (hsum3.trans h3_le)
  have hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤ Pjoint.toMeasure.real {ω | K₁ ω = K₂ ω} := by
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    rw [show {ω | K₁ ω = K₂ ω} = ({ω | K₁ ω ≠ K₂ ω})ᶜ by ext _; simp,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  have hent := bitEntropyRV_modelTwoKey1 hp0.le hp_le1 hq0.le hq1.le hM T Pmat
  have hent_M := hent
  dsimp only [T, M, Pjoint] at hent_M
  have hmi := bitMutualInfoRV_modelTwoKey1_syndrome hp0.le hp_le1 hq0.le hq1.le hM T Pmat
  have hrate := floor_two_rpow_rate_bounds hn1 (show 0 ≤ cap - ε' by linarith)
  exact ⟨hn1, m, Pmat, e, hm_lt, hrank, hm_rate', he, hM, hagree, hmi, hent,
    by rw [hent_M]; exact hrate.1, by rw [hent_M]; exact hrate.2⟩

/-- Convenience parameter-existence form of repaired Theorem 2: for any rate gap `δ > 0`,
explicit parameters `0 < ξ`, `0 < ε`, `ξ + ε < ε' < δ` exist fulfilling `theorem_2_repaired`
with rate inside `(cap - δ, cap)`. -/
theorem theorem_2_of_pos {p q δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    let cap := bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p
    let P₀ := modelTwoSourcePMF p q hp0.le
      (hp1.le.trans (div_le_self zero_le_one one_le_two)) hq0.le hq1.le
    let P₁ := P₀.map (fun x : Fin 2 → ZMod 2 ↦ x 0)
    ∃ (ξ ε ε' : ℝ) (_ : 0 < ξ) (_ : 0 < ε) (_ : ξ + ε < ε') (_ : ε' < cap) (_ : ε' < δ),
      ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ n ∧
        ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
          (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
          m < n ∧ Pmat.rank = m ∧ (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) ∧
          (∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)) ∧
          let T := weakTypicalSet P₁ n ξ
          let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (cap - ε')))
          ∃ hM : 1 ≤ M,
            let Pjoint := modelTwoJointPMF p q hp0.le
              (hp1.le.trans (div_le_self zero_le_one one_le_two)) hq0.le hq1.le n M hM
            1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤
              Pjoint.toMeasure.real {ω | modelTwoKey1 T Pmat M ω = modelTwoKey2 T Pmat e M ω} ∧
            bitMutualInfoRV (modelTwoKey1 T Pmat M) (fun ω ↦ Pmat *ᵥ termObs 0 ω.1)
              Pjoint.toMeasure = 0 ∧
            bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure =
              Real.logb 2 (Fintype.card (Fin M)) ∧
            cap - δ < bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure / (n : ℝ) ∧
            bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure / (n : ℝ) < cap := by
  intro cap P₀ P₁
  have hcap : 0 < cap := (modelTwoCapacity_pos hp0 hp1 hq0 hq1).1
  let ε' : ℝ := min (δ / 2) (cap / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hδ) (half_pos hcap)
  have hε'_lt_δ2 : ε' ≤ δ / 2 := min_le_left _ _
  have hε'_lt_cap : ε' < cap := (min_le_right _ _).trans_lt (half_lt_self hcap)
  let ξ : ℝ := ε' / 3; let ε : ℝ := ε' / 3
  have hξ_pos : 0 < ξ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hξe : ξ + ε < ε' := by dsimp [ξ, ε]; linarith
  obtain ⟨η', hη'_pos, N₀, hN₀⟩ :=
    theorem_2_repaired hp0 hp1 hq0 hq1 hξ_pos hε_pos hξe hε'_lt_cap
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, 2 / δ < (N₁ : ℝ) := exists_nat_gt (2 / δ)
  refine ⟨ξ, ε, ε', hξ_pos, hε_pos, hξe, hε'_lt_cap, by linarith, η', hη'_pos, max N₀ N₁,
    fun n hn ↦ ?_⟩
  obtain ⟨hn1, m, Pmat, e, hm_lt, hrank, hm_rate, he, hM, hagree, hmi, hent, hlo, hhi⟩ :=
    hN₀ n (le_trans (le_max_left _ _) hn)
  have hn1_real : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have h1n_lt : 1 / (n : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn1) zero_lt_two, one_mul]
    have : 2 < δ * (N₁ : ℝ) := (div_lt_iff₀' hδ).mp hN₁
    nlinarith
  exact ⟨hn1, m, Pmat, e, hm_lt, hrank, hm_rate, he, hM, hagree, hmi, hent,
    by linarith, by linarith⟩

private lemma iIndepFun_option_fin2_prod {n M : ℕ}
    (Q₀ : PMF (Fin n → Fin 2 → ZMod 2)) (Q₁ : PMF (Fin M)) :
    let Ω := (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M
    let P := (Q₀.prod (Q₁.prod Q₁)).toMeasure
    @iIndepFun Ω (Option (Fin 2)) _
      (Option.rec (Fin n → Fin 2 → ZMod 2) (fun _ : Fin 2 ↦ Fin M))
      (Option.rec inferInstance (fun _ : Fin 2 ↦ inferInstance))
      (@Option.rec (Fin 2)
        (fun k ↦ Ω → Option.rec (Fin n → Fin 2 → ZMod 2) (fun _ ↦ Fin M) k)
        Prod.fst (fun i ω ↦ if i = 0 then ω.2.1 else ω.2.2)) P := by
  intro Ω P
  let g : ∀ k : Option (Fin 2), Ω → Option.rec (Fin n → Fin 2 → ZMod 2) (fun _ ↦ Fin M) k :=
    @Option.rec (Fin 2)
      (fun k ↦ Ω → Option.rec (Fin n → Fin 2 → ZMod 2) (fun _ ↦ Fin M) k)
      Prod.fst (fun i ω ↦ if i = 0 then ω.2.1 else ω.2.2)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let s₀ : Set (Fin n → Fin 2 → ZMod 2) := sets none
  let s₁ : Set (Fin M) := sets (some 0)
  let s₂ : Set (Fin M) := sets (some 1)
  let A₀ : Set (Fin n → Fin 2 → ZMod 2) := if none ∈ S then s₀ else Set.univ
  let A₁ : Set (Fin M) := if some 0 ∈ S then s₁ else Set.univ
  let A₂ : Set (Fin M) := if some 1 ∈ S then s₂ else Set.univ
  have hinter : (⋂ k ∈ S, g k ⁻¹' sets k) = A₀ ×ˢ (A₁ ×ˢ A₂) := by
    ext ⟨ω₀, ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_preimage, A₀, A₁, A₂]
    refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ k hk ↦ ?_⟩
    · by_cases hnone : none ∈ S
      · simpa [hnone] using h none hnone
      · simp [hnone]
    · by_cases hs0 : some 0 ∈ S
      · simpa [g, hs0] using h (some 0) hs0
      · simp [hs0]
    · by_cases hs1 : some 1 ∈ S
      · simpa [g, hs1, show (1 : Fin 2) ≠ 0 by decide] using h (some 1) hs1
      · simp [hs1]
    · rcases k with _ | i
      · simp only [hk, ↓reduceIte] at h0; simpa [g] using h0
      · fin_cases i
        · have hk' : some (0 : Fin 2) ∈ S := hk
          simp only [hk', ↓reduceIte] at h1; simpa [g] using h1
        · have hk' : some (1 : Fin 2) ∈ S := hk
          simp only [hk', ↓reduceIte] at h2; simpa [g] using h2
  have hQ0_univ : Q₀.toMeasure Set.univ = 1 := measure_univ
  have hQ1_univ : Q₁.toMeasure Set.univ = 1 := measure_univ
  have hpre_none : P (g none ⁻¹' sets none) = Q₀.toMeasure s₀ := by
    rw [show g none ⁻¹' sets none = s₀ ×ˢ (Set.univ ×ˢ Set.univ) by
        ext ⟨_, _, _⟩
        exact ⟨fun ha ↦ ⟨ha, trivial, trivial⟩, fun ⟨ha, _⟩ ↦ ha⟩,
      pmf_prod_toMeasure_prod, pmf_prod_toMeasure_prod, hQ1_univ, mul_one, mul_one]
  have hpre_s0 : P (g (some 0) ⁻¹' sets (some 0)) = Q₁.toMeasure s₁ := by
    rw [show g (some 0) ⁻¹' sets (some 0) = Set.univ ×ˢ (s₁ ×ˢ Set.univ) by
        ext ⟨_, _, _⟩
        exact ⟨fun hb ↦ ⟨trivial, by simpa [g] using hb, trivial⟩,
          fun ⟨_, hb, _⟩ ↦ by simpa [g] using hb⟩,
      pmf_prod_toMeasure_prod, pmf_prod_toMeasure_prod, hQ0_univ, hQ1_univ, one_mul, mul_one]
  have hpre_s1 : P (g (some 1) ⁻¹' sets (some 1)) = Q₁.toMeasure s₂ := by
    rw [show g (some 1) ⁻¹' sets (some 1) = Set.univ ×ˢ (Set.univ ×ˢ s₂) by
        ext ⟨_, _, _⟩
        exact ⟨fun hc ↦ ⟨trivial, trivial, by simpa [g] using hc⟩,
          fun ⟨_, _, hc⟩ ↦ by simpa [g] using hc⟩,
      pmf_prod_toMeasure_prod, pmf_prod_toMeasure_prod, hQ0_univ, hQ1_univ, one_mul, one_mul]
  have huniv : (Finset.univ : Finset (Option (Fin 2))) = {none, some 0, some 1} := by decide
  have hprod_S : (∏ k ∈ S, P (g k ⁻¹' sets k)) =
      (if none ∈ S then Q₀.toMeasure s₀ else 1) *
        ((if some 0 ∈ S then Q₁.toMeasure s₁ else 1) *
          (if some 1 ∈ S then Q₁.toMeasure s₂ else 1)) := by
    rw [show (∏ k ∈ S, P (g k ⁻¹' sets k)) =
        ∏ k ∈ (Finset.univ : Finset (Option (Fin 2))),
          (if k ∈ S then P (g k ⁻¹' sets k) else 1) from
        by rw [Finset.prod_ite_mem, Finset.univ_inter],
      huniv, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      hpre_none, hpre_s0, hpre_s1]
  rw [hinter, pmf_prod_toMeasure_prod, pmf_prod_toMeasure_prod, hprod_S]
  have hA0 : Q₀.toMeasure A₀ = if none ∈ S then Q₀.toMeasure s₀ else 1 := by
    by_cases hnone : none ∈ S <;> simp [A₀, hnone, hQ0_univ]
  have hA1 : Q₁.toMeasure A₁ = if some 0 ∈ S then Q₁.toMeasure s₁ else 1 := by
    by_cases hs0 : some 0 ∈ S <;> simp [A₁, hs0, hQ1_univ]
  have hA2 : Q₁.toMeasure A₂ = if some 1 ∈ S then Q₁.toMeasure s₂ else 1 := by
    by_cases hs1 : some 1 ∈ S <;> simp [A₂, hs1, hQ1_univ]
  rw [hA0, hA1, hA2]

private lemma isRealizableEpsSK_modelTwo {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n M : ℕ} (hn1 : 1 ≤ n) (hM : 1 ≤ M)
    (T : Finset (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) {η' : ℝ}
    (hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤
      (modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM).toMeasure.real
        {ω | modelTwoKey1 T Pmat M ω = modelTwoKey2 T Pmat e M ω}) :
    let P₀ := modelTwoSourcePMF p q hp0 hp1 hq0 hq1
    let Pjoint := modelTwoJointPMF p q hp0 hp1 hq0 hq1 n M hM
    IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η')) Pjoint.toMeasure
      (modelTwoKey1 T Pmat M) := by
  intro P₀ Pjoint
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let X : Fin 2 → (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M → Fin n → ZMod 2 :=
    fun i ω ↦ termObs i ω.1
  let U : Fin 2 → (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M → Fin M :=
    fun i ω ↦ if i = 0 then ω.2.1 else ω.2.2
  let F_tr : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M →
      ∀ (_ : Fin 1) (_ : Fin 2), Fin m → ZMod 2 :=
    fun ω _ i ↦ if i = 0 then Pmat *ᵥ termObs 0 ω.1 else 0
  let dec : ∀ i : Fin 2, (Fin n → ZMod 2) × Fin M ×
      (∀ _ : Fin 1, Fin 2 → Fin m → ZMod 2) → Fin M := fun i arg ↦
    if i = 0 then (regularFiberAssign T (modelTwoTypeKey Pmat) M arg.1).getD arg.2.1
    else (regularFiberAssign T (modelTwoTypeKey Pmat) M
      (swEstimate e Pmat arg.1 (arg.2.2 0 0))).getD arg.2.1
  rw [isRealizableEpsSK_def]
  refine ⟨inferInstance, hn1, X, fun _ ↦ Fin M, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, U, 1, fun _ _ ↦ Fin m → ZMod 2,
    fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
    F_tr, dec, Measurable.of_discrete, fun _ ↦ Measurable.of_discrete, Measurable.of_discrete,
    ?_, ?_, ?_, Measurable.of_discrete, ?_⟩
  · have hfst : (fun (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) t i ↦ X i ω t) =
        Prod.fst := by ext ω t i; exact termObs_apply i ω.1 t
    rw [hfst, PMF.toMeasure_map _ _ Measurable.of_discrete]
    dsimp only [Pjoint]; rw [modelTwoJointPMF_def, pmf_prod_map_fst]
  · rw [show (fun (ω : (Fin n → Fin 2 → ZMod 2) × Fin M × Fin M) t i ↦ X i ω t) =
        Prod.fst from by ext ω t i; exact termObs_apply i ω.1 t]
    dsimp only [Pjoint, U]; rw [modelTwoJointPMF_def]
    exact iIndepFun_option_fin2_prod (iidSourceLaw P₀ n) (PMF.uniformFintype (Fin M))
  · rw [isInteractiveTranscript_iff]
    exact ⟨fun _ i arg ↦ if i = 0 then Pmat *ᵥ arg.1 else 0,
      fun _ _ i ↦ by fin_cases i <;> rfl⟩
  · have hIF : modelTwoKey1 T Pmat M ⟂ᵢ[Pjoint.toMeasure] F_tr := by
      change (id ∘ modelTwoKey1 T Pmat M) ⟂ᵢ[Pjoint.toMeasure]
        ((fun (s : Fin m → ZMod 2) (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then s else 0) ∘
          fun ω ↦ Pmat *ᵥ termObs 0 ω.1)
      exact (indepFun_modelTwoKey1_syndrome hp0 hp1 hq0 hq1 hM T Pmat).comp
        Measurable.of_discrete Measurable.of_discrete
    have hmi : bitMutualInfoRV (modelTwoKey1 T Pmat M) F_tr Pjoint.toMeasure = 0 :=
      (bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).mpr hIF
    have hent : bitEntropyRV (modelTwoKey1 T Pmat M) Pjoint.toMeasure =
        Real.logb 2 (Fintype.card (Fin M)) :=
      bitEntropyRV_modelTwoKey1 hp0 hp1 hq0 hq1 hM T Pmat
    rw [isEpsSecretKey_iff]
    refine ⟨inferInstance, hn1, Measurable.of_discrete, Measurable.of_discrete,
      fun _ ↦ Measurable.of_discrete, hagree.trans (measureReal_mono fun ω hω i ↦ ?_), ?_, ?_⟩
    · fin_cases i
      · simp [dec, X, U, modelTwoKey1_apply]
      · dsimp only at hω ⊢
        rw [hω]
        simp [dec, X, U, F_tr, modelTwoKey2_apply]
    · rw [hmi, mul_zero]; positivity
    · rw [hent]; exact sub_le_self _ (by positivity)

/-- Rate `0` is strongly achievable for `modelTwoSourcePMF p q`. -/
theorem isStronglyAchievableSKRate_modelTwo_zero {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStronglyAchievableSKRate (modelTwoSourcePMF p q hp0 hp1 hq0 hq1) 0 :=
  isStronglyAchievableSKRate_zero (modelTwoSourcePMF p q hp0 hp1 hq0 hq1)

/-- **Strong SK achievability witness for Model 2** (`0 < p < 1/2`, `0 < q < 1`,
`0 ≤ R < h(p + q - 2pq) - h(p)`). -/
theorem stronglyAchievableSKRate_witness_modelTwo {p q R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hR0 : 0 ≤ R)
    (hR : R < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    let P₀ : PMF (Fin 2 → ZMod 2) := modelTwoSourcePMF p q hp0.le (by linarith) hq0.le hq1.le
    0 ≤ R ∧
      ∃ (ε : ℕ → ℝ) (η : ℝ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
        (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
        (κ : ℕ → Type) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
        (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
        (KS : ∀ n, Ω n → κ n), 0 < η ∧
        (∀ᶠ n in atTop, @IsRealizableEpsSK 2 (fun _ ↦ ZMod 2) _ P₀ n (ε n) (Ω n) (κ n)
          (mΩ n) (P n) _ (mκ n) (KS n)) ∧
        (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧ Tendsto ε atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
          atTop (nhds R) := by
  intro P₀
  by_cases hR_eq : R = 0
  · subst hR_eq
    simpa [isStronglyAchievableSKRate_def] using
      isStronglyAchievableSKRate_modelTwo_zero hp0.le (by linarith) hq0.le hq1.le
  · have hR_pos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR_eq)
    let cap := bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p
    let ε' : ℝ := cap - R
    have hε'_pos : 0 < ε' := sub_pos.mpr hR
    have hε'_lt : ε' < cap := by dsimp [ε']; linarith
    let ξ : ℝ := ε' / 3; let ε_sw : ℝ := ε' / 3
    have hξ_pos : 0 < ξ := by positivity
    have hε_sw_pos : 0 < ε_sw := by positivity
    have hξe : ξ + ε_sw < ε' := by dsimp [ξ, ε_sw]; linarith
    obtain ⟨η', hη'_pos, N₀, hN₀⟩ :=
      theorem_2_repaired hp0 hp1 hq0 hq1 hξ_pos hε_sw_pos hξe hε'_lt
    let P₁ := P₀.map (fun x : Fin 2 → ZMod 2 ↦ x 0)
    let M : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (cap - ε')))
    have hcap_eq : cap - ε' = R := by dsimp [ε']; ring
    have hM : ∀ n, 1 ≤ M n := fun n ↦ Nat.le_floor ((Nat.cast_one (R := ℝ)).symm ▸
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith)))
    have hM_ne : ∀ n, Nonempty (Fin (M n)) := fun n ↦ ⟨⟨0, hM n⟩⟩
    let Ω : ℕ → Type := fun n ↦ (Fin n → Fin 2 → ZMod 2) × Fin (M n) × Fin (M n)
    let Pjoint : ∀ n, PMF (Ω n) := fun n ↦
      modelTwoJointPMF p q hp0.le (by linarith) hq0.le hq1.le n (M n) (hM n)
    let P : ∀ n, Measure (Ω n) := fun n ↦ (Pjoint n).toMeasure
    have hex : ∀ n, N₀ ≤ n → ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
        (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤
          (P n).real {ω | modelTwoKey1 (weakTypicalSet P₁ n ξ) Pmat (M n) ω =
            modelTwoKey2 (weakTypicalSet P₁ n ξ) Pmat e (M n) ω} := by
      intro n hn
      obtain ⟨_, m, Pmat, e, _, _, _, _, _, hagree, _⟩ := hN₀ n hn
      exact ⟨m, Pmat, e, hagree⟩
    let KS : ∀ n, Ω n → Fin (M n) := fun n ↦
      if h : N₀ ≤ n then
        modelTwoKey1 (weakTypicalSet P₁ n ξ)
          (Classical.choose (Classical.choose_spec (hex n h))) (M n)
      else fun ω ↦ ω.2.1
    have hev_real : ∀ᶠ n in atTop,
        IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η')) (P n) (KS n) ∧
        bitEntropyRV (KS n) (P n) = Real.logb 2 (Fintype.card (Fin (M n))) :=
      (eventually_ge_atTop (max N₀ 1)).mono fun n hn ↦ by
        have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        let spec1 := Classical.choose_spec (hex n hnN)
        let Pmat := Classical.choose spec1
        let spec2 := Classical.choose_spec spec1
        let e := Classical.choose spec2
        have hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η') ≤ (P n).real
            {ω | modelTwoKey1 (weakTypicalSet P₁ n ξ) Pmat (M n) ω =
              modelTwoKey2 (weakTypicalSet P₁ n ξ) Pmat e (M n) ω} :=
          Classical.choose_spec spec2
        have hKS : KS n = modelTwoKey1 (weakTypicalSet P₁ n ξ) Pmat (M n) := by
          dsimp only [KS]; split_ifs; rfl
        rw [hKS]
        exact ⟨isRealizableEpsSK_modelTwo hp0.le (by linarith) hq0.le hq1.le hn1 (hM n)
            (weakTypicalSet P₁ n ξ) Pmat e hagree,
          bitEntropyRV_modelTwoKey1 hp0.le (by linarith) hq0.le hq1.le (hM n)
            (weakTypicalSet P₁ n ξ) Pmat⟩
    have hinv : Tendsto (fun n : ℕ ↦ R - (1 : ℝ) / (n : ℝ)) atTop (nhds R) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ⟨hR0, fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * η'), η', Ω, fun _ ↦ inferInstance, P,
      fun _ ↦ inferInstance, fun n ↦ Fin (M n), fun _ ↦ inferInstance, hM_ne,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, KS, hη'_pos, hev_real.mono fun _ h ↦ h.1,
      Filter.Eventually.of_forall fun _ ↦ le_rfl,
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith) :
          (2 : ℝ) ^ (-η') < 1)).congr fun n ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η')), ← Real.rpow_mul (by norm_num)]; ring_nf, ?_⟩
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun n hn ↦ (floor_two_rpow_rate_bounds hn hR0).1.le)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (floor_two_rpow_rate_bounds hn hR0).2)).congr'
      (hev_real.mono fun n h ↦ by simp [h.2, M, hcap_eq])

/-- Every rate `0 ≤ R < h(p + q - 2pq) - h(p)` is strongly achievable for Model 2
(`0 < p < 1 / 2`, `0 < q < 1`). -/
theorem isStronglyAchievableSKRate_modelTwo {p q R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hR0 : 0 ≤ R)
    (hR : R < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    IsStronglyAchievableSKRate (modelTwoSourcePMF p q hp0.le (by linarith) hq0.le hq1.le) R := by
  rw [isStronglyAchievableSKRate_def]
  exact stronglyAchievableSKRate_witness_modelTwo hp0 hp1 hq0 hq1 hR0 hR

/-! ### 4. Integrality check for the unfloored rate equality in Theorem 2 -/

/-- **Integrality check for the unfloored rate equality in Theorem 2**: for all `0 < p < 1 / 2`,
`0 < q < 1`, and `0 ≤ ε' < h(p + q - 2pq) - h(p)`, no threshold `N₀` and family of finite
keys `(κ n, K₁ n)` can simultaneously satisfy `H₂(K₁ n) = log₂ |κ n|` and
`(1 / n) * H₂(K₁ n) = h(p + q - 2pq) - h(p) - ε'` for all `n ≥ N₀`. -/
theorem theorem_2_literal_eq_disproof {p q ε' : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hε'0 : 0 ≤ ε')
    (hε'1 : ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p) :
    ¬ ∃ (N₀ : ℕ) (κ : ℕ → Type*) (_ : ∀ n, Fintype (κ n))
        (Ω : ℕ → Type*) (mΩ : ∀ n, MeasurableSpace (Ω n))
        (P : ∀ n, @Measure (Ω n) (mΩ n)) (mκ : ∀ n, MeasurableSpace (κ n))
        (K₁ : ∀ n, Ω n → κ n),
        ∀ n ≥ N₀,
          @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (K₁ n) (P n) =
            Real.logb 2 (Fintype.card (κ n)) ∧
          (1 / (n : ℝ)) * @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (K₁ n) (P n) =
            bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p - ε' := by
  rintro ⟨N₀, κ, _, Ω, mΩ, P, mκ, K₁, hK⟩
  let α : ℝ := bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p - ε'
  have hcap_lt1 : bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p < 1 :=
    (modelTwoCapacity_pos hp0 hp1 hq0 hq1).2
  have hα_pos : 0 < α := sub_pos.mpr hε'1
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  let n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hstep : ∀ k : ℕ, N₀ ≤ k → 1 ≤ k →
      (Fintype.card (κ k) : ℝ) = (2 : ℝ) ^ ((k : ℝ) * α) := fun k hk0 hk1 ↦ by
    obtain ⟨hk_ent, hk_rate⟩ := hK k hk0
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hlog : Real.logb 2 (Fintype.card (κ k) : ℝ) = (k : ℝ) * α := by
      rw [← hk_ent]
      calc @bitEntropyRV (Ω k) (κ k) (mΩ k) _ (mκ k) (K₁ k) (P k)
          = (k : ℝ) * ((1 / (k : ℝ)) *
              @bitEntropyRV (Ω k) (κ k) (mΩ k) _ (mκ k) (K₁ k) (P k)) := by
            field_simp [hk_pos.ne']
        _ = (k : ℝ) * α := by rw [hk_rate]
    have hcard_pos : 0 < (Fintype.card (κ k) : ℝ) := by
      by_contra hle
      have h0 : (Fintype.card (κ k) : ℝ) = 0 := by
        have : (0 : ℝ) ≤ Fintype.card (κ k) := Nat.cast_nonneg _
        linarith
      rw [h0, Real.logb_zero] at hlog
      nlinarith
    calc (Fintype.card (κ k) : ℝ)
        = (2 : ℝ) ^ Real.logb 2 (Fintype.card (κ k) : ℝ) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hcard_pos).symm
      _ = (2 : ℝ) ^ ((k : ℝ) * α) := by rw [hlog]
  have han : (Fintype.card (κ n) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * α) :=
    hstep n (le_max_left _ _) hn1
  have han1 : (Fintype.card (κ (n + 1)) : ℝ) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * α) :=
    hstep (n + 1) (le_trans (le_max_left _ _) (Nat.le_succ n)) (by omega)
  have han_pos : (0 : ℝ) < Fintype.card (κ n) := by
    rw [han]; exact Real.rpow_pos_of_pos zero_lt_two _
  let r : ℚ := (Fintype.card (κ (n + 1)) : ℚ) / (Fintype.card (κ n) : ℚ)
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
  have hr_pow : (r : ℝ) ^ n = (Fintype.card (κ n) : ℝ) := by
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
  have huv_pow : u ^ n = Fintype.card (κ n) * v ^ n := by
    have hr_pow' : ((u : ℝ) / (v : ℝ)) ^ n = (Fintype.card (κ n) : ℝ) := by rwa [← hr_eq_uv]
    rw [div_pow] at hr_pow'
    have hreal : (u : ℝ) ^ n = (Fintype.card (κ n) : ℝ) * (v : ℝ) ^ n :=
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

/-- Non-vacuity witness for the hypotheses of Model 2 Theorem 2 and eq. `(19)` integrality check. -/
theorem theorem_2_nonvacuous :
    ∃ (p q ξ ε ε' : ℝ),
      0 < p ∧ p < 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < ξ ∧ 0 < ε ∧ ξ + ε < ε' ∧
      ε' < bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p ∧ 0 ≤ ε' := by
  let I : ℝ := bitBinaryEntropy ((1 / 4 : ℝ) + (1 / 2 : ℝ) - 2 * (1 / 4 : ℝ) * (1 / 2 : ℝ)) -
    bitBinaryEntropy (1 / 4 : ℝ)
  have hpos : 0 < I := (modelTwoCapacity_pos (p := 1 / 4) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨1 / 4, 1 / 2, I / 6, I / 6, I / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by linarith, ?_, by linarith⟩
  dsimp only [I] at hpos ⊢; linarith

end Papers.arxiv_1008_2122

end
