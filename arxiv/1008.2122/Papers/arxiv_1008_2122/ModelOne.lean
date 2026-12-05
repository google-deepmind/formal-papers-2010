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

public import Papers.arxiv_1008_2122.Defs
public import PaperLib.InformationTheory.Coding.RandomLinearBSC
public import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
public import PaperLib.InformationTheory.Coding.BinaryMacWilliams
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Model 1: Slepian–Wolf / Standard-Array SK Construction, Theorem 1, and Systematic LDPC

Model 1 (`paper-final.tex:504-614`, `947-982`, `1274-1305`): `modelOnePMF` (`p ∈ [0, 1]`),
virtual BSC `X₁ = X₂ + V`, standard-array SK construction (`standardArray`, `swEstimate`),
`theorem_1` (eqs. `(11)`–`(14)`), Remark, strong SK achievability, and Section V.A systematic
LDPC codes.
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
private lemma half_eq_ofReal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
private lemma logb_card_fin_pow (k : ℕ) : Real.logb 2 (Fintype.card (Fin (2 ^ k))) = k := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (e.symm_apply_eq.mpr h).symm ha, ite_eq_left_iff.mpr fun h ↦
    absurd (e.apply_symm_apply b).symm h]
private lemma map_equiv_uniformFintype {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] (e : α ≃ β) : (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [pmf_map_equiv_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_congr e]
private lemma uniformFintype_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] :
    PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨_, _⟩
  simp only [PMF.uniformFintype_apply, PMF.prod_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
private lemma pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, tsum_prod', tsum_eq_single a fun _ hx ↦ by
    rw [tsum_congr fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, tsum_zero],
    tsum_congr fun _ ↦ ite_eq_left_iff.mpr fun _ ↦ absurd rfl ‹_›]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  rw [show (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β from rfl, ← PMF.map_comp,
    show (p.prod q).map (Equiv.prodComm α β) = q.prod p by
      ext ⟨_, _⟩; rw [pmf_map_equiv_apply]; simp [PMF.prod_apply, mul_comm], pmf_prod_map_fst]

/-! ### 1. Model 1 single-letter distribution, virtual BSC, and capacity -/
private lemma zmod2_pair_row_sum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₁ : ZMod 2) : ∑ x₂,
    ENNReal.ofReal (if x₁ = x₂ then (1 / 2 : ℝ) * (1 - p) else (1 / 2 : ℝ) * p) =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [zmod2_sum_univ]; rcases (by fin_cases x₁ <;> [left; right] <;> rfl : x₁ = 0 ∨ x₁ = 1)
    with rfl | rfl <;> simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide] <;> rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    <;> [ring_nf; ring_nf] <;> exact half_eq_ofReal.symm
/-- Single-letter joint PMF of Model 1 on `ZMod 2 × ZMod 2` for `p ∈ [0, 1]`. -/
def modelOnePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2 × ZMod 2) := PMF.ofFintype
  (fun x : ZMod 2 × ZMod 2 ↦ ENNReal.ofReal (if x.1 = x.2 then (1 / 2 : ℝ) * (1 - p) else
    (1 / 2 : ℝ) * p)) <| by
    rw [Fintype.sum_prod_type]; dsimp only; simp_rw [zmod2_pair_row_sum p hp0 hp1, zmod2_sum_univ,
      ← two_mul]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
/-- Definitional unfolding of `modelOnePMF`. -/
lemma modelOnePMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2 × ZMod 2) :
    modelOnePMF p hp0 hp1 x = ENNReal.ofReal (if x.1 = x.2 then (1 / 2 : ℝ) * (1 - p)
      else (1 / 2 : ℝ) * p) := by rw [modelOnePMF, PMF.ofFintype_apply]
/-- Pointwise evaluation of `modelOnePMF`. -/
@[simp] theorem modelOnePMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2 × ZMod 2) :
    modelOnePMF p hp0 hp1 x = ENNReal.ofReal (if x.1 = x.2 then (1 / 2 : ℝ) * (1 - p)
      else (1 / 2 : ℝ) * p) := modelOnePMF_def p hp0 hp1 x
/-- Symmetry of `modelOnePMF` under swapping coordinates. -/
theorem modelOnePMF_map_swap (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (modelOnePMF p hp0 hp1).map Prod.swap = modelOnePMF p hp0 hp1 := by
  ext ⟨x₁, x₂⟩; change ((modelOnePMF p hp0 hp1).map (Equiv.prodComm _ _)) (x₁, x₂) = _
  rw [pmf_map_equiv_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    modelOnePMF_apply, modelOnePMF_apply]; dsimp only; by_cases h : x₁ = x₂ <;> simp [h, eq_comm]
/-- The first marginal of `modelOnePMF` is uniform on `ZMod 2`. -/
theorem modelOnePMF_marginal_fst (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (modelOnePMF p hp0 hp1).map Prod.fst = PMF.uniformFintype (ZMod 2) := by
  ext x₁; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rcases (by fin_cases x₁ <;> [left; right] <;> rfl : x₁ = 0 ∨ x₁ = 1) with rfl | rfl <;>
    rw [zmod2_sum_univ] <;> simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by
      decide, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, modelOnePMF_apply] <;>
    rw [zmod2_pair_row_sum p hp0 hp1, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat]
/-- The second marginal of `modelOnePMF` is uniform on `ZMod 2`. -/
theorem modelOnePMF_marginal_snd (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (modelOnePMF p hp0 hp1).map Prod.snd = PMF.uniformFintype (ZMod 2) := by
  rw [← modelOnePMF_map_swap p hp0 hp1, PMF.map_comp]; exact modelOnePMF_marginal_fst p hp0 hp1
/-- Bernoulli($p$) noise PMF on `ZMod 2` with `Pr{V = 1} = p`. -/
def modelOneNoisePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) := PMF.ofFintype
  (fun v : ZMod 2 ↦ ENNReal.ofReal (if v = 0 then 1 - p else p)) <| by
    rw [zmod2_sum_univ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦
      absurd h (by decide : (1 : ZMod 2) ≠ 0), ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
      sub_add_cancel, ENNReal.ofReal_one]
/-- Definitional unfolding of `modelOneNoisePMF`. -/
lemma modelOneNoisePMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ZMod 2) :
    modelOneNoisePMF p hp0 hp1 v = ENNReal.ofReal (if v = 0 then 1 - p else p) := by
  rw [modelOneNoisePMF, PMF.ofFintype_apply]
/-- Pointwise evaluation of `modelOneNoisePMF`. -/
@[simp] theorem modelOneNoisePMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ZMod 2) :
    modelOneNoisePMF p hp0 hp1 v = ENNReal.ofReal (if v = 0 then 1 - p else p) :=
  modelOneNoisePMF_def p hp0 hp1 v
/-- Virtual BSC($p$): `(x₂, v) ↦ (x₂ + v, x₂)` pushes `Unif × Bern(p)` to `modelOnePMF p`. -/
theorem modelOnePMF_eq_map_add (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((PMF.uniformFintype (ZMod 2)).prod (modelOneNoisePMF p hp0 hp1)).map
        (fun xv : ZMod 2 × ZMod 2 ↦ (xv.1 + xv.2, xv.1)) = modelOnePMF p hp0 hp1 := by
  let φ : ZMod 2 × ZMod 2 ≃ ZMod 2 × ZMod 2 := ⟨fun xv ↦ (xv.1 + xv.2, xv.1),
    fun y ↦ (y.2, y.1 - y.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by ext <;> [ring; rfl]⟩
  ext ⟨x₁, x₂⟩; change (((PMF.uniformFintype (ZMod 2)).prod _).map φ) _ = _
  rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.uniformFintype_apply, modelOneNoisePMF_apply,
    modelOnePMF_apply, ZMod.card, Nat.cast_ofNat, half_eq_ofReal, ← ENNReal.ofReal_mul (by
    norm_num)]; congr 2; by_cases h12 : x₁ = x₂ <;> simp [h12, sub_ne_zero.mpr, φ]
/-- Joint base-2 entropy of Model 1 equals `1 + bitBinaryEntropy p`. -/
theorem pmfBitEntropy_modelOnePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfBitEntropy (modelOnePMF p hp0 hp1) = 1 + bitBinaryEntropy p := by
  have htr (x₁ x₂ : ZMod 2) : (modelOnePMF p hp0 hp1 (x₁, x₂)).toReal =
      if x₁ = x₂ then (1 / 2 : ℝ) * (1 - p) else (1 / 2 : ℝ) * p := by
    rw [modelOnePMF_apply, ENNReal.toReal_ofReal]; split_ifs <;> linarith
  rw [pmfBitEntropy_eq_div_log_two, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp only [zmod2_sum_univ, htr, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide, one_div, Real.negMulLog_mul (2⁻¹ : ℝ) (1 - p),
    Real.negMulLog_mul (2⁻¹ : ℝ) p, show Real.negMulLog (2⁻¹ : ℝ) = 2⁻¹ * Real.log 2 by
      rw [Real.negMulLog, Real.log_inv]; ring, bitBinaryEntropy_def, Real.qaryEntropyBase_def,
    Real.qaryEntropy_two, Nat.cast_ofNat, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  field_simp [(Real.log_pos one_lt_two).ne']; ring
/-- SK capacity of Model 1: $I_2(X_1 \wedge X_2) = 1 - h(p)$. -/
theorem bitMutualInfoRV_modelOnePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitMutualInfoRV Prod.fst Prod.snd (modelOnePMF p hp0 hp1).toMeasure =
      1 - bitBinaryEntropy p := by
  rw [bitMutualInfoRV_eq_add_sub_joint measurable_fst.aemeasurable measurable_snd.aemeasurable,
    bitEntropyRV_pmf_map _ measurable_fst, modelOnePMF_marginal_fst, pmfBitEntropy_uniformFintype,
    bitEntropyRV_pmf_map _ measurable_snd, modelOnePMF_marginal_snd, pmfBitEntropy_uniformFintype,
    show (fun ω : ZMod 2 × ZMod 2 ↦ (ω.1, ω.2)) = id from rfl, bitEntropyRV_toMeasure_id,
    pmfBitEntropy_modelOnePMF, ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  ring
/-- SK capacity of Model 1 in terms of `Real.qaryEntropyBase 2 p`. -/
theorem bitMutualInfoRV_modelOnePMF_eq_qary (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitMutualInfoRV Prod.fst Prod.snd (modelOnePMF p hp0 hp1).toMeasure =
      1 - Real.qaryEntropyBase 2 p := by
  rw [← bitBinaryEntropy_def, bitMutualInfoRV_modelOnePMF p hp0 hp1]
/-- Equivalence between `ZMod 2 × ZMod 2` and `Fin 2 → ZMod 2`. -/
def pairEquivFinTwo : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) := ⟨fun x ↦ ![x.1, x.2],
  fun f ↦ (f 0, f 1), fun _ ↦ by ext <;> rfl, fun _ ↦ by ext i; fin_cases i <;> rfl⟩
/-- Forward evaluation of `pairEquivFinTwo`. -/
@[simp] theorem pairEquivFinTwo_apply (x : ZMod 2 × ZMod 2) :
    pairEquivFinTwo x = ![x.1, x.2] := by rw [pairEquivFinTwo]; rfl
/-- Inverse evaluation of `pairEquivFinTwo`. -/
@[simp] theorem pairEquivFinTwo_symm_apply (f : Fin 2 → ZMod 2) :
    pairEquivFinTwo.symm f = (f 0, f 1) := by rw [pairEquivFinTwo]; rfl
/-- Model 1 single-letter source law packaged as `PMF (Fin 2 → ZMod 2)` for `iidSourceLaw`. -/
def modelOneSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2 → ZMod 2) :=
  (modelOnePMF p hp0 hp1).map pairEquivFinTwo
/-- Definitional unfolding of `modelOneSourcePMF`. -/
lemma modelOneSourcePMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : modelOneSourcePMF p hp0 hp1 =
    (modelOnePMF p hp0 hp1).map pairEquivFinTwo := by rw [modelOneSourcePMF]
/-- Pointwise evaluation of `modelOneSourcePMF`. -/
@[simp] theorem modelOneSourcePMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin 2 → ZMod 2) : modelOneSourcePMF p hp0 hp1 x = modelOnePMF p hp0 hp1 (x 0, x 1) := by
  rw [modelOneSourcePMF_def, pmf_map_equiv_apply, pairEquivFinTwo_symm_apply]
/-- Single-letter SK capacity on `modelOneSourcePMF`. -/
theorem bitMutualInfoRV_modelOneSourcePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitMutualInfoRV (fun x : Fin 2 → ZMod 2 ↦ x 0) (fun x : Fin 2 → ZMod 2 ↦ x 1)
        (modelOneSourcePMF p hp0 hp1).toMeasure = 1 - bitBinaryEntropy p := by
  rw [← bitMutualInfoRV_modelOnePMF p hp0 hp1, bitMutualInfoRV_def, bitMutualInfoRV_def,
    mutualInfoRV_def, mutualInfoRV_def, modelOneSourcePMF_def]
  simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; rw [PMF.map_comp]; congr 2
private lemma pi_modelOneSourcePMF_map_snd_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).map
      (fun ω ↦ (fun t ↦ ω t 1, fun t ↦ ω t 0 - ω t 1)) =
    (PMF.uniformFintype (ι → ZMod 2)).prod (PMF.pi fun _ : ι ↦ modelOneNoisePMF p hp0 hp1) := by
  let φ : (ι → ZMod 2) × (ι → ZMod 2) ≃ (ι → Fin 2 → ZMod 2) :=
    ⟨fun xv t ↦ ![xv.1 t + xv.2 t, xv.1 t], fun ω ↦ (fun t ↦ ω t 1, fun t ↦ ω t 0 - ω t 1),
      fun _ ↦ by ext _ <;> simp, fun _ ↦ by ext _ i; fin_cases i <;> simp⟩
  ext ⟨x₂, v⟩; change ((PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).map φ.symm) (x₂, v) = _
  rw [pmf_map_equiv_apply, Equiv.symm_symm, PMF.pi_apply, PMF.prod_apply,
    PMF.uniformFintype_apply, PMF.pi_apply, Fintype.card_fun, ZMod.card, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.inv_pow, show ∏ t : ι, modelOneSourcePMF p hp0 hp1 (φ (x₂, v) t) =
      ∏ t : ι, ((2 : ℝ≥0∞)⁻¹ * modelOneNoisePMF p hp0 hp1 (v t)) from Finset.prod_congr rfl
      fun t _ ↦ by simp only [φ, Equiv.coe_fn_mk, modelOneSourcePMF_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, modelOnePMF_apply, modelOneNoisePMF_apply, half_eq_ofReal,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 2; by_cases hv : v t = 0 <;>
        simp [hv], Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
private lemma pi_modelOneSourcePMF_map_fst {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).map
      (fun ω t ↦ ω t 0) = PMF.uniformFintype (ι → ZMod 2) := by
  let sw : (ι → Fin 2 → ZMod 2) ≃ (ι → Fin 2 → ZMod 2) := ⟨fun ω t ↦ ![ω t 1, ω t 0],
    fun ω t ↦ ![ω t 1, ω t 0], fun _ ↦ by ext _ i; fin_cases i <;> simp,
    fun _ ↦ by ext _ i; fin_cases i <;> simp⟩
  have hsw : (PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).map sw =
      PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1 := by
    ext η; rw [pmf_map_equiv_apply, PMF.pi_apply, PMF.pi_apply]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [sw, modelOneSourcePMF_apply, eq_comm]
  have h1 := congrArg (PMF.map Prod.fst) (pi_modelOneSourcePMF_map_snd_sub (ι := ι) p hp0 hp1)
  rw [PMF.map_comp, pmf_prod_map_fst] at h1; dsimp only [Function.comp_def] at h1
  rwa [show (fun ω t ↦ ω t 1) = (fun ω t ↦ ω t 0) ∘ sw by ext _ _; simp [sw],
    ← PMF.map_comp, hsw] at h1
private lemma pi_modelOneSourcePMF_map_sub_apply {ι : Type*} [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (v : ι → ZMod 2) : ((PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).map
      (fun ω t ↦ ω t 0 - ω t 1)) v = ENNReal.ofReal (bscNoiseProb ι p v) := by
  classical
  have h1 := congrArg (PMF.map Prod.snd) (pi_modelOneSourcePMF_map_snd_sub (ι := ι) p hp0 hp1)
  rw [PMF.map_comp, pmf_prod_map_snd] at h1; dsimp only [Function.comp_def] at h1
  rw [congrArg (fun q : PMF (ι → ZMod 2) ↦ q v) h1, PMF.pi_apply, bscNoiseProb_eq_prod]
  simp_rw [modelOneNoisePMF_apply]
  rw [ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by split_ifs <;> linarith]
/-- Terminal 1's block observation under `iidSourceLaw (modelOneSourcePMF p) n` is uniform. -/
theorem map_termObs_zero_iidSourceLaw_modelOne (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).map (termObs 0) =
      PMF.uniformFintype (Fin n → ZMod 2) := by
  rw [iidSourceLaw_def, termObs_def]; exact pi_modelOneSourcePMF_map_fst p hp0 hp1
/-- Terminal 2's block observation under `iidSourceLaw (modelOneSourcePMF p) n` is uniform. -/
theorem map_termObs_one_iidSourceLaw_modelOne (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).map (termObs 1) =
      PMF.uniformFintype (Fin n → ZMod 2) := by
  have h := congrArg (PMF.map Prod.fst) (pi_modelOneSourcePMF_map_snd_sub (ι := Fin n) p hp0 hp1)
  rw [iidSourceLaw_def, termObs_def]; rwa [PMF.map_comp, pmf_prod_map_fst] at h
/-- Virtual BSC($p$) block law: `(X₂, X₁ - X₂)` is distributed as `Unif × Bern(p)ⁿ`. -/
theorem iidSourceLaw_modelOne_eq_prod_noise (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).map
        (fun ω ↦ (termObs 1 ω, termObs 0 ω - termObs 1 ω)) = (PMF.uniformFintype
      (Fin n → ZMod 2)).prod (PMF.pi fun _ : Fin n ↦ modelOneNoisePMF p hp0 hp1) := by
  rw [iidSourceLaw_def, termObs_def 0, termObs_def 1]
  exact pi_modelOneSourcePMF_map_snd_sub p hp0 hp1
/-- The difference vector `V = X₁ - X₂` has exact BSC($p$) probability `bscNoiseProb`. -/
theorem map_termObs_sub_iidSourceLaw_modelOne (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (v : Fin n → ZMod 2) : ((iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).map
      (fun ω ↦ termObs 0 ω - termObs 1 ω)) v = ENNReal.ofReal (bscNoiseProb (Fin n) p v) := by
  rw [iidSourceLaw_def, termObs_def 0, termObs_def 1]
  exact pi_modelOneSourcePMF_map_sub_apply p hp0 hp1 v

/-! ### 2. Standard array, Slepian–Wolf decoder, and secret-key properties -/
/-- Every full-rank binary parity-check matrix `P` admits a coset-leader syndrome section `e`. -/
theorem exists_cosetLeader_syndrome_map {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (hP : P.rank = m) : ∃ e : (Fin m → ZMod 2) → (Fin n → ZMod 2),
      ∀ s : Fin m → ZMod 2, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s) := by
  have hrange : LinearMap.range P.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank, hP])
  have hex (s : Fin m → ZMod 2) : ∃ v, P *ᵥ v = s ∧ P.checkedBy.IsCosetLeader v := by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top : s ∈ _)
    obtain ⟨v, hmk, hcl⟩ :=
      TauCeti.LinearCode.exists_isCosetLeader_mk_eq P.checkedBy (Submodule.Quotient.mk x)
    have h := Matrix.mem_checkedBy_iff.mp ((Submodule.Quotient.eq _).mp hmk)
    rw [Matrix.mulVec_sub, sub_eq_zero] at h; exact ⟨v, h.trans hx, hcl⟩
  exact ⟨fun s ↦ Classical.choose (hex s), fun s ↦ Classical.choose_spec (hex s)⟩
/-- Existence of a codeword enumeration `P.checkedBy ≃ Fin (2 ^ (n - m))` for full-rank `P`. -/
theorem exists_codewordEnum {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (hP : P.rank = m) :
    Nonempty (P.checkedBy ≃ Fin (2 ^ (n - m))) := by
  classical
  have _ : Fintype P.checkedBy := Fintype.ofFinite P.checkedBy
  exact ⟨Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,
    TauCeti.natCard_binaryLinearCode, Matrix.finrank_checkedBy, Fintype.card_fin, hP])⟩
/-- Standard array entry $a_{s,j} = e_s + c_j$. -/
def standardArray {m n : ℕ} (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (enumC : P.checkedBy ≃ Fin (2 ^ (n - m)))
    (s : Fin m → ZMod 2) (j : Fin (2 ^ (n - m))) : Fin n → ZMod 2 :=
  e s + (enumC.symm j : Fin n → ZMod 2)
/-- Definitional unfolding of `standardArray`. -/
lemma standardArray_def {m n : ℕ} (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    standardArray e enumC = fun s j ↦ e s + (enumC.symm j : Fin n → ZMod 2) := by
  funext _ _; rw [standardArray]
/-- Pointwise evaluation of `standardArray`. -/
@[simp] theorem standardArray_apply {m n : ℕ} (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (enumC : P.checkedBy ≃ Fin (2 ^ (n - m)))
    (s : Fin m → ZMod 2) (j : Fin (2 ^ (n - m))) :
    standardArray e enumC s j = e s + (enumC.symm j : Fin n → ZMod 2) := by rw [standardArray]
/-- Standard-array bijection `(Fin m → ZMod 2) × Fin (2 ^ (n - m)) ≃ (Fin n → ZMod 2)`. -/
def standardArrayEquiv {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    (Fin m → ZMod 2) × Fin (2 ^ (n - m)) ≃ (Fin n → ZMod 2) where
  toFun p := standardArray e enumC p.1 p.2
  invFun x := (P *ᵥ x, enumC ⟨x - e (P *ᵥ x),
    Matrix.mem_checkedBy_iff.mpr (by rw [Matrix.mulVec_sub, he (P *ᵥ x), sub_self])⟩)
  left_inv p := by
    have hm : P *ᵥ standardArray e enumC p.1 p.2 = p.1 := by rw [standardArray_apply,
      Matrix.mulVec_add, he _, Matrix.mem_checkedBy_iff.mp (enumC.symm p.2).2, add_zero]
    exact Prod.ext hm (enumC.eq_symm_apply.mp
      (Subtype.ext (by dsimp only; rw [hm, standardArray_apply, add_sub_cancel_left])))
  right_inv x := by simp only [standardArray_apply, Equiv.symm_apply_apply, add_sub_cancel]
/-- Forward evaluation of `standardArrayEquiv`. -/
@[simp] theorem standardArrayEquiv_apply {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (p : (Fin m → ZMod 2) × Fin (2 ^ (n - m))) :
    standardArrayEquiv e he enumC p = standardArray e enumC p.1 p.2 := by
  rw [standardArrayEquiv]; rfl
/-- Inverse evaluation of `standardArrayEquiv`. -/
theorem standardArrayEquiv_symm_apply {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (x : Fin n → ZMod 2) :
    (standardArrayEquiv e he enumC).symm x = (P *ᵥ x, enumC ⟨x - e (P *ᵥ x),
      Matrix.mem_checkedBy_iff.mpr (by rw [Matrix.mulVec_sub, he _, sub_self])⟩) := by
  rw [standardArrayEquiv]; rfl
/-- `standardArray e enumC` is a bijection on `(Fin m → ZMod 2) × Fin (2 ^ (n - m))`. -/
theorem standardArray_bijective {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) : Function.Bijective (fun p :
      (Fin m → ZMod 2) × Fin (2 ^ (n - m)) ↦ standardArray e enumC p.1 p.2) :=
  (standardArrayEquiv e he enumC).bijective
/-- Slepian–Wolf estimate $\hat{\mathbf{x}}_2(1) = \mathbf{x}_2 + e(s_1 - P\mathbf{x}_2)$. -/
def swEstimate {σ ι : Type*} [Fintype ι] (e : (σ → ZMod 2) → (ι → ZMod 2))
    (P : Matrix σ ι (ZMod 2)) (x₂ : ι → ZMod 2) (s₁ : σ → ZMod 2) : ι → ZMod 2 :=
  x₂ + e (s₁ - P *ᵥ x₂)
/-- Definitional unfolding of `swEstimate`. -/
lemma swEstimate_def {σ ι : Type*} [Fintype ι] (e : (σ → ZMod 2) → (ι → ZMod 2))
    (P : Matrix σ ι (ZMod 2)) : swEstimate e P = fun x₂ s₁ ↦ x₂ + e (s₁ - P *ᵥ x₂) := by
  funext _ _; rw [swEstimate]
/-- Pointwise evaluation of `swEstimate`. -/
@[simp] theorem swEstimate_apply {σ ι : Type*} [Fintype ι] (e : (σ → ZMod 2) → (ι → ZMod 2))
    (P : Matrix σ ι (ZMod 2)) (x₂ : ι → ZMod 2) (s₁ : σ → ZMod 2) :
    swEstimate e P x₂ s₁ = x₂ + e (s₁ - P *ᵥ x₂) := by rw [swEstimate]
/-- `swEstimate e P x₂ (P *ᵥ x₁)` lies in the same syndrome coset as `x₁`. -/
theorem mulVec_swEstimate {σ ι : Type*} [Fintype ι] {e : (σ → ZMod 2) → (ι → ZMod 2)}
    {P : Matrix σ ι (ZMod 2)} (he : ∀ s, P *ᵥ e s = s) (x₁ x₂ : ι → ZMod 2) :
    P *ᵥ swEstimate e P x₂ (P *ᵥ x₁) = P *ᵥ x₁ := by
  rw [swEstimate_apply, Matrix.mulVec_add, he, add_sub_cancel]
/-- Slepian–Wolf reconstruction succeeds on `(x₁, x₂)` iff `e` recovers `x₁ - x₂`. -/
theorem swEstimate_eq_iff {σ ι : Type*} [Fintype ι] (e : (σ → ZMod 2) → (ι → ZMod 2))
    (P : Matrix σ ι (ZMod 2)) (x₁ x₂ : ι → ZMod 2) :
    swEstimate e P x₂ (P *ᵥ x₁) = x₁ ↔ e (P *ᵥ (x₁ - x₂)) = x₁ - x₂ := by
  rw [swEstimate_apply, Matrix.mulVec_sub]
  exact ⟨fun h ↦ by rw [← add_sub_cancel_left x₂ (e _), h], fun h ↦ by rw [h, add_sub_cancel]⟩
/-- Terminal 1's key `K₁` in Model 1: column index of `X₁` in the standard array. -/
def modelOneKey1 {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (ω : Fin n → Fin 2 → ZMod 2) :
    Fin (2 ^ (n - m)) := ((standardArrayEquiv e he enumC).symm (termObs 0 ω)).2
/-- Definitional unfolding of `modelOneKey1`. -/
lemma modelOneKey1_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) : modelOneKey1 P e he enumC = fun ω ↦
      ((standardArrayEquiv e he enumC).symm (termObs 0 ω)).2 := by funext _; rw [modelOneKey1]
/-- Pointwise evaluation of `modelOneKey1`. -/
@[simp] theorem modelOneKey1_apply {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (ω : Fin n → Fin 2 → ZMod 2) :
    modelOneKey1 P e he enumC ω =
      ((standardArrayEquiv e he enumC).symm (termObs 0 ω)).2 := by rw [modelOneKey1]
/-- Terminal 2's key `K₂` in Model 1: column index of `swEstimate` in the standard array. -/
def modelOneKey2 {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (ω : Fin n → Fin 2 → ZMod 2) : Fin (2 ^ (n - m)) :=
  ((standardArrayEquiv e he enumC).symm (swEstimate e P (termObs 1 ω) (P *ᵥ termObs 0 ω))).2
/-- Definitional unfolding of `modelOneKey2`. -/
lemma modelOneKey2_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    modelOneKey2 P e he enumC = fun ω ↦ ((standardArrayEquiv e he enumC).symm
      (swEstimate e P (termObs 1 ω) (P *ᵥ termObs 0 ω))).2 := by funext _; rw [modelOneKey2]
/-- Pointwise evaluation of `modelOneKey2`. -/
@[simp] theorem modelOneKey2_apply {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (ω : Fin n → Fin 2 → ZMod 2) :
    modelOneKey2 P e he enumC ω = ((standardArrayEquiv e he enumC).symm
      (swEstimate e P (termObs 1 ω) (P *ᵥ termObs 0 ω))).2 := by rw [modelOneKey2]
/-- `K₁ ω = K₂ ω` if and only if Slepian–Wolf decoding succeeds on `ω`. -/
theorem modelOneKey1_eq_key2_iff {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (ω : Fin n → Fin 2 → ZMod 2) :
    modelOneKey1 P e he enumC ω = modelOneKey2 P e he enumC ω ↔
      swEstimate e P (termObs 1 ω) (P *ᵥ termObs 0 ω) = termObs 0 ω :=
  ⟨fun h ↦ (standardArrayEquiv e he enumC).symm.injective (Prod.ext
      (by simp only [standardArrayEquiv_symm_apply, mulVec_swEstimate he])
      (by simpa only [modelOneKey1_apply, modelOneKey2_apply] using h.symm)),
    fun h ↦ by rw [modelOneKey1_apply, modelOneKey2_apply, h]⟩
private lemma cosetLeader_section_mk {ι σ : Type*} [Fintype ι] (P : Matrix σ ι (ZMod 2))
    (e : (σ → ZMod 2) → (ι → ZMod 2)) (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s)) :
    let dec : ((ι → ZMod 2) ⧸ P.checkedBy) → (ι → ZMod 2) :=
      fun u ↦ e (P.isParityCheckMatrix_checkedBy.syndromeQuotientEquiv u : σ → ZMod 2)
    (∀ v, dec (Submodule.Quotient.mk v) = e (P *ᵥ v)) ∧
      (∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) := by
  intro dec; have hmk (v) : dec (Submodule.Quotient.mk v) = e (P *ᵥ v) := by
    simp [dec, LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk]
  refine ⟨hmk, fun u ↦ ?_⟩; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P.checkedBy u
  rw [hmk]; exact ⟨by rw [Submodule.Quotient.eq, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub,
    (he _).1, sub_self], (he _).2⟩
private lemma error_prob_of_pi_cosetLeader {ι σ : Type*} [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (P : Matrix σ ι (ZMod 2)) (e : (σ → ZMod 2) → (ι → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s)) :
    (PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1).toMeasure.real
        {ω | swEstimate e P (fun t ↦ ω t 1) (P *ᵥ fun t ↦ ω t 0) ≠ fun t ↦ ω t 0} =
      bscCosetDecodingError P.checkedBy p := by
  classical
  obtain ⟨hmk, hsec⟩ := cosetLeader_section_mk P e he
  let V : (ι → Fin 2 → ZMod 2) → (ι → ZMod 2) := fun ω t ↦ ω t 0 - ω t 1
  have hset : {ω | swEstimate e P (fun t ↦ ω t 1) (P *ᵥ fun t ↦ ω t 0) ≠ fun t ↦ ω t 0} =
      V ⁻¹' {v | e (P *ᵥ v) ≠ v} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, swEstimate_eq_iff]; rfl
  rw [← bscCosetDecodingError_eq_sum_of_section P.checkedBy p _ hsec]; simp_rw [hmk]
  rw [hset, Measure.real_def, ← Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete, PMF.toMeasure_map V _ Measurable.of_discrete,
    PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun a _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ a) (Set.indicator_le_self _ _ a)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; split_ifs with hv
  · rw [Set.indicator_of_mem (s := {v | e (P *ᵥ v) ≠ v}) hv, pi_modelOneSourcePMF_map_sub_apply,
      ENNReal.toReal_ofReal (bscNoiseProb_nonneg ⟨hp0, hp1⟩ v)]
  · rw [Set.indicator_of_notMem (s := {v | e (P *ᵥ v) ≠ v}) hv, ENNReal.toReal_zero]
private lemma key_stats_of_equiv {ι σ κ : Type*} {n' : ℕ} [Fintype ι] [Finite σ]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Matrix σ ι (ZMod 2))
    (φ : (σ → ZMod 2) × κ ≃ (ι → ZMod 2)) (hφ_fst : ∀ x, (φ.symm x).1 = P *ᵥ x)
    (S : (Fin n' → Fin 2 → ZMod 2) → (ι → Fin 2 → ZMod 2))
    (hS : (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n').map S =
      PMF.pi fun _ : ι ↦ modelOneSourcePMF p hp0 hp1) :
    let p₀ := iidSourceLaw (modelOneSourcePMF p hp0 hp1) n'
    let K := fun ω ↦ (φ.symm (fun t ↦ S ω t 0)).2; let F := fun ω ↦ P *ᵥ (fun t ↦ S ω t 0)
    p₀.map K = PMF.uniformFintype κ ∧ bitEntropyRV K p₀.toMeasure = Real.logb 2
      (Fintype.card κ) ∧ K ⟂ᵢ[p₀.toMeasure] F ∧ bitMutualInfoRV K F p₀.toMeasure = 0 := by
  classical
  have _ : Fintype σ := Fintype.ofFinite σ; intro p₀ K F
  have hj : p₀.map (fun ω ↦ (F ω, K ω)) =
      (PMF.uniformFintype (σ → ZMod 2)).prod (PMF.uniformFintype κ) := by
    rw [show (fun ω ↦ (F ω, K ω)) = (⇑φ.symm ∘ fun η t ↦ η t 0) ∘ S by
        ext ω <;> simp [F, K, hφ_fst], ← PMF.map_comp, hS, ← PMF.map_comp,
      pi_modelOneSourcePMF_map_fst, map_equiv_uniformFintype φ.symm, uniformFintype_prod]
  have hF := congrArg (PMF.map Prod.fst) hj; have hK := congrArg (PMF.map Prod.snd) hj
  rw [PMF.map_comp, pmf_prod_map_fst] at hF; rw [PMF.map_comp, pmf_prod_map_snd] at hK
  dsimp only [Function.comp_def] at hF hK
  have hI : K ⟂ᵢ[p₀.toMeasure] F := ((indepFun_iff_map_prod_eq_prod_map_map
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mpr <| by
    simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; rw [hj, hF, hK]
    exact Measure.ext_of_singleton fun ⟨_, _⟩ ↦ by rw [PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _), PMF.prod_apply, ← Set.singleton_prod_singleton,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]).symm
  exact ⟨hK, by rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, hK,
      pmfBitEntropy_uniformFintype], hI, (bitMutualInfoRV_eq_zero_iff_indepFun
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mpr hI⟩
private lemma modelOneKey1_stats {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    let p₀ := iidSourceLaw (modelOneSourcePMF p hp0 hp1) n
    let K := modelOneKey1 P e he enumC; let F := fun ω ↦ P *ᵥ termObs 0 ω
    p₀.map K = PMF.uniformFintype (Fin (2 ^ (n - m))) ∧
      bitEntropyRV K p₀.toMeasure = Real.logb 2 (Fintype.card (Fin (2 ^ (n - m)))) ∧
      K ⟂ᵢ[p₀.toMeasure] F ∧ bitMutualInfoRV K F p₀.toMeasure = 0 := by
  simpa only [modelOneKey1_def, termObs_def] using key_stats_of_equiv p hp0 hp1 P
    (standardArrayEquiv e he enumC) (fun _ ↦ by rw [standardArrayEquiv_symm_apply]) (fun ω ↦ ω)
    (by change (iidSourceLaw _ n).map id = _; rw [PMF.map_id, iidSourceLaw_def])
/-- Key mismatch event agrees with Slepian–Wolf decoding error event. -/
theorem modelOneKey_error_eq_swEstimate_error {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure
    Pₙ.real {ω | modelOneKey1 P e he enumC ω ≠ modelOneKey2 P e he enumC ω} =
      Pₙ.real {ω | swEstimate e P (termObs 1 ω) (P *ᵥ termObs 0 ω) ≠ termObs 0 ω} := by
  intro _; congr 1; ext ω; simp only [Set.mem_ofPred_eq, ne_eq, modelOneKey1_eq_key2_iff]
/-- Error probability `Pr{K₁ ≠ K₂}` equals `bscCosetDecodingError P.checkedBy p`. -/
theorem modelOneKey_error_eq_bscCosetDecodingError {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s))
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure
    Pₙ.real {ω | modelOneKey1 P e (fun s ↦ (he s).1) enumC ω ≠
        modelOneKey2 P e (fun s ↦ (he s).1) enumC ω} = bscCosetDecodingError P.checkedBy p := by
  intro _; rw [modelOneKey_error_eq_swEstimate_error, iidSourceLaw_def, termObs_def 0,
    termObs_def 1]; exact error_prob_of_pi_cosetLeader p hp0 hp1 P e he
/-- Exact uniform distribution of `K₁` on `Fin (2 ^ (n - m))`. -/
theorem map_modelOneKey1_eq_uniformFintype {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).map (modelOneKey1 P e he enumC) =
      PMF.uniformFintype (Fin (2 ^ (n - m))) := (modelOneKey1_stats p hp0 hp1 P e he enumC).1
/-- Base-2 entropy of `K₁` equals $\log_2 |\mathcal{K}_1| = \log_2(2^{n-m})$. -/
theorem bitEntropyRV_modelOneKey1 {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    bitEntropyRV (modelOneKey1 P e he enumC) (iidSourceLaw (modelOneSourcePMF p hp0 hp1)
      n).toMeasure = Real.logb 2 (Fintype.card (Fin (2 ^ (n - m)))) :=
  (modelOneKey1_stats p hp0 hp1 P e he enumC).2.1
/-- Base-2 entropy of `K₁` equals `n - m` when `m ≤ n`. -/
theorem bitEntropyRV_modelOneKey1_eq_sub {m n : ℕ} (hmn : m ≤ n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    bitEntropyRV (modelOneKey1 P e he enumC)
        (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure = (n : ℝ) - (m : ℝ) := by
  rw [bitEntropyRV_modelOneKey1 p hp0 hp1 P e he enumC, logb_card_fin_pow, Nat.cast_sub hmn]
/-- `K₁` is independent of the public syndrome `F = P *ᵥ X₁`. -/
theorem indepFun_modelOneKey1_syndrome {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    modelOneKey1 P e he enumC ⟂ᵢ[(iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure]
      (fun ω ↦ P *ᵥ termObs 0 ω) := (modelOneKey1_stats p hp0 hp1 P e he enumC).2.2.1
/-- Zero secrecy leakage: $I_2(K_1 \wedge \mathbf{F}) = 0$ for $\mathbf{F} = P \mathbf{X}_1$. -/
theorem bitMutualInfoRV_modelOneKey1_syndrome {m n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    bitMutualInfoRV (modelOneKey1 P e he enumC) (fun ω ↦ P *ᵥ termObs 0 ω)
        (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure = 0 :=
  (modelOneKey1_stats p hp0 hp1 P e he enumC).2.2.2

/-! ### 3. Lemma 1, Theorem 1, Remark, and strong SK achievability -/
/-- **Lemma 1** (`paper-final.tex:396-401`, Elias 1955): for every `ε > 0`, `0 < p < 1 / 2`,
and all sufficiently large `n`, there exists a binary linear `(n, n - m)` code `C` for `BSC(p)`
(presented as `P.checkedBy` with `m < n`, `P.rank = m`, `dim C = n - m`) satisfying
`m < n * (h(p) + ε)` and coset/ML decoding error strictly less than `2 ^ (-n * η)`. -/
theorem lemma_1 {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (P : Matrix (Fin m) (Fin n) (ZMod 2)),
        m < n ∧ P.rank = m ∧ Module.finrank (ZMod 2) P.checkedBy = n - m ∧
        (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε) ∧
        ∀ dec : ((Fin n → ZMod 2) ⧸ P.checkedBy) → (Fin n → ZMod 2),
          (∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) →
            ∑ v : Fin n → ZMod 2, (if dec (Submodule.Quotient.mk v) ≠ v then
              p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) else 0) <
              (2 : ℝ) ^ (-(n : ℝ) * η) := by
  obtain ⟨η, hη, N₀, hN₀⟩ := exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  refine ⟨η, hη, N₀, fun n hn ↦ ?_⟩
  obtain ⟨m, P, hm_lt, hrank, hm_rate, hdec⟩ := hN₀ n hn
  refine ⟨m, P, hm_lt, hrank, ?_, ?_, hdec⟩
  · rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrank]
  · rwa [bitBinaryEntropy_def]

/-- **Theorem 1** (Ye–Narayan): agreement, zero leakage, uniform key, rate $\to 1 - h(p)$. -/
theorem theorem_1 {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
        (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s))
        (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))), m < n ∧ P.rank = m ∧
        let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0.le (by linarith)) n).toMeasure
        let he_syn : ∀ s, P *ᵥ e s = s := fun s ↦ (he s).1
        let K₁ := modelOneKey1 P e he_syn enumC; let K₂ := modelOneKey2 P e he_syn enumC
        let F := fun ω ↦ P *ᵥ termObs (0 : Fin 2) ω
        1 - (2 : ℝ) ^ (-(n : ℝ) * η) ≤ Pₙ.real {ω | K₁ ω = K₂ ω} ∧ bitMutualInfoRV K₁ F Pₙ = 0 ∧
        bitEntropyRV K₁ Pₙ = Real.logb 2 (Fintype.card (Fin (2 ^ (n - m)))) ∧
        1 - bitBinaryEntropy p - ε < bitEntropyRV K₁ Pₙ / (n : ℝ) := by
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  refine ⟨η, hη_pos, N₀, fun n hn ↦ ?_⟩; obtain ⟨m, P, hm_lt, hrank, _, hdec⟩ := hN₀ n hn
  obtain ⟨e, he⟩ := exists_cosetLeader_syndrome_map P hrank
  obtain ⟨enumC⟩ := exists_codewordEnum P hrank
  refine ⟨m, P, e, he, enumC, hm_lt, hrank, ?_,
    bitMutualInfoRV_modelOneKey1_syndrome p hp0.le (by linarith) P e _ enumC,
    bitEntropyRV_modelOneKey1 p hp0.le (by linarith) P e _ enumC, ?_⟩
  · obtain ⟨_, hsec⟩ := cosetLeader_section_mk P e he; have hbound := hdec _ hsec
    have hcoset := bscCosetDecodingError_eq_sum_of_section P.checkedBy p _ hsec
    simp_rw [bscNoiseProb_def, Fintype.card_fin] at hcoset
    rw [show {ω | modelOneKey1 P e (fun s ↦ (he s).1) enumC ω = modelOneKey2 P e
        (fun s ↦ (he s).1) enumC ω} = ({ω | modelOneKey1 P e (fun s ↦ (he s).1) enumC ω ≠
        modelOneKey2 P e (fun s ↦ (he s).1) enumC ω})ᶜ by ext _; simp,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      modelOneKey_error_eq_bscCosetDecodingError p hp0.le (by linarith) P e he enumC]; linarith
  · rw [bitEntropyRV_modelOneKey1_eq_sub hm_lt.le p hp0.le (by linarith) P e _ enumC,
      lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), bitBinaryEntropy_def]; linarith
/-- **Remark (Model 1)**: `Pr{K₁ ≠ K₂}` equals the ML syndrome decoding error over `BSC(p)`. -/
theorem modelOne_error_eq_bscMLError {m n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, P *ᵥ e s = s ∧ P.checkedBy.IsCosetLeader (e s))
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hf : ∀ v : Fin n → ZMod 2, P *ᵥ f (P *ᵥ v) = P *ᵥ v ∧ ∀ v' : Fin n → ZMod 2,
      P *ᵥ v' = P *ᵥ v → bscNoiseProb (Fin n) p v' ≤ bscNoiseProb (Fin n) p (f (P *ᵥ v))) :
    let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0.le (by linarith)) n).toMeasure
    Pₙ.real {ω | modelOneKey1 P e (fun s ↦ (he s).1) enumC ω ≠
        modelOneKey2 P e (fun s ↦ (he s).1) enumC ω} =
      ∑ v : Fin n → ZMod 2, (if f (P *ᵥ v) ≠ v then bscNoiseProb (Fin n) p v else 0) := by
  intro _; rw [modelOneKey_error_eq_bscCosetDecodingError p hp0.le (by linarith) P e he enumC,
    bscCosetDecodingError_eq_sum_of_syndrome_ml P.isParityCheckMatrix_checkedBy hp0 hp1 f hf]
/-- **Remark (Model 1, rate gap)**: SK rate gap equals the code rate gap of `P.checkedBy`. -/
theorem modelOne_rateGap_eq_codeRateGap {m n : ℕ} (hmn : m ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (P : Matrix (Fin m) (Fin n) (ZMod 2)) (hP : P.rank = m)
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, P *ᵥ e s = s)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure
    (1 - bitBinaryEntropy p) - bitEntropyRV (modelOneKey1 P e he enumC) Pₙ / (n : ℝ) =
      (1 - bitBinaryEntropy p) - (Module.finrank (ZMod 2) P.checkedBy : ℝ) / (n : ℝ) := by
  intro _; rw [bitEntropyRV_modelOneKey1_eq_sub hmn p hp0 hp1 P e he enumC,
    Matrix.finrank_checkedBy, Fintype.card_fin, hP, Nat.cast_sub hmn]
private def truncateKey {k₁ k₀ : ℕ} (hk : k₁ ≤ k₀) (j : Fin (2 ^ k₀)) : Fin (2 ^ k₁) :=
  (((finProdFinEquiv (m := 2 ^ k₁) (n := 2 ^ (k₀ - k₁))).trans
    (Fin.castOrderIso (by rw [← pow_add, Nat.add_sub_of_le hk])).toEquiv).symm j).1
private lemma iIndepFun_option_punit {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (f0 : Ω → α) : @iIndepFun Ω (Option (Fin d)) _
      (Option.rec α fun _ : Fin d ↦ PUnit) (Option.rec inferInstance fun _ ↦ inferInstance)
      (@Option.rec (Fin d) (fun k ↦ Ω → Option.rec α (fun _ ↦ PUnit) k) f0 fun _ _ ↦ PUnit.unit)
      P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  let g : ∀ k : Option (Fin d), Ω → Option.rec α (fun _ ↦ PUnit) k :=
    @Option.rec (Fin d) (fun k ↦ Ω → Option.rec α (fun _ ↦ PUnit) k) f0 fun _ _ ↦ PUnit.unit
  change P (⋂ k ∈ S, g k ⁻¹' sets k) = ∏ k ∈ S, P (g k ⁻¹' sets k)
  by_cases h0 : ∃ i, some i ∈ S ∧ PUnit.unit ∉ sets (some i)
  · obtain ⟨i, hiS, hi0⟩ := h0
    have he : g (some i) ⁻¹' sets (some i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ hi0
    rw [Set.eq_empty_of_subset_empty (s := ⋂ k ∈ S, g k ⁻¹' sets k) fun _ h ↦ he ▸
      Set.mem_iInter₂.mp h (some i) hiS, measure_empty, Finset.prod_eq_zero hiS (by simp [he])]
  · push Not at h0
    have hs {k} (hk : k ∈ S) (hne : k ≠ none) : g k ⁻¹' sets k = Set.univ := match k, hne with
      | some i, _ => Set.eq_univ_iff_forall.mpr fun _ ↦ h0 i hk
    by_cases hn : none ∈ S
    · rw [show (⋂ k ∈ S, g k ⁻¹' sets k) = g none ⁻¹' sets none from Set.Subset.antisymm
          (fun _ h ↦ Set.mem_iInter₂.mp h none hn) fun _ h ↦ Set.mem_iInter₂.mpr fun k hk ↦
            if hne : k = none then hne ▸ h else (hs hk hne).symm ▸ trivial,
        Finset.prod_eq_single_of_mem none hn fun k hk hne ↦ by rw [hs hk hne, measure_univ]]
    · rw [show (⋂ k ∈ S, g k ⁻¹' sets k) = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦
          Set.mem_iInter₂.mpr fun k hk ↦ (hs hk fun h ↦ hn (h ▸ hk)).symm ▸ trivial,
        measure_univ, Finset.prod_eq_one fun k hk ↦ by simp [hs hk fun h ↦ hn (h ▸ hk)]]
private lemma exists_trunc_protocol_of_thm1 {p R η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hR0 : 0 ≤ R) {m n : ℕ} (hn1 : 1 ≤ n) (hmn : m ≤ n) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (he : ∀ s, Pmat *ᵥ e s = s)
    (enumC : Pmat.checkedBy ≃ Fin (2 ^ (n - m))) (hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η) ≤
      (iidSourceLaw (modelOneSourcePMF p hp0 hp1) n).toMeasure.real
        {ω | modelOneKey1 Pmat e he enumC ω = modelOneKey2 Pmat e he enumC ω})
    (hrate : R < bitEntropyRV (modelOneKey1 Pmat e he enumC) (iidSourceLaw
      (modelOneSourcePMF p hp0 hp1) n).toMeasure / (n : ℝ)) :
    let P₀ := modelOneSourcePMF p hp0 hp1; let Pₙ := (iidSourceLaw P₀ n).toMeasure
    ∃ KS : (Fin n → Fin 2 → ZMod 2) → Fin (2 ^ ⌊R * (n : ℝ)⌋₊), IsRealizableEpsSK P₀ n
      ((2 : ℝ) ^ (-(n : ℝ) * η)) Pₙ KS ∧ bitEntropyRV KS Pₙ = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
  intro P₀ Pₙ; have hkn : ⌊R * (n : ℝ)⌋₊ ≤ n - m := by
    rw [bitEntropyRV_modelOneKey1_eq_sub hmn p hp0 hp1 Pmat e he enumC,
      lt_div_iff₀ (Nat.cast_pos.mpr hn1)] at hrate
    exact_mod_cast ((Nat.floor_le (mul_nonneg hR0 (Nat.cast_nonneg n))).trans_lt hrate).le
  let KS := truncateKey hkn ∘ modelOneKey1 Pmat e he enumC
  have hent_KS : bitEntropyRV KS Pₙ = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    let eqv := ((finProdFinEquiv (m := 2 ^ ⌊R * (n : ℝ)⌋₊) (n := 2 ^ (n - m -
      ⌊R * (n : ℝ)⌋₊))).trans (Fin.castOrderIso (by rw [← pow_add,
      Nat.add_sub_of_le hkn])).toEquiv).symm
    rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, ← PMF.map_comp,
      map_modelOneKey1_eq_uniformFintype, show truncateKey hkn = Prod.fst ∘ ⇑eqv from rfl,
      ← PMF.map_comp, map_equiv_uniformFintype eqv, uniformFintype_prod, pmf_prod_map_fst,
      pmfBitEntropy_uniformFintype, logb_card_fin_pow]
  let F_tr (ω : Fin n → Fin 2 → ZMod 2) (_ : Fin 1) (i : Fin 2) :=
    if i = 0 then Pmat *ᵥ termObs 0 ω else 0
  let dec (i : Fin 2) (arg : (Fin n → ZMod 2) × PUnit ×
      (∀ (_ : Fin 1) (_ : Fin 2), Fin m → ZMod 2)) := truncateKey hkn ((standardArrayEquiv
    e he enumC).symm (if i = 0 then arg.1 else swEstimate e Pmat arg.1 (arg.2.2 0 0))).2
  refine ⟨KS, ?_, hent_KS⟩; rw [isRealizableEpsSK_def]
  refine ⟨inferInstance, hn1, termObs, fun _ ↦ PUnit, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, 1,
    fun _ _ ↦ Fin m → ZMod 2, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
    fun _ _ ↦ inferInstance, F_tr, dec, Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    Measurable.of_discrete, ?_, iIndepFun_option_punit Pₙ _, ?_, Measurable.of_discrete, ?_⟩
  · rw [show (fun (ω : Fin n → Fin 2 → ZMod 2) t i ↦ termObs i ω t) = id by
      ext _ _ _; exact termObs_apply _ _ _, Measure.map_id]
  · rw [isInteractiveTranscript_iff]
    exact ⟨fun _ i arg ↦ if i = 0 then Pmat *ᵥ arg.1 else 0, fun _ _ i ↦ by fin_cases i <;> rfl⟩
  · have hIF : KS ⟂ᵢ[Pₙ] F_tr := (indepFun_modelOneKey1_syndrome p hp0 hp1 Pmat e he enumC).comp
      Measurable.of_discrete (Measurable.of_discrete : Measurable fun (s : Fin m → ZMod 2)
        (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then s else 0)
    rw [isEpsSecretKey_iff]
    refine ⟨inferInstance, hn1, Measurable.of_discrete, Measurable.of_discrete,
      fun _ ↦ Measurable.of_discrete, hagree.trans (measureReal_mono fun ω hω i ↦ ?_), ?_, ?_⟩
    · fin_cases i
      · simp [dec, KS]
      · dsimp only [KS, Function.comp_apply]; rw [hω]; simp [dec, F_tr]
    · rw [(bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).mpr hIF, mul_zero]; positivity
    · rw [hent_KS, logb_card_fin_pow]; exact sub_le_self _ (by positivity)
/-- Rate `0` is strongly achievable for `modelOneSourcePMF p`. -/
theorem isStronglyAchievableSKRate_modelOne_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStronglyAchievableSKRate (modelOneSourcePMF p hp0 hp1) 0 :=
  isStronglyAchievableSKRate_zero (modelOneSourcePMF p hp0 hp1)
/-- **Strong SK achievability witness for Model 1** (`0 < p < 1/2`, `0 ≤ R < 1 - h(p)`). -/
theorem stronglyAchievableSKRate_witness_modelOne {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hR : R < 1 - bitBinaryEntropy p) :
    let P₀ : PMF (Fin 2 → ZMod 2) := modelOneSourcePMF p hp0.le (by linarith)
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
  let P₀ := modelOneSourcePMF p hp0.le (by linarith); let Pₙ n := (iidSourceLaw P₀ n).toMeasure
  obtain ⟨η, hη_pos, N₀, hN₀⟩ :=
    theorem_1 hp0 hp1 (by linarith : 0 < (1 - bitBinaryEntropy p - R) / 2)
  have hex (n) (hnN : N₀ ≤ n) (hn1 : 1 ≤ n) : ∃ KS : (Fin n → Fin 2 → ZMod 2) →
      Fin (2 ^ ⌊R * (n : ℝ)⌋₊), IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η)) (Pₙ n) KS ∧
      bitEntropyRV KS (Pₙ n) = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) :=
    let ⟨_, Pmat, e, _, enumC, hm_lt, _, h1, _, _, h4⟩ := hN₀ n hnN
    exists_trunc_protocol_of_thm1 hp0.le (by linarith) hR0 hn1 hm_lt.le Pmat e _ enumC h1
      (by linarith)
  let KS n := if h : N₀ ≤ n ∧ 1 ≤ n then Classical.choose (hex n h.1 h.2) else fun _ ↦ 0
  have hev : ∀ᶠ n in atTop, IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η)) (Pₙ n) (KS n) ∧
      bitEntropyRV (KS n) (Pₙ n) = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) :=
    (eventually_ge_atTop (max N₀ 1)).mono fun n hn ↦ by
      have h1 := le_trans (le_max_left _ _) hn; have h2 := le_trans (le_max_right _ _) hn
      simpa [KS, h1, h2] using Classical.choose_spec (hex n h1 h2)
  have hinv : Tendsto (fun n : ℕ ↦ R - (1 : ℝ) / (n : ℝ)) atTop (nhds R) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨hR0, fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * η), η, fun n ↦ Fin n → Fin 2 → ZMod 2,
    fun _ ↦ inferInstance, Pₙ, fun _ ↦ inferInstance, fun n ↦ Fin (2 ^ ⌊R * (n : ℝ)⌋₊),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    KS, hη_pos, hev.mono fun _ h ↦ h.1, Filter.Eventually.of_forall fun _ ↦ le_rfl,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by linarith) : (2 : ℝ) ^ (-η) < 1)).congr fun n ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)), ← Real.rpow_mul (by norm_num)]; ring_nf, ?_⟩
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
      linarith [Nat.lt_floor_add_one (R * (n : ℝ))])
    ((eventually_ge_atTop 1).mono fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (Nat.floor_le (by positivity)))).congr' (hev.mono fun n h ↦ by simp [h.2])

/-- Every rate `0 ≤ R < 1 - h(p)` is strongly achievable for Model 1 (`0 < p < 1/2`). -/
theorem isStronglyAchievableSKRate_modelOne {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR0 : 0 ≤ R) (hR : R < 1 - bitBinaryEntropy p) :
    IsStronglyAchievableSKRate (modelOneSourcePMF p hp0.le (by linarith)) R := by
  rw [isStronglyAchievableSKRate_def]
  exact stronglyAchievableSKRate_witness_modelOne hp0 hp1 hR0 hR

/-! ### 4. Systematic LDPC / modified standard array -/
/-- Systematic generator matrix $\mathbf{G} = [\mathbf{I}_k\ \mathbf{A}]$. -/
def systematicGeneratorMatrix {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Matrix (Fin k) (Fin k ⊕ Fin m) (ZMod 2) := Matrix.fromCols 1 A
/-- Definitional unfolding of `systematicGeneratorMatrix`. -/
lemma systematicGeneratorMatrix_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    systematicGeneratorMatrix A = Matrix.fromCols 1 A := by rw [systematicGeneratorMatrix]
/-- Systematic parity-check matrix $\mathbf{P} = [\mathbf{A}^t\ \mathbf{I}_m]$. -/
def systematicParityCheckMatrix {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Matrix (Fin m) (Fin k ⊕ Fin m) (ZMod 2) := Matrix.fromCols Aᵀ 1
/-- Definitional unfolding of `systematicParityCheckMatrix`. -/
lemma systematicParityCheckMatrix_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    systematicParityCheckMatrix A = Matrix.fromCols Aᵀ 1 := by rw [systematicParityCheckMatrix]
/-- `systematicParityCheckMatrix A` is a parity-check matrix of `systematicGeneratorMatrix A`. -/
theorem systematicGeneratorMatrix_generatedBy_eq_checkedBy {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (systematicGeneratorMatrix A).generatedBy = (systematicParityCheckMatrix A).checkedBy := by
  rw [systematicGeneratorMatrix_def, systematicParityCheckMatrix_def,
    Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one,
    show (-Aᵀ : Matrix (Fin m) (Fin k) (ZMod 2)) = Aᵀ by ext _ _; exact CharTwo.neg_eq _]
/-- `systematicParityCheckMatrix A` has full row rank `m`. -/
theorem systematicParityCheckMatrix_rank {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (systematicParityCheckMatrix A).rank = m := by
  rw [systematicParityCheckMatrix_def, (Matrix.linearIndependent_row_fromCols_one Aᵀ).rank_matrix,
    Fintype.card_fin]
/-- First-`k`-coordinate linear equivalence on `(systematicGeneratorMatrix A).generatedBy`. -/
def systematicCodewordProjEquiv {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (systematicGeneratorMatrix A).generatedBy ≃ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun c := (c : Fin k ⊕ Fin m → ZMod 2) ∘ Sum.inl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun j := ⟨j ᵥ* systematicGeneratorMatrix A, Matrix.mem_generatedBy_iff.mpr ⟨j, rfl⟩⟩
  left_inv c := Subtype.ext <| by
    obtain ⟨j, hj⟩ := Matrix.mem_generatedBy_iff.mp c.2
    ext i; simp [← hj, systematicGeneratorMatrix_def, Matrix.vecMul_fromCols]
  right_inv j := by ext i; simp [systematicGeneratorMatrix_def, Matrix.vecMul_fromCols]
/-- Evaluation of `systematicCodewordProjEquiv`. -/
@[simp] theorem systematicCodewordProjEquiv_apply {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (c : (systematicGeneratorMatrix A).generatedBy) :
    systematicCodewordProjEquiv A c = (c : Fin k ⊕ Fin m → ZMod 2) ∘ Sum.inl := by
  rw [systematicCodewordProjEquiv]; rfl
/-- Projection to the first `k` bits is a bijection on codewords. -/
theorem systematicCodewordProj_bijective {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    Function.Bijective (fun c : (systematicGeneratorMatrix A).generatedBy ↦
      (c : Fin k ⊕ Fin m → ZMod 2) ∘ Sum.inl) := (systematicCodewordProjEquiv A).bijective
/-- The representative `b_s = Sum.elim 0 s` has syndrome `s`. -/
@[simp] theorem systematicParityCheckMatrix_mulVec_elim_zero {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (s : Fin m → ZMod 2) :
    systematicParityCheckMatrix A *ᵥ Sum.elim (0 : Fin k → ZMod 2) s = s := by
  rw [systematicParityCheckMatrix_def, Matrix.fromCols_mulVec]; simp
/-- First-`k`-coordinate bijection on cosets `{b_s + c | c ∈ C}` (`b_s = Sum.elim 0 s`). -/
def systematicCosetEquiv {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) (s : Fin m → ZMod 2) :
    {x : Fin k ⊕ Fin m → ZMod 2 | ∃ c ∈ (systematicGeneratorMatrix A).generatedBy,
      x = Sum.elim (0 : Fin k → ZMod 2) s + c} ≃ (Fin k → ZMod 2) where
  toFun x := x.1 ∘ Sum.inl
  invFun j := ⟨Sum.elim (0 : Fin k → ZMod 2) s + j ᵥ* systematicGeneratorMatrix A,
    ⟨j ᵥ* systematicGeneratorMatrix A, Matrix.mem_generatedBy_iff.mpr ⟨j, rfl⟩, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    rcases x with ⟨x, c, hc, rfl⟩; obtain ⟨j, hj⟩ := Matrix.mem_generatedBy_iff.mp hc
    dsimp only; rw [show (Sum.elim (0 : Fin k → ZMod 2) s + c) ∘ Sum.inl = j by
      ext i; simp [← hj, systematicGeneratorMatrix_def, Matrix.vecMul_fromCols], hj]
  right_inv j := by ext i; simp [systematicGeneratorMatrix_def, Matrix.vecMul_fromCols]
/-- Projection to the first `k` bits is a bijection on every coset `{b_s + c | c ∈ C}`. -/
theorem systematicCoset_bijective {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (s : Fin m → ZMod 2) : Function.Bijective (fun x : {x : Fin k ⊕ Fin m → ZMod 2 | ∃ c ∈
      (systematicGeneratorMatrix A).generatedBy, x = Sum.elim (0 : Fin k → ZMod 2) s + c} ↦
        x.1 ∘ Sum.inl) := (systematicCosetEquiv A s).bijective
/-- Modified standard array bijection `(s, j) ↦ Sum.elim 0 s + j ᵥ* G`. -/
def modifiedStandardArrayEquiv {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (Fin m → ZMod 2) × (Fin k → ZMod 2) ≃ (Fin k ⊕ Fin m → ZMod 2) where
  toFun p := Sum.elim (0 : Fin k → ZMod 2) p.1 + p.2 ᵥ* systematicGeneratorMatrix A
  invFun x := (systematicParityCheckMatrix A *ᵥ x, x ∘ Sum.inl)
  left_inv p := Prod.ext (by dsimp only; rw [Matrix.mulVec_add,
    systematicParityCheckMatrix_mulVec_elim_zero, Matrix.mem_checkedBy_iff.mp
      (systematicGeneratorMatrix_generatedBy_eq_checkedBy A ▸
        Matrix.mem_generatedBy_iff.mpr ⟨p.2, rfl⟩), add_zero])
    (by ext i; simp [systematicGeneratorMatrix_def, Matrix.vecMul_fromCols])
  right_inv x := by
    ext (i | r)
    · simp [systematicGeneratorMatrix_def, vecMul_fromCols]
    · simp only [Pi.add_apply, Sum.elim_inr, systematicGeneratorMatrix_def, vecMul_fromCols,
        systematicParityCheckMatrix_def, fromCols_mulVec, one_mulVec, Function.comp_apply]
      rw [add_assoc, add_comm (x (Sum.inr r)), ← add_assoc, ← vecMul_transpose,
        transpose_transpose, CharTwo.add_self_eq_zero, zero_add]
/-- Forward evaluation of `modifiedStandardArrayEquiv`. -/
@[simp] theorem modifiedStandardArrayEquiv_apply {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : (Fin m → ZMod 2) × (Fin k → ZMod 2)) : modifiedStandardArrayEquiv A p =
      Sum.elim (0 : Fin k → ZMod 2) p.1 + p.2 ᵥ* systematicGeneratorMatrix A := by
  rw [modifiedStandardArrayEquiv]; rfl
/-- Inverse evaluation of `modifiedStandardArrayEquiv`. -/
@[simp] theorem modifiedStandardArrayEquiv_symm_apply {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (x : Fin k ⊕ Fin m → ZMod 2) :
    (modifiedStandardArrayEquiv A).symm x = (systematicParityCheckMatrix A *ᵥ x, x ∘ Sum.inl) :=
  by rw [modifiedStandardArrayEquiv]; rfl
private def sumBlockEquiv {k m : ℕ} : (Fin (k + m) → Fin 2 → ZMod 2) ≃ (Fin k ⊕ Fin m →
    Fin 2 → ZMod 2) := ⟨fun ω t ↦ ω (finSumFinEquiv t), fun η i ↦ η (finSumFinEquiv.symm i),
  fun _ ↦ by ext _ _; simp, fun _ ↦ by ext _ _; simp⟩
private lemma sumBlockEquiv_iidSourceLaw {k m : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (iidSourceLaw (modelOneSourcePMF p hp0 hp1) (k + m)).map
        (sumBlockEquiv : (Fin (k + m) → Fin 2 → ZMod 2) → (Fin k ⊕ Fin m → Fin 2 → ZMod 2)) =
      PMF.pi fun _ : Fin k ⊕ Fin m ↦ modelOneSourcePMF p hp0 hp1 := by
  ext η; rw [pmf_map_equiv_apply, iidSourceLaw_apply, PMF.pi_apply, ← Equiv.prod_comp
    finSumFinEquiv]; exact Finset.prod_congr rfl fun t _ ↦ by
    rw [← congrFun (sumBlockEquiv.apply_symm_apply η) t]; rfl
/-- Terminal 1's systematic key: first `k` bits of `X₁`. -/
def systematicKey1 {k m : ℕ} (ω : Fin (k + m) → Fin 2 → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ termObs 0 ω (Fin.castAdd m i)
/-- Definitional unfolding of `systematicKey1`. -/
lemma systematicKey1_def {k m : ℕ} :
    (systematicKey1 (k := k) (m := m)) = fun ω i ↦ ω (Fin.castAdd m i) 0 := by
  funext ω i; rw [systematicKey1, termObs_apply]
/-- Pointwise evaluation of `systematicKey1`. -/
@[simp] theorem systematicKey1_apply {k m : ℕ} (ω : Fin (k + m) → Fin 2 → ZMod 2) (i : Fin k) :
    systematicKey1 ω i = ω (Fin.castAdd m i) 0 := by rw [systematicKey1_def]
/-- Public syndrome broadcast in the systematic LDPC construction: `P *ᵥ X₁`. -/
def systematicSyndrome {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (ω : Fin (k + m) → Fin 2 → ZMod 2) : Fin m → ZMod 2 :=
  systematicParityCheckMatrix A *ᵥ (termObs 0 ω ∘ finSumFinEquiv)
/-- Definitional unfolding of `systematicSyndrome`. -/
lemma systematicSyndrome_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    systematicSyndrome A = fun ω ↦ systematicParityCheckMatrix A *ᵥ
      (termObs 0 ω ∘ finSumFinEquiv) := by funext _; rw [systematicSyndrome]
/-- Pointwise evaluation of `systematicSyndrome`. -/
@[simp] theorem systematicSyndrome_apply {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (ω : Fin (k + m) → Fin 2 → ZMod 2) : systematicSyndrome A ω =
      systematicParityCheckMatrix A *ᵥ (termObs 0 ω ∘ finSumFinEquiv) := by
  rw [systematicSyndrome]
/-- Terminal 2's systematic key: first `k` bits of `swEstimate`. -/
def systematicKey2 {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin k ⊕ Fin m → ZMod 2)) (ω : Fin (k + m) → Fin 2 → ZMod 2) :
    Fin k → ZMod 2 := swEstimate e (systematicParityCheckMatrix A)
  (termObs 1 ω ∘ finSumFinEquiv) (systematicSyndrome A ω) ∘ Sum.inl
/-- Definitional unfolding of `systematicKey2`. -/
lemma systematicKey2_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin k ⊕ Fin m → ZMod 2)) : systematicKey2 A e = fun ω ↦
      swEstimate e (systematicParityCheckMatrix A) (termObs 1 ω ∘ finSumFinEquiv)
        (systematicSyndrome A ω) ∘ Sum.inl := by funext _; rw [systematicKey2]
/-- Pointwise evaluation of `systematicKey2`. -/
theorem systematicKey2_apply {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin k ⊕ Fin m → ZMod 2)) (ω : Fin (k + m) → Fin 2 → ZMod 2) :
    systematicKey2 A e ω = swEstimate e (systematicParityCheckMatrix A)
      (termObs 1 ω ∘ finSumFinEquiv) (systematicSyndrome A ω) ∘ Sum.inl := by rw [systematicKey2]
private lemma systematicKey1_stats {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let p₀ := iidSourceLaw (modelOneSourcePMF p hp0 hp1) (k + m)
    let K := systematicKey1 (k := k) (m := m); let F := systematicSyndrome A
    p₀.map K = PMF.uniformFintype (Fin k → ZMod 2) ∧
      bitEntropyRV K p₀.toMeasure = Real.logb 2 (Fintype.card (Fin k → ZMod 2)) ∧
      K ⟂ᵢ[p₀.toMeasure] F ∧ bitMutualInfoRV K F p₀.toMeasure = 0 := by
  have h := key_stats_of_equiv p hp0 hp1 (systematicParityCheckMatrix A)
    (modifiedStandardArrayEquiv A) (fun _ ↦ by simp) sumBlockEquiv
    (sumBlockEquiv_iidSourceLaw p hp0 hp1)
  rwa [← (by ext _ _; simp [sumBlockEquiv, finSumFinEquiv_apply_left] : systematicKey1 (k := k)
      (m := m) = fun ω ↦ ((modifiedStandardArrayEquiv A).symm fun t ↦ sumBlockEquiv ω t 0).2),
    ← (by ext ω _; simp [sumBlockEquiv, Function.comp_def] : systematicSyndrome A = fun ω ↦
      systematicParityCheckMatrix A *ᵥ fun t ↦ sumBlockEquiv ω t 0)] at h
/-- Systematic `K₁` is uniformly distributed on `Fin k → ZMod 2`. -/
theorem map_systematicKey1_eq_uniformFintype {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (iidSourceLaw (modelOneSourcePMF p hp0 hp1)
      (k + m)).map (systematicKey1 (k := k) (m := m)) = PMF.uniformFintype (Fin k → ZMod 2) :=
  (systematicKey1_stats A p hp0 hp1).1
/-- Base-2 entropy of systematic `K₁` equals `k`. -/
theorem bitEntropyRV_systematicKey1 {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bitEntropyRV (systematicKey1 (k := k) (m := m))
      (iidSourceLaw (modelOneSourcePMF p hp0 hp1) (k + m)).toMeasure = (k : ℝ) := by
  rw [(systematicKey1_stats A p hp0 hp1).2.1, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← Fintype.card_fin (2 ^ k), logb_card_fin_pow]
/-- Systematic `K₁` is independent of the public syndrome `F`. -/
theorem indepFun_systematicKey1_syndrome {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : systematicKey1 (k := k) (m := m) ⟂ᵢ[(iidSourceLaw
      (modelOneSourcePMF p hp0 hp1) (k + m)).toMeasure] systematicSyndrome A :=
  (systematicKey1_stats A p hp0 hp1).2.2.1
/-- Zero secrecy leakage for systematic key: $I_2(K_1 \wedge \mathbf{F}) = 0$. -/
theorem bitMutualInfoRV_systematicKey1_syndrome {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bitMutualInfoRV (systematicKey1 (k := k) (m := m))
      (systematicSyndrome A) (iidSourceLaw (modelOneSourcePMF p hp0 hp1) (k + m)).toMeasure = 0 :=
  (systematicKey1_stats A p hp0 hp1).2.2.2
/-- Systematic key disagreement `Pr{K₁ ≠ K₂}` equals `bscCosetDecodingError`. -/
theorem systematicKey_error_eq_bscCosetDecodingError {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) (ZMod 2)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : (Fin m → ZMod 2) → (Fin k ⊕ Fin m → ZMod 2))
    (he : ∀ s, systematicParityCheckMatrix A *ᵥ e s = s ∧
      (systematicParityCheckMatrix A).checkedBy.IsCosetLeader (e s)) :
    let Pₙ := (iidSourceLaw (modelOneSourcePMF p hp0 hp1) (k + m)).toMeasure
    Pₙ.real {ω | systematicKey1 ω ≠ systematicKey2 A e ω} =
      bscCosetDecodingError (systematicParityCheckMatrix A).checkedBy p := by
  intro Pₙ
  have hiff (ω) : systematicKey1 ω = systematicKey2 A e ω ↔ swEstimate e
      (systematicParityCheckMatrix A) (termObs 1 ω ∘ finSumFinEquiv)
        (systematicSyndrome A ω) = termObs 0 ω ∘ finSumFinEquiv :=
    ⟨fun h ↦ (modifiedStandardArrayEquiv A).symm.injective (Prod.ext (by
        simp only [modifiedStandardArrayEquiv_symm_apply]
        exact mulVec_swEstimate (fun s ↦ (he s).1) _ _) (by
        simp only [modifiedStandardArrayEquiv_symm_apply]; ext i
        simpa [systematicKey1_apply, systematicKey2_apply, finSumFinEquiv_apply_left] using
          (congrFun h i).symm)), fun h ↦ by
      ext i; simpa [systematicKey1_apply, systematicKey2_apply, finSumFinEquiv_apply_left] using
        (congrFun h (Sum.inl i)).symm⟩
  rw [show {ω | systematicKey1 ω ≠ systematicKey2 A e ω} = sumBlockEquiv ⁻¹'
      {η : Fin k ⊕ Fin m → Fin 2 → ZMod 2 | swEstimate e (systematicParityCheckMatrix A)
        (fun t ↦ η t 1) (systematicParityCheckMatrix A *ᵥ fun t ↦ η t 0) ≠ fun t ↦ η t 0} by
      ext ω; simp [hiff, sumBlockEquiv, systematicSyndrome_apply, Function.comp_def],
    Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete, sumBlockEquiv_iidSourceLaw, ← Measure.real_def]
  exact error_prob_of_pi_cosetLeader p hp0 hp1 (systematicParityCheckMatrix A) e he

end Papers.arxiv_1008_2122
end
