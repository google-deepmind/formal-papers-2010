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

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model 4: Source Distribution, Additive Representation, and PK Capacity

Formalization of the Model 4 single-letter binary triple distribution `(26)`, its additive
decomposition `(27)` `(X₃, X₂ - X₃, X₁ - (X₂ + X₃)) ~ Unif(ZMod 2) × Bern(q) × Bern(p)`,
marginals `(X₂, X₃)` and `(X₁, X₃)`, PK capacity `I₂(X₁ ∧ X₂ | X₃) = h(p + q - 2pq) - h(p)`,
and the general additive-channel predicate `IsModelFourAdditiveSource` (`paper-final.tex:937-939`).

## Main declarations

- `Papers.arxiv_1008_2122.modelFourPMF`, `Papers.arxiv_1008_2122.tripleEquivFinThree`,
  `Papers.arxiv_1008_2122.modelFourSourcePMF`, `Papers.arxiv_1008_2122.modelFourPMF_entries`
- `Papers.arxiv_1008_2122.modelFourPMF_eq_prod`,
  `Papers.arxiv_1008_2122.modelFourSourcePMF_marginal_23`,
  `Papers.arxiv_1008_2122.modelFourSourcePMF_eq_prod_add`,
  `Papers.arxiv_1008_2122.modelFourSourcePMF_marginal_13`
- `Papers.arxiv_1008_2122.bitCondMutualInfoRV_modelFourSourcePMF`,
  `Papers.arxiv_1008_2122.bitCondMutualInfoRV_modelFourPMF`,
  `Papers.arxiv_1008_2122.bitCondMutualInfoRV_modelFourSourcePMF_pos`,
  `Papers.arxiv_1008_2122.bitCondMutualInfoRV_modelFourSourcePMF_lt_one`
- `Papers.arxiv_1008_2122.IsModelFourAdditiveSource`,
  `Papers.arxiv_1008_2122.forall_pos_marginal13_of_isModelFourAdditiveSource`,
  `Papers.arxiv_1008_2122.isModelFourAdditiveSource_modelFourSourcePMF`,
  `Papers.arxiv_1008_2122.bitCondMutualInfoRV_eq_bitCondEntropyPMF_sub`,
  `Papers.arxiv_1008_2122.bitCondMutualInfoRV_lt_one_of_isModelFourAdditiveSource`
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory TauCeti

/-! ### Private PMF and entropy helpers -/

private lemma zmod2_sum_univ {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma half_eq_ofReal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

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

private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  rw [show (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β from rfl, ← PMF.map_comp,
    show (p.prod q).map (Equiv.prodComm α β) = q.prod p by
      ext ⟨_, _⟩; rw [pmf_map_equiv_apply]; simp [PMF.prod_apply, mul_comm], pmf_prod_map_fst]

private lemma pmf_prod_map_prod_map {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.map_apply, tsum_prod', PMF.prod_apply, PMF.map_apply, PMF.map_apply]
  simp_rw [Prod.map_apply, Prod.mk.injEq, PMF.prod_apply]
  calc ∑' (a : α) (b : β), (if c = f a ∧ d = g b then p a * q b else 0)
      = ∑' a : α, ∑' b : β, (if c = f a then p a else 0) * (if d = g b then q b else 0) :=
        tsum_congr fun a ↦ tsum_congr fun b ↦ by
          by_cases ha : c = f a <;> by_cases hb : d = g b <;> simp [ha, hb]
    _ = ∑' a : α, (if c = f a then p a else 0) * (∑' b : β, if d = g b then q b else 0) :=
        tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    _ = (∑' a : α, if c = f a then p a else 0) * (∑' b : β, if d = g b then q b else 0) :=
        ENNReal.tsum_mul_right

private lemma pmfBitEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (Q₁ : PMF α) (Q₂ : PMF β) :
    pmfBitEntropy (Q₁.prod Q₂) = pmfBitEntropy Q₁ + pmfBitEntropy Q₂ := by
  rw [pmfBitEntropy_eq_div_log_two, pmfBitEntropy_eq_div_log_two,
    pmfBitEntropy_eq_div_log_two, ← add_div]
  congr 1
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type]
  simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib]
  have hL : (∑ a : α, ∑ b : β, (Q₂ b).toReal * Real.negMulLog (Q₁ a).toReal) =
      ∑ a : α, Real.negMulLog (Q₁ a).toReal := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hR : (∑ a : α, ∑ b : β, (Q₁ a).toReal * Real.negMulLog (Q₂ b).toReal) =
      ∑ b : β, Real.negMulLog (Q₂ b).toReal := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hL, hR]

private lemma pmfBitEntropy_modelOneNoisePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfBitEntropy (modelOneNoisePMF p hp0 hp1) = bitBinaryEntropy p := by
  have htr0 : (modelOneNoisePMF p hp0 hp1 0).toReal = 1 - p := by
    simp only [modelOneNoisePMF_apply, ↓reduceIte, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have htr1 : (modelOneNoisePMF p hp0 hp1 1).toReal = p := by
    simp only [modelOneNoisePMF_apply, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte,
      ENNReal.toReal_ofReal hp0]
  rw [pmfBitEntropy_eq_div_log_two, pmfShannonEntropyReal_def, zmod2_sum_univ, htr0, htr1,
    bitBinaryEntropy_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv : x.val = 0 ∨ x.val = 1 := by
    have hlt := ZMod.val_lt x
    omega
  rcases hv with h | h <;> [left; right] <;>
    exact ZMod.val_injective 2 (by simp [h, show (1 : ZMod 2).val = 1 by decide])

private lemma bitCondMutualInfoRV_eq_sub_of_prod {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₀ : PMF (Fin 3 → ZMod 2))
    (hprod : (P₀.map fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
      (P₀.map fun x ↦ (x 1, x 2)).prod (modelOneNoisePMF p hp0 hp1)) :
    bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure =
      bitCondEntropyPMF (P₀.map fun x ↦ (x 0, x 2)) - bitBinaryEntropy p := by
  let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
  let P₂₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 1, x 2))
  have hm0 : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 0) := Measurable.of_discrete
  have hm1 : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 1) := Measurable.of_discrete
  have hm2 : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 2) := Measurable.of_discrete
  have h13 : bitCondEntropyRV (fun x : Fin 3 → ZMod 2 ↦ x 0) (fun x ↦ x 2) P₀.toMeasure =
      bitCondEntropyPMF P₁₃ := by
    have hadd := bitEntropyRV_prod_eq_right hm0.aemeasurable hm2.aemeasurable
      (P := P₀.toMeasure)
    rw [bitEntropyRV_pmf_map P₀ (hm0.prodMk hm2), bitEntropyRV_pmf_map P₀ hm2] at hadd
    have hsnd : P₁₃.map Prod.snd = P₀.map (fun x ↦ x 2) := by rw [PMF.map_comp]; rfl
    rw [bitCondEntropyPMF_def, hsnd]; linarith
  have h123 : bitCondEntropyRV (fun x : Fin 3 → ZMod 2 ↦ x 0) (fun x ↦ (x 1, x 2)) P₀.toMeasure =
      bitBinaryEntropy p := by
    let e : (ZMod 2 × ZMod 2) × ZMod 2 ≃ ZMod 2 × (ZMod 2 × ZMod 2) :=
      ⟨fun z ↦ (z.1.1 + z.1.2 + z.2, z.1), fun w ↦ (w.2, w.1 - (w.2.1 + w.2.2)),
        fun ⟨⟨a, b⟩, c⟩ ↦ by ext <;> simp,
        fun ⟨a, ⟨b, c⟩⟩ ↦ by ext <;> simp⟩
    have hcomp : (fun x : Fin 3 → ZMod 2 ↦ (x 0, (x 1, x 2))) =
        e ∘ fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2)) := by
      ext x <;> simp [e]
    have hjoint : bitEntropyRV (fun x : Fin 3 → ZMod 2 ↦ (x 0, (x 1, x 2))) P₀.toMeasure =
        pmfBitEntropy P₂₃ + bitBinaryEntropy p := by
      rw [bitEntropyRV_pmf_map P₀ (hm0.prodMk (hm1.prodMk hm2)), hcomp, ← PMF.map_comp,
        pmfBitEntropy_map_of_injective _ e.injective, hprod, pmfBitEntropy_prod,
        pmfBitEntropy_modelOneNoisePMF p hp0 hp1]
    have hadd := bitEntropyRV_prod_eq_right hm0.aemeasurable
      (hm1.prodMk hm2).aemeasurable (P := P₀.toMeasure)
    rw [hjoint, bitEntropyRV_pmf_map P₀ (hm1.prodMk hm2)] at hadd
    linarith
  rw [bitCondMutualInfoRV_def,
    condMutualInfoRVReal_eq_cond_sub hm0.aemeasurable hm1.aemeasurable hm2.aemeasurable,
    sub_div, ← bitCondEntropyRV_def, ← bitCondEntropyRV_def, h13, h123]

/-! ### 1. Model 4 single-letter distribution, additive decomposition, and PK capacity -/

section ModelFourPMF

private lemma zmod2_triple_sum_eq_one (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ x : ZMod 2 × ZMod 2 × ZMod 2, ENNReal.ofReal ((1 / 2 : ℝ) *
      (if x.2.1 = x.2.2 then 1 - q else q) * (if x.1 = x.2.1 + x.2.2 then 1 - p else p)) = 1 := by
  have hnn (x₁ x₂ x₃ : ZMod 2) : 0 ≤ (1 / 2 : ℝ) *
      (if x₂ = x₃ then 1 - q else q) * (if x₁ = x₂ + x₃ then 1 - p else p) := by
    split_ifs <;> nlinarith
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x.1 x.2.1 x.2.2]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, zmod2_sum_univ]
  have ha00 : (0 : ZMod 2) + 0 = 0 := by decide
  have ha01 : (0 : ZMod 2) + 1 = 1 := by decide
  have ha10 : (1 : ZMod 2) + 0 = 1 := by decide
  have ha11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [ha00, ha01, ha10, ha11, ↓reduceIte, h01, h10]
  ring_nf; exact ENNReal.ofReal_one

/-- Single-letter joint PMF of Model 4 on `ZMod 2 × ZMod 2 × ZMod 2` for `p, q ∈ [0, 1]`. -/
def modelFourPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (ZMod 2 × ZMod 2 × ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦
    ENNReal.ofReal ((1 / 2 : ℝ) * (if x.2.1 = x.2.2 then 1 - q else q) *
      (if x.1 = x.2.1 + x.2.2 then 1 - p else p)))
    (zmod2_triple_sum_eq_one p q hp0 hp1 hq0 hq1)

/-- Definitional unfolding of `modelFourPMF`. -/
lemma modelFourPMF_def (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : ZMod 2 × ZMod 2 × ZMod 2) :
    modelFourPMF p q hp0 hp1 hq0 hq1 x =
      ENNReal.ofReal ((1 / 2 : ℝ) * (if x.2.1 = x.2.2 then 1 - q else q) *
        (if x.1 = x.2.1 + x.2.2 then 1 - p else p)) := by
  rw [modelFourPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `modelFourPMF`. -/
@[simp] theorem modelFourPMF_apply (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ZMod 2 × ZMod 2 × ZMod 2) :
    modelFourPMF p q hp0 hp1 hq0 hq1 x =
      ENNReal.ofReal ((1 / 2 : ℝ) * (if x.2.1 = x.2.2 then 1 - q else q) *
        (if x.1 = x.2.1 + x.2.2 then 1 - p else p)) :=
  modelFourPMF_def p q hp0 hp1 hq0 hq1 x

/-- All 8 pointwise probability entries of `modelFourPMF` match eq. `(26)`. -/
theorem modelFourPMF_entries (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    modelFourPMF p q hp0 hp1 hq0 hq1 (0, 0, 0) = ENNReal.ofReal ((1 - p) * (1 - q) / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (0, 1, 1) = ENNReal.ofReal ((1 - p) * (1 - q) / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (0, 0, 1) = ENNReal.ofReal (p * q / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (0, 1, 0) = ENNReal.ofReal (p * q / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (1, 0, 0) = ENNReal.ofReal (p * (1 - q) / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (1, 1, 1) = ENNReal.ofReal (p * (1 - q) / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (1, 0, 1) = ENNReal.ofReal (q * (1 - p) / 2) ∧
    modelFourPMF p q hp0 hp1 hq0 hq1 (1, 1, 0) = ENNReal.ofReal (q * (1 - p) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [modelFourPMF_apply]
      congr 1
      have h0 : (0 : ZMod 2) + 0 = 0 := by decide
      have h1 : (0 : ZMod 2) + 1 = 1 := by decide
      have h2 : (1 : ZMod 2) + 0 = 1 := by decide
      have h3 : (1 : ZMod 2) + 1 = 0 := by decide
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h0, h1, h2, h3, ↓reduceIte, h01, h10]
      ring

/-- Equivalence between `ZMod 2 × ZMod 2 × ZMod 2` and `Fin 3 → ZMod 2`. -/
def tripleEquivFinThree : ZMod 2 × ZMod 2 × ZMod 2 ≃ (Fin 3 → ZMod 2) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Forward evaluation of `tripleEquivFinThree`. -/
@[simp] theorem tripleEquivFinThree_apply (x : ZMod 2 × ZMod 2 × ZMod 2) :
    tripleEquivFinThree x = ![x.1, x.2.1, x.2.2] := by
  rw [tripleEquivFinThree]; rfl

/-- Inverse evaluation of `tripleEquivFinThree`. -/
@[simp] theorem tripleEquivFinThree_symm_apply (f : Fin 3 → ZMod 2) :
    tripleEquivFinThree.symm f = (f 0, f 1, f 2) := by
  rw [tripleEquivFinThree]; rfl

/-- Model 4 single-letter source law packaged as `PMF (Fin 3 → ZMod 2)` for `iidSourceLaw`. -/
def modelFourSourcePMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (Fin 3 → ZMod 2) :=
  (modelFourPMF p q hp0 hp1 hq0 hq1).map tripleEquivFinThree

/-- Definitional unfolding of `modelFourSourcePMF`. -/
lemma modelFourSourcePMF_def (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    modelFourSourcePMF p q hp0 hp1 hq0 hq1 =
      (modelFourPMF p q hp0 hp1 hq0 hq1).map tripleEquivFinThree := by
  rw [modelFourSourcePMF]

/-- Pointwise evaluation of `modelFourSourcePMF`. -/
@[simp] theorem modelFourSourcePMF_apply (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Fin 3 → ZMod 2) :
    modelFourSourcePMF p q hp0 hp1 hq0 hq1 x =
      modelFourPMF p q hp0 hp1 hq0 hq1 (x 0, x 1, x 2) := by
  rw [modelFourSourcePMF_def, pmf_map_equiv_apply, tripleEquivFinThree_symm_apply]

/-- Additive decomposition `(27)`: `(X₃, X₂ - X₃, X₁ - (X₂ + X₃))` is distributed as
`Unif(ZMod 2) × Bern(q) × Bern(p)`. -/
theorem modelFourPMF_eq_prod (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelFourPMF p q hp0 hp1 hq0 hq1).map
        (fun x ↦ (x.2.2, (x.2.1 - x.2.2, x.1 - (x.2.1 + x.2.2)))) =
      (PMF.uniformFintype (ZMod 2)).prod
        ((modelOneNoisePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1)) := by
  let φ : ZMod 2 × ZMod 2 × ZMod 2 ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun x ↦ (x.2.2, (x.2.1 - x.2.2, x.1 - (x.2.1 + x.2.2)))
      invFun := fun y ↦ (y.1 + y.2.1 + y.1 + y.2.2, (y.1 + y.2.1, y.1))
      left_inv := fun ⟨x₁, x₂, x₃⟩ ↦ by ext <;> dsimp only <;> ring
      right_inv := fun ⟨a, b, c⟩ ↦ by ext <;> dsimp only <;> ring }
  ext ⟨a, b, c⟩
  change ((modelFourPMF p q hp0 hp1 hq0 hq1).map φ) (a, b, c) = _
  rw [pmf_map_equiv_apply, modelFourPMF_apply, PMF.prod_apply, PMF.prod_apply,
    PMF.uniformFintype_apply, modelOneNoisePMF_apply, modelOneNoisePMF_apply,
    ZMod.card, Nat.cast_ofNat, half_eq_ofReal,
    ← ENNReal.ofReal_mul (by split_ifs <;> linarith),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  dsimp only [φ]
  have h1 : (a + b = a) ↔ b = 0 := ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h]⟩
  have h2 : (a + b + a + c = a + b + a) ↔ c = 0 :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [h]⟩
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    simp [h1, h2, show (1 : ZMod 2) ≠ 0 by decide] <;> ring

/-- The marginal of `(X₂, X₃)` in Model 4 is `modelOnePMF q`. -/
theorem modelFourSourcePMF_marginal_23 (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ (x 1, x 2)) =
      modelOnePMF q hq0 hq1 := by
  have h1 := congrArg (PMF.map fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1 + y.2.1, y.1))
    (modelFourPMF_eq_prod p q hp0 hp1 hq0 hq1)
  rw [PMF.map_comp] at h1
  have hleft : (modelFourPMF p q hp0 hp1 hq0 hq1).map
      ((fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1 + y.2.1, y.1)) ∘
        fun x ↦ (x.2.2, (x.2.1 - x.2.2, x.1 - (x.2.1 + x.2.2)))) =
      (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ (x 1, x 2)) := by
    rw [modelFourSourcePMF_def, PMF.map_comp]
    congr 1; ext x <;> simp [Function.comp_apply]
  have hright : ((PMF.uniformFintype (ZMod 2)).prod
      ((modelOneNoisePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1))).map
      (fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1 + y.2.1, y.1)) = modelOnePMF q hq0 hq1 := by
    rw [← modelOnePMF_eq_map_add q hq0 hq1,
      show (fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1 + y.2.1, y.1)) =
        (fun xv : ZMod 2 × ZMod 2 ↦ (xv.1 + xv.2, xv.1)) ∘
          (fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1, y.2.1)) from rfl,
      ← PMF.map_comp]
    congr 1
    rw [show (fun y : ZMod 2 × ZMod 2 × ZMod 2 ↦ (y.1, y.2.1)) = Prod.map id Prod.fst from rfl,
      pmf_prod_map_prod_map, PMF.map_id, pmf_prod_map_fst]
  exact hleft.symm.trans (h1.trans hright)

/-- Additive noise factorization `(27)` on `Fin 3 → ZMod 2`: `((X₂, X₃), X₁ - (X₂ + X₃))` has
law `(modelOnePMF q).prod (modelOneNoisePMF p)`. -/
theorem modelFourSourcePMF_eq_prod_add (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map
        (fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
      (modelOnePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1) := by
  let ψ : (ZMod 2 × ZMod 2 × ZMod 2) ≃ ((ZMod 2 × ZMod 2) × ZMod 2) :=
    ⟨fun y ↦ ((y.1 + y.2.1, y.1), y.2.2), fun z ↦ (z.1.2, (z.1.1 - z.1.2, z.2)),
      fun ⟨a, b, c⟩ ↦ by ext <;> simp, fun ⟨⟨a, b⟩, c⟩ ↦ by ext <;> simp⟩
  have h1 := congrArg (PMF.map ψ) (modelFourPMF_eq_prod p q hp0 hp1 hq0 hq1)
  rw [PMF.map_comp] at h1
  have hleft : (modelFourPMF p q hp0 hp1 hq0 hq1).map
      (ψ ∘ fun x ↦ (x.2.2, (x.2.1 - x.2.2, x.1 - (x.2.1 + x.2.2)))) =
      (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map
        (fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) := by
    rw [modelFourSourcePMF_def, PMF.map_comp]
    congr 1; ext x <;> simp [ψ]
  have hright : ((PMF.uniformFintype (ZMod 2)).prod
      ((modelOneNoisePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1))).map ψ =
      (modelOnePMF q hq0 hq1).prod (modelOneNoisePMF p hp0 hp1) := by
    ext ⟨⟨x₂, x₃⟩, v⟩
    rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.prod_apply, PMF.prod_apply,
      modelOnePMF_apply, PMF.uniformFintype_apply, modelOneNoisePMF_apply,
      ZMod.card, Nat.cast_ofNat, half_eq_ofReal, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    by_cases h23 : x₂ = x₃
    · simp [ψ, h23]
    · simp [ψ, h23, sub_eq_zero]
  exact hleft.symm.trans (h1.trans hright)

/-- Bounds on the effective crossover parameter `p + q - 2 * p * q`. -/
theorem modelFour_effectiveCrossover_bounds {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ p + q - 2 * p * q ∧ p + q - 2 * p * q ≤ 1 := by
  constructor <;> nlinarith

/-- Strict crossover bounds `p < p + q - 2 * p * q < 1 - p` for `0 < p < 1 / 2` and `0 < q < 1`. -/
theorem modelFour_effectiveCrossover_strictBounds {p q : ℝ} (_hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    p < p + q - 2 * p * q ∧ p + q - 2 * p * q < 1 - p := by
  constructor <;> nlinarith

/-- In Model 4, `(X₁, X₃)` has product law `Bern(p + q - 2pq) × Unif(ZMod 2)`. -/
theorem modelFourSourcePMF_marginal_13 (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map (fun x ↦ (x 0, x 2)) =
      (modelOneNoisePMF (p + q - 2 * p * q)
        (modelFour_effectiveCrossover_bounds hp0 hp1 hq0 hq1).1
        (modelFour_effectiveCrossover_bounds hp0 hp1 hq0 hq1).2).prod
        (PMF.uniformFintype (ZMod 2)) := by
  ext ⟨x₁, x₃⟩
  rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp tripleEquivFinThree]
  have hidx : ∀ (a b c : ZMod 2),
      ((tripleEquivFinThree (a, b, c) 0, tripleEquivFinThree (a, b, c) 2) = (a, c)) :=
    fun _ _ _ ↦ rfl
  have hval : ∀ (a b c : ZMod 2),
      modelFourSourcePMF p q hp0 hp1 hq0 hq1 (tripleEquivFinThree (a, b, c)) =
        modelFourPMF p q hp0 hp1 hq0 hq1 (a, b, c) :=
    fun a b c ↦ by simp
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hidx, hval, zmod2_sum_univ]
  rw [PMF.prod_apply, modelOneNoisePMF_apply, PMF.uniformFintype_apply, ZMod.card,
    Nat.cast_ofNat, half_eq_ofReal, ← ENNReal.ofReal_mul (by split_ifs <;> nlinarith)]
  have ha00 : (0 : ZMod 2) + 0 = 0 := by decide
  have ha01 : (0 : ZMod 2) + 1 = 1 := by decide
  have ha10 : (1 : ZMod 2) + 0 = 1 := by decide
  have ha11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x₃ with rfl | rfl <;>
    · simp only [Prod.mk.injEq, ha00, ha01, ha10, ha11, h01, h10, and_true, and_false,
        ↓reduceIte, zero_add, add_zero, modelFourPMF_apply]
      rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
      congr 1; ring

/-- Conditional mutual information of `modelFourSourcePMF` equals
`bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p`. -/
theorem bitCondMutualInfoRV_modelFourSourcePMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2)
        (modelFourSourcePMF p q hp0 hp1 hq0 hq1).toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p := by
  have hprod : (modelFourSourcePMF p q hp0 hp1 hq0 hq1).map
        (fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
      ((modelFourSourcePMF p q hp0 hp1 hq0 hq1).map fun x ↦ (x 1, x 2)).prod
        (modelOneNoisePMF p hp0 hp1) := by
    rw [modelFourSourcePMF_marginal_23]
    exact modelFourSourcePMF_eq_prod_add p q hp0 hp1 hq0 hq1
  rw [bitCondMutualInfoRV_eq_sub_of_prod hp0 hp1 (modelFourSourcePMF p q hp0 hp1 hq0 hq1) hprod,
    modelFourSourcePMF_marginal_13, bitCondEntropyPMF_def, pmf_prod_map_snd,
    pmfBitEntropy_prod, pmfBitEntropy_modelOneNoisePMF]
  ring

/-- Conditional mutual information of `modelFourPMF` equals
`bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p`. -/
theorem bitCondMutualInfoRV_modelFourPMF (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bitCondMutualInfoRV (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.1)
        (fun x ↦ x.2.1) (fun x ↦ x.2.2) (modelFourPMF p q hp0 hp1 hq0 hq1).toMeasure =
      bitBinaryEntropy (p + q - 2 * p * q) - bitBinaryEntropy p := by
  rw [← bitCondMutualInfoRV_modelFourSourcePMF p q hp0 hp1 hq0 hq1]
  let P₀ := modelFourPMF p q hp0 hp1 hq0 hq1
  let P₁ := modelFourSourcePMF p q hp0 hp1 hq0 hq1
  have hP₁ : P₁ = P₀.map tripleEquivFinThree := modelFourSourcePMF_def p q hp0 hp1 hq0 hq1
  have hc0 {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
      (f : (Fin 3 → ZMod 2) → β) :
      bitEntropyRV f P₁.toMeasure =
        bitEntropyRV (f ∘ tripleEquivFinThree) P₀.toMeasure := by
    rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, hP₁, PMF.map_comp,
      bitEntropyRV_pmf_map _ Measurable.of_discrete]
  have hm0 : Measurable (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.1) := Measurable.of_discrete
  have hm1 : Measurable (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.2.1) := Measurable.of_discrete
  have hm2 : Measurable (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.2.2) := Measurable.of_discrete
  have hm0' : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 0) := Measurable.of_discrete
  have hm1' : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 1) := Measurable.of_discrete
  have hm2' : Measurable (fun x : Fin 3 → ZMod 2 ↦ x 2) := Measurable.of_discrete
  rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def,
    condMutualInfoRVReal_eq_cond_sub hm0.aemeasurable hm1.aemeasurable hm2.aemeasurable,
    condMutualInfoRVReal_eq_cond_sub hm0'.aemeasurable hm1'.aemeasurable hm2'.aemeasurable]
  congr 1
  have hs0 : shannonEntropyRVReal (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ (x.1, x.2.2)) P₀.toMeasure =
      shannonEntropyRVReal (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2)) P₁.toMeasure := by
    have := hc0 (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
    simp only [bitEntropyRV_def, div_left_inj₀ (Real.log_pos one_lt_two).ne'] at this
    rw [this]; rfl
  have hs1 : shannonEntropyRVReal (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ x.2.2) P₀.toMeasure =
      shannonEntropyRVReal (fun x : Fin 3 → ZMod 2 ↦ x 2) P₁.toMeasure := by
    have := hc0 (fun x : Fin 3 → ZMod 2 ↦ x 2)
    simp only [bitEntropyRV_def, div_left_inj₀ (Real.log_pos one_lt_two).ne'] at this
    rw [this]; rfl
  have hs2 : shannonEntropyRVReal (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ (x.1, (x.2.1, x.2.2)))
      P₀.toMeasure = shannonEntropyRVReal (fun x : Fin 3 → ZMod 2 ↦ (x 0, (x 1, x 2)))
      P₁.toMeasure := by
    have := hc0 (fun x : Fin 3 → ZMod 2 ↦ (x 0, (x 1, x 2)))
    simp only [bitEntropyRV_def, div_left_inj₀ (Real.log_pos one_lt_two).ne'] at this
    rw [this]; rfl
  have hs3 : shannonEntropyRVReal (fun x : ZMod 2 × ZMod 2 × ZMod 2 ↦ (x.2.1, x.2.2))
      P₀.toMeasure = shannonEntropyRVReal (fun x : Fin 3 → ZMod 2 ↦ (x 1, x 2)) P₁.toMeasure := by
    have := hc0 (fun x : Fin 3 → ZMod 2 ↦ (x 1, x 2))
    simp only [bitEntropyRV_def, div_left_inj₀ (Real.log_pos one_lt_two).ne'] at this
    rw [this]; rfl
  have ha1 := shannonEntropyRVReal_prod_eq_right hm0.aemeasurable hm2.aemeasurable
    (P := P₀.toMeasure)
  have ha2 := shannonEntropyRVReal_prod_eq_right hm0'.aemeasurable hm2'.aemeasurable
    (P := P₁.toMeasure)
  have hb1 := shannonEntropyRVReal_prod_eq_right hm0.aemeasurable
    (hm1.prodMk hm2).aemeasurable (P := P₀.toMeasure)
  have hb2 := shannonEntropyRVReal_prod_eq_right hm0'.aemeasurable
    (hm1'.prodMk hm2').aemeasurable (P := P₁.toMeasure)
  linarith

/-- Strict positivity of Model 4 PK capacity for `0 < p < 1 / 2` and `0 < q < 1`. -/
theorem bitCondMutualInfoRV_modelFourSourcePMF_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2)
        (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le).toMeasure := by
  rw [bitCondMutualInfoRV_modelFourSourcePMF]
  obtain ⟨hlo, hhi⟩ := modelFour_effectiveCrossover_strictBounds hp0 hp1 hq0 hq1
  set r := p + q - 2 * p * q
  have hlt : bitBinaryEntropy p < bitBinaryEntropy r := by
    by_cases hr : r ≤ 1 / 2
    · exact bitBinaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨by linarith, hr⟩ hlo
    · rw [← bitBinaryEntropy_symm r]
      exact bitBinaryEntropy_strictMonoOn ⟨hp0.le, hp1.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- Strict upper bound `< 1` on Model 4 PK capacity for `0 < p < 1 / 2` and `0 < q < 1`. -/
theorem bitCondMutualInfoRV_modelFourSourcePMF_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2)
        (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le).toMeasure < 1 := by
  rw [bitCondMutualInfoRV_modelFourSourcePMF]
  have hb := modelFour_effectiveCrossover_bounds hp0.le (by linarith) hq0.le hq1.le
  have h1 := bitBinaryEntropy_le_one hb.1 hb.2
  have h2 := bitBinaryEntropy_pos hp0 (by linarith)
  linarith

end ModelFourPMF

/-! ### 2. General Remark additive-channel predicate -/

section AdditiveSource

/-- General additive-channel predicate for Model 4 (`paper-final.tex:937-939` Remark):
`X₁ = X₂ + X₃ + V` with `V ~ Bern(p)` (`0 < p < 1 / 2`) independent of `(X₂, X₃)`,
full support on `X₃`, and `0 < I₂(X₁ ∧ X₂ | X₃)`. -/
def IsModelFourAdditiveSource (p : ℝ) (P₀ : PMF (Fin 3 → ZMod 2)) : Prop :=
  ∃ (hp0 : 0 < p) (hp1 : p < 1 / 2),
    (P₀.map fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
      (P₀.map fun x ↦ (x 1, x 2)).prod (modelOneNoisePMF p hp0.le (by linarith)) ∧
    (∀ x₃ : ZMod 2, 0 < (P₀.map fun x ↦ x 2) x₃) ∧
    0 < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure

/-- Definitional unfolding of `IsModelFourAdditiveSource`. -/
lemma isModelFourAdditiveSource_def (p : ℝ) (P₀ : PMF (Fin 3 → ZMod 2)) :
    IsModelFourAdditiveSource p P₀ =
      (∃ (hp0 : 0 < p) (hp1 : p < 1 / 2),
        (P₀.map fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
          (P₀.map fun x ↦ (x 1, x 2)).prod (modelOneNoisePMF p hp0.le (by linarith)) ∧
        (∀ x₃ : ZMod 2, 0 < (P₀.map fun x ↦ x 2) x₃) ∧
        0 < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
          (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) := by
  rw [IsModelFourAdditiveSource]

/-- Characterization of `IsModelFourAdditiveSource`. -/
@[simp] theorem isModelFourAdditiveSource_iff (p : ℝ) (P₀ : PMF (Fin 3 → ZMod 2)) :
    IsModelFourAdditiveSource p P₀ ↔
      ∃ (hp0 : 0 < p) (hp1 : p < 1 / 2),
        (P₀.map fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
          (P₀.map fun x ↦ (x 1, x 2)).prod (modelOneNoisePMF p hp0.le (by linarith)) ∧
        (∀ x₃ : ZMod 2, 0 < (P₀.map fun x ↦ x 2) x₃) ∧
        0 < bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
          (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure := by
  rw [isModelFourAdditiveSource_def]

/-- Under `IsModelFourAdditiveSource p P₀`, the marginal `(X₁, X₃)` has full support on
`ZMod 2 × ZMod 2`. -/
theorem forall_pos_marginal13_of_isModelFourAdditiveSource {p : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) :
    ∀ z : ZMod 2 × ZMod 2, 0 < (P₀.map fun x ↦ (x 0, x 2)) z := by
  classical
  obtain ⟨hp0, hp1, hprod, hx3, _⟩ := hS
  rintro ⟨x₁, x₃⟩
  have hex : ∃ x₂ : ZMod 2, 0 < (P₀.map fun x ↦ (x 1, x 2)) (x₂, x₃) := by
    by_contra hnone; push Not at hnone
    have h0 : (P₀.map fun x ↦ x 2) x₃ = 0 := by
      rw [show (fun x : Fin 3 → ZMod 2 ↦ x 2) = Prod.snd ∘ fun x ↦ (x 1, x 2) from rfl,
        ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha0 : (P₀.map fun x ↦ (x 1, x 2)) (a, x₃) = 0 := nonpos_iff_eq_zero.mp (hnone a)
      rw [zmod2_sum_univ]
      rcases zmod2_eq_zero_or_one x₃ with rfl | rfl <;>
        simp [ha0, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    exact (hx3 x₃).ne' h0
  obtain ⟨x₂, hx₂⟩ := hex
  have hv : 0 < modelOneNoisePMF p hp0.le (by linarith) (x₁ - (x₂ + x₃)) := by
    rw [modelOneNoisePMF_apply]
    split_ifs <;> exact ENNReal.ofReal_pos.mpr (by linarith)
  have hp_pos : 0 < P₀ ![x₁, x₂, x₃] := by
    have heq := congrArg (fun q : PMF ((ZMod 2 × ZMod 2) × ZMod 2) ↦ q ((x₂, x₃), x₁ - (x₂ + x₃)))
      hprod
    have hmap : (P₀.map fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) ((x₂, x₃), x₁ - (x₂ + x₃)) =
        P₀ ![x₁, x₂, x₃] := by
      rw [PMF.map_apply, tsum_fintype]
      refine (Finset.sum_eq_single ![x₁, x₂, x₃] ?_ ?_).trans (by simp)
      · intro y _ hy
        split_ifs with heq'
        · exfalso; apply hy; ext i; fin_cases i
          · have h1 := congrArg (fun p ↦ p.1.1) heq'
            have h2 := congrArg (fun p ↦ p.1.2) heq'
            have h3 := congrArg Prod.snd heq'
            dsimp at h1 h2 h3
            have hy0 : y 0 = (y 0 - (y 1 + y 2)) + (y 1 + y 2) := by ring
            have hx0 : x₁ = (x₁ - (x₂ + x₃)) + (x₂ + x₃) := by ring
            change y 0 = x₁
            rw [hy0, hx0, ← h3, ← h1, ← h2]
          · exact (congrArg (fun p ↦ p.1.1) heq').symm
          · exact (congrArg (fun p ↦ p.1.2) heq').symm
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap, PMF.prod_apply] at heq
    rw [heq]
    exact ENNReal.mul_pos hx₂.ne' hv.ne'
  rw [PMF.map_apply, tsum_fintype]
  refine lt_of_lt_of_le hp_pos ?_
  calc P₀ ![x₁, x₂, x₃]
      = ∑ b : Fin 3 → ZMod 2, if b = ![x₁, x₂, x₃] then P₀ ![x₁, x₂, x₃] else 0 := by
          rw [Finset.sum_ite_eq']; simp
    _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by
          split_ifs with h1 h2
          · rw [h1]
          · exact absurd (by subst h1; rfl) h2
          · exact zero_le
          · exact le_rfl

/-- Model 4 satisfies `IsModelFourAdditiveSource p` whenever `0 < p < 1 / 2` and `0 < q < 1`. -/
theorem isModelFourAdditiveSource_modelFourSourcePMF {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    IsModelFourAdditiveSource p (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le) := by
  have hprod : (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le).map
        (fun x ↦ ((x 1, x 2), x 0 - (x 1 + x 2))) =
      ((modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le).map
        fun x ↦ (x 1, x 2)).prod (modelOneNoisePMF p hp0.le (by linarith)) := by
    rw [modelFourSourcePMF_marginal_23]
    exact modelFourSourcePMF_eq_prod_add p q hp0.le (by linarith) hq0.le hq1.le
  refine ⟨hp0, hp1, hprod, fun x₃ ↦ ?_,
    bitCondMutualInfoRV_modelFourSourcePMF_pos hp0 hp1 hq0 hq1⟩
  have hm2 : (modelFourSourcePMF p q hp0.le (by linarith) hq0.le hq1.le).map (fun x ↦ x 2) =
      PMF.uniformFintype (ZMod 2) := by
    rw [show (fun x : Fin 3 → ZMod 2 ↦ x 2) = Prod.snd ∘ fun x ↦ (x 1, x 2) from rfl,
      ← PMF.map_comp, modelFourSourcePMF_marginal_23, modelOnePMF_marginal_snd]
  rw [hm2, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat]
  simp

/-- General conditional-entropy identity for any `IsModelFourAdditiveSource p P₀`:
$I_2(X_1 \wedge X_2 \mid X_3) = H_2(X_1 \mid X_3) - h(p)$. -/
theorem bitCondMutualInfoRV_eq_bitCondEntropyPMF_sub {p : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) :
    bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure =
      bitCondEntropyPMF (P₀.map fun x ↦ (x 0, x 2)) - bitBinaryEntropy p := by
  obtain ⟨hp0, hp1, hprod, _, _⟩ := hS
  exact bitCondMutualInfoRV_eq_sub_of_prod hp0.le (by linarith) P₀ hprod

/-- Every `IsModelFourAdditiveSource p P₀` has $I_2(X_1 \wedge X_2 \mid X_3) < 1$. -/
theorem bitCondMutualInfoRV_lt_one_of_isModelFourAdditiveSource {p : ℝ}
    {P₀ : PMF (Fin 3 → ZMod 2)} (hS : IsModelFourAdditiveSource p P₀) :
    bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
        (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure < 1 := by
  have heq := bitCondMutualInfoRV_eq_bitCondEntropyPMF_sub hS
  obtain ⟨hp0, hp1, _, _, _⟩ := hS
  rw [heq]
  let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
  have hle : bitCondEntropyPMF P₁₃ ≤ 1 := by
    have hadd := bitEntropyRV_prod_eq_right (U := Prod.fst) (V := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable (P := P₁₃.toMeasure)
    rw [show (fun ω : ZMod 2 × ZMod 2 ↦ (ω.1, ω.2)) = id from rfl,
      bitEntropyRV_toMeasure_id, bitEntropyRV_pmf_map _ measurable_snd] at hadd
    have hcond : bitCondEntropyPMF P₁₃ =
        bitCondEntropyRV Prod.fst Prod.snd P₁₃.toMeasure := by
      rw [bitCondEntropyPMF_def]; linarith
    rw [hcond]
    calc
      bitCondEntropyRV Prod.fst Prod.snd P₁₃.toMeasure
        ≤ bitEntropyRV Prod.fst P₁₃.toMeasure :=
          bitCondEntropyRV_le_bitEntropyRV measurable_fst.aemeasurable measurable_snd.aemeasurable
      _ ≤ Real.logb 2 (Fintype.card (ZMod 2)) := bitEntropyRV_le_logb_card _ _
      _ = 1 := by rw [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hp_pos : 0 < bitBinaryEntropy p := bitBinaryEntropy_pos hp0 (by linarith)
  linarith

end AdditiveSource

end Papers.arxiv_1008_2122

end
