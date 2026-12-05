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

public import Papers.arxiv_1008_2122.ModelFour

import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model 4: Conditioned Regular-Subset PK Protocol and Realizability

Formalization of the conditioned regular-subset private key construction for Model 4 and general
additive-channel sources `IsModelFourAdditiveSource p P₀` (`paper-final.tex:855-939`,
`1125-1238`): joint syndrome-and-type key `modelFourTypeKey`, conditioned kept subset
`modelFourKeep`, sample law `modelFourSamplePMF`, key maps `modelFourKey1` and `modelFourKey2`,
1-round public communication `modelFourTranscript`, exponential tail bound
`prob_condTypicalSet_sdiff_keep_lt` on `T_{X₁|X₃,ξ}^n(X₃) \ ℱ(X₃)`, Slepian-Wolf agreement
`modelFour_sw_error_eq_bscCosetDecodingError`, uniformity and zero leakage `modelFourKey1_stats`,
and `IsRealizableEpsPK` soundness `modelFourKey1_isRealizableEpsPK`.

## Main declarations

- `Papers.arxiv_1008_2122.modelFourTypeKey`, `Papers.arxiv_1008_2122.modelFourKeep`,
  `Papers.arxiv_1008_2122.modelFourSamplePMF`, `Papers.arxiv_1008_2122.modelFourKey1`,
  `Papers.arxiv_1008_2122.modelFourKey2`, `Papers.arxiv_1008_2122.modelFourTranscript`
- `Papers.arxiv_1008_2122.prob_condTypicalSet_sdiff_keep_lt`
- `Papers.arxiv_1008_2122.modelFour_sw_error_eq_bscCosetDecodingError`
- `Papers.arxiv_1008_2122.modelFourKey1_stats`
- `Papers.arxiv_1008_2122.modelFourKey1_isRealizableEpsPK`

## Source correspondence

In `paper-final.tex` (`arXiv:1008.2122v1`):
- Section III (`paper-final.tex:855-939`): conditioned regular-subset PK protocol and Thm. 4
  eqs. `(28)`–`(31)`.
- Section IV (`paper-final.tex:1125-1238`): proof of Theorem 4 — exponential bound on
  $T_{X_1|X_3,\xi}^n(\mathbf{X}_3) \setminus \mathcal{F}(\mathbf{X}_3)$, SW decoding error,
  uniformity, and zero mutual information $I_2(K_1 \wedge \mathbf{X}_3, \mathbf{F}) = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal
open Finset Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Private PMF and decoder helpers -/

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

private lemma toMeasure_prod_of_finite {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure :=
  Measure.ext_of_singleton fun ⟨_, _⟩ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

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

universe u in
private abbrev fin3TripleType (α β γ : Type u) : Fin 3 → Type u :=
  Fin.cases α (Fin.cases β fun _ ↦ γ)

/-! ### 1. Conditioned regular-subset PK protocol -/

section PKConstruction

/-- Joint syndrome and `(X₁, X₃)`-type fiber key `(P *ᵥ x₁, counts(x₁, x₃))`. -/
def modelFourTypeKey {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (x₃ x₁ : Fin n → ZMod 2) : (Fin m → ZMod 2) × (ZMod 2 × ZMod 2 → Fin (n + 1)) :=
  (Pmat *ᵥ x₁, fun ab ↦ ⟨(Finset.univ.filter fun t : Fin n ↦ x₁ t = ab.1 ∧ x₃ t = ab.2).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩)

/-- Definitional unfolding of `modelFourTypeKey`. -/
lemma modelFourTypeKey_def {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (x₃ : Fin n → ZMod 2) :
    modelFourTypeKey Pmat x₃ = fun x₁ ↦ (Pmat *ᵥ x₁, fun ab ↦
      ⟨(Finset.univ.filter fun t : Fin n ↦ x₁ t = ab.1 ∧ x₃ t = ab.2).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩) := by
  funext _; rw [modelFourTypeKey]

/-- Pointwise evaluation of `modelFourTypeKey`. -/
@[simp] theorem modelFourTypeKey_apply {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (x₃ x₁ : Fin n → ZMod 2) :
    modelFourTypeKey Pmat x₃ x₁ = (Pmat *ᵥ x₁, fun ab ↦
      ⟨(Finset.univ.filter fun t : Fin n ↦ x₁ t = ab.1 ∧ x₃ t = ab.2).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩) := by
  rw [modelFourTypeKey]

/-- Conditioned regular subset `ℱ(x₃)` retained inside `weakCondTypicalSet P₁₃ n ξ x₃`. -/
def modelFourKeep (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ) (x₃ : Fin n → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  regularFiberKeep (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ x₃)
    (modelFourTypeKey Pmat x₃) M

/-- Definitional unfolding of `modelFourKeep`. -/
lemma modelFourKeep_def (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ) (x₃ : Fin n → ZMod 2) :
    modelFourKeep P₀ Pmat ξ M x₃ =
      regularFiberKeep (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ x₃)
        (modelFourTypeKey Pmat x₃) M := by
  rw [modelFourKeep]

/-- Membership characterization of `modelFourKeep`. -/
@[simp] theorem mem_modelFourKeep_iff (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ) (x₃ x₁ : Fin n → ZMod 2) :
    x₁ ∈ modelFourKeep P₀ Pmat ξ M x₃ ↔
      x₁ ∈ weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ x₃ ∧
      (regularFiberAssign (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ x₃)
        (modelFourTypeKey Pmat x₃) M x₁).isSome := by
  rw [modelFourKeep_def, mem_regularFiberKeep_iff]

/-- Joint probability space PMF for Model 4 with source block and independent uniform fallbacks
`(u₁, u₂) ∈ Fin M × Fin M`. -/
def modelFourSamplePMF (P₀ : PMF (Fin 3 → ZMod 2)) (n M : ℕ) (hM : 1 ≤ M) :
    PMF ((Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) :=
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  (iidSourceLaw P₀ n).prod ((PMF.uniformFintype (Fin M)).prod (PMF.uniformFintype (Fin M)))

/-- Definitional unfolding of `modelFourSamplePMF`. -/
lemma modelFourSamplePMF_def (P₀ : PMF (Fin 3 → ZMod 2)) (n M : ℕ) (hM : 1 ≤ M) :
    modelFourSamplePMF P₀ n M hM =
      let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      (iidSourceLaw P₀ n).prod
        ((PMF.uniformFintype (Fin M)).prod (PMF.uniformFintype (Fin M))) := by
  rw [modelFourSamplePMF]

/-- Pointwise evaluation of `modelFourSamplePMF`. -/
@[simp] theorem modelFourSamplePMF_apply (P₀ : PMF (Fin 3 → ZMod 2)) (n M : ℕ) (hM : 1 ≤ M)
    (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) :
    modelFourSamplePMF P₀ n M hM ω =
      iidSourceLaw P₀ n ω.1 * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [modelFourSamplePMF_def, PMF.prod_apply, PMF.prod_apply,
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin]

/-- Terminal 1's key `K₁` in Model 4. -/
def modelFourKey1 (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ)
    (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) : Fin M :=
  let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
  (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ (termObs 2 ω.1))
    (modelFourTypeKey Pmat (termObs 2 ω.1)) M (termObs 0 ω.1)).getD ω.2.1

/-- Definitional unfolding of `modelFourKey1`. -/
lemma modelFourKey1_def (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ) :
    modelFourKey1 P₀ Pmat ξ M = fun ω ↦
      (regularFiberAssign (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ (termObs 2 ω.1))
        (modelFourTypeKey Pmat (termObs 2 ω.1)) M (termObs 0 ω.1)).getD ω.2.1 := by
  funext _; rw [modelFourKey1]

/-- Pointwise evaluation of `modelFourKey1`. -/
@[simp] theorem modelFourKey1_apply (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) (M : ℕ)
    (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) :
    modelFourKey1 P₀ Pmat ξ M ω =
      (regularFiberAssign (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ (termObs 2 ω.1))
        (modelFourTypeKey Pmat (termObs 2 ω.1)) M (termObs 0 ω.1)).getD ω.2.1 := by
  rw [modelFourKey1]

/-- Terminal 2's key `K₂` in Model 4 using Wyner SW reconstruction of `X₁` from `(X₂ + X₃,
P *ᵥ X₁)`. -/
def modelFourKey2 (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (ξ : ℝ) (M : ℕ) (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) : Fin M :=
  let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
  let xhat₁ := swEstimate e Pmat (termObs 1 ω.1 + termObs 2 ω.1) (Pmat *ᵥ termObs 0 ω.1)
  (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ (termObs 2 ω.1))
    (modelFourTypeKey Pmat (termObs 2 ω.1)) M xhat₁).getD ω.2.2

/-- Definitional unfolding of `modelFourKey2`. -/
lemma modelFourKey2_def (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (ξ : ℝ) (M : ℕ) :
    modelFourKey2 P₀ e Pmat ξ M = fun ω ↦
      let xhat₁ := swEstimate e Pmat (termObs 1 ω.1 + termObs 2 ω.1) (Pmat *ᵥ termObs 0 ω.1)
      (regularFiberAssign (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ (termObs 2 ω.1))
        (modelFourTypeKey Pmat (termObs 2 ω.1)) M xhat₁).getD ω.2.2 := by
  funext _; rw [modelFourKey2]

/-- Pointwise evaluation of `modelFourKey2`. -/
@[simp] theorem modelFourKey2_apply (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (ξ : ℝ) (M : ℕ) (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) :
    modelFourKey2 P₀ e Pmat ξ M ω =
      (regularFiberAssign (weakCondTypicalSet (P₀.map fun x ↦ (x 0, x 2)) n ξ (termObs 2 ω.1))
        (modelFourTypeKey Pmat (termObs 2 ω.1)) M
        (swEstimate e Pmat (termObs 1 ω.1 + termObs 2 ω.1) (Pmat *ᵥ termObs 0 ω.1))).getD
        ω.2.2 := by
  rw [modelFourKey2]

/-- 1-round public communication transcript for Model 4 (`Terminal 1` sends `P *ᵥ X₁`,
`Terminal 3` reveals `X₃`). -/
def modelFourTranscript {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) {M : ℕ}
    (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) :
    Fin 1 → Fin 3 → (Fin n → ZMod 2) ⊕ (Fin m → ZMod 2) :=
  fun _ i ↦ if i = 0 then Sum.inr (Pmat *ᵥ termObs 0 ω.1) else
    if i = 1 then Sum.inl 0 else Sum.inl (termObs 2 ω.1)

/-- Definitional unfolding of `modelFourTranscript`. -/
lemma modelFourTranscript_def {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) {M : ℕ} :
    modelFourTranscript (M := M) Pmat =
      fun (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) _ i ↦
        if i = 0 then Sum.inr (Pmat *ᵥ termObs 0 ω.1) else
          if i = 1 then Sum.inl 0 else Sum.inl (termObs 2 ω.1) := by
  funext ω _ i; rw [modelFourTranscript]

/-- Pointwise evaluation of `modelFourTranscript`. -/
@[simp] theorem modelFourTranscript_apply {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    {M : ℕ} (ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) (t : Fin 1) (i : Fin 3) :
    modelFourTranscript Pmat ω t i =
      if i = 0 then Sum.inr (Pmat *ᵥ termObs 0 ω.1) else
        if i = 1 then Sum.inl 0 else Sum.inl (termObs 2 ω.1) := by
  rw [modelFourTranscript]

end PKConstruction

/-! ### 2. Tail bound, SW error, key statistics, and `IsRealizableEpsPK` soundness -/

section PKAnalysis

/-- Exponential upper bound on $\Pr\{\mathbf{X}_1 \in T_{X_1|X_3,\xi}^n(\mathbf{X}_3)
\setminus \mathcal{F}(\mathbf{X}_3)\}$ (`paper-final.tex:1148-1160`): strictly less than
$(n + 1)^4 \cdot 2^{-n(\varepsilon' - 2\xi - \varepsilon)}$. -/
theorem prob_condTypicalSet_sdiff_keep_lt {p : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) {ξ ε ε' : ℝ}
    {m n : ℕ} (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (hm_bound : (m : ℝ) < (n : ℝ) * (bitBinaryEntropy p + ε))
    (hI_le : ε' ≤ bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure) :
    let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
    let I := bitCondMutualInfoRV (fun x : Fin 3 → ZMod 2 ↦ x 0)
      (fun x : Fin 3 → ZMod 2 ↦ x 1) (fun x : Fin 3 → ZMod 2 ↦ x 2) P₀.toMeasure
    let M := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (I - ε')))
    (iidSourceLaw P₀ n).toMeasure.real
        {ω | termObs 0 ω ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω) \
          modelFourKeep P₀ Pmat ξ M (termObs 2 ω)} <
      ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - 2 * ξ - ε)) := by
  classical
  intro P₁₃ I M
  have hM : 1 ≤ M := Nat.le_floor <| by
    exact_mod_cast Real.one_le_rpow one_le_two
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hI_le))
  have hprob_eq : (iidSourceLaw P₀ n).toMeasure.real
      {ω | termObs 0 ω ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω) \
        modelFourKeep P₀ Pmat ξ M (termObs 2 ω)} =
      ∑ x₃ : Fin n → ZMod 2, ∑ x₁ ∈ weakCondTypicalSet P₁₃ n ξ x₃ \
          modelFourKeep P₀ Pmat ξ M x₃,
        (PMF.pi (fun _ : Fin n ↦ P₁₃) (fun t ↦ (x₁ t, x₃ t))).toReal := by
    let g13 : (Fin 3 → ZMod 2) → ZMod 2 × ZMod 2 := fun x ↦ (x 0, x 2)
    have hP₁₃ : P₁₃ = P₀.map g13 := rfl
    let π : (Fin n → Fin 3 → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
      fun ω ↦ (termObs 0 ω, termObs 2 ω)
    let e : (Fin n → ZMod 2 × ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
      ⟨fun z ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2), fun p t ↦ (p.1 t, p.2 t),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hlaw : (iidSourceLaw P₀ n).map π = (PMF.pi fun _ : Fin n ↦ P₁₃).map e := by
      rw [iidSourceLaw_def, hP₁₃, show π = e ∘ (fun ω t ↦ g13 (ω t)) from
        funext fun ω ↦ Prod.ext (funext fun t ↦ termObs_apply 0 ω t)
          (funext fun t ↦ termObs_apply 2 ω t),
        ← PMF.map_comp, pmf_pi_map_comp P₀ g13]
    let S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      {z | z.1 ∈ weakCondTypicalSet P₁₃ n ξ z.2 \ modelFourKeep P₀ Pmat ξ M z.2}
    have hset : {(ω : Fin n → Fin 3 → ZMod 2) |
        termObs 0 ω ∈ weakCondTypicalSet P₁₃ n ξ (termObs 2 ω) \
          modelFourKeep P₀ Pmat ξ M (termObs 2 ω)} = π ⁻¹' S := rfl
    rw [hset, Measure.real_def, ← Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete, PMF.toMeasure_map _ _ Measurable.of_discrete, hlaw,
      PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun a _ ↦
        ne_top_of_le_ne_top (PMF.apply_ne_top _ a) (Set.indicator_le_self _ _ a),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
    trans ∑ x₁ ∈ Finset.univ.filter (fun x₁ ↦ (x₁, x₃) ∈ S),
        (((PMF.pi fun _ : Fin n ↦ P₁₃).map e) (x₁, x₃)).toReal
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      by_cases hx : (x₁, x₃) ∈ S
      · simp [hx]
      · simp [hx]
    · have hf : (Finset.univ.filter fun x₁ ↦ (x₁, x₃) ∈ S) =
          weakCondTypicalSet P₁₃ n ξ x₃ \ modelFourKeep P₀ Pmat ξ M x₃ := by
        ext x₁; simp [S]
      rw [hf]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [pmf_map_equiv_apply]; rfl
  rw [hprob_eq]
  have hterm : ∀ x₃ : Fin n → ZMod 2,
      (∑ x₁ ∈ weakCondTypicalSet P₁₃ n ξ x₃ \ modelFourKeep P₀ Pmat ξ M x₃,
          (PMF.pi (fun _ : Fin n ↦ P₁₃) (fun t ↦ (x₁ t, x₃ t))).toReal) ≤
        ((2 : ℝ) ^ m * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ ((n : ℝ) * (I - ε'))) *
          (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) *
          (PMF.pi (fun _ : Fin n ↦ P₁₃.map Prod.snd) x₃).toReal := by
    intro x₃
    have hle1 : (∑ x₁ ∈ weakCondTypicalSet P₁₃ n ξ x₃ \ modelFourKeep P₀ Pmat ξ M x₃,
        (PMF.pi (fun _ : Fin n ↦ P₁₃) (fun t ↦ (x₁ t, x₃ t))).toReal) ≤
        ∑ _x₁ ∈ weakCondTypicalSet P₁₃ n ξ x₃ \ modelFourKeep P₀ Pmat ξ M x₃,
          (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) *
            (PMF.pi (fun _ : Fin n ↦ P₁₃.map Prod.snd) x₃).toReal := by
      refine Finset.sum_le_sum fun x₁ hx₁ ↦ ?_
      have hx_mem : (x₁, x₃) ∈ weakJointTypicalSet P₁₃ n ξ :=
        mem_weakCondTypicalSet_iff.mp (Finset.mem_sdiff.mp hx₁).1
      exact jointProb_le_of_mem_weakJointTypicalSet hx_mem
    rw [Finset.sum_const, nsmul_eq_mul] at hle1
    have hcard_le : ((weakCondTypicalSet P₁₃ n ξ x₃ \
        modelFourKeep P₀ Pmat ξ M x₃).card : ℝ) ≤
        (2 : ℝ) ^ m * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ ((n : ℝ) * (I - ε')) := by
      have hcardN := card_sdiff_regularFiberKeep_le
        (weakCondTypicalSet P₁₃ n ξ x₃) (modelFourTypeKey Pmat x₃) hM
      have hcard_ty : Fintype.card ((Fin m → ZMod 2) × (ZMod 2 × ZMod 2 → Fin (n + 1))) =
          2 ^ m * (n + 1) ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      rw [hcard_ty] at hcardN
      have hcast : ((weakCondTypicalSet P₁₃ n ξ x₃ \
          modelFourKeep P₀ Pmat ξ M x₃).card : ℝ) ≤
          (2 : ℝ) ^ m * ((n + 1 : ℝ) ^ 4) * (M : ℝ) := by
        exact_mod_cast hcardN
      have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (I - ε')) :=
        Nat.floor_le (Real.rpow_pos_of_pos zero_lt_two _).le
      exact hcast.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))
    refine hle1.trans ?_
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) *
        (PMF.pi (fun _ : Fin n ↦ P₁₃.map Prod.snd) x₃).toReal :=
      mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le ENNReal.toReal_nonneg
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard_le hnonneg
  calc
    ∑ x₃ : Fin n → ZMod 2, ∑ x₁ ∈ weakCondTypicalSet P₁₃ n ξ x₃ \
        modelFourKeep P₀ Pmat ξ M x₃,
      (PMF.pi (fun _ : Fin n ↦ P₁₃) (fun t ↦ (x₁ t, x₃ t))).toReal
      ≤ ∑ x₃ : Fin n → ZMod 2,
          ((2 : ℝ) ^ m * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ ((n : ℝ) * (I - ε'))) *
            (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) *
            (PMF.pi (fun _ : Fin n ↦ P₁₃.map Prod.snd) x₃).toReal :=
        Finset.sum_le_sum fun x₃ _ ↦ hterm x₃
    _ = ((2 : ℝ) ^ m * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ ((n : ℝ) * (I - ε'))) *
          (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    _ < ((2 : ℝ) ^ ((n : ℝ) * (bitBinaryEntropy p + ε)) * ((n + 1 : ℝ) ^ 4) *
          (2 : ℝ) ^ ((n : ℝ) * (I - ε'))) *
          (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) := by
        have hm_lt : (2 : ℝ) ^ (m : ℕ) < (2 : ℝ) ^ ((n : ℝ) * (bitBinaryEntropy p + ε)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm_bound
        have hpos : 0 < ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ ((n : ℝ) * (I - ε')) *
            (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) := by positivity
        nlinarith [hm_lt, hpos]
    _ = ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-(n : ℝ) * (ε' - 2 * ξ - ε)) := by
        have hI_eq := bitCondMutualInfoRV_eq_bitCondEntropyPMF_sub hS
        have hexp : (2 : ℝ) ^ ((n : ℝ) * (bitBinaryEntropy p + ε)) *
            (2 : ℝ) ^ ((n : ℝ) * (I - ε')) *
            (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P₁₃ - 2 * ξ)) =
            (2 : ℝ) ^ (-(n : ℝ) * (ε' - 2 * ξ - ε)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          congr 1
          rw [show I = bitCondEntropyPMF P₁₃ - bitBinaryEntropy p from hI_eq]
          ring
        rw [← hexp]; ring

/-- Exact identity relating Model 4 Slepian-Wolf reconstruction error at Terminal 2 to
`bscCosetDecodingError Pmat.checkedBy p`. -/
theorem modelFour_sw_error_eq_bscCosetDecodingError {p : ℝ} {P₀ : PMF (Fin 3 → ZMod 2)}
    (hS : IsModelFourAdditiveSource p P₀) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (e : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (he : ∀ s, Pmat *ᵥ e s = s ∧ Pmat.checkedBy.IsCosetLeader (e s)) :
    (iidSourceLaw P₀ n).toMeasure.real
        {ω | swEstimate e Pmat (termObs 1 ω + termObs 2 ω) (Pmat *ᵥ termObs 0 ω) ≠
          termObs 0 ω} =
      bscCosetDecodingError Pmat.checkedBy p := by
  classical
  obtain ⟨hp0, hp1, hprod, _, _⟩ := (isModelFourAdditiveSource_iff p P₀).mp hS
  obtain ⟨hmk, hsec⟩ := cosetLeader_section_mk Pmat e he
  let gv : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ x 0 - (x 1 + x 2)
  let V : (Fin n → Fin 3 → ZMod 2) → (Fin n → ZMod 2) :=
    fun ω ↦ termObs 0 ω - (termObs 1 ω + termObs 2 ω)
  have hlaw : (iidSourceLaw P₀ n).map V = PMF.pi fun _ : Fin n ↦
      modelOneNoisePMF p hp0.le (by linarith) := by
    have h1 : P₀.map gv = modelOneNoisePMF p hp0.le (by linarith) := by
      have h2 := congrArg (PMF.map Prod.snd) hprod
      rw [PMF.map_comp, pmf_prod_map_snd] at h2
      exact h2
    rw [iidSourceLaw_def, ← h1, show V = fun ω t ↦ gv (ω t) from
      funext fun ω ↦ funext fun t ↦ by simp [V, gv, termObs_apply]]
    exact pmf_pi_map_comp P₀ gv
  have hset : {ω | swEstimate e Pmat (termObs 1 ω + termObs 2 ω) (Pmat *ᵥ termObs 0 ω) ≠
      termObs 0 ω} = V ⁻¹' {v | e (Pmat *ᵥ v) ≠ v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, swEstimate_eq_iff, V]
  rw [← bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy p _ hsec]; simp_rw [hmk]
  rw [hset, Measure.real_def, ← Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete, PMF.toMeasure_map _ _ Measurable.of_discrete, hlaw,
    PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun a _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ a) (Set.indicator_le_self _ _ a)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · rw [Set.indicator_of_mem (s := {v | e (Pmat *ᵥ v) ≠ v}) hv, PMF.pi_apply]
    simp_rw [modelOneNoisePMF_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (fun _ _ ↦ by split_ifs <;> linarith),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith),
      bscNoiseProb_eq_prod]
  · rw [Set.indicator_of_notMem (s := {v | e (Pmat *ᵥ v) ≠ v}) hv, ENNReal.toReal_zero]

/-- Key distribution, entropy, and zero conditional secrecy leakage for `modelFourKey1` relative to
`(X₃, P *ᵥ X₁)`. -/
theorem modelFourKey1_stats (P₀ : PMF (Fin 3 → ZMod 2)) {m n : ℕ}
    (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (ξ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let Q := modelFourSamplePMF P₀ n M hM
    let K := modelFourKey1 P₀ Pmat ξ M
    let F := fun ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M ↦
      (termObs 2 ω.1, Pmat *ᵥ termObs 0 ω.1)
    Q.map K = PMF.uniformFintype (Fin M) ∧
      bitEntropyRV K Q.toMeasure = Real.logb 2 (Fintype.card (Fin M)) ∧
      K ⟂ᵢ[Q.toMeasure] F ∧
      bitMutualInfoRV K F Q.toMeasure = 0 := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  intro _ Q K F
  let g13 : (Fin 3 → ZMod 2) → ZMod 2 × ZMod 2 := fun x ↦ (x 0, x 2)
  let P₁₃ := P₀.map g13
  let P₁₃_blk := (PMF.pi fun _ : Fin n ↦ P₁₃).map
    (fun z : Fin n → ZMod 2 × ZMod 2 ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2))
  have hP₁₃_blk : (iidSourceLaw P₀ n).map (fun ω ↦ (termObs 0 ω, termObs 2 ω)) = P₁₃_blk := by
    rw [iidSourceLaw_def, show (fun ω : Fin n → Fin 3 → ZMod 2 ↦ (termObs 0 ω, termObs 2 ω)) =
      (fun z : Fin n → ZMod 2 × ZMod 2 ↦ (fun t ↦ (z t).1, fun t ↦ (z t).2)) ∘
        (fun ω t ↦ g13 (ω t)) from funext fun ω ↦ Prod.ext
          (funext fun t ↦ termObs_apply 0 ω t) (funext fun t ↦ termObs_apply 2 ω t),
      ← PMF.map_comp, pmf_pi_map_comp P₀ g13]
  have hw_const (x₃ : Fin n → ZMod 2) :
      ∀ x ∈ weakCondTypicalSet P₁₃ n ξ x₃, ∀ y ∈ weakCondTypicalSet P₁₃ n ξ x₃,
        modelFourTypeKey Pmat x₃ x = modelFourTypeKey Pmat x₃ y →
        (P₁₃_blk (x, x₃)).toReal = (P₁₃_blk (y, x₃)).toReal := by
    intro x _ y _ hxy
    have h2 := congrArg Prod.snd hxy
    dsimp only [modelFourTypeKey] at h2
    have hc : ∀ ab : ZMod 2 × ZMod 2,
        (Finset.univ.filter fun i : Fin n ↦ (fun t ↦ (x t, x₃ t)) i = ab).card =
        (Finset.univ.filter fun i : Fin n ↦ (fun t ↦ (y t, x₃ t)) i = ab).card := by
      intro ⟨a, b⟩
      simpa [Prod.ext_iff] using Fin.val_eq_of_eq (congrFun h2 (a, b))
    have hpi := pmf_pi_const_eq_of_counts_eq P₁₃ hc
    have hev (z : Fin n → ZMod 2) :
        P₁₃_blk (z, x₃) = PMF.pi (fun _ : Fin n ↦ P₁₃) (fun t ↦ (z t, x₃ t)) := by
      let e : (Fin n → ZMod 2 × ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
        ⟨fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2), fun p t ↦ (p.1 t, p.2 t),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact pmf_map_equiv_apply _ e (z, x₃)
    rw [hev x, hev y, hpi]
  have hjoint : Q.map (fun ω ↦ (K ω, F ω)) =
      (PMF.uniformFintype (Fin M)).prod (Q.map F) := by
    let π : ((Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) →
        ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × Fin M :=
      fun ω ↦ ((termObs 0 ω.1, termObs 2 ω.1), ω.2.1)
    have hQπ : Q.map π = P₁₃_blk.prod (PMF.uniformFintype (Fin M)) := by
      dsimp only [Q]
      rw [show π = Prod.map (fun ω₀ ↦ (termObs 0 ω₀, termObs 2 ω₀)) Prod.fst from rfl,
        modelFourSamplePMF_def, pmf_prod_map_prod_map, hP₁₃_blk, pmf_prod_map_fst]
    let K' : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × Fin M → Fin M := fun z ↦
      (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ z.1.2)
        (modelFourTypeKey Pmat z.1.2) M z.1.1).getD z.2
    let F' : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × Fin M →
        (Fin n → ZMod 2) × (Fin m → ZMod 2) :=
      fun z ↦ (z.1.2, Pmat *ᵥ z.1.1)
    have hKF_comp : (fun ω ↦ (K ω, F ω)) = (fun z ↦ (K' z, F' z)) ∘ π := by
      ext ω <;> simp [K, K', F, F', π, modelFourKey1_apply, P₁₃, g13]
    have hF_comp : F = F' ∘ π := rfl
    ext ⟨k, ⟨x₃, s⟩⟩
    have hkF_eq : (M : ℝ) * ((Q.map (fun ω ↦ (K ω, F ω))) (k, (x₃, s))).toReal =
        ((Q.map F) (x₃, s)).toReal := by
      rw [hKF_comp, hF_comp, ← PMF.map_comp, ← PMF.map_comp, hQπ]
      have hLHS : ((P₁₃_blk.prod (PMF.uniformFintype (Fin M))).map
          (fun z ↦ (K' z, F' z)) (k, (x₃, s))).toReal =
          ∑ x₁ : Fin n → ZMod 2, ∑ u₁ : Fin M,
            if k = K' ((x₁, x₃), u₁) ∧ Pmat *ᵥ x₁ = s then
              (P₁₃_blk (x₁, x₃)).toReal * (1 / (M : ℝ))
            else 0 := by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ ↦ by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single x₃ (fun y _ hy ↦ Finset.sum_eq_zero fun x₁ _ ↦
          Finset.sum_eq_zero fun u₁ _ ↦ by simp [F', Ne.symm hy])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
        have hcond : ((k, (x₃, s)) = (K' ((x₁, x₃), u₁), F' ((x₁, x₃), u₁))) ↔
            (k = K' ((x₁, x₃), u₁) ∧ Pmat *ᵥ x₁ = s) := by
          simp [F', Prod.ext_iff, eq_comm]
        simp only [hcond]
        split_ifs
        · rw [PMF.prod_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fin,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        · rw [ENNReal.toReal_zero]
      have hRHS : ((P₁₃_blk.prod (PMF.uniformFintype (Fin M))).map F' (x₃, s)).toReal =
          ∑ x₁ : Fin n → ZMod 2,
            if Pmat *ᵥ x₁ = s then (P₁₃_blk (x₁, x₃)).toReal else 0 := by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ ↦ by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single x₃ (fun y _ hy ↦ Finset.sum_eq_zero fun x₁ _ ↦
          Finset.sum_eq_zero fun u₁ _ ↦ by simp [F', Ne.symm hy])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        have hF' : ∀ u₁ : Fin M, ((x₃, s) = F' ((x₁, x₃), u₁)) ↔ Pmat *ᵥ x₁ = s := fun _ ↦ by
          simp [F', eq_comm]
        simp_rw [hF']
        by_cases hs : Pmat *ᵥ x₁ = s
        · simp only [hs, ↓reduceIte, PMF.prod_apply, ENNReal.toReal_mul,
            PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp [hM0]
        · simp [hs]
      rw [hLHS, hRHS]
      set T := weakCondTypicalSet P₁₃ n ξ x₃
      set Fk := regularFiberKeep T (modelFourTypeKey Pmat x₃) M
      have hsplit (f : (Fin n → ZMod 2) → ℝ) :
          ∑ x₁ : Fin n → ZMod 2, f x₁ = (∑ x₁ ∈ Fk, f x₁) + ∑ x₁ ∈ Fkᶜ, f x₁ :=
        (Finset.sum_add_sum_compl Fk f).symm
      rw [hsplit (fun x₁ ↦ ∑ u₁ : Fin M, if k = K' ((x₁, x₃), u₁) ∧ Pmat *ᵥ x₁ = s then
          (P₁₃_blk (x₁, x₃)).toReal * (1 / (M : ℝ)) else 0),
        hsplit (fun x₁ ↦ if Pmat *ᵥ x₁ = s then (P₁₃_blk (x₁, x₃)).toReal else 0),
        mul_add]
      congr 1
      · have hkeep : (∑ x₁ ∈ Fk, ∑ u₁ : Fin M, if k = K' ((x₁, x₃), u₁) ∧ Pmat *ᵥ x₁ = s then
            (P₁₃_blk (x₁, x₃)).toReal * (1 / (M : ℝ)) else 0) =
            ∑ x₁ ∈ Fk, if (modelFourTypeKey Pmat x₃ x₁).1 = s ∧
              regularFiberAssign T (modelFourTypeKey Pmat x₃) M x₁ = some k then
              (P₁₃_blk (x₁, x₃)).toReal else 0 := by
          refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
          obtain ⟨_, hsome⟩ := mem_regularFiberKeep_iff.mp hx₁
          obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hsome
          have hK' (u₁ : Fin M) : K' ((x₁, x₃), u₁) = k₀ := by
            simp [K', T, hk₀]
          simp_rw [hK', modelFourTypeKey_apply, hk₀, Option.some.injEq]
          have hcond : (k = k₀ ∧ Pmat *ᵥ x₁ = s) ↔ (Pmat *ᵥ x₁ = s ∧ k₀ = k) := by
            rw [and_comm, eq_comm (a := k) (b := k₀)]
          simp only [hcond]
          split_ifs
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
            field_simp [hM0]
          · exact Finset.sum_const_zero
        rw [hkeep]
        exact sum_regularFiberAssign_eq_div hM Prod.fst s (hw_const x₃) k
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
        have hnone : regularFiberAssign T (modelFourTypeKey Pmat x₃) M x₁ = none := by
          by_cases hxT : x₁ ∈ T
          · exact Option.not_isSome_iff_eq_none.mp fun hsome ↦
              (Finset.mem_compl.mp hx₁) (mem_regularFiberKeep_iff.mpr ⟨hxT, hsome⟩)
          · rw [regularFiberAssign_def]; split_ifs <;> rfl
        have hK' (u₁ : Fin M) : K' ((x₁, x₃), u₁) = u₁ := by simp [K', T, hnone]
        simp_rw [hK']
        by_cases hs : Pmat *ᵥ x₁ = s
        · simp only [hs, and_true, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
          have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp [hM0]
        · simp [hs]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have htoReal : ((Q.map (fun ω ↦ (K ω, F ω))) (k, (x₃, s))).toReal =
        (((PMF.uniformFintype (Fin M)).prod (Q.map F)) (k, (x₃, s))).toReal := by
      rw [PMF.prod_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      field_simp [hM0]; linarith
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal
  have hK : Q.map K = PMF.uniformFintype (Fin M) := by
    have h := congrArg (PMF.map Prod.fst) hjoint
    rwa [PMF.map_comp, pmf_prod_map_fst] at h
  have hIF : K ⟂ᵢ[Q.toMeasure] F := (indepFun_iff_map_prod_eq_prod_map_map
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mpr <| by
      simp_rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
      rw [hjoint, hK, toMeasure_prod_of_finite]
  exact ⟨hK, by rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, hK,
      pmfBitEntropy_uniformFintype],
    hIF, (bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr hIF⟩

universe u in
private lemma iIndepFun_triple_punit {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [Finite α] [Finite β] [Finite γ]
    (P₀ : PMF α) (P₁ : PMF β) (P₂ : PMF γ) :
    let Ω := α × β × γ
    let Q := (P₀.prod (P₁.prod P₂)).toMeasure
    let ρ := fin3TripleType β γ PUnit.{u + 1}
    let mρ : ∀ i, MeasurableSpace (ρ i) := fun _ ↦ ⊤
    let U : ∀ i : Fin 3, Ω → ρ i :=
      Fin.cases (motive := fun i ↦ Ω → ρ i) (fun ω ↦ ω.2.1)
        (Fin.cases (motive := fun i ↦ Ω → ρ i.succ) (fun ω ↦ ω.2.2) (fun _ _ ↦ PUnit.unit))
    @iIndepFun Ω (Option (Fin 3)) _ (Option.rec α ρ)
      (Option.rec inferInstance mρ)
      (@Option.rec (Fin 3) (fun k ↦ Ω → Option.rec α ρ k) Prod.fst U) Q := by
  intro Ω Q ρ mρ U
  have hU0 : U 0 = fun ω ↦ ω.2.1 := Fin.cases_zero
  have hU1 : U 1 = fun ω ↦ ω.2.2 := (Fin.cases_succ (0 : Fin 2)).trans Fin.cases_zero
  have hU2 : U 2 = fun _ ↦ PUnit.unit :=
    (Fin.cases_succ (1 : Fin 2)).trans (Fin.cases_succ (0 : Fin 1))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let f : ∀ k : Option (Fin 3), Ω → Option.rec α ρ k :=
    @Option.rec (Fin 3) (fun k ↦ Ω → Option.rec α ρ k) Prod.fst U
  have hf2 : f (some 2) = fun _ ↦ PUnit.unit := hU2
  by_cases h2 : some 2 ∈ S ∧ PUnit.unit ∉ sets (some 2)
  · have h_empty : f (some 2) ⁻¹' sets (some 2) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ h2.2
    rw [Set.eq_empty_of_subset_empty (s := ⋂ k ∈ S, f k ⁻¹' sets k) fun _ h ↦ h_empty ▸
        Set.mem_iInter₂.mp h (some 2) h2.1,
      measure_empty, Finset.prod_eq_zero h2.1 (by dsimp [f]; rw [h_empty, measure_empty])]
  · push Not at h2
    have h2_univ (hk : some 2 ∈ S) : f (some 2) ⁻¹' sets (some 2) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ by
        change f (some 2) ω ∈ sets (some 2)
        rw [hf2]; exact h2 hk
    let sNone : Set α := sets none
    let s0 : Set β := sets (some 0)
    let s1 : Set γ := sets (some 1)
    let A₀ : Set α := if none ∈ S then sNone else Set.univ
    let A₁ : Set β := if some 0 ∈ S then s0 else Set.univ
    let A₂ : Set γ := if some 1 ∈ S then s1 else Set.univ
    have hinter : (⋂ k ∈ S, f k ⁻¹' sets k) = A₀ ×ˢ (A₁ ×ˢ A₂) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_iInter, Set.mem_preimage, A₀, A₁, A₂, sNone, s0, s1]
      rw [Set.mem_prod, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · by_cases h0 : none ∈ S
          · simp only [h0, ↓reduceIte]; exact h none h0
          · simp [h0]
        · by_cases h0 : some 0 ∈ S
          · simp only [h0, ↓reduceIte]
            have h' := h (some 0) h0
            change U 0 (a, b, c) ∈ sets (some 0) at h'
            rwa [hU0] at h'
          · simp [h0]
        · by_cases h0 : some 1 ∈ S
          · simp only [h0, ↓reduceIte]
            have h' := h (some 1) h0
            change U 1 (a, b, c) ∈ sets (some 1) at h'
            rwa [hU1] at h'
          · simp [h0]
      · rintro ⟨ha, hb, hc⟩ k hk
        rcases k with _ | i
        · simp only [hk, ↓reduceIte] at ha; exact ha
        · fin_cases i
          · dsimp at hk; change U 0 (a, b, c) ∈ sets (some 0)
            rw [hU0]; simp only [hk, ↓reduceIte] at hb; exact hb
          · dsimp at hk; change U 1 (a, b, c) ∈ sets (some 1)
            rw [hU1]; simp only [hk, ↓reduceIte] at hc; exact hc
          · change U 2 (a, b, c) ∈ sets (some 2)
            rw [hU2]; exact h2 hk
    have hQprod : Q (A₀ ×ˢ (A₁ ×ˢ A₂)) = P₀.toMeasure A₀ * (P₁.toMeasure A₁ * P₂.toMeasure A₂) := by
      dsimp only [Q]
      rw [toMeasure_prod_of_finite, toMeasure_prod_of_finite, Measure.prod_prod, Measure.prod_prod]
    have hm0 : Q (f none ⁻¹' sets none) = P₀.toMeasure sNone := by
      have hs : f none ⁻¹' sets none = sNone ×ˢ Set.univ := by
        ext ⟨_, _, _⟩; rw [Set.mem_preimage, Set.mem_prod]; dsimp [f, sNone]; simp
      rw [hs, show Q = (P₀.prod (P₁.prod P₂)).toMeasure from rfl,
        toMeasure_prod_of_finite, Measure.prod_prod, measure_univ, mul_one]
    have hm1 : Q (f (some 0) ⁻¹' sets (some 0)) = P₁.toMeasure s0 := by
      have hs : f (some 0) ⁻¹' sets (some 0) = Set.univ ×ˢ (s0 ×ˢ Set.univ) := by
        ext ⟨_, _, _⟩; rw [Set.mem_preimage, Set.mem_prod, Set.mem_prod]
        dsimp [f, s0]; rw [hU0]; simp only [Set.mem_univ, and_true, true_and]; exact Iff.rfl
      rw [hs, show Q = (P₀.prod (P₁.prod P₂)).toMeasure from rfl,
        toMeasure_prod_of_finite, toMeasure_prod_of_finite,
        Measure.prod_prod, Measure.prod_prod]
      simp_rw [measure_univ, one_mul, mul_one]
    have hm2 : Q (f (some 1) ⁻¹' sets (some 1)) = P₂.toMeasure s1 := by
      have hs : f (some 1) ⁻¹' sets (some 1) = Set.univ ×ˢ (Set.univ ×ˢ s1) := by
        ext ⟨_, _, _⟩
        rw [Set.mem_preimage, Set.mem_prod, Set.mem_prod]
        dsimp [f, s1]; rw [hU1]; simp only [Set.mem_univ, true_and]; exact Iff.rfl
      rw [hs, show Q = (P₀.prod (P₁.prod P₂)).toMeasure from rfl,
        toMeasure_prod_of_finite, toMeasure_prod_of_finite,
        Measure.prod_prod, Measure.prod_prod]
      simp_rw [measure_univ, one_mul]
    rw [hinter, hQprod]
    have hS0 : (if none ∈ S then Q (f none ⁻¹' sets none) else 1) = P₀.toMeasure A₀ := by
      by_cases h : none ∈ S <;> simp [A₀, h, hm0]
    have hS1 : (if some 0 ∈ S then Q (f (some 0) ⁻¹' sets (some 0)) else 1) = P₁.toMeasure A₁ := by
      by_cases h : some 0 ∈ S <;> simp [A₁, h, hm1]
    have hS2 : (if some 1 ∈ S then Q (f (some 1) ⁻¹' sets (some 1)) else 1) = P₂.toMeasure A₂ := by
      by_cases h : some 1 ∈ S <;> simp [A₂, h, hm2]
    have hS3 : (if some 2 ∈ S then Q (f (some 2) ⁻¹' sets (some 2)) else 1) = 1 := by
      by_cases h : some 2 ∈ S
      · simp [h, h2_univ h, measure_univ]
      · simp [h]
    have hS23 : (if some 1 ∈ S then Q (f (some 1) ⁻¹' sets (some 1)) else 1) *
        (if some 2 ∈ S then Q (f (some 2) ⁻¹' sets (some 2)) else 1) = P₂.toMeasure A₂ := by
      rw [hS2, hS3, mul_one]
    rw [← hS0, ← hS1, ← hS23]
    have hS_eq : ({none, some 0, some 1, some 2} : Finset (Option (Fin 3))).filter (· ∈ S) = S := by
      ext k; rcases k with _ | i
      · simp
      · fin_cases i <;> simp
    have hprod_eq : (∏ k ∈ S, Q (f k ⁻¹' sets k)) =
        (if none ∈ S then Q (f none ⁻¹' sets none) else 1) *
        ((if some 0 ∈ S then Q (f (some 0) ⁻¹' sets (some 0)) else 1) *
        ((if some 1 ∈ S then Q (f (some 1) ⁻¹' sets (some 1)) else 1) *
         (if some 2 ∈ S then Q (f (some 2) ⁻¹' sets (some 2)) else 1))) := by
      calc ∏ k ∈ S, Q (f k ⁻¹' sets k)
          = ∏ k ∈ ({none, some 0, some 1, some 2} : Finset (Option (Fin 3))).filter (· ∈ S),
              Q (f k ⁻¹' sets k) := by rw [hS_eq]
        _ = ∏ k ∈ ({none, some 0, some 1, some 2} : Finset (Option (Fin 3))),
              if k ∈ S then Q (f k ⁻¹' sets k) else 1 := Finset.prod_filter _ _
        _ = _ := by
            rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
              Finset.prod_insert (by decide), Finset.prod_singleton]
    exact hprod_eq.symm

/-- Soundness of the Model 4 conditioned regular-subset protocol as an `IsRealizableEpsPK`
instance for terminal set `A = {0, 1}`. -/
theorem modelFourKey1_isRealizableEpsPK (P₀ : PMF (Fin 3 → ZMod 2))
    {m n : ℕ} (hn1 : 1 ≤ n) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (ξ : ℝ) {M : ℕ} (hM : 1 ≤ M)
    {ε_key : ℝ} (hagree : 1 - ε_key ≤ (modelFourSamplePMF P₀ n M hM).toMeasure.real
      {ω | modelFourKey1 P₀ Pmat ξ M ω = modelFourKey2 P₀ e Pmat ξ M ω})
    (hε_nn : 0 ≤ ε_key) :
    IsRealizableEpsPK P₀ n ({0, 1} : Set (Fin 3)) ε_key
      (modelFourSamplePMF P₀ n M hM).toMeasure (modelFourKey1 P₀ Pmat ξ M) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let Q := modelFourSamplePMF P₀ n M hM
  let P₁₃ := P₀.map (fun x : Fin 3 → ZMod 2 ↦ (x 0, x 2))
  let ρ := fin3TripleType (Fin M) (Fin M) Unit
  let U : ∀ i : Fin 3, ((Fin n → Fin 3 → ZMod 2) × Fin M × Fin M) → ρ i :=
    Fin.cases (motive := fun i ↦ _ → ρ i) (fun ω ↦ ω.2.1)
      (Fin.cases (motive := fun i ↦ _ → ρ i.succ) (fun ω ↦ ω.2.2) (fun _ _ ↦ ()))
  let Φ : Fin 1 → Fin 3 → Type := fun _ _ ↦ (Fin n → ZMod 2) ⊕ (Fin m → ZMod 2)
  let dec : ∀ i : Fin 3, (Fin n → ZMod 2) × ρ i × (∀ t : Fin 1, Fin 3 → Φ t i) → Fin M :=
    Fin.cases (motive := fun i ↦ (Fin n → ZMod 2) × ρ i × (∀ t : Fin 1, Fin 3 → Φ t i) → Fin M)
      (fun arg ↦
        let x₃ := match arg.2.2 0 2 with | Sum.inl v => v | Sum.inr _ => 0
        (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ x₃)
          (modelFourTypeKey Pmat x₃) M arg.1).getD arg.2.1)
      (Fin.cases (motive := fun i ↦
          (Fin n → ZMod 2) × ρ i.succ × (∀ t : Fin 1, Fin 3 → Φ t i.succ) → Fin M)
        (fun arg ↦
          let x₃ := match arg.2.2 0 2 with | Sum.inl v => v | Sum.inr _ => 0
          let s₁ := match arg.2.2 0 0 with | Sum.inr s => s | Sum.inl _ => 0
          let xhat₁ := swEstimate e Pmat (arg.1 + x₃) s₁
          (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ x₃)
            (modelFourTypeKey Pmat x₃) M xhat₁).getD arg.2.1)
        (fun _ _ ↦ ⟨0, hM⟩))
  let finInst : ∀ i : Fin 3, Fintype (ρ i) :=
    Fin.cases (motive := fun i ↦ Fintype (fin3TripleType (Fin M) (Fin M) Unit i))
      (inferInstance : Fintype (Fin M))
      (Fin.cases (motive := fun i ↦ Fintype (fin3TripleType (Fin M) (Fin M) Unit i.succ))
        (inferInstance : Fintype (Fin M)) fun _ ↦ (inferInstance : Fintype Unit))
  let neInst : ∀ i : Fin 3, Nonempty (ρ i) :=
    Fin.cases (motive := fun i ↦ Nonempty (fin3TripleType (Fin M) (Fin M) Unit i))
      (inferInstance : Nonempty (Fin M))
      (Fin.cases (motive := fun i ↦ Nonempty (fin3TripleType (Fin M) (Fin M) Unit i.succ))
        (inferInstance : Nonempty (Fin M)) fun _ ↦ (inferInstance : Nonempty Unit))
  let mρ : ∀ i : Fin 3, MeasurableSpace (ρ i) := fun _ ↦ ⊤
  let discρ : ∀ i : Fin 3, @DiscreteMeasurableSpace (ρ i) (mρ i) := fun i ↦
    @DiscreteMeasurableSpace.mk (ρ i) (mρ i) fun _ ↦ trivial
  let fΦ : ∀ (t : Fin 1) (i : Fin 3), Fintype (Φ t i) := fun _ _ ↦
    (inferInstance : Fintype ((Fin n → ZMod 2) ⊕ (Fin m → ZMod 2)))
  let mΦ : ∀ (t : Fin 1) (i : Fin 3), MeasurableSpace (Φ t i) := fun _ _ ↦
    (inferInstance : MeasurableSpace ((Fin n → ZMod 2) ⊕ (Fin m → ZMod 2)))
  let dΦ : ∀ (t : Fin 1) (i : Fin 3), @DiscreteMeasurableSpace (Φ t i) (mΦ t i) := fun t i ↦
    ⟨fun s ↦ by
      rw [show (MeasurableSet[mΦ t i] s) ↔
          MeasurableSet (Sum.inl ⁻¹' s) ∧ MeasurableSet (Sum.inr ⁻¹' s) from Iff.rfl]
      exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩
  have hU0 : U 0 = fun ω ↦ ω.2.1 := Fin.cases_zero
  have hU1 : U 1 = fun ω ↦ ω.2.2 := (Fin.cases_succ (0 : Fin 2)).trans Fin.cases_zero
  have hdec0 : dec 0 = fun arg ↦
      let x₃ := match arg.2.2 0 2 with | Sum.inl v => v | Sum.inr _ => 0
      (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ x₃)
        (modelFourTypeKey Pmat x₃) M arg.1).getD arg.2.1 := Fin.cases_zero
  have hdec1 : dec 1 = fun arg ↦
      let x₃ := match arg.2.2 0 2 with | Sum.inl v => v | Sum.inr _ => 0
      let s₁ := match arg.2.2 0 0 with | Sum.inr s => s | Sum.inl _ => 0
      let xhat₁ := swEstimate e Pmat (arg.1 + x₃) s₁
      (regularFiberAssign (weakCondTypicalSet P₁₃ n ξ x₃)
        (modelFourTypeKey Pmat x₃) M xhat₁).getD arg.2.1 :=
    (Fin.cases_succ (0 : Fin 2)).trans Fin.cases_zero
  have hst := modelFourKey1_stats P₀ Pmat ξ hM
  rw [isRealizableEpsPK_def]
  refine ⟨PMF.toMeasure.isProbabilityMeasure Q, hn1, fun i ω ↦ termObs i ω.1, ρ, finInst,
    neInst, mρ, discρ, U, 1, Φ, fΦ, mΦ, dΦ, modelFourTranscript Pmat, dec,
    Measurable.of_discrete, fun _ ↦ Measurable.of_discrete, Measurable.of_discrete, ?_, ?_, ?_,
    Measurable.of_discrete, ?_⟩
  · have hcomp : (fun ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M ↦
        fun t i ↦ termObs i ω.1 t) = Prod.fst := by
      ext ω t i; exact termObs_apply i ω.1 t
    rw [hcomp, PMF.toMeasure_map _ _ Measurable.of_discrete, modelFourSamplePMF_def,
      pmf_prod_map_fst]
  · have hfun : (fun ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M ↦
        fun t i ↦ termObs i ω.1 t) = Prod.fst := by
      ext ω t i; exact termObs_apply i ω.1 t
    rw [hfun, modelFourSamplePMF_def]
    exact iIndepFun_triple_punit (iidSourceLaw P₀ n)
      (PMF.uniformFintype (Fin M)) (PMF.uniformFintype (Fin M))
  · rw [isInteractiveTranscript_iff]
    refine ⟨fun _ i arg ↦ if i = 0 then Sum.inr (Pmat *ᵥ arg.1) else
        if i = 1 then Sum.inl 0 else Sum.inl arg.1, fun ω _ i ↦ ?_⟩
    fin_cases i <;> simp [modelFourTranscript_apply]
  · rw [isEpsPrivateKey_iff]
    refine ⟨PMF.toMeasure.isProbabilityMeasure Q, hn1, Measurable.of_discrete,
      Measurable.of_discrete, fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
      hagree.trans (measureReal_mono fun ω hω i hi ↦ ?_), ?_, ?_⟩
    · rcases hi with rfl | rfl
      · change dec 0 (termObs 0 ω.1, U 0 ω, modelFourTranscript Pmat ω) =
          modelFourKey1 P₀ Pmat ξ M ω
        rw [hdec0, hU0]; simp [modelFourTranscript_apply, modelFourKey1_apply, P₁₃]
      · simp only [Set.mem_ofPred_eq] at hω
        change dec 1 (termObs 1 ω.1, U 1 ω, modelFourTranscript Pmat ω) =
          modelFourKey1 P₀ Pmat ξ M ω
        rw [hdec1, hU1, hω]
        simp [modelFourTranscript_apply, modelFourKey2_apply, P₁₃]
    · let g : (Fin n → ZMod 2) × (Fin m → ZMod 2) →
          ((j : {j : Fin 3 // j ∉ ({0, 1} : Set (Fin 3))}) → Fin n → ZMod 2) ×
          (∀ (t : Fin 1) (i : Fin 3), Φ t i) :=
        fun p ↦ (fun _ ↦ p.1, fun _ i ↦
          if i = 0 then Sum.inr p.2 else if i = 1 then Sum.inl 0 else Sum.inl p.1)
      have hfac : (fun ω : (Fin n → Fin 3 → ZMod 2) × Fin M × Fin M ↦
          (fun j : {j : Fin 3 // j ∉ ({0, 1} : Set (Fin 3))} ↦ termObs j.1 ω.1,
            modelFourTranscript Pmat ω)) =
          g ∘ fun ω ↦ (termObs 2 ω.1, Pmat *ᵥ termObs 0 ω.1) := by
        funext ω
        exact Prod.ext
          (by
            have hj2 : ∀ j : {j : Fin 3 // j ∉ ({0, 1} : Set (Fin 3))}, j.1 = 2 :=
              fun ⟨j, hj⟩ ↦ by
                fin_cases j
                · exact absurd (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) hj
                · exact absurd (by simp : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) hj
                · rfl
            funext j; simp [g, hj2 j])
          (by funext _ i; simp [g, modelFourTranscript_apply])
      have hle := bitMutualInfoRV_comp_le (P := Q.toMeasure) (f := id) (g := g)
        (U := modelFourKey1 P₀ Pmat ξ M)
        (V := fun ω ↦ (termObs 2 ω.1, Pmat *ᵥ termObs 0 ω.1))
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete Measurable.of_discrete
      rw [hst.2.2.2] at hle
      have h0 : bitMutualInfoRV (modelFourKey1 P₀ Pmat ξ M)
          (fun ω ↦ (fun j : {j : Fin 3 // j ∉ ({0, 1} : Set (Fin 3))} ↦ termObs j.1 ω.1,
            modelFourTranscript Pmat ω)) Q.toMeasure = 0 := by
        rw [hfac]
        exact le_antisymm hle (bitMutualInfoRV_nonneg _ _ _)
      rw [h0, mul_zero]; exact hε_nn
    · rw [hst.2.1]; exact sub_le_self _ hε_nn

end PKAnalysis

end Papers.arxiv_1008_2122

end
