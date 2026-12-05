module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid and Vanessa Didelez,
"Identifying the consequences of dynamic treatment strategies: A decision-theoretic overview",
Statistics Surveys 4 (2010), 184-231, DOI: 10.1214/10-SS081, arXiv:1010.3425 (v1),
https://arxiv.org/abs/1010.3425. Original paper copyright (c) 2010 A. Philip Dawid and
Vanessa Didelez, licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1010_3425.BackDoorStability

/-!
# Distributional Witnesses for Figure 6 Simple-Stability Influence Diagrams

Formalization of the probabilistic part of Section 7.2.3 of `arXiv:1010.3425v1`
(`apd_vd_reformatted.tex`), constructing explicit binary regime CPT families on both Figure 6
influence diagrams for which simple stability holds universally while both sequential randomization
and observational sequential irrelevance fail simultaneously, under standard Lean axioms.

## Main declarations

- **Figure 6 CPT families**: `paxTrial1CPT`, `isRegimeCPTFamily_paxTrial1CPT`, `paxTrial2CPT`,
  `isRegimeCPTFamily_paxTrial2CPT`.
- **Simple stability despite simultaneous violations**:
  `paxTrial1_simpleStable_and_violations`, `paxTrial2_simpleStable_and_violations`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:furtherex}`, `\label{fig:pax}`: `paxTrial1CPT`, `paxTrial2CPT`,
  `paxTrial1_simpleStable_and_violations`, `paxTrial2_simpleStable_and_violations`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section FigureSixDistributions

/-- Explicit binary regime CPT family on `influenceDiagram paxTrial1DomainDigraph (extActSet 2)`:
`U₁, U₂ ~ Unif{false, true}`, `U₃ = L₁ = L₂ = A₂ = false`, `A₁ = U₁` under `s = false` and
`A₁ = false` under `s = true`, and `Y = U₂`. -/
noncomputable def paxTrial1CPT (s : Bool) :
    ∀ w : ExtSeqVar 2,
      (∀ z : (domainDigraph (influenceDiagram paxTrial1DomainDigraph
          (extActSet 2))).inNeighborSet w,
        extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) z.1) →
      extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w → ℝ
  | Sum.inr 0, _, _ => 1 / 2
  | Sum.inr 1, _, _ => 1 / 2
  | Sum.inr 2, _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 0), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 1), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 2), pa, b =>
      let b' : Bool := b
      let u₂ : Bool := pa ⟨Sum.inr 1, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if b' = u₂ then 1 else 0
  | Sum.inl (Sum.inr 0), pa, b =>
      let b' : Bool := b
      let u₁ : Bool := pa ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if b' = (if s then false else u₁) then 1 else 0
  | Sum.inl (Sum.inr 1), _, b => let b' : Bool := b; if b' = false then 1 else 0

/-- Explicit binary regime CPT family on `influenceDiagram paxTrial2DomainDigraph (extActSet 2)`:
`U₁, U₂ ~ Unif{false, true}`, `U₃ = L₁ = A₁ = L₂ = false`, `A₂ = U₂` under `s = false` and
`A₂ = false` under `s = true`, and `Y = U₁`. -/
noncomputable def paxTrial2CPT (s : Bool) :
    ∀ w : ExtSeqVar 2,
      (∀ z : (domainDigraph (influenceDiagram paxTrial2DomainDigraph
          (extActSet 2))).inNeighborSet w,
        extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) z.1) →
      extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w → ℝ
  | Sum.inr 0, _, _ => 1 / 2
  | Sum.inr 1, _, _ => 1 / 2
  | Sum.inr 2, _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 0), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 1), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 2), pa, b =>
      let b' : Bool := b
      let u₁ : Bool := pa ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if b' = u₁ then 1 else 0
  | Sum.inl (Sum.inr 0), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inr 1), pa, b =>
      let b' : Bool := b
      let u₂ : Bool := pa ⟨Sum.inr 1, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if b' = (if s then false else u₂) then 1 else 0

private lemma isProbDist_bool_half : IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ)) := by
  rw [isProbDist_iff]; refine ⟨fun _ ↦ by norm_num, ?_⟩; rw [Fintype.sum_bool]; norm_num

private lemma isProbDist_bool_point (target : Bool) :
    IsProbDist (fun b : Bool ↦ if b = target then (1 : ℝ) else 0) := by
  rw [isProbDist_iff]; refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
  rw [Fintype.sum_bool]; cases target <;> simp

/-- `paxTrial1CPT` is a valid `IsRegimeCPTFamily` on
`influenceDiagram paxTrial1DomainDigraph (extActSet 2)`. -/
theorem isRegimeCPTFamily_paxTrial1CPT :
    IsRegimeCPTFamily (influenceDiagram paxTrial1DomainDigraph (extActSet 2))
      paxTrial1CPT := by
  refine ⟨fun s w pa ↦ ?_, fun w hn _ _ ↦ ?_⟩
  · rcases w with (i | j) | k
    · fin_cases i <;> dsimp only [paxTrial1CPT]
      exacts [isProbDist_bool_point false, isProbDist_bool_point false, isProbDist_bool_point _]
    · fin_cases j <;> dsimp only [paxTrial1CPT]
      exacts [isProbDist_bool_point _, isProbDist_bool_point false]
    · fin_cases k <;> dsimp only [paxTrial1CPT]
      exacts [isProbDist_bool_half, isProbDist_bool_half, isProbDist_bool_point false]
  · rcases w with (i | j) | k
    · fin_cases i <;> rfl
    · fin_cases j
      · exact (hn ⟨0, rfl⟩).elim
      · rfl
    · fin_cases k <;> rfl

/-- `paxTrial2CPT` is a valid `IsRegimeCPTFamily` on
`influenceDiagram paxTrial2DomainDigraph (extActSet 2)`. -/
theorem isRegimeCPTFamily_paxTrial2CPT :
    IsRegimeCPTFamily (influenceDiagram paxTrial2DomainDigraph (extActSet 2))
      paxTrial2CPT := by
  refine ⟨fun s w pa ↦ ?_, fun w hn _ _ ↦ ?_⟩
  · rcases w with (i | j) | k
    · fin_cases i <;> dsimp only [paxTrial2CPT]
      exacts [isProbDist_bool_point false, isProbDist_bool_point false, isProbDist_bool_point _]
    · fin_cases j <;> dsimp only [paxTrial2CPT]
      exacts [isProbDist_bool_point false, isProbDist_bool_point _]
    · fin_cases k <;> dsimp only [paxTrial2CPT]
      exacts [isProbDist_bool_half, isProbDist_bool_half, isProbDist_bool_point false]
  · rcases w with (i | j) | k
    · fin_cases i <;> rfl
    · fin_cases j
      · rfl
      · exact (hn ⟨1, rfl⟩).elim
    · fin_cases k <;> rfl

private lemma prod_extSeqVar_two (f : ExtSeqVar 2 → ℝ) :
    (∏ w : ExtSeqVar 2, f w) =
      f (Sum.inl (Sum.inl 0)) * f (Sum.inl (Sum.inl 1)) * f (Sum.inl (Sum.inl 2)) *
        f (Sum.inl (Sum.inr 0)) * f (Sum.inl (Sum.inr 1)) *
        f (Sum.inr 0) * f (Sum.inr 1) * f (Sum.inr 2) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two,
    Fin.prod_univ_three]
  ring

private def fourPointConfig (a₁Val a₂Val yVal : Bool → Bool → Bool) (q : Bool × Bool) :
    ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w
  | Sum.inl (Sum.inl 0) => false
  | Sum.inl (Sum.inl 1) => false
  | Sum.inl (Sum.inl 2) => yVal q.1 q.2
  | Sum.inl (Sum.inr 0) => a₁Val q.1 q.2
  | Sum.inl (Sum.inr 1) => a₂Val q.1 q.2
  | Sum.inr 0 => q.1
  | Sum.inr 1 => q.2
  | Sum.inr 2 => false

private lemma fourPointConfig_inj (a₁Val a₂Val yVal : Bool → Bool → Bool) :
    Injective (fourPointConfig a₁Val a₂Val yVal) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Prod.ext (congrFun h (Sum.inr 0)) (congrFun h (Sum.inr 1))

private lemma sum_fourPoint_support (a₁Val a₂Val yVal : Bool → Bool → Bool)
    (p : (∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) → ℝ)
    (hp_eq : ∀ x, p x =
      if (show Bool from x (Sum.inl (Sum.inl 0))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 1))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 2))) =
            yVal (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inr 1)) ∧
          (show Bool from x (Sum.inl (Sum.inr 0))) =
            a₁Val (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inr 1)) ∧
          (show Bool from x (Sum.inl (Sum.inr 1))) =
            a₂Val (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inr 1)) ∧
          (show Bool from x (Sum.inr 2)) = false
      then (1 / 4 : ℝ) else 0)
    (P : (∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) → Prop)
    [DecidablePred P] :
    (∑ x, if P x then p x else 0) =
      (if P (fourPointConfig a₁Val a₂Val yVal (false, false)) then (1 / 4 : ℝ) else 0) +
      (if P (fourPointConfig a₁Val a₂Val yVal (false, true)) then (1 / 4 : ℝ) else 0) +
      (if P (fourPointConfig a₁Val a₂Val yVal (true, false)) then (1 / 4 : ℝ) else 0) +
      (if P (fourPointConfig a₁Val a₂Val yVal (true, true)) then (1 / 4 : ℝ) else 0) := by
  classical
  let f := fourPointConfig a₁Val a₂Val yVal
  have hinj : Injective f := fourPointConfig_inj a₁Val a₂Val yVal
  have hsub : (∑ x, if P x then p x else 0) =
      ∑ x ∈ Finset.univ.image f, if P x then p x else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    rw [Finset.mem_image] at hx; push Not at hx
    have hp0 : p x = 0 := by
      rw [hp_eq x]
      refine ite_eq_right fun ⟨hl0, hl1, hy, ha1, ha2, hu3⟩ ↦
        hx (x (Sum.inr 0), x (Sum.inr 1)) (Finset.mem_univ _) (funext fun w ↦ ?_)
      rcases w with (i | j) | k
      · fin_cases i <;> dsimp only [f, fourPointConfig]
        exacts [hl0.symm, hl1.symm, hy.symm]
      · fin_cases j <;> dsimp only [f, fourPointConfig]
        exacts [ha1.symm, ha2.symm]
      · fin_cases k <;> dsimp only [f, fourPointConfig]
        exacts [rfl, rfl, hu3.symm]
    rw [hp0, ite_self]
  have hval : ∀ q : Bool × Bool, p (f q) = 1 / 4 := fun ⟨u₁, u₂⟩ ↦ by
    rw [hp_eq]; exact ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ hinj h, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, hval, hval, hval, hval]
  ring

private lemma ite_one_zero_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_one_zero_mul_quarter (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) * (1 / 4 : ℝ) = if P then 1 / 4 else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma idRegimeDist_paxTrial1CPT_false_eq
    (x : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) :
    idRegimeDist (influenceDiagram paxTrial1DomainDigraph (extActSet 2))
        paxTrial1CPT false x =
      if (show Bool from x (Sum.inl (Sum.inl 0))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 1))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 2))) = (show Bool from x (Sum.inr 1)) ∧
          (show Bool from x (Sum.inl (Sum.inr 0))) = (show Bool from x (Sum.inr 0)) ∧
          (show Bool from x (Sum.inl (Sum.inr 1))) = false ∧
          (show Bool from x (Sum.inr 2)) = false
      then (1 / 4 : ℝ) else 0 := by
  rw [idRegimeDist_apply, prod_extSeqVar_two]
  dsimp only [paxTrial1CPT]
  let l₀ : Bool := x (Sum.inl (Sum.inl 0))
  let l₁ : Bool := x (Sum.inl (Sum.inl 1))
  let y : Bool := x (Sum.inl (Sum.inl 2))
  let a₁ : Bool := x (Sum.inl (Sum.inr 0))
  let a₂ : Bool := x (Sum.inl (Sum.inr 1))
  let u₁ : Bool := x (Sum.inr 0)
  let u₂ : Bool := x (Sum.inr 1)
  let u₃ : Bool := x (Sum.inr 2)
  change (if l₀ = false then (1 : ℝ) else 0) * (if l₁ = false then 1 else 0) *
      (if y = u₂ then 1 else 0) * (if a₁ = u₁ then 1 else 0) *
      (if a₂ = false then 1 else 0) * (1 / 2) * (1 / 2) * (if u₃ = false then 1 else 0) =
    if l₀ = false ∧ l₁ = false ∧ y = u₂ ∧ a₁ = u₁ ∧ a₂ = false ∧ u₃ = false then 1 / 4 else 0
  have hmul_eq : ∀ a b c d e f : ℝ,
      a * b * c * d * e * (1 / 2 : ℝ) * (1 / 2) * f = (a * b * c * d * e * f) * (1 / 4) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hmul_eq, ite_one_zero_mul, ite_one_zero_mul, ite_one_zero_mul, ite_one_zero_mul,
    ite_one_zero_mul, ite_one_zero_mul_quarter]
  refine ite_congr (propext ⟨fun h ↦
      ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h ↦ ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma idRegimeDist_paxTrial2CPT_false_eq
    (x : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) :
    idRegimeDist (influenceDiagram paxTrial2DomainDigraph (extActSet 2))
        paxTrial2CPT false x =
      if (show Bool from x (Sum.inl (Sum.inl 0))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 1))) = false ∧
          (show Bool from x (Sum.inl (Sum.inl 2))) = (show Bool from x (Sum.inr 0)) ∧
          (show Bool from x (Sum.inl (Sum.inr 0))) = false ∧
          (show Bool from x (Sum.inl (Sum.inr 1))) = (show Bool from x (Sum.inr 1)) ∧
          (show Bool from x (Sum.inr 2)) = false
      then (1 / 4 : ℝ) else 0 := by
  rw [idRegimeDist_apply, prod_extSeqVar_two]
  dsimp only [paxTrial2CPT]
  let l₀ : Bool := x (Sum.inl (Sum.inl 0))
  let l₁ : Bool := x (Sum.inl (Sum.inl 1))
  let y : Bool := x (Sum.inl (Sum.inl 2))
  let a₁ : Bool := x (Sum.inl (Sum.inr 0))
  let a₂ : Bool := x (Sum.inl (Sum.inr 1))
  let u₁ : Bool := x (Sum.inr 0)
  let u₂ : Bool := x (Sum.inr 1)
  let u₃ : Bool := x (Sum.inr 2)
  change (if l₀ = false then (1 : ℝ) else 0) * (if l₁ = false then 1 else 0) *
      (if y = u₁ then 1 else 0) * (if a₁ = false then 1 else 0) *
      (if a₂ = u₂ then 1 else 0) * (1 / 2) * (1 / 2) * (if u₃ = false then 1 else 0) =
    if l₀ = false ∧ l₁ = false ∧ y = u₁ ∧ a₁ = false ∧ a₂ = u₂ ∧ u₃ = false then 1 / 4 else 0
  have hmul_eq : ∀ a b c d e f : ℝ,
      a * b * c * d * e * (1 / 2 : ℝ) * (1 / 2) * f = (a * b * c * d * e * f) * (1 / 4) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hmul_eq, ite_one_zero_mul, ite_one_zero_mul, ite_one_zero_mul, ite_one_zero_mul,
    ite_one_zero_mul, ite_one_zero_mul_quarter]
  refine ite_congr (propext ⟨fun h ↦
      ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h ↦ ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma not_hasSeqRandomization_paxTrial1 :
    let hD₁ := isAcyclic_influenceDiagram isAcyclic_paxTrial1DomainDigraph (extActSet 2)
    let hp₁ := fun s ↦ isProbDist_idRegimeDist hD₁ isRegimeCPTFamily_paxTrial1CPT s
    ¬ HasSeqRandomization hp₁ := by
  classical
  intro hD₁ hp₁ hSR
  let D₁ := influenceDiagram paxTrial1DomainDigraph (extActSet 2)
  let x₀ : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    fun | Sum.inl (Sum.inl _) => false | Sum.inl (Sum.inr _) => false | Sum.inr _ => false
  have hmarg : ∀ T : Set (ExtSeqVar 2),
      cylinderMarginal (idRegimeDist D₁ paxTrial1CPT false) T x₀ =
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (false, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (false, true) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (true, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (true, true) w = x₀ w then (1 / 4 : ℝ) else 0) := fun T ↦ by
    rw [cylinderMarginal_eq_sum]
    exact sum_fourPoint_support _ _ _ _ idRegimeDist_paxTrial1CPT_false_eq _
  have hdisj : Disjoint ({Sum.inl (Sum.inr (0 : Fin 2))} : Set (ExtSeqVar 2))
      (confounderPrefix 2 1) := by simp
  have h0 := allRegimesCondIndep_iff.mp (hSR 0) false
  change configCondIndep (hp₁ false) {Sum.inl (Sum.inr (0 : Fin 2))}
    (confounderPrefix 2 1) (extObsHistBeforeAct 2 0) at h0
  have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp₁ false) hdisj).mp h0 x₀
  have evalT : ∀ T : Set (ExtSeqVar 2),
      (∀ q : Bool × Bool,
        (∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) q w =
          x₀ w) ↔
        ((Sum.inl (Sum.inr 0) ∈ T → q.1 = false) ∧ (Sum.inr 0 ∈ T → q.1 = false))) →
      cylinderMarginal (idRegimeDist D₁ paxTrial1CPT false) T x₀ =
        (if (Sum.inl (Sum.inr 0) ∈ T → false = false) ∧ (Sum.inr 0 ∈ T → false = false)
          then (1 / 4 : ℝ) else 0) +
        (if (Sum.inl (Sum.inr 0) ∈ T → false = false) ∧ (Sum.inr 0 ∈ T → false = false)
          then (1 / 4 : ℝ) else 0) +
        (if (Sum.inl (Sum.inr 0) ∈ T → true = false) ∧ (Sum.inr 0 ∈ T → true = false)
          then (1 / 4 : ℝ) else 0) +
        (if (Sum.inl (Sum.inr 0) ∈ T → true = false) ∧ (Sum.inr 0 ∈ T → true = false)
          then (1 / 4 : ℝ) else 0) := fun T hT ↦ by
    rw [hmarg T]; simp only [hT]
  have hcond : ∀ (T : Set (ExtSeqVar 2)),
      T ⊆ {Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl 0)} →
      ∀ q : Bool × Bool,
        (∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) q w =
          x₀ w) ↔
        ((Sum.inl (Sum.inr 0) ∈ T → q.1 = false) ∧ (Sum.inr 0 ∈ T → q.1 = false)) := by
    intro T hsub ⟨u₁, u₂⟩
    refine ⟨fun h ↦ ⟨fun ha ↦ h _ ha, fun hu ↦ h _ hu⟩, fun ⟨ha, hu⟩ w hw ↦ ?_⟩
    rcases hsub hw with rfl | rfl | rfl
    · exact (ha hw : u₁ = false)
    · exact (hu hw : u₁ = false)
    · rfl
  have hsub_all : {Sum.inl (Sum.inr (0 : Fin 2))} ∪ confounderPrefix 2 1 ∪
      extObsHistBeforeAct 2 0 ⊆ {Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl 0)} := by
    rintro w ((rfl | hwB) | hwC)
    · exact .inl rfl
    · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hwB
      exact .inr (.inl (congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.mp hk))))
    · obtain ⟨v, hv, rfl⟩ := hwC
      rcases v with i' | j'
      · exact .inr (.inr (congrArg (Sum.inl ∘ Sum.inl)
          (Fin.ext (Nat.le_zero.mp (inl_mem_histBeforeAct_iff.mp hv)))))
      · exact absurd (inr_mem_histBeforeAct_iff.mp hv) (Nat.not_lt_zero _)
  rw [evalT _ (hcond _ hsub_all),
    evalT _ (hcond _ (Set.subset_union_right.trans hsub_all)),
    evalT _ (hcond _ ((Set.union_subset_union_left _ Set.subset_union_left).trans hsub_all)),
    evalT _ (hcond _ ((Set.union_subset_union_left _ Set.subset_union_right).trans hsub_all))]
    at hmul
  have ha_in : Sum.inl (Sum.inr (0 : Fin 2)) ∈
      ({Sum.inl (Sum.inr 0)} : Set (ExtSeqVar 2)) ∪ confounderPrefix 2 1 ∪
        extObsHistBeforeAct 2 0 := .inl (.inl rfl)
  have ha_ac : Sum.inl (Sum.inr (0 : Fin 2)) ∈
      ({Sum.inl (Sum.inr 0)} : Set (ExtSeqVar 2)) ∪ extObsHistBeforeAct 2 0 := .inl rfl
  have hu_bc : (Sum.inr 0 : ExtSeqVar 2) ∈ confounderPrefix 2 1 ∪ extObsHistBeforeAct 2 0 :=
    .inl (inr_mem_confounderPrefix_iff.mpr (by decide))
  have ha_not_c : Sum.inl (Sum.inr (0 : Fin 2)) ∉ extObsHistBeforeAct 2 0 := by simp
  have hu_not_c : (Sum.inr 0 : ExtSeqVar 2) ∉ extObsHistBeforeAct 2 0 := by simp
  simp only [ha_in, ha_ac, hu_bc, ha_not_c, hu_not_c, IsEmpty.forall_iff, true_implies,
    and_true, true_and, Bool.true_eq_false, ↓reduceIte] at hmul
  norm_num at hmul

private lemma not_hasObsSeqIrrelevance_paxTrial1 :
    let hD₁ := isAcyclic_influenceDiagram isAcyclic_paxTrial1DomainDigraph (extActSet 2)
    let hp₁ := fun s ↦ isProbDist_idRegimeDist hD₁ isRegimeCPTFamily_paxTrial1CPT s
    ¬ HasObsSeqIrrelevance hp₁ false := by
  classical
  intro hD₁ hp₁ hSI
  let D₁ := influenceDiagram paxTrial1DomainDigraph (extActSet 2)
  let x₀ : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    fun | Sum.inl (Sum.inl _) => false | Sum.inl (Sum.inr _) => false | Sum.inr _ => false
  have hmarg : ∀ T : Set (ExtSeqVar 2),
      cylinderMarginal (idRegimeDist D₁ paxTrial1CPT false) T x₀ =
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (false, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (false, true) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (true, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂)
            (true, true) w = x₀ w then (1 / 4 : ℝ) else 0) := fun T ↦ by
    rw [cylinderMarginal_eq_sum]
    exact sum_fourPoint_support _ _ _ _ idRegimeDist_paxTrial1CPT_false_eq _
  have hdisj : Disjoint ({Sum.inl (Sum.inl (2 : Fin 3))} : Set (ExtSeqVar 2))
      (confounderPrefix 2 2) := by simp
  have h2 := withinRegimeCondIndep_iff.mp (hSI 2)
  change configCondIndep (hp₁ false) {Sum.inl (Sum.inl (2 : Fin 3))}
    (confounderPrefix 2 2) (extObsHistAfterAct 2 2) at h2
  have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp₁ false) hdisj).mp h2 x₀
  have hcond : ∀ (T : Set (ExtSeqVar 2)),
      extObsHistAfterAct 2 2 ⊆ T →
      T ⊆ {Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 →
      ∀ q : Bool × Bool,
        (∀ w ∈ T, fourPointConfig (fun u₁ _ ↦ u₁) (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) q w =
          x₀ w) ↔
        (q.1 = false ∧ ((Sum.inl (Sum.inl 2) ∈ T ∨ Sum.inr 1 ∈ T) → q.2 = false)) := by
    intro T hlow hhigh ⟨u₁, u₂⟩
    refine ⟨fun h ↦ ⟨(h (Sum.inl (Sum.inr 0)) (hlow (by simp)) : u₁ = false), fun hor ↦
      hor.elim (fun hy ↦ (h _ hy : u₂ = false)) (fun hu2 ↦ (h _ hu2 : u₂ = false))⟩,
      fun ⟨hu1, hu2⟩ w hw ↦ ?_⟩
    rcases hhigh hw with (rfl | hwB) | hwC
    · exact (hu2 (.inl hw) : u₂ = false)
    · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hwB
      fin_cases k
      · exact (hu1 : u₁ = false)
      · exact (hu2 (.inr hw) : u₂ = false)
      · exact absurd hk (by decide)
    · obtain ⟨v, hv, rfl⟩ := hwC
      rcases v with i' | j'
      · fin_cases i'
        · rfl
        · rfl
        · exact absurd (inl_mem_histAfterAct_iff.mp hv) (by decide)
      · fin_cases j'
        · exact (hu1 : u₁ = false)
        · rfl
  have h1 := hmarg ({Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2)
  have h2' := hmarg (extObsHistAfterAct 2 2)
  have h3 := hmarg ({Sum.inl (Sum.inl 2)} ∪ extObsHistAfterAct 2 2)
  have h4 := hmarg (confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2)
  simp only [hcond _ Set.subset_union_right Set.Subset.rfl,
    hcond _ Set.Subset.rfl Set.subset_union_right,
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_left),
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_right)]
    at h1 h2' h3 h4
  have hy_in_abc : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 := .inl (.inl rfl)
  have hy_in_ac : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inl 2)} ∪ extObsHistAfterAct 2 2 := .inl rfl
  have hu1_in_bc : (Sum.inr 1 : ExtSeqVar 2) ∈ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 :=
    .inl (inr_mem_confounderPrefix_iff.mpr (by decide))
  have hy_not_c : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∉ extObsHistAfterAct 2 2 := by simp
  have hu1_not_c : (Sum.inr 1 : ExtSeqVar 2) ∉ extObsHistAfterAct 2 2 := by simp
  simp only [hy_in_abc, hy_in_ac, hu1_in_bc, hy_not_c, hu1_not_c, true_or, or_true, or_self,
    IsEmpty.forall_iff, true_implies, and_true, Bool.true_eq_false, false_and, ↓reduceIte]
    at h1 h2' h3 h4
  rw [h1, h2', h3, h4] at hmul; norm_num at hmul

universe u v in
private lemma paxTrial1_univ_aux
    {L : Fin 3 → Type u} {A : Fin 2 → Type u} {U : Fin 3 → Type u} {S : Type v}
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
    {K : S → ∀ w : ExtSeqVar 2,
      (∀ z : (domainDigraph (influenceDiagram paxTrial1DomainDigraph
        (extActSet 2))).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily (influenceDiagram paxTrial1DomainDigraph (extActSet 2)) K) :
    IsExtendedStable (idRegimeDist (influenceDiagram paxTrial1DomainDigraph (extActSet 2)) K) ∧
      IsSimpleStable
        (extObsMarginalDist
          (idRegimeDist (influenceDiagram paxTrial1DomainDigraph (extActSet 2)) K)) := by
  let hD₁ := isAcyclic_influenceDiagram isAcyclic_paxTrial1DomainDigraph (extActSet 2)
  have hp := fun s ↦ isProbDist_idRegimeDist hD₁ hK s
  refine ⟨isExtendedStable_idRegimeDist_influenceDiagram
    isExtSeqOrdered_paxTrial1DomainDigraph hK,
    (isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦ ?_⟩
  have hsep := isMoralSeparated_paxTrial1_all_stages i
  rw [← Set.image_singleton] at hsep
  exact crossRegimeIndep_idRegimeDist_of_isMoralSeparated hD₁ hK hsep

universe u v in
/-- **First Figure 6 example (`paxTrial1DomainDigraph`)**:
(a) for *every* regime CPT family `K` on `influenceDiagram paxTrial1DomainDigraph (extActSet 2)`,
both `IsExtendedStable` and `IsSimpleStable (extObsMarginalDist ...)` hold; and
(b) for the concrete binary family `paxTrial1CPT`, both `HasSeqRandomization` and
`HasObsSeqIrrelevance` fail simultaneously. -/
theorem paxTrial1_simpleStable_and_violations :
    let D₁ := influenceDiagram paxTrial1DomainDigraph (extActSet 2)
    let hD₁ := isAcyclic_influenceDiagram isAcyclic_paxTrial1DomainDigraph (extActSet 2)
    let hp₁ := fun s ↦ isProbDist_idRegimeDist hD₁ isRegimeCPTFamily_paxTrial1CPT s
    (∀ {L : Fin 3 → Type u} {A : Fin 2 → Type u} {U : Fin 3 → Type u} {S : Type v}
        [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
        [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
        {K : S → ∀ w : ExtSeqVar 2,
          (∀ z : (domainDigraph D₁).inNeighborSet w, extSeqSpace L A U z.1) →
            extSeqSpace L A U w → ℝ},
        IsRegimeCPTFamily D₁ K →
          IsExtendedStable (idRegimeDist D₁ K) ∧
            IsSimpleStable (extObsMarginalDist (idRegimeDist D₁ K))) ∧
      IsExtendedStable (idRegimeDist D₁ paxTrial1CPT) ∧
      IsSimpleStable (extObsMarginalDist (idRegimeDist D₁ paxTrial1CPT)) ∧
      ¬ HasSeqRandomization hp₁ ∧
      ¬ HasObsSeqIrrelevance hp₁ false := by
  intro D₁ hD₁ hp₁
  obtain ⟨hES₁, hSS₁⟩ := paxTrial1_univ_aux isRegimeCPTFamily_paxTrial1CPT
  exact ⟨fun hK ↦ paxTrial1_univ_aux hK, hES₁, hSS₁, not_hasSeqRandomization_paxTrial1,
    not_hasObsSeqIrrelevance_paxTrial1⟩

private lemma not_hasSeqRandomization_paxTrial2 :
    let hD₂ := isAcyclic_influenceDiagram isAcyclic_paxTrial2DomainDigraph (extActSet 2)
    let hp₂ := fun s ↦ isProbDist_idRegimeDist hD₂ isRegimeCPTFamily_paxTrial2CPT s
    ¬ HasSeqRandomization hp₂ := by
  classical
  intro hD₂ hp₂ hSR
  let D₂ := influenceDiagram paxTrial2DomainDigraph (extActSet 2)
  let x₀ : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    fun | Sum.inl (Sum.inl _) => false | Sum.inl (Sum.inr _) => false | Sum.inr _ => false
  have hmarg : ∀ T : Set (ExtSeqVar 2),
      cylinderMarginal (idRegimeDist D₂ paxTrial2CPT false) T x₀ =
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (false, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (false, true) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (true, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (true, true) w = x₀ w then (1 / 4 : ℝ) else 0) := fun T ↦ by
    rw [cylinderMarginal_eq_sum]
    exact sum_fourPoint_support _ _ _ _ idRegimeDist_paxTrial2CPT_false_eq _
  have hdisj : Disjoint ({Sum.inl (Sum.inr (1 : Fin 2))} : Set (ExtSeqVar 2))
      (confounderPrefix 2 2) := by simp
  have h1_ci := allRegimesCondIndep_iff.mp (hSR 1) false
  change configCondIndep (hp₂ false) {Sum.inl (Sum.inr (1 : Fin 2))}
    (confounderPrefix 2 2) (extObsHistBeforeAct 2 1) at h1_ci
  have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp₂ false) hdisj).mp h1_ci x₀
  have hcond : ∀ (T : Set (ExtSeqVar 2)),
      extObsHistBeforeAct 2 1 ⊆ T →
      T ⊆ {Sum.inl (Sum.inr 1)} ∪ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1 →
      ∀ q : Bool × Bool,
        (∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁) q w =
          x₀ w) ↔
        ((Sum.inr 0 ∈ T → q.1 = false) ∧
          ((Sum.inl (Sum.inr 1) ∈ T ∨ Sum.inr 1 ∈ T) → q.2 = false)) := by
    intro T _ hhigh ⟨u₁, u₂⟩
    refine ⟨fun h ↦ ⟨fun hu0 ↦ (h _ hu0 : u₁ = false), fun hor ↦
      hor.elim (fun ha ↦ (h _ ha : u₂ = false)) (fun hu1 ↦ (h _ hu1 : u₂ = false))⟩,
      fun ⟨hu0, hu1⟩ w hw ↦ ?_⟩
    rcases hhigh hw with (rfl | hwB) | hwC
    · exact (hu1 (.inl hw) : u₂ = false)
    · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hwB
      fin_cases k
      · exact (hu0 hw : u₁ = false)
      · exact (hu1 (.inr hw) : u₂ = false)
      · exact absurd hk (by decide)
    · obtain ⟨v, hv, rfl⟩ := hwC
      rcases v with i' | j'
      · fin_cases i'
        · rfl
        · rfl
        · exact absurd (inl_mem_histBeforeAct_iff.mp hv) (by decide)
      · fin_cases j'
        · rfl
        · exact absurd (inr_mem_histBeforeAct_iff.mp hv) (by decide)
  have h1 := hmarg ({Sum.inl (Sum.inr 1)} ∪ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1)
  have h2 := hmarg (extObsHistBeforeAct 2 1)
  have h3 := hmarg ({Sum.inl (Sum.inr 1)} ∪ extObsHistBeforeAct 2 1)
  have h4 := hmarg (confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1)
  simp only [hcond _ Set.subset_union_right Set.Subset.rfl,
    hcond _ Set.Subset.rfl Set.subset_union_right,
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_left),
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_right)]
    at h1 h2 h3 h4
  have hu0_in_abc : (Sum.inr 0 : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inr 1)} ∪ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1 :=
    .inl (.inr (inr_mem_confounderPrefix_iff.mpr (by decide)))
  have ha1_in_abc : (Sum.inl (Sum.inr 1) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inr 1)} ∪ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1 := .inl (.inl rfl)
  have ha1_in_ac : (Sum.inl (Sum.inr 1) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inr 1)} ∪ extObsHistBeforeAct 2 1 := .inl rfl
  have hu0_not_ac : (Sum.inr 0 : ExtSeqVar 2) ∉
      {Sum.inl (Sum.inr 1)} ∪ extObsHistBeforeAct 2 1 := by simp
  have hu0_in_bc : (Sum.inr 0 : ExtSeqVar 2) ∈ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1 :=
    .inl (inr_mem_confounderPrefix_iff.mpr (by decide))
  have hu1_in_bc : (Sum.inr 1 : ExtSeqVar 2) ∈ confounderPrefix 2 2 ∪ extObsHistBeforeAct 2 1 :=
    .inl (inr_mem_confounderPrefix_iff.mpr (by decide))
  have hu0_not_c : (Sum.inr 0 : ExtSeqVar 2) ∉ extObsHistBeforeAct 2 1 := by simp
  have hu1_not_c : (Sum.inr 1 : ExtSeqVar 2) ∉ extObsHistBeforeAct 2 1 := by simp
  have ha1_not_c : (Sum.inl (Sum.inr 1) : ExtSeqVar 2) ∉ extObsHistBeforeAct 2 1 := by simp
  simp only [hu0_in_abc, ha1_in_abc, ha1_in_ac, hu0_not_ac, hu0_in_bc, hu1_in_bc, hu0_not_c,
    hu1_not_c, ha1_not_c, true_or, or_true, or_self, IsEmpty.forall_iff, true_implies, and_true,
    true_and, Bool.true_eq_false, false_and, ↓reduceIte] at h1 h2 h3 h4
  rw [h1, h2, h3, h4] at hmul; norm_num at hmul

private lemma not_hasObsSeqIrrelevance_paxTrial2 :
    let hD₂ := isAcyclic_influenceDiagram isAcyclic_paxTrial2DomainDigraph (extActSet 2)
    let hp₂ := fun s ↦ isProbDist_idRegimeDist hD₂ isRegimeCPTFamily_paxTrial2CPT s
    ¬ HasObsSeqIrrelevance hp₂ false := by
  classical
  intro hD₂ hp₂ hSI
  let D₂ := influenceDiagram paxTrial2DomainDigraph (extActSet 2)
  let x₀ : ∀ w : ExtSeqVar 2, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    fun | Sum.inl (Sum.inl _) => false | Sum.inl (Sum.inr _) => false | Sum.inr _ => false
  have hmarg : ∀ T : Set (ExtSeqVar 2),
      cylinderMarginal (idRegimeDist D₂ paxTrial2CPT false) T x₀ =
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (false, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (false, true) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (true, false) w = x₀ w then (1 / 4 : ℝ) else 0) +
        (if ∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁)
            (true, true) w = x₀ w then (1 / 4 : ℝ) else 0) := fun T ↦ by
    rw [cylinderMarginal_eq_sum]
    exact sum_fourPoint_support _ _ _ _ idRegimeDist_paxTrial2CPT_false_eq _
  have hdisj : Disjoint ({Sum.inl (Sum.inl (2 : Fin 3))} : Set (ExtSeqVar 2))
      (confounderPrefix 2 2) := by simp
  have h2_ci := withinRegimeCondIndep_iff.mp (hSI 2)
  change configCondIndep (hp₂ false) {Sum.inl (Sum.inl (2 : Fin 3))}
    (confounderPrefix 2 2) (extObsHistAfterAct 2 2) at h2_ci
  have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp₂ false) hdisj).mp h2_ci x₀
  have hcond : ∀ (T : Set (ExtSeqVar 2)),
      extObsHistAfterAct 2 2 ⊆ T →
      T ⊆ {Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 →
      ∀ q : Bool × Bool,
        (∀ w ∈ T, fourPointConfig (fun _ _ ↦ false) (fun _ u₂ ↦ u₂) (fun u₁ _ ↦ u₁) q w =
          x₀ w) ↔
        (((Sum.inl (Sum.inl 2) ∈ T ∨ Sum.inr 0 ∈ T) → q.1 = false) ∧ q.2 = false) := by
    intro T hlow hhigh ⟨u₁, u₂⟩
    refine ⟨fun h ↦ ⟨fun hor ↦ hor.elim (fun hy ↦ (h _ hy : u₁ = false))
        (fun hu0 ↦ (h _ hu0 : u₁ = false)),
      (h (Sum.inl (Sum.inr 1)) (hlow (by simp)) : u₂ = false)⟩, fun ⟨hu0, hu2⟩ w hw ↦ ?_⟩
    rcases hhigh hw with (rfl | hwB) | hwC
    · exact (hu0 (.inl hw) : u₁ = false)
    · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hwB
      fin_cases k
      · exact (hu0 (.inr hw) : u₁ = false)
      · exact (hu2 : u₂ = false)
      · exact absurd hk (by decide)
    · obtain ⟨v, hv, rfl⟩ := hwC
      rcases v with i' | j'
      · fin_cases i'
        · rfl
        · rfl
        · exact absurd (inl_mem_histAfterAct_iff.mp hv) (by decide)
      · fin_cases j'
        · rfl
        · exact (hu2 : u₂ = false)
  have h1 := hmarg ({Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2)
  have h2' := hmarg (extObsHistAfterAct 2 2)
  have h3 := hmarg ({Sum.inl (Sum.inl 2)} ∪ extObsHistAfterAct 2 2)
  have h4 := hmarg (confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2)
  simp only [hcond _ Set.subset_union_right Set.Subset.rfl,
    hcond _ Set.Subset.rfl Set.subset_union_right,
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_left),
    hcond _ Set.subset_union_right (Set.union_subset_union_left _ Set.subset_union_right)]
    at h1 h2' h3 h4
  have hy_in_abc : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inl 2)} ∪ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 := .inl (.inl rfl)
  have hy_in_ac : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∈
      {Sum.inl (Sum.inl 2)} ∪ extObsHistAfterAct 2 2 := .inl rfl
  have hu0_in_bc : (Sum.inr 0 : ExtSeqVar 2) ∈ confounderPrefix 2 2 ∪ extObsHistAfterAct 2 2 :=
    .inl (inr_mem_confounderPrefix_iff.mpr (by decide))
  have hy_not_c : (Sum.inl (Sum.inl 2) : ExtSeqVar 2) ∉ extObsHistAfterAct 2 2 := by simp
  have hu0_not_c : (Sum.inr 0 : ExtSeqVar 2) ∉ extObsHistAfterAct 2 2 := by simp
  simp only [hy_in_abc, hy_in_ac, hu0_in_bc, hy_not_c, hu0_not_c, true_or, or_true, or_self,
    IsEmpty.forall_iff, true_implies, true_and, Bool.true_eq_false, and_false, ↓reduceIte]
    at h1 h2' h3 h4
  rw [h1, h2', h3, h4] at hmul; norm_num at hmul

universe u v in
private lemma paxTrial2_univ_aux
    {L : Fin 3 → Type u} {A : Fin 2 → Type u} {U : Fin 3 → Type u} {S : Type v}
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
    {K : S → ∀ w : ExtSeqVar 2,
      (∀ z : (domainDigraph (influenceDiagram paxTrial2DomainDigraph
        (extActSet 2))).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily (influenceDiagram paxTrial2DomainDigraph (extActSet 2)) K) :
    IsExtendedStable (idRegimeDist (influenceDiagram paxTrial2DomainDigraph (extActSet 2)) K) ∧
      IsSimpleStable
        (extObsMarginalDist
          (idRegimeDist (influenceDiagram paxTrial2DomainDigraph (extActSet 2)) K)) := by
  let hD₂ := isAcyclic_influenceDiagram isAcyclic_paxTrial2DomainDigraph (extActSet 2)
  have hp := fun s ↦ isProbDist_idRegimeDist hD₂ hK s
  refine ⟨isExtendedStable_idRegimeDist_influenceDiagram
    isExtSeqOrdered_paxTrial2DomainDigraph hK,
    (isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦ ?_⟩
  have hsep := isMoralSeparated_paxTrial2_all_stages i
  rw [← Set.image_singleton] at hsep
  exact crossRegimeIndep_idRegimeDist_of_isMoralSeparated hD₂ hK hsep

universe u v in
/-- **Second Figure 6 example (`paxTrial2DomainDigraph`)**:
(a) for *every* regime CPT family `K` on `influenceDiagram paxTrial2DomainDigraph (extActSet 2)`,
both `IsExtendedStable` and `IsSimpleStable (extObsMarginalDist ...)` hold; and
(b) for the concrete binary family `paxTrial2CPT`, both `HasSeqRandomization` and
`HasObsSeqIrrelevance` fail simultaneously. -/
theorem paxTrial2_simpleStable_and_violations :
    let D₂ := influenceDiagram paxTrial2DomainDigraph (extActSet 2)
    let hD₂ := isAcyclic_influenceDiagram isAcyclic_paxTrial2DomainDigraph (extActSet 2)
    let hp₂ := fun s ↦ isProbDist_idRegimeDist hD₂ isRegimeCPTFamily_paxTrial2CPT s
    (∀ {L : Fin 3 → Type u} {A : Fin 2 → Type u} {U : Fin 3 → Type u} {S : Type v}
        [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
        [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
        {K : S → ∀ w : ExtSeqVar 2,
          (∀ z : (domainDigraph D₂).inNeighborSet w, extSeqSpace L A U z.1) →
            extSeqSpace L A U w → ℝ},
        IsRegimeCPTFamily D₂ K →
          IsExtendedStable (idRegimeDist D₂ K) ∧
            IsSimpleStable (extObsMarginalDist (idRegimeDist D₂ K))) ∧
      IsExtendedStable (idRegimeDist D₂ paxTrial2CPT) ∧
      IsSimpleStable (extObsMarginalDist (idRegimeDist D₂ paxTrial2CPT)) ∧
      ¬ HasSeqRandomization hp₂ ∧
      ¬ HasObsSeqIrrelevance hp₂ false := by
  intro D₂ hD₂ hp₂
  obtain ⟨hES₂, hSS₂⟩ := paxTrial2_univ_aux isRegimeCPTFamily_paxTrial2CPT
  exact ⟨fun hK ↦ paxTrial2_univ_aux hK, hES₂, hSS₂, not_hasSeqRandomization_paxTrial2,
    not_hasObsSeqIrrelevance_paxTrial2⟩

end FigureSixDistributions

end Papers.arxiv_1010_3425
