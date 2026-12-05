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

public import Papers.arxiv_1010_3425.AdmissibleIdentification

/-!
# Section 8.3.2 Pearl–Robins Non-Stable Domain Digraph and Graphical Checks (`Example 8.1`)

Formalization of the graphical influence-diagram components of Section 8.3.2
(`\label{sec:without}`, Figures 9–12, and equations `\eqref{eq:stipple1}`–`\eqref{eq:stipple2}`)
of
`arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), including the unconditional-strategy remark,
under standard Lean axioms. The concrete binary CPT witness is in `PearlRobinsWitness`.

## Main declarations

- **Pearl–Robins domain digraph and parent sets**: `pearlRobinsDomainDigraph`,
  `isExtSeqOrdered_pearlRobinsDomainDigraph`, `pearlRobinsPaO`, `pearlRobinsPaE`,
  `pearlRobinsBadPaE`.
- **Graphical separation and failure results**:
  `not_isMoralSeparated_pearlRobins_simpleStability`, `isMoralSeparated_pearlRobins_stage1`,
  `isMoralSeparated_pearlRobins_robinsVariant1`, `not_isMoralSeparated_pearlRobins_badStage1`,
  `isMoralSeparated_pearlRobins_stage2`, `isMoralSeparated_pearlRobins_robinsVariant2`,
  `domainDigraph_manipulatedID_unconditional_adj`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:without}`,
  `\label{fig:pearlrobins4}`: `pearlRobinsDomainDigraph`, `pearlRobinsPaO`, `pearlRobinsPaE`,
  `not_isMoralSeparated_pearlRobins_simpleStability`, `isMoralSeparated_pearlRobins_stage1`,
  `not_isMoralSeparated_pearlRobins_badStage1`, `isMoralSeparated_pearlRobins_stage2`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section PearlRobinsExample

/-! ### 1. Pearl–Robins Domain Digraph and Action-Parent Specifications -/

/-- Two-stage (`N = 2`) domain digraph of Example 8.1
with information base `(U₁, A₁, U₂, L₂, A₂, Y)` (`L₁` and `U₃` isolated): `U₁ → {A₁, L₂}`,
`A₁ → {L₂, A₂}`, `U₂ → {L₂, Y}`, `L₂ → A₂`, and `A₂ → Y`. -/
def pearlRobinsDomainDigraph : Digraph (ExtSeqVar 2) where
  Adj u v :=
    (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inr 0) ∨ v = Sum.inl (Sum.inl 1))) ∨
    (u = Sum.inl (Sum.inr 0) ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
    (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
    (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
    (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))

/-- Definitional unfolding of `pearlRobinsDomainDigraph`. -/
lemma pearlRobinsDomainDigraph_def :
    pearlRobinsDomainDigraph = ⟨fun u v ↦
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inr 0) ∨ v = Sum.inl (Sum.inl 1))) ∨
      (u = Sum.inl (Sum.inr 0) ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))⟩ := rfl

@[simp, grind =] theorem pearlRobinsDomainDigraph_adj (u v : ExtSeqVar 2) :
    pearlRobinsDomainDigraph.Adj u v ↔
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inr 0) ∨ v = Sum.inl (Sum.inl 1))) ∨
      (u = Sum.inl (Sum.inr 0) ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2)) := .rfl

/-- `pearlRobinsDomainDigraph` is strictly compatible with `extSeqRank` (`IsExtSeqOrdered`). -/
theorem isExtSeqOrdered_pearlRobinsDomainDigraph :
    IsExtSeqOrdered pearlRobinsDomainDigraph := by
  rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `pearlRobinsDomainDigraph` is acyclic. -/
theorem isAcyclic_pearlRobinsDomainDigraph : pearlRobinsDomainDigraph.IsAcyclic :=
  isExtSeqOrdered_pearlRobinsDomainDigraph.isAcyclic

/-- `pearlRobinsDomainDigraph` is stage-compatible (`IsExtStageCompatible`). -/
theorem isExtStageCompatible_pearlRobinsDomainDigraph :
    IsExtStageCompatible pearlRobinsDomainDigraph :=
  isExtSeqOrdered_pearlRobinsDomainDigraph.isExtStageCompatible

/-- Observational action parents in Example 8.1: `pa_o(A₁) = {U₁}` and `pa_o(A₂) = {A₁, L₂}`. -/
def pearlRobinsPaO : Fin 2 → Set (ExtSeqVar 2)
  | 0 => {Sum.inr 0}
  | 1 => {Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1)}

/-- Interventional action parents in Example 8.1: `pa_e(A₁) = ∅` (`\eqref{eq:stipple1}`) and
`pa_e(A₂) = {A₁}` (`\eqref{eq:stipple2}`). -/
def pearlRobinsPaE : Fin 2 → Set (ExtSeqVar 2)
  | 0 => ∅
  | 1 => {Sum.inl (Sum.inr 0)}

/-- Alternative interventional parent set retaining `L₂ → A₂` under regime `e`, used in Example 8.1
to demonstrate failure of stage-1 separation without `\eqref{eq:stipple2}`. -/
def pearlRobinsBadPaE : Fin 2 → Set (ExtSeqVar 2)
  | 0 => ∅
  | 1 => {Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1)}

@[simp] lemma pearlRobinsPaO_zero : pearlRobinsPaO 0 = {Sum.inr 0} := rfl
@[simp] lemma pearlRobinsPaO_one :
    pearlRobinsPaO 1 = {Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1)} := rfl
@[simp] lemma pearlRobinsPaE_zero : pearlRobinsPaE 0 = ∅ := rfl
@[simp] lemma pearlRobinsPaE_one : pearlRobinsPaE 1 = {Sum.inl (Sum.inr 0)} := rfl
@[simp] lemma pearlRobinsBadPaE_zero : pearlRobinsBadPaE 0 = ∅ := rfl
@[simp] lemma pearlRobinsBadPaE_one :
    pearlRobinsBadPaE 1 = {Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1)} := rfl

/-- `pearlRobinsPaO j` coincides with `pearlRobinsDomainDigraph.inNeighborSet (Sum.inl (Sum.inr j))`
for each `j : Fin 2`. -/
theorem pearlRobinsPaO_eq_inNeighborSet (j : Fin 2) :
    pearlRobinsPaO j = pearlRobinsDomainDigraph.inNeighborSet (Sum.inl (Sum.inr j)) := by
  ext w; fin_cases j <;> rcases w with (i | r) | k
  · simp [mem_inNeighborSet_iff]
  · simp [mem_inNeighborSet_iff]
  · fin_cases k <;> simp [mem_inNeighborSet_iff]
  · fin_cases i <;> simp [mem_inNeighborSet_iff]
  · fin_cases r <;> simp [mem_inNeighborSet_iff]
  · fin_cases k <;> simp [mem_inNeighborSet_iff]

/-- `pearlRobinsPaE` satisfies `HasObsControlParents`. -/
theorem hasObsControlParents_pearlRobinsPaE : HasObsControlParents pearlRobinsPaE := by
  intro j w hw; fin_cases j
  · exact False.elim hw
  · change w ∈ ({Sum.inl (Sum.inr 0)} : Set (ExtSeqVar 2)) at hw
    rw [Set.mem_singleton_iff] at hw; subst hw; exact ⟨Sum.inr 0, rfl⟩

/-- `pearlRobinsPaE j ⊆ pearlRobinsDomainDigraph.inNeighborSet (Sum.inl (Sum.inr j))`. -/
theorem pearlRobinsPaE_subset_inNeighborSet (j : Fin 2) :
    pearlRobinsPaE j ⊆ pearlRobinsDomainDigraph.inNeighborSet (Sum.inl (Sum.inr j)) := by
  intro w hw; rw [← pearlRobinsPaO_eq_inNeighborSet j]
  fin_cases j
  · exact False.elim hw
  · exact .inl hw

/-! ### 2. Failure of Simple Stability and Stagewise Graphical Checks -/

private lemma mem_ancestorSet_of_adj {V : Type*} {D : Digraph V} {S : Set V} {u v : V}
    (hv : v ∈ D.ancestorSet S) (huv : D.Adj u v) : u ∈ D.ancestorSet S :=
  D.isAncestralSet_ancestorSet S huv hv

/-- Simple stability fails graphically in `pearlRobinsDomainDigraph`: in the full ID, moralization
creates an edge `none — some U₁` (via common child `A₁`), giving the active path
`L₂ — U₁ — σ` avoiding `{L₁, A₁}`. -/
theorem not_isMoralSeparated_pearlRobins_simpleStability :
    ¬ (influenceDiagram pearlRobinsDomainDigraph (extActSet 2)).IsMoralSeparated
        {some (Sum.inl (Sum.inl 1))} {none} (Option.some '' extObsHistAfterAct 2 1) := by
  intro hsep
  let D := influenceDiagram pearlRobinsDomainDigraph (extActSet 2)
  let U := D.ancestorSet ({some (Sum.inl (Sum.inl 1))} ∪ {none} ∪
    Option.some '' extObsHistAfterAct 2 1)
  have hL₂U : (some (Sum.inl (Sum.inl 1)) : Option (ExtSeqVar 2)) ∈ U :=
    D.subset_ancestorSet _ (.inl (.inl rfl))
  have hnoneU : (none : Option (ExtSeqVar 2)) ∈ U := D.subset_ancestorSet _ (.inl (.inr rfl))
  have hA₁U : (some (Sum.inl (Sum.inr 0)) : Option (ExtSeqVar 2)) ∈ U :=
    D.subset_ancestorSet _ (.inr ⟨Sum.inl (Sum.inr 0), by simp, rfl⟩)
  have hU₁U : (some (Sum.inr 0) : Option (ExtSeqVar 2)) ∈ U :=
    mem_ancestorSet_of_adj hL₂U (by simp [D])
  have hm₁ : (D.induce U).moralGraph.Adj ⟨some (Sum.inl (Sum.inl 1)), hL₂U⟩
      ⟨some (Sum.inr 0), hU₁U⟩ := (moralGraph_adj _ _ _).mpr
    ⟨by simp, .inr (.inl (induce_adj.mpr (by simp [D])))⟩
  have hm₂ : (D.induce U).moralGraph.Adj ⟨some (Sum.inr 0), hU₁U⟩ ⟨none, hnoneU⟩ :=
    (moralGraph_adj _ _ _).mpr ⟨by simp, .inr (.inr ⟨⟨some (Sum.inl (Sum.inr 0)), hA₁U⟩,
      induce_adj.mpr (by simp [D]), induce_adj.mpr (by simp [D, mem_extActSet_iff])⟩)⟩
  obtain ⟨z, hz_supp, hz_Z⟩ := isMoralSeparated_iff.mp hsep rfl rfl hL₂U hnoneU
    (SimpleGraph.Walk.cons hm₁ (SimpleGraph.Walk.cons hm₂ .nil))
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz_supp
  rcases hz_supp with rfl | rfl | rfl <;> simp at hz_Z

/-- In the stage-1 manipulated ID `D₁` (`pa_e(A₂) = {A₁}`), `{some Y}` and `{none}` are morally
separated given `Option.some '' extObsHistAfterAct 2 1` (`{some L₁, some A₁}`), establishing
`\eqref{y}` at stage `1`. -/
theorem isMoralSeparated_pearlRobins_stage1 :
    (manipulatedID pearlRobinsDomainDigraph (fun j ↦ Sum.inl (Sum.inr j))
        pearlRobinsPaO pearlRobinsPaE 1).IsMoralSeparated
      {some (Sum.inl (Sum.inl 2))} {none} (Option.some '' extObsHistAfterAct 2 1) := by
  let act : Fin 2 → ExtSeqVar 2 := fun j ↦ Sum.inl (Sum.inr j)
  let D₁ := manipulatedID pearlRobinsDomainDigraph act pearlRobinsPaO pearlRobinsPaE 1
  let Z : Set (Option (ExtSeqVar 2)) := Option.some '' extObsHistAfterAct 2 1
  let U_sup : Set (Option (ExtSeqVar 2)) :=
    {none, some (Sum.inr 0), some (Sum.inl (Sum.inr 0)), some (Sum.inr 1),
      some (Sum.inl (Sum.inr 1)), some (Sum.inl (Sum.inl 2)), some (Sum.inl (Sum.inl 0))}
  have hU_closed : ∀ a b, b ∈ U_sup → D₁.Adj a b → a ∈ U_sup := by
    rintro a b hb hadj
    have hmem_D₀ : ∀ u v, (domainDigraph D₁).Adj u v → pearlRobinsDomainDigraph.Adj u v :=
      fun u v h ↦ domainDigraph_manipulatedID_le
        (fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le) pearlRobinsPaE_subset_inNeighborSet 1 h
    cases a with
    | none => simp [U_sup]
    | some u =>
      cases b with
      | none => exact absurd hadj (not_manipulatedID_adj_none _ _ _ _ _ _)
      | some v =>
        have hdom : (domainDigraph D₁).Adj u v := hadj
        have hv_ne : v ≠ Sum.inl (Sum.inl 1) := by
          rcases hb with h | h | h | h | h | h | h <;> cases h <;> decide
        have hadj₀ := hmem_D₀ u v hdom
        by_cases huL₂ : u = Sum.inl (Sum.inl 1)
        · subst huL₂
          rcases hadj₀ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
          · cases h0
          · cases h0
          · cases h0
          · rw [domainDigraph_adj, manipulatedID_adj_some_some] at hdom
            rcases hdom with ⟨hna, _⟩ | ⟨r, hr, hcase⟩
            · exact (hna ⟨1, rfl⟩).elim
            · have hr1 : r = 1 := Sum.inr.inj (Sum.inl.inj hr.symm)
              subst hr1
              rcases hcase with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, huE⟩
              · omega
              · omega
              · simp at huE
          · cases h0
        · rcases u with (i | j) | k
          · fin_cases i
            · simp [U_sup]
            · exact (huL₂ rfl).elim
            · simp [U_sup]
          · fin_cases j <;> simp [U_sup]
          · fin_cases k
            · simp [U_sup]
            · simp [U_sup]
            · rcases hadj₀ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  have hanc : D₁.ancestorSet ({some (Sum.inl (Sum.inl 2))} ∪ {none} ∪ Z) ⊆ U_sup := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_ancestorSet_iff.mp hw
    have htU : t ∈ U_sup := by
      rcases ht with (rfl | rfl) | ⟨v, hv, rfl⟩
      · simp [U_sup]
      · simp [U_sup]
      · rcases v with (i | j) | k
        · fin_cases i
          · simp [U_sup]
          · simp at hv
          · simp at hv
        · fin_cases j
          · simp [U_sup]
          · simp at hv
        · simp at hv
    have hcl : ∀ {a b}, ReflTransGen D₁.Adj a b → b ∈ U_sup → a ∈ U_sup := by
      intro a b hab; induction hab with
      | refl => exact id
      | @tail _ c _ hbc ih => intro hc; exact ih (hU_closed _ _ hc hbc)
    exact hcl hwt htU
  refine isMoralSeparated_of_cut (S := {none, some (Sum.inr 0)}) hanc (by simp) (by simp) ?_
  intro s hsS hsU _ t htU hne hlink
  have hchild_A₁ : ∀ {w}, D₁.Adj s w → w ∈ U_sup → w = some (Sum.inl (Sum.inr 0)) := by
    intro w hsw hwU
    rcases hsS with rfl | rfl
    · rcases w with _ | w
      · exact (not_manipulatedID_adj_none _ _ _ _ _ _ hsw).elim
      · obtain ⟨j, rfl, hj⟩ := (manipulatedID_adj_none_some _ _ _ _ _ w).mp hsw
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0; rfl
    · rcases w with _ | w
      · exact (not_manipulatedID_adj_none _ _ _ _ _ _ hsw).elim
      · have hdom := domainDigraph_manipulatedID_le
          (fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le) pearlRobinsPaE_subset_inNeighborSet 1 hsw
        rcases hdom with ⟨_, h0 | h0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · rw [h0]
        · subst h0; simp [U_sup] at hwU
        · cases h0
        · cases h0
        · cases h0
        · cases h0
  have hno_pa : ∀ {w}, ¬ D₁.Adj w s := by
    intro w hws
    rcases hsS with rfl | rfl
    · exact not_manipulatedID_adj_none _ _ _ _ _ w hws
    · cases w with
      | none =>
        obtain ⟨j, hj, _⟩ := (manipulatedID_adj_none_some _ _ _ _ _ _).mp hws
        cases hj
      | some w =>
        have hdom := domainDigraph_manipulatedID_le
          (fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le) pearlRobinsPaE_subset_inNeighborSet 1 hws
        rcases hdom with ⟨_, h0 | h0⟩ | ⟨_, h0 | h0⟩ | ⟨_, h0 | h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ <;>
          cases h0
  have hA₁Z : (some (Sum.inl (Sum.inr 0)) : Option (ExtSeqVar 2)) ∈ Z :=
    ⟨Sum.inl (Sum.inr 0), by simp, rfl⟩
  rcases hlink with h₁ | h₂ | ⟨c, hcU, hc₁, hc₂⟩
  · exact .inr (hchild_A₁ h₁ htU ▸ hA₁Z)
  · exact (hno_pa h₂).elim
  · obtain rfl := hchild_A₁ hc₁ hcU
    cases t with
    | none => exact .inl (.inl rfl)
    | some v =>
      rcases (by exact hc₂ : D₁.Adj (some v) (some (Sum.inl (Sum.inr 0)))) with hdom
      have hdom' := domainDigraph_manipulatedID_le
        (fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le) pearlRobinsPaE_subset_inNeighborSet 1 hdom
      rcases hdom' with ⟨h0, h1 | h1⟩ | ⟨_, h0 | h0⟩ | ⟨_, h0 | h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
      · rw [h0]; exact .inl (.inr rfl)
      · cases h1
      · cases h0
      · cases h0
      · cases h0
      · cases h0
      · cases h0
      · cases h0

/-- Equivalent stage-1 separation in Robins's variant `D₁'` (`Y ⊥_m A₁ | L₁`). -/
theorem isMoralSeparated_pearlRobins_robinsVariant1 :
    (robinsVariantDigraph pearlRobinsDomainDigraph (fun j ↦ Sum.inl (Sum.inr j))
        pearlRobinsPaO pearlRobinsPaE 0).IsMoralSeparated
      {Sum.inl (Sum.inr 0)} {Sum.inl (Sum.inl 2)} (extObsHistBeforeAct 2 0) :=
  (isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph
    pearlRobinsDomainDigraph pearlRobinsPaO pearlRobinsPaE 0).mp
    isMoralSeparated_pearlRobins_stage1

/-- Retaining `L₂ → A₂` in `pa_e(A₂)` (`pearlRobinsBadPaE`) breaks stage-1 separation in `D₁`:
`L₂` enters `an₁(Y)`, moralizing `U₁ — U₂` via common child `L₂` and opening the active path
`Y — U₂ — U₁ — σ` avoiding `{L₁, A₁}` (`apd_vd_reformatted.tex`, lines 2106–2111). -/
theorem not_isMoralSeparated_pearlRobins_badStage1 :
    ¬ (manipulatedID pearlRobinsDomainDigraph (fun j ↦ Sum.inl (Sum.inr j))
          pearlRobinsPaO pearlRobinsBadPaE 1).IsMoralSeparated
        {some (Sum.inl (Sum.inl 2))} {none} (Option.some '' extObsHistAfterAct 2 1) := by
  intro hsep
  let act : Fin 2 → ExtSeqVar 2 := fun j ↦ Sum.inl (Sum.inr j)
  let D₁ := manipulatedID pearlRobinsDomainDigraph act pearlRobinsPaO pearlRobinsBadPaE 1
  let U := D₁.ancestorSet ({some (Sum.inl (Sum.inl 2))} ∪ {none} ∪
    Option.some '' extObsHistAfterAct 2 1)
  have hYU : (some (Sum.inl (Sum.inl 2)) : Option (ExtSeqVar 2)) ∈ U :=
    D₁.subset_ancestorSet _ (.inl (.inl rfl))
  have hnoneU : (none : Option (ExtSeqVar 2)) ∈ U := D₁.subset_ancestorSet _ (.inl (.inr rfl))
  have hA₁U : (some (Sum.inl (Sum.inr 0)) : Option (ExtSeqVar 2)) ∈ U :=
    D₁.subset_ancestorSet _ (.inr ⟨Sum.inl (Sum.inr 0), by simp, rfl⟩)
  have hA₂U : (some (Sum.inl (Sum.inr 1)) : Option (ExtSeqVar 2)) ∈ U :=
    mem_ancestorSet_of_adj hYU (by
      rw [manipulatedID_adj_some_some]
      exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩)
  have hL₂U : (some (Sum.inl (Sum.inl 1)) : Option (ExtSeqVar 2)) ∈ U :=
    mem_ancestorSet_of_adj hA₂U (by
      rw [manipulatedID_adj_some_some]
      exact .inr ⟨1, rfl, .inr (.inr ⟨by decide, by simp⟩)⟩)
  have hU₂U : (some (Sum.inr 1) : Option (ExtSeqVar 2)) ∈ U :=
    mem_ancestorSet_of_adj hYU (by
      rw [manipulatedID_adj_some_some]
      exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩)
  have hU₁U : (some (Sum.inr 0) : Option (ExtSeqVar 2)) ∈ U :=
    mem_ancestorSet_of_adj hL₂U (by
      rw [manipulatedID_adj_some_some]
      exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩)
  have hm₁ : (D₁.induce U).moralGraph.Adj ⟨some (Sum.inl (Sum.inl 2)), hYU⟩
      ⟨some (Sum.inr 1), hU₂U⟩ :=
    (moralGraph_adj _ _ _).mpr ⟨by simp, .inr (.inl (induce_adj.mpr (by
      change D₁.Adj (some (Sum.inr 1)) (some (Sum.inl (Sum.inl 2)))
      rw [manipulatedID_adj_some_some]
      exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩)))⟩
  have hm₂ : (D₁.induce U).moralGraph.Adj ⟨some (Sum.inr 1), hU₂U⟩
      ⟨some (Sum.inr 0), hU₁U⟩ := (moralGraph_adj _ _ _).mpr
    ⟨by simp, .inr (.inr ⟨⟨some (Sum.inl (Sum.inl 1)), hL₂U⟩,
      induce_adj.mpr (by
        change D₁.Adj (some (Sum.inr 1)) (some (Sum.inl (Sum.inl 1)))
        rw [manipulatedID_adj_some_some]
        exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩),
      induce_adj.mpr (by
        change D₁.Adj (some (Sum.inr 0)) (some (Sum.inl (Sum.inl 1)))
        rw [manipulatedID_adj_some_some]
        exact .inl ⟨(fun ⟨j, hj⟩ ↦ (nomatch Sum.inl.inj hj)), by simp⟩)⟩)⟩
  have hm₃ : (D₁.induce U).moralGraph.Adj ⟨some (Sum.inr 0), hU₁U⟩ ⟨none, hnoneU⟩ :=
    (moralGraph_adj _ _ _).mpr ⟨by simp, .inr (.inr ⟨⟨some (Sum.inl (Sum.inr 0)), hA₁U⟩,
      induce_adj.mpr (by
        change D₁.Adj (some (Sum.inr 0)) (some (Sum.inl (Sum.inr 0)))
        rw [manipulatedID_adj_some_some]
        exact .inr ⟨0, rfl, .inr (.inl ⟨rfl, by simp⟩)⟩),
      induce_adj.mpr (by
        change D₁.Adj none (some (Sum.inl (Sum.inr 0)))
        exact (manipulatedID_adj_none_some _ _ _ _ _ _).mpr ⟨0, rfl, rfl⟩)⟩)⟩
  obtain ⟨z, hz_supp, hz_Z⟩ := isMoralSeparated_iff.mp hsep rfl rfl hYU hnoneU
    (SimpleGraph.Walk.cons hm₁ (SimpleGraph.Walk.cons hm₂ (SimpleGraph.Walk.cons hm₃ .nil)))
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz_supp
  rcases hz_supp with rfl | rfl | rfl | rfl <;> simp at hz_Z

/-- In the stage-2 manipulated ID `D₂`, `{some Y}` and `{none}` are morally separated given
`Option.some '' extObsHistAfterAct 2 2` (`{some L₁, some A₁, some L₂, some A₂}`), establishing
`\eqref{y}` at stage `2`. -/
theorem isMoralSeparated_pearlRobins_stage2 :
    (manipulatedID pearlRobinsDomainDigraph (fun j ↦ Sum.inl (Sum.inr j))
        pearlRobinsPaO pearlRobinsPaE 2).IsMoralSeparated
      {some (Sum.inl (Sum.inl 2))} {none} (Option.some '' extObsHistAfterAct 2 2) := by
  let act : Fin 2 → ExtSeqVar 2 := fun j ↦ Sum.inl (Sum.inr j)
  let D₂ := manipulatedID pearlRobinsDomainDigraph act pearlRobinsPaO pearlRobinsPaE 2
  let Z : Set (Option (ExtSeqVar 2)) := Option.some '' extObsHistAfterAct 2 2
  refine isMoralSeparated_of_cut (U_sup := Set.univ) (Set.subset_univ _) (S := {none})
    Set.Subset.rfl (by simp) ?_
  rintro _ rfl _ _ t _ hne hlink
  have hchild : ∀ {w}, D₂.Adj none w → w = some (Sum.inl (Sum.inr 1)) := by
    intro w hw; rcases w with _ | w
    · exact (not_manipulatedID_adj_none _ _ _ _ _ _ hw).elim
    · obtain ⟨j, rfl, hj⟩ := (manipulatedID_adj_none_some _ _ _ _ _ w).mp hw
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1; rfl
  have hA₂Z : (some (Sum.inl (Sum.inr 1)) : Option (ExtSeqVar 2)) ∈ Z :=
    ⟨Sum.inl (Sum.inr 1), by simp, rfl⟩
  rcases hlink with h₁ | h₂ | ⟨c, _, hc₁, hc₂⟩
  · exact .inr (hchild h₁ ▸ hA₂Z)
  · exact (not_manipulatedID_adj_none _ _ _ _ _ _ h₂).elim
  · obtain rfl := hchild hc₁
    cases t with
    | none => exact .inl rfl
    | some v =>
      have hdom := domainDigraph_manipulatedID_le
        (fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le) pearlRobinsPaE_subset_inNeighborSet 2
        (by exact hc₂ : D₂.Adj (some v) (some (Sum.inl (Sum.inr 1))))
      rcases hdom with ⟨_, h0 | h0⟩ | ⟨h0, h1 | _⟩ | ⟨_, h0 | h0⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
      · cases h0
      · cases h0
      · cases h1
      · rw [h0]; exact .inr ⟨Sum.inl (Sum.inr 0), by simp, rfl⟩
      · cases h0
      · cases h0
      · rw [h0]; exact .inr ⟨Sum.inl (Sum.inl 1), by simp, rfl⟩
      · cases h0

/-- Equivalent stage-2 separation in Robins's variant `D₂'` (`Y ⊥_m A₂ | (L₁, A₁, L₂)`). -/
theorem isMoralSeparated_pearlRobins_robinsVariant2 :
    (robinsVariantDigraph pearlRobinsDomainDigraph (fun j ↦ Sum.inl (Sum.inr j))
        pearlRobinsPaO pearlRobinsPaE 1).IsMoralSeparated
      {Sum.inl (Sum.inr 1)} {Sum.inl (Sum.inl 2)} (extObsHistBeforeAct 2 1) :=
  (isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph
    pearlRobinsDomainDigraph pearlRobinsPaO pearlRobinsPaE 1).mp
    isMoralSeparated_pearlRobins_stage2

/-- Unconditional interventional strategy remark (`apd_vd_reformatted.tex`, lines 2130–2137): when
`paE = fun _ ↦ ∅` and `paO j = D₀.inNeighborSet (actNode j)`, the domain digraph of
`manipulatedID D₀ actNode paO paE (i + 1)` deletes all incoming edges into `actNode j` for `j ≥ i`
(note `j > i` has no parents in `D_{i+1}`, and `j < i` retains `D₀`-parents). -/
theorem domainDigraph_manipulatedID_unconditional_adj {V : Type*} {N : ℕ} (D₀ : Digraph V)
    {actNode : Fin N → V} (hinj : Injective actNode) {paO : Fin N → Set V}
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) (i : ℕ) (u v : V) :
    (domainDigraph (manipulatedID D₀ actNode paO (fun _ ↦ ∅) (i + 1))).Adj u v ↔
      D₀.Adj u v ∧ ∀ j : Fin N, v = actNode j → j.1 ≤ i := by
  rw [domainDigraph_adj, manipulatedID_adj_some_some]
  constructor
  · rintro (⟨hna, huv⟩ | ⟨j, rfl, ⟨hlt, huO⟩ | ⟨heq, huv⟩ | ⟨hgt, huE⟩⟩)
    · exact ⟨huv, fun j hj ↦ (hna ⟨j, hj.symm⟩).elim⟩
    · refine ⟨mem_inNeighborSet_iff.mp (hpaO j ▸ huO), fun j' hj' ↦ ?_⟩
      cases hinj hj'; omega
    · refine ⟨huv, fun j' hj' ↦ ?_⟩
      cases hinj hj'; omega
    · exact False.elim huE
  · rintro ⟨huv, hle⟩
    by_cases hv : v ∈ Set.range actNode
    · obtain ⟨j, rfl⟩ := hv
      have hji := hle j rfl
      refine .inr ⟨j, rfl, ?_⟩
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact .inl ⟨Nat.succ_lt_succ hlt, hpaO j ▸ mem_inNeighborSet_iff.mpr huv⟩
      · exact .inr (.inl ⟨rfl, huv⟩)
    · exact .inl ⟨hv, huv⟩

end PearlRobinsExample

end Papers.arxiv_1010_3425
