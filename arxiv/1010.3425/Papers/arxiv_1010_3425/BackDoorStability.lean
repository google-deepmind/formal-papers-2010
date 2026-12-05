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

public import Papers.arxiv_1010_3425.ExtendedStabilityGraph

/-!
# Back-Door Equivalence for Simple Stability and Figure 6 Influence Diagrams

Formalization of Section 7.2.3 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), proving the
equivalence between influence-diagram moral separation for simple stability and Pearl's graphical
back-door criterion, and constructing the two Figure 6 influence diagrams where simple stability
holds despite failure of both sequential randomization and sequential irrelevance, under standard
Lean axioms.

## Main declarations

- **Pearl's back-door equivalence**:
  `isMoralSeparated_influenceDiagram_iff_deleteOutEdges`,
  `isMoralSeparated_influenceDiagram_iff_isBackDoorSet`,
  `isMoralSeparated_influenceDiagram_stage_one_iff_isBackDoorSet`.
- **Distributional consequences on `idRegimeDist`**:
  `isExtendedStable_idRegimeDist_of_hasSigmaOnlyIntoActions`,
  `isExtendedStable_idRegimeDist_influenceDiagram`,
  `isSimpleStable_idRegimeDist_of_no_confounder_to_act`,
  `jointRegimeCondIndep_idRegimeDist_of_no_confounder_to_obs`,
  `isSimpleStable_and_allRegimeSeqIrrelevance_idRegimeDist_of_isExtObsFirstOrdered`.
- **Figure 6 domain digraphs**:
  `paxTrial1DomainDigraph`, `isExtSeqOrdered_paxTrial1DomainDigraph`,
  `isAcyclic_paxTrial1DomainDigraph`, `isMoralSeparated_paxTrial1_all_stages`,
  `paxTrial2DomainDigraph`, `isExtSeqOrdered_paxTrial2DomainDigraph`,
  `isAcyclic_paxTrial2DomainDigraph`, `isMoralSeparated_paxTrial2_all_stages`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:extstabdag}`, `\label{sec:seqirrgraph}`:
  `isExtendedStable_idRegimeDist_of_hasSigmaOnlyIntoActions`,
  `isSimpleStable_idRegimeDist_of_no_confounder_to_act`,
  `isSimpleStable_and_allRegimeSeqIrrelevance_idRegimeDist_of_isExtObsFirstOrdered`.
- `\label{sec:furtherex}`, `\label{fig:pax}`:
  `isMoralSeparated_influenceDiagram_iff_deleteOutEdges`,
  `isMoralSeparated_influenceDiagram_iff_isBackDoorSet`,
  `isMoralSeparated_influenceDiagram_stage_one_iff_isBackDoorSet`, `paxTrial1DomainDigraph`,
  `paxTrial2DomainDigraph`, `isMoralSeparated_paxTrial1_all_stages`,
  `isMoralSeparated_paxTrial2_all_stages`.

## Formalization notes

See `Papers/arxiv_1010_3425/README.md` (`## Formalization Notes` §2; `apd_vd_reformatted.tex`,
lines 1564–1569): `isMoralSeparated_influenceDiagram_iff_deleteOutEdges` holds unconditionally at
all stages and `isMoralSeparated_influenceDiagram_stage_one_iff_isBackDoorSet` holds unconditionally
at stage 1, whereas `isMoralSeparated_influenceDiagram_iff_isBackDoorSet` carries the explicit
non-descendant guard `hnd` needed whenever an earlier action affects a later covariate.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section BackDoorAndFigureSixDigraphs

/-- **Outgoing-arc surgery equivalence for simple stability**: on any stage-compatible domain
digraph `D₀ : Digraph (ExtSeqVar N)`, stage-`i` moral separation
`{some (Sum.inl (Sum.inl i))} ⊥_m {none} | Option.some '' extObsHistAfterAct N i.1` in
`influenceDiagram D₀ (extActSet N)` is equivalent to `deleteOutEdges` moral separation of
`Sum.inl '' actPrefix N i.1` (`Ā_i`) and `{Sum.inl (Sum.inl i)}` (`{L_{i+1}}`) given
`Sum.inl '' obsPrefix N i.1` (`L̄_i`) in `D₀`. -/
theorem isMoralSeparated_influenceDiagram_iff_deleteOutEdges {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) (i : Fin (N + 1)) :
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some (Sum.inl (Sum.inl i))} {none}
        (Option.some '' extObsHistAfterAct N i.1) ↔
      (D₀.deleteOutEdges (Sum.inl '' actPrefix N i.1)).IsMoralSeparated
        (Sum.inl '' actPrefix N i.1) {Sum.inl (Sum.inl i)} (Sum.inl '' obsPrefix N i.1) := by
  let X : Set (ExtSeqVar N) := Sum.inl '' actPrefix N i.1
  let Y : Set (ExtSeqVar N) := {Sum.inl (Sum.inl i)}
  let Z : Set (ExtSeqVar N) := Sum.inl '' obsPrefix N i.1
  have hZX : Z ∪ X = extObsHistAfterAct N i.1 := by
    dsimp only [Z, X]; rw [← Set.image_union, ← histAfterAct_def, extObsHistAfterAct_def]
  have hsing : ({some (Sum.inl (Sum.inl i))} : Set (Option (ExtSeqVar N))) = Option.some '' Y :=
    (Set.image_singleton).symm
  have hXY : Disjoint X Y := by
    rw [Set.disjoint_left]; rintro _ ⟨v, hv, rfl⟩ hY
    rw [Set.mem_singleton_iff, Sum.inl.injEq] at hY; subst hY; exact inl_notMem_actPrefix hv
  have hXZ : Disjoint X Z := by
    rw [Set.disjoint_left]; rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
    cases Sum.inl.inj heq
    obtain ⟨j, _, rfl⟩ := mem_actPrefix_iff.mp hv
    exact inr_notMem_obsPrefix hv'
  have hch : {x ∈ (domainDigraph (influenceDiagram D₀ (extActSet N))).ancestorSet (X ∪ Y ∪ Z) |
      (influenceDiagram D₀ (extActSet N)).Adj none (some x)} = X := by
    rw [domainDigraph_influenceDiagram]
    ext x
    simp only [Set.mem_ofPred_eq, influenceDiagram_adj_none_some]
    refine ⟨fun ⟨hxA, hxAct⟩ ↦ ?_, fun hxX ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := mem_extActSet_iff.mp hxAct
      obtain ⟨t, ht, hxt⟩ := mem_ancestorSet_iff.mp hxA
      have hrk := extStageRank_le_of_reflTransGen hcomp hxt
      have ht_rk : extStageRank t ≤ 2 * i.1 := by
        rcases ht with (⟨v, hv, rfl⟩ | htl) | ⟨v, hv, rfl⟩
        · obtain ⟨j', hj', rfl⟩ := mem_actPrefix_iff.mp hv; simp; omega
        · rw [Set.mem_singleton_iff.mp htl]; simp
        · obtain ⟨i', hi', rfl⟩ := mem_obsPrefix_iff.mp hv; simp; omega
      have hle := hrk.trans ht_rk
      simp only [extStageRank_inl_inr] at hle
      exact ⟨Sum.inr j, inr_mem_actPrefix_iff.mpr (by omega), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hxX
      obtain ⟨j, hj, rfl⟩ := mem_actPrefix_iff.mp hv
      exact ⟨D₀.subset_ancestorSet _ (.inl (.inl ⟨Sum.inr j, inr_mem_actPrefix_iff.mpr hj, rfl⟩)),
        ⟨j, rfl⟩⟩
  rw [hsing, ← hZX, isMoralSeparated_founder_iff_deleteOutEdges
    (not_influenceDiagram_adj_none D₀ (extActSet N)) hch hXY hXZ,
    domainDigraph_influenceDiagram]

/-- **Pearl's back-door equivalence for simple stability**: on any stage-compatible domain digraph
`D₀ : Digraph (ExtSeqVar N)`, whenever `Sum.inl '' obsPrefix N i.1` (`L̄_i`) contains no
`D₀`-descendants of `Sum.inl '' actPrefix N i.1` (`Ā_i`), stage-`i` moral separation in
`influenceDiagram D₀ (extActSet N)` is equivalent to Pearl's graphical back-door criterion
`D₀.IsBackDoorSet (Sum.inl '' actPrefix N i.1) {Sum.inl (Sum.inl i)} (Sum.inl '' obsPrefix N i.1)`.
-/
theorem isMoralSeparated_influenceDiagram_iff_isBackDoorSet {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) (i : Fin (N + 1))
    (hnd : Disjoint (Sum.inl '' obsPrefix N i.1) (D₀.descendantSet (Sum.inl '' actPrefix N i.1))) :
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some (Sum.inl (Sum.inl i))} {none}
        (Option.some '' extObsHistAfterAct N i.1) ↔
      D₀.IsBackDoorSet (Sum.inl '' actPrefix N i.1) {Sum.inl (Sum.inl i)}
        (Sum.inl '' obsPrefix N i.1) := by
  rw [isMoralSeparated_influenceDiagram_iff_deleteOutEdges hcomp i, isBackDoorSet_iff,
    (D₀.deleteOutEdges _).isDSeparated_iff_isMoralSeparated]
  exact ⟨fun h ↦ ⟨hnd, h⟩, fun h ↦ h.2⟩

/-- **Stage-`1` unconditional back-door equivalence**: for `0 < N` and any stage-compatible domain
digraph `D₀ : Digraph (ExtSeqVar N)`, stage-`1` moral separation of `{some L₂}` and `{none}` given
`Option.some '' extObsHistAfterAct N 1` (`{some L₁, some A₁}`) in
`influenceDiagram D₀ (extActSet N)` holds iff `{L₁}` satisfies Pearl's back-door criterion relative
to `({A₁}, {L₂})` in `D₀`. -/
theorem isMoralSeparated_influenceDiagram_stage_one_iff_isBackDoorSet {N : ℕ} (hN : 0 < N)
    {D₀ : Digraph (ExtSeqVar N)} (hcomp : IsExtStageCompatible D₀) :
    let i₁ : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    let l₀ : ExtSeqVar N := Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ N⟩)
    let a₀ : ExtSeqVar N := Sum.inl (Sum.inr ⟨0, hN⟩)
    let l₁ : ExtSeqVar N := Sum.inl (Sum.inl i₁)
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some l₁} {none}
        (Option.some '' extObsHistAfterAct N 1) ↔
      D₀.IsBackDoorSet {a₀} {l₁} {l₀} := by
  intro i₁ l₀ a₀ l₁
  have hact1 : Sum.inl '' actPrefix N 1 = {a₀} := by
    ext w; simp only [Set.mem_image, mem_actPrefix_iff, Set.mem_singleton_iff, a₀]
    refine ⟨?_, fun h ↦ ⟨Sum.inr ⟨0, hN⟩, ⟨⟨0, hN⟩, Nat.zero_lt_one, rfl⟩, h.symm⟩⟩
    rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (Nat.lt_one_iff.mp hj))
  have hobs1 : Sum.inl '' obsPrefix N 1 = {l₀} := by
    ext w; simp only [Set.mem_image, mem_obsPrefix_iff, Set.mem_singleton_iff, l₀]
    refine ⟨?_, fun h ↦
      ⟨Sum.inl ⟨0, Nat.zero_lt_succ N⟩, ⟨⟨0, Nat.zero_lt_succ N⟩, Nat.zero_lt_one, rfl⟩, h.symm⟩⟩
    rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (Nat.lt_one_iff.mp hi))
  have hnd : Disjoint (Sum.inl '' obsPrefix N 1) (D₀.descendantSet (Sum.inl '' actPrefix N 1)) := by
    rw [hobs1, hact1, Set.disjoint_singleton_left, mem_descendantSet_iff]
    rintro ⟨x, hx, hxl⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    have hle := extStageRank_le_of_reflTransGen hcomp hxl
    simp [a₀, l₀] at hle
  have hbd := isMoralSeparated_influenceDiagram_iff_isBackDoorSet hcomp i₁ hnd
  simpa only [i₁, hact1, hobs1] using hbd


section FigureSixDigraphs

/-- First two-stage (`N = 2`) Figure 6 domain digraph on `ExtSeqVar 2` with observable sequential
backbone `L₁ → A₁ → L₂ → A₂ → Y` together with confounder arcs `U₁ → L₁`, `U₁ → A₁`, `U₂ → L₂`,
and `U₂ → Y`. -/
def paxTrial1DomainDigraph : Digraph (ExtSeqVar 2) where
  Adj u v :=
    (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inr 0))) ∨
    (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
    (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
    (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
    (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
    (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))

/-- Definitional unfolding of `paxTrial1DomainDigraph`. -/
lemma paxTrial1DomainDigraph_def :
    paxTrial1DomainDigraph = ⟨fun u v ↦
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inr 0))) ∨
      (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
      (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))⟩ := rfl

@[simp, grind =] theorem paxTrial1DomainDigraph_adj (u v : ExtSeqVar 2) :
    paxTrial1DomainDigraph.Adj u v ↔
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inr 0))) ∨
      (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
      (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2)) := .rfl

/-- `paxTrial1DomainDigraph` respects the confounder-first extended sequential order
`IsExtSeqOrdered`. -/
theorem isExtSeqOrdered_paxTrial1DomainDigraph : IsExtSeqOrdered paxTrial1DomainDigraph := by
  rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `paxTrial1DomainDigraph` is acyclic. -/
theorem isAcyclic_paxTrial1DomainDigraph : paxTrial1DomainDigraph.IsAcyclic :=
  isExtSeqOrdered_paxTrial1DomainDigraph.isAcyclic

/-- Second two-stage (`N = 2`) Figure 6 domain digraph on `ExtSeqVar 2` with observable sequential
backbone `L₁ → A₁ → L₂ → A₂ → Y` together with confounder arcs `U₁ → L₁`, `U₁ → Y`, `U₂ → L₂`,
and `U₂ → A₂` (`U₁` does not point to `L₂`, so `L₂` is not a collider between `U₁` and `U₂`). -/
def paxTrial2DomainDigraph : Digraph (ExtSeqVar 2) where
  Adj u v :=
    (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inl 2))) ∨
    (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
    (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
    (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
    (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
    (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))

/-- Definitional unfolding of `paxTrial2DomainDigraph`. -/
lemma paxTrial2DomainDigraph_def :
    paxTrial2DomainDigraph = ⟨fun u v ↦
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
      (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2))⟩ := rfl

@[simp, grind =] theorem paxTrial2DomainDigraph_adj (u v : ExtSeqVar 2) :
    paxTrial2DomainDigraph.Adj u v ↔
      (u = Sum.inr 0 ∧ (v = Sum.inl (Sum.inl 0) ∨ v = Sum.inl (Sum.inl 2))) ∨
      (u = Sum.inl (Sum.inl 0) ∧ v = Sum.inl (Sum.inr 0)) ∨
      (u = Sum.inl (Sum.inr 0) ∧ v = Sum.inl (Sum.inl 1)) ∨
      (u = Sum.inr 1 ∧ (v = Sum.inl (Sum.inl 1) ∨ v = Sum.inl (Sum.inr 1))) ∨
      (u = Sum.inl (Sum.inl 1) ∧ v = Sum.inl (Sum.inr 1)) ∨
      (u = Sum.inl (Sum.inr 1) ∧ v = Sum.inl (Sum.inl 2)) := .rfl

/-- `paxTrial2DomainDigraph` respects the confounder-first extended sequential order
`IsExtSeqOrdered`. -/
theorem isExtSeqOrdered_paxTrial2DomainDigraph : IsExtSeqOrdered paxTrial2DomainDigraph := by
  rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `paxTrial2DomainDigraph` is acyclic. -/
theorem isAcyclic_paxTrial2DomainDigraph : paxTrial2DomainDigraph.IsAcyclic :=
  isExtSeqOrdered_paxTrial2DomainDigraph.isAcyclic

private lemma isMoralSeparated_stage_of_latent_cut {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) (i : Fin (N + 1)) (U_lat : Set (Fin (N + 1)))
    (hact_pa : ∀ (j : Fin N), j.1 < i.1 → ∀ u : ExtSeqVar N,
      D₀.Adj u (Sum.inl (Sum.inr j)) → u ∈ Sum.inr '' U_lat ∪ extObsHistAfterAct N i.1)
    (hlat_in : ∀ k ∈ U_lat, ∀ u : ExtSeqVar N,
      D₀.Adj u (Sum.inr k) → u ∈ Sum.inr '' U_lat ∪ extObsHistAfterAct N i.1)
    (hlat_out : ∀ k ∈ U_lat, ∀ v : ExtSeqVar N, extStageRank v ≤ 2 * i.1 →
      D₀.Adj (Sum.inr k) v → v ∈ Sum.inr '' U_lat ∪ extObsHistAfterAct N i.1)
    (hlat_cop : ∀ k ∈ U_lat, ∀ c : ExtSeqVar N, extStageRank c ≤ 2 * i.1 →
      D₀.Adj (Sum.inr k) c → ∀ u : ExtSeqVar N, D₀.Adj u c →
        u ∈ Sum.inr '' U_lat ∪ extObsHistAfterAct N i.1) :
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some (Sum.inl (Sum.inl i))} {none}
      (Option.some '' extObsHistAfterAct N i.1) := by
  let D := influenceDiagram D₀ (extActSet N)
  let Y₀ : Set (ExtSeqVar N) := {Sum.inl (Sum.inl i)}
  let Z₀ : Set (ExtSeqVar N) := extObsHistAfterAct N i.1
  let U_sup : Set (Option (ExtSeqVar N)) :=
    {none} ∪ Option.some '' {u | extStageRank u ≤ 2 * i.1}
  let S : Set (Option (ExtSeqVar N)) := {none} ∪ Option.some '' (Sum.inr '' U_lat)
  have hsing : ({some (Sum.inl (Sum.inl i))} : Set (Option (ExtSeqVar N))) = Option.some '' Y₀ :=
    (Set.image_singleton).symm
  rw [hsing]
  have hsig := hasSigmaOnlyIntoActions_influenceDiagram D₀ (extActSet N)
  have hcompD : IsExtStageCompatible (domainDigraph D) := by simpa [D] using hcomp
  have hU : D.ancestorSet (Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀) ⊆ U_sup := by
    have heq : Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀ =
        Option.some '' (Y₀ ∪ Z₀) ∪ {none} := by
      rw [Set.union_right_comm, ← Set.image_union]
    rw [heq]
    refine ancestorSet_stage_bound hsig.isFounderNone hcompD fun t ht ↦ ?_
    rcases ht with rfl | htZ
    · simp
    · exact Nat.le_of_lt (extStageRank_lt_two_mul_iff.mpr (.inl htZ))
  have hto_SZ : ∀ w : ExtSeqVar N, w ∈ Sum.inr '' U_lat ∪ Z₀ → some w ∈ S ∪ Option.some '' Z₀ :=
    fun w hw ↦ hw.elim (fun h ↦ .inl (.inr ⟨w, h, rfl⟩)) (fun h ↦ .inr ⟨w, h, rfl⟩)
  refine isMoralSeparated_of_cut hU (S := S) (fun _ h ↦ .inl h)
    (by rintro _ ⟨_, rfl, rfl⟩ (hnone | ⟨_, ⟨k, _, rfl⟩, hsome⟩)
        exacts [Option.some_ne_none _ hnone, by cases Option.some.inj hsome]) ?_
  rintro s (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩) _ _ (_ | t) htU _ hlink
  · exact .inl (.inl rfl)
  · rcases hlink with h₁ | h₂ | ⟨_ | c, hcU, hc₁, hc₂⟩
    · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some h₁)
      subst t
      rcases htU with hnone | ⟨u, hu, hut⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj hut
        simp only [Set.mem_ofPred_eq, extStageRank_inl_inr] at hu
        exact .inr ⟨_, inl_mem_extObsHistAfterAct_iff.mpr
          (inr_mem_histAfterAct_iff.mpr (by omega)), rfl⟩
    · exact h₂.elim
    · exact hc₁.elim
    · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some hc₁)
      subst c
      rcases hcU with hnone | ⟨u, hu, huc⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj huc
        simp only [Set.mem_ofPred_eq, extStageRank_inl_inr] at hu
        exact hto_SZ t (hact_pa j (by omega) t hc₂)
  · exact .inl (.inl rfl)
  · rcases htU with hnone | ⟨u, hu, hut⟩
    · exact (Option.some_ne_none _ hnone).elim
    · cases Option.some.inj hut
      rcases hlink with h₁ | h₂ | ⟨_ | c, hcU, hc₁, hc₂⟩
      · exact hto_SZ t (hlat_out k hk t hu h₁)
      · exact hto_SZ t (hlat_in k hk t h₂)
      · exact hc₁.elim
      · rcases hcU with hnone | ⟨c', hc', hcc'⟩
        · exact (Option.some_ne_none _ hnone).elim
        · cases Option.some.inj hcc'
          exact hto_SZ t (hlat_cop k hk c hc' hc₁ t hc₂)

/-- In the influence diagram of `paxTrial1DomainDigraph`, simple-stability moral separation
`{some (Sum.inl (Sum.inl i))} ⊥_m {none} | Option.some '' extObsHistAfterAct 2 i.1` holds at all
three stages `i = 0, 1, 2`. -/
theorem isMoralSeparated_paxTrial1_all_stages (i : Fin 3) :
    (influenceDiagram paxTrial1DomainDigraph (extActSet 2)).IsMoralSeparated
      {some (Sum.inl (Sum.inl i))} {none} (Option.some '' extObsHistAfterAct 2 i.1) := by
  have hcomp := isExtSeqOrdered_paxTrial1DomainDigraph.isExtStageCompatible
  fin_cases i <;> dsimp only
  · exact isMoralSeparated_stage_of_latent_cut hcomp 0 ∅
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (fun _ hk ↦ hk.elim)
      (fun _ hk ↦ hk.elim) (fun _ hk ↦ hk.elim)
  · refine isMoralSeparated_stage_of_latent_cut hcomp 1 {0} ?_ ?_ ?_ ?_
    · intro j hj u hadj
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0
      rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj
      · fin_cases k' <;> simp at hadj ⊢
    · intro k hk u hadj
      rw [Set.mem_singleton_iff] at hk; subst hk; simp at hadj
    · intro k hk v _ hadj
      rw [Set.mem_singleton_iff] at hk; subst hk
      rcases v with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj ⊢
      · fin_cases k' <;> simp at hadj
    · intro k hk c _ hadj u huc
      rw [Set.mem_singleton_iff] at hk; subst hk
      have hc0 : c = Sum.inl (Sum.inl 0) ∨ c = Sum.inl (Sum.inr 0) := by simpa using hadj
      rcases hc0 with rfl | rfl <;> rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at huc
      · fin_cases j' <;> simp at huc
      · fin_cases k' <;> simp at huc ⊢
      · fin_cases i' <;> simp at huc ⊢
      · fin_cases j' <;> simp at huc
      · fin_cases k' <;> simp at huc ⊢
  · refine isMoralSeparated_stage_of_latent_cut hcomp 2 {0} ?_ ?_ ?_ ?_
    · intro j _ u hadj
      fin_cases j <;> rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj
      · fin_cases k' <;> simp at hadj ⊢
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj
      · fin_cases k' <;> simp at hadj
    · intro k hk u hadj
      rw [Set.mem_singleton_iff] at hk; subst hk; simp at hadj
    · intro k hk v _ hadj
      rw [Set.mem_singleton_iff] at hk; subst hk
      rcases v with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj ⊢
      · fin_cases k' <;> simp at hadj
    · intro k hk c _ hadj u huc
      rw [Set.mem_singleton_iff] at hk; subst hk
      have hc0 : c = Sum.inl (Sum.inl 0) ∨ c = Sum.inl (Sum.inr 0) := by simpa using hadj
      rcases hc0 with rfl | rfl <;> rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at huc
      · fin_cases j' <;> simp at huc
      · fin_cases k' <;> simp at huc ⊢
      · fin_cases i' <;> simp at huc ⊢
      · fin_cases j' <;> simp at huc
      · fin_cases k' <;> simp at huc ⊢

/-- In the influence diagram of `paxTrial2DomainDigraph`, simple-stability moral separation
`{some (Sum.inl (Sum.inl i))} ⊥_m {none} | Option.some '' extObsHistAfterAct 2 i.1` holds at all
three stages `i = 0, 1, 2`. -/
theorem isMoralSeparated_paxTrial2_all_stages (i : Fin 3) :
    (influenceDiagram paxTrial2DomainDigraph (extActSet 2)).IsMoralSeparated
      {some (Sum.inl (Sum.inl i))} {none} (Option.some '' extObsHistAfterAct 2 i.1) := by
  have hcomp := isExtSeqOrdered_paxTrial2DomainDigraph.isExtStageCompatible
  fin_cases i <;> dsimp only
  · exact isMoralSeparated_stage_of_latent_cut hcomp 0 ∅
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (fun _ hk ↦ hk.elim)
      (fun _ hk ↦ hk.elim) (fun _ hk ↦ hk.elim)
  · refine isMoralSeparated_stage_of_latent_cut hcomp 1 ∅ ?_
      (fun _ hk ↦ hk.elim) (fun _ hk ↦ hk.elim) (fun _ hk ↦ hk.elim)
    intro j hj u hadj
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0
    rcases u with (i' | j') | k'
    · fin_cases i' <;> simp at hadj ⊢
    · fin_cases j' <;> simp at hadj
    · fin_cases k' <;> simp at hadj
  · refine isMoralSeparated_stage_of_latent_cut hcomp 2 {1} ?_ ?_ ?_ ?_
    · intro j _ u hadj
      fin_cases j <;> rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj
      · fin_cases k' <;> simp at hadj
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj
      · fin_cases k' <;> simp at hadj ⊢
    · intro k hk u hadj
      rw [Set.mem_singleton_iff] at hk; subst hk; simp at hadj
    · intro k hk v _ hadj
      rw [Set.mem_singleton_iff] at hk; subst hk
      rcases v with (i' | j') | k'
      · fin_cases i' <;> simp at hadj ⊢
      · fin_cases j' <;> simp at hadj ⊢
      · fin_cases k' <;> simp at hadj
    · intro k hk c _ hadj u huc
      rw [Set.mem_singleton_iff] at hk; subst hk
      have hc1 : c = Sum.inl (Sum.inl 1) ∨ c = Sum.inl (Sum.inr 1) := by simpa using hadj
      rcases hc1 with rfl | rfl <;> rcases u with (i' | j') | k'
      · fin_cases i' <;> simp at huc
      · fin_cases j' <;> simp at huc ⊢
      · fin_cases k' <;> simp at huc ⊢
      · fin_cases i' <;> simp at huc ⊢
      · fin_cases j' <;> simp at huc
      · fin_cases k' <;> simp at huc ⊢

end FigureSixDigraphs

end BackDoorAndFigureSixDigraphs

section GraphicalExtendedStability
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
  [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]

/-- On any influence diagram `D : Digraph (Option (ExtSeqVar N))` satisfying
`HasSigmaOnlyIntoActions D (extActSet N)` and `IsExtStageCompatible (domainDigraph D)`, every regime
CPT family `K` induces an extended-stable regime distribution `idRegimeDist D K`. -/
theorem isExtendedStable_idRegimeDist_of_hasSigmaOnlyIntoActions
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D))
    {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily D K) :
    IsExtendedStable (idRegimeDist D K) :=
  fun i ↦ crossRegimeIndep_idRegimeDist_of_isMoralSeparated
    (hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1) hK
    (isMoralSeparated_extHistAfterAct_of_hasSigmaOnlyIntoActions hsig hcomp i)

/-- Specialization of `isExtendedStable_idRegimeDist_of_hasSigmaOnlyIntoActions` to
`influenceDiagram D₀ (extActSet N)` on any `D₀ : Digraph (ExtSeqVar N)` compatible with the
confounder-first extended sequential order `IsExtSeqOrdered`. -/
theorem isExtendedStable_idRegimeDist_influenceDiagram
    {D₀ : Digraph (ExtSeqVar N)} (hord : IsExtSeqOrdered D₀)
    {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph (influenceDiagram D₀ (extActSet N))).inNeighborSet w,
        extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily (influenceDiagram D₀ (extActSet N)) K) :
    IsExtendedStable (idRegimeDist (influenceDiagram D₀ (extActSet N)) K) :=
  isExtendedStable_idRegimeDist_of_hasSigmaOnlyIntoActions
    (hasSigmaOnlyIntoActions_influenceDiagram D₀ (extActSet N))
    (by simpa using hord.isExtStageCompatible) hK

/-- **Graphical sequential randomization distributional theorem**: if `D` satisfies
`HasSigmaOnlyIntoActions D (extActSet N)`, `IsExtStageCompatible (domainDigraph D)`, and has no arcs
from `Sum.inr k` (`𝒰`) into `Sum.inl (Sum.inr j)` (`𝒜`), then every `IsRegimeCPTFamily D K`
satisfies both `HasSeqRandomization` and `IsSimpleStable (extObsMarginalDist (idRegimeDist D K))`.
-/
theorem isSimpleStable_idRegimeDist_of_no_confounder_to_act
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D))
    (hnoUA : ∀ (k : Fin (N + 1)) (j : Fin N),
      ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inl (Sum.inr j)))
    {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily D K) :
    let hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
    HasSeqRandomization (fun s ↦ isProbDist_idRegimeDist hD hK s) ∧
      IsSimpleStable (extObsMarginalDist (idRegimeDist D K)) := by
  intro hD
  have hp := fun s ↦ isProbDist_idRegimeDist hD hK s
  refine ⟨fun j ↦ ?_, (isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦ ?_⟩
  · have hsep := isMoralSeparated_seqRandomization_of_no_confounder_to_act
      hsig.isFounderNone hcomp hnoUA j
    rw [← Set.image_singleton] at hsep
    exact allRegimesCondIndep_idRegimeDist_of_isMoralSeparated hD hK hsep
  · have hsep := isMoralSeparated_extObsHistAfterAct_of_no_confounder_to_act
      hsig hcomp hnoUA i
    rw [← Set.image_singleton] at hsep
    exact crossRegimeIndep_idRegimeDist_of_isMoralSeparated hD hK hsep

/-- **Graphical sequential irrelevance distributional theorem**: under the hypotheses of
`isMoralSeparated_joint_of_no_confounder_to_obs` for all `i : Fin (N + 1)`, every
`IsRegimeCPTFamily D K` satisfies stagewise joint independence
`L_{i+1} ⊥ (Ū_i, σ) | (L̄_i, Ā_i)` as well as both `IsSimpleStable` and
`HasAllRegimeSeqIrrelevance`. -/
theorem jointRegimeCondIndep_idRegimeDist_of_no_confounder_to_obs
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D))
    (hnoUL : ∀ (i k : Fin (N + 1)), k.1 < i.1 →
      ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inl (Sum.inl i)))
    (hnoUU : ∀ i : Fin (N + 1), (domainDigraph D).Adj (Sum.inr i) (Sum.inl (Sum.inl i)) →
      ∀ k : Fin (N + 1), k.1 < i.1 → ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inr i))
    {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily D K) :
    let hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
    (∀ i : Fin (N + 1), JointRegimeCondIndep (idRegimeDist D K) {Sum.inl (Sum.inl i)}
        (confounderPrefix N i.1) (extObsHistAfterAct N i.1)) ∧
      IsSimpleStable (extObsMarginalDist (idRegimeDist D K)) ∧
      HasAllRegimeSeqIrrelevance (fun s ↦ isProbDist_idRegimeDist hD hK s) := by
  intro hD
  have hp := fun s ↦ isProbDist_idRegimeDist hD hK s
  have hjoint : ∀ i : Fin (N + 1), JointRegimeCondIndep (idRegimeDist D K) {Sum.inl (Sum.inl i)}
      (confounderPrefix N i.1) (extObsHistAfterAct N i.1) := fun i ↦ by
    have hsep := isMoralSeparated_joint_of_no_confounder_to_obs hsig hcomp
      (hnoUL i) (hnoUU i)
    rw [← Set.image_singleton] at hsep
    exact jointRegimeCondIndep_idRegimeDist_of_isMoralSeparated hD hK hsep
  exact ⟨hjoint, (isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦
    (hjoint i).crossRegimeIndep_of_disjoint hp (by simp), fun i ↦
    (hjoint i).allRegimesCondIndep_of_disjoint hp (by simp)⟩

/-- Specialization of `jointRegimeCondIndep_idRegimeDist_of_no_confounder_to_obs` to
`influenceDiagram D₀ (extActSet N)` under `IsExtObsFirstOrdered D₀` (`fig:parner1a`), where deleting
arrows from `Sum.inr k` (`k.1 < i.1`) into `Sum.inl (Sum.inl i)` implies both `IsSimpleStable` and
`HasAllRegimeSeqIrrelevance` for every `IsRegimeCPTFamily`. -/
theorem isSimpleStable_and_allRegimeSeqIrrelevance_idRegimeDist_of_isExtObsFirstOrdered
    {D₀ : Digraph (ExtSeqVar N)} (hord : IsExtObsFirstOrdered D₀)
    (hnoUL : ∀ (i k : Fin (N + 1)), k.1 < i.1 → ¬ D₀.Adj (Sum.inr k) (Sum.inl (Sum.inl i)))
    {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph (influenceDiagram D₀ (extActSet N))).inNeighborSet w,
        extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK : IsRegimeCPTFamily (influenceDiagram D₀ (extActSet N)) K) :
    let hD := isAcyclic_influenceDiagram hord.isAcyclic (extActSet N)
    (∀ i : Fin (N + 1),
        JointRegimeCondIndep (idRegimeDist (influenceDiagram D₀ (extActSet N)) K)
          {Sum.inl (Sum.inl i)} (confounderPrefix N i.1) (extObsHistAfterAct N i.1)) ∧
      IsSimpleStable
        (extObsMarginalDist (idRegimeDist (influenceDiagram D₀ (extActSet N)) K)) ∧
      HasAllRegimeSeqIrrelevance (fun s ↦ isProbDist_idRegimeDist hD hK s) := by
  intro hD
  exact jointRegimeCondIndep_idRegimeDist_of_no_confounder_to_obs
    (hasSigmaOnlyIntoActions_influenceDiagram D₀ (extActSet N))
    (by simpa using hord.isExtStageCompatible)
    (fun i k hk ↦ by simpa using hnoUL i k hk)
    (fun i hadj ↦ (hord.not_adj_inr_inl_self i (by simpa using hadj)).elim) hK

end GraphicalExtendedStability

end Papers.arxiv_1010_3425
