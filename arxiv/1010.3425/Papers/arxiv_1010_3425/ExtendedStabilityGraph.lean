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

public import Papers.arxiv_1010_3425.AdmissibleExamples
public import Papers.arxiv_1010_3425.SequentialIrrelevance

/-!
# Influence Diagrams for Extended Stability, Randomization, and Irrelevance

Formalization of Sections 7.2 and 7.2.1–7.2.2 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`),
connecting influence-diagram graphical conditions to extended stability, sequential randomization,
and sequential irrelevance under standard Lean axioms.

## Main declarations

- **Extended-stability influence diagrams and stage orderings**:
  `HasSigmaOnlyIntoActions`, `hasSigmaOnlyIntoActions_influenceDiagram`, `extStageRank`,
  `IsExtStageCompatible`, `extSeqRank`, `IsExtSeqOrdered`, `extObsFirstRank`,
  `IsExtObsFirstOrdered`.
- **Graphical moral-separation criteria**:
  `isMoralSeparated_extHistAfterAct_of_hasSigmaOnlyIntoActions`,
  `isMoralSeparated_seqRandomization_of_no_confounder_to_act`,
  `isMoralSeparated_extObsHistAfterAct_of_no_confounder_to_act`,
  `isMoralSeparated_joint_of_no_confounder_to_obs`,
  `isMoralSeparated_joint_of_isExtObsFirstOrdered`,
  `isMoralSeparated_joint_of_isExtSeqOrdered`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:extstabdag}`, `\label{fig:parner}`:
  `HasSigmaOnlyIntoActions`, `IsExtStageCompatible`, `IsExtSeqOrdered`,
  `isMoralSeparated_extHistAfterAct_of_hasSigmaOnlyIntoActions`.
- `\label{sec:seqrandgraph}`, `\label{fig:parner1}`:
  `isMoralSeparated_seqRandomization_of_no_confounder_to_act`,
  `isMoralSeparated_extObsHistAfterAct_of_no_confounder_to_act`.
- `\label{sec:seqirrgraph}`, `\label{fig:vanessa}`:
  `IsExtObsFirstOrdered`, `isMoralSeparated_joint_of_no_confounder_to_obs`,
  `isMoralSeparated_joint_of_isExtObsFirstOrdered`,
  `isMoralSeparated_joint_of_isExtSeqOrdered`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section ExtendedStabilityDigraphs

/-- Condition on an influence diagram `D : Digraph (Option V)` requiring `none` (`σ`) to be a
founder vertex whose outgoing arcs land exclusively in `Option.some '' actSet`. -/
def HasSigmaOnlyIntoActions {V : Type*} (D : Digraph (Option V)) (actSet : Set V) : Prop :=
  IsFounderNone D ∧ ∀ w : Option V, D.Adj none w → w ∈ Option.some '' actSet

/-- Definitional unfolding of `HasSigmaOnlyIntoActions`. -/
lemma hasSigmaOnlyIntoActions_def {V : Type*} (D : Digraph (Option V)) (actSet : Set V) :
    HasSigmaOnlyIntoActions D actSet =
      (IsFounderNone D ∧ ∀ w : Option V, D.Adj none w → w ∈ Option.some '' actSet) := rfl

@[simp, grind =] theorem hasSigmaOnlyIntoActions_iff {V : Type*} {D : Digraph (Option V)}
    {actSet : Set V} :
    HasSigmaOnlyIntoActions D actSet ↔
      IsFounderNone D ∧ ∀ w : Option V, D.Adj none w → w ∈ Option.some '' actSet := .rfl

/-- `HasSigmaOnlyIntoActions D actSet` entails `IsFounderNone D`. -/
theorem HasSigmaOnlyIntoActions.isFounderNone {V : Type*} {D : Digraph (Option V)}
    {actSet : Set V} (h : HasSigmaOnlyIntoActions D actSet) : IsFounderNone D := h.1

/-- Under `HasSigmaOnlyIntoActions D actSet`, every domain child `v` of `none` belongs to
`actSet`. -/
theorem HasSigmaOnlyIntoActions.mem_of_adj_none_some {V : Type*} {D : Digraph (Option V)}
    {actSet : Set V} (h : HasSigmaOnlyIntoActions D actSet) {v : V} (hadj : D.Adj none (some v)) :
    v ∈ actSet := by
  obtain ⟨u, hu, heq⟩ := h.2 (some v) hadj
  exact Option.some.inj heq ▸ hu

/-- `influenceDiagram D₀ actSet` satisfies `HasSigmaOnlyIntoActions` with respect to `actSet`. -/
theorem hasSigmaOnlyIntoActions_influenceDiagram {V : Type*} (D₀ : Digraph V)
    (actSet : Set V) : HasSigmaOnlyIntoActions (influenceDiagram D₀ actSet) actSet := by
  refine ⟨isFounderNone_iff.mpr (not_influenceDiagram_adj_none D₀ actSet), ?_⟩
  rintro (_ | v) hadj
  · exact hadj.elim
  · exact ⟨v, hadj, rfl⟩

@[simp] theorem domainDigraph_influenceDiagram {V : Type*} (D₀ : Digraph V) (actSet : Set V) :
    (domainDigraph (influenceDiagram D₀ actSet)) = D₀ := by
  ext u v; simp

/-- Stage rank on `ExtSeqVar N` placing `L_{i+1}` and `U_{i+1}` at even rank `2 * i.1` and
`A_{j+1}` at odd rank `2 * j.1 + 1`. -/
def extStageRank {N : ℕ} : ExtSeqVar N → ℕ
  | Sum.inl (Sum.inl i) => 2 * i.1
  | Sum.inl (Sum.inr j) => 2 * j.1 + 1
  | Sum.inr i => 2 * i.1

/-- Definitional unfolding of `extStageRank`. -/
lemma extStageRank_def {N : ℕ} :
    (extStageRank (N := N)) = fun
      | Sum.inl (Sum.inl i) => 2 * i.1
      | Sum.inl (Sum.inr j) => 2 * j.1 + 1
      | Sum.inr i => 2 * i.1 := rfl

@[simp, grind =] lemma extStageRank_inl_inl {N : ℕ} (i : Fin (N + 1)) :
    extStageRank (Sum.inl (Sum.inl i) : ExtSeqVar N) = 2 * i.1 := rfl

@[simp, grind =] lemma extStageRank_inl_inr {N : ℕ} (j : Fin N) :
    extStageRank (Sum.inl (Sum.inr j) : ExtSeqVar N) = 2 * j.1 + 1 := rfl

@[simp, grind =] lemma extStageRank_inr {N : ℕ} (i : Fin (N + 1)) :
    extStageRank (Sum.inr i : ExtSeqVar N) = 2 * i.1 := rfl

lemma extStageRank_lt_two_mul_iff {N m : ℕ} {w : ExtSeqVar N} :
    extStageRank w < 2 * m ↔ w ∈ extHistAfterAct N m := by
  rcases w with (i | j) | k <;> simp; omega

/-- Stage compatibility of a domain digraph `D₀ : Digraph (ExtSeqVar N)`: `D₀` is acyclic and every
arc weakly advances `extStageRank` (placing `L_{i+1}, U_{i+1}` after `A_i` and before `A_{i+1}`,
allowing either intra-stage orientation between `L_{i+1}` and `U_{i+1}`). -/
def IsExtStageCompatible {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) : Prop :=
  D₀.IsAcyclic ∧ ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extStageRank u ≤ extStageRank v

/-- Definitional unfolding of `IsExtStageCompatible`. -/
lemma isExtStageCompatible_def {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) :
    IsExtStageCompatible D₀ =
      (D₀.IsAcyclic ∧ ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extStageRank u ≤ extStageRank v) := rfl

@[simp, grind =] theorem isExtStageCompatible_iff {N : ℕ} {D₀ : Digraph (ExtSeqVar N)} :
    IsExtStageCompatible D₀ ↔
      D₀.IsAcyclic ∧ ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extStageRank u ≤ extStageRank v := .rfl

/-- Confounder-first linear rank on `ExtSeqVar N` inducing the strict order
`U₁ < L₁ < A₁ < ... < U_N < L_N < A_N < U_{N+1} < Y`. -/
def extSeqRank {N : ℕ} : ExtSeqVar N → ℕ
  | Sum.inr i => 3 * i.1
  | Sum.inl (Sum.inl i) => 3 * i.1 + 1
  | Sum.inl (Sum.inr j) => 3 * j.1 + 2

/-- Definitional unfolding of `extSeqRank`. -/
lemma extSeqRank_def {N : ℕ} :
    (extSeqRank (N := N)) = fun
      | Sum.inr i => 3 * i.1
      | Sum.inl (Sum.inl i) => 3 * i.1 + 1
      | Sum.inl (Sum.inr j) => 3 * j.1 + 2 := rfl

@[simp, grind =] lemma extSeqRank_inr {N : ℕ} (i : Fin (N + 1)) :
    extSeqRank (Sum.inr i : ExtSeqVar N) = 3 * i.1 := rfl

@[simp, grind =] lemma extSeqRank_inl_inl {N : ℕ} (i : Fin (N + 1)) :
    extSeqRank (Sum.inl (Sum.inl i) : ExtSeqVar N) = 3 * i.1 + 1 := rfl

@[simp, grind =] lemma extSeqRank_inl_inr {N : ℕ} (j : Fin N) :
    extSeqRank (Sum.inl (Sum.inr j) : ExtSeqVar N) = 3 * j.1 + 2 := rfl

/-- Strict compatibility of `D₀ : Digraph (ExtSeqVar N)` with the confounder-first extended
sequential order `U₁ < L₁ < A₁ < ... < U_N < L_N < A_N < U_{N+1} < Y`. -/
def IsExtSeqOrdered {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) : Prop :=
  ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extSeqRank u < extSeqRank v

/-- Definitional unfolding of `IsExtSeqOrdered`. -/
lemma isExtSeqOrdered_def {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) :
    IsExtSeqOrdered D₀ = ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extSeqRank u < extSeqRank v := rfl

@[simp, grind =] theorem isExtSeqOrdered_iff {N : ℕ} {D₀ : Digraph (ExtSeqVar N)} :
    IsExtSeqOrdered D₀ ↔ ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extSeqRank u < extSeqRank v := .rfl

/-- Any digraph `D₀` strictly compatible with `extSeqRank` is acyclic. -/
theorem IsExtSeqOrdered.isAcyclic {N : ℕ} {D₀ : Digraph (ExtSeqVar N)} (h : IsExtSeqOrdered D₀) :
    D₀.IsAcyclic := by
  have hlt : ∀ {u v : ExtSeqVar N}, TransGen D₀.Adj u v → extSeqRank u < extSeqRank v := by
    intro u v huv; induction huv with
    | single hab => exact h hab
    | tail _ hab ih => exact ih.trans (h hab)
  exact fun v hv ↦ Nat.lt_irrefl _ (hlt hv)

/-- `IsExtSeqOrdered D₀` implies `IsExtStageCompatible D₀`. -/
theorem IsExtSeqOrdered.isExtStageCompatible {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (h : IsExtSeqOrdered D₀) : IsExtStageCompatible D₀ := by
  refine ⟨h.isAcyclic, fun u v huv ↦ ?_⟩
  have hlt := h huv
  rcases u with (i₁ | j₁) | k₁ <;> rcases v with (i₂ | j₂) | k₂ <;> simp at hlt ⊢ <;> omega

/-- Observable-first linear rank on `ExtSeqVar N` inducing the strict order
`L₁ < U₁ < A₁ < ... < L_N < U_N < A_N < Y < U_{N+1}`. -/
def extObsFirstRank {N : ℕ} : ExtSeqVar N → ℕ
  | Sum.inl (Sum.inl i) => 3 * i.1
  | Sum.inr i => 3 * i.1 + 1
  | Sum.inl (Sum.inr j) => 3 * j.1 + 2

/-- Definitional unfolding of `extObsFirstRank`. -/
lemma extObsFirstRank_def {N : ℕ} :
    (extObsFirstRank (N := N)) = fun
      | Sum.inl (Sum.inl i) => 3 * i.1
      | Sum.inr i => 3 * i.1 + 1
      | Sum.inl (Sum.inr j) => 3 * j.1 + 2 := rfl

@[simp, grind =] lemma extObsFirstRank_inl_inl {N : ℕ} (i : Fin (N + 1)) :
    extObsFirstRank (Sum.inl (Sum.inl i) : ExtSeqVar N) = 3 * i.1 := rfl

@[simp, grind =] lemma extObsFirstRank_inr {N : ℕ} (i : Fin (N + 1)) :
    extObsFirstRank (Sum.inr i : ExtSeqVar N) = 3 * i.1 + 1 := rfl

@[simp, grind =] lemma extObsFirstRank_inl_inr {N : ℕ} (j : Fin N) :
    extObsFirstRank (Sum.inl (Sum.inr j) : ExtSeqVar N) = 3 * j.1 + 2 := rfl

/-- Strict compatibility of `D₀ : Digraph (ExtSeqVar N)` with the observable-first extended
sequential order `L₁ < U₁ < A₁ < ... < L_N < U_N < A_N < Y < U_{N+1}`. -/
def IsExtObsFirstOrdered {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) : Prop :=
  ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extObsFirstRank u < extObsFirstRank v

/-- Definitional unfolding of `IsExtObsFirstOrdered`. -/
lemma isExtObsFirstOrdered_def {N : ℕ} (D₀ : Digraph (ExtSeqVar N)) :
    IsExtObsFirstOrdered D₀ =
      ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extObsFirstRank u < extObsFirstRank v := rfl

@[simp, grind =] theorem isExtObsFirstOrdered_iff {N : ℕ} {D₀ : Digraph (ExtSeqVar N)} :
    IsExtObsFirstOrdered D₀ ↔
      ∀ ⦃u v : ExtSeqVar N⦄, D₀.Adj u v → extObsFirstRank u < extObsFirstRank v := .rfl

/-- Any digraph `D₀` strictly compatible with `extObsFirstRank` is acyclic. -/
theorem IsExtObsFirstOrdered.isAcyclic {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (h : IsExtObsFirstOrdered D₀) : D₀.IsAcyclic := by
  have hlt : ∀ {u v : ExtSeqVar N},
      TransGen D₀.Adj u v → extObsFirstRank u < extObsFirstRank v := by
    intro u v huv; induction huv with
    | single hab => exact h hab
    | tail _ hab ih => exact ih.trans (h hab)
  exact fun v hv ↦ Nat.lt_irrefl _ (hlt hv)

/-- `IsExtObsFirstOrdered D₀` implies `IsExtStageCompatible D₀`. -/
theorem IsExtObsFirstOrdered.isExtStageCompatible {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (h : IsExtObsFirstOrdered D₀) : IsExtStageCompatible D₀ := by
  refine ⟨h.isAcyclic, fun u v huv ↦ ?_⟩
  have hlt := h huv
  rcases u with (i₁ | j₁) | k₁ <;> rcases v with (i₂ | j₂) | k₂ <;> simp at hlt ⊢ <;> omega

/-- Under `IsExtObsFirstOrdered D₀`, `U_{i+1}` cannot point into `L_{i+1}` at the same stage `i`. -/
theorem IsExtObsFirstOrdered.not_adj_inr_inl_self {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (h : IsExtObsFirstOrdered D₀) (i : Fin (N + 1)) :
    ¬ D₀.Adj (Sum.inr i) (Sum.inl (Sum.inl i)) := fun hadj ↦ by
  have hlt := h hadj; simp at hlt

private lemma getVert_mem_support_aux {W : Type*} {G : SimpleGraph W} :
    ∀ {a b : W} (w : G.Walk a b) {v : W}, v ∈ w.support → ∃ j ≤ w.length, w.getVert j = v
  | _, _, .nil, _, hv => ⟨0, le_rfl, (List.mem_singleton.mp hv).symm⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ _ rest, _, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := getVert_mem_support_aux rest hv'
      exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩

private lemma exists_last_walk_vert_aux {W : Type*} {G : SimpleGraph W}
    {a b : W} (w : G.Walk a b) (P : W → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ i : ℕ, i < w.length ∧ P (w.getVert i) ∧ ∀ v ∈ (w.drop (i + 1)).support, ¬ P v := by
  classical
  have hex : ∃ t : ℕ, t ≤ w.length ∧ P (w.getVert (w.length - t)) :=
    ⟨w.length, le_rfl, by rw [Nat.sub_self, SimpleGraph.Walk.getVert_zero]; exact ha⟩
  let t₀ := Nat.find hex; obtain ⟨ht₀_le, ht₀_P⟩ := Nat.find_spec hex
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ hb <| by
    have hP0 : P (w.getVert (w.length - t₀)) := ht₀_P
    rwa [h0, Nat.sub_zero, SimpleGraph.Walk.getVert_length] at hP0
  let i := w.length - t₀; refine ⟨i, by omega, ht₀_P, fun v hv hPv ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := getVert_mem_support_aux (w.drop (i + 1)) hv
  rw [SimpleGraph.Walk.drop_length] at hr; rw [SimpleGraph.Walk.drop_getVert] at hPv
  exact Nat.find_min hex (m := w.length - (i + 1 + r)) (by omega)
    ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self (by omega : i + 1 + r ≤ w.length)]⟩

/-- Cut-set sufficient criterion for ancestral moral separation on a digraph. -/
theorem isMoralSeparated_of_cut {W : Type*} {D : Digraph W} {Y X Z U_sup S : Set W}
    (hU : D.ancestorSet (Y ∪ X ∪ Z) ⊆ U_sup) (hXS : X ⊆ S) (hYS : ∀ y ∈ Y, y ∉ S)
    (hcut : ∀ s ∈ S, s ∈ U_sup → s ∉ Z → ∀ t ∈ U_sup, t ≠ s →
      (D.Adj s t ∨ D.Adj t s ∨ ∃ c ∈ U_sup, D.Adj s c ∧ D.Adj t c) → t ∈ S ∪ Z) :
    D.IsMoralSeparated Y X Z := by
  classical
  rw [isMoralSeparated_iff]; intro y hy x hx hyA hxA p
  let U := D.ancestorSet (Y ∪ X ∪ Z)
  let q : (D.induce U).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩ := p.reverse
  obtain ⟨i, hilt, hiS, htail_notS⟩ :=
    exists_last_walk_vert_aux q (fun w : U ↦ w.1 ∈ S) (hXS hx) (hYS y hy)
  have hi_supp : q.getVert i ∈ p.support := by
    have h := q.getVert_mem_support i; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
  by_cases hiZ : (q.getVert i).1 ∈ Z
  · exact ⟨q.getVert i, hi_supp, hiZ⟩
  · have hi1_notS : (q.getVert (i + 1)).1 ∉ S := by
      have hmem : (q.drop (i + 1)).getVert 0 ∈ (q.drop (i + 1)).support :=
        SimpleGraph.Walk.getVert_mem_support _ 0
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_zero] at hmem; exact htail_notS _ hmem
    have hadj := (moralGraph_adj _ _ _).mp (q.adj_getVert_succ hilt)
    have hne_val : (q.getVert (i + 1)).1 ≠ (q.getVert i).1 :=
      fun heq ↦ hadj.1 (Subtype.ext heq.symm)
    have hlink : D.Adj (q.getVert i).1 (q.getVert (i + 1)).1 ∨
        D.Adj (q.getVert (i + 1)).1 (q.getVert i).1 ∨
        ∃ c ∈ U_sup, D.Adj (q.getVert i).1 c ∧ D.Adj (q.getVert (i + 1)).1 c := by
      rcases hadj.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
      · exact .inl ((induce_adj (S := U)).mp h₁)
      · exact .inr (.inl ((induce_adj (S := U)).mp h₂))
      · exact .inr (.inr ⟨c.1, hU c.2, (induce_adj (S := U)).mp hc₁,
          (induce_adj (S := U)).mp hc₂⟩)
    have htSZ := hcut _ hiS (hU (q.getVert i).2) hiZ _ (hU (q.getVert (i + 1)).2) hne_val hlink
    have hi1_supp : q.getVert (i + 1) ∈ p.support := by
      have h := q.getVert_mem_support (i + 1)
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
    exact ⟨q.getVert (i + 1), hi1_supp, htSZ.resolve_left hi1_notS⟩

private lemma reflTransGen_some_of_isFounderNone {V : Type*} {D : Digraph (Option V)}
    (hF : IsFounderNone D) {u : V} {w : Option V} (h : ReflTransGen D.Adj (some u) w) :
    ∃ v : V, w = some v ∧ ReflTransGen (domainDigraph D).Adj u v := by
  induction h with
  | refl => exact ⟨u, rfl, .refl⟩
  | @tail _ b _ hab ih =>
    obtain ⟨m, rfl, hum⟩ := ih
    cases b with
    | none => exact (isFounderNone_iff.mp hF (some m) hab).elim
    | some v => exact ⟨v, rfl, hum.tail hab⟩

/-- Directed paths in an `IsExtStageCompatible` digraph preserve `extStageRank` monotonicity. -/
theorem extStageRank_le_of_reflTransGen {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) {u v : ExtSeqVar N} (huv : ReflTransGen D₀.Adj u v) :
    extStageRank u ≤ extStageRank v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hab ih => exact ih.trans (hcomp.2 hab)

/-- Ancestral-set `extStageRank` upper bound in a founder-augmented stage-compatible digraph. -/
theorem ancestorSet_stage_bound {N : ℕ} {D : Digraph (Option (ExtSeqVar N))}
    (hF : IsFounderNone D) (hcomp : IsExtStageCompatible (domainDigraph D)) {T : Set (ExtSeqVar N)}
    {B : ℕ} (hT : ∀ t ∈ T, extStageRank t ≤ B) :
    D.ancestorSet (Option.some '' T ∪ {none}) ⊆ {none} ∪ Option.some '' {u | extStageRank u ≤ B} :=
  by
  rintro (_ | u) hu
  · exact .inl rfl
  · obtain ⟨w, hw, huw⟩ := mem_ancestorSet_iff.mp hu
    obtain ⟨v, rfl, huv⟩ := reflTransGen_some_of_isFounderNone hF huw
    rcases hw with ⟨t, ht, htv⟩ | hnone
    · cases Option.some.inj htv
      exact .inr ⟨u, (extStageRank_le_of_reflTransGen hcomp huv).trans (hT v ht), rfl⟩
    · exact (Option.some_ne_none v (Set.mem_singleton_iff.mp hnone)).elim

/-- **Graphical extended stability criterion**: if `D : Digraph (Option (ExtSeqVar N))` has `none`
pointing only into `extActSet N` (`HasSigmaOnlyIntoActions D (extActSet N)`) and
`(domainDigraph D)` is stage-compatible (`IsExtStageCompatible (domainDigraph D)`), then
`{Sum.inl (Sum.inl i), Sum.inr i}` and `{none}` are ancestrally morally separated by
`Option.some '' extHistAfterAct N i.1` at every stage `i : Fin (N + 1)`. -/
theorem isMoralSeparated_extHistAfterAct_of_hasSigmaOnlyIntoActions {N : ℕ}
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (i : Fin (N + 1)) :
    D.IsMoralSeparated (Option.some '' {Sum.inl (Sum.inl i), Sum.inr i}) {none}
      (Option.some '' extHistAfterAct N i.1) := by
  let Y₀ : Set (ExtSeqVar N) := {Sum.inl (Sum.inl i), Sum.inr i}
  let Z₀ : Set (ExtSeqVar N) := extHistAfterAct N i.1
  let U_sup : Set (Option (ExtSeqVar N)) :=
    {none} ∪ Option.some '' {u | extStageRank u ≤ 2 * i.1}
  have hU : D.ancestorSet (Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀) ⊆ U_sup := by
    have heq : Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀ =
        Option.some '' (Y₀ ∪ Z₀) ∪ {none} := by
      rw [Set.union_right_comm, ← Set.image_union]
    rw [heq]
    refine ancestorSet_stage_bound hsig.isFounderNone hcomp fun t ht ↦ ?_
    rcases ht with (rfl | rfl) | htZ
    · simp
    · simp
    · exact Nat.le_of_lt (extStageRank_lt_two_mul_iff.mpr htZ)
  refine isMoralSeparated_of_cut hU (S := {none}) Set.Subset.rfl
    (by rintro _ ⟨_, _, h⟩ hnone; exact Option.some_ne_none _ (h.trans hnone)) ?_
  rintro _ rfl _ _ (_ | t) htU _ hlink
  · exact .inl rfl
  · refine .inr ⟨t, extStageRank_lt_two_mul_iff.mp ?_, rfl⟩
    rcases hlink with h₁ | h₂ | ⟨_ | c, hcU, hc₁, hc₂⟩
    · obtain ⟨j, rfl⟩ := hsig.mem_of_adj_none_some h₁
      rcases htU with hnone | ⟨u, hu, hut⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj hut; simp at hu ⊢; omega
    · exact (isFounderNone_iff.mp hsig.isFounderNone _ h₂).elim
    · exact (isFounderNone_iff.mp hsig.isFounderNone _ hc₁).elim
    · obtain ⟨j, rfl⟩ := hsig.mem_of_adj_none_some hc₁
      rcases hcU with hnone | ⟨u, hu, huc⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj huc
        have hle := hcomp.2 (domainDigraph_adj D t (Sum.inl (Sum.inr j)) |>.mpr hc₂)
        simp at hu hle; omega

/-- **Graphical sequential randomization criterion**: if `D` satisfies
`HasSigmaOnlyIntoActions D (extActSet N)`, `IsExtStageCompatible (domainDigraph D)`, and has no arcs
from `Sum.inr k` (`𝒰`) into `Sum.inl (Sum.inr j)` (`𝒜`), then `{some (Sum.inl (Sum.inl i))}` and
`{none}` are ancestrally morally separated by `Option.some '' extObsHistAfterAct N i.1` for all
`i : Fin (N + 1)`. -/
theorem isMoralSeparated_extObsHistAfterAct_of_no_confounder_to_act {N : ℕ}
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D))
    (hnoUA : ∀ (k : Fin (N + 1)) (j : Fin N),
      ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inl (Sum.inr j)))
    (i : Fin (N + 1)) :
    D.IsMoralSeparated {some (Sum.inl (Sum.inl i))} {none}
      (Option.some '' extObsHistAfterAct N i.1) := by
  let Y₀ : Set (ExtSeqVar N) := {Sum.inl (Sum.inl i)}
  let Z₀ : Set (ExtSeqVar N) := extObsHistAfterAct N i.1
  let U_sup : Set (Option (ExtSeqVar N)) :=
    {none} ∪ Option.some '' {u | extStageRank u ≤ 2 * i.1}
  have hsing : ({some (Sum.inl (Sum.inl i))} : Set (Option (ExtSeqVar N))) = Option.some '' Y₀ :=
    (Set.image_singleton).symm
  rw [hsing]
  have hU : D.ancestorSet (Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀) ⊆ U_sup := by
    have heq : Option.some '' Y₀ ∪ {none} ∪ Option.some '' Z₀ =
        Option.some '' (Y₀ ∪ Z₀) ∪ {none} := by
      rw [Set.union_right_comm, ← Set.image_union]
    rw [heq]
    refine ancestorSet_stage_bound hsig.isFounderNone hcomp fun t ht ↦ ?_
    rcases ht with rfl | htZ
    · simp
    · exact Nat.le_of_lt (extStageRank_lt_two_mul_iff.mpr (.inl htZ))
  refine isMoralSeparated_of_cut hU (S := {none}) Set.Subset.rfl
    (by rintro _ ⟨_, _, h⟩ hnone; exact Option.some_ne_none _ (h.trans hnone)) ?_
  rintro _ rfl _ _ (_ | t) htU _ hlink
  · exact .inl rfl
  · refine .inr ⟨t, ?_, rfl⟩
    rcases hlink with h₁ | h₂ | ⟨_ | c, hcU, hc₁, hc₂⟩
    · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some h₁)
      subst t
      rcases htU with hnone | ⟨u, hu, hut⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj hut
        simp only [Set.mem_ofPred_eq, extStageRank_inl_inr] at hu
        exact inl_mem_extObsHistAfterAct_iff.mpr (inr_mem_histAfterAct_iff.mpr (by omega))
    · exact (isFounderNone_iff.mp hsig.isFounderNone _ h₂).elim
    · exact (isFounderNone_iff.mp hsig.isFounderNone _ hc₁).elim
    · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some hc₁)
      subst c
      rcases hcU with hnone | ⟨u, hu, huc⟩
      · exact (Option.some_ne_none _ hnone).elim
      · cases Option.some.inj huc
        have hadj_dom : (domainDigraph D).Adj t (Sum.inl (Sum.inr j)) := hc₂
        have hle := hcomp.2 hadj_dom
        simp only [Set.mem_ofPred_eq, extStageRank_inl_inr] at hu hle
        rcases t with (i' | j') | k
        · simp only [extStageRank_inl_inl] at hle
          exact inl_mem_extObsHistAfterAct_iff.mpr (inl_mem_histAfterAct_iff.mpr (by omega))
        · simp only [extStageRank_inl_inr] at hle
          exact inl_mem_extObsHistAfterAct_iff.mpr (inr_mem_histAfterAct_iff.mpr (by omega))
        · exact (hnoUA k j hadj_dom).elim

/-- Under `IsFounderNone D`, `IsExtStageCompatible (domainDigraph D)`, and absence of `𝒰 → 𝒜` arcs,
`{some (Sum.inl (Sum.inr j))}` is ancestrally morally separated from
`Option.some '' confounderPrefix N (j.1 + 1)` by `{none} ∪ Option.some '' extObsHistBeforeAct N j.1`
at every action stage `j : Fin N`. -/
theorem isMoralSeparated_seqRandomization_of_no_confounder_to_act {N : ℕ}
    {D : Digraph (Option (ExtSeqVar N))} (hF : IsFounderNone D)
    (hcomp : IsExtStageCompatible (domainDigraph D))
    (hnoUA : ∀ (k : Fin (N + 1)) (j : Fin N),
      ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inl (Sum.inr j)))
    (j : Fin N) :
    D.IsMoralSeparated {some (Sum.inl (Sum.inr j))}
      (Option.some '' confounderPrefix N (j.1 + 1))
      ({none} ∪ Option.some '' extObsHistBeforeAct N j.1) := by
  let aNode : ExtSeqVar N := Sum.inl (Sum.inr j)
  let B₀ : Set (ExtSeqVar N) := confounderPrefix N (j.1 + 1)
  let C₀ : Set (ExtSeqVar N) := extObsHistBeforeAct N j.1
  let U_sup : Set (Option (ExtSeqVar N)) :=
    {none} ∪ Option.some '' ({aNode} ∪ B₀ ∪ C₀)
  have hU : D.ancestorSet ({some aNode} ∪ Option.some '' B₀ ∪ ({none} ∪ Option.some '' C₀)) ⊆
      U_sup := by
    have heq : {some aNode} ∪ Option.some '' B₀ ∪ ({none} ∪ Option.some '' C₀) =
        Option.some '' ({aNode} ∪ B₀ ∪ C₀) ∪ {none} := by
      ext w; cases w with
      | none => simp
      | some z => simp
    rw [heq]
    refine (ancestorSet_stage_bound hF hcomp (B := 2 * j.1 + 1) fun t ht ↦ ?_).trans ?_
    · rcases ht with (rfl | htB) | htC
      · simp [aNode]
      · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp htB; simp; omega
      · obtain ⟨v, hv, rfl⟩ := htC
        rcases v with i | j'
        · have hi := inl_mem_histBeforeAct_iff.mp hv; simp; omega
        · have hj' := inr_mem_histBeforeAct_iff.mp hv; simp; omega
    · rintro (_ | u) hu
      · exact .inl rfl
      · rcases hu with hnone | ⟨u', hu', hu'u⟩
        · exact (Option.some_ne_none u hnone).elim
        · cases Option.some.inj hu'u
          refine .inr ⟨u, ?_, rfl⟩
          rcases u with (i | j') | k
          · simp only [Set.mem_ofPred_eq, extStageRank_inl_inl] at hu'
            exact .inr (inl_mem_extObsHistBeforeAct_iff.mpr
              (inl_mem_histBeforeAct_iff.mpr (by omega)))
          · simp only [Set.mem_ofPred_eq, extStageRank_inl_inr] at hu'
            rcases Nat.lt_or_eq_of_le (by omega : j'.1 ≤ j.1) with hlt | heq'
            · exact .inr (inl_mem_extObsHistBeforeAct_iff.mpr
                (inr_mem_histBeforeAct_iff.mpr hlt))
            · exact .inl (.inl (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext heq')))
          · simp only [Set.mem_ofPred_eq, extStageRank_inr] at hu'
            exact .inl (.inr (inr_mem_confounderPrefix_iff.mpr (by omega)))
  have hsymm : D.IsMoralSeparated (Option.some '' B₀) {some aNode}
      ({none} ∪ Option.some '' C₀) := by
    have hcomm : Option.some '' B₀ ∪ {some aNode} ∪ ({none} ∪ Option.some '' C₀) =
        {some aNode} ∪ Option.some '' B₀ ∪ ({none} ∪ Option.some '' C₀) := by
      ext; simp only [Set.mem_union]; tauto
    refine isMoralSeparated_of_cut (hcomm ▸ hU) (S := {some aNode}) Set.Subset.rfl
      (by rintro _ ⟨b, hb, rfl⟩ ha
          obtain ⟨k, _, rfl⟩ := mem_confounderPrefix_iff.mp hb
          exact absurd (Option.some.inj (Set.mem_singleton_iff.mp ha)).symm (by simp [aNode])) ?_
    rintro _ rfl _ _ t htU hne hlink
    rcases eq_or_ne t none with rfl | ht_non
    · exact .inr (.inl rfl)
    · obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.mp ht_non
      have ht_ne : t ≠ aNode := fun h ↦ hne (congrArg some h)
      have hnot_out : ∀ w : Option (ExtSeqVar N), w ∈ U_sup → w ≠ some aNode →
          ¬ D.Adj (some aNode) w := by
        rintro (_ | z) hz hzne hadj
        · exact isFounderNone_iff.mp hF _ hadj
        · rcases hz with hnone | ⟨z', hz', hz'z⟩
          · exact Option.some_ne_none z hnone
          · cases Option.some.inj hz'z
            have hle := hcomp.2 (domainDigraph_adj D aNode z |>.mpr hadj)
            rcases hz' with (rfl | hzB) | hzC
            · exact hzne rfl
            · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hzB
              simp [aNode] at hle; omega
            · obtain ⟨v, hv, rfl⟩ := hzC
              rcases v with i | j'
              · have hi := inl_mem_histBeforeAct_iff.mp hv; simp [aNode] at hle; omega
              · have hj' := inr_mem_histBeforeAct_iff.mp hv; simp [aNode] at hle; omega
      rcases hlink with h₁ | h₂ | ⟨c, hcU, hc₁, _⟩
      · exact (hnot_out (some t) htU hne h₁).elim
      · have hadj_dom : (domainDigraph D).Adj t aNode := h₂
        rcases htU with hnone | ⟨t', ht', ht't⟩
        · exact (Option.some_ne_none t hnone).elim
        · cases Option.some.inj ht't
          rcases ht' with (rfl | htB) | htC
          · exact (ht_ne rfl).elim
          · obtain ⟨k, _, rfl⟩ := mem_confounderPrefix_iff.mp htB
            exact (hnoUA k j hadj_dom).elim
          · exact .inr (.inr ⟨t, htC, rfl⟩)
      · rcases eq_or_ne c (some aNode) with rfl | hc_ne
        · exact (hcomp.1.isLoopless.not_adj_self aNode hc₁).elim
        · exact (hnot_out c hcU hc_ne hc₁).elim
  exact (D.isDSeparated_iff_isMoralSeparated _ _ _).mp
    (((D.isDSeparated_iff_isMoralSeparated _ _ _).mpr hsymm).symm)

/-- **Graphical sequential irrelevance criterion**: if `D` satisfies
`HasSigmaOnlyIntoActions D (extActSet N)` and `IsExtStageCompatible (domainDigraph D)`, has no arcs
from
earlier confounders `Sum.inr k` (`k.1 < i.1`) into `Sum.inl (Sum.inl i)`, and if `Sum.inr i` points
into `Sum.inl (Sum.inl i)` then no `Sum.inr k` (`k.1 < i.1`) points into `Sum.inr i`, then
`{some (Sum.inl (Sum.inl i))}` and `{none} ∪ Option.some '' confounderPrefix N i.1` are ancestrally
morally separated by `Option.some '' extObsHistAfterAct N i.1`. -/
theorem isMoralSeparated_joint_of_no_confounder_to_obs {N : ℕ}
    {D : Digraph (Option (ExtSeqVar N))} (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) {i : Fin (N + 1)}
    (hnoUL : ∀ k : Fin (N + 1), k.1 < i.1 →
      ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inl (Sum.inl i)))
    (hnoUU : (domainDigraph D).Adj (Sum.inr i) (Sum.inl (Sum.inl i)) →
      ∀ k : Fin (N + 1), k.1 < i.1 → ¬ (domainDigraph D).Adj (Sum.inr k) (Sum.inr i)) :
    D.IsMoralSeparated {some (Sum.inl (Sum.inl i))}
      ({none} ∪ Option.some '' confounderPrefix N i.1)
      (Option.some '' extObsHistAfterAct N i.1) := by
  classical
  let lNode : ExtSeqVar N := Sum.inl (Sum.inl i)
  let uNode : ExtSeqVar N := Sum.inr i
  let B₀ : Set (ExtSeqVar N) := confounderPrefix N i.1
  let C₀ : Set (ExtSeqVar N) := extObsHistAfterAct N i.1
  let S : Set (Option (ExtSeqVar N)) :=
    if (domainDigraph D).Adj uNode lNode then {some lNode, some uNode} else {some lNode}
  let U_sup : Set (Option (ExtSeqVar N)) := S ∪ ({none} ∪ Option.some '' B₀) ∪ Option.some '' C₀
  have hU : D.ancestorSet ({some lNode} ∪ ({none} ∪ Option.some '' B₀) ∪ Option.some '' C₀) ⊆
      U_sup := by
    rintro (_ | u) hu
    · exact .inl (.inr (.inl rfl))
    · obtain ⟨w, hw, huw⟩ := mem_ancestorSet_iff.mp hu
      obtain ⟨v, rfl, huv⟩ := reflTransGen_some_of_isFounderNone hsig.isFounderNone huw
      have hv_mem : v = lNode ∨ v ∈ B₀ ∨ v ∈ C₀ := by
        rcases hw with (hvl | (hnone | ⟨b, hb, hbv⟩)) | ⟨c, hc, hcv⟩
        · exact .inl (Option.some.inj hvl)
        · exact (Option.some_ne_none v hnone).elim
        · exact .inr (.inl (Option.some.inj hbv ▸ hb))
        · exact .inr (.inr (Option.some.inj hcv ▸ hc))
      have hrank_v : extStageRank v ≤ 2 * i.1 := by
        rcases hv_mem with rfl | hvB | hvC
        · simp [lNode]
        · exact Nat.le_of_lt (extStageRank_lt_two_mul_iff.mpr (.inr hvB))
        · exact Nat.le_of_lt (extStageRank_lt_two_mul_iff.mpr (.inl hvC))
      have hrank_u := (extStageRank_le_of_reflTransGen hcomp huv).trans hrank_v
      rcases lt_or_eq_of_le hrank_u with hlt | heq_rk
      · rcases extStageRank_lt_two_mul_iff.mp hlt with huC | huB
        · exact .inr ⟨u, huC, rfl⟩
        · exact .inl (.inr (.inr ⟨u, huB, rfl⟩))
      · have hu_pair : u = lNode ∨ u = uNode := by
          rcases u with (i' | j') | k'
          · simp only [extStageRank_inl_inl] at heq_rk
            exact .inl (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega)))
          · simp only [extStageRank_inl_inr] at heq_rk; omega
          · simp only [extStageRank_inr] at heq_rk
            exact .inr (congrArg Sum.inr (Fin.ext (by omega)))
        rcases hu_pair with rfl | rfl
        · refine .inl (.inl ?_); dsimp only [S]; split_ifs <;> simp
        · have hvu := extStageRank_le_of_reflTransGen hcomp huv
          have hv_eq_l : v = lNode := by
            rcases hv_mem with rfl | hvB | hvC
            · rfl
            · exact absurd ((heq_rk.symm.trans_le hvu).trans_lt
                (extStageRank_lt_two_mul_iff.mpr (.inr hvB))) (lt_irrefl _)
            · exact absurd ((heq_rk.symm.trans_le hvu).trans_lt
                (extStageRank_lt_two_mul_iff.mpr (.inl hvC))) (lt_irrefl _)
          subst hv_eq_l
          rcases reflTransGen_iff_eq_or_transGen.mp huv with heq_ul | htr
          · exfalso; simp [lNode, uNode] at heq_ul
          · obtain ⟨m, hum, hml⟩ := TransGen.head'_iff.mp htr
            have hm_rk := le_antisymm
              ((extStageRank_le_of_reflTransGen hcomp hml).trans (by simp [lNode]))
              ((by simp [uNode] : 2 * i.1 = extStageRank uNode).trans_le (hcomp.2 hum))
            have hm_pair : m = lNode ∨ m = uNode := by
              rcases m with (i' | j') | k'
              · simp only [extStageRank_inl_inl] at hm_rk
                exact .inl (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega)))
              · simp only [extStageRank_inl_inr] at hm_rk; omega
              · simp only [extStageRank_inr] at hm_rk
                exact .inr (congrArg Sum.inr (Fin.ext (by omega)))
            rcases hm_pair with rfl | rfl
            · refine .inl (.inl ?_); dsimp only [S]; rw [ite_eq_left hum]; simp
            · exact (hcomp.1.isLoopless.not_adj_self uNode hum).elim
  have hsymm : D.IsMoralSeparated ({none} ∪ Option.some '' B₀) {some lNode}
      (Option.some '' C₀) := by
    have hcomm : ({none} ∪ Option.some '' B₀) ∪ {some lNode} ∪ Option.some '' C₀ =
        {some lNode} ∪ ({none} ∪ Option.some '' B₀) ∪ Option.some '' C₀ := by
      ext; simp only [Set.mem_union]; tauto
    refine isMoralSeparated_of_cut (hcomm ▸ hU) (S := S)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; dsimp only [S]; split_ifs <;> simp)
      (by rintro y (rfl | ⟨b, hb, rfl⟩) hyS
          · dsimp only [S] at hyS; split_ifs at hyS <;> simp at hyS
          · obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hb
            have hne_u : Sum.inr k ≠ uNode := fun h ↦ hk.ne (congrArg Fin.val (Sum.inr.inj h))
            dsimp only [S] at hyS; split_ifs at hyS <;> simp [lNode, hne_u] at hyS) ?_
    intro s hsS _ _ t htU _ hlink
    have hs_cases : s = some lNode ∨ ((domainDigraph D).Adj uNode lNode ∧ s = some uNode) := by
      dsimp only [S] at hsS; split_ifs at hsS with hul
      · exact hsS.imp_right fun h ↦ ⟨hul, h⟩
      · exact .inl hsS
    have hno_out_S : ∀ z ∈ S, ∀ w ∈ U_sup, D.Adj z w → w ∈ S := by
      intro z hzS w hwU hzw
      have hz_dom : ∃ z₀ : ExtSeqVar N, z = some z₀ ∧ (z₀ = lNode ∨ z₀ = uNode) := by
        dsimp only [S] at hzS; split_ifs at hzS
        · rcases hzS with rfl | rfl; exacts [⟨lNode, rfl, .inl rfl⟩, ⟨uNode, rfl, .inr rfl⟩]
        · exact ⟨lNode, hzS, .inl rfl⟩
      obtain ⟨z₀, rfl, hz₀⟩ := hz_dom
      cases w with
      | none => exact (isFounderNone_iff.mp hsig.isFounderNone _ hzw).elim
      | some w₀ =>
        rcases hwU with (hwS | (hnone | ⟨b, hb, hbw⟩)) | ⟨c, hc, hcw⟩
        · exact hwS
        · exact (Option.some_ne_none w₀ hnone).elim
        · cases Option.some.inj hbw
          have hle := hcomp.2 (domainDigraph_adj D z₀ w₀ |>.mpr hzw)
          have hlt := extStageRank_lt_two_mul_iff.mpr (.inr hb)
          rcases hz₀ with rfl | rfl <;> simp [lNode, uNode] at hle <;> omega
        · cases Option.some.inj hcw
          have hle := hcomp.2 (domainDigraph_adj D z₀ w₀ |>.mpr hzw)
          have hlt := extStageRank_lt_two_mul_iff.mpr (.inl hc)
          rcases hz₀ with rfl | rfl <;> simp [lNode, uNode] at hle <;> omega
    have hpa_S : ∀ z ∈ S, ∀ p ∈ U_sup, D.Adj p z → p ∈ S ∪ Option.some '' C₀ := by
      intro z hzS p hpU hpz
      by_cases hpS : p ∈ S
      · exact .inl hpS
      · have hz_cases : z = some lNode ∨ ((domainDigraph D).Adj uNode lNode ∧ z = some uNode) := by
          dsimp only [S] at hzS; split_ifs at hzS with hul
          · exact hzS.imp_right fun h ↦ ⟨hul, h⟩
          · exact .inl hzS
        cases p with
        | none =>
          rcases hz_cases with rfl | ⟨_, rfl⟩
          · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some hpz)
            simp [lNode] at hj
          · obtain ⟨j, hj⟩ := mem_extActSet_iff.mp (hsig.mem_of_adj_none_some hpz)
            simp [uNode] at hj
        | some p₀ =>
          rcases hpU with (hpS' | (hnone | ⟨b, hb, hbp⟩)) | ⟨c, hc, hcp⟩
          · exact (hpS hpS').elim
          · exact (Option.some_ne_none p₀ hnone).elim
          · cases Option.some.inj hbp
            obtain ⟨k, hk, rfl⟩ := mem_confounderPrefix_iff.mp hb
            rcases hz_cases with rfl | ⟨hul, rfl⟩
            · exact (hnoUL k hk hpz).elim
            · exact (hnoUU hul k hk hpz).elim
          · cases Option.some.inj hcp; exact .inr ⟨p₀, hc, rfl⟩
    rcases hlink with h₁ | h₂ | ⟨c, hcU, hc₁, hc₂⟩
    · exact .inl (hno_out_S s hsS t htU h₁)
    · exact hpa_S s hsS t htU h₂
    · exact hpa_S c (hno_out_S s hsS c hcU hc₁) t htU hc₂
  exact (D.isDSeparated_iff_isMoralSeparated _ _ _).mp
    (((D.isDSeparated_iff_isMoralSeparated _ _ _).mpr hsymm).symm)

/-- Under `IsExtObsFirstOrdered D₀` (`L₁ < U₁ < A₁ < ...`, the ordering of `fig:parner` and
`fig:parner1a`), deleting arrows from `Sum.inr k` (`k.1 < i.1`) into `Sum.inl (Sum.inl i)` directly
yields joint moral separation `{some L_{i+1}} ⊥_m ({none} ∪ some '' Ū_i) | some '' (L̄_i, Ā_i)`. -/
theorem isMoralSeparated_joint_of_isExtObsFirstOrdered {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hord : IsExtObsFirstOrdered D₀) {i : Fin (N + 1)}
    (hnoUL : ∀ k : Fin (N + 1), k.1 < i.1 → ¬ D₀.Adj (Sum.inr k) (Sum.inl (Sum.inl i))) :
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some (Sum.inl (Sum.inl i))}
      ({none} ∪ Option.some '' confounderPrefix N i.1)
      (Option.some '' extObsHistAfterAct N i.1) := by
  refine isMoralSeparated_joint_of_no_confounder_to_obs
    (hasSigmaOnlyIntoActions_influenceDiagram D₀ (extActSet N))
    (by simpa using hord.isExtStageCompatible)
    (fun k hk ↦ by simpa using hnoUL k hk)
    (fun hadj ↦ (hord.not_adj_inr_inl_self i (by simpa using hadj)).elim)

/-- Under `IsExtSeqOrdered D₀` (`U₁ < L₁ < A₁ < ...`), absence of arrows from all `Sum.inr k` into
`Sum.inl (Sum.inl i)` yields joint moral separation
`{some L_{i+1}} ⊥_m ({none} ∪ some '' Ū_i) | some '' (L̄_i, Ā_i)`. -/
theorem isMoralSeparated_joint_of_isExtSeqOrdered {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hord : IsExtSeqOrdered D₀) {i : Fin (N + 1)}
    (hnoUL : ∀ k : Fin (N + 1), ¬ D₀.Adj (Sum.inr k) (Sum.inl (Sum.inl i))) :
    (influenceDiagram D₀ (extActSet N)).IsMoralSeparated {some (Sum.inl (Sum.inl i))}
      ({none} ∪ Option.some '' confounderPrefix N i.1)
      (Option.some '' extObsHistAfterAct N i.1) := by
  refine isMoralSeparated_joint_of_no_confounder_to_obs
    (hasSigmaOnlyIntoActions_influenceDiagram D₀ (extActSet N))
    (by simpa using hord.isExtStageCompatible)
    (fun k _ ↦ by simpa using hnoUL k)
    (fun hadj ↦ (hnoUL i (by simpa using hadj)).elim)

end ExtendedStabilityDigraphs

end Papers.arxiv_1010_3425
