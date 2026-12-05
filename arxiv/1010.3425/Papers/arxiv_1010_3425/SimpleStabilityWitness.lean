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
public import Papers.arxiv_1010_3425.SimpleStabilityBridge

/-!
# Graphical Simple Stability and Two-Stage Dynamic Witness

Formalization of Section 8.3.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), verifying
graphical simple stability on `completeSeqDigraph`, stagewise manipulated influence diagrams and
Robins's variant, and constructing an explicit `N = 2` non-static dynamic-strategy witness under
standard Lean axioms.

## Main declarations

- **Graphical simple stability**: `seqVarRank`, `completeSeqDigraph`,
  `isAcyclic_completeSeqDigraph`, `isMoralSeparated_completeSeqDigraph_simpleStability`,
  `isSimpleStable_idRegimeDist_completeSeqDigraph`,
  `isMoralSeparated_manipulatedID_completeSeqDigraph`,
  `isMoralSeparated_robinsVariantDigraph_completeSeqDigraph`.
- **Concrete `N = 2` dynamic-strategy witness**: `twoStageNonStaticStrategy`,
  `twoStageNonStaticStrategy_ne_static`, `twoStageSimpleStableCPT`, `twoStageSimpleStableDist`,
  `twoStageSimpleStableDist_witness`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:relation}`, `\label{fig:simpdiagidash}`:
  `completeSeqDigraph`, `isMoralSeparated_completeSeqDigraph_simpleStability`,
  `isMoralSeparated_manipulatedID_completeSeqDigraph`,
  `isMoralSeparated_robinsVariantDigraph_completeSeqDigraph`, `twoStageNonStaticStrategy`,
  `twoStageSimpleStableDist_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory
open scoped BigOperators

/-! ### 3. Section 8.3.1 Graphical Simple Stability and Concrete Witness -/
section GraphicalSimpleStability
universe u
/-- Temporal rank on `SeqVar N`: `L_{i+1} ↦ 2 * i` and `A_{j+1} ↦ 2 * j + 1`. -/
def seqVarRank {N : ℕ} : SeqVar N → ℕ
  | Sum.inl i => 2 * i.1
  | Sum.inr j => 2 * j.1 + 1
@[simp, grind =] lemma seqVarRank_inl {N : ℕ} (i : Fin (N + 1)) :
    seqVarRank (Sum.inl i) = 2 * i.1 := rfl
@[simp, grind =] lemma seqVarRank_inr {N : ℕ} (j : Fin N) :
    seqVarRank (Sum.inr j) = 2 * j.1 + 1 := rfl
/-- Injectivity of `seqVarRank` on `SeqVar N`. -/
theorem seqVarRank_injective {N : ℕ} : Function.Injective (seqVarRank (N := N)) := by
  rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [seqVarRank_inl, seqVarRank_inr] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))
/-- Complete chronological DAG on `SeqVar N` with an arc `u → v` iff `seqVarRank u < seqVarRank v`.
-/
def completeSeqDigraph (N : ℕ) : Digraph (SeqVar N) where
  Adj u v := seqVarRank u < seqVarRank v
lemma completeSeqDigraph_def (N : ℕ) :
    completeSeqDigraph N = ⟨fun u v ↦ seqVarRank u < seqVarRank v⟩ := rfl
@[simp, grind =] theorem completeSeqDigraph_adj (N : ℕ) (u v : SeqVar N) :
    (completeSeqDigraph N).Adj u v ↔ seqVarRank u < seqVarRank v := Iff.rfl
/-- `completeSeqDigraph N` is acyclic. -/
theorem isAcyclic_completeSeqDigraph (N : ℕ) : (completeSeqDigraph N).IsAcyclic := by
  have hlt : ∀ {u v : SeqVar N},
      Relation.TransGen (completeSeqDigraph N).Adj u v → seqVarRank u < seqVarRank v := by
    intro u v huv; induction huv with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  exact fun v hv ↦ lt_irrefl _ (hlt hv)
private lemma exists_last_none_walk {W : Type*} {G : SimpleGraph W}
    {a b : W} (w : G.Walk a b) (P : W → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ i : ℕ, i < w.length ∧ P (w.getVert i) ∧ ¬ P (w.getVert (i + 1)) := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons _ u _ _ rest ih =>
    by_cases hu : P u
    · obtain ⟨i, hi, hp, hnp⟩ := ih hu hb
      exact ⟨i + 1, Nat.succ_lt_succ hi, hp, hnp⟩
    · exact ⟨0, Nat.zero_lt_succ _, ha, by simpa using hu⟩
private lemma isMoralSeparated_rank_cut {N : ℕ} (D : Digraph (Option (SeqVar N)))
    (hfounder : ∀ w, ¬ D.Adj w none)
    (hdom : ∀ {u v : SeqVar N}, D.Adj (some u) (some v) → seqVarRank u < seqVarRank v)
    {y : SeqVar N} {B m : ℕ} (hym : seqVarRank y ≤ B) (hhist : 2 * m ≤ B)
    (hchild : ∀ {v : SeqVar N}, D.Adj none (some v) → seqVarRank v ≤ B → seqVarRank v < 2 * m) :
    D.IsMoralSeparated {some y} {none} (Option.some '' histAfterAct N m) := by
  classical
  let U := D.ancestorSet ({some y} ∪ {none} ∪ Option.some '' histAfterAct N m)
  have hmemU : ∀ w : U, w.1 = none ∨ ∃ v : SeqVar N, w.1 = some v ∧ seqVarRank v ≤ B := by
    rintro ⟨_ | v, hvU⟩
    · exact .inl rfl
    · right; refine ⟨v, rfl, ?_⟩
      obtain ⟨t, ht, hvt⟩ := mem_ancestorSet_iff.mp hvU
      have hreach : ∀ {a : SeqVar N} {b : Option (SeqVar N)},
          Relation.ReflTransGen D.Adj (some a) b →
          ∃ c : SeqVar N, b = some c ∧ seqVarRank a ≤ seqVarRank c := fun {a b} hab ↦ by
        induction hab with
        | refl => exact ⟨a, rfl, le_rfl⟩
        | @tail _ d _ hcd ih =>
          obtain ⟨c₀, rfl, hac⟩ := ih; cases d with
          | none => exact (hfounder (some c₀) hcd).elim
          | some c' => exact ⟨c', rfl, hac.trans (hdom hcd).le⟩
      obtain ⟨c, rfl, hvc⟩ := hreach hvt
      rcases ht with (ht_y | ht_none) | ⟨u, hu, htu⟩
      · cases Option.some.inj (Set.mem_singleton_iff.mp ht_y); exact hvc.trans hym
      · exact (Option.some_ne_none _ (Set.mem_singleton_iff.mp ht_none)).elim
      · have huc : u = c := Option.some.inj htu
        subst huc
        have hu' : seqVarRank u < 2 * m := by
          cases u with
          | inl i => simp only [seqVarRank_inl]; have hi := inl_mem_histAfterAct_iff.mp hu; omega
          | inr j => simp only [seqVarRank_inr]; have hj := inr_mem_histAfterAct_iff.mp hu; omega
        exact hvc.trans (hu'.le.trans hhist)
  rw [isMoralSeparated_iff]; rintro _ rfl _ rfl hyU hnoneU p
  let q := p.reverse
  obtain ⟨k, hklt, hk_none, hk_not⟩ :=
    exists_last_none_walk q (fun w : U ↦ w.1 = none) rfl (Option.some_ne_none y)
  have hmem : q.getVert (k + 1) ∈ p.support := by
    have h := q.getVert_mem_support (k + 1)
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
  have hadj := (moralGraph_adj _ _ _).mp (q.adj_getVert_succ hklt)
  cases hnext : (q.getVert (k + 1)).1 with
  | none => exact (hk_not hnext).elim
  | some v =>
    have hv_lt : seqVarRank v < 2 * m := by
      rcases hmemU (q.getVert (k + 1)) with hnone | ⟨_, hv', hv_le⟩
      · exact (Option.some_ne_none _ (hnext.symm.trans hnone)).elim
      · cases Option.some.inj (hnext.symm.trans hv')
        rcases hadj.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
        · exact hchild (by have := (induce_adj (S := U)).mp h₁; rwa [hk_none, hnext] at this) hv_le
        · exact (hfounder _ (by
            have := (induce_adj (S := U)).mp h₂; rwa [hk_none, hnext] at this)).elim
        · rcases hc_val : c.1 with _ | cv
          · exact (hfounder _ (by
              have := (induce_adj (S := U)).mp hc₁; rwa [hk_none, hc_val] at this)).elim
          · have hcv_le : seqVarRank cv ≤ B := by
              rcases hmemU ⟨some cv, hc_val ▸ c.2⟩ with hnone | ⟨_, hv'', hle⟩
              · exact (Option.some_ne_none _ hnone).elim
              · cases Option.some.inj hv''; exact hle
            have hc₁' : D.Adj none (some cv) := by
              have := (induce_adj (S := U)).mp hc₁; rwa [hk_none, hc_val] at this
            have hc₂' : D.Adj (some v) (some cv) := by
              have := (induce_adj (S := U)).mp hc₂; rwa [hnext, hc_val] at this
            exact (hdom hc₂').trans (hchild hc₁' hcv_le)
    refine ⟨q.getVert (k + 1), hmem, v, ?_, hnext.symm⟩
    cases v with
    | inl i => exact inl_mem_histAfterAct_iff.mpr (by simp at hv_lt; omega)
    | inr j => exact inr_mem_histAfterAct_iff.mpr (by simp at hv_lt; omega)
/-- In the simple-stability influence diagram `influenceDiagram (completeSeqDigraph N) {v | ∃ j,
v = Sum.inr j}`, `{some (Sum.inl i)}` is ancestrally morally separated from `{none}` given
`Option.some '' histAfterAct N i.1` at every stage `i : Fin (N + 1)`. -/
theorem isMoralSeparated_completeSeqDigraph_simpleStability (N : ℕ) (i : Fin (N + 1)) :
    (influenceDiagram (completeSeqDigraph N) {v : SeqVar N | ∃ j, v = Sum.inr j}).IsMoralSeparated
      {some (Sum.inl i)} {none} (Option.some '' histAfterAct N i.1) := by
  refine isMoralSeparated_rank_cut _ (not_influenceDiagram_adj_none _ _)
    (fun {u v} h ↦ (influenceDiagram_adj_some_some _ _ u v).mp h)
    (B := 2 * i.1) (by simp) le_rfl fun {v} hv hle ↦ ?_
  obtain ⟨j, rfl⟩ := (influenceDiagram_adj_none_some _ _ _).mp hv
  simp at hle ⊢; omega
/-- Any regime CPT family on `influenceDiagram (completeSeqDigraph N) {v | ∃ j, v = Sum.inr j}`
induces a joint regime family satisfying `IsSimpleStable`. -/
theorem isSimpleStable_idRegimeDist_completeSeqDigraph {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)]
    {K : S → ∀ v : SeqVar N,
      (∀ w : (domainDigraph (influenceDiagram (completeSeqDigraph N)
        {v : SeqVar N | ∃ j, v = Sum.inr j})).inNeighborSet v, seqSpace L A w.1) →
      seqSpace L A v → ℝ}
    (hK : IsRegimeCPTFamily
      (influenceDiagram (completeSeqDigraph N) {v : SeqVar N | ∃ j, v = Sum.inr j}) K) :
    IsSimpleStable (idRegimeDist
      (influenceDiagram (completeSeqDigraph N) {v : SeqVar N | ∃ j, v = Sum.inr j}) K) := by
  intro i; rw [crossRegimeIndep_iff_dawidCondIndep
    (fun s ↦ isProbDist_idRegimeDist (isAcyclic_influenceDiagram (isAcyclic_completeSeqDigraph N) _)
      hK s)]
  have hsep := isMoralSeparated_completeSeqDigraph_simpleStability N i
  rw [← Set.image_singleton] at hsep
  exact dawidCondIndep_idRegimeDist_of_isMoralSeparated
    (isAcyclic_influenceDiagram (isAcyclic_completeSeqDigraph N) _) hK hsep
/-- Section 8.3.1 Figure 7: in the stage-`k` manipulated influence
diagram `manipulatedID (completeSeqDigraph N) Sum.inr paO paE (k.1 + 1)`,
`{some (Sum.inl (Fin.last N))}` is ancestrally morally separated from `{none}` given
`Option.some '' histAfterAct N (k.1 + 1)`. -/
theorem isMoralSeparated_manipulatedID_completeSeqDigraph (N : ℕ) (paO paE : Fin N → Set (SeqVar N))
    (hpaO : ∀ j, paO j ⊆ (completeSeqDigraph N).inNeighborSet (Sum.inr j))
    (hpaE : ∀ j, paE j ⊆ (completeSeqDigraph N).inNeighborSet (Sum.inr j)) (k : Fin N) :
    (manipulatedID (completeSeqDigraph N) Sum.inr paO paE (k.1 + 1)).IsMoralSeparated
      {some (Sum.inl (Fin.last N))} {none} (Option.some '' histAfterAct N (k.1 + 1)) := by
  refine isMoralSeparated_rank_cut _ (not_manipulatedID_adj_none _ _ _ _ _)
    (fun {u v} huv ↦ domainDigraph_manipulatedID_le hpaO hpaE (k.1 + 1) huv) (B := 2 * N) (by simp)
    (by have := k.2; omega) fun {v} hv _ ↦ ?_
  obtain ⟨j, rfl, hj⟩ := (manipulatedID_adj_none_some _ _ _ _ _ v).mp hv
  simp; omega
/-- Section 8.3.1 Figure 8: in Robins's variant digraph
`robinsVariantDigraph (completeSeqDigraph N) Sum.inr paO paE k`, `{Sum.inr k}` is ancestrally
morally separated from `{Sum.inl (Fin.last N)}` given `histBeforeAct N k.1`. -/
theorem isMoralSeparated_robinsVariantDigraph_completeSeqDigraph (N : ℕ)
    (paO paE : Fin N → Set (SeqVar N))
    (hpaO : ∀ j, paO j ⊆ (completeSeqDigraph N).inNeighborSet (Sum.inr j))
    (hpaE : ∀ j, paE j ⊆ (completeSeqDigraph N).inNeighborSet (Sum.inr j)) (k : Fin N) :
    (robinsVariantDigraph (completeSeqDigraph N) Sum.inr paO paE k).IsMoralSeparated
      {Sum.inr k} {Sum.inl (Fin.last N)} (histBeforeAct N k.1) := by
  have hman := isMoralSeparated_manipulatedID_completeSeqDigraph N paO paE hpaO hpaE k
  have hiff := isMoralSeparated_manipulatedID_iff_robinsVariantDigraph
    (completeSeqDigraph N) Sum.inr_injective paO paE k (yNode := Sum.inl (Fin.last N))
    Sum.inl_ne_inr (Lbar := obsPrefix N (k.1 + 1)) (by simp)
  have heq1 : obsPrefix N (k.1 + 1) ∪ {v | ∃ j : Fin N, j ≤ k ∧ Sum.inr j = v} =
      histAfterAct N (k.1 + 1) := by
    ext v; cases v with
    | inl i => simp
    | inr j => simp only [Set.mem_union, inr_notMem_obsPrefix, Set.mem_ofPred_eq, Sum.inr.injEq,
        exists_eq_right, false_or, inr_mem_histAfterAct_iff, Fin.le_def]; omega
  have heq2 : obsPrefix N (k.1 + 1) ∪ {v | ∃ j : Fin N, j < k ∧ Sum.inr j = v} =
      histBeforeAct N k.1 := by
    ext v; cases v with
    | inl i => simp
    | inr j => simp only [Set.mem_union, inr_notMem_obsPrefix, Set.mem_ofPred_eq, Sum.inr.injEq,
        exists_eq_right, false_or, inr_mem_histBeforeAct_iff]; omega
  rw [heq1, heq2, Set.image_singleton] at hiff
  exact hiff.mp hman
/-- Concrete `N = 2` non-static dynamic treatment strategy on binary spaces `Bool`:
`A₁` follows `L₁`, and `A₂` equals `L₁ xor L₂`. -/
def twoStageNonStaticStrategy : DynamicStrategy (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) where
  act j l := if j = 0 then l 0 else xor (l 0) (l 1)
  dependsOn_prefix j l₁ l₂ hl := by
    fin_cases j
    · exact hl 0 (by decide)
    · simp only [Fin.isValue]; rw [hl 0 (by decide), hl 1 (by decide)]
/-- Non-staticness of `twoStageNonStaticStrategy`: it differs from every
`DynamicStrategy.static a₀`. -/
theorem twoStageNonStaticStrategy_ne_static (a₀ : ∀ _ : Fin 2, Bool) :
    twoStageNonStaticStrategy ≠ DynamicStrategy.static a₀ := by
  intro heq
  have hT := congrFun (congrArg (fun g : DynamicStrategy _ _ ↦ g.act 0) heq) (fun _ ↦ true)
  have hF := congrFun (congrArg (fun g : DynamicStrategy _ _ ↦ g.act 0) heq) (fun _ ↦ false)
  change (true : Bool) = a₀ 0 at hT
  change (false : Bool) = a₀ 0 at hF
  exact Bool.noConfusion (hT.trans hF.symm)
/-- Concrete `N = 2` regime CPT family on `influenceDiagram (completeSeqDigraph 2) {v | ∃ j,
v = Sum.inr j}` realizing a non-static dynamic strategy under `s = true` and a positive
observational regime under `s = false`. -/
noncomputable def twoStageSimpleStableCPT (s : Bool) :
    ∀ v : SeqVar 2,
      (∀ w : (domainDigraph (influenceDiagram (completeSeqDigraph 2)
        {v : SeqVar 2 | ∃ j, v = Sum.inr j})).inNeighborSet v,
        seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) w.1) →
      seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v → ℝ
  | Sum.inl 0, _, _ => 1 / 2
  | Sum.inr 0, pa, a =>
      let l₀ : Bool := pa ⟨Sum.inl 0, by simp [mem_inNeighborSet_iff]⟩
      let a' : Bool := a
      if s then (if a' = l₀ then 1 else 0) else (if a' then 2 / 3 else 1 / 3)
  | Sum.inl 1, pa, l =>
      let a₀ : Bool := pa ⟨Sum.inr 0, by simp [mem_inNeighborSet_iff]⟩
      let l' : Bool := l
      if l' = a₀ then 3 / 4 else 1 / 4
  | Sum.inr 1, pa, a =>
      let l₀ : Bool := pa ⟨Sum.inl 0, by simp [mem_inNeighborSet_iff]⟩
      let l₁ : Bool := pa ⟨Sum.inl 1, by simp [mem_inNeighborSet_iff]⟩
      let a' : Bool := a
      if s then (if a' = xor l₀ l₁ then 1 else 0) else (if a' then 3 / 5 else 2 / 5)
  | Sum.inl 2, pa, y =>
      let a₀ : Bool := pa ⟨Sum.inr 0, by simp [mem_inNeighborSet_iff]⟩
      let a₁ : Bool := pa ⟨Sum.inr 1, by simp [mem_inNeighborSet_iff]⟩
      let y' : Bool := y
      if y' = xor a₀ a₁ then 4 / 5 else 1 / 5
/-- Concrete `N = 2` joint regime distributions induced by `twoStageSimpleStableCPT`. -/
noncomputable def twoStageSimpleStableDist (s : Bool) :
    (∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v) → ℝ :=
  idRegimeDist (influenceDiagram (completeSeqDigraph 2) {v : SeqVar 2 | ∃ j, v = Sum.inr j})
    twoStageSimpleStableCPT s
private lemma sum_seqSpace_bool (v : SeqVar 2)
    (f : seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v → ℝ) :
    (∑ b : seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v, f b) =
      f (by cases v <;> exact true) + f (by cases v <;> exact false) := by
  cases v with
  | inl i => exact Fintype.sum_bool f
  | inr j => exact Fintype.sum_bool f
private lemma isRegimeCPTFamily_twoStageSimpleStableCPT :
    IsRegimeCPTFamily
      (influenceDiagram (completeSeqDigraph 2) {v : SeqVar 2 | ∃ j, v = Sum.inr j})
      twoStageSimpleStableCPT := by
  refine ⟨fun s v pa ↦ ?_, fun v hn _ _ ↦ ?_⟩
  · rw [isProbDist_iff]
    rcases v with i | j
    · fin_cases i
      · refine ⟨fun _ ↦ by dsimp [twoStageSimpleStableCPT]; norm_num, ?_⟩
        rw [sum_seqSpace_bool]; dsimp [twoStageSimpleStableCPT]; norm_num
      · refine ⟨fun _ ↦ by dsimp [twoStageSimpleStableCPT]; split_ifs <;> norm_num, ?_⟩
        rw [sum_seqSpace_bool]; dsimp [twoStageSimpleStableCPT]
        cases (pa ⟨Sum.inr 0, by simp [mem_inNeighborSet_iff]⟩ : Bool) <;> simp <;> norm_num
      · refine ⟨fun _ ↦ by dsimp [twoStageSimpleStableCPT]; split_ifs <;> norm_num, ?_⟩
        rw [sum_seqSpace_bool]; dsimp [twoStageSimpleStableCPT]
        cases xor (pa ⟨Sum.inr 0, by simp [mem_inNeighborSet_iff]⟩ : Bool)
          (pa ⟨Sum.inr 1, by simp [mem_inNeighborSet_iff]⟩ : Bool) <;> simp <;> norm_num
    · fin_cases j
      · refine ⟨fun _ ↦ by dsimp [twoStageSimpleStableCPT]; split_ifs <;> norm_num, ?_⟩
        rw [sum_seqSpace_bool]; dsimp [twoStageSimpleStableCPT]
        cases s <;> cases (pa ⟨Sum.inl 0, by simp [mem_inNeighborSet_iff]⟩ : Bool) <;>
          simp <;> norm_num
      · refine ⟨fun _ ↦ by dsimp [twoStageSimpleStableCPT]; split_ifs <;> norm_num, ?_⟩
        rw [sum_seqSpace_bool]; dsimp [twoStageSimpleStableCPT]
        cases s <;> cases xor (pa ⟨Sum.inl 0, by simp [mem_inNeighborSet_iff]⟩ : Bool)
          (pa ⟨Sum.inl 1, by simp [mem_inNeighborSet_iff]⟩ : Bool) <;> simp <;> norm_num
  · rcases v with i | j; exacts [by fin_cases i <;> rfl, (hn ⟨j, rfl⟩).elim]
/-- Witness verification theorem for `twoStageSimpleStableDist`: jointly inhabits `IsProbDist`,
`IsSimpleStable`, `IsDiscreteAbsCont`, `IsDeterministicRegime`, non-staticness, and `G`-recursion
identification on `N = 2`. -/
theorem twoStageSimpleStableDist_witness :
    (∀ s, IsProbDist (twoStageSimpleStableDist s)) ∧
      IsSimpleStable twoStageSimpleStableDist ∧
      IsDiscreteAbsCont (twoStageSimpleStableDist true) (twoStageSimpleStableDist false) ∧
      IsDeterministicRegime (twoStageSimpleStableDist true) twoStageNonStaticStrategy ∧
      (∀ a₀, twoStageNonStaticStrategy ≠ DynamicStrategy.static a₀) ∧
      (∀ (k : Bool → ℝ) (l : Fin 3 → Bool),
        determGRecValue (twoStageSimpleStableDist false) twoStageNonStaticStrategy k 0 l =
          expectedConsequence (twoStageSimpleStableDist true) k) := by
  let D := influenceDiagram (completeSeqDigraph 2) {v : SeqVar 2 | ∃ j, v = Sum.inr j}
  have hD := isAcyclic_influenceDiagram (isAcyclic_completeSeqDigraph 2)
    {v : SeqVar 2 | ∃ j, v = Sum.inr j}
  have hK := isRegimeCPTFamily_twoStageSimpleStableCPT
  have hp : ∀ s, IsProbDist (twoStageSimpleStableDist s) := fun s ↦ isProbDist_idRegimeDist hD hK s
  have hstab : IsSimpleStable twoStageSimpleStableDist :=
    isSimpleStable_idRegimeDist_completeSeqDigraph (N := 2)
      (L := fun _ ↦ Bool) (A := fun _ ↦ Bool) hK
  have habs : IsDiscreteAbsCont (twoStageSimpleStableDist true) (twoStageSimpleStableDist false) :=
    isDiscreteAbsCont_idRegimeDist_of_hasParentChildPositivity hD hK
      (fun v hv ↦ (influenceDiagram_adj_none_some _ _ _).mp hv)
      (fun v hv pa a _ ↦ by
        rcases hv with ⟨j, rfl⟩; fin_cases j <;>
          { dsimp [twoStageSimpleStableCPT]; split_ifs <;> norm_num })
  have hdet : IsDeterministicRegime (twoStageSimpleStableDist true) twoStageNonStaticStrategy := by
    intro j x hbef
    have hm_aft : cylinderMarginal (twoStageSimpleStableDist true) (histAfterAct 2 (j.1 + 1)) x =
        cylinderMarginal (twoStageSimpleStableDist true) (histBeforeAct 2 j.1) x *
          twoStageNonStaticStrategy.actionKernel j x := by
      have hanc_bef : (domainDigraph D).IsAncestral (histBeforeAct 2 j.1) := fun u v huv hv ↦ by
        have hlt : seqVarRank u < seqVarRank v := (domainDigraph_adj D u v).mp huv
        cases u <;> cases v <;> simp only [seqVarRank_inl, seqVarRank_inr,
          inl_mem_histBeforeAct_iff, inr_mem_histBeforeAct_iff] at hlt hv ⊢ <;> omega
      have hanc_aft :
          (domainDigraph D).IsAncestral (histAfterAct 2 (j.1 + 1)) := fun u v huv hv ↦ by
        have hlt : seqVarRank u < seqVarRank v := (domainDigraph_adj D u v).mp huv
        cases u <;> cases v <;> simp only [seqVarRank_inl, seqVarRank_inr,
          inl_mem_histAfterAct_iff, inr_mem_histAfterAct_iff] at hlt hv ⊢ <;> omega
      classical
      rw [twoStageSimpleStableDist, idRegimeDist_def,
        cylinderMarginal_bayesianJointDist_of_isAncestral (isAcyclic_domainDigraph hD) (hK.1 true)
          hanc_aft x,
        cylinderMarginal_bayesianJointDist_of_isAncestral (isAcyclic_domainDigraph hD) (hK.1 true)
          hanc_bef x]
      let eIns : (histAfterAct 2 (j.1 + 1)) ≃ Option (histBeforeAct 2 j.1) :=
        { toFun := fun v ↦ if h : v.1 = Sum.inr j then none else some ⟨v.1, by
            have hv_mem := v.2
            have hv_ins : v.1 ∈ insert (Sum.inr j) (histBeforeAct 2 j.1) := by
              rwa [insert_inr_histBeforeAct]
            exact (Set.mem_insert_iff.mp hv_ins).resolve_left h⟩
          invFun := fun
            | none => ⟨Sum.inr j, inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1)⟩
            | some v => ⟨v.1, histBeforeAct_subset_histAfterAct_succ 2 j.1 v.2⟩
          left_inv := fun ⟨v, hv⟩ ↦ by by_cases h : v = Sum.inr j <;> simp [h]
          right_inv := fun
            | none => by simp
            | some ⟨v, hv⟩ => by
                have hne : v ≠ Sum.inr j := fun h ↦ by subst h; exact inr_notMem_histBeforeAct j hv
                simp [hne] }
      let fOpt : Option (histBeforeAct 2 j.1) → ℝ
        | none => twoStageSimpleStableCPT true (Sum.inr j) (fun z ↦ x z.1) (x (Sum.inr j))
        | some u => twoStageSimpleStableCPT true u.1 (fun z ↦ x z.1) (x u.1)
      have hprod_eq : ∀ v : histAfterAct 2 (j.1 + 1),
          twoStageSimpleStableCPT true v.1 (fun z ↦ x z.1) (x v.1) = fOpt (eIns v) :=
        fun ⟨v, hv⟩ ↦ by
          by_cases h : v = Sum.inr j
          · subst h; simp [eIns, fOpt]
          · simp [eIns, fOpt, h]
      rw [Fintype.prod_equiv eIns _ fOpt hprod_eq, Fintype.prod_option, mul_comm]
      congr 1
      rw [DynamicStrategy.actionKernel_apply]; fin_cases j
      · dsimp [fOpt, twoStageSimpleStableCPT, twoStageNonStaticStrategy]
        let a0 : Bool := x (Sum.inr 0); let l0 : Bool := x (Sum.inl 0)
        change (if a0 = l0 then 1 else 0) = (if l0 = a0 then (1 : ℝ) else 0)
        cases a0 <;> cases l0 <;> rfl
      · dsimp [fOpt, twoStageSimpleStableCPT, twoStageNonStaticStrategy]
        let a1 : Bool := x (Sum.inr 1)
        let l0 : Bool := x (Sum.inl 0); let l1 : Bool := x (Sum.inl 1)
        change (if a1 = (l0 ^^ l1) then 1 else 0) = (if (l0 ^^ l1) = a1 then (1 : ℝ) else 0)
        cases a1 <;> cases l0 <;> cases l1 <;> rfl
    rw [actStepCondProb_apply, hm_aft, mul_div_cancel_left₀ _ hbef.ne']
  exact ⟨hp, hstab, habs, hdet, twoStageNonStaticStrategy_ne_static, fun k l ↦
    determGRecValue_zero_eq_of_isSimpleStable hstab (hp true) (hp false) habs hdet k l⟩
end GraphicalSimpleStability

end Papers.arxiv_1010_3425
