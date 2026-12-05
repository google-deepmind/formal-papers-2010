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

public import Papers.arxiv_1010_3425.ManipulatedDiagram
public import Papers.arxiv_1010_3425.RegimeCalculus

/-!
# Influence-Diagram Semantics and Moralization Criterion Across Regimes

Formalization of Section 7.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), establishing the
ancestral moralization criterion for regime-indexed Bayesian-network conditional probability table
families on influence diagrams under standard Lean axioms.

## Main declarations

- **Regime CPT families and influence-diagram semantics**:
  `IsRegimeCPTFamily`, `idRegimeDist`, `isProbDist_idRegimeDist`.
- **Moralization criterion and finite witnesses**:
  `dawidCondIndep_idRegimeDist_of_isMoralSeparated`,
  `dawidCondIndep_idRegimeDist_of_isFounderNone`,
  `crossRegimeIndep_idRegimeDist_of_isMoralSeparated`,
  `allRegimesCondIndep_idRegimeDist_of_isMoralSeparated`,
  `jointRegimeCondIndep_idRegimeDist_of_isMoralSeparated`,
  `exists_fin_two_idRegimeDist_witnesses`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:ID}`, `\label{eq:moralcrit}`: `IsRegimeCPTFamily`,
  `idRegimeDist`, `isProbDist_idRegimeDist`, `dawidCondIndep_idRegimeDist_of_isMoralSeparated`,
  `crossRegimeIndep_idRegimeDist_of_isMoralSeparated`,
  `allRegimesCondIndep_idRegimeDist_of_isMoralSeparated`,
  `jointRegimeCondIndep_idRegimeDist_of_isMoralSeparated`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory Relation
open scoped BigOperators

/-! ### 4. Influence-Diagram Moralization Semantics and Finite Witnesses -/
section InfluenceDiagramSemantics
universe u
variable {V : Type*} {α : V → Type u} {S : Type*}
/-- A regime-indexed CPT family `K` on `(domainDigraph D)` is valid for an influence diagram
`D : Digraph (Option V)` if each `K s` is a CPT family on `(domainDigraph D)` and `K s v` is
invariant across regimes whenever `¬ D.Adj none (some v)`. -/
def IsRegimeCPTFamily [∀ v, Fintype (α v)] (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ) : Prop :=
  (∀ s, IsCondProbTableFamily (domainDigraph D) (K s)) ∧
    ∀ v : V, ¬ D.Adj none (some v) → ∀ s₀ s₁ : S, K s₀ v = K s₁ v
/-- Definitional unfolding of `IsRegimeCPTFamily`. -/
lemma isRegimeCPTFamily_def [∀ v, Fintype (α v)] (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ) :
    IsRegimeCPTFamily D K = ((∀ s, IsCondProbTableFamily (domainDigraph D) (K s)) ∧
      ∀ v : V, ¬ D.Adj none (some v) → ∀ s₀ s₁ : S, K s₀ v = K s₁ v) := rfl
/-- Characterization of `IsRegimeCPTFamily D K` by row-wise normalization and regime invariance
outside direct children of `none`. -/
@[simp, grind =] lemma isRegimeCPTFamily_iff [∀ v, Fintype (α v)] {D : Digraph (Option V)}
    {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ} :
    IsRegimeCPTFamily D K ↔ (∀ s, IsCondProbTableFamily (domainDigraph D) (K s)) ∧
      ∀ v : V, ¬ D.Adj none (some v) → ∀ s₀ s₁ : S, K s₀ v = K s₁ v := Iff.rfl
/-- Regime-indexed joint domain distribution induced by an influence diagram `D` and CPT family
`K`, defined under regime `s` as `bayesianJointDist (domainDigraph D) (K s)`. -/
def idRegimeDist [Fintype V] (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ)
    (s : S) : (∀ v, α v) → ℝ := bayesianJointDist (domainDigraph D) (K s)
/-- Definitional unfolding of `idRegimeDist`. -/
lemma idRegimeDist_def [Fintype V] (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ) (s : S) :
    idRegimeDist D K s = bayesianJointDist (domainDigraph D) (K s) := rfl
/-- Pointwise evaluation of `idRegimeDist D K s` at a domain configuration `x`. -/
@[simp, grind =] lemma idRegimeDist_apply [Fintype V] (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ)
    (s : S) (x : ∀ v, α v) : idRegimeDist D K s x = ∏ v : V, K s v (fun w ↦ x w.1) (x v) := rfl
private noncomputable def twoRegimeCPT (D : Digraph (Option V))
    (K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ) (s₀ s₁ : S) :
    ∀ u : Option V, (∀ z : D.inNeighborSet u, regimeOptionSpace α z.1) → regimeOptionSpace α u → ℝ
  | none, _, _ => 1 / 2
  | some v, pa, a => by
      classical
      let paDom : ∀ w : (domainDigraph D).inNeighborSet v, α w.1 :=
        fun w ↦ pa ⟨some w.1,
          Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp w.2)⟩
      exact if hn : D.Adj none (some v) then
        K (if (pa ⟨none, Digraph.mem_inNeighborSet_iff.mpr hn⟩).down then s₁ else s₀) v paDom a
      else K s₀ v paDom a

private lemma isCondProbTableFamily_twoRegimeCPT [∀ v, Fintype (α v)] {D : Digraph (Option V)}
    {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsRegimeCPTFamily D K) (s₀ s₁ : S) :
    IsCondProbTableFamily (α := regimeOptionSpace α) D (twoRegimeCPT D K s₀ s₁) := by
  intro u pa; cases u with
  | none =>
    change @IsProbDist (ULift.{u} Bool) _ (fun _ ↦ (1 / 2 : ℝ))
    rw [isProbDist_iff]; refine ⟨fun _ ↦ by norm_num, ?_⟩
    exact (Equiv.ulift.sum_comp (fun _ : Bool ↦ (1 / 2 : ℝ))).trans
      (by rw [Fintype.sum_bool]; norm_num)
  | some v =>
    classical
    let paDom : ∀ w : (domainDigraph D).inNeighborSet v, α w.1 := fun w ↦ pa ⟨some w.1,
      Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp w.2)⟩
    change @IsProbDist (α v) _ (fun a ↦ if hn : D.Adj none (some v) then
      K (if (pa ⟨none, Digraph.mem_inNeighborSet_iff.mpr hn⟩).down then s₁ else s₀)
        v paDom a else K s₀ v paDom a)
    by_cases hn : D.Adj none (some v) <;> simp only [hn, ↓reduceDIte] <;> exact hK.1 _ v paDom
private lemma twoRegimeDist_idRegimeDist_eq_bayesianJointDist [Fintype V] [∀ v, Fintype (α v)]
    {D : Digraph (Option V)}
    {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsRegimeCPTFamily D K) (s₀ s₁ : S) :
    twoRegimeDist (idRegimeDist D K) s₀ s₁ =
      bayesianJointDist (α := regimeOptionSpace α) D (twoRegimeCPT D K s₀ s₁) := by
  classical
  funext w
  have hlhs : twoRegimeDist (idRegimeDist D K) s₀ s₁ w = (1 / 2 : ℝ) * ∏ v : V,
      K (if (w none).down then s₁ else s₀) v (fun z ↦ w (some z.1)) (w (some v)) := rfl
  have hrhs : bayesianJointDist (α := regimeOptionSpace α) D (twoRegimeCPT D K s₀ s₁) w =
      twoRegimeCPT D K s₀ s₁ none (fun z ↦ w z.1) (w none) *
        ∏ v : V, twoRegimeCPT D K s₀ s₁ (some v) (fun z ↦ w z.1) (w (some v)) := by
    rw [bayesianJointDist_apply, Fintype.prod_option]
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_; dsimp only [twoRegimeCPT]
  by_cases hn : D.Adj none (some v)
  · rw [dite_eq_left hn]
  · rw [dite_eq_right hn]; exact congrFun (congrFun (hK.2 v hn (if (w none).down then s₁ else s₀)
      s₀) (fun z ↦ w (some z.1))) (w (some v))
private lemma dSeparated_of_isMoralSeparated {W : Type*} {D : Digraph W} (hD : D.IsAcyclic)
    {X Y Z : Set W} (hsep : D.IsMoralSeparated X Y Z) : D.DSeparated X Y Z := by
  rw [hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  have hanc : D.ancestralClosure (X ∪ Y ∪ Z) = D.ancestorSet (X ∪ Y ∪ Z) := by ext; simp
  rw [hanc]
  exact fun a ha b hb p ↦ Digraph.isMoralSeparated_iff.mp hsep ha hb a.2 b.2 p

section IDMoralization
variable [Fintype V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {D : Digraph (Option V)}
  {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ}
/-- When `D` is acyclic and `K` satisfies `IsRegimeCPTFamily D K` over nonempty coordinate spaces,
`idRegimeDist D K s` is a valid probability distribution for each regime `s : S`. -/
theorem isProbDist_idRegimeDist [Fintype (∀ v, α v)] (hD : D.IsAcyclic)
    (hK : IsRegimeCPTFamily D K) (s : S) : IsProbDist (idRegimeDist D K s) :=
  isProbDist_bayesianJointDist (isAcyclic_domainDigraph hD) (hK.1 s)
/-- **Influence-diagram moralization criterion**: for any finite acyclic influence diagram
`D : Digraph (Option V)` and regime CPT family `K` satisfying `IsRegimeCPTFamily D K` on nonempty
finite coordinate spaces, ancestral moral separation `D.IsMoralSeparated X Y Z` implies Dawid's
regime conditional independence `dawidCondIndep`. -/
theorem dawidCondIndep_idRegimeDist_of_isMoralSeparated [Fintype (∀ v, α v)]
    {X Y Z : Set (Option V)} (hD : D.IsAcyclic) (hK : IsRegimeCPTFamily D K)
    (hsep : D.IsMoralSeparated X Y Z) :
    dawidCondIndep (fun s ↦ isProbDist_idRegimeDist hD hK s) X Y Z := by
  intro s₀ s₁; set hp := fun s ↦ isProbDist_idRegimeDist hD hK s
  have hfac : HasBayesianFactorization (α := regimeOptionSpace α) D
      (twoRegimeDist (idRegimeDist D K) s₀ s₁) :=
    ⟨twoRegimeCPT D K s₀ s₁, isCondProbTableFamily_twoRegimeCPT hK s₀ s₁,
      twoRegimeDist_idRegimeDist_eq_bayesianJointDist hK s₀ s₁⟩
  exact (isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated
    (isProbDist_twoRegimeDist hp s₀ s₁) D).mp
    (hfac.isDirectedGlobalMarkov (isProbDist_twoRegimeDist hp s₀ s₁) hD)
    (dSeparated_of_isMoralSeparated hD hsep)
/-- **Influence-diagram moralization criterion (founder-node form)**: when `(domainDigraph D)` is
acyclic and `none` is a founder vertex (`IsFounderNone D`), ancestral moral separation in `D`
implies `dawidCondIndep` for `idRegimeDist D K`. -/
theorem dawidCondIndep_idRegimeDist_of_isFounderNone [Fintype (∀ v, α v)]
    {X Y Z : Set (Option V)} (hdom : (domainDigraph D).IsAcyclic) (hF : IsFounderNone D)
    (hK : IsRegimeCPTFamily D K) (hsep : D.IsMoralSeparated X Y Z) :
    dawidCondIndep
      (fun s ↦ isProbDist_idRegimeDist (hF.isAcyclic_of_domainDigraph hdom) hK s) X Y Z :=
  dawidCondIndep_idRegimeDist_of_isMoralSeparated (hF.isAcyclic_of_domainDigraph hdom) hK hsep
/-- Cross-regime independence corollary of the influence-diagram moralization criterion:
`D.IsMoralSeparated (Option.some '' A) {none} (Option.some '' C)` implies
`CrossRegimeIndep (idRegimeDist D K) A C`. -/
theorem crossRegimeIndep_idRegimeDist_of_isMoralSeparated {A C : Set V}
    (hD : D.IsAcyclic) (hK : IsRegimeCPTFamily D K)
    (hsep : D.IsMoralSeparated (Option.some '' A) {none} (Option.some '' C)) :
    CrossRegimeIndep (idRegimeDist D K) A C := by
  classical
  exact (crossRegimeIndep_iff_dawidCondIndep (fun s ↦ isProbDist_idRegimeDist hD hK s)).mpr
    (dawidCondIndep_idRegimeDist_of_isMoralSeparated hD hK hsep)
/-- Uniform within-regime conditional independence corollary of the influence-diagram moralization
criterion. -/
theorem allRegimesCondIndep_idRegimeDist_of_isMoralSeparated [Fintype (∀ v, α v)] {A B C : Set V}
    (hD : D.IsAcyclic) (hK : IsRegimeCPTFamily D K)
    (hsep : D.IsMoralSeparated (Option.some '' A) (Option.some '' B)
      ({none} ∪ Option.some '' C)) :
    AllRegimesCondIndep (fun s ↦ isProbDist_idRegimeDist hD hK s) A B C :=
  (allRegimesCondIndep_iff_dawidCondIndep (fun s ↦ isProbDist_idRegimeDist hD hK s)).mpr
    (dawidCondIndep_idRegimeDist_of_isMoralSeparated hD hK hsep)
/-- Joint variable-and-regime conditional independence corollary of the influence-diagram
moralization criterion. -/
theorem jointRegimeCondIndep_idRegimeDist_of_isMoralSeparated {A B C : Set V}
    (hD : D.IsAcyclic) (hK : IsRegimeCPTFamily D K)
    (hsep : D.IsMoralSeparated (Option.some '' A) ({none} ∪ Option.some '' B)
      (Option.some '' C)) :
    JointRegimeCondIndep (idRegimeDist D K) A B C := by
  classical
  obtain ⟨hC, hA⟩ := (dawidCondIndep_joint_iff_cross_and_allRegimes
    (fun s ↦ isProbDist_idRegimeDist hD hK s)).mp
    (dawidCondIndep_idRegimeDist_of_isMoralSeparated hD hK hsep)
  exact hC.joint_of_allRegimesCondIndep hA.symm
end IDMoralization
end InfluenceDiagramSemantics

section FiniteWitnesses
/-- Canonical two-node influence diagram `none → some 0 → some 1` on `Option (Fin 2)`. -/
def twoStageActionID : Digraph (Option (Fin 2)) where
  Adj u v := (u = none ∧ v = some 0) ∨ (u = some 0 ∧ v = some 1)
/-- Definitional unfolding of `twoStageActionID`. -/
lemma twoStageActionID_def :
    twoStageActionID = ⟨fun u v ↦ (u = none ∧ v = some 0) ∨ (u = some 0 ∧ v = some 1)⟩ := rfl
/-- Adjacency characterization of `twoStageActionID`. -/
@[simp, grind =] lemma twoStageActionID_adj (u v : Option (Fin 2)) :
    twoStageActionID.Adj u v ↔ (u = none ∧ v = some 0) ∨ (u = some 0 ∧ v = some 1) := Iff.rfl
/-- Concrete regime CPT family on `twoStageActionID` over binary regimes `S = Bool` and binary
domain coordinates `α _ = Bool`. -/
noncomputable def twoStageActionCPT (s : Bool) :
    ∀ v : Fin 2, (∀ _ : (domainDigraph twoStageActionID).inNeighborSet v, Bool) → Bool → ℝ
  | 0, _, a => if a then (if s then 3 / 4 else 1 / 4) else (if s then 1 / 4 else 3 / 4)
  | 1, pa, y =>
      if y = pa ⟨0, Digraph.mem_inNeighborSet_iff.mpr (.inr ⟨rfl, rfl⟩)⟩ then 3 / 4 else 1 / 4
/-- `twoStageActionID` is acyclic and has `none` as a founder node. -/
theorem isAcyclic_and_isFounderNone_twoStageActionID :
    twoStageActionID.IsAcyclic ∧ IsFounderNone twoStageActionID := by
  have hF : IsFounderNone twoStageActionID := by
    rw [isFounderNone_iff]; rintro w (⟨-, h⟩ | ⟨-, h⟩) <;> cases h
  have hdom : (domainDigraph twoStageActionID).IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ by
      rcases h with ⟨h0, -⟩ | ⟨hu, hv⟩
      · cases h0
      · cases Option.some.inj hu; cases Option.some.inj hv; decide⟩
  exact ⟨hF.isAcyclic_of_domainDigraph hdom, hF⟩
/-- `twoStageActionCPT` is a valid `IsRegimeCPTFamily` on `twoStageActionID`. -/
theorem isRegimeCPTFamily_twoStageActionCPT :
    IsRegimeCPTFamily (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT := by
  refine ⟨fun s v pa ↦ ?_, fun v hn _ _ ↦ ?_⟩
  · rw [isProbDist_iff]; fin_cases v
    · dsimp only [twoStageActionCPT]
      refine ⟨fun a ↦ by cases a <;> cases s <;> norm_num, ?_⟩
      rw [Fintype.sum_bool]; cases s <;> norm_num
    · dsimp only [twoStageActionCPT]; refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
      rw [Fintype.sum_bool]
      cases pa ⟨0, Digraph.mem_inNeighborSet_iff.mpr (.inr ⟨rfl, rfl⟩)⟩ <;> simp <;> norm_num
  · fin_cases v; exacts [(hn (.inl ⟨rfl, rfl⟩)).elim, rfl]
/-- Nontrivial positive and negative witnesses on `Fin 2` and `Bool` for `IsFounderNone`,
`Digraph.IsMoralSeparated`, `CrossRegimeIndep`, and `IsDiscreteAbsCont` on `idRegimeDist`. -/
theorem exists_fin_two_idRegimeDist_witnesses :
    twoStageActionID ≠ ⊥ ∧ twoStageActionID.IsAcyclic ∧ IsFounderNone twoStageActionID ∧
      (∃ D' : Digraph (Option (Fin 2)), D'.IsAcyclic ∧ ¬ IsFounderNone D') ∧
      twoStageActionID.IsMoralSeparated
        (Option.some '' ({1} : Set (Fin 2))) {none} (Option.some '' ({0} : Set (Fin 2))) ∧
      CrossRegimeIndep (idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT)
        {1} {0} ∧
      ¬ CrossRegimeIndep (idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT)
        {1} ∅ ∧
      IsDiscreteAbsCont
        (idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT true)
        (idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT false) ∧
      ∃ pe po : (Fin 2 → Bool) → ℝ,
        IsProbDist pe ∧ IsProbDist po ∧ ¬ IsDiscreteAbsCont pe po := by
  obtain ⟨hD, hF⟩ := isAcyclic_and_isFounderNone_twoStageActionID
  have hK := isRegimeCPTFamily_twoStageActionCPT
  let pID := idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT
  have hne_bot : twoStageActionID ≠ ⊥ := fun h ↦ by
    have hadj : twoStageActionID.Adj none (some 0) := .inl ⟨rfl, rfl⟩; rw [h] at hadj; exact hadj
  have hnotF : ∃ D' : Digraph (Option (Fin 2)), D'.IsAcyclic ∧ ¬ IsFounderNone D' := by
    refine ⟨⟨fun u v ↦ u = some 0 ∧ v = none⟩, fun w hw ↦ ?_, fun h ↦ h (some 0) ⟨rfl, rfl⟩⟩
    rcases TransGen.head'_iff.mp hw with ⟨y, ⟨rfl, rfl⟩, hyn⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hyn with h | h; · cases h
    rcases TransGen.head'_iff.mp h with ⟨_, ⟨h0, -⟩, -⟩; cases h0
  have hsep : twoStageActionID.IsMoralSeparated
      (Option.some '' ({1} : Set (Fin 2))) {none} (Option.some '' ({0} : Set (Fin 2))) := by
    rw [← Digraph.isDSeparated_iff_isMoralSeparated]
    rintro ⟨x, hx, y, hy, w, hw⟩; obtain ⟨v, hv1, rfl⟩ := hx
    rw [Set.mem_singleton_iff] at hv1 hy; subst hv1 hy; revert hw; cases w with
    | consFwd h₁ _ => rcases h₁ with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | consBwd h₁ rest =>
      intro hw; have hrest : rest.IsActive (Option.some '' ({0} : Set (Fin 2))) := hw.2
      rcases h₁ with ⟨-, h⟩ | ⟨hm, -⟩
      exacts [(by cases h), hrest.start_notMem (hm ▸ ⟨0, rfl, rfl⟩)]
  have hcross_neg : ¬ CrossRegimeIndep pID {1} ∅ := by
    have hp := fun s ↦ isProbDist_idRegimeDist hD hK s
    rw [crossRegimeIndep_iff_mul_eq hp]; push Not; refine ⟨false, true, fun _ ↦ true, ?_⟩
    have hsum2 : ∀ f : (Fin 2 → Bool) → ℝ, (∑ y : Fin 2 → Bool, f y) =
        ∑ a : Bool, ∑ b : Bool, f (fun i ↦ if i = 0 then a else b) := fun f ↦
      ((Equiv.mk (fun q i ↦ if i = 0 then q.1 else q.2) (fun x ↦ (x 0, x 1))
        (fun ⟨_, _⟩ ↦ by simp) (fun x ↦ funext fun i ↦ by fin_cases i <;> simp)).sum_comp f).symm
        |>.trans (Fintype.sum_prod_type _)
    rw [Set.union_empty, cylinderMarginal_empty, cylinderMarginal_empty,
      (hp true).sum_eq_one, (hp false).sum_eq_one, mul_one, mul_one,
      cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, hsum2, hsum2]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fintype.sum_bool, Set.mem_singleton_iff, forall_eq, h10, ↓reduceIte,
      idRegimeDist_apply, Fin.prod_univ_two, twoStageActionCPT]; norm_num
  have hpos_false : ∀ x : Fin 2 → Bool, 0 < pID false x := fun x ↦ by
    change 0 < idRegimeDist (α := fun _ ↦ Bool) twoStageActionID twoStageActionCPT false x
    rw [idRegimeDist_apply, Fin.prod_univ_two]; dsimp only [twoStageActionCPT]
    by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true <;> simp [h0, h1]
  have habs_neg : ∃ pe po : (Fin 2 → Bool) → ℝ,
      IsProbDist pe ∧ IsProbDist po ∧ ¬ IsDiscreteAbsCont pe po := by
    have hpe := isProbDist_ite_eq (fun _ : Fin 2 ↦ true)
    have hpo := isProbDist_ite_eq (fun _ : Fin 2 ↦ false)
    refine ⟨_, _, hpe, hpo, fun habs ↦ ?_⟩
    have hpt := (isDiscreteAbsCont_iff_pointwise hpe hpo).mp habs (fun _ ↦ true) (by simp)
    have hne : (fun _ : Fin 2 ↦ true) ≠ (fun _ : Fin 2 ↦ false) := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    simp [hne] at hpt
  exact ⟨hne_bot, hD, hF, hnotF, hsep,
    crossRegimeIndep_idRegimeDist_of_isMoralSeparated hD hK hsep, hcross_neg,
    (isDiscreteAbsCont_iff_pointwise (isProbDist_idRegimeDist hD hK true)
      (isProbDist_idRegimeDist hD hK false)).mpr (fun x _ ↦ hpos_false x), habs_neg⟩
end FiniteWitnesses

end Papers.arxiv_1010_3425
