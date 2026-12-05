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

public import Papers.arxiv_1010_3425.AdmissibleSequence

/-!
# Section 9 Concrete Influence-Diagram Examples for Admissible Sequences

Formalization of the three Section 9 worked examples and counterexamples of `arXiv:1010.3425v1`
(`apd_vd_reformatted.tex`): Susan Murphy's example, the Section 9.1
non-minimal canonical sequence, and Example 9.2 on action-ordering asymmetry, proved under
standard Lean axioms.

## Main declarations

- **Influence-diagram lift**: `influenceDiagram`, `isAcyclic_influenceDiagram`.
- **Susan Murphy's example**: `murphyDomainDigraph`,
  `isAcyclic_murphyDomainDigraph`, `murphy_not_isAdmissibleCovSeq_obvious`,
  `murphy_isAdmissibleCovSeq_canonical_and_simpleStability`.
- **Non-minimal canonical sequence**: `nonMinimalDomainDigraph`,
  `isAcyclic_nonMinimalDomainDigraph`, `nonMinimal_canonical_and_smaller_isStagewiseMinimal`.
- **Action-ordering asymmetry**:
  `unorderedActionsDomainDigraph`, `isAcyclic_unorderedActionsDomainDigraph`,
  `unorderedActions_separated_and_ordering_asymmetry`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{fig:susan}`: `murphyDomainDigraph`, `murphy_not_isAdmissibleCovSeq_obvious`,
  `murphy_isAdmissibleCovSeq_canonical_and_simpleStability`.
- `\label{sec:min}`, `\label{fig:nonmin}`: `nonMinimalDomainDigraph`,
  `nonMinimal_canonical_and_smaller_isStagewiseMinimal`.
- `\label{sec:adma}`, `\label{fig:vdpic}`: `unorderedActionsDomainDigraph`,
  `unorderedActions_separated_and_ordering_asymmetry`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function Relation

section ConcreteExamples

/-- Full extended-stability influence diagram on `Option V` with founder regime node `none`
pointing into `actSet` and domain arcs given by `D₀`. -/
def influenceDiagram {V : Type*} (D₀ : Digraph V) (actSet : Set V) : Digraph (Option V) where
  Adj | _, none => False | none, some v => v ∈ actSet | some u, some v => D₀.Adj u v

/-- Definitional equation for `influenceDiagram`. -/
lemma influenceDiagram_def {V : Type*} (D₀ : Digraph V) (actSet : Set V) :
    influenceDiagram D₀ actSet =
      ⟨fun | _, none => False | none, some v => v ∈ actSet | some u, some v => D₀.Adj u v⟩ := rfl

@[simp] theorem not_influenceDiagram_adj_none {V : Type*} (D₀ : Digraph V) (actSet : Set V)
    (w : Option V) : ¬ (influenceDiagram D₀ actSet).Adj w none := id

@[simp, grind =] theorem influenceDiagram_adj_none_some {V : Type*} (D₀ : Digraph V)
    (actSet : Set V) (v : V) : (influenceDiagram D₀ actSet).Adj none (some v) ↔ v ∈ actSet := .rfl

@[simp, grind =] theorem influenceDiagram_adj_some_some {V : Type*} (D₀ : Digraph V)
    (actSet : Set V) (u v : V) :
    (influenceDiagram D₀ actSet).Adj (some u) (some v) ↔ D₀.Adj u v := .rfl

/-- If `D₀` is acyclic, then `influenceDiagram D₀ actSet` is acyclic. -/
theorem isAcyclic_influenceDiagram {V : Type*} {D₀ : Digraph V} (hD₀ : D₀.IsAcyclic)
    (actSet : Set V) : (influenceDiagram D₀ actSet).IsAcyclic := by
  have hreach : ∀ {a : V} {b : Option V},
      ReflTransGen (influenceDiagram D₀ actSet).Adj (some a) b →
      ∃ c : V, b = some c ∧ ReflTransGen D₀.Adj a c := by
    intro a b hab; induction hab with
    | refl => exact ⟨a, rfl, .refl⟩
    | @tail _ d _ hcd ih =>
      obtain ⟨m, rfl, ham⟩ := ih
      cases d with
      | none => exact (not_influenceDiagram_adj_none D₀ actSet (some m) hcd).elim
      | some c => exact ⟨c, rfl, ham.tail hcd⟩
  rw [isAcyclic_iff]
  rintro (_ | u) hcyc
  · obtain ⟨w, hadj, hrest⟩ := TransGen.head'_iff.mp hcyc
    cases w with
    | none => exact not_influenceDiagram_adj_none D₀ actSet none hadj
    | some v =>
      obtain ⟨_, hnone_eq, _⟩ := hreach hrest
      exact Option.some_ne_none _ hnone_eq.symm
  · obtain ⟨w, hadj, hrest⟩ := TransGen.head'_iff.mp hcyc
    cases w with
    | none => exact not_influenceDiagram_adj_none D₀ actSet (some u) hadj
    | some v =>
      obtain ⟨u', heq, hvu'⟩ := hreach hrest
      cases Option.some.inj heq
      exact hD₀.not_transGen_self u (TransGen.head' hadj hvu')

private lemma fin2_or (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private lemma biUnion_le_zero_fin2 {V : Type*} (L : Fin 2 → Set V) :
    (⋃ (m : Fin 2) (_ : m ≤ 0), L m) = L 0 := by
  ext v; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨m, hm, h⟩ ↦ Fin.le_zero_iff.mp hm ▸ h, fun h ↦ ⟨0, le_rfl, h⟩⟩

private lemma biUnion_le_one_fin2 {V : Type*} (L : Fin 2 → Set V) :
    (⋃ (m : Fin 2) (_ : m ≤ 1), L m) = L 0 ∪ L 1 := by
  ext v; simp only [Set.mem_iUnion, Set.mem_union]
  exact ⟨fun ⟨m, _, h⟩ ↦ (fin2_or m).elim (fun hm ↦ .inl (hm ▸ h)) (fun hm ↦ .inr (hm ▸ h)),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by decide, h0⟩) (fun h1 ↦ ⟨1, le_rfl, h1⟩)⟩

private lemma biUnion_lt_one_fin2 {V : Type*} (L : Fin 2 → Set V) :
    (⋃ (m : Fin 2) (_ : m < 1), L m) = L 0 := by
  ext v; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ((fin2_or m).resolve_right (by rintro rfl; exact lt_irrefl 1 hm)) ▸ h,
    fun h ↦ ⟨0, by decide, h⟩⟩

private lemma actPrefix_zero_fin2 {V : Type*} (act : Fin 2 → V) :
    {v | ∃ j : Fin 2, j ≤ 0 ∧ act j = v} = {act 0} := by
  ext v; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ (Fin.le_zero_iff.mp hj ▸ h).symm, fun h ↦ ⟨0, le_rfl, h.symm⟩⟩

private lemma actPrefix_one_fin2 {V : Type*} (act : Fin 2 → V) :
    {v | ∃ j : Fin 2, j ≤ 1 ∧ act j = v} = {act 0, act 1} := by
  ext v; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, _, h⟩ ↦ (fin2_or j).elim (fun hj ↦ .inl (hj ▸ h).symm)
      (fun hj ↦ .inr (hj ▸ h).symm),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by decide, h0.symm⟩) (fun h1 ↦ ⟨1, le_rfl, h1.symm⟩)⟩

private lemma manipulatedID_le_influenceDiagram_singleton {V : Type*} {N : ℕ} {D₀ : Digraph V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V}
    (hpaO : ∀ j, paO j ⊆ D₀.inNeighborSet (actNode j))
    (hpaE : ∀ j, paE j ⊆ D₀.inNeighborSet (actNode j)) (k : Fin N) :
    manipulatedID D₀ actNode paO paE (k.1 + 1) ≤ influenceDiagram D₀ {actNode k} := by
  rintro (_ | u) (_ | v) hadj
  · exact hadj
  · obtain ⟨j, rfl, hj⟩ := hadj
    exact Set.mem_singleton_iff.mpr (congrArg actNode (Fin.ext (Nat.succ.inj hj)))
  · exact hadj
  · exact domainDigraph_manipulatedID_le hpaO hpaE (k.1 + 1) hadj

private lemma getVert_of_mem_support {W : Type*} {G : SimpleGraph W} :
    ∀ {a b : W} (w : G.Walk a b) {v : W}, v ∈ w.support → ∃ j ≤ w.length, w.getVert j = v
  | _, _, .nil, _, hv => ⟨0, le_rfl, (List.mem_singleton.mp hv).symm⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ _ rest, _, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := getVert_of_mem_support rest hv'
      exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩

private lemma exists_last_walk_vert {W : Type*} {G : SimpleGraph W}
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
  obtain ⟨r, hr, rfl⟩ := getVert_of_mem_support (w.drop (i + 1)) hv
  rw [SimpleGraph.Walk.drop_length] at hr; rw [SimpleGraph.Walk.drop_getVert] at hPv
  exact Nat.find_min hex (m := w.length - (i + 1 + r)) (by omega)
    ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self (by omega : i + 1 + r ≤ w.length)]⟩

private lemma isMoralSeparated_of_cut_sup {W : Type*} {D D_sup : Digraph W} (hD : D ≤ D_sup)
    {Y X Z U_sup S : Set W} (hU : D.ancestorSet (Y ∪ X ∪ Z) ⊆ U_sup)
    (hXS : X ⊆ S) (hYS : ∀ y ∈ Y, y ∉ S)
    (hcut : ∀ s ∈ S, s ∈ U_sup → s ∉ Z → ∀ t ∈ U_sup,
      (D_sup.Adj s t ∨ D_sup.Adj t s ∨ ∃ c ∈ U_sup, D_sup.Adj s c ∧ D_sup.Adj t c) →
        t ∈ S ∪ Z) : D.IsMoralSeparated Y X Z := by
  classical
  rw [isMoralSeparated_iff]; intro y hy x hx hyA hxA p
  let U := D.ancestorSet (Y ∪ X ∪ Z)
  let q : (D.induce U).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩ := p.reverse
  obtain ⟨i, hilt, hiS, htail_notS⟩ :=
    exists_last_walk_vert q (fun w : U ↦ w.1 ∈ S) (hXS hx) (hYS y hy)
  have hi_supp : q.getVert i ∈ p.support := by
    have h := q.getVert_mem_support i; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
  by_cases hiZ : (q.getVert i).1 ∈ Z
  · exact ⟨q.getVert i, hi_supp, hiZ⟩
  · have hi1_notS : (q.getVert (i + 1)).1 ∉ S := by
      have hmem : (q.drop (i + 1)).getVert 0 ∈ (q.drop (i + 1)).support :=
        SimpleGraph.Walk.getVert_mem_support _ 0
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_zero] at hmem; exact htail_notS _ hmem
    have hadj := (moralGraph_adj _ _ _).mp (q.adj_getVert_succ hilt)
    have hlink : D_sup.Adj (q.getVert i).1 (q.getVert (i + 1)).1 ∨
        D_sup.Adj (q.getVert (i + 1)).1 (q.getVert i).1 ∨
        ∃ c ∈ U_sup, D_sup.Adj (q.getVert i).1 c ∧ D_sup.Adj (q.getVert (i + 1)).1 c := by
      rcases hadj.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
      · exact .inl (hD ((induce_adj (S := U)).mp h₁))
      · exact .inr (.inl (hD ((induce_adj (S := U)).mp h₂)))
      · exact .inr (.inr ⟨c.1, hU c.2, hD ((induce_adj (S := U)).mp hc₁),
          hD ((induce_adj (S := U)).mp hc₂)⟩)
    have htSZ := hcut _ hiS (hU (q.getVert i).2) hiZ _ (hU (q.getVert (i + 1)).2) hlink
    have hi1_supp : q.getVert (i + 1) ∈ p.support := by
      have h := q.getVert_mem_support (i + 1)
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
    exact ⟨q.getVert (i + 1), hi1_supp, htSZ.resolve_left hi1_notS⟩

private lemma sep_influenceDiagram_none_of_parents {V : Type*} {D₀ : Digraph V} {A Z₀ Y₀ : Set V}
    {De : Digraph (Option V)} (hle : De ≤ influenceDiagram D₀ A) (hAZ : A ⊆ Z₀)
    (hpa : ∀ a ∈ A, D₀.inNeighborSet a ⊆ Z₀) :
    De.IsMoralSeparated (Option.some '' Y₀) {none} (Option.some '' Z₀) := by
  refine isMoralSeparated_of_cut_sup hle (Set.subset_univ _) (S := {none}) Set.Subset.rfl
    (by rintro _ ⟨_, _, h⟩ hnone
        exact Option.some_ne_none _ (h.trans (Set.mem_singleton_iff.mp hnone))) ?_
  rintro _ rfl _ _ (_ | t) _ hlink
  · exact .inl rfl
  · refine .inr ⟨t, ?_, rfl⟩
    rcases hlink with h₁ | h₂ | ⟨_ | c, _, hc₁, hc₂⟩
    exacts [hAZ h₁, h₂.elim, hc₁.elim, hpa c hc₁ (mem_inNeighborSet_iff.mpr hc₂)]

private lemma sep_influenceDiagram_latent {V : Type*} {D₀ : Digraph V} {A Z₀ : Set V}
    {De : Digraph (Option V)} (hle : De ≤ influenceDiagram D₀ A) {u yNode : V}
    (huy : yNode ≠ u) (hAZ : A ⊆ Z₀) (hpaA : ∀ a ∈ A, D₀.inNeighborSet a ⊆ insert u Z₀)
    (hpau : D₀.inNeighborSet u ⊆ Z₀) (houtu : D₀.outNeighborSet u ⊆ Z₀)
    (hcop : ∀ c : V, D₀.Adj u c → D₀.inNeighborSet c ⊆ insert u Z₀) :
    De.IsMoralSeparated (Option.some '' {yNode}) {none} (Option.some '' Z₀) := by
  refine isMoralSeparated_of_cut_sup hle (Set.subset_univ _) (S := {none, some u})
    (fun _ h ↦ .inl h) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ (hnone | hsome)
    exacts [Option.some_ne_none y hnone, huy (Set.mem_singleton_iff.mp hy ▸ Option.some.inj hsome)]
  · rintro s (rfl | rfl) _ _ (_ | t) _ hlink
    · exact .inl (.inl rfl)
    · rcases hlink with h₁ | h₂ | ⟨_ | c, _, hc₁, hc₂⟩
      exacts [.inr ⟨t, hAZ h₁, rfl⟩, h₂.elim, hc₁.elim,
        (hpaA c hc₁ (mem_inNeighborSet_iff.mpr hc₂)).elim
          (fun h ↦ .inl (.inr (congrArg some h))) (fun h ↦ .inr ⟨t, h, rfl⟩)]
    · exact .inl (.inl rfl)
    · rcases hlink with h₁ | h₂ | ⟨_ | c, _, hc₁, hc₂⟩
      exacts [.inr ⟨t, houtu (mem_outNeighborSet_iff.mpr h₁), rfl⟩,
        .inr ⟨t, hpau (mem_inNeighborSet_iff.mpr h₂), rfl⟩, hc₁.elim,
        (hcop c hc₁ (mem_inNeighborSet_iff.mpr hc₂)).elim
          (fun h ↦ .inl (.inr (congrArg some h))) (fun h ↦ .inr ⟨t, h, rfl⟩)]

private lemma nonAct_adj_manipulatedID {V : Type*} {N : ℕ} {D₀ : Digraph V}
    {act : Fin N → V} {paO paE : Fin N → Set V} {i : ℕ} {u v : V}
    (hv : ∀ j : Fin N, act j ≠ v) (huv : D₀.Adj u v) :
    (manipulatedID D₀ act paO paE i).Adj (some u) (some v) :=
  .inl ⟨by rintro ⟨j, rfl⟩; exact hv j rfl, huv⟩

private lemma not_isMoralSeparated_four_step {V : Type*} {N : ℕ} {D₀ : Digraph V}
    {act : Fin N → V} {paO paE : Fin N → Set V} {k : Fin N} {y z u : V} {Z₀ : Set V}
    (hzy : (manipulatedID D₀ act paO paE (k.1 + 1)).Adj (some z) (some y))
    (huz : (manipulatedID D₀ act paO paE (k.1 + 1)).Adj (some u) (some z))
    (hua : D₀.Adj u (act k)) (hyZ : y ∉ Z₀) (hzZ : z ∉ Z₀) (huZ : u ∉ Z₀) (haZ : act k ∈ Z₀) :
    ¬ (manipulatedID D₀ act paO paE (k.1 + 1)).IsMoralSeparated
      (Option.some '' {y}) {none} (Option.some '' Z₀) := by
  rw [← isDSeparated_iff_isMoralSeparated]; intro hsep
  let Dk := manipulatedID D₀ act paO paE (k.1 + 1)
  have hua' : Dk.Adj (some u) (some (act k)) := .inr ⟨k, rfl, .inr (.inl ⟨rfl, hua⟩)⟩
  have hna : Dk.Adj none (some (act k)) := ⟨k, rfl, rfl⟩
  let w : SignedWalk Dk (some y) none :=
    .consBwd hzy (.consBwd huz (.consFwd hua' (.consBwd hna .nil)))
  refine hsep ⟨some y, ⟨y, rfl, rfl⟩, none, rfl, w, ?_⟩
  have hnot : ∀ x : V, x ∉ Z₀ → some x ∉ Option.some '' Z₀ := fun x hx ⟨t, ht, htx⟩ ↦
    hx (Option.some.inj htx ▸ ht)
  exact ⟨hnot y hyZ, hnot z hzZ, hnot u huZ, Dk.subset_ancestorSet _ ⟨act k, haZ, rfl⟩,
    by rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h⟩

private lemma not_isMoralSeparated_three_step {V : Type*} {N : ℕ} {D₀ : Digraph V}
    {act : Fin N → V} {paO paE : Fin N → Set V} {k : Fin N} {y x : V} {Z₀ : Set V}
    (hxy : (manipulatedID D₀ act paO paE (k.1 + 1)).Adj (some x) (some y))
    (hxa : D₀.Adj x (act k)) (hyZ : y ∉ Z₀) (hxZ : x ∉ Z₀) (haZ : act k ∈ Z₀) :
    ¬ (manipulatedID D₀ act paO paE (k.1 + 1)).IsMoralSeparated
      (Option.some '' {y}) {none} (Option.some '' Z₀) := by
  rw [← isDSeparated_iff_isMoralSeparated]; intro hsep
  let Dk := manipulatedID D₀ act paO paE (k.1 + 1)
  have hxa' : Dk.Adj (some x) (some (act k)) := .inr ⟨k, rfl, .inr (.inl ⟨rfl, hxa⟩)⟩
  have hna : Dk.Adj none (some (act k)) := ⟨k, rfl, rfl⟩
  let w : SignedWalk Dk (some y) none := .consBwd hxy (.consFwd hxa' (.consBwd hna .nil))
  refine hsep ⟨some y, ⟨y, rfl, rfl⟩, none, rfl, w, ?_⟩
  have hnot : ∀ v : V, v ∉ Z₀ → some v ∉ Option.some '' Z₀ := fun v hv ⟨t, ht, htv⟩ ↦
    hv (Option.some.inj htv ▸ ht)
  exact ⟨hnot y hyZ, hnot x hxZ, Dk.subset_ancestorSet _ ⟨act k, haZ, rfl⟩,
    by rintro ⟨_, _, h⟩; exact Option.some_ne_none _ h⟩

private lemma reflTransGen_le_of_adj_lt {W : Type*} [Preorder W] {D : Digraph W}
    (hlt : ∀ ⦃a b : W⦄, D.Adj a b → a < b) {u v : W} (huv : ReflTransGen D.Adj u v) : u ≤ v := by
  induction huv with | refl => exact le_rfl | tail _ hab ih => exact ih.trans (hlt hab).le

private lemma mem_nonDescendants_of_lt {W : Type*} [PartialOrder W] {D : Digraph W}
    (hlt : ∀ ⦃a b : W⦄, D.Adj a b → a < b) {u v : W} (hvu : v < u) : v ∈ D.nonDescendants u :=
  mem_nonDescendants_iff.mpr fun huv ↦ not_le_of_gt hvu (reflTransGen_le_of_adj_lt hlt huv)

/-- Six-vertex domain digraph on `Fin 6` (`0 = U`, `1 = X`, `2 = Z`, `3 = A₁`, `4 = A₂`, `5 = Y`)
with arcs `U → Z`, `U → A₁`, `X → A₁`, `X → Y`, `Z → A₂`, `Z → Y`, `A₁ → A₂`, `A₁ → Y`,
`A₂ → Y`. -/
def murphyDomainDigraph : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 3 ∨ v = 5)) ∨
    (u = 2 ∧ (v = 4 ∨ v = 5)) ∨ (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (u = 4 ∧ v = 5)

lemma murphyDomainDigraph_def : murphyDomainDigraph = ⟨fun u v : Fin 6 ↦ (u = 0 ∧ (v = 2 ∨ v = 3)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 5)) ∨ (u = 2 ∧ (v = 4 ∨ v = 5)) ∨
      (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (u = 4 ∧ v = 5)⟩ := rfl

@[simp, grind =] theorem murphyDomainDigraph_adj (u v : Fin 6) :
    murphyDomainDigraph.Adj u v ↔ (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 3 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 4 ∨ v = 5)) ∨ (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (u = 4 ∧ v = 5) := .rfl

private lemma murphyDomainDigraph_lt ⦃u v : Fin 6⦄ (h : murphyDomainDigraph.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `murphyDomainDigraph` is acyclic. -/
theorem isAcyclic_murphyDomainDigraph : murphyDomainDigraph.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, murphyDomainDigraph_lt⟩

/-- On `murphyDomainDigraph` with `obsSet = {1, 2, 5}` (`{X, Z, Y}`), the sequence `({1}, {2})`
(`L_1 = {X}, L_2 = {Z}`) is not admissible because stage `0` fails to block the latent-confounder
trail `some 5 ← some 2 ← some 0 → some 3 ← none`. -/
theorem murphy_not_isAdmissibleCovSeq_obvious :
    ¬ IsAdmissibleCovSeq murphyDomainDigraph ({1, 2, 5} : Set (Fin 6))
      (fun j : Fin 2 ↦ if j = 0 then 3 else 4)
      (fun j : Fin 2 ↦ if j = 0 then {0, 1} else {2, 3})
      (fun j : Fin 2 ↦ if j = 0 then {1} else {2, 3}) 5
      (fun j : Fin 2 ↦ if j = 0 then {1} else {2}) := by
  intro hadm; have hsep := hadm.2.2.2 0; rw [biUnion_le_zero_fin2, actPrefix_zero_fin2] at hsep
  have hnot5 : ∀ j : Fin 2, (if j = 0 then (3 : Fin 6) else 4) ≠ 5 :=
    fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hnot2 : ∀ j : Fin 2, (if j = 0 then (3 : Fin 6) else 4) ≠ 2 :=
    fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  exact not_isMoralSeparated_four_step (k := 0) (z := 2) (u := 0)
    (nonAct_adj_manipulatedID hnot5 (by simp)) (nonAct_adj_manipulatedID hnot2 (by simp))
    (by simp) (by simp) (by simp) (by simp) (by simp) hsep

/-- On `murphyDomainDigraph` with `obsSet = {1, 2, 5}` (`{X, Z, Y}`), `canonicalAdmissibleSeq`
equals `({1, 2}, ∅)` (`L_1^* = {X, Z}, L_2^* = ∅`), is admissible, and satisfies simple-stability
moral separation in the full influence diagram `influenceDiagram murphyDomainDigraph {3, 4}`. -/
theorem murphy_isAdmissibleCovSeq_canonical_and_simpleStability :
    let obs : Set (Fin 6) := {1, 2, 5}
    let act : Fin 2 → Fin 6 := fun j ↦ if j = 0 then 3 else 4
    let paO : Fin 2 → Set (Fin 6) := fun j ↦ if j = 0 then {0, 1} else {2, 3}
    let paE : Fin 2 → Set (Fin 6) := fun j ↦ if j = 0 then {1} else {2, 3}
    let Lstar := canonicalAdmissibleSeq murphyDomainDigraph obs act paO paE 5
    let Dfull := influenceDiagram murphyDomainDigraph {3, 4}
    Dfull.IsAcyclic ∧ Lstar 0 = {1, 2} ∧ Lstar 1 = ∅ ∧
      IsAdmissibleCovSeq murphyDomainDigraph obs act paO paE 5 Lstar ∧
      Dfull.IsMoralSeparated (Option.some '' {1, 2}) {none} ∅ ∧
      Dfull.IsMoralSeparated (Option.some '' (∅ : Set (Fin 6))) {none}
        (Option.some '' ({1, 2} ∪ {3})) ∧
      Dfull.IsMoralSeparated (Option.some '' {5}) {none}
        (Option.some '' ({1, 2} ∪ {3, 4})) := by
  intro obs act paO paE Lstar Dfull
  have hpaO : ∀ j, paO j = murphyDomainDigraph.inNeighborSet (act j) := fun j ↦ by
    rcases fin2_or j with rfl | rfl <;>
      { ext u; fin_cases u <;> simp [paO, act, mem_inNeighborSet_iff] }
  have hpa : HasObsSupersetParents paO paE := fun j ↦ by
    rcases fin2_or j with rfl | rfl <;> { intro u hu; simp [paE, paO] at hu ⊢; tauto }
  have hnot5 : ∀ j : Fin 2, act j ≠ 5 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hact : HasAllActionsAncestral murphyDomainDigraph act paO paE 5 := fun j ↦ by
    rcases fin2_or j with rfl | rfl <;>
      exact ⟨some 5, rfl, .single (nonAct_adj_manipulatedID hnot5 (by simp [act]))⟩
  have hle_e := domainDigraph_manipulatedID_le (fun j ↦ (hpaO j).le)
    (fun j ↦ (hpa j).trans (hpaO j).le) 0
  have hM0 : maxAdmissiblePrefix murphyDomainDigraph obs act paO paE 5 0 = {1, 2} := by
    ext v; fin_cases v
    · simp [obs]
    · exact iff_of_true ⟨by simp [obs], fun j _ ↦ mem_nonDescendants_of_lt
        (fun _ _ h ↦ murphyDomainDigraph_lt (hle_e h))
        (by rcases fin2_or j with rfl | rfl <;> decide),
        ⟨some 5, rfl, .single (nonAct_adj_manipulatedID hnot5 (by simp))⟩⟩ (by simp)
    · exact iff_of_true ⟨by simp [obs], fun j _ ↦ mem_nonDescendants_of_lt
        (fun _ _ h ↦ murphyDomainDigraph_lt (hle_e h))
        (by rcases fin2_or j with rfl | rfl <;> decide),
        ⟨some 5, rfl, .single (nonAct_adj_manipulatedID hnot5 (by simp))⟩⟩ (by simp)
    · simp [obs]
    · simp [obs]
    · exact iff_of_false (yNode_notMem_maxAdmissiblePrefix hact 0) (by decide)
  have hM1 : maxAdmissiblePrefix murphyDomainDigraph obs act paO paE 5 1 = {1, 2} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (hM0 ▸ maxAdmissiblePrefix_mono hpa hpaO (by decide))
    fin_cases v
    exacts [absurd hv.1 (by simp [obs]), .inl rfl, .inr rfl, absurd hv.1 (by simp [obs]),
      absurd hv.1 (by simp [obs]), (yNode_notMem_maxAdmissiblePrefix hact 1 hv).elim]
  have hL0 : Lstar 0 = {1, 2} := (canonicalAdmissibleSeq_of_val_eq_zero _ _ _ _ _ _ rfl).trans hM0
  have hL1 : Lstar 1 = ∅ := by
    rw [show Lstar 1 = _ \ _ from
      canonicalAdmissibleSeq_of_val_eq_succ obs 5 hpa hpaO (k' := 0) rfl, hM1, hM0, Set.sdiff_self]
  have hcop0 : ∀ (Z₀ : Set (Fin 6)), ({1, 2, 3} : Set (Fin 6)) ⊆ Z₀ →
      murphyDomainDigraph.inNeighborSet 0 ⊆ Z₀ ∧ murphyDomainDigraph.outNeighborSet 0 ⊆ Z₀ ∧
      ∀ c, murphyDomainDigraph.Adj 0 c → murphyDomainDigraph.inNeighborSet c ⊆ insert 0 Z₀ := by
    intro Z₀ hZ₀; refine ⟨fun x hx ↦ by rw [mem_inNeighborSet_iff] at hx; simp at hx, ?_, ?_⟩
    · intro x hx; rw [mem_outNeighborSet_iff] at hx
      rcases (by simpa using hx : x = 2 ∨ x = 3) with rfl | rfl <;> exact hZ₀ (by simp)
    · intro c hc x hx; rw [mem_inNeighborSet_iff] at hx
      rcases (by simpa using hc : c = 2 ∨ c = 3) with rfl | rfl
      · exact .inl (by simpa using hx)
      · exact (by fin_cases x <;> simp at hx ⊢ : x = 0 ∨ x = 1).elim .inl
          fun h ↦ .inr (h ▸ hZ₀ (by simp))
  have hstage : ∀ k : Fin 2, IsStageAdmissible murphyDomainDigraph obs act paO paE 5 k := by
    intro k; rcases fin2_or k with rfl | rfl
    · rw [isStageAdmissible_iff, hM0, actPrefix_zero_fin2]
      obtain ⟨h1, h2, h3⟩ := hcop0 ({1, 2} ∪ {act 0})
        (by intro x hx; fin_cases x <;> simp [act] at hx ⊢)
      refine sep_influenceDiagram_latent (u := 0) (manipulatedID_le_influenceDiagram_singleton
        (fun j ↦ (hpaO j).le) (fun j ↦ (hpa j).trans (hpaO j).le) 0)
        (by decide) Set.subset_union_right ?_ h1 h2 h3
      intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO 0]
      intro x hx; fin_cases x <;> simp [paO, act] at hx ⊢
    · rw [isStageAdmissible_iff, hM1, actPrefix_one_fin2]
      refine sep_influenceDiagram_none_of_parents (manipulatedID_le_influenceDiagram_singleton
        (fun j ↦ (hpaO j).le) (fun j ↦ (hpa j).trans (hpaO j).le) 1)
        (by intro x hx; fin_cases x <;> simp [act] at hx ⊢) ?_
      intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO 1]
      intro x hx; fin_cases x <;> simp [paO, act] at hx ⊢
  refine ⟨isAcyclic_influenceDiagram isAcyclic_murphyDomainDigraph {3, 4}, hL0, hL1,
    isAdmissibleCovSeq_canonicalAdmissibleSeq hpa hpaO hstage, ?_, ?_, ?_⟩
  · have hU_sub : Dfull.ancestorSet (Option.some '' ({1, 2} : Set (Fin 6)) ∪ {none} ∪ ∅) ⊆
        {none, some 0, some 1, some 2} := by
      rintro (_ | u) hu
      · simp
      · obtain ⟨w, hw, huw⟩ := mem_ancestorSet_iff.mp hu
        have hreach : ∀ {a : Fin 6} {b : Option (Fin 6)},
            ReflTransGen Dfull.Adj (some a) b →
            ∃ c : Fin 6, b = some c ∧ ReflTransGen murphyDomainDigraph.Adj a c := by
          intro a b hab; induction hab with
          | refl => exact ⟨a, rfl, .refl⟩
          | tail _ hbc ih =>
            obtain ⟨m, rfl, ham⟩ := ih
            cases ‹Option (Fin 6)› with
            | none => exact (not_influenceDiagram_adj_none _ _ _ hbc).elim
            | some c => exact ⟨c, rfl, ham.tail hbc⟩
        obtain ⟨v, rfl, huv⟩ := hreach huw
        have hv12 : v = 1 ∨ v = 2 := by
          rcases hw with (⟨t, ht, htv⟩ | hnone) | hempty
          exacts [Option.some.inj htv ▸ ht,
            (Option.some_ne_none v (Set.mem_singleton_iff.mp hnone)).elim, hempty.elim]
        have hle_uv := reflTransGen_le_of_adj_lt murphyDomainDigraph_lt huv
        fin_cases u <;> rcases hv12 with rfl | rfl <;> simp at hle_uv ⊢
    refine isMoralSeparated_of_cut_sup le_rfl hU_sub (S := {none}) Set.Subset.rfl
      (by rintro _ ⟨_, _, h⟩ hnone
          exact Option.some_ne_none _ (h.trans (Set.mem_singleton_iff.mp hnone))) ?_
    rintro _ rfl _ _ (_ | t) htU hlink
    · exact .inl rfl
    · exfalso; rcases hlink with h₁ | h₂ | ⟨_ | c, hcU, hc₁, _⟩
      · rcases h₁ with rfl | rfl <;> simp at htU
      · exact h₂
      · exact hc₁
      · rcases hc₁ with rfl | rfl <;> simp at hcU
  · rw [Set.image_empty, ← Dfull.isDSeparated_iff_isMoralSeparated]
    exact Dfull.isDSeparated_empty_left _ _
  · obtain ⟨h1, h2, h3⟩ := hcop0 ({1, 2} ∪ {3, 4}) (by intro x hx; fin_cases x <;> simp at hx ⊢)
    refine sep_influenceDiagram_latent (u := 0) (D₀ := murphyDomainDigraph) (A := {3, 4}) le_rfl
      (by decide) Set.subset_union_right ?_ h1 h2 h3
    rintro a (rfl | rfl) x hx <;>
      { rw [mem_inNeighborSet_iff] at hx; fin_cases x <;> simp at hx ⊢ }

/-- Five-vertex domain digraph on `Fin 5` (`0 = Z`, `1 = A₁`, `2 = X`, `3 = A₂`, `4 = Y`) with
directed arcs `Z → A₁`, `A₁ → X`, `X → A₂`, `X → Y`, `A₂ → Y`. -/
def nonMinimalDomainDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (u = 3 ∧ v = 4)

lemma nonMinimalDomainDigraph_def : nonMinimalDomainDigraph = ⟨fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (u = 3 ∧ v = 4)⟩ := rfl

@[simp, grind =] theorem nonMinimalDomainDigraph_adj (u v : Fin 5) :
    nonMinimalDomainDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (u = 3 ∧ v = 4) := .rfl

private lemma nonMinimalDomainDigraph_lt ⦃u v : Fin 5⦄ (h : nonMinimalDomainDigraph.Adj u v) :
    u < v := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `nonMinimalDomainDigraph` is acyclic. -/
theorem isAcyclic_nonMinimalDomainDigraph : nonMinimalDomainDigraph.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, nonMinimalDomainDigraph_lt⟩

/-- On `nonMinimalDomainDigraph` with `obsSet = {0, 2, 4}` (`{Z, X, Y}`), `canonicalAdmissibleSeq`
is `({0}, {2})` (`{Z}, {X}`) and is admissible, whereas `(∅, {2})` (`∅, {X}`) is a strictly smaller
stagewise inclusion-minimal admissible covariate sequence. -/
theorem nonMinimal_canonical_and_smaller_isStagewiseMinimal :
    let obs : Set (Fin 5) := {0, 2, 4}
    let act : Fin 2 → Fin 5 := fun j ↦ if j = 0 then 1 else 3
    let paO : Fin 2 → Set (Fin 5) := fun j ↦ if j = 0 then {0} else {2}
    let paE : Fin 2 → Set (Fin 5) := fun _ ↦ ∅
    let Lstar := canonicalAdmissibleSeq nonMinimalDomainDigraph obs act paO paE 4
    let Lmin : Fin 2 → Set (Fin 5) := fun j ↦ if j = 0 then ∅ else {2}
    Lstar 0 = {0} ∧ Lstar 1 = {2} ∧
      IsAdmissibleCovSeq nonMinimalDomainDigraph obs act paO paE 4 Lstar ∧
      IsStagewiseMinimalAdmissibleCovSeq nonMinimalDomainDigraph obs act paO paE 4 Lmin ∧
      Lmin 0 ⊂ Lstar 0 := by
  intro obs act paO paE Lstar Lmin
  have hpaO : ∀ j, paO j = nonMinimalDomainDigraph.inNeighborSet (act j) := fun j ↦ by
    rcases fin2_or j with rfl | rfl <;>
      { ext u; fin_cases u <;> simp [paO, act, mem_inNeighborSet_iff] }
  have hpa : HasObsSupersetParents paO paE := fun _ ↦ Set.empty_subset _
  have hnot2 : ∀ j : Fin 2, act j ≠ 2 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hnot4 : ∀ j : Fin 2, act j ≠ 4 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have h12_d0 : (manipulatedID nonMinimalDomainDigraph act paO paE 0).Adj (some 1) (some 2) :=
    nonAct_adj_manipulatedID hnot2 (by simp)
  have h24_d0 : (manipulatedID nonMinimalDomainDigraph act paO paE 0).Adj (some 2) (some 4) :=
    nonAct_adj_manipulatedID hnot4 (by simp)
  have hact : HasAllActionsAncestral nonMinimalDomainDigraph act paO paE 4 := fun j ↦ by
    rcases fin2_or j with rfl | rfl
    · exact ⟨some 4, rfl, .head h12_d0 (.single h24_d0)⟩
    · exact ⟨some 4, rfl, .single (nonAct_adj_manipulatedID hnot4 (by simp [act]))⟩
  have hle_e :=
    domainDigraph_manipulatedID_le (fun j ↦ (hpaO j).le) (fun _ ↦ Set.empty_subset _) 0
  have hM0 : maxAdmissiblePrefix nonMinimalDomainDigraph obs act paO paE 4 0 = {0} := by
    ext v; fin_cases v
    · have h01 : (manipulatedID nonMinimalDomainDigraph act paO paE 1).Adj (some 0) (some 1) :=
        .inr ⟨0, rfl, .inr (.inl ⟨rfl, by simp⟩)⟩
      exact iff_of_true ⟨by simp [obs], fun j _ ↦ mem_nonDescendants_of_lt
        (fun _ _ h ↦ nonMinimalDomainDigraph_lt (hle_e h))
        (by rcases fin2_or j with rfl | rfl <;> decide),
        ⟨some 4, rfl, .head h01 (.head (nonAct_adj_manipulatedID hnot2 (by simp))
          (.single (nonAct_adj_manipulatedID hnot4 (by simp))))⟩⟩ rfl
    · simp [obs]
    · exact iff_of_false (fun ⟨_, hnd, _⟩ ↦ mem_nonDescendants_iff.mp (hnd 0 le_rfl)
        (.single h12_d0)) (by decide)
    · simp [obs]
    · exact iff_of_false (yNode_notMem_maxAdmissiblePrefix hact 0) (by decide)
  have hM1 : maxAdmissiblePrefix nonMinimalDomainDigraph obs act paO paE 4 1 = {0, 2} := by
    ext v; fin_cases v
    · exact iff_of_true (maxAdmissiblePrefix_mono hpa hpaO (by decide) (hM0 ▸ Set.mem_singleton 0))
        (by simp)
    · simp [obs]
    · exact iff_of_true ⟨by simp [obs], fun j hj ↦ by
        rcases fin2_or j with rfl | rfl
        · exact absurd hj (by decide)
        · exact mem_nonDescendants_of_lt (fun _ _ h ↦ nonMinimalDomainDigraph_lt (hle_e h))
            (by decide),
        ⟨some 4, rfl, .single (nonAct_adj_manipulatedID hnot4 (by simp))⟩⟩ (by simp)
    · simp [obs]
    · exact iff_of_false (yNode_notMem_maxAdmissiblePrefix hact 1) (by decide)
  have hL0 : Lstar 0 = {0} := (canonicalAdmissibleSeq_of_val_eq_zero _ _ _ _ _ _ rfl).trans hM0
  have hL1 : Lstar 1 = {2} := by
    rw [show Lstar 1 = _ \ _ from
      canonicalAdmissibleSeq_of_val_eq_succ obs 4 hpa hpaO (k' := 0) rfl, hM1, hM0]
    ext v; fin_cases v <;> simp
  have hsep0 : (manipulatedID nonMinimalDomainDigraph act paO paE 1).IsMoralSeparated
      (Option.some '' {4}) {none}
      (Option.some '' ((⋃ (m : Fin 2) (_ : m ≤ 0), Lmin m) ∪
        {v | ∃ j : Fin 2, j ≤ 0 ∧ act j = v})) := by
    rw [biUnion_le_zero_fin2, actPrefix_zero_fin2, show Lmin 0 ∪ {act 0} = {1} by simp [Lmin, act]]
    refine sep_influenceDiagram_latent (u := 0) (manipulatedID_le_influenceDiagram_singleton
      (fun j ↦ (hpaO j).le) (fun _ ↦ Set.empty_subset _) 0) (by decide) (by simp [act]) ?_ ?_ ?_ ?_
    · intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO 0]
      intro x hx; fin_cases x <;> simp [paO] at hx ⊢
    · intro x hx; rw [mem_inNeighborSet_iff] at hx; simp at hx
    · intro x hx; rw [mem_outNeighborSet_iff] at hx; fin_cases x <;> simp at hx ⊢
    · intro c hc x hx; rw [mem_inNeighborSet_iff] at hx
      fin_cases c <;> fin_cases x <;> simp at hc hx ⊢
  have hsep1 : (manipulatedID nonMinimalDomainDigraph act paO paE 2).IsMoralSeparated
      (Option.some '' {4}) {none}
      (Option.some '' ((⋃ (m : Fin 2) (_ : m ≤ 1), Lmin m) ∪
        {v | ∃ j : Fin 2, j ≤ 1 ∧ act j = v})) := by
    rw [biUnion_le_one_fin2, actPrefix_one_fin2]
    refine sep_influenceDiagram_none_of_parents (manipulatedID_le_influenceDiagram_singleton
      (fun j ↦ (hpaO j).le) (fun _ ↦ Set.empty_subset _) 1)
      (by intro x hx; fin_cases x <;> simp [Lmin, act] at hx ⊢) ?_
    intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO 1]
    intro x hx; fin_cases x <;> simp [paO, Lmin, act] at hx ⊢
  obtain ⟨hadm_min, hpref_min⟩ := isAdmissibleCovSeq_of_subset_maxAdmissiblePrefix_sdiff hpa hpaO
    (L := Lmin) (fun k ↦ by
      rcases fin2_or k with rfl | rfl
      · simp [Lmin]
      · rw [hM1, biUnion_lt_one_fin2]; intro v hv; fin_cases v <;> simp [Lmin] at hv ⊢)
    (fun k ↦ by rcases fin2_or k with rfl | rfl; exacts [hsep0, hsep1])
  refine ⟨hL0, hL1, isAdmissibleCovSeq_canonical_of_exists hpa hact hpaO ⟨Lmin, hadm_min⟩,
    ⟨hadm_min, hpref_min, ?_⟩, ?_⟩
  · intro k S hS hsepS; rcases fin2_or k with rfl | rfl
    · obtain ⟨x, hx, _⟩ := Set.exists_of_ssubset hS; simp [Lmin] at hx
    · have hS_emp : S = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hxS
        have hx2 : x = 2 := by simpa [Lmin] using hS.1 hxS
        refine hS.2 fun y hy ↦ (by simpa [Lmin] using hy : y = 2) ▸ hx2 ▸ hxS
      subst hS_emp; rw [biUnion_lt_one_fin2, actPrefix_one_fin2] at hsepS
      exact not_isMoralSeparated_three_step (k := 1) (x := 2)
        (nonAct_adj_manipulatedID hnot4 (by simp)) (by simp [act])
        (by simp [Lmin, act]) (by simp [Lmin, act]) (by simp) hsepS
  · rw [hL0]; simp [Lmin, Set.ssubset_iff_subset_ne]

/-- Five-vertex domain digraph on `Fin 5` (`0 = U`, `1 = B`, `2 = L`, `3 = A`, `4 = Y`) with
directed arcs `U → L`, `U → A`, `B → L`, `L → Y`, `A → Y`. -/
def unorderedActionsDomainDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

lemma unorderedActionsDomainDigraph_def : unorderedActionsDomainDigraph = ⟨fun u v : Fin 5 ↦
      (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩ := rfl

@[simp, grind =] theorem unorderedActionsDomainDigraph_adj (u v : Fin 5) :
    unorderedActionsDomainDigraph.Adj u v ↔
      (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := .rfl

private lemma unorderedActionsDomainDigraph_lt ⦃u v : Fin 5⦄
    (h : unorderedActionsDomainDigraph.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `unorderedActionsDomainDigraph` is acyclic. -/
theorem isAcyclic_unorderedActionsDomainDigraph : unorderedActionsDomainDigraph.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, unorderedActionsDomainDigraph_lt⟩

/-- On `unorderedActionsDomainDigraph` with `obsSet = {2, 4}` (`{L, Y}`), actions `A = 3` and
`B = 1` are ancestrally morally separated under both the observational and interventional regimes;
for action ordering `(A, B)` we have `M_0 = ∅` and no admissible covariate sequence exists, whereas
for ordering `(B, A)` we have `M_0 = ∅, M_1 = {2}` (`{L}`) and `(∅, {2})` is admissible. -/
theorem unorderedActions_separated_and_ordering_asymmetry :
    let obs : Set (Fin 5) := {2, 4}
    let actAB : Fin 2 → Fin 5 := fun j ↦ if j = 0 then 3 else 1
    let paO_AB : Fin 2 → Set (Fin 5) := fun j ↦ if j = 0 then {0} else ∅
    let actBA : Fin 2 → Fin 5 := fun j ↦ if j = 0 then 1 else 3
    let paO_BA : Fin 2 → Set (Fin 5) := fun j ↦ if j = 0 then ∅ else {0}
    let paE : Fin 2 → Set (Fin 5) := fun _ ↦ ∅
    unorderedActionsDomainDigraph.IsMoralSeparated {3} {1} ∅ ∧
      (domainDigraph (manipulatedID unorderedActionsDomainDigraph actBA paO_BA paE
          0)).IsMoralSeparated {3} {1} ∅ ∧
      maxAdmissiblePrefix unorderedActionsDomainDigraph obs actAB paO_AB paE 4 0 = ∅ ∧
      (¬ ∃ L : Fin 2 → Set (Fin 5),
        IsAdmissibleCovSeq unorderedActionsDomainDigraph obs actAB paO_AB paE 4 L) ∧
      maxAdmissiblePrefix unorderedActionsDomainDigraph obs actBA paO_BA paE 4 0 = ∅ ∧
      maxAdmissiblePrefix unorderedActionsDomainDigraph obs actBA paO_BA paE 4 1 = {2} ∧
      IsAdmissibleCovSeq unorderedActionsDomainDigraph obs actBA paO_BA paE 4
        (fun j ↦ if j = 0 then ∅ else {2}) := by
  intro obs actAB paO_AB actBA paO_BA paE
  have hpaO_AB : ∀ j, paO_AB j = unorderedActionsDomainDigraph.inNeighborSet (actAB j) :=
    fun j ↦ by rcases fin2_or j with rfl | rfl <;>
      { ext u; fin_cases u <;> simp [paO_AB, actAB, mem_inNeighborSet_iff] }
  have hpaO_BA : ∀ j, paO_BA j = unorderedActionsDomainDigraph.inNeighborSet (actBA j) :=
    fun j ↦ by rcases fin2_or j with rfl | rfl <;>
      { ext u; fin_cases u <;> simp [paO_BA, actBA, mem_inNeighborSet_iff] }
  have hle_BA0 := domainDigraph_manipulatedID_le (fun j ↦ (hpaO_BA j).le)
    (fun _ ↦ Set.empty_subset _) 0
  have hanc_13 : unorderedActionsDomainDigraph.ancestorSet (({3} : Set (Fin 5)) ∪ {1} ∪ ∅) ⊆
      {0, 1, 3} := by
    intro u hu; obtain ⟨v, hv, huv⟩ := mem_ancestorSet_iff.mp hu
    have hv13 : v = 3 ∨ v = 1 := by
      rcases hv with (hv3 | hv1) | hempty
      exacts [.inl (Set.mem_singleton_iff.mp hv3), .inr (Set.mem_singleton_iff.mp hv1), hempty.elim]
    fin_cases u
    · simp
    · simp
    · exfalso; rcases hv13 with rfl | rfl
      · rcases reflTransGen_iff_eq_or_transGen.mp huv with h | htr
        · exact absurd h (by decide)
        · obtain ⟨w, h2w, hw3⟩ := TransGen.head'_iff.mp htr
          have hw4 : w = 4 := by simpa using h2w
          subst hw4
          exact absurd (reflTransGen_le_of_adj_lt unorderedActionsDomainDigraph_lt hw3) (by decide)
      · exact absurd (reflTransGen_le_of_adj_lt unorderedActionsDomainDigraph_lt huv) (by decide)
    · simp
    · exfalso; have hle := reflTransGen_le_of_adj_lt unorderedActionsDomainDigraph_lt huv
      rcases hv13 with rfl | rfl <;> exact absurd hle (by decide)
  have hcut_13 : ∀ {D' : Digraph (Fin 5)}, D' ≤ unorderedActionsDomainDigraph →
      D'.ancestorSet (({3} : Set (Fin 5)) ∪ {1} ∪ ∅) ⊆ {0, 1, 3} →
      D'.IsMoralSeparated {3} {1} ∅ := by
    intro D' hle' hU'
    refine isMoralSeparated_of_cut_sup hle' hU' (S := {1}) Set.Subset.rfl
      (by intro y hy h1; rw [Set.mem_singleton_iff] at hy h1; omega) ?_
    rintro _ rfl _ _ t htU (h₁ | h₂ | ⟨c, hcU, hc₁, _⟩)
    · have ht2 : t = 2 := by simpa using h₁
      subst ht2; simp at htU
    · simp at h₂
    · have hc2 : c = 2 := by simpa using hc₁
      subst hc2; simp at hcU
  have hnot2_AB : ∀ j : Fin 2, actAB j ≠ 2 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hnot4_AB : ∀ j : Fin 2, actAB j ≠ 4 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hnot2_BA : ∀ j : Fin 2, actBA j ≠ 2 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hnot4_BA : ∀ j : Fin 2, actBA j ≠ 4 := fun j ↦ by rcases fin2_or j with rfl | rfl <;> decide
  have hact_AB : HasAllActionsAncestral unorderedActionsDomainDigraph actAB paO_AB paE 4 := by
    intro j; rcases fin2_or j with rfl | rfl
    · exact ⟨some 4, rfl, .single (nonAct_adj_manipulatedID hnot4_AB (by simp [actAB]))⟩
    · exact ⟨some 4, rfl, .head (nonAct_adj_manipulatedID hnot2_AB (by simp [actAB]))
        (.single (nonAct_adj_manipulatedID hnot4_AB (by simp)))⟩
  have hact_BA : HasAllActionsAncestral unorderedActionsDomainDigraph actBA paO_BA paE 4 := by
    intro j; rcases fin2_or j with rfl | rfl
    · exact ⟨some 4, rfl, .head (nonAct_adj_manipulatedID hnot2_BA (by simp [actBA]))
        (.single (nonAct_adj_manipulatedID hnot4_BA (by simp)))⟩
    · exact ⟨some 4, rfl, .single (nonAct_adj_manipulatedID hnot4_BA (by simp [actBA]))⟩
  have hM0_AB : maxAdmissiblePrefix unorderedActionsDomainDigraph obs actAB paO_AB paE 4 0 = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]; fin_cases v
    exacts [fun h ↦ absurd h.1 (by simp [obs]), fun h ↦ absurd h.1 (by simp [obs]),
      fun ⟨_, hnd, _⟩ ↦ mem_nonDescendants_iff.mp (hnd 1 (by decide))
        (.single (nonAct_adj_manipulatedID hnot2_AB (by simp [actAB]))),
      fun h ↦ absurd h.1 (by simp [obs]), yNode_notMem_maxAdmissiblePrefix hact_AB 0]
  have hno_AB : ¬ ∃ L : Fin 2 → Set (Fin 5),
      IsAdmissibleCovSeq unorderedActionsDomainDigraph obs actAB paO_AB paE 4 L := by
    rw [exists_isAdmissibleCovSeq_iff (fun _ ↦ Set.empty_subset _) hact_AB hpaO_AB]
    intro hstage; have h0 := hstage 0
    rw [isStageAdmissible_iff, hM0_AB, Set.empty_union, actPrefix_zero_fin2] at h0
    exact not_isMoralSeparated_four_step (k := 0) (z := 2) (u := 0)
      (nonAct_adj_manipulatedID hnot4_AB (by simp))
      (nonAct_adj_manipulatedID hnot2_AB (by simp))
      (by simp [actAB]) (by simp [actAB]) (by simp [actAB]) (by simp [actAB]) (by simp) h0
  have hM0_BA : maxAdmissiblePrefix unorderedActionsDomainDigraph obs actBA paO_BA paE 4 0 = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]; fin_cases v
    exacts [fun h ↦ absurd h.1 (by simp [obs]), fun h ↦ absurd h.1 (by simp [obs]),
      fun ⟨_, hnd, _⟩ ↦ mem_nonDescendants_iff.mp (hnd 0 le_rfl)
        (.single (nonAct_adj_manipulatedID hnot2_BA (by simp [actBA]))),
      fun h ↦ absurd h.1 (by simp [obs]), yNode_notMem_maxAdmissiblePrefix hact_BA 0]
  have hM1_BA :
      maxAdmissiblePrefix unorderedActionsDomainDigraph obs actBA paO_BA paE 4 1 = {2} := by
    ext v; fin_cases v
    · simp [obs]
    · simp [obs]
    · exact iff_of_true ⟨by simp [obs], fun j hj ↦ by
        rcases fin2_or j with rfl | rfl
        · exact absurd hj (by decide)
        · exact mem_nonDescendants_of_lt
            (fun _ _ h ↦ unorderedActionsDomainDigraph_lt (hle_BA0 h)) (by decide),
        ⟨some 4, rfl, .single (nonAct_adj_manipulatedID hnot4_BA (by simp))⟩⟩ rfl
    · simp [obs]
    · exact iff_of_false (yNode_notMem_maxAdmissiblePrefix hact_BA 1) (by decide)
  have hLstar_BA : canonicalAdmissibleSeq unorderedActionsDomainDigraph obs actBA paO_BA paE 4 =
      fun j ↦ if j = 0 then ∅ else {2} := by
    funext j; rcases fin2_or j with rfl | rfl
    · exact (canonicalAdmissibleSeq_of_val_eq_zero _ _ _ _ _ _ rfl).trans hM0_BA
    · rw [canonicalAdmissibleSeq_of_val_eq_succ obs 4 (k' := 0) (fun _ ↦ Set.empty_subset _)
        hpaO_BA rfl, hM1_BA, hM0_BA, Set.sdiff_empty]; simp
  have hstage_BA : ∀ k : Fin 2,
      IsStageAdmissible unorderedActionsDomainDigraph obs actBA paO_BA paE 4 k := by
    intro k; rcases fin2_or k with rfl | rfl
    · rw [isStageAdmissible_iff, hM0_BA, Set.empty_union, actPrefix_zero_fin2]
      refine sep_influenceDiagram_none_of_parents (manipulatedID_le_influenceDiagram_singleton
        (fun j ↦ (hpaO_BA j).le) (fun _ ↦ Set.empty_subset _) 0) Set.Subset.rfl ?_
      intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO_BA 0]; simp [paO_BA]
    · rw [isStageAdmissible_iff, hM1_BA, actPrefix_one_fin2]
      refine sep_influenceDiagram_latent (u := 0) (manipulatedID_le_influenceDiagram_singleton
        (fun j ↦ (hpaO_BA j).le) (fun _ ↦ Set.empty_subset _) 1)
        (by decide) (by intro x hx; fin_cases x <;> simp [actBA] at hx ⊢) ?_ ?_ ?_ ?_
      · intro a ha; rw [Set.mem_singleton_iff.mp ha, ← hpaO_BA 1]
        intro x hx; fin_cases x <;> simp [paO_BA] at hx ⊢
      · intro x hx; rw [mem_inNeighborSet_iff] at hx; simp at hx
      · intro x hx; rw [mem_outNeighborSet_iff] at hx; fin_cases x <;> simp [actBA] at hx ⊢
      · intro c hc x hx; rw [mem_inNeighborSet_iff] at hx
        fin_cases c <;> fin_cases x <;> simp [actBA] at hc hx ⊢
  refine ⟨hcut_13 le_rfl hanc_13,
    hcut_13 hle_BA0 ((ancestorSet_mono_digraph hle_BA0 _).trans hanc_13),
    hM0_AB, hno_AB, hM0_BA, hM1_BA, ?_⟩
  rw [← hLstar_BA]
  exact isAdmissibleCovSeq_canonicalAdmissibleSeq (fun _ ↦ Set.empty_subset _) hpaO_BA hstage_BA

end ConcreteExamples

end Papers.arxiv_1010_3425
