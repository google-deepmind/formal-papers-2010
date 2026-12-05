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

public import PaperLib.Probability.GraphicalModel.DSeparation

/-!
# Manipulated Influence Diagrams, Surgery Equivalences, and Robins's Variant

Formalization of Appendix A directed-graph separation lemmas, founder-node intervention versus
outgoing-arc-deletion surgery equivalences, Pearl's back-door equivalence, manipulated influence
diagrams, and Robins's graphical variant from `arXiv:1010.3425v1` (Sections 7.1, 7.2.3, 8.2.1, and
Appendix A), proved under standard Lean axioms.

## Main declarations

- **Influence-diagram domain digraphs**: `domainDigraph`, `isAcyclic_domainDigraph`,
  `IsFounderNone`, `IsFounderNone.isAcyclic_of_domainDigraph`,
  `IsFounderNone.isAcyclic_iff_domainDigraph`.
- **Appendix A**: `isMoralSeparated_of_subset_ancestorSet`,
  `isDSeparated_of_subset_ancestorSet`, `isMoralSeparated_inter_isAncestralSet`,
  `isDSeparated_inter_isAncestralSet`.
- **Founder-to-surgery and back-door equivalences**: `ancestorSet_deleteOutEdges_union_self`,
  `isMoralSeparated_founder_of_deleteOutEdges`, `isMoralSeparated_founder_iff_deleteOutEdges`,
  `isDSeparated_founder_iff_deleteOutEdges`, `isMoralSeparated_founder_iff_isBackDoorSet`,
  `isAcyclic_of_domainDigraph_of_founder`.
- **Manipulated IDs and Robins's variant**: `manipulatedID`,
  `isAcyclic_manipulatedID`, `robinsVariantDigraph`, `isAcyclic_robinsVariantDigraph`,
  `isMoralSeparated_manipulatedID_iff_robinsVariantDigraph`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:ID}`, `\label{cond:sigout}`: `domainDigraph`, `IsFounderNone`.
- `\label{sec:problemmas}`, `\label{eq:prlem2}`:
  `isMoralSeparated_of_subset_ancestorSet`, `isDSeparated_of_subset_ancestorSet`,
  `isMoralSeparated_inter_isAncestralSet`, `isDSeparated_inter_isAncestralSet`.
- `\label{sec:check}`, `\label{eq:graphsep}`: `isMoralSeparated_founder_iff_deleteOutEdges`,
  `isMoralSeparated_founder_iff_isBackDoorSet`, `manipulatedID`, `robinsVariantDigraph`,
  `isMoralSeparated_manipulatedID_iff_robinsVariantDigraph`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function Relation

section InfluenceDiagramDigraph
variable {V : Type*}
/-- Domain subdigraph on `V` obtained by restricting `D : Digraph (Option V)` to `some v`. -/
def domainDigraph (D : Digraph (Option V)) : Digraph V where Adj u v := D.Adj (some u) (some v)
/-- Definitional unfolding of `domainDigraph`. -/
lemma domainDigraph_def (D : Digraph (Option V)) :
    (domainDigraph D) = ⟨fun u v ↦ D.Adj (some u) (some v)⟩ := rfl
/-- Adjacency characterization for `domainDigraph`. -/
@[simp, grind =] theorem domainDigraph_adj (D : Digraph (Option V)) (u v : V) :
    (domainDigraph D).Adj u v ↔ D.Adj (some u) (some v) := .rfl
/-- Restricting an acyclic digraph on `Option V` to `domainDigraph` preserves acyclicity. -/
theorem isAcyclic_domainDigraph {D : Digraph (Option V)} (hD : D.IsAcyclic) :
    (domainDigraph D).IsAcyclic := by
  have hlift : ∀ {u v : V},
      TransGen (domainDigraph D).Adj u v → TransGen D.Adj (some u) (some v) := by
    intro u v huv
    induction huv with | single h => exact .single h | tail _ h ih => exact ih.tail h
  exact fun v hv ↦ hD (some v) (hlift hv)
/-- Predicate asserting that the regime node `none` has no incoming directed arcs in `D`. -/
def IsFounderNone (D : Digraph (Option V)) : Prop := ∀ w : Option V, ¬ D.Adj w none
/-- Definitional unfolding of `IsFounderNone`. -/
lemma isFounderNone_def (D : Digraph (Option V)) :
    IsFounderNone D = ∀ w : Option V, ¬ D.Adj w none := rfl
/-- Characterization of `IsFounderNone` by absence of incoming arcs into `none`. -/
@[simp, grind =] theorem isFounderNone_iff {D : Digraph (Option V)} :
    IsFounderNone D ↔ ∀ w : Option V, ¬ D.Adj w none := .rfl
/-- When `none` has no incoming arcs in `D`, acyclicity of `(domainDigraph D)` lifts to `D`. -/
theorem IsFounderNone.isAcyclic_of_domainDigraph {D : Digraph (Option V)} (hF : IsFounderNone D)
    (hdom : (domainDigraph D).IsAcyclic) : D.IsAcyclic := by
  have hsome : ∀ {x y : Option V}, TransGen D.Adj x y →
      ∀ u v : V, x = some u → y = some v → TransGen (domainDigraph D).Adj u v := by
    intro x y hxy; induction hxy with
    | single hab => intro u v hu hv; subst hu hv; exact .single hab
    | @tail b c hab hbc ih =>
      intro u v hu hv; subst hu hv; cases b with
      | none => rcases TransGen.tail'_iff.mp hab with ⟨z, -, hzn⟩; exact (hF z hzn).elim
      | some w => exact (ih u w rfl rfl).tail hbc
  intro w hw; cases w with
  | none => rcases TransGen.tail'_iff.mp hw with ⟨z, -, hzn⟩; exact hF z hzn
  | some v => exact hdom v (hsome hw v v rfl rfl)
/-- Under `IsFounderNone D`, `D` is acyclic if and only if `(domainDigraph D)` is acyclic. -/
theorem IsFounderNone.isAcyclic_iff_domainDigraph {D : Digraph (Option V)} (hF : IsFounderNone D) :
    D.IsAcyclic ↔ (domainDigraph D).IsAcyclic :=
  ⟨isAcyclic_domainDigraph, hF.isAcyclic_of_domainDigraph⟩
end InfluenceDiagramDigraph

/-! ### 1. Appendix A: Two Lemmas on Directed-Graph Separation -/
section AppendixALemmas
variable {V : Type*}
private lemma map_walk_support {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (f : W₁ → W₂) (hf : ∀ ⦃x y : W₁⦄, G₁.Adj x y → G₂.Adj (f x) (f y)) :
    ∀ {a b : W₁} (p : G₁.Walk a b),
      ∃ q : G₂.Walk (f a) (f b), ∀ v ∈ q.support, ∃ u ∈ p.support, f u = v
  | a, _, .nil => ⟨.nil, fun _ hv ↦
      ⟨a, SimpleGraph.Walk.start_mem_support .nil, (List.mem_singleton.mp hv).symm⟩⟩
  | a, _, @SimpleGraph.Walk.cons _ _ _ _ _ hadj rest => by
    obtain ⟨q, hq⟩ := map_walk_support f hf rest
    refine ⟨.cons (hf hadj) q, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := hq v hv'
      exact ⟨u, List.mem_cons_of_mem a hu, rfl⟩
private lemma map_moralWalk_of_subset {D : Digraph V} {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂)
    {a b : U₁} (p : (D.induce U₁).moralGraph.Walk a b) :
    ∃ q : (D.induce U₂).moralGraph.Walk ⟨a.1, hU a.2⟩ ⟨b.1, hU b.2⟩,
      ∀ v ∈ q.support, ∃ u ∈ p.support, (u : V) = (v : V) := by
  obtain ⟨q, hq⟩ := map_walk_support (fun x : U₁ ↦ (⟨x.1, hU x.2⟩ : U₂)) (fun x y hadj ↦ by
    rw [moralGraph_adj] at hadj ⊢
    refine ⟨fun h ↦ hadj.1 (Subtype.ext (Subtype.mk.inj h)), ?_⟩
    rcases hadj.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
    · exact .inl ((induce_adj (S := U₂)).mpr ((induce_adj (S := U₁)).mp h₁))
    · exact .inr (.inl ((induce_adj (S := U₂)).mpr ((induce_adj (S := U₁)).mp h₂)))
    · exact .inr (.inr ⟨⟨c.1, hU c.2⟩,
        (induce_adj (S := U₂)).mpr ((induce_adj (S := U₁)).mp hc₁),
        (induce_adj (S := U₂)).mpr ((induce_adj (S := U₁)).mp hc₂)⟩)) p
  exact ⟨q, fun v hv ↦ let ⟨u, hu, huv⟩ := hq v hv; ⟨u, hu, Subtype.mk.inj huv⟩⟩
/-- Enlarging the conditioning set from `Z` to `Z'` within the ancestral hull
`D.ancestorSet (X ∪ Y ∪ Z)` preserves ancestral moral separation of `Y` and `X`. -/
theorem isMoralSeparated_of_subset_ancestorSet {D : Digraph V} {X Y Z Z' : Set V}
    (h : D.IsMoralSeparated Y X Z) (hZZ' : Z ⊆ Z') (hZ'an : Z' ⊆ D.ancestorSet (X ∪ Y ∪ Z)) :
    D.IsMoralSeparated Y X Z' := by
  rw [isMoralSeparated_iff] at h ⊢
  have han : D.ancestorSet (Y ∪ X ∪ Z') ⊆ D.ancestorSet (Y ∪ X ∪ Z) := by
    have hYX : X ∪ Y ∪ Z = Y ∪ X ∪ Z := by ext; simp; tauto
    calc D.ancestorSet (Y ∪ X ∪ Z') ⊆ D.ancestorSet (D.ancestorSet (Y ∪ X ∪ Z)) := by
          refine D.ancestorSet_mono fun u hu ↦ ?_
          rcases hu with huYX | huZ'
          · exact D.subset_ancestorSet _ (.inl huYX)
          · exact hYX ▸ hZ'an huZ'
      _ = D.ancestorSet (Y ∪ X ∪ Z) := D.ancestorSet_idem _
  intro y hy x hx hyA hxA p
  obtain ⟨q, hq⟩ := map_moralWalk_of_subset han p
  obtain ⟨v, hvq, hvZ⟩ := h hy hx (han hyA) (han hxA) q
  obtain ⟨u, hup, huv⟩ := hq v hvq
  exact ⟨u, hup, hZZ' (huv ▸ hvZ)⟩
/-- Enlarging the conditioning set from `Z` to `Z'` within `D.ancestorSet (X ∪ Y ∪ Z)` preserves
$d$-separation of `Y` and `X`. -/
theorem isDSeparated_of_subset_ancestorSet {D : Digraph V} {X Y Z Z' : Set V}
    (h : D.IsDSeparated Y X Z) (hZZ' : Z ⊆ Z') (hZ'an : Z' ⊆ D.ancestorSet (X ∪ Y ∪ Z)) :
    D.IsDSeparated Y X Z' := (D.isDSeparated_iff_isMoralSeparated Y X Z').mpr
    (isMoralSeparated_of_subset_ancestorSet
      ((D.isDSeparated_iff_isMoralSeparated Y X Z).mp h) hZZ' hZ'an)
/-- Intersecting the conditioning set `Z` with any `D`-ancestral set `A` containing `X ∪ Y`
preserves ancestral moral separation of `Y` and `X`. -/
theorem isMoralSeparated_inter_isAncestralSet {D : Digraph V} {X Y Z A : Set V}
    (h : D.IsMoralSeparated Y X Z) (hA : D.IsAncestralSet A) (hXY : X ∪ Y ⊆ A) :
    D.IsMoralSeparated Y X (Z ∩ A) := by
  rw [isMoralSeparated_iff] at h ⊢
  have hsubU : D.ancestorSet (Y ∪ X ∪ (Z ∩ A)) ⊆ D.ancestorSet (Y ∪ X ∪ Z) :=
    D.ancestorSet_mono (Set.union_subset_union_right _ Set.inter_subset_left)
  have hsubA : D.ancestorSet (Y ∪ X ∪ (Z ∩ A)) ⊆ A := by
    calc
      D.ancestorSet (Y ∪ X ∪ (Z ∩ A)) ⊆ D.ancestorSet A := by
        refine D.ancestorSet_mono fun u hu ↦ ?_
        rcases hu with (huY | huX) | huZA
        · exact hXY (.inr huY)
        · exact hXY (.inl huX)
        · exact huZA.2
      _ = A := isAncestralSet_iff_ancestorSet_eq.mp hA
  intro y hy x hx hyA hxA p
  obtain ⟨q, hq⟩ := map_moralWalk_of_subset hsubU p
  obtain ⟨v, hvq, hvZ⟩ := h hy hx (hsubU hyA) (hsubU hxA) q
  obtain ⟨u, hup, huv⟩ := hq v hvq
  exact ⟨u, hup, huv ▸ hvZ, hsubA u.2⟩
/-- Intersecting the conditioning set `Z` with any `D`-ancestral set `A` containing `X ∪ Y`
preserves $d$-separation of `Y` and `X`. -/
theorem isDSeparated_inter_isAncestralSet {D : Digraph V} {X Y Z A : Set V}
    (h : D.IsDSeparated Y X Z) (hA : D.IsAncestralSet A) (hXY : X ∪ Y ⊆ A) :
    D.IsDSeparated Y X (Z ∩ A) := (D.isDSeparated_iff_isMoralSeparated Y X (Z ∩ A)).mpr
    (isMoralSeparated_inter_isAncestralSet
      ((D.isDSeparated_iff_isMoralSeparated Y X Z).mp h) hA hXY)
end AppendixALemmas
/-! ### 2. Founder-to-Outgoing-Surgery Separation Equivalence -/
section FounderSurgery
variable {V : Type*}
/-- Deleting outgoing arcs from `X` leaves the ancestral hull of `X ∪ Y ∪ Z` unchanged, since any
directed path to `X ∪ Y ∪ Z` can be stopped at its first entry into `X`. -/
theorem ancestorSet_deleteOutEdges_union_self (D₀ : Digraph V) (X Y Z : Set V) :
    (D₀.deleteOutEdges X).ancestorSet (X ∪ Y ∪ Z) = D₀.ancestorSet (X ∪ Y ∪ Z) := by
  refine Set.Subset.antisymm (ancestorSet_mono_digraph (D₀.deleteOutEdges_le X) _) ?_
  intro u hu
  rw [mem_ancestorSet_iff] at hu ⊢
  obtain ⟨v, hv, huv⟩ := hu
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact ⟨v, hv, .refl⟩
  | @head a b hab _ ih =>
    by_cases haX : a ∈ X
    · exact ⟨a, .inl (.inl haX), .refl⟩
    · obtain ⟨w, hw, hbw⟩ := ih
      exact ⟨w, hw, .head ((D₀.deleteOutEdges_adj X a b).mpr ⟨haX, hab⟩) hbw⟩

/-- Reachability from `some u` in a founder-augmented digraph projects to `domainDigraph`. -/
theorem reflTransGen_some_of_founder {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {u : V} {w : Option V} (h : ReflTransGen D.Adj (some u) w) :
    ∃ v : V, w = some v ∧ ReflTransGen (domainDigraph D).Adj u v := by
  induction h with
  | refl => exact ⟨u, rfl, .refl⟩
  | @tail _ b _ hab ih =>
    obtain ⟨m, rfl, hum⟩ := ih
    cases b with
    | none => exact (hfounder (some m) hab).elim
    | some v => exact ⟨v, rfl, hum.tail hab⟩
/-- Reachability in `domainDigraph D` lifts along `Option.some` to `D`. -/
theorem reflTransGen_some_lift {D : Digraph (Option V)} {u v : V}
    (h : ReflTransGen (domainDigraph D).Adj u v) : ReflTransGen D.Adj (some u) (some v) := by
  induction h with | refl => exact .refl | tail _ hab ih => exact ih.tail hab
private lemma mem_ancestorSet_founder_some_iff {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V} {u : V} :
    some u ∈ D.ancestorSet (Option.some '' Y ∪ {none} ∪ Option.some '' (Z ∪ X)) ↔
      u ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) := by
  rw [mem_ancestorSet_iff, mem_ancestorSet_iff]; constructor
  · rintro ⟨w, hw, huw⟩; obtain ⟨v, rfl, huv⟩ := reflTransGen_some_of_founder hfounder huw
    refine ⟨v, ?_, huv⟩; rcases hw with (⟨y, hy, hy_eq⟩ | hnone) | ⟨t, htZX, ht_eq⟩
    · exact .inl (.inr (Option.some.inj hy_eq ▸ hy))
    · exact (Option.some_ne_none v (Set.mem_singleton_iff.mp hnone)).elim
    · exact (Option.some.inj ht_eq ▸ htZX).elim .inr (.inl ∘ .inl)
  · rintro ⟨v, hv, huv⟩; refine ⟨some v, ?_, reflTransGen_some_lift huv⟩
    rcases hv with (hvX | hvY) | hvZ
    exacts [.inr ⟨v, .inr hvX, rfl⟩, .inl (.inl ⟨v, hvY, rfl⟩), .inr ⟨v, .inl hvZ, rfl⟩]
private lemma lift_moralWalk_avoiding_founder {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V} :
    let U := D.ancestorSet (Option.some '' Y ∪ {none} ∪ Option.some '' (Z ∪ X))
    let U₀ := ((domainDigraph D).deleteOutEdges X).ancestorSet (X ∪ Y ∪ Z)
    ∀ {a b : U} (q : (D.induce U).moralGraph.Walk a b),
      (∀ w ∈ q.support, w.1 ≠ none ∧ ∀ x ∈ X, w.1 ≠ some x) →
      ∃ (ha₀ : ∃ u : V, a.1 = some u ∧ u ∈ U₀) (hb₀ : ∃ v : V, b.1 = some v ∧ v ∈ U₀)
        (r : (((domainDigraph D).deleteOutEdges X).induce U₀).moralGraph.Walk
          ⟨ha₀.choose, ha₀.choose_spec.2⟩ ⟨hb₀.choose, hb₀.choose_spec.2⟩),
        ∀ z ∈ r.support, ⟨some z.1, (mem_ancestorSet_founder_some_iff hfounder).mpr
          ((ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y Z) ▸ z.2)⟩ ∈
          q.support := by
  intro U U₀; have hU₀_eq := ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y Z
  intro a b q hno; induction q with
  | nil =>
    rename_i a₀; rcases a₀ with ⟨_ | u, haU⟩
    · exact ((hno _ (SimpleGraph.Walk.start_mem_support .nil)).1 rfl).elim
    · have huU₀ : u ∈ U₀ := by
        dsimp [U₀]; rw [hU₀_eq]; exact (mem_ancestorSet_founder_some_iff hfounder).mp haU
      have ha₀ : ∃ u' : V, (some u : Option V) = some u' ∧ u' ∈ U₀ := ⟨u, rfl, huU₀⟩
      refine ⟨ha₀, ha₀, .nil, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
      convert SimpleGraph.Walk.start_mem_support .nil using 1
      exact Subtype.ext (congrArg some (Option.some.inj ha₀.choose_spec.1.symm))
  | @cons a₀ m₀ _ hadj rest ih =>
    have ha_supp := hno a₀ (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨hm₀, hb₀, r_tail, hr_tail⟩ := ih fun w hw ↦ hno w (List.mem_cons_of_mem a₀ hw)
    rcases a₀ with ⟨_ | u, haU⟩
    · exact (ha_supp.1 rfl).elim
    · have huU₀ : u ∈ U₀ := by
        dsimp [U₀]; rw [hU₀_eq]; exact (mem_ancestorSet_founder_some_iff hfounder).mp haU
      have ha₀ : ∃ u' : V, (some u : Option V) = some u' ∧ u' ∈ U₀ := ⟨u, rfl, huU₀⟩
      have hcu : ha₀.choose = u := Option.some.inj ha₀.choose_spec.1.symm
      let m := hm₀.choose; have hm_eq : m₀.1 = some m := hm₀.choose_spec.1
      have hu_notX : ha₀.choose ∉ X := fun hx ↦ ha_supp.2 _ hx (congrArg some hcu.symm)
      have hm_notX : m ∉ X := fun hx ↦ (hno m₀ (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)).2
          m hx hm_eq
      have hadj₀ : (((domainDigraph D).deleteOutEdges X).induce U₀).moralGraph.Adj
          ⟨ha₀.choose, ha₀.choose_spec.2⟩ ⟨m, hm₀.choose_spec.2⟩ := by
        rw [moralGraph_adj] at hadj ⊢
        refine ⟨fun heq ↦ hadj.1 (Subtype.ext (by
          change some u = m₀.1; rw [← hcu, hm_eq, Subtype.mk.inj heq])), ?_⟩
        rcases hadj.2 with h₁ | h₂ | ⟨⟨_ | w, hcU⟩, hc₁, hc₂⟩
        · have h₁' : D.Adj (some u) m₀.1 := (induce_adj (S := U)).mp h₁
          rw [← hcu, hm_eq] at h₁'; exact .inl ((induce_adj (S := U₀)).mpr ⟨hu_notX, h₁'⟩)
        · have h₂' : D.Adj m₀.1 (some u) := (induce_adj (S := U)).mp h₂
          rw [← hcu, hm_eq] at h₂'; exact .inr (.inl ((induce_adj (S := U₀)).mpr ⟨hm_notX, h₂'⟩))
        · exact (hfounder _ ((induce_adj (S := U)).mp hc₁)).elim
        · have hc₁' : D.Adj (some u) (some w) := (induce_adj (S := U)).mp hc₁
          have hc₂' : D.Adj m₀.1 (some w) := (induce_adj (S := U)).mp hc₂
          rw [← hcu] at hc₁'; rw [hm_eq] at hc₂'
          have hwU₀ : w ∈ U₀ := by
            dsimp [U₀]; rw [hU₀_eq]; exact (mem_ancestorSet_founder_some_iff hfounder).mp hcU
          exact .inr (.inr ⟨⟨w, hwU₀⟩,
            (induce_adj (S := U₀)).mpr ⟨hu_notX, hc₁'⟩, (induce_adj (S := U₀)).mpr ⟨hm_notX, hc₂'⟩⟩)
      refine ⟨ha₀, hb₀, SimpleGraph.Walk.cons hadj₀ r_tail, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz; rcases hz with rfl | hz'
      · convert SimpleGraph.Walk.start_mem_support _ using 1; exact Subtype.ext (congrArg some hcu)
      · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hr_tail z hz')
private lemma getVert_mem_support_of_exists {W : Type*} {G : SimpleGraph W} {a b v : W}
    {w : G.Walk a b} (hv : v ∈ w.support) : ∃ j ≤ w.length, w.getVert j = v := by
  induction w with
  | nil => exact ⟨0, le_rfl, (List.mem_singleton.mp hv).symm⟩
  | @cons _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hv'; exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩
private lemma drop_support_subset {W : Type*} {G : SimpleGraph W} {a b : W}
    (w : G.Walk a b) (k : ℕ) : ∀ v ∈ (w.drop k).support, v ∈ w.support := fun _ hv ↦ by
  obtain ⟨j, _, rfl⟩ := getVert_mem_support_of_exists hv
  rw [SimpleGraph.Walk.drop_getVert]; exact w.getVert_mem_support (k + j)
private lemma exists_last_getVert_of_start_of_not_end {W : Type*} {G : SimpleGraph W}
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
  obtain ⟨r, hr, rfl⟩ := getVert_mem_support_of_exists hv
  rw [SimpleGraph.Walk.drop_length] at hr; rw [SimpleGraph.Walk.drop_getVert] at hPv
  exact Nat.find_min hex (m := w.length - (i + 1 + r)) (by omega)
    ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self (by omega : i + 1 + r ≤ w.length)]⟩
private lemma push_moralWalk_to_founder {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V} :
    let U := D.ancestorSet (Option.some '' Y ∪ {none} ∪ Option.some '' (Z ∪ X))
    let U₀ := ((domainDigraph D).deleteOutEdges X).ancestorSet (X ∪ Y ∪ Z)
    ∀ {a b : U₀} (r : (((domainDigraph D).deleteOutEdges X).induce U₀).moralGraph.Walk a b),
      ∃ q : (D.induce U).moralGraph.Walk ⟨some a.1, (mem_ancestorSet_founder_some_iff hfounder).mpr
          ((ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y Z) ▸ a.2)⟩
        ⟨some b.1, (mem_ancestorSet_founder_some_iff hfounder).mpr
          ((ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y Z) ▸ b.2)⟩,
        ∀ w ∈ q.support, ∃ z ∈ r.support, w.1 = some z.1 := by
  intro U U₀ a b r
  have hU₀_eq := ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y Z
  obtain ⟨q, hq⟩ := map_walk_support
    (fun z : U₀ ↦ (⟨some z.1, (mem_ancestorSet_founder_some_iff hfounder).mpr (hU₀_eq ▸ z.2)⟩ : U))
    (fun x y hadj ↦ by
      rw [moralGraph_adj] at hadj ⊢
      refine ⟨fun heq ↦ hadj.1 (Subtype.ext (Option.some.inj (Subtype.mk.inj heq))), ?_⟩
      rcases hadj.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
      · exact .inl (induce_adj.mpr (induce_adj.mp h₁).2)
      · exact .inr (.inl (induce_adj.mpr (induce_adj.mp h₂).2))
      · exact .inr (.inr ⟨⟨some c.1, (mem_ancestorSet_founder_some_iff hfounder).mpr
            (hU₀_eq ▸ c.2)⟩,
          induce_adj.mpr (induce_adj.mp hc₁).2, induce_adj.mpr (induce_adj.mp hc₂).2⟩)) r
  exact ⟨q, fun w hw ↦ let ⟨z, hz, hzw⟩ := hq w hw; ⟨z, hz, (Subtype.mk.inj hzw).symm⟩⟩
private lemma union_sdiff_self_eq (X Y Z : Set V) : X ∪ Y ∪ (Z \ X) = X ∪ Y ∪ Z := by
  ext; simp; tauto
/-- **Sufficiency of outgoing-arc surgery for founder moral separation (`Z \ X` form)**: if `none`
has no incoming arcs in `D` and every child of `none` in
`(domainDigraph D).ancestorSet (X ∪ Y ∪ Z)` lies in `X`,
`((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y (Z \ X)` implies
`D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X))`. -/
theorem isMoralSeparated_founder_of_deleteOutEdges_sdiff {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} ⊆ X)
    (hsep : ((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y (Z \ X)) :
    D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) := by
  classical
  have hZX : (Z \ X) ∪ X = Z ∪ X := Set.sdiff_union_self
  have hXYZ : X ∪ Y ∪ (Z \ X) = X ∪ Y ∪ Z := union_sdiff_self_eq X Y Z
  rw [← hZX, isMoralSeparated_iff]; rintro _ ⟨y, hyY, rfl⟩ _ rfl hyU hnoneU p; by_contra! hp_avoid
  let U := D.ancestorSet (Option.some '' Y ∪ {none} ∪ Option.some '' ((Z \ X) ∪ X))
  let U₀ := ((domainDigraph D).deleteOutEdges X).ancestorSet (X ∪ Y ∪ (Z \ X))
  have hU₀_eq := ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y (Z \ X)
  let q : (D.induce U).moralGraph.Walk ⟨none, hnoneU⟩ ⟨some y, hyU⟩ := p.reverse
  have hq_notZX : ∀ w ∈ q.support, w.1 ∉ Option.some '' ((Z \ X) ∪ X) := fun w hw ↦ by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw; exact hp_avoid w hw
  obtain ⟨i, hilt, hi_none, htail_not_none⟩ :=
    exists_last_getVert_of_start_of_not_end q (fun w : U ↦ w.1 = none) rfl (Option.some_ne_none y)
  obtain ⟨hu₀, hb₀, r_tail, hr_tail⟩ := lift_moralWalk_avoiding_founder hfounder
    (X := X) (Y := Y) (Z := Z \ X) (q.drop (i + 1)) fun w hw ↦ ⟨htail_not_none w hw,
      fun x hx heq ↦ hq_notZX w (drop_support_subset q (i + 1) w hw) ⟨x, .inr hx, heq.symm⟩⟩
  let u := hu₀.choose; have huU₀ : u ∈ U₀ := hu₀.choose_spec.2
  have hu_eq : (q.getVert (i + 1)).1 = some u := by
    have hst : (q.drop (i + 1)).getVert 0 = q.getVert (i + 1) := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_zero]
    rw [SimpleGraph.Walk.getVert_zero] at hst; exact hst ▸ hu₀.choose_spec.1
  have hu_notX : u ∉ X := fun hx ↦
    hq_notZX (q.getVert (i + 1)) (q.getVert_mem_support (i + 1)) ⟨u, .inr hx, hu_eq.symm⟩
  have hb_eq : hb₀.choose = y := Option.some.inj hb₀.choose_spec.1.symm
  rcases ((moralGraph_adj _ _ _).mp (q.adj_getVert_succ hilt)).2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
  · have h₁' := induce_adj.mp h₁; rw [hi_none, hu_eq] at h₁'
    exact hu_notX (hch ⟨hXYZ ▸ hU₀_eq ▸ huU₀, h₁'⟩)
  · have h₂' := induce_adj.mp h₂; rw [hi_none] at h₂'; exact hfounder _ h₂'
  · have hc₁' := induce_adj.mp hc₁; have hc₂' := induce_adj.mp hc₂
    rw [hi_none] at hc₁'; rw [hu_eq] at hc₂'
    cases hc_val : c.1 with
    | none => rw [hc_val] at hc₁'; exact hfounder _ hc₁'
    | some x =>
      rw [hc_val] at hc₁' hc₂'
      have hx_anc := (mem_ancestorSet_founder_some_iff hfounder).mp (hc_val ▸ c.2)
      have hxX : x ∈ X := hch ⟨hXYZ ▸ hx_anc, hc₁'⟩
      have hxU₀ : x ∈ U₀ := by dsimp [U₀]; rw [hU₀_eq]; exact hx_anc
      have hmadj₀ : (((domainDigraph D).deleteOutEdges X).induce U₀).moralGraph.Adj
          ⟨x, hxU₀⟩ ⟨u, huU₀⟩ := (moralGraph_adj _ _ _).mpr
        ⟨fun heq ↦ hu_notX (Subtype.mk.inj heq ▸ hxX),
          .inr (.inl ((induce_adj (S := U₀)).mpr ⟨hu_notX, hc₂'⟩))⟩
      obtain ⟨z, hz_supp, hzZ⟩ := isMoralSeparated_iff.mp hsep hxX hyY hxU₀
        (hb_eq ▸ hb₀.choose_spec.2)
        ((SimpleGraph.Walk.cons hmadj₀ r_tail).copy rfl (Subtype.ext hb_eq))
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hz_supp
      exact hz_supp.elim (fun h ↦ hzZ.2 (h ▸ hxX)) fun hz_tail ↦
        hq_notZX _ (drop_support_subset q (i + 1) _ (hr_tail z hz_tail)) ⟨z.1, .inl hzZ, rfl⟩
/-- **Sufficiency of outgoing-arc surgery for founder moral separation**: when `none` is a founder,
every child of `none` in `(domainDigraph D).ancestorSet (X ∪ Y ∪ Z)` lies in `X`, and
`Disjoint X Z`, `((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y Z` implies
`D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X))`. -/
theorem isMoralSeparated_founder_of_deleteOutEdges {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} ⊆ X)
    (hXZ : Disjoint X Z) (hsep : ((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y Z) :
    D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) :=
  isMoralSeparated_founder_of_deleteOutEdges_sdiff hfounder hch
    ((sdiff_eq_left.mpr hXZ.symm).symm ▸ hsep)
/-- **Founder-to-outgoing-surgery moral separation equivalence (`Z \ X` form)**: if `none` is a
founder, its children in `(domainDigraph D).ancestorSet (X ∪ Y ∪ Z)` equal `X`, and `Disjoint X Y`,
then `D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X))` iff
`((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y (Z \ X)`. -/
theorem isMoralSeparated_founder_iff_deleteOutEdges_sdiff {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} = X)
    (hXY : Disjoint X Y) : D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) ↔
      ((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y (Z \ X) := by
  refine ⟨fun hsep ↦ ?_, isMoralSeparated_founder_of_deleteOutEdges_sdiff hfounder hch.le⟩
  classical
  have hZX : (Z \ X) ∪ X = Z ∪ X := Set.sdiff_union_self
  have hXYZ : X ∪ Y ∪ (Z \ X) = X ∪ Y ∪ Z := union_sdiff_self_eq X Y Z
  rw [← hZX] at hsep; rw [isMoralSeparated_iff]
  intro x₀ hx₀ y₀ hy₀ hx₀U₀ hy₀U₀ w; by_contra! hw_avoid
  let U := D.ancestorSet (Option.some '' Y ∪ {none} ∪ Option.some '' ((Z \ X) ∪ X))
  let U₀ := ((domainDigraph D).deleteOutEdges X).ancestorSet (X ∪ Y ∪ (Z \ X))
  have hU₀_eq := ancestorSet_deleteOutEdges_union_self (domainDigraph D) X Y (Z \ X)
  obtain ⟨i, hilt, hiX, htail_notX⟩ := exists_last_getVert_of_start_of_not_end w
    (fun v : U₀ ↦ v.1 ∈ X) hx₀ (Set.disjoint_right.mp hXY hy₀)
  let x := (w.getVert i).1
  have hx_mem_ch : x ∈ {v ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some v)} :=
    hch.symm ▸ hiX
  have hux : D.Adj (some (w.getVert (i + 1)).1) (some x) := by
    rcases ((moralGraph_adj _ _ _).mp (w.adj_getVert_succ hilt)).2 with h₁ | h₂ | ⟨_, hc₁, _⟩
    exacts [(((induce_adj (S := U₀)).mp h₁).1 hiX).elim, ((induce_adj (S := U₀)).mp h₂).2,
      (((induce_adj (S := U₀)).mp hc₁).1 hiX).elim]
  have hnoneU : none ∈ U := D.subset_ancestorSet _ (.inl (.inr rfl))
  have hxU : some x ∈ U := (mem_ancestorSet_founder_some_iff hfounder).mpr (hXYZ.symm ▸ hx_mem_ch.1)
  obtain ⟨q_tail, hq_tail⟩ := push_moralWalk_to_founder hfounder
    (X := X) (Y := Y) (Z := Z \ X) (w.drop (i + 1))
  have hst_eq : (w.drop (i + 1)).getVert 0 = w.getVert (i + 1) := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_zero]
  rw [SimpleGraph.Walk.getVert_zero] at hst_eq
  have huU : some (w.getVert (i + 1)).1 ∈ U :=
    (mem_ancestorSet_founder_some_iff hfounder).mpr (hU₀_eq ▸ (w.getVert (i + 1)).2)
  have hmadj_none : (D.induce U).moralGraph.Adj ⟨none, hnoneU⟩ ⟨some (w.getVert (i + 1)).1, huU⟩ :=
    (moralGraph_adj _ _ _).mpr ⟨fun h ↦ Option.some_ne_none _ (Subtype.mk.inj h).symm,
      .inr (.inr ⟨⟨some x, hxU⟩, (induce_adj (S := U)).mpr hx_mem_ch.2,
        (induce_adj (S := U)).mpr hux⟩)⟩
  have hy₀U : some y₀ ∈ U := (mem_ancestorSet_founder_some_iff hfounder).mpr (hU₀_eq ▸ hy₀U₀)
  obtain ⟨v, hv_supp, hvZX⟩ := isMoralSeparated_iff.mp hsep ⟨y₀, hy₀, rfl⟩ rfl hy₀U hnoneU
    (SimpleGraph.Walk.cons hmadj_none (q_tail.copy
      (Subtype.ext (congrArg Option.some (Subtype.mk.inj hst_eq))) rfl)).reverse
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons,
    List.mem_cons] at hv_supp
  rcases hv_supp with rfl | hv_tail
  · obtain ⟨_, _, hnone_eq⟩ := hvZX; exact Option.some_ne_none _ hnone_eq
  · rw [SimpleGraph.Walk.support_copy] at hv_tail
    obtain ⟨z, hz_drop, hvz⟩ := hq_tail v hv_tail; obtain ⟨t, htZX, htv⟩ := hvZX
    cases Option.some.inj (htv.trans hvz)
    exact htZX.elim (hw_avoid z (drop_support_subset w (i + 1) z hz_drop)) (htail_notX z hz_drop)
/-- **Founder-to-outgoing-surgery moral separation equivalence**: under `hfounder`, `hch`,
`Disjoint X Y`, and `Disjoint X Z`, `Option.some '' (Z ∪ X)` separates `Option.some '' Y` from
`{none}` in `D` iff `Z` separates `X` from `Y` in `(domainDigraph D).deleteOutEdges X`. -/
theorem isMoralSeparated_founder_iff_deleteOutEdges {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} = X)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) ↔
      ((domainDigraph D).deleteOutEdges X).IsMoralSeparated X Y Z := by
  rw [isMoralSeparated_founder_iff_deleteOutEdges_sdiff hfounder hch hXY,
    sdiff_eq_left.mpr hXZ.symm]
/-- **$d$-separation form of the founder-to-outgoing-surgery equivalence**. -/
theorem isDSeparated_founder_iff_deleteOutEdges {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} = X)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    D.IsDSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) ↔
      ((domainDigraph D).deleteOutEdges X).IsDSeparated X Y Z := by
  rw [D.isDSeparated_iff_isMoralSeparated,
    isMoralSeparated_founder_iff_deleteOutEdges hfounder hch hXY hXZ,
    ((domainDigraph D).deleteOutEdges X).isDSeparated_iff_isMoralSeparated]
/-- **Back-door equivalence for simple stability**: when `none` is a founder in `D`, its children
in `(domainDigraph D).ancestorSet (X ∪ Y ∪ Z)` equal `X`, `Disjoint X Y`, and `Z` contains no
descendants of `X` in `(domainDigraph D)`, `D.IsMoralSeparated (Option.some '' Y) {none}
(Option.some '' (Z ∪ X))` iff `(domainDigraph D).IsBackDoorSet X Y Z`. -/
theorem isMoralSeparated_founder_iff_isBackDoorSet {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) {X Y Z : Set V}
    (hch : {x ∈ (domainDigraph D).ancestorSet (X ∪ Y ∪ Z) | D.Adj none (some x)} = X)
    (hXY : Disjoint X Y) (hnd : Disjoint Z ((domainDigraph D).descendantSet X)) :
    D.IsMoralSeparated (Option.some '' Y) {none} (Option.some '' (Z ∪ X)) ↔
      (domainDigraph D).IsBackDoorSet X Y Z := by
  have hXZ : Disjoint X Z := (hnd.mono_right ((domainDigraph D).subset_descendantSet X)).symm
  rw [isBackDoorSet_iff, ((domainDigraph D).deleteOutEdges X).isDSeparated_iff_isMoralSeparated,
    isMoralSeparated_founder_iff_deleteOutEdges hfounder hch hXY hXZ]
  exact ⟨fun h ↦ ⟨hnd, h⟩, fun h ↦ h.2⟩
/-- If `none` has no incoming arcs in `D` and `(domainDigraph D)` is acyclic, then `D` is
acyclic. -/
theorem isAcyclic_of_domainDigraph_of_founder {D : Digraph (Option V)}
    (hfounder : ∀ w, ¬ D.Adj w none) (hD₀ : (domainDigraph D).IsAcyclic) : D.IsAcyclic := by
  rw [isAcyclic_iff]
  rintro (_ | u) hcyc
  · obtain ⟨w, hadj, hrest⟩ := TransGen.head'_iff.mp hcyc
    cases w with
    | none => exact hfounder none hadj
    | some u =>
      obtain ⟨_, hnone_eq, _⟩ := reflTransGen_some_of_founder hfounder hrest
      exact Option.some_ne_none _ hnone_eq.symm
  · obtain ⟨w, hadj, hrest⟩ := TransGen.head'_iff.mp hcyc
    cases w with
    | none => exact hfounder (some u) hadj
    | some v =>
      obtain ⟨u', heq, hv_u'⟩ := reflTransGen_some_of_founder hfounder hrest
      cases Option.some.inj heq
      exact hD₀.not_transGen_self u (TransGen.head' hadj hv_u')
end FounderSurgery
/-! ### 3. Manipulated Influence Diagrams and Robins's Variant -/
section ManipulatedInfluenceDiagram
variable {V : Type*}
/-- Stage-`i` manipulated influence diagram $\mathcal{D}_i$ on `Option V` (`0 ≤ i ≤ N + 1`),
with founder regime node `none`, observational parents `paO`, and interventional parents `paE`. -/
def manipulatedID {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V) (paO paE : Fin N → Set V)
    (i : ℕ) : Digraph (Option V) where
  Adj
    | _, none => False
    | none, some v => ∃ j : Fin N, v = actNode j ∧ j.1 + 1 = i
    | some u, some v => (v ∉ Set.range actNode ∧ D₀.Adj u v) ∨ ∃ j : Fin N, v = actNode j ∧
        ((j.1 + 1 < i ∧ u ∈ paO j) ∨ (j.1 + 1 = i ∧ D₀.Adj u v) ∨ (i < j.1 + 1 ∧ u ∈ paE j))
lemma manipulatedID_def {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V) (paO paE : Fin N → Set V)
    (i : ℕ) : manipulatedID D₀ actNode paO paE i = ⟨fun
        | _, none => False
        | none, some v => ∃ j : Fin N, v = actNode j ∧ j.1 + 1 = i
        | some u, some v => (v ∉ Set.range actNode ∧ D₀.Adj u v) ∨ ∃ j : Fin N, v = actNode j ∧
            ((j.1 + 1 < i ∧ u ∈ paO j) ∨ (j.1 + 1 = i ∧ D₀.Adj u v) ∨
              (i < j.1 + 1 ∧ u ∈ paE j))⟩ := rfl
@[simp] theorem not_manipulatedID_adj_none {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (i : ℕ) (w : Option V) :
    ¬ (manipulatedID D₀ actNode paO paE i).Adj w none := id
@[simp, grind =] theorem manipulatedID_adj_none_some {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (i : ℕ) (v : V) :
    (manipulatedID D₀ actNode paO paE i).Adj none (some v) ↔
      ∃ j : Fin N, v = actNode j ∧ j.1 + 1 = i := .rfl
@[simp, grind =] theorem manipulatedID_adj_some_some {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (i : ℕ) (u v : V) :
    (manipulatedID D₀ actNode paO paE i).Adj (some u) (some v) ↔
      (v ∉ Set.range actNode ∧ D₀.Adj u v) ∨ ∃ j : Fin N, v = actNode j ∧
        ((j.1 + 1 < i ∧ u ∈ paO j) ∨ (j.1 + 1 = i ∧ D₀.Adj u v) ∨ (i < j.1 + 1 ∧ u ∈ paE j)) := .rfl
/-- Spanning subdigraph bound: when `paO j, paE j ⊆ D₀.inNeighborSet (actNode j)`, the domain
subdigraph of `manipulatedID D₀ actNode paO paE i` is contained in `D₀`. -/
theorem domainDigraph_manipulatedID_le {N : ℕ} {D₀ : Digraph V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} (hpaO : ∀ j, paO j ⊆ D₀.inNeighborSet (actNode j))
    (hpaE : ∀ j, paE j ⊆ D₀.inNeighborSet (actNode j)) (i : ℕ) :
    (domainDigraph (manipulatedID D₀ actNode paO paE i)) ≤ D₀ := by
  intro u v huv; rw [domainDigraph_adj, manipulatedID_adj_some_some] at huv
  rcases huv with ⟨_, huv⟩ | ⟨j, rfl, ⟨_, huO⟩ | ⟨_, huv⟩ | ⟨_, huE⟩⟩
  exacts [huv, mem_inNeighborSet_iff.mp (hpaO j huO), huv, mem_inNeighborSet_iff.mp (hpaE j huE)]
/-- Acyclicity preservation for `manipulatedID`. -/
theorem isAcyclic_manipulatedID {N : ℕ} {D₀ : Digraph V} (hD₀ : D₀.IsAcyclic)
    {actNode : Fin N → V} {paO paE : Fin N → Set V}
    (hpaO : ∀ j, paO j ⊆ D₀.inNeighborSet (actNode j))
    (hpaE : ∀ j, paE j ⊆ D₀.inNeighborSet (actNode j)) (i : ℕ) :
    (manipulatedID D₀ actNode paO paE i).IsAcyclic :=
  isAcyclic_of_domainDigraph_of_founder (not_manipulatedID_adj_none D₀ actNode paO paE i)
    (hD₀.anti (domainDigraph_manipulatedID_le hpaO hpaE i))
/-- Robins's variant digraph $\mathcal{D}_{k+1}'$ on domain vertices `V`. -/
def robinsVariantDigraph {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V) (paO paE : Fin N → Set V)
    (k : Fin N) : Digraph V :=
  (domainDigraph (manipulatedID D₀ actNode paO paE (k.1 + 1))).deleteOutEdges {actNode k}
lemma robinsVariantDigraph_def {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (k : Fin N) : robinsVariantDigraph D₀ actNode paO paE k =
      (domainDigraph (manipulatedID D₀ actNode paO paE (k.1 + 1))).deleteOutEdges {actNode k} :=
  rfl
@[simp, grind =] theorem robinsVariantDigraph_adj {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (k : Fin N) (u v : V) :
    (robinsVariantDigraph D₀ actNode paO paE k).Adj u v ↔
      u ≠ actNode k ∧ (manipulatedID D₀ actNode paO paE (k.1 + 1)).Adj (some u) (some v) := by
  rw [robinsVariantDigraph_def, deleteOutEdges_adj, Set.mem_singleton_iff, domainDigraph_adj]
/-- Acyclicity preservation for `robinsVariantDigraph`. -/
theorem isAcyclic_robinsVariantDigraph {N : ℕ} {D₀ : Digraph V} (hD₀ : D₀.IsAcyclic)
    {actNode : Fin N → V} {paO paE : Fin N → Set V}
    (hpaO : ∀ j, paO j ⊆ D₀.inNeighborSet (actNode j))
    (hpaE : ∀ j, paE j ⊆ D₀.inNeighborSet (actNode j)) (k : Fin N) :
    (robinsVariantDigraph D₀ actNode paO paE k).IsAcyclic :=
  (hD₀.anti (domainDigraph_manipulatedID_le hpaO hpaE (k.1 + 1))).deleteOutEdges _
/-- **Robins's equivalence (`Lbar \ {actNode k}` form)**: for injective `actNode` and
`yNode ≠ actNode k`, separating `{some yNode}` from `{none}` by
`Option.some '' (Lbar ∪ {actNode j | j ≤ k})` in `manipulatedID D₀ actNode paO paE (k.1 + 1)`
iff separating `{actNode k}` from `{yNode}` by `(Lbar \ {actNode k}) ∪ {actNode j | j < k}` in
`robinsVariantDigraph D₀ actNode paO paE k`. -/
theorem isMoralSeparated_manipulatedID_iff_robinsVariantDigraph_sdiff {N : ℕ} (D₀ : Digraph V)
    {actNode : Fin N → V} (hinj : Injective actNode) (paO paE : Fin N → Set V) (k : Fin N)
    {yNode : V} (hy : yNode ≠ actNode k) (Lbar : Set V) :
    (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
        (Option.some '' (Lbar ∪ {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) ↔
      (robinsVariantDigraph D₀ actNode paO paE k).IsMoralSeparated {actNode k} {yNode}
        ((Lbar \ {actNode k}) ∪ {v | ∃ j : Fin N, j < k ∧ actNode j = v}) := by
  let Z : Set V := Lbar ∪ {v | ∃ j : Fin N, j < k ∧ actNode j = v}
  have hZ_union : Z ∪ {actNode k} = Lbar ∪ {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v} := by
    ext v; simp only [Z, Set.mem_union, Set.mem_ofPred, Set.mem_singleton_iff]; constructor
    · rintro ((hvL | ⟨j, hjk, rfl⟩) | rfl)
      exacts [.inl hvL, .inr ⟨j, hjk.le, rfl⟩, .inr ⟨k, le_rfl, rfl⟩]
    · rintro (hvL | ⟨j, hjk, rfl⟩)
      · exact .inl (.inl hvL)
      · exact (lt_or_eq_of_le hjk).elim (fun h ↦ .inl (.inr ⟨j, h, rfl⟩)) (fun h ↦ .inr (h ▸ rfl))
  have hZ_sdiff : Z \ {actNode k} =
      (Lbar \ {actNode k}) ∪ {v | ∃ j : Fin N, j < k ∧ actNode j = v} := by
    ext v; simp only [Z, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hne⟩ ↦ h.elim (fun hv ↦ .inl ⟨hv, hne⟩) .inr, fun h ↦ ?_⟩
    rcases h with ⟨hvL, hne⟩ | ⟨j, hjk, rfl⟩
    exacts [⟨.inl hvL, hne⟩, ⟨.inr ⟨j, hjk, rfl⟩, fun heq ↦ hjk.ne (hinj heq)⟩]
  have hch : {x ∈ (domainDigraph (manipulatedID D₀ actNode paO paE (k.1 + 1))).ancestorSet
      ({actNode k} ∪ {yNode} ∪ Z) |
      (manipulatedID D₀ actNode paO paE (k.1 + 1)).Adj none (some x)} = {actNode k} := by
    ext x; simp only [Set.mem_ofPred, manipulatedID_adj_none_some, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, j, hj_eq, hi_eq⟩ ↦ hj_eq.trans (congrArg actNode (Fin.ext (Nat.succ.inj hi_eq))),
      fun h ↦ ⟨h ▸ subset_ancestorSet _ _ (.inl (.inl rfl)), k, h, rfl⟩⟩
  rw [← hZ_union, ← hZ_sdiff, robinsVariantDigraph_def]
  exact isMoralSeparated_founder_iff_deleteOutEdges_sdiff
    (not_manipulatedID_adj_none D₀ actNode paO paE (k.1 + 1)) hch
    (Set.disjoint_singleton.mpr hy.symm)
/-- **Robins's graphical check equivalence**: for injective `actNode`, `yNode ≠ actNode k`, and
`actNode k ∉ Lbar`, separating `{some yNode}` from `{none}` by
`Option.some '' (Lbar ∪ {actNode j | j ≤ k})` in `manipulatedID D₀ actNode paO paE (k.1 + 1)` iff
separating `{actNode k}` from `{yNode}` by `Lbar ∪ {actNode j | j < k}` in
`robinsVariantDigraph D₀ actNode paO paE k`. -/
theorem isMoralSeparated_manipulatedID_iff_robinsVariantDigraph {N : ℕ} (D₀ : Digraph V)
    {actNode : Fin N → V} (hinj : Injective actNode) (paO paE : Fin N → Set V) (k : Fin N)
    {yNode : V} (hy : yNode ≠ actNode k) {Lbar : Set V} (hkL : actNode k ∉ Lbar) :
    (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
        (Option.some '' (Lbar ∪ {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) ↔
      (robinsVariantDigraph D₀ actNode paO paE k).IsMoralSeparated
        {actNode k} {yNode} (Lbar ∪ {v | ∃ j : Fin N, j < k ∧ actNode j = v}) := by
  have hsdiff : Lbar \ {actNode k} = Lbar :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hkL)
  rw [isMoralSeparated_manipulatedID_iff_robinsVariantDigraph_sdiff D₀ hinj paO paE k hy Lbar,
    hsdiff]
end ManipulatedInfluenceDiagram

end Papers.arxiv_1010_3425
