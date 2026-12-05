module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Anita Das, Deepak
   Rajendraprasad, Nithin M. Varma, "Rainbow Connection Number and Connected Dominating Sets",
   arXiv:1010.2296 (v1), https://arxiv.org/abs/1010.2296, DOI: https://doi.org/10.1002/jgt.20643.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_2296.TwoWayDomination

import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Two-Way Two-Step Dominating Sets and Rainbow Connection Upper Bounds

This module formalizes two-way two-step dominating sets, connected two-way two-step dominating
sets, the edge-disjoint simple-path property outside $D$, the finite minimum-degree promotion
criterion for connected $2$-step dominating sets, and the $+6$ rainbow connection number upper
bound from Sections 2 and 3.2 of Chandran, Das, Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Two-way two-step dominating sets (`IsTwoWayTwoStepDominatingSet`,
   `IsConnectedTwoWayTwoStepDominatingSet`)**: $2$-step dominating sets containing
   every pendant vertex of $G$ such that every vertex in $N_G^2(D)$ has at least two distinct
   neighbors in $N_G^1(D)$, together with promotion from $1$-step two-way domination, isomorphism
   invariance, and promotion of (connected) $2$-step dominating sets on finite graphs satisfying
   $\delta(G) \ge 2$ and $|N_G(v) \cap N_G^2(D)| + 2 \le \delta(G)$ for every $v \in N_G^2(D)$.
2. **Edge-disjoint simple paths
   (`IsTwoWayTwoStepDominatingSet.exists_edgeDisjoint_paths_to_set`)**:
   every vertex $v \notin D$ admits two edge-disjoint simple paths in $G$ from $v$ into $D$.
3. **Connected two-way two-step domination bound**: for any connected two-way two-step dominating
   set $D$ of $G$, $\mathrm{rc}(G) \le \mathrm{rc}(G[D]) + 6$, proved by constructing an auxiliary
   graph on $N_G^1(D)$ recording direct edges and common $N_G^2(D)$-neighbors, applying
   `exists_isolated_and_bipartition`, and partitioning $N_G^2(D)$ according to mixed
   bipartition adjacency.
4. **Intended-domain benchmarks and separation witnesses**: on `cycleGraph 6`, exhibits $\{0, 1\}$
   as a connected $2$-step dominating set containing all pendant vertices that fails two-way
   two-step domination, and $\{0, 1, 2\}$ as a connected two-way two-step dominating set that is
   not a $1$-step dominating set and satisfies the $+6$ rainbow connection bound.

## Main declarations

- **Two-way two-step dominating sets**:
  `IsTwoWayTwoStepDominatingSet`,
  `IsConnectedTwoWayTwoStepDominatingSet`,
  `isConnectedTwoWayTwoStepDominatingSet_iff_isConnectedStepDominatingSet`,
  `isTwoWayTwoStepDominatingSet_univ`,
  `Connected.isConnectedTwoWayTwoStepDominatingSet_univ`,
  `IsTwoWayTwoStepDominatingSet.isStepDominatingSet`,
  `IsTwoWayTwoStepDominatingSet.pendantSet_subset`,
  `IsTwoWayTwoStepDominatingSet.not_isPendantVertex_of_notMem`,
  `IsTwoWayTwoStepDominatingSet.exists_two_adj_mem_stepNeighborSet_one`,
  `IsConnectedTwoWayTwoStepDominatingSet.isConnectedStepDominatingSet`,
  `IsConnectedTwoWayTwoStepDominatingSet.isTwoWayTwoStepDominatingSet`,
  `IsConnectedTwoWayTwoStepDominatingSet.connected`,
  `IsConnectedTwoWayTwoStepDominatingSet.nonempty`,
  `IsTwoWayDominatingSet.isTwoWayTwoStepDominatingSet`,
  `IsConnectedTwoWayDominatingSet.isConnectedTwoWayTwoStepDominatingSet`,
  `Iso.isTwoWayTwoStepDominatingSet_image_iff`,
  `Iso.isConnectedTwoWayTwoStepDominatingSet_image_iff`,
  `IsStepDominatingSet.isTwoWayTwoStepDominatingSet_of_two_le_minDegree`,
  `IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree`,
  `IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree'`.
- **Edge-disjoint simple paths**:
  `IsTwoWayTwoStepDominatingSet.exists_edgeDisjoint_paths_to_set`.
- **Rainbow connection bounds**:
  `IsConnectedTwoWayTwoStepDominatingSet.isKRainbowConnected_add_six`,
  `IsConnectedTwoWayTwoStepDominatingSet.rainbowConnectionNumber_le`,
  `IsConnectedTwoWayTwoStepDominatingSet.toNat_rainbowConnectionNumber_le`.
- **Benchmarks and separation witnesses**:
  `not_isTwoWayTwoStepDominatingSet_cycleGraph_six_pair`,
  `isConnectedTwoWayTwoStepDominatingSet_cycleGraph_six_triple`.

## Source correspondence

Corresponds to Sections 2, 3.2, and 3.3 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Section 2 (Definition 9, lines 231–233, two-way two-step dominating sets) and Section 3.3
  (line 344, Stage 2 degree termination criterion for Theorem 8): `IsTwoWayTwoStepDominatingSet`,
  `IsConnectedTwoWayTwoStepDominatingSet`,
  `IsTwoWayDominatingSet.isTwoWayTwoStepDominatingSet`,
  `IsConnectedTwoWayDominatingSet.isConnectedTwoWayTwoStepDominatingSet`,
  `IsStepDominatingSet.isTwoWayTwoStepDominatingSet_of_two_le_minDegree`,
  `IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree`,
  `IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree'`.
- Section 2 (Remark 4, lines 235–237, edge-disjoint paths remark):
  `IsTwoWayTwoStepDominatingSet.exists_edgeDisjoint_paths_to_set`.
- Theorem 7 and Section 3.2 (lines 239–244 and 292–312):
  `IsConnectedTwoWayTwoStepDominatingSet.isKRainbowConnected_add_six`,
  `IsConnectedTwoWayTwoStepDominatingSet.rainbowConnectionNumber_le`,
  `IsConnectedTwoWayTwoStepDominatingSet.toNat_rainbowConnectionNumber_le`.
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Two-Way Two-Step Dominating Sets -/

section TwoWayTwoStepDomination

variable {V W : Type*}

/-- A vertex set `D` is a **two-way two-step dominating set** of `G` if `D` $2$-step dominates
`G`, contains every pendant vertex of `G`, and every vertex in `G.stepNeighborSet 2 D` has at
least two distinct neighbors in `G.stepNeighborSet 1 D`. -/
def IsTwoWayTwoStepDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsStepDominatingSet 2 D ∧ pendantSet G ⊆ D ∧
    ∀ z ∈ G.stepNeighborSet 2 D,
      ∃ x₁ ∈ G.stepNeighborSet 1 D, ∃ x₂ ∈ G.stepNeighborSet 1 D,
        x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂

/-- A vertex set `D` is a **connected two-way two-step dominating set** of `G` if `G.induce D` is
connected and `D` is a two-way two-step dominating set of `G`. -/
def IsConnectedTwoWayTwoStepDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  (G.induce D).Connected ∧ IsTwoWayTwoStepDominatingSet G D

theorem isTwoWayTwoStepDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsTwoWayTwoStepDominatingSet G D =
      (G.IsStepDominatingSet 2 D ∧ pendantSet G ⊆ D ∧
        ∀ z ∈ G.stepNeighborSet 2 D,
          ∃ x₁ ∈ G.stepNeighborSet 1 D, ∃ x₂ ∈ G.stepNeighborSet 1 D,
            x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂) := rfl

@[grind =] theorem isTwoWayTwoStepDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    IsTwoWayTwoStepDominatingSet G D ↔
      G.IsStepDominatingSet 2 D ∧ pendantSet G ⊆ D ∧
        ∀ z ∈ G.stepNeighborSet 2 D,
          ∃ x₁ ∈ G.stepNeighborSet 1 D, ∃ x₂ ∈ G.stepNeighborSet 1 D,
            x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂ := Iff.rfl

theorem isConnectedTwoWayTwoStepDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsConnectedTwoWayTwoStepDominatingSet G D =
      ((G.induce D).Connected ∧ IsTwoWayTwoStepDominatingSet G D) := rfl

@[grind =] theorem isConnectedTwoWayTwoStepDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    IsConnectedTwoWayTwoStepDominatingSet G D ↔
      (G.induce D).Connected ∧ IsTwoWayTwoStepDominatingSet G D := Iff.rfl

/-- Characterization of `IsConnectedTwoWayTwoStepDominatingSet` in terms of
`SimpleGraph.IsConnectedStepDominatingSet 2` together with pendant containment and two-neighbor
attachment from $N_G^2(D)$ into $N_G^1(D)$. -/
theorem isConnectedTwoWayTwoStepDominatingSet_iff_isConnectedStepDominatingSet
    {G : SimpleGraph V} {D : Set V} :
    IsConnectedTwoWayTwoStepDominatingSet G D ↔
      G.IsConnectedStepDominatingSet 2 D ∧ pendantSet G ⊆ D ∧
        ∀ z ∈ G.stepNeighborSet 2 D,
          ∃ x₁ ∈ G.stepNeighborSet 1 D, ∃ x₂ ∈ G.stepNeighborSet 1 D,
            x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂ := by
  rw [isConnectedTwoWayTwoStepDominatingSet_iff, isTwoWayTwoStepDominatingSet_iff,
    isConnectedStepDominatingSet_iff, and_assoc]

@[simp] theorem isTwoWayTwoStepDominatingSet_univ (G : SimpleGraph V) :
    IsTwoWayTwoStepDominatingSet G Set.univ :=
  ⟨G.isStepDominatingSet_univ 2, Set.subset_univ _, fun _ hz ↦ by simp [mem_stepNeighborSet] at hz⟩

/-- Every two-way two-step dominating set is a $2$-step dominating set. -/
theorem IsTwoWayTwoStepDominatingSet.isStepDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayTwoStepDominatingSet G D) : G.IsStepDominatingSet 2 D := hD.1

/-- Every two-way two-step dominating set contains all pendant vertices of `G`. -/
theorem IsTwoWayTwoStepDominatingSet.pendantSet_subset {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayTwoStepDominatingSet G D) : pendantSet G ⊆ D := hD.2.1

/-- No vertex outside a two-way two-step dominating set is pendant in `G`. -/
theorem IsTwoWayTwoStepDominatingSet.not_isPendantVertex_of_notMem {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayTwoStepDominatingSet G D) {v : V} (hv : v ∉ D) : ¬ IsPendantVertex G v :=
  fun hp ↦ hv (hD.2.1 hp)

/-- Every vertex in `G.stepNeighborSet 2 D` has two distinct neighbors in `G.stepNeighborSet 1 D`
when `D` is a two-way two-step dominating set. -/
theorem IsTwoWayTwoStepDominatingSet.exists_two_adj_mem_stepNeighborSet_one {G : SimpleGraph V}
    {D : Set V} (hD : IsTwoWayTwoStepDominatingSet G D) {z : V}
    (hz : z ∈ G.stepNeighborSet 2 D) :
    ∃ x₁ ∈ G.stepNeighborSet 1 D, ∃ x₂ ∈ G.stepNeighborSet 1 D,
      x₁ ≠ x₂ ∧ G.Adj z x₁ ∧ G.Adj z x₂ :=
  hD.2.2 z hz

/-- Every connected two-way two-step dominating set is a connected $2$-step dominating set. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.isConnectedStepDominatingSet {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayTwoStepDominatingSet G D) :
    G.IsConnectedStepDominatingSet 2 D :=
  (isConnectedTwoWayTwoStepDominatingSet_iff_isConnectedStepDominatingSet.mp hD).1

/-- Underlying two-way two-step domination of a connected two-way two-step dominating set. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.isTwoWayTwoStepDominatingSet {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayTwoStepDominatingSet G D) :
    IsTwoWayTwoStepDominatingSet G D := hD.2

/-- If `G` admits a connected two-way two-step dominating set, then `G` itself is connected. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.connected {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayTwoStepDominatingSet G D) : G.Connected :=
  hD.isConnectedStepDominatingSet.connected

/-- Every connected two-way two-step dominating set is nonempty. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.nonempty {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayTwoStepDominatingSet G D) : D.Nonempty :=
  hD.isConnectedStepDominatingSet.nonempty

/-- In a connected graph `G`, `Set.univ` is a connected two-way two-step dominating set. -/
theorem Connected.isConnectedTwoWayTwoStepDominatingSet_univ {G : SimpleGraph V}
    (hG : G.Connected) : IsConnectedTwoWayTwoStepDominatingSet G Set.univ :=
  ⟨G.induceUnivIso.connected_iff.mpr hG, isTwoWayTwoStepDominatingSet_univ G⟩

private lemma stepNeighborSet_two_eq_empty_of_isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) : G.stepNeighborSet 2 D = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  have hle : G.edistToSet z D ≤ 1 := ((G.isStepDominatingSet_one_iff D).mpr hD) z
  rw [mem_stepNeighborSet.mp hz] at hle
  exact absurd hle (by decide)

/-- Every $1$-step two-way dominating set is a two-way two-step dominating set (since
`G.stepNeighborSet 2 D = ∅`). -/
theorem IsTwoWayDominatingSet.isTwoWayTwoStepDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayDominatingSet G D) : IsTwoWayTwoStepDominatingSet G D := by
  refine ⟨((G.isStepDominatingSet_one_iff D).mpr hD.1).mono_step (by omega), hD.2, ?_⟩
  rw [stepNeighborSet_two_eq_empty_of_isDominatingSet hD.1]; simp

/-- Every connected $1$-step two-way dominating set is a connected two-way two-step dominating
set. -/
theorem IsConnectedTwoWayDominatingSet.isConnectedTwoWayTwoStepDominatingSet {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayDominatingSet G D) :
    IsConnectedTwoWayTwoStepDominatingSet G D :=
  ⟨hD.1, hD.2.isTwoWayTwoStepDominatingSet⟩

/-- Graph isomorphisms preserve two-way two-step dominating sets. -/
theorem Iso.isTwoWayTwoStepDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsTwoWayTwoStepDominatingSet H (e '' D) ↔ IsTwoWayTwoStepDominatingSet G D := by
  rw [isTwoWayTwoStepDominatingSet_iff, isTwoWayTwoStepDominatingSet_iff,
    e.isStepDominatingSet_image_iff 2 D, ← Iso.image_pendantSet e,
    Set.image_subset_image_iff e.injective, ← e.image_stepNeighborSet 2 D,
    ← e.image_stepNeighborSet 1 D]
  refine and_congr_right' (and_congr_right' ⟨fun h z hz ↦ ?_, ?_⟩)
  · obtain ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, hne, ha₁, ha₂⟩ := h (e z) ⟨z, hz, rfl⟩
    exact ⟨x₁, hx₁, x₂, hx₂, fun hEq ↦ hne (congrArg e hEq),
      e.map_adj_iff.mp ha₁, e.map_adj_iff.mp ha₂⟩
  · rintro h _ ⟨z, hz, rfl⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hne, ha₁, ha₂⟩ := h z hz
    exact ⟨e x₁, ⟨x₁, hx₁, rfl⟩, e x₂, ⟨x₂, hx₂, rfl⟩,
      e.injective.ne hne, e.map_adj_iff.mpr ha₁, e.map_adj_iff.mpr ha₂⟩

/-- Graph isomorphisms preserve connected two-way two-step dominating sets. -/
theorem Iso.isConnectedTwoWayTwoStepDominatingSet_image_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (D : Set V) :
    IsConnectedTwoWayTwoStepDominatingSet H (e '' D) ↔
      IsConnectedTwoWayTwoStepDominatingSet G D :=
  and_congr (e.connected_induce_image_iff D).symm (Iso.isTwoWayTwoStepDominatingSet_image_iff e D)

/-- On a finite decidable graph with `2 ≤ G.minDegree`, any $2$-step dominating set `D` whose
distance-`2` vertices each have at most `G.minDegree - 2` neighbors inside
`G.stepNeighborFinset 2 D` is a two-way two-step dominating set. -/
theorem IsStepDominatingSet.isTwoWayTwoStepDominatingSet_of_two_le_minDegree
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hD : G.IsStepDominatingSet 2 D) (hδ : 2 ≤ G.minDegree)
    (hN2 : ∀ v ∈ G.stepNeighborFinset 2 D,
      (G.neighborFinset v ∩ G.stepNeighborFinset 2 D).card + 2 ≤ G.minDegree) :
    IsTwoWayTwoStepDominatingSet G D := by
  refine ⟨hD, (pendantSet_eq_empty_of_two_le_minDegree hδ).trans_subset (Set.empty_subset D),
    fun z hz ↦ ?_⟩
  have hz_fin : z ∈ G.stepNeighborFinset 2 D := by
    rwa [← coe_stepNeighborFinset, Finset.mem_coe] at hz
  have hsub : G.neighborFinset z ⊆
      (G.neighborFinset z ∩ G.stepNeighborFinset 1 D) ∪
        (G.neighborFinset z ∩ G.stepNeighborFinset 2 D) := fun w hw ↦ by
    rcases (hD.union_stepNeighborSet_two ▸ Set.mem_univ w) with (hwD | hw1) | hw2
    · have hle : G.edistToSet z D ≤ 1 := (edistToSet_le_of_mem hwD).trans_eq
        (edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset z w).mp hw))
      exact absurd (mem_stepNeighborSet.mp hz ▸ hle) (by decide)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
        ⟨hw, by rwa [← coe_stepNeighborFinset, Finset.mem_coe] at hw1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨hw, by rwa [← coe_stepNeighborFinset, Finset.mem_coe] at hw2⟩))
  have hcard_le : G.degree z ≤ (G.neighborFinset z ∩ G.stepNeighborFinset 1 D).card +
      (G.neighborFinset z ∩ G.stepNeighborFinset 2 D).card :=
    G.card_neighborFinset_eq_degree z ▸ (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdeg_ge := G.minDegree_le_degree z
  have hbound := hN2 z hz_fin
  obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := Finset.one_lt_card_iff.mp
    (by omega : 1 < (G.neighborFinset z ∩ G.stepNeighborFinset 1 D).card)
  rw [Finset.mem_inter, G.mem_neighborFinset, ← Finset.mem_coe, coe_stepNeighborFinset] at hx₁ hx₂
  exact ⟨x₁, hx₁.2, x₂, hx₂.2, hne, hx₁.1, hx₂.1⟩

/-- On a finite decidable graph with `2 ≤ G.minDegree`, any connected $2$-step dominating set `D`
whose distance-`2` vertices each satisfy
`(G.neighborFinset v ∩ G.stepNeighborFinset 2 D).card + 2 ≤ G.minDegree` is a connected two-way
two-step dominating set. -/
theorem IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V}
    (hD : G.IsConnectedStepDominatingSet 2 D) (hδ : 2 ≤ G.minDegree)
    (hN2 : ∀ v ∈ G.stepNeighborFinset 2 D,
      (G.neighborFinset v ∩ G.stepNeighborFinset 2 D).card + 2 ≤ G.minDegree) :
    IsConnectedTwoWayTwoStepDominatingSet G D :=
  ⟨hD.1, IsStepDominatingSet.isTwoWayTwoStepDominatingSet_of_two_le_minDegree hD.2 hδ hN2⟩

/-- `Finset` specialization of
`IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree`
for `D : Finset V`. -/
theorem IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree'
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsConnectedStepDominatingSet 2 (D : Set V)) (hδ : 2 ≤ G.minDegree)
    (hN2 : ∀ v ∈ G.stepNeighborFinset 2 (D : Set V),
      (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D : Set V)).card + 2 ≤ G.minDegree) :
    IsConnectedTwoWayTwoStepDominatingSet G (D : Set V) :=
  IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree hD hδ hN2

end TwoWayTwoStepDomination

/-! ### 2. Edge-Disjoint Simple Paths to $D$ -/

section EdgeDisjointPaths

variable {V : Type*}

private lemma isPath_two_edges {G : SimpleGraph V} {u v w : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v w) (huw : u ≠ w) :
    (Walk.cons h₁ h₂.toWalk).IsPath :=
  Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj h₂]))
    (by simp [G.ne_of_adj h₁, huw])

private lemma isPath_three_edges {G : SimpleGraph V} {u v w x : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w x)
    (huw : u ≠ w) (hux : u ≠ x) (hvx : v ≠ x) :
    (Walk.cons h₁ (Walk.cons h₂ h₃.toWalk)).IsPath :=
  Walk.IsPath.cons (isPath_two_edges h₂ h₃ hvx) (by simp [G.ne_of_adj h₁, huw, hux])

private lemma sym2_ne_of_notMem {u₁ v₁ u₂ v₂ : V} {S : Set V}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∉ S) (hv₂ : v₂ ∉ S) : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hu₂ hu₁; exact hv₂ hu₁]

private lemma sym2_ne_of_sep {u₁ v₁ u₂ v₂ : V} {S : Set V}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∉ S) (hne : u₁ ≠ u₂) :
    s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hne rfl; exact hv₂ hu₁]

private lemma sym2_ne_left {v u₁ u₂ : V} (hne : u₁ ≠ u₂) (hvu₂ : v ≠ u₂) :
    s(v, u₁) ≠ s(v, u₂) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hne rfl; exact hvu₂ rfl]

/-- For any two-way two-step dominating set `D` of `G`, every vertex `v ∉ D` has at least two
edge-disjoint simple paths in `G` from `v` to vertices of `D`. -/
theorem IsTwoWayTwoStepDominatingSet.exists_edgeDisjoint_paths_to_set {G : SimpleGraph V}
    {D : Set V} (hD : IsTwoWayTwoStepDominatingSet G D) {v : V} (hv : v ∉ D) :
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, ∃ p₁ : G.Walk v d₁, ∃ p₂ : G.Walk v d₂,
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.edges.Disjoint p₂.edges := by
  classical
  have hdisj01 := G.disjoint_self_stepNeighborSet_of_pos (by omega : 0 < 1) D
  have hdisj02 := G.disjoint_self_stepNeighborSet_of_pos (by omega : 0 < 2) D
  have hdisj12 := G.disjoint_stepNeighborSet (by omega : 1 ≠ 2) D
  rcases (hD.1.union_stepNeighborSet_two ▸ Set.mem_univ v) with (hvD | hv1) | hv2
  · exact (hv hvD).elim
  · obtain ⟨d₁, hd₁_zero, hadj₁⟩ := exists_adj_mem_stepNeighborSet (k := 0) hv1
    have hd₁ : d₁ ∈ D := by simpa using hd₁_zero
    have hp₁ : hadj₁.toWalk.IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj₁])
    obtain ⟨w, hwd₁, hadjw⟩ :=
      exists_adj_ne_of_adj_of_not_isPendantVertex hadj₁ (hD.not_isPendantVertex_of_notMem hv)
    have hne_vw : s(v, d₁) ≠ s(v, w) := sym2_ne_left hwd₁.symm (G.ne_of_adj hadjw)
    rcases (hD.1.union_stepNeighborSet_two ▸ Set.mem_univ w) with (hwD | hw1) | hw2
    · refine ⟨d₁, hd₁, w, hwD, hadj₁.toWalk, hadjw.toWalk, hp₁,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadjw]), ?_⟩
      change [s(v, d₁)].Disjoint [s(v, w)]
      exact List.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne_vw ((List.mem_singleton.mp h₁).symm.trans (List.mem_singleton.mp h₂))
    · obtain ⟨d₂, hd₂_zero, hadj₂⟩ := exists_adj_mem_stepNeighborSet (k := 0) hw1
      have hd₂ : d₂ ∈ D := by simpa using hd₂_zero
      have hne_wd₂ : s(v, d₁) ≠ s(w, d₂) :=
        sym2_ne_of_sep hv1 hw1 (Set.disjoint_left.mp hdisj01 hd₂) (G.ne_of_adj hadjw)
      refine ⟨d₁, hd₁, d₂, hd₂, hadj₁.toWalk, Walk.cons hadjw hadj₂.toWalk,
        hp₁, isPath_two_edges hadjw hadj₂ (fun heq ↦ hv (heq ▸ hd₂)), ?_⟩
      change [s(v, d₁)].Disjoint [s(v, w), s(w, d₂)]
      exact List.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [List.mem_singleton.mp h₁] at h₂
        exact (List.mem_cons.mp h₂).elim hne_vw fun h₂' ↦ hne_wd₂ (List.mem_singleton.mp h₂')
    · obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hwx₁, hwx₂⟩ :=
        hD.exists_two_adj_mem_stepNeighborSet_one hw2
      obtain ⟨x, hx_mem, hxv, hwx⟩ : ∃ x ∈ G.stepNeighborSet 1 D, x ≠ v ∧ G.Adj w x :=
        if h1 : x₁ = v then ⟨x₂, hx₂, fun h2 ↦ hx12 (h1.trans h2.symm), hwx₂⟩
        else ⟨x₁, hx₁, h1, hwx₁⟩
      obtain ⟨d₂, hd₂_zero, hxd₂⟩ := exists_adj_mem_stepNeighborSet (k := 0) hx_mem
      have hd₂ : d₂ ∈ D := by simpa using hd₂_zero
      have hne_wx : s(v, d₁) ≠ s(w, x) := Sym2.eq_swap ▸ sym2_ne_of_notMem hd₁
        (Set.disjoint_right.mp hdisj02 hw2) (Set.disjoint_right.mp hdisj01 hx_mem)
      have hne_xd₂ : s(v, d₁) ≠ s(x, d₂) :=
        sym2_ne_of_sep hv1 hx_mem (Set.disjoint_left.mp hdisj01 hd₂) hxv.symm
      refine ⟨d₁, hd₁, d₂, hd₂, hadj₁.toWalk, Walk.cons hadjw (Walk.cons hwx hxd₂.toWalk),
        hp₁, isPath_three_edges hadjw hwx hxd₂ hxv.symm (fun heq ↦ hv (heq ▸ hd₂))
          (fun heq ↦ Set.disjoint_right.mp hdisj02 hw2 (heq ▸ hd₂)), ?_⟩
      change [s(v, d₁)].Disjoint [s(v, w), s(w, x), s(x, d₂)]
      exact List.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [List.mem_singleton.mp h₁] at h₂
        exact (List.mem_cons.mp h₂).elim hne_vw fun h₂' ↦
          (List.mem_cons.mp h₂').elim hne_wx fun h₂'' ↦ hne_xd₂ (List.mem_singleton.mp h₂'')
  · obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hvx₁, hvx₂⟩ :=
      hD.exists_two_adj_mem_stepNeighborSet_one hv2
    obtain ⟨d₁, hd₁_zero, hxd₁⟩ := exists_adj_mem_stepNeighborSet (k := 0) hx₁
    obtain ⟨d₂, hd₂_zero, hxd₂⟩ := exists_adj_mem_stepNeighborSet (k := 0) hx₂
    have hd₁ : d₁ ∈ D := by simpa using hd₁_zero
    have hd₂ : d₂ ∈ D := by simpa using hd₂_zero
    have hne_vx : s(v, x₁) ≠ s(v, x₂) := sym2_ne_left hx12 (G.ne_of_adj hvx₂)
    have hne_v_xd₂ : s(v, x₁) ≠ s(x₂, d₂) :=
      sym2_ne_of_notMem hv2 (Set.disjoint_left.mp hdisj12 hx₂) (Set.disjoint_left.mp hdisj02 hd₂)
    have hne_xd₁_v : s(x₁, d₁) ≠ s(v, x₂) :=
      Sym2.eq_swap ▸ sym2_ne_of_notMem hd₁ hv (Set.disjoint_right.mp hdisj01 hx₂)
    have hne_xd₁_xd₂ : s(x₁, d₁) ≠ s(x₂, d₂) :=
      sym2_ne_of_sep hx₁ hx₂ (Set.disjoint_left.mp hdisj01 hd₂) hx12
    refine ⟨d₁, hd₁, d₂, hd₂, Walk.cons hvx₁ hxd₁.toWalk, Walk.cons hvx₂ hxd₂.toWalk,
      isPath_two_edges hvx₁ hxd₁ (fun heq ↦ hv (heq ▸ hd₁)),
      isPath_two_edges hvx₂ hxd₂ (fun heq ↦ hv (heq ▸ hd₂)), ?_⟩
    change [s(v, x₁), s(x₁, d₁)].Disjoint [s(v, x₂), s(x₂, d₂)]
    exact List.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases List.mem_cons.mp h₁ with h₁' | h₁'
      · rw [h₁'] at h₂
        exact (List.mem_cons.mp h₂).elim hne_vx fun h₂' ↦ hne_v_xd₂ (List.mem_singleton.mp h₂')
      · rw [List.mem_singleton.mp h₁'] at h₂
        exact (List.mem_cons.mp h₂).elim hne_xd₁_v
          fun h₂' ↦ hne_xd₁_xd₂ (List.mem_singleton.mp h₂')

end EdgeDisjointPaths

/-! ### 3. Rainbow Connection Bound from Connected Two-Way Two-Step Domination -/

section TwoWayTwoStepRainbowBound

variable {V : Type*}

private def twoStepAuxGraph (G : SimpleGraph V) (D : Set V) :
    SimpleGraph (G.stepNeighborSet 1 D) where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ ∃ z ∈ G.stepNeighborSet 2 D, G.Adj x.1 z ∧ G.Adj y.1 z)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hadj | ⟨z, hz, hxz, hyz⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨z, hz, hyz, hxz⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma twoStepAuxGraph_adj_mem_of_isIsolatedVertex {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayTwoStepDominatingSet G D) {z₀ : G.stepNeighborSet 1 D}
    (hz_iso : IsIsolatedVertex (twoStepAuxGraph G D) z₀) {w : V} (hadj : G.Adj z₀.1 w) :
    w ∈ D := by
  rcases (hD.1.union_stepNeighborSet_two ▸ Set.mem_univ w) with (hwD | hw1) | hw2
  · exact hwD
  · exfalso
    exact isIsolatedVertex_iff_forall_not_adj.mp hz_iso ⟨w, hw1⟩
      ⟨fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq), Or.inl hadj⟩
  · exfalso
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hwx₁, hwx₂⟩ := hD.exists_two_adj_mem_stepNeighborSet_one hw2
    by_cases h1 : x₁ = z₀.1
    · exact isIsolatedVertex_iff_forall_not_adj.mp hz_iso ⟨x₂, hx₂⟩
        ⟨fun heq ↦ hx12 (h1.trans (congrArg Subtype.val heq)), Or.inr ⟨w, hw2, hadj, hwx₂.symm⟩⟩
    · exact isIsolatedVertex_iff_forall_not_adj.mp hz_iso ⟨x₁, hx₁⟩
        ⟨fun heq ↦ h1 (congrArg Subtype.val heq).symm, Or.inr ⟨w, hw2, hadj, hwx₁.symm⟩⟩

private noncomputable def twoStepPairColor {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z A B : Set V) (footZ footB : V → V)
    (u v : V) : Fin (k + 6) := by
  classical
  exact
    if u ∈ B then
      if v ∉ B ∧ v = footB u then ⟨k + 4, by omega⟩ else ⟨k + 5, by omega⟩
    else if v ∈ B then
      if u = footB v then ⟨k + 4, by omega⟩ else ⟨k + 5, by omega⟩
    else if hu : u ∈ D then
      if hv : v ∈ D then
        if hadj : G.Adj u v then Fin.castLE (by omega) (cD ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩)
        else ⟨k + 5, by omega⟩
      else if v ∈ X ∨ (v ∈ Z ∧ u = footZ v) then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
    else if v ∈ D then
      if u ∈ X ∨ (u ∈ Z ∧ v = footZ u) then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
    else if u ∈ A then
      if v ∉ A ∧ v ∈ X then ⟨k + 2, by omega⟩ else ⟨k + 3, by omega⟩
    else if v ∈ A then
      if u ∈ X then ⟨k + 2, by omega⟩ else ⟨k + 3, by omega⟩
    else ⟨k + 2, by omega⟩

private lemma twoStepPairColor_symm {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z A B : Set V) (footZ footB : V → V)
    (u v : V) :
    twoStepPairColor cD X Z A B footZ footB u v =
      twoStepPairColor cD X Z A B footZ footB v u := by
  classical
  dsimp only [twoStepPairColor]
  by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> simp only [huB, hvB, ↓reduceIte]
  · simp
  · simp
  · simp
  · by_cases huD : u ∈ D <;> by_cases hvD : v ∈ D
    · simp only [huD, hvD, ↓reduceDIte]
      by_cases hadj : G.Adj u v
      · have hadj' : G.Adj v u := hadj.symm
        have heq : (⟨s(⟨u, huD⟩, ⟨v, hvD⟩), hadj⟩ : (G.induce D).edgeSet) =
            ⟨s(⟨v, hvD⟩, ⟨u, huD⟩), hadj'⟩ := Subtype.ext Sym2.eq_swap
        simp [hadj, hadj', heq]
      · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
        simp [hadj, hadj']
    · simp [huD, hvD]
    · simp [huD, hvD]
    · simp only [huD, hvD, ↓reduceDIte, ↓reduceIte]
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> simp [huA, hvA]

private noncomputable def twoStepEdgeColoring {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z A B : Set V) (footZ footB : V → V) :
    G.EdgeLabeling (Fin (k + 6)) :=
  EdgeLabeling.ofSym2 G (Sym2.lift ⟨twoStepPairColor cD X Z A B footZ footB,
    twoStepPairColor_symm cD X Z A B footZ footB⟩)

private lemma twoStepEdgeColoring_core_walk {G : SimpleGraph V} {D : Set V} {k : ℕ}
    {cD : (G.induce D).EdgeLabeling (Fin k)} (hcD : (G.induce D).IsRainbowConnectedColoring cD)
    {X Z A B : Set V} (hDB : Disjoint D B) (footZ footB : V → V)
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) :
    ∃ p : G.Walk d₁ d₂, p.IsRainbow (twoStepEdgeColoring cD X Z A B footZ footB) ∧
      ∀ col ∈ p.edgeList.map (twoStepEdgeColoring cD X Z A B footZ footB ·), col.val < k := by
  let c := twoStepEdgeColoring cD X Z A B footZ footB
  let ι : G.induce D →g G := (Embedding.induce D).toHom
  have hc_pullback : c.pullback ι = cD.compRight (Fin.castLE (by omega)) := by
    classical
    funext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      change c ⟨s(u.1, v.1), hadj⟩ = Fin.castLE (by omega) (cD ⟨s(u, v), he⟩)
      simp [c, twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hDB u.2,
        Set.disjoint_left.mp hDB v.2, u.2, v.2, hadj]
  obtain ⟨p₀, hp₀⟩ := isRainbowConnectedColoring_iff_forall.mp hcD ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
  have hd₁' : ι ⟨d₁, hd₁⟩ = d₁ := rfl
  have hd₂' : ι ⟨d₂, hd₂⟩ = d₂ := rfl
  refine ⟨(p₀.map ι).copy hd₁' hd₂', ?_, fun col hcol ↦ ?_⟩
  · rw [Walk.isRainbow_copy]
    apply Walk.IsRainbow.map
    rw [hc_pullback]
    exact hp₀.compRight_of_injective (Fin.castLE_injective _)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcol
    rw [Walk.edgeList_copy, Walk.edgeList_map] at he
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    have hval : twoStepEdgeColoring cD X Z A B footZ footB (ι.mapEdgeSet e₀) =
        Fin.castLE (by omega) (cD e₀) := congrFun hc_pullback e₀
    rw [hval]
    exact (cD e₀).isLt

private lemma prepend_rainbow_walk {G : SimpleGraph V} {m : ℕ} {c : G.EdgeLabeling (Fin m)}
    {u w v : V} {b c₁ : ℕ} (h : G.Adj u w) (q : G.Walk w v)
    (hq_rb : q.IsRainbow c) (hq_lt : ∀ col ∈ q.edgeList.map (c ·), col.val < b)
    (hc₁ : (c ⟨s(u, w), h⟩).val = c₁) (hbc : b ≤ c₁) :
    (Walk.cons h q).IsRainbow c ∧
      ∀ col ∈ (Walk.cons h q).edgeList.map (c ·), col.val ≤ c₁ := by
  refine ⟨(Walk.isRainbow_cons h q c).mpr ⟨fun hmem ↦ ?_, hq_rb⟩, fun col hcol ↦ ?_⟩
  · have hlt := hq_lt _ hmem; rw [hc₁] at hlt; omega
  · rw [Walk.edgeList_cons, List.map_cons, List.mem_cons] at hcol
    exact hcol.elim (fun hEq ↦ hEq ▸ hc₁.le) fun hmem ↦ (hq_lt col hmem).le.trans hbc

private lemma reverse_rainbow_walk_le {G : SimpleGraph V} {m : ℕ} {c : G.EdgeLabeling (Fin m)}
    {u v : V} {b : ℕ} {p : G.Walk u v}
    (hp_rb : p.IsRainbow c) (hp_le : ∀ col ∈ p.edgeList.map (c ·), col.val ≤ b) :
    p.reverse.IsRainbow c ∧ ∀ col ∈ p.reverse.edgeList.map (c ·), col.val ≤ b := by
  refine ⟨hp_rb.reverse, fun col hcol ↦ ?_⟩
  rw [Walk.edgeList_reverse, List.map_reverse, List.mem_reverse] at hcol
  exact hp_le col hcol

private lemma sandwich_rainbow_walk {G : SimpleGraph V} {m : ℕ} {c : G.EdgeLabeling (Fin m)}
    {u w₁ w₂ v : V} {b : ℕ} (h₁ : G.Adj u w₁) (h₂ : G.Adj v w₂) (q : G.Walk w₁ w₂)
    (hq_rb : q.IsRainbow c) (hq_lt : ∀ col ∈ q.edgeList.map (c ·), col.val < b)
    (hc₁ : (c ⟨s(u, w₁), h₁⟩).val = b) (hc₂ : (c ⟨s(v, w₂), h₂⟩).val = b + 1) :
    ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ b + 1 := by
  obtain ⟨hp₁_rb, hp₁_le⟩ := prepend_rainbow_walk h₁ q hq_rb hq_lt hc₁ le_rfl
  obtain ⟨hp₁_rev_rb, hp₁_rev_le⟩ := reverse_rainbow_walk_le hp₁_rb hp₁_le
  obtain ⟨hp₂_rb, hp₂_le⟩ := prepend_rainbow_walk h₂ (Walk.cons h₁ q).reverse hp₁_rev_rb
    (fun col hm ↦ Nat.lt_succ_of_le (hp₁_rev_le col hm)) hc₂ le_rfl
  obtain ⟨hrev_rb, hrev_le⟩ := reverse_rainbow_walk_le hp₂_rb hp₂_le
  exact ⟨(Walk.cons h₂ (Walk.cons h₁ q).reverse).reverse, hrev_rb, hrev_le⟩

private lemma append_rainbow_walk_of_ge_lt {G : SimpleGraph V} {m : ℕ}
    {c : G.EdgeLabeling (Fin m)} {u w v : V} {b c₁ : ℕ} (p₁ : G.Walk u w) (p₂ : G.Walk w v)
    (hp₁_rb : p₁.IsRainbow c)
    (hp₁_bounds : ∀ col ∈ p₁.edgeList.map (c ·), b ≤ col.val ∧ col.val ≤ c₁)
    (hp₂_rb : p₂.IsRainbow c) (hp₂_lt : ∀ col ∈ p₂.edgeList.map (c ·), col.val < b)
    (hbc : b ≤ c₁) :
    (p₁.append p₂).IsRainbow c ∧ ∀ col ∈ (p₁.append p₂).edgeList.map (c ·), col.val ≤ c₁ := by
  refine ⟨(Walk.isRainbow_append p₁ p₂ c).mpr ⟨hp₁_rb, hp₂_rb,
    List.disjoint_left.mpr fun col hm₁ hm₂ ↦ ?_⟩, fun col hcol ↦ ?_⟩
  · have hge := (hp₁_bounds col hm₁).1; have hlt := hp₂_lt col hm₂; omega
  · rw [Walk.edgeList_append, List.map_append, List.mem_append] at hcol
    exact hcol.elim (fun hm₁ ↦ (hp₁_bounds col hm₁).2) fun hm₂ ↦ (hp₂_lt col hm₂).le.trans hbc

private lemma twoStep_walk_DN1A {G : SimpleGraph V} {D X Y Z A : Set V} {k : ℕ}
    {c : G.EdgeLabeling (Fin (k + 6))}
    (hX_N1 : X ⊆ G.stepNeighborSet 1 D)
    (hcoverN1 : ∀ v ∈ G.stepNeighborSet 1 D, v ∈ X ∨ v ∈ Y ∨ v ∈ Z)
    (hA_def : ∀ {a : V}, a ∈ A → (∃ x ∈ X, G.Adj a x) ∧ (∃ y ∈ Y, G.Adj a y))
    (hcore : ∀ {d₁ d₂ : V}, d₁ ∈ D → d₂ ∈ D →
      ∃ p : G.Walk d₁ d₂, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val < k)
    (hlegX : ∀ {u : V}, u ∈ X ∪ Z → ∃ d ∈ D, ∃ hadj : G.Adj u d, (c ⟨s(u, d), hadj⟩).val = k)
    (hlegY : ∀ {v : V}, v ∈ Y ∪ Z → ∃ d ∈ D, ∃ hadj : G.Adj v d, (c ⟨s(v, d), hadj⟩).val = k + 1)
    (hcol_A_X : ∀ {a x : V}, a ∈ A → x ∈ X → (hadj : G.Adj a x) → (c ⟨s(a, x), hadj⟩).val = k + 2)
    (hcol_A_Y : ∀ {a y : V}, a ∈ A → y ∈ Y → (hadj : G.Adj a y) → (c ⟨s(a, y), hadj⟩).val = k + 3)
    (hbridgeX : ∀ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsRainbow c ∧
      ∀ col ∈ p.edgeList.map (c ·), k + 2 ≤ col.val ∧ col.val ≤ k + 3)
    (hbridgeY : ∀ y ∈ Y, ∃ x ∈ X, ∃ p : G.Walk y x, p.IsRainbow c ∧
      ∀ col ∈ p.edgeList.map (c ·), k + 2 ≤ col.val ∧ col.val ≤ k + 3)
    {u v : V} (hu : u ∈ D ∪ G.stepNeighborSet 1 D ∪ A) (hv : v ∈ D ∪ G.stepNeighborSet 1 D ∪ A) :
    ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 3 := by
  classical
  have hcrossN1 : ∀ {a b : V}, a ∈ X ∪ Z → b ∈ Y ∪ Z →
      ∃ p : G.Walk a b, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 1 := by
    intro a b ha hb
    obtain ⟨d₁, hd₁, h₁, hc₁⟩ := hlegX ha; obtain ⟨d₂, hd₂, h₂, hc₂⟩ := hlegY hb
    obtain ⟨q, hq_rb, hq_lt⟩ := hcore hd₁ hd₂
    exact sandwich_rainbow_walk h₁ h₂ q hq_rb hq_lt hc₁ hc₂
  have hN1toD : ∀ {w d : V}, w ∈ G.stepNeighborSet 1 D → d ∈ D →
      ∃ p : G.Walk w d, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 1 := by
    intro w d hw hd
    by_cases hwY : w ∈ Y
    · obtain ⟨d₁, hd₁, h₁, hc₁⟩ := hlegY (Or.inl hwY)
      obtain ⟨q, hq_rb, hq_lt⟩ := hcore hd₁ hd
      obtain ⟨hrb, hle⟩ := prepend_rainbow_walk h₁ q hq_rb hq_lt hc₁ (Nat.le_succ k)
      exact ⟨Walk.cons h₁ q, hrb, hle⟩
    · have hwXZ : w ∈ X ∪ Z := (hcoverN1 w hw).elim Or.inl fun h ↦
        h.elim (fun hwY' ↦ (hwY hwY').elim) Or.inr
      obtain ⟨d₁, hd₁, h₁, hc₁⟩ := hlegX hwXZ
      obtain ⟨q, hq_rb, hq_lt⟩ := hcore hd₁ hd
      obtain ⟨hrb, hle⟩ := prepend_rainbow_walk h₁ q hq_rb hq_lt hc₁ le_rfl
      exact ⟨Walk.cons h₁ q, hrb, fun col hm ↦ (hle col hm).trans (Nat.le_succ k)⟩
  have hDN1 : ∀ {a b : V}, a ∈ D ∪ G.stepNeighborSet 1 D → b ∈ D ∪ G.stepNeighborSet 1 D →
      ∃ p : G.Walk a b, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 3 := by
    rintro a b (haD | ha1) (hbD | hb1)
    · obtain ⟨p, hp_rb, hp_lt⟩ := hcore haD hbD
      exact ⟨p, hp_rb, fun col hm ↦ (hp_lt col hm).le.trans (by omega)⟩
    · obtain ⟨p, hp_rb, hp_le⟩ := hN1toD hb1 haD
      obtain ⟨hr_rb, hr_le⟩ := reverse_rainbow_walk_le hp_rb hp_le
      exact ⟨p.reverse, hr_rb, fun col hm ↦ (hr_le col hm).trans (by omega)⟩
    · obtain ⟨p, hp_rb, hp_le⟩ := hN1toD ha1 hbD
      exact ⟨p, hp_rb, fun col hm ↦ (hp_le col hm).trans (by omega)⟩
    · by_cases hc1 : a ∈ X ∪ Z ∧ b ∈ Y ∪ Z
      · obtain ⟨p, hp_rb, hp_le⟩ := hcrossN1 hc1.1 hc1.2
        exact ⟨p, hp_rb, fun col hm ↦ (hp_le col hm).trans (by omega)⟩
      · by_cases hc2 : b ∈ X ∪ Z ∧ a ∈ Y ∪ Z
        · obtain ⟨p, hp_rb, hp_le⟩ := hcrossN1 hc2.1 hc2.2
          obtain ⟨hr_rb, hr_le⟩ := reverse_rainbow_walk_le hp_rb hp_le
          exact ⟨p.reverse, hr_rb, fun col hm ↦ (hr_le col hm).trans (by omega)⟩
        · rcases hcoverN1 a ha1 with haX | haY | haZ
          · have hbX : b ∈ X := (hcoverN1 b hb1).elim id fun h ↦
              h.elim (fun hbY ↦ (hc1 ⟨Or.inl haX, Or.inl hbY⟩).elim)
                (fun hbZ ↦ (hc1 ⟨Or.inl haX, Or.inr hbZ⟩).elim)
            obtain ⟨y, hyY, p₁, hp₁_rb, hp₁_bd⟩ := hbridgeX a haX
            obtain ⟨q, hq_rb, hq_le⟩ := hcrossN1 (Or.inl hbX) (Or.inl hyY)
            obtain ⟨qr_rb, qr_le⟩ := reverse_rainbow_walk_le hq_rb hq_le
            obtain ⟨hrb, hle⟩ := append_rainbow_walk_of_ge_lt p₁ q.reverse hp₁_rb hp₁_bd qr_rb
              (fun col hm ↦ Nat.lt_succ_of_le (qr_le col hm)) (by omega)
            exact ⟨p₁.append q.reverse, hrb, hle⟩
          · have hbY : b ∈ Y := (hcoverN1 b hb1).elim
              (fun hbX ↦ (hc2 ⟨Or.inl hbX, Or.inl haY⟩).elim) fun h ↦
                h.elim id fun hbZ ↦ (hc2 ⟨Or.inr hbZ, Or.inl haY⟩).elim
            obtain ⟨x, hxX, p₁, hp₁_rb, hp₁_bd⟩ := hbridgeY a haY
            obtain ⟨q, hq_rb, hq_le⟩ := hcrossN1 (Or.inl hxX) (Or.inl hbY)
            obtain ⟨hrb, hle⟩ := append_rainbow_walk_of_ge_lt p₁ q hp₁_rb hp₁_bd hq_rb
              (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) (by omega)
            exact ⟨p₁.append q, hrb, hle⟩
          · exact (hcoverN1 b hb1).elim (fun hbX ↦ (hc2 ⟨Or.inl hbX, Or.inr haZ⟩).elim) fun h ↦
              h.elim (fun hbY ↦ (hc1 ⟨Or.inr haZ, Or.inl hbY⟩).elim)
                (fun hbZ ↦ (hc1 ⟨Or.inr haZ, Or.inr hbZ⟩).elim)
  have hAtoDN1 : ∀ {a w : V}, a ∈ A → w ∈ D ∪ G.stepNeighborSet 1 D →
      ∃ p : G.Walk a w, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 3 := by
    rintro a w ha (hwD | hw1)
    · obtain ⟨x, hxX, hax⟩ := (hA_def ha).1
      obtain ⟨q, hq_rb, hq_le⟩ := hN1toD (hX_N1 hxX) hwD
      obtain ⟨hrb, hle⟩ := prepend_rainbow_walk hax q hq_rb
        (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) (hcol_A_X ha hxX hax) le_rfl
      exact ⟨Walk.cons hax q, hrb, fun col hm ↦ (hle col hm).trans (by omega)⟩
    · by_cases hwX : w ∈ X
      · obtain ⟨y, hyY, hay⟩ := (hA_def ha).2
        obtain ⟨q, hq_rb, hq_le⟩ := hcrossN1 (Or.inl hwX) (Or.inl hyY)
        obtain ⟨qr_rb, qr_le⟩ := reverse_rainbow_walk_le hq_rb hq_le
        obtain ⟨hrb, hle⟩ := prepend_rainbow_walk hay q.reverse qr_rb
          (fun col hm ↦ Nat.lt_succ_of_le (qr_le col hm)) (hcol_A_Y ha hyY hay) (by omega)
        exact ⟨Walk.cons hay q.reverse, hrb, hle⟩
      · have hwYZ : w ∈ Y ∪ Z := (hcoverN1 w hw1).elim (fun h ↦ (hwX h).elim) id
        obtain ⟨x, hxX, hax⟩ := (hA_def ha).1
        obtain ⟨q, hq_rb, hq_le⟩ := hcrossN1 (Or.inl hxX) hwYZ
        obtain ⟨hrb, hle⟩ := prepend_rainbow_walk hax q hq_rb
          (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) (hcol_A_X ha hxX hax) le_rfl
        exact ⟨Walk.cons hax q, hrb, fun col hm ↦ (hle col hm).trans (by omega)⟩
  rcases hu with huDN1 | huA <;> rcases hv with hvDN1 | hvA
  · exact hDN1 huDN1 hvDN1
  · obtain ⟨p, hp_rb, hp_le⟩ := hAtoDN1 hvA huDN1
    obtain ⟨hr_rb, hr_le⟩ := reverse_rainbow_walk_le hp_rb hp_le
    exact ⟨p.reverse, hr_rb, hr_le⟩
  · exact hAtoDN1 huA hvDN1
  · obtain ⟨x, hxX, hax⟩ := (hA_def huA).1
    obtain ⟨y, hyY, ha'y⟩ := (hA_def hvA).2
    obtain ⟨q, hq_rb, hq_le⟩ := hcrossN1 (Or.inl hxX) (Or.inl hyY)
    exact sandwich_rainbow_walk hax ha'y q hq_rb
      (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm))
      (hcol_A_X huA hxX hax) (hcol_A_Y hvA hyY ha'y)

private lemma twoStepAuxGraph_bridge_walk {G : SimpleGraph V} {D X Y A : Set V} {k : ℕ}
    {c : G.EdgeLabeling (Fin (k + 6))}
    (hA_mk : ∀ {a x y : V}, a ∈ G.stepNeighborSet 2 D → x ∈ X → G.Adj a x → y ∈ Y → G.Adj a y →
      a ∈ A)
    (hcol_N1_N1 : ∀ {u v : V}, u ∈ G.stepNeighborSet 1 D → v ∈ G.stepNeighborSet 1 D →
      (hadj : G.Adj u v) → (c ⟨s(u, v), hadj⟩).val = k + 2)
    (hcol_A_X : ∀ {a x : V}, a ∈ A → x ∈ X → (hadj : G.Adj a x) → (c ⟨s(a, x), hadj⟩).val = k + 2)
    (hcol_A_Y : ∀ {a y : V}, a ∈ A → y ∈ Y → (hadj : G.Adj a y) → (c ⟨s(a, y), hadj⟩).val = k + 3)
    {x y : G.stepNeighborSet 1 D} (hxX : x.1 ∈ X) (hyY : y.1 ∈ Y)
    (hxy : (twoStepAuxGraph G D).Adj x y) :
    ∃ p : G.Walk x.1 y.1, p.IsRainbow c ∧
      ∀ col ∈ p.edgeList.map (c ·), k + 2 ≤ col.val ∧ col.val ≤ k + 3 := by
  rcases hxy with ⟨_, hadj | ⟨a, ha2, hxa, hya⟩⟩
  · refine ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c, ?_⟩
    simp [Adj.toWalk, hcol_N1_N1 x.2 y.2 hadj]
  · have haA : a ∈ A := hA_mk ha2 hxX hxa.symm hyY hya.symm
    have hc1 : (c ⟨s(x.1, a), hxa⟩).val = k + 2 :=
      (Subtype.ext Sym2.eq_swap : (⟨s(x.1, a), hxa⟩ : G.edgeSet) = ⟨s(a, x.1), hxa.symm⟩) ▸
        hcol_A_X haA hxX hxa.symm
    have hc2 : (c ⟨s(a, y.1), hya.symm⟩).val = k + 3 := hcol_A_Y haA hyY hya.symm
    refine ⟨Walk.cons hxa hya.symm.toWalk,
      (Walk.isRainbow_cons_toWalk_iff hxa hya.symm c).mpr fun heq ↦ ?_, fun col hcol ↦ ?_⟩
    · have hv := congrArg Fin.val heq; rw [hc1, hc2] at hv; omega
    · change col ∈ [c ⟨s(x.1, a), hxa⟩, c ⟨s(a, y.1), hya.symm⟩] at hcol
      rcases List.mem_cons.mp hcol with rfl | hcol'
      · rw [hc1]; omega
      · rcases List.mem_singleton.mp hcol' with rfl; rw [hc2]; omega

private lemma twoStepEdgeColoring_legX {G : SimpleGraph V} {D X Z A B : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (footZ footB : V → V)
    (hdisj01 : Disjoint D (G.stepNeighborSet 1 D)) (hDB : Disjoint D B)
    (hN1B : Disjoint (G.stepNeighborSet 1 D) B)
    (hX_N1 : X ⊆ G.stepNeighborSet 1 D) (hZ_N1 : Z ⊆ G.stepNeighborSet 1 D)
    (hfootZ_mem : ∀ {z : V}, z ∈ Z → footZ z ∈ D)
    (hfootZ_adj : ∀ {z : V}, z ∈ Z → G.Adj z (footZ z))
    {u : V} (hu : u ∈ X ∪ Z) :
    ∃ d ∈ D, ∃ hadj : G.Adj u d,
      (twoStepEdgeColoring cD X Z A B footZ footB ⟨s(u, d), hadj⟩).val = k := by
  classical
  rcases hu with huX | huZ
  · obtain ⟨d, hd0, hadj⟩ := exists_adj_mem_stepNeighborSet (k := 0) (hX_N1 huX)
    have hd : d ∈ D := by simpa using hd0
    exact ⟨d, hd, hadj, by
      simp [twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hN1B (hX_N1 huX),
        Set.disjoint_left.mp hDB hd, Set.disjoint_right.mp hdisj01 (hX_N1 huX), hd, huX]⟩
  · have hd : footZ u ∈ D := hfootZ_mem huZ
    exact ⟨footZ u, hd, hfootZ_adj huZ, by
      simp [twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hN1B (hZ_N1 huZ),
        Set.disjoint_left.mp hDB hd, Set.disjoint_right.mp hdisj01 (hZ_N1 huZ), hd, huZ]⟩

private lemma twoStepEdgeColoring_legY {G : SimpleGraph V} {D X Y Z A B : Set V}
    (hD : IsTwoWayTwoStepDominatingSet G D) {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (footZ footB : V → V)
    (hdisj01 : Disjoint D (G.stepNeighborSet 1 D)) (hDB : Disjoint D B)
    (hN1B : Disjoint (G.stepNeighborSet 1 D) B)
    (hY_N1 : Y ⊆ G.stepNeighborSet 1 D) (hZ_N1 : Z ⊆ G.stepNeighborSet 1 D)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hZ_allD : ∀ {z w : V}, z ∈ Z → G.Adj z w → w ∈ D)
    (hfootZ_adj : ∀ {z : V}, z ∈ Z → G.Adj z (footZ z))
    {v : V} (hv : v ∈ Y ∪ Z) :
    ∃ d ∈ D, ∃ hadj : G.Adj v d,
      (twoStepEdgeColoring cD X Z A B footZ footB ⟨s(v, d), hadj⟩).val = k + 1 := by
  classical
  rcases hv with hvY | hvZ
  · obtain ⟨d, hd0, hadj⟩ := exists_adj_mem_stepNeighborSet (k := 0) (hY_N1 hvY)
    have hd : d ∈ D := by simpa using hd0
    exact ⟨d, hd, hadj, by
      simp [twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hN1B (hY_N1 hvY),
        Set.disjoint_left.mp hDB hd, Set.disjoint_right.mp hdisj01 (hY_N1 hvY), hd,
        Set.disjoint_right.mp hXY hvY, Set.disjoint_left.mp hYZ hvY]⟩
  · have hvD : v ∉ D := Set.disjoint_right.mp hdisj01 (hZ_N1 hvZ)
    obtain ⟨d, hd_ne, hadj⟩ := exists_adj_ne_of_adj_of_not_isPendantVertex (hfootZ_adj hvZ)
      (hD.not_isPendantVertex_of_notMem hvD)
    have hd : d ∈ D := hZ_allD hvZ hadj
    exact ⟨d, hd, hadj, by
      simp [twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hN1B (hZ_N1 hvZ),
        Set.disjoint_left.mp hDB hd, hvD, hd, Set.disjoint_right.mp hXZ hvZ, hvZ, hd_ne]⟩

/-- If `D` is a connected two-way two-step dominating set of `G` and `G.induce D` is
`k`-rainbow-connected, then `G` is `(k + 6)`-rainbow-connected. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.isKRainbowConnected_add_six {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayTwoStepDominatingSet G D) {k : ℕ}
    (hk : (G.induce D).IsKRainbowConnected k) : G.IsKRainbowConnected (k + 6) := by
  classical
  obtain ⟨cD, hcD⟩ := isKRainbowConnected_iff.mp hk
  have hdisj01 := G.disjoint_self_stepNeighborSet_of_pos (by omega : 0 < 1) D
  have hdisj02 := G.disjoint_self_stepNeighborSet_of_pos (by omega : 0 < 2) D
  have hdisj12 := G.disjoint_stepNeighborSet (by omega : 1 ≠ 2) D
  let H := twoStepAuxGraph G D
  obtain ⟨X₀, Y₀, hXY₀, hXZ₀, hYZ₀, _, huniv₀, hXtoY₀, hYtoX₀⟩ :=
    exists_isolated_and_bipartition H
  let X : Set V := Subtype.val '' X₀
  let Y : Set V := Subtype.val '' Y₀
  let Z : Set V := Subtype.val '' {w : G.stepNeighborSet 1 D | IsIsolatedVertex H w}
  have hX_N1 : X ⊆ G.stepNeighborSet 1 D := by rintro _ ⟨w, _, rfl⟩; exact w.2
  have hY_N1 : Y ⊆ G.stepNeighborSet 1 D := by rintro _ ⟨w, _, rfl⟩; exact w.2
  have hZ_N1 : Z ⊆ G.stepNeighborSet 1 D := by rintro _ ⟨w, _, rfl⟩; exact w.2
  have hXY : Disjoint X Y := (Set.disjoint_image_iff Subtype.val_injective).mpr hXY₀
  have hXZ : Disjoint X Z := (Set.disjoint_image_iff Subtype.val_injective).mpr hXZ₀
  have hYZ : Disjoint Y Z := (Set.disjoint_image_iff Subtype.val_injective).mpr hYZ₀
  have hcoverN1 : ∀ v ∈ G.stepNeighborSet 1 D, v ∈ X ∨ v ∈ Y ∨ v ∈ Z := fun v hv ↦ by
    rcases (huniv₀ ▸ Set.mem_univ (⟨v, hv⟩ : G.stepNeighborSet 1 D)) with (hx | hy) | hz
    · exact Or.inl ⟨⟨v, hv⟩, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨⟨v, hv⟩, hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨v, hv⟩, hz, rfl⟩)
  let A : Set V := {a ∈ G.stepNeighborSet 2 D | (∃ x ∈ X, G.Adj a x) ∧ (∃ y ∈ Y, G.Adj a y)}
  let B : Set V := G.stepNeighborSet 2 D \ A
  have hDB : Disjoint D B := hdisj02.mono_right Set.sdiff_subset
  have hN1B : Disjoint (G.stepNeighborSet 1 D) B := hdisj12.mono_right Set.sdiff_subset
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hN1A : Disjoint (G.stepNeighborSet 1 D) A := hdisj12.mono_right fun _ ha ↦ ha.1
  have hDA : Disjoint D A := hdisj02.mono_right fun _ ha ↦ ha.1
  let S' : Set V := D ∪ G.stepNeighborSet 1 D ∪ A
  have hS'B : Disjoint S' B := (hDB.union_left hN1B).union_left hAB
  let footZ : V → V := fun z ↦
    if hz : z ∈ Z then (exists_adj_mem_stepNeighborSet (k := 0) (hZ_N1 hz)).choose else z
  have hfootZ_adj : ∀ {z : V}, z ∈ Z → G.Adj z (footZ z) := fun {z} hz ↦ by
    simpa [footZ, hz] using ((exists_adj_mem_stepNeighborSet (k := 0) (hZ_N1 hz)).choose_spec).2
  let footB : V → V := fun b ↦
    if hb : b ∈ B then (hD.2.exists_two_adj_mem_stepNeighborSet_one hb.1).choose else b
  let c : G.EdgeLabeling (Fin (k + 6)) := twoStepEdgeColoring cD X Z A B footZ footB
  have hcol_N1_N1 : ∀ {u v : V}, u ∈ G.stepNeighborSet 1 D → v ∈ G.stepNeighborSet 1 D →
      (hadj : G.Adj u v) → (c ⟨s(u, v), hadj⟩).val = k + 2 := fun hu hv hadj ↦ by
    simp [c, twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hN1B hu,
      Set.disjoint_left.mp hN1B hv, Set.disjoint_right.mp hdisj01 hu,
      Set.disjoint_right.mp hdisj01 hv, Set.disjoint_left.mp hN1A hu, Set.disjoint_left.mp hN1A hv]
  have hcol_A_X : ∀ {a x : V}, a ∈ A → x ∈ X → (hadj : G.Adj a x) →
      (c ⟨s(a, x), hadj⟩).val = k + 2 := fun ha hx hadj ↦ by
    simp [c, twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hAB ha,
      Set.disjoint_left.mp hN1B (hX_N1 hx), Set.disjoint_right.mp hDA ha,
      Set.disjoint_right.mp hdisj01 (hX_N1 hx), ha, Set.disjoint_left.mp hN1A (hX_N1 hx), hx]
  have hcol_A_Y : ∀ {a y : V}, a ∈ A → y ∈ Y → (hadj : G.Adj a y) →
      (c ⟨s(a, y), hadj⟩).val = k + 3 := fun ha hy hadj ↦ by
    simp [c, twoStepEdgeColoring, twoStepPairColor, Set.disjoint_left.mp hAB ha,
      Set.disjoint_left.mp hN1B (hY_N1 hy), Set.disjoint_right.mp hDA ha,
      Set.disjoint_right.mp hdisj01 (hY_N1 hy), ha, Set.disjoint_left.mp hN1A (hY_N1 hy),
      Set.disjoint_right.mp hXY hy]
  have hS'_walk : ∀ {u v : V}, u ∈ S' → v ∈ S' →
      ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 3 :=
    fun hu hv ↦ twoStep_walk_DN1A (A := A) hX_N1 hcoverN1 (fun ha ↦ ha.2)
      (fun ha hb ↦ twoStepEdgeColoring_core_walk hcD hDB footZ footB ha hb)
      (fun huXZ ↦ twoStepEdgeColoring_legX cD footZ footB hdisj01 hDB hN1B hX_N1 hZ_N1
        (fun {z} hz ↦ by
          simpa [footZ, hz] using
            ((exists_adj_mem_stepNeighborSet (k := 0) (hZ_N1 hz)).choose_spec).1)
        hfootZ_adj huXZ)
      (fun hvYZ ↦ twoStepEdgeColoring_legY hD.2 cD footZ footB hdisj01 hDB hN1B hY_N1 hZ_N1
        hXY hXZ hYZ
        (by rintro _ _ ⟨z₀, hz_iso, rfl⟩ hadj
            exact twoStepAuxGraph_adj_mem_of_isIsolatedVertex hD.2 hz_iso hadj)
        hfootZ_adj hvYZ)
      hcol_A_X hcol_A_Y
      (by rintro _ ⟨x₀, hx₀, rfl⟩; obtain ⟨y₀, hy₀, hxy⟩ := hXtoY₀ x₀ hx₀
          obtain ⟨p, hp_rb, hp_bd⟩ := twoStepAuxGraph_bridge_walk (A := A)
            (fun ha2 hx hax hy hay ↦ ⟨ha2, ⟨_, hx, hax⟩, ⟨_, hy, hay⟩⟩)
            hcol_N1_N1 hcol_A_X hcol_A_Y ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩ hxy
          exact ⟨y₀.1, ⟨y₀, hy₀, rfl⟩, p, hp_rb, hp_bd⟩)
      (by rintro _ ⟨y₀, hy₀, rfl⟩; obtain ⟨x₀, hx₀, hyx⟩ := hYtoX₀ y₀ hy₀
          obtain ⟨p, hp_rb, hp_bd⟩ := twoStepAuxGraph_bridge_walk (A := A)
            (fun ha2 hx hax hy hay ↦ ⟨ha2, ⟨_, hx, hax⟩, ⟨_, hy, hay⟩⟩)
            hcol_N1_N1 hcol_A_X hcol_A_Y ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩ hyx.symm
          refine ⟨x₀.1, ⟨x₀, hx₀, rfl⟩, p.reverse, hp_rb.reverse, fun col hcol ↦ ?_⟩
          rw [Walk.edgeList_reverse, List.map_reverse, List.mem_reverse] at hcol
          exact hp_bd col hcol) hu hv
  have hlegB₁ : ∀ {b : V}, b ∈ B → ∃ s ∈ S', ∃ hadj : G.Adj b s,
      (c ⟨s(b, s), hadj⟩).val = k + 4 := fun {b} hb ↦ by
    have hspec := hD.2.exists_two_adj_mem_stepNeighborSet_one hb.1
    have hs : footB b ∈ S' := Or.inl (Or.inr (by simpa [footB, hb] using hspec.choose_spec.1))
    obtain ⟨_, _, _, hadj₁, _⟩ := hspec.choose_spec.2
    exact ⟨footB b, hs, by simpa [footB, hb] using hadj₁,
      by simp [c, twoStepEdgeColoring, twoStepPairColor, hb, Set.disjoint_left.mp hS'B hs]⟩
  have hlegB₂ : ∀ {b : V}, b ∈ B → ∃ s ∈ S', ∃ hadj : G.Adj b s,
      (c ⟨s(b, s), hadj⟩).val = k + 5 := fun {b} hb ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hbx₁, hbx₂⟩ :=
      hD.2.exists_two_adj_mem_stepNeighborSet_one hb.1
    by_cases h1 : x₁ = footB b
    · have hs : x₂ ∈ S' := Or.inl (Or.inr hx₂)
      have hne : x₂ ≠ footB b := fun h2 ↦ hx12 (h1.trans h2.symm)
      exact ⟨x₂, hs, hbx₂,
        by simp [c, twoStepEdgeColoring, twoStepPairColor, hb, Set.disjoint_left.mp hS'B hs, hne]⟩
    · have hs : x₁ ∈ S' := Or.inl (Or.inr hx₁)
      exact ⟨x₁, hs, hbx₁,
        by simp [c, twoStepEdgeColoring, twoStepPairColor, hb, Set.disjoint_left.mp hS'B hs, h1]⟩
  have hcoverV : ∀ v : V, v ∈ S' ∨ v ∈ B := fun v ↦ by
    rcases (hD.2.1.union_stepNeighborSet_two ▸ Set.mem_univ v) with (hvD | hv1) | hv2
    · exact Or.inl (Or.inl (Or.inl hvD))
    · exact Or.inl (Or.inl (Or.inr hv1))
    · exact if hvA : v ∈ A then Or.inl (Or.inr hvA) else Or.inr ⟨hv2, hvA⟩
  rw [isKRainbowConnected_iff]
  refine ⟨c, isRainbowConnectedColoring_iff_forall.mpr fun u v ↦ ?_⟩
  rcases hcoverV u with huS | huB <;> rcases hcoverV v with hvS | hvB
  · obtain ⟨p, hp_rb, _⟩ := hS'_walk huS hvS; exact ⟨p, hp_rb⟩
  · obtain ⟨s, hs, hadj, hc_edge⟩ := hlegB₁ hvB
    obtain ⟨q, hq_rb, hq_le⟩ := hS'_walk hs huS
    obtain ⟨hrb, _⟩ := prepend_rainbow_walk hadj q hq_rb
      (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) hc_edge le_rfl
    exact ⟨(Walk.cons hadj q).reverse, hrb.reverse⟩
  · obtain ⟨s, hs, hadj, hc_edge⟩ := hlegB₁ huB
    obtain ⟨q, hq_rb, hq_le⟩ := hS'_walk hs hvS
    obtain ⟨hrb, _⟩ := prepend_rainbow_walk hadj q hq_rb
      (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) hc_edge le_rfl
    exact ⟨Walk.cons hadj q, hrb⟩
  · obtain ⟨s₁, hs₁, h₁, hc₁⟩ := hlegB₁ huB; obtain ⟨s₂, hs₂, h₂, hc₂⟩ := hlegB₂ hvB
    obtain ⟨q, hq_rb, hq_le⟩ := hS'_walk hs₁ hs₂
    obtain ⟨p, hp_rb, _⟩ := sandwich_rainbow_walk h₁ h₂ q hq_rb
      (fun col hm ↦ Nat.lt_succ_of_le (hq_le col hm)) hc₁ hc₂
    exact ⟨p, hp_rb⟩

/-- For any connected two-way two-step dominating set `D` of `G`,
`G.rainbowConnectionNumber ≤ (G.induce D).rainbowConnectionNumber + 6`. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.rainbowConnectionNumber_le {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayTwoStepDominatingSet G D) :
    G.rainbowConnectionNumber ≤ (G.induce D).rainbowConnectionNumber + 6 := by
  by_cases htop : (G.induce D).rainbowConnectionNumber = ⊤
  · rw [htop]; simp
  · have hk : (G.induce D).IsKRainbowConnected (G.induce D).rainbowConnectionNumber.toNat :=
      rainbowConnectionNumber_le_iff_isKRainbowConnected.mp (ENat.natCast_toNat htop).symm.le
    calc G.rainbowConnectionNumber
        ≤ (((G.induce D).rainbowConnectionNumber.toNat + 6 : ℕ) : ℕ∞) :=
          (hD.isKRainbowConnected_add_six hk).rainbowConnectionNumber_le
      _ = ((G.induce D).rainbowConnectionNumber.toNat : ℕ∞) + 6 := by norm_cast
      _ = (G.induce D).rainbowConnectionNumber + 6 := by rw [ENat.natCast_toNat htop]

/-- Natural-number form of
`IsConnectedTwoWayTwoStepDominatingSet.rainbowConnectionNumber_le` on finite graphs. -/
theorem IsConnectedTwoWayTwoStepDominatingSet.toNat_rainbowConnectionNumber_le [Finite V]
    {G : SimpleGraph V} {D : Set V} (hD : IsConnectedTwoWayTwoStepDominatingSet G D) :
    G.rainbowConnectionNumber.toNat ≤ (G.induce D).rainbowConnectionNumber.toNat + 6 := by
  have hneD : (G.induce D).rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hD.1.preconnected
  have hcast : (((G.induce D).rainbowConnectionNumber.toNat + 6 : ℕ) : ℕ∞) =
      (G.induce D).rainbowConnectionNumber + 6 := by
    rw [Nat.cast_add, ENat.natCast_toNat hneD]; rfl
  exact ENat.toNat_le_of_le_natCast (hD.rainbowConnectionNumber_le.trans_eq hcast.symm)

end TwoWayTwoStepRainbowBound

/-! ### 4. Intended-Domain Benchmarks and Separation Witnesses on $C_6$ -/

section Benchmarks

private lemma mem_stepNeighborSet_one_of_adj_notMem {V : Type*} {G : SimpleGraph V} {D : Set V}
    {v d : V} (hd : d ∈ D) (hadj : G.Adj d v) (hv : v ∉ D) :
    v ∈ G.stepNeighborSet 1 D := by
  rw [stepNeighborSet_one, Set.mem_sdiff, mem_setNeighborSet]; exact ⟨⟨d, hd, hadj⟩, hv⟩

private lemma mem_stepNeighborSet_two_of_adj_notMem {V : Type*} {G : SimpleGraph V} {D : Set V}
    {z x : V} (hx : x ∈ G.stepNeighborSet 1 D) (hadj : G.Adj z x) (hz : z ∉ D)
    (hnadj : ∀ d ∈ D, ¬ G.Adj z d) : z ∈ G.stepNeighborSet 2 D := by
  have hle : G.edistToSet z D ≤ 2 := by
    have h := hadj.edistToSet_le_add_one D; rw [mem_stepNeighborSet.mp hx] at h
    exact h.trans_eq (by norm_cast)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
  have hm_le : m ≤ 2 := Nat.cast_le.mp (hm.trans_le hle)
  have hm_ne0 : m ≠ 0 := by rintro rfl; exact hz (edistToSet_eq_zero_iff.mp hm.symm)
  have hm_ne1 : m ≠ 1 := by
    rintro rfl; have hz1 : z ∈ G.stepNeighborSet 1 D := hm.symm
    rw [stepNeighborSet_one, Set.mem_sdiff, mem_setNeighborSet] at hz1
    obtain ⟨d, hd, hdz⟩ := hz1.1; exact hnadj d hd hdz.symm
  rw [mem_stepNeighborSet, ← hm]; exact_mod_cast (by omega : m = 2)

private lemma connected_induce_cycleGraph_six_pair :
    ((cycleGraph 6).induce ({0, 1} : Set (Fin 6))).Connected := by
  have hEq : ({0, 1} : Set (Fin 6)) = insert (1 : Fin 6) ({0} : Set (Fin 6)) := by
    ext x; simp [or_comm]
  rw [hEq]
  exact ((cycleGraph 6).connected_induce_singleton 0).induce_insert_of_adj
    (Set.mem_singleton 0) (TauCeti.cycleGraph_adj_add_one (by omega) 0)

private lemma minDegree_cycleGraph_six : (cycleGraph 6).minDegree = 2 := by decide

/-- Separation witness on `cycleGraph 6`: `{0, 1}` is a connected $2$-step dominating set with
`pendantSet (cycleGraph 6) ⊆ {0, 1}`, yet `{0, 1}` is not a two-way two-step dominating set
because `3 ∈ N^2({0, 1})` has only `2` as a neighbor in `N^1({0, 1})`. -/
theorem not_isTwoWayTwoStepDominatingSet_cycleGraph_six_pair :
    (cycleGraph 6).IsConnectedStepDominatingSet 2 ({0, 1} : Set (Fin 6)) ∧
      pendantSet (cycleGraph 6) ⊆ ({0, 1} : Set (Fin 6)) ∧
      (3 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 2 ({0, 1} : Set (Fin 6)) ∧
      ¬ IsTwoWayTwoStepDominatingSet (cycleGraph 6) ({0, 1} : Set (Fin 6)) := by
  set D : Set (Fin 6) := {0, 1}
  have h2_N1 : (2 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 1 D :=
    mem_stepNeighborSet_one_of_adj_notMem (by simp [D])
      (TauCeti.cycleGraph_adj_add_one (by omega) 1) (by decide)
  have h5_N1 : (5 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 1 D :=
    mem_stepNeighborSet_one_of_adj_notMem (by simp [D])
      (TauCeti.cycleGraph_adj_add_one (by omega) 5).symm (by decide)
  have h3_N2 : (3 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 2 D :=
    mem_stepNeighborSet_two_of_adj_notMem h2_N1
      (TauCeti.cycleGraph_adj_add_one (by omega) 2).symm (by decide) fun d hd ↦ by
        rcases Set.mem_insert_iff.mp hd with rfl | hd1 <;>
          [decide; (rw [Set.mem_singleton_iff.mp hd1]; decide)]
  have h4_N2 : (4 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 2 D :=
    mem_stepNeighborSet_two_of_adj_notMem h5_N1
      (TauCeti.cycleGraph_adj_add_one (by omega) 4) (by decide) fun d hd ↦ by
        rcases Set.mem_insert_iff.mp hd with rfl | hd1 <;>
          [decide; (rw [Set.mem_singleton_iff.mp hd1]; decide)]
  have hstep : (cycleGraph 6).IsStepDominatingSet 2 D := fun v ↦ by
    fin_cases v
    · exact (edistToSet_eq_zero_iff.mpr (by simp [D])).trans_le zero_le
    · exact (edistToSet_eq_zero_iff.mpr (by simp [D])).trans_le zero_le
    · exact (mem_stepNeighborSet.mp h2_N1).trans_le (by decide)
    · exact (mem_stepNeighborSet.mp h3_N2).trans_le le_rfl
    · exact (mem_stepNeighborSet.mp h4_N2).trans_le le_rfl
    · exact (mem_stepNeighborSet.mp h5_N1).trans_le (by decide)
  have hpen : pendantSet (cycleGraph 6) ⊆ D :=
    (pendantSet_eq_empty_of_two_le_minDegree (by rw [minDegree_cycleGraph_six])).trans_subset
      (Set.empty_subset D)
  refine ⟨⟨connected_induce_cycleGraph_six_pair, hstep⟩, hpen, h3_N2, fun h2w ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, h3x₁, h3x₂⟩ :=
    h2w.exists_two_adj_mem_stepNeighborSet_one h3_N2
  have h4_notN1 : (4 : Fin 6) ∉ (cycleGraph 6).stepNeighborSet 1 D :=
    Set.disjoint_right.mp ((cycleGraph 6).disjoint_stepNeighborSet (by omega) D) h4_N2
  have honly2 : ∀ {x : Fin 6}, x ∈ (cycleGraph 6).stepNeighborSet 1 D →
      (cycleGraph 6).Adj 3 x → x = 2 := fun {x} hx h3x ↦ by
    fin_cases x <;> first | rfl | exact absurd h3x (by decide) | exact (h4_notN1 hx).elim
  exact hx12 ((honly2 hx₁ h3x₁).trans (honly2 hx₂ h3x₂).symm)

/-- Intended-domain witness on `cycleGraph 6`: `{0, 1, 2}` is a connected two-way two-step
dominating set that is not a $1$-step dominating set (`4 ∈ N^2({0, 1, 2})`), and satisfies the
$+6$ rainbow connection upper bound relative to `(cycleGraph 6).induce {0, 1, 2}`. -/
theorem isConnectedTwoWayTwoStepDominatingSet_cycleGraph_six_triple :
    IsConnectedTwoWayTwoStepDominatingSet (cycleGraph 6) ({0, 1, 2} : Set (Fin 6)) ∧
      (4 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 2 ({0, 1, 2} : Set (Fin 6)) ∧
      ¬ (cycleGraph 6).IsStepDominatingSet 1 ({0, 1, 2} : Set (Fin 6)) ∧
      (cycleGraph 6).rainbowConnectionNumber = 3 ∧
      (cycleGraph 6).rainbowConnectionNumber ≤
        ((cycleGraph 6).induce ({0, 1, 2} : Set (Fin 6))).rainbowConnectionNumber + 6 := by
  set D : Set (Fin 6) := {0, 1, 2}
  have hind : ((cycleGraph 6).induce D).Connected := by
    have hEq : D = insert (2 : Fin 6) ({0, 1} : Set (Fin 6)) := by
      ext x; simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hEq ▸ connected_induce_cycleGraph_six_pair.induce_insert_of_adj (by simp)
      (TauCeti.cycleGraph_adj_add_one (by omega) 1)
  have h3_N1 : (3 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 1 D :=
    mem_stepNeighborSet_one_of_adj_notMem (by simp [D])
      (TauCeti.cycleGraph_adj_add_one (by omega) 2) (by decide)
  have h5_N1 : (5 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 1 D :=
    mem_stepNeighborSet_one_of_adj_notMem (by simp [D])
      (TauCeti.cycleGraph_adj_add_one (by omega) 5).symm (by decide)
  have h4_N2 : (4 : Fin 6) ∈ (cycleGraph 6).stepNeighborSet 2 D :=
    mem_stepNeighborSet_two_of_adj_notMem h3_N1
      (TauCeti.cycleGraph_adj_add_one (by omega) 3).symm (by decide) fun d hd ↦ by
        rcases Set.mem_insert_iff.mp hd with rfl | hd12
        · decide
        · rcases Set.mem_insert_iff.mp hd12 with rfl | hd2 <;>
            [decide; (rw [Set.mem_singleton_iff.mp hd2]; decide)]
  have hstep : (cycleGraph 6).IsStepDominatingSet 2 D := fun v ↦ by
    fin_cases v
    · exact (edistToSet_eq_zero_iff.mpr (by simp [D])).trans_le zero_le
    · exact (edistToSet_eq_zero_iff.mpr (by simp [D])).trans_le zero_le
    · exact (edistToSet_eq_zero_iff.mpr (by simp [D])).trans_le zero_le
    · exact (mem_stepNeighborSet.mp h3_N1).trans_le (by decide)
    · exact (mem_stepNeighborSet.mp h4_N2).trans_le le_rfl
    · exact (mem_stepNeighborSet.mp h5_N1).trans_le (by decide)
  have hN2_only4 : ∀ v ∈ (cycleGraph 6).stepNeighborFinset 2 D, v = (4 : Fin 6) := fun v hv ↦ by
    rw [← Finset.mem_coe, coe_stepNeighborFinset] at hv
    fin_cases v
    · exact absurd ((edistToSet_eq_zero_iff.mpr (by simp [D])).symm.trans hv) (by decide)
    · exact absurd ((edistToSet_eq_zero_iff.mpr (by simp [D])).symm.trans hv) (by decide)
    · exact absurd ((edistToSet_eq_zero_iff.mpr (by simp [D])).symm.trans hv) (by decide)
    · exact absurd ((mem_stepNeighborSet.mp h3_N1).symm.trans hv) (by decide)
    · rfl
    · exact absurd ((mem_stepNeighborSet.mp h5_N1).symm.trans hv) (by decide)
  have h2w : IsConnectedTwoWayTwoStepDominatingSet (cycleGraph 6) D := by
    refine IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree
      ⟨hind, hstep⟩ (by rw [minDegree_cycleGraph_six]) fun v hv ↦ ?_
    obtain rfl := hN2_only4 v hv
    have hemp : (cycleGraph 6).neighborFinset 4 ∩ (cycleGraph 6).stepNeighborFinset 2 D = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        exact (cycleGraph 6).loopless.irrefl 4 (hN2_only4 w hw.2 ▸ hw.1)
    rw [hemp, Finset.card_empty, minDegree_cycleGraph_six]
  have hnot1 : ¬ (cycleGraph 6).IsStepDominatingSet 1 D := fun h1 ↦ by
    have hle : (cycleGraph 6).edistToSet 4 D ≤ 1 := h1 4
    rw [mem_stepNeighborSet.mp h4_N2] at hle
    exact absurd hle (by decide)
  have hrc : (cycleGraph 6).rainbowConnectionNumber = 3 := by
    simpa using rainbowConnectionNumber_cycleGraph (k := 6) (by omega)
  exact ⟨h2w, h4_N2, hnot1, hrc, h2w.rainbowConnectionNumber_le⟩

end Benchmarks

end Papers.arxiv_1010_2296
