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

public import PaperLib.Combinatorics.Domination.StepDomination
public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Two-Way Dominating Sets and Rainbow Connection Upper Bounds

This module formalizes pendant and isolated vertices, the pendant count $\mathrm{pen}(G)$,
two-way and connected two-way dominating sets, the spanning-forest bipartition decomposition of
non-isolated vertices, and the rainbow connection number upper bounds from Sections 1.1, 2, and
3.1 of Chandran, Das, Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Pendant and isolated vertices (`IsPendantVertex`, `IsIsolatedVertex`,
   `pendantSet`, `pendantFinset`, `pendantCount`)**:
   cardinality-free characterizations without finiteness or decidability hypotheses, equivalence
   with `SimpleGraph.degree` on finite decidable graphs, vanishing under $\delta(G) \ge 2$, and
   graph-isomorphism invariance.
2. **Two-way dominating sets (`IsTwoWayDominatingSet`,
   `IsConnectedTwoWayDominatingSet`)**: dominating sets containing every pendant vertex
   of $G$, automatic promotion of (connected) dominating sets when $\delta(G) \ge 2$, and existence
   of two edge-disjoint simple paths into $D$ from every vertex outside $D$.
3. **Non-isolated bipartition (`exists_isolated_and_bipartition`)**: for any simple
   graph $H$, partitions $V(H)$ into its isolated-vertex set $Z$ and two disjoint sets $X, Y$ such
   that every vertex in $X$ has an $H$-neighbor in $Y$ and every vertex in $Y$ has an $H$-neighbor
   in $X$.
4. **Connected two-way domination bound**: for any connected two-way dominating set $D$ of $G$,
   $\mathrm{rc}(G) \le \mathrm{rc}(G[D]) + 3$, together with the corollaries
   $\mathrm{rc}(G) \le \gamma_{\mathrm{c}}(G) + 2$ when $\delta(G) \ge 2$ and
   $\mathrm{rc}(G) \le \gamma_{\mathrm{c}}(G) + \mathrm{pen}(G) + 2$ for every finite connected
   graph $G$.

## Main declarations

- **Pendant and isolated vertices**:
  `IsPendantVertex`, `isPendantVertex_iff_existsUnique_adj`,
  `exists_adj_ne_of_adj_of_not_isPendantVertex`,
  `isPendantVertex_iff_degree_eq_one`,
  `not_isPendantVertex_of_two_le_minDegree`,
  `IsIsolatedVertex`, `isIsolatedVertex_iff_forall_not_adj`,
  `exists_adj_of_not_isIsolatedVertex`,
  `isIsolatedVertex_iff_degree_eq_zero`,
  `pendantSet`, `pendantFinset`, `pendantCount`,
  `pendantCount_eq_card_filter_degree_eq_one`, `Iso.pendantCount_eq`.
- **Two-way dominating sets**:
  `IsTwoWayDominatingSet`, `IsConnectedTwoWayDominatingSet`,
  `IsConnectedTwoWayDominatingSet.isConnectedDominatingSet`,
  `IsConnectedTwoWayDominatingSet.connected`,
  `IsConnectedTwoWayDominatingSet.nonempty`,
  `Iso.isTwoWayDominatingSet_image_iff`,
  `Iso.isConnectedTwoWayDominatingSet_image_iff`,
  `IsDominatingSet.isTwoWayDominatingSet_of_two_le_minDegree`,
  `IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree`,
  `IsTwoWayDominatingSet.exists_edgeDisjoint_paths_to_set`.
- **Bipartition of non-isolated vertices**:
  `exists_isolated_and_bipartition`.
- **Rainbow connection bounds and benchmarks**:
  `IsConnectedTwoWayDominatingSet.isKRainbowConnected_add_three`,
  `IsConnectedTwoWayDominatingSet.rainbowConnectionNumber_le`,
  `IsConnectedTwoWayDominatingSet.toNat_rainbowConnectionNumber_le`,
  `Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two`,
  `Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_two`,
  `Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two`,
  `Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two`,
  `isPendantVertex_pathGraph_four_zero`,
  `not_isPendantVertex_pathGraph_four_one`,
  `pendantCount_pathGraph_four`,
  `not_isTwoWayDominatingSet_pathGraph_four_interior`,
  `isConnectedTwoWayDominatingSet_cycleGraph_five_triple`,
  `minDegree_cycleGraph_five`.

## Source correspondence

Corresponds to Sections 1.1, 2, and 3.1 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Table 1 and Section 1.1 (Definition 1, lines 95 and 115–117):
  `IsPendantVertex`, `IsIsolatedVertex`, `pendantSet`, `pendantFinset`, `pendantCount`,
  `isPendantVertex_iff_degree_eq_one`, `isIsolatedVertex_iff_degree_eq_zero`,
  `pendantCount_eq_card_filter_degree_eq_one`.
- Section 2 (Definition 8 and Remark 1, lines 152–158):
  `IsTwoWayDominatingSet`, `IsConnectedTwoWayDominatingSet`,
  `IsDominatingSet.isTwoWayDominatingSet_of_two_le_minDegree`,
  `IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree`,
  `IsTwoWayDominatingSet.exists_edgeDisjoint_paths_to_set`.
- Theorem 1 and Section 3.1 (lines 160–164 and 282–290):
  `exists_isolated_and_bipartition`,
  `IsConnectedTwoWayDominatingSet.isKRainbowConnected_add_three`,
  `IsConnectedTwoWayDominatingSet.rainbowConnectionNumber_le`,
  `IsConnectedTwoWayDominatingSet.toNat_rainbowConnectionNumber_le`.
- Corollary 2 (lines 172–179):
  `Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two`,
  `Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_two`.
- Corollary 3 (lines 181–187):
  `Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two`,
  `Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two`.
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Pendant Vertices, Isolated Vertices, and Pendant Count -/

section PendantAndIsolated

variable {V W : Type*}

/-- A vertex `v` in a simple graph `G` is a **pendant vertex** if its open neighborhood
`G.neighborSet v` has extended cardinality `1`. -/
def IsPendantVertex (G : SimpleGraph V) (v : V) : Prop :=
  (G.neighborSet v).encard = 1

/-- A vertex `v` in a simple graph `G` is an **isolated vertex** if its open neighborhood
`G.neighborSet v` is empty. -/
def IsIsolatedVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.neighborSet v = ∅

theorem isPendantVertex_def (G : SimpleGraph V) (v : V) :
    IsPendantVertex G v = ((G.neighborSet v).encard = 1) := rfl

@[grind =] theorem isPendantVertex_iff {G : SimpleGraph V} {v : V} :
    IsPendantVertex G v ↔ (G.neighborSet v).encard = 1 := Iff.rfl

theorem isIsolatedVertex_def (G : SimpleGraph V) (v : V) :
    IsIsolatedVertex G v = (G.neighborSet v = ∅) := rfl

@[grind =] theorem isIsolatedVertex_iff {G : SimpleGraph V} {v : V} :
    IsIsolatedVertex G v ↔ G.neighborSet v = ∅ := Iff.rfl

/-- A vertex `v` is pendant in `G` if and only if it has a unique neighbor in `G`. -/
theorem isPendantVertex_iff_existsUnique_adj {G : SimpleGraph V} {v : V} :
    IsPendantVertex G v ↔ ∃! w : V, G.Adj v w := by
  rw [isPendantVertex_iff, Set.encard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_, fun u hu ↦ ?_⟩, fun ⟨w, hw, huniq⟩ ↦ ⟨w, ?_⟩⟩
  · have hmem : w ∈ G.neighborSet v := hw ▸ Set.mem_singleton w
    exact hmem
  · have hmem : u ∈ ({w} : Set V) := hw ▸ hu
    exact Set.mem_singleton_iff.mp hmem
  · ext u
    exact ⟨fun hu ↦ Set.mem_singleton_iff.mpr (huniq u hu),
      fun hu ↦ Set.mem_singleton_iff.mp hu ▸ hw⟩

/-- Every pendant vertex has a unique neighbor in `G`. -/
theorem IsPendantVertex.existsUnique_adj {G : SimpleGraph V} {v : V}
    (hv : IsPendantVertex G v) : ∃! w : V, G.Adj v w :=
  isPendantVertex_iff_existsUnique_adj.mp hv

/-- If `v` is adjacent to `w` and is not a pendant vertex of `G`, then `v` has a second neighbor
distinct from `w`. -/
theorem exists_adj_ne_of_adj_of_not_isPendantVertex {G : SimpleGraph V} {v w : V}
    (hadj : G.Adj v w) (hnp : ¬ IsPendantVertex G v) : ∃ u : V, u ≠ w ∧ G.Adj v u := by
  by_contra! hall
  refine hnp (isPendantVertex_iff_existsUnique_adj.mpr ⟨w, hadj, fun u hu ↦ ?_⟩)
  by_contra huw
  exact hall u huw hu

/-- A vertex `v` is isolated in `G` if and only if it has no neighbors in `G`. -/
theorem isIsolatedVertex_iff_forall_not_adj {G : SimpleGraph V} {v : V} :
    IsIsolatedVertex G v ↔ ∀ w : V, ¬ G.Adj v w := by
  rw [isIsolatedVertex_iff, Set.eq_empty_iff_forall_notMem]
  rfl

/-- Any non-isolated vertex has at least one neighbor in `G`. -/
theorem exists_adj_of_not_isIsolatedVertex {G : SimpleGraph V} {v : V}
    (h : ¬ IsIsolatedVertex G v) : ∃ w : V, G.Adj v w := by
  by_contra! hall
  exact h (isIsolatedVertex_iff_forall_not_adj.mpr hall)

theorem Adj.not_isIsolatedVertex_left {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ¬ IsIsolatedVertex G u :=
  fun hiso ↦ isIsolatedVertex_iff_forall_not_adj.mp hiso v h

theorem Adj.not_isIsolatedVertex_right {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ¬ IsIsolatedVertex G v :=
  Adj.not_isIsolatedVertex_left h.symm

@[simp] theorem not_isPendantVertex_bot (v : V) : ¬ IsPendantVertex (⊥ : SimpleGraph V) v := by
  simp [isPendantVertex_iff]

@[simp] theorem isIsolatedVertex_bot (v : V) : IsIsolatedVertex (⊥ : SimpleGraph V) v := by
  simp [isIsolatedVertex_iff]

/-- Graph isomorphisms preserve pendant vertices. -/
@[simp] theorem Iso.isPendantVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} : IsPendantVertex H (e v) ↔ IsPendantVertex G v := by
  rw [isPendantVertex_iff_existsUnique_adj, isPendantVertex_iff_existsUnique_adj]
  refine ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨e.symm w, ?_, fun u hu ↦ ?_⟩,
    fun ⟨u, hu, huniq⟩ ↦ ⟨e u, e.map_adj_iff.mpr hu, fun w hw ↦ ?_⟩⟩
  · exact e.map_adj_iff.mp (by simpa using hw)
  · exact e.injective ((huniq (e u) (e.map_adj_iff.mpr hu)).trans (e.apply_symm_apply w).symm)
  · have heq := huniq (e.symm w) (e.map_adj_iff.mp (by simpa using hw))
    exact (e.apply_symm_apply w).symm.trans (congrArg (fun x ↦ e x) heq)

/-- Graph isomorphisms preserve isolated vertices. -/
@[simp] theorem Iso.isIsolatedVertex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} : IsIsolatedVertex H (e v) ↔ IsIsolatedVertex G v := by
  rw [isIsolatedVertex_iff_forall_not_adj, isIsolatedVertex_iff_forall_not_adj]
  refine ⟨fun h u hu ↦ h (e u) (e.map_adj_iff.mpr hu), fun h w hw ↦ ?_⟩
  exact h (e.symm w) (e.map_adj_iff.mp (by simpa using hw))

/-- On a finite decidable graph, `v` is a pendant vertex if and only if `G.degree v = 1`. -/
theorem isPendantVertex_iff_degree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : IsPendantVertex G v ↔ G.degree v = 1 := by
  rw [isPendantVertex_iff, ← G.card_neighborFinset_eq_degree, ← Nat.cast_eq_one (R := ℕ∞),
    ← Set.encard_coe_eq_coe_finsetCard, G.coe_neighborFinset]

/-- On a finite decidable graph, `v` is an isolated vertex if and only if `G.degree v = 0`. -/
theorem isIsolatedVertex_iff_degree_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : IsIsolatedVertex G v ↔ G.degree v = 0 := by
  rw [isIsolatedVertex_iff, ← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    ← Finset.coe_eq_empty, G.coe_neighborFinset]

/-- Every vertex of a finite graph with minimum degree at least `2` is non-pendant. -/
theorem not_isPendantVertex_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) (v : V) : ¬ IsPendantVertex G v := by
  rw [isPendantVertex_iff_degree_eq_one]
  have hle : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  omega

/-- The set of all pendant vertices of `G`. -/
def pendantSet (G : SimpleGraph V) : Set V :=
  {v : V | IsPendantVertex G v}

theorem pendantSet_def (G : SimpleGraph V) :
    pendantSet G = {v : V | IsPendantVertex G v} := rfl

@[simp, grind =] theorem mem_pendantSet {G : SimpleGraph V} {v : V} :
    v ∈ pendantSet G ↔ IsPendantVertex G v := Iff.rfl

@[simp] theorem pendantSet_bot : pendantSet (⊥ : SimpleGraph V) = ∅ := by
  ext v; simp

/-- Graph isomorphisms transport `pendantSet` covariantly. -/
theorem Iso.image_pendantSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e '' pendantSet G = pendantSet H := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (Iso.isPendantVertex_iff e).mpr hv
  · rw [mem_pendantSet, ← Iso.isPendantVertex_iff e, e.apply_symm_apply]
    exact hw

/-- On a finite graph with `2 ≤ G.minDegree`, the pendant-vertex set is empty. -/
theorem pendantSet_eq_empty_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : pendantSet G = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (not_isPendantVertex_of_two_le_minDegree hδ)

/-- The finset of all pendant vertices of a finite graph `G`. -/
noncomputable def pendantFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ pendantSet G)

theorem pendantFinset_def [Fintype V] (G : SimpleGraph V) [DecidablePred (· ∈ pendantSet G)] :
    pendantFinset G = Finset.univ.filter (· ∈ pendantSet G) := by
  ext v; simp [pendantFinset]

@[simp, norm_cast] theorem coe_pendantFinset [Fintype V] (G : SimpleGraph V) :
    (pendantFinset G : Set V) = pendantSet G := by
  ext v; simp [pendantFinset]

@[simp, grind =] theorem mem_pendantFinset [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ pendantFinset G ↔ IsPendantVertex G v := by
  simp [pendantFinset]

/-- On a finite decidable graph, `pendantFinset G` equals the filter of degree-`1` vertices. -/
theorem pendantFinset_eq_filter_degree_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pendantFinset G = Finset.univ.filter fun v ↦ G.degree v = 1 := by
  ext v
  simp [isPendantVertex_iff_degree_eq_one]

/-- The **pendant count** $\mathrm{pen}(G)$ of a simple graph `G`, defined as the natural
cardinality `(pendantSet G).ncard`. -/
noncomputable def pendantCount (G : SimpleGraph V) : ℕ :=
  (pendantSet G).ncard

theorem pendantCount_def (G : SimpleGraph V) :
    pendantCount G = (pendantSet G).ncard := rfl

@[simp] theorem pendantCount_bot : pendantCount (⊥ : SimpleGraph V) = 0 := by
  simp [pendantCount]

/-- On a finite graph, `pendantCount G` equals `(pendantFinset G).card`. -/
theorem pendantCount_eq_card_pendantFinset [Fintype V] (G : SimpleGraph V) :
    pendantCount G = (pendantFinset G).card := by
  rw [pendantCount_def, ← coe_pendantFinset G, Set.ncard_coe_finset]

/-- On a finite decidable graph, `pendantCount G` equals the number of vertices of degree `1`. -/
theorem pendantCount_eq_card_filter_degree_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pendantCount G = (Finset.univ.filter fun v ↦ G.degree v = 1).card := by
  rw [pendantCount_eq_card_pendantFinset, pendantFinset_eq_filter_degree_eq_one]

/-- On a finite graph with `2 ≤ G.minDegree`, `pendantCount G = 0`. -/
theorem pendantCount_eq_zero_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : pendantCount G = 0 := by
  rw [pendantCount_def, pendantSet_eq_empty_of_two_le_minDegree hδ, Set.ncard_empty]

/-- Graph isomorphisms preserve `pendantCount`. -/
theorem Iso.pendantCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    pendantCount G = pendantCount H := by
  rw [pendantCount_def, pendantCount_def, ← Iso.image_pendantSet e,
    Set.ncard_image_of_injective _ e.injective]

end PendantAndIsolated

/-! ### 2. Two-Way Dominating Sets and Edge-Disjoint Paths -/

section TwoWayDomination

variable {V W : Type*}

/-- A vertex set `D` is a **two-way dominating set** of `G` if `D` dominates `G` and contains
every pendant vertex of `G`. -/
def IsTwoWayDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ pendantSet G ⊆ D

/-- A vertex set `D` is a **connected two-way dominating set** of `G` if `G.induce D` is connected
and `D` is a two-way dominating set of `G`. -/
def IsConnectedTwoWayDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  (G.induce D).Connected ∧ IsTwoWayDominatingSet G D

theorem isTwoWayDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsTwoWayDominatingSet G D = (G.IsDominatingSet D ∧ pendantSet G ⊆ D) := rfl

@[grind =] theorem isTwoWayDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    IsTwoWayDominatingSet G D ↔ G.IsDominatingSet D ∧ pendantSet G ⊆ D := Iff.rfl

theorem isConnectedTwoWayDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsConnectedTwoWayDominatingSet G D =
      ((G.induce D).Connected ∧ IsTwoWayDominatingSet G D) := rfl

@[grind =] theorem isConnectedTwoWayDominatingSet_iff {G : SimpleGraph V} {D : Set V} :
    IsConnectedTwoWayDominatingSet G D ↔
      (G.induce D).Connected ∧ IsTwoWayDominatingSet G D := Iff.rfl

/-- Characterization of `IsConnectedTwoWayDominatingSet` in terms of
`SimpleGraph.IsConnectedDominatingSet` and pendant containment. -/
theorem isConnectedTwoWayDominatingSet_iff_isConnectedDominatingSet {G : SimpleGraph V}
    {D : Set V} :
    IsConnectedTwoWayDominatingSet G D ↔ G.IsConnectedDominatingSet D ∧ pendantSet G ⊆ D := by
  rw [isConnectedTwoWayDominatingSet_iff, isTwoWayDominatingSet_iff, isConnectedDominatingSet_iff,
    and_assoc]

@[simp] theorem isTwoWayDominatingSet_univ (G : SimpleGraph V) :
    IsTwoWayDominatingSet G Set.univ :=
  ⟨G.isDominatingSet_univ, Set.subset_univ _⟩

theorem IsTwoWayDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayDominatingSet G D) : G.IsDominatingSet D := hD.1

theorem IsTwoWayDominatingSet.pendantSet_subset {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayDominatingSet G D) : pendantSet G ⊆ D := hD.2

theorem IsTwoWayDominatingSet.not_isPendantVertex_of_notMem {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayDominatingSet G D) {v : V} (hv : v ∉ D) : ¬ IsPendantVertex G v :=
  fun hp ↦ hv (hD.2 hp)

/-- Enlarging a two-way dominating set preserves two-way domination. -/
theorem IsTwoWayDominatingSet.mono {G : SimpleGraph V} {D₁ D₂ : Set V}
    (hD : IsTwoWayDominatingSet G D₁) (hsub : D₁ ⊆ D₂) : IsTwoWayDominatingSet G D₂ :=
  ⟨hD.1.mono hsub, hD.2.trans hsub⟩

/-- Every connected two-way dominating set is a connected dominating set. -/
theorem IsConnectedTwoWayDominatingSet.isConnectedDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayDominatingSet G D) : G.IsConnectedDominatingSet D :=
  (isConnectedTwoWayDominatingSet_iff_isConnectedDominatingSet.mp hD).1

theorem IsConnectedTwoWayDominatingSet.isTwoWayDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayDominatingSet G D) : IsTwoWayDominatingSet G D := hD.2

/-- If `G` admits a connected two-way dominating set, then `G` itself is connected. -/
theorem IsConnectedTwoWayDominatingSet.connected {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayDominatingSet G D) : G.Connected :=
  hD.isConnectedDominatingSet.connected

/-- Every connected two-way dominating set is nonempty. -/
theorem IsConnectedTwoWayDominatingSet.nonempty {G : SimpleGraph V} {D : Set V}
    (hD : IsConnectedTwoWayDominatingSet G D) : D.Nonempty :=
  hD.isConnectedDominatingSet.nonempty

/-- In a connected graph `G`, `Set.univ` is a connected two-way dominating set. -/
theorem Connected.isConnectedTwoWayDominatingSet_univ {G : SimpleGraph V} (hG : G.Connected) :
    IsConnectedTwoWayDominatingSet G Set.univ :=
  isConnectedTwoWayDominatingSet_iff_isConnectedDominatingSet.mpr
    ⟨hG.isConnectedDominatingSet_univ, Set.subset_univ _⟩

/-- Graph isomorphisms preserve two-way dominating sets. -/
theorem Iso.isTwoWayDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsTwoWayDominatingSet H (e '' D) ↔ IsTwoWayDominatingSet G D := by
  rw [isTwoWayDominatingSet_iff, isTwoWayDominatingSet_iff, ← Iso.image_pendantSet e,
    Set.image_subset_image_iff e.injective]
  exact and_congr_left' (e.isDominatingSet_image_iff D)

/-- Graph isomorphisms preserve connected two-way dominating sets. -/
theorem Iso.isConnectedTwoWayDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsConnectedTwoWayDominatingSet H (e '' D) ↔ IsConnectedTwoWayDominatingSet G D :=
  and_congr (e.connected_induce_image_iff D).symm (Iso.isTwoWayDominatingSet_image_iff e D)

/-- When `2 ≤ G.minDegree`, every dominating set of `G` is a two-way dominating set. -/
theorem IsDominatingSet.isTwoWayDominatingSet_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V} (hδ : 2 ≤ G.minDegree)
    (hD : G.IsDominatingSet D) : IsTwoWayDominatingSet G D :=
  ⟨hD, (pendantSet_eq_empty_of_two_le_minDegree hδ).trans_subset (Set.empty_subset D)⟩

/-- When `2 ≤ G.minDegree`, every connected dominating set of `G` is a connected two-way
dominating set. -/
theorem IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V} (hδ : 2 ≤ G.minDegree)
    (hD : G.IsConnectedDominatingSet D) : IsConnectedTwoWayDominatingSet G D :=
  isConnectedTwoWayDominatingSet_iff_isConnectedDominatingSet.mpr
    ⟨hD, (pendantSet_eq_empty_of_two_le_minDegree hδ).trans_subset (Set.empty_subset D)⟩

/-- For any two-way dominating set `D` of `G`, every vertex `v ∉ D` has at least two edge-disjoint
simple paths in `G` from `v` to vertices of `D`. -/
theorem IsTwoWayDominatingSet.exists_edgeDisjoint_paths_to_set {G : SimpleGraph V} {D : Set V}
    (hD : IsTwoWayDominatingSet G D) {v : V} (hv : v ∉ D) :
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, ∃ p₁ : G.Walk v d₁, ∃ p₂ : G.Walk v d₂,
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.edges.Disjoint p₂.edges := by
  obtain ⟨d₁, hd₁_mem, hadj₁⟩ := (G.isDominatingSet_iff D).mp hD.1 v hv
  obtain ⟨w, hwd₁, hadjw⟩ :=
    exists_adj_ne_of_adj_of_not_isPendantVertex hadj₁ (hD.not_isPendantVertex_of_notMem hv)
  have hp₁ : hadj₁.toWalk.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj₁])
  have hne_vw : s(v, d₁) ≠ s(v, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hwd₁ rfl
    · exact G.ne_of_adj hadjw rfl
  by_cases hw : w ∈ D
  · refine ⟨d₁, hd₁_mem, w, hw, hadj₁.toWalk, hadjw.toWalk, hp₁,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadjw]), ?_⟩
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.disjoint_singleton,
      List.mem_singleton]
    exact hne_vw.symm
  · obtain ⟨d₂, hd₂_mem, hadj₂⟩ := (G.isDominatingSet_iff D).mp hD.1 w hw
    have hvd₂ : v ≠ d₂ := fun heq ↦ hv (heq ▸ hd₂_mem)
    have hp₂ : (Walk.cons hadjw hadj₂.toWalk).IsPath := by
      refine Walk.IsPath.cons
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj₂])) ?_
      simp [G.ne_of_adj hadjw, hvd₂]
    have hne_wd₂ : s(v, d₁) ≠ s(w, d₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact G.ne_of_adj hadjw rfl
      · exact hvd₂ rfl
    refine ⟨d₁, hd₁_mem, d₂, hd₂_mem, hadj₁.toWalk, Walk.cons hadjw hadj₂.toWalk, hp₁, hp₂, ?_⟩
    simp [Adj.toWalk, hne_vw, hne_wd₂]

end TwoWayDomination

/-! ### 3. Spanning-Forest Bipartition of Non-Isolated Vertices -/

section IsolatedAndBipartition

variable {W : Type*}

private lemma exists_adj_dist_eq_of_dist_eq_succ {H : SimpleGraph W} {r w : W} {d : ℕ}
    (hrw : H.Reachable r w) (hdist : H.dist r w = d + 1) :
    ∃ u : W, H.Adj w u ∧ H.dist r u = d := by
  have hedist_rw : H.edist r w = ((d + 1 : ℕ) : ℕ∞) := by
    rw [← hdist]
    exact (ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr hrw)).symm
  have hedist_wr : H.edist w r = ((d + 1 : ℕ) : ℕ∞) := by
    rwa [edist_comm]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hedist_wr
  cases p with
  | nil => simp at hp
  | @cons _ u _ hadj q =>
    have hq : q.length = d := by simpa [Walk.length_cons] using hp
    have hle_edist : H.edist r u ≤ (d : ℕ∞) :=
      q.reverse.edist_le.trans_eq (by simp [hq])
    have hne_top : H.edist r u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle_edist
    have hle : H.dist r u ≤ d := by
      have h := ENat.toNat_le_toNat hle_edist (ENat.natCast_ne_top d)
      simpa [SimpleGraph.dist] using h
    have hge : d ≤ H.dist r u := by
      have htri : H.edist r w ≤ H.edist r u + H.edist u w := H.edist_triangle
      rw [hedist_rw, edist_eq_one_iff_adj.mpr hadj.symm, ← ENat.natCast_toNat hne_top] at htri
      have htri' : d + 1 ≤ H.dist r u + 1 := by exact_mod_cast htri
      omega
    exact ⟨u, hadj, le_antisymm hle hge⟩

/-- Every simple graph `H` admits a partition of its vertex set into the isolated-vertex set
`Z = {w | IsIsolatedVertex H w}` and two disjoint sets `X` and `Y` such that every vertex in `X`
has an `H`-neighbor in `Y` and every vertex in `Y` has an `H`-neighbor in `X` (constructed via
even/odd distance parity from a chosen representative in each connected component of `H`). -/
theorem exists_isolated_and_bipartition (H : SimpleGraph W) :
    ∃ X Y : Set W,
      Disjoint X Y ∧
      Disjoint X {w : W | IsIsolatedVertex H w} ∧
      Disjoint Y {w : W | IsIsolatedVertex H w} ∧
      X ∪ Y = {w : W | IsIsolatedVertex H w}ᶜ ∧
      X ∪ Y ∪ {w : W | IsIsolatedVertex H w} = Set.univ ∧
      (∀ x ∈ X, ∃ y ∈ Y, H.Adj x y) ∧
      (∀ y ∈ Y, ∃ x ∈ X, H.Adj y x) := by
  classical
  let rep : H.ConnectedComponent → W := fun c ↦ c.exists_rep.choose
  have hrep : ∀ c : H.ConnectedComponent, H.connectedComponentMk (rep c) = c :=
    fun c ↦ c.exists_rep.choose_spec
  have hreach : ∀ w : W, H.Reachable (rep (H.connectedComponentMk w)) w :=
    fun w ↦ ConnectedComponent.exact (hrep (H.connectedComponentMk w))
  let X : Set W :=
    {w : W | ¬ IsIsolatedVertex H w ∧ Even (H.dist (rep (H.connectedComponentMk w)) w)}
  let Y : Set W :=
    {w : W | ¬ IsIsolatedVertex H w ∧ Odd (H.dist (rep (H.connectedComponentMk w)) w)}
  have hXY_disj : Disjoint X Y :=
    Set.disjoint_left.mpr fun w hx hy ↦ (Nat.not_odd_iff_even.mpr hx.2) hy.2
  have hXZ_disj : Disjoint X {w : W | IsIsolatedVertex H w} :=
    Set.disjoint_left.mpr fun _ hx hz ↦ hx.1 hz
  have hYZ_disj : Disjoint Y {w : W | IsIsolatedVertex H w} :=
    Set.disjoint_left.mpr fun _ hy hz ↦ hy.1 hz
  have hXY_union : X ∪ Y = {w : W | IsIsolatedVertex H w}ᶜ := by
    ext w
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, X, Y]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hni ↦
      (Nat.even_or_odd (H.dist (rep (H.connectedComponentMk w)) w)).imp
        (fun he ↦ ⟨hni, he⟩) (fun ho ↦ ⟨hni, ho⟩)⟩
  have huniv : X ∪ Y ∪ {w : W | IsIsolatedVertex H w} = Set.univ := by
    rw [hXY_union, Set.compl_union_self]
  refine ⟨X, Y, hXY_disj, hXZ_disj, hYZ_disj, hXY_union, huniv, ?_, ?_⟩
  · rintro x ⟨hx_ni, hx_even⟩
    set r := rep (H.connectedComponentMk x)
    rcases eq_or_ne (H.dist r x) 0 with hd0 | hd_pos
    · have hedist0 : H.edist r x = 0 := by
        have hne : H.edist r x ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hreach x)
        rw [← ENat.natCast_toNat hne]
        exact_mod_cast hd0
      have hrx : r = x := edist_eq_zero_iff.mp hedist0
      obtain ⟨y, hadj⟩ := exists_adj_of_not_isIsolatedVertex hx_ni
      have hcomp : H.connectedComponentMk y = H.connectedComponentMk x :=
        ConnectedComponent.eq.mpr hadj.symm.reachable
      have hdist1 : H.dist (rep (H.connectedComponentMk y)) y = 1 := by
        rw [hcomp]
        change H.dist r y = 1
        rw [hrx, SimpleGraph.dist, edist_eq_one_iff_adj.mpr hadj]
        rfl
      exact ⟨y, ⟨Adj.not_isIsolatedVertex_right hadj, hdist1 ▸ odd_one⟩, hadj⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos
      obtain ⟨y, hadj, hdy⟩ := exists_adj_dist_eq_of_dist_eq_succ (hreach x) hd
      have hcomp : H.connectedComponentMk y = H.connectedComponentMk x :=
        ConnectedComponent.eq.mpr hadj.symm.reachable
      have hodd : Odd d := by
        rw [hd, Nat.even_add_one, Nat.not_even_iff_odd] at hx_even
        exact hx_even
      refine ⟨y, ⟨Adj.not_isIsolatedVertex_right hadj, ?_⟩, hadj⟩
      rw [hcomp]
      change Odd (H.dist r y)
      exact hdy ▸ hodd
  · rintro y ⟨_, hy_odd⟩
    set r := rep (H.connectedComponentMk y)
    have hd_ne : H.dist r y ≠ 0 := by
      rintro hd0
      rw [hd0] at hy_odd
      exact Nat.not_odd_zero hy_odd
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
    obtain ⟨x, hadj, hdx⟩ := exists_adj_dist_eq_of_dist_eq_succ (hreach y) hd
    have hcomp : H.connectedComponentMk x = H.connectedComponentMk y :=
      ConnectedComponent.eq.mpr hadj.symm.reachable
    have heven : Even d := by
      rw [hd, Nat.odd_add_one, Nat.not_odd_iff_even] at hy_odd
      exact hy_odd
    refine ⟨x, ⟨Adj.not_isIsolatedVertex_right hadj, ?_⟩, hadj⟩
    rw [hcomp]
    change Even (H.dist r x)
    exact hdx ▸ heven

end IsolatedAndBipartition

/-! ### 4. Rainbow Connection Bound from Connected Two-Way Domination -/

section TwoWayRainbowBound

variable {V : Type*}

private noncomputable def twoWayPairColor {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z : Set V) (footZ : V → V) (u v : V) :
    Fin (k + 3) := by
  classical
  exact
    if hu : u ∈ D then
      if hv : v ∈ D then
        if hadj : G.Adj u v then
          Fin.castLE (by omega) (cD ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩)
        else ⟨k + 2, by omega⟩
      else if v ∈ X then ⟨k, by omega⟩
      else if v ∈ Z ∧ u = footZ v then ⟨k, by omega⟩
      else ⟨k + 1, by omega⟩
    else if hv : v ∈ D then
      if u ∈ X then ⟨k, by omega⟩
      else if u ∈ Z ∧ v = footZ u then ⟨k, by omega⟩
      else ⟨k + 1, by omega⟩
    else ⟨k + 2, by omega⟩

private lemma twoWayPairColor_symm {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z : Set V) (footZ : V → V) (u v : V) :
    twoWayPairColor cD X Z footZ u v = twoWayPairColor cD X Z footZ v u := by
  classical
  dsimp only [twoWayPairColor]
  by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
  · simp only [hu, hv, ↓reduceDIte]
    by_cases hadj : G.Adj u v
    · have hadj' : G.Adj v u := hadj.symm
      simp only [hadj, hadj', ↓reduceDIte]
      have heq : (⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩ : (G.induce D).edgeSet) =
          ⟨s(⟨v, hv⟩, ⟨u, hu⟩), hadj'⟩ := Subtype.ext Sym2.eq_swap
      rw [heq]
    · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private noncomputable def twoWayEdgeColoring {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z : Set V) (footZ : V → V) :
    G.EdgeLabeling (Fin (k + 3)) :=
  EdgeLabeling.ofSym2 G
    (Sym2.lift ⟨twoWayPairColor cD X Z footZ, twoWayPairColor_symm cD X Z footZ⟩)

private lemma twoWayEdgeColoring_mem_mem {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z : Set V) (footZ : V → V)
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) (hadj : G.Adj u v) :
    twoWayEdgeColoring cD X Z footZ ⟨s(u, v), hadj⟩ =
      Fin.castLE (by omega) (cD ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩) := by
  classical
  simp [twoWayEdgeColoring, twoWayPairColor, hu, hv, hadj]

private lemma twoWayEdgeColoring_notMem_notMem {G : SimpleGraph V} {D : Set V} {k : ℕ}
    (cD : (G.induce D).EdgeLabeling (Fin k)) (X Z : Set V) (footZ : V → V)
    {u v : V} (hu : u ∉ D) (hv : v ∉ D) (hadj : G.Adj u v) :
    twoWayEdgeColoring cD X Z footZ ⟨s(u, v), hadj⟩ = ⟨k + 2, by omega⟩ := by
  classical
  simp [twoWayEdgeColoring, twoWayPairColor, hu, hv]

private lemma twoWayEdgeColoring_core_walk {G : SimpleGraph V} {D : Set V} {k : ℕ}
    {cD : (G.induce D).EdgeLabeling (Fin k)} (hcD : (G.induce D).IsRainbowConnectedColoring cD)
    (X Z : Set V) (footZ : V → V) {d₁ d₂ : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) :
    ∃ p : G.Walk d₁ d₂, p.IsRainbow (twoWayEdgeColoring cD X Z footZ) ∧
      ∀ col ∈ p.edgeList.map (twoWayEdgeColoring cD X Z footZ ·), col.val < k := by
  let c := twoWayEdgeColoring cD X Z footZ
  let ι : G.induce D →g G := (Embedding.induce D).toHom
  have hc_pullback : c.pullback ι = cD.compRight (Fin.castLE (by omega)) := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := he
      change c ⟨s(u.1, v.1), hadj⟩ = Fin.castLE (by omega) (cD ⟨s(u, v), he⟩)
      exact twoWayEdgeColoring_mem_mem cD X Z footZ u.2 v.2 hadj
  obtain ⟨p₀, hp₀⟩ := isRainbowConnectedColoring_iff_forall.mp hcD ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
  have hd₁' : ι ⟨d₁, hd₁⟩ = d₁ := rfl
  have hd₂' : ι ⟨d₂, hd₂⟩ = d₂ := rfl
  refine ⟨(p₀.map ι).copy hd₁' hd₂', ?_, ?_⟩
  · rw [Walk.isRainbow_copy]
    apply Walk.IsRainbow.map
    rw [hc_pullback]
    exact hp₀.compRight_of_injective (Fin.castLE_injective _)
  · intro col hcol
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcol
    rw [Walk.edgeList_copy, Walk.edgeList_map] at he
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    have hval : twoWayEdgeColoring cD X Z footZ (ι.mapEdgeSet e₀) =
        Fin.castLE (by omega) (cD e₀) := congrFun hc_pullback e₀
    rw [hval]
    exact (cD e₀).isLt

private lemma twoWayEdgeColoring_cross_walk {G : SimpleGraph V} {D : Set V} {k : ℕ}
    {c : G.EdgeLabeling (Fin (k + 3))}
    (hcore : ∀ {d₁ d₂ : V}, d₁ ∈ D → d₂ ∈ D →
      ∃ p : G.Walk d₁ d₂, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val < k)
    {u v d₁ d₂ : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (h₁ : G.Adj u d₁) (h₂ : G.Adj v d₂)
    (hc₁ : c ⟨s(u, d₁), h₁⟩ = ⟨k, by omega⟩) (hc₂ : c ⟨s(v, d₂), h₂⟩ = ⟨k + 1, by omega⟩) :
    ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 1 := by
  obtain ⟨pD, hpD_rb, hpD_lt⟩ := hcore hd₁ hd₂
  let p₁ : G.Walk u d₂ := Walk.cons h₁ pD
  have hp₁_rb : p₁.IsRainbow c := by
    rw [Walk.isRainbow_cons]
    refine ⟨fun hmem ↦ ?_, hpD_rb⟩
    have hlt := hpD_lt _ hmem
    have hval : (c ⟨s(u, d₁), h₁⟩).val = k := by rw [hc₁]
    rw [hval] at hlt
    exact Nat.lt_irrefl k hlt
  have hp₁_le : ∀ col ∈ p₁.edgeList.map (c ·), col.val ≤ k := by
    intro col hcol
    have hcons : p₁.edgeList = ⟨s(u, d₁), h₁⟩ :: pD.edgeList := rfl
    rw [hcons, List.map_cons, List.mem_cons] at hcol
    rcases hcol with rfl | hmem
    · simp [hc₁]
    · exact (hpD_lt col hmem).le
  have hc₂_symm : c ⟨s(d₂, v), h₂.symm⟩ = ⟨k + 1, by omega⟩ := by
    have heq : (⟨s(d₂, v), h₂.symm⟩ : G.edgeSet) = ⟨s(v, d₂), h₂⟩ := Subtype.ext Sym2.eq_swap
    rw [heq, hc₂]
  refine ⟨p₁.append h₂.symm.toWalk, ?_, ?_⟩
  · rw [Walk.isRainbow_append]
    refine ⟨hp₁_rb, Walk.isRainbow_toWalk h₂.symm c, List.disjoint_left.mpr fun col hm₁ hm₂ ↦ ?_⟩
    have hle := hp₁_le col hm₁
    have heq : col = ⟨k + 1, by omega⟩ := by simpa [Adj.toWalk, hc₂_symm] using hm₂
    have hval : col.val = k + 1 := by rw [heq]
    rw [hval] at hle
    omega
  · intro col hcol
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcol
    rw [Walk.edgeList_append, List.mem_append] at he
    rcases he with hm₁ | hm₂
    · exact (hp₁_le (c e) (List.mem_map_of_mem hm₁)).trans (Nat.le_succ k)
    · have heq : e = ⟨s(d₂, v), h₂.symm⟩ := by simpa [Adj.toWalk] using hm₂
      rw [heq, hc₂_symm]

/-- If `D` is a connected two-way dominating set of `G` and `G.induce D` is
`k`-rainbow-connected, then `G` is `(k + 3)`-rainbow-connected. -/
theorem IsConnectedTwoWayDominatingSet.isKRainbowConnected_add_three {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayDominatingSet G D) {k : ℕ}
    (hk : (G.induce D).IsKRainbowConnected k) : G.IsKRainbowConnected (k + 3) := by
  classical
  obtain ⟨cD, hcD⟩ := isKRainbowConnected_iff.mp hk
  let H : SimpleGraph (Dᶜ : Set V) := G.induce Dᶜ
  obtain ⟨X₀, Y₀, hXY₀, hXZ₀, hYZ₀, _, huniv₀, hXtoY₀, hYtoX₀⟩ :=
    exists_isolated_and_bipartition H
  let X : Set V := Subtype.val '' X₀
  let Y : Set V := Subtype.val '' Y₀
  let Z : Set V := Subtype.val '' {w : (Dᶜ : Set V) | IsIsolatedVertex H w}
  have hX_notD : ∀ {x : V}, x ∈ X → x ∉ D := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hY_notD : ∀ {y : V}, y ∈ Y → y ∉ D := by rintro _ ⟨⟨_, hy⟩, _, rfl⟩; exact hy
  have hZ_notD : ∀ {z : V}, z ∈ Z → z ∉ D := by rintro _ ⟨⟨_, hz⟩, _, rfl⟩; exact hz
  have hXY : Disjoint X Y := (Set.disjoint_image_iff Subtype.val_injective).mpr hXY₀
  have hXZ : Disjoint X Z := (Set.disjoint_image_iff Subtype.val_injective).mpr hXZ₀
  have hYZ : Disjoint Y Z := (Set.disjoint_image_iff Subtype.val_injective).mpr hYZ₀
  have hcover : ∀ v : V, v ∉ D → v ∈ X ∨ v ∈ Y ∨ v ∈ Z := fun v hv ↦ by
    rcases (huniv₀ ▸ Set.mem_univ (⟨v, hv⟩ : (Dᶜ : Set V))) with (hx | hy) | hz
    · exact Or.inl ⟨⟨v, hv⟩, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨⟨v, hv⟩, hy, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨v, hv⟩, hz, rfl⟩)
  have hZ_allD : ∀ {z w : V}, z ∈ Z → G.Adj z w → w ∈ D := by
    rintro _ w ⟨⟨_, _⟩, hz_iso, rfl⟩ hadj
    by_contra hw_notD
    exact isIsolatedVertex_iff_forall_not_adj.mp hz_iso ⟨w, hw_notD⟩ hadj
  let footZ : V → V := fun z ↦
    if hz : z ∈ Z then ((G.isDominatingSet_iff D).mp hD.2.1 z (hZ_notD hz)).choose else z
  have hfootZ_mem : ∀ {z : V}, z ∈ Z → footZ z ∈ D := fun {z} hz ↦ by
    simpa [footZ, hz] using (((G.isDominatingSet_iff D).mp hD.2.1 z (hZ_notD hz)).choose_spec).1
  have hfootZ_adj : ∀ {z : V}, z ∈ Z → G.Adj z (footZ z) := fun {z} hz ↦ by
    simpa [footZ, hz] using (((G.isDominatingSet_iff D).mp hD.2.1 z (hZ_notD hz)).choose_spec).2
  let c : G.EdgeLabeling (Fin (k + 3)) := twoWayEdgeColoring cD X Z footZ
  have hlegX : ∀ {u : V}, u ∈ X ∪ Z → ∃ d ∈ D, ∃ hadj : G.Adj u d,
      c ⟨s(u, d), hadj⟩ = ⟨k, by omega⟩ := by
    rintro u (huX | huZ)
    · obtain ⟨d, hd, hadj⟩ := (G.isDominatingSet_iff D).mp hD.2.1 u (hX_notD huX)
      exact ⟨d, hd, hadj, by simp [c, twoWayEdgeColoring, twoWayPairColor, hX_notD huX, hd, huX]⟩
    · have hu_notX : u ∉ X := Set.disjoint_right.mp hXZ huZ
      exact ⟨footZ u, hfootZ_mem huZ, hfootZ_adj huZ, by
        simp [c, twoWayEdgeColoring, twoWayPairColor, hZ_notD huZ, hfootZ_mem huZ, hu_notX, huZ]⟩
  have hlegY : ∀ {v : V}, v ∈ Y ∪ Z → ∃ d ∈ D, ∃ hadj : G.Adj v d,
      c ⟨s(v, d), hadj⟩ = ⟨k + 1, by omega⟩ := by
    rintro v (hvY | hvZ)
    · obtain ⟨d, hd, hadj⟩ := (G.isDominatingSet_iff D).mp hD.2.1 v (hY_notD hvY)
      have hv_notX : v ∉ X := Set.disjoint_right.mp hXY hvY
      have hv_notZ : v ∉ Z := Set.disjoint_left.mp hYZ hvY
      exact ⟨d, hd, hadj, by
        simp [c, twoWayEdgeColoring, twoWayPairColor, hY_notD hvY, hd, hv_notX, hv_notZ]⟩
    · obtain ⟨d, hd_ne, hadj⟩ := exists_adj_ne_of_adj_of_not_isPendantVertex (hfootZ_adj hvZ)
        (hD.2.not_isPendantVertex_of_notMem (hZ_notD hvZ))
      have hd : d ∈ D := hZ_allD hvZ hadj
      have hv_notX : v ∉ X := Set.disjoint_right.mp hXZ hvZ
      exact ⟨d, hd, hadj, by
        simp [c, twoWayEdgeColoring, twoWayPairColor, hZ_notD hvZ, hd, hv_notX, hvZ, hd_ne]⟩
  have hcross : ∀ {u v : V}, u ∈ X ∪ Z → v ∈ Y ∪ Z →
      ∃ p : G.Walk u v, p.IsRainbow c ∧ ∀ col ∈ p.edgeList.map (c ·), col.val ≤ k + 1 := by
    intro u v hu hv
    obtain ⟨d₁, hd₁, h₁, hc₁⟩ := hlegX hu
    obtain ⟨d₂, hd₂, h₂, hc₂⟩ := hlegY hv
    exact twoWayEdgeColoring_cross_walk
      (fun ha hb ↦ twoWayEdgeColoring_core_walk hcD X Z footZ ha hb) hd₁ hd₂ h₁ h₂ hc₁ hc₂
  have htoD : ∀ {u d : V}, u ∉ D → d ∈ D → ∃ p : G.Walk u d, p.IsRainbow c := by
    intro u d hu hd
    obtain ⟨d₁, hd₁, h₁⟩ := (G.isDominatingSet_iff D).mp hD.2.1 u hu
    obtain ⟨pD, hpD_rb, hpD_lt⟩ := twoWayEdgeColoring_core_walk hcD X Z footZ hd₁ hd
    have hc₁_ge : k ≤ (c ⟨s(u, d₁), h₁⟩).val := by
      dsimp only [c, twoWayEdgeColoring, EdgeLabeling.ofSym2_apply, Sym2.lift_mk, twoWayPairColor]
      simp only [hu, hd₁, ↓reduceDIte]
      split_ifs <;> simp
    refine ⟨Walk.cons h₁ pD, (Walk.isRainbow_cons h₁ pD c).mpr ⟨fun hmem ↦ ?_, hpD_rb⟩⟩
    have hlt := hpD_lt _ hmem
    omega
  rw [isKRainbowConnected_iff]
  refine ⟨c, isRainbowConnectedColoring_iff_forall.mpr fun u v ↦ ?_⟩
  by_cases hu : u ∈ D
  · by_cases hv : v ∈ D
    · obtain ⟨p, hp, _⟩ := twoWayEdgeColoring_core_walk hcD X Z footZ hu hv
      exact ⟨p, hp⟩
    · obtain ⟨p, hp⟩ := htoD hv hu
      exact ⟨p.reverse, hp.reverse⟩
  · by_cases hv : v ∈ D
    · exact htoD hu hv
    · rcases hcover u hu with huX | huY | huZ
      · rcases hcover v hv with hvX | hvY | hvZ
        · rcases huX with ⟨x₀, hx₀, rfl⟩
          obtain ⟨y₀, hy₀, hxy⟩ := hXtoY₀ x₀ hx₀
          have hxy' : G.Adj x₀.1 y₀.1 := hxy
          have hyY : y₀.1 ∈ Y := ⟨y₀, hy₀, rfl⟩
          obtain ⟨q, hq_rb, hq_le⟩ := hcross (Or.inl hvX) (Or.inl hyY)
          have hxy_col : c ⟨s(x₀.1, y₀.1), hxy'⟩ = ⟨k + 2, by omega⟩ :=
            twoWayEdgeColoring_notMem_notMem cD X Z footZ hu (hY_notD hyY) hxy'
          refine ⟨Walk.cons hxy' q.reverse,
            (Walk.isRainbow_cons hxy' q.reverse c).mpr ⟨fun hmem ↦ ?_, hq_rb.reverse⟩⟩
          obtain ⟨e, he, heq_col⟩ := List.mem_map.mp hmem
          rw [Walk.edgeList_reverse, List.mem_reverse] at he
          have hle := hq_le (c e) (List.mem_map_of_mem he)
          have hval : (c e).val = k + 2 := by rw [heq_col, hxy_col]
          rw [hval] at hle
          omega
        · obtain ⟨p, hp, _⟩ := hcross (Or.inl huX) (Or.inl hvY)
          exact ⟨p, hp⟩
        · obtain ⟨p, hp, _⟩ := hcross (Or.inl huX) (Or.inr hvZ)
          exact ⟨p, hp⟩
      · rcases hcover v hv with hvX | hvY | hvZ
        · obtain ⟨p, hp, _⟩ := hcross (Or.inl hvX) (Or.inl huY)
          exact ⟨p.reverse, hp.reverse⟩
        · rcases huY with ⟨y₀, hy₀, rfl⟩
          obtain ⟨x₀, hx₀, hyx⟩ := hYtoX₀ y₀ hy₀
          have hyx' : G.Adj y₀.1 x₀.1 := hyx
          have hxX : x₀.1 ∈ X := ⟨x₀, hx₀, rfl⟩
          obtain ⟨q, hq_rb, hq_le⟩ := hcross (Or.inl hxX) (Or.inl hvY)
          have hyx_col : c ⟨s(y₀.1, x₀.1), hyx'⟩ = ⟨k + 2, by omega⟩ :=
            twoWayEdgeColoring_notMem_notMem cD X Z footZ hu (hX_notD hxX) hyx'
          refine ⟨Walk.cons hyx' q,
            (Walk.isRainbow_cons hyx' q c).mpr ⟨fun hmem ↦ ?_, hq_rb⟩⟩
          have hle := hq_le _ hmem
          have hval : (c ⟨s(y₀.1, x₀.1), hyx'⟩).val = k + 2 := by rw [hyx_col]
          rw [hval] at hle
          omega
        · obtain ⟨p, hp, _⟩ := hcross (Or.inr hvZ) (Or.inl huY)
          exact ⟨p.reverse, hp.reverse⟩
      · rcases hcover v hv with hvX | hvY | hvZ
        · obtain ⟨p, hp, _⟩ := hcross (Or.inl hvX) (Or.inr huZ)
          exact ⟨p.reverse, hp.reverse⟩
        · obtain ⟨p, hp, _⟩ := hcross (Or.inr huZ) (Or.inl hvY)
          exact ⟨p, hp⟩
        · obtain ⟨p, hp, _⟩ := hcross (Or.inr huZ) (Or.inr hvZ)
          exact ⟨p, hp⟩

/-- For any connected two-way dominating set `D` of `G`,
`G.rainbowConnectionNumber ≤ (G.induce D).rainbowConnectionNumber + 3`. -/
theorem IsConnectedTwoWayDominatingSet.rainbowConnectionNumber_le {G : SimpleGraph V}
    {D : Set V} (hD : IsConnectedTwoWayDominatingSet G D) :
    G.rainbowConnectionNumber ≤ (G.induce D).rainbowConnectionNumber + 3 := by
  by_cases htop : (G.induce D).rainbowConnectionNumber = ⊤
  · rw [htop]
    simp
  · have hk : (G.induce D).IsKRainbowConnected (G.induce D).rainbowConnectionNumber.toNat :=
      rainbowConnectionNumber_le_iff_isKRainbowConnected.mp (ENat.natCast_toNat htop).symm.le
    calc G.rainbowConnectionNumber
        ≤ (((G.induce D).rainbowConnectionNumber.toNat + 3 : ℕ) : ℕ∞) :=
          (hD.isKRainbowConnected_add_three hk).rainbowConnectionNumber_le
      _ = ((G.induce D).rainbowConnectionNumber.toNat : ℕ∞) + 3 := by norm_cast
      _ = (G.induce D).rainbowConnectionNumber + 3 := by rw [ENat.natCast_toNat htop]

/-- Natural-number form of `IsConnectedTwoWayDominatingSet.rainbowConnectionNumber_le`
on finite graphs. -/
theorem IsConnectedTwoWayDominatingSet.toNat_rainbowConnectionNumber_le [Finite V]
    {G : SimpleGraph V} {D : Set V} (hD : IsConnectedTwoWayDominatingSet G D) :
    G.rainbowConnectionNumber.toNat ≤ (G.induce D).rainbowConnectionNumber.toNat + 3 := by
  have hneD : (G.induce D).rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hD.1.preconnected
  have hcast : (((G.induce D).rainbowConnectionNumber.toNat + 3 : ℕ) : ℕ∞) =
      (G.induce D).rainbowConnectionNumber + 3 := by
    rw [Nat.cast_add, ENat.natCast_toNat hneD]
    rfl
  exact ENat.toNat_le_of_le_natCast (hD.rainbowConnectionNumber_le.trans_eq hcast.symm)

end TwoWayRainbowBound

/-! ### 5. Connected Domination and Pendant Count Corollaries -/

section Corollaries

variable {V : Type*}

/-- Every finite connected graph `G` with `2 ≤ G.minDegree` satisfies
`G.rainbowConnectionNumber ≤ G.connectedDominationNumber + 2`. -/
theorem Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hδ : 2 ≤ G.minDegree) :
    G.rainbowConnectionNumber ≤ G.connectedDominationNumber + 2 := by
  classical
  obtain ⟨D, hD, _, henat⟩ := hG.exists_isConnectedDominatingSet_card_eq
  have hD2w : IsConnectedTwoWayDominatingSet G (D : Set V) :=
    IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ hD
  have hpos : 1 ≤ D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD.nonempty)
  have hcard : Fintype.card (D : Set V) = D.card := Fintype.card_coe D
  have hrcD : (G.induce (D : Set V)).rainbowConnectionNumber ≤ ((D.card - 1 : ℕ) : ℕ∞) := by
    simpa [hcard] using hD.1.rainbowConnectionNumber_le_card_sub_one
  calc G.rainbowConnectionNumber
      ≤ (G.induce (D : Set V)).rainbowConnectionNumber + 3 := hD2w.rainbowConnectionNumber_le
    _ ≤ ((D.card - 1 : ℕ) : ℕ∞) + 3 := add_le_add_left hrcD 3
    _ = ((D.card - 1 + 3 : ℕ) : ℕ∞) := by norm_cast
    _ = ((D.card + 2 : ℕ) : ℕ∞) := by congr 1; omega
    _ = (D.card : ℕ∞) + 2 := by norm_cast
    _ = G.connectedDominationNumber + 2 := by rw [henat]

/-- Natural-number form of
`Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two`. -/
theorem Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hδ : 2 ≤ G.minDegree) :
    G.rainbowConnectionNumber.toNat ≤ G.connectedDominationNumber.toNat + 2 := by
  have hcast : ((G.connectedDominationNumber.toNat + 2 : ℕ) : ℕ∞) =
      G.connectedDominationNumber + 2 := by
    rw [Nat.cast_add, hG.coe_toNat_connectedDominationNumber]
    rfl
  exact ENat.toNat_le_of_le_natCast
    ((Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two hG hδ).trans_eq
      hcast.symm)

/-- Every finite connected graph `G` satisfies
`G.rainbowConnectionNumber ≤ G.connectedDominationNumber + pendantCount G + 2`. -/
theorem Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.rainbowConnectionNumber ≤ G.connectedDominationNumber + pendantCount G + 2 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨D, hD, _, henat⟩ := hG.exists_isConnectedDominatingSet_card_eq
  let D' : Set V := (D : Set V) ∪ pendantSet G
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  have hD'conn : (G.induce D').Connected := by
    let x₀ : D' := ⟨d₀, Or.inl hd₀⟩
    have hreach : ∀ y : D', (G.induce D').Reachable x₀ y := by
      rintro ⟨y, hy⟩
      by_cases hyD : y ∈ (D : Set V)
      · exact (hD.1 ⟨d₀, hd₀⟩ ⟨y, hyD⟩).map
          (G.induceHomOfLE Set.subset_union_left).toHom
      · obtain ⟨d₁, hd₁, hadj⟩ := (G.isDominatingSet_iff (D : Set V)).mp hD.2 y hyD
        have hr₁ : (G.induce D').Reachable x₀ ⟨d₁, Or.inl hd₁⟩ :=
          (hD.1 ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
        exact hr₁.trans (Adj.reachable hadj.symm)
    exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨x₀⟩⟩
  have hD'2w : IsConnectedTwoWayDominatingSet G D' :=
    ⟨hD'conn, hD.2.mono Set.subset_union_left, Set.subset_union_right⟩
  have hcardD' : Fintype.card D' = D'.ncard := Set.fintypeCard_eq_ncard D'
  have hrcD' : (G.induce D').rainbowConnectionNumber ≤ ((D'.ncard - 1 : ℕ) : ℕ∞) := by
    simpa [hcardD'] using hD'conn.rainbowConnectionNumber_le_card_sub_one
  have hposD : 1 ≤ D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD.nonempty)
  have hposD' : 1 ≤ D'.ncard := by
    calc 1 ≤ D.card := hposD
      _ = (D : Set V).ncard := (Set.ncard_coe_finset D).symm
      _ ≤ D'.ncard := Set.ncard_le_ncard Set.subset_union_left
  have hleD' : D'.ncard ≤ D.card + pendantCount G := by
    calc D'.ncard
        ≤ (D : Set V).ncard + (pendantSet G).ncard := Set.ncard_union_le _ _
      _ = D.card + pendantCount G := by rw [Set.ncard_coe_finset, pendantCount_def]
  calc G.rainbowConnectionNumber
      ≤ (G.induce D').rainbowConnectionNumber + 3 := hD'2w.rainbowConnectionNumber_le
    _ ≤ ((D'.ncard - 1 : ℕ) : ℕ∞) + 3 := add_le_add_left hrcD' 3
    _ = ((D'.ncard - 1 + 3 : ℕ) : ℕ∞) := by norm_cast
    _ ≤ ((D.card + pendantCount G + 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : D'.ncard - 1 + 3 ≤ D.card + pendantCount G + 2)
    _ = (D.card : ℕ∞) + pendantCount G + 2 := by norm_cast
    _ = G.connectedDominationNumber + pendantCount G + 2 := by rw [henat]

/-- Natural-number form of
`Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two`. -/
theorem
    Connected.toNat_rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.rainbowConnectionNumber.toNat ≤
      G.connectedDominationNumber.toNat + pendantCount G + 2 := by
  have hcast :
      ((G.connectedDominationNumber.toNat + pendantCount G + 2 : ℕ) : ℕ∞) =
        G.connectedDominationNumber + pendantCount G + 2 := by
    rw [Nat.cast_add, Nat.cast_add, hG.coe_toNat_connectedDominationNumber]
    rfl
  exact ENat.toNat_le_of_le_natCast
    ((Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_pendantCount_add_two
      hG).trans_eq hcast.symm)

end Corollaries

/-! ### 6. Intended-Domain Benchmarks and Separation Witnesses -/

section Benchmarks

/-- Positive benchmark for `IsPendantVertex`: endpoint `0` of `pathGraph 4` is a
pendant vertex. -/
theorem isPendantVertex_pathGraph_four_zero :
    IsPendantVertex (pathGraph 4) (0 : Fin 4) := by
  rw [isPendantVertex_iff_degree_eq_one]
  decide

/-- Negative benchmark for `IsPendantVertex`: interior vertex `1` of `pathGraph 4` is
not a pendant vertex. -/
theorem not_isPendantVertex_pathGraph_four_one :
    ¬ IsPendantVertex (pathGraph 4) (1 : Fin 4) := by
  rw [isPendantVertex_iff_degree_eq_one]
  decide

/-- Exact pendant count of `pathGraph 4`: `pendantCount (pathGraph 4) = 2`. -/
theorem pendantCount_pathGraph_four : pendantCount (pathGraph 4) = 2 := by
  rw [pendantCount_eq_card_filter_degree_eq_one]
  decide

/-- Separation witness between connected domination and two-way domination: `{1, 2}` is a connected
dominating set of `pathGraph 4` that is not a two-way dominating set. -/
theorem not_isTwoWayDominatingSet_pathGraph_four_interior :
    (pathGraph 4).IsConnectedDominatingSet ({1, 2} : Set (Fin 4)) ∧
      ¬ IsTwoWayDominatingSet (pathGraph 4) ({1, 2} : Set (Fin 4)) := by
  refine ⟨⟨?_, ?_⟩, fun h2w ↦ ?_⟩
  · have hadj12 : (pathGraph 4).Adj (1 : Fin 4) 2 := by decide
    have hEq : ({1, 2} : Set (Fin 4)) = insert (2 : Fin 4) ({1} : Set (Fin 4)) := by
      ext x; simp [or_comm]
    rw [hEq]
    exact ((pathGraph 4).connected_induce_singleton 1).induce_insert_of_adj
      (Set.mem_singleton 1) hadj12
  · rw [isDominatingSet_iff]
    intro u hu
    fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact (hu (by simp)).elim
    · exact (hu (by simp)).elim
    · exact ⟨2, by simp, by decide⟩
  · have h0 : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) :=
      h2w.pendantSet_subset isPendantVertex_pathGraph_four_zero
    simp at h0

/-- Intended-domain minimum-degree witness: `(cycleGraph 5).minDegree = 2`. -/
theorem minDegree_cycleGraph_five : (cycleGraph 5).minDegree = 2 := by
  decide

/-- Intended-domain witness on `cycleGraph 5`: `{0, 1, 2}` is a proper connected two-way dominating
set of `cycleGraph 5`, and `(cycleGraph 5).rainbowConnectionNumber = 3 ≤ γ_c(C_5) + 2`. -/
theorem isConnectedTwoWayDominatingSet_cycleGraph_five_triple :
    (cycleGraph 5).Connected ∧
      2 ≤ (cycleGraph 5).minDegree ∧
      IsConnectedTwoWayDominatingSet (cycleGraph 5) ({0, 1, 2} : Set (Fin 5)) ∧
      (cycleGraph 5).rainbowConnectionNumber = 3 ∧
      (cycleGraph 5).rainbowConnectionNumber ≤
        (cycleGraph 5).connectedDominationNumber + 2 := by
  have h01 : (cycleGraph 5).Adj (0 : Fin 5) 1 := TauCeti.cycleGraph_adj_add_one (by omega) 0
  have h12 : (cycleGraph 5).Adj (1 : Fin 5) 2 := TauCeti.cycleGraph_adj_add_one (by omega) 1
  have h23 : (cycleGraph 5).Adj (2 : Fin 5) 3 := TauCeti.cycleGraph_adj_add_one (by omega) 2
  have h40 : (cycleGraph 5).Adj (4 : Fin 5) 0 := TauCeti.cycleGraph_adj_add_one (by omega) 4
  have hreach : ∀ u : Fin 5, (cycleGraph 5).Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact h40.symm.reachable
  have hconn : (cycleGraph 5).Connected :=
    (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨0⟩⟩
  have hδ : 2 ≤ (cycleGraph 5).minDegree := by rw [minDegree_cycleGraph_five]
  have hdom : (cycleGraph 5).IsDominatingSet ({0, 1, 2} : Set (Fin 5)) := by
    rw [isDominatingSet_iff]
    intro u hu
    fin_cases u
    · exact (hu (by simp)).elim
    · exact (hu (by simp)).elim
    · exact (hu (by simp)).elim
    · exact ⟨2, by simp, h23.symm⟩
    · exact ⟨0, by simp, h40⟩
  have hind01 : ((cycleGraph 5).induce ({0, 1} : Set (Fin 5))).Connected := by
    have hEq : ({0, 1} : Set (Fin 5)) = insert (1 : Fin 5) ({0} : Set (Fin 5)) := by
      ext x; simp [or_comm]
    rw [hEq]
    exact ((cycleGraph 5).connected_induce_singleton 0).induce_insert_of_adj
      (Set.mem_singleton 0) h01
  have hind012 : ((cycleGraph 5).induce ({0, 1, 2} : Set (Fin 5))).Connected := by
    have hEq : ({0, 1, 2} : Set (Fin 5)) = insert (2 : Fin 5) ({0, 1} : Set (Fin 5)) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hEq]
    exact hind01.induce_insert_of_adj (by simp) h12
  have hcdom : (cycleGraph 5).IsConnectedDominatingSet ({0, 1, 2} : Set (Fin 5)) :=
    ⟨hind012, hdom⟩
  have h2w : IsConnectedTwoWayDominatingSet (cycleGraph 5) ({0, 1, 2} : Set (Fin 5)) :=
    IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ hcdom
  have hrc : (cycleGraph 5).rainbowConnectionNumber = 3 := by
    simpa using rainbowConnectionNumber_cycleGraph (k := 5) (by omega)
  exact ⟨hconn, hδ, h2w, hrc,
    Connected.rainbowConnectionNumber_le_connectedDominationNumber_add_two hconn hδ⟩

end Benchmarks

end Papers.arxiv_1010_2296
