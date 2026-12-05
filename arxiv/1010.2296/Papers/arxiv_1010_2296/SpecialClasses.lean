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

public import PaperLib.Combinatorics.SimpleGraph.AsteroidalTriple
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import Papers.arxiv_1010_2296.TwoWayDomination

/-!
# Rainbow Connection Bounds and Tight Constructions for Special Graph Classes

This module formalizes the special-graph-class rainbow connection bounds, explicit tight and
near-tight graph families, and the exact unit-interval rainbow connection identity from Sections
1.1, 2, 3.4, and 3.6 of Chandran, Das, Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Additive-above-diameter bounds from connected two-way domination**: for every finite connected
   simple graph $G$ with $\delta(G) \ge 2$,
   - $\mathrm{diam}(G) \le \mathrm{rc}(G) \le \mathrm{diam}(G) + 1$ if $G$ is an interval graph;
   - $\mathrm{diam}(G) \le \mathrm{rc}(G) \le \mathrm{diam}(G) + 3$ if $G$ is AT-free;
   - $\mathrm{diam}(G) \le \mathrm{rc}(G) \le 3$ if $G$ is a threshold graph;
   - $\mathrm{diam}(G) \le \mathrm{rc}(G) \le 4$ if $G$ is a chain graph;
   - $\mathrm{diam}(G) \le \mathrm{rc}(G) \le \mathrm{diam}(G) + 4$ if $G$ is a circular-arc graph.
   Each bound is provided in both extended (`ℕ∞`) and natural-number (`.toNat`) forms.
2. **Twin-fan interval graphs (`twinFanGraph`)**: for every diameter $d \ge 2$,
   constructs the $(d + 7)$-vertex interval graph consisting of a $(d - 1)$-vertex spine with two
   triangles attached at each endpoint, proving connectivity, interval representability,
   $\delta = 2$, $\mathrm{diam} = d$, failure of $d$-rainbow-connectedness via unique shortest
   endpoint-fan paths, and $\mathrm{rc} = d + 1$.
3. **Complete bipartite witnesses ($K_{2, n}$)**: establishes connectivity, $\delta(K_{2, n}) = 2$,
   and $\mathrm{diam}(K_{2, n}) = 2$ for $n \ge 2$, yielding $\mathrm{rc}(K_{2, n}) = 4 =
   \mathrm{diam}(K_{2, n}) + 2$ for $n \ge 10$ as both a near-tight AT-free witness and a tight
   chain-graph witness.
4. **Threshold and bridgeless chordal family (`k2PlusEdgeGraph`)**: constructs
   $K_{2, m} + e$ on `Fin 2 ⊕ Fin m`, proving connectivity, threshold and chordal structure,
   bridgelessness and $\delta = 2$ for $m \ge 1$, $\mathrm{rad} = 1$, $\mathrm{diam} = 2$ for
   $m \ge 2$, the edge-subdivision reduction from $2$-rainbow-connectedness of $K_{2, m} + e$ to
   $3$-rainbow-connectedness of $K_{2, m + 1}$, and $\mathrm{rc}(K_{2, m} + e) = 3$ for $m \ge 9$.
5. **Unit-interval graphs with $\delta(G) \ge 2$**: proves $\mathrm{rc}(G) = \mathrm{diam}(G)$ in
   both `ℕ∞` and `ℕ` forms.

## Main declarations

- **Special-class bounds**:
  `IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one`,
  `IsIntervalGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_one`,
  `IsATFree.diam_le_and_rainbowConnectionNumber_le_diam_add_three`,
  `IsATFree.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_three`,
  `IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three`,
  `IsThresholdGraph.diam_le_and_toNat_rainbowConnectionNumber_le_three`,
  `IsChainGraph.diam_le_and_rainbowConnectionNumber_le_four`,
  `IsChainGraph.diam_le_and_toNat_rainbowConnectionNumber_le_four`,
  `IsCircularArcGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_four`,
  `IsCircularArcGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_four`.
- **Twin-fan interval graphs**:
  `twinFanGraph`, `instDecidableRelTwinFanGraphAdj`,
  `isIntervalGraph_twinFanGraph`, `minDegree_twinFanGraph`,
  `connected_twinFanGraph`, `diam_twinFanGraph`,
  `not_isKRainbowConnected_twinFanGraph`,
  `rainbowConnectionNumber_twinFanGraph`,
  `toNat_rainbowConnectionNumber_twinFanGraph`.
- **Complete bipartite witnesses**:
  `connected_completeBipartiteGraph_fin_two`,
  `minDegree_completeBipartiteGraph_fin_two`,
  `diam_completeBipartiteGraph_fin_two`,
  `completeBipartiteGraph_fin_two_atFree_rainbowConnectionNumber`,
  `completeBipartiteGraph_fin_two_chainGraph_rainbowConnectionNumber`.
- **$K_{2, m} + e$ threshold graphs**:
  `k2PlusEdgeGraph`, `instDecidableRelK2PlusEdgeGraphAdj`,
  `k2PlusEdgeGraph_eq_sup_edge`, `connected_k2PlusEdgeGraph`,
  `isThresholdGraph_k2PlusEdgeGraph`, `isChordal_k2PlusEdgeGraph`,
  `not_isBridge_k2PlusEdgeGraph`, `minDegree_k2PlusEdgeGraph`,
  `radius_k2PlusEdgeGraph`, `toNat_radius_k2PlusEdgeGraph`,
  `diam_k2PlusEdgeGraph`,
  `isKRainbowConnected_completeBipartiteGraph_of_k2PlusEdgeGraph`,
  `not_isKRainbowConnected_k2PlusEdgeGraph`,
  `rainbowConnectionNumber_k2PlusEdgeGraph`,
  `toNat_rainbowConnectionNumber_k2PlusEdgeGraph`.
- **Existential tightness and unit-interval equality**:
  `exists_intervalGraph_diam_eq_and_rainbowConnectionNumber_eq_diam_add_one`,
  `exists_intervalGraph_rainbowConnectionNumber_eq_diam_add_one`,
  `exists_thresholdGraph_rainbowConnectionNumber_eq_three`,
  `exists_chainGraph_rainbowConnectionNumber_eq_four`,
  `exists_atFree_rainbowConnectionNumber_eq_diam_add_two`,
  `IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam_of_two_le_minDegree`,
  `IsUnitIntervalGraph.toNat_rainbowConnectionNumber_eq_diam_of_two_le_minDegree`.

## Source correspondence

Corresponds to Sections 1.1, 2, 3.4, and 3.6 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Section 1.1 (Definitions 3–7, lines 127–146): special-class definitions re-used via
  `SimpleGraph.IsIntervalGraph`, `SimpleGraph.IsUnitIntervalGraph`,
  `SimpleGraph.IsCircularArcGraph`, `SimpleGraph.IsATFree`, `SimpleGraph.IsThresholdGraph`,
  `SimpleGraph.IsChainGraph`, and `SimpleGraph.IsChordal`.
- Theorem 4, Remark 3, and Section 3.4 (lines 191–210 and 349–367):
  `IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one`,
  `IsIntervalGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_one`,
  `IsATFree.diam_le_and_rainbowConnectionNumber_le_diam_add_three`,
  `IsATFree.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_three`,
  `IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three`,
  `IsThresholdGraph.diam_le_and_toNat_rainbowConnectionNumber_le_three`,
  `IsChainGraph.diam_le_and_rainbowConnectionNumber_le_four`,
  `IsChainGraph.diam_le_and_toNat_rainbowConnectionNumber_le_four`,
  `IsCircularArcGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_four`,
  `IsCircularArcGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_four`.
- Example 1 and Figure 1 (lines 374–420):
  `twinFanGraph`, `isIntervalGraph_twinFanGraph`, `minDegree_twinFanGraph`,
  `connected_twinFanGraph`, `diam_twinFanGraph`, `not_isKRainbowConnected_twinFanGraph`,
  `rainbowConnectionNumber_twinFanGraph`, `toNat_rainbowConnectionNumber_twinFanGraph`,
  `exists_intervalGraph_diam_eq_and_rainbowConnectionNumber_eq_diam_add_one`,
  `exists_intervalGraph_rainbowConnectionNumber_eq_diam_add_one`.
- Example 2 and Example 4 ($K_{2, n}$, lines 422–424 and 465–467):
  `connected_completeBipartiteGraph_fin_two`, `minDegree_completeBipartiteGraph_fin_two`,
  `diam_completeBipartiteGraph_fin_two`,
  `completeBipartiteGraph_fin_two_atFree_rainbowConnectionNumber`,
  `completeBipartiteGraph_fin_two_chainGraph_rainbowConnectionNumber`,
  `exists_atFree_rainbowConnectionNumber_eq_diam_add_two`,
  `exists_chainGraph_rainbowConnectionNumber_eq_four`.
- Example 3 and Figure 2 (lines 426–463):
  `k2PlusEdgeGraph`, `connected_k2PlusEdgeGraph`, `isThresholdGraph_k2PlusEdgeGraph`,
  `isChordal_k2PlusEdgeGraph`, `not_isBridge_k2PlusEdgeGraph`, `minDegree_k2PlusEdgeGraph`,
  `radius_k2PlusEdgeGraph`, `diam_k2PlusEdgeGraph`,
  `isKRainbowConnected_completeBipartiteGraph_of_k2PlusEdgeGraph`,
  `not_isKRainbowConnected_k2PlusEdgeGraph`, `rainbowConnectionNumber_k2PlusEdgeGraph`,
  `toNat_rainbowConnectionNumber_k2PlusEdgeGraph`,
  `exists_thresholdGraph_rainbowConnectionNumber_eq_three`.
- Theorem 6 and Section 3.6 (lines 223–227 and 500–509):
  `IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam_of_two_le_minDegree`,
  `IsUnitIntervalGraph.toNat_rainbowConnectionNumber_eq_diam_of_two_le_minDegree`.
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.Combinatorics.IntervalGraph (IsIntervalGraph IsUnitIntervalGraph)
export PaperLib.SimpleGraph (IsATFree)
end SimpleGraph

namespace Papers.arxiv_1010_2296

open SimpleGraph
open PaperLib.Combinatorics.IntervalGraph (
  closedIntervalGraph closedIntervalGraph_adj_iff_le
  isIntervalGraph_iff_exists_closedIntervalGraph)

/-! ### 1. Rainbow Connection Upper Bounds for Special Graph Classes -/

section SpecialClassBounds

variable {V : Type*}

private lemma nontrivial_of_two_le_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : Nontrivial V := by
  by_contra h
  have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
  have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

private lemma rainbowConnectionNumber_induce_support_le_length [Finite V] {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    (G.induce {z : V | z ∈ p.support}).rainbowConnectionNumber ≤ (p.length : ℕ∞) := by
  have := Fintype.ofFinite V
  classical
  let D : Set V := {z : V | z ∈ p.support}
  have hcoe : (p.support.toFinset : Set V) = D := by ext; simp [D]
  have hcard : Fintype.card D = p.length + 1 := by
    rw [Set.fintypeCard_eq_ncard, ← hcoe, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have hconn : (G.induce D).Connected :=
    PaperLib.SimpleGraph.Walk.connected_induce_setOf_mem_support p
  have hle := hconn.rainbowConnectionNumber_le_card_sub_one
  rwa [hcard, Nat.add_sub_cancel] at hle

/-- For every finite connected interval graph `G` with `2 ≤ G.minDegree`,
`(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and
`G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 1`. -/
theorem IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hI : G.IsIntervalGraph) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧
      G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 1 := by
  refine ⟨hG.diam_le_rainbowConnectionNumber, ?_⟩
  by_cases htop : G = ⊤
  · have : Nontrivial V := nontrivial_of_two_le_minDegree hδ
    subst htop
    rw [rainbowConnectionNumber_top_of_nontrivial, diam_top]
    decide
  · obtain ⟨_, _, p, hp, hdom, hlen⟩ :=
      hI.exists_dominating_isPath_length_le_diam_sub_two hG htop
    let D : Set V := {z : V | z ∈ p.support}
    have h2w : IsConnectedTwoWayDominatingSet G D :=
      IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ
        ⟨PaperLib.SimpleGraph.Walk.connected_induce_setOf_mem_support p, hdom⟩
    have hrcD : (G.induce D).rainbowConnectionNumber ≤ (p.length : ℕ∞) :=
      rainbowConnectionNumber_induce_support_le_length hp
    calc G.rainbowConnectionNumber
        ≤ (G.induce D).rainbowConnectionNumber + 3 := h2w.rainbowConnectionNumber_le
      _ ≤ (p.length : ℕ∞) + 3 := add_le_add_left hrcD 3
      _ = ((p.length + 3 : ℕ) : ℕ∞) := by norm_cast
      _ ≤ ((G.diam + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      _ = (G.diam : ℕ∞) + 1 := by norm_cast

/-- Natural-number form of
`IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one`. -/
theorem IsIntervalGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hI : G.IsIntervalGraph) :
    G.diam ≤ G.rainbowConnectionNumber.toNat ∧
      G.rainbowConnectionNumber.toNat ≤ G.diam + 1 := by
  have h := IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one hG hδ hI
  refine ⟨hG.diam_le_toNat_rainbowConnectionNumber, ?_⟩
  exact ENat.toNat_le_of_le_natCast (h.2.trans_eq (by norm_cast))

/-- For every finite connected AT-free graph `G` with `2 ≤ G.minDegree`,
`(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and
`G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 3`. -/
theorem IsATFree.diam_le_and_rainbowConnectionNumber_le_diam_add_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hAT : G.IsATFree) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧
      G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 3 := by
  refine ⟨hG.diam_le_rainbowConnectionNumber, ?_⟩
  obtain ⟨_, _, p, hp, hdom, hconnD, hlen⟩ := hAT.exists_dominating_isPath_length_le_diam hG
  let D : Set V := {z : V | z ∈ p.support}
  have h2w : IsConnectedTwoWayDominatingSet G D :=
    IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ ⟨hconnD, hdom⟩
  have hrcD : (G.induce D).rainbowConnectionNumber ≤ (p.length : ℕ∞) :=
    rainbowConnectionNumber_induce_support_le_length hp
  calc G.rainbowConnectionNumber
      ≤ (G.induce D).rainbowConnectionNumber + 3 := h2w.rainbowConnectionNumber_le
    _ ≤ (p.length : ℕ∞) + 3 := add_le_add_left hrcD 3
    _ ≤ (G.diam : ℕ∞) + 3 := add_le_add_left (Nat.cast_le.mpr hlen) 3

/-- Natural-number form of
`IsATFree.diam_le_and_rainbowConnectionNumber_le_diam_add_three`. -/
theorem IsATFree.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hAT : G.IsATFree) :
    G.diam ≤ G.rainbowConnectionNumber.toNat ∧
      G.rainbowConnectionNumber.toNat ≤ G.diam + 3 := by
  have h := IsATFree.diam_le_and_rainbowConnectionNumber_le_diam_add_three hG hδ hAT
  refine ⟨hG.diam_le_toNat_rainbowConnectionNumber, ?_⟩
  exact ENat.toNat_le_of_le_natCast (h.2.trans_eq (by norm_cast))

/-- For every finite connected threshold graph `G` with `2 ≤ G.minDegree`,
`(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and `G.rainbowConnectionNumber ≤ 3`. -/
theorem IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hT : G.IsThresholdGraph) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧ G.rainbowConnectionNumber ≤ 3 := by
  refine ⟨hG.diam_le_rainbowConnectionNumber, ?_⟩
  obtain ⟨v, hdom⟩ := PaperLib.SimpleGraph.IsThresholdGraph.exists_dominating_singleton hG hT
  have h2w : IsConnectedTwoWayDominatingSet G ({v} : Set V) :=
    IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ
      ⟨G.connected_induce_singleton v, hdom⟩
  have hrc0 : (G.induce ({v} : Set V)).rainbowConnectionNumber = 0 :=
    rainbowConnectionNumber_eq_zero_of_subsingleton (G.induce ({v} : Set V))
  simpa [hrc0] using h2w.rainbowConnectionNumber_le

/-- Natural-number form of
`IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three`. -/
theorem IsThresholdGraph.diam_le_and_toNat_rainbowConnectionNumber_le_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hT : G.IsThresholdGraph) :
    G.diam ≤ G.rainbowConnectionNumber.toNat ∧ G.rainbowConnectionNumber.toNat ≤ 3 := by
  have h := IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three hG hδ hT
  refine ⟨hG.diam_le_toNat_rainbowConnectionNumber, ?_⟩
  exact ENat.toNat_le_of_le_natCast (n := 3) h.2

/-- For every finite connected chain graph `G` with `2 ≤ G.minDegree`,
`(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and `G.rainbowConnectionNumber ≤ 4`. -/
theorem IsChainGraph.diam_le_and_rainbowConnectionNumber_le_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hC : G.IsChainGraph) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧ G.rainbowConnectionNumber ≤ 4 := by
  classical
  refine ⟨hG.diam_le_rainbowConnectionNumber, ?_⟩
  have : Nontrivial V := nontrivial_of_two_le_minDegree hδ
  obtain ⟨a, b, hab, hdom⟩ :=
    PaperLib.SimpleGraph.IsChainGraph.exists_dominating_pair_adj hG hC
  have hconnD : (G.induce ({a, b} : Set V)).Connected := by
    have hEq : ({a, b} : Set V) = insert b ({a} : Set V) := by ext x; simp [or_comm]
    rw [hEq]
    exact (G.connected_induce_singleton a).induce_insert_of_adj (Set.mem_singleton a) hab
  have h2w : IsConnectedTwoWayDominatingSet G ({a, b} : Set V) :=
    IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ ⟨hconnD, hdom⟩
  have hcard : Fintype.card ({a, b} : Set V) ≤ 2 := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_insert_le a {b}).trans (by simp)
  have hrcD : (G.induce ({a, b} : Set V)).rainbowConnectionNumber ≤ 1 := by
    refine hconnD.rainbowConnectionNumber_le_card_sub_one.trans ?_
    have : Fintype.card ({a, b} : Set V) - 1 ≤ 1 := by omega
    exact_mod_cast this
  calc G.rainbowConnectionNumber
      ≤ (G.induce ({a, b} : Set V)).rainbowConnectionNumber + 3 := h2w.rainbowConnectionNumber_le
    _ ≤ 1 + 3 := add_le_add_left hrcD 3
    _ = 4 := rfl

/-- Natural-number form of
`IsChainGraph.diam_le_and_rainbowConnectionNumber_le_four`. -/
theorem IsChainGraph.diam_le_and_toNat_rainbowConnectionNumber_le_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hC : G.IsChainGraph) :
    G.diam ≤ G.rainbowConnectionNumber.toNat ∧ G.rainbowConnectionNumber.toNat ≤ 4 := by
  have h := IsChainGraph.diam_le_and_rainbowConnectionNumber_le_four hG hδ hC
  refine ⟨hG.diam_le_toNat_rainbowConnectionNumber, ?_⟩
  exact ENat.toNat_le_of_le_natCast (n := 4) h.2

open PaperLib.Combinatorics in
/-- For every finite connected circular-arc graph `G` with `2 ≤ G.minDegree`,
`(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber` and
`G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 4`. -/
theorem IsCircularArcGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hCA : G.IsCircularArcGraph) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber ∧
      G.rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 4 := by
  refine ⟨hG.diam_le_rainbowConnectionNumber, ?_⟩
  by_cases hI : G.IsIntervalGraph
  · refine (IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one hG hδ hI).2.trans ?_
    exact add_le_add_right (by decide : (1 : ℕ∞) ≤ 4) (G.diam : ℕ∞)
  · obtain ⟨k, hk, C, ⟨e⟩, hdom, hdiam⟩ :=
      IntervalGraph.IsCircularArcGraph.exists_dominating_induce_iso_cycleGraph_diam_le hCA hI
    have hpreCyc : (cycleGraph k).Preconnected := by
      rw [← rainbowConnectionNumber_ne_top_iff_preconnected]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (rainbowConnectionNumber_cycleGraph_le hk)
    have hconnCyc : (cycleGraph k).Connected :=
      { preconnected := hpreCyc, nonempty := ⟨⟨0, by omega⟩⟩ }
    have hconnC : (G.induce (C : Set V)).Connected := e.connected_iff.mp hconnCyc
    have h2w : IsConnectedTwoWayDominatingSet G (C : Set V) :=
      IsConnectedDominatingSet.isConnectedTwoWayDominatingSet_of_two_le_minDegree hδ ⟨hconnC, hdom⟩
    have hrcC : (G.induce (C : Set V)).rainbowConnectionNumber ≤ (G.diam : ℕ∞) + 1 := by
      calc (G.induce (C : Set V)).rainbowConnectionNumber
          = (cycleGraph k).rainbowConnectionNumber := e.rainbowConnectionNumber_eq.symm
        _ ≤ ((cycleGraph k).diam : ℕ∞) + 1 := rainbowConnectionNumber_cycleGraph_le_diam_add_one hk
        _ ≤ (G.diam : ℕ∞) + 1 := add_le_add_left (Nat.cast_le.mpr hdiam) 1
    calc G.rainbowConnectionNumber
        ≤ (G.induce (C : Set V)).rainbowConnectionNumber + 3 := h2w.rainbowConnectionNumber_le
      _ ≤ ((G.diam : ℕ∞) + 1) + 3 := add_le_add_left hrcC 3
      _ = (G.diam : ℕ∞) + 4 := by rw [add_assoc]; rfl

/-- Natural-number form of
`IsCircularArcGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_four`. -/
theorem IsCircularArcGraph.diam_le_and_toNat_rainbowConnectionNumber_le_diam_add_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree)
    (hCA : G.IsCircularArcGraph) :
    G.diam ≤ G.rainbowConnectionNumber.toNat ∧
      G.rainbowConnectionNumber.toNat ≤ G.diam + 4 := by
  have h := IsCircularArcGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_four hG hδ hCA
  refine ⟨hG.diam_le_toNat_rainbowConnectionNumber, ?_⟩
  exact ENat.toNat_le_of_le_natCast (h.2.trans_eq (by norm_cast))

end SpecialClassBounds

/-! ### 2. Twin-Fan Interval Graphs (`twinFanGraph`) -/

section TwinFanGraph

/-- The **twin-fan graph** of parameter `d` on `Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4`: for `2 ≤ d`, a
spine path of `d - 1` vertices `Sum.inl 0, ..., Sum.inl (d - 2)` together with two edge-disjoint
triangles `(Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1))` and
`(Sum.inl 0, Sum.inr (Sum.inl 2), Sum.inr (Sum.inl 3))` attached at `Sum.inl 0`, and two
edge-disjoint triangles `(Sum.inl (d - 2), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1))` and
`(Sum.inl (d - 2), Sum.inr (Sum.inr 2), Sum.inr (Sum.inr 3))` attached at `Sum.inl (d - 2)`. -/
def twinFanGraph (d : ℕ) : SimpleGraph (Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl i, .inr (.inl _) => i.val = 0
    | .inr (.inl _), .inl i => i.val = 0
    | .inl i, .inr (.inr _) => i.val = d - 2
    | .inr (.inr _), .inl i => i.val = d - 2
    | .inr (.inl a), .inr (.inl a') => a ≠ a' ∧ a.val / 2 = a'.val / 2
    | .inr (.inr b), .inr (.inr b') => b ≠ b' ∧ b.val / 2 = b'.val / 2
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | (a | b) <;> rcases v with j | (a' | b') <;> simp_all [or_comm, eq_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | (a | b)
    · dsimp at h; omega
    · exact h.1 rfl
    · exact h.1 rfl⟩

/-- Decidable adjacency instance for `twinFanGraph`. -/
instance instDecidableRelTwinFanGraphAdj (d : ℕ) : DecidableRel (twinFanGraph d).Adj :=
  fun u v ↦
    match u, v with
    | .inl i, .inl j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))
    | .inl i, .inr (.inl _) => inferInstanceAs (Decidable (i.val = 0))
    | .inr (.inl _), .inl i => inferInstanceAs (Decidable (i.val = 0))
    | .inl i, .inr (.inr _) => inferInstanceAs (Decidable (i.val = d - 2))
    | .inr (.inr _), .inl i => inferInstanceAs (Decidable (i.val = d - 2))
    | .inr (.inl a), .inr (.inl a') => inferInstanceAs (Decidable (a ≠ a' ∧ a.val / 2 = a'.val / 2))
    | .inr (.inr b), .inr (.inr b') => inferInstanceAs (Decidable (b ≠ b' ∧ b.val / 2 = b'.val / 2))
    | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable False)
    | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)

theorem twinFanGraph_def (d : ℕ) :
    twinFanGraph d =
      { Adj := fun u v ↦
          match u, v with
          | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | .inl i, .inr (.inl _) => i.val = 0
          | .inr (.inl _), .inl i => i.val = 0
          | .inl i, .inr (.inr _) => i.val = d - 2
          | .inr (.inr _), .inl i => i.val = d - 2
          | .inr (.inl a), .inr (.inl a') => a ≠ a' ∧ a.val / 2 = a'.val / 2
          | .inr (.inr b), .inr (.inr b') => b ≠ b' ∧ b.val / 2 = b'.val / 2
          | _, _ => False
        symm := (twinFanGraph d).symm
        loopless := (twinFanGraph d).loopless } := rfl

@[simp, grind =] theorem twinFanGraph_adj_inl_inl {d : ℕ} {i j : Fin (d - 1)} :
    (twinFanGraph d).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inl_inr_inl {d : ℕ} {i : Fin (d - 1)} {a : Fin 4} :
    (twinFanGraph d).Adj (.inl i) (.inr (.inl a)) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inr_inl_inl {d : ℕ} {a : Fin 4} {i : Fin (d - 1)} :
    (twinFanGraph d).Adj (.inr (.inl a)) (.inl i) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inl_inr_inr {d : ℕ} {i : Fin (d - 1)} {b : Fin 4} :
    (twinFanGraph d).Adj (.inl i) (.inr (.inr b)) ↔ i.val = d - 2 := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inr_inr_inl {d : ℕ} {b : Fin 4} {i : Fin (d - 1)} :
    (twinFanGraph d).Adj (.inr (.inr b)) (.inl i) ↔ i.val = d - 2 := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inr_inl_inr_inl {d : ℕ} {a a' : Fin 4} :
    (twinFanGraph d).Adj (.inr (.inl a)) (.inr (.inl a')) ↔
      a ≠ a' ∧ a.val / 2 = a'.val / 2 := Iff.rfl

@[simp, grind =] theorem twinFanGraph_adj_inr_inr_inr_inr {d : ℕ} {b b' : Fin 4} :
    (twinFanGraph d).Adj (.inr (.inr b)) (.inr (.inr b')) ↔
      b ≠ b' ∧ b.val / 2 = b'.val / 2 := Iff.rfl

@[simp] theorem not_twinFanGraph_adj_inr_inl_inr_inr {d : ℕ} {a b : Fin 4} :
    ¬ (twinFanGraph d).Adj (.inr (.inl a)) (.inr (.inr b)) := id

@[simp] theorem not_twinFanGraph_adj_inr_inr_inr_inl {d : ℕ} {b a : Fin 4} :
    ¬ (twinFanGraph d).Adj (.inr (.inr b)) (.inr (.inl a)) := id

/-- For every `2 ≤ d`, `SimpleGraph.twinFanGraph d` is an interval graph. -/
theorem isIntervalGraph_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).IsIntervalGraph := by
  let l : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 → ℝ := fun u ↦
    match u with
    | .inl i => 4 * (i.val : ℝ)
    | .inr (.inl a) => ((a.val / 2 : ℕ) : ℝ)
    | .inr (.inr b) => 4 * ((d - 2 : ℕ) : ℝ) + 3 + ((b.val / 2 : ℕ) : ℝ)
  let r : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 → ℝ := fun u ↦
    match u with
    | .inl i => 4 * (i.val : ℝ) + 5
    | .inr (.inl a) => ((a.val / 2 : ℕ) : ℝ)
    | .inr (.inr b) => 4 * ((d - 2 : ℕ) : ℝ) + 3 + ((b.val / 2 : ℕ) : ℝ)
  have hlr : ∀ u, l u ≤ r u := fun u ↦ by
    rcases u with i | (a | b) <;> dsimp [l, r] <;> linarith
  have h_inl_inr_inl : ∀ (i : Fin (d - 1)) (a : Fin 4),
      (twinFanGraph d).Adj (.inl i) (.inr (.inl a)) ↔
        (closedIntervalGraph l r).Adj (.inl i) (.inr (.inl a)) := fun i a ↦ by
    rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)]
    simp only [twinFanGraph_adj_inl_inr_inl, ne_eq, reduceCtorEq, not_false_eq_true, true_and, l, r]
    have haR : ((a.val / 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : a.val / 2 ≤ 1)
    have ha0 : (0 : ℝ) ≤ ((a.val / 2 : ℕ) : ℝ) := by positivity
    refine ⟨fun hi0 ↦ ⟨by rw [hi0]; linarith, by rw [hi0]; linarith⟩, fun ⟨h1, _⟩ ↦ ?_⟩
    have : 4 * i.val ≤ 1 := by exact_mod_cast (h1.trans haR)
    omega
  have h_inl_inr_inr : ∀ (i : Fin (d - 1)) (b : Fin 4),
      (twinFanGraph d).Adj (.inl i) (.inr (.inr b)) ↔
        (closedIntervalGraph l r).Adj (.inl i) (.inr (.inr b)) := fun i b ↦ by
    rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)]
    simp only [twinFanGraph_adj_inl_inr_inr, ne_eq, reduceCtorEq, not_false_eq_true, true_and, l, r]
    have hbR : ((b.val / 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : b.val / 2 ≤ 1)
    have hb0 : (0 : ℝ) ≤ ((b.val / 2 : ℕ) : ℝ) := by positivity
    have hi_le : i.val ≤ d - 2 := by have := i.isLt; omega
    refine ⟨fun hi ↦ ⟨by rw [hi]; linarith, by rw [hi]; linarith⟩, fun ⟨_, h2⟩ ↦ ?_⟩
    have : 4 * (d - 2) + 3 ≤ 4 * i.val + 5 := by
      have hR : 4 * ((d - 2 : ℕ) : ℝ) + 3 ≤ 4 * (i.val : ℝ) + 5 := by linarith
      exact_mod_cast hR
    omega
  have h_inr_inl_inr_inr : ∀ (a b : Fin 4),
      ¬ (closedIntervalGraph l r).Adj (.inr (.inl a)) (.inr (.inr b)) := fun a b hadj ↦ by
    rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)] at hadj
    dsimp only [l, r] at hadj
    have ha : ((a.val / 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : a.val / 2 ≤ 1)
    have hd0 : (0 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by positivity
    have hb0 : (0 : ℝ) ≤ ((b.val / 2 : ℕ) : ℝ) := by positivity
    linarith [hadj.2.2]
  refine isIntervalGraph_iff_exists_closedIntervalGraph.mpr ⟨l, r, hlr, ?_⟩
  ext u v
  rcases u with i | (a | b) <;> rcases v with j | (a' | b')
  · rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)]
    simp only [twinFanGraph_adj_inl_inl, ne_eq, Sum.inl.injEq, l, r]
    refine ⟨fun h ↦ ⟨fun heq ↦ by subst heq; omega, ?_, ?_⟩, fun ⟨hne, h1, h2⟩ ↦ ?_⟩
    · have : (i.val : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast (by omega : i.val ≤ j.val + 1)
      linarith
    · have : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast (by omega : j.val ≤ i.val + 1)
      linarith
    · have hij : i.val ≠ j.val := Fin.val_ne_of_ne hne
      have h1' : 4 * i.val ≤ 4 * j.val + 5 := by exact_mod_cast h1
      have h2' : 4 * j.val ≤ 4 * i.val + 5 := by exact_mod_cast h2
      omega
  · exact h_inl_inr_inl i a'
  · exact h_inl_inr_inr i b'
  · rw [adj_comm, (closedIntervalGraph l r).adj_comm]; exact h_inl_inr_inl j a
  · rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)]
    simp only [twinFanGraph_adj_inr_inl_inr_inl, ne_eq, Sum.inr.injEq, Sum.inl.injEq, l, r]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩,
        fun ⟨h1, h2⟩ ↦ Nat.cast_injective (R := ℝ) (le_antisymm h1 h2)⟩
  · exact iff_of_false not_twinFanGraph_adj_inr_inl_inr_inr (h_inr_inl_inr_inr a b')
  · rw [adj_comm, (closedIntervalGraph l r).adj_comm]; exact h_inl_inr_inr j b
  · rw [(closedIntervalGraph l r).adj_comm]
    exact iff_of_false not_twinFanGraph_adj_inr_inr_inr_inl (h_inr_inl_inr_inr a' b)
  · rw [closedIntervalGraph_adj_iff_le (hlr _) (hlr _)]
    simp only [twinFanGraph_adj_inr_inr_inr_inr, ne_eq, Sum.inr.injEq, l, r]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    exact Nat.cast_injective (R := ℝ) (by linarith)

private def finFourPartner : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private lemma finFourPartner_spec (a : Fin 4) :
    a ≠ finFourPartner a ∧ a.val / 2 = (finFourPartner a).val / 2 := by
  fin_cases a <;> decide

/-- For every `2 ≤ d`, `(twinFanGraph d).minDegree = 2`. -/
theorem minDegree_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).minDegree = 2 := by
  have : Nonempty (Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) := ⟨.inr (.inl 0)⟩
  refine le_antisymm ?_ ?_
  · refine ((twinFanGraph d).minDegree_le_degree (.inr (.inl 0))).trans ?_
    rw [← card_neighborFinset_eq_degree]
    have hEq : (twinFanGraph d).neighborFinset (.inr (.inl 0)) =
        {.inl ⟨0, by omega⟩, .inr (.inl 1)} := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases v with i | (a | b)
      · simp only [twinFanGraph_adj_inr_inl_inl, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      · simp only [twinFanGraph_adj_inr_inl_inr_inl, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
          false_or]
        fin_cases a <;> decide
      · simp
    rw [hEq, Finset.card_pair (by simp)]
  · refine (twinFanGraph d).le_minDegree_of_forall_le_degree 2 fun u ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    have two_le_of_pair {v₁ v₂ : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4} (hne : v₁ ≠ v₂)
        (h₁ : (twinFanGraph d).Adj u v₁) (h₂ : (twinFanGraph d).Adj u v₂) :
        2 ≤ ((twinFanGraph d).neighborFinset u).card := by
      have hsub : ({v₁, v₂} : Finset _) ⊆ (twinFanGraph d).neighborFinset u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset _ _ _).mpr h₁
        · exact (Finset.mem_singleton.mp hx') ▸ (mem_neighborFinset _ _ _).mpr h₂
      calc 2 = ({v₁, v₂} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ ((twinFanGraph d).neighborFinset u).card := Finset.card_le_card hsub
    rcases u with i | (a | b)
    · by_cases hi0 : i.val = 0
      · exact two_le_of_pair (v₁ := .inr (.inl 0)) (v₂ := .inr (.inl 1))
          (Sum.inr_injective.ne (Sum.inl_injective.ne (by decide)))
          (by simp [hi0]) (by simp [hi0])
      · by_cases hlast : i.val = d - 2
        · exact two_le_of_pair (v₁ := .inl ⟨i.val - 1, by have := i.isLt; omega⟩)
            (v₂ := .inr (.inr 0)) (by simp) (by simp; omega) (by simp [hlast])
        · have hi_lt : i.val + 1 < d - 1 := by have := i.isLt; omega
          exact two_le_of_pair (v₁ := .inl ⟨i.val - 1, by have := i.isLt; omega⟩)
            (v₂ := .inl ⟨i.val + 1, hi_lt⟩)
            (Sum.inl_injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (by simp; omega) (by simp)
    · exact two_le_of_pair (v₁ := .inl ⟨0, by omega⟩) (v₂ := .inr (.inl (finFourPartner a)))
        (by simp) (by simp) (twinFanGraph_adj_inr_inl_inr_inl.mpr (finFourPartner_spec a))
    · exact two_le_of_pair (v₁ := .inl ⟨d - 2, by omega⟩) (v₂ := .inr (.inr (finFourPartner b)))
        (by simp) (by simp) (twinFanGraph_adj_inr_inr_inr_inr.mpr (finFourPartner_spec b))

private def twinFanSpineWalk {d : ℕ} :
    (i k : ℕ) → (hik : i + k < d - 1) →
      (twinFanGraph d).Walk (.inl ⟨i, by omega⟩) (.inl ⟨i + k, hik⟩)
  | _, 0, _ => Walk.nil
  | i, k + 1, hik =>
    Walk.cons (v := .inl ⟨i + 1, by omega⟩) (by simp)
      ((twinFanSpineWalk (i + 1) k (by omega)).copy rfl (by congr 2; omega))

private lemma length_twinFanSpineWalk {d : ℕ} (i k : ℕ) (hik : i + k < d - 1) :
    (twinFanSpineWalk i k hik).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [twinFanSpineWalk, ih (i + 1)]

private lemma edist_twinFanGraph_inl_inl_le {d : ℕ} (i j : Fin (d - 1)) :
    (twinFanGraph d).edist (.inl i) (.inl j) ≤ ((max i.val j.val - min i.val j.val : ℕ) : ℕ∞) := by
  rcases le_total i.val j.val with hij | hji
  · have hEq : i.val + (j.val - i.val) = j.val := by omega
    have hik : i.val + (j.val - i.val) < d - 1 := by have := j.isLt; omega
    let p : (twinFanGraph d).Walk (.inl i) (.inl j) :=
      (twinFanSpineWalk (d := d) i.val (j.val - i.val) hik).copy rfl
        (congrArg Sum.inl (Fin.ext hEq))
    have hp : p.length = max i.val j.val - min i.val j.val := by
      simp [p, length_twinFanSpineWalk, Nat.max_eq_right hij, Nat.min_eq_left hij]
    exact (edist_le p).trans_eq (congrArg Nat.cast hp)
  · have hEq : j.val + (i.val - j.val) = i.val := by omega
    have hjk : j.val + (i.val - j.val) < d - 1 := by have := i.isLt; omega
    let p : (twinFanGraph d).Walk (.inl i) (.inl j) :=
      ((twinFanSpineWalk (d := d) j.val (i.val - j.val) hjk).copy rfl
        (congrArg Sum.inl (Fin.ext hEq))).reverse
    have hp : p.length = max i.val j.val - min i.val j.val := by
      simp [p, length_twinFanSpineWalk, Nat.max_eq_left hji, Nat.min_eq_right hji]
    exact (edist_le p).trans_eq (congrArg Nat.cast hp)

private lemma ediam_twinFanGraph_le {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).ediam ≤ (d : ℕ∞) := by
  let G := twinFanGraph d
  let x₀ : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 := .inl ⟨0, by omega⟩
  let xL : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 := .inl ⟨d - 2, by omega⟩
  have hadjY : ∀ a : Fin 4, G.edist (.inr (.inl a)) x₀ = 1 :=
    fun _ ↦ edist_eq_one_iff_adj.mpr (by simp [G, x₀])
  have hadjZ : ∀ b : Fin 4, G.edist (.inr (.inr b)) xL = 1 :=
    fun _ ↦ edist_eq_one_iff_adj.mpr (by simp [G, xL])
  have h_inl_Y : ∀ (i : Fin (d - 1)) (a : Fin 4), G.edist (.inl i) (.inr (.inl a)) ≤ (d : ℕ∞) :=
    fun i a ↦ calc
      G.edist (.inl i) (.inr (.inl a)) ≤ G.edist (.inl i) x₀ + G.edist x₀ (.inr (.inl a)) :=
        G.edist_triangle
      _ ≤ (i.val : ℕ∞) + 1 := by
        refine add_le_add ?_ (by rw [edist_comm, hadjY])
        simpa [G, x₀] using edist_twinFanGraph_inl_inl_le i ⟨0, by omega⟩
      _ ≤ (d : ℕ∞) := by exact_mod_cast (by have := i.isLt; omega : i.val + 1 ≤ d)
  have h_inl_Z : ∀ (i : Fin (d - 1)) (b : Fin 4), G.edist (.inl i) (.inr (.inr b)) ≤ (d : ℕ∞) :=
    fun i b ↦ calc
      G.edist (.inl i) (.inr (.inr b)) ≤ G.edist (.inl i) xL + G.edist xL (.inr (.inr b)) :=
        G.edist_triangle
      _ ≤ ((d - 2 - i.val : ℕ) : ℕ∞) + 1 := by
        refine add_le_add ?_ (by rw [edist_comm, hadjZ])
        have hi : i.val ≤ d - 2 := by have := i.isLt; omega
        simpa [G, xL, Nat.max_eq_right hi, Nat.min_eq_left hi] using
          edist_twinFanGraph_inl_inl_le i ⟨d - 2, by omega⟩
      _ ≤ (d : ℕ∞) := by exact_mod_cast (by omega : d - 2 - i.val + 1 ≤ d)
  have h_Y_Z : ∀ (a b : Fin 4), G.edist (.inr (.inl a)) (.inr (.inr b)) ≤ (d : ℕ∞) :=
    fun a b ↦ calc
      G.edist (.inr (.inl a)) (.inr (.inr b))
        ≤ G.edist (.inr (.inl a)) x₀ + (G.edist x₀ xL + G.edist xL (.inr (.inr b))) :=
          G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
      _ ≤ 1 + (((d - 2 : ℕ) : ℕ∞) + 1) := by
        refine add_le_add (by rw [hadjY]) (add_le_add ?_ (by rw [edist_comm, hadjZ]))
        simpa [G, x₀, xL] using edist_twinFanGraph_inl_inl_le ⟨0, by omega⟩ ⟨d - 2, by omega⟩
      _ = (d : ℕ∞) := by exact_mod_cast (by omega : 1 + ((d - 2) + 1) = d)
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rcases u with i | (a | b) <;> rcases v with j | (a' | b')
  · exact (edist_twinFanGraph_inl_inl_le i j).trans
      (Nat.cast_le.mpr (by have := i.isLt; have := j.isLt; omega))
  · exact h_inl_Y i a'
  · exact h_inl_Z i b'
  · rw [edist_comm]; exact h_inl_Y j a
  · calc G.edist (.inr (.inl a)) (.inr (.inl a'))
        ≤ G.edist (.inr (.inl a)) x₀ + G.edist x₀ (.inr (.inl a')) := G.edist_triangle
      _ = 2 := by rw [hadjY, edist_comm (u := x₀), hadjY]; rfl
      _ ≤ (d : ℕ∞) := Nat.cast_le.mpr hd
  · exact h_Y_Z a b'
  · rw [edist_comm]; exact h_inl_Z j b
  · rw [edist_comm]; exact h_Y_Z a' b
  · calc G.edist (.inr (.inr b)) (.inr (.inr b'))
        ≤ G.edist (.inr (.inr b)) xL + G.edist xL (.inr (.inr b')) := G.edist_triangle
      _ = 2 := by rw [hadjZ, edist_comm (u := xL), hadjZ]; rfl
      _ ≤ (d : ℕ∞) := Nat.cast_le.mpr hd

/-- For every `2 ≤ d`, `SimpleGraph.twinFanGraph d` is connected. -/
theorem connected_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).Connected := by
  have : Nonempty (Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) := ⟨.inr (.inl 0)⟩
  exact connected_iff_ediam_ne_top.mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (ediam_twinFanGraph_le hd))

private def twinFanLayer (d : ℕ) : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 → ℕ
  | .inr (.inl _) => 0
  | .inl i => i.val + 1
  | .inr (.inr _) => d

private lemma twinFanLayer_le_add_one {d : ℕ} (hd : 2 ≤ d)
    {u v : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4} (h : (twinFanGraph d).Adj u v) :
    twinFanLayer d v ≤ twinFanLayer d u + 1 := by
  rcases u with i | (a | b) <;> rcases v with j | (a' | b') <;>
    simp only [twinFanGraph_adj_inl_inl, twinFanGraph_adj_inl_inr_inl,
      twinFanGraph_adj_inl_inr_inr, twinFanGraph_adj_inr_inl_inl,
      twinFanGraph_adj_inr_inl_inr_inl, not_twinFanGraph_adj_inr_inl_inr_inr,
      twinFanGraph_adj_inr_inr_inl, not_twinFanGraph_adj_inr_inr_inr_inl,
      twinFanGraph_adj_inr_inr_inr_inr, twinFanLayer] at h ⊢ <;> omega

private lemma twinFanLayer_le_add_length {d : ℕ} (hd : 2 ≤ d)
    {u v : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4} (p : (twinFanGraph d).Walk u v) :
    twinFanLayer d v ≤ twinFanLayer d u + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := twinFanLayer_le_add_one hd hadj
    rw [Walk.length_cons]
    omega

/-- For every `2 ≤ d`, `(twinFanGraph d).diam = d`. -/
theorem diam_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).diam = d := by
  refine le_antisymm (ENat.toNat_le_of_le_natCast (ediam_twinFanGraph_le hd)) ?_
  have hconn := connected_twinFanGraph hd
  obtain ⟨p, hp⟩ := (hconn (.inr (.inl 0)) (.inr (.inr 0))).exists_walk_length_eq_dist
  have hlen : d ≤ p.length := by
    simpa [twinFanLayer] using twinFanLayer_le_add_length hd p
  exact (hp ▸ hlen).trans ((twinFanGraph d).dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

private def twinFanTailWalk {d : ℕ} (b : Fin 4) :
    (k i : ℕ) → (hi : i < d - 1) → i + k = d - 2 →
      (twinFanGraph d).Walk (.inl ⟨i, hi⟩) (.inr (.inr b))
  | 0, _, _, hik => Walk.cons (by simp; omega) Walk.nil
  | k + 1, i, _, hik =>
    Walk.cons (v := .inl ⟨i + 1, by omega⟩) (by simp)
      (twinFanTailWalk b k (i + 1) (by omega) (by omega))

private lemma length_twinFanTailWalk {d : ℕ} (b : Fin 4) (k i : ℕ) (hi : i < d - 1)
    (hik : i + k = d - 2) :
    (twinFanTailWalk b k i hi hik).length = k + 1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [twinFanTailWalk, ih (i + 1) (by omega) (by omega)]

private lemma edgeList_eq_twinFanTailWalk {d : ℕ} (hd : 2 ≤ d) (b : Fin 4) :
    ∀ (k i : ℕ) (hi : i < d - 1) (hik : i + k = d - 2)
      (p : (twinFanGraph d).Walk (.inl ⟨i, hi⟩) (.inr (.inr b))),
      p.length ≤ k + 1 → p.edgeList = (twinFanTailWalk b k i hi hik).edgeList
  | 0, _, _, _, p, hp => by
    cases p with
    | @cons _ _ _ _ q =>
      rw [Walk.length_cons] at hp
      have hq0 : q.Nil := Walk.length_eq_zero_iff.mp (Nat.le_zero.mp (by omega))
      cases hq0
      rfl
  | k + 1, i, hi, hik, p, hp => by
    cases p with
    | @cons _ w _ hadj q =>
      rw [Walk.length_cons] at hp
      have hlayer := twinFanLayer_le_add_length hd q
      rcases w with ⟨j, hj⟩ | (a' | b')
      · have hj_adj : i + 1 = j ∨ j + 1 = i := hadj
        have hj_ge : d ≤ (j + 1) + q.length := hlayer
        have hji : j = i + 1 := by omega
        subst hji
        have hq := edgeList_eq_twinFanTailWalk hd b k (i + 1) hj (by omega) q (by omega)
        simp [twinFanTailWalk, hq]
      · dsimp [twinFanLayer] at hlayer; omega
      · have hi_last : i = d - 2 := hadj
        omega

private lemma edgeList_walk_inr_inl_to_inr_inr {d : ℕ} (hd : 2 ≤ d) (a b : Fin 4)
    (w : (twinFanGraph d).Walk (.inr (.inl a)) (.inr (.inr b))) (hw : w.length ≤ d) :
    w.edgeList = ⟨s(.inr (.inl a), .inl ⟨0, by omega⟩), by simp⟩ ::
      (twinFanTailWalk b (d - 2) 0 (by omega) (Nat.zero_add _)).edgeList := by
  cases w with
  | @cons _ u _ hadj p =>
    rw [Walk.length_cons] at hw
    have hlayer := twinFanLayer_le_add_length hd p
    rcases u with ⟨i, hi⟩ | (a' | b')
    · have hi0 : i = 0 := hadj
      subst hi0
      have hp := edgeList_eq_twinFanTailWalk hd b (d - 2) 0 hi (Nat.zero_add _) p (by omega)
      simp [hp]
    · dsimp [twinFanLayer] at hlayer; omega
    · exact hadj.elim

private lemma exists_exit_edge_mem_edgeList {V : Type*} {G : SimpleGraph V} {S : Set V} {x₀ : V}
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → v = x₀) {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (p : G.Walk a b) :
    ∃ u ∈ S, ∃ hadj : G.Adj u x₀, ⟨s(u, x₀), hadj⟩ ∈ p.edgeList := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a w _ hadj q ih =>
    by_cases hw : w ∈ S
    · obtain ⟨u, hu, hu_adj, hmem⟩ := ih hw hb
      exact ⟨u, hu, hu_adj, List.mem_cons_of_mem _ hmem⟩
    · obtain rfl := hcut a ha w hw hadj
      exact ⟨a, ha, hadj, List.mem_cons_self⟩

private lemma eq_of_nodup_map_edgeList {V α : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {l : List G.edgeSet} (hnd : (l.map (c ·)).Nodup) {e₁ e₂ : G.edgeSet}
    (h₁ : e₁ ∈ l) (h₂ : e₂ ∈ l) (hc : c e₁ = c e₂) : e₁ = e₂ := by
  induction l with
  | nil => cases h₁
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact (hnd.1 (hc ▸ List.mem_map_of_mem h₂')).elim
    · exact (hnd.1 (hc.symm ▸ List.mem_map_of_mem h₁')).elim
    · exact ih hnd.2 h₁' h₂'

/-- For every `2 ≤ d`, `SimpleGraph.twinFanGraph d` cannot be rainbow-connected using `d`
colors. -/
theorem not_isKRainbowConnected_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    ¬ (twinFanGraph d).IsKRainbowConnected d := by
  classical
  rintro ⟨c, hc⟩
  let x₀ : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4 := .inl ⟨0, by omega⟩
  let tailEdges : List (twinFanGraph d).edgeSet :=
    (twinFanTailWalk (d := d) 0 (d - 2) 0 (by omega) (Nat.zero_add _)).edgeList
  let L : List (Fin d) := tailEdges.map (c ·)
  have hL_len : L.length = d - 1 := by
    simp only [L, tailEdges, List.length_map, Walk.length_edgeList, length_twinFanTailWalk]
    omega
  let legEdge : Fin 4 → (twinFanGraph d).edgeSet :=
    fun a ↦ ⟨s(.inr (.inl a), x₀), by simp [x₀]⟩
  have hleg_nodup : ∀ a : Fin 4, (c (legEdge a) :: L).Nodup := fun a ↦ by
    obtain ⟨w, hw_rb⟩ := isRainbowConnectedColoring_iff.mp hc
      (by simp : (.inr (.inl a) : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) ≠ .inr (.inr 0))
    have hw_len : w.length ≤ d := by simpa using hw_rb.length_le_card_of_fintype
    have hw_edges := edgeList_walk_inr_inl_to_inr_inr hd a 0 w hw_len
    have hnd := Walk.isRainbow_iff.mp hw_rb
    rwa [hw_edges, List.map_cons] at hnd
  have hL_nodup : L.Nodup := (List.nodup_cons.mp (hleg_nodup 0)).2
  have hleg_notMem : ∀ a : Fin 4, c (legEdge a) ∉ L.toFinset := fun a ↦ by
    rw [List.mem_toFinset]
    exact (List.nodup_cons.mp (hleg_nodup a)).1
  have hcompl_card : (Finset.univ \ L.toFinset : Finset (Fin d)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      List.toFinset_card_of_nodup hL_nodup, hL_len]
    omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcompl_card
  have hleg_eq : ∀ a : Fin 4, c (legEdge a) = c₀ := fun a ↦ by
    have hmem : c (legEdge a) ∈ (Finset.univ \ L.toFinset : Finset (Fin d)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hleg_notMem a⟩
    exact Finset.mem_singleton.mp (hc₀ ▸ hmem)
  have hy02 : (.inr (.inl (0 : Fin 4)) : Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) ≠ .inr (.inl 2) :=
    Sum.inr_injective.ne (Sum.inl_injective.ne (by decide))
  obtain ⟨p, hp_rb⟩ := isRainbowConnectedColoring_iff.mp hc hy02
  let S₁ : Set (Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) := {.inr (.inl 0), .inr (.inl 1)}
  let S₂ : Set (Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4) := {.inr (.inl 2), .inr (.inl 3)}
  have hcut₁ : ∀ u ∈ S₁, ∀ v ∉ S₁, (twinFanGraph d).Adj u v → v = x₀ := by
    rintro u (rfl | rfl) v hv hadj <;>
    · rcases v with j | (a | _)
      · exact congrArg Sum.inl (Fin.ext hadj)
      · exfalso; fin_cases a <;> simp [S₁] at hadj hv
      · exact hadj.elim
  have hcut₂ : ∀ u ∈ S₂, ∀ v ∉ S₂, (twinFanGraph d).Adj u v → v = x₀ := by
    rintro u (rfl | rfl) v hv hadj <;>
    · rcases v with j | (a | _)
      · exact congrArg Sum.inl (Fin.ext hadj)
      · exfalso; fin_cases a <;> simp [S₂] at hadj hv
      · exact hadj.elim
  obtain ⟨u₁, hu₁, hadj₁, hm₁⟩ := exists_exit_edge_mem_edgeList hcut₁
    (by simp [S₁]) (by simp [S₁]) p
  obtain ⟨u₂, hu₂, hadj₂, hm₂_rev⟩ := exists_exit_edge_mem_edgeList hcut₂
    (by simp [S₂]) (by simp [S₂]) p.reverse
  have hm₂ : (⟨s(u₂, x₀), hadj₂⟩ : (twinFanGraph d).edgeSet) ∈ p.edgeList := by
    rwa [Walk.edgeList_reverse, List.mem_reverse] at hm₂_rev
  obtain ⟨a₁, rfl⟩ : ∃ a₁ : Fin 4, u₁ = .inr (.inl a₁) := by
    rcases hu₁ with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨a₂, rfl⟩ : ∃ a₂ : Fin 4, u₂ = .inr (.inl a₂) := by
    rcases hu₂ with rfl | rfl <;> exact ⟨_, rfl⟩
  have hc_eq : c ⟨s(.inr (.inl a₁), x₀), hadj₁⟩ = c ⟨s(.inr (.inl a₂), x₀), hadj₂⟩ :=
    (hleg_eq a₁).trans (hleg_eq a₂).symm
  have he_eq := eq_of_nodup_map_edgeList (Walk.isRainbow_iff.mp hp_rb) hm₁ hm₂ hc_eq
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he_eq) with ⟨hu_eq, _⟩ | ⟨hx_eq, _⟩
  · have ha_eq : a₁ = a₂ := Sum.inl_injective (Sum.inr_injective hu_eq)
    subst ha_eq
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro _ (rfl | rfl) (h | h) <;>
        exact absurd (Sum.inl_injective (Sum.inr_injective h)) (by decide)
    exact Set.disjoint_left.mp hdisj hu₁ hu₂
  · simp [x₀] at hx_eq

/-- Exact extended rainbow connection number of `SimpleGraph.twinFanGraph d` for `2 ≤ d`:
`(twinFanGraph d).rainbowConnectionNumber = (d : ℕ∞) + 1`. -/
theorem rainbowConnectionNumber_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).rainbowConnectionNumber = (d : ℕ∞) + 1 := by
  refine le_antisymm ?_
    (add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected
      (not_isKRainbowConnected_twinFanGraph hd))
  have hδ : 2 ≤ (twinFanGraph d).minDegree := (minDegree_twinFanGraph hd).symm.le
  have hI := isIntervalGraph_twinFanGraph hd
  have hbound := (IsIntervalGraph.diam_le_and_rainbowConnectionNumber_le_diam_add_one
    (connected_twinFanGraph hd) hδ hI).2
  rwa [diam_twinFanGraph hd] at hbound

/-- Natural-number form: for `2 ≤ d`,
`(twinFanGraph d).rainbowConnectionNumber.toNat = d + 1`. -/
theorem toNat_rainbowConnectionNumber_twinFanGraph {d : ℕ} (hd : 2 ≤ d) :
    (twinFanGraph d).rainbowConnectionNumber.toNat = d + 1 := by
  rw [rainbowConnectionNumber_twinFanGraph hd, ← Nat.cast_add_one, ENat.toNat_natCast]

end TwinFanGraph

/-! ### 3. Complete Bipartite Tightness and Near-Tightness ($K_{2, n}$) -/

section CompleteBipartiteExamples

/-- For every `1 ≤ n`, `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin n)` is connected. -/
theorem connected_completeBipartiteGraph_fin_two {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).Connected := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hreach : ∀ v : Fin 2 ⊕ Fin n,
      (completeBipartiteGraph (Fin 2) (Fin n)).Reachable (.inl 0) v := fun v ↦ by
    rcases v with r | j
    · exact (Adj.reachable (v := .inr j₀) (by simp)).trans (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨.inl 0⟩⟩

/-- For every `2 ≤ n`, `(completeBipartiteGraph (Fin 2) (Fin n)).minDegree = 2`. -/
theorem minDegree_completeBipartiteGraph_fin_two {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin n)).Adj] (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).minDegree = 2 := by
  have : Nonempty (Fin 2 ⊕ Fin n) := ⟨.inl 0⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hdeg_inr : ∀ j : Fin n, (completeBipartiteGraph (Fin 2) (Fin n)).degree (.inr j) = 2 :=
    fun j ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hEq : (completeBipartiteGraph (Fin 2) (Fin n)).neighborFinset (.inr j) =
          {.inl 0, .inl 1} := by
        ext v
        rcases v with r | _
        · fin_cases r <;> simp
        · simp
      rw [hEq, Finset.card_pair (Sum.inl_injective.ne (by decide))]
  have hdeg_inl : ∀ r : Fin 2, (completeBipartiteGraph (Fin 2) (Fin n)).degree (.inl r) = n :=
    fun r ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hEq : (completeBipartiteGraph (Fin 2) (Fin n)).neighborFinset (.inl r) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v
        rcases v with _ | _ <;> simp
      rw [hEq, Finset.card_map, Finset.card_fin]
  refine le_antisymm ?_ ?_
  · exact ((completeBipartiteGraph (Fin 2) (Fin n)).minDegree_le_degree (.inr j₀)).trans_eq
      (hdeg_inr j₀)
  · refine (completeBipartiteGraph (Fin 2) (Fin n)).le_minDegree_of_forall_le_degree 2 fun v ↦ ?_
    rcases v with r | j
    · rw [hdeg_inl r]; exact hn
    · rw [hdeg_inr j]

/-- For every `2 ≤ n`, `(completeBipartiteGraph (Fin 2) (Fin n)).diam = 2`. -/
theorem diam_completeBipartiteGraph_fin_two {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).diam = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin n)
  let j₀ : Fin n := ⟨0, by omega⟩
  have hediam_le : G.ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases u with r₁ | j₁ <;> rcases v with r₂ | j₂
    · calc G.edist (.inl r₁) (.inl r₂)
          ≤ G.edist (.inl r₁) (.inr j₀) + G.edist (.inr j₀) (.inl r₂) := G.edist_triangle
        _ = 2 := by
          rw [edist_eq_one_iff_adj.mpr (by simp [G]), edist_eq_one_iff_adj.mpr (by simp [G])]; rfl
    · exact (edist_eq_one_iff_adj.mpr (by simp [G])).le.trans (by decide)
    · exact (edist_eq_one_iff_adj.mpr (by simp [G])).le.trans (by decide)
    · calc G.edist (.inr j₁) (.inr j₂)
          ≤ G.edist (.inr j₁) (.inl 0) + G.edist (.inl 0) (.inr j₂) := G.edist_triangle
        _ = 2 := by
          rw [edist_eq_one_iff_adj.mpr (by simp [G]), edist_eq_one_iff_adj.mpr (by simp [G])]; rfl
  refine le_antisymm (ENat.toNat_le_of_le_natCast hediam_le) ?_
  have hconn := connected_completeBipartiteGraph_fin_two (n := n) (by omega)
  obtain ⟨p, hp⟩ := (hconn (.inl 0) (.inl 1)).exists_walk_length_eq_dist
  have h2 : 2 ≤ p.length := by
    cases p with
    | @cons _ _ _ h₁ q =>
      cases q with
      | nil => simp at h₁
      | cons _ _ => simp [Walk.length_cons]
  exact (hp ▸ h2).trans (G.dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

/-- For `10 ≤ n`, $K_{2, n}$ is a connected AT-free graph of minimum degree `2`, diameter `2`, and
rainbow connection number `4 = diam + 2` (one below the AT-free upper bound `diam + 3`). -/
theorem completeBipartiteGraph_fin_two_atFree_rainbowConnectionNumber {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin n)).Adj] (hn : 10 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).IsATFree ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).minDegree = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).diam = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber =
        ((completeBipartiteGraph (Fin 2) (Fin n)).diam : ℕ∞) + 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber.toNat =
        (completeBipartiteGraph (Fin 2) (Fin n)).diam + 2 := by
  have hdiam := diam_completeBipartiteGraph_fin_two (n := n) (by omega)
  refine ⟨connected_completeBipartiteGraph_fin_two (n := n) (by omega),
    PaperLib.SimpleGraph.isATFree_completeBipartiteGraph_fin_two n,
    minDegree_completeBipartiteGraph_fin_two (n := n) (by omega),
    hdiam, ?_, ?_⟩
  · rw [rainbowConnectionNumber_completeBipartiteGraph_fin_two hn, hdiam]
    rfl
  · rw [toNat_rainbowConnectionNumber_completeBipartiteGraph_fin_two hn, hdiam]

/-- For `10 ≤ n`, $K_{2, n}$ is a connected chain graph of minimum degree `2`, diameter `2`, and
rainbow connection number `4`, attaining the chain-graph upper bound. -/
theorem completeBipartiteGraph_fin_two_chainGraph_rainbowConnectionNumber {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin n)).Adj] (hn : 10 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin n)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).IsChainGraph ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).minDegree = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).diam = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber = 4 ∧
      (completeBipartiteGraph (Fin 2) (Fin n)).rainbowConnectionNumber.toNat = 4 :=
  ⟨connected_completeBipartiteGraph_fin_two (n := n) (by omega),
    isChainGraph_completeBipartiteGraph (Fin 2) (Fin n),
    minDegree_completeBipartiteGraph_fin_two (n := n) (by omega),
    diam_completeBipartiteGraph_fin_two (n := n) (by omega),
    rainbowConnectionNumber_completeBipartiteGraph_fin_two hn,
    toNat_rainbowConnectionNumber_completeBipartiteGraph_fin_two hn⟩

end CompleteBipartiteExamples

/-! ### 4. $K_{2, m} + e$ Threshold and Bridgeless Chordal Family (`k2PlusEdgeGraph`) -/

section K2PlusEdgeGraph

/-- The graph $K_{2, m} + e$ on `Fin 2 ⊕ Fin m`, obtained from
`SimpleGraph.completeBipartiteGraph (Fin 2) (Fin m)` by adding the edge between `Sum.inl 0` and
`Sum.inl 1`. -/
def k2PlusEdgeGraph (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by rcases u with a | _ <;> rcases v with b | _ <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with a | _ <;> simp_all⟩

/-- Decidable adjacency instance for `k2PlusEdgeGraph`. -/
instance instDecidableRelK2PlusEdgeGraphAdj (m : ℕ) : DecidableRel (k2PlusEdgeGraph m).Adj :=
  fun u v ↦
    match u, v with
    | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
    | .inl _, .inr _ => inferInstanceAs (Decidable True)
    | .inr _, .inl _ => inferInstanceAs (Decidable True)
    | .inr _, .inr _ => inferInstanceAs (Decidable False)

theorem k2PlusEdgeGraph_def (m : ℕ) :
    k2PlusEdgeGraph m =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => a ≠ b
          | .inl _, .inr _ => True
          | .inr _, .inl _ => True
          | .inr _, .inr _ => False
        symm := (k2PlusEdgeGraph m).symm
        loopless := (k2PlusEdgeGraph m).loopless } := rfl

@[simp, grind =] theorem k2PlusEdgeGraph_adj_inl_inl {m : ℕ} {a b : Fin 2} :
    (k2PlusEdgeGraph m).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp] theorem k2PlusEdgeGraph_adj_inl_inr {m : ℕ} (a : Fin 2) (j : Fin m) :
    (k2PlusEdgeGraph m).Adj (.inl a) (.inr j) := trivial

@[simp] theorem k2PlusEdgeGraph_adj_inr_inl {m : ℕ} (j : Fin m) (a : Fin 2) :
    (k2PlusEdgeGraph m).Adj (.inr j) (.inl a) := trivial

@[simp] theorem not_k2PlusEdgeGraph_adj_inr_inr {m : ℕ} {i j : Fin m} :
    ¬ (k2PlusEdgeGraph m).Adj (.inr i) (.inr j) := id

/-- `SimpleGraph.k2PlusEdgeGraph m` equals `completeBipartiteGraph (Fin 2) (Fin m)` with the
single edge between `Sum.inl 0` and `Sum.inl 1` adjoined. -/
theorem k2PlusEdgeGraph_eq_sup_edge (m : ℕ) :
    k2PlusEdgeGraph m =
      completeBipartiteGraph (Fin 2) (Fin m) ⊔ SimpleGraph.edge (.inl 0) (.inl 1) := by
  ext u v
  rcases u with a | i <;> rcases v with b | j
  · fin_cases a <;> fin_cases b <;> simp [edge_adj]
  · simp [edge_adj]
  · simp [edge_adj]
  · simp [edge_adj]

/-- For every `m : ℕ`, `SimpleGraph.k2PlusEdgeGraph m` is connected. -/
theorem connected_k2PlusEdgeGraph (m : ℕ) : (k2PlusEdgeGraph m).Connected := by
  have hreach : ∀ v : Fin 2 ⊕ Fin m, (k2PlusEdgeGraph m).Reachable (.inl 0) v := fun v ↦ by
    rcases v with r | j
    · fin_cases r
      · exact Reachable.refl _
      · exact Adj.reachable (k2PlusEdgeGraph_adj_inl_inl.mpr (by decide))
    · exact Adj.reachable trivial
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨.inl 0⟩⟩

/-- For every `m : ℕ`, `SimpleGraph.k2PlusEdgeGraph m` is a threshold graph (witnessed by weights
`Sum.inl _ ↦ 1` and `Sum.inr _ ↦ 0`). -/
theorem isThresholdGraph_k2PlusEdgeGraph (m : ℕ) : (k2PlusEdgeGraph m).IsThresholdGraph := by
  refine ⟨Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0), 1 / 2, ?_⟩
  ext u v
  rw [weightedThresholdGraph_adj]
  rcases u with a | i <;> rcases v with b | j <;> simp <;> norm_num

/-- For every `m : ℕ`, `SimpleGraph.k2PlusEdgeGraph m` is chordal. -/
theorem isChordal_k2PlusEdgeGraph (m : ℕ) : (k2PlusEdgeGraph m).IsChordal :=
  (isThresholdGraph_k2PlusEdgeGraph m).isChordal

/-- For every `1 ≤ m`, `SimpleGraph.k2PlusEdgeGraph m` is bridgeless (`¬ IsBridge e` for every
`e : Sym2 (Fin 2 ⊕ Fin m)`). -/
theorem not_isBridge_k2PlusEdgeGraph {m : ℕ} (hm : 1 ≤ m) (e : Sym2 (Fin 2 ⊕ Fin m)) :
    ¬ (k2PlusEdgeGraph m).IsBridge e := by
  let j₀ : Fin m := ⟨0, hm⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [isBridge_iff, not_not]
    have step2 {w : Fin 2 ⊕ Fin m}
        (h₁ : (k2PlusEdgeGraph m).Adj u w) (h₂ : (k2PlusEdgeGraph m).Adj w v)
        (hwu : w ≠ u) (hwv : w ≠ v) :
        ((k2PlusEdgeGraph m).deleteEdges {s(u, v)}).Reachable u v := by
      have hd₁ : ((k2PlusEdgeGraph m).deleteEdges {s(u, v)}).Adj u w := by
        rw [deleteEdges_adj]
        refine ⟨h₁, fun hmem ↦ ?_⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨_, hwv'⟩ | ⟨_, hwu'⟩
        · exact hwv hwv'
        · exact hwu hwu'
      have hd₂ : ((k2PlusEdgeGraph m).deleteEdges {s(u, v)}).Adj w v := by
        rw [deleteEdges_adj]
        refine ⟨h₂, fun hmem ↦ ?_⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨hwu', _⟩ | ⟨hwv', _⟩
        · exact hwu hwu'
        · exact hwv hwv'
      exact hd₁.reachable.trans hd₂.reachable
    rcases eq_or_ne u v with rfl | _
    · exact Reachable.refl u
    · rcases u with a | i <;> rcases v with b | j
      · exact step2 (w := .inr j₀) trivial trivial (by simp) (by simp)
      · have ha : a ≠ 1 - a := by fin_cases a <;> decide
        exact step2 (w := .inl (1 - a)) (k2PlusEdgeGraph_adj_inl_inl.mpr ha) trivial
          (Sum.inl_injective.ne ha.symm) (by simp)
      · have hb : 1 - b ≠ b := by fin_cases b <;> decide
        exact step2 (w := .inl (1 - b)) trivial (k2PlusEdgeGraph_adj_inl_inl.mpr hb)
          (by simp) (Sum.inl_injective.ne hb)
      · exact step2 (w := .inl 0) trivial trivial (by simp) (by simp)

/-- For every `1 ≤ m`, `(k2PlusEdgeGraph m).minDegree = 2`. -/
theorem minDegree_k2PlusEdgeGraph {m : ℕ} (hm : 1 ≤ m) :
    (k2PlusEdgeGraph m).minDegree = 2 := by
  have : Nonempty (Fin 2 ⊕ Fin m) := ⟨.inl 0⟩
  let j₀ : Fin m := ⟨0, hm⟩
  have hdeg_inr : ∀ j : Fin m, (k2PlusEdgeGraph m).degree (.inr j) = 2 := fun j ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hEq : (k2PlusEdgeGraph m).neighborFinset (.inr j) = {.inl 0, .inl 1} := by
      ext v
      rcases v with r | _
      · fin_cases r <;> simp
      · simp
    rw [hEq, Finset.card_pair (Sum.inl_injective.ne (by decide))]
  refine le_antisymm
    (((k2PlusEdgeGraph m).minDegree_le_degree (.inr j₀)).trans_eq (hdeg_inr j₀)) ?_
  refine (k2PlusEdgeGraph m).le_minDegree_of_forall_le_degree 2 fun v ↦ ?_
  rcases v with r | j
  · rw [← card_neighborFinset_eq_degree]
    have hr : r ≠ 1 - r := by fin_cases r <;> decide
    have hsub : ({.inl (1 - r), .inr j₀} : Finset (Fin 2 ⊕ Fin m)) ⊆
        (k2PlusEdgeGraph m).neighborFinset (.inl r) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset _ _ _).mpr (k2PlusEdgeGraph_adj_inl_inl.mpr hr)
      · rw [Finset.mem_singleton.mp hx', mem_neighborFinset]; trivial
    calc 2 = ({.inl (1 - r), .inr j₀} : Finset (Fin 2 ⊕ Fin m)).card :=
          (Finset.card_pair (by simp)).symm
      _ ≤ ((k2PlusEdgeGraph m).neighborFinset (.inl r)).card := Finset.card_le_card hsub
  · rw [hdeg_inr j]

/-- For every `m : ℕ`, `(k2PlusEdgeGraph m).radius = 1`. -/
theorem radius_k2PlusEdgeGraph (m : ℕ) : (k2PlusEdgeGraph m).radius = 1 := by
  have : Nontrivial (Fin 2 ⊕ Fin m) := ⟨.inl 0, .inl 1, Sum.inl_injective.ne (by decide)⟩
  have hge : 1 ≤ (k2PlusEdgeGraph m).radius :=
    Order.one_le_iff_ne_zero.mpr (k2PlusEdgeGraph m).radius_ne_zero_of_nontrivial
  refine le_antisymm ?_ hge
  refine radius_le_eccent (u := .inl 0) |>.trans (iSup_le fun v ↦ ?_)
  rcases v with r | _
  · fin_cases r
    · simp
    · exact (edist_eq_one_iff_adj.mpr (k2PlusEdgeGraph_adj_inl_inl.mpr (by decide))).le
  · exact (edist_eq_one_iff_adj.mpr trivial).le

/-- Natural-number form: for every `m : ℕ`, `(k2PlusEdgeGraph m).radius.toNat = 1`. -/
theorem toNat_radius_k2PlusEdgeGraph (m : ℕ) : (k2PlusEdgeGraph m).radius.toNat = 1 := by
  rw [radius_k2PlusEdgeGraph]
  rfl

/-- For every `2 ≤ m`, `(k2PlusEdgeGraph m).diam = 2`. -/
theorem diam_k2PlusEdgeGraph {m : ℕ} (hm : 2 ≤ m) : (k2PlusEdgeGraph m).diam = 2 := by
  have hdom : (k2PlusEdgeGraph m).IsDominatingSet ({.inl 0} : Set (Fin 2 ⊕ Fin m)) := by
    rw [isDominatingSet_iff]
    intro v hv
    refine ⟨.inl 0, Set.mem_singleton _, ?_⟩
    rcases v with r | _
    · fin_cases r
      · exact (hv (Set.mem_singleton _)).elim
      · exact k2PlusEdgeGraph_adj_inl_inl.mpr (by decide)
    · trivial
  refine le_antisymm (PaperLib.SimpleGraph.diam_le_two_of_isDominatingSet_singleton hdom) ?_
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, hm⟩
  have hconn := connected_k2PlusEdgeGraph m
  obtain ⟨p, hp⟩ := (hconn (.inr j₀) (.inr j₁)).exists_walk_length_eq_dist
  have hj_ne : (.inr j₀ : Fin 2 ⊕ Fin m) ≠ .inr j₁ :=
    Sum.inr_injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  have h2 : 2 ≤ p.length := by
    generalize hu : (.inr j₀ : Fin 2 ⊕ Fin m) = u at p
    generalize hv : (.inr j₁ : Fin 2 ⊕ Fin m) = v at p
    cases p with
    | nil => exact (hj_ne (hu.trans hv.symm)).elim
    | @cons _ w _ h₁ q =>
      cases q with
      | nil => subst hu hv; exact h₁.elim
      | cons _ _ => simp [Walk.length_cons]
  exact (hp ▸ h2).trans ((k2PlusEdgeGraph m).dist_le_diam (connected_iff_ediam_ne_top.mp hconn))

/-- **Edge-subdivision reduction**: if `SimpleGraph.k2PlusEdgeGraph m` is `2`-rainbow-connected,
then subdividing the edge `s(Sum.inl 0, Sum.inl 1)` with a new right-part vertex, retaining its
color on one half, and assigning a third color to the other half yields a `3`-rainbow-connected
coloring of `SimpleGraph.completeBipartiteGraph (Fin 2) (Fin (m + 1))`. -/
theorem isKRainbowConnected_completeBipartiteGraph_of_k2PlusEdgeGraph {m : ℕ}
    (h : (k2PlusEdgeGraph m).IsKRainbowConnected 2) :
    (completeBipartiteGraph (Fin 2) (Fin (m + 1))).IsKRainbowConnected 3 := by
  obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp h
  have he01 : (k2PlusEdgeGraph m).Adj (.inl 0) (.inl 1) :=
    k2PlusEdgeGraph_adj_inl_inl.mpr (by decide)
  let c_e : Fin 2 := c ⟨s(.inl 0, .inl 1), he01⟩
  let f : Fin 2 → Fin (m + 1) → Fin 3 := fun r j ↦
    if hlt : j.val < m then
      Fin.castLE (by decide) (c ⟨s(.inl r, .inr ⟨j.val, hlt⟩), trivial⟩)
    else if r.val = 0 then
      Fin.castLE (by decide) c_e
    else
      2
  let c₀ : Sym2 (Fin 2 ⊕ Fin (m + 1)) → Fin 3 :=
    Sym2.lift ⟨fun u v ↦
      match u, v with
      | .inl r, .inr j => f r j
      | .inr j, .inl r => f r j
      | _, _ => 0,
      fun u v ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> rfl⟩
  have hadj_lr : ∀ (r : Fin 2) (j : Fin (m + 1)),
      (completeBipartiteGraph (Fin 2) (Fin (m + 1))).Adj (.inl r) (.inr j) :=
    fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  have hadj_rl : ∀ (j : Fin (m + 1)) (r : Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin (m + 1))).Adj (.inr j) (.inl r) :=
    fun _ _ ↦ Or.inr ⟨rfl, rfl⟩
  have hlast_walk : ∀ {a b : Fin (m + 1)}, a.val < m → ¬ b.val < m →
      ∃ p : (completeBipartiteGraph (Fin 2) (Fin (m + 1))).Walk (.inr a) (.inr b),
        p.IsRainbow (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin (m + 1))) c₀) := by
    intro a b ha hb
    refine ⟨Walk.cons (hadj_rl a 1) (hadj_lr 1 b).toWalk,
      (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
    simp only [EdgeLabeling.ofSym2_apply, c₀, Sym2.lift_mk]
    intro hEq
    have hv := congrArg Fin.val hEq
    simp only [f, ha, hb, ↓reduceDIte, Fin.val_one, one_ne_zero, ↓reduceIte,
      Fin.val_castLE, Fin.val_two] at hv
    exact absurd hv (ne_of_lt (c _).isLt)
  rw [isKRainbowConnected_iff_exists_sym2 (by decide)]
  refine ⟨c₀, isRainbowConnectedColoring_iff.mpr fun u v huv ↦ ?_⟩
  rcases u with r₁ | j₁ <;> rcases v with r₂ | j₂
  · refine ⟨Walk.cons (hadj_lr r₁ (Fin.last m)) (hadj_rl (Fin.last m) r₂).toWalk,
      (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
    simp only [EdgeLabeling.ofSym2_apply, c₀, Sym2.lift_mk]
    have hr : r₁ ≠ r₂ := fun hEq ↦ huv (congrArg Sum.inl hEq)
    intro hEq
    have hv := congrArg Fin.val hEq
    fin_cases r₁ <;> fin_cases r₂
    · exact hr rfl
    · simp only [f, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.zero_eta, Fin.val_zero, ↓reduceIte,
        Fin.mk_one, Fin.val_one, one_ne_zero, Fin.val_castLE, Fin.val_two] at hv
      exact absurd hv (ne_of_lt c_e.isLt)
    · simp only [f, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.mk_one, Fin.val_one, one_ne_zero,
        ↓reduceIte, Fin.zero_eta, Fin.val_zero, Fin.val_two, Fin.val_castLE] at hv
      exact absurd hv.symm (ne_of_lt c_e.isLt)
    · exact hr rfl
  · exact ⟨(hadj_lr r₁ j₂).toWalk, Walk.isRainbow_toWalk _ _⟩
  · exact ⟨(hadj_rl j₁ r₂).toWalk, Walk.isRainbow_toWalk _ _⟩
  · have hj : j₁ ≠ j₂ := fun hEq ↦ huv (congrArg Sum.inr hEq)
    by_cases hj₁ : j₁.val < m
    · by_cases hj₂ : j₂.val < m
      · let i₁ : Fin m := ⟨j₁.val, hj₁⟩
        let i₂ : Fin m := ⟨j₂.val, hj₂⟩
        have hi : (.inr i₁ : Fin 2 ⊕ Fin m) ≠ .inr i₂ :=
          Sum.inr_injective.ne fun hEq ↦ hj (Fin.ext (congrArg (Fin.val (n := m)) hEq))
        obtain ⟨w, h₁, _, hne_col⟩ := hc.exists_common_adj_of_fin_two hi (by simp)
        rcases w with r | _
        · refine ⟨Walk.cons (hadj_rl j₁ r) (hadj_lr r j₂).toWalk,
            (Walk.isRainbow_cons_toWalk_iff _ _ _).mpr ?_⟩
          simp only [EdgeLabeling.ofSym2_apply, c₀, Sym2.lift_mk, f, hj₁, hj₂, ↓reduceDIte,
            ne_eq, (Fin.castLE_injective _).eq_iff]
          intro hEq_c
          apply hne_col
          have he₁ : (⟨s(.inr i₁, .inl r), h₁⟩ : (k2PlusEdgeGraph m).edgeSet) =
              ⟨s(.inl r, .inr i₁), trivial⟩ := Subtype.ext Sym2.eq_swap
          exact he₁ ▸ hEq_c
        · exact h₁.elim
      · exact hlast_walk hj₁ hj₂
    · have hj₂ : j₂.val < m := by
        have := j₁.isLt; have := j₂.isLt; have := Fin.val_ne_of_ne hj; omega
      obtain ⟨p, hp⟩ := hlast_walk hj₂ hj₁
      exact ⟨p.reverse, hp.reverse⟩

/-- For every `9 ≤ m`, `SimpleGraph.k2PlusEdgeGraph m` is not `2`-rainbow-connected. -/
theorem not_isKRainbowConnected_k2PlusEdgeGraph {m : ℕ} (hm : 9 ≤ m) :
    ¬ (k2PlusEdgeGraph m).IsKRainbowConnected 2 :=
  fun h ↦ not_isKRainbowConnected_completeBipartiteGraph_fin_two_three (by omega : 10 ≤ m + 1)
    (isKRainbowConnected_completeBipartiteGraph_of_k2PlusEdgeGraph h)

/-- Exact extended rainbow connection number of `SimpleGraph.k2PlusEdgeGraph m` for `9 ≤ m`:
`(k2PlusEdgeGraph m).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_k2PlusEdgeGraph {m : ℕ} (hm : 9 ≤ m) :
    (k2PlusEdgeGraph m).rainbowConnectionNumber = 3 := by
  refine le_antisymm ?_
    (add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected
      (not_isKRainbowConnected_k2PlusEdgeGraph hm))
  have hδ : 2 ≤ (k2PlusEdgeGraph m).minDegree :=
    (minDegree_k2PlusEdgeGraph (by omega : 1 ≤ m)).symm.le
  exact (IsThresholdGraph.diam_le_and_rainbowConnectionNumber_le_three
    (connected_k2PlusEdgeGraph m) hδ (isThresholdGraph_k2PlusEdgeGraph m)).2

/-- Natural-number form: for `9 ≤ m`, `(k2PlusEdgeGraph m).rainbowConnectionNumber.toNat = 3`. -/
theorem toNat_rainbowConnectionNumber_k2PlusEdgeGraph {m : ℕ} (hm : 9 ≤ m) :
    (k2PlusEdgeGraph m).rainbowConnectionNumber.toNat = 3 := by
  rw [rainbowConnectionNumber_k2PlusEdgeGraph hm]
  rfl

end K2PlusEdgeGraph

/-! ### 5. Existential Tightness and Near-Tightness Statements -/

section ExistentialTightness

/-- For every prescribed diameter `2 ≤ d`, there exists a finite connected interval graph `G` with
`2 ≤ G.minDegree`, `G.diam = d`, and `G.rainbowConnectionNumber = (G.diam : ℕ∞) + 1`. -/
theorem exists_intervalGraph_diam_eq_and_rainbowConnectionNumber_eq_diam_add_one {d : ℕ}
    (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsIntervalGraph ∧ 2 ≤ G.minDegree ∧ G.diam = d ∧
      G.rainbowConnectionNumber = (G.diam : ℕ∞) + 1 ∧
      G.rainbowConnectionNumber.toNat = G.diam + 1 := by
  refine ⟨Fin (d - 1) ⊕ Fin 4 ⊕ Fin 4, inferInstance, twinFanGraph d, inferInstance,
    connected_twinFanGraph hd, isIntervalGraph_twinFanGraph hd,
    (minDegree_twinFanGraph hd).symm.le, diam_twinFanGraph hd, ?_, ?_⟩
  · rw [rainbowConnectionNumber_twinFanGraph hd, diam_twinFanGraph hd]
  · rw [toNat_rainbowConnectionNumber_twinFanGraph hd, diam_twinFanGraph hd]

/-- There exists a finite connected interval graph `G` with `2 ≤ G.minDegree` attaining the upper
bound `G.rainbowConnectionNumber = (G.diam : ℕ∞) + 1`. -/
theorem exists_intervalGraph_rainbowConnectionNumber_eq_diam_add_one :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsIntervalGraph ∧ 2 ≤ G.minDegree ∧
      G.rainbowConnectionNumber = (G.diam : ℕ∞) + 1 ∧
      G.rainbowConnectionNumber.toNat = G.diam + 1 := by
  obtain ⟨V, hV, G, hAdj, hconn, hI, hδ, _, hrc, hrc_nat⟩ :=
    exists_intervalGraph_diam_eq_and_rainbowConnectionNumber_eq_diam_add_one (d := 2) (by decide)
  exact ⟨V, hV, G, hAdj, hconn, hI, hδ, hrc, hrc_nat⟩

/-- There exists a finite connected threshold graph `G` with `2 ≤ G.minDegree` attaining the upper
bound `G.rainbowConnectionNumber = 3`. -/
theorem exists_thresholdGraph_rainbowConnectionNumber_eq_three :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ 2 ≤ G.minDegree ∧
      G.rainbowConnectionNumber = 3 ∧ G.rainbowConnectionNumber.toNat = 3 :=
  ⟨Fin 2 ⊕ Fin 9, inferInstance, k2PlusEdgeGraph 9, inferInstance,
    connected_k2PlusEdgeGraph 9, isThresholdGraph_k2PlusEdgeGraph 9,
    (minDegree_k2PlusEdgeGraph (by decide)).symm.le,
    rainbowConnectionNumber_k2PlusEdgeGraph (by decide),
    toNat_rainbowConnectionNumber_k2PlusEdgeGraph (by decide)⟩

/-- There exists a finite connected chain graph `G` with `2 ≤ G.minDegree` attaining the upper
bound `G.rainbowConnectionNumber = 4`. -/
theorem exists_chainGraph_rainbowConnectionNumber_eq_four :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsChainGraph ∧ 2 ≤ G.minDegree ∧
      G.rainbowConnectionNumber = 4 ∧ G.rainbowConnectionNumber.toNat = 4 := by
  classical
  obtain ⟨hconn, hC, hδ, _, hrc, hrc_nat⟩ :=
    completeBipartiteGraph_fin_two_chainGraph_rainbowConnectionNumber (n := 10) (by decide)
  exact ⟨Fin 2 ⊕ Fin 10, inferInstance, completeBipartiteGraph (Fin 2) (Fin 10), inferInstance,
    hconn, hC, hδ.symm.le, hrc, hrc_nat⟩

/-- There exists a finite connected AT-free graph `G` with `2 ≤ G.minDegree` and
`G.rainbowConnectionNumber = (G.diam : ℕ∞) + 2` (`1` less than the upper bound `G.diam + 3`). -/
theorem exists_atFree_rainbowConnectionNumber_eq_diam_add_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsATFree ∧ 2 ≤ G.minDegree ∧
      G.rainbowConnectionNumber = (G.diam : ℕ∞) + 2 ∧
      G.rainbowConnectionNumber.toNat = G.diam + 2 := by
  classical
  obtain ⟨hconn, hAT, hδ, _, hrc, hrc_nat⟩ :=
    completeBipartiteGraph_fin_two_atFree_rainbowConnectionNumber (n := 10) (by decide)
  exact ⟨Fin 2 ⊕ Fin 10, inferInstance, completeBipartiteGraph (Fin 2) (Fin 10), inferInstance,
    hconn, hAT, hδ.symm.le, hrc, hrc_nat⟩

end ExistentialTightness

/-! ### 6. Exact Rainbow Connection Number of Unit-Interval Graphs with $\delta(G) \ge 2$ -/

section UnitIntervalMinDegree

variable {V : Type*}

/-- Every finite connected unit-interval graph `G` with `2 ≤ G.minDegree` satisfies
`G.rainbowConnectionNumber = (G.diam : ℕ∞)`. See also
`SimpleGraph.IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam`, which drops the minimum-degree
assumption. -/
theorem IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hU : G.IsUnitIntervalGraph)
    (hδ : 2 ≤ G.minDegree) :
    G.rainbowConnectionNumber = (G.diam : ℕ∞) := by
  by_cases htop : G = ⊤
  · have : Nontrivial V := nontrivial_of_two_le_minDegree hδ
    subst htop
    rw [rainbowConnectionNumber_top_of_nontrivial, diam_top, Nat.cast_one]
  · exact hU.rainbowConnectionNumber_eq_diam hG

/-- Natural-number form of
`IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam_of_two_le_minDegree`. -/
theorem IsUnitIntervalGraph.toNat_rainbowConnectionNumber_eq_diam_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hU : G.IsUnitIntervalGraph)
    (hδ : 2 ≤ G.minDegree) :
    G.rainbowConnectionNumber.toNat = G.diam := by
  rw [IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam_of_two_le_minDegree hG hU hδ,
    ENat.toNat_natCast]

end UnitIntervalMinDegree

end Papers.arxiv_1010_2296
