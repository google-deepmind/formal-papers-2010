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
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Papers.arxiv_1010_2296.TwoWayDomination

import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph

/-!
# Bridgeless Chordal Graphs and the $3 \cdot \mathrm{rad}(G)$ Rainbow Connection Bound

This module formalizes bridgeless graphs, distance-ball induced subgraphs of bridgeless chordal
graphs, and the sharp $3 \cdot \mathrm{rad}(G)$ upper bound on the rainbow connection number of
finite connected bridgeless chordal graphs from Sections 1.1, 2, 3.4, and 3.5 of Chandran, Das,
Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Bridgeless graphs (`IsBridgeless`)**: simple graphs having no bridge edges,
   together with isomorphism invariance, equivalence with $2$-edge-connectivity on connected
   graphs, absence of pendant vertices, and the minimum-degree lower bound $\delta(G) \ge 2$ on
   nontrivial finite connected bridgeless graphs.
2. **Closed metric balls and step-neighborhood unions**: proves the identity
   $\bigcup_{i \le l} N^i(\{v\}) = B_G(v, l)$, connectedness and root-distance preservation on
   `G.induce (G.metricBall v l)`, and the induced eccentricity and radius bounds
   $\mathrm{ecc}_{G[B(v, l)]}(v) \le l$ and $\mathrm{rad}(G[B(v, l)]) \le l$.
3. **Hereditary bridgelessness of metric balls in chordal graphs**: proves that for every finite
   connected bridgeless chordal graph `G`, vertex `v`, and radius `l : ℕ` (in particular for
   `l ≤ (G.eccent v).toNat`), the induced subgraph on $\bigcup_{i \le l} N^i(\{v\}) = B_G(v, l)$
   is connected, bridgeless, and chordal.
4. **Sharp $3 \cdot \mathrm{rad}(G)$ rainbow connection bound**: proves
   $\mathrm{rc}(G) \le 3 \cdot \mathrm{rad}(G)$ (in both `ℕ∞` and `ℕ`) for every finite connected
   bridgeless chordal graph by strong induction on $\mathrm{rad}(G)$ via connected two-way
   domination, and constructs a concrete $7$-vertex bridgeless threshold (hence chordal) witness
   attaining $\mathrm{rc}(G) = 3 \cdot \mathrm{rad}(G) = 3$ with $\mathrm{rad}(G) = 1$.

## Main declarations

- **Bridgeless graphs**:
  `IsBridgeless`, `isBridgeless_def`, `isBridgeless_iff`,
  `isBridgeless_iff_forall_adj_not_isBridge`,
  `isBridgeless_bot`, `isBridgeless_of_subsingleton`,
  `Iso.isBridgeless_iff`,
  `Connected.isBridgeless_iff_forall_not_isBridge`,
  `Connected.isBridgeless_iff_isEdgeConnected_two`,
  `IsBridgeless.not_isPendantVertex`,
  `IsBridgeless.pendantSet_eq_empty`,
  `IsBridgeless.two_le_minDegree`.
- **Metric balls and step-neighborhood unions**:
  `biUnion_le_stepNeighborSet_singleton`,
  `connected_induce_metricBall`,
  `edist_induce_metricBall_center`,
  `eccent_induce_metricBall_center_le`,
  `radius_induce_metricBall_le`.
- **Metric balls in bridgeless chordal graphs**:
  `IsChordal.isBridgeless_induce_metricBall`,
  `IsChordal.isBridgeless_induce_biUnion_stepNeighborSet`,
  `IsChordal.induce_metricBall_bridgeless`,
  `IsChordal.induce_biUnion_stepNeighborSet_bridgeless`,
  `IsChordal.induce_biUnion_stepNeighborSet_bridgeless_of_le_eccent`.
- **Rainbow connection bound and tightness**:
  `IsChordal.toNat_rainbowConnectionNumber_le_three_mul_radius`,
  `IsChordal.rainbowConnectionNumber_le_three_mul_radius`,
  `exists_bridgeless_isChordal_rainbowConnectionNumber_eq_three_mul_radius`.

## Source correspondence

Corresponds to Sections 1.1, 2, 3.4, and 3.5 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Section 1.1 (line 113, bridgeless graphs): `IsBridgeless`,
  `Connected.isBridgeless_iff_forall_not_isBridge`,
  `Connected.isBridgeless_iff_isEdgeConnected_two`, `IsBridgeless.not_isPendantVertex`,
  `IsBridgeless.two_le_minDegree`.
- Lemma 11 (Section 3.5, lines 472–481):
  `biUnion_le_stepNeighborSet_singleton`, `IsChordal.isBridgeless_induce_metricBall`,
  `IsChordal.isBridgeless_induce_biUnion_stepNeighborSet`,
  `IsChordal.induce_metricBall_bridgeless`,
  `IsChordal.induce_biUnion_stepNeighborSet_bridgeless`,
  `IsChordal.induce_biUnion_stepNeighborSet_bridgeless_of_le_eccent`.
- Theorem 5 and Example 3 (Sections 2, 3.4, and 3.5, lines 216–220, 457–463, and 486–498):
  `IsChordal.rainbowConnectionNumber_le_three_mul_radius`,
  `IsChordal.toNat_rainbowConnectionNumber_le_three_mul_radius`,
  `exists_bridgeless_isChordal_rainbowConnectionNumber_eq_three_mul_radius`.
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Bridgeless Graphs -/

section Bridgeless

variable {V W : Type*}

/-- A simple graph `G` is **bridgeless** if none of its edges is a bridge of `G`. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e

/-- Definitional expansion of `IsBridgeless`. -/
theorem isBridgeless_def (G : SimpleGraph V) :
    IsBridgeless G = ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e := rfl

-- `@[simp]` omitted on `isBridgeless_iff` so `isBridgeless_bot` stays in `simpNF`.
/-- Logical characterization of `IsBridgeless`. -/
@[grind =]
theorem isBridgeless_iff {G : SimpleGraph V} :
    IsBridgeless G ↔ ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e := Iff.rfl

/-- Adjacency characterization of `IsBridgeless`: no adjacent vertex pair forms a
bridge. -/
theorem isBridgeless_iff_forall_adj_not_isBridge {G : SimpleGraph V} :
    IsBridgeless G ↔ ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) := by
  simp [isBridgeless_iff, Sym2.forall]

/-- The edgeless graph `⊥` on any vertex type is vacuously bridgeless. -/
@[simp]
theorem isBridgeless_bot : IsBridgeless (⊥ : SimpleGraph V) := by
  simp [isBridgeless_iff]

/-- Every simple graph on a subsingleton vertex type is bridgeless. -/
theorem isBridgeless_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsBridgeless G := by
  intro e _ hb
  exact not_nontrivial V hb.nontrivial

private lemma iso_reachable_deleteEdges_pair {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {u v : V₁}
    (hr : (G₁.deleteEdges {s(u, v)}).Reachable u v) :
    (G₂.deleteEdges {s(φ u, φ v)}).Reachable (φ u) (φ v) := by
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hr
  refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.map φ.toHom, ?_⟩
  rw [Walk.edges_map]
  intro hmem
  obtain ⟨f, hf, heq⟩ := List.mem_map.mp hmem
  have hfeq : f = s(u, v) := Sym2.map.injective φ.injective heq
  exact hp (hfeq ▸ hf)

/-- Graph isomorphisms preserve and reflect `IsBridgeless`. -/
theorem Iso.isBridgeless_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBridgeless G ↔ IsBridgeless H := by
  rw [isBridgeless_iff_forall_adj_not_isBridge, isBridgeless_iff_forall_adj_not_isBridge]
  refine ⟨fun hG x y hxy hb ↦ ?_, fun hH u v huv hb ↦ ?_⟩
  · have huv : G.Adj (e.symm x) (e.symm y) := by
      simpa using (e.symm.map_adj_iff (v := x) (w := y)).mpr hxy
    have hnb : ¬ G.IsBridge s(e.symm x, e.symm y) := hG huv
    rw [isBridge_iff, not_not] at hnb
    have hrH := iso_reachable_deleteEdges_pair e hnb
    rw [e.apply_symm_apply, e.apply_symm_apply] at hrH
    exact isBridge_iff.mp hb hrH
  · have hxy : H.Adj (e u) (e v) := e.map_adj_iff.mpr huv
    have hnb : ¬ H.IsBridge s(e u, e v) := hH hxy
    rw [isBridge_iff, not_not] at hnb
    have hrG := iso_reachable_deleteEdges_pair e.symm hnb
    rw [e.symm_apply_apply, e.symm_apply_apply] at hrG
    exact isBridge_iff.mp hb hrG

/-- In a connected graph `G`, `IsBridgeless G` holds if and only if no unordered pair `e : Sym2 V`
(whether in `G.edgeSet` or not) is a bridge of `G`. -/
theorem Connected.isBridgeless_iff_forall_not_isBridge {G : SimpleGraph V} (hG : G.Connected) :
    IsBridgeless G ↔ ∀ e : Sym2 V, ¬ G.IsBridge e := by
  refine ⟨fun hB e ↦ ?_, fun h e _ ↦ h e⟩
  by_cases he : e ∈ G.edgeSet
  · exact hB e he
  · induction e using Sym2.ind with
    | _ u v =>
      rw [isBridge_iff, not_not]
      have hdel : G.deleteEdges {s(u, v)} = G :=
        deleteEdges_eq_self.mpr (Set.disjoint_singleton_right.mpr he)
      rw [hdel]
      exact hG u v

/-- A connected simple graph is bridgeless if and only if it is `2`-edge-connected. -/
theorem Connected.isBridgeless_iff_isEdgeConnected_two {G : SimpleGraph V} (hG : G.Connected) :
    IsBridgeless G ↔ G.IsEdgeConnected 2 := by
  rw [Connected.isBridgeless_iff_forall_not_isBridge hG,
    isEdgeConnected_two_iff_forall_not_isBridge]

/-- A bridgeless graph has no pendant vertices. -/
theorem IsBridgeless.not_isPendantVertex {G : SimpleGraph V} (hB : IsBridgeless G) (v : V) :
    ¬ IsPendantVertex G v := by
  intro hp
  obtain ⟨w, hvw, huniq⟩ := hp.existsUnique_adj
  apply hB s(v, w) hvw
  rw [isBridge_iff_forall_walk_mem_edges]
  intro p
  cases p with
  | nil => exact (G.ne_of_adj hvw rfl).elim
  | @cons _ u _ hadj _ =>
    obtain rfl : u = w := huniq u hadj
    simp

/-- On any bridgeless graph, `pendantSet G` is empty. -/
theorem IsBridgeless.pendantSet_eq_empty {G : SimpleGraph V} (hB : IsBridgeless G) :
    pendantSet G = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr hB.not_isPendantVertex

/-- Every nontrivial finite connected bridgeless graph has minimum degree at least `2`. -/
theorem IsBridgeless.two_le_minDegree [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hB : IsBridgeless G) : 2 ≤ G.minDegree := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  have hpos : 0 < G.degree v := hG.preconnected.degree_pos_of_nontrivial v
  have hne1 : G.degree v ≠ 1 := fun h1 ↦
    hB.not_isPendantVertex v (isPendantVertex_iff_degree_eq_one.mpr h1)
  omega

end Bridgeless

/-! ### 2. Metric Balls and Step-Neighborhood Unions -/

section MetricBallProperties

variable {V : Type*}

/-- The union $\bigcup_{i \le l} N_G^i(\{v\})$ of step neighborhoods around a singleton `{v}`
coincides with the closed metric ball `G.metricBall v l`. -/
@[simp]
theorem biUnion_le_stepNeighborSet_singleton (G : SimpleGraph V) (v : V) (l : ℕ) :
    (⋃ i ≤ l, G.stepNeighborSet i {v}) = G.metricBall v l := by
  ext x
  simp only [Set.mem_iUnion, mem_stepNeighborSet, edistToSet_singleton, mem_metricBall_iff,
    edist_comm (u := x) (v := v)]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ hx.trans_le (Nat.cast_le.mpr hi), fun hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hx)
  exact ⟨i, Nat.cast_le.mp (hi.trans_le hx), hi.symm⟩

private lemma support_subset_metricBall_of_walk {G : SimpleGraph V} {v x : V} {l : ℕ}
    (p : G.Walk v x) (hp : p.length ≤ l) :
    ∀ u ∈ p.support, u ∈ G.metricBall v l := by
  classical
  intro u hu
  rw [mem_metricBall_iff]
  have hlen : (p.takeUntil u hu).length ≤ p.length := by
    have hspec := congrArg Walk.length (p.take_spec hu)
    rw [Walk.length_append] at hspec
    omega
  exact (p.takeUntil u hu).edist_le.trans (Nat.cast_le.mpr (hlen.trans hp))

/-- For every simple graph `G`, vertex `v`, and radius `l : ℕ`, the induced subgraph
`G.induce (G.metricBall v l)` is connected. -/
theorem connected_induce_metricBall (G : SimpleGraph V) (v : V) (l : ℕ) :
    (G.induce (G.metricBall v l)).Connected := by
  let v₀ : G.metricBall v l := ⟨v, G.self_mem_metricBall v l⟩
  have hreach : ∀ x : G.metricBall v l, (G.induce (G.metricBall v l)).Reachable v₀ x := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hx
    exact (p.induce (G.metricBall v l) (support_subset_metricBall_of_walk p hp)).reachable
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨v₀⟩⟩

/-- Every vertex `x` in `G.metricBall v l` has the same extended distance from `v` inside
`G.induce (G.metricBall v l)` as in `G`. -/
theorem edist_induce_metricBall_center (G : SimpleGraph V) (v : V) (l : ℕ)
    (x : G.metricBall v l) :
    (G.induce (G.metricBall v l)).edist ⟨v, G.self_mem_metricBall v l⟩ x = G.edist v x.1 := by
  refine le_antisymm ?_
    ((Embedding.induce (G.metricBall v l)).toHom.edist_le ⟨v, G.self_mem_metricBall v l⟩ x)
  have hx : G.edist v x.1 ≤ (l : ℕ∞) := x.2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hx)
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk.symm
  have hkl : k ≤ l := Nat.cast_le.mp (hk.trans_le hx)
  have hsub : ∀ u ∈ p.support, u ∈ G.metricBall v l :=
    support_subset_metricBall_of_walk p (hp.trans_le hkl)
  let p' := p.induce (G.metricBall v l) hsub
  have hp'_len : p'.length = k := by
    have hmap : (p'.map (Embedding.induce (G.metricBall v l)).toHom).length = p.length :=
      congrArg Walk.length (Walk.map_induce p hsub)
    rw [Walk.length_map] at hmap
    exact hmap.trans hp
  calc (G.induce (G.metricBall v l)).edist ⟨v, G.self_mem_metricBall v l⟩ x
      ≤ (p'.length : ℕ∞) := p'.edist_le
    _ = (k : ℕ∞) := by rw [hp'_len]
    _ = G.edist v x.1 := hk

/-- The eccentricity of `v` in `G.induce (G.metricBall v l)` is at most `l`. -/
theorem eccent_induce_metricBall_center_le (G : SimpleGraph V) (v : V) (l : ℕ) :
    (G.induce (G.metricBall v l)).eccent ⟨v, G.self_mem_metricBall v l⟩ ≤ (l : ℕ∞) := by
  rw [eccent_le_iff]
  intro x
  rw [edist_induce_metricBall_center]
  exact x.2

/-- The radius of `G.induce (G.metricBall v l)` is at most `l`. -/
theorem radius_induce_metricBall_le (G : SimpleGraph V) (v : V) (l : ℕ) :
    (G.induce (G.metricBall v l)).radius ≤ (l : ℕ∞) :=
  (G.induce (G.metricBall v l)).radius_le_eccent.trans (eccent_induce_metricBall_center_le G v l)

end MetricBallProperties

/-! ### 3. Metric Balls in Bridgeless Chordal Graphs -/

section BridgelessChordalBalls

variable {V : Type*}

/-- Along a shortest walk `p : G.Walk v x` (`p.length = G.dist v x`), no traversed edge joins two
vertices whose distances from `v` both equal `p.length`. -/
private lemma notMem_edges_of_length_eq_dist_of_dist_eq {G : SimpleGraph V} {v x a b : V}
    {p : G.Walk v x} (hp : p.length = G.dist v x) (ha : G.dist v a = p.length)
    (hb : G.dist v b = p.length) : s(a, b) ∉ p.edges := by
  intro hmem
  obtain ⟨i, hi, heq⟩ := (p.mk_mem_edges_iff_exists).mp hmem
  have hget_le : ∀ k ≤ p.length, G.dist v (p.getVert k) ≤ k := fun k hk ↦
    (G.dist_le (p.take k)).trans_eq (by simp [hk])
  rcases Sym2.eq_iff.mp heq with ⟨ha_eq, _⟩ | ⟨hb_eq, _⟩
  · have hle := hget_le i (Nat.le_of_lt hi)
    rw [ha_eq, ha] at hle
    omega
  · have hle := hget_le i (Nat.le_of_lt hi)
    rw [hb_eq, hb] at hle
    omega

/-- In `G' := G.induce (G.metricBall v m)`, if `s(x, y)` is a bridge of `G'`, then `x.1` and `y.1`
cannot have equal distance from `v` in `G`. -/
private lemma dist_ne_of_isBridge_induce_metricBall {G : SimpleGraph V} {v : V} {m : ℕ}
    {x y : G.metricBall v m} (hbr : (G.induce (G.metricBall v m)).IsBridge s(x, y)) :
    G.dist v x.1 ≠ G.dist v y.1 := by
  intro hdeq
  have hrx : G.Reachable v x.1 :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top m) x.2)
  have hry : G.Reachable v y.1 :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top m) y.2)
  obtain ⟨px, _, hpx⟩ := hrx.exists_path_of_dist
  obtain ⟨py, _, hpy⟩ := hry.exists_path_of_dist
  have hx_le : G.dist v x.1 ≤ m := by
    have h := ENat.toNat_le_toNat x.2 (ENat.natCast_ne_top m)
    simpa [SimpleGraph.dist] using h
  have hy_le : G.dist v y.1 ≤ m := hdeq ▸ hx_le
  have hnot_px : s(x.1, y.1) ∉ px.edges :=
    notMem_edges_of_length_eq_dist_of_dist_eq hpx hpx.symm (hdeq.symm.trans hpx.symm)
  have hnot_py : s(x.1, y.1) ∉ py.edges :=
    notMem_edges_of_length_eq_dist_of_dist_eq hpy (hdeq.trans hpy.symm) hpy.symm
  let w : G.Walk x.1 y.1 := px.reverse.append py
  have hw_sub : ∀ u ∈ w.support, u ∈ G.metricBall v m := by
    intro u hu
    rcases (Walk.mem_support_append_iff px.reverse py).mp hu with hux | huy
    · rw [Walk.support_reverse, List.mem_reverse] at hux
      exact support_subset_metricBall_of_walk px (hpx.trans_le hx_le) u hux
    · exact support_subset_metricBall_of_walk py (hpy.trans_le hy_le) u huy
  let w' : (G.induce (G.metricBall v m)).Walk x y := w.induce (G.metricBall v m) hw_sub
  have hw'_notMem : s(x, y) ∉ w'.edges := by
    intro hmem
    have hmap : s(x.1, y.1) ∈ (w'.map (Embedding.induce (G.metricBall v m)).toHom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem (f := Sym2.map Subtype.val) hmem
    rw [Walk.map_induce w hw_sub] at hmap
    change s(x.1, y.1) ∈ (px.reverse.append py).edges at hmap
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hmap
    exact hmap.elim hnot_px hnot_py
  exact isBridge_iff.mp hbr (reachable_deleteEdges_iff_exists_walk.mpr ⟨w', hw'_notMem⟩)

/-- Closing a shortest path in `G.deleteEdges {s(x, y)}` between adjacent vertices `x` and `y` with
the deleted edge `s(x, y)` produces a chordless simple cycle in `G`. -/
private lemma isChordless_cons_of_shortest_deleteEdges {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) {p : (G.deleteEdges {s(x, y)}).Walk x y}
    (hp_len : p.length = (G.deleteEdges {s(x, y)}).dist x y) :
    (Walk.cons hxy.symm (p.mapLe (deleteEdges_le {s(x, y)}))).IsCycle ∧
      (Walk.cons hxy.symm (p.mapLe (deleteEdges_le {s(x, y)}))).IsChordless := by
  let p₀ : G.Walk x y := p.mapLe (deleteEdges_le {s(x, y)})
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
  have hp₀_path : p₀.IsPath := hp_path.mapLe _
  have hnot_xy_p : s(x, y) ∉ p.edges := by
    intro hmem
    have hadjH := p.adj_of_mem_edges hmem
    simp [deleteEdges_adj] at hadjH
  have hnot_yx_p₀ : s(y, x) ∉ p₀.edges := by
    rw [Sym2.eq_swap]
    intro hmem
    have hm : s(x, y) ∈ p.edges := by
      simpa [p₀, Walk.edges_map, Sym2.map_id'] using hmem
    exact hnot_xy_p hm
  have hcyc : (Walk.cons hxy.symm p₀).IsCycle :=
    (Walk.cons_isCycle_iff p₀ hxy.symm).mpr ⟨hp₀_path, hnot_yx_p₀⟩
  refine ⟨hcyc, Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hab ↦ ?_⟩
  change s(a, b) ∈ (Walk.cons hxy.symm p₀).edges
  have ha₀ : a ∈ p₀.support := by
    change a ∈ (Walk.cons hxy.symm p₀).support at ha
    rw [Walk.support_cons, List.mem_cons] at ha
    exact ha.elim (fun h ↦ h ▸ p₀.end_mem_support) id
  have hb₀ : b ∈ p₀.support := by
    change b ∈ (Walk.cons hxy.symm p₀).support at hb
    rw [Walk.support_cons, List.mem_cons] at hb
    exact hb.elim (fun h ↦ h ▸ p₀.end_mem_support) id
  by_cases heq_xy : s(a, b) = s(x, y)
  · rw [heq_xy, Sym2.eq_swap]
    exact List.mem_cons_self
  · have habH : (G.deleteEdges {s(x, y)}).Adj a b := deleteEdges_adj.mpr ⟨hab, heq_xy⟩
    have ha_p : a ∈ p.support := by simpa [p₀] using ha₀
    have hb_p : b ∈ p.support := by simpa [p₀] using hb₀
    by_contra hnot_edge
    have hnot_p₀ : s(a, b) ∉ p₀.edges := fun hm ↦ hnot_edge (List.mem_cons_of_mem _ hm)
    have hnot_p : s(a, b) ∉ p.edges := by
      intro hm
      apply hnot_p₀
      simpa [p₀, Walk.edges_map, Sym2.map_id'] using hm
    obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_p
    obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb_p
    have hshort : ∀ {u' v' : V} {iu iv : ℕ},
        p.getVert iu = u' → p.getVert iv = v' → iu ≤ p.length → iv ≤ p.length →
        (G.deleteEdges {s(x, y)}).Adj u' v' → s(u', v') ∉ p.edges → iu ≤ iv → False := by
      intro u' v' iu iv hiu hiv hiu_le hiv_le hadj_uv hnot_uv hle_idx
      have hne_idx : iu ≠ iv := by
        rintro rfl
        exact (G.deleteEdges {s(x, y)}).ne_of_adj hadj_uv (hiu.symm.trans hiv)
      have hne_succ : iv ≠ iu + 1 := by
        rintro rfl
        apply hnot_uv
        rw [← hiu, ← hiv]
        exact (p.mk_mem_edges_iff_exists).mpr ⟨iu, by omega, rfl⟩
      have hgap : iu + 2 ≤ iv := by omega
      let q₁ : (G.deleteEdges {s(x, y)}).Walk x u' := (p.take iu).copy rfl hiu
      let q₂ : (G.deleteEdges {s(x, y)}).Walk v' y := (p.drop iv).copy hiv rfl
      let q : (G.deleteEdges {s(x, y)}).Walk x y := (q₁.concat hadj_uv).append q₂
      have hq₁_len : q₁.length = iu := by simp [q₁, hiu_le]
      have hq₂_len : q₂.length = p.length - iv := by simp [q₂]
      have hq_len : q.length = iu + 1 + (p.length - iv) := by
        simp [q, hq₁_len, hq₂_len]
      have hdist_le : p.length ≤ q.length := hp_len.trans_le ((G.deleteEdges {s(x, y)}).dist_le q)
      omega
    rcases le_total ia ib with hle | hle
    · exact hshort hia_eq hib_eq hia_le hib_le habH hnot_p hle
    · have hnot_p_swap : s(b, a) ∉ p.edges := by
        rw [Sym2.eq_swap (a := b) (b := a)]
        exact hnot_p
      exact hshort hib_eq hia_eq hib_le hia_le habH.symm hnot_p_swap hle

/-- If `w : G.Walk a b` has length `< 3` and visits a vertex `z` distinct from `a` and `b`, then
`a` is adjacent to `z`. -/
private lemma adj_of_mem_support_of_length_lt_three {G : SimpleGraph V} {a b z : V}
    (w : G.Walk a b) (hlen : w.length < 3) (hz : z ∈ w.support) (hza : z ≠ a) (hzb : z ≠ b) :
    G.Adj a z := by
  cases w with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact (hza hz).elim
  | @cons _ u₁ _ hu₁ q₁ =>
    cases q₁ with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz.elim (fun h ↦ (hza h).elim) (fun h ↦ (hzb h).elim)
    | @cons _ u₂ _ _ q₂ =>
      cases q₂ with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact (hza rfl).elim
        · exact hu₁
        · exact (hzb rfl).elim
      | cons _ _ =>
        simp only [Walk.length_cons] at hlen
        omega

/-- Single-layer peeling step: if `G` is connected, bridgeless, and chordal, and every vertex of
`G` lies in `G.metricBall v (m + 1)`, then `G.induce (G.metricBall v m)` is bridgeless. -/
private lemma isBridgeless_induce_metricBall_of_eccent_le_succ {G : SimpleGraph V}
    (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) {m : ℕ}
    (hecc : G.eccent v ≤ ((m + 1 : ℕ) : ℕ∞)) :
    IsBridgeless (G.induce (G.metricBall v m)) := by
  rw [isBridgeless_iff_forall_adj_not_isBridge]
  intro x₀ y₀ hxy₀ hbr₀
  have hd_ne : G.dist v x₀.1 ≠ G.dist v y₀.1 :=
    dist_ne_of_isBridge_induce_metricBall hbr₀
  -- Orient endpoints as `(x, y)` so `G.dist v x.1 < G.dist v y.1`
  have horient : ∃ x y : G.metricBall v m,
      (G.induce (G.metricBall v m)).Adj x y ∧
      (G.induce (G.metricBall v m)).IsBridge s(x, y) ∧
      G.dist v x.1 < G.dist v y.1 := by
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · exact ⟨x₀, y₀, hxy₀, hbr₀, hlt⟩
    · refine ⟨y₀, x₀, hxy₀.symm, ?_, hgt⟩
      rwa [Sym2.eq_swap]
  obtain ⟨x, y, hxy', hbr, hlt⟩ := horient
  have hxy : G.Adj x.1 y.1 := hxy'
  have hy_le : G.dist v y.1 ≤ m := by
    have h := ENat.toNat_le_toNat y.2 (ENat.natCast_ne_top m)
    simpa [SimpleGraph.dist] using h
  have hx_lt_m : G.dist v x.1 < m := lt_of_lt_of_le hlt hy_le
  have hnbG : ¬ G.IsBridge s(x.1, y.1) := hB s(x.1, y.1) hxy
  have hreachH : (G.deleteEdges {s(x.1, y.1)}).Reachable x.1 y.1 := by
    rwa [isBridge_iff, not_not] at hnbG
  obtain ⟨P, _, hP_len⟩ := hreachH.exists_path_of_dist
  obtain ⟨hC_cyc, hC_cl⟩ := isChordless_cons_of_shortest_deleteEdges hxy hP_len
  let P₀ : G.Walk x.1 y.1 := P.mapLe (deleteEdges_le {s(x.1, y.1)})
  -- `P₀` must leave `G.metricBall v m`, otherwise `P` lifts to `G'.deleteEdges {s(x, y)}`
  have hex_out : ∃ z ∈ P₀.support, z ∉ G.metricBall v m := by
    by_contra! hall_in
    let P' : (G.induce (G.metricBall v m)).Walk x y := P₀.induce (G.metricBall v m) hall_in
    have hnot_edge : s(x, y) ∉ P'.edges := by
      intro hmem
      have hmap : s(x.1, y.1) ∈ (P'.map (Embedding.induce (G.metricBall v m)).toHom).edges := by
        rw [Walk.edges_map]
        exact List.mem_map_of_mem (f := Sym2.map Subtype.val) hmem
      rw [Walk.map_induce P₀ hall_in] at hmap
      have hmP : s(x.1, y.1) ∈ P.edges := by
        simpa [P₀, Walk.edges_map, Sym2.map_id'] using hmap
      have hadj_del := P.adj_of_mem_edges hmP
      simp [deleteEdges_adj] at hadj_del
    exact isBridge_iff.mp hbr (reachable_deleteEdges_iff_exists_walk.mpr ⟨P', hnot_edge⟩)
  obtain ⟨z, hz_mem, hz_out⟩ := hex_out
  have hz_edist_le : G.edist v z ≤ ((m + 1 : ℕ) : ℕ∞) := edist_le_eccent.trans hecc
  have hz_edist_gt : (m : ℕ∞) < G.edist v z := lt_of_not_ge hz_out
  have hz_dist_eq : G.dist v z = m + 1 := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (m + 1)) hz_edist_le)
    have h1 : k ≤ m + 1 := Nat.cast_le.mp (hk.trans_le hz_edist_le)
    have h2 : m < k := Nat.cast_lt.mp (hz_edist_gt.trans_eq hk.symm)
    have hk_eq : k = m + 1 := by omega
    rw [SimpleGraph.dist, ← hk, hk_eq, ENat.toNat_natCast]
  have hzx : z ≠ x.1 := fun h ↦ hz_out (h ▸ x.2)
  have hzy : z ≠ y.1 := fun h ↦ hz_out (h ▸ y.2)
  have hnot_adj_xz : ¬ G.Adj x.1 z := by
    intro hadj_xz
    have htri : G.dist v z ≤ G.dist v x.1 + G.dist x.1 z := hG.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj_xz, hz_dist_eq] at htri
    omega
  have hP₀_len3 : 3 ≤ P₀.length := by
    by_contra hlt3
    exact hnot_adj_xz
      (adj_of_mem_support_of_length_lt_three P₀ (Nat.lt_of_not_ge hlt3) hz_mem hzx hzy)
  have hlen4 : 4 ≤ (Walk.cons hxy.symm P₀).length := by
    rw [Walk.length_cons]
    omega
  exact hC hC_cyc hlen4 hC_cl

/-- In any finite connected bridgeless chordal graph `G`, the induced subgraph
`G.induce (G.metricBall v l)` is bridgeless for every vertex `v` and radius `l : ℕ`. -/
theorem IsChordal.isBridgeless_induce_metricBall [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) (l : ℕ) :
    IsBridgeless (G.induce (G.metricBall v l)) := by
  have hecc_ne_top : G.eccent v ≠ ⊤ := by
    obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
    exact hu ▸ edist_ne_top_iff_reachable.mpr (hG v u)
  set r := (G.eccent v).toNat
  have hecc_eq : G.eccent v = (r : ℕ∞) := (ENat.natCast_toNat hecc_ne_top).symm
  by_cases hlr : r ≤ l
  · have huniv : G.metricBall v l = Set.univ := by
      ext x
      simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
      exact edist_le_eccent.trans (hecc_eq.trans_le (Nat.cast_le.mpr hlr))
    rw [huniv]
    exact (Iso.isBridgeless_iff G.induceUnivIso).mpr hB
  · push Not at hlr
    suffices hdesc : ∀ k : ℕ, k ≤ r → IsBridgeless (G.induce (G.metricBall v (r - k))) by
      have hsub : r - (r - l) = l := by omega
      exact hsub ▸ hdesc (r - l) (by omega)
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      have huniv : G.metricBall v r = Set.univ := by
        ext x
        simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
        exact edist_le_eccent.trans_eq hecc_eq
      rw [huniv]
      exact (Iso.isBridgeless_iff G.induceUnivIso).mpr hB
    | succ k ih =>
      have hk_lt : k < r := by omega
      let m := r - (k + 1)
      have hrk : r - k = m + 1 := by omega
      let B₁ := G.metricBall v (m + 1)
      let B₀ := G.metricBall v m
      have hB₁_bridgeless : IsBridgeless (G.induce B₁) := by
        have hih := ih (Nat.le_of_lt hk_lt)
        rwa [hrk] at hih
      have hB₁_conn : (G.induce B₁).Connected := connected_induce_metricBall G v (m + 1)
      have hB₁_chordal : (G.induce B₁).IsChordal := hC.induce B₁
      let v₁ : B₁ := ⟨v, G.self_mem_metricBall v (m + 1)⟩
      have hecc₁ : (G.induce B₁).eccent v₁ ≤ ((m + 1 : ℕ) : ℕ∞) :=
        eccent_induce_metricBall_center_le G v (m + 1)
      have hstep : IsBridgeless ((G.induce B₁).induce ((G.induce B₁).metricBall v₁ m)) :=
        isBridgeless_induce_metricBall_of_eccent_le_succ
          hB₁_conn hB₁_bridgeless hB₁_chordal v₁ hecc₁
      have hmem_iff : ∀ x : B₁, x ∈ (G.induce B₁).metricBall v₁ m ↔ x.1 ∈ B₀ := by
        intro x
        rw [mem_metricBall_iff, edist_induce_metricBall_center, mem_metricBall_iff]
      let iso : (G.induce B₁).induce ((G.induce B₁).metricBall v₁ m) ≃g G.induce B₀ :=
        { toFun := fun x ↦ ⟨x.1.1, (hmem_iff x.1).mp x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, G.metricBall_mono (Nat.le_succ m) y.2⟩,
            (hmem_iff ⟨y.1, G.metricBall_mono (Nat.le_succ m) y.2⟩).mpr y.2⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun y ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      exact (Iso.isBridgeless_iff iso).mp hstep

/-- Step-neighborhood form of `IsChordal.isBridgeless_induce_metricBall`: in any finite
connected bridgeless chordal graph `G`, `G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})` is bridgeless
for all `l : ℕ`. -/
theorem IsChordal.isBridgeless_induce_biUnion_stepNeighborSet [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) (l : ℕ) :
    IsBridgeless (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})) := by
  rw [biUnion_le_stepNeighborSet_singleton]
  exact IsChordal.isBridgeless_induce_metricBall hG hB hC v l

/-- Combined metric-ball closure for finite connected bridgeless chordal graphs: for every vertex
`v` and radius `l : ℕ`, `G.induce (G.metricBall v l)` is connected, bridgeless, and chordal. -/
theorem IsChordal.induce_metricBall_bridgeless [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) (l : ℕ) :
    (G.induce (G.metricBall v l)).Connected ∧
      IsBridgeless (G.induce (G.metricBall v l)) ∧
      (G.induce (G.metricBall v l)).IsChordal :=
  ⟨connected_induce_metricBall G v l,
    IsChordal.isBridgeless_induce_metricBall hG hB hC v l,
    hC.induce (G.metricBall v l)⟩

/-- For any finite connected bridgeless chordal graph `G`, vertex `v`, and `l : ℕ`, the induced
subgraph on $\bigcup_{i \le l} N_G^i(\{v\})$ is connected, bridgeless, and chordal. -/
theorem IsChordal.induce_biUnion_stepNeighborSet_bridgeless [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) (l : ℕ) :
    (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})).Connected ∧
      IsBridgeless (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})) ∧
      (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})).IsChordal := by
  rw [biUnion_le_stepNeighborSet_singleton]
  exact IsChordal.induce_metricBall_bridgeless hG hB hC v l

/-- Eccentricity-bounded specialization of
`IsChordal.induce_biUnion_stepNeighborSet_bridgeless`: for every
`l ≤ (G.eccent v).toNat`, `G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})` is connected, bridgeless,
and chordal. -/
theorem IsChordal.induce_biUnion_stepNeighborSet_bridgeless_of_le_eccent [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) (v : V) :
    ∀ l ≤ (G.eccent v).toNat,
      (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})).Connected ∧
        IsBridgeless (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})) ∧
        (G.induce (⋃ i ≤ l, G.stepNeighborSet i {v})).IsChordal :=
  fun l _ ↦ IsChordal.induce_biUnion_stepNeighborSet_bridgeless hG hB hC v l

end BridgelessChordalBalls

/-! ### 4. Sharp $3 \cdot \mathrm{rad}(G)$ Rainbow Connection Bound for Bridgeless Chordal Graphs -/

section ChordalRainbowBound

/-- If every vertex of `G` lies at extended distance at most `m + 1` from `v`, then
`G.metricBall v m` is a dominating set of `G`. -/
private lemma isDominatingSet_metricBall_of_eccent_le_succ {V : Type*} {G : SimpleGraph V}
    {v : V} {m : ℕ} (hecc : G.eccent v ≤ ((m + 1 : ℕ) : ℕ∞)) :
    G.IsDominatingSet (G.metricBall v m) := by
  rw [isDominatingSet_iff]
  intro u hu
  have hu_le : G.edist v u ≤ ((m + 1 : ℕ) : ℕ∞) := edist_le_eccent.trans hecc
  have hu_gt : (m : ℕ∞) < G.edist v u := lt_of_not_ge hu
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (m + 1)) hu_le)
  have h1 : k ≤ m + 1 := Nat.cast_le.mp (hk.trans_le hu_le)
  have h2 : m < k := Nat.cast_lt.mp (hu_gt.trans_eq hk.symm)
  have hk_eq : k = m + 1 := by omega
  have huv : G.edist u v = ((m + 1 : ℕ) : ℕ∞) := by
    rw [edist_comm, ← hk, hk_eq]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe huv
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj q =>
    have hq : q.length = m := by simpa [Walk.length_cons] using hp
    have hw_ball : w ∈ G.metricBall v m := by
      rw [mem_metricBall_iff, edist_comm]
      exact q.edist_le.trans_eq (by rw [hq])
    exact ⟨w, hw_ball, hadj⟩

/-- Strong-induction engine for the natural-number rainbow connection bound
`G.rainbowConnectionNumber.toNat ≤ 3 * G.radius.toNat` across all universe-polymorphic finite
connected bridgeless chordal graphs. -/
private lemma toNat_rainbowConnectionNumber_le_three_mul_radius_aux (r : ℕ) :
    ∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      G.Connected → IsBridgeless G → G.IsChordal → G.radius.toNat ≤ r →
      G.rainbowConnectionNumber.toNat ≤ 3 * G.radius.toNat := by
  induction r with
  | zero =>
    intro V _ G hG _ _ hr0
    have : Nonempty V := hG.nonempty
    have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
    have hrad0 : G.radius = 0 := by
      rw [← ENat.natCast_toNat hrad_ne_top]
      exact_mod_cast Nat.eq_zero_of_le_zero hr0
    have : Subsingleton V := (G.radius_eq_zero_iff.mp hrad0).2
    rw [G.rainbowConnectionNumber_eq_zero_of_subsingleton]
    simp
  | succ m ih =>
    intro V _ G hG hB hC hrm
    by_cases hle : G.radius.toNat ≤ m
    · exact ih hG hB hC hle
    · have hrad_eq_nat : G.radius.toNat = m + 1 := by omega
      have : Nonempty V := hG.nonempty
      have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
      have hrad_eq : G.radius = ((m + 1 : ℕ) : ℕ∞) := by
        rw [← ENat.natCast_toNat hrad_ne_top, hrad_eq_nat]
      obtain ⟨v, hv_ecc⟩ := G.exists_eccent_eq_radius
      have hecc_le : G.eccent v ≤ ((m + 1 : ℕ) : ℕ∞) := (hv_ecc.trans hrad_eq).le
      let S := G.metricBall v m
      obtain ⟨hS_conn, hS_bridgeless, hS_chordal⟩ :=
        IsChordal.induce_metricBall_bridgeless hG hB hC v m
      have hS_rad_le : (G.induce S).radius.toNat ≤ m :=
        ENat.toNat_le_of_le_natCast (radius_induce_metricBall_le G v m)
      have hrc_S : (G.induce S).rainbowConnectionNumber.toNat ≤ 3 * (G.induce S).radius.toNat :=
        ih hS_conn hS_bridgeless hS_chordal hS_rad_le
      have hS_dom : G.IsDominatingSet S := isDominatingSet_metricBall_of_eccent_le_succ hecc_le
      have hS_2w : IsConnectedTwoWayDominatingSet G S :=
        ⟨hS_conn, hS_dom, hB.pendantSet_eq_empty.trans_subset (Set.empty_subset S)⟩
      have hstep := hS_2w.toNat_rainbowConnectionNumber_le
      rw [hrad_eq_nat]
      omega

/-- Natural-number upper bound on the rainbow connection number of a finite connected bridgeless
chordal graph: `G.rainbowConnectionNumber.toNat ≤ 3 * G.radius.toNat`. -/
theorem IsChordal.toNat_rainbowConnectionNumber_le_three_mul_radius {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) :
    G.rainbowConnectionNumber.toNat ≤ 3 * G.radius.toNat :=
  toNat_rainbowConnectionNumber_le_three_mul_radius_aux G.radius.toNat hG hB hC le_rfl

/-- Every finite connected bridgeless chordal graph `G` satisfies
`G.rainbowConnectionNumber ≤ 3 * G.radius`. -/
theorem IsChordal.rainbowConnectionNumber_le_three_mul_radius {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hB : IsBridgeless G) (hC : G.IsChordal) :
    G.rainbowConnectionNumber ≤ 3 * G.radius := by
  have : Nonempty V := hG.nonempty
  have hrc_ne_top : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
  rw [← ENat.natCast_toNat hrc_ne_top, ← ENat.natCast_toNat hrad_ne_top]
  exact_mod_cast IsChordal.toNat_rainbowConnectionNumber_le_three_mul_radius hG hB hC

/-! ### Tightness Witness ($K_{2, 5} + e$ on `Fin 2 ⊕ Fin 5`) -/

/-- Private $7$-vertex threshold graph obtained by adding the apex edge between the `2`-vertex part
of $K_{2, 5}$: weights `2` on `Fin 2` and `0` on `Fin 5` with threshold `1`. -/
private abbrev chordalTightWitness : SimpleGraph (Fin 2 ⊕ Fin 5) :=
  weightedThresholdGraph (Sum.elim (fun _ ↦ (2 : ℕ)) (fun _ ↦ (0 : ℕ))) 1

private lemma chordalTightWitness_adj_inl_inl {i j : Fin 2} (hne : i ≠ j) :
    chordalTightWitness.Adj (.inl i) (.inl j) := by
  rw [weightedThresholdGraph_adj]
  exact ⟨Sum.inl_injective.ne hne, by simp⟩

private lemma chordalTightWitness_adj_inl_inr (i : Fin 2) (j : Fin 5) :
    chordalTightWitness.Adj (.inl i) (.inr j) := by
  rw [weightedThresholdGraph_adj]
  exact ⟨Sum.inl_ne_inr, by simp⟩

private lemma chordalTightWitness_not_adj_inr_inr (j₁ j₂ : Fin 5) :
    ¬ chordalTightWitness.Adj (.inr j₁) (.inr j₂) := by
  rw [weightedThresholdGraph_adj, not_and]
  intro _
  simp

private lemma chordalTightWitness_universal_inl (i : Fin 2) :
    ∀ u : Fin 2 ⊕ Fin 5, Sum.inl i ≠ u → chordalTightWitness.Adj (.inl i) u := by
  rintro (i' | j) hne
  · exact chordalTightWitness_adj_inl_inl (fun h ↦ hne (congrArg Sum.inl h))
  · exact chordalTightWitness_adj_inl_inr i j

private lemma chordalTightWitness_connected : chordalTightWitness.Connected :=
  Connected.of_isUniversal (v := Sum.inl 0) (chordalTightWitness_universal_inl 0)

private lemma chordalTightWitness_radius_eq_one : chordalTightWitness.radius = 1 := by
  refine le_antisymm ?_
    (Order.one_le_iff_ne_zero.mpr chordalTightWitness.radius_ne_zero_of_nontrivial)
  refine chordalTightWitness.radius_le_eccent (u := Sum.inl 0) |>.trans ?_
  exact (eccent_le_one_iff (Sum.inl (0 : Fin 2))).mpr (chordalTightWitness_universal_inl 0)

private lemma chordalTightWitness_isBridgeless : IsBridgeless chordalTightWitness := by
  rw [isBridgeless_iff_forall_adj_not_isBridge]
  rintro (i₁ | j₁) (i₂ | j₂) hadj
  · -- Apex edge `s(.inl i₁, .inl i₂)` is bypassed via `.inr 0`
    rw [isBridge_iff, not_not, reachable_deleteEdges_iff_exists_walk]
    have h₁ : chordalTightWitness.Adj (.inl i₁) (.inr 0) := chordalTightWitness_adj_inl_inr i₁ 0
    have h₂ : chordalTightWitness.Adj (.inr 0) (.inl i₂) :=
      (chordalTightWitness_adj_inl_inr i₂ 0).symm
    refine ⟨Walk.cons h₁ h₂.toWalk, ?_⟩
    simp [Adj.toWalk]
  · -- Leg `s(.inl i₁, .inr j₂)` is bypassed via `.inl (1 - i₁)`
    rw [isBridge_iff, not_not, reachable_deleteEdges_iff_exists_walk]
    let i' : Fin 2 := 1 - i₁
    have hi : i₁ ≠ i' := by fin_cases i₁ <;> decide
    have h₁ : chordalTightWitness.Adj (.inl i₁) (.inl i') := chordalTightWitness_adj_inl_inl hi
    have h₂ : chordalTightWitness.Adj (.inl i') (.inr j₂) := chordalTightWitness_adj_inl_inr i' j₂
    refine ⟨Walk.cons h₁ h₂.toWalk, ?_⟩
    simp [Adj.toWalk, hi]
  · -- Leg `s(.inr j₁, .inl i₂)` is bypassed via `.inl (1 - i₂)`
    rw [isBridge_iff, not_not, reachable_deleteEdges_iff_exists_walk]
    let i' : Fin 2 := 1 - i₂
    have hi : i' ≠ i₂ := by fin_cases i₂ <;> decide
    have h₁ : chordalTightWitness.Adj (.inr j₁) (.inl i') :=
      (chordalTightWitness_adj_inl_inr i' j₁).symm
    have h₂ : chordalTightWitness.Adj (.inl i') (.inl i₂) := chordalTightWitness_adj_inl_inl hi
    refine ⟨Walk.cons h₁ h₂.toWalk, ?_⟩
    simp [Adj.toWalk, hi.symm]
  · exact (chordalTightWitness_not_adj_inr_inr j₁ j₂ hadj).elim

private lemma chordalTightWitness_not_isKRainbowConnected_two :
    ¬ chordalTightWitness.IsKRainbowConnected 2 := by
  rintro ⟨c, hc⟩
  let pair : Fin 5 → Fin 2 × Fin 2 := fun j ↦
    (c ⟨s(.inl 0, .inr j), chordalTightWitness_adj_inl_inr 0 j⟩,
     c ⟨s(.inl 1, .inr j), chordalTightWitness_adj_inl_inr 1 j⟩)
  have hcard : Fintype.card (Fin 2 × Fin 2) < Fintype.card (Fin 5) := by decide
  obtain ⟨j₁, j₂, hj, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
  obtain ⟨w, h₁, h₂, hne⟩ := hc.exists_common_adj_of_fin_two
    (Sum.inr_injective.ne hj) (chordalTightWitness_not_adj_inr_inr j₁ j₂)
  cases w with
  | inr j₃ => exact chordalTightWitness_not_adj_inr_inr j₁ j₃ h₁
  | inl r =>
    have he₁ : (⟨s(.inr j₁, .inl r), h₁⟩ : chordalTightWitness.edgeSet) =
        ⟨s(.inl r, .inr j₁), chordalTightWitness_adj_inl_inr r j₁⟩ := Subtype.ext Sym2.eq_swap
    have he₂ : (⟨s(.inl r, .inr j₂), h₂⟩ : chordalTightWitness.edgeSet) =
        ⟨s(.inl r, .inr j₂), chordalTightWitness_adj_inl_inr r j₂⟩ := rfl
    rw [he₁, he₂] at hne
    fin_cases r
    · exact hne (congrArg Prod.fst hpair)
    · exact hne (congrArg Prod.snd hpair)

/-- Tightness of the $3 \cdot \mathrm{rad}(G)$ upper bound: there exists a finite connected
bridgeless chordal graph `G` with `G.radius = 1` and
`G.rainbowConnectionNumber = 3 * G.radius` (equivalently
`G.rainbowConnectionNumber.toNat = 3 * G.radius.toNat`). -/
theorem exists_bridgeless_isChordal_rainbowConnectionNumber_eq_three_mul_radius :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsBridgeless G ∧ G.IsChordal ∧ G.radius = 1 ∧
        G.rainbowConnectionNumber = 3 * G.radius ∧
        G.rainbowConnectionNumber.toNat = 3 * G.radius.toNat := by
  have hconn : chordalTightWitness.Connected := chordalTightWitness_connected
  have hB : IsBridgeless chordalTightWitness := chordalTightWitness_isBridgeless
  have hC : chordalTightWitness.IsChordal :=
    (isThresholdGraph_weightedThresholdGraph_nat _ _).isChordal
  have hrad : chordalTightWitness.radius = 1 := chordalTightWitness_radius_eq_one
  have hle : chordalTightWitness.rainbowConnectionNumber ≤ 3 := by
    have h := IsChordal.rainbowConnectionNumber_le_three_mul_radius hconn hB hC
    rwa [hrad, mul_one] at h
  have hge : (3 : ℕ∞) ≤ chordalTightWitness.rainbowConnectionNumber :=
    add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected (k := 2)
      chordalTightWitness_not_isKRainbowConnected_two
  have hrc : chordalTightWitness.rainbowConnectionNumber = 3 := le_antisymm hle hge
  refine ⟨Fin 2 ⊕ Fin 5, inferInstance, chordalTightWitness, hconn, hB, hC, hrad, ?_, ?_⟩
  · rw [hrc, hrad, mul_one]
  · rw [hrc, hrad]
    rfl

end ChordalRainbowBound

end Papers.arxiv_1010_2296
