module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.Prelims
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Bridge Contraction, Metric Bounds, and Lower Bounds

This module formalizes bridge contraction and its metric and rainbow-coloring consequences from
Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`):

1. **Bridge subgraph and bridge-block quotient (`bridgeSubgraph`, `BridgeBlock`,
   `bridgeBlockProj`, `contractBridges`)**:
   - Defines `bridgeSubgraph G` as the spanning subgraph of bridge edges of `G`.
   - Defines `BridgeBlock G` as `(bridgeSubgraph G).ConnectedComponent`, `bridgeBlockProj G`, and
     `contractBridges G`.
   - Proves `not_adj_nonbridge_same_bridgeBlock`, `unique_edge_between_bridgeBlocks`, and
     `isBridgeless_contractBridges`.
2. **Metric bounds and bridge-count lower bound**:
   - Proves `edist_contractBridges_le`, `rad_contractBridges_le`, and `diam_contractBridges_le`.
   - Defines `bridgeCount G` and proves `(bridgeCount G : ℕ∞) ≤ G.rainbowConnectionNumber`.
3. **Rainbow-coloring extension (`extendBridgeColoring`)**:
   - Extends any rainbow-connected coloring of `contractBridges G` with one fresh color per bridge
     edge of `G`, proving `G.rainbowConnectionNumber ≤ (contractBridges G).rainbowConnectionNumber +
     bridgeCount G`.
4. **Concrete witnesses**:
   - Evaluates bridge count, contraction, and rainbow connection number on `pathGraph 4` and on a
     `6`-vertex two-triangle graph joined by a single bridge (`triangleBridgeGraph`).

## Main declarations

- `bridgeSubgraph`, `bridgeSubgraph_def`, `bridgeSubgraph_adj`, `bridgeSubgraph_le`
- `BridgeBlock`, `bridgeBlockProj`, `bridgeBlockProj_def`, `bridgeBlockProj_eq_iff`,
  `bridgeBlockProj_surjective`, `BridgeBlock.ind`, `BridgeBlock.lift`, `BridgeBlock.lift_proj`
- `contractBridges`, `contractBridges_def`, `contractBridges_adj`,
  `contractBridges_adj_of_adj`, `sym2_map_mem_contractBridges`
- `isBridge_of_adj_of_bridgeBlockProj_eq`, `not_adj_nonbridge_same_bridgeBlock`,
  `unique_edge_between_bridgeBlocks`, `preconnected_contractBridges`,
  `connected_contractBridges`, `isBridgeless_contractBridges`
- `edist_contractBridges_le`, `rad_contractBridges_le`, `diam_contractBridges_le`,
  `edist_le_rainbowConnectionNumber`, `diam_le_rainbowConnectionNumber`,
  `rad_le_rainbowConnectionNumber`
- `bridgeCount`, `bridgeCount_def`, `bridgeCount_eq_card_filter`,
  `bridgeCount_eq_card_filter_isBridge`, `IsRainbowConnectedColoring.ne_of_isBridge`,
  `bridgeCount_le_rainbowConnectionNumber`, `max_rad_bridgeCount_le_rainbowConnectionNumber`,
  `max_diam_bridgeCount_le_rainbowConnectionNumber`, `mul_add_two_add_le_max_mul_add_three`
- `extendBridgeColoring`, `extendBridgeColoring_def`,
  `extendBridgeColoring_apply_isBridge`, `extendBridgeColoring_apply_not_isBridge`,
  `extendBridgeColoring_isRainbowConnectedColoring`,
  `rainbowConnectionNumber_le_contractBridges_add_bridgeCount`
- `bridgeCount_pathGraph_four`, `subsingleton_bridgeBlock_pathGraph_four`,
  `rainbowConnectionNumber_contractBridges_pathGraph_four`,
  `rainbowConnectionNumber_pathGraph_four`, `triangleBridgeGraph`, `triangleBridgeGraph_def`,
  `triangleBridgeGraph_adj`, `connected_triangleBridgeGraph`, `isBridge_triangleBridgeGraph_iff`,
  `bridgeCount_triangleBridgeGraph`, `triangleBridgeGraph_metric_and_rainbow_witness`

## Source correspondence

Corresponds to the bridge-contraction reduction and `rc(G) ≥ b` lower bound in
`main.tex` (Section 3.2).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Bridge Subgraph, Bridge Blocks, and Contraction -/

section BridgeQuotient

variable {V : Type*} (G : SimpleGraph V)

/-- The spanning subgraph of `G` consisting strictly of the bridge edges of `G`. -/
@[expose] def bridgeSubgraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.IsBridge s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Definitional expansion of `bridgeSubgraph`. -/
lemma bridgeSubgraph_def :
    bridgeSubgraph G =
      { Adj := fun u v ↦ G.Adj u v ∧ G.IsBridge s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ } := rfl

/-- Adjacency characterization for `bridgeSubgraph`. -/
@[simp, grind =]
theorem bridgeSubgraph_adj {u v : V} :
    (bridgeSubgraph G).Adj u v ↔ G.Adj u v ∧ G.IsBridge s(u, v) := Iff.rfl

/-- `bridgeSubgraph G` is a subgraph of `G`. -/
theorem bridgeSubgraph_le : bridgeSubgraph G ≤ G := fun _ _ h ↦ h.1

/-- The type of bridge-connected components (`BridgeBlock`) obtained by contracting all bridge
edges of `G`. -/
@[expose] def BridgeBlock : Type _ := (bridgeSubgraph G).ConnectedComponent

/-- The canonical projection sending each vertex of `G` to its `BridgeBlock`. -/
@[expose] def bridgeBlockProj (v : V) : BridgeBlock G := (bridgeSubgraph G).connectedComponentMk v

/-- Definitional expansion of `bridgeBlockProj`. -/
lemma bridgeBlockProj_def (v : V) :
    bridgeBlockProj G v = (bridgeSubgraph G).connectedComponentMk v := rfl

/-- Two vertices lie in the same `BridgeBlock` iff they are reachable in `bridgeSubgraph G`. -/
@[simp, grind =]
theorem bridgeBlockProj_eq_iff {u v : V} :
    bridgeBlockProj G u = bridgeBlockProj G v ↔ (bridgeSubgraph G).Reachable u v :=
  ConnectedComponent.eq

/-- The projection `bridgeBlockProj G` is surjective. -/
theorem bridgeBlockProj_surjective : Function.Surjective (bridgeBlockProj G) :=
  fun A ↦ ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) A

/-- Induction principle on `BridgeBlock G`. -/
theorem BridgeBlock.ind {p : BridgeBlock G → Prop}
    (h : ∀ v : V, p (bridgeBlockProj G v)) (A : BridgeBlock G) : p A := by
  obtain ⟨v, rfl⟩ := bridgeBlockProj_surjective G A
  exact h v

/-- Lift a map constant on bridge edges to `BridgeBlock G`. -/
@[expose] def BridgeBlock.lift {β : Sort*} (f : V → β)
    (hf : ∀ u v : V, (bridgeSubgraph G).Adj u v → f u = f v) : BridgeBlock G → β :=
  ConnectedComponent.lift f fun _ _ p hp ↦ by
    clear hp
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- Evaluation of `BridgeBlock.lift` on `bridgeBlockProj`. -/
@[simp, grind =]
theorem BridgeBlock.lift_proj {β : Sort*} (f : V → β)
    (hf : ∀ u v : V, (bridgeSubgraph G).Adj u v → f u = f v) (v : V) :
    BridgeBlock.lift G f hf (bridgeBlockProj G v) = f v :=
  ConnectedComponent.lift_mk

/-- Finite instance for `BridgeBlock G` when `V` is finite. -/
instance instFiniteBridgeBlock [Finite V] : Finite (BridgeBlock G) :=
  Finite.of_surjective _ (bridgeBlockProj_surjective G)

/-- Nonempty instance for `BridgeBlock G` when `V` is nonempty. -/
instance instNonemptyBridgeBlock [Nonempty V] : Nonempty (BridgeBlock G) :=
  Nonempty.map (bridgeBlockProj G) inferInstance

/-- The graph `contractBridges G` on `BridgeBlock G` obtained by contracting every bridge edge of
`G`. -/
@[expose] def contractBridges : SimpleGraph (BridgeBlock G) where
  Adj A B := A ≠ B ∧ ∃ u v : V, bridgeBlockProj G u = A ∧ bridgeBlockProj G v = B ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, v, hu, hv, huv⟩ := h.2; ⟨v, u, hv, hu, huv.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `contractBridges`. -/
lemma contractBridges_def :
    contractBridges G =
      { Adj := fun A B ↦ A ≠ B ∧
          ∃ u v : V, bridgeBlockProj G u = A ∧ bridgeBlockProj G v = B ∧ G.Adj u v
        symm := ⟨fun _ _ h ↦
          ⟨h.1.symm, let ⟨u, v, hu, hv, huv⟩ := h.2; ⟨v, u, hv, hu, huv.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `contractBridges`. -/
@[simp, grind =]
theorem contractBridges_adj {A B : BridgeBlock G} :
    (contractBridges G).Adj A B ↔
      A ≠ B ∧ ∃ u v : V, bridgeBlockProj G u = A ∧ bridgeBlockProj G v = B ∧ G.Adj u v :=
  Iff.rfl

/-- Any edge of `G` with endpoints in distinct bridge blocks induces an edge in
`contractBridges G`. -/
theorem contractBridges_adj_of_adj {u v : V} (huv : G.Adj u v)
    (hne : bridgeBlockProj G u ≠ bridgeBlockProj G v) :
    (contractBridges G).Adj (bridgeBlockProj G u) (bridgeBlockProj G v) :=
  ⟨hne, u, v, rfl, rfl, huv⟩

end BridgeQuotient

section StructureLemmas

variable {V : Type*} {G : SimpleGraph V}

private lemma bridgeBlockProj_eq_of_mem_support {u v z : V}
    {p : (bridgeSubgraph G).Walk u v} (hz : z ∈ p.support) :
    bridgeBlockProj G z = bridgeBlockProj G u := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; rfl
  | @cons a b c hab q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact (ih hz).trans ((bridgeBlockProj_eq_iff G).mpr hab.reachable.symm)

private lemma isBridge_of_mem_edges_mapLe {u v : V} {p : (bridgeSubgraph G).Walk u v}
    {e : Sym2 V} (he : e ∈ (p.mapLe (bridgeSubgraph_le G)).edges) : G.IsBridge e := by
  rw [Walk.edges_mapLe_eq_edges] at he
  have hsub := p.edges_subset_edgeSet he
  induction e using Sym2.ind with | _ x y => exact ((bridgeSubgraph_adj G).mp hsub).2

/-- Every edge of `G` whose endpoints lie in the same `BridgeBlock` is a bridge of `G`. -/
theorem isBridge_of_adj_of_bridgeBlockProj_eq {u v : V}
    (hpi : bridgeBlockProj G u = bridgeBlockProj G v) (huv : G.Adj u v) : G.IsBridge s(u, v) := by
  by_contra hnbr
  obtain ⟨p, hp⟩ := ((bridgeBlockProj_eq_iff G).mp hpi.symm).exists_isPath
  have he_notmem : s(u, v) ∉ p.edges := fun hmem ↦ by
    have hsub := p.edges_subset_edgeSet hmem
    rw [mem_edgeSet, bridgeSubgraph_adj] at hsub
    exact hnbr hsub.2
  let pG : G.Walk v u := p.mapLe (bridgeSubgraph_le G)
  have hc : (Walk.cons huv pG).IsCycle :=
    (Walk.cons_isCycle_iff pG huv).mpr ⟨hp.map Function.injective_id, by
      simpa [pG, Walk.edges_mapLe_eq_edges] using he_notmem⟩
  have hex : ∃ e, e ∈ p.edges := by
    cases p with
    | nil => exact absurd rfl huv.ne.symm
    | cons _ _ => exact ⟨_, List.Mem.head _⟩
  obtain ⟨e, he⟩ := hex
  have heG : e ∈ (Walk.cons huv pG).edges := by simp [pG, he]
  exact (isBridge_of_mem_edges_mapLe
    (by simpa [pG] using he : e ∈ pG.edges)).notMem_edges_of_isCycle hc heG

/-- No non-bridge edge of `G` has both endpoints in the same `BridgeBlock`. -/
theorem not_adj_nonbridge_same_bridgeBlock {u v : V}
    (hpi : bridgeBlockProj G u = bridgeBlockProj G v) (hnbr : ¬ G.IsBridge s(u, v)) :
    ¬ G.Adj u v :=
  fun huv ↦ hnbr (isBridge_of_adj_of_bridgeBlockProj_eq hpi huv)

/-- Non-bridge edges of `G` map under `bridgeBlockProj G` to edges of `contractBridges G`. -/
theorem sym2_map_mem_contractBridges {e : Sym2 V} (he : e ∈ G.edgeSet) (hnbr : ¬ G.IsBridge e) :
    Sym2.map (bridgeBlockProj G) e ∈ (contractBridges G).edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    exact contractBridges_adj_of_adj G huv
      (fun hpi ↦ hnbr (isBridge_of_adj_of_bridgeBlockProj_eq hpi huv))

private lemma fst_eq_of_unique_edge_aux {A B : BridgeBlock G} (hAB : A ≠ B)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : bridgeBlockProj G u₁ = A) (hu₂ : bridgeBlockProj G u₂ = A)
    (hv₁ : bridgeBlockProj G v₁ = B) (hv₂ : bridgeBlockProj G v₂ = B)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) : u₁ = u₂ := by
  by_contra hne
  obtain ⟨p, hp⟩ := ((bridgeBlockProj_eq_iff G).mp (hu₁.trans hu₂.symm)).exists_isPath
  obtain ⟨q, hq⟩ := ((bridgeBlockProj_eq_iff G).mp (hv₂.trans hv₁.symm)).exists_isPath
  let pG : G.Walk u₁ u₂ := p.mapLe (bridgeSubgraph_le G)
  let qG : G.Walk v₂ v₁ := q.mapLe (bridgeSubgraph_le G)
  let r : G.Walk u₁ v₁ := pG.append (Walk.cons h₂ qG)
  have hpG_proj : ∀ x ∈ pG.support, bridgeBlockProj G x = A := fun x hx ↦ by
    simp only [pG, Walk.mapLe, Walk.support_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact (bridgeBlockProj_eq_of_mem_support ha).trans hu₁
  have hqG_proj : ∀ y ∈ qG.support, bridgeBlockProj G y = B := fun y hy ↦ by
    simp only [qG, Walk.mapLe, Walk.support_map, List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact (bridgeBlockProj_eq_of_mem_support ha).trans hv₂
  have hr_path : r.IsPath := by
    rw [Walk.isPath_def, show r.support = pG.support ++ qG.support by simp [r, Walk.support_append]]
    exact (hp.map Function.injective_id).support_nodup.append
      (hq.map Function.injective_id).support_nodup
      (fun x hxp hxq ↦ hAB ((hpG_proj x hxp).symm.trans (hqG_proj x hxq)))
  have hnotmem_r : s(v₁, u₁) ∉ r.edges := by
    rw [show r.edges = pG.edges ++ s(u₂, v₂) :: qG.edges by simp [r, Walk.edges_append],
      List.mem_append, List.mem_cons]
    rintro (hmem | heq | hmem)
    · exact hAB ((hpG_proj v₁ (pG.fst_mem_support_of_mem_edges hmem)).symm.trans hv₁)
    · rcases Sym2.eq_iff.mp heq with ⟨hv₁u₂, _⟩ | ⟨_, hu₁u₂⟩
      · exact hAB (hu₂.symm.trans (hv₁u₂ ▸ hv₁))
      · exact hne hu₁u₂
    · exact hAB (hu₁.symm.trans (hqG_proj u₁ (qG.snd_mem_support_of_mem_edges hmem)))
  have hc : (Walk.cons h₁.symm r).IsCycle :=
    (Walk.cons_isCycle_iff r h₁.symm).mpr ⟨hr_path, hnotmem_r⟩
  have hex : ∃ e, e ∈ p.edges := by
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => exact ⟨_, List.Mem.head _⟩
  obtain ⟨e, he⟩ := hex
  have he_pG : e ∈ pG.edges := by simpa [pG, Walk.edges_mapLe_eq_edges] using he
  exact (isBridge_of_mem_edges_mapLe he_pG).notMem_edges_of_isCycle hc
    (by simp [r, Walk.edges_append, he_pG])

/-- Between any two distinct bridge blocks `A ≠ B`, there is at most one edge of `G`. -/
theorem unique_edge_between_bridgeBlocks {A B : BridgeBlock G} (hAB : A ≠ B)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : bridgeBlockProj G u₁ = A) (hu₂ : bridgeBlockProj G u₂ = A)
    (hv₁ : bridgeBlockProj G v₁ = B) (hv₂ : bridgeBlockProj G v₂ = B)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fst_eq_of_unique_edge_aux hAB hu₁ hu₂ hv₁ hv₂ h₁ h₂,
   fst_eq_of_unique_edge_aux hAB.symm hv₁ hv₂ hu₁ hu₂ h₁.symm h₂.symm⟩

private noncomputable def projectWalk {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → (contractBridges G).Walk (bridgeBlockProj G u) (bridgeBlockProj G v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) huv q =>
    let q' := projectWalk q
    @dite _ (bridgeBlockProj G u = bridgeBlockProj G w) (Classical.propDecidable _)
      (fun h ↦ q'.copy h.symm rfl) (fun h ↦ .cons (contractBridges_adj_of_adj G huv h) q')

private lemma projectWalk_length_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (projectWalk p).length ≤ p.length := by
  classical
  induction p with
  | nil => simp [projectWalk]
  | @cons a b c hab q ih =>
    dsimp only [projectWalk]
    split_ifs
    · rw [Walk.length_copy]; exact ih.trans (Nat.le_succ _)
    · rw [Walk.length_cons]; exact Nat.succ_le_succ ih

private lemma mem_edges_projectWalk {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {e : Sym2 (BridgeBlock G)} (he : e ∈ (projectWalk p).edges) :
    ∃ x y : V, G.Adj x y ∧ s(x, y) ∈ p.edges ∧
      bridgeBlockProj G x ≠ bridgeBlockProj G y ∧
      e = s(bridgeBlockProj G x, bridgeBlockProj G y) := by
  classical
  induction p with
  | nil => simp [projectWalk] at he
  | @cons a b c hab q ih =>
    dsimp only [projectWalk] at he
    split_ifs at he with h
    · rw [Walk.edges_copy] at he
      obtain ⟨x, y, hxy, hmem, hne, rfl⟩ := ih he
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hmem, hne, rfl⟩
    · rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨a, b, hab, List.Mem.head _, h, rfl⟩
      · obtain ⟨x, y, hxy, hmem, hne, rfl⟩ := ih he
        exact ⟨x, y, hxy, List.mem_cons_of_mem _ hmem, hne, rfl⟩

/-- `contractBridges G` is preconnected whenever `G` is preconnected. -/
theorem preconnected_contractBridges (hG : G.Preconnected) : (contractBridges G).Preconnected := by
  intro A B
  obtain ⟨u, rfl⟩ := bridgeBlockProj_surjective G A
  obtain ⟨v, rfl⟩ := bridgeBlockProj_surjective G B
  obtain ⟨p⟩ := hG u v
  exact ⟨projectWalk p⟩

/-- `contractBridges G` is connected whenever `G` is connected. -/
theorem connected_contractBridges (hG : G.Connected) : (contractBridges G).Connected := by
  have : Nonempty V := hG.nonempty
  exact ⟨preconnected_contractBridges hG.preconnected⟩

/-- Contracting every bridge of a connected graph yields a bridgeless graph. -/
theorem isBridgeless_contractBridges (hG : G.Connected) : IsBridgeless (contractBridges G) := by
  have hc : (contractBridges G).Connected := connected_contractBridges hG
  refine ⟨hc, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ A B =>
    have hAB : (contractBridges G).Adj A B := hc.preconnected.adj_of_isBridge he
    obtain ⟨hne, u, v, rfl, rfl, huv⟩ := (contractBridges_adj G).mp hAB
    have hnbr : ¬ G.IsBridge s(u, v) := fun hbr ↦
      hne ((bridgeBlockProj_eq_iff G).mpr ((bridgeSubgraph_adj G).mpr ⟨huv, hbr⟩).reachable)
    obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp
      (not_not.mp (isBridge_iff.not.mp hnbr))
    have havoid : s(bridgeBlockProj G u, bridgeBlockProj G v) ∉ (projectWalk p).edges := by
      intro hmem
      obtain ⟨x, y, hxy, hxyp, _, heq⟩ := mem_edges_projectWalk hmem
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨rfl, rfl⟩ := unique_edge_between_bridgeBlocks hne rfl hx.symm rfl hy.symm huv hxy
        exact hp hxyp
      · obtain ⟨rfl, rfl⟩ :=
          unique_edge_between_bridgeBlocks hne rfl hx.symm rfl hy.symm huv hxy.symm
        exact hp (Sym2.eq_swap ▸ hxyp)
    exact he (reachable_deleteEdges_iff_exists_walk.mpr ⟨projectWalk p, havoid⟩)

end StructureLemmas

/-! ### 2. Metric Bounds and Bridge-Count Lower Bound -/

section MetricAndBridgeCount

variable {V : Type*} {G : SimpleGraph V}

/-- Contracting bridges does not increase extended graph distance. -/
theorem edist_contractBridges_le (G : SimpleGraph V) (u v : V) :
    (contractBridges G).edist (bridgeBlockProj G u) (bridgeBlockProj G v) ≤ G.edist u v := by
  rcases eq_or_ne (G.edist u v) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
    calc
      (contractBridges G).edist (bridgeBlockProj G u) (bridgeBlockProj G v)
          ≤ ((projectWalk p).length : ℕ∞) := (projectWalk p).edist_le
      _ ≤ (p.length : ℕ∞) := Nat.cast_le.mpr (projectWalk_length_le p)
      _ = G.edist u v := hp

/-- Contracting bridges does not increase the radius of a finite connected graph. -/
theorem rad_contractBridges_le [Finite V] (hG : G.Connected) :
    (contractBridges G).radius.toNat ≤ G.radius.toNat := by
  obtain ⟨u, hu_ctr, _⟩ := hG.exists_mem_center_toNat_eccent_eq
  have hu : G.eccent u = (G.radius.toNat : ℕ∞) := by
    change G.eccent u = G.radius at hu_ctr
    rw [hu_ctr, hG.coe_toNat_radius]
  have hecc : (contractBridges G).eccent (bridgeBlockProj G u) ≤ G.radius.toNat := by
    rw [eccent_le_iff]
    intro B
    obtain ⟨v, rfl⟩ := bridgeBlockProj_surjective G B
    calc
      (contractBridges G).edist (bridgeBlockProj G u) (bridgeBlockProj G v)
          ≤ G.edist u v := edist_contractBridges_le G u v
      _ ≤ G.eccent u := edist_le_eccent
      _ = G.radius.toNat := hu
  exact ENat.toNat_le_of_le_natCast ((radius_le_eccent (u := bridgeBlockProj G u)).trans hecc)

/-- Contracting bridges does not increase the diameter of a finite connected graph. -/
theorem diam_contractBridges_le [Finite V] (hG : G.Connected) :
    (contractBridges G).diam ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  have hediam : (contractBridges G).ediam ≤ G.diam := by
    rw [ediam_le_iff]
    intro A B
    obtain ⟨u, rfl⟩ := bridgeBlockProj_surjective G A
    obtain ⟨v, rfl⟩ := bridgeBlockProj_surjective G B
    calc
      (contractBridges G).edist (bridgeBlockProj G u) (bridgeBlockProj G v)
          ≤ G.edist u v := edist_contractBridges_le G u v
      _ ≤ G.ediam := edist_le_ediam
      _ = G.diam := (natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)).symm
  exact ENat.toNat_le_of_le_natCast hediam

/-- For any vertices `u, v : V`, `G.edist u v ≤ G.rainbowConnectionNumber`. -/
theorem edist_le_rainbowConnectionNumber (G : SimpleGraph V) (u v : V) :
    G.edist u v ≤ G.rainbowConnectionNumber := by
  rcases eq_or_ne G.rainbowConnectionNumber ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp (isKRainbowConnected_toNat_of_ne_top hne)
    rw [← ENat.natCast_toNat hne]
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨p, hp⟩ := hc huv
      calc
        G.edist u v ≤ (p.length : ℕ∞) := p.edist_le
        _ ≤ (Fintype.card (Fin G.rainbowConnectionNumber.toNat) : ℕ∞) :=
            Nat.cast_le.mpr hp.length_le_card_of_fintype
        _ = (G.rainbowConnectionNumber.toNat : ℕ∞) := by simp

/-- For every finite connected simple graph `G`, `(G.diam : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem diam_le_rainbowConnectionNumber [Finite V] (hG : G.Connected) :
    (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_ne_top (connected_iff_ediam_ne_top.mp hG)
  rw [natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG), ← huv]
  exact edist_le_rainbowConnectionNumber G u v

/-- For every finite connected simple graph `G`,
`(G.radius.toNat : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem rad_le_rainbowConnectionNumber [Finite V] (hG : G.Connected) :
    (G.radius.toNat : ℕ∞) ≤ G.rainbowConnectionNumber :=
  (Nat.cast_le.mpr (toNat_radius_le_diam hG)).trans (diam_le_rainbowConnectionNumber hG)

/-- The number of bridge edges of a finite simple graph `G`. -/
@[expose] noncomputable def bridgeCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (@Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ G.IsBridge e)
    (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `bridgeCount`. -/
lemma bridgeCount_def [Fintype V] (G : SimpleGraph V) :
    bridgeCount G = (@Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ G.IsBridge e)
      (Classical.decPred _) Finset.univ).card := rfl

/-- Characterization of `bridgeCount G` using any decidable predicate equivalent to
`e ∈ G.edgeSet ∧ G.IsBridge e`. -/
theorem bridgeCount_eq_card_filter [Fintype V] (G : SimpleGraph V)
    (p : Sym2 V → Prop) [DecidablePred p] (hp : ∀ e, p e ↔ e ∈ G.edgeSet ∧ G.IsBridge e) :
    bridgeCount G = (Finset.univ.filter p).card := by
  classical
  rw [bridgeCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ (hp e).symm)

/-- On a finite connected graph, `bridgeCount G` equals the number of `Sym2 V` pairs satisfying
`G.IsBridge`. -/
theorem bridgeCount_eq_card_filter_isBridge [Fintype V] (hG : G.Connected)
    [DecidablePred G.IsBridge] :
    bridgeCount G = (Finset.univ.filter fun e : Sym2 V ↦ G.IsBridge e).card :=
  bridgeCount_eq_card_filter G G.IsBridge fun e ↦
    ⟨fun h ↦ ⟨by induction e using Sym2.ind with | _ u v => exact hG.preconnected.adj_of_isBridge h,
      h⟩, fun h ↦ h.2⟩

/-- In any preconnected graph, every rainbow-connected coloring assigns distinct colors to
distinct bridge edges. -/
theorem IsRainbowConnectedColoring.ne_of_isBridge {α : Type*}
    (hG : G.Preconnected) {c : G.EdgeLabeling α} (hc : G.IsRainbowConnectedColoring c)
    {e₁ e₂ : G.edgeSet} (hb₁ : G.IsBridge e₁.1) (hb₂ : G.IsBridge e₂.1) (hne : e₁ ≠ e₂) :
    c e₁ ≠ c e₂ := by
  have hne_sym : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
  rcases e₁ with ⟨e₁s, he₁s⟩; rcases e₂ with ⟨e₂s, he₂s⟩
  induction e₁s using Sym2.ind with | _ x₁ y₁ =>
  induction e₂s using Sym2.ind with | _ x₂ y₂ =>
  have hadj₁ : G.Adj x₁ y₁ := he₁s; have hadj₂ : G.Adj x₂ y₂ := he₂s
  have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := hne_sym
  have hor₁ : ∃ a₁ b₁ : V, s(a₁, b₁) = s(x₁, y₁) ∧
      x₂ ∈ G.bridgeReachSet b₁ a₁ ∧ y₂ ∈ G.bridgeReachSet b₁ a₁ := by
    rcases hG.mem_bridgeReachSet_or_swap x₁ y₁ x₂ with hx₂ | hx₂
    · refine ⟨y₁, x₁, Sym2.eq_swap, hx₂, ?_⟩
      exact (hadj₂.mem_bridgeReachSet_iff hne'.symm).mp hx₂
    · refine ⟨x₁, y₁, rfl, hx₂, ?_⟩
      exact (hadj₂.mem_bridgeReachSet_iff (by rw [Sym2.eq_swap (a := y₁)]; exact hne'.symm)).mp hx₂
  obtain ⟨a₁, b₁, hs₁, hx₂_b₁, hy₂_b₁⟩ := hor₁
  have hb₁' : G.IsBridge s(a₁, b₁) := hs₁.symm ▸ hb₁
  have hadj₁' : G.Adj a₁ b₁ := by
    rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj₁
    · exact hadj₁.symm
  have hor₂ : ∃ a₂ b₂ : V, s(a₂, b₂) = s(x₂, y₂) ∧
      a₁ ∈ G.bridgeReachSet a₂ b₂ ∧ b₁ ∈ G.bridgeReachSet a₂ b₂ := by
    rcases hG.mem_bridgeReachSet_or_swap x₂ y₂ a₁ with ha₁ | ha₁
    · exact ⟨x₂, y₂, rfl, ha₁, (hadj₁'.mem_bridgeReachSet_iff (hs₁ ▸ hne')).mp ha₁⟩
    · refine ⟨y₂, x₂, Sym2.eq_swap, ha₁, ?_⟩
      have hne'' : s(a₁, b₁) ≠ s(y₂, x₂) := by rw [Sym2.eq_swap (a := y₂)]; exact hs₁ ▸ hne'
      exact (hadj₁'.mem_bridgeReachSet_iff hne'').mp ha₁
  obtain ⟨a₂, b₂, hs₂, ha₁_a₂, _⟩ := hor₂
  have hb₂' : G.IsBridge s(a₂, b₂) := hs₂.symm ▸ hb₂
  have hb₂_b₁ : b₂ ∈ G.bridgeReachSet b₁ a₁ := by
    rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy₂_b₁
    · exact hx₂_b₁
  have huv_ne : a₁ ≠ b₂ := fun heq ↦ Set.disjoint_left.mp hb₁'.disjoint_bridgeReachSet
    (G.self_mem_bridgeReachSet a₁ b₁) (heq ▸ hb₂_b₁)
  obtain ⟨p, hp⟩ := hc huv_ne
  have he₁_mem : s(x₁, y₁) ∈ p.edges := by
    rw [← hs₁]; by_contra hnot
    exact Set.disjoint_left.mp hb₁'.disjoint_bridgeReachSet
      (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
        (G.self_mem_bridgeReachSet a₁ b₁) hnot p.end_mem_support) hb₂_b₁
  have he₂_mem : s(x₂, y₂) ∈ p.edges := by
    rw [← hs₂]; by_contra hnot
    exact Set.disjoint_left.mp hb₂'.disjoint_bridgeReachSet
      (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
        ha₁_a₂ hnot p.end_mem_support) (G.self_mem_bridgeReachSet b₂ a₂)
  exact fun heq ↦ hne ((List.nodup_map_iff_inj_on (Walk.isRainbow_iff.mp hp).of_map).mp
    (Walk.isRainbow_iff.mp hp) ⟨s(x₁, y₁), he₁s⟩ (p.mem_edgeList_iff.mpr he₁_mem)
    ⟨s(x₂, y₂), he₂s⟩ (p.mem_edgeList_iff.mpr he₂_mem) heq)

/-- Every finite connected graph satisfies `(bridgeCount G : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem bridgeCount_le_rainbowConnectionNumber [Fintype V] (hG : G.Connected) :
    (bridgeCount G : ℕ∞) ≤ G.rainbowConnectionNumber := by
  classical
  rw [le_rainbowConnectionNumber_iff]
  rintro m ⟨c, hc⟩
  let B := {e : Sym2 V // e ∈ G.edgeSet ∧ G.IsBridge e}
  have hcard : bridgeCount G = Fintype.card B := by rw [bridgeCount_def, ← Fintype.card_subtype]
  let f : B → Fin m := fun e ↦ c ⟨e.1, e.2.1⟩
  have hinj : Function.Injective f := fun e₁ e₂ hfeq ↦ by
    by_contra hne
    exact IsRainbowConnectedColoring.ne_of_isBridge hG.preconnected hc e₁.2.2 e₂.2.2
      (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))) hfeq
  calc
    bridgeCount G = Fintype.card B := hcard
    _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective f hinj
    _ = m := Fintype.card_fin m

/-- For every finite connected graph `G`,
`max G.radius.toNat (bridgeCount G) ≤ G.rainbowConnectionNumber`. -/
theorem max_rad_bridgeCount_le_rainbowConnectionNumber [Fintype V] (hG : G.Connected) :
    ((max G.radius.toNat (bridgeCount G) : ℕ) : ℕ∞) ≤ G.rainbowConnectionNumber := by
  rcases le_total G.radius.toNat (bridgeCount G) with h | h
  · rw [max_eq_right h]; exact bridgeCount_le_rainbowConnectionNumber hG
  · rw [max_eq_left h]; exact rad_le_rainbowConnectionNumber hG

/-- For every finite connected graph `G`,
`max G.diam (bridgeCount G) ≤ G.rainbowConnectionNumber`. -/
theorem max_diam_bridgeCount_le_rainbowConnectionNumber [Fintype V] (hG : G.Connected) :
    ((max G.diam (bridgeCount G) : ℕ) : ℕ∞) ≤ G.rainbowConnectionNumber := by
  rcases le_total G.diam (bridgeCount G) with h | h
  · rw [max_eq_right h]; exact bridgeCount_le_rainbowConnectionNumber hG
  · rw [max_eq_left h]; exact diam_le_rainbowConnectionNumber hG

/-- Arithmetic bound underlying the $(r+3)$- and $(d+3)$-factor approximation ratios:
`x * (x + 2) + b ≤ max x b * (x + 3)` for all natural numbers `x` and `b`. -/
theorem mul_add_two_add_le_max_mul_add_three (x b : ℕ) :
    x * (x + 2) + b ≤ max x b * (x + 3) := by
  rcases le_total x b with h | h
  · rw [max_eq_right h]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) b).trans_eq (Nat.mul_succ b _).symm
  · rw [max_eq_left h]
    exact (Nat.add_le_add_left h _).trans_eq (Nat.mul_succ x _).symm

end MetricAndBridgeCount

/-! ### 3. Rainbow-Coloring Extension and Upper Bound -/

section Extension

variable {V α : Type*} {G : SimpleGraph V}

/-- Extend an edge coloring `c'` of `contractBridges G` to `G` by assigning a distinct fresh
color to every bridge edge of `G`. -/
@[expose] noncomputable def extendBridgeColoring (G : SimpleGraph V)
    (c' : (contractBridges G).EdgeLabeling α) :
    G.EdgeLabeling (α ⊕ {e : Sym2 V // e ∈ G.edgeSet ∧ G.IsBridge e}) :=
  fun e ↦
    @dite _ (G.IsBridge e.1) (Classical.propDecidable _)
      (fun h ↦ Sum.inr ⟨e.1, e.2, h⟩)
      (fun h ↦ Sum.inl (c' ⟨Sym2.map (bridgeBlockProj G) e.1,
        sym2_map_mem_contractBridges e.2 h⟩))

/-- Definitional expansion of `extendBridgeColoring`. -/
lemma extendBridgeColoring_def (G : SimpleGraph V) (c' : (contractBridges G).EdgeLabeling α) :
    extendBridgeColoring G c' =
      fun e ↦
        @dite _ (G.IsBridge e.1) (Classical.propDecidable _)
          (fun h ↦ Sum.inr ⟨e.1, e.2, h⟩)
          (fun h ↦ Sum.inl (c' ⟨Sym2.map (bridgeBlockProj G) e.1,
            sym2_map_mem_contractBridges e.2 h⟩)) := rfl

/-- On a bridge edge, `extendBridgeColoring` assigns the fresh right-summand color `Sum.inr`. -/
@[simp, grind =]
theorem extendBridgeColoring_apply_isBridge (c' : (contractBridges G).EdgeLabeling α)
    (e : G.edgeSet) (h : G.IsBridge e.1) :
    extendBridgeColoring G c' e = Sum.inr ⟨e.1, e.2, h⟩ := by
  rw [extendBridgeColoring_def]; dsimp only; split_ifs; rfl

/-- On a non-bridge edge, `extendBridgeColoring` assigns the contracted coloring via `Sum.inl`. -/
@[simp, grind =]
theorem extendBridgeColoring_apply_not_isBridge (c' : (contractBridges G).EdgeLabeling α)
    (e : G.edgeSet) (h : ¬ G.IsBridge e.1) :
    extendBridgeColoring G c' e =
      Sum.inl (c' ⟨Sym2.map (bridgeBlockProj G) e.1, sym2_map_mem_contractBridges e.2 h⟩) := by
  rw [extendBridgeColoring_def]; dsimp only; split_ifs; rfl

private lemma bridgeSubgraph_path_edge_prop {G : SimpleGraph V}
    (c' : (contractBridges G).EdgeLabeling α) {u v : V}
    (huv : (bridgeSubgraph G).Reachable u v) :
    ∃ p : G.Walk u v,
      p.IsRainbow (extendBridgeColoring G c') ∧
      ∀ e ∈ p.edgeList,
        ∃ hbr : G.IsBridge e.1,
          extendBridgeColoring G c' e = Sum.inr ⟨e.1, e.2, hbr⟩ ∧
          ∀ a : V, a ∈ e.1 → bridgeBlockProj G a = bridgeBlockProj G u := by
  obtain ⟨r, hr⟩ := huv.exists_isPath
  let p : G.Walk u v := r.mapLe (bridgeSubgraph_le G)
  have hp_nodup : p.edgeList.Nodup :=
    (p.edgeList_map_val ▸ (hr.map Function.injective_id).isTrail.edges_nodup).of_map
  have hbr_edge : ∀ e ∈ p.edgeList, G.IsBridge e.1 := fun e he ↦
    isBridge_of_mem_edges_mapLe (p.mem_edgeList_iff.mp he)
  have hproj_edge : ∀ e ∈ p.edgeList, ∀ a : V, a ∈ e.1 →
      bridgeBlockProj G a = bridgeBlockProj G u := fun e he a ha ↦ by
    have he_r : e.1 ∈ r.edges := by
      simpa [p, Walk.edges_mapLe_eq_edges] using p.mem_edgeList_iff.mp he
    exact bridgeBlockProj_eq_of_mem_support
      (r.mem_support_iff_exists_mem_edges.mpr (.inr ⟨e.1, he_r, ha⟩))
  have hinj : ∀ e₁ ∈ p.edgeList, ∀ e₂ ∈ p.edgeList,
      extendBridgeColoring G c' e₁ = extendBridgeColoring G c' e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hceq
    rw [extendBridgeColoring_apply_isBridge c' e₁ (hbr_edge e₁ he₁),
      extendBridgeColoring_apply_isBridge c' e₂ (hbr_edge e₂ he₂),
      Sum.inr.injEq, Subtype.ext_iff] at hceq
    exact Subtype.ext hceq
  refine ⟨p, Walk.isRainbow_iff.mpr ((List.nodup_map_iff_inj_on hp_nodup).mpr hinj), fun e he ↦ ?_⟩
  have hbr := hbr_edge e he
  exact ⟨hbr, extendBridgeColoring_apply_isBridge c' e hbr, hproj_edge e he⟩

private lemma lift_rainbow_walk {G : SimpleGraph V} {c' : (contractBridges G).EdgeLabeling α} :
    ∀ {A B : BridgeBlock G} (q : (contractBridges G).Walk A B),
      q.IsPath → q.IsRainbow c' →
      ∀ {u v : V}, bridgeBlockProj G u = A → bridgeBlockProj G v = B →
      ∃ p : G.Walk u v,
        p.IsRainbow (extendBridgeColoring G c') ∧
        ∀ e ∈ p.edgeList,
          (∃ f ∈ q.edgeList, extendBridgeColoring G c' e = Sum.inl (c' f)) ∨
          (∃ hbr : G.IsBridge e.1,
            extendBridgeColoring G c' e = Sum.inr ⟨e.1, e.2, hbr⟩ ∧
            ∀ a : V, a ∈ e.1 → bridgeBlockProj G a ∈ q.support) := by
  intro A B q
  induction q with
  | nil =>
    intro _ _ u v hu hv
    obtain ⟨p, hprain, hpedges⟩ := bridgeSubgraph_path_edge_prop c'
      ((bridgeBlockProj_eq_iff G).mp (hu.trans hv.symm))
    refine ⟨p, hprain, fun e he ↦ .inr ?_⟩
    obtain ⟨hbr, hcol, hproj⟩ := hpedges e he
    exact ⟨hbr, hcol, fun a ha ↦ by simp [(hproj a ha).trans hu]⟩
  | @cons A C B hAC q ih =>
    intro hqpath hqrain u v hu hv
    have hA_notin : A ∉ q.support := (List.nodup_cons.mp hqpath.support_nodup).1
    have hqrain_cons := (Walk.isRainbow_cons hAC q c').mp hqrain
    obtain ⟨hneAC, x, y, hxA, hyC, hxy⟩ := (contractBridges_adj G).mp hAC
    obtain ⟨r, hrrain, hredges⟩ := bridgeSubgraph_path_edge_prop c'
      ((bridgeBlockProj_eq_iff G).mp (hu.trans hxA.symm))
    obtain ⟨p', hp'rain, hp'edges⟩ := ih hqpath.of_cons hqrain_cons.2 hyC hv
    let step : G.Walk x v := Walk.cons hxy p'
    have hxy_not_bridge : ¬ G.IsBridge s(x, y) := fun hbr ↦ hneAC (hxA.symm.trans
      (((bridgeBlockProj_eq_iff G).mpr
        ((bridgeSubgraph_adj G).mpr ⟨hxy, hbr⟩).reachable).trans hyC))
    let fAC : (contractBridges G).edgeSet := ⟨s(A, C), hAC⟩
    have hstep_col : extendBridgeColoring G c' ⟨s(x, y), hxy⟩ = Sum.inl (c' fAC) := by
      rw [extendBridgeColoring_apply_not_isBridge c' ⟨s(x, y), hxy⟩ hxy_not_bridge]
      congr 1; apply congrArg c'; ext; simp [hxA, hyC, fAC]
    have hstep_notin : extendBridgeColoring G c' ⟨s(x, y), hxy⟩ ∉
        p'.edgeList.map (extendBridgeColoring G c' ·) := by
      rw [hstep_col, List.mem_map]
      rintro ⟨e, he, hceq⟩
      rcases hp'edges e he with ⟨f, hf, hfeq⟩ | ⟨_, hfeq, _⟩
      · rw [hfeq, Sum.inl.injEq] at hceq
        exact hqrain_cons.1 (List.mem_map.mpr ⟨f, hf, by simpa [fAC] using hceq⟩)
      · simp [hfeq] at hceq
    have hstep_rain : step.IsRainbow (extendBridgeColoring G c') :=
      (Walk.isRainbow_cons hxy p' (extendBridgeColoring G c')).mpr ⟨hstep_notin, hp'rain⟩
    have hdisj : (r.edgeList.map (extendBridgeColoring G c' ·)).Disjoint
        (step.edgeList.map (extendBridgeColoring G c' ·)) := by
      rw [List.disjoint_left]
      intro col hcol_r hcol_s
      rw [List.mem_map] at hcol_r hcol_s
      obtain ⟨e₁, he₁, rfl⟩ := hcol_r
      obtain ⟨_, hcol₁, hproj₁⟩ := hredges e₁ he₁
      obtain ⟨e₂, he₂, hceq⟩ := hcol_s
      simp only [step, Walk.edgeList_cons, List.mem_cons] at he₂
      rcases he₂ with rfl | he₂
      · rw [hcol₁, hstep_col] at hceq; exact absurd hceq (by simp)
      · rcases hp'edges e₂ he₂ with ⟨_, _, hcol₂⟩ | ⟨_, hcol₂, hproj₂⟩
        · rw [hcol₁, hcol₂] at hceq; exact absurd hceq (by simp)
        · rw [hcol₁, hcol₂, Sum.inr.injEq, Subtype.ext_iff] at hceq
          have he₁_ne : ∃ a : V, a ∈ e₁.1 := by
            induction e₁.1 using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
          obtain ⟨a, ha⟩ := he₁_ne
          exact hA_notin (hu.symm ▸ (hproj₁ a ha).symm ▸ hproj₂ a (hceq ▸ ha))
    refine ⟨r.append step, (Walk.isRainbow_append r step _).mpr ⟨hrrain, hstep_rain, hdisj⟩, ?_⟩
    intro e he
    rw [Walk.edgeList_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨hbr, hcol, hproj⟩ := hredges e he
      exact .inr ⟨hbr, hcol, fun a ha ↦ by simp [(hproj a ha).trans hu]⟩
    · simp only [step, Walk.edgeList_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact .inl ⟨fAC, by simp [fAC], hstep_col⟩
      · rcases hp'edges e he with ⟨f, hf, hcol⟩ | ⟨hbr, hcol, hproj⟩
        · exact .inl ⟨f, by simp [hf], hcol⟩
        · exact .inr ⟨hbr, hcol, fun a ha ↦ by simp [hproj a ha]⟩

/-- If `c'` is a rainbow-connected coloring of `contractBridges G`, then `extendBridgeColoring G c'`
is a rainbow-connected coloring of `G`. -/
theorem extendBridgeColoring_isRainbowConnectedColoring
    {c' : (contractBridges G).EdgeLabeling α}
    (hc' : (contractBridges G).IsRainbowConnectedColoring c') :
    G.IsRainbowConnectedColoring (extendBridgeColoring G c') := by
  intro u v _
  obtain ⟨q, hqpath, hqrain⟩ :=
    isRainbowConnectedColoring_iff_isPath.mp hc' (bridgeBlockProj G u) (bridgeBlockProj G v)
  obtain ⟨p, hprain, _⟩ := lift_rainbow_walk q hqpath hqrain rfl rfl
  exact ⟨p, hprain⟩

/-- On a finite simple graph `G`, `G.rainbowConnectionNumber` is at most
`(contractBridges G).rainbowConnectionNumber + bridgeCount G`. -/
theorem rainbowConnectionNumber_le_contractBridges_add_bridgeCount [Fintype V]
    (G : SimpleGraph V) :
    G.rainbowConnectionNumber ≤ (contractBridges G).rainbowConnectionNumber + bridgeCount G := by
  classical
  rcases eq_or_ne (contractBridges G).rainbowConnectionNumber ⊤ with htop | hne
  · rw [htop, top_add]; exact le_top
  · set k := (contractBridges G).rainbowConnectionNumber.toNat
    have hk_eq : (k : ℕ∞) = (contractBridges G).rainbowConnectionNumber :=
      ENat.natCast_toNat_eq_self.mpr hne
    obtain ⟨c', hc'⟩ := isKRainbowConnected_toNat_of_ne_top hne
    let B := {e : Sym2 V // e ∈ G.edgeSet ∧ G.IsBridge e}
    have hcard : Fintype.card (Fin k ⊕ B) = k + bridgeCount G := by
      rw [Fintype.card_sum, Fintype.card_fin, bridgeCount_def, ← Fintype.card_subtype]
    have hkr : G.IsKRainbowConnected (k + bridgeCount G) :=
      hcard ▸ (extendBridgeColoring_isRainbowConnectedColoring hc').isKRainbowConnected
    calc
      G.rainbowConnectionNumber ≤ ((k + bridgeCount G : ℕ) : ℕ∞) := hkr.rainbowConnectionNumber_le
      _ = (k : ℕ∞) + bridgeCount G := by push_cast; rfl
      _ = (contractBridges G).rainbowConnectionNumber + bridgeCount G := by rw [hk_eq]

end Extension

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma pathGraph_four_isBridge_iff {u v : Fin 4} :
    (pathGraph 4).IsBridge s(u, v) ↔ (pathGraph 4).Adj u v :=
  ⟨fun h ↦ (connected_pathGraph_add_one 3).preconnected.adj_of_isBridge h,
   fun h ↦ isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph 4) h⟩

/-- `pathGraph 4` has `3` bridge edges. -/
theorem bridgeCount_pathGraph_four : bridgeCount (pathGraph 4) = 3 := by
  rw [bridgeCount_eq_card_filter (pathGraph 4) (fun e ↦ e ∈ (pathGraph 4).edgeFinset) fun e ↦ by
    simp only [mem_edgeFinset]
    exact ⟨fun h ↦ ⟨h, by induction e using Sym2.ind with | _ u v =>
      exact pathGraph_four_isBridge_iff.mpr h⟩, fun h ↦ h.1⟩]
  decide

/-- Contracting the bridges of `pathGraph 4` collapses all vertices into a single `BridgeBlock`. -/
theorem subsingleton_bridgeBlock_pathGraph_four : Subsingleton (BridgeBlock (pathGraph 4)) := by
  refine ⟨fun A B ↦ ?_⟩
  obtain ⟨u, rfl⟩ := bridgeBlockProj_surjective (pathGraph 4) A
  obtain ⟨v, rfl⟩ := bridgeBlockProj_surjective (pathGraph 4) B
  rw [bridgeBlockProj_eq_iff]
  have hle : pathGraph 4 ≤ bridgeSubgraph (pathGraph 4) := fun _ _ hxy ↦
    (bridgeSubgraph_adj (pathGraph 4)).mpr ⟨hxy, pathGraph_four_isBridge_iff.mpr hxy⟩
  exact ((connected_pathGraph_add_one 3) u v).map (Hom.ofLE hle)

/-- `contractBridges (pathGraph 4)` has rainbow connection number `0`. -/
theorem rainbowConnectionNumber_contractBridges_pathGraph_four :
    (contractBridges (pathGraph 4)).rainbowConnectionNumber = 0 := by
  have := subsingleton_bridgeBlock_pathGraph_four
  exact rainbowConnectionNumber_eq_zero_of_subsingleton _

/-- Exact evaluation: `(pathGraph 4).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_pathGraph_four :
    (pathGraph 4).rainbowConnectionNumber = 3 := by
  refine le_antisymm ?_ ?_
  · calc
      (pathGraph 4).rainbowConnectionNumber
          ≤ (contractBridges (pathGraph 4)).rainbowConnectionNumber + bridgeCount (pathGraph 4) :=
            rainbowConnectionNumber_le_contractBridges_add_bridgeCount (pathGraph 4)
      _ = 3 := by
            rw [rainbowConnectionNumber_contractBridges_pathGraph_four, bridgeCount_pathGraph_four]
            rfl
  · simpa [bridgeCount_pathGraph_four] using
      bridgeCount_le_rainbowConnectionNumber (connected_pathGraph_add_one 3)

/-- A `6`-vertex graph consisting of two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the
single bridge `s(2, 3)`. -/
@[expose] def triangleBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
      (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `triangleBridgeGraph`. -/
lemma triangleBridgeGraph_def :
    triangleBridgeGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
          (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `triangleBridgeGraph`. -/
@[simp, grind =]
theorem triangleBridgeGraph_adj {u v : Fin 6} :
    triangleBridgeGraph.Adj u v ↔
      u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1) ∨
        (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2)) := Iff.rfl

private local instance instDecidableRelTriangleBridgeGraphAdj :
    DecidableRel triangleBridgeGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ triangleBridgeGraph_adj

/-- `triangleBridgeGraph` is connected. -/
theorem connected_triangleBridgeGraph : triangleBridgeGraph.Connected := by
  have hr2 : ∀ v : Fin 6, triangleBridgeGraph.Reachable 2 v := fun v ↦ by
    have h23 : triangleBridgeGraph.Adj 2 3 := by decide
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact .refl 2
    · exact h23.reachable
    · exact h23.reachable.trans (Adj.reachable (by decide))
    · exact h23.reachable.trans (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr2 u).symm.trans (hr2 v)⟩

/-- An edge or pair `s(u, v)` is a bridge of `triangleBridgeGraph` iff `s(u, v) = s(2, 3)`. -/
theorem isBridge_triangleBridgeGraph_iff {u v : Fin 6} :
    triangleBridgeGraph.IsBridge s(u, v) ↔ s(u, v) = s(2, 3) := by
  constructor
  · intro hbr
    have hadj : triangleBridgeGraph.Adj u v :=
      connected_triangleBridgeGraph.preconnected.adj_of_isBridge hbr
    by_contra hne
    rw [isBridge_iff] at hbr
    apply hbr
    clear hbr
    have hex : ∃ w : Fin 6,
        (triangleBridgeGraph.Adj u w ∧ s(u, w) ≠ s(u, v)) ∧
        (triangleBridgeGraph.Adj w v ∧ s(w, v) ≠ s(u, v)) := by
      revert u v hadj hne; decide
    obtain ⟨w, hw1, hw2⟩ := hex
    exact (deleteEdges_adj.mpr hw1).reachable.trans (deleteEdges_adj.mpr hw2).reachable
  · intro heq
    rw [heq]
    have hcut : triangleBridgeGraph.IsBridgeCut ({0, 1, 2} : Set (Fin 6)) 2 3 := by
      refine ⟨by decide, by decide, by decide, fun a b hab ha hb ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      fin_cases a <;> fin_cases b <;> simp_all
    exact hcut.isBridge

/-- `triangleBridgeGraph` has exactly `1` bridge. -/
theorem bridgeCount_triangleBridgeGraph : bridgeCount triangleBridgeGraph = 1 := by
  rw [bridgeCount_eq_card_filter triangleBridgeGraph (fun e ↦ e = s((2 : Fin 6), 3)) fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [isBridge_triangleBridgeGraph_iff]
      have h23 : s((2 : Fin 6), 3) ∈ triangleBridgeGraph.edgeSet :=
        (by decide : triangleBridgeGraph.Adj 2 3)
      exact ⟨fun h ↦ ⟨h.symm ▸ h23, h⟩, fun h ↦ h.2⟩]
  decide

private def bowtieFiveGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (2 ≤ i.1 ∧ 2 ≤ j.1))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma bowtieFiveGraph_adj {i j : Fin 5} :
    bowtieFiveGraph.Adj i j ↔ i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (2 ≤ i.1 ∧ 2 ≤ j.1)) := Iff.rfl

private local instance instDecidableRelBowtieFiveGraphAdj :
    DecidableRel bowtieFiveGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ bowtieFiveGraph_adj

private lemma tbg_metric_and_bowtie_iso :
    triangleBridgeGraph.radius.toNat = 2 ∧ triangleBridgeGraph.diam = 3 ∧
    Nonempty (contractBridges triangleBridgeGraph ≃g bowtieFiveGraph) := by
  have h2_le : triangleBridgeGraph.eccent (2 : Fin 6) ≤ 2 := by
    rw [eccent_le_iff]; intro v; fin_cases v
    · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
    · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
    · exact (Walk.cons (by decide : triangleBridgeGraph.Adj 2 3)
        (Walk.cons (by decide : triangleBridgeGraph.Adj 3 4) Walk.nil)).edist_le
    · exact (Walk.cons (by decide : triangleBridgeGraph.Adj 2 3)
        (Walk.cons (by decide : triangleBridgeGraph.Adj 3 5) Walk.nil)).edist_le
  have hrad_le : triangleBridgeGraph.radius.toNat ≤ 2 :=
    ENat.toNat_le_of_le_natCast ((radius_le_eccent (u := (2 : Fin 6))).trans h2_le)
  have hrad_ge : 2 ≤ triangleBridgeGraph.radius.toNat := by
    have hecc : ∀ u : Fin 6, ((2 : ℕ) : ℕ∞) ≤ triangleBridgeGraph.eccent u := fun u ↦ by
      have hex : ∃ v : Fin 6, u ≠ v ∧ ¬ triangleBridgeGraph.Adj u v := by revert u; decide
      obtain ⟨v, hne, hnadj⟩ := hex
      have h0 : triangleBridgeGraph.edist u v ≠ 0 := edist_eq_zero_iff.not.mpr hne
      have h1 : triangleBridgeGraph.edist u v ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj
      have h2 : (2 : ℕ∞) ≤ triangleBridgeGraph.edist u v := by
        rcases eq_or_ne (triangleBridgeGraph.edist u v) ⊤ with htop | hne_t
        · rw [htop]; exact le_top
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_t
          rw [← hk] at h0 h1 ⊢; norm_cast at h0 h1 ⊢; omega
      exact h2.trans edist_le_eccent
    have hle : ((2 : ℕ) : ℕ∞) ≤ triangleBridgeGraph.radius := le_iInf hecc
    rw [← connected_triangleBridgeGraph.coe_toNat_radius] at hle
    exact_mod_cast hle
  have hdiam_le : triangleBridgeGraph.diam ≤ 3 := by
    have hediam : triangleBridgeGraph.ediam ≤ 3 := by
      rw [ediam_le_iff]; intro u v
      have h3 : u = v ∨ triangleBridgeGraph.Adj u v ∨
          (∃ w, triangleBridgeGraph.Adj u w ∧ triangleBridgeGraph.Adj w v) ∨
          (∃ w₁ w₂, triangleBridgeGraph.Adj u w₁ ∧ triangleBridgeGraph.Adj w₁ w₂ ∧
            triangleBridgeGraph.Adj w₂ v) := by revert u v; decide
      rcases h3 with rfl | h1 | ⟨w, h1, h2⟩ | ⟨w₁, w₂, h1, h2, h3⟩
      · simp
      · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)
      · exact (Walk.cons h1 h2.toWalk).edist_le.trans
          (Nat.cast_le.mpr (by
            rw [Walk.length_cons, Adj.toWalk, Walk.length_cons, Walk.length_nil]; decide))
      · exact (Walk.cons h1 (Walk.cons h2 h3.toWalk)).edist_le.trans (by simp)
    exact ENat.toNat_le_of_le_natCast hediam
  have hdiam_ge : 3 ≤ triangleBridgeGraph.diam := by
    have h04 : ((3 : ℕ) : ℕ∞) ≤ triangleBridgeGraph.edist 0 4 := by
      have hcut : triangleBridgeGraph.IsBridgeCut ({0, 1, 2} : Set (Fin 6)) 2 3 := by
        refine ⟨by decide, by decide, by decide, fun a b hab ha hb ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        fin_cases a <;> fin_cases b <;> simp_all
      have h0_mem : (0 : Fin 6) ∈ triangleBridgeGraph.bridgeReachSet 2 3 := by
        rw [hcut.bridgeReachSet_eq connected_triangleBridgeGraph]; decide
      have h4_mem : (4 : Fin 6) ∈ triangleBridgeGraph.bridgeReachSet 3 2 := by
        rw [hcut.compl.bridgeReachSet_eq connected_triangleBridgeGraph]; decide
      rw [connected_triangleBridgeGraph.edist_eq_add_one_add_of_isBridge
        (isBridge_triangleBridgeGraph_iff.mpr rfl) h0_mem h4_mem,
        edist_eq_one_iff_adj.mpr (by decide), edist_eq_one_iff_adj.mpr (by decide)]
      decide
    have hle := h04.trans edist_le_ediam
    rw [← natCast_diam_eq_ediam_iff.mpr
      (connected_iff_ediam_ne_top.mp connected_triangleBridgeGraph)] at hle
    exact_mod_cast hle
  let map5 : Fin 6 → Fin 5 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 4
  have hmap5 : ∀ u v : Fin 6, (bridgeSubgraph triangleBridgeGraph).Adj u v → map5 u = map5 v := by
    intro u v huv; rw [bridgeSubgraph_adj, isBridge_triangleBridgeGraph_iff] at huv
    fin_cases u <;> fin_cases v <;> simp_all [map5]
  let rep5 : Fin 5 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5
  have heq23 : bridgeBlockProj triangleBridgeGraph 2 = bridgeBlockProj triangleBridgeGraph 3 := by
    rw [bridgeBlockProj_eq_iff]
    exact Adj.reachable ((bridgeSubgraph_adj _).mpr
      ⟨by decide, isBridge_triangleBridgeGraph_iff.mpr rfl⟩)
  let toFin5 := BridgeBlock.lift triangleBridgeGraph map5 hmap5
  have hproj_eq : ∀ a b : Fin 6,
      bridgeBlockProj triangleBridgeGraph a = bridgeBlockProj triangleBridgeGraph b ↔
        map5 a = map5 b := fun a b ↦
    ⟨fun h ↦ by simpa [toFin5] using congrArg toFin5 h, fun h ↦ by
      fin_cases a <;> fin_cases b <;> simp [map5] at h <;>
        first | rfl | exact heq23 | exact heq23.symm⟩
  have hadj_map : ∀ a b : Fin 6, triangleBridgeGraph.Adj a b → map5 a ≠ map5 b →
      bowtieFiveGraph.Adj (map5 a) (map5 b) := fun a b hab hne5 ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [map5] at hne5 ⊢ <;>
      first | exact absurd hab (by decide) | exact absurd rfl hne5 | decide
  have hadj_rep : ∀ i j : Fin 5, bowtieFiveGraph.Adj i j →
      ∃ a b : Fin 6, map5 a = i ∧ map5 b = j ∧ triangleBridgeGraph.Adj a b := by
    have hlt : ∀ k : Fin 5, k.1 ≤ 2 → map5 ⟨k.1, by omega⟩ = k := by decide
    have hgt : ∀ k : Fin 5, 2 ≤ k.1 → map5 ⟨k.1 + 1, by omega⟩ = k := by decide
    intro i j hij
    rcases hij with ⟨hne, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · refine ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, hlt i hi, hlt j hj, ?_⟩
      exact ⟨fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)), Or.inl ⟨hi, hj⟩⟩
    · refine ⟨⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩, hgt i hi, hgt j hj, ?_⟩
      exact ⟨fun h ↦ hne (Fin.ext (Nat.succ_inj.mp (congrArg Fin.val h))),
        Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩)⟩
  let φ : contractBridges triangleBridgeGraph ≃g bowtieFiveGraph :=
    { toFun := toFin5
      invFun := fun i ↦ bridgeBlockProj triangleBridgeGraph (rep5 i)
      left_inv := fun A ↦ by
        induction A using BridgeBlock.ind with
        | _ u => fin_cases u <;> simp [toFin5, map5, rep5, heq23]
      right_inv := fun i ↦ by fin_cases i <;> simp [toFin5, map5, rep5]
      map_rel_iff' := fun {A B} ↦ by
        induction A using BridgeBlock.ind with | _ u =>
        induction B using BridgeBlock.ind with | _ v =>
        simp only [Equiv.coe_fn_mk, toFin5, BridgeBlock.lift_proj, contractBridges_adj]
        constructor
        · intro hij
          obtain ⟨a, b, ha, hb, hab⟩ := hadj_rep _ _ hij
          refine ⟨fun h ↦ hij.1 (by simpa [toFin5] using congrArg toFin5 h),
            a, b, (hproj_eq a u).mpr ha, (hproj_eq b v).mpr hb, hab⟩
        · rintro ⟨hne, a, b, ha, hb, hab⟩
          have ha' := (hproj_eq a u).mp ha
          have hb' := (hproj_eq b v).mp hb
          rw [← ha', ← hb']
          exact hadj_map a b hab fun h ↦ hne ((hproj_eq u v).mpr (ha'.symm.trans (h.trans hb'))) }
  exact ⟨le_antisymm hrad_le hrad_ge, le_antisymm hdiam_le hdiam_ge, ⟨φ⟩⟩

/-- Concrete witness on `triangleBridgeGraph`: `rad = 2`, `diam = 3`, `bridgeCount = 1`, the
contracted graph `contractBridges triangleBridgeGraph` is bridgeless with `5` vertices, `rad = 1`,
`diam ≤ 2`, and `triangleBridgeGraph.rainbowConnectionNumber ≤ 3`. -/
theorem triangleBridgeGraph_metric_and_rainbow_witness :
    triangleBridgeGraph.radius.toNat = 2 ∧
    triangleBridgeGraph.diam = 3 ∧
    bridgeCount triangleBridgeGraph = 1 ∧
    IsBridgeless (contractBridges triangleBridgeGraph) ∧
    Nat.card (BridgeBlock triangleBridgeGraph) = 5 ∧
    (contractBridges triangleBridgeGraph).radius.toNat = 1 ∧
    (contractBridges triangleBridgeGraph).diam ≤ 2 ∧
    triangleBridgeGraph.rainbowConnectionNumber ≤ 3 := by
  obtain ⟨hrad, hdiam, ⟨φ⟩⟩ := tbg_metric_and_bowtie_iso
  have hbrless := isBridgeless_contractBridges connected_triangleBridgeGraph
  have hcard5 : Nat.card (BridgeBlock triangleBridgeGraph) = 5 := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrad_bowtie : bowtieFiveGraph.radius.toNat = 1 := by
    have h2 : bowtieFiveGraph.eccent (2 : Fin 5) ≤ 1 := by
      rw [eccent_le_iff]; intro j; fin_cases j
      · exact (edist_eq_one_iff_adj.mpr (by decide)).le
      · exact (edist_eq_one_iff_adj.mpr (by decide)).le
      · simp
      · exact (edist_eq_one_iff_adj.mpr (by decide)).le
      · exact (edist_eq_one_iff_adj.mpr (by decide)).le
    have h1 : ((1 : ℕ) : ℕ∞) ≤ bowtieFiveGraph.radius := le_iInf fun i ↦ by
      have hex : ∃ j : Fin 5, i ≠ j := by revert i; decide
      obtain ⟨j, hij⟩ := hex
      exact (Order.one_le_iff_pos.mpr (edist_pos_of_ne hij)).trans edist_le_eccent
    have hle : bowtieFiveGraph.radius.toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast ((radius_le_eccent (u := (2 : Fin 5))).trans h2)
    have hconn : bowtieFiveGraph.Connected :=
      φ.connected_iff.mp (connected_contractBridges connected_triangleBridgeGraph)
    rw [← hconn.coe_toNat_radius] at h1
    exact le_antisymm hle (by exact_mod_cast h1)
  have hdiam_c : (contractBridges triangleBridgeGraph).diam ≤ 2 := by
    have hediam_c : (contractBridges triangleBridgeGraph).ediam ≤ 2 := by
      rw [ediam_le_iff]; intro A B
      rw [← φ.edist_eq A B]
      have h2 : φ A = φ B ∨ bowtieFiveGraph.Adj (φ A) (φ B) ∨
          (∃ k, bowtieFiveGraph.Adj (φ A) k ∧ bowtieFiveGraph.Adj k (φ B)) := by
        generalize φ A = i; generalize φ B = j; revert i j; decide
      rcases h2 with heq | h1 | ⟨k, h1, h2⟩
      · simp [heq]
      · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)
      · exact (Walk.cons h1 h2.toWalk).edist_le.trans (by simp)
    exact ENat.toNat_le_of_le_natCast hediam_c
  have hrc_bowtie : bowtieFiveGraph.rainbowConnectionNumber ≤ 2 := by
    let c0 : Sym2 (Fin 5) → Fin 2 := fun e ↦
      if e ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 5))) then 0 else 1
    let c : bowtieFiveGraph.EdgeLabeling (Fin 2) := EdgeLabeling.ofSym2 bowtieFiveGraph c0
    have hc : bowtieFiveGraph.IsRainbowConnectedColoring c := by
      intro i j hij
      by_cases hadj : bowtieFiveGraph.Adj i j
      · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk _ _⟩
      · have h1 : bowtieFiveGraph.Adj i 2 := by revert i j hij hadj; decide
        have h2 : bowtieFiveGraph.Adj 2 j := by revert i j hij hadj; decide
        refine ⟨Walk.cons h1 h2.toWalk, ?_⟩
        rw [Walk.isRainbow_cons_toWalk_iff]
        simp only [c, EdgeLabeling.ofSym2_apply, c0]
        revert i j hij hadj; decide
    exact hc.isKRainbowConnected.rainbowConnectionNumber_le
  have hrc_g : triangleBridgeGraph.rainbowConnectionNumber ≤ 3 := by
    calc
      triangleBridgeGraph.rainbowConnectionNumber
          ≤ (contractBridges triangleBridgeGraph).rainbowConnectionNumber +
              bridgeCount triangleBridgeGraph :=
            rainbowConnectionNumber_le_contractBridges_add_bridgeCount triangleBridgeGraph
      _ = bowtieFiveGraph.rainbowConnectionNumber + ((1 : ℕ) : ℕ∞) := by
            rw [φ.rainbowConnectionNumber_eq, bridgeCount_triangleBridgeGraph]
      _ ≤ 2 + ((1 : ℕ) : ℕ∞) := add_le_add_left hrc_bowtie 1
      _ = 3 := rfl
  exact ⟨hrad, hdiam, bridgeCount_triangleBridgeGraph, hbrless, hcard5,
    φ.toNat_radius_eq.symm.trans hrad_bowtie, hdiam_c, hrc_g⟩

end Witnesses

end Papers.arxiv_1011_0620
