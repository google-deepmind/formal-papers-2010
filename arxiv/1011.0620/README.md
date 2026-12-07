# Formalization of `arXiv:1011.0620` — *Rainbow Connection Number and Radius*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Section 1.1 (`IsBridgeless.three_le_iso`, `main.tex:111`)**: Section 1.1 states $3 \le \mathrm{iso}(G) \le 2 \cdot \mathrm{diam}(G) + 1$ for every bridgeless graph $G$. Since the single-vertex graph $K_1$ is finite, connected, and has no bridge edges yet contains no cycles ($\mathrm{iso}(K_1) = 0$), `IsBridgeless.three_le_iso` explicitly records the standard non-degeneracy hypothesis `[Nontrivial V]` ($|V| \ge 2$). The upper bound `IsBridgeless.iso_le_two_mul_diam_add_one` holds unconditionally for all finite bridgeless graphs.
- **Lemma 3 & Algorithm 1 (`IsBridgeless.exists_domination_growth`, `algDomGrow_full_spec`, `main.tex:137-142, 353-405`)**: The source paper writes $D^{k-1} \supset D^k$ under the standard non-strict superset convention (allowing $D^{k-1} = D^k = V(G)$ when $D^k$ already contains every vertex). The Lean theorems formalize this explicitly using non-strict inclusion `Dk ⊆ D'`.
- **Algorithm 1 intermediate proof remark (`algDomGrow`, Section 3.1.2, `main.tex:337, 382, 390`)**: The informal prose and inline pseudocode comments describe each ear $P = u_0 T u\text{--}v T v_0$ discovered by the BFS meeting condition $Foot(v) \neq Foot(u)$ as an acceptable $D^k$-ear. On a 6-vertex bridgeless graph formed by two triangles $(0, 1, 2)$ and $(0, 3, 4)$ sharing $D^k = \{0\}$ plus a length-2 path $1\text{--}5\text{--}3$, Algorithm 1 constructs the length-4 $D^k$-ear $(0, 3, 5, 1, 0)$, which is not acceptable because both end edges $(0, 3)$ and $(0, 1)$ lie in length-3 $D^k$-ears. Algorithm 1's `ENSURE` postcondition and all approximation bounds in Sections 3.1–3.2 nevertheless hold unconditionally: the multi-source BFS depth window (`depth u ≤ depth v ≤ depth u + 1` at every active meeting, verified in `AlgDomGrow.lean` and `AlgDomGrowSpec.lean`) ensures every colored ear has length at most $2k + 1$ and admits conflict-free even coloring (`algDomGrow_full_spec`).
- **Section 3.2 step-complexity conventions (`genRadApproxColoring_spec`, `genDiamApproxColoring_spec`, `main.tex:407-413`)**: For bridgeless graphs, `radApproxColoring_spec` ($\le 5 n M$ steps, where $M = \sum_v |A.\mathrm{adj}(v)| = 2m$) and `diamApproxColoring_spec` ($\le 6 d M$ steps) hold unconditionally for all $n \ge 1$. For general connected graphs, `genRadApproxColoring_spec` and `genDiamApproxColoring_spec` prove both unconditional additive step bounds covering $n = 1$ ($\le 5 n M + 5 n + 4 M$ and $\le 6 d M + 5 n + 4 M$) and the multiplicative bounds $O(nm)$ ($\le 10 n M$) and $O(dm)$ ($\le 15 d M$) for $2 \le n$ (ensuring $1 \le \mathrm{diam}(G)$ and $n \le M$).

## Source & Attribution

- **Title**: *Rainbow Connection Number and Radius*
- **Author(s)**: Manu Basavaraju, L. Sunil Chandran, Deepak Rajendraprasad, Arunselvan Ramaswamy
- **Copyright**: Copyright © 2010 Manu Basavaraju, L. Sunil Chandran, Deepak Rajendraprasad, Arunselvan Ramaswamy (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1011.0620 (`arXiv:1011.0620v2`, submitted 2010-11-02, updated 2012-09-11); arXiv math.CO, cs.DM (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, theorems, corollaries, tight constructions, examples, and approximation algorithms in `main.tex` (`arXiv:1011.0620v2`) are formalized completely in Lean 4 inside `namespace Papers.arxiv_1011_0620`, with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes) for boundary hypotheses, complexity conventions, and proof remarks.

Historical literature bounds cited in Section 1 (e.g., NP-hardness of computing $rc(G)$ and prior external bounds in terms of order $n$ and minimum degree $\delta$) are cited background context rather than results proved in this paper. All benchmark graph identities stated in Section 1 ($K_n$, paths, trees, stars $K_{1,n}$, and the spanning-tree $n - 1$ bound) are formally verified.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_1011_0620.lean` | Root module re-exporting all 18 formalization leaves |
| `Papers/arxiv_1011_0620/Prelims.lean` | Bridgeless graphs, `G.radius.toNat`, `G.stepNeighborSet 1`, $k$-step domination (Definition 2), isometric subgraphs, `iso`, `chordality` (Section 1.1) |
| `Papers/arxiv_1011_0620/IsometricCycles.lean` | Shortest cycle containing an edge is isometric (Lemma 1), `3 ≤ iso G`, contraction `G / D` |
| `Papers/arxiv_1011_0620/IsometricCycleAndEar.lean` | $D$-ears, acceptable $D$-ears (Definition 5), and ambient/ear distance preservation (Lemma 2) |
| `Papers/arxiv_1011_0620/EarColoring.lean` | Disjoint two-pool ear coloring and maximal evenly-colored ear extensions (Lemma 3) |
| `Papers/arxiv_1011_0620/DominationGrowth.lean` | Domination-growth coloring lemma (Lemma 3) |
| `Papers/arxiv_1011_0620/UpperBounds.lean` | Upper bounds of Theorem 4, Corollary 5, and Corollary 7 |
| `Papers/arxiv_1011_0620/CycleChain.lean` | Cycle-chain building block $H_{r, \zeta}$ (Figure 1) |
| `Papers/arxiv_1011_0620/TightExamples.lean` | Multi-copy fan $G_{r, \zeta}$ and tightness halves of Theorem 4, Corollary 5, and Corollary 7 |
| `Papers/arxiv_1011_0620/KappaTightExamples.lean` | Layer sums and $\kappa$-vertex-connected tightness construction (Example 6, Figure 2) |
| `Papers/arxiv_1011_0620/KappaTightness.lean` | Radius, pigeonhole lower bound, and exact $rc = r(r+2)$ tightness for `kappaTightGraph` (Example 6) |
| `Papers/arxiv_1011_0620/TarjanBridges.lean` | Computable explicit-stack $O(n + m)$ Tarjan bridge-finding algorithm (Section 3.2) |
| `Papers/arxiv_1011_0620/BridgeContraction.lean` | Bridge contraction `contractBridges`, metric bounds, `bridgeCount` lower bound, coloring extension (Section 3.2) |
| `Papers/arxiv_1011_0620/BridgeContractionAlg.lean` | Computable linear-time bridge-block contraction and edge-coloring lift (`liftedColorNat`, `liftedEdgeLabeling`) |
| `Papers/arxiv_1011_0620/AlgDomGrow.lean` | Computable BFS ear-finding and coloring procedure (Algorithm 1) and BFS trace invariants |
| `Papers/arxiv_1011_0620/AlgDomGrowSpec.lean` | Ear-cover, tree-prefix, and $O(m)$ coloring-combiner invariants for Algorithm 1 |
| `Papers/arxiv_1011_0620/AlgDomGrowCorrect.lean` | Full capture, domination, rainbow-connectivity, and step-bound verification of Algorithm 1 |
| `Papers/arxiv_1011_0620/BridgelessApprox.lean` | Computable $O(nm)$ $(r + 2)$-factor and $O(dm)$ $(d + 2)$-factor algorithms (Section 3.1) |
| `Papers/arxiv_1011_0620/GeneralApprox.lean` | General connected bounds, computable $O(nm)$ $(r + 3)$-factor and $O(dm)$ $(d + 3)$-factor algorithms (Section 3.2), and Section 1 benchmarks |

## Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 examples & spanning-tree bound (`main.tex:78–82`) | `SimpleGraph.rainbowConnectionNumber_top_of_nontrivial`, `rainbowConnectionNumber_pathGraph`, `IsTree.rainbowConnectionNumber_eq_ncard_edgeSet`, `Connected.rainbowConnectionNumber_le_card_sub_one`, `rad_starGraph_fin`, `SimpleGraph.rainbowConnectionNumber_starGraph_fin` |
| Section 1.1, Definitions 1, 3, 4 (`main.tex:88–112`) | `IsBridgeless`, `SimpleGraph.radius`, `G.stepNeighborSet 1`, `SimpleGraph.Subgraph.IsIsometric`, `iso`, `chordality`, `iso_le_chordality`, `isChordal_iff_chordality_le_three`, `IsBridgeless.iso_le_two_mul_diam_add_one` |
| Definition 2 (`main.tex:98–101`) | `SimpleGraph.IsStepDominatingSet`, `SimpleGraph.IsConnectedStepDominatingSet` |
| Lemma 1 (`main.tex:117–123`) | `isIsometric_of_shortest_cycle_mem_edges`, `exists_shortest_isCycle_of_mem_edges`, `IsBridgeless.three_le_iso` |
| Definition 5 ($D$-ear / acceptable $D$-ear, `main.tex:125–127`) | `IsDEar`, `IsShortestDEarAtFirst`, `IsAcceptableDEar` |
| Lemma 2 (`main.tex:129–135`) | `contractSet`, `IsAcceptableDEar.edistToSet_eq_toSubgraph`, `IsAcceptableDEar.edistToSet_eq_min_takeUntil_dropUntil` |
| Lemma 3 (`main.tex:137–152`) | `IsBridgeless.exists_domination_growth_coloring`, `IsBridgeless.exists_domination_growth` |
| Theorem 4 & Figure 1 (`main.tex:154–217`) | `IsBridgeless.rainbowConnectionNumber_le_sum_min_iso`, `IsBridgeless.rainbowConnectionNumber_le_rad_mul_iso`, `cycleChainGraph`, `cycleChainFanGraph`, `exists_tight_bridgeless_iso` |
| Corollary 5 (`main.tex:219–227`) | `IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two`, `exists_tight_bridgeless_rad` |
| Example 6 & Figure 2 (`main.tex:231–303`) | `kappaTightGraph`, `isVertexConnected_kappaTightGraph`, `rad_kappaTightGraph`, `rainbowConnectionNumber_kappaTightGraph`, `exists_kappa_connected_tight_rad`, `singleCopy_X_three_two_figure_witness` |
| Corollary 7 (`main.tex:305–315`) | `IsBridgeless.rainbowConnectionNumber_le_sum_min_chordality`, `IsBridgeless.rainbowConnectionNumber_le_rad_mul_chordality`, `IsBridgeless.rainbowConnectionNumber_le_three_mul_rad_of_isChordal`, `exists_tight_bridgeless_chordality` |
| Section 3.1.1 (`main.tex:325–330`) | `findCentralVertex`, `findCentralVertex_spec`, `radApproxColoring`, `radApproxColoring_spec`, `radApproxColoring_isKRainbowConnected` |
| Section 3.1.2 & Algorithm 1 (`main.tex:332–405`) | `algDomGrow`, `algDomGrow_full_spec`, `iterAlgDomGrow`, `iterAlgDomGrow_spec`, `diamApproxColoring`, `diamApproxColoring_spec`, `diamApproxColoring_isKRainbowConnected` |
| Section 3.2 (`main.tex:407–413`) | `tarjanBridges`, `contractBridges`, `contractBridgesAlg`, `liftedEdgeLabeling`, `Connected.rainbowConnectionNumber_le_rad_mul_add_two_add_bridgeCount`, `Connected.rainbowConnectionNumber_le_max_mul_rad_add_three`, `Connected.rainbowConnectionNumber_le_diam_mul_add_two_add_bridgeCount`, `Connected.rainbowConnectionNumber_le_max_mul_diam_add_three`, `genRadApproxColoring`, `genRadApproxColoring_spec`, `genDiamApproxColoring`, `genDiamApproxColoring_spec` |

## Verification

Verified on a clean build against Lean `v4.36.0` using:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1011_0620
lake exe axioms --module Papers.arxiv_1011_0620
```
