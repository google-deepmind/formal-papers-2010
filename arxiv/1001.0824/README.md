# Approximate Shortest Paths Avoiding a Failed Vertex (`arXiv:1001.0824`)

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Neelesh Khanna and Surender Baswana, *"Approximate Shortest Paths Avoiding a
Failed Vertex: Optimal Size Data Structures for Unweighted Graph"* (`arXiv:1001.0824`, STACS
2010, pp. 513–524).

All definitions, intermediate lemmas, observations, concrete oracle structures, main theorems,
repaired statements with compiling counterexamples, and non-degenerate joint non-vacuity
witnesses are formalized inside `namespace Papers.arxiv_1001_0824` and exported through
`Papers/arxiv_1001_0824.lean`.

## Source & Attribution

- **Title**: *Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for Unweighted Graph*
- **Author(s)**: Neelesh Khanna Surender Baswana
- **Copyright**: Copyright © 2010 Neelesh Khanna Surender Baswana (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.0824 (`arXiv:1001.0824`); arXiv:1001.0824
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two boundary rounding details in Section 4.1 of `arXiv:1001.0824` (`main.tex`)
affect the literal statements of Lemmas 4.1 and 4.2 as written, while leaving all downstream
asymptotic bounds and Theorem 4.5 completely intact:

1. **Lemma 4.1 (`\label{prop1}`, `main.tex:514, 533-538`)**: Defining the index set with the strict
   inequality $L = \{i \mid \lfloor (1 + \epsilon)^i \rfloor < h\}$ omits vertices at level $h$
   (and leaves the root $r$ outside $S$). On the 6-vertex path $P_6$ rooted at $0$ ($h = 5$) with
   $\epsilon = 1/10 \in (0, 1)$, the leaf $v = 5 \notin S_{\mathrm{strict}}$ has nearest ancestor
   $4 \in S_{\mathrm{strict}}$ at distance $1 > \frac{10}{11} = \frac{2\epsilon}{1+\epsilon}\mathrm{level}(v)$.
   - Compiling counterexample: `Papers.arxiv_1001_0824.counterexample_prop1_strict`.
   - Sharp repair: including $r \in S$ and allowing $\lfloor (1+\epsilon)^i \rfloor \le h$
     (`Papers.arxiv_1001_0824.specialSet`) makes $\delta(v, S(v)) \le \frac{2\epsilon}{1+\epsilon}\mathrm{level}(v)$
     hold unconditionally for every $0 < \epsilon < 1$ and $v \notin S$
     (`Papers.arxiv_1001_0824.lemma_prop1`).

2. **Lemma 4.2 (`\label{prop2}`, `main.tex:539-543`)**: Because special levels are rounded down via
   $\lfloor (1+\epsilon)^i \rfloor$, the gap between consecutive levels $\lfloor (1+\epsilon)^i \rfloor$
   and $\lfloor (1+\epsilon)^{i+1} \rfloor$ can be $\lfloor \epsilon \ell \rfloor$ rather than
   $\lceil \epsilon \ell \rceil$. On the 11-vertex path $P_{11}$ rooted at $0$ with
   $\epsilon = 1/2 \in (0, 1)$, both $u = 5 = \lfloor (3/2)^4 \rfloor$ and
   $w = 7 = \lfloor (3/2)^5 \rfloor$ lie in $S$, giving $V(5) = \{5, 6\}$ with
   $|V(5)| = 2 < 5/2 = \epsilon \cdot \mathrm{level}(5)$.
   - Compiling counterexample: `Papers.arxiv_1001_0824.counterexample_prop2`.
   - Sharp repair: $|V(u)| \ge \max(1, \lfloor \epsilon \ell \rfloor)$
     (`Papers.arxiv_1001_0824.lemma_prop2`), which implies $|V(u)| \ge \frac{\epsilon}{2}\ell$
     (`Papers.arxiv_1001_0824.lemma_prop2_half`) and
     $\sum_{u \in S} \mathrm{level}(u) \le \frac{2n}{\epsilon}$
     (`Papers.arxiv_1001_0824.sum_level_specialSet_le`), preserving the exact linear-in-$n$
     space analysis of Theorem 4.5.

## Scope & Conventions

- Section 3 (`theorem_path`, `theorem_tree_of_spt`, `theorem_tree`) is formalized for arbitrary
  finite simple graphs with symmetric positive `NNReal` edge weights (`IsPosWeight G w`),
  matching the paper's remark that Section 3 applies to weighted graphs (`main.tex:195-197`)
  and removing any global connectivity restriction in `theorem_tree`.
- Theorem 4.5 (`theorem_main_one_plus_eps`) and Theorem 5.3 (`theorem_apasp_oracle`) hold for
  all $\epsilon > 0$ using $\min(\epsilon, 1)$ in the explicit space bounds (reducing identically
  to $\epsilon$ for $0 < \epsilon \le 1$, as in the paper's "fraction $\epsilon > 0$").
- Theorem 5.3 requires $n = |V| \ge 2$ so that $\ln n > 0$ makes $(\ln n)^3$ strictly positive in
  the non-asymptotic space bound $10^6 k n^{1+1/k} (\ln n)^3 / \min(\epsilon, 1)^4$.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating them:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.IsTree`,
  `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.induce`, `Real.log`, `Real.rpow`,
  `Real.exp`, `Nat.log`, `Nat.floor`, `Nat.ceil`, `PMF`.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTree.uniquePath`,
  `IsAncestor`, `IsChild`, `sector`, `treeParent`, `isAncestor_treeParent_of_isChild`,
  `notMem_sector_of_isChild`, `ancestorFinset`, `vertexLength_lt_of_isAncestor_ne`, etc.).
- **`Cslib` / `CslibFrontier`**: `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`,
  `Cslib.Probability.PMF.pi_apply`) and `CslibFrontier.Probability.PMF.Bool`
  (`Cslib.Probability.PMF.toReal_true_add_toReal_false`).

## Module Organization

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1001_0824/Defs.lean` | Positive edge weights (`IsPosWeight`), `wdist`, `wdistAvoid`, `edistAvoid`, `edistToSet`, `edistAvoidToSet`, `IsShortestPathTree`, `exists_isShortestPathTree`, `lca`, `ancestorAtDepth`, `childToward` |
| `Papers/arxiv_1001_0824/AugGraph.lean` | Augmented graph $G^*(x)$ (`AugVert`, `augGraph`, `augWeight`), walk expansion, exact avoiding-distance equivalence, and shortest-path tree $T^*_r(x)$ (`augTree`) |
| `Papers/arxiv_1001_0824/PathPartition.lean` | Path partition ($U_i$, $D_i$, $O_i$), disjointness and edge-counting bounds, 3-approximation on $D_i$, and **Lemma 3.1** (`lemma_obs_2`) |
| `Papers/arxiv_1001_0824/ThreeApproxPath.lean` | Augmented subgraph $G_r(O_i)$ (`augOGraph`), **Lemma 3.2** (`lemma_O_i`), **Observation 3.3** (`obs_generic_t`), and **Theorem 3.4** (`PathOracle`, `theorem_path`) |
| `Papers/arxiv_1001_0824/ThreeApproxTree.lean` | **Lemma 3.5** (`lemma_tree_partition`) and **Theorem 3.6** (`TreeOracle`, `GeneralTreeOracle`, `theorem_tree_of_spt`, `theorem_tree`) |
| `Papers/arxiv_1001_0824/SpecialVertices.lean` | Condition C (`condition_C_approx`), special vertices $S$, counterexamples and repairs for **Lemmas 4.1 & 4.2**, **Definition 4.3** (`IsShortestDetour`, `exists_detour_decomp`), and **Observation 4.4** (`obs_typeII_antitone`) |
| `Papers/arxiv_1001_0824/CompactOracles.lean` | Logarithmic antitone compression (`exists_compressed_antitone`) and $O(n/\epsilon)$ single-source distance (`EpsDistOracle`) and witness (`EpsWitnessOracle`) oracles |
| `Papers/arxiv_1001_0824/OnePlusEps.lean` | **Theorem 4.5** (`EpsPathOracle`, `EpsPathOracle.queryWalk`, `theorem_main_one_plus_eps`) |
| `Papers/arxiv_1001_0824/TruncatedBalls.lean` | **Definition 5.1** (`truncBallAvoid`, `truncClusterAvoid`), double-counting, shortest-path closure of $\mathbf{G}_i(w, \epsilon)$, **Lemma 5.2** (`lemma_x1_and_x2`), and Equation `\ref{for-S}` (`exists_small_witness_set`, `ncard_unionTruncBall_le`) |
| `Papers/arxiv_1001_0824/ProbabilisticHierarchy.lean` | Probabilistic Thorup–Zwick hierarchy existence (`exists_good_hierarchy`) via product Bernoulli distributions |
| `Papers/arxiv_1001_0824/AllPairsOracle.lean` | **Theorem 5.3** (`AllPairsOracle`, `AllPairsOracle.queryDist`, `theorem_apasp_oracle`) and concrete joint non-vacuity witnesses |
| `Papers/arxiv_1001_0824.lean` | Public umbrella importing all 11 submodules |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1001_0824.*`) | Module |
| :--- | :--- | :--- |
| Path partition $U_i, D_i, O_i$ (`\label{three-parts}`, `L281`) | `partU`, `partD`, `partO`, `pairwise_disjoint_partO`, `sum_ncard_incidentEdges_partO_le` | `PathPartition` |
| **Lemma 3.1** (`\label{obs-2}`, `L331–335`) | `lemma_obs_2` | `PathPartition` |
| **Lemma 3.2** (`\label{O_i-lemma}`, `L390–394`) | `lemma_O_i` | `ThreeApproxPath` |
| **Observation 3.3** (`\label{generic-t}`, `L396–403`) | `obs_generic_t` | `ThreeApproxPath` |
| **Theorem 3.4** (`\label{path-theorem}`, `L422–428`) | `PathOracle`, `PathOracle.queryWalk`, `theorem_path` | `ThreeApproxPath` |
| **Lemma 3.5** (`\label{tree-partition}`, `L436–445`) | `IsHeavyPathVertex`, `lemma_tree_partition` | `ThreeApproxTree` |
| **Theorem 3.6** (`\label{tree-theorem}`, `L456–463`) | `TreeOracle`, `GeneralTreeOracle`, `theorem_tree_of_spt`, `theorem_tree` | `ThreeApproxTree` |
| Condition **C** (`L486–493`) | `condition_C_approx` | `SpecialVertices` |
| **Lemma 4.1** (`\label{prop1}`, `L533–538`) | `counterexample_prop1_strict`, `lemma_prop1` | `SpecialVertices` |
| **Lemma 4.2** (`\label{prop2}`, `L539–543`) | `counterexample_prop2`, `lemma_prop2`, `lemma_prop2_half`, `sum_level_specialSet_le` | `SpecialVertices` |
| **Definition 4.3** (`L577–595`) | `IsShortestDetour`, `DetourType`, `exists_detour_decomp` | `SpecialVertices` |
| **Observation 4.4** (`L623–630`) | `typeII_avoids_deeper`, `obs_typeII_antitone` | `SpecialVertices` |
| **Theorem 4.5** (`\label{main-theorem-1+epsilon}`, `L655–662`) | `EpsPathOracle`, `EpsPathOracle.queryWalk`, `theorem_main_one_plus_eps` | `OnePlusEps` |
| Compact distance/witness oracles $\mathbf{N}_i$ (`L851–861`) | `EpsDistOracle`, `theorem_sssp_eps_dist`, `EpsWitnessOracle`, `theorem_sssp_eps_witness` | `CompactOracles` |
| **Definition 5.1** (`\label{epsilon-truncated}`, `L749–756`) | `truncBallAvoid`, `truncClusterAvoid`, `sum_ncard_unionTruncCluster_eq` | `TruncatedBalls` |
| Cluster subgraph closure (`L737–741`) | `clusterGraph`, `edistAvoid_clusterGraph_eq`, `edist_clusterGraph_eq_of_not_mem` | `TruncatedBalls` |
| **Lemma 5.2** (`\label{x1_and_x2}`, `L776–815`) | `lemma_x1_and_x2` | `TruncatedBalls` |
| Equation `\ref{for-S}` (`L768–773, 817–846`) | `exists_small_witness_set`, `ncard_unionTruncBall_le` | `TruncatedBalls` |
| Probabilistic hierarchy (`L690–702, 839–846`) | `exists_good_hierarchy` | `ProbabilisticHierarchy` |
| **Theorem 5.3** (`\label{APASP-oracle-under-vertex-failure}`, `L868–876`) | `AllPairsOracle`, `AllPairsOracle.queryDist`, `theorem_apasp_oracle` | `AllPairsOracle` |
| Concrete joint non-vacuity witnesses | `witness_weighted_c5_tree_and_path`, `witness_unweighted_c6_eps_and_apasp` | `AllPairsOracle` |
