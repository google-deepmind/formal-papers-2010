# Characterization of Polytopes via Tilings with Similar Pieces

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karim Adiprasito's paper *Characterization of polytopes via tilings with similar pieces* (`arXiv:1011.4651v4`).

## Formalization Notes

Source: Karim Adiprasito, *Characterization of polytopes via tilings with similar pieces*, `arXiv:1011.4651v4` (21 November 2010).

### 1. Relative Boundary of Codimension-One Base Sets in Dimension $n = 1$ (`main.tex`, line 142)

- **Source statement (`arXiv:1011.4651v4`, `main.tex`, lines 141–143, Lemma 6)**:
  > "$K$ can be written as $\mathrm{conv}(\{x_L\} \cup \bigcup_i B_i)$, where the $B_i \subset \mathrm{bd}(K)$ are finitely many convex compact $n-1$-dimensional sets with boundary (which can be chosen to be disjoint from $\{x_L\}$). We will call these sets a base of $K$."

- **Note**:
  Under the standing setup (`main.tex`, line 75), $K \subset \mathbb{R}^n$ is a convex body admitting a proper tiling $T$ with a tile $L \in T$ similar to $K$, and no lower bound $n \ge 2$ is assumed before Lemma 6 (dimension $n = 1$ is explicitly included later in the base case of the main induction on line 154). When $n = 1$, every $(n - 1)$-dimensional ($0$-dimensional) nonempty compact convex set $B_i \subset \mathbb{R}^1$ is a singleton $\{b\}$, whose relative boundary (`intrinsicFrontier ℝ B_i`) is empty rather than nonempty. For all dimensions $n \ge 2$, every nonempty $(n - 1)$-dimensional compact convex set has positive affine dimension $n - 1 \ge 1$ and therefore has nonempty relative boundary.

- **Lean counterexample for $n = 1$ (`Papers/arxiv_1011_4651/MainTheorem.lean`)**:
  `Papers.arxiv_1011_4651.exists_fin_one_isProperTiling_intrinsicFrontier_empty` exhibits the convex body $K = [0, 2] \subset \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), its proper two-tile decomposition $T = \{[0, 1], [1, 2]\}$, and the similarity $f(x) = \tfrac{1}{2} x$ mapping $K$ onto $L = [0, 1] \in T$, together with the proof that every subset $B \subseteq \mathbb{R}^1$ of affine dimension $1 - 1 = 0$ satisfies `intrinsicFrontier ℝ B = ∅`.

- **Amended Lean statement (`Papers/arxiv_1011_4651/AdaptingTiling.lean`)**:
  `Papers.arxiv_1011_4651.exists_base_convexHull_eq` proves the base decomposition $K = \mathrm{conv}(\{x_L\} \cup \bigcup_i B_i)$ with $B_i \subseteq \partial K$, $x_L \notin B_i$, convexity, compactness, nonemptiness, and `affineDim (B i) = Module.finrank ℝ E - 1` for all finite dimensions, and guards the nonempty relative-boundary conclusion `(intrinsicFrontier ℝ (B i)).Nonempty` with `2 ≤ Module.finrank ℝ E` (which holds in every dimension $n \ge 2$ where Lemma 6 is invoked).

## Source & Attribution

- **Title**: *Characterization of polytopes via tilings with similar pieces*
- **Author**: Karim Adiprasito (Institute of Mathematics, Discrete Geometry Group, Free University Berlin)
- **Copyright**: Copyright © 2010 Karim Adiprasito (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1011.4651 (`arXiv:1011.4651v4`, submitted 21 November 2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is and without warranties of any kind (see Sections 5–6, *Representations, Warranties and Disclaimer* and *Limitation on Liability*, of https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv-1011.4651.lean` and `Papers/arxiv-1011.4651/*.lean`) together with `README.md` are an AI-generated formalization adapted from `arXiv:1011.4651v4`, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and sharpness construction in `arXiv:1011.4651v4` (`main.tex`, lines 75–180) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, open-conjecture hypotheses, or unproved assumptions are used, and no sections of the paper are omitted.

## Mathematical Overview

Let $K \subset E$ be a convex body (a compact convex set with nonempty interior) in an $n$-dimensional real Euclidean/normed vector space $E$. A **proper tiling** $T$ of $K$ is a finite family of at least two convex bodies with pairwise disjoint interiors whose union equals $K$. Generalizing planar theorems of Valette–Zamfirescu (1974) and Laczkovich (1995) and answering a three-dimensional problem of Zamfirescu, Adiprasito proves:

1. **Main Polytope Characterization (Theorem 1)**: If $K$ admits $n - 1$ proper tilings $T_1, \dots, T_{n-1}$, each containing a tile $L_i = f_i(K)$ similar to $K$ whose similarity fixed points $x_{L_i}$ are affinely independent (spanning a nondegenerate $(n - 2)$-dimensional *tip simplex* $S$), then $K$ is a convex polytope.
2. **Single-Tiling & Low-Dimensional Corollaries (Corollaries 2–4)**:
   - A single proper tiling containing $n - 1$ similar tiles whose fixed points span an $(n - 2)$-simplex forces $K$ to be a polytope.
   - For $n \le 3$, any convex body admitting a proper tiling with at least $n - 1$ tiles similar to $K$ is a polygon ($n = 2$) or polyhedron ($n = 3$), because distinct similar tiles in a proper tiling necessarily have distinct fixed points.
   - In dimension $n = 3$, even a single similar tile $L \in T$ suffices when two similarities $f_1, f_2 : K \to L$ have distinct fixed points.
3. **Deforming Tilings (*Adapting a tiling*, Lemmas 5–7)**: Using tile iteration $f_L(T) + T$, tiling intersection $T_1 * T_2$, Mazur–Ulam decomposition of Euclidean similarities, compactness of the orthogonal group, and solid tangent cones, any proper tiling with a similar tile $L = f(K)$ can be refined and rescaled to a proper tiling containing a positively homothetic copy of $K$ with the same fixed point $x_L$, and across multiple tilings the fixed point can be moved to any point $x_0$ of the tip simplex $S$.
4. **Sharpness (*Sharpness of results*)**:
   - In dimension $n \ge 3$, the generalized circular cone
     $$K_n = \Bigl\{x \in \mathbb{R}^n \;\Big|\; \sqrt{x_1^2 + x_2^2} + \sum_{i=3}^n x_i \le 1,\; x_i \ge 0 \text{ for } i \ge 3\Bigr\}$$
     is a non-polytopal convex body admitting a proper $(n - 1)$-tile decomposition with $n - 2$ homothetic copies centered at $e_3, \dots, e_n$, whose tip simplex has dimension $n - 3$.
   - In dimension $n \ge 4$, iterating $f_L(T) + T$ on $K_n$ produces proper tilings with arbitrarily many tiles similar to $K_n$ while keeping the tip simplex inside $\mathrm{conv}\{e_3, \dots, e_n\}$, proving that no condition on the number of similar tiles alone suffices for $n \ge 4$.

## Module & Source Mapping

All declarations live in `namespace Papers.arxiv_1011_4651` and are re-exported by `Papers/arxiv-1011.4651.lean`.

| Module | Source section (`main.tex`) | Principal Lean declarations (in `Papers.arxiv_1011_4651`) |
|:--- |:--- |:--- |
| `Papers/arxiv_1011_4651/Defs.lean` | Preliminaries & tiling operations (lines 75–76, 87–89, 106–114, 126–127) | `IsTiling`, `IsProperTiling`, `simRatio`, `simOrthogonal`, `IsSimilarSet`, `homothetyDilation`, `simFixedPoint`, `tipSimplex`, `tilingIterate`, `tilingInter`, `exists_separating_halfspaces_of_mem_isTiling`, `finite_extremePoints_inter_interior_of_isTiling`, `isPolytope_of_simFixedPoint_mem_interior` |
| `Papers/arxiv_1011_4651/AdaptingTiling.lean` | *Adapting a tiling* (Lemmas 5–7, lines 115–152) | `solidTangentCone`, `exists_pow_linearIsometryEquiv_sub_le`, `solidTangentCone_tile_eq`, `eq_of_mem_tiling_of_simFixedPoint_mem`, `exists_ball_inter_eq_solidTangentCone`, `not_accPt_extremePoints_simFixedPoint`, `exists_isProperTiling_isHomotheticSet_same_fixedPoint`, `exists_truncated_solidTangentCone_eq`, `exists_base_convexHull_eq`, `exists_isProperTiling_simFixedPoint_eq_of_mem_tipSimplex` |
| `Papers/arxiv_1011_4651/MainTheorem.lean` | Main theorem, corollaries & *Conclusion of proof* (Theorem 1, Corollaries 2–4, Proposition 8, lines 77–104, 153–169) | `isPolytope_of_isCompact_of_affineDim_le_one`, `isPolytope_of_isConvexBody_of_finrank_le_one`, `isPolytope_of_isProperTiling_of_finrank_eq_two`, `affineIndependent_simFixedPoint_iff_affineDim_tipSimplex`, `isPolytope_of_affineDim_tipSimplex_ge`, `isPolytope_of_isProperTiling_tipSimplex`, `isPolytope_of_single_isProperTiling_tipSimplex`, `isPolytope_of_isProperTiling_ncard_similar_of_finrank_le_three`, `isPolytope_of_two_similarities_ne_simFixedPoint_of_finrank_eq_three`, `IsPolytope.affineSubspace_inter`, `finite_hyperplanes_not_isPolytope_inter_of_tipSimplex` |
| `Papers/arxiv_1011_4651/Sharpness.lean` | *Sharpness of results* (lines 79–80, 170–180) | `exists_isProperTiling_ncard_similar_ge`, `exists_isProperTiling_card_similar_ge_preserving_tipSimplex`, `sharpnessCone`, `sharpnessHomothety`, `sharpnessHalfspace`, `sharpnessRestTile`, `sharpnessTiling`, `isConvexBody_sharpnessCone`, `not_isPolytope_sharpnessCone`, `isProperTiling_sharpnessTiling`, `affineDim_tipSimplex_sharpnessHomothety`, `exists_nonPolytope_isProperTiling_tipSimplex_dim_sub_three`, `exists_nonPolytope_isProperTiling_ncard_similar_ge` |

Concrete non-vacuity witnesses for the main theorem (`n ≥ 2`) and the three-dimensional two-similarity corollary (`n = 3`) are provided in `Papers.arxiv_1011_4651.exists_simplex_isProperTiling_tipSimplex` and `Papers.arxiv_1011_4651.exists_box_three_two_similarities_ne_simFixedPoint`. Formalization notes on boundary dimensions are recorded in `## Formalization Notes`.
