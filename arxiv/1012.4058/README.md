# The Number of Convex Pentagons and Hexagons in an $n$-Triangular Net (`arXiv:1012.4058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Jun-Ming Zhu
- **Title**: *The number of convex pentagons and hexagons in an $n$-triangular net*
- **Preprint / Publication**: `arXiv:1012.4058v1` (https://arxiv.org/abs/1012.4058); *Shuxue Tongbao*
  (Bulletin des Sciences Mathematics), 49 (2010), no. 10, 43–45.

All compiled definitions, geometric properties, recurrence relations, and counting theorems in
`main.tex` are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1012_4058`.

## Module Overview

- `Papers/arxiv_1012_4058/Defs.lean`:
  Formalizes Definition 1.1 and Figures 1–3: the vertices `NetPoint n` of an $n$-triangular net
  $O A_n B_n$ in homogeneous triangular coordinates $(x, y, z) \in \mathbb{N}^3$ with
  $x + y + z = n$, the $n = 1$ single-triangle reduction (`NetPoint.univ_netPoint_one`,
  `NetPoint.card_netPoint_one`), real affine realization `NetPoint.toTriangle` inside any
  `Affine.Triangle ℝ P` and affine invariance `NetPoint.map_toTriangle`, sub-net embeddings
  `leftSubNetEmbed`, `rightSubNetEmbed`, `innerSubNetEmbed`, and `topSubNetEmbed`, strictly convex
  counter-clockwise net polygons `IsConvexNetPolygon` on `Polygon (NetPoint n) m`, the polygon sets
  and counts `convexPentagons`, `pentagonCount` ($P(n)$), `convexHexagons`, `hexagonCount` ($H(n)$),
  `bothSidesPentagonCount` ($f(n)$), `bothSidesHexagonCount` ($g(n)$), and grid bounding boxes
  `GridBox n`.
- `Papers/arxiv_1012_4058/SubNetRecurrence.lean`:
  Proves that the sub-net embeddings preserve grid segments and signed triangle areas, characterizes
  polygons avoiding boundary sides as sub-net images, and derives the second-order
  inclusion-exclusion recurrences
  $$P(n) = 2 P(n - 1) - P(n - 2) + f(n) \quad (\text{Equation (2), }\texttt{pentagonCount\_recurrence})$$
  and
  $$H(n) = 2 H(n - 1) - H(n - 2) + g(n) \quad (\text{Equation (4), }\texttt{hexagonCount\_recurrence}),$$
  together with their first-difference forms (`pentagonCount_diff_recurrence`,
  `hexagonCount_diff_recurrence`) and the boundary difference identities
  $f(n) - f(n - 1) = |\text{allThreeSidesPentagons } n|$ (`bothSidesPentagonCount_sub`) and
  $g(n) - g(n - 1) = |\text{allThreeSidesHexagons } n|$ (`bothSidesHexagonCount_sub`).
- `Papers/arxiv_1012_4058/BoxClassification.lean`:
  Proves that every interior corner of a convex net polygon is either acute ($60^\circ$) or obtuse
  ($120^\circ$) (`IsConvexNetPolygon.isAcuteCorner_or_isObtuseCorner`), that every convex net
  pentagon has a unique acute interior corner
  (`IsConvexNetPolygon.existsUnique_isAcuteCorner_five`), and that every interior corner of a
  convex net hexagon is obtuse (`IsConvexNetPolygon.isObtuseCorner_six`). Establishes bijections
  between convex net pentagons/hexagons and their bounding grid boxes `GridBox n`
  (`pentagonCount_eq_card_pentagonBoxes`, `hexagonCount_eq_card_hexagonBoxes`) and proves the base
  cases $n = 0, 1, 2$.
- `Papers/arxiv_1012_4058/PentagonCount.lean`:
  Formalizes Section 2 and proves Theorem 2.1 (Equation (1)). Evaluates the corner-acute and
  open-edge-acute counts for convex pentagons touching all three sides of $O A_n B_n$, derives the
  step differences $f(2k) - f(2k - 1) = 3(3k^2 - 5k + 2)$ (`bothSidesPentagonCount_even_step`) and
  $f(2k + 1) - f(2k) = 3(3k^2 - 2k)$ (`bothSidesPentagonCount_odd_step`), the base cases $f(3) = 3$
  and $P(3) = 3$, the closed forms of $f(2k + 1)$ and $f(2k)$ (`bothSidesPentagonCount_odd`,
  `bothSidesPentagonCount_even`), the first differences $P(2k + 1) - P(2k)$ and
  $P(2k) - P(2k - 1)$ (`pentagonCount_odd_sub_even`, `pentagonCount_even_sub_odd`), and the closed
  counting formula for $P(n)$ (`pentagonCount_odd`, `pentagonCount_even`, `pentagonCount_formula`).
- `Papers/arxiv_1012_4058/HexagonCount.lean`:
  Formalizes Section 3 and proves Theorem 3.1 (Equation (3)). Reduces $g(n) - g(n - 1)$ to the
  double-sum table $\sum_{a=1}^{n-2} \sum_{b=n-1-a}^{n-2} \min(a, b)$
  (`card_allThreeSidesHexagons_eq_sum_min`) and its square-minus-triangular decomposition
  (`card_allThreeSidesHexagons_add_sum_triangular`), evaluates $g(2k + 1) - g(2k)$ and
  $g(2k) - g(2k - 1)$ (`bothSidesHexagonCount_odd_step`, `bothSidesHexagonCount_even_step`), the
  base cases $g(3) = 1$ and $H(3) = 1$, the closed forms
  $g(2k) = \frac{1}{2}k(k - 1)(2k^2 - 2k + 1)$ and $g(2k + 1) = k^4$
  (`bothSidesHexagonCount_even`, `bothSidesHexagonCount_odd`), the first differences
  $H(2k) - H(2k - 1)$ and $H(2k + 1) - H(2k)$ (`hexagonCount_even_sub_odd`,
  `hexagonCount_odd_sub_even`), and the closed counting formula for $H(n)$ (`hexagonCount_odd`,
  `hexagonCount_even`, `hexagonCount_formula`).

## Formalization Notes

- **Source**: Jun-Ming Zhu, *"The number of convex pentagons and hexagons in an $n$-triangular
  net"*, `arXiv:1012.4058v1` (`main.tex`).

### 1. Intermediate Open-Edge Sum Display in the Proof of Theorem 2.1 (`main.tex`, lines 284–305)

- **Location**: Section 2, Proof of Theorem 2.1 (`main.tex`,
  lines 284–305).
- **Description**: When counting convex pentagons in the $n$-triangular net that have vertices on
  all three boundary sides $O A_n$, $O B_n$, and $A_n B_n$ and whose unique acute vertex is an
  interior dividing point on one of the three sides ($A_1, \dots, A_{n-1}$, $B_1, \dots, B_{n-1}$,
  or $P_1, \dots, P_{n-1}$), lines 290 and 294 display the single-side sums
  $$1 + 2 + \cdots + (k - 1) + (k - 1) + \cdots + 2 + 1 = k(k - 1)$$
  and
  $$1 + 2 + \cdots + (k - 2) + (k - 1) + (k - 2) + \cdots + 2 + 1 = (k - 1)^2$$
  with the parity conditions `if n = 2k` and `if n = 2k + 1` transposed and without the factor
  $\times 3$ across the three sides in the unnumbered intermediate display on lines 298–304. In the
  immediately following step on lines 308–310, the paper restores the factor $3$ and the unswapped
  even and odd expressions:
  $$f(2k) - f(2k - 1) = 3(2k^2 - 3k + 1) + 3(k - 1)^2 = 3(3k^2 - 5k + 2),$$
  $$f(2k + 1) - f(2k) = 3(2k^2 - k) + 3k(k - 1) = 3(3k^2 - 2k).$$
- **Formalization & Counterexamples**:
  In `Papers/arxiv_1012_4058/PentagonCount.lean`:
  - The single-side open-edge counts for each of the three sides (`r ∈ {0, 2, 4}`) are proved in
    `card_allThreeSidesPentagonBoxesOfDir_zero_even` / `card_allThreeSidesPentagonBoxesOfDir_zero_even_eq_sum`
    ($(k - 1)^2$ for $n = 2k$) and `card_allThreeSidesPentagonBoxesOfDir_zero_odd` /
    `card_allThreeSidesPentagonBoxesOfDir_zero_odd_eq_sum` ($k(k - 1)$ for $n = 2k + 1$), and
    similarly for directions `2` and `4`.
  - Concrete counterexamples to the un-multiplied transposed intermediate display on lines 298–304
    are proved for $n = 4$ ($k = 2$, where $f(4) - f(3) = 12 \ne (1 + 2) \times 3 + (1 + 1) = 11$)
    in `card_allThreeSidesPentagons_four_ne_unnumbered_display` and for $n = 5$ ($k = 2$, where
    $f(5) - f(4) = 24 \ne (1 + 2 + 3) \times 3 + 1 = 19$) in
    `card_allThreeSidesPentagons_five_ne_unnumbered_display`.
  - The restored difference formulas on lines 308–310 and all subsequent equations through Theorem
    2.1 hold as stated in the paper and are proved in `card_allThreeSidesPentagons_even`,
    `card_allThreeSidesPentagons_odd`, `bothSidesPentagonCount_even_step`, and
    `bothSidesPentagonCount_odd_step`.

## Source & Attribution

- **Title**: *The number of convex pentagons and hexagons in an $n$-triangular net*
- **Author(s)**: Jun-Ming Zhu
- **Copyright**: Copyright © 2010 Jun-Ming Zhu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1012.4058 (`arXiv:1012.4058v1`); Shuxue Tongbao (or Bulletin des Sciences Mathematics in Chinese), 49 (2010), no. 10, 43-45
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
