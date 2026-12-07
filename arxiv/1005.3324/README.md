# An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Pritchard,
*An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack* (`arXiv:1005.3324`).

All definitions, intermediate lemmas, main theorems, polyhedral approximation results, and
non-degenerate witnesses are proved unconditionally under standard Lean axioms with zero `sorry`s,
zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *An LP with Integrality Gap 1+epsilon for Multidimensional Knapsack*
- **Author(s)**: David Pritchard
- **Copyright**: Copyright © 2010 David Pritchard (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.3324 (`arXiv:1005.3324v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_1005_3324`, reusing upstream polyhedral
extreme-point theory from `TauCeti.Analysis.Convex.Polyhedron.Extreme` and linear programming /
extended formulation interfaces from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` and
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Packing / covering IP & LP (`main.tex:60-66, 107`) | `PackingLP`, `PackingIP`, `CoveringLP`, `CoveringIP`, `zeroOneBound`, `unboundedBound` | $k$-dimensional packing & covering knapsack with `d : Fin n → WithTop ℕ` |
| Lemma (`lemma:knapstruct`, `main.tex:110-112`) | `lemma_knapstruct_packing`, `lemma_knapstruct_covering` | Extreme points of the naïve LP have at most $k$ fractional coordinates |
| Corollary (`cor:knapround`, `main.tex:118-120`) | `cor_knapround_packing`, `cor_knapround_covering` | Rounding an extreme point changes objective by at most $k c_{\max}$ |
| Guess counting (`main.tex:121`) | `card_boundedL1Finset_le`, `card_packingGuessFinset_le` | At most $(n + 1)^\gamma$ guesses with $\ell_1$-norm at most $\gamma$ |
| Corollary (`cor:knapoptround`, `main.tex:129-132`) | `cor_knapoptround` | Top-$\gamma$ filtering + residual extreme-point rounding achieves $(1 - k/\gamma)\,\mathrm{OPT}$ |
| Balas disjunctive union (`main.tex:144-146`) | `balasUnionTwo_eq_convexHull`, `isExtendedFormulation_disjunctiveProj`, `disjunctiveLifted_extremePoint_branch` | Linear extended formulation of union of polytopes & single-branch extreme points |
| Theorem 1 (`theorem:maint`, `main.tex:73-78, 160-169`) | `theorem_maint_packing`, `theorem_maint_packing_opt`, `theorem_maint_packing_ennreal`, `theorem_maint_covering`, `theorem_maint_covering_opt`, `theorem_maint_covering_ennreal` | Polynomial-sized extended LP relaxation for packing and covering with gap $1 \pm \epsilon$ |
| Theorem 2 (`theorem:maintwo`, `main.tex:84-87, 170-174`) | `indep_deterministic_extremePoint_round`, `theorem_maintwo_deterministic`, `theorem_maintwo`, `theorem_maintwo_opt`, `theorem_maintwo_ennreal` | Cost-independent polynomial-sized extended LP for packing with gap $1 - \epsilon$ |
| Polyhedral approximation (`main.tex:82`) | `polyhedral_approximation_of_cost_independent` | `convexHull ℝ (PackingIP A b d) ⊆ L'` and `(1 - ε) • L' ⊆ convexHull ℝ (PackingIP A b d)` |
| Non-degenerate witness | `nondegenerate_2d_3item_witness` | Joint witness on a 2-dimensional, 3-item instance with a 2-fractional extreme point |

## Module Structure

- `Papers/arxiv_1005_3324/Defs.lean`: Core packing/covering definitions, arbitrary upper bounds
  `WithTop ℕ`, extreme-point attainment for pointed polyhedra in `{x | 0 ≤ x}`, and the
  `(n + 1) ^ γ` guess-counting bound.
- `Papers/arxiv_1005_3324/Rounding.lean`: Section 2 (`lemma:knapstruct`, `cor:knapround`,
  `cor:knapoptround`), tie-broken item ranking `rankLe`/`rankLt`, `topItems`, `minSupp`, and
  residual bounds/right-hand sides.
- `Papers/arxiv_1005_3324/Disjunctive.lean`: Section 3 (Part 1) — Balas's disjunctive union of two
  bounded polyhedra, generic shifted-knapsack disjunctive LP engine with explicit
  `IsExtendedFormulation`, extreme-point single-branch characterization, and integral packing
  optimum attainment.
- `Papers/arxiv_1005_3324/TheoremOne.lean`: Section 3 (Part 2) — Theorem 1 (`theorem:maint`) for
  both packing and covering knapsack, plus the formalization-note counterexample for
  `\eqref{eq:convun}`.
- `Papers/arxiv_1005_3324/Chebyshev.lean`: Elementary finite-powerset Bernoulli expectation,
  variance, and Chebyshev hitting-set lemma supporting the sharpened `O(k^2 / ε)` exponent in
  Theorem 2.
- `Papers/arxiv_1005_3324/CostIndependent.lean`: Section 4 and Theorem 2 (`theorem:maintwo`),
  both via the deterministic Section 4 proof and via the Chebyshev hitting-set proof recovering
  the $k n^{O(k^2/\epsilon)}$ size bound, plus polyhedral approximation and joint non-degenerate
  witnesses.
- `Papers/arxiv_1005_3324.lean`: Root export module for `Papers.arxiv_1005_3324`.

## Formalization Notes

1. **Constraint typo in `\eqref{eq:convun}` (`main.tex:152`, `arXiv:1005.3324`)**: Equation
   `\eqref{eq:convun}` prints the homogenized branch constraint as $A y^g \le \lambda^g b^g$
   alongside $y^g = x^g + \lambda^g g$ and $b^g = b - A g$. Since $y^g$ already includes the
   shifted guess $\lambda^g g$, applying $A$ to $y^g$ rather than $x^g$ double-counts $A g$ (and
   for guesses with $\|g\|_1 < \gamma$, where $b^g = 0$, forces $A y^g \le 0$). On the 1-dimensional
   0-1 instance $A = (1), b = (1), c = (1), d = (1), \gamma = 1$, the optimal integral point
   $y = (1)$ is excluded by the literal printed constraint $A y^g \le \lambda^g b^g$, whereas it
   belongs to the corrected constraint $A x^g \le \lambda^g b^g$ (equivalently $A y^g \le \lambda^g b$
   for full guesses). This is witnessed formally by
   `Papers.arxiv_1005_3324.literal_eq_convun_excludes_optimal_integral_solution`.
2. **Minor typographical slips in surrounding prose (`arXiv:1005.3324`)**:
   - In Section 3 (`main.tex:144, 146`), the second polyhedron's constraint is written
     $A^1 x^2 \le b^2$ and $A^1 x^2 \le (1-\lambda)b^2$ where $A^2$ is intended; our
     `balasUnionTwo_eq_convexHull` uses distinct matrices $A_1, A_2$.
   - In Section 4 (`main.tex:173`), the inclusion $y \subset g^i$ is reversed from $g^i \subseteq y$
     (as multisets), and $(1 - k^2/\gamma) c(y) = (1 - k^2/\gamma) c(x)$ is an inequality `≥`
     justified directly from $c \cdot g^i \le c \cdot g_{\max} \le c \cdot x^* \le c \cdot y$.
3. **LP size exponent in Theorem 2 (`main.tex:87` vs. `main.tex:173`, `arXiv:1005.3324`)**:
   In Section 4 (`main.tex:173`), taking $\gamma = \max(k, \lceil k^2/\epsilon \rceil)$ for a
   $k$-tuple $(g^1, \dots, g^k)$ gives up to $(n+1)^{k \gamma} = (n+1)^{O(k^3/\epsilon)}$ branches
   (which is still polynomial in $n$ for fixed $k, \epsilon$; formalized in
   `theorem_maintwo_deterministic`). To also achieve the sharper $k n^{O(k^2/\epsilon)}$ size bound
   quoted in `main.tex:87`, `theorem_maintwo` combines the same cost-independent disjunctive LP with
   an elementary Chebyshev hitting-set lemma (`exists_chebyshev_hitting_subset`) using
   $\gamma = \max(1, \lceil 12 k / \min(1, \epsilon) \rceil)$, yielding
   $k \gamma = O(k^2 / \epsilon)$ and at most $(k + 2n + 1)(n + 1)^{k \gamma}$ inequalities.
4. **Generalities & tacit standing hypotheses**:
   - The paper restricts $A, b, d$ to be nonnegative and integral (with $d_i \in \mathbb{N} \cup
     \{+\infty\}$) and tacitly assumes nonnegative item profits/costs $c \ge 0$ (required for the
     rounding bounds and multiplicative $(1 \pm \epsilon)$ guarantees) as well as $\gamma > 0$ when
     dividing by $\gamma$. Our formalization allows arbitrary nonnegative real $(A, b, c)$ and
     arbitrary `d : Fin n → WithTop ℕ`, handles `k = 0`, and states Theorem 1 and Theorem 2 in
     three complementary forms: universal point-by-point rounding (`∀ y ∈ L', ∃ z ∈ P, ...`),
     unconditional `ENNReal` optimum inequalities (handling unbounded packing and infeasible
     covering instances without totalization artifacts), and real `IsGreatest` / `IsLeast`
     attainment statements whenever bounded/feasible.
   - Statements about polynomial-size extended LP relaxations are formalized via explicit matrix
     constructions satisfying `IsExtendedFormulation` and `extensionComplexity` bounds from
     `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`.
