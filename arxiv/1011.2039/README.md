# An algorithm for determining copositive matrices (`arXiv:1011.2039`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Simplicial base case `s = 0, t = 1` (`ValidSliceLists` & `decomposition_theorem`)**: Definition 2.1 (`yaoyong.tex:350–351`) states `m ≥ s + t ≥ 2`, while sign partitioning with zero entries (`yaoyong.tex:317`) and Algorithm 2 on `2 × 2` matrices (`yaoyong.tex:768`) use `s = 0, t = 1`. The Lean predicate `ValidSliceLists` requires `b ≠ []` (`t ≥ 1`) so both `s + t ≥ 2` and `s = 0, t = 1` are handled uniformly, and `decomposition_theorem` proves the convex-hull union identity unconditionally for `t ≥ 1` (`decomposition_interior_disjoint` carries `b' ≠ []` for interior disjointness when `t ≥ 2`).
- **Worst-case complexity product (`yaoyong.tex:778–796`)**: At `m = 2`, the final factor `C(2, 1) + 1 = 3` exceeds `2 ^ (2 - 1) = 2`, whereas for every `m ≥ 3` the termwise bound `C(m, ⌊m / 2⌋) + 1 ≤ 2 ^ (m - 1)` holds (`worstCaseBranching_le_two_pow_pred`), and absorbing `3 ≤ 2 ^ 2` yields the paper's true product inequality `∏_{m=2}^{n-2} (C(m, ⌊m / 2⌋) + 1) ≤ 2 ^ ((n - 2) * (n - 3) / 2 + 1)` (`worstCaseSubproblems_le_two_pow`) bounding the `3 × 3` subproblem frontier at level `t = n - 3` (`copomatrixFrontier_subproblem_card_le`; descending further from `3 × 3` to `1 × 1` adds two branching steps of factor `2`).

## Source & Attribution

- **Title**: *An algorithm for determining copositive matrices*
- **Author(s)**: Jia Xu, Yong Yao
- **Copyright**: Copyright © 2010 Jia Xu, Yong Yao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1011.2039 (`arXiv:1011.2039v2`, submitted 2010-11-09, updated 2011-08-14); also published in *Linear Algebra and its Applications*, 435 (2011), 2784–2792
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository provides a complete, unconditional Lean 4 formalization of `arXiv:1011.2039` (`yaoyong.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Section 1 (`Reduction.lean`)**: Block quadratic form expansion and Schur discriminant identity for real symmetric matrices, Fact 1 (nonnegative first-column entries), Lemma 1.1 (reduction of copositivity and strict copositivity to `α₁₁`, `A₂`, and `Wᵢᵀ B Wᵢ` over a simplicial subdivision of `T⁻`), positive diagonal sign-normalization (`A ↦ Â`), and the convex-hull decomposition `T̂⁻ = conv({e_{c₁},…,e_{cᵣ}} ∪ S⁻)` with simplicial subdivision lifting.
- **Section 2.2 (`PolytopeGeometry.lean`)**: Exact vertex sets, extreme points, and vertex counts `(s + 1) t` and `(k + 1)(m - k)` for `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ` and `Lₖ⁻` (Lemmas 2.1 and 2.2), affine dimension `s + t - 1` (Lemma 2.5), simpliciality iff `s = 0 ∨ t = 1` / `k = 0 ∨ k = m - 1` (Lemmas 2.3 and 2.4), and complete `Convex.IsFacet` classification of all `s + t + 1` facets proving that only the two facets deleting `a₁` or `b₁` omit `M_{a₁,b₁}` (Lemma 2.6).
- **Section 2.3 (`Subdivision.lean`)**: The Decomposition Theorem (Theorem 2.1) along the hyperplane `y_{a₁} = y_{b₁}` (for all `t ≥ 1`, with disjoint relative interiors `decomposition_interior_disjoint` when `t ≥ 2`), Algorithm 1 (`Vmatrix`) constructing a verified simplicial subdivision of `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`, the exact simplex count `Nat.choose (m - 1) k` for `Lₖ⁻` (Lemma 2.7), and the worked `6`-simplex subdivision of `L₂⁻` in `Δ₅` (Example 1).
- **Section 3 (`Copomatrix.lean`)**: The matrix projection operator `Proj(A)` (`projMatrices`), both the recursive decision procedures (`copomatrixDecide`, `strictCopomatrixDecide`) and the breadth-first frontier algorithm `COPOMATRIX` (`copomatrixBFS`), soundness and completeness theorems for both copositivity and strict copositivity, the worst-case singly-exponential subproblem bound `≤ 2 ^ ((n - 2) * (n - 3) / 2 + 1)`, and verified `3 × 3` non-PSD copositive and non-copositive witnesses.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1011_2039.lean` | Root export module re-exporting all formalization modules |
| `Papers/arxiv_1011_2039/Defs.lean` | Simplex vertices, edge midpoints, `T⁻`, `[[a],[b]]ₘ`, `Lₖ⁻`, block decomposition, sign normalization, and `IsSimplicialSubdivision` |
| `Papers/arxiv_1011_2039/Reduction.lean` | Block quadratic identity, Fact 1, Lemma 1.1, diagonal congruence invariance, and `T̂⁻` decomposition |
| `Papers/arxiv_1011_2039/PolytopeGeometry.lean` | Vertex characterizations, extreme points, affine dimension, simpliciality criteria, and `Convex.IsFacet` classification (Lemmas 2.1–2.6) |
| `Papers/arxiv_1011_2039/Subdivision.lean` | Decomposition Theorem (Theorem 2.1), `Vmatrix` subdivision algorithm, simplex count (Lemma 2.7), and Example 1 |
| `Papers/arxiv_1011_2039/Copomatrix.lean` | `Proj(A)` operator, `COPOMATRIX` algorithm, correctness theorems, complexity bound, and concrete verification witnesses |
