# New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. N. Zhelyabin, *New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero* (`arXiv:1007.2772v1`).

## Source & Attribution

- **Title**: *New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero*
- **Author(s)**: V. N. Zhelyabin
- **Copyright**: Copyright © 2010 V. N. Zhelyabin (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1007.2772 (`arXiv:1007.2772v1`); arXiv math.RA (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, superalgebra constructions ($B^{(+)s}$, $J(\Gamma, D)$, $J(\Gamma, \{\,,\})$, $JS(\Gamma, D)$, $CK(\Gamma, D)$, $J(A, \Delta)$, and $GCK(A, \Delta)$), intermediate propositions (`Proposition 1`–`Proposition 5`), corollaries (`Corollary 1`), and main theorems (`Theorem 1` and `Theorem 2`) of `arXiv:1007.2772v1`, with zero `sorry`s.

## Formalization Notes

None.

## Module Overview

- **[`Papers/arxiv-1007.2772.lean`](Papers/arxiv_1007_2772/)**: Top-level export module re-exporting all formalizations for `arXiv:1007.2772v1`.
- **[`Papers/arxiv_1007_2772/JordanSuperalgebra.lean`](Papers/arxiv_1007_2772/JordanSuperalgebra.lean)**: $\mathbb{Z}_2$-graded superalgebras, the non-associative associator, defining Jordan superalgebra operator identities ((1)–(3)), the middle-product associator identity ((4)), unitality, graded morphisms and subsuperalgebras, the supersymmetrized associative superalgebra $B^{(+)s}$, and speciality.
- **[`Papers/arxiv_1007_2772/VectorJordan.lean`](Papers/arxiv_1007_2772/VectorJordan.lean)**: The Jordan superalgebra of vector type $J(\Gamma, D) = \Gamma \oplus \overline{\Gamma}$, the King–McCrimmon differential simplicity criterion, the checkerboard $2 \times 2$ endomorphism matrix superalgebra $M_2^{1,1}(\mathrm{End}\,\Gamma)$, and McCrimmon's speciality embedding into $M_2^{1,1}(\mathrm{End}\,\Gamma)^{(+)s}$.
- **[`Papers/arxiv_1007_2772/KantorDouble.lean`](Papers/arxiv_1007_2772/KantorDouble.lean)**: The Kantor double $J(\Gamma, \{\,,\}) = \Gamma \oplus \Gamma x$, its $\mathbb{Z}_2$-grading $J_0 = \Gamma_0 \oplus \Gamma_1 x$, $J_1 = \Gamma_1 \oplus \Gamma_0 x$, the King–McCrimmon Jordan bracket relations ((5)–(7)), and necessity of those relations.
- **[`Papers/arxiv_1007_2772/KantorDoubleBracket.lean`](Papers/arxiv_1007_2772/KantorDoubleBracket.lean)**: Sufficiency of the King–McCrimmon Jordan bracket relations ((5)–(7)) for $J(\Gamma, \{\,,\})$ to be a Jordan superalgebra, the full equivalence, and specialization to $J(\Gamma, D)$ via $\{a, b\} = D(a)b - aD(b)$.
- **[`Papers/arxiv_1007_2772/CurveAlgebra.lean`](Papers/arxiv_1007_2772/CurveAlgebra.lean)**: The affine curve coordinate algebra $\Gamma = F[x, y]/(x^2 + y^4 - 1)$, its derivation $D = 2y^3 \frac{\partial}{\partial x} - x \frac{\partial}{\partial y}$, the decomposition $\Gamma \simeq_F F[y] \oplus x F[y]$, the $D$-invariant subalgebra $A = F\langle 1, y^2, xy \rangle \simeq_F F[y^2] \oplus xy F[y^2]$, and differential simplicity of $(\Gamma, D)$ (`Proposition 1`) and $(A, D)$ (`Proposition 2`).
- **[`Papers/arxiv_1007_2772/OddCurveModule.lean`](Papers/arxiv_1007_2772/OddCurveModule.lean)**: The odd $A$-submodule $M = xA + yA \subseteq \Gamma$ with $M^2 \subseteq A$, its dual-basis finite projectivity and non-cyclicity over $A$ (`Proposition 3`), the derivation set $\Delta = \{D_{11}, D_{12}, D_{22}\} = \{(1 - y^4)D, xyD, y^2 D\}$, $\Delta$-simplicity of $A$ (`Proposition 4`), and unit generation $A = A D_{11}(A) + A D_{12}(A) + A D_{22}(A)$.
- **[`Papers/arxiv_1007_2772/SuperalgebraJS.lean`](Papers/arxiv_1007_2772/SuperalgebraJS.lean)**: The Cantarini–Kac Jordan superalgebra $JS(\Gamma, D)$, its differential simplicity criterion, its non-unitality (`Proposition 5`), and a concrete simple witness over $\mathbb{Q}$ on $\mathbb{Q}[X][\xi]/(\xi^2)$.
- **[`Papers/arxiv_1007_2772/VectorSubalgebra.lean`](Papers/arxiv_1007_2772/VectorSubalgebra.lean)**: The subsuperalgebra $J(A, \Delta) = A + \overline{M} \subseteq J(\Gamma, D)$, its odd multiplication table realizing equation (8), simplicity, non-cyclicity of $\overline{M}$ over $A$, non-isomorphism with any $J(\Gamma_0, D_0)$ (`Theorem 1`), non-isomorphism with any $JS(\Gamma_0, D_0)$ (`Corollary 1`), and an intended-domain witness over $\mathbb{Q}$.
- **[`Papers/arxiv_1007_2772/ChengKac.lean`](Papers/arxiv_1007_2772/ChengKac.lean)**: The Cheng–Kac Jordan superalgebra $CK(\Gamma, D)$, its $D$-simplicity criterion, the generalized Cheng–Kac subsuperalgebra $GCK(A, \Delta) \subseteq CK(\Gamma, D)$, unitality and simplicity of $GCK(A, \Delta)$ over any field of characteristic zero (`Theorem 2`), and an intended-domain witness over $\mathbb{Q}$.
