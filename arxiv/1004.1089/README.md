# Smarandache's Cevian Triangle Theorem in the Einstein Relativistic Velocity Model (`arXiv:1004.1089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cătălin Barbu, *"Smarandache's Cevian Triangle Theorem in The Einstein Relativistic Velocity Model of Hyperbolic Geometry"* (`arXiv:1004.1089v1`, 2010; *Progress in Physics* 2010, vol. 3).

## Formalization Notes

The notes below record minor typographical and exposition discrepancies observed in the compiled LaTeX source (`main.tex`, `arXiv:1004.1089v1`) during formalization:

1. **Gyrovector-space axiom `(G6)` scalar repetition (Section 1, `main.tex`, line 174)**:
   Axiom `(G6)` is printed as $\mathrm{gyr}[r_1 \otimes \mathbf{v}, r_1 \otimes \mathbf{v}] = 1$ with a repeated scalar $r_1$, rather than two arbitrary scalars $r_1, r_2 \in \mathbb{R}$ ($\mathrm{gyr}[r_1 \otimes \mathbf{v}, r_2 \otimes \mathbf{v}] = I$; see Ungar 2008, Definition 6.2). Because the formalization works directly in the concrete Einstein ball model $B_V(0, s)$ (`PaperLib.Geometry.HyperbolicGyrovector.EinsteinGyrovector`), this typographical repetition in the introductory axiom list does not enter any formalized statement.

2. **Nested subscript notation for gamma-scaled gyrolength (Section 2, `main.tex`, lines 270–402)**:
   Throughout Section 2, the product $\gamma_{(-X)\oplus_s Y}\|(-X)\oplus_s Y\|$ is typeset using the nested subscript `\gamma_{_{\left\vert XY\right\vert }\left\vert XY\right\vert }`. In Lean, `Papers.arxiv_1004_1089.gyroLength` defines this quantity explicitly as `EinsteinBall.gammaFactor s (EinsteinBall.einsteinAdd s (-X) Y) * ‖EinsteinBall.einsteinAdd s (-X) Y‖`.

3. **Swapped theorem labels and implicit non-degeneracy hypotheses in Section 2 (`main.tex`, lines 266–325)**:
   - In the proof of Theorem 3, line 286 cites "theorem 2" when deriving Equation `(1)` (which applies Section 1's Theorem 1, the Hyperbolic Theorem of Ceva), while lines 296, 306, and 316 cite "theorem 1" when deriving Equations `(2)`–`(4)` (which apply Section 1's Theorem 2, the Hyperbolic Theorem of Menelaus).
   - Theorem 3 leaves implicit the non-degeneracy assumptions needed for the cevian configuration and all denominators in Equations `(1)`–`(9)` to be well-defined and non-zero: $s > 0$, $A, B, C, P, A_1, B_1, C_1 \in B_V(0, s)$, $A, B, C$ non-gyrocollinear, and $P$ lying in the gyroplane $\mathrm{aff}\{A, B, C\}$ off the side gyrolines $AB, BC, CA$. `Papers.arxiv_1004_1089.IsCevianGyrotriangle` makes these conditions explicit.

4. **Reference to an omitted figure (Section 2, `main.tex`, line 286)**:
   Line 286 contains the parenthetical `(see Figure)`, although no figure file is included in `arXiv:1004.1089v1`. The geometric incidence conditions of the cevian gyrotriangle configuration are captured directly by `IsCevianGyrotriangle`.

## Source & Attribution

- **Title**: Smarandache's Cevian Triangle Theorem in The Einstein Relativistic Velocity Model of Hyperbolic Geometry
- **Author**: Cătălin Barbu (Catalin Barbu)
- **Copyright**: Copyright © 2010 Cătălin Barbu, retained under the Creative Commons Attribution 3.0 Unported license.
- **Source**: <https://arxiv.org/abs/1004.1089> (`arXiv:1004.1089v1`, submitted 2010-04-06; published in *Progress in Physics* 2010, vol. 3)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`, <https://creativecommons.org/licenses/by/3.0/>; legal code at <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Sections 5 and 6 of the CC BY 3.0 legal code at <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1004_1089.lean`, `Papers/arxiv_1004_1089/Basic.lean`, `Papers/arxiv_1004_1089/Main.lean`) and accompanying documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Formalization Summary

All definitions, intermediate algebraic identities `(1)`–`(9)`, and the main theorem (**Theorem 3**) of `arXiv:1004.1089v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over an arbitrary real inner product space `V` and speed parameter `s > 0`:

- **`Papers/arxiv_1004_1089.lean`**: Root export module re-exporting `Basic` and `Main`.
- **`Papers/arxiv_1004_1089/Basic.lean`**:
  - `Papers.arxiv_1004_1089.gyroLength`: the gamma-scaled Einstein gyrolength $\gamma_{(-X)\oplus_s Y}\|(-X)\oplus_s Y\|$, with symmetry (`gyroLength_comm`) and strict positivity (`gyroLength_pos`) on distinct points of $B_V(0, s)$.
  - `Papers.arxiv_1004_1089.IsCevianGyrotriangle`: predicate expressing that $A_1 B_1 C_1$ is the cevian gyrotriangle of a gyropoint $P$ with respect to a non-degenerate gyrotriangle $ABC$ in $B_V(0, s)$, together with cyclic rotation invariance (`IsCevianGyrotriangle.rotate`) and affine incidence lemmas.
- **`Papers/arxiv_1004_1089/Main.lean`**:
  - `Papers.arxiv_1004_1089.ceva_relation`: Hyperbolic Ceva identity (Equation `(1)`).
  - `Papers.arxiv_1004_1089.menelaus_relation_AA1B`, `menelaus_relation_BB1C`, `menelaus_relation_CC1A`: Hyperbolic Menelaus identities on sub-gyrotriangles $AA_1B$, $BB_1C$, and $CC_1A$ (Equations `(2)`–`(4)`).
  - `Papers.arxiv_1004_1089.cevian_ratio_PA`, `cevian_ratio_PB`, `cevian_ratio_PC`: Individual cevian-segment ratios along $AP$, $BP$, and $CP$ (Equations `(5)`–`(7)`).
  - `Papers.arxiv_1004_1089.cevian_ratio_prod_unreduced`, `cevian_side_prod_eq_one`: Product factorization and unit cyclic side ratio (Equations `(8)`–`(9)`).
  - `Papers.arxiv_1004_1089.smarandache_cevian_triangle_einstein`: **Theorem 3** (Smarandache's Cevian Triangle Theorem in the Einstein relativistic velocity model).
  - `Papers.arxiv_1004_1089.exists_cevian_gyrotriangle_witness`: Concrete planar witness in `EuclideanSpace ℝ (Fin 2)` ($s = 1$) demonstrating joint satisfiability of `IsCevianGyrotriangle`.

## Shared Library Background

The underlying Einstein relativistic velocity gyrovector space $B_V(0, s)$, Lorentz gamma factor $\gamma_v$, Einstein addition $\oplus_s$, Einstein scalar multiplication $\otimes_s$, gyroline equivalence with Euclidean affine chords, and the hyperbolic theorems of Ceva and Menelaus (Ungar 2008, pp. 461–463) are formalized in `PaperLib.Geometry.HyperbolicGyrovector.EinsteinGyrovector` (`EinsteinBall.hyperbolic_ceva`, `EinsteinBall.hyperbolic_menelaus`) on top of `TauCeti.KleinBall`.
