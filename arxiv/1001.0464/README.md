# Formalization of "Holant Problems for Regular Graphs with Complex Edge Functions"

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Michael Kowalczyk and Jin-Yi Cai, *"Holant Problems
for Regular Graphs with Complex Edge Functions"* (`arXiv:1001.0464v3`, STACS 2010), establishing the
full complexity dichotomy for complex-valued symmetric edge signatures `[a, 1, b]` on general and
planar 3-regular multigraphs (`Hol(a, b)` and planar `Hol_Pl(a, b)`).

All definitions, polynomial-time algorithms (including FKT / Pfaffian holographic evaluation on
planar graphs and mod-4 quadratic Gauss-sum elimination), `#P`-hardness reductions (via planar
vertex cover, polynomial interpolation, unary and binary recursive gadgets, and circulant chains),
and the main complexity dichotomies are proved unconditionally under standard Lean axioms, with zero
`sorry`, `admit`, `native_decide`, or additional axioms.

## Source & Attribution

- **Title**: *Holant Problems for Regular Graphs with Complex Edge Functions*
- **Author(s)**: Michael Kowalczyk, Jin-Yi Cai
- **Copyright**: Copyright © 2010 Michael Kowalczyk, Jin-Yi Cai (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.0464v3 (`arXiv:1001.0464v3`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### `Lemma abEqual` (`Kowalczyk.tex:1397-1402`, `arXiv:1001.0464`): Intermediate Mathematica Claim and Repaired Proof

In the proof of `Lemma abEqual` (`Kowalczyk.tex:1400-1402`, `arXiv:1001.0464`), the preprint states
that for `a = b`, reducing the `3 × 3` symmetric Gadget 4 recurrence matrix yields the `2 × 2`
matrix `M4Sym a = [[a(a² + 1), 2a], [2a², a² + 1]]` and asserts via a Mathematica `Resolve` command
(`Kowalczyk.tex:1401`) that for all non-real `a ∉ ℝ ∪ {±i}` the condition
`tr(M) * |det(M)| = conj(tr(M)) * det(M)` has no solutions (so its eigenvalues always have distinct
norms).

This intermediate claim at `Kowalczyk.tex:1401` is false for certain non-real values of `a` (for
example, whenever `(a + 1/a)² / (a + 1/a - 2) ∈ (0, 4)`), and moreover at specific non-real values
the eigenvalue ratio of `M4Sym a` is actually a 4th root of unity. Both phenomena are formally
witnessed under standard Lean axioms in `Papers/arxiv-1001.0464/RealCaseAlgebra.lean`:

- `Papers.arxiv_1001_0464.abEqual_mathematica_claim_counterexample`: exhibits
  `a = 1/2 + (√15 / 2) i ∉ ℝ ∪ {±i}` satisfying `M.trace * ‖M.det‖ = conj M.trace * M.det` and
  `‖α‖ = ‖β‖` for all eigenvalues `α, β` of `M4Sym a`.
- `Papers.arxiv_1001_0464.abEqual_gadget4_root_of_unity_counterexample`: exhibits
  `a ∈ ℂ \ (ℝ ∪ {±i})` (a root of `a² - (1 + i√3) a + 1 = 0`) satisfying
  `M.trace * ‖M.det‖ = conj M.trace * M.det` and `α⁴ = β⁴` for all eigenvalues `α, β` of `M4Sym a`.

The statement of `Lemma abEqual` itself (`Kowalczyk.tex:1397-1399`)—that `#[a, 1, a] | [1, 0, 0, 1]`
is `#P`-hard for all `a ∈ ℂ \ {0, ±1, ±i}`—is completely true. We prove it unconditionally in
`Papers/arxiv-1001.0464/CirculantInterp.lean` (`Papers.arxiv_1001_0464.lemma_abEqual`) by
replacing Gadget 4 with a reference ring (`CirculantRing.lean`) and symmetric circulant binary chain
interpolation built from Gadgets 10 and 11 (`abEqual_repaired_circulant_gadget`): when `Re(a) ≠ 0`,
`M11 a a` has nonzero eigenvalues of distinct norm and does not fix `![a, 1]` as an eigenvector;
when `Re(a) = 0` and `a ∉ {0, ±i}`, `M10 a a` satisfies the same criteria. All downstream results
(`lemma_planar_curve_dichotomy`, `theorem_dichotomy_XY`, `theorem_main_intro`) follow
unconditionally.

### Complexity Model and Planar Graph Encoding

- **Complexity model (`BSS.lean`, `BSSTrans.lean`, `BSSAlgo.lean`)**: Complex-valued Holant
  functions `α → ℂ` are formalized over polynomial-time algebraic RAM / Blum–Shub–Smale oracle
  machines (`BSSPolyTime ℂ`, `BSSOracleReducible ℂ`), connecting directly to `CslibFrontier`'s
  canonical multi-tape Turing machine polynomial-time model (`ComputableInPolyTime`) and `#P`
  completeness (`SharpPComplete` via `PlanarVC.lean`, where `#3SAT` reduces parsimoniously to planar
  3-regular `#VC`, i.e., `Hol_Pl(0, 1)`).
- **Planar 3-regular multigraphs (`HolantDefs.lean`)**: Graphs use `Cslib.Complexity.Graph` and
  planar embeddings are certified by `Cslib.Complexity.Graph.RotationCertificate` with
  `verifyGenusZero G c = true` (`IsPlaneReg3`). Non-vacuity on `K₄` and across all complexity
  regimes is verified in `Main.lean` (`k4_nonvacuity`, `hol3_regimes_nonvacuous`).

## Module Structure

- **Algebraic & Complexity Foundations**:
  - `BSS.lean`, `BSSTrans.lean`, `BSSAlgo.lean`, `BSSInterp.lean`, `BSSSelectPoly.lean`,
    `BSSSelect.lean` — BSS oracle machines, transitivity, Vandermonde interpolation, and
    polynomial-time complex evaluation combinators.
  - `HolantDefs.lean` — 3-regular multigraphs, planar rotation certificates, `hol3` / `hol3Plane`,
    Valiant holographic transformations, and `lemma_transform`.
  - `AlgebraicLemmas.lean` — `lemma_linAlg`, `lemma_starterCriterion`, `lemma_relaxedUnary`,
    `lemma_relaxedBinary`, `IsEigenvalueShiftedPair`, `lemma_eigenvalueShift`, `corollary_ESP`, and
    the `(X, Y) ↔ (X, Z)` coordinate change.
- **Planar `#VC` Hardness & Gadget Interpolation**:
  - `PlanarSurgery.lean`, `PlanarFaces.lean`, `PlanarTriangle.lean`, `PlanarPartition.lean`,
    `PlanarVCGrid.lean`, `PlanarVC.lean` — planar genus-zero surgery and `#P`-hardness of
    `hol3Plane 0 1` (`#VC` on planar 3-regular multigraphs).
  - `GadgetAlgebra.lean`, `RealCaseAlgebra.lean` — recurrence matrices `M4`–`M16`, complex
    eigenvalue separation (`lemma_condition0`, `lemma_condition2`, `lemma_condition3`,
    `lemma_condition4Part1`, `lemma_condition4Part2`), kernel-verified `List ℤ` Bézout exhaustion
    for `Theorem realCase`, `abEqual` counterexamples, and repaired circulant algebra.
  - `GadgetsUnary.lean`, `GadgetsSubst.lean`, `GadgetsSubstEval.lean`, `GadgetsSubdiv.lean`,
    `GadgetsSubdivEval.lean`, `GadgetsBinary.lean`, `GadgetsBinaryEngine.lean`,
    `GadgetsBinarySteps.lean` — concrete planar unary and binary gadget constructions and exact
    matrix multiplication laws.
  - `InterpolationCore.lean`, `Interpolation.lean`, `CirculantRing.lean`, `CirculantInterp.lean` —
    `lemma_mainLemma`, `lemma_mainLemma2`, `theorem_mainBinary`, `lemma_unaryConstruction`,
    `theorem_mainUnary`, and `lemma_abEqual`.
- **Tractable Algorithms (FKT & Mod-4 Quadratic Gauss Sums)**:
  - `Pfaffian.lean`, `FKTPfaffian.lean`, `FKTKasteleynCore.lean`, `FKTKasteleynEuler.lean`,
    `FKTKasteleyn.lean`, `FKTExpand.lean`, `FKTOrient.lean`, `FKTHadamard.lean`, `FKT.lean` —
    skew-symmetric Pfaffians, Schur-complement evaluation, Kasteleyn orientation and sign theorem,
    Fisher triangle expansion, Hadamard holographic reduction, and `hol3Plane_diag_polyTime`.
  - `TractableGaussCore.lean`, `TractableGauss.lean`, `Tractable.lean` — constant-width `ℤ/4ℤ`
    Boolean quadratic Gauss-sum elimination, BFS 2-coloring for `Hol(0, 0)`, Category 1–4
    algorithms, `corollary_neatLittleTrick`, `theorem_tractable_general`, and
    `theorem_tractable_planar`.
- **Main Assembly**:
  - `Main.lean` — `theorem_realCase`, `theorem_complexHard`, `lemma_planar_curve_dichotomy`,
    `theorem_dichotomy_XY`, `theorem_main_intro`, and concrete non-vacuity witnesses.
  - `Papers/arxiv-1001.0464.lean` — root exporter.

## Claim-by-Claim Fidelity Table

| Paper Claim | Lean Declaration | Carrier & Setup Fidelity | Hypotheses & Conclusions Fidelity | Proof Fidelity | Axioms & Scope | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem `thm:main-intro` (`Kowalczyk.tex:167-190`) | `theorem_main_intro` | Exact `a, b : ℂ`, `X = a * b`, `Z = ((a³ + b³) / 2)²`, `hol3 a b` on 3-regular multigraphs and `hol3Plane a b` on genus-zero planar 3-regular multigraphs. | Exact match for all four general tractable cases, the planar curve `X³ = Z`, and `#P`-hardness everywhere else in both general and planar settings. | Follows the paper's coordinate change `(X, Y) ↔ (X, Z)` from `theorem_dichotomy_XY` via `coordinate_change_XZ`. | Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). | Non-vacuity verified by `k4_nonvacuity` and `hol3_regimes_nonvacuous`. |
| Lemma `linAlg` (`Kowalczyk.tex:455-468`) | `lemma_linAlg` (`lemma_linAlg_indices`) | Exact `M : Matrix (Fin 3) (Fin 3) ℂ`, `s : Fin 3 → ℂ`, `F : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ`, and `rowSpace` via `Submodule ℂ (Fin 3 → ℂ)`. | Exact nonsingularity, non-eigenvector-of-`M^k`, rank-2, and trivial-intersection hypotheses yielding a size-`n` pairwise linearly independent subset in `≤ n³ + 1` steps. | Direct formalization of the paper's pigeonhole argument over 1D subspaces of `ℂ²` and `⨅ i, rowSpace (F i) = ⊥`. | Standard Lean axioms only. | Also exports index-set form `lemma_linAlg_indices` for gadget construction. |
| Lemma `mainLemma` (`Kowalczyk.tex:510-526`) | `lemma_mainLemma`, `lemma_mainLemma_planar` | Exact labeled 3-regular multigraphs (`LabeledReg3Grid`) and planar certified pairs (`IsPlaneLabeledReg3Grid`) with binary recursive step `RawBinaryStep` and finishers. | Exact nonsingularity, non-eigenvector, rank-2, and trivial-intersection hypotheses concluding BSS oracle reducibility for arbitrary unary signature `[x, y]`. | Direct formalization of Vandermonde polynomial interpolation over `n + 1` pairwise linearly independent unary gadgets (`BSSInterp`, `BSSSelect`). | Standard Lean axioms only. | Proved for both general and planar certified graphs, with tagged variants `*_tags`. |
| Lemma `mainLemma2` (`Kowalczyk.tex:638-650`) | `lemma_mainLemma2`, `lemma_mainLemma2_planar` | Exact `[a, 1, b]` edge signature (`edgeSig a b`) and `[0, 1, 1]` vertex-cover target (`hol3 0 1` / `hol3Plane 0 1`). | Exact hypotheses `a * b ≠ 1` and `(a, b) ≠ (0, 0)`, reducing `hol3 0 1` (and `hol3Plane 0 1`) given arbitrary unary signature oracle reducibility. | Direct formalization of Gadgets 1, 2, and 3 (`Kowalczyk.tex:652-692`, `figs/gadget{1,2,3}.ps`) across all three regimes `ab = 0`, `ab = -1`, `ab ∉ {0, ±1}`. | Standard Lean axioms only. | Realizes all three gadgets explicitly on planar certified graphs. |
| Theorem `mainBinary` (`Kowalczyk.tex:712-725`) | `theorem_mainBinary`, `theorem_mainBinary_planar` | Exact valid symmetric planar binary recursive step `RawBinaryStep` with `3 × 3` recurrence matrix `binaryStepMat a b S` and starter `[a, 1, b]ᵀ`. | Exact hypotheses `ab ≠ 1`, `a³ ≠ b³`, nonsingular `M`, eigenvalue ratio not a root of unity, and starter non-orthogonal to row eigenvectors; concludes `#P`-hardness. | Direct formalization using Gadgets 4 and 5 (`finisher_triple_ab_eq_zero`, `finisher_triple_ab_ne_zero`), `not_colEigenvector_pow_of_eigenvalue_ratio`, `lemma_mainLemma`, `lemma_mainLemma2`, and planar `#VC` hardness. | Standard Lean axioms only. | Proved unconditionally for both planar and general 3-regular multigraphs. |
| Lemma `unaryConstruction` (`Kowalczyk.tex:829-836`) | `lemma_unaryConstruction`, `lemma_unaryConstruction_planar` | Exact valid planar unary recursive step `RawUnaryStep` with `2 × 2` recurrence matrix `unaryStepMat a b S` and unary starter `RawUnaryGadget`. | Exact nonsingularity, non-root-of-unity eigenvalue ratio, and non-eigenvector starter hypotheses concluding BSS oracle reducibility for arbitrary unary `[x, y]`. | Direct formalization iterating `stackUnaryStep` and applying Vandermonde interpolation on pairwise linearly independent `2`-vectors. | Standard Lean axioms only. | Proved for both general and planar certified graphs. |
| Theorem `mainUnary` (`Kowalczyk.tex:844-851`) | `theorem_mainUnary`, `theorem_mainUnary_planar`, `theorem_mainUnary_sharpPHard`, `theorem_mainUnary_planar_sharpPHard` | Exact valid planar unary step `RawUnaryStep` and `2 × 2` matrix `unaryStepMat a b S` with `[a, 1, b]` signatures. | Exact hypotheses `ab ≠ 1`, `a³ ≠ b³`, nonsingular `M`, and non-root-of-unity eigenvalue ratio; concludes arbitrary unary interpolation and `#P`-hardness. | Direct formalization using starters `F s`, `F M₄ s`, `F M₆ s` (`starterFs`, `starterFM4s`, `starterFM6s`) to obtain a non-eigenvector starter for `M`, then `lemma_unaryConstruction` and `lemma_mainLemma2`. | Standard Lean axioms only. | Also provides `*_of_distinctNorm` wrappers for distinct-norm eigenvalues. |
| Lemma `transform` (`Kowalczyk.tex:935-943`) | `lemma_transform` | Exact 3-regular multigraph `G` (`IsReg3Graph G`) and bivariate polynomial `P : MvPolynomial (Fin 2) ℂ`. | Exact conclusion: there exists `P` depending only on `G` such that `hol3 a b G = MvPolynomial.eval ![a * b, a³ + b³] P` for all `a, b : ℂ`. | Direct formalization via bipartite orientation of the 3-regular multigraph and `Z₃`-invariance of monomials `a^i b^j` with `i ≡ j (mod 3)`. | Standard Lean axioms only. | Yields `hol3_eq_of_XY_eq` and `hol3Plane_eq_of_XY_eq`. |
| Corollary `neatLittleTrick` (`Kowalczyk.tex:974-977`) | `corollary_neatLittleTrick` | Exact `a, b : ℂ` with `X = a * b = -1` and `Y = a³ + b³ ∈ {0, 2i, -2i}`, concluding `BSSPolyTime ℂ encGraph (hol3 a b)`. | Exact match of hypotheses and polynomial-time conclusion for all three `(X, Y)` points. | Reduces via `lemma_transform` to `(1, -1)`, `(i, i)`, and `(-i, -i)` and evaluates each in polynomial time via constant-width mod-4 Boolean quadratic Gauss-sum elimination (`TractableGaussCore`, `TractableGauss`). | Standard Lean axioms only. | Fully constructive polynomial-time algorithm without black-box affine-signature axioms. |
| Theorem `tractable` (`Kowalczyk.tex:995-1004`) | `theorem_tractable_general`, `theorem_tractable_planar` | Exact Categories 1–3 (`X = 1`, `X = Y = 0`, `X = -1 ∧ Y ∈ {0, ±2i}`) for `hol3 a b`, plus Category 4 (`4 X³ = Y²`) for planar `hol3Plane a b`. | Exact match of all four tractability conditions and `BSSPolyTime` conclusions on general and planar 3-regular multigraphs. | Proves Category 1 directly (`(a + b)^|V|` up to degenerate scaling), Category 2 by polynomial-time BFS 2-coloring, Category 3 by `corollary_neatLittleTrick`, and Category 4 via Hadamard transformation, Fisher expansion, Kasteleyn orientation, and Schur-complement Pfaffian evaluation (`FKT.lean`). | Standard Lean axioms only. | Complete end-to-end constructive FKT implementation in `FKT*.lean` and `Pfaffian.lean`. |
| Lemma `relaxedUnary` (`Kowalczyk.tex:1054-1059`) | `lemma_relaxedUnary` | Exact monic quadratic `x² + B x + C` over `ℂ` (`B, C : ℂ`). | Exact hypothesis that all roots have equal norm; exact conclusions `B * ‖C‖ = conj B * C` and `B² * conj C = conj B² * C`. | Direct algebraic proof via Vieta's formulas and complex conjugation. | Standard Lean axioms only. | Used via contrapositive in `hasDistinctNormNonzeroEigs_of_norm_ne` and `*_of_conj_ne`. |
| Lemma `relaxedBinary` (`Kowalczyk.tex:1064-1067`) | `lemma_relaxedBinary` | Exact monic cubic `x³ + B x² + C x + D` over `ℂ` (`B, C, D : ℂ`). | Exact hypothesis that all roots have equal norm; exact conclusions `C * ‖C‖² = conj B³ * D` (and `B³ * D = C³` for real coefficients). | Direct algebraic proof via Vieta's formulas and `‖α‖ = ‖β‖ = ‖γ‖`. | Standard Lean axioms only. | Drives `hasDistinctNormNonzeroEigs3_of_real_charpoly` for `Theorem realCase`. |
| Definition (Eigenvalue Shifted Pair) (`Kowalczyk.tex:1078-1082`) | `IsEigenvalueShiftedPair` | Exact structure on `M, M' : Matrix (Fin n) (Fin n) ℂ` and `δ : ℂ`. | Exact fields: `det M ≠ 0`, `det M' ≠ 0`, `δ ≠ 0`, `M' = M + δ • 1`, and distinct eigenvalues (`M.charpoly.roots.Nodup`). | Definitional `@[ext]` structure. | Standard Lean axioms only. | Instantiated for `(M10, M11)` in `lemma_condition0` and `(M13, M14)` in `lemma_condition4Part1`. |
| Lemma `eigenvalueShift` (`Kowalczyk.tex:1091-1097`) | `lemma_eigenvalueShift` | Exact complex scalars `α, β, δ : ℂ`. | Exact hypotheses `‖α‖ = ‖β‖`, `α ≠ β`, `δ ≠ 0`, `‖α + δ‖ = ‖β + δ‖`; exact conclusion `∃ r s : ℝ, α + β = r * δ ∧ α * β = s * δ²`. | Direct algebraic proof normalizing by `δ` to show `Re(α / δ) = Re(β / δ)` and `Im(α / δ) = -Im(β / δ)`. | Standard Lean axioms only. | Used directly in `corollary_ESP`. |
| Corollary `ESP` (`Kowalczyk.tex:1116-1121`) | `corollary_ESP` | Exact `2 × 2` Eigenvalue Shifted Pair `IsEigenvalueShiftedPair M M' δ`. | Exact hypotheses that eigenvalues of `M` have equal norm and eigenvalues of `M'` have equal norm; exact conclusion `∃ r s : ℝ, M.trace = r * δ ∧ M.det = s * δ²`. | Direct proof factoring `M.charpoly` and `M'.charpoly` over `ℂ` and applying `lemma_eigenvalueShift`. | Standard Lean axioms only. | Drives `lemma_condition0` and `lemma_condition4Part1`. |
| Lemma `condition0` (`Kowalczyk.tex:1133-1138`) | `lemma_condition0` | Exact `M10 a b` and `M11 a b` (`GadgetAlgebra.lean`), with `X = ab`, `Y = a³ + b³`. | Exact hypotheses `X ≠ ±1`, `X² + X + Y ≠ 0`, `4 (X - 1)² (X + 1) ≠ (Y + 2)²`, and `(X, Y) ∉ ℝ²`; concludes `HasDistinctNormNonzeroEigs` for `M10` or `M11`. | Direct proof verifying `IsEigenvalueShiftedPair (M10 a b) (M11 a b) (X - 1)` and applying `corollary_ESP`. | Standard Lean axioms only. | Paired with planar unary gadgets `stepU10` and `stepU11`. |
| Lemma `starterCriterion` (`Kowalczyk.tex:1194-1196`) | `lemma_starterCriterion` | Exact `M : Matrix (Fin n) (Fin n) ℂ`, `s : Fin n → ℂ`, and `krylovMatrix M s`. | Exact hypothesis `(krylovMatrix M s).det ≠ 0`; exact conclusion that `s` is not orthogonal to any nonzero row eigenvector `v` of `M`. | Direct proof showing `v ᵥ* M = μ • v` and `v ⬝ᵥ s = 0` imply `v ᵥ* krylovMatrix M s = 0`, contradicting nonzero determinant. | Standard Lean axioms only. | Applied to `M4`, `M7`, `M8`, `M9` in `theorem_realCase_planar`. |
| Theorem `realCase` (`Kowalczyk.tex:1201-1205`) | `theorem_realCase`, `theorem_realCase_planar` | Exact `a, b : ℂ` with real `X = ab`, real `Y = a³ + b³`, binary Gadgets 4, 7, 8, 9 (`stepM4`, `stepM7`, `stepM8`, `stepM9`), and unary Gadget 13 (`stepU13`). | Exact hypotheses `X, Y ∈ ℝ`, `X ≠ 1`, `4 X³ ≠ Y²`, `(X, Y) ≠ (-1, 0)`; concludes `#P`-hardness of `hol3Plane a b` and `hol3 a b`. | Kernel-verified `List ℤ` polynomial factorization and Bézout certificate exhaustion (`realCase_gadget_exhaustion`) covering every real point, plus `M13` at `(X, Y) = (0, -1)`. | Standard Lean axioms only. | Replaces the paper's external Mathematica `Resolve` check with kernel-verified Bézout identities. |
| Lemma `condition2` (`Kowalczyk.tex:1264-1267`) | `lemma_condition2` | Exact `M12 a b` (`GadgetAlgebra.lean`, realized by planar `stepU12`). | Exact hypotheses `X² + X + Y = 0` and `X.im ≠ 0`; concludes `HasDistinctNormNonzeroEigs (M12 a b)`. | Direct proof showing `(1 - X) * det(M12) = tr(M12)²` with `det(M12) ≠ 0`, applying `lemma_relaxedUnary`. | Standard Lean axioms only. | Used in `theorem_complexHard_planar`. |
| Lemma `condition3` (`Kowalczyk.tex:1285-1289`) | `lemma_condition3` | Exact `M11 a b` and `M13 a b` (realized by planar `stepU11` and `stepU13`). | Exact hypotheses `X = -1`, `Y ≠ ±2i`, `Y.im ≠ 0`; concludes `HasDistinctNormNonzeroEigs` for `M11` or `M13`. | Direct proof splitting on `‖Y‖ = 2` (handled by `M13`) vs `‖Y‖ ≠ 2` (handled by `M11`) via `lemma_relaxedUnary`. | Standard Lean axioms only. | Used in `theorem_complexHard_planar`. |
| Lemma `condition4Part1` (`Kowalczyk.tex:1316-1321`) | `lemma_condition4Part1` | Exact `M13 a b` and `M14 a b` (realized by planar `stepU13` and `stepU14`). | Exact hypotheses `4 (X - 1)² (X + 1) = (Y + 2)²`, `X³ + 2 X² + X + 2 Y ≠ 0`, `X³ + 4 X² + 2 Y - 1 ≠ 0`, and `(X, Y) ∉ ℝ²`; concludes distinct-norm nonzero eigenvalues for `M13` or `M14`. | Direct proof verifying `IsEigenvalueShiftedPair (M13 a b) (M14 a b) ((X - 1)²)` and applying `corollary_ESP`. | Standard Lean axioms only. | Used in `theorem_complexHard_planar`. |
| Lemma `condition4Part2` (`Kowalczyk.tex:1341-1346`) | `lemma_condition4Part2` | Exact `M15 a b` and `M16 a b` (realized by planar `stepU15` and `stepU16`). | Exact hypotheses `X² + X + Y ≠ 0`, `4 (X - 1)² (X + 1) = (Y + 2)²`, `T = 0 ∨ U = 0`, and `(X, Y) ∉ ℝ²`; concludes distinct-norm nonzero eigenvalues for `M15` or `M16`. | Direct proof using `tr(M15) = tr(M16) ≠ 0` and `(det M15) / (det M16) = (X + 4) / (X + 1) ∉ ℝ` via `lemma_relaxedUnary`. | Standard Lean axioms only. | Used in `theorem_complexHard_planar`. |
| Theorem (Complex `#P`-Hardness) (`Kowalczyk.tex:1363-1367`) | `theorem_complexHard`, `theorem_complexHard_planar` | Exact `hol3Plane a b` and `hol3 a b` for arbitrary complex `a, b : ℂ`. | Exact hypotheses `X ≠ 1`, `4 X³ ≠ Y²`, and `(X, Y) ≠ (-1, 0)`; concludes `#P`-hardness for both planar and general 3-regular multigraphs. | Direct case split combining `theorem_realCase_planar`, `lemma_condition0`, `lemma_condition2`, `lemma_condition3`, `lemma_condition4Part1`, `lemma_condition4Part2`, and `theorem_mainUnary_planar_of_distinctNorm`. | Standard Lean axioms only. | Note `(0, 0)` and `(-1, ±2i)` already lie on `4 X³ = Y²`. |
| Lemma `abEqual` (`Kowalczyk.tex:1397-1399`) | `lemma_abEqual` | Exact `hol3 a a` (`#[a, 1, a] \| [1, 0, 0, 1]`) on general 3-regular multigraphs for `a : ℂ`. | Exact hypotheses `a ∉ {0, 1, -1, i, -i}`; concludes `BSSSharpPHard encGraph (hol3 a a)`. | Repaired unconditional proof via reference ring (`CirculantRing.lean`) and circulant binary chain interpolation on Gadgets 10 and 11 (`abEqual_repaired_circulant_gadget`), replacing the counterexample-refuted Gadget 4 step at `Kowalczyk.tex:1401`. | Standard Lean axioms only. | See `## Formalization Notes` and witnesses `abEqual_mathematica_claim_counterexample`, `abEqual_gadget4_root_of_unity_counterexample`. |
| Lemma (Planar-Curve Dichotomy) (`Kowalczyk.tex:1404-1406`) | `lemma_planar_curve_dichotomy` | Exact curve `4 (ab)³ = (a³ + b³)²` for `hol3 a b` on general 3-regular multigraphs. | Exact conclusion: `BSSPolyTime` when `X ∈ {0, 1, -1}` and `BSSSharpPHard` otherwise. | Direct reduction via `lemma_transform` to `(c, c)` (`c = (b / a)² a`) and `lemma_abEqual` on the hard branch, and `theorem_tractable_general` on `X ∈ {0, 1, -1}`. | Standard Lean axioms only. | Bridges `theorem_complexHard` and `theorem_dichotomy_XY`. |
| Theorem (Full `(X, Y)` Dichotomy) (`Kowalczyk.tex:1412-1426`) | `theorem_dichotomy_XY` | Exact classification of `hol3 a b` and `hol3Plane a b` in terms of `X = ab` and `Y = a³ + b³`. | Exact match of general and planar tractability sets and `#P`-hardness complements for all `a, b : ℂ`. | Combines `theorem_tractable_general`, `theorem_tractable_planar`, `theorem_complexHard`, `theorem_complexHard_planar`, and `lemma_planar_curve_dichotomy`. | Standard Lean axioms only. | Direct precursor to `theorem_main_intro`. |
