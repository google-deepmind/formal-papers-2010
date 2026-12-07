# Formalization of `arXiv:1009.2384v1` ("Radon partitions in convexity spaces")

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boris Bukh, *"Radon partitions in convexity spaces"* (`arXiv:1009.2384v1`, submitted 2010-09-13). All definitions, lemmas, propositions, and theorems proved in `eckhoff.tex` (with repaired statements and counterexamples for the 7 literal-statement discrepancies and 3 proof-level repairs documented in [Formalization Notes](#formalization-notes)) are formalized in `namespace Papers.arxiv_1009_2384` with `0` `sorry` and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Radon partitions in convexity spaces*
- **Author(s)**: Boris Bukh
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1009.2384 (`arXiv:1009.2384v1`); arXiv math.CO (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Open Questions

- **Proved results**: Every theorem, proposition, and lemma proved in the Introduction and Sections 1–4 of `eckhoff.tex` (Theorems 1, 2, 14; Propositions 4, 6; Lemmas 7–13) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with counterexamples and sharp repairs for the statement discrepancies and proof adjustments detailed in [Formalization Notes](#formalization-notes).
- **Open questions posed in the paper**: The introduction poses two open problems — Question 3 (`eckhoff.tex:163-171`, existence of weak $\varepsilon$-nets of size $f(\varepsilon, r_2)$ in spaces of finite $r_2$) and Question 5 (`eckhoff.tex:196-198`, whether Proposition 4 holds with constant $1/2$ in place of $1/3$) — which remain open problems rather than proved results.

## Module Map

### Supporting Reusable `PaperLib` Modules
- [`PaperLib/Analysis/AbstractConvexity/Radon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/AbstractConvexity/Radon.lean): `Convex.ClosureSpace.HasRadonPartition`, `Convex.ClosureSpace.radonNumber`, basic monotonicity/finiteness API, and exact Radon numbers for `ℝ` and discrete spaces.
- [`PaperLib/Combinatorics/SimpleGraph/AlonSudakov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/AlonSudakov.lean): `SimpleGraph.indepNum_ge_of_forall_induce_indepNum` (Alon–Sudakov Ramsey-Turán threshold $s \le 2t - 2$) and the sharpness witness `SimpleGraph.alonSudakovSharpnessGraph` ($K_3 \sqcup K_3$ on `Fin 6`).
- [`PaperLib/Combinatorics/SetFamily/MultidimensionalKruskalKatona.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/MultidimensionalKruskalKatona.lean): `Finset.prodShadow`, 1D Lovász form `Finset.kruskal_katona_real`, and multidimensional Kruskal–Katona (`Finset.multidimensional_kruskal_katona`, `_eq`, `_iterate`).
- Also reuses existing `PaperLib` modules [`PaperLib/Analysis/AbstractConvexity/ClosureSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/AbstractConvexity/ClosureSpace.lean) (`Convex.ClosureSpace`) and [`PaperLib/Combinatorics/Hypergraph/DeCaen.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/DeCaen.lean) (`TauCeti.UniformHypergraph.card_edges_le_deCaen`).

### Paper Modules (`Papers.arxiv_1009_2384`)
- [`Papers/arxiv-1009.2384.lean`](Papers/arxiv_1009_2384/): Umbrella module re-exporting the paper formalization.
- [`Defs.lean`](Papers/arxiv_1009_2384/Defs.lean): Section 1 definitions (`eckhoff.tex:216-250`) — `nerve`, `hatFamily`, `hatFamilyOn`, `pointFamily`, `pointFamilyOn`, `(N1)`–`(N5)` predicates (`IsNerveProper`, `IsNerveDownset`, `IsNerveUpwardClosedOn`, `IsNervePointOn`, `IsNerveDisjoint`, `IsNervePartition`, `IsNerveInterUnion`), and `pullbackNerve`.
- [`Nerves.lean`](Papers/arxiv_1009_2384/Nerves.lean): Section 1 (Proposition 6 and Lemma 7, `eckhoff.tex:230-302`), including counterexample `not_isNerveInterUnion_three_counterexample`, sharp `(N5)` repairs `nerve_isNerveInterUnion_two` and `nerve_isNerveInterUnion_of_injective`, properness counterexample `not_nervetospace_without_empty_guard`, and repaired `nerveToSpace` / `nerveToSpaceEmbed` / `nerve_range_nerveToSpace`.
- [`Counterexample.lean`](Papers/arxiv_1009_2384/Counterexample.lean): Section 2 (Theorem 2, `eckhoff.tex:137-140, 304-390`) — `counterNerve`, `not_isNerveDisjoint_counterNerve`, `isNerveInterUnion_counterNerve`, `radonNumber_counterNerve_two`, `le_radonNumber_counterNerve`, and `counterexample_eckhoff_conjecture`.
- [`UpperBoundLemmas.lean`](Papers/arxiv_1009_2384/UpperBoundLemmas.lean): Section 3 preparatory lemmas (Lemmas 8–12, `eckhoff.tex:404-496`) — `kk_lemma` (Lemma 8), `turan_bound_counterexample` and `turan_bound` (Lemma 9), `lemma_alon_sudakov_counterexample` and `lemma_alon_sudakov` (Lemma 10), `IsRGoodTuple` and `lemma_rgood` (Lemma 11), and `nerve_pow_radon_two` / `radonNumber_pow_two_le` (Lemma 12).
- [`UpperBound.lean`](Papers/arxiv_1009_2384/UpperBound.lean): Section 3 main result (Theorem 1, `eckhoff.tex:127-134, 497-571`) — `thmklogk_false_at_one` and `radonNumber_le_const_mul_sq_mul_log_sq`.
- [`RadonThree.lean`](Papers/arxiv_1009_2384/RadonThree.lean): Section 4 (Lemma 13, Proposition 4, and Theorem 14; `eckhoff.tex:189-195, 573-629`) — `sec_r23_lemma_false_infinite`, `sec_r23_maximal_proof_counterexample`, `exists_radonThreeFamily_finset` (Lemma 13), `prop_r23sel_proof_false_nonT1`, `selection_r23_of_nonempty`, `selection_r23_of_finset_nonempty`, `selection_r23` (Proposition 4), and `radonNumber_le_of_radonTwo_le_three` / `radonNumber_le_of_radonTwo_eq_three` (Theorem 14).

## Verification

- `lake build` (and all imported `PaperLib` modules)
- Axiom audits across all declarations confirming strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

Discrepancies identified in `eckhoff.tex` (`arXiv:1009.2384v1`, submitted 2010-09-13) fall into two categories: seven statement discrepancies (each accompanied below by a compiling counterexample theorem in Lean and a sharp repaired theorem) and three proof-level adjustments handled directly in the formal proofs.

### Statement Discrepancies (with Counterexamples and Sharp Repairs)

1. **Proposition 6, property `(N5)` (`eckhoff.tex:245-248, 255-264`)**:
   - *Discrepancy*: Property `(N5)` asserts that for every set $\boldsymbol{\mathcal{F}} = \{\mathcal{F}_1, \dots, \mathcal{F}_{r_t}\} \subset \boldsymbol{\mathcal{N}}$ of $r_t$ families, there is a $t$-partition $\boldsymbol{\mathcal{F}} = \boldsymbol{\mathcal{F}}_1 \cup \dots \cup \boldsymbol{\mathcal{F}}_t$ such that $(\bigcap \boldsymbol{\mathcal{F}}_1) \cup \dots \cup (\bigcap \boldsymbol{\mathcal{F}}_t) \in \boldsymbol{\mathcal{N}}$. The proof selects one witness point $q_i \in \bigcap_{S \in \mathcal{F}_i} \mathrm{conv}(S)$ per family and applies a Radon partition to $\{q_1, \dots, q_{r_t}\}$; however, the points $q_i$ need not be distinct, so $\{q_1, \dots, q_{r_t}\}$ can have cardinality strictly less than $r_t$. For $t = 2$, any collision $q_1 = q_2$ between distinct families $\mathcal{F}_1 \neq \mathcal{F}_2$ is resolved directly by partitioning $\boldsymbol{\mathcal{F}} = \{\mathcal{F}_1\} \sqcup (\boldsymbol{\mathcal{F}} \setminus \{\mathcal{F}_1\})$, since $q_1 = q_2$ witnesses the common hull intersection of both $\mathcal{F}_1$ and $\bigcap (\boldsymbol{\mathcal{F}} \setminus \{\mathcal{F}_1\})$. When $t \ge 3$, however, colliding witness points can leave no $t$-partition whose induced union of intersections belongs to $\boldsymbol{\mathcal{N}}$.
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.not_isNerveInterUnion_three_counterexample` (`Nerves.lean`) constructs a closure space on `Fin 6` with `radonNumber 2 = 5`, `radonNumber 3 = 6`, and six families violating `IsNerveInterUnion (nerve C Set.univ) 3 6`. Sharp repairs are `Papers.arxiv_1009_2384.nerve_isNerveInterUnion_two` (unconditional for $t = 2$, which suffices for Lemma 12 and Theorem 1) and `Papers.arxiv_1009_2384.nerve_isNerveInterUnion_of_injective` (for general $t \ge 1$ when the witness map $q$ is injective).

2. **Lemma 7 (`eckhoff.tex:270-302`)**:
   - *Discrepancy*: The lemma assumes only `(N1)`–`(N3)` on $\boldsymbol{\mathcal{N}} \subset 2^{2^P}$, omitting the properness requirement $\forall \mathcal{F} \in \boldsymbol{\mathcal{N}},\, \emptyset \notin \mathcal{F}$ (note that the empty set $\emptyset$ has $\mathrm{conv}(\emptyset) = \emptyset$, so $\emptyset$ cannot belong to any $\mathcal{F} \in \boldsymbol{\mathcal{N}}(P)$). Also, the conclusion is stated as $\boldsymbol{\mathcal{N}}(P) = \boldsymbol{\mathcal{N}}$ for $X \supset P$, whereas the proof embeds $\phi \colon P \hookrightarrow X = \boldsymbol{\mathcal{N}}$ and proves $\boldsymbol{\mathcal{N}}_{\mathcal{C}}(\phi(P)) = \phi(\boldsymbol{\mathcal{N}})$ (and `eckhoff.tex:280` mentions only two-set intersections while `eckhoff.tex:294` reuses $P$ as a bound variable).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.not_nervetospace_without_empty_guard` (`Nerves.lean`) exhibits `𝒩 = Set.univ` on `Unit`, which satisfies `(N1)`–`(N3)` while failing `∅ ∉ F` (`not_empty_mem_nerveToSpaceSets_of_not_proper`), and `Papers.arxiv_1009_2384.not_pullbackNerve_eq_univ` rules out literal equality to `Set.univ`. Under `IsNerveProper 𝒩`, `Papers.arxiv_1009_2384.nerveToSpace`, `nerveToSpaceEmbed`, and `nerve_range_nerveToSpace` establish the exact correspondence.

3. **Lemma 9 (`eckhoff.tex:420-424`)**:
   - *Discrepancy*: The edge-count upper bound prints $\binom{\lvert H \rvert}{s}$ (where $\lvert H \rvert$ is the number of edges) instead of $\binom{n}{s}$ (where $n = \lvert V(H) \rvert$ is the number of vertices).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.turan_bound_counterexample` (`UpperBoundLemmas.lean`) instantiates $H = K_4 \sqcup K_3$ on `Fin 7` with $s = 2$ and $l = 3$ (`#H.edges = 9 < (1/2) * (5/6) * 9.choose 2 = 15`, yet `H.indepNum < 3`), and `Papers.arxiv_1009_2384.turan_bound` proves the repaired theorem with `(Fintype.card V).choose s`.

4. **Lemma 10 (`eckhoff.tex:425-429`)**:
   - *Discrepancy*: The parameter condition is misprinted as $t < s \le 2s - 3$ rather than $t < s \le 2t - 3$ (the Alon–Sudakov theorem holds up to $s \le 2t - 2$).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.lemma_alon_sudakov_counterexample` (`UpperBoundLemmas.lean`, using `SimpleGraph.alonSudakovSharpnessGraph` $K_3 \sqcup K_3$ on `Fin 6` with $t = 2, s = 4$) refutes $t < s \le 2s - 3$, while `Papers.arxiv_1009_2384.lemma_alon_sudakov` proves the repaired bound under `t < s`, `s ≤ 2 * t - 2`, and `s ≤ Fintype.card V`.

5. **Theorem 1 (`eckhoff.tex:127-134`)**:
   - *Discrepancy*: The statement $r_k \le c(r_2) k^2 \log^2 k$ omits $k \ge 2$ (at $k = 1$, $\log 1 = 0$ yields $r_1 = 1 \le 0$).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.thmklogk_false_at_one` (`UpperBound.lean`) refutes the $k \ge 1$ bound for every function `c : ℕ → ℝ` via the discrete space on `Fin 1`, and `Papers.arxiv_1009_2384.radonNumber_le_const_mul_sq_mul_log_sq` proves the sharp theorem for all `2 ≤ k`.

6. **Lemma 13 (`eckhoff.tex:577-596`)**:
   - *Discrepancy*: The lemma is stated for an arbitrary set $P$ in a convexity space with $r_2 = 3$, which is false when $P$ is infinite. Furthermore, the proof ("Let $\mathcal{F}_p$ be a maximal family containing $\{p\}$") fails `(J3)` even on finite $P$ (for $P = \{0, 1, 2, 3\}$ with specific closure relations, maximal nerve families violate transitivity `(J3)`), and may leave superfluous sets requiring trimming before restricting in the proof of Theorem 14 (`eckhoff.tex:625`).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.sec_r23_lemma_false_infinite` (`RadonThree.lean`) constructs an infinite $T_0$ `Convex.ConvexStructure` on `ℕ ⊕ ℕ ⊕ ℕ` with `radonNumber 2 = 3` admitting no families in `nerve C Set.univ` satisfying `(J1)` and `(J2)`. `Papers.arxiv_1009_2384.sec_r23_maximal_proof_counterexample` constructs a `Fin 4` closure space with `radonNumber 2 = 3` where every maximal nerve assignment fails `(J3)`. `Papers.arxiv_1009_2384.exists_radonThreeFamily_finset` repairs Lemma 13 for every finite `P : Finset X` via trimmed maximal nerve families of subsets of `P`.

7. **Proposition 4 (`eckhoff.tex:189-195, 597-603`)**:
   - *Discrepancy*: The proposition uses $n$ without stating that $P$ is finite ($n = \lvert P \rvert$), and its proof's triple-counting via $I = \{(p, q, r) : p \in \mathrm{conv}\{q, r\}\}$ fails when singletons are not closed (in non-$T_1$ spaces, $\mathrm{conv}\{p\}$ and $\mathrm{conv}\{q, r\}$ can intersect at a fourth point outside $\{p, q, r\}$).
   - *Counterexample & Repair*: `Papers.arxiv_1009_2384.prop_r23sel_proof_false_nonT1` (`RadonThree.lean`) exhibits a $T_0$ space on `Fin 5` with `radonNumber 2 = 3` and $P = \{0, 1, 2\}$ where `p ∉ C.hull {q, r}` for all distinct `p, q, r ∈ P`. `Papers.arxiv_1009_2384.selection_r23`, `selection_r23_of_nonempty`, and `selection_r23_of_finset_nonempty` prove Proposition 4 for finite `P` directly via `(J1)`–`(J2)` and witness points, establishing `P.card.choose 2 + 2 * (P.card - 1) ≤ 3 * #ℋ` and `(1 / 3 : ℝ) * (P.card.choose 2 : ℝ) ≤ (#ℋ : ℝ)`.

### Proof-Level Adjustments (Handled in Formal Proofs)

8. **Theorem 2 proof, single-`Â` subcase (`eckhoff.tex:365-370`)**:
   - *Discrepancy*: When $\mathcal{F}_1$ is the unique $\hat{A}$-family and $\mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$ are $\hat{B}$/$\hat{C}$-families whose edge sets pairwise meet, the text claims $e(\mathcal{F}_2), e(\mathcal{F}_3), e(\mathcal{F}_4)$ cannot form a triangle because $e(\mathcal{F}_1)$ could not meet all three, overlooking the configuration where $\mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$ are $\hat{B}$-families sharing a single edge $\{u, v\} \notin e(\mathcal{F}_1)$ while their remaining edges meet $e(\mathcal{F}_1)$ at three distinct edges incident to $x$.
   - *Repair*: `Papers.arxiv_1009_2384.isNerveInterUnion_counterNerve` (`Counterexample.lean`) handles this configuration via the 2-partition $\{\mathcal{F}_1, \mathcal{F}_3, \mathcal{F}_4\} \sqcup \{\mathcal{F}_2\}$, where $(\mathcal{F}_1 \cap \mathcal{F}_3 \cap \mathcal{F}_4) \cup \mathcal{F}_2 = \mathcal{F}_2 \in \boldsymbol{\mathcal{N}}_0$.

9. **Theorem 1 proof (`eckhoff.tex:497-571`)**:
   - *Discrepancy*: The proof prints $\binom{\lvert P \rvert}{m r^{t+1}}^{2r-3}$ instead of $\binom{\lvert P \rvert}{m r^t}^{2r-3}$ at `eckhoff.tex:530`, omits the negative sign in $1 - k^{-(2r-3)r^t}$ at `eckhoff.tex:545`, implicitly passes from ordered $(2r-3)$-tuples in $\mathcal{T}'$ to $(2r-3)$-element subsets in $H$ at `eckhoff.tex:536-540`, and applies `(N5)` at `eckhoff.tex:563` for $t = 2$ with $r = r_2$ families (relying on both parts of $J \sqcup J^c$ being nonempty).
   - *Repair*: `Papers.arxiv_1009_2384.radonNumber_le_const_mul_sq_mul_log_sq` (`UpperBound.lean`) repairs the exponents/signs, bounds non-injective tuples explicitly, and applies `Papers.arxiv_1009_2384.nerve_isNerveInterUnion_two` at `eckhoff.tex:563`.

10. **Theorem 14 proof (`eckhoff.tex:606-629`)**:
    - *Discrepancy*: The proof writes $\lvert P \rvert \le 3$ instead of $2 \le \lvert P \rvert \le 3$ at `eckhoff.tex:614`, $s \in \mathcal{F}_p$ instead of $s \in P$ at `eckhoff.tex:615`, and applies the induction hypothesis to $P \setminus \{p, q\}$ with $r \in \{p, q\}$ at `eckhoff.tex:625` whereas `(J3)` actually produces $\{p, q\} \in \mathcal{F}_r$ for $r \in P \setminus \{p, q\}$ and relies on restricting $\mathcal{F}_r$ to $P \setminus \{p, q\}$.
    - *Repair*: `Papers.arxiv_1009_2384.radonNumber_le_of_radonTwo_le_three` and `radonNumber_le_of_radonTwo_eq_three` (`RadonThree.lean`) formalize the full proof via restricted families (`isRadonThreeOn_restrict`).
