# The Role of Monotonicity in the Epistemic Analysis of Strategic Games

## Formalization Notes

### 1. Empty-Product Edge Case in Theorem 1(iii)

- **Source location**: Section 3, Theorem 1(iii) (`az10-final.tex`, lines 646–649) and its proof (`az10-final.tex`, lines 711–713) in Krzysztof R. Apt and Jonathan A. Zvesper, *"The Role of Monotonicity in the Epistemic Analysis of Strategic Games"*, `arXiv:1010.5595v1` (DOI `10.3390/g1040381`).
- **Note**: Theorem 1(iii) states unconditionally that for every initial strategic game $H$ and family of optimality properties $\phi = (\phi_1, \dots, \phi_n)$, there exists a standard knowledge model for $H$ such that $T_\phi^\infty \subseteq G_{K^* \mathbf{RAT}(\phi)}$. In the proof (`az10-final.tex`, lines 711–713), writing $T_\phi^\infty = (G_1, \dots, G_n)$ and $F := G_1 \times \dots \times G_n$, it is asserted that $G_F = T_\phi^\infty$. When at least one component $G_i$ is nonempty while another component $G_j$ is empty, the Cartesian product $F = \prod_k G_k$ is empty, so its projection $G_F = G_\emptyset = (\emptyset, \dots, \emptyset)$ does not contain $T_\phi^\infty$. Moreover, whenever each $\phi_i$ is monotonic, Theorem 1(ii) gives $G_{K^* \mathbf{RAT}(\phi)} \subseteq T_\phi^\infty$, so an empty component $G_j = \emptyset$ forces $K^* \mathbf{RAT}(\phi) = \emptyset$ and hence $G_{K^* \mathbf{RAT}(\phi)} = G_\emptyset = (\emptyset, \dots, \emptyset)$; thus, under monotonicity of $\phi$, no knowledge model (standard or otherwise) can satisfy $T_\phi^\infty \subseteq G_{K^* \mathbf{RAT}(\phi)}$ in this mixed case. (Without monotonicity of $\phi$, a mixed nonempty/empty outcome does not unconditionally prevent a satisfying knowledge model, though non-monotonic notions such as pure weak dominance can still fail across all knowledge models, as witnessed below.)
- **Formalized counterexamples (`Papers/arxiv-1010.5595/Counterexamples.lean`)**:
  - `Papers.arxiv_1010_5595.theorem1_iii_counterexample_monotonic`: a two-player game on `{false, true}` with the monotonic optimality properties $\phi_0 \equiv \top$ and $\phi_1 \equiv \bot$, where $T_\phi^\infty = (\{\text{false}, \text{true}\}, \emptyset)$ and no knowledge model satisfies $T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}$.
  - `Papers.arxiv_1010_5595.theorem1_iii_counterexample_weakDom`: a two-player game on $\mathbb{N}$ where player 0 has constant payoff $0$ and player 1 receives payoff $s_1$ under pure weak dominance $\phi = wd$, so $T_{\mathit{wd}}^\infty = (\mathbb{N}, \emptyset)$ and no knowledge model satisfies $T_{\mathit{wd}}^\infty \le G_{K^* \mathbf{RAT}(\mathit{wd})}$.
- **Sharp amended statement (`Papers/arxiv-1010.5595/EpistemicTheorems.lean`)**:
  - `Papers.arxiv_1010_5595.outcome_le_restrictionOfEvent_commonModal_ratEvent` adds the uniform nonemptiness or emptiness hypothesis
    `(∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨ (∀ i, outcome (globalElimOp φ) i = ∅)`,
    under which $G_F = T_\phi^\infty$ holds and the two-cell partition construction $\{F, \Omega \setminus F\}$ establishes $T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}$ (and equality $T_\phi^\infty = G_{K^* \mathbf{RAT}(\phi)}$ when each $\phi_i$ is monotonic, in `Papers.arxiv_1010_5595.outcome_eq_restrictionOfEvent_commonModal_ratEvent`).
  - `Papers.arxiv_1010_5595.exists_knowledgeSpace_outcome_le_iff` proves that for every family of monotonic optimality properties $\phi$, this uniform nonemptiness/emptiness condition is both necessary and sufficient for the existence of a knowledge model satisfying $T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}$.

## Source & Attribution

- **Title**: *The Role of Monotonicity in the Epistemic Analysis of Strategic Games*
- **Author(s)**: Krzysztof R. Apt, Jonathan A. Zvesper
- **Copyright**: Copyright © 2010 Krzysztof R. Apt, Jonathan A. Zvesper (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1010.5595 (`arXiv:1010.5595v1`); DOI: https://doi.org/10.3390/g1040381; Games 2010, 1(4), 381-394; see http://www.mdpi.com/2073-4336/1/4/381/
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:1010.5595v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms. Every definition, note, lemma, theorem, corollary, and counterexample in Sections 2–5 is formalized in full generality (arbitrary index sets $\iota$ and arbitrary strategy spaces $X_i$ via transfinite ordinal iteration for the general results, and finite games for Corollary 2).

In Theorem 1(iii), the source paper omits the edge case in which the global elimination outcome $T_\phi^\infty = (G_1, \dots, G_n)$ has at least one nonempty component $G_i \neq \emptyset$ and at least one empty component $G_j = \emptyset$, so that the product event $F = \prod_k G_k$ is empty. We formalize the exact necessary-and-sufficient repair `(∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨ (∀ i, outcome (globalElimOp φ) i = ∅)` in `EpistemicTheorems.lean` (`outcome_le_restrictionOfEvent_commonModal_ratEvent`, `exists_knowledgeSpace_outcome_le_iff`), and provide Lean counterexamples for the unguarded statement in `Counterexamples.lean` (`theorem1_iii_counterexample_monotonic`, `theorem1_iii_counterexample_weakDom`). See `## Formalization Notes` for full details.

## Module Structure

| Module | Contents |
| --- | --- |
| [`Papers/arxiv-1010.5595.lean`](Papers/arxiv_1010_5595/) | Public root module re-exporting all formalization submodules. |
| [`Defs.lean`](Papers/arxiv_1010_5595/Defs.lean) | Strategy restrictions, opponent projections, monotonicity of optimality properties (`IsMonotonicProp`), global and local elimination operators (`globalElimOp`, `localElimOp`), KD45/S5 possibility correspondences, common modality (`commonModal`), evident events (`IsEvident`), epistemic game spaces (`PossibilitySpace`, `BeliefSpace`, `KnowledgeSpace`), and rationality events (`ratEvent`). |
| [`Operators.lean`](Papers/arxiv_1010_5595/Operators.lean) | Transfinite downward iteration (`downIterate`), closure ordinals (`closureOrdinal`), outcomes (`outcome`), contracting-operator stabilization (`hasOutcome_of_contracting`), Tarski's fixpoint characterization (`outcome_eq_gfp`), and Lemma 1 (`outcome_le_of_le_of_monotone_of_contracting`). |
| [`EpistemicTheorems.lean`](Papers/arxiv_1010_5595/EpistemicTheorems.lean) | Evident-event characterizations of common belief and common knowledge, Theorem 1 (parts (i), (ii), and repaired part (iii)), and Theorem 2 (failure of epistemic soundness under singleton-belief rationality). |
| [`DominanceBestResponse.lean`](Papers/arxiv_1010_5595/DominanceBestResponse.lean) | Pure and mixed strict/weak dominance (`strictDomProp`, `weakDomProp`, `mixedStrictDomProp`, `mixedWeakDomProp`), point-, independent-, and correlated-belief best responses (`bestRespPointProp`, `bestRespIndepProp`, `bestRespCorrProp`), Lemma 2, equivalence of correlated best response with non-strict-dominance by mixed strategies in finite games, and Corollaries 1 and 2. |
| [`Counterexamples.lean`](Papers/arxiv_1010_5595/Counterexamples.lean) | Section 4 $2 \times 2$ counterexamples for pure and mixed weak dominance, Section 5 non-monotonicity of local elimination $U_\phi$ and failure of Corollaries 1 and 2 for weak dominance, and counterexamples to unguarded Theorem 1(iii). |

## Source-to-Formalization Correspondence

| Source (`arXiv:1010.5595v1`) | Lean Declaration (`namespace Papers.arxiv_1010_5595`) |
| --- | --- |
| Sections 2.5 & 5: $T_\phi$, $U_\phi$, monotonicity of $\phi_i$ | `IsMonotonicProp`, `globalElimOp`, `localElimOp` (`Defs.lean`) |
| Section 2.2: $B^* E$, $K^* E$, evident events, Equations (1)–(2) | `commonModal`, `IsEvident`, `mem_commonModal_iff_exists_isEvident`, `mem_commonModal_iff_exists_isEvident_of_refl` (`Defs.lean`, `EpistemicTheorems.lean`) |
| Sections 2.3 & 3: Belief/knowledge models, $G_E$, $\mathbf{RAT}(\phi)$ | `PossibilitySpace`, `BeliefSpace`, `KnowledgeSpace`, `restrictionOfEvent`, `ratEvent` (`Defs.lean`) |
| Section 2.4: Note 1 (contracting operators), Tarski's Fixpoint Theorem, Lemma 1, Equation (3) | `hasOutcome_of_contracting`, `outcome_eq_gfp`, `outcome_le_of_le_of_monotone_of_contracting` (`Operators.lean`) |
| Section 3, Theorem 1(i) | `restrictionOfEvent_ratEvent_inter_commonModal_le_outcome` (`EpistemicTheorems.lean`) |
| Section 3, Theorem 1(ii) | `restrictionOfEvent_commonModal_ratEvent_le_outcome` (`EpistemicTheorems.lean`) |
| Section 3, Theorem 1(iii) (repaired) | `outcome_le_restrictionOfEvent_commonModal_ratEvent`, `outcome_eq_restrictionOfEvent_commonModal_ratEvent`, `exists_knowledgeSpace_outcome_le_iff` (`EpistemicTheorems.lean`) |
| Section 3, Theorem 2 | `not_restrictionOfEvent_commonModal_ratEvent_le_outcome` (`EpistemicTheorems.lean`) |
| Section 4, Lemma 2 | `isMonotonicProp_strictDomProp`, `isMonotonicProp_mixedStrictDomProp`, `isMonotonicProp_bestRespPointProp`, `isMonotonicProp_bestRespIndepProp`, `isMonotonicProp_bestRespCorrProp` (`DominanceBestResponse.lean`) |
| Section 4: $2 \times 2$ failure of Theorem 1 for $wd$ and $mwd$ | `weakDom_fails_theorem1`, `mixedWeakDom_fails_theorem1` (`Counterexamples.lean`) |
| Section 5: Non-monotonicity of $U_\phi$ | `not_monotone_localElimOp`, `not_monotone_localElimOp_strictDom_prisonersDilemma`, `not_monotone_localElimOp_bestRespPoint_prisonersDilemma` (`Counterexamples.lean`) |
| Section 5, Corollary 1 | `corollary1_belief`, `corollary1_knowledge` (`DominanceBestResponse.lean`) |
| Section 5: Equivalence of $brc_i$ and $msd_i$ in finite games (Pearce 1984 / Osborne–Rubinstein 1994, p. 60) | `bestRespCorrProp_iff_mixedStrictDomProp`, `outcome_localElimOp_bestRespCorr_eq_mixedStrictDom` (`DominanceBestResponse.lean`) |
| Section 5, Corollary 2 | `corollary2_belief_point`, `corollary2_belief_indep`, `corollary2_belief_corr`, `corollary2_knowledge_point`, `corollary2_knowledge_indep`, `corollary2_knowledge_corr` (`DominanceBestResponse.lean`) |
| Section 5: $2 \times 2$ failure of Corollaries 1 & 2 for $wd$ and $mwd$ | `weakDom_fails_corollary1` (`Counterexamples.lean`) |
