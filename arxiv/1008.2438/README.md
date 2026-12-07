# Chemical Examples in Hypergroups (`arXiv:1008.2438v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bijan Davvaz and Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups* (`arXiv:1008.2438v2`, originally published in *Ratio Mathematica*, Numero 14, 2003, 71–74).

## Formalization Notes

The notes below record two minor statement and typographical discrepancies identified while formalizing Bijan Davvaz and Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups* (`arXiv:1008.2438v2`, `main.tex`), together with their machine-checked Lean 4 counterexamples and amended formulations in `Papers/arxiv_1008_2438/ChemicalHypergroup.lean`.

---

### 1. Omitted Properness Qualifier in the Section 3 Corollary

- **Source location (`arXiv:1008.2438v2`)**: Section 3, Corollary (`main.tex`, lines 190–191), together with the definition of subhypergroup in Section 1.1 (`main.tex`, lines 66–68).
- **Printed statement**:
  > **Corollary.** $\mathcal{H}_1 = \{A^0, A_2\}$ and $\mathcal{H}_2 = \{B^0, B_2\}$ are only subhypergroups of $(\mathcal{H}, +)$.
  *(Note: $A^0, B^0$ denote the radicals $A^o, B^o$ of Table 1.)*
- **Note**:
  Section 1.1 (`main.tex`, lines 66–68) defines a *subhypergroup* (or *$H_v$-subgroup*) of $H$ as any non-empty subset $K \subseteq H$ satisfying $a \cdot K = K \cdot a = K$ for all $a \in K$. Because $(\mathcal{H}, +)$ satisfies the reproduction axiom $a + \mathcal{H} = \mathcal{H} + a = \mathcal{H}$ for every $a \in \mathcal{H}$ (Section 3, Theorem, line 162) and $\mathcal{H}$ is non-empty, the improper subset $K = \mathcal{H}$ itself satisfies the definition of a subhypergroup while being distinct from both two-element subsets $\mathcal{H}_1$ and $\mathcal{H}_2$. The Corollary implicitly intends *proper* subhypergroups ($K \subsetneq \mathcal{H}$).
- **Lean 4 counterexample (on the paper's 5-element hypergroup `DiatomicSpecies`)**:
  - `Papers.arxiv_1008_2438.isAddSubhypergroup_univ_diatomic`: `Set.univ : Set DiatomicSpecies` satisfies `IsAddSubhypergroup Set.univ`.
  - `Papers.arxiv_1008_2438.not_forall_isAddSubhypergroup_eq_subH1_or_subH2`: refutes `∀ K : Set DiatomicSpecies, IsAddSubhypergroup K → K = subH1 ∨ K = subH2` using `K = Set.univ`.
- **Lean 4 amended statements**:
  - `Papers.arxiv_1008_2438.isAddSubhypergroup_diatomic_and_ne_univ_iff`: `IsAddSubhypergroup K ∧ K ≠ Set.univ ↔ K = subH1 ∨ K = subH2` (sharp characterization of proper subhypergroups, with bundled analogue `Papers.arxiv_1008_2438.addHvSubgroup_diatomic_ne_top_iff`).
  - `Papers.arxiv_1008_2438.isAddSubhypergroup_diatomic_iff`: `IsAddSubhypergroup K ↔ K = subH1 ∨ K = subH2 ∨ K = Set.univ` (complete classification of all subhypergroups of $(\mathcal{H}, +)$, with bundled analogue `Papers.arxiv_1008_2438.addHvSubgroup_diatomic_eq_or_top`).

---

### 2. Typographical Symbol Substitutions in the Displayed Hydrogen–Iodine ($B = I$) Table

- **Source location (`arXiv:1008.2438v2`)**: Section 3 (`main.tex`, lines 192–205), specializing Table 1 (`main.tex`, lines 151–158) to $A = H$ and $B \in \{F, Cl, Br, I\}$ with $B = I$ displayed explicitly.
- **Note**:
  Substituting $A \mapsto H$ and $B \mapsto I$ into Table 1 yields an isomorphic five-element reaction hypergroup on $\{H^o, I^o, H_2, I_2, HI\}$. In the displayed $B = I$ table (`main.tex`, lines 196–203), 21 of the 25 cells match this substitution, while four cells contain single-letter typographical substitutions between `H` and `I`:
  1. Row $H_2$, column $I^o$ (`main.tex`, line 200): prints $\{H^o, I^o, HI, I_2\}$ in place of $\{H^o, I^o, HI, H_2\}$ (from $A_2 + B^o = \{A^o, B^o, AB, A_2\}$).
  2. Row $I_2$, column $I^o$ (`main.tex`, line 201): prints $\{H^o, I_2\}$ in place of $\{I^o, I_2\}$ (from $B_2 + B^o = \{B^o, B_2\}$).
  3. Row $I_2$, column $I_2$ (`main.tex`, line 201): prints $\{H^o, I_2\}$ in place of $\{I^o, I_2\}$ (from $B_2 + B_2 = \{B^o, B_2\}$).
  4. Row $HI$, column $I_2$ (`main.tex`, line 202): prints $\{H^o, I^o, H_2, HI\}$ in place of $\{H^o, I^o, I_2, HI\}$ (from $AB + B_2 = \{A^o, B^o, B_2, AB\}$).

  As a consequence of cell (1), the species $H_2$ does not appear in column $I^o$ of the literally printed table ($\{H^o, I^o, H_2, I_2, HI\} +_{\mathrm{printed}} I^o = \{H^o, I^o, I_2, HI\}$), so right reproduction fails at $I^o$ and the literally printed table does not form an $H_v$-group (nor is $\{I^o, I_2\}$ closed under $+_{\mathrm{printed}}$, because cells (2) and (3) produce $H^o$).
- **Lean 4 counterexample / discrepancy verification**:
  - `Papers.arxiv_1008_2438.printedHydrogenIodineHadd`: encodes all 25 cells of `main.tex` lines 196–203 verbatim on `HydrogenHalogenSpecies .I`.
  - `Papers.arxiv_1008_2438.printedHydrogenIodineHadd_eq_hadd_iff`: proves that `printedHydrogenIodineHadd x y = HyperAdd.hadd x y` holds for all pairs except `(.molH2, .radX)`, `(.molX2, .radX)`, `(.molX2, .molX2)`, and `(.molHX, .molX2)`.
  - `Papers.arxiv_1008_2438.molH2_notMem_hopRight_printedHydrogenIodineHadd`, `Papers.arxiv_1008_2438.not_isReproductive_printedHydrogenIodineHadd`, `Papers.arxiv_1008_2438.not_isComm_printedHydrogenIodineHadd`, `Papers.arxiv_1008_2438.not_isSubhypergroup_printedHydrogenIodineHadd`, and `Papers.arxiv_1008_2438.not_isHvGroup_printedHydrogenIodineHadd`: establish failure of right reproduction at $I^o$, non-commutativity, failure of the subhypergroup property on $\{I^o, I_2\}$, and failure of the $H_v$-group axioms for `printedHydrogenIodineHadd`.
- **Lean 4 repaired formalization**:
  - `Papers.arxiv_1008_2438.HydrogenHalogenSpecies.instHyperAdd`, `Papers.arxiv_1008_2438.hydrogenHalogenEquiv`, `Papers.arxiv_1008_2438.HydrogenHalogenSpecies.instAddMartyHypergroup`, `Papers.arxiv_1008_2438.HydrogenHalogenSpecies.instAddHvGroup`, `Papers.arxiv_1008_2438.isHvGroup_hydrogenHalogenSpecies`, and `Papers.arxiv_1008_2438.isAddSubhypergroup_hydrogen_and_ne_univ_iff`: formalize the faithful $A = H, B = X$ specialization of Table 1 for every halogen $X \in \{F, Cl, Br, I\}$ (including $X = I$), establishing its isomorphism with $(\mathcal{H}, +)$, its commutative Marty hypergroup and $H_v$-group structures, and its proper subhypergroups $\{H^o, H_2\}$ and $\{X^o, X_2\}$.

## Source & Attribution

- **Title**: *Chemical Examples in Hypergroups*
- **Authors**: Bijan Davvaz and Akbar Dehghan-Nezhad
- **Copyright**: Copyright © 2003–2010 Bijan Davvaz and Akbar Dehghan-Nezhad (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/1008.2438 (`arXiv:1008.2438v2`, submitted 2010-08-14; journal publication: *Ratio Mathematica*, Numero 14, 2003, pp. 71–74)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — summary: https://creativecommons.org/licenses/by/3.0/ ; full legal code: https://creativecommons.org/licenses/by/3.0/legalcode
- **Disclaimer of Warranties**: The original source work is licensed "as-is" without warranties or representations of any kind, express or implied, as set forth in Sections 5 and 6 (Disclaimer of Warranties and Limitation on Liability) of the CC BY 3.0 Legal Code (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1008_2438.lean` and `Papers/arxiv_1008_2438/ChemicalHypergroup.lean`) and accompanying documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, reaction tables, theorems, and proofs into machine-checked Lean 4 code and recording statement and typographical repairs where needed. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, hyperoperation tables, theorems, proof calculations, and corollaries in the compiled LaTeX source (`main.tex`, Sections 1–3) are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or open-conjecture assumptions.

- **Section 1.1 (Hypergroups and $H_v$-groups)**: Weak associativity, Vougiouklis $H_v$-groups, inclusion of Marty hypergroups in $H_v$-groups (along with a two-element non-associative commutative $H_v$-group separation witness), unpointed hypergroupoid homomorphisms and isomorphisms, and reproductive subhypergroups / $H_v$-subgroups are developed at full generality in `PaperLib/Algebra/Hyperstructure/HvGroup.lean` on top of `PaperLib/Algebra/Hyperstructure/{Defs,Basic}.lean`.
- **Section 2 (Preliminaries)**: Section 2.a gives descriptive organic-chemistry prose on free-radical chlorination of methane motivating the algebraic model in Section 3; Section 2.b introduces the diatomic halogen series $F, Cl, Br, I$, formalized as `Papers.arxiv_1008_2438.Halogen` and instantiated across the hydrogen–halogen reaction hypergroups in Section 3.
- **Section 3 (Chemical Hypergroups)**:
  - **Table 1 and Stoichiometry**: The five-species diatomic chain-reaction carrier $\mathcal{H} = \{A^o, B^o, A_2, B_2, AB\}$ (`Papers.arxiv_1008_2438.DiatomicSpecies`) is equipped directly with all 25 entries of Table 1 (`DiatomicSpecies.reactionHadd`), and shown to be equivalent to the stoichiometric atom-count dominance law $z \in x + y \iff c_A(z) \le c_A(x) + c_A(y) \land c_B(z) \le c_B(x) + c_B(y)$ (`DiatomicSpecies.mem_hadd_iff_count_le`).
  - **Main Theorem and Proof Samples**: $(\mathcal{H}, +)$ is proved to be an $H_v$-group (`DiatomicSpecies.instAddHvGroup`, `isHvGroup_diatomicSpecies`) and, more strongly, a strictly associative, commutative Marty hypergroup (`DiatomicSpecies.instAddMartyHypergroup`, `isMartyHypergroup_diatomicSpecies`, `isComm_diatomicSpecies`) with no scalar identity (`not_exists_isScalarId_diatomicSpecies`), together with all three ternary associativity calculations displayed in the proof.
  - **Subhypergroup Classification (Corollary)**: Both homonuclear two-element subsets $\mathcal{H}_1 = \{A^o, A_2\}$ and $\mathcal{H}_2 = \{B^o, B_2\}$ are verified to be subhypergroups (`isAddSubhypergroup_subH1`, `isAddSubhypergroup_subH2`), proved to be the unique *proper* subhypergroups (`isAddSubhypergroup_diatomic_and_ne_univ_iff`), and combined with the improper carrier $\mathcal{H}$ (`Set.univ`) to classify all three subhypergroups of $(\mathcal{H}, +)$ (`isAddSubhypergroup_diatomic_iff`).
  - **Hydrogen–Halogen Family and $B = I$ Table**: For every halogen $X \in \{F, Cl, Br, I\}$, the $A = H, B = X$ reaction system (`HydrogenHalogenSpecies X`) is proved canonically isomorphic to $(\mathcal{H}, +)$ (`hydrogenHalogenEquiv X`), inheriting Marty hypergroup and $H_v$-group structures and the proper subhypergroup classification $\{H^o, H_2\}, \{X^o, X_2\}$. In addition, the literal printed $B = I$ table (`printedHydrogenIodineHadd`) is compared cell-by-cell against the faithful $A = H, B = I$ substitution (`printedHydrogenIodineHadd_eq_hadd_iff`).

See `## Formalization Notes` for details on the omitted qualifier *proper* in the Section 3 Corollary and the four typographical symbol substitutions in the displayed $B = I$ table.

## Section-to-Module Correspondence

| Paper section (`main.tex` in `arXiv:1008.2438v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.1 Hyperoperations, associativity, Marty hypergroups (lines 40–58) | `PaperLib/Algebra/Hyperstructure/Defs.lean` | `Hyperop.hopLeft`, `Hyperop.hopRight`, `Hyperop.hopSet`, `Hyperop.IsTotal`, `Hyperop.IsAssoc`, `Hyperop.IsReproductive`, `HyperAdd`, `AddMartyHypergroup` |
| §1.1 Weak associativity, $H_v$-groups, subhypergroups / $H_v$-subgroups (lines 58–69) | `PaperLib/Algebra/Hyperstructure/HvGroup.lean` | `Hyperop.IsWeakAssoc`, `Hyperop.IsHvGroup`, `AddHvGroup`, `AddMartyHypergroup.instAddHvGroup`, `IsAddSubhypergroup`, `AddHvSubgroup`, `AddHypergroupoidEquiv` |
| §2.b Halogens $F, Cl, Br, I$ (lines 112–128) | `Papers/arxiv_1008_2438/ChemicalHypergroup.lean` | `Papers.arxiv_1008_2438.Halogen`, `Papers.arxiv_1008_2438.card_halogen` |
| §3 Table 1 for $\mathcal{H} = \{A^o, B^o, A_2, B_2, AB\}$ (lines 134–160) | `Papers/arxiv_1008_2438/ChemicalHypergroup.lean` | `Papers.arxiv_1008_2438.DiatomicSpecies`, `DiatomicSpecies.reactionHadd`, `DiatomicSpecies.instHyperAdd`, `DiatomicSpecies.countA`, `DiatomicSpecies.countB`, `DiatomicSpecies.mem_hadd_iff_count_le` |
| §3 Theorem & ternary hypersum samples (lines 162–188) | `Papers/arxiv_1008_2438/ChemicalHypergroup.lean` | `DiatomicSpecies.instAddMartyHypergroup`, `DiatomicSpecies.instAddHvGroup`, `Papers.arxiv_1008_2438.isHvGroup_diatomicSpecies`, `DiatomicSpecies.haddRight_hadd_molAB_molA2_molB2`, `DiatomicSpecies.haddRight_hadd_molAB_radA_radA`, `DiatomicSpecies.haddRight_hadd_molA2_radB_molB2` |
| §3 Corollary on subhypergroups (lines 190–191) | `Papers/arxiv_1008_2438/ChemicalHypergroup.lean` | `Papers.arxiv_1008_2438.subH1`, `Papers.arxiv_1008_2438.subH2`, `Papers.arxiv_1008_2438.isAddSubhypergroup_diatomic_and_ne_univ_iff`, `Papers.arxiv_1008_2438.isAddSubhypergroup_diatomic_iff`, `Papers.arxiv_1008_2438.not_forall_isAddSubhypergroup_eq_subH1_or_subH2` |
| §3 Hydrogen–halogen specialization & $B = I$ table (lines 192–205) | `Papers/arxiv_1008_2438/ChemicalHypergroup.lean` | `Papers.arxiv_1008_2438.HydrogenHalogenSpecies`, `Papers.arxiv_1008_2438.hydrogenHalogenEquiv`, `Papers.arxiv_1008_2438.isHvGroup_hydrogenHalogenSpecies`, `Papers.arxiv_1008_2438.printedHydrogenIodineHadd`, `Papers.arxiv_1008_2438.printedHydrogenIodineHadd_eq_hadd_iff`, `Papers.arxiv_1008_2438.not_isHvGroup_printedHydrogenIodineHadd` |
| Paper umbrella | `Papers/arxiv_1008_2438.lean` | Re-exports `Papers.arxiv_1008_2438.ChemicalHypergroup` |
