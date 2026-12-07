# FO(FD): Extending Classical Logic with Rule-Based Fixpoint Definitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"FO(FD): Extending classical logic with rule-based fixpoint definitions"* by Ping Hou, Broes De Cat, and Marc Denecker (`arXiv:1007.3819v1`, DOI `10.1017/S1471068410000293`). All definitions, theorems, worked examples, counterexamples, and repairs are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *FO(FD): Extending classical logic with rule-based fixpoint definitions*
- **Author(s)**: Ping Hou, Broes De Cat, Marc Denecker
- **Copyright**: Copyright © 2010 Ping Hou, Broes De Cat, Marc Denecker (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1007.3819v1 (`arXiv:1007.3819v1`); DOI: https://doi.org/10.1017/S1471068410000293
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Libraries

Every compiled mathematical definition, proposition, theorem, corollary, worked example, and the Section 5 fairness fixpoint definition in `main.tex` is formalized inside `namespace Papers.arxiv_1007_3819`. Section 5's empirical solver-timing benchmark (`main.tex:496-518`, Table 1 / Figure 1) reports experimental Yices2 runtimes rather than a mathematical theorem and is outside the scope of formal proof; the underlying fairness fixpoint definition (`main.tex:484-493`) is formalized in full and connected end-to-end to Theorem 4.7.

The formalization builds directly on canonical upstream libraries:

- **`Mathlib`**: `FirstOrder.Language` syntax and semantics (`Mathlib.ModelTheory.Semantics`), Knaster–Tarski complete-lattice fixpoints (`Mathlib.Order.FixedPoints`, `Mathlib.Order.CompleteLattice.Basic`), well-founded sets (`Mathlib.Order.WellFoundedSet`), Cantor pairing (`Mathlib.Data.Nat.Pairing`), and transitive closures (`Mathlib.Logic.Relation`).
- **`Cslib`**: three-valued Kleene logic (`Cslib.Logics.Kleene.Basic`) for the well-founded semantics of generalized inductive definitions in `FOIDComparison.lean`.
- **`CslibFrontier`**: finite-lattice fixpoint iteration theorems (`CslibFrontier.Foundations.Order.FiniteFixedPoint`, `lfp_eq_iterate_bot` / `gfp_eq_iterate_top`) for propositional fixpoint evaluation in `PropositionalFD.lean`.

## Module Structure

All 18 submodules are re-exported by `Papers/arxiv_1007_3819.lean`:

| Module | Summary |
| :--- | :--- |
| `SyntaxSemantics.lean` | Section 2: `FO(FD)` syntax, well-formedness, Knaster–Tarski semantics, monotonicity/congruence, theories, and theory equivalence (Definitions 2.1, 2.3, 2.5, 2.6). |
| `FOIDComparison.lean` | Section 3: `FO(ID)` generalized inductive definitions, three-valued Kleene well-founded semantics (Definitions 3.1, 3.3), `GID.toFD` translation, and literal counterexample to Theorem 3.5 for non-total GIDs. |
| `TheoryTranslation.lean` | Section 3: sharp repairs of Theorem 3.5 (`GID.theorem_3_5_repaired_bijection` and `GID.theorem_3_5_total_gid_bijection`), full `FO(ID)`-to-`FO(FD)` theory equivalence (`foidTheory_to_fofdTheory_equiv`), and `gidDefinable_imp_fdDefinable`. |
| `ExpressivenessBase.lean` | Section 3: diagonalization setup on `(ℕ, 0, s)` (`DiagRel`, NNF formulas, Cantor-pairing Gödel encoding `encodeNNF`, and `diagRelation`). |
| `ExpressivenessUniv.lean` | Section 3: universal alternating depth-2 `FO(FD)` truth construction over `univLang` and proof that `diagRelation` is `FO(FD)`-definable (`diagRelation_fdDefinable`). |
| `Expressiveness.lean` | Section 3: quantifier-free packing lemma, proof that `diagRelation` is not `FO(ID)`-definable, and unconditional strict expressiveness separation (Corollary 3.6). |
| `PropositionalFD.lean` | Sections 2.3 & 4.2.1: propositional `PC(FD)` syntax/semantics, finite-iteration characterization, Clark completion (`PropFD.completion`), and `PropFD.models_imp_completion`. |
| `Grounding.lean` | Section 4.1: finite-domain grounding for function-free `FO(FD)` (Definition 4.1, Proposition 4.2: `models_iff_ground`, `satisfiableOn_iff_ground_satisfiable`). |
| `DefNF.lean` | Section 2.3: Definitional Normal Form (`DefNFFD`), Tseitin transformation (`PropFD.toDefNF`), well-formedness, and model preservation (`PropFD.toDefNF_models_iff`). |
| `DifferenceLogicBase.lean` | Section 4.2: `PC(DL)` syntax/semantics, floating-ground translation, level mappings (Definition 4.4), Section 4.2.4 aggregate reduction (`dlGtMaxPos`–`dlGeMinNeg`, `Finset.max'`/`min'` equivalence), and complement duality `DefNFFD.dual`. |
| `SingleLevelDL.lean` | Sections 4.2.2–4.2.3: repaired single-level `PC(DL)` reduction (`singleLevelDL`) and exact equivalence at alternating depth `≤ 2` (Proposition 4.5: `singleLevelDL_equiv_of_altDepthLeTwo`). |
| `SingleLevelCounterexamples.lean` | Section 4.2.3: compiling counterexamples to literal Equations (6) & (8), to single-level reduction on same-kind depth-2 definitions, and to single-level reduction on alternating depth-3 definitions. |
| `LexicographicDL.lean` | Section 4.2.3: arbitrary-depth lexicographic `PC(DL)` reduction (`lexDLReduction`), lexicographic order lemmas, and soundness. |
| `Theorem47.lean` | Section 4.2.3: completeness and full equivalence of `lexDLReduction` (`lexDLReduction_equiv`), end-to-end `FO(FD)`-to-`PC(DL)` reduction (`pcfdToDL`, `theorem_4_7_model_of_dl`, `theorem_4_7_fofd_to_dl_models_iff`, `theorem_4_7_fofd_to_dl_satisfiable_iff`), and single-level specialization at alternating depth `≤ 2`. |
| `SCCOptimization.lean` | Section 4.2.5: dependency graph, strongly connected components, topological ranking, partial-level-mapping equivalence for `lexDLSCC` (Proposition 4.8: `proposition_4_8_lex_scc_equiv`), and acyclic Clark-completion sufficiency (`comp_models_iff_of_acyclic`). |
| `StrongConstraints.lean` | Sections 4.2.5–4.2.6: Proposition 4.8 for single-level `singleLevelDLSCC` (`proposition_4_8_singleLevel_scc_equiv`), counterexample to literal Eq. (9) on empty-defined-body rules (`eq9_empty_body_counterexample`), and repaired stronger conjunctive constraints (`strongConjLFD_equiv_of_flat_lfp`). |
| `Examples.lean` | Sections 2–3 worked examples and finite/infinite witnesses: Examples 2.2, 2.4, 2.7, 3.2, and 3.4. |
| `FairnessExamples.lean` | Sections 4–5 worked examples and end-to-end witnesses: Example 4.3 (2 FD models vs 5 completion models), Example 4.6 (strict vs non-strict subdefinition levels), and the Section 5 fairness formula (`section5FairnessFD_models_iff` and Theorem 4.7 witness). |

## Formalized Results

All identifiers below are in `namespace Papers.arxiv_1007_3819`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:142`) — Fixpoint definitions (LFD/GFD) | `FixpointKind`, `Rule`, `FixpointDef`, `FixpointDef.WellFormed` | Faithful |
| Example 2.2 & Example 2.4 (`main.tex:165, 204`) — Infinite `R`-reachability | `example22FD`, `example22FD_wellFormed`, `example22FD_models_iff`, `example22_witness_fin3` | Faithful (see Note 6) |
| Definition 2.3 (`main.tex:198`) — Model of a fixpoint definition | `FixpointDef.fdOp`, `FixpointDef.fdVal`, `FixpointDef.Models` | Faithful |
| Definition 2.5 (`main.tex:208`) — Model of an `FO(FD)` theory | `FOFDTheory`, `FOFDTheory.Models`, `FOFDTheory.SatisfiableOn` | Faithful |
| Definition 2.6 (`main.tex:212`) — Equivalence of theories | `TheoriesEquivalent` | Faithful |
| Section 2.3 (`main.tex:217-241`) — `PC(FD)` & Definitional Normal Form | `PropFD`, `PCFDTheory`, `DefNFFD`, `PropFD.toDefNF`, `PropFD.toDefNF_wellFormed`, `PropFD.toDefNF_models_iff` | Faithful |
| Example 2.7 (`main.tex:228`) — Propositional nested FD (2 models) | `example27FD`, `example27FD_wellFormed`, `example27FD_models_iff` | Faithful |
| Definition 3.1 (`main.tex:248`) — Generalized inductive definitions (`FO(ID)`) | `GID`, `gidPsi`, `gidStable`, `wfLower`, `wfUpper`, `GID.Models`, `FOIDTheory` | Faithful |
| Example 3.2 (`main.tex:259`) — Even/Odd GID on `(ℕ, 0, s)` | `example32GID`, `natEvenOddStruct`, `example32GID_wfModel_nat`, `example32GID_models_nat` | Faithful |
| Definition 3.3 (`main.tex:269`) — Translation `Δ_D` of a GID to `FO(FD)` | `GID.toFD`, `GID.toFD_wellFormed`, `GID.toFD_val_eq_wfModel` | Faithful |
| Example 3.4 (`main.tex:275`) — Translated Even/Odd FD | `example34_toFD_models_nat` | Faithful |
| Theorem 3.5 (`main.tex:285`) — `FO(ID)`-to-`FO(FD)` model bijection & theory equivalence | `GID.theorem_3_5_literal_counterexample`, `GID.theorem_3_5_repaired_bijection`, `GID.theorem_3_5_total_gid_bijection`, `foidTheory_to_fofdTheory_equiv`, `gidDefinable_imp_fdDefinable` | Clarified & repaired (Note 1) |
| Corollary 3.6 (`main.tex:292`) — `FO(FD)` is strictly more expressive than `FO(ID)` | `diagRelation_fdDefinable`, `diagRelation_not_gidDefinable`, `corollary_3_6_strict_expressiveness` | Faithful |
| Definition 4.1 (`main.tex:314`) — Grounding of function-free `FO(FD)` | `GroundAtom`, `groundFD`, `groundTheory` | Faithful |
| Proposition 4.2 (`main.tex:332`) — Grounding preserves models & satisfiability | `groundFD_models_iff`, `models_iff_ground`, `satisfiableOn_iff_ground_satisfiable` | Faithful |
| Section 4.2.1 (`main.tex:342-348`) — Clark completion | `PropFD.completion`, `PropFD.completion_iff`, `PropFD.models_imp_completion` | Faithful |
| Example 4.3 (`main.tex:350`) — FD models (2) vs completion models (5) | `example43FD`, `example43FD_models_iff`, `example43FD_completion_iff`, `example43FD_model_counts` | Faithful |
| Definition 4.4 (`main.tex:368`) — Level mapping | `LevelMap` | Faithful |
| Equations (3)–(4) (`main.tex:390-391, 472`) — Floating-ground zero constraints | `SingleDLVar`, `singleLevelZeroConstraints`, `singleLevelZeroConstraints_models_iff` | Faithful (Note 2) |
| Section 4.2.4 (`main.tex:444-458`) — Aggregate-to-`PC(DL)` reduction | `dlGtMaxPos`, `dlGtMinPos`, `dlGtMaxNeg`, `dlGtMinNeg`, `dlGtMaxPos_iff_finset_max'`, `dlGtMinPos_iff_finset_min'` | Faithful |
| Proposition 4.5 (`main.tex:424`) — Single-level `PC(DL)` equivalence | `singleLevelDL`, `singleLevelDL_equiv_of_altDepthLeTwo`, `eq6_eq8_literal_counterexample`, `singleLevelDL_counterexample_depth2_sameKind`, `singleLevelDL_counterexample_depth3_alternating` | Clarified & repaired (Notes 3 & 4) |
| Example 4.6 (`main.tex:428`) — Single-level satisfiability vs strict subdef failure | `example46DefNF`, `example46_models_iff`, `example46_singleLevelDL_sat`, `example46_strict_subdef_unsat` | Faithful |
| Theorem 4.7 (`main.tex:439`) — Full `FO(FD)`-to-`PC(DL)` satisfiability & model reduction | `lexDLReduction`, `lexDLReduction_equiv`, `pcfdToDL`, `theorem_4_7_model_of_dl`, `theorem_4_7_fofd_to_dl_models_iff`, `theorem_4_7_fofd_to_dl_satisfiable_iff`, `theorem_4_7_singleLevel_of_altDepthLeTwo` | Clarified & repaired (Note 4) |
| Proposition 4.8 (`main.tex:465`) — Partial level-mapping / SCC optimization | `proposition_4_8_lex_scc_equiv`, `proposition_4_8_singleLevel_scc_equiv`, `proposition_4_8_singleLevel_scc_models_iff`, `comp_models_iff_of_acyclic` | Faithful |
| Section 4.2.6 Eq. (9) (`main.tex:475-477`) — Stronger conjunctive LFD constraints | `literalEq9`, `eq9_empty_body_counterexample`, `strongConjLFDConstraint`, `strongConjLFD_equiv_of_flat_lfp` | Clarified & repaired (Note 5) |
| Section 5 (`main.tex:484-493`) — Fairness formula & end-to-end witness | `section5FairnessFD`, `section5FairnessFD_wellFormed`, `section5FairnessFD_models_iff`, `section5Fairness_witness_fin3`, `section5Fairness_fofdToDL_witness_fin3` | Faithful |

## Formalization Notes

During formal verification of `main.tex` (`arXiv:1007.3819v1`), five statement-level discrepancies between the literal preprint formulas and the intended mathematical claims (plus one prose slip in Example 2.4) were identified, witnessed by compiling counterexamples under standard Lean axioms, and paired with sharp repairs that recover every downstream theorem:

1. **Theorem 3.5 (`main.tex:285`) — Non-total GIDs and the complement condition `P^¬ = ¬P`**:
   The literal statement of Theorem 3.5 asserts a one-to-one correspondence between `Σ`-models of an arbitrary GID `D` and `Σ'`-models of `Δ_D` alone (`GID.toFD`). However, when `D`'s well-founded model on an interpretation is non-total (for instance, the liar rule `P ← ¬P` over a unit domain), `D` has no two-valued models (`GID.Models`), whereas `Δ_D` admits a two-valued model interpreting both `P` and `P^¬` as `False` (`GID.toFD_val_eq_wfModel` shows `Δ_D` evaluates `P` to the lower bound `wfLower` and `P^¬` to `¬ wfUpper`).
   - *Counterexample*: `Papers.arxiv_1007_3819.GID.theorem_3_5_literal_counterexample` (`FOIDComparison.lean`).
   - *Sharp repairs*:
     - Adding the first-order complement sentences `∀ x, P^¬(x) ↔ ¬P(x)` for every defined predicate `P` yields the exact bijection for *every* GID (`Papers.arxiv_1007_3819.GID.theorem_3_5_repaired_bijection`, `TheoryTranslation.lean`), which in turn gives full theory-level equivalence `Papers.arxiv_1007_3819.foidTheory_to_fofdTheory_equiv` for all `FO(ID)` theories.
     - Restricting to total GIDs (`∀ I, D.IsTotalOn I`) recovers the exact bijection with `Δ_D` alone (`Papers.arxiv_1007_3819.GID.theorem_3_5_total_gid_bijection`, `TheoryTranslation.lean`).

2. **Equations (3)–(4) (`main.tex:390-391, 472`) — Floating-ground encoding of `l(h) = 0`**:
   As noted in Section 4.2.6 (`main.tex:472`), raw constant equalities `l(h) = 0` are not pure difference-logic atoms `x - y ≤ c`. Following Section 4.2.6, the single-level reduction `singleLevelDL` introduces a distinguished floating-ground integer variable (`none : SingleDLVar α`) and encodes `l(h) = 0` as `l(h) = z₀` (`DLFormula.dlEq`), making every generated formula a pure difference-logic formula (`DLFormula.eval_shift` confirms shift invariance). By contrast, the arbitrary-depth lexicographic reduction `lexDLReduction` (`LexDLVar α := Bool × ℕ × α`) omits zero constraints altogether.

3. **Equations (6) & (8) (`main.tex:407, 417`) — Disjunctive LFD and conjunctive GFD rule constraints**:
   In the literal text of Equation (6) (LFD disjunctive rule `h ← d₁ ∨ ⋯ ∨ d_n`) and Equation (8) (GFD conjunctive rule `h ← d₁ ∧ ⋯ ∧ d_n`), the disjunction on the right-hand side includes a middle disjunct `⋁_{d ∈ BL_def(Δ, r)} d` (respectively `⋁_{d ∈ BL_def(∇, r)} ¬d`) without any level inequality. Whenever a defined body literal holds (`True` in LFD, `False` in GFD), this middle disjunct makes the constraint trivially true and allows unsupported positive/negative cycles (e.g., `⌊ p ← p ∨ q, q ← p ∨ q ⌋` with `p = q = True`, and `⌈ q ← q ∧ p ⌉` from Example 4.3 with `q = p = False`).
   - *Counterexample*: `Papers.arxiv_1007_3819.eq6_eq8_literal_counterexample` (`SingleLevelCounterexamples.lean`).
   - *Sharp repair*: Dropping the unguarded middle disjunct (keeping the open-literal escape disjunct `⋁_{l ∈ BL_open} l` for Equation (6), and `⋁_{l ∈ BL_open} ¬l` for Equation (8), together with the level-constrained defined-literal disjunct) makes Equations (5)–(8) sound and complete at alternating depth `≤ 2` (`Papers.arxiv_1007_3819.singleLevelDL_equiv_of_altDepthLeTwo`, `SingleLevelDL.lean`).

4. **Proposition 4.5 & Theorem 4.7 (`main.tex:422-441`) — Single-level `≥`-relaxation beyond alternating depth 2**:
   The text of Section 4.2.3 (`main.tex:422`, together with the author's inline note `%TODO is it correct now?` at `main.tex:440`) proposes handling nested subdefinitions by keeping one integer level variable per definition and relaxing subdefinition rules from `>` to `≥`.
   - At **alternating depth `≤ 2`** (a top-level LFD/GFD whose immediate subdefinitions are flat and of the opposite fixpoint kind, which includes all examples in the paper — Examples 2.2, 2.7, 3.4, 4.3, 4.6, and the Section 5 fairness formula), the repaired single-level encoding is sound and complete (`Papers.arxiv_1007_3819.singleLevelDL_equiv_of_altDepthLeTwo`, `Papers.arxiv_1007_3819.theorem_4_7_singleLevel_of_altDepthLeTwo`).
   - Beyond alternating depth 2, the single-level `≥`-relaxation is unsound in both directions of generalization:
     - *Same-kind nesting at depth 2* (`⌊ a ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌋`): setting `a = c = d = True` satisfies all single-level constraints even though the unique model is `a = c = d = False` (`Papers.arxiv_1007_3819.singleLevelDL_counterexample_depth2_sameKind`, `SingleLevelCounterexamples.lean`).
     - *Alternating nesting at depth 3* (`⌊ a ← b, ⌈ b ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌉ ⌋`): setting `a = b = c = d = True` satisfies all single-level constraints while the unique model is `a = b = c = d = False` (`Papers.arxiv_1007_3819.singleLevelDL_counterexample_depth3_alternating`, `SingleLevelCounterexamples.lean`).
   - *Arbitrary-depth repair*: Replacing scalar levels on a single node by depth-indexed lexicographic integer tuples (`LexDLVar`, `lexDLReduction`) yields a polynomial-size pure `PC(DL)` reduction that is exact for **arbitrary nesting depth** (`Papers.arxiv_1007_3819.lexDLReduction_equiv`, `Papers.arxiv_1007_3819.theorem_4_7_fofd_to_dl_models_iff`, `Papers.arxiv_1007_3819.theorem_4_7_fofd_to_dl_satisfiable_iff`, `Papers.arxiv_1007_3819.proposition_4_8_lex_scc_equiv`).

5. **Section 4.2.6 Equation (9) (`main.tex:475-477`) — Stronger conjunctive constraint on base rules**:
   Equation (9) strengthens the conjunctive LFD constraint by adding `h ⊃ ⋁_{d ∈ BL_def(Δ, r)} (l(h) = l(d) + 1 ∧ d)`. When a rule has no defined body literals (`BL_def(Δ, r) = ∅`, such as a base fact `a ← ⊤` or an open-atom rule `a ← b`), the empty disjunction evaluates to `⊥`, forcing `¬h` and destroying valid models (`a = True`).
   - *Counterexample*: `Papers.arxiv_1007_3819.eq9_empty_body_counterexample` (`StrongConstraints.lean`).
   - *Sharp repair*: Pinning `l(h) = z₀ + 1` when `BL_def(Δ, r) = ∅` and otherwise enforcing `⋁_{d ∈ BL_def(Δ, r)} (l(h) = l(d) + 1 ∧ d)` (`Papers.arxiv_1007_3819.strongConjLFDConstraint`) preserves exact model equivalence for flat LFDs (`Papers.arxiv_1007_3819.strongConjLFD_equiv_of_flat_lfp`, `StrongConstraints.lean`).

6. **Example 2.4 (`main.tex:204-206`) — Prose inversion of "least" and "greatest"**:
   The prose of Example 2.4 remarks *"iteratively computing a least (for `P`) and a greatest fixpoint (for `Q`)"*, whereas the actual fixpoint definition in Example 2.2 (`main.tex:166-170`) has outer greatest fixpoint `P` and inner least fixpoint `Q`. The formalization follows the formal definition in Example 2.2 and proves the exact stated Büchi-reachability characterization (`Papers.arxiv_1007_3819.example22FD_models_iff`, `Examples.lean`).
