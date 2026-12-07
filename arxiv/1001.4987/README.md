# The Complexity of Approximating Bounded-Degree Boolean #CSP

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Martin E. Dyer, Leslie Ann Goldberg, Markus
Jalsenius, and David Richerby, *"The Complexity of Approximating Bounded-Degree Boolean #CSP
(Extended Abstract)"* (`arXiv:1001.4987`, STACS 2010), verified unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom
axioms or megatheorems.

## Source & Attribution

- **Title**: *The Complexity of Approximating Bounded-Degree Boolean #CSP (Extended Abstract)*
- **Author(s)**: Martin E. Dyer, Leslie Ann Goldberg, Markus Jalsenius, David Richerby
- **Copyright**: Copyright © 2010 Martin E. Dyer, Leslie Ann Goldberg, Markus Jalsenius, David Richerby (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.4987 (`arXiv:1001.4987v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external complexity-theoretic results invoked in the paper—including the unbounded-degree
`#CSP(Γ)` trichotomy of Dyer–Goldberg–Jerrum (2007), the Stockmeyer-style AP-reduction from
`#SAT` to `#CSP(Γ)` via `NP`-completeness of `SAT`, the downward self-reducibility collapse
`SAT ∈ BPP → NP = RP`, and the Dyer–Frieze–Jerrum (2002) inapproximability of counting
independent sets in graphs of maximum degree 25 (via Håstad's PCP theorem from `CslibFrontier`,
seeded random 5-matching expanders, and the degree-25 bipartite blowup)—are proved directly
under standard Lean axioms.

## Formalized Results

| Source item (`dyer.tex`) | Lean declaration(s) (in `Papers.arxiv_1001_4987`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thrm:degree-1`, `dyer.tex:501`) | `thrm_degree_one` | `DegreeOneAndAffine.lean` |
| Lemma 2 (`lemma:IMconj-implies`, `dyer.tex:577`) | `lemma_IMconj_implies` | `Relations.lean` |
| Lemma 3 (`lemma:conj-norm`, `dyer.tex:592`) | `lemma_conj_norm_OR`, `lemma_conj_norm_NAND`, `empty_rel_not_unique_normalized` | `Relations.lean` |
| Lemma 4 (`lemma:ORconj-OR`, `dyer.tex:605`) | `lemma_ORconj_OR`, `lemma_NANDconj_NAND` | `Relations.lean` |
| Proposition 5 (`prop:OR-monotone`, `dyer.tex:624`) | `prop_OR_monotone`, `prop_NAND_antitone` | `Relations.lean` |
| Proposition 6 (`prop:bound-unbound`, `dyer.tex:663`) | `prop_bound_unbound` | `PropSix.lean` |
| Lemma 7 (`lemma:proj-eq`, `dyer.tex:671`) | `lemma_proj_eq` | `SimEq.lean` |
| Lemma 8 (`lemma:valid-eq`, `dyer.tex:744`) | `lemma_valid_eq` | `SimEqOrNand.lean` |
| Lemma 9 (`lemma:OR-NAND-eq`, `dyer.tex:757`) | `lemma_OR_NAND_eq` | `SimEqOrNand.lean` |
| Lemma 10 (`lemma:OR-OR`, `dyer.tex:776`) | `lemma_OR_OR` | `Trichotomy.lean` |
| Theorem 11 (`thrm:trichotomy`, `dyer.tex:893`) | `thrm_trichotomy` | `Trichotomy.lean` |
| Theorem 12 (`thrm:unbounded`, `dyer.tex:911`) | `thrm_unbounded` | `UnboundedComplexity.lean` |
| Proposition 13 (`prop:im-bis`, `dyer.tex:932`) | `prop_im_bis` | `HypergraphReductions.lean` |
| Proposition 14 (`prop:HIS-to-ORconj`, `dyer.tex:939`) | `prop_HIS_to_ORconj`, `prop_HIS_to_ORconj_lang` | `HypergraphReductions.lean` |
| Proposition 15 (`prop:ORconj-to-HIS`, `dyer.tex:946`) | `prop_ORconj_to_HIS`, `prop_ORconj_to_HIS_lang` | `PropFifteen.lean` |
| Theorem 16 (`theorem:complexity`, `dyer.tex:953`) | `theorem_complexity` | `ComplexityClassification.lean` |
| Corollary 17 (`cor:main`, `dyer.tex:1003`) | `cor_main`, `numISd_25_not_mem_FPRAS`, `numWHISd_not_mem_FPRAS` | `HardnessDeg25.lean` |

Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all four regimes of
Theorem 16 and Corollary 17 are verified in `Papers.arxiv_1001_4987.headline_classification_nonvacuous`
(`HardnessDeg25.lean`).

## Module Organization

- `Defs.lean`: Boolean relations, `Affine` / `IM-conj` / `OR-conj` / `NAND-conj` classes,
  degree-bounded `#CSP_d(Γ)`, `#BIS`, `#w-HIS_d`, `#IS_d`, polynomial-time encodings, and total
  decoders.
- `Relations.lean`: Algebraic characterizations, Lemmas 2–4, Proposition 5, relation width and
  maximum variable occurrence.
- `APReduction.lean`, `ComplexityCollapse.lean`: Approximation-preserving reductions (`≤_AP`,
  `≡_AP`), transitivity, `FPRAS` closure under AP-reductions, `SAT ∈ BPP → NP = RP`, and
  `#SAT ∈ FPRAS → NP = RP`.
- `DegreeOneAndAffine.lean`: Theorem 1 (`#CSP_1(Γ) ∈ FP`) and Gaussian-elimination counting for
  affine `#CSP(Γ)` / `#CSP_d(Γ)`.
- `SimEq.lean`, `SimEqOrNand.lean`, `Trichotomy.lean`: Gadgets for simulating equality, Lemmas
  7–10, and Theorem 11.
- `PropSixGadgets.lean`, `PropSix.lean`: Balanced-tree degree reduction and Proposition 6.
- `StockmeyerAP.lean`, `BISBlowup.lean`, `UnboundedGadgets.lean`, `PinAmpGadget.lean`,
  `UnboundedIM.lean`, `UnboundedComplexity.lean`: Self-contained proof of Theorem 12
  (Dyer–Goldberg–Jerrum 2007).
- `HypergraphReductions.lean`, `PropFifteen.lean`, `ComplexityClassification.lean`: Propositions
  13–15 and Theorem 16.
- `SeededPerm.lean`, `ExpanderMatchings.lean`, `Deg6GapIS.lean`, `Deg6GapISAnalysis.lean`,
  `DFJ25Analytic.lean`, `DFJ25Blowup.lean`, `DFJ25Expectation.lean`, `HardnessDeg25.lean`:
  Self-contained proof of Dyer–Frieze–Jerrum (2002) inapproximability for `#IS_25` and `#w-HIS_d`
  (`w ≥ 2, d ≥ 25`), Corollary 17, and non-vacuity witnesses.

## Formalization Notes

- **Uniqueness of normalized `OR-conj` / `NAND-conj` representations for the empty relation
  (Lemma 3, `dyer.tex:592-596`, `arXiv:1001.4987`)**: Lemma 3 states that every `R ∈ OR-conj`
  (respectively `NAND-conj`) has a unique normalized representation as a conjunction of unary pins
  and minimal `OR` (respectively `NAND`) clauses of size at least two. When `R = ∅`, any
  contradictory pinning pair (for example, `pins0 = {0}, pins1 = {0}` versus `pins0 = {1},
  pins1 = {1}` on arity `r = 2`, both with empty clause set) satisfies the syntactic
  normalization conditions and defines the empty relation `∅`. The compiling witness
  `Papers.arxiv_1001_4987.empty_rel_not_unique_normalized` (`Relations.lean`) exhibits two
  distinct normalized `ORConjFormula 2` formulas defining `∅`. Requiring `R.Nonempty` restores
  exact existence and uniqueness, formalized in `Papers.arxiv_1001_4987.lemma_conj_norm_OR` and
  `Papers.arxiv_1001_4987.lemma_conj_norm_NAND`. All downstream results handle the empty
  relation cleanly (setting `relWidth ∅ = 0` and `relMaxVarOcc ∅ = 0`, and noting `∅` is affine).
