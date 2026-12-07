# Collapsing and Separating Completeness Notions under Average-Case and Worst-Case Hypotheses

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xiaoyang Gu, John M. Hitchcock, and A. Pavan, *Collapsing and
Separating Completeness Notions under Average-Case and Worst-Case Hypotheses* (STACS 2010,
`arXiv:1001.0117`).

Every compiled definition, assumption, observation, lemma, and theorem of `arXiv:1001.0117` is
formalized and proved without `sorry` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers,
including full self-contained proofs of the external preliminary theorems cited in Section 2 and
Section 4 (`theorem_2mctheorem`, `theorem_fs_bh`, `theorem_pseudorandom`, `lemma_sparselemma`,
and Pippenger–Fischer `O(T log T)` oblivious simulation).

## Source & Attribution

- **Title**: *Collapsing and Separating Completeness Notions under Average-Case and Worst-Case Hypotheses*
- **Author(s)**: Xiaoyang Gu, John M. Hitchcock, A. Pavan
- **Copyright**: Copyright © 2010 Xiaoyang Gu, John M. Hitchcock, A. Pavan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.0117 (`arXiv:1001.0117v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Mapping

All declarations live in `namespace Papers.arxiv_1001_0117` and are exported by
`Papers/arxiv_1001_0117.lean`.

| Paper item (`file.tex:line`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Definition: `t(n)`-time 2-approximable & io-lengthwise 2-approximable (`section2.tex:34-43`) | `TwoApproximatesAt`, `IsTwoApproximable`, `IsIOLengthwiseTwoApproximable` | `Defs.lean` |
| Theorem (`\label{2mctheorem}`, `section2.tex:48-51`) | `theorem_2mctheorem` | `TwoApprox.lean` |
| Theorem (`\label{fs-bh}`, `section2.tex:60-66`) | `andTupleLang`, `theorem_fs_bh` | `Defs.lean`, `InstanceCompression.lean` |
| Definition: `s`-secure function (`section2.tex:78-84`) | `IsCircuitSecureAt`, `IsCircuitSecure` | `Defs.lean` |
| Definition: `s(n)`-secure one-way permutation (`section2.tex:86-90`) | `IsSecureOneWayPermutation` | `Defs.lean` |
| Definition: pseudorandom generator family (`section2.tex:97-104`) | `IsPRGFamily` | `Defs.lean` |
| Theorem (`\label{lm:pseudorandom}`, `section2.tex:109-114`) | `theorem_pseudorandom` | `SubexpPRG.lean` |
| Hypothesis 1 (`li.tex:6-7`) | `Hypothesis1` | `Defs.lean` |
| Hypothesis 2 (`li.tex:12-13`) | `Hypothesis2` | `Defs.lean` |
| Hypothesis 3 (`li.tex:20-22`) | `Hypothesis3` | `Defs.lean` |
| Theorem (`\label{NPthm}`, `li.tex:34-39`) | `theorem_NPthm` | `LengthIncreasingHyp3.lean` |
| Lemma (`\label{NPlemma}`, `li.tex:61-63`) | `lemma_NPlemma` | `LengthIncreasingHyp3.lean` |
| Theorem (Hypothesis 1 → `P/poly` LI completeness, `li.tex:161-165`) | `theorem_hyp1_length_increasing` | `LengthIncreasingHyp1.lean` |
| Theorem (Hypothesis 2 → `P/poly` LI completeness, `li.tex:173-177`) | `theorem_hyp2_length_increasing`, `theorem_hyp2_coNP` | `LengthIncreasingHyp2.lean` |
| Lemma (honest pair `(x_n, z_n)`, `li.tex:208-212`) | `lemma_hyp2_honest_pair` | `LengthIncreasingHyp2.lean` |
| Lemma (honesty of `h` on `S`, `li.tex:260-263`) | `lemma_hyp2_honest_on_S` | `LengthIncreasingHyp2.lean` |
| Observation (`y_n ∉ S`, `li.tex:268-271`) | `observation_hyp2_nonmember` | `LengthIncreasingHyp2.lean` |
| Equation `(1)` (`\label{eq:one}`, `tm.tex:116-119`) | `eq_one` | `Defs.lean` |
| Theorem (`\label{TMthm}`, `tm.tex:17-21`) | `theorem_TMthm` | `SparseManyOne.lean` |
| Lemma (`\label{thm:one-way-qp-li}`, `tm.tex:26-31`) | `lemma_one_way_qp_li` | `SparseManyOne.lean` |
| Lemma (`\label{lm:3_5}`, `tm.tex:36-41`) | `lemma_3_5` | `TuringVsManyOne.lean` |
| Lemma (Agrawal, `tm.tex:53-58`) | `lemma_sparselemma` | `SparseManyOne.lean` |
| Lemma (`\label{lm:3_3}`, `tm.tex:133-143`) | `lemma_3_3` | `TripleExpTally.lean` |
| Lemma (`\label{lm:3_4}`, `tm.tex:159-164`) | `lemma_3_4` | `TripleExpAmplify.lean` |
| Observation (`\label{easyobs}`, `tm.tex:204-207`) | `observation_easyobs` | `TuringVsManyOne.lean` |

## Modules

- `Defs.lean`: core definitions (`circuitComplexity`, `InfinitelyOften`, `IsSuperpolynomial`,
  `LengthIncreasing`, `PolyBoundedFn`, `PPolyComputableFn`, `QPComputableFn`, `PPolyLIReducible`,
  `QPLIReducible`, `NPCompleteViaPPolyLI`, `coNPCompleteViaPPolyLI`, `NPCompleteViaQPLI`,
  `TwoApproximatesAt`, `IsTwoApproximable`, `IsIOLengthwiseTwoApproximable`, `andTupleLang`,
  `IsCircuitSecureAt`, `IsCircuitSecure`, `IsSecureOneWayPermutation`, `IsPRGFamily`,
  `IsSparselyManyOne`, `Hypothesis1`–`Hypothesis3`, `EEE`, `NEEE`, `coNEEE`, `EEELog`,
  `towerTwo`, `rankOfBits`, `bitsOfRank`, `tallySet`, `tallyBlock`, `tallyEncode`, `tauIndex`,
  `eq_one`).
- `InstanceCompression.lean`: Fortnow–Santhanam / Buhrman–Hitchcock instance compression
  (`theorem_fs_bh`).
- `PippengerFischerStack.lean`, `PippengerFischer.lean`: Pippenger–Fischer `O(T log T)`
  oblivious multi-tape simulation and Boolean circuit synthesis.
- `SubexpPRG.lean`: Nisan–Wigderson / Impagliazzo–Wigderson pseudorandom generator from a
  subexponentially hard language in `E` (`theorem_pseudorandom`).
- `TwoApprox.lean`: Amir–Beigel–Gasarch `O(n^2 t(n) log t(n))` circuit bound for 2-approximable
  languages (`complexity_le_of_twoApprox`, `theorem_2mctheorem`).
- `LengthIncreasingHyp3.lean`: `NP`-completeness via `P/poly` length-increasing reductions under
  Hypothesis 3 (`lemma_NPlemma`, `theorem_NPthm`).
- `LengthIncreasingHyp1.lean`: `NP`-completeness via `P/poly` length-increasing reductions under
  Hypothesis 1 (`prefixDisjLang_mem_NP`, `theorem_hyp1_length_increasing`).
- `LengthIncreasingHyp2.lean`: `coNP`- and `NP`-completeness via `P/poly` length-increasing
  reductions under Hypothesis 2 (`lemma_hyp2_honest_pair`, `lemma_hyp2_honest_on_S`,
  `observation_hyp2_nonmember`, `theorem_hyp2_coNP`, `theorem_hyp2_length_increasing`).
- `TripleExpTally.lean`: triple-exponential tally conversion (`lemma_3_3`).
- `TripleExpRSHadamard.lean`, `TripleExpAmpHelpers.lean`, `TripleExpAmplify.lean`:
  Reed–Solomon–Hadamard worst-case-to-average-case hardness amplification in `NEEE ∩ coNEEE`
  (`lemma_3_4`).
- `OWPHardLang.lean`, `BlumMicaliGL.lean`, `BlumMicaliPRG.lean`: subexponentially hard `E`
  language from a one-way permutation and computational indistinguishability of the tagged
  Blum–Micali–Goldreich–Levin generator (`bmTag_indistinguishable`).
- `TuringVsManyOne.lean`: separation of `NP` Turing (`2-tt`) completeness from `QP`
  length-increasing completeness (`observation_easyobs`, `lemma_3_5`).
- `SparseManyOne.lean`: Agrawal's sparse many-one reductions (`lemma_sparselemma`), `QP`
  length-increasing completeness from one-way permutations (`lemma_one_way_qp_li`), and separation
  of `NP` Turing completeness from polynomial-time many-one completeness (`theorem_TMthm`).
- `Witnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses for local definitions.

## Formalization Conventions

- **Average-case quantifier order in `lemma_3_4` (`tm.tex:159-164, 182-184`)**: The Lean statement
  of `lemma_3_4` states that for every logarithmic advice family `adv` and every `EEE`-computable
  pair predicate `g`, there exist infinitely many `n` on which `g(adv(n), ·)` agrees with `L` on at
  most a `1/2 + 1/n` fraction of `{0,1}^n`. This matches the proof in `tm.tex:182-184` (which
  applies the Reed–Solomon–Hadamard reconstruction argument to a given `EEE/log` machine) and is the
  exact form invoked in the proof of `lemma_3_5` (`tm.tex:209-215`).
- **Complement notation in Section 3.2 (`li.tex:203`)**: In the proof of the Hypothesis 2 theorem,
  `li.tex:203` briefly refers to a reduction `f` from `L` to `\overline{A}` while the subsequent
  proof steps (`li.tex:236, 242, 297, 301`) take `A` to be `coNP`-complete and use a many-one
  reduction `f : L ≤_m^p A` (followed by taking complements to deduce the `NP`-complete statement).
  `LengthIncreasingHyp2.lean` proves both the `coNP`-complete statement (`theorem_hyp2_coNP`) and
  the `NP`-complete statement (`theorem_hyp2_length_increasing`) following the proof.
- **Uncompiled Section 4.1 details (`tm.tex:43-102`)**: Although `tm.tex:43-102` wraps the proof of
  `thm:one-way-qp-li` and the statement of `sparselemma` in `\ignore{...}`, `thm:one-way-qp-li`
  (`tm.tex:26-31`) is compiled in the paper; `SparseManyOne.lean` proves both `lemma_sparselemma`
  (Agrawal 2002) and `lemma_one_way_qp_li` unconditionally under standard Lean axioms.
