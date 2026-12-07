# Algebraic Hyperstructures of Elementary Particles (`arXiv:1008.0772v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *The algebraic hyperstructure of elementary particles in physical theory*
- **Authors**: Akbar Dehghan Nezhad, Mehdi Nadjafikhah, and Seyed Mohammad Moosavi Nejad
- **Source**: `arXiv:1008.0772v1` ([https://arxiv.org/abs/1008.0772](https://arxiv.org/abs/1008.0772)), DOI [`10.1007/s12648-012-0151-x`](https://doi.org/10.1007/s12648-012-0151-x) (*Indian J. Phys*, 2012)
- **Verification Scope**: Formalization of the definitions, structural equivalences, interaction tables, $H_v$-group verification, associativity analyses, $H_v$-subgroup classification, and inclusion lattice results in Sections 2–5 of `arXiv:1008.0772v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and formal counterexamples plus sharp amended statements for all statement discrepancies (see `## Formalization Notes`).

## Overview

The paper develops general $n$-ary hyperoperations and binary algebraic hyperstructures ($H_v$-groups, Marty hypergroups, and $H_v$-subgroups) and applies them to the 12 Standard Model leptons and antileptons across three generations:

$$
L = \{e, \nu_e, e^+, \bar\nu_e, \mu, \nu_\mu, \mu^+, \bar\nu_\mu, \tau, \nu_\tau, \tau^+, \bar\nu_\tau\}.
$$

Two-lepton reactions $(a, b) \to (c, d)$ conserving electric charge $Q$ and generation lepton numbers $(L_e, L_\mu, L_\tau)$ define a set-valued binary hyperoperation on $L$. Formalizing both the literal interaction table (`leptonTableOp`, Table 2) and the exact conservation-law hyperoperation (`leptonConservationOp`) proves:

1. **Exact 143-of-144 agreement**: `leptonTableOp` and `leptonConservationOp` agree on 143 of the 144 pairs $(a, b) \in L \times L$, differing solely at $(\bar\nu_e, e^+)$, where Table 2 prints $\{e^+, \bar\nu_\mu\}$ instead of the conservation-law entry $\{e^+, \bar\nu_e\}$.
2. **$H_v$-group vs. abelian $H_v$-group / Marty hypergroup (Theorem 5.1)**: Under `leptonTableOp`, $(L, \otimes)$ is an $H_v$-group (`HvGroup Lepton`), though not abelian (`e^+ ⊗ \bar\nu_e ≠ \bar\nu_e ⊗ e^+`). Under `leptonConservationOp`, $(L, \otimes_{\mathrm{cons}})$ is strictly associative, commutative, and reproductive, forming both an abelian $H_v$-group (`CommHvGroup`) and a commutative Marty hypergroup (`MartyHypergroup`).
3. **Associativity failure sets (Lemmas 5.2–5.4, Remark 5.5)**: Across all $12^3 = 1,728$ triples under `leptonTableOp`, weak associativity holds everywhere, strict associativity fails on 27 triples (`lemma5_4Triples`), `[[A, B], C] ⊈ [A, [B, C]]` holds on 15 triples (`lemma5_2Triples`), and `[A, [B, C]] ⊈ [[A, B], C]` holds on 16 triples (`lemma5_3Triples`), repairing the swapped inclusion symbols in `arXiv:1008.0772v1`. Under `leptonConservationOp`, all 1,728 triples are associative.
4. **Complete $H_v$-subgroup classification (Theorem 5.6)**: Exhaustive search over all $2^{12} = 4,096$ subsets of $L$ establishes that `(Lepton, leptonTableOp)` has **75** $H_v$-subgroups (12 of order 1, 29 of order 2, 16 of order 3, 9 of order 4, 8 of order 6, and 1 of order 12; none of orders 5, 7, 8, 9, 10, 11), repairing $L^3_8$ from $\{e^+, \nu_\mu, \nu_e\}$ (not closed) to $\{e^+, \nu_\mu, \nu_\tau\}$. Every $H_v$-subgroup is reproductive and forms an $H_v$-group under restriction. Under `leptonConservationOp`, there are **81** $H_v$-subgroups (the 75 above plus 6 subsets containing $\{e^+, \bar\nu_e\}$).
5. **Complete inclusion lattice (Conclusion 5.7)**: Exhaustive verification over all $75 \times 75 = 5,625$ pairs establishes that the $202 + 188 + 44 + 25 + 8 = 467$ inclusions listed in Conclusion 5.7 hold and exhaust all strict inclusions $K_1 < K_2$ among the 75 $H_v$-subgroups.

## Module Structure

- `PaperLib/Algebra/Hyperstructure/NAryHyperop.lean`: General $n$-ary hyperoperations (`Hyperop.IsGeneralNAryHyperop`, `Hyperop.nAryHopSet`), homogeneous $n$-ary hyperoperations (`Hyperop.IsTotalNAry`, `Hyperop.nAryHomogHopSet`), heterogeneous binary hyperoperations (`Hyperop.heteroHopLeft`, `Hyperop.heteroHopRight`, `Hyperop.heteroHopSet`), and finite multivalued witnesses.
- `PaperLib/Algebra/Hyperstructure/ClosedHvSubgroup.lean`: Semihypergroups (`Hyperop.IsSemihypergroup`), commutative $H_v$-groups (`Hyperop.IsCommHvGroup`, `Hyperop.CommHvGroup`), Vougiouklis $H_v$-groups (`Hyperop.HvGroup`), closed $H_v$-subgroups (`Hyperop.IsHvSubgroup`, `Hyperop.HvSubgroup`), reproductive $H_v$-subgroups (`Hyperop.IsReproductiveHvSubgroup`), and finite separation witnesses.
- `Papers/arxiv_1008_0772/GeneralTheory.lean`: Section 2–3 definitions and structural equivalences (`generalNAryHyperop_iff_nonempty_ne`, `nAryHopSet_nonempty_and_subset`, `homogeneousNAry_iff_generalNAry`, `generalBinaryHop_setwise_laws`, `generalBinaryHop_of_setwise`, `semihypergroup_iff_iUnion_assoc`, `hvGroup_iff_weakAssoc_reprod`, `hvSubgroup_iff_closed`).
- `Papers/arxiv_1008_0772/Leptons.lean`: The 12-lepton carrier `Lepton`, Table 1 quantum numbers (`charge`, `electronNumber`, `muonNumber`, `tauNumber`, `antiparticle`, `table1_quantumNumbers_spec`), physical conservation-law hyperoperation `leptonConservationOp`, Section 4 reaction formulas, literal interaction table `leptonTableOp`, canonical `Hypergroupoid` instance, and 143-of-144 agreement theorem (`leptonTableOp_eq_leptonConservationOp_of_ne`).
- `Papers/arxiv_1008_0772/LeptonMasks.lean`: 12-bit mask bijection `maskEquivFinset : Fin 4096 ≃ Finset Lepton`, verified `12 × 12` bitmask tables `tableMaskFast` and `consMaskFast`, and bitwise characterizations of iterated hyperproducts, weak associativity, reproduction, and closed/reproductive $H_v$-subgroups.
- `Papers/arxiv_1008_0772/Associativity.lean`: Proof that `(Lepton, leptonTableOp)` is an $H_v$-group (`leptonTableOp_isHvGroup`, `instHvGroupLepton`), counterexample to literal abelianness (`leptonTableOp_nubar_e_comm_counterexample`, `leptonTableOp_not_isCommHvGroup`), exact characterizations of the 15, 16, and 27 associativity-failure triples (`not_hopRight_subset_hopLeft_iff_lemma5_2Triples`, `not_hopLeft_subset_hopRight_iff_lemma5_3Triples`, `hopRight_ne_hopLeft_iff_lemma5_4Triples`), non-associativity (`leptonTableOp_not_isAssoc`), and strict associativity / abelian $H_v$-group / Marty hypergroup proofs for `leptonConservationOp`.
- `Papers/arxiv_1008_0772/Subgroups.lean`: Explicit definitions `L1_1`..`L12` of all 75 $H_v$-subgroups, bijection `hvSubgroupEquivFin75 : HvSubgroup Lepton ≃ Fin 75`, cardinality `Fintype.card (HvSubgroup Lepton) = 75`, order-by-order classification theorems for Theorem 5.6(1)–(6), reproductivity (`hvSubgroup_isReproductive`, `hvSubgroup_restrict_isHvGroup`, `hvSubgroupToHvGroup`), counterexample for printed `L^3_8` (`printedL3_8Set_not_isHvSubgroup`), and classification of all 81 $H_v$-subgroups of `leptonConservationOp`.
- `Papers/arxiv_1008_0772/Inclusions.lean`: Lists `order1InclusionPairs`..`order6InclusionPairs` and `conclusion5_7Pairs` (467 pairs), exhaustive iff characterization `hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs` and `hvSubgroup_lt_iff_mem_conclusion5_7Pairs`, order-by-order inclusion theorems, and counterexamples `conclusion5_7_printed_L3_8_counterexamples`.
- `Papers/arxiv_1008_0772.lean`: Top-level umbrella module re-exporting all six paper modules.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of Akbar Dehghan Nezhad, Mehdi Nadjafikhah, and Seyed Mohammad Moosavi Nejad, *"The algebraic hyperstructure of elementary particles in physical theory"* (`arXiv:1008.0772v1`).

---

### 1. Table 2 Entry at $(\bar\nu_e, e^+)$ and Abelianness in Theorem 5.1

- **Source Location**: `arXiv:1008.0772v1`, Section 5, Table 2 (row 4, column 3) and Theorem 5.1.
- **Note**:
  In Table 2, the hyperproduct $\bar\nu_e \otimes e^+$ (row 4, column 3) is printed as $\{e^+, \bar\nu_\mu\}$, whereas the symmetric cell $e^+ \otimes \bar\nu_e$ (row 3, column 4) is printed as $\{e^+, \bar\nu_e\}$. By conservation of electric charge $Q = +1$ and lepton numbers $(L_e, L_\mu, L_\tau) = (-2, 0, 0)$, the unique two-lepton final state is $(e^+, \bar\nu_e)$, giving $\{e^+, \bar\nu_e\}$.
  Under the literal Table 2 operation (`leptonTableOp`), $(L, \otimes)$ satisfies totality, weak associativity, and two-sided reproduction—hence is an $H_v$-group—but fails commutativity at $(e^+, \bar\nu_e)$, so it is not an abelian $H_v$-group as stated in Theorem 5.1. With the conservation-law entry $\{e^+, \bar\nu_e\}$ at $(\bar\nu_e, e^+)$, `leptonTableOp` and `leptonConservationOp` agree on the remaining 143 of 144 cells, and `(Lepton, leptonConservationOp)` is strictly associative, commutative, and reproductive (hence both an abelian $H_v$-group and a commutative Marty hypergroup).
- **Lean Counterexamples** (`Papers/arxiv_1008_0772/Associativity.lean`):
  - `Papers.arxiv_1008_0772.leptonTableOp_nubar_e_comm_counterexample`: proves `leptonTableOp .ePos .nubar_e ≠ leptonTableOp .nubar_e .ePos` (`.nubar_mu` belongs to the right-hand side but not the left-hand side).
  - `Papers.arxiv_1008_0772.leptonTableOp_not_isCommHvGroup`: proves `¬ Hyperop.IsCommHvGroup leptonTableOp`.
- **Amended Theorems**:
  - `Papers.arxiv_1008_0772.leptonTableOp_eq_leptonConservationOp_of_ne` (`Papers/arxiv_1008_0772/Leptons.lean`): exact agreement on all 143 pairs `(a, b) ≠ (.nubar_e, .ePos)`.
  - `Papers.arxiv_1008_0772.leptonTableOp_isHvGroup` (`Papers/arxiv_1008_0772/Associativity.lean`): `(Lepton, leptonTableOp)` is an $H_v$-group.
  - `Papers.arxiv_1008_0772.leptonConservationOp_isCommHvGroup` and `Papers.arxiv_1008_0772.leptonConservationOp_isMartyHypergroup` (`Papers/arxiv_1008_0772/Associativity.lean`): `(Lepton, leptonConservationOp)` is an abelian $H_v$-group and a commutative Marty hypergroup.

---

### 2. Swapped Inclusion Directions in Lemmas 5.2 and 5.3

- **Source Location**: `arXiv:1008.0772v1`, Section 5, Lemma 5.2 and Lemma 5.3.
- **Note**:
  Under the printed Table 2 hyperoperation `leptonTableOp`, the inclusion symbols `⊈` between $[A, [B, C]]$ and $[[A, B], C]$ in Lemma 5.2 and Lemma 5.3 are interchanged:
  - **Lemma 5.2** lists 15 triples (`lemma5_2Triples`) as satisfying $[A, [B, C]] \not\subseteq [[A, B], C]$, whereas those 15 triples are precisely the triples satisfying $[[A, B], C] \not\subseteq [A, [B, C]]$. For instance, at $(e^+, \mu, e^+)$,
    $$
    [e^+, [\mu, e^+]] = \{e^+, \mu, \bar\nu_e, \nu_\mu\} \subset \{e^+, \mu, \bar\nu_e, \nu_\mu, \bar\nu_\mu\} = [[e^+, \mu], e^+],
    $$
    so $[e^+, [\mu, e^+]] \subseteq [[e^+, \mu], e^+]$ holds while $[[e^+, \mu], e^+] \not\subseteq [e^+, [\mu, e^+]]$.
  - **Lemma 5.3** lists 16 triples (`lemma5_3Triples`) as satisfying $[[A, B], C] \not\subseteq [A, [B, C]]$, whereas those 16 triples are precisely the triples satisfying $[A, [B, C]] \not\subseteq [[A, B], C]$. For instance, at $(e^+, \bar\nu_e, e^+)$, $[[e^+, \bar\nu_e], e^+] \subseteq [e^+, [\bar\nu_e, e^+]]$ holds while $[e^+, [\bar\nu_e, e^+]] \not\subseteq [[e^+, \bar\nu_e], e^+]$.
  - Under the physical conservation-law hyperoperation `leptonConservationOp`, associativity $[[A, B], C] = [A, [B, C]]$ holds for all $12^3 = 1,728$ triples.
- **Lean Counterexamples** (`Papers/arxiv_1008_0772/Associativity.lean`):
  - `Papers.arxiv_1008_0772.lemma5_2_printed_counterexample`
  - `Papers.arxiv_1008_0772.lemma5_3_printed_counterexample`
- **Amended Theorems** (`Papers/arxiv_1008_0772/Associativity.lean`):
  - `Papers.arxiv_1008_0772.not_hopRight_subset_hopLeft_iff_lemma5_2Triples`: `¬ ((a ⊗ b) ⊗ c ⊆ a ⊗ (b ⊗ c)) ↔ (a, b, c) ∈ lemma5_2Triples` (15 triples).
  - `Papers.arxiv_1008_0772.not_hopLeft_subset_hopRight_iff_lemma5_3Triples`: `¬ (a ⊗ (b ⊗ c) ⊆ (a ⊗ b) ⊗ c) ↔ (a, b, c) ∈ lemma5_3Triples` (16 triples).
  - `Papers.arxiv_1008_0772.leptonConservationOp_isAssoc`: `Hyperop.IsAssoc leptonConservationOp`.

---

### 3. Typographical Misprint in Lemma 5.4 (`[t, e^+, e^+]` for `[\tau, e^+, e^+]`)

- **Source Location**: `arXiv:1008.0772v1`, Section 5, Lemma 5.4.
- **Note**:
  The eighth triple in Lemma 5.4 is printed as `[t, e^+, e^+]` in `arXiv:1008.0772v1`, a typographical misprint for `[\tau, e^+, e^+]`. With `[t, e^+, e^+]` resolved to `(.tau, .ePos, .ePos)`, the 27 triples of Lemma 5.4 are the exact set-theoretic union of the 15 triples of Lemma 5.2 and the 16 triples of Lemma 5.3 (with 4 triples belonging to both).
- **Amended Theorems** (`Papers/arxiv_1008_0772/Associativity.lean`):
  - `Papers.arxiv_1008_0772.hopRight_ne_hopLeft_iff_lemma5_4Triples`
  - `Papers.arxiv_1008_0772.mem_lemma5_4Triples_iff_mem_union`

---

### 4. Printed $L^3_8 = \{e^+, \nu_\mu, \nu_e\}$ in Theorem 5.6(4) and Conclusion 5.7

- **Source Location**: `arXiv:1008.0772v1`, Section 5, Theorem 5.6(4) and Conclusion 5.7.
- **Note**:
  In Theorem 5.6(4), $L^3_8$ is printed as $\{e^+, \nu_\mu, \nu_e\}$. This set is not closed under `leptonTableOp` because
  $$
  e^+ \otimes \nu_e = \{e^+, \mu^+, \tau^+, \nu_e, \nu_\mu, \nu_\tau\},
  $$
  so $\mu^+ \in e^+ \otimes \nu_e$ while $\mu^+ \notin \{e^+, \nu_\mu, \nu_e\}$. Moreover, with the printed set $\{e^+, \nu_\mu, \nu_e\}$, three of the inclusions stated in Conclusion 5.7 do not hold:
  - $L^1_{12} = \{\nu_\tau\} \not\subset \{e^+, \nu_\mu, \nu_e\}$,
  - $L^2_9 = \{e^+, \nu_\tau\} \not\subset \{e^+, \nu_\mu, \nu_e\}$,
  - $L^2_{29} = \{\nu_\mu, \nu_\tau\} \not\subset \{e^+, \nu_\mu, \nu_e\}$.
  Replacing $\nu_e$ by $\nu_\tau$ yields $L^3_8 = \{e^+, \nu_\mu, \nu_\tau\}$, which is closed under `leptonTableOp`, completes the classification of all 16 order-3 $H_v$-subgroups (75 $H_v$-subgroups in total across all $2^{12} = 4,096$ subsets of $L$), and makes all 467 proper inclusions in Conclusion 5.7 hold and exhaust every strict inclusion $K_1 < K_2$ among the 75 $H_v$-subgroups. Under `leptonConservationOp`, there are 81 $H_v$-subgroups: the 75 above together with the 6 subsets $\{e^+, \bar\nu_e\}$, $\{e^+, \bar\nu_e, \mu, \nu_\mu\}$, $\{e^+, \bar\nu_e, \tau, \nu_\tau\}$, $\{e^+, \bar\nu_e, \mu, \nu_\mu, \tau, \nu_\tau\}$, $\{e^+, \bar\nu_e, \tau^+, \bar\nu_\tau\}$, and $\{e^+, \bar\nu_e, \mu, \nu_\mu, \tau^+, \bar\nu_\tau\}$ (12-bit masks `12, 60, 780, 828, 3084, 3132` in `consExtraSubgroupMasks`).
- **Lean Counterexamples**:
  - `Papers.arxiv_1008_0772.printedL3_8Set_not_isHvSubgroup` (`Papers/arxiv_1008_0772/Subgroups.lean`): proves `¬ Hyperop.IsHvSubgroup leptonTableOp {.ePos, .nu_mu, .nu_e}`.
  - `Papers.arxiv_1008_0772.conclusion5_7_printed_L3_8_counterexamples` (`Papers/arxiv_1008_0772/Inclusions.lean`): proves that all three inclusions `L^1_{12} ⊂ printedL3_8Set`, `L^2_9 ⊂ printedL3_8Set`, and `L^2_{29} ⊂ printedL3_8Set` fail, while all three hold for `L3_8 = {.ePos, .nu_mu, .nu_tau}`.
- **Amended Theorems**:
  - `Papers.arxiv_1008_0772.hvSubgroupEquivFin75` and `Papers.arxiv_1008_0772.hvSubgroup_card_eq_three_iff` (`Papers/arxiv_1008_0772/Subgroups.lean`).
  - `Papers.arxiv_1008_0772.hvSubgroupAt_lt_iff_mem_conclusion5_7Pairs` and `Papers.arxiv_1008_0772.hvSubgroup_lt_iff_mem_conclusion5_7Pairs` (`Papers/arxiv_1008_0772/Inclusions.lean`).
  - `Papers.arxiv_1008_0772.isHvSubgroup_leptonConservationOp_iff` (`Papers/arxiv_1008_0772/Subgroups.lean`).

## Source & Attribution

- **Title**: *The algebraic hyperstructure of elementary particles in physical theory*
- **Author(s)**: Akbar Dehghan Nezhad, Mehdi Nadjafikhah, Seyed Mohammad Moosavi Nejad
- **Copyright**: Copyright © 2010 Akbar Dehghan Nezhad, Mehdi Nadjafikhah, Seyed Mohammad Moosavi Nejad (retained under CC BY 3.0).
- **Source**: [https://arxiv.org/abs/1008.0772](https://arxiv.org/abs/1008.0772) (`arXiv:1008.0772v1`); DOI: [`10.1007/s12648-012-0151-x`](https://doi.org/10.1007/s12648-012-0151-x); *Indian J. Phys*, 2012
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1008_0772.lean` and `Papers/arxiv_1008_0772/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
