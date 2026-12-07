# Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, lemmas, facts, and theorems in *Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks* by Joseph Wun-Tat Chan, Francis Y. L. Chin, Xin Han, Ka-Cheong Lam, Hing-Fung Ting, and Yong Zhang (`arXiv:1009.2322`, 2010).

## Source & Attribution

- **Title**: *Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks*
- **Author(s)**: Joseph Wun-Tat Chan, Francis Y. L. Chin, Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang
- **Copyright**: Copyright © 2010 Joseph Wun-Tat Chan, Francis Y. L. Chin, Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1009.2322 (`arXiv:1009.2322v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_1009_2322`, exported by `Papers/arxiv_1009_2322.lean`:

- `Papers/arxiv_1009_2322/Defs.lean`: Core call control model on graphs (`IsValidAssignment`, `optCount`, prefix-consistent deterministic `OnlineAlg`, `asymptoticCompetitiveRatio`), the infinite hexagonal cellular network modeled via its dual triangular lattice `triGrid : SimpleGraph (ℤ × ℤ)`, its canonical 3-coloring `triColor : triGrid.Coloring CellColor`, and the triangle-free local neighborhood classification `NeighborConfig` / `neighborConfig` (with degree-`≤ 3` and Structure-B degree-`2` lemmas).
- `Papers/arxiv_1009_2322/CACO.lean`: Section 2 — generalized symmetric color-partition + shared-pool family `colorPoolAlg`, Algorithm **CACO** (`cacoAlg`, `cacoCellularAlg`), safe/dangerous cells, Facts 1, 3, 4, Lemmas 2 and 5, and Theorem 6 (`7/3`-competitive upper bound in cellular networks).
- `Papers/arxiv_1009_2322/CACOOptimality.lean`: Section 2 optimality proof (Figure 2) — lower bound of `7/3` for every symmetric color-partition + shared-pool algorithm `colorPoolAlg`, yielding the exact asymptotic competitive ratio `R_CACO^∞ = 7/3` when `7 ∣ ω`.
- `Papers/arxiv_1009_2322/CACO2.lean`: Section 3 (Part 1) — Algorithm **CACO2** (`caco2Alg`) and Theorem 7 (`9/4`-competitive upper bound in triangle-free cellular networks).
- `Papers/arxiv_1009_2322/LowerBound.lean`: Section 3 (Part 2) — Theorem 8 (`5/3` lower bound for any deterministic online call control algorithm in triangle-free cellular networks, Figure 4) together with non-vacuity witnesses across all headline theorems.

## Formalized Results

All theorems below are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For CACO (Theorem 6) and CACO2 (Theorem 7), we prove general-bandwidth inequalities for every `ω ≥ 7` and `ω ≥ 3` respectively, specializing to exact `7/3` when `ω = 7k` (`k ≥ 1`) and exact `9/4` when `ω = 3k` (`k ≥ 1`) as in the paper's bandwidth partition assumptions. Theorem 8 holds for every bandwidth `ω ≥ 1`.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1009_2322` | Statement summary |
| :--- | :--- | :--- |
| Call control & cellular model (§1, lines 120–268) | `IsValidAssignment`, `optCount`, `OnlineAlg`, `asymptoticCompetitiveRatio`, `triGrid`, `triColor` | Interference-free frequency assignment, offline optimum `O(σ)`, prefix-consistent online algorithms, asymptotic competitive ratio `R_A^∞`, triangular-lattice cellular network and 3-coloring. |
| Algorithm **CACO** (§2, lines 270–298) | `colorPoolAlg`, `cacoAlg`, `cacoCellularAlg` | Three color-dedicated pools of size `2⌊ω/7⌋` and one shared pool of size `⌊ω/7⌋`. |
| **Fact 1** (§2, lines 340–343) | `caco_fact_one` | `O_v ≤ R_v`, `A_v ≤ R_v`, and `A_v ≥ 2⌊ω/7⌋` whenever `R_v ≥ 2⌊ω/7⌋`. |
| **Lemma 2** (`lem:safe`, §2, lines 350–371) | `caco_lemma_safe`, `caco_lemma_safe_mul_seven` | Every safe cell (`3 O_v ≤ 2ω`) satisfies `3⌊ω/7⌋ O_v ≤ ω A_v` (`3 O_v ≤ 7 A_v` when `ω = 7k`). |
| **Fact 3** (`fact:safe`, §2, lines 373–390) | `caco_fact_safe` | Every cell has at most 3 dangerous neighbors, and every neighbor of a dangerous cell (`3 O_v > 2ω`) is safe. |
| **Fact 4** (§2, lines 396–400) | `caco_fact_rejected_shared` | If cell `C` rejects a request under CACO, then `A_S(C) + ∑_k A_S(C_k) ≥ ω/7` (formalized as `⌊ω/7⌋` for arbitrary `ω`). |
| **Lemma 5** (§2, lines 412–426) | `caco_lemma_sum_charge_le` | Total amortized charge satisfies `∑_v B_v ≤ ∑_v A_v`. |
| **Theorem 6** (§2, lines 432–493) | `caco_competitive_general`, `caco_competitive_mul_seven`, `caco_asymptoticCompetitiveRatio_le`, `caco_asymptoticCompetitiveRatio_le_general`, `cacoCellular_competitive_mul_seven`, `cacoCellular_asymptoticCompetitiveRatio_le` | CACO is `7/3`-competitive on every induced cellular network `triGrid.induce S` and on `triGrid` when `ω = 7k` (`k ≥ 1`), with general bound `3⌊ω/7⌋ O(σ) ≤ ω A(σ)` for all `ω ≥ 7`. |
| Optimality of CACO (§2, lines 495–528, Fig. 2) | `colorPoolAlg_lower_bound_single`, `colorPoolAlg_asymptoticCompetitiveRatio_ge`, `cacoCellular_asymptoticCompetitiveRatio_eq` | Every symmetric color-partition + shared-pool algorithm satisfies `R^∞ ≥ 7/3`; hence `R_CACO^∞ = 7/3` for `ω = 7k`. |
| Triangle-free structure & Algorithm **CACO2** (§3, lines 535–635, Fig. 3) | `NeighborConfig`, `neighborConfig`, `triangleFree_card_inducedNeighbors_le_three`, `triangleFree_structureB_card_two`, `caco2Alg` | Classification into isolated, monochromatic (Structure A: `X → Y` / `Y → X`), and bichromatic (Structure B, degree 2) cells, and Algorithm CACO2. |
| **Theorem 7** (§3, lines 636–858) | `caco2_competitive_general`, `caco2_competitive_mul_three`, `caco2_asymptoticCompetitiveRatio_le`, `caco2_asymptoticCompetitiveRatio_le_general` | CACO2 is `9/4`-competitive on every triangle-free induced cellular network `triGrid.induce S` when `ω = 3k` (`k ≥ 1`), with general bound `4⌊ω/3⌋ O(σ) ≤ 3ω A(σ)` for all `ω ≥ 3`. |
| **Theorem 8** (§3, lines 860–895, Fig. 4) | `starCells_cliqueFree_three`, `infStarCells_cliqueFree_three`, `triangleFree_lower_bound_single`, `triangleFree_asymptoticCompetitiveRatio_ge`, `exists_triangleFree_cellular_lower_bound_single`, `exists_triangleFree_cellular_asymptoticCompetitiveRatio_ge` | Every deterministic online call control algorithm on triangle-free cellular networks has competitive ratio at least `5/3` (both on the finite 4-cell star and asymptotically for all `ω ≥ 1`). |
| Non-vacuity witnesses | `caco_nonvacuity_witness`, `caco2_and_lowerBound_nonvacuity_witness`, `neighborConfig_nondegenerate_witness` | Concrete non-degenerate witnesses on `triGrid` (`ω = 7`), `infStarCells` (`ω = 3`), and a 4-cell triangle-free network realizing all four `NeighborConfig` classes. |
