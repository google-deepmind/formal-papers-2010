# Online Correlation Clustering (`arXiv:1001.0920`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Claire Mathieu, Ocan Sankur, and Warren Schudy, *"Online
Correlation Clustering"* (`arXiv:1001.0920`), proving all theorems, lemmas, corollaries, and
algorithm specifications from the arXiv LaTeX source (`main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Online Correlation Clustering*
- **Author(s)**: Claire Mathieu, Ocan Sankur, Warren Schudy
- **Copyright**: Copyright © 2010 Claire Mathieu, Ocan Sankur, Warren Schudy (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.0920 (`arXiv:1001.0920v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live in `namespace Papers.arxiv_1001_0920` and are exported through the thin
umbrella [Papers/arxiv_1001_0920.lean](Papers/arxiv_1001_0920/):

- `Papers/arxiv_1001_0920/Defs.lean`: Core correlation clustering model (`Clustering n` as
  `Finpartition (Finset.univ : Finset (Fin n))`), disagreement `cost`, agreement `profit`, offline
  optima `optCost`/`optProfit`, deterministic and randomized online algorithms (`DetOnlineAlg`,
  `RandOnlineAlg`) enforcing the online no-split invariant, competitive ratios, `lemma_greedy_WW'`,
  and `lemma_cost_of_splitting`.
- `Papers/arxiv_1001_0920/Greedy.lean`: Algorithm `Greedy` (`greedyAlg`), greedy invariants
  (`IsGreedyClustering`), the `1/2`-competitiveness bound (`thm_greedy_max_bound_lower`), and the
  asymptotic tightness family (`thm_greedy_max_bound_tight`).
- `Papers/arxiv_1001_0920/MinDisAgree.lean`: Analysis of `MinDisAgree`, including
  `lemma_greedy_inequality`, `(2n + 1)`-competitiveness of `Greedy` (`thm_greedy_min`), and the
  `Ω(n)` lower-bound construction (`thm_greedy_bound_det`, `thm_greedy_bound_competitive`,
  `thm_greedy_bound_omega_n`, `thm_greedy_bound_rand_unconstrained`).
- `Papers/arxiv_1001_0920/UpperBound.lean`: Yao's Min-Max Theorem (`thm_yao`, `thm_yao_max`) and
  the `0.834` (randomized) and `0.803` (deterministic) upper bounds on the `MaxAgree` competitive
  ratio (`thm_max_bound_det`, `thm_max_bound_rand`, `thm_max_bound`).
- `Papers/arxiv_1001_0920/DenseDefs.lean`: Offline approximation interface `ApproxOpt`, Algorithm
  `Dense_{α, τ}` (`denseAlg`), update times (`updateTimes`), geometric sum bound
  (`sum_updateTimes_le`), near-optimal clusterings `\widehat{OPT}_k` (`hatOptAt`), and
  `lemma_structure1`.
- `Papers/arxiv_1001_0920/DenseForest.lean`: Forest representation (`forestParent`, `forestRoot`,
  `forestClustering`), `lemma_restriction_of_Ci`, and the online-to-forest equivalence
  (`lemma_dense_eq_F`, `cost_denseAlg_le_forest`).
- `Papers/arxiv_1001_0920/DenseLemmas.lean`: Core analytical lemmas (`S_set`, `lemma_Si`,
  `diffPairs`, `gamma`, `T_set`, `lemma_Ti`, `delta_set`, `lemma_inclusion`,
  `lemma_structure_mixed_clusterings`, `lemma_delta_cost`).
- `Papers/arxiv_1001_0920/DenseMain.lean`: Forest cost bound (`lemma_cost_F`), main dense-instance
  theorem (`theorem_dense`), randomized algorithm `overallAlg`, and competitive-ratio corollaries
  (`corollary_overall_comp_ratio`, `corollary_overallalgorithm`), plus non-vacuity and
  formalization-note witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1001_0920.*`) |
| :--- | :--- |
| Algorithm 1 (`algorithm:greedy`, `main.tex:142-155`) | `greedyAlg` |
| Theorem 1 (`thm:greedy_max_bound`, `main.tex:157-162`) | `thm_greedy_max_bound_lower`, `thm_greedy_max_bound_tight` |
| Theorem 2 (`thm:max_bound`, `main.tex:165-171`) | `thm_max_bound_det`, `thm_max_bound_rand`, `thm_max_bound` |
| Theorem 3 (`thm:yao`, `main.tex:174-180`) | `thm_yao`, `thm_yao_max` |
| Theorem 4 (`theorem:dense`, `main.tex:215-225`) | `theorem_dense` |
| Corollary 1 (`corollary:overall_comp_ratio`, `main.tex:229-233`) | `corollary_overall_comp_ratio` |
| Corollary 2 (`corollary:overallalgorithm`, `main.tex:235-240`) | `corollary_overallalgorithm` |
| Algorithm 2 (`overallalgorithm`, `main.tex:242-250`) | `overallAlg` |
| Algorithm 3 (`algorithm:dense`, `main.tex:253-285`) | `denseAlg` |
| Lemma 1 (`lemma:dense=F`, `main.tex:339-343`) | `lemma_dense_eq_F` |
| Lemma 2 (`lemma:delta_cost`, `main.tex:362-370`) | `lemma_delta_cost` |
| Lemma 3 (`lemma:cost_of_splitting`, `main.tex:375-380`) | `lemma_cost_of_splitting` |
| Lemma 4 (`lemma:cost_F`, `main.tex:382-386`) | `lemma_cost_F` |
| Lemma 5 (`lemma:Si`, `main.tex:448-455`) | `S_set`, `lemma_Si` |
| Notation 5 (`γ^{i,j}_B`, `main.tex:463-468`) | `diffPairs`, `gamma` |
| Lemma 6 (`lemma:Ti`, `main.tex:472-479`) | `T_set`, `lemma_Ti` |
| Lemma 7 (`lemma:restriction_of_Ci`, `main.tex:486-489`) | `lemma_restriction_of_Ci` |
| Lemma 8 (`lemma:inclusion`, `main.tex:498-506`) | `delta_set`, `lemma_inclusion` |
| Lemma 9 (`lemma:structure_mixed_clusterings`, `main.tex:543-546`) | `lemma_structure_mixed_clusterings` |
| Lemma 10 (`lemma:structure1`, `main.tex:600-604`) | `lemma_structure1` |
| Theorem 6 (`thm:greedy_min`, `main.tex:674-677`) | `thm_greedy_min` |
| Lemma 11 (`lemma:greedy_WW'`, `main.tex:681-686`) | `lemma_greedy_WW'` |
| Lemma 12 (`lemma:greedy_inequality`, `main.tex:694-699`) | `lemma_greedy_inequality` |
| Theorem 7 (`thm:greedy_bound`, `main.tex:731-736`) | `thm_greedy_bound_det`, `thm_greedy_bound_competitive`, `thm_greedy_bound_omega_n`, `thm_greedy_bound_rand_unconstrained` |

## Formalization Notes

- **Initial update time of `Dense` on small graphs (Theorem 4, `theorem:dense`, `main.tex:295`)**:
  In the prose defining the update times (`main.tex:295`), `t₁` is set to the first time `t ≥ 100`
  at which the prefix is large. If an instance has `n < 100` (for example the single-edge graph
  `K₂`, `n = 2`, which satisfies `optProfit K₂ = 1 ≥ (1 - α/2) · C(2, 2)` for every `α ∈ (0, 1)`),
  postponing the first update until `t ≥ 100` keeps all vertices as singleton clusters and yields
  profit `0 < (1/2 + η) · optProfit K₂`. This is verified by
  `Papers.arxiv_1001_0920.dense_t1_ge_100_counterexample_K2`. Starting the update-time sequence at
  the first large time `t₁ ≥ 1` (`t₁ = 1`, since `C(1, 2) = 0`) preserves the geometric progression
  `t_i` and `n < τ t_K`, allows exact zero-cost recovery whenever `t_K = n < 1 / ε`, and enables
  `theorem_dense`, `corollary_overall_comp_ratio`, and `corollary_overallalgorithm` to hold
  unconditionally for all `n : ℕ`.
- **Non-integer `1 / ε` and `1 / ε²`**: The prose implicitly treats `1 / ε` and `1 / ε²` as
  integers when selecting top-`k` clusters (`main.tex:304-312`, `451-461`). Our formalization uses
  `⌊1 / ε⌋` and `⌊1 / ε²⌋` throughout, proving `lemma_structure1`, `lemma_Si`, `lemma_Ti`,
  `lemma_delta_cost`, `lemma_cost_F`, and `theorem_dense` for every real `α ∈ (0, 1)` without
  integrality assumptions.
- **Concrete numerical constants (Corollary 2, `corollary:overallalgorithm`, `main.tex:235-240`)**:
  The paper's exact parameters `α = 10⁻¹²`, `τ = 1.0946`, `η = 0.0555`, and `p = 4.5 × 10⁻¹³` are
  formally verified to satisfy Equation (2.1) and yield competitive ratio at least `1/2 + 2 × 10⁻¹⁴`
  (`corollary_overallalgorithm`).
- **Lower bound for `MinDisAgree` (Theorem 7, `thm:greedy_bound`, `main.tex:731-736`)**:
  Theorem 7 is formalized in four forms in `Papers/arxiv_1001_0920/MinDisAgree.lean`: the exact
  `n - 1 - optCost` lower bound for deterministic online algorithms (`thm_greedy_bound_det`) and
  for randomized online algorithms with a finite competitive ratio `IsCompetitiveMin R c`
  (`thm_greedy_bound_competitive`, yielding `thm_greedy_bound_omega_n`), plus the
  `(n - 1 - optCost) / 2` expected-cost lower bound for unconstrained randomized online algorithms
  without assuming a finite competitive ratio (`thm_greedy_bound_rand_unconstrained`).
