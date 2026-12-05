# Cryptographic Implications for Artificially Mediated Games (`arXiv:1001.0054`)

Lean 4 formalization of Thomas Kellam Meyer, *Cryptographic Implications for Artificially Mediated
Games* (`arXiv:1001.0054v1`). All formal mathematical definitions, Theorem One, and every mathematical
claim in Sections II, III, and V (covering normal-form games, mediated games, correlated equilibria,
Aumann private-signal extensions, polytope geometry, Nash solvable games, fair and statistically
close artificial mediators, Dodis–Halevi–Rabin two-player unfair mediator equilibria, and the
three-player minimax obstruction) are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`, `Cslib`, and
`CslibFrontier`. Expository prose commentary in Sections I, IV (including the informal complexity
remark in footnote ‡), and VI contains no formal theorem statements in the source.

## Source & Attribution

- **Title**: *Cryptographic Implications for Artificially Mediated Games*
- **Author(s)**: Thomas Kellam Meyer
- **Copyright**: Copyright © 2010 Thomas Kellam Meyer (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1001.0054v1 (`arXiv:1001.0054v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_1001_0054.lean`: root export module re-exporting all submodules under
  `namespace Papers.arxiv_1001_0054`.
- `Papers/arxiv_1001_0054/Defs.lean`: normal-form games `NormalFormGame` (reusing
  `Cslib.GameTheory.PayoffGame`), payoff bridges to `Cslib.GameTheory.CostGame` and
  `Cslib.GameTheory.BimatrixGame`, mediated games `MediatedGame`, recommendation-conditioned
  expected payoff `condExpectedPayoff`, private-signal structures `SignalStructure`, Nash
  solvability `IsSolvable`, and pure minimax profiles `IsPureMinimaxProfile`.
- `Papers/arxiv_1001_0054/CorrelatedEquilibrium.lean`: Theorem One (`theorem_one`), Aumann /
  Hart–Mas-Colell private-signal equivalence, payoff separation outside the convex hull of Nash
  equilibria, and strict Pareto superiority of a correlated equilibrium over all Nash equilibria.
- `Papers/arxiv_1001_0054/Polytopes.lean`: compact convex polytopality of the correlated
  equilibrium set `Ω` (`Cslib.Polyhedra.IsPolytope`), Nash fixed-point characterization, counterexamples
  to general Nash convexity/polytopality, and Nash's Solvable Games Theorem for `E_i` and `Ξ`.
- `Papers/arxiv_1001_0054/ArtificialMediator.lean`: fair and statistically close artificial mediator
  games `Θ` (using `Cslib.Probability.PMF.StatisticallyClose` and `Cslib.Crypto.Negligible`), pure
  minimax existence, conditional individual rationality of correlated equilibria, Dodis–Halevi–Rabin's
  two-player unfair mediator equilibrium in `Θ'`, and the three-player independent minimax
  obstruction.

## Main Results

| Source reference | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §II | `NormalFormGame`, `MediatedGame`, `condExpectedPayoff` | Non-cooperative normal-form game `X` and mediated game `Ψ` |
| §II, Theorem One | `theorem_one`, `mediatedGame_isCorrelatedEquilibrium_iff` | Correlated equilibrium iff recommendation-conditioned expected utility is maximized on `supp(D)` |
| §III | `isCorrelatedEquilibrium_inducedOutcomeDist_of_isPureNash`, `exists_signalExtension_isPureNash_of_isCorrelatedEquilibrium` | Equivalence between correlated equilibria of `X` and pure Nash equilibria of private-signal extensions `Γ` |
| §I, §III | `chicken_correlated_mem_sdiff_convexHull_isNash`, `chicken_correlated_payoffVec_notMem_convexHull_nashPayoffs` | Correlated equilibrium distribution and payoff vector strictly outside `conv(NE)` |
| §III | `exists_correlated_strictly_better_than_all_nash` | Symmetric `3 × 3` game with a correlated equilibrium strictly beating every Nash equilibrium for every player |
| §III | `convex_correlatedEquilibria`, `isHPolytope_correlatedEquilibria`, `isPolytope_correlatedEquilibria` | The correlated equilibrium set `Ω` is a compact convex polytope |
| §III | `isFixedPt_nashMap_iff_isMixedNash`, `exists_isMixedNash` | Fixed-point characterization and existence of mixed Nash equilibria `Ξ` |
| §III (Nash [4]) | `isPolytope_equilibriumStrategies_of_isSolvable`, `isPolytope_nashEquilibria_of_isSolvable`, `matchingPennies_isSolvable` | In any solvable finite game, every `E_i` and `Ξ = ∏_i E_i` are compact convex polytopes |
| §V (Katz [1]) | `fairProtocol_expectedPayoff_eq`, `fairProtocol_honest_isPureNash_iff`, `approxProtocol_expectedPayoff_abs_sub_le`, `approxProtocol_isApproxCorrelatedEquilibrium`, `negligible_approxCorrelatedEquilibrium_of_negligible_tv` | Exact payoff/equilibrium equivalence for fair artificial mediators `Θ`, plus statistical-closeness and negligible-error stability |
| §V (DHR [3]) | `exists_isPureMinimaxProfile`, `isCorrelated_condRowPayoff_ge_minimaxValue`, `isCorrelated_condColPayoff_ge_minimaxValue`, `dhr_unfair_twoPlayer_isPureNash`, `dhr_unfair_twoPlayer_payoffs`, `dhr_unfair_chicken_nonvacuity` | Minimax profiles, conditional individual rationality of correlated equilibria, and the Dodis–Halevi–Rabin two-player unfair mediator equilibrium in `Θ'` |
| §V | `threePlayerObstruction_independent_minimax_ge_one`, `exists_threePlayer_ce_lt_independent_minimax` | Three-player obstruction showing independent minimax punishment does not generalize to `n ≥ 3` players |

## Formalization Notes

Three statement-level clarifications in `arXiv:1001.0054v1` are documented and verified by compiling
theorems under standard Lean axioms:

1. **Theorem One conditioning event (§II, Theorem One, `arXiv:1001.0054v1`):** Theorem One writes
   the conditional expected utility as `u_i(s_i', s_{-i}^* | k)` for each outcome `k` drawn by the
   mediator `M` from `D`. Conditioning on player `i`'s own private recommendation `s_i^* = k_i`
   (whose marginal probability is strictly positive for every `k ∈ D.weights.support`) gives the
   exact equivalence with correlated equilibrium (`Papers.arxiv_1001_0054.theorem_one`, matching
   Katz [1] and Aumann [6], witnessed on Chicken by
   `Papers.arxiv_1001_0054.mediatedGame_chicken_nonvacuity`). By contrast, conditioning literally
   on the full outcome profile `k` (`Papers.arxiv_1001_0054.FullProfileCond`) characterizes
   distributions supported entirely on pure Nash equilibria
   (`Papers.arxiv_1001_0054.fullProfileCond_iff_support_isPureNash`), which is strictly stronger
   and fails for `BimatrixGame.chickenOptimalCorrelated`
   (`Papers.arxiv_1001_0054.not_fullProfileCond_chickenOptimalCorrelated`).
2. **Convexity and polytopality of the Nash equilibrium set `Ξ` (§III, `arXiv:1001.0054v1`):**
   Section III states that the set `Ξ` of Nash equilibria of a game defines a convex polytope before
   quoting Nash [4] on solvable games. For general finite non-cooperative games, neither `Ξ` nor
   its player projections `E_i = {π_i(ℓ) : ℓ ∈ Ξ}` need be convex or polytopes: on the `2 × 2`
   Chicken game (`BimatrixGame.chickenGame`), `(![0, 1], ![1, 0])` and `(![1, 0], ![0, 1])` are
   Nash equilibria whose convex combination with weights `1 / 4` and `3 / 4` is not
   (`Papers.arxiv_1001_0054.not_convex_nashEquilibria_chickenGame`,
   `Papers.arxiv_1001_0054.not_isPolytope_nashEquilibria_chickenGame`,
   `Papers.arxiv_1001_0054.not_convex_equilibriumStrategies_chickenGame`,
   `Papers.arxiv_1001_0054.not_isPolytope_equilibriumStrategies_chickenGame`). Under Nash's
   solvability (interchangeability) hypothesis (`Papers.arxiv_1001_0054.IsSolvable`, inhabited by
   all two-player zero-sum games via `Papers.arxiv_1001_0054.isSolvable_bimatrix_of_isZeroSum`
   and `Papers.arxiv_1001_0054.matchingPennies_isSolvable`), both every `E_i` and `Ξ` are compact
   convex polytopes (`Papers.arxiv_1001_0054.isPolytope_equilibriumStrategies_of_isSolvable`,
   `Papers.arxiv_1001_0054.isPolytope_nashEquilibria_of_isSolvable`).
3. **Role and mixed-strategy formulation of minimax punishment in the two-player unfair game `Θ'`
   (§V, `arXiv:1001.0054v1`):** Section V summarizes Dodis, Halevi, and Rabin [3] by describing a
   correlated equilibrium in `Θ'` where `P_1` plays `r_1^*` and `P_2` utilizes a pure minimax
   action `m_{-i} ∈ S_{-i}` against `P_1` when `P_2` receives no output. Two refinements are
   reflected in the formalization. First, as established in [1, 3], minimax punishment operates as
   an off-path deterrence strategy in the two-stage unfair game `Θ'`, making honest non-aborting
   execution a Nash equilibrium of `Θ'` whose on-path outcome is the correlated equilibrium `P`
   (`Papers.arxiv_1001_0054.dhr_unfair_twoPlayer_isPureNash`,
   `Papers.arxiv_1001_0054.dhr_unfair_twoPlayer_payoffs`, witnessed by
   `Papers.arxiv_1001_0054.dhr_unfair_chicken_nonvacuity`); playing the off-path minimax strategy
   unconditionally against `r_1^*` is not in general a correlated equilibrium of the base game
   (`Papers.arxiv_1001_0054.not_offpath_minimax_isCorrelated`). Second, while existence of the
   paper's literal pure minimax profiles `m_{-i} ∈ S_{-i}` is proved separately in
   `Papers.arxiv_1001_0054.exists_isPureMinimaxProfile`, the two-player equilibrium theorem
   `Papers.arxiv_1001_0054.dhr_unfair_twoPlayer_isPureNash` uses mixed minimax punishment strategies
   (`BimatrixGame.IsMinimaxOptimal`) rather than pure minimax actions, because pure minimax
   punishment does not suffice to deter aborting deviations in general two-player games such as
   Matching Pennies.
