# Identifying the consequences of dynamic treatment strategies: A decision-theoretic overview (`arXiv:1010.3425v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of **A. Philip Dawid and
Vanessa Didelez**, *"Identifying the consequences of dynamic treatment strategies: A
decision-theoretic overview"*, *Statistics Surveys* 4 (2010), 184–231, DOI: `10.1214/10-SS081`
(`arXiv:1010.3425v1`), formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source inspected: A. Philip Dawid and Vanessa Didelez, *"Identifying the consequences of dynamic
treatment strategies: A decision-theoretic overview"*, *Statistics Surveys* 4 (2010), 184–231,
DOI: `10.1214/10-SS081` (`arXiv:1010.3425v1`, `apd_vd_reformatted.tex`).

### 1. Section 10.2.1, Theorem 10.3 (`apd_vd_reformatted.tex`, lines 2712–2717, `arXiv:1010.3425v1`)

- **Compiled source statement**:
  > *"Under Conditions 10.1, 10.6 and 10.5, and defining $p_i(\cdot)$ by Definition 10.1,
  > Conditions 5.2 and 8.1 and equations (35)–(40) are all satisfied."*
  *(Here "5.2" refers to Definition 5.2, and equations (35)–(40) are the bridge-distribution
  conditions of Section 8.1.)*
- **Note**:
  In Section 5.2.2, Definition 5.2 (lines 844–856) defines positivity as full-trajectory absolute
  continuity $P_e \ll P_o$ over the joint sequence $(\overline{L}_N, \overline{A}_N, Y)$, i.e.,
  $p(E; e) > 0 \Rightarrow p(E; o) > 0$ for every event $E$ defined on
  $(\overline{L}_N, \overline{A}_N, Y)$. In Section 10.2, however, intermediate covariate
  consistency (Condition 10.2 for $i < N$) and multi-step future covariate ignorability
  (Condition 10.3) are intentionally dropped in favor of terminal response consistency
  (Condition 10.6) and response-only sequential ignorability (Condition 10.5). Under Conditions
  10.1, 10.5, and 10.6:
  1. For the potential-response trajectory $\Pi_e = (\overline{L}_{e,N}, \overline{A}_{e,N}, Y_e)$,
     intermediate covariates $L_{e,2}, \ldots, L_{e,N}$ are unconstrained relative to $L_{o,2},
     \ldots, L_{o,N}$, so $P_e \ll P_o$ need not hold.
  2. Even for the stage-$0$ fictitious distribution $p_0$ of Definition 10.1 (equation (56), lines
     2655–2673), $p_0(\overline{L}_N = \overline{l}_N, \overline{A}_N =
     \overline{g}(\overline{l}_N), Y = y) = p(\overline{L}_{o,N} = \overline{l}_N, Y_e = y)$
     marginalizes out $\overline{A}_{o,N}$. At horizon $N \ge 2$, an intermediate covariate
     $L_{o,2}$ may depend jointly on $A_{o,1}$ and $Y_e$ so that $p(\overline{L}_{o,2} =
     \overline{l}_2, Y_e = y) > 0$ via an off-strategy action $A_{o,1} \neq g_1(l_1)$ while
     $p(\overline{L}_{o,2} = \overline{l}_2, \overline{A}_{o,2} = \overline{g}(\overline{l}_2),
     Y_o = y) = 0$, even when Conditions 10.1, 10.4, 10.5, 10.6, and 10.7 all hold.
  What *does* hold (as shown in the proof preceding Theorem 10.3 on lines 2680–2710, and what
  Lemma 8.1 and Corollary 10.4 actually use) is stagewise bridge support equivalence (equation (36):
  $p_m(\overline{L}_m = \overline{l}_m, \overline{A}_m = \overline{a}_m) > 0 \Leftrightarrow
  p_o(\overline{L}_m = \overline{l}_m, \overline{A}_m = \overline{a}_m) > 0$), step-wise action
  positivity (Condition 8.1), bridge equations (35)–(40), and response-marginal absolute continuity
  $\mathrm{Law}(Y_e) \ll \mathrm{Law}(Y_o)$.
- **Formalized counterexample and sharp amended theorem (`WeakPotentialResponse.lean`,
  `WeakPRIdentification.lean`)**:
  - `Papers/arxiv_1010_3425/WeakPRIdentification.lean` (`weakErrataDist_counterexample`, proved
    under standard Lean axioms) constructs an explicit binary $N = 2$ joint potential-response
    probability distribution satisfying functional strategy determinism (equation (53)), baseline
    pre-treatment agreement $L_{o,1} = L_{e,1}$, Condition 10.1 (`HasPRPositivity`, defined in
    `PointCondIndep.lean`), Condition 10.4 (`HasWeakPRPointwiseConsistency`, $Y_o = Y_e$
    everywhere), Condition 10.5 (`HasWeakPRSeqIgnorability`), Condition 10.6
    (`HasWeakPRDistConsistency`), and Condition 10.7 (`IsEvaluableStrategy`), for which
    full-trajectory `IsDiscreteAbsCont` fails both for `potRegimeDist` ($\Pi_e$ vs. $\Pi_o$) and
    for `fictitiousDist ... 0` ($p_0$ vs. $p_o$).
  - Theorem 10.3 is formalized in its sharp valid form (`isBridgeDistSeq_fictitiousDist` in
    `WeakPotentialResponse.lean` and `isDiscreteAbsCont_weakExpRespDist` in
    `WeakPRIdentification.lean`), establishing `HasStepActionPositivity` (Condition 8.1),
    `IsBridgeDistSeq` (equations (35)–(40), including equation (36)), and response-marginal absolute
    continuity `IsDiscreteAbsCont` from $\mathrm{Law}(Y_e)$ to $\mathrm{Law}(Y_o)$, from which
    Corollary 10.4 (`determGRecValue_zero_eq_weakExpRespDist` and
    `gRecValue_zero_eq_weakExpRespDist` in `WeakPRIdentification.lean`) follows unconditionally via
    Lemma 8.1.

### 2. Section 7.2.3, Back-Door Criterion equivalence (`apd_vd_reformatted.tex`, lines 1564–1569, `arXiv:1010.3425v1`)

- **Compiled source statement**:
  > *"In full generality it is easy to see, using Condition 7.1, that application of the
  > moralization criterion to $\mathcal{D}$ to check the simple stability condition (6) is
  > equivalent to checking that, for each $i$, $\overline{L}_{i-1}$ satisfies Pearl's back-door
  > criterion relative to $(\overline{A}_{i-1}, L_i)$."*
- **Note**:
  Pearl's back-door criterion for a conditioning set $Z$ relative to $(X, Y)$ in a domain DAG
  $\mathcal{D}_0$ comprises two clauses: (i) no node in $Z$ is a descendant of any node in $X$, and
  (ii) $Z$ blocks every back-door path from $X$ to $Y$ (equivalently, morally separates $X$ and $Y$
  in the subgraph $\mathcal{D}_{0,\underline{X}}$ obtained by deleting outgoing arcs from $X$). At
  stage $i = 2$ (0-based index `1`, testing $L_2$ given $L_1, A_1$), $L_1$ precedes $A_1$ in the
  sequential ordering, so clause (i) holds automatically. At stages $i \ge 3$ (0-based index
  `i ≥ 2`, e.g., $L_3 \equiv Y$ in a two-stage $N = 2$ diagram), whenever an earlier action affects
  a later covariate (such as the edge $A_1 \to L_2$ in Figure 6, `paxTrial1DomainDigraph`), the
  later covariate $L_2 \in \overline{L}_{i-1}$ is a descendant of $A_1 \in \overline{A}_{i-1}$, so
  clause (i) fails even when simple stability holds and outgoing-arc surgery separation holds in
  $\mathcal{D}_{0,\underline{\overline{A}_{i-1}}}$.
- **Formalization (`BackDoorStability.lean`)**:
  - `isMoralSeparated_influenceDiagram_iff_deleteOutEdges` establishes the unconditional
    equivalence for every stage $i$ between influence-diagram moral separation for simple stability
    and moral separation in the outgoing-arc-deleted graph `D₀.deleteOutEdges`.
  - `isMoralSeparated_influenceDiagram_stage_one_iff_isBackDoorSet` establishes the unconditional
    equivalence with Pearl's full back-door criterion (`Digraph.IsBackDoorSet`) at stage $i = 2$
    (0-based `1`).
  - `isMoralSeparated_influenceDiagram_iff_isBackDoorSet` establishes the equivalence with Pearl's
    full back-door criterion at arbitrary stage $i$ under the explicit non-descendant guard
    `hnd : Disjoint (Sum.inl '' obsPrefix N i.1) (D₀.descendantSet (Sum.inl '' actPrefix N i.1))`.

### 3. Section 10.1, Lemma 10.1 (`apd_vd_reformatted.tex`, lines 2481–2494, `arXiv:1010.3425v1`)

- **Compiled source statement**:
  > *"If Conditions 10.2 and 10.3 hold, then for any sequence $\overline{l}_{N+1} =
  > (l_1, \ldots, l_N, y)$ such that $p(\overline{L}_{e,N} = \overline{l}_N) > 0$,
  > $p(\overline{L}_e^{i+1} = \overline{l}^{i+1} \mid \overline{L}_{e,i} = \overline{l}_i,
  > \overline{A}_{o,i} = \overline{g}(\overline{l}_i)) = p(\overline{L}_e^{i+1} =
  > \overline{l}^{i+1} \mid \overline{L}_{e,i} = \overline{l}_i)$ (equation (54)) for
  > $i = 0, \ldots, N$."*
- **Note**:
  Under Conditions 10.2 and 10.3 alone, the conditioning event
  $(\overline{L}_{e,i} = \overline{l}_i, \overline{A}_{o,i} = \overline{g}(\overline{l}_i))$ on the
  left-hand side of equation (54) may have probability zero even when
  $p(\overline{L}_{e,N} = \overline{l}_N) > 0$, in which case the left-hand conditional probability
  ratio is undefined (and evaluates to $0/0 = 0$ under Lean's totalized division on `ℝ`).
- **Formalization (`PotentialResponse.lean`)**:
  - `cylinderMarginal_obsSuffix_mul_eq` proves the unconditional cross-multiplied identity without
    any positivity assumption.
  - `condProb_obsSuffix_eq_of_pos` proves the conditional-probability ratio equation (54) whenever
    the left-hand conditioning event has positive probability, and
    `condProb_obsSuffix_eq_of_hasPRPositivity` discharges that positivity guard automatically under
    Condition 10.1 (`HasPRPositivity`).

## Source & Attribution

- **Title**: *Identifying the consequences of dynamic treatment strategies: A decision-theoretic
  overview*
- **Authors**: A. Philip Dawid and Vanessa Didelez
- **Copyright**: Copyright © 2010 A. Philip Dawid and Vanessa Didelez (retained under CC BY 3.0)
- **Source**: [https://arxiv.org/abs/1010.3425](https://arxiv.org/abs/1010.3425)
  (`arXiv:1010.3425v1`), published in *Statistics Surveys* 4 (2010), 184–231,
  DOI: [10.1214/10-SS081](https://doi.org/10.1214/10-SS081)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Sections 5 and 6 of the CC BY 3.0 legal code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1010_3425.lean` and
  `Papers/arxiv_1010_3425/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:1010.3425v1`, translating the mathematical
  definitions, conditions, examples, and proofs into machine-checked Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, conditions, lemmas, theorems, corollaries, and concrete graphical and
probabilistic examples across Sections 1–10 and Appendix A of `arXiv:1010.3425v1` are formalized on
finite discrete state spaces using `PaperLib` directed-graph (`Digraph`), moralization,
$d$-separation, back-door, and Bayesian-network conditional probability table (CPT) infrastructure:

- **Decision-theoretic regime calculus and influence diagrams** (Sections 1.1, 3, 5.2, 7.1):
  Dawid's extended semi-graphoid `dawidCondIndep` lifting arbitrary regime-indexed families of
  probability distributions to equal-weight binary mixtures on `Option V`, unifying within-regime
  (`WithinRegimeCondIndep`), all-regime (`AllRegimesCondIndep`), cross-regime (`CrossRegimeIndep`),
  and joint variable-and-regime (`JointRegimeCondIndep`) conditional independence; discrete absolute
  continuity (`IsDiscreteAbsCont`); and the influence-diagram moralization criterion
  (`dawidCondIndep_idRegimeDist_of_isMoralSeparated`).
- **Sequential trajectories, extensive-form backward induction, and Robins's $G$-computation**
  (Sections 2, 4, 5.2, 5.3, 7.2.4, 8.1, 8.3.1): Sequential chain-rule factorization, step-down
  evaluation of consequences (`condConsequence`, `backwardEval`) for terminal losses $k(Y)$ and
  general full-trajectory losses $Y^*$, deterministic and static dynamic treatment strategies
  (`DynamicStrategy`), simple stability (`IsSimpleStable`), parent-child positivity
  (`HasParentChildPositivity`), general bridge-distribution $G$-recursion (`IsBridgeDistSeq`,
  `gRecValue`, Lemma 8.1), Robins's closed-form $G$-computation formula (`gComputationFormula`),
  functional transformation invariance for $Y^*$ (`transformTerminal`), and a non-static two-stage
  graphical witness (`twoStageSimpleStableDist_witness`).
- **Extended stability, sequential randomization, and sequential irrelevance** (Sections 6, 7.2):
  Extended information bases incorporating unobserved confounders (`ExtSeqVar`,
  `IsExtendedStable`), control strategies (`IsExtControlStrategy`), regaining simple stability
  under sequential randomization (Theorem 6.1) or observational sequential irrelevance plus extended
  positivity (Theorem 6.2, together with the finite witness
  `seqIrrCounterexample_positivity_indispensable` demonstrating that extended positivity is
  indispensable), graphical sequential randomization, Pearl's back-door equivalence, and Figure 6
  examples (`paxTrial1_simpleStable_and_violations`, `paxTrial2_simpleStable_and_violations`)
  exhibiting simple stability when both sequential randomization and sequential irrelevance fail.
- **Manipulated influence diagrams, graphical $G$-recursion without stability, and admissible
  covariate sequences** (Sections 8.2, 8.3.2, 9, Appendix A): Appendix A ancestral moral-separation
  lemmas, founder-to-outgoing-arc surgery equivalences, manipulated influence diagrams
  (`manipulatedID`) and Robins's variant (`robinsVariantDigraph`), graphical $G$-recursion under
  extended stability (Theorem 8.2), the Pearl–Robins two-stage model where simple stability fails
  yet $G$-recursion identifies interventional consequences (Example 8.1,
  `pearlRobins_not_isSimpleStable_and_gRecValue_eq`), the Dawid–Didelez admissible sequence
  characterization (`exists_isAdmissibleCovSeq_iff`, Theorem 9.1), stagewise minimal refinements,
  and Section 9 worked examples (Murphy's example, non-minimal canonical sequence, and
  action-ordering asymmetry).
- **Potential response models with and without stability** (Sections 10.1, 10.2): Simultaneous
  potential trajectories (`PotRespVar`), consistency, sequential ignorability, Lemma 10.1,
  reduction to simple stability, positivity, and $G$-recursion identification (Theorem 10.2,
  `determGRecValue_zero_eq_potRegimeDist`, plus the non-static witness
  `exists_nonStatic_potResp_stability_witness`); weak potential response models (`WeakPotRespVar`),
  evaluability (`IsEvaluableStrategy`), fictitious bridge distributions (`fictitiousDist`), sharp
  Theorem 10.3 (`isBridgeDistSeq_fictitiousDist`, `isDiscreteAbsCont_weakExpRespDist`), Corollary
  10.4 (`determGRecValue_zero_eq_weakExpRespDist`), and the Section 10.2.1 binary counterexample
  `weakErrataDist_counterexample` (see `## Formalization Notes`).

## Module Mapping

| Source section(s) in `arXiv:1010.3425v1` | Lean module | Summary |
|:--- |:--- |:--- |
| Sections 1.1, 3 | `Papers/arxiv_1010_3425/RegimeCondIndep.lean` | Two-regime mixture lift, Dawid semi-graphoid, and regime conditional independence predicates |
| Sections 3, 5.2 | `Papers/arxiv_1010_3425/RegimeCalculus.lean` | Regime calculus, discrete pushforward distributions (`mapDist`), events (`eventProb`), and `IsDiscreteAbsCont` |
| Sections 7.2.3, 8.2.1, Appendix A | `Papers/arxiv_1010_3425/ManipulatedDiagram.lean` | Appendix A DAG-separation lemmas, founder-to-surgery/back-door equivalences, `manipulatedID`, and `robinsVariantDigraph` |
| Sections 7.1, 7.2.3 | `Papers/arxiv_1010_3425/InfluenceDiagram.lean` | Regime CPT families (`IsRegimeCPTFamily`), ID distributions (`idRegimeDist`), and moralization semantics |
| Section 9 (Theorem 9.1, Section 9.1) | `Papers/arxiv_1010_3425/AdmissibleSequence.lean` | Canonical admissible sequences (`canonicalAdmissibleSeq`), Theorem 9.1 (`exists_isAdmissibleCovSeq_iff`), and stagewise minimality |
| Section 9 (Figures 14–16, Example 9.2) | `Papers/arxiv_1010_3425/AdmissibleExamples.lean` | Concrete IDs for Murphy's example, non-minimal canonical sequence, and action-ordering asymmetry |
| Sections 2, 3, 5.2, 7.2.4 | `Papers/arxiv_1010_3425/SequentialModel.lean` | Multistage trajectories (`SeqVar`), filtrations, dynamic strategies, simple stability, and parent-child positivity |
| Section 8.1 | `Papers/arxiv_1010_3425/BridgeSequence.lean` | Action kernel specifications, positive history sets, step action positivity, and `IsBridgeDistSeq` (equations (35)–(40)) |
| Section 8.1 | `Papers/arxiv_1010_3425/GeneralGRecursion.lean` | General bridge-sequence `G`-recursion (`gRecValue`, Lemma 8.1) and deterministic `determGRecValue` |
| Sections 4, 5.3, 8.3.1 | `Papers/arxiv_1010_3425/BackwardInduction.lean` | Chain-rule factorization (equation (1)), extensive-form backward induction (`backwardEval`), and Robins's $G$-computation formula |
| Sections 5.3, 8.3.1 | `Papers/arxiv_1010_3425/SimpleStabilityBridge.lean` | Simple-stability bridge distributions (`simpleBridgeDist`), simple-stability $G$-recursion, and $Y^*$ transformation invariance |
| Section 8.3.1 (Figures 7–8) | `Papers/arxiv_1010_3425/SimpleStabilityWitness.lean` | Graphical simple stability on `completeSeqDigraph`, manipulated IDs, and concrete `N = 2` non-static dynamic witness |
| Sections 6, 6.2.1 | `Papers/arxiv_1010_3425/ExtendedStability.lean` | Extended information bases (`ExtSeqVar`), extended stability, extended positivity, and Theorem 6.1 (sequential randomization) |
| Section 6.2.2 | `Papers/arxiv_1010_3425/SequentialIrrelevance.lean` | Sequential irrelevance, Theorem 6.2, and finite witness proving extended positivity is indispensable |
| Sections 7.2.1–7.2.3 | `Papers/arxiv_1010_3425/ExtendedStabilityGraph.lean` | Graphical stability, sequential randomization, and sequential irrelevance criteria on ordered extended DAGs |
| Sections 7.2.1–7.2.3 (Figure 6) | `Papers/arxiv_1010_3425/BackDoorStability.lean` | Outgoing-arc surgery and back-door equivalences (see Formalization Notes §2) and Figure 6 domain digraphs (`paxTrial1DomainDigraph`, `paxTrial2DomainDigraph`) |
| Section 7.2.3 (Figure 6) | `Papers/arxiv_1010_3425/StabilityExamples.lean` | Binary CPT witnesses on Figure 6 demonstrating simple stability despite simultaneous randomization/irrelevance failure |
| Sections 8.2, 8.2.1 | `Papers/arxiv_1010_3425/GraphicalGRecursion.lean` | Hybrid extended-stability CPT families and graphical bridge distributions (`extBridgeDist`, `obsBridgeDist`) |
| Sections 8.2.1, 9 (Theorem 8.2, Theorem 9.1) | `Papers/arxiv_1010_3425/AdmissibleIdentification.lean` | Proof of Theorem 8.2 and end-to-end admissible-sequence $G$-recursion identification |
| Section 8.3.2 (Example 8.1, Figures 9–12) | `Papers/arxiv_1010_3425/PearlRobinsExample.lean` | Pearl–Robins two-stage domain digraph, action parent specs, and graphical separation checks across Figures 9–12 |
| Section 8.3.2 (Example 8.1) | `Papers/arxiv_1010_3425/PearlRobinsWitness.lean` | Concrete binary CPT witness refuting simple stability while identifying interventional consequence via $G$-recursion |
| Sections 10.1 | `Papers/arxiv_1010_3425/PointCondIndep.lean` | Point-valued conditional independence (`PointCondIndep`), simultaneous potential-response spaces (`PotRespVar`), and Conditions 10.1–10.3 |
| Section 10.1 (Lemma 10.1, Theorem 10.2) | `Papers/arxiv_1010_3425/PotentialResponse.lean` | Proof of Lemma 10.1, simple stability, and full-trajectory positivity (Theorem 10.2) |
| Section 10.1 | `Papers/arxiv_1010_3425/PotentialResponseIdentification.lean` | Potential-response $G$-recursion identification and explicit non-static `N = 2` stability witness |
| Section 10.2 (Conditions 10.4–10.7, Definition 10.1) | `Papers/arxiv_1010_3425/WeakPotentialResponse.lean` | Weak potential-response carriers (`WeakPotRespVar`), evaluability, fictitious bridge distributions (`fictitiousDist`), and sharp Theorem 10.3 |
| Section 10.2 (Corollary 10.4, Formalization Notes §1) | `Papers/arxiv_1010_3425/WeakPRIdentification.lean` | Response-marginal $\mathrm{Law}(Y_e) \ll \mathrm{Law}(Y_o)$, Corollary 10.4, and `weakErrataDist_counterexample` |
| Umbrella export | `Papers/arxiv_1010_3425.lean` | Re-exports all 26 modules of the formalization |
