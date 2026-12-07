# Integral Representation of Skorokhod Reflection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Venkat Anantharam and Takis Konstantopoulos, *"Integral representation of Skorokhod reflection"*, `arXiv:1003.5638` (`arXiv:1003.5638v1`, 29 March 2010).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Integral representation of Skorokhod reflection*
- **Author(s)**: Venkat Anantharam, Takis Konstantopoulos
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1003.5638 (`arXiv:1003.5638`, `arXiv:1003.5638v1`, 29 March 2010); arXiv math.PR (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and the main characterization theorem of Sections 1–4 of `arXiv:1003.5638v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external `megatheorem` axioms or unproved hypotheses.

- **Section 1 (Deterministic continuous Skorokhod reflection)**: Formalizes the continuous one-sided Skorokhod reflection problem on $\mathbb{R}_+ = [0, \infty)$ via Lebesgue–Stieltjes complementarity $\int_{[0, \infty)} Q(s)\,dY(s) = 0$ and proves existence and uniqueness of the canonical solution $(Q, Y)$ for continuous paths $X : [0, \infty) \to \mathbb{R}$ with $X(0) \ge 0$. (The stochastic examples surveyed in Section 1 — reflected Brownian motion, stationary ergodic fluid queues on $(\Omega, \mathscr{F}, \mathbb{P})$, Little's law under Palm measures, and Lévy local-time queues — are motivational literature background rather than formal statements of the paper.)
- **Section 2 (Signed Borel measures and problem statement)**: Models locally finite signed Borel measures $X$ without atoms on $\mathbb{R}$ and $[0, \infty)$, non-unique decompositions $X = A - C$ into locally finite atomless nonnegative Borel measures, the reflected process $Q^*(t) = \sup_{0 \le s \le t} X(s, t]$, and the integral representation equation $Q(t) = \int_0^t \mathbf{1}(Q(s) > C(s, t])\,dA(s)$.
- **Section 3 (Direct integral representation)**: Proves monotonicity of non-emptying (Lemma 1), the semigroup identity (Lemma 2), additive evolution when $Q^*(s) \ge C(s, t]$ (Lemma 3), exact balance $Q^*(\sigma^*(t)) = C(\sigma^*(t), t]$ at the last dominated time $\sigma^*(t)$, and the direct integral representation of $Q^*$ (Proposition 1), independent of the choice of atomless decomposition $X = A - C$.
- **Section 4 (Maximal solution characterization)**: Formalizes the monotone integral operator $\Theta$ (both on $\mathbb{R}_+ \to \mathbb{R}$ and extended to $\mathbb{R}_+ \to [0, \infty]$ so that $Q_0 = \infty$ is represented directly), the decreasing Picard iterates $Q_{k+1} = \Theta(Q_k) \downarrow Q_\infty$, Lemma 4 ($Q \le Q_\infty$ for every fixed point and $Q^* \le Q_\infty$), the class $\mathcal{R}(X)$ of continuous nondecreasing regulating functions, the operator $\Phi(B) = B \circ \sigma_B$ and its balance law $A(\sigma_B(t)) + B(\sigma_B(t)) = C(t)$, Lemmas 5–9 ($B_k \downarrow B_\infty \in \mathcal{R}(X)$, $\Phi(B_\infty) = B_\infty$, $\Phi(U) = U$, and $B \le U$ for every fixed point $B \in \mathcal{R}(X)$), the conservation identity $Q_k + C = A + B_k$, and Theorem 1 ($Q_\infty = Q^*$ is the unique maximal solution of the integral representation equation). Also includes an explicit Dirac-measure counterexample demonstrating that atomlessness is sharp and two Stieltjes fluid-queue benchmarks.

## Section-to-Module Mapping

| Paper Section (`arXiv:1003.5638v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_1003_5638`) |
|:--- |:--- |:--- |
| Section 1 (continuous Skorokhod reflection) & Section 2 (signed Borel measures, decompositions, continuity) | `Papers/arxiv_1003_5638/SignedMeasures.lean` | `stieltjesOfContinuousMonotone`, `IsSkorokhodReflection`, `skorokhodRegulator`, `skorokhodMap`, `isSkorokhodReflection_skorokhodMap`, `IsSkorokhodReflection.eq_skorokhod`, `existsUnique_isSkorokhodReflection`, `LocallyFiniteSignedMeasure`, `IsAtomlessSignedMeasure`, `IsSignedDecomposition`, `restrictToNNReal`, `cumul`, `intervalMass`, `netIncrement`, `netCumul`, `continuous_cumul` |
| Sections 2–3 (`Q*`, Lemmas 1–3, $\sigma^*(t)$, Proposition 1, operator $\Theta$) | `Papers/arxiv_1003_5638/DirectRepresentation.lean` | `skorokhodReflected`, `LocallyFiniteSignedMeasure.skorokhodReflected`, `IsSignedDecomposition.skorokhodReflected_eq`, `intervalMass_lt_skorokhodReflected_mono`, `skorokhodReflected_semigroup`, `skorokhodReflected_eq_add_netIncrement`, `lastDominatedTime`, `skorokhodReflected_lastDominatedTime`, `thetaOp`, `IsIntegralSolution`, `isIntegralSolution_skorokhodReflected`, `LocallyFiniteSignedMeasure.isIntegralSolution_skorokhodReflected`, `benchmark_linear_drift_nonunique` |
| Section 4 (iterates $Q_k \downarrow Q_\infty$, $\mathcal{R}(X)$, operator $\Phi$, Lemmas 4–9, Theorem 1) | `Papers/arxiv_1003_5638/MaximalSolution.lean` | `thetaOpENNReal`, `thetaIterENNReal`, `thetaSeq`, `thetaLimit`, `IsIntegralSolution.le_thetaLimit`, `IsRegulatingFunction`, `regThreshold`, `regOp`, `IsRegulatingFunction.cumul_add_regThreshold`, `IsRegulatingFunction.regOp`, `regSeq`, `regLimit`, `isRegulatingFunction_regLimit`, `regOp_regLimit`, `skorokhodDeficit`, `regOp_skorokhodDeficit`, `IsRegulatingFunction.le_skorokhodDeficit_of_regOp_eq`, `thetaSeq_add_cumul_eq_cumul_add_regSeq`, `thetaLimit_eq_skorokhodReflected`, `isGreatest_isIntegralSolution`, `existsUnique_maximal_isIntegralSolution`, `LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution`, `LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution_restrictToNNReal`, `atomless_sharpness_dirac_counterexample`, `benchmark_two_regime_maximal` |
| Paper umbrella | `Papers/arxiv-1003.5638.lean` | Re-exports `SignedMeasures`, `DirectRepresentation`, and `MaximalSolution` |
