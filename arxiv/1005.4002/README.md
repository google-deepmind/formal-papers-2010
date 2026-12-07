# Implicit Particle Filters for Data Assimilation (`arXiv:1005.4002v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Alexandre J. Chorin, Matthias Morzfeld, and Xuemin Tu**, *"Implicit particle filters for data assimilation"*, `arXiv:1005.4002v1` (21 May 2010).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `megatheorem` axioms, exported via [`Papers/arxiv-1005.4002.lean`](Papers/arxiv_1005_4002/).

---

## Mathematical Overview and Scope

The paper develops implicit particle filters for nonlinear state-space data assimilation, where particles are updated individually by drawing a sample $\xi \sim \mathcal{N}(0, I_m)$ from a fixed standard Gaussian reference distribution and solving the algebraic equation
$$F(X) - \phi = \frac{1}{2}\|\xi\|^2, \qquad \exp(-F(X)) = P(X^{n+1}\mid X^n)\,P(b^{n+1}\mid X^{n+1}),$$
so that particles are guided directly into the high-probability region of the posterior density without requiring a global prior proposal guess. It further develops iterative and closed-form solution methods (including nonconvex $U$-shaped potentials and substitute potentials), high-dimensional spherical trace approximations, backward smoothing and sparse-observation extensions, benchmark examples, and a Robbins–Monro stochastic-approximation algorithm for parameter identification.

Every mathematical definition, algebraic solver, probabilistic identity, convergence theorem, analytical benchmark, and source discrepancy across Sections 1–6 of `arXiv:1005.4002v1` is formalized on genuine Euclidean, measure-theoretic, and Gaussian probability spaces (`EuclideanSpace ℝ (Fin m)`, `MeasureTheory.Measure`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasGaussianLaw`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.robbinsMonroIter`):

1. **State-Space SDE, Sequential Bayesian Filtering & Implicit Sampling (Sections 1 & 2, [`Framework.lean`](Papers/arxiv_1005_4002/Framework.lean))**:
   * Formalizes Euler–Maruyama SDE transitions (`eulerTransitionMean`, `eulerTransitionCov`, `eulerTransitionPDF`) and nonlinear Gaussian observation models $b^n = h(x^n) + G W^n$ (`obsNoiseCov`, `obsGaussianPDF`, `hasLaw_obs_add_mulVec`, `pdf_obs_add_mulVec`).
   * Establishes one-step joint and marginalized Bayesian filtering densities (`jointStepPDF`, `marginalFilterPDF`, `integral_jointStepPDF_fst_eq_marginalFilterPDF`) and proves that marginalizing out $x^n$ is necessary (`not_exists_unmarginalized_bayes_recurrence`).
   * Formalizes the implicit sampling equation $F(X) - \phi = \frac{1}{2}\|\xi\|^2$ over the standard Gaussian reference law `stdRefMeasure m`, Jacobian-weighted unbiasedness (`integral_implicitWeight_stdRefMeasure`, `selfNormalized_implicitWeight_eq`), necessity of two branches (`single_branch_abs_not_unbiased`), inverse-CDF resampling (`resampleIndex`, `setIntegral_resampleIndex`), constant-weight Radon–Nikodym optimality (`rnDeriv_map_stdRefMeasure_posteriorMeasure`), scalar and multidimensional $U$-shaped potentials (`IsUShapedScalar`, `IsUShapedVec`), and unbiased substitute-potential compensation (`substitutePhi`, `IsImplicitSampleMap.of_substitute`, `paperBiasedSubstitutePhi_biased_counterexample`).

2. **Algorithm (A) Linearization & Linear/Affine Exact Solvers (Section 3, [`IterativeSolvers.lean`](Papers/arxiv_1005_4002/IterativeSolvers.lean))**:
   * Formalizes local observation linearization (`linearizedObs`) and pseudo-Gaussian completion of squares (`pseudoGaussian_completion_of_squares`), proving that any convergent iterate solves $F(X) - \phi = \frac{1}{2}\xi^2$ (`algoAIter_tendsto_solves_main`).
   * Proves unconditional injectivity of any fixed-point map (`injOn_of_algoAStep_fixedPoint`), characterizes global surjectivity (`bijective_of_algoAStep_fixedPoint_iff`), and constructs an explicit smooth strictly convex cubic-observation counterexample (`not_surjective_algoA_fixedPoint_stronglyConvex_cubic`).
   * Proves one-step exactness, Woodbury offset $\phi$, and particle-independent Jacobians for scalar affine observations (`isImplicitSampleMapScalar_affine`, `implicitJacobianScalar_affine`) and multivariate linear-Gaussian observations (`linearImplicitVecMap`).

3. **Algorithm (B) $U$-Shaped Two-Branch Bijection & Guarded Newton Iteration (Section 3, [`UShapedSolvers.lean`](Papers/arxiv_1005_4002/UShapedSolvers.lean))**:
   * Proves convexity-coercivity sufficiency (`isUShapedScalar_of_strictConvexOn_coercive`) and constructs a smooth non-convex $U$-shaped potential (`exists_smooth_isUShapedScalar_not_convex`).
   * Constructs the canonical two-branch implicit sampling map `uShapedImplicitMap`, proving strict monotonicity, bijectivity, continuity on $\mathbb{R}$, differentiability on $\{0\}^c$ (`hasDerivAt_uShapedImplicitMap`), and exact `IsImplicitSampleMapScalar` verification (`isImplicitSampleMapScalar_uShapedImplicitMap`).
   * Formalizes safeguarded non-leaping branch-clamping Newton iteration (`clampedBranchStep`, `guardedNewtonStep`, `guardedNewtonIter`), proving branch invariance (`guardedNewtonIter_same_branch`) and spurious-free fixed-point characterization (`guardedNewtonStep_fixedPoint_iff`).

4. **High-Dimensional Spherical Concentration & Backward Smoothing (Sections 3 & 4, [`SphericalAndSmoothing.lean`](Papers/arxiv_1005_4002/SphericalAndSmoothing.lean))**:
   * Proves radial unit-direction spherical moments $\mathbb{E}[\eta_i \eta_j] = \delta_{ij}/m$ and $\mathbb{E}[\eta^T A \eta] = \mathrm{trace}(A)/m$ (`integral_unitDir_mul_stdRefMeasure`, `integral_unitDir_quadForm_stdRefMeasure`).
   * Formalizes the isotropic trace ansatz $y = \xi / \sqrt{\Lambda}$ (`isotropicTraceMap`) with constant Jacobian $\Lambda^{-m/2}$ (`implicitJacobian_isotropicTraceMap`), halved compensation $\phi_{\min} + \frac{1}{2}\lambda^2(\eta^T A\eta - \Lambda)$ (`isotropicCompensatedPhi`, `isImplicitSampleMap_isotropicTraceMap`), and the non-integrable counterexample for the unhalved expression (`paperUnhalvedIsotropicPhi_counterexample`).
   * Computes exact spherical fourth moments and quadratic-form variance, proving convergence in probability $\eta^T A_n \eta - \Lambda_n \to 0$ as $m \to \infty$ (`tendsto_prob_unitDir_quadForm_sub_traceAvg`).
   * Formalizes single-step backward smoothing (`backwardCondPDF`, `selfNormalized_backwardSmoothPotential_eq`, `backwardUnnormPDF_euler_pos_and_integrable`).

5. **Two-Step Sparse-Observation Joint Implicit Sampling (Section 4, [`SparseObservations.lean`](Papers/arxiv_1005_4002/SparseObservations.lean))**:
   * Formalizes $2m$-dimensional block splitting (`twoStepFst`, `twoStepSnd`, `joinTwoStep`, `splitTwoStepCLE`, `splitTwoStepEquiv`), volume preservation (`measurePreserving_splitTwoStepEquiv`), and independent $m$-dimensional standard Gaussian splitting (`map_stdRefMeasure_splitTwoStepEquiv`).
   * Formalizes the joint two-step sparse-observation potential `sparseTwoStepPotential`, Fubini partition-function identity (`integral_sparseTwoStepUnnormPDF_eq_double`), self-normalized implicit-sampling unbiasedness (`selfNormalized_sparseTwoStepPotential_eq`), and Euler–Maruyama / Gaussian observation instantiation (`sparseTwoStepUnnormPDF_euler_pos_and_integrable`).

6. **Double-Well SDE, Rare-Event Linear Filtering & Cubic Observations (Section 5, [`Examples.lean`](Papers/arxiv_1005_4002/Examples.lean))**:
   * Formalizes the double-well potential $V(x) = 2.5(x^2 - 0.5)^2$ (`doubleWellPotential`, `deriv_doubleWellPotential`, `neg_deriv_doubleWellPotential_ne_paper_claim`) and proves strict convexity and closed-form minimum/Jacobian of the one-step Euler–Maruyama target potential (`strictConvexOn_doubleWellStepF`, `min_doubleWellStepF`, `isImplicitSampleMapScalar_doubleWellStepMap`).
   * Proves exact normalization and posterior mean $\frac{\sigma b}{\sigma + s}$ for the linear rare-event Gaussian posterior (`integral_mul_linearRareEventPostPDF`), exact Table III values at $\sigma = s = 0.1$ (`tableIII_exact_means`), constant-weight Radon–Nikodym optimality (`rnDeriv_linearRareEventMap_eq_one`), and exponential high-dimensional standard importance-sampling variance blowup vs constant implicit weights (`stdIS_highDim_secondMomentRatio`, `stdIS_highDim_relVar_pos_and_tendsto_atTop`, `implicitFilter_highDim_weight_const`).
   * Proves the exact $U$-shapedness threshold $|b| \le \frac{4}{3\sqrt{3}}$ for cubic observations $h(x) = x^3$ at $\sigma = s = 0.1$ (`isUShapedScalar_cubicObsStdF_of_abs_le`), non-$U$-shapedness for $|b| \ge 0.77$ (`not_isUShapedScalar_cubicObsStdF_of_abs_ge`), unbiasedness of the Figure 3 piecewise-linear chord substitute $F_0$ (`chordSubstituteF`, `selfNormalized_chordSubstitute_eq`), and exact Table V $b = 0$ posterior mean `0` (`integral_mul_cubicObsStdPostPDF_zero`).

7. **Stochastic-Approximation Parameter Identification (Section 6, [`ParameterIdentification.lean`](Papers/arxiv_1005_4002/ParameterIdentification.lean))**:
   * Formalizes the Robbins–Monro parameter recursion $\sigma_{n+1} = \sigma_n - \alpha_n T(\sigma_n)$ (`paramIdentIter`, `paramIdentIter_eq_robbinsMonroIter`), harmonic step-size verification (`isRobbinsMonroStepSize_harmonicParamStep`), and almost-sure plus $L^2$ convergence (`paramIdentIter_ae_tendsto_of_gladyshev_bdd`, `paramIdentIter_ae_and_l2_tendsto_of_stronglyMonotone_bdd`).
   * Formalizes the normalized lag-1 increment autocorrelation `lagOneAutocorr` and segmented estimator `segmentedLagOneAutocorr`, proving $|T| \le |C|$, alternating-sign antisymmetry (`lagOneAutocorr_altSignFlip`), and $\mathbb{E}[T] = 0$ under mutually independent symmetric increments.
   * Proves mutual independence of Kalman filter increments at the true step variance (`iIndepFun_rwFilterIncrement_at_true_param`), closed-form mismatch covariance (`covariance_rwFilterIncrement_mismatch`) and its sign characterization (`covariance_rwFilterIncrement_mismatch_sign`, which yields the opposite sign to $C > 0$ in Equation (11), $\sigma_{n+1} = \sigma_n - \alpha_n T(\sigma_n)$, since $\mathbb{E}[\Delta_1\Delta_0] < 0$ when $v > v^*$), and the $N = 100$ Gaussian empirical variance formula $0.02\,\sigma^2$ (`variance_reconstructedGaussianVar_100`, `variance_reconstructedGaussianVar_100_ne_paper_claim`).

8. **Empirical Monte Carlo Tables & Plots**:
   * Numerical simulation tables (Tables I, II, IV, VI, and the empirical simulation columns of Tables III and V) and Monte Carlo trajectory/histogram plots (Figures 1–3) illustrate the analytical algorithms proved in Sections 1–6; all exact analytical quantities in those tables and figures are formalized above.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:1005.4002v1`) | Mathematical Content | Lean 4 Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`CMT10.tex`, ll. 49–259) | Euler–Maruyama SDE transitions, Gaussian observation densities, joint/marginal Bayes recurrence, implicit sampling `F(X) - φ = ‖ξ‖² / 2`, Jacobian-weighted unbiasedness, inverse-CDF resampling, constant-weight RN optimality, `$U$`-shaped potentials & substitute compensation | [`Framework.lean`](Papers/arxiv_1005_4002/Framework.lean): `eulerTransitionPDF`, `obsGaussianPDF`, `jointStepPDF`, `marginalFilterPDF`, `not_exists_unmarginalized_bayes_recurrence`, `stdRefMeasure`, `implicitWeight`, `IsImplicitSampleMap`, `integral_implicitWeight_stdRefMeasure`, `selfNormalized_implicitWeight_eq`, `resampleIndex`, `rnDeriv_map_stdRefMeasure_posteriorMeasure`, `IsUShapedScalar`, `IsUShapedVec`, `substitutePhi`, `IsImplicitSampleMap.of_substitute`, `paperBiasedSubstitutePhi_biased_counterexample` |
| Section 3, Algorithm (A) & Linear Case (`CMT10.tex`, ll. 261–336) | Pseudo-Gaussian linearization, convergent limit solver, fixed-point injectivity vs surjectivity counterexample, one-step scalar affine & multivariate linear-Gaussian solvers with Woodbury `φ` | [`IterativeSolvers.lean`](Papers/arxiv_1005_4002/IterativeSolvers.lean): `gaussianObsTargetF`, `linearizedObs`, `pseudoGaussian_completion_of_squares`, `algoAIter_tendsto_solves_main`, `injOn_of_algoAStep_fixedPoint`, `bijective_of_algoAStep_fixedPoint_iff`, `not_surjective_algoA_fixedPoint_stronglyConvex_cubic`, `isImplicitSampleMapScalar_affine`, `linearImplicitVecMap` |
| Section 3, Algorithm (B) (`CMT10.tex`, ll. 338–362) | `$U$`-shaped sufficiency & smooth non-convex witness, canonical two-branch bijection & regularity on `{0}ᶜ`, safeguarded non-leaping Newton iteration | [`UShapedSolvers.lean`](Papers/arxiv_1005_4002/UShapedSolvers.lean): `isUShapedScalar_of_strictConvexOn_coercive`, `exists_smooth_isUShapedScalar_not_convex`, `uShapedImplicitMap`, `hasDerivAt_uShapedImplicitMap`, `isImplicitSampleMapScalar_uShapedImplicitMap`, `clampedBranchStep`, `guardedNewtonStep`, `guardedNewtonIter_same_branch`, `guardedNewtonStep_fixedPoint_iff` |
| Section 3 (Isotropic Trace) & Section 4 (`CMT10.tex`, ll. 364–436) | Spherical unit-vector moments `δ_{ij}/m` & `trace(A)/m`, isotropic trace ansatz, halved compensation vs unhalved counterexample, fourth moments & WLLN as `m → ∞`, single-step backward smoothing | [`SphericalAndSmoothing.lean`](Papers/arxiv_1005_4002/SphericalAndSmoothing.lean): `unitDir`, `traceAvg`, `integral_unitDir_mul_stdRefMeasure`, `integral_unitDir_quadForm_stdRefMeasure`, `isotropicTraceMap`, `isotropicCompensatedPhi`, `isImplicitSampleMap_isotropicTraceMap`, `paperUnhalvedIsotropicPhi_counterexample`, `tendsto_prob_unitDir_quadForm_sub_traceAvg`, `backwardCondPDF`, `selfNormalized_backwardSmoothPotential_eq`, `backwardUnnormPDF_euler_pos_and_integrable` |
| Section 4, Sparse Observations (`CMT10.tex`, ll. 439–450) | `2m`-dimensional block splitting, volume & Gaussian reference splitting, two-step sparse-observation potential, Fubini partition function, self-normalized unbiasedness & Euler–Maruyama instantiation | [`SparseObservations.lean`](Papers/arxiv_1005_4002/SparseObservations.lean): `twoStepFst`, `twoStepSnd`, `joinTwoStep`, `splitTwoStepCLE`, `splitTwoStepEquiv`, `measurePreserving_splitTwoStepEquiv`, `map_stdRefMeasure_splitTwoStepEquiv`, `sparseTwoStepPotential`, `integral_sparseTwoStepUnnormPDF_eq_double`, `selfNormalized_sparseTwoStepPotential_eq`, `sparseTwoStepUnnormPDF_euler_pos_and_integrable` |
| Section 5 (`CMT10.tex`, ll. 453–725) | Double-well SDE potential & one-step convexity, linear rare-event posterior & Table III exact means, high-dimensional Bickel–Li–Bengtsson variance blowup, cubic `h(x) = x³` `$U$`-shaped threshold `|b| ≤ 4/(3√3)`, Fig. 3 chord substitute `F₀`, Table V `b = 0` symmetry | [`Examples.lean`](Papers/arxiv_1005_4002/Examples.lean): `doubleWellPotential`, `neg_deriv_doubleWellPotential_ne_paper_claim`, `strictConvexOn_doubleWellStepF`, `min_doubleWellStepF`, `linearRareEventPostPDF`, `integral_mul_linearRareEventPostPDF`, `tableIII_exact_means`, `stdIS_highDim_secondMomentRatio`, `stdIS_highDim_relVar_pos_and_tendsto_atTop`, `cubicObsStdF`, `isUShapedScalar_cubicObsStdF_of_abs_le`, `not_isUShapedScalar_cubicObsStdF_of_abs_ge`, `chordSubstituteF`, `selfNormalized_chordSubstitute_eq`, `integral_mul_cubicObsStdPostPDF_zero` |
| Section 6 (`CMT10.tex`, ll. 727–835) | Robbins–Monro parameter recursion & harmonic step size, Gladyshev a.s. & strongly monotone a.s.+$L^2$ convergence, lag-1 autocorrelation `T(Δ)` & segmentation, random-walk Kalman filter independence at `σ*` & mismatch covariance, `N = 100` Gaussian variance benchmark | [`ParameterIdentification.lean`](Papers/arxiv_1005_4002/ParameterIdentification.lean): `paramIdentIter`, `paramIdentIter_eq_robbinsMonroIter`, `isRobbinsMonroStepSize_harmonicParamStep`, `paramIdentIter_ae_tendsto_of_gladyshev_bdd`, `paramIdentIter_ae_and_l2_tendsto_of_stronglyMonotone_bdd`, `lagOneAutocorr`, `segmentedLagOneAutocorr`, `lagOneAutocorr_altSignFlip`, `integral_lagOneAutocorr_eq_zero_of_iIndepFun_symm`, `iIndepFun_rwFilterIncrement_at_true_param`, `covariance_rwFilterIncrement_mismatch`, `variance_reconstructedGaussianVar_100`, `variance_reconstructedGaussianVar_100_ne_paper_claim` |

---

## Formalization Notes

**Source work**: Alexandre J. Chorin, Matthias Morzfeld, and Xuemin Tu, *"Implicit particle filters for data assimilation"*, `arXiv:1005.4002v1` (submitted 21 May 2010), https://arxiv.org/abs/1005.4002.

---

### Item 1 — Section 2 (`CMT10.tex`, Equations (3)–(4), lines 122–142): Marginalization over $x^n$ in the Sequential Bayes Recurrence

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 2 (`CMT10.tex`, Equations (3)–(4), lines 122–142), the sequential filtering recurrence is written without integrating out $x^n$ on the right-hand side:
$$P_{n+1}(x^{n+1}) = P_n(x^n)\,P(x^{n+1}\mid x^n)\,P(b^{n+1}\mid x^{n+1}) / Z_0.$$

#### Note

The product $P_n(x^n)\,P(x^{n+1}\mid x^n)\,P(b^{n+1}\mid x^{n+1}) / Z_0$ is the normalized joint conditional density $P(x^n, x^{n+1} \mid b^{1:n+1})$ on the product space (`jointStepPDF`), whereas the marginal posterior density $P_{n+1}(x^{n+1})$ is obtained by integrating over $x^n$ (`marginalFilterPDF`). When $P(x^{n+1}\mid x^n)$ depends nontrivially on $x^n$, no function of $x^{n+1}$ alone can equal $P_n(x^n)\,P(x^{n+1}\mid x^n)\,P(b^{n+1}\mid x^{n+1}) / Z_0$ identically in $x^n$.

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/Framework.lean`](Papers/arxiv_1005_4002/Framework.lean):
* **Amended joint and marginal recurrences**: `jointStepPDF`, `marginalFilterPDF`, and `integral_jointStepPDF_fst_eq_marginalFilterPDF` ($\int P(x^n, x^{n+1} \mid b^{1:n+1})\,dx^n = P_{n+1}(x^{n+1})$).
* **Compiling counterexample**: `Papers.arxiv_1005_4002.not_exists_unmarginalized_bayes_recurrence` exhibits positive Gaussian densities for which no function $P_{n+1}(x^{n+1})$ satisfies the unmarginalized identity for all $x^n, x^{n+1}$.

---

### Item 2 — Section 3 (`CMT10.tex`, lines 279, 313–314): Surjectivity of Algorithm (A) Fixed-Point Maps

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 3 (`CMT10.tex`, lines 279, 313–314), under the assumption that $F$ is convex upwards, the paper states that Algorithm (A), when it converges, produces a mapping $\xi \mapsto X(\xi)$ that is *"one to one and onto"*.

#### Note

Any fixed-point map $X(\xi)$ of the pseudo-Gaussian linearization iteration satisfies $F(X(\xi)) - \phi(X(\xi)) = \xi^2/2$ and is inverted on its range by `algoAInvMap`, making $X$ unconditionally injective (`injOn_of_algoAStep_fixedPoint`). However, global surjectivity onto $\mathbb{R}$ holds if and only if `algoAInvMap` is injective (`bijective_of_algoAStep_fixedPoint_iff`), which can fail even when $F$ is $C^\infty$ and strictly convex on $\mathbb{R}$. For example, with $m_0 = 0, v_x = 1, s = 1, b = 0$ and cubic observation $h(x) = (x - 4)^3$, the potential $F(x) = \frac{1}{2}x^2 + \frac{1}{2}(x - 4)^6$ is smooth and strictly convex on $\mathbb{R}$, yet `algoAInvMap` fails to be injective and no global fixed-point map is surjective onto $\mathbb{R}$.

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/IterativeSolvers.lean`](Papers/arxiv_1005_4002/IterativeSolvers.lean):
* **Amended injectivity and bijectivity criterion**: `injOn_of_algoAStep_fixedPoint` and `bijective_of_algoAStep_fixedPoint_iff`.
* **Compiling counterexample**: `Papers.arxiv_1005_4002.not_surjective_algoA_fixedPoint_stronglyConvex_cubic`.

---

### Item 3 — Section 3 (`CMT10.tex`, Equations (7)–(9), line 397): Factor of $1/2$ in Isotropic Trace Compensation

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 3 (`CMT10.tex`, line 397), after rewriting $F(X) - \phi_{\min} = \frac{1}{2}(X - a)^T A(X - a) = \frac{1}{2}\|\xi\|^2$ as $y^T A y = \|\xi\|^2$ (Equation (7)) and replacing $\lambda^2(\eta^T A\eta) = \|\xi\|^2$ (Equation (8)) by $\lambda^2 \Lambda = \|\xi\|^2$ (Equation (9)), the text states that the difference can be compensated by adding $\lambda^2[(\eta^T A\eta) - \Lambda]$ to $\phi$.

#### Note

Because Equations (7)–(9) multiply $F(X) - \phi_{\min} = \frac{1}{2}\|\xi\|^2$ by $2$, we have
$$F(a + \lambda\eta) - \phi_{\min} = \frac{1}{2}\lambda^2(\eta^T A\eta) = \frac{1}{2}\|\xi\|^2 + \frac{1}{2}\lambda^2[(\eta^T A\eta) - \Lambda].$$
Exact unbiasedness therefore requires adding $\frac{1}{2}\lambda^2[(\eta^T A\eta) - \Lambda]$ (`isotropicCompensatedPhi`). Omitting the factor $1/2$ (`paperUnhalvedIsotropicPhi`) violates $F(X) - \phi = \frac{1}{2}\|\xi\|^2$ and can make the particle weight $\exp(-\phi) J$ non-integrable under the standard Gaussian reference measure (for example, in $m = 2$ dimensions with $A = \mathrm{diag}(6, 1)$).

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/SphericalAndSmoothing.lean`](Papers/arxiv_1005_4002/SphericalAndSmoothing.lean):
* **Amended halved compensation**: `isotropicCompensatedPhi` and `isImplicitSampleMap_isotropicTraceMap`.
* **Compiling counterexample**: `Papers.arxiv_1005_4002.paperUnhalvedIsotropicPhi_counterexample`.

---

### Item 4 — Section 3 (`CMT10.tex`, line 406) & Section 5 (`CMT10.tex`, line 657): Sign of Substitute Potential Compensation

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 3 (`CMT10.tex`, line 406) and Section 5 (`CMT10.tex`, line 657), when replacing a non-$U$-shaped potential $F$ by a $U$-shaped substitute $F_0$ satisfying $F_0(X) - \phi_0 = \frac{1}{2}\|\xi\|^2$, the prose states that one compensates by adding $F_0(X) - F(X)$ to $\phi_0$ (writing $\phi = \min F_0 + F_0(x) - F(x)$).

#### Note

Rearranging $F_0(X) - \phi_0 = \frac{1}{2}\|\xi\|^2$ gives
$$F(X) - (\phi_0 + F(X) - F_0(X)) = F_0(X) - \phi_0 = \frac{1}{2}\|\xi\|^2,$$
so the unbiased additive term is $\phi = \phi_0 + F(X) - F_0(X)$ (`substitutePhi`). Using the opposite sign $\phi_0 + F_0(X) - F(X)$ (`paperBiasedSubstitutePhi`) yields $F(X) - \phi = \frac{1}{2}\|\xi\|^2 + 2(F(X) - F_0(X))$, biasing expectations. For $F_0(x) = x^2/2$, $F(x) = (x - 1)^2/2$, $\phi_0 = 0$, and $X(\xi) = \xi$, the sign-flipped weight produces self-normalized mean $-1$ instead of the true posterior mean $+1$.

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/Framework.lean`](Papers/arxiv_1005_4002/Framework.lean):
* **Amended unbiased compensation**: `substitutePhi`, `IsImplicitSampleMap.of_substitute`, and `IsImplicitSampleMapScalar.of_substitute`.
* **Compiling counterexample**: `Papers.arxiv_1005_4002.paperBiasedSubstitutePhi_biased_counterexample`.

---

### Item 5 — Section 5 (`CMT10.tex`, lines 465–466): Derivative of the Double-Well Potential

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 5 (`CMT10.tex`, lines 465–469), the double-well potential is defined as $V(x) = 2.5(x^2 - 0.5)^2$ (with wells at $x = \pm\sqrt{1/2}$), and the accompanying force is written as $f(x) = -\nabla V = -10x(x^2 - 1)$.

#### Note

Differentiating $V(x) = \frac{5}{2}(x^2 - \frac{1}{2})^2$ yields $V'(x) = 10x(x^2 - \frac{1}{2})$, so $-\nabla V(x) = -10x(x^2 - \frac{1}{2})$ rather than $-10x(x^2 - 1)$ (which corresponds to $\frac{5}{2}(x^2 - 1)^2$ with wells at $x = \pm 1$). For every $x \ne 0$, the two expressions disagree (for example, at $x = 1$, $-V'(1) = -5 \ne 0$).

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/Examples.lean`](Papers/arxiv_1005_4002/Examples.lean):
* **Amended derivative and minima**: `doubleWellPotential`, `hasDerivAt_doubleWellPotential`, `deriv_doubleWellPotential`, and `doubleWellPotential_eq_zero_iff`.
* **Compiling counterexample**: `Papers.arxiv_1005_4002.neg_deriv_doubleWellPotential_ne_paper_claim`.

---

### Item 6 — Section 6 (`CMT10.tex`, lines 795–798): Variance of the Empirical Variance Estimator for $N = 100$ Gaussian Samples

#### Source Location and Statement (`arXiv:1005.4002v1`)

In Section 6 (`CMT10.tex`, lines 795–798), discussing direct-observation benchmarks for the parameter $\sigma$, the text states:
> *"Given $100$ samples of a Gaussian variable of mean $0$ and variance $\sigma$, the variance reconstructed from the observations is a random variable of mean $\sigma$ and variance $.16\cdot\sigma$;"*

#### Note

For $Z_1, \dots, Z_N \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, v)$ with variance $v = \sigma > 0$, $\mathbb{E}[Z_i^2] = v$ and $\mathrm{Var}(Z_i^2) = \mathbb{E}[Z_i^4] - (\mathbb{E}[Z_i^2])^2 = 3v^2 - v^2 = 2v^2$. Thus the unbiased sample variance $\hat v_N = \frac{1}{N}\sum_{i=1}^N Z_i^2$ has $\mathbb{E}[\hat v_N] = v$ and
$$\mathrm{Var}(\hat v_N) = \frac{2v^2}{N},$$
which at $N = 100$ equals $0.02\,v^2$ (standard deviation $\sqrt{0.02}\,v \approx 0.1414\,v$) rather than $0.16\,v$, differing for every $v > 0$ with $v \ne 8$ (in particular at the paper's benchmark value $v = 10^{-2}$ and at $v = 1$).

#### Formal Counterexample and Amended Theorems in Lean 4

In [`Papers/arxiv-1005.4002/ParameterIdentification.lean`](Papers/arxiv_1005_4002/ParameterIdentification.lean):
* **Amended general and $N = 100$ identities**: `reconstructedGaussianVar`, `integral_reconstructedGaussianVar`, `variance_sq_gaussianReal_zero`, `variance_reconstructedGaussianVar`, and `variance_reconstructedGaussianVar_100`.
* **Compiling counterexample**: `Papers.arxiv_1005_4002.variance_reconstructedGaussianVar_100_ne_paper_claim` and `Papers.arxiv_1005_4002.reconstructedGaussianVar_100_benchmark_examples`.

## Source & Attribution

- **Title**: *Implicit particle filters for data assimilation*
- **Author(s)**: Alexandre J. Chorin, Matthias Morzfeld, Xuemin Tu
- **Copyright**: Copyright © 2010 Alexandre J. Chorin, Matthias Morzfeld, Xuemin Tu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.4002 (`arXiv:1005.4002v1`, submitted 21 May 2010); arXiv math.NA (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-1005.4002.lean` and `Papers/arxiv-1005.4002/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:1005.4002v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.
