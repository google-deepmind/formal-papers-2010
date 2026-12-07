# Exact Bivariate Polynomial Factorization in Q by Approximation of Roots (`arXiv:1008.3596v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Exact Bivariate Polynomial Factorization in Q by Approximation of Roots* by Yong Feng, Wenyuan Wu, and Jingzhong Zhang (`arXiv:1008.3596v1`).

## Scope

This formalization covers all definitions, theorems, lemmas, propositions, algebraic algorithm steps, and worked examples of Sections 2–6 of `arXiv:1008.3596v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Section 2 (`Preparation`)**: univariate straight-line and unimodular gamma-trick homotopies (Section 2.1, Eqs. (1)–(4)), Zariski genericity (Definition 1, Section 2.2), Sommese–Wampler's Coefficient-Parameter Homotopy Theorem (Theorem 1, Eq. (5), Section 2.3: uniform nonsingular solution count `N`, Zariski-open generic locus `U`, proper `(m - 1)`-dimensional exceptional affine variety `Y`, `N` continuous nonsingular paths on `[0, 1)`, and `t → 1⁻` limit coverage of all nonsingular target roots), counterexample to Zariski-genericity plus general `ℂ^m` Lebesgue measure-zero and dense-complement repairs for Lemma 1 (Section 2.3), and variable separation via `∂_x` (Section 2.4).
- **Section 3 (`Minimal Polynomial by Approximation`)**: Kannan–Lenstra–Lovász (KLL) lattice basis construction (Algorithm 1, Eq. (6)), exact `kllPrecision` and `kllNormBound` LLL short-vector existence for all `1 ≤ n₀ ≤ d`, sharp Sylvester–Hadamard resultant soundness at the exact threshold `kllThreshold d H < 2^s`, degree minimality, unified arbitrary-`α` recovery (`‖αBar‖ ≤ 1` and reciprocal `1 < ‖αBar‖`), verified exact-integer LLL with incremental Bareiss Gram-minor tracking, and Theorem 2 (`thm_minipoly`): exact primitive minimal polynomial recovery in `O(n₀ · d^4 (d + log H))` arithmetic operations on integers having `O(d^2 · (d + log H))` binary bits.
- **Section 4 (`Finding More Polynomials by Continuation`)**: continuation homotopy (Eq. (7)), degree-detection homotopy (Eq. (10)), irreducible-component path invariance, Proposition 1 (Eq. (9)), leading-coefficient divisibility (Eq. (8)), and nearest-integer polynomial rounding.
- **Section 5 (`Interpolation`)**: linear independence of `r ≥ 2` `x`-coefficient polynomials for irreducible bivariate polynomials, Vandermonde linear system `V · C = Λ · A` (Eq. (12)), homogeneous scaling characterization (Eq. (13)), minimal node bound `μ = ⌈rn / (r - 1)⌉` (Eq. (14)), Lagrange bivariate interpolation (Algorithm 2), Proposition 2 uniqueness up to scalar, and Examples 5.1 & 5.2 (Eq. (11)).
- **Section 6 (`Combination of Tools`)**: denominator clearing, primitive extraction, exact algebraic factor reconstruction in Algorithm 3 (`Fac`), and Worked Example 6.2 on `f(x, y) = (x y - 2)(x^2 + y^2 - 1)`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`Preparation`) | [`Papers/arxiv_1008_3596/Defs.lean`](Papers/arxiv_1008_3596/Defs.lean) | Bivariate operations (`evalY`, `evalX`, `degY`, `degX`, `coeffXPoly`, `partialX`), `MvPolynomial (Fin 2) R` bridge (`toMvPolynomial`), variable separation (`dvd_liftY_of_dvd_self_partialX`), univariate homotopies (Eqs. (1)–(4): `uniHomotopy`, `gammaHomotopy`, `gammaHomotopy_bad_gamma_finite`), Zariski genericity (Definition 1: `IsZariskiGeneric`), and Lemma 1 counterexample + general `ℂ^m` measure-zero and dense-complement repairs (`not_line_homo_zariskiGeneric`, `not_line_homo_zariskiGeneric_witness`, `line_homo_badSet_volume_zero`, `line_homo_avoid_ae`, `dense_line_homo_avoid`, `line_homo_avoid_unit_disk_complement`, `line_homo_finite_inter_of_nonvanishing_line`). |
| Section 2.3 (`Coefficient-Parameter Homotopy`) | [`Papers/arxiv_1008_3596/CoeffParamHomotopy.lean`](Papers/arxiv_1008_3596/CoeffParamHomotopy.lean) | Polynomial system evaluation, Jacobian, nonsingular solution set and count (Eq. (5): `evalPolySys`, `specPolySys`, `jacobianZ`, `nonsingularSolutions`, `nonsingularSolCount`), Theorem 1 (`thm_coeff_para`), and non-degenerate witness (`quadraticParam_witness`). |
| Section 3 (`Minimal Polynomial by Approximation`) | [`Papers/arxiv_1008_3596/MiniPoly.lean`](Papers/arxiv_1008_3596/MiniPoly.lean) | Polynomial length and height (`polyL2Norm`, `polyHeight`, `polyL2Norm_le_sqrt_mul_polyHeight`), exact precision (`kllPrecision`, `kllThreshold`, `kllNormBound`), rounded KLL lattice (Algorithm 1, Eq. (6): `kllRoundRe`, `kllRoundIm`, `kllLatticeMatrix`, `kllRoundedMatrix`, `linearIndependent_colVec_kllLatticeMatrix`), exact LLL short-vector existence for all `1 ≤ n₀ ≤ d` (`kll_exists_short_reduced_vector`), sharp Sylvester–Hadamard resultant soundness at exact `kllThreshold d H < 2^s` (`kll_short_vector_aeval_eq_zero`), degree minimality (`kll_no_short_vector_below_deg`), exact recovery (`kll_minpoly_recovery`), reciprocal lemmas (`reverse_aeval_inv_eq_zero`, `norm_inv_sub_inv_le_three_mul`), and unified arbitrary-`α` recovery (`kll_minpoly_recovery_arbitrary`). |
| Section 3 (Exact-Integer LLL Bareiss Setup) | [`Papers/arxiv_1008_3596/IntLLLBareiss.lean`](Papers/arxiv_1008_3596/IntLLLBareiss.lean) | Integer binary bit-length and exact arithmetic cost tracking (`bitLength`, `IntCost`, `IntLLLState`, `trackOp`, `op2Sub`, `trackedVecSub`), GSO transvection/swap lemmas, bordered Gram minors (`gramMinor`), and incremental Bareiss row update (`computeRow`, `computeRow_spec`). |
| Section 3 (Exact-Integer LLL Reduction) | [`Papers/arxiv_1008_3596/IntLLL.lean`](Papers/arxiv_1008_3596/IntLLL.lean) | Exact-integer LLL basis reduction (`intLLLReduce`, `intLLLReduceCol`, `intLLL`, `intLLL_spec`) proving unimodularity, `ZLattice.IsLovaszReduced (3 / 4)`, potential swap bound, arithmetic operation bound, and intermediate integer magnitude bound. |
| Section 3 (Theorem 2) | [`Papers/arxiv_1008_3596/MiniPolyComplexity.lean`](Papers/arxiv_1008_3596/MiniPolyComplexity.lean) | Rank-2 KLL Gram determinant bound, `kllMiniPolyRun`, Theorem 2 (`thm_minipoly`) proving exact minimal polynomial recovery for arbitrary algebraic `α` in `O(n₀ · d^4 (d + log H))` arithmetic operations on `O(d^2 · (d + log H))`-bit integers, and non-vacuity witness (`thm_minipoly_witness`). |
| Section 4 (`Finding More Polynomials by Continuation`) | [`Papers/arxiv_1008_3596/Continuation.lean`](Papers/arxiv_1008_3596/Continuation.lean) | Continuation homotopy (Eq. (7): `contHomotopy`), degree-detection homotopy (Eq. (10): `degDetectHomotopy`), irreducible-component path invariance (`degDetect_same_factor`), Proposition 1 root-to-polynomial perturbation bound (Eq. (9): `prop_root2poly`), leading-coefficient divisibility (Eq. (8): `leadingCoeff_primPart_dvd_of_dvd`), and nearest-integer polynomial rounding (`roundPoly_eq_of_norm_sub_lt_half`, `roundPoly_scaled_polyFromRoots_eq`). |
| Section 5 (`Interpolation`) | [`Papers/arxiv_1008_3596/Interpolation.lean`](Papers/arxiv_1008_3596/Interpolation.lean) | Linear independence of `r ≥ 2` `x`-coefficient polynomials for irreducible bivariate polynomials (`two_le_finrank_span_coeffXPoly_of_irreducible`), Vandermonde linear system `V · C = Λ · A` (Eq. (12): `vandermonde_mul_coeffYMatrix_eq_iff`), homogeneous scaling characterization (Eq. (13): `degY_le_iff_high_rows_zero`), minimal node count `μ = ⌈rn / (r - 1)⌉` (Eq. (14): `minExtraNodes`, `le_sub_mul_iff_minExtraNodes_le`), Lagrange bivariate interpolation (Algorithm 2: `lagrangeBivariateInterp`, `degY_lagrangeBivariateInterp_le_of_scaling`), Proposition 2 uniqueness up to scalar (`prop_two_unique_up_to_scalar`), and Examples 5.1 & 5.2 (Eq. (11)). |
| Section 6 (`Combination of Tools`) | [`Papers/arxiv_1008_3596/Factorization.lean`](Papers/arxiv_1008_3596/Factorization.lean) | Denominator clearing and primitive extraction in `Polynomial ℤ[X]` (`clearDenomBivar`, `primPartIntBivar`, `normalize_primPartIntBivar_eq_of_eq_smul`), Algorithm 3 (`Fac`) exact factor reconstruction (`fac_reconstruct_factor`, `fac_reconstruct_factorization`), and Worked Example 6.2 on `f(x, y) = (x y - 2)(x^2 + y^2 - 1)`. |
| Umbrella Export | [`Papers/arxiv_1008_3596.lean`](Papers/arxiv_1008_3596/) | Re-exports all nine submodules above. |

## Formalization Notes

### 1. Zariski Genericity in Lemma 1 (`arXiv:1008.3596v1`, Section 2.3)

#### Source Location

- **Paper**: *Exact Bivariate Polynomial Factorization in Q by Approximation of Roots* (`arXiv:1008.3596v1`)
- **Location**: Section 2.3 (*Coefficient-Parameter Homotopy*), Lemma 1 (lines 321–326 of `main.tex`).

#### Note

Lemma 1 states:
> *Fix a point $q$ and a proper algebraic set $Y$ in $\mathbb{C}^m$. For a generic point $p \in \mathbb{C}^m$, the one-real-dimensional open line segment $\phi(t) := (1 - t) p + t q$, $t \in [0, 1)$ is contained in $\mathbb{C}^m \setminus Y$.*

In Section 2.2 (`main.tex`, lines 274–287), "generic" on $\mathbb{C}^m$ is defined in the sense of the Zariski topology: a property holds for a generic point $p \in \mathbb{C}^m$ if the set of exceptional points $p$ is contained in a proper algebraic subset of $\mathbb{C}^m$ (so the good set contains a nonempty Zariski-open subset of $\mathbb{C}^m$).

For fixed $q \in \mathbb{C}^m$ and a nonempty proper algebraic set $Y \subset \mathbb{C}^m$, the set of points $p \in \mathbb{C}^m$ whose half-open segment $\{(1 - t) p + t q \mid t \in [0, 1)\}$ meets $Y$ is the real cone
$$
\left\{ q + \frac{1}{1 - t}(y - q) \;\middle|\; y \in Y,\ t \in [0, 1) \right\} = \{ q + s(y - q) \mid y \in Y,\ s \ge 1 \}.
$$
Because $s$ is restricted to the real half-line $[1, \infty)$, this exceptional set has real codimension $1$ (and Lebesgue measure zero) rather than complex codimension $1$, and need not be contained in any proper complex algebraic subset of $\mathbb{C}^m$. In particular, when $m = 1$, $Y = \{0\} \subset \mathbb{C}^1$, and $q = (1) \notin Y$, the exceptional locus of $p$ is the negative real ray $(-\infty, 0] \subset \mathbb{C}$, which is infinite and therefore not contained in any proper algebraic subset of $\mathbb{C}^1$.

#### Formalized Counterexample and Repaired Formulations

In [`Papers/arxiv_1008_3596/Defs.lean`](Papers/arxiv_1008_3596/Defs.lean):
- **Counterexample (`Papers.arxiv_1008_3596.not_line_homo_zariskiGeneric` and `not_line_homo_zariskiGeneric_witness`)**: For $m = 1$, $Y = \{0\} \subset \mathbb{C}^1$ (a nonempty proper algebraic set), and $q = (1) \notin Y$, the set $\{p \in \mathbb{C}^1 \mid \forall t \in [0, 1),\ (1 - t) p + t q \notin Y\}$ is not Zariski generic (`¬ IsZariskiGeneric ...`).
- **General $\mathbb{C}^m$ Measure-Zero & Dense-Complement Repair (`line_homo_badSet_volume_zero`, `line_homo_avoid_ae`, `dense_line_homo_avoid`)**: For any dimension $m \in \mathbb{N}$, any proper algebraic set $Y \subset \mathbb{C}^m$, and any $q \in \mathbb{C}^m$, the exceptional set $\{p \in \mathbb{C}^m \mid \exists t \in [0, 1),\ (1 - t) p + t q \in Y\}$ has Lebesgue measure zero in $\mathbb{C}^m$; equivalently, the avoidance property holds Lebesgue-almost everywhere (probability one) and on a dense subset of $\mathbb{C}^m$.
- **Concrete 1D Avoidance & Zariski-Generic Finite Intersection (`line_homo_avoid_unit_disk_complement`, `line_homo_finite_inter_of_nonvanishing_line`)**: Explicit 1D complement $\mathbb{C} \setminus (-\infty, 0]$ avoidance for $Y = \{0\}, q = 1$, and Zariski-generic finite-intersection control for arbitrary $m, Y, q$.

---

### 2. Summation Index Typo in Proof of Proposition 2 (`arXiv:1008.3596v1`, Section 5.2, line 797)

#### Source Location

- **Paper**: *Exact Bivariate Polynomial Factorization in Q by Approximation of Roots* (`arXiv:1008.3596v1`)
- **Location**: Section 5.2 (*Interpolation with indeterminates*), Proof of Proposition 2, line 797 of `main.tex`.

#### Discrepancy and Formalization

In the proof of Proposition 2, the $n + 2$ interpolation nodes are indexed $y_0, y_1, \dots, y_{n+1}$, while the displayed Lagrange interpolation sum on line 797 prints the upper summation limit as $\sum_{i=0}^n \lambda_i f_i(x) \ell_i(y)$ instead of $\sum_{i=0}^{n+1} \lambda_i f_i(x) \ell_i(y)$. In [`Papers/arxiv_1008_3596/Interpolation.lean`](Papers/arxiv_1008_3596/Interpolation.lean), `lagrangeBivariateInterp` and `prop_two_unique_up_to_scalar` sum over all $n + 2$ nodes `Fin (n + 2)`.

## Source & Attribution

- **Title**: *Exact Bivariate Polynomial Factorization in Q by Approximation of Roots*
- **Authors**: Yong Feng, Wenyuan Wu, Jingzhong Zhang
- **Source**: [https://arxiv.org/abs/1008.3596](https://arxiv.org/abs/1008.3596) (`arXiv:1008.3596v1`, 2010-08-21)
- **Copyright**: Copyright © 2010 Yong Feng, Wenyuan Wu, Jingzhong Zhang, retained under the Creative Commons Attribution 3.0 Unported license.
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 3.0 ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modification Notice**: This repository contains an AI-generated Lean 4 formalization (`Papers/arxiv_1008_3596.lean`, `Papers/arxiv_1008_3596/*.lean`, and `Papers/arxiv_1008_3596/README.md`) adapted from the source preprint `arXiv:1008.3596v1`.
- **Non-Endorsement**: This formalization is an independent derivative adaptation and is not endorsed by Yong Feng, Wenyuan Wu, or Jingzhong Zhang.
