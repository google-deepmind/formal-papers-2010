# Generalized Newton's Method based on Graphical Derivatives (`arXiv:1009.0410v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T. Hoheisel, C. Kanzow, B. S. Mordukhovich, and H. Phan, *"Generalized
Newton's Method based on Graphical Derivatives"* (`arXiv:1009.0410v1`, compiled TeX source
`hkmp10.tex`).

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing the compiled
manuscript `hkmp10.tex` of T. Hoheisel, C. Kanzow, B. S. Mordukhovich, and H. Phan, *Generalized
Newton's Method based on Graphical Derivatives* (`arXiv:1009.0410v1`, submitted `2010-09-02`). Both
items are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with explicit counterexamples on canonical Euclidean and real normed carriers,
alongside amended statements preserving all downstream results of the paper.

---

### 1. Proposition 2.2(b), Second Identity (`hkmp10.tex`, Section 2, lines 407–411)

- **Source statement**: For a set-valued mapping $F \colon \mathbb{R}^n \rightrightarrows \mathbb{R}^m$
  and $(\bar{x}, \bar{y}) \in \mathrm{gph}\,F$, Proposition 2.2(b) states both
  $$DF(\bar{x}, \bar{y})^{-1} = DF^{-1}(\bar{y}, \bar{x}) \quad \text{and} \quad
    \widetilde{D}F(\bar{x}, \bar{y})^{-1} = \widetilde{D}F^{-1}(\bar{y}, \bar{x}),$$
  where $\widetilde{D}F(\bar{x}, \bar{y})(z):= \mathrm{Lim\,sup}_{t \downarrow 0}
  \frac{F(\bar{x} + t z) - \bar{y}}{t}$ is the restrictive graphical derivative (Definition 2.1,
  equation (2.6)).
- **Note**: While the first identity holds unconditionally (`inv_graphicalDeriv_eq`), the
  restrictive graphical derivative $\widetilde{D}F(\bar{x}, \bar{y})(z)$ restricts perturbations in
  the domain strictly to the ray $\bar{x} + t z$ while permitting $y_k \in F(\bar{x} + t_k z)$ to
  approach $\bar{y} + t_k w$ with $o(t_k)$ target perturbation. Inverting the relation swaps the
  unperturbed ray and the perturbed component, so $\widetilde{D}F(\bar{x}, \bar{y})^{-1}$ and
  $\widetilde{D}F^{-1}(\bar{y}, \bar{x})$ need not coincide without Lipschitz control:
  1. For the smooth single-valued map $F(x) = \{x^2\}$ on $\mathbb{R}$ at $(0, 0)$, we have
     $0 \in \widetilde{D}F(0, 0)(1)$ (so $1 \in \widetilde{D}F(0, 0)^{-1}(0)$), whereas
     $F^{-1}(0 + t \cdot 0) = \{0\}$ gives $\widetilde{D}F^{-1}(0, 0)(0) = \{0\}$
     (`Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_sq_ne` in
     `Papers/arxiv_1009_0410/GraphicalDerivatives.lean`).
  2. Even for a continuous single-valued global homeomorphism on $\mathbb{R}^2$,
     $$F(x_0, x_1) = \bigl(x_0 + x_1^2,\; x_1 + \sqrt{\lvert x_0 + x_1^2 \rvert}\bigr)$$
     with continuous global inverse $F^{-1}(y_0, y_1) = \bigl(y_0 - (y_1 - \sqrt{\lvert y_0 \rvert})^2,\;
     y_1 - \sqrt{\lvert y_0 \rvert}\bigr)$ (`shearHomeomorphCounterexample`), evaluating at
     $w_0 = (0, 2)$ gives $(0, 1) \in \widetilde{D}F(0, 0)^{-1}(0, 2)$ whereas
     $\widetilde{D}F^{-1}(0, 0)(0, 2) = \{(0, 2)\}$
     (`Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_shearHomeomorphCounterexample_ne` in
     `Papers/arxiv_1009_0410/GraphicalDerivatives.lean`).
- **Resolution**: Whenever $F$ and $F^{-1}$ agree locally around $(\bar{x}, \bar{y})$ with locally
  Lipschitz single-valued mappings, Proposition 2.2(c) identifies $\widetilde{D}$ with $D$ on both
  sides and the inverse identity holds (`inv_restrGraphicalDeriv_eq_of_locallyLipschitz_inv` and
  `inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`). All subsequent arguments in `hkmp10.tex`
  (notably Proposition 3.2, line 658) invoke the inverse formula solely for the contingent graphical
  derivative $DF$, so no downstream result is affected.

---

### 2. Theorem 3.4, Remainder Sign in Condition (c) (`hkmp10.tex`, Section 3.3, line 808)

- **Source statement**: In Theorem 3.4, condition (c) states that there exists
  $\alpha \in (0, 1/\mu)$ satisfying $\mu \lVert H(x^0) \rVert \le r(1 - \alpha \mu)$ (equation
  (3.5)) and, for all $x, y \in \Omega := \{x \in \mathbb{R}^n \mid \lVert x - x^0 \rVert \le r\}$,
  $$\lVert H(x) - H(y) - v \rVert \le \alpha \lVert x - y \rVert \quad \text{whenever }
    v \in DH(x)(y - x) \qquad (\text{equation } (3.6)).$$
- **Note**: In equation (3.6), the term $-v$ has the opposite sign from $+v$. For
  $v \in DH(x)(y - x)$ (such as $v = H'(x)(y - x)$ in the smooth case), $v$ approximates
  $H(y) - H(x)$, so the linearization remainder is $H(x) - H(y) + v$; indeed, the proof of
  Theorem 3.4 on lines 840–842 substitutes $x = x^{k-1}$, $y = x^k$, and
  $v = -H(x^{k-1}) \in DH(x^{k-1})(x^k - x^{k-1})$ into $H(x^{k-1}) - H(x^k) + v = -H(x^k)$ to
  bound $\lVert H(x^k) \rVert \le \alpha \lVert x^k - x^{k-1} \rVert$. With the literal $-v$ sign:
  1. For the smooth identity map $H = \mathrm{id}$ on any nontrivial normed space with $\mu = 1$,
     any $r > 0$, and any $\alpha \in (0, 1)$, assumptions (a) and (b) hold, whereas for
     $\lVert y - x^0 \rVert = r$ and $v = y - x^0 \in D(\mathrm{id})(x^0)(y - x^0)$ one has
     $\lVert x^0 - y - (y - x^0) \rVert = 2r > \alpha r$
     (`Papers.arxiv_1009_0410.not_kantorovich_literal_minus_sign_on_id` in
     `Papers/arxiv_1009_0410/GeneralizedNewton.lean`).
  2. More generally, on any nontrivial finite-dimensional real normed space, no continuous mapping
     $H \colon E \to E$ can satisfy assumptions (a), (b), and the literal $-v$ inequality in
     equation (3.6) for any $r > 0$, $\mu > 0$, and $\alpha \in (0, 1/\mu)$
     (`Papers.arxiv_1009_0410.not_kantorovich_literal_minus_sign` in
     `Papers/arxiv_1009_0410/GeneralizedNewton.lean`).
- **Resolution**: Replacing $-v$ with $+v$ in equation (3.6),
  $$\lVert H(x) - H(y) + v \rVert \le \alpha \lVert x - y \rVert \quad \text{whenever }
    v \in DH(x)(y - x),$$
  matches both assumption `(H2)` (line 681) and the proof of Theorem 3.4 (lines 840–842), yielding
  the global Kantorovich convergence theorem and a posteriori error bound (3.7) in full
  (`Papers.arxiv_1009_0410.kantorovich_global_convergence`), jointly inhabited on the nonsmooth
  planar mapping $H(x_0, x_1) = (x_0 + \tfrac{1}{8}\lvert x_1 \rvert, x_1)$
  (`planarPiecewiseShearMap_kantorovich_hypotheses` and `planarPiecewiseShearMap_global_convergence`).

---

### Minor Proof-Step Typographical Note (No Theorem Statement Impact)

- **Example 4.11 (`hkmp10.tex`, line 1437)**: When multiplying the slope interval
  $[1 - 2^{-k} - 2^{-2k},\, 1 + 2^{-2k}]$ by $\bar{x} - x = -x < 0$ for
  $x \in (2^{-k}, 2^{-(k-1)}]$, line 1437 omits the leading minus sign on the right-hand bound,
  writing $v \le (1 - 2^{-k} - 2^{-2k}) x$ in place of $v \le -(1 - 2^{-k} - 2^{-2k}) x$. The
  subsequent lines 1441–1446 use the negative sign to cancel the leading $x$ term and obtain the
  quadratic estimate $\lvert H(x) - H(\bar{x}) + v \rvert = O(2^{-2k}) = O(\lvert x - \bar{x} \rvert^2)$,
  which is verified directly in `graphicalDeriv_dyadicOscPiecewiseFun_neg_self_bounds` and
  `abs_dyadicOscPiecewiseFun_newton_approx_le_sq` (`Papers/arxiv_1009_0410/DyadicPiecewiseExample.lean`).

## Source & Attribution

- **Title**: *Generalized Newton's Method based on Graphical Derivatives*
- **Author(s)**: T. Hoheisel, C. Kanzow, B. S. Mordukhovich, H. Phan
- **Copyright**: Copyright © 2010 T. Hoheisel, C. Kanzow, B. S. Mordukhovich, H. Phan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1009.0410 (`arXiv:1009.0410v1`, submitted 2010-09-02); arXiv math.OC (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Every theorem, lemma, proposition, corollary, and counterexample in
  `Papers/arxiv_1009_0410/` is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.
- **Namespace isolation**: All paper declarations reside in `namespace Papers.arxiv_1009_0410`
  and build on canonical variational-analysis and topology carriers (`VariationalAnalysis`,
  `Optimization`, `EuclideanSpace ℝ (Fin d)`, and Brouwer invariance of domain).
- **Source scope note**: The auxiliary figure file `Hfun.eepic` referenced by Figure 1 in
  `hkmp10.tex` is absent from the staged source archive directory; the complete
  mathematical construction and proofs of Example 4.11 (lines 1394–1460) are
  formalized directly in `DyadicPiecewiseExample.lean` and `SemismoothComparison.lean`.
- **Statement discrepancies**: Two source statement discrepancies (Proposition 2.2(b)'s second
  inverse identity for the restrictive graphical derivative and the sign of `v` in equation (3.6)
  of Theorem 3.4) together with compiling counterexamples and amended theorems are documented in
  `## Formalization Notes`.

## Module Structure

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`GraphicalDerivatives.lean`](Papers/arxiv_1009_0410/GraphicalDerivatives.lean) | Section 2: Tools of Variational Analysis (Def. 2.1, Prop. 2.2, scalarization, metric regularity, coderivative criterion) | `painleveOuterLimit`, `restrGraphicalDeriv`, `restrGraphicalDeriv_subset_graphicalDeriv`, `inv_graphicalDeriv_eq`, `inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`, `convexHull_innerLimitingCoderivative_singleton_eq`, `IsSetMetricallyRegularAround`, `isSetMetricallyRegularAround_iff_ker_coderivative_eq_zero` |
| [`ThibaultRegularity.lean`](Papers/arxiv_1009_0410/ThibaultRegularity.lean) | Section 4 (Part 1): Thibault derivative, Kummer's inverse function theorem (Prop. 4.1), directional boundedness (Def. 4.2, Ex. 4.3), graphical derivative vs. Clarke Jacobian (Prop. 4.6, Ex. 4.7) | `thibaultDeriv`, `kummer_inverse_function_iff`, `isMetricallyRegularAt_of_zero_notMem_thibaultDeriv`, `IsDirectionallyBoundedAround`, `sinRecipOscFun`, `graphicalDeriv_singleton_subset_clarkeJacobian_apply`, `convexHull_graphicalDeriv_abs_ssubset_bouligandJacobian` |
| [`GeneralizedNewton.lean`](Papers/arxiv_1009_0410/GeneralizedNewton.lean) | Section 3: Generalized Newton Algorithm (Alg. 3.1), solvability (Prop. 3.2), local superlinear convergence (Thm. 3.3), global Kantorovich convergence (Thm. 3.4) | `newtonDirSet`, `IsGeneralizedNewtonSeq`, `exists_closedBall_nonempty_newtonDirSet`, `SatisfiesH1`, `SatisfiesH2`, `local_superlinear_convergence`, `kantorovich_global_convergence`, `not_kantorovich_literal_minus_sign`, `planarPiecewiseShearMap_global_convergence` |
| [`SemismoothExamples.lean`](Papers/arxiv_1009_0410/SemismoothExamples.lean) | Section 4 (Part 2A): Semismoothness equivalences (`(4.12)`, `(4.13)`) and non-Lipschitz bijection (Ex. 4.10) | `HasSemismoothJacobianLimitAt`, `IsSemismoothAt`, `HasClarkeNewtonApproxAt`, `hasRightDirDerivAt_of_hasSemismoothJacobianLimitAt`, `isSemismoothAt_iff_hasClarkeNewtonApproxAt`, `nonLipBijectionMap`, `eventually_norm_nonLipBijectionMap_newton_approx_le` |
| [`DyadicPiecewiseExample.lean`](Papers/arxiv_1009_0410/DyadicPiecewiseExample.lean) | Section 4 (Ex. 4.11): Non-semismooth bi-Lipschitz dyadic piecewise-linear map | `dyadicOscPiecewiseFun`, `isMetricallyRegularAt_dyadicOscPiecewiseFun_zero`, `abs_dyadicOscPiecewiseFun_newton_approx_le_sq`, `graphicalDeriv_dyadicOscPiecewiseFun_dyadic`, `not_eventually_hasRightDirDerivAt_dyadicOscPiecewiseFun_zero` |
| [`SemismoothComparison.lean`](Papers/arxiv_1009_0410/SemismoothComparison.lean) | Section 4 (Part 2B): Sufficient conditions for `(H1)` and `(H2)` (Prop. 4.4, Cor. 4.5, Prop. 4.8, Prop. 4.9) and bridges for Ex. 4.10 & Ex. 4.11 | `satisfiesH1_of_isMetricallyRegularAt`, `satisfiesH1_of_zero_notMem_thibaultDeriv`, `satisfiesH2_of_isSemismoothAt`, `HasBouligandNewtonApproxAt`, `satisfiesH2_iff_hasClarkeNewtonApproxAt_of_locallyLipschitzAt`, `example_4_10_nonLipBijectionMap`, `example_4_11_dyadicOscPiecewiseFun` |
| [`BDifferentiableNewton.lean`](Papers/arxiv_1009_0410/BDifferentiableNewton.lean) | Section 5: $B$-differentiable Newton method (Thm. 5.1, Cor. 5.2) and subdifferential inclusions (Prop. 5.3) | `bDiffNewtonDirSet`, `IsBDiffNewtonSeq`, `isMetricallyRegularAt_iff_ker_scalarized_subdiff_eq_zero`, `bDiffNewton_local_superlinear_convergence_of_isMetricallyRegularAt`, `bDiffNewton_local_superlinear_convergence_of_zero_notMem_thibaultDeriv`, `bouligandJacobian_adjoint_subset_innerLimitingSubdiff_inner`, `innerLimitingSubdiff_inner_subset_clarkeJacobian_adjoint` |

## Verification

Verified on the frozen repository `HEAD` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1009_0410'
lake exe axioms --module 'Papers.arxiv_1009_0410'
```
