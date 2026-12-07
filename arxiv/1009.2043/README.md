# Sampling and Recovery of Multidimensional Bandlimited Functions via Frames (`arXiv:1009.2043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Benjamin Aaron Bailey**, *Sampling and Recovery of Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043v1` (2010), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations.

## Formalization Notes

Paper: **Benjamin Aaron Bailey**, *Sampling and Recovery of Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043v1` (https://arxiv.org/abs/1009.2043).

All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-1009.2043/`.

1. **Unconditional Schauder bases vs. Riesz bases (`main.tex:218`, `arXiv:1009.2043v1`)**:
   - *Source claim*: States that the notions of Riesz bases, exact frames, and unconditional Schauder bases coincide.
   - *Counterexamples*: Rescaling the canonical orthonormal basis of $\ell^2(\mathbb{N}, \mathbb{C})$ to $((n+1)^{-1} e_n)_{n \in \mathbb{N}}$ or $((n+1) e_n)_{n \in \mathbb{N}}$ produces an unconditional Schauder basis that fails the lower or upper Riesz bound and is neither a Riesz basis nor an exact frame (`Papers.arxiv_1009_2043.unboundedUnconditionalBasis_not_isRieszBasis`, `Papers.arxiv_1009_2043.unboundedUnconditionalBasis_not_isExactFrame`, `Papers.arxiv_1009_2043.upperUnboundedUnconditionalBasis_not_isRieszBasis`, `Papers.arxiv_1009_2043.upperUnboundedUnconditionalBasis_not_isExactFrame`).
   - *Repaired statement*: Exact frames and Riesz bases coincide unconditionally (`Papers.arxiv_1009_2043.isExactFrame_iff_exists_isRieszBasis`), while an unconditional Schauder basis is a Riesz basis if and only if it is seminormalized ($0 < \inf_n \|f_n\| \le \sup_n \|f_n\| < \infty$; Lorch's theorem, `Papers.arxiv_1009_2043.exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis`).

2. **Dimension guard $0 < d$ in radial domain characterization (`main.tex:392–396`, Proposition 3.2, `arXiv:1009.2043v1`)**:
   - *Source claim*: For compact $0 \in E \subset \mathbb{R}^d$, $E \subset \mathrm{int}(\lambda E)$ for all $\lambda > 1$ if and only if $E = \{t y \phi(y) \mid y \in S^{d-1}, t \in [0, 1]\}$ for a continuous $\phi : S^{d-1} \to (0, \infty)$.
   - *Counterexample*: When $d = 0$, $S^{-1} = \emptyset$, so $\{t y \phi(y) \mid y \in S^{-1}, t \in [0, 1]\} = \emptyset \neq \{0\}$, whereas $\{0\} \subset \mathrm{int}(\lambda \{0\})$ holds trivially (`Papers.arxiv_1009_2043.not_compact_subset_interior_smul_iff_finZero`).
   - *Repaired statement*: For $0 < d$, both directions hold (`Papers.arxiv_1009_2043.compact_subset_interior_smul_iff_exists_radial_profile`).

3. **Free variable $t$ under $\sup_{t \in \mathbb{R}^d}$ in perturbed oversampling bound (`main.tex:488–491`, equation (15), `arXiv:1009.2043v1`)**:
   - *Source claim*: Equation (15) (`main.tex:490`) writes $\sup_{t \in \mathbb{R}^d} |f(t) - \tilde{f}(t)| \le \varepsilon \sum_{k \in \mathbb{N}} |g(t - t_k / \lambda)|$, taking $\sup_{t \in \mathbb{R}^d}$ on the left-hand side while leaving $t$ free on the right-hand side (and omitting the $\lambda^{-d}$ prefactor from equation (4); note that in Theorem 3.1's oversampling regime $\lambda \ge \lambda_0 > 1$, omitting $\lambda^{-d} < 1$ is a valid looser pointwise bound, and equation (14) at `main.tex:482` writes $1/\lambda$ inside the $d = 1$ example of `main.tex:463–484` where $\lambda^{-1} = \lambda^{-d}$ is exact).
   - *Counterexample*: Because $t$ is left free on the right-hand side of equation (15), the printed inequality fails in-regime at $\lambda = 2 > 1$ (`Papers.arxiv_1009_2043.oversampling_printed_formula_sup_counterexample`).
   - *Repaired statements*: Sharp pointwise and uniform bounds carrying the $\lambda^{-d}$ prefactor are proved in `Papers.arxiv_1009_2043.multidim_oversampling_perturbation_bound` and `Papers.arxiv_1009_2043.multidim_oversampling_perturbation_iSup_bound`.

4. **Prefactor $(2\pi)^{-d}$ vs. $\mathcal{F}^{-1}(g)|_{[-\pi,\pi]^d} = 1$ in truncated Riesz-basis oversampling (`main.tex:525–528`, Theorem 5.1, equation (16), `arXiv:1009.2043v1`)**:
   - *Source claim*: Rescales $f_k(\xi) = (2\pi)^{-d/2} e^{i \langle \xi, t_k \rangle}$ relative to Theorem 3.1 (which multiplies the dual-frame Gram entries $B_{kn}$ by $(2\pi)^d$), while keeping both $\mathcal{F}^{-1}(g) = 1$ on $[-\pi, \pi]^d$ (under Section 2's unnumbered inverse Fourier convention, `main.tex:148–150`, $\mathcal{F}^{-1}(g)(\xi) = (2\pi)^{-d} \int g(t) e^{i\langle t, \xi\rangle}\,dt$) and the unadjusted prefactor $\lambda^{-d}$.
   - *Counterexample*: The literal combination of $\mathcal{F}^{-1}(g) = 1$ on $[-\pi, \pi]$ and prefactor $\lambda^{-1}$ converges to $(2\pi) f$ rather than $f$ (`Papers.arxiv_1009_2043.not_tendsto_rieszBasis_truncated_oversampling_literal_prefactor`).
   - *Repaired statements*: Convergence to $f$ in $L^2$ and uniformly on $\mathbb{R}^d$ holds either with prefactor $(2\pi\lambda)^{-d}$ under $\mathcal{F}^{-1}(g) = 1$ (`Papers.arxiv_1009_2043.rieszBasis_truncated_oversampling`) or with prefactor $\lambda^{-d}$ under $(2\pi)^d \mathcal{F}^{-1}(g) = 1$ (`Papers.arxiv_1009_2043.rieszBasis_truncated_oversampling_normalized`). Also, Theorem 5.2 (equation (17), `main.tex:547`) omits the $\pi$ scaling inside $\mathrm{SINC}(\pi(t - t_k))$; restored in `Papers.arxiv_1009_2043.rieszBasis_truncated_nonoversampling`.

5. **Exponential prefactor $(2\pi)^{-d}$ vs. $(2\pi)^{-d/2}$ in Sun–Zhou's theorem (`main.tex:736`, Theorem 6.2, `arXiv:1009.2043v1`)**:
   - *Source claim*: States that $((2\pi)^{-d} e^{i\langle a_n, \cdot \rangle})_{n \in \mathbb{Z}^d}$ is a Riesz basis for $L^2([-\pi, \pi]^d)$ with frame bounds $(1 - D_d(L))^2$ and $(1 + D_d(L))^2$.
   - *Counterexample*: Because $\mathrm{vol}([-\pi, \pi]^d) = (2\pi)^d$, each function $(2\pi)^{-d} e^{i\langle n, \cdot \rangle}$ has squared $L^2$-norm $(2\pi)^{-d}$, violating the unscaled lower bound $(1 - D_1(1/10))^2$ at $a_n = n$ (`Papers.arxiv_1009_2043.not_isRieszBasis_sunZhou_literal_bounds_finOne`).
   - *Repaired statements*: The unit-norm system $((2\pi)^{-d/2} e^{i\langle a_n, \cdot \rangle})_{n \in \mathbb{Z}^d}$ satisfies the stated bounds $(1 - D_d(L))^2$ and $(1 + D_d(L))^2$ (`Papers.arxiv_1009_2043.sunZhou_rieszBasis`), while the $(2\pi)^{-d}$-scaled system is a Riesz basis with bounds $(2\pi)^{-d} (1 \mp D_d(L))^2$ (`Papers.arxiv_1009_2043.sunZhou_rieszBasis_literal_prefactor`).

6. **Dimension guard $d \ge 2$ for the root $D_d(x_d) = 1$ (`main.tex:740–743`, Theorem 6.3, `arXiv:1009.2043v1`)**:
   - *Source claim*: Theorem 6.3 states "Let $x_d$ be the unique number satisfying $0 < x_d < 1/4$ and $D_d(x_d) = 1$" without repeating the restriction $d > 1$ noted in the preceding paragraph (`main.tex:739`).
   - *Disproof at $d = 1$*: For $d = 1$, $D_1(L) = 1 - \cos(\pi L) + \sin(\pi L) < 1$ for every $L \in (0, 1/4)$ (`Papers.arxiv_1009_2043.sunZhou_bound_lt_one_finOne`), so no root exists in $(0, 1/4)$.
   - *Repaired statements*: For every $d \ge 2$, a unique $x_d \in (0, 1/4)$ with $D_d(x_d) = 1$ exists (`Papers.arxiv_1009_2043.existsUnique_sunZhouRoot`), and $\lim_{d \to \infty} \frac{x_d - \frac{\ln 2}{\pi d}}{\frac{(\ln 2)^2}{12 \pi d^2}} = 1$ (`Papers.arxiv_1009_2043.tendsto_sunZhouRoot_asymptotic`).

## Source & Attribution

- **Title**: *Sampling and Recovery of Multidimensional Bandlimited Functions via Frames*
- **Author(s)**: Benjamin Aaron Bailey
- **Copyright**: Copyright © 2010 Benjamin Aaron Bailey (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1009.2043 (`arXiv:1009.2043v1`); arXiv math.NA (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every definition, proposition, lemma, theorem, corollary, and inline mathematical example in `arXiv:1009.2043v1` (`main.tex`, Sections 1–7) is formalized in `namespace Papers.arxiv_1009_2043` and exported via `Papers/arxiv-1009.2043.lean` under standard Lean axioms, including full proofs of the cited external theorems of Beurling (Theorem 3.4), Pak and Shin (Theorem 5.6), Sun and Zhou (Theorem 6.2), Theorem 6.3, and Levinson (Section 7). Where the source text contains minor normalization, domain-dimension, or typographical discrepancies, both public counterexamples on genuine carriers and sharp repaired statements are proved and documented in `README.md` (`## Formalization Notes`).

## Module Map & Source Correspondence

| Module | Source Section (`arXiv:1009.2043v1`) | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv-1009.2043/PreliminariesAux.lean` | Section 2 (lines 141–169) | Unnumbered Bailey Fourier/inverse-Fourier conventions (`main.tex:144–150`; `baileyFourier`, `baileyFourierInv`, `baileyFourierEquiv`), `baileySINC`, Paley–Wiener spaces `PaleyWienerSpace E`, restricted Fourier isomorphisms `baileyFourierRestrictEquiv` and `baileyFourierRestrictIso`, and `expRestrictLp`. |
| `Papers/arxiv-1009.2043/Preliminaries.lean` | Section 2 (lines 170–231) | Reproducing kernel `sincShiftPW` (equation (1); `scalarKer_piCube`, `sinc_repker_multi`, `sinc_repker`), WKS sampling (`wks_sampling_hasSum_lp`, `wks_sampling_tendstoUniformly`, `wks_sampling_oneDim`), frame/biorthogonal theory (equation (2)), `IsExactFrame`, Lorch's equivalence (`exists_isRieszBasis_iff_bounded_unconditionalSchauderBasis`) with Schauder counterexamples, and `IsUniformlySeparated`. |
| `Papers/arxiv-1009.2043/Section3a.lean` | Section 3 (lines 232–396) | Star-convexity and Proposition 3.2 radial profile characterization (`compact_subset_interior_smul_iff_exists_radial_profile`, `not_compact_subset_interior_smul_iff_finZero`), smooth Urysohn/Schwartz bump construction (`exists_schwartz_baileyFourierInv_bump`), and frame dilation scaling. |
| `Papers/arxiv-1009.2043/Section3b.lean` | Section 3 (lines 244–451) | Dual-frame Gram operator `frameDualGramCLM`, **Theorem 3.1** (equations (4) and (11); `multidimensional_oversampling_theorem`), **Theorem 3.3** (equation (12); `nonoversampling_piCube_theorem`), and **Theorem 3.4** (Beurling's multidimensional exponential frame theorem, `beurling_multidimensional_frame_theorem`, `beurling_multidimensional_frame_theorem_radii`). |
| `Papers/arxiv-1009.2043/Section4.lean` | Section 4 (lines 452–519) | Daubechies–DeVore $\ell^\infty$ and $W^{1,1}$ perturbation bounds (`dd_perturbation_c1_bound`), explicit 1D single-node perturbation biorthogonals `biorthPW` and non-$\ell^1$ Gram matrix rows (equation (14); `biorthMatrix_unbounded_on_linfty`), and perturbed oversampling stability (equation (15); `multidim_oversampling_perturbation_bound`). |
| `Papers/arxiv-1009.2043/Section5a.lean` | Section 5 (lines 554–668, 691–697) | **Lemma 5.3** (equation (18); `norm_sum_smul_sub_exp_le`), **Corollary 5.4** (equation (20); `perturbationDiffOp`), **Corollary 5.5** (`tendsto_truncPerturbationDiffOp_and_isCompactOperator`), and finite-section frame-inverse convergence (`rieszBasis_frameInvOp_properties`). |
| `Papers/arxiv-1009.2043/Section5b.lean` | Section 5 (lines 524–553, 669–697) | **Theorem 5.1** (equation (16); `rieszBasis_truncated_oversampling`, `rieszBasis_truncated_oversampling_normalized`) and **Theorem 5.2** (equation (17); `rieszBasis_truncated_nonoversampling`). |
| `Papers/arxiv-1009.2043/PakShin.lean` | Section 5 (lines 699–711) | **Theorem 5.6** (Pak–Shin, `pakShin_rieszBasis`, `pakShin_rieszBasis_of_eventually_le`), abstract single-node Riesz-basis replacement (`isRieszBasis_update_hilbertBasis_iff`), and multivariate sinc replacement (`isRieszBasis_singleNode_multidim_iff`). |
| `Papers/arxiv-1009.2043/Section6a.lean` | Section 6 (lines 712–735) | Paley–Wiener perturbation criterion (`exists_cle_and_isRieszBasis_of_norm_sub_le`), **Corollary 6.1** (equation (22); `kadeclike_rieszBasis`), `sunZhouBound`, and Kadec's 1D orthogonal expansion (`hasSum_kadec_cos`, `hasSum_kadec_sin`). |
| `Papers/arxiv-1009.2043/Section6b.lean` | Section 6 (lines 725–739) | **Theorem 6.2** (Sun–Zhou, `sunZhou_rieszBasis`, `sunZhou_rieszBasis_literal_prefactor`) and 1D Kadec $1/4$ theorem (`kadec_quarter_preframe`, `kadec_quarter_rieszBasis`). |
| `Papers/arxiv-1009.2043/Section6c.lean` | Section 6 (lines 739–746) | **Theorem 6.3** (`existsUnique_sunZhouRoot`, `sunZhouRoot`, `sunZhouBound_lt_one_iff_lt_sunZhouRoot`, `tendsto_sunZhouRoot_asymptotic`). |
| `Papers/arxiv-1009.2043/Section7.lean` | Section 7 (lines 747–852) | **Definitions 7.1 & 7.3** (`IsKadecSequence`, `truncNodeSeq`, `truncExp1DLp`, `expSpanProj1D`), **Proposition 7.4** (equation (25); `truncPreframe_rieszBasis_and_invNorm`), **Lemma 7.5** (`tendsto_truncBiorthSincPW`), **Theorem 7.2** (equations (23)–(24); `biorthogonal_sinc_canonicalProd`), and Levinson's theorem (`levinson_kadec_biorthogonal_sinc`). |

## Supporting Reusable Libraries (`PaperLib/`)

* `PaperLib/Analysis/Fourier/BeurlingFrame/{Basic,Witnesses,Sampling}.lean`: Beurling's 1966 multidimensional exponential frame theorem via Plancherel–Pólya inequality, Bohr compactification, and Szegő–Vaaler trigonometric approximation.
* `PaperLib/Analysis/SpecialFunctions/ComplexSincProduct.lean`: Canonical nonharmonic infinite sinc-type products, locally uniform convergence, simple zeros, and Lagrange `dslope` finite sinc expansions.
* `PaperLib/Analysis/Spectral/FiniteSection.lean`: Finite-section projection convergence for strictly positive / compactly perturbed Hilbert-space operators (`(I - T^*) (I - T)`).
