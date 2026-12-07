# Information Embedding Meets Distributed Control (`arXiv:1003.0520v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the operational model, information-theoretic converse bounds, Linear-plus-Dirty-Paper-Coding (Linear+DPC) achievability proofs, zero-distortion capacity characterization, and analytical/numerical benchmarks from Pulkit Grover, Aaron B. Wagner, and Anant Sahai, *"Information Embedding meets Distributed Control"*.

## Formalization Notes

The notes below record four minor boundary and sign clarifications encountered while formalizing Pulkit Grover, Aaron B. Wagner, and Anant Sahai, *"Information Embedding meets Distributed Control"* (`InfoEmbeddingITTransFeb25.tex`, `arXiv:1003.0520v1`). Every item below is accompanied by a compiling formal witness in `Papers/arxiv_1003_0520/Benchmarks.lean`.

### 1. Sign of $\gamma^*$ on the Full Admissible Correlation Interval (Section 3.2, Proof of Corollary 2, lines 404–407)

- **Source statement**: In the converse proof of Corollary 2 (`InfoEmbeddingITTransFeb25.tex`, line 404), the authors substitute
  $$\gamma^* = \frac{\sigma^2 + \sigma_{SU}}{\sigma^2 + P + 2\sigma_{SU}}$$
  into Theorem 1 (Eq. (2), line 139), which takes a supremum over $\gamma > 0$.
- **Note**: On the full admissible correlation interval $\sigma_{SU} \in [\max\{-\sigma\sqrt{P}, (2^{2R} - 1 - P - \sigma^2)/2\}, \sigma\sqrt{P}]$, $\gamma^*$ is not unconditionally positive. For example, at $(\sigma, P, R, \sigma_{SU}) = (1, 9, 0, -2)$, the correlation $-2$ lies in $[-3, 3]$, the denominator is $\sigma^2 + P + 2\sigma_{SU} = 6 > 0$, and $\gamma^* = -1/6 < 0$.
- **Formal witness**: `Papers.arxiv_1003_0520.erratum_gamma_star_nonpositive_witness` in `Papers/arxiv_1003_0520/Benchmarks.lean`.
- **Resolution in formalization**: In `Papers.arxiv_1003_0520.zeroDistortionCapacity_converse_bound` (`Papers/arxiv_1003_0520/Analysis.lean`), we prove by contradiction from $R > C(P)$ that every $\sigma_{SU}$ in the admissible correlation interval actually satisfies $\sigma^2 + \sigma_{SU} > 0$ and $\sigma^2 + P + 2\sigma_{SU} > 0$, ensuring $\gamma^* > 0$ in the exact regime where the substitution is used.

### 2. Vanishing Denominator of $\gamma^*$ at the Left Endpoint When $P = \sigma^2$ and $R = 0$ (Section 3.2, Proof of Corollary 2, lines 404–414)

- **Source statement**: In the converse proof of Corollary 2 (`InfoEmbeddingITTransFeb25.tex`, lines 404–414), the rational expressions for $\gamma^*$ and $(1 - \gamma^*)^2\sigma^2 + \gamma^{*2}P - 2\gamma^*(1 - \gamma^*)\sigma_{SU}$ divide by $(\sigma^2 + P + 2\sigma_{SU})^2$ across the correlation interval.
- **Note**: When $\sigma = 1$, $P = 1$, and $R = 0$, the left endpoint $\sigma_{SU} = -\sigma\sqrt{P} = -1$ belongs to the closed interval $[-1, 1]$, and at this point $\sigma^2 + P + 2\sigma_{SU} = 1 + 1 - 2 = 0$.
- **Formal witness**: `Papers.arxiv_1003_0520.erratum_gamma_star_zero_denom_witness` in `Papers/arxiv_1003_0520/Benchmarks.lean`.
- **Resolution in formalization**: In `Papers.arxiv_1003_0520.zeroDistortionCapacity_converse_bound` (`Papers/arxiv_1003_0520/Analysis.lean`), the case $P = \sigma^2$ first establishes $C(\sigma^2) \ge 0$, so $R > C(\sigma^2)$ implies $R > 0$ and lifts the lower correlation bound strictly above $-\sigma^2$, guaranteeing $\sigma^2 + P + 2\sigma_{SU} > 0$ on the entire interval.

### 3. Indeterminate $0/0$ Endpoint in the Zero-Distortion Capacity Supremum (Section 3.2, Corollary 2, Eq. (29), lines 375 & 388–391)

- **Source statement**: Corollary 2 (`InfoEmbeddingITTransFeb25.tex`, Eq. (29), line 375) writes the zero-distortion capacity as a supremum over the closed interval $\sigma_{SU} \in [-\sigma\sqrt{P}, 0]$:
  $$C(P) = \sup_{\sigma_{SU} \in [-\sigma\sqrt{P}, 0]} \frac{1}{2}\log_2\left(\frac{(P\sigma^2 - \sigma_{SU}^2)(1 + \sigma^2 + P + 2\sigma_{SU})}{\sigma^2(\sigma^2 + P + 2\sigma_{SU})}\right),$$
  obtained from $P_{\mathrm{lin}} \in [0, P]$ via $\sigma_{SU} = -\sigma\sqrt{P_{\mathrm{lin}}}$.
- **Note**: At the left endpoint $\sigma_{SU} = -\sigma\sqrt{P}$ (corresponding to $P_{\mathrm{lin}} = P$ and $P_{\mathrm{dpc}} = 0$), the factor $P\sigma^2 - \sigma_{SU}^2$ vanishes; whenever $P = \sigma^2$ (for instance $\sigma = 1, P = 1$, or at $P = 0$), the denominator factor $\sigma^2 + P + 2\sigma_{SU}$ vanishes simultaneously, yielding an indeterminate $0/0$ inside the logarithm.
- **Formal witness**: `Papers.arxiv_1003_0520.erratum_upRate_endpoint_indeterminate_witness` in `Papers/arxiv_1003_0520/Benchmarks.lean`.
- **Resolution in formalization**: `Papers.arxiv_1003_0520.zeroDistortionCapacity` (`Papers/arxiv_1003_0520/Defs.lean`) takes the supremum over the half-open interval $(-\sigma\sqrt{P}, 0]$ (corresponding to strictly positive dirty-paper-coding power $P_{\mathrm{dpc}} > 0$), where the integrand is strictly positive for every $P > 0$ and evaluates to $0$ (the empty-set supremum in $\mathbb{R}$) when $P = 0$.

### 4. Negative Value of $C(P)$ in the High-Variance Small-Power Regime (Section 3.2, Corollary 2, line 372 & Section 4, lines 446–449)

- **Source statement**: Corollary 2 (`InfoEmbeddingITTransFeb25.tex`, line 372) states that for a given power $P$, a combination of linear and DPC-based strategies achieves the maximum rate $C(P)$ in the perfect-recovery limit $MMSE(P, R) = 0$.
- **Note**: In the small-power regime discussed in Section 4 (lines 446–449), the expression in Eq. (29) for $C(P)$ can be strictly negative. For example, at $(\sigma, P) = (10, 1/100)$, $C(1/100) \le -1/2 < 0$. Because operational communication rates satisfy $R \ge 0$ (with at least $M_m \ge 1$ message), no nonnegative rate achieves $MMSE(P, R) = 0$ there: $MMSE(1/100, R) \ge MMSE(1/100, 0) > 0$ for every $R \ge 0$.
- **Formal witness**: `Papers.arxiv_1003_0520.erratum_small_power_no_nonneg_zero_distortion_rate` in `Papers/arxiv_1003_0520/Benchmarks.lean` (alongside `Papers.arxiv_1003_0520.zeroDistortionCapacity_neg_ten_one_hundredth` in `Analysis.lean`).
- **Resolution in formalization**: `Papers.arxiv_1003_0520.corollary_2_achievability` (`Papers/arxiv_1003_0520/Achievability.lean`) assumes $0 < C(P)$ when asserting zero-distortion achievability for all $0 \le R \le C(P)$, while `corollary_2_achievability_of_lt` requires $0 \le R < C(P)$ (which automatically forces $0 < C(P)$).

## Source & Attribution

- **Title**: *Information embedding meets distributed control*
- **Author(s)**: Pulkit Grover, Aaron B. Wagner, Anant Sahai
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1003.0520 (`arXiv:1003.0520v1`); DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206; arXiv cs.IT (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All mathematical definitions, converse bounds, achievability theorems, and analytical/numerical benchmarks from Sections 2, 3, and 4 of `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`) are formalized:
  - **Section 2 (Problem Statement, Eq. (1))**: Blocklength-$m$ information-embedding channel on `EuclideanSpace ℝ (Fin m)`, per-message power constraint $\mathbb{E}[\|\mathbf{U}^m\|^2] \le mP$, decoding error probability $\epsilon_m(\mathcal{E}_m, \mathcal{D}_m)$, asymptotic minimum distortion $MMSE(P, R)$, and Witsenhausen weighted cost $J$.
  - **Section 3.1 (Lower bounds on $MMSE(P, R)$: Theorem 1, Eq. (2); Corollary 1, Eq. (3))**: **Theorem 1** (converse lower bound on $MMSE(P, R)$ for $P \ge 2^{2R} - 1$ and strong converse impossibility of reliable communication for $P < 2^{2R} - 1$) and **Corollary 1** (finite-blocklength and asymptotic lower bounds for the vector Witsenhausen counterexample at $R = 0$, together with dominance over the earlier Grover–Sahai bound, Eq. (25)).
  - **Section 3.2 (The upper bound and the tightness at $MMSE = 0$: Eq. (28); Corollary 2, Eq. (29))**: Full random-coding achievability proof for the Linear+DPC strategy, Costa capacity achievability up to $\frac{1}{2}\log_2(1 + P)$, and **Corollary 2** (exact characterization of the zero-distortion capacity $C(P)$ matching the converse upper bound).
  - **Section 4**: Analytical and numerical benchmarks (golden-ratio variance $\sigma^2 = (\sqrt{5}-1)/2$ strict separation, small-power regime $P \to 0^+$ and $(\sigma, P) = (10, 1/100)$, and rate $R = 1/2$ power threshold $P = 1$). Global 2D parameter-grid plots generated by external MATLAB scripts (`Figs. 2–7`) are represented via their underlying analytical bounds and closed-form regime theorems.
- **Boundary & Proof Notes**: See `## Formalization Notes` for four minor boundary/sign clarifications in the proof of Corollary 2 and the domain of $C(P)$, each accompanied by a compiling Lean witness in `Papers/arxiv_1003_0520/Benchmarks.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-1003.0520.lean` | Top-level umbrella importing and re-exporting all paper modules. |
| `Papers/arxiv_1003_0520/Defs.lean` | Operational block-coding definitions (`Encoder`, `Decoder`, `experimentMeasure`, `IsReliableSequence`, `mmseENNReal`, `mmse`) and analytical bound functions (`theorem1LowerBound`, `witsenhausenLowerBound`, `groverSahaiLowerBound`, `dpcRate`, `dpcDistortion`, `zeroDistortionCapacity`). |
| `Papers/arxiv_1003_0520/Analysis.lean` | Optimization-domain nonemptiness/boundedness, zero-rate specialization, dominance over the Grover–Sahai bound, strict separation at $\sigma^2 = (\sqrt{5}-1)/2$, converse bound $R \le C(P)$ at $MMSE = 0$, and $P \to 0^+$ asymptotics. |
| `Papers/arxiv_1003_0520/ConverseInfo.lean` | Block-to-single-letter data-processing and Fano inequalities, empirical correlation bounds, and AWGN mutual-information upper bounds. |
| `Papers/arxiv_1003_0520/Converse.lean` | **Theorem 1** (`theorem_1_lower_bound`, `theorem_1_converse_impossibility`) and **Corollary 1** (`corollary_1_finite_blocklength`, `corollary_1_witsenhausen_cost`, `corollary_1_witsenhausen`). |
| `Papers/arxiv_1003_0520/GaussianTypicality.lean` | Finite-blocklength chi-squared/sub-gamma and sub-Gaussian vector tail bounds, truncated second moments, shifted Gaussian Radon–Nikodym ratios, and orthogonal test-channel Gaussian laws. |
| `Papers/arxiv_1003_0520/Diagonalization.lean` | Constructive measurable index selection (`pickNat`), subcode extraction, and diagonal sequence extraction across blocklengths. |
| `Papers/arxiv_1003_0520/CodebookTypicality.lean` | Linear+DPC random codebook ensemble, encoder/decoder typicality sets, power-slack continuity, and finite-blocklength likelihood-ratio bounds. |
| `Papers/arxiv_1003_0520/CodebookSelection.lean` | Pairwise and triple codebook independence (`indepFun_triple_codebook`) and joint random-coding typicality tail bound (`good_event_compl_prob`). |
| `Papers/arxiv_1003_0520/CodebookExistence.lean` | Product-measure Fubini bound (`setIntegral_prod_snd_bound`) and first-moment deterministic codebook selection (`exists_good_dpc_codebook`). |
| `Papers/arxiv_1003_0520/Achievability.lean` | Linear+DPC operational achievability (`dpc_achievability`), Costa capacity achievability (`costa_capacity_achievability`), and **Corollary 2** (`corollary_2_achievability`). |
| `Papers/arxiv_1003_0520/Benchmarks.lean` | Linear host-scaling operational witnesses, Section 4 analytical benchmarks, and compiling Lean counterexample witnesses for `## Formalization Notes`. |

## Key Formalized Results

- **Theorem 1 (`Papers.arxiv_1003_0520.theorem_1_lower_bound`, `Papers.arxiv_1003_0520.theorem_1_converse_impossibility`)**: For $\sigma > 0$ and $P \ge 2^{2R} - 1$, `ENNReal.ofReal (theorem1LowerBound σ P R) ≤ mmseENNReal σ P R` (and `theorem1LowerBound σ P R ≤ mmse σ P R` when finite); for $0 \le P < 2^{2R} - 1$, no reliable encoder–decoder sequence exists and `mmseENNReal σ P R = ⊤`.
- **Corollary 1 (`Papers.arxiv_1003_0520.corollary_1_finite_blocklength`, `Papers.arxiv_1003_0520.corollary_1_witsenhausen_cost`, `Papers.arxiv_1003_0520.corollary_1_witsenhausen`)**: At zero rate ($R = 0$), `witsenhausenLowerBound σ P` lower-bounds per-letter MSE at every finite blocklength $m \ge 1$ as well as asymptotic $MMSE(P, 0)$, and `k^2 * P + witsenhausenLowerBound σ P` lower-bounds the expected Witsenhausen weighted cost.
- **Corollary 2 (`Papers.arxiv_1003_0520.corollary_2_achievability`, `Papers.arxiv_1003_0520.zeroDistortionCapacity_converse_bound`)**: For $\sigma > 0$, $P \ge 0$, and $0 < C(P)$, every rate $0 \le R \le C(P)$ is reliably achievable with vanishing asymptotic distortion (`mmse σ P R = 0`), while no rate $R > C(P)$ with $2^{2R} - 1 \le P$ can satisfy `theorem1LowerBound σ P R ≤ 0`.
