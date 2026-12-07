# On the necessity of the assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hichem Hajaiej's preprint `arXiv:1003.3166v1` (*"On the necessity of the assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities"*), compiled in Lean `v4.36.0` (`module` system) using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Proposition 3.2 — missing local integrability hypothesis for the radial kernel near `0` (`arXiv:1003.3166v1`, `main.tex` lines 325–358 and 396, Eqs. (3.2)–(3.5))**:
   - **Note**: In `arXiv:1003.3166v1`, Proposition 3.2 assumes only that the radial kernel $j : (0, +\infty) \to \mathbb{R}$ is nonincreasing, not identically zero, and satisfies $\lim_{r \to +\infty} r^{n-1} j(r) = 0$. Without local integrability of $x \mapsto j(|x|)$ near $0$, the auxiliary function
     $$H(x) := \int_{B_\varepsilon(0)} j(|x - y|)\,dy$$
     at `main.tex` line 396 need not be finite (for instance $H(x) = +\infty$ on $B_\varepsilon(0)$), and the Riesz inequality (Eq. (3.4)) can hold while $\Psi$ fails to be supermodular.
   - **Counterexample (formalized in `prop_3_2_counterexample_without_local_integrability` in `Papers/arxiv_1003_3166/Witnesses.lean`)**: For $n = 1$, $j(r) = r^{-1}$, and
     $$\Psi(u, v) = \frac{u v}{1 + u^2 v^2},$$
     the kernel $j$ is nonnegative, nonincreasing on $(0, +\infty)$, satisfies $j(1) = 1 \neq 0$, and obeys $\lim_{r \to +\infty} r^{n-1} j(r) = \lim_{r \to +\infty} r^{-1} = 0$, while $\Psi$ is smooth (hence Borel measurable), nonnegative on $[0, \infty)^2$, and vanishes on both axes ($\Psi(u, 0) = \Psi(0, v) = 0$). Yet for any nonnegative bounded measurable functions $f, g$ on $\mathbb{R}$ with compact support:
     - if $f = 0$ a.e. or $g = 0$ a.e., then $f^* = 0$ or $g^* = 0$, so both sides of the Riesz inequality equal $0$;
     - if neither $f$ nor $g$ vanishes a.e., then $f^*$ and $g^*$ are bounded below by positive constants on an open interval $(-\delta, \delta)$ around $0$, where $(x, y) \mapsto |x - y|^{-1}$ is non-integrable, so the right-hand side equals $+\infty$ in $[0, +\infty]$ Lebesgue integration and fails joint Bochner integrability (making the integrability-guarded Bochner inequality hold vacuously on non-null pairs and the $[0, +\infty]$-valued Riesz inequality hold unconditionally).
     Meanwhile,
     $$\Psi(2, 2) - \Psi(2, 1) - \Psi(1, 2) + \Psi(1, 1) = \frac{4}{17} - \frac{2}{5} - \frac{2}{5} + \frac{1}{2} = -\frac{11}{170} < 0,$$
     so $\Psi$ is not bivariate supermodular.
   - **Amended formalization (`prop_3_2` in `Papers/arxiv_1003_3166/RieszNecessity.lean`)**: Adding the standard local integrability assumption `hj_loc : IntegrableOn (fun x ↦ j ‖x‖) (Metric.ball 0 1) volume` (equivalently $x \mapsto j(|x|) \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$) ensures finite local convolution integrals $H(x)$ and makes the proof of Proposition 3.2 valid for every ambient dimension $n \ge 1$. Note that Remark 2 (`remark_2`) uses $j = \mathbf{1}_{B_R(0)}$, which automatically satisfies local integrability.

## Source & Attribution

- **Title**: *On the necessity of the assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities*
- **Author(s)**: Hichem Hajaiej
- **Copyright**: Copyright © 2010 Hichem Hajaiej (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1003.3166 (`arXiv:1003.3166v1`); arXiv math.FA (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every formalizable mathematical definition, characterization, proposition, and remark appearing in the compiled text of `main.tex` prior to `\end{document}` is formalized without `sorry` under `namespace Papers.arxiv_1003_3166`, using `EuclideanSpace ℝ (Fin n)` with Lebesgue volume and the real-valued Schwarz symmetric decreasing rearrangement `schwarzRearrReal` built atop `TauCeti.schwarzRearrangement`:
  - Equation (1.1), Equation (1.2) (`c2_isSupermodularOrthant_iff_mixedPartial_nonneg`), and Section 2 preliminaries (`VanishesAtInfinity`, `schwarzRearrReal`, equimeasurability, and step-function rearrangement identities).
  - Proposition 3.1 (`prop_3_1`), Remark 1 (`remark_1`, `remark_1_of_vanishesOnHyperplanes`, `remark_1_fin2`), Proposition 3.2 (`prop_3_2`, with the missing local-integrability assumption near `0` restored as an explicit hypothesis; see `## Formalization Notes`), Remark 2 (`remark_2`), and Proposition 3.3 (`prop_3_3`).
  - Complete joint non-vacuity witnesses (`exists_prop_3_1_witness`, `exists_remark_1_witness`, `exists_prop_3_2_witness`, `exists_remark_2_witness`, `exists_prop_3_3_witness`) verifying simultaneous satisfiability of all theorem hypotheses on `EuclideanSpace ℝ (Fin 1)`, together with the formal counterexample (`prop_3_2_counterexample_without_local_integrability`) establishing necessity of local integrability in Proposition 3.2.
- **Explicit routine hypotheses**:
  - Positive ambient dimension `0 < n` is explicitly assumed in `prop_3_1`, `remark_1`, `remark_1_of_vanishesOnHyperplanes`, `remark_1_fin2`, `prop_3_2`, `remark_2`, and `prop_3_3`.
  - Measurability of the integrand (`F` in `prop_3_1`, `Ψ` in `prop_3_2`/`remark_2`) is not needed by the finite-step test-function proofs and is omitted (strengthening those statements; `Proposition 3.3` in `main.tex:447-459` omits measurability of `Ψ` as well).
  - For Remark 1, `remark_1` assumes `F 0 = 0` directly (yielding strict supermodularity everywhere on the nonnegative orthant), while `remark_1_of_vanishesOnHyperplanes` assumes `VanishesOnHyperplanes F` (yielding strict supermodularity off the remaining coordinate hyperplanes, and specializing to full strict supermodularity in `m = 2` in `remark_1_fin2`).

## Section-to-Module Mapping

| Source location (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Eq. (1.1) (`main.tex:96-106`), Eq. (1.2) (`main.tex:111-115`), Sec. 2 (`main.tex:218-255`), Eq. (3.3) (`main.tex:336-339`), Eq. (3.5) (`main.tex:353-358`) | `Papers/arxiv_1003_3166/Supermodularity.lean` | `IsSupermodularOrthant`, `IsStrictlySupermodularOrthant`, `VanishesOnHyperplanes`, `IsSupermodularBivariate`, `VanishesOnAxes`, `c2_isSupermodularOrthant_iff_mixedPartial_nonneg`, `VanishesAtInfinity`, `schwarzRearrReal` |
| Sec. 3, Proposition 3.1 (`main.tex:259-271`) & Remark 1 (`main.tex:317-324`) | `Papers/arxiv_1003_3166/HardyLittlewood.lean` | `prop_3_1`, `remark_1`, `remark_1_of_vanishesOnHyperplanes`, `remark_1_fin2`, `exists_prop_3_1_witness`, `exists_remark_1_witness` |
| Sec. 3, Proposition 3.2 (`main.tex:325-358`), Remark 2 (`main.tex:443-446`), Proposition 3.3 (`main.tex:447-459`) | `Papers/arxiv_1003_3166/RieszNecessity.lean` | `prop_3_2`, `remark_2`, `prop_3_3` |
| 1D Unit-Interval Riesz Witness Helper | `Papers/arxiv_1003_3166/UnitIntervalRiesz1D.lean` | `lintegral_unitInterval_riesz_1d` |
| Sec. 3, Proposition 3.2 (`main.tex:325-358`), Remark 2 (`main.tex:443-446`), & Proposition 3.3 (`main.tex:447-459`) Witnesses & Counterexample | `Papers/arxiv_1003_3166/Witnesses.lean` | `exists_prop_3_2_witness`, `exists_remark_2_witness`, `exists_prop_3_3_witness`, `prop_3_2_counterexample_without_local_integrability` |
