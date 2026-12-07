# Hyers–Ulam Stability of Second-Order Linear Dynamic Equations on Time Scales (`arXiv:1008.3726v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Douglas R. Anderson's paper *"Hyers–Ulam stability of second-order linear dynamic equations on time scales"* (`arXiv:1008.3726v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Derived-Set Forward-Jump Condition for Inhomogeneous Forcing (Section 1, Theorems 1.3 and 1.5)

- **Source location**: `arXiv:1008.3726v1`, Section 1, Theorem 1.3 (*Inhomogeneous with Constant Coefficients*, Eq. (1.2), lines 136–142 of `main.tex`) and Theorem 1.5 (*Inhomogeneous with Variable Coefficients*, Eq. (1.4), lines 187–199 of `main.tex`).
- **Note**: Both theorems state that for every $f \in \mathrm{C}_{\mathrm{rd}}[a, b]_{\mathbb{T}}$ (together with the respective characteristic-root or Riccati hypotheses), the inhomogeneous second-order dynamic equation $x^{\Delta\Delta} + p x^\Delta + q x = f$ on $[a, b]_{\mathbb{T}}$ admits a solution $u \in \mathrm{C}_{\mathrm{rd}}^{\Delta^2}[a, b]_{\mathbb{T}}$ close to any approximate solution $y \in \mathrm{C}_{\mathrm{rd}}^{\Delta^2}[a, b]_{\mathbb{T}}$. When $[a, b]_{\mathbb{T}}$ contains a left-dense point $t \in [a, b]_{\mathbb{T}}^{\kappa^2}$ whose forward jump $\sigma_{[a, b]_{\mathbb{T}}}(t)$ is a left-scattered maximum of $[a, b]_{\mathbb{T}}$ (so $\sigma_{[a, b]_{\mathbb{T}}}(t) \notin [a, b]_{\mathbb{T}}^\kappa$), a function $f \in \mathrm{C}_{\mathrm{rd}}[a, b]_{\mathbb{T}}$ can jump at $t$ without remaining right-dense continuous on $[a, b]_{\mathbb{T}}^\kappa$; consequently $u^{\Delta\Delta} + p u^\Delta + q u$ is continuous from the left at $t$ in $[a, b]_{\mathbb{T}}^{\kappa^2}$ for every $u \in \mathrm{C}_{\mathrm{rd}}^{\Delta^2}[a, b]_{\mathbb{T}}$, whereas $f$ need not be.
- **Counterexample (`Papers/arxiv_1008_3726/Errata.lean`)**: On the compact time scale
  $$S = [0, 2]_S = \{0\} \cup \left\{1 - \frac{1}{n + 2} : n \in \mathbb{N}\right\} \cup \{1, 2\},$$
  the maximum $2$ is left-scattered ($\rho_S(2) = 1 < 2$), so $S^\kappa = S \setminus \{2\}$, while $1 = \max(S^\kappa)$ is left-dense in $S$, so $1 \in S^{\kappa^2} = S^\kappa$ whereas $\sigma_S(1) = 2 \notin S^\kappa$. The indicator function $f = \mathbf{1}_{\{1\}}$ lies in $\mathrm{C}_{\mathrm{rd}}(S)$ (since $\sigma_S(1) = 2 > 1$ and $\lim_{s \to 1^-} f(s) = 0$), the zero function $y \equiv 0 \in \mathrm{C}_{\mathrm{rd}}^{\Delta^2}(S)$ satisfies $|y^{\Delta\Delta} - 3 y^\Delta + 2 y - f| \le 1$ on $S^{\kappa^2}$ (for $\alpha = -3, \beta = 2$ with distinct positive roots $1, 2$, and constant Riccati root $z \equiv -1$ satisfying $1 + \mu(z^\sigma + 3) > 0$ and $1 + \mu > 0$), yet every solution $u \in \mathrm{C}_{\mathrm{rd}}^{\Delta^2}(S)$ of $u^{\Delta\Delta} - 3 u^\Delta + 2 u = f$ on $S^{\kappa^2}$ satisfies $\lim_{n \to \infty} (u^{\Delta\Delta} - 3 u^\Delta + 2 u)(1 - \frac{1}{n + 2}) = u^{\Delta\Delta}(1) - 3 u^\Delta(1) + 2 u(1) = 0 \neq 1 = f(1)$. Formalized in `Papers.arxiv_1008_3726.not_hasHyersUlamStabilityConstInhom2_counterexample`, `Papers.arxiv_1008_3726.not_hasHyersUlamStabilityVar2_counterexample`, `Papers.arxiv_1008_3726.errata_constInhom2_counterexample`, and `Papers.arxiv_1008_3726.errata_var2_counterexample`.
- **Formalization**: Assuming the derived-set forward-jump condition $\sigma_{[a, b]_{\mathbb{T}}}(t) \in [a, b]_{\mathbb{T}}^\kappa$ for all $t \in [a, b]_{\mathbb{T}}^{\kappa^2}$ (which holds automatically on $\mathbb{R}$, every real interval $[a, b]$, $h\mathbb{Z}$, $\mathbb{Z}$, and whenever $[a, b]_{\mathbb{T}}^\kappa = [a, b]_{\mathbb{T}}$), $f \in \mathrm{C}_{\mathrm{rd}}[a, b]_{\mathbb{T}}$ restricts to $\mathrm{C}_{\mathrm{rd}}([a, b]_{\mathbb{T}}^\kappa)$ and both Theorems 1.3 and 1.5 hold as stated (`Papers.arxiv_1008_3726.hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots` and `Papers.arxiv_1008_3726.hyersUlamStabilityVar2_of_riccati_of_bddAbove`).

## Source & Attribution

- **Title**: *Hyers–Ulam stability of second-order linear dynamic equations on time scales*
- **Author(s)**: Douglas R. Anderson
- **Copyright**: Copyright © 2010 Douglas R. Anderson (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1008.3726 (`arXiv:1008.3726v1`); *Communications in Applied Analysis*, Volume 16, 2012, pages 281–292
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, and theorems in `arXiv:1008.3726v1` are formalized on compact subintervals `[a, b]_𝕋` of an arbitrary univariate time scale `𝕋` (a nonempty closed subset of `ℝ` equipped with Hilger's forward/backward jump operators `σ, ρ`, graininess `μ`, derived sets `𝕋^κ` and `𝕋^{κ²}`, right-dense continuous spaces `C_rd`, `C_rd^Δ`, `C_rd^{Δ²}`, the definite delta integral, the regressive circle group, the real time-scale exponential `e_p(t, s)`, and variation of parameters). Every theorem is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For inhomogeneous second-order equations (Theorems 1.3 and 1.5), the formalization includes the natural derived-set forward-jump hypothesis `∀ t ∈ [a, b]_𝕋^{κ²}, σ_{[a, b]_𝕋}(t) ∈ [a, b]_𝕋^κ` ensuring that `f ∈ C_rd[a, b]_𝕋` remains right-dense continuous on `[a, b]_𝕋^κ` (automatic on `ℝ`, `[a, b]`, `hℤ`, and `ℤ`), and commits an explicit compact time-scale counterexample in [`Papers/arxiv_1008_3726/Errata.lean`](Papers/arxiv_1008_3726/Errata.lean) showing that both theorems fail when this hypothesis is omitted; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_1008_3726/Defs.lean`](Papers/arxiv_1008_3726/Defs.lean): Hyers–Ulam stability definitions on compact time-scale subintervals `[a, b]_𝕋` (`HasHyersUlamStabilityConst2`, `HasHyersUlamStabilityConstInhom2`, `HasHyersUlamStabilityVar1`, `HasHyersUlamStabilityVar2`), derived-domain degeneracy base cases, and the characteristic quadratic predicate `HasTwoDistinctPosRoots` with Vieta and discriminant characterizations.
- [`Papers/arxiv_1008_3726/ConstantCoefficients.lean`](Papers/arxiv_1008_3726/ConstantCoefficients.lean): Constant-coefficient Hyers–Ulam stability theorems (Theorems 1.2 and 1.3), discriminant criteria, and specializations to continuous differential equations (`PaperLib.Analysis.TimeScale.real`) and discrete difference equations (`PaperLib.Analysis.TimeScale.step`, `PaperLib.Analysis.TimeScale.int`).
- [`Papers/arxiv_1008_3726/VariableCoefficients.lean`](Papers/arxiv_1008_3726/VariableCoefficients.lean): First-order variable-coefficient Hyers–Ulam stability (Lemma 1.4), second-order inhomogeneous variable-coefficient Hyers–Ulam stability via dynamic Riccati factorization (Theorem 1.5), compact-interval corollaries, and concrete variable-coefficient witnesses.
- [`Papers/arxiv_1008_3726/Errata.lean`](Papers/arxiv_1008_3726/Errata.lean) & `## Formalization Notes`: Compact time-scale counterexample and statement-discrepancy record for Theorems 1.3 and 1.5 without `σ_{[a, b]_𝕋}([a, b]_𝕋^{κ²}) ⊆ [a, b]_𝕋^κ`.

## Source Correspondence

| Source Item (`arXiv:1008.3726v1`) | Lean Declaration (`namespace Papers.arxiv_1008_3726`) |
|:--- |:--- |
| Definition 1.1 (`main.tex:78-86`, Eq. (1.1) at `main.tex:80-82`) | `HasHyersUlamStabilityConst2` (`Defs.lean`) |
| Theorem 1.2 (Constant Coefficients, `main.tex:90-92`, Eq. (1.1) at `main.tex:80-82`) | `hyersUlamStabilityConst2_of_hasTwoDistinctPosRoots`, `hyersUlamStabilityConst2_of_discriminant` (`ConstantCoefficients.lean`) |
| Theorem 1.3 (Inhomogeneous with Constant Coefficients, `main.tex:136-142`, Eq. (1.2) at `main.tex:130-132`) | `HasHyersUlamStabilityConstInhom2`, `hyersUlamStabilityConstInhom2_of_hasTwoDistinctPosRoots`, `hyersUlamStabilityConstInhom2_of_discriminant` (`Defs.lean`, `ConstantCoefficients.lean`, `Errata.lean`) |
| Lemma 1.4 (`main.tex:152-162`, Eq. (1.5) at `main.tex:156-158`) | `HasHyersUlamStabilityVar1`, `hyersUlamStabilityVar1_of_bddAbove_duhamel`, `hyersUlamStabilityVar1_of_isRegressive` (`Defs.lean`, `VariableCoefficients.lean`) |
| Theorem 1.5 (Inhomogeneous with Variable Coefficients, `main.tex:187-199`, Eq. (1.4) at `main.tex:145-147`, Eqs. (1.6)–(1.7) at `main.tex:191-197`) | `HasHyersUlamStabilityVar2`, `hyersUlamStabilityVar2_of_riccati_of_bddAbove`, `hyersUlamStabilityVar2_of_riccati` (`Defs.lean`, `VariableCoefficients.lean`, `Errata.lean`) |
