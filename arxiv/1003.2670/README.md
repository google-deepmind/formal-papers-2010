# Formalization of `arXiv:1003.2670v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jia-Yong Wu, *"Gradient estimates for a nonlinear diffusion equation on complete manifolds"*, *Journal of Partial Differential Equations* **23** (2010), 68–79 (`arXiv:1003.2670v1`), compiled from `main.tex`.

## Scope

- All definitions, background estimates, intermediate lemmas, main localized gradient estimates, corollaries, counterexamples, and non-vacuity witnesses are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized megatheorems.
- All results are stated on canonical smooth Riemannian manifold, Levi-Civita / Bakry–Émery curvature, and gradient Ricci soliton carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including [`WeightedDistanceBarrier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/WeightedDistanceBarrier.lean)).
- Explicit standing hypotheses required by the geometry and PDE setup (`[CompleteSpace M]`, `[I.Boundaryless]`, `R > 0`, `T > 0`, and `∇φ = 0` when the synthetic Bakry–Émery dimension satisfies `m = dim M`) are stated cleanly in [`BakryEmeryRicciLowerBound`](Papers/arxiv_1003_2670/Defs.lean) and the theorem signatures.
- Three local hypothesis/sign adjustments in the preprint (affecting Theorem 1.2 / Theorem C when `b / a > 0`, Corollary 1.4 when `a < 0` and `b < 0`, and the exponential sign in Eq. (1.3)) are documented with compiling standard-Lean-axioms counterexamples and full-strength amended theorems in `## Formalization Notes` (Notes 1–3).
- For Remark 1.3(ii) (`∞`-dimensional Bakry–Émery Ricci curvature `Ric_∞(L) ≥ -K`), the formalization proves [`theorem_main_infty_bakryEmery`](Papers/arxiv_1003_2670/GradientEstimate.lean) under an explicit local gradient bound `‖∇φ‖ ≤ B` on `B(x₀, R)` (giving `m = dim M + 1` and curvature constant `K + B²`), together with the `a = b = 0` drift-heat sharpness witnesses [`remark_ii_drift_heat_counterexample`](Papers/arxiv_1003_2670/Corollary.lean) and [`remark_ii_requires_drift_bound`](Papers/arxiv_1003_2670/Corollary.lean); see Note 4 in `## Formalization Notes`.

## Formalization Notes

During formalization of Jia-Yong Wu, *"Gradient estimates for a nonlinear diffusion equation on complete manifolds"*, *J. Partial Differential Equations* **23** (2010), 68–79 (`arXiv:1003.2670v1`, `main.tex`), four statement adjustments were documented and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): three local hypothesis/sign refinements with explicit counterexamples on `EuclideanSpace ℝ (Fin 2)` and full-strength amended theorems (Notes 1–3), and an explicit local drift-gradient bound rescuing Remark 1.3(ii) alongside a drift-heat sharpness witness (Note 4).

---

### 1. Theorem 1.2 (Eq. (1.8)) and Theorem C (Eq. (1.7)) when `b / a > 0`

- **Source location**: `main.tex:167–184` (Theorem C, Eq. (1.7)), `main.tex:224–243` (Theorem 1.2, Eq. (1.8)), `main.tex:324` (`e^{-b/a}u` typographical sign mismatch vs. `main.tex:707` `e^{b/a}u`).
- **Note**: In Section 2 and Section 3 (`main.tex:324, 707`), the proof reduces the shifted diffusion equation Eq. (1.1) with `b ≠ 0` to Eq. (2.1) by replacing `u` with `e^{b/a} u`, so that `log (e^{b/a} u) = log u + b / a`. Applying Eq. (3.16) (`α - f̃ ≥ δ > 0`) to the shifted function `f̃ = log u + b / a` requires
  $$\alpha - \frac{b}{a} - \log u \ge \delta > 0 \quad \text{on } Q_{R,T},$$
  whereas the stated theorems assume only $\alpha - \log u \ge \delta > 0$. When $b / a > 0$, $\alpha - \log u \ge \delta$ neither prevents $\alpha - b / a - \log u$ from vanishing or turning negative nor guarantees the estimate Eq. (1.8) / Eq. (1.7). (Note also the minor sign typo $e^{-b/a}u$ at `main.tex:324` vs. the intended $e^{b/a}u$ at `main.tex:707, 767`.)
- **Formal counterexample**: `Papers.arxiv_1003_2670.erratum_1_main_counterexample` (`ErrataCounterexamples.lean`) constructs on $M = \mathbb{R}^2$ (`φ = 0`, `m = 2`, `K = 0`, `a = 1`, `b = 100`, `α = 0`, `δ = 1`, `R = 4`, `T = 1/2`, `x₀ = 0`, `t₀ = 0`) the positive smooth solution
  $$u(x, t) = \exp\!\left(4 e^{-t} - 4 e^{-2t} - 100 + 2 e^{-t} x_0\right),$$
  which satisfies `BakryEmeryRicciLowerBound`, `IsNonlinearDiffusionSol`, and $1 \le 0 - \log u$ everywhere on $Q_{4, 1/2}$, yet at $(0, 0) \in Q_{2, 1/4}$ has $\alpha - b/a - \log u(0, 0) = 0$ while $\lVert\nabla u(0,0)\rVert / u(0,0) = 2 > 0$, giving a counterexample to Eq. (1.8) and Eq. (1.7) for all constants `cTilde cDelta cADM : ℝ`.
- **Adjusted formulations**:
  - `Papers.arxiv_1003_2670.theorem_main_repaired` (`GradientEstimate.lean`): proves Eq. (1.8) verbatim under the shift-consistent assumption $\delta \le \alpha - b / a - \log u$ on $Q_{R,T}$.
  - `Papers.arxiv_1003_2670.theorem_main_repaired_of_div_nonpos` (`GradientEstimate.lean`): proves Eq. (1.8) from the original hypothesis $\delta \le \alpha - \log u$ whenever $b / a \le 0$.
  - `Papers.arxiv_1003_2670.theorem_C_wu2008_repaired` (`GradientEstimate.lean`): proves the constant-weight specialization Eq. (1.7) (`φ ≡ c₀`, `m = dim M`) under $\delta \le \alpha - b / a - \log u$.
  - Non-vacuity of the repaired joint hypotheses is witnessed by `Papers.arxiv_1003_2670.joint_domain_witness_nontrivial` (`ErrataCounterexamples.lean`).

---

### 2. Corollary 1.4 (Eq. (1.9)) when `a < 0` and `b < 0`

- **Source location**: `main.tex:269–282` (Corollary 1.4, Eq. (1.9)), `main.tex:762–768` (Section 4 proof).
- **Note**: Section 4 establishes Eq. (4.5) assuming $u \le 1$ when $b = 0$, and then (`main.tex:767`) replaces $u$ by $e^{b/a} u$ to obtain Eq. (1.9). For the intermediate bound Eq. (4.5) to apply to $v = e^{b/a} u$, one needs $v \le 1$, i.e.
  $$u \le e^{-b/a} \quad \text{on } Q_{R,T}.$$
  Since Corollary 1.4 assumes $a < 0$, when $b < 0$ we have $-b/a < 0$ and $e^{-b/a} < 1$, so the stated hypothesis $u \le 1$ is insufficient and allows the right-hand factor $1 - b/a + \log(1/u)$ in Eq. (1.9) to vanish or become negative.
- **Formal counterexample**: `Papers.arxiv_1003_2670.erratum_2_coro_counterexample` (`ErrataCounterexamples.lean`) constructs on $M = \mathbb{R}^2$ (`φ = 0`, `m = 2`, `K = 0`, `a = -1`, `b = -10`, `R = 2`, `T = 1/2`, `x₀ = 0`, `t₀ = 0`) the positive smooth solution
  $$u(x, t) = \exp\!\left(-3 e^t + 4 e^{2t} - 10 + 2 e^t x_0\right),$$
  which satisfies $u \le 1$ throughout $Q_{2, 1/2}$, yet at $(0, 0) \in Q_{1, 1/4}$ gives $1 - b/a + \log(1/u(0,0)) = 0$ while $\lVert\nabla u(0,0)\rVert / u(0,0) = 2 > 0$, giving a counterexample to Eq. (1.9) for all constants `c cm : ℝ`.
- **Adjusted formulations**:
  - `Papers.arxiv_1003_2670.corollary_coro_repaired` (`Corollary.lean`): proves Eq. (1.9) verbatim for $a < 0$ under $u \le \exp(-b / a)$ on $Q_{R,T}$.
  - `Papers.arxiv_1003_2670.corollary_coro_repaired_b_nonneg` (`Corollary.lean`): proves Eq. (1.9) from the original assumption $u \le 1$ whenever $a < 0$ and $0 \le b$.

---

### 3. Gradient Ricci Soliton Elliptic Equation (Eq. (1.3)) Exponential Sign

- **Source location**: `main.tex:82–94` (Definition 1.1, Eq. (1.2)), `main.tex:96–102` (Eq. (1.3)).
- **Note**: Definition 1.1 defines a gradient Ricci soliton by $\mathrm{Ric}(g) + \nabla^g \nabla^g f = c g$ (Eq. (1.2), `main.tex:88`), and `main.tex:97` states that setting $u = e^f$ yields Eq. (1.3):
  $$\Delta u + 2 c u \log u = (A_0 - n c) u.$$
  With $\mathrm{Ric} + \mathrm{Hess}\, f = c g$, Hamilton's soliton identity gives $\mathrm{Scal} + \Delta f = n c$ and $\mathrm{Scal} + \lVert\nabla f\rVert^2 - 2 c f = A_0$, so $\Delta f - \lVert\nabla f\rVert^2 + 2 c f = n c - A_0$. Consequently, $u = e^{-f}$ (rather than $u = e^f$) satisfies Eq. (1.3), whereas $u = e^f$ satisfies $\Delta u = (\Delta f + \lVert\nabla f\rVert^2) u$ with the opposite sign on $\lVert\nabla f\rVert^2$.
- **Formal counterexample**: `Papers.arxiv_1003_2670.erratum_3_yinyong_pos_exp_counterexample` (`ErrataCounterexamples.lean`) shows that on $M = \mathbb{R}^2$ the Gaussian shrinking soliton $f(x) = \tfrac{1}{2}\lVert x\rVert^2$ (`c = 1`, `IsShrinkingSoliton`) fails Eq. (1.3) with $u = e^f$ for every constant $A_0 \in \mathbb{R}$.
- **Formalization**: `Papers.arxiv_1003_2670.eq_yinyong_of_isGradientRicciSoliton` (`Defs.lean`) proves Eq. (1.3) verbatim on any preconnected smooth Riemannian manifold for $u = e^{-f}$.

---

### 4. Remark 1.3(ii) (`∞`-Dimensional Bakry–Émery Ricci Curvature)

- **Source location**: `main.tex:255–258` (Remark 1.3(ii)), citing Eq. (2.10) (`main.tex:422–425`) and interacting with Section 3's weighted Laplacian comparison (`main.tex:573–578`).
- **Note**: Remark 1.3(ii) observes that the pointwise curvature bound Eq. (2.10) already holds under the $\infty$-dimensional Bakry–Émery Ricci lower bound $\mathrm{Ric}_\infty(L) = \mathrm{Ric} + \mathrm{Hess}\,\phi \ge -K$ (which indeed suffices for Lemma 2.1, formalized directly as `lemma_le11_of_bakryEmeryRicci`), and states that Theorem 1.2 still holds when $\mathrm{Ric}_{m,n}(L) \ge -K$ is replaced by $\mathrm{Ric}_\infty(L) \ge -K$. However, Section 3's radial cutoff estimate (`main.tex:573–578`) invokes the generalized weighted Laplacian comparison $L r \le (m - 1)\sqrt{K}\coth(\sqrt{K} r)$, which requires finite synthetic dimension $m < \infty$ (or an explicit bound on $\phi$ or $\lVert\nabla\phi\rVert$ on $B(x_0, R)$). Without controlling $\phi$ or $\lVert\nabla\phi\rVert$, $\mathrm{Ric}_\infty(L) \ge -K$ alone does not control $L r$ uniformly.
- **Adjusted formulation**: `Papers.arxiv_1003_2670.theorem_main_infty_bakryEmery` (`GradientEstimate.lean`) proves the localized gradient estimate under $\mathrm{Ric}_\infty(L) \ge -K$ on $B(x_0, R)$ together with an explicit local drift-gradient bound $\forall x \in B(x_0, R),\ \lVert\nabla\phi(x)\rVert \le B$ (and the shift-consistent bound $\delta \le \alpha - b / a - \log u$). Choosing synthetic dimension $m = \dim M + 1$ yields $\mathrm{Ric}_\phi^1 \ge -(K + B^2) g$ on $B(x_0, R)$, giving Eq. (1.8) with dimensional constant `wuMainCADM α δ (dim M + 1)` and curvature constant $K + B^2$ in place of $K$.
- **Sharpness witness (`a = b = 0` drift-heat regime)**: `Papers.arxiv_1003_2670.remark_ii_drift_heat_counterexample` and `Papers.arxiv_1003_2670.remark_ii_requires_drift_bound` (`Corollary.lean`) construct on $M = \mathbb{R}^2$ linear drift potentials $\phi_k(x) = (k^2 - 1) x_0$ (with $\mathrm{Ric}_\infty(L) = 0$, i.e. $K = 0$) and bounded positive smooth solutions $u_k(x, t) = \tfrac{1}{2} + \tfrac{1}{4e} e^{-x_0}\sin(k x_0 - (k^3 + k) t) \in [\tfrac{1}{4}, \tfrac{3}{4}]$ to the linear drift-heat equation $u_t = \Delta_{\phi_k} u$ ($a = b = 0$) on $Q_{1,1}$ whose normalized gradient $\lVert\nabla u_k(0,0)\rVert / (u_k(0,0)(1 - \log u_k(0,0)))$ grows linearly in $|k|$. Note that this explicit sharpness family operates in the $a = b = 0$ drift-heat regime (corresponding to Corollary 1.4 / Remark 1.5), distinct from Theorem 1.2's $a \neq 0$ regime; in both regimes, controlling $\phi$ or $\lVert\nabla\phi\rVert$ is required to replace Section 3's finite-$m$ weighted Laplacian comparison.

## Source & Attribution

- **Title**: *Gradient estimates for a nonlinear diffusion equation on complete manifolds*
- **Author(s)**: Jia-Yong Wu
- **Copyright**: Copyright © 2010 Jia-Yong Wu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1003.2670 (`arXiv:1003.2670v1`); DOI: https://doi.org/10.4208/jpde.v23.n1.4; Journal of Partial Differential Equations, 23(2010), 68-79
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1003_2670/Defs.lean) | Parabolic cylinders `Q_{R,T}`, `wuBeta`, `BakryEmeryRicciLowerBound`, `IsNonlinearDiffusionSol`, `IsLogDiffusionSol`, gradient Ricci soliton defs & `eq_yinyong_of_isGradientRicciSoliton`, space-time calculus, and smooth cutoffs |
| [`BochnerLemma.lean`](Papers/arxiv_1003_2670/BochnerLemma.lean) | Section 2 shift reduction (`e^{b/a} u`), logarithmic PDE reduction, auxiliary quotient `wuOmega`, weighted Bochner inequality (`lemma_le11`), and cutoff product inequality (`cutoff_product_ineq`) |
| [`EllipticAndYangEstimates.lean`](Papers/arxiv_1003_2670/EllipticAndYangEstimates.lean) | Ma (2006) elliptic estimate (`theorem_A_ma2006`), Yang (2008) parabolic estimate (`theorem_B_yang2008`), and Yang Corollary 1.2 (`remark_i_yang_cor1_2`) |
| [`GradientEstimate.lean`](Papers/arxiv_1003_2670/GradientEstimate.lean) | Section 3 barrier construction, Young/fourth-power algebra, `theorem_main_log_repaired`, `theorem_main_repaired`, `theorem_main_repaired_of_div_nonpos`, `theorem_C_wu2008_repaired`, and `theorem_main_infty_bakryEmery` |
| [`Corollary.lean`](Papers/arxiv_1003_2670/Corollary.lean) | Section 4 inequality `lemma_corrformu`, `corollary_coro_b_zero_estimate`, `corollary_coro_repaired`, `corollary_coro_repaired_b_nonneg`, `souplet_zhang_heat_estimate`, and Remark 1.3(ii) sharpness witnesses |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1003_2670/ErrataCounterexamples.lean) | Counterexamples `erratum_1_main_counterexample`, `erratum_2_coro_counterexample`, `erratum_3_yinyong_pos_exp_counterexample`, and joint intended-domain witness `joint_domain_witness_nontrivial` |
| [`PaperLib/Geometry/Riemannian/WeightedDistanceBarrier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/WeightedDistanceBarrier.lean) | Paper-independent Calabi smooth upper-barrier theorem for `dist x₀ ·` under `Ric_φ^{m-n} ≥ -K` |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1003_2670`) | Status |
|:--- |:--- |:--- |
| Eq. (1.1) (label: `equ1`, `main.tex:68–70`) | `IsNonlinearDiffusionSol` | Faithful |
| Definition 1.1 (Eq. (1.2), label: `soliton`, `main.tex:82–94`) | `IsGradientRicciSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton` | Faithful |
| Eq. (1.3) (label: `yinyong`, `main.tex:96–102`) | `eq_yinyong_of_isGradientRicciSoliton`, `erratum_3_yinyong_pos_exp_counterexample` | Repaired (Note 3) |
| Theorem A (Eqs. (1.4)–(1.5), label: `ellp`, label: `Li Ma`, `main.tex:110–128`) | `maConst₁`, `maConst₂`, `theorem_A_ma2006` | Faithful |
| Theorem B (Eq. (1.6), label: `Yang`, `main.tex:139–156`) | `yangEps`, `yangNu`, `theorem_B_yang2008` | Faithful |
| Theorem C (Eq. (1.7), label: `theor`, `main.tex:167–184`) & Remark 1.3(iii) (`main.tex:260–263`) | `theorem_C_wu2008_repaired`, `erratum_1_main_counterexample` | Repaired (Note 1) |
| Bakry–Émery curvature & operator `L` (`main.tex:192–221`) | `weightedLaplacian`, `bakryEmeryRicci`, `bakryEmeryRicciDim`, `BakryEmeryRicciLowerBound` | Faithful |
| Theorem 1.2 (Eq. (1.8), label: `main`, label: `theor2`, `main.tex:224–243`) | `wuMainCTilde`, `wuMainCDelta`, `wuMainCADM`, `theorem_main_repaired`, `theorem_main_repaired_of_div_nonpos`, `erratum_1_main_counterexample` | Repaired (Note 1) |
| Remark 1.3(i) (`main.tex:245–253`) | `remark_i_yang_cor1_2` | Faithful |
| Remark 1.3(ii) (`main.tex:255–258`) | `theorem_main_infty_bakryEmery`, `remark_ii_drift_heat_counterexample`, `remark_ii_requires_drift_bound` | Repaired with `‖∇φ‖ ≤ B` + sharpness witness (Note 4) |
| Corollary 1.4 (Eq. (1.9), label: `Coro`, label: `cor`, `main.tex:269–282`) | `wuCoroConst`, `wuCoroConstM`, `corollary_coro_repaired`, `corollary_coro_repaired_b_nonneg`, `erratum_2_coro_counterexample` | Repaired (Note 2) |
| Remark 1.5 (Souplet–Zhang specialization, `main.tex:284–293`) | `souplet_zhang_heat_estimate` | Faithful |
| Section 2 (Eq. (2.1) label: `maineq`, Eq. (2.2) label: `lemequ`, Lemma 2.1 label: `Le11`, Eqs. (2.3)–(2.4) label: `lemmaequ2`, label: `lemmaequ3`, `main.tex:321–469`) | `isNonlinearDiffusionSol_shift`, `isLogDiffusionSol_of_isNonlinearDiffusionSol_zero`, `isLogDiffusionSol_shift`, `wuOmega`, `lemma_le11_of_bakryEmeryRicci`, `lemma_le11` | Faithful |
| Section 3 (Eq. (3.1) label: `lemdx3`, Eq. (3.16) label: `conclus1.`, Eq. (3.17) label: `conclus2.`, `main.tex:470–709`) | `radialCutoff`, `temporalCutoff`, `cutoff_product_ineq`, `theorem_main_log_repaired`, `theorem_main_repaired` | Faithful / Repaired |
| Section 4 (Eq. (4.1) label: `corrformu`, Eqs. (4.4)–(4.5) label: `zlihou`, label: `zlihou2`, `main.tex:711–768`) | `lemma_corrformu`, `corollary_coro_b_zero_estimate`, `corollary_coro_repaired` | Faithful / Repaired |
| Non-vacuity joint witness | `joint_domain_witness_nontrivial` | Verified (`dim = 2`, `m = 3`, `φ(x) = x₁`, `K = 1`) |

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_1003_2670.Defs Papers.arxiv_1003_2670.BochnerLemma Papers.arxiv_1003_2670.EllipticAndYangEstimates Papers.arxiv_1003_2670.GradientEstimate Papers.arxiv_1003_2670.Corollary Papers.arxiv_1003_2670.ErrataCounterexamples
lake exe module-system Papers.arxiv_1003_2670.Defs Papers.arxiv_1003_2670.BochnerLemma Papers.arxiv_1003_2670.EllipticAndYangEstimates Papers.arxiv_1003_2670.GradientEstimate Papers.arxiv_1003_2670.Corollary Papers.arxiv_1003_2670.ErrataCounterexamples
lake exe axioms --module Papers.arxiv_1003_2670.Defs --module Papers.arxiv_1003_2670.BochnerLemma --module Papers.arxiv_1003_2670.EllipticAndYangEstimates --module Papers.arxiv_1003_2670.GradientEstimate --module Papers.arxiv_1003_2670.Corollary --module Papers.arxiv_1003_2670.ErrataCounterexamples
```
