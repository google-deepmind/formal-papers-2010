# Multidimensional Kruskal–Katona Theorem (`arXiv:1009.2375v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Boris Bukh's paper *Multidimensional
Kruskal–Katona theorem* (`arXiv:1009.2375v2`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled LaTeX source
`kkmultidim.tex` of Boris Bukh's preprint *Multidimensional
Kruskal–Katona theorem* (`arXiv:1009.2375v2`, submitted 13 September 2010, revised 6 November 2011),
together with the corresponding formalization adjustments and compiling counterexamples in
[`Papers/arxiv_1009_2375/Errata.lean`](Papers/arxiv_1009_2375/Errata.lean) proved under standard Lean axioms.

---

### 1. Reversed Inequality Sign in the Elasticity Condition (Equation (3))

- **Source location**: `kkmultidim.tex` (`arXiv:1009.2375v2`), Equation (3) (lines 183–185),
  invoked in Lemma 4 (lines 191–195) and Claim 5 (lines 209–220).
- **Source statement**: For `x > y`,
  $$x \frac{f'(x)}{f(x)} < y \frac{f'(y)}{f(y)}.$$
- **Analysis**: Both the author's proof of Lemma 4 on `(1, ∞)` (`kkmultidim.tex`, lines 423–428)
  and the proof of Claim 5 (`kkmultidim.tex`, lines 315–320) establish and use the opposite
  direction:
  1. On `(1, ∞)`, for `x_u > r - 1` with `\binom{x_u}{r} = u` and `j < r - 1`, the rational
     function `(x_u - r + 1) / (x_u - j) = 1 - (r - 1 - j) / (x_u - j)` is strictly increasing in
     `x_u`, so `f(u) / (u f'(u)) = 1 + 1 / \sum_{j=0}^{r-2} (x_u - r + 1) / (x_u - j)` is strictly
     decreasing and its reciprocal `u f'(u) / f(u)` is strictly increasing on `(1, ∞)`. For `r = 2`,
     evaluating at `y = 1` (`x_y = 2`) and `x = 3` (`x_x = 3`) gives
     `1 \cdot LL_2'(1) / LL_2(1) = 1 / 3 < 2 / 5 = 3 \cdot LL_2'(3) / LL_2(3)`.
  2. In Claim 5, when `t > T = \sqrt{\mathrm{area}(M)}`, one has `g_t(t) < t` and
     `\partial g_t / \partial t \ge -g_t(t) / t`; concluding `\partial \mathrm{area}(f(M_t)) / \partial t \ge 0`
     from `f(g_t(t)) f'(t) - (g_t(t) / t) f'(g_t(t)) f(t) \ge 0` requires
     `g_t(t) f'(g_t(t)) / f(g_t(t)) < t f'(t) / f(t)` for `0 < g_t(t) < t`.
- **Formalization**: Both `elasticity_strictMonoOn_smoothLovasz` in
  [`SmoothLovasz.lean`](Papers/arxiv_1009_2375/SmoothLovasz.lean) and the hypothesis `hf_elast` of Claim 5 in
  [`ClaimFinalTwoDim.lean`](Papers/arxiv_1009_2375/ClaimFinalTwoDim.lean) and [`ClaimFinal.lean`](Papers/arxiv_1009_2375/ClaimFinal.lean) use
  strictly increasing elasticity `y * (deriv f y / f y) < x * (deriv f x / f x)` for
  `0 < y < x`.
- **Counterexample**: `Papers.arxiv_1009_2375.erratum_superlogconc_reversed` in
  [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean).

---

### 2. Quadratic Extension on `[0, 1]` in Equation (4) and Lemma 4

- **Source location**: `kkmultidim.tex` (`arXiv:1009.2375v2`), Equation (4) (lines 188–190),
  Lemma 4 (lines 191–195), and lines 430–440.
- **Source statement**: Defines for `0 \le x \le 1` and `\epsilon = (\sum_{i=1}^r 1 / i)^{-1}`,
  $$LL_r(x) = r \bigl(x + \epsilon (x - x^2)\bigr),$$
  and computes on `[0, 1)` that
  $$x \frac{LL_r'(x)}{LL_r(x)} = 2 - \frac{1 + \epsilon}{1 + \epsilon (1 - x)}.$$
- **Analysis**: Because `1 + \epsilon (1 - x)` decreases with `x`, the displayed expression
  `2 - (1 + \epsilon) / (1 + \epsilon (1 - x))` strictly decreases from `1` (as `x \to 0^+`) to
  `(1 - \epsilon) / 1 < 1` (at `x = 1`), matching the typographical sign in Equation (3) rather
  than the strictly increasing elasticity required on `(0, ∞)` by `(1, ∞)` and Claim 5. More
  generally, no function `f` on `[0, ∞)` with `f(0) = 0` that is `C^1` up to `0` with `f'(0) > 0`,
  concave on `[0, 1]`, and positive on `(0, 1)` can have strictly increasing elasticity on `(0, 1)`:
  concavity with `f(0) = 0` forces `u f'(u) / f(u) \le 1` on `(0, 1)`, whereas `C^1` regularity up
  to `0` with `f'(0) > 0` forces `\lim_{u \to 0^+} u f'(u) / f(u) = 1`.
- **Formalization**: As noted in `kkmultidim.tex` lines 186–187, any extension of `LL_r` from
  `[1, ∞)` to `[0, 1]` that vanishes at `0`, bounds `KK_r` below, and is continuous on `[0, ∞)` and
  `C^1`, strictly increasing, concave, and strictly elasticity-increasing on `(0, ∞)` suffices for
  Claim 5 and Theorem 1. In [`SmoothLovasz.lean`](Papers/arxiv_1009_2375/SmoothLovasz.lean), `smoothLovasz r` glues
  `lovaszUpper r` on `[1, ∞)` with `(r \epsilon / (1 - \alpha)) u^\alpha + (r (1 - \epsilon - \alpha) / (1 - \alpha)) u`
  (`0 < \alpha = (1 - \epsilon) / 2 < 1 / 2`) on `(0, 1)`, which is continuous on `[0, ∞)`, `C^1` on
  `(0, ∞)` (including across `u = 1`), strictly increasing, concave, and strictly
  elasticity-increasing on `(0, ∞)`. The paper's quadratic formula is also defined as
  `bukhLovaszQuad` in [`ChooseInv.lean`](Papers/arxiv_1009_2375/ChooseInv.lean) for direct comparison.
- **Counterexamples**: `Papers.arxiv_1009_2375.erratum_bukhLovaszQuad_decreasing_elasticity` and
  `Papers.arxiv_1009_2375.erratum_no_c1_concave_increasing_elasticity` in
  [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean).

---

### 3. Extreme Points vs. Monotone Closure in Lemma 3

- **Source location**: `kkmultidim.tex` (`arXiv:1009.2375v2`), Lemma 3 (lines 163–169, and proof
  lines 392–399).
- **Source statement**: For a monotone family `\mathcal{F} \subset \binom{[n]}{r}^d`, its shadow
  `\partial \mathcal{F}` is monotone and
  $$\mathrm{extr}\,\mathrm{ind}_{r-1}(\partial \mathcal{F}) = KK_r\bigl(\mathrm{extr}\,\mathrm{ind}_r(\mathcal{F})\bigr).$$
- **Analysis**: Because the one-dimensional Kruskal–Katona function `KK_r` is non-decreasing rather
  than strictly increasing (for instance, for `r = 2`, `KK_2(2) = 3 = KK_2(3)` while `KK_2(1) = 2`),
  two incomparable maximal points `a, b \in \mathrm{extr}\,\mathrm{ind}_r(\mathcal{F})` can have
  comparable images `KK_r(a) < KK_r(b)`. Specifically, for `n = 4, r = 2, d = 2` and the monotone
  family `\mathcal{F}` with `\mathrm{extr}\,\mathrm{ind}_2(\mathcal{F}) = \{(3, 1), (2, 2)\}`, one
  has `KK_2(\{(3, 1), (2, 2)\}) = \{(3, 2), (3, 3)\}`, whereas `\partial \mathcal{F}` has a single
  extreme rank `\{(3, 3)\}`. What the proof on lines 392–399 establishes — and what the lattice-box
  embedding on lines 201–208 uses — is the monotone-closure identity
  $$\mathrm{ind}_{r-1}(\partial \mathcal{F}) = \mathrm{mclos}\bigl(KK_r(\mathrm{extr}\,\mathrm{ind}_r(\mathcal{F}))\bigr),$$
  equivalently `\mathrm{extr}\,\mathrm{ind}_{r-1}(\partial \mathcal{F}) = \mathrm{extr}(KK_r(\mathrm{extr}\,\mathrm{ind}_r(\mathcal{F})))`.
- **Formalization**: [`CompressionRigidity.lean`](Papers/arxiv_1009_2375/CompressionRigidity.lean) proves monotonicity of
  `\partial \mathcal{F}` (`IsTupleColexMonotone.tupleShadow`), the monotone-closure identities
  `tupleColexRanks_tupleShadow_eq_pnatMclos` and
  `tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr`, and the outer-`pnatExtr` identity
  `pnatExtr_tupleColexRanks_tupleShadow`.
- **Counterexample**: `Papers.arxiv_1009_2375.erratum_lemma_monotone_shadow_extr` in
  [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean).

---

### 4. Boundary Null Whiskers in Claim 5 Equality Characterization

- **Source location**: `kkmultidim.tex` (`arXiv:1009.2375v2`), Claim 5 (lines 209–220).
- **Source statement**: For every closed monotone set `M \subset \mathbb{R}_+^d`,
  `\mathrm{vol}(f(M)) \ge \mathrm{vol}(f(M_0))` where `M_0 = [0, \sqrt[d]{\mathrm{vol}(M)}]^d`,
  with equality only if `M = M_0`.
- **Analysis**: In addition to requiring `\mathrm{vol}(M) < \infty` so that `\sqrt[d]{\mathrm{vol}(M)}`
  is finite, a closed orthant-monotone set `M` may contain lower-dimensional spikes along the
  coordinate hyperplanes `\{x_i = 0\}`. For example, in `d = 2`,
  `M = [0, 1]^2 \cup ([0, 2] \times \{0\})` is closed and downward closed in `[0, \infty)^2` with
  `\mathrm{area}(M) = 1 = \mathrm{area}([0, 1]^2)`, and because `f(0) = 0` sends `[0, 2] \times \{0\}`
  into `[0, f(2)] \times \{0\}` of two-dimensional Lebesgue measure `0`,
  `\mathrm{area}(f(M)) = \mathrm{area}(f([0, 1]^2))` while `M \ne [0, 1]^2`. For general closed
  finite-volume orthant-monotone sets, equality characterizes `M` up to Lebesgue measure zero
  (`M =^{\mathrm{a.e.}} M_0`); exact set equality `M = M_0` holds whenever `M` is nonempty and
  contains no boundary-only spikes (`\overline{M \cap (0, \infty)^d} = M`), which is satisfied by
  every nonempty finite union of unit lattice boxes `L + [-1, 0]^d` (`L \subset \mathbb{N}_+^d`).
- **Formalization**: [`ClaimFinal.lean`](Papers/arxiv_1009_2375/ClaimFinal.lean) proves both the general almost-everywhere
  rigidity theorem `claim_final_eq_ae` (`M =ᵐ[volume] orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d`)
  and the exact set equality `claim_final_eq` under `M.Nonempty` and
  `closure (M ∩ posOrthant d) = M` (discharged for lattice-box unions via
  `closure_latticeBoxUnion_inter_posOrthant` in [`LatticeBox.lean`](Papers/arxiv_1009_2375/LatticeBox.lean)).
- **Counterexample**: `Papers.arxiv_1009_2375.erratum_claim_final_whisker` in
  [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean).

---

### 5. Degenerate `r = 1` Case in the Equality Characterization of Theorem 1

- **Source location**: `kkmultidim.tex` (`arXiv:1009.2375v2`), Theorem 1 (lines 91–104).
- **Source statement**: If `\mathcal{F} \subset \binom{X}{r}^d` has size `\lvert \mathcal{F} \rvert = \binom{x}{r}^d`
  with `x \ge r`, then `\lvert \partial \mathcal{F} \rvert \ge \binom{x}{r-1}^d`, with equality only
  if `\mathcal{F} = \binom{Y_1}{r} \times \dotsb \times \binom{Y_d}{r}` for some `Y_1, \dotsc, Y_d \subset X`.
- **Analysis**: For `r \ge 1`, the shadow inequality `\lvert \partial \mathcal{F} \rvert \ge \binom{x}{r-1}^d`
  holds unconditionally (at `r = 1`, `x \ge 1` gives `\lvert \mathcal{F} \rvert = x^d \ge 1`, so
  `\partial \mathcal{F} = \{(\emptyset, \dotsc, \emptyset)\}` has size `1 = \binom{x}{0}^d`).
  However, at `r = 1` with `d \ge 2` and `x > 1`, *every* nonempty `1`-uniform family has shadow
  size `1 = \binom{x}{0}^d`, including non-product families: for `d = 2, r = 1, x = 2` on a
  `4`-element ground set, the diagonal family
  `\{(\{0\}, \{0\}), (\{1\}, \{1\}), (\{2\}, \{2\}), (\{3\}, \{3\})\}` has size `4 = \binom{2}{1}^2`
  and shadow size `1 = \binom{2}{0}^2`, yet is not a Cartesian product `\binom{Y_1}{1} \times \binom{Y_2}{1}`.
  Notice that the paper's analytic step (`SmoothLovasz`, line 173) explicitly sets `r \ge 2`.
- **Formalization**: [`MainTheorem.lean`](Papers/arxiv_1009_2375/MainTheorem.lean) proves the inequality
  `main_theorem_ineq` for all `1 \le r`, and proves the product rigidity theorem `main_theorem_eq`
  (and `main_theorem_eq_exists_product`) under the sharp regime `2 ≤ r ∨ d ≤ 1 ∨ x = 1` (along
  with the standalone `2 ≤ r` specialization `main_theorem_eq_of_two_le`).
- **Counterexample**: `Papers.arxiv_1009_2375.erratum_main_theorem_r_eq_one_equality` in
  [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean).

## Source & Attribution

- **Title**: *Multidimensional Kruskal–Katona theorem*
- **Author(s)**: Boris Bukh
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and
  Certification.
- **Source**: https://arxiv.org/abs/1009.2375 (`arXiv:1009.2375v2`); arXiv `math.CO` (submitted 13
  September 2010, revised 6 November 2011)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Let `X` (`α : Type*` with `[DecidableEq α]`) be an arbitrary ground set, and let `ℱ` be a finite
`d`-dimensional `r`-uniform family (`IsTupleSized ℱ r`), i.e., a finite collection of `d`-tuples
`(S₁, …, S_d)` of `r`-element subsets of `X`. Its multidimensional lower shadow `tupleShadow ℱ`
consists of all `d`-tuples `(S₁ \ {x₁}, …, S_d \ {x_d})` obtained by deleting one element from
each coordinate set `S_i`.

For any real number `x ≥ r` and `1 ≤ r`, Theorem 1 states that if `#ℱ = (Ring.choose x r) ^ d`,
then
$$\#(\mathrm{tupleShadow}\,\mathcal{F}) \ge \binom{x}{r - 1}^d.$$
Furthermore, in the non-degenerate regime `2 ≤ r ∨ d ≤ 1 ∨ x = 1`, equality holds only when `ℱ`
is a Cartesian product of complete `r`-uniform powersets
`tuplePowersetCard r Y = ∏ i, (Y i).powersetCard r` for subsets `Y₁, …, Y_d` of `X` of cardinality
`⌊x⌋₊` (hence `x` is necessarily an integer when `2 ≤ r` and `1 ≤ d`).

The proof combines discrete compression with continuous geometric symmetrization in `ℝ_+^d`:

1. **Colexicographic `1`-section compression (Lemma 2)**: compressing non-initial `1`-dimensional
   coordinate sections to colexicographic initial segments strictly decreases total rank weight
   while preserving `#ℱ` and non-increasing `#(tupleShadow ℱ)`, together with backward product
   rigidity in the equality case (`tupleCompression_exists`, `tupleCompression_rigidity_exists`).
2. **Monotone shadow indexing (Lemma 3)**: for a colexicographically monotone family `ℱ` on
   `Fin n`, `tupleShadow ℱ` is colexicographically monotone and its `1`-based rank set in `(ℕ+)^d`
   is the downward closure of the coordinatewise Kruskal–Katona image of the extreme ranks of `ℱ`
   (`IsTupleColexMonotone.tupleShadow`, `tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr`).
3. **Smooth concave lower bound and elasticity (Lemma 4)**: for `2 ≤ r`, the function
   `smoothLovasz r` satisfying `smoothLovasz r (Ring.choose x r) = Ring.choose x (r - 1)` for
   `x ≥ r` is extended continuously to `[0, ∞)` so as to remain `C^1` on `(0, ∞)`, strictly
   increasing, concave, bounded above by `#(∂ 𝒜)` on `r`-uniform families, and of strictly
   increasing elasticity `u ↦ u * (deriv f u / f u)` on `(0, ∞)`.
4. **Orthant-monotone volume minimization (Claim 5)**: for any closed finite-volume downward-closed
   subset `M ⊆ [0, ∞)^d` (`1 ≤ d`) and any function `f` with the above properties, the Lebesgue
   volume of the coordinatewise image `f(M)` is minimized by the origin-anchored cube
   `M₀ = [0, vol(M)^{1/d}]^d` (`claim_final_ineq`), with equality if and only if
   `M =ᵐ[volume] M₀` (`claim_final_eq_ae`), and `M = M₀` whenever `M` is nonempty and regular with
   respect to `(0, ∞)^d` (`claim_final_eq`). The two-dimensional case is established by
   differentiating the continuous-time mass-preserving horizontal and vertical truncations `M_t`
   and minimizing over compact monotone sets in the Hausdorff metric (`NonemptyCompacts`), and the
   general `d`-dimensional case follows by two-dimensional coordinate-plane section symmetrization.
5. **Lattice-box bridge (`L + [-1, 0]^d`)**: associating `M = latticeBoxUnion (tupleColexRanks n r ℱ₀)`
   gives `vol(M) = #ℱ₀ = #ℱ` and `vol(smoothLovasz r '' M) ≤ #(tupleShadow ℱ₀) ≤ #(tupleShadow ℱ)`,
   yielding Theorem 1 and — via cube rigidity and simultaneous integrality of `\binom{x}{r}` and
   `\binom{x}{r-1}` (`exists_nat_eq_of_choose_eq_nat`) — the product characterization of equality.

## Module Structure

All declarations reside in `namespace Papers.arxiv_1009_2375` and are re-exported by
[`Papers/arxiv-1009.2375.lean`](Papers/arxiv_1009_2375/):

- [`OneDimLovasz.lean`](Papers/arxiv_1009_2375/OneDimLovasz.lean): real-variable `Ring.choose` API
  (`choose_real_eq_prod`, `choose_real_sub_one_add_one`, `strictMonoOn_choose_real`,
  `exists_choose_real_eq`), complete-layer shadow `shadow_powersetCard`, and Lovász's
  one-dimensional shadow bound (`choose_pred_le_card_shadow`) and integer equality rigidity
  (`exists_eq_powersetCard_of_card_shadow_eq`).
- [`TupleFamilies.lean`](Papers/arxiv_1009_2375/TupleFamilies.lean): `IsTupleSized`, `tuplePowersetCard`, `tupleShadow`,
  `coordSection`, and finite-ground-set reduction `IsTupleSized.exists_fin_embedding`.
- [`ColexRanks.lean`](Papers/arxiv_1009_2375/ColexRanks.lean): `colexInitSeg`, `colexRankPNat`, `tupleColexRanks`,
  `IsPnatMonotone`, `pnatExtr`, `pnatMclos`, `IsTupleColexMonotone`, `kruskalKatonaNat`, and
  `kruskalKatonaPNat`.
- [`TupleCompression.lean`](Papers/arxiv_1009_2375/TupleCompression.lean): `1`-section colexicographic compression
  `coordCompress`, rank weight `tupleWeight`, and Lemma 2 (`tupleCompression_exists`).
- [`CompressionRigidity.lean`](Papers/arxiv_1009_2375/CompressionRigidity.lean): backward product rigidity
  (`tupleCompression_rigidity_exists`) and Lemma 3 (`IsTupleColexMonotone.tupleShadow`,
  `tupleColexRanks_tupleShadow_eq_pnatMclos`, `tupleColexRanks_tupleShadow_eq_pnatMclos_pnatExtr`,
  `pnatExtr_tupleColexRanks_tupleShadow`).
- [`ChooseInv.lean`](Papers/arxiv_1009_2375/ChooseInv.lean): real binomial inverse `chooseInv`, harmonic constants
  `harmonicSum` and `lovaszEps`, upper branch `lovaszUpper`, and quadratic formula
  `bukhLovaszQuad`.
- [`SmoothLovasz.lean`](Papers/arxiv_1009_2375/SmoothLovasz.lean): glued smooth lower bound `smoothLovasz`, Lemma 4
  (`continuousOn_smoothLovasz`, `contDiffOn_smoothLovasz`, `strictMonoOn_smoothLovasz`,
  `concaveOn_smoothLovasz`, `elasticity_strictMonoOn_smoothLovasz`,
  `smoothLovasz_card_le_card_shadow`), and simultaneous binomial integrality
  `exists_nat_eq_of_choose_eq_nat`.
- [`OrthantVolume.lean`](Papers/arxiv_1009_2375/OrthantVolume.lean): `IsOrthantMonotone`, `posOrthant`, `orthantCube`,
  `orthantBox`, and one-dimensional Lebesgue change-of-variables lemmas.
- [`HeightProfile.lean`](Papers/arxiv_1009_2375/HeightProfile.lean): two-dimensional vertical slice profile
  `heightProfile` and Tonelli/Bochner area formulas for `M` and `f(M)`.
- [`CompactMonotone.lean`](Papers/arxiv_1009_2375/CompactMonotone.lean): Hausdorff closedness and volume continuity on
  `TopologicalSpace.NonemptyCompacts`, existence of constrained minimizers
  `exists_isMinOn_monotone_orthantBox`, axis transposition `swapFinTwo`, and two-dimensional
  truncations `truncProfile` and `truncSet`.
- [`TruncatedArea.lean`](Papers/arxiv_1009_2375/TruncatedArea.lean): countable-exception Lipschitz monotonicity,
  `truncExcess`, `truncImageArea`, differentiation of `t ↦ area(f(M_t))`
  (`hasDerivAt_truncImageArea`), and monotonicity on `[√(area(M)), b]` (`truncImageArea_monoOn`).
- [`ClaimFinalTwoDim.lean`](Papers/arxiv_1009_2375/ClaimFinalTwoDim.lean): two-dimensional Claim 5 inequality
  (`compact_claim_final_two_dim_ineq`, `claim_final_two_dim_ineq`) and almost-everywhere square
  rigidity (`claim_final_two_dim_eq_ae`).
- [`ClaimFinal.lean`](Papers/arxiv_1009_2375/ClaimFinal.lean): two-dimensional coordinate-plane sections `planeSection`,
  slice symmetrization `sliceSymm`, and general `d`-dimensional Claim 5 (`claim_final_ineq`,
  `claim_final_real_ineq`, `claim_final_eq_ae`, `claim_final_eq`).
- [`LatticeBox.lean`](Papers/arxiv_1009_2375/LatticeBox.lean): unit lattice boxes `latticeBox`, unions `latticeBoxUnion`
  (`L + [-1, 0]^d`), shadow-volume bridge `volume_real_smoothLovasz_image_latticeBoxUnion_le`, and
  discrete cube rigidity `latticeBoxUnion_eq_orthantCube`.
- [`MainTheorem.lean`](Papers/arxiv_1009_2375/MainTheorem.lean): Theorem 1 shadow inequalities (`main_theorem_ineq`,
  `main_theorem_ineq_of_le`), equality characterizations (`main_theorem_eq`,
  `main_theorem_eq_exists_product`, `main_theorem_eq_of_two_le`, `main_theorem_eq_iff`), and
  concrete tightness/strictness witnesses (`exists_main_theorem_witness`).
- [`Errata.lean`](Papers/arxiv_1009_2375/Errata.lean): compiling counterexamples for the five source statement
  discrepancies documented in `## Formalization Notes`.
