# Patterns in the Sine Map Bifurcation Diagram (`arXiv:1011.6552v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) of Cristian Constantin Lalescu (C.C. Lalescu), *Patterns in the
sine map bifurcation diagram* (`sinemap.tex`, `arXiv:1011.6552v1`,
2010-11-30).

## Formalization Notes

All references below are to the compiled LaTeX source
`sinemap.tex` (`arXiv:1011.6552v1`, dated `2010-11-30`). Three
statements in Sections 4 and 5 require either an index/coordinate correction or additional
hypotheses to hold as stated; each is accompanied below by a compiled Lean 4 counterexample on the
paper's canonical objects and an amended theorem in `Papers/arxiv_1011_6552/Errata.lean` (and
`BifurcationInvariant.lean` / `PatternIntersections.lean`).

---

### 1. Section 4 (`sinemap.tex`, Eqs. (7)–(12), lines 90–109): Sign-placement discrepancy in $\psi^n_\pm$

- **Source statement**: Line 90 defines $\psi^n_\pm(x, y) \equiv \psi^n(\pm x, y)$ (negating the
  first coordinate $x$), and lines 91–94 (Eq. (7)) assert that $(a, b) \in C^{(n)} \cap C^{(m)}$
  implies $(a, b) \in \{\psi^n_\pm(a, a), \psi^m_\pm(a, a)\}$. In the cross-sign case, lines 105–108
  (Eqs. (9)–(12)) deduce $\psi^p_-(\psi^n_+(a, a)) = \psi^p_+(\psi^n_-(a, a))$ and
  $\psi^n_+(a, a) = \psi^{2p}_+(\psi^n_+(a, a))$.
- **Note**: Because $\psi(x, y) = (x, x \sin y)$ preserves the first coordinate,
  $\psi^n_-(a, a) = \psi^n(-a, a)$ has first coordinate $-a$, whereas every point $(a, b) \in C^{(n)}$
  with parameter $x = -a$ in $\{\psi^n(\pm x, x)\}$ equals $\psi^n(a, -a)$ (negating the second
  coordinate $y$, not the first). Likewise, $\psi^p_-(\psi^n_+(a, a))$ and
  $\psi^p_+(\psi^n_-(a, a))$ differ in their second coordinate for generic $a$. (The final theorem
  $C^{(n)} \cap C^{(m)} \subseteq \mathcal{B}$ remains completely true because $\sin$ is odd.)
- **Lean counterexamples (`Papers/arxiv_1011_6552/Errata.lean`)**:
  - `Papers.arxiv_1011_6552.erratum1_line93_counterexample`: $(3\pi/2, 3\pi/2) \in C^{(0)} \cap C^{(1)}$,
    yet $(3\pi/2, 3\pi/2) \notin \{\psi^1_+(3\pi/2, 3\pi/2), \psi^1_-(3\pi/2, 3\pi/2)\}$.
  - `Papers.arxiv_1011_6552.erratum1_line106_counterexample`:
    `psiMinus 1 (psiPlus 1 (π / 2, π / 2)) ≠ psiPlus 1 (psiMinus 1 (π / 2, π / 2))`
    (yielding $(-\pi/2, -\pi/2) \neq (-\pi/2, \pi/2)$).
- **Formalized statement**: Replace first-coordinate negation $\psi^n(\pm x, y)$ by
  second-coordinate negation `psiYPlus n (x, y) = ψ^[n](x, y)` and
  `psiYMinus n (x, y) = ψ^[n](x, -y)`, yielding `Papers.arxiv_1011_6552.erratum1_repaired_mem_patternCurves_iff`,
  `Papers.arxiv_1011_6552.erratum1_repaired_cross_step`, `Papers.arxiv_1011_6552.erratum1_repaired_period_two_mul`
  (`Errata.lean`), and `Papers.arxiv_1011_6552.isPeriodicPt_of_mem_patternCurves_inter` (`PatternIntersections.lean`).

---

### 2. Section 5 (`sinemap.tex`, Eqs. (13)–(14), lines 119–122): Exact invariance of $\mathcal{D}$ requires continuity of $f$

- **Source statement**: For any $f : \mathbb{R} \to [-1, 1]$ with $f(\mathbb{R}) = [-1, 1]$ and
  $\theta(x, y) = (x, x f(y))$, Section 5 defines $\mathcal{D} \equiv \lim_{n \to \infty} \theta^n(\mathbb{R}^2)$
  as the invariant set of $\theta$ (analogous to Section 2's largest $\psi$-invariant subset).
- **Note**: The nested intersection $\mathcal{D} = \bigcap_{n \in \mathbb{N}} \theta^n(\mathbb{R}^2)$
  exists and satisfies $\theta(\mathcal{D}) \subseteq \mathcal{D}$ for every $f$, and contains every
  subset $S$ satisfying $\theta(S) = S$; however, without continuity of $f$, $\mathcal{D}$ itself
  need not satisfy $\theta(\mathcal{D}) = \mathcal{D}$.
- **Lean counterexample (`Papers/arxiv_1011_6552/Errata.lean`)**:
  - `Papers.arxiv_1011_6552.fDisc` satisfies `∀ y, fDisc y ∈ Set.Icc (-1) 1` and
    `Set.range fDisc = Set.Icc (-1) 1` (`range_fDisc`), constructed so `fDisc y = 0 ↔ y ∈ Set.Ioo 0 1`
    and every `1 / (k + 2)` has a preimage chain of exact length `k + 2` in `[-1, 1]` originating at
    `k + 4 ∉ [-1, 1]`. Then `(1, 0) ∈ fiberInvariantLimit fDisc`
    (`erratum2_mem_fiberInvariantLimit`), whereas `(1, 0) ∉ skewFiberMap fDisc '' fiberInvariantLimit fDisc`
    (`erratum2_notMem_image_fiberInvariantLimit`), so
    `skewFiberMap fDisc '' fiberInvariantLimit fDisc ≠ fiberInvariantLimit fDisc`
    (`erratum2_image_ne_fiberInvariantLimit`).
- **Formalized statement**: Assuming `Continuous f` (together with `∀ y, f y ∈ Set.Icc (-1) 1`),
  `Papers.arxiv_1011_6552.image_skewFiberMap_fiberInvariantLimit` (`BifurcationInvariant.lean`,
  summarized in `Papers.arxiv_1011_6552.erratum2_repaired_continuous_invariance`) proves that
  `fiberInvariantLimit f` is closed, satisfies `skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f`,
  and is the largest `skewFiberMap f`-invariant subset of $\mathbb{R}^2$.

---

### 3. Section 5 (`sinemap.tex`, Eq. (15), lines 123–128): Cross-branch intersections $D^{(n)} \cap D^{(m)} \subseteq \mathcal{D}$ require parity symmetry

- **Source statement**: For any $f : \mathbb{R} \to [-1, 1]$ with $f(\mathbb{R}) = [-1, 1]$ and
  $D^{(n)} = \{\theta^n_\pm(x, x) \mid x \in \mathbb{R}\}$, Section 5 states that for all
  $n \neq m \in \mathbb{N}$, $D^{(n)} \cap D^{(m)} \subset \mathcal{D}$ (while also claiming
  $D^{(\infty)} \subseteq \mathcal{D}$, which holds unconditionally).
- **Note**: Even when $f$ is smooth ($C^\infty$) and surjective onto $[-1, 1]$, the
  cross-branch inclusion $D^{(n)} \cap D^{(m)} \subseteq \mathcal{D}$ can fail if $f$ is neither
  odd nor even (Section 4's argument relies implicitly on $\sin(-y) = -\sin y$).
- **Lean counterexample (`Papers/arxiv_1011_6552/Errata.lean`)**:
  - `Papers.arxiv_1011_6552.fShift y = -Real.cos (y - 1)` satisfies `ContDiff ℝ ⊤ fShift`
    (`contDiff_fShift`) and `Set.range fShift = Set.Icc (-1) 1` (`range_fShift`). At $x = 1$,
    `(1, -1) ∈ fiberPatternCurves fShift 0 ∩ fiberPatternCurves fShift 1`
    (`erratum3_mem_fiberPatternCurves_inter`), yet `(1, -1) ∉ fiberIterateSet fShift 3`
    (`erratum3_notMem_fiberIterateSet_three`), so `(1, -1) ∉ fiberInvariantLimit fShift`
    (`erratum3_notMem_fiberInvariantLimit`).
- **Formalized statement**: Adding `Function.Odd f ∨ Function.Even f` restores
  `fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f` for all `n ≠ m`
  (`Papers.arxiv_1011_6552.fiberPatternCurves_inter_subset_of_odd_or_even` in `PatternIntersections.lean`,
  and `Papers.arxiv_1011_6552.erratum3_repaired_invariant_and_inter` in `Errata.lean`).

## Source & Attribution

- **Title**: *Patterns in the sine map bifurcation diagram*
- **Author(s)**: Cristian Constantin Lalescu (published in `sinemap.tex` as `C.C. Lalescu`)
- **Copyright**: Copyright © 2010 Cristian Constantin Lalescu (retained under the license; no separate
  copyright line is printed in `sinemap.tex`).
- **Source**: https://arxiv.org/abs/1011.6552 (`arXiv:1011.6552v1`, `arXiv math.DS`, 2010-11-30; `sinemap.tex`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  https://creativecommons.org/licenses/by/3.0/ (legalcode:
  https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: Provided without warranties (see Sections 5–6 of the CC BY 3.0
  legalcode at https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1011.6552.lean`,
  `Papers/arxiv-1011.6552/*.lean`, and `README.md`) is an AI-generated adaptation
  whose mathematical statements and proofs were translated and formalized in Lean 4 from the source
  preprint. No endorsement by or affiliation with the original author is implied.

## Scope & Overview

The formalization covers all mathematical definitions, claims, and proofs in Sections 1–5 of
`sinemap.tex` (Section 6 consists solely of acknowledgements and
bibliographic references), with three statement discrepancies documented and repaired in
`## Formalization Notes`:

1. **Section 1 (Introduction — logistic map preliminaries)**: reuses `Dynamics.logisticMap` and
   `Dynamics.exists_mem_unitInterval_minimalPeriod_fullLogisticMap` from
   `PaperLib.Dynamics.IntervalMap.TentLogistic`, proving fixed points at `0` and `1 - 1 / r`,
   existence of period-`2` points in `[0, 1]` for `3 < r ≤ 4`, and existence of all positive
   minimal periods at `r = 4`.
2. **Sections 2–3 (Sine map, bifurcation diagram $\mathcal{B}$, and pattern curves $C^{(n)}$)**:
   defines $\xi_r(x) = r \sin x$, $\psi(x, y) = (x, x \sin y)$, $\mathcal{B} = \bigcap_{n \ge 0} \psi^n(\mathbb{R}^2)$,
   and $C^{(n)} = \{\psi^n(\pm x, x) \mid x \in \mathbb{R}\}$; proves $\mathcal{B}$ is closed,
   strictly invariant ($\psi(\mathcal{B}) = \mathcal{B}$), maximal among $\psi$-invariant subsets,
   converged to fiberwise in the Hausdorff metric via
   `PaperLib.Dynamics.Attractor.Continuity`, and symmetric across both coordinate axes (shared by
   every $C^{(n)}$).
3. **Section 4 (Exact results on $C^{(n)} \cap C^{(m)}$ and $C^{(\infty)}$)**: proves unconditionally
   for the sine map that every point of $C^{(n)} \cap C^{(m)}$ ($n < m$) is periodic of period
   $m - n$ or $2(m - n)$, hence $C^{(n)} \cap C^{(m)} \subseteq \mathcal{B}$, and proves that
   $C^{(\infty)} \subseteq \mathcal{B}$ under set-theoretic `Filter.limsup`, `Filter.liminf`, and
   topological Kuratowski upper limit (`omegaLimit Filter.atTop`). Concrete orbits at
   $(\pi/2, \pi/2)$ (minimal period `1`) and $(3\pi/2, 3\pi/2)$ (minimal period `2`) certify
   non-vacuity of both period branches.
4. **Section 5 (Skew-product generalization $\theta(x, y) = (x, x f(y))$)** and
   `## Formalization Notes`: proves `D^(∞) ⊆ 𝒟` unconditionally (and in `omegaLimit` when $f$ is
   continuous and bounded into $[-1, 1]$), repairs $\theta(\mathcal{D}) = \mathcal{D}$ by adding
   continuity of $f$, repairs $D^{(n)} \cap D^{(m)} \subseteq \mathcal{D}$ by adding odd or even
   parity symmetry of $f$, repairs the Section 4 sign-branching notation (`psiYPlus` / `psiYMinus`),
   and exhibits machine-checked counterexamples for the unguarded statements.

## Module Mapping

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_1011_6552.*`) |
|:--- |:--- |:--- |
| Sections 1–5 (Core defs & APIs) | [`Defs.lean`](Papers/arxiv_1011_6552/Defs.lean) | `logisticMap_exists_isPeriodicPt_two`, `sineMap`, `skewFiberMap`, `psi`, `fiberIterateSet`, `fiberInvariantLimit`, `sineBifurcationSet`, `fiberPatternCurves`, `patternCurves`, `iterate_skewFiberMap`, `periodicPts_skewFiberMap_subset_fiberInvariantLimit` |
| Sections 2–3 (Invariance, Hausdorff slices, symmetries, $\omega$-limits) | [`BifurcationInvariant.lean`](Papers/arxiv_1011_6552/BifurcationInvariant.lean) | `fiberCone`, `isClosed_sineBifurcationSet`, `image_psi_sineBifurcationSet`, `subset_sineBifurcationSet_of_image_eq`, `image_skewFiberMap_fiberInvariantLimit`, `tendsto_fiberTrappingSlice`, `mem_sineBifurcationSet_neg_fst_iff`, `mem_sineBifurcationSet_neg_snd_iff`, `omegaLimit_patternCurves_subset_sineBifurcationSet` |
| Sections 3–5 (Intersections, limits, concrete orbits) | [`PatternIntersections.lean`](Papers/arxiv_1011_6552/PatternIntersections.lean) | `isPeriodicPt_of_mem_patternCurves_inter`, `patternCurves_inter_subset_sineBifurcationSet`, `fiberPatternCurves_inter_subset_of_odd_or_even`, `limsup_patternCurves_subset_sineBifurcationSet`, `minimalPeriod_psi_pi_div_two`, `minimalPeriod_psi_three_pi_div_two` |
| Sections 4–5 (Discrepancies & repairs) | [`Errata.lean`](Papers/arxiv_1011_6552/Errata.lean) | `erratum1_line93_counterexample`, `erratum1_line106_counterexample`, `fDisc`, `erratum2_image_ne_fiberInvariantLimit`, `fShift`, `erratum3_mem_fiberPatternCurves_inter`, `erratum3_notMem_fiberInvariantLimit` |

## Verification

- Umbrella target: `Papers.arxiv_1011_6552` (re-exported by [`../arxiv-1011.6552.lean`](Papers/arxiv_1011_6552/)).
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`sorry`-free).
