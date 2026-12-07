# From Uniform Continuity to Absolute Continuity (`arXiv:1011.6471v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Yang and Chenhong Zhu, *From Uniform Continuity to Absolute Continuity* (`arXiv:1011.6471v2`, `math.CA`, 2010).

## Source & Attribution

- **Title**: *From Uniform Continuity to Absolute Continuity*
- **Author(s)**: Kai Yang and Chenhong Zhu
- **Copyright**: Copyright © 2010 Kai Yang, Chenhong Zhu (retained under CC BY 3.0; no separate copyright line appears in the compiled TeX source).
- **Source**: https://arxiv.org/abs/1011.6471 (`arXiv:1011.6471v2`, submitted 2010-11-30, metadata updated 2010-12-06)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-1011.6471.lean` and `Papers/arxiv-1011.6471/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, the main theorem, and the accompanying examples and counterexamples in the compiled preprint (`arXiv:1011.6471v2`) are formalized inside `namespace Papers.arxiv_1011_6471` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or conditional assumptions:

1. **Set-indexed absolute continuity and piecewise convexity (`Defs.lean`)**:
   - `AbsolutelyContinuousOn f s` extends Mathlib's `AbsolutelyContinuousOnInterval f a b` (`uIcc a b`) to arbitrary subsets $s \subseteq \mathbb{R}$ via `AbsolutelyContinuousOnInterval.totalLengthFilter`, agreeing definitionally with `AbsolutelyContinuousOnInterval` on compact intervals (`absolutelyContinuousOn_uIcc_iff`) and characterized equivalently via nonoverlapping open subintervals (`absolutelyContinuousOn_iff_Ioo`, `absolutelyContinuousOn_iff_strictMono`).
   - `IsPiecewiseConvexOn f I` models Definition 1 and its accompanying Remark for arbitrary intervals $I_{a,b} \subseteq \mathbb{R}$ (open, closed, or half-open, with finite or $\pm\infty$ endpoints in `EReal`), together with its strictly increasing real-partition characterization `isPiecewiseConvexOn_Icc_iff` on $[a, b]$.
2. **Secant slope bounds, chord increments, and monotonicity splitting (`ChordSlope.lean`)**:
   - Formalizes $G_\sigma(x) = |f(x + \sigma) - f(x)|$ (`chordAbsDiff`), the secant slope inequalities `(2)` and `(3)` (`chord_slope_le_right_slope_of_concaveOn`, `left_slope_le_chord_slope_of_concaveOn`), Lemma 1 (`monotoneOn_or_antitoneOn_chordAbsDiff` and `forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff`), and the decomposition of any continuous convex or concave function on an interval $J$ into at most two monotone pieces (`exists_split_antitoneOn_monotoneOn_of_convexOn`, `exists_split_monotoneOn_antitoneOn_of_concaveOn`).
3. **Main absolute continuity theorems and square-root applications (`MainTheorem.lean`)**:
   - Formalizes Lemma 2 (`absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn`) and Theorem 1 (`absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn`), together with specializations to `AbsolutelyContinuousOnInterval` on `uIcc a b` and `Icc a b`.
   - Instantiates the main theorem on $f(x) = \sqrt{x}$ over $[0, \infty)$ (`absolutelyContinuousOn_sqrt_Ici`) and $[0, c]$ (`absolutelyContinuousOn_sqrt_Icc`, paired with `not_lipschitzOnWith_sqrt_Icc` for $c > 0$), as well as on the multi-piece non-monotone non-Lipschitz witness $x \mapsto \sqrt{|x|}$ on $[-1, 1]$ (`absolutelyContinuousOnInterval_sqrtAbs`).
4. **Sharpness counterexamples (`Counterexamples.lean`)**:
   - Formalizes $f(x) = x^2 \sin(1/x)$ for $x \neq 0$ with $f(0) = 0$ (`quadSinInv`), proving that it is $3$-Lipschitz and absolutely continuous on $[0, 1]$ (`absolutelyContinuousOn_quadSinInv_Icc`) yet not piecewise convex on $[0, 1]$ (`not_isPiecewiseConvexOn_quadSinInv_Icc`), refuting the converse of Theorem 1.
   - Connects `TauCeti.cantorFunction` to `AbsolutelyContinuousOn` and `IsPiecewiseConvexOn`, confirming that uniform continuity and monotonicity on $[0, 1]$ do not imply absolute continuity (`uniformContinuousOn_cantorFunction_Icc`, `not_absolutelyContinuousOn_cantorFunction_Icc`, `not_isPiecewiseConvexOn_cantorFunction_Icc`).

## Source-to-Module Mapping

| Source item (`From_Uniform_Continuity_to_Absolute_Continuity.tex`) | Module | Primary Lean declarations (in `Papers.arxiv_1011_6471`) |
|:--- |:--- |:--- |
| Intro remarks on Lipschitz and uniform continuity (lines 64–68) | `Papers/arxiv_1011_6471/Defs.lean` | `absolutelyContinuousOn_of_lipschitzOnWith`, `AbsolutelyContinuousOn.uniformContinuousOn` |
| Definition 1 & Remark (lines 72–82) | `Papers/arxiv_1011_6471/Defs.lean` | `IsPiecewiseConvexOn`, `isPiecewiseConvexOn_iff_strictMono`, `isPiecewiseConvexOn_Icc_iff` |
| Theorem 1 (lines 83–86, 194–230) | `Papers/arxiv_1011_6471/MainTheorem.lean` | `absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn`, `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn`, `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc` |
| Remark: $\sqrt{x}$ on $[0, c]$ (lines 90–92, 181–182) | `Papers/arxiv_1011_6471/MainTheorem.lean` | `absolutelyContinuousOn_sqrt_Icc`, `not_lipschitzOnWith_sqrt_Icc`, `absolutelyContinuousOn_sqrt_Ici`, `absolutelyContinuousOnInterval_sqrtAbs` |
| Remark: $x^2 \sin(1/x)$ on $[0, 1]$ (lines 92–94) | `Papers/arxiv_1011_6471/Counterexamples.lean` | `quadSinInv`, `absolutelyContinuousOn_quadSinInv_Icc`, `not_isPiecewiseConvexOn_quadSinInv_Icc`, `exists_absolutelyContinuousOn_and_not_isPiecewiseConvexOn` |
| Remark: Cantor function on $[0, 1]$ (lines 94–96) | `Papers/arxiv_1011_6471/Counterexamples.lean`, `Papers/arxiv_1011_6471/MainTheorem.lean` | `uniformContinuousOn_cantorFunction_Icc`, `not_absolutelyContinuousOn_cantorFunction_Icc`, `not_isPiecewiseConvexOn_cantorFunction_Icc` |
| Lemma 1 & Eqs. (1)–(3) (lines 106–136) | `Papers/arxiv_1011_6471/ChordSlope.lean` | `chordAbsDiff`, `chord_slope_le_right_slope_of_concaveOn`, `left_slope_le_chord_slope_of_concaveOn`, `monotoneOn_or_antitoneOn_chordAbsDiff` |
| Lemma 2 (lines 141–170) | `Papers/arxiv_1011_6471/MainTheorem.lean` | `absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn`, `absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn` |
