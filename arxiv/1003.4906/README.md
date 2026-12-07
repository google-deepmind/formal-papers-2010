# Formalization of *The order of complex numbers* (`arXiv:1003.4906v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies in Sun Daochun, Gu Zhendong, Liu Weiqun, and Yue Chao, *The order of complex numbers* (`arXiv:1003.4906v1`, `main.tex`) were identified during formalization and repaired with explicit counterexamples, followed by documentation of the non-degeneracy and domain hypotheses made explicit in Lean.

### 1. Reversed inequality when clearing the denominator in Example 2 (`main.tex`, line 282)

- **Compiled statement**: For $Z = z_1 + z_2 i \neq 0$ and $A = a_1 + a_2 i$, Example 2 derives the image of $\mathscr{B} = \{Z \in \mathbb{C} : Z \ge A\}$ under inversion $Z \mapsto 1/Z$ by clearing the positive denominator $z_1^2 + z_2^2$ in
  $$\left(\frac{z_1}{z_1^2 + z_2^2} > a_1\right) \cup \left[\left(\frac{z_1}{z_1^2 + z_2^2} = a_1\right) \cap \left(-\frac{z_2}{z_1^2 + z_2^2} \ge a_2\right)\right],$$
  writing the first disjunct as $a_1 z_1^2 + a_1 z_2^2 > z_1$.
- **Note**: Because $z_1^2 + z_2^2 > 0$ for $Z \neq 0$, multiplying $\frac{z_1}{z_1^2 + z_2^2} > a_1$ by $z_1^2 + z_2^2$ gives $z_1 > a_1(z_1^2 + z_2^2)$, i.e., $a_1 z_1^2 + a_1 z_2^2 < z_1$ (which represents the interior of the disc centered at $\frac{1}{2a_1}$ of radius $\frac{1}{2a_1}$ under the implicit assumption $a_1 = \operatorname{Re}(A) > 0$), rather than $a_1 z_1^2 + a_1 z_2^2 > z_1$.
- **Counterexample and formalization**: Taking $A = 1$ ($a_1 = 1, a_2 = 0$) and $Z = 1/2$ ($z_1 = 1/2, z_2 = 0$), we have $1/Z = 2 \ge 1$, so $Z \in (1/\mathscr{B}) \setminus \{0\}$, whereas $a_1 z_1^2 + a_1 z_2^2 = 1/4 < 1/2 = z_1$ (`Papers.arxiv_1003_4906.example2_source_counterexample` in [`SetOperations.lean`](Papers/arxiv_1003_4906/SetOperations.lean)). The corrected inversion characterization is proved in `Papers.arxiv_1003_4906.invSet_halfPlane_sdiff_zero`, and the open-disc formula under `0 < A.re` is proved in `Papers.arxiv_1003_4906.invSet_halfPlane_open_part_eq_ball`.

### 2. Misprinted constant in the second half-plane of Section 4, Problem 2 (`main.tex`, lines 366 and 369)

- **Compiled statement**: For the system of two linear inequalities $A Z - B \ge 0$ and $C Z - D \ge 0$ with $A = r e^{i\theta}$ and $C = u e^{i\phi}$ ($r, u \ge 0$ in `main.tex`), Problem 2 writes the solution sets of the individual inequalities as $e^{-i\theta}\mathscr{D}(B/r)$ and $e^{-i\phi}\mathscr{D}(B/u)$, and concludes
  $$\mathscr{S} = [e^{-i\theta}\mathscr{D}(B/r)] \cap [e^{-i\phi}\mathscr{D}(B/u)].$$
- **Note**: The second inequality $C Z - D \ge 0$ has constant term $D$ rather than $B$, so its solution set is $e^{-i\phi}\mathscr{D}(D/u)$ (by Problem 1), giving $\mathscr{S} = [e^{-i\theta}\mathscr{D}(B/r)] \cap [e^{-i\phi}\mathscr{D}(D/u)]$. In addition, dividing by $r$ and $u$ in $B/r$ and $D/u$ requires $r > 0$ and $u > 0$ rather than $r, u \ge 0$.
- **Counterexample and formalization**: Taking $A = 1$, $B = 0$, $C = 1$, $D = 1$ ($r = u = 1$, $\theta = \phi = 0$), the point $Z = 0$ satisfies $A Z - B = 0 \ge 0$ and belongs to $[e^{-i\cdot 0}\mathscr{D}(0/1)] \cap [e^{-i\cdot 0}\mathscr{D}(0/1)]$, but fails $C Z - D = -1 \ge 0$ (`Papers.arxiv_1003_4906.problem2_source_counterexample` in [`Inequalities.lean`](Papers/arxiv_1003_4906/Inequalities.lean)). The corrected formula under `0 < r` and `0 < u` is proved in `Papers.arxiv_1003_4906.solSet_linear_system`.

### Non-degeneracy and domain clarifications

- **Nonzero divisor in dilation sets (`Section 3, Theorem 7`)**: Although Definition 3 writes $r \ge 0$, Theorem 7 writes $rW \in \mathscr{B} \Leftrightarrow W \in \mathscr{B}/r$ without stating $r \neq 0$. Because Lean's division maps $z / 0$ to $0$, `Papers.arxiv_1003_4906.smul_mem_iff_mem_divSet` explicitly assumes `r ≠ 0` (and `Papers.arxiv_1003_4906.smul_mem_iff_mem_divSet_of_pos` assumes `0 < r`), while `Papers.arxiv_1003_4906.dilSet` accepts arbitrary `r : ℝ`.
- **Positive real part for the inverted open disc (`Section 3, Example 2`)**: In addition to excluding `0` (`\ {0}`, corresponding to $Z \neq 0$), `Papers.arxiv_1003_4906.invSet_halfPlane_open_part_eq_ball` adds the explicit hypothesis `0 < A.re` ($a_1 > 0$), which is needed for $\frac{1}{2a_1}$ to be a positive disc radius.
- **Tightening `r ≥ 0` to `r > 0` (and `u > 0`) in linear inequalities (`Section 4, Problems 1–2`)**: In `main.tex`, Problem 1 states $A = re^{i\theta}$ ($r \ge 0$) and Problem 2 states $A = re^{i\theta}, C = ue^{i\phi}$ ($r, u \ge 0$), even though both solutions divide by $r$ and $u$ (`B/r` and `D/u`) and fail when $r = 0$ or $u = 0$ (where $0 \cdot Z - B \ge 0$ reduces to the constant test $-B \ge 0$ with solution set $\mathbb{C}$ or $\emptyset$ rather than a rotated half-plane). `Papers.arxiv_1003_4906.solSet_linear` and `Papers.arxiv_1003_4906.solSet_linear_system` tighten these hypotheses to `0 < r` and `0 < u`.
- **Pole exclusion in linear fractional inequalities (`Section 4, Problem 3`)**: At $z = -C$, the denominator $z + C$ of $(A z + B)/(z + C)$ vanishes (and under Lean's total division `(A * (-C) + B) / 0 = 0`, the point `-C` could spuriously satisfy `0 ≥ᶜ D`). `Papers.arxiv_1003_4906.solSet_linear_fractional` explicitly removes the pole `{-C}` (`z ≠ -C`) from both sides of the solution-set equality and expresses $B - A C \neq 0$ via `0 < r` in $B - A C = r e^{i\theta}$.

## Source & Attribution

- **Title**: *The order of complex numbers*
- **Author(s)**: Sun Daochun, Gu Zhendong, Liu Weiqun, Yue Chao
- **Copyright**: Copyright © 2010 Sun Daochun, Gu Zhendong, Liu Weiqun, Yue Chao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1003.4906 (`arXiv:1003.4906v1`); arXiv math.GM (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Sun Daochun, Gu Zhendong, Liu Weiqun, and Yue Chao, *The order of complex numbers* (`arXiv:1003.4906v1`, `main.tex`). All definitions, properties, theorems, geometric examples, and inequality solutions are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_1003_4906.lean`](Papers/arxiv_1003_4906/): Root module re-exporting the formalization.
- [`Papers/arxiv_1003_4906/LexOrder.lean`](Papers/arxiv_1003_4906/LexOrder.lean) (Section 2):
  - `cle`, `cge`, `clt`: lexicographic weak and strict ordering on `ℂ` comparing real parts first and imaginary parts second (Definition 1).
  - `cle_refl`, `cge_and_cle_iff_eq`, `cle_trans`, `cle_or_cge`: reflexivity, antisymmetry, transitivity, and totality (Properties 1–3).
  - `toLexProd`, `ofReal_cle_ofReal_iff`: order-preserving correspondence with `Lex (ℝ × ℝ)` and extension of the usual order on `ℝ`.
  - `cle_add_iff_right`, `cle_add_iff_left`, `add_cle_iff_cle_sub`, `cle_add_cle`, `cle_iff_smul_cle_of_pos`, `cle_iff_smul_cge_of_neg`, `cle_iff_neg_cge`: additive and real-scalar compatibility (Theorems 1–5).
- [`Papers/arxiv_1003_4906/SetOperations.lean`](Papers/arxiv_1003_4906/SetOperations.lean) (Section 3 & Definition 8):
  - `halfPlane`, `halfPlane_re_partition`: the lexicographic half-plane $\mathscr{D}(A) = \{z \in \mathbb{C} : z \ge A\}$ (Definition 8).
  - `rotSet`, `mul_exp_mem_iff_mem_rotSet_neg`, `rotSet_halfPlane`: rotation set $e^{i\theta}\mathscr{B}$, geometric invariance properties, membership equivalence, and rotated half-plane (Definition 2, Remark 1, Theorem 6, Example 1).
  - `dilSet`, `divSet`, `smul_mem_iff_mem_divSet`: dilation set $r\mathscr{B}$ and scaled set $\mathscr{B}/r$ (Definition 3, Remark 2, Theorem 7).
  - `transSet`, `subSet`, `add_mem_iff_mem_subSet`: translation sets $\mathscr{B} + A$ and $\mathscr{B} - A$ (Definition 4, Remark 3, Theorem 8).
  - `invSet`, `inv_mem_iff_mem_invSet`, `invSet_halfPlane_sdiff_zero`, `invSet_halfPlane_open_part_eq_ball`: inversion set $1/\mathscr{B}$, unit-circle reflection, membership equivalence, and inverted half-plane (Definition 5, Remark 4, Theorem 9, Example 2).
  - `sqrtSet`, `sq_mem_iff_mem_sqrtSet`, `sqrtSet_halfPlane`: radication set $\mathscr{B}^{1/2}$, membership equivalence, and hyperbolic radication domain (Definition 6, Theorem 10, Example 3).
- [`Papers/arxiv_1003_4906/Inequalities.lean`](Papers/arxiv_1003_4906/Inequalities.lean) (Section 4):
  - `solSet`, `halfPlane_eq_solSet`: solution set $\{z \in \mathbb{C} : f(z) \ge g(z)\}$ (Definitions 7 and 8).
  - `solSet_linear`: linear inequality $A z - B \ge 0$ for $A = r e^{i\theta}$, $r > 0$ (Problem 1).
  - `solSet_linear_system`: system of two linear inequalities $A z - B \ge 0$, $C z - D \ge 0$ for $A = r e^{i\theta}$, $C = u e^{i\phi}$, $r, u > 0$ (Problem 2).
  - `solSet_linear_fractional`: linear fractional inequality $(A z + B)/(z + C) \ge D$ away from the pole $z = -C$ for $B - A C = r e^{i\theta}$, $r > 0$ (Problem 3).
  - `solSet_quadratic`: quadratic inequality $A z^2 + B z + C \ge 0$ for $A = r e^{i\theta}$, $r > 0$ (Problem 4).
- `## Formalization Notes`: Notes on two source-statement discrepancies in `arXiv:1003.4906v1` (with formal counterexamples and repairs) and the implicit non-degeneracy and domain assumptions clarified in Lean.
