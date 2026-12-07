# Formalization of *The Diophantine equation $x^4\pm y^4=iz^2$ in Gaussian integers* (`arXiv:1005.1528v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Filip Najman's paper *The Diophantine equation
$x^4 \pm y^4 = i z^2$ in Gaussian integers* (`arXiv:1005.1528v1`, *Amer. Math. Monthly* 117 (2010),
637–641).

## Formalization Notes

All theorem statements in Filip Najman's *The Diophantine equation $x^4 \pm y^4 = i z^2$ in
Gaussian integers* (`main.tex`, `arXiv:1005.1528v1`) — namely the
Extended Lutz–Nagell Theorem, Theorem 1(i)–(ii), Theorem 2, and the Section 3 Remark over
$\mathbb{Q}(i)$ — hold as stated.

One minor sign typo occurs in an intermediate proof substitution in Section 2 (`main.tex`, lines 72
and 82).

---

### 1. Sign of $b = -i r$ in the Variable Change (`main.tex` lines 72 and 82, `arXiv:1005.1528v1`)

#### Source location and statement

In `main.tex` (`arXiv:1005.1528v1`), Section 2:

- **Line 72** (proof of Theorem 1(i)): from $r = s^2$, $r^2 - 1 = i t^2$, and $i(s t)^2 = r^3 - r$,
  the text sets $a = s t$, $b = -i r$ and divides by $i$ to state $E : a^2 = b^3 + b$.
- **Line 82** (proof of Theorem 1(ii)): from $r = s^2$, $r^2 + 1 = i t^2$, and $i(s t)^2 = r^3 + r$,
  the text sets $a = s t$, $b = -i r$ and divides by $i$ to state $E : a^2 = b^3 - b$.

#### Note

With $b = -i r$, one has $r = i b$ (since $(-i)(i b) = b$). Substituting $r = i b$ into
$r^3 \mp r = i a^2$ gives
$$
(i b)^3 \mp i b = -i b^3 \mp i b = -i (b^3 \pm b) = i a^2,
$$
so dividing by $i$ produces $a^2 = -(b^3 \pm b)$ rather than $a^2 = b^3 \pm b$.

- For line 82 ($x^4 + y^4 = i z^2$), evaluating at the concrete primitive nontrivial Gaussian-integer
  solution $(x, y, z) = (1, 1, i(1 + i))$ gives $s = 1$, $t = i(1 + i) = -1 + i$, $r = 1$,
  $a = -1 + i$, and $b = -i r = -i$, for which
  $$
  a^2 = (-1 + i)^2 = -2 i \neq 2 i = (-i)^3 - (-i) = b^3 - b,
  $$
  whereas $a^2 = -(b^3 - b)$ holds.
- Replacing the intermediate definition $b = -i r$ by $b = i r$ gives $r = -i b$, whence
  $r^3 \mp r = (-i b)^3 \mp (-i b) = i(b^3 \pm b) = i a^2$ and therefore $a^2 = b^3 \pm b$ as used in
  both curves $E_+$ and $E_-$. Under $b = i r$, the condition $b = \pm 1$ on line 82 corresponds to
  $r = \mp i \in \{\pm i\}$, which leaves the remainder of the proof unchanged. (In line 72,
  every $\mathbb{Q}(i)$-solution to $i a^2 = r^3 - r$ has $a = 0$, so $b = -i r$ happens to satisfy
  $a^2 = b^3 + b = 0$ on $\mathbb{Q}(i)$-points even though the algebraic identity gives
  $a^2 = -(b^3 + b)$ in general.)

#### Lean counterexample and amended statements

In `Papers/arxiv_1005_1528/DiophantineEquations.lean`:

- `erratum_line82_counterexample` constructs the genuine Gaussian-integer primitive nontrivial
  solution `(x, y, z) = (1, 1, iGauss * (1 + iGauss))` to `x ^ 4 + y ^ 4 = iGauss * z ^ 2` and
  proves that under `b = -iQi * r`, `a ^ 2 ≠ b ^ 3 - b` while `a ^ 2 = -(b ^ 3 - b)`.
- `erratum_variable_change_neg_sign_plus` and `erratum_variable_change_neg_sign_minus` verify the
  exact identities `iQi * a ^ 2 = r ^ 3 ∓ r ↔ a ^ 2 = -(b ^ 3 ± b)` for `b = -iQi * r`.
- `erratum_variable_change_repair_plus` and `erratum_variable_change_repair_minus` prove the
  repaired equivalences `iQi * a ^ 2 = r ^ 3 ∓ r ↔ a ^ 2 = b ^ 3 ± b` under `b = iQi * r`, which is
  the substitution used in `fermat_sub_eq_i_mul_sq_qi` and `nontrivial_sol_add_ratios`.

## Source & Attribution

- **Title**: *The Diophantine equation $x^4\pm y^4=iz^2$ in Gaussian integers*
- **Author(s)**: Filip Najman
- **Copyright**: Copyright © 2010 Filip Najman (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.1528 (`arXiv:1005.1528v1`); Amer. Math. Monthly 117 (2010), 637-641
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorem statements of `main.tex` (`arXiv:1005.1528v1`) are
formalized **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no additional axioms or external computer-algebra dependencies:

- In the source paper, the Mordell–Weil ranks $\mathrm{rank}\, E_+(\mathbb{Q}(i)) = 0$ and
  $\mathrm{rank}\, E_-(\mathbb{Q}(i)) = 0$ for $E_+ : y^2 = x^3 + x$ and $E_- : y^2 = x^3 - x$ are
  cited from a PARI/gp computation. Here both rank-`0` results and the full point classifications
  ($E_+(\mathbb{Q}(i)) \simeq \mathbb{Z}_2 \oplus \mathbb{Z}_2$ and
  $E_-(\mathbb{Q}(i)) \simeq \mathbb{Z}_2 \oplus \mathbb{Z}_4$) are proved completely in Lean via
  Fermat's infinite descent over $\mathbb{Q}$ and complex-conjugation / CM descent over
  $\mathbb{Q}(i)$.
- All theorem statements in `main.tex` hold without modification; a minor sign discrepancy in an
  intermediate variable change in the proofs of Theorem 1(i)–(ii) (`main.tex` lines 72 and 82) is
  documented with a compiling counterexample and repair in
  `## Formalization Notes`.

## Module Structure and Source Correspondence

| Module | Source Section / Title | Key Declarations |
|:--- |:--- |:--- |
| [`Definitions.lean`](Papers/arxiv_1005_1528/Definitions.lean) | Sections 1–2 (Definition 1) | `Qi`, `iGauss`, `iQi`, `qiConj`, `gaussianInt_isUnit_iff`, `IsTrivialSolution`, `curvePlus`, `curveMinus` |
| [`ExtendedLutzNagell.lean`](Papers/arxiv_1005_1528/ExtendedLutzNagell.lean) | Section 1 (Extended Lutz–Nagell Theorem) | `squarefree_natCast_gaussianInt_of_prime_ne_two`, `isInteger_shortCurve_of_isOfFinAddOrder`, `extended_lutz_nagell` |
| [`CurvesRankAndTorsion.lean`](Papers/arxiv_1005_1528/CurvesRankAndTorsion.lean) | Sections 2–3 (rank `0` and torsion of $E_\pm(\mathbb{Q}(i))$) | `not_fermat_sub_42`, `two_nsmul_eq_zero_curvePlus_rat`, `two_nsmul_eq_zero_curveMinus_rat`, `four_nsmul_eq_zero_curvePlus`, `four_nsmul_eq_zero_curveMinus`, `rank_int_curvePlus_eq_zero`, `rank_int_curveMinus_eq_zero`, `curvePlus_point_eq_cases`, `curvePlusPointAddEquiv`, `curveMinus_point_eq_cases`, `curveMinusPointAddEquiv` |
| [`DiophantineEquations.lean`](Papers/arxiv_1005_1528/DiophantineEquations.lean) | Section 2 (Theorem 1(i)–(ii)), Section 3 (Theorem 2, Remark) | `not_isSquare_iQi`, `not_isSquare_neg_iQi`, `fermat_sub_eq_i_mul_sq`, `fermat_sub_eq_i_mul_sq_qi`, `fermat_add_eq_i_mul_sq_coprime_iff`, `fermat_add_eq_i_mul_sq_iff`, `fermat_add_eq_i_mul_sq_qi_iff`, `fermat_add_eq_i_mul_sq_qi_param_iff`, `fermat_add_eq_sq`, `fermat_sub_eq_sq`, `fermat_add_eq_sq_qi`, `fermat_sub_eq_sq_qi` |
| [`../arxiv-1005.1528.lean`](Papers/arxiv_1005_1528/) | Full paper umbrella | Re-exports all four modules |
