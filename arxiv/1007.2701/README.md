# Additional symmetries of constrained CKP and BKP hierarchies (`arXiv:1007.2701v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of all mathematical definitions, lemmas, propositions, theorems, and corollaries in Kelei Tian, Jingsong He, Jipeng Cheng, and Yi Cheng, *Additional symmetries of constrained CKP and BKP hierarchies*, `arXiv:1007.2701v1` (`main.tex`).

## Scope

- **Theorem 4.1, `[Y_k, L]_-`, & Lemmas 3.2/4.2 notes**: Section 4 Theorem 4.1 (`eqs. (4.12)–(4.15)` in `arXiv:1007.2701v1`, `main.tex:848–875`) and the unnumbered `[Y_k, L]_-` expansion (`main.tex:844`) are formalized with the mathematically consistent signs verified in `## Formalization Notes`, together with explicit compiling counterexamples on `(DiffPoly, polyD) = (ℚ[T, E], ∂_T + E ∂_E)`. Lemmas 3.2 and 4.2 (`main.tex:478–502, 760–764`) establish the exact commutant constraints and their sufficiency converses, alongside compiling negative-order commutant counterexamples showing why `Y_k^* = -Y_k` / `Y_k^* ∂ = -∂ Y_k` are not forced without ruling out `L`-commuting terms. Minor notational typos in `main.tex:360, 708, 752, 792` are likewise documented in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/RingTheory/Derivation/PseudoDifferential.lean`: Formal pseudo-differential operator algebra `Derivation.PseudoDiffOperator D` over a commutative `ℚ`-algebra `(A, D)`, including non-negative/negative projections (`posPart`, `negPart`), and differential evaluation `evalDiff`.
- `PaperLib/RingTheory/Derivation/FormalAdjoint.lean`: Formal adjoint anti-automorphism `formalAdjoint`, adjoint differential evaluation, and rank-one commutator identities.
- `PaperLib/RingTheory/Derivation/DressingOperator.lean`: Coefficientwise derivation lifting `mapDerivation` and Neumann dressing inverse `dressingInv` for `S = 1 + S_-`.

### Paper Modules (`namespace Papers.arxiv_1007_2701`)
- `Papers/arxiv-1007.2701.lean`: Root umbrella module importing all paper components.
- `Papers/arxiv_1007_2701/KPHierarchy.lean`: Section 2 background on KP, CKP (`L^* = -L`), BKP (`L^* = -∂ L ∂⁻¹`), and cKP hierarchies (including `rankOneOp`), Sato dressing, Zakharov–Shabat equations, Orlov–Shulman operator `M`, additional symmetry generators `A_{m,l}`, and centerless `W_{1+∞}`, `W^C_{1+∞}`, and `W^B_{1+∞}` commutation relations.
- `Papers/arxiv_1007_2701/ConstrainedOperators.lean`: Shared finite rank-one constrained Lax operator calculus `rankOneLax`, general commutator `[X, L]_-`, unified flow commutativity `[∂_k^*, ∂_{t_{2n+1}}] S = 0`, and unified wave-operator Lie bracket.
- `Papers/arxiv_1007_2701/RankOneFlowPowers.lean`: Unified iterated Lax/adjoint evaluators, boundary-ideal commutation with `intOp`, and inductive `(L^k)_-` power decomposition.
- `Papers/arxiv_1007_2701/ConstrainedFlowCalculus.lean`: Flow-evolution calculus on rank-one constrained Lax operators, Green's identity, and derivation actions on `L^j(f_α)` and `(L^*)^j(g_α)`.
- `Papers/arxiv_1007_2701/ConstrainedCurvature.lean`: Combinatorial index cancellation and unconditional reduced `Y`-curvature identity for `W^{cC}_{1+∞}` and `W^{cB}_{1+∞}`, plus shared dressing-flow helpers.
- `Papers/arxiv_1007_2701/ConstrainedCKPLax.lean`: Section 3 cCKP Lax operator `cckpLax`, Lemma 3.1 (`(L^k)_-`), Lemma 3.2 (commutant constraint & sufficiency converse), correcting operator `cckpYOperator`, and Lemma 3.3 (`Y_k^* = -Y_k`).
- `Papers/arxiv_1007_2701/ConstrainedCKPSymmetries.lean`: Section 3 eq. (3.4), Lemma 3.4, eq. (3.14), Theorem 3.1, Corollary 3.1, Theorem 3.2, and Theorem 3.3 (`W^{cC}_{1+∞}`).
- `Papers/arxiv_1007_2701/ConstrainedBKPLax.lean`: Section 4 cBKP Lax operator `cbkpLax`, Lemma 4.1 (`(L^k)_-`), Lemma 4.2 (commutant constraint & sufficiency converse), correcting operator `cbkpYOperator`, and Lemma 4.3 (`Y_k^* ∂ = -∂ Y_k`).
- `Papers/arxiv_1007_2701/ConstrainedBKPSymmetries.lean`: Section 4 eq. (4.4), Lemma 4.4, `[Y_k, L]_-` identity (amended sign), Theorem 4.1 (amended signs), Remark 4.1, Corollary 4.1, Theorem 4.2, and Theorem 4.3 (`W^{cB}_{1+∞}`).
- `Papers/arxiv_1007_2701/DiffPolyDressing.lean`: Bivariate polynomial differential algebra `(DiffPoly := MvPolynomial (Fin 2) ℚ, polyD := ∂_T + E ∂_E)` with boundary ideal `polyJ = ⟨E⟩`, right/two-sided inverse `polyIntOp`, and triangular Sato dressing `dressedOp L`, plus CKP/BKP Sato dressings (`exists_constLax_ckp_dressing`, `exists_constLax_bkp_dressing`) for `L = ∂ + E ∂⁻¹` over `(DiffPoly, ∂_T)`.
- `Papers/arxiv_1007_2701/ExamplesAndErrata.lean`: Joint non-vacuity witnesses and Theorem 3.1/4.1 instantiations (`cckp_nonvacuity_thm31_inst`, `cbkp_nonvacuity_thm41_inst`) at `m = 1, k = 3` on `(DiffPoly, polyD)`, plus concrete counterexamples for Theorem 4.1 (`eqs. (4.12), (4.14), (4.15)` at `m = 1, k = 1`), `main.tex:844` (`[Y_k, L]_-` at `m = 1, k = 3`), and Lemmas 3.2 and 4.2 (`Y_k = L⁻²` on `L = ∂ + E ∂⁻¹` over `(DiffPoly, ∂_T)`).
- `## Formalization Notes`: Detailed sign discrepancy analysis and formal verification pointers.

## Formalization Notes

Target source: Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng, *Additional symmetries of constrained CKP and BKP hierarchies*, `arXiv:1007.2701v1` (`main.tex`).

### 1. Theorem 4.1 (`main.tex:848–875`, eqs. (4.12), (4.14), and (4.15)): Signs in the additional flows of `q_i`, `q_{i,x}`, and `r_{i,x}`

In Theorem 4.1 of `arXiv:1007.2701v1` (`main.tex:850–858`), the additional symmetry flows on the constrained BKP eigenfunctions `q_i, r_i` and their derivatives `q_{i,x}, r_{i,x}` are printed as:
- eq. (4.12) (`main.tex:851`): `\partial_k^* q_i = k L^{k-1}(q_i) + Y_k(q_i) - (A_{1,k})_+(q_i)`
- eq. (4.13) (`main.tex:852`): `\partial_k^* r_i = k L^{k-1}(r_i) + Y_k(r_i) + (A_{1,k})_+(r_i)`
- eq. (4.14) (`main.tex:853–855`): `\partial_k^* q_{i,x} = -k L^{*(k-1)}(q_{i,x}) - Y_k^*(q_{i,x}) + (A_{1,k})_+^*(q_{i,x})`
- eq. (4.15) (`main.tex:856–858`): `\partial_k^* r_{i,x} = -k L^{*(k-1)}(r_{i,x}) - Y_k^*(r_{i,x}) - (A_{1,k})_+^*(r_{i,x})`

Expanding `\partial_k^* L_- = [(A_{1,k})_+, L]_- + 2 (L^k)_- + [Y_k, L]_-` with the rank-one commutator `[K, f \partial^{-1} g]_- = K(f) \partial^{-1} g - f \partial^{-1} K^*(g)` against `L_- = \sum_{i=1}^m (q_i \partial^{-1} r_{i,x} - r_i \partial^{-1} q_{i,x})` and matching `\partial_k^* L_-` against eq. (4.5) (`main.tex:717–722`):
$$(\partial_k^* L)_- = \sum_{i=1}^m \bigl((\partial_k^* q_i)\partial^{-1} r_{i,x} - (\partial_k^* r_i)\partial^{-1} q_{i,x} + q_i \partial^{-1}(\partial_k^* r_{i,x}) - r_i \partial^{-1}(\partial_k^* q_{i,x})\bigr)$$
shows that three signs in eqs. (4.12), (4.14), and (4.15) are inconsistent with eq. (4.5) and with the differentiation relation `\partial_k^*(q_{i,x}) = (\partial_k^* q_i)_x` noted in Remark 4.1 (`main.tex:879–882`):

1. In eq. (4.12) (`main.tex:851`), the coefficient of `\partial^{-1} r_{i,x}` has `+(A_{1,k})_+(q_i)`, not `-(A_{1,k})_+(q_i)`.
2. In eq. (4.14) (`main.tex:854`), matching the term `-r_i \partial^{-1}(\partial_k^* q_{i,x})` requires negating the entire right-hand side of `main.tex:870`, giving
   $$\partial_k^* q_{i,x} = k (L^*)^{k-1}(q_{i,x}) - Y_k^*(q_{i,x}) - (A_{1,k})_+^*(q_{i,x}).$$
3. In eq. (4.15) (`main.tex:857`), the sign on `k (L^*)^{k-1}(r_{i,x})` is `+` rather than `-`, giving
   $$\partial_k^* r_{i,x} = k (L^*)^{k-1}(r_{i,x}) - Y_k^*(r_{i,x}) - (A_{1,k})_+^*(r_{i,x}).$$

Under the BKP reductions `(L^*)^j(f_x) = (-1)^j (L^j f)_x` (with `k - 1` even), `Y_k^* \partial = -\partial Y_k`, and `(A_{1,k})_+^* \partial = -\partial (A_{1,k})_+`, these amended formulas satisfy `\partial_k^* q_{i,x} = D(\partial_k^* q_i)` and `\partial_k^* r_{i,x} = D(\partial_k^* r_i)` identically.

### Formal Repair & Compiling Counterexamples

- Amended Theorem 4.1 and Remark 4.1: `Papers.arxiv_1007_2701.cbkp_addSymm_eigenfunctions`, `Papers.arxiv_1007_2701.cbkp_addSymm_eigenfunctions_of_dressing`, and `Papers.arxiv_1007_2701.cbkp_addSymm_deriv_compat` in `Papers/arxiv_1007_2701/ConstrainedBKPSymmetries.lean`.
- Compiling counterexamples on the bivariate polynomial differential algebra `(DiffPoly, polyD) = (ℚ[T, E], ∂_T + E ∂_E)` (defined in `Papers/arxiv_1007_2701/DiffPolyDressing.lean`, with boundary ideal `polyJ = Ideal.span {E}`, two-sided inverse `polyIntOp` on `polyJ`, Sato dressing `Sb = dressedOp Lb`, Orlov–Shulman operator `M_b = S_b T S_b⁻¹`) at `m = 1`, `k = 1`, `q_0 = E`, `r_0 = T E`, `A_{1,1} = M_b L_b + L_b M_b` (`(A_{1,1})_+ = 2 T ∂`), `Y_1 = 0` (`Papers/arxiv_1007_2701/ExamplesAndErrata.lean`):
  - `Papers.arxiv_1007_2701.cbkp_erratum_bracket_eval` decomposes `[(A_{1,1})_+, L_b]_- + 2 (L_b)_-` explicitly into its four rank-one terms;
  - `Papers.arxiv_1007_2701.erratum_thm41_eq412_counterexample` proves that the true coefficient of `\partial^{-1} r_{0,x}` (`q_0 + (A_{1,1})_+(q_0)`) is `E + 2 T E`, whereas printed eq. (4.12) (`q_0 - (A_{1,1})_+(q_0)`) yields `E - 2 T E ≠ E + 2 T E`;
  - `Papers.arxiv_1007_2701.erratum_thm41_eq414_counterexample` proves that the true coefficient of `-r_0 \partial^{-1}` (`q_{0,x} - (A_{1,1})_+^*(q_{0,x})`) is `3 E + 2 T E = D(q_0 + (A_{1,1})_+(q_0))`, whereas printed eq. (4.14) (`-q_{0,x} + (A_{1,1})_+^*(q_{0,x})`) yields `-(3 E + 2 T E) ≠ 3 E + 2 T E`;
  - `Papers.arxiv_1007_2701.erratum_thm41_eq415_counterexample` proves that the true coefficient of `q_0 \partial^{-1}` (`r_{0,x} - (A_{1,1})_+^*(r_{0,x})`) is `3 E + 7 T E + 2 T^2 E = D(r_0 + (A_{1,1})_+(r_0))`, whereas printed eq. (4.15) (`-r_{0,x} - (A_{1,1})_+^*(r_{0,x})`) yields `E + 5 T E + 2 T^2 E ≠ 3 E + 7 T E + 2 T^2 E`.

### 2. Unnumbered `[Y_k, L]_-` Display (`main.tex:834–844`, specifically `main.tex:844`): Stray Outer Minus Sign

In `main.tex:834–844` (immediately following Lemma 4.4), the unnumbered expansion of `[Y_k, L]_-` prints its final term (`main.tex:844`) as:
$$-\sum_{i=1}^m \bigl(-q_i \partial^{-1} Y_k^*(r_{i,x}) + r_i \partial^{-1} Y_k^*(q_{i,x})\bigr).$$
However, applying Lemma 4.4 (`main.tex:827–828`) with `[Y_k, f \partial^{-1} g]_- = Y_k(f)\partial^{-1} g - f\partial^{-1} Y_k^*(g)` to the cBKP rank-one terms `q_i \partial^{-1} r_{i,x} - r_i \partial^{-1} q_{i,x}` gives:
$$\sum_{i=1}^m \bigl(-q_i \partial^{-1} Y_k^*(r_{i,x}) + r_i \partial^{-1} Y_k^*(q_{i,x})\bigr)$$
with a `+` outer sign (matching `main.tex:869–870` in the proof of Theorem 4.1).

- **Amended identity**: `Papers.arxiv_1007_2701.comm_cbkpYOperator_cbkpLax_negPart` in `Papers/arxiv_1007_2701/ConstrainedBKPSymmetries.lean`.
- **Compiling counterexample**: `Papers.arxiv_1007_2701.erratum_main844_yk_comm_counterexample` in `Papers/arxiv_1007_2701/ExamplesAndErrata.lean` proves on `(DiffPoly, polyD)` at `m = 1`, `k = 3`, `q_0 = E`, `r_0 = T E` that the `Y_3^*` tail `yTail = q_0 \partial^{-1}(-Y_3^*(r_{0,x})) - r_0 \partial^{-1}(-Y_3^*(q_{0,x}))` has nonzero coefficient `-1/2` on `T^0 E^4 \partial^{-1}`, so `yTail ≠ -yTail` and `negPart (Y_3 L - L Y_3)` differs from the printed `main.tex:844` expression.

### 3. Lemmas 3.2 and 4.2 (`main.tex:478–502, 760–764`): Commutant vs Adjoint Constraint

In Lemma 3.2 (`main.tex:478–502`) and Lemma 4.2 (`main.tex:760–764`), comparing the two expressions for `\partial_k^* L^*` forces only the commutant equations `[-L, Y_k^* + Y_k] = 0` (cCKP) and `L^*(Y_k^* \partial + \partial Y_k) + (Y_k^* \partial + \partial Y_k) L = 0` (cBKP), not `Y_k^* = -Y_k` or `Y_k^* = -\partial Y_k \partial^{-1}` unconditionally: any nonzero negative-order operator in the commutant of `L` with the opposite symmetry (such as `L^{-2}`) shifts `Y_k` without affecting `\partial_k^* L`.

- **Exact algebraic statements & sufficiency converses**: `cckpYOperator_constraint_of_flow` and `cckpYOperator_flow_preserves_reduction_of_skewAdjoint` (`Papers/arxiv_1007_2701/ConstrainedCKPLax.lean`); `cbkpYOperator_constraint_of_flow` and `cbkpYOperator_flow_preserves_reduction_of_bkpAdjoint` (`Papers/arxiv_1007_2701/ConstrainedBKPLax.lean`).
- **Compiling counterexamples**:
  - `Papers.arxiv_1007_2701.erratum_lemma32_ckp_counterexample` (`Papers/arxiv_1007_2701/ExamplesAndErrata.lean`) shows on `(DiffPoly, ∂_T) = (ℚ[T, E], ∂_T)` (with `T = polyT` and `∂_T`-constant parameter `E = polyE`) and `L = ∂ + E ∂⁻¹ = cckpLax ∂_T ![(1 / 2 : ℚ) • polyE] ![1] ≠ ∂`, with a genuine CKP Sato dressing `S` (`S_+ = 1`, `S ∂ S⁻¹ = L`, `S^* = S⁻¹`), `M = orlovShulmanM S (ofCoeff ∂_T polyT)` (`[L, M] = 1`, `M^* = M`), nonzero `A_{1,1} = ckpGenerator L M 1 1` (`[A_{1,1}, L] = -2 L`, `A_{1,1}^* = -A_{1,1}`), `Y_k = L^{-2}` (`posPart Y_k = 0`, `Y_k ≠ 0`), and the commuting coefficientwise derivation `δ_k^* = mapDerivation (4 E ∂_E)` (`δ_k^* ∂ = 0`, commuting with `posPart` and `formalAdjoint`, `δ_k^* L ≠ 0`), that all reduction-preservation hypotheses and `[-L, Y_k^* + Y_k] = 0` hold while `Y_k^* ≠ -Y_k`.
  - `Papers.arxiv_1007_2701.erratum_lemma42_bkp_counterexample` (`Papers/arxiv_1007_2701/ExamplesAndErrata.lean`) shows on `(DiffPoly, ∂_T) = (ℚ[T, E], ∂_T)` and `L = ∂ + E ∂⁻¹ = cbkpLax ∂_T ![polyE] ![polyT] ≠ ∂`, with a genuine BKP Sato dressing `S` (`S_+ = 1`, `S ∂ S⁻¹ = L`, `S^* = ∂ S⁻¹ ∂⁻¹`), `M = orlovShulmanM S (ofCoeff ∂_T polyT)` (`[L, M] = 1`, `M^* = ∂ L⁻¹ M L ∂⁻¹`), nonzero `A_{1,1} = bkpGenerator L M 1 1` (`[A_{1,1}, L] = -2 L`, `A_{1,1}^* ∂ = -∂ A_{1,1}`, `(A_{1,1})_-^* ∂ = -∂ (A_{1,1})_-`), `Y_k = L^{-2}` (`posPart Y_k = 0`, `Y_k ≠ 0`), and the commuting coefficientwise derivation `δ_k^* = mapDerivation (4 E ∂_E)` (`δ_k^* ∂ = 0`, commuting with `posPart` and `formalAdjoint`, `δ_k^* L ≠ 0`), that all reduction-preservation hypotheses and `L^*(Y_k^* \partial + \partial Y_k) + (Y_k^* \partial + \partial Y_k) L = 0` hold while `Y_k^* \partial ≠ -\partial Y_k`.

### 4. Minor Notational Typos (`main.tex:360, 708, 752, 792`)

- In `main.tex:360` (Section 2 cKP background), the exponent in `\sum_{i=1}^m \Phi_i \partial^{-i} \Psi_i` is printed `\partial^{-i}` rather than `\partial^{-1}` (`[aratyn1997]`; eq. (2.27) at `main.tex:374–375` uses `\partial^{-1}`). The formalization defines `ckpLax` with `\partial^{-1}`.
- In `main.tex:708` and `main.tex:752`, the indices in the displayed definition of `A_{1,k}` for BKP are written with `M^m L^l - (-1)^l L^{l-1} M^m L` (copied from eq. (2.23) at `main.tex:344`) rather than `M L^k - (-1)^k L^{k-1} M L` (`m = 1`, `l = k`). Similarly, `main.tex:792` has a stray sign inside `(-L^*)^{k-2-j}` in the intermediate line of Lemma 4.3 (while the next line and final conclusion eq. (4.11) at `main.tex:780` are unaffected and correct). The formalization uses `A_{1,k} = M L^k - (-1)^k L^{k-1} M L` consistently across Section 4.

## Source & Attribution

- **Title**: *Additional symmetries of constrained CKP and BKP hierarchies*
- **Author(s)**: Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng
- **Copyright**: Copyright © 2010 Kelei Tian, Jingsong He, Jipeng Cheng, Yi Cheng (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1007.2701 (`arXiv:1007.2701v1`); DOI: https://doi.org/10.1007/s11425-010-4076-6; arXiv nlin.SI (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README (see [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
