# Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shouxin Chen and Long Pei, *"Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory"* (`arXiv:1003.1441v1`).

## Formalization Notes

The following statement discrepancies in `main.tex` (`arXiv:1003.1441v1`) were identified during formalization, each paired with a compiling counterexample on the paper's genuine objects in `Papers/arxiv_1003_1441/MainTheorem.lean` and the corresponding amended Lean statement:

1. **Equation `(2.6)` (`main.tex`, line 280 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: `(2.6)` writes $\Psi = \pm \frac{g^2}{16\pi^2} \int_{S^4} \mathrm{Tr}\,\phi F_2$.
   - **Note**: By `(2.5)`, the topological surface term equals $\frac{16\pi^2}{g^2} H_0 \Psi$, so solving for $\Psi$ requires $H_0$ in the denominator ($\pm \frac{g^2}{16\pi^2 H_0}$); additionally, $F_2$ is a typographical misprint for $F^2$ ($F \wedge F$, cf. line 277 $\mathrm{Tr}\,\phi F^2$).
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_2_6_missing_H0` (`Papers/arxiv_1003_1441/MainTheorem.lean`) evaluates the surface integral with the printed prefactor $\frac{g^2}{16\pi^2}$ (omitting $1 / H_0$) on the genuine soliton `(monopoleK 2 3, monopoleU 2 3)` at `(g, H₀) = (2, 3)` and proves convergence to `3` rather than `1` as $R \to \infty$, while `Papers.arxiv_1003_1441.topologicalChargeSphere` and `Papers.arxiv_1003_1441.tendsto_topologicalChargeSphere_atTop` (`Papers/arxiv_1003_1441/EnergyAndCharge.lean`) include $H_0$ in the denominator and prove $\lim_{R \to \infty} \Psi(R) = 1$.

2. **Equation `(3.1)` (`main.tex`, lines 369–370 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: `(3.1)` prints $\frac{d((1 - K^2)/(\tau^2 K))}{d\tau}\frac{dK}{d\tau} + \frac{1 - K^2}{\tau^4} = 0$.
   - **Note**: Eliminating $U$ between the two equations of `(2.12)` via $U = -\frac{1 - K^2}{\tau^2 K}\frac{dK}{d\tau}$ and $\frac{dU}{d\tau} = \frac{(1 - K^2)^2}{\tau^4}$ keeps $\frac{dK}{d\tau}$ inside the $\tau$-derivative and retains the square on $(1 - K^2)^2$, yielding $\frac{d}{d\tau}\left(\frac{1 - K^2}{\tau^2 K}\frac{dK}{d\tau}\right) + \frac{(1 - K^2)^2}{\tau^4} = 0$ (which is equivalent to `(3.2)`).
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_3_1_combined_eq` (`Papers/arxiv_1003_1441/MainTheorem.lean`) proves that the genuine radial profile `Kτ τ = monopoleK 2 3 (τ / monopoleScale 2 3)` satisfies the repaired combined equation `IsCombinedRadialEq Kτ`, whereas the printed left-hand side diverges to $-\infty$ as $\tau \to \infty$ and is nonzero at some $\tau > 0$. The repaired predicate `IsCombinedRadialEq` and its equivalences `isCombinedRadialEq_of_isMonopoleBVP` and `isCombinedRadialEq_iff_isSqEq` are proved in `Papers/arxiv_1003_1441/UniquenessAndSlope.lean`.

3. **Equations `(3.4)` and `(3.7)` (`main.tex`, lines 394 and 410 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: Under $f = e^G$, `(3.4)` prints $f' = e^G G$ (omitting the prime on $G'$), and `(3.7)` prints $(G - e^G)' - 3(G - e^G) + 2(1 - e^G)^2 = 0$ (omitting the second derivative on the first term and the first derivative on the second term).
   - **Note**: Differentiation of $f = e^G$ gives $f' = e^G G'$, and rewriting `(3.5)` in terms of $V = G - e^G$ gives $V'' - 3 V' = -2(1 - e^G)^2$, i.e., $(G - e^G)'' - 3(G - e^G)' + 2(1 - e^G)^2 = 0$.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_3_4_and_3_7_counterexample` proves that on `G = qOfV ∘ normalizedV` (solving `IsLogEq G`), `deriv (exp ∘ G) ≠ exp(G) * G` and `deriv (G - exp ∘ G) - 3(G - exp ∘ G) + 2(1 - exp ∘ G)²` does not vanish identically (tending to `3` as $s \to -\infty$), while `isModifiedBVP_of_isLogEq` (`Papers/arxiv_1003_1441/UniquenessAndSlope.lean`) proves the repaired second-order reduction.

4. **Equilibrium value in proofs of Lemmas 2, 4, and 5 (`main.tex`, lines 519–520, 650, and 660 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: The proofs state that $V \equiv 0$ is an equilibrium point of `(4.3)` (line 519–520), replace $V(t_0; n) = -1$ by $V(t_0; n) = 0$ (line 650), and write $-\infty < V_\infty \le 0$ with $R(V_\infty) < 0$ for $V_\infty < 0$ (line 660).
   - **Note**: By `(3.11)`, $R(0) = 4 \neq 0$, whereas $R(-1) = 0$. Hence the equilibrium of `(4.3)` is $V \equiv -1$, not $V \equiv 0$, and $R(V_\infty) > 0$ when $V_\infty \in (-1, 0)$.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_equilibrium_zero_counterexample` proves `monopoleRHS 0 = 4` and `¬ (∀ t, shootSol 0 0 t = 0)`, while confirming `monopoleRHS (-1) = 0` and `∀ t, shootSol (-1) 0 t = -1`. Lemmas 2, 4, and 5 are proved for the true threshold `-1` in `Papers/arxiv_1003_1441/ShootingPartition.lean`.

5. **Equation `(4.5)` (`main.tex`, line 541 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: `(4.5)` writes
     $$V(t; n) = m + n(1 - e^{-3t}) + \int_0^t e^{-3 s_1}\!\left(\int_0^{s_1} R(V(s_2; n)) e^{3 s_2}\,ds_2\right)ds_1.$$
   - **Note**: Integrating the linear term $n e^{-3 s_1}$ from $0$ to $t$ in `(4.4)` produces $\frac{n}{3}(1 - e^{-3t})$ rather than $n(1 - e^{-3t})$.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_4_5_missing_one_third` disproves the printed formula on the critical shooting trajectory `(m, n, t) = (-2, shootSlope (-2), 1)` (satisfying `m < -1`, `0 < n`, and `shootSol m n s < -1` for all `s ≥ 0`), while `Papers.arxiv_1003_1441.shootSol_eq_integral` (`Papers/arxiv_1003_1441/GoverningEquation.lean`) proves the exact identity with `(n / 3) * (1 - Real.exp (-3 * t))`.

6. **Equation `(4.15)` (`main.tex`, line 675 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: `(4.15)` writes $w''(t) + w'(t) = R'(\xi(t)) w(t)$ for $w(t) = V(t; n_1) - V(t; n_2)$.
   - **Note**: Subtracting `(4.3)` for $n_1$ and $n_2$ gives $w''(t) + 3 w'(t) = R'(\xi(t)) w(t)$, with damping coefficient `3` rather than `1`.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_4_15_damping_counterexample` takes $m = -2 < -1$, $n_1 = \mathrm{shootSlope}\ (-2) / 2$, $n_2 = \mathrm{shootSlope}\ (-2)$, and $w(t) = V(t; m, n_2) - V(t; m, n_1)$ (with both trajectories below `-1`), proving that at every $t > 0$ an intermediate point $\xi \in (V(t; m, n_1), V(t; m, n_2))$ satisfies $w''(t) + 3 w'(t) = R'(\xi) w(t)$ while failing $w''(t) + w'(t) = R'(\xi) w(t)$, and that at small $t > 0$ no $\xi \in \mathbb{R}$ satisfies $w''(t) + w'(t) = R'(\xi) w(t)$. Lemma 6 (`existsUnique_mem_betaZero`, `Papers/arxiv_1003_1441/ShootingPartition.lean`) uses the true equation $V'' + 3 V' = R(V)$.

7. **Equation `(4.20)` (`main.tex`, line 739 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: `(4.20)` writes $V(s) = -(n + \sigma(s)) e^{3s}$ for $s \ge 0$.
   - **Note**: This repeats the formula `(4.19)` for $V'(s)$ rather than its integral; integrating $V'(s) = -(n + \sigma(s)) e^{3s}$ yields the asymptotic rate $\lim_{s \to \infty} V(s) e^{-3s} = -\frac{n + \sigma(\infty)}{3}$.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_4_20_missing_one_third` shows that for `normalizedV`, $(V(s) + (-V'(0) + \sigma(s)) e^{3s}) e^{-3s}$ does not tend to $0$ as $s \to \infty$, while `Papers.arxiv_1003_1441.tendsto_mul_exp_neg_three_atTop` (`Papers/arxiv_1003_1441/Asymptotics.lean`) proves convergence to $-(-V'(0) + \sigma(\infty)) / 3$.

8. **Sign of $V_{tt}$ in the argument for `(4.27)` (`main.tex`, line 815 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: The text states *"Note that (4.3) indicates that $V_{tt} > 0$, since $V_t > 0$. Hence $V_t$ is decreasing."*
   - **Note**: Because $V < -1$ and $V_t > 0$ give $R(V) < 0$, `(4.3)` implies $V_{tt} = -3 V_t + R(V) < 0$ (not $> 0$), which is precisely why $V_t$ is decreasing.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_eq_4_27_second_deriv_sign` proves `deriv (shootVel (-2) (shootSlope (-2))) 0 < 0`, and `Papers.arxiv_1003_1441.deriv_shootVel_neg_of_mem_betaZero` / `shootVel_lt_sub_prev` (`Papers/arxiv_1003_1441/Asymptotics.lean`) establish $V_{tt} < 0$ and `(4.27)`.

9. **Parameter domain $m < 0$ vs. $m < -1$ and Remarks notation (`main.tex`, lines 890, 912–913, and 931–935 of `arXiv:1003.1441v1`)**:
   - **Compiled source text**: The proof of Lemma 8 writes $m_0 < 0$ (line 890) and $m \to 0^-$ (lines 912–913), and the Remarks write *"with an arbitrary $m < 0$"* and *"$\beta^- = (-\infty, n)$ and $\beta^+ = (b, \infty)$"* (lines 931–935).
   - **Note**: Solutions of `(3.12)` satisfy $V < -1$, so the initial value $m = V(0)$ lies in $(-\infty, -1)$ (with boundary limit $m \to (-1)^-$), and $\beta^+(m) = (n(m), \infty)$ shares the endpoint $n(m)$ with $\beta^-(m) = (-\infty, n(m))$. For every $m \in (-1, 0)$, $\beta^0(m)$ is empty.
   - **Counterexample and formalization**: `Papers.arxiv_1003_1441.erratum_lemma8_remarks_threshold_counterexample` proves `∀ m ∈ Ioo (-1) 0, betaZero m = ∅` and `betaPos (-2) = Ioi (shootSlope (-2))`, while Lemma 8 and the Remarks are proved on $(-\infty, -1)$ in `Papers/arxiv_1003_1441/UniquenessAndSlope.lean` and `Papers/arxiv_1003_1441/ShootingPartition.lean`.

## Source & Attribution

- **Title**: *Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory*
- **Author(s)**: Shouxin Chen, Long Pei
- **Copyright**: Copyright © 2010 Shouxin Chen, Long Pei (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1003.1441 (`arXiv:1003.1441v1`); arXiv math-ph (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes Sections 2–4 of `main.tex` (`arXiv:1003.1441v1`), including the five-dimensional Clifford-algebraic $SO(5)$ gauge-Higgs structure, hedgehog ansatz `(2.9)`–`(2.10)`, Bogomolny equations `(2.7)`–`(2.12)`, pointwise Bogomolny square completion and bound saturation `(2.5)` (`bpsEnergyDensity_eq_residual_add_topological`, `bpsEnergyDensity_eq_topological_iff_bogomolny`), finite five-dimensional BPS energy $16 \pi^2 H_0 / g^2$, unit asymptotic topological charge `(2.6)`, the governing second-order equation reductions `(3.1)`–`(3.12)`, the dynamical shooting partition and Lemmas 2–8 (with Remarks), all sharp asymptotic estimates `(4.16)`–`(4.37)`, and the main existence, uniqueness, monotonicity, and soliton theorem (Theorem 1, formalized as `theorem_2_1`).
- Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.
- The five-dimensional static gauge fields are modeled using `EuclideanSpace ℝ (Fin 5)` (`E5`), `CliffordAlgebra euclidQ5` (`Cl5`), `CliffordAlgebra.quadraticLieSubalgebra euclidQ5` (`so5`), `CliffordAlgebra.volumeElement` (`vol5`), `Orientation.hodgeStar`, genuine Fréchet differentiation (`fderiv`), `MeasureTheory.Integrable` over 5D Lebesgue measure, and 4-dimensional Hausdorff measure `μHE[4]` on `Metric.sphere (0 : E5) R`.

## Section-to-Module Map

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 Clifford setup & ansatz `(2.9)`–`(2.10)` (lines 212–318) | `Papers/arxiv_1003_1441/CliffordMonopole.lean` | `E5`, `euclidQ5`, `Cl5`, `so5`, `stdBasis5`, `stdOrientation5`, `vol5`, `cliffordScalarPart`, `chiralTrace`, `roundSphereVolume_four`, `hedgehogUnit`, `drForm`, `deForm`, `hedgehogHiggs`, `hedgehogConn`, `covDerivHiggs`, `covDerivHiggs_eq`, `curvatureForm`, `curvatureForm_eq`, `hedgehogHiggs_equivariant`, `hedgehogConn_equivariant` |
| Section 2 Bogomolny equations `(2.7)`–`(2.8)`, `(2.12)` (lines 284–336) | `Papers/arxiv_1003_1441/BogomolnyReduction.lean` | `cliffordWedge2`, `hodgeStar4`, `scalarPart_cliffordWedge2_curvatureForm_eq_zero`, `hodgeStar4_cliffordWedge2_curvatureForm_eq`, `bogomolny_iff_radialODE`, `bogomolny_of_isMonopoleBVP`, `antiBogomolny_of_isMonopoleBVP` |
| Section 2 BPS energy, `(2.5)` bound & `(2.6)` charge (lines 261–282) | `Papers/arxiv_1003_1441/EnergyAndCharge.lean` | `covDerivNormSq`, `bpsStarNormSq`, `bpsEnergyDensity`, `bpsEnergyDensity_eq_residual_add_topological`, `bpsEnergyDensity_ge_topological`, `bpsEnergyDensity_eq_topological_iff_bogomolny`, `integrable_bpsEnergyDensity`, `integral_bpsEnergyDensity`, `integrable_covDerivNormSq`, `integral_covDerivNormSq`, `topologicalChargeSphere`, `topologicalChargeSphere_eq`, `tendsto_topologicalChargeSphere_atTop` |
| Section 3 & `(4.3)`–`(4.5)` (lines 366–543) | `Papers/arxiv_1003_1441/GoverningEquation.lean` | `vOfG`, `qOfV`, `monopoleRHS`, `reversedField`, `shootSol`, `shootVel`, `shootVel_eq_integral`, `shootSol_eq_integral`, `monopoleScale`, `IsSqEq`, `IsLogEq`, `IsModifiedBVP`, `IsMonopoleBVP` |
| Section 4 Lemmas 2–6 & Remarks (lines 506–720, 927–935) | `Papers/arxiv_1003_1441/ShootingPartition.lean` | `betaNeg`, `betaZero`, `betaPos`, `betaNeg_union_betaZero_union_betaPos`, `isOpen_betaNeg`, `isOpen_betaPos`, `isClosed_betaZero`, `nonempty_betaZero`, `tendsto_shootSol_atTop_of_mem_betaZero`, `existsUnique_mem_betaZero`, `shootSlope`, `betaNeg_eq_Iio`, `betaPos_eq_Ioi`, `critSol`, `isModifiedBVP_critSol`, `isModifiedBVP_strictAnti_lt_neg_one` |
| Section 4 Asymptotics `(4.16)`–`(4.37)` (lines 684–876) | `Papers/arxiv_1003_1441/Asymptotics.lean` | `shootSol_two_sided_exp_four`, `exists_two_sided_exp_four_of_isModifiedBVP`, `shootSol_add_one_decay`, `deriv_isBigO_exp_four_atBot`, `sigmaIntegral`, `sigmaLimit`, `tendsto_mul_exp_neg_three_atTop`, `qOfV_isTheta_exp_two_atBot`, `deriv_qOfV_isBigO_exp_two_atBot`, `profileKFromV`, `profileUFromV`, `isMonopoleBVP_profileFromV`, `profileFromV_asymptotics` |
| Section 3 `(3.1)`–`(3.12)`, Lemmas 7–8 & Reduction (lines 367–426, 757–926) | `Papers/arxiv_1003_1441/UniquenessAndSlope.lean` | `IsCombinedRadialEq`, `isCombinedRadialEq_of_isMonopoleBVP`, `isCombinedRadialEq_iff_isSqEq`, `isSqEq_iff_exists_isLogEq`, `isLogEq_iff_exists_isModifiedBVP`, `existsUnique_shift_of_isModifiedBVP`, `continuous_shootSlope`, `strictAntiOn_shootSlope`, `shootSlope_gt_of_lt`, `tendsto_shootSlope_neg_one_left`, `tendsto_shootSlope_atBot`, `isMonopoleBVP_K_bounds`, `isMonopoleBVP_U_bounds`, `isModifiedBVP_of_isMonopoleBVP`, `eq_on_Ioi_of_isMonopoleBVP` |
| Main Theorem 1, Witness & Formalization notes (lines 347–364) | `Papers/arxiv_1003_1441/MainTheorem.lean` | `normalizedShift`, `normalizedV`, `monopoleK`, `monopoleU`, `isMonopoleBVP_monopoleKU`, `monopoleKU_unique`, `monopoleKU_strictMono_and_anti`, `monopoleKU_asymptotics`, `monopoleKU_clifford_soliton`, `theorem_2_1`, `nonvacuous_monopole_witness`, `erratum_eq_2_6_missing_H0`, `erratum_eq_3_1_combined_eq`, `erratum_*` |
| Root export | `Papers/arxiv-1003.1441.lean` | Publicly re-exports all eight modules in `Papers.arxiv_1003_1441` |
