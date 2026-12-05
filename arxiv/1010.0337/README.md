# Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory (`arXiv:1010.0337v1`)

Lean 4 formalization of Michael Forger and Mário Otávio Salles, *Hamiltonian Vector Fields on
Multiphase Spaces of Classical Field Theory* (`arXiv:1010.0337v1`, `main.tex`).

## Source & Attribution

- **Title**: *Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory*
- **Author(s)**: Michael Forger, Mário Otávio Salles
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1010.0337 (`arXiv:1010.0337v1`); arXiv math-ph (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

This formalization covers all definitions, differential-form identities, and main classification
theorems of `arXiv:1010.0337v1`:

1. **Multisymplectic & Polysymplectic Fiber Bundles (`Defs.lean`, `MultisymplecticForms.lean`, `PolysymplecticForms.lean`)**:
   - Manifold-level definitions of multisymplectic fiber bundles (`IsMultisymplecticBundleForm`) and
     polysymplectic fiber bundles (`IsPolysymplecticBundleForm`, including smooth local
     triviality, surjectivity, and total-space joint smoothness), together with total-space rank
     formulas (`IsMultisymplecticBundleForm.finrank_totalSpace`,
     `IsPolysymplecticBundleForm.finrank_totalSpace_ne_paper_slip`).
   - Manifold-level locally, globally, and exact Hamiltonian vector fields (Equations (6)–(8) and
     Equations (20)–(22)), Cartan's magic formula links, and canonical Darboux coordinate forms
     `θ`, `ω` (Equations (3)–(5)) and `θ̂`, `ω̂` (Equations (17)–(19)).
   - Contraction formulas `i_X ω` (Equation (11)), `i_X θ` (Equation (12)), `i_X ω̂` (Equation (25)),
     and `i_X θ̂` (Equation (26)).
2. **Theorem 1 — Multisymplectic Classification (`MultisymplecticComponents.lean`, `MultisymplecticForwardPDEs.lean`, `MultisymplecticDiscrepancyPDEs.lean`, `MultisymplecticReverse.lean`, `MultisymplecticPotentials.lean`, `MultisymplecticHamiltonian.lean`)**:
   - Full equivalence on coordinate balls (`locallyMultihamiltonianOn_ball_iff_components`) and
     arbitrary open sets (`locallyMultihamiltonianOn_iff_locally_components`) between `d(i_X ω) = 0`
     and the repaired component PDE system (`IsMultihamiltonianComponentsOn`) when `n ≥ 2` and `N ≥ 1`.
   - Exactness characterization `L_X θ = 0 ↔ f₀ = 0` (`exactMultihamiltonianOn_of_components_iff`,
     `exactMultihamiltonianOn_ball_iff_components`).
   - Verified counterexamples (`multisymplectic_literal_plus_counterexample`,
     `multisymplectic_n_one_counterexample`) and non-vacuous joint witness
     (`multisymplectic_example_nonvacuous`).
3. **Theorem 2 — Polysymplectic Classification (`PolysymplecticComponents.lean`, `PolysymplecticExactness.lean`, `PolysymplecticHamiltonian.lean`)**:
   - Full equivalence on coordinate balls (`locallyPolyhamiltonianOn_ball_iff_components`) and
     arbitrary open sets (`locallyPolyhamiltonianOn_iff_locally_components`) between `d_V(i_X ω̂) = 0`
     and the repaired component PDE system (`IsPolyhamiltonianComponentsOn`) when `n̂ ≥ 2`.
   - Exactness characterization `L_X θ̂ = 0 ↔ f₀ = 0` (`exactPolyhamiltonianOn_of_components_iff`,
     `exactPolyhamiltonianOn_iff_components`).
   - Verified counterexamples (`polysymplectic_literal_plus_counterexample`,
     `polysymplectic_nHat_one_counterexample`) and non-vacuous joint witnesses
     (`polysymplectic_example_nonvacuous`, `polysymplectic_exact_example_nonvacuous`).

## Modules

- `Papers/arxiv_1010_0337.lean`: root umbrella re-exporting all formalization modules.
- `Papers/arxiv_1010_0337/Defs.lean`: bundle structures, manifold/coordinate Hamiltonian predicates,
  canonical multiphase coordinates, and canonical differential forms.
- `Papers/arxiv_1010_0337/MultisymplecticForms.lean`: properties of `ω` and `θ`, bundle verification,
  interior products `i_X ω` and `i_X θ`, and manifold-to-coordinate bridges.
- `Papers/arxiv_1010_0337/MultisymplecticComponents.lean`: canonical Hamiltonian `m`-form `f`,
  component predicates, and wedge/basis identities.
- `Papers/arxiv_1010_0337/MultisymplecticForwardPDEs.lean`: forward independence PDEs deduced from
  `d(i_X ω) = 0`.
- `Papers/arxiv_1010_0337/MultisymplecticDiscrepancyPDEs.lean`: integrability equations for the
  multisymplectic momentum and energy discrepancies.
- `Papers/arxiv_1010_0337/MultisymplecticReverse.lean`: proof that the repaired component equations
  imply `i_X ω = df`.
- `Papers/arxiv_1010_0337/MultisymplecticPotentials.lean`: local existence of potentials `f₀^μ` on
  coordinate balls via the Poincaré lemma and interval quadrature.
- `Papers/arxiv_1010_0337/MultisymplecticHamiltonian.lean`: Theorem 1, exactness
  equivalence, sign and boundary-dimension counterexamples, and non-vacuous witness.
- `Papers/arxiv_1010_0337/PolysymplecticForms.lean`: properties of `ω̂` and `θ̂`, bundle rank
  proof and slip counterexample, and interior products `i_X ω̂` and `i_X θ̂`.
- `Papers/arxiv_1010_0337/PolysymplecticComponents.lean`: canonical Hamiltonian section `f`,
  component predicates, and proof that the repaired component equations imply `i_X ω̂ = d_V f`.
- `Papers/arxiv_1010_0337/PolysymplecticHamiltonian.lean`: Theorem 2 on coordinate
  balls and arbitrary open sets.
- `Papers/arxiv_1010_0337/PolysymplecticExactness.lean`: exactness equivalence `L_X θ̂ = 0 ↔ f₀ = 0`,
  sign and boundary-dimension counterexamples, and non-vacuous witness.

## Formalization Notes

During the Lean 4 formalization of `main.tex` (`arXiv:1010.0337v1`), four
minor local sign, dimension, or boundary-index discrepancies in the source text were identified and
repaired together with verified counterexamples on the literal statements:

1. **Sign of the potential derivatives in Equations (13) and (14) (Theorem 1, `main.tex:338–352`):**
   With $f^\mu = p_i^\mu X^i + p X^\mu + f_0^\mu$ (Equation (15), `main.tex:356`), the paper writes
   $+\frac{\partial f_0^\mu}{\partial q^i}$ in Equation (13) (`main.tex:344`) and
   $+\frac{\partial f_0^\mu}{\partial x^\mu}$ in Equation (14) (`main.tex:351`). From $\omega = -d\theta$
   (Equation (4), `main.tex:248`), $i_X \omega = df$ (Equation (7), `main.tex:272`), and Equation (11)
   (`main.tex:304–310`), the coefficient of $dq^i \wedge d^n x_\mu$ in $i_X \omega$ is $-X_i^\mu$
   while the $f_0$ contribution to $df$ is $+\frac{\partial f_0^\mu}{\partial q^i}\, dq^i \wedge d^n x_\mu$,
   and similarly the coefficient of $d^n x$ in $i_X \omega$ is $-X_0$ while the $f_0$ contribution
   to $df$ is $+\frac{\partial f_0^\mu}{\partial x^\mu}\, d^n x$. Equating $i_X \omega = df$ yields
   $-\frac{\partial f_0^\mu}{\partial q^i}$ and $-\frac{\partial f_0^\mu}{\partial x^\mu}$.
   - Counterexample to the literal $+$ sign: `Papers.arxiv_1010_0337.multisymplectic_literal_plus_counterexample`
     (`Papers/arxiv_1010_0337/MultisymplecticHamiltonian.lean`).
   - Sharp repair and full equivalence: `Papers.arxiv_1010_0337.IsMultihamiltonianComponentsWithOn`,
     `Papers.arxiv_1010_0337.locallyMultihamiltonianOn_ball_iff_components`, and
     `Papers.arxiv_1010_0337.locallyMultihamiltonianOn_iff_locally_components`
     (`Papers/arxiv_1010_0337/MultisymplecticComponents.lean`,
     `Papers/arxiv_1010_0337/MultisymplecticHamiltonian.lean`).

2. **Sign of the potential derivative in Equation (27) (Theorem 2, `main.tex:467–471`):**
   With $f^a = p_i^a X^i + f_0^a$ (Equation (28), `main.tex:475`), the paper writes
   $X_i^a = -p_j^a \frac{\partial X^j}{\partial q^i} + \frac{\partial f_0^a}{\partial q^i}$
   (`main.tex:468–470`). From $\hat{\omega} = -d_V \hat{\theta}$ (Equation (18), `main.tex:396`),
   $i_X \hat{\omega} = d_V f$ (Equation (21), `main.tex:422`), and Equation (25) (`main.tex:445–446`),
   $i_X \hat{\omega} = -X_i^a\, dq^i \otimes \hat{e}_a + X^i\, dp_i^a \otimes \hat{e}_a$ whereas
   $d_V f = \left(p_j^a \frac{\partial X^j}{\partial q^i} + \frac{\partial f_0^a}{\partial q^i}\right) dq^i \otimes \hat{e}_a + X^i\, dp_i^a \otimes \hat{e}_a$,
   giving $X_i^a = -p_j^a \frac{\partial X^j}{\partial q^i} - \frac{\partial f_0^a}{\partial q^i}$.
   - Counterexample to the literal $+$ sign: `Papers.arxiv_1010_0337.polysymplectic_literal_plus_counterexample`
     (`Papers/arxiv_1010_0337/PolysymplecticExactness.lean`).
   - Sharp repair and full equivalence: `Papers.arxiv_1010_0337.IsPolyhamiltonianComponentsWithOn`,
     `Papers.arxiv_1010_0337.locallyPolyhamiltonianOn_ball_iff_components`, and
     `Papers.arxiv_1010_0337.locallyPolyhamiltonianOn_iff_locally_components`
     (`Papers/arxiv_1010_0337/PolysymplecticComponents.lean`,
     `Papers/arxiv_1010_0337/PolysymplecticHamiltonian.lean`).

3. **Total-space dimension formula for polysymplectic bundles (Section 3, `main.tex:382–383`):**
   For a polysymplectic fiber bundle $P$ of rank $N$ over an $n$-dimensional base manifold $M$
   with $\hat{n}$-dimensional coefficient bundle $\hat{T}$ and polylagrangian distribution $L$ of
   codimension $N$ in $VP$ and dimension $N\hat{n}$, the vertical bundle $VP = \ker(d\pi)$ has
   rank $N\hat{n} + N = N(\hat{n} + 1)$, so $\dim P = \dim M + \mathrm{rank}(VP) = n + N(\hat{n} + 1)$
   rather than the printed $N\hat{n} + N + \hat{n}$ (which coincides only when $n = \hat{n}$, as in
   $\hat{T} = \bigwedge^{n-1} T^*M$).
   - Exact dimension theorem and counterexample when $n \neq \hat{n}$:
     `Papers.arxiv_1010_0337.IsPolysymplecticBundleForm.finrank_totalSpace` and
     `Papers.arxiv_1010_0337.IsPolysymplecticBundleForm.finrank_totalSpace_ne_paper_slip`
     (`Papers/arxiv_1010_0337/PolysymplecticForms.lean`).

4. **Boundary dimension conditions $2 \le n$, $0 < N$, and $2 \le \hat{n}$ in Theorems 1 and 2 (`main.tex:321–364`, `main.tex:454–480`):**
   The component characterizations in Theorems 1 and 2 require $n \ge 2$ and $N \ge 1$
   (in Theorem 1) and $\hat{n} \ge 2$ (in Theorem 2): at $n = 1, N = 1$, $X = p_0^0\,\partial/\partial q^0 - q^0\,\partial/\partial p_0^0$
   is globally multihamiltonian with $f^0 = \frac{1}{2}((p_0^0)^2 + (q^0)^2)$ while
   $\partial X_{\mathrm{fib}}^0 / \partial p_0^0 = 1 \neq 0$; at $N = 0$ ($n \ge 2$), $\omega = -dp \wedge d^n x$
   admits globally multihamiltonian fields with $\partial X^\mu / \partial p \neq 0$; and at $\hat{n} = 1$,
   $X = p_0^0\,\partial/\partial q^0$ is globally polyhamiltonian while $\partial X^0 / \partial p_0^0 = 1 \neq 0$.
   - Sharpness counterexamples:
     `Papers.arxiv_1010_0337.multisymplectic_n_one_counterexample`
     (`Papers/arxiv_1010_0337/MultisymplecticHamiltonian.lean`) and
     `Papers.arxiv_1010_0337.polysymplectic_nHat_one_counterexample`
     (`Papers/arxiv_1010_0337/PolysymplecticExactness.lean`).
