# Formalization of `arXiv:1005.5506v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source `main.tex` of `arXiv:1005.5506v2` (*Derivations and automorphisms of twisted deformative Schrödinger-Virasoro Lie algebras*, Wei Wang, Junbo Li, Ying Xu).

### Statement Discrepancies and Verified Counterexamples

#### 1. Non-uniqueness of the maximal ideal $\mathcal{I} = \mathcal{Y} \oplus \mathcal{M}$ at $(\lambda, \mu) = (-3, 0)$
- **Source location**: Section 1, `main.tex` line 92.
- **Source statement**: States that $\mathcal{I} = \mathcal{Y} \oplus \mathcal{M}$ is the unique maximal ideal of $\mathscr{L}$.
- **Counterexample**: At $(\lambda, \mu) = (-3, 0)$, which satisfies the standing assumption `ValidParams (-3) 0` (Eq. (1.1)), the bracket coefficient in $[L_n, Y_m] = (m - \frac{\lambda+1}{2}n + \mu) Y_{n+m}$ becomes $m + n$. Consequently $Y_0$ has coefficient $0$ in $[x, y]$ for every $x, y \in \mathscr{L}(-3, 0)$, so $J = \{x \in \mathscr{L}(-3, 0) \mid x_{Y,0} = 0\} = [\mathscr{L}, \mathscr{L}]$ is a proper codimension-$1$ Lie ideal (hence maximal) distinct from $\mathcal{I}$ (`TwistedDeformSV.idealI_not_unique_maximal_at_negThree_zero` in [Witt.lean](Papers/arxiv_1005_5506/Witt.lean)).
- **Formalization**: $\mathcal{I}$ is always a maximal ideal (`TwistedDeformSV.idealI_isMaximal` in [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean)), is the unique maximal *solvable* ideal of $\mathscr{L}(\lambda, \mu)$ for all $(\lambda, \mu)$ (`TwistedDeformSV.idealI_eq_radical_solvable` in [Witt.lean](Papers/arxiv_1005_5506/Witt.lean)), and is the unique maximal ideal if and only if $\neg(\mu = 0 \wedge \lambda = -3)$ (`TwistedDeformSV.idealI_unique_maximal_iff` in [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean)). The downstream conclusions that $\mathcal{I}$ and $\mathcal{M}$ are invariant under $\mathrm{Aut}(\mathscr{L})$ (`lieEquiv_preserves_idealI`, `lieEquiv_preserves_idealM`) hold without exception.

#### 2. $\overline{D}_{-1}$ is inner at $(\lambda, \mu) = (-1, 0)$
- **Source location**: Section 2, Theorem 2.5, `main.tex` lines 616, 624, 632.
- **Source statement**: Classifies $\overline{D}_{-1}$ ($L_n \mapsto 0$, $Y_n \mapsto n M_n$, $M_n \mapsto 0$) as an outer derivation at $(\lambda, \mu) = (-1, 0)$ and writes
  $$\mathrm{Der}\,\mathscr{L} = \mathrm{ad}\,\mathscr{L} \oplus \mathbb{C} D \oplus \mathbb{C} D_{-1} \oplus \mathbb{C} \overline{D}_{-1}.$$
- **Counterexample**: At $(\lambda, \mu) = (-1, 0)$ (admissible under `ValidParams (-1) 0`), $[Y_0, L_n] = -(0 - \frac{-1+1}{2}n + 0)Y_n = 0$, $[Y_0, Y_n] = n M_n$, and $[Y_0, M_n] = 0$. Therefore $\overline{D}_{-1} = \mathrm{ad}(Y_0)$ (`derivBarNegOne_eq_ad_basisY_zero` in [DerivationsClassification.lean](Papers/arxiv_1005_5506/DerivationsClassification.lean)), so $\overline{D}_{-1} \neq 0$ lies in $\mathrm{ad}\,\mathscr{L}$ (`derivBarNegOne_mem_ad_idealRange`) and the claimed direct sum fails because $\mathrm{ad}\,\mathscr{L}$ and $\mathrm{Span}\{D, D_{-1}, \overline{D}_{-1}\}$ are not disjoint (`not_disjoint_ad_span_at_negOne_zero`). (Linear independence of $\{D, D_{-1}, \overline{D}_{-1}\}$ holds as stated: `linearIndependent_derivD_derivNegOne_derivBarNegOne`.)
- **Formalization**: `derivation_classification` in [DerivationsClassification.lean](Papers/arxiv_1005_5506/DerivationsClassification.lean) establishes the sharp direct-sum decomposition $\mathrm{Der}\,\mathscr{L}(-1, 0) = \mathrm{ad}\,\mathscr{L} \oplus \mathbb{C} D \oplus \mathbb{C} D_{-1}$.

#### 3. $\mathrm{Aut}(\mathscr{L})$ is a semidirect product rather than a direct product
- **Source location**: Section 3, Theorem 3.4, `main.tex` lines 916–925.
- **Source statement**: States $\mathrm{Aut}\,\mathscr{L} \cong \mathrm{Inn}\,\mathscr{L} \times \mathbb{C}^* \times \mathbb{C}^*$ for $\mu \notin \frac{1}{2}\mathbb{Z}$, and $\mathrm{Inn}\,\mathscr{L} \times \mathbb{C}^* \times \mathbb{Z}_2 [\times \mathbb{C} [\times \mathbb{C}]]$ for $\mu = 0$.
- **Counterexample**: The rescaling automorphisms $\varphi_{\alpha,\beta}$ and sign reversals $\varphi_\epsilon$ do not centralize $\mathrm{Inn}\,\mathscr{L}$ (nor do they centralize the outer unipotent factors $\phi_b, \psi_e$ when $\lambda \in \{-2, -1, 1\}$). Formally, `center_aut_eq_bot` in [InnerAutGroup.lean](Papers/arxiv_1005_5506/InnerAutGroup.lean) proves $Z(\mathrm{Aut}\,\mathscr{L}) = \{1\}$ for all $(\lambda, \mu)$, whereas any direct product $G \times A$ with a nontrivial abelian factor $A$ ($\mathbb{C}^*$, $\mathbb{Z}_2$, or $\mathbb{C}$) has nontrivial center (`not_mulEquiv_directProd_abelian` in [InnerAutGroup.lean](Papers/arxiv_1005_5506/InnerAutGroup.lean)).
- **Formalization**: `autMulEquiv_of_mu_ne_zero`, `autMulEquiv_negTwo`, `autMulEquiv_negOne`, `autMulEquiv_one`, and `autMulEquiv_mu_zero_generic` (bundled in `automorphism_classification` in [Automorphisms.lean](Papers/arxiv_1005_5506/Automorphisms.lean)) establish the exact iterated semidirect-product isomorphisms $\mathrm{Inn}(\mathscr{L}) \rtimes \mathrm{Out}$ with explicit conjugation actions, with non-abelianity witnessed across all five parameter regimes in `automorphism_nonVacuity`.

#### 4. $\psi_e$ is inner at $(\lambda, \mu) = (-1, 0)$
- **Source location**: Section 3, Theorem 3.4(2), `main.tex` lines 922, 1071.
- **Source statement**: Includes two outer $\mathbb{C}$ factors at $(\lambda, \mu) = (-1, 0)$ ($\phi_b$ and $\psi_e$), writing $\mathrm{Aut}\,\mathscr{L} \cong \mathrm{Inn}\,\mathscr{L} \times \mathbb{C}^* \times \mathbb{Z}_2 \times \mathbb{C} \times \mathbb{C}$ and decomposing $\sigma = \bar{\theta}_2 \varphi_{1,\bar{\beta}} \varphi_\epsilon \phi_{\alpha_2} \psi_{b_2}$.
- **Counterexample**: Since $\mathrm{ad}(Y_0) = \overline{D}_{-1}$ at $(\lambda, \mu) = (-1, 0)$ sends $L_n \mapsto 0$, $Y_n \mapsto n M_n$, $M_n \mapsto 0$ and satisfies $(\mathrm{ad}\,Y_0)^2 = 0$, we have $\psi_e = \exp(e\,\mathrm{ad}\,Y_0) \in \mathrm{Inn}\,\mathscr{L}$ for all $e \in \mathbb{C}$ (`psiE_negOne_eq_expAdI` in [InnerAutGroup.lean](Papers/arxiv_1005_5506/InnerAutGroup.lean)). Hence `psiE_negOneHom.range` is contained in `innSubgroup (-1) 0` and is not disjoint from it (`not_disjoint_inn_psiE_negOne`).
- **Formalization**: At $(\lambda, \mu) = (-1, 0)$, the outer quotient has a single $\mathbb{C}$ factor (from $\phi_b$), giving $\mathrm{Aut}\,\mathscr{L}(-1, 0) \simeq^* \mathrm{Inn}\,\mathscr{L}(-1, 0) \rtimes (\mathbb{C} \rtimes (\mathbb{C}^* \times \mathbb{Z}_2))$ (`autMulEquiv_negOne`, `automorphism_classification` in [Automorphisms.lean](Papers/arxiv_1005_5506/Automorphisms.lean)).

### Proof-Step Formalization Notes

The following localized slips in proofs of `arXiv:1005.5506v2` do not invalidate the corresponding lemma statements (once Formalization notes 1–4 are accounted for) and are handled directly in the Lean proofs:

- **Section 2, Lemma 2.1 Step 2 (`main.tex` line 152)**: Compares $M_m$-coefficients in $f([L_0, M_n]) = [L_0, f(M_n)]$ and prints $(n + 2\mu) c_3^M = 0$; the true coefficient is $(m - n) c_3^M = 0$, which still forces $c_3^M = 0$ since $n \neq m$ (`lemma1_step2` in [DerivationsClassification.lean](Papers/arxiv_1005_5506/DerivationsClassification.lean)).
- **Section 2, Lemma 2.2(4) (`main.tex` line 177)**: States the final branch as $\lambda \notin \{-2, 0, -1\}$ while the proof (`main.tex` lines 382–403) treats $\lambda = 1$ and $\lambda \notin \{-2, \pm 1, 0\}$ separately; both branches give $f_3^L(n) = \bar{c} n$ (`derZero_lemma2` in [Derivations.lean](Papers/arxiv_1005_5506/Derivations.lean)).
- **Section 3, Lemma 3.2 proof (`main.tex` line 801)**: Cites Lemma 2.2(3) rather than Lemma 2.2(4) for the $\lambda = -1$ case at $\mu = 0$ (`recurrence_f_quad_mu_zero` in [Derivations.lean](Papers/arxiv_1005_5506/Derivations.lean) and `lemma9` in [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean)).
- **Section 3, Theorem 3.4 proof, Eq. (3.28) (`main.tex` line 933)**: Constructs a single product of $\exp(\sum_{i \neq 0} (\dots\,\mathrm{ad}\,M_i - \frac{b_i}{\epsilon(i+\mu)}\,\mathrm{ad}\,Y_i))$ and $\exp(\sum_{j \neq 0} \dots\,\mathrm{ad}\,M_j)$ to clear the $i \neq 0$ terms of $\sigma(L_0)$; because $[\mathrm{ad}\,Y_i, \mathrm{ad}\,Y_k] = (k - i)\,\mathrm{ad}\,M_{i+k}$ does not vanish, the resulting quadratic Baker–Campbell–Hausdorff contribution in $\mathcal{M}$ leaves residual $M$-terms unless the $Y$-step and $M$-step are applied sequentially. `exists_inn_mul_fix_L0` in [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean) eliminates the $Y_{i \neq 0}$ terms first (`expAdI_elim_Y_nonZero`) and the $M_{j \neq 0}$ terms second (`expAdI_elim_M_nonZero`).
- **Section 3, Theorem 3.4 proof, matrix $A$ (`main.tex` lines 935–943)**: Argues that diagonalizability of the $3 \times 3$ matrix $A$ of $\mathrm{ad}(\theta^{-1}\sigma(L_0))$ on $\{L_n, Y_n, M_n\}$ forces $b_0 = 0$ and $c_0(\lambda n - 2\mu) = 0$. When $\mu = 0$ all three diagonal entries equal $\epsilon n$, so diagonalizability indeed forces $b_0 = c_0 = 0$; however, when $\mu \notin \frac{1}{2}\mathbb{Z}$, the three diagonal entries $\epsilon n, \epsilon(n+\mu), \epsilon(n+2\mu)$ are pairwise distinct so $A$ is always diagonalizable even when $b_0, c_0 \neq 0$. `exists_inn_mul_fix_L0` instead conjugates by $\exp(\frac{b_0}{\mu}\mathrm{ad}\,Y_0 + \frac{c_0}{2\mu}\mathrm{ad}\,M_0)$ when $\mu \neq 0$, and uses the Lie brackets with $Y_1$ and $L_1$ directly when $\mu = 0$.
- **Section 3, Theorem 3.4 proof, Eq. (3.33) and $\bar{\theta}$ (`main.tex` lines 1004–1014)**: Defines $\bar{\theta}(X_n) = \bar{\alpha}^n X_n$ (and prints $W$ for $M$ on line 1005), omitting the $\epsilon$-exponent needed when $\epsilon = -1$ to cancel $\bar{\alpha}^n$ on the image vector in degree $\epsilon n$; `aut_of_fix_L0_mu_eq_zero` in [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean) uses $\varphi_{\bar{\alpha}^\epsilon, 1}$ (`phiAut lam 0 (alpha ^ (eps : ℤ)) 1`).

## Source & Attribution

- **Title**: *Derivations and automorphisms of twisted deformative Schrödinger-Virasoro Lie algebras*
- **Author(s)**: Wei Wang, Junbo Li, Ying Xu
- **Copyright**: Copyright © 2010 Wei Wang, Junbo Li, Ying Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.5506 (`arXiv:1005.5506v2`); *Communications in Algebra*, 40: 3365–3388, 2012
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, propositions, and theorems of Sections 1–3 of `arXiv:1005.5506v2` (`main.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Every result is stated on canonical Mathlib Lie-algebra, derivation, group-theoretic, and normed-operator structures (`LieRing`, `LieAlgebra`, `GradedLieAlgebra`, `DirectSum.Decomposition`, `LieDerivation`, `SemidirectProduct`, `Subgroup.center`, `NormedSpace.exp`), together with `TauCeti.Algebra.Lie.InnerAutomorphism` (`TauCeti.expAd`) for nilpotent inner automorphisms.

Four claims in the source preprint fail as stated under the paper's standing parameter hypotheses `ValidParams lam mu` ($\mu \notin \frac{1}{2}\mathbb{Z}$, or $\mu = 0$ with $\lambda \neq 0$):
1. uniqueness of the maximal ideal $\mathcal{I} = \mathcal{Y} \oplus \mathcal{M}$ at $(\lambda, \mu) = (-3, 0)$;
2. outer status and direct-sum splitting of $\overline{D}_{-1}$ in $\mathrm{Der}\,\mathscr{L}(-1, 0)$;
3. direct-product splittings of $\mathrm{Aut}\,\mathscr{L}$ (since $Z(\mathrm{Aut}\,\mathscr{L}) = \{1\}$);
4. outer status of $\psi_e$ in $\mathrm{Aut}\,\mathscr{L}(-1, 0)$.

Each discrepancy is shown not to hold as stated via counterexample in Lean and replaced by its exact amended theorem; see `## Formalization Notes` for full mathematical details and proof-step notes.

## Module Map

| Module | Contents | Key declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_1005_5506.lean](Papers/arxiv_1005_5506/) | Umbrella module exporting all submodules | `Papers.arxiv_1005_5506` |
| [Algebra.lean](Papers/arxiv_1005_5506/Algebra.lean) | Parameter condition, Lie algebra $\mathscr{L}(\lambda,\mu)$, basis, brackets, $\mathbb{Z}$-grading | `ValidParams`, `TwistedDeformSV`, `basisL`, `basisY`, `basisM`, `gradeSubmodule` |
| [Witt.lean](Papers/arxiv_1005_5506/Witt.lean) | Centerless Virasoro algebra $\mathcal{L}$, simplicity, $\mathrm{Aut}(\mathcal{L})$, ideals $\mathcal{I}, \mathcal{M}$, Note 1 counterexample | `WittAlg`, `WittAlg.lieEquiv_classification`, `idealI_eq_radical_solvable`, `idealI_not_unique_maximal_at_negThree_zero` |
| [Derivations.lean](Papers/arxiv_1005_5506/Derivations.lean) | Degree-0 decomposition of $\mathrm{Der}(\mathscr{L})$ and diagonal coordinate recurrences | `derZeroSubmodule`, `lemma1`, `recurrence_fbar_g_mu_zero`, `recurrence_f_quad_mu_zero`, `derZero_lemma2`, `derZero_lemma3`, `derZero_lemma4` |
| [DerivationsClassification.lean](Papers/arxiv_1005_5506/DerivationsClassification.lean) | Basis shift, cohomology steps, explicit derivations, Note 2 counterexample, sharp $\mathrm{Der}(\mathscr{L})$ theorem | `shiftMuEquiv`, `lemma1_step1`, `lemma1_step2`, `derivD`, `derivBarNegOne_eq_ad_basisY_zero`, `derivation_classification` |
| [InnerAut.lean](Papers/arxiv_1005_5506/InnerAut.lean) | Scaling automorphisms, nilpotent $\exp(\mathrm{ad}\,z)$ via `TauCeti.expAd`, finite support boxes, Magnus expansion of $\exp(a\,\mathrm{ad}\,L_0 + \mathrm{ad}\,z)$ | `phiAut`, `expAdI`, `expAdI_mul`, `conj_expAdI`, `expAddL0Ad`, `expAddL0Ad_eq_exp` |
| [InnerAutGroup.lean](Papers/arxiv_1005_5506/InnerAutGroup.lean) | Outer generators ($\varphi_\epsilon, \varphi_{\alpha,\beta}, \phi_b, \psi_e$), conjugation laws, $\mathrm{Inn}(\mathscr{L})$, center triviality, Formalization notes 3–4 | `varphiEps`, `phiB_negTwo`, `phiB_negOne`, `psiE_negOne`, `psiE_one`, `innSubgroup`, `psiE_negOne_eq_expAdI`, `center_aut_eq_bot`, `not_mulEquiv_directProd_abelian` |
| [AutomorphismsLemmas.lean](Papers/arxiv_1005_5506/AutomorphismsLemmas.lean) | Maximal-ideal characterization, induced $\mathrm{Aut}(\mathcal{L})$ map, unipotent polynomial lemma, inner reduction, normality of $\mathrm{Inn}(\mathscr{L})$ | `idealI_unique_maximal_iff`, `lemma5`, `lemma9`, `exists_inn_mul_fix_L0`, `aut_decomp_of_mu_ne_zero`, `aut_decomp_of_mu_eq_zero`, `innSubgroup_normal` |
| [Automorphisms.lean](Papers/arxiv_1005_5506/Automorphisms.lean) | Explicit subgroup isomorphisms, outer semidirect groups, full $\mathrm{Aut}(\mathscr{L})$ classification, non-vacuity across all five regimes | `lemma_auto`, `OuterGroupNegTwo`, `OuterGroupNegOne`, `OuterGroupOne`, `autMulEquiv_of_mu_ne_zero`, `autMulEquiv_negTwo`, `autMulEquiv_negOne`, `autMulEquiv_one`, `autMulEquiv_mu_zero_generic`, `automorphism_classification`, `automorphism_nonVacuity` |
