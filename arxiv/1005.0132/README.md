# When an $\mathscr{S}$-Closed Submodule Is a Direct Summand (`arXiv:1005.0132v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) of **Yongduo Wang and Dejun Wu**, *"When an $\mathscr{S}$-closed submodule is a direct summand"* (`arXiv:1005.0132v1`, 2010).

## Formalization Notes

- **Left vs. right module convention**: In Lean / Mathlib, `[Module R M]` writes scalar action on the left; because every general theorem in `Preliminaries.lean` and `DirectSums.lean` is quantified over an arbitrary associative unital ring `[Ring R]` (without commutativity assumptions), instantiating `R` with `Rᵐᵒᵖ` recovers right $R$-modules directly. In Example 2.4 (`MatrixExample.lean`), both the literal right regular module `(tercanMatrixSubring K)ᵐᵒᵖ` ($R_R$) and the left regular module are formalized explicitly.
- **Routine typographical & standing-assumption conventions**:
  - In Lemma 3.1 (`main.tex` line 271), the conclusion prints $M = D \oplus A' \oplus B'$ where $X$ is intended, matching the final line of the proof ($M = X \oplus A' \oplus A_1'' \oplus B'$, line 290) and its invocation in Theorem 3.2 (line 300); `exists_isCompl_of_isRelOjective_of_isSClosed` states the decomposition with `X`.
  - In Example 2.5 (`main.tex` line 168), failure of `CS` for $M_1 \oplus \mathbb{Z}_{p^n}$ when $M_1$ is torsion-free requires $M_1 \neq 0$ (since $0 \oplus \mathbb{Z}_{p^n} \cong \mathbb{Z}_{p^n}$ is uniform and hence `CS`); `[Nontrivial M₁]` is made explicit in `not_isExtending_int_divisible_prod_zmod_pow`.

## Source & Attribution

- **Title**: *When an $\mathscr{S}$-closed submodule is a direct summand*
- **Authors**: Yongduo Wang and Dejun Wu (Department of Applied Mathematics, Lanzhou University of Technology)
- **Copyright**: Copyright © 2010 Yongduo Wang and Dejun Wu (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/1005.0132 — formalized from version `arXiv:1005.0132v1` (2010-05-02)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal text: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind; see Sections 5 and 6 of `CC BY 3.0` (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 source files (`Papers/arxiv_1005_0132.lean` and `Papers/arxiv_1005_0132/*.lean`) and companion documentation (`Papers/arxiv_1005_0132/README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:1005.0132v1`, translating and verifying the definitions, lemmas, propositions, theorems, corollaries, and examples in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $R$ be an associative unital ring. Following Goodearl and Tercan, a submodule $N \leq M$ is **$\mathscr{S}$-closed** (`Submodule.IsSClosed`) if the quotient $M / N$ is nonsingular (`Module.IsNonsingular`), and a module $M$ is a **`CLS`-module** (`Module.IsCLS`) if every $\mathscr{S}$-closed submodule of $M$ is a direct summand of $M$. Extending (`CS`) modules (`Module.IsExtending`) and Akalan–Birkenmeier–Tercan's Goldie-extending ($\mathscr{G}$-extending) modules (`Module.IsGoldieExtending`) form the strict hierarchy:

$$\text{Extending (CS)} \implies \mathscr{G}\text{-extending} \implies \text{CLS},$$

which collapses to an equivalence when $M$ is nonsingular (Proposition 2.7), while remaining strictly separated in general (Examples 2.4, 2.5, and 2.6).

Every numbered lemma, proposition, theorem, corollary, and example in `arXiv:1005.0132v1` — together with all cited external results used in their proofs (Mohamed–Müller's structure theorems for ojective modules, Akalan–Birkenmeier–Tercan's direct-sum and `(C₁₁)` theorems for $\mathscr{G}$-extending modules, and Goldie-torsion relative injectivity) — is proved under standard Lean axioms over arbitrary associative unital rings `[Ring R]` in both internal (`IsCompl` / `DirectSum.IsInternal`) and external (`Prod` / `DirectSum`) direct-sum formulations, with all paper declarations isolated inside `namespace Papers.arxiv_1005_0132`.

## Module Map & Paper Correspondence

### Reusable Module-Theoretic Foundations (`PaperLib/Algebra/Module/`)

- `PaperLib/Algebra/Module/GoldieExtending.lean`: singular modules (`Module.IsSingular`), the second singular (Goldie-torsion) submodule $Z_2(M)$ (`Module.secondSingularSubmodule`), $\mathscr{S}$-closed submodules (`Submodule.IsSClosed`), `CLS`-modules (`Module.IsCLS`), Goldie-extending modules (`Module.IsGoldieExtending`), uniform and semisimple extending instances, idempotent-lifting ascent, and the Findlay–Lambek rational hull (`TauCeti.IsInjectiveEnvelope.rationalHull`, `Module.rationalHull`).
- `PaperLib/Algebra/Module/RelativeOjective.lean`: Azumaya's $B$-injective modules (`Module.IsRelativelyInjective`), Mohamed–Müller's $A$-ojective and relatively ojective modules (`Module.IsRelOjective`, `Module.IsRelativelyOjective`) including Lemma 6, Theorem 7, and Proposition 8 of Mohamed–Müller (2002), and Akalan–Birkenmeier–Tercan's $B$-ejective modules (`Module.IsRelEjective`) including summand inheritance, semisimple right ejectivity, and finite direct-sum closure on the right.

### Paper Modules (`Papers/arxiv_1005_0132/`, inside `namespace Papers.arxiv_1005_0132`)

- `Papers/arxiv_1005_0132.lean`: top-level module re-exporting all four paper modules below.
- `Papers/arxiv_1005_0132/Preliminaries.lean` — **Section 2 (`Preliminary results`, general statements)**:
  - **Lemma 2.1**: `Papers.arxiv_1005_0132.isCLS_of_isCompl`, `Papers.arxiv_1005_0132.isCLS_fst_of_prod`, `Papers.arxiv_1005_0132.isCLS_snd_of_prod`.
  - **Proposition 2.2**: `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_extend`, `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_coprod_extend`.
  - **Proposition 2.3**: `Papers.arxiv_1005_0132.isCLS_of_isGoldieExtending`.
  - **Proposition 2.7**: `Papers.arxiv_1005_0132.isExtending_tfae_of_isNonsingular`, `Papers.arxiv_1005_0132.isExtending_iff_isCLS_of_isNonsingular`, `Papers.arxiv_1005_0132.isGoldieExtending_iff_isCLS_of_isNonsingular`.
  - **Proposition 2.8**: `Papers.arxiv_1005_0132.isExtending_quotient_of_isSClosed`, `Papers.arxiv_1005_0132.isExtending_quotient_of_singularSubmodule_eq_bot`.
  - **Corollary 2.9**: `Papers.arxiv_1005_0132.isExtending_quotient_of_isGoldieExtending` (generalized from fully invariant submodules $X \unlhd M$ to arbitrary submodules $X \leq M$).
  - **Corollary 2.10**: `Papers.arxiv_1005_0132.isExtending_of_isGoldieExtending_of_isCompl`, `Papers.arxiv_1005_0132.isExtending_fst_of_isGoldieExtending_prod`, `Papers.arxiv_1005_0132.isExtending_snd_of_isGoldieExtending_prod`.
  - **Proposition 2.11**: `Papers.arxiv_1005_0132.isCLS_of_isEssential_of_idempotent_lift`.
  - **Corollary 2.12**: `Papers.arxiv_1005_0132.isCLS_rationalHull`, `Papers.arxiv_1005_0132.isCLS_envelope_rationalHull`.
- `Papers/arxiv_1005_0132/MatrixExample.lean` — **Section 2, Example 2.4**:
  - Smith–Tercan's condition `(C₁₁)` (`Papers.arxiv_1005_0132.HasC11`) and Akalan–Birkenmeier–Tercan Proposition 1.6 (`Papers.arxiv_1005_0132.hasC11_of_isGoldieExtending`).
  - Explicit $2 \times 2$ matrix subring `Papers.arxiv_1005_0132.tercanMatrixSubring K` over an arbitrary field $K$ with $V = K \times K$ (`Papers.arxiv_1005_0132.tercanMatrixRingEquiv`), proving that the right regular module $R_R$ (`(tercanMatrixSubring K)ᵐᵒᵖ`) is a `CLS`-module (`Papers.arxiv_1005_0132.isCLS_tercanMatrixSubring_op`) that fails `(C₁₁)` (`Papers.arxiv_1005_0132.not_hasC11_tercanMatrixSubring_op`) and is therefore not $\mathscr{G}$-extending (`Papers.arxiv_1005_0132.not_isGoldieExtending_tercanMatrixSubring_op`).
- `Papers/arxiv_1005_0132/DirectSums.lean` — **Section 3 (`Direct sums of CLS modules`, Lemma 3.1 – Corollary 3.14)**:
  - Proofs under standard Lean axioms of Akalan–Birkenmeier–Tercan Theorem 3.1 (`Papers.arxiv_1005_0132.isGoldieExtending_prod_of_isRelEjective`) and Goldie-torsion relative injectivity (`Papers.arxiv_1005_0132.isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top`, `Papers.arxiv_1005_0132.isRelativelyInjective_secondSingularSubmodule_of_isExtending_prod`).
  - **Lemma 3.1**: `Papers.arxiv_1005_0132.exists_isCompl_of_isRelOjective_of_isSClosed`, `Papers.arxiv_1005_0132.exists_isCompl_prod_of_isRelOjective_of_isSClosed`.
  - **Theorem 3.2**: `Papers.arxiv_1005_0132.isCLS_of_isCompl_of_isRelativelyOjective`, `Papers.arxiv_1005_0132.isCLS_prod_of_isRelativelyOjective`.
  - **Corollary 3.3**: `Papers.arxiv_1005_0132.isCLS_dfinsupp_iff_of_pairwise_isRelativelyInjective`, `Papers.arxiv_1005_0132.isCLS_of_isInternal_iff_of_pairwise_isRelativelyInjective`.
  - **Lemma 3.4**: `Papers.arxiv_1005_0132.isRelEjective_of_isCompl`, `Papers.arxiv_1005_0132.isRelEjective_fst_of_prod`.
  - **Theorem 3.5**: `Papers.arxiv_1005_0132.isCLS_of_isCompl_of_isRelEjective`, `Papers.arxiv_1005_0132.isCLS_prod_of_isRelEjective`.
  - **Corollary 3.6**: `Papers.arxiv_1005_0132.isCLS_of_isCompl_of_isRelativelyInjective`, `Papers.arxiv_1005_0132.isCLS_prod_of_isRelativelyInjective`.
  - **Corollary 3.7**: `Papers.arxiv_1005_0132.isCLS_dfinsupp_of_lt_isRelEjective`, `Papers.arxiv_1005_0132.isCLS_of_isInternal_of_lt_isRelEjective`.
  - **Corollary 3.8**: `Papers.arxiv_1005_0132.isCLS_iff_of_isCompl_of_injective`, `Papers.arxiv_1005_0132.isCLS_prod_iff_of_injective`, `Papers.arxiv_1005_0132.isCLS_of_isCompl_of_isSemisimpleModule`, `Papers.arxiv_1005_0132.isCLS_prod_of_isSemisimpleModule`.
  - **Corollary 3.9**: `Papers.arxiv_1005_0132.isCLS_iff_exists_isCompl_secondSingularSubmodule`.
  - **Corollaries 3.10–3.14**: `Papers.arxiv_1005_0132.isExtending_prod_of_isNonsingular_of_isRelEjective`, `Papers.arxiv_1005_0132.isExtending_prod_of_isNonsingular_right`, `Papers.arxiv_1005_0132.isExtending_prod_of_isNonsingular_right_of_isRelativelyInjective`, `Papers.arxiv_1005_0132.isExtending_prod_iff_secondSingularSubmodule`, `Papers.arxiv_1005_0132.isExtending_prod_iff_secondSingularSubmodule_of_isRelativelyInjective` (and internal `IsCompl` counterparts).
- `Papers/arxiv_1005_0132/Examples.lean` — **Examples 2.5, 2.6, 3.15 & separation witnesses**:
  - **Example 2.5**: `Papers.arxiv_1005_0132.isUniform_int_zmod_pow`, `Papers.arxiv_1005_0132.isGoldieExtending_int_divisible_prod_zmod_pow`, `Papers.arxiv_1005_0132.isCLS_int_divisible_prod_zmod_pow`, `Papers.arxiv_1005_0132.not_isExtending_int_divisible_prod_zmod_pow` (for nontrivial torsion-free divisible abelian groups $M_1$ and $p^n$ with $p$ prime and $n \geq 1$), and `Papers.arxiv_1005_0132.isCLS_and_not_isExtending_int_rat_prod_zmod_pow` on $\mathbb{Q} \oplus \mathbb{Z}_{p^n}$ ($n \geq 2$).
  - **Example 2.6**: `Papers.arxiv_1005_0132.isGoldieExtending_prod_compositionFactors_rev` and `Papers.arxiv_1005_0132.isCLS_prod_compositionFactors_rev` for finite composition series (`CompositionSeries (Submodule R M₁)`), `Papers.arxiv_1005_0132.isCLS_and_not_isExtending_prod_quotient_of_covBy_of_uniserial` for uniserial modules $M$ with unique composition series $0 \subsetneq V \subsetneq U \subsetneq M$, and concrete instantiation on $\mathbb{Z}_8 \oplus \mathbb{Z}_2$ over $\mathbb{Z}$ (`Papers.arxiv_1005_0132.isCLS_and_not_isExtending_int_zmod_eight_prod_zmod_two`).
  - **Example 3.15 & Tercan `[8, Corollary 13]` refutation**: `Papers.arxiv_1005_0132.tercan_corollary_13_counterexample` and `Papers.arxiv_1005_0132.not_isRelativelyInjective_secondSingularSubmodule_zmod_pow_rat`, proving that $\mathbb{Q}$ and $\mathbb{Z}_{p^n}$ ($n \geq 2$) are uniform (hence `CS`) $\mathbb{Z}$-modules with $\mathbb{Q}$ being $\mathbb{Z}_{p^n}$-injective and $Z_2(\mathbb{Q} \oplus \mathbb{Z}_{p^n})$ being `CS`, while $\mathbb{Q} \oplus \mathbb{Z}_{p^n}$ is not `CS`.
  - **Section 3 separation witnesses**: $\mathbb{Z}_2 \oplus \mathbb{Z}_4$ (inhabiting Theorem 3.2 without $\mathbb{Z}_4$-ejectivity of $\mathbb{Z}_2$), $\mathbb{Q} \oplus \mathbb{Z}_4$ (inhabiting Theorem 3.5 without relative ojectivity), and $(\mathbb{Q}/\mathbb{Z}) \oplus \mathbb{Z}$ (mixed-torsion witness for Corollaries 3.11–3.14).
