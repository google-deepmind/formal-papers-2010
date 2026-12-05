# Formalization of *Shared Rough and Quasi-Isometries of Groups* (`arXiv:1005.5569v1`)

Lean 4 formalization of Andreas Lochmann, *"Shared Rough and Quasi-Isometries of Groups"*
(`arXiv:1005.5569v1`), constructed on canonical shared word-metric, growth, free-group, and
quasi-isometry carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Shared Rough and Quasi-Isometries of Groups*
- **Author(s)**: Andreas Lochmann
- **Copyright**: Copyright © 2010 Andreas Lochmann (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.5569 (`arXiv:1005.5569`, version `arXiv:1005.5569v1`); arXiv math.GR (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every active compiled definition, proposition, lemma, theorem, corollary,
  and mathematical example across Sections 1–5 of `main.tex`
  (omitting only text hidden inside `\ig{...}`, historical remarks, and open questions).
- **Formalization notes & adjustments**: Five compiled claims/examples in `arXiv:1005.5569v1`
  require scoped hypotheses or alternative constructions (each accompanied by a compiling
  genuine-carrier counterexample and verified repair or scoped statement), and four statements
  carry explicit non-degeneracy or formulation clarifications documented in
  [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-1005.5569.lean](Papers/arxiv_1005_5569/): Root umbrella exporting all submodules.
- [CoarseGeometry.lean](Papers/arxiv_1005_5569/CoarseGeometry.lean): Coarse nearness (`AreNear`), `ε`-surjectivity
  (`IsCoarseSurjective`), pair-based `(L, C)`-quasi-isometries (`IsQuasiIsometricPair`), and
  `ε`-rough isometries (`IsRoughIsometry`, `IsRoughlyIsometric`) (Section 1.1, Definitions 1–3).
- [Commensurability.lean](Papers/arxiv_1005_5569/Commensurability.lean): Abstract commensurability (`AreCommensurable`),
  commensurability up to finite kernels (`CommensurableUpToFiniteKernels`), equivalence for
  residually finite groups (`areCommensurable_iff_commensurableUpToFiniteKernels`), and
  bridges between quasi-isometric homomorphisms and Cayley graphs (Section 1.2, Definition 4,
  Propositions 5–6).
- [ExponentialGrowth.lean](Papers/arxiv_1005_5569/ExponentialGrowth.lean): Minimal exponential growth rate
  (`minGrowthRate`), uniform exponential growth (`HasUniformExponentialGrowth`),
  `minGrowthRate (FreeGroup α) = 2 * card α - 1`, rough-isometry invariance
  (`growthRate_eq_of_isRoughIsometry`), and `F₂` vs. `F₄` / `F₃` growth examples (Section 2,
  Definition 7, Proposition 8, Lemma 9, Example 10).
- [FreeGroupTreeBijection.lean](Papers/arxiv_1005_5569/FreeGroupTreeBijection.lean),
  [FreeGroupsRoughIsometry.lean](Papers/arxiv_1005_5569/FreeGroupsRoughIsometry.lean): Regular-tree rough-isometry
  bijection `T_{4,7} ≃ T_{8,7}`, `S₂' = {a^{±1..3}, b^{±1..3}}` monochromatic run-chunking on
  `F₂`, and explicit rough-isometry existence between `F₂` and `F₄` (Section 2, Example 10).
- [FiniteKernelQuotients.lean](Papers/arxiv_1005_5569/FiniteKernelQuotients.lean): `1`-isometry and
  diameter-bounded rough isometry onto finite-kernel quotients and enlarged generating sets
  (Section 3, Propositions 11–12).
- [SharedDefs.lean](Papers/arxiv_1005_5569/SharedDefs.lean): Generating families (`symmGenFamilies`, `asymGenFamilies`,
  `finiteGenFamilies`), shared isometry subgroups, and uniform rough/quasi-isometry monoids
  (Section 4, Definition 13).
- [UniformQuotients.lean](Papers/arxiv_1005_5569/UniformQuotients.lean): Quotient monoids `UQIsomQuotient`,
  `URIsomQuotient` (groups when `𝔖` is finite and nonempty), finite-family isomorphism with
  `Metric.QuasiIsometryGroup`, optimality (`IsOptimal`, `IsQuasiOptimal`,
  `HasOptimalSeparation`), and semi-shared quasi-isometries (Sections 4–5, Definitions 13, 21, 26).
- [SharedIsometries.lean](Papers/arxiv_1005_5569/SharedIsometries.lean): Theorem 14 parts (A)–(D) and
  fine-isometry transfer Lemma 19 (Section 4).
- [SharedIsometriesExamples.lean](Papers/arxiv_1005_5569/SharedIsometriesExamples.lean): Worked examples for Theorem 14
  and Lemma 19 on `(ℤ ∗ ℤ) × ℤ`, `(ZMod 2)^n`, `G₀ ⋊ C₂`, `ℤ ⋊ ℤ`, and `(ℤ, ℤ ⋊ C₂, ℤ × C₂)`
  (Section 4, Examples 15–18, 20).
- [OptimalFamilies.lean](Papers/arxiv_1005_5569/OptimalFamilies.lean): Optimality Lemma (Lemma 22), Euler-totient
  torsion bounds (Example 23), and optimal separating families on `ℤ` and `ℤ^d` (Example 25,
  Section 5A).
- [FreeGroupCommuting.lean](Papers/arxiv_1005_5569/FreeGroupCommuting.lean),
  [FreeGroupNonCommuting.lean](Papers/arxiv_1005_5569/FreeGroupNonCommuting.lean),
  [OptimalFreeGroup.lean](Papers/arxiv_1005_5569/OptimalFreeGroup.lean): Repaired two-sided delayed-generation optimal
  separating family on `FreeGroup α` (`2 ≤ card α`) (Section 5A, Example 24).
- [SemiShared.lean](Papers/arxiv_1005_5569/SemiShared.lean): Theorem 27, Lemma 28, Theorem 29 (Case (1) and repaired
  Case (2)), Corollary 30, `ℤ ⋊ C₄` (Example 31), and a joint non-vacuous witness (Section 5B).
- [ErrataWitnesses.lean](Papers/arxiv_1005_5569/ErrataWitnesses.lean), [ErrataSemiShared.lean](Papers/arxiv_1005_5569/ErrataSemiShared.lean):
  Standalone genuine-carrier counterexamples for the five statement discrepancies documented in
  [Formalization Notes](#formalization-notes).

## Formalization Notes

The following notes record statement discrepancies and boundary/formulation adjustments between
the Lean 4 formalization and the compiled statements in `main.tex`
(`arXiv:1005.5569v1`, Andreas Lochmann, *Shared Rough and Quasi-Isometries of Groups*). Numbering
uses the paper's compiled shared counter (`Definition 1` through `Example 31`, excluding blocks
hidden inside `\ig{...}`).

### 1. Example 10 — Finite-Index Embeddings of $F_4$ into $F_2$ (Section 2, lines 404–416)

- **Claim in source**: For any finite-index embedding $\pi : F_4 \hookrightarrow F_2$ and free
  generating sets $S_2, S_4$ of $F_2, F_4$, setting $S := S_2 \cup \pi(S_4)$ makes $\pi$ a rough
  isometry between $\mathrm{Cay}(F_2, S)$ and $\mathrm{Cay}(F_4, S_4)$.
- **Discrepancy**: Because $\pi$ is a group homomorphism, elements of $F_4$ can have shorter
  factorizations in $S_2 \cup \pi(S_4)$ than in $S_4$ by conjugating or rewriting with letters of
  $S_2$. Taking the standard index-3 Schreier embedding $\pi(x_0) = a^3$, $\pi(x_1) = b$,
  $\pi(x_2) = a b a^{-1}$, $\pi(x_3) = a^2 b a^{-2}$ (`schreierF4ToF2`), the words
  $w_n := (x_0 x_1 x_0^{-1} x_2)^n$ satisfy $\|w_n\|_{S_4} = 4n$ while
  $\pi(w_n) = a (\pi(x_3)\pi(x_1))^n a^{-1}$ has $\|\pi(w_n)\|_S \le 2n + 2$, giving unbounded
  additive distortion $\ge 2n - 2$.
- **Formalization**:
  - Counterexample: [`not_isRoughIsometry_schreierF4ToF2`](Papers/arxiv_1005_5569/ErrataWitnesses.lean) in
    `Papers/arxiv-1005.5569/ErrataWitnesses.lean`.
  - Repair for $F_2$ and $F_4$: [`exists_isRoughIsometry_freeGroup_finTwo_finFour`](Papers/arxiv_1005_5569/FreeGroupsRoughIsometry.lean)
    and [`exists_isRoughlyIsometric_freeGroup_finTwo_finFour`](Papers/arxiv_1005_5569/FreeGroupsRoughIsometry.lean) in
    `Papers/arxiv-1005.5569/FreeGroupsRoughIsometry.lean` establish the existential rough-isometry
    claim via `finTwoCubeGenFinset = {a^{±1}, a^{±2}, a^{±3}, b^{±1}, b^{±2}, b^{±3}}` and a
    $5$-isometry through `Tree47`.
  - Additional sibling for $F_2$ and $F_3$:
    [`exists_isRoughIsometry_one_freeGroup_finThree_finTwo`](Papers/arxiv_1005_5569/ExponentialGrowth.lean) uses
    $H_2 = \mathrm{evenLengthSubgroup}(F_2) \simeq F_3$ with $S'_2 := B_{S_2}(2)$ and
    $S_3 := H_2 \cap S'_2$, yielding a $1$-isometry while $(F_2, S_2)$ remains non-roughly
    isometric to any Cayley graph of $F_3$.

### 2. Example 18 — General Semidirect Example `G₀ ⋊ H` (Section 4, lines 826–850)

- **Claim in source**: For any finitely generated abelian group $G_0$, finitely generated group $H$
  with generating set $S_H$ avoiding squares/conjugation relations and having $h_0 \in S_H$ with
  $h_0^4 \neq e$, and nontrivial $\alpha : H \to C_2$ acting by inversion, selecting a minimal
  subsystem $S \subset S_H \cup \{g h_0 : g \in S_0\}$ satisfies Theorem 14(B) and yields
  $\mathrm{Isom}_{\mathfrak{S}_{\mathrm{sym}}}(G_0 \rtimes H) \cong G_0 \rtimes H$.
- **Discrepancy**:
  1. When $G_0 = C_2$ and $H = \mathbb{Z}$ with the nontrivial parity homomorphism $\alpha$
     (`ex18CounterAlpha`), inversion on $C_2$ is trivial, so $G_0 \rtimes H \cong \mathbb{Z} \times C_2$
     is abelian while $\mathrm{Isom}_{\mathfrak{S}_{\mathrm{sym}}}(G_0 \rtimes H) \cong (\mathbb{Z} \rtimes C_2) \times C_2$
     is non-abelian.
  2. Even for $\mathbb{Z} \rtimes \mathbb{Z}$ (`ZSemiZ`), the literal set
     $S_H \cup \{g h_0 : g \in S_0\} = \{y^{\pm 1}, (x y)^{\pm 1}\}$ is symmetrically minimal and
     cannot be pruned further, yet violates condition (2) of Theorem 14(B) because
     $y^2 ((xy)^{-1})^2 = 1$.
- **Formalization**:
  - Counterexamples: [`ex18Counter_hypotheses`](Papers/arxiv_1005_5569/ErrataWitnesses.lean),
    [`ex18Counter_sharedIsomSubgroup_not_mulEquiv`](Papers/arxiv_1005_5569/ErrataWitnesses.lean),
    [`zSemiZLiteralGenSet_symm_minimal`](Papers/arxiv_1005_5569/ErrataWitnesses.lean), and
    [`not_isBartholdiGenSet_zSemiZLiteralGenSet`](Papers/arxiv_1005_5569/ErrataWitnesses.lean) in
    `Papers/arxiv-1005.5569/ErrataWitnesses.lean`.
  - Repair on $\mathbb{Z} \rtimes \mathbb{Z}$: [`zSemiZ_sharedIsomMulEquiv`](Papers/arxiv_1005_5569/SharedIsometriesExamples.lean)
    verifies Theorem 14(B) using $S' = \{y^{\pm 1}, (x y^2)^{\pm 1}\}$ in
    `Papers/arxiv-1005.5569/SharedIsometriesExamples.lean`.

### 3. Example 24 — One-Sided Delayed Generation in Free Groups (Section 5, lines 1028–1047)

- **Claim in source**: For $F_n = \langle S_0 \rangle$ ($n \ge 2$) and $P = \max(R, \|h\|_{S_0})$,
  the one-sided family $S(g, h, R) := \{x\} \cup \{x^{(P+1)^j} s_j\}$ keeps $\|h\|_S \ge R$.
- **Discrepancy**:
  1. The explicit formula $P = \max(R, \|h\|_{S_0})$ fails on $F_2 = \langle a, b \rangle$ for
     $g = a$, $h = a^8 b$, $R = 5$: $P = 9$ yields $S = \{a, a^{10} b\}$, and
     $a^{-2}(a^{10} b) = h$ has $S$-length $\le 3 < 5$.
  2. More generally, for $g = a b a^{-1}$, $h = b$, $R = 4$, every one-sided choice
     $\{g, g^{N_a} a, g^{N_b} b\}$ ($N_a, N_b \in \mathbb{N}$) gives
     $(g^{N_a} a)^{-1} g (g^{N_a} a) = b$ of $S$-length $\le 3 < 4$, because left-only exponents
     cancel upon conjugation.
- **Formalization**:
  - Counterexamples: [`freeGroupErrA_wordLength_lt`](Papers/arxiv_1005_5569/ErrataWitnesses.lean) and
    [`freeGroupErrB_wordLength_lt`](Papers/arxiv_1005_5569/ErrataWitnesses.lean) in
    `Papers/arxiv-1005.5569/ErrataWitnesses.lean`.
  - Repair: [`hasOptimalSeparation_freeGroup`](Papers/arxiv_1005_5569/OptimalFreeGroup.lean),
    [`isQuasiOptimal_freeGroup`](Papers/arxiv_1005_5569/OptimalFreeGroup.lean), and
    [`exists_isQuasiOptimal_freeGroup`](Papers/arxiv_1005_5569/OptimalFreeGroup.lean) prove `HasOptimalSeparation` and
    `IsQuasiOptimal` for $F_n$ ($n \ge 2$) via the two-sided delayed-generation family
    $\{g, x\} \cup \{x^{M(a)} s_a x^{M(a)}\}$ with $M(a) = N \cdot (2R + 3)^{e(a)}$ across
    `Papers/arxiv-1005.5569/FreeGroupCommuting.lean`, `FreeGroupNonCommuting.lean`, and
    `OptimalFreeGroup.lean`.

### 4. Theorem 29(2) and Example 31 — Commensurability Criterion and `ℤ ⋊ C₄` (Section 5, lines 1185–1206, 1258, 1418–1466)

- **Claims in source**:
  1. Under Theorem 29(2) (conditions (a)–(f), lines 1192–1206), the source remarks
     `(In particular, G is not abelian.)` (line 1206) and proves $\phi$ must be a homomorphism
     (line 1258).
  2. In Example 31 (lines 1418–1466), for $G = \mathbb{Z} \rtimes C_4$, $H = \mathbb{Z}$,
     $\phi(g, t) = g$, the source claims $S := \{(1, 1), (2, 1)\}$ satisfies the requirements of
     Theorem 29(2) (line 1437).
- **Discrepancies**:
  1. Condition (f) separates generators in $S$ rather than their images $\phi(s)$ in $H$, and does
     not prevent $\phi(s^{-1}) = \phi(s)$ when $s^2 \neq 1$. Taking $G = \mathbb{Z} \times C_2$,
     $\phi = \mathrm{pr}_1$, and $S = \{(1, 0), (1, 1)\}$ satisfies all literal conditions (a)–(f)
     despite $G$ being abelian (`erratum4A_abelian_literalCaseTwo`). Taking
     $G = \mathbb{Z} \rtimes C_4$, $\phi(g, t) = g$, and $S = \{(1, 0), (1, 1)\}$ satisfies every
     hypothesis of Theorem 29(2) (including $\phi(1) = 1$ and $\phi$ being a semi-shared
     $(1, 1)$-quasi-isometry) while $\phi((1, 1)^2) = 0 \neq 2 = \phi(1, 1)^2$, so $\phi$ is not a
     homomorphism (`erratum4B_not_monoidHom_literalCaseTwo`).
  2. In Example 31, for $S = \{(1, 1), (2, 1)\}$, $\phi(S \cup S^{-1})$ contains $1$ and $2$ in
     additive $\mathbb{Z}$, which commute and violate Theorem 29(2)(d)
     (`not_literalSemiSharedCaseTwo_semiSharedErr4CS`).
- **Formalization**:
  - Counterexamples: [`erratum4A_abelian_literalCaseTwo`](Papers/arxiv_1005_5569/ErrataSemiShared.lean),
    [`erratum4B_not_monoidHom_literalCaseTwo`](Papers/arxiv_1005_5569/ErrataSemiShared.lean), and
    [`not_literalSemiSharedCaseTwo_semiSharedErr4CS`](Papers/arxiv_1005_5569/ErrataSemiShared.lean) in
    `Papers/arxiv-1005.5569/ErrataSemiShared.lean`.
  - Repair: [`IsSemiSharedCommensurableGenSet`](Papers/arxiv_1005_5569/SemiShared.lean),
    [`hom_of_semiShared_caseTwo`](Papers/arxiv_1005_5569/SemiShared.lean),
    [`commensurableUpToFiniteKernels_of_semiShared_caseTwo`](Papers/arxiv_1005_5569/SemiShared.lean), and
    [`quotientKerMulEquiv_of_semiShared_caseTwo`](Papers/arxiv_1005_5569/SemiShared.lean) (Corollary 30) in
    `Papers/arxiv-1005.5569/SemiShared.lean` add `φ s⁻¹ ≠ φ s` for `s ∈ S` and image-level
    separation `∀ s ∈ S, ∃ t ∈ S, φ s ≠ φ t ∧ φ s ≠ (φ t)⁻¹`, completing the 16-case proof and
    instantiating Theorem 29(2) and Corollary 30 jointly on `(FreeGroup (Fin 2) × C₂, FreeGroup (Fin 2))`.
    The positive semi-shared $(1, 1)$-quasi-isometry claim of Example 31 for $\mathbb{Z} \rtimes C_4$
    is verified independently in [`zSemiC4_isSemiSharedQuasiIsometryPair`](Papers/arxiv_1005_5569/SemiShared.lean).

### 5. Definition 13 Prose — Quotient Group Structure of `UQIsom_𝔖(G) / Iden_𝔖(G)` (Section 4, lines 639–640)

- **Claim in source**: Composition induces a group structure on
  $\mathrm{UQIsom}_{\mathfrak{S}}(G) / \mathrm{Iden}_{\mathfrak{S}}(G)$ (and
  $\mathrm{URIsom}_{\mathfrak{S}}(G) / \mathrm{Iden}_{\mathfrak{S}}(G)$) for arbitrary generating
  families $\mathfrak{S}$.
- **Discrepancy**: For infinite families $\mathfrak{S}$, a map
  $\eta \in (\lambda, \varepsilon)\text{-}\mathrm{Isom}_{\mathfrak{S}}(G)$ only has a *per-$S$*
  quasi-inverse $\eta'_S$, and need not admit a single uniform quasi-inverse $\psi : G \to G$ with
  $\eta \circ \psi \in \mathrm{Iden}_{\mathfrak{S}}(G)$. On $G = \mathbb{Z} \times \mathbb{Z}$
  with the infinite symmetric family $\mathfrak{S} = \{S_k \mid k \in \mathbb{N}\}$ where
  $S_k = \{\pm(1, 0), \pm(2k, 1)\}$ (word length $\|(x, y)\|_{S_k} = |x - 2ky| + |y|$), the
  doubling map $\eta(x, y) = (2x, 2y)$ (`zzErrDouble`) admits for each $k$ an explicit sheared
  halving quasi-inverse `zzErrHalf k` forming a $(2, 2)$-quasi-isometry pair in $d_{S_k}$, so
  $\eta \in (2, 2)\text{-}\mathrm{Isom}_{\mathfrak{S}}(G) \subseteq \mathrm{UQIsom}_{\mathfrak{S}}(G)$.
  Yet for any $\psi : G \to G$ with $\psi(0, 1) = (a, b)$, parity gives $|1 - 2b| \ge 1$ and
  $d_{S_k}(\eta(\psi(0, 1)), (0, 1)) \ge |2a - 2k(2b - 1)| \ge 2k - 2|a| \to \infty$, so $\eta$ has
  no right inverse in $\mathrm{UQIsom}_{\mathfrak{S}}(G) / \mathrm{Iden}_{\mathfrak{S}}(G)$.
- **Formalization**:
  - Counterexamples: [`zzErrDouble_mem_uniformQuasiIsomSet`](Papers/arxiv_1005_5569/ErrataWitnesses.lean),
    [`zzErrDouble_no_right_inverse_iden`](Papers/arxiv_1005_5569/ErrataWitnesses.lean),
    [`zzErrDouble_no_right_inverse_uQIsomQuotient`](Papers/arxiv_1005_5569/ErrataWitnesses.lean),
    [`zzErrDouble_not_isUnit_uQIsomQuotient`](Papers/arxiv_1005_5569/ErrataWitnesses.lean), and
    [`uQIsomQuotient_not_group_general`](Papers/arxiv_1005_5569/ErrataWitnesses.lean) in
    `Papers/arxiv-1005.5569/ErrataWitnesses.lean`.
  - Valid scope: [`instMonoidUQIsomQuotient`](Papers/arxiv_1005_5569/UniformQuotients.lean) and
    [`instMonoidURIsomQuotient`](Papers/arxiv_1005_5569/UniformQuotients.lean) establish the monoid structure for arbitrary
    families $\mathfrak{S}$, while [`uQIsomQuotientGroupOfFinite`](Papers/arxiv_1005_5569/UniformQuotients.lean) and
    [`uRIsomQuotientGroupOfFinite`](Papers/arxiv_1005_5569/UniformQuotients.lean) prove the group structure when
    $\mathfrak{S}$ is finite and nonempty.

### 6. Proposition 8 — Positive Rank Guard `1 ≤ Fintype.card α` (Section 2, lines 370–381)

- **Context**: Proposition 8 states $\omega(F_n) = 2n - 1$ for the free group $F_n$ on $n$
  generators.
- **Clarified hypothesis**: For $n = 0$, the trivial group $F_0 = \mathrm{FreeGroup}(\emptyset)$
  has $\omega(F_0) = 1 \neq 2 \cdot 0 - 1 = -1$. Both
  [`minGrowthRate_freeGroup`](Papers/arxiv_1005_5569/ExponentialGrowth.lean) and
  [`growthRate_stdGenFinset_eq`](Papers/arxiv_1005_5569/ExponentialGrowth.lean) therefore require the boundary hypothesis
  `1 ≤ Fintype.card α`.

### 7. Theorem 14(C) — Non-Triviality Guard `[Nontrivial G]` (Section 4, lines 669–676)

- **Context**: Theorem 14(C) states that for a finitely generated abelian group $G$ without
  $2$-torsion, $\mathrm{Isom}_{\mathfrak{S}_{\mathrm{sym}}}(G) \cong G \rtimes C_2$.
- **Clarified hypothesis**: For the trivial group $G = \{e\}$, $|G \rtimes C_2| = 2$ whereas
  $|\mathrm{Isom}_{\mathfrak{S}_{\mathrm{sym}}}(G)| = 1$ (the source itself includes "non-trivial"
  in its summary remark on lines 857–860). Accordingly,
  [`sharedSymmIsomMulEquivOfCommNoTwoTorsion`](Papers/arxiv_1005_5569/SharedIsometries.lean) includes `[Nontrivial G]`.
  In Lemma 19 Case (C), [`mulEquiv_of_commNoTwoTorsion_isometry_family`](Papers/arxiv_1005_5569/SharedIsometries.lean)
  handles the trivial case directly via a subsingleton case split and requires no `[Nontrivial]`
  guard.

### 8. Example 23 — Non-Triviality Guard for Finite Groups (Section 5, lines 1016–1026)

- **Context**: Example 23 states that no finite group satisfies Property 22 (`HasOptimalSeparation`)
  because its diameter is bounded.
- **Clarified hypothesis**: The trivial finite group $G = \{e\}$ vacuously satisfies Property 22
  since there are no elements $g, h \in G$ with $g \neq h^{\pm 1}$. Accordingly,
  [`not_hasOptimalSeparation_of_finite`](Papers/arxiv_1005_5569/OptimalFamilies.lean) includes `[Nontrivial G]`; the
  torsion-order bound [`orderOf_mem_of_hasOptimalSeparation`](Papers/arxiv_1005_5569/OptimalFamilies.lean)
  (`orderOf x ∈ {1, 2, 3, 4, 6}`) holds without restriction.

### 9. Example 25 — Property 22 vs. Quasi-Optimality for Free Abelian Groups `ℤ^d` (Section 5, lines 1049–1058)

- **Context**: Example 25 writes that we may define "quasi-optimal generating families for free
  abelian groups" using $S(g, h, R) := \{g, P^2, P^3 + 1\}$ on $\mathbb{Z}$ and extending
  componentwise to $\mathbb{Z}^d$.
- **Clarified formulation**: For every $d \ge 1$, $\mathbb{Z}^d$ is abelian and not of exponent
  $2$, so inversion $x \mapsto x^{-1}$ is a nontrivial shared isometry and Lemma 22 gives
  $\mathrm{UQIsom}_{\mathfrak{S}}(\mathbb{Z}^d) \cong \mathbb{Z}^d \rtimes C_2$; hence
  `IsQuasiOptimal` does not hold for $\mathbb{Z}^d$. What the delayed-generation family actually
  satisfies is Property 22 (`HasOptimalSeparation`), proved in
  [`hasOptimalSeparation_freeAbelian`](Papers/arxiv_1005_5569/OptimalFamilies.lean) ($d = 1$) and
  [`hasOptimalSeparation_freeAbelian_pi`](Papers/arxiv_1005_5569/OptimalFamilies.lean) (arbitrary $d \in \mathbb{N}$).
  For $d \ge 2$, the formalization supplements coordinatewise separating sets with the 2-coordinate
  gadget `freeAbelianPiSepSet2` to handle pairs $g, h \in \mathbb{Z}^d$ whose coordinates are
  proportional in every single coordinate but not globally collinear.
