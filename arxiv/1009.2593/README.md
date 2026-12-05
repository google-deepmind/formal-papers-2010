# Formalization of *Remarks on the Sequential Products* (`arXiv:1009.2593v1`)

This folder contains a Lean 4 formalization of Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on the Sequential Products* (`arXiv:1009.2593v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

All sound preliminaries, `Lemma 1.1`, Shen and Wu's characterization (`Theorem 1`), the Liu–Wu non-standard sequential product family, and the pointwise unitary conjugation identity from the proof of `Theorem 2` (`main.tex:232-243`) are proved in Lean 4. However, **`Theorem 2` (`main.tex:224-227`) is false** and has been formally refuted on `EuclideanSpace ℂ (Fin 2)` under all standing and local hypotheses of the paper (see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes)). An unqualified background Lüders composition formula (`main.tex:97-98`) is also refuted by a two-dimensional counterexample (including on a unit-trace density operator) and repaired under commutativity.

## Source & Attribution

- **Title**: *Remarks on the Sequential Products*
- **Author(s)**: Liu Weihua, Wu Zhaoqi, Wu Junde
- **Copyright**: Copyright © 2010 Liu Weihua, Wu Zhaoqi, Wu Junde (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1009.2593 (`arXiv:1009.2593v1`); arXiv math-ph (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **`Theorem 2`** (`main.tex:224-227`, `arXiv:1009.2593v1`; proof at `main.tex:232-243`): refuted on `EuclideanSpace ℂ (Fin 2)` under all standing and local hypotheses of the paper (jointly witnessed by `Papers.arxiv_1009_2593.nonvacuity_theorem2_standing_hypotheses`) via `Papers.arxiv_1009_2593.refute_theorem2_unitary_conj` (no single unitary `U` satisfies `(liuWuSeqProd A B).1 = U ∘L (standardSeqProd A B).1 ∘L U.adjoint` for all `A, B`), `Papers.arxiv_1009_2593.refute_theorem2_unitary_equiv` (no unitary `U` satisfies `U ∘L (standardSeqProd A B).1 ∘L U.adjoint = (liuWuSeqProd (U A U^*) (U B U^*)).1` for all `A, B`), and `Papers.arxiv_1009_2593.refute_theorem2_sequentialEquiv` (no bijective `QuantumLogic.SequentialHom` exists from `(HilbertEffect (EuclideanSpace ℂ (Fin 2)), standardSeqProd)` to `(HilbertEffect (EuclideanSpace ℂ (Fin 2)), liuWuSeqProd)`). While the proof establishes $A \diamond B = U_A (A \circ B) U_A^*$ for each fixed $A$ and an $A$-dependent unitary operator $U_A$ (`Papers.arxiv_1009_2593.generalSeqProd_eq_pointwise_unitary_conj`, `Papers.arxiv_1009_2593.exists_pointwise_unitary_conj`), $U_A$ varies with $A$ and no uniform unitary equivalence or abstract sequential isomorphism exists. See [Formalization Notes](#formalization-notes).
- **Unqualified Lüders composition formula** (`main.tex:97-98`, `arXiv:1009.2593v1`): the unconditioned claim $\Phi_L^B \circ \Phi_L^A = \Phi_L^{A^{1/2} B A^{1/2}}$ is refuted for non-commuting effects in `Papers.arxiv_1009_2593.luedersOp_comp_ne_example` (and on a unit-trace density operator in `Papers.arxiv_1009_2593.luedersOp_comp_ne_density_example`) and repaired under `Commute A.1 B.1` in `Papers.arxiv_1009_2593.luedersOp_comp_eq_of_commute`. See [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted `Theorem 2`): none (`Theorem 2` is the final numbered result of `main.tex`).

## Module Map & Key Declarations

- [`Papers/arxiv_1009_2593.lean`](Papers/arxiv_1009_2593/): Umbrella module re-exporting all submodules below.
- [`Papers/arxiv_1009_2593/Defs.lean`](Papers/arxiv_1009_2593/Defs.lean):
  - `HilbertEffect H`: quantum effects `Set.Icc (0 : H →L[ℂ] H) 1`, with scoped `Zero`, `One`, complement `HilbertEffect.compl`, commuting product `HilbertEffect.commMul`, and partial orthogonal sum `HilbertEffect.effectOadd` (`main.tex:69-74`).
  - `luedersOp`, `standardSeqProd`, `opFun`, `generalSeqProd`, and `SatisfiesSeqAxioms`: generalized Lüders operations, Gudder's standard sequential product, functional calculus evaluation, generalized sequential products, and axioms `(S1)`–`(S5)` (`main.tex:91-124`, `163-167`).
- [`Papers/arxiv_1009_2593/EffectStructure.lean`](Papers/arxiv_1009_2593/EffectStructure.lean):
  - `HilbertEffect.instEffectAlgebra`, `instSequentialEffectAlgebra`, `isSharp_hilbertEffect_iff`: canonical `QuantumLogic.EffectAlgebra` and `QuantumLogic.SequentialEffectAlgebra` structures on `HilbertEffect H`, and characterization of sharp effects as orthogonal projections (`main.tex:73-75`, `99-124`).
  - `standardSeqProd_comm_iff`, `satisfiesSeqAxioms_iff_sequentialEffectAlgebra`, and `opFun` algebraic properties (`main.tex:105-124`).
- [`Papers/arxiv_1009_2593/Lemma1.lean`](Papers/arxiv_1009_2593/Lemma1.lean):
  - `SeqCondI`, `SeqCondII`, `lemma1_1_part1`–`lemma1_1_part3`, `lemma1_1`, `generalSeqProdEffect`, and `generalSeqProd_comm_iff`: Shen–Wu spectral norm and phase conditions `(i)`–`(ii)`, `Lemma 1.1`, and generalized Gudder–Nagy commutativity (`main.tex:173-217`).
- [`Papers/arxiv_1009_2593/Theorem1.lean`](Papers/arxiv_1009_2593/Theorem1.lean):
  - `satisfiesSeqAxioms_generalSeqProdEffect`, `theorem1`: Shen and Wu's characterization of generalized sequential products satisfying `(S1)`–`(S5)` (`main.tex:163-179`).
  - `liuWuPowFun`, `liuWuSeqFun`, `liuWuSeqProd`, `satisfiesSeqAxioms_liuWuSeqProd`, `liuWuSeqProd_ne_standardSeqProd`: the Liu–Wu product $A \diamond_1 B = A^{1/2} A^i B A^{-i} A^{1/2}$, verified to satisfy `(S1)`–`(S5)` and strictly differ from `standardSeqProd` on `EuclideanSpace ℂ (Fin 2)` (`main.tex:131-138`).
- [`Papers/arxiv_1009_2593/PointwiseUnitary.lean`](Papers/arxiv_1009_2593/PointwiseUnitary.lean):
  - `pointwisePhaseUnitary`, `commute_pointwisePhaseUnitary`, `pointwisePhaseUnitary_mem_unitary`, `opFun_eq_cfcSqrt_comp_pointwisePhaseUnitary`, `generalSeqProd_eq_pointwise_unitary_conj`, `exists_pointwise_unitary_conj`: the effect-dependent unitary $U_A$ and pointwise identity $A \diamond B = U_A (A \circ B) U_A^*$ (`main.tex:232-243`).
- [`Papers/arxiv_1009_2593/UnitaryRefutation.lean`](Papers/arxiv_1009_2593/UnitaryRefutation.lean):
  - `unitaryConjEffect`, `standardSeqProd_unitaryConjEffect`, `refute_theorem2_unitary_conj`, `refute_theorem2_unitary_equiv`: refutations of uniform unitary conjugation and unitary equivalence for `Theorem 2` (`main.tex:224-227`).
- [`Papers/arxiv_1009_2593/Theorem2.lean`](Papers/arxiv_1009_2593/Theorem2.lean):
  - `liuWuSequentialEffectAlgebra`, `refute_theorem2_sequentialEquiv`, `nonvacuity_theorem2_standing_hypotheses`: formal refutation of sequential effect algebra isomorphism for `Theorem 2` and non-vacuity witness (`main.tex:224-227`).
  - `luedersOp_comp_eq_of_commute`, `luedersOp_comp_ne_example`, `luedersOp_comp_ne_density_example`: sharp repair and counterexamples (including on a unit-trace density operator) for the Lüders composition claim (`main.tex:97-98`).

## Formalization Notes

### Mathematical Errata for `arXiv:1009.2593v1`

This document records mathematical discrepancies found during the Lean 4 formalization of Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on the Sequential Products* (`arXiv:1009.2593v1`, `main.tex`), together with formal counterexamples and repairs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. `Theorem 2` (`main.tex:224-227`, proof at `main.tex:232-243`) — Irreparably False

### Source statement
`Theorem 2` (`main.tex:224-227`, `arXiv:1009.2593v1`) states that for a finite-dimensional complex Hilbert space $H$, the generalized sequential product $A \diamond B = f_A(A) B f_A(A)^*$ on $(\mathcal{E}(H), 0, I, \oplus)$ (satisfying `(S1)`–`(S5)` via conditions `(i)` and `(ii)` of `Theorem 1`) is unitarily equivalent to Gudder's standard sequential product $A \circ B = A^{1/2} B A^{1/2}$.

### Mathematical discrepancy
In the proof (`main.tex:232-243`), for a fixed effect $A = \sum_{k=1}^n \lambda_k E_k$ with $\lambda_k > 0$ and pairwise orthogonal projections $\{E_k\}_{k=1}^n$, the authors use condition `(i)` ($|f_A(\lambda_k)| = \sqrt{\lambda_k}$) to write $f_A(\lambda_k) = \sqrt{\lambda_k} e^{i\theta_k}$, set $E_0 = I - \sum_{k=1}^n E_k$, and construct
$$U_A = \sum_{k=1}^n e^{i\theta_k} E_k + E_0.$$
That operator is unitary, commutes with $A$, and satisfies $f_A(A) = A^{1/2} U_A$, yielding the pointwise identity
$$A \diamond B = U_A (A \circ B) U_A^* \qquad \text{for all } B \in \mathcal{E}(H)$$
(formalized in `Papers.arxiv_1009_2593.generalSeqProd_eq_pointwise_unitary_conj`).

However, $U_A$ depends essentially on $A$. Its existence for each individual $A$ does not yield a single $A$-independent unitary operator $U$ satisfying $A \diamond B = U (A \circ B) U^*$ or $U (A \circ B) U^* = (U A U^*) \diamond (U B U^*)$, nor does it guarantee any sequential effect algebra isomorphism $(\mathcal{E}(H), \circ) \cong (\mathcal{E}(H), \diamond)$.

On $H = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), the Liu–Wu sequential product $A \diamond_1 B = A^{1/2} A^i B A^{-i} A^{1/2}$ (`liuWuSeqProd`) satisfies all standing and local hypotheses of `Theorem 2` (`Papers.arxiv_1009_2593.nonvacuity_theorem2_standing_hypotheses`), yet fails every interpretation of `Theorem 2`:

1. **No uniform unitary conjugation** (`Papers.arxiv_1009_2593.refute_theorem2_unitary_conj`): no unitary operator $U$ satisfies $(A \diamond_1 B) = U (A \circ B) U^*$ for all $A, B \in \mathcal{E}(\mathbb{C}^2)$. Setting $B = I$ forces $U$ to commute with every effect, hence $U = cI$, reducing the relation to $\diamond_1 = \circ$, which is false for $A_0 = \mathrm{diag}(1, e^{-\pi/2})$ and $Q = |+\rangle\langle +|$.
2. **No unitary equivalence** (`Papers.arxiv_1009_2593.refute_theorem2_unitary_equiv`): no unitary operator $U$ satisfies $U (A \circ B) U^* = (U A U^*) \diamond_1 (U B U^*)$ for all $A, B \in \mathcal{E}(\mathbb{C}^2)$, because conjugation commutes with `standardSeqProd` (`standardSeqProd_unitaryConjEffect`) and conjugating the pair $(A_0, Q)$ by $U^*$ again reduces to $\diamond_1 = \circ$.
3. **No sequential effect algebra isomorphism** (`Papers.arxiv_1009_2593.refute_theorem2_sequentialEquiv`): no bijective `QuantumLogic.SequentialHom` $\Phi : (\mathcal{E}(\mathbb{C}^2), \circ) \to (\mathcal{E}(\mathbb{C}^2), \diamond_1)$ exists at all. Any such bijection preserves sharp projections, scalar multiples on $[0,1]$, orthogonal sums, and transition probabilities $|\langle u, v \rangle|^2$ between rank-one projections; applying $\Phi$ to $A_0 = P_0 + d P_1$ ($d = e^{-\pi/2}$) and $Q = |+\rangle\langle +|$ gives conflicting values $(1+\sqrt{d})^2/4 \neq (1+d)/4$ for $\langle v', \Phi(A_0 \circ Q) v'\rangle$.

### Formal status
- Valid pointwise conjugation from the proof: `Papers.arxiv_1009_2593.pointwisePhaseUnitary_mem_unitary`, `Papers.arxiv_1009_2593.opFun_eq_cfcSqrt_comp_pointwisePhaseUnitary`, `Papers.arxiv_1009_2593.generalSeqProd_eq_pointwise_unitary_conj`, `Papers.arxiv_1009_2593.exists_pointwise_unitary_conj`.
- Standing-hypothesis non-vacuity witness: `Papers.arxiv_1009_2593.nonvacuity_theorem2_standing_hypotheses`.
- Formal refutations: `Papers.arxiv_1009_2593.refute_theorem2_unitary_conj`, `Papers.arxiv_1009_2593.refute_theorem2_unitary_equiv`, `Papers.arxiv_1009_2593.refute_theorem2_sequentialEquiv`.
- Downstream results omitted (depend on `Theorem 2`): none (`Theorem 2` is the final numbered result of `main.tex`).

### 2. Background Lüders Composition Formula (`main.tex:97-98`) — Missing Commutativity Hypothesis

### Source statement
At `main.tex:97-98` (`arXiv:1009.2593v1`), the paper writes that for arbitrary effects $A, B \in \mathcal{E}(H)$, $\Phi_L^B \circ \Phi_L^A = \Phi_L^{A^{1/2} B A^{1/2}}$.

### Mathematical discrepancy and repair
Evaluating both sides on $T = I$ gives $B^{1/2} A B^{1/2}$ on the left and $A^{1/2} B A^{1/2}$ on the right, which agree for all $T$ when $A$ and $B$ commute (`Commute A.1 B.1`), since $(A^{1/2} B^{1/2})^2 = A B = A^{1/2} B A^{1/2}$, and fail in general when $A$ and $B$ do not commute (by the Gudder–Nagy theorem, `standardSeqProd_comm_iff`).

- **Counterexamples** (`Papers.arxiv_1009_2593.luedersOp_comp_ne_example`, `Papers.arxiv_1009_2593.luedersOp_comp_ne_density_example`): on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), taking $A = |e_0\rangle\langle e_0|$, $B = |+\rangle\langle +|$ (`finTwoProjB0`), and $T = I$, $\langle e_1, \Phi_L^B(\Phi_L^A(I)) e_1\rangle = 1/4$ whereas $\langle e_1, \Phi_L^{A \circ B}(I) e_1\rangle = 0$; scaling to the unit-trace density operator $W = \frac{1}{2} I \in \mathcal{S}(\mathbb{C}^2)$ ($\mathrm{tr}(W) = 1$) gives $1/8 \neq 0$.
- **Sharp repair** (`Papers.arxiv_1009_2593.luedersOp_comp_eq_of_commute`): assuming `Commute A.1 B.1`, `luedersOp B (luedersOp A T) = luedersOp (standardSeqProd A B) T` holds for every bounded operator `T : H →L[ℂ] H`.
