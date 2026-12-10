# Formalization of `arXiv:1008.2505` — *Introduction to Co-Split Lie Algebras*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Introduction to co-split Lie algebras*
- **Authors**: Limeng Xia and Naihong Hu
- **Source**: [`arXiv:1008.2505v1`](https://arxiv.org/abs/1008.2505v1) (*Algebras and Representation Theory* **14** (1) (2011), 191–199, DOI: [10.1007/s10468-009-9183-0](https://doi.org/10.1007/s10468-009-9183-0))
- **Umbrella module**: `Papers.«arxiv-1008.2505»` (`Papers/arxiv-1008.2505.lean`)

## Formalization Notes

All formalizable theorem, proposition, and lemma statements in Limeng Xia and Naihong Hu,
*"Introduction to co-split Lie algebras"* (`arXiv:1008.2505v1`) hold as stated. We record one
intermediate proof-step discrepancy in Section 6, together with its compiling counterexample and
repaired proof:

1. **Section 6, Step 3, proof of Lemma 6.1 (`main.tex`, lines 352–358, `arXiv:1008.2505v1`)**:
   - **Source text**: Given a non-trivial $n$-dimensional irreducible representation
     $\rho : L \hookrightarrow \mathfrak{sl}_n(\mathbb{C})$ with $(,)_B$-orthogonal decomposition
     $\mathfrak{sl}_n(\mathbb{C}) = \rho(L) \oplus M$ and restricted cobracket
     $\delta_{\mathrm{res}} = \mathrm{Proj}^{\mathfrak{sl}_n \otimes \mathfrak{sl}_n}_{\rho(L) \otimes \rho(L)} \circ \delta|_{\rho(L)}$,
     the proof deduces the identity
     $$(1 \otimes \delta_{\mathrm{res}}) \circ \delta_{\mathrm{res}} =
       \mathrm{Proj}^{\mathfrak{sl}_n^{\otimes 3}}_{\rho(L)^{\otimes 3}} \circ
       [(1 \otimes \delta) \circ \delta]|_{\rho(L)}$$
     from the intermediate subspace containment (line 357)
     $$(1 \otimes \delta) \circ \delta(\rho(L)) \subseteq
       \rho(L) \otimes \rho(L) \otimes \rho(L) + \rho(L) \otimes M \otimes M +
       M \otimes \rho(L) \otimes M + M \otimes M \otimes \rho(L).$$
   - **Note**: Because $\delta(\rho(L)) \subseteq \rho(L) \otimes \rho(L) + M \otimes M$
     while $\delta(M)$ has components in $\rho(L) \otimes M + M \otimes \rho(L) + M \otimes M$,
     applying $1 \otimes \delta$ to the $M \otimes M$ part of $\delta(\rho(x))$ produces a
     generally nonvanishing $M \otimes M \otimes M$ component whenever $[M, M]$ is not orthogonal
     to $[M, \rho(L)]$. Concretely, pairing $(1 \otimes \delta)(\delta(X))$ with
     $B^{-1}(a) \otimes B^{-1}(b) \otimes B^{-1}(c)$ equals
     $(4n^2)^{-1} \mathrm{tr}([a, X][c, b])$
     (`LieAlgebra.SpecialLinear.tripleTracePair_lTensor_slCobracket`).
   - **Compiling counterexamples (`Papers/arxiv_1008_2505/ErrataWitness.lean`)**:
     - **Non-type-$A$ simple Lie algebras (matching lines 313–314, *"rather than of type $A$"*)**:
       For *any* finite-dimensional complex simple Lie algebra $L$ with $\dim_{\mathbb{C}} L \ge 4$
       (hence every non-type-$A$ complex simple Lie algebra), its irreducible adjoint representation
       $\rho : L \hookrightarrow \mathfrak{sl}_n(\mathbb{C})$ ($n = \dim_{\mathbb{C}} L$) in a
       Killing-orthonormal basis maps $L$ into skew-symmetric matrices, so every symmetric traceless
       matrix lies in $M = \rho(L)^\perp$; if $(1 \otimes \delta)(\delta(\rho(L)))$ lay in the
       four-summand subspace of line 357, Schur's lemma on the irreducible adjoint module would
       force $[M, M] \subseteq \rho(L)$, placing all $\binom{n}{2}$ skew-symmetric basis matrices in
       $\rho(L)$ and contradicting $n < \binom{n}{2}$ for $n \ge 4$
       (`LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`).
       Instantiating on the $28$-dimensional complex simple Lie algebra
       `LieAlgebra.Orthogonal.typeD (Fin 4) ℂ` ($\mathfrak{so}_8(\mathbb{C})$ of type $D_4$, proved
       not isomorphic to any $\mathfrak{sl}_m(\mathbb{C})$ in
       `LieAlgebra.SpecialLinear.not_nonempty_lieEquiv_typeD_fin4_sl`) gives a concrete non-type-$A$
       counterexample satisfying every standing and local assumption of Section 6, Steps 1–4
       (`LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`).
     - **Explicit $4 \times 4$ matrix illustration**: On the $4$-dimensional irreducible
       representation $\rho : \mathfrak{sl}_2(\mathbb{C}) \hookrightarrow \mathfrak{sl}_4(\mathbb{C})$
       acting on $\mathrm{Sym}^3(\mathbb{C}^2)$ (`LieAlgebra.SpecialLinear.sl2Sym3Embed`), the
       traceless matrices $a = E_{0,2}$, $b = E_{2,0}$, and $c = \mathrm{diag}(1, -1, -1, 1)$ all
       lie in $M = \rho(\mathfrak{sl}_2(\mathbb{C}))^\perp$, and pairing
       $(1 \otimes \delta)(\delta(\rho(H)))$ against $(a, b, c)$ yields $8 / 64 = 1 / 8 \ne 0$
       (`LieAlgebra.SpecialLinear.not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3`).
   - **Resolution (`Papers/arxiv_1008_2505/CoSplitting.lean`)**: Lemma 6.1 itself holds
     unconditionally because $1 \otimes \delta_{\mathrm{res}}$ kills the $M \otimes M$ summand of
     $\delta(\rho(x))$ before the second application of $\delta$ (equivalently,
     $\delta_{\mathrm{res}} = (2nc)^{-1} \delta_\kappa$ is a scalar multiple of the intrinsic
     Killing cobracket `LieAlgebra.killingCobracket`, proved in
     `LieAlgebra.SpecialLinear.deltaRes_eq_smul_killingCobracket` and
     `LieAlgebra.SpecialLinear.deltaResLieCoalgebra`).

## Source & Attribution

- **Title**: *Introduction to co-split Lie algebras*
- **Author(s)**: Limeng Xia and Naihong Hu
- **Source**: [https://arxiv.org/abs/1008.2505v1](https://arxiv.org/abs/1008.2505v1) (staged source record: `arXiv:1008.2505v1`, 2010-08-15; journal publication: *Algebras and Representation Theory* **14** (1) (2011), 191–199, DOI: [https://doi.org/10.1007/s10468-009-9183-0](https://doi.org/10.1007/s10468-009-9183-0))
- **Copyright**: Copyright © 2010 Limeng Xia and Naihong Hu (retained by the original author(s) / copyright holder(s) under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 without warranties of any kind, subject to its disclaimer of warranties and limitation of liability (Sections 5–6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1008.2505.lean` and `Papers/arxiv-1008.2505/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, propositions, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:1008.2505v1` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported
`megatheorem` axioms and zero open-conjecture hypotheses.

1. **Lie Coalgebras, Lie Bialgebras, Scaled Duals, and Co-Split Lie Algebras (`Defs.lean`)**:
   - Formalizes the threefold left-cyclic permutation $\xi : u \otimes (v \otimes w) \mapsto v \otimes (w \otimes u)$ (`TensorProduct.cyclicPermLeft`), Lie coalgebra identities `(Lc1)` and `(Lc2)`, linearized Lie bracket `LieAlgebra.bracketTensor`, and Lie bialgebras `LieAlgebra.IsLieBialgebra` (`(Lb1)`–`(Lb3)`).
   - Proves Lemma 2.1 (`LieAlgebra.dualCobracket`, `LieAlgebra.dualLieCoalgebra`: scaled dual Lie coalgebra on $L^*$ for finite-dimensional $L$) and Lemma 2.2 (`LieCoalgebra.scaledDualBracket`, `LieCoalgebra.ScaledDual`: scaled dual Lie algebra on $C^*$, generalized to arbitrary Lie coalgebras over $2$-torsion-free commutative rings without finite-dimensionality restrictions).
   - Formalizes co-split Lie algebras (`LieAlgebra.IsCoSplitLieAlgebra`, $[\cdot,\cdot] \circ \delta = \mathrm{id}_L$) and weak co-split Lie algebras (`LieAlgebra.IsWeakCoSplitLieAlgebra`, where $[\cdot,\cdot] \circ \delta$ is represented by an invertible diagonal matrix in some basis), proving $[L, L] = L$ (Remark 3.1) and contravariant duality $(L^*, \delta^*, [\cdot,\cdot]^*)$ for both co-split and weak co-split Lie algebras (Remark 3.2).
2. **Type $A$ Co-Split Lie Algebras, Dual Isomorphism, Killing Form, and Adjoint Factorization (`TypeA.lean`)**:
   - Constructs the cobracket $\delta$ (`LieAlgebra.SpecialLinear.slCobracket`) on $\mathfrak{sl}_m(K)$ over any field $K$ of characteristic zero ($m \ge 1$, specializing to $m = n + 1$ and $K = \mathbb{C}$) and proves its well-definedness and explicit off-diagonal/diagonal formulas on $E_{i,j}$ ($i \ne j$) and $E_{i,i} - E_{j,j}$ (Proposition 4.1).
   - Proves Theorem 4.1 (`slLieCoalgebra`: $(\mathfrak{sl}_m(K), \delta)$ is a Lie coalgebra) and Theorem 4.2 (`sl_isCoSplitLieAlgebra`, `slComplex_isCoSplitLieAlgebra`: $(\mathfrak{sl}_{n+1}(\mathbb{C}), [\cdot,\cdot], \delta)$ is a co-split Lie algebra).
   - Proves Theorem 5.1 (`slScaledDualLieEquiv`: $((\mathfrak{sl}_m)^*, -2m\delta^*) \simeq \mathfrak{sl}_m$ via $B : f_{i,j} \mapsto E_{j,i}$), Theorem 5.2 (`killingForm_eq_smul_slFormB`, `slFormB_eq_inv_smul_killingForm`: $(x, y)_B = B^{-1}(x)(y) = \mathrm{tr}(x y)$ equals $(2m)^{-1}$ times the Killing form), and Theorem 5.3 (`ad_eq_smul_tensorDualEndEquiv_comp_slCobracket`: $\mathrm{ad} = 2m \, \eta \circ (\mathrm{id} \otimes B^{-1}) \circ \delta$).
3. **Co-Splitting Theorem for Simple and Semisimple Lie Algebras (`CoSplitting.lean`, `ErrataWitness.lean`)**:
   - Constructs the intrinsic Killing cobracket $\delta_\kappa(x) = \sum_i [x, b_i] \otimes b^i$ (`LieAlgebra.killingCobracket`, `LieAlgebra.killingLieCoalgebra`) on any finite-dimensional Lie algebra with nondegenerate Killing form, proving $[\cdot,\cdot] \circ \delta_\kappa = \mathrm{id}_L$ (`isCoSplitLieAlgebra_of_isKilling`) and $\mathrm{ad} = \eta \circ (\mathrm{id} \otimes \kappa) \circ \delta_\kappa$ (`ad_eq_tensorDualEndEquiv_comp_killingCobracket`).
   - Proves Theorem 6.1 and Remark 6.1 (`exists_isCoSplitLieAlgebra_of_isSimple`, `exists_isCoSplitLieAlgebra_of_isSemisimple`, and their $\mathbb{C}$ specializations): every finite-dimensional simple or semisimple Lie algebra over a field of characteristic zero admits a co-split Lie algebra structure.
   - Formalizes Steps 1–4 of Section 6 for faithful representations $\rho : L \hookrightarrow \mathfrak{sl}_m(K)$: automatic injectivity and nonzero Killing-to-trace form ratio $c \ne 0$ for simple $L$ over algebraically closed fields (`exists_ne_zero_hasFormRatio_of_isSimple`, Step 1), $\rho(L)$-stability and direct-sum splitting $\mathfrak{sl}_m = \rho(L) \oplus M$ (`orthoCompl_lie_mem`, `isCompl_range_orthoCompl`, Step 2), the restricted cobracket $\delta_{\mathrm{res}}$ and its identity $\delta_{\mathrm{res}} = (2mc)^{-1} \delta_\kappa$ (`deltaRes_eq_smul_killingCobracket`), Lemma 6.1 (`deltaResLieCoalgebra`), Lemma 6.2 (`bracketTensor_comp_deltaRes`, `exists_ne_zero_bracketTensor_comp_deltaRes`), and Theorem 6.2 (`ad_eq_smul_tensorDualEndEquiv_comp_deltaRes`, `tensorDualEndEquiv_deltaRes_eq_zero_of_mem_orthoCompl`, `ad_eq_smul_tensorDualEndEquiv_comp_deltaRes_add`).
   - Exhibits concrete non-degenerate complex simple witnesses of type $D_4$ ($\mathfrak{so}_8(\mathbb{C})$, `exists_isCoSplitLieAlgebra_typeD_fin4_complex`) and type $A_2$ ($\mathfrak{sl}_3(\mathbb{C})$, `exists_isCoSplitLieAlgebra_sl3_complex`), plus genuine-carrier counterexamples (`ErrataWitness.lean`) on non-type-$A$ simple Lie algebras (`exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`, `exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`, and `not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3`) for an intermediate subspace containment in Step 3.

## Build

```bash
lake build
```

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:1008.2505v1`) | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Sec. 2, $\tau, \xi$, `(Lc1)`–`(Lc2)`, `(Lb1)`–`(Lb3)` | `Defs.lean` | `TensorProduct.cyclicPermLeft`, `LieCoalgebra.id_add_comm_comp_cobracket`, `LieCoalgebra.cyclicSumLeft_comp_lTensor_cobracket`, `LieAlgebra.bracketTensor`, `LieAlgebra.IsLieBialgebra` |
| Sec. 2, Lemma 2.1 | `Defs.lean` | `LieAlgebra.dualCobracket`, `LieAlgebra.dualDistrib_dualCobracket`, `LieAlgebra.dualLieCoalgebra` |
| Sec. 2, Lemma 2.2 | `Defs.lean` | `LieCoalgebra.scaledDualBracket`, `LieCoalgebra.ScaledDual`, `LieCoalgebra.ScaledDual.instLieRing`, `LieCoalgebra.ScaledDual.instLieAlgebra` |
| Sec. 3, Definition 3.1 | `Defs.lean` | `LieAlgebra.IsCoSplitLieAlgebra`, `LieAlgebra.IsWeakCoSplitLieAlgebra`, `LieAlgebra.isWeakCoSplitLieAlgebra_iff_exists_basis_smul` |
| Sec. 3, Remark 3.1 | `Defs.lean` | `LieAlgebra.derivedSeries_one_eq_top_of_isCoSplitLieAlgebra`, `LieAlgebra.derivedSeries_one_eq_top_of_isWeakCoSplitLieAlgebra` |
| Sec. 3, Remark 3.2 | `Defs.lean` | `LieAlgebra.dualLieCoalgebraOfDual`, `LieAlgebra.dualBracketTensor_comp_dualCobracket`, `LieAlgebra.isCoSplitLieAlgebra_dual_of_isCoSplitLieAlgebra`, `LieAlgebra.isWeakCoSplitLieAlgebra_dual_of_isWeakCoSplitLieAlgebra` |
| Sec. 4, Proposition 4.1 | `TypeA.lean` | `LieAlgebra.SpecialLinear.glCobracket`, `LieAlgebra.SpecialLinear.slCobracket`, `LieAlgebra.SpecialLinear.map_incl_slCobracket`, `LieAlgebra.SpecialLinear.slCobracket_single_ne`, `LieAlgebra.SpecialLinear.slCobracket_singleSubSingle` |
| Sec. 4, Theorem 4.1 | `TypeA.lean` | `LieAlgebra.SpecialLinear.slLieCoalgebra` |
| Sec. 4, Theorem 4.2 | `TypeA.lean` | `LieAlgebra.SpecialLinear.sl_isCoSplitLieAlgebra`, `LieAlgebra.SpecialLinear.slComplex_isCoSplitLieAlgebra` |
| Sec. 5, Theorem 5.1 & Remark 5.1 | `TypeA.lean` | `LieAlgebra.SpecialLinear.slDualEquiv`, `LieAlgebra.SpecialLinear.slDualEquiv_slCoordFunctional_ne`, `LieAlgebra.SpecialLinear.slDualEquiv_slCoordFunctional_diag`, `LieAlgebra.SpecialLinear.slScaledDualLieEquiv` |
| Sec. 5, Theorem 5.2 | `TypeA.lean` | `LieAlgebra.SpecialLinear.slFormB`, `LieAlgebra.SpecialLinear.killingForm_eq_smul_slFormB`, `LieAlgebra.SpecialLinear.slFormB_eq_inv_smul_killingForm` |
| Sec. 5, Theorem 5.3 | `TypeA.lean` | `LieAlgebra.SpecialLinear.tensorDualEndEquiv`, `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_slCobracket` |
| Sec. 6, Theorem 6.1 | `CoSplitting.lean` | `LieAlgebra.killingCobracket`, `LieAlgebra.killingLieCoalgebra`, `LieAlgebra.isCoSplitLieAlgebra_of_isKilling`, `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSimple`, `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSimple`, `LieAlgebra.exists_isCoSplitLieAlgebra_typeD_fin4_complex` |
| Sec. 6, Steps 1–2 | `CoSplitting.lean` | `LieAlgebra.SpecialLinear.exists_ne_zero_hasFormRatio_of_isSimple`, `LieAlgebra.SpecialLinear.orthoCompl`, `LieAlgebra.SpecialLinear.orthoCompl_lie_mem`, `LieAlgebra.SpecialLinear.isCompl_range_orthoCompl` |
| Sec. 6, Step 3 & Lemma 6.1 | `CoSplitting.lean`, `ErrataWitness.lean` | `LieAlgebra.SpecialLinear.deltaRes`, `LieAlgebra.SpecialLinear.deltaRes_eq_smul_killingCobracket`, `LieAlgebra.SpecialLinear.deltaResLieCoalgebra`, `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`, `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`, `LieAlgebra.SpecialLinear.not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3` |
| Sec. 6, Step 4 & Lemma 6.2 | `CoSplitting.lean` | `LieAlgebra.SpecialLinear.bracketTensor_comp_deltaRes`, `LieAlgebra.SpecialLinear.exists_ne_zero_bracketTensor_comp_deltaRes` |
| Sec. 6, Theorem 6.2 | `CoSplitting.lean` | `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes`, `LieAlgebra.SpecialLinear.tensorDualEndEquiv_deltaRes_eq_zero_of_mem_orthoCompl`, `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes_add` |
| Sec. 6, Remark 6.1 | `CoSplitting.lean` | `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSemisimple`, `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSemisimple` |
