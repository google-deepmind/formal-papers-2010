module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelei Tian, Jingsong He, Jipeng Cheng, Yi
   Cheng, "Additional symmetries of constrained CKP and BKP hierarchies", arXiv:1007.2701 (v1),
   https://arxiv.org/abs/1007.2701, DOI: https://doi.org/10.1007/s11425-010-4076-6. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_2701.KPHierarchy
public import Papers.arxiv_1007_2701.ConstrainedOperators
public import Papers.arxiv_1007_2701.RankOneFlowPowers
public import Papers.arxiv_1007_2701.ConstrainedFlowCalculus
public import Papers.arxiv_1007_2701.ConstrainedCurvature
public import Papers.arxiv_1007_2701.ConstrainedCKPLax
public import Papers.arxiv_1007_2701.ConstrainedCKPSymmetries
public import Papers.arxiv_1007_2701.ConstrainedBKPLax
public import Papers.arxiv_1007_2701.ConstrainedBKPSymmetries
public import Papers.arxiv_1007_2701.DiffPolyDressing
public import Papers.arxiv_1007_2701.ExamplesAndErrata

/-!
# Additional Symmetries of Constrained CKP and BKP Hierarchies

Formalization of Kelei Tian, Jingsong He, Jipeng Cheng, and Yi Cheng,
*Additional symmetries of constrained CKP and BKP hierarchies*, `arXiv:1007.2701v1`
(`10.1007/s11425-010-4076-6`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1007.2701».KPHierarchy`: Sato dressing `kpDressedLax`, Zakharov–Shabat
  compatibility, Orlov–Shulman operator `orlovShulmanM`, CKP/BKP generators `ckpGenerator` and
  `bkpGenerator`, centerless `W_{1+∞}`, `W^C_{1+∞}`, and `W^B_{1+∞}` brackets, and cKP Lax /
  `ckpXOperator`.
- `Papers.«arxiv-1007.2701».ConstrainedOperators`: rank-one Lax calculus `rankOneLax`, general
  commutator `[X, L]_-`, flow commutativity, and `W_{1+∞}` wave-operator bracket.
- `Papers.«arxiv-1007.2701».RankOneFlowPowers`: iterated Lax/adjoint evaluators, boundary-ideal
  commutation with `intOp`, and inductive `(L^k)_-` power decomposition.
- `Papers.«arxiv-1007.2701».ConstrainedFlowCalculus`: flow calculus on rank-one constrained Lax
  operators, Green's identity, and derivation actions on `L^j(f_α)` and `(L^*)^j(g_α)`.
- `Papers.«arxiv-1007.2701».ConstrainedCurvature`: reduced `Y`-curvature cancellation for
  `W^{cC}_{1+∞}` and `W^{cB}_{1+∞}` and shared dressing-flow helpers.
- `Papers.«arxiv-1007.2701».ConstrainedCKPLax`: `cckpLax`, `(L^k)_-` expansion
  `cckpLax_pow_negPart`, commutant constraint & sufficiency converse, and `cckpYOperator` with
  `Y_k^* = -Y_k`.
- `Papers.«arxiv-1007.2701».ConstrainedCKPSymmetries`: `cckp_orig_addSymm_negPart`,
  `comm_rankOneSum_cckpLax_negPart`, `comm_cckpYOperator_cckpLax_negPart`,
  `cckp_addSymm_eigenfunctions`, wave-operator equivalence, `cckp_addSymm_comm_flows`, and
  `cckp_addSymm_wave_bracket`.
- `Papers.«arxiv-1007.2701».ConstrainedBKPLax`: `cbkpLax`, `(L^k)_-` expansion
  `cbkpLax_pow_negPart`, commutant constraint & sufficiency converse, and `cbkpYOperator` with
  `Y_k^* ∂ = -∂ Y_k`.
- `Papers.«arxiv-1007.2701».ConstrainedBKPSymmetries`: `cbkp_orig_addSymm_negPart`,
  `comm_rankOneSum_cbkpLax_negPart`, `comm_cbkpYOperator_cbkpLax_negPart`,
  `cbkp_addSymm_eigenfunctions`, `cbkp_addSymm_deriv_compat`, wave-operator equivalence,
  `cbkp_addSymm_comm_flows`, and `cbkp_addSymm_wave_bracket`.
- `Papers.«arxiv-1007.2701».DiffPolyDressing`: bivariate polynomial differential algebra
  `(DiffPoly, polyD)` with boundary ideal `polyJ = Ideal.span {E}`, antiderivative `polyIntOp`,
  and triangular Sato dressing `dressedOp L`.
- `Papers.«arxiv-1007.2701».ExamplesAndErrata`: joint non-vacuity witnesses on `(DiffPoly, polyD)`
  at `m = 1, k = 3` and compiling counterexamples to source discrepancies.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`):
  - Section 2 (`\label{KPlaxoperator}` through eq. (2.30), lines 189–397) → `KPHierarchy`.
  - Section 3 (`\label{CKPLaxoperator}` through Theorem 3.3, eqs. (3.1)–(3.18)) →
    `ConstrainedCKPLax`, `ConstrainedCKPSymmetries`, and shared rank-one modules.
  - Section 4 (`\label{BKPLaxoperator}` through Theorem 4.3, eqs. (4.1)–(4.17)) →
    `ConstrainedBKPLax`, `ConstrainedBKPSymmetries`, and shared rank-one modules.

## Formalization notes

- Section 4 Theorem 4.1 (`main.tex:848–875`, eqs. (4.12), (4.14), (4.15)) and `[Y_k, L]_-` display
  (`main.tex:844`): printed sign discrepancies repaired in `ConstrainedBKPSymmetries.lean` and
  refuted by compiling counterexamples in `ExamplesAndErrata.lean`.
- Lemmas 3.2 and 4.2 (`main.tex:478–502, 760–764`): flow compatibility alone yields only the
  commutant identities `[-L, Y_k^* + Y_k] = 0` / `L^*(Y_k^* ∂ + ∂ Y_k) + (Y_k^* ∂ + ∂ Y_k) L = 0`;
  sufficiency converses and negative-order commutant counterexamples (`Y_k = L⁻²` on
  `L = ∂ + E ∂⁻¹` over `(DiffPoly, ∂_T)`) appear in
  `ConstrainedCKPLax.lean`, `ConstrainedBKPLax.lean`, and `ExamplesAndErrata.lean`.
- Minor notational typos (`main.tex:360, 708, 752, 792`): documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1007_2701

end Papers.arxiv_1007_2701
