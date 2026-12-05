# Classical and Intuitionistic Subexponential Logics are Equally Expressive (`arXiv:1006.3134`)

## Source & Attribution

- **Title**: *Classical and Intuitionistic Subexponential Logics are Equally Expressive*
- **Author(s)**: Kaustuv Chaudhuri
- **Copyright**: Copyright © 2010 Kaustuv Chaudhuri (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1006.3134 (`arXiv:1006.3134`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, focused and unfocused sequent calculi, synthetic soundness and completeness facts, focally adequate encodings, and corollaries from Kaustuv Chaudhuri, *"Classical and Intuitionistic Subexponential Logics are Equally Expressive"* (`arXiv:1006.3134`), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live inside `namespace Papers.arxiv_1006_3134` and are exported via `Papers/arxiv_1006_3134.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1006_3134/Syntax.lean` | Subexponential signatures (`SubexpSig`, `SigIso`, `IsLinMinimal`, `IsUnrTop`), familiar instances (`mallSig`, `llSig`, `clSig`), polarised CSL/ISL syntax, open synthetic derivations, and levels of adequacy (`GloballyAdequate`, `Adequate`, `FocallyAdequate`). |
| `Papers/arxiv_1006_3134/Context.lean` | Proof-relevant tracked context permutations (`PermT`), membership (`MemT`), selection (`Select`), unrestrictedness (`AllUnr`), and multiplicative context splitting (`CtxSplit`) with explicit equivalences. |
| `Papers/arxiv_1006_3134/CSL.lean` | Figure 1 focused classical subexponential logic (`CProof`), compositional active decomposition (`cActivePremises`), synthetic rules (`CSynthRule`), and equivalence with `CSynthProof`. |
| `Papers/arxiv_1006_3134/CSLSoundness.lean` | Unfocused classical sequent calculus (`CUnfocused`), synthetic soundness (`csl_synthetic_soundness`), and boundary counterexamples for non-minimal `lin` and incomparable unrestricted zones. |
| `Papers/arxiv_1006_3134/CSLCompletenessBase.lean` | `CtxSplit` structural laws, height-indexed `CProvN`, and height-preserving permutation, unrestricted weakening, and unrestricted contraction. |
| `Papers/arxiv_1006_3134/CSLCompletenessLift.lean` | Height-preserving zone monotonicity (`cProvN_liftL`, `cProvN_liftR`) and focused `η`-identity (`cFocusR_id`, `cFocusL_id`). |
| `Papers/arxiv_1006_3134/CSLCompletenessSyncBase.lean` | Same-zone passive replacement, unary synchronous rule admissibility (`plusR₁`, `plusR₂`, `withL₁`, `withL₂`), and all-unrestricted replacement helpers for CSL. |
| `Papers/arxiv_1006_3134/CSLCompletenessSync.lean` | Binary synchronous rule admissibility (`cProv_tensR`, `cProv_parL`, `cProv_impL`) for CSL. |
| `Papers/arxiv_1006_3134/CSLCompleteness.lean` | Active-phase compilation and full synthetic completeness for CSL (`csl_synthetic_completeness`, `csl_sound_and_complete_iff`, familiar instances). |
| `Papers/arxiv_1006_3134/ISL.lean` | Figure 2 focused intuitionistic subexponential logic (`IProof`), synthetic rules (`ISynthRule`), unfocused `IUnfocused`, and synthetic soundness (`isl_synthetic_soundness`). |
| `Papers/arxiv_1006_3134/ISLCompletenessBase.lean` | Height-indexed `IProvN`, structural rules (permutation, weakening, contraction, left/right zone lifting), and unary synchronous rule admissibility for ISL. |
| `Papers/arxiv_1006_3134/ISLCompletenessSync.lean` | Binary synchronous rule admissibility (`iProv_tensR`, `iProv_impL`) for ISL. |
| `Papers/arxiv_1006_3134/ISLCompleteness.lean` | Active-phase compilation and full synthetic completeness for ISL (`isl_synthetic_completeness_passive`, `isl_synthetic_completeness_activeR`, `isl_sound_and_complete_iff`, familiar instances). |
| `Papers/arxiv_1006_3134/ClassicalToIntuitionisticBase.lean` | Section 3.1 encoding (`encCslToIslNeutral`, literal variant `litCslToIslNeutral`), context splitting equivalences, and focused-phase bijections (`cFocusREquivI`, `cFocusLEquivI`). |
| `Papers/arxiv_1006_3134/ClassicalToIntuitionistic.lean` | Section 3.1 focal adequacy (`cslToIsl_focallyAdequate`), familiar-instance corollaries, literal-encoding agreement on strictly polarised sequents, and counterexamples to naive atomic `!_z p` encoding. |
| `Papers/arxiv_1006_3134/IntuitionisticToClassicalBase.lean` | Section 3.2 signature splitting (`splitSig`, `splitSigRight`), `splitSig_isEmpty_iso_llSig`, `splitSigRightClIsoLL`, 8-part translation (`encIslToCslNeutral`), blocking lemma, and focused-phase bijections (`iFocusREquivC`, `iFocusLEquivC`). |
| `Papers/arxiv_1006_3134/IntuitionisticToClassical.lean` | Section 3.2 focal adequacy (`islToCsl_focallyAdequate_anyLin`, `islToCsl_focallyAdequate`), signature-isomorphism transport (`csl_sigIso_focallyAdequate`), Corollary `il_in_cll_focallyAdequate`, bidirectional composition, and concrete witnesses. |

## Paper-to-Lean Mapping

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1006_3134.*`) |
| :--- | :--- |
| Definition 1: Levels of adequacy (`main.tex:331-362`) | `GloballyAdequate`, `Adequate`, `SynthOpenDeriv`, `SynthProof`, `SynthPartialDeriv` |
| Definition 2 (`defn:focadq`): Focal adequacy (`main.tex:364-391`) | `FocallyAdequate`, `focallyAdequate_openDerivEquiv`, `focallyAdequate_synthProofEquiv`, `focallyAdequate_globallyAdequate` |
| Notation 3 & Definition 4: Polarised CSL syntax & subexponential signature (`main.tex:404-478`) | `SubexpSig`, `CPos`, `CNeg`, `CNPlus`, `CPMinus`, `CFormula`, `CNeutral`, `CSeq` |
| Figure 1 (`fig:csl-rules`): Focused CSL sequent calculus (`main.tex:480-667`) | `CProof`, `CFocusR`, `CFocusL`, `CSynthRule`, `cProof_nonempty_iff_cSynthProof` |
| Fact 6: CSL synthetic soundness and completeness (`main.tex:723-733`) | `CUnfocused`, `csl_synthetic_soundness`, `csl_synthetic_completeness`, `csl_synthetic_completeness_neutral`, `csl_sound_and_complete_iff` |
| Fact 7 (`defn:csl-fam`): Familiar instances (`mall`, `ll`, `l`, `main.tex:738-750`) | `SubexpSig.mallSig`, `SubexpSig.llSig`, `SubexpSig.clSig`, `mall_csl_sound_and_complete_iff`, `cll_csl_sound_and_complete_iff`, `cl_csl_sound_and_complete_iff` |
| Definition 8 (`defn:int-res`): Intuitionistic restriction & ISL syntax (`main.tex:762-798`) | `IPos`, `INeg`, `INPlus`, `IPMinus`, `IFormula`, `INeutral`, `IActiveRight`, `ISeq` |
| Figure 2 (`fig:isl-rules`): Focused ISL sequent calculus (`main.tex:800-954`) | `IProof`, `IFocusR`, `IFocusL`, `ISynthRule`, `iProof_nonempty_iff_iSynthProof` |
| Fact 9: ISL synthetic soundness and completeness (`main.tex:961-971`) | `IUnfocused`, `isl_synthetic_soundness`, `isl_synthetic_completeness_passive`, `isl_synthetic_completeness_activeR`, `isl_synthetic_completeness_neutral`, `isl_sound_and_complete_iff` |
| Definitions 10 & 11 (`defn:trans-csl-isl`, `defn:csl-isl`): Classical-in-intuitionistic encoding (`main.tex:1038-1093`) | `encRF`, `encLF`, `encLP`, `encRP`, `encLAPos`, `encLA`, `encRANeg`, `encRA`, `encCslToIslNeutral`, `litCslToIslNeutral` |
| Theorem 12 (`thm:csl-isl`): Focal adequacy of CSL in ISL (`main.tex:1095-1213`) | `cslToIsl_focallyAdequate`, `cslToIsl_literal_ruleEquiv`, `cslToIsl_openDerivEquiv`, `cslToIsl_synthProofEquiv`, `cslToIsl_globallyAdequate`, `cslToIsl_rawProof_iff` |
| Corollary 13: MALL, CLL, and CL in their intuitionistic restrictions (`main.tex:1215-1232`) | `mall_cslToIsl_focallyAdequate`, `cll_cslToIsl_focallyAdequate`, `cl_cslToIsl_focallyAdequate` |
| Definition 14 (`defn:sig-split`): Signature splitting (`main.tex:1279-1300`) | `SplitSide`, `splitPreorder`, `splitLe_iff_reflTransGen`, `splitSigWithLin`, `splitSig`, `splitSigRight`, `splitSigRightClIsoLL` |
| Definitions 15 & 16 (`defn:trans-isl-csl`, `defn:isl-csl`): Intuitionistic-in-classical encoding (`main.tex:1321-1408`) | `trRF`, `trLF`, `trLP`, `trRP`, `trLAPos`, `trLA`, `trRANeg`, `trRA`, `encIslToCslNeutralWithLin`, `encIslToCslNeutral` |
| Theorem 17 (`thm:isl-csl`): Focal adequacy of ISL in split CSL (`main.tex:1416-1546`) | `islToCsl_focallyAdequate_anyLin`, `islToCsl_focallyAdequate`, `islToCsl_openDerivEquiv`, `islToCsl_synthProofEquiv`, `islToCsl_globallyAdequate`, `islToCsl_rawProof_iff` |
| Corollary 18 (`thm:il-cll`): Intuitionistic logic in classical linear logic (`main.tex:1551-1571`) | `csl_sigIso_focallyAdequate`, `encIlToCllNeutral`, `il_in_cll_focallyAdequate`, `il_in_cll_openDerivEquiv`, `il_in_cll_synthProofEquiv`, `il_in_cll_globallyAdequate`, `il_in_cll_rawProof_iff` |
| Mutual expressivity (Section 1 & Section 4, `main.tex:291-330, 1573-1593`) | `focallyAdequate_comp`, `csl_via_isl_focallyAdequate`, `isl_via_csl_focallyAdequate` |

## Formalization Notes

Three minor technical points arise when formalizing `arXiv:1006.3134` directly from `main.tex`; in each case we provide a compiling witness or counterexample under standard Lean axioms together with the corresponding sharp theorem.

1. **Order conditions on subexponential signatures for synthetic completeness (`main.tex:425-443`, `723-733`, `961-971`)**:
   In `main.tex:425-443`, a subexponential signature `⟨Z, ≤, lin, U⟩` only specifies that `U` is upward-closed under `≤`. Without assuming that `lin` is `≤`-minimal (`SubexpSig.IsLinMinimal`) and that every unrestricted zone lies above every zone (`SubexpSig.IsUnrTop`), unrestricted weakening and cut/completeness fail in literal Figure 1:
   - `Papers.arxiv_1006_3134.csl_unrestricted_weakening_counterexample` constructs `incompUnrSig` (two incomparable unrestricted zones `unr₁, unr₂` above `lin`) where `⊢ (unr₂, !_{unr₂} ⊤)` has a Figure 1 proof, while `(unr₁, n) ⊢ (unr₂, !_{unr₂} ⊤)` has no Figure 1 proof because the `bangR` side condition `unr₂ ≤ unr₁` fails.
   - `Papers.arxiv_1006_3134.csl_cut_counterexample_nonminimal_lin` constructs `nonMinLinSig` (a restricted zone `below < lin`) where, for `A = !_{below} ?_{below} p`, both `(below, p) ⊢ [A]` and `· ; A ⊢ · ; (lin, !_{lin} p)` have Figure 1 proofs, whereas `(below, p) ⊢ (lin, !_{lin} p)` has no Figure 1 proof because `lin ≰ below`.
   Both `SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop` hold for every standard instance (`mallSig`, `llSig`, `clSig`, and `splitSigRight`), and under these two conditions both CSL and ISL synthetic completeness (`csl_synthetic_completeness`, `isl_synthetic_completeness_passive`, `isl_synthetic_completeness_activeR`) are proved in full. Synthetic soundness (`csl_synthetic_soundness`, `isl_synthetic_soundness`) and both focal adequacy theorems (`cslToIsl_focallyAdequate`, `islToCsl_focallyAdequate`) hold unconditionally for arbitrary `SubexpSig`.

2. **Atomic arguments of `!_z` and `?_z` in Definition 10 (`defn:trans-csl-isl`, `main.tex:1038-1068`, `1095-1232`)**:
   The syntax in `main.tex:453-456` allows positive atoms inside `!_z p` (via `N⁺ ::= N | p`) and negative atoms inside `?_z n` (via `P⁻ ::= P | n`), whereas the literal equations in Definition 10 (`defn:trans-csl-isl`, `main.tex:1049-1052, 1061-1064`) treat `!_z N⁺` and `?_z P⁻` uniformly via right/left active translation. Applying those literal clauses to `!_z p` fails focal adequacy in MALL on `· ⊢ (lin, !_{lin} p)` (`Papers.arxiv_1006_3134.naiveBangPos_fails_focal_adequacy_mall`) and fails global adequacy in CLL on `· ⊢ (unr, !_{unr} p), (unr, !_{lin} (p ⊸ ⊥))` (`Papers.arxiv_1006_3134.naiveBangPos_fails_global_adequacy_cll`, where the CSL sequent and its polarity-aware ISL encoding are both provable while the literal naive ISL encoding is unprovable). Our polarity-aware encoding (`encCslToIslNeutral`) handles the atomic subcases `!_z p` and `?_z n` directly, agrees verbatim with the literal `defn:trans-csl-isl` encoding on all strictly polarised sequents (`encCslToIslNeutral_eq_lit_of_strict`, `cslToIsl_literal_ruleEquiv`), and achieves focal adequacy on the entire CSL grammar (`cslToIsl_focallyAdequate`).

3. **Working-zone choice in signature splitting for Corollary 18 (`thm:il-cll`, `main.tex:1279-1300`, `1551-1571`)**:
   In Definition 14 (`defn:sig-split`, `main.tex:1288`), the split signature selects `lin̂ = (lin, l)`. For classical logic `clSig` (`Z = {lin}`, `U = {lin}`), this makes the working zone `(lin, l)` unrestricted, whereas `llSig` has a restricted working zone `lin ∉ U`; consequently `splitSig clSig` is not isomorphic to `llSig` (`Papers.arxiv_1006_3134.splitSig_isEmpty_iso_llSig`). Because the focal adequacy proof of Theorem 17 (`thm:isl-csl`) works uniformly for any choice of working zone (`islToCsl_focallyAdequate_anyLin`), choosing the restricted right-copy working zone `(lin, r)` (`splitSigRight`) yields an exact signature isomorphism `Papers.arxiv_1006_3134.splitSigRightClIsoLL` with `llSig` (and preserves `IsLinMinimal` and `IsUnrTop`), establishing Corollary 18 (`thm:il-cll`, `il_in_cll_focallyAdequate`) into `llSig` directly. In addition, two minor typographical slips in Definitions 15–16 (`defn:trans-isl-csl` / `defn:isl-csl`: `main.tex:1365` typesetting `!_{(lin,r)} a` where the negative right-active dual is `?_{(lin,r)} n`, and `main.tex:1403, 1406` writing `\zra` for the left-active context `\zla`) are resolved in `IntuitionisticToClassicalBase.lean`.
