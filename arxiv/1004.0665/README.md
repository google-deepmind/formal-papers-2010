# Formalization of `arXiv:1004.0665v2`

> This formalization is of Frank Calegari, Kim Morrison, and Noah Snyder (with Appendix A by
> Victor Ostrik), *Cyclotomic integers, fusion categories, and subfactors*, `arXiv:1004.0665v2`
> (published in *Communications in Mathematical Physics* 303(3), 2011, pp. 845–896). Metadata is
> recorded in [`formalization.yaml`](formalization.yaml).

## Source & Attribution

- **Title**: *Cyclotomic integers, fusion categories, and subfactors*
- **Author(s)**: Frank Calegari, Kim Morrison, Noah Snyder (with Appendix A by Victor Ostrik)
- **Copyright**: Copyright © 2010 Frank Calegari, Kim Morrison, Noah Snyder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1004.0665 (`arXiv:1004.0665v2`); DOI: https://doi.org/10.1007/s00220-010-1136-2; Communications in Mathematical Physics: Volume 303, Issue 3 (2011), pp. 845-896
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All modules live under `Papers/arxiv_1004_0665/` in `namespace Papers.arxiv_1004_0665` and compile
`sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The
computer enumerations of Sections 4.2, 6, 8 and 10.1 are evaluated by the Lean kernel (`decide`),
without `native_decide` or external solvers.

The number-theoretic content of the paper (Sections 2 and 4 to 11) is proved in full. The
statements about fusion categories and subfactors (Section 3 and Theorems 1.0.1, 1.0.3, 1.0.8)
rest on two inputs that are not formalized; see [Scope](#scope).

| Paper statement | Lean declaration | Hypotheses beyond the paper's |
| :--- | :--- | :--- |
| Theorem 1.0.5 (small houses of real cyclotomic integers) | `house_classification_of_lt`, `house_mem_exceptionalSmallHouses`, `isGaloisConjugate_exceptional_of_house_lt` (in MainTheorem) | none |
| Theorem 1.0.6 = 11.0.1 (largest eigenvalue of `Γ_n`) | `isDynkinAD_or_adjSpectralRadius_sq_not_abelian` (in Graph/Heights) | none |
| Theorem 10.0.1 (some simple eigenvalue of `Γ_n`) | `isDynkinAD_or_exists_simple_eigenvalue_sq_not_abelian` (in Graph/Galois) | none |
| Theorem 1.0.1 (Frobenius–Perron dimensions in `(2, 76/33]`) | `frobeniusPerronDim_mem_exceptionalSmallHouses` (in Applications) | `ENOCyclotomic C` |
| Theorem 1.0.3 (`Γ_n` is not a principal graph) | `isDynkinAD_or_not_isGraph_extendGraph` (in Applications) | `ENOCyclotomic C`; `PrincipalGraphData` in place of subfactors |
| Theorem 1.0.8 (index in `(4, 4 + 10/33)`) | `PrincipalGraphData.index_eq_of_four_lt_of_lt` (in Applications) | `ENOCyclotomic C`; `PrincipalGraphData` in place of subfactors |

## Scope

- **Etingof–Nikshych–Ostrik (Theorem 3.0.6) is a hypothesis.** `ENOCyclotomic C`
  (`Fusion/Dimension`) is the proposition that every ring homomorphism `K₀(C) → ℂ` takes each
  class `[X]` to a number generating an abelian extension of `ℚ`. It is not proved here; Lemma
  3.0.7, Lemma 3.0.8, Theorems 1.0.1, 1.0.3, 1.0.8 and the principal-graph form of Corollary
  10.1.10 take it as an explicit argument. It is shown to hold for `FDRep ℂ Unit`
  (`enoCyclotomic_fdRepUnit`) and for `FDRep ℂ C₂` with `C₂ = Multiplicative (ZMod 2)`, which has
  two simple classes
  (`enoCyclotomic_fdRepZModTwo`).
- **Subfactors are represented by `PrincipalGraphData C`** (`Subfactor/PrincipalGraph`): an
  object `X` of a fusion category `C`, a finite set of odd vertices, and a matrix `B` of natural
  numbers with `B Bᵀ` equal to the matrix of left multiplication by `[X]` on `K₀(C)`. Its `index`
  is the Frobenius–Perron dimension of `X`, and `D.IsGraph Γ` says that the simple graph `Γ` is
  the bipartite graph of `B`. The principal even part of a finite-depth subfactor gives such
  data, with `X = ₐBₐ`; that passage (von Neumann algebras, bimodules) is not formalized. The
  structure imposes no irreducibility, algebra structure on `X`, connectedness or unitarity, so
  it describes a larger class than subfactors, and theorems quantified over all such data imply
  the paper's statements once that passage is granted. `principalGraphDataA3` is such data on
  `FDRep ℂ C₂`, with `X = 𝟙 ⊞ sign`, index `2` and principal graph `A₃`
  (`principalGraphDataA3_isGraph`).
- **Appendix A is conditional.** `Appendix/TotallyPositive` proves Lemma A.4.2, its converse and
  the dimension identity for `C(g_{G₂}, 3)` outright. Proposition A.4.1, Theorem A.5.1(iii) and
  Proposition A.6.1 (`Appendix/Ostrik`) are proved from the structures `IzumiXuInput` and
  `OstrikCategoryInput`, which package the external inputs (Theorems A.2.1 and A.2.2, the
  conformal embeddings, the existence of `𝒱`, and Theorem A.5.1(i)–(ii)) and are not shown to be
  inhabited. The step `V ⊗ g ≄ g ⊗ V` of Proposition A.6.1 is derived as in the paper from two
  assumed facts about the Drinfeld centre (Mathlib's `CategoryTheory.Center`): the conclusion of
  Lemma 8.49 of Etingof, Nikshych and Ostrik, *On fusion categories*, for `𝒱` (field
  `forget_center_surjective_of_comm`, stated with `IsForgetCenterRationallySurjective`), and
  self-duality of the objects underlying `𝒵(𝒱)` (field `center_obj_self_dual`). `OstrikVRing` is an explicit ring with the
  fusion rules of Proposition A.6.1; it is not shown to be the Grothendieck ring of a category.
- **Not formalized**: Remarks 1.0.2 and Section 3.1 (realization of the five numbers of Theorem
  1.0.1); the norm inequality of Remark 2.0.3; Example A.3.1 and Remark A.4.3; the periodicity
  remark in Example 10.1.9 and the identification of the excepted graphs of Corollary 10.1.10
  with known subfactors; explicit values of the constants called "effective" in Theorems 1.0.3,
  1.0.6, 10.0.1 and 11.0.1 (the Lean statements assert existence). Lemma 11.1.1 is proved only in
  the special case needed, for an archimedean height on algebraic integers (`algIntHeight`).

## Section-to-Lean Map

| Paper | Modules | Key declarations |
| :--- | :--- | :--- |
| **§2** Definitions 2.0.1–2.0.2, Example 2.0.4 | `CyclotomicInteger/Basic`, `CyclotomicInteger/Kronecker`, `CyclotomicInteger/AbelianOverRat`, `CyclotomicInteger/PrimeDecomposition` | `IsCyclotomicInt`, `numRoots`, `house`, `normTrace`, `house_le_two_cases`, `IsAbelianOverRat` |
| **§3** Theorem 3.0.6, Lemmas 3.0.7–3.0.9 | `Fusion/GrothendieckAlgebra`, `Fusion/Dimension`, `Subfactor/PrincipalGraph` | `ENOCyclotomic`, `PrincipalGraphData`, `PrincipalGraphData.isAbelianOverRat_sq_of_finrank_ker_eq_one`, `frobeniusPerronDim_eq_two_or_two_cos_of_le_two`, `PrincipalGraphData.index_eq_four_cos_sq_of_le_four`, `PrincipalGraphData.IsGraph.index_eq` |
| **§4.1** Theorems 4.1.1–4.1.2, Lemma 4.1.3 | `VanishingSums/Minimal`, `VanishingSums/Classification`, `VanishingSums/Primitive`, `VanishingSums/RealSums`, `VanishingSums/RealTenTerm`, `VanishingSums/RealFiveRoots` | `conway_jones_finite`, `minimalVanishing_even_le_ten_classification`, `isMinimalVanishingRootSum_even_le_ten_iff`, `real_numRoots_le_five_cases` |
| **§4.2** Lemmas 4.2.2–4.2.9, Theorems 4.2.6, 4.2.10, Corollary 4.2.12 | `SmallSums/Estimates`, `SmallSums/Lattice`, `SmallSums/Houses`, `SmallSums/FiniteCheck`, `SmallSums/Survivors`, `SmallSums/Classification` | `jacobsthal_sq_le_div_eleven`, `jacobsthal_le_two_fifths_sub_one`, `house_eta3_add_classification`, `fourZeta_classification`, `four_cos_lt_cos_add_cos_of_sq_add_sq_lt`, `four_cos_le_house_of_short_coprime_vector`, `real_numRoots_le_five_classification`, `conjFourExceptions_or_le_house` |
| **§5** Theorem 5.0.13, Lemmas 5.1.1, 5.1.3, 5.1.4, 5.2.1 | `NormalizedTrace/Basic`, `NormalizedTrace/Cassels`, `NormalizedTrace/PrimePower` | `normTrace_lt_of_house_lt`, `three_halves_le_normTrace_of_two_le_numRoots`, `two_le_normTrace_of_three_le_numRoots`, `normTrace_sum_mul_pow_of_sq_dvd`, `prime_pow_conductor_eq_four` |
| **§6** Lemmas 6.0.1, 6.4.1, 6.4.2, cases `X = 1, …, ≥ 7` | `NormalizedTrace/Basic`, `NormalizedTrace/Cassels`, `NormalizedTrace/SquarefreeSmall`, `NormalizedTrace/SquarefreeFiveSix`, `NormalizedTrace/ConductorBound` | `cassels_eq_one`, `cassels_eq_two`, `shift_properties_of_star_eq_neg_add`, `sum_sub_const_mul_pow_primitiveRoot`, `exists_decomp_card_support_le_of_thirteen_le`, `squarefree_prime_ge_11`, `conductor_dvd_420_or_isGaloisConjugate`, `conductor_dvd_420_or_house_eq` |
| **§7** Lemmas 7.0.1–7.0.9, Corollaries 7.0.2, 7.0.4, 7.0.10 | `Cyclotomic84/Field7`, `Cyclotomic84/Field21`, `Cyclotomic84/Field84`, `Cyclotomic84/Real` | `field7_classification_of_normTrace_le_four`, `field21_classification_of_normTrace_lt`, `field21_eq_of_normTrace_lt_nine_fourths`, `field21_normTrace_of_numRoots_eq_two`, `field84_classification_of_normTrace_lt`, `field84_normTrace_ge_or_numRoots_le_five`, `field84_real_classification_of_house_lt` |
| **§8** Theorem 8.0.1 (the prime `p = 5`) | `FinalReduction/Certificates`, `FinalReduction/CheckLambdaNeZero`, `FinalReduction/CheckLambdaZero`, `FinalReduction/XTwoThree`, `FinalReduction/XThreeLambdaZero`, `FinalReduction/XFour` | `final_reduction_X2`, `final_reduction_X3_lam0`, `final_reduction_X3_lam_ne0`, `final_reduction_X4_lam_ne0`, `final_reduction_X4_lam0`, `field420_real_classification_of_house_lt` |
| **§9** Theorem 9.0.1, Corollary 9.0.3, Theorems 9.1.1–9.1.2 | `Discreteness/SmallTrace`, `Discreteness/Loxton` | `classification_of_normTrace_lt_nine_fourths`, `real_classification_of_normTrace_lt_nine_fourths`, `closure_normTraceSet_subset_range_ratCast`, `exists_loxton_function` |
| **§10** Theorem 10.0.1, Lemmas 10.1.1–10.1.5 | `Graph/Extension`, `Graph/SmithRepeat`, `Graph/TraceMann`, `Graph/Galois`, `Graph/Examples/SeventhRoots` | `extendGraph`, `extendRecipPoly_formula`, `extendGraph_interlacing`, `isDynkinAD_or_exists_simple_eigenvalue_sq_not_abelian`, `le_two_mul_card_of_seventhRootsFactor_pow_dvd` |
| **§10.1** Example 10.1.9, Corollary 10.1.10 | `Graph/Examples/Criteria`, `Graph/Examples/ListPoly`, `Graph/Examples/Certificates`, `Graph/Examples/Base`, `Graph/Examples/ThreeFamilies`, `Graph/Examples/ExceptionalPairs`, `Applications` | `sq_adjSpectralRadius_not_cyclotomic_threeFamilies`, `sq_adjSpectralRadius_not_cyclotomic_of_notMem_exceptionalPairs`, `not_isGraph_gamma1`, `not_isGraph_gamma2`, `not_isGraph_gamma3` |
| **§11** Theorem 11.0.1, Lemmas 11.1.1–11.1.4, Corollary 11.1.5 | `Graph/SpectralGap`, `Graph/Heights`, `Discreteness/Loxton` | `aeval_chebyshev_C_add_inv`, `exists_gap_gt_two`, `algIntHeight_rat_le`, `algIntHeight_le_of_aeval_extendRecipPoly_eq_zero`, `natDegree_minpoly_ge_of_aeval_extendRecipPoly_eq_zero`, `normTrace_chebyshev_C_le_five`, `isDynkinAD_or_adjSpectralRadius_sq_not_abelian`, `exists_numRoots_le_of_normTrace_le_five` |
| **§1** Theorems 1.0.1, 1.0.3, 1.0.5, 1.0.8 | `MainTheorem`, `Applications` | see [Overview](#overview) |
| **Appendix A** | `Appendix/TotallyPositive`, `Appendix/Ostrik` | `dim_G2_level3_eq`, `totallyPositive_decomposition_classification`, `IzumiXuInput.simples_and_fusion_rules`, `OstrikCategoryInput.odd_simples`, `OstrikCategoryInput.fusion_rules`, `OstrikVRing` |
| Counterexamples to printed statements | `Errata` | see [Formalization Notes](#formalization-notes) |

## Formalization Notes

The main theorems hold as stated, except that Theorem 1.0.5 (like Example 2.0.4 and Lemma 3.0.8)
must list the boundary value `2` separately (note 1). The other discrepancies in
`arXiv:1004.0665v2` listed below are in intermediate statements and proofs. Each is repaired in
Lean; where a printed statement is refuted, the Lean declaration is named.

1. **Boundary value `2` (Example 2.0.4, Theorem 1.0.5, Lemma 3.0.8).** The paper says that
   `house β ≤ 2` implies `house β = 2 cos(π/n)` for some integer `n`. For `β = 2` (or
   `X = 𝟙 ⊕ 𝟙` in Lemma 3.0.8) the house is `2`, which is not of this form
   (`house_two_ne_two_cos_pi_div`, `frobeniusPerronDim_biprod_unit_ne_two_cos`). The Lean
   statements list `house β = 2` as a separate alternative.

2. **Two printed 8-term sums in Theorem 4.1.2.** The second and third 8-term sums of 30th roots
   of unity contain the cancelling pairs `ζ₆⁵ + ζ₃₀¹⁰ = 0` and `ζ₆ + ζ₃₀²⁰ = 0`, so they are not
   minimal (`printed_second_eight_term_sum_not_minimal`, `printed_third_eight_term_sum_not_minimal`). The
   intended sums are `(ζ₆ + ζ₆⁵)(1 + ζ₅ + ζ₅²) + ζ₅³ + ζ₅⁴` and
   `(ζ₆ + ζ₆⁵)(1 + ζ₅ + ζ₅³) + ζ₅² + ζ₅⁴` (`vanishingSum8b`, `vanishingSum8c`). With these,
   `isMinimalVanishingRootSum_even_le_ten_iff` proves both directions of the classification.

3. **Lemma 4.1.3.**
   - Item (8): the proof in the paper derives two further real sums of five roots of unity
     coming from the first 10-term vanishing sum (`gamma10a1`, `gamma10a2`, with houses about
     `3.729` and `2.862`), which the statement omits. Both have house greater than
     `4 cos(2π/7)` (`gamma10a1_real_and_house_gt`, `gamma10a2_real_and_house_gt`), so Theorem
     4.2.10 is unaffected; `real_numRoots_le_five_cases` lists them. Lean shows that neither is
     conjugate, up to sign, to any of the printed sporadic values, and that `gamma10a1` is not
     of the form `±(1 + s)` with `𝒩(s) ≤ 4`, so it is not in family (5)
     (`gamma10a1_not_printed_sporadic`, `gamma10a2_not_printed_sporadic`). It does not show
     that `gamma10a1` avoids the infinite families (4) and (8a), or that `gamma10a2` avoids
     (4), (5) and (8a). The printed minimal polynomial for the sum labelled `8e` also does not
     match that number, whose house is about `2.6196`. The two omitted sums were found by Peter
     Breen (*Sums of less than five roots of unity and their conjugates*, senior thesis,
     Princeton University, 2012, Theorem 3.4).
   - The last two 8-term vanishing sums: after the two fifth roots of unity are paired, the
     proof says that at most one other pair of terms multiplies to `1`, so that these sums give
     no `β`. In fact the remaining six terms always form three inverse pairs (with `v = ζ₅²` and
     `s = ζ₆`, the pairs `(s, s̄)`, `(vs, v̄s̄)`, `(v̄s, vs̄)`), and such `β` do occur, for example
     `ζ₁₂⁵ + ζ₂₀⁹ + ζ₆₀²⁹ + ζ₆₀⁴¹ = 2 cos(23π/30) + 2 cos(25π/30)`. Every resulting `β` is a sum
     of at most three roots of unity or lies in family (4), so the statement is unaffected. In
     Lean, `real_case_fiveCosetSplit` (with `realSum_fiveCosetSplit_resolve_signs`) shows that
     such a `β` with `𝒩(β) = 4` is in family (4). Breen treats these pairings correctly (thesis,
     pp. 10 and 11).

4. **Section 4.2.**
   - Lemma 4.2.2: the proof treats `ω(N) ≤ 5` and `ω(N) ≥ 7` (in terms of `M`: `ω(M) ≤ 4` and
     `ω(M) ≥ 6`), leaving out `ω(N) = 6`. `eleven_mul_jacobsthal_sq_le` covers it.
   - Theorem 4.2.6: the alternative "some conjugate `z` satisfies `z > 4 cos(2π/7)`" fails for
     `N = 232`, `(a, b) = (116, 1)`, where `β = -2 + ζ₂₃₂ + ζ₂₃₂⁻¹` has all conjugates `≤ 0`
     (`fourZeta_232_conjugates_nonpos`, `not_forall_fourZeta_exists_positive_conjugate`).
     Weakening to `|z| > 4 cos(2π/7)` alone is not enough for the proof of Theorem 4.2.10, which
     applies the theorem to `β - 1` for a five-term sum `β` and so also needs control of
     `1 + z`. The Lean statement `fourZeta_exists_large_conj_strong` says that `𝒩(β) ≤ 2`, or
     some real conjugate `z` has `|z| > 4 cos(2π/7)` and, moreover, `𝒩(1 + β) ≤ 2` or
     `|1 + z| > 4 cos(2π/7)`; `fourZeta_classification` is its absolute-value form. This
     implies the corrected statement: `𝒩(β) ≤ 3`, or `β` has a conjugate `z` with
     `z > 4 cos(2π/7)` or `z < -1 - 4 cos(2π/7)`.
   - Proof of Theorem 4.2.6. The reduction-theory bound is `A² ≤ -Δ/3 = 4N²/3`; the paper
     prints `3N²` and tests the quadratic inequality at `A = √3 N`, where the displayed estimate
     needs `N ≥ 398`. At `A = 2N/√3` it holds for all `N ≥ 60`. The test at `A = 25` drops a
     factor `25` and needs `N ≥ 697`; at `A = 27` it holds for `N ≥ 163`, which gives
     `Q(μ) ≤ 26` in place of `24`. The completion of the square has the wrong sign: it is
     `Ak² + Bk + C = A(k + B/2A)² + (4AC - B²)/4A`, so the Jacobsthal interval for `k` is
     centred at `-B/2A`, not `B/2A`. The existence of some `k` with `kμ + ν` coprime to `N`
     needs a short Chinese remainder argument. The list of vectors `(2, 2)`, `(3, 3)`, `(2, 4)`
     omits those with a zero coordinate. The Lean proof of `fourZeta_exists_large_conj_strong`
     uses `x² + y² ≤ 26` and treats `(0, 2)`, `(0, 3)`, `(0, 4)`, `(0, 5)` as well; the case
     `(0, 5)` is settled by a Jacobsthal argument (`case_0_5`). The corrected bounds `4N²/3` and
     `Q(μ) ≤ 26`, and the correct sign in the completion of the square, are in Theorem 4.9 of
     Breen's thesis.
   - Lemma 4.2.7: the proof places the minimum of `2 cos(2πx) + 2 cos(2πy)` at
     `x = y = 1/7`, which is not in the open disk `x² + y² < 2/49`, so it does not give the
     strict inequality as written. `four_cos_lt_cos_add_cos_of_sq_add_sq_lt` proves the stated
     strict inequality.
   - Theorem 4.2.10 and Corollary 4.2.12 need "up to sign": `β = -(1 + 2 cos(2π/7))` satisfies
     the hypotheses, has `house β < 76/33`, and is not conjugate to any of the listed positive
     numbers (`not_forall_numRoots_le_two_or_le_house_or_isGaloisConjugate_ten`,
     `not_forall_isGaloisConjugate_four_or_le_house`). The Lean statements
     (`ConjTenExceptions`, `ConjFourExceptions`) allow `±β`.

5. **Theorem 5.0.13 omits `(1 + √5)/√2`.** This number lies in `ℚ(ζ₄₀)`, has `numRoots = 4`
   (`numRoots_exc4`) and house about `2.288 < 76/33`, and is not in `ℚ(ζ₄₂₀)`
   (`exc4_counterexample_printed_conductor_bound`). In Section 5.4 the case is discharged by
   Corollary 4.2.12 without being added to the statement. `conductor_dvd_420_or_house_eq`
   includes it; Theorem 1.0.5 already lists it. The overviews at the start of Sections 5 and 6
   have the same omission, and state the conductor-13 case as `β = (1 + √13)/2` where it should
   be `house β = (1 + √13)/2`, as in `conductor_dvd_420_or_house_eq`.

6. **Section 7.**
   - Lemma 7.0.3 case (5) and Lemma 7.0.8 case (3): `ζ₇^i + ζ₇^j + (ζ₇^j + ζ₇^k) ζ₃` has
     normalized trace `17/6`, not `8/3`, so it lies outside the range of the lemma; it is also a
     sum of at most three roots of unity (`normTrace_bound21_case5`).
   - Corollary 7.0.4 holds up to multiplication by `± ζ₂₁^r`.
   - Lemma 7.0.6: `1 - ζ₇ ζ₃` has `numRoots = 2` and normalized trace `11/6`
     (`field21_normTrace_one_sub_zeta7_mul_zeta3`), so the conclusion needs the third alternative
     `ℳ(α) = 11/6` (`field21_normTrace_of_numRoots_eq_two`). The same alternative is needed in
     the last sentence of Lemma 7.0.8 (`field84_normTrace_of_numRoots_eq_two`). The bound
     `ℳ(α) ≥ 5/3` used later still holds. The printed proof of Lemma 7.0.6 writes
     `α = γ + δ ζ₃` and says that if `γ` and `δ` are both nonzero they are roots of unity; this
     fails for `ζ₇ + ζ₃² = (ζ₇ - 1) - ζ₃`.
   - Corollary 7.0.10 holds up to sign.

7. **Section 8.**
   - Section 8.3.3: for `𝒩(α) ≥ 4` the proof uses `ℳ(α) ≥ 8/3`, but Lemma 7.0.8 allows `5/2`
     (its first family); with `5/2` the estimate becomes `ℳ(β) ≥ 17/4 > 23/6` and the argument
     goes through. The degenerate example `α = 2`, `γ = 1` gives `√5`, not `2.618…`; apart from
     `√5` the smallest largest conjugate is `4 cos(π/5) cos(3π/7) + 2 cos(π/7) = 2.522…`.
   - Section 8.3.5: the inequality for `4 ℳ(β)` should be `≥` (since `ℳ(γ) ≥ 2`), and the
     enumeration misses `2.522…` (for `γ = 1 + 2 cos(2π/7)`, `α = 2 cos(3π/7)`), which is still
     above `76/33`.
   - Section 8.4: from `ℳ(β) = ℳ(α) + ℳ(λ)` the conclusion is `ℳ(α) < 17/6`, not
     `ℳ(β) < 17/6`; this is what Lemma 7.0.8 needs.
   - The Lean proofs of Sections 8.3 and 8.4 (`final_reduction_X3_lam0`,
     `final_reduction_X3_lam_ne0`) take a different route in Sections 8.3.3, 8.3.5 and 8.4 and
     do not use these steps.
   - Section 8.5 (`X = 4`, `λ ≠ 0`): the displayed formula for `4 ℳ(β)` has `2 ℳ(α - ᾱ)` where
     the identity gives `ℳ(α - ᾱ) + ℳ(θ - γ)` with `θ = γ̄ + α - ᾱ` (`cassels_85_lam_ne_zero`).
     Lemma 8.5.2 is deduced from the displayed formula and is not used in Lean.
   - Section 8.5: the symmetry exchanging `γ` and `θ` is replaced by the automorphism
     `σ₃ : ζ₅ ↦ ζ₅³` fixing `ℚ(ζ₈₄)` (`sigma3_X4_lam_ne0`), which preserves the house. With it
     the enumerations of the paper's cases 5(a) and 8 are not needed.
   - Lemmas 8.5.1 and 8.6.1: the eight-case normalization of `α = ζ₈₄^i + ζ₈₄^j` is not
     exhaustive (`ζ₈₄³ + ζ₈₄⁷` is not covered), and the quoted minima (`√5`, `2.4048…`) are not
     attained once the coefficients are required to be distinct. Reducing a two-term
     `α ∈ ℚ(ζ₈₄)` to a sum of two 84th roots of unity also needs an argument
     (`exists_two_zeta84_of_numRoots_le_two_mem_84`). The Lean enumerations normalize the first
     exponent to a divisor `d` of `84` with `d ≤ gcd(j, 84)`, and prove the bound that is needed,
     `house β > 76/33` whenever `ℳ(β) < 23/6` and the coefficients satisfy the relevant
     distinctness and nonvanishing conditions, rather than the printed minima
     (`bigcomp1_house_gt` and `case85_5b_house_gt` for Section 8.5, `bigcomp2_house_gt` for
     Section 8.6). An exhaustive enumeration outside Lean gives minimum house `2.715586…` in
     both lemmas once the coefficients are distinct (and `λ ≠ 0` in Section 8.5).

8. **Corollary 10.1.10, item (4).** The printed value `3 + ζ + ζ⁻¹ + ζ³ + ζ⁻³ + ζ⁴ + ζ⁻⁴` with
   `ζ¹³ = 1` is a sum over the nonzero squares modulo 13. For `ζ = 1` it is `9`; for a primitive
   `ζ` it equals `(5 + √13)/2` or `(5 - √13)/2`, and the first of these is the value of item (3).
   None of these is the squared norm of `Γ_{1,14}`
   (`sq_adjSpectralRadius_gamma1_fourteen_ne_printed`). For `Γ_{1,14}` the squared norm
   is the largest root of `y³ - 8y² + 17y - 5`, which is `3 + ζ² + ζ⁻² + ζ³ + ζ⁻³`
   (`sq_adjSpectralRadius_gamma1_fourteen_eq_cyclotomic`).

9. **Section 11.**
   - Lemma 11.1.1 is printed with `≥`; the proof of Lemma 11.1.2 uses the upper bound
     `h(φ(P)) ≤ deg(φ) h(P) + C`. Lean proves this upper bound only in the special case used,
     for an algebraic integer `α` and a rational map `P/Q` with integer coefficients and
     `Q(α) ≠ 0` (`algIntHeight_rat_le`), not the general height inequality.
   - Lemmas 11.1.2–11.1.4 are stated for every root `ρ` of `F_n(t)`, but the argument divides by
     `A(ρ)`. For two copies of `K₅` glued at a vertex, `3` is an eigenvalue of every `Γ_n`
     (`doubleK5_fixed_eigenvalue_three`), and the corresponding `ρ = (3 + √5)/2` is not a root of
     unity and has degree `2` and constant positive height for all `n`
     (`doubleK5_fixed_root_not_isRootOfUnity_natDegree_algIntHeight`). The Lean lemmas assume
     `A(ρ) ≠ 0`. Since the largest eigenvalue of `Γ_n` is strictly increasing in `n`
     (`adjSpectralRadius_extendGraph_strictMono`), this holds for it when `n` is large, and
     Theorem 11.0.1 is unaffected.
