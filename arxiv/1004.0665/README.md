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

## Overview & Section-to-Lean Map

All modules live under `Papers/arxiv_1004_0665/` in `namespace Papers.arxiv_1004_0665` and compile
`sorry`-free with zero warnings under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

| Paper Section / Statement | Lean Module(s) | Key Declaration(s) |
| :--- | :--- | :--- |
| **§1** Theorem 1.0.1 (`theorem:fusion`) | `Main`, `FusionSubfactors` | `theorem_fusion_unconditional`, `frobeniusPerronDim_mem_exceptionalSmallHouses` |
| **§1** Theorem 1.0.3 (`theorem:graphs`) | `Main`, `FusionSubfactors`, `GraphHeights` | `isDynkinAD_or_not_isPrincipalGraph_extendGraph`, `theorem_graphs_of_galoisintro` |
| **§1** Theorem 1.0.5 (`theorem:main`) | `Main` | `house_classification_of_lt`, `isGaloisConjugate_exceptional_of_house_lt`, `house_mem_exceptionalSmallHouses` |
| **§1** Theorem 1.0.8 (`theorem:submain`) | `Main`, `FusionSubfactors` | `theorem_submain_unconditional`, `theorem_submain_arith_unconditional` |
| **§2** Definitions 2.0.1–2.0.2 & Example 2.0.4 | `CyclotomicDefs`, `KroneckerCosine` | `IsCyclotomicInt`, `numRoots`, `house`, `normTrace`, `exists_rootOfUnity_add_inv_of_house_le_two`, `house_le_two_cases` |
| **§3** Theorem 3.0.6, Lemmas 3.0.7–3.0.9 | `FusionSubfactors` | `ENOCyclotomic`, `FiniteDepthSubfactorData.isAbelianOverRat_sq_of_finrank_ker_eq_one`, `frobeniusPerronDim_eq_two_or_two_cos_of_le_two`, `FiniteDepthSubfactorData.index_eq_four_cos_sq_of_le_four`, `enoCyclotomic_fdRepUnit`, `subfactorWitnessA3` |
| **§4.1** Theorems 4.1.1–4.1.2 (`theorem:poo`), Lemma 4.1.3 (`lemma:84`) | `VanishingSums`, `VanishingSumsClass`, `RealSmallRoots`, `RealSmallRoots10`, `Lemma84` | `conway_jones_finite`, `minimalVanishing_even_le_ten_classification`, `real_numRoots_le_five_cases`, `gamma10a1_real_and_house_gt`, `gamma10a2_real_and_house_gt` |
| **§4.2** Lemmas 4.2.2–4.2.9, Theorems 4.2.6 & 4.2.10, Corollary 4.2.12 | `JacobsthalCore`, `SmallRootHouses`, `SmallRootFiniteCheck`, `SmallRootSurvivors`, `SmallRootSums` | `jacobsthal_sq_le_div_eleven`, `jacobsthal_le_two_fifths_sub_one`, `house_etaVal_add_classification`, `fourZeta_classification`, `four_cos_lt_cos_add_cos_of_sq_add_sq_lt`, `four_cos_le_house_of_short_coprime_vector`, `real_numRoots_le_five_classification`, `conjFourExceptions_or_le_house` |
| **§5.1–5.2** Lemma 5.1.1, Lemma 5.2.1, Cassels Lemmas 1–3, Eqs. (1)–(2) | `CasselsCore` | `normTrace_lt_of_house_lt`, `normTrace_sum_mul_pow_of_sq_dvd`, `cassels_eq_one`, `cassels_eq_two`, `shift_properties_of_star_eq_neg_add`, `sum_sub_const_mul_pow_primitiveRoot`, `exists_majority_coeff_of_normTrace_lt`, `exists_decomp_card_support_le_of_thirteen_le`, `three_halves_le_normTrace_of_two_le_numRoots`, `two_le_normTrace_of_three_le_numRoots` |
| **§5.3–5.6 & §6** Prime-power & squarefree conductor bounds, Theorem 5.0.13 | `FirstBoundPower`, `FirstBoundTrig`, `FirstBoundCases`, `FirstBound` | `prime_pow_conductor_eq_four`, `squarefree_prime_ge_11`, `conductor_dvd_420_or_isGaloisConjugate`, `conductor_dvd_420_or_house_eq`, `exc4_counterexample_literal_firstbound` |
| **§7** Lemmas 7.0.1–7.0.9 & Corollaries 7.0.2, 7.0.4, 7.0.10 | `Field7`, `Field21`, `Field84`, `FinalReductionField84` | `field7_classification_of_normTrace_le_four`, `field7_four_le_normTrace_of_four_le_numRoots`, `field21_classification_of_normTrace_lt`, `field21_eq_of_normTrace_lt_nine_fourths`, `field21_numRoots_le_five_of_normTrace_lt`, `field21_normTrace_of_numRoots_eq_two`, `field84_eq_of_normTrace_lt_nine_fourths`, `field84_classification_of_normTrace_lt`, `field84_normTrace_ge_or_numRoots_le_five`, `field84_real_classification_of_house_lt` |
| **§8** Final $p = 5$ reduction ($\mathbb{Q}(\zeta_{420}) \to \mathbb{Q}(\zeta_{84})$) | `FinalReductionBase`, `FinalReductionCheckA`, `FinalReductionCheckB`, `FinalReductionCases`, `FinalReductionSec83`, `FinalReduction` | `final_reduction_X2`, `final_reduction_X3_lam0`, `final_reduction_X3_lam_ne0`, `final_reduction_X4_lam_ne0`, `final_reduction_X4_lam0`, `field420_real_classification_of_house_lt` |
| **§9.0** Theorem 9.0.1 (`theorem:lazy`) & Corollary 9.0.3 (`corr:94`) | `DiscreteTrace` | `classification_of_normTrace_lt_nine_fourths`, `real_classification_of_normTrace_lt_nine_fourths` |
| **§9.1** Theorems 9.1.1 (`theorem:closedsubset`) & 9.1.2 (`theorem:loxton`) | `LoxtonClosed` | `exists_loxton_function`, `exists_numRoots_le_of_normTrace_le_five`, `closure_normTraceSet_subset_range_ratCast` |
| **§10** Theorem 10.0.1 (`theorem:galois`), Lemmas 10.1.1–10.1.5, Example 10.1.9 & Corollary 10.1.10 | `GraphExtension`, `GraphSmithRepeat`, `GraphCyclotomicBound`, `GraphTraceMann`, `GraphGalois`, `GraphExampleCriteria`, `GraphComputableCerts`, `GraphExampleData`, `GraphExampleBase`, `GraphExamples` | `extendGraph`, `extendRecipPoly_formula`, `extendGraph_interlacing`, `isDynkinAD_or_exists_simple_eigenvalue_sq_not_abelian`, `ex_threecases_gamma1`, `ex_threecases_gamma2`, `ex_threecases_gamma3`, `sq_adjSpectralRadius_not_cyclotomic_threeFamilies` |
| **§11** Theorem 11.0.1 (`theorem:galois2`), Lemmas 11.1.1–11.1.4, Corollary 11.1.5 | `GraphHeights`, `LoxtonClosed` | `scaledChebyshev`, `exists_gap_gt_two`, `algIntHeight_rat_le`, `algIntHeight_le_of_aeval_extendRecipPoly_eq_zero`, `natDegree_minpoly_ge_of_aeval_extendRecipPoly_eq_zero`, `normTrace_scaledChebyshev_le_five`, `isDynkinAD_or_adjSpectralRadius_sq_not_abelian`, `exists_numRoots_le_of_normTrace_le_five` |
| **Appendix A** Propositions A.4.1 & A.6.1, Lemma A.4.2, Theorem A.5.1 | `OstrikAppendix` | `dim_G2_level3_eq`, `totallyPositive_decomposition_classification`, `IzumiXuInput.simples_and_fusion_rules`, `OstrikCategoryInput.odd_simples`, `OstrikCategoryInput.fusion_rules`, `OstrikVRing` |

## Formalization Notes

During formalization of `Small.tex` (`arXiv:1004.0665v2`), all main theorems hold as intended (and
all computer-assisted enumerations in §§4.2, 6, 8, and 10.1.9 are certified inside the Lean kernel
without external solvers or `native_decide`). We record several minor discrepancies found in
intermediate statements and proofs, together with the verified counterexamples and sharp repairs
formalized in Lean:

1. **Boundary case $\mathrm{ho}(\beta) = 2$ (Example 2.0.4, Theorem 1.0.5, Lemma 3.0.8)**:
   The manuscript writes that $\mathrm{ho}(\beta) \le 2$ implies $\mathrm{ho}(\beta) = 2\cos(\pi/n)$
   for some integer $n$. For $\beta = 2$ (or $X = \mathbf{1} \oplus \mathbf{1}$ in Lemma 3.0.8),
   $\mathrm{ho}(\beta) = 2 \ne 2\cos(\pi/n)$ for every integer $n \ne 0$ (witnessed by
   `house_two_ne_two_cos_pi_div` in `KroneckerCosine.lean` and `frobeniusPerronDim_biprod_unit_ne_two_cos` in
   `FusionSubfactors.lean`). The sharp statements (`house_le_two_cases`, `frobeniusPerronDim_eq_two_or_two_cos_of_le_two`,
   `house_classification_of_lt`) include the explicit boundary disjunct $\mathrm{ho}(\beta) = 2$ (which corresponds
   to $\zeta + \zeta^{-1}$ with $\zeta = 1$).

2. **Non-primitive 8-term sums in Theorem 4.1.2 (`theorem:poo`, `Small.tex` L463–466)**:
   Two of the printed 8-term sums of 30th roots of unity contain cancelling pairs
   ($\zeta_6^5 + \zeta_{30}^{10} = 0$ and $\zeta_6 + \zeta_{30}^{20} = 0$) and are therefore not
   minimal/primitive vanishing sums (witnessed by `printed_pooSum8b_not_minimal` and
   `printed_pooSum8c_not_minimal` in `VanishingSumsClass.lean`). The true primitive 8-term 30th-root
   sums are the 3-doubled 5-coset splits (`pooSum8b`, `pooSum8c`), formalized in `minimalVanishing_even_le_ten_classification`.

3. **Omitted 5-root `10a` orbits and proof details in Lemma 4.1.3 (`lemma:84`, `Small.tex` L564–589)**:
   The statement of Lemma 4.1.3 item (8) omits two real 5-root `10a` orbits, `gamma10a1` (house
   $\approx 3.7295$) and `gamma10a2` (house $\approx 2.8617$), both of which satisfy
   $\mathrm{ho} > 4\cos(2\pi/7)$ and hence do not affect Theorem 4.2.10 (witnessed unconditionally
   by `gamma10a1_real_and_house_gt` and `gamma10a2_real_and_house_gt` in `Lemma84.lean`). Also,
   the printed minimal polynomial for `8e` at lines 587–589 does not match `gamma8e` (actual house
   $\approx 2.6196 > 4\cos(2\pi/7)$, verified in `house_gamma8e_gt`), and the pairing remark at
   line 564 for 5-coset splits with $|D| = 3$ is refined in `real_case_fiveCosetSplit`.

4. **Sign and modulus refinements in Section 4.2 (`lemma:jacob`, `theorem:useful1`, `theorem:use`, `corr:useful`)**:
   - In Lemma 4.2.2 (`lemma:jacob`), the prose checks $\omega(M) \le 4$, $\omega(M) = 5$, and
     $\omega(M) \ge 7$, omitting $\omega(M) = 6$; `eleven_mul_jacobsthal_sq_le` includes $\omega(M) = 6$ via
     Kanold's bound.
   - In Theorem 4.2.6 (`theorem:useful1`), the literal positive-conjugate alternative
     $z > 4\cos(2\pi/7)$ fails for negative-valued examples such as $N = 232$, $(a, b) = (116, 1)$
     ($\beta = -2 + \zeta_{232} + \zeta_{232}^{-1}$, where every Galois conjugate is $\le 0$ and the
     maximal-modulus conjugate is $\approx -3.9993$). The sharp true form (`fourZeta_classification` and
     `fourZeta_exists_large_conj_strong`) uses $|z| > 4\cos(2\pi/7)$ (and $|1 + z| > 4\cos(2\pi/7)$ outside
     the $\mathscr{N}(1 + \beta) \le 2$ collapse), giving the intended house lower bound.
   - The printed statements of Theorem 4.2.10 (`theorem:use`) and Corollary 4.2.12 (`corr:useful`)
     omit "up to sign": e.g., $\beta = -(1 + \sqrt{2})$ satisfies all hypotheses with
     $\mathscr{N}(\beta) = 3 \le 5$ and $\mathrm{ho}(\beta) < 4\cos(2\pi/7)$, yet is not Galois
     conjugate to $+(1 + \sqrt{2})$ (witnessed by `neg_one_add_sqrt_two_not_conj` in
     `SmallRootSums.lean`). Both are formalized sharply up to sign (`ConjTenExceptions`, `ConjFourExceptions`).

5. **Omission of $(1 + \sqrt{5})/\sqrt{2} \notin \mathbb{Q}(\zeta_{420})$ in Theorem 5.0.13 (`theorem:firstbound`)**:
   The printed statement of Theorem 5.0.13 asserts that any real cyclotomic integer $\beta$ with
   $\mathrm{ho}(\beta) < 76/33$ and $\mathscr{N}(\beta) \ge 3$ satisfies either
   $\mathrm{ho}(\beta) = (1+\sqrt{13})/2$ or $\beta \in \mathbb{Q}(\zeta_{420})$. However,
   $\mathrm{exc4} = (1+\sqrt{5})/\sqrt{2} \in \mathbb{Q}(\zeta_{40})$ has $\mathscr{N} = 4 \ge 3$,
   $\mathrm{ho} \approx 2.2882 < 76/33$, and $\mathrm{exc4} \notin \mathbb{Q}(\zeta_{420})$ since
   $8 \nmid 420$ (proved unconditionally as `exc4_counterexample_literal_firstbound` in
   `FirstBoundPower.lean`). In the manuscript's Section 5.4 ($p = 2, m = 3, X = 2$), this case was
   discharged via Corollary 4.2.12 without adding $(1+\sqrt{5})/\sqrt{2}$ to the statement of
   Theorem 5.0.13. The sharp repaired theorem (`conductor_dvd_420_or_isGaloisConjugate` / `conductor_dvd_420_or_house_eq`)
   includes this exceptional orbit (and the literal conclusion holds for $\mathscr{N}(\beta) \ge 6$
   in `conductor_dvd_420_of_six_le_numRoots`), leaving Theorem 1.0.5 completely unaffected.

6. **Section 7 trace bounds (`lemma:bound21`, `lemma:bound21c`, `lemma:bound84`)**:
   - In Lemma 7.0.3 case (5) / Lemma 7.0.8 case (3),
     $\zeta_7^i + \zeta_7^j + (\zeta_7^j + \zeta_7^k)\zeta_3$ ($i, j, k$ distinct) has
     $\mathscr{M} = 17/6$ rather than $8/3$ and $\mathscr{N} \le 3$ (`normTrace_bound21_case5`).
   - In Lemma 7.0.6 (`lemma:bound21c`) and Lemma 7.0.8, the printed claim that $\mathscr{N}(\alpha) = 2$
     in $\mathbb{Q}(\zeta_{21})$ implies $\mathscr{M}(\alpha) \ge 2$ or $\mathscr{M}(\alpha) = 5/3$
     is disproved by $1 - \zeta_7\zeta_3$, which has $\mathscr{N} = 2$ and $\mathscr{M} = 11/6$
     (`field21_normTrace_one_sub_zeta7_mul_zeta3` in `Field21.lean`). The sharp repaired bound
     $\mathscr{M}(\alpha) \ge 2 \vee \mathscr{M}(\alpha) = 5/3 \vee \mathscr{M}(\alpha) = 11/6$
     (`field21_normTrace_of_numRoots_eq_two`, `field84_normTrace_of_numRoots_eq_two`) still satisfies $\mathscr{M}(\alpha) \ge 5/3$,
     so all downstream Section 8 inequalities hold verbatim.

7. **Section 8.5 ($X = 4, p = 5, \lambda \ne 0$) algebraic and symmetry repairs**:
   - At `Small.tex` L1924–1936, $\mathscr{M}(c_2 - c_3) = \mathscr{M}(\theta - \gamma)$ (with
     $\theta = \bar\gamma + \alpha - \bar\alpha$) was miswritten as $\mathscr{M}(\alpha - \bar\alpha)$;
     the exact Cassels identity is proved in `cassels_85_lam_ne_zero` (`FinalReductionBase.lean`).
   - The true Galois symmetry permuting the terms is $\sigma_3 : \zeta_5 \mapsto \zeta_5^3$ fixing
     $\mathbb{Q}(\zeta_{84})$ (`sigma3_X4_lam_ne0`), which also resolves Case 5a and subsumes Case 8
     (where `Small.tex` L2096/L2107 had minor typographical slips writing $\mathscr{M}$ for
     $\mathscr{N}$ and $\gamma$ for $\alpha - \gamma$).

8. **Section 11 height inequality and fixed-eigenvalue condition (Lemmas 11.1.1–11.1.3)**:
   - Lemma 11.1.1 (`Small.tex` L2805) prints $\ge$ instead of $\le$ for height functoriality
     $h(\phi(P)) \le \deg(\phi) h(P) + C(\phi)$ (the proof at L2819 uses $\le$); formalized sharply
     as `algIntHeight_rat_le` in `GraphHeights.lean`.
   - Lemmas 11.1.2 and 11.1.3 (`Small.tex` L2810–2838) state $h(\rho) \le c/n$ and
     $[\mathbb{Q}(\rho):\mathbb{Q}] \ge a n$ for *every* root $\rho$ of $F_n(t)$, overlooking roots
     of $A(t)$ where $\phi(t) = A(t^{-1})/A(t)$ is indeterminate $0/0$. For $\Gamma = K_5 \vee_v K_5$
     (two copies of $K_5$ glued at $v$), $\lambda = 3$ is an eigenvalue of $\Gamma_n$ for every $n$
     (with eigenvector $+1$ on one $K_5 \setminus \{v\}$, $-1$ on the other, and $0$ elsewhere), so
     $\rho = (3+\sqrt{5})/2$ has constant height $> 0$ and constant degree $2$ for all $n$
     (witnessed by `doubleK5_fixed_eigenvalue_three` in `GraphHeights.lean`). Adding the sharp
     condition $A(\rho) \ne 0$ restores Lemmas 11.1.2–11.1.4; since $\rho(\Gamma_n)$ is strictly
     increasing in $n$ (`adjSpectralRadius_extendGraph_strictMono`), $A(\rho_{\max}) \ne 0$ holds
     automatically for the largest eigenvalue for all sufficiently large $n$, so **Theorem 11.0.1**
     (`isDynkinAD_or_adjSpectralRadius_sq_not_abelian`) holds completely unconditionally.

9. **External categorical/conformal-embedding inputs in §3 and Appendix A**:
   In `FusionSubfactors.lean`, Etingof–Nikshych–Ostrik's cyclotomicity theorem (Theorem 3.0.6,
   *Annals of Math.* 2005) is represented as the explicit predicate `ENOCyclotomic C` (with
   unconditional non-vacuity witness `enoCyclotomic_fdRepUnit`). Similarly, in `OstrikAppendix.lean`,
   the conformal-embedding and Drinfeld-center inputs from Kirillov–Ostrik (Theorem A.2.1) and
   Drinfeld–Gelaki–Nikshych–Ostrik (Theorem A.2.2) are passed as explicit structures `IzumiXuInput`
   and `OstrikCategoryInput` rather than raw axioms, while Lemma A.4.2 (`totallyPositive_decomposition_classification`), the
   exact trigonometric identity `dim_G2_level3_eq`, Propositions A.4.1 & A.6.1, Theorem A.5.1, and
   the 8-dimensional non-commutative fusion ring `OstrikVRing` are proved unconditionally.
