# Formalization of Vladimir V. Kisil, *"Covariant Transform"* (`arXiv:1011.3947v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Vladimir V. Kisil's paper
*"Covariant Transform"* (`arXiv:1011.3947v2`, published in *J. Phys.: Conf. Ser.* **284** (2011),
012038, DOI `10.1088/1742-6596/284/1/012038`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero auxiliary axioms or megatheorems.

All declarations live inside `namespace Papers.arxiv_1011_3947` across the leaf modules in
[`Papers/arxiv_1011_3947/`](Papers/arxiv_1011_3947/).

## Source & Attribution

- **Title**: *Covariant Transform*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2010 Vladimir V. Kisil (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1011.3947 (`arXiv:1011.3947v2`, https://arxiv.org/abs/1011.3947v2); DOI: https://doi.org/10.1088/1742-6596/284/1/012038; J. Phys.: Conf. Ser. (2011), v. 284, p. 012038
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper introduces the **covariant transform** $[\mathcal{W} v]\,(g) = F(\rho(g^{-1}) v)$ for a
representation $\rho$ of a group $G$ on a space $V$ and a fiducial operator $F : V \to U$,
unifying coherent states, continuous wavelet transforms, Cauchy/Poisson and Bergman projections,
Littlewood–Paley and Hardy–Littlewood maximal operators, planar Radon transforms, Berezin
quantization, numerical ranges, and Sz.-Nagy–Foiaş contraction models, together with induced
covariant transforms on homogeneous spaces $G/H$, infinitesimal and integral Cauchy–Riemann
criteria, and invariant pairings (including boundary Hardy pairings on the $ax+b$ group and
$SL(2,\mathbb{R})$).

Every formalizable definition, remark, proposition, theorem, corollary, and example from the
compiled source `covariant-transfrom.tex` (`arXiv:1011.3947v2`) is
proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Module Map

| Module | Paper Sections & Content | Key Declarations (`Papers.arxiv_1011_3947`) |
| :--- | :--- | :--- |
| [`Core.lean`](Papers/arxiv_1011_3947/Core.lean) | Sec. 1 (Def. 1, Eq. (1), Rem. 2–3, Thm. 4, Eq. (2), Cor. 5), Ex. 14 (Eq. (10)), Sec. 3 (Def. 19, Eq. (12), Rem. 22, Prop. 23), Sec. 4 (Eqs. (13)–(14), Rem. 27, Def. 28) | `covariantTransform`, `covariantTransformRep`, `covariantTransformLinear`, `IsPositivelyHomogeneous`, `covariantTransform_intertwines`, `covariantTransformIntertwining`, `isLeftInvariantSubset_range_covariantTransform`, `operatorAction`, `rightRegularAction_covariantTransform`, `covariantTransformFiducialIntertwining`, `IsInducedFiducial`, `IsInducedFiducialChar`, `covariantTransform_mem_inducedSpace`, `IsLeftInvariantPairing`, `inverseCovariantTransform_intertwines`, `weakInverseCovariantTransform_intertwines_inner`, `weakInverseCovariantTransform_intertwines_dual` |
| [`SL2Geometry.lean`](Papers/arxiv_1011_3947/SL2Geometry.lean) | Sec. 2 (Ex. 8), Sec. 3 (Ex. 21), Sec. 4 (Ex. 32) (`SL(2, ℝ)` Möbius action on `UpperHalfPlane`, `SO(2)`, `SL(2, ℝ) ⧸ SO2Subgroup ≃ Aff`, Iwasawa decomposition `SL(2, ℝ) ≃ ℝ₊ × ℝ × (-π, π]`) | `so2Mat`, `SO2Subgroup`, `sl2UpperTriangular`, `affToSL2`, `sl2ModSO2EquivAff`, `sl2ModSO2EquivAff_sl2UpperTriangular_smul`, `sl2Iwasawa`, `sl2IwasawaEquiv`, `sl2Iwasawa_surjective` |
| [`AffineGroup.lean`](Papers/arxiv_1011_3947/AffineGroup.lean) | Sec. 2, Ex. 7 (Eqs. (4)–(5), `ax + b` group `Aff`, left Haar measure `a⁻² da db`, isometric `Lᵖ(ℝ)` representations for `1 ≤ p ≤ ∞`) | `Aff`, `affHaar`, `affHaar_integral_mul_left`, `affToTauCeti`, `affineActionFn`, `affineLpRep`, `affineLpLinearIsometry`, `continuous_affineLpRep_apply`, `fourier_affineLpRep` |
| [`AffineCalderon.lean`](Papers/arxiv_1011_3947/AffineCalderon.lean) | Sec. 2, Ex. 6–7 (Calderón wavelet admissibility, reproducing energy identity, `L²(Aff)` orthogonality isometry) | `IsTwoSidedAffAdmissible`, `affineLp_calderon_energy`, `affineLp_calderon_energy_posFreq`, `affineLp_orthogonality_isometry`, `shannonAffWavelet`, `isTwoSidedAffAdmissible_shannonAffWavelet` |
| [`AffineOperators.lean`](Papers/arxiv_1011_3947/AffineOperators.lean) | Sec. 2, Ex. 11 & Ex. 12 (Eq. (9)) & Sec. 3, Ex. 25 (Littlewood–Paley covariant transforms on `Lᵖ(ℝ)` for `1 < p < ∞`, Hardy maximal covariant transforms for `1 ≤ p ≤ ∞`, `Aff` Lie generators) | `littlewoodPaleyProj`, `littlewoodPaleyProjLp`, `littlewoodPaleyProjLp_idemp`, `continuous_covariantTransformRep_littlewoodPaleyLp`, `covariantTransformRep_littlewoodPaleyLp_intertwines`, `affineLpRep_conj_littlewoodPaleyProjLp_eq_intervalProjLp`, `hardyMaxFiducial`, `covariantTransform_hardyMaxFiducial_eq`, `hardyMaximalTransform_eq_maximalFunction`, `shiftInvariantNorm`, `affSubgroupA`, `affSubgroupN`, `leftInvariantDerivA_coord`, `leftInvariantDerivN_coord`, `nullSolution_cauchyMotherWavelet` |
| [`AffineHardy.lean`](Papers/arxiv_1011_3947/AffineHardy.lean) | Sec. 2, Ex. 7 (Eqs. (6)–(7), Cauchy functionals `F_±` for `1 ≤ p < ∞`, Poisson & conjugate Poisson integrals, boundary jump) | `cauchyPlusFunctional`, `cauchyMinusFunctional`, `cauchyIntegral`, `poissonIntegral`, `conjugatePoissonIntegral`, `covariantTransformRep_cauchyPlus`, `covariantTransformRep_cauchyMinus`, `covariantTransformRep_cauchySub_eq_poisson`, `covariantTransformRep_cauchyAdd_eq_conjugatePoisson`, `tendsto_poissonIntegral_of_continuous_bounded`, `tendsto_cauchyJumpSliceFn_nhdsGT` |
| [`AffineHardySplitting.lean`](Papers/arxiv_1011_3947/AffineHardySplitting.lean) | Sec. 2, Ex. 7 (`L²(ℝ) = H²(ℝ²_+) ⊕ H²(ℝ²_-)` Paley–Wiener Hardy decomposition & `Aff`-irreducibility) | `hardyPlusProj`, `hardyMinusProj`, `hardyPlusSubspace`, `hardyMinusSubspace`, `hardyPlusProj_eq_paleyWienerProj`, `hardyMinusProj_eq_paleyWienerProj`, `hardyPlusProj_add_hardyMinusProj`, `inner_hardyPlusProj_hardyMinusProj`, `hardyPlusSubspace_irreducible`, `hardyMinusSubspace_irreducible` |
| [`AffineHardyLp.lean`](Papers/arxiv_1011_3947/AffineHardyLp.lean) | Sec. 2, Ex. 7 (Eqs. (6)–(7), half-plane Hardy spaces `Hᵖ(ℝ²_±)` for `1 < p < ∞`, `ℂ²` pair fiducial `(F_+, F_-)`, strong `Lᵖ`/`L²` Sokhotski–Plemelj limits) | `IsUpperHalfPlaneHardy`, `IsLowerHalfPlaneHardy`, `upperCauchyExt`, `lowerCauchyExt`, `exists_eLpNorm_covariantTransformRep_cauchyPlus_le`, `exists_eLpNorm_covariantTransformRep_cauchyMinus_le`, `isUpperHalfPlaneHardy_upperCauchyExt`, `isLowerHalfPlaneHardy_lowerCauchyExt`, `cauchyPairFunctional`, `tendsto_cauchyPlusSliceFn_nhdsGT`, `tendsto_cauchyMinusSliceFn_nhdsGT`, `tendsto_cauchyJumpSliceLpFn_nhdsGT` |
| [`AffinePDEAndPairing.lean`](Papers/arxiv_1011_3947/AffinePDEAndPairing.lean) | Sec. 2, Ex. 7, Sec. 3, Ex. 25, & Sec. 4, Ex. 31 (Eq. (15), wavelet non-admissibility, Cauchy–Riemann PDE on `Aff`, boundary Hardy pairing, Gaussian & single Cauchy mother wavelet resolutions) | `IsAffAdmissible`, `not_isAffAdmissible_cauchyMinusWavelet`, `not_isAffAdmissible_cauchyPlusWavelet`, `not_isAffAdmissible_gaussianWavelet`, `cauchyRiemann_covariantTransformRep_cauchyPlus_one`, `eigenEquation_covariantTransformRep_cauchyPlus_one`, `cauchyRiemann_covariantTransformRep_cauchyMinus_one`, `HasAffHardyPairing`, `affHardyPairing`, `affWeightedHardyPairing`, `isLeftInvariantPairing_affWeightedHardyPairing`, `hasAffHardyPairing_gaussianMotherWavelet`, `hasAffHardyPairing_cauchyMotherWavelet_hardyPlus`, `affHardyWeakInverse`, `affHardyWeakInverse_intertwines`, `affHardyWeakInverse_normalizedGaussianWavelet`, `affHardyWeakInverse_cauchyMotherWavelet_hardyPlus` |
| [`ContractionModel.lean`](Papers/arxiv_1011_3947/ContractionModel.lean) | Sec. 2, Ex. 17–18 (Eq. (11), `SU(1,1)` Möbius action on spectral contractions `r(T) < 1` & Hilbert strict contractions, defect operators `D_T, D_{T*}`, Sz.-Nagy–Foiaş characteristic function `Θ_T(z)`) | `SU11`, `SU11.su11EquivSL2R`, `su11Moebius`, `spectralRadius_su11Moebius_lt_one`, `SpectralContraction`, `su11SpectralContractionPermHom`, `covariantTransform_su11SpectralContraction_inv`, `StrictContraction`, `su11ContractionPermHom`, `defectOp`, `mul_defectOp_eq_defectOp_adjoint_mul`, `charFn`, `su11RotDisc`, `charFn_mul_defectOp`, `covariantTransform_su11RotDisc_charFn`, `nonNormalContraction_model_witness` |
| [`OperatorExamples.lean`](Papers/arxiv_1011_3947/OperatorExamples.lean) | Sec. 2, Ex. 6 (Eq. (3)), Ex. 9–10, Ex. 13, Ex. 14–16 (Schur wavelet isometry, Banach/vector covariant transforms, planar Radon on `SE(2)`, operator calculus, Berezin transform, numerical range) | `IsTopologicallyIrreducibleRep`, `waveletFiducial`, `IsAdmissibleWavelet`, `IsAdmissibleWavelet.isometric_scaling_of_irreducible`, `waveletLinearIsometry`, `banachCovariantTransformBCF`, `covariantTransformLinear_vec_intertwines`, `se2CompactBoundedSubrep`, `covariantTransformRep_se2_eq_planarRadonTransform`, `opCLMRep`, `covariantTransformIntertwining_opCLM`, `berezinPairingRep`, `berezinHilbertRep`, `covariantTransformRep_berezin_mem_numericalRange`, `covariantTransformRep_berezin_mem_matrixNumericalRange` |
| [`HomogeneousPairings.lean`](Papers/arxiv_1011_3947/HomogeneousPairings.lean) | Sec. 3, Ex. 20 & Sec. 4, Ex. 29–30 (joint-eigenvector character & reduced wavelet transform, Haar & homogeneous `G ⧸ H` reconstruction, semidirect-product & subgroup-extended pairings) | `charOfJointEigenvector`, `circleCharOfJointEigenvector`, `isInducedFiducialChar_waveletFiducialLeft`, `reducedWaveletTransform`, `IsSquareIntegrableModH`, `haarPairing`, `haarAnalysisCLM`, `haarWeakInverseCLM`, `haarWeakInverseCLM_of_irreducible`, `IsQuasiInvariantCocycle`, `homogWeightedPairing`, `homogWeakInverseOp_intertwines`, `homogWeakInverseOp_analysis_eq_smul`, `IsSemiDirectInducedPairing`, `IsSubgroupExtendedPairing`, `weakInverseCovariantTransform_intertwines_subgroupExtended` |
| [`SL2DiscreteSeries.lean`](Papers/arxiv_1011_3947/SL2DiscreteSeries.lean) | Sec. 2, Ex. 8 (Eq. (8), `SL(2, ℝ)` discrete series on weighted Bergman spaces `B_k(ℍ)`, `k ≥ 2`, Cayley map to `DiskBergmanSpace`, `SO(2)` weight spaces) | `bergmanMeasure`, `BergmanSpace`, `sl2DiscreteSeriesRep`, `bergmanTwoEquivUpperHalfPlaneL2`, `sl2LowestWeight`, `sl2DiscreteFiducial_so2`, `so2WeightSubspace_orthogonal`, `so2WeightSubspace_jump_extract`, `holomorphicBergmanSubrep`, `holomorphicBergmanSubspaceTwoEquiv`, `diskBergmanTwoEquivHolomorphicTwo` |
| [`SL2PrincipalSeries.lean`](Papers/arxiv_1011_3947/SL2PrincipalSeries.lean) | Sec. 2, Ex. 8 & Sec. 3, Ex. 21 (`SL(2, ℝ)` unitary Möbius principal series, Haar non-square-integrability, weight-1 representation & `SO(2)`-covariant reduction of `F_±` to `Aff`) | `sl2PrincipalSeriesRep`, `sl2WeightOneRep`, `sl2CauchyPlusFunctional_eq_cauchyPlusFunctional`, `isInducedFiducialChar_sl2CauchyPlus`, `covariantTransformRep_sl2CauchyPlus_factors`, `covariantTransformRep_sl2CauchyPlus_eq_affine`, `lintegral_sl2PrincipalSeriesRep_inner_sq_eq_top`, `lintegral_sl2WeightOneRep_hardyCauchyVec_inner_sq_eq_top` |
| [`SL2ComplementarySeries.lean`](Papers/arxiv_1011_3947/SL2ComplementarySeries.lean) | Sec. 2, Ex. 8 (`SL(2, ℝ)` complementary series `0 < s < 1`, invariant Riesz kernel inner product, covariant transforms, Haar non-square-integrability) | `sl2ComplementaryRep`, `sl2ComplementaryInner`, `sl2ComplementaryInner_invariant`, `sl2ComplementaryInner_testVec_re_pos`, `sl2ComplementaryFiducial`, `covariantTransformRep_sl2Complementary`, `covariantTransformRep_sl2Complementary_intertwines`, `lintegral_sl2Complementary_iwasawa_sq_eq_top` |
| [`LieAndSL2.lean`](Papers/arxiv_1011_3947/LieAndSL2.lean) | Sec. 3, Cor. 24 & Cor. 26 (Lie derivatives, Cauchy–Riemann criteria, distributional & Bochner-integral mother-wavelet annihilation, integro-differential specializations) | `leftInvariantLieDeriv`, `leftInvariantLieDeriv_eq_mfderiv`, `leftInvariantLieDeriv_sum_eq_zero_of_derivedOperatorRep`, `leftInvariantLieDeriv_sum_star_eq_zero_of_derivedVectorRep`, `cauchy_riemann_units_complex_witness`, `distributional_conj_rightRegularAction_eq_zero_of_dual`, `distributional_rightRegularAction_eq_zero_of_dual`, `distributional_conj_rightRegularAction_eq_zero`, `distributional_rightRegularAction_inner_right_eq_zero`, `leftInvariantLieDeriv_sum_star_eq_zero_of_distributional`, `integral_star_mul_rightRegularAction_eq_zero`, `integral_mul_rightRegularAction_inner_right_eq_zero`, `circle_integroDifferential_witness`, `dirac_dual_motherWavelet_witness` |
| [`SL2HardyPairing.lean`](Papers/arxiv_1011_3947/SL2HardyPairing.lean) | Sec. 4, Ex. 32 (Eq. (16), `SL(2, ℝ)` Hardy boundary pairing in Iwasawa coordinates, conformal resolution of the identity, weak inverse) | `sl2HardyPairing`, `HasSL2NormalizedHardyPairing`, `hasSL2NormalizedHardyPairing_cauchyPlus`, `hasSL2NormalizedHardyPairing_cauchySub`, `isLeftInvariantPairing_sl2NormalizedHardyPairing`, `sl2WeakInverseCovariantTransform`, `sl2WeakInverseCovariantTransform_covariantTransform`, `sl2WeakInverseCovariantTransform_intertwines` |
| [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) | Machine-checked counterexamples and disambiguations for source preprint discrepancies documented in [Formalization Notes](#formalization-notes) | `errata_ex7_cauchy_dummyVar`, `errata_ex7_poisson_add_vs_sub`, `errata_ex7_cauchy_p_eq_one`, `errata_ex8_bergman_nonholomorphic`, `errata_ex11_littlewoodPaley_p_one_inf`, `errata_ex18_unnormalized_disc_det`, `errata_ex18_characteristic_resolvent_needed`, `errata_prop23_unprimed_shift`, `errata_cor24_linear_vs_conjugated`, `errata_ex20_cor26_conjugation_slot`, `errata_ex25_subgroup_typo_and_pde`, `errata_ex31_hardyPairing_not_dilate_invariant`, `errata_ex32_sl2HardyPairing_not_dilate_invariant` |

## Formalization Notes

The entries below record typographical, endpoint, sign, normalization, and convention notes
identified while formalizing the compiled TeX source
`covariant-transfrom.tex` (`arXiv:1011.3947v2`, Vladimir V. Kisil,
*"Covariant Transform"*, *J. Phys.: Conf. Ser.* **284** (2011), 012038). Every mathematical
clarification below is accompanied by a machine-checked Lean 4 witness in
[`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean).

---

### 1. Example 7 (Eq. (6), line 258): Integration Variable `t` vs Free Variable `x`

- **Source text (`arXiv:1011.3947v2`, line 258)**:
  $$F_{\pm}(f)=\frac{1}{2\pi i}\int_{\mathbb{R}} \frac{f(t)\,dt}{x\mp \mathrm{i}}.$$
- **Statement note & clarification**: The denominator prints the free variable `x` instead of the
  dummy integration variable `t`. Using the free variable `x` pulls `(x ∓ i)⁻¹` outside the
  integral rather than producing the Cauchy boundary functional `(2π i)⁻¹ ∫_ℝ f(t)/(t ∓ i) dt`
  needed for the Cauchy and Poisson covariant transforms in lines 260–284.
- **Lean formalization & witness**:
  - Corrected definitions: `cauchyPlusFunctional` and `cauchyMinusFunctional` in
    [`AffineHardy.lean`](Papers/arxiv_1011_3947/AffineHardy.lean).
  - Counterexample witness: `errata_ex7_cauchy_dummyVar` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) proves
    that for $f(t) = e^{-t^2}$ at $x = 0$,
    $(2\pi i)^{-1}\int_{\mathbb{R}} (t - i)^{-1} e^{-t^2}\,dt \neq (2\pi i)^{-1}\int_{\mathbb{R}} (0 - i)^{-1} e^{-t^2}\,dt$.

---

### 2. Example 7 (lines 275 vs 283, Eq. (7)): `F_+ + F_-` vs `F_+ - F_-` for the Poisson Integral

- **Source text (`arXiv:1011.3947v2`, lines 274–284)**: Line 275 writes that
  $F : f \mapsto F_+ f + F_- f$ yields the *Poisson integral*, whereas line 283 (Eq. (7)) writes
  the jump relation $f(z) = f_+(z) - f_-(z)$.
- **Statement note & clarification**: With the symmetric sign convention
  $F_\pm(f) = \frac{1}{2\pi i}\int_{\mathbb{R}} \frac{f(t)}{t \mp i}\,dt$ of Eq. (6), the
  difference $F_+ - F_-$ has kernel
  $\frac{1}{2\pi i}\left(\frac{1}{t - i} - \frac{1}{t + i}\right) = \frac{1}{\pi(t^2 + 1)}$,
  producing the **Poisson integral**, whereas the sum $F_+ + F_-$ has kernel
  $\frac{t}{\pi i(t^2 + 1)}$, producing the **conjugate Poisson integral** (Hilbert-type kernel).
- **Lean formalization & witness**:
  - Positive results: `covariantTransformRep_cauchySub_eq_poisson` and
    `covariantTransformRep_cauchyAdd_eq_conjugatePoisson` in [`AffineHardy.lean`](Papers/arxiv_1011_3947/AffineHardy.lean).
  - Counterexample witness: `errata_ex7_poisson_add_vs_sub` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) proves
    that for $f(t) = e^{-t^2}$ at $(a, b) = (1, 0)$, the covariant transform of $F_+ + F_-$ vanishes
    while `poissonIntegral` is non-zero.

---

### 3. Example 7 (lines 260–264 & 283): `p = 1` Endpoint for `Hᵖ(ℝ²_±)` Cauchy Extensions

- **Source text (`arXiv:1011.3947v2`, lines 260–264 & 283)**: States without restricting
  $1 < p < \infty$ that the Cauchy covariant transform maps $L^p(\mathbb{R})$ into functions
  $\hat{f}(a, b)$ with $a^{-1/p}\hat{f}(a, b) \in H^p(\mathbb{R}^2_{\pm})$ and decomposes
  $f = f_+ - f_-$ with $f_\pm \in H^p(\mathbb{R}^2_{\pm})$.
- **Statement note & clarification**: By M. Riesz's theorem on the Hilbert transform, the Cauchy
  projection is bounded from $L^p(\mathbb{R})$ onto $H^p(\mathbb{R}^2_{\pm})$ for $1 < p < \infty$,
  whereas at the endpoint $p = 1$ the Cauchy integral of an integrable function need not have
  $L^1(\mathbb{R})$-integrable horizontal slices (for $p = \infty$, $(t \mp i)^{-1} \notin L^1(\mathbb{R})$
  so Eq. (6) is not Lebesgue-integrable on general $L^\infty(\mathbb{R})$ inputs).
- **Lean formalization & witness**:
  - Positive results (`1 < p < ∞`): `isUpperHalfPlaneHardy_upperCauchyExt`,
    `isLowerHalfPlaneHardy_lowerCauchyExt`, `tendsto_cauchyPlusSliceFn_nhdsGT`, and
    `tendsto_cauchyJumpSliceLpFn_nhdsGT` in [`AffineHardyLp.lean`](Papers/arxiv_1011_3947/AffineHardyLp.lean).
  - Counterexample witness (`p = 1`): `errata_ex7_cauchy_p_eq_one` in
    [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) proves that for $f(t) = \frac{1}{\pi(t^2 + 1)} \in L^1(\mathbb{R})$,
    the upper Cauchy extension evaluates on the horizontal slice $a = 1$ to
    $-(2\pi i (b + 2i))^{-1}$, which has infinite $L^1(\mathbb{R})$ norm and therefore does not lie
    in `IsUpperHalfPlaneHardy 1`.

---

### 4. Example 8 (line 318): Non-Holomorphic Elements of `L²(ℍ, dx dy)` in the Bergman Sum

- **Source text (`arXiv:1011.3947v2`, lines 315–319)**: States that a square-integrable function
  $f$ on the upper half-plane is represented as a sum $f(z) = \sum_k a_k f_k(z)$ with
  $f_k \in \mathcal{B}_k(\mathbb{R}^2_+)$ analytic in the discrete-series subspaces (printing
  $\mathcal{B}_n$ for $\mathcal{B}_k$ at line 318).
- **Statement note & clarification**: Every $f_k \in \mathcal{B}_k(\mathbb{R}^2_+)$ is holomorphic on
  $\mathbb{H}$, whereas $L^2(\mathbb{H}, dx\,dy)$ also contains non-holomorphic functions (for
  example $z \mapsto \bar{z} e^{-|z|^2}$). Thus each individual $SO(2)$-covariant projection maps
  into the holomorphic Bergman subspace $\mathcal{B}_k(\mathbb{H})$, and the holomorphic series
  represents elements of the holomorphic subspace $\mathcal{B}_2(\mathbb{H}) \subset L^2(\mathbb{H}, dx\,dy)$.
- **Lean formalization & witness**:
  - Positive results: `holomorphicBergmanSubspace`, `holomorphicBergmanSubrep`, and
    `so2WeightSubspace_jump_extract` in [`SL2DiscreteSeries.lean`](Papers/arxiv_1011_3947/SL2DiscreteSeries.lean).
  - Counterexample witness: `errata_ex8_bergman_nonholomorphic` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean)
    exhibits an explicit non-zero element of `BergmanSpace 2` outside `holomorphicBergmanSubspace 2`.

---

### 5. Example 11 (lines 345–356): `1 < p < ∞` Range for Littlewood–Paley Frequency Projectors

- **Source text (`arXiv:1011.3947v2`, lines 345–356)**: Defines the Littlewood–Paley fiducial
  projector $F : L^p(\mathbb{R}) \to L^p(\mathbb{R})$ by $(Ff)\hat{\ }(\lambda) = \chi_{[-2,-1]\cup[1,2]}(\lambda)\hat{f}(\lambda)$
  without stating $1 < p < \infty$ (citing Grafakos 2008, §5.1.1, where $1 < p < \infty$ is assumed).
- **Statement note & clarification**: Sharp-cutoff interval Fourier multipliers are bounded on
  $L^p(\mathbb{R})$ if and only if $1 < p < \infty$, since they are linear combinations of
  modulated Hilbert transforms, which fail strong-type boundedness at $p = 1$ and $p = \infty$.
- **Lean formalization & witness**:
  - Positive results (`1 < p < ∞`): `littlewoodPaleyProjLp`, `littlewoodPaleyProjLp_idemp`,
    `continuous_covariantTransformRep_littlewoodPaleyLp`, and
    `covariantTransformRep_littlewoodPaleyLp_intertwines` in
    [`AffineOperators.lean`](Papers/arxiv_1011_3947/AffineOperators.lean).
  - Counterexample witness (`p = 1, ∞`): `errata_ex11_littlewoodPaley_p_one_inf` in
    [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) proves directly that `littlewoodPaleyProj` itself is unbounded
    on both $L^1(\mathbb{R})$ and $L^\infty(\mathbb{R})$: `gaussianWavelet` lies in
    $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, yet its `littlewoodPaleyProj` image has a jump
    discontinuity of size $\sqrt{\pi}\,e^{-\pi^2} \neq 0$ at $\xi = 1$ on the Fourier side and
    therefore fails $L^1(\mathbb{R})$ integrability; $L^1$–$L^\infty$ duality via self-adjointness
    `littlewoodPaleyProj_adjoint` then refutes $L^\infty(\mathbb{R})$ boundedness.

---

### 6. Example 18 (lines 474–485): Normalization of Disk-Automorphism Matrix and Resolvent Factor

- **Source text (`arXiv:1011.3947v2`, lines 474–485)**:
  $$[\mathcal{W} T]\,(g) = F(g \cdot T) = -e^{i\phi}\Theta_T(z) D_T, \qquad
  g = \begin{pmatrix} e^{i\phi/2} & 0 \\ 0 & e^{-i\phi/2} \end{pmatrix}
  \begin{pmatrix} 1 & -z \\ -\bar{z} & 1 \end{pmatrix}.$$
- **Statement note & clarification**: Two small points arise when aligning this formula with the
  group $SU(1,1)$ and Sz.-Nagy–Foiaş (1970, Ch. VI, §1, (1.1)–(1.2)):
  1. The matrix $\begin{pmatrix} 1 & -z \\ -\bar{z} & 1 \end{pmatrix}$ has determinant
     $1 - |z|^2 \neq 1$ for $0 < |z| < 1$, so it is normalized by $(1 - |z|^2)^{-1/2}$ to lie in
     $SU(1,1)$.
  2. For general contractions $T$ and $z \neq 0$, the Sz.-Nagy–Foiaş identity carries the
     resolvent factor $(I - z T^*)^{-1}$ on the left:
     $D_{T^*} (I - z T^*)^{-1} (g \cdot T) (I - \bar{z} T) = -e^{i\phi} \Theta_T(z) D_T$
     (reducing to $D_{T^*} (g \cdot T) = -e^{i\phi} \Theta_T(0) D_T$ at $z = 0$).
- **Lean formalization & witnesses**:
  - Positive results: `su11RotDisc`, `charFn_mul_defectOp`, and
    `covariantTransform_su11RotDisc_charFn` in [`ContractionModel.lean`](Papers/arxiv_1011_3947/ContractionModel.lean).
  - Counterexample witnesses: `errata_ex18_unnormalized_disc_det` (proving determinant
    $1 - |z|^2 \neq 1$ for all $z \neq 0$) and `errata_ex18_characteristic_resolvent_needed`
    (showing $D_{T^*}(g \cdot T) \neq -e^{i\phi} \Theta_T(z) D_T$ and
    $D_{(g \cdot T)^*} \neq -e^{i\phi} \Theta_T(z) D_T$ for $T = \frac{1}{2} I$, $\phi = 0$, and
    $z = \frac{i}{4}$) in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean).

---

### 7. Proposition 23 (line 600): Unprimed `g⁻¹` vs Primed `g'⁻¹` in the Shifted Fiducial Operator

- **Source text (`arXiv:1011.3947v2`, lines 598–600)**: States that the right shift
  $[\mathcal{W} f]\,(g g')$ by $g'$ is the covariant transform defined by the fiducial operator
  $F' = F \circ \rho(g^{-1})$.
- **Statement note & clarification**: In $[\mathcal{W} f]\,(g g') = F(\rho((g g')^{-1}) f) =
  (F \circ \rho(g'^{-1}))(\rho(g^{-1}) f)$, the shift element in $F'$ is the primed inverse
  $g'^{-1}$ rather than $g^{-1}$.
- **Lean formalization & witness**:
  - Positive result: `rightRegularAction_covariantTransform` in [`Core.lean`](Papers/arxiv_1011_3947/Core.lean).
  - Counterexample witness: `errata_prop23_unprimed_shift` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) exhibits
    explicit elements $g = 1$ and $g' = (0\;1)$ in $S_3$ where right shift by $g'$ disagrees with
    evaluation at the unprimed action `operatorAction ... g F`.

---

### 8. Corollary 24 (line 623): Linear vs Conjugate-Linear Fiducial Coefficients

- **Source text (`arXiv:1011.3947v2`, lines 616–624)**: If $A F = 0$ for
  $A = \sum_j a_j d\rho^B_{X_j}$, states that $D [\mathcal{W} f] = 0$ where
  $D = \sum_j \bar{a}_j \mathcal{L}_{X_j}$.
- **Statement note & clarification**: Conjugated coefficients $\bar{a}_j$ arise when the annihilation
  condition is stated on a mother wavelet $w$ of a pairing $v \mapsto \langle w, v \rangle$ that is
  conjugate-linear in $w$ (as in Example 25, lines 641–646, where $d\rho^A + i d\rho^N$ annihilates
  the mother wavelet $(x + i)^{-1}$ and conjugates to $\mathcal{L}_A - i \mathcal{L}_N$, and in
  Corollary 26). When $A = \sum_j a_j d\rho^B_{X_j}$ acts directly on a $\mathbb{C}$-linear
  fiducial operator $F : V \to_{\mathbb{C}} U$, the intertwining of Proposition 23 gives
  unconjugated coefficients $D = \sum_j a_j \mathcal{L}_{X_j}$.
- **Lean formalization & witness**:
  - Positive results: `leftInvariantLieDeriv_sum_eq_zero_of_derivedOperatorRep` and
    `leftInvariantLieDeriv_sum_star_eq_zero_of_derivedVectorRep` in
    [`LieAndSL2.lean`](Papers/arxiv_1011_3947/LieAndSL2.lean).
  - Counterexample witness: `errata_cor24_linear_vs_conjugated` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean)
    verifies on $\mathbb{C}^\times$ with $\mathbb{C}$-linear $F = \mathrm{id}$ and $a_1 = 1, a_2 = i$
    that $\mathcal{L}_1 F + i \mathcal{L}_i F = 0$ whereas $\mathcal{L}_1 F + \bar{i} \mathcal{L}_i F \neq 0$.

---

### 9. Example 20 (line 531) vs Corollary 26 (lines 658–665): Inner-Product Linearity Slot, `w` vs `w₀`, and General Distributional Formulation

- **Source text (`arXiv:1011.3947v2`, line 531 & lines 652–670)**: Example 20 (line 531) pulls a
  scalar out of the second slot of $\langle \cdot, \cdot \rangle$ without conjugation
  ($\langle v, \rho(g)\chi(h)v_0 \rangle = \chi(h)\langle v, \rho(g)v_0 \rangle$, physics convention
  linear in the second slot), whereas Corollary 26 assumes $\int_G a(g)\rho(g)w\,dg = 0$ for a
  distribution $a \in V$ and $w \in V'$ and concludes for $F(g) = \langle f, \rho(g)w_0 \rangle$
  that $\int_G \bar{a}(g)(R(g)F)\,dg = 0$ (requiring conjugate-linearity in the mother-wavelet slot
  as well as $w = w_0$).
- **Statement note & clarification**:
  1. **Inner-product slot convention**: Under Lean/Mathlib's inner product `⟪x, y⟫_ℂ`
     (conjugate-linear in the first slot, linear in the second), `⟪f, ρ(g) w₀⟫_ℂ` is linear in the
     mother-wavelet slot `w₀` (matching Example 20 line 531's unconjugated second-slot linearity)
     and satisfies the unconjugated equation $\int_G a(g)\, R(g) F\,d\mu = 0$ when
     $\int_G a(g)\,\rho(g) w_0\,d\mu = 0$, whereas `⟪ρ(g) w₀, f⟫_ℂ` is conjugate-linear in `w₀`
     (matching Corollary 26's convention) and satisfies Corollary 26's conjugated equation
     $\int_G \overline{a(g)}\, R(g) F\,d\mu = 0$.
  2. **General distributional / dual-wavelet formulation and specializations**: Corollary 26 is
     formalized in full distributional generality on any test submodule `T : Submodule ℂ (G → ℂ)`
     satisfying the dual-orbit test membership hypothesis: for any linear distribution
     `a : T →ₗ[ℂ] ℂ` and dual / distributional mother wavelet `w : V → ℂ` (e.g. a functional in
     `V'`, without requiring a Hilbert-space structure or unimodularity of `G`), weak annihilation
     `∀ u : V, a (g ↦ w (ρ g⁻¹ u)) = 0` implies both the conjugate-distribution annihilation
     `conjDistribution a (g ↦ R(g) (dualWaveletTransform ρ w f) h) = 0` and the unconjugated
     companion `a (g ↦ R(g) (covariantTransform ρ w f) h) = 0`. Specializing `a` recovers both
     differential operators (Corollary 24 via left-invariant Lie derivatives
     `leftInvariantLieDeriv_sum_star_eq_zero_of_distributional`) and Bochner-integrable scalar
     weights (`integral_star_mul_rightRegularAction_eq_zero`,
     `integral_mul_rightRegularAction_inner_right_eq_zero`), together with explicit
     integro-differential and Dirac-delta dual-wavelet witnesses
     (`circle_integroDifferential_witness`, `dirac_dual_motherWavelet_witness`).
- **Lean formalization & witness**:
  - Positive results: `isInducedFiducialChar_waveletFiducialLeft` in
    [`HomogeneousPairings.lean`](Papers/arxiv_1011_3947/HomogeneousPairings.lean), and
    `distributional_conj_rightRegularAction_eq_zero_of_dual`,
    `distributional_rightRegularAction_eq_zero_of_dual`,
    `distributional_conj_rightRegularAction_eq_zero`,
    `leftInvariantLieDeriv_sum_star_eq_zero_of_distributional`,
    `integral_star_mul_rightRegularAction_eq_zero`,
    `integral_mul_rightRegularAction_inner_right_eq_zero`,
    `circle_integroDifferential_witness`, `dirac_dual_motherWavelet_witness` in
    [`LieAndSL2.lean`](Papers/arxiv_1011_3947/LieAndSL2.lean).
  - Counterexample witness: `errata_ex20_cor26_conjugation_slot` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean)
    verifies both conventions simultaneously on $\mathbb{Z}/4\mathbb{Z}$, showing that each
    annihilates its matching operator while giving the non-zero value $2$ under the opposite
    conjugation choice, and shows failure when $w \neq w_0$.

---

### 10. Example 25 (lines 632 & 645): Translation Subgroup `(1, t)` vs `(0, t)` and `p = 1` Prefactor in the PDE

- **Source text (`arXiv:1011.3947v2`, lines 629–647)**: Line 632 writes the one-parameter
  subgroups of $ax + b$ as $(e^t, 0)$ and $(0, t)$; lines 643–646 state that for $p = 1$, the
  covariant transform $W = \mathcal{W}_1(F_+) f$ with fiducial $F_+$ consists of null solutions to
  $\mathcal{L}_A - i\mathcal{L}_N = -i a (\partial_b + i\partial_a)$.
- **Statement note & clarification**:
  1. In $(a, b) \in \mathrm{Aff}$ with $a > 0$ and group law $(a, b)(a', b') = (a a', a b' + b)$,
     the translation subgroup is $(1, t)$ rather than $(0, t)$ (since $a = 0 \notin \mathbb{R}_+$).
  2. At $p = 1$, $[\mathcal{W}_1(F_+) f]\,(a, b) = a \cdot \mathcal{C}f(b + i a)$ carries an explicit
     factor $a^{1/1} = a$ from Eq. (5). Consequently, the normalized Cauchy integral
     $a^{-1}[\mathcal{W}_1(F_+) f]\,(a, b)$ is annihilated by $\mathcal{L}_A - i\mathcal{L}_N$,
     whereas the raw covariant transform $W = \mathcal{W}_1(F_+) f$ satisfies the eigenvalue
     equation $(\mathcal{L}_A - i\mathcal{L}_N) W = W$.
- **Lean formalization & witness**:
  - Positive results: `affSubgroupN` in [`AffineOperators.lean`](Papers/arxiv_1011_3947/AffineOperators.lean), and
    `cauchyRiemann_covariantTransformRep_cauchyPlus_one` /
    `eigenEquation_covariantTransformRep_cauchyPlus_one` in
    [`AffinePDEAndPairing.lean`](Papers/arxiv_1011_3947/AffinePDEAndPairing.lean).
  - Counterexample witness: `errata_ex25_subgroup_typo_and_pde` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean)
    verifies both the subgroup coordinates and that $(\mathcal{L}_A - i\mathcal{L}_N) W \neq 0$ for
    $f(t) = \frac{1}{\pi(t^2 + 1)} \in L^1(\mathbb{R})$ at $(1, 0)$.

---

### 11. Examples 31 & 32 (Eqs. (15)–(16), lines 870–875 & 911–915): Dilation Scaling of Unweighted Hardy Pairings

- **Source text (`arXiv:1011.3947v2`, lines 870–875 and 911–915)**: Defines the Hardy pairings on
  the $ax + b$ group and on $SL(2, \mathbb{R})$ (in Iwasawa coordinates $(a, b, \theta)$) by
  $$\langle f_1, f_2 \rangle = \lim_{a \to 0} \int_{-\infty}^{\infty} f_1(a, b)\,\overline{f_2(a, b)}\,db,
  \qquad
  \langle f_1, f_2 \rangle = \lim_{a \to 0} \int_{-\infty}^{\infty} f_1(a, b, \theta)\,\overline{f_2(a, b, \theta)}\,db\,d\theta,$$
  and states that these pairings are invariant on $ax + b$ and $SL(2, \mathbb{R})$ respectively.
- **Statement note & clarification**: Both unweighted pairings are invariant under left
  translations $(1, b_0)$ (and right $SO(2)$ rotations on $SL(2,\mathbb{R})$). Under left dilation
  by $(a_0, 0)$ with $a_0 > 0$, however, the change of variables $b \mapsto a_0 b$ scales the
  unweighted boundary integral on scalar functions by $a_0$:
  $\langle L_{(a_0, 0)} f_1, L_{(a_0, 0)} f_2 \rangle = a_0 \langle f_1, f_2 \rangle$. Full left
  invariance on scalar functions holds after including the boundary density factor $a^{-1}$ (which
  is absorbed automatically when functions on $G$ carry the $L^2(\mathbb{R})$ prefactor $a^{1/2}$ of
  Eq. (5) / conformal weight $1$ of Example 21).
- **Lean formalization & witnesses**:
  - Positive results: `isLeftInvariantPairing_affWeightedHardyPairing`,
    `affHardyWeakInverse_intertwines`, and `affHardyWeakInverse_normalizedGaussianWavelet` in
    [`AffinePDEAndPairing.lean`](Papers/arxiv_1011_3947/AffinePDEAndPairing.lean);
    `isLeftInvariantPairing_sl2NormalizedHardyPairing`,
    `sl2WeakInverseCovariantTransform_covariantTransform`, and
    `sl2WeakInverseCovariantTransform_intertwines` in
    [`SL2HardyPairing.lean`](Papers/arxiv_1011_3947/SL2HardyPairing.lean).
  - Counterexample witnesses: `errata_ex31_hardyPairing_not_dilate_invariant` and
    `errata_ex32_sl2HardyPairing_not_dilate_invariant` in [`Errata.lean`](Papers/arxiv_1011_3947/Errata.lean) demonstrate
    scaling by $a_0 = 2 \neq 1$ for explicit non-zero functions on `Aff` and `SL(2, ℝ)`.
