# Outage Rates and Outage Durations of Opportunistic Relaying Systems (`arXiv:1005.0732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical results in:

> Zoran Hadzi-Velkov and Nikola Zlatanov, *"Outage Rates and Outage Durations of Opportunistic Relaying Systems"*, `arXiv:1005.0732v1`, *IEEE Communications Letters*, vol. 14, no. 2, pp. 148–150, February 2010.

## Formalization Notes

1. **Conditioning order in Equation (10) (`Outage_Rates_Opportunistic_Relaying_Arxiv.tex`, Section III-A, lines 210–216, `arXiv:1005.0732v1`)**
   - **Source statement**: In Section III-A, `P_k(w)` is introduced as *"the conditional probability that the selection variable $W_k$ of $R_k$ drops below $w$"* and written as
     $$P_k(w) = \mathrm{Pr}\{W_k \le w \mid W_k \textrm{ is max}\} = \prod_{i=1,\, i \ne k}^M F_{W_i}(w).$$
   - **Note**: For mutually independent continuous random variables $W_1, \dots, W_M$ with cumulative distribution functions $F_{W_i}$, the product $\prod_{i \ne k} F_{W_i}(w)$ equals the probability that all other branches lie at or below $w$:
     $$\prod_{i=1,\, i \ne k}^M F_{W_i}(w) = \mathrm{Pr}\{\forall i \ne k,\; W_i \le w\} = \mathrm{Pr}\{W_k \textrm{ is max} \mid W_k = w\},$$
     which is the factor required in the joint density identity (Equation 9) and system average outage rate (Equation 11). Reversing the conditioning event as $\mathrm{Pr}\{W_k \le w \mid W_k \textrm{ is max}\}$ gives a different quantity: in the symmetric independent case $F_{W_i} = F_W$, $\mathrm{Pr}\{W_k = \max_i W_i\} = 1/M$ and $\mathrm{Pr}\{W_k \le w,\, W_k = \max_i W_i\} = \frac{1}{M}\mathrm{Pr}\{W_{\max} \le w\} = \frac{1}{M} F_W(w)^M$, so
     $$\mathrm{Pr}\{W_k \le w \mid W_k \textrm{ is max}\} = F_W(w)^M \ne F_W(w)^{M-1} = \prod_{i \ne k} F_{W_i}(w)$$
     whenever $M \ge 2$ and $0 < F_W(w) < 1$.
   - **Lean counterexample & amended statement**:
     - Counterexample on $M = 2$ independent identically distributed Rayleigh branches ($\Omega = 1$, $w = 1$, where $\mathrm{Pr}\{W_0 \le 1 \mid W_0 = W_{\max}\} = (1 - e^{-1})^2 \ne 1 - e^{-1} = P_0(1)$): `Papers.arxiv_1005_0732.exists_cond_iic_given_isMax_ne_otherBranchesOutageProb` in [`GeneralOutage.lean`](Papers/arxiv_1005_0732/GeneralOutage.lean).
     - Amended identity `Pr{∀ i ≠ k, W_i ≤ w} = ∏_{i ≠ k} F_{W_i}(w)`: `Papers.arxiv_1005_0732.measureReal_otherBranches_le_eq_otherBranchesOutageProb` in [`GeneralOutage.lean`](Papers/arxiv_1005_0732/GeneralOutage.lean).

## Source & Attribution

- **Title**: *Outage rates and outage durations of opportunistic relaying systems*
- **Author(s)**: Zoran Hadzi-Velkov, Nikola Zlatanov
- **Copyright**: Copyright © 2010 Zoran Hadzi-Velkov, Nikola Zlatanov (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1005.0732 (`arXiv:1005.0732v1`); DOI: https://doi.org/10.1109/LCOMM.2010.02.091683; IEEE Communications Letters, vol. 14, no. 2, pp 148-150, February 2010
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every mathematical model, probability distribution, joint state-derivative density, average outage rate (AOR), average outage duration (AOD), and symmetric fixed-endpoint normalization in Sections II, III-A, III-B, III-C, and IV of `arXiv:1005.0732v1` (Equations 1–21) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Canonical probabilistic and analytic carriers**:
  - Rayleigh-faded hop channel gains are realized as `TauCeti.Probability.weibullMeasure 2 (Real.sqrt Ω)` and `weibullPDFReal 2 (Real.sqrt Ω)`.
  - Zero-mean Gaussian time derivatives under 2D isotropic scattering are realized via `ProbabilityTheory.gaussianReal 0 v` and `ProbabilityTheory.gaussianPDFReal 0 v`.
  - Cumulative distribution functions, independence, and pushforward laws use `ProbabilityTheory.cdf`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, and `ProbabilityTheory.HasLaw`.
  - The first-order modified Bessel function of the second kind $K_1$ in Equation (20) uses `Real.besselK 1` (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`), proved from Basset–Macdonald's integral representation (`Real.besselK_eq_basset_integral`).
- **Scope notes**:
  - The Monte Carlo simulation data points plotted in Figures 1 and 2 and the numerical Gauss–Hermite quadrature remark after Equation (21) are empirical/numerical illustrations in the letter rather than symbolic theorems; the exact analytical expressions plotted in Figures 1 and 2 (`N / f_{m0}` and `T · f_{m0}` for symmetric fixed-endpoint DF and AF opportunistic relaying) are formalized in `DecodeAndForward.lean` and `AmplifyAndForward.lean`.
  - One conditioning-order discrepancy in Equation (10) is documented with a compiling Lean counterexample on independent Rayleigh channels and the repaired conditional probability identity in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II-A, II-B, II-C (System model, mobility, capacity outage) | Eqs. (1)–(8) | [`SystemModel.lean`](Papers/arxiv_1005_0732/SystemModel.lean) | `rayleighMeasure`, `instSNR`, `avgSNR`, `bestRelay`, `maxSelectionVar`, `dfSelectionVar`, `instSNR_dfSelectionVar`, `afGainParam`, `afSelectionVar`, `instSNR_afSelectionVar`, `dopplerDerivVar`, `dopplerDerivStd`, `dualHopCapacity`, `outageThreshold`, `dualHopCapacity_le_iff` |
| Section III-A (General AOR and AOD) | Eqs. (9)–(12) | [`GeneralOutage.lean`](Papers/arxiv_1005_0732/GeneralOutage.lean) | `otherBranchesOutageProb`, `measureReal_otherBranches_le_eq_otherBranchesOutageProb`, `exists_cond_iic_given_isMax_ne_otherBranchesOutageProb`, `maxOutageProb`, `measureReal_maxSelectionVar_le_eq_maxOutageProb`, `maxJointPDF`, `map_maxSelectionVar_deriv_eq_withDensity_maxJointPDF`, `riceLevelCrossingRate`, `systemOutageRate`, `systemOutageRate_eq_sum`, `systemOutageDuration`, `systemOutageDuration_eq_inv_mul_prod`, `systemOutageDuration_eq_inv_sum_div` |
| Section III-B & Section IV (Decode-and-forward relaying) | Eqs. (13)–(19) | [`DecodeAndForward.lean`](Papers/arxiv_1005_0732/DecodeAndForward.lean) | `dfRayleighRate`, `dfBranchMeasure`, `dfBranchPDF`, `dfBranchPDF_eq_hop_sum`, `dfBranchPDF_of_pos`, `hasLaw_dfSelectionVar`, `dfDerivSelector`, `hasDerivAt_dfSelectionVar`, `dfJointPDF`, `map_dfSelectionVar_deriv_eq_withDensity_dfJointPDF`, `dfDerivPDF`, `dfJointPDF_eq_mul`, `hasLaw_dfDerivSelector_and_indepFun`, `riceLevelCrossingRate_dfJointPDF_doppler`, `dfSystemOutageRate_eq_sum`, `dfSystemOutageDuration_eq_inv_sum_div`, `dfSystemOutageRate_symm_fixed_div`, `dfSystemOutageDuration_symm_fixed_mul` |
| Section III-C & Section IV (Amplify-and-forward relaying) | Eqs. (20)–(21) | [`AmplifyAndForward.lean`](Papers/arxiv_1005_0732/AmplifyAndForward.lean) | `afBesselArg`, `afOutageCDF`, `afOutageCDF_of_pos`, `measureReal_afSelectionVar_le_eq`, `cdf_map_afSelectionVar_eq`, `afDerivFormula`, `hasDerivAt_afSelectionVar`, `afJointPDF`, `map_afSelectionVar_deriv_eq_withDensity_afJointPDF`, `afOutageRateFormula`, `riceLevelCrossingRate_afJointPDF_eq`, `afSystemOutageRate_eq`, `afSystemOutageDuration_eq`, `afNormalizedSystemOutageRate_eq`, `afNormalizedSystemOutageDuration_eq` |
