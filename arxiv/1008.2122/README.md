# Secret Key and Private Key Constructions for Simple Multiterminal Source Models (`arXiv:1008.2122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Chunxuan Ye and Prakash Narayan, *Secret Key and Private Key Constructions for Simple Multiterminal Source Models* (`arXiv:1008.2122v1`, 2010).

## Source & Attribution

- **Title**: *Secret Key and Private Key Constructions for Simple Multiterminal Source Models*
- **Author(s)**: Chunxuan Ye, Prakash Narayan
- **Copyright**: Copyright © 2010 Chunxuan Ye, Prakash Narayan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1008.2122 (`arXiv:1008.2122v1`); arXiv cs.IT (2010)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and algebraic code constructions in the compiled source (`paper-final.tex`, `arXiv:1008.2122v1`) are formalized in Lean 4 with zero `sorry`s, strictly under standard Lean axioms.

Where the paper uses standard asymptotic shorthand or omits routine boundary/domain guards—taking the integer floor $M_n = \lfloor 2^{n(I - \varepsilon')} \rfloor$ for key alphabet sizes in Theorems 2 and 4, stating the support and positive-capacity hypotheses for the general additive-channel Remark after Theorem 4, and recording the nontriviality and interior-interval hypotheses for Appendix B Lemma 2 and BSC ML strict monotonicity—the formalization states those hypotheses explicitly and includes boundary/integrality check theorems alongside complete proofs of all downstream results; see [Formalization Notes](#formalization-notes).

Section V.B (`paper-final.tex:1371-1427`, Figures 1 and 2 in `Fig1.eps` / `Fig2.eps`) presents numerical Monte Carlo belief-propagation simulations plotting key bit error rate (KBER) against $H(X_1 \mid X_2) = h(p)$ for `(3,4)`-regular, `(3,6)`-regular, and irregular LDPC codes of blocklength $10^3$, and Section VI (`paper-final.tex:1431-1495`) provides closing qualitative discussion; neither empirical plot nor qualitative discussion introduces new formal theorems, whereas the underlying algebraic systematic LDPC and modified standard-array construction in Section V.A is formalized in `Papers/arxiv_1008_2122/ModelOne.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_1008_2122`)

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_1008_2122.lean` | Umbrella module re-exporting all nine paper submodules. |
| [`Defs.lean`](Papers/arxiv_1008_2122/Defs.lean) | Base-2 Shannon entropy, conditional entropy, mutual information, conditional mutual information, chain-rule subadditivity (eq. `(37)`), i.i.d. DMMS source laws, interactive multi-round protocols, and Definition 1 (`IsEpsSecretKey`, `IsEpsPrivateKey`, `IsAchievableSKRate`, `IsStronglyAchievableSKRate`, `IsAchievablePKRate`, `IsStronglyAchievablePKRate`, and capacities). |
| [`Typicality.lean`](Papers/arxiv_1008_2122/Typicality.lean) | Empirical types and joint types, polynomial type-count bounds, weakly typical/jointly typical/conditionally typical sets, Proposition 1 (eqs. `(7)`–`(8)` and Appendix A proof via strong typicality and Pinsker's inequality), and regular-subset fiber partition machinery (`regularFiberAssign`, `regularFiberKeep`). |
| [`ModelOne.lean`](Papers/arxiv_1008_2122/ModelOne.lean) | Lemma 1 (`lemma_1`, Elias BSC coding theorem), Model 1 joint PMF (`modelOnePMF`, `modelOneSourcePMF`) and virtual BSC decomposition, standard-array key construction, Theorem 1 (`theorem_1`, eqs. `(11)`–`(14)`), ML-error and rate-gap remarks, strong SK achievability (`isStronglyAchievableSKRate_modelOne`), and Section V.A systematic LDPC generator/parity-check matrices and modified standard arrays. |
| [`ModelTwo.lean`](Papers/arxiv_1008_2122/ModelTwo.lean) | Model 2 asymmetric binary source (`modelTwoPMF`, `modelTwoSourcePMF`), capacity $h(p+q-2pq)-h(p)$, regular-subset construction with $M = \lfloor 2^{n(I - \varepsilon')} \rfloor$, Theorem 2 (`theorem_2_repaired`, `theorem_2_of_pos`), strong SK achievability (`isStronglyAchievableSKRate_modelTwo`), non-vacuity (`theorem_2_nonvacuous`), and integrality check for unfloored eq. `(19)` (`theorem_2_literal_eq_disproof`). |
| [`ModelThree.lean`](Papers/arxiv_1008_2122/ModelThree.lean) | Tree-structured Markov chains (`IsTreeMarkovChain`, `IsModelThreeSource`), exact edge-product PMF factorization (`modelThree_pmf_eq_prod`) and non-vacuity (`exists_modelThreeSource`), root-difference independence, successive ML path estimation (`pathEstimate`), Proposition 2 (`prop2_successive_ml_error_lt`, `prop2_all_terminals_agree_gt`), Theorem 3 (`theorem_3`, eqs. `(22)`–`(25)`), and strong SK achievability (`isStronglyAchievableSKRate_modelThree`). |
| [`ModelFour.lean`](Papers/arxiv_1008_2122/ModelFour.lean) | Model 4 triple PMF (`modelFourPMF`, `modelFourSourcePMF`, eq. `(26)`), additive decomposition `(X₃, X₂ - X₃, X₁ - (X₂ + X₃)) ~ Unif × Bern(q) × Bern(p)` (eq. `(27)`), marginals, conditional mutual information $h(p+q-2pq)-h(p)$, and general additive-channel source predicate `IsModelFourAdditiveSource` (`Remark` after Theorem 4). |
| [`ModelFourProtocol.lean`](Papers/arxiv_1008_2122/ModelFourProtocol.lean) | Model 4 conditioned regular-subset PK protocol (`modelFourTypeKey`, `modelFourKeep`, `modelFourKey1`, `modelFourKey2`, `modelFourTranscript`), exponential tail on $T_{X_1 \mid X_3, \xi}^n(\mathbf{X}_3) \setminus \mathcal{F}(\mathbf{X}_3)$, Slepian–Wolf error identity, exact uniformity and zero conditional leakage $I_2(K_1 \wedge (\mathbf{X}_3, \mathbf{F})) = 0$, and `IsRealizableEpsPK` soundness. |
| [`ModelFourTheorem.lean`](Papers/arxiv_1008_2122/ModelFourTheorem.lean) | Theorem 4 (`theorem_4_general_repaired`, `theorem_4_repaired`), strong PK achievability (`isStronglyAchievablePKRate_general`, `isStronglyAchievablePKRate_modelFour`), non-vacuity (`theorem_4_nonvacuous`), and integrality checks for unfloored eq. `(31)` (`theorem_4_general_literal_eq_disproof`, `theorem_4_literal_eq_disproof`). |
| [`LemmaTwo.lean`](Papers/arxiv_1008_2122/LemmaTwo.lean) | Quasiadmissibility (`IsUpperSet`) characterization, Hamming-weight multilinear polynomial identity, Appendix B Lemma 2 (`lemma_2_repaired_nonneg`, `lemma_2_repaired_pos`), boundary and trivial-set witnesses (`lemma_2_literal_disproof*`), degraded BSC cascade identity (`bsc_degraded_cascade`), and strict monotonicity of BSC coset/ML decoding error (`bsc_ml_error_strictMono_of_ne_bot`, `bsc_ml_error_syndrome_lt_of_ne_bot`). |

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.InformationTheory.Coding.RandomLinearBSC`: Chernoff upper-tail bound for Hamming weight, finite-field matrix kernel/rank-deficiency counts, and Elias's random linear coding theorem for the BSC under standard Lean axioms (`exists_parityCheckMatrix_bscCosetLeader_error_lt`, `exists_linearCode_bscCosetLeader_error_lt`).
- `PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity`: Canonical weight-then-lexicographic coset leaders, Peterson–Weldon upward closure (`isUpperSet_lexCosetErrorSet`), Roman's syndrome-ML/section invariance of BSC decoding error, Margulis–Russo monotonicity and sharp interior derivative positivity on `(0, 1)`, and the $(3, 1)$ binary repetition code calculation.

## Verification

Verified on a single commit with:

```bash
lake build \
  PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity \
  PaperLib.InformationTheory.Coding.RandomLinearBSC
lake exe runLinter --no-build \
  PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity \
  PaperLib.InformationTheory.Coding.RandomLinearBSC
lake exe module-system Papers.arxiv_1008_2122 \
  PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity \
  PaperLib.InformationTheory.Coding.RandomLinearBSC
lake exe axioms --module Papers.arxiv_1008_2122
lake exe axioms --module PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
lake exe axioms --module PaperLib.InformationTheory.Coding.RandomLinearBSC
```

## Formalization Notes

The notes below record minor notational clarifications and explicit domain or boundary hypotheses adopted when formalizing Chunxuan Ye and Prakash Narayan, *Secret Key and Private Key Constructions for Simple Multiterminal Source Models* (`arXiv:1008.2122v1`, `paper-final.tex`). Where an implicit rounding convention or boundary condition prevents a literal reading from holding verbatim in Lean, the package includes an explicit boundary/integrality check under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the explicit formalized statement and complete proofs of all downstream results.

### 1. Theorem 2, eq. `(19)`: Integer rounding of the key alphabet size

- **Source location**: `paper-final.tex:656-657, 666, 672, 695, 699` (`arXiv:1008.2122v1`, eqs. `(18)`–`(19)`).
- **Clarification**: Following standard information-theoretic shorthand, the Model 2 regular-subset construction treats $2^{n[I(X_1 \wedge X_2) - \varepsilon']}$ as the integer size of each regular subset and of the key alphabet $\mathcal{K}_1$, writing both $H(K_1) = \log |\mathcal{K}_1|$ (eq. `(18)`) and $\frac{1}{n} H(K_1) = h(p + q - 2pq) - h(p) - \varepsilon'$ (eq. `(19)`) for all sufficiently large $n$. Because $0 < I(X_1 \wedge X_2) - \varepsilon' < 1$, the real number $2^{n(I - \varepsilon')}$ cannot be a positive integer for every $n \ge N_0$ (in particular not for consecutive blocklengths $n$ and $n + 1$).
- **Integrality check and non-vacuity**:
  - `Papers.arxiv_1008_2122.theorem_2_literal_eq_disproof` in [`ModelTwo.lean`](Papers/arxiv_1008_2122/ModelTwo.lean) verifies under standard Lean axioms that for all $0 < p < \tfrac{1}{2}$, $0 < q < 1$, and $0 \le \varepsilon' < h(p + q - 2pq) - h(p)$, no sequence of finite uniform keys $(\kappa_n, K_{1,n})$ can satisfy both $H_2(K_{1,n}) = \log_2 |\kappa_n|$ and $\frac{1}{n} H_2(K_{1,n}) = h(p + q - 2pq) - h(p) - \varepsilon'$ for all $n \ge N_0$.
  - `Papers.arxiv_1008_2122.theorem_2_nonvacuous` exhibits explicit parameters $(p, q, \xi, \varepsilon, \varepsilon')$ satisfying all standing and local hypotheses.
- **Formalized statement and downstream proofs**: Taking the integer floor $M_n = \lfloor 2^{n(I(X_1 \wedge X_2) - \varepsilon')} \rfloor \ge 1$ yields an exact uniform key of entropy $H_2(K_1) = \log_2 M_n$ and zero leakage, with rate bounds
  $$I(X_1 \wedge X_2) - \varepsilon' - \frac{1}{n} < \frac{1}{n} H_2(K_1) \le I(X_1 \wedge X_2) - \varepsilon',$$
  formalized in `Papers.arxiv_1008_2122.theorem_2_repaired` and `Papers.arxiv_1008_2122.theorem_2_of_pos`, establishing strong SK achievability for every $0 \le R < h(p + q - 2pq) - h(p)$ in `Papers.arxiv_1008_2122.isStronglyAchievableSKRate_modelTwo`.

### 2. Theorem 4, eq. `(31)`: Integer rounding of the key alphabet size

- **Source location**: `paper-final.tex:887-890, 900, 905-906, 929, 933` (`arXiv:1008.2122v1`, eqs. `(30)`–`(31)`).
- **Clarification**: As in Theorem 2, the Model 4 conditioned regular-subset PK construction uses the standard asymptotic shorthand of taking each regular subset and $\mathcal{K}_1$ to have size $2^{n[I(X_1 \wedge X_2 \mid X_3) - \varepsilon']}$, writing both $H(K_1) = \log |\mathcal{K}_1|$ (eq. `(30)`) and $\frac{1}{n} H(K_1) = I(X_1 \wedge X_2 \mid X_3) - \varepsilon'$ (eq. `(31)`) for all sufficiently large $n$. Since $0 < I(X_1 \wedge X_2 \mid X_3) - \varepsilon' < 1$, exact integrality cannot hold for every $n \ge N_0$.
- **Integrality check and non-vacuity**:
  - `Papers.arxiv_1008_2122.theorem_4_literal_eq_disproof` (Model 4) and `Papers.arxiv_1008_2122.theorem_4_general_literal_eq_disproof` (general additive-channel sources `IsModelFourAdditiveSource`) in [`ModelFourTheorem.lean`](Papers/arxiv_1008_2122/ModelFourTheorem.lean) verify under standard Lean axioms that exact equality cannot hold for all $n \ge N_0$ with integer alphabet sizes.
  - `Papers.arxiv_1008_2122.theorem_4_nonvacuous` witnesses joint satisfiability of all standing and local hypotheses.
- **Formalized statement and downstream proofs**: Taking the integer floor $M_n = \lfloor 2^{n(I(X_1 \wedge X_2 \mid X_3) - \varepsilon')} \rfloor \ge 1$ preserves exact uniformity $H_2(K_1) = \log_2 M_n$ and zero conditional leakage $I_2(K_1 \wedge (\mathbf{X}_3, \mathbf{F})) = 0$, while giving
  $$I(X_1 \wedge X_2 \mid X_3) - \varepsilon' - \frac{1}{n} < \frac{1}{n} H_2(K_1) \le I(X_1 \wedge X_2 \mid X_3) - \varepsilon',$$
  formalized in `Papers.arxiv_1008_2122.theorem_4_repaired` and `Papers.arxiv_1008_2122.theorem_4_general_repaired`, yielding strong PK achievability for every $0 \le R < I(X_1 \wedge X_2 \mid X_3)$ in `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_modelFour` and `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_general`.

### 3. Appendix B, Lemma 2 and BSC ML strict monotonicity: Nontriviality and interior-interval hypotheses

- **Source location**: `paper-final.tex:1606-1635` (`arXiv:1008.2122v1`, Appendix B Lemma 2 citing Margulis 1974 and the ensuing BSC ML monotonicity consequence).
- **Clarification**: Lemma 2 is stated as: *"If $\Omega$ is a quasiadmissible subset of $\{0,1\}^n$, then for $0 \le p \le 1$, $\frac{d\mu_p(\Omega)}{dp} > 0$."* Three boundary and nontriviality hypotheses are made explicit in the formalization:
  1. For the trivial quasiadmissible subsets $\Omega = \emptyset$ and $\Omega = \{0,1\}^n$, $\mu_p(\Omega)$ is constant ($0$ or $1$), so its derivative is identically $0$.
  2. Even when $\Omega$ is nonempty and proper ($\Omega \ne \emptyset$ and $\Omega \ne \{0,1\}^n$), the derivative can vanish at the closed-interval endpoints $p = 0$ and $p = 1$. For example, the decoding error set $\Omega = \{\omega \in \{0,1\}^3 : \mathrm{wt}(\omega) \ge 2\}$ of the $(3, 1)$ binary repetition code is nonempty, proper, and quasiadmissible, with $\mu_p(\Omega) = 3p^2 - 2p^3$ and $\frac{d\mu_p(\Omega)}{dp} = 6p(1 - p) = 0$ at $p = 0$ and $p = 1$.
  3. In the ensuing BSC maximum-likelihood comparison (`paper-final.tex:1629-1633`), strict monotonicity of the decoding error probability for $0 \le p_1 < p_2 \le 1$ requires the binary linear code $C$ to be nontrivial ($C \ne \bot$), since for the zero code $C = \bot$ every sequence is its own coset leader ($\Omega' = \emptyset$) and the decoding error is identically $0$.
- **Boundary and trivial-set witnesses**: In [`LemmaTwo.lean`](Papers/arxiv_1008_2122/LemmaTwo.lean), proved under standard Lean axioms:
  - `Papers.arxiv_1008_2122.lemma_2_literal_disproof_empty` and `Papers.arxiv_1008_2122.lemma_2_literal_disproof_univ` record that $\emptyset$ and `Set.univ` are quasiadmissible (`IsUpperSet`) with zero derivative everywhere.
  - `Papers.arxiv_1008_2122.lemma_2_literal_disproof_endpoint` exhibits the $(3, 1)$ binary repetition code's canonical error set `lexCosetErrorSet (repetitionCode (ZMod 2) (Fin 3))` as an explicit nonempty proper `IsUpperSet` witness whose derivative vanishes at $p = 0$ and $p = 1$, and `Papers.arxiv_1008_2122.lemma_2_literal_disproof` verifies that strict positivity cannot hold uniformly at all $p \in [0, 1]$.
- **Formalized statement and downstream proofs**: For any quasiadmissible subset $\Omega \subseteq \{0,1\}^n$, $\frac{d\mu_p(\Omega)}{dp} \ge 0$ holds on $p \in [0, 1]$ (`Papers.arxiv_1008_2122.lemma_2_repaired_nonneg`); whenever $\Omega$ is also nonempty and proper, $\frac{d\mu_p(\Omega)}{dp} > 0$ holds on the open interval $p \in (0, 1)$ (`Papers.arxiv_1008_2122.lemma_2_repaired_pos`). Together with the nontrivial-code hypothesis $C \ne \bot$, this interior positivity implies strict monotonicity of $\mu_p(\Omega)$ and of BSC coset/ML decoding error across the full closed interval $p \in [0, 1]$ (`Papers.arxiv_1008_2122.bsc_ml_error_strictMono_of_ne_bot`, `Papers.arxiv_1008_2122.bsc_ml_error_syndrome_lt_of_ne_bot`, alongside non-strict monotonicity `Papers.arxiv_1008_2122.bsc_ml_error_mono` for arbitrary $C$), supporting Proposition 2 and Theorem 3 (`Papers.arxiv_1008_2122.prop2_successive_ml_error_lt`, `Papers.arxiv_1008_2122.theorem_3`).

### 4. Remark after Theorem 4 (eq. `(27)`): Domain hypotheses for general additive-channel sources

- **Source location**: `paper-final.tex:846-852, 937-939` (`arXiv:1008.2122v1`, eq. `(27)` and the Remark after Theorem 4).
- **Clarification**: The Remark after Theorem 4 observes that the PK construction extends to any joint pmf $P_{X_1 X_2 X_3}$ satisfying the additive-channel model $X_1 = X_2 \oplus X_3 \oplus V$ of eq. `(27)` with $V \sim \mathrm{Bern}(p)$ ($0 < p < \tfrac{1}{2}$) independent of $(X_2, X_3)$. In Lean, `Papers.arxiv_1008_2122.IsModelFourAdditiveSource` in [`ModelFour.lean`](Papers/arxiv_1008_2122/ModelFour.lean) records two explicit domain hypotheses in addition to eq. `(27)`:
  1. **Full support on $X_3$**: $\forall x_3 \in \{0, 1\},\, P_{X_3}(x_3) > 0$, which guarantees that the marginal $P_{X_1 X_3}$ has full support on $\{0, 1\}^2$ (`Papers.arxiv_1008_2122.forall_pos_marginal13_of_isModelFourAdditiveSource`) so Proposition 1 applies directly to $P_{X_1 X_3}$ without zero-mass terms.
  2. **Positive conditional mutual information**: $I_2(X_1 \wedge X_2 \mid X_3) > 0$, which is needed for the positive-rate parameter regime $0 < 2\xi + \varepsilon < \varepsilon' < I_2(X_1 \wedge X_2 \mid X_3)$ (eq. `(27)` alone permits degenerate distributions such as constant $X_2$, for which $I_2(X_1 \wedge X_2 \mid X_3) = 0$).
- **Scope and instantiation**: Both hypotheses hold automatically for the Model 4 distribution in eq. `(26)` whenever $0 < p < \tfrac{1}{2}$ and $0 < q < 1$ (`Papers.arxiv_1008_2122.isModelFourAdditiveSource_modelFourSourcePMF`), and `Papers.arxiv_1008_2122.theorem_4_general_repaired` and `Papers.arxiv_1008_2122.isStronglyAchievablePKRate_general` establish Theorem 4 and strong PK achievability for every source satisfying `IsModelFourAdditiveSource`.
