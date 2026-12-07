# Elements with $r$-th Roots in Finite Groups (`arXiv:1008.2055`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of *Elements with $r$--th roots in finite groups* by E. Khamseh, M. R. R. Moghaddam, F. G. Russo, and F. Saeedi (`arXiv:1008.2055`, compiled source `main.tex`, lines 1–448).

## Source & Attribution

- **Title**: *Elements with r-th roots in finite groups*
- **Author(s)**: Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, Farshid Saeedi
- **Copyright**: Copyright © 2010 Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, Farshid Saeedi (retained under CC BY 3.0).
- **Source**: [https://arxiv.org/abs/1008.2055](https://arxiv.org/abs/1008.2055) (`arXiv:1008.2055`, compiled source lines 1–448 of `main.tex`; arXiv math.GR, 2010).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) ([https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/), legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv_1008_2055.lean`](Papers/arxiv_1008_2055/), [`Papers/arxiv_1008_2055/*.lean`](.), [`PaperLib/GroupTheory/Order/CentralRootCount.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Order/CentralRootCount.lean)) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint**: Every theorem in this formalization (and its prerequisite infrastructure in [`PaperLib/GroupTheory/Order/CentralRootCount.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Order/CentralRootCount.lean)) is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s, zero external axioms, and zero unproven conjecture hypotheses.
- **Refinements and discharged assumptions**: Five statements or proof steps in `arXiv:1008.2055v4` require sharpened hypotheses or adjustments as stated; each is accompanied by compiling counterexamples on canonical finite groups and fields in [`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean) and detailed under `## Formalization Notes` below. In particular:
  - Remark 2.1(ii) and Proposition 2.2(ii) are repaired to include $k = 0$ ($\mathrm{Prob}_p(A) = 1$) when $p \nmid |A|$.
  - Proposition 2.7 is formalized in the disjoint case ($A \cap B = \perp$) and in its repaired general form including the factor $|A \cap B|$ under the hypothesis that $A^r$ and $B^r$ are subgroups (automatic when $A, B$ are abelian).
  - Theorem 3.1 and Corollary 3.2 are established both verbatim under $q \equiv 1 \pmod 4$ (which forces $r = 2, q = 5$) and in the general odd-characteristic form (for any finite field $K$ with $r = (|K| - 1)/2$ prime), making Theorem 3.1 non-vacuous at odd primes such as $(q, r) = (7, 3)$, $(11, 5)$, and $(27, 13)$; because the infinitude of primes $r$ with $2r + 1$ an odd prime power (Sophie Germain primes and base-$3$ repunit primes $(3^n - 1)/2$) is an open conjecture, `tendsto_rootProb_psl_two` states the $\varepsilon$-$N$ implication toward $1/2$ without asserting an infinite tail.
  - Corollary 3.4 is formalized both in its repaired fixed-group form ($|R|^{-1} < \varepsilon$) and in its existential accumulation-point form ($\forall \varepsilon > 0,\; \exists S$).
  - Theorem 3.5 is proved unconditionally (without assuming the auxiliary group-existence hypothesis) by constructing the affine Frobenius family $\mathrm{AGL}_1(\mathbb{F}_{p^n})$ realizing $\mathrm{Prob}_p(\mathrm{AGL}_1(\mathbb{F}_{p^n})) = 1 - p^{-n}$.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`PaperLib/GroupTheory/Order/CentralRootCount.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Order/CentralRootCount.lean) | Power images `Monoid.powImage`, shifted power fibers `Monoid.powFiber`, prime-exponent order dichotomy, and generalized Frobenius divisibility $\gcd(r, |C_G(a)|) \mid |\{x \in G \mid x^r = a\}|$. |
| [`Papers/arxiv_1008_2055.lean`](Papers/arxiv_1008_2055/) | Root umbrella module re-exporting all submodules of the paper. |
| [`Defs.lean`](Papers/arxiv_1008_2055/Defs.lean) | `Papers.arxiv_1008_2055.rootProb`, `Papers.arxiv_1008_2055.rootProbSet` ($T$), `Papers.arxiv_1008_2055.abelianRootProbSet` ($X$), `Papers.arxiv_1008_2055.powSubgroup` ($A^r$), `Papers.arxiv_1008_2055.powKer` ($A[r]$), `Papers.arxiv_1008_2055.IsRDivisible`, `Papers.arxiv_1008_2055.IsDivisible`, and $p$-socle vector spaces. |
| [`Basic.lean`](Papers/arxiv_1008_2055/Basic.lean) | Section 2 results: abelian root probabilities, $\mathrm{Prob}_r(G) = 1$ characterizations, direct and central product identities, quotient monotonicity, subgroup lower bounds, and the solvable Sylow bound. |
| [`PSLTwo.lean`](Papers/arxiv_1008_2055/PSLTwo.lean) | Section 3 `PSL(2, K)` split-torus T.I. calculation, `q ≡ 1 (mod 4)` rigidity (`q = 5, r = 2`), odd-characteristic formula, $\varepsilon$-$N$ implication toward `1/2`, and concrete witnesses (`q = 5, 7, 27`). |
| [`Density.lean`](Papers/arxiv_1008_2055/Density.lean) | Section 3 accumulation points at $0$ and $1$, affine Frobenius group `Papers.arxiv_1008_2055.affineGroup p n`, repaired Corollary 3.4, and unconditional density `closure (Papers.arxiv_1008_2055.rootProbSet p) = Set.Icc 0 1`. |
| [`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean) | Compiling counterexamples on canonical finite groups and fields for the statement and proof discrepancies documented in `## Formalization Notes`. |

## Source Correspondence

| Source (`main.tex`) | Lean declarations | Notes |
| :--- | :--- | :--- |
| §1 (`\mathrm{Prob}_r(G)`, line 104) | `Monoid.powImage`, `Papers.arxiv_1008_2055.rootProb` | Core definition (`CentralRootCount`, `Defs`). |
| §2 Abelian groups & divisibility (line 120) | `Papers.arxiv_1008_2055.powSubgroup`, `Papers.arxiv_1008_2055.powKer`, `Papers.arxiv_1008_2055.powSubgroupEquivQuotientPowKer`, `Papers.arxiv_1008_2055.IsRDivisible`, `Papers.arxiv_1008_2055.IsDivisible`, `Papers.arxiv_1008_2055.isDivisible_iff_forall_prime`, `Papers.arxiv_1008_2055.zmodModuleAdditivePowKer`, `Papers.arxiv_1008_2055.exists_mulEquiv_powKer_zmod_pow` | Exact characterization of $p$-socles over $\mathbb{F}_p$ and divisibility (`Defs`). |
| Remark 2.1(i) & Proposition 2.2(i) | `Papers.arxiv_1008_2055.rootProb_eq_inv_natCard_powKer`, `Papers.arxiv_1008_2055.rootProb_eq_inv_natCard_iff_exists_mulEquiv_zmod_pow` | Faithful (`Basic`). |
| Remark 2.1(ii) & Proposition 2.2(ii) | `Papers.arxiv_1008_2055.rootProb_eq_inv_prime_pow_of_prime`, `Papers.arxiv_1008_2055.abelianRootProbSet_eq_range_inv_pow`, `Papers.arxiv_1008_2055.abelianRootProbSet_inter_Iio_one_eq`, `Papers.arxiv_1008_2055.exists_commGroup_rootProb_notMem_posPow` | Repaired with $k = 0$ ($X = \{p^{-k} \mid k \ge 0\}$); see `## Formalization Notes` §1. |
| Remark 2.3(i) & Proposition 2.4 | `Papers.arxiv_1008_2055.rootProb_eq_one_iff_natCard_powImage_eq`, `Papers.arxiv_1008_2055.rootProb_eq_one_iff_powImage_eq_univ`, `Papers.arxiv_1008_2055.rootProb_eq_one_iff_exists_mul_gcd_eq_one`, `Papers.arxiv_1008_2055.rootProb_eq_one_iff_coprime` | Faithful (`Basic`). |
| Remark 2.3(ii) | `Group.gcd_natCard_centralizer_dvd_natCard_powFiber`, `Group.gcd_natCard_dvd_natCard_powSolSet`, `Group.orderOf_eq_or_eq_prime_mul_of_pow_eq` | Proved in full generality (`CentralRootCount`). |
| Remark 2.5 | `Papers.arxiv_1008_2055.inv_natCard_le_rootProb`, `Papers.arxiv_1008_2055.rootProb_pos`, `Papers.arxiv_1008_2055.rootProb_le_one` | Faithful (`Defs`). |
| Proposition 2.6 | `Papers.arxiv_1008_2055.rootProb_prod`, `Papers.arxiv_1008_2055.rootProb_pi` | Binary and indexed products (`Basic`). |
| Proposition 2.7 | `Papers.arxiv_1008_2055.prodMulEquivOfSupEqTopOfDisjoint`, `Papers.arxiv_1008_2055.rootProb_eq_mul_of_sup_eq_top_of_disjoint`, `Papers.arxiv_1008_2055.rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup`, `Papers.arxiv_1008_2055.rootProb_eq_of_sup_eq_top_of_isMulCommutative` | Repaired numerator $|A \cap B|$ and subgroup hypothesis for $A^r, B^r$; see `## Formalization Notes` §2. |
| Proposition 2.8 | `Papers.arxiv_1008_2055.rootProb_le_of_surjective`, `Papers.arxiv_1008_2055.rootProb_le_rootProb_quotient` | Faithful (`Basic`). |
| Proposition 2.9 | `Papers.arxiv_1008_2055.inv_natCard_mul_rootProb_le_rootProb`, `Papers.arxiv_1008_2055.inv_index_mul_rootProb_le_rootProb` | Faithful (`Basic`). |
| Corollary 2.10 | `Papers.arxiv_1008_2055.inv_natCard_sylow_le_rootProb` | Faithful via Hall $p'$-subgroups (`Basic`). |
| Theorem 3.1 | `Papers.arxiv_1008_2055.rootProb_psl_two_of_odd_card_of_prime`, `Papers.arxiv_1008_2055.card_eq_five_and_eq_two_of_mod_four_eq_one`, `Papers.arxiv_1008_2055.rootProb_psl_two_two_of_card_five`, `Papers.arxiv_1008_2055.rootProb_psl_two_of_mod_four_eq_one_of_prime`, `Papers.arxiv_1008_2055.rootProb_psl_two_galoisField_of_odd_of_prime` | Generalized to all odd-characteristic finite fields with $r = (|K| - 1)/2$ prime (`PSLTwo`). |
| Corollary 3.2 (line 294) | `Papers.arxiv_1008_2055.tendsto_rootProb_psl_two`, `Papers.arxiv_1008_2055.pslTwoModFourPrimeSet_eq_singleton_two` | $\varepsilon$-$N$ implication after dropping $q \equiv 1 \pmod 4$ (infinitude of such primes $r$ is open); see `## Formalization Notes` §3. |
| Corollary 3.3 | `Papers.arxiv_1008_2055.exists_commGroup_rootProb_lt`, `Papers.arxiv_1008_2055.zero_mem_closure_abelianRootProbSet` | Faithful (`Density`). |
| Corollary 3.4 | `Papers.arxiv_1008_2055.one_sub_lt_rootProb_of_sylow`, `Papers.arxiv_1008_2055.exists_group_one_sub_lt_rootProb`, `Papers.arxiv_1008_2055.one_mem_closure_rootProbSet`, `Papers.arxiv_1008_2055.not_one_sub_lt_rootProb_of_sylow_witness`, `Papers.arxiv_1008_2055.not_one_sub_lt_rootProb_psl_two_zmod_five` | Fixed-group hypothesis $|R|^{-1} < \varepsilon$ and existential accumulation point; see `## Formalization Notes` §4. |
| Theorem 3.5 | `Papers.arxiv_1008_2055.exists_rootProb_dist_lt_of_mem_Icc`, `Papers.arxiv_1008_2055.Icc_subset_closure_rootProbSet`, `Papers.arxiv_1008_2055.closure_rootProbSet_eq_Icc`, `Papers.arxiv_1008_2055.inv_prime_mem_Ico_notMem_iUnion_Icc`, `Papers.arxiv_1008_2055.tendsto_fixed_factor_prod_zero` | Discharged unconditionally via $\mathrm{AGL}_1(\mathbb{F}_{p^n})$; proof notes in `## Formalization Notes` §5. |

## Formalization Notes

All line numbers and labels below refer strictly to the compiled LaTeX source of *Elements with $r$--th roots in finite groups* by E. Khamseh, M. R. R. Moghaddam, F. G. Russo, and F. Saeedi (`main.tex`, lines 1–448, `arXiv:1008.2055v4`, dated 2010-08-12). Every discrepancy below is witnessed by a compiling Lean counterexample under standard Lean axioms on canonical finite groups or fields satisfying all standing assumptions of the paper in [`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean) and accompanied by its repaired Lean theorem.

### 1. Remark 2.1(ii) and Proposition 2.2(ii) (`main.tex:126–135`, `main.tex:145`): Omission of $k = 0$

- **Source statement**: For a nontrivial finite abelian group $G$ and a prime $r$, Remark 2.1(ii) (`main.tex:126-135`, `arXiv:1008.2055v4`) states that $\mathrm{Prob}_r(G) = \frac{1}{r^k}$ for some $k \ge 1$ and that the realized set $X = \{\mathrm{Prob}_r(G) \mid G \text{ nontrivial abelian}\}$ coincides with $Y = \{r^{-k} \mid k \ge 1\}$; Proposition 2.2(ii) (`main.tex:145`) restates $X = Y$.
- **Statement discrepancy**: Whenever $G$ is a nontrivial finite abelian group whose order is coprime to $r$ (equivalently, $G$ is $r$-divisible, so $G[r] = \{1\}$), every element of $G$ has an $r$-th root and $\mathrm{Prob}_r(G) = 1 = r^{-0} \notin Y$. Thus $X$ strictly contains $Y$ and equals $\{r^{-k} \mid k \in \mathbb{N}\}$, while $X \cap [0, 1) = Y$.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean)):
  - `Papers.arxiv_1008_2055.rootProb_two_multiplicative_zmod_three`: for $r = 2$ and $G = C_3$ (`Multiplicative (ZMod 3)`), $G$ is finite, abelian, and nontrivial, yet $\mathrm{Prob}_2(C_3) = 1 \notin \{2^{-k} \mid k \ge 1\}$.
  - `Papers.arxiv_1008_2055.exists_commGroup_rootProb_notMem_posPow` and `Papers.arxiv_1008_2055.abelianRootProbSet_ne_posPow`: for every prime $r$, choosing a prime $q \ge r + 1$ gives $G = C_q$ with $\mathrm{Prob}_r(C_q) = 1$, proving `Papers.arxiv_1008_2055.abelianRootProbSet r ≠ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((r : ℝ) ^ k)⁻¹}`.
- **Repaired theorems** ([`Basic.lean`](Papers/arxiv_1008_2055/Basic.lean)):
  - `Papers.arxiv_1008_2055.rootProb_eq_inv_prime_pow_of_prime`: $\mathrm{Prob}_p(A) = p^{-k}$ for some $k \in \mathbb{N}$ with $1 \le k \iff \mathrm{Nontrivial}\;(A[p])$ and $k = 0 \iff A \text{ is } p\text{-divisible}$.
  - `Papers.arxiv_1008_2055.abelianRootProbSet_eq_range_inv_pow`: $X = \{p^{-k} \mid k \in \mathbb{N}\}$.
  - `Papers.arxiv_1008_2055.abelianRootProbSet_inter_Iio_one_eq`: $X \cap [0, 1) = \{p^{-k} \mid 1 \le k\}$.

### 2. Proposition 2.7 (`main.tex:194–203`): Missing $|A \cap B|$ Factor and Subgroup Assumption on $A^r, B^r$

- **Source statement**: If $G = A B$ for subgroups $A, B \le G$ with $[A, B] = 1$, Proposition 2.7 (`main.tex:194-203`, `arXiv:1008.2055v4`) states $\mathrm{Prob}_r(G) = \frac{1}{|A^r \cap B^r|}\,\mathrm{Prob}_r(A)\,\mathrm{Prob}_r(B)$.
- **Statement discrepancy**: Two adjustments are needed in the non-disjoint case:
  1. Because $|A B| = \frac{|A| |B|}{|A \cap B|}$, dividing $\frac{|A^r B^r|}{|A B|}$ introduces $|A \cap B|$ in the numerator; omitting $|A \cap B|$ fails even for abelian proper subgroups.
  2. When $A$ or $B$ is non-abelian, $A^r$ and $B^r$ need not be subgroups of $G$, so $|A^r B^r| = \frac{|A^r| |B^r|}{|A^r \cap B^r|}$ does not hold in general; consequently both the literal formula and the $|A \cap B|$-adjusted formula can fail.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean)):
  - `Papers.arxiv_1008_2055.not_rootProb_eq_inv_card_powInter_abelian_witness` (abelian proper subgroups): in $G = C_4 \times C_2$ (`Multiplicative (ZMod 4 × ZMod 2)`) at $r = 2$, taking $A = \langle (1, 0) \rangle \simeq C_4$ and $B = \langle (1, 1) \rangle \simeq C_4$ gives proper nontrivial commuting subgroups with $A \sqcup B = \top$, $\mathrm{Prob}_2(G) = 1/4$, and $|A^2 \cap B^2|^{-1} \mathrm{Prob}_2(A)\,\mathrm{Prob}_2(B) = 1/8 \ne 1/4$.
  - `Papers.arxiv_1008_2055.not_rootProb_eq_powInter_nonabelian_witness` (non-abelian central product): in the order-$24$ group $G = (\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}) \rtimes (\mathbb{Z}/2\mathbb{Z})$ with $A \simeq \mathrm{Dic}_3$ (order $12$, non-abelian) and central $B \simeq C_4$ (order $4$) at $r = 2$, we have $A \sqcup B = \top$, $[A, B] = 1$, $|A \cap B| = |A^2 \cap B^2| = 2$, $\mathrm{Prob}_2(A) = 1/3$, $\mathrm{Prob}_2(B) = 1/2$, and $\mathrm{Prob}_2(G) = 1/4$. Both the literal formula ($1/12 \ne 1/4$) and the $|A \cap B|$-adjusted formula ($1/6 \ne 1/4$) fail, and $A^2$ is explicitly proved not to be the carrier of any subgroup of $G$.
- **Repaired theorems** ([`Basic.lean`](Papers/arxiv_1008_2055/Basic.lean)):
  - `Papers.arxiv_1008_2055.rootProb_eq_mul_of_sup_eq_top_of_disjoint`: exact multiplicativity when $A \cap B = \perp$.
  - `Papers.arxiv_1008_2055.rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup`: $\mathrm{Prob}_r(G) = \frac{|A \cap B|}{|K_A \cap K_B|}\,\mathrm{Prob}_r(A)\,\mathrm{Prob}_r(B)$ whenever $A^r = K_A$ and $B^r = K_B$ are subgroups of $G$.
  - `Papers.arxiv_1008_2055.rootProb_eq_of_sup_eq_top_of_isMulCommutative`: specialization when $A$ and $B$ are abelian.

### 3. Theorem 3.1 Proof and Corollary 3.2 (`main.tex:248`, `main.tex:294–296`): Collapse of $q \equiv 1 \pmod 4$ and Order Factor of $2$

- **Source statement (Corollary 3.2)**: If $q$ is an odd prime power with $q \equiv 1 \pmod 4$ and $r = \frac{q-1}{2} \ge 2$ is prime, Corollary 3.2 (`main.tex:294-296`, `arXiv:1008.2055v4`) concludes $\lim_{r \to \infty} \mathrm{Prob}_r(\mathrm{PSL}(2, q)) = \frac{1}{2}$.
- **Statement discrepancy**: Whenever $q \equiv 1 \pmod 4$, $(q - 1)/2$ is even; requiring $(q - 1)/2$ to be prime forces $r = 2$ and $q = 5$. Consequently, the set of admissible primes under $q \equiv 1 \pmod 4$ is the singleton $\{2\}$, so the limit $r \to \infty$ restricted to that class has an empty tail (`⊥` filter). Removing $q \equiv 1 \pmod 4$ (so odd primes $r = (q - 1)/2$ correspond to $q \equiv 3 \pmod 4$, e.g. $(q, r) = (7, 3), (11, 5), (23, 11), (27, 13), \dots$) makes Theorem 3.1 non-vacuous at odd primes. However, whether infinitely many primes $r$ satisfy $2r + 1$ being an odd prime power (Sophie Germain primes $2r + 1$ prime, together with base-$3$ repunit primes $(3^n - 1)/2$) is an open conjecture, so `tendsto_rootProb_psl_two` states the $\varepsilon$-$N$ implication toward $1/2$ without asserting an infinite tail.
- **Proof note (Theorem 3.1, `main.tex:248`)**: The display in the proof writes $|\mathrm{PSL}(2, q)| = \frac{q(q-1)(q+1)}{\gcd(2, q-1)} = q(q-1)(q+1)$ for odd $q$, omitting the denominator $\gcd(2, q - 1) = 2$ (at $q = 5$, $|\mathrm{PSL}(2, 5)| = 60 \ne 120$); since the same factor cancels in the final ratio, the theorem formula $\frac{r+1}{2r}$ is unaffected.
- **Lean witnesses** ([`PSLTwo.lean`](Papers/arxiv_1008_2055/PSLTwo.lean), [`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean)):
  - `Papers.arxiv_1008_2055.card_eq_five_and_eq_two_of_mod_four_eq_one`: proves `Nat.card K % 4 = 1` and `(Nat.card K - 1) / 2` prime force `r = 2` and `Nat.card K = 5`.
  - `Papers.arxiv_1008_2055.pslTwoModFourPrimeSet_eq_singleton_two`, `Papers.arxiv_1008_2055.not_infinite_pslTwoModFourPrimeSet`, and `Papers.arxiv_1008_2055.atTop_inf_principal_pslTwoModFourPrimeSet_eq_bot`: prove the admissible prime set under $q \equiv 1 \pmod 4$ equals `{2}`, is finite, and induces the `⊥` tail filter.
- **Repaired / generalized theorems** ([`PSLTwo.lean`](Papers/arxiv_1008_2055/PSLTwo.lean)):
  - `Papers.arxiv_1008_2055.rootProb_psl_two_of_odd_card_of_prime`: proves $\mathrm{Prob}_r(\mathrm{PSL}(2, K)) = \frac{r+1}{2r}$ for every odd-characteristic finite field $K$ with $r = (|K| - 1)/2$ prime, instantiated concretely at $(q, r) = (5, 2)$, $(7, 3)$, and $(27, 13)$.
  - `Papers.arxiv_1008_2055.tendsto_rootProb_psl_two`: $\varepsilon$-$N$ implication bounding $\mathrm{Prob}_r(\mathrm{PSL}(2, K))$ within $\varepsilon$ of $1/2$ over odd-characteristic finite fields with $|K| = 2r + 1$ and $r$ prime (without asserting an infinite tail).

### 4. Corollary 3.4 (`main.tex:318–323`): Quantifier Order Between $S$ and $\varepsilon$

- **Source statement**: Fix a prime $r \ge 2$ and a group $S$ with $\mathrm{Prob}_r(S) = 1 - \frac{1}{|R|}$ for an elementary abelian Sylow $r$-subgroup $R$ of $S$; Corollary 3.4 (`main.tex:318-323`, `arXiv:1008.2055v4`) concludes that for every $\varepsilon > 0$, $1 - \varepsilon < \mathrm{Prob}_r(S) < 1$.
- **Statement discrepancy**: Because $S$ is finite and quantified before $\varepsilon$, taking $0 < \varepsilon \le |R|^{-1}$ makes $1 - \varepsilon \ge 1 - |R|^{-1} = \mathrm{Prob}_r(S)$. The conclusion holds for fixed $S$ only under $|R|^{-1} < \varepsilon$, whereas the accumulation-point claim near $1$ requires quantifying $\exists S$ after $\varepsilon > 0$.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean)):
  - `Papers.arxiv_1008_2055.not_one_sub_lt_rootProb_of_sylow_witness`: for every prime $p$, $S = \mathrm{AGL}_1(\mathbb{F}_p)$ has an elementary abelian Sylow $p$-subgroup $R$ of order $p$ with $\mathrm{Prob}_p(S) = 1 - |R|^{-1}$, yet $\varepsilon = (2p)^{-1} > 0$ violates $1 - \varepsilon < \mathrm{Prob}_p(S)$.
  - `Papers.arxiv_1008_2055.not_one_sub_lt_rootProb_psl_two_zmod_five`: for the non-solvable finite simple group $S = \mathrm{PSL}(2, \mathbb{F}_5) \simeq A_5$ at $r = 2$ with its $4$-element elementary abelian Sylow $2$-subgroup $R$ and $\mathrm{Prob}_2(S) = 3/4 = 1 - |R|^{-1}$, taking $\varepsilon = 1/10$ violates $1 - \varepsilon < 3/4$.
- **Repaired theorems** ([`Density.lean`](Papers/arxiv_1008_2055/Density.lean)):
  - `Papers.arxiv_1008_2055.one_sub_lt_rootProb_of_sylow`: fixed-group inequality under `(Nat.card R : ℝ)⁻¹ < ε`.
  - `Papers.arxiv_1008_2055.exists_group_one_sub_lt_rootProb` and `Papers.arxiv_1008_2055.one_mem_closure_rootProbSet`: existential accumulation-point form ($\forall \varepsilon > 0,\; \exists S$) proved unconditionally via $\mathrm{AGL}_1(\mathbb{F}_{p^n})$, showing $1 \in \overline{T}$.

### 5. Proof of Theorem 3.5 (`main.tex:339`, `main.tex:367–372`): Interval Decomposition and Fixed-Group Product Limit

- **Source proof claims** (`main.tex:339`, `main.tex:367-372`, `arXiv:1008.2055v4`):
  1. Line 339 asserts $[1/r, 1) = \bigcup_{n \ge 1} [(r^n - 1)/r^n, (r^{n+1} - 1)/r^{n+1})$.
  2. Lines 367–372 define $G^{(i)} = G_0 \times G_1 \times \dots \times G_{i-1}$ with $G_0 = C_r^m$ and each $G_k \simeq H$ (all isomorphic to the single fixed group $H$ from the theorem statement) while equating $\mathrm{Prob}_r(G^{(i)})$ to $\frac{1}{r^m} r_1 r_2 \cdots r_{i-1} \to x \in (0, 1)$.
- **Proof discrepancies**:
  1. While line 339 holds for $r = 2$, for every prime $r \ge 3$ the union $\bigcup_{n \ge 1} [(r^n - 1)/r^n, (r^{n+1} - 1)/r^{n+1})$ is $[1 - r^{-1}, 1)$, which misses $[1/r, 1 - r^{-1})$ (in particular, $y = 1/r$).
  2. For a fixed finite group $H$ with nontrivial Sylow $r$-subgroup $R$ and $\mathrm{Prob}_r(H) = 1 - |R|^{-1} < 1$, the products $G_0 \times H^{i-1}$ have probabilities $r^{-m}\,\mathrm{Prob}_r(H)^{i-1} \to 0$ as $i \to \infty$, rather than converging to $x > 0$.
- **Lean counterexamples** ([`Errata.lean`](Papers/arxiv_1008_2055/Errata.lean)):
  - `Papers.arxiv_1008_2055.inv_prime_mem_Ico_notMem_iUnion_Icc` and `Papers.arxiv_1008_2055.one_third_notMem_iUnion_Icc`: for every prime $r \ge 3$ (and concretely $r = 3$, $y = 1/3$), $r^{-1} \in [r^{-1}, 1)$ does not belong to $\bigcup_{n \ge 1} [(r^n - 1)/r^n, (r^{n+1} - 1)/r^{n+1}]$.
  - `Papers.arxiv_1008_2055.tendsto_fixed_factor_prod_zero` and `Papers.arxiv_1008_2055.not_tendsto_fixed_factor_prod_pos`: for any prime $r$, $m \in \mathbb{N}$, and finite group $H$ with nontrivial Sylow $r$-subgroup $R$ satisfying $\mathrm{Prob}_r(H) = 1 - |R|^{-1}$, $r^{-m}(\mathrm{Prob}_r(H))^i \to 0$ and cannot converge to any $x > 0$.
- **Unconditional theorem** ([`Density.lean`](Papers/arxiv_1008_2055/Density.lean)):
  - `Papers.arxiv_1008_2055.closure_rootProbSet_eq_Icc`: Theorem 3.5 itself holds unconditionally (without any auxiliary existence hypothesis on $H$); choosing $n$ sufficiently large that $p^{-n} < \varepsilon$ and taking finite products $(\mathrm{AGL}_1(\mathbb{F}_{p^n}))^k$ of the affine Frobenius group $\mathrm{AGL}_1(\mathbb{F}_{p^n})$ directly approximates every $x \in [0, 1]$ within $\varepsilon$.
