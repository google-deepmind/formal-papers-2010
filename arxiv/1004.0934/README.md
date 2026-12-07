# A Generalization of the Probability That the Commutator of Two Group Elements Is Equal to a Given Element (`arXiv:1004.0934v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ahmad M. A. Alghamdi and Francesco G. Russo, *"A generalization of the probability that the commutator of two group elements is equal to a given element"*, `arXiv:1004.0934v5`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem`s, and zero open-conjecture hypotheses. All paper declarations are encapsulated in `namespace Papers.arxiv_1004_0934`.

## Source & Attribution

- **Title**: *A generalization of the probability that the commutator of two group elements is equal to a given element*
- **Authors**: Ahmad M. A. Alghamdi (Umm Al-Qura University, Makkah, Saudi Arabia) and Francesco G. Russo (IISSS "Axel Munthe", Anacapri, Naples, Italy)
- **Copyright**: Copyright © 2010 Ahmad M. A. Alghamdi and Francesco G. Russo (retained under the source license)
- **Source**: [https://arxiv.org/abs/1004.0934](https://arxiv.org/abs/1004.0934) (`arXiv:1004.0934v5`, submitted 6 April 2010, revised 16 February 2013; published in *Bulletin of the Iranian Mathematical Society* **38** (2012), 973–986; staged at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — canonical deed: [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/); full legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided by its creators "as is" and without warranties of any kind, as set forth in Sections 5 and 6 of the [CC BY 3.0 Legal Code](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1004_0934.lean` and `Papers/arxiv_1004_0934/*.lean`) together with `README.md` constitute an AI-generated formal mathematical adaptation of `arXiv:1004.0934v5`, translating its definitions, theorems, and proofs into Lean 4 and supplying repaired formulations with explicit finite-group counterexamples where compiled statements require side conditions or scaling factors. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

- **Foundations**: Built over `Mathlib`, `TauCeti` (complex character tables, Schur central characters, Frobenius reciprocity, Clifford restriction, and finite affine groups), `PaperLib.GroupTheory.Commutator.RelativeProbability` (`commProb`, `Group.relCommProb`, `Group.multRelCommProb`, `Group.leftIteratedComm`, `Subgroup.leftIteratedComm`), and `PaperLib.RepresentationTheory.CharacterTable.RationalCharacter`.
- **Statement coverage & formalization notes**: Every compiled equation, remark, proposition, theorem, and corollary in `main.tex` (`arXiv:1004.0934v5`) is covered. Several higher-weight or unscaled statements in `arXiv:1004.0934v5` require side conditions (such as $m = 1$, $(n, m) = (1, 1)$, $g = 1$, $g \in [{}_n H, {}_m K]$, or $[H, K] \ne 1$) or subgroup-order scaling factors; in each such case, the formalization proves the sharp valid theorem(s) alongside compiling finite-group counterexamples on $D_3$, $D_3 \times C_2$, $C_3$, $S_4$, $S_8$, and $F_{21} = C_7 \rtimes C_3$. In addition, Remark 2.12 (which noted computational evidence that $\zeta^{(n,m)}(g)$ is a character of $G$) is proved unconditionally via Clifford's theorem for all $n \ge 0$, $m \ge 1$ when $H \trianglelefteq G$. Full details appear in `## Formalization Notes` below.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Ahmad M. A. Alghamdi and
Francesco G. Russo, *"A generalization of the probability that the commutator of two group elements
is equal to a given element"*, `arXiv:1004.0934v5` (*Bull. Iranian Math. Soc.* **38** (2012),
973–986; compiled source: `main.tex`, lines 1–643). Throughout the paper, the standing assumptions
are that $G$ is a finite group (`main.tex` line 88), $H, K \le G$ are subgroups, $g \in G$, and
$n, m \ge 1$ (`main.tex` line 90). Every counterexample below is verified in Lean 4 on concrete
finite groups and subgroups satisfying all standing and local hypotheses of `arXiv:1004.0934v5`,
alongside the corresponding sharp amended theorems (all in `namespace Papers.arxiv_1004_0934`).

*(Minor prose notation slip without effect on formal statements: Proposition 2.3 (`main.tex`
line 157) writes "$A, C \le E$ and $B, D \le F$" before writing $A \times C \le E \times F$,
$B \times D \le E \times F$, $\mathrm{p}_e^{(n,m)}(A, B)$, and $\mathrm{p}_f^{(n,m)}(C, D)$ on
line 158; the intended ambient inclusions are $A, B \le E$ and $C, D \le F$, formalized in
`Papers.arxiv_1004_0934.commutatorSolutionCount_prod` and
`Papers.arxiv_1004_0934.relCommProbAt_prod` in
`Papers/arxiv_1004_0934/TechnicalProperties.lean`.)*

---

### 1. Remark 2.1 (`main.tex` lines 141–144): Unit-Probability Characterization at Higher Right Weight

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Remark 2.1, `main.tex`,
   lines 142–144:
   > "On another hand, $\mathrm{p}_1^{(n,m)}(H, K) = 1$ if and only if $[{}_n H, {}_m K] = 1$."
2. **Mathematical explanation**: While $[{}_n H, {}_m K] = 1$ always implies
   $\mathrm{p}_1^{(n,m)}(H, K) = 1$, and the equivalence holds whenever $m = 1$ ($n \ge 1$),
   $(n, m) = (1, 2)$, or $H = K$ ($n + m \ge 1$), the forward implication does not extend to
   $(n, m) = (1, 3)$. The probability $\mathrm{p}_1^{(1,3)}(H, K) = 1$ asserts only that every
   *individual* element commutator $[[[h, k_1], k_2], k_3]$ ($h \in H$, $k_i \in K$) equals $1$,
   whereas the subgroup commutator $[[[H, K], K], K]$ is generated by commutators of *products* of
   generators in $[H, K]$. On $S_8$ with a Klein four-subgroup $H = \langle h_1, h_2 \rangle \cong C_2^2$
   and $K = \langle t \rangle \cong C_2$, every generator commutator $[h, t]$ ($h \in H$) commutes
   with its $t$-conjugate so $[[[h, k_1], k_2], k_3] = 1$ for all $h \in H$ and $k_i \in K$, yet
   $[[[h_1, t][h_2, t], t], t] \ne 1$ in $[[[H, K], K], K]$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_three_eq_one_and_bipartiteIteratedComm_ne_bot`
     (on `Equiv.Perm (Fin 8)` with nontrivial subgroups $H, K$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/Defs.lean` and
   `Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.relCommProbAt_one_eq_one_iff_forall` (exact tuplewise characterization for all $n, m$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_eq_one_of_bipartiteIteratedComm_eq_bot` (reverse implication for all $n, m$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_right_eq_one_iff` (equivalence for $m = 1$, $n \ge 1$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_two_eq_one_iff` (equivalence for $(n, m) = (1, 2)$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_diag_eq_one_iff` (equivalence for $H = K$, $n + m \ge 1$).

---

### 2. Proposition 2.4 (`main.tex` lines 168–185): Subgroup-Exchange Symmetry Beyond Weight $(1, 1)$

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Proposition 2.4, `main.tex`,
   lines 168–173:
   > "$\mathrm{p}_g^{(n,m)}(H, K) = \mathrm{p}_{g^{-1}}^{(n,m)}(K, H)$. Moreover, if $H$, or $K$,
   > is normal in $G$, then
   > $\mathrm{p}_g^{(n,m)}(H, K) = \mathrm{p}_g^{(n,m)}(K, H) = \mathrm{p}_{g^{-1}}^{(n,m)}(H, K)$."
2. **Mathematical explanation**: Left-normed commutator words $[x_1, \ldots, x_n, y_1, \ldots, y_m]$
   treat the first $n$ slots and last $m$ slots asymmetrically once $n + m \ge 3$ (the map $\varphi$
   on lines 179–182 sends a tuple in $H^n \times K^m$ into $K^m \times H^n$, which evaluates a word
   of weight $(m, n)$ rather than $(n, m)$ and does not preserve higher left-normed commutators).
   - At $(n, m) = (1, 2)$ on $D_3 \cong S_3$ with **both** subgroups normal ($H = D_3$,
     $K = \langle r_1 \rangle \cong C_3$), every commutator $[x, y_1] \in K$ commutes with
     $y_2 \in K$, giving $\mathrm{p}_1^{(1,2)}(H, K) = 1$, whereas
     $\mathrm{p}_1^{(1,2)}(K, H) = \mathrm{p}_{1^{-1}}^{(1,2)}(K, H) = 5 / 6$.
   - Even on the diagonal $n = m = 2$ on $D_3$ with $H = D_3 \trianglelefteq D_3$ and
     $K = \langle sr_0 \rangle \cong C_2$, $\mathrm{p}_1^{(2,2)}(H, K) = 7 / 8$ whereas
     $\mathrm{p}_1^{(2,2)}(K, H) = 1$ (since $[K, K] = 1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_two_ne_of_normal` ($(1, 2)$ with both $H, K$ normal),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_two_two_ne_of_normal_left` ($(2, 2)$ with $H$ normal).
4. **Amended theorems** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.commutatorSolutionCount_one_one_inv`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_inv`,
   - `Papers.arxiv_1004_0934.commutatorSolutionCount_one_one_comm_of_normal_left`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_comm_of_normal_left`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_inv_of_normal_left`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_comm_of_normal_right`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_inv_of_normal_right`.

---

### 3. Proposition 2.5 (`main.tex` lines 194–217) and Equations (2.11)–(2.12) (`main.tex` lines 346–356): Multi-Step Centralizer-Power Fiber Formula

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Proposition 2.5 (Eq. (2.2)),
   `main.tex`, lines 194–200, and Eqs. (2.11)–(2.12), lines 346–356:
   > $\mathrm{p}_g^{(n,m)}(H, K) = \frac{1}{\lvert H \rvert^n \lvert K \rvert^m}
   > \sum_{x_1, \ldots, x_n \in H,\; g^{-1}[x_1,\ldots,x_n] \in \mathrm{Cl}_K([x_1,\ldots,x_n])}
   > \lvert C_K([x_1, \ldots, x_n]) \rvert^m$,
   > and $\mathrm{p}_g^{(n,m)}(H, G) = \zeta^{(n,m)}(g) / \lvert G \rvert^m$ (omitting
   > $1 / \lvert H \rvert^n$).
2. **Mathematical explanation**: When $m = 1$, for fixed $u = [x_1, \ldots, x_n]$ the fiber
   $\{y_1 \in K \mid [u, y_1] = g\}$ is empty unless $g^{-1} u \in \mathrm{Cl}_K(u)$, in which case it
   is a coset of $C_K(u)$ of cardinality $\lvert C_K(u) \rvert$; hence Proposition 2.5 and its
   specializations Corollaries 2.6–2.8 hold unconditionally at $m = 1$. For $m \ge 2$, however,
   $[u, y_1, \ldots, y_m] = [[u, y_1, \ldots, y_{m-1}], y_m]$ is an iterated commutator rather than a
   single commutator with the product tuple $(y_1, \ldots, y_m) \in K^m$: for instance on $D_3$ with
   $H = K = D_3$, $(n, m) = (1, 2)$, and $g = 1$, there are $162$ solutions
   ($\mathrm{p}_1^{(1,2)}(D_3, D_3) = 3 / 4$), whereas
   $\sum_{x \in D_3} \lvert C_{D_3}(x) \rvert^2 = 66$ ($66 / 6^3 = 11 / 36$); similarly at
   $(n, m) = (2, 2)$ (matching $n > 1, m > 1$ in Eq. (2.11)), $\zeta^{(2,2)}(1) = 1134$ vs. $810$,
   and Eq. (2.11) additionally omits the factor $1 / \lvert H \rvert^n$ (giving
   $1134 / 6^2 = 63 / 2 > 1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_two_top_top_three_ne_centralizer_sq_sum` ($(1, 2)$ on $D_3$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_two_two_top_top_three_ne_centralizer_sq_sum` ($(2, 2)$ on $D_3$,
     covering both the centralizer-square sum and the missing $1 / \lvert H \rvert^n$ factor in Eq. (2.11)),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_top_top_three_ne_div_card` (missing $1 / \lvert H \rvert^n$ at $(1, 1)$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - Single-step fiber peeling for general $(n + 1, m + 1)$:
     `Papers.arxiv_1004_0934.commutatorSolutionCount_succ_succ`,
     `Papers.arxiv_1004_0934.relCommProbAt_succ_succ`,
     `Papers.arxiv_1004_0934.commutatorFiberEquiv`,
     `Papers.arxiv_1004_0934.natCard_commutatorFiber_eq_finsum`,
   - Unconditional $m = 1$ formulas (Proposition 2.5 at $m = 1$ and Corollaries 2.6–2.8):
     `Papers.arxiv_1004_0934.commutatorSolutionCount_succ_one`,
     `Papers.arxiv_1004_0934.relCommProbAt_succ_one`,
     `Papers.arxiv_1004_0934.relCommProbAt_succ_one_top`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_top`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_succ_one_top`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_succ_one_top_eq_sum`,
     `Papers.arxiv_1004_0934.multRelCommProb_succ_top`.

---

### 4. Corollary 2.9 (`main.tex` lines 245–247): Trivial-Centralizer Formula Beyond $(1, 1)$

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Corollary 2.9, `main.tex`,
   lines 245–247:
   > "In Proposition 2.5, if $C_K([x_1, \ldots, x_n]) = 1$, then
   > $\mathrm{p}_1^{(n,m)}(H, K) = \frac{1}{\lvert H \rvert^n} + \frac{1}{\lvert K \rvert^m}
   > - \frac{1}{\lvert H \rvert^n \lvert K \rvert^m}$."
2. **Mathematical explanation**: For the identity value $[x_1, \ldots, x_n] = 1$ (e.g., $x_1 = \cdots = x_n = 1$),
   $C_K(1) = K$, so the hypothesis is naturally read on non-identity commutators
   $[x_1, \ldots, x_n] \ne 1$ (matching Das–Nath, *Int. Electron. J. Algebra* **7** (2010),
   Proposition 3.4, cited on line 248). At $(n, m) = (1, 1)$ only $x_1 = 1$ yields $[x_1] = 1$, so
   the printed formula holds unconditionally. Two discrepancies arise for higher weights:
   - For $n \ge 2$ and $m = 1$, the number $N_1 = \zeta^{(n,0)}_1(H, K)$ of tuples
     $(x_1, \ldots, x_n) \in H^n$ with $[x_1, \ldots, x_n] = 1$ exceeds $1$ whenever $H$ is nontrivial:
     on $D_3$ with $H = D_3$ ($[H, H] \ne 1$) and $K = \langle sr_0 \rangle$, $N_1 = 18$ gives
     $\mathrm{p}_1^{(2,1)}(H, K) = 3 / 4 \ne 37 / 72$.
   - For $m \ge 2$ (even at $n = 1$), because Proposition 2.5 does not hold for $m \ge 2$, on $D_3$
     with $H = \langle sr_0 \rangle$ and $K = \langle r_1 \rangle$ every $1 \ne x \in H$ satisfies
     $C_K(x) = 1$, yet $\mathrm{p}_1^{(1,2)}(H, K) = 1 \ne 5 / 9$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_two_one_ne_of_centralizer_eq_bot` ($(2, 1)$ on $D_3$ with $[H, H] \ne 1$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_two_ne_of_centralizer_eq_bot` ($(1, 2)$ on $D_3$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/TechnicalProperties.lean`):
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_of_centralizer_eq_bot` (exact printed formula at $(1, 1)$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_succ_one_of_centralizer_eq_bot` (exact $(n + 1, 1)$ formula in terms of
     $N_1 = \zeta_1^{(n+1, 0)}(H, K)$).

---

### 5. Corollary 2.11 (`main.tex` lines 291–294) and Remark 2.12 (`main.tex` line 361): Equality Condition for Arbitrary $g \in G$ and Character Realizability

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Corollary 2.11, `main.tex`,
   lines 291–294 (and Remark 2.12, line 361):
   > "With the notations of (1.1), $\mathrm{p}_g^{(1,1)}(H, G) \le \lvert G : H \rvert \, \mathrm{p}_1(G)$
   > and the equality holds if and only if all the characters vanish on $G - H$."
2. **Mathematical explanation**:
   - The upper bound $\mathrm{p}_g^{(1,1)}(H, G) \le \lvert G : H \rvert \, \mathrm{p}_1(G)$ holds
     unconditionally for all $H \le G$ and $g \in G$ (even without assuming $H \trianglelefteq G$).
   - Because the trivial character $1_G \in \mathrm{Irr}(G)$ takes the value $1$ everywhere, all
     (irreducible) characters of $G$ vanish on $G \setminus H$ if and only if $H = G$. At $g = 1$,
     equality $\mathrm{p}_1^{(1,1)}(H, G) = \lvert G : H \rvert \, \mathrm{p}_1(G)$ indeed holds iff
     $H = G$ (iff all irreducible characters vanish outside $H$). For $g \ne 1$, however, taking
     $H = G$ makes $G \setminus H = \emptyset$ (so the vanishing condition holds vacuously) while
     $\mathrm{p}_g(G) < \mathrm{p}_1(G)$: on $D_3$ with $H = D_3$ and $g = r_1 \in [D_3, D_3]$,
     $\mathrm{p}_{r_1}^{(1,1)}(D_3, D_3) = 1 / 4 < 1 / 2 = \lvert D_3 : D_3 \rvert \, \mathrm{p}_1(D_3)$.
     For general $g \in G$, equality holds iff $H = G$ **and** $g = 1$.
   - *Formalization note on Remark 2.12 (`main.tex` line 361)*: Remark 2.12 notes computational
     evidence that $\zeta^{(n,m)}(g)$ is a character of $G$ in the context $H \trianglelefteq G$,
     $K = G$. Using Clifford's theorem and character-degree divisibility, we prove unconditionally in
     `Papers.arxiv_1004_0934.exists_fdRep_character_eq_commutatorSolutionCount` that
     $g \mapsto \zeta^{(n,m)}(g)$ is a genuine complex character of $G$ for all $n \ge 0$, $m \ge 1$
     whenever $H \trianglelefteq G$, whereas without $H \trianglelefteq G$ it need not even be a
     class function (`Papers.arxiv_1004_0934.commutatorSolutionCount_swap_not_mem_classFunction`
     on $S_4$).
3. **Compiling Lean counterexample** (`Papers/arxiv_1004_0934/CharacterFormula.lean`):
   - `Papers.arxiv_1004_0934.forall_irreducibleCharacter_notMem_top_three` and
     `Papers.arxiv_1004_0934.relCommProbAt_r_one_one_top_three_ne_index_mul` (on $D_3$ with
     $H = \top$ and $g = r_1$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/CharacterFormula.lean`):
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_top_le_index_mul`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_top_le_index_mul_commProb` (unconditional upper
     bound for all $H \le G$ and $g \in G$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_top_eq_index_mul_iff` (sharp equivalence
     $\leftrightarrow H = \top \wedge g = 1$),
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_top_eq_index_mul_iff`,
   - `Papers.arxiv_1004_0934.forall_irreducibleCharacter_eq_zero_of_notMem_iff`, and
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_top_eq_index_mul_iff_forall_irreducibleCharacter_eq_zero`
     (sharp equivalence at $g = 1$).

---

### 6. Proposition 2.13 (`main.tex` lines 386–409): Unscaled Subgroup Monotonicity and Conjugacy-Class Equality

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Proposition 2.13, `main.tex`,
   lines 386–390 (and Eqs. (2.13)–(2.14), lines 395–407):
   > "if $H \le K$, then $\mathrm{p}_g^{(n,m)}(H, G) \ge \mathrm{p}_g^{(n,m)}(K, G)$. The equality
   > holds if and only if $\mathrm{Cl}_H(x) = \mathrm{Cl}_K(x)$ for all $x \in G$."
2. **Mathematical explanation**: In Eqs. (2.13)–(2.14) (lines 395–407),
   $1 / \lvert K \rvert^n \le 1 / \lvert H \rvert^n$ goes in the opposite direction to the sum
   inclusion $\sum_{H^n} \le \sum_{K^n}$.
   - At $g \ne 1$, the unscaled inequality can reverse: on $D_3$ with $H = \langle sr_0 \rangle \le K = D_3$
     and $g = r_1$, $\mathrm{p}_{r_1}^{(1,1)}(H, D_3) = 1 / 6 < 1 / 4 = \mathrm{p}_{r_1}^{(1,1)}(D_3, D_3)$.
   - At $g \notin [G, G]$, equality $\mathrm{p}_g^{(1,1)}(H, G) = 0 = \mathrm{p}_g^{(1,1)}(K, G)$ can
     hold while $\mathrm{Cl}_H(x) \ne \mathrm{Cl}_K(x)$ (e.g., $g = sr_0$ on $D_3$ with
     $H = \langle r_1 \rangle < K = D_3$ at $x = r_1$, where $\mathrm{Cl}_H(r_1) = \{r_1\}$ while
     $\mathrm{Cl}_{D_3}(r_1) = \{r_1, r_2\}$).
   - By contrast, at $(n, m) = (1, 1)$ and $g = 1$ (Erfanian–Lescot–Rezaei, Theorem 3.1), both the
     unscaled antitonicity $\mathrm{p}_1^{(1,1)}(K, G) \le \mathrm{p}_1^{(1,1)}(H, G)$ and the
     equality criterion $\forall x \in G,\; \mathrm{Cl}_H(x) = \mathrm{Cl}_K(x)$ hold verbatim, and
     for arbitrary $(n, m, g)$ the scaled quantity $\lvert H \rvert^n \, \mathrm{p}_g^{(n,m)}(H, G)$
     is nondecreasing in $H$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/QuotientBounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_top_right_lt_of_le` ($1 / 6 < 1 / 4$ on $D_3$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_top_right_eq_and_kConjClass_ne` ($0 = 0$
     with $H = \langle r_1 \rangle < D_3$ and distinct $H$- and $K$-conjugacy classes at $x = r_1$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/QuotientBounds.lean`):
   - Scaled monotonicity and exact equality criteria for all $(n, m, g)$:
     `Papers.arxiv_1004_0934.card_pow_mul_relCommProbAt_mono`,
     `Papers.arxiv_1004_0934.card_pow_mul_relCommProbAt_eq_of_le_iff`,
     `Papers.arxiv_1004_0934.card_pow_mul_relCommProbAt_top_right_mono`,
     `Papers.arxiv_1004_0934.card_pow_mul_relCommProbAt_top_right_eq_iff`,
   - Unscaled $(1, 1)$ $g = 1$ antitonicity and `kConjClass` equivalence + general-$g$ sufficiency:
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_top_right_anti`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_one_top_right_eq_iff`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_top_right_eq_of_kConjClass_eq`.

---

### 7. Proposition 2.14 (`main.tex` lines 416–457): Quotient Inclusion Direction and Equality Outside $[{}_n H, {}_m G]$

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 2, Proposition 2.14, `main.tex`,
   lines 416–419:
   > "if $N$ is a normal subgroup of $G$ such that $H \le N$, then
   > $\mathrm{p}_g^{(n,m)}(H, G) \le \mathrm{p}_g^{(n,m)}(H/N, G/N)$. Moreover, if
   > $N \cap [{}_n H, {}_m G] = 1$, then the equality holds."
2. **Mathematical explanation**:
   - Line 416 writes $H \le N$ as a typographical reversal of $N \le H$ (since lines 452–454 write
     $H/N \le G/N$ and $\lvert H/N \rvert \, \lvert N \rvert = \lvert H \rvert$, matching
     Erfanian–Lescot–Rezaei, Theorem 4.6). Using the canonical quotient image
     $H N / N \cong H.\mathrm{map}(\mathrm{QuotientGroup.mk'}\,N) \le G / N$, the upper bound
     $\mathrm{p}_{g}^{(n,m)}(H, K) \le \mathrm{p}_{gN}^{(n,m)}(HN/N, KN/N)$ in fact holds
     unconditionally for *all* subgroups $H, K \le G$ without any inclusion assumption between $H$ and $N$.
   - For the equality clause under $N \cap [{}_n H, {}_m G] = 1$: at $g = 1$ (and more generally
     whenever $g \in [{}_n H, {}_m K]$), equality holds unconditionally. However, if $g \in N \setminus \{1\}$
     while $N \cap [{}_n H, {}_m G] = 1$, then $g \notin [{}_n H, {}_m G]$ gives
     $\mathrm{p}_g^{(n,m)}(H, G) = 0$ whereas $gN = 1_{G/N}$ gives
     $\mathrm{p}_{gN}^{(n,m)}(HN/N, G/N) > 0$. This occurs on the non-abelian group
     $G = D_3 \times C_2$ with $N = \{1\} \times C_2$ and $g = (1, -1)$ both under $N \le H$ ($H = G$)
     and under $H \le N$ ($H = N$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/QuotientBounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_quotient_ne_of_normal_le` ($N \le H$ on $D_3 \times C_2$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_quotient_ne_of_le_normal` ($H = N$, satisfying both
     $H \le N$ and $N \le H$, on $D_3 \times C_2$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/QuotientBounds.lean`):
   - Unconditional upper bounds and Corollaries 2.15–2.16:
     `Papers.arxiv_1004_0934.relCommProbAt_le_map_quotient`,
     `Papers.arxiv_1004_0934.relCommProbAt_top_right_le_map_quotient`,
     `Papers.arxiv_1004_0934.relCommProbAt_top_top_le_quotient`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_top_top_le_quotient`,
     `Papers.arxiv_1004_0934.multRelCommProb_le_map_quotient`,
     `Papers.arxiv_1004_0934.multRelCommProb_top_right_le_map_quotient`,
   - Sharp equality criteria under $N \cap [{}_n H, {}_m K] = 1$:
     `Papers.arxiv_1004_0934.relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
     `Papers.arxiv_1004_0934.relCommProbAt_top_right_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`,
     `Papers.arxiv_1004_0934.relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm`,
     `Papers.arxiv_1004_0934.relCommProbAt_eq_map_quotient_iff_of_inf_bipartiteIteratedComm_eq_bot`.

---

### 8. Theorem 3.1 (`main.tex` lines 473–500): Omitted Subgroup-Order Factors in the Comparison Chain

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 3, Theorem 3.1, `main.tex`,
   lines 473–476:
   > $\mathrm{p}_g^{(n,m)}(G, G) \le \mathrm{p}_g^{(n,m)}(H, K) \le \mathrm{p}_1^{(n,m)}(H, K)
   > \le \mathrm{p}_1^{(n,m)}(H, G) \le \mathrm{p}_1^{(n,m)}(H, H)$.
2. **Mathematical explanation**:
   - The second inequality $\mathrm{p}_g^{(n,m)}(H, K) \le \mathrm{p}_1^{(n,m)}(H, K)$ holds
     unconditionally for all $g, n, m, H, K$.
   - At $m = 1$, the fourth inequality $\mathrm{p}_1^{(n,1)}(H, G) \le \mathrm{p}_1^{(n,1)}(H, H)$
     also holds unconditionally (since $\lvert H : C_H(u) \rvert \le \lvert G : C_G(u) \rvert$ for
     every $u \in G$).
   - By contrast, the first inequality relies on the unscaled Proposition 2.13 (`main.tex` line 479),
     and the third inequality drops the normalizing denominator $1 / (\lvert H \rvert^n \lvert K \rvert^m)$
     on `main.tex` line 492 when bounding $\lvert C_K(u) \rvert \le \lvert C_G(u) \rvert$. On $D_3$
     with proper nontrivial subgroups $H = K = \langle sr_0 \rangle \cong C_2$: at $g = r_1$,
     $\mathrm{p}_{r_1}^{(1,1)}(D_3, D_3) = 1 / 4 > 0 = \mathrm{p}_{r_1}^{(1,1)}(H, K)$ (reversing the
     first inequality), while at $g = 1$, $\mathrm{p}_1^{(1,1)}(H, K) = 1 > 2 / 3 =
     \mathrm{p}_1^{(1,1)}(H, D_3)$ (reversing the third inequality). Restoring the subgroup-order
     factors gives the valid inequalities for arbitrary $(n, m)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_top_top_gt_subgroup_three`,
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_gt_right_top_three`.
4. **Amended theorems** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.commutatorSolutionCount_le_one`,
   - `Papers.arxiv_1004_0934.relCommProbAt_le_one_target`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_right_anti_right`,
   - `Papers.arxiv_1004_0934.relCommProbAt_one_one_right_top_le_self`,
   - `Papers.arxiv_1004_0934.relCommProbAt_scaled_top_top_le`,
   - `Papers.arxiv_1004_0934.relCommProbAt_scaled_le_top_right`,
   - `Papers.arxiv_1004_0934.relCommProbAt_scaled_chain`,
   - `Papers.arxiv_1004_0934.relCommProbAt_scaled_chain_m_one`.

---

### 9. Corollary 3.2 (`main.tex` lines 502–506): Centerless Upper Bound for Proper Subgroups

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 3, Corollary 3.2, `main.tex`,
   lines 502–503:
   > "if $Z(G) = 1$, then $\mathrm{p}_g^{(n,1)}(H, K) \le \frac{2^n - 1}{2^n}$."
2. **Mathematical explanation**: When $H = K = G$ (and $G$ is nontrivial with $Z(G) = 1$),
   $\mathrm{p}_g^{(n,1)}(G, G) \le \mathrm{p}_1^{(n,1)}(G, G) = \mathrm{d}^{(n)}(G) \le (2^n - 1) / 2^n$
   holds unconditionally for all $n \ge 1$ and $g \in G$. Extending to arbitrary subgroups $(H, K)$
   in line 505 invokes the unscaled inequality $\mathrm{p}_g^{(n,1)}(H, K) \le \mathrm{p}_1^{(n,1)}(H, G)$
   from Theorem 3.1 (together with Erfanian–Lescot–Rezaei, Theorem 5.3, which requires $Z(G) = 1$ to
   carry $C_G(H) = 1$); even with $[H, K] \ne 1$, on centerless $D_3$ with $H = \langle sr_0 \rangle$
   and $K = D_3$, $\mathrm{p}_1^{(1,1)}(H, K) = 2 / 3 > 1 / 2 = (2^1 - 1) / 2^1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_gt_of_center_eq_bot_three`.
4. **Amended theorems** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.commProb_le_one_half_of_center_eq_bot`,
   - `Papers.arxiv_1004_0934.multRelCommProb_top_top_le_of_center_eq_bot`,
   - `Papers.arxiv_1004_0934.relCommProbAt_top_top_le_of_center_eq_bot` (unconditional $(G, G)$ bound for all $g \in G$, $n \ge 1$),
   - `Papers.arxiv_1004_0934.scaled_relCommProbAt_le_of_center_eq_bot` (scaled $(H, K)$ bound for all $H, K \le G$).

---

### 10. Theorem 3.3 (`main.tex` lines 510–541): Smallest-Prime-Divisor Upper and Lower Bounds

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 3, Theorem 3.3, `main.tex`,
   lines 510–515 (and Eq. (3.6), lines 532–536):
   > Let $p$ be the smallest prime divisor of $\lvert G \rvert$. Then
   > (i) $\mathrm{p}_g^{(n,m)}(H, K) \le \frac{2p^n + p - 2}{p^{m+n}}$;
   > (ii) $\mathrm{p}_g^{(n,m)}(H, K) \ge \frac{(1 - p)\lvert Y_{H^n} \rvert + p\lvert H^n \rvert}{\lvert H^n \rvert \, \lvert K^m \rvert}
   > - \frac{(\lvert K \rvert + p)\lvert C_H(K) \rvert^n}{\lvert H^n \rvert \, \lvert K^m \rvert}$.
2. **Mathematical explanation**:
   - **Part (ii)**: Lines 521–540 decompose the $g = 1$ solution count
     $\mathrm{p}_1^{(n,m)}(H, K)$. At $g = 1$ (for any nontrivial finite group $G$ and $n, m \ge 1$),
     both the sharper bound $((1 - p)\lvert Y_{H^n} \rvert + p\lvert H \rvert^n) / (\lvert H \rvert^n \lvert K \rvert^m)$
     and the printed bound in (ii) hold unconditionally. For $g \ne 1$, however,
     $\mathrm{p}_g^{(n,m)}(H, K)$ vanishes outside the commutator image while the printed RHS can be
     strictly positive: on $D_3$ ($p = 2$) with $H = K = D_3$ ($[H, K] \ne 1$) at $(1, 1)$ and
     $g = sr_0$, $\mathrm{p}_{sr_0}^{(1,1)}(D_3, D_3) = 0 < 1 / 9$.
   - **Part (i)**:
     1. When $[{}_n H, {}_m K] = 1$ (excluded only inside the proof on line 519, not in the theorem
        statement), $\mathrm{p}_1^{(n,m)}(H, K) = 1 > (2p^n + p - 2) / p^{m+n}$ for every odd prime
        $p$ or $m \ge 2$ (e.g., on $C_3$ at $(1, 1)$, $1 > 7 / 9$).
     2. Even assuming $[{}_n H, {}_m K] \ne 1$, for $m \ge 2$ Proposition 2.5 does not apply: on
        $D_3$ ($p = 2$) with $H = K = D_3$ at $(n, m) = (1, 2)$, $[{}_1 D_3, {}_2 D_3] = C_3 \ne 1$
        and $\mathrm{p}_1^{(1,2)}(D_3, D_3) = 3 / 4 > 1 / 2 = (2 \cdot 2^1 + 2 - 2) / 2^3$.
     3. Even at $m = 1$ with $[{}_n H, K] \ne 1$, for $n \ge 2$ the set of tuples with
        $[x_1, \ldots, x_n] \in C_H(K)$ can far exceed $C_H(K)^n$: on the Frobenius group $F_{21} = C_7 \rtimes C_3$
        of order $21$ ($p = 3$) with $H = K = F_{21}$ at $(n, m) = (4, 1)$, $[{}_4 F_{21}, F_{21}] = C_7 \ne 1$
        yet $\mathrm{p}_1^{(4,1)}(F_{21}, F_{21}) = 439 / 567 > 163 / 243 = (2 \cdot 3^4 + 3 - 2) / 3^5$.
     4. At $(n, m) = (1, 1)$ whenever $[H, K] \ne 1$, the sharp Das–Nath bound
        $\mathrm{p}_g^{(1,1)}(H, K) \le (2p - 1) / p^2 \le 3 / 4$ and the printed bound
        $(2p^1 + p - 2) / p^2$ hold for all $g \in G$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_lt_printed_lower_bound_three` (Part (ii) at $g = sr_0$ on $D_3$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_gt_minFac_bound_of_abelian` (Part (i) when $[H, K] = 1$ on $C_3$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_one_one_two_gt_printed_bound_three` (Part (i) at $(1, 2)$ on $D_3$ with $[{}_1 D_3, {}_2 D_3] \ne 1$),
   - `Papers.arxiv_1004_0934.exists_relCommProbAt_four_one_gt_minFac_bound` (Part (i) at $(4, 1)$ on $F_{21}$ with $[{}_4 F_{21}, F_{21}] \ne 1$).
4. **Amended theorems** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - Part (ii) at $g = 1$ ($n, m \ge 1$): `Papers.arxiv_1004_0934.relCommProbAt_one_ge_minFac_sharp`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_ge_minFac`,
   - Part (i) at $(1, 1)$: `Papers.arxiv_1004_0934.relCommProbAt_one_one_le_inv_minFac_add` (unconditional),
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_le_two_mul_minFac_sub_one_div_sq`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_le_three_fourths`,
     `Papers.arxiv_1004_0934.relCommProbAt_one_one_le_minFac_bound` (for $[H, K] \ne 1$).

---

### 11. Corollary 3.4 (`main.tex` lines 552–567): Inversion of a Sum in the Relative-Centralizer Index Bound

1. **Compiled source location (`arXiv:1004.0934v5`)**: Section 3, Corollary 3.4, `main.tex`,
   lines 552–555:
   > "In Theorem 3.3, if $\mathrm{p}_g^{(n,m)}(H, K) = \frac{2p^n + p - 2}{p^{m+n}}$, then
   > $\lvert H : C_H(K) \rvert \le \left(\frac{p^{n+1} - p^3 - \frac{p^2}{2} + p}{2p^2 + p - 2}\right)^{1/n}$."
2. **Mathematical explanation**: Lines 563–566 pass from
   $\frac{2p^n + p - 2}{p^{n+1}} \le \frac{2}{p} + \lvert C_H(K) / H \rvert^n$ to
   $\frac{p^{n+1}}{2p^n + p - 2} \ge \frac{p}{2} + \lvert H : C_H(K) \rvert^n$ (inverting a sum
   term-by-term as $1 / (a + b) = 1 / a + 1 / b$, and replacing $2p^n$ by $2p^2$ in the denominator).
   Even when the base inside $(\cdots)^{1/n}$ is nonnegative, the printed bound fails: on $D_3$
   ($p = 2$) with $n = 2$, $m = 1$, $g = 1$, $H = \langle r_1 \rangle \cong C_3$, and $K = D_3$
   ($[H, K] = C_3 \ne 1$), $\mathrm{p}_1^{(2,1)}(H, K) = 1 = (2 \cdot 2^2 + 2 - 2) / 2^3$, the base
   equals $(2^3 - 2^3 - 2 + 2) / 8 = 0 \ge 0$, and $(0)^{1/2} = 0$, whereas
   $\lvert H : C_H(K) \rvert = 3 > 0$. Properly isolating $\lvert H : C_H(K) \rvert$ from the valid
   $(1, 1)$ bound $\mathrm{p}_g^{(1,1)}(H, K) \le \frac{1}{p} + \frac{p - 1}{p \lvert H : C_H(K) \rvert}$
   gives $\lvert H : C_H(K) \rvert \le \frac{p - 1}{p \, \mathrm{p}_g^{(1,1)}(H, K) - 1}$ whenever
   $\mathrm{p}_g^{(1,1)}(H, K) > 1 / p$, and forces $\lvert H : C_H(K) \rvert = p$ at the sharp
   extremum $\mathrm{p}_g^{(1,1)}(H, K) = (2p - 1) / p^2$ with $[H, K] \ne 1$ (attained on $D_3$ by
   proper non-commuting subgroups $H = \langle sr_0 \rangle$, $K = \langle sr_1 \rangle$).
3. **Compiling Lean counterexample** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.exists_relIndex_centralizer_gt_printed_bound_three` (counterexample to both the pre-root
     rational inequality and the real $n$-th-root inequality on $D_3$ with nonnegative base $0$).
4. **Amended theorems and intended-domain witness** (`Papers/arxiv_1004_0934/Bounds.lean`):
   - `Papers.arxiv_1004_0934.relIndex_centralizer_le_of_one_div_minFac_lt`,
   - `Papers.arxiv_1004_0934.relIndex_centralizer_eq_minFac_of_relCommProbAt_eq`,
   - `Papers.arxiv_1004_0934.bounds_extremum_witness_three` (joint non-degenerate witness on $D_3$).

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_1004_0934`.

| Source section (`main.tex`, `arXiv:1004.0934v5`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (1.1), (1.3), (1.6), (1.7); Sec. 2, Remarks 2.1–2.2 (Eq. (2.1)), $\mathrm{Cl}_K$, $Y_{H^n}$ | [`Defs.lean`](Papers/arxiv_1004_0934/Defs.lean) | `iteratedCommRight`, `iteratedTupleComm`, `subgroupIteratedCommRight`, `bipartiteIteratedComm`, `commutatorSolutionCount`, `relCommProbAt`, `relCommProbAt_one_one_right`, `relCommProbAt_one_one_one`, `relCommProbAt_one_top_top`, `sum_relCommProbAt_eq_one`, `commutatorImageSet`, `relCommProbAt_eq_zero_iff`, `relCommProbAt_one_one_right_eq_one_iff`, `relCommProbAt_one_one_two_eq_one_iff`, `kConjClass`, `trivialCentralizerTuples` |
| Sec. 2, Remark 2.1, Props. 2.3–2.5 (Eq. (2.2)), Cors. 2.6–2.9, Remark 2.10, Eqs. (2.11)–(2.12) | [`TechnicalProperties.lean`](Papers/arxiv_1004_0934/TechnicalProperties.lean) | `relCommProbAt_one_diag_eq_one_iff`, `exists_relCommProbAt_one_one_three_eq_one_and_bipartiteIteratedComm_ne_bot`, `relCommProbAt_prod`, `relCommProbAt_pi`, `relCommProbAt_one_one_inv`, `relCommProbAt_one_one_comm_of_normal_left`, `relCommProbAt_one_one_comm_of_normal_right`, `relCommProbAt_succ_succ`, `relCommProbAt_succ_one`, `relCommProbAt_succ_one_top`, `relCommProbAt_one_one`, `relCommProbAt_one_succ_one_top`, `relCommProbAt_one_succ_one_of_centralizer_eq_bot`, `relCommProbAt_one_one_one_of_centralizer_eq_bot` |
| Sec. 1, Eqs. (1.4), (1.5), (1.8); Sec. 2, Frobenius reciprocity, Isaacs Lemma 2.29, Cor. 2.11 (lines 265–294), Eqs. (2.9)–(2.10), Remark 2.12 | [`CharacterFormula.lean`](Papers/arxiv_1004_0934/CharacterFormula.lean) | `sum_irreducibleCharacter_commutator`, `relCommProbAt_one_one_top_top_eq_sum`, `relCommProbAt_one_top_top_eq_card_irreducibleCharacters_div`, `commutatorSolutionCount_one_one_top_eq_sum_characterPairing`, `relCommProbAt_one_one_top_eq_sum_characterPairing`, `exists_fdRep_character_eq_commutatorSolutionCount`, `characterPairing_ofFDRep_indFDRep_eq`, `characterPairing_res_re_le_index_mul`, `characterPairing_res_eq_index_mul_iff`, `relCommProbAt_one_one_top_le_index_mul_commProb`, `relCommProbAt_one_one_top_eq_index_mul_iff`, `relCommProbAt_one_one_one_top_eq_index_mul_iff_forall_irreducibleCharacter_eq_zero` |
| Sec. 2, Props. 2.13–2.14 (Eqs. (2.13)–(2.14)), Cors. 2.15–2.16 | [`QuotientBounds.lean`](Papers/arxiv_1004_0934/QuotientBounds.lean) | `commutatorSolutionCount_mono`, `card_pow_mul_relCommProbAt_mono`, `relCommProbAt_one_one_one_top_right_anti`, `relCommProbAt_one_one_one_top_right_eq_iff`, `relCommProbAt_le_map_quotient`, `relCommProbAt_top_top_le_quotient`, `multRelCommProb_le_map_quotient`, `relCommProbAt_eq_map_quotient_of_inf_bipartiteIteratedComm_eq_bot`, `relCommProbAt_eq_map_quotient_iff_mem_bipartiteIteratedComm` |
| Sec. 3, Thm. 3.1, Cor. 3.2, Thm. 3.3 (Eq. (3.6)), Cor. 3.4 | [`Bounds.lean`](Papers/arxiv_1004_0934/Bounds.lean) | `relCommProbAt_le_one_target`, `relCommProbAt_one_one_right_top_le_self`, `relCommProbAt_scaled_chain`, `relCommProbAt_scaled_chain_m_one`, `commProb_le_one_half_of_center_eq_bot`, `relCommProbAt_top_top_le_of_center_eq_bot`, `scaled_relCommProbAt_le_of_center_eq_bot`, `relCommProbAt_one_ge_minFac_sharp`, `relCommProbAt_one_ge_minFac`, `relCommProbAt_one_one_le_inv_minFac_add`, `relCommProbAt_one_one_le_two_mul_minFac_sub_one_div_sq`, `relCommProbAt_one_one_le_minFac_bound`, `relIndex_centralizer_le_of_one_div_minFac_lt`, `relIndex_centralizer_eq_minFac_of_relCommProbAt_eq`, `bounds_extremum_witness_three` |
| Umbrella re-export | [`Papers/arxiv_1004_0934.lean`](Papers/arxiv_1004_0934/) | Re-exports `Defs`, `TechnicalProperties`, `CharacterFormula`, `QuotientBounds`, and `Bounds` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build 'Papers.arxiv_1004_0934.Defs' 'Papers.arxiv_1004_0934.TechnicalProperties' 'Papers.arxiv_1004_0934.CharacterFormula' 'Papers.arxiv_1004_0934.QuotientBounds' 'Papers.arxiv_1004_0934.Bounds' 'Papers.arxiv_1004_0934'
lake exe module-system 'Papers.arxiv_1004_0934'
lake exe axioms --module 'Papers.arxiv_1004_0934'
```
