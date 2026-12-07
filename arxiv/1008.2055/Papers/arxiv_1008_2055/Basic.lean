module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, and Farshid Saeedi, "Elements with
r-th roots in finite groups", arXiv:1008.2055, https://arxiv.org/abs/1008.2055. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_1008_2055.Defs

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.Subgroup.CentralProduct

/-!
# Basic Properties of Root Probabilities in Finite Groups (`arXiv:1008.2055`, Section 2)

This module formalizes Section 2 of E. Khamseh, M. R. R. Moghaddam, F. G. Russo, and F. Saeedi,
*Elements with $r$--th roots in finite groups* (`arXiv:1008.2055`):

1. **Finite abelian groups and $p$-socles**:
   - $\mathrm{Prob}_r(A) = |A[r]|^{-1}$ for every finite abelian group $A$ and exponent $r$.
   - For a prime $p$ and nontrivial finite abelian $A$, $\mathrm{Prob}_p(A) = |A|^{-1}$ iff
     $A \simeq_* (\mathbb{Z}/p\mathbb{Z})^k$ for some $k \ge 1$.
   - For a prime $p$ and finite abelian $A$, $\mathrm{Prob}_p(A) = p^{-k}$ where $k \ge 1$ iff
     $A[p]$ is nontrivial, and $k = 0$ iff $A$ is $p$-divisible; consequently, the realized
     abelian root probability set is $\{p^{-k} \mid k \in \mathbb{N}\}$ (including $1 = p^{-0}$),
     and its intersection with $[0, 1)$ is $\{p^{-k} \mid k \ge 1\}$.
2. **Characterization of $\mathrm{Prob}_r(G) = 1$**:
   - $\mathrm{Prob}_r(G) = 1 \iff |G^r| = |G| \iff G^r = G \iff \exists k,\, k \gcd(r, |G|) = 1
     \iff \gcd(r, |G|) = 1$, proved via Bézout identities and Frobenius's divisibility theorem.
3. **Products, quotients, subgroups, and Hall $p'$-lower bounds**:
   - Product multiplicativity $\mathrm{Prob}_r(A \times B) = \mathrm{Prob}_r(A)\mathrm{Prob}_r(B)$
     and finite indexed products $\mathrm{Prob}_r(\prod_i G_i) = \prod_i \mathrm{Prob}_r(G_i)$.
   - Internal direct and central products $G = A B$ with $[A, B] = 1$: exact multiplicativity when
     $A \cap B = \perp$, and the repaired general formula
     $\mathrm{Prob}_r(G) = \frac{|A \cap B|}{|K_A \cap K_B|} \mathrm{Prob}_r(A)\mathrm{Prob}_r(B)$
     whenever $A^r = K_A$ and $B^r = K_B$ are subgroups (automatically satisfied when $A, B$ are
     abelian).
   - Quotient monotonicity $\mathrm{Prob}_r(G) \le \mathrm{Prob}_r(G/N)$ (more generally along any
     surjective homomorphism), subgroup lower bounds
     $[G : H]^{-1}\mathrm{Prob}_r(H) \le \mathrm{Prob}_r(G)$ and
     $|G|^{-1}\mathrm{Prob}_r(H) \le \mathrm{Prob}_r(G)$, and the Sylow lower bound
     $|P|^{-1} \le \mathrm{Prob}_p(G)$ for finite solvable groups $G$.

## Main declarations

All declarations live in `namespace Papers.arxiv_1008_2055`:

* `rootProb_eq_inv_natCard_powKer`, `rootProb_eq_inv_natCard_of_powKer_eq_top`,
  `rootProb_eq_inv_natCard_of_exponent_dvd`,
  `rootProb_eq_inv_natCard_iff_exists_mulEquiv_zmod_pow`,
  `rootProb_eq_inv_prime_pow_of_prime`, `abelianRootProbSet_eq_range_inv_pow`,
  `abelianRootProbSet_inter_Iio_one_eq`.
* `rootProb_eq_one_iff_natCard_powImage_eq`, `rootProb_eq_one_iff_powImage_eq_univ`,
  `rootProb_eq_one_iff_exists_mul_gcd_eq_one`, `rootProb_eq_one_iff_coprime`.
* `rootProb_prod`, `rootProb_pi`, `prodMulEquivOfSupEqTopOfDisjoint`,
  `prodMulEquivOfSupEqTopOfDisjoint_apply`, `prodMulEquivOfSupEqTopOfDisjoint_symm_inl`,
  `prodMulEquivOfSupEqTopOfDisjoint_symm_inr`, `rootProb_eq_mul_of_sup_eq_top_of_disjoint`,
  `rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup`,
  `rootProb_eq_of_sup_eq_top_of_isMulCommutative`.
* `rootProb_le_of_surjective`, `rootProb_le_rootProb_quotient`,
  `inv_index_mul_rootProb_le_rootProb`, `inv_natCard_mul_rootProb_le_rootProb`,
  `inv_natCard_sylow_le_rootProb`.

## Source correspondence

* `main.tex` (`arXiv:1008.2055v4`, Section 2):
  * Remark 2.1(i), §2 exponent-$r$ remark (line 139), & Proposition 2.2(i):
    `rootProb_eq_inv_natCard_powKer`, `rootProb_eq_inv_natCard_of_powKer_eq_top`,
    `rootProb_eq_inv_natCard_of_exponent_dvd`,
    `rootProb_eq_inv_natCard_iff_exists_mulEquiv_zmod_pow`.
  * Remark 2.1(ii) & Proposition 2.2(ii) (repaired forms including $k = 0$):
    `rootProb_eq_inv_prime_pow_of_prime`, `abelianRootProbSet_eq_range_inv_pow`,
    `abelianRootProbSet_inter_Iio_one_eq`.
  * Remark 2.3(i) & Proposition 2.4:
    `rootProb_eq_one_iff_natCard_powImage_eq`, `rootProb_eq_one_iff_powImage_eq_univ`,
    `rootProb_eq_one_iff_exists_mul_gcd_eq_one`, `rootProb_eq_one_iff_coprime`.
  * Remark 2.3(ii) (generalized Frobenius root-fiber divisibility and prime-exponent
    order dichotomy): established in `PaperLib.GroupTheory.Order.CentralRootCount` as
    `Group.gcd_natCard_dvd_natCard_powSolSet`,
    `Group.gcd_natCard_centralizer_dvd_natCard_powFiber`, and
    `Group.orderOf_eq_or_eq_prime_mul_of_pow_eq`.
  * Proposition 2.6: `rootProb_prod`, `rootProb_pi`.
  * Proposition 2.7 (disjoint case and repaired subgroup-powers formula):
    `prodMulEquivOfSupEqTopOfDisjoint`, `rootProb_eq_mul_of_sup_eq_top_of_disjoint`,
    `rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup`,
    `rootProb_eq_of_sup_eq_top_of_isMulCommutative`.
  * Proposition 2.8: `rootProb_le_of_surjective`, `rootProb_le_rootProb_quotient`.
  * Proposition 2.9: `inv_index_mul_rootProb_le_rootProb`,
    `inv_natCard_mul_rootProb_le_rootProb`.
  * Corollary 2.10: `inv_natCard_sylow_le_rootProb`.

## Formalization notes

See `Papers/arxiv_1008_2055/README.md#formalization-notes` for details on Remark 2.1(ii) /
Proposition 2.2(ii) (omission of $k = 0$, i.e. $\mathrm{Prob}_p(A) = 1$, for nontrivial finite
abelian groups of order coprime to $p$) and Proposition 2.7 (omission of $|A \cap B|$ in the
numerator and assumption that $A^r, B^r$ are subgroups).
-/

public section

namespace Papers.arxiv_1008_2055

open scoped IsMulCommutative Pointwise

/-! ### 1. Finite Abelian Groups and $p$-Socles -/

/-- For any finite abelian group $A$ and exponent $r \in \mathbb{N}$,
$\mathrm{Prob}_r(A) = |A[r]|^{-1}$. -/
theorem rootProb_eq_inv_natCard_powKer {r : ℕ} (A : Type*) [CommGroup A] [Finite A] :
    rootProb r A = (Nat.card (powKer r A) : ℝ)⁻¹ := by
  have hmul := natCard_powSubgroup_mul_powKer r A
  have hcardImg : Nat.card (Monoid.powImage r A) = Nat.card (powSubgroup r A) := by
    rw [← coe_powSubgroup r A]
    rfl
  have hposA : (Nat.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hposK : (Nat.card (powKer r A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmulR :
      (Nat.card (Monoid.powImage r A) : ℝ) * (Nat.card (powKer r A) : ℝ) = (Nat.card A : ℝ) := by
    exact_mod_cast hcardImg ▸ hmul
  rw [rootProb_def, div_eq_iff hposA]
  calc
    (Nat.card (Monoid.powImage r A) : ℝ)
      = (Nat.card (Monoid.powImage r A) : ℝ) * ((Nat.card (powKer r A) : ℝ) *
          (Nat.card (powKer r A) : ℝ)⁻¹) := by rw [mul_inv_cancel₀ hposK, mul_one]
    _ = ((Nat.card (Monoid.powImage r A) : ℝ) * (Nat.card (powKer r A) : ℝ)) *
          (Nat.card (powKer r A) : ℝ)⁻¹ := by ring
    _ = (Nat.card (powKer r A) : ℝ)⁻¹ * (Nat.card A : ℝ) := by rw [hmulR, mul_comm]

/-- If a finite abelian group $A$ satisfies $A[r] = A$ (the paper's exponent-$r$ condition),
then $\mathrm{Prob}_r(A) = |A|^{-1}$. -/
theorem rootProb_eq_inv_natCard_of_powKer_eq_top {r : ℕ} (A : Type*) [CommGroup A] [Finite A]
    (hker : powKer r A = ⊤) :
    rootProb r A = (Nat.card A : ℝ)⁻¹ := by
  rw [rootProb_eq_inv_natCard_powKer, hker, Subgroup.card_top]

/-- A finite abelian group $A$ whose exponent divides $r$ satisfies
$\mathrm{Prob}_r(A) = |A|^{-1}$. -/
theorem rootProb_eq_inv_natCard_of_exponent_dvd {r : ℕ} (A : Type*) [CommGroup A] [Finite A]
    (hexp : Monoid.exponent A ∣ r) :
    rootProb r A = (Nat.card A : ℝ)⁻¹ :=
  rootProb_eq_inv_natCard_of_powKer_eq_top A ((powKer_eq_top_iff_exponent_dvd r A).mpr hexp)

/-- For a prime $p$ and a nontrivial finite abelian group $A$, $\mathrm{Prob}_p(A) = |A|^{-1}$ if
and only if $A \simeq_* (\mathbb{Z}/p\mathbb{Z})^k$ for some $k \ge 1$. -/
theorem rootProb_eq_inv_natCard_iff_exists_mulEquiv_zmod_pow {p : ℕ} (hp : p.Prime)
    (A : Type*) [CommGroup A] [Finite A] [Nontrivial A] :
    rootProb p A = (Nat.card A : ℝ)⁻¹ ↔
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (A ≃* Multiplicative (Fin k → ZMod p)) := by
  constructor
  · intro hprob
    rw [rootProb_eq_inv_natCard_powKer A] at hprob
    have hcard : Nat.card (powKer p A) = Nat.card A := by
      have hcast : (Nat.card (powKer p A) : ℝ) = (Nat.card A : ℝ) := inv_inj.mp hprob
      exact Nat.cast_inj.mp hcast
    have htop : powKer p A = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
    obtain ⟨k, ⟨e⟩, hk⟩ := exists_mulEquiv_powKer_zmod_pow hp A
    have hntK : Nontrivial (powKer p A) := by
      obtain ⟨a, b, hab⟩ := ‹Nontrivial A›.exists_pair_ne
      exact ⟨⟨⟨a, htop ▸ Subgroup.mem_top a⟩, ⟨b, htop ▸ Subgroup.mem_top b⟩,
        fun h ↦ hab (congrArg Subtype.val h)⟩⟩
    have eTop : A ≃* powKer p A :=
      { toFun := fun a ↦ ⟨a, htop ▸ Subgroup.mem_top a⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨k, hk.mp hntK, ⟨eTop.trans e⟩⟩
  · rintro ⟨k, _, ⟨e⟩⟩
    have hker : powKer p A = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro a
      rw [mem_powKer_iff]
      apply e.injective
      rw [map_pow, map_one]
      have hpow : ∀ y : Multiplicative (Fin k → ZMod p), y ^ p = 1 := by
        intro y
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one]
        ext i
        simp [nsmul_eq_mul]
      exact hpow (e a)
    have hcard : Nat.card (powKer p A) = Nat.card A := by
      rw [hker, Subgroup.card_top]
    rw [rootProb_eq_inv_natCard_powKer A, hcard]

/-- For any prime $p$ and finite abelian group $A$, $\mathrm{Prob}_p(A) = (p^k)^{-1}$ for some
$k \in \mathbb{N}$ such that $1 \le k$ iff $A[p]$ is nontrivial, and $k = 0$ iff $A$ is
$p$-divisible. -/
theorem rootProb_eq_inv_prime_pow_of_prime {p : ℕ} (hp : p.Prime) (A : Type*)
    [CommGroup A] [Finite A] :
    ∃ k : ℕ, rootProb p A = ((p : ℝ) ^ k)⁻¹ ∧
      (1 ≤ k ↔ Nontrivial (powKer p A)) ∧
      (k = 0 ↔ IsRDivisible p A) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, ⟨e⟩, hk⟩ := exists_mulEquiv_powKer_zmod_pow hp A
  have hcardK : Nat.card (powKer p A) = p ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin]
  refine ⟨k, ?_, hk.symm, ?_⟩
  · rw [rootProb_eq_inv_natCard_powKer A, hcardK]
    push_cast
    rfl
  · constructor
    · intro hk0
      have hK1 : Nat.card (powKer p A) = 1 := by rw [hcardK, hk0, pow_zero]
      have hsub : Nat.card (powSubgroup p A) = Nat.card A := by
        have hmul := natCard_powSubgroup_mul_powKer p A
        rwa [hK1, mul_one] at hmul
      rw [isRDivisible_def]
      exact Subgroup.eq_top_of_card_eq _ hsub
    · intro hdiv
      rw [isRDivisible_def] at hdiv
      have hsub : Nat.card (powSubgroup p A) = Nat.card A := by
        rw [hdiv, Subgroup.card_top]
      have hK1 : Nat.card (powKer p A) = 1 := by
        have hmul := natCard_powSubgroup_mul_powKer p A
        rw [hsub] at hmul
        exact mul_left_cancel₀ Nat.card_pos.ne' (hmul.trans (mul_one _).symm)
      rw [hcardK] at hK1
      by_contra hk0
      have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk0
      omega

/-! ### 2. Characterization of $\mathrm{Prob}_r(G) = 1$ -/

/-- In a finite group $G$, $\mathrm{Prob}_r(G) = 1$ iff $|G^r| = |G|$. -/
theorem rootProb_eq_one_iff_natCard_powImage_eq (r : ℕ) (G : Type*) [Group G] [Finite G] :
    rootProb r G = 1 ↔ Nat.card (Monoid.powImage r G) = Nat.card G := by
  rw [rootProb_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_inj]

/-- In a finite group $G$, $\mathrm{Prob}_r(G) = 1$ iff every element of $G$ has an $r$-th root
in $G$. -/
theorem rootProb_eq_one_iff_powImage_eq_univ (r : ℕ) (G : Type*) [Group G] [Finite G] :
    rootProb r G = 1 ↔ Monoid.powImage r G = Set.univ := by
  rw [rootProb_eq_one_iff_natCard_powImage_eq]
  constructor
  · intro hcard
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ, ← Nat.card_coe_set_eq, hcard]
  · intro huniv
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ]

/-- In a finite group $G$, $\mathrm{Prob}_r(G) = 1$ iff $r$ is coprime to $|G|$. -/
theorem rootProb_eq_one_iff_coprime (r : ℕ) (G : Type*) [Group G] [Finite G] :
    rootProb r G = 1 ↔ r.Coprime (Nat.card G) := by
  constructor
  · intro hprob
    have huniv := (rootProb_eq_one_iff_powImage_eq_univ r G).mp hprob
    have hsurj : Function.Surjective (fun x : G ↦ x ^ r) := fun a ↦ by
      have ha : a ∈ Monoid.powImage r G := huniv ▸ Set.mem_univ a
      exact Monoid.mem_powImage_iff.mp ha
    have hinj : Function.Injective (fun x : G ↦ x ^ r) :=
      Finite.injective_iff_surjective.mpr hsurj
    have hsol : Monoid.powSolSet r G = {1} := by
      ext x
      rw [Monoid.mem_powSolSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact hinj (hx.trans (one_pow r).symm)
      · intro hx
        rw [hx, one_pow]
    have hcard : Nat.card (Monoid.powSolSet r G) = 1 := by
      rw [hsol, Nat.card_coe_set_eq, Set.ncard_singleton]
    have hdvd : Nat.gcd r (Nat.card G) ∣ 1 :=
      hcard ▸ Group.gcd_natCard_dvd_natCard_powSolSet (G := G) r
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hdvd)
  · intro hcop
    rw [rootProb_eq_one_iff_powImage_eq_univ]
    rw [Set.eq_univ_iff_forall]
    intro a
    rw [Monoid.mem_powImage_iff]
    have hbez : (r : ℤ) * Nat.gcdA r (Nat.card G) +
        (Nat.card G : ℤ) * Nat.gcdB r (Nat.card G) = 1 := by
      have h := (Nat.gcd_eq_gcd_ab r (Nat.card G)).symm
      rwa [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at h
    refine ⟨a ^ Nat.gcdA r (Nat.card G), ?_⟩
    calc
      (a ^ Nat.gcdA r (Nat.card G)) ^ r
        = (a ^ Nat.gcdA r (Nat.card G)) ^ (r : ℤ) := (zpow_natCast _ r).symm
      _ = a ^ ((r : ℤ) * Nat.gcdA r (Nat.card G)) := by rw [← zpow_mul, mul_comm]
      _ = a ^ ((r : ℤ) * Nat.gcdA r (Nat.card G)) *
            ((a ^ Nat.card G) ^ Nat.gcdB r (Nat.card G)) := by
          rw [pow_card_eq_one', one_zpow, mul_one]
      _ = a ^ ((r : ℤ) * Nat.gcdA r (Nat.card G) +
            (Nat.card G : ℤ) * Nat.gcdB r (Nat.card G)) := by
          rw [← zpow_natCast a (Nat.card G), ← zpow_mul, ← zpow_add]
      _ = a := by rw [hbez, zpow_one]

/-- In a finite group $G$, $\mathrm{Prob}_r(G) = 1$ iff some multiple of $\gcd(r, |G|)$ equals
$1$. -/
theorem rootProb_eq_one_iff_exists_mul_gcd_eq_one (r : ℕ) (G : Type*) [Group G] [Finite G] :
    rootProb r G = 1 ↔ ∃ k : ℕ, k * Nat.gcd r (Nat.card G) = 1 := by
  rw [rootProb_eq_one_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  exact ⟨fun h ↦ ⟨1, by rw [h, mul_one]⟩, fun ⟨_, hk⟩ ↦ Nat.eq_one_of_mul_eq_one_left hk⟩

/-! ### 3. Realized Abelian Root Probability Sets for Prime Exponents -/

/-- For a prime $p$, the set of $p$-th root probabilities realized by nontrivial finite abelian
groups is $\{p^{-k} \mid k \in \mathbb{N}\}$ (including $1 = p^{-0}$). -/
theorem abelianRootProbSet_eq_range_inv_pow {p : ℕ} (hp : p.Prime) :
    abelianRootProbSet p = {x : ℝ | ∃ k : ℕ, x = ((p : ℝ) ^ k)⁻¹} := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  rw [mem_abelianRootProbSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, _, _, _, rfl⟩
    obtain ⟨k, hk, _⟩ := rootProb_eq_inv_prime_pow_of_prime hp G
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    rcases k with _ | k'
    · obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
      have : Fact q.Prime := ⟨hq⟩
      have hnt : Nontrivial (Multiplicative (ZMod q)) := by
        refine ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ ?_⟩⟩
        have h1 : (1 : ZMod q) = 0 := Multiplicative.ofAdd.injective h
        exact one_ne_zero h1
      have hcop : p.Coprime q := by
        have hne : p ≠ q := by omega
        exact (Nat.coprime_primes hp hq).mpr hne
      have hcard : Nat.card (Multiplicative (ZMod q)) = q := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      refine ⟨Multiplicative (ZMod q), inferInstance, inferInstance, hnt, ?_⟩
      rw [pow_zero, inv_one, rootProb_eq_one_iff_coprime, hcard]
      exact hcop
    · let G := Multiplicative (Fin (k' + 1) → ZMod p)
      have hnt : Nontrivial G := by
        refine ⟨⟨Multiplicative.ofAdd (fun _ ↦ 1), 1, fun h ↦ ?_⟩⟩
        have h1 : (fun _ : Fin (k' + 1) ↦ (1 : ZMod p)) = 0 := Multiplicative.ofAdd.injective h
        exact one_ne_zero (congrFun h1 0)
      have hker : powKer p G = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro y
        rw [mem_powKer_iff]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one]
        ext i
        simp [nsmul_eq_mul]
      have hcardK : Nat.card (powKer p G) = p ^ (k' + 1) := by
        rw [hker, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
          Nat.card_zmod, Nat.card_fin]
      refine ⟨G, inferInstance, inferInstance, hnt, ?_⟩
      rw [rootProb_eq_inv_natCard_powKer, hcardK]
      push_cast
      rfl

/-- For a prime $p$, the elements strictly below $1$ in `abelianRootProbSet p` are precisely
$\{p^{-k} \mid 1 \le k\}$. -/
theorem abelianRootProbSet_inter_Iio_one_eq {p : ℕ} (hp : p.Prime) :
    {x ∈ abelianRootProbSet p | x < 1} = {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((p : ℝ) ^ k)⁻¹} := by
  ext x
  rw [Set.mem_ofPred_eq, abelianRootProbSet_eq_range_inv_pow hp, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, rfl⟩, hx⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hk0
    have hk : k = 0 := by omega
    rw [hk, pow_zero, inv_one] at hx
    exact lt_irrefl _ hx
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hpR (by omega))

/-! ### 4. Direct Products and Commuting Subgroup Products -/

/-- Root probability is multiplicative on binary direct products:
$\mathrm{Prob}_r(A \times B) = \mathrm{Prob}_r(A)\,\mathrm{Prob}_r(B)$. -/
theorem rootProb_prod (r : ℕ) (A B : Type*) [Group A] [Group B] :
    rootProb r (A × B) = rootProb r A * rootProb r B := by
  rw [rootProb_def, rootProb_def, rootProb_def, Monoid.natCard_powImage_prod, Nat.card_prod]
  push_cast
  exact (div_mul_div_comm (α := ℝ) _ _ _ _).symm

/-- Root probability is multiplicative on finite indexed products:
$\mathrm{Prob}_r(\prod_i G_i) = \prod_i \mathrm{Prob}_r(G_i)$. -/
theorem rootProb_pi {ι : Type*} [Fintype ι] (r : ℕ) (G : ι → Type*) [∀ i, Group (G i)] :
    rootProb r (∀ i, G i) = ∏ i : ι, rootProb r (G i) := by
  simp_rw [rootProb_def]
  rw [Monoid.natCard_powImage_pi, Nat.card_pi]
  push_cast
  exact (Finset.prod_div_distrib (G := ℝ) _ _).symm

private lemma isCentralProduct_of_sup_eq_top_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : A ⊔ B = ⊤) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    A.IsCentralProduct B :=
  Subgroup.isCentralProduct_iff_sup_eq_top_and_commute.mpr ⟨hsup, hcomm⟩

/-- Internal direct product isomorphism $(A \times B) \simeq_* G$ for elementwise-commuting
subgroups $A, B \le G$ with $A \sqcup B = \top$ and $A \sqcap B = \bot$. -/
noncomputable def prodMulEquivOfSupEqTopOfDisjoint {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    (A × B) ≃* G :=
  (isCentralProduct_of_sup_eq_top_commute hsup hcomm).internalDirectProductMulEquiv hdisj

/-- Evaluation of `prodMulEquivOfSupEqTopOfDisjoint` multiplies the two subgroup components in
`G`. -/
@[simp]
theorem prodMulEquivOfSupEqTopOfDisjoint_apply {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (x : A × B) :
    prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm x = (x.1 : G) * (x.2 : G) :=
  Subgroup.IsCentralProduct.internalDirectProductMulEquiv_apply _ hdisj x

/-- On an element of $A$, the inverse of `prodMulEquivOfSupEqTopOfDisjoint` places it in the
first coordinate. -/
@[simp]
theorem prodMulEquivOfSupEqTopOfDisjoint_symm_inl {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (a : A) :
    (prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm).symm (a : G) = (a, 1) := by
  apply (prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm).injective
  simp

/-- On an element of $B$, the inverse of `prodMulEquivOfSupEqTopOfDisjoint` places it in the
second coordinate. -/
@[simp]
theorem prodMulEquivOfSupEqTopOfDisjoint_symm_inr {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (b : B) :
    (prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm).symm (b : G) = (1, b) := by
  apply (prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm).injective
  simp

/-- If $G = A B$ for elementwise-commuting subgroups $A, B \le G$ with $A \sqcup B = \top$ and
$A \sqcap B = \bot$, then $\mathrm{Prob}_r(G) = \mathrm{Prob}_r(A)\,\mathrm{Prob}_r(B)$. -/
theorem rootProb_eq_mul_of_sup_eq_top_of_disjoint (r : ℕ) {G : Type*} [Group G]
    {A B : Subgroup G} (hsup : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    rootProb r G = rootProb r A * rootProb r B := by
  let e := prodMulEquivOfSupEqTopOfDisjoint hsup hdisj hcomm
  exact (rootProb_eq_of_mulEquiv e r).symm.trans (rootProb_prod r A B)

/-- If $G = A B$ for elementwise-commuting subgroups $A, B \le G$ whose $r$-th power sets are
subgroups $K_A, K_B \le G$, then
$\mathrm{Prob}_r(G) = \frac{|A \cap B|}{|K_A \cap K_B|}\,\mathrm{Prob}_r(A)\,\mathrm{Prob}_r(B)$. -/
theorem rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup (r : ℕ) {G : Type*} [Group G]
    [Finite G] {A B : Subgroup G} (hsup : A ⊔ B = ⊤) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    {KA KB : Subgroup G} (hKA : (KA : Set G) = A.subtype '' Monoid.powImage r A)
    (hKB : (KB : Set G) = B.subtype '' Monoid.powImage r B) :
    rootProb r G =
      (Nat.card ↥(A ⊓ B) : ℝ) / (Nat.card ↥(KA ⊓ KB) : ℝ) * (rootProb r A * rootProb r B) := by
  have hAB : A.IsCentralProduct B := isCentralProduct_of_sup_eq_top_commute hsup hcomm
  have hKA_le : KA ≤ A := fun x hx ↦ by
    have hx' : x ∈ A.subtype '' Monoid.powImage r A := hKA ▸ hx
    rcases hx' with ⟨a, _, rfl⟩
    exact a.2
  have hKB_le : KB ≤ B := fun y hy ↦ by
    have hy' : y ∈ B.subtype '' Monoid.powImage r B := hKB ▸ hy
    rcases hy' with ⟨b, _, rfl⟩
    exact b.2
  have hpowG : Monoid.powImage r G = ((KA ⊔ KB : Subgroup G) : Set G) := by
    ext z
    rw [Monoid.mem_powImage_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
      have hcz := (hcomm a ha b hb).mul_pow r
      have haK : a ^ r ∈ KA := by
        rw [← SetLike.mem_coe, hKA]
        exact ⟨⟨a, ha⟩ ^ r, Monoid.mem_powImage_iff.mpr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      have hbK : b ^ r ∈ KB := by
        rw [← SetLike.mem_coe, hKB]
        exact ⟨⟨b, hb⟩ ^ r, Monoid.mem_powImage_iff.mpr ⟨⟨b, hb⟩, rfl⟩, rfl⟩
      rw [← hab, hcz]
      exact Subgroup.mul_mem_sup haK hbK
    · intro hz
      have hz' : z ∈ (KA : Set G) * (KB : Set G) :=
        (hAB.coe_mul_eq_sup_of_le hKA_le hKB_le).symm ▸ SetLike.mem_coe.mpr hz
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp hz'
      have hx' : x ∈ A.subtype '' Monoid.powImage r A := hKA ▸ hx
      have hy' : y ∈ B.subtype '' Monoid.powImage r B := hKB ▸ hy
      rcases hx' with ⟨_, ⟨a, rfl⟩, rfl⟩
      rcases hy' with ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨(a : G) * (b : G), ?_⟩
      rw [(hcomm a.1 a.2 b.1 b.2).mul_pow]
      exact hxy
  have hcardG_mul : Nat.card A * Nat.card B = Nat.card G * Nat.card ↥(A ⊓ B) :=
    hAB.natCard_mul_inf.symm
  have hcardKA : Nat.card KA = Nat.card (Monoid.powImage r A) := by
    change Nat.card (KA : Set G) = Nat.card (Monoid.powImage r A)
    rw [hKA, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ A.subtype_injective,
      Nat.card_coe_set_eq]
  have hcardKB : Nat.card KB = Nat.card (Monoid.powImage r B) := by
    change Nat.card (KB : Set G) = Nat.card (Monoid.powImage r B)
    rw [hKB, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ B.subtype_injective,
      Nat.card_coe_set_eq]
  have hK_cp : (KA.subgroupOf (KA ⊔ KB)).IsCentralProduct (KB.subgroupOf (KA ⊔ KB)) := by
    rw [Subgroup.isCentralProduct_iff_sup_eq_top_and_commute]
    refine ⟨?_, fun x hx y hy ↦ Subtype.ext (hAB.commute (hKA_le hx) (hKB_le hy))⟩
    rw [Subgroup.eq_top_iff']
    intro x
    have hx : (x : G) ∈ (KA : Set G) * (KB : Set G) :=
      (hAB.coe_mul_eq_sup_of_le hKA_le hKB_le).symm ▸ SetLike.mem_coe.mpr x.2
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx
    have hx_eq : x = ⟨a, Subgroup.mem_sup_left ha⟩ * ⟨b, Subgroup.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [hx_eq]
    exact Subgroup.mul_mem_sup ha hb
  have hcardK_mul :
      Nat.card (Monoid.powImage r A) * Nat.card (Monoid.powImage r B) =
        Nat.card (Monoid.powImage r G) * Nat.card ↥(KA ⊓ KB) := by
    have h := hK_cp.natCard_mul_inf.symm
    have hKA_sub : Nat.card ↥(KA.subgroupOf (KA ⊔ KB)) = Nat.card KA :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : KA ≤ KA ⊔ KB)).toEquiv
    have hKB_sub : Nat.card ↥(KB.subgroupOf (KA ⊔ KB)) = Nat.card KB :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : KB ≤ KA ⊔ KB)).toEquiv
    have hinf_sub :
        Nat.card ↥(KA.subgroupOf (KA ⊔ KB) ⊓ KB.subgroupOf (KA ⊔ KB)) = Nat.card ↥(KA ⊓ KB) := by
      change Nat.card ↥((KA ⊓ KB).subgroupOf (KA ⊔ KB)) = _
      exact Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans le_sup_left)).toEquiv
    rw [hKA_sub, hKB_sub, hinf_sub, hcardKA, hcardKB] at h
    simpa [show Nat.card ↥(KA ⊔ KB) = Nat.card (Monoid.powImage r G) by
      change Nat.card ((KA ⊔ KB : Subgroup G) : Set G) = _
      rw [hpowG]] using h
  have hG_pos : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hA_pos : (Nat.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hB_pos : (Nat.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hKK_pos : (Nat.card ↥(KA ⊓ KB) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h1R :
      (Nat.card A : ℝ) * (Nat.card B : ℝ) = (Nat.card G : ℝ) * (Nat.card ↥(A ⊓ B) : ℝ) := by
    exact_mod_cast hcardG_mul
  have h2R :
      (Nat.card (Monoid.powImage r A) : ℝ) * (Nat.card (Monoid.powImage r B) : ℝ) =
        (Nat.card (Monoid.powImage r G) : ℝ) * (Nat.card ↥(KA ⊓ KB) : ℝ) := by
    exact_mod_cast hcardK_mul
  rw [rootProb_def, rootProb_def, rootProb_def, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff hG_pos (mul_ne_zero hKK_pos (mul_ne_zero hA_pos hB_pos))]
  calc
    (Nat.card (Monoid.powImage r G) : ℝ) *
        ((Nat.card ↥(KA ⊓ KB) : ℝ) * ((Nat.card A : ℝ) * (Nat.card B : ℝ)))
      = ((Nat.card (Monoid.powImage r G) : ℝ) * (Nat.card ↥(KA ⊓ KB) : ℝ)) *
          ((Nat.card A : ℝ) * (Nat.card B : ℝ)) := by ring
    _ = ((Nat.card (Monoid.powImage r A) : ℝ) * (Nat.card (Monoid.powImage r B) : ℝ)) *
          ((Nat.card G : ℝ) * (Nat.card ↥(A ⊓ B) : ℝ)) := by rw [h2R, h1R]
    _ = (Nat.card ↥(A ⊓ B) : ℝ) *
          ((Nat.card (Monoid.powImage r A) : ℝ) * (Nat.card (Monoid.powImage r B) : ℝ)) *
          (Nat.card G : ℝ) := by ring

/-- Specialization of `rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup` when $A$ and $B$
are abelian (`[IsMulCommutative A]`, `[IsMulCommutative B]`). -/
theorem rootProb_eq_of_sup_eq_top_of_isMulCommutative (r : ℕ) {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [IsMulCommutative A] [IsMulCommutative B] (hsup : A ⊔ B = ⊤)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    rootProb r G =
      (Nat.card ↥(A ⊓ B) : ℝ) /
        (Nat.card ↥((A.subtype '' Monoid.powImage r A) ∩
          (B.subtype '' Monoid.powImage r B)) : ℝ) *
        (rootProb r A * rootProb r B) := by
  let KA : Subgroup G := (powSubgroup r A).map A.subtype
  let KB : Subgroup G := (powSubgroup r B).map B.subtype
  have hKA : (KA : Set G) = A.subtype '' Monoid.powImage r A := by
    change ((powSubgroup r A).map A.subtype : Set G) = _
    rw [Subgroup.coe_map, ← coe_powSubgroup]
  have hKB : (KB : Set G) = B.subtype '' Monoid.powImage r B := by
    change ((powSubgroup r B).map B.subtype : Set G) = _
    rw [Subgroup.coe_map, ← coe_powSubgroup]
  have hinf :
      Nat.card ↥(KA ⊓ KB) =
        Nat.card ↥((A.subtype '' Monoid.powImage r A) ∩ (B.subtype '' Monoid.powImage r B)) := by
    change Nat.card ((KA ⊓ KB : Subgroup G) : Set G) = _
    rw [Subgroup.coe_inf, hKA, hKB]
  rw [rootProb_eq_of_sup_eq_top_of_powImage_eq_subgroup r hsup hcomm hKA hKB, hinf]

/-! ### 5. Quotients, Subgroups, and Hall $p'$-Lower Bounds -/

/-- Any surjective homomorphism $f : G \twoheadrightarrow H$ from a finite group satisfies
$\mathrm{Prob}_r(G) \le \mathrm{Prob}_r(H)$. -/
theorem rootProb_le_of_surjective (r : ℕ) {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) :
    rootProb r G ≤ rootProb r H := by
  have _ : Finite H := Finite.of_surjective f hf
  let s : H → G := Function.surjInv hf
  have hs : ∀ y : H, f (s y) = y := Function.surjInv_eq hf
  have hfib : ∀ S : Set H, Nat.card ↥(f ⁻¹' S) = Nat.card S * Nat.card f.ker := by
    intro S
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨⟨f g, hg⟩, ⟨(s (f g))⁻¹ * g, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
        invFun := fun ⟨⟨y, hy⟩, ⟨k, hk⟩⟩ ↦ ⟨s y * k, by
          rw [Set.mem_preimage, map_mul, hs, MonoidHom.mem_ker.mp hk, mul_one]
          exact hy⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left (s (f g)) g)
        right_inv := fun ⟨⟨y, _⟩, ⟨k, hk⟩⟩ ↦ by
          have hf_eq : f (s y * k) = y := by rw [map_mul, hs, MonoidHom.mem_ker.mp hk, mul_one]
          refine Prod.ext (Subtype.ext hf_eq) (Subtype.ext ?_)
          simp [hf_eq] }
  have hcardG : Nat.card G = Nat.card H * Nat.card f.ker := by
    have h := hfib Set.univ
    rw [Set.preimage_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_coe_set_eq,
      Set.ncard_univ] at h
    exact h
  have hsub : Monoid.powImage r G ⊆ f ⁻¹' Monoid.powImage r H := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x r).symm⟩
  have hle : Nat.card (Monoid.powImage r G) ≤ Nat.card (Monoid.powImage r H) * Nat.card f.ker := by
    rw [← hfib (Monoid.powImage r H), Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hposG : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hposH : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hposK : (0 : ℝ) < (Nat.card f.ker : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcardG_R : (Nat.card G : ℝ) = (Nat.card H : ℝ) * (Nat.card f.ker : ℝ) := by
    exact_mod_cast hcardG
  have hle_R : (Nat.card (Monoid.powImage r G) : ℝ) ≤
      (Nat.card (Monoid.powImage r H) : ℝ) * (Nat.card f.ker : ℝ) := by
    exact_mod_cast hle
  rw [rootProb_def, rootProb_def, div_le_div_iff₀ hposG hposH]
  calc
    (Nat.card (Monoid.powImage r G) : ℝ) * (Nat.card H : ℝ)
      ≤ ((Nat.card (Monoid.powImage r H) : ℝ) * (Nat.card f.ker : ℝ)) * (Nat.card H : ℝ) :=
        mul_le_mul_of_nonneg_right hle_R hposH.le
    _ = (Nat.card (Monoid.powImage r H) : ℝ) * (Nat.card G : ℝ) := by
        rw [hcardG_R]; ring

/-- For any normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$\mathrm{Prob}_r(G) \le \mathrm{Prob}_r(G / N)$. -/
theorem rootProb_le_rootProb_quotient (r : ℕ) {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    rootProb r G ≤ rootProb r (G ⧸ N) :=
  rootProb_le_of_surjective r (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- For any subgroup $H \le G$ of a finite group $G$,
$[G : H]^{-1}\,\mathrm{Prob}_r(H) \le \mathrm{Prob}_r(G)$. -/
theorem inv_index_mul_rootProb_le_rootProb (r : ℕ) {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    (H.index : ℝ)⁻¹ * rootProb r H ≤ rootProb r G := by
  let ι : Monoid.powImage r H → Monoid.powImage r G :=
    fun a ↦ ⟨a.1.1, by
      obtain ⟨x, hx⟩ := Monoid.mem_powImage_iff.mp a.2
      exact Monoid.mem_powImage_iff.mpr ⟨x.1, congrArg Subtype.val hx⟩⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : Monoid.powImage r G ↦ z.1) h))
  have hcard_le : Nat.card (Monoid.powImage r H) ≤ Nat.card (Monoid.powImage r G) :=
    Nat.card_le_card_of_injective ι hι_inj
  have hposG : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hposH : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hposI : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.index_ne_zero_of_finite
  have hmulR : (Nat.card H : ℝ) * (H.index : ℝ) = (Nat.card G : ℝ) := by
    exact_mod_cast H.card_mul_index
  have hcard_le_R :
      (Nat.card (Monoid.powImage r H) : ℝ) ≤ (Nat.card (Monoid.powImage r G) : ℝ) := by
    exact_mod_cast hcard_le
  rw [rootProb_def, rootProb_def]
  calc
    (H.index : ℝ)⁻¹ * ((Nat.card (Monoid.powImage r H) : ℝ) / (Nat.card H : ℝ))
      = (Nat.card (Monoid.powImage r H) : ℝ) / ((Nat.card H : ℝ) * (H.index : ℝ)) := by
          field_simp [hposH, hposI]
    _ = (Nat.card (Monoid.powImage r H) : ℝ) / (Nat.card G : ℝ) := by rw [hmulR]
    _ ≤ (Nat.card (Monoid.powImage r G) : ℝ) / (Nat.card G : ℝ) :=
          div_le_div_of_nonneg_right hcard_le_R hposG.le

/-- For any subgroup $H \le G$ of a finite group $G$,
$|G|^{-1}\,\mathrm{Prob}_r(H) \le \mathrm{Prob}_r(G)$. -/
theorem inv_natCard_mul_rootProb_le_rootProb (r : ℕ) {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    (Nat.card G : ℝ)⁻¹ * rootProb r H ≤ rootProb r G := by
  have hle_idx : H.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos H.index_dvd_card
  have hposI : (0 : ℝ) < (H.index : ℝ) := Nat.cast_pos.mpr H.index_pos
  have hinv_le : (Nat.card G : ℝ)⁻¹ ≤ (H.index : ℝ)⁻¹ :=
    inv_anti₀ hposI (by exact_mod_cast hle_idx)
  have hprob_nonneg : 0 ≤ rootProb r H := (rootProb_pos r H).le
  exact (mul_le_mul_of_nonneg_right hinv_le hprob_nonneg).trans
    (inv_index_mul_rootProb_le_rootProb r H)

/-- For a finite solvable group $G$, a prime $p$, and a Sylow $p$-subgroup $P$ of $G$,
$|P|^{-1} \le \mathrm{Prob}_p(G)$. -/
theorem inv_natCard_sylow_le_rootProb {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    (Nat.card P : ℝ)⁻¹ ≤ rootProb p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) {q : ℕ | q ≠ p}
  have hp_ndvd_H : ¬ p ∣ Nat.card H := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) p hp hdvd rfl
  have hcop : p.Coprime (Nat.card H) := hp.coprime_iff_not_dvd.mpr hp_ndvd_H
  have hprobH : rootProb p H = 1 :=
    (rootProb_eq_one_iff_coprime p H).mpr hcop
  have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have hcop_PH : (Nat.card P).Coprime (Nat.card H) := by
    rw [hP_card]
    exact hcop.pow_left _
  have hP_dvd_idx : Nat.card P ∣ H.index := by
    have hP_dvd_G : Nat.card P ∣ Nat.card G := (P : Subgroup G).card_subgroup_dvd_card
    rw [← H.card_mul_index] at hP_dvd_G
    exact hcop_PH.dvd_of_dvd_mul_left hP_dvd_G
  have hidx_dvd_P : H.index ∣ Nat.card P := by
    have hidx_ne : H.index ≠ 0 := H.index_ne_zero_of_finite
    have hidx_pf : H.index.primeFactors ⊆ {p} := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ H.index := Nat.dvd_of_mem_primeFactors hq
      rw [Finset.mem_singleton]
      by_contra hqp
      exact hH.not_dvd_index hq_prime hqp hq_dvd
    rcases Finset.subset_singleton_iff.mp hidx_pf with hemp | hsing
    · have hidx1 : H.index = 1 := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hidx_ne]
        rw [hemp, Finset.prod_empty]
      rw [hidx1]
      exact one_dvd _
    · have hidx_eq : H.index = p ^ H.index.factorization p := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hidx_ne]
        rw [hsing, Finset.prod_singleton]
      have hidx_dvd_G : H.index ∣ Nat.card G := H.index_dvd_card
      have hpow_le : H.index.factorization p ≤ (Nat.card G).factorization p :=
        (Nat.factorization_le_iff_dvd hidx_ne Nat.card_pos.ne').mpr hidx_dvd_G p
      rw [hidx_eq, hP_card]
      exact pow_dvd_pow p hpow_le
  have hidx_eq_P : H.index = Nat.card P := Nat.dvd_antisymm hidx_dvd_P hP_dvd_idx
  have hle := inv_index_mul_rootProb_le_rootProb p H
  rw [hidx_eq_P, hprobH, mul_one] at hle
  exact hle

end Papers.arxiv_1008_2055
