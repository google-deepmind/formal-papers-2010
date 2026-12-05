module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, and Farshid Saeedi, "Elements with
r-th roots in finite groups", arXiv:1008.2055, https://arxiv.org/abs/1008.2055. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1008_2055.Basic

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Papers.arxiv_1008_2055.Density
import Papers.arxiv_1008_2055.PSLTwo

/-!
# Counterexamples for Source Discrepancies (`arXiv:1008.2055v1`)

This module supplies compiling counterexamples on canonical Mathlib groups and fields for each
discrepancy identified in E. Khamseh, M. R. R. Moghaddam, F. G. Russo, and F. Saeedi,
*Elements with $r$--th roots in finite groups* (`arXiv:1008.2055v1`):

1. **Abelian prime-exponent root probabilities (Remark 2.1(ii) & Proposition 2.2(ii))**:
   - Any nontrivial finite abelian group $G$ of order coprime to $r$ satisfies
     $\mathrm{Prob}_r(G) = 1 = r^{-0} \notin \{r^{-k} \mid k \ge 1\}$
     (`rootProb_two_multiplicative_zmod_three`,
     `exists_commGroup_rootProb_notMem_posPow`, `abelianRootProbSet_ne_posPow`).
2. **Commuting-subgroup products (Proposition 2.7)**:
   - In $G = \mathrm{Multiplicative}(\mathrm{ZMod}\;4 \times \mathrm{ZMod}\;2)$, proper nontrivial
     subgroups $A, B \le G$ with $A \sqcup B = \top$ and $[A, B] = 1$ satisfy
     $\mathrm{Prob}_2(G) = 1/4 \ne 1/8 = |A^2 \cap B^2|^{-1} \mathrm{Prob}_2(A)\mathrm{Prob}_2(B)$
     (`not_rootProb_eq_inv_card_powInter_abelian_witness`), showing the missing numerator
     factor $|A \cap B| = 2$.
   - In the order-$24$ non-abelian central product
     $(\mathrm{ZMod}\;3 \times \mathrm{ZMod}\;4) \rtimes (\mathrm{ZMod}\;2)$ with
     $A \simeq \mathrm{Dic}_3$ and $B \simeq C_4$, $A^2$ is not a subgroup of $G$ and both the
     literal formula ($1/4 \ne 1/12$) and the $|A \cap B|$-adjusted formula ($1/4 \ne 1/6$) fail
     (`zmodTwoNegFstAction`, `not_rootProb_eq_powInter_nonabelian_witness`).
3. **Mod-$4$ condition in $\mathrm{PSL}(2, q)$ (Corollary 3.2)**:
   - Under $|K| \equiv 1 \pmod 4$ and $r = (|K| - 1)/2$ prime, the realized set of primes
     `pslTwoModFourPrimeSet` equals $\{2\}$ (`pslTwoModFourPrimeSet_eq_singleton_two`), so
     `Filter.atTop ⊓ Filter.principal pslTwoModFourPrimeSet = ⊥` and any `atTop` limit holds
     vacuously.
4. **Fixed-group near-$1$ bound (Corollary 3.4)**:
   - Without $|R|^{-1} < \varepsilon$, the fixed-group inequality
     $1 - \varepsilon < \mathrm{Prob}_p(S)$ fails for $\mathrm{AGL}_1(\mathbb{F}_p)$
     (`not_one_sub_lt_rootProb_of_sylow_witness`) and for the non-solvable simple group
     $\mathrm{PSL}(2, \mathbb{F}_5) \simeq A_5$
     (`not_one_sub_lt_rootProb_psl_two_zmod_five`).
5. **Proof of Theorem 3.5**:
   - For every prime $r \ge 3$, $r^{-1} \in [r^{-1}, 1)$ lies outside
     $\bigcup_{n \ge 1} [(r^n - 1)/r^n, (r^{n+1} - 1)/r^{n+1}]$
     (`inv_prime_mem_Ico_notMem_iUnion_Icc`, `one_third_notMem_iUnion_Icc`).
   - Taking fixed copies $G_k \simeq H$ gives products with $\mathrm{Prob}_r(G^{(i)}) \to 0$,
     not to $x > 0$ (`tendsto_fixed_factor_prod_zero`, `not_tendsto_fixed_factor_prod_pos`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1008_2055`:

* `rootProb_two_multiplicative_zmod_three`, `exists_commGroup_rootProb_notMem_posPow`,
  `abelianRootProbSet_ne_posPow`.
* `not_rootProb_eq_inv_card_powInter_abelian_witness`, `zmodTwoNegFstAction`,
  `zmodTwoNegFstAction_def`, `zmodTwoNegFstAction_apply`,
  `not_rootProb_eq_powInter_nonabelian_witness`.
* `pslTwoModFourPrimeSet`, `pslTwoModFourPrimeSet_def`, `mem_pslTwoModFourPrimeSet_iff`,
  `pslTwoModFourPrimeSet_eq_singleton_two`, `not_infinite_pslTwoModFourPrimeSet`,
  `atTop_inf_principal_pslTwoModFourPrimeSet_eq_bot`,
  `tendsto_atTop_inf_principal_pslTwoModFourPrimeSet`.
* `not_one_sub_lt_rootProb_of_sylow_witness`, `not_one_sub_lt_rootProb_psl_two_zmod_five`.
* `inv_prime_mem_Ico_notMem_iUnion_Icc`, `one_third_notMem_iUnion_Icc`,
  `tendsto_fixed_factor_prod_zero`, `not_tendsto_fixed_factor_prod_pos`.

## Source correspondence

* `main.tex` (`arXiv:1008.2055v1`):
  * Remark 2.1(ii) & Proposition 2.2(ii):
    `rootProb_two_multiplicative_zmod_three`, `exists_commGroup_rootProb_notMem_posPow`,
    `abelianRootProbSet_ne_posPow`.
  * Proposition 2.7: `not_rootProb_eq_inv_card_powInter_abelian_witness`,
    `not_rootProb_eq_powInter_nonabelian_witness`.
  * Corollary 3.2: `pslTwoModFourPrimeSet_eq_singleton_two`,
    `not_infinite_pslTwoModFourPrimeSet`, `atTop_inf_principal_pslTwoModFourPrimeSet_eq_bot`,
    `tendsto_atTop_inf_principal_pslTwoModFourPrimeSet`.
  * Corollary 3.4: `not_one_sub_lt_rootProb_of_sylow_witness`,
    `not_one_sub_lt_rootProb_psl_two_zmod_five`.
  * Proof of Theorem 3.5: `inv_prime_mem_Ico_notMem_iUnion_Icc`,
    `one_third_notMem_iUnion_Icc`, `tendsto_fixed_factor_prod_zero`,
    `not_tendsto_fixed_factor_prod_pos`.

## Formalization notes

Documents and witnesses the five statement and proof discrepancies listed above on genuine finite
groups and finite fields satisfying all standing assumptions of `arXiv:1008.2055v1`. See
`Papers/arxiv_1008_2055/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1008_2055

open scoped IsMulCommutative MatrixGroups

/-! ### 1. Abelian Prime-Exponent Root Probabilities (Remark 2.1 and Proposition 2.2) -/

private lemma one_notMem_posPow_of_prime {r : ℕ} (hr : r.Prime) :
    (1 : ℝ) ∉ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((r : ℝ) ^ k)⁻¹} := by
  rintro ⟨k, hk, h⟩
  have hrR : (1 : ℝ) < (r : ℝ) := Nat.one_lt_cast.mpr hr.one_lt
  have hpow : (1 : ℝ) < (r : ℝ) ^ k := one_lt_pow₀ hrR (by omega)
  have hlt : ((r : ℝ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  linarith

/-- Concrete counterexample at $r = 2$: `Multiplicative (ZMod 3)` is a nontrivial finite abelian
group with $2$-nd root probability $1$, which does not belong to $\{2^{-k} \mid k \ge 1\}$. -/
theorem rootProb_two_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      Finite (Multiplicative (ZMod 3)) ∧
      rootProb 2 (Multiplicative (ZMod 3)) = 1 ∧
      (1 : ℝ) ∉ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((2 : ℝ) ^ k)⁻¹} := by
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ by
      have h1 : (1 : ZMod 3) = 0 := Multiplicative.ofAdd.injective h
      exact one_ne_zero h1⟩⟩
  have hfin : Finite (Multiplicative (ZMod 3)) := inferInstance
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hprob : rootProb 2 (Multiplicative (ZMod 3)) = 1 := by
    rw [rootProb_eq_one_iff_coprime, hcard]
    decide
  exact ⟨hnt, hfin, hprob, one_notMem_posPow_of_prime Nat.prime_two⟩

/-- For every prime $r$, there exists a nontrivial finite abelian group $G$ whose $r$-th root
probability equals $1$ and therefore lies outside $\{r^{-k} \mid k \ge 1\}$. -/
theorem exists_commGroup_rootProb_notMem_posPow {r : ℕ} (hr : r.Prime) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (_ : Nontrivial G),
      rootProb r G = 1 ∧ rootProb r G ∉ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((r : ℝ) ^ k)⁻¹} := by
  obtain ⟨q, hlt, hq⟩ := Nat.exists_infinite_primes (r + 1)
  have : Fact q.Prime := ⟨hq⟩
  have hnt : Nontrivial (Multiplicative (ZMod q)) :=
    ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)⟩⟩
  have hcop : r.Coprime q := (Nat.coprime_primes hr hq).mpr (by omega)
  have hcard : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hprob : rootProb r (Multiplicative (ZMod q)) = 1 := by
    rw [rootProb_eq_one_iff_coprime, hcard]
    exact hcop
  refine ⟨Multiplicative (ZMod q), inferInstance, inferInstance, hnt, hprob, ?_⟩
  rw [hprob]
  exact one_notMem_posPow_of_prime hr

/-- For every prime $r$, the realized set `abelianRootProbSet r` strictly contains
$\{r^{-k} \mid k \ge 1\}$ (since $1 = r^{-0}$ is realized). -/
theorem abelianRootProbSet_ne_posPow {r : ℕ} (hr : r.Prime) :
    abelianRootProbSet r ≠ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = ((r : ℝ) ^ k)⁻¹} := by
  obtain ⟨G, hComm, hFin, hNt, _, hnot⟩ := exists_commGroup_rootProb_notMem_posPow hr
  intro heq
  have hmem : rootProb r G ∈ abelianRootProbSet r := ⟨G, hComm, hFin, hNt, rfl⟩
  rw [heq] at hmem
  exact hnot hmem

/-! ### 2. Commuting-Subgroup Product Counterexamples -/

private lemma zmod4_cases (b : ZMod 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma cast42_val_eq (b : ZMod 4) (t : ZMod 2) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = t) ↔ b.val % 2 = t.val := by
  rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
    rcases zmod2_eq_zero_or_one t with rfl | rfl <;> decide

private lemma zmod4_two_mul_cases (b : ZMod 4) : 2 * b = 0 ∨ 2 * b = 2 := by
  rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

private lemma zmod4_mod_two_zero_iff (b : ZMod 4) : b.val % 2 = 0 ↔ b = 0 ∨ b = 2 := by
  rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

private lemma zmod4_mod_two_one_iff (b : ZMod 4) : b.val % 2 = 1 ↔ b = 1 ∨ b = 3 := by
  rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

private lemma zmod3_two_mul_two (a : ZMod 3) : (2 : ZMod 3) * (2 * a) = a := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide

private lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> decide

/-- Abelian proper-subgroup counterexample on `Multiplicative (ZMod 4 × ZMod 2)`: proper
nontrivial commuting subgroups $A, B$ generate the whole group with $\mathrm{Prob}_2(G) = 1/4$,
while $|A^2 \cap B^2|^{-1} \mathrm{Prob}_2(A) \mathrm{Prob}_2(B) = 1/8$. -/
theorem not_rootProb_eq_inv_card_powInter_abelian_witness :
    let G := Multiplicative (ZMod 4 × ZMod 2)
    ∃ A B : Subgroup G,
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, Commute a b) ∧
      rootProb 2 G = 1 / 4 ∧
      (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
        (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ *
        (rootProb 2 A * rootProb 2 B) = 1 / 8 ∧
      rootProb 2 G ≠
        (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
          (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ *
          (rootProb 2 A * rootProb 2 B) := by
  dsimp only
  let cast42 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let φA : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.toAdd.2
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φB : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (cast42 g.toAdd.1 - g.toAdd.2)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        change cast42 (x.toAdd.1 + y.toAdd.1) - (x.toAdd.2 + y.toAdd.2) =
          (cast42 x.toAdd.1 - x.toAdd.2) + (cast42 y.toAdd.1 - y.toAdd.2)
        rw [map_add]
        abel }
  let A : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) := φA.ker
  let B : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) := φB.ker
  have hmemA : ∀ g : Multiplicative (ZMod 4 × ZMod 2), g ∈ A ↔ g.toAdd.2 = 0 := fun g ↦ by
    change Multiplicative.ofAdd g.toAdd.2 = 1 ↔ g.toAdd.2 = 0
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  have hmemB : ∀ g : Multiplicative (ZMod 4 × ZMod 2), g ∈ B ↔ cast42 g.toAdd.1 = g.toAdd.2 :=
    fun g ↦ by
      change Multiplicative.ofAdd (cast42 g.toAdd.1 - g.toAdd.2) = 1 ↔ _
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, sub_eq_zero]
  have hAneTop : A ≠ ⊤ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2)) ∈ A := by
      rw [h]; exact Subgroup.mem_top _
    exact one_ne_zero ((hmemA _).mp hmem)
  have hBneTop : B ≠ ⊤ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) ∈ B := by
      rw [h]; exact Subgroup.mem_top _
    have hc := (hmemB _).mp hmem
    simp [cast42] at hc
  have hAneBot : A ≠ ⊥ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)) ∈ A := (hmemA _).mpr rfl
    rw [h, Subgroup.mem_bot] at hmem
    have h1 : (1 : ZMod 4) = 0 := congrArg Prod.fst (Multiplicative.ofAdd.injective hmem)
    exact absurd h1 (by decide)
  have hBneBot : B ≠ ⊥ := fun h ↦ by
    have hmem : Multiplicative.ofAdd ((1 : ZMod 4), (1 : ZMod 2)) ∈ B := (hmemB _).mpr (by decide)
    rw [h, Subgroup.mem_bot] at hmem
    have h1 : (1 : ZMod 4) = 0 := congrArg Prod.fst (Multiplicative.ofAdd.injective hmem)
    exact absurd h1 (by decide)
  have hsup : A ⊔ B = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    let a : ZMod 4 := g.toAdd.1
    let b : ZMod 2 := g.toAdd.2
    have hg_eq : g = Multiplicative.ofAdd (a - (b.val : ZMod 4), (0 : ZMod 2)) *
        Multiplicative.ofAdd ((b.val : ZMod 4), b) := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [a, b]
    rw [hg_eq]
    refine Subgroup.mul_mem_sup ((hmemA _).mpr rfl) ((hmemB _).mpr ?_)
    change cast42 (b.val : ZMod 4) = b
    rcases zmod2_eq_zero_or_one b with hb | hb <;> rw [hb] <;> decide
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a _ b _ ↦ Commute.all a b
  have hpowG : Monoid.powImage 2 (Multiplicative (ZMod 4 × ZMod 2)) =
      {Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)),
       Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))} := by
    ext x
    rw [Monoid.mem_powImage_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      have hsq : y ^ 2 = Multiplicative.ofAdd (2 * y.toAdd.1, 2 * y.toAdd.2) := by
        apply Multiplicative.toAdd.injective
        ext <;> simp [sq, two_mul]
      rw [hsq]
      have hy2 : 2 * y.toAdd.2 = 0 := by
        rw [two_mul]
        exact zmod2_add_self y.toAdd.2
      rcases zmod4_two_mul_cases y.toAdd.1 with ha0 | ha2
      · left; apply Multiplicative.toAdd.injective; ext <;> simp [ha0, hy2]
      · right; apply Multiplicative.toAdd.injective; ext <;> simp [ha2, hy2]
    · rintro (rfl | rfl)
      · exact ⟨1, one_pow 2⟩
      · refine ⟨Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)), ?_⟩
        apply Multiplicative.toAdd.injective
        rw [sq, toAdd_mul]
        ext <;> decide
  have hne02 : Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)) ≠
      Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) := by
    intro h
    exact absurd (congrArg Prod.fst (Multiplicative.ofAdd.injective h)) (by decide)
  have hcardG : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hcardPowG : Nat.card (Monoid.powImage 2 (Multiplicative (ZMod 4 × ZMod 2))) = 2 := by
    rw [hpowG, Nat.card_coe_set_eq, Set.ncard_pair hne02]
  have hprobG : rootProb 2 (Multiplicative (ZMod 4 × ZMod 2)) = 1 / 4 := by
    rw [rootProb_def, hcardPowG, hcardG]
    norm_num
  have eA : A ≃ ZMod 4 :=
    { toFun := fun a ↦ a.1.toAdd.1
      invFun := fun z ↦ ⟨Multiplicative.ofAdd (z, 0), (hmemA _).mpr rfl⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by
        ext
        · simp
        · exact ((hmemA g).mp hg).symm
      right_inv := fun z ↦ by simp }
  have eB : B ≃ ZMod 4 :=
    { toFun := fun b ↦ b.1.toAdd.1
      invFun := fun z ↦ ⟨Multiplicative.ofAdd (z, cast42 z), (hmemB _).mpr (by simp)⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by
        ext
        · simp
        · exact (hmemB g).mp hg
      right_inv := fun z ↦ by simp }
  have hcardA : Nat.card A = 4 := by rw [Nat.card_congr eA, Nat.card_zmod]
  have hcardB : Nat.card B = 4 := by rw [Nat.card_congr eB, Nat.card_zmod]
  have himgA : A.subtype '' Monoid.powImage 2 A =
      {Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)),
       Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))} := by
    ext x
    simp only [Set.mem_image, Monoid.mem_powImage_iff, Subgroup.coe_subtype,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨y, rfl⟩, rfl⟩
      have hy : ((y ^ 2 : A) : Multiplicative (ZMod 4 × ZMod 2)) =
          (y : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 := rfl
      rw [hy]
      have hmem : (y : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 ∈
          Monoid.powImage 2 (Multiplicative (ZMod 4 × ZMod 2)) := ⟨y, rfl⟩
      rwa [hpowG, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨1, one_pow 2⟩, rfl⟩
      · refine ⟨⟨Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)), (hmemA _).mpr rfl⟩,
          ⟨⟨Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)), (hmemA _).mpr rfl⟩, ?_⟩, rfl⟩
        apply Subtype.ext
        rw [Subgroup.coe_pow]
        apply Multiplicative.toAdd.injective
        rw [sq, toAdd_mul]
        simp only [toAdd_ofAdd]
        ext <;> decide
  have himgB : B.subtype '' Monoid.powImage 2 B =
      {Multiplicative.ofAdd ((0 : ZMod 4), (0 : ZMod 2)),
       Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))} := by
    ext x
    simp only [Set.mem_image, Monoid.mem_powImage_iff, Subgroup.coe_subtype,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, ⟨y, rfl⟩, rfl⟩
      have hy : ((y ^ 2 : B) : Multiplicative (ZMod 4 × ZMod 2)) =
          (y : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 := rfl
      rw [hy]
      have hmem : (y : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 ∈
          Monoid.powImage 2 (Multiplicative (ZMod 4 × ZMod 2)) := ⟨y, rfl⟩
      rwa [hpowG, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨1, one_pow 2⟩, rfl⟩
      · refine ⟨⟨Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)), (hmemB _).mpr (by decide)⟩,
          ⟨⟨Multiplicative.ofAdd ((1 : ZMod 4), (1 : ZMod 2)), (hmemB _).mpr (by decide)⟩, ?_⟩,
          rfl⟩
        apply Subtype.ext
        rw [Subgroup.coe_pow]
        apply Multiplicative.toAdd.injective
        rw [sq, toAdd_mul]
        simp only [toAdd_ofAdd]
        ext <;> decide
  have hcardPowA : Nat.card (Monoid.powImage 2 A) = 2 := by
    rw [Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective (Monoid.powImage 2 A) A.subtype_injective,
      himgA, Set.ncard_pair hne02]
  have hcardPowB : Nat.card (Monoid.powImage 2 B) = 2 := by
    rw [Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective (Monoid.powImage 2 B) B.subtype_injective,
      himgB, Set.ncard_pair hne02]
  have hprobA : rootProb 2 A = 1 / 2 := by
    rw [rootProb_def, hcardPowA, hcardA]
    norm_num
  have hprobB : rootProb 2 B = 1 / 2 := by
    rw [rootProb_def, hcardPowB, hcardB]
    norm_num
  have hcardInter : Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
      (B.subtype '' Monoid.powImage 2 B)) = 2 := by
    rw [himgA, himgB, Set.inter_self, Nat.card_coe_set_eq, Set.ncard_pair hne02]
  have hrhs : (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
      (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ * (rootProb 2 A * rootProb 2 B) = 1 / 8 := by
    rw [hcardInter, hprobA, hprobB]
    norm_num
  refine ⟨A, B, hAneTop, hBneTop, hAneBot, hBneBot, hsup, hcomm, hprobG, hrhs, ?_⟩
  rw [hprobG, hrhs]
  norm_num

private lemma neg_one_pow_zmodTwo_add (t₁ t₂ : ZMod 2) :
    (-1 : ZMod 3) ^ (t₁ + t₂).val = (-1 : ZMod 3) ^ t₁.val * (-1 : ZMod 3) ^ t₂.val := by
  rcases zmod2_eq_zero_or_one t₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one t₂ with rfl | rfl <;> decide

private lemma neg_one_pow_zmodTwo_sq (t : ZMod 2) :
    (-1 : ZMod 3) ^ t.val * (-1 : ZMod 3) ^ t.val = 1 := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl <;> decide

/-- The inversion action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 3 × ZMod 4)`, where
`Multiplicative.ofAdd t` sends `(a, b)` to `(((-1 : ℤ) ^ t.val : ZMod 3) * a, b)`. -/
def zmodTwoNegFstAction :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3 × ZMod 4)) where
  toFun t :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (((-1 : ℤ) ^ t.toAdd.val : ZMod 3) * x.toAdd.1, x.toAdd.2)
      invFun := fun x ↦
        Multiplicative.ofAdd (((-1 : ℤ) ^ t.toAdd.val : ZMod 3) * x.toAdd.1, x.toAdd.2)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        ext
        · simp only [toAdd_ofAdd, Int.cast_neg, Int.cast_one, ← mul_assoc]
          rw [neg_one_pow_zmodTwo_sq, one_mul]
        · rfl
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        ext
        · simp only [toAdd_ofAdd, Int.cast_neg, Int.cast_one, ← mul_assoc]
          rw [neg_one_pow_zmodTwo_sq, one_mul]
        · rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        ext
        · simp [mul_add]
        · rfl }
  map_one' := by
    ext x
    · simp
    · rfl
  map_mul' t₁ t₂ := by
    ext x
    · change ((-1 : ℤ) ^ (t₁.toAdd + t₂.toAdd).val : ZMod 3) * x.toAdd.1 =
        ((-1 : ℤ) ^ t₁.toAdd.val : ZMod 3) * (((-1 : ℤ) ^ t₂.toAdd.val : ZMod 3) * x.toAdd.1)
      simp only [Int.cast_neg, Int.cast_one]
      rw [neg_one_pow_zmodTwo_add, mul_assoc]
    · rfl

/-- Definitional expansion of `zmodTwoNegFstAction`. -/
theorem zmodTwoNegFstAction_def (t : Multiplicative (ZMod 2))
    (x : Multiplicative (ZMod 3 × ZMod 4)) :
    zmodTwoNegFstAction t x =
      Multiplicative.ofAdd (((-1 : ℤ) ^ t.toAdd.val : ZMod 3) * x.toAdd.1, x.toAdd.2) := by
  dsimp only [zmodTwoNegFstAction]
  rfl

/-- Evaluation of `zmodTwoNegFstAction` on additive coordinates. -/
@[simp, grind =]
theorem zmodTwoNegFstAction_apply (t : Multiplicative (ZMod 2))
    (x : Multiplicative (ZMod 3 × ZMod 4)) :
    zmodTwoNegFstAction t x =
      Multiplicative.ofAdd (((-1 : ℤ) ^ t.toAdd.val : ZMod 3) * x.toAdd.1, x.toAdd.2) := by
  dsimp only [zmodTwoNegFstAction]
  rfl

private abbrev dic3Semidirect : Type :=
  Multiplicative (ZMod 3 × ZMod 4) ⋊[zmodTwoNegFstAction] Multiplicative (ZMod 2)

/-- Non-abelian central-product counterexample on the order-$24$ semidirect product
`Multiplicative (ZMod 3 × ZMod 4) ⋊[zmodTwoNegFstAction] Multiplicative (ZMod 2)`:
with $A \simeq \mathrm{Dic}_3$ (order $12$, non-abelian) and $B \simeq C_4$ (order $4$, central),
$A^2$ is not a subgroup of $G$, and both the literal formula ($1/4 \ne 1/12$) and the
$|A \cap B|$-adjusted formula ($1/4 \ne 1/6$) fail. -/
theorem not_rootProb_eq_powInter_nonabelian_witness :
    let G := Multiplicative (ZMod 3 × ZMod 4) ⋊[zmodTwoNegFstAction] Multiplicative (ZMod 2)
    ∃ A B : Subgroup G,
      (∀ g : G, g ∈ A ↔ (g.left.toAdd.2).val % 2 = g.right.toAdd.val) ∧
      (∀ g : G, g ∈ B ↔ g.left.toAdd.1 = 0 ∧ g.right = 1) ∧
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ ¬ IsMulCommutative A ∧ A ⊔ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, Commute a b) ∧
      rootProb 2 G = 1 / 4 ∧
      rootProb 2 A = 1 / 3 ∧
      rootProb 2 B = 1 / 2 ∧
      Nat.card ↥(A ⊓ B) = 2 ∧
      Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
        (B.subtype '' Monoid.powImage 2 B)) = 2 ∧
      (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
        (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ *
        (rootProb 2 A * rootProb 2 B) = 1 / 12 ∧
      rootProb 2 G ≠
        (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
          (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ *
          (rootProb 2 A * rootProb 2 B) ∧
      (Nat.card ↥(A ⊓ B) : ℝ) /
        (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
          (B.subtype '' Monoid.powImage 2 B)) : ℝ) *
        (rootProb 2 A * rootProb 2 B) = 1 / 6 ∧
      rootProb 2 G ≠
        (Nat.card ↥(A ⊓ B) : ℝ) /
          (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
            (B.subtype '' Monoid.powImage 2 B)) : ℝ) *
          (rootProb 2 A * rootProb 2 B) ∧
      ¬ ∃ KA : Subgroup G, (KA : Set G) = A.subtype '' Monoid.powImage 2 A := by
  dsimp only
  let cast42 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let φA : dic3Semidirect →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (cast42 g.left.toAdd.2 - g.right.toAdd)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        change cast42 (x.left * zmodTwoNegFstAction x.right y.left).toAdd.2 -
            (x.right * y.right).toAdd =
          (cast42 x.left.toAdd.2 - x.right.toAdd) + (cast42 y.left.toAdd.2 - y.right.toAdd)
        rw [toAdd_mul, toAdd_mul, zmodTwoNegFstAction_apply, toAdd_ofAdd, Prod.snd_add, map_add]
        abel }
  let A : Subgroup dic3Semidirect := φA.ker
  have hmemA : ∀ g : dic3Semidirect, g ∈ A ↔ (g.left.toAdd.2).val % 2 = g.right.toAdd.val :=
    fun g ↦ by
      change Multiplicative.ofAdd (cast42 g.left.toAdd.2 - g.right.toAdd) = 1 ↔ _
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, sub_eq_zero]
      exact cast42_val_eq g.left.toAdd.2 g.right.toAdd
  let B : Subgroup dic3Semidirect :=
    { carrier := {g : dic3Semidirect | g.left.toAdd.1 = 0 ∧ g.right = 1}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} hx hy ↦ by
        refine ⟨?_, ?_⟩
        · simp [SemidirectProduct.mul_left, hx.1, hx.2, hy.1]
        · simp [SemidirectProduct.mul_right, hx.2, hy.2]
      inv_mem' := fun {x} hx ↦ by
        refine ⟨?_, ?_⟩
        · simp [SemidirectProduct.inv_left, hx.1, hx.2]
        · simp [SemidirectProduct.inv_right, hx.2] }
  have hmemB : ∀ g : dic3Semidirect, g ∈ B ↔ g.left.toAdd.1 = 0 ∧ g.right = 1 :=
    fun _ ↦ Iff.rfl
  have hAneTop : A ≠ ⊤ := fun h ↦ by
    have hmem : (⟨Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 4)), 1⟩ : dic3Semidirect) ∈ A := by
      rw [h]; exact Subgroup.mem_top _
    have hc := (hmemA _).mp hmem
    exact absurd hc (by decide)
  have hBneTop : B ≠ ⊤ := fun h ↦ by
    have hmem : (⟨Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 4)), 1⟩ : dic3Semidirect) ∈ B := by
      rw [h]; exact Subgroup.mem_top _
    have hc := ((hmemB _).mp hmem).1
    exact absurd hc (by decide)
  have hnotCommA : ¬ IsMulCommutative A := by
    intro hcomm
    let x : A :=
      ⟨⟨Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 4)), 1⟩,
        (hmemA _).mpr (by decide)⟩
    let y : A :=
      ⟨⟨Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 4)), Multiplicative.ofAdd 1⟩,
        (hmemA _).mpr (by decide)⟩
    have hxy := congrArg (fun z : A ↦ (z : dic3Semidirect).left.toAdd.1) (mul_comm x y)
    simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, toAdd_mul,
      zmodTwoNegFstAction_apply, toAdd_ofAdd, x, y] at hxy
    exact absurd hxy (by decide)
  have hsup : A ⊔ B = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    let a : ZMod 3 := g.left.toAdd.1
    let b : ZMod 4 := g.left.toAdd.2
    let t : ZMod 2 := g.right.toAdd
    by_cases hmod : b.val % 2 = t.val
    · exact Subgroup.mem_sup_left ((hmemA g).mpr hmod)
    · let g₁ : dic3Semidirect := ⟨Multiplicative.ofAdd (a, b - 1), g.right⟩
      let g₂ : dic3Semidirect := ⟨Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 4)), 1⟩
      have hg₁ : g₁ ∈ A := by
        rw [hmemA]
        change (b - 1).val % 2 = t.val
        have hmod' : b.val % 2 ≠ t.val := hmod
        rcases zmod4_cases b with hb0 | hb1 | hb2 | hb3 <;>
          rcases zmod2_eq_zero_or_one t with ht0 | ht1
        · exact absurd (by rw [hb0, ht0]; decide) hmod'
        · rw [hb0, ht1]; decide
        · rw [hb1, ht0]; decide
        · exact absurd (by rw [hb1, ht1]; decide) hmod'
        · exact absurd (by rw [hb2, ht0]; decide) hmod'
        · rw [hb2, ht1]; decide
        · rw [hb3, ht0]; decide
        · exact absurd (by rw [hb3, ht1]; decide) hmod'
      have hg₂ : g₂ ∈ B := (hmemB _).mpr ⟨rfl, rfl⟩
      have hmul : g₁ * g₂ = g := by
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext <;> simp [g₁, g₂, SemidirectProduct.mul_left, a, b]
        · simp [g₁, g₂, SemidirectProduct.mul_right]
      rw [← hmul]
      exact Subgroup.mul_mem_sup hg₁ hg₂
  have hcommAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a _ b hb ↦ by
    obtain ⟨hb1, hb2⟩ := (hmemB b).mp hb
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext
      · simp [SemidirectProduct.mul_left, hb1, hb2]
      · simp [SemidirectProduct.mul_left, add_comm]
    · simp [SemidirectProduct.mul_right, hb2]
  have hsq : ∀ x : dic3Semidirect,
      (x ^ 2).right = 1 ∧ (x ^ 2).left.toAdd.2 = 2 * x.left.toAdd.2 ∧
      ((x.right = 1 → (x ^ 2).left.toAdd.1 = 2 * x.left.toAdd.1) ∧
       (x.right = Multiplicative.ofAdd 1 → (x ^ 2).left.toAdd.1 = 0)) := fun x ↦ by
    have hr2 : x.right * x.right = 1 := by
      apply Multiplicative.toAdd.injective
      exact zmod2_add_self x.right.toAdd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [sq, SemidirectProduct.mul_right, hr2]
    · simp [sq, SemidirectProduct.mul_left, two_mul]
    · intro hr1
      simp [sq, SemidirectProduct.mul_left, hr1, two_mul]
    · intro hr1
      simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply, hr1,
        toAdd_ofAdd, ZMod.val_one, pow_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Prod.fst_add, add_neg_cancel]
  have hpowG : Monoid.powImage 2 dic3Semidirect =
      {g : dic3Semidirect | g.right = 1 ∧ (g.left.toAdd.2 = 0 ∨ g.left.toAdd.2 = 2)} := by
    ext g
    rw [Monoid.mem_powImage_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hr1, hb2, _⟩ := hsq x
      refine ⟨hr1, ?_⟩
      rw [hb2]
      exact zmod4_two_mul_cases x.left.toAdd.2
    · rintro ⟨hr1, hb⟩
      let a := g.left.toAdd.1
      have ha : (2 : ZMod 3) * (2 * a) = a := zmod3_two_mul_two a
      rcases hb with hb0 | hb2
      · refine ⟨⟨Multiplicative.ofAdd (2 * a, (0 : ZMod 4)), 1⟩, ?_⟩
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext
          · simp [sq, SemidirectProduct.mul_left, ← two_mul, ha, a]
          · simp [sq, SemidirectProduct.mul_left, hb0]
        · simp [sq, SemidirectProduct.mul_right, hr1]
      · refine ⟨⟨Multiplicative.ofAdd (2 * a, (1 : ZMod 4)), 1⟩, ?_⟩
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext
          · simp [sq, SemidirectProduct.mul_left, ← two_mul, ha, a]
          · simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply,
              toAdd_one, ZMod.val_zero, pow_zero, one_mul, toAdd_ofAdd, Prod.snd_add, hb2]
            decide
        · simp [sq, SemidirectProduct.mul_right, hr1]
  have hcardG : Nat.card dic3Semidirect = 24 := by
    rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  let ePowG : Monoid.powImage 2 dic3Semidirect ≃ ZMod 3 × Bool :=
    { toFun := fun g ↦ (g.1.left.toAdd.1, decide (g.1.left.toAdd.2 = 0))
      invFun := fun ⟨a, b⟩ ↦
        ⟨⟨Multiplicative.ofAdd (a, if b then 0 else 2), 1⟩, by
          rw [hpowG, Set.mem_ofPred_eq]
          cases b <;> simp⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        rw [hpowG, Set.mem_ofPred_eq] at hg
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext
          · simp
          · rcases hg.2 with h0 | h2
            · simp [h0]
            · simp [h2, show (2 : ZMod 4) ≠ 0 by decide]
        · exact hg.1.symm
      right_inv := fun ⟨a, b⟩ ↦ by
        cases b
        · simp [show (2 : ZMod 4) ≠ 0 by decide]
        · simp }
  have hcardPowG : Nat.card (Monoid.powImage 2 dic3Semidirect) = 6 := by
    rw [Nat.card_congr ePowG, Nat.card_prod, Nat.card_zmod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hprobG : rootProb 2 dic3Semidirect = 1 / 4 := by
    rw [rootProb_def, hcardPowG, hcardG]
    norm_num
  let eA : A ≃ ZMod 3 × ZMod 4 :=
    { toFun := fun x ↦ x.1.left.toAdd
      invFun := fun ⟨a, b⟩ ↦
        ⟨⟨Multiplicative.ofAdd (a, b), Multiplicative.ofAdd (cast42 b)⟩, by
          rw [hmemA]
          exact (cast42_val_eq b (cast42 b)).mp rfl⟩
      left_inv := fun ⟨g, hx⟩ ↦ Subtype.ext <| SemidirectProduct.ext (by simp) <| by
        apply Multiplicative.toAdd.injective
        exact (cast42_val_eq g.left.toAdd.2 g.right.toAdd).mpr ((hmemA g).mp hx)
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  have hcardA : Nat.card A = 12 := by
    rw [Nat.card_congr eA, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have himgA : A.subtype '' Monoid.powImage 2 A =
      {g : dic3Semidirect | g.right = 1 ∧
        (g.left.toAdd.2 = 0 ∨ (g.left.toAdd.1 = 0 ∧ g.left.toAdd.2 = 2))} := by
    ext g
    simp only [Set.mem_image, Monoid.mem_powImage_iff, Subgroup.coe_subtype, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      have hx_sq : ((x ^ 2 : A) : dic3Semidirect) = (x : dic3Semidirect) ^ 2 := rfl
      rw [hx_sq]
      obtain ⟨hr1, hb2, _, hx2⟩ := hsq x.1
      refine ⟨hr1, ?_⟩
      have hxA := (hmemA x.1).mp x.2
      rcases zmod2_eq_zero_or_one x.1.right.toAdd with ht0 | ht1
      · have hb02 : x.1.left.toAdd.2 = 0 ∨ x.1.left.toAdd.2 = 2 := by
          rw [ht0, ZMod.val_zero] at hxA
          exact (zmod4_mod_two_zero_iff _).mp hxA
        left
        rw [hb2]
        rcases hb02 with h0 | h2
        · rw [h0]; decide
        · rw [h2]; decide
      · have hr_neg : x.1.right = Multiplicative.ofAdd 1 :=
          Multiplicative.toAdd.injective ht1
        have hb13 : x.1.left.toAdd.2 = 1 ∨ x.1.left.toAdd.2 = 3 := by
          rw [ht1, ZMod.val_one] at hxA
          exact (zmod4_mod_two_one_iff _).mp hxA
        right
        refine ⟨hx2 hr_neg, ?_⟩
        rw [hb2]
        rcases hb13 with h1 | h3
        · rw [h1]; decide
        · rw [h3]; decide
    · rintro ⟨hr1, hleft⟩
      rcases hleft with hb0 | ⟨ha0, hb2⟩
      · let a := g.left.toAdd.1
        have ha : (2 : ZMod 3) * (2 * a) = a := zmod3_two_mul_two a
        have hmem1 : (⟨Multiplicative.ofAdd (a, (0 : ZMod 4)), 1⟩ : dic3Semidirect) ∈ A :=
          (hmemA _).mpr (by simp)
        have hmem2 : (⟨Multiplicative.ofAdd (2 * a, (0 : ZMod 4)), 1⟩ : dic3Semidirect) ∈ A :=
          (hmemA _).mpr (by simp)
        refine ⟨⟨⟨Multiplicative.ofAdd (a, 0), 1⟩, hmem1⟩,
          ⟨⟨⟨Multiplicative.ofAdd (2 * a, 0), 1⟩, hmem2⟩, ?_⟩, ?_⟩
        · apply Subtype.ext
          rw [Subgroup.coe_pow]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext
            · simp [sq, SemidirectProduct.mul_left, ← two_mul, ha, a]
            · simp [sq, SemidirectProduct.mul_left]
          · simp [sq, SemidirectProduct.mul_right]
        · apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext <;> simp [a, hb0]
          · exact hr1.symm
      · refine ⟨⟨⟨Multiplicative.ofAdd (0, 2), 1⟩, (hmemA _).mpr (by decide)⟩,
          ⟨⟨⟨Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd 1⟩, (hmemA _).mpr (by decide)⟩,
            ?_⟩, ?_⟩
        · apply Subtype.ext
          rw [Subgroup.coe_pow]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext
            · simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply,
                toAdd_ofAdd, ZMod.val_one, pow_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
                Prod.fst_add, zero_add, neg_zero]
            · simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply,
                toAdd_ofAdd, Prod.snd_add]
              decide
          · apply Multiplicative.toAdd.injective
            simp only [sq, SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd]
            decide
        · apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext <;> simp [ha0, hb2]
          · exact hr1.symm
  let ePowA : (A.subtype '' Monoid.powImage 2 A) ≃ Option (ZMod 3) :=
    { toFun := fun g ↦
        if g.1.left.toAdd.2 = 0 then some g.1.left.toAdd.1 else none
      invFun := fun
        | some a => ⟨⟨Multiplicative.ofAdd (a, 0), 1⟩, by rw [himgA]; simp⟩
        | none => ⟨⟨Multiplicative.ofAdd (0, 2), 1⟩, by rw [himgA]; simp⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        rw [himgA, Set.mem_ofPred_eq] at hg
        rcases hg with ⟨hr1, h0 | ⟨ha0, h2⟩⟩
        · simp only [h0, ↓reduceIte]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [h0]
          · exact hr1.symm
        · have hne : (2 : ZMod 4) ≠ 0 := by decide
          simp only [h2, hne, ↓reduceIte]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [ha0, h2]
          · exact hr1.symm
      right_inv := fun
        | some a => by simp
        | none => by simp [show (2 : ZMod 4) ≠ 0 by decide] }
  have hcardPowA : Nat.card (Monoid.powImage 2 A) = 4 := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ A.subtype_injective,
      ← Nat.card_coe_set_eq, Nat.card_congr ePowA,
      Nat.card_eq_fintype_card (α := Option (ZMod 3)), Fintype.card_option, ZMod.card]
  have hprobA : rootProb 2 A = 1 / 3 := by
    rw [rootProb_def, hcardPowA, hcardA]
    norm_num
  let eB : B ≃ ZMod 4 :=
    { toFun := fun x ↦ x.1.left.toAdd.2
      invFun := fun b ↦ ⟨⟨Multiplicative.ofAdd (0, b), 1⟩, (hmemB _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| SemidirectProduct.ext
        (Multiplicative.toAdd.injective <| Prod.ext ((hmemB x).mp hx).1.symm rfl)
        ((hmemB x).mp hx).2.symm
      right_inv := fun b ↦ by simp }
  have hcardB : Nat.card B = 4 := by rw [Nat.card_congr eB, Nat.card_zmod]
  have himgB : B.subtype '' Monoid.powImage 2 B =
      {g : dic3Semidirect | g.right = 1 ∧ g.left.toAdd.1 = 0 ∧
        (g.left.toAdd.2 = 0 ∨ g.left.toAdd.2 = 2)} := by
    ext g
    simp only [Set.mem_image, Monoid.mem_powImage_iff, Subgroup.coe_subtype, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      have hx_sq : ((x ^ 2 : B) : dic3Semidirect) = (x : dic3Semidirect) ^ 2 := rfl
      rw [hx_sq]
      obtain ⟨hr1, hb2, hx1, _⟩ := hsq x.1
      have hxb := (hmemB x.1).mp x.2
      refine ⟨hr1, ?_, ?_⟩
      · rw [hx1 hxb.2, hxb.1, mul_zero]
      · rw [hb2]
        exact zmod4_two_mul_cases x.1.left.toAdd.2
    · rintro ⟨hr1, ha0, h0 | h2⟩
      · refine ⟨1, ⟨1, one_pow 2⟩, ?_⟩
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective; ext <;> simp [ha0, h0]
        · exact hr1.symm
      · refine ⟨⟨⟨Multiplicative.ofAdd (0, 2), 1⟩, (hmemB _).mpr ⟨rfl, rfl⟩⟩,
          ⟨⟨⟨Multiplicative.ofAdd (0, 1), 1⟩, (hmemB _).mpr ⟨rfl, rfl⟩⟩, ?_⟩, ?_⟩
        · apply Subtype.ext
          rw [Subgroup.coe_pow]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective
            ext
            · simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply,
                toAdd_one, ZMod.val_zero, pow_zero, one_mul, toAdd_ofAdd, Prod.fst_add, add_zero]
            · simp only [sq, SemidirectProduct.mul_left, toAdd_mul, zmodTwoNegFstAction_apply,
                toAdd_one, ZMod.val_zero, pow_zero, one_mul, toAdd_ofAdd, Prod.snd_add]
              decide
          · simp [sq, SemidirectProduct.mul_right]
        · apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [ha0, h2]
          · exact hr1.symm
  let ePowB : (B.subtype '' Monoid.powImage 2 B) ≃ Bool :=
    { toFun := fun g ↦ decide (g.1.left.toAdd.2 = 0)
      invFun := fun
        | true => ⟨⟨Multiplicative.ofAdd (0, 0), 1⟩, by rw [himgB]; simp⟩
        | false => ⟨⟨Multiplicative.ofAdd (0, 2), 1⟩, by rw [himgB]; simp⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        rw [himgB, Set.mem_ofPred_eq] at hg
        rcases hg with ⟨hr1, ha0, h0 | h2⟩
        · simp only [h0, decide_true]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [ha0, h0]
          · exact hr1.symm
        · have hne : (2 : ZMod 4) ≠ 0 := by decide
          simp only [h2, hne, decide_false]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [ha0, h2]
          · exact hr1.symm
      right_inv := fun
        | true => by simp
        | false => by simp [show (2 : ZMod 4) ≠ 0 by decide] }
  have hcardPowB : Nat.card (Monoid.powImage 2 B) = 2 := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ B.subtype_injective,
      ← Nat.card_coe_set_eq, Nat.card_congr ePowB, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  have hprobB : rootProb 2 B = 1 / 2 := by
    rw [rootProb_def, hcardPowB, hcardB]
    norm_num
  let eInfAB : (A ⊓ B : Subgroup dic3Semidirect) ≃ Bool :=
    { toFun := fun g ↦ decide (g.1.left.toAdd.2 = 0)
      invFun := fun
        | true => ⟨1, (A ⊓ B).one_mem⟩
        | false => ⟨⟨Multiplicative.ofAdd (0, 2), 1⟩,
            ⟨(hmemA _).mpr (by decide), (hmemB _).mpr ⟨rfl, rfl⟩⟩⟩
      left_inv := fun ⟨g, hgA, hgB⟩ ↦ Subtype.ext <| by
        have hA' := (hmemA g).mp hgA
        obtain ⟨hb1, hb2⟩ := (hmemB g).mp hgB
        have hval : (g.left.toAdd.2).val % 2 = 0 := by simpa [hb2] using hA'
        have hb02 : g.left.toAdd.2 = 0 ∨ g.left.toAdd.2 = 2 :=
          (zmod4_mod_two_zero_iff g.left.toAdd.2).mp hval
        rcases hb02 with h0 | h2
        · simp only [h0, decide_true]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [hb1, h0]
          · exact hb2.symm
        · have hne : (2 : ZMod 4) ≠ 0 := by decide
          simp only [h2, hne, decide_false]
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext <;> simp [hb1, h2]
          · exact hb2.symm
      right_inv := fun
        | true => by simp
        | false => by simp [show (2 : ZMod 4) ≠ 0 by decide] }
  have hcardInf : Nat.card ↥(A ⊓ B) = 2 := by
    rw [Nat.card_congr eInfAB, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hinterEq : (A.subtype '' Monoid.powImage 2 A) ∩ (B.subtype '' Monoid.powImage 2 B) =
      B.subtype '' Monoid.powImage 2 B := by
    rw [Set.inter_eq_right, himgA, himgB]
    rintro g ⟨hr1, ha0, h0 | h2⟩
    · exact ⟨hr1, Or.inl h0⟩
    · exact ⟨hr1, Or.inr ⟨ha0, h2⟩⟩
  have hcardInter : Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
      (B.subtype '' Monoid.powImage 2 B)) = 2 := by
    rw [hinterEq, Nat.card_congr ePowB, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hlit : (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
      (B.subtype '' Monoid.powImage 2 B)) : ℝ)⁻¹ * (rootProb 2 A * rootProb 2 B) = 1 / 12 := by
    rw [hcardInter, hprobA, hprobB]
    norm_num
  have hadj : (Nat.card ↥(A ⊓ B) : ℝ) /
      (Nat.card ↥((A.subtype '' Monoid.powImage 2 A) ∩
        (B.subtype '' Monoid.powImage 2 B)) : ℝ) * (rootProb 2 A * rootProb 2 B) = 1 / 6 := by
    rw [hcardInf, hcardInter, hprobA, hprobB]
    norm_num
  have hnotSub : ¬ ∃ KA : Subgroup dic3Semidirect,
      (KA : Set dic3Semidirect) = A.subtype '' Monoid.powImage 2 A := by
    rintro ⟨KA, hKA⟩
    have hu : (⟨Multiplicative.ofAdd (1, 0), 1⟩ : dic3Semidirect) ∈ KA := by
      rw [← SetLike.mem_coe, hKA, himgA, Set.mem_ofPred_eq]
      simp
    have hv : (⟨Multiplicative.ofAdd (0, 2), 1⟩ : dic3Semidirect) ∈ KA := by
      rw [← SetLike.mem_coe, hKA, himgA, Set.mem_ofPred_eq]
      simp
    have huv : (⟨Multiplicative.ofAdd (1, 0), 1⟩ : dic3Semidirect) *
        ⟨Multiplicative.ofAdd (0, 2), 1⟩ ∈ KA := KA.mul_mem hu hv
    rw [← SetLike.mem_coe, hKA, himgA, Set.mem_ofPred_eq] at huv
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_one, toAdd_mul,
      zmodTwoNegFstAction_apply, toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero, one_mul] at huv
    rcases huv.2 with h0 | ⟨h1, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨A, B, hmemA, hmemB, hAneTop, hBneTop, hnotCommA, hsup, hcommAB, hprobG, hprobA, hprobB,
    hcardInf, hcardInter, hlit, ?_, hadj, ?_, hnotSub⟩
  · rw [hprobG, hlit]; norm_num
  · rw [hprobG, hadj]; norm_num

/-! ### 3. Vacuity of the Mod-4 Condition in `PSL(2, q)` -/

/-- The set of primes $r$ of the form $(|K| - 1)/2$ for an odd finite field $K$ with
$|K| \equiv 1 \pmod 4$. -/
@[expose] def pslTwoModFourPrimeSet : Set ℕ :=
  {r : ℕ | r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : Finite K),
      ¬ 2 ∣ Nat.card K ∧ Nat.card K % 4 = 1 ∧ r = (Nat.card K - 1) / 2}

/-- Definitional expansion of `pslTwoModFourPrimeSet`. -/
theorem pslTwoModFourPrimeSet_def :
    pslTwoModFourPrimeSet =
      {r : ℕ | r.Prime ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K),
          ¬ 2 ∣ Nat.card K ∧ Nat.card K % 4 = 1 ∧ r = (Nat.card K - 1) / 2} :=
  rfl

/-- Membership characterization for `pslTwoModFourPrimeSet`. -/
@[simp, grind =]
theorem mem_pslTwoModFourPrimeSet_iff {r : ℕ} :
    r ∈ pslTwoModFourPrimeSet ↔
      r.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K),
        ¬ 2 ∣ Nat.card K ∧ Nat.card K % 4 = 1 ∧ r = (Nat.card K - 1) / 2 :=
  Iff.rfl

/-- Under $|K| \equiv 1 \pmod 4$ and $r = (|K| - 1) / 2$ prime, $r = 2$ is the sole realized prime:
`pslTwoModFourPrimeSet = {2}`. -/
theorem pslTwoModFourPrimeSet_eq_singleton_two : pslTwoModFourPrimeSet = {2} := by
  ext r
  rw [mem_pslTwoModFourPrimeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, K, _, _, _, hq4, hr_eq⟩
    exact (card_eq_five_and_eq_two_of_mod_four_eq_one hq4 hr hr_eq).1
  · rintro rfl
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨Nat.prime_two, ZMod 5, inferInstance, inferInstance, ?_⟩
    rw [Nat.card_zmod]
    decide

/-- `pslTwoModFourPrimeSet` is finite (not infinite). -/
theorem not_infinite_pslTwoModFourPrimeSet : ¬ Set.Infinite pslTwoModFourPrimeSet := by
  rw [pslTwoModFourPrimeSet_eq_singleton_two]
  exact (Set.finite_singleton 2).not_infinite

/-- The infimum filter `Filter.atTop ⊓ Filter.principal pslTwoModFourPrimeSet` is `⊥`. -/
theorem atTop_inf_principal_pslTwoModFourPrimeSet_eq_bot :
    (Filter.atTop ⊓ Filter.principal pslTwoModFourPrimeSet) = ⊥ := by
  rw [pslTwoModFourPrimeSet_eq_singleton_two, ← disjoint_iff, Filter.disjoint_iff]
  refine ⟨{n : ℕ | 3 ≤ n}, Filter.mem_atTop 3, {2}, Filter.mem_principal_self _, ?_⟩
  rw [Set.disjoint_left]
  intro n hn h2
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn h2
  omega

/-- Because `Filter.atTop ⊓ Filter.principal pslTwoModFourPrimeSet = ⊥`, any `atTop` limit along
`pslTwoModFourPrimeSet` holds vacuously for every real target value `l`. -/
theorem tendsto_atTop_inf_principal_pslTwoModFourPrimeSet (f : ℕ → ℝ) (l : ℝ) :
    Filter.Tendsto f (Filter.atTop ⊓ Filter.principal pslTwoModFourPrimeSet) (nhds l) := by
  rw [atTop_inf_principal_pslTwoModFourPrimeSet_eq_bot]
  exact Filter.tendsto_bot

/-! ### 4. Fixed-Group Near-1 Bound Counterexamples -/

/-- For every prime $p$, the fixed group $\mathrm{AGL}_1(\mathbb{F}_p)$ has a nontrivial
elementary abelian Sylow $p$-subgroup $R$ with $\mathrm{Prob}_p(S) = 1 - |R|^{-1}$, yet
$1 - \varepsilon < \mathrm{Prob}_p(S)$ fails for $\varepsilon = (2p)^{-1} > 0$. -/
theorem not_one_sub_lt_rootProb_of_sylow_witness {p : ℕ} (hp : p.Prime) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (R : Sylow p S) (ε : ℝ),
      Nontrivial R ∧ IsMulCommutative R ∧ Monoid.exponent R ∣ p ∧
        rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ ∧ 0 < ε ∧ ¬ (1 - ε < rootProb p S) := by
  have : Fact p.Prime := ⟨hp⟩
  let S := affineGroup p 1
  let _ : Finite S := finite_affineGroup p 1
  let R := affineGroupSylow p 1 (le_refl 1)
  have hcardR : Nat.card R = p := by
    simpa [pow_one] using natCard_affineGroupSylow p 1 (le_refl 1)
  have hntR : Nontrivial R :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardR]; exact hp.one_lt)
  have hprob : rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ := by
    rw [rootProb_affineGroup p 1 (le_refl 1), hcardR, pow_one]
  refine ⟨S, inferInstance, finite_affineGroup p 1, R, ((2 : ℝ) * p)⁻¹, hntR,
    isMulCommutative_affineGroupSylow p 1 (le_refl 1),
    exponent_affineGroupSylow_dvd p 1 (le_refl 1), hprob, ?_, ?_⟩
  · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  · rw [hprob, hcardR, not_lt, sub_le_sub_iff_left]
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    exact inv_anti₀ hpR (by linarith)

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c :=
  Matrix.det_fin_two _

private def sl5S : SL(2, ZMod 5) :=
  ⟨mat2 0 (-1) 1 0, by rw [det_mat2]; decide⟩

private def sl5D : SL(2, ZMod 5) :=
  ⟨mat2 2 0 0 3, by rw [det_mat2]; decide⟩

private def sl5U : SL(2, ZMod 5) :=
  ⟨mat2 1 1 0 1, by rw [det_mat2]; decide⟩

private def psl5S : PSL(2, ZMod 5) := sl5S
private def psl5D : PSL(2, ZMod 5) := sl5D
private def psl5U : PSL(2, ZMod 5) := sl5U

private lemma sl5S_sq : sl5S * sl5S = -1 := by
  apply Subtype.ext; ext i j
  change ((sl5S * sl5S : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j =
    ((-1 : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [sl5S, mat2]

private lemma sl5D_sq : sl5D * sl5D = -1 := by
  apply Subtype.ext; ext i j
  change ((sl5D * sl5D : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j =
    ((-1 : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;>
    simp only [sl5D, mat2, Matrix.of_apply, Fin.isValue] <;>
    decide

private lemma sl5D_mul_sl5S : sl5D * sl5S = -(sl5S * sl5D) := by
  apply Subtype.ext; ext i j
  change ((sl5D * sl5S : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j =
    ((-(sl5S * sl5D) : SL(2, ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [sl5S, sl5D, mat2, Matrix.of_apply, Fin.isValue] <;>
    decide

private lemma psl5S_sq : psl5S * psl5S = 1 := by
  change ((sl5S * sl5S : SL(2, ZMod 5)) : PSL(2, ZMod 5)) = 1
  rw [sl5S_sq, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

private lemma psl5D_sq : psl5D * psl5D = 1 := by
  change ((sl5D * sl5D : SL(2, ZMod 5)) : PSL(2, ZMod 5)) = 1
  rw [sl5D_sq, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

private lemma psl5D_mul_psl5S : psl5D * psl5S = psl5S * psl5D := by
  change ((sl5D * sl5S : SL(2, ZMod 5)) : PSL(2, ZMod 5)) =
    ((sl5S * sl5D : SL(2, ZMod 5)) : PSL(2, ZMod 5))
  rw [sl5D_mul_sl5S, Matrix.ProjectiveSpecialLinearGroup.mk_neg]

private lemma psl5SD_sq : (psl5S * psl5D) * (psl5S * psl5D) = 1 := by
  calc (psl5S * psl5D) * (psl5S * psl5D)
      = psl5S * (psl5D * psl5S) * psl5D := by group
    _ = psl5S * (psl5S * psl5D) * psl5D := by rw [psl5D_mul_psl5S]
    _ = (psl5S * psl5S) * (psl5D * psl5D) := by group
    _ = 1 := by rw [psl5S_sq, psl5D_sq, mul_one]

private lemma psl5_ne :
    (1 : PSL(2, ZMod 5)) ≠ psl5S ∧ (1 : PSL(2, ZMod 5)) ≠ psl5D ∧
      (1 : PSL(2, ZMod 5)) ≠ psl5S * psl5D ∧ psl5S ≠ psl5D ∧
      psl5S ≠ psl5S * psl5D ∧ psl5D ≠ psl5S * psl5D := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1S : (1 : PSL(2, ZMod 5)) ≠ psl5S := fun h ↦ by
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h.symm with h1 | h1
    · have h01 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h1
      simp [sl5S, mat2] at h01
    · have h01 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h1
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at h01
      simp [sl5S, mat2] at h01
  have h1D : (1 : PSL(2, ZMod 5)) ≠ psl5D := fun h ↦ by
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h.symm with h1 | h1
    · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
      dsimp [sl5D, mat2] at h00
      exact absurd h00 (by decide)
    · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
      dsimp [sl5D, mat2] at h00
      exact absurd h00 (by decide)
  have h1SD : (1 : PSL(2, ZMod 5)) ≠ psl5S * psl5D := fun h ↦ by
    have hmul : psl5S = psl5D := by
      calc psl5S = (1 : PSL(2, ZMod 5)) * psl5S := (one_mul _).symm
        _ = (psl5S * psl5D) * psl5S := by rw [← h]
        _ = psl5S * (psl5D * psl5S) := by group
        _ = psl5S * (psl5S * psl5D) := by rw [psl5D_mul_psl5S]
        _ = (psl5S * psl5S) * psl5D := by group
        _ = psl5D := by rw [psl5S_sq, one_mul]
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmul with h1 | h1
    · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
      dsimp [sl5S, sl5D, mat2] at h00
      exact absurd h00 (by decide)
    · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at h00
      dsimp [sl5S, sl5D, mat2] at h00
      exact absurd h00 (by decide)
  have hSD : psl5S ≠ psl5D := fun h ↦
    h1SD (by rw [← h, psl5S_sq])
  have hS_SD : psl5S ≠ psl5S * psl5D := fun h ↦
    h1D (mul_left_cancel (a := psl5S) (by simpa using h))
  have hD_SD : psl5D ≠ psl5S * psl5D := fun h ↦
    h1S (mul_right_cancel (b := psl5D) (by simpa using h))
  exact ⟨h1S, h1D, h1SD, hSD, hS_SD, hD_SD⟩

private lemma psl5S_mul_psl5U_ne : psl5S * psl5U ≠ psl5U * psl5S := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h with h1 | h1
  · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp [sl5S, sl5U, mat2] at h00
  · have h00 := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h1
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp [sl5S, sl5U, mat2] at h00

/-- Concrete non-solvable simple-group counterexample at $r = 2$: $\mathrm{PSL}(2, \mathbb{F}_5)$
($\simeq A_5$) is finite, simple, and non-solvable with an explicit $4$-element elementary abelian
Sylow $2$-subgroup $R$ and $\mathrm{Prob}_2(\mathrm{PSL}(2, \mathbb{F}_5)) = 3/4 = 1 - |R|^{-1}$,
yet $1 - \varepsilon < 3/4$ fails for $\varepsilon = 1/10 > 0$. -/
theorem not_one_sub_lt_rootProb_psl_two_zmod_five :
    ¬ Group.IsSolvable PSL(2, ZMod 5) ∧
      IsSimpleGroup PSL(2, ZMod 5) ∧
      ∃ (R : Sylow 2 PSL(2, ZMod 5)) (ε : ℝ),
        Nontrivial R ∧ IsMulCommutative R ∧ Monoid.exponent R ∣ 2 ∧
          rootProb 2 PSL(2, ZMod 5) = 1 - (Nat.card R : ℝ)⁻¹ ∧
          0 < ε ∧ ¬ (1 - ε < rootProb 2 PSL(2, ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite PSL(2, ZMod 5) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have hsimp : IsSimpleGroup PSL(2, ZMod 5) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; decide)
  have hnsolv : ¬ Group.IsSolvable PSL(2, ZMod 5) := by
    rw [← IsSimpleGroup.comm_iff_isSolvable]
    intro hcomm
    exact psl5S_mul_psl5U_ne (hcomm psl5S psl5U)
  let V : Subgroup PSL(2, ZMod 5) :=
    { carrier := {1, psl5S, psl5D, psl5S * psl5D}
      one_mem' := by simp
      mul_mem' := by
        rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp [psl5S_sq]
        · simp
        · simp [← mul_assoc, psl5S_sq]
        · simp
        · simp [psl5D_mul_psl5S]
        · simp [psl5D_sq]
        · have h : psl5D * (psl5S * psl5D) = psl5S := by
            calc psl5D * (psl5S * psl5D)
                = (psl5D * psl5S) * psl5D := (mul_assoc _ _ _).symm
              _ = (psl5S * psl5D) * psl5D := by rw [psl5D_mul_psl5S]
              _ = psl5S * (psl5D * psl5D) := mul_assoc _ _ _
              _ = psl5S := by rw [psl5D_sq, mul_one]
          simp [h]
        · simp
        · have h : (psl5S * psl5D) * psl5S = psl5D := by
            calc (psl5S * psl5D) * psl5S
                = psl5S * (psl5D * psl5S) := mul_assoc _ _ _
              _ = psl5S * (psl5S * psl5D) := by rw [psl5D_mul_psl5S]
              _ = (psl5S * psl5S) * psl5D := (mul_assoc _ _ _).symm
              _ = psl5D := by rw [psl5S_sq, one_mul]
          simp [h]
        · simp [mul_assoc, psl5D_sq]
        · simp [psl5SD_sq]
      inv_mem' := by
        rintro x (rfl | rfl | rfl | rfl)
        · simp
        · have h : psl5S⁻¹ = psl5S := inv_eq_of_mul_eq_one_left psl5S_sq
          simp [h]
        · have h : psl5D⁻¹ = psl5D := inv_eq_of_mul_eq_one_left psl5D_sq
          simp [h]
        · have h : (psl5S * psl5D)⁻¹ = psl5S * psl5D := inv_eq_of_mul_eq_one_left psl5SD_sq
          simp [h] }
  have hV_sq : ∀ x : V, x ^ 2 = 1 := fun x ↦ by
    apply Subtype.ext
    change (x : PSL(2, ZMod 5)) ^ 2 = 1
    rcases x.2 with h | h | h | h
    · rw [h, one_pow]
    · rw [h, sq, psl5S_sq]
    · rw [h, sq, psl5D_sq]
    · rw [h, sq, psl5SD_sq]
  have hV_card : Nat.card V = 4 := by
    obtain ⟨h1S, h1D, h1SD, hSD, hS_SD, hD_SD⟩ := psl5_ne
    change Nat.card ({1, psl5S, psl5D, psl5S * psl5D} : Set PSL(2, ZMod 5)) = 4
    rw [Nat.card_coe_set_eq]
    rw [Set.ncard_insert_of_notMem (by simp [h1S, h1D, h1SD])]
    rw [Set.ncard_insert_of_notMem (by simp [hSD, hS_SD])]
    rw [Set.ncard_pair hD_SD]
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  let _ : NeZero (2 : ZMod 5) := ⟨h2ne⟩
  have hPSL_card : Nat.card PSL(2, ZMod 5) = 60 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod 5),
      Nat.card_zmod]
    norm_num
  have hV_pg : IsPGroup 2 V :=
    IsPGroup.of_card (n := 2) (by rw [hV_card]; norm_num)
  have hV_ndvd : ¬ 2 ∣ V.index := by
    have hmul := Subgroup.card_mul_index V
    rw [hV_card, hPSL_card] at hmul
    have hidx : V.index = 15 := by omega
    rw [hidx]
    decide
  let R : Sylow 2 PSL(2, ZMod 5) := hV_pg.toSylow hV_ndvd
  have hR_card : Nat.card R = 4 := hV_card
  have hR_nt : Nontrivial R :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hR_card]; decide)
  have hR_exp : Monoid.exponent R ∣ 2 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hV_sq
  have hR_comm : IsMulCommutative R :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hR_card]; norm_num)
  have hprob : rootProb 2 PSL(2, ZMod 5) = 1 - (Nat.card R : ℝ)⁻¹ := by
    rw [rootProb_psl_two_zmod_five, hR_card]
    norm_num
  refine ⟨hnsolv, hsimp, R, (1 : ℝ) / 10, hR_nt, hR_comm, hR_exp, hprob, by norm_num, ?_⟩
  rw [rootProb_psl_two_zmod_five]
  norm_num

/-! ### 5. Density Proof Counterexamples -/

/-- For every prime $r \ge 3$, $r^{-1} \in [r^{-1}, 1)$ does not lie in
$\bigcup_{n \ge 1} [(r^n - 1)/r^n, (r^{n+1} - 1)/r^{n+1}]$. -/
theorem inv_prime_mem_Ico_notMem_iUnion_Icc {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ((r : ℝ)⁻¹) ∈ Set.Ico ((r : ℝ)⁻¹) 1 ∧
      ((r : ℝ)⁻¹) ∉ ⋃ (n : ℕ) (_ : 1 ≤ n),
        Set.Icc (((r : ℝ) ^ n - 1) / (r : ℝ) ^ n)
          (((r : ℝ) ^ (n + 1) - 1) / (r : ℝ) ^ (n + 1)) := by
  have hr1 : (1 : ℝ) < (r : ℝ) := Nat.one_lt_cast.mpr hr.one_lt
  have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  refine ⟨⟨le_rfl, inv_lt_one_of_one_lt₀ hr1⟩, ?_⟩
  rw [Set.mem_iUnion]
  rintro ⟨n, hn⟩
  rw [Set.mem_iUnion] at hn
  obtain ⟨hn1, hIcc⟩ := hn
  have hpow_ge : (r : ℝ) ≤ (r : ℝ) ^ n := by
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn1
  have hpow_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos hr_pos n
  have hleft : (((r : ℝ) ^ n - 1) / (r : ℝ) ^ n) ≤ (r : ℝ)⁻¹ := hIcc.1
  have hdiv : ((r : ℝ) ^ n - 1) / (r : ℝ) ^ n = 1 - ((r : ℝ) ^ n)⁻¹ := by
    field_simp
  have hinv_le : ((r : ℝ) ^ n)⁻¹ ≤ (r : ℝ)⁻¹ := inv_anti₀ hr_pos hpow_ge
  rw [hdiv] at hleft
  have h2inv : 1 ≤ 2 * (r : ℝ)⁻¹ := by linarith
  have hle2 : (r : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2inv hr_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one, one_mul] at hmul
    exact hmul
  linarith

/-- Concrete $r = 3$ specialization of `inv_prime_mem_Ico_notMem_iUnion_Icc`:
$1/3 \in [1/3, 1)$ yet $1/3 \notin \bigcup_{n \ge 1} [(3^n - 1)/3^n, (3^{n+1} - 1)/3^{n+1}]$. -/
theorem one_third_notMem_iUnion_Icc :
    (1 / 3 : ℝ) ∈ Set.Ico (1 / 3 : ℝ) 1 ∧
      (1 / 3 : ℝ) ∉ ⋃ (n : ℕ) (_ : 1 ≤ n),
        Set.Icc (((3 : ℝ) ^ n - 1) / (3 : ℝ) ^ n)
          (((3 : ℝ) ^ (n + 1) - 1) / (3 : ℝ) ^ (n + 1)) := by
  have h := inv_prime_mem_Ico_notMem_iUnion_Icc (by decide : Nat.Prime 3) (by decide : 3 ≤ 3)
  norm_num at h ⊢
  exact h

/-- Fixed-factor product limit: if $R$ is a nontrivial Sylow $r$-subgroup of a finite group $H$
with $\mathrm{Prob}_r(H) = 1 - |R|^{-1}$, then $r^{-m} (\mathrm{Prob}_r(H))^i \to 0$ as
$i \to \infty$. -/
theorem tendsto_fixed_factor_prod_zero {r : ℕ} (hr : r.Prime) (m : ℕ)
    {H : Type*} [Group H] [Finite H] (R : Sylow r H) [Nontrivial R]
    (hprob : rootProb r H = 1 - (Nat.card R : ℝ)⁻¹) :
    Filter.Tendsto (fun i : ℕ ↦ ((r : ℝ) ^ m)⁻¹ * (rootProb r H) ^ i)
      Filter.atTop (nhds 0) := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk0, hcardR⟩ := (R.isPGroup).nontrivial_iff_card.mp ‹Nontrivial R›
  have hr_le : r ≤ Nat.card R := by
    rw [hcardR]
    exact Nat.le_self_pow hk0.ne' r
  have h2_le : 2 ≤ Nat.card R := hr.two_le.trans hr_le
  have hR_pos : (0 : ℝ) < (Nat.card R : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.card R)
  have hinv_le : (Nat.card R : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by exact_mod_cast h2_le)
  have hnonneg : 0 ≤ rootProb r H := by
    rw [hprob]
    linarith
  have hlt : rootProb r H < 1 := by
    rw [hprob]
    linarith [inv_pos.mpr hR_pos]
  have htend : Filter.Tendsto (fun i : ℕ ↦ (rootProb r H) ^ i) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt
  simpa using htend.const_mul (((r : ℝ) ^ m)⁻¹)

/-- Consequently, for any $x > 0$, the fixed-factor product $r^{-m} (\mathrm{Prob}_r(H))^i$
cannot converge to $x$. -/
theorem not_tendsto_fixed_factor_prod_pos {r : ℕ} (hr : r.Prime) (m : ℕ)
    {H : Type*} [Group H] [Finite H] (R : Sylow r H) [Nontrivial R]
    (hprob : rootProb r H = 1 - (Nat.card R : ℝ)⁻¹) {x : ℝ} (hx : 0 < x) :
    ¬ Filter.Tendsto (fun i : ℕ ↦ ((r : ℝ) ^ m)⁻¹ * (rootProb r H) ^ i)
      Filter.atTop (nhds x) := by
  intro htend
  have h0 := tendsto_fixed_factor_prod_zero hr m R hprob
  exact hx.ne (tendsto_nhds_unique h0 htend)

end Papers.arxiv_1008_2055
