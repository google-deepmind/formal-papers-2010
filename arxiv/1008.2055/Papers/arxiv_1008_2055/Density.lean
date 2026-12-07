module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elaheh Khamseh, Mohammed Reza R. Moghaddam, Francesco G. Russo, and Farshid Saeedi, "Elements with
r-th roots in finite groups", arXiv:1008.2055, https://arxiv.org/abs/1008.2055. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1008_2055.Basic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Affine Frobenius Groups and Density of $p$-th Root Probabilities (`arXiv:1008.2055`, Section 3)

This module formalizes the density results and accumulation-point corollaries in Section 3 of
E. Khamseh, M. R. R. Moghaddam, F. G. Russo, and F. Saeedi, *Elements with $r$--th roots in finite
groups* (`arXiv:1008.2055`), together with an unconditional finite-group family realizing the
probability values $1 - p^{-n}$:

1. **Accumulation point at $0$ in $X$ (Corollary 3.3)**:
   - For every prime $p$ and $\varepsilon > 0$, there exists a nontrivial finite abelian group $A$
     with $0 < \mathrm{Prob}_p(A) < \varepsilon$, realized by $(\mathbb{Z}/p\mathbb{Z})^k$ for
     sufficiently large $k \ge 1$; consequently $0 \in \overline{X}$.
2. **Affine Frobenius group $\mathrm{AGL}_1(\mathbb{F}_{p^n})$**:
   - Explicit semidirect product `affineGroup p n`
     $:= \mathrm{Multiplicative}\;(\mathbb{F}_{p^n}) \rtimes (\mathbb{F}_{p^n})^\times$ of order
     $p^n(p^n - 1)$ for $n \ge 1$.
   - Its translation subgroup `affineGroupSylow p n hn` is an elementary abelian Sylow
     $p$-subgroup of order $p^n$.
   - An element $x \in \mathrm{AGL}_1(\mathbb{F}_{p^n})$ has a $p$-th root iff its linear part is
     non-identity or its translation part is trivial (`mem_powImage_affineGroup_iff`),
     yielding $\mathrm{Prob}_p(\mathrm{AGL}_1(\mathbb{F}_{p^n})) = 1 - p^{-n}$
     (`rootProb_affineGroup`).
3. **Accumulation point at $1$ in $T$ (Corollary 3.4)**:
   - Fixed-group repaired bound `one_sub_lt_rootProb_of_sylow` under $|R|^{-1} < \varepsilon$,
     sharpness witness `not_one_sub_lt_rootProb_affineGroup_one` without
     $|R|^{-1} < \varepsilon$, existential witness `exists_group_one_sub_lt_rootProb` via
     $\mathrm{AGL}_1(\mathbb{F}_{p^n})$, and $1 \in \overline{T}$
     (`one_mem_closure_rootProbSet`).
4. **Unconditional density in $[0, 1]$ (Theorem 3.5)**:
   - Using products $(\mathrm{AGL}_1(\mathbb{F}_{p^n}))^k$ and elementary abelian $p$-groups,
     `rootProbSet p` is dense in $[0, 1]$ (`exists_rootProb_dist_lt_of_mem_Icc`,
     `Icc_subset_closure_rootProbSet`, and `closure_rootProbSet_eq_Icc`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1008_2055`:

* `exists_commGroup_rootProb_lt`, `zero_mem_closure_abelianRootProbSet`.
* `affineAction`, `affineAction_def`, `affineAction_apply`, `affineAction_apply_toAdd`,
  `affineGroup`, `finite_affineGroup`, `natCard_affineGroup`, `affineGroupSylow`,
  `coe_affineGroupSylow`, `mem_affineGroupSylow_iff`, `natCard_affineGroupSylow`,
  `isMulCommutative_affineGroupSylow`, `exponent_affineGroupSylow_dvd`,
  `mem_powImage_affineGroup_iff`, `rootProb_affineGroup`.
* `one_sub_lt_rootProb_of_sylow`, `not_one_sub_lt_rootProb_affineGroup_one`,
  `exists_group_one_sub_lt_rootProb`, `one_mem_closure_rootProbSet`.
* `one_mem_rootProbSet`, `exists_rootProb_dist_lt_of_mem_Icc`, `Icc_subset_closure_rootProbSet`,
  `closure_rootProbSet_eq_Icc`.

## Source correspondence

* `main.tex` (`arXiv:1008.2055v4`, Section 3):
  * Corollary 3.3: `exists_commGroup_rootProb_lt`, `zero_mem_closure_abelianRootProbSet`.
  * Corollary 3.4 (repaired fixed-group form, sharpness witness, and existential
    accumulation point): `one_sub_lt_rootProb_of_sylow`,
    `not_one_sub_lt_rootProb_affineGroup_one`, `exists_group_one_sub_lt_rootProb`,
    `one_mem_closure_rootProbSet`.
  * Theorem 3.5 (discharged unconditionally via $\mathrm{AGL}_1(\mathbb{F}_{p^n})$):
    `exists_rootProb_dist_lt_of_mem_Icc`, `Icc_subset_closure_rootProbSet`,
    `closure_rootProbSet_eq_Icc`.

## Formalization notes

See `Papers/arxiv_1008_2055/README.md#formalization-notes` for details on Corollary 3.4
(quantifier order between the fixed group $S$ and $\varepsilon > 0$) and Theorem 3.5 (replacing
the conditional group-existence hypothesis with the explicit finite affine Frobenius family
$\mathrm{AGL}_1(\mathbb{F}_{p^n})$).
-/

public section

namespace Papers.arxiv_1008_2055

open scoped IsMulCommutative

/-! ### 1. Zero as an Accumulation Point for Abelian Root Probabilities -/

private lemma exists_inv_prime_pow_lt {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ((p : ℝ) ^ n)⁻¹ < ε := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hpR
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  refine ⟨n₀ + 1, Nat.succ_le_succ (Nat.zero_le n₀), ?_⟩
  have hle : ((p : ℝ)⁻¹) ^ (n₀ + 1) ≤ ((p : ℝ)⁻¹) ^ n₀ :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg p)) hinv_lt.le (Nat.le_succ n₀)
  simpa [inv_pow] using lt_of_le_of_lt hle hn₀

/-- For any prime $p$ and $\varepsilon > 0$, there exists a nontrivial finite abelian group $A$
satisfying $0 < \mathrm{Prob}_p(A) < \varepsilon$. -/
theorem exists_commGroup_rootProb_lt {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (_ : Nontrivial A),
      0 < rootProb p A ∧ rootProb p A < ε := by
  obtain ⟨k, _, hk_lt⟩ := exists_inv_prime_pow_lt hp hε
  have hmem : ((p : ℝ) ^ k)⁻¹ ∈ abelianRootProbSet p := by
    rw [abelianRootProbSet_eq_range_inv_pow hp]
    exact ⟨k, rfl⟩
  obtain ⟨A, hComm, hFin, hNt, hprob⟩ := (mem_abelianRootProbSet_iff).mp hmem
  exact ⟨A, hComm, hFin, hNt, hprob ▸ rootProb_pos p A, hprob ▸ hk_lt⟩

/-- For any prime $p$, $0$ lies in the closure of `abelianRootProbSet p`. -/
theorem zero_mem_closure_abelianRootProbSet {p : ℕ} (hp : p.Prime) :
    (0 : ℝ) ∈ closure (abelianRootProbSet p) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨A, hComm, hFin, hNt, hpos, hlt⟩ := exists_commGroup_rootProb_lt hp hε
  refine ⟨rootProb p A, ⟨A, hComm, hFin, hNt, rfl⟩, ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos]
  exact hlt

/-! ### 2. The Affine Frobenius Group $\mathrm{AGL}_1(\mathbb{F}_{p^n})$ -/

/-- Multiplication by units of $\mathbb{F}_{p^n}$, viewed as automorphisms of the additive group
$\mathrm{Multiplicative}\;(\mathrm{GaloisField}\;p\;n)$. -/
noncomputable abbrev affineAction (p n : ℕ) [Fact p.Prime] :
    (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)) :=
  TauCeti.affineAction (GaloisField p n)

/-- Definitional expansion of `affineAction`. -/
theorem affineAction_def (p n : ℕ) [Fact p.Prime] (u : (GaloisField p n)ˣ) :
    affineAction p n u = (DistribMulAction.toAddEquiv (GaloisField p n) u).toMultiplicative := by
  ext x
  apply Multiplicative.toAdd.injective
  simp [TauCeti.affineAction_apply_toAdd, DistribMulAction.toAddEquiv, Units.smul_def]

/-- Evaluation of `affineAction p n u x` as multiplication by `(u : GaloisField p n)`. -/
theorem affineAction_apply (p n : ℕ) [Fact p.Prime] (u : (GaloisField p n)ˣ)
    (x : Multiplicative (GaloisField p n)) :
    affineAction p n u x = Multiplicative.ofAdd ((u : GaloisField p n) * x.toAdd) := by
  apply Multiplicative.toAdd.injective
  simp [TauCeti.affineAction_apply_toAdd]

/-- Additive-coordinate evaluation of `affineAction`. -/
theorem affineAction_apply_toAdd (p n : ℕ) [Fact p.Prime] (u : (GaloisField p n)ˣ)
    (x : Multiplicative (GaloisField p n)) :
    (affineAction p n u x).toAdd = (u : GaloisField p n) * x.toAdd :=
  TauCeti.affineAction_apply_toAdd u x

/-- The one-dimensional affine group $\mathrm{AGL}_1(\mathbb{F}_{p^n})$ realized as the
canonical `TauCeti.AffineGroup (GaloisField p n)`. -/
abbrev affineGroup (p n : ℕ) [Fact p.Prime] : Type :=
  TauCeti.AffineGroup (GaloisField p n)

/-- `affineGroup p n` is finite for every prime $p$ and $n \in \mathbb{N}$. -/
theorem finite_affineGroup (p n : ℕ) [Fact p.Prime] : Finite (affineGroup p n) :=
  inferInstance

/-- For a prime $p$ and $n \ge 1$, $|\mathrm{AGL}_1(\mathbb{F}_{p^n})| = p^n (p^n - 1)$. -/
theorem natCard_affineGroup (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (affineGroup p n) = p ^ n * (p ^ n - 1) := by
  rw [TauCeti.card_affineGroup, GaloisField.card p n (by omega)]

/-- The translation subgroup of $\mathrm{AGL}_1(\mathbb{F}_{p^n})$ ($n \ge 1$) as an explicit
Sylow $p$-subgroup. -/
noncomputable def affineGroupSylow (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Sylow p (affineGroup p n) :=
  let P := TauCeti.affineTranslationSubgroup (GaloisField p n)
  IsPGroup.toSylow (P := P)
    (IsPGroup.of_card (n := n) (by
      rw [TauCeti.card_affineTranslationSubgroup, GaloisField.card p n (by omega)]))
    (by
      have hp : p.Prime := Fact.out
      have hcardP : Nat.card P = p ^ n := by
        rw [TauCeti.card_affineTranslationSubgroup, GaloisField.card p n (by omega)]
      have hcard_mul : Nat.card P * P.index = Nat.card (affineGroup p n) :=
        Subgroup.card_mul_index P
      rw [hcardP, natCard_affineGroup p n hn] at hcard_mul
      have hpow_pos : 0 < p ^ n := pow_pos hp.pos n
      have hidx : P.index = p ^ n - 1 := Nat.eq_of_mul_eq_mul_left hpow_pos hcard_mul
      rw [hidx]
      intro hdvd
      have hp_dvd_pow : p ∣ p ^ n := dvd_pow_self p (by omega)
      have hdvd_one : p ∣ 1 := by
        have hsub : p ^ n - (p ^ n - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hp_dvd_pow hdvd
      exact hp.not_dvd_one hdvd_one)

/-- The underlying subgroup of `affineGroupSylow p n hn` is the range of
`SemidirectProduct.inl`. -/
theorem coe_affineGroupSylow (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (affineGroupSylow p n hn : Subgroup (affineGroup p n)) =
      (SemidirectProduct.inl : Multiplicative (GaloisField p n) →* affineGroup p n).range := by
  ext x
  change x ∈ TauCeti.affineTranslationSubgroup (GaloisField p n) ↔ _
  rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.range_inl_eq_ker_rightHom]
  rfl

/-- An element of `affineGroup p n` lies in `affineGroupSylow p n hn` if and only
if its linear coordinate is `1`. -/
@[simp, grind =]
theorem mem_affineGroupSylow_iff (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (x : affineGroup p n) :
    x ∈ affineGroupSylow p n hn ↔ x.right = 1 :=
  TauCeti.mem_affineTranslationSubgroup_iff x

/-- The Sylow $p$-subgroup `affineGroupSylow p n hn` has cardinality $p^n$. -/
theorem natCard_affineGroupSylow (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (affineGroupSylow p n hn) = p ^ n := by
  change Nat.card (TauCeti.affineTranslationSubgroup (GaloisField p n)) = p ^ n
  rw [TauCeti.card_affineTranslationSubgroup, GaloisField.card p n (by omega)]

/-- `affineGroupSylow p n hn` is abelian. -/
theorem isMulCommutative_affineGroupSylow (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    IsMulCommutative (affineGroupSylow p n hn) :=
  ⟨⟨fun x y ↦ by
    apply Subtype.ext
    have hx : (x : affineGroup p n).right = 1 := (mem_affineGroupSylow_iff p n hn x.1).mp x.2
    have hy : (y : affineGroup p n).right = 1 := (mem_affineGroupSylow_iff p n hn y.1).mp y.2
    change (x : affineGroup p n) * (y : affineGroup p n) =
      (y : affineGroup p n) * (x : affineGroup p n)
    apply SemidirectProduct.ext
    · simp [hx, hy, mul_comm]
    · simp [hx, hy]⟩⟩

/-- `affineGroupSylow p n hn` has exponent dividing $p$ (so it is elementary abelian). -/
theorem exponent_affineGroupSylow_dvd (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Monoid.exponent (affineGroupSylow p n hn) ∣ p := by
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ ?_
  apply Subtype.ext
  have hx1 : (x : affineGroup p n).right = 1 := (mem_affineGroupSylow_iff p n hn x.1).mp x.2
  have hinl : SemidirectProduct.inl (x : affineGroup p n).left = (x : affineGroup p n) :=
    SemidirectProduct.ext rfl hx1.symm
  change (x : affineGroup p n) ^ p = 1
  rw [← hinl, ← map_pow]
  have hpow_left : (x : affineGroup p n).left ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [hpow_left, map_one]

private lemma affineGroup_pow_eq (p n : ℕ) [Fact p.Prime]
    (v : Multiplicative (GaloisField p n)) (a : (GaloisField p n)ˣ) (k : ℕ) :
    (SemidirectProduct.inl v * SemidirectProduct.inr a : affineGroup p n) ^ k =
      SemidirectProduct.inl
        (Multiplicative.ofAdd ((∑ i ∈ Finset.range k, (a : GaloisField p n) ^ i) * v.toAdd)) *
        SemidirectProduct.inr (a ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_range_succ, pow_succ]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        TauCeti.affineAction_apply_toAdd, toAdd_mul, toAdd_ofAdd, toAdd_one,
        Units.val_one, Units.val_pow_eq_pow_val, one_mul, mul_zero, add_zero]
      ring
    · simp

/-- An element $x \in \mathrm{AGL}_1(\mathbb{F}_{p^n})$ ($n \ge 1$) has a $p$-th root in
$\mathrm{AGL}_1(\mathbb{F}_{p^n})$ if and only if $x.\mathrm{right} \ne 1$ or $x.\mathrm{left} = 1$.
-/
theorem mem_powImage_affineGroup_iff (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (x : affineGroup p n) :
    x ∈ Monoid.powImage p (affineGroup p n) ↔ x.right ≠ 1 ∨ x.left = 1 := by
  have hp : p.Prime := Fact.out
  have hcardU : Nat.card (GaloisField p n)ˣ = p ^ n - 1 := by
    rw [Nat.card_units, GaloisField.card p n (by omega)]
  have hpow_pn : ∀ u : (GaloisField p n)ˣ, u ^ (p ^ n) = u := fun u ↦ by
    have hpos : 1 ≤ p ^ n := pow_pos hp.pos n
    calc
      u ^ (p ^ n) = u ^ ((p ^ n - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = u ^ (p ^ n - 1) * u := pow_succ u (p ^ n - 1)
      _ = 1 * u := by rw [← hcardU, pow_card_eq_one']
      _ = u := one_mul u
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y.right ^ p = 1
    · right
      have hy_one : y.right = 1 := by
        have hcop : p.Coprime (p ^ n - 1) := by
          refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hp_dvd : p ∣ p ^ n := dvd_pow_self p (by omega)
          have hpos : 1 ≤ p ^ n := pow_pos hp.pos n
          have hdvd_one : p ∣ 1 := by
            have hsub : p ^ n - (p ^ n - 1) = 1 := by omega
            rw [← hsub]
            exact Nat.dvd_sub hp_dvd hdvd
          exact hp.not_dvd_one hdvd_one
        have hdvd1 : orderOf y.right ∣ p := orderOf_dvd_of_pow_eq_one hy
        have hdvd2 : orderOf y.right ∣ p ^ n - 1 :=
          orderOf_dvd_of_pow_eq_one (hcardU ▸ pow_card_eq_one' (x := y.right))
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd1 hdvd2))
      have hy_eq : y = SemidirectProduct.inl y.left * SemidirectProduct.inr y.right :=
        (SemidirectProduct.inl_left_mul_inr_right y).symm
      rw [hy_eq, affineGroup_pow_eq, hy_one]
      simp [CharP.cast_eq_zero]
    · left
      have hr : (y ^ p).right = y.right ^ p :=
        map_pow SemidirectProduct.rightHom y p
      rw [hr]
      exact hy
  · intro hx
    let b : (GaloisField p n)ˣ := x.right
    let a : (GaloisField p n)ˣ := b ^ (p ^ (n - 1))
    have hap : a ^ p = b := by
      dsimp only [a]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn]
      exact hpow_pn b
    rcases hx with hright | hleft
    · have ha1 : a ≠ 1 := fun ha ↦ hright <| by
        change b = 1
        rw [← hap, ha, one_pow]
      have ha_sub : (a : GaloisField p n) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h)
      have hb_sub : (b : GaloisField p n) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hright (Units.ext h)
      let S : GaloisField p n := ∑ i ∈ Finset.range p, (a : GaloisField p n) ^ i
      have hgeom : S * ((a : GaloisField p n) - 1) = (b : GaloisField p n) - 1 := by
        dsimp only [S]
        rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, hap]
      have hS_ne : S ≠ 0 := fun hS ↦ hb_sub (by rw [← hgeom, hS, zero_mul])
      let v : Multiplicative (GaloisField p n) := Multiplicative.ofAdd (S⁻¹ * x.left.toAdd)
      refine ⟨SemidirectProduct.inl v * SemidirectProduct.inr a, ?_⟩
      rw [affineGroup_pow_eq, hap]
      have hv_eq : Multiplicative.ofAdd (S * v.toAdd) = x.left := by
        apply Multiplicative.toAdd.injective
        simp only [v, toAdd_ofAdd]
        rw [← mul_assoc, mul_inv_cancel₀ hS_ne, one_mul]
      rw [hv_eq]
      exact SemidirectProduct.inl_left_mul_inr_right x
    · refine ⟨SemidirectProduct.inr a, ?_⟩
      rw [← map_pow, hap]
      exact SemidirectProduct.ext hleft.symm rfl

/-- For every prime $p$ and $n \ge 1$, $\mathrm{Prob}_p(\mathrm{AGL}_1(\mathbb{F}_{p^n})) =
1 - p^{-n}$. -/
theorem rootProb_affineGroup (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    rootProb p (affineGroup p n) = 1 - ((p : ℝ) ^ n)⁻¹ := by
  have hp : p.Prime := Fact.out
  let _ : Finite (affineGroup p n) := finite_affineGroup p n
  let img := Monoid.powImage p (affineGroup p n)
  let eCompl : ↥imgᶜ ≃ ↥(({0} : Set (GaloisField p n))ᶜ) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.left.toAdd, fun h0 ↦ hx <| by
        rw [mem_powImage_affineGroup_iff p n hn]
        right
        exact Multiplicative.toAdd.injective (by simpa using h0)⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨⟨Multiplicative.ofAdd a, 1⟩, fun hx ↦ by
        rw [mem_powImage_affineGroup_iff p n hn] at hx
        rcases hx with hr | hl
        · exact hr rfl
        · apply ha
          simpa using congrArg Multiplicative.toAdd hl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hx' : ¬ (x.right ≠ 1 ∨ x.left = 1) :=
          fun h ↦ hx ((mem_powImage_affineGroup_iff p n hn x).mpr h)
        have hright : x.right = 1 := by
          by_contra hne
          exact hx' (Or.inl hne)
        exact SemidirectProduct.ext (ofAdd_toAdd x.left) hright.symm
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (toAdd_ofAdd a) }
  have hcompl_card : imgᶜ.ncard = p ^ n - 1 := by
    have hsum := Set.ncard_add_ncard_compl ({0} : Set (GaloisField p n))
    rw [Set.ncard_singleton, GaloisField.card p n (by omega)] at hsum
    rw [← Nat.card_coe_set_eq, Nat.card_congr eCompl, Nat.card_coe_set_eq]
    omega
  have himg_sum := Set.ncard_add_ncard_compl img
  rw [natCard_affineGroup p n hn, hcompl_card] at himg_sum
  have hpn_ge : 2 ≤ p ^ n :=
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have himg_card : Nat.card img = (p ^ n - 1) * (p ^ n - 1) := by
    rw [Nat.card_coe_set_eq]
    have hmul_sub : p ^ n * (p ^ n - 1) = (p ^ n - 1) * (p ^ n - 1) + (p ^ n - 1) := by
      calc
        p ^ n * (p ^ n - 1) = ((p ^ n - 1) + 1) * (p ^ n - 1) := by
            rw [Nat.sub_add_cancel (by omega)]
        _ = (p ^ n - 1) * (p ^ n - 1) + (p ^ n - 1) := by ring
    omega
  rw [rootProb_def, himg_card, natCard_affineGroup p n hn]
  have hpnR_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hsubR_ne : ((p ^ n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : p ^ n - 1 ≠ 0)
  push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ n)]
  have hsub_ne : (p : ℝ) ^ n - 1 ≠ 0 := by
    simpa [Nat.cast_sub (by omega : 1 ≤ p ^ n)] using hsubR_ne
  field_simp [hpnR_ne, hsub_ne]

/-! ### 3. One as an Accumulation Point for Root Probabilities -/

/-- Repaired fixed-group form of the near-$1$ bound: if $R$ is a Sylow $p$-subgroup of a finite
group $S$ with $\mathrm{Prob}_p(S) = 1 - |R|^{-1}$ and $|R|^{-1} < \varepsilon$, then
$1 - \varepsilon < \mathrm{Prob}_p(S) < 1$. -/
theorem one_sub_lt_rootProb_of_sylow {p : ℕ} {S : Type*} [Group S] [Finite S] (R : Sylow p S)
    (hprob : rootProb p S = 1 - (Nat.card R : ℝ)⁻¹) {ε : ℝ} (hε : (Nat.card R : ℝ)⁻¹ < ε) :
    1 - ε < rootProb p S ∧ rootProb p S < 1 := by
  have hR_pos : (0 : ℝ) < (Nat.card R : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  rw [hprob]
  exact ⟨sub_lt_sub_left hε 1, sub_lt_self 1 hR_pos⟩

/-- Counterexample showing that the fixed-group statement fails if $|R|^{-1} < \varepsilon$ is
weakened to $0 < \varepsilon$: for every prime $p$, $\mathrm{AGL}_1(\mathbb{F}_p)$ has an
elementary abelian Sylow $p$-subgroup $R$ of order $p$ and $\mathrm{Prob}_p = 1 - |R|^{-1}$, yet
taking $\varepsilon = (2p)^{-1} > 0$ violates $1 - \varepsilon < \mathrm{Prob}_p$. -/
theorem not_one_sub_lt_rootProb_affineGroup_one {p : ℕ} (hp : p.Prime) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (R : Sylow p S) (ε : ℝ),
      IsMulCommutative R ∧ Monoid.exponent R ∣ p ∧
        rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ ∧ 0 < ε ∧ ¬ (1 - ε < rootProb p S) := by
  have : Fact p.Prime := ⟨hp⟩
  let S := affineGroup p 1
  let R := affineGroupSylow p 1 (le_refl 1)
  have hcardR : Nat.card R = p := by
    simpa [pow_one] using natCard_affineGroupSylow p 1 (le_refl 1)
  have hprob : rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ := by
    rw [rootProb_affineGroup p 1 (le_refl 1), hcardR, pow_one]
  refine ⟨S, inferInstance, finite_affineGroup p 1, R, ((2 : ℝ) * p)⁻¹,
    isMulCommutative_affineGroupSylow p 1 (le_refl 1),
    exponent_affineGroupSylow_dvd p 1 (le_refl 1), hprob, ?_, ?_⟩
  · have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  · rw [hprob, hcardR, not_lt, sub_le_sub_iff_left]
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    exact inv_anti₀ hpR (by linarith)

/-- Existential accumulation-point form near $1$: for any prime $p$ and $\varepsilon > 0$, there
exists a finite group $S$ with an elementary abelian Sylow $p$-subgroup $R$ such that
$\mathrm{Prob}_p(S) = 1 - |R|^{-1}$ and $1 - \varepsilon < \mathrm{Prob}_p(S) < 1$. -/
theorem exists_group_one_sub_lt_rootProb {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (R : Sylow p S),
      IsMulCommutative R ∧ Monoid.exponent R ∣ p ∧
        rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ ∧ 1 - ε < rootProb p S ∧ rootProb p S < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn, hn_lt⟩ := exists_inv_prime_pow_lt hp hε
  let S := affineGroup p n
  let _ : Finite S := finite_affineGroup p n
  let R := affineGroupSylow p n hn
  have hcardR : Nat.card R = p ^ n := natCard_affineGroupSylow p n hn
  have hprob : rootProb p S = 1 - (Nat.card R : ℝ)⁻¹ := by
    rw [rootProb_affineGroup p n hn, hcardR]
    push_cast
    rfl
  have hεR : (Nat.card R : ℝ)⁻¹ < ε := by
    rw [hcardR]
    push_cast
    exact hn_lt
  obtain ⟨h1, h2⟩ := one_sub_lt_rootProb_of_sylow R hprob hεR
  exact ⟨S, inferInstance, finite_affineGroup p n, R,
    isMulCommutative_affineGroupSylow p n hn,
    exponent_affineGroupSylow_dvd p n hn, hprob, h1, h2⟩

/-- For any prime $p$, $1$ lies in the closure of `rootProbSet p`. -/
theorem one_mem_closure_rootProbSet {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) ∈ closure (rootProbSet p) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hGrp, hFin, _, _, _, _, hlow, hhigh⟩ := exists_group_one_sub_lt_rootProb hp hε
  refine ⟨rootProb p S, ⟨S, hGrp, hFin, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hhigh)]
  linarith

/-! ### 4. Density of `rootProbSet p` in `[0, 1]` -/

/-- For every exponent $r \in \mathbb{N}$, $1 \in \mathrm{rootProbSet}\;r$ (realized by `Unit`). -/
theorem one_mem_rootProbSet (r : ℕ) : (1 : ℝ) ∈ rootProbSet r := by
  refine ⟨Unit, inferInstance, inferInstance, ?_⟩
  exact rootProb_of_subsingleton r Unit

/-- For any prime $p$, any $x \in [0, 1]$, and any $\varepsilon > 0$, there exists
$t \in \mathrm{rootProbSet}\;p$ with $|t - x| < \varepsilon$. -/
theorem exists_rootProb_dist_lt_of_mem_Icc {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ rootProbSet p, |t - x| < ε := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · obtain ⟨A, hComm, hFin, _, hpos, hlt⟩ := exists_commGroup_rootProb_lt hp hε
    exact ⟨rootProb p A, rootProb_mem_rootProbSet p A, by simpa [abs_of_pos hpos] using hlt⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact ⟨1, one_mem_rootProbSet p, by simpa using hε⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨n, hn, hn_lt⟩ := exists_inv_prime_pow_lt hp hε
      let G := affineGroup p n
      let _ : Finite G := finite_affineGroup p n
      let α : ℝ := rootProb p G
      have hα_eq : α = 1 - ((p : ℝ) ^ n)⁻¹ := rootProb_affineGroup p n hn
      have hα_pos : 0 < α := rootProb_pos p G
      have hα_lt : α < 1 := by
        have hpn_pos : (0 : ℝ) < ((p : ℝ) ^ n)⁻¹ :=
          inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hp.pos) n)
        linarith
      have htend : Filter.Tendsto (fun k : ℕ ↦ α ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend x hx0
      have hex_le : ∃ k : ℕ, α ^ k ≤ x := by
        refine ⟨N, ?_⟩
        have hdist := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hα_pos N)] at hdist
        exact hdist.le
      classical
      let k : ℕ := Nat.find hex_le
      have hk_le : α ^ k ≤ x := Nat.find_spec hex_le
      have hk_ne : k ≠ 0 := by
        intro hk0
        have h0 : α ^ 0 ≤ x := hk0 ▸ hk_le
        rw [pow_zero] at h0
        linarith
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
      have hk_gt : x < α ^ (k - 1) := by
        have hnot : ¬ (α ^ (k - 1) ≤ x) := Nat.find_min hex_le (Nat.sub_lt hk_pos Nat.one_pos)
        exact lt_of_not_ge hnot
      have hpow_le_one : α ^ (k - 1) ≤ 1 := pow_le_one₀ hα_pos.le hα_lt.le
      have h1_sub_α : 1 - α = ((p : ℝ) ^ n)⁻¹ := by linarith
      have hdist_lt : |α ^ k - x| < ε := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_le)]
        calc
          x - α ^ k < α ^ (k - 1) - α ^ k := sub_lt_sub_right hk_gt (α ^ k)
          _ = α ^ (k - 1) * (1 - α) := by
              conv_lhs => rhs; rw [← Nat.sub_add_cancel hk_pos, pow_succ]
              ring
          _ ≤ 1 * (1 - α) := mul_le_mul_of_nonneg_right hpow_le_one (sub_nonneg.mpr hα_lt.le)
          _ = ((p : ℝ) ^ n)⁻¹ := by rw [one_mul, h1_sub_α]
          _ < ε := hn_lt
      have hmem_T : α ^ k ∈ rootProbSet p := by
        have hpi : rootProb p (Fin k → G) = α ^ k := by
          rw [rootProb_pi]
          simp [α]
        rw [← hpi]
        exact rootProb_mem_rootProbSet p (Fin k → G)
      exact ⟨α ^ k, hmem_T, hdist_lt⟩

/-- For any prime $p$, $[0, 1] \subseteq \overline{\mathrm{rootProbSet}\;p}$. -/
theorem Icc_subset_closure_rootProbSet {p : ℕ} (hp : p.Prime) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (rootProbSet p) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, hdist⟩ := exists_rootProb_dist_lt_of_mem_Icc hp hx hε
  exact ⟨t, ht, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩

/-- For any prime $p$, the closure of `rootProbSet p` in $\mathbb{R}$ equals $[0, 1]$. -/
theorem closure_rootProbSet_eq_Icc {p : ℕ} (hp : p.Prime) :
    closure (rootProbSet p) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ (Icc_subset_closure_rootProbSet hp)
  exact isClosed_Icc.closure_subset_iff.mpr
    (rootProbSet_subset_Ioc.trans Set.Ioc_subset_Icc_self)

end Papers.arxiv_1008_2055
