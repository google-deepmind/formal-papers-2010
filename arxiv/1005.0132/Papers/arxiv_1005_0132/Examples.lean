module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongduo Wang and Dejun Wu, "When an S-closed submodule is a direct summand", arXiv:1005.0132 (v1),
https://arxiv.org/abs/1005.0132v1. Original paper copyright (c) 2010 Yongduo Wang and Dejun Wu,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1005_0132.DirectSums

/-!
# Counterexamples and Separation Witnesses for CLS-Modules and Extending Direct Sums

This module formalizes the abelian-group, composition-series, uniserial, and second-singular
counterexamples from Sections 2 and 3 of Wang–Wu (`arXiv:1005.0132v1`), together with concrete
intended-domain separation witnesses for the direct-sum theorems in `DirectSums.lean`:

1. **Divisible abelian groups plus primary cyclic groups**: uniformity of `ZMod (p ^ n)` over `ℤ`,
   Goldie-extending and `CLS` structure of `M₁ × ZMod (p ^ n)` for any divisible `M₁`, failure of
   `Module.IsExtending` for nontrivial torsion-free `M₁`, and specialization to `ℚ × ZMod (p ^ n)`.
2. **Composition-factor sums and uniserial counterexamples**: Goldie-extending and `CLS` permanence
   of `M₁ × M₂` when `M₂` sums the factors of any `CompositionSeries (Submodule R M₁)`, uniqueness
   of `⊥ ⋖ V ⋖ U ⋖ ⊤` for uniserial `M`, failure of `Module.IsExtending` on
   `M × (U ⧸ V.comap U.subtype)`, and instantiation on `ZMod 8` and `ZMod 8 × ZMod 2` over `ℤ`.
3. **Refutation of Tercan's second-singular extending claim**: uniformity of `ℚ` over `ℤ`,
   extending structure of `Module.secondSingularSubmodule ℤ (ℚ × ZMod (p ^ n))`, failure of
   `Module.IsExtending ℤ (ℚ × ZMod (p ^ n))` and of `ℚ`-injectivity of `Z₂(ZMod (p ^ n))`, and
   strict separation `Z(R) < Z₂(R)` on `R = ZMod (p ^ n)` (`2 ≤ n`).
4. **Intended-domain witnesses**: `ZMod 2 × ZMod 4`, `ℚ × ZMod 4`, and `(ℚ ⧸ (1 : Submodule ℤ ℚ)) ×
   ℤ` over `ℤ`.

## Main declarations

- `isUniform_int_zmod_pow`, `isGoldieExtending_int_divisible_prod_zmod_pow`,
  `isCLS_int_divisible_prod_zmod_pow`, `not_isExtending_int_divisible_prod_zmod_pow`,
  `isCLS_and_not_isExtending_int_rat_prod_zmod_pow`
- `isGoldieExtending_prod_compositionFactors`, `isGoldieExtending_prod_compositionFactors_rev`,
  `isCLS_prod_compositionFactors`, `isCLS_prod_compositionFactors_rev`
- `isUniform_of_uniserial`, `existsUnique_compositionSeries_of_uniserial`,
  `not_isExtending_prod_quotient_of_uniserial`,
  `isCLS_and_not_isExtending_int_zmod_eight_prod_quotient`,
  `isCLS_and_not_isExtending_int_zmod_eight_prod_zmod_two`
- `isUniform_int_rat`, `isExtending_secondSingularSubmodule_int_rat_prod_zmod_pow`,
  `singularSubmodule_lt_secondSingularSubmodule_zmod_pow_self`,
  `tercan_corollary_13_counterexample`,
  `not_isRelativelyInjective_secondSingularSubmodule_zmod_pow_rat`
- `isRelativelyOjective_int_zmod_two_zmod_four`,
  `isCLS_and_not_isRelEjective_int_zmod_two_prod_zmod_four`,
  `isCLS_and_not_isRelativelyOjective_int_rat_prod_zmod_four`,
  `isExtending_int_rat_mod_one_prod_int`

## Source correspondence

- `main.tex` (`arXiv:1005.0132v1`), Section 2 (`Preliminary results`):
  - Example 2.5 (`main.tex` lines 164–171): `isUniform_int_zmod_pow`, `isExtending_int_zmod_pow`,
    `isGoldieExtending_int_zmod_pow`, `isCLS_int_zmod_pow`,
    `isGoldieExtending_int_divisible_prod_zmod_pow`, `isCLS_int_divisible_prod_zmod_pow`,
    `not_isExtending_int_divisible_prod_zmod_pow_of_isTorsionFree`,
    `not_isExtending_int_divisible_prod_zmod_pow`, `isGoldieExtending_int_rat_prod_zmod_pow_of_pos`,
    `isCLS_int_rat_prod_zmod_pow_of_pos`, `not_isExtending_int_rat_prod_zmod_pow_of_pos`,
    `isCLS_int_rat_prod_zmod_pow`, `not_isExtending_int_rat_prod_zmod_pow`,
    `isCLS_and_not_isExtending_int_rat_prod_zmod_pow`.
  - Example 2.6 (`main.tex` lines 173–183): `isSimpleModule_compositionFactor`,
    `isGoldieExtending_prod_compositionFactors`, `isGoldieExtending_prod_compositionFactors_rev`,
    `isCLS_prod_compositionFactors`, `isCLS_prod_compositionFactors_rev`, `isUniform_of_uniserial`,
    `isExtending_of_uniserial`, `isGoldieExtending_of_uniserial`, `isCLS_of_uniserial`,
    `existsUnique_compositionSeries_of_uniserial`, `isGoldieExtending_prod_quotient_of_uniserial`,
    `isCLS_prod_quotient_of_uniserial`, `not_isExtending_prod_quotient_of_uniserial`,
    `isCLS_and_not_isExtending_prod_quotient_of_uniserial`,
    `not_isExtending_prod_quotient_of_covBy_of_uniserial`,
    `isCLS_and_not_isExtending_prod_quotient_of_covBy_of_uniserial`,
    `total_submodule_int_zmod_eight`, `bot_covBy_span_four_zmod_eight`,
    `span_four_covBy_span_two_zmod_eight`, `span_two_covBy_top_zmod_eight`,
    `isCLS_int_zmod_eight_prod_quotient`, `not_isExtending_int_zmod_eight_prod_quotient`,
    `isCLS_and_not_isExtending_int_zmod_eight_prod_quotient`,
    `isCLS_and_not_isExtending_int_zmod_eight_prod_zmod_two`.
- `main.tex` (`arXiv:1005.0132v1`), Section 3 (`Direct sums of CLS
  modules`):
  - Example 3.15 and refutation of Tercan `[8, Corollary 13]` (`main.tex` lines 456–472):
    `isUniform_int_rat`, `isExtending_int_rat`, `isSingular_int_zmod_pow`,
    `secondSingularSubmodule_int_zmod_pow_eq_top`,
    `singularSubmodule_lt_secondSingularSubmodule_zmod_pow_self`,
    `isExtending_secondSingularSubmodule_int_rat_prod_zmod_pow`,
    `tercan_corollary_13_counterexample`,
    `not_isRelativelyInjective_secondSingularSubmodule_zmod_pow_rat`.
  - Section 3 intended-domain separation witnesses (Theorem 3.2, Theorem 3.5, and
    Corollaries 3.11–3.14): `isRelativelyInjective_int_zmod_four_zmod_two`,
    `isRelativelyOjective_int_zmod_two_zmod_four`,
    `isCLS_and_not_isRelEjective_int_zmod_two_prod_zmod_four`,
    `not_isRelativelyOjective_int_rat_zmod_four`, `not_isRelOjective_int_zmod_four_rat`,
    `isCLS_and_not_isRelativelyOjective_int_rat_prod_zmod_four`, `nontrivial_rat_mod_one`,
    `injective_int_rat_mod_one`, `secondSingularSubmodule_int_rat_mod_one_eq_top`,
    `isExtending_int_rat_mod_one_prod_int`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_1005_0132

section PrivateHelpers
variable {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private def botProdTopEquiv : B ≃ₗ[R] ↥((⊥ : Submodule R A).prod (⊤ : Submodule R B)) where
  toFun b := ⟨(0, b), ⟨rfl, trivial⟩⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ha, _⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (smul_zero r).symm rfl)
end PrivateHelpers

/-! ### 1. Divisible abelian groups plus primary cyclic groups -/

section DivisibleProdZModPow

/-- For every prime `p` and positive exponent `n`, the primary cyclic group `ZMod (p ^ n)` is a
uniform `ℤ`-module. -/
theorem isUniform_int_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsUniform ℤ (ZMod (p ^ n)) := by
  have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.one_lt hn.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let s₀ : ZMod (p ^ n) := ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  have hs₀_ne : s₀ ≠ 0 := fun hs₀ ↦
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (pow_ne_zero (n - 1) hp.ne_zero))
      (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hn zero_lt_one))
      ((ZMod.natCast_eq_zero_iff (p ^ (n - 1)) (p ^ n)).mp hs₀)
  have hmem_s₀ : ∀ {I : Submodule ℤ (ZMod (p ^ n))}, I ≠ ⊥ → s₀ ∈ I := fun {I} hI ↦ by
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
    have hxval_ne : x.val ≠ 0 := fun hval ↦
      hx0 (by rw [← ZMod.natCast_zmod_val x, hval, Nat.cast_zero])
    obtain ⟨k, u, hnot_dvd, hval_eq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hxval_ne p hp.ne_one
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 ↦ hxval_ne (by simp [hval_eq, hu0])
    have hk_lt : k < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp <|
      calc p ^ k = p ^ k * 1 := (mul_one _).symm
        _ ≤ p ^ k * u := Nat.mul_le_mul_left (p ^ k) hu_pos
        _ = x.val := hval_eq.symm
        _ < p ^ n := ZMod.val_lt x
    have hcop : Nat.Coprime u (p ^ n) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right n
    let v : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime u hcop
    let w : ZMod (p ^ n) := (p ^ (n - 1 - k) : ℕ) * ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))
    have hwx : (w.val : ℤ) • x = s₀ := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      calc (p ^ (n - 1 - k) : ℕ) * ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * x
          = (p ^ (n - 1 - k) : ℕ) * ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
              ((x.val : ℕ) : ZMod (p ^ n)) := by rw [ZMod.natCast_zmod_val]
        _ = ((p ^ (n - 1 - k) * p ^ k : ℕ) : ZMod (p ^ n)) *
              (((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (v : ZMod (p ^ n))) := by
              rw [hval_eq, Nat.cast_mul, Nat.cast_mul, ← ZMod.coe_unitOfCoprime u hcop]; ring
        _ = s₀ := by
              rw [Units.inv_mul, mul_one, ← pow_add,
                Nat.sub_add_cancel (Nat.le_sub_one_of_lt hk_lt)]
    exact hwx ▸ I.smul_mem (w.val : ℤ) hxI
  exact Module.isUniform_iff_inf_ne_bot.mpr ⟨inferInstance, fun I J hI hJ ↦
    (Submodule.ne_bot_iff (I ⊓ J)).mpr ⟨s₀, ⟨hmem_s₀ hI, hmem_s₀ hJ⟩, hs₀_ne⟩⟩

/-- For every prime `p` and positive `n`, `ZMod (p ^ n)` is an extending `ℤ`-module. -/
theorem isExtending_int_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsExtending ℤ (ZMod (p ^ n)) := have := isUniform_int_zmod_pow hp hn; inferInstance

/-- For every prime `p` and positive `n`, `ZMod (p ^ n)` is a Goldie-extending `ℤ`-module. -/
theorem isGoldieExtending_int_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsGoldieExtending ℤ (ZMod (p ^ n)) :=
  have := isExtending_int_zmod_pow hp hn; inferInstance

/-- For every prime `p` and positive `n`, `ZMod (p ^ n)` is a `CLS`-module over `ℤ`. -/
theorem isCLS_int_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsCLS ℤ (ZMod (p ^ n)) :=
  have := isGoldieExtending_int_zmod_pow hp hn; isCLS_of_isGoldieExtending

/-- For any divisible `M₁`, prime `p`, and positive `n`, `M₁ × ZMod (p ^ n)` is Goldie-extending. -/
theorem isGoldieExtending_int_divisible_prod_zmod_pow {M₁ : Type*} [AddCommGroup M₁]
    [DivisibleBy M₁ ℤ] {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsGoldieExtending ℤ (M₁ × ZMod (p ^ n)) := by
  have : Module.Injective ℤ M₁ := (Module.Baer.of_divisible M₁).injective
  have : Module.IsGoldieExtending ℤ (ZMod (p ^ n)) := isGoldieExtending_int_zmod_pow hp hn
  exact isGoldieExtending_prod_of_isRelEjective
    (Module.IsRelativelyInjective.of_injective_of_small (ZMod (p ^ n))).isRelEjective

/-- For any divisible `M₁`, prime `p`, and positive `n`, `M₁ × ZMod (p ^ n)` is a `CLS`-module. -/
theorem isCLS_int_divisible_prod_zmod_pow {M₁ : Type*} [AddCommGroup M₁] [DivisibleBy M₁ ℤ]
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) : Module.IsCLS ℤ (M₁ × ZMod (p ^ n)) :=
  have := isGoldieExtending_int_divisible_prod_zmod_pow (M₁ := M₁) hp hn; isCLS_of_isGoldieExtending

/-- When `M₁` is a nontrivial torsion-free divisible `ℤ`-module (`[Module.IsTorsionFree ℤ M₁]`),
`M₁ × ZMod (p ^ n)` is not an extending `ℤ`-module for any prime `p` and positive `n`. -/
theorem not_isExtending_int_divisible_prod_zmod_pow_of_isTorsionFree {M₁ : Type*}
    [AddCommGroup M₁] [DivisibleBy M₁ ℤ] [Module.IsTorsionFree ℤ M₁] [Nontrivial M₁]
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    ¬ Module.IsExtending ℤ (M₁ × ZMod (p ^ n)) := by
  intro hExt
  set q : ℕ := p ^ n
  have : Fact (1 < q) := ⟨one_lt_pow₀ hp.one_lt hn.ne'⟩
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne_zero)
  have h1_ne : (1 : ZMod q) ≠ 0 := one_ne_zero
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M₁)
  let X : Submodule ℤ (M₁ × ZMod q) := Submodule.span ℤ {(m₀, (1 : ZMod q))}
  let T : Submodule ℤ (M₁ × ZMod q) := (⊥ : Submodule ℤ M₁).prod ⊤
  have hmem_T : ∀ x : M₁ × ZMod q, x ∈ T ↔ (q : ℤ) • x = 0 := fun ⟨m, z⟩ ↦ by
    have hqz : (q : ℤ) • z = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    simp only [T, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true,
      Prod.smul_mk, Prod.mk_eq_zero, hqz]
    exact ⟨fun hm ↦ by rw [hm, smul_zero], (smul_eq_zero_iff_right hq_ne).mp⟩
  obtain ⟨D, C, hDC, hXD, hess⟩ := Module.isExtending_iff.mp hExt X
  have hcompl_T : IsCompl (D.comap T.subtype) (C.comap T.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun t htD htC ↦
      Subtype.ext (Submodule.disjoint_def.mp hDC.disjoint t.1 htD htC),
      codisjoint_iff_le_sup.mpr fun ⟨t, htT⟩ _ ↦ ?_⟩
    obtain ⟨d, hdD, c, hcC, rfl⟩ :=
      Submodule.mem_sup.mp (hDC.sup_eq_top ▸ Submodule.mem_top : t ∈ D ⊔ C)
    have hq_sum : (q : ℤ) • d + (q : ℤ) • c = 0 := by rw [← smul_add]; exact (hmem_T _).mp htT
    have hqd0 : (q : ℤ) • d = 0 := Submodule.disjoint_def.mp hDC.disjoint _
      (D.smul_mem q hdD) (eq_neg_of_add_eq_zero_left hq_sum ▸ C.neg_mem (C.smul_mem q hcC))
    have hqc0 : (q : ℤ) • c = 0 := by rwa [hqd0, zero_add] at hq_sum
    exact Submodule.mem_sup.mpr ⟨⟨d, (hmem_T d).mpr hqd0⟩, hdD, ⟨c, (hmem_T c).mpr hqc0⟩, hcC, rfl⟩
  let eT : ZMod q ≃ₗ[ℤ] T := botProdTopEquiv
  let P₁ : Submodule ℤ (ZMod q) := Submodule.orderIsoMapComap eT.symm (D.comap T.subtype)
  let P₂ : Submodule ℤ (ZMod q) := Submodule.orderIsoMapComap eT.symm (C.comap T.subtype)
  have hcompl_zmod : IsCompl P₁ P₂ := (Submodule.orderIsoMapComap eT.symm).isCompl_iff.mp hcompl_T
  have hbot_or_bot : P₁ = ⊥ ∨ P₂ = ⊥ := by
    by_contra! hne
    exact (Module.isUniform_iff_not_disjoint.mp (isUniform_int_zmod_pow hp hn)).2
      hne.1 hne.2 hcompl_zmod.disjoint
  rcases hbot_or_bot with hD_bot | hC_bot
  · have hTC : T ≤ C := fun t htT ↦ by
      have htop : P₂ = ⊤ := by simpa [hD_bot] using hcompl_zmod.sup_eq_top
      obtain ⟨u, huC, hu_eq⟩ := Submodule.mem_map.mp (show eT.symm ⟨t, htT⟩ ∈ P₂ by simp [htop])
      have hut : u.1 = t := congrArg Subtype.val (eT.symm.injective hu_eq)
      exact hut ▸ huC
    obtain ⟨d, hdD, c, hcC, hwc⟩ := Submodule.mem_sup.mp
      (hDC.sup_eq_top ▸ Submodule.mem_top : (DivisibleBy.div m₀ (q : ℤ), (0 : ZMod q)) ∈ D ⊔ C)
    have hdiff_D : (m₀, (1 : ZMod q)) - (q : ℤ) • d ∈ D :=
      sub_mem (hXD (Submodule.mem_span_singleton_self _)) (D.smul_mem q hdD)
    have hdiff_eq : (m₀, (1 : ZMod q)) - (q : ℤ) • d = (0, (1 : ZMod q)) + (q : ℤ) • c := by
      have hq_wc : (q : ℤ) • d + (q : ℤ) • c = (m₀, 0) := by
        rw [← smul_add, hwc, Prod.smul_mk, DivisibleBy.div_cancel m₀ hq_ne, smul_zero]
      rw [eq_sub_of_add_eq hq_wc]; ext <;> simp
    have hdiff0 := Submodule.disjoint_def.mp hDC.disjoint _ hdiff_D
      (hdiff_eq ▸ add_mem (hTC ⟨rfl, trivial⟩) (C.smul_mem q hcC))
    have h1_eq : (1 : ZMod q) = (q : ℤ) • d.2 := (Prod.mk.inj (sub_eq_zero.mp hdiff0)).2
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at h1_eq; exact h1_ne h1_eq
  · have hTD : T ≤ D := fun t htT ↦ by
      have htop : P₁ = ⊤ := by simpa [hC_bot] using hcompl_zmod.sup_eq_top
      obtain ⟨u, huD, hu_eq⟩ := Submodule.mem_map.mp (show eT.symm ⟨t, htT⟩ ∈ P₁ by simp [htop])
      have hut : u.1 = t := congrArg Subtype.val (eT.symm.injective hu_eq)
      exact hut ▸ huD
    obtain ⟨r, hrX, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess ((0 : M₁), (1 : ZMod q))
      (hTD ⟨rfl, trivial⟩) (fun h ↦ h1_ne (Prod.mk.inj h).2)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hrX
    have hk0 : k = 0 := (smul_eq_zero_iff_left hm₀).mp (by simpa using (Prod.mk.inj hk).1)
    rw [hk0, zero_smul] at hk; exact hr0 hk.symm

/-- When `M₁` is a nontrivial torsion-free divisible abelian group (`[NoZeroSMulDivisors ℤ M₁]`),
`M₁ × ZMod (p ^ n)` is not an extending `ℤ`-module for any prime `p` and positive `n`. -/
theorem not_isExtending_int_divisible_prod_zmod_pow {M₁ : Type*} [AddCommGroup M₁]
    [DivisibleBy M₁ ℤ] [NoZeroSMulDivisors ℤ M₁] [Nontrivial M₁]
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    ¬ Module.IsExtending ℤ (M₁ × ZMod (p ^ n)) :=
  not_isExtending_int_divisible_prod_zmod_pow_of_isTorsionFree hp hn

/-- For every prime `p` and positive `n`, `ℚ × ZMod (p ^ n)` is Goldie-extending over `ℤ`. -/
theorem isGoldieExtending_int_rat_prod_zmod_pow_of_pos {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsGoldieExtending ℤ (ℚ × ZMod (p ^ n)) :=
  isGoldieExtending_int_divisible_prod_zmod_pow hp hn

/-- For every prime `p` and positive `n`, `ℚ × ZMod (p ^ n)` is a `CLS`-module over `ℤ`. -/
theorem isCLS_int_rat_prod_zmod_pow_of_pos {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Module.IsCLS ℤ (ℚ × ZMod (p ^ n)) := isCLS_int_divisible_prod_zmod_pow hp hn

/-- For every prime `p` and positive `n`, `ℚ × ZMod (p ^ n)` is not extending over `ℤ`. -/
theorem not_isExtending_int_rat_prod_zmod_pow_of_pos {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    ¬ Module.IsExtending ℤ (ℚ × ZMod (p ^ n)) := not_isExtending_int_divisible_prod_zmod_pow hp hn

/-- For every prime `p` and `2 ≤ n`, `ℚ × ZMod (p ^ n)` is a `CLS`-module over `ℤ`. -/
theorem isCLS_int_rat_prod_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    Module.IsCLS ℤ (ℚ × ZMod (p ^ n)) :=
  isCLS_int_rat_prod_zmod_pow_of_pos hp (Nat.zero_lt_of_lt hn)

/-- For every prime `p` and `2 ≤ n`, `ℚ × ZMod (p ^ n)` is not an extending `ℤ`-module. -/
theorem not_isExtending_int_rat_prod_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    ¬ Module.IsExtending ℤ (ℚ × ZMod (p ^ n)) :=
  not_isExtending_int_rat_prod_zmod_pow_of_pos hp (Nat.zero_lt_of_lt hn)

/-- Combined separation statement: for every prime `p` and `2 ≤ n`, `ℚ × ZMod (p ^ n)` is a
`CLS`-module over `ℤ` that is not extending (`CS`). -/
theorem isCLS_and_not_isExtending_int_rat_prod_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    Module.IsCLS ℤ (ℚ × ZMod (p ^ n)) ∧ ¬ Module.IsExtending ℤ (ℚ × ZMod (p ^ n)) :=
  ⟨isCLS_int_rat_prod_zmod_pow hp hn, not_isExtending_int_rat_prod_zmod_pow hp hn⟩

end DivisibleProdZModPow

/-! ### 2. Composition-factor sums and uniserial counterexamples -/

section CompositionFactors
variable {R M₁ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁]

/-- Every successive factor `s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype` of a submodule
composition series `s : CompositionSeries (Submodule R M₁)` is a simple left `R`-module. -/
theorem isSimpleModule_compositionFactor (s : CompositionSeries (Submodule R M₁))
    (i : Fin s.length) :
    IsSimpleModule R (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) :=
  (covBy_iff_quot_is_simple (s.step i).le).mp (s.step i)

private lemma isSemisimpleModule_directSum_fin {n : ℕ} (N : Fin n → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, IsSemisimpleModule R (N i)] :
    IsSemisimpleModule R (⨁ i : Fin n, N i) := by
  classical exact IsSemisimpleModule.congr (DFinsupp.linearEquivFunOnFintype (R := R) (M := N))

/-- If `M₁` is Goldie-extending and `s : CompositionSeries (Submodule R M₁)`, the product of `M₁`
with the ascending direct sum of the composition factors of `s` is Goldie-extending. -/
theorem isGoldieExtending_prod_compositionFactors [Module.IsGoldieExtending R M₁]
    (s : CompositionSeries (Submodule R M₁)) :
    Module.IsGoldieExtending R
      (M₁ × ⨁ i : Fin s.length, (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)) := by
  have (i : Fin s.length) := isSimpleModule_compositionFactor s i
  have := isSemisimpleModule_directSum_fin (R := R) fun i : Fin s.length ↦
    (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)
  exact isGoldieExtending_prod_of_isRelEjective IsSemisimpleModule.isRelEjective

/-- Descending-order Goldie-extending form for composition factors of `s`. -/
theorem isGoldieExtending_prod_compositionFactors_rev [Module.IsGoldieExtending R M₁]
    (s : CompositionSeries (Submodule R M₁)) :
    Module.IsGoldieExtending R (M₁ × ⨁ i : Fin s.length,
      (s (Fin.rev i).succ ⧸ (s (Fin.rev i).castSucc).comap (s (Fin.rev i).succ).subtype)) := by
  have (i : Fin s.length) := isSimpleModule_compositionFactor s (Fin.rev i)
  have := isSemisimpleModule_directSum_fin (R := R) fun i : Fin s.length ↦
    (s (Fin.rev i).succ ⧸ (s (Fin.rev i).castSucc).comap (s (Fin.rev i).succ).subtype)
  exact isGoldieExtending_prod_of_isRelEjective IsSemisimpleModule.isRelEjective

/-- If `M₁` is Goldie-extending and `s : CompositionSeries (Submodule R M₁)`, the product of `M₁`
with the ascending direct sum of the composition factors of `s` is a `CLS`-module. -/
theorem isCLS_prod_compositionFactors [Module.IsGoldieExtending R M₁]
    (s : CompositionSeries (Submodule R M₁)) :
    Module.IsCLS R
      (M₁ × ⨁ i : Fin s.length, (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)) :=
  have := isGoldieExtending_prod_compositionFactors s; isCLS_of_isGoldieExtending

/-- Descending-order `CLS` form for composition factors of `s`. -/
theorem isCLS_prod_compositionFactors_rev [Module.IsGoldieExtending R M₁]
    (s : CompositionSeries (Submodule R M₁)) :
    Module.IsCLS R (M₁ × ⨁ i : Fin s.length,
      (s (Fin.rev i).succ ⧸ (s (Fin.rev i).castSucc).comap (s (Fin.rev i).succ).subtype)) :=
  have := isGoldieExtending_prod_compositionFactors_rev s; isCLS_of_isGoldieExtending

end CompositionFactors

section UniserialCounterexample
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every nontrivial uniserial left `R`-module is uniform. -/
theorem isUniform_of_uniserial [Nontrivial M] (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) :
    Module.IsUniform R M :=
  Module.isUniform_iff_inf_ne_bot.mpr ⟨‹_›, fun I J hI hJ ↦ by
    rcases h_tot.total I J with hIJ | hJI
    · rwa [inf_eq_left.mpr hIJ]
    · rwa [inf_eq_right.mpr hJI]⟩

/-- Every uniserial left `R`-module is an extending module. -/
theorem isExtending_of_uniserial (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) :
    Module.IsExtending R M := by
  by_cases hnt : Nontrivial M
  · have := isUniform_of_uniserial h_tot; exact inferInstance
  · have := not_nontrivial_iff_subsingleton.mp hnt
    refine Module.isExtending_iff.mpr fun N ↦ ⟨⊤, ⊥, isCompl_top_bot, le_top, ?_⟩
    rw [Subsingleton.elim N ⊤, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top

/-- Every uniserial left `R`-module is Goldie-extending. -/
theorem isGoldieExtending_of_uniserial (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) :
    Module.IsGoldieExtending R M := have := isExtending_of_uniserial h_tot; inferInstance

/-- Every uniserial left `R`-module is a `CLS`-module. -/
theorem isCLS_of_uniserial (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) : Module.IsCLS R M :=
  have := isGoldieExtending_of_uniserial h_tot; isCLS_of_isGoldieExtending

/-- In a uniserial left `R`-module `M` with `⊥ ⋖ V`, `V ⋖ U`, and `U ⋖ ⊤`, there exists a unique
composition series of submodules from `⊥` to `⊤`, namely `[⊥, V, U, ⊤]`. -/
theorem existsUnique_compositionSeries_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M}
    (hV : ⊥ ⋖ V) (hVU : V ⋖ U) (hU : U ⋖ ⊤) :
    ∃! s : CompositionSeries (Submodule R M), s.head = ⊥ ∧ s.last = ⊤ := by
  have heq_four : ∀ I : Submodule R M, I = ⊥ ∨ I = V ∨ I = U ∨ I = ⊤ := fun I ↦ by
    rcases h_tot.total U I with hUI | hIU
    · exact Or.inr (Or.inr (hU.eq_or_eq hUI le_top))
    · rcases h_tot.total V I with hVI | hIV
      · exact Or.inr ((hVU.eq_or_eq hVI hIU).imp id Or.inl)
      · exact (hV.eq_or_eq bot_le hIV).imp id Or.inl
  let s₀ : CompositionSeries (Submodule R M) :=
    { length := 3, toFun := ![⊥, V, U, ⊤], step := fun i ↦ by fin_cases i; exacts [hV, hVU, hU] }
  refine ⟨s₀, ⟨rfl, rfl⟩, fun s ⟨hs_head, hs_last⟩ ↦ CompositionSeries.ext fun I ↦ ?_⟩
  have hlen : 0 < s.length := by
    by_contra! h0
    have hlast : s.last = s.head := by simp [RelSeries.last, RelSeries.head, Nat.le_zero.mp h0]
    exact (hV.lt.trans (hVU.lt.trans hU.lt)).ne (hs_head.symm.trans (hlast.symm.trans hs_last))
  have hs1 : s ⟨1, Nat.succ_lt_succ hlen⟩ = V := by
    have hcov : ⊥ ⋖ s ⟨1, Nat.succ_lt_succ hlen⟩ := hs_head ▸ s.step ⟨0, hlen⟩
    rcases heq_four (s ⟨1, Nat.succ_lt_succ hlen⟩) with h | h | h | h
    exacts [(hcov.lt.ne' h).elim, h, (hcov.2 hV.lt (h ▸ hVU.lt)).elim,
      (hcov.2 hV.lt (h ▸ hVU.lt.trans hU.lt)).elim]
  have hslast : s.eraseLast.last = U := by
    have hcov : s.eraseLast.last ⋖ ⊤ := hs_last ▸ s.isMaximal_eraseLast_last hlen
    rcases heq_four s.eraseLast.last with h | h | h | h
    exacts [(hcov.2 (h ▸ hV.lt.trans hVU.lt) hU.lt).elim, (hcov.2 (h ▸ hVU.lt) hU.lt).elim,
      h, (hcov.lt.ne h).elim]
  have hmem_s₀ : I ∈ s₀ ↔ I = ⊥ ∨ I = V ∨ I = U ∨ I = ⊤ := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun h ↦
      h.elim (fun hV' ↦ ⟨1, hV'.symm⟩) fun h ↦
        h.elim (fun hU' ↦ ⟨2, hU'.symm⟩) fun htop ↦ ⟨3, htop.symm⟩⟩
    fin_cases i
    exacts [Or.inl hi.symm, Or.inr (Or.inl hi.symm),
      Or.inr (Or.inr (Or.inl hi.symm)), Or.inr (Or.inr (Or.inr hi.symm))]
  rw [hmem_s₀]; refine ⟨fun _ ↦ heq_four I, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  exacts [hs_head ▸ s.head_mem, hs1 ▸ ⟨⟨1, Nat.succ_lt_succ hlen⟩, rfl⟩,
    hslast ▸ ((s.mem_eraseLast hlen).mp s.eraseLast.last_mem).2, hs_last ▸ s.last_mem]

/-- For a uniserial left `R`-module `M` and submodules `V ⋖ U` of `M`, the product
`M × (U ⧸ V.comap U.subtype)` is Goldie-extending. -/
theorem isGoldieExtending_prod_quotient_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M} (hVU : V ⋖ U) :
    Module.IsGoldieExtending R (M × (U ⧸ V.comap U.subtype)) := by
  have : Module.IsGoldieExtending R M := isGoldieExtending_of_uniserial h_tot
  have : IsSimpleModule R (U ⧸ V.comap U.subtype) := (covBy_iff_quot_is_simple hVU.le).mp hVU
  exact isGoldieExtending_prod_of_isRelEjective IsSemisimpleModule.isRelEjective

/-- For a uniserial left `R`-module `M` and submodules `V ⋖ U` of `M`, the product
`M × (U ⧸ V.comap U.subtype)` is a `CLS`-module. -/
theorem isCLS_prod_quotient_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M} (hVU : V ⋖ U) :
    Module.IsCLS R (M × (U ⧸ V.comap U.subtype)) :=
  have := isGoldieExtending_prod_quotient_of_uniserial h_tot hVU; isCLS_of_isGoldieExtending

private lemma isCompl_prod_top_of_disjoint_of_map_fst_eq_top {S : Type*} [AddCommGroup S]
    [Module R S] {P : Submodule R (M × S)}
    (hdisj : Disjoint P ((⊥ : Submodule R M).prod ⊤))
    (hmap : P.map (LinearMap.fst R M S) = ⊤) :
    IsCompl P ((⊥ : Submodule R M).prod ⊤) := by
  refine ⟨hdisj, codisjoint_iff_le_sup.mpr fun ⟨m, s⟩ _ ↦ ?_⟩
  obtain ⟨⟨m', s₀⟩, hp, hm'⟩ :=
    Submodule.mem_map.mp (hmap.symm ▸ Submodule.mem_top : m ∈ P.map (LinearMap.fst R M S))
  change m' = m at hm'; subst hm'
  exact Submodule.mem_sup.mpr ⟨(m', s₀), hp, (0, s - s₀), ⟨rfl, trivial⟩,
    Prod.ext (add_zero m') (add_sub_cancel s₀ s)⟩

private noncomputable def graphMapOfIsComplProdTop {S : Type*} [AddCommGroup S] [Module R S]
    {P : Submodule R (M × S)} (hP : IsCompl P ((⊥ : Submodule R M).prod ⊤)) : M →ₗ[R] S :=
  (LinearMap.snd R M S) ∘ₗ (P.projection ((⊥ : Submodule R M).prod ⊤) hP) ∘ₗ (LinearMap.inl R M S)

private lemma mem_of_graphMapOfIsComplProdTop {S : Type*} [AddCommGroup S] [Module R S]
    {P : Submodule R (M × S)} (hP : IsCompl P ((⊥ : Submodule R M).prod ⊤)) (m : M) :
    (m, graphMapOfIsComplProdTop hP m) ∈ P := by
  set p : M × S := P.projection ((⊥ : Submodule R M).prod ⊤) hP (m, 0)
  have hsum := Submodule.projection_add_projection_eq_self hP (m, (0 : S))
  have h2_mem := Submodule.projection_apply_mem hP.symm (m, (0 : S))
  have hp1 : p.1 = m := by
    have h1 := (Prod.mk.inj hsum).1; rw [h2_mem.1, add_zero] at h1; exact h1
  rw [show (m, graphMapOfIsComplProdTop hP m) = p from Prod.ext hp1.symm rfl]
  exact Submodule.projection_apply_mem hP (m, 0)

/-- If `M` is a uniserial left `R`-module containing submodules `V, U` with `V ≠ ⊥`, `V ⋖ U`, and
`U ⋖ ⊤`, then `M × (U ⧸ V.comap U.subtype)` is not an extending module. -/
theorem not_isExtending_prod_quotient_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M}
    (hV : V ≠ ⊥) (hVU : V ⋖ U) (hU : U ⋖ ⊤) :
    ¬ Module.IsExtending R (M × (U ⧸ V.comap U.subtype)) := by
  intro hExt
  let S := U ⧸ V.comap U.subtype
  have : IsSimpleModule R S := (covBy_iff_quot_is_simple hVU.le).mp hVU
  let q : U →ₗ[R] S := (V.comap U.subtype).mkQ
  let K : Submodule R (M × S) := LinearMap.range (U.subtype.prod q)
  let I₂ : Submodule R (M × S) := (⊥ : Submodule R M).prod ⊤
  let π₁ : (M × S) →ₗ[R] M := LinearMap.fst R M S
  have hK_disj : Disjoint K I₂ := Submodule.disjoint_def.mpr fun _ ⟨u, hu⟩ ⟨hm0, _⟩ ↦ by
    have hu0 : u = 0 := Subtype.ext ((Prod.mk.inj hu).1.trans hm0)
    rw [← hu, hu0, map_zero]
  have hK_map : K.map π₁ = U := by
    ext m
    simp only [K, π₁, Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
      Submodule.coe_subtype, LinearMap.fst_apply]
    exact ⟨fun ⟨⟨m', _⟩, ⟨u, hu⟩, hm⟩ ↦ hm ▸ (Prod.mk.inj hu).1 ▸ u.2,
      fun hm ↦ ⟨(m, q ⟨m, hm⟩), ⟨⟨m, hm⟩, rfl⟩, rfl⟩⟩
  obtain ⟨D, C, hDC, hKD, hess⟩ := Module.isExtending_iff.mp hExt K
  have hD_disj : Disjoint D I₂ := by
    have hI₂_bot : I₂.comap D.subtype = ⊥ := TauCeti.isEssential_iff.mp hess _ <|
      (Submodule.eq_bot_iff _).mpr fun x ⟨hxK, hxI₂⟩ ↦
        Subtype.ext (Submodule.disjoint_def.mp hK_disj x.1 hxK hxI₂)
    exact Submodule.disjoint_def.mpr fun x hxD hxI₂ ↦
      congrArg Subtype.val ((Submodule.mem_bot R).mp (hI₂_bot ▸ hxI₂ : (⟨x, hxD⟩ : D) ∈ ⊥))
  have hUD₁ : U ≤ D.map π₁ := hK_map.symm.le.trans (Submodule.map_mono hKD)
  rcases hU.eq_or_eq hUD₁ le_top with hD₁_U | hD₁_top
  · have hDK : D = K := le_antisymm (fun ⟨m, s⟩ hmsD ↦ by
      have hmU : m ∈ U := hD₁_U ▸ Submodule.mem_map_of_mem hmsD
      have hsub0 : (m, s) - (m, q ⟨m, hmU⟩) = 0 := Submodule.disjoint_def.mp hD_disj _
        (sub_mem hmsD (hKD ⟨⟨m, hmU⟩, rfl⟩)) ⟨sub_self m, trivial⟩
      have hs_eq : s = q ⟨m, hmU⟩ := sub_eq_zero.mp (Prod.mk.inj hsub0).2
      exact hs_eq ▸ ⟨⟨m, hmU⟩, rfl⟩) hKD
    subst hDK
    have hUC_top : U ⊔ C.map π₁ = ⊤ :=
      calc U ⊔ C.map π₁ = K.map π₁ ⊔ C.map π₁ := congrArg (· ⊔ C.map π₁) hK_map.symm
        _ = (K ⊔ C).map π₁ := (Submodule.map_sup K C π₁).symm
        _ = (⊤ : Submodule R (M × S)).map π₁ := by rw [hDC.sup_eq_top]
        _ = ⊤ := by rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr fun m ↦ ⟨(m, 0), rfl⟩
    have hC_map_top : C.map π₁ = ⊤ := by
      rcases h_tot.total (C.map π₁) U with hCU | hUC
      · exact (hU.lt.ne (sup_eq_left.mpr hCU ▸ hUC_top)).elim
      · refine (hU.eq_or_eq hUC le_top).resolve_left fun hCU_eq ↦ hU.lt.ne ?_
        rwa [hCU_eq, sup_idem] at hUC_top
    have : IsSimpleModule R I₂ := IsSimpleModule.congr (botProdTopEquiv (R := R) (A := M)).symm
    rcases eq_bot_or_eq_top (C.comap I₂.subtype) with hC_bot | hC_top
    · have hC_disj : Disjoint C I₂ := Submodule.disjoint_def.mpr fun x hxC hxI₂ ↦ by
        have hx0 : (⟨x, hxI₂⟩ : I₂) ∈ (⊥ : Submodule R I₂) :=
          hC_bot ▸ (show (⟨x, hxI₂⟩ : I₂) ∈ C.comap I₂.subtype from hxC)
        exact congrArg Subtype.val ((Submodule.mem_bot R).mp hx0)
      have hCI₂ : IsCompl C I₂ := isCompl_prod_top_of_disjoint_of_map_fst_eq_top hC_disj hC_map_top
      let Ψ : M →ₗ[R] S := graphMapOfIsComplProdTop hCI₂
      have hV_ker : V ≤ LinearMap.ker Ψ := by
        rcases LinearMap.surjective_or_eq_zero Ψ with hΨ_surj | hΨ0
        · have hcoatom : IsCoatom (LinearMap.ker Ψ) :=
            LinearMap.isCoatom_ker_of_surjective hΨ_surj
          have hker_eq_U : LinearMap.ker Ψ = U := by
            rcases h_tot.total U (LinearMap.ker Ψ) with hU_ker | hker_U
            · exact (hU.eq_or_eq hU_ker le_top).resolve_right hcoatom.1
            · by_contra hne; exact hU.lt.ne (hcoatom.2 U (lt_of_le_of_ne hker_U hne))
          exact hVU.le.trans hker_eq_U.symm.le
        · rw [hΨ0, LinearMap.ker_zero]; exact le_top
      obtain ⟨v, hvV, hv0⟩ := (Submodule.ne_bot_iff V).mp hV
      have hv_K : (v, (0 : S)) ∈ K := ⟨⟨v, hVU.le hvV⟩, Prod.ext rfl
        ((Submodule.Quotient.mk_eq_zero (V.comap U.subtype)).mpr hvV)⟩
      have hv_C : (v, (0 : S)) ∈ C :=
        (hV_ker hvV : Ψ v = 0) ▸ mem_of_graphMapOfIsComplProdTop hCI₂ v
      exact hv0 (Prod.mk.inj (Submodule.disjoint_def.mp hDC.disjoint _ hv_K hv_C)).1
    · have hI₂_le_C : I₂ ≤ C := fun x hxI₂ ↦
        (hC_top.symm ▸ Submodule.mem_top : (⟨x, hxI₂⟩ : I₂) ∈ C.comap I₂.subtype)
      have hC_eq_top : C = ⊤ := eq_top_iff.mpr fun ⟨m, s⟩ _ ↦ by
        obtain ⟨⟨m', s₀⟩, hcC, hm'⟩ :=
          Submodule.mem_map.mp (hC_map_top.symm ▸ Submodule.mem_top : m ∈ C.map π₁)
        change m' = m at hm'; subst hm'
        have hsum_eq : (m', s₀) + ((0 : M), s - s₀) = (m', s) :=
          Prod.ext (add_zero m') (add_sub_cancel s₀ s)
        exact hsum_eq ▸ add_mem hcC (hI₂_le_C ⟨rfl, trivial⟩)
      have hK_bot : K = ⊥ := disjoint_top.mp (hC_eq_top ▸ hDC.disjoint)
      exact not_lt_bot ((hK_map.symm.trans (by rw [hK_bot, Submodule.map_bot])) ▸ hVU.lt)
  · have hDI₂ : IsCompl D I₂ := isCompl_prod_top_of_disjoint_of_map_fst_eq_top hD_disj hD₁_top
    let Φ : M →ₗ[R] S := graphMapOfIsComplProdTop hDI₂
    have hΦ_eq_q : ∀ u : U, Φ u.1 = q u := fun u ↦ sub_eq_zero.mp (Prod.mk.inj <|
      Submodule.disjoint_def.mp hD_disj _
        (sub_mem (mem_of_graphMapOfIsComplProdTop hDI₂ u.1) (hKD ⟨u, rfl⟩))
        ⟨sub_self u.1, trivial⟩).2
    have hΦ_surj : Function.Surjective Φ := fun s ↦ by
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (V.comap U.subtype) s; exact ⟨u.1, hΦ_eq_q u⟩
    have hcoatom : IsCoatom (LinearMap.ker Φ) := LinearMap.isCoatom_ker_of_surjective hΦ_surj
    have hker_inf : LinearMap.ker Φ ⊓ U = V := by
      ext x; simp only [Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨fun ⟨hx0, hxU⟩ ↦ (Submodule.Quotient.mk_eq_zero (V.comap U.subtype)).mp
          ((hΦ_eq_q ⟨x, hxU⟩).symm.trans hx0),
        fun hxV ↦ ⟨(hΦ_eq_q ⟨x, hVU.le hxV⟩).trans
          ((Submodule.Quotient.mk_eq_zero (V.comap U.subtype)).mpr hxV), hVU.le hxV⟩⟩
    rcases h_tot.total U (LinearMap.ker Φ) with hU_ker | hker_U
    · rw [inf_eq_right.mpr hU_ker] at hker_inf; exact hVU.lt.ne hker_inf.symm
    · have hker_eq_V : LinearMap.ker Φ = V := by rwa [inf_eq_left.mpr hker_U] at hker_inf
      exact hU.lt.ne (hcoatom.2 U (hker_eq_V.symm ▸ hVU.lt))

/-- Combined separation statement for uniserial modules with `V ≠ ⊥`, `V ⋖ U`, and `U ⋖ ⊤`. -/
theorem isCLS_and_not_isExtending_prod_quotient_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M}
    (hV : V ≠ ⊥) (hVU : V ⋖ U) (hU : U ⋖ ⊤) :
    Module.IsCLS R (M × (U ⧸ V.comap U.subtype)) ∧
      ¬ Module.IsExtending R (M × (U ⧸ V.comap U.subtype)) :=
  ⟨isCLS_prod_quotient_of_uniserial h_tot hVU,
    not_isExtending_prod_quotient_of_uniserial h_tot hV hVU hU⟩

/-- Exact length-three composition-series form: `M` uniserial with `⊥ ⋖ V ⋖ U ⋖ ⊤`. -/
theorem not_isExtending_prod_quotient_of_covBy_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M}
    (hV : ⊥ ⋖ V) (hVU : V ⋖ U) (hU : U ⋖ ⊤) :
    ¬ Module.IsExtending R (M × (U ⧸ V.comap U.subtype)) :=
  not_isExtending_prod_quotient_of_uniserial h_tot hV.lt.ne' hVU hU

/-- Exact length-three composition-series conjunction: unique composition series, `CLS`, and not
extending. -/
theorem isCLS_and_not_isExtending_prod_quotient_of_covBy_of_uniserial
    (h_tot : Std.Total (α := Submodule R M) (· ≤ ·)) {V U : Submodule R M}
    (hV : ⊥ ⋖ V) (hVU : V ⋖ U) (hU : U ⋖ ⊤) :
    (∃! s : CompositionSeries (Submodule R M), s.head = ⊥ ∧ s.last = ⊤) ∧
      Module.IsCLS R (M × (U ⧸ V.comap U.subtype)) ∧
      ¬ Module.IsExtending R (M × (U ⧸ V.comap U.subtype)) :=
  ⟨existsUnique_compositionSeries_of_uniserial h_tot hV hVU hU,
    isCLS_prod_quotient_of_uniserial h_tot hVU,
    not_isExtending_prod_quotient_of_covBy_of_uniserial h_tot hV hVU hU⟩
end UniserialCounterexample

section ZModEightUniserial

private lemma eq_of_submodule_zmod_eight (I : Submodule ℤ (ZMod 8)) :
    I = ⊥ ∨ I = Submodule.span ℤ {(4 : ZMod 8)} ∨
      I = Submodule.span ℤ {(2 : ZMod 8)} ∨ I = ⊤ := by
  by_cases hu : ∃ u : ZMod 8, IsUnit u ∧ u ∈ I
  · obtain ⟨u, hu_unit, huI⟩ := hu
    refine Or.inr (Or.inr (Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)))
    obtain ⟨v, hv⟩ := hu_unit.exists_right_inv
    have h1 : (1 : ZMod 8) ∈ I := by
      have hsm := I.smul_mem (v.val : ℤ) huI
      rwa [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm, hv] at hsm
    have hx := I.smul_mem (x.val : ℤ) h1
    rwa [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val] at hx
  have hnot : ∀ u : ZMod 8, IsUnit u → u ∉ I := fun u hu' huI ↦ hu ⟨u, hu', huI⟩
  have h1 := hnot 1 isUnit_one; have h3 := hnot 3 (by decide)
  have h5 := hnot 5 (by decide); have h7 := hnot 7 (by decide)
  by_cases h2 : (2 : ZMod 8) ∈ I ∨ (6 : ZMod 8) ∈ I
  · have h2_mem : (2 : ZMod 8) ∈ I := h2.elim id fun h6 ↦
      (show -(6 : ZMod 8) = 2 by decide) ▸ neg_mem h6
    have h4_mem : (4 : ZMod 8) ∈ Submodule.span ℤ {(2 : ZMod 8)} :=
      Submodule.mem_span_singleton.mpr ⟨2, by decide⟩
    have h6_mem : (6 : ZMod 8) ∈ Submodule.span ℤ {(2 : ZMod 8)} :=
      Submodule.mem_span_singleton.mpr ⟨3, by decide⟩
    refine Or.inr (Or.inr (Or.inl (le_antisymm (fun x hx ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h2_mem))))
    fin_cases x; exacts [zero_mem _, (h1 hx).elim, Submodule.mem_span_singleton_self 2,
      (h3 hx).elim, h4_mem, (h5 hx).elim, h6_mem, (h7 hx).elim]
  push Not at h2
  by_cases h4 : (4 : ZMod 8) ∈ I
  · refine Or.inr (Or.inl (le_antisymm (fun x hx ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h4)))
    fin_cases x; exacts [zero_mem _, (h1 hx).elim, (h2.1 hx).elim, (h3 hx).elim,
      Submodule.mem_span_singleton_self 4, (h5 hx).elim, (h2.2 hx).elim, (h7 hx).elim]
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_)
    fin_cases x; exacts [rfl, (h1 hx).elim, (h2.1 hx).elim, (h3 hx).elim, (h4 hx).elim,
      (h5 hx).elim, (h2.2 hx).elim, (h7 hx).elim]

private lemma span_four_lt_span_two_zmod_eight :
    Submodule.span ℤ {(4 : ZMod 8)} < Submodule.span ℤ {(2 : ZMod 8)} := by
  refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_span_singleton.mpr ⟨2, by decide⟩)) fun h ↦ ?_
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self 2)
  have : ((8 : ℕ) : ℤ) ∣ 4 * k - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * k - 2) 8).mp <| by
    have hk' : (k : ZMod 8) * 4 = 2 := by simpa [zsmul_eq_mul] using hk
    push_cast; rw [mul_comm, hk', sub_self]
  omega

private lemma span_two_ne_top_zmod_eight : Submodule.span ℤ {(2 : ZMod 8)} ≠ ⊤ := fun h ↦ by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    (h.symm ▸ Submodule.mem_top : (1 : ZMod 8) ∈ Submodule.span ℤ {(2 : ZMod 8)})
  have : ((8 : ℕ) : ℤ) ∣ 2 * k - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k - 1) 8).mp <| by
    have hk' : (k : ZMod 8) * 2 = 1 := by simpa [zsmul_eq_mul] using hk
    push_cast; rw [mul_comm, hk', sub_self]
  omega

/-- The submodule lattice `Submodule ℤ (ZMod 8)` is totally ordered under inclusion (`≤`). -/
theorem total_submodule_int_zmod_eight : Std.Total (α := Submodule ℤ (ZMod 8)) (· ≤ ·) := by
  have h42 := span_four_lt_span_two_zmod_eight.le; refine ⟨fun I J ↦ ?_⟩
  rcases eq_of_submodule_zmod_eight I with rfl | rfl | rfl | rfl <;>
    rcases eq_of_submodule_zmod_eight J with rfl | rfl | rfl | rfl
  exacts [Or.inl le_rfl, Or.inl bot_le, Or.inl bot_le, Or.inl bot_le,
    Or.inr bot_le, Or.inl le_rfl, Or.inl h42, Or.inl le_top,
    Or.inr bot_le, Or.inr h42, Or.inl le_rfl, Or.inl le_top,
    Or.inr bot_le, Or.inr le_top, Or.inr le_top, Or.inl le_rfl]

/-- In `ZMod 8` over `ℤ`, `⊥ ⋖ Submodule.span ℤ {(4 : ZMod 8)}`. -/
theorem bot_covBy_span_four_zmod_eight :
    (⊥ : Submodule ℤ (ZMod 8)) ⋖ Submodule.span ℤ {(4 : ZMod 8)} := by
  refine ⟨bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨4, Submodule.mem_span_singleton_self 4, by decide⟩), fun I hbot hI ↦ ?_⟩
  rcases eq_of_submodule_zmod_eight I with rfl | rfl | rfl | rfl
  exacts [lt_irrefl _ hbot, lt_irrefl _ hI, lt_asymm hI span_four_lt_span_two_zmod_eight,
    not_top_lt hI]

/-- In `ZMod 8` over `ℤ`, `Submodule.span ℤ {4} ⋖ Submodule.span ℤ {2}`. -/
theorem span_four_covBy_span_two_zmod_eight :
    Submodule.span ℤ {(4 : ZMod 8)} ⋖ Submodule.span ℤ {(2 : ZMod 8)} := by
  refine ⟨span_four_lt_span_two_zmod_eight, fun I h4I hI2 ↦ ?_⟩
  rcases eq_of_submodule_zmod_eight I with rfl | rfl | rfl | rfl
  exacts [not_lt_bot h4I, lt_irrefl _ h4I, lt_irrefl _ hI2, not_top_lt hI2]

/-- In `ZMod 8` over `ℤ`, `Submodule.span ℤ {(2 : ZMod 8)} ⋖ ⊤`. -/
theorem span_two_covBy_top_zmod_eight :
    Submodule.span ℤ {(2 : ZMod 8)} ⋖ (⊤ : Submodule ℤ (ZMod 8)) := by
  refine ⟨lt_top_iff_ne_top.mpr span_two_ne_top_zmod_eight, fun I h2I hItop ↦ ?_⟩
  rcases eq_of_submodule_zmod_eight I with rfl | rfl | rfl | rfl
  exacts [not_lt_bot h2I, lt_asymm h2I span_four_lt_span_two_zmod_eight,
    lt_irrefl _ h2I, lt_irrefl _ hItop]

/-- Concrete uniserial `CLS` instance on `ZMod 8 × (U ⧸ V.comap U.subtype)` over `ℤ`. -/
theorem isCLS_int_zmod_eight_prod_quotient :
    Module.IsCLS ℤ (ZMod 8 × (Submodule.span ℤ {(2 : ZMod 8)} ⧸
      (Submodule.span ℤ {(4 : ZMod 8)}).comap (Submodule.span ℤ {(2 : ZMod 8)}).subtype)) :=
  isCLS_prod_quotient_of_uniserial total_submodule_int_zmod_eight
    span_four_covBy_span_two_zmod_eight

/-- Concrete uniserial non-extending witness on `ZMod 8 × (U ⧸ V.comap U.subtype)` over `ℤ`. -/
theorem not_isExtending_int_zmod_eight_prod_quotient :
    ¬ Module.IsExtending ℤ (ZMod 8 × (Submodule.span ℤ {(2 : ZMod 8)} ⧸
      (Submodule.span ℤ {(4 : ZMod 8)}).comap (Submodule.span ℤ {(2 : ZMod 8)}).subtype)) :=
  not_isExtending_prod_quotient_of_covBy_of_uniserial total_submodule_int_zmod_eight
    bot_covBy_span_four_zmod_eight span_four_covBy_span_two_zmod_eight span_two_covBy_top_zmod_eight

/-- Combined uniserial separation theorem on `ZMod 8 × (U ⧸ V.comap U.subtype)` over `ℤ`. -/
theorem isCLS_and_not_isExtending_int_zmod_eight_prod_quotient :
    Module.IsCLS ℤ (ZMod 8 × (Submodule.span ℤ {(2 : ZMod 8)} ⧸
      (Submodule.span ℤ {(4 : ZMod 8)}).comap (Submodule.span ℤ {(2 : ZMod 8)}).subtype)) ∧
    ¬ Module.IsExtending ℤ (ZMod 8 × (Submodule.span ℤ {(2 : ZMod 8)} ⧸
      (Submodule.span ℤ {(4 : ZMod 8)}).comap (Submodule.span ℤ {(2 : ZMod 8)}).subtype)) :=
  ⟨isCLS_int_zmod_eight_prod_quotient, not_isExtending_int_zmod_eight_prod_quotient⟩

private lemma isSimpleModule_int_zmod_two : IsSimpleModule ℤ (ZMod 2) :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun x hx0 y ↦ by
    fin_cases x; · exact (hx0 rfl).elim
    · fin_cases y; exacts [⟨0, map_zero _⟩, ⟨1, one_smul ℤ (1 : ZMod 2)⟩]⟩

/-- Concrete uniserial separation theorem on `ZMod 8 × ZMod 2` over `ℤ`: `ZMod 8 × ZMod 2` is a
`CLS`-module that is not extending. -/
theorem isCLS_and_not_isExtending_int_zmod_eight_prod_zmod_two :
    Module.IsCLS ℤ (ZMod 8 × ZMod 2) ∧ ¬ Module.IsExtending ℤ (ZMod 8 × ZMod 2) := by
  let V : Submodule ℤ (ZMod 8) := Submodule.span ℤ {(4 : ZMod 8)}
  let U : Submodule ℤ (ZMod 8) := Submodule.span ℤ {(2 : ZMod 8)}
  let S := U ⧸ V.comap U.subtype
  have : IsSimpleModule ℤ S := (covBy_iff_quot_is_simple span_four_covBy_span_two_zmod_eight.le).mp
    span_four_covBy_span_two_zmod_eight
  have : IsSimpleModule ℤ (ZMod 2) := isSimpleModule_int_zmod_two
  let s₀ : S := (V.comap U.subtype).mkQ ⟨2, Submodule.mem_span_singleton_self 2⟩
  have hs₀_ne : s₀ ≠ 0 := fun hs₀_zero ↦
    span_four_lt_span_two_zmod_eight.ne <| le_antisymm span_four_lt_span_two_zmod_eight.le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((Submodule.Quotient.mk_eq_zero (V.comap U.subtype)).mp hs₀_zero))
  have h2s₀ : (2 : ℤ) • s₀ = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (2 : ℤ) • (2 : ZMod 8) ∈ V
    rw [show (2 : ℤ) • (2 : ZMod 8) = 4 by decide]; exact Submodule.mem_span_singleton_self 4
  let g₁ : ℤ →ₗ[ℤ] ZMod 2 := LinearMap.toSpanSingleton ℤ (ZMod 2) 1
  let g₂ : ℤ →ₗ[ℤ] S := LinearMap.toSpanSingleton ℤ S s₀
  have hg₁_surj := IsSimpleModule.toSpanSingleton_surjective ℤ (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hg₂_surj := IsSimpleModule.toSpanSingleton_surjective ℤ hs₀_ne
  have hker_le : LinearMap.ker g₁ ≤ LinearMap.ker g₂ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ((2 : ℕ) : ℤ) ∣ k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp (by simpa [g₁, zsmul_eq_mul] using hk)
    change ((2 : ℤ) * m) • s₀ = 0; rw [mul_comm, mul_smul, h2s₀, smul_zero]
  have hcoatom₁ : IsCoatom (LinearMap.ker g₁) := LinearMap.isCoatom_ker_of_surjective hg₁_surj
  have hcoatom₂ : IsCoatom (LinearMap.ker g₂) := LinearMap.isCoatom_ker_of_surjective hg₂_surj
  have hker_eq : LinearMap.ker g₁ = LinearMap.ker g₂ := by
    by_contra hne; exact hcoatom₂.1 (hcoatom₁.2 _ (lt_of_le_of_ne hker_le hne))
  let eS : ZMod 2 ≃ₗ[ℤ] S := (g₁.quotKerEquivOfSurjective hg₁_surj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker_eq).trans (g₂.quotKerEquivOfSurjective hg₂_surj))
  let eProd : (ZMod 8 × ZMod 2) ≃ₗ[ℤ] (ZMod 8 × S) := (LinearEquiv.refl ℤ (ZMod 8)).prodCongr eS
  exact ⟨eProd.isCLS_iff.mpr isCLS_int_zmod_eight_prod_quotient,
    fun h ↦ not_isExtending_int_zmod_eight_prod_quotient (eProd.isExtending_iff.mp h)⟩

end ZModEightUniserial

/-! ### 3. Second singular submodule of `ℚ × ZMod (p ^ n)` and Tercan refutation -/

section TercanCounterexample

/-- The additive group `ℚ` of rational numbers is a uniform `ℤ`-module. -/
theorem isUniform_int_rat : Module.IsUniform ℤ ℚ := by
  refine Module.isUniform_iff_inf_ne_bot.mpr ⟨inferInstance, fun I J hI hJ ↦ ?_⟩
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
  have hnum_x : (x.num : ℚ) ∈ I := by
    have hsm := I.smul_mem (x.den : ℤ) hxI
    rwa [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num] at hsm
  have hnum_y : (y.num : ℚ) ∈ J := by
    have hsm := J.smul_mem (y.den : ℤ) hyJ
    rwa [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num] at hsm
  refine (Submodule.ne_bot_iff (I ⊓ J)).mpr ⟨(x.num * y.num : ℤ), ⟨?_, ?_⟩,
    Int.cast_ne_zero.mpr (mul_ne_zero (Rat.num_ne_zero.mpr hx0) (Rat.num_ne_zero.mpr hy0))⟩
  · have hsm := I.smul_mem y.num hnum_x; rwa [zsmul_eq_mul, mul_comm, ← Int.cast_mul] at hsm
  · have hsm := J.smul_mem x.num hnum_y; rwa [zsmul_eq_mul, ← Int.cast_mul] at hsm

/-- Consequently, `ℚ` is an extending `ℤ`-module. -/
theorem isExtending_int_rat : Module.IsExtending ℤ ℚ := have := isUniform_int_rat; inferInstance

/-- Over `ℤ`, every primary cyclic module `ZMod (p ^ n)` (`p` prime, `n : ℕ`) is singular. -/
theorem isSingular_int_zmod_pow {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    Module.IsSingular ℤ (ZMod (p ^ n)) :=
  Module.isSingular_iff_forall.mpr fun _ ↦ Int.isUniform.isEssential_of_ne_bot <|
    (Submodule.ne_bot_iff _).mpr ⟨(p ^ n : ℕ), by
      rw [Ideal.mem_torsionOf_iff, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul],
      Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne_zero)⟩

/-- Over `ℤ`, the second singular submodule of `ZMod (p ^ n)` (`p` prime, `n : ℕ`) equals `⊤`. -/
theorem secondSingularSubmodule_int_zmod_pow_eq_top {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    Module.secondSingularSubmodule ℤ (ZMod (p ^ n)) = ⊤ :=
  eq_top_iff.mpr <|
    ((Module.isSingular_iff ℤ (ZMod (p ^ n))).mp (isSingular_int_zmod_pow hp n)).symm.le.trans
      Module.singularSubmodule_le_secondSingularSubmodule

/-- Over the ring `ZMod (p ^ n)` itself (`p` prime, `2 ≤ n`), the singular submodule is strictly
contained in the second singular submodule: `Z(ZMod (p ^ n)) < Z₂(ZMod (p ^ n))`. -/
theorem singularSubmodule_lt_secondSingularSubmodule_zmod_pow_self {p n : ℕ} (hp : Nat.Prime p)
    (hn : 2 ≤ n) :
    Module.singularSubmodule (ZMod (p ^ n)) (ZMod (p ^ n)) <
      Module.secondSingularSubmodule (ZMod (p ^ n)) (ZMod (p ^ n)) := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.one_lt hpos.ne'⟩
  let s₀ : ZMod (p ^ n) := ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  have hs₀_ne : s₀ ≠ 0 := fun hs₀ ↦
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (pow_ne_zero (n - 1) hp.ne_zero))
      (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hpos zero_lt_one))
      ((ZMod.natCast_eq_zero_iff (p ^ (n - 1)) (p ^ n)).mp hs₀)
  have hp_ne : (p : ZMod (p ^ n)) ≠ 0 := fun hp0 ↦
    Nat.not_dvd_of_pos_of_lt hp.pos (by simpa using Nat.pow_lt_pow_right hp.one_lt hn)
      ((ZMod.natCast_eq_zero_iff p (p ^ n)).mp hp0)
  have hunif_self : Module.IsUniform (ZMod (p ^ n)) (ZMod (p ^ n)) := by
    refine Module.isUniform_iff_inf_ne_bot.mpr ⟨inferInstance, fun I J hI hJ ↦ ?_⟩
    have h_int := (Module.isUniform_iff_inf_ne_bot.mp (isUniform_int_zmod_pow hp hpos)).2
      (I := I.restrictScalars ℤ) (J := J.restrictScalars ℤ)
      (by simpa [Submodule.ext_iff] using hI) (by simpa [Submodule.ext_iff] using hJ)
    simpa [Submodule.ext_iff] using h_int
  have h_not_sing : ¬ Module.IsSingular (ZMod (p ^ n)) (ZMod (p ^ n)) := fun h ↦ by
    have h1 : Ideal.torsionOf (ZMod (p ^ n)) (ZMod (p ^ n)) (1 : ZMod (p ^ n)) = ⊥ := by
      ext r; simp [Ideal.mem_torsionOf_iff]
    have hsub := TauCeti.isEssential_bot_iff.mp (h1 ▸ Module.isSingular_iff_forall.mp h 1)
    exact one_ne_zero (@Subsingleton.elim (ZMod (p ^ n)) hsub 1 0)
  have hp_mem_Z : (p : ZMod (p ^ n)) ∈ Module.singularSubmodule (ZMod (p ^ n)) (ZMod (p ^ n)) := by
    rw [Module.mem_singularSubmodule_iff]
    refine hunif_self.isEssential_of_ne_bot ((Submodule.ne_bot_iff _).mpr ⟨s₀, ?_, hs₀_ne⟩)
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul]
    change ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * (p : ZMod (p ^ n)) = 0
    rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel hpos, ZMod.natCast_self]
  have hZ2_top : Module.secondSingularSubmodule (ZMod (p ^ n)) (ZMod (p ^ n)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [Module.mem_secondSingularSubmodule_iff, Module.mem_singularSubmodule_iff]
    refine hunif_self.isEssential_of_ne_bot ((Submodule.ne_bot_iff _).mpr ⟨p, ?_, hp_ne⟩)
    rw [Ideal.mem_torsionOf_iff, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hpx : (p : ZMod (p ^ n)) • x = x • (p : ZMod (p ^ n)) := mul_comm _ _
    exact hpx ▸ Submodule.smul_mem _ x hp_mem_Z
  rw [hZ2_top, lt_top_iff_ne_top]; exact fun hZ ↦ h_not_sing ((Module.isSingular_iff _ _).mpr hZ)

/-- For every prime `p` and `2 ≤ n`, `Module.secondSingularSubmodule ℤ (ℚ × ZMod (p ^ n))` is
extending over `ℤ`. -/
theorem isExtending_secondSingularSubmodule_int_rat_prod_zmod_pow {p n : ℕ} (hp : Nat.Prime p)
    (hn : 2 ≤ n) :
    Module.IsExtending ℤ (Module.secondSingularSubmodule ℤ (ℚ × ZMod (p ^ n))) := by
  have : Subsingleton (Module.secondSingularSubmodule ℤ ℚ) :=
    (Module.secondSingularSubmodule_eq_bot_iff.mpr Module.isNonsingular_int_rat) ▸ inferInstance
  have : Module.IsExtending ℤ (ZMod (p ^ n)) := isExtending_int_zmod_pow hp (Nat.zero_lt_of_lt hn)
  have : Module.IsExtending ℤ (Module.secondSingularSubmodule ℤ (ZMod (p ^ n))) :=
    Module.IsExtending.of_isCompl
      (secondSingularSubmodule_int_zmod_pow_eq_top hp n |>.symm ▸ isCompl_top_bot)
  let eZ : Module.secondSingularSubmodule ℤ (ZMod (p ^ n)) ≃ₗ[ℤ]
      Module.secondSingularSubmodule ℤ ℚ × Module.secondSingularSubmodule ℤ (ZMod (p ^ n)) :=
    { toFun z := (0, z), invFun y := y.2, left_inv _ := rfl
      right_inv y := Prod.ext (Subsingleton.elim 0 y.1) rfl
      map_add' _ _ := Prod.ext (add_zero 0).symm rfl
      map_smul' r _ := Prod.ext (smul_zero r).symm rfl }
  exact Module.IsExtending.of_linearEquiv
    (eZ.trans (Module.secondSingularSubmoduleProdEquiv ℤ ℚ (ZMod (p ^ n))).symm)

/-- Refutation of Tercan's claim: for every prime `p` and `2 ≤ n`, `ℚ` and `ZMod (p ^ n)` are
extending `ℤ`-modules, `ℚ` is `(ZMod (p ^ n))`-injective, and `Z₂(ℚ × ZMod (p ^ n))` is extending,
yet `ℚ × ZMod (p ^ n)` is not extending. -/
theorem tercan_corollary_13_counterexample {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    Module.IsExtending ℤ ℚ ∧ Module.IsExtending ℤ (ZMod (p ^ n)) ∧
      Module.IsRelativelyInjective ℤ ℚ (ZMod (p ^ n)) ∧
      Module.IsExtending ℤ (Module.secondSingularSubmodule ℤ (ℚ × ZMod (p ^ n))) ∧
      ¬ Module.IsExtending ℤ (ℚ × ZMod (p ^ n)) :=
  ⟨isExtending_int_rat, isExtending_int_zmod_pow hp (Nat.zero_lt_of_lt hn),
    Module.isRelativelyInjective_int_rat_zmod (p ^ n),
    isExtending_secondSingularSubmodule_int_rat_prod_zmod_pow hp hn,
    not_isExtending_int_rat_prod_zmod_pow hp hn⟩

/-- For every prime `p` and `2 ≤ n`, `Module.secondSingularSubmodule ℤ (ZMod (p ^ n))` is not
`ℚ`-injective. -/
theorem not_isRelativelyInjective_secondSingularSubmodule_zmod_pow_rat {p n : ℕ} (hp : Nat.Prime p)
    (hn : 2 ≤ n) :
    ¬ Module.IsRelativelyInjective ℤ (Module.secondSingularSubmodule ℤ (ZMod (p ^ n))) ℚ :=
  fun hinj₂ ↦ by
    have : Module.IsExtending ℤ ℚ := isExtending_int_rat
    have : Module.IsExtending ℤ (ZMod (p ^ n)) :=
      isExtending_int_zmod_pow hp (Nat.zero_lt_of_lt hn)
    exact not_isExtending_int_rat_prod_zmod_pow hp hn
      ((isExtending_prod_iff_secondSingularSubmodule_of_isRelativelyInjective
        (Module.isRelativelyInjective_int_rat_zmod (p ^ n)) hinj₂).mpr
        (isExtending_secondSingularSubmodule_int_rat_prod_zmod_pow hp hn))

end TercanCounterexample

/-! ### 4. Intended-domain separation witnesses -/

section IntendedDomainWitnesses

/-- Over `ℤ`, `ZMod 4` is `(ZMod 2)`-injective because `ZMod 2` is a simple `ℤ`-module. -/
theorem isRelativelyInjective_int_zmod_four_zmod_two :
    Module.IsRelativelyInjective ℤ (ZMod 4) (ZMod 2) := by
  have : IsSimpleModule ℤ (ZMod 2) := isSimpleModule_int_zmod_two
  exact Module.isRelativelyInjective_iff.mpr fun K g ↦
    IsSemisimpleModule.extension_property K.subtype K.injective_subtype g

/-- Over `ℤ`, `ZMod 2` and `ZMod 4` are relatively ojective. -/
theorem isRelativelyOjective_int_zmod_two_zmod_four :
    Module.IsRelativelyOjective ℤ (ZMod 2) (ZMod 4) :=
  Module.isRelativelyOjective_iff.mpr
    ⟨Module.isRelOjective_int_zmod_two_zmod_four,
      isRelativelyInjective_int_zmod_four_zmod_two.isRelOjective⟩

/-- Non-ejective witness for relatively ojective `CLS` direct sums: `ZMod 2` and `ZMod 4` are
relatively ojective over `ℤ` and `ZMod 2 × ZMod 4` is a `CLS`-module via
`isCLS_prod_of_isRelativelyOjective`, whereas `ZMod 2` is not `(ZMod 4)`-ejective. -/
theorem isCLS_and_not_isRelEjective_int_zmod_two_prod_zmod_four :
    Module.IsRelativelyOjective ℤ (ZMod 2) (ZMod 4) ∧
      ¬ Module.IsRelEjective ℤ (ZMod 2) (ZMod 4) ∧ Module.IsCLS ℤ (ZMod 2 × ZMod 4) := by
  have : Module.IsCLS ℤ (ZMod 2) := isCLS_int_zmod_pow Nat.prime_two zero_lt_one
  have : Module.IsCLS ℤ (ZMod 4) := Module.isExtending_int_zmod_four.instIsCLS
  exact ⟨isRelativelyOjective_int_zmod_two_zmod_four,
    Module.not_isRelEjective_int_zmod_two_zmod_four,
    isCLS_prod_of_isRelativelyOjective isRelativelyOjective_int_zmod_two_zmod_four⟩

/-- Over `ℤ`, `ℚ` and `ZMod 4` are not relatively ojective. -/
theorem not_isRelativelyOjective_int_rat_zmod_four :
    ¬ Module.IsRelativelyOjective ℤ ℚ (ZMod 4) := fun hrel ↦ by
  have : Module.IsExtending ℤ ℚ := isExtending_int_rat
  have : Module.IsExtending ℤ (ZMod 4) := Module.isExtending_int_zmod_four
  exact not_isExtending_int_rat_prod_zmod_pow Nat.prime_two (le_refl 2) hrel.isExtending_prod

/-- Over `ℤ`, `ZMod 4` is not `ℚ`-ojective. -/
theorem not_isRelOjective_int_zmod_four_rat : ¬ Module.IsRelOjective ℤ (ZMod 4) ℚ := fun h ↦
  not_isRelativelyOjective_int_rat_zmod_four
    (Module.isRelativelyOjective_iff.mpr ⟨Module.isRelOjective_int_rat_zmod 4, h⟩)

/-- Non-ojective, non-extending witness for ejective `CLS` direct sums: `ℚ` is `(ZMod 4)`-ejective
and `ℚ × ZMod 4` is a `CLS`-module via `isCLS_prod_of_isRelEjective`, whereas `ℚ` and `ZMod 4` are
not relatively ojective and `ℚ × ZMod 4` is not extending. -/
theorem isCLS_and_not_isRelativelyOjective_int_rat_prod_zmod_four :
    Module.IsRelEjective ℤ ℚ (ZMod 4) ∧ ¬ Module.IsRelativelyOjective ℤ ℚ (ZMod 4) ∧
      Module.IsCLS ℤ (ℚ × ZMod 4) ∧ ¬ Module.IsExtending ℤ (ℚ × ZMod 4) := by
  have : Module.IsExtending ℤ ℚ := isExtending_int_rat
  have : Module.IsExtending ℤ (ZMod 4) := Module.isExtending_int_zmod_four
  exact ⟨Module.isRelEjective_int_rat_zmod 4, not_isRelativelyOjective_int_rat_zmod_four,
    isCLS_prod_of_isRelEjective (Module.isRelEjective_int_rat_zmod 4),
    not_isExtending_int_rat_prod_zmod_pow Nat.prime_two (le_refl 2)⟩

/-- The Prüfer-sum torsion quotient `ℚ ⧸ (1 : Submodule ℤ ℚ)` (`ℚ/ℤ`) is nontrivial. -/
theorem nontrivial_rat_mod_one : Nontrivial (ℚ ⧸ (1 : Submodule ℤ ℚ)) := by
  refine ⟨⟨Submodule.Quotient.mk (1 / 2 : ℚ), 0, fun h ↦ ?_⟩⟩
  have hmem : (1 / 2 : ℚ) ∈ (1 : Submodule ℤ ℚ) :=
    (Submodule.Quotient.mk_eq_zero (1 : Submodule ℤ ℚ)).mp h
  rw [Submodule.one_eq_span] at hmem; obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
  have hk' : (k : ℚ) = 1 / 2 := by simpa using hk
  have : 2 * k = 1 := Int.cast_injective (by push_cast; linarith : ((2 * k : ℤ) : ℚ) = 1)
  omega

/-- The quotient `ℚ ⧸ (1 : Submodule ℤ ℚ)` (`ℚ/ℤ`) is an injective `ℤ`-module. -/
theorem injective_int_rat_mod_one : Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) := by
  let _ : DivisibleBy (ℚ ⧸ (1 : Submodule ℤ ℚ)) ℤ :=
    (Submodule.mkQ_surjective (1 : Submodule ℤ ℚ)).divisibleBy _ fun q n ↦ map_smul _ n q
  exact (Module.Baer.of_divisible (ℚ ⧸ (1 : Submodule ℤ ℚ))).injective

/-- Over `ℤ`, the second singular submodule of `ℚ ⧸ (1 : Submodule ℤ ℚ)` equals `⊤`. -/
theorem secondSingularSubmodule_int_rat_mod_one_eq_top :
    Module.secondSingularSubmodule ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) = ⊤ := by
  refine eq_top_iff.mpr <|
    le_trans (fun x _ ↦ ?_) Module.singularSubmodule_le_secondSingularSubmodule
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (1 : Submodule ℤ ℚ) x
  rw [Module.mem_singularSubmodule_iff]
  refine Int.isUniform.isEssential_of_ne_bot ((Submodule.ne_bot_iff _).mpr
    ⟨(q.den : ℤ), ?_, Nat.cast_ne_zero.mpr q.den_nz⟩)
  rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.one_eq_span]
  exact Submodule.mem_span_singleton.mpr
    ⟨q.num, by simp [zsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩

/-- Mixed-torsion extending witness: `(ℚ ⧸ (1 : Submodule ℤ ℚ)) × ℤ` over `ℤ` is an extending
module (via both `isExtending_prod_of_isNonsingular_right` and
`isExtending_prod_iff_secondSingularSubmodule`) with nontrivial Goldie-torsion first factor and
nontrivial nonsingular second factor. -/
theorem isExtending_int_rat_mod_one_prod_int :
    Nontrivial (ℚ ⧸ (1 : Submodule ℤ ℚ)) ∧ Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) ∧
      Module.secondSingularSubmodule ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) = ⊤ ∧
      Module.IsNonsingular ℤ ℤ ∧
      (Module.IsExtending ℤ ((ℚ ⧸ (1 : Submodule ℤ ℚ)) × ℤ) ↔
        Module.IsExtending ℤ
          (Module.secondSingularSubmodule ℤ ((ℚ ⧸ (1 : Submodule ℤ ℚ)) × ℤ))) ∧
      Module.IsExtending ℤ ((ℚ ⧸ (1 : Submodule ℤ ℚ)) × ℤ) := by
  let M₁ := ℚ ⧸ (1 : Submodule ℤ ℚ)
  have : Module.Injective ℤ M₁ := injective_int_rat_mod_one
  have : Module.IsExtending ℤ ℤ := Module.isExtending_int_int
  have hns : Module.IsNonsingular ℤ ℤ :=
    (Ring.isLeftNonsingular_iff ℤ).mp Ring.isLeftNonsingular_int
  have hej : Module.IsRelEjective ℤ M₁ ℤ :=
    (Module.IsRelativelyInjective.of_injective (R := ℤ) (E := M₁) (M := ℤ)).isRelEjective
  have hinj₁ : Module.IsRelativelyInjective ℤ (Module.secondSingularSubmodule ℤ M₁) ℤ := by
    have : Module.Injective ℤ (Module.secondSingularSubmodule ℤ M₁) :=
      Module.Injective.of_isCompl
        (secondSingularSubmodule_int_rat_mod_one_eq_top.symm ▸ isCompl_top_bot)
    exact Module.IsRelativelyInjective.of_injective
  have hinj₂ : Module.IsRelativelyInjective ℤ (Module.secondSingularSubmodule ℤ ℤ) M₁ := by
    have : Subsingleton (Module.secondSingularSubmodule ℤ ℤ) :=
      (Module.secondSingularSubmodule_eq_bot_iff.mpr hns) ▸ inferInstance
    exact Module.isRelativelyInjective_subsingleton_left
  exact ⟨nontrivial_rat_mod_one, injective_int_rat_mod_one,
    secondSingularSubmodule_int_rat_mod_one_eq_top, hns,
    isExtending_prod_iff_secondSingularSubmodule hej hinj₁ hinj₂,
    isExtending_prod_of_isNonsingular_right hns hej hinj₁⟩
end IntendedDomainWitnesses
end Papers.arxiv_1005_0132
