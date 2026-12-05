module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongduo Wang and Dejun Wu, "When an S-closed submodule is a direct summand", arXiv:1005.0132 (v1),
https://arxiv.org/abs/1005.0132v1. Original paper copyright (c) 2010 Yongduo Wang and Dejun Wu,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.Module.GoldieExtending
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tercan's Matrix Ring Counterexample: A CLS-Module That Is Not Goldie-Extending

This module formalizes Smith–Tercan's complement-summand condition `(C₁₁)`, the implication from
Goldie-extending (`G`-extending) modules to `(C₁₁)`, semilinear and ring-isomorphism transport of
`Module.IsCLS`, `Papers.arxiv_1005_0132.HasC11`, and `Module.IsGoldieExtending`, and Tercan's
`2 × 2` matrix ring example over an arbitrary field `K` showing that a `CLS`-module need not
satisfy `(C₁₁)` and therefore need not be Goldie-extending.

Given any field `K` and `V = K × K`, we represent the commutative ring of `2 × 2` matrices `(aᵢⱼ)`
with `a₁₁, a₂₂ ∈ K`, `a₁₂ ∈ V`, `a₂₁ = 0`, and `a₁₁ = a₂₂` both as the trivial square-zero
extension `Papers.arxiv_1005_0132.TercanRing K = TrivSqZeroExt K (K × K)` and literally as the
`2 × 2` matrix subring
`Papers.arxiv_1005_0132.tercanMatrixSubring K`,
linked by the explicit ring isomorphism `Papers.arxiv_1005_0132.tercanMatrixRingEquiv`. For every
field `K`, the right regular module `R_R` (as well as the left regular module `{}_R R`) is a
`CLS`-module whose only `S`-closed submodule is `⊤` and whose only direct summands are `⊥` and `⊤`,
while the two disjoint one-dimensional ideals inside the square-zero radical prevent `R_R` from
having a direct-summand relative complement.

## Main declarations

- `Papers.arxiv_1005_0132.HasC11`, `Papers.arxiv_1005_0132.hasC11_iff`,
  `Papers.arxiv_1005_0132.hasC11_def`
- `Papers.arxiv_1005_0132.hasC11_of_isGoldieExtending`,
  `Papers.arxiv_1005_0132.instHasC11OfIsGoldieExtending`,
  `Papers.arxiv_1005_0132.hasC11_int_prod_zmod_two`
- `Papers.arxiv_1005_0132.hasC11_of_linearEquiv`,
  `Papers.arxiv_1005_0132.hasC11_iff_of_semilinearEquiv`,
  `Papers.arxiv_1005_0132.isCLS_iff_of_semilinearEquiv`,
  `Papers.arxiv_1005_0132.isGoldieExtending_iff_of_semilinearEquiv`
- `Papers.arxiv_1005_0132.rightRegularSemilinearEquiv`,
  `Papers.arxiv_1005_0132.rightRegularSemilinearEquiv_def`,
  `Papers.arxiv_1005_0132.rightRegularSemilinearEquiv_apply`,
  `Papers.arxiv_1005_0132.isCLS_op_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.hasC11_op_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.isGoldieExtending_op_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.isCLS_self_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.hasC11_self_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.isGoldieExtending_self_iff_of_ringEquiv`,
  `Papers.arxiv_1005_0132.isCLS_op_self_iff`,
  `Papers.arxiv_1005_0132.hasC11_op_self_iff`,
  `Papers.arxiv_1005_0132.isGoldieExtending_op_self_iff`
- `Papers.arxiv_1005_0132.TercanRing`, `Papers.arxiv_1005_0132.tercanMatrixOf`,
  `Papers.arxiv_1005_0132.tercanMatrixOf_def`,
  `Papers.arxiv_1005_0132.tercanMatrixOf_zero_zero`,
  `Papers.arxiv_1005_0132.tercanMatrixOf_zero_one`,
  `Papers.arxiv_1005_0132.tercanMatrixOf_one_zero`,
  `Papers.arxiv_1005_0132.tercanMatrixOf_one_one`
- `Papers.arxiv_1005_0132.tercanMatrixSubring`,
  `Papers.arxiv_1005_0132.tercanMatrixSubring_def`,
  `Papers.arxiv_1005_0132.mem_tercanMatrixSubring_iff`,
  `Papers.arxiv_1005_0132.mem_tercanMatrixSubring_iff_entries`,
  `Papers.arxiv_1005_0132.tercanMatrixMk`, `Papers.arxiv_1005_0132.tercanMatrixMk_def`,
  `Papers.arxiv_1005_0132.coe_tercanMatrixMk`
- `Papers.arxiv_1005_0132.tercanMatrixRingEquiv`,
  `Papers.arxiv_1005_0132.tercanMatrixRingEquiv_def`,
  `Papers.arxiv_1005_0132.tercanMatrixRingEquiv_apply`,
  `Papers.arxiv_1005_0132.tercanMatrixRingEquiv_symm_apply`,
  `Papers.arxiv_1005_0132.tercanMatrixRingEquiv_tercanMatrixMk`
- `Papers.arxiv_1005_0132.isCLS_trivSqZeroExt_self`,
  `Papers.arxiv_1005_0132.not_hasC11_trivSqZeroExt_self`,
  `Papers.arxiv_1005_0132.not_isGoldieExtending_trivSqZeroExt_self`,
  `Papers.arxiv_1005_0132.isCLS_trivSqZeroExt_op`,
  `Papers.arxiv_1005_0132.not_hasC11_trivSqZeroExt_op`,
  `Papers.arxiv_1005_0132.not_isGoldieExtending_trivSqZeroExt_op`
- `Papers.arxiv_1005_0132.isCLS_tercanMatrixSubring_self`,
  `Papers.arxiv_1005_0132.not_hasC11_tercanMatrixSubring_self`,
  `Papers.arxiv_1005_0132.not_isGoldieExtending_tercanMatrixSubring_self`,
  `Papers.arxiv_1005_0132.isCLS_tercanMatrixSubring_op`,
  `Papers.arxiv_1005_0132.not_hasC11_tercanMatrixSubring_op`,
  `Papers.arxiv_1005_0132.not_isGoldieExtending_tercanMatrixSubring_op`,
  `Papers.arxiv_1005_0132.isCLS_and_not_hasC11_and_not_isGoldieExtending_tercanMatrixSubring_op`
- `Papers.arxiv_1005_0132.isCLS_tercanMatrixSubring_rat_op`,
  `Papers.arxiv_1005_0132.not_hasC11_tercanMatrixSubring_rat_op`,
  `Papers.arxiv_1005_0132.not_isGoldieExtending_tercanMatrixSubring_rat_op`

## Source correspondence

- `main.tex` (`arXiv:1005.0132v1`), Section 2
  (`Preliminary results`), Example 2.4 (`main.tex` lines 149–159):
  - Cited implication `[1, Proposition 1.6]` (Akalan–Birkenmeier–Tercan, *Goldie extending
    modules*, Comm. Algebra 37 (2009), 663–683): `Papers.arxiv_1005_0132.HasC11`,
    `Papers.arxiv_1005_0132.hasC11_of_isGoldieExtending`.
  - Matrix ring construction and `[8, Example 14]` (Tercan, *On CLS-modules*, Rocky Mountain J.
    Math. 25 (1995), 1557–1564): `Papers.arxiv_1005_0132.TercanRing`,
    `Papers.arxiv_1005_0132.tercanMatrixSubring`,
    `Papers.arxiv_1005_0132.tercanMatrixRingEquiv`,
    `Papers.arxiv_1005_0132.isCLS_trivSqZeroExt_op`,
    `Papers.arxiv_1005_0132.not_hasC11_trivSqZeroExt_op`,
    `Papers.arxiv_1005_0132.not_isGoldieExtending_trivSqZeroExt_op`,
    `Papers.arxiv_1005_0132.isCLS_tercanMatrixSubring_op`,
    `Papers.arxiv_1005_0132.not_hasC11_tercanMatrixSubring_op`,
    `Papers.arxiv_1005_0132.not_isGoldieExtending_tercanMatrixSubring_op`,
    `Papers.arxiv_1005_0132.isCLS_and_not_hasC11_and_not_isGoldieExtending_tercanMatrixSubring_op`
      (Example 2.4).
-/

@[expose] public section

open scoped RightActions

namespace Papers.arxiv_1005_0132

/-! ### 1. Condition `(C₁₁)` and Goldie-extending modules -/

section HasC11
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- A left `R`-module `M` satisfies Smith–Tercan's condition `(C₁₁)` (`HasC11`) if every submodule
`X` of `M` admits a relative complement `L` (`Maximal (Disjoint X) L`) that is a direct summand of
`M` (`∃ D : Submodule R M, IsCompl L D`). -/
class HasC11 : Prop where
  /-- Every submodule `X` of `M` admits a relative complement `L` that is a direct summand of `M`.
  -/
  exists_maximal_disjoint_and_isCompl :
    ∀ X : Submodule R M, ∃ L D : Submodule R M, Maximal (Disjoint X) L ∧ IsCompl L D

/-- Characterization of `HasC11` via direct-summand relative complements. -/
@[grind =]
theorem hasC11_iff :
    HasC11 R M ↔
      ∀ X : Submodule R M, ∃ L D : Submodule R M, Maximal (Disjoint X) L ∧ IsCompl L D :=
  ⟨fun h ↦ h.exists_maximal_disjoint_and_isCompl, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `HasC11`. -/
theorem hasC11_def :
    HasC11 R M =
      (∀ X : Submodule R M, ∃ L D : Submodule R M, Maximal (Disjoint X) L ∧ IsCompl L D) :=
  propext hasC11_iff

/-- Every Goldie-extending (`G`-extending) left `R`-module satisfies condition `(C₁₁)`
(`Papers.arxiv_1005_0132.HasC11`). -/
theorem hasC11_of_isGoldieExtending [Module.IsGoldieExtending R M] : HasC11 R M := by
  rw [hasC11_iff]
  intro X
  obtain ⟨Y, hY⟩ := Submodule.exists_maximal_disjoint X
  obtain ⟨D, K, hDK, hessY, hessD⟩ := (Module.isGoldieExtending_iff.mp ‹_›) Y
  have hXD_disj : Disjoint X D := by
    refine Submodule.disjoint_def.mpr fun x hxX hxD ↦ ?_
    by_contra hx0
    obtain ⟨r, hrYD, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessD x hxD hx0
    exact hr0 (Submodule.disjoint_def.mp hY.prop (r • x) (X.smul_mem r hxX) hrYD.1)
  have hess_X : TauCeti.IsEssential (X.comap X.subtype) := by
    rw [Submodule.comap_subtype_self]
    exact TauCeti.isEssential_top
  have hess_sup_XY : TauCeti.IsEssential ((X ⊔ (Y ⊓ D)).comap (X ⊔ Y).subtype) :=
    Submodule.isEssential_sup_of_disjoint hY.prop hess_X hessY
  have hess_X_inf : TauCeti.IsEssential (X ⊔ (Y ⊓ D)) :=
    (TauCeti.isEssential_iff_comap_subtype_and_isEssential
      (sup_le_sup_left inf_le_left X)).mpr
      ⟨hess_sup_XY, Submodule.isEssential_sup_of_maximal_disjoint hY⟩
  have hess_XD : TauCeti.IsEssential (X ⊔ D) :=
    hess_X_inf.mono (sup_le_sup_left inf_le_right X)
  have hD_closed : D.IsClosedSubmodule := Submodule.IsClosedSubmodule.of_isCompl hDK
  refine ⟨D, K, ⟨hXD_disj, fun L hXL hDL ↦ ?_⟩, hDK⟩
  suffices hess_DL : TauCeti.IsEssential (D.comap L.subtype) from
    (Submodule.isClosedSubmodule_iff.mp hD_closed L hDL hess_DL).ge
  refine TauCeti.isEssential_comap_subtype_iff.mpr fun y hyL hy0 ↦ ?_
  obtain ⟨r, hrXD, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess_XD y hy0
  obtain ⟨x, hxX, d, hdD, hxdy⟩ := Submodule.mem_sup.mp hrXD
  have hx0 : x = 0 := Submodule.disjoint_def.mp hXL x hxX
    (eq_sub_of_add_eq hxdy ▸ sub_mem (L.smul_mem r hyL) (hDL hdD))
  rw [hx0, zero_add] at hxdy
  exact ⟨r, hxdy ▸ hdD, hr0⟩

/-- Every Goldie-extending left `R`-module carries an instance of
`Papers.arxiv_1005_0132.HasC11`. -/
instance instHasC11OfIsGoldieExtending [Module.IsGoldieExtending R M] : HasC11 R M :=
  hasC11_of_isGoldieExtending

/-- Concrete non-extending witness: the `ℤ`-module `ℤ × ZMod 2` satisfies condition `(C₁₁)`. -/
theorem hasC11_int_prod_zmod_two : HasC11 ℤ (ℤ × ZMod 2) :=
  let _ := Module.isGoldieExtending_int_prod_zmod_two
  inferInstance

end HasC11

/-! ### 2. Semilinear and ring-isomorphism transport -/

section SemilinearTransport
variable {R₁ R₂ M₁ M₂ : Type*} [Ring R₁] [Ring R₂]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]

private lemma isEssential_map_semilinearEquiv_iff (e : M₁ ≃ₛₗ[σ₁₂] M₂) {N : Submodule R₁ M₁} :
    TauCeti.IsEssential (N.map (e : M₁ →ₛₗ[σ₁₂] M₂)) ↔ TauCeti.IsEssential N := by
  let Φ : Submodule R₁ M₁ ≃o Submodule R₂ M₂ := Submodule.orderIsoMapComap e
  change TauCeti.IsEssential (Φ N) ↔ TauCeti.IsEssential N
  rw [TauCeti.isEssential_iff, TauCeti.isEssential_iff]
  refine ⟨fun h K hNK ↦ ?_, fun h K₂ hNK₂ ↦ ?_⟩
  · have hbot : Φ N ⊓ Φ K = ⊥ := by rw [← Φ.map_inf, hNK, Φ.map_bot]
    exact Φ.injective ((h (Φ K) hbot).trans Φ.map_bot.symm)
  · have hbot : N ⊓ Φ.symm K₂ = ⊥ := by
      apply Φ.injective
      rw [Φ.map_inf, Φ.apply_symm_apply, hNK₂, Φ.map_bot]
    exact Φ.symm.injective ((h (Φ.symm K₂) hbot).trans Φ.symm.map_bot.symm)

private lemma comap_subtype_map_semilinearEquiv (e : M₁ ≃ₛₗ[σ₁₂] M₂) (U V : Submodule R₁ M₁) :
    (U.map (e : M₁ →ₛₗ[σ₁₂] M₂)).comap (V.map (e : M₁ →ₛₗ[σ₁₂] M₂)).subtype =
      (U.comap V.subtype).map (e.submoduleMap V : V →ₛₗ[σ₁₂] ↥(V.map (e : M₁ →ₛₗ[σ₁₂] M₂))) := by
  ext ⟨y, hy⟩
  obtain ⟨x, hxV, rfl⟩ := hy
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
  refine ⟨fun ⟨x', hx'U, hxx'⟩ ↦ ⟨⟨x, hxV⟩, e.injective hxx' ▸ hx'U, rfl⟩, ?_⟩
  rintro ⟨⟨x', _⟩, hx'U, hxx'⟩
  exact ⟨x', hx'U, congrArg Subtype.val hxx'⟩

private lemma isEssential_comap_subtype_map_semilinearEquiv_iff (e : M₁ ≃ₛₗ[σ₁₂] M₂)
    {U V : Submodule R₁ M₁} :
    TauCeti.IsEssential
      ((U.map (e : M₁ →ₛₗ[σ₁₂] M₂)).comap (V.map (e : M₁ →ₛₗ[σ₁₂] M₂)).subtype) ↔
      TauCeti.IsEssential (U.comap V.subtype) := by
  rw [comap_subtype_map_semilinearEquiv, isEssential_map_semilinearEquiv_iff]

private def ringSemilinearEquivOfInvPair : R₁ ≃ₛₗ[σ₁₂] R₂ :=
  { RingHomInvPair.toRingEquiv σ₁₂ σ₂₁ with
    map_smul' r x := map_mul σ₁₂ r x }

private lemma map_torsionOf_semilinearEquiv (e : M₁ ≃ₛₗ[σ₁₂] M₂) (m : M₁) :
    Submodule.map
      (ringSemilinearEquivOfInvPair (σ₁₂ := σ₁₂) (σ₂₁ := σ₂₁) : R₁ →ₛₗ[σ₁₂] R₂)
      (Ideal.torsionOf R₁ M₁ m) = Ideal.torsionOf R₂ M₂ (e m) := by
  ext r₂
  simp only [Submodule.mem_map, Ideal.mem_torsionOf_iff]
  refine ⟨?_, fun hr₂ ↦ ⟨σ₂₁ r₂, ?_, RingHomInvPair.comp_apply_eq₂⟩⟩
  · rintro ⟨r₁, hr₁, rfl⟩
    change σ₁₂ r₁ • e m = 0
    rw [← e.map_smulₛₗ, hr₁, map_zero]
  · apply e.injective
    rw [e.map_smulₛₗ, RingHomInvPair.comp_apply_eq₂, hr₂, map_zero]

private lemma isNonsingular_semilinearEquiv_iff (e : M₁ ≃ₛₗ[σ₁₂] M₂) :
    Module.IsNonsingular R₁ M₁ ↔ Module.IsNonsingular R₂ M₂ := by
  rw [Module.isNonsingular_iff_forall_ne_zero, Module.isNonsingular_iff_forall_ne_zero]
  refine ⟨fun h₁ y hy ↦ ?_, fun h₂ x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_torsionOf_semilinearEquiv e x, isEssential_map_semilinearEquiv_iff] at hy
    rw [h₁ x hy, map_zero]
  · apply e.injective
    rw [map_zero]
    refine h₂ (e x) ?_
    rw [← map_torsionOf_semilinearEquiv e x, isEssential_map_semilinearEquiv_iff]
    exact hx

private lemma isSClosed_orderIsoMapComap_iff (e : M₁ ≃ₛₗ[σ₁₂] M₂) {N : Submodule R₁ M₁} :
    (Submodule.orderIsoMapComap e N).IsSClosed ↔ N.IsSClosed := by
  rw [Submodule.isSClosed_iff, Submodule.isSClosed_iff]
  exact (isNonsingular_semilinearEquiv_iff
    (Submodule.Quotient.equiv N (Submodule.orderIsoMapComap e N) e rfl)).symm

/-- Condition `(C₁₁)` (`HasC11`) transfers forward along any semilinear equivalence whose scalar
ring homomorphisms form an inverse pair. -/
theorem hasC11_of_linearEquiv [HasC11 R₁ M₁] (e : M₁ ≃ₛₗ[σ₁₂] M₂) : HasC11 R₂ M₂ := by
  let Φ : Submodule R₁ M₁ ≃o Submodule R₂ M₂ := Submodule.orderIsoMapComap e
  rw [hasC11_iff]
  intro X₂
  obtain ⟨L₁, D₁, hMax₁, hCompl₁⟩ := (hasC11_iff.mp ‹_›) (Φ.symm X₂)
  refine ⟨Φ L₁, Φ D₁, ⟨?_, fun K₂ hXK₂ hLK₂ ↦ ?_⟩, Φ.isCompl_iff.mp hCompl₁⟩
  · rw [← Φ.apply_symm_apply X₂, disjoint_iff, ← Φ.map_inf, ← Φ.map_bot, Φ.injective.eq_iff,
      ← disjoint_iff]
    exact hMax₁.prop
  · have hdisj₁ : Disjoint (Φ.symm X₂) (Φ.symm K₂) := by
      rw [disjoint_iff, ← Φ.symm.map_inf, ← Φ.symm.map_bot, Φ.symm.injective.eq_iff,
        ← disjoint_iff]
      exact hXK₂
    have hle₁ : L₁ ≤ Φ.symm K₂ := by
      rw [← Φ.symm_apply_apply L₁]
      exact Φ.symm.monotone hLK₂
    have hge₁ : Φ.symm K₂ ≤ L₁ := hMax₁.le_of_ge hdisj₁ hle₁
    rw [← Φ.apply_symm_apply K₂]
    exact Φ.monotone hge₁

/-- Any semilinear equivalence over mutually inverse ring homomorphisms preserves and reflects
condition `(C₁₁)` (`HasC11`). -/
theorem hasC11_iff_of_semilinearEquiv (e : M₁ ≃ₛₗ[σ₁₂] M₂) :
    HasC11 R₁ M₁ ↔ HasC11 R₂ M₂ :=
  ⟨fun _ ↦ hasC11_of_linearEquiv e, fun _ ↦ hasC11_of_linearEquiv e.symm⟩

/-- Any semilinear equivalence over mutually inverse ring homomorphisms preserves and reflects
`Module.IsCLS`. -/
theorem isCLS_iff_of_semilinearEquiv (e : M₁ ≃ₛₗ[σ₁₂] M₂) :
    Module.IsCLS R₁ M₁ ↔ Module.IsCLS R₂ M₂ := by
  let Φ : Submodule R₁ M₁ ≃o Submodule R₂ M₂ := Submodule.orderIsoMapComap e
  rw [Module.isCLS_iff, Module.isCLS_iff]
  refine ⟨fun h₁ N₂ hN₂ ↦ ?_, fun h₂ N₁ hN₁ ↦ ?_⟩
  · have hN₁ : (Φ.symm N₂).IsSClosed := by
      rw [← isSClosed_orderIsoMapComap_iff e, show Submodule.orderIsoMapComap e (Φ.symm N₂) = N₂
        from Φ.apply_symm_apply N₂]
      exact hN₂
    obtain ⟨K₁, hK₁⟩ := h₁ (Φ.symm N₂) hN₁
    refine ⟨Φ K₁, ?_⟩
    have hmap := Φ.isCompl_iff.mp hK₁
    rwa [Φ.apply_symm_apply] at hmap
  · obtain ⟨K₂, hK₂⟩ := h₂ (Φ N₁) ((isSClosed_orderIsoMapComap_iff e).mpr hN₁)
    refine ⟨Φ.symm K₂, ?_⟩
    have hmap := Φ.symm.isCompl_iff.mp hK₂
    rwa [Φ.symm_apply_apply] at hmap

private lemma isGoldieExtending_of_semilinearEquiv [Module.IsGoldieExtending R₁ M₁]
    (e : M₁ ≃ₛₗ[σ₁₂] M₂) : Module.IsGoldieExtending R₂ M₂ := by
  let Φ : Submodule R₁ M₁ ≃o Submodule R₂ M₂ := Submodule.orderIsoMapComap e
  rw [Module.isGoldieExtending_iff]
  intro X₂
  set X₁ : Submodule R₁ M₁ := Φ.symm X₂
  have hX₂ : X₂ = Φ X₁ := (Φ.apply_symm_apply X₂).symm
  obtain ⟨D₁, K₁, hDK₁, hessX₁, hessD₁⟩ := (Module.isGoldieExtending_iff.mp ‹_›) X₁
  refine ⟨Φ D₁, Φ K₁, Φ.isCompl_iff.mp hDK₁, ?_, ?_⟩
  · rw [hX₂, ← Φ.map_inf]
    exact (isEssential_comap_subtype_map_semilinearEquiv_iff e).mpr hessX₁
  · rw [hX₂, ← Φ.map_inf]
    exact (isEssential_comap_subtype_map_semilinearEquiv_iff e).mpr hessD₁

/-- Any semilinear equivalence over mutually inverse ring homomorphisms preserves and reflects
`Module.IsGoldieExtending`. -/
theorem isGoldieExtending_iff_of_semilinearEquiv (e : M₁ ≃ₛₗ[σ₁₂] M₂) :
    Module.IsGoldieExtending R₁ M₁ ↔ Module.IsGoldieExtending R₂ M₂ :=
  ⟨fun _ ↦ isGoldieExtending_of_semilinearEquiv e,
   fun _ ↦ isGoldieExtending_of_semilinearEquiv e.symm⟩

end SemilinearTransport

section RingEquivTransport
variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]

/-- A ring isomorphism `e : R₁ ≃+* R₂` induces a semilinear equivalence between the right regular
modules `R₁` (over `R₁ᵐᵒᵖ`) and `R₂` (over `R₂ᵐᵒᵖ`) along `e.op : R₁ᵐᵒᵖ →+* R₂ᵐᵒᵖ`. -/
def rightRegularSemilinearEquiv (e : R₁ ≃+* R₂) :
    have := RingHomInvPair.of_ringEquiv e.op
    have := RingHomInvPair.of_ringEquiv_symm e.op
    R₁ ≃ₛₗ[(e.op : R₁ᵐᵒᵖ →+* R₂ᵐᵒᵖ)] R₂ :=
  have := RingHomInvPair.of_ringEquiv e.op
  have := RingHomInvPair.of_ringEquiv_symm e.op
  { e with
    map_smul' a x := by
      change e (x * MulOpposite.unop a) = e x * MulOpposite.unop (e.op a)
      rw [map_mul]
      rfl }

/-- Definitional expansion of `rightRegularSemilinearEquiv` on elements. -/
theorem rightRegularSemilinearEquiv_def (e : R₁ ≃+* R₂) (x : R₁) :
    rightRegularSemilinearEquiv e x = e x := rfl

@[simp, grind =]
theorem rightRegularSemilinearEquiv_apply (e : R₁ ≃+* R₂) (x : R₁) :
    rightRegularSemilinearEquiv e x = e x := rfl

/-- A ring isomorphism preserves and reflects `Module.IsCLS` on right regular modules. -/
theorem isCLS_op_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    Module.IsCLS R₁ᵐᵒᵖ R₁ ↔ Module.IsCLS R₂ᵐᵒᵖ R₂ := by
  have := RingHomInvPair.of_ringEquiv e.op
  have := RingHomInvPair.of_ringEquiv_symm e.op
  exact isCLS_iff_of_semilinearEquiv (rightRegularSemilinearEquiv e)

/-- A ring isomorphism preserves and reflects `HasC11` on right regular modules. -/
theorem hasC11_op_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    HasC11 R₁ᵐᵒᵖ R₁ ↔ HasC11 R₂ᵐᵒᵖ R₂ := by
  have := RingHomInvPair.of_ringEquiv e.op
  have := RingHomInvPair.of_ringEquiv_symm e.op
  exact hasC11_iff_of_semilinearEquiv (rightRegularSemilinearEquiv e)

/-- A ring isomorphism preserves and reflects `Module.IsGoldieExtending` on right regular
modules. -/
theorem isGoldieExtending_op_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    Module.IsGoldieExtending R₁ᵐᵒᵖ R₁ ↔ Module.IsGoldieExtending R₂ᵐᵒᵖ R₂ := by
  have := RingHomInvPair.of_ringEquiv e.op
  have := RingHomInvPair.of_ringEquiv_symm e.op
  exact isGoldieExtending_iff_of_semilinearEquiv (rightRegularSemilinearEquiv e)

/-- A ring isomorphism preserves and reflects `Module.IsCLS` on left regular modules. -/
theorem isCLS_self_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    Module.IsCLS R₁ R₁ ↔ Module.IsCLS R₂ R₂ := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  exact isCLS_iff_of_semilinearEquiv e.toSemilinearEquiv

/-- A ring isomorphism preserves and reflects `HasC11` on left regular modules. -/
theorem hasC11_self_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    HasC11 R₁ R₁ ↔ HasC11 R₂ R₂ := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  exact hasC11_iff_of_semilinearEquiv e.toSemilinearEquiv

/-- A ring isomorphism preserves and reflects `Module.IsGoldieExtending` on left regular
modules. -/
theorem isGoldieExtending_self_iff_of_ringEquiv (e : R₁ ≃+* R₂) :
    Module.IsGoldieExtending R₁ R₁ ↔ Module.IsGoldieExtending R₂ R₂ := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  exact isGoldieExtending_iff_of_semilinearEquiv e.toSemilinearEquiv

end RingEquivTransport

section CommRingSelfOp
variable {S : Type*} [CommRing S]

variable (S) in
private def commRingSelfToOpSemilinearEquiv :
    have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite S)
    have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite S)
    S ≃ₛₗ[(RingEquiv.toOpposite S : S →+* Sᵐᵒᵖ)] S :=
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite S)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite S)
  { toFun x := x
    invFun x := x
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' a x := mul_comm a x }

/-- Over a commutative ring `S`, the right regular module `S_S` (`Module Sᵐᵒᵖ S`) is a `CLS`-module
if and only if the left regular module `{}_S S` (`Module S S`) is a `CLS`-module. -/
theorem isCLS_op_self_iff : Module.IsCLS Sᵐᵒᵖ S ↔ Module.IsCLS S S := by
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite S)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite S)
  exact (isCLS_iff_of_semilinearEquiv (commRingSelfToOpSemilinearEquiv S)).symm

/-- Over a commutative ring `S`, the right regular module `S_S` satisfies `HasC11` if and only if
the left regular module `{}_S S` satisfies `HasC11`. -/
theorem hasC11_op_self_iff : HasC11 Sᵐᵒᵖ S ↔ HasC11 S S := by
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite S)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite S)
  exact (hasC11_iff_of_semilinearEquiv (commRingSelfToOpSemilinearEquiv S)).symm

/-- Over a commutative ring `S`, the right regular module `S_S` is Goldie-extending if and only if
the left regular module `{}_S S` is Goldie-extending. -/
theorem isGoldieExtending_op_self_iff :
    Module.IsGoldieExtending Sᵐᵒᵖ S ↔ Module.IsGoldieExtending S S := by
  have := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite S)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite S)
  exact (isGoldieExtending_iff_of_semilinearEquiv (commRingSelfToOpSemilinearEquiv S)).symm

end CommRingSelfOp

/-! ### 3. Tercan's `2 × 2` matrix subring and trivial square-zero extension presentation -/

/-- Canonical trivial square-zero extension carrier `TrivSqZeroExt K (K × K)` underlying Tercan's
`2 × 2` matrix ring over a field `K`. -/
abbrev TercanRing (K : Type*) := TrivSqZeroExt K (K × K)

section TercanMatrixRing
variable {K : Type*} [Field K]

/-- The `2 × 2` matrix over `TrivSqZeroExt K (K × K)` with diagonal entries `TrivSqZeroExt.inl a`,
superdiagonal `(0, 1)` entry `TrivSqZeroExt.inr v`, and `(1, 0)` entry `0`. -/
def tercanMatrixOf (a : K) (v : K × K) :
    Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K)) :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => TrivSqZeroExt.inl a
    | ⟨0, _⟩, ⟨1, _⟩ => TrivSqZeroExt.inr v
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => TrivSqZeroExt.inl a

/-- Definitional expansion of `Papers.arxiv_1005_0132.tercanMatrixOf`. -/
theorem tercanMatrixOf_def (a : K) (v : K × K) :
    tercanMatrixOf a v =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => TrivSqZeroExt.inl a
        | ⟨0, _⟩, ⟨1, _⟩ => TrivSqZeroExt.inr v
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => TrivSqZeroExt.inl a := rfl

@[simp, grind =]
theorem tercanMatrixOf_zero_zero (a : K) (v : K × K) :
    tercanMatrixOf a v 0 0 = TrivSqZeroExt.inl a := rfl

@[simp, grind =]
theorem tercanMatrixOf_zero_one (a : K) (v : K × K) :
    tercanMatrixOf a v 0 1 = TrivSqZeroExt.inr v := rfl

@[simp, grind =]
theorem tercanMatrixOf_one_zero (a : K) (v : K × K) :
    tercanMatrixOf a v 1 0 = 0 := rfl

@[simp, grind =]
theorem tercanMatrixOf_one_one (a : K) (v : K × K) :
    tercanMatrixOf a v 1 1 = TrivSqZeroExt.inl a := rfl

private lemma tercanMatrixOf_zero :
    tercanMatrixOf (0 : K) (0 : K × K) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma tercanMatrixOf_one :
    tercanMatrixOf (1 : K) (0 : K × K) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma tercanMatrixOf_add (a₁ a₂ : K) (v₁ v₂ : K × K) :
    tercanMatrixOf (a₁ + a₂) (v₁ + v₂) = tercanMatrixOf a₁ v₁ + tercanMatrixOf a₂ v₂ := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma tercanMatrixOf_neg (a : K) (v : K × K) :
    tercanMatrixOf (-a) (-v) = -tercanMatrixOf a v := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma tercanMatrixOf_mul (a₁ a₂ : K) (v₁ v₂ : K × K) :
    tercanMatrixOf (a₁ * a₂) (a₁ •> v₂ + v₁ <• a₂) =
      tercanMatrixOf a₁ v₁ * tercanMatrixOf a₂ v₂ := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl]

variable (K) in
/-- Tercan's `2 × 2` matrix subring of `Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K))`,
consisting of all matrices `(aᵢⱼ)` with equal diagonal entries `a₁₁ = a₂₂ ∈ K`, upper-right entry
`a₁₂ ∈ K × K`, and lower-left entry `a₂₁ = 0`. -/
def tercanMatrixSubring : Subring (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K))) where
  carrier := {A | ∃ (a : K) (v : K × K), A = tercanMatrixOf a v}
  mul_mem' := by
    rintro _ _ ⟨a₁, v₁, rfl⟩ ⟨a₂, v₂, rfl⟩
    exact ⟨a₁ * a₂, a₁ •> v₂ + v₁ <• a₂, (tercanMatrixOf_mul a₁ a₂ v₁ v₂).symm⟩
  one_mem' := by
    exact ⟨1, 0, tercanMatrixOf_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨a₁, v₁, rfl⟩ ⟨a₂, v₂, rfl⟩
    exact ⟨a₁ + a₂, v₁ + v₂, (tercanMatrixOf_add a₁ a₂ v₁ v₂).symm⟩
  zero_mem' := by
    exact ⟨0, 0, tercanMatrixOf_zero.symm⟩
  neg_mem' := by
    rintro _ ⟨a, v, rfl⟩
    exact ⟨-a, -v, (tercanMatrixOf_neg a v).symm⟩

variable (K) in
/-- Underlying carrier characterization of `Papers.arxiv_1005_0132.tercanMatrixSubring`. -/
theorem tercanMatrixSubring_def :
    (tercanMatrixSubring K : Set (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K)))) =
      {A | ∃ (a : K) (v : K × K), A = tercanMatrixOf a v} := rfl

@[simp, grind =]
theorem mem_tercanMatrixSubring_iff
    {A : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K))} :
    A ∈ tercanMatrixSubring K ↔ ∃ (a : K) (v : K × K), A = tercanMatrixOf a v := Iff.rfl

/-- Entrywise characterization of membership in `Papers.arxiv_1005_0132.tercanMatrixSubring`:
`a₁₁, a₂₂ ∈ K`, `a₁₂ ∈ K × K`, `a₂₁ = 0`, and `a₁₁ = a₂₂`. -/
theorem mem_tercanMatrixSubring_iff_entries
    {A : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K))} :
    A ∈ tercanMatrixSubring K ↔
      (∃ a₁₁ : K, A 0 0 = TrivSqZeroExt.inl a₁₁) ∧
        (∃ a₂₂ : K, A 1 1 = TrivSqZeroExt.inl a₂₂) ∧
        (∃ a₁₂ : K × K, A 0 1 = TrivSqZeroExt.inr a₁₂) ∧
        A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  rw [mem_tercanMatrixSubring_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, v, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩, ⟨v, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨a₁₁, h00⟩, -, ⟨a₁₂, h01⟩, h10, hdiag⟩
    refine ⟨a₁₁, a₁₂, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact hdiag.symm.trans h00

/-- Bundled constructor for an element of `Papers.arxiv_1005_0132.tercanMatrixSubring` from
`(a : K)` and `(v : K × K)`. -/
def tercanMatrixMk (a : K) (v : K × K) : tercanMatrixSubring K :=
  ⟨tercanMatrixOf a v, a, v, rfl⟩

/-- Definitional expansion of `Papers.arxiv_1005_0132.tercanMatrixMk`. -/
theorem tercanMatrixMk_def (a : K) (v : K × K) :
    tercanMatrixMk a v = ⟨tercanMatrixOf a v, a, v, rfl⟩ := rfl

@[simp, grind =]
theorem coe_tercanMatrixMk (a : K) (v : K × K) :
    (tercanMatrixMk a v : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt K (K × K))) =
      tercanMatrixOf a v := rfl

variable (K) in
/-- Canonical ring isomorphism between Tercan's `2 × 2` matrix subring
`Papers.arxiv_1005_0132.tercanMatrixSubring K` and `TrivSqZeroExt K (K × K)`. -/
def tercanMatrixRingEquiv : tercanMatrixSubring K ≃+* TrivSqZeroExt K (K × K) where
  toFun A := TrivSqZeroExt.inl (A.1 0 0).fst + TrivSqZeroExt.inr (A.1 0 1).snd
  invFun x := tercanMatrixMk x.fst x.snd
  left_inv A := by
    obtain ⟨a, v, hA⟩ := A.2
    apply Subtype.ext
    dsimp only
    rw [coe_tercanMatrixMk, hA]
    simp
  right_inv x := TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  map_mul' A B := by
    obtain ⟨a₁, v₁, hA⟩ := A.2
    obtain ⟨a₂, v₂, hB⟩ := B.2
    have hAB : (A * B).1 = tercanMatrixOf (a₁ * a₂) (a₁ •> v₂ + v₁ <• a₂) := by
      change A.1 * B.1 = _
      rw [hA, hB, tercanMatrixOf_mul]
    rw [hAB, hA, hB]
    ext <;> simp
  map_add' A B := by
    obtain ⟨a₁, v₁, hA⟩ := A.2
    obtain ⟨a₂, v₂, hB⟩ := B.2
    have hAB : (A + B).1 = tercanMatrixOf (a₁ + a₂) (v₁ + v₂) := by
      change A.1 + B.1 = _
      rw [hA, hB, tercanMatrixOf_add]
    rw [hAB, hA, hB]
    ext <;> simp

variable (K) in
/-- Definitional expansion of `Papers.arxiv_1005_0132.tercanMatrixRingEquiv` on elements. -/
theorem tercanMatrixRingEquiv_def (A : tercanMatrixSubring K) :
    tercanMatrixRingEquiv K A =
      TrivSqZeroExt.inl (A.1 0 0).fst + TrivSqZeroExt.inr (A.1 0 1).snd := rfl

@[simp, grind =]
theorem tercanMatrixRingEquiv_apply (A : tercanMatrixSubring K) :
    tercanMatrixRingEquiv K A =
      TrivSqZeroExt.inl (A.1 0 0).fst + TrivSqZeroExt.inr (A.1 0 1).snd := rfl

@[simp, grind =]
theorem tercanMatrixRingEquiv_symm_apply (x : TrivSqZeroExt K (K × K)) :
    (tercanMatrixRingEquiv K).symm x = tercanMatrixMk x.fst x.snd := rfl

/-- Evaluation of `Papers.arxiv_1005_0132.tercanMatrixRingEquiv` on
`Papers.arxiv_1005_0132.tercanMatrixMk`. -/
theorem tercanMatrixRingEquiv_tercanMatrixMk (a : K) (v : K × K) :
    tercanMatrixRingEquiv K (tercanMatrixMk a v) =
      TrivSqZeroExt.inl a + TrivSqZeroExt.inr v := rfl

end TercanMatrixRing

/-! ### 4. Proof that `R_R` is `CLS`, fails `(C₁₁)`, and is not Goldie-extending -/

section Counterexample
variable {K : Type*} [Field K]

private def sqZeroIdeal : Ideal (TrivSqZeroExt K (K × K)) :=
  RingHom.ker (TrivSqZeroExt.fstHom K K (K × K)).toRingHom

private lemma mem_sqZeroIdeal_iff {x : TrivSqZeroExt K (K × K)} :
    x ∈ sqZeroIdeal (K := K) ↔ x.fst = 0 := Iff.rfl

private lemma eq_inr_snd_of_mem_sqZeroIdeal {x : TrivSqZeroExt K (K × K)}
    (hx : x ∈ sqZeroIdeal (K := K)) : x = TrivSqZeroExt.inr x.snd := by
  have hfst : x.fst = 0 := hx
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, hfst, TrivSqZeroExt.inl_zero, zero_add]

private lemma mul_eq_zero_of_mem_sqZeroIdeal {x y : TrivSqZeroExt K (K × K)}
    (hx : x ∈ sqZeroIdeal (K := K)) (hy : y ∈ sqZeroIdeal (K := K)) : x * y = 0 := by
  rw [eq_inr_snd_of_mem_sqZeroIdeal hx, eq_inr_snd_of_mem_sqZeroIdeal hy,
    TrivSqZeroExt.inr_mul_inr]

private lemma eq_top_of_exists_fst_ne_zero
    {N : Submodule (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K))}
    (h : ∃ x ∈ N, x.fst ≠ 0) : N = ⊤ := by
  obtain ⟨x, hxN, hxfst⟩ := h
  have h1 : (1 : TrivSqZeroExt K (K × K)) ∈ N := by
    rw [← TrivSqZeroExt.inv_mul_cancel hxfst]
    exact N.smul_mem x⁻¹ hxN
  refine eq_top_iff.mpr fun y _ ↦ ?_
  rw [← mul_one y]
  exact N.smul_mem y h1

private lemma le_sqZeroIdeal_of_ne_top
    {N : Submodule (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K))} (hN : N ≠ ⊤) :
    N ≤ sqZeroIdeal (K := K) := by
  intro x hx
  rw [mem_sqZeroIdeal_iff]
  by_contra hxfst
  exact hN (eq_top_of_exists_fst_ne_zero ⟨x, hx, hxfst⟩)

private lemma inr_one_zero_mul (x : TrivSqZeroExt K (K × K)) :
    (TrivSqZeroExt.inr ((1 : K), (0 : K)) : TrivSqZeroExt K (K × K)) * x =
      TrivSqZeroExt.inr (x.fst, 0) := by
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
  rw [mul_add, TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, add_zero, op_smul_eq_smul]
  congr 1
  ext <;> simp

private lemma isEssential_sqZeroIdeal :
    TauCeti.IsEssential (sqZeroIdeal (K := K)) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro x hx0
  by_cases hxfst : x.fst = 0
  · exact ⟨1, by simpa [mem_sqZeroIdeal_iff] using hxfst, by simpa using hx0⟩
  · refine ⟨TrivSqZeroExt.inr ((1 : K), (0 : K)), ?_, ?_⟩
    · change (TrivSqZeroExt.inr ((1 : K), (0 : K)) * x).fst = 0
      rw [inr_one_zero_mul, TrivSqZeroExt.fst_inr]
    · change TrivSqZeroExt.inr ((1 : K), (0 : K)) * x ≠ 0
      rw [inr_one_zero_mul]
      intro h0
      have hsnd := congrArg (fun z : TrivSqZeroExt K (K × K) ↦ z.snd.1) h0
      exact hxfst hsnd

private lemma eq_top_of_isSClosed
    {N : Submodule (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K))} (hN : N.IsSClosed) :
    N = ⊤ := by
  by_contra hN_ne
  have hNJ : N ≤ sqZeroIdeal (K := K) := le_sqZeroIdeal_of_ne_top hN_ne
  have hns : Module.IsNonsingular (TrivSqZeroExt K (K × K))
      (TrivSqZeroExt K (K × K) ⧸ N) := Submodule.isSClosed_iff.mp hN
  by_cases hJN : sqZeroIdeal (K := K) ≤ N
  · have hann : sqZeroIdeal (K := K) ≤
        Ideal.torsionOf (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K) ⧸ N) (N.mkQ 1) := by
      intro z hz
      rw [Ideal.mem_torsionOf_iff, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hJN hz
    have hq0 : N.mkQ 1 = 0 :=
      (Module.isNonsingular_iff_forall_ne_zero.mp hns) (N.mkQ 1)
        ((isEssential_sqZeroIdeal (K := K)).mono hann)
    have h1N : (1 : TrivSqZeroExt K (K × K)) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hq0
    exact one_ne_zero (hNJ h1N : (1 : K) = 0)
  · obtain ⟨y, hyJ, hyN⟩ := Set.not_subset.mp hJN
    have hann : sqZeroIdeal (K := K) ≤
        Ideal.torsionOf (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K) ⧸ N) (N.mkQ y) := by
      intro z hz
      rw [Ideal.mem_torsionOf_iff, ← map_smul, smul_eq_mul,
        mul_eq_zero_of_mem_sqZeroIdeal hz hyJ, map_zero]
    have hq0 : N.mkQ y = 0 :=
      (Module.isNonsingular_iff_forall_ne_zero.mp hns) (N.mkQ y)
        ((isEssential_sqZeroIdeal (K := K)).mono hann)
    exact hyN ((Submodule.Quotient.mk_eq_zero N).mp hq0)

private lemma eq_bot_or_eq_top_of_isCompl
    {D C : Submodule (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K))}
    (hDC : IsCompl D C) : D = ⊥ ∨ D = ⊤ := by
  by_cases hD : D = ⊤
  · exact Or.inr hD
  · refine Or.inl ?_
    have hDJ : D ≤ sqZeroIdeal (K := K) := le_sqZeroIdeal_of_ne_top hD
    obtain ⟨d, hdD, c, hcC, hdc⟩ := Submodule.mem_sup.mp
      (hDC.sup_eq_top ▸ Submodule.mem_top : (1 : TrivSqZeroExt K (K × K)) ∈ D ⊔ C)
    have hdfst : d.fst = 0 := hDJ hdD
    have hcfst : c.fst = 1 := by
      have h1 := congrArg TrivSqZeroExt.fst hdc
      simpa [hdfst] using h1
    have hC_top : C = ⊤ := eq_top_of_exists_fst_ne_zero ⟨c, hcC, hcfst ▸ one_ne_zero⟩
    rw [Submodule.eq_bot_iff]
    intro x hxD
    exact Submodule.disjoint_def.mp hDC.disjoint x hxD (hC_top ▸ Submodule.mem_top)

private lemma smul_inr_one_zero (r : TrivSqZeroExt K (K × K)) :
    r • (TrivSqZeroExt.inr ((1 : K), (0 : K)) : TrivSqZeroExt K (K × K)) =
      TrivSqZeroExt.inr (r.fst, 0) := by
  change r * TrivSqZeroExt.inr ((1 : K), (0 : K)) = _
  rw [mul_comm, inr_one_zero_mul]

private lemma smul_inr_zero_one (r : TrivSqZeroExt K (K × K)) :
    r • (TrivSqZeroExt.inr ((0 : K), (1 : K)) : TrivSqZeroExt K (K × K)) =
      TrivSqZeroExt.inr (0, r.fst) := by
  change r * TrivSqZeroExt.inr ((0 : K), (1 : K)) = _
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
  rw [add_mul, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr, add_zero]
  congr 1
  ext <;> simp

/-- For any field `K`, the left regular module of `TrivSqZeroExt K (K × K)` is a `CLS`-module. -/
theorem isCLS_trivSqZeroExt_self :
    Module.IsCLS (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K)) := by
  rw [Module.isCLS_iff]
  intro N hN
  rw [eq_top_of_isSClosed hN]
  exact ⟨⊥, isCompl_top_bot⟩

/-- For any field `K`, the left regular module of `TrivSqZeroExt K (K × K)` does not satisfy
condition `(C₁₁)` (`Papers.arxiv_1005_0132.HasC11`). -/
theorem not_hasC11_trivSqZeroExt_self :
    ¬ HasC11 (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K)) := by
  set S := TrivSqZeroExt K (K × K)
  set e₁ : S := TrivSqZeroExt.inr ((1 : K), (0 : K))
  set e₂ : S := TrivSqZeroExt.inr ((0 : K), (1 : K))
  have he₁_ne : e₁ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun z : S ↦ z.snd.1) h : (1 : K) = 0)
  have he₂_ne : e₂ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun z : S ↦ z.snd.2) h : (1 : K) = 0)
  set L₁ : Submodule S S := Submodule.span S {e₁}
  set L₂ : Submodule S S := Submodule.span S {e₂}
  have hdisj₁₂ : Disjoint L₁ L₂ := by
    refine Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hx₂
    rw [smul_inr_one_zero] at hr₂ ⊢
    rw [smul_inr_zero_one] at hr₂
    have hr₁0 : r₁.fst = 0 := (congrArg (fun z : S ↦ z.snd.1) hr₂).symm
    ext <;> simp [hr₁0]
  intro hC11
  obtain ⟨L, D, hMax, hCompl⟩ := (hasC11_iff.mp hC11) L₁
  rcases eq_bot_or_eq_top_of_isCompl hCompl with rfl | rfl
  · have hL₂_le : L₂ ≤ ⊥ := hMax.le_of_ge hdisj₁₂ bot_le
    exact he₂_ne ((Submodule.mem_bot S).mp (hL₂_le (Submodule.mem_span_singleton_self e₂)))
  · exact he₁_ne (Submodule.disjoint_def.mp hMax.prop e₁
      (Submodule.mem_span_singleton_self e₁) Submodule.mem_top)

/-- For any field `K`, the left regular module of `TrivSqZeroExt K (K × K)` is not
Goldie-extending. -/
theorem not_isGoldieExtending_trivSqZeroExt_self :
    ¬ Module.IsGoldieExtending (TrivSqZeroExt K (K × K)) (TrivSqZeroExt K (K × K)) :=
  fun _ ↦ not_hasC11_trivSqZeroExt_self (K := K) hasC11_of_isGoldieExtending

/-- For any field `K`, the right regular module of `TrivSqZeroExt K (K × K)` is a `CLS`-module. -/
theorem isCLS_trivSqZeroExt_op :
    Module.IsCLS (TrivSqZeroExt K (K × K))ᵐᵒᵖ (TrivSqZeroExt K (K × K)) :=
  isCLS_op_self_iff.mpr isCLS_trivSqZeroExt_self

/-- For any field `K`, the right regular module of `TrivSqZeroExt K (K × K)` does not satisfy
condition `(C₁₁)` (`Papers.arxiv_1005_0132.HasC11`). -/
theorem not_hasC11_trivSqZeroExt_op :
    ¬ HasC11 (TrivSqZeroExt K (K × K))ᵐᵒᵖ (TrivSqZeroExt K (K × K)) := by
  rw [hasC11_op_self_iff]
  exact not_hasC11_trivSqZeroExt_self

/-- For any field `K`, the right regular module of `TrivSqZeroExt K (K × K)` is not
Goldie-extending. -/
theorem not_isGoldieExtending_trivSqZeroExt_op :
    ¬ Module.IsGoldieExtending (TrivSqZeroExt K (K × K))ᵐᵒᵖ (TrivSqZeroExt K (K × K)) := by
  rw [isGoldieExtending_op_self_iff]
  exact not_isGoldieExtending_trivSqZeroExt_self

/-- For any field `K`, the left regular module of Tercan's `2 × 2` matrix subring
`Papers.arxiv_1005_0132.tercanMatrixSubring K` is a `CLS`-module. -/
theorem isCLS_tercanMatrixSubring_self :
    Module.IsCLS (tercanMatrixSubring K) (tercanMatrixSubring K) :=
  (isCLS_self_iff_of_ringEquiv (tercanMatrixRingEquiv K)).mpr isCLS_trivSqZeroExt_self

/-- For any field `K`, the left regular module of Tercan's `2 × 2` matrix subring
`Papers.arxiv_1005_0132.tercanMatrixSubring K` does not satisfy condition `(C₁₁)`. -/
theorem not_hasC11_tercanMatrixSubring_self :
    ¬ HasC11 (tercanMatrixSubring K) (tercanMatrixSubring K) := by
  rw [hasC11_self_iff_of_ringEquiv (tercanMatrixRingEquiv K)]
  exact not_hasC11_trivSqZeroExt_self

/-- For any field `K`, the left regular module of Tercan's `2 × 2` matrix subring
`Papers.arxiv_1005_0132.tercanMatrixSubring K` is not Goldie-extending. -/
theorem not_isGoldieExtending_tercanMatrixSubring_self :
    ¬ Module.IsGoldieExtending (tercanMatrixSubring K) (tercanMatrixSubring K) := by
  rw [isGoldieExtending_self_iff_of_ringEquiv (tercanMatrixRingEquiv K)]
  exact not_isGoldieExtending_trivSqZeroExt_self

/-- For any field `K`, the right regular module `R_R` of Tercan's `2 × 2` matrix subring
`R = Papers.arxiv_1005_0132.tercanMatrixSubring K` is a `CLS`-module. -/
theorem isCLS_tercanMatrixSubring_op :
    Module.IsCLS (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) :=
  (isCLS_op_iff_of_ringEquiv (tercanMatrixRingEquiv K)).mpr isCLS_trivSqZeroExt_op

/-- For any field `K`, the right regular module `R_R` of Tercan's `2 × 2` matrix subring
`R = Papers.arxiv_1005_0132.tercanMatrixSubring K` does not satisfy condition `(C₁₁)`. -/
theorem not_hasC11_tercanMatrixSubring_op :
    ¬ HasC11 (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) := by
  rw [hasC11_op_iff_of_ringEquiv (tercanMatrixRingEquiv K)]
  exact not_hasC11_trivSqZeroExt_op

/-- For any field `K`, the right regular module `R_R` of Tercan's `2 × 2` matrix subring
`R = Papers.arxiv_1005_0132.tercanMatrixSubring K` is not Goldie-extending. -/
theorem not_isGoldieExtending_tercanMatrixSubring_op :
    ¬ Module.IsGoldieExtending (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) :=
  fun _ ↦ not_hasC11_tercanMatrixSubring_op (K := K) hasC11_of_isGoldieExtending

/-- Combined separation theorem over any field `K`: the right regular module `R_R` of Tercan's
`2 × 2` matrix subring `R = Papers.arxiv_1005_0132.tercanMatrixSubring K` is a `CLS`-module
that neither satisfies condition `(C₁₁)` nor is Goldie-extending. -/
theorem isCLS_and_not_hasC11_and_not_isGoldieExtending_tercanMatrixSubring_op :
    Module.IsCLS (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) ∧
      ¬ HasC11 (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) ∧
      ¬ Module.IsGoldieExtending (tercanMatrixSubring K)ᵐᵒᵖ (tercanMatrixSubring K) :=
  ⟨isCLS_tercanMatrixSubring_op,
   not_hasC11_tercanMatrixSubring_op,
   not_isGoldieExtending_tercanMatrixSubring_op⟩

end Counterexample

section ConcreteRatSpecialization

/-- Concrete specialization over `ℚ`: the right regular module of `tercanMatrixSubring ℚ` is a
`CLS`-module. -/
theorem isCLS_tercanMatrixSubring_rat_op :
    Module.IsCLS (tercanMatrixSubring ℚ)ᵐᵒᵖ (tercanMatrixSubring ℚ) :=
  isCLS_tercanMatrixSubring_op

/-- Concrete specialization over `ℚ`: the right regular module of `tercanMatrixSubring ℚ` does not
satisfy condition `(C₁₁)`. -/
theorem not_hasC11_tercanMatrixSubring_rat_op :
    ¬ HasC11 (tercanMatrixSubring ℚ)ᵐᵒᵖ (tercanMatrixSubring ℚ) :=
  not_hasC11_tercanMatrixSubring_op

/-- Concrete specialization over `ℚ`: the right regular module of `tercanMatrixSubring ℚ` is not
Goldie-extending. -/
theorem not_isGoldieExtending_tercanMatrixSubring_rat_op :
    ¬ Module.IsGoldieExtending (tercanMatrixSubring ℚ)ᵐᵒᵖ (tercanMatrixSubring ℚ) :=
  not_isGoldieExtending_tercanMatrixSubring_op

end ConcreteRatSpecialization

end Papers.arxiv_1005_0132
