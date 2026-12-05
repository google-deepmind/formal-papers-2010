module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.QuasiIsometryGroup
public import Papers.arxiv_1005_5569.SharedDefs

/-!
# Uniform Quasi-Isometry Quotient Groups, Optimality, and Semi-Shared Quasi-Isometries

This module formalizes the quotient monoids (and quotient groups when `𝔖` is finite)
`UQIsom_𝔖(G) / Iden_𝔖(G)` and `URIsom_𝔖(G) / Iden_𝔖(G)`, finite-family invariance of
`UQIsom / Iden` and isomorphism with `Metric.QuasiIsometryGroup` (Section 4), optimal and
quasi-optimal generating families, optimal generator separation, and semi-shared quasi-isometries
(Section 5) of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of Groups"*
(`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1005.5569».UQIsomQuotient`, `Papers.«arxiv-1005.5569».URIsomQuotient`,
  `Papers.«arxiv-1005.5569».exists_isUniformQuasiIsomPair_of_finite`,
  `Papers.«arxiv-1005.5569».exists_isUniformRoughIsomPair_of_finite`,
  `Papers.«arxiv-1005.5569».uQIsomQuotientGroupOfFinite`,
  `Papers.«arxiv-1005.5569».uRIsomQuotientGroupOfFinite`,
  `Papers.«arxiv-1005.5569».uQIsom_eq_of_finite`,
  `Papers.«arxiv-1005.5569».uQIsomQuotientMulEquivOfFinite`,
  `Papers.«arxiv-1005.5569».uQIsomQuotientMulEquivQuasiIsometryGroup`.
- `Papers.«arxiv-1005.5569».IsOptimal`, `Papers.«arxiv-1005.5569».IsQuasiOptimal`,
  `Papers.«arxiv-1005.5569».IsQuasiOptimal.isOptimal`,
  `Papers.«arxiv-1005.5569».IsOptimal.iden_eq_singleton`,
  `Papers.«arxiv-1005.5569».HasOptimalSeparation`.
- `Papers.«arxiv-1005.5569».IsSemiSharedQuasiIsometryPair`,
  `Papers.«arxiv-1005.5569».IsSemiSharedQuasiIsometry`.

## Source correspondence

- Section 4 quotient-group remarks (`main.tex`, lines 625–646):
  `UQIsomQuotient`, `URIsomQuotient`, `exists_isUniformQuasiIsomPair_of_finite`,
  `exists_isUniformRoughIsomPair_of_finite`, `uQIsomQuotientGroupOfFinite`,
  `uRIsomQuotientGroupOfFinite`, `uQIsom_eq_of_finite`, `uQIsomQuotientMulEquivOfFinite`,
  `uQIsomQuotientMulEquivQuasiIsometryGroup`.
- Definition 21 & Lemma 22 (Property 22) (`main.tex`, lines 930–958):
  `uRIsomMulLeftHom`, `uQIsomMulLeftHom`, `IsOptimal`, `IsQuasiOptimal`,
  `IsQuasiOptimal.isOptimal`, `IsOptimal.mulEquiv`, `IsQuasiOptimal.mulEquiv`,
  `IsOptimal.iden_eq_singleton`, `IsQuasiOptimal.iden_eq_singleton`, `HasOptimalSeparation`.
- Definition 26 (`main.tex`, lines 1076–1088, 1180–1183):
  `IsSemiSharedQuasiIsometryPair`, `IsSemiSharedQuasiIsometry`,
  `IsSemiSharedQuasiIsometryPair.comp_mem_nearIdenSet`,
  `IsSemiSharedQuasiIsometryPair.mul_left`, `IsSemiSharedQuasiIsometry.mul_left`.

## Formalization notes

In `main.tex`, lines 639–640, composition induces a monoid structure on
`UQIsom_𝔖(G) / Iden_𝔖(G)` and `URIsom_𝔖(G) / Iden_𝔖(G)` in general, and a group structure when
`𝔖` is finite (`uQIsomQuotientGroupOfFinite`, `uRIsomQuotientGroupOfFinite`). For general infinite
`𝔖`, `UQIsom_𝔖(G) / Iden_𝔖(G)` can fail to have uniform inverses (formalized in
`ErrataWitnesses.lean`).
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Quotient Groups modulo `Iden` -/

section QuotientGroups

/-- Uniform nearness setoid on `UQIsomSubmonoid G 𝔖 hgen`. -/
instance instSetoidUQIsomSubmonoid (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Setoid (UQIsomSubmonoid G 𝔖 hgen) where
  r φ ψ := AreUniformlyNear 𝔖 φ.1 ψ.1
  iseqv := ⟨fun φ ↦ AreUniformlyNear.refl 𝔖 φ.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans hgen h₂⟩

@[simp, grind =] lemma uQIsomSubmonoid_equiv_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} {φ ψ : UQIsomSubmonoid G 𝔖 hgen} :
    φ ≈ ψ ↔ ∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (φ.1 x) (ψ.1 x) ≤ ε :=
  areUniformlyNear_iff

/-- `φ ≈ 1` in `UQIsomSubmonoid G 𝔖 hgen` if and only if `(φ.1 : G → G) ∈ Iden G 𝔖`. -/
theorem uQIsomSubmonoid_equiv_one_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ : UQIsomSubmonoid G 𝔖 hgen) :
    φ ≈ 1 ↔ (φ.1 : G → G) ∈ Iden G 𝔖 := by
  refine ⟨fun h ↦ mem_iden_iff.mpr ?_, fun h ↦ uQIsomSubmonoid_equiv_iff.mpr ?_⟩
  · obtain ⟨ε, hε, hd⟩ := uQIsomSubmonoid_equiv_iff.mp h
    exact ⟨ε, hε, fun S hS x ↦ by simpa [congrFun coe_one_uQIsomSubmonoid x] using hd S hS x⟩
  · obtain ⟨ε, hε, hd⟩ := mem_iden_iff.mp h
    exact ⟨ε, hε, fun S hS x ↦ by simpa [congrFun coe_one_uQIsomSubmonoid x] using hd S hS x⟩

/-- Uniform nearness setoid on `URIsomSubmonoid G 𝔖 hgen`. -/
instance instSetoidURIsomSubmonoid (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Setoid (URIsomSubmonoid G 𝔖 hgen) where
  r φ ψ := AreUniformlyNear 𝔖 φ.1 ψ.1
  iseqv := ⟨fun φ ↦ AreUniformlyNear.refl 𝔖 φ.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans hgen h₂⟩

@[simp, grind =] lemma uRIsomSubmonoid_equiv_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} {φ ψ : URIsomSubmonoid G 𝔖 hgen} :
    φ ≈ ψ ↔ ∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (φ.1 x) (ψ.1 x) ≤ ε :=
  areUniformlyNear_iff

/-- `φ ≈ 1` in `URIsomSubmonoid G 𝔖 hgen` if and only if `(φ.1 : G → G) ∈ Iden G 𝔖`. -/
theorem uRIsomSubmonoid_equiv_one_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ : URIsomSubmonoid G 𝔖 hgen) :
    φ ≈ 1 ↔ (φ.1 : G → G) ∈ Iden G 𝔖 := by
  refine ⟨fun h ↦ mem_iden_iff.mpr ?_, fun h ↦ uRIsomSubmonoid_equiv_iff.mpr ?_⟩
  · obtain ⟨ε, hε, hd⟩ := uRIsomSubmonoid_equiv_iff.mp h
    exact ⟨ε, hε, fun S hS x ↦ by simpa [congrFun coe_one_uRIsomSubmonoid x] using hd S hS x⟩
  · obtain ⟨ε, hε, hd⟩ := mem_iden_iff.mp h
    exact ⟨ε, hε, fun S hS x ↦ by simpa [congrFun coe_one_uRIsomSubmonoid x] using hd S hS x⟩

/-- Quotient `UQIsom_𝔖(G) / Iden_𝔖(G)` of `𝔖`-uniform quasi-isometries modulo uniform nearness. -/
abbrev UQIsomQuotient (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Type _ :=
  Quotient (instSetoidUQIsomSubmonoid G 𝔖 hgen)

/-- Composition induces a monoid structure on `UQIsomQuotient G 𝔖 hgen` for arbitrary `𝔖`
(for infinite `𝔖`, inverses need not exist uniformly; see `ErrataWitnesses.lean`). -/
noncomputable instance instMonoidUQIsomQuotient (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Monoid (UQIsomQuotient G 𝔖 hgen) where
  one := ⟦1⟧
  mul := Quotient.map₂ (· * ·) (fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ by
    change AreUniformlyNear 𝔖 (φ₁ * ψ₁).1 (φ₂ * ψ₂).1
    rw [coe_mul_uQIsomSubmonoid, coe_mul_uQIsomSubmonoid]
    exact AreUniformlyNear.comp hgen hφ hψ (mem_uQIsomSubmonoid_iff.mp φ₁.2))
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quotient.mk _) (mul_assoc a b c)
  one_mul := by rintro ⟨a⟩; exact congrArg (Quotient.mk _) (one_mul a)
  mul_one := by rintro ⟨a⟩; exact congrArg (Quotient.mk _) (mul_one a)

@[simp] lemma uQIsomQuotient_one_def {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} :
    (1 : UQIsomQuotient G 𝔖 hgen) = ⟦1⟧ := rfl

@[simp] lemma uQIsomQuotient_mul_mk {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ ψ : UQIsomSubmonoid G 𝔖 hgen) :
    (⟦φ⟧ : UQIsomQuotient G 𝔖 hgen) * ⟦ψ⟧ = ⟦φ * ψ⟧ := rfl

/-- Canonical quotient homomorphism `UQIsomSubmonoid G 𝔖 hgen →* UQIsomQuotient G 𝔖 hgen`. -/
def uQIsomQuotientMk (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    UQIsomSubmonoid G 𝔖 hgen →* UQIsomQuotient G 𝔖 hgen where
  toFun := Quotient.mk (instSetoidUQIsomSubmonoid G 𝔖 hgen)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `uQIsomQuotientMk G 𝔖 hgen φ = 1` if and only if `(φ.1 : G → G) ∈ Iden G 𝔖`. -/
theorem uQIsomQuotientMk_eq_one_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ : UQIsomSubmonoid G 𝔖 hgen) :
    uQIsomQuotientMk G 𝔖 hgen φ = 1 ↔ (φ.1 : G → G) ∈ Iden G 𝔖 := by
  change Quotient.mk (instSetoidUQIsomSubmonoid G 𝔖 hgen) φ = ⟦1⟧ ↔ _
  exact Quotient.eq.trans (uQIsomSubmonoid_equiv_one_iff φ)

/-- Quotient `URIsom_𝔖(G) / Iden_𝔖(G)` of `𝔖`-uniform rough isometries modulo uniform nearness. -/
abbrev URIsomQuotient (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Type _ :=
  Quotient (instSetoidURIsomSubmonoid G 𝔖 hgen)

/-- Composition induces a monoid structure on `URIsomQuotient G 𝔖 hgen` for arbitrary `𝔖`. -/
noncomputable instance instMonoidURIsomQuotient (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Monoid (URIsomQuotient G 𝔖 hgen) where
  one := ⟦1⟧
  mul := Quotient.map₂ (· * ·) (fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ by
    change AreUniformlyNear 𝔖 (φ₁ * ψ₁).1 (φ₂ * ψ₂).1
    rw [coe_mul_uRIsomSubmonoid, coe_mul_uRIsomSubmonoid]
    exact AreUniformlyNear.comp hgen hφ hψ
      (uRIsom_subset_uQIsom G 𝔖 (mem_uRIsomSubmonoid_iff.mp φ₁.2)))
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quotient.mk _) (mul_assoc a b c)
  one_mul := by rintro ⟨a⟩; exact congrArg (Quotient.mk _) (one_mul a)
  mul_one := by rintro ⟨a⟩; exact congrArg (Quotient.mk _) (mul_one a)

@[simp] lemma uRIsomQuotient_one_def {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} :
    (1 : URIsomQuotient G 𝔖 hgen) = ⟦1⟧ := rfl

@[simp] lemma uRIsomQuotient_mul_mk {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ ψ : URIsomSubmonoid G 𝔖 hgen) :
    (⟦φ⟧ : URIsomQuotient G 𝔖 hgen) * ⟦ψ⟧ = ⟦φ * ψ⟧ := rfl

/-- Canonical quotient homomorphism `URIsomSubmonoid G 𝔖 hgen →* URIsomQuotient G 𝔖 hgen`. -/
def uRIsomQuotientMk (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    URIsomSubmonoid G 𝔖 hgen →* URIsomQuotient G 𝔖 hgen where
  toFun := Quotient.mk (instSetoidURIsomSubmonoid G 𝔖 hgen)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `uRIsomQuotientMk G 𝔖 hgen φ = 1` if and only if `(φ.1 : G → G) ∈ Iden G 𝔖`. -/
theorem uRIsomQuotientMk_eq_one_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ : URIsomSubmonoid G 𝔖 hgen) :
    uRIsomQuotientMk G 𝔖 hgen φ = 1 ↔ (φ.1 : G → G) ∈ Iden G 𝔖 := by
  change Quotient.mk (instSetoidURIsomSubmonoid G 𝔖 hgen) φ = ⟦1⟧ ↔ _
  exact Quotient.eq.trans (uRIsomSubmonoid_equiv_one_iff φ)

private lemma isQuasiIsometricEmbedding_change_wordDist {G : Type*} [Group G]
    {A B : Set G} (hA : Subgroup.closure A = ⊤) (hB : Subgroup.closure B = ⊤)
    {K L C : ℝ} (hK : 1 ≤ K)
    (hAB : ∀ x y : G, wordDist B x y ≤ K * wordDist A x y)
    (hBA : ∀ x y : G, wordDist A x y ≤ K * wordDist B x y)
    {f : G → G}
    (hf : @IsQuasiIsometricEmbedding (WithWordDist A) (WithWordDist A)
      (metricSpaceWithWordDist hA).toPseudoMetricSpace
      (metricSpaceWithWordDist hA).toPseudoMetricSpace L C
      (fun x ↦ .ofGroup (f x.toGroup))) :
    @IsQuasiIsometricEmbedding (WithWordDist B) (WithWordDist B)
      (metricSpaceWithWordDist hB).toPseudoMetricSpace
      (metricSpaceWithWordDist hB).toPseudoMetricSpace (K * L * K) (K * C)
      (fun x ↦ .ofGroup (f x.toGroup)) := by
  have : Fact (Subgroup.closure A = ⊤) := ⟨hA⟩; have : Fact (Subgroup.closure B = ⊤) := ⟨hB⟩
  have hL : 1 ≤ L := hf.one_le; have hC : 0 ≤ C := hf.nonneg
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hL' : 1 ≤ K * L * K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hL) hK
  have hL'_pos : 0 < K * L * K := zero_lt_one.trans_le hL'
  refine isQuasiIsometricEmbedding_iff.mpr ⟨hL', by positivity, fun x x' ↦ ?_⟩
  simp only [dist_withWordDist]
  have hlo := hf.le_dist (.ofGroup x.toGroup) (.ofGroup x'.toGroup)
  have hhi := hf.dist_le (.ofGroup x.toGroup) (.ofGroup x'.toGroup)
  simp only [dist_withWordDist] at hlo hhi
  refine ⟨?_, ?_⟩
  · have hm1 : wordDist A x.toGroup x'.toGroup ≤
        L * (wordDist A (f x.toGroup) (f x'.toGroup) + C) := by
      have := mul_le_mul_of_nonneg_left
        (by linarith : L⁻¹ * wordDist A x.toGroup x'.toGroup ≤
          wordDist A (f x.toGroup) (f x'.toGroup) + C) hL_pos.le
      rwa [mul_inv_cancel_left₀ hL_pos.ne'] at this
    have hm2 : wordDist A x.toGroup x'.toGroup ≤
        L * (K * wordDist B (f x.toGroup) (f x'.toGroup) + C) :=
      hm1.trans (mul_le_mul_of_nonneg_left (by linarith [hBA (f x.toGroup) (f x'.toGroup)])
        hL_pos.le)
    have hstep : wordDist B x.toGroup x'.toGroup ≤
        K * L * (K * wordDist B (f x.toGroup) (f x'.toGroup) + C) :=
      (hAB _ _).trans ((mul_le_mul_of_nonneg_left hm2 hK_pos.le).trans_eq (by ring))
    have hm := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hL'_pos.le)
    have heq : (K * L * K)⁻¹ * (K * L * (K * wordDist B (f x.toGroup) (f x'.toGroup) + C)) =
        wordDist B (f x.toGroup) (f x'.toGroup) + K⁻¹ * C := by
      field_simp [hK_pos.ne', hL_pos.ne']
    rw [heq] at hm
    have hinv_le : K⁻¹ * C ≤ K * C :=
      mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hK).trans hK) hC
    linarith
  · calc wordDist B (f x.toGroup) (f x'.toGroup)
        ≤ K * wordDist A (f x.toGroup) (f x'.toGroup) := hAB _ _
      _ ≤ K * (L * wordDist A x.toGroup x'.toGroup + C) := by gcongr
      _ ≤ K * (L * (K * wordDist B x.toGroup x'.toGroup) + C) := by gcongr; exact hBA _ _
      _ = (K * L * K) * wordDist B x.toGroup x'.toGroup + K * C := by ring

private lemma exists_wordDist_le_mul_of_finite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {S₀ : Set G} (hS₀ : Subgroup.closure S₀ = ⊤) (hS₀_fin : S₀.Finite) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ S ∈ 𝔖,
      (∀ x y : G, wordDist S x y ≤ (K : ℝ) * wordDist S₀ x y) ∧
      (∀ x y : G, wordDist S₀ x y ≤ (K : ℝ) * wordDist S x y) := by
  classical
  have hbilip : ∀ A B : Set G, Subgroup.closure A = ⊤ → A.Finite → Subgroup.closure B = ⊤ →
      ∃ K : ℕ, 1 ≤ K ∧ ∀ x y : G, wordDist B x y ≤ (K : ℝ) * wordDist A x y :=
    fun A B hA hAf hB ↦ by
    obtain ⟨K, hK, hlen⟩ := Group.exists_wordLength_le_mul_wordLength hA hAf hB
    refine ⟨K, hK, fun x y ↦ ?_⟩
    rw [wordDist_def, wordDist_def, ← Nat.cast_mul]; exact Nat.cast_le.mpr (hlen (x⁻¹ * y))
  have hex_K : ∀ S : h𝔖_fin.toFinset,
      ∃ K : ℕ, 1 ≤ K ∧ (∀ x y : G, wordDist S.1 x y ≤ (K : ℝ) * wordDist S₀ x y) ∧
        (∀ x y : G, wordDist S₀ x y ≤ (K : ℝ) * wordDist S.1 x y) := fun S ↦ by
    obtain ⟨hSc, hSf⟩ := h𝔖 S.1 (h𝔖_fin.mem_toFinset.mp S.2)
    obtain ⟨Ka, hKa, ha⟩ := hbilip S₀ S.1 hS₀ hS₀_fin hSc
    obtain ⟨Kb, _, hb⟩ := hbilip S.1 S₀ hSc hSf hS₀
    refine ⟨max Ka Kb, hKa.trans (le_max_left _ _), fun x y ↦ ?_, fun x y ↦ ?_⟩
    · exact (ha x y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _))
        (wordDist_nonneg S₀ x y))
    · exact (hb x y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _))
        (wordDist_nonneg S.1 x y))
  choose K_of hK_of using hex_K
  let Kmax : ℕ := max (h𝔖_fin.toFinset.attach.sup K_of) 1
  refine ⟨Kmax, le_max_right _ _, fun S hSm ↦ ?_⟩
  let p : h𝔖_fin.toFinset := ⟨S, h𝔖_fin.mem_toFinset.mpr hSm⟩
  have hle : (K_of p : ℝ) ≤ (Kmax : ℝ) := Nat.cast_le.mpr
    ((Finset.le_sup (f := K_of) (Finset.mem_attach _ p)).trans (le_max_left _ _))
  exact ⟨fun x y ↦ ((hK_of p).2.1 x y).trans
      (mul_le_mul_of_nonneg_right hle (wordDist_nonneg S₀ x y)),
    fun x y ↦ ((hK_of p).2.2 x y).trans
      (mul_le_mul_of_nonneg_right hle (wordDist_nonneg S x y))⟩

/-- When `𝔖` is a finite nonempty family of finite generating sets of `G`, every element of
`UQIsom G 𝔖` admits a single uniform quasi-inverse `η'` across `𝔖`. -/
theorem exists_isUniformQuasiIsomPair_of_finite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {η : G → G} (hη : η ∈ UQIsom G 𝔖) :
    ∃ L ≥ 0, ∃ C ≥ 0, ∃ η' : G → G, IsUniformQuasiIsomPair G 𝔖 L C η η' := by
  obtain ⟨S₀, hS₀_mem⟩ := h𝔖_ne
  obtain ⟨hS₀, hS₀_fin⟩ := h𝔖 S₀ hS₀_mem
  obtain ⟨Kmax, hKmax_one, hbound⟩ :=
    exists_wordDist_le_mul_of_finite h𝔖_fin h𝔖 hS₀ hS₀_fin
  have hKmax_ge : 1 ≤ (Kmax : ℝ) := Nat.one_le_cast.mpr hKmax_one
  have hKmax_pos : 0 < (Kmax : ℝ) := zero_lt_one.trans_le hKmax_ge
  obtain ⟨L, _, C, _, hmem⟩ := mem_uQIsom_iff.mp hη
  obtain ⟨_, η', hp₀⟩ := (mem_uniformQuasiIsomSet_iff.mp hmem) S₀ hS₀_mem
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
  obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hp₀
  have hL₀ : 1 ≤ L := he₁.one_le; have hC₀ : 0 ≤ C := he₁.nonneg
  refine ⟨(Kmax : ℝ) * L * (Kmax : ℝ), by positivity, (Kmax : ℝ) * C, by positivity, η',
    isUniformQuasiIsomPair_iff.mpr fun S hSm ↦ ?_⟩
  have hSc : Subgroup.closure S = ⊤ := (h𝔖 S hSm).1
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  have hbS := hbound S hSm
  refine ⟨hSc, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_change_wordDist hS₀ hSc hKmax_ge hbS.1 hbS.2 he₁,
     isQuasiIsometricEmbedding_change_wordDist hS₀ hSc hKmax_ge hbS.1 hbS.2 he₂,
     areNear_iff.mpr ⟨by positivity, fun y ↦ (hbS.1 _ _).trans (mul_le_mul_of_nonneg_left
       (by simpa [dist_withWordDist] using (areNear_iff.mp hn₁).2 (.ofGroup y.toGroup))
       hKmax_pos.le)⟩,
     areNear_iff.mpr ⟨by positivity, fun x ↦ (hbS.1 _ _).trans (mul_le_mul_of_nonneg_left
       (by simpa [dist_withWordDist] using (areNear_iff.mp hn₂).2 (.ofGroup x.toGroup))
       hKmax_pos.le)⟩⟩⟩

/-- When `𝔖` is a finite nonempty family of finite generating sets of `G`, every element of
`URIsom G 𝔖` admits a single uniform `ε`-rough inverse `η'` across `𝔖`. -/
theorem exists_isUniformRoughIsomPair_of_finite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {η : G → G} (hη : η ∈ URIsom G 𝔖) :
    ∃ ε ≥ 0, ∃ η' : G → G, IsUniformQuasiIsomPair G 𝔖 1 ε η η' := by
  obtain ⟨S₀, hS₀_mem⟩ := h𝔖_ne
  obtain ⟨hS₀, hS₀_fin⟩ := h𝔖 S₀ hS₀_mem
  obtain ⟨ε₀, hε₀, hmem⟩ := mem_uRIsom_iff.mp hη
  obtain ⟨_, η', hp₀⟩ := (mem_uniformQuasiIsomSet_iff.mp (mem_uniformRoughIsomSet_iff.mp hmem))
    S₀ hS₀_mem
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
  obtain ⟨_, _, hn₁₀, hn₂₀⟩ := isQuasiIsometricPair_iff.mp hp₀
  obtain ⟨Kmax, hKmax_one, hbound⟩ :=
    exists_wordDist_le_mul_of_finite h𝔖_fin h𝔖 hS₀ hS₀_fin
  have hKmax_pos : 0 ≤ (Kmax : ℝ) := by positivity
  have hnearS : ∀ S ∈ 𝔖, ∀ y : G, wordDist S (η (η' y)) y ≤ (Kmax : ℝ) * ε₀ := fun S hSm y ↦ by
    have hy₀ : wordDist S₀ (η (η' y)) y ≤ ε₀ := by
      simpa [dist_withWordDist] using (areNear_iff.mp hn₁₀).2 (.ofGroup y)
    exact ((hbound S hSm).1 _ _).trans (mul_le_mul_of_nonneg_left hy₀ hKmax_pos)
  refine ⟨2 * ((Kmax : ℝ) * ε₀) + 5 * ε₀, by positivity, η',
    isUniformQuasiIsomPair_iff.mpr fun S hSm ↦ ?_⟩
  obtain ⟨hSc, η'S, hpS⟩ := (mem_uniformQuasiIsomSet_iff.mp (mem_uniformRoughIsomSet_iff.mp hmem))
    S hSm
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hpS
  have hC : 0 ≤ 2 * ((Kmax : ℝ) * ε₀) + 5 * ε₀ := by positivity
  have hε₀_le : ε₀ ≤ 2 * ((Kmax : ℝ) * ε₀) + 5 * ε₀ := by
    have : 0 ≤ (Kmax : ℝ) * ε₀ := mul_nonneg hKmax_pos hε₀
    linarith
  have h_inv_near : ∀ y : G, wordDist S (η' y) (η'S y) ≤ (Kmax : ℝ) * ε₀ + 2 * ε₀ := fun y ↦ by
    have h1 := he₁.le_dist (.ofGroup (η' y)) (.ofGroup (η'S y))
    simp only [dist_withWordDist, inv_one, one_mul] at h1
    have h2 : wordDist S (η (η' y)) (η (η'S y)) ≤ (Kmax : ℝ) * ε₀ + ε₀ :=
      (wordDist_triangle hSc _ y _).trans
        (add_le_add (hnearS S hSm y) (by
          rw [wordDist_comm]
          simpa [dist_withWordDist] using (areNear_iff.mp hn₁).2 (.ofGroup y)))
    linarith
  refine ⟨hSc, isQuasiIsometricPair_iff.mpr ⟨he₁.mono le_rfl hε₀_le,
    isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, hC, fun y₁ y₂ ↦ ?_⟩,
    areNear_iff.mpr ⟨hC, fun y ↦ (hnearS S hSm y.toGroup).trans (by
      have : 0 ≤ (Kmax : ℝ) * ε₀ := mul_nonneg hKmax_pos hε₀
      linarith)⟩,
    areNear_iff.mpr ⟨hC, fun x ↦ ?_⟩⟩⟩
  · have h2 := he₂.dist_le (.ofGroup y₁.toGroup) (.ofGroup y₂.toGroup)
    have h2l := he₂.le_dist (.ofGroup y₁.toGroup) (.ofGroup y₂.toGroup)
    simp only [dist_withWordDist, inv_one, one_mul] at h2 h2l ⊢
    have d1 := wordDist_triangle hSc (η' y₁.toGroup) (η'S y₁.toGroup) (η' y₂.toGroup)
    have d2 := wordDist_triangle hSc (η'S y₁.toGroup) (η'S y₂.toGroup) (η' y₂.toGroup)
    have d3 := wordDist_triangle hSc (η'S y₁.toGroup) (η' y₁.toGroup) (η'S y₂.toGroup)
    have d4 := wordDist_triangle hSc (η' y₁.toGroup) (η' y₂.toGroup) (η'S y₂.toGroup)
    rw [wordDist_comm S (η'S y₂.toGroup) (η' y₂.toGroup)] at d2
    rw [wordDist_comm S (η'S y₁.toGroup) (η' y₁.toGroup)] at d3
    have e1 := h_inv_near y₁.toGroup
    have e2 := h_inv_near y₂.toGroup
    exact ⟨by linarith, by linarith⟩
  · have hgf : wordDist S (η'S (η x.toGroup)) x.toGroup ≤ ε₀ := by
      simpa [dist_withWordDist] using (areNear_iff.mp hn₂).2 x
    have htri := wordDist_triangle hSc (η' (η x.toGroup)) (η'S (η x.toGroup)) x.toGroup
    have h1 := h_inv_near (η x.toGroup)
    have : 0 ≤ (Kmax : ℝ) * ε₀ := mul_nonneg hKmax_pos hε₀
    simpa [dist_withWordDist] using htri.trans ((add_le_add h1 hgf).trans (by linarith))

/-- When `𝔖` is a finite nonempty family of finite generating sets of `G`, composition induces a
group structure on `UQIsomQuotient G 𝔖 hgen` extending `instMonoidUQIsomQuotient`. -/
@[instance_reducible]
noncomputable def uQIsomQuotientGroupOfFinite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) :
    Group (UQIsomQuotient G 𝔖 (fun S hS ↦ (h𝔖 S hS).1)) :=
  let hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ := fun S hS ↦ (h𝔖 S hS).1
  let quasiInv : UQIsomSubmonoid G 𝔖 hgen → UQIsomSubmonoid G 𝔖 hgen := fun φ ↦
    let hex := exists_isUniformQuasiIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
      (mem_uQIsomSubmonoid_iff.mp φ.2)
    ⟨hex.choose_spec.2.choose_spec.2.choose, mem_uQIsomSubmonoid_iff.mpr (mem_uQIsom_iff.mpr
      ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1,
        mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ by
          obtain ⟨hSc, hpS⟩ :=
            (isUniformQuasiIsomPair_iff.mp hex.choose_spec.2.choose_spec.2.choose_spec) S hS
          have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩; exact ⟨hSc, φ.1, hpS.symm⟩⟩)⟩
  { __ := instMonoidUQIsomQuotient G 𝔖 hgen
    inv := Quotient.map quasiInv (fun φ₁ φ₂ hnear ↦ by
      let hex₁ := exists_isUniformQuasiIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uQIsomSubmonoid_iff.mp φ₁.2)
      let hex₂ := exists_isUniformQuasiIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uQIsomSubmonoid_iff.mp φ₂.2)
      exact AreUniformlyNear.quasiInv hgen hex₁.choose_spec.1 hex₁.choose_spec.2.choose_spec.1
        hex₂.choose_spec.2.choose_spec.1 hex₁.choose_spec.2.choose_spec.2.choose_spec
        hex₂.choose_spec.2.choose_spec.2.choose_spec hnear)
    inv_mul_cancel := by
      rintro ⟨φ⟩
      refine Quotient.sound (uQIsomSubmonoid_equiv_iff.mpr ?_)
      let hex := exists_isUniformQuasiIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uQIsomSubmonoid_iff.mp φ.2)
      refine ⟨hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1, fun S hS x ↦ ?_⟩
      obtain ⟨hSc, hpS⟩ :=
        (isUniformQuasiIsomPair_iff.mp hex.choose_spec.2.choose_spec.2.choose_spec) S hS
      have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
      change wordDist S ((quasiInv φ * φ).1 x) ((1 : UQIsomSubmonoid G 𝔖 hgen).1 x) ≤
        hex.choose_spec.2.choose
      rw [coe_mul_uQIsomSubmonoid, coe_one_uQIsomSubmonoid]
      have hnear := (areNear_iff.mp (isQuasiIsometricPair_iff.mp hpS).2.2.2).2 (.ofGroup x)
      simp only [Function.comp_apply, id_eq, dist_withWordDist] at hnear
      change wordDist S (hex.choose_spec.2.choose_spec.2.choose (φ.1 x)) x ≤
        hex.choose_spec.2.choose
      exact hnear }

/-- When `𝔖` is a finite nonempty family of finite generating sets of `G`, composition induces a
group structure on `URIsomQuotient G 𝔖 hgen` extending `instMonoidURIsomQuotient`. -/
@[instance_reducible]
noncomputable def uRIsomQuotientGroupOfFinite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) :
    Group (URIsomQuotient G 𝔖 (fun S hS ↦ (h𝔖 S hS).1)) :=
  let hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ := fun S hS ↦ (h𝔖 S hS).1
  let quasiInv : URIsomSubmonoid G 𝔖 hgen → URIsomSubmonoid G 𝔖 hgen := fun φ ↦
    let hex := exists_isUniformRoughIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
      (mem_uRIsomSubmonoid_iff.mp φ.2)
    ⟨hex.choose_spec.2.choose, mem_uRIsomSubmonoid_iff.mpr (mem_uRIsom_iff.mpr
      ⟨hex.choose, hex.choose_spec.1, mem_uniformRoughIsomSet_iff.mpr
        (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ by
          obtain ⟨hSc, hpS⟩ := (isUniformQuasiIsomPair_iff.mp hex.choose_spec.2.choose_spec) S hS
          have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩; exact ⟨hSc, φ.1, hpS.symm⟩)⟩)⟩
  { __ := instMonoidURIsomQuotient G 𝔖 hgen
    inv := Quotient.map quasiInv (fun φ₁ φ₂ hnear ↦ by
      let hex₁ := exists_isUniformRoughIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uRIsomSubmonoid_iff.mp φ₁.2)
      let hex₂ := exists_isUniformRoughIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uRIsomSubmonoid_iff.mp φ₂.2)
      exact AreUniformlyNear.quasiInv hgen zero_le_one hex₁.choose_spec.1 hex₂.choose_spec.1
        hex₁.choose_spec.2.choose_spec hex₂.choose_spec.2.choose_spec hnear)
    inv_mul_cancel := by
      rintro ⟨φ⟩
      refine Quotient.sound (uRIsomSubmonoid_equiv_iff.mpr ?_)
      let hex := exists_isUniformRoughIsomPair_of_finite h𝔖_ne h𝔖_fin h𝔖
        (mem_uRIsomSubmonoid_iff.mp φ.2)
      refine ⟨hex.choose, hex.choose_spec.1, fun S hS x ↦ ?_⟩
      obtain ⟨hSc, hpS⟩ := (isUniformQuasiIsomPair_iff.mp hex.choose_spec.2.choose_spec) S hS
      have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
      change wordDist S ((quasiInv φ * φ).1 x) ((1 : URIsomSubmonoid G 𝔖 hgen).1 x) ≤ hex.choose
      rw [coe_mul_uRIsomSubmonoid, coe_one_uRIsomSubmonoid]
      have hnear := (areNear_iff.mp (isQuasiIsometricPair_iff.mp hpS).2.2.2).2 (.ofGroup x)
      simp only [Function.comp_apply, id_eq, dist_withWordDist] at hnear
      change wordDist S (hex.choose_spec.2.choose (φ.1 x)) x ≤ hex.choose
      exact hnear }

/-- For any finite nonempty family `𝔖` of finite generating sets of `G`, `UQIsom G 𝔖`, `Iden G 𝔖`,
and `AreUniformlyNear 𝔖` agree with those of `{S₀}` for any finite generating set `S₀` of `G`. -/
theorem uQIsom_eq_of_finite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {S₀ : Set G} (hS₀ : Subgroup.closure S₀ = ⊤) (hS₀_fin : S₀.Finite) :
    UQIsom G 𝔖 = UQIsom G {S₀} ∧ Iden G 𝔖 = Iden G {S₀} ∧
      (∀ φ ψ : G → G, AreUniformlyNear 𝔖 φ ψ ↔ AreUniformlyNear {S₀} φ ψ) := by
  obtain ⟨S₁, hS₁_mem⟩ := h𝔖_ne
  obtain ⟨hS₁, _⟩ := h𝔖 S₁ hS₁_mem
  obtain ⟨Kmax, hKmax_one, hbound⟩ :=
    exists_wordDist_le_mul_of_finite h𝔖_fin h𝔖 hS₀ hS₀_fin
  have hKmax_ge : 1 ≤ (Kmax : ℝ) := Nat.one_le_cast.mpr hKmax_one
  have hKmax_pos : 0 < (Kmax : ℝ) := zero_lt_one.trans_le hKmax_ge
  have hnear_iff : ∀ φ ψ : G → G, AreUniformlyNear 𝔖 φ ψ ↔ AreUniformlyNear {S₀} φ ψ :=
    fun φ ψ ↦ ⟨fun h ↦ let ⟨ε, hε, hd⟩ := areUniformlyNear_iff.mp h
      areUniformlyNear_iff.mpr ⟨(Kmax : ℝ) * ε, by positivity, fun S hSm x ↦ by
        rw [Set.mem_singleton_iff] at hSm; subst hSm
        exact ((hbound S₁ hS₁_mem).2 _ _).trans
          (mul_le_mul_of_nonneg_left (hd S₁ hS₁_mem x) hKmax_pos.le)⟩,
      fun h ↦ let ⟨ε, hε, hd⟩ := areUniformlyNear_iff.mp h
      areUniformlyNear_iff.mpr ⟨(Kmax : ℝ) * ε, by positivity, fun S hSm x ↦
        ((hbound S hSm).1 _ _).trans (mul_le_mul_of_nonneg_left (hd S₀ rfl x) hKmax_pos.le)⟩⟩
  refine ⟨Set.Subset.antisymm (fun η hη ↦ ?_) (fun η hη ↦ ?_), ?_, hnear_iff⟩
  · obtain ⟨L, _, C, _, hmem⟩ := mem_uQIsom_iff.mp hη
    obtain ⟨_, η', hp₁⟩ := (mem_uniformQuasiIsomSet_iff.mp hmem) S₁ hS₁_mem
    have : Fact (Subgroup.closure S₁ = ⊤) := ⟨hS₁⟩; have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
    obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hp₁
    have hL₁ : 1 ≤ L := he₁.one_le; have hC₁ : 0 ≤ C := he₁.nonneg
    have hb₁ := hbound S₁ hS₁_mem
    refine mem_uQIsom_iff.mpr ⟨(Kmax : ℝ) * L * (Kmax : ℝ), by positivity, (Kmax : ℝ) * C,
      by positivity, mem_uniformQuasiIsomSet_iff.mpr fun S hSm ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hSm; subst hSm
    refine ⟨hS₀, η', isQuasiIsometricPair_iff.mpr
      ⟨isQuasiIsometricEmbedding_change_wordDist hS₁ hS₀ hKmax_ge hb₁.2 hb₁.1 he₁,
       isQuasiIsometricEmbedding_change_wordDist hS₁ hS₀ hKmax_ge hb₁.2 hb₁.1 he₂,
       areNear_iff.mpr ⟨by positivity, fun y ↦ (hb₁.2 _ _).trans (mul_le_mul_of_nonneg_left
         (by simpa [dist_withWordDist] using (areNear_iff.mp hn₁).2 (.ofGroup y.toGroup))
         hKmax_pos.le)⟩,
       areNear_iff.mpr ⟨by positivity, fun x ↦ (hb₁.2 _ _).trans (mul_le_mul_of_nonneg_left
         (by simpa [dist_withWordDist] using (areNear_iff.mp hn₂).2 (.ofGroup x.toGroup))
         hKmax_pos.le)⟩⟩⟩
  · obtain ⟨L, _, C, _, hmem⟩ := mem_uQIsom_iff.mp hη
    obtain ⟨_, η', hp₀⟩ := (mem_uniformQuasiIsomSet_iff.mp hmem) S₀ rfl
    have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
    obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hp₀
    have hL₀ : 1 ≤ L := he₁.one_le; have hC₀ : 0 ≤ C := he₁.nonneg
    refine mem_uQIsom_iff.mpr ⟨(Kmax : ℝ) * L * (Kmax : ℝ), by positivity, (Kmax : ℝ) * C,
      by positivity, mem_uniformQuasiIsomSet_iff.mpr fun S hSm ↦ ?_⟩
    have hSc : Subgroup.closure S = ⊤ := (h𝔖 S hSm).1
    have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
    have hbS := hbound S hSm
    refine ⟨hSc, η', isQuasiIsometricPair_iff.mpr
      ⟨isQuasiIsometricEmbedding_change_wordDist hS₀ hSc hKmax_ge hbS.1 hbS.2 he₁,
       isQuasiIsometricEmbedding_change_wordDist hS₀ hSc hKmax_ge hbS.1 hbS.2 he₂,
       areNear_iff.mpr ⟨by positivity, fun y ↦ (hbS.1 _ _).trans (mul_le_mul_of_nonneg_left
         (by simpa [dist_withWordDist] using (areNear_iff.mp hn₁).2 (.ofGroup y.toGroup))
         hKmax_pos.le)⟩,
       areNear_iff.mpr ⟨by positivity, fun x ↦ (hbS.1 _ _).trans (mul_le_mul_of_nonneg_left
         (by simpa [dist_withWordDist] using (areNear_iff.mp hn₂).2 (.ofGroup x.toGroup))
         hKmax_pos.le)⟩⟩⟩
  · ext η; simp only [mem_iden_iff]
    simpa only [areUniformlyNear_iff, id_eq] using hnear_iff η id

/-- For any finite nonempty family `𝔖` of finite generating sets of `G`, `UQIsomQuotient G 𝔖` is
canonically isomorphic to the single-generator-set quasi-isometry monoid `UQIsomQuotient G {S₀}`
(both are groups via `uQIsomQuotientGroupOfFinite`). -/
noncomputable def uQIsomQuotientMulEquivOfFinite {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite) (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {S₀ : Set G} (hS₀ : Subgroup.closure S₀ = ⊤) (hS₀_fin : S₀.Finite) :
    UQIsomQuotient G 𝔖 (fun S hS ↦ (h𝔖 S hS).1) ≃*
      UQIsomQuotient G {S₀} (fun _ hSm ↦ (Set.mem_singleton_iff.mp hSm) ▸ hS₀) := by
  have heq := uQIsom_eq_of_finite h𝔖_ne h𝔖_fin h𝔖 hS₀ hS₀_fin
  refine
    { toFun := Quotient.map (fun φ ↦ ⟨φ.1, mem_uQIsomSubmonoid_iff.mpr
          (heq.1 ▸ mem_uQIsomSubmonoid_iff.mp φ.2)⟩)
        (fun φ ψ h ↦ (heq.2.2 φ.1 ψ.1).mp h)
      invFun := Quotient.map (fun φ ↦ ⟨φ.1, mem_uQIsomSubmonoid_iff.mpr
          (heq.1.symm ▸ mem_uQIsomSubmonoid_iff.mp φ.2)⟩)
        (fun φ ψ h ↦ (heq.2.2 φ.1 ψ.1).mpr h)
      left_inv := by rintro ⟨φ⟩; rfl
      right_inv := by rintro ⟨φ⟩; rfl
      map_mul' := by
        rintro ⟨φ⟩ ⟨ψ⟩
        apply Quotient.sound
        exact AreUniformlyNear.refl {S₀} _ }

/-- Canonical multiplicative isomorphism from `UQIsomQuotient G {S₀}` onto
`Metric.QuasiIsometryGroup (WithWordDist S₀)`. -/
noncomputable def uQIsomQuotientSingletonMulEquivQuasiIsometryGroup {G : Type*} [Group G]
    {S₀ : Set G} (hS₀ : Subgroup.closure S₀ = ⊤) :
    UQIsomQuotient G {S₀} (fun _ hSm ↦ (Set.mem_singleton_iff.mp hSm) ▸ hS₀) ≃*
      @QuasiIsometryGroup (WithWordDist S₀) (metricSpaceWithWordDist hS₀).toPseudoMetricSpace := by
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
  let toSelfQI : UQIsomSubmonoid G {S₀} (fun _ hSm ↦ (Set.mem_singleton_iff.mp hSm) ▸ hS₀) →
      SelfQuasiIsometry (WithWordDist S₀) := fun φ ↦
    ⟨fun x ↦ .ofGroup (φ.1 x.toGroup), by
      obtain ⟨L, _, C, _, hmem⟩ := mem_uQIsom_iff.mp (mem_uQIsomSubmonoid_iff.mp φ.2)
      obtain ⟨hSc, _, hpair⟩ := (mem_uniformQuasiIsomSet_iff.mp hmem) S₀ rfl
      have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hSc⟩
      exact ⟨L, C, hpair.isQuasiIsometry⟩⟩
  let ofSelfQI : SelfQuasiIsometry (WithWordDist S₀) →
      UQIsomSubmonoid G {S₀} (fun _ hSm ↦ (Set.mem_singleton_iff.mp hSm) ▸ hS₀) := fun f ↦
    ⟨fun g ↦ (f (.ofGroup g)).toGroup, mem_uQIsomSubmonoid_iff.mpr <| by
      obtain ⟨L, C, hf⟩ := f.isQuasiIsometry
      have hL : 0 ≤ L := zero_le_one.trans hf.isQuasiIsometricEmbedding.one_le
      have hC : 0 ≤ C := hf.isQuasiIsometricEmbedding.nonneg
      obtain ⟨g, hpair⟩ := exists_isQuasiIsometricPair_of_isQuasiIsometry hf
      refine mem_uQIsom_iff.mpr ⟨L, hL, 3 * L * C, by positivity,
        mem_uniformQuasiIsomSet_iff.mpr fun S hSm ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hSm; subst hSm
      refine ⟨hS₀, fun y ↦ (g (.ofGroup y)).toGroup, ?_⟩
      convert hpair using 2⟩
  refine
    { toFun := Quotient.map toSelfQI fun φ ψ hnear ↦ by
        obtain ⟨ε, _, hd⟩ := areUniformlyNear_iff.mp hnear
        exact ⟨ε, fun x ↦ by simpa [toSelfQI, dist_withWordDist] using hd S₀ rfl x.toGroup⟩
      invFun := Quotient.map ofSelfQI fun f g hbd ↦ by
        obtain ⟨D, hD0, hd⟩ := boundedDist_iff_exists_nonneg.mp hbd
        refine areUniformlyNear_iff.mpr ⟨D, hD0, fun S hSm x ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hSm; subst hSm
        simpa [ofSelfQI, dist_withWordDist] using hd (.ofGroup x)
      left_inv := by
        rintro ⟨φ⟩; apply Quotient.sound; exact AreUniformlyNear.refl {S₀} _
      right_inv := by
        rintro ⟨f⟩; apply Quotient.sound
        change BoundedDist _ _
        simp only [toSelfQI, ofSelfQI, SelfQuasiIsometry.coe_mk, WithWordDist.ofGroup_toGroup]
        exact BoundedDist.refl _
      map_mul' := by
        rintro ⟨φ⟩ ⟨ψ⟩; apply Quotient.sound
        change BoundedDist _ _
        refine ⟨0, fun x ↦ ?_⟩
        simp only [toSelfQI, SelfQuasiIsometry.comp_apply, SelfQuasiIsometry.coe_mk,
          dist_withWordDist]
        have heq : (φ * ψ).1 x.toGroup = φ.1 (ψ.1 x.toGroup) :=
          congrFun (coe_mul_uQIsomSubmonoid φ ψ) x.toGroup
        rw [heq, wordDist_self] }

/-- For any finite nonempty family `𝔖` of finite generating sets of `G`, `UQIsomQuotient G 𝔖` is
canonically isomorphic to `Metric.QuasiIsometryGroup (WithWordDist S₀)`. -/
noncomputable def uQIsomQuotientMulEquivQuasiIsometryGroup {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} (h𝔖_ne : 𝔖.Nonempty) (h𝔖_fin : 𝔖.Finite)
    (h𝔖 : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite)
    {S₀ : Set G} (hS₀ : Subgroup.closure S₀ = ⊤) (hS₀_fin : S₀.Finite) :
    UQIsomQuotient G 𝔖 (fun S hS ↦ (h𝔖 S hS).1) ≃*
      @QuasiIsometryGroup (WithWordDist S₀) (metricSpaceWithWordDist hS₀).toPseudoMetricSpace :=
  (uQIsomQuotientMulEquivOfFinite h𝔖_ne h𝔖_fin h𝔖 hS₀ hS₀_fin).trans
    (uQIsomQuotientSingletonMulEquivQuasiIsometryGroup hS₀)

end QuotientGroups

/-! ### Optimal Generating Families and Semi-Shared Quasi-Isometries -/

section OptimalityAndSemiShared

/-- Canonical left-translation monoid homomorphism `G →* URIsomSubmonoid G 𝔖 hgen`. -/
def uRIsomMulLeftHom (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : G →* URIsomSubmonoid G 𝔖 hgen where
  toFun c := ⟨fun x ↦ c * x, mem_uRIsomSubmonoid_iff.mpr
    (sharedIsomSet_subset_uRIsom G 𝔖 (mulLeft_mem_sharedIsomSet hgen c))⟩
  map_one' := Subtype.ext (funext one_mul)
  map_mul' c₁ c₂ := Subtype.ext (funext fun x ↦ mul_assoc c₁ c₂ x)

@[simp] lemma uRIsomMulLeftHom_apply {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (c x : G) :
    ((uRIsomMulLeftHom G 𝔖 hgen c).1 : G → G) x = c * x := by rfl

/-- Canonical left-translation monoid homomorphism `G →* UQIsomSubmonoid G 𝔖 hgen`. -/
def uQIsomMulLeftHom (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : G →* UQIsomSubmonoid G 𝔖 hgen where
  toFun c := ⟨fun x ↦ c * x, mem_uQIsomSubmonoid_iff.mpr (uRIsom_subset_uQIsom G 𝔖
    (sharedIsomSet_subset_uRIsom G 𝔖 (mulLeft_mem_sharedIsomSet hgen c)))⟩
  map_one' := Subtype.ext (funext one_mul)
  map_mul' c₁ c₂ := Subtype.ext (funext fun x ↦ mul_assoc c₁ c₂ x)

@[simp] lemma uQIsomMulLeftHom_apply {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (c x : G) :
    ((uQIsomMulLeftHom G 𝔖 hgen c).1 : G → G) x = c * x := by rfl

/-- Injectivity of `uRIsomMulLeftHom`. -/
theorem uRIsomMulLeftHom_injective (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    Function.Injective (uRIsomMulLeftHom G 𝔖 hgen) := fun c₁ c₂ h ↦ by
  simpa using congrFun (congrArg Subtype.val h) 1

/-- Injectivity of `uQIsomMulLeftHom`. -/
theorem uQIsomMulLeftHom_injective (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    Function.Injective (uQIsomMulLeftHom G 𝔖 hgen) := fun c₁ c₂ h ↦ by
  simpa using congrFun (congrArg Subtype.val h) 1

/-- A family `𝔖` of finite generating sets of `G` is optimal if the canonical left-translation
inclusion `G →* URIsomSubmonoid G 𝔖 hgen` is an isomorphism (every `𝔖`-uniform rough isometry is a
left translation). -/
def IsOptimal (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Prop :=
  ∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
    (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uRIsomMulLeftHom G 𝔖 hgen)

lemma isOptimal_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    IsOptimal G 𝔖 = (∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
      (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uRIsomMulLeftHom G 𝔖 hgen)) := by rfl

@[simp, grind =] lemma isOptimal_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} :
    IsOptimal G 𝔖 ↔ ∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
      (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uRIsomMulLeftHom G 𝔖 hgen) := by rfl

/-- A family `𝔖` of finite generating sets of `G` is quasi-optimal if the canonical
left-translation inclusion `G →* UQIsomSubmonoid G 𝔖 hgen` is an isomorphism (every `𝔖`-uniform
quasi-isometry is a left translation). -/
def IsQuasiOptimal (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Prop :=
  ∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
    (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uQIsomMulLeftHom G 𝔖 hgen)

lemma isQuasiOptimal_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    IsQuasiOptimal G 𝔖 = (∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
      (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uQIsomMulLeftHom G 𝔖 hgen)) := by rfl

@[simp, grind =] lemma isQuasiOptimal_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} :
    IsQuasiOptimal G 𝔖 ↔ ∃ hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤,
      (∀ S ∈ 𝔖, S.Finite) ∧ Function.Bijective (uQIsomMulLeftHom G 𝔖 hgen) := by rfl

/-- Characterization of `IsOptimal G 𝔖` via left translations. -/
theorem isOptimal_iff_forall_eq_mulLeft {G : Type*} [Group G] {𝔖 : GeneratingFamily G} :
    IsOptimal G 𝔖 ↔ (∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) ∧
      ∀ φ ∈ URIsom G 𝔖, ∃ c : G, φ = (fun x ↦ c * x) := by
  refine ⟨fun ⟨hgen, hfin, _, hsurj⟩ ↦ ⟨fun S hS ↦ ⟨hgen S hS, hfin S hS⟩, fun φ hφ ↦ ?_⟩,
    fun ⟨hS, hsurj⟩ ↦ ⟨fun S hm ↦ (hS S hm).1, fun S hm ↦ (hS S hm).2,
      uRIsomMulLeftHom_injective G 𝔖 _, fun φ ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hsurj ⟨φ, mem_uRIsomSubmonoid_iff.mpr hφ⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · obtain ⟨c, hc⟩ := hsurj φ.1 (mem_uRIsomSubmonoid_iff.mp φ.2)
    exact ⟨c, Subtype.ext hc.symm⟩

/-- Characterization of `IsQuasiOptimal G 𝔖` via left translations. -/
theorem isQuasiOptimal_iff_forall_eq_mulLeft {G : Type*} [Group G] {𝔖 : GeneratingFamily G} :
    IsQuasiOptimal G 𝔖 ↔ (∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) ∧
      ∀ φ ∈ UQIsom G 𝔖, ∃ c : G, φ = (fun x ↦ c * x) := by
  refine ⟨fun ⟨hgen, hfin, _, hsurj⟩ ↦ ⟨fun S hS ↦ ⟨hgen S hS, hfin S hS⟩, fun φ hφ ↦ ?_⟩,
    fun ⟨hS, hsurj⟩ ↦ ⟨fun S hm ↦ (hS S hm).1, fun S hm ↦ (hS S hm).2,
      uQIsomMulLeftHom_injective G 𝔖 _, fun φ ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hsurj ⟨φ, mem_uQIsomSubmonoid_iff.mpr hφ⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · obtain ⟨c, hc⟩ := hsurj φ.1 (mem_uQIsomSubmonoid_iff.mp φ.2)
    exact ⟨c, Subtype.ext hc.symm⟩

/-- Quasi-optimality implies optimality (`URIsom_𝔖(G) ⊆ UQIsom_𝔖(G)`). -/
theorem IsQuasiOptimal.isOptimal {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h : IsQuasiOptimal G 𝔖) : IsOptimal G 𝔖 := by
  obtain ⟨hS, hsurj⟩ := isQuasiOptimal_iff_forall_eq_mulLeft.mp h
  exact isOptimal_iff_forall_eq_mulLeft.mpr
    ⟨hS, fun φ hφ ↦ hsurj φ (uRIsom_subset_uQIsom G 𝔖 hφ)⟩

/-- Canonical multiplicative isomorphism `URIsomSubmonoid G 𝔖 hgen ≃* G` of an optimal family. -/
noncomputable def IsOptimal.mulEquiv {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h : IsOptimal G 𝔖) : URIsomSubmonoid G 𝔖 (isOptimal_iff.mp h).choose ≃* G :=
  (MulEquiv.ofBijective (uRIsomMulLeftHom G 𝔖 (isOptimal_iff.mp h).choose)
    (isOptimal_iff.mp h).choose_spec.2).symm

/-- Canonical multiplicative isomorphism `UQIsomSubmonoid G 𝔖 hgen ≃* G` of a quasi-optimal
family. -/
noncomputable def IsQuasiOptimal.mulEquiv {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h : IsQuasiOptimal G 𝔖) : UQIsomSubmonoid G 𝔖 (isQuasiOptimal_iff.mp h).choose ≃* G :=
  (MulEquiv.ofBijective (uQIsomMulLeftHom G 𝔖 (isQuasiOptimal_iff.mp h).choose)
    (isQuasiOptimal_iff.mp h).choose_spec.2).symm

/-- If `URIsomSubmonoid G 𝔖 hgen` is multiplicatively isomorphic to any group `K`, then
`Iden G 𝔖 = {id}`. -/
theorem iden_eq_singleton_of_uRIsomSubmonoid_mulEquiv {G K : Type*} [Group G] [Group K]
    {𝔖 : GeneratingFamily G} (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤)
    (e : URIsomSubmonoid G 𝔖 hgen ≃* K) : Iden G 𝔖 = {id} := by
  classical
  ext φ; simp only [Set.mem_singleton_iff]
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ ▸ id_mem_iden G 𝔖⟩
  obtain ⟨ε, hε, hnear⟩ := mem_iden_iff.mp hφ
  funext x₀; by_contra hx₀
  let ψ : G → G := fun x ↦ if x = x₀ then φ x₀ else x
  have hψ_iden : ψ ∈ Iden G 𝔖 := mem_iden_iff.mpr ⟨ε, hε, fun S hS x ↦ by
    by_cases hx : x = x₀
    · subst hx; simp [ψ, hnear S hS x]
    · simp [ψ, hx, hε]⟩
  let u : URIsomSubmonoid G 𝔖 hgen :=
    ⟨ψ, mem_uRIsomSubmonoid_iff.mpr (iden_subset_uRIsom hgen hψ_iden)⟩
  let v : URIsomSubmonoid G 𝔖 hgen := e.symm (e u)⁻¹
  have hvu : v * u = 1 := e.injective (by simp [v])
  have hinj : Function.Injective ψ := fun a b hab ↦ by
    have hcomp : ((v * u : URIsomSubmonoid G 𝔖 hgen).1 : G → G) = id := by
      rw [hvu, coe_one_uRIsomSubmonoid]
    rw [coe_mul_uRIsomSubmonoid] at hcomp
    have ha := congrFun hcomp a; have hb := congrFun hcomp b
    change v.1 (ψ a) = a at ha; change v.1 (ψ b) = b at hb
    rw [hab, hb] at ha; exact ha.symm
  exact hx₀ (hinj (by simp [ψ] : ψ x₀ = ψ (φ x₀))).symm

/-- If `𝔖` is an optimal generating family of `G`, then `Iden G 𝔖 = {id}`. -/
theorem IsOptimal.iden_eq_singleton {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h : IsOptimal G 𝔖) : Iden G 𝔖 = {id} :=
  iden_eq_singleton_of_uRIsomSubmonoid_mulEquiv (isOptimal_iff.mp h).choose h.mulEquiv

/-- If `𝔖` is a quasi-optimal generating family of `G`, then `Iden G 𝔖 = {id}`. -/
theorem IsQuasiOptimal.iden_eq_singleton {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (h : IsQuasiOptimal G 𝔖) : Iden G 𝔖 = {id} :=
  h.isOptimal.iden_eq_singleton

/-- Generator separation property on a nonempty family `𝔖` of finite generating sets of `G`: for
every `g, h : G` with `g ≠ h` and `g ≠ h⁻¹` and every `R ≥ 1`, some `S ∈ 𝔖` either contains `g`
with `R ≤ wordLength S h` or contains `h` with `R ≤ wordLength S g`. -/
def HasOptimalSeparation (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Prop :=
  𝔖.Nonempty ∧ (∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) ∧
    ∀ g h : G, g ≠ h → g ≠ h⁻¹ → ∀ R : ℕ, 1 ≤ R →
      ∃ S ∈ 𝔖, (g ∈ S ∧ R ≤ wordLength S h) ∨ (h ∈ S ∧ R ≤ wordLength S g)

lemma hasOptimalSeparation_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    HasOptimalSeparation G 𝔖 = (𝔖.Nonempty ∧ (∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) ∧
      ∀ g h : G, g ≠ h → g ≠ h⁻¹ → ∀ R : ℕ, 1 ≤ R →
        ∃ S ∈ 𝔖, (g ∈ S ∧ R ≤ wordLength S h) ∨ (h ∈ S ∧ R ≤ wordLength S g)) := by rfl

@[simp, grind =] lemma hasOptimalSeparation_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} :
    HasOptimalSeparation G 𝔖 ↔ 𝔖.Nonempty ∧ (∀ S ∈ 𝔖, Subgroup.closure S = ⊤ ∧ S.Finite) ∧
      ∀ g h : G, g ≠ h → g ≠ h⁻¹ → ∀ R : ℕ, 1 ≤ R →
        ∃ S ∈ 𝔖, (g ∈ S ∧ R ≤ wordLength S h) ∨ (h ∈ S ∧ R ≤ wordLength S g) := by rfl

/-- A pair `(η : G → H, η' : H → G)` is an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry pair if
`𝔖_H` is nonempty, `0 ≤ L`, `0 ≤ C`, and for every `S_H ∈ 𝔖_H` (finite generating set of `H`)
there exists a finite generating set `S_G` of `G` making `(η, η')` an `(L, C)`-quasi-isometry pair
`(WithWordDist S_G) → (WithWordDist S_H)`. -/
def IsSemiSharedQuasiIsometryPair {G H : Type*} [Group G] [Group H]
    (𝔖_H : GeneratingFamily H) (L C : ℝ) (η : G → H) (η' : H → G) : Prop :=
  𝔖_H.Nonempty ∧ 0 ≤ L ∧ 0 ≤ C ∧ ∀ S_H ∈ 𝔖_H,
    ∃ (hSH : Subgroup.closure S_H = ⊤), S_H.Finite ∧
      ∃ (S_G : Set G) (hSG : Subgroup.closure S_G = ⊤), S_G.Finite ∧
        @IsQuasiIsometricPair (WithWordDist S_G) (WithWordDist S_H)
          (metricSpaceWithWordDist hSG).toPseudoMetricSpace
          (metricSpaceWithWordDist hSH).toPseudoMetricSpace L C
          (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup))

lemma isSemiSharedQuasiIsometryPair_def {G H : Type*} [Group G] [Group H]
    (𝔖_H : GeneratingFamily H) (L C : ℝ) (η : G → H) (η' : H → G) :
    IsSemiSharedQuasiIsometryPair 𝔖_H L C η η' =
      (𝔖_H.Nonempty ∧ 0 ≤ L ∧ 0 ≤ C ∧ ∀ S_H ∈ 𝔖_H,
        ∃ (hSH : Subgroup.closure S_H = ⊤), S_H.Finite ∧
          ∃ (S_G : Set G) (hSG : Subgroup.closure S_G = ⊤), S_G.Finite ∧
            @IsQuasiIsometricPair (WithWordDist S_G) (WithWordDist S_H)
              (metricSpaceWithWordDist hSG).toPseudoMetricSpace
              (metricSpaceWithWordDist hSH).toPseudoMetricSpace L C
              (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup))) := by rfl

@[simp, grind =] lemma isSemiSharedQuasiIsometryPair_iff {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {η : G → H} {η' : H → G} :
    IsSemiSharedQuasiIsometryPair 𝔖_H L C η η' ↔
      𝔖_H.Nonempty ∧ 0 ≤ L ∧ 0 ≤ C ∧ ∀ S_H ∈ 𝔖_H,
        ∃ (hSH : Subgroup.closure S_H = ⊤), S_H.Finite ∧
          ∃ (S_G : Set G) (hSG : Subgroup.closure S_G = ⊤), S_G.Finite ∧
            @IsQuasiIsometricPair (WithWordDist S_G) (WithWordDist S_H)
              (metricSpaceWithWordDist hSG).toPseudoMetricSpace
              (metricSpaceWithWordDist hSH).toPseudoMetricSpace L C
              (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup)) := by rfl

/-- A map `η : G → H` is an `𝔖_H`-semi-shared quasi-isometry if there exist `L, C : ℝ` and `η'`
forming an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry pair. -/
def IsSemiSharedQuasiIsometry {G H : Type*} [Group G] [Group H]
    (𝔖_H : GeneratingFamily H) (η : G → H) : Prop :=
  ∃ (L C : ℝ) (η' : H → G), IsSemiSharedQuasiIsometryPair 𝔖_H L C η η'

lemma isSemiSharedQuasiIsometry_def {G H : Type*} [Group G] [Group H]
    (𝔖_H : GeneratingFamily H) (η : G → H) :
    IsSemiSharedQuasiIsometry 𝔖_H η =
      ∃ (L C : ℝ) (η' : H → G), IsSemiSharedQuasiIsometryPair 𝔖_H L C η η' := by rfl

@[simp, grind =] lemma isSemiSharedQuasiIsometry_iff {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {η : G → H} :
    IsSemiSharedQuasiIsometry 𝔖_H η ↔
      ∃ (L C : ℝ) (η' : H → G), IsSemiSharedQuasiIsometryPair 𝔖_H L C η η' := by rfl

/-- Forget the explicit quasi-inverse and constants of `IsSemiSharedQuasiIsometryPair`. -/
theorem IsSemiSharedQuasiIsometryPair.isSemiSharedQuasiIsometry {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {η : G → H} {η' : H → G}
    (h : IsSemiSharedQuasiIsometryPair 𝔖_H L C η η') : IsSemiSharedQuasiIsometry 𝔖_H η :=
  ⟨L, C, η', h⟩

/-- The composition `η ∘ η'` of an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry pair lies in
`NearIdenSet H 𝔖_H C`. -/
theorem IsSemiSharedQuasiIsometryPair.comp_mem_nearIdenSet {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {η : G → H} {η' : H → G}
    (h : IsSemiSharedQuasiIsometryPair 𝔖_H L C η η') : (η ∘ η') ∈ NearIdenSet H 𝔖_H C := by
  obtain ⟨_, _, hC, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp h
  refine mem_nearIdenSet_iff.mpr ⟨hC, fun S_H hSH_mem y ↦ ?_⟩
  obtain ⟨hSH, _, S_G, hSG, _, hpair⟩ := hS_all S_H hSH_mem
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  simpa [dist_withWordDist] using (areNear_iff.mp (isQuasiIsometricPair_iff.mp hpair).2.2.1).2
    (.ofGroup y)

/-- Left-translating an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry pair `(η, η')` by `c : H`
preserves `(L, C)`. -/
theorem IsSemiSharedQuasiIsometryPair.mul_left {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {η : G → H} {η' : H → G}
    (h : IsSemiSharedQuasiIsometryPair 𝔖_H L C η η') (c : H) :
    IsSemiSharedQuasiIsometryPair 𝔖_H L C (fun g ↦ c * η g) (fun y ↦ η' (c⁻¹ * y)) := by
  obtain ⟨hne, hL, hC, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp h
  refine isSemiSharedQuasiIsometryPair_iff.mpr ⟨hne, hL, hC, fun S_H hSHm ↦ ?_⟩
  obtain ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, hp⟩ := hS_all S_H hSHm
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩; have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hp
  obtain ⟨hL1, hC1, hd₁⟩ := isQuasiIsometricEmbedding_iff.mp he₁
  obtain ⟨hL2, hC2, hd₂⟩ := isQuasiIsometricEmbedding_iff.mp he₂
  refine ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr
      ⟨hL1, hC1, fun x x' ↦ by simpa [dist_withWordDist] using hd₁ x x'⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨hL2, hC2, ?_⟩,
     areNear_iff.mpr ⟨(areNear_iff.mp hn₁).1, fun y ↦ ?_⟩,
     areNear_iff.mpr ⟨(areNear_iff.mp hn₂).1,
       fun x ↦ by simpa [dist_withWordDist, inv_mul_cancel_left] using (areNear_iff.mp hn₂).2 x⟩⟩⟩
  · intro y y'
    have h2 := hd₂ (.ofGroup (c⁻¹ * y.toGroup)) (.ofGroup (c⁻¹ * y'.toGroup))
    simpa only [dist_withWordDist, WithWordDist.toGroup_ofGroup, wordDist_mul_left] using h2
  · have hy := (areNear_iff.mp hn₁).2 (.ofGroup (c⁻¹ * y.toGroup))
    simp only [Function.comp_apply, id_eq, dist_withWordDist] at hy ⊢
    simpa [mul_assoc] using (wordDist_mul_left S_H c _ _).trans_le hy

/-- Left-translating an `𝔖_H`-semi-shared quasi-isometry by `c : H` preserves the property. -/
theorem IsSemiSharedQuasiIsometry.mul_left {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {η : G → H} (h : IsSemiSharedQuasiIsometry 𝔖_H η) (c : H) :
    IsSemiSharedQuasiIsometry 𝔖_H (fun g ↦ c * η g) :=
  let ⟨_, _, _, hp⟩ := h; (hp.mul_left c).isSemiSharedQuasiIsometry

end OptimalityAndSemiShared

end Papers.arxiv_1005_5569

end
