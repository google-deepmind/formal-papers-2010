module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.Commensurability

/-!
# Generating Families and Shared / Uniform Isometry Monoids

This module formalizes the generating-family definitions, shared `0`-isometry groups (both
symmetric and asymmetric), `𝔖`-uniform rough/quasi-isometry sets and submonoids, and uniform
nearness (`AreUniformlyNear`) of Section 4 of Andreas Lochmann's *"Shared Rough and
Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1005.5569».GeneratingFamily`, `Papers.«arxiv-1005.5569».symmGenFamilies`,
  `Papers.«arxiv-1005.5569».asymGenFamilies`, `Papers.«arxiv-1005.5569».finiteGenFamilies`.
- `Papers.«arxiv-1005.5569».UniformQuasiIsomSet`, `Papers.«arxiv-1005.5569».UniformRoughIsomSet`,
  `Papers.«arxiv-1005.5569».SharedIsomSet`, `Papers.«arxiv-1005.5569».UQIsom`,
  `Papers.«arxiv-1005.5569».URIsom`, `Papers.«arxiv-1005.5569».NearIdenSet`,
  `Papers.«arxiv-1005.5569».Iden`, `Papers.«arxiv-1005.5569».AsymSharedIsomSubgroup`,
  `Papers.«arxiv-1005.5569».SharedIsomSubgroup`, `Papers.«arxiv-1005.5569».UQIsomSubmonoid`,
  `Papers.«arxiv-1005.5569».URIsomSubmonoid`, `Papers.«arxiv-1005.5569».IsUniformQuasiIsomPair`,
  `Papers.«arxiv-1005.5569».AreUniformlyNear`.

## Source correspondence

- Section 4 definition & monoid remarks (`main.tex`, lines 614–646):
  `UniformQuasiIsomSet`, `UniformRoughIsomSet`, `SharedIsomSet`, `UQIsom`, `URIsom`,
  `NearIdenSet`, `Iden`, `AsymSharedIsomSubgroup`, `SharedIsomSubgroup`, `UQIsomSubmonoid`,
  `URIsomSubmonoid`, `IsUniformQuasiIsomPair`, `AreUniformlyNear`.

## Formalization notes

None (the failure of `UQIsom_𝔖(G) / Iden_𝔖(G)` to form a group for general infinite `𝔖` is
formalized in `UniformQuotients.lean` and `ErrataWitnesses.lean`).
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Generating Families -/

section GeneratingFamilies

/-- A family of subsets (generating systems) of a type `G`. -/
abbrev GeneratingFamily (G : Type*) := Set (Set G)

/-- The family of all finite symmetric generating sets of `G`. -/
def symmGenFamilies (G : Type*) [Group G] : GeneratingFamily G :=
  {S : Set G | Subgroup.closure S = ⊤ ∧ S.Finite ∧ S⁻¹ = S}

lemma symmGenFamilies_def (G : Type*) [Group G] :
    symmGenFamilies G = {S : Set G | Subgroup.closure S = ⊤ ∧ S.Finite ∧ S⁻¹ = S} := by rfl

@[simp, grind =] lemma mem_symmGenFamilies_iff {G : Type*} [Group G] {S : Set G} :
    S ∈ symmGenFamilies G ↔ Subgroup.closure S = ⊤ ∧ S.Finite ∧ S⁻¹ = S := by rfl

/-- The family of all finite (possibly asymmetric) monoid generating sets of `G`. -/
def asymGenFamilies (G : Type*) [Group G] : GeneratingFamily G :=
  {S : Set G | Submonoid.closure S = ⊤ ∧ S.Finite}

lemma asymGenFamilies_def (G : Type*) [Group G] :
    asymGenFamilies G = {S : Set G | Submonoid.closure S = ⊤ ∧ S.Finite} := by rfl

@[simp, grind =] lemma mem_asymGenFamilies_iff {G : Type*} [Group G] {S : Set G} :
    S ∈ asymGenFamilies G ↔ Submonoid.closure S = ⊤ ∧ S.Finite := by rfl

/-- The family of all finite group generating sets of `G`. -/
def finiteGenFamilies (G : Type*) [Group G] : GeneratingFamily G :=
  {S : Set G | Subgroup.closure S = ⊤ ∧ S.Finite}

lemma finiteGenFamilies_def (G : Type*) [Group G] :
    finiteGenFamilies G = {S : Set G | Subgroup.closure S = ⊤ ∧ S.Finite} := by rfl

@[simp, grind =] lemma mem_finiteGenFamilies_iff {G : Type*} [Group G] {S : Set G} :
    S ∈ finiteGenFamilies G ↔ Subgroup.closure S = ⊤ ∧ S.Finite := by rfl

/-- Every finite symmetric generating set of `G` generates `G` as a monoid. -/
theorem symmGenFamilies_subset_asymGenFamilies (G : Type*) [Group G] :
    symmGenFamilies G ⊆ asymGenFamilies G := fun S hS ↦ by
  obtain ⟨hcl, hfin, hsymm⟩ := mem_symmGenFamilies_iff.mp hS
  refine mem_asymGenFamilies_iff.mpr ⟨eq_top_iff.mpr fun g _ ↦ ?_, hfin⟩
  have hsub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hsymm, Set.union_self]
  exact SetLike.mem_coe.mp (hsub ▸ SetLike.mem_coe.mpr (hcl ▸ Subgroup.mem_top g))

/-- Every finite symmetric generating set belongs to `finiteGenFamilies G`. -/
theorem symmGenFamilies_subset_finiteGenFamilies (G : Type*) [Group G] :
    symmGenFamilies G ⊆ finiteGenFamilies G := fun _ hS ↦
  let ⟨hcl, hfin, _⟩ := mem_symmGenFamilies_iff.mp hS
  mem_finiteGenFamilies_iff.mpr ⟨hcl, hfin⟩

/-- Every finite monoid generating set belongs to `finiteGenFamilies G`. -/
theorem asymGenFamilies_subset_finiteGenFamilies (G : Type*) [Group G] :
    asymGenFamilies G ⊆ finiteGenFamilies G := fun S hS ↦ by
  obtain ⟨hcl, hfin⟩ := mem_asymGenFamilies_iff.mp hS
  refine mem_finiteGenFamilies_iff.mpr ⟨eq_top_iff.mpr fun g _ ↦ ?_, hfin⟩
  have hle : Submonoid.closure S ≤ (Subgroup.closure S).toSubmonoid := by
    rw [Subgroup.closure_toSubmonoid]; exact Submonoid.closure_mono Set.subset_union_left
  exact hle (hcl ▸ Submonoid.mem_top g)

/-- A finitely generated group admits a finite symmetric generating set. -/
theorem symmGenFamilies_nonempty (G : Type*) [Group G] [hFG : Group.FG G] :
    (symmGenFamilies G).Nonempty := by
  obtain ⟨S₀, hS₀, hS₀_fin⟩ := Group.fg_iff.mp hFG
  exact ⟨symmUnit S₀, mem_symmGenFamilies_iff.mpr
    ⟨by rw [closure_symmUnit_eq_closure, hS₀],
     (hS₀_fin.union hS₀_fin.inv).union (Set.finite_singleton 1), inv_symmUnit S₀⟩⟩

end GeneratingFamilies

/-! ### Shared and Uniform Isometries and Quotient Groups -/

section SharedIsometries

/-- The set `(L, C)-Isom_𝔖(G)` of self-maps `η : G → G` admitting, for each `S ∈ 𝔖`, a
quasi-inverse `η'` such that `(η, η')` is an `(L, C)`-quasi-isometry pair with respect to `S`. -/
def UniformQuasiIsomSet (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (L C : ℝ) : Set (G → G) :=
  {η : G → G | ∀ S ∈ 𝔖, ∃ (hS : Subgroup.closure S = ⊤) (η' : G → G),
    @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
      (metricSpaceWithWordDist hS).toPseudoMetricSpace
      (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
      (fun x : WithWordDist S ↦ WithWordDist.ofGroup (η x.toGroup))
      (fun y : WithWordDist S ↦ WithWordDist.ofGroup (η' y.toGroup))}

lemma uniformQuasiIsomSet_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (L C : ℝ) :
    UniformQuasiIsomSet G 𝔖 L C =
      {η : G → G | ∀ S ∈ 𝔖, ∃ (hS : Subgroup.closure S = ⊤) (η' : G → G),
        @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
          (metricSpaceWithWordDist hS).toPseudoMetricSpace
          (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
          (fun x : WithWordDist S ↦ WithWordDist.ofGroup (η x.toGroup))
          (fun y : WithWordDist S ↦ WithWordDist.ofGroup (η' y.toGroup))} := by rfl

@[simp, grind =] lemma mem_uniformQuasiIsomSet_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {L C : ℝ} {η : G → G} :
    η ∈ UniformQuasiIsomSet G 𝔖 L C ↔
      ∀ S ∈ 𝔖, ∃ (hS : Subgroup.closure S = ⊤) (η' : G → G),
        @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
          (metricSpaceWithWordDist hS).toPseudoMetricSpace
          (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
          (fun x : WithWordDist S ↦ WithWordDist.ofGroup (η x.toGroup))
          (fun y : WithWordDist S ↦ WithWordDist.ofGroup (η' y.toGroup)) := by rfl

/-- The set `ε-Isom_𝔖(G) := (1, ε)-Isom_𝔖(G)` of `𝔖`-shared `ε`-isometries on `G`. -/
def UniformRoughIsomSet (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (ε : ℝ) : Set (G → G) :=
  UniformQuasiIsomSet G 𝔖 1 ε

lemma uniformRoughIsomSet_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (ε : ℝ) :
    UniformRoughIsomSet G 𝔖 ε = UniformQuasiIsomSet G 𝔖 1 ε := by rfl

@[simp, grind =] lemma mem_uniformRoughIsomSet_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {ε : ℝ} {η : G → G} :
    η ∈ UniformRoughIsomSet G 𝔖 ε ↔ η ∈ UniformQuasiIsomSet G 𝔖 1 ε := by rfl

/-- The set `Isom_𝔖(G) := 0-Isom_𝔖(G)` of shared isometries across all `S ∈ 𝔖`. -/
def SharedIsomSet (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Set (G → G) :=
  UniformRoughIsomSet G 𝔖 0

lemma sharedIsomSet_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    SharedIsomSet G 𝔖 = UniformRoughIsomSet G 𝔖 0 := by rfl

@[simp, grind =] lemma mem_sharedIsomSet_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {η : G → G} : η ∈ SharedIsomSet G 𝔖 ↔ η ∈ UniformRoughIsomSet G 𝔖 0 := by rfl

/-- The set `UQIsom_𝔖(G) := ⋃_{L, C ≥ 0} (L, C)-Isom_𝔖(G)` of `𝔖`-uniform quasi-isometries. -/
def UQIsom (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Set (G → G) :=
  ⋃ (L ≥ 0) (C ≥ 0), UniformQuasiIsomSet G 𝔖 L C

lemma uQIsom_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    UQIsom G 𝔖 = ⋃ (L ≥ 0) (C ≥ 0), UniformQuasiIsomSet G 𝔖 L C := by rfl

@[simp, grind =] lemma mem_uQIsom_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} {η : G → G} :
    η ∈ UQIsom G 𝔖 ↔ ∃ L ≥ 0, ∃ C ≥ 0, η ∈ UniformQuasiIsomSet G 𝔖 L C := by simp [UQIsom]

/-- The set `URIsom_𝔖(G) := ⋃_{ε ≥ 0} ε-Isom_𝔖(G)` of `𝔖`-uniform rough isometries. -/
def URIsom (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Set (G → G) :=
  ⋃ (ε ≥ 0), UniformRoughIsomSet G 𝔖 ε

lemma uRIsom_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    URIsom G 𝔖 = ⋃ (ε ≥ 0), UniformRoughIsomSet G 𝔖 ε := by rfl

@[simp, grind =] lemma mem_uRIsom_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} {η : G → G} :
    η ∈ URIsom G 𝔖 ↔ ∃ ε ≥ 0, η ∈ UniformRoughIsomSet G 𝔖 ε := by simp [URIsom]

/-- The set `ε-Iden_𝔖(G)` of self-maps `η : G → G` that are `ε`-near `id` for every `S ∈ 𝔖`. -/
def NearIdenSet (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (ε : ℝ) : Set (G → G) :=
  {η : G → G | 0 ≤ ε ∧ ∀ S ∈ 𝔖, ∀ x : G, wordDist S (η x) x ≤ ε}

lemma nearIdenSet_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (ε : ℝ) :
    NearIdenSet G 𝔖 ε = {η : G → G | 0 ≤ ε ∧ ∀ S ∈ 𝔖, ∀ x : G, wordDist S (η x) x ≤ ε} := by rfl

@[simp, grind =] lemma mem_nearIdenSet_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {ε : ℝ} {η : G → G} :
    η ∈ NearIdenSet G 𝔖 ε ↔ 0 ≤ ε ∧ ∀ S ∈ 𝔖, ∀ x : G, wordDist S (η x) x ≤ ε := by rfl

/-- The set `Iden_𝔖(G) := ⋃_{ε ≥ 0} ε-Iden_𝔖(G)` of maps uniformly near `id` across `𝔖`. -/
def Iden (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : Set (G → G) :=
  ⋃ (ε ≥ 0), NearIdenSet G 𝔖 ε

lemma iden_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    Iden G 𝔖 = ⋃ (ε ≥ 0), NearIdenSet G 𝔖 ε := by rfl

@[simp, grind =] lemma mem_iden_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G} {η : G → G} :
    η ∈ Iden G 𝔖 ↔ ∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (η x) x ≤ ε := by
  simp only [Iden, Set.mem_iUnion, mem_nearIdenSet_iff, exists_prop]
  exact ⟨fun ⟨ε, hε, _, h⟩ ↦ ⟨ε, hε, h⟩, fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, hε, h⟩⟩

/-- Shared `0`-isometries are uniform rough isometries. -/
theorem sharedIsomSet_subset_uRIsom (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    SharedIsomSet G 𝔖 ⊆ URIsom G 𝔖 := fun _ hη ↦
  mem_uRIsom_iff.mpr ⟨0, le_rfl, mem_sharedIsomSet_iff.mp hη⟩

/-- Uniform rough isometries are uniform quasi-isometries. -/
theorem uRIsom_subset_uQIsom (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    URIsom G 𝔖 ⊆ UQIsom G 𝔖 := fun _ hη ↦
  let ⟨ε, hε, hη'⟩ := mem_uRIsom_iff.mp hη
  mem_uQIsom_iff.mpr ⟨1, zero_le_one, ε, hε, mem_uniformRoughIsomSet_iff.mp hη'⟩

/-- Left translation by any `c : G` belongs to `SharedIsomSet G 𝔖`. -/
theorem mulLeft_mem_sharedIsomSet {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) (c : G) :
    (fun x : G ↦ c * x) ∈ SharedIsomSet G 𝔖 :=
  mem_sharedIsomSet_iff.mpr (mem_uniformRoughIsomSet_iff.mpr
    (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ by
      have : Fact (Subgroup.closure S = ⊤) := ⟨hgen S hS⟩
      exact ⟨hgen S hS, fun y ↦ c⁻¹ * y, isQuasiIsometricPair_iff.mpr
        ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, le_rfl, fun x x' ↦ by simp⟩,
         isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, le_rfl, fun y y' ↦ by simp⟩,
         areNear_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩,
         areNear_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩⟩⟩))

/-- Group inversion `x ↦ x⁻¹` on an abelian group belongs to `SharedIsomSet G 𝔖` for every
generating family `𝔖`. -/
theorem inv_mem_sharedIsomSet_of_commGroup {G : Type*} [CommGroup G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    (fun x : G ↦ x⁻¹) ∈ SharedIsomSet G 𝔖 := by
  refine mem_sharedIsomSet_iff.mpr (mem_uniformRoughIsomSet_iff.mpr
    (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ ?_))
  have hSc : Subgroup.closure S = ⊤ := hgen S hS
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  have hd : ∀ u v : G, wordDist S u⁻¹ v⁻¹ = wordDist S u v := fun u v ↦ by
    rw [wordDist_def, wordDist_def, inv_inv, mul_comm u v⁻¹, ← wordLength_inv,
      mul_inv_rev, inv_inv]
  exact ⟨hSc, fun y ↦ y⁻¹, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr
      ⟨le_rfl, le_rfl, fun x x' ↦ by simp [dist_withWordDist, hd x.toGroup x'.toGroup]⟩,
     isQuasiIsometricEmbedding_iff.mpr
      ⟨le_rfl, le_rfl, fun y y' ↦ by simp [dist_withWordDist, hd y.toGroup y'.toGroup]⟩,
     areNear_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩,
     areNear_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩⟩⟩

/-- The identity map belongs to `Iden G 𝔖`. -/
theorem id_mem_iden (G : Type*) [Group G] (𝔖 : GeneratingFamily G) : (id : G → G) ∈ Iden G 𝔖 :=
  mem_iden_iff.mpr ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Every map uniformly near `id` across `𝔖` is a uniform rough isometry. -/
theorem iden_subset_uRIsom {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Iden G 𝔖 ⊆ URIsom G 𝔖 := fun η hη ↦ by
  obtain ⟨ε, hε, hd⟩ := mem_iden_iff.mp hη
  refine mem_uRIsom_iff.mpr ⟨2 * ε, by linarith,
    mem_uniformRoughIsomSet_iff.mpr (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ ?_)⟩
  have hSc : Subgroup.closure S = ⊤ := hgen S hS; have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  refine ⟨hSc, id, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, by linarith, fun x x' ↦ ?_⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, by linarith, fun y y' ↦ ?_⟩,
     areNear_iff.mpr ⟨by linarith, fun y ↦ by
       simpa [dist_withWordDist] using (hd S hS y.toGroup).trans (by linarith)⟩,
     areNear_iff.mpr ⟨by linarith, fun x ↦ by
       simpa [dist_withWordDist] using (hd S hS x.toGroup).trans (by linarith)⟩⟩⟩
  · simp only [inv_one, one_mul, dist_withWordDist]
    have h1 := wordDist_triangle hSc (η x.toGroup) x.toGroup (η x'.toGroup)
    have h2 := wordDist_triangle hSc x.toGroup x'.toGroup (η x'.toGroup)
    have h3 := wordDist_triangle hSc x.toGroup (η x.toGroup) x'.toGroup
    have h4 := wordDist_triangle hSc (η x.toGroup) (η x'.toGroup) x'.toGroup
    rw [wordDist_comm S x'.toGroup (η x'.toGroup)] at h2
    rw [wordDist_comm S x.toGroup (η x.toGroup)] at h3
    exact ⟨by linarith [hd S hS x.toGroup, hd S hS x'.toGroup],
      by linarith [hd S hS x.toGroup, hd S hS x'.toGroup]⟩
  · simp only [id_eq, WithWordDist.ofGroup_toGroup, inv_one, one_mul, dist_withWordDist]
    exact ⟨by linarith [wordDist_nonneg S y.toGroup y'.toGroup],
      by linarith [wordDist_nonneg S y.toGroup y'.toGroup]⟩

/-- Asymmetric monoid Cayley distance `d_S^{\mathrm{asym}}(x, y) := ℓ_S^{\mathrm{mon}}(x⁻¹ y)`. -/
noncomputable def asymWordDist {G : Type*} [Group G] (S : Set G) (x y : G) : ℕ :=
  Monoid.setWordLength S (x⁻¹ * y)

lemma asymWordDist_def {G : Type*} [Group G] (S : Set G) (x y : G) :
    asymWordDist S x y = Monoid.setWordLength S (x⁻¹ * y) := by rfl

@[simp, grind =] lemma asymWordDist_self {G : Type*} [Group G] (S : Set G) (x : G) :
    asymWordDist S x x = 0 := by simp [asymWordDist_def]

@[simp, grind =] lemma asymWordDist_mul_left {G : Type*} [Group G] (S : Set G) (z x y : G) :
    asymWordDist S (z * x) (z * y) = asymWordDist S x y := by
  rw [asymWordDist_def, asymWordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Characterization of unit asymmetric distance `asymWordDist S x y = 1` when `S` generates `G`
as a monoid. -/
theorem asymWordDist_eq_one_iff {G : Type*} [Group G] {S : Set G}
    (hS : Submonoid.closure S = ⊤) {x y : G} :
    asymWordDist S x y = 1 ↔ x ≠ y ∧ x⁻¹ * y ∈ S := by
  rw [asymWordDist_def]
  have hmem : x⁻¹ * y ∈ Submonoid.closure S := hS ▸ Submonoid.mem_top _
  refine ⟨fun h1 ↦ ?_, fun ⟨hne, hin⟩ ↦ ?_⟩
  · obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    rw [h1] at hlen
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hsS : s ∈ S := hw.1 s (List.mem_singleton_self s)
    have hprod : s = x⁻¹ * y := by simpa using hw.2
    refine ⟨fun hxy ↦ ?_, hprod ▸ hsS⟩
    subst hxy; simp at h1
  · have hle : Monoid.setWordLength S (x⁻¹ * y) ≤ 1 :=
      (Monoid.setWordLength_le_length ⟨fun z hz ↦ (List.mem_singleton.mp hz) ▸ hin,
        by simp⟩).trans_eq List.length_singleton
    have hne0 : Monoid.setWordLength S (x⁻¹ * y) ≠ 0 := fun h0 ↦ by
      obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
      rw [h0, List.length_eq_zero_iff] at hlen
      subst hlen
      exact hne (inv_mul_eq_one.mp hw.2.symm)
    omega

/-- For symmetric `S` (`S⁻¹ = S`), `wordDist S` coincides with `asymWordDist S`. -/
theorem wordDist_eq_asymWordDist_of_symm {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S)
    (x y : G) : wordDist S x y = (asymWordDist S x y : ℝ) := by
  rw [wordDist_def, asymWordDist_def, wordLength_eq_setWordLength_of_symm hSymm]

/-- Characterization of unit word distance `wordDist S x y = 1` for symmetric generating sets. -/
theorem wordDist_eq_one_iff_of_symm {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hSymm : S⁻¹ = S) {x y : G} :
    wordDist S x y = 1 ↔ x ≠ y ∧ x⁻¹ * y ∈ S := by
  have hmon : Submonoid.closure S = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    have hsub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
      rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hSymm, Set.union_self]
    exact SetLike.mem_coe.mp (hsub ▸ SetLike.mem_coe.mpr (hS ▸ Subgroup.mem_top g))
  rw [wordDist_eq_asymWordDist_of_symm hSymm, Nat.cast_eq_one, asymWordDist_eq_one_iff hmon]

/-- Subgroup of permutations `e : Equiv.Perm G` preserving `asymWordDist S` across `𝔖`. -/
def AsymSharedIsomSubgroup (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    Subgroup (Equiv.Perm G) where
  carrier := {e | ∀ S ∈ 𝔖, ∀ x y : G, asymWordDist S (e x) (e y) = asymWordDist S x y}
  mul_mem' {e₁ e₂} h₁ h₂ S hS x y := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [h₁ S hS, h₂ S hS]
  one_mem' _ _ _ _ := by rfl
  inv_mem' {e} he S hS x y := by
    have h := (he S hS (e.symm x) (e.symm y)).symm
    rw [e.apply_symm_apply, e.apply_symm_apply] at h; exact h

@[simp, grind =] lemma mem_asymSharedIsomSubgroup_iff {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} {e : Equiv.Perm G} :
    e ∈ AsymSharedIsomSubgroup G 𝔖 ↔
      ∀ S ∈ 𝔖, ∀ x y : G, asymWordDist S (e x) (e y) = asymWordDist S x y := by rfl

/-- Subgroup of permutations `e : Equiv.Perm G` preserving `wordDist S` across `𝔖`. -/
def SharedIsomSubgroup (G : Type*) [Group G] (𝔖 : GeneratingFamily G) :
    Subgroup (Equiv.Perm G) where
  carrier := {e | ∀ S ∈ 𝔖, ∀ x y : G, wordDist S (e x) (e y) = wordDist S x y}
  mul_mem' {e₁ e₂} h₁ h₂ S hS x y := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [h₁ S hS, h₂ S hS]
  one_mem' _ _ _ _ := by rfl
  inv_mem' {e} he S hS x y := by
    have h := (he S hS (e.symm x) (e.symm y)).symm
    rw [e.apply_symm_apply, e.apply_symm_apply] at h; exact h

@[simp, grind =] lemma mem_sharedIsomSubgroup_iff {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} {e : Equiv.Perm G} :
    e ∈ SharedIsomSubgroup G 𝔖 ↔
      ∀ S ∈ 𝔖, ∀ x y : G, wordDist S (e x) (e y) = wordDist S x y := by rfl

/-- Left translation `Equiv.mulLeft c` belongs to `AsymSharedIsomSubgroup G 𝔖`. -/
theorem mulLeft_mem_asymSharedIsomSubgroup (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (c : G) : Equiv.mulLeft c ∈ AsymSharedIsomSubgroup G 𝔖 :=
  mem_asymSharedIsomSubgroup_iff.mpr fun S _ x y ↦ by simp [asymWordDist_mul_left]

/-- Left translation `Equiv.mulLeft c` belongs to `SharedIsomSubgroup G 𝔖`. -/
theorem mulLeft_mem_sharedIsomSubgroup (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (c : G) :
    Equiv.mulLeft c ∈ SharedIsomSubgroup G 𝔖 :=
  mem_sharedIsomSubgroup_iff.mpr fun S _ x y ↦ by simp [wordDist_mul_left]

/-- When `𝔖` is a nonempty family of generating sets of `G`, `SharedIsomSet G 𝔖` consists
precisely of the underlying maps of permutations in `SharedIsomSubgroup G 𝔖`. -/
theorem mem_sharedIsomSet_iff_exists_sharedIsomSubgroup {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} (h𝔖 : 𝔖.Nonempty) (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤)
    {η : G → G} :
    η ∈ SharedIsomSet G 𝔖 ↔ ∃ e ∈ SharedIsomSubgroup G 𝔖, (e : G → G) = η := by
  refine ⟨fun hη ↦ ?_, ?_⟩
  · have hpair := mem_uniformQuasiIsomSet_iff.mp
      (mem_uniformRoughIsomSet_iff.mp (mem_sharedIsomSet_iff.mp hη))
    obtain ⟨S₀, hS₀_mem⟩ := h𝔖
    obtain ⟨hS₀, η', hp₀⟩ := hpair S₀ hS₀_mem
    have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
    obtain ⟨_, _, hfg, hgf⟩ := isQuasiIsometricPair_iff.mp hp₀
    refine ⟨⟨η, η',
      fun x ↦ congrArg WithWordDist.toGroup
        (dist_le_zero.mp ((areNear_iff.mp hgf).2 (.ofGroup x))),
      fun y ↦ congrArg WithWordDist.toGroup
        (dist_le_zero.mp ((areNear_iff.mp hfg).2 (.ofGroup y)))⟩,
      mem_sharedIsomSubgroup_iff.mpr fun S hS x y ↦ ?_, rfl⟩
    obtain ⟨hSc, _, hpS⟩ := hpair S hS; have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
    have hb := (isQuasiIsometricEmbedding_iff.mp (isQuasiIsometricPair_iff.mp hpS).1).2.2
      (.ofGroup x) (.ofGroup y)
    simp only [inv_one, one_mul, sub_zero, add_zero, dist_withWordDist] at hb
    exact le_antisymm hb.2 hb.1
  · rintro ⟨e, he, rfl⟩
    have hsymm := (SharedIsomSubgroup G 𝔖).inv_mem he
    refine mem_sharedIsomSet_iff.mpr (mem_uniformRoughIsomSet_iff.mpr
      (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ ?_))
    have hSc : Subgroup.closure S = ⊤ := hgen S hS; have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
    have he_fwd := (mem_sharedIsomSubgroup_iff.mp he) S hS
    have he_inv : ∀ u v : G, wordDist S (e.symm u) (e.symm v) = wordDist S u v :=
      (mem_sharedIsomSubgroup_iff.mp hsymm) S hS
    exact ⟨hSc, ⇑e.symm, isQuasiIsometricPair_iff.mpr
      ⟨isQuasiIsometricEmbedding_iff.mpr
        ⟨le_rfl, le_rfl, fun x x' ↦ by simp [he_fwd x.toGroup x'.toGroup]⟩,
       isQuasiIsometricEmbedding_iff.mpr
        ⟨le_rfl, le_rfl, fun y y' ↦ by simp [he_inv y.toGroup y'.toGroup]⟩,
       areNear_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩,
       areNear_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩⟩⟩

/-- When every `S ∈ 𝔖` is symmetric (`S⁻¹ = S`), `SharedIsomSubgroup G 𝔖` coincides with
`AsymSharedIsomSubgroup G 𝔖`. -/
theorem sharedIsomSubgroup_eq_asymSharedIsomSubgroup {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} (hSymm : ∀ S ∈ 𝔖, S⁻¹ = S) :
    SharedIsomSubgroup G 𝔖 = AsymSharedIsomSubgroup G 𝔖 := by
  ext e; simp only [mem_sharedIsomSubgroup_iff, mem_asymSharedIsomSubgroup_iff]
  exact forall₂_congr fun S hS ↦ forall₂_congr fun x y ↦ by
    rw [wordDist_eq_asymWordDist_of_symm (hSymm S hS),
      wordDist_eq_asymWordDist_of_symm (hSymm S hS), Nat.cast_inj]

/-! #### Submonoids and Quotient Monoids modulo `Iden` -/

/-- Pair `(η, η')` forming an `(L, C)`-quasi-isometry pair on `(G, d_S)` for every `S ∈ 𝔖`. -/
def IsUniformQuasiIsomPair (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (L C : ℝ)
    (η η' : G → G) : Prop :=
  ∀ S ∈ 𝔖, ∃ hS : Subgroup.closure S = ⊤,
    @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
      (metricSpaceWithWordDist hS).toPseudoMetricSpace
      (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
      (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup))

lemma isUniformQuasiIsomPair_def (G : Type*) [Group G] (𝔖 : GeneratingFamily G) (L C : ℝ)
    (η η' : G → G) :
    IsUniformQuasiIsomPair G 𝔖 L C η η' =
      (∀ S ∈ 𝔖, ∃ hS : Subgroup.closure S = ⊤,
        @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
          (metricSpaceWithWordDist hS).toPseudoMetricSpace
          (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
          (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup))) := by rfl

@[simp, grind =] lemma isUniformQuasiIsomPair_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {L C : ℝ} {η η' : G → G} :
    IsUniformQuasiIsomPair G 𝔖 L C η η' ↔
      ∀ S ∈ 𝔖, ∃ hS : Subgroup.closure S = ⊤,
        @IsQuasiIsometricPair (WithWordDist S) (WithWordDist S)
          (metricSpaceWithWordDist hS).toPseudoMetricSpace
          (metricSpaceWithWordDist hS).toPseudoMetricSpace L C
          (fun x ↦ .ofGroup (η x.toGroup)) (fun y ↦ .ofGroup (η' y.toGroup)) := by rfl

/-- Composition closure of `UniformQuasiIsomSet`. -/
theorem comp_mem_uniformQuasiIsomSet {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {L₁ C₁ L₂ C₂ : ℝ} {η₁ η₂ : G → G}
    (h₂ : η₂ ∈ UniformQuasiIsomSet G 𝔖 L₂ C₂) (h₁ : η₁ ∈ UniformQuasiIsomSet G 𝔖 L₁ C₁) :
    (η₂ ∘ η₁) ∈ UniformQuasiIsomSet G 𝔖 (L₁ * L₂)
      (max (L₂ * C₁ + 2 * C₂) (L₁ * C₂ + 2 * C₁)) := by
  have h₂' := mem_uniformQuasiIsomSet_iff.mp h₂
  have h₁' := mem_uniformQuasiIsomSet_iff.mp h₁
  refine mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ ?_
  obtain ⟨hSc, η₂', hp₂⟩ := h₂' S hS; obtain ⟨_, η₁', hp₁⟩ := h₁' S hS
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩; exact ⟨hSc, η₁' ∘ η₂', hp₂.comp hp₁⟩

/-- Submonoid of `Function.End G` with carrier `UQIsom G 𝔖` when `𝔖` generates `G`. -/
def UQIsomSubmonoid (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Submonoid (Function.End G) where
  carrier := UQIsom G 𝔖
  one_mem' := by
    have h1 : (fun x : G ↦ (1 : G) * x) = (1 : Function.End G) := funext one_mul
    exact mem_uQIsom_iff.mpr ⟨1, zero_le_one, 0, le_rfl,
      mem_uniformRoughIsomSet_iff.mp (mem_sharedIsomSet_iff.mp
        (h1 ▸ mulLeft_mem_sharedIsomSet hgen 1))⟩
  mul_mem' {η₂ η₁} h₂ h₁ := by
    obtain ⟨L₂, hL₂, C₂, hC₂, h₂'⟩ := mem_uQIsom_iff.mp h₂
    obtain ⟨L₁, hL₁, C₁, hC₁, h₁'⟩ := mem_uQIsom_iff.mp h₁
    exact mem_uQIsom_iff.mpr ⟨L₁ * L₂, mul_nonneg hL₁ hL₂,
      max (L₂ * C₁ + 2 * C₂) (L₁ * C₂ + 2 * C₁), le_trans (by positivity) (le_max_left _ _),
      comp_mem_uniformQuasiIsomSet h₂' h₁'⟩

@[simp, grind =] lemma mem_uQIsomSubmonoid_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} {φ : Function.End G} :
    φ ∈ UQIsomSubmonoid G 𝔖 hgen ↔ (φ : G → G) ∈ UQIsom G 𝔖 := by rfl

lemma coe_one_uQIsomSubmonoid {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} :
    ((1 : UQIsomSubmonoid G 𝔖 hgen).1 : G → G) = id := by rfl

lemma coe_mul_uQIsomSubmonoid {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ ψ : UQIsomSubmonoid G 𝔖 hgen) :
    (((φ * ψ : UQIsomSubmonoid G 𝔖 hgen).1 : G → G)) = φ.1 ∘ ψ.1 := by rfl

/-- Submonoid of `Function.End G` with carrier `URIsom G 𝔖` when `𝔖` generates `G`. -/
def URIsomSubmonoid (G : Type*) [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : Submonoid (Function.End G) where
  carrier := URIsom G 𝔖
  one_mem' := by
    have h1 : (fun x : G ↦ (1 : G) * x) = (1 : Function.End G) := funext one_mul
    exact mem_uRIsom_iff.mpr ⟨0, le_rfl, mem_sharedIsomSet_iff.mp
      (h1 ▸ mulLeft_mem_sharedIsomSet hgen 1)⟩
  mul_mem' {η₂ η₁} h₂ h₁ := by
    obtain ⟨ε₂, hε₂, h₂'⟩ := mem_uRIsom_iff.mp h₂; obtain ⟨ε₁, hε₁, h₁'⟩ := mem_uRIsom_iff.mp h₁
    have hc := comp_mem_uniformQuasiIsomSet
      (mem_uniformRoughIsomSet_iff.mp h₂') (mem_uniformRoughIsomSet_iff.mp h₁')
    rw [one_mul] at hc
    exact mem_uRIsom_iff.mpr ⟨max (1 * ε₁ + 2 * ε₂) (1 * ε₂ + 2 * ε₁),
      le_trans (by positivity) (le_max_left _ _), mem_uniformRoughIsomSet_iff.mpr hc⟩

@[simp, grind =] lemma mem_uRIsomSubmonoid_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} {φ : Function.End G} :
    φ ∈ URIsomSubmonoid G 𝔖 hgen ↔ (φ : G → G) ∈ URIsom G 𝔖 := by rfl

lemma coe_one_uRIsomSubmonoid {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} :
    ((1 : URIsomSubmonoid G 𝔖 hgen).1 : G → G) = id := by rfl

lemma coe_mul_uRIsomSubmonoid {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤} (φ ψ : URIsomSubmonoid G 𝔖 hgen) :
    (((φ * ψ : URIsomSubmonoid G 𝔖 hgen).1 : G → G)) = φ.1 ∘ ψ.1 := by rfl

/-- Two self-maps `φ, ψ : G → G` are `𝔖`-uniformly near if some `ε ≥ 0` bounds
`wordDist S (φ x) (ψ x) ≤ ε` across all `S ∈ 𝔖` and `x : G`. -/
def AreUniformlyNear {G : Type*} [Group G] (𝔖 : GeneratingFamily G) (φ ψ : G → G) : Prop :=
  ∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (φ x) (ψ x) ≤ ε

lemma areUniformlyNear_def {G : Type*} [Group G] (𝔖 : GeneratingFamily G) (φ ψ : G → G) :
    AreUniformlyNear 𝔖 φ ψ = (∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (φ x) (ψ x) ≤ ε) := by rfl

@[simp, grind =] lemma areUniformlyNear_iff {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    {φ ψ : G → G} :
    AreUniformlyNear 𝔖 φ ψ ↔ ∃ ε ≥ 0, ∀ S ∈ 𝔖, ∀ x : G, wordDist S (φ x) (ψ x) ≤ ε := by rfl

/-- Reflexivity of `AreUniformlyNear`. -/
theorem AreUniformlyNear.refl {G : Type*} [Group G] (𝔖 : GeneratingFamily G) (φ : G → G) :
    AreUniformlyNear 𝔖 φ φ := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

/-- Symmetry of `AreUniformlyNear`. -/
theorem AreUniformlyNear.symm {G : Type*} [Group G] {𝔖 : GeneratingFamily G} {φ ψ : G → G}
    (h : AreUniformlyNear 𝔖 φ ψ) : AreUniformlyNear 𝔖 ψ φ :=
  let ⟨ε, hε, hd⟩ := h; ⟨ε, hε, fun S hS x ↦ by rw [wordDist_comm]; exact hd S hS x⟩

/-- Transitivity of `AreUniformlyNear`. -/
theorem AreUniformlyNear.trans {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) {φ ψ χ : G → G}
    (h₁ : AreUniformlyNear 𝔖 φ ψ) (h₂ : AreUniformlyNear 𝔖 ψ χ) : AreUniformlyNear 𝔖 φ χ :=
  let ⟨ε₁, hε₁, hd₁⟩ := h₁; let ⟨ε₂, hε₂, hd₂⟩ := h₂
  ⟨ε₁ + ε₂, add_nonneg hε₁ hε₂, fun S hS x ↦
    (wordDist_triangle (hgen S hS) _ _ _).trans (add_le_add (hd₁ S hS x) (hd₂ S hS x))⟩

/-- Compatibility of `AreUniformlyNear` under composition with a uniform quasi-isometry. -/
theorem AreUniformlyNear.comp {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) {φ₁ φ₂ ψ₁ ψ₂ : G → G}
    (hφ : AreUniformlyNear 𝔖 φ₁ φ₂) (hψ : AreUniformlyNear 𝔖 ψ₁ ψ₂) (hφ₁ : φ₁ ∈ UQIsom G 𝔖) :
    AreUniformlyNear 𝔖 (φ₁ ∘ ψ₁) (φ₂ ∘ ψ₂) := by
  obtain ⟨L, hL, C, hC, hmem⟩ := mem_uQIsom_iff.mp hφ₁
  have hpair := mem_uniformQuasiIsomSet_iff.mp hmem
  obtain ⟨ε₁, hε₁, hd₁⟩ := hφ; obtain ⟨ε₂, hε₂, hd₂⟩ := hψ
  refine ⟨L * ε₂ + C + ε₁, by positivity, fun S hS x ↦ ?_⟩
  obtain ⟨hSc, _, hp⟩ := hpair S hS; have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  have hemb := (isQuasiIsometricPair_iff.mp hp).1
  have hup : wordDist S (φ₁ (ψ₁ x)) (φ₁ (ψ₂ x)) ≤ L * wordDist S (ψ₁ x) (ψ₂ x) + C := by
    simpa [dist_withWordDist] using hemb.dist_le (.ofGroup (ψ₁ x)) (.ofGroup (ψ₂ x))
  calc wordDist S (φ₁ (ψ₁ x)) (φ₂ (ψ₂ x))
      ≤ wordDist S (φ₁ (ψ₁ x)) (φ₁ (ψ₂ x)) + wordDist S (φ₁ (ψ₂ x)) (φ₂ (ψ₂ x)) :=
        wordDist_triangle (hgen S hS) _ _ _
    _ ≤ (L * wordDist S (ψ₁ x) (ψ₂ x) + C) + ε₁ := add_le_add hup (hd₁ S hS (ψ₂ x))
    _ ≤ L * ε₂ + C + ε₁ := by gcongr; exact hd₂ S hS x

/-- Compatibility of `AreUniformlyNear` on uniform quasi-inverses. -/
theorem AreUniformlyNear.quasiInv {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) {L₁ C₁ L₂ C₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {φ₁ φ₁' φ₂ φ₂' : G → G}
    (hp₁ : IsUniformQuasiIsomPair G 𝔖 L₁ C₁ φ₁ φ₁')
    (hp₂ : IsUniformQuasiIsomPair G 𝔖 L₂ C₂ φ₂ φ₂')
    (hnear : AreUniformlyNear 𝔖 φ₁ φ₂) : AreUniformlyNear 𝔖 φ₁' φ₂' := by
  obtain ⟨ε₀, hε₀, hd₀⟩ := hnear
  refine ⟨L₁ * (C₂ + ε₀) + 2 * C₁, by positivity, fun S hS y ↦ ?_⟩
  obtain ⟨hSc, h₁⟩ := hp₁ S hS; obtain ⟨_, h₂⟩ := hp₂ S hS
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  obtain ⟨_, h₁_inv, _, h₁_gf⟩ := isQuasiIsometricPair_iff.mp h₁
  obtain ⟨_, _, h₂_fg, _⟩ := isQuasiIsometricPair_iff.mp h₂
  have hc₂ : wordDist S y (φ₂ (φ₂' y)) ≤ C₂ := by
    rw [wordDist_comm]; simpa [dist_withWordDist] using (areNear_iff.mp h₂_fg).2 (.ofGroup y)
  have hmid : wordDist S y (φ₁ (φ₂' y)) ≤ C₂ + ε₀ :=
    (wordDist_triangle (hgen S hS) _ _ _).trans (by
      rw [wordDist_comm S (φ₂ (φ₂' y)) (φ₁ (φ₂' y))]; exact add_le_add hc₂ (hd₀ S hS (φ₂' y)))
  have hinv_up : wordDist S (φ₁' y) (φ₁' (φ₁ (φ₂' y))) ≤ L₁ * wordDist S y (φ₁ (φ₂' y)) + C₁ := by
    simpa [dist_withWordDist] using h₁_inv.dist_le (.ofGroup y) (.ofGroup (φ₁ (φ₂' y)))
  have hgf_up : wordDist S (φ₁' (φ₁ (φ₂' y))) (φ₂' y) ≤ C₁ := by
    simpa [dist_withWordDist] using (areNear_iff.mp h₁_gf).2 (.ofGroup _)
  calc wordDist S (φ₁' y) (φ₂' y)
      ≤ wordDist S (φ₁' y) (φ₁' (φ₁ (φ₂' y))) + wordDist S (φ₁' (φ₁ (φ₂' y))) (φ₂' y) :=
        wordDist_triangle (hgen S hS) _ _ _
    _ ≤ (L₁ * wordDist S y (φ₁ (φ₂' y)) + C₁) + C₁ := add_le_add hinv_up hgf_up
    _ ≤ (L₁ * (C₂ + ε₀) + C₁) + C₁ := by gcongr
    _ = L₁ * (C₂ + ε₀) + 2 * C₁ := by ring

end SharedIsometries

end Papers.arxiv_1005_5569

end
