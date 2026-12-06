module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.OptimalFamilies
public import Papers.arxiv_1005_5569.OptimalFreeGroup

/-!
# Semi-Shared Quasi-Isometries, Commensurability, and Quotients

This module formalizes Section 5B of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of
Groups"* (`arXiv:1005.5569v1`, `main.tex`, lines 1090–1467) under standard Lean axioms:

1. **Isomorphism from bidirectional semi-shared quasi-isometries
   (Theorem 27)**: `mulEquivOfBiSemiSharedOfIsQuasiOptimal` and
   `mulEquivOfBiSemiShared`.
2. **Generalized shared isometries (Lemma 28)**:
   `semiShared_mul_eq_mul_or_mul_inv` and `exists_semiShared_map_one`.
3. **Commensurability up to finite kernels (Theorem 29)**:
   Case (1) via order-2 generators (`hom_of_semiShared_orderTwo`,
   `commensurableUpToFiniteKernels_of_semiShared_orderTwo`) and repaired Case (2)
   (`IsSemiSharedCommensurableGenSet`, `hom_of_semiShared_caseTwo`,
   `commensurableUpToFiniteKernels_of_semiShared_caseTwo`).
4. **Quotient corollary (Corollary 30)**:
   `quotientKerMulEquiv_of_semiShared_hom`, `quotientKerMulEquiv_of_semiShared_orderTwo`, and
   `quotientKerMulEquiv_of_semiShared_caseTwo`.
5. **Examples**: the semidirect product `ℤ ⋊ C₄` (`ZSemiC4`,
   `zSemiC4_isSemiSharedQuasiIsometryPair`) from `main.tex` lines 1417–1467, and a joint
   non-vacuous intended-domain witness `(FreeGroup (Fin 2) × C₂, FreeGroup (Fin 2))` satisfying all
   hypotheses of repaired Theorem 29(2) and Corollary 30.

## Source correspondence

- Theorem 27 (`main.tex`, lines 1090–1140):
  `mulEquivOfBiSemiSharedOfIsQuasiOptimal`, `mulEquivOfBiSemiShared`.
- Lemma 28 (`main.tex`, lines 1148–1183):
  `semiShared_mul_eq_mul_or_mul_inv`, `exists_semiShared_map_one`.
- Theorem 29 (`main.tex`, lines 1185–1301):
  `hom_of_semiShared_orderTwo`, `commensurableUpToFiniteKernels_of_semiShared_orderTwo`,
  `IsSemiSharedCommensurableGenSet`, `hom_of_semiShared_caseTwo`,
  `commensurableUpToFiniteKernels_of_semiShared_caseTwo`.
- Corollary 30 (`main.tex`, lines 1303–1316):
  `quotientKerMulEquiv_of_semiShared_hom`, `quotientKerMulEquiv_of_semiShared_orderTwo`,
  `quotientKerMulEquiv_of_semiShared_caseTwo`.
- Semidirect example (`main.tex`, lines 1417–1467): `zMod4InvAction`, `ZSemiC4`, `zSemiC4Proj`,
  `zSemiC4Incl`, `zSemiC4_isSemiSharedQuasiIsometryPair`.

## Formalization notes

In Theorem 29(2) (`main.tex`, lines 1192–1206), condition (f) on `S` is sharpened to its
image-level counterpart on `φ '' (S ∪ S⁻¹)` (`∃ x ∈ φ '' (S ∪ S⁻¹), ∃ y ∈ φ '' (S ∪ S⁻¹),
x ≠ y ∧ x ≠ y⁻¹`), matching the domain of conditions (a)–(e); `φ s⁻¹ ≠ φ s` and full
elementwise image separation then follow directly from (a)–(e) and Lemma 28. Additionally, in the
semidirect example (`main.tex`, lines 1417–1467), the claimed Case (2) property on `ZSemiC4` fails
because `zSemiC4Proj` is not a homomorphism and `φ(S)` commutes, while the semi-shared
quasi-isometry claim `zSemiC4_isSemiSharedQuasiIsometryPair` holds. See `README.md` (`Formalization
Notes`).
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Isomorphism from Bidirectional Semi-Shared Quasi-Isometries (Theorem 27) -/

section SemiSharedIsomorph

private lemma mulLeft_mem_uQIsom_of_isSemiShared_comp {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {η : G → H} {η' : H → G}
    (hgenH : ∀ S ∈ 𝔖_H, Subgroup.closure S = ⊤)
    (hη : IsSemiSharedQuasiIsometryPair 𝔖_H L C η η') :
    (η ∘ η') ∈ UQIsom H 𝔖_H := by
  have hC : 0 ≤ C := (isSemiSharedQuasiIsometryPair_iff.mp hη).2.2.1
  have hnear : (η ∘ η') ∈ NearIdenSet H 𝔖_H C := hη.comp_mem_nearIdenSet
  have hiden : (η ∘ η') ∈ Iden H 𝔖_H :=
    mem_iden_iff.mpr ⟨C, hC, (mem_nearIdenSet_iff.mp hnear).2⟩
  exact uRIsom_subset_uQIsom H 𝔖_H (iden_subset_uRIsom hgenH hiden)

private lemma mulLeft_pair_withWordDist {H : Type*} [Group H]
    {S_H : Set H} (hSH : Subgroup.closure S_H = ⊤) (k : H) :
    @IsQuasiIsometricPair (WithWordDist S_H) (WithWordDist S_H)
      (metricSpaceWithWordDist hSH).toPseudoMetricSpace
      (metricSpaceWithWordDist hSH).toPseudoMetricSpace 1 0
      (fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (k * y.toGroup))
      (fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (k⁻¹ * y.toGroup)) := by
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  exact isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, le_rfl, fun x x' ↦ by simp⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, le_rfl, fun y y' ↦ by simp⟩,
     areNear_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩,
     areNear_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩⟩

private lemma conj_mulLeft_mem_uQIsom {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {L_G C_G : ℝ} {η' : H → G} {η'' : G → H}
    (hη' : IsSemiSharedQuasiIsometryPair 𝔖_G L_G C_G η' η'') (k : H) :
    (fun g : G ↦ η' (k * η'' g)) ∈ UQIsom G 𝔖_G := by
  obtain ⟨_, hL_G, hC_G, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp hη'
  let L₁ : ℝ := L_G * 1
  let C₁ : ℝ := max (1 * C_G + 2 * 0) (L_G * 0 + 2 * C_G)
  let L₂ : ℝ := L₁ * L_G
  let C₂ : ℝ := max (L_G * C₁ + 2 * C_G) (L₁ * C_G + 2 * C₁)
  have hL₂ : 0 ≤ L₂ := by positivity
  have hC₁ : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  have hC₂ : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  refine mem_uQIsom_iff.mpr ⟨L₂, hL₂, C₂, hC₂, mem_uniformQuasiIsomSet_iff.mpr fun S_G hSGm ↦ ?_⟩
  obtain ⟨hSG, _, S_H, hSH, _, hp⟩ := hS_all S_G hSGm
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have hL_G1 : 1 ≤ L_G := (isQuasiIsometricPair_iff.mp hp).1.one_le
  have hmid := (mulLeft_pair_withWordDist hSH k).comp hp.symm
  have hfull := hp.comp hmid
  have hfn1 : (fun x : WithWordDist S_G ↦
      WithWordDist.ofGroup (A := S_G) (η' (k * η'' x.toGroup))) =
      ((fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (A := S_G) (η' y.toGroup)) ∘
        ((fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (A := S_H) (k * y.toGroup)) ∘
          (fun x : WithWordDist S_G ↦ WithWordDist.ofGroup (A := S_H) (η'' x.toGroup)))) := rfl
  have hfn2 : (fun x : WithWordDist S_G ↦
      WithWordDist.ofGroup (A := S_G) (η' (k⁻¹ * η'' x.toGroup))) =
      ((fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (A := S_G) (η' y.toGroup)) ∘
        ((fun y : WithWordDist S_H ↦ WithWordDist.ofGroup (A := S_H) (k⁻¹ * y.toGroup)) ∘
          (fun x : WithWordDist S_G ↦ WithWordDist.ofGroup (A := S_H) (η'' x.toGroup)))) := rfl
  refine ⟨hSG, fun g : G ↦ η' (k⁻¹ * η'' g), ?_⟩
  rw [hfn1, hfn2]
  exact hfull

private lemma exists_shifted_semiShared_equiv {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {𝔖_H : GeneratingFamily H}
    (hG : IsQuasiOptimal G 𝔖_G) (hH : IsQuasiOptimal H 𝔖_H)
    {L_H C_H : ℝ} {η : G → H} {η' : H → G}
    (hη : IsSemiSharedQuasiIsometryPair 𝔖_H L_H C_H η η')
    (hη' : IsSemiSharedQuasiIsometry 𝔖_G η') :
    ∃ (L_G' C_G' : ℝ) (η'' : G → H), η'' ∘ η' = id ∧ η' ∘ η'' = id ∧
      IsSemiSharedQuasiIsometryPair 𝔖_H L_H (max C_H (L_H * C_H)) η'' η' ∧
      IsSemiSharedQuasiIsometryPair 𝔖_G L_G' C_G' η' η'' := by
  let hgenG : ∀ S ∈ 𝔖_G, Subgroup.closure S = ⊤ := (isQuasiOptimal_iff.mp hG).choose
  let hgenH : ∀ S ∈ 𝔖_H, Subgroup.closure S = ⊤ := (isQuasiOptimal_iff.mp hH).choose
  obtain ⟨L_G, C_G, η_G, hη'_G⟩ := isSemiSharedQuasiIsometry_iff.mp hη'
  have hcompH : (η ∘ η') ∈ UQIsom H 𝔖_H :=
    mulLeft_mem_uQIsom_of_isSemiShared_comp hgenH hη
  obtain ⟨c, hc⟩ := (isQuasiOptimal_iff_forall_eq_mulLeft.mp hH).2 (η ∘ η') hcompH
  let η'' : G → H := fun g ↦ c⁻¹ * η g
  have h_right : η'' ∘ η' = id := funext fun y ↦ by
    change c⁻¹ * (η ∘ η') y = y
    rw [hc]
    simp
  have hcompG : (η' ∘ η_G) ∈ UQIsom G 𝔖_G :=
    mulLeft_mem_uQIsom_of_isSemiShared_comp hgenG hη'_G
  obtain ⟨d, hd⟩ := (isQuasiOptimal_iff_forall_eq_mulLeft.mp hG).2 (η' ∘ η_G) hcompG
  have hη'_surj : Function.Surjective η' := fun g ↦
    ⟨η_G (d⁻¹ * g), by
      change (η' ∘ η_G) (d⁻¹ * g) = g
      rw [hd]
      simp⟩
  have h_left : η' ∘ η'' = id := funext fun g ↦ by
    obtain ⟨y, rfl⟩ := hη'_surj g
    change η' ((η'' ∘ η') y) = η' y
    rw [h_right, id_eq]
  refine ⟨L_G, 4 * L_G * C_G + C_G, η'', h_right, h_left, ?_, ?_⟩
  · obtain ⟨hneH, hLH, hCH, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp hη
    refine isSemiSharedQuasiIsometryPair_iff.mpr
      ⟨hneH, hLH, le_trans hCH (le_max_left _ _), fun S_H hSHm ↦ ?_⟩
    obtain ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, hp⟩ := hS_all S_H hSHm
    have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
    have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
    obtain ⟨he₁, he₂, _, _⟩ := isQuasiIsometricPair_iff.mp hp
    have hCH_le : C_H ≤ max C_H (L_H * C_H) := le_max_left _ _
    refine ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, isQuasiIsometricPair_iff.mpr
      ⟨isQuasiIsometricEmbedding_iff.mpr ⟨he₁.one_le, le_trans hCH hCH_le, fun x x' ↦ ?_⟩,
       he₂.mono le_rfl hCH_le,
       areNear_iff.mpr ⟨le_trans hCH hCH_le, fun y ↦ by
         have hy : η'' (η' y.toGroup) = y.toGroup := congrFun h_right y.toGroup
         simpa [dist_withWordDist, hy] using le_trans hCH hCH_le⟩,
       areNear_iff.mpr ⟨le_trans hCH hCH_le, fun x ↦ by
         have hx : η' (η'' x.toGroup) = x.toGroup := congrFun h_left x.toGroup
         simpa [dist_withWordDist, hx] using le_trans hCH hCH_le⟩⟩⟩
    have h1 := he₁.2.2 (.ofGroup x.toGroup) (.ofGroup x'.toGroup)
    simp only [dist_withWordDist] at h1 ⊢
    rw [show wordDist S_H (η'' x.toGroup) (η'' x'.toGroup) =
        wordDist S_H (η x.toGroup) (η x'.toGroup) from wordDist_mul_left S_H c⁻¹ _ _]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · obtain ⟨hneG, hLG, hCG, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp hη'_G
    refine isSemiSharedQuasiIsometryPair_iff.mpr
      ⟨hneG, hLG, by positivity, fun S_G hSGm ↦ ?_⟩
    obtain ⟨hSG, hSG_fin, S_H, hSH, hSH_fin, hp⟩ := hS_all S_G hSGm
    have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
    have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
    obtain ⟨he₁, he₂, hn₁, _⟩ := isQuasiIsometricPair_iff.mp hp
    have hLG1 : 1 ≤ L_G := he₁.one_le
    have hLG_pos : 0 < L_G := he₁.pos
    have hC_nonneg : 0 ≤ 4 * L_G * C_G + C_G := by positivity
    have hCG_le : C_G ≤ 4 * L_G * C_G + C_G := by
      have : 0 ≤ 4 * L_G * C_G := by positivity
      linarith
    have hnear_G : ∀ g : G, wordDist S_H (η_G g) (η'' g) ≤ 2 * L_G * C_G := fun g ↦ by
      have h_id : η' (η'' g) = g := congrFun h_left g
      have hfg : wordDist S_G (η' (η_G g)) (η' (η'' g)) ≤ C_G := by
        rw [h_id]; simpa [dist_withWordDist] using (areNear_iff.mp hn₁).2 (.ofGroup g)
      have h1 := he₁.le_dist (.ofGroup (η_G g)) (.ofGroup (η'' g))
      simp only [dist_withWordDist] at h1
      have h2 : L_G⁻¹ * wordDist S_H (η_G g) (η'' g) ≤ 2 * C_G := by linarith
      have hm := mul_le_mul_of_nonneg_left h2 hLG_pos.le
      rw [mul_inv_cancel_left₀ hLG_pos.ne'] at hm
      linarith
    refine ⟨hSG, hSG_fin, S_H, hSH, hSH_fin, isQuasiIsometricPair_iff.mpr
      ⟨he₁.mono le_rfl hCG_le,
       isQuasiIsometricEmbedding_iff.mpr ⟨hLG1, hC_nonneg, fun x x' ↦ ?_⟩,
       areNear_iff.mpr ⟨hC_nonneg, fun g ↦ by
         have hg : η' (η'' g.toGroup) = g.toGroup := congrFun h_left g.toGroup
         simpa [dist_withWordDist, hg] using hC_nonneg⟩,
       areNear_iff.mpr ⟨hC_nonneg, fun y ↦ by
         have hy : η'' (η' y.toGroup) = y.toGroup := congrFun h_right y.toGroup
         simpa [dist_withWordDist, hy] using hC_nonneg⟩⟩⟩
    have h2 := he₂.2.2 (.ofGroup x.toGroup) (.ofGroup x'.toGroup)
    simp only [dist_withWordDist] at h2 ⊢
    have d1 := wordDist_triangle hSH (η_G x.toGroup) (η'' x.toGroup) (η_G x'.toGroup)
    have d2 := wordDist_triangle hSH (η'' x.toGroup) (η'' x'.toGroup) (η_G x'.toGroup)
    have d3 := wordDist_triangle hSH (η'' x.toGroup) (η_G x.toGroup) (η'' x'.toGroup)
    have d4 := wordDist_triangle hSH (η_G x.toGroup) (η_G x'.toGroup) (η'' x'.toGroup)
    rw [wordDist_comm S_H (η'' x'.toGroup) (η_G x'.toGroup)] at d2
    rw [wordDist_comm S_H (η'' x.toGroup) (η_G x.toGroup)] at d3
    have ex := hnear_G x.toGroup
    have ex' := hnear_G x'.toGroup
    exact ⟨by linarith, by linarith⟩

/-- Generalized form of Theorem 27 (`main.tex`, lines 1090–1140):
if `𝔖_G` and `𝔖_H` are quasi-optimal generating families and `η : G → H`, `η' : H → G` are
semi-shared quasi-isometries relative to `𝔖_H` and `𝔖_G` respectively, then `G ≃* H`. -/
noncomputable def mulEquivOfBiSemiSharedOfIsQuasiOptimal {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {𝔖_H : GeneratingFamily H}
    (hG : IsQuasiOptimal G 𝔖_G) (hH : IsQuasiOptimal H 𝔖_H)
    {L_H C_H : ℝ} {η : G → H} {η' : H → G}
    (hη : IsSemiSharedQuasiIsometryPair 𝔖_H L_H C_H η η')
    (hη' : IsSemiSharedQuasiIsometry 𝔖_G η') : G ≃* H :=
  let hgenG : ∀ S ∈ 𝔖_G, Subgroup.closure S = ⊤ := (isQuasiOptimal_iff.mp hG).choose
  let hgenH : ∀ S ∈ 𝔖_H, Subgroup.closure S = ⊤ := (isQuasiOptimal_iff.mp hH).choose
  let hex := exists_shifted_semiShared_equiv hG hH hη hη'
  let L_G' := hex.choose
  let C_G' := hex.choose_spec.choose
  let η'' : G → H := hex.choose_spec.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec
  let h_right : η'' ∘ η' = id := hspec.1
  let h_left : η' ∘ η'' = id := hspec.2.1
  let hη_H_clean := hspec.2.2.1
  let hη''_G_clean := hspec.2.2.2
  let xiMap : UQIsomSubmonoid H 𝔖_H hgenH → UQIsomSubmonoid G 𝔖_G hgenG := fun φ ↦
    ⟨(fun g ↦ η' (φ.1 (η'' g)) : Function.End G), mem_uQIsomSubmonoid_iff.mpr <| by
      obtain ⟨k, hk⟩ := (isQuasiOptimal_iff_forall_eq_mulLeft.mp hH).2 φ.1
        (mem_uQIsomSubmonoid_iff.mp φ.2)
      change (fun g ↦ η' ((φ.1 : H → H) (η'' g))) ∈ UQIsom G 𝔖_G
      rw [hk]
      exact conj_mulLeft_mem_uQIsom hη''_G_clean k⟩
  let ξ : UQIsomSubmonoid H 𝔖_H hgenH →* UQIsomSubmonoid G 𝔖_G hgenG :=
    { toFun := xiMap
      map_one' := Subtype.ext (funext fun g ↦ by
        change η' (((1 : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) (η'' g)) =
          ((1 : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) g
        rw [coe_one_uQIsomSubmonoid, coe_one_uQIsomSubmonoid]
        exact congrFun h_left g)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (funext fun g ↦ by
        change η' (((φ₁ * φ₂ : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) (η'' g)) =
          (((xiMap φ₁ * xiMap φ₂ : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) g)
        have hcomp : η'' (η' ((φ₂.1 : H → H) (η'' g))) = (φ₂.1 : H → H) (η'' g) :=
          congrFun h_right _
        calc η' (((φ₁ * φ₂ : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) (η'' g))
            = η' ((φ₁.1 : H → H) ((φ₂.1 : H → H) (η'' g))) :=
              congrArg η' (congrFun (coe_mul_uQIsomSubmonoid φ₁ φ₂) (η'' g))
          _ = η' ((φ₁.1 : H → H) (η'' (η' ((φ₂.1 : H → H) (η'' g))))) := by rw [hcomp]
          _ = (((xiMap φ₁ * xiMap φ₂ : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) g) :=
              (congrFun (coe_mul_uQIsomSubmonoid (xiMap φ₁) (xiMap φ₂)) g).symm) }
  let xiMap' : UQIsomSubmonoid G 𝔖_G hgenG → UQIsomSubmonoid H 𝔖_H hgenH := fun ψ ↦
    ⟨(fun y ↦ η'' (ψ.1 (η' y)) : Function.End H), mem_uQIsomSubmonoid_iff.mpr <| by
      obtain ⟨k, hk⟩ := (isQuasiOptimal_iff_forall_eq_mulLeft.mp hG).2 ψ.1
        (mem_uQIsomSubmonoid_iff.mp ψ.2)
      change (fun y ↦ η'' ((ψ.1 : G → G) (η' y))) ∈ UQIsom H 𝔖_H
      rw [hk]
      exact conj_mulLeft_mem_uQIsom hη_H_clean k⟩
  let ξ' : UQIsomSubmonoid G 𝔖_G hgenG →* UQIsomSubmonoid H 𝔖_H hgenH :=
    { toFun := xiMap'
      map_one' := Subtype.ext (funext fun y ↦ by
        change η'' (((1 : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) (η' y)) =
          ((1 : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) y
        rw [coe_one_uQIsomSubmonoid, coe_one_uQIsomSubmonoid]
        exact congrFun h_right y)
      map_mul' := fun ψ₁ ψ₂ ↦ Subtype.ext (funext fun y ↦ by
        change η'' (((ψ₁ * ψ₂ : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) (η' y)) =
          (((xiMap' ψ₁ * xiMap' ψ₂ : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) y)
        have hcomp : η' (η'' ((ψ₂.1 : G → G) (η' y))) = (ψ₂.1 : G → G) (η' y) :=
          congrFun h_left _
        calc η'' (((ψ₁ * ψ₂ : UQIsomSubmonoid G 𝔖_G hgenG).1 : G → G) (η' y))
            = η'' ((ψ₁.1 : G → G) ((ψ₂.1 : G → G) (η' y))) :=
              congrArg η'' (congrFun (coe_mul_uQIsomSubmonoid ψ₁ ψ₂) (η' y))
          _ = η'' ((ψ₁.1 : G → G) (η' (η'' ((ψ₂.1 : G → G) (η' y))))) := by rw [hcomp]
          _ = (((xiMap' ψ₁ * xiMap' ψ₂ : UQIsomSubmonoid H 𝔖_H hgenH).1 : H → H) y) :=
              (congrFun (coe_mul_uQIsomSubmonoid (xiMap' ψ₁) (xiMap' ψ₂)) y).symm) }
  let equivSub : UQIsomSubmonoid G 𝔖_G hgenG ≃* UQIsomSubmonoid H 𝔖_H hgenH :=
    { toFun := ξ'
      invFun := ξ
      left_inv := fun ψ ↦ Subtype.ext (funext fun g ↦ by
        change η' (η'' ((ψ.1 : G → G) (η' (η'' g)))) = (ψ.1 : G → G) g
        have h1 : η' (η'' g) = g := congrFun h_left g
        have h2 : η' (η'' ((ψ.1 : G → G) g)) = (ψ.1 : G → G) g := congrFun h_left _
        rw [h1, h2])
      right_inv := fun φ ↦ Subtype.ext (funext fun y ↦ by
        change η'' (η' ((φ.1 : H → H) (η'' (η' y)))) = (φ.1 : H → H) y
        have h1 : η'' (η' y) = y := congrFun h_right y
        have h2 : η'' (η' ((φ.1 : H → H) y)) = (φ.1 : H → H) y := congrFun h_right _
        rw [h1, h2])
      map_mul' := ξ'.map_mul' }
  hG.mulEquiv.symm.trans (equivSub.trans hH.mulEquiv)

/-- Exact-paper statement of Theorem 27 (`main.tex`, lines 1090–1097):
under generator separation, no nontrivial element conjugate to its inverse, and each group being
non-abelian or of exponent `2`, semi-shared quasi-isometries `η` (with quasi-inverse `η'`) and `η'`
induce `G ≃* H`. -/
noncomputable def mulEquivOfBiSemiShared {G H : Type*} [Group G] [Group H]
    {𝔖_G : GeneratingFamily G} {𝔖_H : GeneratingFamily H}
    (hconjG : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hconjH : ∀ x y : H, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsepG : HasOptimalSeparation G 𝔖_G)
    (hsepH : HasOptimalSeparation H 𝔖_H)
    (hcaseG : (∃ a b : G, a * b ≠ b * a) ∨ (∀ x : G, x * x = 1))
    (hcaseH : (∃ a b : H, a * b ≠ b * a) ∨ (∀ x : H, x * x = 1))
    {L_H C_H : ℝ} {η : G → H} {η' : H → G}
    (hη : IsSemiSharedQuasiIsometryPair 𝔖_H L_H C_H η η')
    (hη' : IsSemiSharedQuasiIsometry 𝔖_G η') : G ≃* H :=
  mulEquivOfBiSemiSharedOfIsQuasiOptimal
    (isQuasiOptimal_of_hasOptimalSeparation hconjG hsepG hcaseG)
    (isQuasiOptimal_of_hasOptimalSeparation hconjH hsepH hcaseH) hη hη'

end SemiSharedIsomorph

/-! ### Generalized Shared Isometries (Lemma 28) -/

section GeneralizedSharedIsometry

/-- Lemma 28 (`main.tex`, lines 1148–1178): if `𝔖_H` satisfies
`HasOptimalSeparation H 𝔖_H` and `(φ, φ')` is an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry pair
with `φ 1 = 1`, then `φ (g * h) = φ g * φ h ∨ φ (g * h) = φ g * (φ h)⁻¹` for all `g, h : G`. -/
theorem semiShared_mul_eq_mul_or_mul_inv {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1) (g h : G) :
    φ (g * h) = φ g * φ h ∨ φ (g * h) = φ g * (φ h)⁻¹ := by
  by_contra! hne
  obtain ⟨hne1, hne2⟩ := hne
  obtain ⟨S₀, hS₀_mem⟩ := (hasOptimalSeparation_iff.mp hsep).1
  obtain ⟨hS₀, _, S_G0, hSG0, _, hp₀⟩ := (isSemiSharedQuasiIsometryPair_iff.mp hφ).2.2.2 S₀ hS₀_mem
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
  have : Fact (Subgroup.closure S_G0 = ⊤) := ⟨hSG0⟩
  have hemb₀ := (isQuasiIsometricPair_iff.mp hp₀).1
  have hL1 : 1 ≤ L := hemb₀.one_le
  have hC0 : 0 ≤ C := hemb₀.nonneg
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  let z' : H := (φ g)⁻¹ * φ (g * h)
  have hne1' : z' ≠ φ h := fun heq ↦ hne1 (eq_mul_of_inv_mul_eq heq)
  have hne2' : z' ≠ (φ h)⁻¹ := fun heq ↦ hne2 (eq_mul_of_inv_mul_eq heq)
  let R : ℕ := Nat.ceil ((L ^ 2 + 1) * (C + 1)) + 1
  obtain ⟨S_H, hSH_mem, hcase⟩ :=
    (hasOptimalSeparation_iff.mp hsep).2.2 z' (φ h) hne1' hne2' R (Nat.le_add_left 1 _)
  obtain ⟨hSH, _, S_G, hSG, _, hp⟩ := (isSemiSharedQuasiIsometryPair_iff.mp hφ).2.2.2 S_H hSH_mem
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have hemb := (isQuasiIsometricPair_iff.mp hp).1
  have hdist_G : wordDist S_G g (g * h) = wordDist S_G 1 h := by
    rw [wordDist_def, wordDist_def, inv_mul_cancel_left, inv_one, one_mul]
  have hbound_z' : (wordLength S_H z' : ℝ) ≤ L ^ 2 * (wordLength S_H (φ h) : ℝ) +
      L ^ 2 * C + C := by
    have hup := hemb.dist_le (.ofGroup g) (.ofGroup (g * h))
    have hlo := hemb.le_dist (.ofGroup 1) (.ofGroup h)
    simp only [dist_withWordDist] at hup hlo
    rw [hdist_G] at hup
    have hz'_eq : wordDist S_H (φ g) (φ (g * h)) = (wordLength S_H z' : ℝ) :=
      wordDist_def S_H (φ g) (φ (g * h))
    have hφh_eq : wordDist S_H (φ 1) (φ h) = (wordLength S_H (φ h) : ℝ) := by
      rw [wordDist_def, hφ1, inv_one, one_mul]
    rw [hz'_eq] at hup
    rw [hφh_eq] at hlo
    have hmul : wordDist S_G 1 h ≤ L * ((wordLength S_H (φ h) : ℝ) + C) := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : L⁻¹ * wordDist S_G 1 h ≤ (wordLength S_H (φ h) : ℝ) + C) hLpos.le
      rwa [mul_inv_cancel_left₀ hLpos.ne'] at hm
    have hLmul := mul_le_mul_of_nonneg_left hmul hLpos.le
    nlinarith
  have hbound_φh : (wordLength S_H (φ h) : ℝ) ≤ L ^ 2 * (wordLength S_H z' : ℝ) +
      L ^ 2 * C + C := by
    have hup := hemb.dist_le (.ofGroup 1) (.ofGroup h)
    have hlo := hemb.le_dist (.ofGroup g) (.ofGroup (g * h))
    simp only [dist_withWordDist] at hup hlo
    rw [hdist_G] at hlo
    have hz'_eq : wordDist S_H (φ g) (φ (g * h)) = (wordLength S_H z' : ℝ) :=
      wordDist_def S_H (φ g) (φ (g * h))
    have hφh_eq : wordDist S_H (φ 1) (φ h) = (wordLength S_H (φ h) : ℝ) := by
      rw [wordDist_def, hφ1, inv_one, one_mul]
    rw [hz'_eq] at hlo
    rw [hφh_eq] at hup
    have hmul : wordDist S_G 1 h ≤ L * ((wordLength S_H z' : ℝ) + C) := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : L⁻¹ * wordDist S_G 1 h ≤ (wordLength S_H z' : ℝ) + C) hLpos.le
      rwa [mul_inv_cancel_left₀ hLpos.ne'] at hm
    have hLmul := mul_le_mul_of_nonneg_left hmul hLpos.le
    nlinarith
  have hceil : (L ^ 2 + 1) * (C + 1) ≤ (Nat.ceil ((L ^ 2 + 1) * (C + 1)) : ℝ) := Nat.le_ceil _
  rcases hcase with ⟨hz'S, hlen⟩ | ⟨hφhS, hlen⟩
  · have h1 : (wordLength S_H z' : ℝ) ≤ 1 :=
      (Nat.cast_le.mpr (wordLength_le_one_of_mem hz'S)).trans_eq Nat.cast_one
    have hR_cast : (R : ℝ) ≤ (wordLength S_H (φ h) : ℝ) := Nat.cast_le.mpr hlen
    push_cast [R] at hR_cast
    have hsq : L ^ 2 * (wordLength S_H z' : ℝ) ≤ L ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    linarith
  · have h1 : (wordLength S_H (φ h) : ℝ) ≤ 1 :=
      (Nat.cast_le.mpr (wordLength_le_one_of_mem hφhS)).trans_eq Nat.cast_one
    have hR_cast : (R : ℝ) ≤ (wordLength S_H z' : ℝ) := Nat.cast_le.mpr hlen
    push_cast [R] at hR_cast
    have hsq : L ^ 2 * (wordLength S_H (φ h) : ℝ) ≤ L ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    linarith

/-- Translation remark after Lemma 28 (`main.tex`, lines
1180–1183): shifting an `𝔖_H`-semi-shared `(L, C)`-quasi-isometry `φ` by `(φ 1)⁻¹` preserves
`(L, C)` and yields a map sending `1` to `1`. -/
theorem exists_semiShared_map_one {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') :
    ∃ ψ : G → H, ∃ ψ' : H → G, ψ 1 = 1 ∧ (∀ g : G, ψ g = (φ 1)⁻¹ * φ g) ∧
      IsSemiSharedQuasiIsometryPair 𝔖_H L C ψ ψ' :=
  ⟨fun g ↦ (φ 1)⁻¹ * φ g, fun y ↦ φ' (φ 1 * y), inv_mul_cancel (φ 1), fun _ ↦ rfl,
    by simpa using hφ.mul_left (φ 1)⁻¹⟩

end GeneralizedSharedIsometry

/-! ### Commensurability up to Finite Kernels (Theorem 29) -/

section SemiSharedCommensurable

universe u

private lemma hom_of_mul_gen {G H : Type*} [Group G] [Group H] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {φ : G → H} (hφ1 : φ 1 = 1)
    (hstep : ∀ g : G, ∀ s ∈ S, φ (g * s) = φ g * φ s) :
    ∃ f : G →* H, (f : G → H) = φ := by
  have hP : ∀ y ∈ Subgroup.closure S, ∀ g : G, φ (g * y) = φ g * φ y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem u hu => exact fun g ↦ hstep g u hu
    | one => intro g; simp [hφ1]
    | mul a b _ _ iha ihb =>
      intro g
      have hab : φ (a * b) = φ a * φ b := by simpa using ihb a
      rw [← mul_assoc, ihb (g * a), iha g, mul_assoc, ← hab]
    | inv a _ iha =>
      intro g
      have h1 : φ a⁻¹ = (φ a)⁻¹ := by
        have h := iha a⁻¹
        rw [inv_mul_cancel, hφ1] at h
        exact eq_inv_of_mul_eq_one_left h.symm
      have h2 := iha (g * a⁻¹)
      rw [mul_assoc, inv_mul_cancel, mul_one] at h2
      rw [h1]
      exact eq_mul_inv_of_mul_eq h2.symm
  refine ⟨{ toFun := φ, map_one' := hφ1, map_mul' := fun x y ↦ ?_ }, rfl⟩
  exact hP y (hS ▸ Subgroup.mem_top y) x

/-- Any group homomorphism `f : G →* H` participating in an `𝔖_H`-semi-shared quasi-isometry
pair has finite kernel. -/
theorem finite_ker_of_semiShared_hom {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {φ' : H → G} (f : G →* H)
    (hf : IsSemiSharedQuasiIsometryPair 𝔖_H L C f φ') : Finite f.ker := by
  obtain ⟨S_H, hSH_mem⟩ := (isSemiSharedQuasiIsometryPair_iff.mp hf).1
  obtain ⟨hSH, _, S_G, hSG, hSG_fin, hpair⟩ :=
    (isSemiSharedQuasiIsometryPair_iff.mp hf).2.2.2 S_H hSH_mem
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have hemb := (isQuasiIsometricPair_iff.mp hpair).1
  have hL_pos : 0 < L := hemb.pos
  have hker_sub : (f.ker : Set G) ⊆ {g : G | wordLength S_G g ≤ Nat.ceil (L * C)} := by
    intro g hg
    have hlo := hemb.le_dist (WithWordDist.ofGroup g) (WithWordDist.ofGroup 1)
    have hfg : f g = 1 := MonoidHom.mem_ker.mp hg
    have hd_H : dist (WithWordDist.ofGroup (A := S_H) (f g))
        (WithWordDist.ofGroup (A := S_H) (f 1)) = 0 := by simp [hfg]
    have hd_G : dist (WithWordDist.ofGroup (A := S_G) g) (WithWordDist.ofGroup (A := S_G) 1) =
        (wordLength S_G g : ℝ) := by simp [dist_withWordDist, wordDist_def]
    rw [hd_H, hd_G] at hlo
    have hmul : L * (L⁻¹ * (wordLength S_G g : ℝ)) ≤ L * C :=
      mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    exact Nat.cast_le (α := ℝ).mp (hmul.trans (Nat.le_ceil _))
  exact Set.finite_coe_iff.mpr ((finite_setOf_wordLength_le hSG hSG_fin (Nat.ceil (L * C))).subset
    hker_sub)

/-- Any group homomorphism `f : G →* H` participating in an `𝔖_H`-semi-shared quasi-isometry
pair induces `CommensurableUpToFiniteKernels G H`. -/
theorem commensurableUpToFiniteKernels_of_semiShared_hom {G H : Type u} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} {L C : ℝ} {φ' : H → G} (f : G →* H)
    (hf : IsSemiSharedQuasiIsometryPair 𝔖_H L C f φ') :
    CommensurableUpToFiniteKernels G H := by
  obtain ⟨S_H, hSH_mem⟩ := (isSemiSharedQuasiIsometryPair_iff.mp hf).1
  obtain ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, hpair⟩ :=
    (isSemiSharedQuasiIsometryPair_iff.mp hf).2.2.2 S_H hSH_mem
  exact commensurableUpToFiniteKernels_of_isQuasiIsometricPair hSG hSG_fin hSH hSH_fin f hpair

/-- Theorem 29(1) (`main.tex`, lines 1185–1191, 1262–1266):
if `G` admits a generating set `S` whose image elements under `φ` satisfy `(φ s) ^ 2 = 1`, then
`φ` is a group homomorphism. -/
theorem hom_of_semiShared_orderTwo {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    (hord : ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, (φ s) ^ 2 = 1) :
    ∃ f : G →* H, (f : G → H) = φ := by
  obtain ⟨S, hS, hs2⟩ := hord
  refine hom_of_mul_gen hS hφ1 fun g s hs ↦ ?_
  rcases semiShared_mul_eq_mul_or_mul_inv hsep hφ hφ1 g s with hmul | hinv
  · exact hmul
  · have hsq : φ s * φ s = 1 := pow_two (φ s) ▸ hs2 s hs
    have hsi : (φ s)⁻¹ = φ s := inv_eq_of_mul_eq_one_right hsq
    rwa [hsi] at hinv

/-- Theorem 29(1) (`main.tex`, lines 1185–1191): under the
order-2 image hypothesis on a generating set of `G`, `G` and `H` are commensurable up to finite
kernels. -/
theorem commensurableUpToFiniteKernels_of_semiShared_orderTwo {G H : Type u} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    (hord : ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, (φ s) ^ 2 = 1) :
    CommensurableUpToFiniteKernels G H := by
  obtain ⟨f, hf⟩ := hom_of_semiShared_orderTwo hsep hφ hφ1 hord
  rw [← hf] at hφ
  exact commensurableUpToFiniteKernels_of_semiShared_hom f hφ

/-- Repaired generating-set hypotheses for Theorem 29(2) (`THE_semishared_commensurable`,
`main.tex`, lines 1192–1206): conditions (a)–(e) on `φ '' (S ∪ S⁻¹)` together with the image-level
form of condition (f), `∃ x ∈ φ '' (S ∪ S⁻¹), ∃ y ∈ φ '' (S ∪ S⁻¹), x ≠ y ∧ x ≠ y⁻¹`. -/
def IsSemiSharedCommensurableGenSet {G H : Type*} [Group G] [Group H]
    (φ : G → H) (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
    (∃ x ∈ φ '' (S ∪ S⁻¹), ∃ y ∈ φ '' (S ∪ S⁻¹), x ≠ y ∧ x ≠ y⁻¹)

lemma isSemiSharedCommensurableGenSet_def {G H : Type*} [Group G] [Group H]
    (φ : G → H) (S : Set G) :
    IsSemiSharedCommensurableGenSet φ S =
      (Subgroup.closure S = ⊤ ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
        (∃ x ∈ φ '' (S ∪ S⁻¹), ∃ y ∈ φ '' (S ∪ S⁻¹), x ≠ y ∧ x ≠ y⁻¹)) := by rfl

lemma isSemiSharedCommensurableGenSet_iff {G H : Type*} [Group G] [Group H]
    {φ : G → H} {S : Set G} :
    IsSemiSharedCommensurableGenSet φ S ↔
      Subgroup.closure S = ⊤ ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
        (∃ x ∈ φ '' (S ∪ S⁻¹), ∃ y ∈ φ '' (S ∪ S⁻¹), x ≠ y ∧ x ≠ y⁻¹) := by rfl

private def signedPow {H : Type*} [Group H] (x : H) (b : Bool) : H :=
  if b then x else x⁻¹

@[simp] private lemma signedPow_true {H : Type*} [Group H] (x : H) :
    signedPow x true = x := rfl

@[simp] private lemma signedPow_false {H : Type*} [Group H] (x : H) :
    signedPow x false = x⁻¹ := rfl

private lemma table1_case_analysis {H : Type*} [Group H] {A : Set H}
    (hinvA : ∀ u ∈ A, u⁻¹ ∈ A)
    (ha : ∀ u ∈ A, u ^ 2 ≠ 1)
    (hb : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ≠ v⁻¹ → u ^ 2 ≠ v ^ 2)
    (hc : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ≠ v⁻¹ → (u * v) ^ 2 ≠ 1)
    (hd : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ≠ v⁻¹ → v⁻¹ * u * v ≠ u)
    (he : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ≠ v⁻¹ → v⁻¹ * u * v ≠ u⁻¹)
    {x y : H} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hxyi : x ≠ y⁻¹)
    (α β γ δ : Bool)
    (heq : signedPow x α * signedPow y β = signedPow (x * signedPow y γ) δ) :
    α = true ∧ ((β = true ∧ γ = true ∧ δ = true) ∨ (β = false ∧ γ = false ∧ δ = true)) := by
  have hy' : y⁻¹ ∈ A := hinvA y hy
  have hx' : x⁻¹ ∈ A := hinvA x hx
  have hyx : y ≠ x := hxy.symm
  have hyxi : y ≠ x⁻¹ := fun h ↦ hxyi (by rw [h, inv_inv])
  have hxiy : x⁻¹ ≠ y := hyxi.symm
  have hxiyi : x⁻¹ ≠ y⁻¹ := fun h ↦ hxy (inv_injective h)
  have hxyii : x ≠ (y⁻¹)⁻¹ := by simpa using hxy
  match α, β, γ, δ with
  | true, true, true, true => exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | true, true, true, false =>
    exfalso; refine hc x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false] at heq
    rw [pow_two]; nth_rw 2 [heq]; exact mul_inv_cancel _
  | true, true, false, true =>
    exfalso; refine ha y hy ?_
    simp only [signedPow_true, signedPow_false] at heq
    have hyy : y = y⁻¹ := mul_left_cancel heq
    rw [pow_two]; nth_rw 2 [hyy]; exact mul_inv_cancel y
  | true, true, false, false =>
    exfalso; refine he x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false, mul_inv_rev, inv_inv] at heq
    calc y⁻¹ * x * y = y⁻¹ * (x * y) := mul_assoc y⁻¹ x y
      _ = y⁻¹ * (y * x⁻¹) := by rw [heq]
      _ = x⁻¹ := inv_mul_cancel_left y x⁻¹
  | true, false, true, true =>
    exfalso; refine ha y hy ?_
    simp only [signedPow_true, signedPow_false] at heq
    have hyy : y⁻¹ = y := mul_left_cancel heq
    rw [pow_two]; nth_rw 1 [← hyy]; exact inv_mul_cancel y
  | true, false, true, false =>
    exfalso; refine he x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false, mul_inv_rev] at heq
    have h1 := congrArg (fun u ↦ u * y) heq
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h1
    have h2 := congrArg Inv.inv h1
    simpa [mul_assoc, mul_inv_rev] using h2.symm
  | true, false, false, true => exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | true, false, false, false =>
    exfalso; refine hc x hx y⁻¹ hy' hxyi hxyii ?_
    simp only [signedPow_true, signedPow_false] at heq
    rw [pow_two]; nth_rw 2 [heq]; exact mul_inv_cancel _
  | false, true, true, true =>
    exfalso; refine ha x hx ?_
    simp only [signedPow_true, signedPow_false] at heq
    have hxx : x⁻¹ = x := mul_right_cancel heq
    rw [pow_two]; nth_rw 1 [← hxx]; exact inv_mul_cancel x
  | false, true, true, false =>
    exfalso; refine he y hy x hx hyx hyxi ?_
    simp only [signedPow_true, signedPow_false, mul_inv_rev] at heq
    have h1 := congrArg (fun u ↦ u * x) heq
    simpa [mul_assoc] using h1
  | false, true, false, true =>
    exfalso; refine hb x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false] at heq
    have h1 := congrArg (fun u ↦ x * u * y) heq
    simpa [pow_two, mul_assoc] using h1.symm
  | false, true, false, false =>
    exfalso; refine hd x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false, mul_inv_rev, inv_inv] at heq
    simpa [mul_assoc] using (congrArg (fun u ↦ y⁻¹ * x * u * x) heq).symm
  | false, false, true, true =>
    exfalso; refine hb x⁻¹ hx' y hy hxiy hxiyi ?_
    simp only [signedPow_true, signedPow_false] at heq
    have h1 := congrArg (fun u ↦ x⁻¹ * u * y) heq
    simpa [pow_two, mul_assoc] using h1
  | false, false, true, false =>
    exfalso; refine hd x hx y hy hxy hxyi ?_
    simp only [signedPow_true, signedPow_false, mul_inv_rev] at heq
    have h1 := congrArg Inv.inv heq
    simp only [mul_inv_rev, inv_inv] at h1
    calc y⁻¹ * x * y = y⁻¹ * (x * y) := mul_assoc y⁻¹ x y
      _ = y⁻¹ * (y * x) := by rw [← h1]
      _ = x := inv_mul_cancel_left y x
  | false, false, false, true =>
    exfalso; refine ha x hx ?_
    simp only [signedPow_true, signedPow_false] at heq
    have hxx : x⁻¹ = x := mul_right_cancel heq
    rw [pow_two]; nth_rw 1 [← hxx]; exact inv_mul_cancel x
  | false, false, false, false =>
    exfalso; refine he y hy x hx hyx hyxi ?_
    simp only [signedPow_false, mul_inv_rev, inv_inv] at heq
    have h1 := congrArg (fun u ↦ u * x) heq
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h1
    have h2 := congrArg Inv.inv h1
    simpa [mul_assoc, mul_inv_rev] using h2

private lemma semiShared_pair_signedPow {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1) (g h : G) :
    ∃ b : Bool, φ (g * h) = φ g * signedPow (φ h) b := by
  rcases semiShared_mul_eq_mul_or_mul_inv hsep hφ hφ1 g h with hm | hi
  · exact ⟨true, hm⟩
  · exact ⟨false, hi⟩

/-- Theorem 29(2) (`main.tex`, lines 1192–1206, 1268–1286):
under the repaired Case (2) generating-set conditions `IsSemiSharedCommensurableGenSet φ S`,
`φ` is a group homomorphism via the 16-case Table 1 analysis. -/
theorem hom_of_semiShared_caseTwo {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    {S : Set G} (hS : IsSemiSharedCommensurableGenSet φ S) :
    ∃ f : G →* H, (f : G → H) = φ := by
  obtain ⟨hS_cl, ha, hb, hc, hd, he, x₀, ⟨u₀, hu₀, rfl⟩, y₀, ⟨v₀, hv₀, rfl⟩, hxy₀, hxy₀i⟩ :=
    isSemiSharedCommensurableGenSet_iff.mp hS
  have hsep_im : ∀ s ∈ S, ∃ w ∈ S ∪ S⁻¹, φ s ≠ φ w ∧ φ s ≠ (φ w)⁻¹ := fun s _ ↦ by
    by_cases h1 : φ s = φ u₀
    · refine ⟨v₀, hv₀, ?_, ?_⟩
      · intro h; exact hxy₀ (h1.symm.trans h)
      · intro h; exact hxy₀i (h1.symm.trans h)
    · by_cases h2 : φ s = (φ u₀)⁻¹
      · refine ⟨v₀, hv₀, ?_, ?_⟩
        · intro h; exact hxy₀i (inv_eq_iff_eq_inv.mp (h2.symm.trans h))
        · intro h; exact hxy₀ (inv_injective (h2.symm.trans h))
      · exact ⟨u₀, hu₀, h1, h2⟩
  have hinv_ne : ∀ s ∈ S, φ s⁻¹ ≠ φ s := fun s hs heq ↦ by
    obtain ⟨w, hw, hsw, hswi⟩ := hsep_im s hs
    have hs_mem : φ s ∈ φ '' (S ∪ S⁻¹) := ⟨s, Or.inl hs, rfl⟩
    have hw_mem : φ w ∈ φ '' (S ∪ S⁻¹) := ⟨w, hw, rfl⟩
    have hws : φ w ≠ φ s := hsw.symm
    have hwsi : φ w ≠ (φ s)⁻¹ := fun h ↦ hswi (by rw [h, inv_inv])
    obtain ⟨β, hβ⟩ := semiShared_pair_signedPow hsep hφ hφ1 s⁻¹ w
    obtain ⟨δ, hδ⟩ := semiShared_pair_signedPow hsep hφ hφ1 s (s⁻¹ * w)
    rw [heq] at hβ
    rw [mul_inv_cancel_left, hβ] at hδ
    cases β <;> cases δ <;> simp only [signedPow_true, signedPow_false] at hδ
    · refine hd (φ w) hw_mem (φ s) hs_mem hws hwsi ?_
      rw [mul_inv_rev, inv_inv] at hδ
      have h1 := congrArg (fun u ↦ (φ s)⁻¹ * u * φ s) hδ
      simpa [mul_assoc] using h1
    · refine hb (φ s) hs_mem (φ w) hw_mem hsw hswi ?_
      have h1 : φ s * (φ s * (φ w)⁻¹) * φ w = φ w * φ w := by rw [← hδ]
      simpa [pow_two, mul_assoc] using h1
    · refine he (φ w) hw_mem (φ s) hs_mem hws hwsi ?_
      rw [mul_inv_rev] at hδ
      have h1 := congrArg (fun u ↦ (φ s)⁻¹ * u * φ s) hδ
      simpa [mul_assoc] using h1
    · refine ha (φ s) hs_mem ?_
      have h1 : φ s * φ s * φ w = 1 * φ w := by
        simpa [mul_assoc] using hδ.symm
      simpa [pow_two] using mul_right_cancel h1
  have hφ_inv : ∀ s ∈ S, φ s⁻¹ = (φ s)⁻¹ := fun s hs ↦ by
    rcases semiShared_mul_eq_mul_or_mul_inv hsep hφ hφ1 s s⁻¹ with hm | hi
    · rw [mul_inv_cancel, hφ1] at hm
      exact eq_inv_of_mul_eq_one_right hm.symm
    · rw [mul_inv_cancel, hφ1] at hi
      exact absurd (eq_of_mul_inv_eq_one hi.symm).symm (hinv_ne s hs)
  have hinvA : ∀ u ∈ φ '' (S ∪ S⁻¹), u⁻¹ ∈ φ '' (S ∪ S⁻¹) := by
    rintro u ⟨z, (hz | hz), rfl⟩
    · exact ⟨z⁻¹, Or.inr (by simpa using hz), hφ_inv z hz⟩
    · have hzS : z⁻¹ ∈ S := by simpa using hz
      have hz_eq : z⁻¹⁻¹ = z := inv_inv z
      refine ⟨z⁻¹, Or.inl hzS, ?_⟩
      have h1 := hφ_inv z⁻¹ hzS
      rw [hz_eq] at h1
      have h2 := congrArg Inv.inv h1
      simpa using h2.symm
  refine hom_of_mul_gen hS_cl hφ1 fun g s hs ↦ ?_
  obtain ⟨t, ht, hst, hsti⟩ := hsep_im s hs
  obtain ⟨α, hα⟩ := semiShared_pair_signedPow hsep hφ hφ1 g s
  obtain ⟨β, hβ⟩ := semiShared_pair_signedPow hsep hφ hφ1 (g * s) t
  obtain ⟨γ, hγ⟩ := semiShared_pair_signedPow hsep hφ hφ1 s t
  obtain ⟨δ, hδ⟩ := semiShared_pair_signedPow hsep hφ hφ1 g (s * t)
  have hleft : φ ((g * s) * t) = φ g * (signedPow (φ s) α * signedPow (φ t) β) := by
    rw [hβ, hα, mul_assoc]
  have hright : φ (g * (s * t)) = φ g * signedPow (φ s * signedPow (φ t) γ) δ := by
    rw [hδ, hγ]
  have hmul : signedPow (φ s) α * signedPow (φ t) β =
      signedPow (φ s * signedPow (φ t) γ) δ :=
    mul_left_cancel (hleft.symm.trans (by rw [mul_assoc, hright]))
  have hα_true := (table1_case_analysis hinvA ha hb hc hd he
    ⟨s, Or.inl hs, rfl⟩ ⟨t, ht, rfl⟩ hst hsti α β γ δ hmul).1
  subst hα_true
  simpa using hα

/-- Theorem 29(2) (`main.tex`, lines 1192–1206): under the
repaired Case (2) generating-set conditions, `G` and `H` are commensurable up to finite kernels. -/
theorem commensurableUpToFiniteKernels_of_semiShared_caseTwo {G H : Type u} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    {S : Set G} (hS : IsSemiSharedCommensurableGenSet φ S) :
    CommensurableUpToFiniteKernels G H := by
  obtain ⟨f, hf⟩ := hom_of_semiShared_caseTwo hsep hφ hφ1 hS
  rw [← hf] at hφ
  exact commensurableUpToFiniteKernels_of_semiShared_hom f hφ

end SemiSharedCommensurable

/-! ### Quotient Corollary (Corollary 30) -/

section SemiSharedQuotient

/-- Corollary 30 (`main.tex`, lines 1303–1316) for any group
homomorphism `f : G →* H` participating in an `𝔖_H`-semi-shared quasi-isometry pair: `f.ker` is
finite and `(G ⧸ f.ker) ≃* H`. -/
theorem quotientKerMulEquiv_of_semiShared_hom {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    (hconj : ∀ x y : H, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hcase : (∃ a b : H, a * b ≠ b * a) ∨ (∀ x : H, x * x = 1))
    {L C : ℝ} {φ' : H → G} (f : G →* H)
    (hf : IsSemiSharedQuasiIsometryPair 𝔖_H L C f φ') :
    Finite f.ker ∧ Nonempty ((G ⧸ f.ker) ≃* H) := by
  refine ⟨finite_ker_of_semiShared_hom f hf, ?_⟩
  have hopt : IsQuasiOptimal H 𝔖_H := isQuasiOptimal_of_hasOptimalSeparation hconj hsep hcase
  have hgenH : ∀ S ∈ 𝔖_H, Subgroup.closure S = ⊤ := (isQuasiOptimal_iff.mp hopt).choose
  have hcomp : ((f : G → H) ∘ φ') ∈ UQIsom H 𝔖_H :=
    mulLeft_mem_uQIsom_of_isSemiShared_comp hgenH hf
  obtain ⟨c, hc⟩ := (isQuasiOptimal_iff_forall_eq_mulLeft.mp hopt).2 ((f : G → H) ∘ φ') hcomp
  have hsurj : Function.Surjective f := fun h ↦ ⟨φ' (c⁻¹ * h), by
    change ((f : G → H) ∘ φ') (c⁻¹ * h) = h
    rw [hc]
    simp⟩
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective f hsurj⟩

/-- Corollary 30 combined with Theorem 29(1). -/
theorem quotientKerMulEquiv_of_semiShared_orderTwo {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    (hconj : ∀ x y : H, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hcase : (∃ a b : H, a * b ≠ b * a) ∨ (∀ x : H, x * x = 1))
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    (hord : ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, (φ s) ^ 2 = 1) :
    ∃ f : G →* H, (f : G → H) = φ ∧ Finite f.ker ∧ Nonempty ((G ⧸ f.ker) ≃* H) := by
  obtain ⟨f, rfl⟩ := hom_of_semiShared_orderTwo hsep hφ hφ1 hord
  exact ⟨f, rfl, quotientKerMulEquiv_of_semiShared_hom hsep hconj hcase f hφ⟩

/-- Corollary 30 combined with repaired Theorem 29(2). -/
theorem quotientKerMulEquiv_of_semiShared_caseTwo {G H : Type*} [Group G] [Group H]
    {𝔖_H : GeneratingFamily H} (hsep : HasOptimalSeparation H 𝔖_H)
    (hconj : ∀ x y : H, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hcase : (∃ a b : H, a * b ≠ b * a) ∨ (∀ x : H, x * x = 1))
    {L C : ℝ} {φ : G → H} {φ' : H → G}
    (hφ : IsSemiSharedQuasiIsometryPair 𝔖_H L C φ φ') (hφ1 : φ 1 = 1)
    {S : Set G} (hS : IsSemiSharedCommensurableGenSet φ S) :
    ∃ f : G →* H, (f : G → H) = φ ∧ Finite f.ker ∧ Nonempty ((G ⧸ f.ker) ≃* H) := by
  obtain ⟨f, rfl⟩ := hom_of_semiShared_caseTwo hsep hφ hφ1 hS
  exact ⟨f, rfl, quotientKerMulEquiv_of_semiShared_hom hsep hconj hcase f hφ⟩

end SemiSharedQuotient

/-! ### Semidirect Example (`ZSemiC4`) and Joint Non-Vacuous Witness -/

section Examples

private def zMod4Sign (t : ZMod 4) : Bool :=
  decide (t = 0 ∨ t = 2)

private lemma zMod4Sign_add (a b : ZMod 4) :
    zMod4Sign (a + b) = (zMod4Sign a == zMod4Sign b) := by
  revert a b; decide

private lemma zmod4_cases (t : ZMod 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  revert t; decide

/-- Action `Multiplicative (ZMod 4) →* MulAut (Multiplicative ℤ)` sending `0, 2` to `id` and
`1, 3` to inversion (`main.tex`, lines 1419–1428). -/
def zMod4InvAction : Multiplicative (ZMod 4) →* MulAut (Multiplicative ℤ) where
  toFun t := if t.toAdd = 0 ∨ t.toAdd = 2 then 1 else MulEquiv.inv (Multiplicative ℤ)
  map_one' := by simp
  map_mul' a b := by
    have hsign : ∀ u : ZMod 4, (u = 0 ∨ u = 2) ↔ zMod4Sign u = true := fun u ↦ by
      simp [zMod4Sign]
    simp only [toAdd_mul, hsign, zMod4Sign_add]
    cases zMod4Sign a.toAdd <;> cases zMod4Sign b.toAdd <;> ext x <;> simp

/-- Semidirect product `ℤ ⋊ C₄` with `zMod4InvAction` (`main.tex`, lines 1419–1428). -/
abbrev ZSemiC4 : Type :=
  SemidirectProduct (Multiplicative ℤ) (Multiplicative (ZMod 4)) zMod4InvAction

/-- First-coordinate projection `ZSemiC4 → Multiplicative ℤ` (`main.tex`, lines 1441–1442). -/
def zSemiC4Proj : ZSemiC4 → Multiplicative ℤ :=
  SemidirectProduct.left

/-- Subgroup inclusion `Multiplicative ℤ → ZSemiC4` (`main.tex`, lines 1443–1444). -/
def zSemiC4Incl : Multiplicative ℤ → ZSemiC4 :=
  SemidirectProduct.inl

private lemma wordLength_zMod4InvAction (S_H : Set (Multiplicative ℤ))
    (r : Multiplicative (ZMod 4)) (x : Multiplicative ℤ) :
    wordLength S_H (zMod4InvAction r x) = wordLength S_H x := by
  dsimp only [zMod4InvAction]
  change wordLength S_H ((if r.toAdd = 0 ∨ r.toAdd = 2 then 1
    else MulEquiv.inv (Multiplicative ℤ)) x) = wordLength S_H x
  split_ifs
  · rfl
  · exact wordLength_inv S_H x

/-- Positive semi-shared quasi-isometry claim for the final semidirect example (`main.tex`, lines
1446–1465): `(zSemiC4Proj, zSemiC4Incl)` is a `freeAbelianOptimalFamily`-semi-shared
`(1, 1)`-quasi-isometry pair. -/
theorem zSemiC4_isSemiSharedQuasiIsometryPair :
    IsSemiSharedQuasiIsometryPair freeAbelianOptimalFamily 1 1 zSemiC4Proj zSemiC4Incl := by
  have hsep := hasOptimalSeparation_freeAbelian
  refine isSemiSharedQuasiIsometryPair_iff.mpr
    ⟨(hasOptimalSeparation_iff.mp hsep).1, zero_le_one, zero_le_one, fun S_H hSHm ↦ ?_⟩
  obtain ⟨hSH, hSH_fin⟩ := (hasOptimalSeparation_iff.mp hsep).2.1 S_H hSHm
  let S_G : Set ZSemiC4 :=
    (zSemiC4Incl '' S_H) ∪ {SemidirectProduct.inr (.ofAdd 1), SemidirectProduct.inr (.ofAdd 2)}
  have hSG_fin : S_G.Finite := (hSH_fin.image zSemiC4Incl).union (by simp)
  have hSG : Subgroup.closure S_G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, t⟩ -
    have hinl : SemidirectProduct.inl x ∈ Subgroup.closure S_G := by
      have hx : x ∈ Subgroup.closure S_H := hSH ▸ Subgroup.mem_top x
      induction hx using Subgroup.closure_induction with
      | mem u hu =>
        exact Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)
      | one => exact Subgroup.one_mem _
      | mul a b _ _ iha ihb =>
        rw [map_mul]
        exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha =>
        rw [map_inv]
        exact Subgroup.inv_mem _ iha
    have hinr : SemidirectProduct.inr t ∈ Subgroup.closure S_G := by
      have ht : t = .ofAdd t.toAdd := by simp
      rw [ht]
      rcases zmod4_cases t.toAdd with hk | hk | hk | hk <;> rw [hk]
      · simp
      · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
      · exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
      · have h3 : (Multiplicative.ofAdd (3 : ZMod 4)) =
            (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ := by
          apply Multiplicative.toAdd.injective
          decide
        rw [h3, map_inv]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr (Or.inl rfl)))
    have hmul : (⟨x, t⟩ : ZSemiC4) = SemidirectProduct.inl x * SemidirectProduct.inr t := by
      ext <;> simp
    rw [hmul]
    exact Subgroup.mul_mem _ hinl hinr
  have hinr_len : ∀ r : Multiplicative (ZMod 4),
      wordLength S_G (SemidirectProduct.inr r) ≤ 1 := fun r ↦ by
    have hr : r = .ofAdd r.toAdd := by simp
    rw [hr]
    rcases zmod4_cases r.toAdd with hk | hk | hk | hk <;> rw [hk]
    · simp
    · exact wordLength_le_one_of_mem (Or.inr (Or.inl rfl))
    · exact wordLength_le_one_of_mem (Or.inr (Or.inr rfl))
    · have h3 : (Multiplicative.ofAdd (3 : ZMod 4)) =
          (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ := by
        apply Multiplicative.toAdd.injective
        decide
      rw [h3, map_inv, wordLength_inv]
      exact wordLength_le_one_of_mem (Or.inr (Or.inl rfl))
  have hlen_proj : ∀ q : ZSemiC4, wordLength S_H q.left ≤ wordLength S_G q := fun q ↦ by
    have hcl : q ∈ Submonoid.closure (symmUnit S_G) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hSG]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hq_len : wordLength S_G q = w.length := by rw [wordLength_def, hlen]
    rw [hq_len, ← hw.2]
    have hw_mem : ∀ x ∈ w, x ∈ symmUnit S_G := hw.1
    clear hw hcl hlen hq_len q
    induction w with
    | nil => simp
    | cons s w ih =>
      have ih' := ih fun x hx ↦ hw_mem x (List.mem_cons_of_mem s hx)
      rcases mem_symmUnit_iff.mp (hw_mem s List.mem_cons_self) with hs | hsi | rfl
      · rcases hs with ⟨a, ha, rfl⟩ | (rfl | rfl)
        · have hleft : ((zSemiC4Incl a * w.prod : ZSemiC4).left) = a * w.prod.left := by
            simp [zSemiC4Incl]
          rw [List.prod_cons, hleft]
          calc wordLength S_H (a * w.prod.left)
              ≤ wordLength S_H a + wordLength S_H w.prod.left := wordLength_mul_le hSH _ _
            _ ≤ 1 + w.length := Nat.add_le_add (wordLength_le_one_of_mem ha) ih'
            _ = (zSemiC4Incl a :: w).length := by simp [Nat.add_comm]
        · have hleft : ((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) *
              w.prod : ZSemiC4).left) =
              zMod4InvAction (.ofAdd 1) w.prod.left := by
            simp
          rw [List.prod_cons, hleft, wordLength_zMod4InvAction]
          exact ih'.trans (Nat.le_succ _)
        · have hleft : ((SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4)) *
              w.prod : ZSemiC4).left) =
              zMod4InvAction (.ofAdd 2) w.prod.left := by
            simp
          rw [List.prod_cons, hleft, wordLength_zMod4InvAction]
          exact ih'.trans (Nat.le_succ _)
      · rcases hsi with ⟨a, ha, hs_eq⟩ | (hs_eq | hs_eq)
        · have hs_val : s = zSemiC4Incl a⁻¹ := by
            rw [← inv_inv s, ← hs_eq]
            change (SemidirectProduct.inl a)⁻¹ = SemidirectProduct.inl a⁻¹
            exact (map_inv _ a).symm
          rw [List.prod_cons, hs_val]
          have hleft : ((zSemiC4Incl a⁻¹ * w.prod : ZSemiC4).left) = a⁻¹ * w.prod.left := by
            simp [zSemiC4Incl]
          rw [hleft]
          calc wordLength S_H (a⁻¹ * w.prod.left)
              ≤ wordLength S_H a⁻¹ + wordLength S_H w.prod.left := wordLength_mul_le hSH _ _
            _ ≤ 1 + w.length := by
                rw [wordLength_inv]
                exact Nat.add_le_add (wordLength_le_one_of_mem ha) ih'
            _ = (s :: w).length := by simp [Nat.add_comm]
        · have hs_val : s = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ := by
            rw [← inv_inv s, hs_eq, map_inv]
          rw [List.prod_cons, hs_val]
          have hleft : ((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ *
              w.prod : ZSemiC4).left) =
              zMod4InvAction ((.ofAdd (1 : ZMod 4))⁻¹) w.prod.left := by
            simp
          rw [hleft, wordLength_zMod4InvAction]
          exact ih'.trans (Nat.le_succ _)
        · have hs_val : s = SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4))⁻¹ := by
            rw [Set.mem_singleton_iff] at hs_eq
            rw [← inv_inv s, hs_eq, map_inv]
          rw [List.prod_cons, hs_val]
          have hleft : ((SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4))⁻¹ *
              w.prod : ZSemiC4).left) =
              zMod4InvAction ((.ofAdd (2 : ZMod 4))⁻¹) w.prod.left := by
            simp
          rw [hleft, wordLength_zMod4InvAction]
          exact ih'.trans (Nat.le_succ _)
      · simpa using ih'.trans (Nat.le_succ _)
  have hlen_incl : ∀ x : Multiplicative ℤ, wordLength S_G (zSemiC4Incl x) ≤ wordLength S_H x :=
    wordLength_map_le_of_image_subset hSH SemidirectProduct.inl Set.subset_union_left
  have hdist_bounds : ∀ p₁ p₂ : ZSemiC4,
      wordDist S_H (zSemiC4Proj p₁) (zSemiC4Proj p₂) ≤ wordDist S_G p₁ p₂ ∧
      wordDist S_G p₁ p₂ ≤ wordDist S_H (zSemiC4Proj p₁) (zSemiC4Proj p₂) + 1 := by
    intro p₁ p₂
    have hleft_eq : (p₁⁻¹ * p₂).left =
        zMod4InvAction p₁.right⁻¹ (p₁.left⁻¹ * p₂.left) := by
      simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, map_mul]
    have hH_eq : wordLength S_H (p₁⁻¹ * p₂).left =
        wordLength S_H (p₁.left⁻¹ * p₂.left) := by
      rw [hleft_eq, wordLength_zMod4InvAction]
    have hdecomp : p₁⁻¹ * p₂ =
        zSemiC4Incl (p₁⁻¹ * p₂).left * SemidirectProduct.inr (p₁⁻¹ * p₂).right := by
      ext <;> simp [zSemiC4Incl]
    refine ⟨?_, ?_⟩
    · rw [wordDist_def, wordDist_def]
      change (wordLength S_H (p₁.left⁻¹ * p₂.left) : ℝ) ≤ (wordLength S_G (p₁⁻¹ * p₂) : ℝ)
      rw [← hH_eq]
      exact Nat.cast_le.mpr (hlen_proj (p₁⁻¹ * p₂))
    · rw [wordDist_def, wordDist_def]
      have hnat : wordLength S_G (p₁⁻¹ * p₂) ≤ wordLength S_H (p₁.left⁻¹ * p₂.left) + 1 := by
        rw [hdecomp]
        calc wordLength S_G
              (zSemiC4Incl (p₁⁻¹ * p₂).left * SemidirectProduct.inr (p₁⁻¹ * p₂).right)
            ≤ wordLength S_G (zSemiC4Incl (p₁⁻¹ * p₂).left) +
                wordLength S_G (SemidirectProduct.inr (p₁⁻¹ * p₂).right) :=
              wordLength_mul_le hSG _ _
          _ ≤ wordLength S_H (p₁⁻¹ * p₂).left + 1 :=
              Nat.add_le_add (hlen_incl _) (hinr_len _)
          _ = wordLength S_H (p₁.left⁻¹ * p₂.left) + 1 := by rw [hH_eq]
      exact_mod_cast hnat
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  refine ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun y y' ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun y ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩⟩
  · simp only [dist_withWordDist, inv_one, one_mul]
    obtain ⟨h1, h2⟩ := hdist_bounds x.toGroup x'.toGroup
    exact ⟨by linarith, by linarith⟩
  · simp only [dist_withWordDist, inv_one, one_mul]
    have h1 := hlen_incl (y.toGroup⁻¹ * y'.toGroup)
    have h2 := hlen_proj ((zSemiC4Incl y.toGroup)⁻¹ * zSemiC4Incl y'.toGroup)
    have hmul : (zSemiC4Incl y.toGroup)⁻¹ * zSemiC4Incl y'.toGroup =
        zSemiC4Incl (y.toGroup⁻¹ * y'.toGroup) := by
      change (SemidirectProduct.inl y.toGroup)⁻¹ * SemidirectProduct.inl y'.toGroup =
        SemidirectProduct.inl (y.toGroup⁻¹ * y'.toGroup)
      rw [← map_inv, ← map_mul]
    have hleft : (zSemiC4Incl (y.toGroup⁻¹ * y'.toGroup)).left = y.toGroup⁻¹ * y'.toGroup := rfl
    rw [hmul, hleft] at h2
    rw [wordDist_def, wordDist_def, hmul]
    have h1' : (wordLength S_G (zSemiC4Incl (y.toGroup⁻¹ * y'.toGroup)) : ℝ) ≤
        (wordLength S_H (y.toGroup⁻¹ * y'.toGroup) : ℝ) := Nat.cast_le.mpr h1
    have h2' : (wordLength S_H (y.toGroup⁻¹ * y'.toGroup) : ℝ) ≤
        (wordLength S_G (zSemiC4Incl (y.toGroup⁻¹ * y'.toGroup)) : ℝ) := Nat.cast_le.mpr h2
    exact ⟨by linarith, by linarith⟩
  · have heq : zSemiC4Proj (zSemiC4Incl y.toGroup) = y.toGroup := rfl
    simp [heq]
  · simp only [Function.comp_apply, id_eq, dist_withWordDist, wordDist_def]
    have hrel : (zSemiC4Incl (zSemiC4Proj x.toGroup))⁻¹ * x.toGroup =
        SemidirectProduct.inr x.toGroup.right := by
      ext <;> simp [zSemiC4Incl, zSemiC4Proj]
    rw [hrel]
    exact Nat.cast_le_one.mpr (hinr_len _)

/-- Generating set `S` for the joint non-vacuous intended-domain witness of repaired Theorem
29(2) and Corollary 30 on
`FreeGroup (Fin 2) × Multiplicative (ZMod 2) → FreeGroup (Fin 2)`. -/
def witnessGenSet : Set (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  {(FreeGroup.of 0, 1), (FreeGroup.of 1, 1),
    (FreeGroup.of 0 * FreeGroup.of 1, Multiplicative.ofAdd 1)}

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

/-- The projection `(MonoidHom.fst, MonoidHom.inl)` between
`FreeGroup (Fin 2) × Multiplicative (ZMod 2)` and `FreeGroup (Fin 2)` is a
`freeGroupOptimalFamily (Fin 2)`-semi-shared `(1, 1)`-quasi-isometry pair. -/
theorem witness_isSemiSharedQuasiIsometryPair :
    IsSemiSharedQuasiIsometryPair (freeGroupOptimalFamily (Fin 2)) 1 1
      (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2)))
      (MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))) := by
  have hsep := hasOptimalSeparation_freeGroup (by decide : 2 ≤ Fintype.card (Fin 2))
  refine isSemiSharedQuasiIsometryPair_iff.mpr
    ⟨(hasOptimalSeparation_iff.mp hsep).1, zero_le_one, zero_le_one, fun S_H hSHm ↦ ?_⟩
  obtain ⟨hSH, hSH_fin⟩ := (hasOptimalSeparation_iff.mp hsep).2.1 S_H hSHm
  let φ := MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))
  let φ' := MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))
  let S_G : Set (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
    insert (1, Multiplicative.ofAdd 1) (φ' '' S_H)
  have hSG_fin : S_G.Finite := (hSH_fin.image φ').insert _
  have hSG : Subgroup.closure S_G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, t⟩ -
    have h1 : (x, (1 : Multiplicative (ZMod 2))) ∈ Subgroup.closure S_G := by
      have hx : x ∈ Subgroup.closure S_H := hSH ▸ Subgroup.mem_top x
      induction hx using Subgroup.closure_induction with
      | mem u hu => exact Subgroup.subset_closure (Or.inr ⟨u, hu, rfl⟩)
      | one => exact Subgroup.one_mem _
      | mul a b _ _ iha ihb => exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha =>
        rw [show (a⁻¹, (1 : Multiplicative (ZMod 2))) = (a, 1)⁻¹ by ext <;> simp]
        exact Subgroup.inv_mem _ iha
    have h2 : ((1 : FreeGroup (Fin 2)), t) ∈ Subgroup.closure S_G := by
      rw [show t = .ofAdd t.toAdd by simp]
      rcases zmod2_cases t.toAdd with hk | hk <;> rw [hk]
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Or.inl rfl)
    have hmul : (x, t) = (x, (1 : Multiplicative (ZMod 2))) * ((1 : FreeGroup (Fin 2)), t) := by
      ext <;> simp
    rw [hmul]
    exact Subgroup.mul_mem _ h1 h2
  have ht_len : ∀ t : Multiplicative (ZMod 2),
      wordLength S_G ((1 : FreeGroup (Fin 2)), t) ≤ 1 := fun t ↦ by
    rw [show t = .ofAdd t.toAdd by simp]
    rcases zmod2_cases t.toAdd with hk | hk <;> rw [hk]
    · change wordLength S_G 1 ≤ 1; simp
    · exact wordLength_le_one_of_mem (Or.inl rfl)
  have hsymm_ins : symmUnit (insert (1 : FreeGroup (Fin 2)) S_H) = symmUnit S_H := by
    ext x
    simp only [mem_symmUnit_iff, Set.mem_insert_iff, inv_eq_one]
    tauto
  have hlen_proj : ∀ p : FreeGroup (Fin 2) × Multiplicative (ZMod 2),
      wordLength S_H (φ p) ≤ wordLength S_G p := fun p ↦ by
    have hsub : φ '' S_G ⊆ insert (1 : FreeGroup (Fin 2)) S_H := by
      rintro _ ⟨q, rfl | ⟨s, hs, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr hs
    have hle := wordLength_map_le_of_image_subset hSG φ hsub p
    rwa [wordLength_def, hsymm_ins, ← wordLength_def] at hle
  have hlen_incl : ∀ x : FreeGroup (Fin 2), wordLength S_G (φ' x) ≤ wordLength S_H x :=
    wordLength_map_le_of_image_subset hSH φ' (fun _ hx ↦ Or.inr hx)
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  refine ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun y y' ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun y ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩⟩
  · simp only [dist_withWordDist, inv_one, one_mul, wordDist_def]
    have hlo : (wordLength S_H (φ (x.toGroup⁻¹ * x'.toGroup)) : ℝ) ≤
        (wordLength S_G (x.toGroup⁻¹ * x'.toGroup) : ℝ) :=
      Nat.cast_le.mpr (hlen_proj _)
    have hhi_nat : wordLength S_G (x.toGroup⁻¹ * x'.toGroup) ≤
        wordLength S_H (φ (x.toGroup⁻¹ * x'.toGroup)) + 1 := by
      let g : FreeGroup (Fin 2) × Multiplicative (ZMod 2) := x.toGroup⁻¹ * x'.toGroup
      have hdecomp : g = φ' (φ g) * ((1 : FreeGroup (Fin 2)), g.2) := by
        ext <;> simp [φ, φ']
      calc wordLength S_G g
          = wordLength S_G (φ' (φ g) * ((1 : FreeGroup (Fin 2)), g.2)) :=
            congrArg (wordLength S_G) hdecomp
        _ ≤ wordLength S_G (φ' (φ g)) + wordLength S_G ((1 : FreeGroup (Fin 2)), g.2) :=
            wordLength_mul_le hSG _ _
        _ ≤ wordLength S_H (φ g) + 1 := Nat.add_le_add (hlen_incl _) (ht_len _)
    have hhi : (wordLength S_G (x.toGroup⁻¹ * x'.toGroup) : ℝ) ≤
        (wordLength S_H (φ (x.toGroup⁻¹ * x'.toGroup)) : ℝ) + 1 := by exact_mod_cast hhi_nat
    rw [← (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))).map_inv,
      ← (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))).map_mul]
    exact ⟨by linarith, by linarith⟩
  · simp only [dist_withWordDist, inv_one, one_mul, wordDist_def]
    have hmul : (φ' y.toGroup)⁻¹ * φ' y'.toGroup = φ' (y.toGroup⁻¹ * y'.toGroup) := by
      rw [← map_inv, ← map_mul]
    rw [hmul]
    have h1 : (wordLength S_G (φ' (y.toGroup⁻¹ * y'.toGroup)) : ℝ) ≤
        (wordLength S_H (y.toGroup⁻¹ * y'.toGroup) : ℝ) := Nat.cast_le.mpr (hlen_incl _)
    have h2 : (wordLength S_H (y.toGroup⁻¹ * y'.toGroup) : ℝ) ≤
        (wordLength S_G (φ' (y.toGroup⁻¹ * y'.toGroup)) : ℝ) := by
      have hp := hlen_proj (φ' (y.toGroup⁻¹ * y'.toGroup))
      have hff : φ (φ' (y.toGroup⁻¹ * y'.toGroup)) = y.toGroup⁻¹ * y'.toGroup := rfl
      rw [hff] at hp
      exact Nat.cast_le.mpr hp
    exact ⟨by linarith, by linarith⟩
  · simp
  · simp only [Function.comp_apply, id_eq, dist_withWordDist, wordDist_def]
    have hrel : (φ' (φ x.toGroup))⁻¹ * x.toGroup =
        ((1 : FreeGroup (Fin 2)), x.toGroup.2) := by
      ext <;> simp [φ, φ']
    rw [hrel]
    exact Nat.cast_le_one.mpr (ht_len _)

private def witnessU : Fin 3 → FreeGroup (Fin 2) :=
  ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]

private def witnessVec (i : Fin 3) (b : Bool) : ℤ × ℤ :=
  let v : ℤ × ℤ := if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)
  if b then v else -v

private def witnessPerm (i : Fin 3) (b : Bool) : Equiv.Perm (Fin 3) :=
  let p : Equiv.Perm (Fin 3) :=
    if i = 0 then Equiv.swap 0 1 else if i = 1 then Equiv.swap 1 2
    else Equiv.swap 0 1 * Equiv.swap 1 2
  if b then p else p⁻¹

private def witnessPi1 : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i ↦
    if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)

private def witnessPi2 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

private lemma witnessPi1_signedPow (i : Fin 3) (b : Bool) :
    (witnessPi1 (signedPow (witnessU i) b)).toAdd = witnessVec i b := by
  fin_cases i <;> cases b <;>
    simp [witnessPi1, witnessU, witnessVec, signedPow, FreeGroup.lift_apply_of,
      map_mul, map_inv, toAdd_mul, toAdd_inv]

private lemma witnessPi2_signedPow (i : Fin 3) (b : Bool) :
    witnessPi2 (signedPow (witnessU i) b) = witnessPerm i b := by
  fin_cases i <;> cases b <;>
    simp [witnessPi2, witnessU, witnessPerm, signedPow, FreeGroup.lift_apply_of,
      map_mul, map_inv]

private lemma witness_vec_check_a :
    ∀ (i : Fin 3) (b : Bool), witnessVec i b + witnessVec i b ≠ 0 := by
  decide

private lemma witness_vec_check_b : ∀ (i j : Fin 3) (b₁ b₂ : Bool),
    i ≠ j → witnessVec i b₁ + witnessVec i b₁ ≠ witnessVec j b₂ + witnessVec j b₂ := by
  decide

private lemma witness_vec_check_c : ∀ (i j : Fin 3) (b₁ b₂ : Bool),
    i ≠ j →
      (witnessVec i b₁ + witnessVec j b₂) + (witnessVec i b₁ + witnessVec j b₂) ≠ 0 := by
  decide

private lemma witness_vec_check_e :
    ∀ (i : Fin 3) (b : Bool), witnessVec i b ≠ -witnessVec i b := by
  decide

private lemma witness_vec_check_sep :
    ∀ (i j : Fin 3) (b₁ b₂ : Bool), i ≠ j → witnessVec i b₁ ≠ witnessVec j b₂ := by
  decide

private lemma witness_perm_check_d : ∀ (i j : Fin 3) (b₁ b₂ : Bool),
    i ≠ j →
      (witnessPerm j b₂)⁻¹ * witnessPerm i b₁ * witnessPerm j b₂ ≠ witnessPerm i b₁ := by
  decide

/-- The generating set `witnessGenSet` satisfies `IsSemiSharedCommensurableGenSet` with respect to
the projection `MonoidHom.fst`. -/
theorem witness_isSemiSharedCommensurableGenSet :
    IsSemiSharedCommensurableGenSet
      (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))) witnessGenSet := by
  let φ := MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))
  have hmem_rep : ∀ x ∈ φ '' (witnessGenSet ∪ witnessGenSet⁻¹),
      ∃ (i : Fin 3) (b : Bool), x = signedPow (witnessU i) b := by
    rintro x ⟨⟨g, t⟩, hg | hg, rfl⟩
    · simp only [witnessGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with h | h | h
      · exact ⟨0, true, by simp [φ, witnessU, h]⟩
      · exact ⟨1, true, by simp [φ, witnessU, h]⟩
      · exact ⟨2, true, by simp [φ, witnessU, h]⟩
    · simp only [Set.mem_inv, witnessGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with h | h | h
      · have hg0 : g = (FreeGroup.of 0)⁻¹ := by
          have hfst := congrArg
            (fun p : FreeGroup (Fin 2) × Multiplicative (ZMod 2) ↦ p.1⁻¹) h
          simpa using hfst
        exact ⟨0, false, by simp [φ, witnessU, hg0]⟩
      · have hg1 : g = (FreeGroup.of 1)⁻¹ := by
          have hfst := congrArg
            (fun p : FreeGroup (Fin 2) × Multiplicative (ZMod 2) ↦ p.1⁻¹) h
          simpa using hfst
        exact ⟨1, false, by simp [φ, witnessU, hg1]⟩
      · have hg2 : g = (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ := by
          have hfst := congrArg
            (fun p : FreeGroup (Fin 2) × Multiplicative (ZMod 2) ↦ p.1⁻¹) h
          simpa using hfst
        exact ⟨2, false, by simp [φ, witnessU, hg2]⟩
  have hij_of_ne : ∀ {i j : Fin 3} {b₁ b₂ : Bool},
      signedPow (witnessU i) b₁ ≠ signedPow (witnessU j) b₂ →
      signedPow (witnessU i) b₁ ≠ (signedPow (witnessU j) b₂)⁻¹ → i ≠ j := by
    intro i j b₁ b₂ h1 h2 hij
    subst hij
    cases b₁ <;> cases b₂
    · exact h1 rfl
    · exact h2 (by simp [signedPow])
    · exact h2 (by simp [signedPow])
    · exact h1 rfl
  refine isSemiSharedCommensurableGenSet_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨x, t⟩ -
    have h0 : (FreeGroup.of (0 : Fin 2), (1 : Multiplicative (ZMod 2))) ∈
        Subgroup.closure witnessGenSet :=
      Subgroup.subset_closure (Or.inl rfl)
    have h1 : (FreeGroup.of (1 : Fin 2), (1 : Multiplicative (ZMod 2))) ∈
        Subgroup.closure witnessGenSet :=
      Subgroup.subset_closure (Or.inr (Or.inl rfl))
    have h2 : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1, Multiplicative.ofAdd (1 : ZMod 2)) ∈
        Subgroup.closure witnessGenSet :=
      Subgroup.subset_closure (Or.inr (Or.inr rfl))
    have hx_mem : (x, (1 : Multiplicative (ZMod 2))) ∈ Subgroup.closure witnessGenSet := by
      induction x using FreeGroup.induction_on with
      | one => exact Subgroup.one_mem _
      | of i =>
        fin_cases i
        · exact h0
        · exact h1
      | inv_of i =>
        fin_cases i
        · simpa using Subgroup.inv_mem _ h0
        · simpa using Subgroup.inv_mem _ h1
      | mul a b ha hb => simpa using Subgroup.mul_mem _ ha hb
    have ht_mem : ((1 : FreeGroup (Fin 2)), Multiplicative.ofAdd (1 : ZMod 2)) ∈
        Subgroup.closure witnessGenSet := by
      have heq : ((FreeGroup.of 1, (1 : Multiplicative (ZMod 2)))⁻¹ *
            (FreeGroup.of 0, (1 : Multiplicative (ZMod 2)))⁻¹ *
            (FreeGroup.of 0 * FreeGroup.of 1, Multiplicative.ofAdd (1 : ZMod 2))) =
          ((1 : FreeGroup (Fin 2)), Multiplicative.ofAdd (1 : ZMod 2)) := by
        ext <;> simp [mul_assoc]
      rw [← heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h1)
        (Subgroup.inv_mem _ h0)) h2
    have ht_any : ((1 : FreeGroup (Fin 2)), t) ∈ Subgroup.closure witnessGenSet := by
      rw [show t = .ofAdd t.toAdd by simp]
      rcases zmod2_cases t.toAdd with hk | hk <;> rw [hk]
      · exact Subgroup.one_mem _
      · exact ht_mem
    have hmul : (x, t) = (x, (1 : Multiplicative (ZMod 2))) * ((1 : FreeGroup (Fin 2)), t) := by
      ext <;> simp
    rw [hmul]
    exact Subgroup.mul_mem _ hx_mem ht_any
  · intro x hx hsq
    obtain ⟨i, b, rfl⟩ := hmem_rep x hx
    have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) hsq
    simp only [pow_two, map_mul, toAdd_mul, map_one, toAdd_one, witnessPi1_signedPow] at hpi
    exact witness_vec_check_a i b hpi
  · intro x hx y hy hxy hxyi hsq
    obtain ⟨i, b₁, rfl⟩ := hmem_rep x hx
    obtain ⟨j, b₂, rfl⟩ := hmem_rep y hy
    have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) hsq
    simp only [pow_two, map_mul, toAdd_mul, witnessPi1_signedPow] at hpi
    exact witness_vec_check_b i j b₁ b₂ (hij_of_ne hxy hxyi) hpi
  · intro x hx y hy hxy hxyi hsq
    obtain ⟨i, b₁, rfl⟩ := hmem_rep x hx
    obtain ⟨j, b₂, rfl⟩ := hmem_rep y hy
    have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) hsq
    simp only [pow_two, map_mul, toAdd_mul, map_one, toAdd_one, witnessPi1_signedPow] at hpi
    exact witness_vec_check_c i j b₁ b₂ (hij_of_ne hxy hxyi) hpi
  · intro x hx y hy hxy hxyi hconj
    obtain ⟨i, b₁, rfl⟩ := hmem_rep x hx
    obtain ⟨j, b₂, rfl⟩ := hmem_rep y hy
    have hpi := congrArg witnessPi2 hconj
    simp only [map_mul, map_inv, witnessPi2_signedPow] at hpi
    exact witness_perm_check_d i j b₁ b₂ (hij_of_ne hxy hxyi) hpi
  · intro x hx y hy _ _ hconj
    obtain ⟨i, b₁, rfl⟩ := hmem_rep x hx
    obtain ⟨j, b₂, rfl⟩ := hmem_rep y hy
    have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) hconj
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, witnessPi1_signedPow] at hpi
    have hpi' : witnessVec i b₁ = -witnessVec i b₁ := by
      calc witnessVec i b₁
          = -witnessVec j b₂ + witnessVec i b₁ + witnessVec j b₂ := by abel
        _ = -witnessVec i b₁ := hpi
    exact witness_vec_check_e i b₁ hpi'
  · refine ⟨witnessU 0, ⟨(FreeGroup.of 0, 1), Or.inl (Or.inl rfl), rfl⟩,
      witnessU 1, ⟨(FreeGroup.of 1, 1), Or.inl (Or.inr (Or.inl rfl)), rfl⟩, ?_⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) h
      change (witnessPi1 (signedPow (witnessU 0) true)).toAdd =
        (witnessPi1 (signedPow (witnessU 1) true)).toAdd at hpi
      rw [witnessPi1_signedPow, witnessPi1_signedPow] at hpi
      exact witness_vec_check_sep 0 1 true true (by decide) hpi
    · have hpi := congrArg (fun z ↦ (witnessPi1 z).toAdd) h
      change (witnessPi1 (signedPow (witnessU 0) true)).toAdd =
        (witnessPi1 (signedPow (witnessU 1) false)).toAdd at hpi
      rw [witnessPi1_signedPow, witnessPi1_signedPow] at hpi
      exact witness_vec_check_sep 0 1 true false (by decide) hpi

/-- Instantiation of repaired Theorem 29(2) on the non-vacuous
witness `(FreeGroup (Fin 2) × Multiplicative (ZMod 2), FreeGroup (Fin 2))`. -/
theorem witness_commensurableUpToFiniteKernels :
    CommensurableUpToFiniteKernels (FreeGroup (Fin 2) × Multiplicative (ZMod 2))
      (FreeGroup (Fin 2)) :=
  commensurableUpToFiniteKernels_of_semiShared_caseTwo
    (hasOptimalSeparation_freeGroup (by decide : 2 ≤ Fintype.card (Fin 2)))
    witness_isSemiSharedQuasiIsometryPair
    (map_one (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))))
    witness_isSemiSharedCommensurableGenSet

/-- Instantiation of Corollary 30 via repaired Theorem 29(2) on the non-vacuous witness
`(FreeGroup (Fin 2) × Multiplicative (ZMod 2), FreeGroup (Fin 2))`. -/
theorem witness_quotientKerMulEquiv :
    ∃ f : (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) →* FreeGroup (Fin 2),
      (f : _ → _) = MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2)) ∧
        Finite f.ker ∧
        Nonempty (((FreeGroup (Fin 2) × Multiplicative (ZMod 2)) ⧸ f.ker) ≃*
          FreeGroup (Fin 2)) :=
  quotientKerMulEquiv_of_semiShared_caseTwo
    (hasOptimalSeparation_freeGroup (by decide : 2 ≤ Fintype.card (Fin 2)))
    freeGroup_conj_inv_eq_self
    (Or.inl ⟨FreeGroup.of 0, FreeGroup.of 1,
      fun h ↦ absurd (FreeGroup.eq_of_commute_of_of h) (by decide)⟩)
    witness_isSemiSharedQuasiIsometryPair
    (map_one (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))))
    witness_isSemiSharedCommensurableGenSet

end Examples

end Papers.arxiv_1005_5569

end

