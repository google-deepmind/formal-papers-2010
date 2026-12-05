module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongduo Wang and Dejun Wu, "When an S-closed submodule is a direct summand", arXiv:1005.0132 (v1),
https://arxiv.org/abs/1005.0132v1. Original paper copyright (c) 2010 Yongduo Wang and Dejun Wu,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.Module.RelativeOjective
public import Papers.arxiv_1005_0132.Preliminaries

/-!
# Direct Sums of CLS-Modules and Extending Modules

This module formalizes Section 3 (Lemma 3.1 through Corollary 3.14) of Wang–Wu
(`arXiv:1005.0132v1`) on direct sums of `CLS`-modules and extending (`CS`) modules, together with
unconditional proofs of the cited prerequisites on Goldie-extending direct sums under relative
ejectivity (Akalan–Birkenmeier–Tercan) and relative injectivity between Goldie-torsion and
nonsingular summands (Harmanci–Smith; Mohamed–Müller; Tercan). Concrete counterexamples (such as
Example 3.15) are formalized in `Examples.lean`.

Both internal (`IsCompl` / `DirectSum.IsInternal`) and external (`Prod` / `DirectSum`) formulations
are provided for direct-sum results.

## Main declarations

- `isGoldieExtending_prod_of_isRelEjective`, `isGoldieExtending_of_isCompl_of_isRelEjective`
- `isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top`,
  `isRelativelyInjective_secondSingularSubmodule_of_isExtending_prod`,
  `isRelativelyInjective_secondSingularSubmodule_of_isExtending_of_isCompl`
- `exists_isCompl_of_isRelOjective_of_isSClosed`,
  `exists_isCompl_prod_of_isRelOjective_of_isSClosed`
- `isCLS_of_isCompl_of_isRelativelyOjective`, `isCLS_prod_of_isRelativelyOjective`
- `isCLS_dfinsupp_iff_of_pairwise_isRelativelyInjective`,
  `isCLS_of_isInternal_iff_of_pairwise_isRelativelyInjective`
- `isRelEjective_of_isCompl`, `isRelEjective_fst_of_prod`
- `isCLS_of_isCompl_of_isRelEjective`, `isCLS_prod_of_isRelEjective`
- `isCLS_of_isCompl_of_isRelativelyInjective`, `isCLS_prod_of_isRelativelyInjective`
- `isCLS_dfinsupp_of_lt_isRelEjective`, `isCLS_of_isInternal_of_lt_isRelEjective`
- `isCLS_iff_of_isCompl_of_injective`, `isCLS_prod_iff_of_injective`,
  `isCLS_of_isCompl_of_isSemisimpleModule`, `isCLS_prod_of_isSemisimpleModule`
- `isCLS_iff_exists_isCompl_secondSingularSubmodule`
- `isExtending_of_isCompl_of_isNonsingular_of_isRelEjective`,
  `isExtending_prod_of_isNonsingular_of_isRelEjective`
- `isExtending_of_isCompl_of_isNonsingular_right`, `isExtending_prod_of_isNonsingular_right`
- `isExtending_of_isCompl_of_isNonsingular_right_of_isRelativelyInjective`,
  `isExtending_prod_of_isNonsingular_right_of_isRelativelyInjective`
- `isExtending_iff_secondSingularSubmodule_of_isCompl`,
  `isExtending_prod_iff_secondSingularSubmodule`
- `isExtending_iff_secondSingularSubmodule_of_isCompl_of_isRelativelyInjective`,
  `isExtending_prod_iff_secondSingularSubmodule_of_isRelativelyInjective`

## Source correspondence

- Cited prerequisites proved unconditionally:
  - Akalan–Birkenmeier–Tercan Theorem 3.1:
    `isGoldieExtending_prod_of_isRelEjective`, `isGoldieExtending_of_isCompl_of_isRelEjective`.
  - Harmanci–Smith / Mohamed–Müller Theorem 1 / Tercan Goldie-torsion relative injectivity:
    `isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top`,
    `isRelativelyInjective_secondSingularSubmodule_of_isExtending_prod`,
    `isRelativelyInjective_secondSingularSubmodule_of_isExtending_of_isCompl`.
- `main.tex` (`arXiv:1005.0132v1`), Section 3
  (`Direct sums of CLS modules`):
  - Lemma 3.1 (`main.tex` lines 268–291, with typographical `D` in line 271 stated as `X` matching
    line 290): `exists_isCompl_of_isRelOjective_of_isSClosed`,
    `exists_isCompl_prod_of_isRelOjective_of_isSClosed`.
  - Theorem 3.2 (`main.tex` lines 293–311): `isCLS_of_isCompl_of_isRelativelyOjective`,
    `isCLS_prod_of_isRelativelyOjective`.
  - Corollary 3.3 (`main.tex` lines 313–318):
    `isCLS_dfinsupp_iff_of_pairwise_isRelativelyInjective`,
    `isCLS_of_isInternal_iff_of_pairwise_isRelativelyInjective`.
  - Lemma 3.4 (`main.tex` lines 325–328): `isRelEjective_of_isCompl`,
    `isRelEjective_fst_of_prod`.
  - Theorem 3.5 (`main.tex` lines 345–366): `isCLS_of_isCompl_of_isRelEjective`,
    `isCLS_prod_of_isRelEjective`.
  - Corollary 3.6 (`main.tex` lines 368–371): `isCLS_of_isCompl_of_isRelativelyInjective`,
    `isCLS_prod_of_isRelativelyInjective`.
  - Corollary 3.7 (`main.tex` lines 373–381): `isCLS_dfinsupp_of_lt_isRelEjective`,
    `isCLS_of_isInternal_of_lt_isRelEjective`.
  - Corollary 3.8 (`main.tex` lines 383–391): `isCLS_iff_of_isCompl_of_injective`,
    `isCLS_prod_iff_of_injective`, `isCLS_of_isCompl_of_isSemisimpleModule`,
    `isCLS_prod_of_isSemisimpleModule`.
  - Corollary 3.9 (`main.tex` lines 393–403):
    `isCLS_iff_exists_isCompl_secondSingularSubmodule`.
  - Corollary 3.10 (`main.tex` lines 405–412):
    `isExtending_of_isCompl_of_isNonsingular_of_isRelEjective`,
    `isExtending_prod_of_isNonsingular_of_isRelEjective`.
  - Corollary 3.11 (`main.tex` lines 414–422):
    `isExtending_of_isCompl_of_isNonsingular_right`,
    `isExtending_prod_of_isNonsingular_right`.
  - Corollary 3.12 (`main.tex` lines 424–428):
    `isExtending_of_isCompl_of_isNonsingular_right_of_isRelativelyInjective`,
    `isExtending_prod_of_isNonsingular_right_of_isRelativelyInjective`.
  - Corollary 3.13 (`main.tex` lines 430–444):
    `isExtending_iff_secondSingularSubmodule_of_isCompl`,
    `isExtending_prod_iff_secondSingularSubmodule`.
  - Corollary 3.14 (`main.tex` lines 446–451):
    `isExtending_iff_secondSingularSubmodule_of_isCompl_of_isRelativelyInjective`,
    `isExtending_prod_iff_secondSingularSubmodule_of_isRelativelyInjective`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_1005_0132

/-! ### Private direct-sum and submodule-lattice helpers -/

section Helpers
variable {R M M₁ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

private lemma isCompl_range_inl_inr :
    IsCompl (LinearMap.range (LinearMap.inl R M₁ M₂))
      (LinearMap.range (LinearMap.inr R M₁ M₂)) :=
  ⟨Submodule.disjoint_def.mpr fun _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
    have h0 : (x₁, (0 : M₂)) = (0, x₂) := hx₁.trans hx₂.symm
    have hx1 : x₁ = 0 := (Prod.mk.inj h0).1
    rw [← hx₁, hx1, LinearMap.inl_apply, Prod.mk_zero_zero],
  codisjoint_iff_le_sup.mpr fun ⟨x₁, x₂⟩ _ ↦
    Submodule.mem_sup.mpr ⟨(x₁, 0), ⟨x₁, rfl⟩, (0, x₂), ⟨x₂, rfl⟩,
      Prod.ext (add_zero x₁) (zero_add x₂)⟩⟩

private noncomputable def equivOfIsComplLeft {A B C : Submodule R M}
    (hAB : IsCompl A B) (hAC : IsCompl A C) : C ≃ₗ[R] B where
  toFun c := B.projectionOnto A hAB.symm c.1
  map_add' c₁ c₂ := map_add (B.projectionOnto A hAB.symm) c₁.1 c₂.1
  map_smul' r c := map_smul (B.projectionOnto A hAB.symm) r c.1
  invFun b := C.projectionOnto A hAC.symm b.1
  left_inv c := by
    have heq : (B.projectionOnto A hAB.symm c.1 : M) + A.projection B hAB c.1 = c.1 :=
      Submodule.projection_add_projection_eq_self hAB.symm c.1
    have ha : A.projection B hAB c.1 ∈ A := Submodule.projection_apply_mem hAB c.1
    calc C.projectionOnto A hAC.symm (B.projectionOnto A hAB.symm c.1 : M)
        = C.projectionOnto A hAC.symm (c.1 - A.projection B hAB c.1) := by
          rw [eq_sub_of_add_eq heq]
      _ = c - 0 := by
          rw [map_sub, Submodule.projectionOnto_apply_left hAC.symm c,
            Submodule.projectionOnto_apply_of_mem_right hAC.symm ha]
      _ = c := sub_zero c
  right_inv b := by
    have heq : (C.projectionOnto A hAC.symm b.1 : M) + A.projection C hAC b.1 = b.1 :=
      Submodule.projection_add_projection_eq_self hAC.symm b.1
    have ha : A.projection C hAC b.1 ∈ A := Submodule.projection_apply_mem hAC b.1
    calc B.projectionOnto A hAB.symm (C.projectionOnto A hAC.symm b.1 : M)
        = B.projectionOnto A hAB.symm (b.1 - A.projection C hAC b.1) := by
          rw [eq_sub_of_add_eq heq]
      _ = b - 0 := by
          rw [map_sub, Submodule.projectionOnto_apply_left hAB.symm b,
            Submodule.projectionOnto_apply_of_mem_right hAB.symm ha]
      _ = b := sub_zero b

private lemma isCompl_sup_sup_of_isCompl {P₁ P₂ A₁ B₁ A₂ B₂ : Submodule R M}
    (hP : IsCompl P₁ P₂) (hP₁ : A₁ ⊔ B₁ = P₁) (hd₁ : Disjoint A₁ B₁)
    (hP₂ : A₂ ⊔ B₂ = P₂) (hd₂ : Disjoint A₂ B₂) :
    IsCompl (A₁ ⊔ A₂) (B₁ ⊔ B₂) ∧ Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ := by
  have hA₁ : A₁ ≤ P₁ := le_sup_left.trans hP₁.le
  have hB₁ : B₁ ≤ P₁ := le_sup_right.trans hP₁.le
  have hA₂ : A₂ ≤ P₂ := le_sup_left.trans hP₂.le
  have hB₂ : B₂ ≤ P₂ := le_sup_right.trans hP₂.le
  refine ⟨⟨Submodule.disjoint_def.mpr fun z hzA hzB ↦ ?_,
    codisjoint_iff.mpr (by rw [sup_sup_sup_comm, hP₁, hP₂, hP.sup_eq_top])⟩,
    hP.disjoint.mono hA₁ hA₂, hP.disjoint.mono hB₁ hB₂⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp hzA
  obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := Submodule.mem_sup.mp hzB
  have hdiff : a₁ - b₁ = b₂ - a₂ :=
    sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm b₁ b₂))
  have hab₁ : a₁ - b₁ = 0 := Submodule.disjoint_def.mp hP.disjoint _
    (sub_mem (hA₁ ha₁) (hB₁ hb₁)) (hdiff ▸ sub_mem (hB₂ hb₂) (hA₂ ha₂))
  have hab₂ : b₂ - a₂ = 0 := hdiff.symm.trans hab₁
  have ha₁0 : a₁ = 0 := Submodule.disjoint_def.mp hd₁ a₁ ha₁ ((sub_eq_zero.mp hab₁).symm ▸ hb₁)
  have ha₂0 : a₂ = 0 := Submodule.disjoint_def.mp hd₂ a₂ ha₂ ((sub_eq_zero.mp hab₂) ▸ hb₂)
  rw [ha₁0, ha₂0, add_zero]

private lemma isNonsingular_of_isCompl_isSClosed {Y A' : Submodule R M}
    (hY : Y.IsSClosed) (hYA' : IsCompl Y A') : Module.IsNonsingular R A' := by
  have hinj : Function.Injective (Y.mkQ ∘ₗ A'.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨a, ha⟩ hker
    have haY : a ∈ Y := (Submodule.Quotient.mk_eq_zero Y).mp hker
    exact Subtype.ext (Submodule.disjoint_def.mp hYA'.disjoint a haY ha)
  exact Module.IsNonsingular.of_injective hinj (Submodule.isSClosed_iff.mp hY)

private lemma isNonsingular_prod (h₁ : Module.IsNonsingular R M₁)
    (h₂ : Module.IsNonsingular R M₂) : Module.IsNonsingular R (M₁ × M₂) := by
  rw [Module.isNonsingular_iff, Module.singularSubmodule_prod,
    (Module.isNonsingular_iff R M₁).mp h₁, (Module.isNonsingular_iff R M₂).mp h₂]
  ext ⟨x₁, x₂⟩
  simp [Prod.ext_iff]

private lemma isCLS_of_subsingleton [Subsingleton M] : Module.IsCLS R M :=
  Module.isCLS_iff.mpr fun N _ ↦ ⟨⊥, Subsingleton.elim N ⊤ ▸ isCompl_top_bot⟩

private noncomputable def dfinsuppFinSuccEquiv {n : ℕ}
    (N : Fin (n + 1) → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    (⨁ i : Fin (n + 1), N i) ≃ₗ[R] N 0 × (⨁ i : Fin n, N i.succ) := by
  classical
  let e₀ := DFinsupp.linearEquivFunOnFintype (R := R) (M := N)
  let e₁ := DFinsupp.linearEquivFunOnFintype (R := R) (M := fun i : Fin n ↦ N i.succ)
  exact
    { toFun f := (e₀ f 0, e₁.symm fun i ↦ e₀ f i.succ)
      invFun p := e₀.symm (Fin.cases p.1 fun i ↦ e₁ p.2 i)
      left_inv f := e₀.injective (funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i)
      right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (e₁.injective (funext fun i ↦ by simp))
      map_add' f g := Prod.ext rfl (e₁.injective (funext fun i ↦ by simp))
      map_smul' r f := Prod.ext rfl (e₁.injective (funext fun i ↦ by simp)) }

end Helpers

/-! ### 1. Cited external prerequisites: Goldie-extending sums and Goldie-torsion injectivity -/

section PrerequisitesGoldieExtending
variable {R M M₁ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

private lemma exists_summand_le_of_isGoldieExtending {P Y : Submodule R M}
    [Module.IsGoldieExtending R P] (hYP : Y ≤ P) :
    ∃ D' C' : Submodule R M,
      D' ⊔ C' = P ∧ Disjoint D' C' ∧
        TauCeti.IsEssential ((Y ⊓ D').comap Y.subtype) ∧
        TauCeti.IsEssential ((Y ⊓ D').comap D'.subtype) := by
  obtain ⟨D₀, C₀, hDC₀, hessY₀, hessD₀⟩ :=
    Module.IsGoldieExtending.exists_isCompl_and_isEssential_inf (Y.comap P.subtype)
  let D' : Submodule R M := D₀.map P.subtype
  let C' : Submodule R M := C₀.map P.subtype
  have hsup : D' ⊔ C' = P := by
    rw [← Submodule.map_sup, hDC₀.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hdisj : Disjoint D' C' :=
    Submodule.disjoint_def.mpr fun _ ⟨x, hxD, hx_eq⟩ ⟨y, hyC, hy_eq⟩ ↦ by
      have hxy : x = y := P.injective_subtype (hx_eq.trans hy_eq.symm)
      rw [← hx_eq, Submodule.disjoint_def.mp hDC₀.disjoint x hxD (hxy ▸ hyC), map_zero]
  refine ⟨D', C', hsup, hdisj,
    TauCeti.isEssential_comap_subtype_iff.mpr fun y hyY hy0 ↦ ?_,
    TauCeti.isEssential_comap_subtype_iff.mpr ?_⟩
  · obtain ⟨r, ⟨hrY, hrD₀⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessY₀
      ⟨y, hYP hyY⟩ hyY (fun h ↦ hy0 (congrArg Subtype.val h))
    exact ⟨r, ⟨hrY, ⟨r • y, P.smul_mem r (hYP hyY)⟩, hrD₀, rfl⟩,
      fun h ↦ hr0 (Subtype.ext h)⟩
  · rintro _ ⟨d, hdD₀, rfl⟩ hd0
    obtain ⟨r, ⟨hrY, hrD₀⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessD₀
      d hdD₀ (fun h ↦ hd0 (by rw [h, map_zero]))
    exact ⟨r, ⟨hrY, r • d, hrD₀, map_smul P.subtype r d⟩,
      fun h ↦ hr0 (P.injective_subtype (by simpa using h))⟩

/-- If `M₁` and `M₂` are Goldie-extending left `R`-modules and `M₁` is `M₂`-ejective, then
`M₁ × M₂` is Goldie-extending. -/
theorem isGoldieExtending_prod_of_isRelEjective [Module.IsGoldieExtending R M₁]
    [Module.IsGoldieExtending R M₂] (h : Module.IsRelEjective R M₁ M₂) :
    Module.IsGoldieExtending R (M₁ × M₂) := by
  rw [Module.isGoldieExtending_iff]
  intro X
  let I₁ : Submodule R (M₁ × M₂) := LinearMap.range (LinearMap.inl R M₁ M₂)
  let I₂ : Submodule R (M₁ × M₂) := LinearMap.range (LinearMap.inr R M₁ M₂)
  let X₁ : Submodule R (M₁ × M₂) := X ⊓ I₁
  obtain ⟨K₀, hK₀_max⟩ := Submodule.exists_maximal_disjoint (X₁.comap X.subtype)
  let K : Submodule R (M₁ × M₂) := K₀.map X.subtype
  have hKX : K ≤ X := Submodule.map_subtype_le X K₀
  have hKI₁ : Disjoint K I₁ :=
    Submodule.disjoint_def.mpr fun _ ⟨⟨x, hxX⟩, hxK₀, hx_eq⟩ hxI₁ ↦ by
      subst hx_eq
      exact congrArg Subtype.val (Submodule.disjoint_def.mp hK₀_max.prop ⟨x, hxX⟩ ⟨hxX, hxI₁⟩ hxK₀)
  have hess_X₁K : TauCeti.IsEssential ((X₁ ⊔ K).comap X.subtype) := by
    have heq : (X₁ ⊔ K).comap X.subtype = X₁.comap X.subtype ⊔ K₀ := by
      ext ⟨x, hxX⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_sup]
      exact ⟨fun ⟨u, huX₁, _, ⟨y, hyK₀, rfl⟩, hux⟩ ↦
          ⟨⟨u, huX₁.1⟩, huX₁, y, hyK₀, Subtype.ext hux⟩,
        fun ⟨⟨u, _⟩, huX₁, y, hyK₀, hux⟩ ↦
          ⟨u, huX₁, y, ⟨y, hyK₀, rfl⟩, congrArg Subtype.val hux⟩⟩
    exact heq ▸ Submodule.isEssential_sup_of_maximal_disjoint hK₀_max
  obtain ⟨M₃, hI₁M₃, hess_KM₃⟩ := Module.isRelEjective_iff.mp h K hKI₁
  let e₁ : M₁ ≃ₗ[R] I₁ := LinearEquiv.ofInjective (LinearMap.inl R M₁ M₂) LinearMap.inl_injective
  let e₂ : M₂ ≃ₗ[R] I₂ := LinearEquiv.ofInjective (LinearMap.inr R M₁ M₂) LinearMap.inr_injective
  let e₃ : M₃ ≃ₗ[R] M₂ := (equivOfIsComplLeft isCompl_range_inl_inr hI₁M₃).trans e₂.symm
  have : Module.IsGoldieExtending R I₁ := Module.IsGoldieExtending.of_linearEquiv e₁
  have : Module.IsGoldieExtending R M₃ := Module.IsGoldieExtending.of_linearEquiv e₃.symm
  obtain ⟨D₁, C₁, hDC₁_sup, hDC₁_disj, hess_X₁, hess_D₁⟩ :=
    exists_summand_le_of_isGoldieExtending (inf_le_right : X₁ ≤ I₁)
  obtain ⟨D₃, C₃, hDC₃_sup, hDC₃_disj, hess_KM₃_D₃, hess_D₃⟩ :=
    exists_summand_le_of_isGoldieExtending (inf_le_right : K ⊓ M₃ ≤ M₃)
  have ⟨hDC_compl, hD₁D₃_disj, _⟩ :=
    isCompl_sup_sup_of_isCompl hI₁M₃ hDC₁_sup hDC₁_disj hDC₃_sup hDC₃_disj
  let W : Submodule R (M₁ × M₂) := (X₁ ⊓ D₁) ⊔ ((K ⊓ M₃) ⊓ D₃)
  have hW_le : W ≤ X ⊓ (D₁ ⊔ D₃) :=
    sup_le (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans le_sup_left))
      (le_inf ((inf_le_left.trans inf_le_left).trans hKX) (inf_le_right.trans le_sup_right))
  have hess_K : TauCeti.IsEssential (((K ⊓ M₃) ⊓ D₃).comap K.subtype) :=
    TauCeti.isEssential_comap_subtype_trans hess_KM₃_D₃ hess_KM₃
  have hess_W_X₁K : TauCeti.IsEssential (W.comap (X₁ ⊔ K).subtype) :=
    Submodule.isEssential_sup_of_disjoint (hKI₁.symm.mono_left inf_le_right) hess_X₁ hess_K
  exact ⟨D₁ ⊔ D₃, C₁ ⊔ C₃, hDC_compl,
    (TauCeti.isEssential_comap_subtype_trans hess_W_X₁K hess_X₁K).mono
      (Submodule.comap_mono hW_le),
    (Submodule.isEssential_sup_of_disjoint hD₁D₃_disj hess_D₁ hess_D₃).mono
      (Submodule.comap_mono hW_le)⟩

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are Goldie-extending,
and `M₁` is `M₂`-ejective, then `M` is Goldie-extending. -/
theorem isGoldieExtending_of_isCompl_of_isRelEjective {M₁ M₂ : Submodule R M}
    (hM : IsCompl M₁ M₂) [Module.IsGoldieExtending R M₁] [Module.IsGoldieExtending R M₂]
    (h : Module.IsRelEjective R M₁ M₂) : Module.IsGoldieExtending R M :=
  have : Module.IsGoldieExtending R (M₁ × M₂) := isGoldieExtending_prod_of_isRelEjective h
  Module.IsGoldieExtending.of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM)

end PrerequisitesGoldieExtending

section PrerequisitesGoldieTorsion
variable {R M N L A B : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Every nonsingular left `R`-module `N` is `L`-injective with respect to any Goldie-torsion
left `R`-module `L` (`Module.secondSingularSubmodule R L = ⊤`). -/
theorem isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top
    (hN : Module.IsNonsingular R N) (hL : Module.secondSingularSubmodule R L = ⊤) :
    Module.IsRelativelyInjective R N L := by
  rw [Module.isRelativelyInjective_iff]
  intro K g
  have hK : Module.secondSingularSubmodule R K = ⊤ := by
    rw [← LinearMap.comap_secondSingularSubmodule_of_injective K.injective_subtype, hL,
      Submodule.comap_top]
  rw [LinearMap.eq_zero_of_secondSingularSubmodule_eq_top_of_isNonsingular hK hN g]
  exact ⟨0, LinearMap.zero_comp K.subtype⟩

/-- If `A × B` is an extending left `R`-module, `A` is Goldie-torsion
(`Module.secondSingularSubmodule R A = ⊤`), and `B` is nonsingular, then `A` is `B`-injective. -/
theorem isRelativelyInjective_secondSingularSubmodule_of_isExtending_prod
    [Module.IsExtending R (A × B)] (hA : Module.secondSingularSubmodule R A = ⊤)
    (hB : Module.IsNonsingular R B) : Module.IsRelativelyInjective R A B := by
  rw [Module.isRelativelyInjective_iff]
  intro K f
  let G : Submodule R (A × B) := LinearMap.range (f.prod K.subtype)
  obtain ⟨D, C, hDC, hGD, hessGD⟩ := Module.IsExtending.exists_isCompl_and_isEssential G
  let IA : Submodule R (A × B) := LinearMap.range (LinearMap.inl R A B)
  have hIA_eq : IA = Module.secondSingularSubmodule R (A × B) := by
    rw [Module.secondSingularSubmodule_prod, hA, Module.secondSingularSubmodule_eq_bot_iff.mpr hB]
    ext ⟨a, b⟩
    simp only [IA, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq, Submodule.mem_prod,
      Submodule.mem_top, Submodule.mem_bot, true_and]
    exact ⟨fun ⟨_, _, hb⟩ ↦ hb.symm, fun hb ↦ ⟨a, rfl, hb.symm⟩⟩
  have hD_disj : Disjoint D IA :=
    Submodule.disjoint_def.mpr fun _ hxD ⟨a, ha⟩ ↦ by
      subst ha
      by_contra ha0
      obtain ⟨r, ⟨k, hk⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessGD (a, 0) hxD ha0
      have hk0 : k = 0 := Subtype.ext ((Prod.mk.inj hk).2.trans (smul_zero r))
      rw [hk0, map_zero] at hk
      exact hr0 hk.symm
  have hIA_le_C : IA ≤ C := by
    have hsup := Module.secondSingularSubmodule_eq_sup_of_isCompl hDC
    rw [← hIA_eq, hD_disj.eq_bot, bot_sup_eq] at hsup
    exact hsup.le.trans inf_le_left
  refine ⟨(LinearMap.fst R A B) ∘ₗ (D.projection C hDC) ∘ₗ (LinearMap.inr R A B),
    LinearMap.ext fun k ↦ ?_⟩
  have huD : (f k, (k : B)) ∈ D := hGD ⟨k, rfl⟩
  have hvC : (f k, (0 : B)) ∈ C := hIA_le_C ⟨f k, rfl⟩
  have hdecomp : LinearMap.inr R A B (K.subtype k) = (f k, (k : B)) - (f k, 0) := by
    ext <;> simp
  change (D.projection C hDC (LinearMap.inr R A B (K.subtype k))).1 = f k
  rw [hdecomp, map_sub, Submodule.projection_apply_of_mem_left hDC huD,
    Submodule.projection_apply_of_mem_right hDC hvC, sub_zero]

/-- Internal direct-sum form: if `M` is an extending left `R`-module and `M'` is a direct-sum
complement of `Module.secondSingularSubmodule R M` in `M`, then
`Module.secondSingularSubmodule R M` is `M'`-injective. -/
theorem isRelativelyInjective_secondSingularSubmodule_of_isExtending_of_isCompl
    [Module.IsExtending R M] {M' : Submodule R M}
    (hM' : IsCompl (Module.secondSingularSubmodule R M) M') :
    Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M) M' := by
  let Z := Module.secondSingularSubmodule R M
  have : Module.IsExtending R (Z × M') :=
    Module.IsExtending.of_linearEquiv (Z.prodEquivOfIsCompl M' hM').symm
  exact isRelativelyInjective_secondSingularSubmodule_of_isExtending_prod
    Module.secondSingularSubmodule_self
    (isNonsingular_of_isCompl_isSClosed Module.isSClosed_secondSingularSubmodule hM')

end PrerequisitesGoldieTorsion

/-! ### 2. Ojective direct sums of CLS-modules -/

section OjectiveCLS
variable {R M A B M₁ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- If `IsCompl A B` in `M`, `B` is `A`-ojective, and `A` is a `CLS`-module, then every
`S`-closed submodule `X` of `M` disjoint from `B` admits submodules `A' ≤ A` and `B' ≤ B` with
`IsCompl X (A' ⊔ B')` and `Disjoint A' B'`. -/
theorem exists_isCompl_of_isRelOjective_of_isSClosed {A B : Submodule R M} (hAB : IsCompl A B)
    (hBA : Module.IsRelOjective R B A) [Module.IsCLS R A] {X : Submodule R M}
    (hX : X.IsSClosed) (hXB : Disjoint X B) :
    ∃ A' ≤ A, ∃ B' ≤ B, IsCompl X (A' ⊔ B') ∧ Disjoint A' B' := by
  obtain ⟨A₁₀, hA₁₀⟩ := Module.IsCLS.exists_isCompl_of_isSClosed (X.comap A.subtype)
    (hX.comap A.subtype)
  have hA₁₀_cls : Module.IsCLS R A₁₀ := isCLS_of_isCompl hA₁₀.symm
  have hA₁₀_ext : Module.IsExtending R A₁₀ :=
    (isExtending_iff_isCLS_of_isNonsingular
      (isNonsingular_of_isCompl_isSClosed (hX.comap A.subtype) hA₁₀)).mpr hA₁₀_cls
  let XA : Submodule R M := X ⊓ A
  let A₁ : Submodule R M := A₁₀.map A.subtype
  have hXA_map : (X.comap A.subtype).map A.subtype = XA := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hA_sup : XA ⊔ A₁ = A := by
    rw [← hXA_map, ← Submodule.map_sup, hA₁₀.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]
  have hXA_A₁_disj : Disjoint XA A₁ := by
    rw [← hXA_map]
    exact Submodule.disjoint_def.mpr fun _ ⟨x, hx₁, hx_eq⟩ ⟨y, hy₂, hy_eq⟩ ↦ by
      have hxy : x = y := A.injective_subtype (hx_eq.trans hy_eq.symm)
      rw [← hx_eq, Submodule.disjoint_def.mp hA₁₀.disjoint x hx₁ (hxy ▸ hy₂), map_zero]
  let W : Submodule R M := A₁ ⊔ B
  have hXAW_compl : IsCompl XA W := by
    have ⟨hc, _, _⟩ := isCompl_sup_sup_of_isCompl hAB hA_sup hXA_A₁_disj
      (bot_sup_eq B) disjoint_bot_left
    rwa [sup_bot_eq] at hc
  have hA₁_le_A : A₁ ≤ A := Submodule.map_subtype_le A A₁₀
  have hW_compl : IsCompl (A₁.comap W.subtype) (B.comap W.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ hxA₁ hxB ↦
        Subtype.ext (Submodule.disjoint_def.mp hAB.disjoint x (hA₁_le_A hxA₁) hxB),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hxW⟩ _ ↦ ?_)⟩
    obtain ⟨a₁, ha₁, b, hb, rfl⟩ := Submodule.mem_sup.mp hxW
    exact Submodule.mem_sup.mpr ⟨⟨a₁, Submodule.mem_sup_left ha₁⟩, ha₁,
      ⟨b, Submodule.mem_sup_right hb⟩, hb, rfl⟩
  let eA₁ : A₁₀ ≃ₗ[R] A₁.comap W.subtype :=
    (A₁₀.equivMapOfInjective A.subtype A.injective_subtype).trans
      (Submodule.comapSubtypeEquivOfLe (le_sup_left : A₁ ≤ W)).symm
  let eB : B ≃ₗ[R] B.comap W.subtype :=
    (Submodule.comapSubtypeEquivOfLe (le_sup_right : B ≤ W)).symm
  have : Module.IsExtending R (A₁.comap W.subtype) := Module.IsExtending.of_linearEquiv eA₁
  have hBA₁' : Module.IsRelOjective R (B.comap W.subtype) (A₁.comap W.subtype) :=
    (eB.isRelOjective_congr eA₁).mp (hBA.of_isCompl_right hA₁₀.symm)
  have hXW_disj : Disjoint (X.comap W.subtype) (B.comap W.subtype) :=
    Submodule.disjoint_def.mpr fun ⟨x, _⟩ hxX hxB ↦
      Subtype.ext (Submodule.disjoint_def.mp hXB x hxX hxB)
  obtain ⟨A₀, hA₀, B₀, hB₀, hcompl_W, _⟩ :=
    hBA₁'.exists_isCompl_of_isClosedSubmodule hW_compl (hX.comap W.subtype).isClosedSubmodule
      hXW_disj
  let A' : Submodule R M := A₀.map W.subtype
  let B' : Submodule R M := B₀.map W.subtype
  have hA'_le : A' ≤ A := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hA₁_le_A (hA₀ hw)
  have hB'_le : B' ≤ B := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hB₀ hw
  refine ⟨A', hA'_le, B', hB'_le,
    ⟨Submodule.disjoint_def.mpr fun z hzX hzAB ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩,
    hAB.disjoint.mono hA'_le hB'_le⟩
  · rw [← Submodule.map_sup] at hzAB
    obtain ⟨w, hwAB, rfl⟩ := hzAB
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hcompl_W.disjoint w hzX hwAB)
  · obtain ⟨u, huXA, w, hwW, rfl⟩ :=
      Submodule.mem_sup.mp (hXAW_compl.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨⟨x, _⟩, hxX, v, hvAB, hxv⟩ :=
      Submodule.mem_sup.mp (hcompl_W.sup_eq_top ▸ Submodule.mem_top : (⟨w, hwW⟩ : W) ∈ _)
    have hw_eq : x + (v : M) = w := congrArg Subtype.val hxv
    rw [← hw_eq, ← add_assoc, ← Submodule.map_sup]
    exact Submodule.add_mem_sup (add_mem huXA.1 hxX) ⟨v, hvAB, rfl⟩

/-- External direct-sum form: if `B` is `A`-ojective and `A` is a `CLS`-module, then every
`S`-closed submodule `X` of `A × B` disjoint from `LinearMap.range (LinearMap.inr R A B)` admits
`A' ≤ LinearMap.range (LinearMap.inl R A B)` and `B' ≤ LinearMap.range (LinearMap.inr R A B)` with
`IsCompl X (A' ⊔ B')` and `Disjoint A' B'`. -/
theorem exists_isCompl_prod_of_isRelOjective_of_isSClosed (hBA : Module.IsRelOjective R B A)
    [Module.IsCLS R A] {X : Submodule R (A × B)} (hX : X.IsSClosed)
    (hXB : Disjoint X (LinearMap.range (LinearMap.inr R A B))) :
    ∃ A' ≤ LinearMap.range (LinearMap.inl R A B),
      ∃ B' ≤ LinearMap.range (LinearMap.inr R A B),
        IsCompl X (A' ⊔ B') ∧ Disjoint A' B' := by
  let eA : A ≃ₗ[R] LinearMap.range (LinearMap.inl R A B) :=
    LinearEquiv.ofInjective (LinearMap.inl R A B) LinearMap.inl_injective
  let eB : B ≃ₗ[R] LinearMap.range (LinearMap.inr R A B) :=
    LinearEquiv.ofInjective (LinearMap.inr R A B) LinearMap.inr_injective
  have : Module.IsCLS R (LinearMap.range (LinearMap.inl R A B)) := Module.IsCLS.of_linearEquiv eA
  exact exists_isCompl_of_isRelOjective_of_isSClosed isCompl_range_inl_inr
    ((eB.isRelOjective_congr eA).mp hBA) hX hXB

private lemma isCLS_prod_of_summand_cls [Module.IsCLS R M₁] [Module.IsCLS R M₂]
    (hsum : ∀ (K₁ M₁' : Submodule R M₁) (K₂ M₂' : Submodule R M₂),
      IsCompl K₁ M₁' → IsCompl K₂ M₂' →
        Module.IsExtending R M₁' → Module.IsExtending R M₂' → Module.IsCLS R (M₁' × M₂')) :
    Module.IsCLS R (M₁ × M₂) := by
  rw [Module.isCLS_iff]
  intro X hX
  let K₁ : Submodule R M₁ := X.comap (LinearMap.inl R M₁ M₂)
  let K₂ : Submodule R M₂ := X.comap (LinearMap.inr R M₁ M₂)
  obtain ⟨M₁', hM₁'⟩ := Module.IsCLS.exists_isCompl_of_isSClosed K₁
    (hX.comap (LinearMap.inl R M₁ M₂))
  obtain ⟨M₂', hM₂'⟩ := Module.IsCLS.exists_isCompl_of_isSClosed K₂
    (hX.comap (LinearMap.inr R M₁ M₂))
  have hM₁'_cls : Module.IsCLS R M₁' := isCLS_of_isCompl hM₁'.symm
  have hM₂'_cls : Module.IsCLS R M₂' := isCLS_of_isCompl hM₂'.symm
  have hM₁'_ext : Module.IsExtending R M₁' :=
    (isExtending_iff_isCLS_of_isNonsingular
      (isNonsingular_of_isCompl_isSClosed (hX.comap (LinearMap.inl R M₁ M₂)) hM₁')).mpr hM₁'_cls
  have hM₂'_ext : Module.IsExtending R M₂' :=
    (isExtending_iff_isCLS_of_isNonsingular
      (isNonsingular_of_isCompl_isSClosed (hX.comap (LinearMap.inr R M₁ M₂)) hM₂')).mpr hM₂'_cls
  have hprod_cls : Module.IsCLS R (M₁' × M₂') := hsum K₁ M₁' K₂ M₂' hM₁' hM₂' hM₁'_ext hM₂'_ext
  let j : (M₁' × M₂') →ₗ[R] (M₁ × M₂) := M₁'.subtype.prodMap M₂'.subtype
  obtain ⟨C₀, hC₀⟩ := hprod_cls.exists_isCompl_of_isSClosed (X.comap j) (hX.comap j)
  refine ⟨C₀.map j, Submodule.disjoint_def.mpr fun _ hxX ⟨w, hwC₀, hwx⟩ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨m₁, m₂⟩ _ ↦ ?_)⟩
  · subst hwx
    rw [Submodule.disjoint_def.mp hC₀.disjoint w hxX hwC₀, map_zero]
  · obtain ⟨k₁, hk₁, m₁', hm₁', rfl⟩ :=
      Submodule.mem_sup.mp (hM₁'.sup_eq_top ▸ Submodule.mem_top : m₁ ∈ _)
    obtain ⟨k₂, hk₂, m₂', hm₂', rfl⟩ :=
      Submodule.mem_sup.mp (hM₂'.sup_eq_top ▸ Submodule.mem_top : m₂ ∈ _)
    obtain ⟨u, huX, c, hcC₀, huc⟩ := Submodule.mem_sup.mp
      (hC₀.sup_eq_top ▸ Submodule.mem_top : ((⟨m₁', hm₁'⟩, ⟨m₂', hm₂'⟩) : M₁' × M₂') ∈ _)
    have hj_eq : j u + j c = (m₁', m₂') := by rw [← map_add, huc]; rfl
    have hkX : (k₁, k₂) ∈ X := by
      have hk10 : (k₁, (0 : M₂)) ∈ X := hk₁
      have hk02 : ((0 : M₁), k₂) ∈ X := hk₂
      simpa using add_mem hk10 hk02
    have hsum_eq : ((k₁, k₂) + j u) + j c = (k₁ + m₁', k₂ + m₂') := by
      rw [add_assoc, hj_eq]
      exact Prod.ext rfl rfl
    rw [← hsum_eq]
    exact Submodule.add_mem_sup (add_mem hkX huX) ⟨c, hcC₀, rfl⟩

/-- If `M₁` and `M₂` are `CLS`-modules that are relatively ojective, then `M₁ × M₂` is a
`CLS`-module. -/
theorem isCLS_prod_of_isRelativelyOjective [Module.IsCLS R M₁] [Module.IsCLS R M₂]
    (hrel : Module.IsRelativelyOjective R M₁ M₂) : Module.IsCLS R (M₁ × M₂) :=
  isCLS_prod_of_summand_cls fun _ M₁' _ M₂' h₁ h₂ _ _ ↦ by
    have : Module.IsExtending R (M₁' × M₂') :=
      (hrel.of_isCompl h₁.symm h₂.symm).isExtending_prod
    exact inferInstance

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are `CLS`-modules,
and `M₁` and `M₂` are relatively ojective, then `M` is a `CLS`-module. -/
theorem isCLS_of_isCompl_of_isRelativelyOjective {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.IsCLS R M₁] [Module.IsCLS R M₂] (hrel : Module.IsRelativelyOjective R M₁ M₂) :
    Module.IsCLS R M :=
  have : Module.IsCLS R (M₁ × M₂) := isCLS_prod_of_isRelativelyOjective hrel
  Module.IsCLS.of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM)

private lemma isRelativelyInjective_dfinsupp_left {n : ℕ}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i : Fin n, Module.IsRelativelyInjective R (N i) M) :
    Module.IsRelativelyInjective R (⨁ i : Fin n, N i) M := by
  induction n with
  | zero => exact Module.isRelativelyInjective_subsingleton_left
  | succ n ih =>
    exact (dfinsuppFinSuccEquiv (R := R) N).symm.isRelativelyInjective_left_iff.mp
      (Module.isRelativelyInjective_prod_left_iff.mpr ⟨h 0, ih fun i ↦ h i.succ⟩)

/-- A finite external direct sum `⨁ i : Fin n, M i` of pairwise relatively injective left
`R`-modules is a `CLS`-module if and only if each summand `M i` is a `CLS`-module. -/
theorem isCLS_dfinsupp_iff_of_pairwise_isRelativelyInjective {n : ℕ}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i j : Fin n, i ≠ j → Module.IsRelativelyInjective R (N i) (N j)) :
    Module.IsCLS R (⨁ i : Fin n, N i) ↔ ∀ i : Fin n, Module.IsCLS R (N i) := by
  induction n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ isCLS_of_subsingleton⟩
  | succ n ih =>
    let e := dfinsuppFinSuccEquiv (R := R) N
    have ih' := ih (N := fun j : Fin n ↦ N j.succ) fun i j hij ↦
      h i.succ j.succ (Fin.succ_inj.ne.mpr hij)
    refine ⟨fun hsum ↦ ?_, fun hall ↦ ?_⟩
    · have hprod : Module.IsCLS R (N 0 × (⨁ j : Fin n, N j.succ)) :=
        Module.IsCLS.of_linearEquiv e
      exact Fin.forall_fin_succ.mpr ⟨isCLS_fst_of_prod (M₂ := ⨁ j : Fin n, N j.succ),
        ih'.mp (isCLS_snd_of_prod (M₁ := N 0))⟩
    · have : Module.IsCLS R (N 0) := hall 0
      have : Module.IsCLS R (⨁ j : Fin n, N j.succ) := ih'.mpr fun j ↦ hall j.succ
      have hinj_lr : Module.IsRelativelyInjective R (N 0) (⨁ j : Fin n, N j.succ) :=
        Module.isRelativelyInjective_dfinsupp_right_iff.mpr fun j ↦
          h 0 j.succ (Fin.succ_ne_zero j).symm
      have hinj_rl : Module.IsRelativelyInjective R (⨁ j : Fin n, N j.succ) (N 0) :=
        isRelativelyInjective_dfinsupp_left fun j ↦ h j.succ 0 (Fin.succ_ne_zero j)
      have : Module.IsCLS R (N 0 × (⨁ j : Fin n, N j.succ)) :=
        isCLS_prod_of_isRelativelyOjective ⟨hinj_lr.isRelOjective, hinj_rl.isRelOjective⟩
      exact Module.IsCLS.of_linearEquiv e.symm

/-- Internal direct-sum form: if `DirectSum.IsInternal S` decomposes `M` as a finite internal
direct sum of pairwise relatively injective submodules `S i`, then `M` is a `CLS`-module if and
only if each `S i` is a `CLS`-module. -/
theorem isCLS_of_isInternal_iff_of_pairwise_isRelativelyInjective {n : ℕ}
    {S : Fin n → Submodule R M} (hS : DirectSum.IsInternal S)
    (h : ∀ i j : Fin n, i ≠ j → Module.IsRelativelyInjective R (S i) (S j)) :
    Module.IsCLS R M ↔ ∀ i : Fin n, Module.IsCLS R (S i) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS).symm.isCLS_iff.trans
    (isCLS_dfinsupp_iff_of_pairwise_isRelativelyInjective h)

end OjectiveCLS

/-! ### 3. Ejective and injective direct sums of CLS-modules -/

section EjectiveCLS
variable {R M A B A₁ A₂ B₁ B₂ M₁ M₂ : Type*} [Ring R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- If `A` is `B`-ejective, `IsCompl P₁ P₂` in `A`, and `IsCompl Q₁ Q₂` in `B`, then `P₁` is
`Q₁`-ejective. -/
theorem isRelEjective_of_isCompl {P₁ P₂ : Submodule R A} {Q₁ Q₂ : Submodule R B}
    (hA : IsCompl P₁ P₂) (hB : IsCompl Q₁ Q₂) (h : Module.IsRelEjective R A B) :
    Module.IsRelEjective R P₁ Q₁ :=
  h.of_isCompl hA hB

/-- External direct-sum form: if `A₁ × A₂` is `(B₁ × B₂)`-ejective, then `A₁` is `B₁`-ejective. -/
theorem isRelEjective_fst_of_prod (h : Module.IsRelEjective R (A₁ × A₂) (B₁ × B₂)) :
    Module.IsRelEjective R A₁ B₁ := by
  let eA₁ : A₁ ≃ₗ[R] LinearMap.range (LinearMap.inl R A₁ A₂) :=
    LinearEquiv.ofInjective (LinearMap.inl R A₁ A₂) LinearMap.inl_injective
  let eB₁ : B₁ ≃ₗ[R] LinearMap.range (LinearMap.inl R B₁ B₂) :=
    LinearEquiv.ofInjective (LinearMap.inl R B₁ B₂) LinearMap.inl_injective
  exact (eA₁.isRelEjective_congr eB₁).mpr
    (isRelEjective_of_isCompl isCompl_range_inl_inr isCompl_range_inl_inr h)

/-- If `M₁` and `M₂` are `CLS`-modules and `M₁` is `M₂`-ejective, then `M₁ × M₂` is a
`CLS`-module. -/
theorem isCLS_prod_of_isRelEjective [Module.IsCLS R M₁] [Module.IsCLS R M₂]
    (h : Module.IsRelEjective R M₁ M₂) : Module.IsCLS R (M₁ × M₂) :=
  isCLS_prod_of_summand_cls fun _ M₁' _ M₂' h₁ h₂ _ _ ↦ by
    have : Module.IsGoldieExtending R (M₁' × M₂') :=
      isGoldieExtending_prod_of_isRelEjective (isRelEjective_of_isCompl h₁.symm h₂.symm h)
    exact inferInstance

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are `CLS`-modules,
and `M₁` is `M₂`-ejective, then `M` is a `CLS`-module. -/
theorem isCLS_of_isCompl_of_isRelEjective {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.IsCLS R M₁] [Module.IsCLS R M₂] (h : Module.IsRelEjective R M₁ M₂) :
    Module.IsCLS R M :=
  have : Module.IsCLS R (M₁ × M₂) := isCLS_prod_of_isRelEjective h
  Module.IsCLS.of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM)

/-- If `M₁` and `M₂` are `CLS`-modules and `M₁` is `M₂`-injective, then `M₁ × M₂` is a
`CLS`-module. -/
theorem isCLS_prod_of_isRelativelyInjective [Module.IsCLS R M₁] [Module.IsCLS R M₂]
    (h : Module.IsRelativelyInjective R M₁ M₂) : Module.IsCLS R (M₁ × M₂) :=
  isCLS_prod_of_isRelEjective h.isRelEjective

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are `CLS`-modules,
and `M₁` is `M₂`-injective, then `M` is a `CLS`-module. -/
theorem isCLS_of_isCompl_of_isRelativelyInjective {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.IsCLS R M₁] [Module.IsCLS R M₂] (h : Module.IsRelativelyInjective R M₁ M₂) :
    Module.IsCLS R M :=
  isCLS_of_isCompl_of_isRelEjective hM h.isRelEjective

/-- If `N : Fin n → Type*` is a finite family of `CLS`-modules such that `N i` is `N j`-ejective
whenever `i < j`, then `⨁ i : Fin n, N i` is a `CLS`-module. -/
theorem isCLS_dfinsupp_of_lt_isRelEjective {n : ℕ}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hej : ∀ i j : Fin n, i < j → Module.IsRelEjective R (N i) (N j))
    (hcls : ∀ i : Fin n, Module.IsCLS R (N i)) :
    Module.IsCLS R (⨁ i : Fin n, N i) := by
  induction n with
  | zero => exact isCLS_of_subsingleton
  | succ n ih =>
    have : Module.IsCLS R (N 0) := hcls 0
    have : Module.IsCLS R (⨁ j : Fin n, N j.succ) :=
      ih (fun i j hij ↦ hej i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)) fun j ↦ hcls j.succ
    have hej₀ : Module.IsRelEjective R (N 0) (⨁ j : Fin n, N j.succ) :=
      Module.IsRelEjective.dfinsupp_right fun j ↦ hej 0 j.succ (Fin.succ_pos j)
    have : Module.IsCLS R (N 0 × (⨁ j : Fin n, N j.succ)) := isCLS_prod_of_isRelEjective hej₀
    exact Module.IsCLS.of_linearEquiv (dfinsuppFinSuccEquiv (R := R) N).symm

/-- Internal direct-sum form: if `DirectSum.IsInternal S` decomposes `M` into a finite family of
`CLS`-submodules `S : Fin n → Submodule R M` such that `S i` is `S j`-ejective whenever `i < j`,
then `M` is a `CLS`-module. -/
theorem isCLS_of_isInternal_of_lt_isRelEjective {n : ℕ}
    {S : Fin n → Submodule R M} (hS : DirectSum.IsInternal S)
    (hej : ∀ i j : Fin n, i < j → Module.IsRelEjective R (S i) (S j))
    (hcls : ∀ i : Fin n, Module.IsCLS R (S i)) :
    Module.IsCLS R M :=
  have : Module.IsCLS R (⨁ i : Fin n, S i) := isCLS_dfinsupp_of_lt_isRelEjective hej hcls
  Module.IsCLS.of_linearEquiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS)

/-- If `M₁` is a `CLS`-module and `M₂` is semisimple, then `M₁ × M₂` is a `CLS`-module. -/
theorem isCLS_prod_of_isSemisimpleModule [Module.IsCLS R M₁] [IsSemisimpleModule R M₂] :
    Module.IsCLS R (M₁ × M₂) :=
  isCLS_prod_of_isRelEjective IsSemisimpleModule.isRelEjective

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, `M₁` is a `CLS`-module, and `M₂` is
semisimple, then `M` is a `CLS`-module. -/
theorem isCLS_of_isCompl_of_isSemisimpleModule {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.IsCLS R M₁] [IsSemisimpleModule R M₂] : Module.IsCLS R M :=
  isCLS_of_isCompl_of_isRelEjective hM IsSemisimpleModule.isRelEjective

/-- A left `R`-module `M` is a `CLS`-module if and only if `Module.secondSingularSubmodule R M`
admits a direct-sum complement `M'` in `M` such that both `Module.secondSingularSubmodule R M` and
`M'` are `CLS`-modules. -/
theorem isCLS_iff_exists_isCompl_secondSingularSubmodule :
    Module.IsCLS R M ↔
      ∃ M' : Submodule R M,
        IsCompl (Module.secondSingularSubmodule R M) M' ∧
          Module.IsCLS R (Module.secondSingularSubmodule R M) ∧ Module.IsCLS R M' := by
  refine ⟨fun hCLS ↦ ?_, fun ⟨M', hM', hZ_cls, hM'_cls⟩ ↦ ?_⟩
  · obtain ⟨M', hM'⟩ := hCLS.exists_isCompl_of_isSClosed (Module.secondSingularSubmodule R M)
      Module.isSClosed_secondSingularSubmodule
    exact ⟨M', hM', isCLS_of_isCompl hM', isCLS_of_isCompl hM'.symm⟩
  · exact isCLS_of_isCompl_of_isRelativelyInjective hM'.symm
      (isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top
        (isNonsingular_of_isCompl_isSClosed Module.isSClosed_secondSingularSubmodule hM')
        Module.secondSingularSubmodule_self)

end EjectiveCLS

section InjectiveSummandCLS
universe u v
variable {R : Type u} [Ring R] {M M₁ M₂ : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- If `M₁` is an injective left `R`-module in the same universe as `M₂`, then `M₁ × M₂` is a
`CLS`-module if and only if `M₂` is a `CLS`-module. -/
theorem isCLS_prod_iff_of_injective [Module.Injective R M₁] :
    Module.IsCLS R (M₁ × M₂) ↔ Module.IsCLS R M₂ :=
  ⟨fun _ ↦ isCLS_snd_of_prod (M₁ := M₁),
   fun _ ↦ isCLS_prod_of_isRelativelyInjective Module.IsRelativelyInjective.of_injective⟩

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M` and `M₁` is an injective left `R`-module,
then `M` is a `CLS`-module if and only if `M₂` is a `CLS`-module. -/
theorem isCLS_iff_of_isCompl_of_injective {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.Injective R M₁] :
    Module.IsCLS R M ↔ Module.IsCLS R M₂ :=
  ⟨fun _ ↦ isCLS_of_isCompl hM.symm,
   fun _ ↦ isCLS_of_isCompl_of_isRelativelyInjective hM Module.IsRelativelyInjective.of_injective⟩

end InjectiveSummandCLS

/-! ### 4. Direct sums of extending (`CS`) modules -/

section ExtendingDirectSums
variable {R M M₁ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- If `M₁` and `M₂` are extending left `R`-modules, `M₁ × M₂` is nonsingular, and `M₁` is
`M₂`-ejective, then `M₁ × M₂` is an extending module. -/
theorem isExtending_prod_of_isNonsingular_of_isRelEjective [Module.IsExtending R M₁]
    [Module.IsExtending R M₂] (hns : Module.IsNonsingular R (M₁ × M₂))
    (hej : Module.IsRelEjective R M₁ M₂) : Module.IsExtending R (M₁ × M₂) :=
  have : Module.IsCLS R (M₁ × M₂) := isCLS_prod_of_isRelEjective hej
  (isExtending_iff_isCLS_of_isNonsingular hns).mpr this

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in a nonsingular module `M`, both `M₁` and `M₂`
are extending, and `M₁` is `M₂`-ejective, then `M` is an extending module. -/
theorem isExtending_of_isCompl_of_isNonsingular_of_isRelEjective {M₁ M₂ : Submodule R M}
    (hM : IsCompl M₁ M₂) [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hns : Module.IsNonsingular R M) (hej : Module.IsRelEjective R M₁ M₂) :
    Module.IsExtending R M :=
  have : Module.IsCLS R M := isCLS_of_isCompl_of_isRelEjective hM hej
  (isExtending_iff_isCLS_of_isNonsingular hns).mpr this

private lemma exists_isCompl_secondSingularSubmodule_of_isExtending [Module.IsExtending R M] :
    ∃ M' : Submodule R M, IsCompl (Module.secondSingularSubmodule R M) M' :=
  (Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mp ‹_›)
    (Module.secondSingularSubmodule R M)
    Module.isSClosed_secondSingularSubmodule.isClosedSubmodule

private lemma isExtending_secondSingularSubmodule [Module.IsExtending R M] :
    Module.IsExtending R (Module.secondSingularSubmodule R M) := by
  obtain ⟨M', hM'⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M)
  exact Module.IsExtending.of_isCompl hM'

private def prodFourSwapEquiv (Z₁ N₁ Z₂ N₂ : Type*)
    [AddCommGroup Z₁] [Module R Z₁] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup Z₂] [Module R Z₂] [AddCommGroup N₂] [Module R N₂] :
    ((Z₁ × N₁) × (Z₂ × N₂)) ≃ₗ[R] ((Z₁ × Z₂) × (N₁ × N₂)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isExtending_prod_of_isExtending_secondSingularSubmodule
    [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hej : Module.IsRelEjective R M₁ M₂)
    (hinj₁ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₁) M₂)
    (hinj₂ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₂) M₁)
    (hZ : Module.IsExtending R (Module.secondSingularSubmodule R (M₁ × M₂))) :
    Module.IsExtending R (M₁ × M₂) := by
  let Z₁ := Module.secondSingularSubmodule R M₁
  let Z₂ := Module.secondSingularSubmodule R M₂
  obtain ⟨M₁', h₁⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M₁)
  obtain ⟨M₂', h₂⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M₂)
  have hM₁'_ext : Module.IsExtending R M₁' := Module.IsExtending.of_isCompl h₁.symm
  have hM₂'_ext : Module.IsExtending R M₂' := Module.IsExtending.of_isCompl h₂.symm
  have hns : Module.IsNonsingular R (M₁' × M₂') :=
    isNonsingular_prod
      (isNonsingular_of_isCompl_isSClosed Module.isSClosed_secondSingularSubmodule h₁)
      (isNonsingular_of_isCompl_isSClosed Module.isSClosed_secondSingularSubmodule h₂)
  have hB_ext : Module.IsExtending R (M₁' × M₂') :=
    isExtending_prod_of_isNonsingular_of_isRelEjective hns
      (isRelEjective_of_isCompl h₁.symm h₂.symm hej)
  have hA_ext : Module.IsExtending R (Z₁ × Z₂) :=
    (Module.secondSingularSubmoduleProdEquiv R M₁ M₂).isExtending_iff.mp hZ
  have hA_top : Module.secondSingularSubmodule R (Z₁ × Z₂) = ⊤ := by
    rw [Module.secondSingularSubmodule_prod, Module.secondSingularSubmodule_self,
      Module.secondSingularSubmodule_self]
    ext ⟨_, _⟩
    simp
  have hinj_AB : Module.IsRelativelyInjective R (Z₁ × Z₂) (M₁' × M₂') :=
    Module.isRelativelyInjective_prod_left_iff.mpr
      ⟨Module.isRelativelyInjective_prod_right_iff.mpr
        ⟨isRelativelyInjective_secondSingularSubmodule_of_isExtending_of_isCompl h₁,
          hinj₁.submodule_right M₂'⟩,
       Module.isRelativelyInjective_prod_right_iff.mpr
        ⟨hinj₂.submodule_right M₁',
          isRelativelyInjective_secondSingularSubmodule_of_isExtending_of_isCompl h₂⟩⟩
  have hinj_BA : Module.IsRelativelyInjective R (M₁' × M₂') (Z₁ × Z₂) :=
    isRelativelyInjective_of_isNonsingular_of_secondSingularSubmodule_eq_top hns hA_top
  have hAB_ext : Module.IsExtending R ((Z₁ × Z₂) × (M₁' × M₂')) :=
    (Module.isRelativelyOjective_iff.mpr
      ⟨hinj_AB.isRelOjective, hinj_BA.isRelOjective⟩).isExtending_prod
  let φ : ((Z₁ × Z₂) × (M₁' × M₂')) ≃ₗ[R] (M₁ × M₂) :=
    (prodFourSwapEquiv (R := R) Z₁ M₁' Z₂ M₂').symm.trans
      ((Z₁.prodEquivOfIsCompl M₁' h₁).prodCongr (Z₂.prodEquivOfIsCompl M₂' h₂))
  exact Module.IsExtending.of_linearEquiv φ

/-- If `M₁` and `M₂` are extending left `R`-modules, `M₂` is nonsingular, `M₁` is `M₂`-ejective,
and `Module.secondSingularSubmodule R M₁` is `M₂`-injective, then `M₁ × M₂` is an extending
module. -/
theorem isExtending_prod_of_isNonsingular_right [Module.IsExtending R M₁]
    [Module.IsExtending R M₂] (hM₂ : Module.IsNonsingular R M₂)
    (hej : Module.IsRelEjective R M₁ M₂)
    (hinj : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₁) M₂) :
    Module.IsExtending R (M₁ × M₂) := by
  have hZ₂_bot : Module.secondSingularSubmodule R M₂ = ⊥ :=
    Module.secondSingularSubmodule_eq_bot_iff.mpr hM₂
  have hZ₂_sub : Subsingleton (Module.secondSingularSubmodule R M₂) :=
    hZ₂_bot ▸ inferInstance
  have : Module.IsExtending R (Module.secondSingularSubmodule R M₁) :=
    isExtending_secondSingularSubmodule
  let eZ₁ : Module.secondSingularSubmodule R M₁ ≃ₗ[R]
      Module.secondSingularSubmodule R M₁ × Module.secondSingularSubmodule R M₂ :=
    { toFun z := (z, 0)
      map_add' _ _ := Prod.ext rfl (add_zero 0).symm
      map_smul' _ _ := Prod.ext rfl (smul_zero _).symm
      invFun p := p.1
      left_inv _ := rfl
      right_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2) }
  have hZ_ext : Module.IsExtending R (Module.secondSingularSubmodule R (M₁ × M₂)) :=
    Module.IsExtending.of_linearEquiv
      (eZ₁.trans (Module.secondSingularSubmoduleProdEquiv R M₁ M₂).symm)
  exact isExtending_prod_of_isExtending_secondSingularSubmodule hej hinj
    Module.isRelativelyInjective_subsingleton_left hZ_ext

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are extending, `M₂` is
nonsingular, `M₁` is `M₂`-ejective, and `Module.secondSingularSubmodule R M₁` is `M₂`-injective,
then `M` is an extending module. -/
theorem isExtending_of_isCompl_of_isNonsingular_right {M₁ M₂ : Submodule R M}
    (hM : IsCompl M₁ M₂) [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hM₂ : Module.IsNonsingular R M₂) (hej : Module.IsRelEjective R M₁ M₂)
    (hinj : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₁) M₂) :
    Module.IsExtending R M :=
  have : Module.IsExtending R (M₁ × M₂) := isExtending_prod_of_isNonsingular_right hM₂ hej hinj
  Module.IsExtending.of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM)

/-- If `M₁` and `M₂` are extending left `R`-modules, `M₂` is nonsingular, and `M₁` is
`M₂`-injective, then `M₁ × M₂` is an extending module. -/
theorem isExtending_prod_of_isNonsingular_right_of_isRelativelyInjective [Module.IsExtending R M₁]
    [Module.IsExtending R M₂] (hM₂ : Module.IsNonsingular R M₂)
    (hinj : Module.IsRelativelyInjective R M₁ M₂) : Module.IsExtending R (M₁ × M₂) := by
  obtain ⟨M₁', h₁⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M₁)
  exact isExtending_prod_of_isNonsingular_right hM₂ hinj.isRelEjective (hinj.of_isCompl_left h₁)

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are extending, `M₂` is
nonsingular, and `M₁` is `M₂`-injective, then `M` is an extending module. -/
theorem isExtending_of_isCompl_of_isNonsingular_right_of_isRelativelyInjective
    {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂)
    [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hM₂ : Module.IsNonsingular R M₂) (hinj : Module.IsRelativelyInjective R M₁ M₂) :
    Module.IsExtending R M :=
  have : Module.IsExtending R (M₁ × M₂) :=
    isExtending_prod_of_isNonsingular_right_of_isRelativelyInjective hM₂ hinj
  Module.IsExtending.of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM)

/-- If `M₁` and `M₂` are extending left `R`-modules, `M₁` is `M₂`-ejective,
`Module.secondSingularSubmodule R M₁` is `M₂`-injective, and `Module.secondSingularSubmodule R M₂`
is `M₁`-injective, then `M₁ × M₂` is extending if and only if
`Module.secondSingularSubmodule R (M₁ × M₂)` is extending. -/
theorem isExtending_prod_iff_secondSingularSubmodule [Module.IsExtending R M₁]
    [Module.IsExtending R M₂] (hej : Module.IsRelEjective R M₁ M₂)
    (hinj₁ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₁) M₂)
    (hinj₂ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₂) M₁) :
    Module.IsExtending R (M₁ × M₂) ↔
      Module.IsExtending R (Module.secondSingularSubmodule R (M₁ × M₂)) :=
  ⟨fun _ ↦ isExtending_secondSingularSubmodule,
   isExtending_prod_of_isExtending_secondSingularSubmodule hej hinj₁ hinj₂⟩

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are extending, `M₁` is
`M₂`-ejective, `Module.secondSingularSubmodule R M₁` is `M₂`-injective, and
`Module.secondSingularSubmodule R M₂` is `M₁`-injective, then `M` is extending if and only if
`Module.secondSingularSubmodule R M` is extending. -/
theorem isExtending_iff_secondSingularSubmodule_of_isCompl {M₁ M₂ : Submodule R M}
    (hM : IsCompl M₁ M₂) [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hej : Module.IsRelEjective R M₁ M₂)
    (hinj₁ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₁) M₂)
    (hinj₂ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₂) M₁) :
    Module.IsExtending R M ↔ Module.IsExtending R (Module.secondSingularSubmodule R M) := by
  let e : (M₁ × M₂) ≃ₗ[R] M := M₁.prodEquivOfIsCompl M₂ hM
  let eZ : Module.secondSingularSubmodule R (M₁ × M₂) ≃ₗ[R] Module.secondSingularSubmodule R M :=
    ((Module.secondSingularSubmodule R (M₁ × M₂)).equivMapOfInjective e.toLinearMap
      e.injective).trans (LinearEquiv.ofEq _ _ e.map_secondSingularSubmodule)
  exact e.symm.isExtending_iff.trans
    ((isExtending_prod_iff_secondSingularSubmodule hej hinj₁ hinj₂).trans eZ.isExtending_iff)

/-- If `M₁` and `M₂` are extending left `R`-modules, `M₁` is `M₂`-injective, and
`Module.secondSingularSubmodule R M₂` is `M₁`-injective, then `M₁ × M₂` is extending if and only if
`Module.secondSingularSubmodule R (M₁ × M₂)` is extending. -/
theorem isExtending_prod_iff_secondSingularSubmodule_of_isRelativelyInjective
    [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hinj : Module.IsRelativelyInjective R M₁ M₂)
    (hinj₂ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₂) M₁) :
    Module.IsExtending R (M₁ × M₂) ↔
      Module.IsExtending R (Module.secondSingularSubmodule R (M₁ × M₂)) := by
  obtain ⟨M₁', h₁⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M₁)
  exact isExtending_prod_iff_secondSingularSubmodule hinj.isRelEjective
    (hinj.of_isCompl_left h₁) hinj₂

/-- Internal direct-sum form: if `IsCompl M₁ M₂` in `M`, both `M₁` and `M₂` are extending, `M₁` is
`M₂`-injective, and `Module.secondSingularSubmodule R M₂` is `M₁`-injective, then `M` is extending
if and only if `Module.secondSingularSubmodule R M` is extending. -/
theorem isExtending_iff_secondSingularSubmodule_of_isCompl_of_isRelativelyInjective
    {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂) [Module.IsExtending R M₁]
    [Module.IsExtending R M₂] (hinj : Module.IsRelativelyInjective R M₁ M₂)
    (hinj₂ : Module.IsRelativelyInjective R (Module.secondSingularSubmodule R M₂) M₁) :
    Module.IsExtending R M ↔ Module.IsExtending R (Module.secondSingularSubmodule R M) := by
  obtain ⟨M₁', h₁⟩ := exists_isCompl_secondSingularSubmodule_of_isExtending (R := R) (M := M₁)
  exact isExtending_iff_secondSingularSubmodule_of_isCompl hM hinj.isRelEjective
    (hinj.of_isCompl_left h₁) hinj₂

end ExtendingDirectSums

end Papers.arxiv_1005_0132
