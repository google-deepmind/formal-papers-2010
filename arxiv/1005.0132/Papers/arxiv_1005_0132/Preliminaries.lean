module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongduo Wang and Dejun Wu, "When an S-closed submodule is a direct summand", arXiv:1005.0132 (v1),
https://arxiv.org/abs/1005.0132v1. Original paper copyright (c) 2010 Yongduo Wang and Dejun Wu,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.Module.GoldieExtending

/-!
# Preliminary Results on CLS-Modules

This module formalizes the preliminary characterization, permanence, quotient, idempotent-lifting,
and rational-hull results on `CLS`-modules from Section 2 of Wang–Wu (`arXiv:1005.0132v1`),
excluding the concrete counterexamples (formalized in `MatrixExample.lean` and `Examples.lean`).

## Main declarations

- `Papers.arxiv_1005_0132.isCLS_of_isCompl`, `Papers.arxiv_1005_0132.isCLS_fst_of_prod`,
  `Papers.arxiv_1005_0132.isCLS_snd_of_prod`
- `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_extend`,
  `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_coprod_extend`
- `Papers.arxiv_1005_0132.isCLS_of_isGoldieExtending`
- `Papers.arxiv_1005_0132.isExtending_tfae_of_isNonsingular`,
  `Papers.arxiv_1005_0132.isExtending_iff_isCLS_of_isNonsingular`,
  `Papers.arxiv_1005_0132.isGoldieExtending_iff_isCLS_of_isNonsingular`
- `Papers.arxiv_1005_0132.isExtending_quotient_of_isSClosed`,
  `Papers.arxiv_1005_0132.isExtending_quotient_of_singularSubmodule_eq_bot`,
  `Papers.arxiv_1005_0132.isExtending_quotient_of_isGoldieExtending`
- `Papers.arxiv_1005_0132.isExtending_of_isGoldieExtending_of_isCompl`,
  `Papers.arxiv_1005_0132.isExtending_fst_of_isGoldieExtending_prod`,
  `Papers.arxiv_1005_0132.isExtending_snd_of_isGoldieExtending_prod`
- `Papers.arxiv_1005_0132.isCLS_of_isEssential_of_idempotent_lift`
- `Papers.arxiv_1005_0132.isCLS_rationalHull`,
  `Papers.arxiv_1005_0132.isCLS_envelope_rationalHull`

## Source correspondence

- `main.tex` (`arXiv:1005.0132v1`), Section 2
  (`Preliminary results`):
  - Lemma 2.1 (`main.tex` lines 117–119): `Papers.arxiv_1005_0132.isCLS_of_isCompl`,
    `Papers.arxiv_1005_0132.isCLS_fst_of_prod`, `Papers.arxiv_1005_0132.isCLS_snd_of_prod`.
  - Proposition 2.2 (`main.tex` lines 121–127):
    `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_extend`,
    `Papers.arxiv_1005_0132.isCLS_iff_forall_isSClosed_exists_complement_coprod_extend`.
  - Proposition 2.3 (`main.tex` lines 137–140):
    `Papers.arxiv_1005_0132.isCLS_of_isGoldieExtending`.
  - Proposition 2.7 (`main.tex` lines 190–198):
    `Papers.arxiv_1005_0132.isExtending_tfae_of_isNonsingular`,
    `Papers.arxiv_1005_0132.isExtending_iff_isCLS_of_isNonsingular`,
    `Papers.arxiv_1005_0132.isGoldieExtending_iff_isCLS_of_isNonsingular`.
  - Proposition 2.8 (`main.tex` lines 204–207):
    `Papers.arxiv_1005_0132.isExtending_quotient_of_isSClosed`,
    `Papers.arxiv_1005_0132.isExtending_quotient_of_singularSubmodule_eq_bot`.
  - Corollary 2.9 (`main.tex` lines 215–218):
    `Papers.arxiv_1005_0132.isExtending_quotient_of_isGoldieExtending` (generalized from fully
    invariant submodules to arbitrary submodules `X : Submodule R M`).
  - Corollary 2.10 (`main.tex` lines 220–223):
    `Papers.arxiv_1005_0132.isExtending_of_isGoldieExtending_of_isCompl`,
    `Papers.arxiv_1005_0132.isExtending_fst_of_isGoldieExtending_prod`,
    `Papers.arxiv_1005_0132.isExtending_snd_of_isGoldieExtending_prod`.
  - Proposition 2.11 (`main.tex` lines 225–229):
    `Papers.arxiv_1005_0132.isCLS_of_isEssential_of_idempotent_lift`.
  - Corollary 2.12 (`main.tex` lines 244–247): `Papers.arxiv_1005_0132.isCLS_rationalHull`,
    `Papers.arxiv_1005_0132.isCLS_envelope_rationalHull`.
-/

@[expose] public section

namespace Papers.arxiv_1005_0132

section Basic
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every direct summand of a `CLS`-module is a `CLS`-module. -/
theorem isCLS_of_isCompl [Module.IsCLS R M] {D K : Submodule R M} (hDK : IsCompl D K) :
    Module.IsCLS R D :=
  Module.IsCLS.of_isCompl hDK

private noncomputable def disjointSupEquivProd {K L : Submodule R M} (hKL : Disjoint K L) :
    (K × L) ≃ₗ[R] ↥(K ⊔ L) :=
  LinearEquiv.ofBijective
    ((K.subtype.coprod L.subtype).codRestrict (K ⊔ L) fun ⟨k, l⟩ ↦
      add_mem (Submodule.mem_sup_left k.2) (Submodule.mem_sup_right l.2))
    ⟨fun ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h ↦ by
      have heq : (k₁ : M) + (l₁ : M) = (k₂ : M) + (l₂ : M) := congrArg Subtype.val h
      have hdiff : (k₁ : M) - k₂ = l₂ - l₁ :=
        sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
      have hk0 : (k₁ : M) - k₂ = 0 :=
        Submodule.disjoint_def.mp hKL _ (sub_mem k₁.2 k₂.2) (hdiff ▸ sub_mem l₂.2 l₁.2)
      have hl0 : (l₂ : M) - l₁ = 0 := hdiff.symm.trans hk0
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hk0)) (Subtype.ext (sub_eq_zero.mp hl0).symm),
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨k, hk⟩, ⟨l, hl⟩), rfl⟩⟩

private lemma subtype_comp_disjointSupEquivProd {K L : Submodule R M} (hKL : Disjoint K L) :
    (K ⊔ L).subtype ∘ₗ (disjointSupEquivProd hKL).toLinearMap = K.subtype.coprod L.subtype :=
  LinearMap.ext fun _ ↦ rfl

/-- A left `R`-module `M` is a `CLS`-module if and only if for every `S`-closed submodule `K` of
`M`, there exists a relative complement `L` of `K` in `M` (`Maximal (Disjoint K) L`) such that
every `R`-linear map `↥(K ⊔ L) →ₗ[R] M` extends to an endomorphism `M →ₗ[R] M`. -/
theorem isCLS_iff_forall_isSClosed_exists_complement_extend :
    Module.IsCLS R M ↔
      ∀ K : Submodule R M, K.IsSClosed →
        ∃ L : Submodule R M, Maximal (Disjoint K) L ∧
          ∀ f : ↥(K ⊔ L) →ₗ[R] M, ∃ g : M →ₗ[R] M, g ∘ₗ (K ⊔ L).subtype = f :=
  Module.isCLS_iff_forall_isSClosed_exists_maximal_disjoint_extend

/-- External direct-sum form: a left `R`-module `M` is a `CLS`-module if and only if for every
`S`-closed submodule `K` of `M`, there exists a relative complement `L` (`Maximal (Disjoint K) L`)
such that every `R`-linear map `(K × L) →ₗ[R] M` extends along `K.subtype.coprod L.subtype` to an
endomorphism `M →ₗ[R] M`. -/
theorem isCLS_iff_forall_isSClosed_exists_complement_coprod_extend :
    Module.IsCLS R M ↔
      ∀ K : Submodule R M, K.IsSClosed →
        ∃ L : Submodule R M, Maximal (Disjoint K) L ∧
          ∀ f : (K × L) →ₗ[R] M, ∃ g : M →ₗ[R] M, g ∘ₗ (K.subtype.coprod L.subtype) = f := by
  rw [isCLS_iff_forall_isSClosed_exists_complement_extend]
  refine forall₂_congr fun K _ ↦ exists_congr fun L ↦ and_congr_right fun hL ↦ ?_
  let e : (K × L) ≃ₗ[R] ↥(K ⊔ L) := disjointSupEquivProd hL.prop
  have hcomp : (K ⊔ L).subtype ∘ₗ e.toLinearMap = K.subtype.coprod L.subtype :=
    subtype_comp_disjointSupEquivProd hL.prop
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h (f ∘ₗ e.symm.toLinearMap)
    refine ⟨g, ?_⟩
    calc g ∘ₗ K.subtype.coprod L.subtype
        = g ∘ₗ ((K ⊔ L).subtype ∘ₗ e.toLinearMap) := by rw [hcomp]
      _ = (g ∘ₗ (K ⊔ L).subtype) ∘ₗ e.toLinearMap := by rw [LinearMap.comp_assoc]
      _ = (f ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap := by rw [hg]
      _ = f := LinearMap.ext fun x ↦ congrArg f (e.symm_apply_apply x)
  · obtain ⟨g, hg⟩ := h (f ∘ₗ e.toLinearMap)
    refine ⟨g, LinearMap.ext fun x ↦ ?_⟩
    calc g ((K ⊔ L).subtype x)
        = g ((K ⊔ L).subtype (e (e.symm x))) := by rw [e.apply_symm_apply]
      _ = (g ∘ₗ K.subtype.coprod L.subtype) (e.symm x) := by rw [← hcomp]; rfl
      _ = (f ∘ₗ e.toLinearMap) (e.symm x) := by rw [hg]
      _ = f x := congrArg f (e.apply_symm_apply x)

/-- Every Goldie-extending (`G`-extending) left `R`-module is a `CLS`-module. -/
theorem isCLS_of_isGoldieExtending [Module.IsGoldieExtending R M] : Module.IsCLS R M :=
  inferInstance

/-- Over a nonsingular left `R`-module `M`, the extending (`CS`), Goldie-extending
(`G`-extending), and `CLS` properties are mutually equivalent. -/
theorem isExtending_tfae_of_isNonsingular (hM : Module.IsNonsingular R M) :
    List.TFAE [Module.IsExtending R M, Module.IsGoldieExtending R M, Module.IsCLS R M] :=
  Module.IsNonsingular.isExtending_tfae hM

/-- A nonsingular left `R`-module `M` is extending if and only if it is a `CLS`-module. -/
theorem isExtending_iff_isCLS_of_isNonsingular (hM : Module.IsNonsingular R M) :
    Module.IsExtending R M ↔ Module.IsCLS R M :=
  (isExtending_tfae_of_isNonsingular hM).out 1 3

/-- A nonsingular left `R`-module `M` is Goldie-extending if and only if it is a `CLS`-module. -/
theorem isGoldieExtending_iff_isCLS_of_isNonsingular (hM : Module.IsNonsingular R M) :
    Module.IsGoldieExtending R M ↔ Module.IsCLS R M :=
  (isExtending_tfae_of_isNonsingular hM).out 2 3

/-- If `M` is a `CLS`-module and `X` is an `S`-closed submodule of `M`, then `M ⧸ X` is an
extending module. -/
theorem isExtending_quotient_of_isSClosed [Module.IsCLS R M] {X : Submodule R M}
    (hX : X.IsSClosed) : Module.IsExtending R (M ⧸ X) :=
  Module.IsCLS.isExtending_quotient_of_isSClosed hX

/-- If `M` is a `CLS`-module and `X` is a submodule of `M` such that `Module.singularSubmodule R
(M ⧸ X) = ⊥`, then `M ⧸ X` is an extending module. -/
theorem isExtending_quotient_of_singularSubmodule_eq_bot [Module.IsCLS R M] {X : Submodule R M}
    (hX : Module.singularSubmodule R (M ⧸ X) = ⊥) : Module.IsExtending R (M ⧸ X) :=
  isExtending_quotient_of_isSClosed
    (Submodule.isSClosed_iff.mpr ((Module.isNonsingular_iff R (M ⧸ X)).mpr hX))

/-- If `M` is a Goldie-extending module and `X` is any submodule of `M` such that
`Module.singularSubmodule R (M ⧸ X) = ⊥`, then `M ⧸ X` is an extending module. -/
theorem isExtending_quotient_of_isGoldieExtending [Module.IsGoldieExtending R M]
    {X : Submodule R M} (hX : Module.singularSubmodule R (M ⧸ X) = ⊥) :
    Module.IsExtending R (M ⧸ X) :=
  isExtending_quotient_of_singularSubmodule_eq_bot hX

/-- If `M` is a Goldie-extending module and `D` is a direct summand of `M` with `IsCompl D K` and
`Module.singularSubmodule R D = ⊥`, then `D` is an extending module. -/
theorem isExtending_of_isGoldieExtending_of_isCompl [Module.IsGoldieExtending R M]
    {D K : Submodule R M} (hDK : IsCompl D K) (hD : Module.singularSubmodule R D = ⊥) :
    Module.IsExtending R D :=
  have : Module.IsCLS R D := isCLS_of_isCompl hDK
  (isExtending_iff_isCLS_of_isNonsingular ((Module.isNonsingular_iff R D).mpr hD)).mpr this

/-- If `K` is an essential submodule of `M` such that `K` is a `CLS`-module and every idempotent
endomorphism `e : Module.End R K` (`e ^ 2 = e`) extends to an idempotent endomorphism `eBar` of
`M` (`eBar ^ 2 = eBar`), then `M` is a `CLS`-module. -/
theorem isCLS_of_isEssential_of_idempotent_lift {K : Submodule R M} (hK : TauCeti.IsEssential K)
    [Module.IsCLS R K]
    (hlift : ∀ e : Module.End R K, e ^ 2 = e →
      ∃ eBar : Module.End R M, eBar ^ 2 = eBar ∧ ∀ x : K, eBar (K.subtype x) = K.subtype (e x)) :
    Module.IsCLS R M := by
  refine Module.IsCLS.of_isEssential_of_idempotent_lift hK fun e he ↦ ?_
  obtain ⟨eBar, heBar, hext⟩ := hlift e ((pow_two e).trans he.eq)
  exact ⟨eBar, (pow_two eBar).symm.trans heBar, hext⟩

end Basic

section Prod
variable {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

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

/-- The first factor of a binary product `CLS`-module is a `CLS`-module. -/
theorem isCLS_fst_of_prod [Module.IsCLS R (M₁ × M₂)] : Module.IsCLS R M₁ :=
  have : Module.IsCLS R (LinearMap.range (LinearMap.inl R M₁ M₂)) :=
    isCLS_of_isCompl (isCompl_range_inl_inr (R := R) (M₁ := M₁) (M₂ := M₂))
  Module.IsCLS.of_linearEquiv
    (LinearEquiv.ofInjective (LinearMap.inl R M₁ M₂) LinearMap.inl_injective).symm

/-- The second factor of a binary product `CLS`-module is a `CLS`-module. -/
theorem isCLS_snd_of_prod [Module.IsCLS R (M₁ × M₂)] : Module.IsCLS R M₂ :=
  have : Module.IsCLS R (LinearMap.range (LinearMap.inr R M₁ M₂)) :=
    isCLS_of_isCompl (isCompl_range_inl_inr (R := R) (M₁ := M₁) (M₂ := M₂)).symm
  Module.IsCLS.of_linearEquiv
    (LinearEquiv.ofInjective (LinearMap.inr R M₁ M₂) LinearMap.inr_injective).symm

/-- If `M₁ × M₂` is a Goldie-extending module and `Module.singularSubmodule R M₁ = ⊥`, then `M₁`
is an extending module. -/
theorem isExtending_fst_of_isGoldieExtending_prod [Module.IsGoldieExtending R (M₁ × M₂)]
    (hM₁ : Module.singularSubmodule R M₁ = ⊥) : Module.IsExtending R M₁ :=
  have : Module.IsCLS R M₁ := isCLS_fst_of_prod (M₂ := M₂)
  (isExtending_iff_isCLS_of_isNonsingular ((Module.isNonsingular_iff R M₁).mpr hM₁)).mpr this

/-- If `M₁ × M₂` is a Goldie-extending module and `Module.singularSubmodule R M₂ = ⊥`, then `M₂`
is an extending module. -/
theorem isExtending_snd_of_isGoldieExtending_prod [Module.IsGoldieExtending R (M₁ × M₂)]
    (hM₂ : Module.singularSubmodule R M₂ = ⊥) : Module.IsExtending R M₂ :=
  have : Module.IsCLS R M₂ := isCLS_snd_of_prod (M₁ := M₁)
  (isExtending_iff_isCLS_of_isNonsingular ((Module.isNonsingular_iff R M₂).mpr hM₂)).mpr this

end Prod

section CanonicalRationalHull
universe u
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

/-- The canonical rational hull `Module.rationalHull R M` of a `CLS`-module `M` is a
`CLS`-module. -/
theorem isCLS_rationalHull [Module.IsCLS R M] : Module.IsCLS R (Module.rationalHull R M) :=
  inferInstance

end CanonicalRationalHull

section EnvelopeRationalHull
universe u v w
variable {R : Type u} {M : Type v} {E : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

/-- If `M` is a `CLS`-module, then its rational hull `hf.rationalHull` inside any injective
envelope `f : M →ₗ[R] E` (under `[Small.{w} R]`) is a `CLS`-module. -/
theorem isCLS_envelope_rationalHull [Small.{w} R] {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) [Module.IsCLS R M] :
    Module.IsCLS R hf.rationalHull :=
  hf.isCLS_rationalHull

end EnvelopeRationalHull

end Papers.arxiv_1005_0132
