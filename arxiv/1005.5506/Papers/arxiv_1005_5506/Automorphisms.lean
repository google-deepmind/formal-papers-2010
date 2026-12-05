module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wang, Junbo Li, Ying Xu, "Derivations
   and automorphisms of twisted deformative Schrödinger-Virasoro Lie algebras",
   arXiv:1005.5506 (v2), https://arxiv.org/abs/1005.5506v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import «Papers».arxiv_1005_5506.AutomorphismsLemmas

/-!
# Automorphism Group Classification of Twisted Deformative Schrödinger–Virasoro Lie Algebras

This module completes Section 3 (`arXiv:1005.5506v2`, `main.tex`, lines 876–926) by formalizing
the explicit subgroup isomorphisms of Lemma 3.3 and the corrected semidirect-product
classification of `Aut(TwistedDeformSV lam mu)` (Theorem 3.4) under `ValidParams lam mu` with
standard Lean axioms:

* Explicit `MulEquiv` range isomorphisms `varphiEpsHom_range_mulEquiv`,
  `phiAutHom_range_mulEquiv`, `phiB_negTwoHom_range_mulEquiv`, `phiB_negOneHom_range_mulEquiv`,
  `psiE_negOneHom_range_mulEquiv`, and `psiE_oneHom_range_mulEquiv`, bundled in `lemma_auto`.
* Outer conjugation actions `outerConjAct_negTwo`, `outerConjAct_negOne`, `outerConjAct_one`,
  non-abelian outer groups `OuterGroupNegTwo`, `OuterGroupNegOne`, `OuterGroupOne`, and
  embeddings `outerHom_generic`, `outerHom_negTwo`, `outerHom_negOne`, `outerHom_one`, each
  proved injective and disjoint from `innSubgroup`.
* Conjugation actions `autConjAct_*` on `innSubgroup`, explicit semidirect-product
  isomorphisms `autMulEquiv_of_mu_ne_zero`, `autMulEquiv_negTwo`, `autMulEquiv_negOne`,
  `autMulEquiv_one`, `autMulEquiv_mu_zero_generic`, unified `automorphism_classification`, and
  non-vacuity witnesses across all five parameter regimes.

## Main declarations

* `Papers.arxiv_1005_5506.TwistedDeformSV.lemma_auto`
* `Papers.arxiv_1005_5506.TwistedDeformSV.OuterGroupNegTwo`, `OuterGroupNegOne`, `OuterGroupOne`
* `Papers.arxiv_1005_5506.TwistedDeformSV.outerHom_generic`, `outerHom_negTwo`,
  `outerHom_negOne`, `outerHom_one`
* `Papers.arxiv_1005_5506.TwistedDeformSV.autMulEquiv_of_mu_ne_zero`, `autMulEquiv_negTwo`,
  `autMulEquiv_negOne`, `autMulEquiv_one`, `autMulEquiv_mu_zero_generic`
* `Papers.arxiv_1005_5506.TwistedDeformSV.automorphism_classification`
* `Papers.arxiv_1005_5506.TwistedDeformSV.automorphism_nonVacuity`

## Source correspondence

* Section 3 (`arXiv:1005.5506v2`, `main.tex`, lines 876–906): Lemma 3.3 (`lemma_auto` and the
  six explicit range `MulEquiv`s).
* Section 3 (`arXiv:1005.5506v2`, `main.tex`, lines 915–926): Theorem 3.4 (`autMulEquiv_*` and
  `automorphism_classification`).

## Formalization notes

* **Formalization note 3** (`arXiv:1005.5506v2`, Section 3, Theorem 3.4, lines 916–925): the
  paper writes `Aut(ℒ)` as a direct product `Inn(ℒ) × ℂ^* × ℂ^*` or `Inn(ℒ) × ℂ^* × ℤ₂ × ...`,
  whereas `center_aut_eq_bot` (`Z(Aut(ℒ)) = {1}`) and `not_mulEquiv_directProd_abelian` show that
  no direct product with a nontrivial abelian factor can occur; `autMulEquiv_*` and
  `automorphism_classification` replace the direct products by the exact iterated semidirect
  products `innSubgroup ⋊[...] Outer`.
* **Formalization note 4** (`arXiv:1005.5506v2`, Section 3, Theorem 3.4(2), lines 922, 1071): at
  `(λ, μ) = (-1, 0)`, the paper lists a second outer factor `ℂ` (`ψ_e`), whereas
  `psiE_negOne_eq_expAdI` shows `ψ_e ∈ innSubgroup (-1) 0`; accordingly `autMulEquiv_negOne` has
  outer quotient `OuterGroupNegOne ≃* Multiplicative ℂ ⋊ (ℂˣ × Multiplicative (ZMod 2))` rather
  than a second `ℂ` factor.
-/

public section

open scoped Papers.arxiv_1005_5506

namespace Papers.arxiv_1005_5506

namespace TwistedDeformSV

/-! ### 1. Explicit subgroup isomorphisms (Lemma 3.3) -/

section LemmaAuto

/-- Group isomorphism `(varphiEpsHom lam).range ≃* Multiplicative (ZMod 2)`. -/
noncomputable def varphiEpsHom_range_mulEquiv (lam : ℂ) :
    (varphiEpsHom lam).range ≃* Multiplicative (ZMod 2) :=
  (MonoidHom.ofInjective (varphiEpsHom_injective lam)).symm

/-- Group isomorphism `(phiAutHom lam mu).range ≃* ℂˣ × ℂˣ`. -/
noncomputable def phiAutHom_range_mulEquiv (lam mu : ℂ) :
    (phiAutHom lam mu).range ≃* ℂˣ × ℂˣ :=
  (MonoidHom.ofInjective (phiAutHom_injective lam mu)).symm

/-- Group isomorphism `phiB_negTwoHom.range ≃* Multiplicative ℂ`. -/
noncomputable def phiB_negTwoHom_range_mulEquiv :
    phiB_negTwoHom.range ≃* Multiplicative ℂ :=
  (MonoidHom.ofInjective phiB_negTwoHom_injective).symm

/-- Group isomorphism `phiB_negOneHom.range ≃* Multiplicative ℂ`. -/
noncomputable def phiB_negOneHom_range_mulEquiv :
    phiB_negOneHom.range ≃* Multiplicative ℂ :=
  (MonoidHom.ofInjective phiB_negOneHom_injective).symm

/-- Group isomorphism `psiE_negOneHom.range ≃* Multiplicative ℂ`. -/
noncomputable def psiE_negOneHom_range_mulEquiv :
    psiE_negOneHom.range ≃* Multiplicative ℂ :=
  (MonoidHom.ofInjective psiE_negOneHom_injective).symm

/-- Group isomorphism `psiE_oneHom.range ≃* Multiplicative ℂ`. -/
noncomputable def psiE_oneHom_range_mulEquiv :
    psiE_oneHom.range ≃* Multiplicative ℂ :=
  (MonoidHom.ofInjective psiE_oneHom_injective).symm

/-- Injectivity, multiplication laws, exact range membership, and subgroup isomorphisms for the
explicit Lie-automorphism families `varphiEpsHom`, `phiAutHom`, `phiB_negTwoHom`,
`phiB_negOneHom`, `psiE_negOneHom`, and `psiE_oneHom`. -/
theorem lemma_auto (lam mu : ℂ) :
    (Function.Injective (varphiEpsHom lam) ∧
      (∀ eps₁ eps₂ : ℤˣ, varphiEps lam eps₁ * varphiEps lam eps₂ = varphiEps lam (eps₁ * eps₂)) ∧
      (∀ σ, σ ∈ (varphiEpsHom lam).range ↔ ∃ eps : ℤˣ, varphiEps lam eps = σ) ∧
      Nonempty ((varphiEpsHom lam).range ≃* Multiplicative (ZMod 2))) ∧
    (Function.Injective (phiAutHom lam mu) ∧
      (∀ a₁ b₁ a₂ b₂ : ℂˣ,
        phiAut lam mu a₁ b₁ * phiAut lam mu a₂ b₂ = phiAut lam mu (a₁ * a₂) (b₁ * b₂)) ∧
      (∀ σ, σ ∈ (phiAutHom lam mu).range ↔ ∃ a b : ℂˣ, phiAut lam mu a b = σ) ∧
      Nonempty ((phiAutHom lam mu).range ≃* ℂˣ × ℂˣ)) ∧
    ((Function.Injective phiB_negTwoHom ∧
        (∀ b₁ b₂ : ℂ, phiB_negTwo b₁ * phiB_negTwo b₂ = phiB_negTwo (b₁ + b₂)) ∧
        (∀ σ, σ ∈ phiB_negTwoHom.range ↔ ∃ b : ℂ, phiB_negTwo b = σ) ∧
        Nonempty (phiB_negTwoHom.range ≃* Multiplicative ℂ)) ∧
      (Function.Injective phiB_negOneHom ∧
        (∀ b₁ b₂ : ℂ, phiB_negOne b₁ * phiB_negOne b₂ = phiB_negOne (b₁ + b₂)) ∧
        (∀ σ, σ ∈ phiB_negOneHom.range ↔ ∃ b : ℂ, phiB_negOne b = σ) ∧
        Nonempty (phiB_negOneHom.range ≃* Multiplicative ℂ))) ∧
    ((Function.Injective psiE_negOneHom ∧
        (∀ e₁ e₂ : ℂ, psiE_negOne e₁ * psiE_negOne e₂ = psiE_negOne (e₁ + e₂)) ∧
        (∀ σ, σ ∈ psiE_negOneHom.range ↔ ∃ e : ℂ, psiE_negOne e = σ) ∧
        Nonempty (psiE_negOneHom.range ≃* Multiplicative ℂ)) ∧
      (Function.Injective psiE_oneHom ∧
        (∀ e₁ e₂ : ℂ, psiE_one e₁ * psiE_one e₂ = psiE_one (e₁ + e₂)) ∧
        (∀ σ, σ ∈ psiE_oneHom.range ↔ ∃ e : ℂ, psiE_one e = σ) ∧
        Nonempty (psiE_oneHom.range ≃* Multiplicative ℂ))) := by
  refine ⟨⟨varphiEpsHom_injective lam, varphiEps_mul lam, ?_,
      ⟨varphiEpsHom_range_mulEquiv lam⟩⟩,
    ⟨phiAutHom_injective lam mu, phiAut_mul lam mu, ?_, ⟨phiAutHom_range_mulEquiv lam mu⟩⟩,
    ⟨⟨phiB_negTwoHom_injective, phiB_negTwo_add, ?_, ⟨phiB_negTwoHom_range_mulEquiv⟩⟩,
     ⟨phiB_negOneHom_injective, phiB_negOne_add, ?_, ⟨phiB_negOneHom_range_mulEquiv⟩⟩⟩,
    ⟨⟨psiE_negOneHom_injective, psiE_negOne_add, ?_, ⟨psiE_negOneHom_range_mulEquiv⟩⟩,
     ⟨psiE_oneHom_injective, psiE_one_add, ?_, ⟨psiE_oneHom_range_mulEquiv⟩⟩⟩⟩
  · intro σ
    refine ⟨fun ⟨u, h⟩ ↦ ⟨zmod2EquivIntUnits u, h⟩, fun ⟨eps, h⟩ ↦ ?_⟩
    exact ⟨zmod2EquivIntUnits.symm eps, by simpa [varphiEpsHom_apply] using h⟩
  · exact fun σ ↦ ⟨fun ⟨p, h⟩ ↦ ⟨p.1, p.2, h⟩, fun ⟨a, b, h⟩ ↦ ⟨(a, b), h⟩⟩
  · exact fun σ ↦ ⟨fun ⟨b, h⟩ ↦ ⟨b.toAdd, h⟩, fun ⟨b, h⟩ ↦ ⟨Multiplicative.ofAdd b, h⟩⟩
  · exact fun σ ↦ ⟨fun ⟨b, h⟩ ↦ ⟨b.toAdd, h⟩, fun ⟨b, h⟩ ↦ ⟨Multiplicative.ofAdd b, h⟩⟩
  · exact fun σ ↦ ⟨fun ⟨e, h⟩ ↦ ⟨e.toAdd, h⟩, fun ⟨e, h⟩ ↦ ⟨Multiplicative.ofAdd e, h⟩⟩
  · exact fun σ ↦ ⟨fun ⟨e, h⟩ ↦ ⟨e.toAdd, h⟩, fun ⟨e, h⟩ ↦ ⟨Multiplicative.ofAdd e, h⟩⟩

end LemmaAuto

/-! ### 2. Outer conjugation actions, outer groups, embeddings, and disjointness -/

section OuterGroups

private noncomputable def mulℂScaleAut (s : ℂˣ) : MulAut (Multiplicative ℂ) where
  toFun c := Multiplicative.ofAdd ((s : ℂ) * c.toAdd)
  invFun c := Multiplicative.ofAdd (((s⁻¹ : ℂˣ) : ℂ) * c.toAdd)
  left_inv c := by apply Multiplicative.toAdd.injective; simp
  right_inv c := by apply Multiplicative.toAdd.injective; simp
  map_mul' c₁ c₂ := by apply Multiplicative.toAdd.injective; simp [mul_add]

private noncomputable def mulℂScaleAutHom : ℂˣ →* MulAut (Multiplicative ℂ) where
  toFun := mulℂScaleAut
  map_one' := by
    ext c; change Multiplicative.ofAdd ((1 : ℂ) * c.toAdd) = c; simp
  map_mul' s₁ s₂ := by
    ext c
    change Multiplicative.ofAdd (((s₁ * s₂ : ℂˣ) : ℂ) * c.toAdd) =
      Multiplicative.ofAdd ((s₁ : ℂ) * (Multiplicative.ofAdd ((s₂ : ℂ) * c.toAdd)).toAdd)
    simp [mul_assoc]

private noncomputable def zmod2ToComplexUnit : Multiplicative (ZMod 2) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ)).comp zmod2EquivIntUnits.toMonoidHom

/-- Outer conjugation action of `ℂˣ × Multiplicative (ZMod 2)` on `phiB_negTwo` (`λ = -2`):
`(β, u)` scales `b : Multiplicative ℂ` by `β ^ 2 * ε`. -/
noncomputable def outerConjAct_negTwo :
    ℂˣ × Multiplicative (ZMod 2) →* MulAut (Multiplicative ℂ) :=
  mulℂScaleAutHom.comp
    { toFun := fun p ↦ p.1 ^ 2 * zmod2ToComplexUnit p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by simp only [Prod.fst_mul, Prod.snd_mul, mul_pow, map_mul]; ac_rfl }

/-- Outer conjugation action of `ℂˣ × Multiplicative (ZMod 2)` on `phiB_negOne` (`λ = -1`):
`(β, u)` scales `b : Multiplicative ℂ` by `β ^ 2`. -/
noncomputable def outerConjAct_negOne :
    ℂˣ × Multiplicative (ZMod 2) →* MulAut (Multiplicative ℂ) :=
  mulℂScaleAutHom.comp (powMonoidHom 2 |>.comp (MonoidHom.fst ℂˣ (Multiplicative (ZMod 2))))

/-- Outer conjugation action of `ℂˣ × Multiplicative (ZMod 2)` on `psiE_one` (`λ = 1`):
`(β, u)` scales `e : Multiplicative ℂ` by `β * ε`. -/
noncomputable def outerConjAct_one :
    ℂˣ × Multiplicative (ZMod 2) →* MulAut (Multiplicative ℂ) :=
  mulℂScaleAutHom.comp
    { toFun := fun p ↦ p.1 * zmod2ToComplexUnit p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl }

@[simp]
lemma outerConjAct_negTwo_apply (p : ℂˣ × Multiplicative (ZMod 2)) (c : Multiplicative ℂ) :
    outerConjAct_negTwo p c =
      Multiplicative.ofAdd (((p.1 : ℂ) ^ 2 * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd) := by
  rfl

@[simp]
lemma outerConjAct_negOne_apply (p : ℂˣ × Multiplicative (ZMod 2)) (c : Multiplicative ℂ) :
    outerConjAct_negOne p c = Multiplicative.ofAdd ((p.1 : ℂ) ^ 2 * c.toAdd) := by
  rfl

@[simp]
lemma outerConjAct_one_apply (p : ℂˣ × Multiplicative (ZMod 2)) (c : Multiplicative ℂ) :
    outerConjAct_one p c =
      Multiplicative.ofAdd (((p.1 : ℂ) * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd) := by
  rfl

/-- Outer automorphism group for `(λ, μ) = (-2, 0)`:
`Multiplicative ℂ ⋊[outerConjAct_negTwo] (ℂˣ × Multiplicative (ZMod 2))`. -/
abbrev OuterGroupNegTwo : Type :=
  Multiplicative ℂ ⋊[outerConjAct_negTwo] (ℂˣ × Multiplicative (ZMod 2))

/-- Outer automorphism group for `(λ, μ) = (-1, 0)`:
`Multiplicative ℂ ⋊[outerConjAct_negOne] (ℂˣ × Multiplicative (ZMod 2))`. -/
abbrev OuterGroupNegOne : Type :=
  Multiplicative ℂ ⋊[outerConjAct_negOne] (ℂˣ × Multiplicative (ZMod 2))

/-- Outer automorphism group for `(λ, μ) = (1, 0)`:
`Multiplicative ℂ ⋊[outerConjAct_one] (ℂˣ × Multiplicative (ZMod 2))`. -/
abbrev OuterGroupOne : Type :=
  Multiplicative ℂ ⋊[outerConjAct_one] (ℂˣ × Multiplicative (ZMod 2))

/-- Generic outer monomorphism `(β, u) ↦ φ_{1,β} * φ_ε` for `μ = 0`. -/
noncomputable def outerHom_generic (lam : ℂ) :
    ℂˣ × Multiplicative (ZMod 2) →* (TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) where
  toFun p := phiBetaHom lam p.1 * varphiEpsHom lam p.2
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, MonoidHom.map_one, MonoidHom.map_one]
    exact lieEquiv_mul_one _
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    have hcomm : phiBetaHom lam q.1 * varphiEpsHom lam p.2 =
        varphiEpsHom lam p.2 * phiBetaHom lam q.1 :=
      phiBetaHom_commute_varphiEps lam q.1 (zmod2EquivIntUnits p.2)
    calc
      (phiBetaHom lam p.1 * phiBetaHom lam q.1) *
          (varphiEpsHom lam p.2 * varphiEpsHom lam q.2)
          = phiBetaHom lam p.1 * (phiBetaHom lam q.1 * varphiEpsHom lam p.2) *
              varphiEpsHom lam q.2 := by simp [mul_assoc]
      _ = phiBetaHom lam p.1 * (varphiEpsHom lam p.2 * phiBetaHom lam q.1) *
              varphiEpsHom lam q.2 := by rw [hcomm]
      _ = (phiBetaHom lam p.1 * varphiEpsHom lam p.2) *
              (phiBetaHom lam q.1 * varphiEpsHom lam q.2) := by simp [mul_assoc]

@[simp]
lemma outerHom_generic_apply (lam : ℂ) (p : ℂˣ × Multiplicative (ZMod 2)) :
    outerHom_generic lam p = phiBetaHom lam p.1 * varphiEpsHom lam p.2 := by
  rfl

private lemma outerHom_negTwo_compat (p : ℂˣ × Multiplicative (ZMod 2)) :
    phiB_negTwoHom.comp (outerConjAct_negTwo p).toMonoidHom =
      (MulAut.conj (outerHom_generic (-2) p)).toMonoidHom.comp phiB_negTwoHom := by
  apply MonoidHom.ext; intro c
  change phiB_negTwo (((p.1 : ℂ) ^ 2 * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd) =
    (phiAut (-2) 0 1 p.1 * varphiEps (-2) (zmod2EquivIntUnits p.2)) *
      phiB_negTwo c.toAdd *
      (phiAut (-2) 0 1 p.1 * varphiEps (-2) (zmod2EquivIntUnits p.2))⁻¹
  calc phiB_negTwo (((p.1 : ℂ) ^ 2 * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd)
      = phiAut (-2) 0 1 p.1 * phiB_negTwo ((zmod2EquivIntUnits p.2 : ℂ) * c.toAdd) *
          (phiAut (-2) 0 1 p.1)⁻¹ := by rw [mul_assoc, phiAut_conj_phiB_negTwo]
    _ = phiAut (-2) 0 1 p.1 * (varphiEps (-2) (zmod2EquivIntUnits p.2) * phiB_negTwo c.toAdd *
          (varphiEps (-2) (zmod2EquivIntUnits p.2))⁻¹) * (phiAut (-2) 0 1 p.1)⁻¹ := by
        rw [varphiEps_conj_phiB_negTwo]
    _ = _ := by rw [mul_inv_rev]; simp only [mul_assoc]

/-- Outer embedding `OuterGroupNegTwo →* Aut(TwistedDeformSV (-2) 0)`. -/
noncomputable def outerHom_negTwo :
    OuterGroupNegTwo →* (TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) :=
  SemidirectProduct.lift phiB_negTwoHom (outerHom_generic (-2)) outerHom_negTwo_compat

@[simp]
lemma outerHom_negTwo_apply (x : OuterGroupNegTwo) :
    outerHom_negTwo x = phiB_negTwoHom x.left * outerHom_generic (-2) x.right := by
  rfl

private lemma outerHom_negOne_compat (p : ℂˣ × Multiplicative (ZMod 2)) :
    phiB_negOneHom.comp (outerConjAct_negOne p).toMonoidHom =
      (MulAut.conj (outerHom_generic (-1) p)).toMonoidHom.comp phiB_negOneHom := by
  apply MonoidHom.ext; intro c
  change phiB_negOne ((p.1 : ℂ) ^ 2 * c.toAdd) =
    (phiAut (-1) 0 1 p.1 * varphiEps (-1) (zmod2EquivIntUnits p.2)) *
      phiB_negOne c.toAdd *
      (phiAut (-1) 0 1 p.1 * varphiEps (-1) (zmod2EquivIntUnits p.2))⁻¹
  calc phiB_negOne ((p.1 : ℂ) ^ 2 * c.toAdd)
      = phiAut (-1) 0 1 p.1 * phiB_negOne c.toAdd * (phiAut (-1) 0 1 p.1)⁻¹ :=
          (phiAut_conj_phiB_negOne _ _ _).symm
    _ = phiAut (-1) 0 1 p.1 * (varphiEps (-1) (zmod2EquivIntUnits p.2) * phiB_negOne c.toAdd *
          (varphiEps (-1) (zmod2EquivIntUnits p.2))⁻¹) * (phiAut (-1) 0 1 p.1)⁻¹ := by
        rw [varphiEps_conj_phiB_negOne]
    _ = _ := by rw [mul_inv_rev]; simp only [mul_assoc]

/-- Outer embedding `OuterGroupNegOne →* Aut(TwistedDeformSV (-1) 0)`. -/
noncomputable def outerHom_negOne :
    OuterGroupNegOne →* (TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) :=
  SemidirectProduct.lift phiB_negOneHom (outerHom_generic (-1)) outerHom_negOne_compat

@[simp]
lemma outerHom_negOne_apply (x : OuterGroupNegOne) :
    outerHom_negOne x = phiB_negOneHom x.left * outerHom_generic (-1) x.right := by
  rfl

private lemma outerHom_one_compat (p : ℂˣ × Multiplicative (ZMod 2)) :
    psiE_oneHom.comp (outerConjAct_one p).toMonoidHom =
      (MulAut.conj (outerHom_generic 1 p)).toMonoidHom.comp psiE_oneHom := by
  apply MonoidHom.ext; intro c
  change psiE_one (((p.1 : ℂ) * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd) =
    (phiAut 1 0 1 p.1 * varphiEps 1 (zmod2EquivIntUnits p.2)) *
      psiE_one c.toAdd *
      (phiAut 1 0 1 p.1 * varphiEps 1 (zmod2EquivIntUnits p.2))⁻¹
  calc psiE_one (((p.1 : ℂ) * (zmod2EquivIntUnits p.2 : ℂ)) * c.toAdd)
      = phiAut 1 0 1 p.1 * psiE_one ((zmod2EquivIntUnits p.2 : ℂ) * c.toAdd) *
          (phiAut 1 0 1 p.1)⁻¹ := by rw [mul_assoc, phiAut_conj_psiE_one]
    _ = phiAut 1 0 1 p.1 * (varphiEps 1 (zmod2EquivIntUnits p.2) * psiE_one c.toAdd *
          (varphiEps 1 (zmod2EquivIntUnits p.2))⁻¹) * (phiAut 1 0 1 p.1)⁻¹ := by
        rw [varphiEps_conj_psiE_one]
    _ = _ := by rw [mul_inv_rev]; simp only [mul_assoc]

/-- Outer embedding `OuterGroupOne →* Aut(TwistedDeformSV 1 0)`. -/
noncomputable def outerHom_one :
    OuterGroupOne →* (TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) :=
  SemidirectProduct.lift psiE_oneHom (outerHom_generic 1) outerHom_one_compat

@[simp]
lemma outerHom_one_apply (x : OuterGroupOne) :
    outerHom_one x = psiE_oneHom x.left * outerHom_generic 1 x.right := by
  rfl

private lemma expAdI_apply_l {lam mu : ℂ} {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) (x : TwistedDeformSV lam mu) :
    (expAdI z hz x).l = x.l := by
  rw [expAdI_apply]
  have h1 : ⁅z, x⁆ ∈ idealI lam mu := by
    rw [← lie_skew]; exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hz)
  have h2 : ⁅z, ⁅z, x⁆⁆ ∈ idealI lam mu := by
    rw [← lie_skew]; exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hz)
  simp [mem_idealI_iff.mp h1, mem_idealI_iff.mp h2]

private lemma expAdI_basisY_zero_y {lam mu : ℂ} {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    (expAdI z hz (basisY lam mu 0)).y 0 = 1 := by
  rw [expAdI_apply]
  have h1 : ⁅z, basisY lam mu 0⁆ ∈ idealM lam mu :=
    lie_idealI_idealI_mem_idealM hz (basisY_mem_idealI 0)
  have h2 : ⁅z, ⁅z, basisY lam mu 0⁆⁆ ∈ idealM lam mu :=
    lie_idealI_idealI_mem_idealM hz (idealM_le_idealI h1)
  simp [(mem_idealM_iff.mp h1).2, (mem_idealM_iff.mp h2).2]

private lemma outer_extract_beta_u_of_mem_inn {lam : ℂ}
    {φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    (hφL : (φ (basisL lam 0 0)).l 0 = 1) (hφY : (φ (basisY lam 0 0)).y 0 = 1)
    {beta : ℂˣ} {u : Multiplicative (ZMod 2)}
    (hInn : φ * outerHom_generic lam (beta, u) ∈ innSubgroup lam 0) :
    beta = 1 ∧ u = 1 := by
  rw [mem_innSubgroup_iff_of_mu_eq_zero] at hInn
  obtain ⟨alpha, z, hz, hz_eq⟩ := hInn
  have hL : ((φ * outerHom_generic lam (beta, u)) (basisL lam 0 0)).l 0 = 1 := by
    rw [hz_eq]; simp [lieEquiv_mul_apply, expAdI_apply_l hz]
  have hY : ((φ * outerHom_generic lam (beta, u)) (basisY lam 0 0)).y 0 = 1 := by
    rw [hz_eq]; simp [lieEquiv_mul_apply, expAdI_basisY_zero_y hz]
  rw [lieEquiv_mul_apply, outerHom_generic_apply, lieEquiv_mul_apply, phiBetaHom_apply,
    varphiEpsHom_apply] at hL hY
  have hL' : (varphiEps lam (zmod2EquivIntUnits u)) (basisL lam 0 0) =
      (zmod2EquivIntUnits u : ℂ) • basisL lam 0 0 := by simp
  have hY' : (varphiEps lam (zmod2EquivIntUnits u)) (basisY lam 0 0) = basisY lam 0 0 := by simp
  rw [hL', map_smul, phiAut_basisL, Units.val_one, one_zpow, one_smul, map_smul, smul_l,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hφL, mul_one] at hL
  rw [hY', phiAut_basisY, zpow_zero, one_mul, map_smul, smul_y, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, hφY, mul_one] at hY
  refine ⟨Units.ext hY, zmod2EquivIntUnits.injective ?_⟩
  exact Units.ext (Int.cast_injective (α := ℂ) (by simpa using hL))

/-- Injectivity of `outerHom_generic lam`. -/
lemma outerHom_generic_injective (lam : ℂ) : Function.Injective (outerHom_generic lam) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨beta, u⟩ hker
  rw [MonoidHom.mem_ker] at hker
  have hInn : (1 : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
      outerHom_generic lam (beta, u) ∈ innSubgroup lam 0 := by
    rw [lieEquiv_one_mul, hker]; exact (innSubgroup lam 0).one_mem
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rfl

/-- Injectivity of `outerHom_negTwo`. -/
lemma outerHom_negTwo_injective : Function.Injective outerHom_negTwo := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨c, beta, u⟩ hker
  rw [MonoidHom.mem_ker, outerHom_negTwo_apply] at hker
  dsimp only at hker
  have hInn : phiB_negTwo c.toAdd * outerHom_generic (-2) (beta, u) ∈ innSubgroup (-2) 0 :=
    hker ▸ (innSubgroup (-2) 0).one_mem
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hker
  obtain rfl := phiB_negTwoHom_injective (hker.trans (map_one _).symm)
  rfl

/-- Injectivity of `outerHom_negOne`. -/
lemma outerHom_negOne_injective : Function.Injective outerHom_negOne := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨c, beta, u⟩ hker
  rw [MonoidHom.mem_ker, outerHom_negOne_apply] at hker
  dsimp only at hker
  have hInn : phiB_negOne c.toAdd * outerHom_generic (-1) (beta, u) ∈ innSubgroup (-1) 0 :=
    hker ▸ (innSubgroup (-1) 0).one_mem
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hker
  obtain rfl := phiB_negOneHom_injective (hker.trans (map_one _).symm)
  rfl

/-- Injectivity of `outerHom_one`. -/
lemma outerHom_one_injective : Function.Injective outerHom_one := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨e, beta, u⟩ hker
  rw [MonoidHom.mem_ker, outerHom_one_apply] at hker
  dsimp only at hker
  have hInn : psiE_one e.toAdd * outerHom_generic 1 (beta, u) ∈ innSubgroup 1 0 :=
    hker ▸ (innSubgroup 1 0).one_mem
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hker
  obtain rfl := psiE_oneHom_injective (hker.trans (map_one _).symm)
  rfl

private lemma finsupp_sum_if_add (f : ℤ →₀ ℂ) (b k : ℤ) (g : ℤ → ℂ → ℂ)
    (hg0 : ∀ i, g i 0 = 0) :
    (f.sum fun i a ↦ if i + b = k then g i a else 0) = g (k - b) (f (k - b)) := by
  rw [Finsupp.sum]
  by_cases hmem : k - b ∈ f.support
  · rw [Finset.sum_eq_single (k - b)]
    · simp
    · intro i _ hi; split_ifs with h <;> [omega; rfl]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem, hg0, Finset.sum_eq_zero]
    intro i hi; split_ifs with h
    · have : i = k - b := by omega
      subst this; exact absurd hi hmem
    · rfl

private lemma idealI_y_eq_zero_of_expAdI_basisY {lam : ℂ} {z : TwistedDeformSV lam 0}
    (hz : z ∈ idealI lam 0)
    (hY : ∀ k : ℤ, (expAdI z hz (basisY lam 0 (k + 1))).m (2 * k + 1) = 0) :
    z.y = 0 := by
  have hzl : z.l = 0 := mem_idealI_iff.mp hz
  ext k
  have ev := hY k
  rw [expAdI_apply] at ev
  have hyz : ⁅z, ⁅z, basisY lam 0 (k + 1)⁆⁆ = 0 := by
    have hzy_M : ⁅z, basisY lam 0 (k + 1)⁆ ∈ idealM lam 0 :=
      lie_idealI_idealI_mem_idealM hz (basisY_mem_idealI _)
    rw [← lie_skew]; exact neg_eq_zero.mpr (lie_idealM_idealI hzy_M hz)
  simp only [hyz, smul_zero, add_zero, add_m, Finsupp.coe_add, Pi.add_apply] at ev
  rw [lie_m_apply, hzl] at ev
  simp only [basisY_l, basisY_y, basisY_m, Finsupp.sum_zero_index, zero_add,
    Finsupp.coe_zero, Pi.zero_apply] at ev
  have hsingle : ∀ (i : ℤ) (a : ℂ),
      ((Finsupp.single (k + 1) (1 : ℂ)).sum fun j b ↦
        if i + j = 2 * k + 1 then a * b * ((j - i : ℤ) : ℂ) else 0) =
      if i + (k + 1) = 2 * k + 1 then a * 1 * (((k + 1 : ℤ) - i : ℤ) : ℂ) else 0 :=
    fun _ _ ↦ Finsupp.sum_single_index (by simp)
  simp_rw [hsingle] at ev
  rw [finsupp_sum_if_add z.y (k + 1) (2 * k + 1)
      (fun i a ↦ a * 1 * (((k + 1 : ℤ) - i : ℤ) : ℂ)) (fun _ ↦ by simp),
    show (z.m.sum fun (_ : ℤ) (_ : ℂ) ↦ (0 : ℂ)) = 0 from Finset.sum_const_zero, zero_add] at ev
  simpa [show 2 * k + 1 - (k + 1) = k by omega] using ev

private lemma expAdI_basisL_m_diag_of_mem_idealM {lam : ℂ} {z : TwistedDeformSV lam 0}
    (hzM : z ∈ idealM lam 0) (n : ℤ) :
    (expAdI z (idealM_le_idealI hzM) (basisL lam 0 n)).m n = lam * (n : ℂ) * z.m 0 := by
  have hz_eq := mem_idealM_iff.mp hzM
  rw [expAdI_apply]
  have hzz : ⁅z, ⁅z, basisL lam 0 n⁆⁆ = 0 := by
    have hzm_M : ⁅z, basisL lam 0 n⁆ ∈ idealM lam 0 := by
      rw [← lie_skew]; exact (idealM lam 0).neg_mem ((idealM lam 0).lie_mem hzM)
    exact lie_idealM_idealI hzM (idealM_le_idealI hzm_M)
  simp only [hzz, smul_zero, add_zero, add_m, basisL_m, zero_add]
  rw [lie_m_apply, hz_eq.1, hz_eq.2]
  simp only [basisL_l, basisL_y, basisL_m, Finsupp.sum_zero_index, add_zero, zero_add]
  have hsingle : ∀ (i : ℤ) (a : ℂ),
      ((Finsupp.single n (1 : ℂ)).sum fun j b ↦
        if i + j = n then a * b * -((i : ℂ) - lam * j + 2 * 0) else 0) =
      if i + n = n then a * 1 * -((i : ℂ) - lam * n + 2 * 0) else 0 :=
    fun _ _ ↦ Finsupp.sum_single_index (by simp)
  simp_rw [hsingle]
  rw [finsupp_sum_if_add z.m n n
    (fun i a ↦ a * 1 * -((i : ℂ) - lam * n + 2 * 0)) (fun _ ↦ by simp)]
  simp only [sub_self, Int.cast_zero, mul_zero, add_zero, zero_sub, neg_neg, mul_one]
  ring

private lemma expAdI_basisY_zero_m_zero {lam : ℂ} {z : TwistedDeformSV lam 0}
    (hz : z ∈ idealI lam 0) :
    (expAdI z hz (basisY lam 0 0)).m 0 = 0 := by
  rw [expAdI_apply]
  have h1 : ⁅z, basisY lam 0 0⁆ ∈ idealM lam 0 :=
    lie_idealI_idealI_mem_idealM hz (basisY_mem_idealI 0)
  have h2 : ⁅z, ⁅z, basisY lam 0 0⁆⁆ = 0 := by
    rw [← lie_skew]; exact neg_eq_zero.mpr (lie_idealM_idealI h1 hz)
  simp only [h2, smul_zero, add_zero, add_m, basisY_m, zero_add]
  rw [lie_m_apply, mem_idealI_iff.mp hz]
  simp only [basisY_l, basisY_y, basisY_m, Finsupp.sum_zero_index, zero_add]
  have hsingle : ∀ (i : ℤ) (a : ℂ),
      ((Finsupp.single (0 : ℤ) (1 : ℂ)).sum fun j b ↦
        if i + j = 0 then a * b * ((j - i : ℤ) : ℂ) else 0) =
      if i + 0 = 0 then a * 1 * (((0 : ℤ) - i : ℤ) : ℂ) else 0 :=
    fun _ _ ↦ Finsupp.sum_single_index (by simp)
  simp_rw [hsingle]
  rw [show (z.m.sum fun (_ : ℤ) (_ : ℂ) ↦ (0 : ℂ)) = 0 from Finset.sum_const_zero, zero_add,
    finsupp_sum_if_add z.y 0 0 (fun i a ↦ a * 1 * (((0 : ℤ) - i : ℤ) : ℂ)) (fun _ ↦ by simp)]
  simp

private lemma innSubgroup_zero_m2_eq_two_mul_m1 {lam : ℂ}
    {φ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    (hInn : φ ∈ innSubgroup lam 0)
    (hL1 : (φ (basisL lam 0 1)).l 1 = 1)
    (hY : ∀ k : ℤ, (φ (basisY lam 0 (k + 1))).m (2 * k + 1) = 0) :
    (φ (basisL lam 0 2)).m 2 = 2 * (φ (basisL lam 0 1)).m 1 := by
  rw [mem_innSubgroup_iff_of_mu_eq_zero] at hInn
  obtain ⟨alpha, z, hz, hz_eq⟩ := hInn
  have halpha : (alpha : ℂ) = 1 := by
    have ev := congrArg (fun f ↦ (f (basisL lam 0 1)).l 1) hz_eq
    simpa [hL1, lieEquiv_mul_apply, phiAut_l, expAdI_apply_l hz] using ev.symm
  obtain rfl : alpha = 1 := Units.ext halpha
  simp only [phiAut_one, lieEquiv_one_mul] at hz_eq
  have hzy : z.y = 0 := idealI_y_eq_zero_of_expAdI_basisY hz fun k ↦ by
    have ev := congrArg (fun f ↦ (f (basisY lam 0 (k + 1))).m (2 * k + 1)) hz_eq
    simpa [hY k] using ev.symm
  have hzM : z ∈ idealM lam 0 := mem_idealM_iff.mpr ⟨mem_idealI_iff.mp hz, hzy⟩
  have hM1 := congrArg (fun f ↦ (f (basisL lam 0 1)).m 1) hz_eq
  have hM2 := congrArg (fun f ↦ (f (basisL lam 0 2)).m 2) hz_eq
  rw [expAdI_basisL_m_diag_of_mem_idealM hzM 1] at hM1
  rw [expAdI_basisL_m_diag_of_mem_idealM hzM 2] at hM2
  rw [hM1, hM2]
  push_cast
  ring

/-- Disjointness of `innSubgroup lam mu` and `(phiAutHom lam mu).range` when `μ ≠ 0`. -/
lemma disjoint_inn_phiAut {lam mu : ℂ} (hmu : mu ≠ 0) :
    Disjoint (innSubgroup lam mu) (phiAutHom lam mu).range := by
  rw [Subgroup.disjoint_def]
  rintro σ hInn ⟨⟨alpha, beta⟩, rfl⟩
  rw [mem_innSubgroup_iff_of_mu_ne_zero hmu] at hInn
  obtain ⟨z, hz, hz_eq⟩ := hInn
  have hL1 := congrArg (fun f ↦ (f (basisL lam mu 1)).l 1) hz_eq
  simp only [phiAutHom_apply, phiAut_l, basisL_l, Finsupp.single_eq_same, mul_one, zpow_one,
    expAdI_apply_l hz] at hL1
  have hY0 := congrArg (fun f ↦ (f (basisY lam mu 0)).y 0) hz_eq
  simp only [phiAutHom_apply, phiAut_y, zpow_zero, one_mul, basisY_y, Finsupp.single_eq_same,
    mul_one, expAdI_basisY_zero_y hz] at hY0
  obtain rfl : alpha = 1 := Units.ext hL1
  obtain rfl : beta = 1 := Units.ext hY0
  exact map_one _

/-- Disjointness of `innSubgroup lam 0` and `(outerHom_generic lam).range`. -/
lemma disjoint_inn_outerGeneric (lam : ℂ) :
    Disjoint (innSubgroup lam 0) (outerHom_generic lam).range := by
  rw [Subgroup.disjoint_def]
  rintro σ hInn ⟨⟨beta, u⟩, rfl⟩
  have hInn' : (1 : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
      outerHom_generic lam (beta, u) ∈ innSubgroup lam 0 := by rwa [lieEquiv_one_mul]
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn'
  exact map_one _

/-- Disjointness of `innSubgroup (-2) 0` and `outerHom_negTwo.range`. -/
lemma disjoint_inn_outerNegTwo :
    Disjoint (innSubgroup (-2) 0) outerHom_negTwo.range := by
  rw [Subgroup.disjoint_def]
  rintro σ hInn ⟨⟨c, beta, u⟩, rfl⟩
  rw [outerHom_negTwo_apply] at hInn ⊢
  dsimp only at hInn ⊢
  change phiB_negTwo c.toAdd * outerHom_generic (-2) (beta, u) ∈ innSubgroup (-2) 0 at hInn
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hInn ⊢
  change phiB_negTwo c.toAdd ∈ innSubgroup (-2) 0 at hInn
  have hrel := innSubgroup_zero_m2_eq_two_mul_m1 hInn (by simp) (fun k ↦ by simp)
  have hrel' : c.toAdd * (2 : ℂ) ^ 3 = 2 * c.toAdd := by simpa using hrel
  have hc : c.toAdd = 0 := by linear_combination hrel' / 6
  obtain rfl : c = 1 := Multiplicative.toAdd.injective (hc.trans toAdd_one.symm)
  exact map_one _

/-- Disjointness of `innSubgroup (-1) 0` and `outerHom_negOne.range`. -/
lemma disjoint_inn_outerNegOne :
    Disjoint (innSubgroup (-1) 0) outerHom_negOne.range := by
  rw [Subgroup.disjoint_def]
  rintro σ hInn ⟨⟨c, beta, u⟩, rfl⟩
  rw [outerHom_negOne_apply] at hInn ⊢
  dsimp only at hInn ⊢
  change phiB_negOne c.toAdd * outerHom_generic (-1) (beta, u) ∈ innSubgroup (-1) 0 at hInn
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hInn ⊢
  change phiB_negOne c.toAdd ∈ innSubgroup (-1) 0 at hInn
  have hrel := innSubgroup_zero_m2_eq_two_mul_m1 hInn (by simp) (fun k ↦ by simp)
  have hrel' : c.toAdd * (2 : ℂ) ^ 2 = 2 * c.toAdd := by simpa using hrel
  have hc : c.toAdd = 0 := by linear_combination hrel' / 2
  obtain rfl : c = 1 := Multiplicative.toAdd.injective (hc.trans toAdd_one.symm)
  exact map_one _

/-- Disjointness of `innSubgroup 1 0` and `outerHom_one.range`. -/
lemma disjoint_inn_outerOne :
    Disjoint (innSubgroup 1 0) outerHom_one.range := by
  rw [Subgroup.disjoint_def]
  rintro σ hInn ⟨⟨e, beta, u⟩, rfl⟩
  rw [outerHom_one_apply] at hInn ⊢
  dsimp only at hInn ⊢
  change psiE_one e.toAdd * outerHom_generic 1 (beta, u) ∈ innSubgroup 1 0 at hInn
  obtain ⟨rfl, rfl⟩ := outer_extract_beta_u_of_mem_inn (by simp) (by simp) hInn
  rw [show ((1 : ℂˣ), (1 : Multiplicative (ZMod 2))) = 1 from rfl,
    MonoidHom.map_one, mul_one] at hInn ⊢
  rw [mem_innSubgroup_iff_of_mu_eq_zero] at hInn
  obtain ⟨alpha, z, hz, hz_eq⟩ := hInn
  have hM0 := congrArg (fun f ↦ (f (basisY 1 0 0)).m 0) hz_eq
  change (psiE_one e.toAdd (basisY 1 0 0)).m 0 =
    (phiAut 1 0 alpha 1 (expAdI z hz (basisY 1 0 0))).m 0 at hM0
  simp only [psiE_one_basisY, add_m, basisY_m, smul_m, basisM_m, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, zero_add, Finsupp.single_eq_same, mul_one, phiAut_m, zpow_zero,
    Units.val_one, one_pow, one_mul, expAdI_basisY_zero_m_zero hz] at hM0
  obtain rfl : e = 1 := Multiplicative.toAdd.injective (hM0.trans toAdd_one.symm)
  exact map_one _

end OuterGroups

/-! ### 3. Semidirect-product classification (Theorem 3.4) and non-vacuity -/

section Classification

private def conjActOfNormal {G Q : Type*} [Group G] [Group Q] {N : Subgroup G}
    (hNorm : N.Normal) (out : Q →* G) : Q →* MulAut N where
  toFun q :=
    { toFun := fun n ↦ ⟨out q * (n : G) * (out q)⁻¹, hNorm.conj_mem n.1 n.2 (out q)⟩
      invFun := fun n ↦ ⟨(out q)⁻¹ * (n : G) * out q, hNorm.conj_mem' n.1 n.2 (out q)⟩
      left_inv := fun n ↦ Subtype.ext (by group)
      right_inv := fun n ↦ Subtype.ext (by group)
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext n; simp
  map_mul' q₁ q₂ := by ext n; simp [mul_assoc, mul_inv_rev]

private lemma conjActOfNormal_apply_coe {G Q : Type*} [Group G] [Group Q] {N : Subgroup G}
    (hNorm : N.Normal) (out : Q →* G) (q : Q) (n : N) :
    ((conjActOfNormal hNorm out q n : N) : G) = out q * (n : G) * (out q)⁻¹ :=
  rfl

/-- Conjugation action of `ℂˣ × ℂˣ` on `innSubgroup lam mu` when `μ ≠ 0`. -/
noncomputable def autConjAct_mu_ne_zero {lam mu : ℂ} (hmu : mu ≠ 0) :
    ℂˣ × ℂˣ →* MulAut (innSubgroup lam mu) :=
  conjActOfNormal (innSubgroup_normal_of_mu_ne_zero hmu) (phiAutHom lam mu)

/-- Conjugation action of `ℂˣ × Multiplicative (ZMod 2)` on `innSubgroup lam 0` (`λ ≠ 0`). -/
noncomputable def autConjAct_mu_zero_generic {lam : ℂ} (hlam : lam ≠ 0) :
    ℂˣ × Multiplicative (ZMod 2) →* MulAut (innSubgroup lam 0) :=
  conjActOfNormal (innSubgroup_normal_of_mu_eq_zero hlam) (outerHom_generic lam)

/-- Conjugation action of `OuterGroupNegTwo` on `innSubgroup (-2) 0`. -/
noncomputable def autConjAct_negTwo :
    OuterGroupNegTwo →* MulAut (innSubgroup (-2) 0) :=
  conjActOfNormal (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_negTwo

/-- Conjugation action of `OuterGroupNegOne` on `innSubgroup (-1) 0`. -/
noncomputable def autConjAct_negOne :
    OuterGroupNegOne →* MulAut (innSubgroup (-1) 0) :=
  conjActOfNormal (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_negOne

/-- Conjugation action of `OuterGroupOne` on `innSubgroup 1 0`. -/
noncomputable def autConjAct_one :
    OuterGroupOne →* MulAut (innSubgroup 1 0) :=
  conjActOfNormal (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_one

@[simp]
lemma autConjAct_mu_ne_zero_apply_coe {lam mu : ℂ} (hmu : mu ≠ 0) (q : ℂˣ × ℂˣ)
    (n : innSubgroup lam mu) :
    ((autConjAct_mu_ne_zero hmu q n : innSubgroup lam mu) :
        TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) =
      phiAutHom lam mu q * (n : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) *
        (phiAutHom lam mu q)⁻¹ := by
  rfl

@[simp]
lemma autConjAct_mu_zero_generic_apply_coe {lam : ℂ} (hlam : lam ≠ 0)
    (q : ℂˣ × Multiplicative (ZMod 2)) (n : innSubgroup lam 0) :
    ((autConjAct_mu_zero_generic hlam q n : innSubgroup lam 0) :
        TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) =
      outerHom_generic lam q * (n : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
        (outerHom_generic lam q)⁻¹ := by
  rfl

@[simp]
lemma autConjAct_negTwo_apply_coe (q : OuterGroupNegTwo) (n : innSubgroup (-2) 0) :
    ((autConjAct_negTwo q n : innSubgroup (-2) 0) :
        TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) =
      outerHom_negTwo q * (n : TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) *
        (outerHom_negTwo q)⁻¹ := by
  rfl

@[simp]
lemma autConjAct_negOne_apply_coe (q : OuterGroupNegOne) (n : innSubgroup (-1) 0) :
    ((autConjAct_negOne q n : innSubgroup (-1) 0) :
        TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) =
      outerHom_negOne q * (n : TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) *
        (outerHom_negOne q)⁻¹ := by
  rfl

@[simp]
lemma autConjAct_one_apply_coe (q : OuterGroupOne) (n : innSubgroup 1 0) :
    ((autConjAct_one q n : innSubgroup 1 0) :
        TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) =
      outerHom_one q * (n : TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) *
        (outerHom_one q)⁻¹ := by
  rfl

private noncomputable def semidirectMulEquivOfDecomp {G Q : Type*} [Group G] [Group Q]
    {N : Subgroup G} (hNorm : N.Normal) (out : Q →* G) (houtInj : Function.Injective out)
    (hDisj : Disjoint N out.range)
    (hSurj : ∀ σ : G, ∃ (θ : N) (q : Q), σ = (θ : G) * out q) :
    G ≃* (N ⋊[conjActOfNormal hNorm out] Q) :=
  let fwd : (N ⋊[conjActOfNormal hNorm out] Q) →* G :=
    SemidirectProduct.lift N.subtype out fun q ↦ by
      ext n; exact conjActOfNormal_apply_coe hNorm out q n
  have hBij : Function.Bijective fwd := by
    refine ⟨?_, fun σ ↦ ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨θ, q⟩ hker
      rw [MonoidHom.mem_ker] at hker
      change (θ : G) * out q = 1 at hker
      have hq_mem : out q ∈ N := by
        have hinv : out q = ((θ⁻¹ : N) : G) := eq_inv_of_mul_eq_one_right hker
        rw [hinv]; exact θ⁻¹.2
      have hq1 : out q = 1 := Subgroup.disjoint_def.mp hDisj hq_mem ⟨q, rfl⟩
      obtain rfl : q = 1 := houtInj (hq1.trans (map_one out).symm)
      rw [map_one, mul_one] at hker
      obtain rfl : θ = 1 := Subtype.ext hker
      rfl
    · obtain ⟨θ, q, rfl⟩ := hSurj σ
      exact ⟨⟨θ, q⟩, rfl⟩
  (MulEquiv.ofBijective fwd hBij).symm

private lemma surj_of_right_unip_decomp {lam : ℂ}
    {act : ℂˣ × Multiplicative (ZMod 2) →* MulAut (Multiplicative ℂ)}
    {unip : Multiplicative ℂ →* (TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0)}
    (hcompat : ∀ p, unip.comp (act p).toMonoidHom =
      (MulAut.conj (outerHom_generic lam p)).toMonoidHom.comp unip)
    {σ : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0}
    {θ : innSubgroup lam 0} {beta : ℂˣ} {eps : ℤˣ} {b : ℂ}
    (hσ : σ = (θ : _) * phiAut lam 0 1 beta * varphiEps lam eps *
      unip (Multiplicative.ofAdd b)) :
    ∃ (θ' : innSubgroup lam 0)
      (q : Multiplicative ℂ ⋊[act] (ℂˣ × Multiplicative (ZMod 2))),
      σ = (θ' : _) * SemidirectProduct.lift unip (outerHom_generic lam) hcompat q := by
  let p : ℂˣ × Multiplicative (ZMod 2) := (beta, zmod2EquivIntUnits.symm eps)
  let c : Multiplicative ℂ := act p (Multiplicative.ofAdd b)
  have hconj := congrArg (fun f : Multiplicative ℂ →* _ ↦ f (Multiplicative.ofAdd b))
    (hcompat p)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
  have hmul : unip c * outerHom_generic lam p =
      outerHom_generic lam p * unip (Multiplicative.ofAdd b) := by
    rw [hconj, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨θ, ⟨c, p⟩, ?_⟩
  rw [hσ]
  change _ = (θ : _) * (unip c * outerHom_generic lam p)
  rw [hmul, outerHom_generic_apply, phiBetaHom_apply, varphiEpsHom_apply]
  simp [p, mul_assoc]

/-- Explicit semidirect-product isomorphism for `Aut(TwistedDeformSV lam mu)` with
`innSubgroup lam mu ⋊ (ℂˣ × ℂˣ)` when `μ ≠ 0` under `ValidParams lam mu`. -/
noncomputable def autMulEquiv_of_mu_ne_zero {lam mu : ℂ} (hValid : ValidParams lam mu)
    (hmu : mu ≠ 0) :
    (TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
      (innSubgroup lam mu ⋊[autConjAct_mu_ne_zero hmu] (ℂˣ × ℂˣ)) :=
  semidirectMulEquivOfDecomp (innSubgroup_normal_of_mu_ne_zero hmu) (phiAutHom lam mu)
    (phiAutHom_injective lam mu) (disjoint_inn_phiAut hmu) fun σ ↦
      let ⟨θ, alpha, beta, hσ⟩ := aut_decomp_of_mu_ne_zero hValid hmu σ
      ⟨θ, (alpha, beta), hσ⟩

/-- Explicit semidirect-product isomorphism for `Aut(TwistedDeformSV (-2) 0)` with
`innSubgroup (-2) 0 ⋊ OuterGroupNegTwo`. -/
noncomputable def autMulEquiv_negTwo :
    (TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) ≃*
      (innSubgroup (-2) 0 ⋊[autConjAct_negTwo] OuterGroupNegTwo) :=
  semidirectMulEquivOfDecomp (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_negTwo
    outerHom_negTwo_injective disjoint_inn_outerNegTwo fun σ ↦
      let ⟨_, _, _, _, hσ⟩ := aut_decomp_negTwo σ
      surj_of_right_unip_decomp outerHom_negTwo_compat hσ

/-- Explicit semidirect-product isomorphism for `Aut(TwistedDeformSV (-1) 0)` with
`innSubgroup (-1) 0 ⋊ OuterGroupNegOne`. -/
noncomputable def autMulEquiv_negOne :
    (TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) ≃*
      (innSubgroup (-1) 0 ⋊[autConjAct_negOne] OuterGroupNegOne) :=
  semidirectMulEquivOfDecomp (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_negOne
    outerHom_negOne_injective disjoint_inn_outerNegOne fun σ ↦
      let ⟨_, _, _, _, hσ⟩ := aut_decomp_negOne σ
      surj_of_right_unip_decomp outerHom_negOne_compat hσ

/-- Explicit semidirect-product isomorphism for `Aut(TwistedDeformSV 1 0)` with
`innSubgroup 1 0 ⋊ OuterGroupOne`. -/
noncomputable def autMulEquiv_one :
    (TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) ≃*
      (innSubgroup 1 0 ⋊[autConjAct_one] OuterGroupOne) :=
  semidirectMulEquivOfDecomp (innSubgroup_normal_of_mu_eq_zero (by norm_num)) outerHom_one
    outerHom_one_injective disjoint_inn_outerOne fun σ ↦
      let ⟨_, _, _, _, hσ⟩ := aut_decomp_one σ
      surj_of_right_unip_decomp outerHom_one_compat hσ

/-- Explicit semidirect-product isomorphism for `Aut(TwistedDeformSV lam 0)` when
`λ ∉ {-2, -1, 0, 1}`. -/
noncomputable def autMulEquiv_mu_zero_generic {lam : ℂ} (hlam : lam ≠ 0) (hm2 : lam ≠ -2)
    (hm1 : lam ≠ -1) (hp1 : lam ≠ 1) :
    (TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) ≃*
      (innSubgroup lam 0 ⋊[autConjAct_mu_zero_generic hlam] (ℂˣ × Multiplicative (ZMod 2))) :=
  semidirectMulEquivOfDecomp (innSubgroup_normal_of_mu_eq_zero hlam) (outerHom_generic lam)
    (outerHom_generic_injective lam) (disjoint_inn_outerGeneric lam) fun σ ↦ by
      obtain ⟨θ, beta, eps, hσ⟩ := aut_decomp_generic hlam hm2 hm1 hp1 σ
      refine ⟨θ, (beta, zmod2EquivIntUnits.symm eps), ?_⟩
      rw [hσ, outerHom_generic_apply]
      simp [mul_assoc]

@[simp]
lemma autMulEquiv_of_mu_ne_zero_symm_apply {lam mu : ℂ} (hValid : ValidParams lam mu)
    (hmu : mu ≠ 0) (x : innSubgroup lam mu ⋊[autConjAct_mu_ne_zero hmu] (ℂˣ × ℂˣ)) :
    (autMulEquiv_of_mu_ne_zero hValid hmu).symm x =
      (x.left : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) *
        phiAutHom lam mu x.right := by
  rfl

@[simp]
lemma autMulEquiv_negTwo_symm_apply
    (x : innSubgroup (-2) 0 ⋊[autConjAct_negTwo] OuterGroupNegTwo) :
    autMulEquiv_negTwo.symm x =
      (x.left : TwistedDeformSV (-2) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-2) 0) *
        outerHom_negTwo x.right := by
  rfl

@[simp]
lemma autMulEquiv_negOne_symm_apply
    (x : innSubgroup (-1) 0 ⋊[autConjAct_negOne] OuterGroupNegOne) :
    autMulEquiv_negOne.symm x =
      (x.left : TwistedDeformSV (-1) 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV (-1) 0) *
        outerHom_negOne x.right := by
  rfl

@[simp]
lemma autMulEquiv_one_symm_apply
    (x : innSubgroup 1 0 ⋊[autConjAct_one] OuterGroupOne) :
    autMulEquiv_one.symm x =
      (x.left : TwistedDeformSV 1 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV 1 0) *
        outerHom_one x.right := by
  rfl

@[simp]
lemma autMulEquiv_mu_zero_generic_symm_apply {lam : ℂ} (hlam : lam ≠ 0) (hm2 : lam ≠ -2)
    (hm1 : lam ≠ -1) (hp1 : lam ≠ 1)
    (x : innSubgroup lam 0 ⋊[autConjAct_mu_zero_generic hlam] (ℂˣ × Multiplicative (ZMod 2))) :
    (autMulEquiv_mu_zero_generic hlam hm2 hm1 hp1).symm x =
      (x.left : TwistedDeformSV lam 0 ≃ₗ⁅ℂ⁆ TwistedDeformSV lam 0) *
        outerHom_generic lam x.right := by
  rfl

/-- Full semidirect-product classification of `Aut(TwistedDeformSV lam mu)` under
`ValidParams lam mu` across all five parameter regimes over the normal subgroup
`innSubgroup lam mu`, with trivial center `Subgroup.center = ⊥`. -/
theorem automorphism_classification {lam mu : ℂ} (hValid : ValidParams lam mu) :
    (innSubgroup lam mu).Normal ∧
    Subgroup.center (TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) = ⊥ ∧
    (∀ hmu : mu ≠ 0,
      Nonempty ((TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
        (innSubgroup lam mu ⋊[autConjAct_mu_ne_zero hmu] (ℂˣ × ℂˣ)))) ∧
    (mu = 0 ∧ lam = -2 →
      Nonempty ((TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
        (innSubgroup (-2) 0 ⋊[autConjAct_negTwo] OuterGroupNegTwo))) ∧
    (mu = 0 ∧ lam = -1 →
      Nonempty ((TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
        (innSubgroup (-1) 0 ⋊[autConjAct_negOne] OuterGroupNegOne))) ∧
    (mu = 0 ∧ lam = 1 →
      Nonempty ((TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
        (innSubgroup 1 0 ⋊[autConjAct_one] OuterGroupOne))) ∧
    (∀ h : mu = 0 ∧ lam ≠ -2 ∧ lam ≠ -1 ∧ lam ≠ 1,
      Nonempty ((TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) ≃*
        (innSubgroup lam 0 ⋊[autConjAct_mu_zero_generic
          (hValid.lam_ne_zero_of_mu_eq_zero h.1)] (ℂˣ × Multiplicative (ZMod 2))))) :=
  ⟨innSubgroup_normal hValid,
   center_aut_eq_bot lam mu,
   fun hmu ↦ ⟨autMulEquiv_of_mu_ne_zero hValid hmu⟩,
   by rintro ⟨rfl, rfl⟩; exact ⟨autMulEquiv_negTwo⟩,
   by rintro ⟨rfl, rfl⟩; exact ⟨autMulEquiv_negOne⟩,
   by rintro ⟨rfl, rfl⟩; exact ⟨autMulEquiv_one⟩,
   by rintro ⟨rfl, hm2, hm1, hp1⟩
      exact ⟨autMulEquiv_mu_zero_generic (hValid.lam_ne_zero_of_mu_eq_zero rfl) hm2 hm1 hp1⟩⟩

/-! #### Non-vacuity and nontrivial semidirect actions across all 5 regimes -/

private lemma expAdI_congr {lam mu : ℂ} {x y : TwistedDeformSV lam mu}
    (hx : x ∈ idealI lam mu) (hy : y ∈ idealI lam mu) (hxy : x = y) :
    expAdI x hx = expAdI y hy := by
  subst hxy; rfl

private lemma expAdI_basisY_zero_smul_ne {lam mu : ℂ} {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂) :
    expAdI (c₁ • basisY lam mu 0) ((idealI lam mu).smul_mem c₁ (basisY_mem_idealI 0)) ≠
      expAdI (c₂ • basisY lam mu 0) ((idealI lam mu).smul_mem c₂ (basisY_mem_idealI 0)) := by
  intro heq
  have ev := congrArg (fun f ↦ (f (basisY lam mu 1)).m 1) heq
  have hzero : ∀ c : ℂ, ⁅c • basisY lam mu 0, ⁅c • basisY lam mu 0, basisY lam mu 1⁆⁆ = 0 := by
    intro c
    have hm : ⁅c • basisY lam mu 0, basisY lam mu 1⁆ ∈ idealM lam mu :=
      lie_idealI_idealI_mem_idealM ((idealI lam mu).smul_mem c (basisY_mem_idealI 0))
        (basisY_mem_idealI 1)
    rw [← lie_skew]
    exact neg_eq_zero.mpr (lie_idealM_idealI hm ((idealI lam mu).smul_mem c (basisY_mem_idealI 0)))
  rw [expAdI_apply, expAdI_apply, hzero c₁, hzero c₂] at ev
  simp only [smul_lie, lie_basisY_basisY, zero_add, sub_zero, Int.cast_one, one_smul,
    smul_zero, add_zero, add_m, basisY_m, smul_m, basisM_m, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_eq_same, mul_one] at ev
  exact hne ev

private lemma expAdI_basisY_zero_conj_phiBeta_ne (lam mu : ℂ) :
    let two : ℂˣ := Units.mk0 2 two_ne_zero
    let n : innSubgroup lam mu :=
      ⟨expAdI (basisY lam mu 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩
    phiAut lam mu 1 two * (n : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) *
      (phiAut lam mu 1 two)⁻¹ ≠ n := by
  intro two n h
  have h1 : (phiAut lam mu 1 two) (basisY lam mu 0) = (2 : ℂ) • basisY lam mu 0 := by simp [two]
  have hconj := conj_expAdI (phiAut lam mu 1 two) (basisY_mem_idealI 0 (lam := lam) (mu := mu))
  have h2 := expAdI_congr ((lieEquiv_preserves_idealI (phiAut lam mu 1 two)).mpr
    (basisY_mem_idealI 0)) ((idealI lam mu).smul_mem 2 (basisY_mem_idealI 0)) h1
  rw [h2] at hconj
  rw [hconj] at h
  exact expAdI_basisY_zero_smul_ne (by norm_num : (2 : ℂ) ≠ 1) (by simpa only [one_smul] using h)

private lemma semidirect_nonabelian_of_act_ne {N Q : Type*} [Group N] [Group Q]
    {act : Q →* MulAut N} {n : N} {q : Q} (hact : act q n ≠ n) :
    SemidirectProduct.inr (φ := act) q * SemidirectProduct.inl (φ := act) n ≠
      SemidirectProduct.inl (φ := act) n * SemidirectProduct.inr (φ := act) q := by
  intro h
  have hl := congrArg SemidirectProduct.left h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inr,
    show (SemidirectProduct.inr (φ := act) q).left = 1 from rfl,
    show (SemidirectProduct.inl (φ := act) n).right = 1 from rfl,
    one_mul, map_one, mul_one] at hl
  exact hact hl

/-- Non-vacuity across all 5 parameter regimes `(1, 1/3)`, `(-2, 0)`, `(-1, 0)`, `(1, 0)`, and
`(2, 0)`: each satisfies `ValidParams`, and realizes nontrivial non-abelian outer/semidirect
conjugation actions on `innSubgroup` (and within `OuterGroupNegTwo`, `OuterGroupNegOne`, and
`OuterGroupOne`). -/
theorem automorphism_nonVacuity :
    (∃ hValid : ValidParams (1 : ℂ) (1 / 3 : ℂ),
      ∃ hmu : (1 / 3 : ℂ) ≠ 0,
      ∃ (n : innSubgroup 1 (1 / 3)) (q : ℂˣ × ℂˣ),
        autConjAct_mu_ne_zero hmu q n ≠ n ∧
        SemidirectProduct.inr (φ := autConjAct_mu_ne_zero hmu) q *
          SemidirectProduct.inl (φ := autConjAct_mu_ne_zero hmu) n ≠
        SemidirectProduct.inl (φ := autConjAct_mu_ne_zero hmu) n *
          SemidirectProduct.inr (φ := autConjAct_mu_ne_zero hmu) q) ∧
    (ValidParams (-2 : ℂ) 0 ∧
      (∃ (c : Multiplicative ℂ) (p : ℂˣ × Multiplicative (ZMod 2)),
        outerConjAct_negTwo p c ≠ c ∧
        SemidirectProduct.inr (φ := outerConjAct_negTwo) p *
          SemidirectProduct.inl (φ := outerConjAct_negTwo) c ≠
        SemidirectProduct.inl (φ := outerConjAct_negTwo) c *
          SemidirectProduct.inr (φ := outerConjAct_negTwo) p) ∧
      (∃ (n : innSubgroup (-2) 0) (q : OuterGroupNegTwo),
        autConjAct_negTwo q n ≠ n)) ∧
    (ValidParams (-1 : ℂ) 0 ∧
      (∃ (c : Multiplicative ℂ) (p : ℂˣ × Multiplicative (ZMod 2)),
        outerConjAct_negOne p c ≠ c ∧
        SemidirectProduct.inr (φ := outerConjAct_negOne) p *
          SemidirectProduct.inl (φ := outerConjAct_negOne) c ≠
        SemidirectProduct.inl (φ := outerConjAct_negOne) c *
          SemidirectProduct.inr (φ := outerConjAct_negOne) p) ∧
      (∃ (n : innSubgroup (-1) 0) (q : OuterGroupNegOne),
        autConjAct_negOne q n ≠ n)) ∧
    (ValidParams (1 : ℂ) 0 ∧
      (∃ (c : Multiplicative ℂ) (p : ℂˣ × Multiplicative (ZMod 2)),
        outerConjAct_one p c ≠ c ∧
        SemidirectProduct.inr (φ := outerConjAct_one) p *
          SemidirectProduct.inl (φ := outerConjAct_one) c ≠
        SemidirectProduct.inl (φ := outerConjAct_one) c *
          SemidirectProduct.inr (φ := outerConjAct_one) p) ∧
      (∃ (n : innSubgroup 1 0) (q : OuterGroupOne),
        autConjAct_one q n ≠ n)) ∧
    (ValidParams (2 : ℂ) 0 ∧ (2 : ℂ) ≠ -2 ∧ (2 : ℂ) ≠ -1 ∧ (2 : ℂ) ≠ 1 ∧
      ∃ (n : innSubgroup 2 0) (q : ℂˣ × Multiplicative (ZMod 2)),
        autConjAct_mu_zero_generic (by norm_num) q n ≠ n) := by
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have hV_third : ValidParams (1 : ℂ) (1 / 3 : ℂ) := by
    right; intro k hk
    have hkZ : 3 * k = 2 := Int.cast_injective (α := ℂ) (by push_cast; linear_combination -3 * hk)
    omega
  refine ⟨⟨hV_third, by norm_num, ?_⟩, ⟨Or.inl ⟨rfl, by norm_num⟩, ?_, ?_⟩,
    ⟨Or.inl ⟨rfl, by norm_num⟩, ?_, ?_⟩, ⟨Or.inl ⟨rfl, by norm_num⟩, ?_, ?_⟩,
    ⟨Or.inl ⟨rfl, by norm_num⟩, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · refine ⟨⟨expAdI (basisY 1 (1 / 3) 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩,
      (1, two), fun h ↦ expAdI_basisY_zero_conj_phiBeta_ne 1 (1 / 3) (congrArg Subtype.val h),
      semidirect_nonabelian_of_act_ne fun h ↦
        expAdI_basisY_zero_conj_phiBeta_ne 1 (1 / 3) (congrArg Subtype.val h)⟩
  · have hne : outerConjAct_negTwo (two, 1) (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
      intro h; have ha := congrArg Multiplicative.toAdd h
      simp [two] at ha; norm_num at ha
    exact ⟨Multiplicative.ofAdd 1, (two, 1), hne, semidirect_nonabelian_of_act_ne hne⟩
  · refine ⟨⟨expAdI (basisY (-2) 0 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩,
      ⟨1, (two, 1)⟩, fun h ↦ ?_⟩
    exact expAdI_basisY_zero_conj_phiBeta_ne (-2) 0 (by
      simpa [MonoidHom.map_one, lieEquiv_mul_one, lieEquiv_one_mul] using congrArg Subtype.val h)
  · have hne : outerConjAct_negOne (two, 1) (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
      intro h; have ha := congrArg Multiplicative.toAdd h
      simp [two] at ha; norm_num at ha
    exact ⟨Multiplicative.ofAdd 1, (two, 1), hne, semidirect_nonabelian_of_act_ne hne⟩
  · refine ⟨⟨expAdI (basisY (-1) 0 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩,
      ⟨1, (two, 1)⟩, fun h ↦ ?_⟩
    exact expAdI_basisY_zero_conj_phiBeta_ne (-1) 0 (by
      simpa [MonoidHom.map_one, lieEquiv_mul_one, lieEquiv_one_mul] using congrArg Subtype.val h)
  · have hne : outerConjAct_one (two, 1) (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
      intro h; have ha := congrArg Multiplicative.toAdd h
      simp [two] at ha
    exact ⟨Multiplicative.ofAdd 1, (two, 1), hne, semidirect_nonabelian_of_act_ne hne⟩
  · refine ⟨⟨expAdI (basisY 1 0 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩,
      ⟨1, (two, 1)⟩, fun h ↦ ?_⟩
    exact expAdI_basisY_zero_conj_phiBeta_ne 1 0 (by
      simpa [MonoidHom.map_one, lieEquiv_mul_one, lieEquiv_one_mul] using congrArg Subtype.val h)
  · refine ⟨⟨expAdI (basisY 2 0 0) (basisY_mem_idealI 0), expAdI_mem_innSubgroup _⟩,
      (two, 1), fun h ↦ ?_⟩
    exact expAdI_basisY_zero_conj_phiBeta_ne 2 0 (by simpa using congrArg Subtype.val h)

end Classification

end TwistedDeformSV

end Papers.arxiv_1005_5506
