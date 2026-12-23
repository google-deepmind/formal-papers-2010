/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Abelian extensions of `ℚ` and cyclotomic integers

The paper moves freely between "`ℚ(α)` is an abelian extension of `ℚ`" (the form in which the
theorem of Etingof, Nikshych and Ostrik is stated, Theorem 3.0.6) and "`α` lies in a cyclotomic
field" (the form used by the arithmetic of Sections 4 to 9). As recalled at the start of
Section 2, the two are equivalent by the Kronecker-Weber theorem.

## Main definitions

* `IsAbelianOverRat α`: `α` is algebraic over `ℚ` and `ℚ(α)/ℚ` is an abelian Galois extension.

## Main results

* `isAbelianOverRat_iff_exists_mem_cyclotomic`: `ℚ(α)/ℚ` is abelian if and only if `α ∈ ℚ(ζ_n)`
  for some `n ≥ 1` (Kronecker-Weber).
* `isCyclotomicInt_iff_isIntegral_and_isAbelianOverRat`: the cyclotomic integers are exactly the
  algebraic integers generating an abelian extension of `ℚ`.

## Implementation notes

The Kronecker-Weber theorem is used in the form `TauCeti.ClassFieldTheory.kroneckerWeber`: an
abelian number field embeds in a cyclotomic field.
-/

public section

open Complex

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-- A complex number `α` generates a finite abelian extension of `ℚ`: `α` is algebraic over `ℚ`
and `ℚ(α)/ℚ` is an abelian Galois extension. -/
def IsAbelianOverRat (α : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ))

lemma isAbelianOverRat_iff {α : ℂ} :
    IsAbelianOverRat α ↔
      IsAlgebraic ℚ α ∧ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) := Iff.rfl

/-- **Kronecker-Weber theorem**, for a complex number: if `α : ℂ` is algebraic over `ℚ` and
`ℚ(α)/ℚ` is abelian, then `α ∈ ℚ(ζ_n)` for some `n ≥ 1`. -/
theorem exists_mem_cyclotomic_of_isAbelianOverRat {α : ℂ} (hα : IsAbelianOverRat α) :
    ∃ n : ℕ, 0 < n ∧ α ∈ Complex.cyclotomicIntermediateField n := by
  rcases hα with ⟨halg, hab⟩
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : NumberField E := ⟨⟩
  have : IsAbelianGalois ℚ E := hab
  obtain ⟨n, hn, ⟨φ⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber E
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let eCyc := IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ)
    (Complex.cyclotomicIntermediateField n)
  let ψ : E →ₐ[ℚ] ℂ := (Complex.cyclotomicIntermediateField n).val.comp (eCyc.toAlgHom.comp φ)
  have hαE : α ∈ E := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)
  have hmin : minpoly ℚ (ψ ⟨α, hαE⟩) = minpoly ℚ α :=
    (minpoly.algHom_eq ψ ψ.injective ⟨α, hαE⟩).trans
      (minpoly.algHom_eq E.val E.val.injective ⟨α, hαE⟩).symm
  exact ⟨n, Nat.pos_of_ne_zero hn, mem_cyclotomic_of_mem_rootSet (eCyc (φ ⟨α, hαE⟩)).property
    (hmin ▸ (isGaloisConjugate_iff_mem_rootSet halg).mp (IsGaloisConjugate.refl halg))⟩

/-- The converse of Kronecker-Weber: every element of `ℚ(ζ_n)` (`n > 0`) generates a finite
abelian extension of `ℚ`. -/
theorem isAbelianOverRat_of_mem_cyclotomic {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hmem : α ∈ Complex.cyclotomicIntermediateField n) : IsAbelianOverRat α := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  exact ⟨(Algebra.IsIntegral.isIntegral (⟨α, hmem⟩ : K)).map K.val |>.isAlgebraic,
    IsAbelianGalois.of_algHom (IntermediateField.inclusion
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)))⟩

/-- **Kronecker-Weber characterization**: `ℚ(α)/ℚ` is a finite abelian extension if and only if
`α ∈ ℚ(ζ_n)` for some `n ≥ 1`. -/
theorem isAbelianOverRat_iff_exists_mem_cyclotomic (α : ℂ) :
    IsAbelianOverRat α ↔ ∃ n : ℕ, 0 < n ∧ α ∈ Complex.cyclotomicIntermediateField n :=
  ⟨exists_mem_cyclotomic_of_isAbelianOverRat, fun ⟨_, hn, hmem⟩ =>
    isAbelianOverRat_of_mem_cyclotomic hn hmem⟩

/-- An algebraic integer generating an abelian extension of `ℚ` is a cyclotomic integer. -/
theorem isCyclotomicInt_of_isIntegral_of_isAbelianOverRat {α : ℂ}
    (hint : IsIntegral ℤ α) (hab : IsAbelianOverRat α) : IsCyclotomicInt α :=
  isCyclotomicInt_iff.mpr ⟨hint, exists_mem_cyclotomic_of_isAbelianOverRat hab⟩

/-- A complex number is a cyclotomic integer if and only if it is an algebraic integer
generating an abelian extension of `ℚ`. -/
theorem isCyclotomicInt_iff_isIntegral_and_isAbelianOverRat (α : ℂ) :
    IsCyclotomicInt α ↔ IsIntegral ℤ α ∧ IsAbelianOverRat α := by
  rw [isCyclotomicInt_iff, isAbelianOverRat_iff_exists_mem_cyclotomic]

/-- Rational numbers generate the trivial (abelian) extension of `ℚ`. -/
lemma isAbelianOverRat_of_ratCast (q : ℚ) : IsAbelianOverRat (q : ℂ) :=
  isAbelianOverRat_of_mem_cyclotomic Nat.one_pos
    ((Complex.cyclotomicIntermediateField 1).algebraMap_mem q)

lemma isAbelianOverRat_zero : IsAbelianOverRat 0 := by simpa using isAbelianOverRat_of_ratCast 0

lemma isAbelianOverRat_of_intCast (n : ℤ) : IsAbelianOverRat (n : ℂ) := by
  simpa using isAbelianOverRat_of_ratCast (n : ℚ)

end Papers.arxiv_1004_0665
