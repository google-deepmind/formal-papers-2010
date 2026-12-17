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

public import Papers.arxiv_1004_0665.CyclotomicInteger.AbelianOverRat
public import Papers.arxiv_1004_0665.CyclotomicInteger.Kronecker
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Vieta
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.RepresentationTheory.LinearCharacter.Tensor
import TauCeti.RingTheory.Semisimple.Star
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Dimensions in fusion categories are cyclotomic integers

This file covers the fusion-category half of Section 3 of the paper: the arithmetic input from
fusion categories (Theorem 3.0.6) and its first consequence (Lemma 3.0.8).

Theorem 3.0.6 is a theorem of Etingof, Nikshych and Ostrik (*On fusion categories*,
Corollary 8.53): for a fusion category `C` over `ℂ`, a dimension function `f : K₀(C) → ℂ` and an
object `X`, the field `ℚ(f(X))` is an abelian extension of `ℚ`. **This theorem is not proved
here.** Its conclusion for a given category `C` is the proposition `ENOCyclotomic C`, and the
results below that depend on it take `ENOCyclotomic C` as an explicit hypothesis. In this
formalization that hypothesis appears in Lemmas 3.0.7 and 3.0.8 and in Theorems 1.0.1, 1.0.3 and
1.0.8 (and Corollary 10.1.10). The arithmetic Theorem 1.0.5 and Lemma 3.0.9 do not use it.

## Main definitions

* `ENOCyclotomic C`: the conclusion of Theorem 3.0.6 for `C`, namely that `f([X])` generates an
  abelian extension of `ℚ` for every ring homomorphism `f : SplitK0 C →+* ℂ` and every `X : C`.

## Main results

All of these assume `ENOCyclotomic C`.

* `ENOCyclotomic.isCyclotomicInt`: `f([X])` is a cyclotomic integer.
* `ENOCyclotomic.frobeniusPerronDim_isCyclotomicInt`,
  `ENOCyclotomic.frobeniusPerronDim_isTotallyReal`: the Frobenius-Perron dimension `FP(X)` is a
  totally real cyclotomic integer.
* `ENOCyclotomic.house_frobeniusPerronDim`: `house (FP(X)) = FP(X)`, that is, no Galois conjugate
  of `FP(X)` exceeds it in absolute value.
* `frobeniusPerronDim_eq_two_or_two_cos_of_le_two`: Lemma 3.0.8. If `FP(X) ≤ 2` then `FP(X) = 2`
  or `FP(X) = 2 cos(π/n)` for some `n ≥ 2`.

Not depending on any hypothesis:

* `enoCyclotomic_fdRepUnit`: `ENOCyclotomic` holds for the category of finite-dimensional vector
  spaces `FDRep ℂ Unit`, so the hypothesis is satisfiable.
* `enoCyclotomic_fdRepZModTwo`: `ENOCyclotomic` holds for `FDRep ℂ C₂`, the representations of the
  cyclic group of order 2, which has two simple classes (the unit and the sign representation).
* `frobeniusPerronDim_biprod_unit_ne_two_cos`: in `FDRep ℂ Unit`, `FP(𝟙 ⊞ 𝟙) = 2`, which is not of
  the form `2 cos(π/n)`.

## Implementation notes

Lemma 3.0.8 as printed concludes `FP(X) = 2 cos(π/n)` and omits the boundary value `2`, which
does occur (`frobeniusPerronDim_biprod_unit_ne_two_cos`). The Lean statement includes it.

## References

* P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. 162 (2005)
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### The Etingof-Nikshych-Ostrik hypothesis -/

/-- The conclusion of **Theorem 3.0.6** (Etingof, Nikshych and Ostrik, *On fusion categories*,
Corollary 8.53) for the category `C`: for every ring homomorphism `f : SplitK0 C →+* ℂ` (a
dimension function) and every object `X : C`, the number `f([X])` is algebraic and `ℚ(f([X]))/ℚ`
is an abelian Galois extension.

This is a proposition about `C`, not a theorem: the result of Etingof, Nikshych and Ostrik that
it holds for every fusion category over `ℂ` is not formalized. Statements that rely on that
result take `ENOCyclotomic C` as a hypothesis. -/
def ENOCyclotomic (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [EssentiallySmall.{w} C] : Prop :=
  ∀ (f : SplitK0.{w} C →+* ℂ) (X : C), IsAbelianOverRat (f (SplitK0.of X))

section FusionTheorems

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [IsFusionCategory ℂ C] in
/-- Unfolding of `ENOCyclotomic`: for every dimension function `f` and object `X`, the value
`f([X])` generates an abelian extension of `ℚ`. -/
theorem ENOCyclotomic.isAbelianOverRat (hENO : ENOCyclotomic.{u, v, w} C)
    (f : SplitK0.{w} C →+* ℂ) (X : C) : IsAbelianOverRat (f (SplitK0.of X)) :=
  hENO f X

/-- Under `ENOCyclotomic C`, the value `f([X])` of any dimension function `f` on any object `X`
of a fusion category `C` is a cyclotomic integer: it is an algebraic integer because `K₀(C)` is
a finitely generated `ℤ`-module, and it lies in a cyclotomic field by the Kronecker-Weber
theorem. -/
theorem ENOCyclotomic.isCyclotomicInt (hENO : ENOCyclotomic.{u, v, w} C)
    (f : SplitK0.{w} C →+* ℂ) (X : C) : IsCyclotomicInt (f (SplitK0.of X)) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  exact isCyclotomicInt_of_isIntegral_of_isAbelianOverRat
    (SplitK0.isIntegral_ringHom_apply f (SplitK0.of X)) (hENO f X)

/-- Under `ENOCyclotomic C`, `FP(X)` is a cyclotomic integer for every object `X : C`. -/
theorem ENOCyclotomic.frobeniusPerronDim_isCyclotomicInt (hENO : ENOCyclotomic.{u, v, w} C)
    (X : C) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    IsCyclotomicInt (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  let f : SplitK0.{w} C →+* ℂ := Complex.ofRealHom.comp (SplitK0.frobeniusPerronChar.{w} ℂ C)
  simpa [f, SplitK0.frobeniusPerronChar_of] using hENO.isCyclotomicInt f X

/-- Under `ENOCyclotomic C`, `FP(X)` is totally real for every object `X : C`. -/
theorem ENOCyclotomic.frobeniusPerronDim_isTotallyReal (hENO : ENOCyclotomic.{u, v, w} C)
    (X : C) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    IsTotallyReal (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  obtain ⟨n, hn, hmem⟩ := (hENO.frobeniusPerronDim_isCyclotomicInt X).exists_mem_cyclotomic
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact isTotallyReal_of_mem_cyclotomic_of_im_zero hmem (Complex.ofReal_im _)

/-- Under `ENOCyclotomic C`, `house (FP(X)) = FP(X)` for every object `X : C`: every Galois
conjugate of `FP(X)` is the value at `[X]` of another dimension function, and every dimension
function is bounded in absolute value by `FP`. -/
theorem ENOCyclotomic.house_frobeniusPerronDim (hENO : ENOCyclotomic.{u, v, w} C) (X : C) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    house (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) = TauCeti.frobeniusPerronDim.{w} ℂ X := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have hcyc := hENO.frobeniusPerronDim_isCyclotomicInt X
  have halg := hcyc.isAlgebraic
  obtain ⟨n, hn, hmem⟩ := hcyc.exists_mem_cyclotomic
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine le_antisymm ((house_le_iff halg).mpr fun z hz => ?_) (by
    have hle := self_norm_le_house halg
    rwa [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (TauCeti.frobeniusPerronDim_nonneg.{w} ℂ X)] at hle)
  have hz' : z ∈ conjFinset (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) :=
    (mem_conjFinset_iff halg).mpr hz
  rw [← image_cyclotomicRingHom_eq_conjFinset hmem] at hz'
  rcases Finset.mem_image.mp hz' with ⟨u, _, rfl⟩
  let ψ : SplitK0.{w} C →+* ℂ := (Complex.cyclotomicRingHom n u).comp
    (Complex.ofRealHom.comp (SplitK0.frobeniusPerronChar.{w} ℂ C))
  have hψ : ψ (SplitK0.of X) =
      Complex.cyclotomicRingHom n u (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) := by
    simp [ψ, SplitK0.frobeniusPerronChar_of]
  rw [← hψ]; exact SplitK0.norm_ringHom_of_le_frobeniusPerronDim.{w} ℂ ψ X

/-! ### Lemma 3.0.8: Frobenius-Perron dimensions at most 2 -/

/-- **Lemma 3.0.8.** Let `C` be a fusion category over `ℂ` satisfying `ENOCyclotomic C`. If
`X : C` has `FP(X) ≤ 2`, then `FP(X) = 2` or `FP(X) = 2 cos(π/n)` for some integer `n ≥ 2`.

The paper states the conclusion as `FP(X) = 2 cos(π/n)` only. The value `2` is not of that form
and does occur (see `frobeniusPerronDim_biprod_unit_ne_two_cos`), so it is listed separately
here. -/
theorem frobeniusPerronDim_eq_two_or_two_cos_of_le_two (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hle :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X ≤ 2) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    TauCeti.frobeniusPerronDim.{w} ℂ X = 2 ∨
      ∃ n : ℕ, 2 ≤ n ∧ TauCeti.frobeniusPerronDim.{w} ℂ X = 2 * Real.cos (Real.pi / n) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have hho := hENO.house_frobeniusPerronDim X
  have hcases := house_eq_two_or_two_cos_of_le_two (hENO.frobeniusPerronDim_isCyclotomicInt X)
    (Complex.ofReal_im _) (hho.le.trans hle)
  rwa [hho] at hcases

/-- **Lemma 3.0.8**, strict form: under `ENOCyclotomic C`, if `FP(X) < 2` then
`FP(X) = 2 cos(π/n)` for some integer `n ≥ 2`. -/
theorem frobeniusPerronDim_eq_two_cos_of_lt_two (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hlt :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X < 2) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    ∃ n : ℕ, 2 ≤ n ∧ TauCeti.frobeniusPerronDim.{w} ℂ X = 2 * Real.cos (Real.pi / n) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  rcases frobeniusPerronDim_eq_two_or_two_cos_of_le_two hENO X hlt.le with h2 | hcos
  · linarith
  · exact hcos

end FusionTheorems

/-! ### Examples: `ENOCyclotomic` is satisfiable -/

section NonVacuity

/-- The category `FDRep ℂ Unit` of finite-dimensional complex vector spaces is a fusion category
over `ℂ`. -/
noncomputable scoped instance instIsFusionCategoryFDRepUnit : IsFusionCategory ℂ (FDRep ℂ Unit) :=
  IsFusionCategory.of_isAlgClosed ℂ (FDRep ℂ Unit)
    inferInstance inferInstance (fun _ _ => inferInstance)

/-- `FDRep ℂ Unit` has a single simple object up to isomorphism, the unit. -/
lemma simpleClasses_fdRepUnit_eq_unit (S : SimpleClasses (FDRep ℂ Unit)) :
    S = SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit)) := by
  have : Subsingleton (ConjClasses Unit) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a; obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hcard : Nat.card (SimpleClasses (FDRep ℂ Unit)) = 1 := by
    rw [FDRep.card_simpleClasses_eq_card_conjClasses (k := ℂ) (G := Unit)]; exact Nat.card_unique
  have : Subsingleton (SimpleClasses (FDRep ℂ Unit)) :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact Subsingleton.elim _ _

/-- `ENOCyclotomic` holds for the category `FDRep ℂ Unit` of finite-dimensional vector spaces:
its Grothendieck ring is `ℤ`, so every dimension function takes integer values. In particular the
hypothesis `ENOCyclotomic C` is satisfiable. -/
theorem enoCyclotomic_fdRepUnit : ENOCyclotomic.{1, 0, 0} (FDRep ℂ Unit) := by
  intro f X
  let _ : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  have hval : f (SplitK0.of X) = (((SplitK0.simpleBasis.{0} (FDRep ℂ Unit)).repr (SplitK0.of X)
      (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit))) : ℤ) : ℂ) := by
    conv_lhs => rw [((SplitK0.simpleBasis.{0} (FDRep ℂ Unit)).sum_repr (SplitK0.of X)).symm]
    rw [map_sum, Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit)))]
    · rw [← SplitK0.one_eq_simpleBasis, zsmul_eq_mul, mul_one, map_intCast]
    · intro S _ hne; exact absurd (simpleClasses_fdRepUnit_eq_unit S) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval]; exact isAbelianOverRat_of_intCast _

/-- The boundary case of Lemma 3.0.8 occurs: in `FDRep ℂ Unit` the object `X = 𝟙 ⊞ 𝟙` has
`FP(X) = 2`, and `2 ≠ 2 cos(π/n)` for every nonzero integer `n`. -/
theorem frobeniusPerronDim_biprod_unit_ne_two_cos :
    TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) = 2 ∧
      ∀ n : ℤ, n ≠ 0 →
        TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) ≠
          2 * Real.cos (Real.pi / (n : ℝ)) := by
  have hdim : TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) = 2 := by
    rw [TauCeti.frobeniusPerronDim_biprod, TauCeti.frobeniusPerronDim_tensorUnit]; norm_num
  exact ⟨hdim, fun n hn => by
    have h := house_two_ne_two_cos_pi_div n hn; rw [house_two] at h; rwa [hdim]⟩

/-! ### Representations of the cyclic group of order 2

`C₂ = Multiplicative (ZMod 2)`. The category `FDRep ℂ C₂` has two simple classes, the unit `𝟙`
and the sign representation `σ`, with `σ ⊗ σ ≅ 𝟙`. -/

local notation "C₂" => Multiplicative (ZMod 2)

/-- The category `FDRep ℂ C₂` of finite-dimensional complex representations of the cyclic group
of order 2 is a fusion category over `ℂ`. -/
noncomputable scoped instance instIsFusionCategoryFDRepZModTwo :
    IsFusionCategory ℂ (FDRep ℂ C₂) :=
  IsFusionCategory.of_isAlgClosed ℂ (FDRep ℂ C₂)
    inferInstance inferInstance (fun _ _ => inferInstance)

/-- The sign character `C₂ →* ℂˣ`, sending the generator to `-1`. -/
noncomputable def signCharZModTwo : C₂ →* ℂˣ :=
  (zmodMonoidHomEquiv 2 ℂˣ).symm ⟨-1, by norm_num⟩

private lemma signCharZModTwo_ne_one : signCharZModTwo ≠ 1 := fun h => by
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  rw [signCharZModTwo, zmodMonoidHomEquiv_symm_apply] at this
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) this
  norm_num [ZMod.val_one] at h2

private lemma signCharZModTwo_mul_self : signCharZModTwo * signCharZModTwo = 1 := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [MonoidHom.mul_apply, MonoidHom.one_apply, signCharZModTwo, zmodMonoidHomEquiv_symm_apply,
    ← pow_add, ← two_mul, pow_mul]
  ext; norm_num

/-- The sign representation `σ` of `C₂`: the line `ℂ` on which the generator acts by `-1`. -/
noncomputable def signRepZModTwo : FDRep ℂ C₂ := FDRep.ofLinearCharacter signCharZModTwo

instance instSimpleSignRepZModTwo : Simple signRepZModTwo :=
  FDRep.simple_ofLinearCharacter _

/-- The sign representation has Frobenius-Perron dimension `1`. -/
lemma frobeniusPerronDim_signRepZModTwo :
    TauCeti.frobeniusPerronDim.{0} ℂ signRepZModTwo = 1 := by
  rw [FDRep.frobeniusPerronDim_eq_finrank, signRepZModTwo, FDRep.finrank_ofLinearCharacter,
    Nat.cast_one]

/-- The sign representation is not isomorphic to the unit. -/
lemma classOf_unit_ne_classOf_signRepZModTwo :
    SimpleClasses.classOf (𝟙_ (FDRep ℂ C₂)) ≠ SimpleClasses.classOf signRepZModTwo := by
  rw [Ne, SimpleClasses.classOf_eq_iff_nonempty_iso]
  rintro ⟨e⟩
  have h : Nonempty (signRepZModTwo ≅ 𝟙_ (FDRep ℂ C₂)) := ⟨e.symm⟩
  rw [signRepZModTwo, ← FDRep.ofLinearCharacter_one,
    FDRep.nonempty_iso_ofLinearCharacter_iff] at h
  exact signCharZModTwo_ne_one h

private lemma card_simpleClasses_fdRepZModTwo : Nat.card (SimpleClasses (FDRep ℂ C₂)) = 2 := by
  rw [FDRep.card_simpleClasses_eq_card_conjClasses (k := ℂ) (G := C₂),
    Nat.card_congr ConjClasses.mkEquiv.symm]
  simp

/-- `FDRep ℂ C₂` has exactly two simple classes, the unit and the sign representation. -/
lemma simpleClasses_fdRepZModTwo_cases (S : SimpleClasses (FDRep ℂ C₂)) :
    S = SimpleClasses.classOf (𝟙_ (FDRep ℂ C₂)) ∨ S = SimpleClasses.classOf signRepZModTwo := by
  classical
  by_contra h
  push Not at h
  let _ : Fintype (SimpleClasses (FDRep ℂ C₂)) := Fintype.ofFinite _
  have h3 : ({SimpleClasses.classOf (𝟙_ (FDRep ℂ C₂)), SimpleClasses.classOf signRepZModTwo, S} :
      Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨classOf_unit_ne_classOf_signRepZModTwo, h.1.symm⟩
  have hle := Finset.card_le_univ
    ({SimpleClasses.classOf (𝟙_ (FDRep ℂ C₂)), SimpleClasses.classOf signRepZModTwo, S} :
      Finset _)
  rw [h3, Fintype.card_eq_nat_card, card_simpleClasses_fdRepZModTwo] at hle
  omega

/-- `[σ] * [σ] = 1` in `K₀(FDRep ℂ C₂)`. -/
lemma of_signRepZModTwo_mul_self :
    SplitK0.of signRepZModTwo * SplitK0.of signRepZModTwo =
      (1 : SplitK0.{0} (FDRep ℂ C₂)) := by
  rw [SplitK0.of_mul_of, SplitK0.one_def]
  exact SplitK0.of_congr (FDRep.ofLinearCharacterTensorIsoOfMulEqOne signCharZModTwo_mul_self)

/-- The basis element of `K₀(FDRep ℂ C₂)` at the class of `σ` is `[σ]`. -/
lemma simpleBasis_classOf_signRepZModTwo :
    SplitK0.simpleBasis.{0} (FDRep ℂ C₂) (SimpleClasses.classOf signRepZModTwo) =
      SplitK0.of signRepZModTwo := by
  rw [SplitK0.simpleBasis_apply]
  exact SplitK0.of_congr ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp
    (SimpleClasses.classOf_repr _)).some

/-- `ENOCyclotomic` holds for `FDRep ℂ C₂`, a fusion category with two simple classes: the basis
of `K₀` is `{1, [σ]}` with `[σ]² = 1`, so every dimension function sends `[σ]` to `±1` and takes
integer values. -/
theorem enoCyclotomic_fdRepZModTwo : ENOCyclotomic.{1, 0, 0} (FDRep ℂ C₂) := by
  intro f X
  let _ : Fintype (SimpleClasses (FDRep ℂ C₂)) := Fintype.ofFinite _
  have hbasis : ∀ S, ∃ n : ℤ, f (SplitK0.simpleBasis.{0} (FDRep ℂ C₂) S) = n := by
    intro S
    rcases simpleClasses_fdRepZModTwo_cases S with rfl | rfl
    · exact ⟨1, by rw [← SplitK0.one_eq_simpleBasis, map_one, Int.cast_one]⟩
    · rw [simpleBasis_classOf_signRepZModTwo]
      have hsq : f (SplitK0.of signRepZModTwo) * f (SplitK0.of signRepZModTwo) = 1 := by
        rw [← map_mul, of_signRepZModTwo_mul_self, map_one]
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exact ⟨1, by rw [h, Int.cast_one]⟩
      · exact ⟨-1, by rw [h, Int.cast_neg, Int.cast_one]⟩
  choose n hn using hbasis
  have hval : f (SplitK0.of X) = ((∑ S, (SplitK0.simpleBasis.{0} (FDRep ℂ C₂)).repr
      (SplitK0.of X) S * n S : ℤ) : ℂ) := by
    conv_lhs => rw [((SplitK0.simpleBasis.{0} (FDRep ℂ C₂)).sum_repr (SplitK0.of X)).symm]
    rw [map_sum]; push_cast
    exact Finset.sum_congr rfl fun S _ => by rw [map_zsmul, hn, zsmul_eq_mul]
  rw [hval]; exact isAbelianOverRat_of_intCast _

end NonVacuity

end Papers.arxiv_1004_0665
