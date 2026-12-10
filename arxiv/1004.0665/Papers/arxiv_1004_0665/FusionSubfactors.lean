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

public import Papers.arxiv_1004_0665.KroneckerCosine
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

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
import TauCeti.RingTheory.Semisimple.Star
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Section 3 & Section 1 Applications: Fusion Categories and Subfactors

Formalization of Section 3 and the Section 1 application bridges of Calegari–Morrison–Snyder
(arXiv:1004.0665v2):
- Abelian extensions of `ℚ` & Kronecker–Weber (`IsAbelianOverRat`, `isCyclotomicInt_iff_...`).
- Multi-matrix algebras & multiplicity-one eigenvalues of `complexGrothendieckAlgebra C`.
- Theorem 3.0.6 (`ENOCyclotomic`) & Lemma 3.0.7 (`lemma_graphcyclo`, obstruction form).
- Lemmas 3.0.8 (`lemma_joe1`, sharp at `FP(X) = 2`) & 3.0.9 (`lemma_joe2`, exact with `n ≥ 1`).
- Theorems 1.0.1 (`theorem_fusion`), 1.0.8 (`theorem_submain`), & 1.0.3 (`theorem_graphs`), plus
  unconditional non-vacuity witnesses on `FDRep ℂ Unit`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### 1. Abelian Extensions of `ℚ` and the Kronecker–Weber Bridge -/

/-- A complex number `α` generates a finite abelian extension of `ℚ`: `α` is algebraic over `ℚ`
and `ℚ(α)/ℚ` is an abelian Galois extension. -/
def IsAbelianOverRat (α : ℂ) : Prop :=
  IsAlgebraic ℚ α ∧ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ))

lemma isAbelianOverRat_iff {α : ℂ} :
    IsAbelianOverRat α ↔
      IsAlgebraic ℚ α ∧ IsAbelianGalois ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) := Iff.rfl

/-- **Kronecker–Weber bridge (forward)**: if `α ∈ ℂ` is algebraic over `ℚ` and `ℚ(α)/ℚ` is
abelian, then `α ∈ ℚ(ζ_n)` for some `n ≥ 1`. -/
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

/-- **Kronecker–Weber bridge (converse)**: every element of `ℚ(ζ_n)` (`n > 0`) generates a
finite abelian extension of `ℚ`. -/
theorem isAbelianOverRat_of_mem_cyclotomic {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hmem : α ∈ Complex.cyclotomicIntermediateField n) : IsAbelianOverRat α := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K := Complex.cyclotomicIntermediateField n
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  exact ⟨(Algebra.IsIntegral.isIntegral (⟨α, hmem⟩ : K)).map K.val |>.isAlgebraic,
    IsAbelianGalois.of_algHom (IntermediateField.inclusion
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)))⟩

/-- **Kronecker–Weber characterization**: `ℚ(α)/ℚ` is a finite abelian extension iff
`α ∈ ℚ(ζ_n)` for some `n ≥ 1`. -/
theorem isAbelianOverRat_iff_exists_mem_cyclotomic (α : ℂ) :
    IsAbelianOverRat α ↔ ∃ n : ℕ, 0 < n ∧ α ∈ Complex.cyclotomicIntermediateField n :=
  ⟨exists_mem_cyclotomic_of_isAbelianOverRat, fun ⟨_, hn, hmem⟩ =>
    isAbelianOverRat_of_mem_cyclotomic hn hmem⟩

/-- An algebraic integer generating an abelian extension of `ℚ` is a cyclotomic integer. -/
theorem isCyclotomicInt_of_isIntegral_of_isAbelianOverRat {α : ℂ}
    (hint : IsIntegral ℤ α) (hab : IsAbelianOverRat α) : IsCyclotomicInt α :=
  isCyclotomicInt_iff.mpr ⟨hint, exists_mem_cyclotomic_of_isAbelianOverRat hab⟩

/-- Characterization of cyclotomic integers via integrality and abelianity over `ℚ`. -/
theorem isCyclotomicInt_iff_isIntegral_and_isAbelianOverRat (α : ℂ) :
    IsCyclotomicInt α ↔ IsIntegral ℤ α ∧ IsAbelianOverRat α := by
  rw [isCyclotomicInt_iff, isAbelianOverRat_iff_exists_mem_cyclotomic]

lemma isAbelianOverRat_of_ratCast (q : ℚ) : IsAbelianOverRat (q : ℂ) :=
  isAbelianOverRat_of_mem_cyclotomic Nat.one_pos
    ((Complex.cyclotomicIntermediateField 1).algebraMap_mem q)

lemma isAbelianOverRat_zero : IsAbelianOverRat 0 := by simpa using isAbelianOverRat_of_ratCast 0
lemma isAbelianOverRat_of_intCast (n : ℤ) : IsAbelianOverRat (n : ℂ) := by
  simpa using isAbelianOverRat_of_ratCast (n : ℚ)

/-! ### 2. Multi-Matrix Algebras and Multiplicity-One Eigenvalues -/

private noncomputable def kerMatrixLmulEquiv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (μ : ℂ) :
    LinearMap.ker (Algebra.lmul ℂ (Matrix (Fin d) (Fin d) ℂ) M - μ • 1) ≃ₗ[ℂ]
      (Fin d → LinearMap.ker ((M - μ • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin)) where
  toFun Y j := ⟨fun i => Y.val i j, by
    rw [LinearMap.mem_ker]; ext i
    have hY : M * Y.val - μ • Y.val = 0 := LinearMap.mem_ker.mp Y.property
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] using congrFun (congrFun hY i) j⟩
  invFun f := ⟨Matrix.of fun i j => (f j).val i, by
    rw [LinearMap.mem_ker]
    -- Unfold `Algebra.lmul` and scalar action on `Matrix.of`.
    change M * Matrix.of (fun i j => (f j).val i) - μ • Matrix.of (fun i j => (f j).val i) = 0
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] using congrFun (LinearMap.mem_ker.mp (f j).property) i⟩
  left_inv Y := by ext i j; rfl
  right_inv f := by ext j i; rfl
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl

private noncomputable def kerPiLmulEquiv {k : ℕ} {B : Fin k → Type*}
    [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)] (x : ∀ i, B i) (μ : ℂ) :
    LinearMap.ker (Algebra.lmul ℂ (∀ i, B i) x - μ • 1) ≃ₗ[ℂ]
      ∀ i, LinearMap.ker (Algebra.lmul ℂ (B i) (x i) - μ • 1) where
  toFun Y i := ⟨Y.val i, LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp Y.property) i)⟩
  invFun f := ⟨fun i => (f i).val,
    LinearMap.mem_ker.mpr (funext fun i => LinearMap.mem_ker.mp (f i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def kerAlgEquivLmulEquiv {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (x : A) (μ : ℂ) :
    LinearMap.ker (Algebra.lmul ℂ A x - μ • 1) ≃ₗ[ℂ]
      LinearMap.ker (Algebra.lmul ℂ B (e x) - μ • 1) where
  toFun y := ⟨e y.val, LinearMap.mem_ker.mpr <| by
    have h1 : x * y.val - μ • y.val = 0 := LinearMap.mem_ker.mp y.property
    simpa [map_sub, map_mul, map_smul] using congrArg e h1⟩
  invFun z := ⟨e.symm z.val, LinearMap.mem_ker.mpr <| by
    have h1 : e x * z.val - μ • z.val = 0 := LinearMap.mem_ker.mp z.property
    simpa [map_sub, map_mul, map_smul] using congrArg e.symm h1⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  map_add' y₁ y₂ := Subtype.ext (map_add e y₁.val y₂.val)
  map_smul' c y := Subtype.ext (map_smul e c y.val)

/-- **Multi-matrix algebra multiplicity-one lemma** (Section 3, proof of Lemma 3.0.7):
In a finite-dimensional semisimple `ℂ`-algebra `A`, any geometric multiplicity-one eigenvalue `μ`
of left multiplication by `x ∈ A` arises from a `1 × 1` Wedderburn block, so `μ = φ x` for some
`ℂ`-algebra homomorphism `φ : A →ₐ[ℂ] ℂ`. -/
theorem exists_algHom_eq_of_finrank_ker_lmul_eq_one {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [IsSemisimpleRing A] (x : A) (μ : ℂ)
    (hmult : Module.finrank ℂ (LinearMap.ker (Algebra.lmul ℂ A x - μ • 1)) = 1) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ x = μ := by
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation ℂ A
  let y := P.equiv x
  let kerBlk (i : Fin P.blockCount) :=
    LinearMap.ker ((y i - μ • (1 : Matrix (Fin (P.degree i)) (Fin (P.degree i)) ℂ)).mulVecLin)
  let term : Fin P.blockCount → ℕ := fun i => P.degree i * Module.finrank ℂ (kerBlk i)
  have h1 : Module.finrank ℂ (LinearMap.ker (Algebra.lmul ℂ
      (∀ i : Fin P.blockCount, Matrix (Fin (P.degree i)) (Fin (P.degree i)) ℂ) y - μ • 1)) = 1 :=
    (kerAlgEquivLmulEquiv P.equiv x μ).symm.finrank_eq.trans hmult
  have h2 : ∑ i : Fin P.blockCount, Module.finrank ℂ (LinearMap.ker (Algebra.lmul ℂ
      (Matrix (Fin (P.degree i)) (Fin (P.degree i)) ℂ) (y i) - μ • 1)) = 1 := by
    rw [← Module.finrank_pi_fintype]; exact (kerPiLmulEquiv y μ).symm.finrank_eq.trans h1
  have h3 : ∑ i : Fin P.blockCount, term i = 1 := by
    rw [← h2]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(kerMatrixLmulEquiv (y i) μ).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin P.blockCount, term i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin P.blockCount, term i = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  have hle : term i₀ ≤ 1 := h3 ▸ Finset.single_le_sum (f := term)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have heq : term i₀ = 1 := by omega
  obtain ⟨hdeg, hker⟩ := mul_eq_one.mp heq
  let zeroFin : Fin (P.degree i₀) := ⟨0, by omega⟩
  have huniq : ∀ j : Fin (P.degree i₀), j = zeroFin := fun j => Fin.ext (by omega)
  let φ : A →ₐ[ℂ] ℂ :=
    { toFun := fun a => P.equiv a i₀ zeroFin zeroFin
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul, Pi.mul_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single zeroFin]
        · intro j _ hj; exact absurd (huniq j) hj
        · intro h; exact absurd (Finset.mem_univ zeroFin) h
      map_zero' := by simp
      map_add' := fun _ _ => by simp
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨φ, ?_⟩
  have : Nontrivial (kerBlk i₀) :=
    Module.nontrivial_of_finrank_pos (by rw [hker]; exact Nat.one_pos)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : kerBlk i₀)
  have hv_ne : v zeroFin ≠ 0 := fun h0 => hv0 <| Subtype.ext <| funext fun j =>
    (huniq j).symm ▸ h0
  have hmul := congrFun (LinearMap.mem_ker.mp hv) zeroFin
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hmul
  rw [Finset.sum_eq_single zeroFin] at hmul
  · simp only [Matrix.one_apply_eq, mul_one] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv_ne)
  · intro j _ hj; exact absurd (huniq j) hj
  · intro h; exact absurd (Finset.mem_univ zeroFin) h

private lemma exists_eigenvector_of_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {μ : ℂ} (hroot : M.charpoly.IsRoot μ) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have hdet : (Matrix.scalar ι μ - M).det = 0 := by rw [← Matrix.eval_charpoly]; exact hroot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsc : Matrix.scalar ι μ *ᵥ v = μ • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hsc] at hv0
  exact ⟨v, hv_ne, (sub_eq_zero.mp hv0).symm⟩

/-- For a finite-dimensional `ℂ`-linear endomorphism `f`, any eigenvalue of algebraic multiplicity
`1` (`rootMultiplicity μ f.charpoly = 1`) has geometric multiplicity `1`. -/
lemma finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (f : Module.End ℂ V) (μ : ℂ)
    (hmult : Polynomial.rootMultiplicity μ f.charpoly = 1) :
    Module.finrank ℂ (LinearMap.ker (f - μ • 1)) = 1 := by
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (f - μ • 1)) := by
    have hroot : f.charpoly.IsRoot μ := by
      rw [← Polynomial.rootMultiplicity_pos f.charpoly_monic.ne_zero, hmult]; exact Nat.one_pos
    let b := Module.Free.chooseBasis ℂ V
    rw [LinearMap.charpoly_def] at hroot
    obtain ⟨v, hv_ne, hveig⟩ := exists_eigenvector_of_isRoot_charpoly _ hroot
    have hmem : b.equivFun.symm v ∈ LinearMap.ker (f - μ • 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
      apply b.equivFun.injective
      -- Unfold `LinearMap.one_apply` on the right-hand side.
      change b.equivFun (f (b.equivFun.symm v)) = b.equivFun (μ • b.equivFun.symm v)
      have h1 : b.equivFun (f (b.equivFun.symm v)) = LinearMap.toMatrix b b f *ᵥ v := by
        rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b f]
        congr 1; funext i
        exact (congrFun (b.equivFun_apply (b.equivFun.symm v)) i).symm.trans
          (congrFun (b.equivFun.apply_symm_apply v) i)
      rw [h1, map_smul, LinearEquiv.apply_symm_apply]; exact hveig
    have hne0 : (⟨b.equivFun.symm v, hmem⟩ : LinearMap.ker (f - μ • 1)) ≠ 0 := fun h0 => hv_ne <| by
      have h1 := congrArg (fun x : LinearMap.ker (f - μ • 1) => b.equivFun x.val) h0
      rwa [b.equivFun.apply_symm_apply, ZeroMemClass.coe_zero, map_zero] at h1
    have : Nontrivial (LinearMap.ker (f - μ • 1)) := ⟨⟨_, 0, hne0⟩⟩
    exact Module.finrank_pos
  have hle : Module.finrank ℂ (LinearMap.ker (f - μ • 1)) ≤ 1 := by
    let K := LinearMap.ker (f - μ • 1)
    have hinv : ∀ v ∈ K, f v ∈ K := fun v hv => by
      rw [sub_eq_zero.mp (LinearMap.mem_ker.mp hv)]; exact K.smul_mem μ hv
    have hdvd : (f.restrict hinv).charpoly ∣ f.charpoly := LinearMap.charpoly_restrict_dvd f K hinv
    let bK := Module.Free.chooseBasis ℂ K
    have hmat : LinearMap.toMatrix bK bK (f.restrict hinv) = Matrix.diagonal (fun _ => μ) := by
      ext i j
      have hres : f.restrict hinv (bK j) = μ • bK j :=
        Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp (bK j).property))
      simp [LinearMap.toMatrix_apply, hres, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
    have hcp : (f.restrict hinv).charpoly =
        (Polynomial.X - Polynomial.C μ) ^ Module.finrank ℂ K := by
      rw [LinearMap.charpoly_def, hmat, Matrix.charpoly_diagonal, Finset.prod_const,
        Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]
    rw [hcp] at hdvd
    have hrm := (Polynomial.le_rootMultiplicity_iff f.charpoly_monic.ne_zero).mpr hdvd
    dsimp only [K] at hrm; omega
  omega

/-- Algebraic multiplicity-one version of `exists_algHom_eq_of_finrank_ker_lmul_eq_one`. -/
theorem exists_algHom_eq_of_rootMultiplicity_charpoly_lmul_eq_one {A : Type*} [Ring A]
    [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A] (x : A) (μ : ℂ)
    (hmult : Polynomial.rootMultiplicity μ (Algebra.lmul ℂ A x).charpoly = 1) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ x = μ :=
  exists_algHom_eq_of_finrank_ker_lmul_eq_one x μ
    (finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one (Algebra.lmul ℂ A x) μ hmult)

section FusionAlgebra

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]

/-- The complex left-multiplication matrix representation of `SplitK0 C` in the basis of simple
isomorphism classes. -/
noncomputable def leftMulComplex [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)] :
    SplitK0.{w} C →+* Matrix (SimpleClasses C) (SimpleClasses C) ℂ :=
  (Int.castRingHom ℂ).mapMatrix.comp (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)).toRingHom

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
private lemma leftMulComplex_apply [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (x : SplitK0.{w} C) (U S : SimpleClasses C) :
    leftMulComplex (C := C) x U S =
      (((SplitK0.simpleBasis.{w} C).repr (x * SplitK0.simpleBasis C S) U : ℤ) : ℂ) := by
  simp [leftMulComplex, Algebra.leftMulMatrix_eq_repr_mul]

private lemma leftMulComplex_simpleBasis_dual [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] (S : SimpleClasses C) :
    leftMulComplex (C := C) (SplitK0.simpleBasis C S.dual) =
      (leftMulComplex (C := C) (SplitK0.simpleBasis C S))ᴴ := by
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have htr : Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.simpleBasis C S.dual) =
      (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.simpleBasis C S)).transpose := by
    have h4 := congrArg Matrix.transpose <| show
        (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.simpleBasis C S.dual))ᵀ =
          ((Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.simpleBasis C S))ᵀ)ᵀ by
      rw [← SplitK0.fusionMatrix_eq_transpose_leftMulMatrix (k := ℂ) (C := C) S.dual,
        TauCeti.fusionMatrix_dual (k := ℂ) (C := C) S, Matrix.transpose_map,
        SplitK0.fusionMatrix_eq_transpose_leftMulMatrix (k := ℂ) (C := C) S]
    simpa [Matrix.transpose_transpose] using h4
  ext i j
  -- Unfold `leftMulComplex` and matrix conjugate transpose entrywise.
  change (((Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (SplitK0.simpleBasis C S.dual)) i j : ℤ) : ℂ) =
    star (((Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (SplitK0.simpleBasis C S)) j i : ℤ) : ℂ)
  rw [htr]; simp

/-- The complexified Grothendieck `*-algebra` `K₀(C) ⊗ ℂ`, realized faithfully as a
`StarSubalgebra ℂ` of `Matrix (SimpleClasses C) (SimpleClasses C) ℂ`. -/
noncomputable def complexGrothendieckAlgebra [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] :
    StarSubalgebra ℂ (Matrix (SimpleClasses C) (SimpleClasses C) ℂ) :=
  letI : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  let S₀ : Submodule ℂ (Matrix (SimpleClasses C) (SimpleClasses C) ℂ) :=
    Submodule.span ℂ (Set.range fun S : SimpleClasses C =>
      leftMulComplex (C := C) (SplitK0.simpleBasis C S))
  { toSubalgebra :=
      { carrier := (S₀ : Set _)
        mul_mem' := fun {a b} ha hb => by
          refine Submodule.span_induction (p := fun a _ => a * b ∈ S₀) ?_ (by simp)
            (fun _ _ _ _ hx hy => by rw [add_mul]; exact Submodule.add_mem S₀ hx hy)
            (fun c _ _ hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem S₀ c hx) ha
          rintro _ ⟨S, rfl⟩
          refine Submodule.span_induction (p := fun b _ => _ * b ∈ S₀) ?_ (by simp)
            (fun _ _ _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem S₀ hx hy)
            (fun c _ _ hx => by rw [mul_smul_comm]; exact Submodule.smul_mem S₀ c hx) hb
          rintro _ ⟨T, rfl⟩
          rw [← map_mul, SplitK0.simpleBasis_mul_simpleBasis, map_sum]
          refine Submodule.sum_mem S₀ fun U _ => ?_
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
          exact Submodule.smul_mem S₀ _ (Submodule.subset_span (Set.mem_range_self U))
        one_mem' := by
          rw [show (1 : Matrix (SimpleClasses C) (SimpleClasses C) ℂ) = leftMulComplex (C := C)
              (SplitK0.simpleBasis C (SimpleClasses.classOf (𝟙_ C))) by
            rw [← SplitK0.one_eq_simpleBasis, map_one]]
          exact Submodule.subset_span (Set.mem_range_self _)
        add_mem' := Submodule.add_mem S₀
        zero_mem' := Submodule.zero_mem S₀
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, show (1 : Matrix _ _ ℂ) = leftMulComplex (C := C)
              (SplitK0.simpleBasis C (SimpleClasses.classOf (𝟙_ C))) by
            rw [← SplitK0.one_eq_simpleBasis, map_one]]
          exact Submodule.smul_mem S₀ c (Submodule.subset_span (Set.mem_range_self _)) }
    star_mem' := fun {a} ha => by
      refine Submodule.span_induction (p := fun a _ => star a ∈ S₀) ?_ (by simp)
        (fun _ _ _ _ hx hy => by rw [star_add]; exact Submodule.add_mem S₀ hx hy)
        (fun c _ _ hx => by rw [star_smul]; exact Submodule.smul_mem S₀ (star c) hx) ha
      rintro _ ⟨S, rfl⟩
      change (leftMulComplex (C := C) (SplitK0.simpleBasis C S))ᴴ ∈ S₀ -- star is conjTranspose
      rw [← leftMulComplex_simpleBasis_dual (C := C) S]
      exact Submodule.subset_span (Set.mem_range_self S.dual) }

private lemma leftMulComplex_mem_complexGrothendieckAlgebra [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] (x : SplitK0.{w} C) :
    leftMulComplex (C := C) x ∈ complexGrothendieckAlgebra (C := C) := by
  rw [((SplitK0.simpleBasis.{w} C).sum_repr x).symm, map_sum]
  refine Submodule.sum_mem (complexGrothendieckAlgebra (C := C)).toSubmodule fun S _ => ?_
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  exact Submodule.smul_mem (complexGrothendieckAlgebra (C := C)).toSubmodule _
    (Submodule.subset_span (Set.mem_range_self S))

private lemma isSemisimpleRing_complexGrothendieckAlgebra [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] :
    IsSemisimpleRing (complexGrothendieckAlgebra (C := C)) := by
  let A := complexGrothendieckAlgebra (C := C)
  have : IsProperStar A := ⟨fun {a} ha => by
    apply Subtype.ext; ext i j
    have h0 : ((a.val)ᴴ * a.val) j j = 0 := congrFun (congrFun (congrArg Subtype.val ha) j) j
    have hre := congrArg Complex.re h0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
    have hle := Finset.single_le_sum (f := fun k => ‖a.val k j‖ ^ 2)
      (fun k _ => sq_nonneg ‖a.val k j‖) (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a.val i j‖]))⟩
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le (le_top : A.toSubmodule ≤ ⊤)
  have : IsArtinianRing A := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ A)
  exact TauCeti.isSemisimpleRing_of_isProperStar A

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
private lemma leftMulComplex_mulVec_unit [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] [Simple (𝟙_ C)]
    (v : SimpleClasses C → ℂ) (U : SimpleClasses C) :
    (∑ S : SimpleClasses C, v S • leftMulComplex (C := C) (SplitK0.simpleBasis C S)) U
      (SimpleClasses.classOf (𝟙_ C)) = v U := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, leftMulComplex_apply,
    ← SplitK0.one_eq_simpleBasis, mul_one, Module.Basis.repr_self]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S _ hSU; simp [Finsupp.single_eq_of_ne hSU.symm]
  · intro h; exact absurd (Finset.mem_univ U) h

private noncomputable def vecEquivComplexGrothendieckAlgebra [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] :
    (SimpleClasses C → ℂ) ≃ₗ[ℂ] complexGrothendieckAlgebra (C := C) :=
  letI : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  { toFun := fun v =>
      ⟨∑ S : SimpleClasses C, v S • leftMulComplex (C := C) (SplitK0.simpleBasis C S),
        Submodule.sum_mem _ fun S _ =>
          Submodule.smul_mem _ (v S) (Submodule.subset_span (Set.mem_range_self S))⟩
    invFun := fun a U => a.val U (SimpleClasses.classOf (𝟙_ C))
    left_inv := fun v => funext fun U => leftMulComplex_mulVec_unit (C := C) v U
    right_inv := fun a => Subtype.ext <| by
      refine Submodule.span_induction (p := fun m _ =>
          (∑ S : SimpleClasses C, m S (SimpleClasses.classOf (𝟙_ C)) •
            leftMulComplex (C := C) (SplitK0.simpleBasis C S)) = m) ?_ (by simp)
        (fun _ _ _ _ hx hy => by
          simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, hx, hy])
        (fun c _ _ hx => by
          simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]) a.property
      rintro _ ⟨T, rfl⟩
      have h1 : ∀ S : SimpleClasses C,
          leftMulComplex (C := C) (SplitK0.simpleBasis C T) S (SimpleClasses.classOf (𝟙_ C)) =
            if S = T then 1 else 0 := fun S => by
        rw [leftMulComplex_apply, ← SplitK0.one_eq_simpleBasis, mul_one, Module.Basis.repr_self]
        split_ifs with h <;> simp [h]
      simp_rw [h1]; simp
    map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
    map_smul' := fun _ _ => Subtype.ext (by simp [mul_smul, ← Finset.smul_sum]) }

private lemma vecEquivComplexGrothendieckAlgebra_mulVec [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] (x : SplitK0.{w} C) (v : SimpleClasses C → ℂ) :
    (vecEquivComplexGrothendieckAlgebra (C := C) (leftMulComplex (C := C) x *ᵥ v)).val =
      leftMulComplex (C := C) x * (vecEquivComplexGrothendieckAlgebra (C := C) v).val := by
  simp only [vecEquivComplexGrothendieckAlgebra, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_sum, Matrix.mul_smul]
  have hstep : ∀ S : SimpleClasses C,
      leftMulComplex (C := C) x * leftMulComplex (C := C) (SplitK0.simpleBasis C S) =
        ∑ U : SimpleClasses C,
          leftMulComplex (C := C) x U S • leftMulComplex (C := C) (SplitK0.simpleBasis C U) := by
    intro S; rw [← map_mul,
      ((SplitK0.simpleBasis.{w} C).sum_repr (x * SplitK0.simpleBasis C S)).symm, map_sum]
    exact Finset.sum_congr rfl fun U _ => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, leftMulComplex_apply]
  simp_rw [hstep, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.sum_smul]; congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Multiplicity-one eigenvalues of fusion matrices come from dimension functions**:
If `μ ∈ ℂ` is a geometric multiplicity-one eigenvalue of left multiplication by `x ∈ SplitK0 C`
in the basis of simple classes of a fusion category `C` over `ℂ`, then there exists a ring
homomorphism `f : SplitK0 C →+* ℂ` such that `f x = μ`. -/
theorem exists_ringHom_eq_of_finrank_ker_leftMul_eq_one [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)] (x : SplitK0.{w} C) (μ : ℂ)
    (hmult : Module.finrank ℂ
      (LinearMap.ker ((leftMulComplex (C := C) x - μ • 1).mulVecLin)) = 1) :
    ∃ f : SplitK0.{w} C →+* ℂ, f x = μ := by
  let A := complexGrothendieckAlgebra (C := C)
  have : IsSemisimpleRing A := isSemisimpleRing_complexGrothendieckAlgebra (C := C)
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le (le_top : A.toSubmodule ≤ ⊤)
  let xA : A := ⟨leftMulComplex (C := C) x, leftMulComplex_mem_complexGrothendieckAlgebra x⟩
  let eqA := vecEquivComplexGrothendieckAlgebra (C := C)
  let e : LinearMap.ker ((leftMulComplex (C := C) x - μ • 1).mulVecLin) ≃ₗ[ℂ]
      LinearMap.ker (Algebra.lmul ℂ A xA - μ • 1) :=
    { toFun := fun v => ⟨eqA v.val, by
        rw [LinearMap.mem_ker]; apply Subtype.ext
        have hv : leftMulComplex (C := C) x *ᵥ v.val - μ • v.val = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
            LinearMap.mem_ker.mp v.property
        have h0 := congrArg (fun w => (eqA w).val) hv
        simp only [map_sub, map_smul, map_zero, AddSubgroupClass.coe_sub, SetLike.val_smul,
          ZeroMemClass.coe_zero] at h0
        rw [vecEquivComplexGrothendieckAlgebra_mulVec] at h0; simpa [xA] using h0⟩
      invFun := fun a => ⟨eqA.symm a.val, by
        rw [LinearMap.mem_ker]; apply eqA.injective; apply Subtype.ext
        have hmv := vecEquivComplexGrothendieckAlgebra_mulVec (C := C) x (eqA.symm a.val)
        simp only [eqA, LinearEquiv.apply_symm_apply] at hmv
        have ha' : leftMulComplex (C := C) x * a.val.val - μ • a.val.val = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
        simpa [eqA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_sub, map_smul,
          hmv] using ha'⟩
      left_inv := fun v => Subtype.ext (eqA.symm_apply_apply v.val)
      right_inv := fun a => Subtype.ext (eqA.apply_symm_apply a.val)
      map_add' := fun v₁ v₂ => Subtype.ext (map_add _ v₁.val v₂.val)
      map_smul' := fun c v => Subtype.ext (map_smul _ c v.val) }
  obtain ⟨φ, hφ⟩ :=
    exists_algHom_eq_of_finrank_ker_lmul_eq_one xA μ (e.symm.finrank_eq.trans hmult)
  let ι : SplitK0.{w} C →+* A :=
    { toFun := fun z => ⟨leftMulComplex (C := C) z, leftMulComplex_mem_complexGrothendieckAlgebra z⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  exact ⟨φ.toRingHom.comp ι, hφ⟩

end FusionAlgebra

/-! ### 3. Theorem 3.0.6 (`ENOCyclotomic`), Lemma 3.0.8 (`lemma_joe1`), and Theorem 1.0.1 -/

/-- **Theorem 3.0.6** (Etingof–Nikshych–Ostrik 2005, Cor. 8.53), stated as an explicit
hypothesis on a fusion category `C` over `ℂ`: for every dimension function `f : SplitK0 C →+* ℂ`
and every object `X : C`, the field extension `ℚ(f([X]))/ℚ` is abelian. -/
def ENOCyclotomic (C : Type u) [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [EssentiallySmall.{w} C] : Prop :=
  ∀ (f : SplitK0.{w} C →+* ℂ) (X : C), IsAbelianOverRat (f (SplitK0.of X))

/-- The five exceptional algebraic integers in `(2, 76/33]` occurring in Theorems 1.0.1 and
1.0.5: `(√7 + √3)/2`, `√5`, `1 + 2 cos(2π/7)`, `(1 + √5)/√2`, and `(1 + √13)/2`. -/
@[expose] noncomputable def exceptionalSmallHouses : Set ℝ :=
  { (Real.sqrt 7 + Real.sqrt 3) / 2,
    Real.sqrt 5,
    1 + 2 * Real.cos (2 * Real.pi / 7),
    (1 + Real.sqrt 5) / Real.sqrt 2,
    (1 + Real.sqrt 13) / 2 }

/-- The `(2, 76/33)` classification clause of Theorem 1.0.5 (`theorem:main`). -/
@[expose] def Theorem105MainStmt : Prop :=
  ∀ β : ℂ, IsCyclotomicInt β → β.im = 0 → 2 < house β → house β < 76 / 33 →
    house β ∈ exceptionalSmallHouses

/-- **Lemma 3.0.8 (arithmetic form, sharp)**: If `β ∈ ℂ` is a real cyclotomic integer with
`house β ≤ 2`, then either `house β = 2` or `house β = 2 cos(π/n)` for some integer `n ≥ 2`. -/
theorem lemma_joe1_arith {β : ℂ} (hcyc : IsCyclotomicInt β) (hreal : β.im = 0)
    (hho : house β ≤ 2) :
    house β = 2 ∨ ∃ n : ℕ, 2 ≤ n ∧ house β = 2 * Real.cos (Real.pi / n) := by
  obtain ⟨n, hn, hmem⟩ := hcyc.exists_mem_cyclotomic
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact house_le_two_cases hcyc.isIntegral
    (isTotallyReal_of_mem_cyclotomic_of_im_zero hmem hreal) hho

private lemma not_isIntegral_76_div_33 : ¬ IsIntegral ℤ ((76 / 33 : ℝ) : ℂ) := by
  intro ⟨p, hpm, hpe⟩
  have hrat_eq : ((76 / 33 : ℚ) : ℂ) = ((76 / 33 : ℝ) : ℂ) := by push_cast; rfl
  rw [← hrat_eq] at hpe
  have hintQ : IsIntegral ℤ (76 / 33 : ℚ) := ⟨p, hpm, (algebraMap ℚ ℂ).injective <| by
    have hpe' : Polynomial.eval₂ ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))
        (algebraMap ℚ ℂ (76 / 33 : ℚ)) p = 0 := hpe
    rw [← Polynomial.hom_eval₂] at hpe'; simpa using hpe'⟩
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hk' : (k : ℚ) = 76 / 33 := by simpa using hk
  have : (33 * k : ℤ) = 76 := by exact_mod_cast (by linarith : (33 * k : ℚ) = 76)
  omega

section FusionTheorems

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]

/-- Under `ENOCyclotomic C`, every dimension function on any object is a cyclotomic integer. -/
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

/-- Under `ENOCyclotomic C`, `house (FP(X)) = FP(X)` for every object `X : C`. -/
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

/-- **Lemma 3.0.8 (`lemma:joe1`, sharp fusion-category form)**: If `X : C` satisfies `FP(X) ≤ 2`
under `ENOCyclotomic C`, then `FP(X) = 2` or `FP(X) = 2 cos(π/n)` for some `n ≥ 2`. -/
theorem lemma_joe1 (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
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
  have hcases := lemma_joe1_arith (hENO.frobeniusPerronDim_isCyclotomicInt X)
    (Complex.ofReal_im _) (hho.le.trans hle)
  rwa [hho] at hcases

/-- **Lemma 3.0.8 (strict `< 2` form)**: If `FP(X) < 2`, then `FP(X) = 2 cos(π/n)` for `n ≥ 2`. -/
theorem lemma_joe1_lt_two (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hlt :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X < 2) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    ∃ n : ℕ, 2 ≤ n ∧ TauCeti.frobeniusPerronDim.{w} ℂ X = 2 * Real.cos (Real.pi / n) := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  rcases lemma_joe1 hENO X hlt.le with h2 | hcos
  · linarith
  · exact hcos

/-- **Theorem 1.0.1 (`theorem:fusion`)**: Assuming Theorem 1.0.5 (`hmain`) and
Etingof–Nikshych–Ostrik (`ENOCyclotomic C`), if `X : C` satisfies `2 < FP(X) ≤ 76/33`, then
`FP(X) ∈ exceptionalSmallHouses`. -/
theorem theorem_fusion (hmain : Theorem105MainStmt) (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hgt :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      2 < TauCeti.frobeniusPerronDim.{w} ℂ X)
    (hle :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X ≤ 76 / 33) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    TauCeti.frobeniusPerronDim.{w} ℂ X ∈ exceptionalSmallHouses := by
  have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  have hcyc := hENO.frobeniusPerronDim_isCyclotomicInt X
  have hne : TauCeti.frobeniusPerronDim.{w} ℂ X ≠ 76 / 33 := fun heq =>
    not_isIntegral_76_div_33 (heq ▸ hcyc.isIntegral)
  have hho := hENO.house_frobeniusPerronDim X
  have hres := hmain (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) hcyc (Complex.ofReal_im _)
    (by rwa [hho]) (by rw [hho]; exact lt_of_le_of_ne hle hne)
  rwa [hho] at hres

end FusionTheorems

/-! ### 4. Bipartite Principal Graphs, Lemma 3.0.7, Lemma 3.0.9, and Theorems 1.0.8 & 1.0.3 -/

/-- Combinatorial and categorical data of a finite-depth subfactor `A < B` with principal even
part `C`, generating bimodule `X = {}_A B_A ∈ C`, finite odd vertex set `Odd`, and biadjacency
matrix `B` satisfying `B Bᵀ = leftMulMatrix [X]` in the simple basis of `K₀(C)`. -/
structure FiniteDepthSubfactorData (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)] where
  /-- The generating bimodule `X = {}_A B_A` in the principal even part `C`. -/
  genObj : C
  /-- Finite type of odd vertices (simple `A`-`B` bimodules). -/
  Odd : Type
  [fintypeOdd : Fintype Odd]
  [decEqOdd : DecidableEq Odd]
  /-- The biadjacency matrix `B` of the principal graph `Γ`. -/
  biadj : Matrix (SimpleClasses C) Odd ℕ
  /-- The two-step even walk matrix `B Bᵀ` equals left multiplication by `[X]` on `K₀(C)`. -/
  biadj_mul_transpose_eq :
    (biadj * biadjᵀ).map (Nat.cast : ℕ → ℤ) =
      Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) (SplitK0.of genObj)

attribute [instance] FiniteDepthSubfactorData.fintypeOdd FiniteDepthSubfactorData.decEqOdd

/-- The bipartite adjacency matrix `M(Γ) = [[0, B], [Bᵀ, 0]]`. -/
def bipartiteAdjacencyMatrix {ι κ : Type*} (B : Matrix ι κ ℕ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℕ :=
  Matrix.fromBlocks 0 B Bᵀ 0

/-- The complexified bipartite adjacency matrix `M(Γ)`. -/
def bipartiteAdjacencyMatrixC {ι κ : Type*} (B : Matrix ι κ ℕ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  (bipartiteAdjacencyMatrix B).map (Nat.cast : ℕ → ℂ)

lemma isHermitian_bipartiteAdjacencyMatrixC {ι κ : Type*} (B : Matrix ι κ ℕ) :
    (bipartiteAdjacencyMatrixC B).IsHermitian := by
  ext x y; cases x <;> cases y <;>
    simp [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.conjTranspose_apply]

private lemma eigenvalue_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {lam : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : M *ᵥ v = lam • v) : lam.im = 0 := by
  have h1 : dotProduct (star v) (M *ᵥ v) = lam * dotProduct (star v) v := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : star (dotProduct (star v) (M *ᵥ v)) = dotProduct (star v) (M *ᵥ v) := by
    calc star (dotProduct (star v) (M *ᵥ v))
        = dotProduct (star (M *ᵥ v)) v := by simp [dotProduct, star_sum, mul_comm]
      _ = dotProduct (star v) (M *ᵥ v) := by
          rw [Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]
  have hpos : dotProduct (star v) v ≠ 0 := by
    intro h0; apply hv; funext i
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
    have hle := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v i‖]))
  rw [h1, star_mul', show star (dotProduct (star v) v) = dotProduct (star v) v by
    simp [dotProduct, star_sum, mul_comm]] at h2
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hpos (by simpa [mul_comm] using h2))

private lemma mulVec_eq_smul_of_mem_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {lam : ℂ} {v : ι → ℂ} (hv : v ∈ LinearMap.ker ((M - lam • 1).mulVecLin)) :
    M *ᵥ v = lam • v :=
  sub_eq_zero.mp (by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using LinearMap.mem_ker.mp hv)

private lemma map_mul_transpose_nat {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℕ) :
    (B * Bᵀ).map (Nat.cast : ℕ → ℂ) = B.map (Nat.cast : ℕ → ℂ) * (B.map (Nat.cast : ℕ → ℂ))ᵀ := by
  ext i j; simp [Matrix.mul_apply]

/-- For `lam ≠ 0`, the `lam`-eigenspace of `[[0, B], [Bᵀ, 0]]` is linearly isomorphic to the
`lam^2`-eigenspace of `B Bᵀ`. -/
noncomputable def kerBipartiteEquivKerMulTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℕ) {lam : ℂ} (hlam : lam ≠ 0) :
    LinearMap.ker ((bipartiteAdjacencyMatrixC B - lam • 1).mulVecLin) ≃ₗ[ℂ]
      LinearMap.ker ((((B * Bᵀ).map (Nat.cast : ℕ → ℂ)) - (lam ^ 2) • 1).mulVecLin) where
  toFun w := ⟨fun i => w.val (Sum.inl i), by
    rw [LinearMap.mem_ker]
    have hw := mulVec_eq_smul_of_mem_ker w.property
    have htop : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ (fun k => w.val (Sum.inr k)) =
        lam • (fun i => w.val (Sum.inl i)) := funext fun i => by
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hw (Sum.inl i)
    have hbot : (B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ (fun i => w.val (Sum.inl i)) =
        lam • (fun k => w.val (Sum.inr k)) := funext fun k => by
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hw (Sum.inr k)
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [map_mul_transpose_nat, ← Matrix.mulVec_mulVec, hbot, Matrix.mulVec_smul, htop, smul_smul,
      sq, sub_self]⟩
  invFun u := ⟨Sum.elim u.val (lam⁻¹ • ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.val)), by
    rw [LinearMap.mem_ker]
    have hu' : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.val) =
        (lam ^ 2) • u.val := by
      rw [Matrix.mulVec_mulVec, ← map_mul_transpose_nat]; exact mulVec_eq_smul_of_mem_ker u.property
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [sub_eq_zero]; funext x
    cases x with
    | inl i =>
      have hmul : (B.map (Nat.cast : ℕ → ℂ)) *ᵥ
          (lam⁻¹ • ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ u.val)) = lam • u.val := by
        rw [Matrix.mulVec_smul, hu', smul_smul]; congr 1; rw [sq, inv_mul_cancel_left₀ hlam]
      simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using congrFun hmul i
    | inr k =>
      simp [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, mul_inv_cancel_left₀ hlam]⟩
  left_inv w := Subtype.ext <| funext fun x => by
    have hw := mulVec_eq_smul_of_mem_ker w.property
    cases x with
    | inl i => rfl
    | inr k =>
      have hk' : ((B.map (Nat.cast : ℕ → ℂ))ᵀ *ᵥ (fun i => w.val (Sum.inl i))) k =
          lam * w.val (Sum.inr k) := by
        simpa [bipartiteAdjacencyMatrixC, bipartiteAdjacencyMatrix, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] using congrFun hw (Sum.inr k)
      simp [hk', inv_mul_cancel_left₀ hlam]
  right_inv u := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma mul_transpose_eigenvalue_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℕ) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : (B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v = μ • v) : μ.im = 0 ∧ 0 ≤ μ.re := by
  have hmap : (B * Bᵀ).map (Nat.cast : ℕ → ℂ) =
      B.map (Nat.cast : ℕ → ℂ) * (B.map (Nat.cast : ℕ → ℂ))ᴴ := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : dotProduct (star v) ((B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v) =
      μ * dotProduct (star v) v := by rw [heig, dotProduct_smul, smul_eq_mul]
  let w : κ → ℂ := (B.map (Nat.cast : ℕ → ℂ))ᴴ *ᵥ v
  have h2 : dotProduct (star v) ((B * Bᵀ).map (Nat.cast : ℕ → ℂ) *ᵥ v) = dotProduct (star w) w := by
    rw [hmap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hdot_w : dotProduct (star w) w = ((∑ k : κ, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
  have hdot_v : dotProduct (star v) v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
  have hv_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg ‖v j‖)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hμ : μ = (((∑ k : κ, ‖w k‖ ^ 2 : ℝ) / (∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos))
      (by rw [← hdot_v, ← hdot_w, ← h1, h2])
  rw [hμ]
  exact ⟨Complex.ofReal_im _, div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hv_pos.le⟩

/-- **Lemma 3.0.9 (arithmetic form)**: If `α : ℝ` is an algebraic integer whose Galois conjugates
are all real and lie in `[0, α]`, and `α ≤ 4`, then `α = 4 cos(π/n)^2 = 2 + 2 cos(2π/n)` for
some `n ≥ 1`. (`n = 1` covers `α = 4`.) -/
theorem lemma_joe2_arith {α : ℝ} (hint : IsIntegral ℤ (α : ℂ))
    (hconj : ∀ z ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ α)
    (hle : α ≤ 4) :
    ∃ n : ℕ, 1 ≤ n ∧
      α = 4 * Real.cos (Real.pi / n) ^ 2 ∧ α = 2 + 2 * Real.cos (2 * Real.pi / n) := by
  have hα_alg : IsAlgebraic ℚ (α : ℂ) := hint.tower_top.isAlgebraic
  have hα0 : 0 ≤ α := by
    simpa using (hconj (α : ℂ)
      ((isGaloisConjugate_iff_mem_rootSet hα_alg).mp (IsGaloisConjugate.refl hα_alg))).right.left
  let lam : ℝ := Real.sqrt α
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg α
  have hlamsq : (lam : ℂ) ^ 2 = (α : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hα0]
  have hlam_int : IsIntegral ℤ (lam : ℂ) :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rwa [hlamsq])
  have hlam_alg : IsAlgebraic ℚ (lam : ℂ) := hlam_int.tower_top.isAlgebraic
  have hlam_conj : ∀ w ∈ (minpoly ℚ (lam : ℂ)).rootSet ℂ, w.im = 0 ∧ ‖w‖ ≤ lam := by
    intro w hw
    have hdvd : minpoly ℚ (lam : ℂ) ∣ (minpoly ℚ (α : ℂ)).comp (Polynomial.X ^ 2) :=
      minpoly.dvd ℚ (lam : ℂ) (by simp [Polynomial.aeval_comp, hlamsq])
    have hw2_root : w ^ 2 ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ :=
      Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα_alg.isIntegral, by
        rcases hdvd with ⟨q, hq⟩
        have := congrArg (Polynomial.aeval w) hq
        simpa [Polynomial.aeval_comp, (Polynomial.mem_rootSet.mp hw).right] using this⟩
    obtain ⟨him2, hre0, hre_le⟩ := hconj (w ^ 2) hw2_root
    have him_eq : 2 * w.re * w.im = 0 := by
      have : (w ^ 2).im = 2 * w.re * w.im := by simp only [sq, Complex.mul_im]; ring
      linarith
    have hre_eq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
    have hw_im : w.im = 0 := by
      by_contra hne
      have : w.re = 0 := (mul_eq_zero.mp him_eq).elim
        (fun h => (mul_eq_zero.mp h).resolve_left (by norm_num)) (fun h => absurd h hne)
      rw [this] at hre_eq; nlinarith [sq_pos_of_ne_zero hne]
    refine ⟨hw_im, ?_⟩
    rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using hw_im), Complex.norm_real,
      Real.norm_eq_abs]
    have hsq_le : w.re ^ 2 ≤ lam ^ 2 := by rw [Real.sq_sqrt hα0]; rw [hw_im] at hre_eq; linarith
    simpa [abs_of_nonneg hlam0] using sq_le_sq.mp hsq_le
  have hlam_house : house (lam : ℂ) = lam := le_antisymm
    ((house_le_iff hlam_alg).mpr fun w hw => (hlam_conj w hw).right) (by
      have h := self_norm_le_house hlam_alg
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0] at h)
  have hlam_le_two : house (lam : ℂ) ≤ 2 := by
    rw [hlam_house]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt hle]
  rcases house_le_two_cases hlam_int
      (isTotallyReal_iff.mpr ⟨hlam_alg, fun w hw => (hlam_conj w hw).left⟩) hlam_le_two with
    h2 | ⟨n, hn2, hcos⟩
  · rw [hlam_house] at h2
    have hα4 : α = 4 := by nlinarith [Real.sq_sqrt hα0]
    exact ⟨1, le_refl 1, by simp [hα4],
      by rw [hα4, Nat.cast_one, div_one, Real.cos_two_pi]; norm_num⟩
  · rw [hlam_house] at hcos
    have hα_eq : α = 4 * Real.cos (Real.pi / n) ^ 2 := by
      have := congrArg (· ^ 2) hcos; rw [Real.sq_sqrt hα0] at this; linarith
    refine ⟨n, by omega, hα_eq, hα_eq.trans ?_⟩
    rw [show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) by ring, Real.cos_two_mul]; ring

/-! #### Conjugate Exclusion Lemmas and Theorem 1.0.8 (Arithmetic Form) -/

private lemma exists_rat_eq_sum_conjFinset {β : ℂ} (hβ : IsAlgebraic ℚ β) :
    ∃ q : ℚ, (q : ℂ) = ∑ r ∈ conjFinset β, r := by
  let f : ℚ[X] := minpoly ℚ β
  let fC : ℂ[X] := f.map (algebraMap ℚ ℂ)
  have hfC_monic : fC.Monic := (minpoly.monic hβ.isIntegral).map _
  have hdeg : fC.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective f
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hβ.isIntegral
  have hnodup : fC.roots.Nodup :=
    Polynomial.nodup_roots (minpoly.irreducible hβ.isIntegral).separable.map
  have hcf : conjFinset β = fC.roots.toFinset := by
    ext r; rw [mem_conjFinset_iff hβ, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hβ.isIntegral)),
      Polynomial.mem_rootSet, Polynomial.IsRoot, Polynomial.eval_map]
    exact ⟨fun h => h.right, fun h => ⟨minpoly.ne_zero hβ.isIntegral, h⟩⟩
  have hcard : fC.roots.card = fC.natDegree := by
    rw [hdeg, ← card_conjFinset hβ, hcf, Multiset.toFinset_card_of_nodup hnodup]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard (Nat.sub_le fC.natDegree 1)
  have hesymm1 : fC.roots.esymm 1 = fC.roots.sum := by
    simp [Multiset.esymm, Multiset.powersetCard_one]
  rw [show fC.natDegree - (fC.natDegree - 1) = 1 by omega, hfC_monic.leadingCoeff, one_mul, pow_one,
    hesymm1] at hvieta
  refine ⟨-(f.coeff (f.natDegree - 1)), ?_⟩
  have hsum_eq : ∑ r ∈ fC.roots.toFinset, r = fC.roots.sum := by
    change (fC.roots.toFinset.val.map id).sum = fC.roots.sum -- unfold Finset.sum
    rw [Multiset.toFinset_val, hnodup.dedup, Multiset.map_id]
  rw [hcf, hsum_eq]; push_cast
  rw [← show fC.coeff (fC.natDegree - 1) = ((f.coeff (f.natDegree - 1) : ℚ) : ℂ) by
    rw [hdeg]; simp [fC], hvieta]; ring

private lemma neg_mem_rootSet_of_biquadratic {β γ : ℝ} {a b : ℚ} (hb : b ≠ 0)
    (hsum : β ^ 2 + γ ^ 2 = (a : ℝ)) (hprod : β ^ 2 * γ ^ 2 = (b : ℝ))
    (hγ0 : γ ≠ 0) (hβ_irr : ∀ q : ℚ, (q : ℝ) ≠ β)
    (hadd_irr : ∀ q : ℚ, (q : ℝ) ≠ β + γ) (hsub_irr : ∀ q : ℚ, (q : ℝ) ≠ β - γ) :
    (-(β : ℂ)) ∈ (minpoly ℚ (β : ℂ)).rootSet ℂ := by
  let p : ℚ[X] := Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b
  have hp : p.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) *
      (Polynomial.X - Polynomial.C (γ : ℂ)) * (Polynomial.X + Polynomial.C (γ : ℂ)) := by
    have hs : (β : ℂ) ^ 2 + (γ : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast hsum
    have hpr : (β : ℂ) ^ 2 * (γ : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast hprod
    have hfact : (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) *
        (Polynomial.X - Polynomial.C (γ : ℂ)) * (Polynomial.X + Polynomial.C (γ : ℂ)) =
        Polynomial.X ^ 4 - Polynomial.C ((β : ℂ) ^ 2 + (γ : ℂ) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((β : ℂ) ^ 2 * (γ : ℂ) ^ 2) := by simp only [map_add, map_mul, map_pow]; ring
    rw [hfact, hs, hpr]; simp [p]
  have hβ : IsAlgebraic ℚ (β : ℂ) := ⟨p, fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; simp [p, hb] at this,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp⟩
  by_contra hnot
  have hdvd : minpoly ℚ (β : ℂ) ∣ p := minpoly.dvd ℚ (β : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp)
  have hsub : ∀ r ∈ conjFinset (β : ℂ), r = (β : ℂ) ∨ r = (γ : ℂ) ∨ r = -(γ : ℂ) := by
    intro r hr
    have hr_root := (mem_conjFinset_iff hβ).mp hr
    have hrp : Polynomial.aeval r p = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).right, zero_mul]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp] at hrp
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrp
    rcases hrp with ((h1 | h2) | h3) | h4
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact absurd (eq_neg_of_add_eq_zero_left h2 ▸ hr_root) hnot
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4))
  have hβ_mem := self_mem_conjFinset hβ
  have hγ_ne : (γ : ℂ) ≠ (β : ℂ) := fun h => hsub_irr 0 (by simp [Complex.ofReal_injective h])
  have hng_ne : -(γ : ℂ) ≠ (β : ℂ) := fun h =>
    hadd_irr 0 (by
      have : -γ = β := Complex.ofReal_injective (by simpa using h)
      rw [Rat.cast_zero]; linarith)
  have hgn : (γ : ℂ) ≠ -(γ : ℂ) := fun h =>
    hγ0 (by have : γ = -γ := Complex.ofReal_injective (by simpa using h); linarith)
  obtain ⟨q, hq⟩ := exists_rat_eq_sum_conjFinset hβ
  by_cases h1 : (γ : ℂ) ∈ conjFinset (β : ℂ) <;> by_cases h2 : -(γ : ℂ) ∈ conjFinset (β : ℂ)
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), (γ : ℂ), -(γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hsub r, by rintro (rfl | rfl | rfl) <;> assumption⟩
    rw [hEq, Finset.sum_insert (by simp [hγ_ne.symm, hng_ne.symm]), Finset.sum_pair hgn] at hq
    exact hβ_irr q (Complex.ofReal_injective (by simpa [add_neg_cancel_comm_assoc] using hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), (γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hr => (hsub r hr).elim Or.inl ?_, by rintro (rfl | rfl) <;> assumption⟩
      exact fun h => h.elim Or.inr (fun e => absurd (e ▸ hr) h2)
    rw [hEq, Finset.sum_pair hγ_ne.symm] at hq
    exact hadd_irr q (Complex.ofReal_injective (by push_cast at hq ⊢; exact hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ), -(γ : ℂ)} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hr => (hsub r hr).elim Or.inl ?_, by rintro (rfl | rfl) <;> assumption⟩
      exact fun h => h.elim (fun e => absurd (e ▸ hr) h1) Or.inr
    rw [hEq, Finset.sum_pair hng_ne.symm] at hq
    exact hsub_irr q (Complex.ofReal_injective (by
      push_cast at hq ⊢; simpa [sub_eq_add_neg] using hq))
  · have hEq : conjFinset (β : ℂ) = {(β : ℂ)} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr => (hsub r hr).elim id fun h =>
        h.elim (fun e => absurd (e ▸ hr) h1) (fun e => absurd (e ▸ hr) h2),
        fun hr => hr ▸ hβ_mem⟩
    rw [hEq, Finset.sum_singleton] at hq
    exact hβ_irr q (Complex.ofReal_injective (by simpa using hq))

private lemma not_rat_sqrt_nat (m k : ℕ) (h1 : k * k < m) (h2 : m < (k + 1) * (k + 1)) (q : ℚ) :
    (q : ℝ) ≠ Real.sqrt (m : ℝ) := fun h =>
  (irrational_sqrt_natCast_iff.mpr fun ⟨r, hr⟩ => by
    rcases (by omega : r ≤ k ∨ k + 1 ≤ r) with h | h <;> nlinarith) ⟨q, h⟩

private lemma neg_mem_rootSet_sqrt_seven_add_sqrt_three :
    (-(((Real.sqrt 7 + Real.sqrt 3) / 2 : ℝ) : ℂ)) ∈
      (minpoly ℚ (((Real.sqrt 7 + Real.sqrt 3) / 2 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := (Real.sqrt 7 + Real.sqrt 3) / 2
  let γ : ℝ := (Real.sqrt 7 - Real.sqrt 3) / 2
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h21m : Real.sqrt 7 * Real.sqrt 3 = Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hβ_sq : β ^ 2 = (5 + Real.sqrt 21) / 2 := by dsimp only [β]; nlinarith
  have hγ_sq : γ ^ 2 = (5 - Real.sqrt 21) / 2 := by dsimp only [γ]; nlinarith
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hγ0 : γ ≠ 0 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 7)
    dsimp only [γ]; linarith
  refine neg_mem_rootSet_of_biquadratic (γ := γ) (a := 5) (b := 1) (by norm_num)
    (by norm_num; linarith) (by rw [hβ_sq, hγ_sq]; norm_num; nlinarith) hγ0
    (fun q hq => not_rat_sqrt_nat 21 4 (by norm_num) (by norm_num) (2 * q ^ 2 - 5) (by
      have : (q : ℝ) ^ 2 = (5 + Real.sqrt 21) / 2 := by rw [hq, hβ_sq]
      norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 7 2 (by norm_num) (by norm_num) q
      (by dsimp only [β, γ] at hq; norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 3 1 (by norm_num) (by norm_num) q
      (by dsimp only [β, γ] at hq; norm_num; linarith))

private lemma neg_mem_rootSet_sqrt_five :
    (-(Real.sqrt 5 : ℂ)) ∈ (minpoly ℚ ((Real.sqrt 5 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := Real.sqrt 5
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C 5
  have h5 : (β : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp : p.map (algebraMap ℚ ℂ) =
      (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) := by
    have : (Polynomial.X - Polynomial.C (β : ℂ)) * (Polynomial.X + Polynomial.C (β : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((β : ℂ) ^ 2) := by simp only [map_pow]; ring
    rw [this, h5]; simp [p]
  have hβ_alg : IsAlgebraic ℚ (β : ℂ) := ⟨p, fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; norm_num [p] at this,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp⟩
  by_contra hnot
  have hdvd : minpoly ℚ (β : ℂ) ∣ p := minpoly.dvd ℚ (β : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp]; simp)
  have hEq : conjFinset (β : ℂ) = {(β : ℂ)} := by
    ext r; simp only [Finset.mem_singleton]
    refine ⟨fun hr => ?_, fun hr => by rw [hr]; exact self_mem_conjFinset hβ_alg⟩
    have hr_root := (mem_conjFinset_iff hβ_alg).mp hr
    have hrp : Polynomial.aeval r p = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hr_root).right, zero_mul]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp] at hrp
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero] at hrp
    exact hrp.elim sub_eq_zero.mp fun h2 => absurd (eq_neg_of_add_eq_zero_left h2 ▸ hr_root) hnot
  obtain ⟨q, hq⟩ := exists_rat_eq_sum_conjFinset hβ_alg
  rw [hEq, Finset.sum_singleton] at hq
  exact not_rat_sqrt_nat 5 2 (by norm_num) (by norm_num) q
    (by simpa [β] using Complex.ofReal_injective (by simpa using hq : ((q : ℝ) : ℂ) = (β : ℂ)))

private lemma neg_mem_rootSet_one_add_sqrt_five_div_sqrt_two :
    (-(((1 + Real.sqrt 5) / Real.sqrt 2 : ℝ) : ℂ)) ∈
      (minpoly ℚ (((1 + Real.sqrt 5) / Real.sqrt 2 : ℝ) : ℂ)).rootSet ℂ := by
  let β : ℝ := (1 + Real.sqrt 5) / Real.sqrt 2
  let γ : ℝ := (1 - Real.sqrt 5) / Real.sqrt 2
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hβ_sq : β ^ 2 = 3 + Real.sqrt 5 := by dsimp only [β]; rw [div_pow, h2]; nlinarith
  have hγ_sq : γ ^ 2 = 3 - Real.sqrt 5 := by dsimp only [γ]; rw [div_pow, h2]; nlinarith
  have hγ0 : γ ≠ 0 := div_ne_zero (by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
    norm_num at this; linarith) h2ne
  refine neg_mem_rootSet_of_biquadratic (γ := γ) (a := 6) (b := 4) (by norm_num)
    (by norm_num; linarith) (by rw [hβ_sq, hγ_sq]; norm_num; nlinarith) hγ0
    (fun q hq => not_rat_sqrt_nat 5 2 (by norm_num) (by norm_num) (q ^ 2 - 3) (by
      have : (q : ℝ) ^ 2 = 3 + Real.sqrt 5 := by rw [hq, hβ_sq]
      norm_num; linarith))
    (fun q hq => not_rat_sqrt_nat 2 1 (by norm_num) (by norm_num) q (by
      have : β + γ = Real.sqrt 2 := by dsimp only [β, γ]; field_simp [h2ne]; linarith
      rw [hq, this]; norm_num))
    (fun q hq => not_rat_sqrt_nat 10 3 (by norm_num) (by norm_num) q (by
      have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have : β - γ = Real.sqrt 10 := by dsimp only [β, γ]; rw [← h10]; field_simp [h2ne]; nlinarith
      rw [hq, this]; norm_num))

private lemma rootSet_sub_two {α : ℂ} (hα : IsAlgebraic ℚ α) (z : ℂ) :
    z ∈ (minpoly ℚ (α - 2)).rootSet ℂ → z + 2 ∈ (minpoly ℚ α).rootSet ℂ := by
  intro hz
  let P : ℚ[X] := (minpoly ℚ α).comp (Polynomial.X + Polynomial.C 2)
  have hdvd : minpoly ℚ (α - 2) ∣ P := minpoly.dvd ℚ (α - 2) (by simp [P, Polynomial.aeval_comp])
  refine Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα.isIntegral, ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hzP : Polynomial.aeval z P = 0 := by
    rw [hq, map_mul, (Polynomial.mem_rootSet.mp hz).right, zero_mul]
  simpa [P, Polynomial.aeval_comp] using hzP

/-- **Theorem 1.0.8 (arithmetic form)**: Assuming Theorem 1.0.5 (`hmain`), if `α : ℝ` is a
cyclotomic integer with `4 < α < 4 + 10/33` whose Galois conjugates all lie in `[0, α]`, then
either `α = 3 + 2 cos(2π/7)` or `α = (5 + √13)/2`. -/
theorem theorem_submain_arith (hmain : Theorem105MainStmt) {α : ℝ}
    (hcyc : IsCyclotomicInt (α : ℂ))
    (hconj : ∀ w ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ, w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ α)
    (hgt : 4 < α) (hlt : α < 4 + 10 / 33) :
    α = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ α = (5 + Real.sqrt 13) / 2 := by
  let β : ℝ := α - 2
  have hβ_cyc : IsCyclotomicInt (β : ℂ) := by
    simpa [β] using hcyc.sub (show IsCyclotomicInt (2 : ℂ) by
      rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one)
  have hβ_alg := hβ_cyc.isAlgebraic
  have hβ_conj : ∀ z ∈ (minpoly ℚ (β : ℂ)).rootSet ℂ, z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ β := by
    intro z hz
    obtain ⟨him, h0, hle⟩ :=
      hconj (z + 2) (rootSet_sub_two hcyc.isAlgebraic z (by simpa [β] using hz))
    have hre2 : (z + 2).re = z.re + 2 := by simp
    exact ⟨by simpa using him, by linarith, by linarith⟩
  have hβ_gt : 2 < β := by dsimp only [β]; linarith
  have hβ_house : house (β : ℂ) = β := le_antisymm
    ((house_le_iff hβ_alg).mpr fun z hz => by
      obtain ⟨him, hge, hle⟩ := hβ_conj z hz
      rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using him), Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, hle⟩)
    (by
      have hself := self_norm_le_house hβ_alg
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < β)] at hself)
  have hmem := hmain (β : ℂ) hβ_cyc (Complex.ofReal_im _) (by rwa [hβ_house])
    (by rw [hβ_house]; dsimp only [β]; linarith)
  rw [hβ_house] at hmem
  rcases hmem with h1 | h2 | h3 | h4 | h5
  · have h := hβ_conj (-(β : ℂ)) (h1 ▸ neg_mem_rootSet_sqrt_seven_add_sqrt_three)
    rw [Complex.neg_re, Complex.ofReal_re] at h; linarith
  · have h := hβ_conj (-(β : ℂ)) (h2 ▸ neg_mem_rootSet_sqrt_five)
    rw [Complex.neg_re, Complex.ofReal_re] at h; linarith
  · left; dsimp only [β] at h3; linarith
  · have h := hβ_conj (-(β : ℂ)) (h4 ▸ neg_mem_rootSet_one_add_sqrt_five_div_sqrt_two)
    rw [Complex.neg_re, Complex.ofReal_re] at h; linarith
  · right; rw [Set.mem_singleton_iff] at h5; dsimp only [β] at h5; linarith

section SubfactorTheorems

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- The adjacency matrix `M(Γ)` of the principal graph of a finite-depth subfactor. -/
def FiniteDepthSubfactorData.adjacencyMatrix (D : FiniteDepthSubfactorData.{u, v, w} C) :
    Matrix (SimpleClasses C ⊕ D.Odd) (SimpleClasses C ⊕ D.Odd) ℕ :=
  bipartiteAdjacencyMatrix D.biadj

/-- The index `[B : A] = FP({}_A B_A)` of a finite-depth subfactor. -/
noncomputable def FiniteDepthSubfactorData.index (D : FiniteDepthSubfactorData.{u, v, w} C) : ℝ :=
  letI : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  TauCeti.frobeniusPerronDim.{w} ℂ D.genObj

/-- **Lemma 3.0.7 (`lemma:graphcyclo`, geometric multiplicity-1 form)**:
If `Γ` is the principal graph of a finite-depth subfactor whose principal even part `C` satisfies
`ENOCyclotomic C`, and `lam ∈ ℂ` is a multiplicity-1 eigenvalue of `M(Γ)`, then `ℚ(lam^2)` is
abelian and `lam^2` is a totally real cyclotomic integer. -/
theorem lemma_graphcyclo (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Module.finrank ℂ
      (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) = 1) :
    IsAbelianOverRat (lam ^ 2) ∧ IsCyclotomicInt (lam ^ 2) ∧ IsTotallyReal (lam ^ 2) := by
  by_cases hlam : lam = 0
  · subst hlam
    exact ⟨by simpa using isAbelianOverRat_zero, by simpa using IsCyclotomicInt.zero,
      by simpa using isTotallyReal_of_mem_cyclotomic_of_im_zero (n := 1) (zero_mem _) rfl⟩
  · have hmult_sq : Module.finrank ℂ (LinearMap.ker
        ((leftMulComplex (C := C) (SplitK0.of D.genObj) - (lam ^ 2) • 1).mulVecLin)) = 1 := by
      have hmat : (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℂ) =
          leftMulComplex (C := C) (SplitK0.of D.genObj) := by
        rw [show (D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℂ) =
            ((D.biadj * D.biadjᵀ).map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℂ) by ext i j; simp,
          D.biadj_mul_transpose_eq]; rfl
      rw [← hmat]; exact (kerBipartiteEquivKerMulTranspose D.biadj hlam).symm.finrank_eq.trans hmult
    obtain ⟨f, hf⟩ := exists_ringHom_eq_of_finrank_ker_leftMul_eq_one (C := C)
      (SplitK0.of D.genObj) (lam ^ 2) hmult_sq
    have hcyc : IsCyclotomicInt (lam ^ 2) := hf ▸ hENO.isCyclotomicInt f D.genObj
    have hlam_im : lam.im = 0 := by
      have : Nontrivial (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) :=
        Module.nontrivial_of_finrank_pos (by rw [hmult]; exact Nat.one_pos)
      obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker
        ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin))
      exact eigenvalue_im_eq_zero_of_isHermitian (isHermitian_bipartiteAdjacencyMatrixC D.biadj)
        (fun h0 => hv0 (Subtype.ext h0)) (mulVec_eq_smul_of_mem_ker hv)
    obtain ⟨n, hn, hmem⟩ := hcyc.exists_mem_cyclotomic
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact ⟨hf ▸ hENO f D.genObj, hcyc,
      isTotallyReal_of_mem_cyclotomic_of_im_zero hmem (by simp [sq, Complex.mul_im, hlam_im])⟩

/-- **Lemma 3.0.7 (`lemma:graphcyclo`, algebraic multiplicity-1 form)**. -/
theorem lemma_graphcyclo_charpoly (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Polynomial.rootMultiplicity lam (bipartiteAdjacencyMatrixC D.biadj).charpoly = 1) :
    IsAbelianOverRat (lam ^ 2) ∧ IsCyclotomicInt (lam ^ 2) ∧ IsTotallyReal (lam ^ 2) := by
  apply lemma_graphcyclo hENO D lam
  rw [← Matrix.charpoly_mulVecLin] at hmult
  have h1 := finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one
    (bipartiteAdjacencyMatrixC D.biadj).mulVecLin lam hmult
  have heq : (bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin =
      (bipartiteAdjacencyMatrixC D.biadj).mulVecLin - lam • 1 := by ext v i; simp
  rwa [heq]

/-- **Obstruction form of Lemma 3.0.7**: a principal graph of a finite-depth subfactor satisfying
`ENOCyclotomic` cannot have a multiplicity-one eigenvalue `lam` with `ℚ(lam^2)` non-abelian. -/
theorem not_principalGraph_of_not_isAbelianOverRat_sq (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (lam : ℂ)
    (hmult : Module.finrank ℂ
      (LinearMap.ker ((bipartiteAdjacencyMatrixC D.biadj - lam • 1).mulVecLin)) = 1)
    (hnot : ¬ IsAbelianOverRat (lam ^ 2)) : False :=
  hnot (lemma_graphcyclo hENO D lam hmult).left

/-- Every Galois conjugate of `D.index` is a nonnegative real number bounded above by `D.index`. -/
theorem FiniteDepthSubfactorData.index_conjugates_bounds
    (D : FiniteDepthSubfactorData.{u, v, w} C) :
    IsIntegral ℤ (D.index : ℂ) ∧
    ∀ z ∈ (minpoly ℚ (D.index : ℂ)).rootSet ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ D.index := by
  have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
  let χ : SplitK0.{w} C →+* ℂ := Complex.ofRealHom.comp (SplitK0.frobeniusPerronChar.{w} ℂ C)
  have hint : IsIntegral ℤ (D.index : ℂ) := by
    simpa [FiniteDepthSubfactorData.index, χ, SplitK0.frobeniusPerronChar_of] using
      SplitK0.isIntegral_ringHom_apply χ (SplitK0.of D.genObj)
  refine ⟨hint, fun z hz => ?_⟩
  let M : Matrix (SimpleClasses C) (SimpleClasses C) ℕ := D.biadj * D.biadjᵀ
  let MC : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := M.map (Nat.cast : ℕ → ℂ)
  have hMC_eq : MC = leftMulComplex (C := C) (SplitK0.of D.genObj) := by
    have hcast : MC = (M.map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℂ) := by ext i j; simp [MC, M]
    rw [hcast, D.biadj_mul_transpose_eq]; rfl
  let vFP : SimpleClasses C → ℂ := fun S => (TauCeti.frobeniusPerronDim.{w} ℂ S.repr : ℂ)
  have hvFP_ne : vFP ≠ 0 := fun h0 => by
    have h1 := congrFun h0 (SimpleClasses.classOf (𝟙_ C))
    have hdim : TauCeti.frobeniusPerronDim.{w} ℂ (SimpleClasses.classOf (𝟙_ C)).repr = 1 := by
      rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso (𝟙_ C)),
        TauCeti.frobeniusPerronDim_tensorUnit]
    simp [vFP, hdim] at h1
  have hvFP_eig : MC *ᵥ vFP = (D.index : ℂ) • vFP := by
    rw [show MC = MCᵀ by ext i j; simp [MC, M, Matrix.mul_apply, mul_comm], hMC_eq]; funext S
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      vFP, FiniteDepthSubfactorData.index]
    have hχ := congrArg χ
      (((SplitK0.simpleBasis.{w} C).sum_repr (SplitK0.of D.genObj * SplitK0.simpleBasis C S)).symm)
    simp only [map_mul, map_sum, zsmul_eq_mul, map_intCast] at hχ
    have hU : ∀ U : SimpleClasses C,
        χ (SplitK0.simpleBasis.{w} C U) = (TauCeti.frobeniusPerronDim.{w} ℂ U.repr : ℂ) :=
      fun U => by simp [χ, SplitK0.frobeniusPerronChar_of]
    have hX : χ (SplitK0.of D.genObj) = (TauCeti.frobeniusPerronDim.{w} ℂ D.genObj : ℂ) := by
      simp [χ, SplitK0.frobeniusPerronChar_of]
    simp only [hU, hX] at hχ
    trans ∑ U : SimpleClasses C, (((SplitK0.simpleBasis.{w} C).repr
        (SplitK0.of D.genObj * SplitK0.simpleBasis C S) U : ℤ) : ℂ) *
        (TauCeti.frobeniusPerronDim.{w} ℂ U.repr : ℂ)
    · exact Finset.sum_congr rfl fun U _ => by rw [leftMulComplex_apply]
    · exact hχ.symm
  have hroot_idx : MC.charpoly.IsRoot (D.index : ℂ) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨vFP, hvFP_ne, ?_⟩
    rw [Matrix.sub_mulVec, show Matrix.scalar _ (D.index : ℂ) *ᵥ vFP = (D.index : ℂ) • vFP by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal], hvFP_eig, sub_self]
  let MQ : Matrix (SimpleClasses C) (SimpleClasses C) ℚ := M.map (Nat.cast : ℕ → ℚ)
  have hcpC : MQ.charpoly.map (algebraMap ℚ ℂ) = MC.charpoly := by
    rw [show MC = MQ.map (Rat.cast : ℚ → ℂ) by ext i j; simp [MC, MQ]]
    exact (Matrix.charpoly_map MQ (algebraMap ℚ ℂ)).symm
  have hdvd : minpoly ℚ (D.index : ℂ) ∣ MQ.charpoly := minpoly.dvd ℚ (D.index : ℂ) (by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcpC]; exact hroot_idx)
  have hzcp : MC.charpoly.IsRoot z := by
    rcases hdvd with ⟨q, hq⟩
    have hz0 : Polynomial.aeval z MQ.charpoly = 0 := by
      rw [hq, map_mul, (Polynomial.mem_rootSet.mp hz).right, zero_mul]
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hcpC] at hz0
  obtain ⟨v, hv_ne, hveig⟩ := exists_eigenvector_of_isRoot_charpoly MC hzcp
  have hnn := mul_transpose_eigenvalue_nonneg D.biadj hv_ne hveig
  have hle_sr : ‖z‖ ≤ D.index := by
    have hsr := Module.Basis.spectralRadius_leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (fun S T U => SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg S T U)
      (fun T U => SplitK0.sum_simpleBasis_repr_simpleBasis_mul_simpleBasis_pos ℂ T U)
      (χ := SplitK0.frobeniusPerronChar.{w} ℂ C)
      (fun S => (SplitK0.frobeniusPerronChar_simpleBasis_pos ℂ S).le)
      (x := SplitK0.of D.genObj) (fun S => by simp [SplitK0.simpleBasis_repr_of])
    have hmem_sp : z ∈ spectrum ℂ MC := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet0; apply hdet0
      rw [Algebra.algebraMap_eq_smul_one, show z • (1 : Matrix _ _ ℂ) = Matrix.scalar _ z by
        rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
      exact (Matrix.eval_charpoly MC z).symm.trans hzcp
    have hmem_sr : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ MC := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (x : ℂ) (_ : x ∈ spectrum ℂ MC) => (‖x‖₊ : ENNReal)) z hmem_sp
    rw [show MC = (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
        (SplitK0.of D.genObj)).map (Int.cast : ℤ → ℂ) from hMC_eq, hsr,
      SplitK0.frobeniusPerronChar_of] at hmem_sr
    have hcoe : ENNReal.ofReal ‖z‖ = (‖z‖₊ : ENNReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; rfl
    rw [← hcoe] at hmem_sr
    exact (ENNReal.ofReal_le_ofReal_iff (TauCeti.frobeniusPerronDim_nonneg.{w} ℂ D.genObj)).mp
      hmem_sr
  refine ⟨hnn.left, hnn.right, ?_⟩
  have hnorm : ‖z‖ = z.re := by
    conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using hnn.left)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn.right]
  linarith

/-- Under `ENOCyclotomic C`, the index of a finite-depth subfactor is a cyclotomic integer. -/
theorem FiniteDepthSubfactorData.index_isCyclotomicInt (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) : IsCyclotomicInt (D.index : ℂ) :=
  hENO.frobeniusPerronDim_isCyclotomicInt D.genObj

/-- **Spectral-radius obstruction**: if `lam^2 = D.index` for a finite-depth subfactor `D`
satisfying `ENOCyclotomic C`, then `ℚ(lam^2)` is abelian. -/
theorem FiniteDepthSubfactorData.isAbelianOverRat_sq_of_sq_eq_index
    (hENO : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C) {lam : ℝ}
    (hlam : lam ^ 2 = D.index) : IsAbelianOverRat ((lam : ℂ) ^ 2) := by
  rw [show ((lam : ℂ) ^ 2) = (D.index : ℂ) by exact_mod_cast hlam]
  exact ((isCyclotomicInt_iff_isIntegral_and_isAbelianOverRat _).mp
    (D.index_isCyclotomicInt hENO)).right

/-- **Lemma 3.0.9 (`lemma:joe2`, finite-depth subfactor form)**:
If `A < B` is a finite-depth subfactor with `[B : A] ≤ 4`, then `[B : A] = 4 cos(π/n)^2 =
2 + 2 cos(2π/n)` for some positive integer `n ≥ 1`. -/
theorem lemma_joe2 (D : FiniteDepthSubfactorData.{u, v, w} C) (hle : D.index ≤ 4) :
    ∃ n : ℕ, 1 ≤ n ∧ D.index = 4 * Real.cos (Real.pi / n) ^ 2 ∧
      D.index = 2 + 2 * Real.cos (2 * Real.pi / n) :=
  lemma_joe2_arith D.index_conjugates_bounds.left D.index_conjugates_bounds.right hle

/-- **Theorem 1.0.8 (`theorem:submain`)**: Assuming Theorem 1.0.5 (`hmain`) and
`ENOCyclotomic C`, if `4 < [B : A] < 4 + 10/33` is the index of a finite-depth subfactor, then
`[B : A] = 3 + 2 cos(2π/7)` or `[B : A] = (5 + √13)/2`. -/
theorem theorem_submain (hmain : Theorem105MainStmt) (hENO : ENOCyclotomic.{u, v, w} C)
    (D : FiniteDepthSubfactorData.{u, v, w} C) (hgt : 4 < D.index) (hlt : D.index < 4 + 10 / 33) :
    D.index = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ D.index = (5 + Real.sqrt 13) / 2 :=
  theorem_submain_arith hmain (D.index_isCyclotomicInt hENO) D.index_conjugates_bounds.right hgt hlt

end SubfactorTheorems

/-- **Theorem 1.0.3 (`theorem:graphs`, implication from Theorem 1.0.6)**:
Given a family of graphs `Γ_n` (with largest eigenvalue `λ_n`) satisfying Theorem 1.0.6, for all
`n ≥ N` either `Γ_n` is `A_n` or `D_n`, or `Γ_n` cannot be the principal graph of any
finite-depth subfactor satisfying `ENOCyclotomic` with index `λ_n^2`. -/
theorem theorem_graphs_of_galoisintro {IsAD : ℕ → Prop} {largestEig : ℕ → ℝ} {N : ℕ}
    (hgalois : ∀ n ≥ N, IsAD n ∨
      (2 < largestEig n ∧ ¬ IsAbelianOverRat ((largestEig n : ℂ) ^ 2))) :
    ∀ n ≥ N, IsAD n ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C),
        largestEig n ^ 2 ≠ D.index := fun n hn =>
  (hgalois n hn).imp_right fun ⟨_, hnot⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ hENO D heq =>
    hnot (D.isAbelianOverRat_sq_of_sq_eq_index hENO heq)

/-- Trigonometric identity from Theorem 1.0.1:
`(1 + √5) / √2 = 2 cos(π/20) + 2 cos(9π/20)`. -/
lemma exceptional_fourth_eq_cos_sum :
    (1 + Real.sqrt 5) / Real.sqrt 2 =
      2 * Real.cos (Real.pi / 20) + 2 * Real.cos (9 * Real.pi / 20) := by
  have hadd : Real.cos (Real.pi / 20) + Real.cos (9 * Real.pi / 20) =
      2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5) := by
    rw [show Real.pi / 20 = Real.pi / 4 - Real.pi / 5 by ring, -- split angles
      show 9 * Real.pi / 20 = Real.pi / 4 + Real.pi / 5 by ring, Real.cos_sub, Real.cos_add]; ring
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (1 + Real.sqrt 5) / Real.sqrt 2
      = (1 + Real.sqrt 5) * Real.sqrt 2 / 2 := by field_simp [h2ne]; nlinarith
    _ = 2 * (2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 5)) := by
        rw [Real.cos_pi_div_four, show Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 by
          linarith [Real.cos_pi_div_five]]; ring
    _ = 2 * Real.cos (Real.pi / 20) + 2 * Real.cos (9 * Real.pi / 20) := by rw [← hadd]; ring

/-! ### 5. Unconditional Non-Vacuity Witnesses (`FDRep ℂ Unit`) -/

section NonVacuity

/-- `FDRep ℂ Unit` (`Vec_ℂ`) is a fusion category over `ℂ`. -/
noncomputable instance instIsFusionCategoryFDRepUnit : IsFusionCategory ℂ (FDRep ℂ Unit) :=
  IsFusionCategory.of_isAlgClosed ℂ (FDRep ℂ Unit)
    inferInstance inferInstance (fun _ _ => inferInstance)

private lemma simpleClasses_fdRepUnit_eq_unit (S : SimpleClasses (FDRep ℂ Unit)) :
    S = SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit)) := by
  have : Subsingleton (ConjClasses Unit) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a; obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
    rw [Subsingleton.elim x y]⟩
  have hcard : Nat.card (SimpleClasses (FDRep ℂ Unit)) = 1 := by
    rw [FDRep.card_simpleClasses_eq_card_conjClasses (k := ℂ) (G := Unit)]; exact Nat.card_unique
  have : Subsingleton (SimpleClasses (FDRep ℂ Unit)) :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact Subsingleton.elim _ _

/-- **Unconditional non-vacuity of `ENOCyclotomic`**: `FDRep ℂ Unit` satisfies `ENOCyclotomic`. -/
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

/-- **Boundary witness for Lemma 3.0.8**: `X = 𝟙 ⊞ 𝟙` has `FP(X) = 2 ≠ 2 cos(π/n)` for `n ≠ 0`. -/
theorem lemma_joe1_boundary_witness :
    TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) = 2 ∧
      ∀ n : ℤ, n ≠ 0 →
        TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) ≠
          2 * Real.cos (Real.pi / (n : ℝ)) := by
  have hdim : TauCeti.frobeniusPerronDim.{0} ℂ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) = 2 := by
    rw [TauCeti.frobeniusPerronDim_biprod, TauCeti.frobeniusPerronDim_tensorUnit]; norm_num
  exact ⟨hdim, fun n hn => by
    have h := house_two_ne_two_cos_pi_div n hn; rw [house_two] at h; rwa [hdim]⟩

private noncomputable def mkFDRepUnitSubfactor (X : FDRep ℂ Unit) (Odd : Type)
    [Fintype Odd] [DecidableEq Odd] (c m : ℕ) (hm : Fintype.card Odd * (c * c) = m)
    (hX : SplitK0.of X = (m : ℤ) • (1 : SplitK0.{0} (FDRep ℂ Unit))) :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  { genObj := X, Odd := Odd, biadj := Matrix.of fun _ _ => c
    biadj_mul_transpose_eq := by
      ext U S
      rw [simpleClasses_fdRepUnit_eq_unit U, simpleClasses_fdRepUnit_eq_unit S]
      have hlhs : ((Matrix.of (fun (_ : SimpleClasses (FDRep ℂ Unit)) (_ : Odd) => c) *
          (Matrix.of (fun (_ : SimpleClasses (FDRep ℂ Unit)) (_ : Odd) => c))ᵀ).map
            (Nat.cast : ℕ → ℤ))
          (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit)))
          (SimpleClasses.classOf (𝟙_ (FDRep ℂ Unit))) = (m : ℤ) := by
        simp [Matrix.mul_apply, Function.swap, ← hm]
      rw [hlhs, Algebra.leftMulMatrix_eq_repr_mul, ← SplitK0.one_eq_simpleBasis, mul_one, hX,
        SplitK0.one_eq_simpleBasis, map_zsmul, Module.Basis.repr_self]; simp }

/-- **Unconditional non-vacuity of `FiniteDepthSubfactorData`**: the `A₃` principal graph
(`B = [[1, 1]]`, `X = 𝟙 ⊞ 𝟙`) on `FDRep ℂ Unit` has index `2 = 4 cos(π/4)^2`. -/
noncomputable def subfactorWitnessA3 :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  mkFDRepUnitSubfactor (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) (Fin 2) 1 2 (by simp)
    (by simp only [SplitK0.of_biprod, ← SplitK0.one_def, zsmul_eq_mul]; ring)

/-- The `A₃` subfactor witness has index `2 = 4 cos(π/4)^2`. -/
theorem subfactorWitnessA3_index :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    subfactorWitnessA3.index = 2 ∧
      subfactorWitnessA3.index = 4 * Real.cos (Real.pi / (4 : ℕ)) ^ 2 := by
  let _ : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  let _ : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  have h2 : subfactorWitnessA3.index = 2 := by
    simp only [FiniteDepthSubfactorData.index, subfactorWitnessA3, mkFDRepUnitSubfactor,
      TauCeti.frobeniusPerronDim_biprod, TauCeti.frobeniusPerronDim_tensorUnit]; norm_num
  refine ⟨h2, ?_⟩
  rw [h2, Nat.cast_ofNat, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith

/-- **Index-4 boundary witness for Lemma 3.0.9**: `X = (𝟙 ⊞ 𝟙) ⊞ (𝟙 ⊞ 𝟙)` with `B = [[2]]` has
index `4 = 4 cos(π/1)^2` (attaining `n = 1`). -/
noncomputable def subfactorWitnessIndex4 :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    FiniteDepthSubfactorData.{1, 0, 0} (FDRep ℂ Unit) :=
  mkFDRepUnitSubfactor
    ((𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)) ⊞ (𝟙_ (FDRep ℂ Unit) ⊞ 𝟙_ (FDRep ℂ Unit)))
    Unit 2 4 (by simp)
    (by simp only [SplitK0.of_biprod, ← SplitK0.one_def, zsmul_eq_mul]; ring)

/-- The index-4 witness attains `[B : A] = 4 = 4 cos(π/1)^2`. -/
theorem subfactorWitnessIndex4_index :
    letI : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
    letI : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
    subfactorWitnessIndex4.index = 4 ∧
      subfactorWitnessIndex4.index = 4 * Real.cos (Real.pi / (1 : ℕ)) ^ 2 := by
  let _ : Fintype (SimpleClasses (FDRep ℂ Unit)) := Fintype.ofFinite _
  let _ : DecidableEq (SimpleClasses (FDRep ℂ Unit)) := Classical.decEq _
  have h4 : subfactorWitnessIndex4.index = 4 := by
    simp only [FiniteDepthSubfactorData.index, subfactorWitnessIndex4, mkFDRepUnitSubfactor,
      TauCeti.frobeniusPerronDim_biprod, TauCeti.frobeniusPerronDim_tensorUnit]; norm_num
  exact ⟨h4, by simp [h4]⟩

end NonVacuity

end Papers.arxiv_1004_0665
