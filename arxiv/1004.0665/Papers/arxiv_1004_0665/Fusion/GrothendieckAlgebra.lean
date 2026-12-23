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

public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import Mathlib.Analysis.Complex.Polynomial.Basic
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
# Multiplicity-one eigenvalues of fusion matrices

This file formalizes the linear algebra in the proof of Lemma 3.0.7. Let `C` be a fusion category
over `ℂ` and `K₀(C) = SplitK0 C` its Grothendieck ring. The complexification `K₀(C) ⊗ ℂ` is a
finite-dimensional semisimple `ℂ`-algebra, hence a product of matrix algebras, and an element of
a matrix algebra `Mat_d(ℂ)` acting on the algebra by left multiplication has each eigenvalue
repeated `d` times. So an eigenvalue of multiplicity one of left multiplication by `[X]` lives in
a `1 × 1` block, that is, it is the value `f([X])` of a ring homomorphism `f : K₀(C) → ℂ`.

Nothing in this file depends on the theorem of Etingof, Nikshych and Ostrik (Theorem 3.0.6).

## Main definitions

* `leftMulComplex`: the ring homomorphism sending `x : SplitK0 C` to the complex matrix of left
  multiplication by `x` in the basis of simple classes.
* `complexGrothendieckAlgebra`: `K₀(C) ⊗ ℂ`, realized as the `StarSubalgebra` of complex matrices
  spanned by the image of `leftMulComplex`.

## Main results

* `exists_algHom_eq_of_finrank_ker_lmul_eq_one`: in a finite-dimensional semisimple `ℂ`-algebra
  `A`, if the `μ`-eigenspace of left multiplication by `x` is one-dimensional then `μ = φ x` for
  some `ℂ`-algebra homomorphism `φ : A → ℂ`.
* `finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one`: a simple root of the characteristic
  polynomial of an endomorphism has a one-dimensional eigenspace.
* `exists_algHom_eq_of_rootMultiplicity_charpoly_lmul_eq_one`: the first result with the
  hypothesis that `μ` is a simple root of the characteristic polynomial.
* `exists_ringHom_eq_of_finrank_ker_leftMul_eq_one`: if the `μ`-eigenspace of `leftMulComplex x`
  is one-dimensional then `μ = f x` for some ring homomorphism `f : SplitK0 C → ℂ`.

## Implementation notes

`K₀(C) ⊗ ℂ` is not built as a tensor product. It is the span of the matrices
`leftMulComplex [S]`, `S` simple, which is closed under conjugate transpose because
`leftMulComplex [S*] = (leftMulComplex [S])ᴴ`; semisimplicity then follows from the fact that a
finite-dimensional `*`-algebra in which `a* a = 0` implies `a = 0` is semisimple.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### Multiplicity-one eigenvalues in multi-matrix algebras -/

/-- The `μ`-eigenspace of left multiplication by `M` on `Mat_d(ℂ)` is `d` copies (one per column)
of the `μ`-eigenspace of `M` acting on `ℂ^d`. -/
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
    -- unfold `Algebra.lmul` and the pointwise action of `μ • 1`
    change M * Matrix.of (fun i j => (f j).val i) - μ • Matrix.of (fun i j => (f j).val i) = 0
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] using congrFun (LinearMap.mem_ker.mp (f j).property) i⟩
  left_inv Y := by ext i j; rfl
  right_inv f := by ext j i; rfl
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl

/-- Eigenspaces of left multiplication on a finite product of algebras are computed
componentwise. -/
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

/-- An algebra isomorphism identifies the eigenspaces of left multiplication by `x` and by
`e x`. -/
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
  map_add' y₁ y₂ := Subtype.ext (map_add e y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (map_smul e c y.val)

/-- The multi-matrix algebra step in the proof of Lemma 3.0.7: in a finite-dimensional semisimple
`ℂ`-algebra `A`, if the `μ`-eigenspace of left multiplication by `x : A` is one-dimensional, then
`μ` comes from a `1 × 1` Wedderburn block, so `μ = φ x` for some `ℂ`-algebra homomorphism
`φ : A →ₐ[ℂ] ℂ`. -/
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
  have hv_ne : v zeroFin ≠ 0 := fun h0 => hv0 <| Subtype.ext <| funext fun j => by
    change v j = 0 -- unfold the coercion of `0 : kerBlk i₀` applied to `j`
    rw [huniq j, h0]
  have hmul := congrFun (LinearMap.mem_ker.mp hv) zeroFin
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hmul
  rw [Finset.sum_eq_single zeroFin] at hmul
  · simp only [Matrix.one_apply_eq, mul_one] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv_ne)
  · intro j _ hj; exact absurd (huniq j) hj
  · intro h; exact absurd (Finset.mem_univ zeroFin) h

/-- A root of the characteristic polynomial of a complex matrix has an eigenvector. -/
lemma exists_eigenvector_of_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {μ : ℂ} (hroot : M.charpoly.IsRoot μ) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have hdet : (Matrix.scalar ι μ - M).det = 0 := by rw [← Matrix.eval_charpoly]; exact hroot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsc : Matrix.scalar ι μ *ᵥ v = μ • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hsc] at hv0
  exact ⟨v, hv_ne, (sub_eq_zero.mp hv0).symm⟩

/-- If `μ` is a simple root of the characteristic polynomial of an endomorphism `f` of a
finite-dimensional complex vector space, then the `μ`-eigenspace of `f` is one-dimensional. -/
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
      -- unfold the coercion of `b.equivFun` to a function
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

/-- Version of `exists_algHom_eq_of_finrank_ker_lmul_eq_one` in which `μ` is assumed to be a
simple root of the characteristic polynomial of left multiplication by `x`. -/
theorem exists_algHom_eq_of_rootMultiplicity_charpoly_lmul_eq_one {A : Type*} [Ring A]
    [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A] (x : A) (μ : ℂ)
    (hmult : Polynomial.rootMultiplicity μ (Algebra.lmul ℂ A x).charpoly = 1) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ x = μ :=
  exists_algHom_eq_of_finrank_ker_lmul_eq_one x μ
    (finrank_ker_eq_one_of_rootMultiplicity_charpoly_eq_one (Algebra.lmul ℂ A x) μ hmult)

/-! ### The complexified Grothendieck algebra of a fusion category -/

section FusionAlgebra

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]

/-- The ring homomorphism sending `x : SplitK0 C` to the matrix of left multiplication by `x` in
the basis of simple classes, with entries cast from `ℤ` to `ℂ`. -/
noncomputable def leftMulComplex [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)] :
    SplitK0.{w} C →+* Matrix (SimpleClasses C) (SimpleClasses C) ℂ :=
  (Int.castRingHom ℂ).mapMatrix.comp (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)).toRingHom

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- `leftMulComplex x` is the integer left-multiplication matrix of `x` with entries cast to
`ℂ`. -/
lemma leftMulComplex_eq_map [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (x : SplitK0.{w} C) :
    leftMulComplex (C := C) x =
      (Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C) x).map (Int.cast : ℤ → ℂ) := by
  unfold leftMulComplex; rfl

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- The `(U, S)` entry of `leftMulComplex x` is the coefficient of `[U]` in `x * [S]`. -/
lemma leftMulComplex_apply [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (x : SplitK0.{w} C) (U S : SimpleClasses C) :
    leftMulComplex (C := C) x U S =
      (((SplitK0.simpleBasis.{w} C).repr (x * SplitK0.simpleBasis C S) U : ℤ) : ℂ) := by
  simp [leftMulComplex, Algebra.leftMulMatrix_eq_repr_mul]

/-- Left multiplication by the class of the dual `S*` is the conjugate transpose of left
multiplication by the class of `S`. -/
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
  -- unfold `leftMulComplex` (entrywise integer cast) and `Matrix.conjTranspose`
  change (((Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (SplitK0.simpleBasis C S.dual)) i j : ℤ) : ℂ) =
    star (((Algebra.leftMulMatrix (SplitK0.simpleBasis.{w} C)
      (SplitK0.simpleBasis C S)) j i : ℤ) : ℂ)
  rw [htr]; simp

/-- The complexified Grothendieck algebra `K₀(C) ⊗ ℂ` with its `*`-structure induced by duality,
realized as the `StarSubalgebra ℂ` of `Matrix (SimpleClasses C) (SimpleClasses C) ℂ` spanned by
the matrices `leftMulComplex [S]` for `S` simple. -/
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
      -- `star` on matrices is the conjugate transpose
      change (leftMulComplex (C := C) (SplitK0.simpleBasis C S))ᴴ ∈ S₀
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

/-- `K₀(C) ⊗ ℂ` is semisimple, because `aᴴ * a = 0` implies `a = 0` for complex matrices. -/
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

/-- The linear isomorphism `ℂ^(simple classes) ≃ K₀(C) ⊗ ℂ` sending `v` to
`∑ S, v S • leftMulComplex [S]`; its inverse reads off the column indexed by the unit class. -/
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

/-- `vecEquivComplexGrothendieckAlgebra` intertwines the action of `leftMulComplex x` on vectors
with left multiplication by `leftMulComplex x` in the algebra. -/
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

/-- The linear algebra in the proof of Lemma 3.0.7: let `C` be a fusion category over `ℂ` and
`x : SplitK0 C`. If the `μ`-eigenspace of the matrix of left multiplication by `x` (in the basis
of simple classes) is one-dimensional, then `μ = f x` for some ring homomorphism
`f : SplitK0 C →+* ℂ`, that is, for some dimension function `f`. -/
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
      map_add' := fun v₁ v₂ => Subtype.ext (map_add _ v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (map_smul _ c v.val) }
  obtain ⟨φ, hφ⟩ :=
    exists_algHom_eq_of_finrank_ker_lmul_eq_one xA μ (e.symm.finrank_eq.trans hmult)
  let ι : SplitK0.{w} C →+* A :=
    { toFun := fun z => ⟨leftMulComplex (C := C) z, leftMulComplex_mem_complexGrothendieckAlgebra z⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  exact ⟨φ.toRingHom.comp ι, hφ⟩

end FusionAlgebra

end Papers.arxiv_1004_0665
