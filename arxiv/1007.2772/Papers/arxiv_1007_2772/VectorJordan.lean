module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Zhelyabin, "New Examples of Simple
   Jordan Superalgebras over an Arbitrary Field of Characteristic Zero", arXiv:1007.2772 (v1),
   https://arxiv.org/abs/1007.2772. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Simple
public import Papers.arxiv_1007_2772.JordanSuperalgebra

/-!
# Jordan Superalgebras of Vector Type, Simplicity, and McCrimmon's Embedding

This module formalizes the Jordan superalgebra of vector type `J(Γ, D) = Γ ⊕ Γ̄`, the
King--McCrimmon simplicity criterion, the checkerboard `2 × 2` endomorphism matrix superalgebra
`M₂^{1,1}(\mathrm{End}_R(Γ))`, and McCrimmon's speciality embedding from V. N. Zhelyabin,
*New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero*
(`arXiv:1007.2772`), proved in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-1007.2772».VectorJordan`, `Papers.«arxiv-1007.2772».vectorJordanGrading`,
  `Papers.«arxiv-1007.2772».instDecompositionVectorJordanGrading`,
  `Papers.«arxiv-1007.2772».instIsJordanSuperalgebraVectorJordan`: the unital Jordan superalgebra
  of vector type `J(Γ, D) = Γ ⊕ Γ̄` associated to a commutative `R`-algebra `Γ` and derivation
  `D : Derivation R Γ Γ`, with `a · b = a * b`, `a · b̄ = (a * b)̄`, `ā · b = (a * b)̄`, and
  `ā · b̄ = D(a) * b - a * D(b)`.
- `Papers.«arxiv-1007.2772».isSimpleSuperalgebra_vectorJordan_iff`,
  `Papers.«arxiv-1007.2772».not_isSimpleSuperalgebra_vectorJordan_zero`: for `D ≠ 0`, `J(Γ, D)` is
  a simple superalgebra if and only if `(Γ, D)` is a simple differential ring
  (`D.IsSimpleDifferentialRing`), whereas `J(Γ, 0)` is never simple for nontrivial `Γ`.
- `Papers.«arxiv-1007.2772».endMatrixGrading`,
  `Papers.«arxiv-1007.2772».instDecompositionEndMatrixGrading`,
  `Papers.«arxiv-1007.2772».instGradedAlgebraEndMatrixGrading`: checkerboard `ZMod 2`-grading on
  `Matrix (Fin 2) (Fin 2) (Module.End R Γ)` (`M₂^{1,1}(\mathrm{End}_R(Γ))`).
- `Papers.«arxiv-1007.2772».mccrimmonMatrix`, `Papers.«arxiv-1007.2772».mccrimmonEmbedding`,
  `Papers.«arxiv-1007.2772».mccrimmonEmbedding_injective`,
  `Papers.«arxiv-1007.2772».isSpecialJordanSuperalgebra_vectorJordan`: McCrimmon's injective graded
  homomorphism `a + b̄ ↦ [[R_a, 4 R_b ∘ D + 2 R_{D(b)}], [-R_b, R_a]]` into
  `M₂^{1,1}(\mathrm{End}_R(Γ))^{(+)s}` and speciality of `J(Γ, D)` whenever `2` is invertible in
  `R`.

## Source correspondence

- `main.tex`, lines 309--346: construction of the vector-type
  superalgebra `J(Γ, D) = Γ + Γ̄` and verification that it is a Jordan superalgebra.
- `main.tex`, lines 347--360: simplicity equivalence between
  `J(Γ, D)` (with `D ≠ 0`) and `D`-simplicity of `Γ` (citing King--McCrimmon).
- `main.tex`, lines 361--398: checkerboard superalgebra
  `B = M₂^{1,1}(\mathrm{End}\,Γ)`, McCrimmon's embedding `J(Γ, D) → B^{(+)s}`, and speciality of
  `J(Γ, D)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1007_2772

open Superalgebra
open scoped Polynomial

private lemma eq_zero_of_two_smul_eq_zero {R M : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (h : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, h, smul_zero]

/-! ### 1. The Jordan superalgebra of vector type `J(Γ, D)` -/

/-- The Jordan superalgebra of vector type `J(Γ, D) = Γ ⊕ Γ̄` associated to a commutative
`R`-algebra `Γ` and an `R`-derivation `D : Derivation R Γ Γ`, carried by `Γ × Γ` with
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂ + (D a₁ * b₂ - a₁ * D b₂), a₁ * b₂ + b₁ * a₂)`. -/
def VectorJordan {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (_D : Derivation R Γ Γ) : Type _ := Γ × Γ

namespace VectorJordan
section Basic
variable {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ)

/-- Constructs `(a, b) = a + b̄` in `VectorJordan D`. -/
def mk (a b : Γ) : VectorJordan D := (a, b)
/-- Embeds `a ∈ Γ` into the even component of `VectorJordan D`. -/
def even (a : Γ) : VectorJordan D := (a, 0)
/-- Embeds `b ∈ Γ` as `b̄` into the odd component of `VectorJordan D`. -/
def odd (b : Γ) : VectorJordan D := (0, b)
/-- Even coordinate projection `VectorJordan D → Γ`. -/
def fst (x : VectorJordan D) : Γ := x.1
/-- Odd coordinate projection `VectorJordan D → Γ`. -/
def snd (x : VectorJordan D) : Γ := x.2

/-- First coordinate of `mk D a b`. -/
@[simp, grind =] theorem fst_mk (a b : Γ) : fst D (mk D a b) = a := rfl
/-- Second coordinate of `mk D a b`. -/
@[simp, grind =] theorem snd_mk (a b : Γ) : snd D (mk D a b) = b := rfl
/-- Even coordinate of `even D a`. -/
@[simp, grind =] theorem fst_even (a : Γ) : fst D (even D a) = a := rfl
/-- Odd coordinate of `even D a` vanishes. -/
@[simp, grind =] theorem snd_even (a : Γ) : snd D (even D a) = 0 := rfl
/-- Even coordinate of `odd D b` vanishes. -/
@[simp, grind =] theorem fst_odd (b : Γ) : fst D (odd D b) = 0 := rfl
/-- Odd coordinate of `odd D b`. -/
@[simp, grind =] theorem snd_odd (b : Γ) : snd D (odd D b) = b := rfl

/-- Coordinatewise extensionality for `VectorJordan D`. -/
@[ext]
theorem ext {x y : VectorJordan D} (h1 : fst D x = fst D y) (h2 : snd D x = snd D y) : x = y :=
  Prod.ext h1 h2

/-- Additive commutative group structure on `VectorJordan D`. -/
instance instAddCommGroup : AddCommGroup (VectorJordan D) := inferInstanceAs (AddCommGroup (Γ × Γ))

/-- `R`-module structure on `VectorJordan D`. -/
instance instModule : Module R (VectorJordan D) := inferInstanceAs (Module R (Γ × Γ))

/-- Even coordinate of `0` in `VectorJordan D`. -/
@[simp] theorem fst_zero : fst D 0 = 0 := rfl
/-- Odd coordinate of `0` in `VectorJordan D`. -/
@[simp] theorem snd_zero : snd D 0 = 0 := rfl
/-- Additivity of `fst D`. -/
@[simp] theorem fst_add (x y : VectorJordan D) : fst D (x + y) = fst D x + fst D y := rfl
/-- Additivity of `snd D`. -/
@[simp] theorem snd_add (x y : VectorJordan D) : snd D (x + y) = snd D x + snd D y := rfl
/-- Compatibility of `fst D` with negation. -/
@[simp] theorem fst_neg (x : VectorJordan D) : fst D (-x) = -fst D x := rfl
/-- Compatibility of `snd D` with negation. -/
@[simp] theorem snd_neg (x : VectorJordan D) : snd D (-x) = -snd D x := rfl
/-- Compatibility of `fst D` with subtraction. -/
@[simp] theorem fst_sub (x y : VectorJordan D) : fst D (x - y) = fst D x - fst D y := rfl
/-- Compatibility of `snd D` with subtraction. -/
@[simp] theorem snd_sub (x y : VectorJordan D) : snd D (x - y) = snd D x - snd D y := rfl
/-- `R`-linearity of `fst D`. -/
@[simp] theorem fst_smul (r : R) (x : VectorJordan D) : fst D (r • x) = r • fst D x := rfl
/-- `R`-linearity of `snd D`. -/
@[simp] theorem snd_smul (r : R) (x : VectorJordan D) : snd D (r • x) = r • snd D x := rfl
/-- Embedding `0` into the even part gives `0`. -/
@[simp] theorem even_zero : even D 0 = 0 := rfl
/-- Embedding `0` into the odd part gives `0`. -/
@[simp] theorem odd_zero : odd D 0 = 0 := rfl
/-- Additivity of `even D`. -/
theorem even_add (a b : Γ) : even D (a + b) = even D a + even D b := by ext <;> simp
/-- Additivity of `odd D`. -/
theorem odd_add (a b : Γ) : odd D (a + b) = odd D a + odd D b := by ext <;> simp
/-- Compatibility of `even D` with negation. -/
theorem even_neg (a : Γ) : even D (-a) = -even D a := by ext <;> simp
/-- Compatibility of `odd D` with negation. -/
theorem odd_neg (b : Γ) : odd D (-b) = -odd D b := by ext <;> simp
/-- Compatibility of `even D` with subtraction. -/
theorem even_sub (a b : Γ) : even D (a - b) = even D a - even D b := by ext <;> simp
/-- Compatibility of `odd D` with subtraction. -/
theorem odd_sub (a b : Γ) : odd D (a - b) = odd D a - odd D b := by ext <;> simp
/-- `R`-linearity of `even D`. -/
theorem even_smul (r : R) (a : Γ) : even D (r • a) = r • even D a := by ext <;> simp
/-- `R`-linearity of `odd D`. -/
theorem odd_smul (r : R) (b : Γ) : odd D (r • b) = r • odd D b := by ext <;> simp

/-- Decomposition `x = fst D x + (snd D x)̄` of any element in `VectorJordan D`. -/
theorem even_add_odd_fst_snd (x : VectorJordan D) : even D (fst D x) + odd D (snd D x) = x := by
  ext <;> simp

/-- Unital non-associative ring structure on `VectorJordan D` with identity `even D 1 = (1, 0)`. -/
instance instNonAssocRing : NonAssocRing (VectorJordan D) :=
  { (inferInstance : AddCommGroup (VectorJordan D)) with
    one := even D 1
    mul := fun x y ↦
      mk D (fst D x * fst D y + (D (snd D x) * snd D y - snd D x * D (snd D y)))
        (fst D x * snd D y + snd D x * fst D y)
    left_distrib := fun x y z ↦ ext D
      (by
        change fst D x * (fst D y + fst D z) +
            (D (snd D x) * (snd D y + snd D z) - snd D x * D (snd D y + snd D z)) =
          (fst D x * fst D y + (D (snd D x) * snd D y - snd D x * D (snd D y))) +
            (fst D x * fst D z + (D (snd D x) * snd D z - snd D x * D (snd D z)))
        simp only [map_add]; ring)
      (by
        change fst D x * (snd D y + snd D z) + snd D x * (fst D y + fst D z) =
          (fst D x * snd D y + snd D x * fst D y) + (fst D x * snd D z + snd D x * fst D z)
        ring)
    right_distrib := fun x y z ↦ ext D
      (by
        change (fst D x + fst D y) * fst D z +
            (D (snd D x + snd D y) * snd D z - (snd D x + snd D y) * D (snd D z)) =
          (fst D x * fst D z + (D (snd D x) * snd D z - snd D x * D (snd D z))) +
            (fst D y * fst D z + (D (snd D y) * snd D z - snd D y * D (snd D z)))
        simp only [map_add]; ring)
      (by
        change (fst D x + fst D y) * snd D z + (snd D x + snd D y) * fst D z =
          (fst D x * snd D z + snd D x * fst D z) + (fst D y * snd D z + snd D y * fst D z)
        ring)
    zero_mul := fun x ↦ ext D
      (by change (0 : Γ) * fst D x + (D 0 * snd D x - 0 * D (snd D x)) = 0; simp)
      (by change (0 : Γ) * snd D x + 0 * fst D x = 0; simp)
    mul_zero := fun x ↦ ext D
      (by change fst D x * 0 + (D (snd D x) * 0 - snd D x * D 0) = 0; simp)
      (by change fst D x * 0 + snd D x * 0 = 0; simp)
    natCast := fun n ↦ even D n
    natCast_zero := ext D (Nat.cast_zero (R := Γ)) rfl
    natCast_succ := fun n ↦ ext D (Nat.cast_succ (R := Γ) n) (add_zero 0).symm
    intCast := fun n ↦ even D n
    intCast_ofNat := fun n ↦ ext D (Int.cast_natCast (R := Γ) n) rfl
    intCast_negSucc := fun n ↦ ext D (Int.cast_negSucc (R := Γ) n) neg_zero.symm
    one_mul := fun x ↦ ext D
      (by change (1 : Γ) * fst D x + (D 0 * snd D x - 0 * D (snd D x)) = fst D x; simp)
      (by change (1 : Γ) * snd D x + 0 * fst D x = snd D x; simp)
    mul_one := fun x ↦ ext D
      (by change fst D x * 1 + (D (snd D x) * 0 - snd D x * D 0) = fst D x; simp)
      (by change fst D x * 0 + snd D x * 1 = snd D x; simp) }

/-- Even coordinate of `1` in `VectorJordan D`. -/
@[simp] theorem fst_one : fst D 1 = 1 := rfl
/-- Odd coordinate of `1` in `VectorJordan D`. -/
@[simp] theorem snd_one : snd D 1 = 0 := rfl

/-- Even coordinate of a product in `VectorJordan D`. -/
@[simp, grind =]
theorem fst_mul (x y : VectorJordan D) :
    fst D (x * y) = fst D x * fst D y + (D (snd D x) * snd D y - snd D x * D (snd D y)) := rfl

/-- Odd coordinate of a product in `VectorJordan D`. -/
@[simp, grind =]
theorem snd_mul (x y : VectorJordan D) :
    snd D (x * y) = fst D x * snd D y + snd D x * fst D y := rfl

/-- Product of two even elements in `VectorJordan D`: `a · b = a * b`. -/
@[simp, grind =]
theorem even_mul_even (a b : Γ) : even D a * even D b = even D (a * b) := by ext <;> simp

/-- Product of an even element and an odd element in `VectorJordan D`: `a · b̄ = (a * b)̄`. -/
@[simp, grind =]
theorem even_mul_odd (a b : Γ) : even D a * odd D b = odd D (a * b) := by ext <;> simp

/-- Product of an odd element and an even element in `VectorJordan D`: `ā · b = (a * b)̄`. -/
@[simp, grind =]
theorem odd_mul_even (a b : Γ) : odd D a * even D b = odd D (a * b) := by
  ext <;> simp [mul_comm]

/-- Product of two odd elements in `VectorJordan D`: `ā · b̄ = D(a) * b - a * D(b)`. -/
@[simp, grind =]
theorem odd_mul_odd (a b : Γ) : odd D a * odd D b = even D (D a * b - a * D b) := by ext <;> simp

/-- Left `R`-scalar compatibility on `VectorJordan D`. -/
instance instIsScalarTower : IsScalarTower R (VectorJordan D) (VectorJordan D) :=
  ⟨fun r x y ↦ ext D
    (by
      change fst D ((r • x) * y) = fst D (r • (x * y))
      simp only [fst_mul, fst_smul, snd_smul, D.map_smul]
      simp only [Algebra.smul_def (R := R) (A := Γ)]; ring)
    (by
      change snd D ((r • x) * y) = snd D (r • (x * y))
      simp only [snd_mul, fst_smul, snd_smul, Algebra.smul_def (R := R) (A := Γ)]; ring)⟩

/-- Right `R`-scalar compatibility on `VectorJordan D`. -/
instance instSMulCommClass : SMulCommClass R (VectorJordan D) (VectorJordan D) :=
  ⟨fun r x y ↦ ext D
    (by
      change fst D (r • (x * y)) = fst D (x * (r • y))
      simp only [fst_mul, fst_smul, snd_smul, D.map_smul]
      simp only [Algebra.smul_def (R := R) (A := Γ)]; ring)
    (by
      change snd D (r • (x * y)) = snd D (x * (r • y))
      simp only [snd_mul, fst_smul, snd_smul, Algebra.smul_def (R := R) (A := Γ)]; ring)⟩

/-- `VectorJordan D` is unital, witnessed by `1 = even D 1`. -/
theorem isUnital : IsUnital (VectorJordan D) := IsUnital.of_nonAssocRing (VectorJordan D)

end Basic
end VectorJordan

/-- Canonical `ZMod 2`-grading `Γ ⊕ Γ̄` on `VectorJordan D`. -/
def vectorJordanGrading (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) : ZMod 2 → Submodule R (VectorJordan D) :=
  prodGrading R Γ Γ

/-- Definitional unfolding of `vectorJordanGrading R D`. -/
theorem vectorJordanGrading_def (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) : vectorJordanGrading R D = prodGrading R Γ Γ := rfl

/-- Membership in the even part `vectorJordanGrading R D 0` is vanishing of `VectorJordan.snd D`. -/
@[simp, grind =]
theorem mem_vectorJordanGrading_zero_iff {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    {D : Derivation R Γ Γ} {x : VectorJordan D} :
    x ∈ vectorJordanGrading R D 0 ↔ VectorJordan.snd D x = 0 :=
  mem_prodGrading_zero_iff R Γ Γ

/-- Membership in the odd part `vectorJordanGrading R D 1` is vanishing of `VectorJordan.fst D`. -/
@[simp, grind =]
theorem mem_vectorJordanGrading_one_iff {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    {D : Derivation R Γ Γ} {x : VectorJordan D} :
    x ∈ vectorJordanGrading R D 1 ↔ VectorJordan.fst D x = 0 :=
  mem_prodGrading_one_iff R Γ Γ

/-- Computable internal `ZMod 2`-decomposition on `vectorJordanGrading R D`. -/
instance instDecompositionVectorJordanGrading (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ]
    [Algebra R Γ] (D : Derivation R Γ Γ) : DirectSum.Decomposition (vectorJordanGrading R D) :=
  instDecompositionProdGrading R Γ Γ

/-- Even homogeneous projection on `VectorJordan D`: `proj (vectorJordanGrading R D) 0 x`
extracts `VectorJordan.even D (VectorJordan.fst D x)`. -/
@[simp, grind =]
theorem proj_vectorJordanGrading_zero {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    proj (vectorJordanGrading R D) 0 x = VectorJordan.even D (VectorJordan.fst D x) :=
  proj_prodGrading_zero R Γ Γ x

/-- Odd homogeneous projection on `VectorJordan D`: `proj (vectorJordanGrading R D) 1 x`
extracts `VectorJordan.odd D (VectorJordan.snd D x)`. -/
@[simp, grind =]
theorem proj_vectorJordanGrading_one {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    proj (vectorJordanGrading R D) 1 x = VectorJordan.odd D (VectorJordan.snd D x) :=
  proj_prodGrading_one R Γ Γ x

/-- Over any commutative ring `R`, `VectorJordan D` equipped with `vectorJordanGrading R D` is a
Jordan superalgebra. -/
instance instIsJordanSuperalgebraVectorJordan (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ]
    [Algebra R Γ] (D : Derivation R Γ Γ) : IsJordanSuperalgebra R (vectorJordanGrading R D) where
  mul_mem_grading {i j a b} ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [add_zero, mem_vectorJordanGrading_zero_iff, VectorJordan.snd_mul] at ha hb ⊢
      rw [ha, hb]; ring
    · simp only [zero_add, mem_vectorJordanGrading_zero_iff, mem_vectorJordanGrading_one_iff,
        VectorJordan.fst_mul] at ha hb ⊢
      rw [ha, hb, map_zero]; ring
    · simp only [add_zero, mem_vectorJordanGrading_zero_iff, mem_vectorJordanGrading_one_iff,
        VectorJordan.fst_mul] at ha hb ⊢
      rw [ha, hb, map_zero]; ring
    · rw [(by decide : (1 : ZMod 2) + 1 = 0), mem_vectorJordanGrading_zero_iff,
        VectorJordan.snd_mul]
      rw [mem_vectorJordanGrading_one_iff] at ha hb; rw [ha, hb]; ring
  mul_supercomm {i j a b} ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_vectorJordanGrading_zero_iff] at ha hb; ext <;> simp [ha, hb, mul_comm]
    · rw [mem_vectorJordanGrading_zero_iff] at ha; rw [mem_vectorJordanGrading_one_iff] at hb
      ext <;> simp [ha, hb, mul_comm]
    · rw [mem_vectorJordanGrading_one_iff] at ha; rw [mem_vectorJordanGrading_zero_iff] at hb
      ext <;> simp [ha, hb, mul_comm]
    · rw [mem_vectorJordanGrading_one_iff] at ha hb
      ext <;> simp [ha, hb]; ring
  rmul_sq_comm {i a} ha x := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_vectorJordanGrading_zero_iff] at ha
      ext <;> simp [ha] <;> ring
    · rw [mem_vectorJordanGrading_one_iff] at ha
      have haa : a * a = 0 := by ext <;> simp [ha]; ring
      rw [haa, mul_zero, zero_mul, mul_zero]
  super_jordan {i j k a b c} ha hb hc x := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      · simp only [mem_vectorJordanGrading_zero_iff, mem_vectorJordanGrading_one_iff] at ha hb hc
        refine VectorJordan.ext D ?_ ?_ <;>
          · simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one, mul_one,
              mul_neg, neg_neg, one_smul, Units.neg_smul, VectorJordan.fst_add,
              VectorJordan.fst_neg, VectorJordan.fst_mul, VectorJordan.snd_add,
              VectorJordan.snd_neg, VectorJordan.snd_mul, ha, hb, hc, mul_zero, zero_mul, add_zero,
              zero_add, sub_zero, map_zero, map_sub, D.leibniz, smul_eq_mul]
            ring

/-! ### 2. King--McCrimmon simplicity criterion for `J(Γ, D)` -/

/-- Simplicity criterion for the Jordan superalgebra of vector type (King--McCrimmon): for a
nonzero derivation `D ≠ 0` on a commutative `R`-algebra `Γ`, `J(Γ, D)` is a simple superalgebra if
and only if `Γ` is differentially simple with respect to `D` (`D.IsSimpleDifferentialRing`). -/
theorem isSimpleSuperalgebra_vectorJordan_iff (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ]
    [Algebra R Γ] {D : Derivation R Γ Γ} (hD : D ≠ 0) :
    BinaryLie.IsSimpleSuperalgebra R (vectorJordanGrading R D) ↔ D.IsSimpleDifferentialRing := by
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hId⟩
    have hnt : Nontrivial Γ := by
      refine ⟨⟨1, 0, fun h10 ↦ hxy ?_⟩⟩
      have _ : Subsingleton Γ := subsingleton_of_zero_eq_one h10.symm
      exact VectorJordan.ext D (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    refine ⟨hnt, fun I hI ↦ ?_⟩
    let K : Submodule R (VectorJordan D) :=
      { carrier := {z | VectorJordan.fst D z ∈ I ∧ VectorJordan.snd D z ∈ I}
        zero_mem' := ⟨I.zero_mem, I.zero_mem⟩
        add_mem' := fun hx hy ↦ ⟨I.add_mem hx.1 hy.1, I.add_mem hx.2 hy.2⟩
        smul_mem' := fun r z hz ↦ by
          refine ⟨?_, ?_⟩
          · change r • VectorJordan.fst D z ∈ I
            rw [Algebra.smul_def (R := R) (A := Γ)]
            exact I.mul_mem_left (algebraMap R Γ r) hz.1
          · change r • VectorJordan.snd D z ∈ I
            rw [Algebra.smul_def (R := R) (A := Γ)]
            exact I.mul_mem_left (algebraMap R Γ r) hz.2 }
    have hK_gr : IsGradedSubmodule (vectorJordanGrading R D) K := by
      intro p z hz
      rcases eq_zero_or_eq_one p with rfl | rfl
      · rw [proj_vectorJordanGrading_zero]
        exact ⟨hz.1, I.zero_mem⟩
      · rw [proj_vectorJordanGrading_one]
        exact ⟨I.zero_mem, hz.2⟩
    have hK_id : BinaryLie.IsTwoSidedIdeal R K := by
      refine ⟨fun w z hz ↦ ?_, fun z hz w ↦ ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [VectorJordan.fst_mul]
          exact add_mem (I.mul_mem_left _ hz.1)
            (sub_mem (I.mul_mem_left _ hz.2) (I.mul_mem_left _ (hI.apply_mem hz.2)))
        · rw [VectorJordan.snd_mul]
          exact add_mem (I.mul_mem_left _ hz.2) (I.mul_mem_left _ hz.1)
      · refine ⟨?_, ?_⟩
        · rw [VectorJordan.fst_mul]
          exact add_mem (I.mul_mem_right _ hz.1)
            (sub_mem (I.mul_mem_right _ (hI.apply_mem hz.2)) (I.mul_mem_right _ hz.2))
        · rw [VectorJordan.snd_mul]
          exact add_mem (I.mul_mem_right _ hz.1) (I.mul_mem_right _ hz.2)
    rcases hId K ⟨hK_gr, hK_id⟩ with hbot | htop
    · left
      rw [eq_bot_iff]
      intro a ha
      have hmem : VectorJordan.even D a ∈ K := ⟨ha, I.zero_mem⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrArg (VectorJordan.fst D) hmem
    · right
      rw [eq_top_iff]
      intro a _
      have hmem : VectorJordan.even D 1 ∈ K := htop ▸ trivial
      simpa using I.mul_mem_left a hmem.1
  · intro hSimple
    let _ : Nontrivial Γ := hSimple.nontrivial
    refine ⟨⟨1, 1, fun h11 ↦ (one_ne_zero : (1 : Γ) ≠ 0) (by
      simpa [mul_one] using congrArg (VectorJordan.fst D) h11)⟩, fun K ⟨hK_gr, hKL, _⟩ ↦ ?_⟩
    let I₀ : Ideal Γ :=
      { carrier := {a : Γ | VectorJordan.even D a ∈ K}
        zero_mem' := K.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          change VectorJordan.even D (a + b) ∈ K
          rw [VectorJordan.even_add]
          exact K.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          change VectorJordan.even D (c * a) ∈ K
          rw [← VectorJordan.even_mul_even]
          exact hKL (VectorJordan.even D c) _ ha }
    let I₁ : Ideal Γ :=
      { carrier := {b : Γ | VectorJordan.odd D b ∈ K}
        zero_mem' := K.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          change VectorJordan.odd D (a + b) ∈ K
          rw [VectorJordan.odd_add]
          exact K.add_mem ha hb
        smul_mem' := fun c {b} hb ↦ by
          change VectorJordan.odd D (c * b) ∈ K
          rw [← VectorJordan.even_mul_odd]
          exact hKL (VectorJordan.even D c) _ hb }
    have hK_iff : ∀ z : VectorJordan D, z ∈ K ↔ VectorJordan.fst D z ∈ I₀ ∧
        VectorJordan.snd D z ∈ I₁ := fun z ↦ by
      constructor
      · intro hz
        have h0 : proj (vectorJordanGrading R D) 0 z ∈ K := hK_gr 0 z hz
        have h1 : proj (vectorJordanGrading R D) 1 z ∈ K := hK_gr 1 z hz
        rw [proj_vectorJordanGrading_zero] at h0
        rw [proj_vectorJordanGrading_one] at h1
        exact ⟨h0, h1⟩
      · rintro ⟨hz0, hz1⟩
        rw [← VectorJordan.even_add_odd_fst_snd D z]
        exact K.add_mem hz0 hz1
    have hI₀_le_I₁ : I₀ ≤ I₁ := fun a ha ↦ by
      have h := hKL (VectorJordan.odd D 1) (VectorJordan.even D a) ha
      rw [VectorJordan.odd_mul_even, one_mul] at h
      exact h
    have hD_I₁_to_I₀ : ∀ b ∈ I₁, D b ∈ I₀ := fun b hb ↦ by
      have h := hKL (VectorJordan.odd D 1) (VectorJordan.odd D b) hb
      rw [VectorJordan.odd_mul_odd, D.map_one_eq_zero, zero_mul, one_mul, zero_sub,
        VectorJordan.even_neg] at h
      have hneg : VectorJordan.even D (D b) ∈ K := neg_neg (VectorJordan.even D (D b)) ▸ K.neg_mem h
      exact hneg
    have hI₀_diff : I₀.IsDifferential D :=
      Ideal.isDifferential_iff.mpr fun a ha ↦ hD_I₁_to_I₀ a (hI₀_le_I₁ ha)
    rcases hSimple.eq_bot_or_eq_top hI₀_diff with hI₀_bot | hI₀_top
    · left
      have hD_vanish : ∀ b ∈ I₁, D b = 0 := fun b hb ↦ by
        have hmem := hD_I₁_to_I₀ b hb
        rwa [hI₀_bot, Submodule.mem_bot] at hmem
      have hI₁_diff : I₁.IsDifferential D :=
        Ideal.isDifferential_iff.mpr fun b hb ↦ by rw [hD_vanish b hb]; exact I₁.zero_mem
      rcases hSimple.eq_bot_or_eq_top hI₁_diff with hI₁_bot | hI₁_top
      · rw [eq_bot_iff]
        intro z hz
        obtain ⟨hz0, hz1⟩ := (hK_iff z).mp hz
        rw [hI₀_bot, Submodule.mem_bot] at hz0
        rw [hI₁_bot, Submodule.mem_bot] at hz1
        exact VectorJordan.ext D hz0 hz1
      · exfalso
        apply hD
        ext a
        exact hD_vanish a (hI₁_top ▸ trivial)
    · right
      rw [eq_top_iff]
      intro z _
      have h1K : (1 : VectorJordan D) ∈ K := by
        change VectorJordan.even D 1 ∈ K
        have h1I₀ : (1 : Γ) ∈ I₀ := hI₀_top ▸ trivial
        exact h1I₀
      have hmul := hKL z 1 h1K
      rwa [mul_one] at hmul

/-- Sharpness of `D ≠ 0` in `isSimpleSuperalgebra_vectorJordan_iff`: for any nontrivial commutative
`R`-algebra `Γ`, `J(Γ, 0)` is not a simple superalgebra because its odd component `Γ̄` is a proper
nonzero graded ideal. -/
theorem not_isSimpleSuperalgebra_vectorJordan_zero (R : Type*) {Γ : Type*} [CommRing R]
    [CommRing Γ] [Nontrivial Γ] [Algebra R Γ] :
    ¬ BinaryLie.IsSimpleSuperalgebra R (vectorJordanGrading R (0 : Derivation R Γ Γ)) := by
  rintro ⟨_, hId⟩
  let D₀ : Derivation R Γ Γ := 0
  let M : Submodule R (VectorJordan D₀) := vectorJordanGrading R D₀ 1
  have hM_gr : IsGradedSubmodule (vectorJordanGrading R D₀) M := by
    intro p z hz
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_vectorJordanGrading_zero, (mem_vectorJordanGrading_one_iff.mp hz)]
      exact M.zero_mem
    · rw [proj_vectorJordanGrading_one, mem_vectorJordanGrading_one_iff, VectorJordan.fst_odd]
  have hM_id : BinaryLie.IsTwoSidedIdeal R M := by
    refine ⟨fun w z hz ↦ ?_, fun z hz w ↦ ?_⟩
    · rw [mem_vectorJordanGrading_one_iff] at hz ⊢
      simp [D₀, hz]
    · rw [mem_vectorJordanGrading_one_iff] at hz ⊢
      simp [D₀, hz]
  rcases hId M ⟨hM_gr, hM_id⟩ with hbot | htop
  · have hmem : VectorJordan.odd D₀ 1 ∈ M := by simp [M]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg (VectorJordan.snd D₀) hmem)
  · have hmem : VectorJordan.even D₀ 1 ∈ M := htop ▸ trivial
    rw [mem_vectorJordanGrading_one_iff, VectorJordan.fst_even] at hmem
    exact one_ne_zero hmem

/-! ### 3. Checkerboard `2 × 2` endomorphism matrix superalgebra and McCrimmon's embedding -/

section McCrimmonEmbedding
open Matrix

/-- Parity map `Fin 2 → ZMod 2` sending `0 ↦ 0` and `1 ↦ 1`, used for the checkerboard `2 × 2`
endomorphism matrix grading. -/
def endMatrixParity (i : Fin 2) : ZMod 2 := if i = 0 then 0 else 1

/-- Definitional unfolding of `endMatrixParity`. -/
theorem endMatrixParity_def (i : Fin 2) : endMatrixParity i = if i = 0 then 0 else 1 := rfl

/-- Parity of `0 : Fin 2` is `0`. -/
@[simp, grind =] theorem endMatrixParity_zero : endMatrixParity 0 = 0 := rfl
/-- Parity of `1 : Fin 2` is `1`. -/
@[simp, grind =] theorem endMatrixParity_one : endMatrixParity 1 = 1 := rfl

/-- Checkerboard `ZMod 2`-grading on the `2 × 2` endomorphism matrix algebra
`Matrix (Fin 2) (Fin 2) (Module.End R Γ)` (`M₂^{1,1}(\mathrm{End}_R(Γ))`), where degree `0`
consists of diagonal matrices and degree `1` consists of off-diagonal matrices. -/
def endMatrixGrading (R Γ : Type*) [CommRing R] [AddCommGroup Γ] [Module R Γ] (d : ZMod 2) :
    Submodule R (Matrix (Fin 2) (Fin 2) (Module.End R Γ)) where
  carrier := {M | ∀ i j : Fin 2, endMatrixParity i + endMatrixParity j ≠ d → M i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

/-- Membership criterion for `endMatrixGrading R Γ d`. -/
@[simp, grind =]
theorem mem_endMatrixGrading_iff {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    {d : ZMod 2} {M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)} :
    M ∈ endMatrixGrading R Γ d ↔
      ∀ i j : Fin 2, endMatrixParity i + endMatrixParity j ≠ d → M i j = 0 := Iff.rfl

/-- Homogeneous projection onto `endMatrixGrading R Γ d` masking entries of parity `d`. -/
def endMatrixProj (R Γ : Type*) [CommRing R] [AddCommGroup Γ] [Module R Γ] (d : ZMod 2) :
    Matrix (Fin 2) (Fin 2) (Module.End R Γ) →ₗ[R] Matrix (Fin 2) (Fin 2) (Module.End R Γ) where
  toFun M := Matrix.of fun i j ↦ if endMatrixParity i + endMatrixParity j = d then M i j else 0
  map_add' A B := by ext i j v; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' r A := by
    ext i j v; simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Entrywise formula for `endMatrixProj R Γ d M i j`. -/
@[simp, grind =]
theorem endMatrixProj_apply (R Γ : Type*) [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) (i j : Fin 2) :
    endMatrixProj R Γ d M i j =
      if endMatrixParity i + endMatrixParity j = d then M i j else 0 := rfl

/-- `endMatrixProj R Γ d` maps every matrix into `endMatrixGrading R Γ d`. -/
theorem endMatrixProj_mem (R Γ : Type*) [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) :
    endMatrixProj R Γ d M ∈ endMatrixGrading R Γ d :=
  fun _ _ hij ↦ by simp [hij]

private theorem endMatrixProj_eq_self_of_mem {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    [Module R Γ] {d : ZMod 2} {M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)}
    (hM : M ∈ endMatrixGrading R Γ d) : endMatrixProj R Γ d M = M :=
  Matrix.ext fun i j ↦ by
    by_cases hij : endMatrixParity i + endMatrixParity j = d <;> simp [hij, hM i j]

private theorem endMatrixProj_eq_zero_of_mem_ne {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
    [Module R Γ] {d₁ d₂ : ZMod 2} (hne : d₁ ≠ d₂) {M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)}
    (hM : M ∈ endMatrixGrading R Γ d₁) : endMatrixProj R Γ d₂ M = 0 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : endMatrixParity i + endMatrixParity j = d₂
    · simp [hij, hM i j (hij ▸ hne.symm)]
    · simp [hij]

/-- Computable `DirectSum.Decomposition` for `endMatrixGrading R Γ`. -/
instance instDecompositionEndMatrixGrading (R Γ : Type*) [CommRing R] [AddCommGroup Γ]
    [Module R Γ] : DirectSum.Decomposition (endMatrixGrading R Γ) :=
  let mkP (d : ZMod 2) :
      Matrix (Fin 2) (Fin 2) (Module.End R Γ) →ₗ[R] ↥(endMatrixGrading R Γ d) :=
    (endMatrixProj R Γ d).codRestrict (endMatrixGrading R Γ d) (endMatrixProj_mem R Γ d)
  DirectSum.Decomposition.ofLinearMap (endMatrixGrading R Γ)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(endMatrixGrading R Γ d)) 0).comp (mkP 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(endMatrixGrading R Γ d)) 1).comp (mkP 1))
    (LinearMap.ext fun M ↦ Matrix.ext fun i j ↦ by
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, endMatrixProj_apply,
        LinearMap.id_apply, Matrix.add_apply]
      rcases eq_zero_or_eq_one (endMatrixParity i + endMatrixParity j) with h | h <;> simp [h])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun M ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · have h0 : mkP 0 (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) = M :=
          Subtype.ext <| by rw [LinearMap.codRestrict_apply]; exact endMatrixProj_eq_self_of_mem M.2
        have h1 : mkP 1 (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) = 0 :=
          Subtype.ext <| by
            rw [LinearMap.codRestrict_apply, Submodule.coe_zero]
            exact endMatrixProj_eq_zero_of_mem_ne (by decide) M.2
        rw [h0, h1, map_zero, add_zero]
      · have h0 : mkP 0 (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) = 0 :=
          Subtype.ext <| by
            rw [LinearMap.codRestrict_apply, Submodule.coe_zero]
            exact endMatrixProj_eq_zero_of_mem_ne (by decide) M.2
        have h1 : mkP 1 (M : Matrix (Fin 2) (Fin 2) (Module.End R Γ)) = M :=
          Subtype.ext <| by rw [LinearMap.codRestrict_apply]; exact endMatrixProj_eq_self_of_mem M.2
        rw [h0, h1, map_zero, zero_add])

/-- Computable `R`-superalgebra structure on `Matrix (Fin 2) (Fin 2) (Module.End R Γ)` equipped
with `endMatrixGrading R Γ`. -/
instance instGradedAlgebraEndMatrixGrading (R Γ : Type*) [CommRing R] [AddCommGroup Γ]
    [Module R Γ] : GradedAlgebra (endMatrixGrading R Γ) :=
  { instDecompositionEndMatrixGrading R Γ with
    one_mem := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (by decide) hij
    mul_mem := fun {d₁ d₂ A B} hA hB i j hij ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hterm (k : Fin 2) : A i k * B k j = 0 := by
        by_cases hik : endMatrixParity i + endMatrixParity k = d₁
        · have hkj : endMatrixParity k + endMatrixParity j ≠ d₂ := fun hkj ↦ hij <| by
            rw [← hik, ← hkj]; fin_cases i <;> fin_cases k <;> fin_cases j <;> decide
          rw [hB k j hkj, mul_zero]
        · rw [hA i k hik, zero_mul]
      rw [hterm 0, hterm 1, add_zero] }

/-- The `2 × 2` `R`-endomorphism matrix `[[R_a, 4 R_b ∘ D + 2 R_{D(b)}], [-R_b, R_a]]` associated
to `x = a + b̄ ∈ VectorJordan D` in McCrimmon's speciality representation. -/
def mccrimmonMatrix (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    Matrix (Fin 2) (Fin 2) (Module.End R Γ) :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => LinearMap.mulRight R (VectorJordan.fst D x)
    | 0, 1 =>
      (4 : R) • (LinearMap.mulRight R (VectorJordan.snd D x)).comp D.toLinearMap +
        (2 : R) • LinearMap.mulRight R (D (VectorJordan.snd D x))
    | 1, 0 => -LinearMap.mulRight R (VectorJordan.snd D x)
    | 1, 1 => LinearMap.mulRight R (VectorJordan.fst D x)

/-- Definitional unfolding of `mccrimmonMatrix R D x`. -/
theorem mccrimmonMatrix_def (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonMatrix R D x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => LinearMap.mulRight R (VectorJordan.fst D x)
        | 0, 1 =>
          (4 : R) • (LinearMap.mulRight R (VectorJordan.snd D x)).comp D.toLinearMap +
            (2 : R) • LinearMap.mulRight R (D (VectorJordan.snd D x))
        | 1, 0 => -LinearMap.mulRight R (VectorJordan.snd D x)
        | 1, 1 => LinearMap.mulRight R (VectorJordan.fst D x) := rfl

/-- Upper-left `(0, 0)` entry of `mccrimmonMatrix R D x`. -/
@[simp, grind =]
theorem mccrimmonMatrix_zero_zero {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonMatrix R D x 0 0 = LinearMap.mulRight R (VectorJordan.fst D x) := rfl

/-- Upper-right `(0, 1)` entry of `mccrimmonMatrix R D x`. -/
@[simp, grind =]
theorem mccrimmonMatrix_zero_one {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonMatrix R D x 0 1 =
      (4 : R) • (LinearMap.mulRight R (VectorJordan.snd D x)).comp D.toLinearMap +
        (2 : R) • LinearMap.mulRight R (D (VectorJordan.snd D x)) := rfl

/-- Lower-left `(1, 0)` entry of `mccrimmonMatrix R D x`. -/
@[simp, grind =]
theorem mccrimmonMatrix_one_zero {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonMatrix R D x 1 0 = -LinearMap.mulRight R (VectorJordan.snd D x) := rfl

/-- Lower-right `(1, 1)` entry of `mccrimmonMatrix R D x`. -/
@[simp, grind =]
theorem mccrimmonMatrix_one_one {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonMatrix R D x 1 1 = LinearMap.mulRight R (VectorJordan.fst D x) := rfl

private theorem mccrimmonMatrix_add {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (x y : VectorJordan D) :
    mccrimmonMatrix R D (x + y) = mccrimmonMatrix R D x + mccrimmonMatrix R D y := by
  ext i j u
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply,
        mccrimmonMatrix_zero_zero, mccrimmonMatrix_zero_one, mccrimmonMatrix_one_zero,
        mccrimmonMatrix_one_one, VectorJordan.fst_add, VectorJordan.snd_add, map_add,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, Derivation.coeFn_coe]
      try simp only [Algebra.smul_def (R := R) (A := Γ)]
      ring

private theorem mccrimmonMatrix_smul {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (r : R) (x : VectorJordan D) :
    mccrimmonMatrix R D (r • x) = r • mccrimmonMatrix R D x := by
  ext i j u
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
        mccrimmonMatrix_zero_zero, mccrimmonMatrix_zero_one, mccrimmonMatrix_one_zero,
        mccrimmonMatrix_one_one, VectorJordan.fst_smul, VectorJordan.snd_smul, D.map_smul,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, Derivation.coeFn_coe]
      simp only [Algebra.smul_def (R := R) (A := Γ)]; ring

private theorem mccrimmonMatrix_even_mem {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (a : Γ) :
    mccrimmonMatrix R D (VectorJordan.even D a) ∈ endMatrixGrading R Γ 0 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | (ext u; simp)

private theorem mccrimmonMatrix_odd_mem {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (D : Derivation R Γ Γ) (b : Γ) :
    mccrimmonMatrix R D (VectorJordan.odd D b) ∈ endMatrixGrading R Γ 1 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | (ext u; simp)

/-- McCrimmon's graded homomorphism `J(Γ, D) → M₂^{1,1}(\mathrm{End}_R(Γ))^{(+)s}` sending
`x = a + b̄` to `SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D x)`. -/
def mccrimmonEmbedding (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)] [CommRing Γ]
    [Algebra R Γ] (D : Derivation R Γ Γ) :
    SuperAlgHom R (vectorJordanGrading R D) (superSymGrading R (endMatrixGrading R Γ)) :=
  let fLin : VectorJordan D →ₗ[R] SuperSymAlg (endMatrixGrading R Γ) :=
    { toFun := fun x ↦ SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D x)
      map_add' := fun x y ↦ by rw [mccrimmonMatrix_add, SuperSymAlg.of_add]
      map_smul' := fun r x ↦ by rw [mccrimmonMatrix_smul, RingHom.id_apply, SuperSymAlg.of_smul] }
  { toLinearMap := fLin
    map_mem' := fun {d x} hx ↦ by
      rw [mem_superSymGrading_iff, mem_endMatrixGrading_iff]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [mem_vectorJordanGrading_zero_iff] at hx
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd (by decide) hij | (ext u; simp [fLin, hx])
      · rw [mem_vectorJordanGrading_one_iff] at hx
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd (by decide) hij | (ext u; simp [fLin, hx])
    map_mul' := fun x y ↦ by
      have check2 : ∀ p q : SuperSymAlg (endMatrixGrading R Γ),
          (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ) p =
            (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ) q → p = q := fun p q h ↦ by
        apply (SuperSymAlg.toAssoc (endMatrixGrading R Γ)).injective
        refine sub_eq_zero.mp (eq_zero_of_two_smul_eq_zero (R := R) ?_)
        rw [smul_sub, h, sub_self]
      have h_ee : ∀ a b : Γ, fLin (VectorJordan.even D a * VectorJordan.even D b) =
          fLin (VectorJordan.even D a) * fLin (VectorJordan.even D b) := fun a b ↦ by
        apply check2; rw [VectorJordan.even_mul_even]
        have hm := SuperSymAlg.of_mul_of_of_mem R (endMatrixGrading R Γ)
          (mccrimmonMatrix_even_mem D a) (mccrimmonMatrix_even_mem D b)
        change (2 : R) • mccrimmonMatrix R D (VectorJordan.even D (a * b)) =
          (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ)
            (SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.even D a)) *
              SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.even D b)))
        rw [hm, SuperSymAlg.toAssoc_of, smul_smul, mul_invOf_self, one_smul, koszulSign_zero_left,
          one_smul]
        ext i j u
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def (R := R) (A := Γ),
            map_ofNat]) <;> ring
      have h_eo : ∀ a b : Γ, fLin (VectorJordan.even D a * VectorJordan.odd D b) =
          fLin (VectorJordan.even D a) * fLin (VectorJordan.odd D b) := fun a b ↦ by
        apply check2; rw [VectorJordan.even_mul_odd]
        have hm := SuperSymAlg.of_mul_of_of_mem R (endMatrixGrading R Γ)
          (mccrimmonMatrix_even_mem D a) (mccrimmonMatrix_odd_mem D b)
        change (2 : R) • mccrimmonMatrix R D (VectorJordan.odd D (a * b)) =
          (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ)
            (SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.even D a)) *
              SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.odd D b)))
        rw [hm, SuperSymAlg.toAssoc_of, smul_smul, mul_invOf_self, one_smul, koszulSign_zero_left,
          one_smul]
        ext i j u
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, D.leibniz,
            Algebra.smul_def (R := R) (A := Γ), map_ofNat]) <;> ring
      have h_oe : ∀ a b : Γ, fLin (VectorJordan.odd D a * VectorJordan.even D b) =
          fLin (VectorJordan.odd D a) * fLin (VectorJordan.even D b) := fun a b ↦ by
        apply check2; rw [VectorJordan.odd_mul_even]
        have hm := SuperSymAlg.of_mul_of_of_mem R (endMatrixGrading R Γ)
          (mccrimmonMatrix_odd_mem D a) (mccrimmonMatrix_even_mem D b)
        change (2 : R) • mccrimmonMatrix R D (VectorJordan.odd D (a * b)) =
          (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ)
            (SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.odd D a)) *
              SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.even D b)))
        rw [hm, SuperSymAlg.toAssoc_of, smul_smul, mul_invOf_self, one_smul, koszulSign_zero_right,
          one_smul]
        ext i j u
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, D.leibniz,
            Algebra.smul_def (R := R) (A := Γ), map_ofNat]) <;> ring
      have h_oo : ∀ a b : Γ, fLin (VectorJordan.odd D a * VectorJordan.odd D b) =
          fLin (VectorJordan.odd D a) * fLin (VectorJordan.odd D b) := fun a b ↦ by
        apply check2; rw [VectorJordan.odd_mul_odd]
        have hm := SuperSymAlg.of_mul_of_of_mem R (endMatrixGrading R Γ)
          (mccrimmonMatrix_odd_mem D a) (mccrimmonMatrix_odd_mem D b)
        change (2 : R) • mccrimmonMatrix R D (VectorJordan.even D (D a * b - a * D b)) =
          (2 : R) • SuperSymAlg.toAssoc (endMatrixGrading R Γ)
            (SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.odd D a)) *
              SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D (VectorJordan.odd D b)))
        rw [hm, SuperSymAlg.toAssoc_of, smul_smul, mul_invOf_self, one_smul, koszulSign_one_one,
          Units.neg_smul, one_smul]
        ext i j u
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, D.leibniz,
            Algebra.smul_def (R := R) (A := Γ), map_ofNat]) <;> ring
      change fLin (x * y) = fLin x * fLin y
      rw [← VectorJordan.even_add_odd_fst_snd D x, ← VectorJordan.even_add_odd_fst_snd D y]
      simp only [add_mul, mul_add, map_add, h_ee, h_eo, h_oe, h_oo] }

/-- Evaluation formula for `mccrimmonEmbedding R D x`. -/
@[grind =]
theorem mccrimmonEmbedding_apply (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ) (x : VectorJordan D) :
    mccrimmonEmbedding R D x =
      SuperSymAlg.of (endMatrixGrading R Γ) (mccrimmonMatrix R D x) := rfl

/-- Unwrapping `mccrimmonEmbedding R D x` in `M₂^{1,1}(\mathrm{End}_R(Γ))` yields
`mccrimmonMatrix R D x`. -/
@[simp, grind =]
theorem toAssoc_mccrimmonEmbedding (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ) (x : VectorJordan D) :
    SuperSymAlg.toAssoc (endMatrixGrading R Γ) (mccrimmonEmbedding R D x) =
      mccrimmonMatrix R D x := rfl

/-- McCrimmon's embedding preserves the multiplicative identity `1`. -/
@[simp]
theorem mccrimmonEmbedding_one (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ) :
    mccrimmonEmbedding R D 1 = 1 := by
  apply (SuperSymAlg.toAssoc (endMatrixGrading R Γ)).injective
  change mccrimmonMatrix R D 1 = 1
  ext i j u
  fin_cases i <;> fin_cases j <;>
    simp [mccrimmonMatrix, VectorJordan.fst_one, VectorJordan.snd_one]

/-- McCrimmon's homomorphism `mccrimmonEmbedding R D` is injective for every commutative
`R`-algebra `Γ` and derivation `D`. -/
theorem mccrimmonEmbedding_injective (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ) :
    Function.Injective (mccrimmonEmbedding R D) := by
  intro x y hxy
  have hmat := congrArg (SuperSymAlg.toAssoc (endMatrixGrading R Γ)) hxy
  rw [toAssoc_mccrimmonEmbedding, toAssoc_mccrimmonEmbedding] at hmat
  have h00 := DFunLike.congr_fun (congr_fun (congr_fun hmat 0) 0) 1
  have h10 := DFunLike.congr_fun (congr_fun (congr_fun hmat 1) 0) 1
  simp only [mccrimmonMatrix_zero_zero, mccrimmonMatrix_one_zero, LinearMap.neg_apply,
    LinearMap.mulRight_apply, one_mul, neg_inj] at h00 h10
  exact VectorJordan.ext D h00 h10

section McCrimmonTheorem
universe u v

/-- McCrimmon's speciality theorem: over any commutative ring `R` in which `2` is invertible, the
Jordan superalgebra of vector type `J(Γ, D)` is special. -/
theorem isSpecialJordanSuperalgebra_vectorJordan (R : Type u) {Γ : Type v} [CommRing R]
    [Invertible (2 : R)] [CommRing Γ] [Algebra R Γ] (D : Derivation R Γ Γ) :
    IsSpecialJordanSuperalgebra R (vectorJordanGrading R D) := by
  let B := Matrix (Fin 2) (Fin 2) (Module.End R Γ)
  let B' := ULift.{u} B
  let _ : Ring B' := ULift.ring
  let _ : Algebra R B' := ULift.algebra
  let e : B' ≃ₗ[R] B := ULift.moduleEquiv
  let ℬ := endMatrixGrading R Γ
  let ℬ' : ZMod 2 → Submodule R B' := comapGrading ℬ e
  let gB : GradedAlgebra ℬ' :=
    { instDecompositionComapGrading ℬ e with
      one_mem := SetLike.GradedOne.one_mem (A := ℬ)
      mul_mem := fun {_ _ _ _} ha hb ↦ SetLike.GradedMul.mul_mem (A := ℬ) ha hb }
  let _ : GradedAlgebra ℬ' := gB
  have hup_add : ∀ a b : B, (ULift.up (a + b) : B') = ULift.up a + ULift.up b :=
    fun _ _ ↦ ULift.ext rfl
  have hup_smul : ∀ (r : R) (a : B), (ULift.up (r • a) : B') = r • ULift.up a :=
    fun _ _ ↦ ULift.ext rfl
  have hup_mul : ∀ a b : B, (ULift.up (a * b) : B') = ULift.up a * ULift.up b :=
    fun _ _ ↦ ULift.ext rfl
  have hup_units : ∀ (v : ℤˣ) (a : B), (ULift.up (v • a) : B') = v • ULift.up a :=
    fun v a ↦ by rcases Int.units_eq_one_or v with rfl | rfl <;> exact ULift.ext (by simp)
  let fLin : SuperSymAlg ℬ →ₗ[R] SuperSymAlg ℬ' :=
    { toFun := fun m ↦ SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ m))
      map_add' := fun m₁ m₂ ↦ by rw [SuperSymAlg.toAssoc_add, hup_add, SuperSymAlg.of_add]
      map_smul' := fun r m ↦ by
        rw [SuperSymAlg.toAssoc_smul, hup_smul, RingHom.id_apply, SuperSymAlg.of_smul] }
  have hhom : ∀ {i j : ZMod 2} {a b : B}, a ∈ ℬ i → b ∈ ℬ j →
      fLin (SuperSymAlg.of ℬ a * SuperSymAlg.of ℬ b) =
        fLin (SuperSymAlg.of ℬ a) * fLin (SuperSymAlg.of ℬ b) := by
    intro i j a b ha hb
    have ha' : (ULift.up a : B') ∈ ℬ' i := ha
    have hb' : (ULift.up b : B') ∈ ℬ' j := hb
    rw [SuperSymAlg.of_mul_of_of_mem R ℬ ha hb]
    change SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ (SuperSymAlg.of ℬ _))) =
      SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ (SuperSymAlg.of ℬ a))) *
        SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ (SuperSymAlg.of ℬ b)))
    rw [SuperSymAlg.toAssoc_of, SuperSymAlg.toAssoc_of, SuperSymAlg.toAssoc_of,
      SuperSymAlg.of_mul_of_of_mem R ℬ' ha' hb', hup_smul, hup_add, hup_mul, hup_units, hup_mul]
  let liftHom : SuperAlgHom R (superSymGrading R ℬ) (superSymGrading R ℬ') :=
    { toLinearMap := fLin
      map_mul' := fun m₁ m₂ ↦ by
        change fLin (m₁ * m₂) = fLin m₁ * fLin m₂
        set x := SuperSymAlg.toAssoc ℬ m₁
        set y := SuperSymAlg.toAssoc ℬ m₂
        have hm₁ : m₁ = SuperSymAlg.of ℬ (proj ℬ 0 x) + SuperSymAlg.of ℬ (proj ℬ 1 x) := by
          rw [← SuperSymAlg.of_add, proj_zero_add_proj_one, SuperSymAlg.of_toAssoc]
        have hm₂ : m₂ = SuperSymAlg.of ℬ (proj ℬ 0 y) + SuperSymAlg.of ℬ (proj ℬ 1 y) := by
          rw [← SuperSymAlg.of_add, proj_zero_add_proj_one, SuperSymAlg.of_toAssoc]
        rw [hm₁, hm₂]
        simp only [add_mul, mul_add, map_add, hhom (proj_mem ℬ _ _) (proj_mem ℬ _ _)]
      map_mem' := fun _ _ hm ↦ hm }
  have hlift_inj : Function.Injective liftHom := fun m₁ m₂ h ↦ by
    have h' := congrArg (fun z ↦ (SuperSymAlg.toAssoc ℬ' z).down) h
    change (SuperSymAlg.toAssoc ℬ' (SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ m₁)))).down =
      (SuperSymAlg.toAssoc ℬ' (SuperSymAlg.of ℬ' (ULift.up (SuperSymAlg.toAssoc ℬ m₂)))).down at h'
    rw [SuperSymAlg.toAssoc_of, SuperSymAlg.toAssoc_of] at h'
    exact (SuperSymAlg.toAssoc ℬ).injective h'
  exact ⟨B', inferInstance, inferInstance, ℬ', gB,
    liftHom.comp (mccrimmonEmbedding R D), hlift_inj.comp (mccrimmonEmbedding_injective R D)⟩

end McCrimmonTheorem
end McCrimmonEmbedding

/-! ### 4. Concrete characteristic-zero non-vacuity witness on `(ℚ[X], d/dX)` -/

/-- Concrete characteristic-zero witness on the polynomial differential algebra `(ℚ[X], d/dX)`:
the vector-type Jordan superalgebra `J(ℚ[X], d/dX)` is simultaneously simple and special. -/
theorem isSimpleAndSpecial_vectorJordan_polynomial_rat :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    BinaryLie.IsSimpleSuperalgebra ℚ
        (vectorJordanGrading ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])) ∧
      IsSpecialJordanSuperalgebra ℚ
        (vectorJordanGrading ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hD : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) ≠ 0 := by
    intro h0
    have hX := DFunLike.congr_fun h0 Polynomial.X
    simp at hX
  exact ⟨(isSimpleSuperalgebra_vectorJordan_iff ℚ hD).mpr
      Polynomial.isSimpleDifferentialRing_derivative'_rat,
    isSpecialJordanSuperalgebra_vectorJordan ℚ _⟩

end Papers.arxiv_1007_2772
