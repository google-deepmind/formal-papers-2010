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

public import PaperLib.Algebra.NonAssoc.BinaryLie.SuperalgebraB2
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Operators
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Ring.Associator

/-!
# Jordan Superalgebras, Graded Subsuperalgebras, and Supersymmetrized Algebras

This module formalizes the foundational definitions, operator identities, graded morphisms and
subsuperalgebras, supersymmetrized associative superalgebras, and speciality of Jordan superalgebras
from the opening section of V. N. Zhelyabin, *New Examples of Simple Jordan Superalgebras over an
Arbitrary Field of Characteristic Zero* (`arXiv:1007.2772`), proved in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-1007.2772».associator`: the non-associative associator
  `(x, z, y) = (x * z) * y - x * (z * y)` and its multilinearity rules.
- `Papers.«arxiv-1007.2772».IsJordanSuperalgebra`,
  `Papers.«arxiv-1007.2772».isJordanSuperalgebra_iff`: typeclass characterizing Jordan superalgebras
  via grading preservation, Koszul supercommutativity, commutation of right multiplications by `a`
  and `a * a`, and the linearized super-Jordan operator identity.
- `Papers.«arxiv-1007.2772».associator_mul_middle`: the middle-product associator identity
  `(x, t * z, y) = (-1)^{p(x)p(t)} t * (x, z, y) + (-1)^{p(y)p(z)} (x, t, y) * z`.
- `Papers.«arxiv-1007.2772».IsUnital`, `Papers.«arxiv-1007.2772».SuperAlgHom`,
  `Papers.«arxiv-1007.2772».Subsuperalgebra`: unitality (including evenness of two-sided units and
  invariance under `BinaryLie.SuperAlgEquiv`), graded algebra homomorphisms, and bundled graded
  subsuperalgebras inheriting `IsJordanSuperalgebra`.
- `Papers.«arxiv-1007.2772».SuperSymAlg`, `Papers.«arxiv-1007.2772».superSymGrading`,
  `Papers.«arxiv-1007.2772».IsSpecialJordanSuperalgebra`: the supersymmetrized Jordan superalgebra
  `B^{(+)s}` with `a ∘_s b = ⅟2 • (a * b + (-1)^{p(a)p(b)} • (b * a))` and speciality via injective
  graded homomorphisms.

## Source correspondence

- `main.tex`, lines 196--278: `ZMod 2`-graded superalgebras,
  homogeneous operator identities (1), (2), (3), and middle associator identity (4).
- `main.tex`, lines 281--307: supersymmetrized algebra `B^{(+)s}` and
  special Jordan superalgebras.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1007_2772

open Superalgebra

/-! ### 1. Associator, Jordan superalgebras, middle-product law, morphisms, and subsuperalgebras -/

private lemma units_smul_mul_left {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_right {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N F : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [FunLike F M N] [LinearMapClass F R M N]
    (f : F) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_comm_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (u : ℤˣ) (r : R) (x : M) : u • (r • x) = r • (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

section Associator

/-- The associator `(x, z, y) = (x * z) * y - x * (z * y)` in a non-associative ring `J`. -/
abbrev associator {J : Type*} [NonUnitalNonAssocRing J] (x z y : J) : J :=
  _root_.associator x z y

section AssociatorOps
variable {R J : Type*} [NonUnitalNonAssocRing J]

/-- Definitional unfolding of `associator`. -/
theorem associator_def (x z y : J) : associator x z y = (x * z) * y - x * (z * y) := rfl

/-- Evaluation formula for `associator x z y`. -/
@[grind =]
theorem associator_apply (x z y : J) : associator x z y = (x * z) * y - x * (z * y) := rfl

/-- The associator vanishes when its first argument is zero. -/
@[simp, grind =]
theorem associator_zero_left (z y : J) : associator (0 : J) z y = 0 := by simp [associator_apply]

/-- The associator vanishes when its middle argument is zero. -/
@[simp, grind =]
theorem associator_zero_mid (x y : J) : associator x (0 : J) y = 0 := by simp [associator_apply]

/-- The associator vanishes when its third argument is zero. -/
@[simp, grind =]
theorem associator_zero_right (x z : J) : associator x z (0 : J) = 0 := by simp [associator_apply]

/-- Additivity of `associator` in its first argument. -/
theorem associator_add_left (x₁ x₂ z y : J) :
    associator (x₁ + x₂) z y = associator x₁ z y + associator x₂ z y := by
  simp only [associator_apply, add_mul]; abel

/-- Additivity of `associator` in its middle argument. -/
theorem associator_add_mid (x z₁ z₂ y : J) :
    associator x (z₁ + z₂) y = associator x z₁ y + associator x z₂ y := by
  simp only [associator_apply, add_mul, mul_add]; abel

/-- Additivity of `associator` in its third argument. -/
theorem associator_add_right (x z y₁ y₂ : J) :
    associator x z (y₁ + y₂) = associator x z y₁ + associator x z y₂ := by
  simp only [associator_apply, mul_add]; abel

/-- Negation in the first argument of `associator`. -/
@[simp, grind =]
theorem associator_neg_left (x z y : J) : associator (-x) z y = -associator x z y := by
  simp only [associator_apply, neg_mul]; abel

/-- Negation in the middle argument of `associator`. -/
@[simp, grind =]
theorem associator_neg_mid (x z y : J) : associator x (-z) y = -associator x z y := by
  simp only [associator_apply, neg_mul, mul_neg]; abel

/-- Negation in the third argument of `associator`. -/
@[simp, grind =]
theorem associator_neg_right (x z y : J) : associator x z (-y) = -associator x z y := by
  simp only [associator_apply, mul_neg]; abel

section AssociatorSMul
variable [Semiring R] [Module R J]

/-- Scalar linearity of `associator` in its first argument. -/
@[simp, grind =]
theorem associator_smul_left [IsScalarTower R J J] (r : R) (x z y : J) :
    associator (r • x) z y = r • associator x z y := by
  simp only [associator_apply, smul_mul_assoc, smul_sub]

/-- Scalar linearity of `associator` in its middle argument. -/
@[simp, grind =]
theorem associator_smul_mid [IsScalarTower R J J] [SMulCommClass R J J] (r : R) (x z y : J) :
    associator x (r • z) y = r • associator x z y := by
  simp only [associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar linearity of `associator` in its third argument. -/
@[simp, grind =]
theorem associator_smul_right [SMulCommClass R J J] (r : R) (x z y : J) :
    associator x z (r • y) = r • associator x z y := by
  simp only [associator_apply, mul_smul_comm, smul_sub]

end AssociatorSMul
end AssociatorOps
end Associator

/-- A *Jordan superalgebra* over a commutative ring `R` is an internally `ZMod 2`-graded
non-unital non-associative `R`-algebra `(J, 𝒥)` whose homogeneous elements satisfy grading
preservation, Koszul supercommutativity, commutation of right multiplications by `a` and `a * a`,
and the linearized super-Jordan operator identity. -/
class IsJordanSuperalgebra (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocRing J]
    [Module R J] [IsScalarTower R J J] [SMulCommClass R J J]
    (𝒥 : ZMod 2 → Submodule R J) [DirectSum.Decomposition 𝒥] : Prop where
  /-- Multiplication respects the `ZMod 2`-grading: `𝒥 i * 𝒥 j ⊆ 𝒥 (i + j)`. -/
  mul_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃a b : J⦄, a ∈ 𝒥 i → b ∈ 𝒥 j → a * b ∈ 𝒥 (i + j)
  /-- Koszul supercommutativity on homogeneous elements: `a * b = (-1)^{ij} • (b * a)`. -/
  mul_supercomm :
    ∀ ⦃i j : ZMod 2⦄ ⦃a b : J⦄, a ∈ 𝒥 i → b ∈ 𝒥 j → a * b = koszulSign i j • (b * a)
  /-- Right multiplication by `a * a` commutes with right multiplication by `a` for homogeneous
  `a`: `(x * (a * a)) * a = (x * a) * (a * a)`. -/
  rmul_sq_comm :
    ∀ ⦃i : ZMod 2⦄ ⦃a : J⦄, a ∈ 𝒥 i → ∀ x : J, (x * (a * a)) * a = (x * a) * (a * a)
  /-- Linearized super-Jordan operator identity on homogeneous `a ∈ 𝒥 i`, `b ∈ 𝒥 j`, `c ∈ 𝒥 k`. -/
  super_jordan :
    ∀ ⦃i j k : ZMod 2⦄ ⦃a b c : J⦄, a ∈ 𝒥 i → b ∈ 𝒥 j → c ∈ 𝒥 k → ∀ x : J,
      ((x * a) * b) * c +
          (koszulSign i j * koszulSign i k * koszulSign j k) • (((x * c) * b) * a) +
          koszulSign j k • (x * ((a * c) * b)) =
        (x * a) * (b * c) + koszulSign i j • ((x * b) * (a * c)) +
          (koszulSign i k * koszulSign j k) • ((x * c) * (a * b))

/-- Characterization of `IsJordanSuperalgebra R 𝒥` by its four defining identities. -/
theorem isJordanSuperalgebra_iff {R J : Type*} [CommRing R] [NonUnitalNonAssocRing J]
    [Module R J] [IsScalarTower R J J] [SMulCommClass R J J]
    {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥] :
    IsJordanSuperalgebra R 𝒥 ↔
      (∀ (i j : ZMod 2) (a b : J), a ∈ 𝒥 i → b ∈ 𝒥 j → a * b ∈ 𝒥 (i + j)) ∧
      (∀ (i j : ZMod 2) (a b : J), a ∈ 𝒥 i → b ∈ 𝒥 j → a * b = koszulSign i j • (b * a)) ∧
      (∀ (i : ZMod 2) (a : J), a ∈ 𝒥 i → ∀ x : J, (x * (a * a)) * a = (x * a) * (a * a)) ∧
      (∀ (i j k : ZMod 2) (a b c : J), a ∈ 𝒥 i → b ∈ 𝒥 j → c ∈ 𝒥 k → ∀ x : J,
        ((x * a) * b) * c +
            (koszulSign i j * koszulSign i k * koszulSign j k) • (((x * c) * b) * a) +
            koszulSign j k • (x * ((a * c) * b)) =
          (x * a) * (b * c) + koszulSign i j • ((x * b) * (a * c)) +
            (koszulSign i k * koszulSign j k) • ((x * c) * (a * b))) :=
  ⟨fun h ↦ ⟨fun _ _ _ _ ha hb ↦ h.mul_mem_grading ha hb,
    fun _ _ _ _ ha hb ↦ h.mul_supercomm ha hb,
    fun _ _ ha x ↦ h.rmul_sq_comm ha x,
    fun _ _ _ _ _ _ ha hb hc x ↦ h.super_jordan ha hb hc x⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨fun _ _ _ _ ha hb ↦ h₁ _ _ _ _ ha hb,
    fun _ _ _ _ ha hb ↦ h₂ _ _ _ _ ha hb,
    fun _ _ ha x ↦ h₃ _ _ ha x,
    fun _ _ _ _ _ _ ha hb hc x ↦ h₄ _ _ _ _ _ _ ha hb hc x⟩⟩

section JordanIdentities
variable {R J : Type*} [CommRing R] [NonUnitalNonAssocRing J] [Module R J]
variable [IsScalarTower R J J] [SMulCommClass R J J]
variable {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥] [IsJordanSuperalgebra R 𝒥]

/-- Even homogeneous elements in a Jordan superalgebra commute with all elements. -/
theorem mul_comm_of_mem_zero_left {a : J} (ha : a ∈ 𝒥 0) (x : J) : a * x = x * a := by
  rw [← proj_zero_add_proj_one 𝒥 x, mul_add, add_mul]
  have h0 := IsJordanSuperalgebra.mul_supercomm (R := R) (𝒥 := 𝒥) ha (proj_mem 𝒥 0 x)
  have h1 := IsJordanSuperalgebra.mul_supercomm (R := R) (𝒥 := 𝒥) ha (proj_mem 𝒥 1 x)
  simp only [koszulSign_zero_left, one_smul] at h0 h1
  rw [h0, h1]

/-- Odd homogeneous elements in a Jordan superalgebra anticommute. -/
theorem odd_mul_odd_anticomm {x y : J} (hx : x ∈ 𝒥 1) (hy : y ∈ 𝒥 1) : x * y = -(y * x) := by
  simpa using IsJordanSuperalgebra.mul_supercomm (R := R) (𝒥 := 𝒥) hx hy

/-- Middle-product associator identity in any Jordan superalgebra: for homogeneous elements
`x ∈ 𝒥 px`, `t ∈ 𝒥 pt`, `z ∈ 𝒥 pz`, and `y ∈ 𝒥 py`,
`(x, t * z, y) = (-1)^{px · pt} • (t * (x, z, y)) + (-1)^{py · pz} • ((x, t, y) * z)`. -/
theorem associator_mul_middle {px pt pz py : ZMod 2} {x t z y : J}
    (hx : x ∈ 𝒥 px) (ht : t ∈ 𝒥 pt) (hz : z ∈ 𝒥 pz) (hy : y ∈ 𝒥 py) :
    associator x (t * z) y =
      koszulSign px pt • (t * associator x z y) + koszulSign py pz • (associator x t y * z) := by
  have h1 := IsJordanSuperalgebra.super_jordan (R := R) (𝒥 := 𝒥) ht hy hz x
  have h2 := IsJordanSuperalgebra.super_jordan (R := R) (𝒥 := 𝒥) hz hx hy t
  have htz : t * z ∈ 𝒥 (pt + pz) := IsJordanSuperalgebra.mul_mem_grading (R := R) ht hz
  have hty : t * y ∈ 𝒥 (pt + py) := IsJordanSuperalgebra.mul_mem_grading (R := R) ht hy
  have hzy : z * y ∈ 𝒥 (pz + py) := IsJordanSuperalgebra.mul_mem_grading (R := R) hz hy
  have hxy : x * y ∈ 𝒥 (px + py) := IsJordanSuperalgebra.mul_mem_grading (R := R) hx hy
  have hxz : x * z ∈ 𝒥 (px + pz) := IsJordanSuperalgebra.mul_mem_grading (R := R) hx hz
  have hxz_y : (x * z) * y ∈ 𝒥 ((px + pz) + py) :=
    IsJordanSuperalgebra.mul_mem_grading (R := R) hxz hy
  have r2_1 : ((t * z) * x) * y = (koszulSign pt px * koszulSign pz px) • ((x * (t * z)) * y) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) htz hx, koszulSign_add_left,
      units_smul_mul_left]
  have r2_2 : ((t * y) * x) * z = (koszulSign pt px * koszulSign py px) • ((x * (t * y)) * z) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) hty hx, koszulSign_add_left,
      units_smul_mul_left]
  have r2_3 : t * ((z * y) * x) =
      (koszulSign pz px * koszulSign py px) • (t * (x * (z * y))) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) hzy hx, koszulSign_add_left,
      units_smul_mul_right]
  have r2_4 : (t * z) * (x * y) =
      (koszulSign pt px * koszulSign pt py * koszulSign pz px * koszulSign pz py) •
        ((x * y) * (t * z)) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) htz hxy, koszulSign_add_left,
      koszulSign_add_right, koszulSign_add_right]
    rcases eq_zero_or_eq_one px with rfl | rfl <;>
      rcases eq_zero_or_eq_one pt with rfl | rfl <;>
      rcases eq_zero_or_eq_one pz with rfl | rfl <;>
      rcases eq_zero_or_eq_one py with rfl | rfl <;> simp
  have r2_5 : (t * x) * (z * y) =
      (koszulSign pt px * koszulSign pz py) • ((x * t) * (y * z)) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) ht hx,
      IsJordanSuperalgebra.mul_supercomm (R := R) hz hy,
      units_smul_mul_left, units_smul_mul_right, smul_smul]
  have r2_6 : (t * y) * (z * x) =
      (koszulSign pz px * koszulSign pt pz * koszulSign pt px *
        koszulSign py pz * koszulSign py px) • ((x * z) * (t * y)) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) hz hx, units_smul_mul_right,
      IsJordanSuperalgebra.mul_supercomm (R := R) hty hxz, koszulSign_add_left,
      koszulSign_add_right, koszulSign_add_right]
    rcases eq_zero_or_eq_one px with rfl | rfl <;>
      rcases eq_zero_or_eq_one pt with rfl | rfl <;>
      rcases eq_zero_or_eq_one pz with rfl | rfl <;>
      rcases eq_zero_or_eq_one py with rfl | rfl <;> simp
  have r1_2 : ((x * z) * y) * t =
      (koszulSign px pt * koszulSign pz pt * koszulSign py pt) • (t * ((x * z) * y)) := by
    rw [IsJordanSuperalgebra.mul_supercomm (R := R) hxz_y ht, koszulSign_add_left,
      koszulSign_add_left]
  rw [r2_1, r2_2, r2_3, r2_4, r2_5, r2_6] at h2
  rw [r1_2] at h1
  have h1' := congrArg (fun w : J ↦ koszulSign py pz • w) h1
  have h2' := congrArg (fun w : J ↦ koszulSign (pt + pz) px • w) h2
  have hcomb := congrArg₂ (· - ·) h2' h1'
  simp only [associator_apply, mul_sub, sub_mul]
  rcases eq_zero_or_eq_one px with rfl | rfl <;>
    rcases eq_zero_or_eq_one pt with rfl | rfl <;>
    rcases eq_zero_or_eq_one pz with rfl | rfl <;>
    rcases eq_zero_or_eq_one py with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one, mul_one,
        mul_neg, neg_neg, one_smul, Units.neg_smul, smul_add, smul_neg] at hcomb ⊢
      exact eq_of_sub_eq_zero (by convert sub_eq_zero.mpr hcomb using 1; abel)

end JordanIdentities

/-! ### Unitality, graded homomorphisms, and subsuperalgebras -/

section Unitality

/-- A multiplicative structure `J` is *unital* if it possesses a two-sided multiplicative identity
element `e` satisfying `e * x = x` and `x * e = x` for all `x : J`. -/
abbrev IsUnital (J : Type*) [Mul J] : Prop := _root_.IsUnital J

/-- Definitional unfolding of `IsUnital J`. -/
theorem isUnital_def (J : Type*) [Mul J] :
    IsUnital J = (∃ e : J, ∀ x : J, e * x = x ∧ x * e = x) :=
  propext ⟨fun ⟨e, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, he⟩⟩

/-- Characterization of `IsUnital J` by existence of a two-sided identity element. -/
@[simp, grind =]
theorem isUnital_iff {J : Type*} [Mul J] :
    IsUnital J ↔ ∃ e : J, ∀ x : J, e * x = x ∧ x * e = x :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, he⟩⟩

/-- Every `NonAssocRing` is unital, witnessed by `1`. -/
theorem IsUnital.of_nonAssocRing (J : Type*) [NonAssocRing J] : IsUnital J :=
  MulOneClass.isUnital

/-- Unitality is invariant under `BinaryLie.SuperAlgEquiv`. -/
theorem superAlgEquiv_isUnital_iff {R S T : Type*} [CommRing R]
    [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
    {𝒮 : ZMod 2 → Submodule R S} {𝒯 : ZMod 2 → Submodule R T}
    (f : BinaryLie.SuperAlgEquiv R 𝒮 𝒯) :
    IsUnital S ↔ IsUnital T := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨f e, fun y ↦ ?_⟩⟩, fun ⟨e, he⟩ ↦ ⟨⟨f.symm e, fun x ↦ ?_⟩⟩⟩
  · rw [← f.apply_symm_apply y, ← f.map_mul, ← f.map_mul, (he (f.symm y)).1, (he (f.symm y)).2]
    exact ⟨rfl, rfl⟩
  · rw [← f.symm_apply_apply x, ← f.symm.map_mul, ← f.symm.map_mul, (he (f x)).1, (he (f x)).2]
    exact ⟨rfl, rfl⟩

/-- In any `ZMod 2`-graded algebra `(J, 𝒥)` whose multiplication respects the grading, every
two-sided identity element `e` automatically belongs to the even component `𝒥 0`. -/
theorem mem_zero_of_isTwoSidedUnit {R J : Type*} [CommRing R] [NonUnitalNonAssocRing J]
    [Module R J] (𝒥 : ZMod 2 → Submodule R J) [DirectSum.Decomposition 𝒥]
    (hmul : ∀ ⦃i j : ZMod 2⦄ ⦃a b : J⦄, a ∈ 𝒥 i → b ∈ 𝒥 j → a * b ∈ 𝒥 (i + j))
    {e : J} (he : ∀ x : J, e * x = x ∧ x * e = x) : e ∈ 𝒥 0 := by
  set e₀ := proj 𝒥 0 e
  set e₁ := proj 𝒥 1 e
  have he_decomp : e₀ + e₁ = e := proj_zero_add_proj_one 𝒥 e
  have h01_eq : e₀ * e₁ = 0 := by
    have hmul_e₀ : e₀ * e₀ + e₀ * e₁ = e₀ := by
      rw [← mul_add, he_decomp, (he e₀).2]
    have h00_mem : e₀ * e₀ ∈ 𝒥 0 := by simpa using hmul (proj_mem 𝒥 0 e) (proj_mem 𝒥 0 e)
    have h01_mem : e₀ * e₁ ∈ 𝒥 1 := by simpa using hmul (proj_mem 𝒥 0 e) (proj_mem 𝒥 1 e)
    have hp := congrArg (proj 𝒥 1) hmul_e₀
    rwa [map_add, proj_of_mem_ne 𝒥 h00_mem (by decide), proj_of_mem_same 𝒥 h01_mem,
      proj_of_mem_ne 𝒥 (proj_mem 𝒥 0 e) (by decide), zero_add] at hp
  have he₁_zero : e₁ = 0 := by
    have hmul_e₁ : e₀ * e₁ + e₁ * e₁ = e₁ := by
      rw [← add_mul, he_decomp, (he e₁).1]
    rw [h01_eq, zero_add] at hmul_e₁
    have h11_mem : e₁ * e₁ ∈ 𝒥 0 := by
      simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using hmul (proj_mem 𝒥 1 e) (proj_mem 𝒥 1 e)
    exact eq_zero_of_mem_of_mem_add_one 𝒥 (i := 0) (hmul_e₁ ▸ h11_mem) (proj_mem 𝒥 1 e)
  rw [← he_decomp, he₁_zero, add_zero]
  exact proj_mem 𝒥 0 e

end Unitality

section Morphisms

/-- A parity-preserving `R`-algebra homomorphism between `ZMod 2`-graded non-unital non-associative
`R`-algebras `(S, 𝒮)` and `(T, 𝒯)`. -/
structure SuperAlgHom (R : Type*) {S T : Type*} [CommRing R]
    [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
    (𝒮 : ZMod 2 → Submodule R S) (𝒯 : ZMod 2 → Submodule R T) extends S →ₗ[R] T where
  /-- Preserves multiplication. -/
  map_mul' : ∀ x y : S, toFun (x * y) = toFun x * toFun y
  /-- Maps each homogeneous piece `𝒮 i` into `𝒯 i`. -/
  map_mem' : ∀ ⦃i : ZMod 2⦄ ⦃x : S⦄, x ∈ 𝒮 i → toFun x ∈ 𝒯 i

namespace SuperAlgHom
section Basic
variable {R S T U : Type*} [CommRing R]
variable [NonUnitalNonAssocRing S] [Module R S] [NonUnitalNonAssocRing T] [Module R T]
variable [NonUnitalNonAssocRing U] [Module R U]
variable {𝒮 : ZMod 2 → Submodule R S} {𝒯 : ZMod 2 → Submodule R T} {𝒰 : ZMod 2 → Submodule R U}

attribute [coe] SuperAlgHom.toLinearMap

/-- Coercion of a `SuperAlgHom` to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (SuperAlgHom R 𝒮 𝒯) (S →ₗ[R] T) :=
  ⟨SuperAlgHom.toLinearMap⟩

/-- `FunLike` instance for `SuperAlgHom`. -/
instance instFunLike : FunLike (SuperAlgHom R 𝒮 𝒯) S T where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance for `SuperAlgHom`. -/
instance instLinearMapClass : LinearMapClass (SuperAlgHom R 𝒮 𝒯) R S T where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- `SuperAlgHom.toFun` agrees with function coercion. -/
theorem toFun_eq_coe (f : SuperAlgHom R 𝒮 𝒯) : f.toFun = ⇑f := rfl

/-- Coercion of a `SuperAlgHom` to `S →ₗ[R] T` agrees with function coercion. -/
@[simp, norm_cast]
theorem coe_toLinearMap (f : SuperAlgHom R 𝒮 𝒯) : ⇑(f : S →ₗ[R] T) = f := rfl

/-- A graded algebra homomorphism preserves multiplication. -/
@[simp, grind =]
theorem map_mul (f : SuperAlgHom R 𝒮 𝒯) (x y : S) : f (x * y) = f x * f y := f.map_mul' x y

/-- A graded homomorphism maps `𝒮 i` into `𝒯 i`. -/
theorem map_mem (f : SuperAlgHom R 𝒮 𝒯) {i : ZMod 2} {x : S} (hx : x ∈ 𝒮 i) : f x ∈ 𝒯 i :=
  f.map_mem' hx

/-- Extensionality for `SuperAlgHom`. -/
@[ext]
theorem ext {f g : SuperAlgHom R 𝒮 𝒯} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Composition of graded algebra homomorphisms. -/
def comp (g : SuperAlgHom R 𝒯 𝒰) (f : SuperAlgHom R 𝒮 𝒯) : SuperAlgHom R 𝒮 𝒰 where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mul' x y := by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [f.map_mul, g.map_mul]
  map_mem' _ _ hx := g.map_mem (f.map_mem hx)

/-- Evaluation of the composition `g.comp f`. -/
@[simp, grind =]
theorem comp_apply (g : SuperAlgHom R 𝒯 𝒰) (f : SuperAlgHom R 𝒮 𝒯) (x : S) :
    g.comp f x = g (f x) := rfl

end Basic
end SuperAlgHom

/-- Pullback of `IsJordanSuperalgebra` along an injective graded algebra homomorphism. -/
theorem IsJordanSuperalgebra.of_injective_superAlgHom {R S T : Type*} [CommRing R]
    [NonUnitalNonAssocRing S] [Module R S] [IsScalarTower R S S] [SMulCommClass R S S]
    [NonUnitalNonAssocRing T] [Module R T] [IsScalarTower R T T] [SMulCommClass R T T]
    {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯] [IsJordanSuperalgebra R 𝒯]
    (f : SuperAlgHom R 𝒮 𝒯) (hf : Function.Injective f) :
    IsJordanSuperalgebra R 𝒮 where
  mul_mem_grading {i j a b} ha hb := by
    have hmem : f (a * b) ∈ 𝒯 (i + j) := by
      rw [f.map_mul]
      exact IsJordanSuperalgebra.mul_mem_grading (R := R) (f.map_mem ha) (f.map_mem hb)
    have hdecomp : f (proj 𝒮 0 (a * b)) + f (proj 𝒮 1 (a * b)) = f (a * b) := by
      rw [← map_add, proj_zero_add_proj_one]
    have h0 : f (proj 𝒮 0 (a * b)) ∈ 𝒯 0 := f.map_mem (proj_mem 𝒮 0 (a * b))
    have h1 : f (proj 𝒮 1 (a * b)) ∈ 𝒯 1 := f.map_mem (proj_mem 𝒮 1 (a * b))
    rw [mem_iff_proj_eq_self 𝒮]
    apply hf
    rcases eq_zero_or_eq_one (i + j) with hij | hij
    · rw [hij] at hmem ⊢
      have hp := congrArg (proj 𝒯 0) hdecomp
      rwa [map_add, proj_of_mem_same 𝒯 h0, proj_of_mem_ne 𝒯 h1 (by decide),
        proj_of_mem_same 𝒯 hmem, add_zero] at hp
    · rw [hij] at hmem ⊢
      have hp := congrArg (proj 𝒯 1) hdecomp
      rwa [map_add, proj_of_mem_ne 𝒯 h0 (by decide), proj_of_mem_same 𝒯 h1,
        proj_of_mem_same 𝒯 hmem, zero_add] at hp
  mul_supercomm {i j a b} ha hb := hf <| by
    rw [f.map_mul, map_units_smul, f.map_mul]
    exact IsJordanSuperalgebra.mul_supercomm (R := R) (f.map_mem ha) (f.map_mem hb)
  rmul_sq_comm {i a} ha x := hf <| by
    simp only [f.map_mul]
    exact IsJordanSuperalgebra.rmul_sq_comm (R := R) (f.map_mem ha) (f x)
  super_jordan {i j k a b c} ha hb hc x := hf <| by
    simp only [map_add, map_units_smul, f.map_mul]
    exact IsJordanSuperalgebra.super_jordan (R := R) (f.map_mem ha) (f.map_mem hb) (f.map_mem hc)
      (f x)

/-- `IsJordanSuperalgebra` is invariant under `BinaryLie.SuperAlgEquiv`. -/
theorem superAlgEquiv_isJordanSuperalgebra_iff {R S T : Type*} [CommRing R]
    [NonUnitalNonAssocRing S] [Module R S] [IsScalarTower R S S] [SMulCommClass R S S]
    [NonUnitalNonAssocRing T] [Module R T] [IsScalarTower R T T] [SMulCommClass R T T]
    {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮]
    {𝒯 : ZMod 2 → Submodule R T} [DirectSum.Decomposition 𝒯]
    (e : BinaryLie.SuperAlgEquiv R 𝒮 𝒯) :
    IsJordanSuperalgebra R 𝒮 ↔ IsJordanSuperalgebra R 𝒯 :=
  ⟨fun _ ↦ IsJordanSuperalgebra.of_injective_superAlgHom
      ⟨e.symm.toLinearEquiv.toLinearMap, e.symm.map_mul, fun _ _ hx ↦ e.symm.map_mem hx⟩
      e.symm.injective,
   fun _ ↦ IsJordanSuperalgebra.of_injective_superAlgHom
      ⟨e.toLinearEquiv.toLinearMap, e.map_mul, fun _ _ hx ↦ e.map_mem hx⟩
      e.injective⟩

end Morphisms

section Subsuperalgebra

/-- A *subsuperalgebra* of a `ZMod 2`-graded non-unital non-associative `R`-algebra `(J, 𝒥)` is an
`R`-submodule closed under the homogeneous projections `proj 𝒥 i` and under multiplication. -/
structure Subsuperalgebra (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocRing J]
    [Module R J] (𝒥 : ZMod 2 → Submodule R J) [DirectSum.Decomposition 𝒥] extends
    Submodule R J where
  /-- Closed under homogeneous projections. -/
  proj_mem' : ∀ (i : ZMod 2) ⦃x : J⦄, x ∈ carrier → proj 𝒥 i x ∈ carrier
  /-- Closed under multiplication. -/
  mul_mem' : ∀ ⦃x y : J⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace Subsuperalgebra
section Basic
variable {R J : Type*} [CommRing R] [NonUnitalNonAssocRing J] [Module R J]
variable {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥]

/-- `SetLike` instance for `Subsuperalgebra R 𝒥`. -/
instance instSetLike : SetLike (Subsuperalgebra R 𝒥) J where
  coe S := S.carrier
  coe_injective p q h := by cases p; cases q; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance for `Subsuperalgebra R 𝒥`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subsuperalgebra R 𝒥) J where
  add_mem {S} := S.add_mem'
  zero_mem {S} := S.zero_mem'
  neg_mem {S} _ hx := S.toSubmodule.neg_mem hx

/-- `SMulMemClass` instance for `Subsuperalgebra R 𝒥`. -/
instance instSMulMemClass : SMulMemClass (Subsuperalgebra R 𝒥) R J where
  smul_mem {S} := S.smul_mem'

/-- Membership in `S.toSubmodule` agrees with membership in `S`. -/
@[simp]
theorem mem_toSubmodule {S : Subsuperalgebra R 𝒥} {x : J} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Every `Subsuperalgebra` is a graded `R`-submodule of `(J, 𝒥)`. -/
theorem isGradedSubmodule (S : Subsuperalgebra R 𝒥) : IsGradedSubmodule 𝒥 S.toSubmodule :=
  fun i _ hx ↦ S.proj_mem' i hx

/-- Closure of a `Subsuperalgebra` under homogeneous projections. -/
theorem proj_mem (S : Subsuperalgebra R 𝒥) (i : ZMod 2) {x : J} (hx : x ∈ S) :
    proj 𝒥 i x ∈ S := S.proj_mem' i hx

/-- Closure of a `Subsuperalgebra` under multiplication. -/
theorem mul_mem (S : Subsuperalgebra R 𝒥) {x y : J} (hx : x ∈ S) (hy : y ∈ S) :
    x * y ∈ S := S.mul_mem' hx hy

/-- Extensionality for `Subsuperalgebra`. -/
@[ext]
theorem ext {S₁ S₂ : Subsuperalgebra R 𝒥} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Induced `NonUnitalNonAssocRing` structure on a `Subsuperalgebra`. -/
instance instNonUnitalNonAssocRing (S : Subsuperalgebra R 𝒥) : NonUnitalNonAssocRing ↥S :=
  { (inferInstance : AddCommGroup ↥S.toSubmodule) with
    mul := fun x y ↦ ⟨(x : J) * (y : J), S.mul_mem x.2 y.2⟩
    left_distrib := fun x y z ↦ Subtype.ext (mul_add (x : J) (y : J) (z : J))
    right_distrib := fun x y z ↦ Subtype.ext (add_mul (x : J) (y : J) (z : J))
    zero_mul := fun x ↦ Subtype.ext (zero_mul (x : J))
    mul_zero := fun x ↦ Subtype.ext (mul_zero (x : J)) }

/-- Induced `R`-module structure on a `Subsuperalgebra`. -/
instance instModule (S : Subsuperalgebra R 𝒥) : Module R ↥S :=
  inferInstanceAs (Module R ↥S.toSubmodule)

/-- Coercion of a product in `S` to the ambient superalgebra. -/
@[simp, norm_cast, grind =]
theorem coe_mul (S : Subsuperalgebra R 𝒥) (x y : ↥S) : ((x * y : ↥S) : J) = (x : J) * (y : J) :=
  rfl

/-- Coercion of `0` in `S` to the ambient superalgebra. -/
@[simp, norm_cast]
theorem coe_zero (S : Subsuperalgebra R 𝒥) : ((0 : ↥S) : J) = 0 := rfl

/-- Coercion of a sum in `S` to the ambient superalgebra. -/
@[simp, norm_cast]
theorem coe_add (S : Subsuperalgebra R 𝒥) (x y : ↥S) : ((x + y : ↥S) : J) = (x : J) + (y : J) :=
  rfl

/-- Coercion of a negation in `S` to the ambient superalgebra. -/
@[simp, norm_cast]
theorem coe_neg (S : Subsuperalgebra R 𝒥) (x : ↥S) : ((-x : ↥S) : J) = -(x : J) := rfl

/-- Coercion of a difference in `S` to the ambient superalgebra. -/
@[simp, norm_cast]
theorem coe_sub (S : Subsuperalgebra R 𝒥) (x y : ↥S) : ((x - y : ↥S) : J) = (x : J) - (y : J) :=
  rfl

/-- Coercion of a scalar multiple in `S` to the ambient superalgebra. -/
@[simp, norm_cast]
theorem coe_smul (S : Subsuperalgebra R 𝒥) (r : R) (x : ↥S) :
    ((r • x : ↥S) : J) = r • (x : J) := rfl

/-- Left `R`-scalar compatibility on a `Subsuperalgebra`. -/
instance instIsScalarTower [IsScalarTower R J J] (S : Subsuperalgebra R 𝒥) :
    IsScalarTower R ↥S ↥S :=
  ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r (x : J) (y : J))⟩

/-- Right `R`-scalar compatibility on a `Subsuperalgebra`. -/
instance instSMulCommClass [SMulCommClass R J J] (S : Subsuperalgebra R 𝒥) :
    SMulCommClass R ↥S ↥S :=
  ⟨fun r x y ↦ Subtype.ext (mul_smul_comm r (x : J) (y : J)).symm⟩

/-- Induced `ZMod 2`-grading `subGrading 𝒥 S.toSubmodule` on a `Subsuperalgebra`. -/
def grading (S : Subsuperalgebra R 𝒥) : ZMod 2 → Submodule R ↥S :=
  subGrading 𝒥 S.toSubmodule

/-- Definitional unfolding of `Subsuperalgebra.grading`. -/
theorem grading_def (S : Subsuperalgebra R 𝒥) : S.grading = subGrading 𝒥 S.toSubmodule := rfl

/-- Membership in `S.grading i` is membership of the coerced element in `𝒥 i`. -/
@[simp, grind =]
theorem mem_grading_iff {S : Subsuperalgebra R 𝒥} {i : ZMod 2} {x : ↥S} :
    x ∈ S.grading i ↔ (x : J) ∈ 𝒥 i := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `S.grading`. -/
instance instDecompositionGrading (S : Subsuperalgebra R 𝒥) :
    DirectSum.Decomposition S.grading :=
  decompositionSubGrading 𝒥 S.isGradedSubmodule

/-- Coercion of `proj S.grading i x` to the ambient superalgebra equals `proj 𝒥 i x`. -/
@[simp, grind =]
theorem coe_proj_grading (S : Subsuperalgebra R 𝒥) (i : ZMod 2) (x : ↥S) :
    (proj S.grading i x : J) = proj 𝒥 i (x : J) :=
  @coe_proj_subGrading R J _ _ _ 𝒥 _ S.toSubmodule (instDecompositionGrading S) i x

/-- The canonical graded inclusion `S → J` bundled as a `SuperAlgHom`. -/
def subtypeHom (S : Subsuperalgebra R 𝒥) : SuperAlgHom R S.grading 𝒥 where
  toLinearMap := S.toSubmodule.subtype
  map_mul' _ _ := rfl
  map_mem' _ _ hx := hx

/-- Evaluation of `S.subtypeHom`. -/
@[simp, grind =]
theorem subtypeHom_apply (S : Subsuperalgebra R 𝒥) (x : ↥S) : S.subtypeHom x = (x : J) := rfl

/-- Injectivity of the canonical inclusion `S.subtypeHom`. -/
theorem subtypeHom_injective (S : Subsuperalgebra R 𝒥) : Function.Injective S.subtypeHom :=
  Subtype.coe_injective

/-- Every `Subsuperalgebra` of a Jordan superalgebra is itself a Jordan superalgebra. -/
instance instIsJordanSuperalgebra [IsScalarTower R J J] [SMulCommClass R J J]
    [IsJordanSuperalgebra R 𝒥] (S : Subsuperalgebra R 𝒥) :
    IsJordanSuperalgebra R S.grading :=
  IsJordanSuperalgebra.of_injective_superAlgHom S.subtypeHom S.subtypeHom_injective

end Basic

/-- If a `Subsuperalgebra` of a `NonAssocRing` contains `1`, it is unital. -/
theorem isUnital_of_one_mem {R J : Type*} [CommRing R] [NonAssocRing J] [Module R J]
    {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥]
    (S : Subsuperalgebra R 𝒥) (h1 : (1 : J) ∈ S) : IsUnital ↥S :=
  ⟨⟨⟨1, h1⟩, fun x ↦ ⟨Subtype.ext (one_mul (x : J)), Subtype.ext (mul_one (x : J))⟩⟩⟩

end Subsuperalgebra
end Subsuperalgebra

/-! ### 2. Supersymmetrized associative superalgebra `B^{(+)s}` and speciality -/

/-- Type synonym carrying the supersymmetrized Jordan superproduct
`a ∘_s b = ⅟2 • (a * b + (-1)^{p(a)p(b)} • (b * a))` on an associative `ZMod 2`-graded `R`-algebra
`(B, ℬ)` when `2` is invertible in `R`. -/
def SuperSymAlg {R B : Type*} [CommRing R] [Ring B] [Module R B]
    (_ℬ : ZMod 2 → Submodule R B) : Type _ := B

namespace SuperSymAlg
section Wrap
variable {R B : Type*} [CommRing R] [Ring B] [Module R B] (ℬ : ZMod 2 → Submodule R B)

/-- Equivalence `B ≃ SuperSymAlg ℬ` wrapping an element of `B`. -/
def of : B ≃ SuperSymAlg ℬ := Equiv.refl B

/-- Equivalence `SuperSymAlg ℬ ≃ B` unwrapping to the underlying associative algebra `B`. -/
def toAssoc : SuperSymAlg ℬ ≃ B := Equiv.refl B

/-- Unwrapping `of ℬ b` recovers `b`. -/
@[simp, grind =]
theorem toAssoc_of (b : B) : toAssoc ℬ (of ℬ b) = b := rfl

/-- Wrapping `toAssoc ℬ x` recovers `x`. -/
@[simp, grind =]
theorem of_toAssoc (x : SuperSymAlg ℬ) : of ℬ (toAssoc ℬ x) = x := rfl

/-- Additive commutative group structure on `SuperSymAlg ℬ` inherited from `B`. -/
instance instAddCommGroup : AddCommGroup (SuperSymAlg ℬ) := inferInstanceAs (AddCommGroup B)

/-- `R`-module structure on `SuperSymAlg ℬ` inherited from `B`. -/
instance instModule : Module R (SuperSymAlg ℬ) := inferInstanceAs (Module R B)

/-- `toAssoc ℬ` maps `0` to `0`. -/
@[simp]
theorem toAssoc_zero : toAssoc ℬ 0 = 0 := rfl

/-- `toAssoc ℬ` preserves addition. -/
@[simp]
theorem toAssoc_add (x y : SuperSymAlg ℬ) : toAssoc ℬ (x + y) = toAssoc ℬ x + toAssoc ℬ y := rfl

/-- `toAssoc ℬ` preserves negation. -/
@[simp]
theorem toAssoc_neg (x : SuperSymAlg ℬ) : toAssoc ℬ (-x) = -toAssoc ℬ x := rfl

/-- `toAssoc ℬ` preserves subtraction. -/
@[simp]
theorem toAssoc_sub (x y : SuperSymAlg ℬ) : toAssoc ℬ (x - y) = toAssoc ℬ x - toAssoc ℬ y := rfl

/-- `toAssoc ℬ` preserves `R`-scalar multiplication. -/
@[simp]
theorem toAssoc_smul (r : R) (x : SuperSymAlg ℬ) : toAssoc ℬ (r • x) = r • toAssoc ℬ x := rfl

/-- `of ℬ` maps `0` to `0`. -/
@[simp]
theorem of_zero : of ℬ 0 = 0 := rfl

/-- `of ℬ` preserves addition. -/
@[simp]
theorem of_add (a b : B) : of ℬ (a + b) = of ℬ a + of ℬ b := rfl

/-- `of ℬ` preserves negation. -/
@[simp]
theorem of_neg (a : B) : of ℬ (-a) = -of ℬ a := rfl

/-- `of ℬ` preserves subtraction. -/
@[simp]
theorem of_sub (a b : B) : of ℬ (a - b) = of ℬ a - of ℬ b := rfl

/-- `of ℬ` preserves `R`-scalar multiplication. -/
@[simp]
theorem of_smul (r : R) (a : B) : of ℬ (r • a) = r • of ℬ a := rfl

/-- `R`-linear equivalence `SuperSymAlg ℬ ≃ₗ[R] B`. -/
def toAssocLinearEquiv : SuperSymAlg ℬ ≃ₗ[R] B := LinearEquiv.refl R B

end Wrap

section Ring
variable (R : Type*) {B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B] [Algebra R B]
variable (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- Non-associative unital ring structure on `SuperSymAlg ℬ` with multiplication given by
`jordanSuperProd ℬ (LinearMap.mul R B)` and identity `of ℬ 1`. -/
instance instNonAssocRing : NonAssocRing (SuperSymAlg ℬ) :=
  let mulOp := jordanSuperProd ℬ (LinearMap.mul R B)
  { (inferInstance : AddCommGroup (SuperSymAlg ℬ)) with
    one := of ℬ 1
    mul := fun x y ↦ of ℬ (mulOp (toAssoc ℬ x) (toAssoc ℬ y))
    left_distrib := fun x y z ↦ map_add (mulOp (toAssoc ℬ x)) (toAssoc ℬ y) (toAssoc ℬ z)
    right_distrib := fun x y z ↦ by
      change mulOp (toAssoc ℬ x + toAssoc ℬ y) (toAssoc ℬ z) =
        mulOp (toAssoc ℬ x) (toAssoc ℬ z) + mulOp (toAssoc ℬ y) (toAssoc ℬ z)
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x ↦ by
      change mulOp 0 (toAssoc ℬ x) = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x ↦ map_zero (mulOp (toAssoc ℬ x))
    natCast := fun n ↦ of ℬ n
    natCast_zero := Nat.cast_zero (R := B)
    natCast_succ := fun n ↦ Nat.cast_succ (R := B) n
    intCast := fun n ↦ of ℬ n
    intCast_ofNat := fun n ↦ Int.cast_natCast (R := B) n
    intCast_negSucc := fun n ↦ Int.cast_negSucc (R := B) n
    one_mul := fun x ↦ by
      have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
      have h0 : mulOp 1 (proj ℬ 0 (toAssoc ℬ x)) = proj ℬ 0 (toAssoc ℬ x) := by
        rw [jordanSuperProd_apply_of_mem ℬ _ h1 (proj_mem ℬ 0 _)]
        simp [← two_smul R, smul_smul]
      have h1' : mulOp 1 (proj ℬ 1 (toAssoc ℬ x)) = proj ℬ 1 (toAssoc ℬ x) := by
        rw [jordanSuperProd_apply_of_mem ℬ _ h1 (proj_mem ℬ 1 _)]
        simp [← two_smul R, smul_smul]
      change mulOp 1 (toAssoc ℬ x) = toAssoc ℬ x
      rw [← proj_zero_add_proj_one ℬ (toAssoc ℬ x), map_add, h0, h1']
    mul_one := fun x ↦ by
      have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
      have h0 : mulOp (proj ℬ 0 (toAssoc ℬ x)) 1 = proj ℬ 0 (toAssoc ℬ x) := by
        rw [jordanSuperProd_apply_of_mem ℬ _ (proj_mem ℬ 0 _) h1]
        simp [← two_smul R, smul_smul]
      have h1' : mulOp (proj ℬ 1 (toAssoc ℬ x)) 1 = proj ℬ 1 (toAssoc ℬ x) := by
        rw [jordanSuperProd_apply_of_mem ℬ _ (proj_mem ℬ 1 _) h1]
        simp [← two_smul R, smul_smul]
      change mulOp (toAssoc ℬ x) 1 = toAssoc ℬ x
      rw [← proj_zero_add_proj_one ℬ (toAssoc ℬ x), map_add, LinearMap.add_apply, h0, h1'] }

/-- Left `R`-scalar compatibility on `SuperSymAlg ℬ`. -/
instance instIsScalarTower : IsScalarTower R (SuperSymAlg ℬ) (SuperSymAlg ℬ) :=
  ⟨fun r x y ↦ by
    change jordanSuperProd ℬ (LinearMap.mul R B) (r • toAssoc ℬ x) (toAssoc ℬ y) =
      r • jordanSuperProd ℬ (LinearMap.mul R B) (toAssoc ℬ x) (toAssoc ℬ y)
    rw [map_smul, LinearMap.smul_apply]⟩

/-- Right `R`-scalar compatibility on `SuperSymAlg ℬ`. -/
instance instSMulCommClass : SMulCommClass R (SuperSymAlg ℬ) (SuperSymAlg ℬ) :=
  ⟨fun r x y ↦ by
    change r • jordanSuperProd ℬ (LinearMap.mul R B) (toAssoc ℬ x) (toAssoc ℬ y) =
      jordanSuperProd ℬ (LinearMap.mul R B) (toAssoc ℬ x) (r • toAssoc ℬ y)
    rw [map_smul]⟩

/-- Supersymmetric product formula on homogeneous elements `a ∈ ℬ i` and `b ∈ ℬ j`:
`of ℬ a * of ℬ b = of ℬ (⅟2 • (a * b + (-1)^{ij} • (b * a)))`. -/
theorem of_mul_of_of_mem {i j : ZMod 2} {a b : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) :
    of ℬ a * of ℬ b = of ℬ (⅟(2 : R) • (a * b + koszulSign i j • (b * a))) := by
  change jordanSuperProd ℬ (LinearMap.mul R B) a b =
    ⅟(2 : R) • (a * b + koszulSign i j • (b * a))
  rw [jordanSuperProd_apply_of_mem ℬ _ ha hb]
  rfl

end Ring
end SuperSymAlg

/-- Canonical `ZMod 2`-grading on `SuperSymAlg ℬ` transported from `ℬ`. -/
def superSymGrading (R : Type*) {B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B] [Algebra R B]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] : ZMod 2 → Submodule R (SuperSymAlg ℬ) :=
  comapGrading ℬ (SuperSymAlg.toAssocLinearEquiv ℬ)

/-- Definitional unfolding of `superSymGrading R ℬ`. -/
theorem superSymGrading_def (R : Type*) {B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] :
    superSymGrading R ℬ = comapGrading ℬ (SuperSymAlg.toAssocLinearEquiv ℬ) := rfl

/-- Membership in `superSymGrading R ℬ i` is membership of `SuperSymAlg.toAssoc ℬ x` in `ℬ i`. -/
@[simp, grind =]
theorem mem_superSymGrading_iff (R : Type*) {B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Algebra R B] {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] {i : ZMod 2}
    {x : SuperSymAlg ℬ} :
    x ∈ superSymGrading R ℬ i ↔ SuperSymAlg.toAssoc ℬ x ∈ ℬ i := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `superSymGrading R ℬ`. -/
instance instDecompositionSuperSymGrading (R : Type*) {B : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] :
    DirectSum.Decomposition (superSymGrading R ℬ) :=
  instDecompositionComapGrading ℬ (SuperSymAlg.toAssocLinearEquiv ℬ)

/-- For every associative `ZMod 2`-graded `R`-algebra `(B, ℬ)` with `2` invertible in `R`, the
supersymmetrized algebra `SuperSymAlg ℬ` is a Jordan superalgebra. -/
instance instIsJordanSuperalgebraSuperSymAlg (R : Type*) {B : Type*} [CommRing R]
    [Invertible (2 : R)] [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] :
    IsJordanSuperalgebra R (superSymGrading R ℬ) where
  mul_mem_grading {i j x y} hx hy := by
    rw [mem_superSymGrading_iff] at hx hy ⊢
    have hmul_hom : IsHomogeneousBilinearMap ℬ 0 (LinearMap.mul R B) := fun _ _ _ _ ha hb ↦ by
      rw [add_zero]; exact SetLike.GradedMul.mul_mem ha hb
    change jordanSuperProd ℬ (LinearMap.mul R B) (SuperSymAlg.toAssoc ℬ x)
      (SuperSymAlg.toAssoc ℬ y) ∈ ℬ (i + j)
    have hmem := isHomogeneousBilinearMap_jordanSuperProd ℬ hmul_hom hx hy
    rwa [add_zero] at hmem
  mul_supercomm {i j x y} hx hy :=
    isSuperSymmBilin_jordanSuperProd ℬ (LinearMap.mul R B) hx hy
  rmul_sq_comm {i a} ha x := by
    induction x using DirectSum.Decomposition.inductionOn (superSymGrading R ℬ) with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, add_mul, add_mul, add_mul, hx₁, hx₂]
    | @homogeneous px w =>
      obtain ⟨w, hw⟩ := w
      have ha' : SuperSymAlg.toAssoc ℬ a ∈ ℬ i := ha
      have hw' : SuperSymAlg.toAssoc ℬ w ∈ ℬ px := hw
      set a₀ : B := SuperSymAlg.toAssoc ℬ a
      set w₀ : B := SuperSymAlg.toAssoc ℬ w
      change (SuperSymAlg.of ℬ w₀ * (SuperSymAlg.of ℬ a₀ * SuperSymAlg.of ℬ a₀)) *
          SuperSymAlg.of ℬ a₀ =
        (SuperSymAlg.of ℬ w₀ * SuperSymAlg.of ℬ a₀) *
          (SuperSymAlg.of ℬ a₀ * SuperSymAlg.of ℬ a₀)
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have haa : a₀ * a₀ ∈ ℬ 0 := by simpa using SetLike.GradedMul.mul_mem ha' ha'
        have hsq : SuperSymAlg.of ℬ a₀ * SuperSymAlg.of ℬ a₀ = SuperSymAlg.of ℬ (a₀ * a₀) := by
          rw [SuperSymAlg.of_mul_of_of_mem R ℬ ha' ha', koszulSign_zero_left, one_smul,
            ← two_smul R, smul_smul, invOf_mul_self, one_smul]
        have hwa : ⅟(2 : R) • (w₀ * a₀ + a₀ * w₀) ∈ ℬ px :=
          Submodule.smul_mem _ _ (add_mem (by simpa using SetLike.GradedMul.mul_mem hw' ha')
            (by simpa using SetLike.GradedMul.mul_mem ha' hw'))
        have hwa2 : ⅟(2 : R) • (w₀ * (a₀ * a₀) + (a₀ * a₀) * w₀) ∈ ℬ px :=
          Submodule.smul_mem _ _ (add_mem (by simpa using SetLike.GradedMul.mul_mem hw' haa)
            (by simpa using SetLike.GradedMul.mul_mem haa hw'))
        rw [hsq, SuperSymAlg.of_mul_of_of_mem R ℬ hw' haa, SuperSymAlg.of_mul_of_of_mem R ℬ hw' ha']
        simp only [koszulSign_zero_right, one_smul]
        rw [SuperSymAlg.of_mul_of_of_mem R ℬ hwa2 ha', SuperSymAlg.of_mul_of_of_mem R ℬ hwa haa]
        simp only [koszulSign_zero_right, one_smul]
        change SuperSymAlg.of ℬ (⅟(2 : R) • _) = SuperSymAlg.of ℬ (⅟(2 : R) • _)
        congr 2
        simp only [smul_mul_assoc, mul_smul_comm, ← smul_add]
        congr 1
        simp only [add_mul, mul_add, mul_assoc]; abel
      · have hsq : SuperSymAlg.of ℬ a₀ * SuperSymAlg.of ℬ a₀ = 0 := by
          rw [SuperSymAlg.of_mul_of_of_mem R ℬ ha' ha', koszulSign_one_one, Units.neg_smul,
            one_smul, add_neg_cancel, smul_zero, SuperSymAlg.of_zero]
        rw [hsq, mul_zero, zero_mul, mul_zero]
  super_jordan {i j k a b c} ha hb hc x := by
    induction x using DirectSum.Decomposition.inductionOn (superSymGrading R ℬ) with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, smul_add]
      calc _ = (((x₁ * a) * b) * c +
              (koszulSign i j * koszulSign i k * koszulSign j k) • (((x₁ * c) * b) * a) +
              koszulSign j k • (x₁ * ((a * c) * b))) +
            (((x₂ * a) * b) * c +
              (koszulSign i j * koszulSign i k * koszulSign j k) • (((x₂ * c) * b) * a) +
              koszulSign j k • (x₂ * ((a * c) * b))) := by abel
        _ = ((x₁ * a) * (b * c) + koszulSign i j • ((x₁ * b) * (a * c)) +
              (koszulSign i k * koszulSign j k) • ((x₁ * c) * (a * b))) +
            ((x₂ * a) * (b * c) + koszulSign i j • ((x₂ * b) * (a * c)) +
              (koszulSign i k * koszulSign j k) • ((x₂ * c) * (a * b))) := by rw [hx₁, hx₂]
        _ = _ := by abel
    | @homogeneous pw w =>
      obtain ⟨w, hw⟩ := w
      set u := unnormJordanSuperProd ℬ (LinearMap.mul R B)
      have hmul_eq : ∀ p q : SuperSymAlg ℬ,
          SuperSymAlg.toAssoc ℬ (p * q) =
            ⅟(2 : R) • u (SuperSymAlg.toAssoc ℬ p) (SuperSymAlg.toAssoc ℬ q) := fun _ _ ↦ rfl
      have hu_mem : ∀ {p q : ZMod 2} {x y : B}, x ∈ ℬ p → y ∈ ℬ q → u x y ∈ ℬ (p + q) := by
        intro p q x y hx' hy'
        have hmul_hom : IsHomogeneousBilinearMap ℬ 0 (LinearMap.mul R B) := fun _ _ _ _ h1 h2 ↦ by
          rw [add_zero]; exact SetLike.GradedMul.mul_mem h1 h2
        simpa only [add_zero] using
          isHomogeneousBilinearMap_unnormJordanSuperProd ℬ hmul_hom hx' hy'
      have hu_app : ∀ {p q : ZMod 2} {x y : B}, x ∈ ℬ p → y ∈ ℬ q →
          u x y = x * y + koszulSign p q • (y * x) :=
        fun hx' hy' ↦ unnormJordanSuperProd_apply_of_mem ℬ (LinearMap.mul R B) hx' hy'
      have hto_units : ∀ (v : ℤˣ) (p : SuperSymAlg ℬ),
          SuperSymAlg.toAssoc ℬ (v • p) = v • SuperSymAlg.toAssoc ℬ p :=
        fun v p ↦ by rcases Int.units_eq_one_or v with rfl | rfl <;> simp
      apply (SuperSymAlg.toAssoc ℬ).injective
      simp only [SuperSymAlg.toAssoc_add, hto_units, hmul_eq, map_smul,
        LinearMap.smul_apply, smul_smul]
      have hu_comm : ∀ (v : ℤˣ) (r : R) (p : B), v • (r • p) = r • (v • p) :=
        fun v r p ↦ units_smul_comm_smul v r p
      simp only [hu_comm, ← smul_add]
      congr 1
      set w₀ : B := SuperSymAlg.toAssoc ℬ w
      set a₀ : B := SuperSymAlg.toAssoc ℬ a
      set b₀ : B := SuperSymAlg.toAssoc ℬ b
      set c₀ : B := SuperSymAlg.toAssoc ℬ c
      have hw' : w₀ ∈ ℬ pw := hw
      have ha' : a₀ ∈ ℬ i := ha
      have hb' : b₀ ∈ ℬ j := hb
      have hc' : c₀ ∈ ℬ k := hc
      rw [hu_app (hu_mem (hu_mem hw' ha') hb') hc',
        hu_app (hu_mem (hu_mem hw' hc') hb') ha',
        hu_app hw' (hu_mem (hu_mem ha' hc') hb'),
        hu_app (hu_mem hw' ha') hb', hu_app (hu_mem hw' hc') hb', hu_app (hu_mem ha' hc') hb',
        hu_app (hu_mem hw' ha') (hu_mem hb' hc'),
        hu_app (hu_mem hw' hb') (hu_mem ha' hc'),
        hu_app (hu_mem hw' hc') (hu_mem ha' hb'),
        hu_app hw' ha', hu_app hw' hc', hu_app ha' hc',
        hu_app hb' hc', hu_app hw' hb', hu_app ha' hb']
      rcases eq_zero_or_eq_one pw with rfl | rfl <;>
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one k with rfl | rfl <;>
        · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
            koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one, mul_one,
            one_smul, Units.neg_smul, add_mul, mul_add, neg_mul, mul_neg,
            neg_add_rev, neg_neg, mul_assoc]
          abel

section Speciality
universe u v

/-- A `ZMod 2`-graded `R`-algebra `(J, 𝒥)` (with `2` invertible in `R`) is a *special Jordan
superalgebra* if it embeds via an injective `SuperAlgHom` into `SuperSymAlg ℬ` for some associative
`ZMod 2`-graded `R`-algebra `(B, ℬ)`. -/
def IsSpecialJordanSuperalgebra (R : Type u) {J : Type v} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing J] [Module R J] (𝒥 : ZMod 2 → Submodule R J) : Prop :=
  ∃ (B : Type max u v) (_ : Ring B) (_ : Algebra R B) (ℬ : ZMod 2 → Submodule R B)
    (_ : GradedAlgebra ℬ) (f : SuperAlgHom R 𝒥 (superSymGrading R ℬ)),
    Function.Injective f

/-- Definitional unfolding of `IsSpecialJordanSuperalgebra`. -/
theorem isSpecialJordanSuperalgebra_def (R : Type u) {J : Type v} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing J] [Module R J] (𝒥 : ZMod 2 → Submodule R J) :
    IsSpecialJordanSuperalgebra R 𝒥 =
      ∃ (B : Type max u v) (_ : Ring B) (_ : Algebra R B) (ℬ : ZMod 2 → Submodule R B)
        (_ : GradedAlgebra ℬ) (f : SuperAlgHom R 𝒥 (superSymGrading R ℬ)),
        Function.Injective f := rfl

/-- Characterization of `IsSpecialJordanSuperalgebra R 𝒥` via an injective graded homomorphism into
a supersymmetrized associative superalgebra. -/
theorem isSpecialJordanSuperalgebra_iff (R : Type u) {J : Type v} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing J] [Module R J] {𝒥 : ZMod 2 → Submodule R J} :
    IsSpecialJordanSuperalgebra R 𝒥 ↔
      ∃ (B : Type max u v) (_ : Ring B) (_ : Algebra R B) (ℬ : ZMod 2 → Submodule R B)
        (_ : GradedAlgebra ℬ) (f : SuperAlgHom R 𝒥 (superSymGrading R ℬ)),
        Function.Injective f := Iff.rfl

/-- Every special Jordan superalgebra is a Jordan superalgebra. -/
theorem IsSpecialJordanSuperalgebra.isJordanSuperalgebra (R : Type u) {J : Type v} [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing J] [Module R J] [IsScalarTower R J J]
    [SMulCommClass R J J] {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥]
    (h : IsSpecialJordanSuperalgebra R 𝒥) : IsJordanSuperalgebra R 𝒥 := by
  obtain ⟨B, _, _, ℬ, _, f, hf⟩ := h
  exact IsJordanSuperalgebra.of_injective_superAlgHom f hf

/-- Every `Subsuperalgebra` of a special Jordan superalgebra is special. -/
theorem Subsuperalgebra.isSpecialJordanSuperalgebra (R : Type u) {J : Type v} [CommRing R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing J] [Module R J]
    {𝒥 : ZMod 2 → Submodule R J} [DirectSum.Decomposition 𝒥]
    (S : Subsuperalgebra R 𝒥) (h : IsSpecialJordanSuperalgebra R 𝒥) :
    IsSpecialJordanSuperalgebra R S.grading := by
  obtain ⟨B, instR, instA, ℬ, instG, f, hf⟩ := h
  exact ⟨B, instR, instA, ℬ, instG, f.comp S.subtypeHom, hf.comp S.subtypeHom_injective⟩

end Speciality

end Papers.arxiv_1007_2772
