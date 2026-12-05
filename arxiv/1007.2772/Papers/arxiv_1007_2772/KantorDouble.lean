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

public import PaperLib.Algebra.Superalgebra.Supercommutative
public import Papers.arxiv_1007_2772.JordanSuperalgebra

/-!
# The Kantor Double `J(Γ, { , })` and Jordan Brackets

This module formalizes the Kantor double construction `J(Γ, { , }) = Γ ⊕ Γx`, its `ZMod 2`-grading
`J₀ = Γ₀ ⊕ Γ₁x` and `J₁ = Γ₁ ⊕ Γ₀x`, the `IsJordanBracket` predicate
(equations (5)--(7)), and the necessity direction of the King--McCrimmon
characterization from V. N. Zhelyabin,
*New Examples of Simple Jordan Superalgebras over an Arbitrary Field of Characteristic Zero*
(`arXiv:1007.2772`), proved under standard Lean axioms. The sufficiency direction, full
equivalence `isJordanSuperalgebra_kantorDouble_iff`, and specialization to `J(Γ, D)` are provided in
`Papers.«arxiv-1007.2772».KantorDoubleBracket`.

## Main declarations

- `Papers.«arxiv-1007.2772».KantorDouble`, `Papers.«arxiv-1007.2772».KantorDouble.instNonAssocRing`:
  the Kantor double `J(Γ, { , }) = Γ ⊕ Γx` equipped with
  `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂ + {b₁, paritySign b₂}, a₁ * b₂ + b₁ * paritySign a₂)`.
- `Papers.«arxiv-1007.2772».kantorDoubleGrading`,
  `Papers.«arxiv-1007.2772».instDecompositionKantorDoubleGrading`: the `ZMod 2`-grading
  `i ↦ Γᵢ ⊕ Γ_{i+1}x` on `KantorDouble 𝒢 bracket`.
- `Papers.«arxiv-1007.2772».IsJordanBracket`, `Papers.«arxiv-1007.2772».isJordanBracket_iff`:
  typeclass characterizing Jordan brackets on an associative supercommutative `R`-superalgebra.
- `Papers.«arxiv-1007.2772».isJordanBracket_of_isJordanSuperalgebra`: necessity direction showing
  that if `J(Γ, { , })` is a Jordan superalgebra then `{ , }` is a Jordan bracket.

## Source correspondence

- `main.tex`, lines 400--476: construction of the Kantor double
  `J(Γ, { , }) = Γ ⊕ Γx`, its `ZMod 2`-grading, and the King--McCrimmon Jordan bracket relations
  (5)--(7).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1007_2772

open Superalgebra

/-! ### 1. Carrier, parity involution, and multiplication on the Kantor double `J(Γ, { , })` -/

/-- The Kantor double `J(Γ, { , }) = Γ ⊕ Γx` constructed from an `R`-algebra `Γ`, a
`ZMod 2`-grading `𝒢`, and an `R`-bilinear bracket `bracket : Γ →ₗ[R] Γ →ₗ[R] Γ`. -/
def KantorDouble {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (_𝒢 : ZMod 2 → Submodule R Γ) (_bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) : Type _ :=
  Γ × Γ

namespace KantorDouble
section Basic
variable {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)

/-- Constructs `(a, b) = a + bx` in `KantorDouble 𝒢 bracket`. -/
def mk (a b : Γ) : KantorDouble 𝒢 bracket := (a, b)
/-- Embeds `a ∈ Γ` into the unshifted summand `Γ` of `KantorDouble 𝒢 bracket`. -/
def base (a : Γ) : KantorDouble 𝒢 bracket := (a, 0)
/-- Embeds `b ∈ Γ` as `bx` into the shifted summand `Γx` of `KantorDouble 𝒢 bracket`. -/
def shift (b : Γ) : KantorDouble 𝒢 bracket := (0, b)
/-- Unshifted coordinate projection `KantorDouble 𝒢 bracket → Γ`. -/
def fst (u : KantorDouble 𝒢 bracket) : Γ := u.1
/-- Shifted coordinate projection `KantorDouble 𝒢 bracket → Γ`. -/
def snd (u : KantorDouble 𝒢 bracket) : Γ := u.2

/-- First coordinate of `mk 𝒢 bracket a b`. -/
@[simp, grind =] theorem fst_mk (a b : Γ) : fst 𝒢 bracket (mk 𝒢 bracket a b) = a := rfl
/-- Second coordinate of `mk 𝒢 bracket a b`. -/
@[simp, grind =] theorem snd_mk (a b : Γ) : snd 𝒢 bracket (mk 𝒢 bracket a b) = b := rfl
/-- First coordinate of `base 𝒢 bracket a`. -/
@[simp, grind =] theorem fst_base (a : Γ) : fst 𝒢 bracket (base 𝒢 bracket a) = a := rfl
/-- Second coordinate of `base 𝒢 bracket a` vanishes. -/
@[simp, grind =] theorem snd_base (a : Γ) : snd 𝒢 bracket (base 𝒢 bracket a) = 0 := rfl
/-- First coordinate of `shift 𝒢 bracket b` vanishes. -/
@[simp, grind =] theorem fst_shift (b : Γ) : fst 𝒢 bracket (shift 𝒢 bracket b) = 0 := rfl
/-- Second coordinate of `shift 𝒢 bracket b`. -/
@[simp, grind =] theorem snd_shift (b : Γ) : snd 𝒢 bracket (shift 𝒢 bracket b) = b := rfl

/-- Coordinatewise extensionality for `KantorDouble 𝒢 bracket`. -/
@[ext]
theorem ext {u v : KantorDouble 𝒢 bracket}
    (h1 : fst 𝒢 bracket u = fst 𝒢 bracket v) (h2 : snd 𝒢 bracket u = snd 𝒢 bracket v) : u = v :=
  Prod.ext h1 h2

/-- Additive commutative group structure on `KantorDouble 𝒢 bracket`. -/
instance instAddCommGroup : AddCommGroup (KantorDouble 𝒢 bracket) :=
  inferInstanceAs (AddCommGroup (Γ × Γ))

/-- `R`-module structure on `KantorDouble 𝒢 bracket`. -/
instance instModule : Module R (KantorDouble 𝒢 bracket) :=
  inferInstanceAs (Module R (Γ × Γ))

/-- First coordinate of `0` in `KantorDouble 𝒢 bracket`. -/
@[simp] theorem fst_zero : fst 𝒢 bracket 0 = 0 := rfl
/-- Second coordinate of `0` in `KantorDouble 𝒢 bracket`. -/
@[simp] theorem snd_zero : snd 𝒢 bracket 0 = 0 := rfl
/-- Additivity of `fst 𝒢 bracket`. -/
@[simp] theorem fst_add (u v : KantorDouble 𝒢 bracket) :
    fst 𝒢 bracket (u + v) = fst 𝒢 bracket u + fst 𝒢 bracket v := rfl
/-- Additivity of `snd 𝒢 bracket`. -/
@[simp] theorem snd_add (u v : KantorDouble 𝒢 bracket) :
    snd 𝒢 bracket (u + v) = snd 𝒢 bracket u + snd 𝒢 bracket v := rfl
/-- Compatibility of `fst 𝒢 bracket` with negation. -/
@[simp] theorem fst_neg (u : KantorDouble 𝒢 bracket) :
    fst 𝒢 bracket (-u) = -fst 𝒢 bracket u := rfl
/-- Compatibility of `snd 𝒢 bracket` with negation. -/
@[simp] theorem snd_neg (u : KantorDouble 𝒢 bracket) :
    snd 𝒢 bracket (-u) = -snd 𝒢 bracket u := rfl
/-- Compatibility of `fst 𝒢 bracket` with subtraction. -/
@[simp] theorem fst_sub (u v : KantorDouble 𝒢 bracket) :
    fst 𝒢 bracket (u - v) = fst 𝒢 bracket u - fst 𝒢 bracket v := rfl
/-- Compatibility of `snd 𝒢 bracket` with subtraction. -/
@[simp] theorem snd_sub (u v : KantorDouble 𝒢 bracket) :
    snd 𝒢 bracket (u - v) = snd 𝒢 bracket u - snd 𝒢 bracket v := rfl
/-- `R`-linearity of `fst 𝒢 bracket`. -/
@[simp] theorem fst_smul (r : R) (u : KantorDouble 𝒢 bracket) :
    fst 𝒢 bracket (r • u) = r • fst 𝒢 bracket u := rfl
/-- `R`-linearity of `snd 𝒢 bracket`. -/
@[simp] theorem snd_smul (r : R) (u : KantorDouble 𝒢 bracket) :
    snd 𝒢 bracket (r • u) = r • snd 𝒢 bracket u := rfl

/-- Embedding `0` into `Γ` gives `0`. -/
@[simp] theorem base_zero : base 𝒢 bracket 0 = 0 := rfl
/-- Embedding `0` into `Γx` gives `0`. -/
@[simp] theorem shift_zero : shift 𝒢 bracket 0 = 0 := rfl
/-- Additivity of `base 𝒢 bracket`. -/
theorem base_add (a b : Γ) :
    base 𝒢 bracket (a + b) = base 𝒢 bracket a + base 𝒢 bracket b := by ext <;> simp
/-- Additivity of `shift 𝒢 bracket`. -/
theorem shift_add (a b : Γ) :
    shift 𝒢 bracket (a + b) = shift 𝒢 bracket a + shift 𝒢 bracket b := by ext <;> simp
/-- Compatibility of `base 𝒢 bracket` with negation. -/
theorem base_neg (a : Γ) : base 𝒢 bracket (-a) = -base 𝒢 bracket a := by ext <;> simp
/-- Compatibility of `shift 𝒢 bracket` with negation. -/
theorem shift_neg (b : Γ) : shift 𝒢 bracket (-b) = -shift 𝒢 bracket b := by ext <;> simp
/-- Compatibility of `base 𝒢 bracket` with subtraction. -/
theorem base_sub (a b : Γ) :
    base 𝒢 bracket (a - b) = base 𝒢 bracket a - base 𝒢 bracket b := by ext <;> simp
/-- Compatibility of `shift 𝒢 bracket` with subtraction. -/
theorem shift_sub (a b : Γ) :
    shift 𝒢 bracket (a - b) = shift 𝒢 bracket a - shift 𝒢 bracket b := by ext <;> simp
/-- `R`-linearity of `base 𝒢 bracket`. -/
theorem base_smul (r : R) (a : Γ) : base 𝒢 bracket (r • a) = r • base 𝒢 bracket a := by
  ext <;> simp
/-- `R`-linearity of `shift 𝒢 bracket`. -/
theorem shift_smul (r : R) (b : Γ) : shift 𝒢 bracket (r • b) = r • shift 𝒢 bracket b := by
  ext <;> simp

/-- Decomposition `u = base (fst u) + shift (snd u)` in `KantorDouble 𝒢 bracket`. -/
theorem base_add_shift_fst_snd (u : KantorDouble 𝒢 bracket) :
    base 𝒢 bracket (fst 𝒢 bracket u) + shift 𝒢 bracket (snd 𝒢 bracket u) = u := by
  ext <;> simp

end Basic
end KantorDouble

/-- Parity sign involution `b ↦ proj 𝒢 0 b - proj 𝒢 1 b` on a `ZMod 2`-graded `R`-module `Γ`. -/
def paritySign {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] : Γ →ₗ[R] Γ :=
  proj 𝒢 0 - proj 𝒢 1

/-- Definitional unfolding of `paritySign 𝒢`. -/
theorem paritySign_def {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] :
    paritySign 𝒢 = proj 𝒢 0 - proj 𝒢 1 := rfl

/-- Evaluation of `paritySign 𝒢` on `b : Γ`. -/
@[simp, grind =]
theorem paritySign_apply {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] (b : Γ) :
    paritySign 𝒢 b = proj 𝒢 0 b - proj 𝒢 1 b := rfl

/-- On homogeneous `b ∈ 𝒢 j`, `paritySign 𝒢 b = (-1)^j • b`. -/
theorem paritySign_of_mem {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] {j : ZMod 2} {b : Γ} (hb : b ∈ 𝒢 j) :
    paritySign 𝒢 b = koszulSign 1 j • b := by
  rw [paritySign_apply]
  rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒢 hb, proj_of_mem_ne 𝒢 hb (by decide), sub_zero, koszulSign_zero_right,
      one_smul]
  · rw [proj_of_mem_ne 𝒢 hb (by decide), proj_of_mem_same 𝒢 hb, zero_sub, koszulSign_one_one,
      Units.neg_smul, one_smul]

/-- In a `ZMod 2`-graded algebra `𝒢`, `paritySign 𝒢 1 = 1`. -/
theorem paritySign_one {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] :
    paritySign 𝒢 1 = 1 := by
  rw [paritySign_of_mem 𝒢 (SetLike.GradedOne.one_mem : (1 : Γ) ∈ 𝒢 0), koszulSign_zero_right,
    one_smul]

namespace KantorDouble
section Ring
variable {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)

/-- Unital non-associative ring structure on `KantorDouble 𝒢 bracket` with identity `base 1`
and multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂ + {b₁, paritySign b₂}, a₁ * b₂ + b₁ * paritySign a₂)`. -/
instance instNonAssocRing : NonAssocRing (KantorDouble 𝒢 bracket) :=
  { (inferInstance : AddCommGroup (KantorDouble 𝒢 bracket)) with
    one := base 𝒢 bracket 1
    mul := fun u v ↦
      mk 𝒢 bracket
        (fst 𝒢 bracket u * fst 𝒢 bracket v +
          bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket v)))
        (fst 𝒢 bracket u * snd 𝒢 bracket v +
          snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket v))
    left_distrib := fun u v w ↦ ext 𝒢 bracket
      (by
        change fst 𝒢 bracket u * (fst 𝒢 bracket v + fst 𝒢 bracket w) +
            bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket v + snd 𝒢 bracket w)) =
          (fst 𝒢 bracket u * fst 𝒢 bracket v +
              bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket v))) +
            (fst 𝒢 bracket u * fst 𝒢 bracket w +
              bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket w)))
        simp only [map_add, mul_add]; abel)
      (by
        change fst 𝒢 bracket u * (snd 𝒢 bracket v + snd 𝒢 bracket w) +
            snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket v + fst 𝒢 bracket w) =
          (fst 𝒢 bracket u * snd 𝒢 bracket v + snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket v)) +
            (fst 𝒢 bracket u * snd 𝒢 bracket w + snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket w))
        simp only [map_add, mul_add]; abel)
    right_distrib := fun u v w ↦ ext 𝒢 bracket
      (by
        change (fst 𝒢 bracket u + fst 𝒢 bracket v) * fst 𝒢 bracket w +
            bracket (snd 𝒢 bracket u + snd 𝒢 bracket v) (paritySign 𝒢 (snd 𝒢 bracket w)) =
          (fst 𝒢 bracket u * fst 𝒢 bracket w +
              bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket w))) +
            (fst 𝒢 bracket v * fst 𝒢 bracket w +
              bracket (snd 𝒢 bracket v) (paritySign 𝒢 (snd 𝒢 bracket w)))
        simp only [map_add, LinearMap.add_apply, add_mul]; abel)
      (by
        change (fst 𝒢 bracket u + fst 𝒢 bracket v) * snd 𝒢 bracket w +
            (snd 𝒢 bracket u + snd 𝒢 bracket v) * paritySign 𝒢 (fst 𝒢 bracket w) =
          (fst 𝒢 bracket u * snd 𝒢 bracket w + snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket w)) +
            (fst 𝒢 bracket v * snd 𝒢 bracket w + snd 𝒢 bracket v * paritySign 𝒢 (fst 𝒢 bracket w))
        simp only [add_mul]; abel)
    zero_mul := fun u ↦ ext 𝒢 bracket
      (by
        change (0 : Γ) * fst 𝒢 bracket u + bracket 0 (paritySign 𝒢 (snd 𝒢 bracket u)) = 0
        simp)
      (by
        change (0 : Γ) * snd 𝒢 bracket u + 0 * paritySign 𝒢 (fst 𝒢 bracket u) = 0
        simp)
    mul_zero := fun u ↦ ext 𝒢 bracket
      (by
        change fst 𝒢 bracket u * 0 + bracket (snd 𝒢 bracket u) (paritySign 𝒢 0) = 0
        simp)
      (by
        change fst 𝒢 bracket u * 0 + snd 𝒢 bracket u * paritySign 𝒢 0 = 0
        simp)
    natCast := fun n ↦ base 𝒢 bracket n
    natCast_zero := ext 𝒢 bracket (Nat.cast_zero (R := Γ)) rfl
    natCast_succ := fun n ↦ ext 𝒢 bracket (Nat.cast_succ (R := Γ) n) (add_zero 0).symm
    intCast := fun n ↦ base 𝒢 bracket n
    intCast_ofNat := fun n ↦ ext 𝒢 bracket (Int.cast_natCast (R := Γ) n) rfl
    intCast_negSucc := fun n ↦ ext 𝒢 bracket (Int.cast_negSucc (R := Γ) n) neg_zero.symm
    one_mul := fun u ↦ ext 𝒢 bracket
      (by
        change (1 : Γ) * fst 𝒢 bracket u + bracket 0 (paritySign 𝒢 (snd 𝒢 bracket u)) =
          fst 𝒢 bracket u
        simp)
      (by
        change (1 : Γ) * snd 𝒢 bracket u + 0 * paritySign 𝒢 (fst 𝒢 bracket u) = snd 𝒢 bracket u
        simp)
    mul_one := fun u ↦ ext 𝒢 bracket
      (by
        change fst 𝒢 bracket u * 1 + bracket (snd 𝒢 bracket u) (paritySign 𝒢 0) = fst 𝒢 bracket u
        simp)
      (by
        change fst 𝒢 bracket u * 0 + snd 𝒢 bracket u * paritySign 𝒢 1 = snd 𝒢 bracket u
        simp only [mul_zero, zero_add, paritySign_one, mul_one]) }

/-- First coordinate of `1` in `KantorDouble 𝒢 bracket`. -/
@[simp] theorem fst_one : fst 𝒢 bracket 1 = 1 := rfl
/-- Second coordinate of `1` in `KantorDouble 𝒢 bracket`. -/
@[simp] theorem snd_one : snd 𝒢 bracket 1 = 0 := rfl

/-- First coordinate of a product in `KantorDouble 𝒢 bracket`. -/
@[simp, grind =]
theorem fst_mul (u v : KantorDouble 𝒢 bracket) :
    fst 𝒢 bracket (u * v) =
      fst 𝒢 bracket u * fst 𝒢 bracket v +
        bracket (snd 𝒢 bracket u) (paritySign 𝒢 (snd 𝒢 bracket v)) := rfl

/-- Second coordinate of a product in `KantorDouble 𝒢 bracket`. -/
@[simp, grind =]
theorem snd_mul (u v : KantorDouble 𝒢 bracket) :
    snd 𝒢 bracket (u * v) =
      fst 𝒢 bracket u * snd 𝒢 bracket v + snd 𝒢 bracket u * paritySign 𝒢 (fst 𝒢 bracket v) := rfl

/-- Product of two unshifted elements: `a · b = ab`. -/
@[simp, grind =]
theorem base_mul_base (a b : Γ) :
    base 𝒢 bracket a * base 𝒢 bracket b = base 𝒢 bracket (a * b) := by
  ext <;> simp

/-- Product of an unshifted element and a shifted element: `a · bx = (ab)x`. -/
@[simp, grind =]
theorem base_mul_shift (a b : Γ) :
    base 𝒢 bracket a * shift 𝒢 bracket b = shift 𝒢 bracket (a * b) := by
  ext <;> simp

/-- Product of a shifted element and a homogeneous unshifted element:
`ax · b = (-1)^{p(b)} (ab)x`. -/
theorem shift_mul_base_of_mem {j : ZMod 2} (a : Γ) {b : Γ} (hb : b ∈ 𝒢 j) :
    shift 𝒢 bracket a * base 𝒢 bracket b = koszulSign 1 j • shift 𝒢 bracket (a * b) := by
  rcases Int.units_eq_one_or (koszulSign 1 j) with hs | hs
  · ext <;> simp [paritySign_of_mem 𝒢 hb, hs]
  · ext <;> simp [paritySign_of_mem 𝒢 hb, hs]

/-- Product of a shifted element and a homogeneous shifted element:
`ax · bx = (-1)^{p(b)} {a, b}`. -/
theorem shift_mul_shift_of_mem {j : ZMod 2} (a : Γ) {b : Γ} (hb : b ∈ 𝒢 j) :
    shift 𝒢 bracket a * shift 𝒢 bracket b = koszulSign 1 j • base 𝒢 bracket (bracket a b) := by
  rcases Int.units_eq_one_or (koszulSign 1 j) with hs | hs
  · ext <;> simp [paritySign_of_mem 𝒢 hb, hs]
  · ext <;> simp [paritySign_of_mem 𝒢 hb, hs]

/-- Left `R`-scalar compatibility on `KantorDouble 𝒢 bracket`. -/
instance instIsScalarTower :
    IsScalarTower R (KantorDouble 𝒢 bracket) (KantorDouble 𝒢 bracket) :=
  ⟨fun r u v ↦ ext 𝒢 bracket
    (by
      change fst 𝒢 bracket ((r • u) * v) = fst 𝒢 bracket (r • (u * v))
      simp only [fst_mul, fst_smul, snd_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc,
        smul_add])
    (by
      change snd 𝒢 bracket ((r • u) * v) = snd 𝒢 bracket (r • (u * v))
      simp only [snd_mul, fst_smul, snd_smul, smul_mul_assoc, smul_add])⟩

/-- Right `R`-scalar compatibility on `KantorDouble 𝒢 bracket`. -/
instance instSMulCommClass :
    SMulCommClass R (KantorDouble 𝒢 bracket) (KantorDouble 𝒢 bracket) :=
  ⟨fun r u v ↦ ext 𝒢 bracket
    (by
      change fst 𝒢 bracket (r • (u * v)) = fst 𝒢 bracket (u * (r • v))
      simp only [fst_mul, fst_smul, snd_smul, map_smul, mul_smul_comm, smul_add])
    (by
      change snd 𝒢 bracket (r • (u * v)) = snd 𝒢 bracket (u * (r • v))
      simp only [snd_mul, fst_smul, snd_smul, map_smul, mul_smul_comm, smul_add])⟩

end Ring
end KantorDouble

/-! ### 2. The `ZMod 2`-grading `J₀ = Γ₀ ⊕ Γ₁x`, `J₁ = Γ₁ ⊕ Γ₀x` -/

/-- Canonical `ZMod 2`-grading on `KantorDouble 𝒢 bracket`: `i ↦ Γᵢ ⊕ Γ_{i+1}x`. -/
def kantorDoubleGrading (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) (i : ZMod 2) :
    Submodule R (KantorDouble 𝒢 bracket) where
  carrier := {u | KantorDouble.fst 𝒢 bracket u ∈ 𝒢 i ∧ KantorDouble.snd 𝒢 bracket u ∈ 𝒢 (i + 1)}
  zero_mem' := ⟨(𝒢 i).zero_mem, (𝒢 (i + 1)).zero_mem⟩
  add_mem' ha hb := ⟨(𝒢 i).add_mem ha.1 hb.1, (𝒢 (i + 1)).add_mem ha.2 hb.2⟩
  smul_mem' r _ ha := ⟨(𝒢 i).smul_mem r ha.1, (𝒢 (i + 1)).smul_mem r ha.2⟩

/-- Membership criterion for `kantorDoubleGrading R 𝒢 bracket i`. -/
@[simp, grind =]
theorem mem_kantorDoubleGrading_iff {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    {i : ZMod 2} {u : KantorDouble 𝒢 bracket} :
    u ∈ kantorDoubleGrading R 𝒢 bracket i ↔
      KantorDouble.fst 𝒢 bracket u ∈ 𝒢 i ∧ KantorDouble.snd 𝒢 bracket u ∈ 𝒢 (i + 1) :=
  Iff.rfl

/-- Membership of `KantorDouble.base 𝒢 bracket a` in `kantorDoubleGrading R 𝒢 bracket i`. -/
theorem base_mem_kantorDoubleGrading_iff {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} {i : ZMod 2} {a : Γ} :
    KantorDouble.base 𝒢 bracket a ∈ kantorDoubleGrading R 𝒢 bracket i ↔ a ∈ 𝒢 i := by
  simp [mem_kantorDoubleGrading_iff]

/-- Membership of `KantorDouble.shift 𝒢 bracket b` in `kantorDoubleGrading R 𝒢 bracket i`. -/
theorem shift_mem_kantorDoubleGrading_iff {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} {i : ZMod 2} {b : Γ} :
    KantorDouble.shift 𝒢 bracket b ∈ kantorDoubleGrading R 𝒢 bracket i ↔ b ∈ 𝒢 (i + 1) := by
  simp [mem_kantorDoubleGrading_iff]

/-- Computable internal `ZMod 2`-decomposition on `kantorDoubleGrading R 𝒢 bracket`. -/
instance instDecompositionKantorDoubleGrading (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ]
    [Algebra R Γ] (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) :
    DirectSum.Decomposition (kantorDoubleGrading R 𝒢 bracket) :=
  let p₀ : KantorDouble 𝒢 bracket →ₗ[R] ↥(kantorDoubleGrading R 𝒢 bracket 0) :=
    { toFun := fun u ↦
        ⟨KantorDouble.mk 𝒢 bracket (proj 𝒢 0 (KantorDouble.fst 𝒢 bracket u))
            (proj 𝒢 1 (KantorDouble.snd 𝒢 bracket u)),
          by simp [proj_mem]⟩
      map_add' := fun u v ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun r u ↦ Subtype.ext (by ext <;> simp) }
  let p₁ : KantorDouble 𝒢 bracket →ₗ[R] ↥(kantorDoubleGrading R 𝒢 bracket 1) :=
    { toFun := fun u ↦
        ⟨KantorDouble.mk 𝒢 bracket (proj 𝒢 1 (KantorDouble.fst 𝒢 bracket u))
            (proj 𝒢 0 (KantorDouble.snd 𝒢 bracket u)),
          by
            rw [mem_kantorDoubleGrading_iff, KantorDouble.fst_mk, KantorDouble.snd_mk,
              show (1 : ZMod 2) + 1 = 0 by decide]
            exact ⟨proj_mem 𝒢 1 _, proj_mem 𝒢 0 _⟩⟩
      map_add' := fun u v ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun r u ↦ Subtype.ext (by ext <;> simp) }
  DirectSum.Decomposition.ofLinearMap (kantorDoubleGrading R 𝒢 bracket)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(kantorDoubleGrading R 𝒢 bracket i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(kantorDoubleGrading R 𝒢 bracket i)) 1).comp p₁)
    (LinearMap.ext fun u ↦ by
      ext
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, DirectSum.coeLinearMap_lof,
          KantorDouble.fst_add, p₀, p₁, LinearMap.coe_mk, AddHom.coe_mk, KantorDouble.fst_mk,
          LinearMap.id_apply]
        exact proj_zero_add_proj_one 𝒢 (KantorDouble.fst 𝒢 bracket u)
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, DirectSum.coeLinearMap_lof,
          KantorDouble.snd_add, p₀, p₁, LinearMap.coe_mk, AddHom.coe_mk, KantorDouble.snd_mk,
          LinearMap.id_apply]
        rw [add_comm]
        exact proj_zero_add_proj_one 𝒢 (KantorDouble.snd 𝒢 bracket u))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy := y.2
        rw [mem_kantorDoubleGrading_iff, zero_add] at hy
        have h0 : p₀ y = y := Subtype.ext (by
          ext <;> simp [p₀, proj_of_mem_same 𝒢 hy.1, proj_of_mem_same 𝒢 hy.2])
        have h1 : p₁ y = 0 := Subtype.ext (by
          ext <;> simp [p₁, proj_of_mem_ne 𝒢 hy.1 (by decide : (0 : ZMod 2) ≠ 1),
            proj_of_mem_ne 𝒢 hy.2 (by decide : (1 : ZMod 2) ≠ 0)])
        rw [h0, h1, map_zero, add_zero]
      · have hy := y.2
        rw [mem_kantorDoubleGrading_iff, show (1 : ZMod 2) + 1 = 0 by decide] at hy
        have h0 : p₀ y = 0 := Subtype.ext (by
          ext <;> simp [p₀, proj_of_mem_ne 𝒢 hy.1 (by decide : (1 : ZMod 2) ≠ 0),
            proj_of_mem_ne 𝒢 hy.2 (by decide : (0 : ZMod 2) ≠ 1)])
        have h1 : p₁ y = y := Subtype.ext (by
          ext <;> simp [p₁, proj_of_mem_same 𝒢 hy.1, proj_of_mem_same 𝒢 hy.2])
        rw [h0, h1, map_zero, zero_add])

/-- Homogeneous projections for `kantorDoubleGrading R 𝒢 bracket`. -/
@[simp, grind =]
theorem proj_kantorDoubleGrading_apply {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (i : ZMod 2) (u : KantorDouble 𝒢 bracket) :
    proj (kantorDoubleGrading R 𝒢 bracket) i u =
      KantorDouble.mk 𝒢 bracket (proj 𝒢 i (KantorDouble.fst 𝒢 bracket u))
        (proj 𝒢 (i + 1) (KantorDouble.snd 𝒢 bracket u)) := by
  have hu :
      KantorDouble.mk 𝒢 bracket (proj 𝒢 0 (KantorDouble.fst 𝒢 bracket u))
          (proj 𝒢 1 (KantorDouble.snd 𝒢 bracket u)) +
        KantorDouble.mk 𝒢 bracket (proj 𝒢 1 (KantorDouble.fst 𝒢 bracket u))
          (proj 𝒢 0 (KantorDouble.snd 𝒢 bracket u)) = u := by
    ext
    · simp [proj_zero_add_proj_one]
    · simp [add_comm, proj_zero_add_proj_one]
  have h0 :
      KantorDouble.mk 𝒢 bracket (proj 𝒢 0 (KantorDouble.fst 𝒢 bracket u))
          (proj 𝒢 1 (KantorDouble.snd 𝒢 bracket u)) ∈ kantorDoubleGrading R 𝒢 bracket 0 := by
    simp [proj_mem]
  have h1 :
      KantorDouble.mk 𝒢 bracket (proj 𝒢 1 (KantorDouble.fst 𝒢 bracket u))
          (proj 𝒢 0 (KantorDouble.snd 𝒢 bracket u)) ∈ kantorDoubleGrading R 𝒢 bracket 1 := by
    rw [mem_kantorDoubleGrading_iff, KantorDouble.fst_mk, KantorDouble.snd_mk,
      show (1 : ZMod 2) + 1 = 0 by decide]
    exact ⟨proj_mem 𝒢 1 _, proj_mem 𝒢 0 _⟩
  conv_lhs => rw [← hu]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add, map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, map_add, proj_of_mem_ne _ h0 (by decide),
      proj_of_mem_same _ h1, zero_add]

/-! ### 3. Jordan brackets and the King--McCrimmon characterization -/

/-- A *Jordan bracket* on an associative supercommutative `R`-superalgebra `(Γ, 𝒢)` is an
`R`-bilinear map `{ , } : Γ →ₗ[R] Γ →ₗ[R] Γ` satisfying parity additivity, super-skew-symmetry,
the generalized Leibniz rule (5), the generalized super-Jacobi identity
(6), and the odd cubic identity (7). -/
class IsJordanBracket {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) : Prop where
  /-- Parity additivity: `{𝒢 i, 𝒢 j} ⊆ 𝒢 (i + j)`. -/
  bracket_mem : ∀ ⦃i j : ZMod 2⦄ ⦃a b : Γ⦄, a ∈ 𝒢 i → b ∈ 𝒢 j → bracket a b ∈ 𝒢 (i + j)
  /-- Super-skew-symmetry: `{a, b} = -(-1)^{ij} • {b, a}`. -/
  bracket_superSkew :
    ∀ ⦃i j : ZMod 2⦄ ⦃a b : Γ⦄, a ∈ 𝒢 i → b ∈ 𝒢 j → bracket a b = -(koszulSign i j • bracket b a)
  /-- Generalized Leibniz identity (5):
  `{a, b * c} = {a, b} * c + (-1)^{ij} • (b * {a, c}) - {a, 1} * (b * c)`. -/
  bracket_leibniz :
    ∀ ⦃i j : ZMod 2⦄ ⦃a b : Γ⦄, a ∈ 𝒢 i → b ∈ 𝒢 j → ∀ c : Γ,
      bracket a (b * c) =
        bracket a b * c + koszulSign i j • (b * bracket a c) - bracket a 1 * (b * c)
  /-- Generalized super-Jacobi identity (6). -/
  bracket_jacobi :
    ∀ ⦃i j k : ZMod 2⦄ ⦃a b c : Γ⦄, a ∈ 𝒢 i → b ∈ 𝒢 j → c ∈ 𝒢 k →
      bracket a (bracket b c) =
        bracket (bracket a b) c + koszulSign i j • bracket b (bracket a c) +
          bracket a 1 * bracket b c +
          (koszulSign i j * koszulSign i k) • (bracket b 1 * bracket c a) +
          (koszulSign i k * koszulSign j k) • (bracket c 1 * bracket a b)
  /-- Odd cubic identity (7): `{d, {d, d}} = {d, d} * {d, 1}` for `d ∈ 𝒢 1`. -/
  bracket_odd_self : ∀ ⦃d : Γ⦄, d ∈ 𝒢 1 → bracket d (bracket d d) = bracket d d * bracket d 1

/-- Characterization of `IsJordanBracket 𝒢 bracket` by its five defining relations. -/
@[simp]
theorem isJordanBracket_iff {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ} :
    IsJordanBracket 𝒢 bracket ↔
      (∀ (i j : ZMod 2) (a b : Γ), a ∈ 𝒢 i → b ∈ 𝒢 j → bracket a b ∈ 𝒢 (i + j)) ∧
      (∀ (i j : ZMod 2) (a b : Γ), a ∈ 𝒢 i → b ∈ 𝒢 j →
        bracket a b = -(koszulSign i j • bracket b a)) ∧
      (∀ (i j : ZMod 2) (a b : Γ), a ∈ 𝒢 i → b ∈ 𝒢 j → ∀ c : Γ,
        bracket a (b * c) =
          bracket a b * c + koszulSign i j • (b * bracket a c) - bracket a 1 * (b * c)) ∧
      (∀ (i j k : ZMod 2) (a b c : Γ), a ∈ 𝒢 i → b ∈ 𝒢 j → c ∈ 𝒢 k →
        bracket a (bracket b c) =
          bracket (bracket a b) c + koszulSign i j • bracket b (bracket a c) +
            bracket a 1 * bracket b c +
            (koszulSign i j * koszulSign i k) • (bracket b 1 * bracket c a) +
            (koszulSign i k * koszulSign j k) • (bracket c 1 * bracket a b)) ∧
      (∀ d : Γ, d ∈ 𝒢 1 → bracket d (bracket d d) = bracket d d * bracket d 1) :=
  ⟨fun h ↦ ⟨fun _ _ _ _ ha hb ↦ h.bracket_mem ha hb,
    fun _ _ _ _ ha hb ↦ h.bracket_superSkew ha hb,
    fun _ _ _ _ ha hb c ↦ h.bracket_leibniz ha hb c,
    fun _ _ _ _ _ _ ha hb hc ↦ h.bracket_jacobi ha hb hc,
    fun _ hd ↦ h.bracket_odd_self hd⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨fun _ _ _ _ ha hb ↦ h₁ _ _ _ _ ha hb,
    fun _ _ _ _ ha hb ↦ h₂ _ _ _ _ ha hb,
    fun _ _ _ _ ha hb c ↦ h₃ _ _ _ _ ha hb c,
    fun _ _ _ _ _ _ ha hb hc ↦ h₄ _ _ _ _ _ _ ha hb hc,
    fun _ hd ↦ h₅ _ hd⟩⟩

section KingMcCrimmon

private lemma units_smul_mul_kd_left {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_kd_right {J : Type*} [NonUnitalNonAssocRing J] (u : ℤˣ) (x y : J) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_bracket_left {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) (u : ℤˣ) (a b : Γ) :
    bracket (u • a) b = u • bracket a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_bracket_right {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Module R Γ]
    (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) (u : ℤˣ) (a b : Γ) :
    bracket a (u • b) = u • bracket a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_submod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx, S.neg_mem]

private lemma fst_units_smul_kd {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (x : KantorDouble 𝒢 bracket) :
    KantorDouble.fst 𝒢 bracket (u • x) = u • KantorDouble.fst 𝒢 bracket x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma snd_units_smul_kd {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ)
    (u : ℤˣ) (x : KantorDouble 𝒢 bracket) :
    KantorDouble.snd 𝒢 bracket (u • x) = u • KantorDouble.snd 𝒢 bracket x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma shift_mem_grading_add_one {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (bracket : Γ →ₗ[R] Γ →ₗ[R] Γ) {i : ZMod 2} {a : Γ}
    (ha : a ∈ 𝒢 i) :
    KantorDouble.shift 𝒢 bracket a ∈ kantorDoubleGrading R 𝒢 bracket (i + 1) := by
  rw [shift_mem_kantorDoubleGrading_iff, add_assoc,
    show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
  exact ha

private lemma bracket_mem_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {i j : ZMod 2} {a b : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) :
    bracket a b ∈ 𝒢 (i + j) := by
  have hm := hJ.mul_mem_grading
    (shift_mem_grading_add_one 𝒢 bracket ha) (shift_mem_grading_add_one 𝒢 bracket hb)
  rw [KantorDouble.shift_mul_shift_of_mem 𝒢 bracket a hb, mem_kantorDoubleGrading_iff,
    fst_units_smul_kd, KantorDouble.fst_base] at hm
  have hm' := units_smul_mem_submod _ (koszulSign 1 j) hm.1
  rw [smul_smul, koszulSign_mul_self, one_smul] at hm'
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simpa [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0)] using hm'

private lemma bracket_superSkew_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {i j : ZMod 2} {a b : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) :
    bracket a b = -(koszulSign i j • bracket b a) := by
  have hc := hJ.mul_supercomm
    (shift_mem_grading_add_one 𝒢 bracket ha) (shift_mem_grading_add_one 𝒢 bracket hb)
  rw [KantorDouble.shift_mul_shift_of_mem 𝒢 bracket a hb,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b ha] at hc
  have hf := congrArg (KantorDouble.fst 𝒢 bracket) hc
  rw [fst_units_smul_kd, fst_units_smul_kd, fst_units_smul_kd, KantorDouble.fst_base,
    KantorDouble.fst_base] at hf
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [zero_add, (by decide : (1 : ZMod 2) + 1 = 0), koszulSign_zero_left,
        koszulSign_zero_right, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at hf ⊢
      first | exact hf | exact neg_inj.mp hf | exact neg_eq_iff_eq_neg.mp hf

private lemma bracket_leibniz_hom_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {i j k : ZMod 2} {a b c : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    bracket a (b * c) =
      bracket a b * c + koszulSign i j • (b * bracket a c) - bracket a 1 * (b * c) := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have sj := hJ.super_jordan
    (shift_mem_grading_add_one 𝒢 bracket hb)
    (shift_mem_grading_add_one 𝒢 bracket ha)
    (base_mem_kantorDoubleGrading_iff.mpr hc)
    (KantorDouble.shift 𝒢 bracket 1)
  have h1b : KantorDouble.shift 𝒢 bracket 1 * KantorDouble.shift 𝒢 bracket b =
      koszulSign 1 j • KantorDouble.base 𝒢 bracket (bracket 1 b) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket 1 hb
  have h1a : KantorDouble.shift 𝒢 bracket 1 * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket 1 a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket 1 ha
  have h1c : KantorDouble.shift 𝒢 bracket 1 * KantorDouble.base 𝒢 bracket c =
      koszulSign 1 k • KantorDouble.shift 𝒢 bracket (1 * c) :=
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket 1 hc
  have hbc : KantorDouble.shift 𝒢 bracket b * KantorDouble.base 𝒢 bracket c =
      koszulSign 1 k • KantorDouble.shift 𝒢 bracket (b * c) :=
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket b hc
  have hac : KantorDouble.shift 𝒢 bracket a * KantorDouble.base 𝒢 bracket c =
      koszulSign 1 k • KantorDouble.shift 𝒢 bracket (a * c) :=
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket a hc
  have hba : KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket b a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b ha
  have hca : KantorDouble.shift 𝒢 bracket c * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket c a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket c ha
  have hbc_a : KantorDouble.shift 𝒢 bracket (b * c) * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket (b * c) a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket (b * c) ha
  have h1_bca : KantorDouble.shift 𝒢 bracket 1 * KantorDouble.base 𝒢 bracket (bracket (b * c) a) =
      koszulSign 1 ((j + k) + i) • KantorDouble.shift 𝒢 bracket (1 * bracket (b * c) a) :=
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket 1
      (bracket_mem_of_hJ hJ (SetLike.GradedMul.mul_mem hb hc) ha)
  rw [h1b, h1a, h1c, hbc, hac, hba] at sj
  simp only [units_smul_mul_kd_left, units_smul_mul_kd_right, KantorDouble.base_mul_shift,
    one_mul, hca, hbc_a, h1_bca, smul_smul] at sj
  rw [KantorDouble.shift_mul_base_of_mem 𝒢 bracket (bracket 1 b * a) hc,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket c (bracket_mem_of_hJ hJ hb ha)] at sj
  have hs := congrArg (KantorDouble.snd 𝒢 bracket) sj
  simp only [KantorDouble.snd_add, snd_units_smul_kd, KantorDouble.snd_shift] at hs
  rw [IsSuperCommutative.mul_comm_koszul hc (bracket_mem_of_hJ hJ hb ha),
    bracket_superSkew_of_hJ hJ (SetLike.GradedMul.mul_mem hb hc) ha,
    bracket_superSkew_of_hJ hJ h1 ha, bracket_superSkew_of_hJ hJ hb ha,
    bracket_superSkew_of_hJ hJ hc ha] at hs
  simp only [mul_assoc, neg_mul, units_smul_mul_kd_left, smul_smul] at hs
  rw [IsSuperCommutative.mul_comm_koszul (bracket_mem_of_hJ hJ ha hc) hb] at hs
  simp only [smul_smul] at hs
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        mul_one, mul_neg, neg_neg, Units.neg_smul, one_smul] at hs ⊢
      have h0 := sub_eq_zero.mpr hs
      have h0' := neg_eq_zero.mpr h0
      apply eq_of_sub_eq_zero
      abel_nf at h0 h0' ⊢
      first | exact h0 | exact h0'

private lemma bracket_leibniz_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {i j : ZMod 2} {a b : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (c : Γ) :
    bracket a (b * c) =
      bracket a b * c + koszulSign i j • (b * bracket a c) - bracket a 1 * (b * c) := by
  induction c using DirectSum.Decomposition.inductionOn 𝒢 with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [mul_add, map_add, smul_add]
    rw [ih₁, ih₂]
    abel
  | @homogeneous k c =>
    obtain ⟨c, hc⟩ := c
    exact bracket_leibniz_hom_of_hJ hJ ha hb hc

private lemma bracket_jacobi_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {i j k : ZMod 2} {a b c : Γ} (ha : a ∈ 𝒢 i) (hb : b ∈ 𝒢 j) (hc : c ∈ 𝒢 k) :
    bracket a (bracket b c) =
      bracket (bracket a b) c + koszulSign i j • bracket b (bracket a c) +
        bracket a 1 * bracket b c +
        (koszulSign i j * koszulSign i k) • (bracket b 1 * bracket c a) +
        (koszulSign i k * koszulSign j k) • (bracket c 1 * bracket a b) := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have sj := hJ.super_jordan
    (shift_mem_grading_add_one 𝒢 bracket hc)
    (shift_mem_grading_add_one 𝒢 bracket h1)
    (shift_mem_grading_add_one 𝒢 bracket ha)
    (KantorDouble.shift 𝒢 bracket b)
  have hbc : KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket c =
      koszulSign 1 k • KantorDouble.base 𝒢 bracket (bracket b c) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b hc
  have hba : KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket b a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b ha
  have hca : KantorDouble.shift 𝒢 bracket c * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket c a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket c ha
  have h1a : KantorDouble.shift 𝒢 bracket 1 * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket 1 a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket 1 ha
  have hb1 : KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket 1 =
      koszulSign 1 0 • KantorDouble.base 𝒢 bracket (bracket b 1) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b h1
  have hc1 : KantorDouble.shift 𝒢 bracket c * KantorDouble.shift 𝒢 bracket 1 =
      koszulSign 1 0 • KantorDouble.base 𝒢 bracket (bracket c 1) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket c h1
  have hbc_a : KantorDouble.shift 𝒢 bracket (bracket b c) * KantorDouble.shift 𝒢 bracket a =
      koszulSign 1 i • KantorDouble.base 𝒢 bracket (bracket (bracket b c) a) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket (bracket b c) ha
  have hba_c : KantorDouble.shift 𝒢 bracket (bracket b a) * KantorDouble.shift 𝒢 bracket c =
      koszulSign 1 k • KantorDouble.base 𝒢 bracket (bracket (bracket b a) c) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket (bracket b a) hc
  have hb_ca : KantorDouble.shift 𝒢 bracket b * KantorDouble.shift 𝒢 bracket (bracket c a) =
      koszulSign 1 (k + i) • KantorDouble.base 𝒢 bracket (bracket b (bracket c a)) :=
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket b (bracket_mem_of_hJ hJ hc ha)
  rw [hbc, hba, hca, h1a, hb1, hc1] at sj
  simp only [units_smul_mul_kd_left, units_smul_mul_kd_right, KantorDouble.base_mul_shift,
    KantorDouble.base_mul_base, mul_one, hbc_a, hba_c, hb_ca, smul_smul] at sj
  have hf := congrArg (KantorDouble.fst 𝒢 bracket) sj
  simp only [KantorDouble.fst_add, fst_units_smul_kd, KantorDouble.fst_base] at hf
  rw [IsSuperCommutative.mul_comm_koszul (bracket_mem_of_hJ hJ hb hc) (bracket_mem_of_hJ hJ h1 ha),
    IsSuperCommutative.mul_comm_koszul (bracket_mem_of_hJ hJ hb ha) (bracket_mem_of_hJ hJ hc h1),
    bracket_superSkew_of_hJ hJ (bracket_mem_of_hJ hJ hb hc) ha,
    bracket_superSkew_of_hJ hJ hb ha,
    bracket_superSkew_of_hJ hJ hc ha,
    bracket_superSkew_of_hJ hJ h1 ha] at hf
  rw [bracket_superSkew_of_hJ hJ hc ha]
  simp only [map_neg, units_smul_bracket_right, mul_neg, neg_mul,
    units_smul_mul_kd_left, units_smul_mul_kd_right, smul_smul] at hf ⊢
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, (by decide : (1 : ZMod 2) + 1 = 0),
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        mul_one, mul_neg, neg_neg, Units.neg_smul, one_smul, LinearMap.neg_apply] at hf ⊢
      have h0 := sub_eq_zero.mpr hf
      have h0' := neg_eq_zero.mpr h0
      apply eq_of_sub_eq_zero
      abel_nf at h0 h0' ⊢
      simp only [neg_smul, one_smul, map_neg, LinearMap.neg_apply] at h0 h0' ⊢
      abel_nf at h0 h0' ⊢
      first | exact h0 | exact h0'

private lemma bracket_odd_self_of_hJ {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket))
    {d : Γ} (hd : d ∈ 𝒢 1) :
    bracket d (bracket d d) = bracket d d * bracket d 1 := by
  have h1 : (1 : Γ) ∈ 𝒢 0 := SetLike.GradedOne.one_mem
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hA : KantorDouble.shift 𝒢 bracket d ∈ kantorDoubleGrading R 𝒢 bracket 0 := by
    simpa [h11] using hd
  have hdd_mem : bracket d d ∈ 𝒢 0 := by simpa [h11] using bracket_mem_of_hJ hJ hd hd
  have hcomm := hJ.rmul_sq_comm hA (KantorDouble.shift 𝒢 bracket 1)
  rw [KantorDouble.shift_mul_shift_of_mem 𝒢 bracket d hd,
    KantorDouble.shift_mul_shift_of_mem 𝒢 bracket 1 hd,
    units_smul_mul_kd_right, units_smul_mul_kd_left, units_smul_mul_kd_right,
    KantorDouble.shift_mul_base_of_mem 𝒢 bracket 1 hdd_mem,
    units_smul_mul_kd_left, KantorDouble.shift_mul_shift_of_mem 𝒢 bracket (1 * bracket d d) hd,
    units_smul_mul_kd_left, KantorDouble.base_mul_base] at hcomm
  have hf := congrArg (KantorDouble.fst 𝒢 bracket) hcomm
  simp only [KantorDouble.fst_base, one_mul, koszulSign_zero_right,
    koszulSign_one_one, one_smul, Units.neg_smul, neg_neg] at hf
  rw [bracket_superSkew_of_hJ hJ hdd_mem hd, bracket_superSkew_of_hJ hJ h1 hd] at hf
  simp only [koszulSign_zero_left, one_smul, neg_mul] at hf
  exact (neg_inj.mp hf).trans (commute_of_mem_zero hdd_mem (bracket d 1)).symm.eq

end KingMcCrimmon

/-- Necessity direction of the King--McCrimmon characterization: if the Kantor double
`J(Γ, { , }) = Γ ⊕ Γx` over a commutative ring `R` is a Jordan superalgebra, then `{ , }` is a
Jordan bracket satisfying equations (5)--(7). -/
theorem isJordanBracket_of_isJordanSuperalgebra {R Γ : Type*} [CommRing R] [Ring Γ]
    [Algebra R Γ] {𝒢 : ZMod 2 → Submodule R Γ} [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    {bracket : Γ →ₗ[R] Γ →ₗ[R] Γ}
    (hJ : IsJordanSuperalgebra R (kantorDoubleGrading R 𝒢 bracket)) :
    IsJordanBracket 𝒢 bracket where
  bracket_mem := fun _ _ _ _ ha hb ↦ bracket_mem_of_hJ hJ ha hb
  bracket_superSkew := fun _ _ _ _ ha hb ↦ bracket_superSkew_of_hJ hJ ha hb
  bracket_leibniz := fun _ _ _ _ ha hb c ↦ bracket_leibniz_of_hJ hJ ha hb c
  bracket_jacobi := fun _ _ _ _ _ _ ha hb hc ↦ bracket_jacobi_of_hJ hJ ha hb hc
  bracket_odd_self := fun _ hd ↦ bracket_odd_self_of_hJ hJ hd

end Papers.arxiv_1007_2772

