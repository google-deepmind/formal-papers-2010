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
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_1007_2772.JordanSuperalgebra

/-!
# The Cantarini–Kac Jordan Superalgebra `JS(Γ, D)` and Non-Unitality

This module formalizes the Jordan superalgebra `JS(Γ, D)` constructed from an associative
supercommutative `ZMod 2`-graded superalgebra `(Γ, 𝒢)` equipped with an odd superderivation `D`,
its Cantarini–Kac differential simplicity implication, its non-unitality when `D ≠ 0` and `2` is
invertible, and a concrete simple intended-domain witness over `ℚ` on `ℚ[X][ξ]/(ξ²)`, from
V. N. Zhelyabin, *New Examples of Simple Jordan Superalgebras over an Arbitrary Field of
Characteristic Zero* (`arXiv:1007.2772`), proved in Lean with standard axioms.

## Main declarations
- `Papers.«arxiv-1007.2772».JSSuperalgebra`, `Papers.«arxiv-1007.2772».jsGrading`,
  `Papers.«arxiv-1007.2772».instDecompositionJSGrading`: carrier, grading, and product.
- `Papers.«arxiv-1007.2772».isJordanSuperalgebra_jsGrading`: Jordan superalgebra property.
- `Papers.«arxiv-1007.2772».differentiallySimple_of_isSimpleSuperalgebra_jsGrading`: differential
  simplicity of `Γ` from simplicity of `JS(Γ, D)`.
- `Papers.«arxiv-1007.2772».not_isUnital_jsSuperalgebra`: non-unitality when `D ≠ 0`.
- `Papers.«arxiv-1007.2772».GrassmannPoly`, `Papers.«arxiv-1007.2772».witness_js_rat`: simple
  non-unital `ℚ`-witness on `ℚ[X][ξ]/(ξ²)` with `D = ∂_ξ + ξ ∂_X`.

## Source correspondence
- `main.tex`, lines 1205--1238: construction of `JS(Γ, D)`, Jordan
  superalgebra property, and differential simplicity of `Γ` when `JS(Γ, D)` is simple.
- `main.tex`, lines 1241--1276: Proposition 5 proving non-unitality.

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_1007_2772
open Superalgebra

/-! ### 1. Carrier, parity-flipped grading, and multiplication of `JS(Γ, D)` -/

/-- Type synonym carrying the Cantarini–Kac Jordan superalgebra product
`a ∘ b = a * D b + (-1)^{p_{JS}(a)} • (D a * b)` on `(Γ, 𝒢)` with endomorphism `D`. -/
def JSSuperalgebra {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (_𝒢 : ZMod 2 → Submodule R Γ) (_D : Γ →ₗ[R] Γ) : Type _ := Γ

namespace JSSuperalgebra
section Wrap
variable {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable (𝒢 : ZMod 2 → Submodule R Γ) (D : Γ →ₗ[R] Γ)
/-- Equivalence `Γ ≃ JSSuperalgebra 𝒢 D` wrapping an element of `Γ`. -/
def of : Γ ≃ JSSuperalgebra 𝒢 D := Equiv.refl Γ
/-- Equivalence `JSSuperalgebra 𝒢 D ≃ Γ` unwrapping to the underlying superalgebra `Γ`. -/
def toSuper : JSSuperalgebra 𝒢 D ≃ Γ := Equiv.refl Γ
/-- Unwrapping `of 𝒢 D a` recovers `a`. -/
@[simp, grind =] theorem toSuper_of (a : Γ) : toSuper 𝒢 D (of 𝒢 D a) = a := rfl
/-- Wrapping `toSuper 𝒢 D x` recovers `x`. -/
@[simp, grind =] theorem of_toSuper (x : JSSuperalgebra 𝒢 D) : of 𝒢 D (toSuper 𝒢 D x) = x := rfl
/-- Extensionality for `JSSuperalgebra 𝒢 D` via `toSuper 𝒢 D`. -/
@[ext] theorem ext {x y : JSSuperalgebra 𝒢 D} (h : toSuper 𝒢 D x = toSuper 𝒢 D y) : x = y := h
/-- Additive commutative group structure on `JSSuperalgebra 𝒢 D` inherited from `Γ`. -/
instance instAddCommGroup : AddCommGroup (JSSuperalgebra 𝒢 D) := inferInstanceAs (AddCommGroup Γ)
/-- `R`-module structure on `JSSuperalgebra 𝒢 D` inherited from `Γ`. -/
instance instModule : Module R (JSSuperalgebra 𝒢 D) := inferInstanceAs (Module R Γ)
/-- `toSuper 𝒢 D` maps `0` to `0`. -/
@[simp] theorem toSuper_zero : toSuper 𝒢 D 0 = 0 := rfl
/-- `toSuper 𝒢 D` preserves addition. -/
@[simp] theorem toSuper_add (x y : JSSuperalgebra 𝒢 D) :
    toSuper 𝒢 D (x + y) = toSuper 𝒢 D x + toSuper 𝒢 D y := rfl
/-- `toSuper 𝒢 D` preserves negation. -/
@[simp] theorem toSuper_neg (x : JSSuperalgebra 𝒢 D) : toSuper 𝒢 D (-x) = -toSuper 𝒢 D x := rfl
/-- `toSuper 𝒢 D` preserves subtraction. -/
@[simp] theorem toSuper_sub (x y : JSSuperalgebra 𝒢 D) :
    toSuper 𝒢 D (x - y) = toSuper 𝒢 D x - toSuper 𝒢 D y := rfl
/-- `toSuper 𝒢 D` preserves `R`-scalar multiplication. -/
@[simp] theorem toSuper_smul (r : R) (x : JSSuperalgebra 𝒢 D) :
    toSuper 𝒢 D (r • x) = r • toSuper 𝒢 D x := rfl
/-- `R`-linear equivalence `JSSuperalgebra 𝒢 D ≃ₗ[R] Γ`. -/
def toSuperLinearEquiv : JSSuperalgebra 𝒢 D ≃ₗ[R] Γ := LinearEquiv.refl R Γ
/-- Evaluating `toSuperLinearEquiv 𝒢 D` agrees with `toSuper 𝒢 D`. -/
@[simp] theorem toSuperLinearEquiv_apply (x : JSSuperalgebra 𝒢 D) :
    toSuperLinearEquiv 𝒢 D x = toSuper 𝒢 D x := rfl
/-- Evaluating `(toSuperLinearEquiv 𝒢 D).symm` agrees with `of 𝒢 D`. -/
@[simp] theorem toSuperLinearEquiv_symm_apply (a : Γ) :
    (toSuperLinearEquiv 𝒢 D).symm a = of 𝒢 D a := rfl
end Wrap

section Mul
variable {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] (D : Γ →ₗ[R] Γ)
/-- Non-unital non-associative ring structure on `JSSuperalgebra 𝒢 D` with product
`toSuper (a * b) = a₀ * D b₀ + D (proj 𝒢 1 a₀) * b₀ - D (proj 𝒢 0 a₀) * b₀`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (JSSuperalgebra 𝒢 D) :=
  let mulFn (a b : Γ) : Γ := a * D b + D (proj 𝒢 1 a) * b - D (proj 𝒢 0 a) * b
  { (inferInstance : AddCommGroup (JSSuperalgebra 𝒢 D)) with
    mul := fun x y ↦ of 𝒢 D (mulFn (toSuper 𝒢 D x) (toSuper 𝒢 D y))
    left_distrib := fun x y z ↦ by
      change mulFn (toSuper 𝒢 D x) (toSuper 𝒢 D y + toSuper 𝒢 D z) =
        mulFn (toSuper 𝒢 D x) (toSuper 𝒢 D y) + mulFn (toSuper 𝒢 D x) (toSuper 𝒢 D z)
      simp only [mulFn, map_add, mul_add]; abel
    right_distrib := fun x y z ↦ by
      change mulFn (toSuper 𝒢 D x + toSuper 𝒢 D y) (toSuper 𝒢 D z) =
        mulFn (toSuper 𝒢 D x) (toSuper 𝒢 D z) + mulFn (toSuper 𝒢 D y) (toSuper 𝒢 D z)
      simp only [mulFn, map_add, add_mul]; abel
    zero_mul := fun x ↦ by change mulFn 0 (toSuper 𝒢 D x) = 0; simp [mulFn]
    mul_zero := fun x ↦ by change mulFn (toSuper 𝒢 D x) 0 = 0; simp [mulFn] }
/-- General multiplication formula in `JSSuperalgebra 𝒢 D` expressed in `Γ`. -/
@[grind =] theorem toSuper_mul (x y : JSSuperalgebra 𝒢 D) :
    toSuper 𝒢 D (x * y) = toSuper 𝒢 D x * D (toSuper 𝒢 D y) +
      D (proj 𝒢 1 (toSuper 𝒢 D x)) * toSuper 𝒢 D y -
      D (proj 𝒢 0 (toSuper 𝒢 D x)) * toSuper 𝒢 D y := rfl
/-- Left `R`-scalar compatibility on `JSSuperalgebra 𝒢 D`. -/
instance instIsScalarTower : IsScalarTower R (JSSuperalgebra 𝒢 D) (JSSuperalgebra 𝒢 D) :=
  ⟨fun r x y ↦ ext 𝒢 D <| by
    change toSuper 𝒢 D ((r • x) * y) = r • toSuper 𝒢 D (x * y)
    simp only [toSuper_mul, toSuper_smul, map_smul, smul_mul_assoc, smul_add, smul_sub]⟩
/-- Right `R`-scalar compatibility on `JSSuperalgebra 𝒢 D`. -/
instance instSMulCommClass : SMulCommClass R (JSSuperalgebra 𝒢 D) (JSSuperalgebra 𝒢 D) :=
  ⟨fun r x y ↦ ext 𝒢 D <| by
    change r • toSuper 𝒢 D (x * y) = toSuper 𝒢 D (x * (r • y))
    simp only [toSuper_mul, toSuper_smul, map_smul, mul_smul_comm, smul_add, smul_sub]⟩
/-- Multiplication of wrapped elements `of 𝒢 D a` and `of 𝒢 D b` in `JSSuperalgebra 𝒢 D`. -/
theorem of_mul_of (a b : Γ) :
    of 𝒢 D a * of 𝒢 D b = of 𝒢 D (a * D b + D (proj 𝒢 1 a) * b - D (proj 𝒢 0 a) * b) := rfl
/-- Homogeneous multiplication formula in `JSSuperalgebra 𝒢 D`: for `a ∈ 𝒢 (i + 1)` (parity `i`
in `JS(Γ, D)`) and any `b : Γ`, `of 𝒢 D a * of 𝒢 D b = of 𝒢 D (a * D b + (-1)^i • (D a * b))`. -/
theorem of_mul_of_of_mem {i : ZMod 2} {a : Γ} (ha : a ∈ 𝒢 (i + 1)) (b : Γ) :
    of 𝒢 D a * of 𝒢 D b = of 𝒢 D (a * D b + koszulSign 1 i • (D a * b)) := by
  ext; rw [toSuper_mul, toSuper_of, toSuper_of, toSuper_of]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add] at ha
    rw [proj_of_mem_same 𝒢 ha, proj_of_mem_ne 𝒢 ha (by decide), map_zero, zero_mul, sub_zero,
      koszulSign_zero_right, one_smul]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide] at ha
    rw [proj_of_mem_ne 𝒢 ha (by decide), proj_of_mem_same 𝒢 ha, map_zero, zero_mul, add_zero,
      koszulSign_one_one, Units.neg_smul, one_smul, sub_eq_add_neg]
end Mul
end JSSuperalgebra

/-- Parity-flipped `ZMod 2`-grading on `JSSuperalgebra 𝒢 D` (`JS₀ = 𝒢 1`, `JS₁ = 𝒢 0`). -/
def jsGrading (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (D : Γ →ₗ[R] Γ) (i : ZMod 2) :
    Submodule R (JSSuperalgebra 𝒢 D) :=
  (𝒢 (i + 1)).comap (JSSuperalgebra.toSuperLinearEquiv 𝒢 D).toLinearMap
/-- Definitional unfolding of `jsGrading R 𝒢 D`. -/
theorem jsGrading_def (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) (D : Γ →ₗ[R] Γ) (i : ZMod 2) : jsGrading R 𝒢 D i =
      (𝒢 (i + 1)).comap (JSSuperalgebra.toSuperLinearEquiv 𝒢 D).toLinearMap := rfl
/-- Membership in `jsGrading R 𝒢 D i` is equivalent to `toSuper 𝒢 D x ∈ 𝒢 (i + 1)`. -/
@[simp, grind =] theorem mem_jsGrading_iff {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    {𝒢 : ZMod 2 → Submodule R Γ} {D : Γ →ₗ[R] Γ} {i : ZMod 2} {x : JSSuperalgebra 𝒢 D} :
    x ∈ jsGrading R 𝒢 D i ↔ JSSuperalgebra.toSuper 𝒢 D x ∈ 𝒢 (i + 1) := Iff.rfl

/-- Computable internal `ZMod 2`-decomposition on `jsGrading R 𝒢 D` induced by `proj 𝒢 1` and
`proj 𝒢 0`. -/
instance instDecompositionJSGrading (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] (D : Γ →ₗ[R] Γ) :
    DirectSum.Decomposition (jsGrading R 𝒢 D) :=
  let e := JSSuperalgebra.toSuperLinearEquiv 𝒢 D
  let p₀ : JSSuperalgebra 𝒢 D →ₗ[R] ↥(jsGrading R 𝒢 D 0) :=
    (e.symm.toLinearMap.comp ((proj 𝒢 1).comp e.toLinearMap)).codRestrict
      (jsGrading R 𝒢 D 0) fun _ ↦ by rw [mem_jsGrading_iff, zero_add]; exact proj_mem 𝒢 1 _
  let p₁ : JSSuperalgebra 𝒢 D →ₗ[R] ↥(jsGrading R 𝒢 D 1) :=
    (e.symm.toLinearMap.comp ((proj 𝒢 0).comp e.toLinearMap)).codRestrict
      (jsGrading R 𝒢 D 1) fun _ ↦ by
        rw [mem_jsGrading_iff, show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒢 0 _
  DirectSum.Decomposition.ofLinearMap (jsGrading R 𝒢 D)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(jsGrading R 𝒢 D i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(jsGrading R 𝒢 D i)) 1).comp p₁)
    (LinearMap.ext fun x ↦ by
      ext; simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, e, JSSuperalgebra.toSuperLinearEquiv_symm_apply,
        JSSuperalgebra.toSuperLinearEquiv_apply, JSSuperalgebra.toSuper_add,
        JSSuperalgebra.toSuper_of]; rw [add_comm, proj_zero_add_proj_one])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : JSSuperalgebra.toSuper 𝒢 D (y : JSSuperalgebra 𝒢 D) ∈ 𝒢 1 := by
          rw [← zero_add (1 : ZMod 2)]; exact y.2
        have h0 : p₀ y = y := Subtype.ext (by ext; exact proj_of_mem_same 𝒢 hy)
        have h1 : p₁ y = 0 := Subtype.ext (by ext; exact proj_of_mem_ne 𝒢 hy (by decide))
        rw [h0, h1, map_zero, add_zero]
      · have hy : JSSuperalgebra.toSuper 𝒢 D (y : JSSuperalgebra 𝒢 D) ∈ 𝒢 0 := by
          rw [← (by decide : (1 : ZMod 2) + 1 = 0)]; exact y.2
        have h0 : p₀ y = 0 := Subtype.ext (by ext; exact proj_of_mem_ne 𝒢 hy (by decide))
        have h1 : p₁ y = y := Subtype.ext (by ext; exact proj_of_mem_same 𝒢 hy)
        rw [h0, h1, map_zero, zero_add])

/-- Homogeneous projections for `jsGrading R 𝒢 D` correspond to shifted `proj 𝒢 (i + 1)`. -/
@[simp, grind =] theorem proj_jsGrading_apply {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [DirectSum.Decomposition 𝒢] (D : Γ →ₗ[R] Γ)
    (i : ZMod 2) (x : JSSuperalgebra 𝒢 D) : proj (jsGrading R 𝒢 D) i x =
      JSSuperalgebra.of 𝒢 D (proj 𝒢 (i + 1) (JSSuperalgebra.toSuper 𝒢 D x)) := by
  have hx : JSSuperalgebra.of 𝒢 D (proj 𝒢 1 (JSSuperalgebra.toSuper 𝒢 D x)) +
      JSSuperalgebra.of 𝒢 D (proj 𝒢 0 (JSSuperalgebra.toSuper 𝒢 D x)) = x := by
    ext; simp [add_comm, proj_zero_add_proj_one]
  have h0 : JSSuperalgebra.of 𝒢 D (proj 𝒢 1 (JSSuperalgebra.toSuper 𝒢 D x)) ∈
      jsGrading R 𝒢 D 0 := by rw [mem_jsGrading_iff, zero_add]; exact proj_mem 𝒢 1 _
  have h1 : JSSuperalgebra.of 𝒢 D (proj 𝒢 0 (JSSuperalgebra.toSuper 𝒢 D x)) ∈
      jsGrading R 𝒢 D 1 := by
    rw [mem_jsGrading_iff, show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒢 0 _
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [zero_add, map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, map_add, proj_of_mem_ne _ h0 (by decide),
      proj_of_mem_same _ h1, zero_add]

/-! ### 2. Proof that `JS(Γ, D)` is a Jordan superalgebra -/

section JordanProofHelpers
variable {R Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable {𝒢 : ZMod 2 → Submodule R Γ} {D : Γ →ₗ[R] Γ}
private lemma units_smul_mul_left_ring (u : ℤˣ) (x y : Γ) : (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_mul_right_ring (u : ℤˣ) (x y : Γ) : x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma map_units_smul_deriv (f : Γ →ₗ[R] Γ) (u : ℤˣ) (x : Γ) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma toSuper_units_smul (𝒢' : ZMod 2 → Submodule R Γ) (D' : Γ →ₗ[R] Γ)
    (u : ℤˣ) (x : JSSuperalgebra 𝒢' D') :
    JSSuperalgebra.toSuper 𝒢' D' (u • x) = u • JSSuperalgebra.toSuper 𝒢' D' x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private def jsOp (D : Γ →ₗ[R] Γ) (i : ZMod 2) (x y : Γ) : Γ := x * D y + koszulSign 1 i • (D x * y)
private lemma jsOp_mem [GradedAlgebra 𝒢] (hD : IsSuperderivation 𝒢 1 D) {i j : ZMod 2} {x y : Γ}
    (hx : x ∈ 𝒢 (i + 1)) (hy : y ∈ 𝒢 (j + 1)) : jsOp D i x y ∈ 𝒢 ((i + j) + 1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hDx : D x ∈ 𝒢 i := by simpa [add_assoc, h11] using hD.map_mem hx
  have hDy : D y ∈ 𝒢 j := by simpa [add_assoc, h11] using hD.map_mem hy
  have h1 : x * D y ∈ 𝒢 ((i + j) + 1) := by
    simpa [show (i + 1) + j = (i + j) + 1 by abel] using SetLike.GradedMul.mul_mem hx hDy
  have h2 : D x * y ∈ 𝒢 ((i + j) + 1) := by
    simpa [add_assoc] using SetLike.GradedMul.mul_mem hDx hy
  rw [jsOp]; rcases Int.units_eq_one_or (koszulSign 1 i) with hs | hs
  · simpa [hs] using add_mem h1 h2
  · simpa [hs] using add_mem h1 (neg_mem h2)
private lemma toSuper_mul_eq_jsOp [DirectSum.Decomposition 𝒢] {i : ZMod 2}
    {x : JSSuperalgebra 𝒢 D} (hx : x ∈ jsGrading R 𝒢 D i) (y : JSSuperalgebra 𝒢 D) :
    JSSuperalgebra.toSuper 𝒢 D (x * y) =
      jsOp D i (JSSuperalgebra.toSuper 𝒢 D x) (JSSuperalgebra.toSuper 𝒢 D y) := by
  conv_lhs => rw [← JSSuperalgebra.of_toSuper 𝒢 D x, ← JSSuperalgebra.of_toSuper 𝒢 D y]
  rw [JSSuperalgebra.of_mul_of_of_mem 𝒢 D (mem_jsGrading_iff.mp hx), JSSuperalgebra.toSuper_of,
    jsOp]
private lemma map_D_jsOp (hD : IsSuperderivation 𝒢 1 D) {i : ZMod 2} {x : Γ}
    (hx : x ∈ 𝒢 (i + 1)) (y : Γ) :
    D (jsOp D i x y) = (D x * D y + D x * D y) - koszulSign 1 i • (x * D (D y)) +
      koszulSign 1 i • (D (D x) * y) := by
  have hDx : D x ∈ 𝒢 i := by
    simpa [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide] using hD.map_mem hx
  rw [jsOp, map_add, map_units_smul_deriv, hD.leibniz hx (D y), hD.leibniz hDx y]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    · simp only [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_zero_right,
        koszulSign_one_one, one_smul, Units.neg_smul]; abel
private lemma map_D_D_jsOp (hD : IsSuperderivation 𝒢 1 D) {i : ZMod 2} {x : Γ}
    (hx : x ∈ 𝒢 (i + 1)) (y : Γ) :
    D (D (jsOp D i x y)) = x * D (D (D y)) + koszulSign 1 i • (D x * D (D y)) +
      D (D x) * D y + koszulSign 1 i • (D (D (D x)) * y) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hDx : D x ∈ 𝒢 i := by simpa [add_assoc, h11] using hD.map_mem hx
  rw [map_D_jsOp hD hx y, map_add, map_sub, map_add, map_units_smul_deriv, map_units_smul_deriv,
    hD.leibniz hDx (D y), hD.leibniz hx (D (D y)), hD.leibniz (hD.map_mem hDx) y]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    · simp only [zero_add, h11, koszulSign_zero_right, koszulSign_one_one, one_smul,
        Units.neg_smul]; abel
private def dIter (D : Γ →ₗ[R] Γ) : ℕ → Γ → Γ | 0, x => x | n + 1, x => D (dIter D n x)
private lemma dIter_mem (hD : IsSuperderivation 𝒢 1 D) {p : ZMod 2} {x : Γ} (hx : x ∈ 𝒢 p) :
    ∀ n : ℕ, dIter D n x ∈ 𝒢 (p + n)
  | 0 => by simpa [dIter] using hx
  | n + 1 => by
    simpa [dIter, Nat.cast_add, Nat.cast_one, add_assoc] using hD.map_mem (dIter_mem hD hx n)
private def exprL (D : Γ →ₗ[R] Γ) (i j k : ZMod 2) (x y z t : Γ) : Γ :=
  let m (a b c d : ℕ) : Γ := dIter D a x * (dIter D b y * (dIter D c z * dIter D d t))
  m 0 1 1 1 + koszulSign 1 i • m 1 0 1 1 + koszulSign 1 (i + j) • (m 1 1 0 1 + m 1 1 0 1) -
    koszulSign 1 j • m 0 2 0 1 + koszulSign 1 j • m 2 0 0 1 +
    koszulSign 1 (i + j + k) • (m 1 1 1 0 + m 1 1 1 0 + m 1 1 1 0 + m 1 1 1 0) -
    koszulSign 1 (j + k) • (m 0 2 1 0 + m 0 2 1 0) +
    koszulSign 1 (j + k) • (m 2 0 1 0 + m 2 0 1 0) - koszulSign 1 k • m 0 1 2 0 -
    koszulSign 1 (i + k) • m 1 0 2 0 + koszulSign 1 k • m 0 3 0 0 +
    koszulSign 1 (i + k) • m 1 2 0 0 + koszulSign 1 k • m 2 1 0 0 + koszulSign 1 (i + k) • m 3 0 0 0
private def exprP (D : Γ →ₗ[R] Γ) (i j k : ZMod 2) (x y z t : Γ) : Γ :=
  let m (a b c d : ℕ) : Γ := dIter D a x * (dIter D b y * (dIter D c z * dIter D d t))
  (m 0 1 1 1 + m 0 1 1 1) - koszulSign 1 k • m 0 1 0 2 + koszulSign 1 k • m 0 1 2 0 +
    koszulSign 1 i • (m 1 0 1 1 + m 1 0 1 1) - koszulSign 1 (i + k) • m 1 0 0 2 +
    koszulSign 1 (i + k) • m 1 0 2 0 + koszulSign 1 (i + j) • (m 1 1 0 1 + m 1 1 0 1) +
    koszulSign 1 (i + j + k) • (m 1 1 1 0 + m 1 1 1 0) - koszulSign 1 j • m 0 2 0 1 -
    koszulSign 1 (j + k) • m 0 2 1 0 + koszulSign 1 j • m 2 0 0 1 + koszulSign 1 (j + k) • m 2 0 1 0
private lemma jsOp_left3 (hD : IsSuperderivation 𝒢 1 D) {i j : ZMod 2}
    (k : ZMod 2) {x y : Γ} (hx : x ∈ 𝒢 (i + 1)) (hy : y ∈ 𝒢 (j + 1)) (z t : Γ) :
    jsOp D (i + j + k) (jsOp D (i + j) (jsOp D i x y) z) t = exprL D i j k x y z t := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hDx : D x ∈ 𝒢 i := by simpa [add_assoc, h11] using hD.map_mem hx
  have hDy : D y ∈ 𝒢 j := by simpa [add_assoc, h11] using hD.map_mem hy
  have hDDx : D (D x) ∈ 𝒢 (i + 1) := by simpa [add_assoc, h11] using hD.map_mem hDx
  have hDuz : D (jsOp D (i + j) (jsOp D i x y) z) =
      D (x * (D y * D z)) + koszulSign 1 i • D (D x * (y * D z)) +
        koszulSign 1 (i + j) • (D ((D x * D y + D x * D y) * z) -
          koszulSign 1 i • D (x * (D (D y) * z)) + koszulSign 1 i • D (D (D x) * (y * z))) := by
    have h1 : jsOp D (i + j) (jsOp D i x y) z =
        x * (D y * D z) + koszulSign 1 i • (D x * (y * D z)) +
          koszulSign 1 (i + j) • (((D x * D y + D x * D y) * z) -
            koszulSign 1 i • (x * (D (D y) * z)) + koszulSign 1 i • (D (D x) * (y * z))) := by
      rw [jsOp, map_D_jsOp hD hx y]
      dsimp only [jsOp]
      simp only [add_mul, sub_mul, units_smul_mul_left_ring, mul_assoc]
    rw [h1, map_add, map_add, map_units_smul_deriv, map_units_smul_deriv, map_add, map_sub,
      map_units_smul_deriv, map_units_smul_deriv]
  change (jsOp D i x y * D z + koszulSign 1 (i + j) • (D (jsOp D i x y) * z)) * D t +
      koszulSign 1 (i + j + k) • (D (jsOp D (i + j) (jsOp D i x y) z) * t) =
    exprL D i j k x y z t
  have hDuz1 : D ((D x * D y + D x * D y) * z) =
      D (D x * (D y * z)) + D (D x * (D y * z)) := by
    rw [add_mul, map_add, mul_assoc]
  rw [hDuz, hDuz1, map_D_jsOp hD hx y, hD.leibniz hx (D y * D z), hD.leibniz hDy (D z),
    hD.leibniz hDx (y * D z), hD.leibniz hy (D z), hD.leibniz hDx (D y * z),
    hD.leibniz hDy z, hD.leibniz hx (D (D y) * z), hD.leibniz (hD.map_mem hDy) z,
    hD.leibniz hDDx (y * z), hD.leibniz hy z]
  dsimp only [jsOp, exprL, dIter]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, h11, koszulSign_zero_right, koszulSign_one_one, one_smul,
        Units.neg_smul, add_mul, sub_mul, neg_mul, mul_add, mul_neg, mul_assoc]; abel
private lemma jsOp_pair_pair (hD : IsSuperderivation 𝒢 1 D) {i j k : ZMod 2}
    {x y z : Γ} (hx : x ∈ 𝒢 (i + 1)) (hy : y ∈ 𝒢 (j + 1)) (hz : z ∈ 𝒢 (k + 1)) (t : Γ) :
    jsOp D (i + j) (jsOp D i x y) (jsOp D k z t) = exprP D i j k x y z t := by
  rw [jsOp, map_D_jsOp hD hz t, map_D_jsOp hD hx y, jsOp, jsOp]; dsimp only [exprP, dIter]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    · simp only [zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_zero_right,
        koszulSign_one_one, one_smul, Units.neg_smul, add_mul, sub_mul, neg_mul, mul_add, mul_sub,
        mul_neg, mul_assoc]; abel
private lemma mul_left_comm_koszul [IsSuperCommutative 𝒢] {px py : ZMod 2} {x y : Γ}
    (hx : x ∈ 𝒢 px) (hy : y ∈ 𝒢 py) (z : Γ) : x * (y * z) = koszulSign px py • (y * (x * z)) := by
  rw [← mul_assoc, IsSuperCommutative.mul_comm_koszul hx hy, units_smul_mul_left_ring, mul_assoc]
private lemma perm_wbac [IsSuperCommutative 𝒢] (hD : IsSuperderivation 𝒢 1 D) {i j : ZMod 2}
    {a b : Γ} (w c : Γ) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (kw ka kb kc : ℕ) :
    dIter D kw w * (dIter D kb b * (dIter D ka a * dIter D kc c)) =
      koszulSign (j + 1 + kb) (i + 1 + ka) •
        (dIter D kw w * (dIter D ka a * (dIter D kb b * dIter D kc c))) := by
  rw [mul_left_comm_koszul (dIter_mem hD hb kb) (dIter_mem hD ha ka), units_smul_mul_right_ring]
private lemma perm_wcab [IsSuperCommutative 𝒢] (hD : IsSuperderivation 𝒢 1 D) {i j k : ZMod 2}
    {a b c : Γ} (w : Γ) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 (k + 1))
    (kw ka kb kc : ℕ) : dIter D kw w * (dIter D kc c * (dIter D ka a * dIter D kb b)) =
      (koszulSign (k + 1 + kc) (i + 1 + ka) * koszulSign (k + 1 + kc) (j + 1 + kb)) •
        (dIter D kw w * (dIter D ka a * (dIter D kb b * dIter D kc c))) := by
  rw [mul_left_comm_koszul (dIter_mem hD hc kc) (dIter_mem hD ha ka),
    IsSuperCommutative.mul_comm_koszul (dIter_mem hD hc kc) (dIter_mem hD hb kb),
    units_smul_mul_right_ring, units_smul_mul_right_ring, units_smul_mul_right_ring, smul_smul]
private lemma perm_wcba [IsSuperCommutative 𝒢] (hD : IsSuperderivation 𝒢 1 D) {i j k : ZMod 2}
    {a b c : Γ} (w : Γ) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1)) (hc : c ∈ 𝒢 (k + 1))
    (kw ka kb kc : ℕ) : dIter D kw w * (dIter D kc c * (dIter D kb b * dIter D ka a)) =
      (koszulSign (k + 1 + kc) (i + 1 + ka) * koszulSign (k + 1 + kc) (j + 1 + kb) *
        koszulSign (j + 1 + kb) (i + 1 + ka)) •
        (dIter D kw w * (dIter D ka a * (dIter D kb b * dIter D kc c))) := by
  rw [IsSuperCommutative.mul_comm_koszul (dIter_mem hD hb kb) (dIter_mem hD ha ka),
    units_smul_mul_right_ring, units_smul_mul_right_ring, perm_wcab hD w ha hb hc kw ka kb kc,
    smul_smul, mul_comm (koszulSign (j + 1 + kb) _), mul_assoc]
private lemma perm_acbw [IsSuperCommutative 𝒢] (hD : IsSuperderivation 𝒢 1 D) {pw i j k : ZMod 2}
    {w a b c : Γ} (hw : w ∈ 𝒢 (pw + 1)) (ha : a ∈ 𝒢 (i + 1)) (hb : b ∈ 𝒢 (j + 1))
    (hc : c ∈ 𝒢 (k + 1)) (kw ka kb kc : ℕ) :
    dIter D ka a * (dIter D kc c * (dIter D kb b * dIter D kw w)) =
      (koszulSign (i + 1 + ka) (pw + 1 + kw) * koszulSign (k + 1 + kc) (pw + 1 + kw) *
        koszulSign (j + 1 + kb) (pw + 1 + kw) * koszulSign (k + 1 + kc) (j + 1 + kb)) •
        (dIter D kw w * (dIter D ka a * (dIter D kb b * dIter D kc c))) := by
  rw [IsSuperCommutative.mul_comm_koszul (dIter_mem hD hb kb) (dIter_mem hD hw kw),
    units_smul_mul_right_ring, units_smul_mul_right_ring,
    mul_left_comm_koszul (dIter_mem hD hc kc) (dIter_mem hD hw kw), units_smul_mul_right_ring,
    mul_left_comm_koszul (dIter_mem hD ha ka) (dIter_mem hD hw kw),
    IsSuperCommutative.mul_comm_koszul (dIter_mem hD hc kc) (dIter_mem hD hb kb),
    units_smul_mul_right_ring, units_smul_mul_right_ring, smul_smul, smul_smul, smul_smul]
  rcases Int.units_eq_one_or (koszulSign (j + 1 + kb) (pw + 1 + kw)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (koszulSign (k + 1 + kc) (pw + 1 + kw)) with h2 | h2 <;>
    rcases Int.units_eq_one_or (koszulSign (i + 1 + ka) (pw + 1 + kw)) with h3 | h3 <;>
    rcases Int.units_eq_one_or (koszulSign (k + 1 + kc) (j + 1 + kb)) with h4 | h4 <;>
    simp [h1, h2, h3, h4]
private lemma mul_mem_jsGrading_of_isSuperderivation [GradedAlgebra 𝒢]
    (hD : IsSuperderivation 𝒢 1 D) {i j : ZMod 2} {a b : JSSuperalgebra 𝒢 D}
    (ha : a ∈ jsGrading R 𝒢 D i) (hb : b ∈ jsGrading R 𝒢 D j) :
    a * b ∈ jsGrading R 𝒢 D (i + j) := by
  rw [mem_jsGrading_iff, toSuper_mul_eq_jsOp ha]; exact jsOp_mem hD ha hb
private lemma mul_supercomm_jsGrading [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢]
    (hD : IsSuperderivation 𝒢 1 D) {i j : ZMod 2} {a b : JSSuperalgebra 𝒢 D}
    (ha : a ∈ jsGrading R 𝒢 D i) (hb : b ∈ jsGrading R 𝒢 D j) :
    a * b = koszulSign i j • (b * a) := by
  ext; rw [toSuper_units_smul, toSuper_mul_eq_jsOp ha, toSuper_mul_eq_jsOp hb, jsOp, jsOp]
  set a₀ := JSSuperalgebra.toSuper 𝒢 D a; set b₀ := JSSuperalgebra.toSuper 𝒢 D b
  have ha₀ : a₀ ∈ 𝒢 (i + 1) := ha; have hb₀ : b₀ ∈ 𝒢 (j + 1) := hb
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hDa : D a₀ ∈ 𝒢 i := by simpa [add_assoc, h11] using hD.map_mem ha₀
  have hDb : D b₀ ∈ 𝒢 j := by simpa [add_assoc, h11] using hD.map_mem hb₀
  rw [IsSuperCommutative.mul_comm_koszul ha₀ hDb, IsSuperCommutative.mul_comm_koszul hDa hb₀]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    · simp only [zero_add, h11, koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        one_smul, Units.neg_smul]; abel
end JordanProofHelpers

/-- For any associative supercommutative `R`-superalgebra `(Γ, 𝒢)` and odd superderivation `D`,
`JSSuperalgebra 𝒢 D` equipped with `jsGrading R 𝒢 D` is a Jordan superalgebra. -/
theorem isJordanSuperalgebra_jsGrading (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
    (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢] [IsSuperCommutative 𝒢] {D : Γ →ₗ[R] Γ}
    (hD : IsSuperderivation 𝒢 1 D) : IsJordanSuperalgebra R (jsGrading R 𝒢 D) where
  mul_mem_grading {i j a b} ha hb := mul_mem_jsGrading_of_isSuperderivation hD ha hb
  mul_supercomm {i j a b} ha hb := mul_supercomm_jsGrading hD ha hb
  rmul_sq_comm {i a} ha x := by
    induction x using DirectSum.Decomposition.inductionOn (jsGrading R 𝒢 D) with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, add_mul, add_mul, add_mul, hx₁, hx₂]
    | @homogeneous pw w =>
      obtain ⟨w, hw⟩ := w
      rcases eq_zero_or_eq_one i with rfl | rfl
      · set a₀ : Γ := JSSuperalgebra.toSuper 𝒢 D a; set w₀ : Γ := JSSuperalgebra.toSuper 𝒢 D w
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have ha₀ : a₀ ∈ 𝒢 1 := by simpa using ha
        have hw₀ : w₀ ∈ 𝒢 (pw + 1) := hw
        have hDa : D a₀ ∈ 𝒢 0 := by simpa [h11] using hD.map_mem ha₀
        have hDDa : D (D a₀) ∈ 𝒢 1 := by simpa using hD.map_mem hDa
        have hDDDa : D (D (D a₀)) ∈ 𝒢 0 := by simpa [h11] using hD.map_mem hDDa
        set s : Γ := a₀ * D a₀
        have hs : s ∈ 𝒢 1 := by simpa using SetLike.GradedMul.mul_mem ha₀ hDa
        have haa_eq : a * a = JSSuperalgebra.of 𝒢 D s + JSSuperalgebra.of 𝒢 D s := by
          ext; rw [toSuper_mul_eq_jsOp ha, JSSuperalgebra.toSuper_add, JSSuperalgebra.toSuper_of,
            jsOp, koszulSign_zero_right, one_smul, (commute_of_mem_zero hDa a₀).eq]
        rw [haa_eq, mul_add, add_mul, mul_add]
        suffices hdiff : ((w * JSSuperalgebra.of 𝒢 D s) * a - (w * a) * JSSuperalgebra.of 𝒢 D s) +
            ((w * JSSuperalgebra.of 𝒢 D s) * a - (w * a) * JSSuperalgebra.of 𝒢 D s) = 0 by
          exact eq_of_sub_eq_zero (by convert hdiff using 1; abel)
        have hs_js : JSSuperalgebra.of 𝒢 D s ∈ jsGrading R 𝒢 D 0 := by simpa using hs
        have hws := mul_mem_jsGrading_of_isSuperderivation hD hw hs_js
        have hwa := mul_mem_jsGrading_of_isSuperderivation hD hw ha
        have hDs : D s = D a₀ * D a₀ - a₀ * D (D a₀) := by
          simpa [s, sub_eq_add_neg] using hD.leibniz ha₀ (D a₀)
        have hDDs : D (D s) = D (D a₀) * D a₀ + a₀ * D (D (D a₀)) := by
          rw [hDs, map_sub, hD.leibniz hDa (D a₀), hD.leibniz ha₀ (D (D a₀)),
            (commute_of_mem_zero hDa (D (D a₀))).eq]
          simp only [koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul]; abel
        have h2aa : a₀ * a₀ + a₀ * a₀ = 0 := by
          have h := two_smul_sq_eq_zero_of_mem_one ha₀; rwa [two_nsmul, sq] at h
        have cDa (y : Γ) : D a₀ * y = y * D a₀ := (commute_of_mem_zero hDa y).eq
        have hcA : D a₀ * a₀ * D (D a₀) = a₀ * D (D a₀) * D a₀ := by rw [mul_assoc, cDa]
        have hcB : D a₀ * a₀ * D a₀ = D a₀ * D a₀ * a₀ := by rw [mul_assoc, ← cDa, ← mul_assoc]
        have hcC : D (D a₀) * a₀ * D a₀ = D (D a₀) * D a₀ * a₀ := by
          rw [mul_assoc, ← cDa, ← mul_assoc]
        have hcD : a₀ * D a₀ * a₀ = a₀ * a₀ * D a₀ := by rw [mul_assoc, cDa, ← mul_assoc]
        have hc2 : D w₀ * (a₀ * D (D a₀) * a₀) = -(D w₀ * (a₀ * a₀ * D (D a₀))) := by
          rw [mul_assoc a₀, odd_mul_odd_comm hDDa ha₀, mul_neg, ← mul_assoc a₀ a₀, mul_neg]
        have hc3 : a₀ * D (D (D a₀)) * a₀ = a₀ * a₀ * D (D (D a₀)) := by
          rw [mul_assoc a₀, (commute_of_mem_zero hDDDa a₀).eq, ← mul_assoc a₀ a₀]
        set T₁ := w₀ * (a₀ * a₀ * D (D (D a₀))); set T₂ := D w₀ * (a₀ * a₀ * D (D a₀))
        have h2z (u v : Γ) : u * (a₀ * a₀ * v) + u * (a₀ * a₀ * v) = 0 := by
          rw [← mul_add, ← add_mul, h2aa, zero_mul, mul_zero]
        set u₁ := jsOp D pw w₀ s; set u₂ := jsOp D pw w₀ a₀
        ext; rw [add_zero] at hws hwa
        rw [JSSuperalgebra.toSuper_add, JSSuperalgebra.toSuper_sub, JSSuperalgebra.toSuper_zero,
          toSuper_mul_eq_jsOp hws, toSuper_mul_eq_jsOp hwa, toSuper_mul_eq_jsOp hw,
          toSuper_mul_eq_jsOp hw, JSSuperalgebra.toSuper_of]
        change (jsOp D pw u₁ a₀ - jsOp D pw u₂ s) + (jsOp D pw u₁ a₀ - jsOp D pw u₂ s) = 0
        rw [jsOp, jsOp, map_D_jsOp hD hw₀ s, map_D_jsOp hD hw₀ a₀]
        dsimp only [u₁, u₂, jsOp]; rw [hDDs, hDs]; dsimp only [s]
        rcases eq_zero_or_eq_one pw with rfl | rfl
        · simp only [koszulSign_zero_right, one_smul, add_mul, sub_mul, mul_add, mul_sub,
            ← mul_assoc]
          simp only [mul_assoc w₀, mul_assoc (D w₀), mul_assoc (D (D w₀))]
          rw [hcA, hcB, hcC, hcD, hc3, hc2]
          calc _ = -(T₁ + T₁) + ((T₂ + T₂) + (T₂ + T₂) + (T₂ + T₂)) := by dsimp only [T₁, T₂]; abel
            _ = 0 := by dsimp only [T₁, T₂]; rw [h2z, h2z]; abel
        · simp only [koszulSign_one_one, Units.neg_smul, one_smul, add_mul, sub_mul, neg_mul,
            mul_add, mul_sub, ← mul_assoc]
          simp only [mul_assoc w₀, mul_assoc (D w₀), mul_assoc (D (D w₀))]
          rw [hcA, hcB, hcC, hcD, hc3, hc2]
          calc _ = -(T₁ + T₁) - ((T₂ + T₂) + (T₂ + T₂) + (T₂ + T₂)) := by dsimp only [T₁, T₂]; abel
            _ = 0 := by dsimp only [T₁, T₂]; rw [h2z, h2z]; abel
      · have ha₀ : JSSuperalgebra.toSuper 𝒢 D a ∈ 𝒢 0 := by
          simpa [show (1 : ZMod 2) + 1 = 0 by decide] using ha
        have haa : a * a = 0 := by
          ext; rw [toSuper_mul_eq_jsOp ha, JSSuperalgebra.toSuper_zero, jsOp, koszulSign_one_one,
            Units.neg_smul, one_smul, (commute_of_mem_zero ha₀ _).eq, add_neg_cancel]
        rw [haa, mul_zero, zero_mul, mul_zero]
  super_jordan {i j k a b c} ha hb hc x := by
    induction x using DirectSum.Decomposition.inductionOn (jsGrading R 𝒢 D) with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      have h := congrArg₂ (· + ·) hx₁ hx₂
      simp only [add_mul, smul_add]; convert h using 1 <;> abel
    | @homogeneous pw w =>
      obtain ⟨w, hw⟩ := w
      let hm {p q} {u v} (hu : u ∈ jsGrading R 𝒢 D p) (hv : v ∈ jsGrading R 𝒢 D q) :=
        mul_mem_jsGrading_of_isSuperderivation hD hu hv
      rw [mul_supercomm_jsGrading hD hw (hm (hm ha hc) hb), smul_smul]; ext
      simp only [JSSuperalgebra.toSuper_add, toSuper_units_smul]
      rw [toSuper_mul_eq_jsOp (hm (hm hw ha) hb), toSuper_mul_eq_jsOp (hm hw ha),
        toSuper_mul_eq_jsOp hw, toSuper_mul_eq_jsOp (hm (hm hw hc) hb),
        toSuper_mul_eq_jsOp (hm hw hc), toSuper_mul_eq_jsOp hw,
        toSuper_mul_eq_jsOp (hm (hm ha hc) hb), toSuper_mul_eq_jsOp (hm ha hc),
        toSuper_mul_eq_jsOp ha, toSuper_mul_eq_jsOp (hm hw ha), toSuper_mul_eq_jsOp hw,
        toSuper_mul_eq_jsOp hb, toSuper_mul_eq_jsOp (hm hw hb), toSuper_mul_eq_jsOp hw,
        toSuper_mul_eq_jsOp ha, toSuper_mul_eq_jsOp (hm hw hc), toSuper_mul_eq_jsOp hw,
        toSuper_mul_eq_jsOp ha]
      have hw₀ : JSSuperalgebra.toSuper 𝒢 D w ∈ 𝒢 (pw + 1) := hw
      have ha₀ : JSSuperalgebra.toSuper 𝒢 D a ∈ 𝒢 (i + 1) := ha
      have hb₀ : JSSuperalgebra.toSuper 𝒢 D b ∈ 𝒢 (j + 1) := hb
      have hc₀ : JSSuperalgebra.toSuper 𝒢 D c ∈ 𝒢 (k + 1) := hc
      rw [jsOp_left3 hD j hw₀ ha₀ _ _, jsOp_left3 hD j hw₀ hc₀ _ _, jsOp_left3 hD j ha₀ hc₀ _ _,
        jsOp_pair_pair hD hw₀ ha₀ hb₀ _, jsOp_pair_pair hD hw₀ hb₀ ha₀ _,
        jsOp_pair_pair hD hw₀ hc₀ ha₀ _]
      dsimp only [exprL, exprP]
      simp only [perm_wcba hD _ ha₀ hb₀ hc₀, perm_acbw hD hw₀ ha₀ hb₀ hc₀,
        perm_wbac hD _ _ ha₀ hb₀, perm_wcab hD _ ha₀ hb₀ hc₀]
      rcases eq_zero_or_eq_one pw with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
        · simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero,
            show (1 : ZMod 2) + 1 = 0 by decide, show (2 : ZMod 2) = 0 by decide,
            show (3 : ZMod 2) = 1 by decide, koszulSign_zero_left, koszulSign_zero_right,
            koszulSign_one_one, mul_one, mul_neg, neg_neg, one_smul, Units.neg_smul, smul_add,
            smul_sub, smul_neg]; abel

/-! ### 3. Cantarini–Kac differential simplicity -/

section DifferentialSimplicity
variable (R : Type*) {Γ : Type*} [CommRing R] [Ring Γ] [Algebra R Γ]
variable (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢]

/-- Every graded `D`-invariant two-sided ideal `I` of `Γ` pulls back to a graded two-sided ideal
of `JSSuperalgebra 𝒢 D`. -/
theorem isGradedIdeal_comap_jsGrading {D : Γ →ₗ[R] Γ} (I : Ideal Γ) [I.IsTwoSided]
    (hI_gr : IsGradedSubmodule 𝒢 (I.restrictScalars R)) (hI_D : ∀ x ∈ I, D x ∈ I) :
    BinaryLie.IsGradedIdeal R (jsGrading R 𝒢 D)
      ((I.restrictScalars R).comap (JSSuperalgebra.toSuperLinearEquiv 𝒢 D).toLinearMap) := by
  refine ⟨fun i x hx ↦ ?_, fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · change JSSuperalgebra.toSuper 𝒢 D (proj (jsGrading R 𝒢 D) i x) ∈ I
    rw [proj_jsGrading_apply, JSSuperalgebra.toSuper_of]; exact hI_gr (i + 1) _ hx
  · change JSSuperalgebra.toSuper 𝒢 D (a * x) ∈ I; rw [JSSuperalgebra.toSuper_mul]
    exact sub_mem (add_mem (I.mul_mem_left _ (hI_D _ hx)) (I.mul_mem_left _ hx))
      (I.mul_mem_left _ hx)
  · change JSSuperalgebra.toSuper 𝒢 D (x * a) ∈ I; rw [JSSuperalgebra.toSuper_mul]
    exact sub_mem (add_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ (hI_D _ (hI_gr 1 _ hx))))
      (I.mul_mem_right _ (hI_D _ (hI_gr 0 _ hx)))

/-- Simplicity of `JSSuperalgebra 𝒢 D` implies that `Γ` is nontrivial. -/
theorem nontrivial_of_isSimpleSuperalgebra_jsGrading {D : Γ →ₗ[R] Γ}
    (hS : BinaryLie.IsSimpleSuperalgebra R (jsGrading R 𝒢 D)) : Nontrivial Γ :=
  let ⟨⟨x, y, hxy⟩, _⟩ := hS
  ⟨JSSuperalgebra.toSuper 𝒢 D (x * y), 0, fun h ↦ hxy (JSSuperalgebra.ext 𝒢 D h)⟩

/-- If `JSSuperalgebra 𝒢 D` is simple, then every graded `D`-invariant two-sided ideal `I` of `Γ`
satisfies `I = ⊥ ∨ I = ⊤`. -/
theorem ideal_eq_bot_or_eq_top_of_isGradedSubmodule {D : Γ →ₗ[R] Γ}
    (hS : BinaryLie.IsSimpleSuperalgebra R (jsGrading R 𝒢 D)) (I : Ideal Γ) [I.IsTwoSided]
    (hI_gr : IsGradedSubmodule 𝒢 (I.restrictScalars R)) (hI_D : ∀ x ∈ I, D x ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  let J := (I.restrictScalars R).comap (JSSuperalgebra.toSuperLinearEquiv 𝒢 D).toLinearMap
  rcases hS.2 J (isGradedIdeal_comap_jsGrading R 𝒢 I hI_gr hI_D) with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    have hxJ : JSSuperalgebra.of 𝒢 D x ∈ J := hx
    rw [hbot, Submodule.mem_bot] at hxJ
    rw [Submodule.mem_bot, ← JSSuperalgebra.toSuper_of 𝒢 D x, hxJ, JSSuperalgebra.toSuper_zero]
  · exact Or.inr (eq_top_iff.mpr fun x _ ↦
      (htop ▸ Submodule.mem_top : JSSuperalgebra.of 𝒢 D x ∈ J))

/-- Cantarini–Kac differential simplicity: when `2` is invertible in `R` and `(Γ, 𝒢)` is
supercommutative with odd superderivation `D`, simplicity of `JSSuperalgebra 𝒢 D` implies that
every `D`-invariant two-sided ideal `I` of `Γ` satisfies `I = ⊥ ∨ I = ⊤`. -/
theorem ideal_eq_bot_or_eq_top_of_isSimpleSuperalgebra_jsGrading [Invertible (2 : R)]
    [IsSuperCommutative 𝒢] {D : Γ →ₗ[R] Γ} (hD : IsSuperderivation 𝒢 1 D)
    (hS : BinaryLie.IsSimpleSuperalgebra R (jsGrading R 𝒢 D))
    (I : Ideal Γ) [I.IsTwoSided] (hI_D : ∀ x ∈ I, D x ∈ I) : I = ⊥ ∨ I = ⊤ := by
  let I_R : Submodule R Γ := I.restrictScalars R
  let K_R : Submodule R Γ := I_R.map (proj 𝒢 0) ⊔ I_R.map (proj 𝒢 1)
  have hsub : ∀ i : ZMod 2, I_R.map (proj 𝒢 i) ≤ K_R := fun i ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl; · exact le_sup_left
    · exact le_sup_right
  have hmemK : ∀ {z : Γ}, z ∈ K_R ↔
      proj 𝒢 0 z ∈ I_R.map (proj 𝒢 0) ∧ proj 𝒢 1 z ∈ I_R.map (proj 𝒢 1) := fun {z} ↦ by
    refine ⟨fun hz ↦ ?_, fun ⟨h0, h1⟩ ↦ proj_zero_add_proj_one 𝒢 z ▸ Submodule.add_mem_sup h0 h1⟩
    obtain ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, map_add, proj_proj_self, proj_proj_of_ne 𝒢 (by decide), add_zero,
      proj_proj_of_ne 𝒢 (by decide), proj_proj_self, zero_add]
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  have hhom_K : ∀ {d : ZMod 2} (f : Γ →ₗ[R] Γ), (∀ k x, x ∈ 𝒢 k → f x ∈ 𝒢 (k + d)) →
      (∀ x ∈ I, f x ∈ I) → ∀ {z : Γ}, z ∈ K_R → f z ∈ K_R := fun {d} f hf_deg hf_I {z} hz ↦ by
    have hcomm : ∀ (j : ZMod 2) (a : Γ), f (proj 𝒢 j a) = proj 𝒢 (j + d) (f a) := fun j a ↦ by
      conv_rhs => rw [← proj_zero_add_proj_one 𝒢 a, map_add, map_add]
      rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [proj_of_mem_same 𝒢 (hf_deg 0 _ (proj_mem 𝒢 0 a)),
          proj_of_mem_ne 𝒢 (hf_deg 1 _ (proj_mem 𝒢 1 a)) (fun h ↦ one_ne_zero (add_right_cancel h)),
          add_zero]
      · rw [proj_of_mem_ne 𝒢 (hf_deg 0 _ (proj_mem 𝒢 0 a))
            (fun h ↦ zero_ne_one (add_right_cancel h)),
          proj_of_mem_same 𝒢 (hf_deg 1 _ (proj_mem 𝒢 1 a)), zero_add]
    obtain ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩ := hmemK.mp hz
    rw [show z = proj 𝒢 0 a + proj 𝒢 1 b by rw [ha_eq, hb_eq, proj_zero_add_proj_one],
      map_add, hcomm 0 a, hcomm 1 b]
    exact add_mem (hsub _ ⟨f a, hf_I a ha, rfl⟩) (hsub _ ⟨f b, hf_I b hb, rfl⟩)
  have hmulL (i : ZMod 2) (g : Γ) {z : Γ} (hz : z ∈ K_R) : proj 𝒢 i g * z ∈ K_R :=
    hhom_K (d := i) (LinearMap.mulLeft R (proj 𝒢 i g))
      (fun _ _ hx ↦ by simpa [add_comm] using SetLike.GradedMul.mul_mem (proj_mem 𝒢 i g) hx)
      (fun _ ↦ I.mul_mem_left _) hz
  have hmulR (i : ZMod 2) (g : Γ) {z : Γ} (hz : z ∈ K_R) : z * proj 𝒢 i g ∈ K_R :=
    hhom_K (d := i) (LinearMap.mulRight R (proj 𝒢 i g))
      (fun _ _ hx ↦ SetLike.GradedMul.mul_mem hx (proj_mem 𝒢 i g)) (fun _ ↦ I.mul_mem_right _) hz
  let K : Ideal Γ :=
    { carrier := K_R, add_mem' := K_R.add_mem, zero_mem' := K_R.zero_mem
      smul_mem' := fun g z hz ↦ by
        change g * z ∈ K_R; rw [← proj_zero_add_proj_one 𝒢 g, add_mul]
        exact add_mem (hmulL 0 g hz) (hmulL 1 g hz) }
  let _ : K.IsTwoSided := ⟨fun {z} g hz ↦ by
    change z * g ∈ K_R; rw [← proj_zero_add_proj_one 𝒢 g, mul_add]
    exact add_mem (hmulR 0 g hz) (hmulR 1 g hz)⟩
  have hK_gr : IsGradedSubmodule 𝒢 (K.restrictScalars R) := fun i _ hz ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact hsub 0 (hmemK.mp hz).1
    · exact hsub 1 (hmemK.mp hz).2
  have hK_D : ∀ z ∈ K, D z ∈ K := fun _ hz ↦ hhom_K D (fun _ _ ↦ hD.map_mem) hI_D hz
  rcases ideal_eq_bot_or_eq_top_of_isGradedSubmodule R 𝒢 hS K hK_gr hK_D with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun y hy ↦ ?_)
    have hyK : y ∈ K := hmemK.mpr ⟨⟨y, hy, rfl⟩, ⟨y, hy, rfl⟩⟩; rwa [hbot] at hyK
  · right; obtain ⟨⟨y, hy, hy0⟩, _⟩ := hmemK.mp (htop ▸ Submodule.mem_top : (1 : Γ) ∈ K)
    rw [proj_of_mem_same 𝒢 SetLike.GradedOne.one_mem] at hy0
    have hy_eq : 1 + proj 𝒢 1 y = y := by rw [← hy0]; exact proj_zero_add_proj_one 𝒢 y
    have h1_eq : (1 + proj 𝒢 1 y) * (1 - proj 𝒢 1 y) = 1 := by
      rw [add_mul, one_mul, mul_sub, mul_one,
        mul_self_eq_zero_of_mem_one (R := R) (proj_mem 𝒢 1 y), sub_zero, sub_add_cancel]
    rw [Ideal.eq_top_iff_one, ← h1_eq, hy_eq]; exact I.mul_mem_right _ hy

/-- Combined differential simplicity theorem: if `2` is invertible in `R` and `JSSuperalgebra 𝒢 D`
is a simple superalgebra, then `Γ` is nontrivial and differentially simple. -/
theorem differentiallySimple_of_isSimpleSuperalgebra_jsGrading [Invertible (2 : R)]
    [IsSuperCommutative 𝒢] {D : Γ →ₗ[R] Γ} (hD : IsSuperderivation 𝒢 1 D)
    (hS : BinaryLie.IsSimpleSuperalgebra R (jsGrading R 𝒢 D)) :
    Nontrivial Γ ∧ ∀ (I : Ideal Γ) [I.IsTwoSided], (∀ x ∈ I, D x ∈ I) → I = ⊥ ∨ I = ⊤ :=
  ⟨nontrivial_of_isSimpleSuperalgebra_jsGrading R 𝒢 hS,
    fun I _ hI_D ↦ ideal_eq_bot_or_eq_top_of_isSimpleSuperalgebra_jsGrading R 𝒢 hD hS I hI_D⟩
end DifferentialSimplicity

/-! ### 4. Non-unitality of `JS(Γ, D)` -/

/-- When `2` is invertible in `R`, `(Γ, 𝒢)` is an associative supercommutative `R`-superalgebra,
and `D` is a nonzero odd superderivation of `Γ`, `JSSuperalgebra 𝒢 D` is not unital. -/
theorem not_isUnital_jsSuperalgebra (R : Type*) {Γ : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring Γ] [Algebra R Γ] (𝒢 : ZMod 2 → Submodule R Γ) [GradedAlgebra 𝒢]
    [IsSuperCommutative 𝒢] {D : Γ →ₗ[R] Γ} (hD : IsSuperderivation 𝒢 1 D) (hD_ne : D ≠ 0) :
    ¬ IsUnital (JSSuperalgebra 𝒢 D) := by
  rintro ⟨⟨e, he⟩⟩
  have hJ : IsJordanSuperalgebra R (jsGrading R 𝒢 D) := isJordanSuperalgebra_jsGrading R 𝒢 hD
  have he₀ : JSSuperalgebra.toSuper 𝒢 D e ∈ 𝒢 1 := by
    simpa using mem_zero_of_isTwoSidedUnit (jsGrading R 𝒢 D)
      (fun _ _ _ _ ha hb ↦ hJ.mul_mem_grading ha hb) he
  set e₀ : Γ := JSSuperalgebra.toSuper 𝒢 D e
  have hx_eq : ∀ x : Γ, x = e₀ * D x + D e₀ * x := fun x ↦ by
    have hmul := (he (JSSuperalgebra.of 𝒢 D x)).1
    rw [show e = JSSuperalgebra.of 𝒢 D e₀ from (JSSuperalgebra.of_toSuper 𝒢 D e).symm,
      JSSuperalgebra.of_mul_of_of_mem 𝒢 D (i := 0) (by simpa using he₀),
      koszulSign_zero_right, one_smul] at hmul
    exact (congrArg (JSSuperalgebra.toSuper 𝒢 D) hmul).symm
  have hDe₀ : D e₀ ∈ 𝒢 0 := by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hD.map_mem he₀
  have he₀_two : e₀ = (2 : R) • (e₀ * D e₀) := by
    conv_lhs => rw [hx_eq e₀]
    rw [(commute_of_mem_zero hDe₀ e₀).eq, two_smul]
  have heDe : e₀ * D e₀ = ⅟(2 : R) • e₀ := by
    rw [← one_smul R (e₀ * D e₀), ← invOf_mul_self (2 : R), mul_smul, ← he₀_two]
  have he₀_mul_zero : ∀ x : Γ, e₀ * x = 0 := fun x ↦ by
    have h1 : e₀ * x = ⅟(2 : R) • (e₀ * x) := by
      conv_lhs => rw [hx_eq x]
      rw [mul_add, ← mul_assoc, mul_self_eq_zero_of_mem_one (R := R) he₀, zero_mul, zero_add,
        ← mul_assoc, heDe, smul_mul_assoc]
    have h2 : (2 : R) • (e₀ * x) = e₀ * x := by
      conv_lhs => rhs; rw [h1]
      rw [smul_smul, mul_invOf_self, one_smul]
    rw [two_smul] at h2; simpa using congrArg (· - e₀ * x) h2
  have he₀_zero : e₀ = 0 := by rw [he₀_two, he₀_mul_zero (D e₀), smul_zero]
  have hΓ_zero : ∀ x : Γ, x = 0 := fun x ↦ by
    rw [hx_eq x, he₀_zero, zero_mul, map_zero, zero_mul, add_zero]
  exact hD_ne (LinearMap.ext fun x ↦ by rw [hΓ_zero (D x), LinearMap.zero_apply])

/-! ### 5. Concrete intended-domain witness over `ℚ` -/

/-- Grassmann polynomial superalgebra `ℚ[X][ξ]/(ξ²)` realized as `DualNumber (Polynomial ℚ)`. -/
abbrev GrassmannPoly : Type := DualNumber (Polynomial ℚ)
/-- Canonical `ℚ`-linear equivalence `GrassmannPoly ≃ₗ[ℚ] ℚ[X] × ℚ[X]`. -/
noncomputable def grassmannPolyToProd : GrassmannPoly ≃ₗ[ℚ] Polynomial ℚ × Polynomial ℚ :=
  { toFun := fun p ↦ (p.fst, p.snd), invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
    left_inv := fun p ↦ p.inl_fst_add_inr_snd_eq, right_inv := fun _ ↦ by ext <;> simp
    map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
/-- Canonical `ZMod 2`-grading on `GrassmannPoly` pulled back from `prodGrading ℚ ℚ[X] ℚ[X]`. -/
noncomputable def grassmannPolyGrading : ZMod 2 → Submodule ℚ GrassmannPoly :=
  comapGrading (prodGrading ℚ (Polynomial ℚ) (Polynomial ℚ)) grassmannPolyToProd
/-- Definitional unfolding of `grassmannPolyGrading`. -/
theorem grassmannPolyGrading_def : grassmannPolyGrading =
    comapGrading (prodGrading ℚ (Polynomial ℚ) (Polynomial ℚ)) grassmannPolyToProd := rfl
/-- Membership in `grassmannPolyGrading 0` means vanishing odd coordinate. -/
@[simp, grind =] theorem mem_grassmannPolyGrading_zero_iff {p : GrassmannPoly} :
    p ∈ grassmannPolyGrading 0 ↔ p.snd = 0 := by simp [grassmannPolyGrading, grassmannPolyToProd]
/-- Membership in `grassmannPolyGrading 1` means vanishing even coordinate. -/
@[simp, grind =] theorem mem_grassmannPolyGrading_one_iff {p : GrassmannPoly} :
    p ∈ grassmannPolyGrading 1 ↔ p.fst = 0 := by simp [grassmannPolyGrading, grassmannPolyToProd]
/-- `GradedAlgebra` instance on `grassmannPolyGrading` pulled back from `prodGrading`. -/
noncomputable instance instGradedAlgebraGrassmannPoly : GradedAlgebra grassmannPolyGrading :=
  { instDecompositionComapGrading (prodGrading ℚ (Polynomial ℚ) (Polynomial ℚ))
      grassmannPolyToProd with
    one_mem := mem_grassmannPolyGrading_zero_iff.mpr (TrivSqZeroExt.snd_one (R := Polynomial ℚ))
    mul_mem := fun {i j p q} hp hq ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [mem_grassmannPolyGrading_zero_iff.mp hp, mem_grassmannPolyGrading_zero_iff.mp hq]
      · simp [mem_grassmannPolyGrading_one_iff.mp hq]
      · simp [mem_grassmannPolyGrading_one_iff.mp hp]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide]
        simp [mem_grassmannPolyGrading_one_iff.mp hp, mem_grassmannPolyGrading_one_iff.mp hq] }
private lemma proj_grassmannPolyGrading_zero (p : GrassmannPoly) :
    proj grassmannPolyGrading 0 p = TrivSqZeroExt.inl p.fst := by
  have h0 : (TrivSqZeroExt.inl p.fst : GrassmannPoly) ∈ grassmannPolyGrading 0 := by simp
  have h1 : (TrivSqZeroExt.inr p.snd : GrassmannPoly) ∈ grassmannPolyGrading 1 := by simp
  conv_lhs => rw [← p.inl_fst_add_inr_snd_eq]
  rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
private lemma proj_grassmannPolyGrading_one (p : GrassmannPoly) :
    proj grassmannPolyGrading 1 p = TrivSqZeroExt.inr p.snd := by
  have h0 : (TrivSqZeroExt.inl p.fst : GrassmannPoly) ∈ grassmannPolyGrading 0 := by simp
  have h1 : (TrivSqZeroExt.inr p.snd : GrassmannPoly) ∈ grassmannPolyGrading 1 := by simp
  conv_lhs => rw [← p.inl_fst_add_inr_snd_eq]
  rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]
/-- `GrassmannPoly` is Koszul supercommutative with respect to `grassmannPolyGrading`. -/
instance instIsSuperCommutativeGrassmannPoly : IsSuperCommutative grassmannPolyGrading where
  mul_comm_koszul i j p q hp hq := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [mul_comm p q]
    · simp [mul_comm p q]
    · simp [mul_comm p q]
    · rw [mem_grassmannPolyGrading_one_iff] at hp hq; apply TrivSqZeroExt.ext <;> simp [hp, hq]
/-- The odd superderivation `D(f, g) = (g, f.derivative)` (`∂_ξ + ξ ∂_X`) on `GrassmannPoly`. -/
noncomputable def grassmannPolyDeriv : GrassmannPoly →ₗ[ℚ] GrassmannPoly :=
  { toFun := fun p ↦ TrivSqZeroExt.inl p.snd + TrivSqZeroExt.inr p.fst.derivative
    map_add' := fun _ _ ↦ by apply TrivSqZeroExt.ext <;> simp [map_add Polynomial.derivative]
    map_smul' := fun _ _ ↦ by apply TrivSqZeroExt.ext <;> simp }
/-- First coordinate of `grassmannPolyDeriv p`. -/
@[simp, grind =] theorem fst_grassmannPolyDeriv (p : GrassmannPoly) :
    (grassmannPolyDeriv p).fst = p.snd := by simp [grassmannPolyDeriv]
/-- Second coordinate of `grassmannPolyDeriv p`. -/
@[simp, grind =] theorem snd_grassmannPolyDeriv (p : GrassmannPoly) :
    (grassmannPolyDeriv p).snd = p.fst.derivative := by simp [grassmannPolyDeriv]
/-- `grassmannPolyDeriv` is nonzero. -/
theorem grassmannPolyDeriv_ne_zero : grassmannPolyDeriv ≠ 0 := fun h ↦ by
  have h1 := congrArg TrivSqZeroExt.fst (LinearMap.congr_fun h (TrivSqZeroExt.inr 1)); simp at h1
/-- `grassmannPolyDeriv` is an odd (`ZMod 2`-degree `1`) superderivation of `GrassmannPoly`. -/
theorem isSuperderivation_grassmannPolyDeriv :
    IsSuperderivation grassmannPolyGrading 1 grassmannPolyDeriv := by
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i p hp ↦ ?_, fun i p hp q ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [mem_grassmannPolyGrading_zero_iff.mp hp]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [mem_grassmannPolyGrading_one_iff.mp hp]
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · apply TrivSqZeroExt.ext <;>
        simp [mem_grassmannPolyGrading_zero_iff.mp hp, Polynomial.derivative_mul]
    · apply TrivSqZeroExt.ext <;> simp [mem_grassmannPolyGrading_one_iff.mp hp]

/-- Over `ℚ`, the Jordan superalgebra `JS(ℚ[X][ξ]/(ξ²), ∂_ξ + ξ ∂_X)` is a simple superalgebra. -/
theorem isSimpleSuperalgebra_js_grassmannPoly :
    BinaryLie.IsSimpleSuperalgebra ℚ (jsGrading ℚ grassmannPolyGrading grassmannPolyDeriv) := by
  let wrap := JSSuperalgebra.of grassmannPolyGrading grassmannPolyDeriv
  let ev (g : Polynomial ℚ) : GrassmannPoly := TrivSqZeroExt.inr g
  let od (f : Polynomial ℚ) : GrassmannPoly := TrivSqZeroExt.inl f
  have hmul_eo (g f : Polynomial ℚ) : wrap (ev g) * wrap (od f) = wrap (od (g * f)) := by
    rw [JSSuperalgebra.of_mul_of_of_mem _ _ (by simp [ev] : ev g ∈ grassmannPolyGrading (0 + 1))]
    congr 1; apply TrivSqZeroExt.ext <;> simp [ev, od]
  have hmul_1o (f : Polynomial ℚ) : wrap (od 1) * wrap (od f) = wrap (ev f.derivative) := by
    have h1 : od 1 ∈ grassmannPolyGrading (1 + 1) := by
      rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [od]
    rw [JSSuperalgebra.of_mul_of_of_mem _ _ h1]; congr 1; apply TrivSqZeroExt.ext <;> simp [ev, od]
  have hmul_ee (g : Polynomial ℚ) : wrap (ev 1) * wrap (ev g) = wrap (ev (2 * g)) := by
    rw [JSSuperalgebra.of_mul_of_of_mem _ _ (by simp [ev] : ev 1 ∈ grassmannPolyGrading (0 + 1))]
    congr 1; apply TrivSqZeroExt.ext <;> simp [ev, two_mul]
  refine ⟨⟨wrap (ev 1), wrap (od 1), fun h ↦ ?_⟩, fun J hJ ↦ ?_⟩
  · rw [hmul_eo, one_mul] at h
    have h1 := congrArg (fun x ↦ (JSSuperalgebra.toSuper _ _ x).fst) h; simp [wrap, od] at h1
  · by_cases hbot : J = ⊥
    · exact Or.inl hbot
    · right; obtain ⟨z, hzJ, hz0⟩ := (Submodule.ne_bot_iff J).mp hbot
      set p := JSSuperalgebra.toSuper grassmannPolyGrading grassmannPolyDeriv z
      have hp0_mem : wrap (ev p.snd) ∈ J := by
        have h := hJ.1 0 z hzJ
        rwa [proj_jsGrading_apply, zero_add, proj_grassmannPolyGrading_one] at h
      have hp1_mem : wrap (od p.fst) ∈ J := by
        have h := hJ.1 1 z hzJ
        rwa [proj_jsGrading_apply, show (1 : ZMod 2) + 1 = 0 by decide,
          proj_grassmannPolyGrading_zero] at h
      have hex_odd : ∃ f : Polynomial ℚ, f ≠ 0 ∧ wrap (od f) ∈ J := by
        by_cases hf : p.fst ≠ 0
        · exact ⟨p.fst, hf, hp1_mem⟩
        · push Not at hf
          have hg : p.snd ≠ 0 := fun hg ↦ hz0 (JSSuperalgebra.ext _ _ (TrivSqZeroExt.ext hf hg))
          exact ⟨p.snd, hg, by simpa [hmul_eo] using hJ.2.2 _ hp0_mem (wrap (od 1))⟩
      have hdesc : ∀ n : ℕ, ∀ f : Polynomial ℚ, f.natDegree ≤ n → f ≠ 0 →
          wrap (od f) ∈ J → wrap (od 1) ∈ J := by
        intro n; induction n with
        | zero =>
          intro f hdeg hf hfJ; set c := f.coeff 0
          have hfC : f = Polynomial.C c :=
            Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
          have hc0 : c ≠ 0 := fun hc ↦ hf (by rw [hfC, hc, Polynomial.C_0])
          have heq : c⁻¹ • wrap (od f) = wrap (od 1) := JSSuperalgebra.ext _ _ <|
            TrivSqZeroExt.ext (by
              dsimp only [wrap, od]
              simp only [JSSuperalgebra.toSuper_smul, JSSuperalgebra.toSuper_of,
                TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_inl]
              rw [hfC, Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0,
                Polynomial.C_1]) (by simp [wrap, od])
          exact heq ▸ J.smul_mem c⁻¹ hfJ
        | succ n ih =>
          intro f hdeg hf hfJ
          by_cases hle : f.natDegree ≤ n
          · exact ih f hle hf hfJ
          · have hdeg_eq : f.natDegree = n + 1 := Nat.le_antisymm hdeg (Nat.not_le.mp hle)
            have hdf_ne : f.derivative ≠ 0 := fun hdf ↦ by
              have hcoeff := congrArg (fun q : Polynomial ℚ ↦ q.coeff n) hdf
              rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
              have hlead : f.coeff (n + 1) ≠ 0 := by
                rw [← hdeg_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hf
              exact mul_ne_zero hlead (Nat.cast_add_one_ne_zero n) hcoeff
            have hdf_deg : f.derivative.natDegree ≤ n := by
              have hlt := Polynomial.natDegree_derivative_lt (p := f) (by omega); omega
            have hdfJ1 : wrap (ev f.derivative) ∈ J := by
              simpa [hmul_1o] using hJ.2.1 (wrap (od 1)) _ hfJ
            exact ih f.derivative hdf_deg hdf_ne
              (by simpa [hmul_eo] using hJ.2.2 _ hdfJ1 (wrap (od 1)))
      obtain ⟨f₀, hf₀_ne, hf₀J⟩ := hex_odd
      have hone_odd : wrap (od 1) ∈ J := hdesc f₀.natDegree f₀ le_rfl hf₀_ne hf₀J
      have hone_even : wrap (ev 1) ∈ J := by
        simpa [hmul_1o, Polynomial.derivative_X] using hJ.2.2 _ hone_odd (wrap (od Polynomial.X))
      refine eq_top_iff.mpr fun x _ ↦ ?_
      set q := JSSuperalgebra.toSuper grassmannPolyGrading grassmannPolyDeriv x
      have hq_odd : wrap (od q.fst) ∈ J := by
        simpa [hmul_eo, one_mul] using hJ.2.2 _ hone_even (wrap (od q.fst))
      have h2q : wrap (ev (2 * q.snd)) ∈ J := by
        simpa [hmul_ee] using hJ.2.2 _ hone_even (wrap (ev q.snd))
      have hq_even : wrap (ev q.snd) ∈ J := by
        have heq : (2⁻¹ : ℚ) • wrap (ev (2 * q.snd)) = wrap (ev q.snd) :=
          JSSuperalgebra.ext _ _ <| TrivSqZeroExt.ext (by simp [wrap, ev]) (by
            dsimp only [wrap, ev]
            simp only [JSSuperalgebra.toSuper_smul, JSSuperalgebra.toSuper_of,
              TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr]
            rw [show (2 : Polynomial ℚ) * q.snd = (2 : ℚ) • q.snd by
              rw [Polynomial.smul_eq_C_mul, map_ofNat], smul_smul]; norm_num)
        exact heq ▸ J.smul_mem (2⁻¹ : ℚ) h2q
      exact JSSuperalgebra.ext _ _ q.inl_fst_add_inr_snd_eq ▸ add_mem hq_odd hq_even

/-- Combined intended-domain `ℚ`-witness for `JS(Γ, D)` on `Γ = ℚ[X][ξ]/(ξ²)` with
`D = ∂_ξ + ξ ∂_X`: `D` is a nonzero odd superderivation, and `JS(Γ, D)` is simultaneously a
Jordan superalgebra, a simple superalgebra, and non-unital. -/
theorem witness_js_rat :
    grassmannPolyDeriv ≠ 0 ∧
      IsSuperderivation grassmannPolyGrading 1 grassmannPolyDeriv ∧
      IsJordanSuperalgebra ℚ (jsGrading ℚ grassmannPolyGrading grassmannPolyDeriv) ∧
      BinaryLie.IsSimpleSuperalgebra ℚ (jsGrading ℚ grassmannPolyGrading grassmannPolyDeriv) ∧
      ¬ IsUnital (JSSuperalgebra grassmannPolyGrading grassmannPolyDeriv) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨grassmannPolyDeriv_ne_zero, isSuperderivation_grassmannPolyDeriv,
    isJordanSuperalgebra_jsGrading ℚ grassmannPolyGrading isSuperderivation_grassmannPolyDeriv,
    isSimpleSuperalgebra_js_grassmannPoly,
    not_isUnital_jsSuperalgebra ℚ grassmannPolyGrading isSuperderivation_grassmannPolyDeriv
      grassmannPolyDeriv_ne_zero⟩

end Papers.arxiv_1007_2772
