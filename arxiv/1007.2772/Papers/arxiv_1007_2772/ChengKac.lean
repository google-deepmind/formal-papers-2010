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

public import Papers.arxiv_1007_2772.JordanSuperalgebra
public import Papers.arxiv_1007_2772.OddCurveModule

/-!
# The Cheng–Kac Jordan Superalgebra and Its Generalized Simple Subsuperalgebra

This module formalizes the Cheng–Kac Jordan superalgebra $CK(\Gamma, D)$, its differential
simplicity criterion, the generalized Cheng–Kac subsuperalgebra $GCK(A, \Delta) \le CK(\Gamma, D)$
over the coordinate curve algebra $\Gamma = F[x, y] / (x^2 + y^4 - 1)$, and the simplicity and
unitality of $GCK(A, \Delta)$ over any field $F$ of characteristic zero (`arXiv:1007.2772`),
proved in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-1007.2772».CKQuad`, `Papers.«arxiv-1007.2772».ChengKac`,
  `Papers.«arxiv-1007.2772».chengKacGrading`: four-component coordinate tuples, the Cheng–Kac
  superalgebra $CK(\Gamma, D) = J_0 \oplus J_1$, its `ZMod 2`-grading, and its `NonAssocRing`
  multiplication table.
- `Papers.«arxiv-1007.2772».ChengKac.even0`, `Papers.«arxiv-1007.2772».ChengKac.w`,
  `Papers.«arxiv-1007.2772».ChengKac.odd0`, `Papers.«arxiv-1007.2772».ChengKac.x`,
  `Papers.«arxiv-1007.2772».ChengKac.xCross`: canonical summand embeddings into
  $J_0 = \Gamma \oplus w_1 \Gamma \oplus w_2 \Gamma \oplus w_3 \Gamma$ and
  $J_1 = \overline{\Gamma} \oplus x_1 \overline{\Gamma} \oplus x_2 \overline{\Gamma} \oplus
  x_3 \overline{\Gamma}$ together with summand multiplication formulas.
- `Papers.«arxiv-1007.2772».instIsJordanSuperalgebraChengKac`: $CK(\Gamma, D)$ is a Jordan
  superalgebra over any commutative base ring $R$ and commutative $R$-algebra $\Gamma$.
- `Papers.«arxiv-1007.2772».isSimpleSuperalgebra_chengKac_iff`: $CK(\Gamma, D)$ is a simple
  superalgebra if and only if $(\Gamma, D)$ is a differentially simple ring.
- `Papers.«arxiv-1007.2772».genChengKac`, `Papers.«arxiv-1007.2772».isUnital_genChengKac`: the
  generalized Cheng–Kac subsuperalgebra
  $GCK(A, \Delta) = (A \oplus w_1 A \oplus w_2 A \oplus w_3 A) \oplus
  (\overline{M} \oplus x_1 \overline{M} \oplus x_2 \overline{M} \oplus x_3 \overline{M})$ inside
  $CK(\Gamma, D)$ and its unitality.
- `Papers.«arxiv-1007.2772».gckEven0`, `Papers.«arxiv-1007.2772».gckW`,
  `Papers.«arxiv-1007.2772».gckOdd0`, `Papers.«arxiv-1007.2772».gckX`,
  `Papers.«arxiv-1007.2772».gckEven_decomp`, `Papers.«arxiv-1007.2772».gckOdd_decomp`: canonical
  summand embeddings and direct-sum decompositions of $GCK(A, \Delta)_0$ and $GCK(A, \Delta)_1$.
- `Papers.«arxiv-1007.2772».isSimpleSuperalgebra_genChengKac`,
  `Papers.«arxiv-1007.2772».theorem2_genChengKac`,
  `Papers.«arxiv-1007.2772».genChengKac_rat_witness`: over any field $F$ of characteristic zero,
  $GCK(A, \Delta)$ is a simple unital Jordan superalgebra, instantiated over $\mathbb{Q}$.

## Source correspondence

- `main.tex`, lines 1285–1353: construction and multiplication table
  of the Cheng–Kac superalgebra $CK(\Gamma, D)$ (`CKQuad`, `ChengKac`, `chengKacGrading`,
  `even0_mul_even0`, `even0_mul_w`, `w_mul_w_same`, `w_mul_w_ne`, `even0_mul_odd0`, `even0_mul_x`,
  `w_mul_odd0`, `w_mul_x`, `odd0_mul_odd0`, `odd0_mul_x`, `x_mul_odd0`, `x_mul_x`).
- `main.tex`, lines 1354–1364: Jordan superalgebra axioms and
  $D$-simplicity criterion for $CK(\Gamma, D)$ (`instIsJordanSuperalgebraChengKac`,
  `isSimpleSuperalgebra_chengKac_iff`).
- `main.tex`, lines 1365–1452: generalized Cheng–Kac subsuperalgebra
  $GCK(A, \Delta)$ and Theorem 2 (`genChengKac`, `mem_genChengKac_iff`, `isUnital_genChengKac`,
  `gckEven0`, `gckW`, `gckOdd0`, `gckX`, `gckEven_decomp`, `gckOdd_decomp`,
  `isSimpleSuperalgebra_genChengKac`, `theorem2_genChengKac`, `genChengKac_rat_witness`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1007_2772

open Superalgebra

/-! ### 1. Four-component coordinate tuples `CKQuad Γ` -/

/-- Four-component coordinate tuple `(c0, c1, c2, c3)` over `Γ`, modeling each homogeneous space
`Γ ⊕ w₁ Γ ⊕ w₂ Γ ⊕ w₃ Γ` and `Γ̄ ⊕ x₁ Γ̄ ⊕ x₂ Γ̄ ⊕ x₃ Γ̄` of the Cheng–Kac superalgebra. -/
@[ext]
structure CKQuad (Γ : Type*) where
  /-- Coordinate along the first direct summand (`1` or `1̄`). -/
  c0 : Γ
  /-- Coordinate along the second direct summand (`w₁` or `x₁`). -/
  c1 : Γ
  /-- Coordinate along the third direct summand (`w₂` or `x₂`). -/
  c2 : Γ
  /-- Coordinate along the fourth direct summand (`w₃` or `x₃`). -/
  c3 : Γ

namespace CKQuad

section AddCommGroup
variable {Γ : Type*} [AddCommGroup Γ]

/-- Componentwise additive commutative group structure on `CKQuad Γ`. -/
instance instAddCommGroup : AddCommGroup (CKQuad Γ) where
  zero := ⟨0, 0, 0, 0⟩
  add p q := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3⟩
  neg p := ⟨-p.c0, -p.c1, -p.c2, -p.c3⟩
  sub p q := ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3⟩
  nsmul n p := ⟨n • p.c0, n • p.c1, n • p.c2, n • p.c3⟩
  zsmul n p := ⟨n • p.c0, n • p.c1, n • p.c2, n • p.c3⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- First coordinate of `0 : CKQuad Γ`. -/
@[simp, grind =] theorem c0_zero : (0 : CKQuad Γ).c0 = 0 := by rfl
/-- Second coordinate of `0 : CKQuad Γ`. -/
@[simp, grind =] theorem c1_zero : (0 : CKQuad Γ).c1 = 0 := by rfl
/-- Third coordinate of `0 : CKQuad Γ`. -/
@[simp, grind =] theorem c2_zero : (0 : CKQuad Γ).c2 = 0 := by rfl
/-- Fourth coordinate of `0 : CKQuad Γ`. -/
@[simp, grind =] theorem c3_zero : (0 : CKQuad Γ).c3 = 0 := by rfl
/-- First coordinate of `p + q`. -/
@[simp, grind =] theorem c0_add (p q : CKQuad Γ) : (p + q).c0 = p.c0 + q.c0 := by rfl
/-- Second coordinate of `p + q`. -/
@[simp, grind =] theorem c1_add (p q : CKQuad Γ) : (p + q).c1 = p.c1 + q.c1 := by rfl
/-- Third coordinate of `p + q`. -/
@[simp, grind =] theorem c2_add (p q : CKQuad Γ) : (p + q).c2 = p.c2 + q.c2 := by rfl
/-- Fourth coordinate of `p + q`. -/
@[simp, grind =] theorem c3_add (p q : CKQuad Γ) : (p + q).c3 = p.c3 + q.c3 := by rfl
/-- First coordinate of `-p`. -/
@[simp, grind =] theorem c0_neg (p : CKQuad Γ) : (-p).c0 = -p.c0 := by rfl
/-- Second coordinate of `-p`. -/
@[simp, grind =] theorem c1_neg (p : CKQuad Γ) : (-p).c1 = -p.c1 := by rfl
/-- Third coordinate of `-p`. -/
@[simp, grind =] theorem c2_neg (p : CKQuad Γ) : (-p).c2 = -p.c2 := by rfl
/-- Fourth coordinate of `-p`. -/
@[simp, grind =] theorem c3_neg (p : CKQuad Γ) : (-p).c3 = -p.c3 := by rfl
/-- First coordinate of `p - q`. -/
@[simp, grind =] theorem c0_sub (p q : CKQuad Γ) : (p - q).c0 = p.c0 - q.c0 := by rfl
/-- Second coordinate of `p - q`. -/
@[simp, grind =] theorem c1_sub (p q : CKQuad Γ) : (p - q).c1 = p.c1 - q.c1 := by rfl
/-- Third coordinate of `p - q`. -/
@[simp, grind =] theorem c2_sub (p q : CKQuad Γ) : (p - q).c2 = p.c2 - q.c2 := by rfl
/-- Fourth coordinate of `p - q`. -/
@[simp, grind =] theorem c3_sub (p q : CKQuad Γ) : (p - q).c3 = p.c3 - q.c3 := by rfl

end AddCommGroup

section Module
variable {R Γ : Type*} [Semiring R] [AddCommGroup Γ] [Module R Γ]

/-- Componentwise `R`-module structure on `CKQuad Γ`. -/
instance instModule : Module R (CKQuad Γ) where
  smul r p := ⟨r • p.c0, r • p.c1, r • p.c2, r • p.c3⟩
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- First coordinate of `r • p`. -/
@[simp, grind =] theorem c0_smul (r : R) (p : CKQuad Γ) : (r • p).c0 = r • p.c0 := by rfl
/-- Second coordinate of `r • p`. -/
@[simp, grind =] theorem c1_smul (r : R) (p : CKQuad Γ) : (r • p).c1 = r • p.c1 := by rfl
/-- Third coordinate of `r • p`. -/
@[simp, grind =] theorem c2_smul (r : R) (p : CKQuad Γ) : (r • p).c2 = r • p.c2 := by rfl
/-- Fourth coordinate of `r • p`. -/
@[simp, grind =] theorem c3_smul (r : R) (p : CKQuad Γ) : (r • p).c3 = r • p.c3 := by rfl

end Module

end CKQuad

/-! ### 2. Carrier, constructors, grading, and multiplication of `CK(Γ, D)` -/

/-- The Cheng–Kac superalgebra `CK(Γ, D) = J₀ ⊕ J₁` over a commutative `R`-algebra `Γ` equipped
with an `R`-derivation `D : Derivation R Γ Γ`, with even part `J₀ = Γ ⊕ w₁ Γ ⊕ w₂ Γ ⊕ w₃ Γ` and
odd part `J₁ = Γ̄ ⊕ x₁ Γ̄ ⊕ x₂ Γ̄ ⊕ x₃ Γ̄`. -/
@[expose]
def ChengKac {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]
    (_D : Derivation R Γ Γ) : Type _ :=
  CKQuad Γ × CKQuad Γ

namespace ChengKac

section Basic
variable {R Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]

/-- Constructs an element of `ChengKac D` from its even and odd 4-component tuples. -/
@[expose] def mk (D : Derivation R Γ Γ) (e o : CKQuad Γ) : ChengKac D := (e, o)
/-- Even 4-component tuple `p.1 ∈ J₀` of an element `p : ChengKac D`. -/
@[expose] def evenPart {D : Derivation R Γ Γ} (p : ChengKac D) : CKQuad Γ := p.1
/-- Odd 4-component tuple `p.2 ∈ J₁` of an element `p : ChengKac D`. -/
@[expose] def oddPart {D : Derivation R Γ Γ} (p : ChengKac D) : CKQuad Γ := p.2

/-- Even part of `mk D e o`. -/
@[simp, grind =] theorem evenPart_mk (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (mk D e o).evenPart = e := by rfl
/-- Odd part of `mk D e o`. -/
@[simp, grind =] theorem oddPart_mk (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (mk D e o).oddPart = o := by rfl
/-- Reconstructing `p : ChengKac D` from `p.evenPart` and `p.oddPart`. -/
@[simp] theorem mk_evenPart_oddPart {D : Derivation R Γ Γ} (p : ChengKac D) :
    mk D p.evenPart p.oddPart = p := by rfl
/-- Extensionality for `ChengKac D` via its even and odd 4-tuples. -/
@[ext] theorem ext {D : Derivation R Γ Γ} {p q : ChengKac D}
    (he : p.evenPart = q.evenPart) (ho : p.oddPart = q.oddPart) : p = q := Prod.ext he ho

/-- Additive commutative group structure on `ChengKac D` inherited from `CKQuad Γ × CKQuad Γ`. -/
instance instAddCommGroup (D : Derivation R Γ Γ) : AddCommGroup (ChengKac D) :=
  inferInstanceAs (AddCommGroup (CKQuad Γ × CKQuad Γ))
/-- `R`-module structure on `ChengKac D` inherited from `CKQuad Γ × CKQuad Γ`. -/
instance instModule (D : Derivation R Γ Γ) : Module R (ChengKac D) :=
  inferInstanceAs (Module R (CKQuad Γ × CKQuad Γ))

/-- Even part of `0 : ChengKac D`. -/
@[simp, grind =] theorem evenPart_zero (D : Derivation R Γ Γ) : (0 : ChengKac D).evenPart = 0 := by
  rfl
/-- Odd part of `0 : ChengKac D`. -/
@[simp, grind =] theorem oddPart_zero (D : Derivation R Γ Γ) : (0 : ChengKac D).oddPart = 0 := by
  rfl
/-- Even part of `p + q`. -/
@[simp, grind =] theorem evenPart_add {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p + q).evenPart = p.evenPart + q.evenPart := by rfl
/-- Odd part of `p + q`. -/
@[simp, grind =] theorem oddPart_add {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p + q).oddPart = p.oddPart + q.oddPart := by rfl
/-- Even part of `-p`. -/
@[simp, grind =] theorem evenPart_neg {D : Derivation R Γ Γ} (p : ChengKac D) :
    (-p).evenPart = -p.evenPart := by rfl
/-- Odd part of `-p`. -/
@[simp, grind =] theorem oddPart_neg {D : Derivation R Γ Γ} (p : ChengKac D) :
    (-p).oddPart = -p.oddPart := by rfl
/-- Even part of `p - q`. -/
@[simp, grind =] theorem evenPart_sub {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p - q).evenPart = p.evenPart - q.evenPart := by rfl
/-- Odd part of `p - q`. -/
@[simp, grind =] theorem oddPart_sub {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p - q).oddPart = p.oddPart - q.oddPart := by rfl
/-- Even part of `r • p`. -/
@[simp, grind =] theorem evenPart_smul {D : Derivation R Γ Γ} (r : R) (p : ChengKac D) :
    (r • p).evenPart = r • p.evenPart := by rfl
/-- Odd part of `r • p`. -/
@[simp, grind =] theorem oddPart_smul {D : Derivation R Γ Γ} (r : R) (p : ChengKac D) :
    (r • p).oddPart = r • p.oddPart := by rfl

/-- Embedding `a ↦ a ∈ Γ ⊆ J₀` into the first even direct summand of `ChengKac D`. -/
def even0 (D : Derivation R Γ Γ) (a : Γ) : ChengKac D := mk D ⟨a, 0, 0, 0⟩ 0

/-- Embedding `a ↦ w_{i+1} a ∈ J₀` (`i : Fin 3`) into the `(i + 1)`-th `w`-summand of
`ChengKac D`. -/
def w (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) : ChengKac D :=
  if i = 0 then mk D ⟨0, a, 0, 0⟩ 0
  else if i = 1 then mk D ⟨0, 0, a, 0⟩ 0
  else mk D ⟨0, 0, 0, a⟩ 0

/-- Embedding `a ↦ ā ∈ Γ̄ ⊆ J₁` into the first odd direct summand of `ChengKac D`. -/
def odd0 (D : Derivation R Γ Γ) (a : Γ) : ChengKac D := mk D 0 ⟨a, 0, 0, 0⟩

/-- Embedding `a ↦ x_{i+1} ā ∈ J₁` (`i : Fin 3`) into the `(i + 1)`-th `x`-summand of
`ChengKac D`. -/
def x (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) : ChengKac D :=
  if i = 0 then mk D 0 ⟨0, a, 0, 0⟩
  else if i = 1 then mk D 0 ⟨0, 0, a, 0⟩
  else mk D 0 ⟨0, 0, 0, a⟩

/-- Signed cross-product odd embedding `x_{i × j} ā` (`i, j : Fin 3`, corresponding to `1, 2, 3`)
with `x_{i × i} = 0`, `x_{1 × 2} = -x_{2 × 1} = x₃`, `x_{1 × 3} = -x_{3 × 1} = x₂`, and
`x_{2 × 3} = -x_{3 × 2} = -x₁`. -/
def xCross (D : Derivation R Γ Γ) (i j : Fin 3) (a : Γ) : ChengKac D :=
  if i = 0 ∧ j = 1 then x D 2 a
  else if i = 1 ∧ j = 0 then -x D 2 a
  else if i = 0 ∧ j = 2 then x D 1 a
  else if i = 2 ∧ j = 0 then -x D 1 a
  else if i = 1 ∧ j = 2 then -x D 0 a
  else if i = 2 ∧ j = 1 then x D 0 a
  else 0

/-- Definitional unfolding of `even0`. -/
theorem even0_def (D : Derivation R Γ Γ) (a : Γ) : even0 D a = mk D ⟨a, 0, 0, 0⟩ 0 := by rfl
/-- Definitional unfolding of `odd0`. -/
theorem odd0_def (D : Derivation R Γ Γ) (a : Γ) : odd0 D a = mk D 0 ⟨a, 0, 0, 0⟩ := by rfl
/-- Odd part of `even0 D a` vanishes. -/
@[simp, grind =] theorem oddPart_even0 (D : Derivation R Γ Γ) (a : Γ) :
    (even0 D a).oddPart = 0 := by rfl
/-- Even part of `odd0 D a` vanishes. -/
@[simp, grind =] theorem evenPart_odd0 (D : Derivation R Γ Γ) (a : Γ) :
    (odd0 D a).evenPart = 0 := by rfl
/-- Odd part of `w D i a` vanishes. -/
@[simp, grind =] theorem oddPart_w (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) :
    (w D i a).oddPart = 0 := by fin_cases i <;> simp [w]
/-- Even part of `x D i a` vanishes. -/
@[simp, grind =] theorem evenPart_x (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) :
    (x D i a).evenPart = 0 := by fin_cases i <;> simp [x]

/-- `even0 D` maps `0` to `0`. -/
@[simp, grind =] theorem even0_zero (D : Derivation R Γ Γ) : even0 D 0 = 0 := by rfl
/-- `even0 D` preserves addition. -/
theorem even0_add (D : Derivation R Γ Γ) (a b : Γ) :
    even0 D (a + b) = even0 D a + even0 D b := by ext <;> simp [even0]
/-- `even0 D` commutes with negation. -/
@[simp, grind =] theorem even0_neg (D : Derivation R Γ Γ) (a : Γ) : even0 D (-a) = -even0 D a := by
  ext <;> simp [even0]
/-- `even0 D` preserves subtraction. -/
theorem even0_sub (D : Derivation R Γ Γ) (a b : Γ) :
    even0 D (a - b) = even0 D a - even0 D b := by ext <;> simp [even0]
/-- Injectivity of `even0 D`. -/
theorem even0_injective (D : Derivation R Γ Γ) : Function.Injective (even0 D) :=
  fun _ _ h ↦ congrArg (fun p ↦ p.evenPart.c0) h
/-- `even0 D a = 0` if and only if `a = 0`. -/
@[simp, grind =] theorem even0_eq_zero_iff {D : Derivation R Γ Γ} {a : Γ} :
    even0 D a = 0 ↔ a = 0 :=
  ⟨fun h ↦ even0_injective D (h.trans (even0_zero D).symm), fun h ↦ h ▸ even0_zero D⟩

/-- `w D i` maps `0` to `0`. -/
@[simp, grind =] theorem w_zero (D : Derivation R Γ Γ) (i : Fin 3) : w D i 0 = 0 := by
  fin_cases i <;> (ext <;> simp [w])
/-- `odd0 D` maps `0` to `0`. -/
@[simp, grind =] theorem odd0_zero (D : Derivation R Γ Γ) : odd0 D 0 = 0 := by rfl
/-- Injectivity of `odd0 D`. -/
theorem odd0_injective (D : Derivation R Γ Γ) : Function.Injective (odd0 D) :=
  fun _ _ h ↦ congrArg (fun p ↦ p.oddPart.c0) h
/-- `odd0 D a = 0` if and only if `a = 0`. -/
@[simp, grind =] theorem odd0_eq_zero_iff {D : Derivation R Γ Γ} {a : Γ} :
    odd0 D a = 0 ↔ a = 0 :=
  ⟨fun h ↦ odd0_injective D (h.trans (odd0_zero D).symm), fun h ↦ h ▸ odd0_zero D⟩
/-- `x D i` maps `0` to `0`. -/
@[simp, grind =] theorem x_zero (D : Derivation R Γ Γ) (i : Fin 3) : x D i 0 = 0 := by
  fin_cases i <;> (ext <;> simp [x])

/-- Diagonal vanishing `x_{i × i} = 0` of `xCross`. -/
@[simp, grind =] theorem xCross_self (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) :
    xCross D i i a = 0 := by fin_cases i <;> simp [xCross]
/-- Skew-symmetry `x_{j × i} = -x_{i × j}` of `xCross`. -/
theorem xCross_swap (D : Derivation R Γ Γ) (i j : Fin 3) (a : Γ) :
    xCross D j i a = -xCross D i j a := by fin_cases i <;> fin_cases j <;> simp [xCross]
/-- Cross-product evaluation `x_{1 × 2} ā = x₃ ā`. -/
@[simp] theorem xCross_zero_one (D : Derivation R Γ Γ) (a : Γ) : xCross D 0 1 a = x D 2 a := by
  simp [xCross]
/-- Cross-product evaluation `x_{2 × 1} ā = -x₃ ā`. -/
@[simp] theorem xCross_one_zero (D : Derivation R Γ Γ) (a : Γ) : xCross D 1 0 a = -x D 2 a := by
  simp [xCross]
/-- Cross-product evaluation `x_{1 × 3} ā = x₂ ā`. -/
@[simp] theorem xCross_zero_two (D : Derivation R Γ Γ) (a : Γ) : xCross D 0 2 a = x D 1 a := by
  simp [xCross]
/-- Cross-product evaluation `x_{3 × 1} ā = -x₂ ā`. -/
@[simp] theorem xCross_two_zero (D : Derivation R Γ Γ) (a : Γ) : xCross D 2 0 a = -x D 1 a := by
  simp [xCross]
/-- Cross-product evaluation `x_{2 × 3} ā = -x₁ ā`. -/
@[simp] theorem xCross_one_two (D : Derivation R Γ Γ) (a : Γ) : xCross D 1 2 a = -x D 0 a := by
  simp [xCross]
/-- Cross-product evaluation `x_{3 × 2} ā = x₁ ā`. -/
@[simp] theorem xCross_two_one (D : Derivation R Γ Γ) (a : Γ) : xCross D 2 1 a = x D 0 a := by
  simp [xCross]

/-! #### Multiplication blocks and `NonAssocRing` structure -/

/-- Even-even multiplication `J₀ × J₀ → J₀` on `CKQuad Γ` with `w₁² = w₂² = 1`, `w₃² = -1`, and
`w_i w_j = 0` for `i ≠ j`. -/
@[expose]
def evenMul (p q : CKQuad Γ) : CKQuad Γ where
  c0 := p.c0 * q.c0 + p.c1 * q.c1 + p.c2 * q.c2 - p.c3 * q.c3
  c1 := p.c0 * q.c1 + p.c1 * q.c0
  c2 := p.c0 * q.c2 + p.c2 * q.c0
  c3 := p.c0 * q.c3 + p.c3 * q.c0

/-- Even-odd action `J₀ × J₁ → J₁` of `CK(Γ, D)` determined by `a · b̄ = ab̄`,
`a · x_i b̄ = x_i ab̄`, `w_i a · b̄ = x_i \overline{D(a) b}`, and
`w_i a · x_j b̄ = x_{i × j} \overline{ab}`. -/
@[expose]
def evenActOdd (D : Derivation R Γ Γ) (e o : CKQuad Γ) : CKQuad Γ where
  c0 := e.c0 * o.c0
  c1 := e.c0 * o.c1 + D e.c1 * o.c0 - e.c2 * o.c3 + e.c3 * o.c2
  c2 := e.c0 * o.c2 + D e.c2 * o.c0 + e.c1 * o.c3 - e.c3 * o.c1
  c3 := e.c0 * o.c3 + D e.c3 * o.c0 + e.c1 * o.c2 - e.c2 * o.c1

/-- Odd-odd bracket `J₁ × J₁ → J₀` of `CK(Γ, D)` determined by `ā · b̄ = D(a) b - a D(b)`,
`ā · x_i b̄ = -w_i(ab)`, `x_i ā · b̄ = w_i(ab)`, and `x_i ā · x_j b̄ = 0`. -/
@[expose]
def oddMul (D : Derivation R Γ Γ) (u v : CKQuad Γ) : CKQuad Γ where
  c0 := D u.c0 * v.c0 - u.c0 * D v.c0
  c1 := u.c1 * v.c0 - u.c0 * v.c1
  c2 := u.c2 * v.c0 - u.c0 * v.c2
  c3 := u.c3 * v.c0 - u.c0 * v.c3

/-- Multiplicative identity `1 = even0 D 1` on `ChengKac D`. -/
instance instOne (D : Derivation R Γ Γ) : One (ChengKac D) := ⟨even0 D 1⟩

/-- Bilinear multiplication on `ChengKac D`. -/
instance instMul (D : Derivation R Γ Γ) : Mul (ChengKac D) where
  mul p q :=
    mk D (evenMul p.evenPart q.evenPart + oddMul D p.oddPart q.oddPart)
      (evenActOdd D p.evenPart q.oddPart + evenActOdd D q.evenPart p.oddPart)

/-- The multiplicative identity of `ChengKac D` is `even0 D 1`. -/
theorem one_def (D : Derivation R Γ Γ) : (1 : ChengKac D) = even0 D 1 := by rfl
/-- Even 4-tuple of `1 : ChengKac D`. -/
@[simp, grind =] theorem evenPart_one (D : Derivation R Γ Γ) :
    (1 : ChengKac D).evenPart = ⟨1, 0, 0, 0⟩ := by rfl
/-- Odd 4-tuple of `1 : ChengKac D`. -/
@[simp, grind =] theorem oddPart_one (D : Derivation R Γ Γ) :
    (1 : ChengKac D).oddPart = 0 := by rfl
/-- Even 4-tuple of a product `p * q` in `ChengKac D`. -/
@[simp, grind =] theorem evenPart_mul {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p * q).evenPart = evenMul p.evenPart q.evenPart + oddMul D p.oddPart q.oddPart := by rfl
/-- Odd 4-tuple of a product `p * q` in `ChengKac D`. -/
@[simp, grind =] theorem oddPart_mul {D : Derivation R Γ Γ} (p q : ChengKac D) :
    (p * q).oddPart =
      evenActOdd D p.evenPart q.oddPart + evenActOdd D q.evenPart p.oddPart := by rfl

/-- Non-associative unital ring structure on `ChengKac D` with identity `even0 D 1`. -/
instance instNonAssocRing (D : Derivation R Γ Γ) : NonAssocRing (ChengKac D) :=
  { (inferInstance : AddCommGroup (ChengKac D)),
    (inferInstance : One (ChengKac D)),
    (inferInstance : Mul (ChengKac D)) with
    left_distrib := fun p q r ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_add, oddPart_add, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, evenMul, oddMul, evenActOdd, map_add]) <;> ring
    right_distrib := fun p q r ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_add, oddPart_add, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, evenMul, oddMul, evenActOdd, map_add]) <;> ring
    zero_mul := fun p ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_zero, oddPart_zero, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_zero, CKQuad.c1_zero,
        CKQuad.c2_zero, CKQuad.c3_zero, evenMul, oddMul, evenActOdd, map_zero]) <;> ring
    mul_zero := fun p ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_zero, oddPart_zero, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_zero, CKQuad.c1_zero,
        CKQuad.c2_zero, CKQuad.c3_zero, evenMul, oddMul, evenActOdd, map_zero]) <;> ring
    natCast := fun n ↦ even0 D n
    natCast_zero := by simp [Nat.cast_zero]
    natCast_succ := fun n ↦ by rw [Nat.cast_succ, even0_add]; rfl
    intCast := fun n ↦ even0 D n
    intCast_ofNat := fun n ↦ by simp only [Int.cast_natCast]; rfl
    intCast_negSucc := fun n ↦ by rw [Int.cast_negSucc, even0_neg]; rfl
    one_mul := fun p ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_one, oddPart_one, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_zero, CKQuad.c1_zero,
        CKQuad.c2_zero, CKQuad.c3_zero, evenMul, oddMul, evenActOdd, map_zero]) <;> ring
    mul_one := fun p ↦ by
      (ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_one, oddPart_one, CKQuad.c0_add,
        CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_zero, CKQuad.c1_zero,
        CKQuad.c2_zero, CKQuad.c3_zero, evenMul, oddMul, evenActOdd, map_zero]) <;> ring }

/-- Left `R`-scalar compatibility `(r • p) * q = r • (p * q)` on `ChengKac D`. -/
instance instIsScalarTower (D : Derivation R Γ Γ) :
    IsScalarTower R (ChengKac D) (ChengKac D) :=
  ⟨fun r p q ↦ by
    change (r • p) * q = r • (p * q)
    ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_smul, oddPart_smul, CKQuad.c0_add,
      CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_smul, CKQuad.c1_smul, CKQuad.c2_smul,
      CKQuad.c3_smul, evenMul, oddMul, evenActOdd, Derivation.map_smul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub]⟩

/-- Right `R`-scalar compatibility `r • (p * q) = p * (r • q)` on `ChengKac D`. -/
instance instSMulCommClass (D : Derivation R Γ Γ) :
    SMulCommClass R (ChengKac D) (ChengKac D) :=
  ⟨fun r p q ↦ by
    change r • (p * q) = p * (r • q)
    ext <;> simp only [evenPart_mul, oddPart_mul, evenPart_smul, oddPart_smul, CKQuad.c0_add,
      CKQuad.c1_add, CKQuad.c2_add, CKQuad.c3_add, CKQuad.c0_smul, CKQuad.c1_smul, CKQuad.c2_smul,
      CKQuad.c3_smul, evenMul, oddMul, evenActOdd, Derivation.map_smul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub]⟩

/-- `ChengKac D` is nontrivial whenever `Γ` is nontrivial. -/
instance instNontrivial [Nontrivial Γ] (D : Derivation R Γ Γ) : Nontrivial (ChengKac D) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun p ↦ p.evenPart.c0) h)⟩⟩

/-! #### Summand multiplication table -/

/-- Product `a · b = ab` on the first even summand `Γ ⊆ J₀`. -/
@[simp, grind =] theorem even0_mul_even0 (D : Derivation R Γ Γ) (a b : Γ) :
    even0 D a * even0 D b = even0 D (a * b) := by ext <;> simp [even0, evenMul, oddMul, evenActOdd]
/-- Product `a · w_i b = w_i(ab)` on `J₀`. -/
@[simp, grind =] theorem even0_mul_w (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    even0 D a * w D i b = w D i (a * b) := by
  fin_cases i <;> (ext <;> simp [even0, w, evenMul, oddMul, evenActOdd])
/-- Product `w_i a · b = w_i(ab)` on `J₀`. -/
@[simp, grind =] theorem w_mul_even0 (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    w D i a * even0 D b = w D i (a * b) := by
  fin_cases i <;> (ext <;> simp [even0, w, evenMul, oddMul, evenActOdd, mul_comm])
/-- Diagonal `w`-summand product: `w₁ a · w₁ b = ab`, `w₂ a · w₂ b = ab`, `w₃ a · w₃ b = -ab`. -/
@[simp, grind =] theorem w_mul_w_same (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    w D i a * w D i b = if i = 2 then -even0 D (a * b) else even0 D (a * b) := by
  fin_cases i <;> (ext <;> simp [even0, w, evenMul, oddMul, evenActOdd])
/-- Off-diagonal orthogonality `w_i a · w_j b = 0` for `i ≠ j`. -/
theorem w_mul_w_ne (D : Derivation R Γ Γ) {i j : Fin 3} (hij : i ≠ j) (a b : Γ) :
    w D i a * w D j b = 0 := by
  fin_cases i <;> fin_cases j <;>
    (first | exact absurd rfl hij | (ext <;> simp [w, evenMul, oddMul, evenActOdd]))
/-- Action `a · b̄ = ab̄` of `Γ ⊆ J₀` on `Γ̄ ⊆ J₁`. -/
@[simp, grind =] theorem even0_mul_odd0 (D : Derivation R Γ Γ) (a b : Γ) :
    even0 D a * odd0 D b = odd0 D (a * b) := by
  ext <;> simp [even0, odd0, evenMul, oddMul, evenActOdd]
/-- Symmetric action `b̄ · a = bā` of `Γ ⊆ J₀` on `Γ̄ ⊆ J₁`. -/
@[simp, grind =] theorem odd0_mul_even0 (D : Derivation R Γ Γ) (a b : Γ) :
    odd0 D a * even0 D b = odd0 D (a * b) := by
  ext <;> simp [even0, odd0, evenMul, oddMul, evenActOdd, mul_comm]
/-- Action `a · x_i b̄ = x_i ab̄` of `Γ ⊆ J₀` on `x_i Γ̄ ⊆ J₁`. -/
@[simp, grind =] theorem even0_mul_x (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    even0 D a * x D i b = x D i (a * b) := by
  fin_cases i <;> (ext <;> simp [even0, x, evenMul, oddMul, evenActOdd])
/-- Symmetric action `x_i ā · b = x_i ab̄`. -/
@[simp, grind =] theorem x_mul_even0 (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    x D i a * even0 D b = x D i (a * b) := by
  fin_cases i <;> (ext <;> simp [even0, x, evenMul, oddMul, evenActOdd, mul_comm])
/-- Action `w_i a · b̄ = x_i \overline{D(a) b}` on `J₀ × J₁`. -/
@[simp, grind =] theorem w_mul_odd0 (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    w D i a * odd0 D b = x D i (D a * b) := by
  fin_cases i <;> (ext <;> simp [w, odd0, x, evenMul, oddMul, evenActOdd])
/-- Symmetric action `ā · w_i b = x_i \overline{D(b) a}`. -/
@[simp, grind =] theorem odd0_mul_w (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    odd0 D a * w D i b = x D i (D b * a) := by
  fin_cases i <;> (ext <;> simp [w, odd0, x, evenMul, oddMul, evenActOdd])
/-- Cross-product action `w_i a · x_j b̄ = x_{i × j} ab̄` on `J₀ × J₁`. -/
@[simp, grind =] theorem w_mul_x (D : Derivation R Γ Γ) (i j : Fin 3) (a b : Γ) :
    w D i a * x D j b = xCross D i j (a * b) := by
  fin_cases i <;> fin_cases j <;> (ext <;> simp [w, x, xCross, evenMul, oddMul, evenActOdd])
/-- Symmetric cross-product action `x_j b̄ · w_i a = x_{i × j} ab̄`. -/
@[simp, grind =] theorem x_mul_w (D : Derivation R Γ Γ) (j i : Fin 3) (b a : Γ) :
    x D j b * w D i a = xCross D i j (a * b) := by
  fin_cases j <;> fin_cases i <;>
    (ext <;> simp [w, x, xCross, evenMul, oddMul, evenActOdd, mul_comm])
/-- Odd bracket `ā · b̄ = D(a) b - a D(b)` on `Γ̄ × Γ̄ → Γ ⊆ J₀`. -/
@[simp, grind =] theorem odd0_mul_odd0 (D : Derivation R Γ Γ) (a b : Γ) :
    odd0 D a * odd0 D b = even0 D (D a * b - a * D b) := by
  ext <;> simp [even0, odd0, evenMul, oddMul, evenActOdd]
/-- Odd bracket `ā · x_i b̄ = -w_i(ab)`. -/
@[simp, grind =] theorem odd0_mul_x (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    odd0 D a * x D i b = -w D i (a * b) := by
  fin_cases i <;> (ext <;> simp [odd0, x, w, evenMul, oddMul, evenActOdd])
/-- Odd bracket `x_i ā · b̄ = w_i(ab)`. -/
@[simp, grind =] theorem x_mul_odd0 (D : Derivation R Γ Γ) (i : Fin 3) (a b : Γ) :
    x D i a * odd0 D b = w D i (a * b) := by
  fin_cases i <;> (ext <;> simp [odd0, x, w, evenMul, oddMul, evenActOdd])
/-- Odd bracket orthogonality `x_i ā · x_j b̄ = 0`. -/
@[simp, grind =] theorem x_mul_x (D : Derivation R Γ Γ) (i j : Fin 3) (a b : Γ) :
    x D i a * x D j b = 0 := by
  fin_cases i <;> fin_cases j <;> (ext <;> simp [x, evenMul, oddMul, evenActOdd])

/-- Fundamental associator identity `(a, m̄, n̄) = m n D(a)` in `ChengKac D`. -/
theorem associator_even0_odd0_odd0 (D : Derivation R Γ Γ) (a m n : Γ) :
    associator (even0 D a) (odd0 D m) (odd0 D n) = even0 D (m * n * D a) := by
  rw [associator_apply, even0_mul_odd0, odd0_mul_odd0, odd0_mul_odd0, even0_mul_even0,
    ← even0_sub, D.leibniz, smul_eq_mul, smul_eq_mul]; congr 1; ring

end Basic
end ChengKac

/-! ### 3. Grading, Jordan superalgebra axioms, and differential simplicity of `CK(Γ, D)` -/

section ChengKacSuperalgebra
variable (R : Type*) {Γ : Type*} [CommRing R] [CommRing Γ] [Algebra R Γ]

/-- Canonical `ZMod 2`-grading on `ChengKac D` with even component `J₀ = CKQuad Γ × {0}` and odd
component `J₁ = {0} × CKQuad Γ`. -/
@[expose]
def chengKacGrading (D : Derivation R Γ Γ) : ZMod 2 → Submodule R (ChengKac D) :=
  prodGrading R (CKQuad Γ) (CKQuad Γ)

/-- Definitional unfolding of `chengKacGrading`. -/
theorem chengKacGrading_def (D : Derivation R Γ Γ) :
    chengKacGrading R D = prodGrading R (CKQuad Γ) (CKQuad Γ) := by rfl

/-- Direct-sum decomposition of `ChengKac D` into its even and odd components. -/
instance instDecompositionChengKacGrading (D : Derivation R Γ Γ) :
    DirectSum.Decomposition (chengKacGrading R D) :=
  instDecompositionProdGrading R (CKQuad Γ) (CKQuad Γ)

/-- Membership in the even piece `chengKacGrading R D 0` is `p.oddPart = 0`. -/
@[simp, grind =] theorem mem_chengKacGrading_zero_iff {D : Derivation R Γ Γ} {p : ChengKac D} :
    p ∈ chengKacGrading R D 0 ↔ p.oddPart = 0 := mem_prodGrading_zero_iff R (CKQuad Γ) (CKQuad Γ)
/-- Membership in the odd piece `chengKacGrading R D 1` is `p.evenPart = 0`. -/
@[simp, grind =] theorem mem_chengKacGrading_one_iff {D : Derivation R Γ Γ} {p : ChengKac D} :
    p ∈ chengKacGrading R D 1 ↔ p.evenPart = 0 := mem_prodGrading_one_iff R (CKQuad Γ) (CKQuad Γ)

variable {R}

/-- Even homogeneous projection on `chengKacGrading R D`. -/
@[simp, grind =] theorem proj_chengKacGrading_zero {D : Derivation R Γ Γ} (p : ChengKac D) :
    proj (chengKacGrading R D) 0 p = ChengKac.mk D p.evenPart 0 :=
  proj_prodGrading_zero R (CKQuad Γ) (CKQuad Γ) p
/-- Odd homogeneous projection on `chengKacGrading R D`. -/
@[simp, grind =] theorem proj_chengKacGrading_one {D : Derivation R Γ Γ} (p : ChengKac D) :
    proj (chengKacGrading R D) 1 p = ChengKac.mk D 0 p.oddPart :=
  proj_prodGrading_one R (CKQuad Γ) (CKQuad Γ) p
/-- `even0 D a` is even in `chengKacGrading R D`. -/
theorem even0_mem_chengKacGrading_zero (D : Derivation R Γ Γ) (a : Γ) :
    ChengKac.even0 D a ∈ chengKacGrading R D 0 := by simp
/-- `w D i a` is even in `chengKacGrading R D`. -/
theorem w_mem_chengKacGrading_zero (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) :
    ChengKac.w D i a ∈ chengKacGrading R D 0 := by simp
/-- `odd0 D a` is odd in `chengKacGrading R D`. -/
theorem odd0_mem_chengKacGrading_one (D : Derivation R Γ Γ) (a : Γ) :
    ChengKac.odd0 D a ∈ chengKacGrading R D 1 := by simp
/-- `x D i a` is odd in `chengKacGrading R D`. -/
theorem x_mem_chengKacGrading_one (D : Derivation R Γ Γ) (i : Fin 3) (a : Γ) :
    ChengKac.x D i a ∈ chengKacGrading R D 1 := by simp

private lemma mk_even_mul_even (D : Derivation R Γ Γ) (e₁ e₂ : CKQuad Γ) :
    ChengKac.mk D e₁ 0 * ChengKac.mk D e₂ 0 = ChengKac.mk D (ChengKac.evenMul e₁ e₂) 0 := by
  ext <;> simp [ChengKac.oddMul, ChengKac.evenActOdd]
private lemma mk_even_mul_odd (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    ChengKac.mk D e 0 * ChengKac.mk D 0 o = ChengKac.mk D 0 (ChengKac.evenActOdd D e o) := by
  ext <;> simp [ChengKac.evenMul, ChengKac.oddMul, ChengKac.evenActOdd]
private lemma mk_odd_mul_even (D : Derivation R Γ Γ) (o e : CKQuad Γ) :
    ChengKac.mk D 0 o * ChengKac.mk D e 0 = ChengKac.mk D 0 (ChengKac.evenActOdd D e o) := by
  ext <;> simp [ChengKac.evenMul, ChengKac.oddMul, ChengKac.evenActOdd]
private lemma mk_odd_mul_odd (D : Derivation R Γ Γ) (o₁ o₂ : CKQuad Γ) :
    ChengKac.mk D 0 o₁ * ChengKac.mk D 0 o₂ = ChengKac.mk D (ChengKac.oddMul D o₁ o₂) 0 := by
  ext <;> simp [ChengKac.evenMul, ChengKac.evenActOdd]
private lemma eq_mk_even_of_mem_zero {D : Derivation R Γ Γ} {p : ChengKac D}
    (hp : p ∈ chengKacGrading R D 0) : p = ChengKac.mk D p.evenPart 0 :=
  ChengKac.ext rfl ((mem_chengKacGrading_zero_iff R).mp hp)
private lemma eq_mk_odd_of_mem_one {D : Derivation R Γ Γ} {p : ChengKac D}
    (hp : p ∈ chengKacGrading R D 1) : p = ChengKac.mk D 0 p.oddPart :=
  ChengKac.ext ((mem_chengKacGrading_one_iff R).mp hp) rfl
private lemma ck_units_smul_add {D : Derivation R Γ Γ} (u : ℤˣ) (p q : ChengKac D) :
    u • (p + q) = u • p + u • q := by
  rcases Int.units_eq_one_or u with rfl | rfl; · simp
  simp only [Units.neg_smul, one_smul]; abel

section SuperJordanProof
attribute [local simp] mk_even_mul_even mk_even_mul_odd mk_odd_mul_even mk_odd_mul_odd

@[local simp] private lemma c0_evenMul (p q : CKQuad Γ) :
    (ChengKac.evenMul p q).c0 = p.c0 * q.c0 + p.c1 * q.c1 + p.c2 * q.c2 - p.c3 * q.c3 := rfl
@[local simp] private lemma c1_evenMul (p q : CKQuad Γ) :
    (ChengKac.evenMul p q).c1 = p.c0 * q.c1 + p.c1 * q.c0 := rfl
@[local simp] private lemma c2_evenMul (p q : CKQuad Γ) :
    (ChengKac.evenMul p q).c2 = p.c0 * q.c2 + p.c2 * q.c0 := rfl
@[local simp] private lemma c3_evenMul (p q : CKQuad Γ) :
    (ChengKac.evenMul p q).c3 = p.c0 * q.c3 + p.c3 * q.c0 := rfl
@[local simp] private lemma c0_evenActOdd (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (ChengKac.evenActOdd D e o).c0 = e.c0 * o.c0 := rfl
@[local simp] private lemma c1_evenActOdd (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (ChengKac.evenActOdd D e o).c1 =
      e.c0 * o.c1 + D e.c1 * o.c0 - e.c2 * o.c3 + e.c3 * o.c2 := rfl
@[local simp] private lemma c2_evenActOdd (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (ChengKac.evenActOdd D e o).c2 =
      e.c0 * o.c2 + D e.c2 * o.c0 + e.c1 * o.c3 - e.c3 * o.c1 := rfl
@[local simp] private lemma c3_evenActOdd (D : Derivation R Γ Γ) (e o : CKQuad Γ) :
    (ChengKac.evenActOdd D e o).c3 =
      e.c0 * o.c3 + D e.c3 * o.c0 + e.c1 * o.c2 - e.c2 * o.c1 := rfl
@[local simp] private lemma c0_oddMul (D : Derivation R Γ Γ) (u v : CKQuad Γ) :
    (ChengKac.oddMul D u v).c0 = D u.c0 * v.c0 - u.c0 * D v.c0 := rfl
@[local simp] private lemma c1_oddMul (D : Derivation R Γ Γ) (u v : CKQuad Γ) :
    (ChengKac.oddMul D u v).c1 = u.c1 * v.c0 - u.c0 * v.c1 := rfl
@[local simp] private lemma c2_oddMul (D : Derivation R Γ Γ) (u v : CKQuad Γ) :
    (ChengKac.oddMul D u v).c2 = u.c2 * v.c0 - u.c0 * v.c2 := rfl
@[local simp] private lemma c3_oddMul (D : Derivation R Γ Γ) (u v : CKQuad Γ) :
    (ChengKac.oddMul D u v).c3 = u.c3 * v.c0 - u.c0 * v.c3 := rfl
@[local simp] private lemma deriv_mul_eq (D : Derivation R Γ Γ) (u v : Γ) :
    D (u * v) = u * D v + v * D u := by rw [D.leibniz, smul_eq_mul, smul_eq_mul]

private def superJordanEq {D : Derivation R Γ Γ} (i j k : ZMod 2) (x₀ a b c : ChengKac D) : Prop :=
  ((x₀ * a) * b) * c +
      (koszulSign i j * koszulSign i k * koszulSign j k) • (((x₀ * c) * b) * a) +
      koszulSign j k • (x₀ * ((a * c) * b)) =
    (x₀ * a) * (b * c) + koszulSign i j • ((x₀ * b) * (a * c)) +
      (koszulSign i k * koszulSign j k) • ((x₀ * c) * (a * b))

private lemma sj_000 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 0 0 k (ChengKac.mk D xq 0) (ChengKac.mk D aq 0) (ChengKac.mk D bq 0) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_001 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 0 1 k (ChengKac.mk D xq 0) (ChengKac.mk D aq 0) (ChengKac.mk D 0 bq) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_010 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 1 0 k (ChengKac.mk D xq 0) (ChengKac.mk D 0 aq) (ChengKac.mk D bq 0) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_011 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 1 1 k (ChengKac.mk D xq 0) (ChengKac.mk D 0 aq) (ChengKac.mk D 0 bq) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_100 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 0 0 k (ChengKac.mk D 0 xq) (ChengKac.mk D aq 0) (ChengKac.mk D bq 0) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_101 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 0 1 k (ChengKac.mk D 0 xq) (ChengKac.mk D aq 0) (ChengKac.mk D 0 bq) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_110 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 1 0 k (ChengKac.mk D 0 xq) (ChengKac.mk D 0 aq) (ChengKac.mk D bq 0) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
private lemma sj_111 (D : Derivation R Γ Γ) {k : ZMod 2} {c : ChengKac D}
    (hc : c ∈ chengKacGrading R D k) (xq aq bq : CKQuad Γ) :
    superJordanEq 1 1 k (ChengKac.mk D 0 xq) (ChengKac.mk D 0 aq) (ChengKac.mk D 0 bq) c := by
  rcases xq with ⟨_, _, _, _⟩; rcases aq with ⟨_, _, _, _⟩; rcases bq with ⟨_, _, _, _⟩
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_mk_even_of_mem_zero hc]; rcases c.evenPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring
  · rw [eq_mk_odd_of_mem_one hc]; rcases c.oddPart with ⟨_, _, _, _⟩
    unfold superJordanEq; (ext <;> simp) <;> ring

/-- Over any commutative ring `R`, commutative `R`-algebra `Γ`, and derivation `D`, the Cheng–Kac
superalgebra `ChengKac D` is a Jordan superalgebra. -/
instance instIsJordanSuperalgebraChengKac (D : Derivation R Γ Γ) :
    IsJordanSuperalgebra R (chengKacGrading R D) where
  mul_mem_grading {i j a b} ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_even_of_mem_zero hb]; simp
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_odd_of_mem_one hb]; simp
    · rw [eq_mk_odd_of_mem_one ha, eq_mk_even_of_mem_zero hb]; simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_mk_odd_of_mem_one ha, eq_mk_odd_of_mem_one hb]
      simp
  mul_supercomm {i j a b} ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_even_of_mem_zero hb]; (ext <;> simp) <;> ring
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_odd_of_mem_one hb]; simp
    · rw [eq_mk_odd_of_mem_one ha, eq_mk_even_of_mem_zero hb]; simp
    · rw [eq_mk_odd_of_mem_one ha, eq_mk_odd_of_mem_one hb]; (ext <;> simp) <;> ring
  rmul_sq_comm {i a} ha x := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [eq_mk_even_of_mem_zero ha]; (ext <;> simp) <;> ring
    · have haa : a * a = 0 := by rw [eq_mk_odd_of_mem_one ha]; (ext <;> simp) <;> ring
      rw [haa, mul_zero, zero_mul, mul_zero]
  super_jordan {i j k a b c} ha hb hc x := by
    have hx_split : x = ChengKac.mk D x.evenPart 0 + ChengKac.mk D 0 x.oddPart := by ext <;> simp
    rw [hx_split]; simp only [add_mul, ck_units_smul_add]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_even_of_mem_zero hb]
      convert congrArg₂ (· + ·) (sj_000 D hc x.evenPart a.evenPart b.evenPart)
        (sj_100 D hc x.oddPart a.evenPart b.evenPart) using 1 <;> abel
    · rw [eq_mk_even_of_mem_zero ha, eq_mk_odd_of_mem_one hb]
      convert congrArg₂ (· + ·) (sj_001 D hc x.evenPart a.evenPart b.oddPart)
        (sj_101 D hc x.oddPart a.evenPart b.oddPart) using 1 <;> abel
    · rw [eq_mk_odd_of_mem_one ha, eq_mk_even_of_mem_zero hb]
      convert congrArg₂ (· + ·) (sj_010 D hc x.evenPart a.oddPart b.evenPart)
        (sj_110 D hc x.oddPart a.oddPart b.evenPart) using 1 <;> abel
    · rw [eq_mk_odd_of_mem_one ha, eq_mk_odd_of_mem_one hb]
      convert congrArg₂ (· + ·) (sj_011 D hc x.evenPart a.oddPart b.oddPart)
        (sj_111 D hc x.oddPart a.oddPart b.oddPart) using 1 <;> abel

end SuperJordanProof

/-! #### Differential simplicity criterion for `CK(Γ, D)` -/

private lemma w_isolate_c1 (D : Derivation R Γ Γ) (e : CKQuad Γ) :
    ChengKac.w D 1 1 * (ChengKac.w D 1 1 * (ChengKac.w D 0 1 * ChengKac.mk D e 0)) =
      ChengKac.even0 D e.c1 := by
  (ext <;> simp only [ChengKac.w, ChengKac.even0, ↓reduceIte, (by decide : (1 : Fin 3) ≠ 0),
    mk_even_mul_even, ChengKac.evenPart_mk, ChengKac.oddPart_mk, ChengKac.evenMul]) <;> ring
private lemma w_isolate_c2 (D : Derivation R Γ Γ) (e : CKQuad Γ) :
    ChengKac.w D 0 1 * (ChengKac.w D 0 1 * (ChengKac.w D 1 1 * ChengKac.mk D e 0)) =
      ChengKac.even0 D e.c2 := by
  (ext <;> simp only [ChengKac.w, ChengKac.even0, ↓reduceIte, (by decide : (1 : Fin 3) ≠ 0),
    mk_even_mul_even, ChengKac.evenPart_mk, ChengKac.oddPart_mk, ChengKac.evenMul]) <;> ring
private lemma w_isolate_c3 (D : Derivation R Γ Γ) (e : CKQuad Γ) :
    -(ChengKac.w D 0 1 * (ChengKac.w D 0 1 * (ChengKac.w D 2 1 * ChengKac.mk D e 0))) =
      ChengKac.even0 D e.c3 := by
  (ext <;> simp only [ChengKac.w, ChengKac.even0, ↓reduceIte, (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 1), mk_even_mul_even, ChengKac.evenPart_neg, ChengKac.oddPart_neg,
    ChengKac.evenPart_mk, ChengKac.oddPart_mk, CKQuad.c0_neg, CKQuad.c1_neg, CKQuad.c2_neg,
    CKQuad.c3_neg, CKQuad.c0_zero, CKQuad.c1_zero, CKQuad.c2_zero, CKQuad.c3_zero,
    ChengKac.evenMul]) <;> ring

private def CKQuad.AllMem {S α : Type*} [SetLike S α] (s : S) (q : CKQuad α) : Prop :=
  q.c0 ∈ s ∧ q.c1 ∈ s ∧ q.c2 ∈ s ∧ q.c3 ∈ s

private lemma CKQuad.allMem_zero {S α : Type*} [AddCommGroup α] [SetLike S α] [ZeroMemClass S α]
    (s : S) : CKQuad.AllMem s (0 : CKQuad α) :=
  ⟨zero_mem s, zero_mem s, zero_mem s, zero_mem s⟩

private lemma CKQuad.allMem_add {S α : Type*} [AddCommGroup α] [SetLike S α] [AddMemClass S α]
    {s : S} {p q : CKQuad α} (hp : CKQuad.AllMem s p) (hq : CKQuad.AllMem s q) :
    CKQuad.AllMem s (p + q) :=
  ⟨add_mem hp.1 hq.1, add_mem hp.2.1 hq.2.1, add_mem hp.2.2.1 hq.2.2.1, add_mem hp.2.2.2 hq.2.2.2⟩

private def differentialIdealToChengKac (D : Derivation R Γ Γ) (I : Ideal Γ) :
    Submodule R (ChengKac D) where
  carrier := {p | CKQuad.AllMem I p.evenPart ∧ CKQuad.AllMem I p.oddPart}
  zero_mem' := ⟨CKQuad.allMem_zero I, CKQuad.allMem_zero I⟩
  add_mem' ha hb := ⟨CKQuad.allMem_add ha.1 hb.1, CKQuad.allMem_add ha.2 hb.2⟩
  smul_mem' r _ hp := by
    have hs : ∀ {a : Γ}, a ∈ I → r • a ∈ I :=
      fun {a} ha ↦ Algebra.smul_def r a ▸ I.mul_mem_left _ ha
    exact ⟨⟨hs hp.1.1, hs hp.1.2.1, hs hp.1.2.2.1, hs hp.1.2.2.2⟩,
      ⟨hs hp.2.1, hs hp.2.2.1, hs hp.2.2.2.1, hs hp.2.2.2.2⟩⟩

private lemma isGradedIdeal_differentialIdealToChengKac (D : Derivation R Γ Γ) {I : Ideal Γ}
    (hI : I.IsDifferential D) :
    BinaryLie.IsGradedIdeal R (chengKacGrading R D) (differentialIdealToChengKac D I) := by
  have hz0 := CKQuad.allMem_zero I
  have hmul_mem : ∀ q p : ChengKac D, p ∈ differentialIdealToChengKac D I →
      q * p ∈ differentialIdealToChengKac D I := by
    rintro q p ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hu0, hu1, hu2, hu3⟩⟩
    exact ⟨⟨I.add_mem (I.sub_mem (I.add_mem (I.add_mem (I.mul_mem_left _ ha0)
          (I.mul_mem_left _ ha1)) (I.mul_mem_left _ ha2)) (I.mul_mem_left _ ha3))
          (I.sub_mem (I.mul_mem_left _ hu0) (I.mul_mem_left _ (hI hu0))),
        I.add_mem (I.add_mem (I.mul_mem_left _ ha1) (I.mul_mem_left _ ha0))
          (I.sub_mem (I.mul_mem_left _ hu0) (I.mul_mem_left _ hu1)),
        I.add_mem (I.add_mem (I.mul_mem_left _ ha2) (I.mul_mem_left _ ha0))
          (I.sub_mem (I.mul_mem_left _ hu0) (I.mul_mem_left _ hu2)),
        I.add_mem (I.add_mem (I.mul_mem_left _ ha3) (I.mul_mem_left _ ha0))
          (I.sub_mem (I.mul_mem_left _ hu0) (I.mul_mem_left _ hu3))⟩,
      ⟨I.add_mem (I.mul_mem_left _ hu0) (I.mul_mem_right _ ha0),
        I.add_mem (I.add_mem (I.sub_mem (I.add_mem (I.mul_mem_left _ hu1) (I.mul_mem_left _ hu0))
            (I.mul_mem_left _ hu3)) (I.mul_mem_left _ hu2))
          (I.add_mem (I.sub_mem (I.add_mem (I.mul_mem_right _ ha0) (I.mul_mem_right _ (hI ha1)))
            (I.mul_mem_right _ ha2)) (I.mul_mem_right _ ha3)),
        I.add_mem (I.sub_mem (I.add_mem (I.add_mem (I.mul_mem_left _ hu2) (I.mul_mem_left _ hu0))
            (I.mul_mem_left _ hu3)) (I.mul_mem_left _ hu1))
          (I.sub_mem (I.add_mem (I.add_mem (I.mul_mem_right _ ha0) (I.mul_mem_right _ (hI ha2)))
            (I.mul_mem_right _ ha1)) (I.mul_mem_right _ ha3)),
        I.add_mem (I.sub_mem (I.add_mem (I.add_mem (I.mul_mem_left _ hu3) (I.mul_mem_left _ hu0))
            (I.mul_mem_left _ hu2)) (I.mul_mem_left _ hu1))
          (I.sub_mem (I.add_mem (I.add_mem (I.mul_mem_right _ ha0) (I.mul_mem_right _ (hI ha3)))
            (I.mul_mem_right _ ha1)) (I.mul_mem_right _ ha2))⟩⟩
  refine ⟨fun i p hp ↦ ?_, hmul_mem, fun p hp q ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_chengKacGrading_zero]; exact ⟨hp.1, hz0⟩
    · rw [proj_chengKacGrading_one]; exact ⟨hz0, hp.2⟩
  · have hp_e : ChengKac.mk D p.evenPart 0 ∈ differentialIdealToChengKac D I := ⟨hp.1, hz0⟩
    have hp_o : ChengKac.mk D 0 p.oddPart ∈ differentialIdealToChengKac D I := ⟨hz0, hp.2⟩
    have hp_split : p = ChengKac.mk D p.evenPart 0 + ChengKac.mk D 0 p.oddPart := by ext <;> simp
    have hq_split : q = ChengKac.mk D q.evenPart 0 + ChengKac.mk D 0 q.oddPart := by ext <;> simp
    rw [hp_split, hq_split, add_mul, mul_add, mul_add]
    have hpe0 : ChengKac.mk D p.evenPart 0 ∈ chengKacGrading R D 0 := by simp
    have hqe0 : ChengKac.mk D q.evenPart 0 ∈ chengKacGrading R D 0 := by simp
    have hpo1 : ChengKac.mk D 0 p.oddPart ∈ chengKacGrading R D 1 := by simp
    have hqo1 : ChengKac.mk D 0 q.oddPart ∈ chengKacGrading R D 1 := by simp
    rw [mul_comm_of_mem_zero_left hpe0 (ChengKac.mk D q.evenPart 0),
      mul_comm_of_mem_zero_left hpe0 (ChengKac.mk D 0 q.oddPart),
      ← mul_comm_of_mem_zero_left hqe0 (ChengKac.mk D 0 p.oddPart),
      odd_mul_odd_anticomm hpo1 hqo1]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (hmul_mem _ _ hp_e) (hmul_mem _ _ hp_e))
      (Submodule.add_mem _ (hmul_mem _ _ hp_o) (Submodule.neg_mem _ (hmul_mem _ _ hp_o)))

variable (R) in
/-- Simplicity criterion for the Cheng–Kac Jordan superalgebra: `CK(Γ, D)` is a simple superalgebra
over `R` if and only if `(Γ, D)` is a simple differential ring. -/
theorem isSimpleSuperalgebra_chengKac_iff (D : Derivation R Γ Γ) :
    BinaryLie.IsSimpleSuperalgebra R (chengKacGrading R D) ↔ D.IsSimpleDifferentialRing := by
  rw [BinaryLie.isSimpleSuperalgebra_iff, Derivation.isSimpleDifferentialRing_iff]
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hSimple⟩
    have hnt : Nontrivial Γ := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hxy (by ext <;> exact Subsingleton.elim _ _)
    refine ⟨hnt, fun I hI ↦ ?_⟩
    rcases hSimple (differentialIdealToChengKac D I)
        (isGradedIdeal_differentialIdealToChengKac D hI) with hbot | htop
    · left; rw [eq_bot_iff]; intro a ha
      have hmem : ChengKac.even0 D a ∈ differentialIdealToChengKac D I :=
        ⟨⟨ha, I.zero_mem, I.zero_mem, I.zero_mem⟩, CKQuad.allMem_zero I⟩
      rw [hbot, Submodule.mem_bot, ChengKac.even0_eq_zero_iff] at hmem
      exact Ideal.mem_bot.mpr hmem
    · right; rw [Ideal.eq_top_iff_one]
      have h1 : (1 : ChengKac D) ∈ differentialIdealToChengKac D I := htop ▸ Submodule.mem_top
      exact h1.1.1
  · rintro ⟨hnt, hDSimple⟩
    refine ⟨⟨1, 1, ?_⟩, fun K ⟨hK_gr, hK_L, hK_R⟩ ↦ ?_⟩
    · rw [mul_one, ChengKac.one_def, Ne, ChengKac.even0_eq_zero_iff]; exact one_ne_zero
    · let I₀ : Ideal Γ :=
        { carrier := {a : Γ | ChengKac.even0 D a ∈ K}
          zero_mem' := by simp [K.zero_mem]
          add_mem' := fun ha hb ↦ by
            change ChengKac.even0 D _ ∈ K; rw [ChengKac.even0_add]; exact K.add_mem ha hb
          smul_mem' := fun c a ha ↦ by
            change ChengKac.even0 D (c * a) ∈ K
            rw [← ChengKac.even0_mul_even0]; exact hK_L _ _ ha }
      have hI₀_diff : I₀.IsDifferential D := by
        intro a ha
        have h1 : ChengKac.odd0 D a ∈ K := by
          have h := hK_R _ ha (ChengKac.odd0 D 1); rwa [ChengKac.even0_mul_odd0, mul_one] at h
        have h2 : ChengKac.odd0 D 1 * ChengKac.odd0 D a ∈ K := hK_L _ _ h1
        rw [ChengKac.odd0_mul_odd0, D.map_one_eq_zero, zero_mul, one_mul, zero_sub,
          ChengKac.even0_neg] at h2
        exact K.neg_mem_iff.mp h2
      rcases hDSimple hI₀_diff with hI₀_bot | hI₀_top
      · left
        have heven_zero : ∀ e : CKQuad Γ, ChengKac.mk D e 0 ∈ K → e = 0 := by
          intro e he
          have hc1 : e.c1 = 0 := by
            have hm : e.c1 ∈ I₀ := by
              change ChengKac.even0 D e.c1 ∈ K
              rw [← w_isolate_c1 D e]; exact hK_L _ _ (hK_L _ _ (hK_L _ _ he))
            rwa [hI₀_bot, Ideal.mem_bot] at hm
          have hc2 : e.c2 = 0 := by
            have hm : e.c2 ∈ I₀ := by
              change ChengKac.even0 D e.c2 ∈ K
              rw [← w_isolate_c2 D e]; exact hK_L _ _ (hK_L _ _ (hK_L _ _ he))
            rwa [hI₀_bot, Ideal.mem_bot] at hm
          have hc3 : e.c3 = 0 := by
            have hm : e.c3 ∈ I₀ := by
              change ChengKac.even0 D e.c3 ∈ K
              rw [← w_isolate_c3 D e]; exact K.neg_mem (hK_L _ _ (hK_L _ _ (hK_L _ _ he)))
            rwa [hI₀_bot, Ideal.mem_bot] at hm
          have hc0 : e.c0 = 0 := by
            have hm : e.c0 ∈ I₀ := by
              change ChengKac.even0 D e.c0 ∈ K
              have he0 : ChengKac.mk D e 0 = ChengKac.even0 D e.c0 := by
                ext <;> simp [ChengKac.even0, hc1, hc2, hc3]
              rwa [← he0]
            rwa [hI₀_bot, Ideal.mem_bot] at hm
          ext <;> simp [hc0, hc1, hc2, hc3]
        have hodd_zero : ∀ o : CKQuad Γ, ChengKac.mk D 0 o ∈ K → o = 0 := by
          intro o ho
          have hb0 : o.c0 = 0 := by
            have hprod : ChengKac.mk D 0 o * ChengKac.x D 0 1 ∈ K := hK_R _ ho _
            have hprod_eq :
                ChengKac.mk D 0 o * ChengKac.x D 0 1 = ChengKac.mk D ⟨0, -o.c0, 0, 0⟩ 0 := by
              ext <;> simp [ChengKac.x, ChengKac.evenMul, ChengKac.oddMul, ChengKac.evenActOdd]
            rw [hprod_eq] at hprod
            exact neg_eq_zero.mp (by simpa using congrArg CKQuad.c1 (heven_zero _ hprod))
          have ho' : ChengKac.mk D 0 o = ChengKac.mk D 0 ⟨0, o.c1, o.c2, o.c3⟩ := by
            ext <;> simp [hb0]
          rw [ho'] at ho
          have hprod2 : ChengKac.mk D 0 ⟨0, o.c1, o.c2, o.c3⟩ * ChengKac.odd0 D 1 ∈ K :=
            hK_R _ ho _
          have hprod2_eq :
              ChengKac.mk D 0 ⟨0, o.c1, o.c2, o.c3⟩ * ChengKac.odd0 D 1 =
                ChengKac.mk D ⟨0, o.c1, o.c2, o.c3⟩ 0 := by
            ext <;> simp [ChengKac.odd0, ChengKac.evenMul, ChengKac.oddMul, ChengKac.evenActOdd]
          rw [hprod2_eq] at hprod2
          have hrest := heven_zero _ hprod2
          ext; · exact hb0
          · simpa using congrArg CKQuad.c1 hrest
          · simpa using congrArg CKQuad.c2 hrest
          · simpa using congrArg CKQuad.c3 hrest
        rw [eq_bot_iff]; intro p hp
        have hp0 : ChengKac.mk D p.evenPart 0 ∈ K := by
          simpa [proj_chengKacGrading_zero] using hK_gr 0 p hp
        have hp1 : ChengKac.mk D 0 p.oddPart ∈ K := by
          simpa [proj_chengKacGrading_one] using hK_gr 1 p hp
        rw [Submodule.mem_bot]
        exact ChengKac.ext (heven_zero p.evenPart hp0) (hodd_zero p.oddPart hp1)
      · right; rw [eq_top_iff]
        have h1 : (1 : ChengKac D) ∈ K := by
          have hm : (1 : Γ) ∈ I₀ := hI₀_top ▸ Submodule.mem_top
          exact hm
        intro p _; rw [← mul_one p]; exact hK_L p 1 h1

end ChengKacSuperalgebra

/-- Over any field `F` of characteristic zero, the ambient Cheng–Kac superalgebra
`CK(Γ, D)` on `Γ = F[x, y] / (x^2 + y^4 - 1)` with `D = 2 y^3 ∂_x - x ∂_y` is simple. -/
theorem isSimpleSuperalgebra_chengKac_curveDeriv (F : Type*) [Field F] [CharZero F] :
    BinaryLie.IsSimpleSuperalgebra F (chengKacGrading F (curveDeriv F)) :=
  (isSimpleSuperalgebra_chengKac_iff F (curveDeriv F)).mpr (isSimpleDifferentialRing_curveDeriv F)

/-! ### 4. Generalized Cheng–Kac subsuperalgebra `GCK(A, Δ)` and Theorem 2 -/

section GenChengKac

section RingDefs
variable (F : Type*) [CommRing F]

private lemma curveDeriv_mem_oddCurveModule {m : CurveAlg F} (hm : m ∈ oddCurveModule F) :
    curveDeriv F m ∈ oddCurveModule F := by
  obtain ⟨a₁, a₂, rfl⟩ := (mem_oddCurveModule_iff F m).mp hm
  rw [mem_oddCurveModule_iff]
  have hd1 := curveDeriv_mem_evenCurveSubalg F a₁.2
  have hd2 := curveDeriv_mem_evenCurveSubalg F a₂.2
  refine ⟨⟨curveDeriv F a₁.1 - a₂.1, (evenCurveSubalg F).sub_mem hd1 a₂.2⟩,
    ⟨2 * yElem F ^ 2 * a₁.1 + curveDeriv F a₂.1,
      (evenCurveSubalg F).add_mem ((evenCurveSubalg F).mul_mem
        ((evenCurveSubalg F).mul_mem ((evenCurveSubalg F).natCast_mem 2)
          (yElem_sq_mem_evenCurveSubalg F)) a₁.2) hd2⟩, ?_⟩
  rw [map_add, Derivation.leibniz, Derivation.leibniz, curveDeriv_xElem, curveDeriv_yElem]
  simp only [smul_eq_mul]; ring

/-- Left multiplication of `m ∈ M` by `a ∈ A` stays in `M`. -/
theorem evenCurveSubalg_mul_mem_oddCurveModule {a m : CurveAlg F}
    (ha : a ∈ evenCurveSubalg F) (hm : m ∈ oddCurveModule F) :
    a * m ∈ oddCurveModule F :=
  (oddCurveModule F).smul_mem (⟨a, ha⟩ : ↥(evenCurveSubalg F)) hm

/-- Right multiplication of `m ∈ M` by `a ∈ A` stays in `M`. -/
theorem oddCurveModule_mul_mem_oddCurveModule_right {m a : CurveAlg F}
    (hm : m ∈ oddCurveModule F) (ha : a ∈ evenCurveSubalg F) :
    m * a ∈ oddCurveModule F :=
  mul_comm m a ▸ evenCurveSubalg_mul_mem_oddCurveModule F ha hm

private lemma oddCurveModule_bracket_mem_evenCurveSubalg {m n : CurveAlg F}
    (hm : m ∈ oddCurveModule F) (hn : n ∈ oddCurveModule F) :
    curveDeriv F m * n - m * curveDeriv F n ∈ evenCurveSubalg F :=
  (evenCurveSubalg F).sub_mem
    (oddCurveModule_mul_mem_evenCurveSubalg F (curveDeriv_mem_oddCurveModule F hm) hn)
    (oddCurveModule_mul_mem_evenCurveSubalg F hm (curveDeriv_mem_oddCurveModule F hn))

private lemma fsmul_mem_oddCurveModule (c : F) {m : CurveAlg F} (hm : m ∈ oddCurveModule F) :
    c • m ∈ oddCurveModule F :=
  Algebra.smul_def c m ▸
    evenCurveSubalg_mul_mem_oddCurveModule F ((evenCurveSubalg F).algebraMap_mem c) hm

/-- The generalized Cheng–Kac subsuperalgebra
`GCK(A, Δ) = (A ⊕ w₁ A ⊕ w₂ A ⊕ w₃ A) ⊕ (M̄ ⊕ x₁ M̄ ⊕ x₂ M̄ ⊕ x₃ M̄)` inside
`ChengKac (curveDeriv F)`. -/
noncomputable def genChengKac : Subsuperalgebra F (chengKacGrading F (curveDeriv F)) where
  carrier := {p | CKQuad.AllMem (evenCurveSubalg F) p.evenPart ∧
                  CKQuad.AllMem (oddCurveModule F) p.oddPart}
  zero_mem' := ⟨CKQuad.allMem_zero (evenCurveSubalg F), CKQuad.allMem_zero (oddCurveModule F)⟩
  add_mem' hp hq := ⟨CKQuad.allMem_add hp.1 hq.1, CKQuad.allMem_add hp.2 hq.2⟩
  smul_mem' c _ hp :=
    ⟨⟨(evenCurveSubalg F).smul_mem hp.1.1 c, (evenCurveSubalg F).smul_mem hp.1.2.1 c,
      (evenCurveSubalg F).smul_mem hp.1.2.2.1 c, (evenCurveSubalg F).smul_mem hp.1.2.2.2 c⟩,
     ⟨fsmul_mem_oddCurveModule F c hp.2.1, fsmul_mem_oddCurveModule F c hp.2.2.1,
      fsmul_mem_oddCurveModule F c hp.2.2.2.1, fsmul_mem_oddCurveModule F c hp.2.2.2.2⟩⟩
  proj_mem' i _ hp := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_chengKacGrading_zero]; exact ⟨hp.1, CKQuad.allMem_zero (oddCurveModule F)⟩
    · rw [proj_chengKacGrading_one]; exact ⟨CKQuad.allMem_zero (evenCurveSubalg F), hp.2⟩
  mul_mem' {p q} hp hq := by
    rcases hp with ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hu0, hu1, hu2, hu3⟩⟩
    rcases hq with ⟨⟨hb0, hb1, hb2, hb3⟩, ⟨hv0, hv1, hv2, hv3⟩⟩
    let A := evenCurveSubalg F; let M := oddCurveModule F
    have hAM : ∀ {a m}, a ∈ A → m ∈ M → a * m ∈ M := evenCurveSubalg_mul_mem_oddCurveModule F
    have hMM : ∀ {u v}, u ∈ M → v ∈ M → u * v ∈ A := oddCurveModule_mul_mem_evenCurveSubalg F
    have hDA : ∀ {a}, a ∈ A → curveDeriv F a ∈ A := curveDeriv_mem_evenCurveSubalg F
    exact ⟨⟨A.add_mem (A.sub_mem (A.add_mem (A.add_mem (A.mul_mem ha0 hb0) (A.mul_mem ha1 hb1))
          (A.mul_mem ha2 hb2)) (A.mul_mem ha3 hb3))
        (oddCurveModule_bracket_mem_evenCurveSubalg F hu0 hv0),
      A.add_mem (A.add_mem (A.mul_mem ha0 hb1) (A.mul_mem ha1 hb0))
        (A.sub_mem (hMM hu1 hv0) (hMM hu0 hv1)),
      A.add_mem (A.add_mem (A.mul_mem ha0 hb2) (A.mul_mem ha2 hb0))
        (A.sub_mem (hMM hu2 hv0) (hMM hu0 hv2)),
      A.add_mem (A.add_mem (A.mul_mem ha0 hb3) (A.mul_mem ha3 hb0))
        (A.sub_mem (hMM hu3 hv0) (hMM hu0 hv3))⟩,
     ⟨M.add_mem (hAM ha0 hv0) (hAM hb0 hu0),
      M.add_mem (M.add_mem (M.sub_mem (M.add_mem (hAM ha0 hv1) (hAM (hDA ha1) hv0)) (hAM ha2 hv3))
          (hAM ha3 hv2))
        (M.add_mem (M.sub_mem (M.add_mem (hAM hb0 hu1) (hAM (hDA hb1) hu0)) (hAM hb2 hu3))
          (hAM hb3 hu2)),
      M.add_mem (M.sub_mem (M.add_mem (M.add_mem (hAM ha0 hv2) (hAM (hDA ha2) hv0)) (hAM ha1 hv3))
          (hAM ha3 hv1))
        (M.sub_mem (M.add_mem (M.add_mem (hAM hb0 hu2) (hAM (hDA hb2) hu0)) (hAM hb1 hu3))
          (hAM hb3 hu1)),
      M.add_mem (M.sub_mem (M.add_mem (M.add_mem (hAM ha0 hv3) (hAM (hDA ha3) hv0)) (hAM ha1 hv2))
          (hAM ha2 hv1))
        (M.sub_mem (M.add_mem (M.add_mem (hAM hb0 hu3) (hAM (hDA hb3) hu0)) (hAM hb1 hu2))
          (hAM hb2 hu1))⟩⟩

/-- Coordinate characterization of membership in `genChengKac F`: the four even coordinates belong
to `evenCurveSubalg F` and the four odd coordinates belong to `oddCurveModule F`. -/
theorem mem_genChengKac_iff {p : ChengKac (curveDeriv F)} :
    p ∈ genChengKac F ↔
      p.evenPart.c0 ∈ evenCurveSubalg F ∧ p.evenPart.c1 ∈ evenCurveSubalg F ∧
        p.evenPart.c2 ∈ evenCurveSubalg F ∧ p.evenPart.c3 ∈ evenCurveSubalg F ∧
        p.oddPart.c0 ∈ oddCurveModule F ∧ p.oddPart.c1 ∈ oddCurveModule F ∧
        p.oddPart.c2 ∈ oddCurveModule F ∧ p.oddPart.c3 ∈ oddCurveModule F := by
  change CKQuad.AllMem _ _ ∧ CKQuad.AllMem _ _ ↔ _; simp only [CKQuad.AllMem, and_assoc]

/-- Characterization of the even component `(genChengKac F).grading 0` as `A ⊕ w₁ A ⊕ w₂ A ⊕ w₃ A`
inside `ChengKac (curveDeriv F)`. -/
theorem mem_genChengKac_zero_iff {z : ↥(genChengKac F)} :
    z ∈ (genChengKac F).grading 0 ↔ (z : ChengKac (curveDeriv F)).oddPart = 0 := by
  rw [Subsuperalgebra.mem_grading_iff, mem_chengKacGrading_zero_iff]

/-- Characterization of the odd component `(genChengKac F).grading 1` as
`M̄ ⊕ x₁ M̄ ⊕ x₂ M̄ ⊕ x₃ M̄` inside `ChengKac (curveDeriv F)`. -/
theorem mem_genChengKac_one_iff {z : ↥(genChengKac F)} :
    z ∈ (genChengKac F).grading 1 ↔ (z : ChengKac (curveDeriv F)).evenPart = 0 := by
  rw [Subsuperalgebra.mem_grading_iff, mem_chengKacGrading_one_iff]

/-- The multiplicative identity `1` of `ChengKac (curveDeriv F)` belongs to `genChengKac F`. -/
theorem one_mem_genChengKac : (1 : ChengKac (curveDeriv F)) ∈ genChengKac F :=
  ⟨⟨(evenCurveSubalg F).one_mem, (evenCurveSubalg F).zero_mem,
    (evenCurveSubalg F).zero_mem, (evenCurveSubalg F).zero_mem⟩,
   CKQuad.allMem_zero (oddCurveModule F)⟩

/-- The generalized Cheng–Kac Jordan superalgebra `GCK(A, Δ)` is unital over any commutative ring
`F`. -/
theorem isUnital_genChengKac : IsUnital ↥(genChengKac F) :=
  Subsuperalgebra.isUnital_of_one_mem (genChengKac F) (one_mem_genChengKac F)

/-- Canonical embedding `A → GCK(A, Δ)_0` into the first even summand of `genChengKac F`. -/
noncomputable def gckEven0 (a : ↥(evenCurveSubalg F)) : ↥(genChengKac F) :=
  ⟨ChengKac.even0 (curveDeriv F) a.1,
    ⟨a.2, (evenCurveSubalg F).zero_mem,
      (evenCurveSubalg F).zero_mem, (evenCurveSubalg F).zero_mem⟩,
    CKQuad.allMem_zero (oddCurveModule F)⟩

/-- Canonical embedding `A → w_{i+1} A ⊆ GCK(A, Δ)_0` (`i : Fin 3`). -/
noncomputable def gckW (i : Fin 3) (a : ↥(evenCurveSubalg F)) : ↥(genChengKac F) :=
  ⟨ChengKac.w (curveDeriv F) i a.1, by
    have hM0 := CKQuad.allMem_zero (oddCurveModule F)
    fin_cases i
    · exact ⟨⟨(evenCurveSubalg F).zero_mem, a.2,
        (evenCurveSubalg F).zero_mem, (evenCurveSubalg F).zero_mem⟩, hM0⟩
    · exact ⟨⟨(evenCurveSubalg F).zero_mem, (evenCurveSubalg F).zero_mem,
        a.2, (evenCurveSubalg F).zero_mem⟩, hM0⟩
    · exact ⟨⟨(evenCurveSubalg F).zero_mem, (evenCurveSubalg F).zero_mem,
        (evenCurveSubalg F).zero_mem, a.2⟩, hM0⟩⟩

/-- Canonical embedding `M → M̄ ⊆ GCK(A, Δ)_1` into the first odd summand of `genChengKac F`. -/
noncomputable def gckOdd0 (m : ↥(oddCurveModule F)) : ↥(genChengKac F) :=
  ⟨ChengKac.odd0 (curveDeriv F) m.1, CKQuad.allMem_zero (evenCurveSubalg F),
    ⟨m.2, (oddCurveModule F).zero_mem, (oddCurveModule F).zero_mem, (oddCurveModule F).zero_mem⟩⟩

/-- Canonical embedding `M → x_{i+1} M̄ ⊆ GCK(A, Δ)_1` (`i : Fin 3`). -/
noncomputable def gckX (i : Fin 3) (m : ↥(oddCurveModule F)) : ↥(genChengKac F) :=
  ⟨ChengKac.x (curveDeriv F) i m.1, by
    have hA0 := CKQuad.allMem_zero (evenCurveSubalg F)
    fin_cases i
    · exact ⟨hA0, ⟨(oddCurveModule F).zero_mem, m.2,
        (oddCurveModule F).zero_mem, (oddCurveModule F).zero_mem⟩⟩
    · exact ⟨hA0, ⟨(oddCurveModule F).zero_mem, (oddCurveModule F).zero_mem,
        m.2, (oddCurveModule F).zero_mem⟩⟩
    · exact ⟨hA0, ⟨(oddCurveModule F).zero_mem, (oddCurveModule F).zero_mem,
        (oddCurveModule F).zero_mem, m.2⟩⟩⟩

/-- Direct-sum decomposition of `(genChengKac F).grading 0` as `A ⊕ w₁ A ⊕ w₂ A ⊕ w₃ A`. -/
theorem gckEven_decomp (z : ↥(genChengKac F)) (hz : z ∈ (genChengKac F).grading 0) :
    ∃ a₀ a₁ a₂ a₃ : ↥(evenCurveSubalg F),
      z = gckEven0 F a₀ + gckW F 0 a₁ + gckW F 1 a₂ + gckW F 2 a₃ := by
  have hz_odd : (z : ChengKac (curveDeriv F)).oddPart = 0 :=
    (mem_genChengKac_zero_iff F).mp hz
  obtain ⟨ha0, ha1, ha2, ha3, _, _, _, _⟩ := (mem_genChengKac_iff F).mp z.2
  refine ⟨⟨_, ha0⟩, ⟨_, ha1⟩, ⟨_, ha2⟩, ⟨_, ha3⟩, Subtype.ext ?_⟩
  ext <;> simp [gckEven0, gckW, ChengKac.even0, ChengKac.w, hz_odd]

/-- Direct-sum decomposition of `(genChengKac F).grading 1` as `M̄ ⊕ x₁ M̄ ⊕ x₂ M̄ ⊕ x₃ M̄`. -/
theorem gckOdd_decomp (z : ↥(genChengKac F)) (hz : z ∈ (genChengKac F).grading 1) :
    ∃ m₀ m₁ m₂ m₃ : ↥(oddCurveModule F),
      z = gckOdd0 F m₀ + gckX F 0 m₁ + gckX F 1 m₂ + gckX F 2 m₃ := by
  have hz_even : (z : ChengKac (curveDeriv F)).evenPart = 0 :=
    (mem_genChengKac_one_iff F).mp hz
  obtain ⟨_, _, _, _, hm0, hm1, hm2, hm3⟩ := (mem_genChengKac_iff F).mp z.2
  refine ⟨⟨_, hm0⟩, ⟨_, hm1⟩, ⟨_, hm2⟩, ⟨_, hm3⟩, Subtype.ext ?_⟩
  ext <;> simp [gckOdd0, gckX, ChengKac.odd0, ChengKac.x, hz_even]

/-- `gckEven0 F a` belongs to the even component `(genChengKac F).grading 0`. -/
theorem gckEven0_mem_grading_zero (a : ↥(evenCurveSubalg F)) :
    gckEven0 F a ∈ (genChengKac F).grading 0 := by simp [gckEven0]
/-- `gckOdd0 F m` belongs to the odd component `(genChengKac F).grading 1`. -/
theorem gckOdd0_mem_grading_one (m : ↥(oddCurveModule F)) :
    gckOdd0 F m ∈ (genChengKac F).grading 1 := by simp [gckOdd0]
/-- `gckEven0 F` maps `0` to `0`. -/
@[simp] theorem gckEven0_zero : gckEven0 F 0 = 0 := Subtype.ext (by rfl)
/-- `gckEven0 F` preserves addition. -/
theorem gckEven0_add (a b : ↥(evenCurveSubalg F)) :
    gckEven0 F (a + b) = gckEven0 F a + gckEven0 F b :=
  Subtype.ext (ChengKac.even0_add (curveDeriv F) a.1 b.1)
/-- `gckEven0 F` preserves multiplication. -/
theorem gckEven0_mul (a b : ↥(evenCurveSubalg F)) :
    gckEven0 F (a * b) = gckEven0 F a * gckEven0 F b :=
  Subtype.ext (ChengKac.even0_mul_even0 (curveDeriv F) a.1 b.1).symm
/-- `gckEven0 F 1` is a right multiplicative identity on `genChengKac F`. -/
theorem mul_gckEven0_one (z : ↥(genChengKac F)) : z * gckEven0 F 1 = z :=
  Subtype.ext (mul_one (z : ChengKac (curveDeriv F)))
/-- Injectivity of `gckEven0 F`. -/
theorem gckEven0_injective : Function.Injective (gckEven0 F) :=
  fun _ _ h ↦ Subtype.ext (ChengKac.even0_injective (curveDeriv F) (congrArg Subtype.val h))

private lemma gckW_isolate_c1 {z : ↥(genChengKac F)}
    (hz : (z : ChengKac (curveDeriv F)).oddPart = 0)
    (ha1 : (z : ChengKac (curveDeriv F)).evenPart.c1 ∈ evenCurveSubalg F) :
    gckW F 1 1 * (gckW F 1 1 * (gckW F 0 1 * z)) =
      gckEven0 F ⟨(z : ChengKac (curveDeriv F)).evenPart.c1, ha1⟩ := by
  apply Subtype.ext
  have hz' : (z : ChengKac (curveDeriv F)) =
      ChengKac.mk (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart 0 :=
    ChengKac.ext rfl hz
  change ChengKac.w (curveDeriv F) 1 1 * (ChengKac.w (curveDeriv F) 1 1 *
    (ChengKac.w (curveDeriv F) 0 1 * (z : ChengKac (curveDeriv F)))) =
    ChengKac.even0 (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart.c1
  rw [hz']; exact w_isolate_c1 (curveDeriv F) _

private lemma gckW_isolate_c2 {z : ↥(genChengKac F)}
    (hz : (z : ChengKac (curveDeriv F)).oddPart = 0)
    (ha2 : (z : ChengKac (curveDeriv F)).evenPart.c2 ∈ evenCurveSubalg F) :
    gckW F 0 1 * (gckW F 0 1 * (gckW F 1 1 * z)) =
      gckEven0 F ⟨(z : ChengKac (curveDeriv F)).evenPart.c2, ha2⟩ := by
  apply Subtype.ext
  have hz' : (z : ChengKac (curveDeriv F)) =
      ChengKac.mk (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart 0 :=
    ChengKac.ext rfl hz
  change ChengKac.w (curveDeriv F) 0 1 * (ChengKac.w (curveDeriv F) 0 1 *
    (ChengKac.w (curveDeriv F) 1 1 * (z : ChengKac (curveDeriv F)))) =
    ChengKac.even0 (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart.c2
  rw [hz']; exact w_isolate_c2 (curveDeriv F) _

private lemma gckW_isolate_c3 {z : ↥(genChengKac F)}
    (hz : (z : ChengKac (curveDeriv F)).oddPart = 0)
    (ha3 : (z : ChengKac (curveDeriv F)).evenPart.c3 ∈ evenCurveSubalg F) :
    -(gckW F 0 1 * (gckW F 0 1 * (gckW F 2 1 * z))) =
      gckEven0 F ⟨(z : ChengKac (curveDeriv F)).evenPart.c3, ha3⟩ := by
  apply Subtype.ext
  have hz' : (z : ChengKac (curveDeriv F)) =
      ChengKac.mk (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart 0 :=
    ChengKac.ext rfl hz
  change -(ChengKac.w (curveDeriv F) 0 1 * (ChengKac.w (curveDeriv F) 0 1 *
    (ChengKac.w (curveDeriv F) 2 1 * (z : ChengKac (curveDeriv F))))) =
    ChengKac.even0 (curveDeriv F) (z : ChengKac (curveDeriv F)).evenPart.c3
  rw [hz']; exact w_isolate_c3 (curveDeriv F) _

/-- Associator identity `(a, m̄, n̄) = m n D(a)` inside `genChengKac F`. -/
theorem associator_gckEven0_gckOdd0_gckOdd0 (a : ↥(evenCurveSubalg F))
    (m n : ↥(oddCurveModule F)) :
    associator (gckEven0 F a) (gckOdd0 F m) (gckOdd0 F n) =
      gckEven0 F ⟨m.1 * n.1 * curveDeriv F a.1,
        (evenCurveSubalg F).mul_mem (oddCurveModule_mul_mem_evenCurveSubalg F m.2 n.2)
          (curveDeriv_mem_evenCurveSubalg F a.2)⟩ := by
  apply Subtype.ext
  change associator (ChengKac.even0 (curveDeriv F) a.1) (ChengKac.odd0 (curveDeriv F) m.1)
      (ChengKac.odd0 (curveDeriv F) n.1) =
    ChengKac.even0 (curveDeriv F) (m.1 * n.1 * curveDeriv F a.1)
  exact ChengKac.associator_even0_odd0_odd0 (curveDeriv F) a.1 m.1 n.1

/-- Realizing `b * deriv11 F a` as an associator `(a, \overline{x b}, \overline{x})` in
`genChengKac F`. -/
theorem associator_eq_gckEven0_mul_deriv11 (a b : ↥(evenCurveSubalg F)) :
    associator (gckEven0 F a)
        (gckOdd0 F ⟨xElem F * b.1,
          oddCurveModule_mul_mem_oddCurveModule_right F (xElem_mem_oddCurveModule F) b.2⟩)
        (gckOdd0 F ⟨xElem F, xElem_mem_oddCurveModule F⟩) =
      gckEven0 F (b * deriv11 F a) := by
  rw [associator_gckEven0_gckOdd0_gckOdd0]; congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_deriv11_apply]
  calc
    xElem F * b.1 * xElem F * curveDeriv F a.1
      = b.1 * (xElem F ^ 2 * curveDeriv F a.1) := by ring
    _ = b.1 * ((1 - yElem F ^ 4) * curveDeriv F a.1) := by rw [xElem_sq]

/-- Realizing `b * deriv12 F a` as an associator `(a, \overline{x b}, \overline{y})` in
`genChengKac F`. -/
theorem associator_eq_gckEven0_mul_deriv12 (a b : ↥(evenCurveSubalg F)) :
    associator (gckEven0 F a)
        (gckOdd0 F ⟨xElem F * b.1,
          oddCurveModule_mul_mem_oddCurveModule_right F (xElem_mem_oddCurveModule F) b.2⟩)
        (gckOdd0 F ⟨yElem F, yElem_mem_oddCurveModule F⟩) =
      gckEven0 F (b * deriv12 F a) := by
  rw [associator_gckEven0_gckOdd0_gckOdd0]; congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_deriv12_apply]; ring

/-- Realizing `b * deriv22 F a` as an associator `(a, \overline{y b}, \overline{y})` in
`genChengKac F`. -/
theorem associator_eq_gckEven0_mul_deriv22 (a b : ↥(evenCurveSubalg F)) :
    associator (gckEven0 F a)
        (gckOdd0 F ⟨yElem F * b.1,
          oddCurveModule_mul_mem_oddCurveModule_right F (yElem_mem_oddCurveModule F) b.2⟩)
        (gckOdd0 F ⟨yElem F, yElem_mem_oddCurveModule F⟩) =
      gckEven0 F (b * deriv22 F a) := by
  rw [associator_gckEven0_gckOdd0_gckOdd0]; congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_deriv22_apply]; ring

end RingDefs

/-! #### Simplicity of `GCK(A, Δ)` over any field of characteristic zero -/

/-- Over any field `F` of characteristic zero, the generalized Cheng–Kac Jordan superalgebra
`GCK(A, Δ)` is a simple superalgebra. -/
theorem isSimpleSuperalgebra_genChengKac (F : Type*) [Field F] [CharZero F] :
    BinaryLie.IsSimpleSuperalgebra F (genChengKac F).grading := by
  rw [BinaryLie.isSimpleSuperalgebra_iff]
  refine ⟨⟨gckEven0 F 1, gckEven0 F 1, ?_⟩, fun I ⟨hI_gr, hI_L, hI_R⟩ ↦ ?_⟩
  · rw [← gckEven0_mul, mul_one]; intro h0
    exact one_ne_zero (gckEven0_injective F (h0.trans (gckEven0_zero F).symm))
  · let K : Ideal ↥(evenCurveSubalg F) :=
      { carrier := {a : ↥(evenCurveSubalg F) | gckEven0 F a ∈ I}
        zero_mem' := by change gckEven0 F 0 ∈ I; rw [gckEven0_zero]; exact I.zero_mem
        add_mem' := fun ha hb ↦ by
          change gckEven0 F _ ∈ I; rw [gckEven0_add]; exact I.add_mem ha hb
        smul_mem' := fun c a ha ↦ by
          change gckEven0 F (c * a) ∈ I; rw [gckEven0_mul]; exact hI_L _ _ ha }
    have hK_assoc : ∀ a ∈ K, ∀ m n : ↥(oddCurveModule F),
        associator (gckEven0 F a) (gckOdd0 F m) (gckOdd0 F n) ∈ I :=
      fun a ha m n ↦ I.sub_mem (hI_R _ (hI_R _ ha _) _) (hI_R _ ha _)
    have hK_d11 : K.IsDifferential (deriv11 F) := fun a ha ↦ by
      change gckEven0 F (deriv11 F a) ∈ I
      rw [← one_mul (deriv11 F a), ← associator_eq_gckEven0_mul_deriv11]; exact hK_assoc a ha _ _
    have hK_d22 : K.IsDifferential (deriv22 F) := fun a ha ↦ by
      change gckEven0 F (deriv22 F a) ∈ I
      rw [← one_mul (deriv22 F a), ← associator_eq_gckEven0_mul_deriv22]; exact hK_assoc a ha _ _
    have hK_diff : K.IsDifferential (subalgDeriv F) := fun a ha ↦ by
      rw [subalgDeriv_eq_deriv11_add_y_sq_deriv22 F]
      exact K.add_mem (hK_d11 ha) (K.mul_mem_left _ (hK_d22 ha))
    rcases (isSimpleDifferentialRing_subalgDeriv F).eq_bot_or_eq_top hK_diff with hK_bot | hK_top
    · left
      have heven_zero : ∀ z ∈ I, z ∈ (genChengKac F).grading 0 → z = 0 := by
        intro z hzI hz0
        have hz_odd : (z : ChengKac (curveDeriv F)).oddPart = 0 :=
          (mem_genChengKac_zero_iff F).mp hz0
        obtain ⟨ha0, ha1, ha2, ha3, _, _, _, _⟩ := (mem_genChengKac_iff F).mp z.2
        have hc1 : (z : ChengKac (curveDeriv F)).evenPart.c1 = 0 := by
          have hm : (⟨(z : ChengKac (curveDeriv F)).evenPart.c1, ha1⟩ :
              ↥(evenCurveSubalg F)) ∈ K := by
            change gckEven0 F _ ∈ I
            rw [← gckW_isolate_c1 F hz_odd ha1]; exact hI_L _ _ (hI_L _ _ (hI_L _ _ hzI))
          rw [hK_bot, Ideal.mem_bot] at hm; exact congrArg Subtype.val hm
        have hc2 : (z : ChengKac (curveDeriv F)).evenPart.c2 = 0 := by
          have hm : (⟨(z : ChengKac (curveDeriv F)).evenPart.c2, ha2⟩ :
              ↥(evenCurveSubalg F)) ∈ K := by
            change gckEven0 F _ ∈ I
            rw [← gckW_isolate_c2 F hz_odd ha2]; exact hI_L _ _ (hI_L _ _ (hI_L _ _ hzI))
          rw [hK_bot, Ideal.mem_bot] at hm; exact congrArg Subtype.val hm
        have hc3 : (z : ChengKac (curveDeriv F)).evenPart.c3 = 0 := by
          have hm : (⟨(z : ChengKac (curveDeriv F)).evenPart.c3, ha3⟩ :
              ↥(evenCurveSubalg F)) ∈ K := by
            change gckEven0 F _ ∈ I; rw [← gckW_isolate_c3 F hz_odd ha3]
            exact I.neg_mem (hI_L _ _ (hI_L _ _ (hI_L _ _ hzI)))
          rw [hK_bot, Ideal.mem_bot] at hm; exact congrArg Subtype.val hm
        have hz_eq_a0 : z = gckEven0 F ⟨(z : ChengKac (curveDeriv F)).evenPart.c0, ha0⟩ := by
          apply Subtype.ext; ext <;> simp [gckEven0, ChengKac.even0, hz_odd, hc1, hc2, hc3]
        have hm0 : (⟨(z : ChengKac (curveDeriv F)).evenPart.c0, ha0⟩ :
            ↥(evenCurveSubalg F)) ∈ K := by change gckEven0 F _ ∈ I; rwa [← hz_eq_a0]
        rw [hK_bot, Ideal.mem_bot] at hm0; rw [hz_eq_a0, hm0, gckEven0_zero]
      have hI_mem_one : ∀ u ∈ I, u ∈ (genChengKac F).grading 1 := by
        intro u hu
        have hproj0 : proj (genChengKac F).grading 0 u = 0 :=
          heven_zero _ (hI_gr 0 u hu) (proj_mem _ 0 u)
        have hsum := proj_zero_add_proj_one (genChengKac F).grading u
        rw [hproj0, zero_add] at hsum; rw [← hsum]; exact proj_mem _ 1 u
      have hI_mul_odd : ∀ u ∈ I, ∀ v ∈ (genChengKac F).grading 1, u * v = 0 := by
        intro u hu v hv
        have huv_mem_0 : u * v ∈ (genChengKac F).grading 0 := by
          simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using
            IsJordanSuperalgebra.mul_mem_grading (R := F) (𝒥 := (genChengKac F).grading)
              (hI_mem_one u hu) hv
        exact heven_zero (u * v) (hI_R u hu v) huv_mem_0
      have hI_mul_assoc : ∀ u ∈ I, ∀ (b : ↥(evenCurveSubalg F)) (m n : ↥(oddCurveModule F)),
          u * associator (gckEven0 F b) (gckOdd0 F m) (gckOdd0 F n) = 0 := by
        intro u hu b m n
        have hmid := associator_mul_middle (R := F) (𝒥 := (genChengKac F).grading)
          (gckEven0_mem_grading_zero F b) (hI_mem_one u hu)
          (gckOdd0_mem_grading_one F m) (gckOdd0_mem_grading_one F n)
        have huz : u * gckOdd0 F m = 0 := hI_mul_odd u hu _ (gckOdd0_mem_grading_one F m)
        have hassoc_mem : associator (gckEven0 F b) u (gckOdd0 F n) ∈ I :=
          I.sub_mem (hI_R _ (hI_L _ u hu) _) (hI_L _ _ (hI_R u hu _))
        have hrhs2 : associator (gckEven0 F b) u (gckOdd0 F n) * gckOdd0 F m = 0 :=
          hI_mul_odd _ hassoc_mem _ (gckOdd0_mem_grading_one F m)
        rw [huz, associator_zero_mid, koszulSign_zero_left, one_smul, hrhs2, smul_zero,
          add_zero] at hmid
        exact hmid.symm
      rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
      obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, h1⟩ := one_eq_linear_comb_delta F
      have he1 :
          gckEven0 F 1 =
            associator (gckEven0 F b₁)
                (gckOdd0 F ⟨xElem F * a₁.1, oddCurveModule_mul_mem_oddCurveModule_right F
                  (xElem_mem_oddCurveModule F) a₁.2⟩)
                (gckOdd0 F ⟨xElem F, xElem_mem_oddCurveModule F⟩) +
              associator (gckEven0 F b₂)
                (gckOdd0 F ⟨xElem F * a₂.1, oddCurveModule_mul_mem_oddCurveModule_right F
                  (xElem_mem_oddCurveModule F) a₂.2⟩)
                (gckOdd0 F ⟨yElem F, yElem_mem_oddCurveModule F⟩) +
              associator (gckEven0 F b₃)
                (gckOdd0 F ⟨yElem F * a₃.1, oddCurveModule_mul_mem_oddCurveModule_right F
                  (yElem_mem_oddCurveModule F) a₃.2⟩)
                (gckOdd0 F ⟨yElem F, yElem_mem_oddCurveModule F⟩) := by
        rw [associator_eq_gckEven0_mul_deriv11, associator_eq_gckEven0_mul_deriv12,
          associator_eq_gckEven0_mul_deriv22, ← gckEven0_add, ← gckEven0_add, ← h1]
      calc
        u = u * gckEven0 F 1 := (mul_gckEven0_one F u).symm
        _ = 0 := by
          rw [he1, mul_add, mul_add, hI_mul_assoc u hu, hI_mul_assoc u hu, hI_mul_assoc u hu,
            add_zero, add_zero]
    · right; rw [eq_top_iff]
      have h1 : gckEven0 F 1 ∈ I := by
        have hm : (1 : ↥(evenCurveSubalg F)) ∈ K := hK_top ▸ Submodule.mem_top
        exact hm
      intro z _; rw [← mul_gckEven0_one F z]; exact hI_L z _ h1

/-- Over any field `F` of characteristic zero, the generalized Cheng–Kac superalgebra `GCK(A, Δ)`
is simultaneously a Jordan superalgebra, unital, and simple. -/
theorem theorem2_genChengKac (F : Type*) [Field F] [CharZero F] :
    IsJordanSuperalgebra F (genChengKac F).grading ∧
      IsUnital ↥(genChengKac F) ∧
      BinaryLie.IsSimpleSuperalgebra F (genChengKac F).grading :=
  ⟨inferInstance, isUnital_genChengKac F, isSimpleSuperalgebra_genChengKac F⟩

/-- Concrete intended-domain witness over `ℚ`: `GCK(A, Δ)` over `ℚ` is a unital simple Jordan
superalgebra whose even and odd homogeneous components are both nontrivial. -/
theorem genChengKac_rat_witness :
    IsJordanSuperalgebra ℚ (genChengKac ℚ).grading ∧
      IsUnital ↥(genChengKac ℚ) ∧
      BinaryLie.IsSimpleSuperalgebra ℚ (genChengKac ℚ).grading ∧
      Nontrivial ↥((genChengKac ℚ).grading 0) ∧
      Nontrivial ↥((genChengKac ℚ).grading 1) := by
  refine ⟨inferInstance, isUnital_genChengKac ℚ, isSimpleSuperalgebra_genChengKac ℚ, ?_, ?_⟩
  · refine ⟨⟨⟨gckEven0 ℚ 1, gckEven0_mem_grading_zero ℚ 1⟩, 0, fun h ↦ ?_⟩⟩
    exact one_ne_zero (congrArg (fun u : ↥((genChengKac ℚ).grading 0) ↦
      ((u : ↥(genChengKac ℚ)) : ChengKac (curveDeriv ℚ)).evenPart.c0) h)
  · refine ⟨⟨⟨gckOdd0 ℚ ⟨xElem ℚ, xElem_mem_oddCurveModule ℚ⟩,
      gckOdd0_mem_grading_one ℚ _⟩, 0, fun h ↦ ?_⟩⟩
    exact xElem_ne_zero ℚ (congrArg (fun u : ↥((genChengKac ℚ).grading 1) ↦
      ((u : ↥(genChengKac ℚ)) : ChengKac (curveDeriv ℚ)).oddPart.c0) h)

end GenChengKac

end Papers.arxiv_1007_2772
