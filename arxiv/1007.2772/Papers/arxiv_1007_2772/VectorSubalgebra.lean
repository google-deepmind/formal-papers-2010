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
public import Papers.arxiv_1007_2772.SuperalgebraJS
public import Papers.arxiv_1007_2772.VectorJordan

/-!
# The Simple Special Jordan Superalgebra `J(A, Δ) = A + M̄`, Theorem 1, and Corollary 1

This module constructs the subsuperalgebra $J(A, \Delta) = A + \overline{M} \subseteq J(\Gamma, D)$
associated to the affine curve $x^2 + y^4 = 1$ over a field $F$ of characteristic zero, verifies
its odd multiplication table in the Shestakov--Zhelyabin form, proves its simplicity and the
non-cyclicity of its odd part $\overline{M}$ over $A$, and establishes Theorem 1 (non-isomorphism
with any vector-type superalgebra $J(\Gamma_0, D_0)$) and Corollary 1 (non-isomorphism with any
Cantarini--Kac superalgebra $JS(\Gamma_0, D_0)$) from V. N. Zhelyabin, *New Examples of Simple
Jordan Superalgebras over an Arbitrary Field of Characteristic Zero* (`arXiv:1007.2772`), proved in
Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1007.2772».vectorSubalgebra`, `Papers.«arxiv-1007.2772».vsEven`,
  `Papers.«arxiv-1007.2772».vsOdd`: the unital special Jordan subsuperalgebra
  $J(A, \Delta) = A + \overline{M} \subseteq J(\Gamma, D)$.
- `Papers.«arxiv-1007.2772».vsOdd_x_mul_vsOdd_x`, `Papers.«arxiv-1007.2772».vsOdd_y_mul_vsOdd_y`,
  `Papers.«arxiv-1007.2772».vsOdd_x_mul_vsOdd_y`,
  `Papers.«arxiv-1007.2772».vectorSubalgebra_odd_mul_table`: explicit odd multiplication laws
  realizing the Shestakov--Zhelyabin structure equation with $\Delta = \{D_{11}, D_{12}, D_{22}\}$
  and $\gamma_{12} = 1 + y^4$.
- `Papers.«arxiv-1007.2772».isSimpleSuperalgebra_vectorSubalgebra`: simplicity of $J(A, \Delta)$ as
  a $\mathbb{Z}_2$-graded superalgebra over any field $F$ of characteristic zero.
- `Papers.«arxiv-1007.2772».not_isCyclic_odd_vectorSubalgebra`,
  `Papers.«arxiv-1007.2772».not_superAlgEquiv_vectorJordan`,
  `Papers.«arxiv-1007.2772».not_ringEquiv_vectorJordan`: non-cyclicity of the odd $A$-module and
  graded/ungraded non-isomorphism with $J(\Gamma_0, D_0)$.
- `Papers.«arxiv-1007.2772».theorem1_vectorSubalgebra`,
  `Papers.«arxiv-1007.2772».corollary1_not_superAlgEquiv_jsSuperalgebra`,
  `Papers.«arxiv-1007.2772».vectorSubalgebra_rat_witness`: Theorem 1, Corollary 1, and a concrete
  intended-domain witness over $\mathbb{Q}$.

## Source correspondence

- `main.tex`, lines 488--535: Shestakov--Zhelyabin structure
  equation (8) for simple special unital Jordan superalgebras.
- `main.tex`, lines 988--1048: definition of
  $J(A, \Delta) = A + \overline{M}$, odd product formulas, and non-isomorphism with
  $J(\Gamma_0, D_0)$.
- `main.tex`, lines 1050--1120: proof of simplicity of $J(A, \Delta)$.
- `main.tex`, lines 1125--1201: Theorem 1.
- `main.tex`, lines 1278--1282: Corollary 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1007_2772

open Superalgebra

/-! ### 1. Subsuperalgebra `J(A, Δ) = A + M̄ ⊆ J(Γ, D)` -/

section SubsuperalgebraConstruction

variable (F : Type*) [CommRing F]

/-- Left multiplication of $x \in \Gamma$ by $a \in A$ lies in $M = x A + y A$. -/
theorem xElem_mul_mem_oddCurveModule (a : ↥(evenCurveSubalg F)) :
    xElem F * a.1 ∈ oddCurveModule F := by
  rw [mul_comm]
  exact (oddCurveModule F).smul_mem a (xElem_mem_oddCurveModule F)

/-- Left multiplication of $y \in \Gamma$ by $a \in A$ lies in $M = x A + y A$. -/
theorem yElem_mul_mem_oddCurveModule (a : ↥(evenCurveSubalg F)) :
    yElem F * a.1 ∈ oddCurveModule F := by
  rw [mul_comm]
  exact (oddCurveModule F).smul_mem a (yElem_mem_oddCurveModule F)

/-- Membership of $1 + y^4 \in A$. -/
@[simp]
theorem one_add_yElem_pow_four_mem_evenCurveSubalg :
    1 + yElem F ^ 4 ∈ evenCurveSubalg F :=
  (evenCurveSubalg F).add_mem (evenCurveSubalg F).one_mem (yElem_pow_four_mem_evenCurveSubalg F)

/-- The odd $A$-submodule $M = x A + y A \subseteq \Gamma$ is invariant under the derivation $D$:
$D(M) \subseteq M$. -/
theorem curveDeriv_mem_oddCurveModule {m : CurveAlg F} (hm : m ∈ oddCurveModule F) :
    curveDeriv F m ∈ oddCurveModule F := by
  obtain ⟨a₁, a₂, rfl⟩ := (mem_oddCurveModule_iff F m).mp hm
  rw [map_add, Derivation.leibniz, Derivation.leibniz, curveDeriv_xElem, curveDeriv_yElem]
  simp only [smul_eq_mul]
  let b₁ : ↥(evenCurveSubalg F) := subalgDeriv F a₁ - a₂
  let b₂ : ↥(evenCurveSubalg F) :=
    subalgDeriv F a₂ + 2 • (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ * a₁)
  rw [mem_oddCurveModule_iff]
  refine ⟨b₁, b₂, ?_⟩
  have hb₁ : (b₁ : CurveAlg F) = curveDeriv F a₁.1 - a₂.1 := by simp [b₁]
  have hb₂ : (b₂ : CurveAlg F) = curveDeriv F a₂.1 + 2 * (yElem F ^ 2 * a₁.1) := by
    simp only [b₂, Subalgebra.coe_add, coe_subalgDeriv_apply, nsmul_eq_mul, Subalgebra.coe_mul]
    exact congrArg (curveDeriv F a₂.1 + · * (yElem F ^ 2 * a₁.1))
      (map_natCast (evenCurveSubalg F).val 2)
  rw [hb₁, hb₂]
  ring

/-- The subsuperalgebra $J(A, \Delta) = A + \overline{M} \subseteq J(\Gamma, D)$. -/
noncomputable def vectorSubalgebra :
    Subsuperalgebra F (vectorJordanGrading F (curveDeriv F)) where
  carrier := {z | VectorJordan.fst (curveDeriv F) z ∈ evenCurveSubalg F ∧
    VectorJordan.snd (curveDeriv F) z ∈ oddCurveModule F}
  zero_mem' := ⟨(evenCurveSubalg F).zero_mem, (oddCurveModule F).zero_mem⟩
  add_mem' hz₁ hz₂ :=
    ⟨(evenCurveSubalg F).add_mem hz₁.1 hz₂.1, (oddCurveModule F).add_mem hz₁.2 hz₂.2⟩
  smul_mem' c z hz := by
    refine ⟨(evenCurveSubalg F).smul_mem hz.1 c, ?_⟩
    rw [VectorJordan.snd_smul, ← algebraMap_smul ↥(evenCurveSubalg F) c]
    exact (oddCurveModule F).smul_mem (algebraMap F ↥(evenCurveSubalg F) c) hz.2
  proj_mem' i z hz := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_vectorJordanGrading_zero]
      exact ⟨hz.1, (oddCurveModule F).zero_mem⟩
    · rw [proj_vectorJordanGrading_one]
      exact ⟨(evenCurveSubalg F).zero_mem, hz.2⟩
  mul_mem' {z₁ z₂} hz₁ hz₂ := by
    refine ⟨?_, ?_⟩
    · rw [VectorJordan.fst_mul]
      refine (evenCurveSubalg F).add_mem ((evenCurveSubalg F).mul_mem hz₁.1 hz₂.1)
        ((evenCurveSubalg F).sub_mem ?_ ?_)
      · exact oddCurveModule_mul_mem_evenCurveSubalg F
          (curveDeriv_mem_oddCurveModule F hz₁.2) hz₂.2
      · exact oddCurveModule_mul_mem_evenCurveSubalg F
          hz₁.2 (curveDeriv_mem_oddCurveModule F hz₂.2)
    · rw [VectorJordan.snd_mul]
      have h1 : VectorJordan.fst (curveDeriv F) z₁ * VectorJordan.snd (curveDeriv F) z₂ ∈
          oddCurveModule F :=
        (oddCurveModule F).smul_mem ⟨_, hz₁.1⟩ hz₂.2
      have h2 : VectorJordan.snd (curveDeriv F) z₁ * VectorJordan.fst (curveDeriv F) z₂ ∈
          oddCurveModule F := by
        rw [mul_comm]
        exact (oddCurveModule F).smul_mem ⟨_, hz₂.1⟩ hz₁.2
      exact (oddCurveModule F).add_mem h1 h2

/-- Membership characterization for `vectorSubalgebra F`. -/
@[simp, grind =]
theorem mem_vectorSubalgebra_iff (z : VectorJordan (curveDeriv F)) :
    z ∈ vectorSubalgebra F ↔
      VectorJordan.fst (curveDeriv F) z ∈ evenCurveSubalg F ∧
        VectorJordan.snd (curveDeriv F) z ∈ oddCurveModule F :=
  Iff.rfl

/-- Embed an element $a \in A$ into the even part of $J(A, \Delta)$. -/
noncomputable def vsEven (a : ↥(evenCurveSubalg F)) : ↥(vectorSubalgebra F) :=
  ⟨VectorJordan.even (curveDeriv F) a.1,
    (mem_vectorSubalgebra_iff F _).mpr ⟨a.2, (oddCurveModule F).zero_mem⟩⟩

/-- Embed an element $m \in M$ as $\overline{m}$ into the odd part of $J(A, \Delta)$. -/
noncomputable def vsOdd (m : ↥(oddCurveModule F)) : ↥(vectorSubalgebra F) :=
  ⟨VectorJordan.odd (curveDeriv F) m.1,
    (mem_vectorSubalgebra_iff F _).mpr ⟨(evenCurveSubalg F).zero_mem, m.2⟩⟩

/-- Coercion of `vsEven F a` to `VectorJordan (curveDeriv F)`. -/
@[simp, grind =]
theorem coe_vsEven (a : ↥(evenCurveSubalg F)) :
    ((vsEven F a : ↥(vectorSubalgebra F)) : VectorJordan (curveDeriv F)) =
      VectorJordan.even (curveDeriv F) a.1 := by
  simp [vsEven]

/-- Coercion of `vsOdd F m` to `VectorJordan (curveDeriv F)`. -/
@[simp, grind =]
theorem coe_vsOdd (m : ↥(oddCurveModule F)) :
    ((vsOdd F m : ↥(vectorSubalgebra F)) : VectorJordan (curveDeriv F)) =
      VectorJordan.odd (curveDeriv F) m.1 := by
  simp [vsOdd]

/-- Membership in the even part `(vectorSubalgebra F).grading 0` means vanishing odd coordinate. -/
@[grind =]
theorem mem_vectorSubalgebra_zero_iff (z : ↥(vectorSubalgebra F)) :
    z ∈ (vectorSubalgebra F).grading 0 ↔
      VectorJordan.snd (curveDeriv F) (z : VectorJordan (curveDeriv F)) = 0 :=
  (Subsuperalgebra.mem_grading_iff (S := vectorSubalgebra F)).trans
    (mem_vectorJordanGrading_zero_iff (D := curveDeriv F))

/-- Membership in the odd part `(vectorSubalgebra F).grading 1` means vanishing even coordinate. -/
@[grind =]
theorem mem_vectorSubalgebra_one_iff (z : ↥(vectorSubalgebra F)) :
    z ∈ (vectorSubalgebra F).grading 1 ↔
      VectorJordan.fst (curveDeriv F) (z : VectorJordan (curveDeriv F)) = 0 :=
  (Subsuperalgebra.mem_grading_iff (S := vectorSubalgebra F)).trans
    (mem_vectorJordanGrading_one_iff (D := curveDeriv F))

/-- Every `vsEven F a` belongs to `(vectorSubalgebra F).grading 0`. -/
theorem vsEven_mem_zero (a : ↥(evenCurveSubalg F)) :
    vsEven F a ∈ (vectorSubalgebra F).grading 0 :=
  (mem_vectorSubalgebra_zero_iff F (vsEven F a)).mpr rfl

/-- Every `vsOdd F m` belongs to `(vectorSubalgebra F).grading 1`. -/
theorem vsOdd_mem_one (m : ↥(oddCurveModule F)) :
    vsOdd F m ∈ (vectorSubalgebra F).grading 1 :=
  (mem_vectorSubalgebra_one_iff F (vsOdd F m)).mpr rfl

/-- `vsEven` maps `0` to `0`. -/
@[simp]
theorem vsEven_zero : vsEven F 0 = 0 :=
  Subtype.ext rfl

/-- `vsOdd` maps `0` to `0`. -/
@[simp]
theorem vsOdd_zero : vsOdd F 0 = 0 :=
  Subtype.ext rfl

/-- Additivity of `vsEven`. -/
theorem vsEven_add (a b : ↥(evenCurveSubalg F)) :
    vsEven F (a + b) = vsEven F a + vsEven F b :=
  Subtype.ext (VectorJordan.even_add (curveDeriv F) a.1 b.1)

/-- Additivity of `vsOdd`. -/
theorem vsOdd_add (m₁ m₂ : ↥(oddCurveModule F)) :
    vsOdd F (m₁ + m₂) = vsOdd F m₁ + vsOdd F m₂ :=
  Subtype.ext (VectorJordan.odd_add (curveDeriv F) m₁.1 m₂.1)

/-- Subtraction under `vsEven`. -/
theorem vsEven_sub (a b : ↥(evenCurveSubalg F)) :
    vsEven F (a - b) = vsEven F a - vsEven F b :=
  Subtype.ext (VectorJordan.even_sub (curveDeriv F) a.1 b.1)

/-- Subtraction under `vsOdd`. -/
theorem vsOdd_sub (m₁ m₂ : ↥(oddCurveModule F)) :
    vsOdd F (m₁ - m₂) = vsOdd F m₁ - vsOdd F m₂ :=
  Subtype.ext (VectorJordan.odd_sub (curveDeriv F) m₁.1 m₂.1)

/-- Negation under `vsEven`. -/
theorem vsEven_neg (a : ↥(evenCurveSubalg F)) : vsEven F (-a) = -vsEven F a :=
  Subtype.ext (VectorJordan.even_neg (curveDeriv F) a.1)

/-- Negation under `vsOdd`. -/
theorem vsOdd_neg (m : ↥(oddCurveModule F)) : vsOdd F (-m) = -vsOdd F m :=
  Subtype.ext (VectorJordan.odd_neg (curveDeriv F) m.1)

/-- Injectivity of `vsEven F`. -/
theorem vsEven_injective : Function.Injective (vsEven F) := by
  intro a b h
  exact Subtype.ext
    (congrArg (fun z : ↥(vectorSubalgebra F) ↦ VectorJordan.fst (curveDeriv F) z.1) h)

/-- Injectivity of `vsOdd F`. -/
theorem vsOdd_injective : Function.Injective (vsOdd F) := by
  intro m₁ m₂ h
  exact Subtype.ext
    (congrArg (fun z : ↥(vectorSubalgebra F) ↦ VectorJordan.snd (curveDeriv F) z.1) h)

/-- Product of two even elements in $J(A, \Delta)$: `vsEven a * vsEven b = vsEven (a * b)`. -/
@[simp, grind =]
theorem vsEven_mul_vsEven (a b : ↥(evenCurveSubalg F)) :
    vsEven F a * vsEven F b = vsEven F (a * b) :=
  Subtype.ext (VectorJordan.even_mul_even (curveDeriv F) a.1 b.1)

/-- Product of an even element and an odd element in $J(A, \Delta)$:
`vsEven a * vsOdd m = vsOdd (a • m)`. -/
@[simp, grind =]
theorem vsEven_mul_vsOdd (a : ↥(evenCurveSubalg F)) (m : ↥(oddCurveModule F)) :
    vsEven F a * vsOdd F m = vsOdd F (a • m) :=
  Subtype.ext (VectorJordan.even_mul_odd (curveDeriv F) a.1 m.1)

/-- Product of an odd element and an even element in $J(A, \Delta)$:
`vsOdd m * vsEven a = vsOdd (a • m)`. -/
@[simp, grind =]
theorem vsOdd_mul_vsEven (m : ↥(oddCurveModule F)) (a : ↥(evenCurveSubalg F)) :
    vsOdd F m * vsEven F a = vsOdd F (a • m) := by
  apply Subtype.ext
  rw [Subsuperalgebra.coe_mul, coe_vsOdd, coe_vsEven, VectorJordan.odd_mul_even, coe_vsOdd]
  congr 1
  change m.1 * a.1 = a.1 * m.1
  ring

/-- Left multiplication by the multiplicative unit `vsEven F 1` in $J(A, \Delta)$. -/
@[simp]
theorem vsEven_one_mul (z : ↥(vectorSubalgebra F)) : vsEven F 1 * z = z := by
  apply Subtype.ext
  rw [Subsuperalgebra.coe_mul, coe_vsEven, Subalgebra.coe_one]
  exact one_mul z.1

/-- Right multiplication by the multiplicative unit `vsEven F 1` in $J(A, \Delta)$. -/
@[simp]
theorem mul_vsEven_one (z : ↥(vectorSubalgebra F)) : z * vsEven F 1 = z := by
  apply Subtype.ext
  rw [Subsuperalgebra.coe_mul, coe_vsEven, Subalgebra.coe_one]
  exact mul_one z.1

/-- Canonical decomposition `z = vsEven (fst z) + vsOdd (snd z)` in $J(A, \Delta)$. -/
theorem vsEven_add_vsOdd (z : ↥(vectorSubalgebra F)) :
    vsEven F ⟨VectorJordan.fst (curveDeriv F) z.1,
        ((mem_vectorSubalgebra_iff F z.1).mp z.2).1⟩ +
      vsOdd F ⟨VectorJordan.snd (curveDeriv F) z.1,
        ((mem_vectorSubalgebra_iff F z.1).mp z.2).2⟩ = z :=
  Subtype.ext (VectorJordan.even_add_odd_fst_snd (curveDeriv F) z.1)

/-- $J(A, \Delta)$ is unital with two-sided identity `vsEven F 1`. -/
theorem isUnital_vectorSubalgebra : IsUnital ↥(vectorSubalgebra F) :=
  ⟨⟨vsEven F 1, fun z ↦ ⟨vsEven_one_mul F z, mul_vsEven_one F z⟩⟩⟩

/-- Whenever `2` is invertible in `F` (in particular, over any field of characteristic zero),
$J(A, \Delta)$ is a special Jordan superalgebra. -/
theorem isSpecialJordanSuperalgebra_vectorSubalgebra [Invertible (2 : F)] :
    IsSpecialJordanSuperalgebra F (vectorSubalgebra F).grading :=
  (vectorSubalgebra F).isSpecialJordanSuperalgebra F
    (isSpecialJordanSuperalgebra_vectorJordan F (curveDeriv F))

end SubsuperalgebraConstruction

/-! ### 2. Odd multiplication formulas and Shestakov--Zhelyabin table -/

section OddMultiplication

variable (F : Type*) [CommRing F]

/-- Odd product formula for $\overline{x a} \cdot \overline{x b} = D_{11}(a) b - a D_{11}(b)$ in
$J(A, \Delta)$. -/
theorem vsOdd_x_mul_vsOdd_x (a b : ↥(evenCurveSubalg F)) :
    vsOdd F ⟨xElem F * a.1, xElem_mul_mem_oddCurveModule F a⟩ *
      vsOdd F ⟨xElem F * b.1, xElem_mul_mem_oddCurveModule F b⟩ =
    vsEven F (deriv11 F a * b - a * deriv11 F b) := by
  apply Subtype.ext
  apply VectorJordan.ext (curveDeriv F)
  · rw [Subsuperalgebra.coe_mul, coe_vsOdd, coe_vsOdd, VectorJordan.odd_mul_odd,
      VectorJordan.fst_even, coe_vsEven, VectorJordan.fst_even]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, coe_deriv11_apply, Derivation.leibniz,
      curveDeriv_xElem, smul_eq_mul]
    calc
      (xElem F * curveDeriv F a.1 + a.1 * (2 * yElem F ^ 3)) * (xElem F * b.1) -
          xElem F * a.1 * (xElem F * curveDeriv F b.1 + b.1 * (2 * yElem F ^ 3))
        = xElem F ^ 2 * (curveDeriv F a.1 * b.1 - a.1 * curveDeriv F b.1) := by ring
      _ = (1 - yElem F ^ 4) * curveDeriv F a.1 * b.1 -
            a.1 * ((1 - yElem F ^ 4) * curveDeriv F b.1) := by
        rw [xElem_sq]; ring
  · simp

/-- Odd product formula for $\overline{y a} \cdot \overline{y b} = D_{22}(a) b - a D_{22}(b)$ in
$J(A, \Delta)$. -/
theorem vsOdd_y_mul_vsOdd_y (a b : ↥(evenCurveSubalg F)) :
    vsOdd F ⟨yElem F * a.1, yElem_mul_mem_oddCurveModule F a⟩ *
      vsOdd F ⟨yElem F * b.1, yElem_mul_mem_oddCurveModule F b⟩ =
    vsEven F (deriv22 F a * b - a * deriv22 F b) := by
  apply Subtype.ext
  apply VectorJordan.ext (curveDeriv F)
  · rw [Subsuperalgebra.coe_mul, coe_vsOdd, coe_vsOdd, VectorJordan.odd_mul_odd,
      VectorJordan.fst_even, coe_vsEven, VectorJordan.fst_even]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, coe_deriv22_apply, Derivation.leibniz,
      curveDeriv_yElem, smul_eq_mul]
    ring
  · simp

/-- Odd product formula for
$\overline{x a} \cdot \overline{y b} = (1 + y^4) a b + D_{12}(a) b - a D_{12}(b)$ in
$J(A, \Delta)$. -/
theorem vsOdd_x_mul_vsOdd_y (a b : ↥(evenCurveSubalg F)) :
    vsOdd F ⟨xElem F * a.1, xElem_mul_mem_oddCurveModule F a⟩ *
      vsOdd F ⟨yElem F * b.1, yElem_mul_mem_oddCurveModule F b⟩ =
    vsEven F (⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ * a * b +
      deriv12 F a * b - a * deriv12 F b) := by
  apply Subtype.ext
  apply VectorJordan.ext (curveDeriv F)
  · rw [Subsuperalgebra.coe_mul, coe_vsOdd, coe_vsOdd, VectorJordan.odd_mul_odd,
      VectorJordan.fst_even, coe_vsEven, VectorJordan.fst_even]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, coe_deriv12_apply,
      Derivation.leibniz, curveDeriv_xElem, curveDeriv_yElem, smul_eq_mul]
    calc
      (xElem F * curveDeriv F a.1 + a.1 * (2 * yElem F ^ 3)) * (yElem F * b.1) -
          xElem F * a.1 * (yElem F * curveDeriv F b.1 + b.1 * -xElem F)
        = (xElem F ^ 2 + 2 * yElem F ^ 4) * a.1 * b.1 +
            xElem F * yElem F * curveDeriv F a.1 * b.1 -
            a.1 * (xElem F * yElem F * curveDeriv F b.1) := by ring
      _ = (1 + yElem F ^ 4) * a.1 * b.1 +
            xElem F * yElem F * curveDeriv F a.1 * b.1 -
            a.1 * (xElem F * yElem F * curveDeriv F b.1) := by
        rw [xElem_sq]; ring
  · simp

/-- Odd product formula for
$\overline{y a} \cdot \overline{x b} = -(1 + y^4) a b + D_{12}(a) b - a D_{12}(b)$ in
$J(A, \Delta)$. -/
theorem vsOdd_y_mul_vsOdd_x (a b : ↥(evenCurveSubalg F)) :
    vsOdd F ⟨yElem F * a.1, yElem_mul_mem_oddCurveModule F a⟩ *
      vsOdd F ⟨xElem F * b.1, xElem_mul_mem_oddCurveModule F b⟩ =
    vsEven F (-⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ * a * b +
      deriv12 F a * b - a * deriv12 F b) := by
  have hanti := odd_mul_odd_anticomm (R := F) (𝒥 := (vectorSubalgebra F).grading)
    (vsOdd_mem_one F ⟨yElem F * a.1, yElem_mul_mem_oddCurveModule F a⟩)
    (vsOdd_mem_one F ⟨xElem F * b.1, xElem_mul_mem_oddCurveModule F b⟩)
  rw [hanti, vsOdd_x_mul_vsOdd_y F b a, ← vsEven_neg]
  congr 1
  ring

/-- Explicit verification of the Shestakov--Zhelyabin odd product relation (8) on
$J(A, \Delta) = A + \overline{M}$ with generators $x_1 = \overline{x}$, $x_2 = \overline{y}$,
structure constants $\gamma_{11} = \gamma_{22} = 0$, $\gamma_{12} = 1 + y^4$,
$\gamma_{21} = -(1 + y^4)$, and derivations $D_{11}, D_{12}, D_{21} = D_{12}, D_{22} \in \Delta$. -/
theorem vectorSubalgebra_odd_mul_table :
    let x₁ := vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩
    let x₂ := vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩
    let gen : Fin 2 → ↥(vectorSubalgebra F) := ![x₁, x₂]
    let γ₁₂ : ↥(evenCurveSubalg F) :=
      ⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩
    let gamma : Fin 2 → Fin 2 → ↥(evenCurveSubalg F) :=
      ![![0, γ₁₂], ![-γ₁₂, 0]]
    let dij : Fin 2 → Fin 2 → Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F) :=
      ![![deriv11 F, deriv12 F], ![deriv12 F, deriv22 F]]
    (∀ i j : Fin 2, dij i j = deriv11 F ∨ dij i j = deriv12 F ∨ dij i j = deriv22 F) ∧
      (∀ (i j : Fin 2) (a b : ↥(evenCurveSubalg F)),
        (vsEven F a * gen i) * (vsEven F b * gen j) =
          vsEven F (gamma i j * a * b + dij i j a * b - a * dij j i b)) := by
  refine ⟨fun i j ↦ ?_, fun i j a b ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · have hx (c : ↥(evenCurveSubalg F)) :
        vsEven F c * vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ =
          vsOdd F ⟨xElem F * c.1, xElem_mul_mem_oddCurveModule F c⟩ := by
      apply Subtype.ext
      ext <;> simp [Algebra.smul_def, mul_comm]
    have hy (c : ↥(evenCurveSubalg F)) :
        vsEven F c * vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
          vsOdd F ⟨yElem F * c.1, yElem_mul_mem_oddCurveModule F c⟩ := by
      apply Subtype.ext
      ext <;> simp [Algebra.smul_def, mul_comm]
    fin_cases i <;> fin_cases j <;>
      simp [hx, hy, vsOdd_x_mul_vsOdd_x, vsOdd_x_mul_vsOdd_y,
        vsOdd_y_mul_vsOdd_x, vsOdd_y_mul_vsOdd_y]

end OddMultiplication

/-! ### 3. Simplicity of `J(A, Δ)` -/

section Simplicity

private lemma vsEven_mul_xBar_eq {F : Type*} [CommRing F] (r : ↥(evenCurveSubalg F)) :
    vsEven F r * vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ =
      vsOdd F ⟨xElem F * r.1, xElem_mul_mem_oddCurveModule F r⟩ := by
  apply Subtype.ext
  ext <;> simp [Algebra.smul_def, mul_comm]

private lemma vsEven_mul_yBar_eq {F : Type*} [CommRing F] (r : ↥(evenCurveSubalg F)) :
    vsEven F r * vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsOdd F ⟨yElem F * r.1, yElem_mul_mem_oddCurveModule F r⟩ := by
  apply Subtype.ext
  ext <;> simp [Algebra.smul_def, mul_comm]

private lemma vsEven_mul_xBar_mul_xBar {F : Type*} [CommRing F] (r : ↥(evenCurveSubalg F)) :
    (vsEven F r * vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩) *
        vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ =
      vsEven F (deriv11 F r) := by
  have hx1 : vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ =
      vsOdd F ⟨xElem F * (1 : ↥(evenCurveSubalg F)).1, xElem_mul_mem_oddCurveModule F 1⟩ := by
    apply Subtype.ext; ext <;> simp
  rw [vsEven_mul_xBar_eq, hx1, vsOdd_x_mul_vsOdd_x F r 1, Derivation.map_one_eq_zero,
    mul_one, mul_zero, sub_zero]

private lemma vsEven_mul_yBar_mul_yBar {F : Type*} [CommRing F] (r : ↥(evenCurveSubalg F)) :
    (vsEven F r * vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩) *
        vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsEven F (deriv22 F r) := by
  have hy1 : vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsOdd F ⟨yElem F * (1 : ↥(evenCurveSubalg F)).1, yElem_mul_mem_oddCurveModule F 1⟩ := by
    apply Subtype.ext; ext <;> simp
  rw [vsEven_mul_yBar_eq, hy1, vsOdd_y_mul_vsOdd_y F r 1, Derivation.map_one_eq_zero,
    mul_one, mul_zero, sub_zero]

private lemma vsEven_mul_xBar_mul_yBar {F : Type*} [CommRing F] (r : ↥(evenCurveSubalg F)) :
    (vsEven F r * vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩) *
        vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsEven F (⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ * r +
        deriv12 F r) := by
  have hy1 : vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsOdd F ⟨yElem F * (1 : ↥(evenCurveSubalg F)).1, yElem_mul_mem_oddCurveModule F 1⟩ := by
    apply Subtype.ext; ext <;> simp
  rw [vsEven_mul_xBar_eq, hy1, vsOdd_x_mul_vsOdd_y F r 1, Derivation.map_one_eq_zero,
    mul_one, mul_one, mul_zero, sub_zero]

private lemma associator_vsEven_xBar_xBar {F : Type*} [CommRing F] (a : ↥(evenCurveSubalg F)) :
    associator (vsEven F a) (vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩)
      (vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩) = vsEven F (deriv11 F a) := by
  rw [associator_apply, vsEven_mul_xBar_mul_xBar]
  have hx0 : vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ *
      vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ = 0 := by
    have h := vsEven_mul_xBar_mul_xBar (1 : ↥(evenCurveSubalg F))
    rwa [vsEven_one_mul, Derivation.map_one_eq_zero, vsEven_zero] at h
  rw [hx0, mul_zero, sub_zero]

private lemma associator_vsEven_yBar_yBar {F : Type*} [CommRing F] (a : ↥(evenCurveSubalg F)) :
    associator (vsEven F a) (vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩)
      (vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩) = vsEven F (deriv22 F a) := by
  rw [associator_apply, vsEven_mul_yBar_mul_yBar]
  have hy0 : vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ *
      vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ = 0 := by
    have h := vsEven_mul_yBar_mul_yBar (1 : ↥(evenCurveSubalg F))
    rwa [vsEven_one_mul, Derivation.map_one_eq_zero, vsEven_zero] at h
  rw [hy0, mul_zero, sub_zero]

private lemma associator_vsEven_xBar_yBar {F : Type*} [CommRing F] (a : ↥(evenCurveSubalg F)) :
    associator (vsEven F a) (vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩)
      (vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩) = vsEven F (deriv12 F a) := by
  rw [associator_apply, vsEven_mul_xBar_mul_yBar]
  have hxy : vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩ *
      vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩ =
      vsEven F ⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ := by
    have h := vsEven_mul_xBar_mul_yBar (1 : ↥(evenCurveSubalg F))
    rwa [vsEven_one_mul, mul_one, Derivation.map_one_eq_zero, add_zero] at h
  rw [hxy, vsEven_mul_vsEven, mul_comm a, ← vsEven_sub, add_sub_cancel_left]

/-- Over any field $F$ of characteristic zero, the subsuperalgebra
$J(A, \Delta) = A + \overline{M}$ is a simple superalgebra. -/
theorem isSimpleSuperalgebra_vectorSubalgebra (F : Type*) [Field F] [CharZero F] :
    BinaryLie.IsSimpleSuperalgebra F (vectorSubalgebra F).grading := by
  refine ⟨⟨vsEven F 1, vsEven F 1, fun h11 ↦ ?_⟩, fun I ⟨hI_gr, hIL, hIR⟩ ↦ ?_⟩
  · have h10 : (1 : ↥(evenCurveSubalg F)) = 0 :=
      vsEven_injective F (by simpa [vsEven_one_mul] using h11)
    exact one_ne_zero h10
  · let xBar := vsOdd F ⟨xElem F, xElem_mem_oddCurveModule F⟩
    let yBar := vsOdd F ⟨yElem F, yElem_mem_oddCurveModule F⟩
    let I₀ : Ideal ↥(evenCurveSubalg F) :=
      { carrier := {r : ↥(evenCurveSubalg F) | vsEven F r ∈ I}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change vsEven F (a + b) ∈ I
          rw [vsEven_add]
          exact I.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          change vsEven F (c * a) ∈ I
          rw [← vsEven_mul_vsEven]
          exact hIL (vsEven F c) (vsEven F a) ha }
    have hI₀_11 : I₀.IsDifferential (deriv11 F) := fun r hr ↦ by
      change vsEven F (deriv11 F r) ∈ I
      rw [← vsEven_mul_xBar_mul_xBar]
      exact hIR _ (hIR _ hr xBar) xBar
    have hI₀_12 : I₀.IsDifferential (deriv12 F) := fun r hr ↦ by
      have hmem : vsEven F (⟨1 + yElem F ^ 4,
          one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ * r + deriv12 F r) ∈ I := by
        rw [← vsEven_mul_xBar_mul_yBar]
        exact hIR _ (hIR _ hr xBar) yBar
      have hsub := I.sub_mem hmem (I₀.mul_mem_left
        ⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ hr)
      change vsEven F (deriv12 F r) ∈ I
      rwa [vsEven_add, add_sub_cancel_left] at hsub
    have hI₀_22 : I₀.IsDifferential (deriv22 F) := fun r hr ↦ by
      change vsEven F (deriv22 F r) ∈ I
      rw [← vsEven_mul_yBar_mul_yBar]
      exact hIR _ (hIR _ hr yBar) yBar
    have hI₀_D : I₀.IsDifferential (subalgDeriv F) := fun r hr ↦ by
      rw [subalgDeriv_eq_deriv11_add_y_sq_deriv22 F]
      exact I₀.add_mem (hI₀_11 hr) (I₀.mul_mem_left _ (hI₀_22 hr))
    have hSimpleD :=
      (Derivation.isSimpleDifferentialRing_iff.mp (isSimpleDifferentialRing_subalgDeriv F)).2
    rcases hSimpleD hI₀_D with hbot | htop
    · left
      have hI_le_odd : ∀ u ∈ I, u ∈ (vectorSubalgebra F).grading 1 := by
        intro u hu
        rw [mem_vectorSubalgebra_one_iff]
        have hu0 : proj (vectorSubalgebra F).grading 0 u ∈ I := hI_gr 0 u hu
        have hproj : proj (vectorSubalgebra F).grading 0 u =
            vsEven F ⟨VectorJordan.fst (curveDeriv F) u.1,
              ((mem_vectorSubalgebra_iff F u.1).mp u.2).1⟩ :=
          Subtype.ext (by
            rw [Subsuperalgebra.coe_proj_grading, proj_vectorJordanGrading_zero, coe_vsEven])
        rw [hproj] at hu0
        have ha0 : (⟨VectorJordan.fst (curveDeriv F) u.1,
            ((mem_vectorSubalgebra_iff F u.1).mp u.2).1⟩ : ↥(evenCurveSubalg F)) = 0 := by
          rw [← Ideal.mem_bot, ← hbot]
          exact hu0
        exact congrArg Subtype.val ha0
      have hI_mul_odd : ∀ u ∈ I, ∀ w ∈ (vectorSubalgebra F).grading 1, u * w = 0 := by
        intro u hu w hw
        have huw_I : u * w ∈ I := hIR u hu w
        have huw_odd : u * w ∈ (vectorSubalgebra F).grading 1 := hI_le_odd (u * w) huw_I
        have huw_even : u * w ∈ (vectorSubalgebra F).grading 0 := by
          have hm := IsJordanSuperalgebra.mul_mem_grading (R := F) (hI_le_odd u hu) hw
          rwa [(by decide : (1 : ZMod 2) + 1 = 0)] at hm
        exact eq_zero_of_mem_of_mem_add_one (vectorSubalgebra F).grading (i := 0) huw_even huw_odd
      have h_kill_assoc : ∀ {u : ↥(vectorSubalgebra F)}, u ∈ I →
          ∀ (a b : ↥(evenCurveSubalg F)) {v w : ↥(vectorSubalgebra F)},
            v ∈ (vectorSubalgebra F).grading 1 → w ∈ (vectorSubalgebra F).grading 1 →
            u * (vsEven F a * associator (vsEven F b) v w) = 0 := by
        intro u hu a b v w hv hw
        have hmid1 := associator_mul_middle (R := F) (𝒥 := (vectorSubalgebra F).grading)
          (vsEven_mem_zero F b) (vsEven_mem_zero F a) hv hw
        simp only [koszulSign_zero_left, koszulSign_one_one, one_smul, Units.neg_smul] at hmid1
        have h0_assoc : associator (vsEven F b) (vsEven F a) w = 0 := by
          apply Subtype.ext
          ext <;> simp [associator_apply] <;> ring
        rw [h0_assoc, zero_mul, neg_zero, add_zero] at hmid1
        rw [← hmid1]
        have hav : vsEven F a * v ∈ (vectorSubalgebra F).grading 1 := by
          simpa using IsJordanSuperalgebra.mul_mem_grading (R := F) (vsEven_mem_zero F a) hv
        have hmid2 := associator_mul_middle (R := F) (𝒥 := (vectorSubalgebra F).grading)
          (vsEven_mem_zero F b) (hI_le_odd u hu) hav hw
        simp only [koszulSign_zero_left, koszulSign_one_one, one_smul, Units.neg_smul] at hmid2
        have hu_av : u * (vsEven F a * v) = 0 := hI_mul_odd u hu (vsEven F a * v) hav
        have hassoc_I : associator (vsEven F b) u w ∈ I := by
          rw [associator_apply, hI_mul_odd u hu w hw, mul_zero, sub_zero]
          exact hIR (vsEven F b * u) (hIL (vsEven F b) u hu) w
        have hassoc_v : associator (vsEven F b) u w * (vsEven F a * v) = 0 :=
          hI_mul_odd _ hassoc_I _ hav
        rw [hu_av, associator_zero_mid, hassoc_v, neg_zero, add_zero] at hmid2
        exact hmid2.symm
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_bot]
      obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, h1⟩ := one_eq_linear_comb_delta F
      have hone_decomp : vsEven F 1 =
          vsEven F a₁ * associator (vsEven F b₁) xBar xBar +
            vsEven F a₂ * associator (vsEven F b₂) xBar yBar +
            vsEven F a₃ * associator (vsEven F b₃) yBar yBar := by
        rw [associator_vsEven_xBar_xBar, associator_vsEven_xBar_yBar, associator_vsEven_yBar_yBar,
          vsEven_mul_vsEven, vsEven_mul_vsEven, vsEven_mul_vsEven, ← vsEven_add, ← vsEven_add,
          ← h1]
      calc
        u = u * vsEven F 1 := (mul_vsEven_one F u).symm
        _ = u * (vsEven F a₁ * associator (vsEven F b₁) xBar xBar) +
              u * (vsEven F a₂ * associator (vsEven F b₂) xBar yBar) +
              u * (vsEven F a₃ * associator (vsEven F b₃) yBar yBar) := by
          rw [hone_decomp, mul_add, mul_add]
        _ = 0 := by
          rw [h_kill_assoc hu a₁ b₁ (vsOdd_mem_one F _) (vsOdd_mem_one F _),
            h_kill_assoc hu a₂ b₂ (vsOdd_mem_one F _) (vsOdd_mem_one F _),
            h_kill_assoc hu a₃ b₃ (vsOdd_mem_one F _) (vsOdd_mem_one F _),
            add_zero, add_zero]
    · right
      rw [eq_top_iff]
      intro z _
      have h1' : (1 : ↥(evenCurveSubalg F)) ∈ I₀ := htop ▸ Submodule.mem_top
      have h1 : vsEven F 1 ∈ I := h1'
      simpa using hIR (vsEven F 1) h1 z

end Simplicity

/-! ### 4. Non-cyclicity of the odd part and non-isomorphism with `J(Γ₀, D₀)` -/

section NonIsomorphism

/-- Over any integral domain $F$ (in particular, over any field of characteristic zero), the odd
part $(J(A, \Delta))_1 = \overline{M}$ is not cyclic over $A$. -/
theorem not_isCyclic_odd_vectorSubalgebra (F : Type*) [CommRing F] [IsDomain F] :
    ¬ ∃ z ∈ (vectorSubalgebra F).grading 1,
      ∀ w ∈ (vectorSubalgebra F).grading 1, ∃ a : ↥(evenCurveSubalg F), vsEven F a * z = w := by
  rintro ⟨z, hz1, hgen⟩
  let m : CurveAlg F := VectorJordan.snd (curveDeriv F) z.1
  have hm_mem : m ∈ oddCurveModule F := ((mem_vectorSubalgebra_iff F z.1).mp z.2).2
  have hz_eq : z = vsOdd F ⟨m, hm_mem⟩ :=
    Subtype.ext (VectorJordan.ext (curveDeriv F) ((mem_vectorSubalgebra_one_iff F z).mp hz1) rfl)
  apply not_exists_span_singleton_oddCurveModule (F := F)
  refine ⟨m, le_antisymm
    ((Submodule.span_singleton_le_iff_mem m (oddCurveModule F)).mpr hm_mem) fun u hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := hgen (vsOdd F ⟨u, hu⟩) (vsOdd_mem_one F ⟨u, hu⟩)
  rw [hz_eq, vsEven_mul_vsOdd] at ha
  have ham : a • m = u := congrArg Subtype.val (vsOdd_injective F ha)
  rw [← ham]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton m))

/-- Over any integral domain $F$, no single odd element generates $(J(A, \Delta))_1$ under
multiplication by $(J(A, \Delta))_0$. -/
theorem not_exists_odd_generator_vectorSubalgebra (F : Type*) [CommRing F] [IsDomain F] :
    ¬ ∃ z ∈ (vectorSubalgebra F).grading 1,
      ∀ w ∈ (vectorSubalgebra F).grading 1,
        ∃ a ∈ (vectorSubalgebra F).grading 0, a * z = w := by
  rintro ⟨z, hz1, hgen⟩
  refine not_isCyclic_odd_vectorSubalgebra F ⟨z, hz1, fun w hw ↦ ?_⟩
  obtain ⟨a, ha0, haw⟩ := hgen w hw
  have ha_fst : VectorJordan.fst (curveDeriv F) a.1 ∈ evenCurveSubalg F :=
    ((mem_vectorSubalgebra_iff F a.1).mp a.2).1
  refine ⟨⟨VectorJordan.fst (curveDeriv F) a.1, ha_fst⟩, ?_⟩
  have ha_eq : vsEven F ⟨VectorJordan.fst (curveDeriv F) a.1, ha_fst⟩ = a :=
    Subtype.ext (VectorJordan.ext (curveDeriv F) rfl
      ((mem_vectorSubalgebra_zero_iff F a).mp ha0).symm)
  rwa [ha_eq]

/-- Over any integral domain $F$ (in particular, over any field $F$ of characteristic zero),
$J(A, \Delta)$ is not isomorphic as a superalgebra to $J(\Gamma_0, D_0)$ for any commutative
$F$-algebra $\Gamma_0$ and derivation $D_0$. -/
theorem not_superAlgEquiv_vectorJordan (F : Type*) [CommRing F] [IsDomain F]
    (Γ₀ : Type*) [CommRing Γ₀] [Algebra F Γ₀] (D₀ : Derivation F Γ₀ Γ₀) :
    IsEmpty (BinaryLie.SuperAlgEquiv F
      (vectorSubalgebra F).grading (vectorJordanGrading F D₀)) := by
  refine ⟨fun e ↦ ?_⟩
  let z : ↥(vectorSubalgebra F) := e.symm (VectorJordan.odd D₀ 1)
  have hz1 : z ∈ (vectorSubalgebra F).grading 1 :=
    (e.map_grading_iff 1 z).mp (by
      rw [e.apply_symm_apply, mem_vectorJordanGrading_one_iff, VectorJordan.fst_odd])
  refine not_exists_odd_generator_vectorSubalgebra F ⟨z, hz1, fun w hw ↦ ?_⟩
  have hew0 : VectorJordan.fst D₀ (e w) = 0 :=
    (mem_vectorJordanGrading_one_iff).mp ((e.map_grading_iff 1 w).mpr hw)
  let b₀ : Γ₀ := VectorJordan.snd D₀ (e w)
  have hew_eq : e w = VectorJordan.odd D₀ b₀ :=
    VectorJordan.ext D₀ hew0 rfl
  let a : ↥(vectorSubalgebra F) := e.symm (VectorJordan.even D₀ b₀)
  have ha0 : a ∈ (vectorSubalgebra F).grading 0 :=
    (e.map_grading_iff 0 a).mp (by
      rw [e.apply_symm_apply, mem_vectorJordanGrading_zero_iff, VectorJordan.snd_even])
  have hmul : e (a * z) = e w := by
    rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply, VectorJordan.even_mul_odd, mul_one,
      hew_eq]
  exact ⟨a, ha0, EquivLike.injective e hmul⟩

/-- Ungraded ring strengthening of Theorem 1: over any field $F$ of characteristic zero,
$J(A, \Delta)$ is not isomorphic to $J(\Gamma_0, D_0)$ even as an ungraded non-associative ring
(`RingEquiv`), for any commutative base ring $R_0$, commutative $R_0$-algebra $\Gamma_0$, and
derivation $D_0$. -/
theorem not_ringEquiv_vectorJordan (F : Type*) [Field F] [CharZero F]
    (R₀ : Type*) [CommRing R₀] (Γ₀ : Type*) [CommRing Γ₀] [Algebra R₀ Γ₀]
    (D₀ : Derivation R₀ Γ₀ Γ₀) :
    IsEmpty (↥(vectorSubalgebra F) ≃+* VectorJordan D₀) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : IsDomain (CurveAlg F) := isDomain_curveAlg F
  let _ : IsDomain ↥(evenCurveSubalg F) := isDomain_evenCurveSubalg F
  have hcomm_even :
      ∀ z : ↥(vectorSubalgebra F), (∀ w, z * w = w * z) →
        ∃ a : ↥(evenCurveSubalg F), z = vsEven F a := by
    intro z hz
    let a : ↥(evenCurveSubalg F) :=
      ⟨VectorJordan.fst (curveDeriv F) z.1, ((mem_vectorSubalgebra_iff F z.1).mp z.2).1⟩
    let m : ↥(oddCurveModule F) :=
      ⟨VectorJordan.snd (curveDeriv F) z.1, ((mem_vectorSubalgebra_iff F z.1).mp z.2).2⟩
    have hz_eq : z = vsEven F a + vsOdd F m := (vsEven_add_vsOdd F z).symm
    have hm_mul_zero : ∀ n : ↥(oddCurveModule F), vsOdd F m * vsOdd F n = 0 := by
      intro n
      have hcomm := hz (vsOdd F n)
      rw [hz_eq, add_mul, mul_add, vsEven_mul_vsOdd, vsOdd_mul_vsEven] at hcomm
      have hmn_eq : vsOdd F m * vsOdd F n = vsOdd F n * vsOdd F m :=
        add_left_cancel hcomm
      have hanti := odd_mul_odd_anticomm (R := F) (𝒥 := (vectorSubalgebra F).grading)
        (vsOdd_mem_one F m) (vsOdd_mem_one F n)
      have h2 : (2 : F) • (vsOdd F m * vsOdd F n) = 0 := by
        rw [two_smul]
        calc
          vsOdd F m * vsOdd F n + vsOdd F m * vsOdd F n
            = vsOdd F m * vsOdd F n + vsOdd F n * vsOdd F m := by rw [hmn_eq]
          _ = vsOdd F m * vsOdd F n + -(vsOdd F m * vsOdd F n) := by
            rw [neg_eq_iff_eq_neg.mp hanti.symm]
          _ = 0 := add_neg_cancel _
      rw [← one_smul F (vsOdd F m * vsOdd F n), ← invOf_mul_self (2 : F), mul_smul, h2,
        smul_zero]
    have hderiv_rel :
        ∀ n : ↥(oddCurveModule F), curveDeriv F m.1 * n.1 - m.1 * curveDeriv F n.1 = 0 := by
      intro n
      have hfst := congrArg (fun w : ↥(vectorSubalgebra F) ↦
        VectorJordan.fst (curveDeriv F) w.1) (hm_mul_zero n)
      simpa using hfst
    have hx_rel : curveDeriv F m.1 * xElem F = 2 * yElem F ^ 3 * m.1 := by
      have hx := hderiv_rel ⟨xElem F, xElem_mem_oddCurveModule F⟩
      rw [curveDeriv_xElem] at hx
      linear_combination hx
    have hy_rel : curveDeriv F m.1 * yElem F = -xElem F * m.1 := by
      have hy := hderiv_rel ⟨yElem F, yElem_mem_oddCurveModule F⟩
      rw [curveDeriv_yElem] at hy
      linear_combination hy
    have hm_ann : (1 + yElem F ^ 4) * m.1 = 0 := by
      have hxy : yElem F * (curveDeriv F m.1 * xElem F) =
          xElem F * (curveDeriv F m.1 * yElem F) := by ring
      rw [hx_rel, hy_rel] at hxy
      calc
        (1 + yElem F ^ 4) * m.1 = (xElem F ^ 2 + 2 * yElem F ^ 4) * m.1 := by
          rw [xElem_sq]; ring
        _ = 0 := by linear_combination hxy
    have h1y4_ne : (1 + yElem F ^ 4 : CurveAlg F) ≠ 0 := by
      intro h0
      have hp : Polynomial.aeval (yElem F) (1 + Polynomial.X ^ 4 : Polynomial F) = 0 := by
        simpa using h0
      rw [aeval_yElem_eq_zero_iff] at hp
      have hc := congrArg (fun p : Polynomial F ↦ p.coeff 0) hp
      simp at hc
    have hm0 : m = 0 := Subtype.ext ((mul_eq_zero.mp hm_ann).resolve_left h1y4_ne)
    exact ⟨a, by rw [hz_eq, hm0, vsOdd_zero, add_zero]⟩
  refine ⟨fun e ↦ ?_⟩
  have heven_pre :
      ∀ x₀ : Γ₀, ∃ a : ↥(evenCurveSubalg F), e (vsEven F a) = VectorJordan.even D₀ x₀ := by
    intro x₀
    have hcomm : ∀ w : ↥(vectorSubalgebra F),
        e.symm (VectorJordan.even D₀ x₀) * w = w * e.symm (VectorJordan.even D₀ x₀) := by
      intro w
      apply e.injective
      rw [e.map_mul, e.map_mul, e.apply_symm_apply]
      ext <;> simp <;> ring
    obtain ⟨a, ha⟩ := hcomm_even (e.symm (VectorJordan.even D₀ x₀)) hcomm
    exact ⟨a, by rw [← ha, e.apply_symm_apply]⟩
  let z₀ : ↥(vectorSubalgebra F) := e.symm (VectorJordan.odd D₀ 1)
  let a₀ : ↥(evenCurveSubalg F) :=
    ⟨VectorJordan.fst (curveDeriv F) z₀.1, ((mem_vectorSubalgebra_iff F z₀.1).mp z₀.2).1⟩
  let m₀ : ↥(oddCurveModule F) :=
    ⟨VectorJordan.snd (curveDeriv F) z₀.1, ((mem_vectorSubalgebra_iff F z₀.1).mp z₀.2).2⟩
  have hz₀_eq : z₀ = vsEven F a₀ + vsOdd F m₀ := (vsEven_add_vsOdd F z₀).symm
  have hz₀_sq : z₀ * z₀ = 0 := by
    apply e.injective
    rw [e.map_mul, e.apply_symm_apply, map_zero, VectorJordan.odd_mul_odd,
      D₀.map_one_eq_zero, zero_mul, one_mul, sub_zero, VectorJordan.even_zero]
  have hm₀_sq : vsOdd F m₀ * vsOdd F m₀ = 0 := by
    apply Subtype.ext
    apply VectorJordan.ext (curveDeriv F)
    · rw [Subsuperalgebra.coe_mul, coe_vsOdd, VectorJordan.odd_mul_odd,
        VectorJordan.fst_even, Subsuperalgebra.coe_zero, VectorJordan.fst_zero,
        mul_comm (curveDeriv F m₀.1) m₀.1, sub_self]
    · simp
  have hz₀_sq_exp :
      vsEven F (a₀ * a₀) + vsOdd F ((2 : F) • (a₀ • m₀)) = 0 := by
    have h := hz₀_sq
    rw [hz₀_eq, add_mul, mul_add, mul_add, vsEven_mul_vsEven, vsEven_mul_vsOdd,
      vsOdd_mul_vsEven, hm₀_sq, add_zero, add_assoc, ← vsOdd_add, ← two_smul F (a₀ • m₀)] at h
    exact h
  have ha₀_sq : a₀ * a₀ = 0 := by
    apply Subtype.ext
    have hfst := congrArg (fun w : ↥(vectorSubalgebra F) ↦
      VectorJordan.fst (curveDeriv F) w.1) hz₀_sq_exp
    simpa using hfst
  have ha₀_zero : a₀ = 0 := mul_self_eq_zero.mp ha₀_sq
  have hm₀_image : e (vsOdd F m₀) = VectorJordan.odd D₀ 1 := by
    have hz₀_odd : z₀ = vsOdd F m₀ := by rw [hz₀_eq, ha₀_zero, vsEven_zero, zero_add]
    rw [← hz₀_odd, e.apply_symm_apply]
  have hodd_image : ∀ n : ↥(oddCurveModule F),
      ∃ w₀ : Γ₀, e (vsOdd F n) = VectorJordan.odd D₀ w₀ := by
    intro n
    let u₀ : Γ₀ := VectorJordan.fst D₀ (e (vsOdd F n))
    let w₀ : Γ₀ := VectorJordan.snd D₀ (e (vsOdd F n))
    have he_decomp : e (vsOdd F n) = VectorJordan.even D₀ u₀ + VectorJordan.odd D₀ w₀ :=
      (VectorJordan.even_add_odd_fst_snd D₀ _).symm
    have hn_sq : vsOdd F n * vsOdd F n = 0 := by
      apply Subtype.ext
      apply VectorJordan.ext (curveDeriv F)
      · rw [Subsuperalgebra.coe_mul, coe_vsOdd, VectorJordan.odd_mul_odd,
          VectorJordan.fst_even, Subsuperalgebra.coe_zero, VectorJordan.fst_zero,
          mul_comm (curveDeriv F n.1) n.1, sub_self]
      · simp
    have hu₀_sq : u₀ * u₀ = 0 := by
      have he_sq : e (vsOdd F n) * e (vsOdd F n) = 0 := by
        rw [← e.map_mul, hn_sq, map_zero]
      have hfst := congrArg (VectorJordan.fst D₀) he_sq
      simpa [u₀, mul_comm] using hfst
    obtain ⟨c, hc⟩ := heven_pre u₀
    have hc_sq : vsEven F (c * c) = 0 := by
      apply e.injective
      rw [← vsEven_mul_vsEven, e.map_mul, hc, VectorJordan.even_mul_even, hu₀_sq,
        VectorJordan.even_zero, map_zero]
    have hc0 : c = 0 := mul_self_eq_zero.mp (vsEven_injective F hc_sq)
    have hu₀_zero : u₀ = 0 := by
      have he0 : VectorJordan.even D₀ u₀ = 0 := by
        rw [← hc, hc0, vsEven_zero, map_zero]
      simpa using congrArg (VectorJordan.fst D₀) he0
    refine ⟨w₀, ?_⟩
    rw [he_decomp, hu₀_zero, VectorJordan.even_zero, zero_add]
  apply not_exists_span_singleton_oddCurveModule (F := F)
  refine ⟨m₀.1, le_antisymm
    ((Submodule.span_singleton_le_iff_mem m₀.1 (oddCurveModule F)).mpr m₀.2) fun n hn ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := hodd_image ⟨n, hn⟩
  obtain ⟨a, ha⟩ := heven_pre w₀
  have hmul : e (vsEven F a * vsOdd F m₀) = e (vsOdd F ⟨n, hn⟩) := by
    rw [e.map_mul, ha, hm₀_image, hw₀, VectorJordan.even_mul_odd, mul_one]
  have ham : a • m₀ = ⟨n, hn⟩ := vsOdd_injective F (by
    rw [← vsEven_mul_vsOdd]
    exact e.injective hmul)
  have ham_val : a • m₀.1 = n := congrArg Subtype.val ham
  rw [← ham_val]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton m₀.1))

end NonIsomorphism

/-! ### 5. Theorem 1, Corollary 1, and concrete `ℚ`-witness -/

section MainTheorems

/-- **Theorem 1** (`arXiv:1007.2772`): over an arbitrary field $F$ of characteristic zero,
$J(A, \Delta) = A + \overline{M}$ is a unital simple special Jordan superalgebra whose odd
multiplication satisfies the Shestakov--Zhelyabin formulas with
$\Delta = \{D_{11}, D_{12}, D_{22}\}$ and $\gamma_{12} = 1 + y^4$, whose odd part $\overline{M}$
is not cyclic over $A$, and which is not isomorphic to $J(\Gamma_0, D_0)$ for any commutative
$F$-algebra $\Gamma_0$ and derivation $D_0$. -/
theorem theorem1_vectorSubalgebra (F : Type*) [Field F] [CharZero F] :
    let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
    IsJordanSuperalgebra F (vectorSubalgebra F).grading ∧
      IsUnital ↥(vectorSubalgebra F) ∧
      IsSpecialJordanSuperalgebra F (vectorSubalgebra F).grading ∧
      (∀ a b : ↥(evenCurveSubalg F),
        vsOdd F ⟨xElem F * a.1, xElem_mul_mem_oddCurveModule F a⟩ *
          vsOdd F ⟨xElem F * b.1, xElem_mul_mem_oddCurveModule F b⟩ =
        vsEven F (deriv11 F a * b - a * deriv11 F b)) ∧
      (∀ a b : ↥(evenCurveSubalg F),
        vsOdd F ⟨yElem F * a.1, yElem_mul_mem_oddCurveModule F a⟩ *
          vsOdd F ⟨yElem F * b.1, yElem_mul_mem_oddCurveModule F b⟩ =
        vsEven F (deriv22 F a * b - a * deriv22 F b)) ∧
      (∀ a b : ↥(evenCurveSubalg F),
        vsOdd F ⟨xElem F * a.1, xElem_mul_mem_oddCurveModule F a⟩ *
          vsOdd F ⟨yElem F * b.1, yElem_mul_mem_oddCurveModule F b⟩ =
        vsEven F (⟨1 + yElem F ^ 4, one_add_yElem_pow_four_mem_evenCurveSubalg F⟩ * a * b +
          deriv12 F a * b - a * deriv12 F b)) ∧
      BinaryLie.IsSimpleSuperalgebra F (vectorSubalgebra F).grading ∧
      (¬ ∃ z ∈ (vectorSubalgebra F).grading 1,
        ∀ w ∈ (vectorSubalgebra F).grading 1, ∃ a : ↥(evenCurveSubalg F), vsEven F a * z = w) ∧
      (∀ (Γ₀ : Type*) [CommRing Γ₀] [Algebra F Γ₀] (D₀ : Derivation F Γ₀ Γ₀),
        IsEmpty (BinaryLie.SuperAlgEquiv F
          (vectorSubalgebra F).grading (vectorJordanGrading F D₀))) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact ⟨Subsuperalgebra.instIsJordanSuperalgebra (vectorSubalgebra F),
    isUnital_vectorSubalgebra F,
    isSpecialJordanSuperalgebra_vectorSubalgebra F,
    vsOdd_x_mul_vsOdd_x F,
    vsOdd_y_mul_vsOdd_y F,
    vsOdd_x_mul_vsOdd_y F,
    isSimpleSuperalgebra_vectorSubalgebra F,
    not_isCyclic_odd_vectorSubalgebra F,
    not_superAlgEquiv_vectorJordan F⟩

/-- **Corollary 1** (`arXiv:1007.2772`): over any field $F$ of characteristic zero,
$J(A, \Delta)$ is not isomorphic to $JS(\Gamma_0, D_0)$ for any associative supercommutative
$\mathbb{Z}_2$-graded $F$-algebra $(\Gamma_0, \mathcal{G}_0)$ equipped with a nonzero odd
superderivation $D_0$, since $J(A, \Delta)$ is unital while $JS(\Gamma_0, D_0)$ is not unital
(Proposition 5). -/
theorem corollary1_not_superAlgEquiv_jsSuperalgebra (F : Type*) [Field F] [CharZero F]
    {Γ₀ : Type*} [Ring Γ₀] [Algebra F Γ₀]
    (𝒢₀ : ZMod 2 → Submodule F Γ₀) [GradedAlgebra 𝒢₀]
    [Superalgebra.IsSuperCommutative 𝒢₀]
    {D₀ : Γ₀ →ₗ[F] Γ₀} (hD₀ : Superalgebra.IsSuperderivation 𝒢₀ 1 D₀) (hD₀_ne : D₀ ≠ 0) :
    IsEmpty (BinaryLie.SuperAlgEquiv F
      (vectorSubalgebra F).grading (jsGrading F 𝒢₀ D₀)) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  refine ⟨fun e ↦ ?_⟩
  exact not_isUnital_jsSuperalgebra F 𝒢₀ hD₀ hD₀_ne
    ((superAlgEquiv_isUnital_iff e).mp (isUnital_vectorSubalgebra F))

/-- Unconditional form of Corollary 1 without assuming $D_0 \ne 0$: for any associative
supercommutative $\mathbb{Z}_2$-graded $F$-algebra $(\Gamma_0, \mathcal{G}_0)$ and any odd
superderivation $D_0$, $J(A, \Delta)$ is not isomorphic to $JS(\Gamma_0, D_0)$. -/
theorem not_superAlgEquiv_jsSuperalgebra (F : Type*) [Field F] [CharZero F]
    {Γ₀ : Type*} [Ring Γ₀] [Algebra F Γ₀]
    (𝒢₀ : ZMod 2 → Submodule F Γ₀) [GradedAlgebra 𝒢₀]
    [Superalgebra.IsSuperCommutative 𝒢₀]
    {D₀ : Γ₀ →ₗ[F] Γ₀} (hD₀ : Superalgebra.IsSuperderivation 𝒢₀ 1 D₀) :
    IsEmpty (BinaryLie.SuperAlgEquiv F
      (vectorSubalgebra F).grading (jsGrading F 𝒢₀ D₀)) := by
  by_cases hD₀_ne : D₀ = 0
  · refine ⟨fun e ↦ ?_⟩
    have hmul0 : ∀ x y : JSSuperalgebra 𝒢₀ D₀, x * y = 0 := by
      intro x y
      ext
      rw [JSSuperalgebra.toSuper_mul, hD₀_ne]
      simp
    have h1_eq : e (vsEven F 1) = e 0 := by
      rw [← vsEven_one_mul F (vsEven F 1), e.map_mul, hmul0, map_zero]
    exact one_ne_zero (vsEven_injective F (EquivLike.injective e h1_eq))
  · exact corollary1_not_superAlgEquiv_jsSuperalgebra F 𝒢₀ hD₀ hD₀_ne

/-- Ungraded ring strengthening of Corollary 1: for any associative supercommutative
$\mathbb{Z}_2$-graded $F$-algebra $(\Gamma_0, \mathcal{G}_0)$ and odd superderivation $D_0$,
$J(A, \Delta)$ is not isomorphic to $JS(\Gamma_0, D_0)$ even as an ungraded non-associative
ring (`RingEquiv`). -/
theorem not_ringEquiv_jsSuperalgebra (F : Type*) [Field F] [CharZero F]
    {Γ₀ : Type*} [Ring Γ₀] [Algebra F Γ₀]
    (𝒢₀ : ZMod 2 → Submodule F Γ₀) [GradedAlgebra 𝒢₀]
    [Superalgebra.IsSuperCommutative 𝒢₀]
    {D₀ : Γ₀ →ₗ[F] Γ₀} (hD₀ : Superalgebra.IsSuperderivation 𝒢₀ 1 D₀) :
    IsEmpty (↥(vectorSubalgebra F) ≃+* JSSuperalgebra 𝒢₀ D₀) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  refine ⟨fun e ↦ ?_⟩
  by_cases hD₀_ne : D₀ = 0
  · have hmul0 : ∀ x y : JSSuperalgebra 𝒢₀ D₀, x * y = 0 := fun x y ↦ by
      ext; rw [JSSuperalgebra.toSuper_mul, hD₀_ne]; simp
    have h1_eq : e (vsEven F 1) = e 0 := by
      rw [← vsEven_one_mul F (vsEven F 1), e.map_mul, hmul0, map_zero]
    exact one_ne_zero (vsEven_injective F (e.injective h1_eq))
  · refine not_isUnital_jsSuperalgebra F 𝒢₀ hD₀ hD₀_ne ⟨⟨e (vsEven F 1), fun y ↦ ?_⟩⟩
    rw [← e.apply_symm_apply y, ← e.map_mul, ← e.map_mul, vsEven_one_mul, mul_vsEven_one]
    exact ⟨rfl, rfl⟩

/-- Concrete intended-domain witness over $\mathbb{Q}$: $J(A, \Delta)$ has nontrivial even and odd
homogeneous components, satisfies every conclusion of Theorem 1, and is non-isomorphic to the
simple Cantarini--Kac superalgebra
$JS(\mathbb{Q}[X][\xi]/(\xi^2), \partial_\xi + \xi\partial_X)$. -/
theorem vectorSubalgebra_rat_witness :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    Nontrivial ↥((vectorSubalgebra ℚ).grading 0) ∧
      Nontrivial ↥((vectorSubalgebra ℚ).grading 1) ∧
      IsJordanSuperalgebra ℚ (vectorSubalgebra ℚ).grading ∧
      IsUnital ↥(vectorSubalgebra ℚ) ∧
      IsSpecialJordanSuperalgebra ℚ (vectorSubalgebra ℚ).grading ∧
      BinaryLie.IsSimpleSuperalgebra ℚ (vectorSubalgebra ℚ).grading ∧
      (¬ ∃ z ∈ (vectorSubalgebra ℚ).grading 1,
        ∀ w ∈ (vectorSubalgebra ℚ).grading 1,
          ∃ a : ↥(evenCurveSubalg ℚ), vsEven ℚ a * z = w) ∧
      (∀ (Γ₀ : Type*) [CommRing Γ₀] [Algebra ℚ Γ₀] (D₀ : Derivation ℚ Γ₀ Γ₀),
        IsEmpty (BinaryLie.SuperAlgEquiv ℚ
          (vectorSubalgebra ℚ).grading (vectorJordanGrading ℚ D₀))) ∧
      IsEmpty (BinaryLie.SuperAlgEquiv ℚ
        (vectorSubalgebra ℚ).grading (jsGrading ℚ grassmannPolyGrading grassmannPolyDeriv)) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨hJ, hU, hSp, _, _, _, hSimp, hNcyc, hNvec⟩ := theorem1_vectorSubalgebra ℚ
  have hnt0 : Nontrivial ↥((vectorSubalgebra ℚ).grading 0) :=
    ⟨⟨⟨vsEven ℚ 1, vsEven_mem_zero ℚ 1⟩, 0, fun h ↦
      one_ne_zero (vsEven_injective ℚ (congrArg Subtype.val h))⟩⟩
  have hnt1 : Nontrivial ↥((vectorSubalgebra ℚ).grading 1) :=
    ⟨⟨⟨vsOdd ℚ ⟨xElem ℚ, xElem_mem_oddCurveModule ℚ⟩, vsOdd_mem_one ℚ _⟩, 0, fun h ↦ by
      have h1 : vsOdd ℚ ⟨xElem ℚ, xElem_mem_oddCurveModule ℚ⟩ = vsOdd ℚ 0 := by
        simpa using congrArg Subtype.val h
      have hx0 : xElem ℚ = 0 := congrArg Subtype.val (vsOdd_injective ℚ h1)
      exact xElem_ne_zero ℚ hx0⟩⟩
  exact ⟨hnt0, hnt1, hJ, hU, hSp, hSimp, hNcyc, hNvec,
    corollary1_not_superAlgEquiv_jsSuperalgebra ℚ grassmannPolyGrading
      isSuperderivation_grassmannPolyDeriv grassmannPolyDeriv_ne_zero⟩

end MainTheorems

end Papers.arxiv_1007_2772
