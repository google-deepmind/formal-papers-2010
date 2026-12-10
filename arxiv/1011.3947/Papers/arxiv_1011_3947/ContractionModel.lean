module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_1011_3947.Core

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Contraction Models: `SU(1,1)` Möbius Action and Sz.-Nagy–Foiaş Functional Model

This module formalizes Examples 17 and 18 of Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`), developing the special pseudo-unitary group `SU(1,1)`, its Cayley
isomorphism with `SL₂(ℝ)`, its Möbius action on Banach-algebra elements with spectral radius less
than `1` and on strict Hilbert-space contractions, the defect operators `D_T` and `D_{T*}`, the
Sz.-Nagy–Foiaş characteristic function `Θ_T`, and the associated defect-factorization identities.

## Main declarations

* `Papers.«arxiv-1011.3947».SU11`,
  `Papers.«arxiv-1011.3947».su11EquivSL2R`: the group `SU(1,1)` and its
  multiplicative isomorphism with `Matrix.SpecialLinearGroup (Fin 2) ℝ` via Cayley conjugation.
* `Papers.«arxiv-1011.3947».su11Moebius`,
  `Papers.«arxiv-1011.3947».spectralRadius_su11Moebius_lt_one`,
  `Papers.«arxiv-1011.3947».su11Moebius_mul`,
  `Papers.«arxiv-1011.3947».SpectralContraction`,
  `Papers.«arxiv-1011.3947».su11SpectralContractionPermHom`,
  `Papers.«arxiv-1011.3947».norm_su11Moebius_lt_one`: well-definedness, spectral
  preservation, Banach-algebra `SU(1,1)` permutation action, strict-contraction preservation, and
  group-action law of the Möbius transform.
* `Papers.«arxiv-1011.3947».defectOp`,
  `Papers.«arxiv-1011.3947».mul_defectOp_eq_defectOp_adjoint_mul`,
  `Papers.«arxiv-1011.3947».charFn`,
  `Papers.«arxiv-1011.3947».su11RotDisc`: defect operators, intertwining
  `T * D_T = D_{T*} * T`, the Sz.-Nagy–Foiaş characteristic function `Θ_T(z)`, and normalized
  disk-automorphism elements of `SU(1,1)`.
* `Papers.«arxiv-1011.3947».one_sub_adjoint_mul_su11Moebius`,
  `Papers.«arxiv-1011.3947».one_sub_su11Moebius_mul_adjoint`,
  `Papers.«arxiv-1011.3947».one_sub_adjoint_mul_charFn`,
  `Papers.«arxiv-1011.3947».one_sub_charFn_mul_adjoint`,
  `Papers.«arxiv-1011.3947».charFn_mul_defectOp`,
  `Papers.«arxiv-1011.3947».charFn_mul_defectOp_norm_identity`: exact Sz.-Nagy–Foiaş
  defect and characteristic-function identities.
* `Papers.«arxiv-1011.3947».nonNormalContraction`: concrete non-normal `2 × 2` strict
  contraction witnessing all positive identities.

## Source correspondence

* Section 2, Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): `SU11`, `su11EquivSL2R`,
  `su11Moebius`, `spectralRadius_su11Moebius_lt_one`, `su11Moebius_mul`, `SpectralContraction`,
  `su11SpectralContractionPermHom`, `covariantTransform_su11SpectralContraction_inv`,
  `covariantTransform_su11SpectralContraction_intertwines`, `norm_su11Moebius_lt_one`, and
  `su11ContractionPermHom`.
* Section 2, Example 18 (`covariant-transfrom.tex:467-497`): `defectOp`,
  `mul_defectOp_eq_defectOp_adjoint_mul`, `charFn`, `su11RotDisc`,
  `one_sub_adjoint_mul_su11Moebius`, `one_sub_su11Moebius_mul_adjoint`,
  `one_sub_adjoint_mul_charFn`, `one_sub_charFn_mul_adjoint`, `charFn_mul_defectOp`, and
  `nonNormalContraction`.

## Formalization notes

* In Example 18 (lines 480–486), the factor `[[1, -z], [-bar z, 1]]` has determinant `1 - |z|^2`
  and requires normalization by `(1 - |z|^2)^{-1/2}` to lie in `SU(1,1)`, as implemented in
  `su11RotDisc`. Moreover, the general Sz.-Nagy–Foiaş characteristic-function relation involves
  the resolvent factor `(1 - z T*)⁻¹` on the left (`charFn_mul_defectOp`) rather than direct
  multiplication by `D_{T*}` for arbitrary `z ≠ 0`.
-/

public section

namespace Papers.arxiv_1011_3947

open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### The Group `SU(1,1)` and Cayley Isomorphism with `SL₂(ℝ)` -/

section SU11Group

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): the group `SU(1,1)` of `2 × 2`
complex matrices of the form `[[α, β], [bar β, bar α]]` with determinant `1`. -/
@[expose] def SU11 : Type :=
  { M : Matrix (Fin 2) (Fin 2) ℂ //
    M 1 0 = star (M 0 1) ∧ M 1 1 = star (M 0 0) ∧ M.det = 1 }

namespace SU11

instance instCoeToMatrix : Coe SU11 (Matrix (Fin 2) (Fin 2) ℂ) := ⟨fun g ↦ g.1⟩
instance instCoeFun : CoeFun SU11 fun _ ↦ Fin 2 → Fin 2 → ℂ where coe g := g.1

@[ext]
theorem ext {g₁ g₂ : SU11} (h : ∀ i j, g₁ i j = g₂ i j) : g₁ = g₂ :=
  Subtype.ext (Matrix.ext h)

/-- The `(0, 0)` entry `α` of `g : SU11`. -/
def α (g : SU11) : ℂ := g.1 0 0
/-- The `(0, 1)` entry `β` of `g : SU11`. -/
def β (g : SU11) : ℂ := g.1 0 1
theorem α_def (g : SU11) : g.α = g.1 0 0 := by rfl
theorem β_def (g : SU11) : g.β = g.1 0 1 := by rfl
@[simp, grind =] theorem coe_apply_zero_zero (g : SU11) : g 0 0 = g.α := by rfl
@[simp, grind =] theorem coe_apply_zero_one (g : SU11) : g 0 1 = g.β := by rfl
@[simp, grind =] theorem coe_apply_one_zero (g : SU11) : g 1 0 = star g.β := g.2.1
@[simp, grind =] theorem coe_apply_one_one (g : SU11) : g 1 1 = star g.α := g.2.2.1
@[simp, grind =] theorem det_coe (g : SU11) : g.1.det = 1 := g.2.2.2

/-- Construct a `2 × 2` matrix of `SU(1,1)` shape from `(α, β)`. -/
def matOf (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then α else β) else (if j = 0 then star β else star α)

@[simp] theorem matOf_apply_zero_zero (α β : ℂ) : matOf α β 0 0 = α := by rfl
@[simp] theorem matOf_apply_zero_one (α β : ℂ) : matOf α β 0 1 = β := by rfl
@[simp] theorem matOf_apply_one_zero (α β : ℂ) : matOf α β 1 0 = star β := by rfl
@[simp] theorem matOf_apply_one_one (α β : ℂ) : matOf α β 1 1 = star α := by rfl

/-- Construct an element of `SU11` from `(α, β)` satisfying `‖α‖^2 - ‖β‖^2 = 1`. -/
def mk' (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) : SU11 :=
  ⟨matOf α β, rfl, rfl, by
    rw [Matrix.det_fin_two]
    simp only [matOf_apply_zero_zero, matOf_apply_zero_one, matOf_apply_one_zero,
      matOf_apply_one_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h⟩

@[simp] theorem α_mk' (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) : (mk' α β h).α = α := by rfl
@[simp] theorem β_mk' (α β : ℂ) (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) : (mk' α β h).β = β := by rfl

theorem ext_α_β {g₁ g₂ : SU11} (hα : g₁.α = g₂.α) (hβ : g₁.β = g₂.β) : g₁ = g₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ]

/-- Fundamental determinant identity `‖g.α‖^2 - ‖g.β‖^2 = 1` for `g : SU11`. -/
@[simp, grind =]
theorem normSq_α_sub_normSq_β (g : SU11) : ‖g.α‖ ^ 2 - ‖g.β‖ ^ 2 = 1 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, coe_apply_zero_zero, coe_apply_zero_one, coe_apply_one_zero,
    coe_apply_one_one, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  exact_mod_cast hdet

/-- Every `g : SU11` satisfies `1 ≤ ‖g.α‖`. -/
theorem one_le_norm_α (g : SU11) : 1 ≤ ‖g.α‖ := by
  have h : 1 ≤ ‖g.α‖ ^ 2 := by linarith [g.normSq_α_sub_normSq_β, sq_nonneg ‖g.β‖]
  nlinarith [norm_nonneg g.α]

theorem α_ne_zero (g : SU11) : g.α ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one g.one_le_norm_α)

/-- Every `g : SU11` satisfies `‖g.β‖ < ‖g.α‖`. -/
theorem norm_β_lt_norm_α (g : SU11) : ‖g.β‖ < ‖g.α‖ := by
  have h : ‖g.β‖ ^ 2 < ‖g.α‖ ^ 2 := by linarith [g.normSq_α_sub_normSq_β]
  nlinarith [norm_nonneg g.α, norm_nonneg g.β]

/-- Every `g : SU11` satisfies `‖g.β / g.α‖ < 1`. -/
theorem norm_β_div_α_lt_one (g : SU11) : ‖g.β / g.α‖ < 1 := by
  rw [norm_div, div_lt_one (lt_of_lt_of_le zero_lt_one g.one_le_norm_α)]
  exact g.norm_β_lt_norm_α

instance instOne : One SU11 where one := ⟨1, by simp, by simp, Matrix.det_one⟩
instance instMul : Mul SU11 where
  mul g₁ g₂ := ⟨g₁.1 * g₂.1,
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm],
     by simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm],
     by rw [Matrix.det_mul, g₁.det_coe, g₂.det_coe, one_mul]⟩⟩
instance instInv : Inv SU11 where
  inv g := ⟨Matrix.adjugate g.1,
    ⟨by simp [Matrix.adjugate_fin_two], by simp [Matrix.adjugate_fin_two],
     by rw [Matrix.det_adjugate, g.det_coe, one_pow]⟩⟩
instance instPow : Pow SU11 ℕ where
  pow g n := ⟨g.1 ^ n, by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ']
      exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, hn.1, hn.2.1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, hn.1, hn.2.1],
        by rw [Matrix.det_mul, g.det_coe, hn.2.2, one_mul]⟩⟩
instance instInhabited : Inhabited SU11 := ⟨1⟩

@[simp] theorem coe_one : ((1 : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rfl
@[simp] theorem coe_mul (g₁ g₂ : SU11) :
    ((g₁ * g₂ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = g₁.1 * g₂.1 := by rfl
@[simp] theorem coe_inv (g : SU11) :
    ((g⁻¹ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.adjugate g.1 := by rfl
@[simp] theorem coe_pow (g : SU11) (n : ℕ) :
    ((g ^ n : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = g.1 ^ n := by rfl

instance instMonoid : Monoid SU11 :=
  Function.Injective.monoid _ Subtype.coe_injective coe_one coe_mul coe_pow

instance instGroup : Group SU11 :=
  { instMonoid, instInv with inv_mul_cancel := fun g ↦ Subtype.ext (by simp [Matrix.adjugate_mul]) }

@[simp, grind =] theorem α_one : (1 : SU11).α = 1 := by rfl
@[simp, grind =] theorem β_one : (1 : SU11).β = 0 := by rfl

@[simp, grind =]
theorem α_mul (g₁ g₂ : SU11) : (g₁ * g₂).α = g₁.α * g₂.α + g₁.β * star g₂.β := by
  rw [α_def, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [coe_apply_zero_zero, coe_apply_zero_one, coe_apply_one_zero]

@[simp, grind =]
theorem β_mul (g₁ g₂ : SU11) : (g₁ * g₂).β = g₁.α * g₂.β + g₁.β * star g₂.α := by
  rw [β_def, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [coe_apply_zero_zero, coe_apply_zero_one, coe_apply_one_one]

@[simp, grind =]
theorem α_inv (g : SU11) : g⁻¹.α = star g.α := by
  rw [α_def, coe_inv, Matrix.adjugate_fin_two]; simp

@[simp, grind =]
theorem β_inv (g : SU11) : g⁻¹.β = -g.β := by
  rw [β_def, coe_inv, Matrix.adjugate_fin_two]; simp

/-- Lang's Cayley matrix `C = [[1, -i], [1, i]]` conjugating `SL₂(ℝ)` onto `SU(1,1)`. -/
def cayleyMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -Complex.I) else (if j = 0 then 1 else Complex.I)

/-- Inverse `(1 / 2) [[1, 1], [i, -i]]` of `cayleyMat`. -/
noncomputable def cayleyMatInv : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then Complex.I else -Complex.I)

theorem cayleyMat_mul_inv : cayleyMat * cayleyMatInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cayleyMat, cayleyMatInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, Matrix.one_apply_eq, one_ne_zero] <;>
    apply Complex.ext <;> simp <;> norm_num

theorem cayleyMatInv_mul : cayleyMatInv * cayleyMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [cayleyMat, cayleyMatInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, Matrix.one_apply_eq, one_ne_zero] <;>
    apply Complex.ext <;> simp <;> norm_num

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): real `2 × 2` matrix `C⁻¹ g C`
associated to `g : SU11`. -/
def toSL2RMat (g : SU11) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (g.α + g.β).re else (g.α - g.β).im)
    else (if j = 0 then -(g.α + g.β).im else (g.α - g.β).re)

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): Cayley matrix conjugation identity
for `toSL2RMat g`. -/
theorem map_toSL2RMat (g : SU11) :
    (toSL2RMat g).map Complex.ofReal = cayleyMatInv * g.1 * cayleyMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, toSL2RMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
      cayleyMatInv, cayleyMat, Matrix.smul_apply, smul_eq_mul, coe_apply_zero_zero,
      coe_apply_zero_one, coe_apply_one_zero, coe_apply_one_one, Complex.star_def,
      ↓reduceIte, Fin.isValue, Fin.reduceEq] <;>
    apply Complex.ext <;> simp <;> ring

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): complex `2 × 2` matrix `C A C⁻¹`
associated to `A : SL(2, ℝ)`. -/
noncomputable def ofSL2RMat (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cayleyMat * (A.1.map Complex.ofReal) * cayleyMatInv

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): `SU(1,1)` membership invariants for
`ofSL2RMat A`. -/
theorem ofSL2RMat_mem (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ofSL2RMat A 1 0 = star (ofSL2RMat A 0 1) ∧
    ofSL2RMat A 1 1 = star (ofSL2RMat A 0 0) ∧
    (ofSL2RMat A).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofSL2RMat, Matrix.mul_apply, Fin.sum_univ_two, cayleyMat, cayleyMatInv,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.star_def]
    apply Complex.ext <;> simp
  · simp only [ofSL2RMat, Matrix.mul_apply, Fin.sum_univ_two, cayleyMat, cayleyMatInv,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.star_def]
    apply Complex.ext <;> simp
  · have hA : (A.1.map Complex.ofReal).det = 1 := by
      change (Complex.ofRealHom.mapMatrix A.1).det = 1
      rw [← RingHom.map_det, A.det_coe, map_one]
    rw [ofSL2RMat, Matrix.det_mul, Matrix.det_mul, hA, mul_one, mul_comm, ← Matrix.det_mul,
      cayleyMatInv_mul, Matrix.det_one]

/-- Example 17 (Eq. (11), `covariant-transfrom.tex:443-465`): Cayley conjugation isomorphism
`SU(1,1) ≃* SL₂(ℝ)` sending `g` to `C⁻¹ g C`. -/
noncomputable def su11EquivSL2R : SU11 ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun g := ⟨toSL2RMat g, by
    have hmap : ((toSL2RMat g).det : ℂ) = 1 := by
      change Complex.ofRealHom (toSL2RMat g).det = 1
      rw [RingHom.map_det Complex.ofRealHom]
      change ((toSL2RMat g).map Complex.ofReal).det = 1
      rw [map_toSL2RMat, Matrix.det_mul, Matrix.det_mul, g.det_coe, mul_one, mul_comm,
        ← Matrix.det_mul, cayleyMat_mul_inv, Matrix.det_one]
    exact_mod_cast hmap⟩
  invFun A := ⟨ofSL2RMat A, ofSL2RMat_mem A⟩
  left_inv g := Subtype.ext <| by
    change cayleyMat * ((toSL2RMat g).map Complex.ofReal) * cayleyMatInv = g.1
    rw [map_toSL2RMat, Matrix.mul_assoc, Matrix.mul_assoc, cayleyMat_mul_inv, mul_one,
      ← Matrix.mul_assoc, cayleyMat_mul_inv, one_mul]
  right_inv A := by
    apply Subtype.ext; apply Matrix.ext; intro i j; apply Complex.ofReal_injective
    have hmap : (toSL2RMat ⟨ofSL2RMat A, ofSL2RMat_mem A⟩).map Complex.ofReal =
        cayleyMatInv * ofSL2RMat A * cayleyMat :=
      map_toSL2RMat ⟨ofSL2RMat A, ofSL2RMat_mem A⟩
    have hid : cayleyMatInv * ofSL2RMat A * cayleyMat = A.1.map Complex.ofReal := by
      rw [ofSL2RMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc cayleyMatInv, cayleyMatInv_mul,
        one_mul, Matrix.mul_assoc, cayleyMatInv_mul, mul_one]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (hmap.trans hid)
  map_mul' g₁ g₂ := by
    apply Subtype.ext; apply Matrix.ext; intro i j; apply Complex.ofReal_injective
    have hm : (toSL2RMat (g₁ * g₂)).map Complex.ofReal =
        ((toSL2RMat g₁) * (toSL2RMat g₂)).map Complex.ofReal := by
      have hmul : cayleyMatInv * (g₁ * g₂).1 * cayleyMat =
          (cayleyMatInv * g₁.1 * cayleyMat) * (cayleyMatInv * g₂.1 * cayleyMat) := by
        calc cayleyMatInv * (g₁ * g₂).1 * cayleyMat
            = cayleyMatInv * g₁.1 * (cayleyMat * cayleyMatInv) * g₂.1 * cayleyMat := by
              rw [cayleyMat_mul_inv]; simp [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      change _ = Complex.ofRealHom.mapMatrix (toSL2RMat g₁ * toSL2RMat g₂)
      rw [map_mul Complex.ofRealHom.mapMatrix]
      change _ = (toSL2RMat g₁).map Complex.ofReal * (toSL2RMat g₂).map Complex.ofReal
      rw [map_toSL2RMat, map_toSL2RMat, map_toSL2RMat, hmul]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hm

@[simp]
theorem coe_su11EquivSL2R_map (g : SU11) :
    ((su11EquivSL2R g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) =
      cayleyMatInv * g.1 * cayleyMat :=
  map_toSL2RMat g

end SU11

end SU11Group

/-! ### Example 17: `SU(1,1)` Möbius Action on Spectral Contractions and Hilbert Contractions -/

section MobiusBanach

open scoped ENNReal NNReal

variable {A : Type*}

private lemma isUnit_smul_of_ne_zero [Ring A] [Algebra ℂ A] {c : ℂ} (hc : c ≠ 0) {a : A}
    (ha : IsUnit a) : IsUnit (c • a) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨⟨c • (u : A), c⁻¹ • ((u⁻¹ : Aˣ) : A), ?_, ?_⟩, rfl⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Units.mul_inv, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Units.inv_mul, one_smul]

private lemma ring_inverse_smul' [Ring A] [Algebra ℂ A] (c : ℂ) (hc : c ≠ 0) (a : A) :
    Ring.inverse (c • a) = c⁻¹ • Ring.inverse a := by
  by_cases ha : IsUnit a
  · have hca : IsUnit (c • a) := isUnit_smul_of_ne_zero hc ha
    calc Ring.inverse (c • a)
        = Ring.inverse (c • a) * ((c • a) * (c⁻¹ • Ring.inverse a)) := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Ring.mul_inverse_cancel _ ha,
            mul_one]
      _ = (Ring.inverse (c • a) * (c • a)) * (c⁻¹ • Ring.inverse a) := (mul_assoc _ _ _).symm
      _ = c⁻¹ • Ring.inverse a := by rw [Ring.inverse_mul_cancel _ hca, one_mul]
  · have hnca : ¬ IsUnit (c • a) := fun h ↦ ha (by
      simpa [smul_smul, inv_mul_cancel₀ hc] using isUnit_smul_of_ne_zero (inv_ne_zero hc) h)
    rw [Ring.inverse_non_unit _ hnca, Ring.inverse_non_unit _ ha, smul_zero]

private lemma ring_inverse_commute' [Ring A] {a b : A} (hb : IsUnit b) (h : b * a = a * b) :
    a * Ring.inverse b = Ring.inverse b * a := by
  calc a * Ring.inverse b
      = (Ring.inverse b * b) * a * Ring.inverse b := by
        rw [Ring.inverse_mul_cancel _ hb, one_mul]
    _ = Ring.inverse b * (b * a) * Ring.inverse b := by simp only [mul_assoc]
    _ = Ring.inverse b * a := by
        rw [h, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hb, mul_one]

/-- Numerator `α • T + β • 1` of the `SU(1,1)` Möbius transformation. -/
def su11Numer [Ring A] [Algebra ℂ A] (g : SU11) (T : A) : A := g.α • T + g.β • 1

/-- Denominator `star β • T + star α • 1` of the `SU(1,1)` Möbius transformation. -/
def su11Denom [Ring A] [Algebra ℂ A] (g : SU11) (T : A) : A := star g.β • T + star g.α • 1

/-- The `SU(1,1)` Möbius transformation `g · T = (α T + β I)(bar β T + bar α I)⁻¹`. -/
noncomputable def su11Moebius [Ring A] [Algebra ℂ A] (g : SU11) (T : A) : A :=
  su11Numer g T * Ring.inverse (su11Denom g T)

theorem su11Moebius_def [Ring A] [Algebra ℂ A] (g : SU11) (T : A) :
    su11Moebius g T = (g.α • T + g.β • 1) * Ring.inverse (star g.β • T + star g.α • 1) := by rfl

@[simp, grind =]
theorem su11Moebius_one [Ring A] [Algebra ℂ A] (T : A) : su11Moebius 1 T = T := by
  simp [su11Moebius, su11Numer, su11Denom]

/-- For `g : SU11` and any `T` with `spectralRadius ℂ T < 1` in a complex normed algebra,
`star g.β • T + star g.α • 1` is a unit. -/
theorem isUnit_su11Denom_of_spectralRadius_lt_one [NormedRing A] [NormedAlgebra ℂ A]
    (g : SU11) {T : A} (hT : spectralRadius ℂ T < 1) :
    IsUnit (su11Denom g T) := by
  have hα : star g.α ≠ 0 := star_ne_zero.mpr g.α_ne_zero
  have heq : su11Denom g T = star g.α • (1 - (-(star g.β / star g.α)) • T) := by
    simp only [su11Denom, smul_sub, smul_smul]
    rw [mul_neg, mul_div_cancel₀ _ hα, neg_smul, sub_neg_eq_add, add_comm]
  rw [heq]
  have hsub : ↑‖-(star g.β / star g.α)‖₊ < (spectralRadius ℂ T)⁻¹ := by
    have hn : ‖-(star g.β / star g.α)‖ < 1 := by
      rw [norm_neg, Complex.star_def, ← map_div₀, Complex.norm_conj]
      exact g.norm_β_div_α_lt_one
    exact lt_trans (by exact_mod_cast hn) (ENNReal.one_lt_inv.mpr hT)
  exact isUnit_smul_of_ne_zero hα (spectrum.isUnit_one_sub_smul_of_lt_inv_radius hsub)

private lemma su11_resolvent_coeff_ineq (g : SU11) {μ : ℂ} (hμ : 1 ≤ ‖μ‖) :
    μ * star g.α - g.β ≠ 0 ∧ ‖μ * star g.β - g.α‖ ≤ ‖μ * star g.α - g.β‖ := by
  have hc₂ : μ * star g.α - g.β ≠ 0 := by
    intro h0
    have hnorm : ‖μ‖ * ‖g.α‖ = ‖g.β‖ := by
      rw [← Complex.norm_conj g.α, ← Complex.star_def, ← norm_mul, sub_eq_zero.mp h0]
    have hle : ‖g.α‖ ≤ ‖μ‖ * ‖g.α‖ := le_mul_of_one_le_left (norm_nonneg _) hμ
    linarith [g.norm_β_lt_norm_α]
  refine ⟨hc₂, ?_⟩
  have hdiff : ‖μ * star g.α - g.β‖ ^ 2 - ‖μ * star g.β - g.α‖ ^ 2 = ‖μ‖ ^ 2 - 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.star_def]
    have hdet : g.α.re * g.α.re + g.α.im * g.α.im - (g.β.re * g.β.re + g.β.im * g.β.im) = 1 := by
      have hg := g.normSq_α_sub_normSq_β
      simpa only [Complex.sq_norm, Complex.normSq_apply] using hg
    linear_combination (μ.re ^ 2 + μ.im ^ 2 - 1) * hdet
  have hsq : ‖μ * star g.β - g.α‖ ^ 2 ≤ ‖μ * star g.α - g.β‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
    linarith
  nlinarith [norm_nonneg (μ * star g.β - g.α), norm_nonneg (μ * star g.α - g.β)]

/-- Every point `μ` with `1 ≤ ‖μ‖` lies in `resolventSet ℂ (su11Moebius g T)` whenever
`spectralRadius ℂ T < 1`. -/
theorem mem_resolventSet_su11Moebius [NormedRing A] [NormedAlgebra ℂ A]
    (g : SU11) {T : A} (hT : spectralRadius ℂ T < 1) {μ : ℂ} (hμ : 1 ≤ ‖μ‖) :
    μ ∈ resolventSet ℂ (su11Moebius g T) := by
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]
  have hden := isUnit_su11Denom_of_spectralRadius_lt_one g hT
  let c₁ : ℂ := μ * star g.β - g.α
  let c₂ : ℂ := μ * star g.α - g.β
  have ⟨hc₂, hle⟩ := su11_resolvent_coeff_ineq g hμ
  have hfac : μ • (1 : A) - su11Moebius g T =
      (c₁ • T + c₂ • (1 : A)) * Ring.inverse (su11Denom g T) := by
    rw [su11Moebius, ← Ring.mul_inverse_cancel_right _ (μ • (1 : A)) hden, ← sub_mul]
    congr 1
    simp only [su11Denom, su11Numer, c₁, c₂, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, sub_smul]
    module
  rw [hfac]
  refine IsUnit.mul ?_ hden.ringInverse
  by_cases hc₁ : c₁ = 0
  · simp only [hc₁, zero_smul, zero_add]; exact isUnit_smul_of_ne_zero hc₂ isUnit_one
  · have heq : c₁ • T + c₂ • (1 : A) = (-c₁) • ((-(c₂ / c₁)) • (1 : A) - T) := by
      rw [smul_sub, smul_smul, neg_mul_neg, mul_div_cancel₀ _ hc₁,
        neg_smul, sub_neg_eq_add, add_comm]
    have hlt : spectralRadius ℂ T < ‖-(c₂ / c₁)‖₊ := by
      have hge : 1 ≤ ‖-(c₂ / c₁)‖ := by
        rw [norm_neg, norm_div, one_le_div (norm_pos_iff.mpr hc₁)]; exact hle
      exact lt_of_lt_of_le hT (by exact_mod_cast hge)
    have hres := spectrum.mem_resolventSet_of_spectralRadius_lt hlt
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hres
    rw [heq]; exact isUnit_smul_of_ne_zero (neg_ne_zero.mpr hc₁) hres

/-- If `spectralRadius ℂ T < 1` in a complex Banach algebra, then `su11Moebius g T` also has
spectrum in the open unit ball and `spectralRadius ℂ (su11Moebius g T) < 1`. -/
theorem spectralRadius_su11Moebius_lt_one [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (g : SU11) {T : A} (hT : spectralRadius ℂ T < 1) :
    spectralRadius ℂ (su11Moebius g T) < 1 := by
  nontriviality A
  refine spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (spectrum.nonempty _) fun μ hμ ↦ ?_
  by_contra! hle
  have h1 : 1 ≤ ‖μ‖ := by exact_mod_cast hle
  exact hμ (mem_resolventSet_su11Moebius g hT h1)

/-- Exact group action law `(g₁ * g₂) · T = g₁ · (g₂ · T)` on any Banach-algebra element with
`spectralRadius ℂ T < 1`. -/
theorem su11Moebius_mul [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (g₁ g₂ : SU11) {T : A} (hT : spectralRadius ℂ T < 1) :
    su11Moebius (g₁ * g₂) T = su11Moebius g₁ (su11Moebius g₂ T) := by
  have hd₂ := isUnit_su11Denom_of_spectralRadius_lt_one g₂ hT
  have hd₁ := isUnit_su11Denom_of_spectralRadius_lt_one g₁ (spectralRadius_su11Moebius_lt_one g₂ hT)
  have hnum : su11Numer (g₁ * g₂) T = su11Numer g₁ (su11Moebius g₂ T) * su11Denom g₂ T := by
    rw [su11Numer, su11Numer, su11Moebius, add_mul, smul_mul_assoc,
      Ring.inverse_mul_cancel_right _ (su11Numer g₂ T) hd₂]
    simp only [su11Numer, su11Denom, SU11.α_mul, SU11.β_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, add_smul, one_mul]
    module
  have hden : su11Denom (g₁ * g₂) T = su11Denom g₁ (su11Moebius g₂ T) * su11Denom g₂ T := by
    rw [su11Denom, su11Denom, su11Moebius, add_mul, smul_mul_assoc,
      Ring.inverse_mul_cancel_right _ (su11Numer g₂ T) hd₂]
    simp only [su11Numer, su11Denom, SU11.α_mul, SU11.β_mul, star_add, star_mul, star_star,
      mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_smul, one_mul]
    module
  rw [su11Moebius, hnum, hden, Ring.inverse_mul (Or.inl hd₁), ← mul_assoc,
    Ring.mul_inverse_cancel_right _ _ hd₂]; rfl

end MobiusBanach

/-! ### Hilbert-Space Contractions, Defect Operators, and Sz.-Nagy–Foiaş Model -/

section HilbertContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Exact quadratic-form norm identity
`‖(star g.β • T + star g.α • 1) x‖^2 - ‖(g.α • T + g.β • 1) x‖^2 = ‖x‖^2 - ‖T x‖^2`. -/
theorem norm_sq_su11Denom_sub_norm_sq_su11Numer (g : SU11) (T : H →L[ℂ] H) (x : H) :
    ‖su11Denom g T x‖ ^ 2 - ‖su11Numer g T x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  have hd : ‖su11Denom g T x‖ ^ 2 =
      ‖g.β‖ ^ 2 * ‖T x‖ ^ 2 + ‖g.α‖ ^ 2 * ‖x‖ ^ 2 +
        2 * RCLike.re (g.β * star g.α * ⟪T x, x⟫_ℂ) := by
    rw [su11Denom, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, one_apply_eq_self, norm_add_sq (𝕜 := ℂ),
      norm_smul, norm_smul, mul_pow, mul_pow, norm_star, norm_star, inner_smul_left,
      inner_smul_right, ← Complex.star_def, star_star, ← mul_assoc]
    ring
  have hn : ‖su11Numer g T x‖ ^ 2 =
      ‖g.α‖ ^ 2 * ‖T x‖ ^ 2 + ‖g.β‖ ^ 2 * ‖x‖ ^ 2 +
        2 * RCLike.re (g.β * star g.α * ⟪T x, x⟫_ℂ) := by
    rw [su11Numer, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, one_apply_eq_self, norm_add_sq (𝕜 := ℂ),
      norm_smul, norm_smul, mul_pow, mul_pow, inner_smul_left, inner_smul_right,
      ← Complex.star_def, mul_left_comm, ← mul_assoc]
    ring
  rw [hd, hn]
  linear_combination (‖x‖ ^ 2 - ‖T x‖ ^ 2) * g.normSq_α_sub_normSq_β

/-- Operator-algebraic form of the `SU(1,1)` denominator-numerator identity:
`(su11Denom g T).adjoint * su11Denom g T - (su11Numer g T).adjoint * su11Numer g T =`
`1 - T.adjoint * T`. -/
theorem su11Denom_adjoint_mul_sub_su11Numer_adjoint_mul (g : SU11) (T : H →L[ℂ] H) :
    (su11Denom g T).adjoint * su11Denom g T - (su11Numer g T).adjoint * su11Numer g T =
      1 - T.adjoint * T := by
  have h1 : (su11Denom g T).adjoint = g.β • T.adjoint + g.α • 1 := by
    simp [su11Denom, ← ContinuousLinearMap.star_eq_adjoint, star_smul]
  have h2 : (su11Numer g T).adjoint = star g.α • T.adjoint + star g.β • 1 := by
    simp [su11Numer, ← ContinuousLinearMap.star_eq_adjoint, star_smul]
  have hdet : (g.α * star g.α - g.β * star g.β : ℂ) = 1 := by
    have := g.det_coe; rw [Matrix.det_fin_two] at this; simpa using this
  have hdet' : (star g.α * g.α - star g.β * g.β : ℂ) = 1 := by simpa [mul_comm] using hdet
  rw [h1, h2, su11Denom, su11Numer]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul,
    mul_one]
  have hc₁ : g.β * star g.β - star g.α * g.α = -1 := by linear_combination -hdet'
  have hc₂ : g.α * star g.α - star g.β * g.β = 1 := by linear_combination hdet
  calc _
      = (g.β * star g.β - star g.α * g.α) • (T.adjoint * T) +
          (g.α * star g.α - star g.β * g.β) • (1 : H →L[ℂ] H) +
          (g.β * star g.α - star g.α * g.β) • T.adjoint +
          (g.α * star g.β - star g.β * g.α) • T := by
        module
    _ = 1 - T.adjoint * T := by
        rw [hc₁, hc₂, mul_comm (star g.α), sub_self, zero_smul, mul_comm (star g.β), sub_self,
          zero_smul, add_zero, add_zero, neg_one_smul, one_smul, add_comm, ← sub_eq_add_neg]

/-- Every strict Hilbert-space contraction `‖T‖ < 1` has `spectralRadius ℂ T < 1`. -/
theorem spectralRadius_lt_one_of_norm_lt_one {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    spectralRadius ℂ T < 1 :=
  lt_of_le_of_lt (spectralRadius_le_nnNorm T) (by exact_mod_cast hT)

/-- Direct invertibility of `su11Denom g T` for a strict contraction `‖T‖ < 1`. -/
theorem isUnit_su11Denom_of_norm_lt_one (g : SU11) {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    IsUnit (su11Denom g T) :=
  isUnit_su11Denom_of_spectralRadius_lt_one g (spectralRadius_lt_one_of_norm_lt_one hT)

/-- The `SU(1,1)` Möbius transform preserves strict Hilbert contractions `‖T‖ < 1`. -/
theorem norm_su11Moebius_lt_one (g : SU11) {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    ‖su11Moebius g T‖ < 1 := by
  have hd := isUnit_su11Denom_of_norm_lt_one g hT
  have hden_pos : 0 < ‖g.α‖ + ‖g.β‖ := by linarith [g.one_le_norm_α, norm_nonneg g.β]
  have hT_nn : 0 ≤ ‖T‖ := norm_nonneg T
  have hdiff_le : (1 - ‖T‖ ^ 2) / (‖g.α‖ + ‖g.β‖) ^ 2 ≤ 1 := by
    have : 1 ≤ ‖g.α‖ + ‖g.β‖ := by linarith [g.one_le_norm_α, norm_nonneg g.β]
    rw [div_le_one (sq_pos_of_pos hden_pos)]; nlinarith
  let c : ℝ := Real.sqrt (1 - (1 - ‖T‖ ^ 2) / (‖g.α‖ + ‖g.β‖) ^ 2)
  have hc_lt : c < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, sub_lt_self_iff]
    exact div_pos (by nlinarith) (sq_pos_of_pos hden_pos)
  have hbound : ‖su11Moebius g T‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    let x : H := Ring.inverse (su11Denom g T) y
    have hy : su11Denom g T x = y := by
      change (su11Denom g T * Ring.inverse (su11Denom g T)) y = y
      rw [Ring.mul_inverse_cancel _ hd]; rfl
    have hy_le : ‖y‖ ≤ (‖g.α‖ + ‖g.β‖) * ‖x‖ := by
      rw [← hy, su11Denom, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, one_apply_eq_self]
      calc ‖star g.β • T x + star g.α • x‖
          ≤ ‖star g.β • T x‖ + ‖star g.α • x‖ := norm_add_le _ _
        _ = ‖g.β‖ * ‖T x‖ + ‖g.α‖ * ‖x‖ := by simp [norm_smul]
        _ ≤ ‖g.β‖ * (‖T‖ * ‖x‖) + ‖g.α‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
        _ ≤ ‖g.β‖ * (1 * ‖x‖) + ‖g.α‖ * ‖x‖ := by gcongr
        _ = (‖g.α‖ + ‖g.β‖) * ‖x‖ := by ring
    have hdiff := norm_sq_su11Denom_sub_norm_sq_su11Numer g T x
    rw [hy] at hdiff
    have hx_diff : (1 - ‖T‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖su11Moebius g T y‖ ^ 2 := by
      have := T.le_opNorm x
      have hTx : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg (T x)]
      exact hdiff ▸ by nlinarith
    have hx_norm : ‖y‖ ^ 2 / (‖g.α‖ + ‖g.β‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]; nlinarith [norm_nonneg y, norm_nonneg x]
    have hsq_le : ‖su11Moebius g T y‖ ^ 2 ≤
        (1 - (1 - ‖T‖ ^ 2) / (‖g.α‖ + ‖g.β‖) ^ 2) * ‖y‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hx_norm (by nlinarith : 0 ≤ 1 - ‖T‖ ^ 2)
      linarith [show (1 - ‖T‖ ^ 2) / (‖g.α‖ + ‖g.β‖) ^ 2 * ‖y‖ ^ 2 =
        (1 - ‖T‖ ^ 2) * (‖y‖ ^ 2 / (‖g.α‖ + ‖g.β‖) ^ 2) by ring]
    rw [← Real.sqrt_sq (norm_nonneg (su11Moebius g T y))]
    calc Real.sqrt (‖su11Moebius g T y‖ ^ 2)
        ≤ Real.sqrt ((1 - (1 - ‖T‖ ^ 2) / (‖g.α‖ + ‖g.β‖) ^ 2) * ‖y‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = c * ‖y‖ := by rw [Real.sqrt_mul (sub_nonneg.mpr hdiff_le), Real.sqrt_sq (norm_nonneg y)]
  exact lt_of_le_of_lt hbound hc_lt

end HilbertContraction

section StrictContractionAction

/-- The subtype of spectral contractions `spectralRadius ℂ T < 1` in a complex normed algebra `A`.
-/
abbrev SpectralContraction (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] : Type _ :=
  { T : A // spectralRadius ℂ T < 1 }

/-- `SU11` acts on `SpectralContraction A` in any complex Banach algebra `A` via `su11Moebius`,
yielding a permutation-valued group homomorphism `SU11 →* Equiv.Perm (SpectralContraction A)`. -/
noncomputable def su11SpectralContractionPermHom (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] :
    SU11 →* Equiv.Perm (SpectralContraction A) where
  toFun g :=
    { toFun T := ⟨su11Moebius g T.1, spectralRadius_su11Moebius_lt_one g T.2⟩
      invFun T := ⟨su11Moebius g⁻¹ T.1, spectralRadius_su11Moebius_lt_one g⁻¹ T.2⟩
      left_inv T := Subtype.ext <| by
        change su11Moebius g⁻¹ (su11Moebius g T.1) = T.1
        rw [← su11Moebius_mul g⁻¹ g T.2, inv_mul_cancel, su11Moebius_one]
      right_inv T := Subtype.ext <| by
        change su11Moebius g (su11Moebius g⁻¹ T.1) = T.1
        rw [← su11Moebius_mul g g⁻¹ T.2, mul_inv_cancel, su11Moebius_one] }
  map_one' := by ext T; simp
  map_mul' g₁ g₂ := by ext T; exact su11Moebius_mul g₁ g₂ T.2

@[simp, grind =]
theorem coe_su11SpectralContractionPermHom_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (g : SU11) (T : SpectralContraction A) :
    (su11SpectralContractionPermHom A g T : A) = su11Moebius g T.1 := by rfl

/-- Evaluating `covariantTransform` on `su11SpectralContractionPermHom A` at `g⁻¹` yields
`F (su11Moebius g T.1)`. -/
theorem covariantTransform_su11SpectralContraction_inv {A U : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (F : SpectralContraction A → U)
    (T : SpectralContraction A) (g : SU11) :
    covariantTransform (su11SpectralContractionPermHom A) F T g⁻¹ =
      F ⟨su11Moebius g T.1, spectralRadius_su11Moebius_lt_one g T.2⟩ := by
  simp only [covariantTransform, inv_inv]
  rfl

/-- For any fiducial map `F : SpectralContraction A → U`, the covariant transform on
`su11SpectralContractionPermHom A` intertwines the `SU(1,1)` Möbius action with
`leftRegularAction`. -/
theorem covariantTransform_su11SpectralContraction_intertwines {A U : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (F : SpectralContraction A → U) (g : SU11)
    (T : SpectralContraction A) :
    covariantTransform (su11SpectralContractionPermHom A) F
        (su11SpectralContractionPermHom A g T) =
      leftRegularAction g (covariantTransform (su11SpectralContractionPermHom A) F T) :=
  covariantTransform_intertwines (su11SpectralContractionPermHom A) F g T

/-- The subtype of strict contractions `‖T‖ < 1` on a Hilbert space `H`. -/
abbrev StrictContraction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Type _ :=
  { T : H →L[ℂ] H // ‖T‖ < 1 }

/-- `SU11` acts on `StrictContraction H` via `su11Moebius`, yielding a permutation-valued group
homomorphism `SU11 →* Equiv.Perm (StrictContraction H)`. -/
noncomputable def su11ContractionPermHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    SU11 →* Equiv.Perm (StrictContraction H) where
  toFun g :=
    { toFun T := ⟨su11Moebius g T.1, norm_su11Moebius_lt_one g T.2⟩
      invFun T := ⟨su11Moebius g⁻¹ T.1, norm_su11Moebius_lt_one g⁻¹ T.2⟩
      left_inv T := Subtype.ext <| by
        change su11Moebius g⁻¹ (su11Moebius g T.1) = T.1
        rw [← su11Moebius_mul g⁻¹ g (spectralRadius_lt_one_of_norm_lt_one T.2), inv_mul_cancel,
          su11Moebius_one]
      right_inv T := Subtype.ext <| by
        change su11Moebius g (su11Moebius g⁻¹ T.1) = T.1
        rw [← su11Moebius_mul g g⁻¹ (spectralRadius_lt_one_of_norm_lt_one T.2), mul_inv_cancel,
          su11Moebius_one] }
  map_one' := by ext T x; simp
  map_mul' g₁ g₂ := by
    ext T x
    exact congrArg (fun X : H →L[ℂ] H ↦ X x)
      (su11Moebius_mul g₁ g₂ (spectralRadius_lt_one_of_norm_lt_one T.2))

@[simp, grind =]
theorem coe_su11ContractionPermHom_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (g : SU11) (T : StrictContraction H) :
    (su11ContractionPermHom H g T : H →L[ℂ] H) = su11Moebius g T.1 := by rfl

/-- Connection with `Core.lean`'s `covariantTransform`: evaluating `covariantTransform` at `g⁻¹`
yields `F (su11Moebius g T.1)`. -/
theorem covariantTransform_su11Contraction_inv {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : StrictContraction H → U)
    (T : StrictContraction H) (g : SU11) :
    covariantTransform (su11ContractionPermHom H) F T g⁻¹ =
      F ⟨su11Moebius g T.1, norm_su11Moebius_lt_one g T.2⟩ := by
  simp only [covariantTransform, inv_inv]
  rfl

end StrictContractionAction

/-! ### Example 18: Defect Operators and Sz.-Nagy–Foiaş Characteristic Function -/

section DefectAndCharFn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The defect operator `D_T = (1 - T^* T)^{1/2}` defined via the continuous functional calculus. -/
noncomputable def defectOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (1 - T.adjoint * T)

theorem defectOp_def (T : H →L[ℂ] H) : defectOp T = CFC.sqrt (1 - T.adjoint * T) := by rfl

private lemma zero_le_one_sub_adjoint_mul {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - T.adjoint * T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
  · change star (1 - T.adjoint * T) = 1 - T.adjoint * T
    rw [star_sub, star_one, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, inner_sub_left]
    change 0 ≤ (⟪x, x⟫_ℂ - ⟪T.adjoint (T x), x⟫_ℂ).re
    rw [ContinuousLinearMap.adjoint_inner_left, Complex.sub_re,
      show (⟪x, x⟫_ℂ).re = RCLike.re ⟪x, x⟫_ℂ from rfl,
      show (⟪T x, T x⟫_ℂ).re = RCLike.re ⟪T x, T x⟫_ℂ from rfl,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq, sub_nonneg]
    have hTx : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)
    nlinarith [norm_nonneg (T x), norm_nonneg x]

private lemma zero_le_one_sub_mul_adjoint {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - T * T.adjoint := by
  simpa using zero_le_one_sub_adjoint_mul (T := T.adjoint) (by simpa using hT)

@[simp] theorem defectOp_nonneg (T : H →L[ℂ] H) : 0 ≤ defectOp T := CFC.sqrt_nonneg _
theorem isSelfAdjoint_defectOp (T : H →L[ℂ] H) : IsSelfAdjoint (defectOp T) :=
  (defectOp_nonneg T).isSelfAdjoint

@[simp]
theorem defectOp_adjoint_eq (T : H →L[ℂ] H) : (defectOp T).adjoint = defectOp T := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact (isSelfAdjoint_defectOp T).star_eq

/-- Defining square identity `D_T * D_T = 1 - T^* T` for contractions `‖T‖ ≤ 1`. -/
theorem defectOp_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T * defectOp T = 1 - T.adjoint * T :=
  CFC.sqrt_mul_sqrt_self _ (zero_le_one_sub_adjoint_mul hT)

/-- Dual square identity `D_{T*} * D_{T*} = 1 - T T^*` for contractions `‖T‖ ≤ 1`. -/
theorem defectOp_adjoint_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T.adjoint * defectOp T.adjoint = 1 - T * T.adjoint := by
  simpa using defectOp_sq (T := T.adjoint) (by simpa using hT)

private lemma spectrum_subset_Icc_zero_one {a : H →L[ℂ] H} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    spectrum ℝ a ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
  ⟨spectrum_nonneg_of_nonneg ha0 hx, (CFC.le_one_iff a ha0.isSelfAdjoint).mp ha1 x hx⟩

private lemma one_sub_adjoint_mul_le_one (T : H →L[ℂ] H) : 1 - T.adjoint * T ≤ 1 := by
  rw [sub_le_self_iff, ContinuousLinearMap.nonneg_iff_isPositive]
  simpa [ContinuousLinearMap.mul_def] using ContinuousLinearMap.isPositive_adjoint_comp_self T

/-- Fundamental defect intertwining relation `T * D_T = D_{T*} * T` for contractions `‖T‖ ≤ 1`. -/
theorem mul_defectOp_eq_defectOp_adjoint_mul {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    T * defectOp T = defectOp T.adjoint * T := by
  let A₁ : H →L[ℂ] H := 1 - T.adjoint * T
  let A₂ : H →L[ℂ] H := 1 - T * T.adjoint
  have hA₁0 : 0 ≤ A₁ := zero_le_one_sub_adjoint_mul hT
  have hA₂0 : 0 ≤ A₂ := zero_le_one_sub_mul_adjoint hT
  have hs₁ := spectrum_subset_Icc_zero_one hA₁0 (one_sub_adjoint_mul_le_one T)
  have hs₂ := spectrum_subset_Icc_zero_one hA₂0
    (by
      have h := one_sub_adjoint_mul_le_one T.adjoint
      rwa [ContinuousLinearMap.adjoint_adjoint] at h)
  let ι₁ : C(spectrum ℝ A₁, Set.Icc (0 : ℝ) 1) := ⟨Set.inclusion hs₁, continuous_inclusion hs₁⟩
  let ι₂ : C(spectrum ℝ A₂, Set.Icc (0 : ℝ) 1) := ⟨Set.inclusion hs₂, continuous_inclusion hs₂⟩
  let Φ₁ := (cfcHom hA₁0.isSelfAdjoint).toAlgHom.comp
    (ContinuousMap.compStarAlgHom' ℝ ℝ ι₁).toAlgHom
  let Φ₂ := (cfcHom hA₂0.isSelfAdjoint).toAlgHom.comp
    (ContinuousMap.compStarAlgHom' ℝ ℝ ι₂).toAlgHom
  have hΦ₁ : Continuous Φ₁ :=
    (cfcHom_continuous hA₁0.isSelfAdjoint).comp (ContinuousMap.continuous_precomp ι₁)
  have hΦ₂ : Continuous Φ₂ :=
    (cfcHom_continuous hA₂0.isSelfAdjoint).comp (ContinuousMap.continuous_precomp ι₂)
  have key : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), T * Φ₁ f = Φ₂ f * T := by
    intro f
    induction f using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : Φ₁ (.const _ r) = algebraMap ℝ (H →L[ℂ] H) r := Φ₁.commutes r
      have h2 : Φ₂ (.const _ r) = algebraMap ℝ (H →L[ℂ] H) r := Φ₂.commutes r
      rw [h1, h2, Algebra.commutes]
    | id =>
      have h1 : Φ₁ (.restrict _ (.id ℝ)) = A₁ := by
        calc Φ₁ (.restrict _ (.id ℝ))
            = cfcHom hA₁0.isSelfAdjoint (.restrict _ (.id ℝ)) := by
              change cfcHom hA₁0.isSelfAdjoint _ = _
              congr 1
          _ = A₁ := cfcHom_id hA₁0.isSelfAdjoint
      have h2 : Φ₂ (.restrict _ (.id ℝ)) = A₂ := by
        calc Φ₂ (.restrict _ (.id ℝ))
            = cfcHom hA₂0.isSelfAdjoint (.restrict _ (.id ℝ)) := by
              change cfcHom hA₂0.isSelfAdjoint _ = _
              congr 1
          _ = A₂ := cfcHom_id hA₂0.isSelfAdjoint
      rw [h1, h2]; simp [A₁, A₂, mul_sub, sub_mul, mul_assoc]
    | star_id =>
      have h1 : Φ₁ (star (.restrict _ (.id ℝ))) = A₁ := by
        calc Φ₁ (star (.restrict _ (.id ℝ)))
            = cfcHom hA₁0.isSelfAdjoint (.restrict _ (.id ℝ)) := by
              change cfcHom hA₁0.isSelfAdjoint _ = _
              congr 1
          _ = A₁ := cfcHom_id hA₁0.isSelfAdjoint
      have h2 : Φ₂ (star (.restrict _ (.id ℝ))) = A₂ := by
        calc Φ₂ (star (.restrict _ (.id ℝ)))
            = cfcHom hA₂0.isSelfAdjoint (.restrict _ (.id ℝ)) := by
              change cfcHom hA₂0.isSelfAdjoint _ = _
              congr 1
          _ = A₂ := cfcHom_id hA₂0.isSelfAdjoint
      rw [h1, h2]; simp [A₁, A₂, mul_sub, sub_mul, mul_assoc]
    | add _ _ hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
    | mul _ _ hf hg => simp only [map_mul, ← mul_assoc, hf]; simp only [mul_assoc, hg]
    | frequently _ hf =>
      have hclosed : IsClosed { g : C(Set.Icc (0 : ℝ) 1, ℝ) | T * Φ₁ g = Φ₂ g * T } :=
        isClosed_eq (continuous_const.mul hΦ₁) (hΦ₂.mul continuous_const)
      exact hclosed.mem_of_frequently_of_tendsto hf Filter.tendsto_id
  let fsqrt : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ Real.sqrt x.1, by fun_prop⟩
  have hsqrt₁ : Φ₁ fsqrt = defectOp T := by
    rw [defectOp, CFC.sqrt_eq_real_sqrt _ hA₁0,
      cfcₙ_eq_cfc (f := Real.sqrt) (a := A₁) Real.continuous_sqrt.continuousOn Real.sqrt_zero,
      cfc_apply Real.sqrt A₁ hA₁0.isSelfAdjoint (hf := Real.continuous_sqrt.continuousOn)]
    rfl
  have hsqrt₂ : Φ₂ fsqrt = defectOp T.adjoint := by
    rw [defectOp, show 1 - T.adjoint.adjoint * T.adjoint = A₂ by simp [A₂],
      CFC.sqrt_eq_real_sqrt _ hA₂0,
      cfcₙ_eq_cfc (f := Real.sqrt) (a := A₂) Real.continuous_sqrt.continuousOn Real.sqrt_zero,
      cfc_apply Real.sqrt A₂ hA₂0.isSelfAdjoint (hf := Real.continuous_sqrt.continuousOn)]
    rfl
  simpa [hsqrt₁, hsqrt₂] using key fsqrt

/-- Adjoint defect intertwining relation `D_T * T^* = T^* * D_{T*}` for `‖T‖ ≤ 1`. -/
theorem defectOp_mul_adjoint_eq_adjoint_mul_defectOp_adjoint {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T * T.adjoint = T.adjoint * defectOp T.adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (mul_defectOp_eq_defectOp_adjoint_mul hT)
  simpa [ContinuousLinearMap.mul_def] using h

/-- The Sz.-Nagy–Foiaş characteristic function
`Θ_T(z) = -T + D_{T*} (1 - z T*)⁻¹ z D_T` for `‖z‖ < 1`. -/
noncomputable def charFn (T : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  -T + defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (z • defectOp T)

theorem charFn_def (T : H →L[ℂ] H) (z : ℂ) :
    charFn T z = -T + defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (z • defectOp T) :=
  by rfl

/-- Diagonal rotation element `diag(e^{i φ / 2}, e^{-i φ / 2})` in `SU11`. -/
noncomputable def su11Rot (φ : ℝ) : SU11 :=
  SU11.mk' (Complex.exp ((φ / 2 : ℝ) * Complex.I)) 0 (by
    rw [Complex.norm_exp_ofReal_mul_I]; norm_num)

/-- Normalized disk-automorphism element `(1 - ‖z‖^2)^{-1/2} [[1, -z], [-bar z, 1]]` in `SU11`. -/
noncomputable def su11Disc (z : ℂ) (hz : ‖z‖ < 1) : SU11 :=
  SU11.mk' ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ : ℂ)
    (-((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ : ℂ) * z) (by
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsq : (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    have hnn : 0 ≤ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg (1 - ‖z‖ ^ 2))
    have hnorm : ‖((Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)⁻¹)‖ = (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg (1 - ‖z‖ ^ 2))]
    rw [norm_mul, norm_neg, hnorm, mul_pow, ← mul_one_sub, hsq, inv_mul_cancel₀ hpos.ne'])

/-- Normalized Möbius element `su11Rot φ * su11Disc z hz ∈ SU11`. -/
noncomputable def su11RotDisc (φ : ℝ) (z : ℂ) (hz : ‖z‖ < 1) : SU11 :=
  su11Rot φ * su11Disc z hz

@[simp] private lemma su11Rot_α (φ : ℝ) :
    (su11Rot φ).α = Complex.exp ((φ / 2 : ℝ) * Complex.I) := by rfl

@[simp] private lemma su11Rot_β (φ : ℝ) : (su11Rot φ).β = 0 := by rfl

@[simp] private lemma su11Disc_α (z : ℂ) (hz : ‖z‖ < 1) :
    (su11Disc z hz).α = ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ : ℂ) := by rfl

@[simp] private lemma su11Disc_β (z : ℂ) (hz : ‖z‖ < 1) :
    (su11Disc z hz).β = -((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ : ℂ) * z := by rfl

private lemma su11RotDisc_α (φ : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    (su11RotDisc φ z hz).α =
      Complex.exp ((φ / 2 : ℝ) * Complex.I) * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)⁻¹ := by
  simp only [su11RotDisc, SU11.α_mul, su11Rot_α, su11Rot_β, su11Disc_α, su11Disc_β, zero_mul,
    add_zero]

private lemma su11RotDisc_β (φ : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    (su11RotDisc φ z hz).β =
      -Complex.exp ((φ / 2 : ℝ) * Complex.I) * (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)⁻¹ * z := by
  simp only [su11RotDisc, SU11.β_mul, su11Rot_α, su11Rot_β, su11Disc_α, su11Disc_β,
    zero_mul, add_zero, mul_neg, neg_mul, mul_assoc]

private lemma isUnit_one_sub_smul_of_norm_lt_one {S : H →L[ℂ] H} (hS : ‖S‖ ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) : IsUnit (1 - w • S) := by
  have hnorm : ‖w • S‖ < 1 := by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hS) hw
  exact (Units.oneSub (w • S) hnorm).isUnit

omit [CompleteSpace H] in
/-- Explicit disk-automorphism formula
`su11Moebius (su11RotDisc φ z hz) T = e^{i φ} • (T - z • 1) * (1 - star z • T)⁻¹`. -/
theorem su11Moebius_su11RotDisc (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (T : H →L[ℂ] H) :
    su11Moebius (su11RotDisc φ z hz) T =
      Complex.exp (φ * Complex.I) • ((T - z • 1) * Ring.inverse (1 - star z • T)) := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let s : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)⁻¹
  have hs0 : s ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
  let u₁ : ℂ := Complex.exp ((φ / 2 : ℝ) * Complex.I)
  have hu₁ : star u₁ = Complex.exp (-((φ / 2 : ℝ) * Complex.I)) := by
    dsimp only [u₁]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  have hu₁_mul : u₁ * (star u₁)⁻¹ = Complex.exp (φ * Complex.I) := by
    rw [hu₁, ← Complex.exp_neg, neg_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have hden : su11Denom (su11RotDisc φ z hz) T = (star u₁ * s) • (1 - star z • T) := by
    rw [su11Denom, su11RotDisc_α, su11RotDisc_β]
    have hs_star : star s = s := by simp [s, Complex.conj_ofReal]
    rw [show star (u₁ * s) = star u₁ * s by rw [star_mul, hs_star, mul_comm],
      show star (-u₁ * s * z) = -(star u₁ * s * star z) by
        rw [star_mul, star_mul, star_neg, hs_star]; ring,
      neg_smul, add_comm, ← sub_eq_add_neg, smul_sub, smul_smul]
  have hnum : su11Numer (su11RotDisc φ z hz) T = (u₁ * s) • (T - z • 1) := by
    rw [su11Numer, su11RotDisc_α, su11RotDisc_β]
    rw [show -u₁ * s * z = -(u₁ * s * z) by ring, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul]
  have hc_ne : star u₁ * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr (Complex.exp_ne_zero _)) hs0
  rw [su11Moebius, hnum, hden, ring_inverse_smul' _ hc_ne, mul_smul_comm, smul_mul_assoc,
    smul_smul]
  congr 1
  calc (star u₁ * s)⁻¹ * (u₁ * s)
      = (u₁ * (star u₁)⁻¹) * (s * s⁻¹) := by ring
    _ = Complex.exp (φ * Complex.I) := by rw [hu₁_mul, mul_inv_cancel₀ hs0, mul_one]

private lemma ring_inverse_one_sub_adjoint_eq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (Ring.inverse (1 - star z • T)).adjoint = Ring.inverse (1 - z • T.adjoint) := by
  have hu₁ := isUnit_one_sub_smul_of_norm_lt_one hT (w := star z) (by simpa using hz)
  have hu₂ := isUnit_one_sub_smul_of_norm_lt_one (S := T.adjoint) (by simpa using hT) hz
  have hadj : (1 - star z • T).adjoint = 1 - z • T.adjoint := by
    simp [← ContinuousLinearMap.star_eq_adjoint, star_smul]
  have hprod : (1 - z • T.adjoint) * (Ring.inverse (1 - star z • T)).adjoint = 1 := by
    rw [← hadj, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ hu₁, ContinuousLinearMap.adjoint_one]
  calc (Ring.inverse (1 - star z • T)).adjoint
      = 1 * (Ring.inverse (1 - star z • T)).adjoint := (one_mul _).symm
    _ = (Ring.inverse (1 - z • T.adjoint) * (1 - z • T.adjoint)) *
          (Ring.inverse (1 - star z • T)).adjoint := by rw [Ring.inverse_mul_cancel _ hu₂]
    _ = Ring.inverse (1 - z • T.adjoint) *
          ((1 - z • T.adjoint) * (Ring.inverse (1 - star z • T)).adjoint) := mul_assoc _ _ _
    _ = Ring.inverse (1 - z • T.adjoint) := by rw [hprod, mul_one]

private lemma ring_inverse_one_sub_adjoint_eq' {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (Ring.inverse (1 - z • T.adjoint)).adjoint = Ring.inverse (1 - star z • T) := by
  have := congrArg ContinuousLinearMap.adjoint (ring_inverse_one_sub_adjoint_eq hT hz)
  simpa using this.symm

omit [CompleteSpace H] in
private lemma su11_mobius_alg_id (S₁ S₂ : H →L[ℂ] H) (w₁ w₂ : ℂ) :
    (1 - w₁ • S₁) * (1 - w₂ • S₂) - (S₁ - w₂ • 1) * (S₂ - w₁ • 1) =
      (1 - w₁ * w₂) • (1 - S₁ * S₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub, sub_smul, one_smul]
  module

private lemma su11_rotDisc_adjoint (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) :
    (su11Moebius (su11RotDisc φ z hz) T).adjoint =
      Complex.exp (-(φ * Complex.I)) •
        (Ring.inverse (1 - z • T.adjoint) * (T.adjoint - star z • 1)) := by
  rw [su11Moebius_su11RotDisc φ hz T, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_mul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ring_inverse_one_sub_adjoint_eq hT hz]
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_smul, star_one,
    Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg]

/-- Sz.-Nagy–Foiaş defect identity for the Möbius image `B = su11Moebius (su11RotDisc φ z hz) T`:
`1 - B^* B = (1 - ‖z‖^2) • ((1 - z T^*)⁻¹ * D_T^2 * (1 - star z T)⁻¹)`. -/
theorem one_sub_adjoint_mul_su11Moebius (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) :
    let B := su11Moebius (su11RotDisc φ z hz) T
    1 - B.adjoint * B =
      (1 - ‖z‖ ^ 2) •
        (Ring.inverse (1 - z • T.adjoint) * (defectOp T * defectOp T) *
          Ring.inverse (1 - star z • T)) := by
  intro B
  have hu₁ := isUnit_one_sub_smul_of_norm_lt_one hT (w := star z) (by simpa using hz)
  have hu₂ := isUnit_one_sub_smul_of_norm_lt_one (S := T.adjoint) (by simpa using hT) hz
  have hBB : B.adjoint * B =
      Ring.inverse (1 - z • T.adjoint) *
        ((T.adjoint - star z • 1) * (T - z • 1)) * Ring.inverse (1 - star z • T) := by
    rw [show B = su11Moebius (su11RotDisc φ z hz) T from rfl, su11_rotDisc_adjoint φ hz hT,
      su11Moebius_su11RotDisc φ hz T, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    simp only [mul_assoc]
  have h1 : (1 : H →L[ℂ] H) =
      Ring.inverse (1 - z • T.adjoint) *
        ((1 - z • T.adjoint) * (1 - star z • T)) * Ring.inverse (1 - star z • T) := by
    calc (1 : H →L[ℂ] H)
        = Ring.inverse (1 - z • T.adjoint) * (1 - z • T.adjoint) *
            ((1 - star z • T) * Ring.inverse (1 - star z • T)) := by
          rw [Ring.inverse_mul_cancel _ hu₂, Ring.mul_inverse_cancel _ hu₁, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hzsq : (1 - z * star z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  nth_rw 1 [h1]
  rw [hBB, ← sub_mul, ← mul_sub, su11_mobius_alg_id, hzsq, defectOp_sq hT]
  simp only [mul_smul_comm, smul_mul_assoc]; rfl

/-- Dual Sz.-Nagy–Foiaş defect identity for `B = su11Moebius (su11RotDisc φ z hz) T`:
`1 - B B^* = (1 - ‖z‖^2) • ((1 - star z T)⁻¹ * D_{T*}^2 * (1 - z T^*)⁻¹)`. -/
theorem one_sub_su11Moebius_mul_adjoint (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) :
    let B := su11Moebius (su11RotDisc φ z hz) T
    1 - B * B.adjoint =
      (1 - ‖z‖ ^ 2) •
        (Ring.inverse (1 - star z • T) * (defectOp T.adjoint * defectOp T.adjoint) *
          Ring.inverse (1 - z • T.adjoint)) := by
  intro B
  have hu₁ := isUnit_one_sub_smul_of_norm_lt_one hT (w := star z) (by simpa using hz)
  have hu₂ := isUnit_one_sub_smul_of_norm_lt_one (S := T.adjoint) (by simpa using hT) hz
  have hcomm : (T - z • 1) * Ring.inverse (1 - star z • T) =
      Ring.inverse (1 - star z • T) * (T - z • 1) := by
    have hc := ring_inverse_commute' hu₁ (a := T) (by simp [sub_mul, mul_sub])
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc]
  have hcomm' : Ring.inverse (1 - z • T.adjoint) * (T.adjoint - star z • 1) =
      (T.adjoint - star z • 1) * Ring.inverse (1 - z • T.adjoint) := by
    have hc := ring_inverse_commute' hu₂ (a := T.adjoint) (by simp [sub_mul, mul_sub])
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc]
  have hBB : B * B.adjoint =
      Ring.inverse (1 - star z • T) *
        ((T - z • 1) * (T.adjoint - star z • 1)) * Ring.inverse (1 - z • T.adjoint) := by
    rw [show B = su11Moebius (su11RotDisc φ z hz) T from rfl, su11_rotDisc_adjoint φ hz hT,
      su11Moebius_su11RotDisc φ hz T, hcomm, hcomm', smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    simp only [mul_assoc]
  have h1 : (1 : H →L[ℂ] H) =
      Ring.inverse (1 - star z • T) *
        ((1 - star z • T) * (1 - z • T.adjoint)) * Ring.inverse (1 - z • T.adjoint) := by
    calc (1 : H →L[ℂ] H)
        = Ring.inverse (1 - star z • T) * (1 - star z • T) *
            ((1 - z • T.adjoint) * Ring.inverse (1 - z • T.adjoint)) := by
          rw [Ring.inverse_mul_cancel _ hu₁, Ring.mul_inverse_cancel _ hu₂, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hzsq : (1 - star z * z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (star z) z, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  nth_rw 1 [h1]
  rw [hBB, ← sub_mul, ← mul_sub, su11_mobius_alg_id, hzsq, defectOp_adjoint_sq hT]
  simp only [mul_smul_comm, smul_mul_assoc]; rfl

/-- Norm factorization of the Möbius defect operators `D_B` and `D_{B*}` on vectors. -/
theorem norm_sq_defectOp_su11Moebius (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H}
    (hT : ‖T‖ < 1) (x : H) :
    let B := su11Moebius (su11RotDisc φ z hz) T
    ‖defectOp B x‖ ^ 2 = (1 - ‖z‖ ^ 2) * ‖defectOp T (Ring.inverse (1 - star z • T) x)‖ ^ 2 ∧
      ‖defectOp B.adjoint x‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * ‖defectOp T.adjoint (Ring.inverse (1 - z • T.adjoint) x)‖ ^ 2 := by
  intro B
  have hB_le : ‖B‖ ≤ 1 := (norm_su11Moebius_lt_one _ hT).le
  have h1 : ‖defectOp B x‖ ^ 2 = RCLike.re ⟪(1 - B.adjoint * B) x, x⟫_ℂ := by
    rw [← defectOp_sq hB_le]
    change ‖defectOp B x‖ ^ 2 = RCLike.re ⟪defectOp B (defectOp B x), x⟫_ℂ
    nth_rw 2 [← defectOp_adjoint_eq B]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have h2 : ‖defectOp B.adjoint x‖ ^ 2 = RCLike.re ⟪(1 - B * B.adjoint) x, x⟫_ℂ := by
    rw [← defectOp_adjoint_sq hB_le]
    change ‖defectOp B.adjoint x‖ ^ 2 = RCLike.re ⟪defectOp B.adjoint (defectOp B.adjoint x), x⟫_ℂ
    nth_rw 2 [← defectOp_adjoint_eq B.adjoint]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · have hsm : ((1 - ‖z‖ ^ 2) •
        (Ring.inverse (1 - z • T.adjoint) * (defectOp T * defectOp T) *
          Ring.inverse (1 - star z • T))) x =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) •
          ((Ring.inverse (1 - z • T.adjoint) * (defectOp T * defectOp T) *
            Ring.inverse (1 - star z • T)) x) := by rfl
    rw [h1, one_sub_adjoint_mul_su11Moebius φ hz hT.le, hsm, inner_smul_left, Complex.conj_ofReal]
    change (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      ← ring_inverse_one_sub_adjoint_eq hT.le hz, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp,
      ← defectOp_adjoint_eq T, ContinuousLinearMap.adjoint_inner_left, defectOp_adjoint_eq T,
      show (⟪defectOp T ((Ring.inverse (1 - star z • T)) x),
        defectOp T ((Ring.inverse (1 - star z • T)) x)⟫_ℂ).re =
        RCLike.re ⟪defectOp T ((Ring.inverse (1 - star z • T)) x),
          defectOp T ((Ring.inverse (1 - star z • T)) x)⟫_ℂ from rfl,
      inner_self_eq_norm_sq]
  · have hsm : ((1 - ‖z‖ ^ 2) •
        (Ring.inverse (1 - star z • T) * (defectOp T.adjoint * defectOp T.adjoint) *
          Ring.inverse (1 - z • T.adjoint))) x =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) •
          ((Ring.inverse (1 - star z • T) * (defectOp T.adjoint * defectOp T.adjoint) *
            Ring.inverse (1 - z • T.adjoint)) x) := by rfl
    rw [h2, one_sub_su11Moebius_mul_adjoint φ hz hT.le, hsm, inner_smul_left, Complex.conj_ofReal]
    change (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      ← ring_inverse_one_sub_adjoint_eq' hT.le hz, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp,
      ← defectOp_adjoint_eq T.adjoint, ContinuousLinearMap.adjoint_inner_left,
      defectOp_adjoint_eq T.adjoint,
      show (⟪defectOp T.adjoint ((Ring.inverse (1 - z • T.adjoint)) x),
        defectOp T.adjoint ((Ring.inverse (1 - z • T.adjoint)) x)⟫_ℂ).re =
        RCLike.re ⟪defectOp T.adjoint ((Ring.inverse (1 - z • T.adjoint)) x),
          defectOp T.adjoint ((Ring.inverse (1 - z • T.adjoint)) x)⟫_ℂ from rfl,
      inner_self_eq_norm_sq]

/-- Algebraic link between `Θ_T(z) D_T` and `B = su11Moebius (su11RotDisc φ z hz) T`:
`Θ_T(z) D_T = -D_{T*} (1 - z T*)⁻¹ (T - z 1)` and
`D_{T*} (1 - z T*)⁻¹ B (1 - star z T) = -e^{i φ} Θ_T(z) D_T`. -/
theorem charFn_mul_defectOp (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    charFn T z * defectOp T =
      -(defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (T - z • 1)) ∧
    defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) *
        su11Moebius (su11RotDisc φ z hz) T * (1 - star z • T) =
      -(Complex.exp (φ * Complex.I) • (charFn T z * defectOp T)) := by
  have hu₁ := isUnit_one_sub_smul_of_norm_lt_one hT (w := star z) (by simpa using hz)
  have hu₂ := isUnit_one_sub_smul_of_norm_lt_one (S := T.adjoint) (by simpa using hT) hz
  have hΘ : charFn T z * defectOp T =
      -(defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (T - z • 1)) := by
    rw [charFn, add_mul, neg_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
      defectOp_sq hT, mul_defectOp_eq_defectOp_adjoint_mul hT]
    have h1 : defectOp T.adjoint * T =
        defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * ((1 - z • T.adjoint) * T) := by
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu₂, one_mul]
    rw [h1, show z • (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (1 - T.adjoint * T)) =
        defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (z • (1 - T.adjoint * T)) by
      simp only [mul_smul_comm]]
    have h2 : -((1 - z • T.adjoint) * T) + z • (1 - T.adjoint * T) = -(T - z • 1) := by
      simp only [sub_mul, one_mul, smul_mul_assoc, smul_sub, neg_sub]; abel
    calc -(defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * ((1 - z • T.adjoint) * T)) +
          defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (z • (1 - T.adjoint * T))
        = defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) *
            (-((1 - z • T.adjoint) * T) + z • (1 - T.adjoint * T)) := by
          rw [mul_add, mul_neg]
      _ = -(defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (T - z • 1)) := by
          rw [h2, mul_neg]
  refine ⟨hΘ, ?_⟩
  rw [su11Moebius_su11RotDisc φ hz T, hΘ]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ hu₁, mul_one,
    smul_neg, neg_neg]

/-- First Sz.-Nagy–Foiaş metric identity (VI.1 (1.2)):
`1 - Θ_T(z)* Θ_T(z) = (1 - ‖z‖^2) • (D_T (1 - star z T)⁻¹ (1 - z T*)⁻¹ D_T)`. -/
theorem one_sub_adjoint_mul_charFn {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    1 - (charFn T z).adjoint * charFn T z =
      (1 - ‖z‖ ^ 2) •
        (defectOp T * Ring.inverse (1 - star z • T) * Ring.inverse (1 - z • T.adjoint) *
          defectOp T) := by
  have hu₁ := isUnit_one_sub_smul_of_norm_lt_one hT (w := star z) (by simpa using hz)
  have hu₂ := isUnit_one_sub_smul_of_norm_lt_one (S := T.adjoint) (by simpa using hT) hz
  have hΘadj : (charFn T z).adjoint =
      -T.adjoint + star z • (defectOp T * Ring.inverse (1 - star z • T) * defectOp T.adjoint) := by
    rw [charFn, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_neg, star_mul, star_mul,
      star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ring_inverse_one_sub_adjoint_eq' hT hz,
      ContinuousLinearMap.star_eq_adjoint]
    simp only [defectOp_adjoint_eq, smul_mul_assoc, mul_assoc]
  have hL : (-T.adjoint) * (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) *
        (z • defectOp T)) =
      defectOp T * (Ring.inverse (1 - star z • T) *
        (z • (-(1 - star z • T) * T.adjoint)) * Ring.inverse (1 - z • T.adjoint)) *
        defectOp T := by
    calc (-T.adjoint) * (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) *
          (z • defectOp T))
        = -(z • ((T.adjoint * defectOp T.adjoint) *
            Ring.inverse (1 - z • T.adjoint) * defectOp T)) := by
          simp only [neg_mul, mul_smul_comm, mul_assoc, smul_neg]
      _ = -(z • ((defectOp T * T.adjoint) *
            Ring.inverse (1 - z • T.adjoint) * defectOp T)) := by
          rw [defectOp_mul_adjoint_eq_adjoint_mul_defectOp_adjoint hT]
      _ = -(z • ((defectOp T * ((Ring.inverse (1 - star z • T) * (1 - star z • T)) *
            T.adjoint)) * Ring.inverse (1 - z • T.adjoint) * defectOp T)) := by
          rw [Ring.inverse_mul_cancel _ hu₁, one_mul]
      _ = defectOp T * (Ring.inverse (1 - star z • T) *
            (z • (-(1 - star z • T) * T.adjoint)) * Ring.inverse (1 - z • T.adjoint)) *
            defectOp T := by
          simp only [mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, mul_assoc, smul_neg]
  have hR : (star z • (defectOp T * Ring.inverse (1 - star z • T) * defectOp T.adjoint)) * (-T) =
      defectOp T * (Ring.inverse (1 - star z • T) *
        (star z • (-T * (1 - z • T.adjoint))) * Ring.inverse (1 - z • T.adjoint)) * defectOp T := by
    calc (star z • (defectOp T * Ring.inverse (1 - star z • T) * defectOp T.adjoint)) * (-T)
        = -(star z • (defectOp T * Ring.inverse (1 - star z • T) *
            (defectOp T.adjoint * T))) := by
          simp only [smul_mul_assoc, mul_neg, mul_assoc]
      _ = -(star z • (defectOp T * Ring.inverse (1 - star z • T) *
            (T * defectOp T))) := by
          rw [mul_defectOp_eq_defectOp_adjoint_mul hT]
      _ = -(star z • (defectOp T * Ring.inverse (1 - star z • T) *
            ((T * ((1 - z • T.adjoint) * Ring.inverse (1 - z • T.adjoint))) * defectOp T))) := by
          rw [Ring.mul_inverse_cancel _ hu₂, mul_one]
      _ = defectOp T * (Ring.inverse (1 - star z • T) *
            (star z • (-T * (1 - z • T.adjoint))) * Ring.inverse (1 - z • T.adjoint)) *
            defectOp T := by
          symm
          simp only [mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, smul_neg, mul_assoc]
  have hC : (star z • (defectOp T * Ring.inverse (1 - star z • T) * defectOp T.adjoint)) *
        (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (z • defectOp T)) =
      defectOp T * (Ring.inverse (1 - star z • T) *
        ((star z * z) • (1 - T * T.adjoint)) * Ring.inverse (1 - z • T.adjoint)) * defectOp T := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [← mul_assoc (defectOp T.adjoint), defectOp_adjoint_sq hT, mul_comm z (star z)]
  have hprod : (charFn T z).adjoint * charFn T z =
      T.adjoint * T +
        defectOp T * (Ring.inverse (1 - star z • T) *
          (z • (-(1 - star z • T) * T.adjoint) + star z • (-T * (1 - z • T.adjoint)) +
            (star z * z) • (1 - T * T.adjoint)) *
          Ring.inverse (1 - z • T.adjoint)) * defectOp T := by
    rw [hΘadj, charFn, add_mul, mul_add, mul_add, neg_mul_neg, hL, hR, hC]
    simp only [mul_add, add_mul, mul_assoc, add_assoc]
  have hmid : z • (-(1 - star z • T) * T.adjoint) + star z • (-T * (1 - z • T.adjoint)) +
      (star z * z) • (1 - T * T.adjoint) =
      (1 - star z • T) * (1 - z • T.adjoint) - ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • 1 := by
    have hzsq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzsq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, neg_mul, smul_sub, smul_neg, smul_smul,
      smul_mul_assoc, mul_smul_comm, hzsq, hzz]
    push_cast
    module
  have hcancel : defectOp T * (Ring.inverse (1 - star z • T) *
        ((1 - star z • T) * (1 - z • T.adjoint)) * Ring.inverse (1 - z • T.adjoint)) *
        defectOp T = defectOp T * defectOp T := by
    calc defectOp T * (Ring.inverse (1 - star z • T) *
          ((1 - star z • T) * (1 - z • T.adjoint)) * Ring.inverse (1 - z • T.adjoint)) *
          defectOp T
        = defectOp T * ((Ring.inverse (1 - star z • T) * (1 - star z • T)) *
            ((1 - z • T.adjoint) * Ring.inverse (1 - z • T.adjoint))) * defectOp T := by
          simp only [mul_assoc]
      _ = defectOp T * defectOp T := by
          rw [Ring.inverse_mul_cancel _ hu₁, Ring.mul_inverse_cancel _ hu₂, mul_one, mul_one]
  rw [hprod, hmid, mul_sub, sub_mul, mul_sub, sub_mul, hcancel, defectOp_sq hT]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc]
  have hreal : ∀ X : H →L[ℂ] H, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • X = (1 - ‖z‖ ^ 2) • X := fun _ ↦ rfl
  rw [hreal]; abel

/-- Second Sz.-Nagy–Foiaş metric identity (VI.1 (1.2)):
`1 - Θ_T(z) Θ_T(z)* = (1 - ‖z‖^2) • (D_{T*} (1 - z T*)⁻¹ (1 - star z T)⁻¹ D_{T*})`. -/
theorem one_sub_charFn_mul_adjoint {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    1 - charFn T z * (charFn T z).adjoint =
      (1 - ‖z‖ ^ 2) •
        (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * Ring.inverse (1 - star z • T) *
          defectOp T.adjoint) := by
  have h := one_sub_adjoint_mul_charFn (T := T.adjoint) (z := star z) (by simpa using hz)
    (by simpa using hT)
  have hchar : (charFn T.adjoint (star z)).adjoint = charFn T z := by
    rw [charFn, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_neg, star_mul, star_mul,
      star_smul, star_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint]
    simp only [ContinuousLinearMap.adjoint_adjoint, defectOp_adjoint_eq]
    rw [ring_inverse_one_sub_adjoint_eq hT hz]
    simp only [charFn, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← hchar, ContinuousLinearMap.adjoint_adjoint]; simpa using h

/-- Exact defect-characteristic norm relation:
`(1 - ‖z‖^2) • ((-e^{i φ} Θ_T(z) D_T)* (-e^{i φ} Θ_T(z) D_T)) =`
`(T* - star z 1)(1 - B B*)(T - z 1)`. -/
theorem charFn_mul_defectOp_norm_identity (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) :
    let B := su11Moebius (su11RotDisc φ z hz) T
    let M := -(Complex.exp (φ * Complex.I) • (charFn T z * defectOp T))
    (1 - ‖z‖ ^ 2) • (M.adjoint * M) =
      (T.adjoint - star z • 1) * (1 - B * B.adjoint) * (T - z • 1) := by
  intro B M
  have hM : M = Complex.exp (φ * Complex.I) •
      (defectOp T.adjoint * Ring.inverse (1 - z • T.adjoint) * (T - z • 1)) := by
    rw [show M = -(Complex.exp (φ * Complex.I) • (charFn T z * defectOp T)) from rfl,
      (charFn_mul_defectOp φ hz hT).1, smul_neg, neg_neg]
  have hMadj : M.adjoint = Complex.exp (-(φ * Complex.I)) •
      ((T.adjoint - star z • 1) * Ring.inverse (1 - star z • T) * defectOp T.adjoint) := by
    rw [hM, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_mul, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ring_inverse_one_sub_adjoint_eq' hT hz,
      defectOp_adjoint_eq]
    rw [← ContinuousLinearMap.star_eq_adjoint (T - z • 1)]
    simp only [star_sub, star_smul, star_one, ← ContinuousLinearMap.star_eq_adjoint,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, mul_assoc]
  rw [hMadj, hM, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_smul, one_sub_su11Moebius_mul_adjoint φ hz hT]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- At `z = 0`, left multiplication by `D_{T*}` on the rotated contraction recovers
`-e^{i φ} Θ_T(0) D_T` verbatim. -/
theorem defectOp_adjoint_mul_su11Moebius_zero (φ : ℝ) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T.adjoint * su11Moebius (su11RotDisc φ 0 (by norm_num)) T =
      -(Complex.exp (φ * Complex.I) • (charFn T 0 * defectOp T)) := by
  simpa using (charFn_mul_defectOp φ (z := 0) (by norm_num) hT).2

/-- **Example 18 (`covariantTransform` form at `z = 0`)**: evaluating `covariantTransform`
generated by `S ↦ D_{T*} * S.1` on `su11ContractionPermHom H` at `(su11Rot φ)⁻¹` recovers
`-e^{i φ} Θ_T(0) D_T`. -/
theorem covariantTransform_su11Rot_defectOp (φ : ℝ) (T : StrictContraction H) :
    covariantTransform (su11ContractionPermHom H) (fun S ↦ defectOp T.1.adjoint * S.1) T
        (su11Rot φ)⁻¹ =
      -(Complex.exp (φ * Complex.I) • (charFn T.1 0 * defectOp T.1)) := by
  have hdisc : su11Disc 0 (by norm_num) = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su11Disc, SU11.mk']
  have hrot : su11Rot φ = su11RotDisc φ 0 (by norm_num) := by
    rw [su11RotDisc, hdisc, mul_one]
  rw [hrot, covariantTransform_su11Contraction_inv]
  exact defectOp_adjoint_mul_su11Moebius_zero φ T.2.le

/-- **Example 18 (`covariantTransform` resolvent-adjusted identity for `‖z‖ < 1`)**:
general Sz.-Nagy–Foiaş identity linking `covariantTransform` on `su11ContractionPermHom H` with
the characteristic function `Θ_T(z)`. -/
theorem covariantTransform_su11RotDisc_charFn (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (T : StrictContraction H) :
    defectOp T.1.adjoint * Ring.inverse (1 - z • T.1.adjoint) *
        covariantTransform (su11ContractionPermHom H) Subtype.val T (su11RotDisc φ z hz)⁻¹ *
        (1 - star z • T.1) =
      -(Complex.exp (φ * Complex.I) • (charFn T.1 z * defectOp T.1)) := by
  simpa [covariantTransform_su11Contraction_inv] using
    (charFn_mul_defectOp φ hz T.2.le).2

/-- **Example 18 (`covariantTransform` defect-operator norm law)**: for `F(S) = D_{S*}` under
`su11ContractionPermHom H`, vector norms transform via `(1 - ‖z‖^2) ‖D_{T*} (1 - z T*)⁻¹ x‖^2`. -/
theorem norm_sq_covariantTransform_su11RotDisc_defectOp (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (T : StrictContraction H) (x : H) :
    ‖covariantTransform (su11ContractionPermHom H) (fun S ↦ defectOp S.1.adjoint) T
        (su11RotDisc φ z hz)⁻¹ x‖ ^ 2 =
      (1 - ‖z‖ ^ 2) *
        ‖defectOp T.1.adjoint (Ring.inverse (1 - z • T.1.adjoint) x)‖ ^ 2 := by
  simpa [covariantTransform_su11Contraction_inv] using
    (norm_sq_defectOp_su11Moebius φ hz T.2 x).2

end DefectAndCharFn

/-! ### Concrete Non-Normal `2 × 2` Contraction Witness -/

section NonNormalWitness

/-- Non-normal `2 × 2` strict contraction matrix `[[0, 1/2], [0, 1/5]]`. -/
noncomputable def nonNormalContractionMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else (1 / 2 : ℂ)) else (if j = 0 then 0 else (1 / 5 : ℂ))

/-- `nonNormalContractionMat` viewed as a bounded linear operator on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def nonNormalContraction :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nonNormalContractionMat

theorem nonNormalContraction_not_normal :
    nonNormalContraction * nonNormalContraction.adjoint ≠
      nonNormalContraction.adjoint * nonNormalContraction := by
  intro h
  have hadj : nonNormalContraction.adjoint =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nonNormalContractionMatᴴ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, nonNormalContraction, ← map_star,
      Matrix.star_eq_conjTranspose]
  have hmat : nonNormalContractionMat * nonNormalContractionMatᴴ =
      nonNormalContractionMatᴴ * nonNormalContractionMat := by
    apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (nonNormalContractionMat * nonNormalContractionMatᴴ) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (nonNormalContractionMatᴴ * nonNormalContractionMat)
    rw [map_mul, map_mul, ← hadj]; exact h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
  simp [nonNormalContractionMat, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem norm_nonNormalContraction_lt_one : ‖nonNormalContraction‖ < 1 := by
  have hbound : ‖nonNormalContraction‖ ≤ (3 / 5 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖nonNormalContraction x‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
      have hof := Matrix.ofLp_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nonNormalContractionMat x
      have hcoord0 : (nonNormalContraction x).ofLp 0 = (1 / 2 : ℂ) * x.ofLp 1 := by
        change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nonNormalContractionMat x).ofLp 0 = _
        rw [hof]; simp [Matrix.mulVec, dotProduct, nonNormalContractionMat, Fin.sum_univ_two]
      have hcoord1 : (nonNormalContraction x).ofLp 1 = (1 / 5 : ℂ) * x.ofLp 1 := by
        change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) nonNormalContractionMat x).ofLp 1 = _
        rw [hof]; simp [Matrix.mulVec, dotProduct, nonNormalContractionMat, Fin.sum_univ_two]
      have hnorm_lhs : ‖nonNormalContraction x‖ ^ 2 = ((1 / 4 : ℝ) + 1 / 25) * ‖x.ofLp 1‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hcoord0, hcoord1, norm_mul, norm_mul]
        norm_num; ring
      have hnorm_rhs : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      rw [hnorm_lhs, hnorm_rhs]
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    have hpos : 0 ≤ (3 / 5 : ℝ) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (nonNormalContraction x)]
  linarith

/-- Witness bundle verifying `SU11` Möbius invariance, defect intertwining, and Sz.-Nagy–Foiaş
identities on the non-normal `2 × 2` strict contraction `nonNormalContraction`. -/
theorem nonNormalContraction_model_witness (φ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (nonNormalContraction * nonNormalContraction.adjoint ≠
      nonNormalContraction.adjoint * nonNormalContraction) ∧
    ‖su11Moebius (su11RotDisc φ z hz) nonNormalContraction‖ < 1 ∧
    nonNormalContraction * defectOp nonNormalContraction =
      defectOp nonNormalContraction.adjoint * nonNormalContraction ∧
    1 - (charFn nonNormalContraction z).adjoint * charFn nonNormalContraction z =
      (1 - ‖z‖ ^ 2) •
        (defectOp nonNormalContraction * Ring.inverse (1 - star z • nonNormalContraction) *
          Ring.inverse (1 - z • nonNormalContraction.adjoint) * defectOp nonNormalContraction) :=
  ⟨nonNormalContraction_not_normal,
   norm_su11Moebius_lt_one (su11RotDisc φ z hz) norm_nonNormalContraction_lt_one,
   mul_defectOp_eq_defectOp_adjoint_mul norm_nonNormalContraction_lt_one.le,
   one_sub_adjoint_mul_charFn hz norm_nonNormalContraction_lt_one.le⟩

end NonNormalWitness

end Papers.arxiv_1011_3947
