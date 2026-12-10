module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Matrix
public import Papers.arxiv_1011_3947.AffineGroup

/-!
# `SO(2)`, Upper-Triangular `ax + b`, and Iwasawa Coordinates on `SL(2, ℝ)`

This module establishes the `SO(2)` rotation subgroup, the upper-triangular `ax + b` matrices,
the left-`Aff` equivariant quotient identification `SL(2, ℝ) ⧸ SO2Subgroup ≃ Aff`, and the global
Iwasawa parametrization of `SL(2, ℝ)` used in the `SL(2, ℝ)` covariant-transform examples of
Vladimir V. Kisil's paper *"Covariant Transform"* (`arXiv:1011.3947v2`).

## Main declarations

* `so2Mat`, `circleToSO2`, `SO2Subgroup`, `so2SubgroupEquivCircle`,
  `so2SubgroupHomeomorphCircle`, `so2SubgroupHomeomorphAddCircle`: the compact rotation subgroup
  `SO(2) ≤ SL(2, ℝ)` and its isomorphism with `Circle` and `AddCircle (2 * Real.pi)`.
* `sl2UpperTriangular`, `affToSL2`, `sl2Iwasawa`, `sl2ModSO2EquivAff`,
  `sl2ModSO2EquivAff_sl2UpperTriangular_smul`, `sl2IwasawaEquiv`, `sl2Iwasawa_surjective`:
  upper-triangular `ax + b` matrices in `SL(2, ℝ)`, the quotient equivalence onto `Aff` with
  left-`Aff` equivariance, and the global Iwasawa bijection.
-/

public section

noncomputable section

open Complex Set
open scoped MatrixGroups

namespace Papers.arxiv_1011_3947

/-- Rotation matrix `so2Mat θ` with rows `(cos θ, sin θ)` and `(-sin θ, cos θ)` in `SL(2, ℝ)`. -/
def so2Mat (θ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
      else (if j = 0 then -Real.sin θ else Real.cos θ),
    by
      simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        Fin.one_eq_zero_iff]
      simpa [pow_two] using Real.cos_sq_add_sin_sq θ⟩

theorem so2Mat_def (θ : ℝ) :
    (so2Mat θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
        else (if j = 0 then -Real.sin θ else Real.cos θ) := by rfl

@[simp, grind =]
theorem so2Mat_00 (θ : ℝ) : (so2Mat θ : SL(2, ℝ)) 0 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem so2Mat_01 (θ : ℝ) : (so2Mat θ : SL(2, ℝ)) 0 1 = Real.sin θ := by rfl

@[simp, grind =]
theorem so2Mat_10 (θ : ℝ) : (so2Mat θ : SL(2, ℝ)) 1 0 = -Real.sin θ := by rfl

@[simp, grind =]
theorem so2Mat_11 (θ : ℝ) : (so2Mat θ : SL(2, ℝ)) 1 1 = Real.cos θ := by rfl

@[simp]
theorem so2Mat_zero : so2Mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem so2Mat_add (θ₁ θ₂ : ℝ) : so2Mat (θ₁ + θ₂) = so2Mat θ₁ * so2Mat θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem so2Mat_inv (θ : ℝ) : (so2Mat θ)⁻¹ = so2Mat (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← so2Mat_add, add_neg_cancel, so2Mat_zero]

theorem so2Mat_periodic : Function.Periodic so2Mat (2 * Real.pi) := by
  intro θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem so2Mat_smul_I (θ : ℝ) : so2Mat θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden : ((so2Mat θ 1 0 : ℝ) : ℂ) * UpperHalfPlane.I + (so2Mat θ 1 1 : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (so2Mat θ))
      UpperHalfPlane.I
    simpa [UpperHalfPlane.denom] using this
  simp only [Algebra.algebraMap_self_apply] at hden ⊢
  rw [div_eq_iff hden]
  simp only [so2Mat_00, so2Mat_01, so2Mat_10, so2Mat_11, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_neg, UpperHalfPlane.coe_I]
  ring_nf
  simp

/-- Group homomorphism embedding `Circle` as `SO(2) ≤ SL(2, ℝ)`. -/
noncomputable def circleToSO2 : Circle →* SL(2, ℝ) where
  toFun z :=
    ⟨Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (z : ℂ).re else (z : ℂ).im)
        else (if j = 0 then -(z : ℂ).im else (z : ℂ).re),
      by
        have hnorm : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue,
          Fin.one_eq_zero_iff]
        simpa [Complex.normSq_apply, pow_two] using hnorm⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z₁ z₂ := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    change (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then ((z₁ * z₂ : Circle) : ℂ).re else ((z₁ * z₂ : Circle) : ℂ).im)
      else (if j = 0 then -((z₁ * z₂ : Circle) : ℂ).im
        else ((z₁ * z₂ : Circle) : ℂ).re)) i j =
      ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (z₁ : ℂ).re else (z₁ : ℂ).im)
        else (if j = 0 then -(z₁ : ℂ).im else (z₁ : ℂ).re)) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (z₂ : ℂ).re else (z₂ : ℂ).im)
        else (if j = 0 then -(z₂ : ℂ).im else (z₂ : ℂ).re))) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring

@[simp, grind =]
theorem circleToSO2_apply (z : Circle) (i j : Fin 2) :
    circleToSO2 z i j =
      if i = 0 then (if j = 0 then (z : ℂ).re else (z : ℂ).im)
      else (if j = 0 then -(z : ℂ).im else (z : ℂ).re) := by rfl

@[simp]
theorem circleToSO2_exp (θ : ℝ) : circleToSO2 (Circle.exp θ) = so2Mat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem continuous_circleToSO2 : Continuous circleToSO2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j ↦ ?_
  have hc : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
  fin_cases i <;> fin_cases j
  · change Continuous (fun z : Circle ↦ (z : ℂ).re); fun_prop
  · change Continuous (fun z : Circle ↦ (z : ℂ).im); fun_prop
  · change Continuous (fun z : Circle ↦ -(z : ℂ).im); fun_prop
  · change Continuous (fun z : Circle ↦ (z : ℂ).re); fun_prop

theorem injective_circleToSO2 : Function.Injective circleToSO2 := by
  intro z₁ z₂ h
  ext1
  apply Complex.ext
  · simpa using congrArg (fun g : SL(2, ℝ) ↦ g 0 0) h
  · simpa using congrArg (fun g : SL(2, ℝ) ↦ g 0 1) h

/-- The maximal compact subgroup `SO(2) ≤ SL(2, ℝ)`. -/
noncomputable def SO2Subgroup : Subgroup SL(2, ℝ) := circleToSO2.range

theorem mem_SO2Subgroup_iff {g : SL(2, ℝ)} :
    g ∈ SO2Subgroup ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · rintro ⟨h00, h01⟩
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.det_coe
      rwa [Matrix.det_fin_two] at h
    have hnormSq : Complex.normSq ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I) = 1 := by
      have hsq : g 0 0 ^ 2 + g 0 1 ^ 2 = 1 := by
        rw [h00, h01] at hdet ⊢
        linarith
      simpa [Complex.normSq_apply, pow_two] using hsq
    have hz : ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I) ∈ Submonoid.unitSphere ℂ := by
      change ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, hnormSq, Real.sqrt_one]
    refine ⟨⟨(g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I, hz⟩, ?_⟩
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j
    · change ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I).re = g 0 0; simp
    · change ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I).im = g 0 1; simp
    · change -((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I).im = g 1 0; simp [h01]
    · change ((g 0 0 : ℂ) + (g 0 1 : ℂ) * Complex.I).re = g 1 1; simp [h00]

theorem mem_SO2Subgroup_iff_exists {g : SL(2, ℝ)} :
    g ∈ SO2Subgroup ↔ ∃ θ : ℝ, g = so2Mat θ := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg z, ?_⟩
    rw [← circleToSO2_exp, Circle.exp_arg]
  · rintro ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, circleToSO2_exp θ⟩

@[simp]
theorem so2Mat_mem_SO2Subgroup (θ : ℝ) : so2Mat θ ∈ SO2Subgroup :=
  mem_SO2Subgroup_iff_exists.mpr ⟨θ, rfl⟩

theorem mem_SO2Subgroup_iff_smul_I {g : SL(2, ℝ)} :
    g ∈ SO2Subgroup ↔ g • UpperHalfPlane.I = UpperHalfPlane.I := by
  constructor
  · intro hg
    obtain ⟨θ, rfl⟩ := mem_SO2Subgroup_iff_exists.mp hg
    exact so2Mat_smul_I θ
  · intro hsmul
    have hcoe : ((g 0 0 : ℂ) * Complex.I + g 0 1) / ((g 1 0 : ℂ) * Complex.I + g 1 1) =
        Complex.I := by
      simpa [UpperHalfPlane.coe_specialLinearGroup_apply] using
        congrArg UpperHalfPlane.coe hsmul
    have hden : (g 1 0 : ℂ) * Complex.I + g 1 1 ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) UpperHalfPlane.I
      simpa [UpperHalfPlane.denom] using this
    rw [div_eq_iff hden] at hcoe
    have hre := congrArg Complex.re hcoe
    have him := congrArg Complex.im hcoe
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
      Complex.mul_im, add_zero] at hre him
    exact mem_SO2Subgroup_iff.mpr ⟨by linarith, by linarith⟩

theorem isCompact_SO2Subgroup : IsCompact (SO2Subgroup : Set SL(2, ℝ)) := by
  have hrange : (SO2Subgroup : Set SL(2, ℝ)) = Set.range circleToSO2 := by rfl
  rw [hrange]
  exact isCompact_range continuous_circleToSO2

theorem isClosed_SO2Subgroup : IsClosed (SO2Subgroup : Set SL(2, ℝ)) :=
  isCompact_SO2Subgroup.isClosed

/-- Group isomorphism `SO2Subgroup ≃* Circle`. -/
noncomputable def so2SubgroupEquivCircle : SO2Subgroup ≃* Circle where
  toFun g :=
    ⟨(g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I, by
      obtain ⟨h00, h01⟩ := mem_SO2Subgroup_iff.mp g.2
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have h := g.1.det_coe
        rwa [Matrix.det_fin_two] at h
      have hsq : g.1 0 0 ^ 2 + g.1 0 1 ^ 2 = 1 := by
        calc
          g.1 0 0 ^ 2 + g.1 0 1 ^ 2 = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := by
            rw [h00, h01]
            ring
          _ = 1 := hdet
      change ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def]
      have hnormSq : Complex.normSq ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I) = 1 := by
        simpa [Complex.normSq_apply, pow_two] using hsq
      rw [hnormSq, Real.sqrt_one]⟩
  invFun z := ⟨circleToSO2 z, ⟨z, rfl⟩⟩
  left_inv g := by
    obtain ⟨h00, h01⟩ := mem_SO2Subgroup_iff.mp g.2
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j
    · change ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I).re = g.1 0 0; simp
    · change ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I).im = g.1 0 1; simp
    · change -((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I).im = g.1 1 0; simp [h01]
    · change ((g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I).re = g.1 1 1; simp [h00]
  right_inv z := by
    ext1
    simp [Complex.re_add_im]
  map_mul' g₁ g₂ := by
    ext1
    change (((g₁ * g₂ : SO2Subgroup).1 0 0 : ℂ) +
        ((g₁ * g₂ : SO2Subgroup).1 0 1 : ℂ) * Complex.I) =
      ((g₁.1 0 0 : ℂ) + (g₁.1 0 1 : ℂ) * Complex.I) *
        ((g₂.1 0 0 : ℂ) + (g₂.1 0 1 : ℂ) * Complex.I)
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    obtain ⟨h00₁, h01₁⟩ := mem_SO2Subgroup_iff.mp g₁.2
    obtain ⟨h00₂, h01₂⟩ := mem_SO2Subgroup_iff.mp g₂.2
    have h10₂ : g₂.1 1 0 = -g₂.1 0 1 := by linarith
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, h10₂]
      ring
    · simp [Complex.mul_re, Complex.mul_im, ← h00₂]

@[simp, grind =]
theorem so2SubgroupEquivCircle_coe (g : SO2Subgroup) :
    (so2SubgroupEquivCircle g : ℂ) = (g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem so2SubgroupEquivCircle_symm_coe (z : Circle) :
    (so2SubgroupEquivCircle.symm z : SL(2, ℝ)) = circleToSO2 z := by rfl

@[simp, grind =]
theorem so2SubgroupEquivCircle_so2Mat (θ : ℝ) :
    so2SubgroupEquivCircle ⟨so2Mat θ, so2Mat_mem_SO2Subgroup θ⟩ = Circle.exp θ := by
  ext1
  simp [Circle.coe_exp, Complex.exp_mul_I]

/-- Homeomorphism `SO2Subgroup ≃ₜ Circle`. -/
noncomputable def so2SubgroupHomeomorphCircle : SO2Subgroup ≃ₜ Circle where
  toEquiv := so2SubgroupEquivCircle.toEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun g : SO2Subgroup ↦ (g.1 0 0 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_apply 0).comp (Matrix.SpecialLinearGroup.continuous_apply _
          continuous_subtype_val 0))
    have him : Continuous (fun g : SO2Subgroup ↦ (g.1 0 1 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_apply 1).comp (Matrix.SpecialLinearGroup.continuous_apply _
          continuous_subtype_val 0))
    change Continuous (fun g : SO2Subgroup ↦ (g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I)
    exact hre.add (him.mul continuous_const)
  continuous_invFun := by
    change Continuous (fun z : Circle ↦ (⟨circleToSO2 z, ⟨z, rfl⟩⟩ : SO2Subgroup))
    exact continuous_circleToSO2.subtype_mk _

/-- Homeomorphism `SO2Subgroup ≃ₜ AddCircle (2 * Real.pi)`. -/
noncomputable def so2SubgroupHomeomorphAddCircle : SO2Subgroup ≃ₜ AddCircle (2 * Real.pi) :=
  so2SubgroupHomeomorphCircle.trans AddCircle.homeomorphCircle'.symm

/-- Upper-triangular `ax + b` matrix in `SL(2, ℝ)` for `a > 0` and `b : ℝ`. -/
def sl2UpperTriangular (a b : ℝ) (ha : 0 < a) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.sqrt a else b / Real.sqrt a)
      else (if j = 0 then 0 else (Real.sqrt a)⁻¹),
    by
      simp [Matrix.det_fin_two, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha)]⟩

theorem sl2UpperTriangular_def (a b : ℝ) (ha : 0 < a) :
    (sl2UpperTriangular a b ha : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.sqrt a else b / Real.sqrt a)
        else (if j = 0 then 0 else (Real.sqrt a)⁻¹) := by rfl

@[simp, grind =]
theorem sl2UpperTriangular_00 (a b : ℝ) (ha : 0 < a) :
    sl2UpperTriangular a b ha 0 0 = Real.sqrt a := by rfl

@[simp, grind =]
theorem sl2UpperTriangular_01 (a b : ℝ) (ha : 0 < a) :
    sl2UpperTriangular a b ha 0 1 = b / Real.sqrt a := by rfl

@[simp, grind =]
theorem sl2UpperTriangular_10 (a b : ℝ) (ha : 0 < a) :
    sl2UpperTriangular a b ha 1 0 = 0 := by rfl

@[simp, grind =]
theorem sl2UpperTriangular_11 (a b : ℝ) (ha : 0 < a) :
    sl2UpperTriangular a b ha 1 1 = (Real.sqrt a)⁻¹ := by rfl

@[simp]
theorem sl2UpperTriangular_one : sl2UpperTriangular 1 0 zero_lt_one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sl2UpperTriangular_mul {a₁ a₂ : ℝ} (b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    sl2UpperTriangular a₁ b₁ ha₁ * sl2UpperTriangular a₂ b₂ ha₂ =
      sl2UpperTriangular (a₁ * a₂) (a₁ * b₂ + b₁) (mul_pos ha₁ ha₂) := by
  have hs₁ : Real.sqrt a₁ ≠ 0 := Real.sqrt_ne_zero'.mpr ha₁
  have hs₂ : Real.sqrt a₂ ≠ 0 := Real.sqrt_ne_zero'.mpr ha₂
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul ha₁.le]
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change sl2UpperTriangular a₁ b₁ ha₁ 0 0 * sl2UpperTriangular a₂ b₂ ha₂ 0 1 +
        sl2UpperTriangular a₁ b₁ ha₁ 0 1 * sl2UpperTriangular a₂ b₂ ha₂ 1 1 =
      sl2UpperTriangular (a₁ * a₂) (a₁ * b₂ + b₁) (mul_pos ha₁ ha₂) 0 1
    simp only [sl2UpperTriangular_00, sl2UpperTriangular_01, sl2UpperTriangular_11,
      Real.sqrt_mul ha₁.le]
    field_simp [hs₁, hs₂]
    rw [Real.sq_sqrt ha₁.le]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul ha₁.le, mul_comm]

@[simp]
theorem sl2UpperTriangular_inv (a b : ℝ) (ha : 0 < a) :
    (sl2UpperTriangular a b ha)⁻¹ = sl2UpperTriangular a⁻¹ (-b / a) (inv_pos.mpr ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [sl2UpperTriangular_mul]
  convert sl2UpperTriangular_one using 2
  · exact mul_inv_cancel₀ ha.ne'
  · field_simp [ha.ne']
    ring

theorem toSL2R_eq_sl2UpperTriangular (z : UpperHalfPlane) :
    z.toSL2R = sl2UpperTriangular z.im z.re z.im_pos := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UpperHalfPlane.coe_toSL2R]

@[simp]
theorem sl2UpperTriangular_smul_I (a b : ℝ) (ha : 0 < a) :
    sl2UpperTriangular a b ha • UpperHalfPlane.I = UpperHalfPlane.mk (b + a * Complex.I)
      (by simpa using ha) := by
  rw [← UpperHalfPlane.coe_inj, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = a := by
    norm_cast
    exact Real.mul_self_sqrt ha.le
  simp only [Algebra.algebraMap_self_apply, sl2UpperTriangular_00, sl2UpperTriangular_01,
    sl2UpperTriangular_10, sl2UpperTriangular_11, UpperHalfPlane.coe_I, Complex.ofReal_zero,
    zero_mul, zero_add, Complex.ofReal_inv, Complex.ofReal_div]
  rw [div_eq_mul_inv, inv_inv, add_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs),
    mul_assoc, mul_comm Complex.I _, ← mul_assoc, hsq, add_comm]

/-- Iwasawa coordinate map `(a, b, θ) ↦ sl2UpperTriangular a b ha * so2Mat θ` into `SL(2, ℝ)`. -/
def sl2Iwasawa (a b θ : ℝ) (ha : 0 < a) : SL(2, ℝ) :=
  sl2UpperTriangular a b ha * so2Mat θ

theorem sl2Iwasawa_def (a b θ : ℝ) (ha : 0 < a) :
    sl2Iwasawa a b θ ha = sl2UpperTriangular a b ha * so2Mat θ := by rfl

@[simp, grind =]
theorem sl2Iwasawa_apply (a b θ : ℝ) (ha : 0 < a) :
    sl2Iwasawa a b θ ha = sl2UpperTriangular a b ha * so2Mat θ := by rfl

theorem sl2Iwasawa_smul_I (a b θ : ℝ) (ha : 0 < a) :
    sl2Iwasawa a b θ ha • UpperHalfPlane.I =
      UpperHalfPlane.mk (b + a * Complex.I) (by simpa using ha) := by
  rw [sl2Iwasawa_apply, mul_smul, so2Mat_smul_I, sl2UpperTriangular_smul_I]

/-- Group homomorphism embedding `Aff` into `SL(2, ℝ)` as upper-triangular `ax + b` matrices. -/
@[expose] noncomputable def affToSL2 : Aff →* SL(2, ℝ) where
  toFun g := sl2UpperTriangular g.a g.b g.a_pos
  map_one' := sl2UpperTriangular_one
  map_mul' g₁ g₂ := (sl2UpperTriangular_mul g₁.b g₂.b g₁.a_pos g₂.a_pos).symm

theorem affToSL2_def :
    (affToSL2 : Aff → SL(2, ℝ)) = fun g ↦ sl2UpperTriangular g.a g.b g.a_pos := by rfl

@[simp, grind =]
theorem affToSL2_apply (g : Aff) : affToSL2 g = sl2UpperTriangular g.a g.b g.a_pos := by rfl

/-- `affToSL2` is injective. -/
theorem affToSL2_injective : Function.Injective affToSL2 := by
  intro g₁ g₂ h
  have hI : affToSL2 g₁ • UpperHalfPlane.I = affToSL2 g₂ • UpperHalfPlane.I := by rw [h]
  simp only [affToSL2_apply, sl2UpperTriangular_smul_I, ← UpperHalfPlane.coe_inj] at hI
  exact Aff.ext_ab (by simpa using congrArg Complex.im hI) (by simpa using congrArg Complex.re hI)

/-- The Möbius action of `affToSL2 g` on `UpperHalfPlane` agrees with `g • z`. -/
theorem affToSL2_smul_upperHalfPlane (g : Aff) (z : UpperHalfPlane) :
    affToSL2 g • z = g • z := by
  rw [← UpperHalfPlane.coe_inj, Aff.coe_smul_upperHalfPlane,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : Real.sqrt g.a ≠ 0 := Real.sqrt_ne_zero'.mpr g.a_pos
  have hsq : (Real.sqrt g.a : ℂ) * (Real.sqrt g.a : ℂ) = g.a := by
    norm_cast
    exact Real.mul_self_sqrt g.a_pos.le
  simp only [Algebra.algebraMap_self_apply, affToSL2_apply, sl2UpperTriangular_00,
    sl2UpperTriangular_01, sl2UpperTriangular_10, sl2UpperTriangular_11, Complex.ofReal_zero,
    zero_mul, zero_add, Complex.ofReal_inv, Complex.ofReal_div]
  rw [div_eq_mul_inv, inv_inv, add_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs),
    mul_comm _ (Real.sqrt g.a : ℂ), ← mul_assoc, hsq]

/-- Quotient equivalence `SL(2, ℝ) ⧸ SO2Subgroup ≃ Aff` identifying the homogeneous space
`SL(2, ℝ) / SO(2)` with the `ax + b` affine group via Iwasawa upper-triangular representatives. -/
noncomputable def sl2ModSO2EquivAff : SL(2, ℝ) ⧸ SO2Subgroup ≃ Aff where
  toFun := Quotient.lift
    (fun g ↦ Aff.mkPair (g • UpperHalfPlane.I).im (g • UpperHalfPlane.I).re
      (g • UpperHalfPlane.I).im_pos)
    (fun g₁ g₂ h ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ SO2Subgroup := QuotientGroup.leftRel_apply.mp h
      have hI : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I :=
        mem_SO2Subgroup_iff_smul_I.mp hmem
      have hsmul : g₁ • UpperHalfPlane.I = g₂ • UpperHalfPlane.I := by
        calc
          g₁ • UpperHalfPlane.I = g₁ • ((g₁⁻¹ * g₂) • UpperHalfPlane.I) := by rw [hI]
          _ = g₂ • UpperHalfPlane.I := by rw [← mul_smul, mul_inv_cancel_left]
      simp [hsmul])
  invFun q := QuotientGroup.mk (sl2UpperTriangular q.a q.b q.a_pos)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk (sl2UpperTriangular (g • UpperHalfPlane.I).im
        (g • UpperHalfPlane.I).re (g • UpperHalfPlane.I).im_pos) = QuotientGroup.mk g
      rw [QuotientGroup.eq, mem_SO2Subgroup_iff_smul_I,
        ← toSL2R_eq_sl2UpperTriangular (g • UpperHalfPlane.I), mul_smul, inv_smul_eq_iff,
        UpperHalfPlane.toSL2R_smul_I]
  right_inv q := by
    apply Aff.ext_ab <;> simp

@[simp, grind =]
theorem sl2ModSO2EquivAff_apply_mk (g : SL(2, ℝ)) :
    sl2ModSO2EquivAff (QuotientGroup.mk g) =
      Aff.mkPair (g • UpperHalfPlane.I).im (g • UpperHalfPlane.I).re
        (g • UpperHalfPlane.I).im_pos := by rfl

@[simp, grind =]
theorem sl2ModSO2EquivAff_symm_apply (q : Aff) :
    sl2ModSO2EquivAff.symm q = QuotientGroup.mk (sl2UpperTriangular q.a q.b q.a_pos) := by rfl

/-- Evaluating `sl2ModSO2EquivAff` on the upper-triangular coset of `q : Aff` recovers `q`. -/
theorem sl2ModSO2EquivAff_sl2UpperTriangular (q : Aff) :
    sl2ModSO2EquivAff ((sl2UpperTriangular q.a q.b q.a_pos : SL(2, ℝ)) : SL(2, ℝ) ⧸ SO2Subgroup) =
      q :=
  sl2ModSO2EquivAff.apply_symm_apply q

/-- Evaluating `sl2ModSO2EquivAff` on the coset of `sl2UpperTriangular a b ha` gives
`Aff.mkPair a b ha`. -/
theorem sl2ModSO2EquivAff_mk_sl2UpperTriangular (a b : ℝ) (ha : 0 < a) :
    sl2ModSO2EquivAff ((sl2UpperTriangular a b ha : SL(2, ℝ)) : SL(2, ℝ) ⧸ SO2Subgroup) =
      Aff.mkPair a b ha := by
  apply Aff.ext_ab <;> simp

/-- Evaluating `sl2ModSO2EquivAff` on the coset of `sl2Iwasawa a b θ ha` gives
`Aff.mkPair a b ha`. -/
theorem sl2ModSO2EquivAff_mk_sl2Iwasawa (a b θ : ℝ) (ha : 0 < a) :
    sl2ModSO2EquivAff ((sl2Iwasawa a b θ ha : SL(2, ℝ)) : SL(2, ℝ) ⧸ SO2Subgroup) =
      Aff.mkPair a b ha := by
  apply Aff.ext_ab <;> simp

/-- Left-`Aff` equivariance of `sl2ModSO2EquivAff`: left coset multiplication by
`sl2UpperTriangular a₀ b₀ ha₀` corresponds to left multiplication in `Aff` by
`Aff.mkPair a₀ b₀ ha₀`. -/
theorem sl2ModSO2EquivAff_sl2UpperTriangular_smul (a₀ b₀ : ℝ) (ha₀ : 0 < a₀)
    (q : SL(2, ℝ) ⧸ SO2Subgroup) :
    sl2ModSO2EquivAff (sl2UpperTriangular a₀ b₀ ha₀ • q) =
      Aff.mkPair a₀ b₀ ha₀ * sl2ModSO2EquivAff q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hsmul : sl2UpperTriangular a₀ b₀ ha₀ • (QuotientGroup.mk g : SL(2, ℝ) ⧸ SO2Subgroup) =
      QuotientGroup.mk (sl2UpperTriangular a₀ b₀ ha₀ * g) := by rfl
  have hz : (sl2UpperTriangular a₀ b₀ ha₀ * g) • UpperHalfPlane.I =
      Aff.mkPair a₀ b₀ ha₀ • (g • UpperHalfPlane.I) := by
    rw [mul_smul, ← affToSL2_smul_upperHalfPlane]
    rfl
  rw [hsmul, sl2ModSO2EquivAff_apply_mk, sl2ModSO2EquivAff_apply_mk, hz]
  apply Aff.ext_ab <;>
    simp [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_re]

/-- Left-`Aff` equivariance of `sl2ModSO2EquivAff` along `affToSL2`. -/
theorem sl2ModSO2EquivAff_affToSL2_smul (g₀ : Aff) (q : SL(2, ℝ) ⧸ SO2Subgroup) :
    sl2ModSO2EquivAff (affToSL2 g₀ • q) = g₀ * sl2ModSO2EquivAff q := by
  have hg₀ : Aff.mkPair g₀.a g₀.b g₀.a_pos = g₀ := Aff.ext_ab rfl rfl
  simpa [affToSL2_apply, hg₀] using sl2ModSO2EquivAff_sl2UpperTriangular_smul g₀.a g₀.b g₀.a_pos q

/-- Inverse equivariance of `sl2ModSO2EquivAff.symm` with respect to multiplication in `Aff`. -/
theorem sl2ModSO2EquivAff_symm_mul (g₁ g₂ : Aff) :
    sl2ModSO2EquivAff.symm (g₁ * g₂) = affToSL2 g₁ • sl2ModSO2EquivAff.symm g₂ := by
  apply sl2ModSO2EquivAff.injective
  rw [sl2ModSO2EquivAff.apply_symm_apply, sl2ModSO2EquivAff_affToSL2_smul,
    sl2ModSO2EquivAff.apply_symm_apply]

/-- Global Iwasawa bijection from `{(a, b, θ) | a > 0, θ ∈ (-π, π]}` onto `SL(2, ℝ)`. -/
noncomputable def sl2IwasawaEquiv :
    { p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.2.2 ∈ Set.Ioc (-Real.pi) Real.pi } ≃ SL(2, ℝ) where
  toFun p := sl2Iwasawa p.1.1 p.1.2.1 p.1.2.2 p.2.1
  invFun g :=
    let z := g • UpperHalfPlane.I
    let k := (sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g
    have hk : k ∈ SO2Subgroup := by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular,
        inv_smul_eq_iff, UpperHalfPlane.toSL2R_smul_I]
    let θ := Complex.arg (so2SubgroupEquivCircle ⟨k, hk⟩ : ℂ)
    ⟨(z.im, z.re, θ), z.im_pos, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  left_inv p := by
    rcases p with ⟨⟨a, b, θ⟩, ha, hθ⟩
    have hz : sl2Iwasawa a b θ ha • UpperHalfPlane.I =
        UpperHalfPlane.mk (b + a * Complex.I) (by simpa using ha) := sl2Iwasawa_smul_I a b θ ha
    have him : (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im = a := by rw [hz]; simp
    have hre : (sl2Iwasawa a b θ ha • UpperHalfPlane.I).re = b := by rw [hz]; simp
    have hk_val : (sl2UpperTriangular (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im
        (sl2Iwasawa a b θ ha • UpperHalfPlane.I).re
        (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im_pos)⁻¹ * sl2Iwasawa a b θ ha = so2Mat θ := by
      simp_rw [him, hre, sl2Iwasawa_apply, inv_mul_cancel_left]
    have harg : Complex.arg (so2SubgroupEquivCircle
        ⟨(sl2UpperTriangular (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im
          (sl2Iwasawa a b θ ha • UpperHalfPlane.I).re
          (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im_pos)⁻¹ * sl2Iwasawa a b θ ha,
          by rw [hk_val]; exact so2Mat_mem_SO2Subgroup θ⟩ : ℂ) = θ := by
      have hsub : (⟨(sl2UpperTriangular (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im
          (sl2Iwasawa a b θ ha • UpperHalfPlane.I).re
          (sl2Iwasawa a b θ ha • UpperHalfPlane.I).im_pos)⁻¹ * sl2Iwasawa a b θ ha,
          by rw [hk_val]; exact so2Mat_mem_SO2Subgroup θ⟩ : SO2Subgroup) =
          ⟨so2Mat θ, so2Mat_mem_SO2Subgroup θ⟩ := Subtype.ext hk_val
      rw [hsub, so2SubgroupEquivCircle_so2Mat, Circle.arg_exp hθ.1 hθ.2]
    exact Subtype.ext (Prod.ext him (Prod.ext hre harg))
  right_inv g := by
    dsimp only
    let z := g • UpperHalfPlane.I
    let k := (sl2UpperTriangular z.im z.re z.im_pos)⁻¹ * g
    have hk : k ∈ SO2Subgroup := by
      rw [mem_SO2Subgroup_iff_smul_I, mul_smul, ← toSL2R_eq_sl2UpperTriangular,
        inv_smul_eq_iff, UpperHalfPlane.toSL2R_smul_I]
    have hso2 : so2Mat (Complex.arg (so2SubgroupEquivCircle ⟨k, hk⟩ : ℂ)) = k := by
      rw [← circleToSO2_exp, Circle.exp_arg, ← so2SubgroupEquivCircle_symm_coe,
        MulEquiv.symm_apply_apply]
    rw [sl2Iwasawa_apply, hso2, mul_inv_cancel_left]

@[simp, grind =]
theorem sl2IwasawaEquiv_apply
    (p : { p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.2.2 ∈ Set.Ioc (-Real.pi) Real.pi }) :
    sl2IwasawaEquiv p = sl2Iwasawa p.1.1 p.1.2.1 p.1.2.2 p.2.1 := by rfl

/-- Every matrix in `SL(2, ℝ)` admits an Iwasawa decomposition `sl2Iwasawa a b θ ha` with `a > 0`
and `θ ∈ (-π, π]`. -/
theorem sl2Iwasawa_surjective (g : SL(2, ℝ)) :
    ∃ (a b θ : ℝ) (ha : 0 < a), θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ sl2Iwasawa a b θ ha = g := by
  obtain ⟨⟨⟨a, b, θ⟩, ha, hθ⟩, hg⟩ := sl2IwasawaEquiv.surjective g
  exact ⟨a, b, θ, ha, hθ, hg⟩

end Papers.arxiv_1011_3947
