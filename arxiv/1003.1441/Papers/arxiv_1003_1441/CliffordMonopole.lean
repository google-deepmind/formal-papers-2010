module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouxin Chen, Long Pei, "Existence and
   uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory",
   arXiv:1003.1441 (v1), https://arxiv.org/abs/1003.1441. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Subalgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Oriented
public import TauCeti.Topology.Algebra.CliffordAlgebra.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic

/-!
# Five-Dimensional Clifford-Algebraic Gauge Theory and Hedgehog Ansatz

This module formalizes the five-dimensional Euclidean Clifford algebra, the $\mathfrak{so}(5)$
gauge subalgebra, the normed algebra structure for Fréchet differentiation, and the hedgehog
ansatz from Section 2 of Chen and Pei (*Existence and uniqueness of generalized monopoles in
six-dimensional non-Abelian gauge theory*, `arXiv:1003.1441v1`), using only standard Lean axioms:

1. **Euclidean Clifford algebra $\mathrm{Cl}_5$ and $\mathfrak{so}(5)$**: positive-definite
   `euclidQ5`, `Cl5`, `so5`, orthonormal basis `stdBasis5`, `stdOrientation5`, volume element
   `vol5`, scalar trace `cliffordScalarPart`, chiral spinor trace `chiralTrace`, and $S^4$ area
   `roundSphereVolume_four`.
2. **Normed algebra structure on $\mathrm{Cl}_5$**: induced matrix-representation `MetricSpace`,
   `NormedRing`, and `NormedAlgebra ℝ Cl5` instances compatible with the module topology.
3. **Hedgehog ansatz and field strengths**: radial Clifford unit `hedgehogUnit`, 1-forms `drForm`
   and `deForm`, Higgs field `hedgehogHiggs`, $\mathfrak{so}(5)$ connection `hedgehogConn`,
   covariant derivative `covDerivHiggs`, curvature `curvatureForm`, $O(5)$-equivariance lemmas,
   and adapted radial orthonormal frame helpers.

## Main declarations

- `Papers.«arxiv-1003.1441».E5`, `euclidQ5`, `Cl5`, `so5`, `stdBasis5`, `stdOrientation5`, `vol5`,
  `cliffordScalarPart`, `chiralTrace`, `roundSphereVolume_four`.
- `cliffordScalarPart_reverse`, `cliffordScalarPart_reverse_mul_self_nonneg`,
  `cliffordScalarPart_reverse_mul_self_eq_zero_iff`.
- `hedgehogUnit`, `drForm`, `deForm`, `hedgehogHiggs`, `hedgehogConn`, `covDerivHiggs`,
  `covDerivHiggs_eq`, `curvatureForm`, `curvatureForm_eq`, `hedgehogHiggs_equivariant`,
  `hedgehogConn_equivariant`.
- `exists_oriented_orthonormalBasis_zero_eq`, `drForm_basis_zero`, `drForm_basis_ne`,
  `deForm_basis_zero`, `deForm_basis_ne`, `ι_mul_ι_comm_of_ortho`.

## Source correspondence

- `main.tex:212-237`: `E5`, `euclidQ5`, `Cl5`, `so5`, `stdBasis5`, `stdOrientation5`, `vol5`,
  `cliffordScalarPart`, `chiralTrace`, `roundSphereVolume_four`.
- `main.tex:302-318` (`(2.9)`–`(2.10)`): `hedgehogUnit`, `drForm`, `deForm`, `hedgehogHiggs`,
  `hedgehogConn`, `covDerivHiggs`, `covDerivHiggs_eq`, `curvatureForm`, `curvatureForm_eq`,
  `hedgehogHiggs_equivariant`, `hedgehogConn_equivariant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1003_1441

open Topology
open scoped Matrix.Norms.Operator RealInnerProductSpace

/-! ### 1. Five-Dimensional Euclidean Clifford Algebra `Cl5`, `so5`, and `vol5` -/

/-- Five-dimensional Euclidean space. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)
scoped instance instFactFinrankE5 : Fact (Module.finrank ℝ E5 = 5) := ⟨finrank_euclideanSpace_fin⟩

/-- Positive-definite Euclidean quadratic form on `E5`. -/
noncomputable def euclidQ5 : QuadraticForm ℝ E5 := LinearMap.BilinMap.toQuadraticMap (innerₗ E5)
lemma euclidQ5_def : euclidQ5 = LinearMap.BilinMap.toQuadraticMap (innerₗ E5) := by rfl
@[simp, grind =] lemma euclidQ5_apply (x : E5) : euclidQ5 x = ‖x‖ ^ 2 := by
  rw [euclidQ5_def]; simp [LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply]

lemma euclidQ5_polar (x y : E5) : QuadraticMap.polar euclidQ5 x y = 2 * ⟪x, y⟫ := by
  simp only [QuadraticMap.polar, euclidQ5_apply, norm_add_sq_real]; ring

lemma euclidQ5_associated (x y : E5) : QuadraticMap.associated euclidQ5 x y = ⟪x, y⟫ := by
  have h : QuadraticMap.associated euclidQ5 = innerₗ E5 := by
    rw [euclidQ5_def]
    exact QuadraticMap.associated_left_inverse ℝ fun u v ↦ real_inner_comm v u
  rw [h, innerₗ_apply_apply]

lemma euclidQ5_isOrtho_iff {x y : E5} : euclidQ5.IsOrtho x y ↔ ⟪x, y⟫ = 0 := by
  rw [QuadraticMap.isOrtho_def]; simp only [euclidQ5_apply, norm_add_sq_real]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma euclidQ5_isOrthoᵢ_of_orthonormalBasis (b : OrthonormalBasis (Fin 5) ℝ E5) :
    (QuadraticMap.associated euclidQ5).IsOrthoᵢ b.toBasis := fun _ _ hij ↦ by
  change QuadraticMap.associated euclidQ5 (b.toBasis _) (b.toBasis _) = 0
  rw [OrthonormalBasis.coe_toBasis, euclidQ5_associated]; exact b.orthonormal.2 hij

/-- Clifford algebra of five-dimensional Euclidean space with positive-definite metric. -/
abbrev Cl5 := CliffordAlgebra euclidQ5
/-- Associative Lie ring instance on `Cl5`. -/
noncomputable scoped instance instLieRingCl5 : LieRing Cl5 := LieRing.ofAssociativeRing
/-- Associative Lie algebra instance on `Cl5`. -/
noncomputable scoped instance instLieAlgebraCl5 : LieAlgebra ℝ Cl5 :=
  LieAlgebra.ofAssociativeAlgebra

/-- The Lie subalgebra `so(5)` spanned by bivectors in `Cl5`. -/
noncomputable def so5 : LieSubalgebra ℝ Cl5 := CliffordAlgebra.quadraticLieSubalgebra euclidQ5
lemma so5_def : so5 = CliffordAlgebra.quadraticLieSubalgebra euclidQ5 := by rfl
@[simp, grind =] lemma mem_so5_iff {x : Cl5} :
    x ∈ so5 ↔ x ∈ CliffordAlgebra.quadraticLieSubalgebra euclidQ5 := by rfl

lemma ι_mul_ι_add_swap (a b : E5) :
    CliffordAlgebra.ι euclidQ5 a * CliffordAlgebra.ι euclidQ5 b +
      CliffordAlgebra.ι euclidQ5 b * CliffordAlgebra.ι euclidQ5 a =
      algebraMap ℝ Cl5 (2 * ⟪a, b⟫) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, euclidQ5_polar]

lemma ι_mul_self_euclidQ5 (a : E5) :
    CliffordAlgebra.ι euclidQ5 a * CliffordAlgebra.ι euclidQ5 a = (‖a‖ ^ 2 : ℝ) • (1 : Cl5) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclidQ5_apply, Algebra.algebraMap_eq_smul_one]

/-- Standard coordinate orthonormal basis of `E5` indexed by `Fin 5`. -/
noncomputable def stdBasis5 : OrthonormalBasis (Fin 5) ℝ E5 := EuclideanSpace.basisFun (Fin 5) ℝ
lemma stdBasis5_def : stdBasis5 = EuclideanSpace.basisFun (Fin 5) ℝ := by rfl
@[simp, grind =] lemma stdBasis5_apply (i : Fin 5) :
    stdBasis5 i = EuclideanSpace.basisFun (Fin 5) ℝ i := by rfl

/-- Standard orientation on five-dimensional Euclidean space. -/
noncomputable def stdOrientation5 : Orientation ℝ E5 (Fin 5) := stdBasis5.toBasis.orientation
lemma stdOrientation5_def : stdOrientation5 = stdBasis5.toBasis.orientation := by rfl

/-- Oriented Clifford volume element in five-dimensional Euclidean space. -/
noncomputable def vol5 : Cl5 := CliffordAlgebra.volumeElement euclidQ5 stdOrientation5
lemma vol5_def : vol5 = CliffordAlgebra.volumeElement euclidQ5 stdOrientation5 := by rfl

lemma vol5_eq_prod (b : OrthonormalBasis (Fin 5) ℝ E5)
    (hb : b.toBasis.orientation = stdOrientation5) :
    vol5 = CliffordAlgebra.ι euclidQ5 (b 0) * CliffordAlgebra.ι euclidQ5 (b 1) *
      CliffordAlgebra.ι euclidQ5 (b 2) * CliffordAlgebra.ι euclidQ5 (b 3) *
      CliffordAlgebra.ι euclidQ5 (b 4) := by
  rw [vol5_def, CliffordAlgebra.volumeElement_eq stdOrientation5 b hb
    (euclidQ5_isOrthoᵢ_of_orthonormalBasis b)]
  simp [List.finRange_succ, mul_assoc]

@[simp, grind =] lemma vol5_sq : vol5 * vol5 = 1 := by
  have hpair : ((List.finRange 5).map stdBasis5).Pairwise euclidQ5.IsOrtho :=
    List.pairwise_map.mpr ((List.nodup_finRange 5).imp fun hij ↦
      euclidQ5_isOrtho_iff.mpr (stdBasis5.orthonormal.2 hij))
  have hprod : (((List.finRange 5).map stdBasis5).map euclidQ5).prod = 1 := by
    refine (List.prod_eq_pow_length _ 1 fun x hx ↦ ?_).trans (one_pow _)
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    rcases hx with ⟨_, -, rfl⟩; simp
  rw [vol5_def, CliffordAlgebra.volumeElement_eq stdOrientation5 stdBasis5
    stdOrientation5_def.symm (euclidQ5_isOrthoᵢ_of_orthonormalBasis stdBasis5),
    CliffordAlgebra.prod_map_ι_sq_scalar hpair, hprod]
  norm_num [Nat.choose]

lemma vol5_comm (x : Cl5) : vol5 * x = x * vol5 := by
  have hmem : vol5 ∈ Subalgebra.center ℝ Cl5 := by
    rw [vol5_def,
      CliffordAlgebra.volumeElement_eq_basis stdOrientation5 stdBasis5 stdOrientation5_def.symm]
    exact CliffordAlgebra.basis_univ_mem_center_of_odd_card
      (euclidQ5_isOrthoᵢ_of_orthonormalBasis stdBasis5) (by decide : Odd (Fintype.card (Fin 5)))
  exact (Subalgebra.mem_center_iff.mp hmem x).symm

@[simp, grind =] lemma reverse_vol5 : CliffordAlgebra.reverse vol5 = vol5 := by
  rw [vol5_def, CliffordAlgebra.reverse_volumeElement]; norm_num

/-- Normalized scalar-part functional on `Cl5` (`1 ↦ 1`, positive-degree monomials `↦ 0`). -/
noncomputable def cliffordScalarPart : Cl5 →ₗ[ℝ] ℝ := CliffordAlgebra.scalarTrace euclidQ5
lemma cliffordScalarPart_def : cliffordScalarPart = CliffordAlgebra.scalarTrace euclidQ5 := by rfl
@[simp, grind =] lemma cliffordScalarPart_apply (x : Cl5) :
    cliffordScalarPart x = CliffordAlgebra.scalarTrace euclidQ5 x := by rfl

/-- Invariance of the scalar part under Clifford reversal. -/
lemma cliffordScalarPart_reverse (x : Cl5) :
    cliffordScalarPart (CliffordAlgebra.reverse x) = cliffordScalarPart x :=
  CliffordAlgebra.scalarTrace_reverse x

/-- Non-negativity of the quadratic form $x \mapsto \mathrm{scalarPart}(\tilde{x} x)$ on
`Cl5`. -/
lemma cliffordScalarPart_reverse_mul_self_nonneg (x : Cl5) :
    0 ≤ cliffordScalarPart (CliffordAlgebra.reverse x * x) :=
  CliffordAlgebra.scalarTrace_reverse_mul_self_nonneg
    (euclidQ5_isOrthoᵢ_of_orthonormalBasis stdBasis5) (fun j ↦ by simp) x

/-- Positive-definiteness of $x \mapsto \mathrm{scalarPart}(\tilde{x} x)$ on `Cl5`. -/
lemma cliffordScalarPart_reverse_mul_self_eq_zero_iff {x : Cl5} :
    cliffordScalarPart (CliffordAlgebra.reverse x * x) = 0 ↔ x = 0 :=
  CliffordAlgebra.scalarTrace_reverse_mul_self_eq_zero_iff
    (euclidQ5_isOrthoᵢ_of_orthonormalBasis stdBasis5) (fun j ↦ by simp)

/-- Four-dimensional chiral spinor trace on `Cl5` normalized so `vol5 ↦ 4`. -/
noncomputable def chiralTrace (x : Cl5) : ℝ := 4 * cliffordScalarPart (vol5 * x)
lemma chiralTrace_def : chiralTrace = fun x ↦ 4 * cliffordScalarPart (vol5 * x) := by rfl
@[simp, grind =] lemma chiralTrace_apply (x : Cl5) :
    chiralTrace x = 4 * cliffordScalarPart (vol5 * x) := by rfl
lemma chiralTrace_vol5 : chiralTrace vol5 = 4 := by simp [chiralTrace_apply]

/-- Surface area of the unit 4-sphere $S^4 \subset \mathbb{R}^5$. -/
theorem roundSphereVolume_four : TauCeti.roundSphereVolume 4 = 8 * Real.pi ^ 2 / 3 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hG52 : Real.Gamma ((5 : ℝ) / 2) = (3 / 4 : ℝ) * √Real.pi := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hpi : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * √Real.pi := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  rw [show (((4 : ℕ) : ℝ) + 1) / 2 = (5 : ℝ) / 2 by norm_num, hG52, hpi]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring

/-! ### 2. Normed Algebra Structure on `Cl5` for Fréchet Differentiation -/

private lemma eq_induced_leftMulMatrix_cl5 :
    (inferInstance : TopologicalSpace Cl5) = TopologicalSpace.induced
      (Algebra.leftMulMatrix (CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis))
      inferInstance := by
  let b := CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis
  exact (LinearMap.isClosedEmbedding_of_injective (f := (Algebra.leftMulMatrix b).toLinearMap)
    (LinearMap.ker_eq_bot.mpr (Algebra.leftMulMatrix_injective b))).isEmbedding.eq_induced

/-- Induced metric space structure on `Cl5` compatible with the module topology. -/
noncomputable scoped instance instMetricSpaceCl5 : MetricSpace Cl5 :=
  let b := CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis
  (NormedRing.induced Cl5 (Matrix (Finset (Fin 5)) (Finset (Fin 5)) ℝ)
    (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)).toMetricSpace.replaceTopology
    (by exact eq_induced_leftMulMatrix_cl5)

/-- Induced normed ring structure on `Cl5`. -/
noncomputable scoped instance instNormedRingCl5 : NormedRing Cl5 :=
  let b := CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis
  let ind := NormedRing.induced Cl5 (Matrix (Finset (Fin 5)) (Finset (Fin 5)) ℝ)
    (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)
  { instMetricSpaceCl5 with
    norm := ind.norm
    dist_eq := ind.dist_eq
    norm_mul_le := ind.norm_mul_le }

/-- Induced normed `ℝ`-algebra structure on `Cl5`. -/
noncomputable scoped instance instNormedAlgebraCl5 : NormedAlgebra ℝ Cl5 where
  __ : Algebra ℝ Cl5 := inferInstance
  norm_smul_le :=
    (NormedAlgebra.induced ℝ Cl5 (Matrix (Finset (Fin 5)) (Finset (Fin 5)) ℝ)
      (Algebra.leftMulMatrix (CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis))).norm_smul_le

/-! ### 3. Hedgehog Ansatz and Field Strengths -/

/-- Radial unit Clifford vector $e(x) = \|x\|^{-1} \iota(x)$. -/
noncomputable def hedgehogUnit (x : E5) : Cl5 := (‖x‖⁻¹ : ℝ) • CliffordAlgebra.ι euclidQ5 x
lemma hedgehogUnit_def : hedgehogUnit = fun x : E5 ↦ (‖x‖⁻¹ : ℝ) • CliffordAlgebra.ι euclidQ5 x :=
  by rfl
@[simp, grind =] lemma hedgehogUnit_apply (x : E5) :
    hedgehogUnit x = (‖x‖⁻¹ : ℝ) • CliffordAlgebra.ι euclidQ5 x := by rfl

lemma hedgehogUnit_mul_self {x : E5} (hx : x ≠ 0) : hedgehogUnit x * hedgehogUnit x = 1 := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [hedgehogUnit_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ι_mul_self_euclidQ5,
    smul_smul, smul_smul, show ‖x‖⁻¹ * ‖x‖⁻¹ * ‖x‖ ^ 2 = 1 by field_simp, one_smul]

lemma reverse_hedgehogUnit (x : E5) :
    CliffordAlgebra.reverse (hedgehogUnit x) = hedgehogUnit x := by simp [hedgehogUnit_apply]

/-- Radial 1-form $dr_x(v) = \langle \|x\|^{-1} x, v \rangle$. -/
noncomputable def drForm (x : E5) : E5 →L[ℝ] ℝ := (‖x‖⁻¹ : ℝ) • innerSL ℝ x
lemma drForm_def : drForm = fun x : E5 ↦ (‖x‖⁻¹ : ℝ) • innerSL ℝ x := by rfl
@[simp, grind =] lemma drForm_apply (x v : E5) : drForm x v = ⟪(‖x‖⁻¹ : ℝ) • x, v⟫ := by
  rw [drForm_def]; simp [real_inner_smul_left]
lemma drForm_apply_mul (x v : E5) : drForm x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
  simp [drForm_apply, real_inner_smul_left]
lemma hasFDerivAt_norm_e5 {x : E5} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E5 ↦ ‖y‖) (drForm x) x := by
  rw [drForm_def]; exact TauCeti.hasFDerivAt_norm_of_ne hx

/-- Angular differential 1-form $de_x = d(e)_x : E_5 \to_L \mathrm{Cl}_5$. -/
noncomputable def deForm (x : E5) : E5 →L[ℝ] Cl5 := fderiv ℝ hedgehogUnit x
lemma deForm_def : deForm = fun x : E5 ↦ fderiv ℝ hedgehogUnit x := by rfl
@[simp, grind =] lemma deForm_apply (x v : E5) : deForm x v = fderiv ℝ hedgehogUnit x v := by rfl

private noncomputable def ιCLM5 : E5 →L[ℝ] Cl5 :=
  (CliffordAlgebra.ι euclidQ5).toContinuousLinearMap

private lemma hasFDerivAt_hedgehogUnit_aux {x : E5} (hx : x ≠ 0) :
    HasFDerivAt hedgehogUnit
      ((‖x‖⁻¹ : ℝ) • ιCLM5 - (drForm x).smulRight ((‖x‖⁻¹ : ℝ) • hedgehogUnit x)) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine (((hasDerivAt_inv hnorm).comp_hasFDerivAt x (hasFDerivAt_norm_e5 hx)).smul
    ιCLM5.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ιCLM5,
    LinearMap.coe_toContinuousLinearMap', hedgehogUnit_apply, smul_smul, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; field_simp

lemma hasFDerivAt_hedgehogUnit {x : E5} (hx : x ≠ 0) : HasFDerivAt hedgehogUnit (deForm x) x := by
  have h := hasFDerivAt_hedgehogUnit_aux hx
  exact h.congr_fderiv (by ext v; rw [deForm_apply, h.fderiv])

lemma deForm_eq {x : E5} (hx : x ≠ 0) (v : E5) :
    deForm x v = (‖x‖⁻¹ : ℝ) • (CliffordAlgebra.ι euclidQ5 v - drForm x v • hedgehogUnit x) := by
  rw [deForm_apply, (hasFDerivAt_hedgehogUnit_aux hx).fderiv]
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ιCLM5, LinearMap.coe_toContinuousLinearMap', smul_sub,
    smul_smul]; congr 2; ring

lemma deForm_smul_self (x : E5) (c : ℝ) : deForm x (c • x) = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [deForm_eq hx, drForm_apply_mul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hedgehogUnit_apply, map_smul, smul_smul,
      show ‖x‖⁻¹ * (c * ‖x‖ ^ 2) * ‖x‖⁻¹ = c by field_simp, sub_self, smul_zero]

lemma reverse_deForm {x : E5} (hx : x ≠ 0) (v : E5) :
    CliffordAlgebra.reverse (deForm x v) = deForm x v := by simp [deForm_eq hx]

lemma hedgehogUnit_mul_deForm_add_swap {x : E5} (hx : x ≠ 0) (v : E5) :
    hedgehogUnit x * deForm x v + deForm x v * hedgehogUnit x = 0 := by
  rw [deForm_eq hx]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul,
    hedgehogUnit_mul_self hx, ← smul_add]
  have h1 : hedgehogUnit x * CliffordAlgebra.ι euclidQ5 v +
      CliffordAlgebra.ι euclidQ5 v * hedgehogUnit x = (2 * drForm x v) • (1 : Cl5) := by
    rw [hedgehogUnit_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add,
      ι_mul_ι_add_swap, Algebra.algebraMap_eq_smul_one, smul_smul, drForm_apply_mul]
    congr 1; ring
  have hsub : hedgehogUnit x * CliffordAlgebra.ι euclidQ5 v - drForm x v • (1 : Cl5) +
      (CliffordAlgebra.ι euclidQ5 v * hedgehogUnit x - drForm x v • (1 : Cl5)) =
      (hedgehogUnit x * CliffordAlgebra.ι euclidQ5 v +
        CliffordAlgebra.ι euclidQ5 v * hedgehogUnit x) - (2 * drForm x v) • (1 : Cl5) := by module
  rw [hsub, h1, sub_self, smul_zero]

lemma deForm_mul_hedgehogUnit {x : E5} (hx : x ≠ 0) (v : E5) :
    deForm x v * hedgehogUnit x = -(hedgehogUnit x * deForm x v) :=
  eq_neg_of_add_eq_zero_right (hedgehogUnit_mul_deForm_add_swap hx v)

lemma mul_hedgehogUnit_deForm_mul {x : E5} (hx : x ≠ 0) (u v : E5) :
    (hedgehogUnit x * deForm x u) * (hedgehogUnit x * deForm x v) =
      -(deForm x u * deForm x v) := by
  calc
    (hedgehogUnit x * deForm x u) * (hedgehogUnit x * deForm x v)
        = hedgehogUnit x * (deForm x u * hedgehogUnit x) * deForm x v := by noncomm_ring
    _ = -((hedgehogUnit x * hedgehogUnit x) * (deForm x u * deForm x v)) := by
        rw [deForm_mul_hedgehogUnit hx]; noncomm_ring
    _ = -(deForm x u * deForm x v) := by rw [hedgehogUnit_mul_self hx, one_mul]

lemma hedgehogUnit_mul_deForm_eq_bivector {x : E5} (hx : x ≠ 0) (v : E5) :
    hedgehogUnit x * deForm x v = ((‖x‖ ^ 2)⁻¹ : ℝ) • CliffordAlgebra.bivector euclidQ5 x v := by
  rw [deForm_eq hx]; simp only [Algebra.mul_smul_comm, mul_sub, hedgehogUnit_mul_self hx]
  rw [hedgehogUnit_apply, Algebra.smul_mul_assoc, CliffordAlgebra.ι_mul_ι_eq_bivector_add,
    euclidQ5_polar, Algebra.algebraMap_eq_smul_one, drForm_apply_mul]
  simp only [invOf_eq_inv, smul_add, smul_sub, smul_smul]
  rw [show ‖x‖⁻¹ * ‖x‖⁻¹ = (‖x‖ ^ 2)⁻¹ by ring,
    show ‖x‖⁻¹ * (‖x‖⁻¹ * (2⁻¹ * (2 * ⟪x, v⟫))) = ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫) by ring,
    add_sub_cancel_right]

lemma bivector_eq_deForm_add_drForm {x : E5} (hx : x ≠ 0) (u v : E5) :
    CliffordAlgebra.bivector euclidQ5 u v =
      ((‖x‖ ^ 2 / 2 : ℝ) • (deForm x u * deForm x v - deForm x v * deForm x u)) +
        ‖x‖ • (hedgehogUnit x * (drForm x u • deForm x v - drForm x v • deForm x u)) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hι : ∀ w : E5, CliffordAlgebra.ι euclidQ5 w =
      ‖x‖ • deForm x w + drForm x w • hedgehogUnit x := fun w ↦ by
    rw [deForm_eq hx w, smul_smul, mul_inv_cancel₀ hnorm, one_smul, sub_add_cancel]
  rw [CliffordAlgebra.bivector_def, hι u, hι v]; simp only [invOf_eq_inv]
  have hexp : (‖x‖ • deForm x u + drForm x u • hedgehogUnit x) *
        (‖x‖ • deForm x v + drForm x v • hedgehogUnit x) -
      (‖x‖ • deForm x v + drForm x v • hedgehogUnit x) *
        (‖x‖ • deForm x u + drForm x u • hedgehogUnit x) =
      (‖x‖ ^ 2 : ℝ) • (deForm x u * deForm x v - deForm x v * deForm x u) +
        (2 * ‖x‖) • (hedgehogUnit x * (drForm x u • deForm x v - drForm x v • deForm x u)) := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      deForm_mul_hedgehogUnit hx, hedgehogUnit_mul_self hx, mul_sub, smul_add, smul_neg, smul_sub,
      smul_smul, show ‖x‖ * ‖x‖ = ‖x‖ ^ 2 from (sq ‖x‖).symm]; module
  rw [hexp, smul_add, smul_smul, smul_smul]; congr 2 <;> ring

/-- Hedgehog Higgs field $\phi(x) = H_0 U(\|x\|) e(x)$. -/
noncomputable def hedgehogHiggs (H₀ : ℝ) (U : ℝ → ℝ) (x : E5) : Cl5 :=
  (H₀ * U ‖x‖) • hedgehogUnit x
lemma hedgehogHiggs_def (H₀ : ℝ) (U : ℝ → ℝ) :
    hedgehogHiggs H₀ U = fun x : E5 ↦ (H₀ * U ‖x‖) • hedgehogUnit x := by rfl
@[simp, grind =] lemma hedgehogHiggs_apply (H₀ : ℝ) (U : ℝ → ℝ) (x : E5) :
    hedgehogHiggs H₀ U x = (H₀ * U ‖x‖) • hedgehogUnit x := by rfl

lemma hedgehogHiggs_mem_range_ι (H₀ : ℝ) (U : ℝ → ℝ) (x : E5) :
    hedgehogHiggs H₀ U x ∈ LinearMap.range (CliffordAlgebra.ι euclidQ5) :=
  ⟨(H₀ * U ‖x‖ * ‖x‖⁻¹) • x, by simp [hedgehogHiggs_apply, hedgehogUnit_apply, smul_smul]⟩

/-- Hedgehog $\mathfrak{so}(5)$ gauge connection 1-form
$A_x(v) = \frac{1 - K(\|x\|)}{2 g} e(x) de_x(v)$. -/
noncomputable def hedgehogConn (g : ℝ) (K : ℝ → ℝ) (x : E5) : E5 →L[ℝ] Cl5 :=
  ((1 - K ‖x‖) / (2 * g)) • ((LinearMap.mulLeft ℝ (hedgehogUnit x)).toContinuousLinearMap.comp
    (deForm x))

lemma hedgehogConn_def (g : ℝ) (K : ℝ → ℝ) (x : E5) :
    hedgehogConn g K x = ((1 - K ‖x‖) / (2 * g)) •
      ((LinearMap.mulLeft ℝ (hedgehogUnit x)).toContinuousLinearMap.comp (deForm x)) := by rfl

@[simp, grind =] lemma hedgehogConn_apply (g : ℝ) (K : ℝ → ℝ) (x v : E5) :
    hedgehogConn g K x v = ((1 - K ‖x‖) / (2 * g)) • (hedgehogUnit x * deForm x v) := by
  rw [hedgehogConn_def]; simp

lemma hedgehogConn_eq_bivector {g : ℝ} {K : ℝ → ℝ} {x : E5} (hx : x ≠ 0) (v : E5) :
    hedgehogConn g K x v =
      (((1 - K ‖x‖) / (2 * g)) * (‖x‖ ^ 2)⁻¹) • CliffordAlgebra.bivector euclidQ5 x v := by
  rw [hedgehogConn_apply, hedgehogUnit_mul_deForm_eq_bivector hx, smul_smul]

lemma hedgehogConn_mem_so5 (g : ℝ) (K : ℝ → ℝ) {x : E5} (hx : x ≠ 0) (v : E5) :
    hedgehogConn g K x v ∈ so5 := by
  rw [hedgehogConn_eq_bivector hx, mem_so5_iff]
  exact (CliffordAlgebra.quadraticLieSubalgebra euclidQ5).smul_mem _
    (CliffordAlgebra.bivector_mem_quadraticLieSubalgebra euclidQ5 x v)

/-- Covariant derivative $D_A \phi(x)(v) = d\phi_x(v) + g [A_x(v), \phi(x)]$. -/
noncomputable def covDerivHiggs (g H₀ : ℝ) (K U : ℝ → ℝ) (x v : E5) : Cl5 :=
  fderiv ℝ (hedgehogHiggs H₀ U) x v + g • ⁅hedgehogConn g K x v, hedgehogHiggs H₀ U x⁆
lemma covDerivHiggs_def (g H₀ : ℝ) (K U : ℝ → ℝ) (x v : E5) :
    covDerivHiggs g H₀ K U x v =
      fderiv ℝ (hedgehogHiggs H₀ U) x v + g • ⁅hedgehogConn g K x v, hedgehogHiggs H₀ U x⁆ := by
  rfl
@[simp, grind =] lemma covDerivHiggs_apply (g H₀ : ℝ) (K U : ℝ → ℝ) (x v : E5) :
    covDerivHiggs g H₀ K U x v =
      fderiv ℝ (hedgehogHiggs H₀ U) x v + g • ⁅hedgehogConn g K x v, hedgehogHiggs H₀ U x⁆ := by
  rfl

lemma covDerivHiggs_add_right (g H₀ : ℝ) (K U : ℝ → ℝ) (x u v : E5) :
    covDerivHiggs g H₀ K U x (u + v) =
      covDerivHiggs g H₀ K U x u + covDerivHiggs g H₀ K U x v := by
  simp only [covDerivHiggs_apply, map_add, add_lie, smul_add]; abel

lemma covDerivHiggs_smul_right (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) (c : ℝ) (v : E5) :
    covDerivHiggs g H₀ K U x (c • v) = c • covDerivHiggs g H₀ K U x v := by
  simp only [covDerivHiggs_apply, map_smul, smul_lie, smul_add, smul_comm g c]

/-- Radial-angular decomposition of the covariant derivative $D_A \phi$. -/
theorem covDerivHiggs_eq {g H₀ u' : ℝ} {K U : ℝ → ℝ} {x : E5} (hx : x ≠ 0) (hg : g ≠ 0)
    (hU : HasDerivAt U u' ‖x‖) (v : E5) :
    covDerivHiggs g H₀ K U x v =
      H₀ • ((K ‖x‖ * U ‖x‖) • deForm x v + (u' * drForm x v) • hedgehogUnit x) := by
  have hdφ : HasFDerivAt (hedgehogHiggs H₀ U) ((H₀ * U ‖x‖) • deForm x +
      ((H₀ * u') • drForm x).smulRight (hedgehogUnit x)) x := by
    rw [hedgehogHiggs_def]
    exact ((hU.const_mul H₀).comp_hasFDerivAt x (hasFDerivAt_norm_e5 hx)).smul
      (hasFDerivAt_hedgehogUnit hx)
  have hlie : ⁅hedgehogUnit x * deForm x v, hedgehogUnit x⁆ = (-2 : ℝ) • deForm x v := by
    change (hedgehogUnit x * deForm x v) * hedgehogUnit x -
      hedgehogUnit x * (hedgehogUnit x * deForm x v) = (-2 : ℝ) • deForm x v
    rw [mul_assoc, deForm_mul_hedgehogUnit hx, mul_neg, ← mul_assoc, hedgehogUnit_mul_self hx,
      one_mul]; module
  rw [covDerivHiggs_apply, hdφ.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hedgehogConn_apply, hedgehogHiggs_apply, smul_lie,
    lie_smul, hlie, smul_smul]
  rw [show g * (H₀ * U ‖x‖ * ((1 - K ‖x‖) / (2 * g) * (-2))) =
    -(H₀ * (1 - K ‖x‖) * U ‖x‖) by field_simp]; module

/-- Non-Abelian curvature 2-form $F = dA + g A \wedge A$ of the hedgehog connection. -/
noncomputable def curvatureForm (g : ℝ) (K : ℝ → ℝ) (x : E5) : E5 [⋀^Fin 2]→ₗ[ℝ] Cl5 where
  toFun w := (fderiv ℝ (hedgehogConn g K) x (w 0)) (w 1) -
    (fderiv ℝ (hedgehogConn g K) x (w 1)) (w 0) +
    g • ⁅hedgehogConn g K x (w 0), hedgehogConn g K x (w 1)⁆
  map_update_add' := by
    intro _ w i a b; fin_cases i <;> simp [-hedgehogConn_apply, add_lie, lie_add] <;> abel
  map_update_smul' := by
    intro _ w i c a
    fin_cases i <;> simp [-hedgehogConn_apply, smul_lie, lie_smul, smul_sub, smul_add,
      smul_comm g c]
  map_eq_zero_of_eq' := by
    intro w i j hwij hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp [Fin.isValue] at hwij; simp [Fin.isValue, hwij])

@[simp, grind =] lemma curvatureForm_apply (g : ℝ) (K : ℝ → ℝ) (x u v : E5) :
    curvatureForm g K x ![u, v] =
      (fderiv ℝ (hedgehogConn g K) x u) v - (fderiv ℝ (hedgehogConn g K) x v) u +
        g • ⁅hedgehogConn g K x u, hedgehogConn g K x v⁆ := by
  change (fderiv ℝ (hedgehogConn g K) x (![u, v] 0)) (![u, v] 1) -
    (fderiv ℝ (hedgehogConn g K) x (![u, v] 1)) (![u, v] 0) +
    g • ⁅hedgehogConn g K x (![u, v] 0), hedgehogConn g K x (![u, v] 1)⁆ = _; simp

private noncomputable def bivectorCLM5 : E5 →L[ℝ] E5 →L[ℝ] Cl5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (CliffordAlgebra.bivectorBilinear euclidQ5 y).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

private lemma bivectorCLM5_apply (y v : E5) :
    bivectorCLM5 y v = CliffordAlgebra.bivector euclidQ5 y v := by simp [bivectorCLM5]

private lemma hasFDerivAt_hedgehogConn {g k' : ℝ} {K : ℝ → ℝ} {x : E5} (hx : x ≠ 0)
    (hK : HasDerivAt K k' ‖x‖) :
    HasFDerivAt (hedgehogConn g K)
      ((((1 - K ‖x‖) / (2 * g)) * (‖x‖ ^ 2)⁻¹) • bivectorCLM5 +
        (((-k' / (2 * g)) * (‖x‖ ^ 2)⁻¹ - ((1 - K ‖x‖) / g) * (‖x‖ ^ 3)⁻¹) • drForm x).smulRight
          (bivectorCLM5 x)) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let f : ℝ → ℝ := fun r ↦ ((1 - K r) / (2 * g)) * (r ^ 2)⁻¹
  let f'x : ℝ := (-k' / (2 * g)) * (‖x‖ ^ 2)⁻¹ - ((1 - K ‖x‖) / g) * (‖x‖ ^ 3)⁻¹
  have hf_deriv : HasDerivAt f f'x ‖x‖ := by
    have h1 : HasDerivAt (fun r ↦ (1 - K r) / (2 * g)) (-k' / (2 * g)) ‖x‖ := by
      simpa [neg_div] using ((hasDerivAt_const ‖x‖ (1 : ℝ)).sub hK).div_const (2 * g)
    have h2 : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-(2 * ‖x‖) / (‖x‖ ^ 2) ^ 2) ‖x‖ := by
      simpa using (hasDerivAt_pow 2 ‖x‖).fun_inv (pow_ne_zero 2 hnorm)
    exact (h1.mul h2).congr_deriv (by dsimp only [f'x]; field_simp; ring)
  have hev : hedgehogConn g K =ᶠ[𝓝 x] fun y : E5 ↦ f ‖y‖ • bivectorCLM5 y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy; ext w
    simp [f, bivectorCLM5_apply, hedgehogConn_eq_bivector hy]
  exact ((hf_deriv.comp_hasFDerivAt x (hasFDerivAt_norm_e5 hx)).smul
    bivectorCLM5.hasFDerivAt).congr_of_eventuallyEq hev

/-- Radial-angular decomposition of the curvature 2-form $F$. -/
theorem curvatureForm_eq {g k' : ℝ} {K : ℝ → ℝ} {x : E5} (hx : x ≠ 0) (hg : g ≠ 0)
    (hK : HasDerivAt K k' ‖x‖) (u v : E5) :
    curvatureForm g K x ![u, v] =
      ((1 - K ‖x‖ ^ 2) / (4 * g)) • (deForm x u * deForm x v - deForm x v * deForm x u) -
        (k' / (2 * g)) • (hedgehogUnit x * (drForm x u • deForm x v - drForm x v • deForm x u)) :=
  by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [curvatureForm_apply, (hasFDerivAt_hedgehogConn hx hK).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, bivectorCLM5_apply]
  have hbx : ∀ w : E5, CliffordAlgebra.bivector euclidQ5 x w =
      (‖x‖ ^ 2 : ℝ) • (hedgehogUnit x * deForm x w) := fun w ↦ by
    rw [hedgehogUnit_mul_deForm_eq_bivector hx, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hnorm),
      one_smul]
  have hcomm : g • ⁅hedgehogConn g K x u, hedgehogConn g K x v⁆ =
      (-((1 - K ‖x‖) ^ 2 / (4 * g))) • (deForm x u * deForm x v - deForm x v * deForm x u) := by
    rw [hedgehogConn_apply, hedgehogConn_apply, smul_lie, lie_smul]
    change g • (((1 - K ‖x‖) / (2 * g)) • (((1 - K ‖x‖) / (2 * g)) •
      ((hedgehogUnit x * deForm x u) * (hedgehogUnit x * deForm x v) -
        (hedgehogUnit x * deForm x v) * (hedgehogUnit x * deForm x u)))) = _
    rw [mul_hedgehogUnit_deForm_mul hx u v, mul_hedgehogUnit_deForm_mul hx v u, smul_smul,
      smul_smul, show g * ((1 - K ‖x‖) / (2 * g)) * ((1 - K ‖x‖) / (2 * g)) =
        (1 - K ‖x‖) ^ 2 / (4 * g) by field_simp; ring]; module
  rw [hcomm, hbx u, hbx v, CliffordAlgebra.bivector_swap euclidQ5 u v,
    bivector_eq_deForm_add_drForm hx u v]
  set D : Cl5 := deForm x u * deForm x v - deForm x v * deForm x u
  set Eu : Cl5 := hedgehogUnit x * deForm x u; set Ev : Cl5 := hedgehogUnit x * deForm x v
  have hE : hedgehogUnit x * (drForm x u • deForm x v - drForm x v • deForm x u) =
      drForm x u • Ev - drForm x v • Eu := by simp [Eu, Ev, mul_sub, Algebra.mul_smul_comm]
  have hcD : (1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 / 2) +
      (1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 / 2) - (1 - K ‖x‖) ^ 2 / (4 * g) =
      (1 - K ‖x‖ ^ 2) / (4 * g) := by field_simp; ring
  have hcW : ∀ d : ℝ, 2 * ((1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ * d)) +
      ((-k' / (2 * g) * (‖x‖ ^ 2)⁻¹ - (1 - K ‖x‖) / g * (‖x‖ ^ 3)⁻¹) * d * ‖x‖ ^ 2) =
      -(k' / (2 * g) * d) := fun d ↦ by field_simp; ring
  simp only [hE, smul_neg, smul_add, smul_sub, smul_smul, smul_eq_mul]
  calc
    _ = ((1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 / 2) +
            (1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 / 2) -
            (1 - K ‖x‖) ^ 2 / (4 * g)) • D +
          (2 * ((1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ * drForm x u)) +
            ((-k' / (2 * g) * (‖x‖ ^ 2)⁻¹ - (1 - K ‖x‖) / g * (‖x‖ ^ 3)⁻¹) * drForm x u *
              ‖x‖ ^ 2)) • Ev -
          (2 * ((1 - K ‖x‖) / (2 * g) * (‖x‖ ^ 2)⁻¹ * (‖x‖ * drForm x v)) +
            ((-k' / (2 * g) * (‖x‖ ^ 2)⁻¹ - (1 - K ‖x‖) / g * (‖x‖ ^ 3)⁻¹) * drForm x v *
              ‖x‖ ^ 2)) • Eu := by module
    _ = ((1 - K ‖x‖ ^ 2) / (4 * g)) • D + (-(k' / (2 * g) * drForm x u)) • Ev -
          (-(k' / (2 * g) * drForm x v)) • Eu := by rw [hcD, hcW, hcW]
    _ = _ := by module

lemma curvatureForm_mem_so5 {g k' : ℝ} {K : ℝ → ℝ} {x : E5} (hx : x ≠ 0)
    (hK : HasDerivAt K k' ‖x‖) (u v : E5) :
    curvatureForm g K x ![u, v] ∈ so5 := by
  rw [curvatureForm_apply, (hasFDerivAt_hedgehogConn hx hK).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, bivectorCLM5_apply]
  have hbiv := CliffordAlgebra.bivector_mem_quadraticLieSubalgebra euclidQ5
  exact so5.add_mem (so5.sub_mem
      (so5.add_mem (so5.smul_mem _ (hbiv u v)) (so5.smul_mem _ (hbiv x v)))
      (so5.add_mem (so5.smul_mem _ (hbiv v u)) (so5.smul_mem _ (hbiv x u))))
    (so5.smul_mem g (so5.lie_mem (hedgehogConn_mem_so5 g K hx u) (hedgehogConn_mem_so5 g K hx v)))

/-- Quadratic isometry of `euclidQ5` induced by a linear isometry equivalence of `E5`. -/
noncomputable def euclidQ5Isometry (L : E5 ≃ₗᵢ[ℝ] E5) : euclidQ5 →qᵢ euclidQ5 where
  toLinearMap := L.toLinearEquiv.toLinearMap
  map_app' x := by simp
@[simp, grind =] lemma euclidQ5Isometry_apply (L : E5 ≃ₗᵢ[ℝ] E5) (x : E5) :
    euclidQ5Isometry L x = L x := by rfl

/-- Spherical / $O(5)$-equivariance of `hedgehogUnit`. -/
lemma hedgehogUnit_equivariant (L : E5 ≃ₗᵢ[ℝ] E5) (x : E5) :
    hedgehogUnit (L x) = CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogUnit x) := by
  simp [hedgehogUnit_apply]

/-- Spherical / $O(5)$-equivariance of the hedgehog Higgs field $\phi$. -/
theorem hedgehogHiggs_equivariant (H₀ : ℝ) (U : ℝ → ℝ) (L : E5 ≃ₗᵢ[ℝ] E5) (x : E5) :
    hedgehogHiggs H₀ U (L x) =
      CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogHiggs H₀ U x) := by
  rw [hedgehogHiggs_apply, hedgehogHiggs_apply, L.norm_map, hedgehogUnit_equivariant, map_smul]

/-- Spherical / $O(5)$-equivariance of the hedgehog gauge connection 1-form $A$. -/
theorem hedgehogConn_equivariant (g : ℝ) (K : ℝ → ℝ) (L : E5 ≃ₗᵢ[ℝ] E5) (x v : E5) :
    hedgehogConn g K (L x) (L v) =
      CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogConn g K x v) := by
  let qEquiv : QuadraticMap.IsometryEquiv euclidQ5 euclidQ5 :=
    { L.toLinearEquiv with map_app' := fun _ ↦ by simp }
  let algEquiv : Cl5 ≃ₐ[ℝ] Cl5 := CliffordAlgebra.equivOfIsometry qEquiv
  let clmEquiv : Cl5 ≃L[ℝ] Cl5 := algEquiv.toLinearEquiv.toContinuousLinearEquiv
  have hmap : ∀ z : Cl5, clmEquiv z = CliffordAlgebra.map (euclidQ5Isometry L) z := by
    have halg : algEquiv.toAlgHom = CliffordAlgebra.map (euclidQ5Isometry L) := by
      apply CliffordAlgebra.hom_ext; ext y
      change algEquiv (CliffordAlgebra.ι euclidQ5 y) =
        CliffordAlgebra.map (euclidQ5Isometry L) (CliffordAlgebra.ι euclidQ5 y)
      simp [algEquiv, qEquiv]; rfl
    exact AlgHom.congr_fun halg
  have hcomp : hedgehogUnit ∘ (L.toContinuousLinearEquiv : E5 → E5) = clmEquiv ∘ hedgehogUnit := by
    ext y; simp [Function.comp_apply, hmap]
  have hde : deForm (L x) (L v) = CliffordAlgebra.map (euclidQ5Isometry L) (deForm x v) := by
    have hf := congrArg (fun h : E5 → Cl5 ↦ fderiv ℝ h x v) hcomp
    rw [L.toContinuousLinearEquiv.comp_right_fderiv, clmEquiv.comp_fderiv] at hf
    simpa [deForm_apply, hmap] using hf
  rw [hedgehogConn_apply, hedgehogConn_apply, L.norm_map, hedgehogUnit_equivariant, hde, map_smul,
    map_mul]

/-- Existence of a positively oriented orthonormal basis of `E5` whose zeroth vector is the
radial unit vector $\|x\|^{-1} x$. -/
lemma exists_oriented_orthonormalBasis_zero_eq {x : E5} (hx : x ≠ 0) :
    ∃ b : OrthonormalBasis (Fin 5) ℝ E5,
      b 0 = (‖x‖⁻¹ : ℝ) • x ∧ b.toBasis.orientation = stdOrientation5 := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; let p : E5 := (‖x‖⁻¹ : ℝ) • x
  have hp_norm : ‖p‖ = 1 := by simp [p, norm_smul, inv_mul_cancel₀ hnorm]
  have hp : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp_norm]; exact one_ne_zero)
  have hdim4 : Module.finrank ℝ (ℝ ∙ p)ᗮ = 4 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
    rw [finrank_span_singleton hp, finrank_euclideanSpace_fin] at h; omega
  let b4 : OrthonormalBasis (Fin 4) ℝ (ℝ ∙ p)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ p)ᗮ).reindex (finCongr hdim4)
  let v : Fin 5 → E5 := Fin.cons p (fun i : Fin 4 ↦ (b4 i : E5))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp [v, hp_norm]
      | succ j =>
        simp only [v, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self p)
          (b4 j).2
    | succ i => cases j using Fin.cases with
      | zero =>
        simp only [v, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero i, ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self p) (b4 i).2
      | succ j =>
        simp only [v, Fin.cons_succ, Fin.succ_inj]
        simpa [orthonormal_iff_ite] using orthonormal_iff_ite.mp b4.orthonormal i j
  let e₀ : Module.Basis (Fin 5) ℝ E5 := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have he₀ : (e₀ : Fin 5 → E5) = v := by simp [e₀]
  have hv₀ : Orthonormal ℝ e₀ := he₀.symm ▸ hv
  rcases e₀.orientation_eq_or_eq_neg stdOrientation5 with ho | ho
  · exact ⟨e₀.toOrthonormalBasis hv₀, by rw [Module.Basis.coe_toOrthonormalBasis, he₀]; rfl,
      by rw [Module.Basis.toBasis_toOrthonormalBasis, ho]⟩
  · let w : Fin 5 → ℝˣ := Function.update 1 1 (-1)
    have hv₁ : Orthonormal ℝ (e₀.unitsSMul w) := hv₀.orthonormal_of_forall_eq_or_eq_neg fun i ↦ by
      by_cases hi : i = 1 <;> simp [w, Module.Basis.unitsSMul_apply, hi]
    exact ⟨(e₀.unitsSMul w).toOrthonormalBasis hv₁,
      by rw [Module.Basis.coe_toOrthonormalBasis]; simp [w, Module.Basis.unitsSMul_apply, he₀,
        v, p],
      by rw [Module.Basis.toBasis_toOrthonormalBasis, Module.Basis.orientation_neg_single, ho]⟩

/-- Evaluation of the radial 1-form `drForm x` on the radial unit basis vector `b 0`. -/
lemma drForm_basis_zero {x : E5} {b : OrthonormalBasis (Fin 5) ℝ E5}
    (hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x) : drForm x (b 0) = 1 := by
  rw [drForm_apply, ← hb0, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]

/-- Vanishing of the radial 1-form `drForm x` on angular orthonormal basis vectors `b p`
($p \neq 0$). -/
lemma drForm_basis_ne {x : E5} {b : OrthonormalBasis (Fin 5) ℝ E5}
    (hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x) {p : Fin 5} (hp : p ≠ 0) : drForm x (b p) = 0 := by
  rw [drForm_apply, ← hb0, b.orthonormal.2 hp.symm]

/-- Vanishing of the angular 1-form `deForm x` on the radial unit basis vector `b 0`. -/
lemma deForm_basis_zero {x : E5} {b : OrthonormalBasis (Fin 5) ℝ E5}
    (hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x) : deForm x (b 0) = 0 := by
  rw [hb0]; exact deForm_smul_self x ‖x‖⁻¹

/-- Evaluation of the angular 1-form `deForm x` on angular orthonormal basis vectors `b p`
($p \neq 0$). -/
lemma deForm_basis_ne {x : E5} (hx : x ≠ 0) {b : OrthonormalBasis (Fin 5) ℝ E5}
    (hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x) {p : Fin 5} (hp : p ≠ 0) :
    deForm x (b p) = (‖x‖⁻¹ : ℝ) • CliffordAlgebra.ι euclidQ5 (b p) := by
  rw [deForm_eq hx, drForm_basis_ne hb0 hp, zero_smul, sub_zero]

/-- Anticommutation of Clifford generators for orthogonal vectors in `E5`. -/
lemma ι_mul_ι_comm_of_ortho {a b : E5} (hab : ⟪a, b⟫ = 0) :
    CliffordAlgebra.ι euclidQ5 a * CliffordAlgebra.ι euclidQ5 b =
      -(CliffordAlgebra.ι euclidQ5 b * CliffordAlgebra.ι euclidQ5 a) :=
  eq_neg_of_add_eq_zero_left (by simpa [hab] using ι_mul_ι_add_swap a b)

end Papers.arxiv_1003_1441
