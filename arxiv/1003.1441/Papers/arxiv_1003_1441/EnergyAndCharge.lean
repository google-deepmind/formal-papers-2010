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

public import Papers.arxiv_1003_1441.CliffordMonopole
public import Papers.arxiv_1003_1441.BogomolnyReduction
public import Papers.arxiv_1003_1441.GoverningEquation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic

/-!
# Five-Dimensional BPS Energy, Bogomolny Lower Bound, and Topological Charge

This module formalizes the pointwise Bogomolny square completion, the finite five-dimensional
BPS energy integral, and the unit topological charge surface integral from Section 2 of Chen and
Pei (*Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian gauge
theory*, `arXiv:1003.1441v1`), using only standard Lean axioms:

1. **Frame-independent Clifford norms and BPS energy density**: `covDerivNormSq`,
   `bpsStarNormSq`, `bpsEnergyDensity`, non-negativity, and orthonormal-frame invariance.
2. **Pointwise Bogomolny square completion and bound `(2.5)`**: decomposition
   `bpsEnergyDensity_eq_residual_add_topological`, lower bound `bpsEnergyDensity_ge_topological`,
   and saturation equivalence `bpsEnergyDensity_eq_topological_iff_bogomolny`.
3. **Finite total BPS energy and unit topological charge `(2.6)`**: improper radial FTC yielding
   `integral_bpsEnergyDensity` ($16 \pi^2 H_0 / g^2$) and `integral_covDerivNormSq`, plus
   `topologicalChargeSphere`, exact evaluation `topologicalChargeSphere_eq`, and convergence
   `tendsto_topologicalChargeSphere_atTop` to $\Psi = 1$.

## Main declarations

- `Papers.«arxiv-1003.1441».covDerivNormSq`, `Papers.«arxiv-1003.1441».bpsStarNormSq`,
  `Papers.«arxiv-1003.1441».bpsEnergyDensity`.
- `Papers.«arxiv-1003.1441».bpsEnergyDensity_eq_residual_add_topological`,
  `Papers.«arxiv-1003.1441».bpsEnergyDensity_ge_topological`,
  `Papers.«arxiv-1003.1441».bpsEnergyDensity_eq_topological_iff_bogomolny`.
- `Papers.«arxiv-1003.1441».integrable_bpsEnergyDensity`,
  `Papers.«arxiv-1003.1441».integral_bpsEnergyDensity`,
  `Papers.«arxiv-1003.1441».integrable_covDerivNormSq`,
  `Papers.«arxiv-1003.1441».integral_covDerivNormSq`.
- `Papers.«arxiv-1003.1441».topologicalChargeSphere`,
  `Papers.«arxiv-1003.1441».topologicalChargeSphere_eq`,
  `Papers.«arxiv-1003.1441».tendsto_topologicalChargeSphere_atTop`.

## Source correspondence

- `main.tex:261-282` (`(2.5)`–`(2.6)`): `bpsEnergyDensity`,
  `bpsEnergyDensity_eq_residual_add_topological`, `bpsEnergyDensity_ge_topological`,
  `bpsEnergyDensity_eq_topological_iff_bogomolny`, `integrable_bpsEnergyDensity`,
  `integral_bpsEnergyDensity`, `topologicalChargeSphere`, `topologicalChargeSphere_eq`,
  `tendsto_topologicalChargeSphere_atTop`.

## Formalization notes

- In `(2.6)` (`main.tex:280`), the printed surface-integral formula
  $\Psi = \pm \frac{g^2}{16\pi^2} \int_{S^4} \mathrm{Tr}\,\phi F_2$ omits $H_0$ in the
  denominator (consistent with `(2.5)` $\frac{16\pi^2}{g^2} H_0 \Psi$) and prints $F_2$ instead of
  $F^2$; `topologicalChargeSphere` includes the normalization factor $g^2 / (16 \pi^2 H_0)$ so
  that $\lim_{R \to \infty} \Psi(R) = 1$ for every $H_0 > 0$.
-/

public section

namespace Papers.arxiv_1003_1441

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Papers.arxiv_1003_1441 RealInnerProductSpace

private lemma sum_scalarPart_reverse_mul_orthonormalBasis (L : E5 →ₗ[ℝ] Cl5)
    (b : OrthonormalBasis (Fin 5) ℝ E5) :
    ∑ i : Fin 5, cliffordScalarPart (CliffordAlgebra.reverse (L (b i)) * L (b i)) =
      ∑ i : Fin 5,
        cliffordScalarPart (CliffordAlgebra.reverse (L (stdBasis5 i)) * L (stdBasis5 i)) := by
  let B : Cl5 → Cl5 → ℝ := fun y z ↦ cliffordScalarPart (CliffordAlgebra.reverse y * z)
  have hBl : ∀ (f : Fin 5 → Cl5) (z : Cl5), B (∑ j, f j) z = ∑ j, B (f j) z :=
    fun f z ↦ by simp [B, map_sum, Finset.sum_mul]
  have hBr : ∀ (y : Cl5) (f : Fin 5 → Cl5), B y (∑ k, f k) = ∑ k, B y (f k) :=
    fun y f ↦ by simp [B, map_sum, Finset.mul_sum]
  have hBs : ∀ (c d : ℝ) (y z : Cl5), B (c • y) (d • z) = (c * d) * B y z := fun c d y z ↦ by
    simp only [B, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_eq_mul]; ring
  have hbi : ∀ i : Fin 5, L (b i) = ∑ j : Fin 5, ⟪stdBasis5 j, b i⟫ • L (stdBasis5 j) :=
    fun i ↦ by
      conv_lhs => rw [← stdBasis5.sum_repr' (b i)]
      simp [map_sum, map_smul]
  change ∑ i : Fin 5, B (L (b i)) (L (b i)) = ∑ j : Fin 5, B (L (stdBasis5 j)) (L (stdBasis5 j))
  calc
    ∑ i : Fin 5, B (L (b i)) (L (b i))
        = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
            (⟪stdBasis5 j, b i⟫ * ⟪b i, stdBasis5 k⟫) *
              B (L (stdBasis5 j)) (L (stdBasis5 k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hbi i, hBl]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hBr]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hBs, real_inner_comm (b i) (stdBasis5 k)]
    _ = ∑ j : Fin 5, ∑ k : Fin 5, (∑ i : Fin 5, ⟪stdBasis5 j, b i⟫ * ⟪b i, stdBasis5 k⟫) *
            B (L (stdBasis5 j)) (L (stdBasis5 k)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin 5, B (L (stdBasis5 j)) (L (stdBasis5 j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [b.sum_inner_mul_inner, orthonormal_iff_ite.mp stdBasis5.orthonormal j,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private noncomputable def covDerivHiggsLM (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) : E5 →ₗ[ℝ] Cl5 where
  toFun := covDerivHiggs g H₀ K U x
  map_add' := covDerivHiggs_add_right g H₀ K U x
  map_smul' := covDerivHiggs_smul_right g H₀ K U x

/-- Pointwise Clifford norm-squared of the Higgs covariant derivative $D_A \phi(x)$ on `E5`. -/
noncomputable def covDerivNormSq (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) : ℝ :=
  ∑ i : Fin 5, cliffordScalarPart
    (CliffordAlgebra.reverse (covDerivHiggs g H₀ K U x (stdBasis5 i)) *
      covDerivHiggs g H₀ K U x (stdBasis5 i))

lemma covDerivNormSq_def (g H₀ : ℝ) (K U : ℝ → ℝ) :
    covDerivNormSq g H₀ K U = fun x ↦ ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (covDerivHiggs g H₀ K U x (stdBasis5 i)) *
        covDerivHiggs g H₀ K U x (stdBasis5 i)) := by rfl

@[simp, grind =] lemma covDerivNormSq_apply (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) :
    covDerivNormSq g H₀ K U x = ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (covDerivHiggs g H₀ K U x (stdBasis5 i)) *
        covDerivHiggs g H₀ K U x (stdBasis5 i)) := by rfl

/-- Orthonormal-frame independence of `covDerivNormSq`. -/
lemma covDerivNormSq_eq_sum_orthonormalBasis (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5)
    (b : OrthonormalBasis (Fin 5) ℝ E5) :
    covDerivNormSq g H₀ K U x = ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (covDerivHiggs g H₀ K U x (b i)) *
        covDerivHiggs g H₀ K U x (b i)) :=
  (sum_scalarPart_reverse_mul_orthonormalBasis (covDerivHiggsLM g H₀ K U x) b).symm

/-- Pointwise Clifford norm-squared of $*_5 (F \wedge F)(x)$ on `E5`. -/
noncomputable def bpsStarNormSq (g : ℝ) (K : ℝ → ℝ) (x : E5) : ℝ :=
  ∑ i : Fin 5, cliffordScalarPart
    (CliffordAlgebra.reverse (hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)) *
      hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i))

lemma bpsStarNormSq_def (g : ℝ) (K : ℝ → ℝ) :
    bpsStarNormSq g K = fun x ↦ ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)) *
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)) := by rfl

@[simp, grind =] lemma bpsStarNormSq_apply (g : ℝ) (K : ℝ → ℝ) (x : E5) :
    bpsStarNormSq g K x = ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)) *
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)) := by rfl

/-- Orthonormal-frame independence of `bpsStarNormSq`. -/
lemma bpsStarNormSq_eq_sum_orthonormalBasis (g : ℝ) (K : ℝ → ℝ) (x : E5)
    (b : OrthonormalBasis (Fin 5) ℝ E5) :
    bpsStarNormSq g K x = ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (b i)) *
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (b i)) :=
  (sum_scalarPart_reverse_mul_orthonormalBasis
    (hodgeStar4 (cliffordWedge2 (curvatureForm g K x))) b).symm

/-- Static five-dimensional BPS energy density on `E5` (at vanishing scalar self-coupling). -/
noncomputable def bpsEnergyDensity (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) : ℝ :=
  2 * (bpsStarNormSq g K x + covDerivNormSq g H₀ K U x)

lemma bpsEnergyDensity_def (g H₀ : ℝ) (K U : ℝ → ℝ) :
    bpsEnergyDensity g H₀ K U = fun x ↦
      2 * (bpsStarNormSq g K x + covDerivNormSq g H₀ K U x) := by rfl

@[simp, grind =] lemma bpsEnergyDensity_apply (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) :
    bpsEnergyDensity g H₀ K U x =
      2 * (bpsStarNormSq g K x + covDerivNormSq g H₀ K U x) := by rfl

lemma bpsEnergyDensity_nonneg (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) :
    0 ≤ bpsEnergyDensity g H₀ K U x := by
  rw [bpsEnergyDensity_apply, bpsStarNormSq_apply, covDerivNormSq_apply]
  exact mul_nonneg two_pos.le (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ cliffordScalarPart_reverse_mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ cliffordScalarPart_reverse_mul_self_nonneg _))

private lemma scalarPart_reverse_sub_smul (a b : Cl5) {c : ℝ} (hc : c ^ 2 = 1) :
    cliffordScalarPart (CliffordAlgebra.reverse (a - c • b) * (a - c • b)) =
      cliffordScalarPart (CliffordAlgebra.reverse a * a) +
        cliffordScalarPart (CliffordAlgebra.reverse b * b) -
        2 * c * cliffordScalarPart (CliffordAlgebra.reverse a * b) := by
  have hswap : cliffordScalarPart (CliffordAlgebra.reverse b * a) =
      cliffordScalarPart (CliffordAlgebra.reverse a * b) := by
    rw [← cliffordScalarPart_reverse (CliffordAlgebra.reverse b * a),
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse]
  have hmul : CliffordAlgebra.reverse (a - c • b) * (a - c • b) =
      CliffordAlgebra.reverse a * a + (c ^ 2) • (CliffordAlgebra.reverse b * b) -
        c • (CliffordAlgebra.reverse a * b + CliffordAlgebra.reverse b * a) := by
    simp only [map_sub, map_smul, sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    module
  rw [hmul, hc, one_smul, map_sub, map_add, map_smul, map_add, hswap, smul_eq_mul]
  ring

private lemma scalarPart_reverse_vol5_mul_self (y : Cl5) :
    cliffordScalarPart (CliffordAlgebra.reverse (vol5 * y) * (vol5 * y)) =
      cliffordScalarPart (CliffordAlgebra.reverse y * y) := by
  rw [CliffordAlgebra.reverse.map_mul, reverse_vol5, mul_assoc, ← mul_assoc vol5 vol5 y,
    vol5_sq, one_mul]

/-- Pointwise Bogomolny square-completion identity `(2.5)` decomposing `bpsEnergyDensity`
into the squared residual of the signed Bogomolny equation and the topological pairing term. -/
theorem bpsEnergyDensity_eq_residual_add_topological
    (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) (sgn : Bool) :
    let A : Fin 5 → Cl5 := fun i ↦
      hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)
    let B : Fin 5 → Cl5 := fun i ↦ vol5 * covDerivHiggs g H₀ K U x (stdBasis5 i)
    let signFactor : ℝ := if sgn then 1 else -1
    bpsEnergyDensity g H₀ K U x =
      2 * ∑ i : Fin 5, cliffordScalarPart
        (CliffordAlgebra.reverse (A i - signFactor • B i) * (A i - signFactor • B i)) +
      4 * signFactor * ∑ i : Fin 5,
        cliffordScalarPart (CliffordAlgebra.reverse (A i) * B i) := by
  intro A B signFactor
  have hsq : signFactor ^ 2 = 1 := by cases sgn <;> simp [signFactor]
  have hsum : (∑ i : Fin 5, cliffordScalarPart
        (CliffordAlgebra.reverse (A i - signFactor • B i) * (A i - signFactor • B i))) =
      bpsStarNormSq g K x + covDerivNormSq g H₀ K U x -
        2 * signFactor * ∑ i : Fin 5,
          cliffordScalarPart (CliffordAlgebra.reverse (A i) * B i) := by
    simp_rw [scalarPart_reverse_sub_smul _ _ hsq, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [bpsStarNormSq_apply, covDerivNormSq_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact scalarPart_reverse_vol5_mul_self (covDerivHiggs g H₀ K U x (stdBasis5 i))
  rw [hsum, bpsEnergyDensity_apply]; ring

/-- Pointwise Bogomolny lower bound `(2.5)`: `bpsEnergyDensity` is bounded below by the
signed topological pairing density. -/
theorem bpsEnergyDensity_ge_topological
    (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) (sgn : Bool) :
    let A : Fin 5 → Cl5 := fun i ↦
      hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)
    let B : Fin 5 → Cl5 := fun i ↦ vol5 * covDerivHiggs g H₀ K U x (stdBasis5 i)
    let signFactor : ℝ := if sgn then 1 else -1
    4 * signFactor * ∑ i : Fin 5,
        cliffordScalarPart (CliffordAlgebra.reverse (A i) * B i) ≤
      bpsEnergyDensity g H₀ K U x := by
  intro A B signFactor
  rw [bpsEnergyDensity_eq_residual_add_topological g H₀ K U x sgn]
  have hnn : 0 ≤ 2 * ∑ i : Fin 5, cliffordScalarPart
      (CliffordAlgebra.reverse (A i - signFactor • B i) * (A i - signFactor • B i)) :=
    mul_nonneg two_pos.le
      (Finset.sum_nonneg fun _ _ ↦ cliffordScalarPart_reverse_mul_self_nonneg _)
  linarith

/-- Saturation of the pointwise Bogomolny lower bound `(2.5)`: equality holds if and only
if the signed 5D Clifford Bogomolny equation $*_5 (F \wedge F) = \pm \omega_5 D_A \phi$
holds at $x$. -/
theorem bpsEnergyDensity_eq_topological_iff_bogomolny
    (g H₀ : ℝ) (K U : ℝ → ℝ) (x : E5) (sgn : Bool) :
    let A : Fin 5 → Cl5 := fun i ↦
      hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) (stdBasis5 i)
    let B : Fin 5 → Cl5 := fun i ↦ vol5 * covDerivHiggs g H₀ K U x (stdBasis5 i)
    let signFactor : ℝ := if sgn then 1 else -1
    (bpsEnergyDensity g H₀ K U x =
      4 * signFactor * ∑ i : Fin 5,
        cliffordScalarPart (CliffordAlgebra.reverse (A i) * B i)) ↔
      ∀ v : E5,
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
          signFactor • (vol5 * covDerivHiggs g H₀ K U x v) := by
  intro A B signFactor
  rw [bpsEnergyDensity_eq_residual_add_topological g H₀ K U x sgn]
  constructor
  · intro heq
    have hsum0 : (∑ i : Fin 5, cliffordScalarPart
        (CliffordAlgebra.reverse (A i - signFactor • B i) *
          (A i - signFactor • B i))) = 0 := by linarith
    have hi0 : ∀ i : Fin 5, cliffordScalarPart
        (CliffordAlgebra.reverse (A i - signFactor • B i) *
          (A i - signFactor • B i)) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        cliffordScalarPart_reverse_mul_self_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hbas : ∀ i : Fin 5, A i = signFactor • B i := fun i ↦
      sub_eq_zero.mp (cliffordScalarPart_reverse_mul_self_eq_zero_iff.mp (hi0 i))
    let L : E5 →ₗ[ℝ] Cl5 := hodgeStar4 (cliffordWedge2 (curvatureForm g K x))
    let R : E5 →ₗ[ℝ] Cl5 :=
      signFactor • ((LinearMap.mulLeft ℝ vol5).comp (covDerivHiggsLM g H₀ K U x))
    have hLR : L = R := stdBasis5.toBasis.ext fun i ↦ by
      dsimp only [L, R]
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        OrthonormalBasis.coe_toBasis]
      exact hbas i
    exact fun v ↦ LinearMap.congr_fun hLR v
  · intro hbog
    have hsum0 : (∑ i : Fin 5, cliffordScalarPart
        (CliffordAlgebra.reverse (A i - signFactor • B i) *
          (A i - signFactor • B i))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [sub_eq_zero.mpr (hbog (stdBasis5 i)), map_zero, zero_mul, map_zero]
    rw [hsum0, mul_zero, zero_add]

private lemma scalarPart_reverse_mul_smul_ι (b : OrthonormalBasis (Fin 5) ℝ E5) (i : Fin 5)
    (c : ℝ) :
    cliffordScalarPart (CliffordAlgebra.reverse (c • CliffordAlgebra.ι euclidQ5 (b i)) *
      (c • CliffordAlgebra.ι euclidQ5 (b i))) = c ^ 2 := by
  rw [map_smul, CliffordAlgebra.reverse_ι, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, ι_mul_self_euclidQ5, b.orthonormal.1 i, one_pow, one_smul, map_smul,
    cliffordScalarPart_apply, CliffordAlgebra.scalarTrace_one, smul_eq_mul, mul_one, sq]

/-- Radial-angular evaluation of `covDerivNormSq` on $E_5 \setminus \{0\}$ for a solution of
`IsMonopoleBVP`. -/
theorem covDerivNormSq_eq_of_isMonopoleBVP {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hBVP : IsMonopoleBVP g H₀ K U) {x : E5} (hx : x ≠ 0) :
    covDerivNormSq g H₀ K U x =
      H₀ ^ 2 * (4 * (K ‖x‖ * U ‖x‖) ^ 2 / ‖x‖ ^ 2 + (deriv U ‖x‖) ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hnorm : ‖x‖ ≠ 0 := hr.ne'
  obtain ⟨_, U', hderiv, -, -, -, -, -⟩ := hBVP; obtain ⟨_, hU⟩ := hderiv ‖x‖ hr
  obtain ⟨b, hb0, _⟩ := exists_oriented_orthonormalBasis_zero_eq hx
  rw [covDerivNormSq_eq_sum_orthonormalBasis g H₀ K U x b, Fin.sum_univ_succ]
  have ht0 : covDerivHiggs g H₀ K U x (b 0) =
      (H₀ * U' ‖x‖) • CliffordAlgebra.ι euclidQ5 (b 0) := by
    rw [covDerivHiggs_eq hx hg.ne' hU (b 0), drForm_basis_zero hb0, deForm_basis_zero hb0,
      show hedgehogUnit x = CliffordAlgebra.ι euclidQ5 (b 0) by simp [hedgehogUnit_apply, hb0],
      smul_zero, zero_add, mul_one, smul_smul]
  have hti : ∀ j : Fin 4, covDerivHiggs g H₀ K U x (b j.succ) =
      (H₀ * (K ‖x‖ * U ‖x‖ * ‖x‖⁻¹)) • CliffordAlgebra.ι euclidQ5 (b j.succ) := fun j ↦ by
    rw [covDerivHiggs_eq hx hg.ne' hU (b j.succ), drForm_basis_ne hb0 (Fin.succ_ne_zero j),
      deForm_basis_ne hx hb0 (Fin.succ_ne_zero j), mul_zero, zero_smul, add_zero, smul_smul,
      smul_smul, mul_assoc]
  simp only [ht0, hti, scalarPart_reverse_mul_smul_ι, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hU.deriv]; field_simp; ring

/-- Equality of the curvature 4-form Hodge norm and covariant-derivative norm for BPS solutions. -/
theorem bpsStarNormSq_eq_covDerivNormSq {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {x : E5} (hx : x ≠ 0) :
    bpsStarNormSq g K x = covDerivNormSq g H₀ K U x := by
  have hbog := (bogomolny_of_isMonopoleBVP hg hH hBVP hx).2
  rw [bpsStarNormSq_apply, covDerivNormSq_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbog (stdBasis5 i), CliffordAlgebra.reverse.map_mul, reverse_vol5, mul_assoc,
    ← mul_assoc vol5 vol5 _, vol5_sq, one_mul]

private noncomputable def radialChargeDeriv (g H₀ : ℝ) (K U : ℝ → ℝ) (r : ℝ) : ℝ :=
  monopoleScale g H₀ ^ 3 * r ^ 4 * (4 * (K r * U r) ^ 2 / r ^ 2 + (deriv U r) ^ 2)

private lemma hasDerivAt_monopoleChargeProfile {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ U ρ * (1 - K ρ ^ 2) ^ 2) (radialChargeDeriv g H₀ K U r) r := by
  have hr0 : r ≠ 0 := hr.ne'; have ha0 : monopoleScale g H₀ ≠ 0 := (monopoleScale_pos hg hH).ne'
  obtain ⟨K', U', hderiv, hode, -, -, -, -⟩ := hBVP
  obtain ⟨hK, hU⟩ := hderiv r hr; obtain ⟨hKU, hU'⟩ := hode r hr
  have hsq : HasDerivAt (fun ρ ↦ (1 - K ρ ^ 2) ^ 2)
      (2 * (1 - K r ^ 2) ^ (2 - 1) * (0 - 2 * K r ^ (2 - 1) * K' r)) r :=
    ((hasDerivAt_const r (1 : ℝ)).sub (hK.pow 2)).pow 2
  refine (hU.mul hsq).congr_deriv ?_
  have h1 : (1 - K r ^ 2) * K' r = -(monopoleScale g H₀ ^ 3 * r ^ 2 * (K r * U r)) := by
    field_simp at hKU ⊢; linarith
  have h2 : (1 - K r ^ 2) ^ 2 = monopoleScale g H₀ ^ 3 * r ^ 4 * U' r := by
    field_simp at hU' ⊢; linarith
  rw [radialChargeDeriv, hU.deriv, show (2 - 1 : ℕ) = 1 from rfl, pow_one, pow_one]
  calc
    U' r * (1 - K r ^ 2) ^ 2 + U r * (2 * (1 - K r ^ 2) * (0 - 2 * K r * K' r))
        = U' r * (1 - K r ^ 2) ^ 2 - 4 * U r * K r * ((1 - K r ^ 2) * K' r) := by ring
    _ = U' r * (monopoleScale g H₀ ^ 3 * r ^ 4 * U' r) -
          4 * U r * K r * (-(monopoleScale g H₀ ^ 3 * r ^ 2 * (K r * U r))) := by rw [h1, h2]
    _ = monopoleScale g H₀ ^ 3 * r ^ 4 * (4 * (K r * U r) ^ 2 / r ^ 2 + U' r ^ 2) := by
          field_simp; ring

/-- Exact radial derivative identity expressing the BPS energy density on $E_5 \setminus \{0\}$
in terms of $\frac{d}{dr}[U(r)(1 - K(r)^2)^2]$. -/
theorem bpsEnergyDensity_eq_deriv {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {x : E5} (hx : x ≠ 0) :
    bpsEnergyDensity g H₀ K U x =
      (6 * H₀ / (g ^ 2 * ‖x‖ ^ 4)) * deriv (fun ρ ↦ U ρ * (1 - K ρ ^ 2) ^ 2) ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖x‖ ≠ 0 := hr.ne'; have hg0 : g ≠ 0 := hg.ne'
  rw [bpsEnergyDensity_apply, bpsStarNormSq_eq_covDerivNormSq hg hH hBVP hx,
    covDerivNormSq_eq_of_isMonopoleBVP hg hBVP hx,
    (hasDerivAt_monopoleChargeProfile hg hH hBVP hr).deriv, radialChargeDeriv,
    monopoleScale_pow_three hg hH]; field_simp; ring

private lemma five_mul_volume_unitBall_e5 :
    (5 : ℝ) * (volume : Measure E5).real (ball (0 : E5) 1) = 8 * Real.pi ^ 2 / 3 := by
  have h1 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := E5)
  have h2 := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume (E := E5) (n := 4)
    finrank_euclideanSpace_fin
  rw [finrank_euclideanSpace_fin, show 5 - 1 = 4 from rfl] at h1
  have hreal := congrArg ENNReal.toReal (h1.symm.trans h2)
  rw [ENNReal.toReal_mul, show ((5 : ℕ) : ℝ≥0∞).toReal = 5 by norm_num,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos 4).le, roundSphereVolume_four] at hreal
  simpa [Measure.real_def] using hreal

private lemma integrableOn_and_integral_monopoleChargeProfile {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    IntegrableOn (radialChargeDeriv g H₀ K U) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), radialChargeDeriv g H₀ K U r = 1 := by
  have ⟨_, _, _, _, hK0, hKinf, hU0, hUinf⟩ := hBVP
  let Φ : ℝ → ℝ := fun r ↦ if 0 < r then U r * (1 - K r ^ 2) ^ 2 else 0
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hcont : ContinuousWithinAt Φ (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]; change Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)); rw [hΦ0]
    have hlim : Tendsto (fun r ↦ U r * (1 - K r ^ 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hU0.mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hK0.pow 2))).pow 2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); simp [Φ, hr]
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt Φ (radialChargeDeriv g H₀ K U r) r := fun r hr ↦ by
    refine (hasDerivAt_monopoleChargeProfile hg hH hBVP hr).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ; simp [Φ, mem_Ioi.mp hρ]
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ radialChargeDeriv g H₀ K U r := fun r (hr : 0 < r) ↦ by
    have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
    dsimp only [radialChargeDeriv]; positivity
  have htop : Tendsto Φ atTop (𝓝 1) := by
    have hlim : Tendsto (fun r ↦ U r * (1 - K r ^ 2) ^ 2) atTop (𝓝 1) := by
      simpa using hUinf.mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hKinf.pow 2))).pow 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; simp [Φ, hr]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htop, hΦ0, sub_zero]

private noncomputable def bpsRadialProfile (g H₀ : ℝ) (K U : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then (6 * H₀ / (g ^ 2 * r ^ 4)) * radialChargeDeriv g H₀ K U r else 0

private lemma bpsEnergyDensity_ae_eq_radial {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    bpsEnergyDensity g H₀ K U =ᵐ[volume] fun x : E5 ↦ bpsRadialProfile g H₀ K U ‖x‖ := by
  have hae : ∀ᵐ x : E5 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  refine hae.mono fun x hx ↦ ?_; have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [bpsRadialProfile, hr, ↓reduceIte,
    ← (hasDerivAt_monopoleChargeProfile hg hH hBVP hr).deriv,
    ← bpsEnergyDensity_eq_deriv hg hH hBVP hx]

/-- Integrability of the static BPS energy density over five-dimensional Euclidean space `E5`. -/
theorem integrable_bpsEnergyDensity {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    Integrable (bpsEnergyDensity g H₀ K U) (volume : Measure E5) := by
  have hint_Ψ := (integrableOn_and_integral_monopoleChargeProfile hg hH hBVP).1
  have hint_rad : IntegrableOn
      (fun y : ℝ ↦ y ^ (Module.finrank ℝ E5 - 1) • bpsRadialProfile g H₀ K U y) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_Ψ.const_mul (6 * H₀ / g ^ 2)) ?_ measurableSet_Ioi
    intro y (hy : 0 < y)
    dsimp only; rw [finrank_euclideanSpace_fin, show 5 - 1 = 4 from rfl, smul_eq_mul]
    simp only [bpsRadialProfile, hy, ↓reduceIte, radialChargeDeriv]
    have hy0 : y ≠ 0 := hy.ne'; have hg0 : g ≠ 0 := hg.ne'; field_simp
  exact ((MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E5)
    (f := bpsRadialProfile g H₀ K U)).mpr hint_rad).congr
    (bpsEnergyDensity_ae_eq_radial hg hH hBVP).symm

/-- Total five-dimensional static BPS energy $E = \frac{16 \pi^2 H_0}{g^2}$ of the monopole. -/
theorem integral_bpsEnergyDensity {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    (∫ x : E5, bpsEnergyDensity g H₀ K U x) = 16 * Real.pi ^ 2 * H₀ / g ^ 2 := by
  have hΨ := integrableOn_and_integral_monopoleChargeProfile hg hH hBVP
  have hcongr : (∫ x : E5, bpsEnergyDensity g H₀ K U x) =
      ∫ x : E5, bpsRadialProfile g H₀ K U ‖x‖ :=
    integral_congr_ae (bpsEnergyDensity_ae_eq_radial hg hH hBVP)
  have hrad_eq : (∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E5 - 1) •
      bpsRadialProfile g H₀ K U y) = 6 * H₀ / g ^ 2 := by
    have hfun : (∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E5 - 1) •
        bpsRadialProfile g H₀ K U y) =
        ∫ y in Ioi (0 : ℝ), (6 * H₀ / g ^ 2) * radialChargeDeriv g H₀ K U y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [finrank_euclideanSpace_fin, show 5 - 1 = 4 from rfl, smul_eq_mul]
      simp only [bpsRadialProfile, hy, ↓reduceIte, radialChargeDeriv]
      have hy0 : y ≠ 0 := hy.ne'; have hg0 : g ≠ 0 := hg.ne'; field_simp
    rw [hfun, integral_const_mul, hΨ.2, mul_one]
  rw [hcongr, MeasureTheory.integral_fun_norm_addHaar, hrad_eq, finrank_euclideanSpace_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, show ((5 : ℕ) : ℝ) = 5 by norm_num,
    five_mul_volume_unitBall_e5]; have hg0 : g ≠ 0 := hg.ne'; field_simp; ring

/-- Integrability of `covDerivNormSq` over five-dimensional Euclidean space `E5`. -/
theorem integrable_covDerivNormSq {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    Integrable (covDerivNormSq g H₀ K U) (volume : Measure E5) := by
  have hae : ∀ᵐ x : E5 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  refine ((integrable_bpsEnergyDensity hg hH hBVP).const_mul (1 / 4 : ℝ)).congr
    (hae.mono fun x hx ↦ ?_)
  dsimp only; rw [bpsEnergyDensity_apply, bpsStarNormSq_eq_covDerivNormSq hg hH hBVP hx]; ring

/-- Exact $L^2$ integral of the Higgs covariant derivative over `E5`. -/
theorem integral_covDerivNormSq {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    (∫ x : E5, covDerivNormSq g H₀ K U x) = 4 * Real.pi ^ 2 * H₀ / g ^ 2 := by
  have hae : ∀ᵐ x : E5 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hcongr : (∫ x : E5, covDerivNormSq g H₀ K U x) =
      ∫ x : E5, (1 / 4 : ℝ) * bpsEnergyDensity g H₀ K U x := by
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [bpsEnergyDensity_apply, bpsStarNormSq_eq_covDerivNormSq hg hH hBVP hx]; ring
  rw [hcongr, integral_const_mul, integral_bpsEnergyDensity hg hH hBVP]; ring

/-- Topological charge surface integral on the 4-sphere $S^4_R = \mathrm{sphere}(0, R) \subset E_5$
with respect to 4-dimensional Hausdorff measure $\mu_{H, E}^4$. -/
noncomputable def topologicalChargeSphere (g H₀ : ℝ) (K U : ℝ → ℝ) (R : ℝ) : ℝ :=
  (g ^ 2 / (16 * Real.pi ^ 2 * H₀)) *
    ∫ x in sphere (0 : E5) R,
      chiralTrace
        (hedgehogHiggs H₀ U x *
          hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) ((‖x‖⁻¹ : ℝ) • x)) ∂μHE[4]

lemma topologicalChargeSphere_def (g H₀ : ℝ) (K U : ℝ → ℝ) :
    topologicalChargeSphere g H₀ K U = fun R ↦
      (g ^ 2 / (16 * Real.pi ^ 2 * H₀)) *
        ∫ x in sphere (0 : E5) R, chiralTrace (hedgehogHiggs H₀ U x *
          hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) ((‖x‖⁻¹ : ℝ) • x)) ∂μHE[4] := by rfl

@[simp, grind =] lemma topologicalChargeSphere_apply (g H₀ : ℝ) (K U : ℝ → ℝ) (R : ℝ) :
    topologicalChargeSphere g H₀ K U R =
      (g ^ 2 / (16 * Real.pi ^ 2 * H₀)) *
        ∫ x in sphere (0 : E5) R, chiralTrace (hedgehogHiggs H₀ U x *
          hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) ((‖x‖⁻¹ : ℝ) • x)) ∂μHE[4] := by rfl

/-- Exact evaluation of the 4-sphere topological charge integral at radius $R > 0$. -/
theorem topologicalChargeSphere_eq {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {R : ℝ} (hR : 0 < R) :
    topologicalChargeSphere g H₀ K U R = U R * (1 - K R ^ 2) ^ 2 := by
  have hR0 : R ≠ 0 := hR.ne'; have hg0 : g ≠ 0 := hg.ne'
  have hH0 : H₀ ≠ 0 := hH.ne'; have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ⟨K', _, hderiv, _, _, _, _, _⟩ := hBVP; obtain ⟨hKR, _⟩ := hderiv R hR
  let cR : ℝ := 6 * H₀ * U R * (1 - K R ^ 2) ^ 2 / (g ^ 2 * R ^ 4)
  have hint_eq :
      (∫ x in sphere (0 : E5) R, chiralTrace (hedgehogHiggs H₀ U x *
        hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) ((‖x‖⁻¹ : ℝ) • x)) ∂μHE[4]) =
      ∫ _ in sphere (0 : E5) R, cR ∂μHE[4] := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    have hnorm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hR0)
    have hKRx : HasDerivAt K (K' R) ‖x‖ := hnorm.symm ▸ hKR
    have hdr : drForm x ((‖x‖⁻¹ : ℝ) • x) = 1 := by
      rw [drForm_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (hnorm ▸ hR0), one_pow]
    have hde : deForm x ((‖x‖⁻¹ : ℝ) • x) = 0 := deForm_smul_self x ‖x‖⁻¹
    rw [hodgeStar4_cliffordWedge2_curvatureForm_eq hx0 hg0 hKRx ((‖x‖⁻¹ : ℝ) • x), hdr, hde,
      mul_one, smul_zero, sub_zero, hedgehogHiggs_apply, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, vol5_comm (hedgehogUnit x), ← mul_assoc,
      hedgehogUnit_mul_self hx0, one_mul, smul_smul, chiralTrace_apply, Algebra.mul_smul_comm,
      vol5_sq, map_smul, cliffordScalarPart_apply, CliffordAlgebra.scalarTrace_one, smul_eq_mul,
      mul_one, hnorm]; dsimp only [cR]; field_simp; ring
  have hsphere1 : (μHE[4] : Measure E5).real (sphere (0 : E5) 1) = 8 * Real.pi ^ 2 / 3 := by
    rw [Measure.real_def,
      TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume (E := E5) (n := 4)
        finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos 4).le, roundSphereVolume_four]
  rw [topologicalChargeSphere_apply, hint_eq,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 4 (0 : E5) hR (fun _ ↦ cR),
    setIntegral_const, hsphere1, smul_eq_mul, smul_eq_mul]; dsimp only [cR]; field_simp; ring

/-- Unit topological charge $\lim_{R \to \infty} \Psi(R) = 1$ for every solution of
`IsMonopoleBVP`. -/
theorem tendsto_topologicalChargeSphere_atTop {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    Tendsto (topologicalChargeSphere g H₀ K U) atTop (𝓝 1) := by
  have ⟨_, _, _, _, _, hKinf, _, hUinf⟩ := hBVP
  have hlim : Tendsto (fun R ↦ U R * (1 - K R ^ 2) ^ 2) atTop (𝓝 1) := by
    simpa using hUinf.mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hKinf.pow 2))).pow 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (topologicalChargeSphere_eq hg hH hBVP hR).symm

end Papers.arxiv_1003_1441
