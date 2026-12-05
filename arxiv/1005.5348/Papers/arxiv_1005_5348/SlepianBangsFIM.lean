module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Lei, Pierre Del Moral, Christophe
   Baehr, "Error Analysis of Approximated PCRLBs for Nonlinear Dynamics", arXiv:1005.5348 (v1),
   https://arxiv.org/abs/1005.5348v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_1005_5348.GaussianMoments
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Gaussian Log-PDF, Slepian–Bangs FIM, and Sequential AGF FIM Recursions

This module formalizes Sections 2.2 and 4 of Lei–Del Moral–Baehr (`arXiv:1005.5348v1`):

1. **Multivariate Gaussian log-PDF and derivatives** (Eq. 13–15, 17–18):
   `gaussianLogPdf` defines the log-density of $\mathcal{N}(\mu, P)$ on
   `EuclideanSpace ℝ (Fin d)`. We establish its Fréchet gradient with respect to $y$
   (`hasFDerivAt_gaussianLogPdf_y`, Eq. 15), prove that its negative second derivative with
   respect to $y$ equals $P^{-1}$ (first term of Eq. 18), and prove that the Gaussian
   expectation of its negative mixed second derivative $-\Delta_\theta^y \log p(y \mid \theta)$
   equals $-(\partial\mu/\partial\theta)^\top P(\theta)^{-1}$ (Eq. 17).
2. **Slepian–Bangs Fisher Information Matrix** (Eq. 16 & second term of Eq. 18, Kay 1993):
   `slepianBangsFIM` defines the Fisher information matrix of a parameterized multivariate
   Gaussian family $\mathcal{N}(\mu(\theta), P(\theta))$. We prove its outer-product form
   (`slepianBangsFIM_eq_outer_sum`), symmetry (`slepianBangsFIM_isSymm`), positive
   semidefiniteness (`slepianBangsFIM_posSemidef`), and equality with the expected negative
   parameter Hessian of the Gaussian log-PDF
   (`expected_neg_hessian_gaussianLogPdf_eq_slepianBangsFIM`).
3. **Sequential FIM recursion and Approximated FIM blocks** (Eq. 4–8, 16–18, 24):
   `fimRecursionStep` and `initialFIM` define the Tichavský–Muravchik–Nehorai sequential FIM
   recursion. Specializing to the second-order and first-order Approximated Gaussian Forms
   (AGFs) yields `agf2BlockD11`, `agf2BlockD12`, `agf2BlockD22`, `agf2FIMStep`, `agf2FIMSeq`
   (Section 4.1) and `agf1BlockD11`, `agf1BlockD12`, `agf1BlockD22`, `agf1FIMStep`, `agf1FIMSeq`
   (Section 4.2), together with their symmetry theorems.

## Main declarations

- `Papers.arxiv_1005_5348.gaussianLogPdf`: Multivariate Gaussian log-PDF (Eq. 13–14).
- `Papers.arxiv_1005_5348.gradGaussianLogPdfY`: Gradient $-P^{-1}(y - \mu)$ with respect
  to $y$ (Eq. 15).
- `Papers.arxiv_1005_5348.hasFDerivAt_gaussianLogPdf_y`: Fréchet derivative of `gaussianLogPdf`
  with respect to $y$.
- `Papers.arxiv_1005_5348.neg_secondFDeriv_gaussianLogPdf_y_basisVec`: Negative second
  derivative with respect to $y$ equals $P^{-1}$ (Eq. 18, first term).
- `Papers.arxiv_1005_5348.expected_neg_crossFDeriv_gaussianLogPdf`: Expected negative mixed
  derivative equals $-(\partial\mu/\partial\theta)^\top P(\theta)^{-1}$ (Eq. 17).
- `Papers.arxiv_1005_5348.slepianBangsFIM`: Slepian–Bangs Fisher information matrix (Eq. 16).
- `Papers.arxiv_1005_5348.slepianBangsFIM_isSymm`,
  `Papers.arxiv_1005_5348.slepianBangsFIM_posSemidef`: Symmetry and positive semidefiniteness.
- `Papers.arxiv_1005_5348.expected_neg_hessian_gaussianLogPdf_eq_slepianBangsFIM`: Slepian–Bangs
  expected negative Hessian identity (Eq. 16 & Eq. 18).
- `Papers.arxiv_1005_5348.fimRecursionStep`, `Papers.arxiv_1005_5348.initialFIM`: Sequential
  FIM recursion (Eq. 4–5).
- `Papers.arxiv_1005_5348.agf2BlockD11`, `Papers.arxiv_1005_5348.agf2BlockD12`,
  `Papers.arxiv_1005_5348.agf2BlockD22`, `Papers.arxiv_1005_5348.agf2FIMSeq`: Second-order
  AGF FIM blocks and sequence (Eq. 16–18).
- `Papers.arxiv_1005_5348.agf1BlockD11`, `Papers.arxiv_1005_5348.agf1BlockD12`,
  `Papers.arxiv_1005_5348.agf1BlockD22`, `Papers.arxiv_1005_5348.agf1FIMSeq`: First-order
  AGF FIM blocks and sequence (Section 4.2, Eq. 24).

## Source correspondence

- `errorofpcrlb-minglei.tex`:
  - Eqs. (4)–(8): `fimRecursionStep`, `initialFIM`.
  - Eqs. (13)–(15): `gaussianLogPdf`, `gradGaussianLogPdfY`,
    `hasFDerivAt_gaussianLogPdf_y`.
  - Eqs. (16)–(18): `slepianBangsFIM`,
    `expected_neg_hessian_gaussianLogPdf_eq_slepianBangsFIM`,
    `expected_neg_crossFDeriv_gaussianLogPdf`, `agf2BlockD11`, `agf2BlockD12`, `agf2BlockD22`.
  - Section 4.2, Eq. (24): `agf1BlockD11`, `agf1BlockD12`, `agf1BlockD22`, `agf1FIMStep`,
    `agf1FIMSeq`.

## Formalization notes

- In `errorofpcrlb-minglei.tex`, Eqs. (13)–(14) print
  $(\mathbf{P}_{k+1}^{\mathbf{x}})'$ and $(\mathbf{P}_{k+1}^{\mathbf{z}})'$ (transpose) in the
  quadratic form of the Gaussian log-PDF instead of the precision matrices
  $(\mathbf{P}_{k+1}^{\mathbf{x}})^{-1}$ and $(\mathbf{P}_{k+1}^{\mathbf{z}})^{-1}$, while the
  subsequent Eq. (15) differentiates using $(\mathbf{P}_{k+1}^{\mathbf{x}})^{-1}$ as
  intended. `gaussianLogPdf` uses the standard precision matrix $P^{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_1005_5348

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Operator ENNReal Topology

section GaussianLogPdf

/-- Multivariate Gaussian log-probability density function on `EuclideanSpace ℝ (Fin d)`
(Eq. 13–14):
`log p(y | μ, P) = -(d / 2) log(2π) - (1 / 2) log det(P) - (1 / 2) (y - μ)ᵀ P⁻¹ (y - μ)`. -/
noncomputable def gaussianLogPdf {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(d / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log P.det -
    (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (y a - μ a) * P⁻¹ a b * (y b - μ b)

/-- Unfolding lemma for `gaussianLogPdf`. -/
theorem gaussianLogPdf_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianLogPdf μ P y =
      -(d / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log P.det -
        (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (y a - μ a) * P⁻¹ a b * (y b - μ b) := rfl

/-- Gradient of the multivariate Gaussian log-PDF with respect to the observation `y` (Eq. 15):
`∇_y log p(y | μ, P) = -P⁻¹ (y - μ)`. -/
noncomputable def gradGaussianLogPdfY {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ - ∑ b : Fin d, P⁻¹ i b * (y b - μ b)

/-- Unfolding lemma for `gradGaussianLogPdfY`. -/
theorem gradGaussianLogPdfY_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gradGaussianLogPdfY μ P y =
      WithLp.toLp 2 fun i ↦ - ∑ b : Fin d, P⁻¹ i b * (y b - μ b) := rfl

@[simp]
theorem gradGaussianLogPdfY_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradGaussianLogPdfY μ P y i = - ∑ b : Fin d, P⁻¹ i b * (y b - μ b) := rfl

private lemma isSymm_inv_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

private noncomputable def coordCLM {d : ℕ} (a : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj a

private lemma coordCLM_apply {d : ℕ} (a : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordCLM a v = v a := by simp [coordCLM]

private lemma hasFDerivAt_coord {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) (coordCLM a) y := (coordCLM a).hasFDerivAt

private lemma hasFDerivAt_gaussianLogPdf_y_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y' ↦ gaussianLogPdf μ P y')
      (-(1 / 2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
        ((((y a - μ a) * P⁻¹ a b) • coordCLM b) +
          ((P⁻¹ a b * (y b - μ b)) • coordCLM a))) y := by
  have hterm : ∀ a b : Fin d,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z a - μ a) * P⁻¹ a b * (z b - μ b))
        ((((y a - μ a) * P⁻¹ a b) • coordCLM b) +
          ((P⁻¹ a b * (y b - μ b)) • coordCLM a)) y := by
    intro a b
    have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z a - μ a)
        (coordCLM a) y := (hasFDerivAt_coord y a).sub_const (μ a)
    have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z b - μ b)
        (coordCLM b) y := (hasFDerivAt_coord y b).sub_const (μ b)
    have hab : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z a - μ a) * P⁻¹ a b)
        (P⁻¹ a b • coordCLM a) y := by
      simpa [mul_comm] using ha.const_mul (P⁻¹ a b)
    convert hab.mul hb using 1
    ext v
    simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∑ a : Fin d, ∑ b : Fin d, (z a - μ a) * P⁻¹ a b * (z b - μ b))
      (∑ a : Fin d, ∑ b : Fin d,
        ((((y a - μ a) * P⁻¹ a b) • coordCLM b) +
          ((P⁻¹ a b * (y b - μ b)) • coordCLM a))) y :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ hterm a b
  have hc : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin d) ↦
        -(d / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log P.det)
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ y
  refine (hc.sub (hsum.const_mul (b := (1 / 2 : ℝ)))).congr_fderiv ?_
  ext v
  simp [sub_eq_add_neg, neg_smul]

private lemma fderiv_gaussianLogPdf_y_basisVec_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y' ↦ gaussianLogPdf μ P y') y (basisVec d i) =
      -(1 / 2 : ℝ) * ∑ b : Fin d, (P⁻¹ i b + P⁻¹ b i) * (y b - μ b) := by
  rw [(hasFDerivAt_gaussianLogPdf_y_general μ P y).fderiv]
  simp only [smul_apply, sum_apply, add_apply, coordCLM_apply,
    smul_eq_mul, basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  have hs1 : (∑ a : Fin d, ∑ b : Fin d, if b = i then (y a - μ a) * P⁻¹ a b else 0) =
      ∑ b : Fin d, P⁻¹ b i * (y b - μ b) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hs2 : (∑ a : Fin d, ∑ b : Fin d, if a = i then P⁻¹ a b * (y b - μ b) else 0) =
      ∑ b : Fin d, P⁻¹ i b * (y b - μ b) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

/-- Fréchet derivative of `gaussianLogPdf μ P` with respect to `y` when `P` is symmetric
(Eq. 15): `D_y log p(y | μ, P)[v] = ⟪-P⁻¹(y - μ), v⟫`. -/
theorem hasFDerivAt_gaussianLogPdf_y {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y' ↦ gaussianLogPdf μ P y')
      (innerSL ℝ (gradGaussianLogPdfY μ P y)) y := by
  have hPinv : P⁻¹.IsSymm := isSymm_inv_of_isSymm hP
  refine (hasFDerivAt_gaussianLogPdf_y_general μ P y).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, coordCLM_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, gradGaussianLogPdfY_apply]
  have hswap : (∑ a : Fin d, ∑ b : Fin d, (y a - μ a) * P⁻¹ a b * v b) =
      ∑ a : Fin d, ∑ b : Fin d, P⁻¹ a b * (y b - μ b) * v a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hPinv.apply a b]; ring
  have hcomb : (∑ a : Fin d, ∑ b : Fin d,
      ((y a - μ a) * P⁻¹ a b * v b + P⁻¹ a b * (y b - μ b) * v a)) =
      2 * ∑ a : Fin d, (∑ b : Fin d, P⁻¹ a b * (y b - μ b)) * v a := by
    simp only [Finset.sum_add_distrib, hswap, Finset.sum_mul]; ring
  rw [hcomb, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; ring

/-- Directional Fréchet derivative of `gaussianLogPdf μ P` with respect to `y`. -/
theorem fderiv_gaussianLogPdf_y_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y' ↦ gaussianLogPdf μ P y') y v = inner ℝ (gradGaussianLogPdfY μ P y) v := by
  rw [(hasFDerivAt_gaussianLogPdf_y μ hP y).fderiv, innerSL_apply_apply]

/-- Partial derivative of `gaussianLogPdf μ P` along the `i`-th basis vector of `y` (Eq. 15). -/
theorem fderiv_gaussianLogPdf_y_basisVec {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y' ↦ gaussianLogPdf μ P y') y (basisVec d i) = gradGaussianLogPdfY μ P y i := by
  rw [fderiv_gaussianLogPdf_y_apply μ hP y (basisVec d i)]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisVec_apply]

/-- Second partial derivative of `gaussianLogPdf μ P` with respect to `y` equals `-P⁻¹`
(so its negation equals `P⁻¹`, the first term of Eq. 18). -/
theorem neg_secondFDeriv_gaussianLogPdf_y_basisVec {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm) (y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    -fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ gaussianLogPdf μ P z) y' (basisVec d i))
      y (basisVec d j) = P⁻¹ i j := by
  have heq : (fun y' ↦ fderiv ℝ (fun z ↦ gaussianLogPdf μ P z) y' (basisVec d i)) =
      fun y' ↦ - ∑ b : Fin d, P⁻¹ i b * (y' b - μ b) := by
    ext y'; rw [fderiv_gaussianLogPdf_y_basisVec μ hP y' i, gradGaussianLogPdfY_apply]
  rw [heq]
  have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ - ∑ b : Fin d, P⁻¹ i b * (y' b - μ b))
      (- ∑ b : Fin d, P⁻¹ i b • coordCLM b) y := by
    refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun b _ ↦ ?_)
    simpa [mul_comm] using ((hasFDerivAt_coord y b).sub_const (μ b)).const_mul (P⁻¹ i b)
  rw [hd.fderiv]; simp [coordCLM_apply, basisVec_apply]

end GaussianLogPdf

section CalculusHelpers

private lemma matrix_inv_eq_ringInverse {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : M⁻¹ = Ring.inverse M := by
  by_cases hM : IsUnit M.det
  · obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hM
    have hmul : M * (↑u⁻¹ : Matrix n n ℝ) = 1 := by rw [← hu]; exact Units.mul_inv u
    rw [← hu, Ring.inverse_unit, Matrix.inv_eq_right_inv (by rwa [← hu] at hmul)]
  · have hMu : ¬ IsUnit M := fun h ↦ hM ((Matrix.isUnit_iff_isUnit_det M).mp h)
    rw [Matrix.inv_def, Ring.inverse_non_unit _ hM, zero_smul, Ring.inverse_non_unit _ hMu]

private lemma hasFDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    HasFDerivAt (Inv.inv : Matrix n n ℝ → Matrix n n ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hring : HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) (u : Matrix n n ℝ) :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv_eq : (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) = Ring.inverse :=
    funext fun M ↦ matrix_inv_eq_ringInverse M
  have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = A⁻¹ := by
    rw [← hu, matrix_inv_eq_ringInverse, Ring.inverse_unit]
  rw [← hu_inv, ← hu, hinv_eq]; exact hring

private lemma hasFDerivAt_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Finite m] [Finite n]
    {M : E → Matrix m n ℝ} {M' : E →L[ℝ] Matrix m n ℝ} {θ : E}
    (hM : HasFDerivAt M M' θ) (a : m) (b : n) :
    HasFDerivAt (fun x ↦ M x a b)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) a).comp M')) θ := by
  cases nonempty_fintype m; cases nonempty_fintype n
  let projRow : Matrix m n ℝ →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) a
  let projCol : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b
  exact HasFDerivAt.comp (g := fun M₀ : Matrix m n ℝ ↦ M₀ a b) (f := M) θ
    (projCol.hasFDerivAt.comp (M θ) projRow.hasFDerivAt) hM

private lemma differentiableAt_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Finite m] [Finite n]
    {M : E → Matrix m n ℝ} {θ : E} (hM : DifferentiableAt ℝ M θ) (a : m) (b : n) :
    DifferentiableAt ℝ (fun x ↦ M x a b) θ :=
  (hasFDerivAt_matrix_entry hM.hasFDerivAt a b).differentiableAt

private lemma fderiv_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Finite m] [Finite n]
    {M : E → Matrix m n ℝ} {θ : E} (hM : DifferentiableAt ℝ M θ) (a : m) (b : n) (v : E) :
    fderiv ℝ (fun x ↦ M x a b) θ v = (fderiv ℝ M θ v) a b := by
  rw [(hasFDerivAt_matrix_entry hM.hasFDerivAt a b).fderiv]; rfl

private lemma hasFDerivAt_of_entries_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {P : E → Matrix n n ℝ} {θ : E} (hP : DifferentiableAt ℝ P θ) :
    HasFDerivAt P
      (∑ i : n, ∑ j : n,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp
          (fderiv ℝ (fun x ↦ P x i j) θ)) θ := by
  have hsum : P = fun x ↦ ∑ i : n, ∑ j : n, P x i j • Matrix.single i j (1 : ℝ) := by
    ext x a b; nth_rw 1 [Matrix.matrix_eq_sum_single (P x)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  nth_rw 1 [hsum]
  have hentry : ∀ i j : n, HasFDerivAt (fun x ↦ P x i j • Matrix.single i j (1 : ℝ))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp
          (fderiv ℝ (fun x ↦ P x i j) θ)) θ := fun i j ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).hasFDerivAt.comp θ
      (differentiableAt_matrix_entry hP i j).hasFDerivAt
  have hinner : ∀ i : n, HasFDerivAt (fun x ↦ ∑ j : n, P x i j • Matrix.single i j (1 : ℝ))
        (∑ j : n, ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp
          (fderiv ℝ (fun x ↦ P x i j) θ)) θ := fun i ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hentry i j
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hinner i

private lemma fderiv_matrix_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {P : E → Matrix n n ℝ} {θ : E} (hP : DifferentiableAt ℝ P θ)
    (hdet : IsUnit (P θ).det) (v : E) :
    fderiv ℝ (fun x ↦ (P x)⁻¹) θ v = -((P θ)⁻¹ * fderiv ℝ P θ v * (P θ)⁻¹) := by
  let idLin : (Matrix n n ℝ) →ₗ[ℝ] (Matrix n n ℝ) := LinearMap.id
  let idCLM : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n ℝ) instTopologicalSpaceMatrix
      Matrix.addCommMonoid (Matrix n n ℝ) _ _ Matrix.module _ :=
    ⟨idLin, idLin.continuous_of_finiteDimensional⟩
  have hPOp := idCLM.hasFDerivAt.comp θ (hasFDerivAt_of_entries_pi hP)
  have hc := ((hasFDerivAt_matrix_inv hdet).comp θ hPOp).fderiv
  rw [DFunLike.ext_iff] at hc; refine (hc v).trans ?_
  change (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (P θ)⁻¹ (P θ)⁻¹)
    (idCLM ((∑ i : n, ∑ j : n,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp
        (fderiv ℝ (fun x ↦ P x i j) θ)) v)) = -((P θ)⁻¹ * fderiv ℝ P θ v * (P θ)⁻¹)
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  refine congrArg Neg.neg (congrArg (fun M ↦ (P θ)⁻¹ * M * (P θ)⁻¹) ?_); ext a b
  change ((∑ i : n, ∑ j : n,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp
        (fderiv ℝ (fun x ↦ P x i j) θ)) v) a b = (fderiv ℝ P θ v) a b
  simp only [sum_apply, Matrix.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum_eval : ∀ f : n → n → ℝ,
      (∑ i : n, ∑ j : n, if i = a ∧ j = b then f i j else 0) = f a b := fun f ↦ by
    rw [Finset.sum_eq_single a _ (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single b _ (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    · simp
    · intro j _ hj; simp [hj]
    · intro i _ hi; simp [hi]
  rw [hsum_eval (fun i j ↦ fderiv ℝ (fun x ↦ P x i j) θ v)]
  exact fderiv_matrix_entry hP a b v

private lemma contDiffAt_matrix_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] {P : E → Matrix n n ℝ} {θ : E} {k : WithTop ℕ∞}
    (hP : ContDiffAt ℝ k P θ) (hdet : IsUnit (P θ).det) :
    ContDiffAt ℝ k (fun x ↦ (P x)⁻¹) θ := by
  have hinv_eq : (fun x ↦ (P x)⁻¹) = fun x ↦ Ring.inverse (P x) :=
    funext fun x ↦ matrix_inv_eq_ringInverse (P x)
  rw [hinv_eq]; exact hP.inverse ((Matrix.isUnit_iff_isUnit_det (P θ)).mpr hdet)

private lemma contDiffAt_differentiableAt_fderiv_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {θ : E} (hf : ContDiffAt ℝ 2 f θ) (v : E) :
    DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x v) θ := by
  have hf'2 : ContDiffAt ℝ ((1 : ℕ) + 1) f θ := hf
  rw [contDiffAt_succ_iff_hasFDerivAt] at hf'2
  obtain ⟨f', ⟨u, hu, hder⟩, hf'⟩ := hf'2
  have hcongr : fderiv ℝ f =ᶠ[𝓝 θ] f' :=
    Filter.eventuallyEq_of_mem hu fun x hx ↦ (hder x hx).fderiv
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) θ := hf'.congr_of_eventuallyEq hcongr
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) θ := hfd1.differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ F v).differentiableAt.comp θ hdiff

private lemma fderiv_matrix_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] {M : E → Matrix n n ℝ} {θ : E} (hM : DifferentiableAt ℝ M θ) (v : E) :
    fderiv ℝ (fun x ↦ Matrix.trace (M x)) θ v = Matrix.trace (fderiv ℝ M θ v) := by
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := ⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩
  have hc : HasFDerivAt (trCLM ∘ M) (trCLM.comp (fderiv ℝ M θ)) θ :=
    trCLM.hasFDerivAt.comp θ hM.hasFDerivAt
  change fderiv ℝ (trCLM ∘ M) θ v = trCLM (fderiv ℝ M θ v)
  rw [hc.fderiv]
  rfl

private lemma differentiableAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] {A B : E → Matrix n n ℝ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) (hB : DifferentiableAt ℝ B θ) :
    DifferentiableAt ℝ (fun x ↦ A x * B x) θ := by
  let hbil := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).isBoundedBilinearMap
  exact ((hbil.hasFDerivAt (A θ, B θ)).comp θ
    (hA.hasFDerivAt.prodMk hB.hasFDerivAt)).differentiableAt

private lemma fderiv_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] {A B : E → Matrix n n ℝ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) (hB : DifferentiableAt ℝ B θ) (v : E) :
    fderiv ℝ (fun x ↦ A x * B x) θ v = fderiv ℝ A θ v * B θ + A θ * fderiv ℝ B θ v := by
  let hbil := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).isBoundedBilinearMap
  have hc := ((hbil.hasFDerivAt (A θ, B θ)).comp θ
    (hA.hasFDerivAt.prodMk hB.hasFDerivAt)).fderiv
  rw [DFunLike.ext_iff] at hc
  refine (hc v).trans ?_
  simp only [ContinuousLinearMap.comp_apply, hbil.deriv_apply, add_comm]
  rfl

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {θ : E} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (v : E) :
    fderiv ℝ (fun x ↦ f x * g x) θ v = fderiv ℝ f θ v * g θ + f θ * fderiv ℝ g θ v := by
  change fderiv ℝ (f * g) θ v = fderiv ℝ f θ v * g θ + f θ * fderiv ℝ g θ v
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {θ : E} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (v : E) :
    fderiv ℝ (fun x ↦ f x + g x) θ v = fderiv ℝ f θ v + fderiv ℝ g θ v := by
  change fderiv ℝ (f + g) θ v = fderiv ℝ f θ v + fderiv ℝ g θ v
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, add_apply]

private lemma fderiv_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {θ : E} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (v : E) :
    fderiv ℝ (fun x ↦ f x - g x) θ v = fderiv ℝ f θ v - fderiv ℝ g θ v := by
  change fderiv ℝ (f - g) θ v = fderiv ℝ f θ v - fderiv ℝ g θ v
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma fderiv_neg_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {θ : E} (hf : DifferentiableAt ℝ f θ) (v : E) :
    fderiv ℝ (fun x ↦ -f x) θ v = -fderiv ℝ f θ v := by
  change fderiv ℝ (-f) θ v = -fderiv ℝ f θ v
  rw [hf.hasFDerivAt.neg.fderiv, neg_apply]

private lemma fderiv_const_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ : E} (c : ℝ) (hf : DifferentiableAt ℝ f θ) (v : E) :
    fderiv ℝ (fun x ↦ c * f x) θ v = c * fderiv ℝ f θ v := by
  rw [(hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

private lemma fderiv_const_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {θ : E} (c : ℝ) (hf : DifferentiableAt ℝ f θ) (v : E) :
    fderiv ℝ (fun x ↦ c - f x) θ v = -fderiv ℝ f θ v := by
  change fderiv ℝ ((fun _ ↦ c) - f) θ v = -fderiv ℝ f θ v
  rw [((hasFDerivAt_const c θ).sub hf.hasFDerivAt).fderiv, sub_apply, zero_apply, zero_sub]

end CalculusHelpers

section GaussianExpectations

private lemma memLp_coord_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y a) p (multivariateGaussian μ P) :=
  IsGaussian.memLp_dual (multivariateGaussian μ P) (coordCLM a) p hp

private lemma integrable_coord_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y a) (multivariateGaussian μ P) :=
  (memLp_coord_general μ P a 1 (by simp)).integrable le_rfl

private lemma integrable_coord_sub_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y a - μ a) (multivariateGaussian μ P) :=
  (integrable_coord_general μ P a).sub (integrable_const (μ a))

private lemma integrable_coord_sub_mul_general {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (y a - μ a) * (y b - μ b))
      (multivariateGaussian μ P) := by
  have ha : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y a - μ a) 2 (multivariateGaussian μ P) :=
    (memLp_coord_general μ P a 2 (by simp)).sub (memLp_const (μ a))
  have hb : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y b - μ b) 2 (multivariateGaussian μ P) :=
    (memLp_coord_general μ P b 2 (by simp)).sub (memLp_const (μ b))
  exact ha.integrable_mul hb

private lemma integral_coord_sub_eq_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    (∫ y : EuclideanSpace ℝ (Fin d), (y a - μ a) ∂multivariateGaussian μ P) = 0 := by
  rw [integral_sub (integrable_coord_general μ P a) (integrable_const (μ a)),
    TauCeti.Probability.integral_eval_multivariateGaussian μ P a, integral_const, probReal_univ,
    one_smul, sub_self]

private lemma integral_coord_sub_mul_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) (a b : Fin d) :
    (∫ y : EuclideanSpace ℝ (Fin d), (y a - μ a) * (y b - μ b) ∂multivariateGaussian μ P) =
      P a b := by
  have hcov := covariance_eval_multivariateGaussian (μ := μ) hP a b
  rw [covariance_eq_sub (memLp_coord_general μ P a 2 (by simp))
    (memLp_coord_general μ P b 2 (by simp))] at hcov
  have ha : (multivariateGaussian μ P)[fun y : EuclideanSpace ℝ (Fin d) ↦ y a] = μ a :=
    TauCeti.Probability.integral_eval_multivariateGaussian μ P a
  have hb : (multivariateGaussian μ P)[fun y : EuclideanSpace ℝ (Fin d) ↦ y b] = μ b :=
    TauCeti.Probability.integral_eval_multivariateGaussian μ P b
  have hab_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y a * y b)
      (multivariateGaussian μ P) :=
    (memLp_coord_general μ P a 2 (by simp)).integrable_mul
      (memLp_coord_general μ P b 2 (by simp))
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y a * y b - μ a * y b)
      (multivariateGaussian μ P) :=
    hab_int.sub ((integrable_coord_general μ P b).const_mul (μ a))
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y a * y b - μ a * y b - y a * μ b)
      (multivariateGaussian μ P) :=
    h1.sub ((integrable_coord_general μ P a).mul_const (μ b))
  have hexp : (∫ y : EuclideanSpace ℝ (Fin d), (y a - μ a) * (y b - μ b)
      ∂multivariateGaussian μ P) =
      ∫ y : EuclideanSpace ℝ (Fin d),
        (y a * y b - μ a * y b - y a * μ b) + μ a * μ b ∂multivariateGaussian μ P := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  rw [hexp, integral_add h2 (integrable_const _), integral_sub h1
      ((integrable_coord_general μ P a).mul_const (μ b)),
    integral_sub hab_int ((integrable_coord_general μ P b).const_mul (μ a)),
    integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
  rw [← hcov, ha, hb]
  simp only [Pi.mul_apply]
  ring

end GaussianExpectations

section CrossDerivative

/-- Expected negative mixed second derivative with respect to `θ` and `y` under
`y ~ multivariateGaussian (μ θ) (P θ)` equals `-(jacobianMatrix μ θ)ᵀ * (P θ)⁻¹` (Eq. 17). -/
theorem expected_neg_crossFDeriv_gaussianLogPdf {d₁ d₂ : ℕ}
    {μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ}
    {θ : EuclideanSpace ℝ (Fin d₁)}
    (hμ : DifferentiableAt ℝ μ θ) (hP : DifferentiableAt ℝ P θ)
    (hPpos : (P θ).PosDef) (i : Fin d₁) (j : Fin d₂) :
    (∫ y : EuclideanSpace ℝ (Fin d₂),
        -fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ x) (P x) z) y (basisVec d₂ j))
          θ (basisVec d₁ i)
        ∂multivariateGaussian (μ θ) (P θ)) =
      (-(jacobianMatrix μ θ)ᵀ * (P θ)⁻¹) i j := by
  have hPsymm : (P θ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPpos.isHermitian
  have hPinv_symm : (P θ)⁻¹.IsSymm := isSymm_inv_of_isSymm hPsymm
  have hdet : IsUnit (P θ).det := isUnit_det_of_posDef hPpos
  have hA_diff : DifferentiableAt ℝ (fun x ↦ (P x)⁻¹) θ :=
    ((hasFDerivAt_matrix_inv hdet).comp θ hP.hasFDerivAt).differentiableAt
  have hμa_diff : ∀ a : Fin d₂, DifferentiableAt ℝ (fun x ↦ μ x a) θ := fun a ↦
    (coordCLM a).differentiableAt.comp θ hμ
  let v := basisVec d₁ i
  let A' := fderiv ℝ (fun x ↦ (P x)⁻¹) θ v
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin d₂),
      -fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ x) (P x) z) y (basisVec d₂ j))
        θ v =
        (∑ b : Fin d₂, ((1 / 2 : ℝ) * (A' j b + A' b j)) * (y b - μ θ b)) -
          ∑ b : Fin d₂, jacobianMatrix μ θ b i * (P θ)⁻¹ j b := by
    intro y
    have hinner : (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ x) (P x) z) y (basisVec d₂ j)) =
        fun x ↦ -(1 / 2 : ℝ) * ∑ b : Fin d₂, ((P x)⁻¹ j b + (P x)⁻¹ b j) * (y b - μ x b) := by
      ext x
      exact fderiv_gaussianLogPdf_y_basisVec_general (μ x) (P x) y j
    rw [hinner]
    have hterm_diff : ∀ b : Fin d₂,
        DifferentiableAt ℝ (fun x ↦ ((P x)⁻¹ j b + (P x)⁻¹ b j) * (y b - μ x b)) θ := fun b ↦
      ((differentiableAt_matrix_entry hA_diff j b).add
        (differentiableAt_matrix_entry hA_diff b j)).mul
        ((differentiableAt_const (y b)).sub (hμa_diff b))
    have hterm_fderiv : ∀ b : Fin d₂,
        fderiv ℝ (fun x ↦ ((P x)⁻¹ j b + (P x)⁻¹ b j) * (y b - μ x b)) θ v =
          (A' j b + A' b j) * (y b - μ θ b) +
            ((P θ)⁻¹ j b + (P θ)⁻¹ b j) * (-jacobianMatrix μ θ b i) := by
      intro b
      have h1 : DifferentiableAt ℝ (fun x ↦ (P x)⁻¹ j b + (P x)⁻¹ b j) θ :=
        (differentiableAt_matrix_entry hA_diff j b).add
          (differentiableAt_matrix_entry hA_diff b j)
      have h2 : DifferentiableAt ℝ (fun x ↦ y b - μ x b) θ :=
        (differentiableAt_const (y b)).sub (hμa_diff b)
      rw [fderiv_mul_apply h1 h2 v,
        fderiv_add_apply (differentiableAt_matrix_entry hA_diff j b)
          (differentiableAt_matrix_entry hA_diff b j) v,
        fderiv_matrix_entry hA_diff j b v, fderiv_matrix_entry hA_diff b j v,
        fderiv_const_sub_apply (y b) (hμa_diff b) v]
      rfl
    have hsum_fderiv :
        fderiv ℝ (fun x ↦ ∑ b : Fin d₂, ((P x)⁻¹ j b + (P x)⁻¹ b j) * (y b - μ x b)) θ v =
          ∑ b : Fin d₂, ((A' j b + A' b j) * (y b - μ θ b) +
            ((P θ)⁻¹ j b + (P θ)⁻¹ b j) * (-jacobianMatrix μ θ b i)) := by
      rw [fderiv_fun_sum fun b _ ↦ hterm_diff b, sum_apply]
      exact Finset.sum_congr rfl fun b _ ↦ hterm_fderiv b
    rw [fderiv_const_mul_apply (-(1 / 2 : ℝ))
        (DifferentiableAt.fun_sum fun b _ ↦ hterm_diff b) v,
      hsum_fderiv]
    have hsym_sum :
        (∑ b : Fin d₂, ((P θ)⁻¹ j b + (P θ)⁻¹ b j) * (-jacobianMatrix μ θ b i)) =
          -2 * ∑ b : Fin d₂, jacobianMatrix μ θ b i * (P θ)⁻¹ j b := by
      simp_rw [fun b ↦ hPinv_symm.apply b j]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hsum1 :
        -(-(1 / 2 : ℝ) * ∑ b : Fin d₂, (A' j b + A' b j) * (y b - μ θ b)) =
          ∑ b : Fin d₂, ((1 / 2 : ℝ) * (A' j b + A' b j)) * (y b - μ θ b) := by
      rw [neg_mul, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [Finset.sum_add_distrib, hsym_sum, mul_add, neg_add, hsum1]
    ring
  rw [integral_congr_ae (ae_of_all _ hpoint)]
  have hint1 : Integrable
      (fun y : EuclideanSpace ℝ (Fin d₂) ↦
        ∑ b : Fin d₂, ((1 / 2 : ℝ) * (A' j b + A' b j)) * (y b - μ θ b))
      (multivariateGaussian (μ θ) (P θ)) :=
    integrable_finsetSum _ fun b _ ↦ (integrable_coord_sub_general (μ θ) (P θ) b).const_mul _
  rw [integral_sub hint1 (integrable_const _),
    integral_finsetSum _ fun b _ ↦ (integrable_coord_sub_general (μ θ) (P θ) b).const_mul _]
  simp_rw [integral_const_mul, integral_coord_sub_eq_zero, mul_zero]
  have hsum0 : (∑ _ : Fin d₂, (0 : ℝ)) = 0 := Finset.sum_const_zero
  rw [hsum0, integral_const, probReal_univ, one_smul, zero_sub]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hPinv_symm.apply j b]
  ring

end CrossDerivative

section SlepianBangs

/-- Slepian–Bangs Fisher Information Matrix (Eq. 16 and second term of Eq. 18, Kay 1993) for a
parameterized multivariate Gaussian family `N(μ(θ), P(θ))`:
`I(θ)_{i,j} = (∂μ/∂θ_i)ᵀ P(θ)⁻¹ (∂μ/∂θ_j) + (1/2) tr(P(θ)⁻¹ (∂P/∂θ_i) P(θ)⁻¹ (∂P/∂θ_j))`. -/
noncomputable def slepianBangsFIM {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) : Matrix (Fin d₁) (Fin d₁) ℝ :=
  Matrix.of fun i j ↦
    (∑ a : Fin d₂, ∑ b : Fin d₂,
      fderiv ℝ (fun x ↦ μ x a) θ (basisVec d₁ i) * (P θ)⁻¹ a b *
        fderiv ℝ (fun x ↦ μ x b) θ (basisVec d₁ j)) +
    (1 / 2 : ℝ) * Matrix.trace
      ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j))

/-- Unfolding lemma for `slepianBangsFIM`. -/
theorem slepianBangsFIM_def {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) :
    slepianBangsFIM μ P θ =
      Matrix.of fun i j ↦
        (∑ a : Fin d₂, ∑ b : Fin d₂,
          fderiv ℝ (fun x ↦ μ x a) θ (basisVec d₁ i) * (P θ)⁻¹ a b *
            fderiv ℝ (fun x ↦ μ x b) θ (basisVec d₁ j)) +
        (1 / 2 : ℝ) * Matrix.trace
          ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j)) :=
  rfl

@[simp]
theorem slepianBangsFIM_apply {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (i j : Fin d₁) :
    slepianBangsFIM μ P θ i j =
      (∑ a : Fin d₂, ∑ b : Fin d₂,
        fderiv ℝ (fun x ↦ μ x a) θ (basisVec d₁ i) * (P θ)⁻¹ a b *
          fderiv ℝ (fun x ↦ μ x b) θ (basisVec d₁ j)) +
      (1 / 2 : ℝ) * Matrix.trace
        ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j)) :=
  rfl

/-- Explicit outer-product expansion of `slepianBangsFIM` matching Eq. (16) and Eq. (18):
`I(θ) = ∑_i ∑_j I(θ)_{i,j} • (e_i e_jᵀ)`. -/
theorem slepianBangsFIM_eq_outer_sum {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) :
    slepianBangsFIM μ P θ =
      ∑ i : Fin d₁, ∑ j : Fin d₁, (slepianBangsFIM μ P θ i j) • basisOuter i j := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, basisOuter_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_comm]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Symmetry of the Slepian–Bangs Fisher information matrix whenever `P(θ)` is symmetric. -/
theorem slepianBangsFIM_isSymm {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (hP : (P θ).IsSymm) :
    (slepianBangsFIM μ P θ).IsSymm := by
  have hPinv : (P θ)⁻¹.IsSymm := isSymm_inv_of_isSymm hP
  ext i j
  simp only [Matrix.transpose_apply, slepianBangsFIM_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hPinv.apply b a]
    ring
  · congr 1
    calc
      Matrix.trace
          ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i))
          = Matrix.trace
              (((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j)) *
                ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace
            (((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i)) *
              ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j))) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace
            ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j)) := by
          simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of the Slepian–Bangs Fisher information matrix when `P(θ) ≻ 0` and
each directional derivative `∂P/∂θ_i` is symmetric. -/
theorem slepianBangsFIM_posSemidef {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (hP : (P θ).PosDef)
    (hP' : ∀ i : Fin d₁, (fderiv ℝ P θ (basisVec d₁ i)).IsSymm) :
    (slepianBangsFIM μ P θ).PosSemidef := by
  let A := (P θ)⁻¹
  let F := (jacobianMatrix μ θ)ᵀ
  let S : Fin d₁ → Matrix (Fin d₂) (Fin d₂) ℝ := fun i ↦ fderiv ℝ P θ (basisVec d₁ i)
  have hA : A.PosSemidef := hP.inv.posSemidef
  have hsplit : slepianBangsFIM μ P θ =
      F * A * Fᵀ + (1 / 2 : ℝ) • Matrix.of fun i j ↦ Matrix.trace (S i * A * S j * A) := by
    ext i j
    simp only [slepianBangsFIM_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply, smul_eq_mul, F, A, S]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
    · congr 1
      calc
        Matrix.trace ((P θ)⁻¹ * S i * (P θ)⁻¹ * S j)
            = Matrix.trace (((P θ)⁻¹ * S i * (P θ)⁻¹) * S j) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (S j * ((P θ)⁻¹ * S i * (P θ)⁻¹)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((S j * (P θ)⁻¹) * (S i * (P θ)⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((S i * (P θ)⁻¹) * (S j * (P θ)⁻¹)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (S i * (P θ)⁻¹ * S j * (P θ)⁻¹) := by simp only [Matrix.mul_assoc]
  rw [hsplit]
  exact (posSemidef_mul_mul_transpose hA F).add
    ((posSemidef_trace_gram hA S hP').smul (by norm_num))

private lemma fderiv_log_det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {P : E → Matrix n n ℝ} {x : E} (hP : DifferentiableAt ℝ P x)
    (hdet : (P x).det ≠ 0) (v : E) :
    fderiv ℝ (fun z ↦ Real.log (P z).det) x v = Matrix.trace ((P x)⁻¹ * fderiv ℝ P x v) := by
  have hunit : IsUnit (P x).det := isUnit_iff_ne_zero.mpr hdet
  have hdet_fderiv : HasFDerivAt (fun z ↦ (P z).det)
      (((P x).det •
        (⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix n n ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (P x)⁻¹)).comp (fderiv ℝ P x)) x :=
    (Matrix.hasFDerivAt_det hunit).comp x hP.hasFDerivAt
  have hlog := (Real.hasDerivAt_log hdet).comp_hasFDerivAt x hdet_fderiv
  change fderiv ℝ (Real.log ∘ fun z ↦ (P z).det) x v = Matrix.trace ((P x)⁻¹ * fderiv ℝ P x v)
  rw [hlog.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change (P x).det⁻¹ * ((P x).det * Matrix.trace ((P x)⁻¹ * fderiv ℝ P x v)) =
    Matrix.trace ((P x)⁻¹ * fderiv ℝ P x v)
  exact inv_mul_cancel_left₀ hdet _

private lemma fderiv_gaussianLogPdf_param_at {d₁ d₂ : ℕ}
    {μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)}
    (hμ : DifferentiableAt ℝ μ x) (hP : DifferentiableAt ℝ P x)
    (hdet : (P x).det ≠ 0) (y : EuclideanSpace ℝ (Fin d₂))
    (v : EuclideanSpace ℝ (Fin d₁)) :
    fderiv ℝ (fun z ↦ gaussianLogPdf (μ z) (P z) y) x v =
      -(1 / 2 : ℝ) * Matrix.trace ((P x)⁻¹ * fderiv ℝ P x v) -
        (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
          ((-fderiv ℝ (fun z ↦ μ z a) x v) * (P x)⁻¹ a b * (y b - μ x b) +
            (y a - μ x a) * (fderiv ℝ (fun z ↦ (P z)⁻¹) x v a b) * (y b - μ x b) +
            (y a - μ x a) * (P x)⁻¹ a b * (-fderiv ℝ (fun z ↦ μ z b) x v)) := by
  have hunit : IsUnit (P x).det := isUnit_iff_ne_zero.mpr hdet
  have hA_diff : DifferentiableAt ℝ (fun z ↦ (P z)⁻¹) x :=
    ((hasFDerivAt_matrix_inv hunit).comp x hP.hasFDerivAt).differentiableAt
  have hμa_diff : ∀ a : Fin d₂, DifferentiableAt ℝ (fun z ↦ μ z a) x := fun a ↦
    (coordCLM a).differentiableAt.comp x hμ
  have hlog_diff : DifferentiableAt ℝ (fun z ↦ Real.log (P z).det) x :=
    ((Matrix.differentiable_det (P x)).comp x hP).log hdet
  have hterm_diff : ∀ a b : Fin d₂,
      DifferentiableAt ℝ (fun z ↦ (y a - μ z a) * (P z)⁻¹ a b * (y b - μ z b)) x := fun a b ↦
    (((differentiableAt_const (y a)).sub (hμa_diff a)).mul
      (differentiableAt_matrix_entry hA_diff a b)).mul
      ((differentiableAt_const (y b)).sub (hμa_diff b))
  have hquad_diff : DifferentiableAt ℝ
      (fun z ↦ ∑ a : Fin d₂, ∑ b : Fin d₂, (y a - μ z a) * (P z)⁻¹ a b * (y b - μ z b)) x :=
    DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm_diff a b
  have hterm_fderiv : ∀ a b : Fin d₂,
      fderiv ℝ (fun z ↦ (y a - μ z a) * (P z)⁻¹ a b * (y b - μ z b)) x v =
        (-fderiv ℝ (fun z ↦ μ z a) x v) * (P x)⁻¹ a b * (y b - μ x b) +
          (y a - μ x a) * (fderiv ℝ (fun z ↦ (P z)⁻¹) x v a b) * (y b - μ x b) +
          (y a - μ x a) * (P x)⁻¹ a b * (-fderiv ℝ (fun z ↦ μ z b) x v) := by
    intro a b
    have h1 : DifferentiableAt ℝ (fun z ↦ y a - μ z a) x :=
      (differentiableAt_const (y a)).sub (hμa_diff a)
    have h2 : DifferentiableAt ℝ (fun z ↦ (P z)⁻¹ a b) x :=
      differentiableAt_matrix_entry hA_diff a b
    have h3 : DifferentiableAt ℝ (fun z ↦ y b - μ z b) x :=
      (differentiableAt_const (y b)).sub (hμa_diff b)
    rw [fderiv_mul_apply (h1.fun_mul h2) h3 v, fderiv_mul_apply h1 h2 v,
      fderiv_const_sub_apply (y a) (hμa_diff a) v,
      fderiv_const_sub_apply (y b) (hμa_diff b) v,
      fderiv_matrix_entry hA_diff a b v]
    ring
  have hquad_fderiv :
      fderiv ℝ (fun z ↦ ∑ a : Fin d₂, ∑ b : Fin d₂, (y a - μ z a) * (P z)⁻¹ a b * (y b - μ z b))
        x v =
        ∑ a : Fin d₂, ∑ b : Fin d₂,
          ((-fderiv ℝ (fun z ↦ μ z a) x v) * (P x)⁻¹ a b * (y b - μ x b) +
            (y a - μ x a) * (fderiv ℝ (fun z ↦ (P z)⁻¹) x v a b) * (y b - μ x b) +
            (y a - μ x a) * (P x)⁻¹ a b * (-fderiv ℝ (fun z ↦ μ z b) x v)) := by
    rw [fderiv_fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm_diff a b,
      sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fderiv_fun_sum fun b _ ↦ hterm_diff a b, sum_apply]
    exact Finset.sum_congr rfl fun b _ ↦ hterm_fderiv a b
  have hfun : (fun z ↦ gaussianLogPdf (μ z) (P z) y) =
      fun z ↦ -(d₂ / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (P z).det -
        (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂, (y a - μ z a) * (P z)⁻¹ a b * (y b - μ z b) :=
    funext fun z ↦ gaussianLogPdf_def (μ z) (P z) y
  rw [hfun,
    fderiv_sub_apply ((differentiableAt_const _).fun_sub (hlog_diff.const_mul (1 / 2 : ℝ)))
      (hquad_diff.const_mul (1 / 2 : ℝ)) v,
    fderiv_const_sub_apply (-(d₂ / 2 : ℝ) * Real.log (2 * Real.pi))
      (hlog_diff.const_mul (1 / 2 : ℝ)) v,
    fderiv_const_mul_apply (1 / 2 : ℝ) hlog_diff v,
    fderiv_const_mul_apply (1 / 2 : ℝ) hquad_diff v,
    fderiv_log_det_comp hP hdet v, hquad_fderiv]
  ring

private lemma trace_secondFDeriv_inv_mul {d₁ d₂ : ℕ}
    {P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ}
    {θ : EuclideanSpace ℝ (Fin d₁)}
    (hP : ContDiffAt ℝ 2 P θ) (hdet : IsUnit (P θ).det)
    (vi vj : EuclideanSpace ℝ (Fin d₁)) :
    Matrix.trace
        (fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ (P z)⁻¹) x vi) θ vj * P θ) =
      2 * Matrix.trace ((P θ)⁻¹ * fderiv ℝ P θ vi * (P θ)⁻¹ * fderiv ℝ P θ vj) -
        Matrix.trace ((P θ)⁻¹ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) := by
  let invP : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ := fun x ↦ (P x)⁻¹
  have hP1 : ContDiffAt ℝ 1 P θ := hP.of_le (by norm_num)
  have hP_diff : DifferentiableAt ℝ P θ := hP1.differentiableAt one_ne_zero
  have hS_diff : DifferentiableAt ℝ (fun x ↦ fderiv ℝ P x vi) θ :=
    contDiffAt_differentiableAt_fderiv_apply hP vi
  have hinvP2 : ContDiffAt ℝ 2 invP θ := contDiffAt_matrix_inv_comp hP hdet
  have hinvP_diff : DifferentiableAt ℝ invP θ :=
    (hinvP2.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdet_ne : (P θ).det ≠ 0 := hdet.ne_zero
  have hdet_nhds : ∀ᶠ x in 𝓝 θ, (P x).det ≠ 0 :=
    (Matrix.differentiable_det.continuous.continuousAt.comp hP.continuousAt).eventually_ne hdet_ne
  have hP_diff_nhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ P x := by
    have hf'2 : ContDiffAt ℝ ((1 : ℕ) + 1) P θ := hP
    rw [contDiffAt_succ_iff_hasFDerivAt] at hf'2
    obtain ⟨f', ⟨u, hu, hder⟩, _⟩ := hf'2
    exact Filter.eventually_of_mem hu fun x hx ↦ (hder x hx).differentiableAt
  have hev : (fun x ↦ fderiv ℝ invP x vi) =ᶠ[𝓝 θ]
      fun x ↦ -(invP x * fderiv ℝ P x vi * invP x) := by
    filter_upwards [hdet_nhds, hP_diff_nhds] with x hx_det hx_diff
    exact fderiv_matrix_inv_comp hx_diff (isUnit_iff_ne_zero.mpr hx_det) vi
  have hprod_diff : DifferentiableAt ℝ (fun x ↦ invP x * fderiv ℝ P x vi * invP x) θ :=
    differentiableAt_matrix_mul (differentiableAt_matrix_mul hinvP_diff hS_diff) hinvP_diff
  have hneg_fd := hprod_diff.hasFDerivAt.neg.fderiv
  rw [DFunLike.ext_iff] at hneg_fd
  have hneg_vj : fderiv ℝ (fun x ↦ -(invP x * fderiv ℝ P x vi * invP x)) θ vj =
      -(fderiv ℝ (fun x ↦ invP x * fderiv ℝ P x vi * invP x) θ vj) := hneg_fd vj
  have hA'' : fderiv ℝ (fun x ↦ fderiv ℝ invP x vi) θ vj =
      -(fderiv ℝ invP θ vj * fderiv ℝ P θ vi * invP θ +
        invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj * invP θ +
        invP θ * fderiv ℝ P θ vi * fderiv ℝ invP θ vj) := by
    rw [hev.fderiv_eq, hneg_vj,
      fderiv_matrix_mul (differentiableAt_matrix_mul hinvP_diff hS_diff) hinvP_diff vj,
      fderiv_matrix_mul hinvP_diff hS_diff vj, add_mul]
  have hinv_right : invP θ * P θ = 1 := Matrix.nonsing_inv_mul (P θ) hdet
  have hA'_vj : fderiv ℝ invP θ vj = -(invP θ * fderiv ℝ P θ vj * invP θ) :=
    fderiv_matrix_inv_comp hP_diff hdet vj
  rw [hA'', hA'_vj]
  have hexp : -( -(invP θ * fderiv ℝ P θ vj * invP θ) * fderiv ℝ P θ vi * invP θ +
      invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj * invP θ +
      invP θ * fderiv ℝ P θ vi * -(invP θ * fderiv ℝ P θ vj * invP θ)) * P θ =
      (invP θ * fderiv ℝ P θ vj * invP θ * fderiv ℝ P θ vi) * (invP θ * P θ) -
        (invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) * (invP θ * P θ) +
        (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) * (invP θ * P θ) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg,
      neg_add, neg_neg]
  rw [hexp, hinv_right, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub]
  have hcyc : Matrix.trace (invP θ * fderiv ℝ P θ vj * invP θ * fderiv ℝ P θ vi) =
      Matrix.trace (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) := by
    calc
      Matrix.trace (invP θ * fderiv ℝ P θ vj * invP θ * fderiv ℝ P θ vi)
          = Matrix.trace ((invP θ * fderiv ℝ P θ vj) * (invP θ * fderiv ℝ P θ vi)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((invP θ * fderiv ℝ P θ vi) * (invP θ * fderiv ℝ P θ vj)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) := by
          simp only [Matrix.mul_assoc]
  rw [hcyc]
  ring

/-- **Slepian–Bangs theorem** (Eq. 16 & second term of Eq. 18, Kay 1993): for $C^2$ mean and
covariance functions $\mu(\theta), P(\theta)$ with $P(\theta) \succ 0$, the expectation under
$y \sim \mathcal{N}(\mu(\theta), P(\theta))$ of the negative parameter Hessian entry
$-\partial^2 \log p(y \mid \theta) / (\partial\theta_j \partial\theta_i)$ equals
`slepianBangsFIM μ P θ i j`. -/
theorem expected_neg_hessian_gaussianLogPdf_eq_slepianBangsFIM {d₁ d₂ : ℕ}
    {μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ}
    {θ : EuclideanSpace ℝ (Fin d₁)}
    (hμ : ContDiffAt ℝ 2 μ θ) (hP : ContDiffAt ℝ 2 P θ)
    (hPpos : (P θ).PosDef) (i j : Fin d₁) :
    (∫ y : EuclideanSpace ℝ (Fin d₂),
        -fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ z) (P z) y) x (basisVec d₁ i))
          θ (basisVec d₁ j)
        ∂multivariateGaussian (μ θ) (P θ)) =
      slepianBangsFIM μ P θ i j := by
  let vi := basisVec d₁ i
  let vj := basisVec d₁ j
  let invP : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ := fun x ↦ (P x)⁻¹
  have hPsymm : (P θ).IsSymm := Matrix.isHermitian_iff_isSymm.mp hPpos.isHermitian
  have hPinv_symm : (invP θ).IsSymm := isSymm_inv_of_isSymm hPsymm
  have hdet : IsUnit (P θ).det := isUnit_det_of_posDef hPpos
  have hdet_ne : (P θ).det ≠ 0 := hdet.ne_zero
  have hμ_diff : DifferentiableAt ℝ μ θ := (hμ.of_le (by norm_num)).differentiableAt one_ne_zero
  have hP_diff : DifferentiableAt ℝ P θ := (hP.of_le (by norm_num)).differentiableAt one_ne_zero
  have hS_diff : DifferentiableAt ℝ (fun x ↦ fderiv ℝ P x vi) θ :=
    contDiffAt_differentiableAt_fderiv_apply hP vi
  have hinvP2 : ContDiffAt ℝ 2 invP θ := contDiffAt_matrix_inv_comp hP hdet
  have hinvP_diff : DifferentiableAt ℝ invP θ :=
    (hinvP2.of_le (by norm_num)).differentiableAt one_ne_zero
  have hA'_diff : DifferentiableAt ℝ (fun x ↦ fderiv ℝ invP x vi) θ :=
    contDiffAt_differentiableAt_fderiv_apply hinvP2 vi
  have hμa2 : ∀ a : Fin d₂, ContDiffAt ℝ 2 (fun x ↦ μ x a) θ := fun a ↦
    (coordCLM a).contDiff.contDiffAt.comp θ hμ
  have hμa_diff : ∀ a : Fin d₂, DifferentiableAt ℝ (fun x ↦ μ x a) θ := fun a ↦
    ((hμa2 a).of_le (by norm_num)).differentiableAt one_ne_zero
  have hμa'_diff : ∀ a : Fin d₂, DifferentiableAt ℝ (fun x ↦ fderiv ℝ (fun z ↦ μ z a) x vi) θ :=
    fun a ↦ contDiffAt_differentiableAt_fderiv_apply (hμa2 a) vi
  have hdet_nhds : ∀ᶠ x in 𝓝 θ, (P x).det ≠ 0 :=
    (Matrix.differentiable_det.continuous.continuousAt.comp hP.continuousAt).eventually_ne hdet_ne
  have hμ_diff_nhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ μ x := by
    have hf'2 : ContDiffAt ℝ ((1 : ℕ) + 1) μ θ := hμ
    rw [contDiffAt_succ_iff_hasFDerivAt] at hf'2
    obtain ⟨f', ⟨u, hu, hder⟩, _⟩ := hf'2
    exact Filter.eventually_of_mem hu fun x hx ↦ (hder x hx).differentiableAt
  have hP_diff_nhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ P x := by
    have hf'2 : ContDiffAt ℝ ((1 : ℕ) + 1) P θ := hP
    rw [contDiffAt_succ_iff_hasFDerivAt] at hf'2
    obtain ⟨f', ⟨u, hu, hder⟩, _⟩ := hf'2
    exact Filter.eventually_of_mem hu fun x hx ↦ (hder x hx).differentiableAt
  let A'j := fderiv ℝ invP θ vj
  let A''ij := fderiv ℝ (fun x ↦ fderiv ℝ invP x vi) θ vj
  let μ'i : Fin d₂ → ℝ := fun a ↦ fderiv ℝ (fun z ↦ μ z a) θ vi
  let μ'j : Fin d₂ → ℝ := fun a ↦ fderiv ℝ (fun z ↦ μ z a) θ vj
  let μ''ij : Fin d₂ → ℝ := fun a ↦ fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ μ z a) x vi) θ vj
  let c0 : ℝ :=
    -(1 / 2 : ℝ) *
        Matrix.trace (A'j * fderiv ℝ P θ vi + invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) -
      ∑ a : Fin d₂, ∑ b : Fin d₂, μ'i a * invP θ a b * μ'j b
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin d₂),
      -fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ z) (P z) y) x vi) θ vj =
        (-c0) +
          (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
            ((-μ''ij a) * invP θ a b * (y b - μ θ b) +
              (-μ'i a) * A'j a b * (y b - μ θ b) +
              (-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
              (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b) +
              (y a - μ θ a) * A'j a b * (-μ'i b) +
              (y a - μ θ a) * invP θ a b * (-μ''ij b)) +
          (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
            A''ij a b * ((y a - μ θ a) * (y b - μ θ b)) := by
    intro y
    let g1 : EuclideanSpace ℝ (Fin d₁) → ℝ :=
      fun x ↦ -(1 / 2 : ℝ) * Matrix.trace (invP x * fderiv ℝ P x vi)
    let g2 : EuclideanSpace ℝ (Fin d₁) → ℝ :=
      fun x ↦ -(1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
        ((-fderiv ℝ (fun z ↦ μ z a) x vi) * invP x a b * (y b - μ x b) +
          (y a - μ x a) * (fderiv ℝ invP x vi a b) * (y b - μ x b) +
          (y a - μ x a) * invP x a b * (-fderiv ℝ (fun z ↦ μ z b) x vi))
    have hev : (fun x ↦ fderiv ℝ (fun z ↦ gaussianLogPdf (μ z) (P z) y) x vi) =ᶠ[𝓝 θ]
        fun x ↦ g1 x + g2 x := by
      filter_upwards [hμ_diff_nhds, hP_diff_nhds, hdet_nhds] with x hxμ hxP hxdet
      simpa [g1, g2, invP, sub_eq_add_neg] using
        fderiv_gaussianLogPdf_param_at hxμ hxP hxdet y vi
    have hg1_diff : DifferentiableAt ℝ g1 θ :=
      ((⟨Matrix.traceLinearMap (Fin d₂) ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix (Fin d₂) (Fin d₂) ℝ →L[ℝ] ℝ).differentiableAt.comp θ
        (differentiableAt_matrix_mul hinvP_diff hS_diff)).const_mul _
    have hg1_fd : fderiv ℝ g1 θ vj =
        -(1 / 2 : ℝ) *
          Matrix.trace
            (A'j * fderiv ℝ P θ vi + invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) := by
      have htr_diff : DifferentiableAt ℝ (fun x ↦ Matrix.trace (invP x * fderiv ℝ P x vi)) θ :=
        (⟨Matrix.traceLinearMap (Fin d₂) ℝ ℝ, continuous_id.matrix_trace⟩ :
          Matrix (Fin d₂) (Fin d₂) ℝ →L[ℝ] ℝ).differentiableAt.comp θ
          (differentiableAt_matrix_mul hinvP_diff hS_diff)
      rw [fderiv_const_mul_apply (-(1 / 2 : ℝ)) htr_diff vj,
        fderiv_matrix_trace (differentiableAt_matrix_mul hinvP_diff hS_diff) vj,
        fderiv_matrix_mul hinvP_diff hS_diff vj]
    have hterm_diff : ∀ a b : Fin d₂,
        DifferentiableAt ℝ (fun x ↦
          (-fderiv ℝ (fun z ↦ μ z a) x vi) * invP x a b * (y b - μ x b) +
            (y a - μ x a) * (fderiv ℝ invP x vi a b) * (y b - μ x b) +
            (y a - μ x a) * invP x a b * (-fderiv ℝ (fun z ↦ μ z b) x vi)) θ := by
      intro a b
      have h1 : DifferentiableAt ℝ (fun x ↦ (-fderiv ℝ (fun z ↦ μ z a) x vi) * invP x a b *
          (y b - μ x b)) θ :=
        (((hμa'_diff a).neg.mul (differentiableAt_matrix_entry hinvP_diff a b)).mul
          ((differentiableAt_const (y b)).sub (hμa_diff b)))
      have h2 : DifferentiableAt ℝ (fun x ↦ (y a - μ x a) * (fderiv ℝ invP x vi a b) *
          (y b - μ x b)) θ :=
        ((((differentiableAt_const (y a)).sub (hμa_diff a)).mul
          (differentiableAt_matrix_entry hA'_diff a b)).mul
          ((differentiableAt_const (y b)).sub (hμa_diff b)))
      have h3 : DifferentiableAt ℝ (fun x ↦ (y a - μ x a) * invP x a b *
          (-fderiv ℝ (fun z ↦ μ z b) x vi)) θ :=
        ((((differentiableAt_const (y a)).sub (hμa_diff a)).mul
          (differentiableAt_matrix_entry hinvP_diff a b)).mul (hμa'_diff b).neg)
      exact (h1.add h2).add h3
    have hg2_diff : DifferentiableAt ℝ g2 θ :=
      (DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        hterm_diff a b).const_mul _
    have hterm_fd : ∀ a b : Fin d₂,
        fderiv ℝ (fun x ↦
          (-fderiv ℝ (fun z ↦ μ z a) x vi) * invP x a b * (y b - μ x b) +
            (y a - μ x a) * (fderiv ℝ invP x vi a b) * (y b - μ x b) +
            (y a - μ x a) * invP x a b * (-fderiv ℝ (fun z ↦ μ z b) x vi)) θ vj =
          ((-μ''ij a) * invP θ a b * (y b - μ θ b) +
            (-μ'i a) * A'j a b * (y b - μ θ b) +
            (-μ'i a) * invP θ a b * (-μ'j b)) +
          ((-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
            (y a - μ θ a) * A''ij a b * (y b - μ θ b) +
            (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b)) +
          ((-μ'j a) * invP θ a b * (-μ'i b) +
            (y a - μ θ a) * A'j a b * (-μ'i b) +
            (y a - μ θ a) * invP θ a b * (-μ''ij b)) := by
      intro a b
      have ha1 : DifferentiableAt ℝ (fun x ↦ -fderiv ℝ (fun z ↦ μ z a) x vi) θ :=
        (hμa'_diff a).neg
      have ha2 : DifferentiableAt ℝ (fun x ↦ invP x a b) θ :=
        differentiableAt_matrix_entry hinvP_diff a b
      have ha3 : DifferentiableAt ℝ (fun x ↦ y b - μ x b) θ :=
        (differentiableAt_const (y b)).sub (hμa_diff b)
      have hb1 : DifferentiableAt ℝ (fun x ↦ y a - μ x a) θ :=
        (differentiableAt_const (y a)).sub (hμa_diff a)
      have hb2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ invP x vi a b) θ :=
        differentiableAt_matrix_entry hA'_diff a b
      have hc3 : DifferentiableAt ℝ (fun x ↦ -fderiv ℝ (fun z ↦ μ z b) x vi) θ :=
        (hμa'_diff b).neg
      have ht12 : DifferentiableAt ℝ (fun x ↦
          (-fderiv ℝ (fun z ↦ μ z a) x vi) * invP x a b * (y b - μ x b) +
            (y a - μ x a) * (fderiv ℝ invP x vi a b) * (y b - μ x b)) θ :=
        ((ha1.fun_mul ha2).fun_mul ha3).fun_add ((hb1.fun_mul hb2).fun_mul ha3)
      have ht3 : DifferentiableAt ℝ (fun x ↦
          (y a - μ x a) * invP x a b * (-fderiv ℝ (fun z ↦ μ z b) x vi)) θ :=
        (hb1.fun_mul ha2).fun_mul hc3
      rw [fderiv_add_apply ht12 ht3 vj,
        fderiv_add_apply ((ha1.fun_mul ha2).fun_mul ha3) ((hb1.fun_mul hb2).fun_mul ha3) vj,
        fderiv_mul_apply (ha1.fun_mul ha2) ha3 vj, fderiv_mul_apply ha1 ha2 vj,
        fderiv_mul_apply (hb1.fun_mul hb2) ha3 vj, fderiv_mul_apply hb1 hb2 vj,
        fderiv_mul_apply (hb1.fun_mul ha2) hc3 vj, fderiv_mul_apply hb1 ha2 vj,
        fderiv_neg_apply (hμa'_diff a) vj, fderiv_neg_apply (hμa'_diff b) vj,
        fderiv_const_sub_apply (y a) (hμa_diff a) vj,
        fderiv_const_sub_apply (y b) (hμa_diff b) vj,
        fderiv_matrix_entry hinvP_diff a b vj, fderiv_matrix_entry hA'_diff a b vj]
      dsimp [μ'i, μ'j, μ''ij, A'j, A''ij]
      ring
    have hg2_fd : fderiv ℝ g2 θ vj =
        -(1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
          (((-μ''ij a) * invP θ a b * (y b - μ θ b) +
            (-μ'i a) * A'j a b * (y b - μ θ b) +
            (-μ'i a) * invP θ a b * (-μ'j b)) +
          ((-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
            (y a - μ θ a) * A''ij a b * (y b - μ θ b) +
            (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b)) +
          ((-μ'j a) * invP θ a b * (-μ'i b) +
            (y a - μ θ a) * A'j a b * (-μ'i b) +
            (y a - μ θ a) * invP θ a b * (-μ''ij b))) := by
      rw [fderiv_const_mul_apply (-(1 / 2 : ℝ))
          (DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm_diff a b) vj,
        fderiv_fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm_diff a b, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [fderiv_fun_sum fun b _ ↦ hterm_diff a b, sum_apply]
      exact Finset.sum_congr rfl fun b _ ↦ hterm_fd a b
    have hconst_sym :
        (∑ a : Fin d₂, ∑ b : Fin d₂,
          ((-μ'i a) * invP θ a b * (-μ'j b) + (-μ'j a) * invP θ a b * (-μ'i b))) =
          2 * ∑ a : Fin d₂, ∑ b : Fin d₂, μ'i a * invP θ a b * μ'j b := by
      simp only [Finset.sum_add_distrib]
      have hswap : (∑ a : Fin d₂, ∑ b : Fin d₂, (-μ'j a) * invP θ a b * (-μ'i b)) =
          ∑ a : Fin d₂, ∑ b : Fin d₂, μ'i a * invP θ a b * μ'j b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hPinv_symm.apply a b]
        ring
      rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hev.fderiv_eq, fderiv_add_apply hg1_diff hg2_diff vj, hg1_fd, hg2_fd]
    have hlin_group :
        (∑ a : Fin d₂, ∑ b : Fin d₂,
          (((-μ''ij a) * invP θ a b * (y b - μ θ b) +
            (-μ'i a) * A'j a b * (y b - μ θ b) +
            (-μ'i a) * invP θ a b * (-μ'j b)) +
          ((-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
            (y a - μ θ a) * A''ij a b * (y b - μ θ b) +
            (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b)) +
          ((-μ'j a) * invP θ a b * (-μ'i b) +
            (y a - μ θ a) * A'j a b * (-μ'i b) +
            (y a - μ θ a) * invP θ a b * (-μ''ij b)))) =
        (∑ a : Fin d₂, ∑ b : Fin d₂,
          ((-μ'i a) * invP θ a b * (-μ'j b) + (-μ'j a) * invP θ a b * (-μ'i b))) +
        (∑ a : Fin d₂, ∑ b : Fin d₂,
          ((-μ''ij a) * invP θ a b * (y b - μ θ b) +
            (-μ'i a) * A'j a b * (y b - μ θ b) +
            (-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
            (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b) +
            (y a - μ θ a) * A'j a b * (-μ'i b) +
            (y a - μ θ a) * invP θ a b * (-μ''ij b))) +
        (∑ a : Fin d₂, ∑ b : Fin d₂, A''ij a b * ((y a - μ θ a) * (y b - μ θ b))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hlin_group, hconst_sym]
    dsimp [c0]
    ring
  rw [integral_congr_ae (ae_of_all _ hpoint)]
  let L : EuclideanSpace ℝ (Fin d₂) → ℝ := fun y ↦
    (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂,
      ((-μ''ij a) * invP θ a b * (y b - μ θ b) +
        (-μ'i a) * A'j a b * (y b - μ θ b) +
        (-μ'j a) * fderiv ℝ invP θ vi a b * (y b - μ θ b) +
        (y a - μ θ a) * fderiv ℝ invP θ vi a b * (-μ'j b) +
        (y a - μ θ a) * A'j a b * (-μ'i b) +
        (y a - μ θ a) * invP θ a b * (-μ''ij b))
  let Q : EuclideanSpace ℝ (Fin d₂) → ℝ := fun y ↦
    (1 / 2 : ℝ) * ∑ a : Fin d₂, ∑ b : Fin d₂, A''ij a b * ((y a - μ θ a) * (y b - μ θ b))
  let cLin : Fin d₂ → ℝ := fun k ↦
    (1 / 2 : ℝ) * ∑ a : Fin d₂,
      ((-μ''ij a) * invP θ a k + (-μ'i a) * A'j a k + (-μ'j a) * fderiv ℝ invP θ vi a k +
       fderiv ℝ invP θ vi k a * (-μ'j a) + A'j k a * (-μ'i a) + invP θ k a * (-μ''ij a))
  have hL_eq : ∀ y : EuclideanSpace ℝ (Fin d₂),
      L y = ∑ k : Fin d₂, cLin k * (y k - μ θ k) := by
    intro y
    dsimp [L, cLin]
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, mul_add]
    have hs1 : (∑ a : Fin d₂, ∑ b : Fin d₂, (1 / 2 : ℝ) * ((-μ''ij a) * invP θ a b *
        (y b - μ θ b))) =
        ∑ k : Fin d₂, ∑ a : Fin d₂, (1 / 2 : ℝ) * ((-μ''ij a) * invP θ a k * (y k - μ θ k)) :=
      Finset.sum_comm
    have hs2 : (∑ a : Fin d₂, ∑ b : Fin d₂, (1 / 2 : ℝ) * ((-μ'i a) * A'j a b *
        (y b - μ θ b))) =
        ∑ k : Fin d₂, ∑ a : Fin d₂, (1 / 2 : ℝ) * ((-μ'i a) * A'j a k * (y k - μ θ k)) :=
      Finset.sum_comm
    have hs3 : (∑ a : Fin d₂, ∑ b : Fin d₂, (1 / 2 : ℝ) * ((-μ'j a) *
        fderiv ℝ invP θ vi a b * (y b - μ θ b))) =
        ∑ k : Fin d₂, ∑ a : Fin d₂, (1 / 2 : ℝ) * ((-μ'j a) *
          fderiv ℝ invP θ vi a k * (y k - μ θ k)) :=
      Finset.sum_comm
    simp only [Finset.mul_sum] at hs1 hs2 hs3 ⊢
    rw [hs1, hs2, hs3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hL_int : Integrable L (multivariateGaussian (μ θ) (P θ)) := by
    rw [funext hL_eq]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_coord_sub_general (μ θ) (P θ) k).const_mul (cLin k)
  have hQ_int : Integrable Q (multivariateGaussian (μ θ) (P θ)) :=
    Integrable.const_mul (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (integrable_coord_sub_mul_general (μ θ) (P θ) a b).const_mul (A''ij a b)) _
  have hL_zero : (∫ y, L y ∂multivariateGaussian (μ θ) (P θ)) = 0 := by
    simp_rw [hL_eq]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_coord_sub_general (μ θ) (P θ) k).const_mul _]
    simp_rw [integral_const_mul, integral_coord_sub_eq_zero, mul_zero]
    exact Finset.sum_const_zero
  have hQ_val : (∫ y, Q y ∂multivariateGaussian (μ θ) (P θ)) =
      (1 / 2 : ℝ) * Matrix.trace (A''ij * P θ) := by
    dsimp [Q]
    rw [integral_const_mul,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (integrable_coord_sub_mul_general (μ θ) (P θ) a b).const_mul (A''ij a b)]
    simp_rw [integral_finsetSum _ fun b _ ↦
      (integrable_coord_sub_mul_general (μ θ) (P θ) _ b).const_mul _,
      integral_const_mul, integral_coord_sub_mul_eq (μ θ) hPpos.posSemidef]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hPsymm.apply a b]
  have hCLQ : (∫ y : EuclideanSpace ℝ (Fin d₂), ((-c0) + L y + Q y)
      ∂multivariateGaussian (μ θ) (P θ)) =
      (∫ y : EuclideanSpace ℝ (Fin d₂), (-c0) ∂multivariateGaussian (μ θ) (P θ)) +
      (∫ y : EuclideanSpace ℝ (Fin d₂), L y ∂multivariateGaussian (μ θ) (P θ)) +
      (∫ y : EuclideanSpace ℝ (Fin d₂), Q y ∂multivariateGaussian (μ θ) (P θ)) := by
    have s1 := integral_add ((integrable_const (-c0)).add hL_int) hQ_int
    have s2 := integral_add (integrable_const (-c0)) hL_int
    simp only [Pi.add_apply] at s1 s2
    linarith
  change (∫ y : EuclideanSpace ℝ (Fin d₂), ((-c0) + L y + Q y)
      ∂multivariateGaussian (μ θ) (P θ)) = slepianBangsFIM μ P θ i j
  rw [hCLQ, integral_const, probReal_univ, one_smul, hL_zero, add_zero, hQ_val]
  have htr_A'' : Matrix.trace (A''ij * P θ) =
      2 * Matrix.trace (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) -
        Matrix.trace (invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) :=
    trace_secondFDeriv_inv_mul hP hdet vi vj
  have htr_g1 :
      Matrix.trace (A'j * fderiv ℝ P θ vi + invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) =
        -Matrix.trace (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) +
          Matrix.trace (invP θ * fderiv ℝ (fun x ↦ fderiv ℝ P x vi) θ vj) := by
    have hA'j_eq : A'j = -(invP θ * fderiv ℝ P θ vj * invP θ) :=
      fderiv_matrix_inv_comp hP_diff hdet vj
    rw [hA'j_eq, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg]
    congr 1; congr 1
    calc
      Matrix.trace (invP θ * fderiv ℝ P θ vj * invP θ * fderiv ℝ P θ vi)
          = Matrix.trace ((invP θ * fderiv ℝ P θ vj) * (invP θ * fderiv ℝ P θ vi)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((invP θ * fderiv ℝ P θ vi) * (invP θ * fderiv ℝ P θ vj)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (invP θ * fderiv ℝ P θ vi * invP θ * fderiv ℝ P θ vj) := by
          simp only [Matrix.mul_assoc]
  rw [htr_A'']
  dsimp [c0]
  rw [htr_g1]
  dsimp [invP, μ'i, μ'j, vi, vj]
  ring

end SlepianBangs

section SequentialFIM

/-- One step of the sequential Fisher Information Matrix recursion (Eq. 4,
Tichavský–Muravchik–Nehorai):
`J_{k+1} = D_k^{22} - (D_k^{12})ᵀ (J_k + D_k^{11})⁻¹ D_k^{12}`. -/
noncomputable def fimRecursionStep {n : ℕ} (D11 D12 D22 J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  D22 - D12ᵀ * (J + D11)⁻¹ * D12

/-- Unfolding lemma for `fimRecursionStep`. -/
theorem fimRecursionStep_def {n : ℕ} (D11 D12 D22 J : Matrix (Fin n) (Fin n) ℝ) :
    fimRecursionStep D11 D12 D22 J = D22 - D12ᵀ * (J + D11)⁻¹ * D12 := rfl

@[simp]
theorem fimRecursionStep_apply {n : ℕ} (D11 D12 D22 J : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    fimRecursionStep D11 D12 D22 J i j = (D22 - D12ᵀ * (J + D11)⁻¹ * D12) i j := rfl

/-- Initial Fisher Information Matrix `J_0 = P_0⁻¹` for Gaussian initial state `x_0 ~ N(x̄_0, P_0)`
(Eq. 5). -/
noncomputable def initialFIM {n : ℕ} (P0 : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P0⁻¹

/-- Unfolding lemma for `initialFIM`. -/
theorem initialFIM_def {n : ℕ} (P0 : Matrix (Fin n) (Fin n) ℝ) : initialFIM P0 = P0⁻¹ := rfl

@[simp]
theorem initialFIM_apply {n : ℕ} (P0 : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    initialFIM P0 i j = P0⁻¹ i j := rfl

/-- Symmetry of `fimRecursionStep` whenever `D11`, `D22`, and `J` are symmetric. -/
theorem isSymm_fimRecursionStep {n : ℕ} {D11 D12 D22 J : Matrix (Fin n) (Fin n) ℝ}
    (hD11 : D11.IsSymm) (hD22 : D22.IsSymm) (hJ : J.IsSymm) :
    (fimRecursionStep D11 D12 D22 J).IsSymm := by
  have hJD : (J + D11).IsSymm := by ext i j; simp [hJ.apply j i, hD11.apply j i]
  have hJDinv : (J + D11)⁻¹.IsSymm := isSymm_inv_of_isSymm hJD
  rw [Matrix.IsSymm, fimRecursionStep_def, Matrix.transpose_sub, hD22.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJDinv.eq,
    Matrix.mul_assoc]

/-- Symmetry of `initialFIM P0` whenever `P0` is symmetric. -/
theorem isSymm_initialFIM {n : ℕ} {P0 : Matrix (Fin n) (Fin n) ℝ} (hP0 : P0.IsSymm) :
    (initialFIM P0).IsSymm := isSymm_inv_of_isSymm hP0

/-- Second-order AGF FIM block `D_k^{11}` (Eq. 16). -/
noncomputable def agf2BlockD11 {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  slepianBangsFIM (fun x ↦ agfSecondOrderMean step.f x PHat)
    (fun x ↦ agfSecondOrderCov step.f x PHat step.Q) xHat

/-- Unfolding lemma for `agf2BlockD11`. -/
theorem agf2BlockD11_def {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat : Matrix (Fin n) (Fin n) ℝ) :
    agf2BlockD11 step xHat PHat = slepianBangsFIM (fun x ↦ agfSecondOrderMean step.f x PHat)
      (fun x ↦ agfSecondOrderCov step.f x PHat step.Q) xHat := rfl

/-- Second-order AGF FIM block `D_k^{12}` (Eq. 17). -/
noncomputable def agf2BlockD12 {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(jacobianMatrix (fun x ↦ agfSecondOrderMean step.f x PHat) xHat)ᵀ *
    (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹

/-- Unfolding lemma for `agf2BlockD12`. -/
theorem agf2BlockD12_def {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat : Matrix (Fin n) (Fin n) ℝ) :
    agf2BlockD12 step xHat PHat =
      -(jacobianMatrix (fun x ↦ agfSecondOrderMean step.f x PHat) xHat)ᵀ *
        (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ := rfl

/-- Second-order AGF FIM block `D_k^{22}` (Eq. 18). -/
noncomputable def agf2BlockD22 {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (PHat PHatNext : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ +
    slepianBangsFIM (fun x ↦ agfSecondOrderMean stepNext.h x PHatNext)
      (fun x ↦ agfSecondOrderCov stepNext.h x PHatNext stepNext.R) xHatNext

/-- Unfolding lemma for `agf2BlockD22`. -/
theorem agf2BlockD22_def {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (PHat PHatNext : Matrix (Fin n) (Fin n) ℝ) :
    agf2BlockD22 step stepNext xHat xHatNext PHat PHatNext =
      (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ +
        slepianBangsFIM (fun x ↦ agfSecondOrderMean stepNext.h x PHatNext)
          (fun x ↦ agfSecondOrderCov stepNext.h x PHatNext stepNext.R) xHatNext := rfl

/-- One step of the second-order AGF sequential FIM recursion (Eq. 4 with Eq. 16–18). -/
noncomputable def agf2FIMStep {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (PHat PHatNext : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fimRecursionStep (agf2BlockD11 step xHat PHat) (agf2BlockD12 step xHat PHat)
    (agf2BlockD22 step stepNext xHat xHatNext PHat PHatNext) J

/-- Sequential FIM sequence under the second-order AGF (Eq. 4–5 and Eq. 16–18). -/
noncomputable def agf2FIMSeq {n m : ℕ} (dyn : NonlinearDynamics n m)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n))
    (PHat : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => initialFIM dyn.P0
  | k + 1 => agf2FIMStep (dyn.step k) (dyn.step (k + 1)) (xHat k) (xHat (k + 1))
      (PHat k) (PHat (k + 1)) (agf2FIMSeq dyn xHat PHat k)

/-- Symmetry of the second-order AGF block `agf2BlockD11` when `step.f` is `C²` at `xHat` and
`PHat` is positive semidefinite. -/
theorem isSymm_agf2BlockD11 {n m : ℕ} (step : NonlinearStep n m)
    {xHat : EuclideanSpace ℝ (Fin n)} {PHat : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat) (hP : PHat.PosSemidef) :
    (agf2BlockD11 step xHat PHat).IsSymm :=
  slepianBangsFIM_isSymm _ _ xHat
    (Matrix.isHermitian_iff_isSymm.mp (posDef_agfSecondOrderCov hf hP step.hQ).isHermitian)

/-- Symmetry of the second-order AGF block `agf2BlockD22` when `step.f` and `stepNext.h` are `C²`
and `PHat`, `PHatNext` are positive semidefinite. -/
theorem isSymm_agf2BlockD22 {n m : ℕ} (step stepNext : NonlinearStep n m)
    {xHat xHatNext : EuclideanSpace ℝ (Fin n)} {PHat PHatNext : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat) (hP : PHat.PosSemidef)
    (hh : ∀ i : Fin m, ContDiffAt ℝ 2 (fun x ↦ stepNext.h x i) xHatNext)
    (hPNext : PHatNext.PosSemidef) :
    (agf2BlockD22 step stepNext xHat xHatNext PHat PHatNext).IsSymm := by
  have h1 : (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹.IsSymm := isSymm_inv_of_isSymm
    (Matrix.isHermitian_iff_isSymm.mp (posDef_agfSecondOrderCov hf hP step.hQ).isHermitian)
  have h2 : (slepianBangsFIM (fun x ↦ agfSecondOrderMean stepNext.h x PHatNext)
      (fun x ↦ agfSecondOrderCov stepNext.h x PHatNext stepNext.R) xHatNext).IsSymm :=
    slepianBangsFIM_isSymm _ _ xHatNext (Matrix.isHermitian_iff_isSymm.mp
      (posDef_agfSecondOrderCov hh hPNext stepNext.hR).isHermitian)
  ext i j
  simp only [Matrix.transpose_apply, agf2BlockD22, Matrix.add_apply, h1.apply j i, h2.apply j i]

/-- First-order (mean-only) AGF FIM block `D_k^{11*}` (Section 4.2, Eq. 20). -/
noncomputable def agf1BlockD11 {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  slepianBangsFIM (agfFirstOrderMean step.f) (fun _ ↦ agfFirstOrderCov step.Q) xHat

/-- Simplified matrix product form `agf1BlockD11 step xHat = Fᵀ Q⁻¹ F` (Eq. 20). -/
theorem agf1BlockD11_eq {n m : ℕ} (step : NonlinearStep n m) (xHat : EuclideanSpace ℝ (Fin n)) :
    agf1BlockD11 step xHat =
      (jacobianMatrix step.f xHat)ᵀ * step.Q⁻¹ * jacobianMatrix step.f xHat := by
  have hmean : agfFirstOrderMean step.f = step.f := by ext x a; exact agfFirstOrderMean_apply _ x a
  have hcov : agfFirstOrderCov step.Q = step.Q := by ext a b; exact agfFirstOrderCov_apply _ a b
  have hzero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ step.Q) xHat = 0 := by ext v; simp
  ext i j
  simp only [agf1BlockD11, hmean, hcov, slepianBangsFIM_apply, hzero, zero_apply,
    Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero, Matrix.mul_apply,
    Matrix.transpose_apply, jacobianMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]

/-- First-order (mean-only) AGF FIM block `D_k^{12*}` (Section 4.2, Eq. 22). -/
noncomputable def agf1BlockD12 {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -(jacobianMatrix (agfFirstOrderMean step.f) xHat)ᵀ * (agfFirstOrderCov step.Q)⁻¹

/-- Unfolding lemma for `agf1BlockD12`. -/
theorem agf1BlockD12_def {n m : ℕ} (step : NonlinearStep n m) (xHat : EuclideanSpace ℝ (Fin n)) :
    agf1BlockD12 step xHat =
      -(jacobianMatrix (agfFirstOrderMean step.f) xHat)ᵀ * (agfFirstOrderCov step.Q)⁻¹ := rfl

/-- First-order (mean-only) AGF FIM block `D_k^{22*}` (Section 4.2, Eq. 21). -/
noncomputable def agf1BlockD22 {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHatNext : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (agfFirstOrderCov step.Q)⁻¹ +
    slepianBangsFIM (agfFirstOrderMean stepNext.h) (fun _ ↦ agfFirstOrderCov stepNext.R) xHatNext

/-- Simplified matrix product form `agf1BlockD22 step stepNext xHatNext = Q⁻¹ + Hᵀ R⁻¹ H`
(Eq. 21). -/
theorem agf1BlockD22_eq {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHatNext : EuclideanSpace ℝ (Fin n)) :
    agf1BlockD22 step stepNext xHatNext =
      step.Q⁻¹ + (jacobianMatrix stepNext.h xHatNext)ᵀ * stepNext.R⁻¹ *
        jacobianMatrix stepNext.h xHatNext := by
  have hmean : agfFirstOrderMean stepNext.h = stepNext.h := by
    ext x a; exact agfFirstOrderMean_apply _ x a
  have hcovQ : agfFirstOrderCov step.Q = step.Q := by ext a b; exact agfFirstOrderCov_apply _ a b
  have hcovR : agfFirstOrderCov stepNext.R = stepNext.R := by
    ext a b; exact agfFirstOrderCov_apply _ a b
  have hzero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ stepNext.R) xHatNext = 0 := by
    ext v; simp
  ext i j
  simp only [agf1BlockD22, hmean, hcovQ, hcovR, slepianBangsFIM_apply, hzero, zero_apply,
    Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, jacobianMatrix_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]

/-- One step of the first-order (mean-only) AGF sequential FIM recursion (Section 4.2, Eq. 24). -/
noncomputable def agf1FIMStep {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fimRecursionStep (agf1BlockD11 step xHat) (agf1BlockD12 step xHat)
    (agf1BlockD22 step stepNext xHatNext) J

/-- Unfolding lemma for `agf1FIMStep`. -/
theorem agf1FIMStep_def {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    agf1FIMStep step stepNext xHat xHatNext J = fimRecursionStep (agf1BlockD11 step xHat)
      (agf1BlockD12 step xHat) (agf1BlockD22 step stepNext xHatNext) J := rfl

/-- Sequential FIM sequence under the first-order (mean-only) AGF (Section 4.2, Eq. 24). -/
noncomputable def agf1FIMSeq {n m : ℕ} (dyn : NonlinearDynamics n m)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => initialFIM dyn.P0
  | k + 1 => agf1FIMStep (dyn.step k) (dyn.step (k + 1)) (xHat k) (xHat (k + 1))
      (agf1FIMSeq dyn xHat k)

/-- Symmetry of the first-order AGF block `agf1BlockD11`. -/
theorem isSymm_agf1BlockD11 {n m : ℕ} (step : NonlinearStep n m)
    (xHat : EuclideanSpace ℝ (Fin n)) : (agf1BlockD11 step xHat).IsSymm :=
  slepianBangsFIM_isSymm _ _ xHat (Matrix.isHermitian_iff_isSymm.mp step.hQ.isHermitian)

/-- Symmetry of the first-order AGF block `agf1BlockD22`. -/
theorem isSymm_agf1BlockD22 {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHatNext : EuclideanSpace ℝ (Fin n)) : (agf1BlockD22 step stepNext xHatNext).IsSymm := by
  have hcovQ : agfFirstOrderCov step.Q = step.Q := by ext a b; exact agfFirstOrderCov_apply _ a b
  have hcovR : agfFirstOrderCov stepNext.R = stepNext.R := by
    ext a b; exact agfFirstOrderCov_apply _ a b
  have hQ : step.Q⁻¹.IsSymm :=
    isSymm_inv_of_isSymm (Matrix.isHermitian_iff_isSymm.mp step.hQ.isHermitian)
  have hR : (slepianBangsFIM (agfFirstOrderMean stepNext.h) (fun _ ↦ stepNext.R) xHatNext).IsSymm :=
    slepianBangsFIM_isSymm _ _ xHatNext (Matrix.isHermitian_iff_isSymm.mp stepNext.hR.isHermitian)
  ext i j
  simp only [Matrix.transpose_apply, agf1BlockD22, hcovQ, hcovR, Matrix.add_apply]
  rw [hQ.apply j i, hR.apply j i]

/-- Symmetry of every iterate `agf1FIMSeq dyn xHat k` of the first-order AGF FIM sequence. -/
theorem isSymm_agf1FIMSeq {n m : ℕ} (dyn : NonlinearDynamics n m)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : (agf1FIMSeq dyn xHat k).IsSymm := by
  induction k with
  | zero => exact isSymm_initialFIM (Matrix.isHermitian_iff_isSymm.mp dyn.hP0.isHermitian)
  | succ k ih =>
      exact isSymm_fimRecursionStep (isSymm_agf1BlockD11 _ _) (isSymm_agf1BlockD22 _ _ _) ih

/-- Symmetry of every iterate `agf2FIMSeq dyn xHat PHat k` of the second-order AGF FIM sequence
when `f_k`, `h_k` are `C²` and `PHat k` is positive semidefinite for all `k`. -/
theorem isSymm_agf2FIMSeq {n m : ℕ} (dyn : NonlinearDynamics n m)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (PHat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hf : ∀ k (i : Fin n), ContDiffAt ℝ 2 (fun x ↦ (dyn.step k).f x i) (xHat k))
    (hh : ∀ k (i : Fin m), ContDiffAt ℝ 2 (fun x ↦ (dyn.step k).h x i) (xHat k))
    (hP : ∀ k, (PHat k).PosSemidef) (k : ℕ) : (agf2FIMSeq dyn xHat PHat k).IsSymm := by
  induction k with
  | zero => exact isSymm_initialFIM (Matrix.isHermitian_iff_isSymm.mp dyn.hP0.isHermitian)
  | succ k ih =>
      exact isSymm_fimRecursionStep (isSymm_agf2BlockD11 _ (hf k) (hP k))
        (isSymm_agf2BlockD22 _ _ (hf k) (hP k) (hh (k + 1)) (hP (k + 1))) ih

end SequentialFIM

end Papers.arxiv_1005_5348
