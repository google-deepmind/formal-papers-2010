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

public import Papers.arxiv_1005_5348.SlepianBangsFIM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Block Decomposition of Approximated FIMs and Analytical PCRLB Gap

This module formalizes Sections 4.1, 4.2, and 5 of Lei–Del Moral–Baehr (`arXiv:1005.5348v1`):

1. **Woodbury covariance inverse decompositions** (Section 4.1, lines 296–299 and 315–318):
   Using the Woodbury / Eves matrix inversion identity (`woodbury_add_inv`), we decompose the
   precision matrices of the second-order Approximated Gaussian Form (AGF) state and measurement
   distributions as $(P_{k+1}^x)^{-1} = Q_k^{-1} - \Psi_k^x$ (`inv_agfSecondOrderCov_x`) and
   $(P_{k+1}^z)^{-1} = R_{k+1}^{-1} - \Psi_{k+1}^z$ (`inv_agfSecondOrderCov_z`).
2. **Additive decomposition of the second-order AGF FIM blocks** (Eq. 20–22):
   We split $D_k^{11} = \Sigma_{11}^* + \Sigma_{11}$ (`agf2BlockD11_eq_add`),
   $D_k^{22} = \Sigma_{22}^* + \Sigma_{22}$ (`agf2BlockD22_eq_add`), and
   $D_k^{12} = \Sigma_{12}^* + \Sigma_{12}$ (`agf2BlockD12_eq_add`), isolating the first-order
   (mean-only) terms $\Sigma_{ij}^*$ from the second-order covariance and Hessian-trace correction
   terms $\Sigma_{ij}$.
3. **Recursive FIM decomposition and identification with the mean-only FIM** (Eq. 23–24):
   Substituting the decomposed blocks into the Tichavský–Muravchik–Nehorai sequential FIM step
   yields $J_{k+1} = \Theta + \Pi$ (`fimRecursionStep_eq_theta_add_pi`,
   `agf2FIMStep_eq_theta_add_pi`), where $\Theta$ coincides identically with the first-order
   (mean-only) AGF Fisher information update $J_{k+1}^*$ (`agf1FIMStep_eq_theta`).
4. **Analytical difference between the two approximated PCRLBs** (Eq. 25–26):
   Inverting $J_{k+1} = \Theta + \Pi$ via the factored Woodbury identity gives
   $J_{k+1}^{-1} = \Theta^{-1} - (\Pi^{-1}\Theta + I)^{-1}\Theta^{-1}$ (`fim_inv_eq_theta_inv_sub`),
   so the PCRLB approximation gap $\tilde{J}_{k+1}^{-1} = (J_{k+1}^*)^{-1} - J_{k+1}^{-1}$
   satisfies $\tilde{J}_{k+1}^{-1} = (\Pi^{-1}J_{k+1}^* + I)^{-1}(J_{k+1}^*)^{-1}$
   (`pcrlbApproximationGap_eq`), and vanishes when $\Pi = 0$
   (`pcrlbApproximationGap_eq_zero_of_pi_zero`).

## Main declarations

- `Papers.arxiv_1005_5348.psiX`, `Papers.arxiv_1005_5348.psiZ`: Woodbury covariance precision
  correction matrices $\Psi_k^x$ and $\Psi_{k+1}^z$.
- `Papers.arxiv_1005_5348.inv_agfSecondOrderCov_x`,
  `Papers.arxiv_1005_5348.inv_agfSecondOrderCov_z`: Precision matrix decompositions
  $(P_{k+1}^x)^{-1} = Q_k^{-1} - \Psi_k^x$ and $(P_{k+1}^z)^{-1} = R_{k+1}^{-1} - \Psi_{k+1}^z$.
- `Papers.arxiv_1005_5348.sigma11Star`, `Papers.arxiv_1005_5348.sigma11`,
  `Papers.arxiv_1005_5348.agf2BlockD11_eq_add`: Decomposition $D_k^{11} = \Sigma_{11}^* +
  \Sigma_{11}$ (Eq. 20).
- `Papers.arxiv_1005_5348.sigma22Star`, `Papers.arxiv_1005_5348.sigma22`,
  `Papers.arxiv_1005_5348.agf2BlockD22_eq_add`: Decomposition $D_k^{22} = \Sigma_{22}^* +
  \Sigma_{22}$ (Eq. 21).
- `Papers.arxiv_1005_5348.sigma12Star`, `Papers.arxiv_1005_5348.sigma12`,
  `Papers.arxiv_1005_5348.agf2BlockD12_eq_add`: Decomposition $D_k^{12} = \Sigma_{12}^* +
  \Sigma_{12}$ (Eq. 22).
- `Papers.arxiv_1005_5348.thetaMat`, `Papers.arxiv_1005_5348.phiMat`,
  `Papers.arxiv_1005_5348.piMat`: Recursive FIM split components $\Theta$, $\Phi$, and $\Pi$.
- `Papers.arxiv_1005_5348.fimRecursionStep_eq_theta_add_pi`,
  `Papers.arxiv_1005_5348.agf2FIMStep_eq_theta_add_pi`: Recursive split $J_{k+1} = \Theta + \Pi$
  (Eq. 23).
- `Papers.arxiv_1005_5348.agf1FIMStep_eq_theta`: Mean-only FIM update equals $\Theta$ (Eq. 24).
- `Papers.arxiv_1005_5348.fim_inv_eq_theta_inv_sub`: Factored inverse $J_{k+1}^{-1}$ (Eq. 25).
- `Papers.arxiv_1005_5348.pcrlbApproximationGap`,
  `Papers.arxiv_1005_5348.pcrlbApproximationGap_eq`: Analytical PCRLB approximation gap
  $\tilde{J}_{k+1}^{-1} = (\Pi^{-1}J_{k+1}^* + I)^{-1}(J_{k+1}^*)^{-1}$ (Eq. 26).

## Source correspondence

- `errorofpcrlb-minglei.tex`:
  - Section 4.1, lines 296–299 & 315–318: `psiX`, `psiZ`, `inv_agfSecondOrderCov_x`,
    `inv_agfSecondOrderCov_z`.
  - Eq. (20): `sigma11Star`, `sigma11`, `agf2BlockD11_eq_add`.
  - Eq. (21): `sigma22Star`, `sigma22`, `agf2BlockD22_eq_add`.
  - Eq. (22): `sigma12Star`, `sigma12`, `agf2BlockD12_eq_add`.
  - Eq. (23): `thetaMat`, `phiMat`, `piMat`, `fimRecursionStep_eq_theta_add_pi`,
    `agf2FIMStep_eq_theta_add_pi`.
  - Eq. (24): `agf1FIMStep_eq_theta`.
  - Eq. (25): `fim_inv_eq_theta_inv_sub`.
  - Eq. (26): `pcrlbApproximationGap`, `pcrlbApproximationGap_eq`.

## Formalization notes

- In `errorofpcrlb-minglei.tex`, Eq. (21) prints a stray
  transpose on the column vector derivative
  $\partial \breve{\mathbf{h}}'_{k+1} / \partial x_{k+1}^j$ in the inner product term multiplying
  $\mathbf{R}_{k+1}^{-1}$ (whereas Eq. (20) correctly uses the untransposed column
  derivative $\partial \breve{\mathbf{f}}_k / \partial x_k^j$, and the matching
  $\mathbf{\Psi}_{k+1}^{\mathbf{z}}$ term in Eq. (21) uses the untransposed
  $\partial \bar{\mathbf{z}}_{k+1} / \partial x_{k+1}^j$). `sigma22` uses the dimensionally
  consistent untransposed column derivative.
-/

public section

namespace Papers.arxiv_1005_5348

open scoped Matrix

section PrecisionDecompositions

/-- Woodbury covariance precision correction $\Psi_k^x = (Q (\breve{P}_k^x)^{-1} Q + Q)^{-1}$
for the second-order AGF state covariance $P_{k+1}^x = \breve{P}_k^x + Q$ (Section 4.1). -/
@[expose] noncomputable def psiX {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Pbreve := secondOrderCov (jacobianMatrix f xHat) (coordHessianMatrix f xHat) PHat
  (Q * Pbreve⁻¹ * Q + Q)⁻¹

/-- Unfolding lemma for `psiX`. -/
theorem psiX_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat Q : Matrix (Fin n) (Fin n) ℝ) :
    psiX f xHat PHat Q =
      (Q * (secondOrderCov (jacobianMatrix f xHat) (coordHessianMatrix f xHat) PHat)⁻¹ * Q +
        Q)⁻¹ :=
  rfl

/-- Woodbury precision matrix decomposition $(P_{k+1}^x)^{-1} = Q_k^{-1} - \Psi_k^x$
(Section 4.1, lines 296–299). -/
theorem inv_agfSecondOrderCov_x {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)} {PHat Q : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ f x i) xHat)
    (hP : PHat.PosSemidef) (hQ : Q.PosDef)
    (hPbreve : IsUnit
      (secondOrderCov (jacobianMatrix f xHat) (coordHessianMatrix f xHat) PHat).det) :
    (agfSecondOrderCov f xHat PHat Q)⁻¹ = Q⁻¹ - psiX f xHat PHat Q := by
  have hQunit : IsUnit Q.det := isUnit_det_of_posDef hQ
  have hCovUnit : IsUnit (agfSecondOrderCov f xHat PHat Q).det :=
    isUnit_det_of_posDef (posDef_agfSecondOrderCov hf hP hQ)
  have hcomm : agfSecondOrderCov f xHat PHat Q =
      Q + secondOrderCov (jacobianMatrix f xHat) (coordHessianMatrix f xHat) PHat := by
    rw [agfSecondOrderCov_def, add_comm]
  rw [hcomm] at hCovUnit ⊢
  exact woodbury_add_inv hQunit hPbreve hCovUnit

/-- Woodbury covariance precision correction
$\Psi_{k+1}^z = (R (\breve{P}_{k+1}^z)^{-1} R + R)^{-1}$ for the second-order AGF measurement
covariance $P_{k+1}^z = \breve{P}_{k+1}^z + R$ (Section 4.1). -/
@[expose] noncomputable def psiZ {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xHatNext : EuclideanSpace ℝ (Fin n)) (PHatNext : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let Pbreve := secondOrderCov (jacobianMatrix h xHatNext) (coordHessianMatrix h xHatNext) PHatNext
  (R * Pbreve⁻¹ * R + R)⁻¹

/-- Unfolding lemma for `psiZ`. -/
theorem psiZ_def {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xHatNext : EuclideanSpace ℝ (Fin n)) (PHatNext : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    psiZ h xHatNext PHatNext R =
      (R * (secondOrderCov (jacobianMatrix h xHatNext)
        (coordHessianMatrix h xHatNext) PHatNext)⁻¹ * R + R)⁻¹ :=
  rfl

/-- Woodbury precision matrix decomposition $(P_{k+1}^z)^{-1} = R_{k+1}^{-1} - \Psi_{k+1}^z$
(Section 4.1, lines 315–318). -/
theorem inv_agfSecondOrderCov_z {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xHatNext : EuclideanSpace ℝ (Fin n)} {PHatNext : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hh : ∀ i : Fin m, ContDiffAt ℝ 2 (fun x ↦ h x i) xHatNext)
    (hPNext : PHatNext.PosSemidef) (hR : R.PosDef)
    (hPbreve : IsUnit
      (secondOrderCov (jacobianMatrix h xHatNext) (coordHessianMatrix h xHatNext) PHatNext).det) :
    (agfSecondOrderCov h xHatNext PHatNext R)⁻¹ = R⁻¹ - psiZ h xHatNext PHatNext R := by
  have hRunit : IsUnit R.det := isUnit_det_of_posDef hR
  have hCovUnit : IsUnit (agfSecondOrderCov h xHatNext PHatNext R).det :=
    isUnit_det_of_posDef (posDef_agfSecondOrderCov hh hPNext hR)
  have hcomm : agfSecondOrderCov h xHatNext PHatNext R =
      R + secondOrderCov (jacobianMatrix h xHatNext) (coordHessianMatrix h xHatNext) PHatNext := by
    rw [agfSecondOrderCov_def, add_comm]
  rw [hcomm] at hCovUnit ⊢
  exact woodbury_add_inv hRunit hPbreve hCovUnit

end PrecisionDecompositions

section BlockDecompositions

private lemma jacobianMatrix_agfSecondOrderMean_eq_add {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {xHat : EuclideanSpace ℝ (Fin d₁)} {PHat : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hg : DifferentiableAt ℝ g xHat)
    (hbreve : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix g x) PHat) xHat) :
    jacobianMatrix (fun x ↦ agfSecondOrderMean g x PHat) xHat =
      jacobianMatrix g xHat +
        jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix g x) PHat) xHat := by
  ext i j
  have hgi : DifferentiableAt ℝ (fun x ↦ g x i) xHat := by
    change DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ g) xHat
    exact (EuclideanSpace.proj i).differentiableAt.comp xHat hg
  have hbi : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix g x) PHat i) xHat := by
    change DifferentiableAt ℝ
      ((EuclideanSpace.proj i) ∘ fun x ↦ secondOrderMeanCorr (coordHessianMatrix g x) PHat) xHat
    exact (EuclideanSpace.proj i).differentiableAt.comp xHat hbreve
  have hfun : (fun x ↦ agfSecondOrderMean g x PHat i) =
      (fun x ↦ g x i) + (fun x ↦ secondOrderMeanCorr (coordHessianMatrix g x) PHat i) := by
    ext x
    exact agfSecondOrderMean_apply g x PHat i
  simp only [jacobianMatrix_apply, Matrix.add_apply, hfun]
  rw [fderiv_add hgi hbi]
  rfl

private lemma slepianBangsFIM_eq_jacobian_quad_add_trace {d₁ d₂ : ℕ}
    (μ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (P : EuclideanSpace ℝ (Fin d₁) → Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) :
    slepianBangsFIM μ P θ =
      (jacobianMatrix μ θ)ᵀ * (P θ)⁻¹ * jacobianMatrix μ θ +
        Matrix.of fun i j : Fin d₁ ↦
          (1 / 2 : ℝ) * Matrix.trace
            ((P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ i) * (P θ)⁻¹ * fderiv ℝ P θ (basisVec d₁ j)) := by
  ext i j
  simp only [slepianBangsFIM_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]

/-- Leading first-order part $\Sigma_{11}^* = (\partial \hat{f}_k / \partial x_k)^\top Q_k^{-1}
(\partial \hat{f}_k / \partial x_k)$ of $D_k^{11}$ (Eq. 20). -/
noncomputable def sigma11Star {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (jacobianMatrix f xHat)ᵀ * Q⁻¹ * jacobianMatrix f xHat

/-- Second-order correction part $\Sigma_{11}$ of $D_k^{11}$ (Eq. 20). -/
noncomputable def sigma11 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Px := fun x ↦ agfSecondOrderCov f x PHat Q
  let Ff := jacobianMatrix f xHat
  let FfBreve := jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix f x) PHat) xHat
  let FxBar := jacobianMatrix (fun x ↦ agfSecondOrderMean f x PHat) xHat
  (Matrix.of fun i j : Fin n ↦
    (1 / 2 : ℝ) * Matrix.trace
      ((Px xHat)⁻¹ * fderiv ℝ Px xHat (basisVec n i) *
       (Px xHat)⁻¹ * fderiv ℝ Px xHat (basisVec n j))) +
    FfBreveᵀ * Q⁻¹ * Ff + FxBarᵀ * (Q⁻¹ * FfBreve - psiX f xHat PHat Q * FxBar)

/-- Block decomposition $D_k^{11} = \Sigma_{11}^* + \Sigma_{11}$ (Eq. 20). -/
theorem agf2BlockD11_eq_add {n m : ℕ} (step : NonlinearStep n m)
    {xHat : EuclideanSpace ℝ (Fin n)} {PHat : Matrix (Fin n) (Fin n) ℝ}
    (hfC2 : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat)
    (hfDiff : DifferentiableAt ℝ step.f xHat)
    (hbreveDiff : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix step.f x) PHat) xHat)
    (hP : PHat.PosSemidef)
    (hPbreve : IsUnit
      (secondOrderCov (jacobianMatrix step.f xHat)
        (coordHessianMatrix step.f xHat) PHat).det) :
    agf2BlockD11 step xHat PHat =
      sigma11Star step.f xHat step.Q + sigma11 step.f xHat PHat step.Q := by
  let Ff := jacobianMatrix step.f xHat
  let FfBreve :=
    jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix step.f x) PHat) xHat
  let FxBar := jacobianMatrix (fun x ↦ agfSecondOrderMean step.f x PHat) xHat
  let Psi := psiX step.f xHat PHat step.Q
  let T := Matrix.of fun i j : Fin n ↦
    (1 / 2 : ℝ) * Matrix.trace
      ((agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ *
        fderiv ℝ (fun x ↦ agfSecondOrderCov step.f x PHat step.Q) xHat (basisVec n i) *
        (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ *
        fderiv ℝ (fun x ↦ agfSecondOrderCov step.f x PHat step.Q) xHat (basisVec n j))
  have hFx : FxBar = Ff + FfBreve :=
    jacobianMatrix_agfSecondOrderMean_eq_add hfDiff hbreveDiff
  have hPxInv : (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ = step.Q⁻¹ - Psi :=
    inv_agfSecondOrderCov_x hfC2 hP step.hQ hPbreve
  have hD11 : agf2BlockD11 step xHat PHat =
      FxBarᵀ * (step.Q⁻¹ - Psi) * FxBar + T := by
    rw [agf2BlockD11_def, slepianBangsFIM_eq_jacobian_quad_add_trace]
    dsimp [FxBar, T]
    rw [hPxInv]
  have hquad : FxBarᵀ * (step.Q⁻¹ - Psi) * FxBar =
      Ffᵀ * step.Q⁻¹ * Ff +
        (FfBreveᵀ * step.Q⁻¹ * Ff + FxBarᵀ * (step.Q⁻¹ * FfBreve - Psi * FxBar)) := by
    calc
      FxBarᵀ * (step.Q⁻¹ - Psi) * FxBar
          = (Ff + FfBreve)ᵀ * (step.Q⁻¹ - Psi) * (Ff + FfBreve) := by rw [hFx]
      _ = (Ffᵀ + FfBreveᵀ) * (step.Q⁻¹ - Psi) * (Ff + FfBreve) := by rw [Matrix.transpose_add]
      _ = Ffᵀ * step.Q⁻¹ * Ff +
            (FfBreveᵀ * step.Q⁻¹ * Ff +
              (Ff + FfBreve)ᵀ * (step.Q⁻¹ * FfBreve - Psi * (Ff + FfBreve))) := by
            rw [Matrix.transpose_add]
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
              Matrix.mul_assoc]
            abel
      _ = Ffᵀ * step.Q⁻¹ * Ff +
            (FfBreveᵀ * step.Q⁻¹ * Ff + FxBarᵀ * (step.Q⁻¹ * FfBreve - Psi * FxBar)) := by
            rw [← hFx]
  rw [hD11, hquad]
  dsimp [sigma11Star, sigma11, Ff, FfBreve, FxBar, Psi, T]
  abel

/-- Leading first-order part
$\Sigma_{22}^* = Q_k^{-1} + (\partial \hat{h}_{k+1} / \partial x_{k+1})^\top R_{k+1}^{-1}
(\partial \hat{h}_{k+1} / \partial x_{k+1})$ of $D_k^{22}$ (Eq. 21). -/
noncomputable def sigma22Star {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xHatNext : EuclideanSpace ℝ (Fin n)) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q⁻¹ + (jacobianMatrix h xHatNext)ᵀ * R⁻¹ * jacobianMatrix h xHatNext

/-- Second-order correction part $\Sigma_{22}$ of $D_k^{22}$ (Eq. 21). -/
noncomputable def sigma22 {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xHat xHatNext : EuclideanSpace ℝ (Fin n))
    (PHat PHatNext : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Pz := fun x ↦ agfSecondOrderCov h x PHatNext R
  let Fh := jacobianMatrix h xHatNext
  let FhBreve :=
    jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix h x) PHatNext) xHatNext
  let FzBar := jacobianMatrix (fun x ↦ agfSecondOrderMean h x PHatNext) xHatNext
  (Matrix.of fun i j : Fin n ↦
    (1 / 2 : ℝ) * Matrix.trace
      ((Pz xHatNext)⁻¹ * fderiv ℝ Pz xHatNext (basisVec n i) *
       (Pz xHatNext)⁻¹ * fderiv ℝ Pz xHatNext (basisVec n j))) -
    psiX f xHat PHat Q + FhBreveᵀ * R⁻¹ * Fh +
    FzBarᵀ * (R⁻¹ * FhBreve - psiZ h xHatNext PHatNext R * FzBar)

/-- Block decomposition $D_k^{22} = \Sigma_{22}^* + \Sigma_{22}$ (Eq. 21). -/
theorem agf2BlockD22_eq_add {n m : ℕ} (step stepNext : NonlinearStep n m)
    {xHat xHatNext : EuclideanSpace ℝ (Fin n)}
    {PHat PHatNext : Matrix (Fin n) (Fin n) ℝ}
    (hfC2 : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat)
    (hhC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (fun x ↦ stepNext.h x i) xHatNext)
    (hhDiff : DifferentiableAt ℝ stepNext.h xHatNext)
    (hbreveDiff : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix stepNext.h x) PHatNext) xHatNext)
    (hP : PHat.PosSemidef) (hPNext : PHatNext.PosSemidef)
    (hPbreveX : IsUnit
      (secondOrderCov (jacobianMatrix step.f xHat)
        (coordHessianMatrix step.f xHat) PHat).det)
    (hPbreveZ : IsUnit
      (secondOrderCov (jacobianMatrix stepNext.h xHatNext)
        (coordHessianMatrix stepNext.h xHatNext) PHatNext).det) :
    agf2BlockD22 step stepNext xHat xHatNext PHat PHatNext =
      sigma22Star step.Q stepNext.h xHatNext stepNext.R +
        sigma22 step.f stepNext.h xHat xHatNext PHat PHatNext step.Q stepNext.R := by
  let Fh := jacobianMatrix stepNext.h xHatNext
  let FhBreve :=
    jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix stepNext.h x) PHatNext)
      xHatNext
  let FzBar := jacobianMatrix (fun x ↦ agfSecondOrderMean stepNext.h x PHatNext) xHatNext
  let PsiX := psiX step.f xHat PHat step.Q
  let PsiZ := psiZ stepNext.h xHatNext PHatNext stepNext.R
  let T := Matrix.of fun i j : Fin n ↦
    (1 / 2 : ℝ) * Matrix.trace
      ((agfSecondOrderCov stepNext.h xHatNext PHatNext stepNext.R)⁻¹ *
        fderiv ℝ (fun x ↦ agfSecondOrderCov stepNext.h x PHatNext stepNext.R)
          xHatNext (basisVec n i) *
        (agfSecondOrderCov stepNext.h xHatNext PHatNext stepNext.R)⁻¹ *
        fderiv ℝ (fun x ↦ agfSecondOrderCov stepNext.h x PHatNext stepNext.R)
          xHatNext (basisVec n j))
  have hFz : FzBar = Fh + FhBreve :=
    jacobianMatrix_agfSecondOrderMean_eq_add hhDiff hbreveDiff
  have hPxInv : (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ = step.Q⁻¹ - PsiX :=
    inv_agfSecondOrderCov_x hfC2 hP step.hQ hPbreveX
  have hPzInv : (agfSecondOrderCov stepNext.h xHatNext PHatNext stepNext.R)⁻¹ =
      stepNext.R⁻¹ - PsiZ :=
    inv_agfSecondOrderCov_z hhC2 hPNext stepNext.hR hPbreveZ
  have hD22 : agf2BlockD22 step stepNext xHat xHatNext PHat PHatNext =
      (step.Q⁻¹ - PsiX) + (FzBarᵀ * (stepNext.R⁻¹ - PsiZ) * FzBar + T) := by
    rw [agf2BlockD22_def, slepianBangsFIM_eq_jacobian_quad_add_trace]
    dsimp [FzBar, T]
    rw [hPxInv, hPzInv]
  have hquad : FzBarᵀ * (stepNext.R⁻¹ - PsiZ) * FzBar =
      Fhᵀ * stepNext.R⁻¹ * Fh +
        (FhBreveᵀ * stepNext.R⁻¹ * Fh + FzBarᵀ * (stepNext.R⁻¹ * FhBreve - PsiZ * FzBar)) := by
    calc
      FzBarᵀ * (stepNext.R⁻¹ - PsiZ) * FzBar
          = (Fh + FhBreve)ᵀ * (stepNext.R⁻¹ - PsiZ) * (Fh + FhBreve) := by rw [hFz]
      _ = (Fhᵀ + FhBreveᵀ) * (stepNext.R⁻¹ - PsiZ) * (Fh + FhBreve) := by
            rw [Matrix.transpose_add]
      _ = Fhᵀ * stepNext.R⁻¹ * Fh +
            (FhBreveᵀ * stepNext.R⁻¹ * Fh +
              (Fh + FhBreve)ᵀ * (stepNext.R⁻¹ * FhBreve - PsiZ * (Fh + FhBreve))) := by
            rw [Matrix.transpose_add]
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
              Matrix.mul_assoc]
            abel
      _ = Fhᵀ * stepNext.R⁻¹ * Fh +
            (FhBreveᵀ * stepNext.R⁻¹ * Fh + FzBarᵀ * (stepNext.R⁻¹ * FhBreve - PsiZ * FzBar)) := by
            rw [← hFz]
  rw [hD22, hquad]
  dsimp [sigma22Star, sigma22, Fh, FhBreve, FzBar, PsiX, PsiZ, T]
  abel

/-- Leading first-order part $\Sigma_{12}^* = -(\partial \hat{f}_k / \partial x_k)^\top Q_k^{-1}$
of $D_k^{12}$ (Eq. 22). -/
noncomputable def sigma12Star {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(jacobianMatrix f xHat)ᵀ * Q⁻¹

/-- Second-order correction part $\Sigma_{12} = ((\partial \hat{f}_k / \partial x_k)^\top +
(\partial \breve{f}_k / \partial x_k)^\top) \Psi_k^x -
(\partial \breve{f}_k / \partial x_k)^\top Q_k^{-1}$ of $D_k^{12}$ (Eq. 22). -/
noncomputable def sigma12 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xHat : EuclideanSpace ℝ (Fin n)) (PHat Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Ff := jacobianMatrix f xHat
  let FfBreve := jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix f x) PHat) xHat
  (Ffᵀ + FfBreveᵀ) * psiX f xHat PHat Q - FfBreveᵀ * Q⁻¹

/-- Block decomposition $D_k^{12} = \Sigma_{12}^* + \Sigma_{12}$ (Eq. 22). -/
theorem agf2BlockD12_eq_add {n m : ℕ} (step : NonlinearStep n m)
    {xHat : EuclideanSpace ℝ (Fin n)} {PHat : Matrix (Fin n) (Fin n) ℝ}
    (hfC2 : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat)
    (hfDiff : DifferentiableAt ℝ step.f xHat)
    (hbreveDiff : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix step.f x) PHat) xHat)
    (hP : PHat.PosSemidef)
    (hPbreve : IsUnit
      (secondOrderCov (jacobianMatrix step.f xHat)
        (coordHessianMatrix step.f xHat) PHat).det) :
    agf2BlockD12 step xHat PHat =
      sigma12Star step.f xHat step.Q + sigma12 step.f xHat PHat step.Q := by
  let Ff := jacobianMatrix step.f xHat
  let FfBreve :=
    jacobianMatrix (fun x ↦ secondOrderMeanCorr (coordHessianMatrix step.f x) PHat) xHat
  let FxBar := jacobianMatrix (fun x ↦ agfSecondOrderMean step.f x PHat) xHat
  let Psi := psiX step.f xHat PHat step.Q
  have hFx : FxBar = Ff + FfBreve :=
    jacobianMatrix_agfSecondOrderMean_eq_add hfDiff hbreveDiff
  have hPxInv : (agfSecondOrderCov step.f xHat PHat step.Q)⁻¹ = step.Q⁻¹ - Psi :=
    inv_agfSecondOrderCov_x hfC2 hP step.hQ hPbreve
  calc
    agf2BlockD12 step xHat PHat
        = -FxBarᵀ * (step.Q⁻¹ - Psi) := by rw [agf2BlockD12_def, hPxInv]
    _ = -(Ff + FfBreve)ᵀ * (step.Q⁻¹ - Psi) := by rw [hFx]
    _ = -(Ffᵀ + FfBreveᵀ) * (step.Q⁻¹ - Psi) := by rw [Matrix.transpose_add]
    _ = -Ffᵀ * step.Q⁻¹ + ((Ffᵀ + FfBreveᵀ) * Psi - FfBreveᵀ * step.Q⁻¹) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul]
          abel

end BlockDecompositions

section RecursiveFIMSplit

/-- First-order (mean-only) component $\Theta = \Sigma_{22}^* - \Sigma_{12}^{*\top}
(J_k + \Sigma_{11}^*)^{-1} \Sigma_{12}^*$ of the recursive FIM update (Eq. 23–24). -/
noncomputable def thetaMat {n : ℕ}
    (S11Star S12Star S22Star J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S22Star - S12Starᵀ * (J + S11Star)⁻¹ * S12Star

/-- Auxiliary Woodbury inverse matrix $\Phi = ((J_k + \Sigma_{11}^*) \Sigma_{11}^{-1}
(J_k + \Sigma_{11}^*) + (J_k + \Sigma_{11}^*))^{-1}$ in Eq. (23). -/
noncomputable def phiMat {n : ℕ}
    (S11Star S11 J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((J + S11Star) * S11⁻¹ * (J + S11Star) + (J + S11Star))⁻¹

/-- Second-order residual component $\Pi = \Sigma_{22} - (D_k^{12})^\top (J_k + D_k^{11})^{-1}
\Sigma_{12} - [\Sigma_{12}^\top (J_k + D_k^{11})^{-1} - \Sigma_{12}^{*\top}\Phi]\Sigma_{12}^*$
of the recursive FIM update (Eq. 23). -/
noncomputable def piMat {n : ℕ}
    (S11Star S11 S12Star S12 S22 D11 D12 J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  S22 - D12ᵀ * (J + D11)⁻¹ * S12 -
    (S12ᵀ * (J + D11)⁻¹ - S12Starᵀ * phiMat S11Star S11 J) * S12Star

/-- Algebraic recursive FIM decomposition $J_{k+1} = \Theta + \Pi$ (Eq. 23). -/
theorem fimRecursionStep_eq_theta_add_pi {n : ℕ}
    {S11Star S11 S12Star S12 S22Star S22 D11 D12 D22 J : Matrix (Fin n) (Fin n) ℝ}
    (hD11 : D11 = S11Star + S11) (hD12 : D12 = S12Star + S12) (hD22 : D22 = S22Star + S22)
    (hJS11 : IsUnit (J + S11Star).det) (hS11 : IsUnit S11.det)
    (hJD11 : IsUnit (J + D11).det) :
    fimRecursionStep D11 D12 D22 J =
      thetaMat S11Star S12Star S22Star J +
        piMat S11Star S11 S12Star S12 S22 D11 D12 J := by
  have hassoc : J + D11 = (J + S11Star) + S11 := by rw [hD11, add_assoc]
  have hJD11' : IsUnit ((J + S11Star) + S11).det := hassoc ▸ hJD11
  have hwood : (J + D11)⁻¹ = (J + S11Star)⁻¹ - phiMat S11Star S11 J := by
    rw [hassoc]
    exact woodbury_add_inv hJS11 hS11 hJD11'
  have hquad : D12ᵀ * (J + D11)⁻¹ * D12 =
      S12Starᵀ * (J + S11Star)⁻¹ * S12Star +
        D12ᵀ * (J + D11)⁻¹ * S12 +
        (S12ᵀ * (J + D11)⁻¹ - S12Starᵀ * phiMat S11Star S11 J) * S12Star := by
    calc
      D12ᵀ * (J + D11)⁻¹ * D12
          = D12ᵀ * (J + D11)⁻¹ * (S12Star + S12) := by rw [hD12]
      _ = D12ᵀ * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by rw [Matrix.mul_add]
      _ = (S12Star + S12)ᵀ * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by rw [hD12]
      _ = (S12Starᵀ + S12ᵀ) * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by
            rw [Matrix.transpose_add]
      _ = S12Starᵀ * (J + D11)⁻¹ * S12Star + S12ᵀ * (J + D11)⁻¹ * S12Star +
            D12ᵀ * (J + D11)⁻¹ * S12 := by
            rw [Matrix.add_mul, Matrix.add_mul]
      _ = S12Starᵀ * ((J + S11Star)⁻¹ - phiMat S11Star S11 J) * S12Star +
            S12ᵀ * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by rw [hwood]
      _ = (S12Starᵀ * (J + S11Star)⁻¹ - S12Starᵀ * phiMat S11Star S11 J) * S12Star +
            S12ᵀ * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by
            rw [Matrix.mul_sub]
      _ = S12Starᵀ * (J + S11Star)⁻¹ * S12Star -
            S12Starᵀ * phiMat S11Star S11 J * S12Star +
            S12ᵀ * (J + D11)⁻¹ * S12Star + D12ᵀ * (J + D11)⁻¹ * S12 := by
            rw [Matrix.sub_mul]
      _ = S12Starᵀ * (J + S11Star)⁻¹ * S12Star +
            D12ᵀ * (J + D11)⁻¹ * S12 +
            (S12ᵀ * (J + D11)⁻¹ - S12Starᵀ * phiMat S11Star S11 J) * S12Star := by
            rw [Matrix.sub_mul]
            abel
  rw [fimRecursionStep_def, hD22, hquad]
  dsimp [thetaMat, piMat]
  abel

/-- Full second-order AGF FIM update decomposition `agf2FIMStep = Θ + Π` (Eq. 23). -/
theorem agf2FIMStep_eq_theta_add_pi {n m : ℕ} (step stepNext : NonlinearStep n m)
    {xHat xHatNext : EuclideanSpace ℝ (Fin n)}
    {PHat PHatNext : Matrix (Fin n) (Fin n) ℝ}
    (hfC2 : ∀ i : Fin n, ContDiffAt ℝ 2 (fun x ↦ step.f x i) xHat)
    (hfDiff : DifferentiableAt ℝ step.f xHat)
    (hbreveXDiff : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix step.f x) PHat) xHat)
    (hhC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (fun x ↦ stepNext.h x i) xHatNext)
    (hhDiff : DifferentiableAt ℝ stepNext.h xHatNext)
    (hbreveZDiff : DifferentiableAt ℝ
      (fun x ↦ secondOrderMeanCorr (coordHessianMatrix stepNext.h x) PHatNext) xHatNext)
    (hP : PHat.PosSemidef) (hPNext : PHatNext.PosSemidef)
    (hPbreveX : IsUnit
      (secondOrderCov (jacobianMatrix step.f xHat)
        (coordHessianMatrix step.f xHat) PHat).det)
    (hPbreveZ : IsUnit
      (secondOrderCov (jacobianMatrix stepNext.h xHatNext)
        (coordHessianMatrix stepNext.h xHatNext) PHatNext).det)
    (J : Matrix (Fin n) (Fin n) ℝ)
    (hJS11 : IsUnit (J + sigma11Star step.f xHat step.Q).det)
    (hS11 : IsUnit (sigma11 step.f xHat PHat step.Q).det)
    (hJD11 : IsUnit (J + agf2BlockD11 step xHat PHat).det) :
    agf2FIMStep step stepNext xHat xHatNext PHat PHatNext J =
      thetaMat (sigma11Star step.f xHat step.Q) (sigma12Star step.f xHat step.Q)
          (sigma22Star step.Q stepNext.h xHatNext stepNext.R) J +
        piMat (sigma11Star step.f xHat step.Q) (sigma11 step.f xHat PHat step.Q)
          (sigma12Star step.f xHat step.Q) (sigma12 step.f xHat PHat step.Q)
          (sigma22 step.f stepNext.h xHat xHatNext PHat PHatNext step.Q stepNext.R)
          (agf2BlockD11 step xHat PHat) (agf2BlockD12 step xHat PHat) J :=
  fimRecursionStep_eq_theta_add_pi
    (agf2BlockD11_eq_add step hfC2 hfDiff hbreveXDiff hP hPbreveX)
    (agf2BlockD12_eq_add step hfC2 hfDiff hbreveXDiff hP hPbreveX)
    (agf2BlockD22_eq_add step stepNext hfC2 hhC2 hhDiff hbreveZDiff hP hPNext hPbreveX hPbreveZ)
    hJS11 hS11 hJD11

/-- Identification of the first-order (mean-only) AGF FIM update with $\Theta$:
$J_{k+1}^* = \Theta$ (Section 4.2, Eq. 24). -/
theorem agf1FIMStep_eq_theta {n m : ℕ} (step stepNext : NonlinearStep n m)
    (xHat xHatNext : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    agf1FIMStep step stepNext xHat xHatNext J =
      thetaMat (sigma11Star step.f xHat step.Q) (sigma12Star step.f xHat step.Q)
        (sigma22Star step.Q stepNext.h xHatNext stepNext.R) J := by
  have h12 : agf1BlockD12 step xHat = sigma12Star step.f xHat step.Q := by
    have hmean : agfFirstOrderMean step.f = step.f := by
      ext x a; exact agfFirstOrderMean_apply _ x a
    have hcov : agfFirstOrderCov step.Q = step.Q := by
      ext a b; exact agfFirstOrderCov_apply _ a b
    rw [agf1BlockD12_def, hmean, hcov, sigma12Star]
  rw [agf1FIMStep_def, fimRecursionStep_def, agf1BlockD11_eq, h12, agf1BlockD22_eq, thetaMat,
    sigma11Star, sigma12Star, sigma22Star]

end RecursiveFIMSplit

section PCRLBDifference

/-- Difference $\tilde{J}_{k+1}^{-1} \triangleq (J_{k+1}^*)^{-1} - J_{k+1}^{-1}$ between the
mean-only approximated PCRLB and the second-order (mean-covariance) approximated PCRLB
(Section 5, lines 382–384). -/
@[expose] noncomputable def pcrlbApproximationGap {n : ℕ}
    (JStar J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  JStar⁻¹ - J⁻¹

/-- Unfolding lemma for `pcrlbApproximationGap`. -/
theorem pcrlbApproximationGap_def {n : ℕ} (JStar J : Matrix (Fin n) (Fin n) ℝ) :
    pcrlbApproximationGap JStar J = JStar⁻¹ - J⁻¹ := rfl

/-- Factored inverse of the second-order AGF Fisher information matrix $J_{k+1} = \Theta + \Pi$
(Eq. 25):
`J_{k+1}⁻¹ = Θ⁻¹ - (Π⁻¹ * Θ + 1)⁻¹ * Θ⁻¹`. -/
theorem fim_inv_eq_theta_inv_sub {n : ℕ}
    {Theta Pi : Matrix (Fin n) (Fin n) ℝ}
    (hTheta : IsUnit Theta.det) (hPi : IsUnit Pi.det)
    (hThetaPi : IsUnit (Theta + Pi).det) :
    (Theta + Pi)⁻¹ = Theta⁻¹ - (Pi⁻¹ * Theta + 1)⁻¹ * Theta⁻¹ :=
  woodbury_add_inv_factored hTheta hPi hThetaPi

/-- **Analytical difference between the two PCRLB approximations** (Eq. 26):
when $J_{k+1} = \Theta + \Pi$ and $J_{k+1}^* = \Theta$ with $\Theta$, $\Pi$, and $J_{k+1}$
nonsingular, the PCRLB approximation gap satisfies
`pcrlbApproximationGap JStar JNext = (Pi⁻¹ * JStar + 1)⁻¹ * JStar⁻¹`. -/
theorem pcrlbApproximationGap_eq {n : ℕ}
    {JStar JNext Pi : Matrix (Fin n) (Fin n) ℝ}
    (hJStar : JNext = JStar + Pi)
    (hUnitStar : IsUnit JStar.det) (hUnitPi : IsUnit Pi.det)
    (hUnitNext : IsUnit JNext.det) :
    pcrlbApproximationGap JStar JNext =
      (Pi⁻¹ * JStar + 1)⁻¹ * JStar⁻¹ := by
  have hUnitSum : IsUnit (JStar + Pi).det := hJStar ▸ hUnitNext
  rw [pcrlbApproximationGap_def, hJStar, fim_inv_eq_theta_inv_sub hUnitStar hUnitPi hUnitSum]
  abel

/-- Zero-residual specialization: when the second-order residual $\Pi = 0$, the two approximated
FIMs coincide ($J_{k+1} = J_{k+1}^*$) and the PCRLB approximation gap vanishes. -/
theorem pcrlbApproximationGap_eq_zero_of_pi_zero {n : ℕ}
    (JStar : Matrix (Fin n) (Fin n) ℝ) :
    pcrlbApproximationGap JStar (JStar + 0) = 0 := by
  rw [pcrlbApproximationGap_def, add_zero, sub_self]

/-- Counterexample for the transpose typo in Eqs. (13)–(14) of `arXiv:1005.5348v1`:
for the positive definite covariance matrix $P = \mathrm{diag}(2, 1)$ and offset
$y - \mu = (1, 0)$, the printed quadratic form $(y - \mu)^\top P^\top (y - \mu)$ equals $2$,
whereas the precision quadratic form $(y - \mu)^\top P^{-1} (y - \mu)$ required for the
Gaussian log-density and Eq. (15) equals $1 / 2 \neq 2$. -/
theorem erratum_eq13_transpose_vs_inv_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    P.PosDef ∧
      (∑ a : Fin 2, ∑ b : Fin 2, d a * Pᵀ a b * d b) ≠
        (∑ a : Fin 2, ∑ b : Fin 2, d a * P⁻¹ a b * d b) := by
  dsimp only
  have hpos : ∀ i : Fin 2, (0 : ℝ) < ![2, 1] i := by
    intro i; fin_cases i <;> norm_num
  refine ⟨Matrix.posDef_diagonal_iff.mpr hpos, ?_⟩
  have hinv : (Matrix.diagonal (![2, 1] : Fin 2 → ℝ))⁻¹ =
      Matrix.diagonal (![(2 : ℝ)⁻¹, 1⁻¹]) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  rw [hinv]
  simp [Fin.sum_univ_two, Matrix.diagonal]
  norm_num

end PCRLBDifference

end Papers.arxiv_1005_5348
