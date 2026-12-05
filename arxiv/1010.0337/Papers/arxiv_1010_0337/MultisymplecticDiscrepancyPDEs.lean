module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1010_0337.Defs
public import Papers.arxiv_1010_0337.MultisymplecticForms
public import Papers.arxiv_1010_0337.MultisymplecticComponents
public import Papers.arxiv_1010_0337.MultisymplecticReverse
public import Papers.arxiv_1010_0337.MultisymplecticForwardPDEs
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Integrability PDEs for Multisymplectic Discrepancies

This module defines the multisymplectic discrepancies `multiQDiscrepancy` and `multiEDiscrepancy`
from the forward direction of Theorem 1 of Forger and Salles (`arXiv:1010.0337v1`),
and proves that `d(i_X ω) = 0` on an open set `U` (`0 < N`, `2 ≤ n = k + 2`) forces the closedness
and integrability PDEs needed to construct the smooth potential functions `f₀^μ`.

## Main declarations

- `multiQDiscrepancy`, `multiEDiscrepancy`: discrepancy functions for `X_i^μ` and `X_0`.
- `multiQDiscrepancy_contDiffOn`, `multiEDiscrepancy_contDiffOn`: smoothness on `U`.
- `multiQDiscrepancy_fderiv_p`, `multiQDiscrepancy_fderiv_e`,
  `multiEDiscrepancy_fderiv_p`, `multiEDiscrepancy_fderiv_e`: vertical (`p_r^κ`, `p`) independence.
- `multiQDiscrepancy_fderiv_q_symm`: cross-derivative symmetry along `q^i` and `q^j`.
- `multiEDiscrepancy_fderiv_q`: mixed compatibility `∂B/∂q^i = ∑ μ, ∂A_i^μ/∂x^μ`.

## Source correspondence

- Section 2 (`main.tex`, lines 321–364): integrability of
  Equations (13) and (14) in Theorem 1.
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap

public section

/-! ### Multisymplectic Discrepancies & Smoothness -/

/-- Discrepancy function for `X_i^μ`: `multiQDiscrepancy X i μ z = ∂f₀^μ / ∂q^i(z)`. -/
noncomputable def multiQDiscrepancy {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (i : Fin N) (μ : Fin (m + 1)) (z : ExtendedMultiphaseCoord (m + 1) N) : ℝ :=
  -extP (X z) (i, μ) -
    extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
    (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
    (∑ ν : Fin (m + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
    (∑ ν : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν))

/-- Discrepancy function for `X_0`: `multiEDiscrepancy X z = ∑ μ, ∂f₀^μ / ∂x^μ(z)`. -/
noncomputable def multiEDiscrepancy {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) : ℝ :=
  -extE (X z) -
    extE z * (∑ μ : Fin (m + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
    (∑ i : Fin N, ∑ μ : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ))

theorem multiQDiscrepancy_def {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (i : Fin N) (μ : Fin (m + 1)) (z : ExtendedMultiphaseCoord (m + 1) N) :
    multiQDiscrepancy X i μ z =
      -extP (X z) (i, μ) -
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
        (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        (∑ ν : Fin (m + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) := by
  unfold multiQDiscrepancy; rfl

theorem multiEDiscrepancy_def {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) :
    multiEDiscrepancy X z =
      -extE (X z) -
        extE z * (∑ μ : Fin (m + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
        (∑ i : Fin N, ∑ μ : Fin (m + 1),
          extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) := by
  unfold multiEDiscrepancy; rfl

end

private lemma contDiffOn_fderiv_apply_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ g y v) U := by
  intro z hz
  have hgat : ContDiffAt ℝ (⊤ : ℕ∞) g z := hg.contDiffAt (hU.mem_nhds hz)
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ g) z := hgat.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z hfd).contDiffWithinAt

public section

/-- Smoothness of `multiQDiscrepancy X i μ` on an open set `U`. -/
theorem multiQDiscrepancy_contDiffOn {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (i : Fin N) (μ : Fin (m + 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiQDiscrepancy X i μ) U := by
  have hfn : multiQDiscrepancy X i μ = fun z ↦
      -extP (X z) (i, μ) -
        extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
        (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        (∑ ν : Fin (m + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) :=
    funext fun z ↦ multiQDiscrepancy_def X i μ z
  rw [hfn]
  refine (((((extP_contDiffOn hX i μ).neg.sub
      ((extE_coord_contDiff (m + 1) N).contDiffOn.mul
        (contDiffOn_fderiv_apply_open hU (extX_contDiffOn hX μ) (basisQ i)))).sub
      (ContDiffOn.sum fun j _ ↦
        (extP_coord_contDiff (m + 1) N j μ).contDiffOn.mul
          (contDiffOn_fderiv_apply_open hU (extQ_contDiffOn hX j) (basisQ i)))).add
      (ContDiffOn.sum fun ν _ ↦
        (extP_coord_contDiff (m + 1) N i ν).contDiffOn.mul
          (contDiffOn_fderiv_apply_open hU (extX_contDiffOn hX μ) (basisX ν)))).sub
      (ContDiffOn.sum fun ν _ ↦
        (extP_coord_contDiff (m + 1) N i μ).contDiffOn.mul
          (contDiffOn_fderiv_apply_open hU (extX_contDiffOn hX ν) (basisX ν))))

/-- Smoothness of `multiEDiscrepancy X` on an open set `U`. -/
theorem multiEDiscrepancy_contDiffOn {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiEDiscrepancy X) U := by
  have hfn : multiEDiscrepancy X = fun z ↦
      -extE (X z) -
        extE z * (∑ μ : Fin (m + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
        (∑ i : Fin N, ∑ μ : Fin (m + 1),
          extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) :=
    funext fun z ↦ multiEDiscrepancy_def X z
  rw [hfn]
  refine ((extE_contDiffOn hX).neg.sub
      ((extE_coord_contDiff (m + 1) N).contDiffOn.mul
        (ContDiffOn.sum fun μ _ ↦
          contDiffOn_fderiv_apply_open hU (extX_contDiffOn hX μ) (basisX μ)))).sub
      (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun μ _ ↦
        (extP_coord_contDiff (m + 1) N i μ).contDiffOn.mul
          (contDiffOn_fderiv_apply_open hU (extQ_contDiffOn hX i) (basisX μ)))

end

/-! ### Private Discrepancy Form & Exterior Calculus Helpers -/

private noncomputable def multiXApprox {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) : ExtendedMultiphaseCoord (m + 1) N :=
  (extX (X z), extQ (X z),
    fun p ↦ extP (X z) p + multiQDiscrepancy X p.1 p.2 z,
    extE (X z) + multiEDiscrepancy X z)

private lemma multiXApprox_contDiffOn {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiXApprox X) U := by
  refine (contDiffOn_pi.mpr fun μ ↦ extX_contDiffOn hX μ).prodMk
    ((contDiffOn_pi.mpr fun i ↦ extQ_contDiffOn hX i).prodMk
      ((contDiffOn_pi.mpr fun p : Fin N × Fin (m + 1) ↦
        (extP_contDiffOn hX p.1 p.2).add (multiQDiscrepancy_contDiffOn hU hX p.1 p.2)).prodMk
        ((extE_contDiffOn hX).add (multiEDiscrepancy_contDiffOn hU hX))))

private lemma discrepancyForm_closed {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X) :
    let γ : ExtendedMultiphaseCoord (k + 2) N →
        ExtendedMultiphaseCoord (k + 2) N [⋀^Fin (k + 2)]→L[ℝ] ℝ := fun y ↦
      (∑ i : Fin N, ∑ μ : Fin (k + 2),
        multiQDiscrepancy X i μ y •
          reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) +
      multiEDiscrepancy X y • dnxForm (k + 2) N
    ∀ z ∈ U, extDeriv γ z = 0 := by
  intro γ z hz
  have hXtilde_comp : IsMultihamiltonianComponentsWithOn U (multiXApprox X) 0 := by
    rw [isMultihamiltonianComponentsWithOn_iff]
    refine ⟨fun _ ↦ contDiffOn_const (c := (0 : ℝ)), fun y hy ↦ ?_⟩
    have hx_eq : ∀ μ, (fun w ↦ extX (multiXApprox X w) μ) = fun w ↦ extX (X w) μ :=
      fun μ ↦ funext fun w ↦ by simp [multiXApprox, extX_apply]
    have hq_eq : ∀ i, (fun w ↦ extQ (multiXApprox X w) i) = fun w ↦ extQ (X w) i :=
      fun i ↦ funext fun w ↦ by simp [multiXApprox, extQ_apply]
    refine ⟨fun μ r κ ↦ by rw [hx_eq]; exact multi_x_p_indep_of_loc hU hX hloc hy μ r κ,
      fun μ ↦ by rw [hx_eq]; exact multi_x_e_indep_of_loc hN hU hX hloc hy μ,
      fun i r κ ↦ by rw [hq_eq]; exact multi_q_p_indep_of_loc hU hX hloc hy i r κ,
      fun i ↦ by rw [hq_eq]; exact (multi_q_e_and_x_p_diag_of_loc hU hX hloc hy i 0).1,
      fun _ _ _ ↦ by simp, fun _ ↦ by simp,
      fun hN1 μ r ↦ by rw [hx_eq]; exact multi_x_q_indep_of_loc hN1 hU hX hloc hy μ r,
      fun i μ ↦ ?_, ?_⟩
    · simp_rw [hx_eq, hq_eq]
      rw [extP_apply]
      simp only [multiXApprox]
      rw [multiQDiscrepancy_def]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, sub_zero]
      ring
    · simp_rw [hx_eq, hq_eq]
      rw [extE_apply]
      simp only [multiXApprox]
      rw [multiEDiscrepancy_def]
      simp only [Pi.zero_apply, fderiv_zero, zero_apply, Finset.sum_const_zero, sub_zero]
      ring
  have hXtilde_cont : ContDiffOn ℝ (⊤ : ℕ∞) (multiXApprox X) U :=
    multiXApprox_contDiffOn hU hX
  have hcan_eq : canonicalMultihamiltonianForm (m := k + 1) (multiXApprox X) 0 =
      canonicalMultihamiltonianForm (m := k + 1) X 0 := by
    ext y w; simp [canonicalMultihamiltonianForm_def, multiXApprox, extX_apply, extQ_apply]
  have hcan_cont : ContDiffOn ℝ (⊤ : ℕ∞)
      (canonicalMultihamiltonianForm (m := k + 1) X 0) U := by
    have hform : canonicalMultihamiltonianForm (m := k + 1) X 0 =
        (fun y ↦ ∑ μ : Fin (k + 2),
          ((∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ) •
            dnxSubForm (m := k + 1) (N := N) μ) -
        fun y ↦ ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
          (extP y (i, μ) * extX (X y) ν) •
            reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
      ext y w; rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        canonicalMultihamiltonianForm_succ_eq]; simp
    rw [hform]
    refine (ContDiffOn.sum fun μ _ ↦
      ((ContDiffOn.sum fun i _ ↦
          (extP_coord_contDiff (k + 2) N i μ).contDiffOn.mul (extQ_contDiffOn hX i)).add
        ((extE_coord_contDiff (k + 2) N).contDiffOn.mul (extX_contDiffOn hX μ))).smul
        contDiff_const.contDiffOn).sub
      (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun μ _ ↦ ContDiffOn.sum fun ν _ ↦
        ((extP_coord_contDiff (k + 2) N i μ).contDiffOn.mul (extX_contDiffOn hX ν)).smul
          contDiff_const.contDiffOn)
  have hX_loc : interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) =
      interiorProduct (multiXApprox X) (fun _ ↦ multisymplecticForm (k + 1) N) + γ := by
    ext y w
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      interiorProduct_multisymplecticForm X y,
      interiorProduct_multisymplecticForm (multiXApprox X) y]
    have hx_eq : ∀ ν, extX (multiXApprox X y) ν = extX (X y) ν := fun ν ↦ by
      simp [multiXApprox, extX_apply]
    have hq_eq : ∀ i, extQ (multiXApprox X y) i = extQ (X y) i := fun i ↦ by
      simp [multiXApprox, extQ_apply]
    have hp_eq : ∀ i μ, extP (multiXApprox X y) (i, μ) =
        extP (X y) (i, μ) + multiQDiscrepancy X i μ y := fun i μ ↦ by
      simp [multiXApprox, extP_apply]
    have he_eq : extE (multiXApprox X y) = extE (X y) + multiEDiscrepancy X y := by
      simp [multiXApprox, extE_apply]
    simp only [γ, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      hx_eq, hq_eq, hp_eq, he_eq, add_smul, Finset.sum_add_distrib]
    ring
  have hγ_eq : γ =ᶠ[nhds z]
      interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) -
        extDeriv (canonicalMultihamiltonianForm (m := k + 1) X 0) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have hi := interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm hU hXtilde_cont
      hXtilde_comp hy
    rw [hcan_eq] at hi
    have hpt := congrFun hX_loc y
    rw [Pi.add_apply, hi] at hpt
    rw [Pi.sub_apply, hpt, add_sub_cancel_left]
  have hdiff1 : DifferentiableAt ℝ
      (interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N)) z := by
    let clm := (curryLeftLI (𝕜 := ℝ) (E := ExtendedMultiphaseCoord (k + 2) N) (F := ℝ)
      (n := k + 2)) (multisymplecticForm (k + 1) N)
    have hform : interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) = clm ∘ X := by
      ext y w; simp [interiorProduct_def, clm]
    rw [hform]
    exact clm.differentiableAt.comp z
      ((hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hdiff2 : DifferentiableAt ℝ
      (extDeriv (canonicalMultihamiltonianForm (m := k + 1) X 0)) z := by
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (extDeriv (canonicalMultihamiltonianForm (m := k + 1) X 0)) z := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y ↦ alternatizeUncurryFin (fderiv ℝ
          (canonicalMultihamiltonianForm (m := k + 1) X 0) y)) z
      exact (alternatizeUncurryFinCLM ℝ _ ℝ (n := k + 1)).contDiff.contDiffAt.comp z
        ((hcan_cont.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    exact hcd.differentiableAt (by simp)
  rw [hγ_eq.extDeriv_eq, TauCeti.extDeriv_sub hdiff1 hdiff2,
    (isLocallyMultihamiltonianOn_iff _ _ _).mp hloc z hz,
    extDeriv_extDeriv_apply (hcan_cont.contDiffAt (hU.mem_nhds hz)) (by simp), sub_self]

private lemma reindexFin_rfl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ} (h : a = a) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h α = α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (α β : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (α + β) = reindexFin h α + reindexFin h β := by ext v; simp [reindexFin_apply]

private lemma reindexFin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (c : ℝ) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (c • α) = c • reindexFin h α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) {ι : Type*} (s : Finset ι)
    (f : ι → E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (∑ i ∈ s, f i) = ∑ i ∈ s, reindexFin h (f i) := by ext v; simp [reindexFin_apply]

private lemma wedge_sum_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E [⋀^Fin k]→L[ℝ] ℝ)
    (β : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (∑ i ∈ s, f i) β = ∑ i ∈ s, wedge (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ext u; simp [wedge_def]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha, wedge_add_left, ih]

private lemma curryLeft_reindexFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (hl : a + 1 = b + 1)
    (α : E [⋀^Fin (a + 1)]→L[ℝ] ℝ) (v : E) :
    (reindexFin hl α).curryLeft v = reindexFin h (α.curryLeft v) := by
  ext w; simp only [curryLeft_apply_apply, reindexFin_apply]
  congr 1; ext i; cases i using Fin.cases <;> simp

private lemma reindexFin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) :
    reindexFin h (0 : E [⋀^Fin a]→L[ℝ] ℝ) = 0 := by
  ext v; simp [reindexFin_apply]

private lemma wedge_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    wedge α (0 : E [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  ext u; simp [wedge_def]

private lemma curryLeft_reindexFin_wedge_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a l n : ℕ} (hl : a = l + 1) (h : 1 + a = n + 1)
    (α : E [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) (v : E) :
    (reindexFin h (wedge α ψ)).curryLeft v =
      α ![v] • reindexFin (by omega : a = n) ψ -
        reindexFin (by omega : 1 + l = n) (wedge α ((reindexFin hl ψ).curryLeft v)) := by
  subst hl; ext w
  rw [curryLeft_reindexFin (show 1 + l = n by omega) h, reindexFin_apply, wedge_def,
    curryLeft_pairedWedge, reindexFin_rfl]
  have h0 : α.curryLeft v 0 = α ![v] := by
    rw [curryLeft_apply_apply]; congr 1; ext i; fin_cases i; rfl
  rw [pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply', h0,
    show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num, neg_one_smul ℝ,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    reindexFin_apply, reindexFin_apply, wedge_def, sub_eq_add_neg]
  congr 1

private lemma reindexFin_wedge_one_vecCons_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : ℕ} (α : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) (v : E) (w : Fin l → E) (hw : ∀ j : Fin l, α ![w j] = 0) :
    reindexFin (Nat.add_comm 1 l) (wedge α ψ) (Matrix.vecCons v w) = α ![v] * ψ w := by
  rw [reindexFin_apply, wedge_def]; exact pairedWedge_apply_vecCons_of_forall _ _ α ψ v w hw

private lemma dnxForm_vecCons_eq_zero_of_fst_zero {m N : ℕ}
    {c : ExtendedMultiphaseCoord (m + 1) N} (hc : c.1 = 0)
    (w : Fin m → ExtendedMultiphaseCoord (m + 1) N) :
    dnxForm (m + 1) N (Matrix.vecCons c w) = 0 := by
  rw [dnxForm_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [hc]

private lemma dnxSubForm_vecCons_eq_zero_of_fst_zero {k N : ℕ} (α : Fin (k + 2))
    {c : ExtendedMultiphaseCoord (k + 2) N} (hc : c.1 = 0)
    (w : Fin k → ExtendedMultiphaseCoord (k + 2) N) :
    dnxSubForm α (Matrix.vecCons c w) = 0 := by
  rw [dnxSubForm_apply, dnxForm_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero (1 : Fin (k + 2)) fun j ↦ by simp [hc]

private lemma extDeriv_fun_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {l : ℕ} {g : E → ℝ} {z : E} (hg : DifferentiableAt ℝ g z)
    (α : E [⋀^Fin l]→L[ℝ] ℝ) :
    extDeriv (fun y ↦ g y • α) z =
      reindexFin (Nat.add_comm 1 l)
        (wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g z)) α) := by
  have hleib := TauCeti.extDeriv_function_smul (c := g) (ω := fun _ ↦ α)
    hg (differentiableAt_const α) (x := z)
  have hconst : extDeriv (fun _ : E ↦ α) z = 0 := by
    rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  rw [hconst, smul_zero, zero_add] at hleib
  ext w; change extDeriv (g • fun _ ↦ α) z w = _
  rw [hleib, alternatizeUncurryFin_smulRight_apply, reindexFin_apply, wedge_def,
    pairedWedge_apply, pairedWedge_apply]; simp

private lemma extDeriv_fun_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → E → E [⋀^Fin n]→L[ℝ] F) (z : E) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    extDeriv (fun y ↦ ∑ i ∈ s, g i y) z = ∑ i ∈ s, extDeriv (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : (fun y ↦ g a y + ∑ i ∈ s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := rfl
    rw [hsum, extDeriv_add (hg a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma discrepancyForm_extDeriv_eval {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (v : Fin (k + 3) → ExtendedMultiphaseCoord (k + 2) N) :
    (∑ i : Fin N, ∑ μ : Fin (k + 2),
      reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X i μ) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)))) v) +
    (reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
        (fderiv ℝ (multiEDiscrepancy X) z)) (dnxForm (k + 2) N)) v) = 0 := by
  have hcl := discrepancyForm_closed hN hU hX hloc z hz
  have hQdiff : ∀ i μ, DifferentiableAt ℝ (multiQDiscrepancy X i μ) z := fun i μ ↦
    ((multiQDiscrepancy_contDiffOn hU hX i μ).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hEdiff : DifferentiableAt ℝ (multiEDiscrepancy X) z :=
    ((multiEDiscrepancy_contDiffOn hU hX).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hsum_diff : DifferentiableAt ℝ (fun y : ExtendedMultiphaseCoord (k + 2) N ↦
      ∑ i : Fin N, ∑ μ : Fin (k + 2), multiQDiscrepancy X i μ y •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) z :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun μ _ ↦
      (hQdiff i μ).smul_const _
  change extDeriv ((fun y ↦ ∑ i : Fin N, ∑ μ : Fin (k + 2), multiQDiscrepancy X i μ y •
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) +
      fun y ↦ multiEDiscrepancy X y • dnxForm (k + 2) N) z = 0 at hcl
  rw [extDeriv_add hsum_diff (hEdiff.smul_const _),
    extDeriv_fun_sum Finset.univ _ z fun i _ ↦
      DifferentiableAt.fun_sum fun μ _ ↦ (hQdiff i μ).smul_const _] at hcl
  have hinner : ∀ i : Fin N,
      extDeriv (fun y ↦ ∑ μ : Fin (k + 2), multiQDiscrepancy X i μ y •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))) z =
      ∑ μ : Fin (k + 2), reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X i μ) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ)))) := fun i ↦ by
    rw [extDeriv_fun_sum Finset.univ _ z fun μ _ ↦ (hQdiff i μ).smul_const _]
    refine Finset.sum_congr rfl fun μ _ ↦ extDeriv_fun_smul_const (hQdiff i μ) _
  simp_rw [hinner, extDeriv_fun_smul_const hEdiff] at hcl
  simpa only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using DFunLike.congr_fun hcl v

private lemma discrepancy_wedge_vert_basisX {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ℝ)
    (i : Fin N) (μ : Fin (k + 2))
    {b : ExtendedMultiphaseCoord (k + 2) N} (hbX : b.1 = 0) (hbQ : b.2.1 = 0)
    (σ : Fin (k + 2)) :
    reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))))
        (Matrix.vecCons b (Matrix.vecCons (basisQ i) (fun r ↦ basisX (σ.succAbove r)))) =
      L b * (if μ = σ then (-1 : ℝ) ^ (σ : ℕ) else 0) := by
  rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
      (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hL : ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L ![b] = L b := by
    change ((ofSubsingleton ℝ _ ℝ (0 : Fin 1) L).toAlternatingMap) ![b] = _
    rw [ofSubsingleton_toAlternatingMap]; rfl
  have hrest : reindexFin (show 1 + (k + 1) = k + 2 by omega)
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
        ((reindexFin rfl (reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (dqForm (n := k + 2) i) (dnxSubForm μ)))).curryLeft b))
      (Matrix.vecCons (basisQ i) (fun r ↦ basisX (σ.succAbove r))) = 0 := by
    simp_rw [reindexFin_rfl]
    rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
    simp_rw [reindexFin_rfl]
    have hq0 : dqForm (n := k + 2) (N := N) i ![b] = 0 := by simp [hbQ]
    have hcur0 : (dnxSubForm (m := k + 1) (N := N) μ).curryLeft b = 0 := by
      ext w; rw [curryLeft_apply_apply]
      exact dnxSubForm_vecCons_eq_zero_of_fst_zero μ hbX w
    rw [hq0, zero_smul, hcur0, wedge_zero_right, reindexFin_zero, sub_self,
      wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [hL, hrest, sub_zero, reindexFin_rfl,
    reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun r ↦ by simp [basisX_def]]
  have hqi : dqForm (n := k + 2) (N := N) i ![basisQ i] = 1 := by simp [basisQ_def]
  rw [hqi, one_mul]
  by_cases hμσ : μ = σ
  · subst hμσ; rw [dnxSubForm_basisX_succAbove]; simp
  · rw [dnxSubForm_basisX_succAbove_of_ne hμσ]; simp [hμσ]

private lemma discrepancy_wedge_q_basisX {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ℝ)
    (i j : Fin N) (μ σ : Fin (k + 2)) :
    reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))))
        (Matrix.vecCons (basisQ j)
          (Matrix.vecCons (basisQ i) (fun r ↦ basisX (σ.succAbove r)))) =
      (L (basisQ j) - (if j = i then L (basisQ i) else 0)) *
        (if μ = σ then (-1 : ℝ) ^ (σ : ℕ) else 0) := by
  by_cases hij : j = i
  · subst hij
    have heq := (reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
        (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm μ))))).map_eq_zero_of_eq
      (Matrix.vecCons (basisQ j) (Matrix.vecCons (basisQ j)
        (fun r ↦ basisX (σ.succAbove r))))
      (i := (0 : Fin (k + 3))) (j := 1) rfl (by simp)
    simpa using heq
  · rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
        (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hL : ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L ![basisQ j] =
        L (basisQ j) := by
      change ((ofSubsingleton ℝ _ ℝ (0 : Fin 1) L).toAlternatingMap) ![basisQ j] = _
      rw [ofSubsingleton_toAlternatingMap]; rfl
    have hrest : reindexFin (show 1 + (k + 1) = k + 2 by omega)
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          ((reindexFin rfl (reindexFin (Nat.add_comm 1 (k + 1))
            (wedge (dqForm (n := k + 2) i) (dnxSubForm μ)))).curryLeft (basisQ j)))
        (Matrix.vecCons (basisQ i) (fun r ↦ basisX (σ.succAbove r))) = 0 := by
      simp_rw [reindexFin_rfl]
      rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
      simp_rw [reindexFin_rfl]
      have hq0 : dqForm (n := k + 2) (N := N) i ![basisQ j] = 0 := by simp [basisQ_def, hij]
      have hcur0 : (dnxSubForm (m := k + 1) (N := N) μ).curryLeft (basisQ (n := k + 2) j) = 0 := by
        ext w; rw [curryLeft_apply_apply]
        exact dnxSubForm_vecCons_eq_zero_of_fst_zero μ (by simp [basisQ_def]) _
      rw [hq0, zero_smul, hcur0, wedge_zero_right, reindexFin_zero, sub_self,
        wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    rw [hL, hrest, sub_zero, reindexFin_rfl,
      reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun r ↦ by simp [basisX_def]]
    have hqi : dqForm (n := k + 2) (N := N) i ![basisQ i] = 1 := by simp [basisQ_def]
    rw [hqi, one_mul]
    simp only [hij, ↓reduceIte, sub_zero]
    by_cases hμσ : μ = σ
    · subst hμσ; rw [dnxSubForm_basisX_succAbove]; simp
    · rw [dnxSubForm_basisX_succAbove_of_ne hμσ]; simp [hμσ]

private lemma dnxForm_wedge_vert_basisX_zero {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ℝ)
    {a b : ExtendedMultiphaseCoord (k + 2) N} (ha : a.1 = 0) (hb : b.1 = 0)
    (xs : Fin (k + 1) → ExtendedMultiphaseCoord (k + 2) N) :
    reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          (dnxForm (k + 2) N))
        (Matrix.vecCons a (Matrix.vecCons b xs)) = 0 := by
  rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
    (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hdnx0 : dnxForm (k + 2) N (Matrix.vecCons b xs) = 0 :=
    dnxForm_vecCons_eq_zero_of_fst_zero hb xs
  have hcur : (dnxForm (k + 2) N).curryLeft a = 0 := by
    ext w; rw [curryLeft_apply_apply]
    exact dnxForm_vecCons_eq_zero_of_fst_zero ha w
  simp_rw [reindexFin_rfl]
  rw [hdnx0, mul_zero, hcur, wedge_zero_right, reindexFin_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, sub_zero]

private lemma dnxForm_wedge_vert_basisX {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ℝ)
    {b : ExtendedMultiphaseCoord (k + 2) N} (hb : b.1 = 0) :
    reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          (dnxForm (k + 2) N))
        (Matrix.vecCons b (basisX (n := k + 2) (N := N))) = L b := by
  rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
      (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hL : ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L ![b] = L b := by
    change ((ofSubsingleton ℝ _ ℝ (0 : Fin 1) L).toAlternatingMap) ![b] = _
    rw [ofSubsingleton_toAlternatingMap]; rfl
  have hcur : (dnxForm (k + 2) N).curryLeft b = 0 := by
    ext w; rw [curryLeft_apply_apply]
    exact dnxForm_vecCons_eq_zero_of_fst_zero hb w
  simp_rw [reindexFin_rfl]
  rw [hL, dnxForm_basisX_id, mul_one, hcur, wedge_zero_right, reindexFin_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, sub_zero]

private lemma multiQDiscrepancy_fderiv_vert {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (i : Fin N) (μ : Fin (k + 2))
    {b : ExtendedMultiphaseCoord (k + 2) N} (hbX : b.1 = 0) (hbQ : b.2.1 = 0) :
    fderiv ℝ (multiQDiscrepancy X i μ) z b = 0 := by
  let v := Matrix.vecCons b
    (Matrix.vecCons (basisQ (n := k + 2) i)
      (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s)))
  have heq := discrepancyForm_extDeriv_eval hN hU hX hloc hz v
  have hE0 : reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
        (fderiv ℝ (multiEDiscrepancy X) z)) (dnxForm (k + 2) N)) v = 0 :=
    dnxForm_wedge_vert_basisX_zero _ hbX (by simp [basisQ_def]) _
  rw [hE0, add_zero] at heq
  have hQterm : ∀ (j : Fin N) (ν : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X j ν) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm ν)))) v =
      if j = i ∧ ν = μ then
        fderiv ℝ (multiQDiscrepancy X i μ) z b * (-1 : ℝ) ^ (μ : ℕ) else 0 := by
    intro j ν
    by_cases hji : j = i
    · subst hji
      rw [discrepancy_wedge_vert_basisX _ _ _ hbX hbQ μ]
      by_cases hν : ν = μ <;> simp [hν]
    · rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
          (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        reindexFin_rfl]
      have h1 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm ν))
          (Matrix.vecCons (basisQ (n := k + 2) i)
            (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))) = 0 := by
        rw [reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun s ↦ by simp [basisX_def]]
        simp [basisQ_def, hji]
      have h2 : reindexFin (show 1 + (k + 1) = k + 2 by omega)
          (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
            (fderiv ℝ (multiQDiscrepancy X j ν) z))
            ((reindexFin (Nat.add_comm 1 (k + 1))
              (wedge (dqForm (n := k + 2) j) (dnxSubForm ν))).curryLeft b))
          (Matrix.vecCons (basisQ (n := k + 2) i)
            (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))) = 0 := by
        rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
        simp_rw [reindexFin_rfl]
        have hq0 : dqForm (n := k + 2) (N := N) j ![b] = 0 := by simp [hbQ]
        have hcur0 : (dnxSubForm (m := k + 1) (N := N) ν).curryLeft b = 0 := by
          ext w; rw [curryLeft_apply_apply]
          exact dnxSubForm_vecCons_eq_zero_of_fst_zero ν hbX _
        rw [hq0, zero_smul, hcur0, wedge_zero_right, reindexFin_zero, sub_self,
          wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      rw [h1, h2, mul_zero, sub_zero]
      simp [hji]
  simp_rw [hQterm] at heq
  rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun ν _ ↦ by simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)] at heq
  simp only [and_self, ↓reduceIte, mul_eq_zero] at heq
  exact heq.resolve_right (pow_ne_zero _ (by norm_num))

private lemma multiEDiscrepancy_fderiv_vert {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    {b : ExtendedMultiphaseCoord (k + 2) N} (hbX : b.1 = 0) (hbQ : b.2.1 = 0) :
    fderiv ℝ (multiEDiscrepancy X) z b = 0 := by
  let v := Matrix.vecCons b (basisX (n := k + 2) (N := N))
  have heq := discrepancyForm_extDeriv_eval hN hU hX hloc hz v
  have hQ0 : ∀ (j : Fin N) (ν : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X j ν) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm ν)))) v = 0 := by
    intro j ν
    rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
        (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      reindexFin_rfl]
    have h1 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm ν))
        (basisX (n := k + 2) (N := N)) = 0 := by
      rw [reindexFin_apply, wedge_def]
      exact pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun s ↦ by simp [basisX_def]
    have h2 : reindexFin (show 1 + (k + 1) = k + 2 by omega)
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X j ν) z))
          ((reindexFin (Nat.add_comm 1 (k + 1))
            (wedge (dqForm (n := k + 2) j) (dnxSubForm ν))).curryLeft b))
        (basisX (n := k + 2) (N := N)) = 0 := by
      rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
      simp_rw [reindexFin_rfl]
      have hq0 : dqForm (n := k + 2) (N := N) j ![b] = 0 := by simp [hbQ]
      have hcur0 : (dnxSubForm (m := k + 1) (N := N) ν).curryLeft b = 0 := by
        ext w; rw [curryLeft_apply_apply]
        exact dnxSubForm_vecCons_eq_zero_of_fst_zero ν hbX _
      rw [hq0, zero_smul, hcur0, wedge_zero_right, reindexFin_zero, sub_self,
        wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    rw [h1, h2, mul_zero, sub_zero]
  have hE1 : reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
        (fderiv ℝ (multiEDiscrepancy X) z)) (dnxForm (k + 2) N)) v =
      fderiv ℝ (multiEDiscrepancy X) z b :=
    dnxForm_wedge_vert_basisX _ hbX
  simp_rw [hQ0, Finset.sum_const_zero, zero_add, hE1] at heq
  exact heq

private lemma ofSubsingleton_fderiv_eq {n N : ℕ} (L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ) :
    ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L =
      (∑ μ : Fin n, L (basisX μ) • dxForm μ) +
      (∑ i : Fin N, L (basisQ i) • dqForm i) +
      (∑ i : Fin N, ∑ μ : Fin n, L (basisP i μ) • dpForm i μ) +
      L (basisE n N) • deForm n N := by
  ext v
  have hof : ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L v = L (v 0) := by
    change ((ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) L).toAlternatingMap) v = _
    rw [ofSubsingleton_toAlternatingMap]; rfl
  rw [hof, fderiv_ext_eq_sum L (v 0)]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxForm_apply, dqForm_apply, dpForm_apply,
    deForm_apply, extX_apply, extQ_apply, extP_apply, extE_apply]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma reindexFin_wedge_ofSubsingleton_dnxSub_basisX {k N : ℕ}
    (L : ExtendedMultiphaseCoord (k + 2) N →L[ℝ] ℝ) (μ : Fin (k + 2)) :
    reindexFin (Nat.add_comm 1 (k + 1))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1) L)
          (dnxSubForm (m := k + 1) (N := N) μ))
        (basisX (n := k + 2) (N := N)) =
      L (basisX μ) := by
  let ψ := dnxSubForm (m := k + 1) (N := N) μ
  let sx := ∑ lam : Fin (k + 2), L (basisX lam) • dxForm (N := N) lam
  let sq := ∑ i : Fin N, L (basisQ i) • dqForm (n := k + 2) i
  let sp := ∑ i : Fin N, ∑ κ : Fin (k + 2), L (basisP i κ) • dpForm (n := k + 2) i κ
  let se := L (basisE (k + 2) N) • deForm (k + 2) N
  rw [ofSubsingleton_fderiv_eq L]
  change reindexFin (Nat.add_comm 1 (k + 1)) (wedge (sx + sq + sp + se) ψ) basisX = _
  rw [wedge_add_left (sx + sq + sp) se ψ, wedge_add_left (sx + sq) sp ψ, wedge_add_left sx sq ψ,
    reindexFin_add, reindexFin_add, reindexFin_add]
  have hzero : ∀ (α : ExtendedMultiphaseCoord (k + 2) N [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ ν : Fin (k + 2), α ![basisX ν] = 0) →
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge α ψ) basisX = 0 := fun α hα ↦ by
    rw [reindexFin_apply, wedge_def]
    exact pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun ν ↦ hα _
  have hq0 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge sq ψ) basisX = 0 :=
    hzero sq fun ν ↦ by simp [sq, basisX_def]
  have hp0 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge sp ψ) basisX = 0 :=
    hzero sp fun ν ↦ by simp [sp, basisX_def]
  have he0 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge se ψ) basisX = 0 :=
    hzero se fun ν ↦ by simp [se, basisX_def]
  simp only [ContinuousAlternatingMap.add_apply, hq0, hp0, he0, add_zero]
  dsimp only [sx, ψ]
  rw [wedge_sum_left, reindexFin_sum, ContinuousAlternatingMap.sum_apply,
    Finset.sum_eq_single μ
      (fun lam _ hlam ↦ by
        rw [wedge_smul_left, reindexFin_smul, reindexFin_wedge_dx_dnxSubForm]
        simp [hlam])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ),
    wedge_smul_left, reindexFin_smul, reindexFin_wedge_dx_dnxSubForm]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ↓reduceIte, dnxForm_basisX_id,
    mul_one]

public section

/-! ### Integrability Equations for Multisymplectic Discrepancies (Theorem 1) -/

/-- `multiQDiscrepancy X i μ` has zero derivative along `p_r^κ` (`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiQDiscrepancy_fderiv_p {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (i r : Fin N) (μ κ : Fin (k + 2)) :
    fderiv ℝ (multiQDiscrepancy X i μ) z (basisP r κ) = 0 :=
  multiQDiscrepancy_fderiv_vert hN hU hX hloc hz i μ (by simp [basisP_def]) (by simp [basisP_def])

/-- `multiQDiscrepancy X i μ` has zero derivative along `p` (`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiQDiscrepancy_fderiv_e {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (i : Fin N) (μ : Fin (k + 2)) :
    fderiv ℝ (multiQDiscrepancy X i μ) z (basisE (k + 2) N) = 0 :=
  multiQDiscrepancy_fderiv_vert hN hU hX hloc hz i μ (by simp [basisE_def]) (by simp [basisE_def])

/-- `multiEDiscrepancy X` has zero derivative along `p_r^κ` (`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiEDiscrepancy_fderiv_p {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (r : Fin N) (κ : Fin (k + 2)) :
    fderiv ℝ (multiEDiscrepancy X) z (basisP r κ) = 0 :=
  multiEDiscrepancy_fderiv_vert hN hU hX hloc hz (by simp [basisP_def]) (by simp [basisP_def])

/-- `multiEDiscrepancy X` has zero derivative along `p` (`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiEDiscrepancy_fderiv_e {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U) :
    fderiv ℝ (multiEDiscrepancy X) z (basisE (k + 2) N) = 0 :=
  multiEDiscrepancy_fderiv_vert hN hU hX hloc hz (by simp [basisE_def]) (by simp [basisE_def])

/-- Cross-derivative symmetry `∂(multiQDiscrepancy X i μ)/∂q^j = ∂(multiQDiscrepancy X j μ)/∂q^i`
(`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiQDiscrepancy_fderiv_q_symm {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (i j : Fin N) (μ : Fin (k + 2)) :
    fderiv ℝ (multiQDiscrepancy X i μ) z (basisQ j) =
      fderiv ℝ (multiQDiscrepancy X j μ) z (basisQ i) := by
  by_cases hij : j = i
  · subst hij; rfl
  let v := Matrix.vecCons (basisQ (n := k + 2) j)
    (Matrix.vecCons (basisQ (n := k + 2) i)
      (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s)))
  have heq := discrepancyForm_extDeriv_eval hN hU hX hloc hz v
  have hE0 : reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
        (fderiv ℝ (multiEDiscrepancy X) z)) (dnxForm (k + 2) N)) v = 0 :=
    dnxForm_wedge_vert_basisX_zero _ (by simp [basisQ_def]) (by simp [basisQ_def]) _
  rw [hE0, add_zero] at heq
  have hQterm : ∀ (l : Fin N) (ν : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X l ν) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm l) (dnxSubForm ν)))) v =
      (if ν = μ ∧ l = i then
        fderiv ℝ (multiQDiscrepancy X i μ) z (basisQ j) * (-1 : ℝ) ^ (μ : ℕ) else 0) -
      (if ν = μ ∧ l = j then
        fderiv ℝ (multiQDiscrepancy X j μ) z (basisQ i) * (-1 : ℝ) ^ (μ : ℕ) else 0) := by
    intro l ν
    by_cases hli : l = i
    · subst hli
      rw [discrepancy_wedge_q_basisX _ _ _ _ μ]
      by_cases hν : ν = μ <;> simp [hν, hij, Ne.symm hij]
    · by_cases hlj : l = j
      · subst hlj
        have hv_swap : v = Matrix.vecCons (basisQ (n := k + 2) i)
            (Matrix.vecCons (basisQ (n := k + 2) l)
              (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))) ∘
            Equiv.swap (0 : Fin (k + 3)) 1 := by
          funext r
          cases r using Fin.cases with
          | zero => simp [v]
          | succ s =>
            cases s using Fin.cases with
            | zero => simp [v]
            | succ t =>
              have h0 : t.succ.succ ≠ (0 : Fin (k + 3)) := Fin.succ_ne_zero _
              have h1 : t.succ.succ ≠ (1 : Fin (k + 3)) := fun h ↦
                Fin.succ_ne_zero t (Fin.succ_inj.mp h)
              simp [v, Equiv.swap_apply_of_ne_of_ne h0 h1]
        let φ := reindexFin (Nat.add_comm 1 (k + 2))
          (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
            (fderiv ℝ (multiQDiscrepancy X l ν) z))
            (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm l) (dnxSubForm ν))))
        have hsw : φ v = -φ (Matrix.vecCons (basisQ (n := k + 2) i)
            (Matrix.vecCons (basisQ (n := k + 2) l)
              (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s)))) := by
          have h := φ.toAlternatingMap.map_swap (Matrix.vecCons (basisQ (n := k + 2) i)
            (Matrix.vecCons (basisQ (n := k + 2) l)
              (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))))
            (i := 0) (j := 1) Fin.zero_ne_one
          simpa [hv_swap] using h
        change φ v = _
        rw [hsw, discrepancy_wedge_q_basisX _ _ _ _ μ]
        by_cases hν : ν = μ <;> simp [hν, hli, Ne.symm hli]
      · rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
            (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
          ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          reindexFin_rfl]
        have h1 : reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm l) (dnxSubForm ν))
            (Matrix.vecCons (basisQ (n := k + 2) i)
              (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))) = 0 := by
          rw [reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun s ↦ by simp [basisX_def]]
          simp [basisQ_def, hli]
        have h2 : reindexFin (show 1 + (k + 1) = k + 2 by omega)
            (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
              (fderiv ℝ (multiQDiscrepancy X l ν) z))
              ((reindexFin (Nat.add_comm 1 (k + 1))
                (wedge (dqForm (n := k + 2) l) (dnxSubForm ν))).curryLeft (basisQ j)))
            (Matrix.vecCons (basisQ (n := k + 2) i)
              (fun s : Fin (k + 1) ↦ basisX (N := N) (μ.succAbove s))) = 0 := by
          rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
          simp_rw [reindexFin_rfl]
          have hq0 : dqForm (n := k + 2) (N := N) l ![basisQ j] = 0 := by
            simp [basisQ_def, hlj]
          have hcur0 : (dnxSubForm (m := k + 1) (N := N) ν).curryLeft
              (basisQ (n := k + 2) j) = 0 := by
            ext w; rw [curryLeft_apply_apply]
            exact dnxSubForm_vecCons_eq_zero_of_fst_zero ν (by simp [basisQ_def]) _
          rw [hq0, zero_smul, hcur0, wedge_zero_right, reindexFin_zero, sub_self,
            wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        rw [h1, h2, mul_zero, sub_zero]
        simp [hli, hlj]
  simp_rw [hQterm, Finset.sum_sub_distrib] at heq
  rw [Finset.sum_comm] at heq
  have hs1 : (∑ x : Fin (k + 2), ∑ l : Fin N,
      if x = μ ∧ l = i then fderiv ℝ (multiQDiscrepancy X i μ) z (basisQ j) * (-1 : ℝ) ^ (μ : ℕ)
      else 0) =
      fderiv ℝ (multiQDiscrepancy X i μ) z (basisQ j) * (-1 : ℝ) ^ (μ : ℕ) := by
    rw [Finset.sum_eq_single μ (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
        (fun hμ ↦ absurd (Finset.mem_univ μ) hμ),
      Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have hs2 : (∑ l : Fin N, ∑ x : Fin (k + 2),
      if x = μ ∧ l = j then fderiv ℝ (multiQDiscrepancy X j μ) z (basisQ i) * (-1 : ℝ) ^ (μ : ℕ)
      else 0) =
      fderiv ℝ (multiQDiscrepancy X j μ) z (basisQ i) * (-1 : ℝ) ^ (μ : ℕ) := by
    rw [Finset.sum_eq_single j (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
      Finset.sum_eq_single μ (fun x _ hx ↦ by simp [hx])
        (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    simp
  rw [hs1, hs2, ← sub_mul, mul_eq_zero] at heq
  exact sub_eq_zero.mp (heq.resolve_right (pow_ne_zero _ (by norm_num)))

/-- Mixed compatibility equation
`∂(multiEDiscrepancy X)/∂q^i = ∑ μ, ∂(multiQDiscrepancy X i μ)/∂x^μ` (`2 ≤ n = k + 2`, `0 < N`). -/
theorem multiEDiscrepancy_fderiv_q {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U) (i : Fin N) :
    fderiv ℝ (multiEDiscrepancy X) z (basisQ i) =
      ∑ μ : Fin (k + 2), fderiv ℝ (multiQDiscrepancy X i μ) z (basisX μ) := by
  let v := Matrix.vecCons (basisQ (n := k + 2) i) (basisX (n := k + 2) (N := N))
  have heq := discrepancyForm_extDeriv_eval hN hU hX hloc hz v
  have hE1 : reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
        (fderiv ℝ (multiEDiscrepancy X) z)) (dnxForm (k + 2) N)) v =
      fderiv ℝ (multiEDiscrepancy X) z (basisQ i) :=
    dnxForm_wedge_vert_basisX _ (by simp [basisQ_def])
  have hQ1 : ∀ (j : Fin N) (μ : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 2))
        (wedge (ofSubsingleton ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (0 : Fin 1)
          (fderiv ℝ (multiQDiscrepancy X j μ) z))
          (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm μ)))) v =
      if j = i then -fderiv ℝ (multiQDiscrepancy X i μ) z (basisX μ) else 0 := by
    intro j μ
    rw [← curryLeft_apply_apply, curryLeft_reindexFin_wedge_one (a := k + 2) (l := k + 1)
        (n := k + 2) rfl (Nat.add_comm 1 (k + 2)),
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hfirst : reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm j) (dnxSubForm μ))
        (basisX (n := k + 2) (N := N)) = 0 := by
      rw [reindexFin_apply, wedge_def]
      exact pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun s ↦ by simp [basisX_def]
    simp_rw [reindexFin_rfl]
    rw [hfirst, mul_zero, zero_sub, curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1))]
    simp_rw [reindexFin_rfl]
    have hcur : (dnxSubForm (m := k + 1) (N := N) μ).curryLeft (basisQ (n := k + 2) i) = 0 := by
      ext w; rw [curryLeft_apply_apply]
      exact dnxSubForm_vecCons_eq_zero_of_fst_zero μ (by simp [basisQ_def]) _
    by_cases hji : j = i
    · subst hji
      have hq1 : dqForm (n := k + 2) (N := N) j ![basisQ j] = 1 := by simp [basisQ_def]
      rw [hq1, one_smul, hcur, wedge_zero_right, reindexFin_zero, sub_zero,
        reindexFin_wedge_ofSubsingleton_dnxSub_basisX]
      simp
    · have hq0 : dqForm (n := k + 2) (N := N) j ![basisQ i] = 0 := by
        simp [basisQ_def, hji]
      rw [hq0, zero_smul, hcur, wedge_zero_right, reindexFin_zero, sub_self,
        wedge_zero_right, reindexFin_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      simp [hji]
  simp_rw [hQ1] at heq
  rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at heq
  simp only [↓reduceIte, Finset.sum_neg_distrib, hE1] at heq
  linarith

end

end Papers.arxiv_1010_0337
