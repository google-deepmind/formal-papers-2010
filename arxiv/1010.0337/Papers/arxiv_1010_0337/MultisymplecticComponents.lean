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
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Multisymplectic Component Equations and Wedge Identities

This module defines the canonical Hamiltonian `m`-form `canonicalMultihamiltonianForm`
(Equations (10), (15), and (16)) and the repaired component PDE system
`IsMultihamiltonianComponentsWithOn` / `IsMultihamiltonianComponentsOn` (Equations (13) and (14)),
proves coordinate calculus and base-volume wedge identities, and relates
`canonicalMultihamiltonianForm X 0` to `i_X θ` (Equation (12)).

## Main declarations

- `canonicalMultihamiltonianForm`: canonical Hamiltonian `m`-form `f` (Equations (10), (15)–(16)).
- `IsMultihamiltonianComponentsWithOn`, `IsMultihamiltonianComponentsOn`: repaired component PDE
  system (Equations (13) and (14)).
- `reindexFin_wedge_dx_dnxSubForm`, `reindexFin_wedge_dx_dnxSubSubForm`: wedge product identities
  with contracted base volume forms.
- `canonicalMultihamiltonianForm_zero_eq_interiorProduct_multicanonical`: identification
  `canonicalMultihamiltonianForm X 0 = i_X θ` (Equation (12)).

## Source correspondence

- Section 2 (`main.tex`, lines 280–364): Equations (10), (12),
  (13)–(16).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap

public section

/-! ### Canonical Multihamiltonian Form and Component Equations (Theorem 1) -/

/-- Canonical Hamiltonian `m`-form `f = f^μ d^n x_μ + (1/2) f_i^{μν} dq^i ∧ d^n x_{μν}`
associated with a vector field `X` and potentials `f₀^μ` on `ExtendedMultiphaseCoord (m + 1) N`,
where `f^μ = p_i^μ X^i + p X^μ + f₀^μ` and `f_i^{μν} = p_i^ν X^μ - p_i^μ X^ν`
(Equations (10), (15), and (16)). -/
noncomputable def canonicalMultihamiltonianForm {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ)
    (z : ExtendedMultiphaseCoord (m + 1) N) :
    ExtendedMultiphaseCoord (m + 1) N [⋀^Fin m]→L[ℝ] ℝ :=
  (∑ μ : Fin (m + 1),
    ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) •
      dnxSubForm μ) +
    match m with
    | 0 => 0
    | k + 1 =>
      (1 / 2 : ℝ) •
        ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
          (extP z (i, ν) * extX (X z) μ - extP z (i, μ) * extX (X z) ν) •
            reindexFin (Nat.add_comm 1 k)
              (ContinuousAlternatingMap.wedge (dqForm i)
                (dnxSubSubForm (m := k) (N := N) μ ν))

theorem canonicalMultihamiltonianForm_def {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ)
    (z : ExtendedMultiphaseCoord (m + 1) N) :
    canonicalMultihamiltonianForm X f₀ z =
      (∑ μ : Fin (m + 1),
        ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) •
          dnxSubForm μ) +
        match m with
        | 0 => 0
        | k + 1 =>
          (1 / 2 : ℝ) •
            ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
              (extP z (i, ν) * extX (X z) μ - extP z (i, μ) * extX (X z) ν) •
                reindexFin (Nat.add_comm 1 k)
                  (ContinuousAlternatingMap.wedge (dqForm i)
                    (dnxSubSubForm (m := k) (N := N) μ ν)) := by
  unfold canonicalMultihamiltonianForm; rfl

/-- Repaired component conditions (1) and (2) of Theorem 1 (Equations (13) and (14)) on `U` with
explicit smooth potential functions `f₀^μ` (`- ∂f₀^μ/∂q^i` and `- ∂f₀^μ/∂x^μ` repair the printed
`+` signs). -/
def IsMultihamiltonianComponentsWithOn {m N : ℕ}
    (U : Set (ExtendedMultiphaseCoord (m + 1) N))
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ) : Prop :=
  (∀ μ, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ μ) U) ∧
  ∀ z ∈ U,
    (∀ (μ : Fin (m + 1)) (k : Fin N) (κ : Fin (m + 1)),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisP k κ) = 0) ∧
    (∀ (μ : Fin (m + 1)),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisE (m + 1) N) = 0) ∧
    (∀ (i : Fin N) (k : Fin N) (κ : Fin (m + 1)),
      fderiv ℝ (fun y ↦ extQ (X y) i) z (basisP k κ) = 0) ∧
    (∀ (i : Fin N),
      fderiv ℝ (fun y ↦ extQ (X y) i) z (basisE (m + 1) N) = 0) ∧
    (∀ (μ : Fin (m + 1)) (k : Fin N) (κ : Fin (m + 1)),
      fderiv ℝ (f₀ μ) z (basisP k κ) = 0) ∧
    (∀ (μ : Fin (m + 1)),
      fderiv ℝ (f₀ μ) z (basisE (m + 1) N) = 0) ∧
    (1 < N → ∀ (μ : Fin (m + 1)) (k : Fin N),
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ k) = 0) ∧
    (∀ (i : Fin N) (μ : Fin (m + 1)),
      extP (X z) (i, μ) =
        -extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
        (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
        (∑ ν : Fin (m + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
        (∑ ν : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) -
        fderiv ℝ (f₀ μ) z (basisQ i)) ∧
    (extE (X z) =
      -extE z * (∑ μ : Fin (m + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) -
      (∑ μ : Fin (m + 1), fderiv ℝ (f₀ μ) z (basisX μ)))

theorem isMultihamiltonianComponentsWithOn_iff {m N : ℕ}
    (U : Set (ExtendedMultiphaseCoord (m + 1) N))
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ) :
    IsMultihamiltonianComponentsWithOn U X f₀ ↔
      (∀ μ, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ μ) U) ∧
      ∀ z ∈ U,
        (∀ (μ : Fin (m + 1)) (k : Fin N) (κ : Fin (m + 1)),
          fderiv ℝ (fun y ↦ extX (X y) μ) z (basisP k κ) = 0) ∧
        (∀ (μ : Fin (m + 1)),
          fderiv ℝ (fun y ↦ extX (X y) μ) z (basisE (m + 1) N) = 0) ∧
        (∀ (i : Fin N) (k : Fin N) (κ : Fin (m + 1)),
          fderiv ℝ (fun y ↦ extQ (X y) i) z (basisP k κ) = 0) ∧
        (∀ (i : Fin N),
          fderiv ℝ (fun y ↦ extQ (X y) i) z (basisE (m + 1) N) = 0) ∧
        (∀ (μ : Fin (m + 1)) (k : Fin N) (κ : Fin (m + 1)),
          fderiv ℝ (f₀ μ) z (basisP k κ) = 0) ∧
        (∀ (μ : Fin (m + 1)),
          fderiv ℝ (f₀ μ) z (basisE (m + 1) N) = 0) ∧
        (1 < N → ∀ (μ : Fin (m + 1)) (k : Fin N),
          fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ k) = 0) ∧
        (∀ (i : Fin N) (μ : Fin (m + 1)),
          extP (X z) (i, μ) =
            -extE z * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ i) -
            (∑ j : Fin N, extP z (j, μ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisQ i)) +
            (∑ ν : Fin (m + 1), extP z (i, ν) * fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX ν)) -
            (∑ ν : Fin (m + 1), extP z (i, μ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisX ν)) -
            fderiv ℝ (f₀ μ) z (basisQ i)) ∧
        (extE (X z) =
          -extE z * (∑ μ : Fin (m + 1), fderiv ℝ (fun y ↦ extX (X y) μ) z (basisX μ)) -
          (∑ i : Fin N, ∑ μ : Fin (m + 1),
            extP z (i, μ) * fderiv ℝ (fun y ↦ extQ (X y) i) z (basisX μ)) -
          (∑ μ : Fin (m + 1), fderiv ℝ (f₀ μ) z (basisX μ))) :=
  Iff.rfl

/-- A vector field `X` satisfies the multisymplectic Hamiltonian component equations on `U`
if there exist smooth potential functions `f₀^μ` on `U` satisfying
`IsMultihamiltonianComponentsWithOn U X f₀` (Theorem 1). -/
def IsMultihamiltonianComponentsOn {m N : ℕ}
    (U : Set (ExtendedMultiphaseCoord (m + 1) N))
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) : Prop :=
  ∃ f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ,
    IsMultihamiltonianComponentsWithOn U X f₀

theorem isMultihamiltonianComponentsOn_iff {m N : ℕ}
    (U : Set (ExtendedMultiphaseCoord (m + 1) N))
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) :
    IsMultihamiltonianComponentsOn U X ↔
      ∃ f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ,
        IsMultihamiltonianComponentsWithOn U X f₀ :=
  Iff.rfl

end

/-! ### Coordinate Calculus and Wedge Identities -/

private lemma coord_decomp {n N : ℕ} (v : ExtendedMultiphaseCoord n N) :
    v = (∑ μ : Fin n, extX v μ • basisX μ) +
        (∑ i : Fin N, extQ v i • basisQ i) +
        (∑ i : Fin N, ∑ μ : Fin n, extP v (i, μ) • basisP i μ) +
        extE v • basisE n N := by
  ext j
  · simp [basisX_def, basisQ_def, basisP_def, basisE_def, Prod.fst_sum, Finset.sum_apply,
      Pi.single_apply]
  · simp [basisX_def, basisQ_def, basisP_def, basisE_def, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.single_apply]
  · rcases j with ⟨i, μ⟩
    have hP : (∑ k : Fin N, ∑ κ : Fin n, extP v (k, κ) • basisP k κ).2.2.1 (i, μ) =
        v.2.2.1 (i, μ) := by
      have hsum : (∑ k : Fin N, ∑ κ : Fin n, extP v (k, κ) • basisP k κ).2.2.1 =
          ∑ k : Fin N, ∑ κ : Fin n, (extP v (k, κ) • basisP k κ).2.2.1 := by
        simp [Prod.fst_sum, Prod.snd_sum]
      rw [hsum]
      simp only [Finset.sum_apply, basisP_def]
      rw [Finset.sum_eq_single i
          (fun k _ hk ↦ Finset.sum_eq_zero fun κ _ ↦ by simp [hk.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single μ
          (fun κ _ hκ ↦ by simp [hκ.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hX0 : (∑ κ : Fin n, extX v κ • basisX (N := N) κ).2.2.1 (i, μ) = 0 := by
      simp [basisX_def, Prod.snd_sum]
    have hQ0 : (∑ k : Fin N, extQ v k • basisQ (n := n) k).2.2.1 (i, μ) = 0 := by
      simp [basisQ_def, Prod.snd_sum]
    have hE0 : (extE v • basisE n N).2.2.1 (i, μ) = 0 := by
      simp [basisE_def]
    simp only [extP_apply] at hP
    simp only [extP_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [hX0, hQ0, hP, hE0, zero_add, zero_add, add_zero]
  · simp [basisX_def, basisQ_def, basisP_def, basisE_def, Prod.snd_sum]

private noncomputable def extPCLM (n N : ℕ) (i : Fin N) (μ : Fin n) :
    ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin n ↦ ℝ) (i, μ)).comp
    ((ContinuousLinearMap.fst ℝ (Fin N × Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
          ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ))))

private lemma extPCLM_eq (n N : ℕ) (i : Fin N) (μ : Fin n) :
    (fun y : ExtendedMultiphaseCoord n N ↦ extP y (i, μ)) = extPCLM n N i μ := by
  ext y; simp [extPCLM]

private noncomputable def extECLM (n N : ℕ) : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin N × Fin n → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
        ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))

private lemma extECLM_eq (n N : ℕ) :
    (fun y : ExtendedMultiphaseCoord n N ↦ extE y) = extECLM n N := by
  ext y; simp [extECLM]

public section

/-- Expansion of a linear functional on `ExtendedMultiphaseCoord n N` in Darboux basis vectors. -/
theorem fderiv_ext_eq_sum {n N : ℕ}
    (L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ) (v : ExtendedMultiphaseCoord n N) :
    L v = (∑ μ : Fin n, extX v μ * L (basisX μ)) +
          (∑ i : Fin N, extQ v i * L (basisQ i)) +
          (∑ i : Fin N, ∑ μ : Fin n, extP v (i, μ) * L (basisP i μ)) +
          extE v * L (basisE n N) := by
  conv_lhs => rw [coord_decomp v]
  simp only [map_add, _root_.map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- Smoothness of the `x^μ` component of a smooth vector field. -/
theorem extX_contDiffOn {n N : ℕ} {U : Set (ExtendedMultiphaseCoord n N)}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (μ : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ extX (X y) μ) U := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp (projXCLM n N)
  have hfun : (fun y ↦ extX (X y) μ) = L ∘ X := by ext y; simp [L]
  rw [hfun]
  exact L.contDiff.comp_contDiffOn hX

/-- Smoothness of the `q^i` component of a smooth vector field. -/
theorem extQ_contDiffOn {n N : ℕ} {U : Set (ExtendedMultiphaseCoord n N)}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (i : Fin N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ extQ (X y) i) U := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
          ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))
  have hfun : (fun y ↦ extQ (X y) i) = L ∘ X := by ext y; simp [L]
  rw [hfun]
  exact L.contDiff.comp_contDiffOn hX

/-- Smoothness of the `p_i^μ` component of a smooth vector field. -/
theorem extP_contDiffOn {n N : ℕ} {U : Set (ExtendedMultiphaseCoord n N)}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (i : Fin N) (μ : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ extP (X y) (i, μ)) U := by
  have hfun : (fun y ↦ extP (X y) (i, μ)) = extPCLM n N i μ ∘ X := by
    ext y; exact congrFun (extPCLM_eq n N i μ) (X y)
  rw [hfun]
  exact (extPCLM n N i μ).contDiff.comp_contDiffOn hX

/-- Smoothness of the `p` component of a smooth vector field. -/
theorem extE_contDiffOn {n N : ℕ} {U : Set (ExtendedMultiphaseCoord n N)}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ extE (X y)) U := by
  have hfun : (fun y ↦ extE (X y)) = extECLM n N ∘ X := by
    ext y; exact congrFun (extECLM_eq n N) (X y)
  rw [hfun]
  exact (extECLM n N).contDiff.comp_contDiffOn hX

/-- Differentiability of `extX (X ·) μ`. -/
theorem extX_differentiableAt {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hX : DifferentiableAt ℝ X z) (μ : Fin n) :
    DifferentiableAt ℝ (fun y ↦ extX (X y) μ) z := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) μ).comp (projXCLM n N)
  have hfun : (fun y ↦ extX (X y) μ) = L ∘ X := by ext y; simp [L]
  rw [hfun]
  exact L.differentiableAt.comp z hX

/-- Differentiability of `extQ (X ·) i`. -/
theorem extQ_differentiableAt {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hX : DifferentiableAt ℝ X z) (i : Fin N) :
    DifferentiableAt ℝ (fun y ↦ extQ (X y) i) z := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
          ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))
  have hfun : (fun y ↦ extQ (X y) i) = L ∘ X := by ext y; simp [L]
  rw [hfun]
  exact L.differentiableAt.comp z hX

/-- Differentiability of `extP (X ·) (i, μ)`. -/
theorem extP_differentiableAt {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hX : DifferentiableAt ℝ X z) (i : Fin N) (μ : Fin n) :
    DifferentiableAt ℝ (fun y ↦ extP (X y) (i, μ)) z := by
  have hfun : (fun y ↦ extP (X y) (i, μ)) = extPCLM n N i μ ∘ X := by
    ext y; exact congrFun (extPCLM_eq n N i μ) (X y)
  rw [hfun]
  exact (extPCLM n N i μ).differentiableAt.comp z hX

/-- Differentiability of `extE (X ·)`. -/
theorem extE_differentiableAt {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hX : DifferentiableAt ℝ X z) :
    DifferentiableAt ℝ (fun y ↦ extE (X y)) z := by
  have hfun : (fun y ↦ extE (X y)) = extECLM n N ∘ X := by
    ext y; exact congrFun (extECLM_eq n N) (X y)
  rw [hfun]
  exact (extECLM n N).differentiableAt.comp z hX

/-- Smoothness of the coordinate projection `extP · (i, μ)`. -/
theorem extP_coord_contDiff (n N : ℕ) (i : Fin N) (μ : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ExtendedMultiphaseCoord n N ↦ extP y (i, μ)) := by
  rw [extPCLM_eq]
  exact (extPCLM n N i μ).contDiff

/-- Smoothness of the coordinate projection `extE`. -/
theorem extE_coord_contDiff (n N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ExtendedMultiphaseCoord n N ↦ extE y) := by
  rw [extECLM_eq]
  exact (extECLM n N).contDiff

/-- Directional derivative of the coordinate projection `extP · (i, μ)`. -/
theorem extP_coord_fderiv {n N : ℕ} (z v : ExtendedMultiphaseCoord n N) (i : Fin N) (μ : Fin n) :
    fderiv ℝ (fun y : ExtendedMultiphaseCoord n N ↦ extP y (i, μ)) z v = extP v (i, μ) := by
  rw [extPCLM_eq, ContinuousLinearMap.fderiv]
  exact (congrFun (extPCLM_eq n N i μ) v).symm

/-- Directional derivative of the coordinate projection `extE`. -/
theorem extE_coord_fderiv {n N : ℕ} (z v : ExtendedMultiphaseCoord n N) :
    fderiv ℝ (fun y : ExtendedMultiphaseCoord n N ↦ extE y) z v = extE v := by
  rw [extECLM_eq, ContinuousLinearMap.fderiv]
  exact (congrFun (extECLM_eq n N) v).symm

end

private lemma dnxSubForm_eq_zero_of_exists_fst_eq_zero {m N : ℕ} (μ : Fin (m + 1))
    (w : Fin m → ExtendedMultiphaseCoord (m + 1) N) (h : ∃ k : Fin m, (w k).1 = 0) :
    dnxSubForm μ w = 0 := by
  obtain ⟨k, hk⟩ := h; rw [dnxSubForm_apply, dnxForm_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero k.succ fun j ↦ by simp [hk]

private lemma reindexFin_rfl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ} (h : a = a) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h α = α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (c : ℝ) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (c • α) = c • reindexFin h α := by ext v; simp [reindexFin_apply]

private lemma curryLeft_reindexFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (hl : a + 1 = b + 1)
    (α : E [⋀^Fin (a + 1)]→L[ℝ] ℝ) (v : E) :
    (reindexFin hl α).curryLeft v = reindexFin h (α.curryLeft v) := by
  ext w; simp only [curryLeft_apply_apply, reindexFin_apply]
  congr 1; ext i; cases i using Fin.cases <;> simp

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

private lemma eq_eval_basisX_smul_dnxForm {m N : ℕ}
    (α : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (hvert : ∀ w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N,
      (∃ j, (w j).1 = 0) → α w = 0) :
    α = α basisX • dnxForm (m + 1) N := by
  let ι : (Fin (m + 1) → ℝ) →ₗ[ℝ] ExtendedMultiphaseCoord (m + 1) N :=
    { toFun := fun x ↦ (x, 0, 0, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let β : (Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ := α.toAlternatingMap.compLinearMap ι
  have hdrop : ∀ w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N,
      α w = β (fun j ↦ (w j).1) := by
    intro w
    let aux (k : ℕ) : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N :=
      fun j ↦ if (j : ℕ) < k then ι (w j).1 else w j
    have hind : ∀ k ≤ m + 1, α w = α (aux k) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < m + 1 := Nat.lt_of_succ_le hk
        let j₀ : Fin (m + 1) := ⟨k, hk'⟩
        have hup1 : aux (k + 1) = Function.update (aux k) j₀ (ι (w j₀).1) := by
          ext j
          · by_cases hj : j = j₀
            · subst hj; simp [aux, j₀]
            · have hjv : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
              by_cases hlt : (j : ℕ) < k <;>
                simp [aux, Function.update, hj, hlt, hjv,
                  show (j : ℕ) < k + 1 ↔ (j : ℕ) < k ∨ (j : ℕ) = k by omega]
          · by_cases hj : j = j₀
            · subst hj; simp [aux, j₀, ι]
            · have hjv : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
              by_cases hlt : (j : ℕ) < k <;>
                simp [aux, Function.update, hj, hlt, hjv,
                  show (j : ℕ) < k + 1 ↔ (j : ℕ) < k ∨ (j : ℕ) = k by omega]
          · by_cases hj : j = j₀
            · subst hj; simp [aux, j₀, ι]
            · have hjv : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
              by_cases hlt : (j : ℕ) < k <;>
                simp [aux, Function.update, hj, hlt, hjv,
                  show (j : ℕ) < k + 1 ↔ (j : ℕ) < k ∨ (j : ℕ) = k by omega]
          · by_cases hj : j = j₀
            · subst hj; simp [aux, j₀, ι]
            · have hjv : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
              by_cases hlt : (j : ℕ) < k <;>
                simp [aux, Function.update, hj, hlt, hjv,
                  show (j : ℕ) < k + 1 ↔ (j : ℕ) < k ∨ (j : ℕ) = k by omega]
        have hup0 : aux k = Function.update (aux k) j₀ (w j₀) := by
          ext j <;> by_cases hj : j = j₀ <;> simp [aux, hj, j₀]
        have hsplit : w j₀ = ι (w j₀).1 + (0, (w j₀).2) := by ext <;> simp [ι]
        have hadd : α (Function.update (aux k) j₀ (ι (w j₀).1 + (0, (w j₀).2))) =
            α (Function.update (aux k) j₀ (ι (w j₀).1)) +
              α (Function.update (aux k) j₀ (0, (w j₀).2)) :=
          α.toAlternatingMap.map_update_add (aux k) j₀ (ι (w j₀).1) (0, (w j₀).2)
        have hzero : α (Function.update (aux k) j₀ (0, (w j₀).2)) = 0 :=
          hvert _ ⟨j₀, by simp⟩
        rw [ih (Nat.le_of_lt hk'), hup0, hsplit, hadd, hzero, add_zero, hup1]
    have hfin := hind (m + 1) le_rfl
    have haux : aux (m + 1) = fun j ↦ ι (w j).1 := funext fun j ↦ by simp [aux, j.isLt]
    rw [hfin, haux]; rfl
  have hdet := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin (m + 1))) β
  have hbasis : (fun j : Fin (m + 1) ↦ ι (Pi.basisFun ℝ (Fin (m + 1)) j)) = basisX := by
    ext j <;> simp [ι, basisX_def]
  have hval : β (Pi.basisFun ℝ (Fin (m + 1))) = α basisX := by
    change α (fun j ↦ ι (Pi.basisFun ℝ (Fin (m + 1)) j)) = α basisX; rw [hbasis]
  ext w
  rw [hdrop w, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  conv_lhs => rw [hdet]
  rw [_root_.smul_apply, hval, smul_eq_mul, Pi.basisFun_det, dnxForm_apply]
  rfl

public section

/-- Wedge product identity `dx^lam ∧ d^n x_μ = δ^lam_μ d^n x` (`n = m + 1`). -/
theorem reindexFin_wedge_dx_dnxSubForm {m N : ℕ} (lam μ : Fin (m + 1)) :
    reindexFin (Nat.add_comm 1 m) (wedge (dxForm (N := N) lam) (dnxSubForm (m := m) μ)) =
      if lam = μ then dnxForm (m + 1) N else 0 := by
  let g := reindexFin (Nat.add_comm 1 m) (wedge (dxForm (N := N) lam) (dnxSubForm (m := m) μ))
  have hvert : ∀ w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N,
      (∃ j, (w j).1 = 0) → g w = 0 := by
    rintro w ⟨j, hj⟩
    rw [reindexFin_apply, wedge_def, pairedWedge_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    let k : Fin (1 + m) := (finCongr (Nat.add_comm 1 m)).symm j
    have hk : (w (finCongr (Nat.add_comm 1 m) k)).1 = 0 := by simpa [k] using hj
    by_cases hσ : σ 0 = k
    · have h0_eq : Fin.castAdd m (0 : Fin 1) = 0 := by ext; simp
      have h0 : (w (finCongr (Nat.add_comm 1 m) (σ (Fin.castAdd m 0)))).1 lam = 0 := by
        rw [h0_eq, hσ]; exact congrFun hk lam
      have hdx : dxForm (N := N) lam
          (fun i ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.castAdd m i))) = 0 := by
        rw [dxForm_apply]; exact h0
      simp only [ContinuousLinearMap.mul_apply']
      change Equiv.Perm.sign σ • ((dxForm (N := N) lam
          (fun i ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.castAdd m i)))) *
        dnxSubForm (m := m) (N := N) μ
          (fun j ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.natAdd 1 j)))) = 0
      rw [hdx, zero_mul, smul_zero]
    · have heq : ∃ c : Fin m, σ (Fin.natAdd 1 c) = k := by
        have h0 : (σ.symm k).val ≠ 0 := fun h ↦ hσ (by
          rw [← Equiv.apply_symm_apply σ k]; congr 1; exact Fin.ext h.symm)
        refine ⟨⟨(σ.symm k).val - 1, by have := (σ.symm k).isLt; omega⟩, ?_⟩
        have hinj : Fin.natAdd 1 ⟨(σ.symm k).val - 1, by have := (σ.symm k).isLt; omega⟩ =
            σ.symm k := Fin.ext (by simp; omega)
        rw [hinj, Equiv.apply_symm_apply]
      obtain ⟨c, hc⟩ := heq
      have hd : dnxSubForm (m := m) (N := N) μ
          (fun j ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.natAdd 1 j))) = 0 :=
        dnxSubForm_eq_zero_of_exists_fst_eq_zero μ _ ⟨c, by simpa [hc] using hk⟩
      simp only [ContinuousLinearMap.mul_apply']
      change Equiv.Perm.sign σ • ((dxForm (N := N) lam
          (fun i ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.castAdd m i)))) *
        dnxSubForm (m := m) (N := N) μ
          (fun j ↦ (w ∘ ⇑(finCongr (Nat.add_comm 1 m))) (σ (Fin.natAdd 1 j)))) = 0
      rw [hd, mul_zero, smul_zero]
  have hg := eq_eval_basisX_smul_dnxForm g hvert
  let v : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N :=
    Matrix.vecCons (basisX lam) (fun j : Fin m ↦ basisX (lam.succAbove j))
  have hdnx : dnxForm (m + 1) N v = (-1 : ℝ) ^ (lam : ℕ) := by
    rw [← dnxSubForm_basisX_succAbove (N := N) lam, dnxSubForm_apply]
  have hgv : g v = if lam = μ then (-1 : ℝ) ^ (lam : ℕ) else 0 := by
    cases m with
    | zero =>
      have hlam0 : lam = 0 := Fin.eq_zero lam
      have hμ0 : μ = 0 := Fin.eq_zero μ
      subst hlam0; subst hμ0
      have hsub0 : dnxSubForm (m := 0) (N := N) 0 =
          constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) 1 := by
        ext w; rw [dnxSubForm_apply, dnxForm_apply]
        let A : Matrix (Fin 1) (Fin 1) ℝ :=
          fun i j ↦ (Matrix.vecCons (basisX (N := N) 0) w i).1 j
        change Matrix.det A = _; rw [Matrix.det_fin_one]; simp [A]
      change (reindexFin (Nat.add_comm 1 0)
        (wedge (dxForm (N := N) 0) (dnxSubForm (m := 0) 0))) v = _
      rw [reindexFin_apply, hsub0, wedge_def, pairedWedge_apply_zero_right]
      simp [v]
    | succ k =>
      have hcur := curryLeft_reindexFin_wedge_one (a := k + 1) (l := k) (n := k + 1)
        rfl (Nat.add_comm 1 (k + 1)) (dxForm (N := N) lam) (dnxSubForm (m := k + 1) μ)
        (basisX lam)
      have hgv' : g v = (g.curryLeft (basisX lam)) (fun j ↦ basisX (lam.succAbove j)) := by
        rw [curryLeft_apply_apply]
      rw [hgv', hcur]
      have h0 : reindexFin (show 1 + k = k + 1 by omega)
          (wedge (dxForm (N := N) lam) ((reindexFin rfl (dnxSubForm (m := k + 1) μ)).curryLeft
            (basisX lam))) (fun j : Fin (k + 1) ↦ basisX (lam.succAbove j)) = 0 := by
        rw [reindexFin_apply, wedge_def]
        exact pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun j ↦ by
          simp [(lam.succAbove_ne _).symm]
      rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        h0, sub_zero, reindexFin_rfl]
      have hdx1 : (dxForm (N := N) lam) ![basisX lam] = 1 := by simp [basisX_def]
      rw [hdx1, one_mul]
      by_cases hlamμ : lam = μ
      · subst hlamμ
        rw [show (if lam = lam then (-1 : ℝ) ^ (lam : ℕ) else 0) = (-1 : ℝ) ^ (lam : ℕ) by simp]
        exact dnxSubForm_basisX_succAbove lam
      · rw [show (if lam = μ then (-1 : ℝ) ^ (lam : ℕ) else 0) = 0 by simp [hlamμ]]
        exact dnxSubForm_basisX_succAbove_of_ne (Ne.symm hlamμ)
  have hval : g basisX = if lam = μ then 1 else 0 := by
    have hpt := DFunLike.congr_fun hg v
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdnx, hgv] at hpt
    have hpow : ((-1 : ℝ) ^ (lam : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    split_ifs at hpt ⊢
    · exact mul_right_cancel₀ hpow (by simpa using hpt.symm)
    · exact (mul_eq_zero.mp hpt.symm).resolve_right hpow
  change g = if lam = μ then dnxForm (m + 1) N else 0
  rw [hg, hval]; split_ifs <;> simp

/-- Wedge product identity `dx^lam ∧ d^n x_{μν} = δ^lam_ν d^n x_μ - δ^lam_μ d^n x_ν`
(`n = k + 2`). -/
theorem reindexFin_wedge_dx_dnxSubSubForm {k N : ℕ} (lam μ ν : Fin (k + 2)) :
    reindexFin (Nat.add_comm 1 k)
        (wedge (dxForm (N := N) lam) (dnxSubSubForm (m := k) (N := N) μ ν)) =
      (if lam = ν then dnxSubForm (m := k + 1) μ else 0) -
        (if lam = μ then dnxSubForm (m := k + 1) ν else 0) := by
  have h := congrArg (fun φ : ExtendedMultiphaseCoord (k + 2) N [⋀^Fin (k + 2)]→L[ℝ] ℝ ↦
      φ.curryLeft (basisX ν)) (reindexFin_wedge_dx_dnxSubForm (m := k + 1) (N := N) lam μ)
  rw [curryLeft_reindexFin_wedge_one (a := k + 1) (l := k) (n := k + 1)
    rfl (Nat.add_comm 1 (k + 1))] at h
  have hleft : (dxForm (N := N) lam) ![basisX ν] = if lam = ν then 1 else 0 := by
    simp [basisX_def, Pi.single_apply]
  have hcur : (reindexFin (rfl : k + 1 = k + 1) (dnxSubForm (m := k + 1) (N := N) μ)).curryLeft
      (basisX ν) = dnxSubSubForm (m := k) μ ν := by
    rw [reindexFin_rfl, dnxSubSubForm_def]
  rw [hleft, hcur, reindexFin_rfl, ite_smul, one_smul, zero_smul] at h
  have hright : (if lam = μ then dnxForm (k + 2) N else 0).curryLeft (basisX ν) =
      if lam = μ then dnxSubForm (m := k + 1) (N := N) ν else 0 := by
    split_ifs with hlamμ <;> simp [dnxSubForm_def]
  rw [hright] at h
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm

/-- Simplified expansion of `canonicalMultihamiltonianForm (m := k + 1)` using antisymmetry of
`d^n x_{μν}`. -/
theorem canonicalMultihamiltonianForm_succ_eq {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N)
    (f₀ : Fin (k + 2) → ExtendedMultiphaseCoord (k + 2) N → ℝ)
    (z : ExtendedMultiphaseCoord (k + 2) N) :
    canonicalMultihamiltonianForm (m := k + 1) X f₀ z =
      (∑ μ : Fin (k + 2),
        ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) •
          dnxSubForm μ) -
      ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
        (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
  rw [canonicalMultihamiltonianForm_def]
  dsimp only
  rw [sub_eq_add_neg]
  congr 1
  have hanti : ∀ i : Fin N,
      (∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
        (extP z (i, ν) * extX (X z) μ - extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) =
      (- (2 : ℝ)) • ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
        (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
    intro i
    have hsub : ∀ μ ν : Fin (k + 2),
        (extP z (i, ν) * extX (X z) μ - extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) =
        (extP z (i, ν) * extX (X z) μ) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) -
        (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
      intro μ ν; ext w; simp [sub_mul]
    simp only [hsub, Finset.sum_sub_distrib]
    have hswap : (∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2), (extP z (i, ν) * extX (X z) μ) •
        reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) =
        -∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2), (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hneg_r : reindexFin (Nat.add_comm 1 k)
            (wedge (dqForm i) (dnxSubSubForm (m := k) (N := N) ν μ)) =
          -reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν)) := by
        rw [dnxSubSubForm_antisymm ν μ]
        ext w
        simp [reindexFin_apply, wedge_def, pairedWedge_apply]
      rw [hneg_r, smul_neg]
    rw [hswap]
    ext w
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    ring
  simp_rw [hanti, ← Finset.smul_sum, smul_smul]
  ext w
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  ring

/-- When `f₀ = 0`, `canonicalMultihamiltonianForm X 0` (`m = k + 1`) coincides with the
contraction `i_X θ` (Equation (12)). -/
theorem canonicalMultihamiltonianForm_zero_eq_interiorProduct_multicanonical {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N)
    (z : ExtendedMultiphaseCoord (k + 2) N) :
    canonicalMultihamiltonianForm (m := k + 1) X 0 z =
      interiorProduct X (multicanonicalForm (m := k + 1) (N := N)) z := by
  rw [canonicalMultihamiltonianForm_succ_eq, interiorProduct_multicanonicalForm]
  simp

end

end Papers.arxiv_1010_0337
