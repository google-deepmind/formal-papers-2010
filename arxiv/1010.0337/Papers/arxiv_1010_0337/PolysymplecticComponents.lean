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
public import Papers.arxiv_1010_0337.PolysymplecticForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const

/-!
# Polysymplectic Component Equations and Reverse Classification

This module defines the canonical Hamiltonian section `canonicalPolyhamiltonianSection`
(Equations (24) and (28)) and the repaired component PDE system
`IsPolyhamiltonianComponentsWithOn` / `IsPolyhamiltonianComponentsOn` (Equation (27)), proves
coordinate-calculus helpers, and establishes the reverse direction of Theorem 2: component
equations imply `i_X ω̂ = d_V f`.

## Main declarations

- `canonicalPolyhamiltonianSection`: canonical Hamiltonian section `f^a = p_i^a X^i + f₀^a`.
- `IsPolyhamiltonianComponentsWithOn`, `IsPolyhamiltonianComponentsOn`: repaired component PDEs.
- `interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection`: `i_X ω̂ = d_V f`.
- `IsPolyhamiltonianComponentsOn.isGloballyPolyhamiltonianOn`: component equations imply global
  (hence local) polyhamiltonianness.

## Source correspondence

- Section 3 (`main.tex`, lines 430–480): Equations (24), (27), (28),
  and reverse implication of Theorem 2.
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap Manifold

public section

/-! ### Canonical Polyhamiltonian Section and Component Equations (Theorem 2) -/

/-- Canonical Hamiltonian section `f^a(z) = p_i^a X^i(z) + f₀^a(z)` associated with a vertical
vector field `X` and potential functions `f₀^a` (Equations (24) and (28)). -/
def canonicalPolyhamiltonianSection {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ)
    (z : OrdinaryMultiphaseCoord n N nHat) (a : Fin nHat) : ℝ :=
  (∑ i : Fin N, ordP z (i, a) * (X z).1 i) + f₀ a z

theorem canonicalPolyhamiltonianSection_def {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    canonicalPolyhamiltonianSection X f₀ z =
      fun a ↦ (∑ i : Fin N, ordP z (i, a) * (X z).1 i) + f₀ a z := by
  ext a; unfold canonicalPolyhamiltonianSection; rfl

@[simp] theorem canonicalPolyhamiltonianSection_apply {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ)
    (z : OrdinaryMultiphaseCoord n N nHat) (a : Fin nHat) :
    canonicalPolyhamiltonianSection X f₀ z a =
      (∑ i : Fin N, ordP z (i, a) * (X z).1 i) + f₀ a z := by
  unfold canonicalPolyhamiltonianSection; rfl

/-- Repaired component conditions (1) and (2) of Theorem 2 (Equation (27)) on `U`
with explicit smooth potential functions `f₀^a` (`- ∂f₀^a/∂q^i` repairs the printed `+` sign). -/
def IsPolyhamiltonianComponentsWithOn {n N nHat : ℕ}
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ) : Prop :=
  (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ a) U) ∧
  ∀ z ∈ U,
    (∀ (i : Fin N) (k : Fin N) (b : Fin nHat),
      fderiv ℝ (fun y ↦ (X y).1 i) z (0, vBasisP k b) = 0) ∧
    (∀ (a : Fin nHat) (k : Fin N) (b : Fin nHat),
      fderiv ℝ (f₀ a) z (0, vBasisP k b) = 0) ∧
    (∀ (i : Fin N) (a : Fin nHat),
      (X z).2 (i, a) =
        -(∑ j : Fin N, ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i)) -
          fderiv ℝ (f₀ a) z (0, vBasisQ i))

theorem isPolyhamiltonianComponentsWithOn_iff {n N nHat : ℕ}
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ) :
    IsPolyhamiltonianComponentsWithOn U X f₀ ↔
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ a) U) ∧
      ∀ z ∈ U,
        (∀ (i : Fin N) (k : Fin N) (b : Fin nHat),
          fderiv ℝ (fun y ↦ (X y).1 i) z (0, vBasisP k b) = 0) ∧
        (∀ (a : Fin nHat) (k : Fin N) (b : Fin nHat),
          fderiv ℝ (f₀ a) z (0, vBasisP k b) = 0) ∧
        (∀ (i : Fin N) (a : Fin nHat),
          (X z).2 (i, a) =
            -(∑ j : Fin N, ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i)) -
              fderiv ℝ (f₀ a) z (0, vBasisQ i)) :=
  Iff.rfl

/-- A vertical vector field `X` satisfies the polysymplectic Hamiltonian component equations on
`U` if there exist smooth potential functions `f₀^a` on `U` satisfying
`IsPolyhamiltonianComponentsWithOn U X f₀` (Theorem 2). -/
def IsPolyhamiltonianComponentsOn {n N nHat : ℕ}
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) : Prop :=
  ∃ f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ,
    IsPolyhamiltonianComponentsWithOn U X f₀

theorem isPolyhamiltonianComponentsOn_iff {n N nHat : ℕ}
    (U : Set (OrdinaryMultiphaseCoord n N nHat))
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat) :
    IsPolyhamiltonianComponentsOn U X ↔
      ∃ f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ,
        IsPolyhamiltonianComponentsWithOn U X f₀ :=
  Iff.rfl

end


private lemma vcoord_decomp {N nHat : ℕ} (v : VerticalOrdinaryCoord N nHat) :
    v = (∑ i : Fin N, v.1 i • vBasisQ i) +
        (∑ i : Fin N, ∑ a : Fin nHat, v.2 (i, a) • vBasisP i a) := by
  ext i
  · simp [vBasisQ_def, vBasisP_def, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · rcases i with ⟨j, a⟩
    have h1 : (∑ x : Fin N, v.1 x • vBasisQ (nHat := nHat) x).2 (j, a) = 0 := by
      simp [vBasisQ_def, Prod.snd_sum]
    have h2 :
        (∑ x : Fin N, ∑ b : Fin nHat, v.2 (x, b) • vBasisP x b).2 (j, a) = v.2 (j, a) := by
      simp only [Prod.snd_sum, Finset.sum_apply, vBasisP_def]
      rw [Finset.sum_eq_single j
          (fun x _ hx ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hx.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single a
          (fun b _ hb ↦ by simp [hb.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    change v.2 (j, a) =
      (∑ x : Fin N, v.1 x • vBasisQ (nHat := nHat) x).2 (j, a) +
        (∑ x : Fin N, ∑ b : Fin nHat, v.2 (x, b) • vBasisP x b).2 (j, a)
    rw [h1, h2, zero_add]

private lemma fderiv_slice_eq {n N nHat : ℕ} {g : OrdinaryMultiphaseCoord n N nHat → ℝ}
    {z : OrdinaryMultiphaseCoord n N nHat} (hg : DifferentiableAt ℝ g z)
    (v : VerticalOrdinaryCoord N nHat) :
    fderiv ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ g (z.1, w)) z.2 v =
      fderiv ℝ g z (0, v) := by
  let emb : VerticalOrdinaryCoord N nHat →L[ℝ] OrdinaryMultiphaseCoord n N nHat :=
    ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)
  have hcomp : (fun w : VerticalOrdinaryCoord N nHat ↦ g (z.1, w)) =
      g ∘ fun w ↦ (z.1, 0) + emb w := by ext w; simp [emb]
  rw [hcomp]
  have hshift : HasFDerivAt (fun w : VerticalOrdinaryCoord N nHat ↦ (z.1, 0) + emb w) emb z.2 := by
    simpa using (emb.hasFDerivAt.const_add (z.1, 0))
  have hpt : (z.1, 0) + emb z.2 = z := by ext <;> simp [emb]
  have hgd : HasFDerivAt g (fderiv ℝ g ((z.1, 0) + emb z.2)) ((z.1, 0) + emb z.2) := by
    rw [hpt]; exact hg.hasFDerivAt
  rw [(hgd.comp z.2 hshift).fderiv]; simp [emb]

public section

/-- Expansion of a vertical directional derivative in Darboux basis vectors. -/
theorem fderiv_vertical_eq_sum {n N nHat : ℕ}
    (L : OrdinaryMultiphaseCoord n N nHat →L[ℝ] ℝ) (v : VerticalOrdinaryCoord N nHat) :
    L (0, v) = (∑ i : Fin N, v.1 i * L (0, vBasisQ i)) +
              (∑ i : Fin N, ∑ a : Fin nHat, v.2 (i, a) * L (0, vBasisP i a)) := by
  have hv : ((0 : Fin n → ℝ), v) =
      (∑ i : Fin N, v.1 i • ((0 : Fin n → ℝ), vBasisQ i)) +
      (∑ i : Fin N, ∑ a : Fin nHat, v.2 (i, a) • ((0 : Fin n → ℝ), vBasisP i a)) := by
    conv_lhs => rw [vcoord_decomp v]
    ext i <;> simp [vBasisQ_def, vBasisP_def, Prod.fst_sum, Prod.snd_sum]
  rw [hv, map_add, _root_.map_sum, _root_.map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_smul, smul_eq_mul]

/-- Smoothness of the `q^i` component of a smooth vertical vector field. -/
theorem ordQ_contDiffOn {n N nHat : ℕ} {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (i : Fin N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ (X y).1 i) U :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))).contDiff.comp_contDiffOn hX

/-- Differentiability of the `q^i` component of a differentiable vertical vector field. -/
theorem ordQ_differentiableAt {n N nHat : ℕ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    {z : OrdinaryMultiphaseCoord n N nHat} (hX : DifferentiableAt ℝ X z) (i : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (X y).1 i) z :=
  (differentiableAt_pi.mp (differentiableAt_fst.comp z hX)) i

/-- Differentiability of the `p_i^a` component of a differentiable vertical vector field. -/
theorem ordP_differentiableAt {n N nHat : ℕ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    {z : OrdinaryMultiphaseCoord n N nHat} (hX : DifferentiableAt ℝ X z)
    (i : Fin N) (a : Fin nHat) :
    DifferentiableAt ℝ (fun y ↦ (X y).2 (i, a)) z :=
  (differentiableAt_pi.mp (differentiableAt_snd.comp z hX)) (i, a)

/-- Smoothness of the coordinate projection `ordP · (j, a)`. -/
theorem ordP_coord_contDiff (n N nHat : ℕ) (j : Fin N) (a : Fin nHat) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : OrdinaryMultiphaseCoord n N nHat ↦ ordP y (j, a)) := by
  let L : OrdinaryMultiphaseCoord n N nHat →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (j, a)).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)))
  have hL : (fun y : OrdinaryMultiphaseCoord n N nHat ↦ ordP y (j, a)) = L := by
    ext y; simp [L, ordP_apply]
  rw [hL]; exact L.contDiff

/-- Vertical directional derivative of the coordinate projection `ordP · (j, a)`. -/
theorem ordP_coord_fderiv_vertical {n N nHat : ℕ}
    (z : OrdinaryMultiphaseCoord n N nHat) (j : Fin N) (a : Fin nHat)
    (v : VerticalOrdinaryCoord N nHat) :
    fderiv ℝ (fun y : OrdinaryMultiphaseCoord n N nHat ↦ ordP y (j, a)) z (0, v) =
      v.2 (j, a) := by
  let L : OrdinaryMultiphaseCoord n N nHat →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (j, a)).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)))
  have hL : (fun y : OrdinaryMultiphaseCoord n N nHat ↦ ordP y (j, a)) = L := by
    ext y; simp [L, ordP_apply]
  rw [hL, ContinuousLinearMap.fderiv]; rfl

/-- Evaluation of `d_V(i_X ω̂)` on vertical tangent vectors. -/
theorem verticalExtDeriv_interiorProduct_eval {n N nHat : ℕ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    {z : OrdinaryMultiphaseCoord n N nHat} (hX : DifferentiableAt ℝ X z)
    (v w : VerticalOrdinaryCoord N nHat) (a : Fin nHat) :
    verticalExtDeriv (fun y ↦ (polysymplecticForm N nHat).curryLeft (X y)) z ![v, w] a =
      (∑ i : Fin N, w.2 (i, a) * fderiv ℝ (fun y ↦ (X y).1 i) z (0, v)) -
      (∑ i : Fin N, w.1 i * fderiv ℝ (fun y ↦ (X y).2 (i, a)) z (0, v)) -
      ((∑ i : Fin N, v.2 (i, a) * fderiv ℝ (fun y ↦ (X y).1 i) z (0, w)) -
       (∑ i : Fin N, v.1 i * fderiv ℝ (fun y ↦ (X y).2 (i, a)) z (0, w))) := by
  rw [verticalExtDeriv_def]
  let α : VerticalOrdinaryCoord N nHat →
      VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ) :=
    fun y ↦ (polysymplecticForm N nHat).curryLeft (X (z.1, y))
  have hXslice : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦ X (z.1, y)) z.2 :=
    hX.comp z.2 ((differentiableAt_const (c := z.1)).prodMk differentiableAt_id)
  have hαdiff : DifferentiableAt ℝ α z.2 := by
    let clm : VerticalOrdinaryCoord N nHat →L[ℝ]
        (VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) :=
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := VerticalOrdinaryCoord N nHat)
        (F := Fin nHat → ℝ) (n := 1)).toContinuousLinearMap
        (polysymplecticForm N nHat)
    exact clm.differentiableAt.comp z.2 hXslice
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hαdiff v w, Pi.sub_apply]
  have heval : ∀ u : VerticalOrdinaryCoord N nHat,
      (fun y : VerticalOrdinaryCoord N nHat ↦ α y (fun _ ↦ u)) =
        fun y a' ↦ ∑ i : Fin N,
          (u.2 (i, a') • (X (z.1, y)).1 i - u.1 i • (X (z.1, y)).2 (i, a')) := by
    intro u; ext y a'
    simp only [α, interiorProduct_polysymplecticForm_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hderiv_u : ∀ (u dir : VerticalOrdinaryCoord N nHat),
      fderiv ℝ (fun y : VerticalOrdinaryCoord N nHat ↦ α y (fun _ ↦ u)) z.2 dir a =
        (∑ i : Fin N, u.2 (i, a) * fderiv ℝ (fun y ↦ (X y).1 i) z (0, dir)) -
        (∑ i : Fin N, u.1 i * fderiv ℝ (fun y ↦ (X y).2 (i, a)) z (0, dir)) := by
    intro u dir
    have hpair : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦ (z.1, y)) z.2 :=
      (differentiableAt_const (c := z.1)).prodMk differentiableAt_id
    have hdiff_sub : ∀ i a', DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
        u.2 (i, a') • (X (z.1, y)).1 i - u.1 i • (X (z.1, y)).2 (i, a')) z.2 := by
      intro i a'
      have hQi : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
          (X (z.1, y)).1 i) z.2 :=
        (differentiableAt_pi.mp (differentiableAt_fst.comp z.2 hXslice)) i
      have hPi : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
          (X (z.1, y)).2 (i, a')) z.2 :=
        (differentiableAt_pi.mp (differentiableAt_snd.comp z.2 hXslice)) (i, a')
      exact (hQi.const_smul (u.2 (i, a'))).sub (hPi.const_smul (u.1 i))
    have hpi_diff : ∀ a' : Fin nHat, DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
        ∑ i : Fin N, (u.2 (i, a') • (X (z.1, y)).1 i - u.1 i • (X (z.1, y)).2 (i, a'))) z.2 :=
      fun a' ↦ DifferentiableAt.fun_sum fun i _ ↦ hdiff_sub i a'
    rw [heval u, fderiv_pi hpi_diff, ContinuousLinearMap.pi_apply,
      fderiv_fun_sum (fun i _ ↦ hdiff_sub i a), _root_.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQi : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
        (X (z.1, y)).1 i) z.2 :=
      (differentiableAt_pi.mp (differentiableAt_fst.comp z.2 hXslice)) i
    have hPi : DifferentiableAt ℝ (fun y : VerticalOrdinaryCoord N nHat ↦
        (X (z.1, y)).2 (i, a)) z.2 :=
      (differentiableAt_pi.mp (differentiableAt_snd.comp z.2 hXslice)) (i, a)
    have hsub_eq : (fun y : VerticalOrdinaryCoord N nHat ↦
        u.2 (i, a) • (X (z.1, y)).1 i - u.1 i • (X (z.1, y)).2 (i, a)) =
        (u.2 (i, a) • fun y : VerticalOrdinaryCoord N nHat ↦ (X (z.1, y)).1 i) -
          (u.1 i • fun y : VerticalOrdinaryCoord N nHat ↦ (X (z.1, y)).2 (i, a)) := rfl
    rw [hsub_eq, fderiv_sub (hQi.const_smul _) (hPi.const_smul _), _root_.sub_apply,
      fderiv_const_smul hQi, fderiv_const_smul hPi,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_slice_eq (ordQ_differentiableAt hX i) dir,
      fderiv_slice_eq (ordP_differentiableAt hX i a) dir]
  rw [hderiv_u w v, hderiv_u v w]

/-- Evaluation of `d_V f` for a section `f` of `π^* T̂`. -/
theorem verticalExtDeriv_section_eval {n N nHat : ℕ}
    {f : OrdinaryMultiphaseCoord n N nHat → (Fin nHat → ℝ)}
    {z : OrdinaryMultiphaseCoord n N nHat}
    (hf : DifferentiableAt ℝ f z) (v : VerticalOrdinaryCoord N nHat) (a : Fin nHat) :
    verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (f y)) z ![v] a =
      fderiv ℝ (fun y ↦ f y a) z (0, v) := by
  rw [verticalExtDeriv_def]
  let constCLM := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (VerticalOrdinaryCoord N nHat)
    (Fin nHat → ℝ) (Fin 0)).toLinearIsometry.toContinuousLinearMap
  have hcomp : (fun w : VerticalOrdinaryCoord N nHat ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
        (f (z.1, w))) =
      constCLM ∘ fun w ↦ f (z.1, w) := by ext w u a'; simp [constCLM]
  have hf_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ f (z.1, w)) z.2 :=
    hf.comp z.2 ((differentiableAt_const (c := z.1)).prodMk differentiableAt_id)
  rw [hcomp, TauCeti.extDeriv_apply_fin_one, fderiv_comp z.2 constCLM.differentiableAt hf_slice,
    ContinuousLinearMap.comp_apply, constCLM.fderiv]
  have hconst_val : constCLM (fderiv ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ f (z.1, w)) z.2 v)
      ![] a = fderiv ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ f (z.1, w)) z.2 v a := rfl
  have hfa : DifferentiableAt ℝ (fun y ↦ f y a) z := (differentiableAt_pi.mp hf) a
  rw [hconst_val, fderiv_pi (fun a' ↦ (differentiableAt_pi.mp hf_slice) a'),
    ContinuousLinearMap.pi_apply, fderiv_slice_eq hfa v]

/-! ### Reverse Direction: Component Equations Imply `i_X ω̂ = d_V f` -/

/-- Under the repaired component equations (`IsPolyhamiltonianComponentsWithOn U X f₀`),
the canonical section `f = canonicalPolyhamiltonianSection X f₀` satisfies `i_X ω̂ = d_V f` on `U`
(Equations (21) and (27)). -/
theorem interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    {f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsPolyhamiltonianComponentsWithOn U X f₀)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U) :
    (polysymplecticForm N nHat).curryLeft (X z) =
      verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X f₀ y)) z := by
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hf₀z : ∀ a, DifferentiableAt ℝ (f₀ a) z := fun a ↦
    ((hcomp.1 a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hsec_diff : DifferentiableAt ℝ (canonicalPolyhamiltonianSection X f₀) z := by
    refine differentiableAt_pi.mpr fun a ↦ ?_
    have hsum : DifferentiableAt ℝ
        (fun y ↦ (∑ i : Fin N, ordP y (i, a) * (X y).1 i) + f₀ a y) z :=
      (DifferentiableAt.fun_sum fun i _ ↦
        ((ordP_coord_contDiff n N nHat i a).contDiffAt.differentiableAt (by simp)).mul
          (ordQ_differentiableAt hXz i)).add (hf₀z a)
    simpa only [canonicalPolyhamiltonianSection_def] using hsum
  obtain ⟨hXP, hf₀P, hXPq⟩ := hcomp.2 z hz
  ext v a
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv, verticalExtDeriv_section_eval hsec_diff (v 0) a,
    interiorProduct_polysymplecticForm_apply]
  have hfa : (fun y ↦ canonicalPolyhamiltonianSection X f₀ y a) =
      fun y ↦ (∑ j : Fin N, ordP y (j, a) * (X y).1 j) + f₀ a y := by
    ext y; rw [canonicalPolyhamiltonianSection_apply]
  have hterm_diff : ∀ j : Fin N, DifferentiableAt ℝ (fun y ↦ ordP y (j, a) * (X y).1 j) z :=
    fun j ↦ ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp)).mul
      (ordQ_differentiableAt hXz j)
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin N, ordP y (j, a) * (X y).1 j) z :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j
  rw [hfa, fderiv_fun_add hsum_diff (hf₀z a), _root_.add_apply,
    fderiv_fun_sum fun j _ ↦ hterm_diff j, _root_.sum_apply]
  have hderiv_term : ∀ (j : Fin N) (w : VerticalOrdinaryCoord N nHat),
      fderiv ℝ (fun y ↦ ordP y (j, a) * (X y).1 j) z (0, w) =
        w.2 (j, a) * (X z).1 j +
          ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, w) := fun j w ↦ by
    rw [fderiv_fun_mul ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp))
        (ordQ_differentiableAt hXz j),
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ordP_coord_fderiv_vertical]; ring
  simp_rw [hderiv_term, Finset.sum_add_distrib]
  have hqderiv : ∀ j : Fin N, fderiv ℝ (fun y ↦ (X y).1 j) z (0, v 0) =
      ∑ i : Fin N, (v 0).1 i * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i) := fun j ↦ by
    rw [fderiv_vertical_eq_sum]
    simp_rw [hXP j, mul_zero, Finset.sum_const_zero, add_zero]
  have hf₀deriv : fderiv ℝ (f₀ a) z (0, v 0) =
      ∑ i : Fin N, (v 0).1 i * fderiv ℝ (f₀ a) z (0, vBasisQ i) := by
    rw [fderiv_vertical_eq_sum]
    simp_rw [hf₀P a, mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [hqderiv, hf₀deriv, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i ↦
    ordP z (j, a) * ((v 0).1 i * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i)))]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hXPq i a]
  have hfactor :
      (∑ j : Fin N, ordP z (j, a) * ((v 0).1 i * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i))) =
        (∑ j : Fin N, ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i)) *
          (v 0).1 i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]
  simp only [Matrix.cons_val_zero]
  ring

/-- The component equations on an open set `U` imply global (hence local) polyhamiltonianness
on `U`. -/
theorem IsPolyhamiltonianComponentsOn.isGloballyPolyhamiltonianOn {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsPolyhamiltonianComponentsOn U X) :
    IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X := by
  rw [isGloballyPolyhamiltonianOn_iff]
  rcases hcomp with ⟨f₀, hf₀⟩
  refine ⟨canonicalPolyhamiltonianSection X f₀, ?_, fun z hz ↦
    interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection hU hX hf₀ hz⟩
  have hsec : canonicalPolyhamiltonianSection X f₀ =
      fun z a ↦ (∑ i : Fin N, ordP z (i, a) * (X z).1 i) + f₀ a z := by
    ext z a; rw [canonicalPolyhamiltonianSection_apply]
  rw [hsec]
  refine contDiffOn_pi.mpr fun a ↦ ?_
  exact (ContDiffOn.sum fun i _ ↦
    ((ordP_coord_contDiff n N nHat i a).contDiffOn).mul (ordQ_contDiffOn hX i)).add (hf₀.1 a)

end

end Papers.arxiv_1010_0337
