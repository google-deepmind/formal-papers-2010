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
public import Papers.arxiv_1010_0337.PolysymplecticComponents
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Classification of Polysymplectic Hamiltonian Vector Fields

This module proves the forward direction and local classification equivalence of Theorem 2
of Forger and Salles (`arXiv:1010.0337v1`) when `2 ≤ nHat`.

## Main declarations

- `exists_components_of_locallyPolyhamiltonianOn_ball`: forward integrability on a ball
  (`2 ≤ nHat`).
- `locallyPolyhamiltonianOn_ball_iff_components`: Theorem 2 equivalence on a ball.
- `locallyPolyhamiltonianOn_iff_locally_components`: Theorem 2 local equivalence on an open set `U`.

## Source correspondence

- Section 3 (`main.tex`, lines 454–480): Theorem 2
  and Equation (27).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap Manifold

/-! ### Private Helpers for Forward Integrability -/

private lemma vBasisQ_fst {N nHat : ℕ} (i j : Fin N) :
    (vBasisQ (N := N) (nHat := nHat) i).1 j = if j = i then 1 else 0 := by
  simp [vBasisQ_def, Pi.single_apply]

private lemma vBasisQ_snd {N nHat : ℕ} (i j : Fin N) (a : Fin nHat) :
    (vBasisQ (N := N) (nHat := nHat) i).2 (j, a) = 0 := by
  simp [vBasisQ_def]

private lemma vBasisP_fst {N nHat : ℕ} (k j : Fin N) (b : Fin nHat) :
    (vBasisP (N := N) (nHat := nHat) k b).1 j = 0 := by
  simp [vBasisP_def]

private lemma vBasisP_snd {N nHat : ℕ} (k j : Fin N) (b a : Fin nHat) :
    (vBasisP (N := N) (nHat := nHat) k b).2 (j, a) = if j = k ∧ a = b then 1 else 0 := by
  simp [vBasisP_def, Pi.single_apply, Prod.mk.injEq]

private lemma ordP_contDiffOn {n N nHat : ℕ} {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (i : Fin N) (a : Fin nHat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ (X y).2 (i, a)) U :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nHat ↦ ℝ) (i, a)).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))).contDiff.comp_contDiffOn hX

private lemma contDiffOn_fderiv_apply_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ g y v) U := by
  intro z hz
  have hgat : ContDiffAt ℝ (⊤ : ℕ∞) g z := hg.contDiffAt (hU.mem_nhds hz)
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ g) z := hgat.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z hfd).contDiffWithinAt

private lemma fderiv_apply_const_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    {v : E} (hv : ∀ y ∈ U, fderiv ℝ g y v = 0) {z : E} (hz : z ∈ U) (w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) z w = 0 := by
  have hev : (fun y ↦ fderiv ℝ g y v) =ᶠ[nhds z] 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy; exact hv y hy
  rw [hev.fderiv_eq]; simp

private lemma poly_p_indep_of_loc {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U) (j k : Fin N) (b : Fin nHat) :
    fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisP k b) = 0 := by
  rw [isLocallyPolyhamiltonianOn_iff] at hloc
  let a : Fin nHat := if b = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hab : b ≠ a := by
    dsimp only [a]; split_ifs with hb
    · subst hb; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact hb
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h0 := congrFun (DFunLike.congr_fun (hloc z hz) ![vBasisP k b, vBasisP j a]) a
  rw [verticalExtDeriv_interiorProduct_eval hXz (vBasisP k b) (vBasisP j a) a] at h0
  simp only [vBasisP_fst, vBasisP_snd, zero_mul, Finset.sum_const_zero, sub_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ite_mul, one_mul, ↓reduceIte, hab.symm,
    and_false] at h0
  simpa [vBasisP_fst, vBasisP_snd, Finset.sum_ite_eq', hab.symm] using h0

private lemma poly_p_comp_p_deriv_of_loc {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U) (i k : Fin N) (a b : Fin nHat) :
    fderiv ℝ (fun y ↦ (X y).2 (i, a)) z (0, vBasisP k b) =
      if b = a then -fderiv ℝ (fun y ↦ (X y).1 k) z (0, vBasisQ i) else 0 := by
  rw [isLocallyPolyhamiltonianOn_iff] at hloc
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h0 := congrFun (DFunLike.congr_fun (hloc z hz) ![vBasisQ i, vBasisP k b]) a
  rw [verticalExtDeriv_interiorProduct_eval hXz (vBasisQ i) (vBasisP k b) a] at h0
  simp only [vBasisQ_fst, vBasisQ_snd, vBasisP_fst, vBasisP_snd, zero_mul, Finset.sum_const_zero,
    zero_sub, sub_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ite_mul, one_mul] at h0
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    at h0
  split_ifs with hba
  · subst hba; simp only [and_self, ↓reduceIte] at h0; linarith
  · simp only [Ne.symm hba, and_false, ↓reduceIte, zero_sub, neg_neg] at h0; exact h0

private lemma poly_p_comp_q_symm_of_loc {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U) (i j : Fin N) (a : Fin nHat) :
    fderiv ℝ (fun y ↦ (X y).2 (i, a)) z (0, vBasisQ j) =
      fderiv ℝ (fun y ↦ (X y).2 (j, a)) z (0, vBasisQ i) := by
  rw [isLocallyPolyhamiltonianOn_iff] at hloc
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h0 := congrFun (DFunLike.congr_fun (hloc z hz) ![vBasisQ i, vBasisQ j]) a
  rw [verticalExtDeriv_interiorProduct_eval hXz (vBasisQ i) (vBasisQ j) a] at h0
  simp only [vBasisQ_fst, vBasisQ_snd, zero_mul, Finset.sum_const_zero, zero_sub,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ite_mul, one_mul] at h0
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    at h0
  simp only [↓reduceIte] at h0
  linarith

private noncomputable def polyDiscrepancy {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (a : Fin nHat) (i : Fin N) (z : OrdinaryMultiphaseCoord n N nHat) : ℝ :=
  -(X z).2 (i, a) - ∑ j : Fin N, ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i)

private lemma polyDiscrepancy_contDiffOn {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) (a : Fin nHat) (i : Fin N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (polyDiscrepancy X a i) U := by
  unfold polyDiscrepancy
  refine (ordP_contDiffOn hX i a).neg.sub (ContDiffOn.sum fun j _ ↦ ?_)
  exact ((ordP_coord_contDiff n N nHat j a).contDiffOn).mul
    (contDiffOn_fderiv_apply_open hU (ordQ_contDiffOn hX j) (0, vBasisQ i))

private lemma polyDiscrepancy_fderiv_p {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U)
    (a b : Fin nHat) (i k : Fin N) :
    fderiv ℝ (polyDiscrepancy X a i) z (0, vBasisP k b) = 0 := by
  have hPdiff : DifferentiableAt ℝ (fun y ↦ -(X y).2 (i, a)) z :=
    ((ordP_contDiffOn hX i a).neg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hterm_diff : ∀ j : Fin N, DifferentiableAt ℝ
      (fun y ↦ ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ i)) z := fun j ↦
    ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp)).mul
      ((contDiffOn_fderiv_apply_open hU (ordQ_contDiffOn hX j)
        (0, vBasisQ i)).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp))
  have hsum_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ j : Fin N, ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ i)) z :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j
  have hdisc_eq : polyDiscrepancy X a i =
      (fun y ↦ -(X y).2 (i, a)) -
        fun y ↦ ∑ j : Fin N, ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ i) := by
    ext y; rfl
  rw [hdisc_eq, fderiv_sub hPdiff hsum_diff, _root_.sub_apply,
    fderiv_fun_neg, _root_.neg_apply,
    poly_p_comp_p_deriv_of_loc hU hX hloc hz i k a b,
    fderiv_fun_sum fun j _ ↦ hterm_diff j, _root_.sum_apply]
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun y ↦ ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ i)) z
        (0, vBasisP k b) =
        (if j = k ∧ a = b then fderiv ℝ (fun w ↦ (X w).1 j) z (0, vBasisQ i) else 0) := by
    intro j
    have hQj : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ (X w).1 j) z :=
      (ordQ_contDiffOn hX j).contDiffAt (hU.mem_nhds hz)
    have hcomm : fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ i)) z
        (0, vBasisP k b) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisP k b)) z
        (0, vBasisQ i) :=
      TauCeti.fderiv_fderiv_apply_comm hQj (by simp) (0, vBasisQ i) (0, vBasisP k b)
    have hzero : fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisP k b)) z
        (0, vBasisQ i) = 0 :=
      fderiv_apply_const_along hU
        (fun y hy ↦ poly_p_indep_of_loc hnHat hU hX hloc hy j k b) hz (0, vBasisQ i)
    rw [fderiv_fun_mul ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp))
        ((contDiffOn_fderiv_apply_open hU (ordQ_contDiffOn hX j)
          (0, vBasisQ i)).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)),
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      hcomm, hzero, mul_zero, zero_add, ordP_coord_fderiv_vertical, vBasisP_def]
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs with h <;> simp [h]
  simp_rw [hterm]
  split_ifs with hba
  · subst hba
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  · simp [Ne.symm hba]

private lemma polyDiscrepancy_fderiv_q_symm {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X)
    {z : OrdinaryMultiphaseCoord n N nHat} (hz : z ∈ U)
    (a : Fin nHat) (i k : Fin N) :
    fderiv ℝ (polyDiscrepancy X a i) z (0, vBasisQ k) =
      fderiv ℝ (polyDiscrepancy X a k) z (0, vBasisQ i) := by
  have hderiv : ∀ l m : Fin N, fderiv ℝ (polyDiscrepancy X a l) z (0, vBasisQ m) =
      -fderiv ℝ (fun y ↦ (X y).2 (l, a)) z (0, vBasisQ m) -
        ∑ j : Fin N, ordP z (j, a) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ l)) z (0, vBasisQ m) := by
    intro l m
    have hPdiff : DifferentiableAt ℝ (fun y ↦ -(X y).2 (l, a)) z :=
      ((ordP_contDiffOn hX l a).neg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hterm_diff : ∀ j : Fin N, DifferentiableAt ℝ
        (fun y ↦ ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ l)) z := fun j ↦
      ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp)).mul
        ((contDiffOn_fderiv_apply_open hU (ordQ_contDiffOn hX j)
          (0, vBasisQ l)).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp))
    have hdisc_eq : polyDiscrepancy X a l =
        (fun y ↦ -(X y).2 (l, a)) -
          fun y ↦ ∑ j : Fin N, ordP y (j, a) * fderiv ℝ (fun w ↦ (X w).1 j) y (0, vBasisQ l) := by
      ext y; rfl
    rw [hdisc_eq, fderiv_sub hPdiff (DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j),
      _root_.sub_apply, fderiv_fun_neg, _root_.neg_apply,
      fderiv_fun_sum fun j _ ↦ hterm_diff j, _root_.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp))
        ((contDiffOn_fderiv_apply_open hU (ordQ_contDiffOn hX j)
          (0, vBasisQ l)).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)),
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ordP_coord_fderiv_vertical, vBasisQ_def]
    simp
  rw [hderiv i k, hderiv k i, poly_p_comp_q_symm_of_loc hU hX hloc hz i k a]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQj : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ (X w).1 j) z :=
    (ordQ_contDiffOn hX j).contDiffAt (hU.mem_nhds hz)
  rw [TauCeti.fderiv_fderiv_apply_comm hQj (by simp) (0, vBasisQ i) (0, vBasisQ k)]

private lemma mem_ball_triple {n N nHat : ℕ} {z z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ} :
    z ∈ Metric.ball z₀ r ↔
      z.1 ∈ Metric.ball z₀.1 r ∧ z.2.1 ∈ Metric.ball z₀.2.1 r ∧ z.2.2 ∈ Metric.ball z₀.2.2 r := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

private lemma polyDiscrepancy_eq_at_p₀ {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) (Metric.ball z₀ r) X)
    (a : Fin nHat) (i : Fin N) {z : OrdinaryMultiphaseCoord n N nHat}
    (hz : z ∈ Metric.ball z₀ r) :
    polyDiscrepancy X a i (z.1, z.2.1, z₀.2.2) = polyDiscrepancy X a i z := by
  have hz_mem := mem_ball_triple.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  let ψ : (Fin N × Fin nHat → ℝ) → ℝ := fun p ↦ polyDiscrepancy X a i (z.1, z.2.1, p)
  have hψ_diff : DifferentiableOn ℝ ψ (Metric.ball z₀.2.2 r) := fun p hp ↦ by
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun p' : Fin N × Fin nHat → ℝ ↦ (z.1, z.2.1, p')) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    have hd := (polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a i).comp hslice.contDiffOn
      (fun p' hp' ↦ mem_ball_triple.mpr ⟨hz_mem.1, hz_mem.2.1, hp'⟩)
    exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
      |>.differentiableWithinAt
  have hψ_const : ∀ p ∈ Metric.ball z₀.2.2 r, fderivWithin ℝ ψ (Metric.ball z₀.2.2 r) p = 0 := by
    intro p hp
    have hzp : (z.1, z.2.1, p) ∈ Metric.ball z₀ r :=
      mem_ball_triple.mpr ⟨hz_mem.1, hz_mem.2.1, hp⟩
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hp]
    let emb : (Fin N × Fin nHat → ℝ) →L[ℝ] OrdinaryMultiphaseCoord n N nHat :=
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).comp
        (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))
    have hψ_comp : ψ = polyDiscrepancy X a i ∘ fun p' ↦ (z.1, z.2.1, 0) + emb p' := by
      ext p'; simp [ψ, emb]
    have hpt : (z.1, z.2.1, 0) + emb p = (z.1, z.2.1, p) := by ext <;> simp [emb]
    have hdiff : DifferentiableAt ℝ (polyDiscrepancy X a i) ((z.1, z.2.1, 0) + emb p) := by
      rw [hpt]
      exact ((polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a i).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzp)).differentiableAt (by simp)
    have hshift : HasFDerivAt (fun p' ↦ (z.1, z.2.1, 0) + emb p') emb p := by
      simpa using emb.hasFDerivAt.const_add (z.1, z.2.1, 0)
    rw [hψ_comp, (hdiff.hasFDerivAt.comp p hshift).fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    change fderiv ℝ (polyDiscrepancy X a i) ((z.1, z.2.1, 0) + emb p) (0, (0, v)) = 0
    rw [hpt, fderiv_vertical_eq_sum]
    simp_rw [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [polyDiscrepancy_fderiv_p hnHat Metric.isOpen_ball hX hloc hzp a b i k, mul_zero]
  have hp₀ : z₀.2.2 ∈ Metric.ball z₀.2.2 r := Metric.mem_ball_self hr
  exact (convex_ball z₀.2.2 r).is_const_of_fderivWithin_eq_zero hψ_diff hψ_const hp₀ hz_mem.2.2

private noncomputable def unitIntervalMeasure : MeasureTheory.Measure unitInterval :=
  MeasureTheory.volume.comap Subtype.val

private lemma unitIntervalMeasure_isFinite :
    MeasureTheory.IsFiniteMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype]
  exact Real.volume_Icc.symm ▸ by norm_num

private lemma integral_unitIntervalMeasure_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    (∫ t : unitInterval, g (t : ℝ) ∂unitIntervalMeasure) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.integral_subtype_comap measurableSet_Icc g

private noncomputable def polyPotential {n N nHat : ℕ}
    (X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat)
    (z₀ : OrdinaryMultiphaseCoord n N nHat) (a : Fin nHat)
    (z : OrdinaryMultiphaseCoord n N nHat) : ℝ :=
  ∫ t : unitInterval, (∑ i : Fin N,
    polyDiscrepancy X a i (z.1, AffineMap.lineMap z₀.2.1 z.2.1 (t : ℝ), z₀.2.2) *
      (z.2.1 i - z₀.2.1 i)) ∂unitIntervalMeasure

private lemma polyPotential_contDiffOn {n N nHat : ℕ}
    {z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) (a : Fin nHat) :
    ContDiffOn ℝ (⊤ : ℕ∞) (polyPotential X z₀ a) (Metric.ball z₀ r) := by
  have := unitIntervalMeasure_isFinite
  let φ : OrdinaryMultiphaseCoord n N nHat × ℝ → OrdinaryMultiphaseCoord n N nHat :=
    fun p ↦ (p.1.1, AffineMap.lineMap z₀.2.1 p.1.2.1 p.2, z₀.2.2)
  let W : Set (OrdinaryMultiphaseCoord n N nHat × ℝ) := φ ⁻¹' Metric.ball z₀ r
  have hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : OrdinaryMultiphaseCoord n N nHat × ℝ ↦ p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : OrdinaryMultiphaseCoord n N nHat × ℝ ↦ p.1.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : OrdinaryMultiphaseCoord n N nHat × ℝ ↦ p.2) :=
      contDiff_snd
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : OrdinaryMultiphaseCoord n N nHat × ℝ ↦
        (1 - p.2) • z₀.2.1 + p.2 • p.1.2.1) :=
      ((contDiff_const.sub ht).smul contDiff_const).add (ht.smul hq)
    have hφ_eq : φ = fun p ↦ (p.1.1, (1 - p.2) • z₀.2.1 + p.2 • p.1.2.1, z₀.2.2) := by
      ext p i <;> simp [φ, AffineMap.lineMap_apply_module]
    rw [hφ_eq]
    exact hx.prodMk (hline.prodMk contDiff_const)
  have hW_open : IsOpen W := Metric.isOpen_ball.preimage hφ_cont.continuous
  let F : OrdinaryMultiphaseCoord n N nHat × ℝ → ℝ := fun p ↦
    ∑ i : Fin N, polyDiscrepancy X a i (φ p) * (p.1.2.1 i - z₀.2.1 i)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F W := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hdisc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ polyDiscrepancy X a i (φ p)) W :=
      (polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a i).comp hφ_cont.contDiffOn
        fun _ h ↦ h
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : OrdinaryMultiphaseCoord n N nHat × ℝ ↦ p.1.2.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    exact hdisc.mul (hq.sub contDiff_const).contDiffOn
  have hUW : ∀ z ∈ Metric.ball z₀ r, ∀ t : unitInterval, (z, (t : ℝ)) ∈ W := by
    intro z hz t
    have hz_mem := mem_ball_triple.mp hz
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
    refine mem_ball_triple.mpr ⟨hz_mem.1, ?_, Metric.mem_ball_self hr⟩
    exact (convex_ball z₀.2.1 r).lineMap_mem (Metric.mem_ball_self hr) hz_mem.2.1 t.2
  have hpot : polyPotential X z₀ a =
      fun z ↦ ∫ t : unitInterval, (1 : ℝ) • F (z, (t : ℝ)) ∂unitIntervalMeasure := by
    ext z; simp [polyPotential, F, φ]
  rw [hpot]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (MeasureTheory.integrable_const 1)
    continuous_subtype_val hW_open hF_smooth hUW

private lemma polyPotential_fderiv_p {n N nHat : ℕ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (z₀ : OrdinaryMultiphaseCoord n N nHat) (a b : Fin nHat) (k : Fin N)
    (z : OrdinaryMultiphaseCoord n N nHat) :
    fderiv ℝ (polyPotential X z₀ a) z (0, vBasisP k b) = 0 := by
  have hconst : (fun t : ℝ ↦ polyPotential X z₀ a (z + t • ((0 : Fin n → ℝ), vBasisP k b))) =
      fun _ ↦ polyPotential X z₀ a z := by
    ext t; simp [polyPotential, vBasisP_def]
  have hderiv : deriv
      (fun t : ℝ ↦ polyPotential X z₀ a (z + t • ((0 : Fin n → ℝ), vBasisP k b))) 0 = 0 := by
    rw [hconst, deriv_const]
  by_cases hdiff : DifferentiableAt ℝ (polyPotential X z₀ a) z
  · have hline : HasDerivAt (fun t : ℝ ↦ z + t • ((0 : Fin n → ℝ), vBasisP k b))
        ((0 : Fin n → ℝ), vBasisP k b) 0 := by
      have h0 := (hasDerivAt_id (0 : ℝ)).smul_const ((0 : Fin n → ℝ), vBasisP k b)
      simpa using h0.const_add z
    have hpt : z + (0 : ℝ) • ((0 : Fin n → ℝ), vBasisP k b) = z := by simp
    have hdiff' : DifferentiableAt ℝ (polyPotential X z₀ a)
        (z + (0 : ℝ) • ((0 : Fin n → ℝ), vBasisP k b)) := by
      rw [hpt]; exact hdiff
    have hcomp := (hdiff'.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
    rw [hpt] at hcomp
    change deriv (fun t : ℝ ↦ polyPotential X z₀ a (z + t • ((0 : Fin n → ℝ), vBasisP k b))) 0 =
      fderiv ℝ (polyPotential X z₀ a) z (0, vBasisP k b) at hcomp
    rw [← hcomp, hderiv]
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl

private lemma polyPotential_fderiv_q {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) (Metric.ball z₀ r) X)
    (a : Fin nHat) (i : Fin N) {z : OrdinaryMultiphaseCoord n N nHat}
    (hz : z ∈ Metric.ball z₀ r) :
    fderiv ℝ (polyPotential X z₀ a) z (0, vBasisQ i) = polyDiscrepancy X a i z := by
  have hz_mem := mem_ball_triple.mp hz
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz_mem.1
  let coordForm : Fin N → (Fin N → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun j ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
  have hcoordForm : ∀ (j : Fin N) (v : Fin 1 → Fin N → ℝ), coordForm j v = v 0 j := by
    intro j v
    change ((ContinuousAlternatingMap.ofSubsingleton ℝ (Fin N → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)).toAlternatingMap) v = _
    rw [ContinuousAlternatingMap.ofSubsingleton_toAlternatingMap]
    rfl
  let α : (Fin N → ℝ) → (Fin N → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun q ↦
    ∑ j : Fin N, polyDiscrepancy X a j (z.1, q, z₀.2.2) • coordForm j
  have hα_smooth : ContDiffOn ℝ (⊤ : ℕ∞) α (Metric.ball z₀.2.1 r) := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun q : Fin N → ℝ ↦ (z.1, q, z₀.2.2)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    have hmap : Set.MapsTo (fun q : Fin N → ℝ ↦ (z.1, q, z₀.2.2))
        (Metric.ball z₀.2.1 r) (Metric.ball z₀ r) := fun q hq ↦
      mem_ball_triple.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr⟩
    exact ((polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a j).comp hslice.contDiffOn
      hmap).smul contDiff_const.contDiffOn
  have hα_closed : ∀ q ∈ Metric.ball z₀.2.1 r, extDeriv α q = 0 := by
    intro q hq
    have hzq : (z.1, q, z₀.2.2) ∈ Metric.ball z₀ r :=
      mem_ball_triple.mpr ⟨hz_mem.1, hq, Metric.mem_ball_self hr⟩
    have hα_diff : DifferentiableAt ℝ α q :=
      (hα_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)
    ext u
    rw [show u = ![u 0, u 1] by funext l; fin_cases l <;> rfl]
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hα_diff (u 0) (u 1),
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    have hα_eval : ∀ w : Fin N → ℝ,
        (fun q' : Fin N → ℝ ↦ α q' (fun _ ↦ w)) =
          fun q' ↦ ∑ j : Fin N, polyDiscrepancy X a j (z.1, q', z₀.2.2) * w j := by
      intro w; ext q'
      simp only [α, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, hcoordForm]
    have hdisc_diff : ∀ j : Fin N,
        DifferentiableAt ℝ (fun q' : Fin N → ℝ ↦ polyDiscrepancy X a j (z.1, q', z₀.2.2)) q := by
      intro j
      have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Fin N → ℝ ↦ (z.1, q', z₀.2.2)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hmap : Set.MapsTo (fun q' : Fin N → ℝ ↦ (z.1, q', z₀.2.2))
          (Metric.ball z₀.2.1 r) (Metric.ball z₀ r) := fun q' hq' ↦
        mem_ball_triple.mpr ⟨hz_mem.1, hq', Metric.mem_ball_self hr⟩
      exact (((polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a j).comp hslice.contDiffOn
        hmap).contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)
    have hslice_deriv : ∀ (j : Fin N) (v : Fin N → ℝ),
        fderiv ℝ (fun q' ↦ polyDiscrepancy X a j (z.1, q', z₀.2.2)) q v =
          ∑ k : Fin N, v k * fderiv ℝ (polyDiscrepancy X a j) (z.1, q, z₀.2.2) (0, vBasisQ k) := by
      intro j v
      let emb : (Fin N → ℝ) →L[ℝ] OrdinaryMultiphaseCoord n N nHat :=
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).comp
          (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))
      have hcomp : (fun q' ↦ polyDiscrepancy X a j (z.1, q', z₀.2.2)) =
          polyDiscrepancy X a j ∘ fun q' ↦ (z.1, 0, z₀.2.2) + emb q' := by
        ext q'; simp [emb]
      have hshift : HasFDerivAt (fun q' ↦ (z.1, 0, z₀.2.2) + emb q') emb q := by
        simpa using emb.hasFDerivAt.const_add (z.1, 0, z₀.2.2)
      have hpt : (z.1, 0, z₀.2.2) + emb q = (z.1, q, z₀.2.2) := by ext <;> simp [emb]
      have hd : DifferentiableAt ℝ (polyDiscrepancy X a j) ((z.1, 0, z₀.2.2) + emb q) := by
        rw [hpt]
        exact ((polyDiscrepancy_contDiffOn Metric.isOpen_ball hX a j).contDiffAt
          (Metric.isOpen_ball.mem_nhds hzq)).differentiableAt (by simp)
      rw [hcomp, (hd.hasFDerivAt.comp q hshift).fderiv, hpt, ContinuousLinearMap.comp_apply]
      have hv : emb v = (0, ∑ k : Fin N, v k • vBasisQ (nHat := nHat) k) := by
        ext k <;> simp [emb, vBasisQ_def, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
      have hv' : ((0 : Fin n → ℝ), ∑ k : Fin N, v k • vBasisQ (nHat := nHat) k) =
          ∑ k : Fin N, v k • ((0 : Fin n → ℝ), vBasisQ (nHat := nHat) k) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hv, hv', _root_.map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hterm : ∀ w dir : Fin N → ℝ,
        fderiv ℝ (fun q' ↦ α q' (fun _ ↦ w)) q dir =
          ∑ j : Fin N, ∑ k : Fin N,
            w j * dir k * fderiv ℝ (polyDiscrepancy X a j) (z.1, q, z₀.2.2) (0, vBasisQ k) := by
      intro w dir
      rw [hα_eval w, fderiv_fun_sum fun j _ ↦ (hdisc_diff j).mul_const (w j), _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_mul_const (hdisc_diff j), _root_.smul_apply, smul_eq_mul,
        hslice_deriv j dir, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hterm (u 1) (u 0), hterm (u 0) (u 1)]
    have hswap : (∑ j : Fin N, ∑ k : Fin N,
          u 0 j * u 1 k * fderiv ℝ (polyDiscrepancy X a j) (z.1, q, z₀.2.2) (0, vBasisQ k)) =
        ∑ j : Fin N, ∑ k : Fin N,
          u 1 j * u 0 k * fderiv ℝ (polyDiscrepancy X a k) (z.1, q, z₀.2.2) (0, vBasisQ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [polyDiscrepancy_fderiv_q_symm Metric.isOpen_ball hX hloc hzq a j k, sub_self]
  have hstar : StarConvex ℝ z₀.2.1 (Metric.ball z₀.2.1 r) :=
    (convex_ball z₀.2.1 r).starConvex (Metric.mem_ball_self hr)
  have hpoinc := StarConvex.extDeriv_poincareHomotopy hstar Metric.isOpen_ball
    (hα_smooth.of_le (by simp)) hα_closed hz_mem.2.1
  have hpot_eq : ∀ q ∈ Metric.ball z₀.2.1 r,
      (TauCeti.poincareHomotopy z₀.2.1 α q) ![] = polyPotential X z₀ a (z.1, q, z₀.2.2) := by
    intro q hq
    rw [TauCeti.poincareHomotopy_apply]
    simp_rw [pow_zero, one_smul]
    let eval0 := ContinuousAlternatingMap.apply ℝ (Fin N → ℝ) ℝ
      (![] : Fin 0 → Fin N → ℝ)
    have hint_g : IntervalIntegrable (fun t : ℝ ↦
        (α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      have ht_ball : AffineMap.lineMap z₀.2.1 q t ∈ Metric.ball z₀.2.1 r :=
        (convex_ball z₀.2.1 r).lineMap_mem (Metric.mem_ball_self hr) hq ht
      have hα_cont : ContinuousAt α (AffineMap.lineMap z₀.2.1 q t) :=
        hα_smooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)
      have hline_cont : Continuous (fun s : ℝ ↦ AffineMap.lineMap z₀.2.1 q s) := by
        simp_rw [AffineMap.lineMap_apply_module]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let hclm := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ)
        (n := 0)).toContinuousLinearMap).flip (q - z₀.2.1)
      have hcomp_fun : (fun s : ℝ ↦
          (α (AffineMap.lineMap z₀.2.1 q s)).curryLeft (q - z₀.2.1)) =
          hclm ∘ α ∘ (fun s ↦ AffineMap.lineMap z₀.2.1 q s) := by
        funext s; dsimp [hclm]; rfl
      rw [hcomp_fun]
      exact (hclm.continuous.continuousAt.comp
        (hα_cont.comp hline_cont.continuousAt)).continuousWithinAt
    have hcomm := eval0.intervalIntegral_comp_comm hint_g
    change eval0 (∫ t in (0 : ℝ)..1,
      (α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1)) = _
    have hrhs_eq := integral_unitIntervalMeasure_eq_intervalIntegral
      (fun s : ℝ ↦ ∑ i : Fin N,
        polyDiscrepancy X a i (z.1, AffineMap.lineMap z₀.2.1 q s, z₀.2.2) * (q i - z₀.2.1 i))
    rw [← hcomm, polyPotential]
    change (∫ t in (0 : ℝ)..1, eval0
      ((α (AffineMap.lineMap z₀.2.1 q t)).curryLeft (q - z₀.2.1))) = _
    rw [hrhs_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [eval0, ContinuousAlternatingMap.apply_apply, α,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.curryLeft_apply_apply, hcoordForm,
      Matrix.cons_val_zero, Pi.sub_apply]
  have hev : (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) =ᶠ[nhds z.2.1]
      fun q ↦ polyPotential X z₀ a (z.1, q, z.2.2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_mem.2.1] with q hq
    have hpot_p : polyPotential X z₀ a (z.1, q, z₀.2.2) =
        polyPotential X z₀ a (z.1, q, z.2.2) := by simp [polyPotential]
    exact (hpot_eq q hq).trans hpot_p
  have hP_diff : DifferentiableAt ℝ (TauCeti.poincareHomotopy z₀.2.1 α) z.2.1 :=
    ((hstar.contDiffOn_poincareHomotopy Metric.isOpen_ball (r := (⊤ : ℕ∞))
      hα_smooth).contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem.2.1)).differentiableAt
      (by simp)
  have h1 : fderiv ℝ (fun q : Fin N → ℝ ↦ polyPotential X z₀ a (z.1, q, z.2.2)) z.2.1
      (Pi.single i 1) =
      fderiv ℝ (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) z.2.1
        (Pi.single i 1) :=
    congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hev.symm.fderiv_eq
  have h2 : fderiv ℝ (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) z.2.1
      (Pi.single i 1) =
      (extDeriv (TauCeti.poincareHomotopy z₀.2.1 α) z.2.1) ![Pi.single i 1] := by
    let eval0 := ContinuousAlternatingMap.apply ℝ (Fin N → ℝ) ℝ
      (![] : Fin 0 → Fin N → ℝ)
    have hcomp : (fun q : Fin N → ℝ ↦ (TauCeti.poincareHomotopy z₀.2.1 α q) ![]) =
        eval0 ∘ TauCeti.poincareHomotopy z₀.2.1 α := rfl
    rw [hcomp, fderiv_comp z.2.1 eval0.differentiableAt hP_diff, ContinuousLinearMap.comp_apply,
      eval0.fderiv, TauCeti.extDeriv_apply_fin_one]; rfl
  have h3 : fderiv ℝ (polyPotential X z₀ a) z (0, vBasisQ i) =
      fderiv ℝ (fun q : Fin N → ℝ ↦ polyPotential X z₀ a (z.1, q, z.2.2)) z.2.1
        (Pi.single i 1) := by
    let emb : (Fin N → ℝ) →L[ℝ] OrdinaryMultiphaseCoord n N nHat :=
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (VerticalOrdinaryCoord N nHat)).comp
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N × Fin nHat → ℝ))
    have hcomp : (fun q : Fin N → ℝ ↦ polyPotential X z₀ a (z.1, q, z.2.2)) =
        polyPotential X z₀ a ∘ fun q ↦ (z.1, 0, z.2.2) + emb q := by ext q; simp [emb]
    have hshift' : HasFDerivAt (fun q ↦ (z.1, 0, z.2.2) + emb q) emb z.2.1 := by
      simpa using emb.hasFDerivAt.const_add (z.1, 0, z.2.2)
    have hpt : (z.1, 0, z.2.2) + emb z.2.1 = z := by ext <;> simp [emb]
    have hpot_diff : DifferentiableAt ℝ (polyPotential X z₀ a) ((z.1, 0, z.2.2) + emb z.2.1) := by
      rw [hpt]
      exact ((polyPotential_contDiffOn hX a).contDiffAt
        (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hfd := (hpot_diff.hasFDerivAt.comp z.2.1 hshift').fderiv
    rw [hcomp, hfd, hpt, ContinuousLinearMap.comp_apply]
    congr 1; simp [emb, vBasisQ_def]
  rw [h3, h1, h2, hpoinc]
  simp only [α, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hcoordForm, Matrix.cons_val_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact polyDiscrepancy_eq_at_p₀ hnHat hX hloc a i hz

public section

/-! ### Forward Direction and Main Classification Theorem 2 -/

/-- Forward direction on a ball: when `2 ≤ nHat`, every smooth locally polyhamiltonian vector
field on `Metric.ball z₀ r` satisfies the repaired component equations (Theorem 2). -/
theorem exists_components_of_locallyPolyhamiltonianOn_ball {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r))
    (hloc : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) (Metric.ball z₀ r) X) :
    IsPolyhamiltonianComponentsOn (Metric.ball z₀ r) X := by
  rw [isPolyhamiltonianComponentsOn_iff]
  refine ⟨fun a ↦ polyPotential X z₀ a, (isPolyhamiltonianComponentsWithOn_iff _ _ _).mpr
    ⟨fun a ↦ polyPotential_contDiffOn hX a, fun z hz ↦ ?_⟩⟩
  refine ⟨fun i k b ↦ poly_p_indep_of_loc hnHat Metric.isOpen_ball hX hloc hz i k b,
    fun a k b ↦ polyPotential_fderiv_p z₀ a b k z, fun i a ↦ ?_⟩
  rw [polyPotential_fderiv_q hnHat hX hloc a i hz, polyDiscrepancy]
  ring

/-- Theorem 2 on a ball: when `2 ≤ nHat`, a smooth vertical vector field `X` on
`Metric.ball z₀ r` is locally polyhamiltonian iff it satisfies the repaired component equations
(Equation (27)). -/
theorem locallyPolyhamiltonianOn_ball_iff_components {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {z₀ : OrdinaryMultiphaseCoord n N nHat} {r : ℝ}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) :
    IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) (Metric.ball z₀ r) X ↔
      IsPolyhamiltonianComponentsOn (Metric.ball z₀ r) X :=
  ⟨exists_components_of_locallyPolyhamiltonianOn_ball hnHat hX, fun hcomp ↦
    (hcomp.isGloballyPolyhamiltonianOn Metric.isOpen_ball hX).isLocallyPolyhamiltonianOn
      Metric.isOpen_ball⟩

/-- Theorem 2 on an arbitrary open set `U`: when `2 ≤ nHat`, `X` is locally
polyhamiltonian on `U` iff every point of `U` admits an open neighborhood `V ⊆ U` on which the
repaired component equations hold. -/
theorem locallyPolyhamiltonianOn_iff_locally_components {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat) U X ↔
      ∀ z ∈ U, ∃ V, z ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ IsPolyhamiltonianComponentsOn V X := by
  constructor
  · intro hloc z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hX_ball : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z r) := hX.mono hball
    have hloc_ball : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat)
        (Metric.ball z r) X := by
      rw [isLocallyPolyhamiltonianOn_iff] at hloc ⊢
      exact fun y hy ↦ hloc y (hball hy)
    exact ⟨Metric.ball z r, Metric.mem_ball_self hr, Metric.isOpen_ball, hball,
      exists_components_of_locallyPolyhamiltonianOn_ball hnHat hX_ball hloc_ball⟩
  · intro hcov
    rw [isLocallyPolyhamiltonianOn_iff]
    intro z hz
    obtain ⟨V, hzV, hVo, hVU, hcomp⟩ := hcov z hz
    have hlocV := (hcomp.isGloballyPolyhamiltonianOn hVo (hX.mono hVU)).isLocallyPolyhamiltonianOn
      hVo
    rw [isLocallyPolyhamiltonianOn_iff] at hlocV
    exact hlocV z hzV

end

end Papers.arxiv_1010_0337
