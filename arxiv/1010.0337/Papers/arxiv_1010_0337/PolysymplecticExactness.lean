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
public import Papers.arxiv_1010_0337.PolysymplecticHamiltonian
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv

/-!
# Exactness Criterion and Counterexamples for Polysymplectic Vector Fields

This module formalizes the exactness criterion of Theorem 2 of Forger and Salles
(`arXiv:1010.0337v1`), together with the literal `+`-sign counterexample for Equation (27), the
sharp `nHat = 1` boundary counterexample, and a non-vacuous smooth example.

## Main declarations

- `exactPolyhamiltonianOn_iff_components`: `L_X^V θ̂ = 0` iff repaired component equations hold
  with `f₀ = 0` (`2 ≤ nHat`).
- `exactPolyhamiltonianOn_of_components_iff`: given `f₀`, `L_X^V θ̂ = 0` iff `d_V f₀ = 0`.
- `polysymplectic_literal_plus_counterexample`: refutation of the literal `+ ∂f₀^a/∂q^i` sign.
- `polysymplectic_nHat_one_counterexample`: `nHat = 1` boundary counterexample.
- `polysymplectic_example_nonvacuous`: non-vacuous smooth polyhamiltonian example.

## Source correspondence

- Section 3 (`main.tex`, lines 468–480): exactness part of Theorem 2
  and Equation (27).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap Manifold

public section

/-- Exactness criterion of Theorem 2: when `2 ≤ nHat` on an open set `U`, `X` is
exact polyhamiltonian (`L_X^V θ̂ = 0`) iff the repaired component equations hold with `f₀ = 0`. -/
theorem exactPolyhamiltonianOn_iff_components {n N nHat : ℕ} (hnHat : 2 ≤ nHat)
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    IsExactPolyhamiltonianOn polycanonicalForm U X ↔
      IsPolyhamiltonianComponentsWithOn U X 0 := by
  constructor
  · intro hexact
    rw [isPolyhamiltonianComponentsWithOn_iff]
    have hθ : ContDiffOn ℝ (⊤ : ℕ∞)
        (polycanonicalForm (n := n) (N := N) (nHat := nHat)) U := by
      refine ContDiff.contDiffOn ?_
      have hpoly : (polycanonicalForm (n := n) (N := N) (nHat := nHat) :
          OrdinaryMultiphaseCoord n N nHat →
            VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) =
          fun z ↦ ∑ i : Fin N, ∑ a : Fin nHat, ordP z (i, a) •
            ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
              (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)) := by
        ext z v a; simp [polycanonicalForm_apply, Pi.single_apply, mul_comm]
      rw [hpoly]
      exact ContDiff.sum fun i _ ↦ ContDiff.sum fun a _ ↦
        (ordP_coord_contDiff n N nHat i a).smul contDiff_const
    have hglob := hexact.isGloballyPolyhamiltonianOn hU hθ hX
      (fun z _ ↦ by rw [verticalExtDeriv_polycanonicalForm z, neg_neg])
    have hloc := hglob.isLocallyPolyhamiltonianOn hU
    refine ⟨fun _ ↦ contDiffOn_const (c := (0 : ℝ)), fun z hz ↦ ?_⟩
    have hXP_z : ∀ (i k : Fin N) (b : Fin nHat),
        fderiv ℝ (fun y ↦ (X y).1 i) z (0, vBasisP k b) = 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
      have hloc_ball : IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm N nHat)
          (Metric.ball z r) X := by
        rw [isLocallyPolyhamiltonianOn_iff] at hloc ⊢
        exact fun y hy ↦ hloc y (hball hy)
      have hcomp_ball := exists_components_of_locallyPolyhamiltonianOn_ball hnHat
        (hX.mono hball) hloc_ball
      rw [isPolyhamiltonianComponentsOn_iff] at hcomp_ball
      obtain ⟨g₀, hg₀⟩ := hcomp_ball
      rw [isPolyhamiltonianComponentsWithOn_iff] at hg₀
      exact (hg₀.2 z (Metric.mem_ball_self hr)).1
    refine ⟨hXP_z, fun _ _ _ ↦ by simp, fun i a ↦ ?_⟩
    have hXz : DifferentiableAt ℝ X z :=
      (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hθ_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
        polycanonicalForm (z.1, w)) z.2 :=
      ((hθ.contDiffAt (hU.mem_nhds hz)).comp z.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hX_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
        X (z.1, w)) z.2 :=
      ((hX.contDiffAt (hU.mem_nhds hz)).comp z.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hcartan := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hθ_slice hX_slice
    have hlie0 : TauCeti.lieDerivForm (fun w ↦ X (z.1, w)) (fun w ↦ polycanonicalForm (z.1, w))
        z.2 = 0 := by
      have h := (isExactPolyhamiltonianOn_iff polycanonicalForm U X).mp hexact z hz
      rwa [verticalLieDeriv_def] at h
    rw [hlie0] at hcartan
    have hωz : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ polycanonicalForm (z.1, w)) z.2 =
        -polysymplecticForm N nHat := by
      simpa [verticalExtDeriv_def] using verticalExtDeriv_polycanonicalForm z
    have hneg_cur : (-polysymplecticForm N nHat).curryLeft (X z) =
        -((polysymplecticForm N nHat).curryLeft (X z)) := by ext v a'; simp
    rw [hωz, hneg_cur] at hcartan
    have hiω : (polysymplecticForm N nHat).curryLeft (X z) =
        extDeriv (fun w ↦ (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) z.2 := by
      ext v a'
      have hpt := congrFun (DFunLike.congr_fun hcartan v) a'
      simp only [ContinuousAlternatingMap.coe_zero, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.neg_apply, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hpt
      linarith
    have hlhs := congrFun (DFunLike.congr_fun hiω ![vBasisQ i]) a
    have hlhs' : -(X z).2 (i, a) =
        extDeriv (fun w ↦ (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) z.2
          ![vBasisQ i] a := by
      rw [← hlhs, interiorProduct_polysymplecticForm_apply]
      simp only [Matrix.cons_val_zero, vBasisQ_def, Pi.zero_apply, mul_zero, zero_sub,
        Pi.single_apply, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have htheta_eq : (fun y : OrdinaryMultiphaseCoord n N nHat ↦
        (polycanonicalForm y).curryLeft (X y)) =
        fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat)
          (Fin 0) (canonicalPolyhamiltonianSection X 0 y) := by
      ext y u a'
      rw [interiorProduct_polycanonicalForm, ContinuousAlternatingMap.constOfIsEmpty_apply,
        ContinuousAlternatingMap.constOfIsEmpty_apply]
      simp [canonicalPolyhamiltonianSection_apply]
    have hsec_diff : DifferentiableAt ℝ (canonicalPolyhamiltonianSection X 0) z := by
      refine differentiableAt_pi.mpr fun a' ↦ ?_
      have hs : DifferentiableAt ℝ (fun y ↦ (∑ j : Fin N, ordP y (j, a') * (X y).1 j) + 0) z :=
        (DifferentiableAt.fun_sum fun j _ ↦
          ((ordP_coord_contDiff n N nHat j a').contDiffAt.differentiableAt (by simp)).mul
            (ordQ_differentiableAt hXz j)).add (differentiableAt_const 0)
      simpa only [canonicalPolyhamiltonianSection_def, Pi.zero_apply] using hs
    have hrhs : extDeriv (fun w ↦ (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) z.2
        ![vBasisQ i] a =
        ∑ j : Fin N, ordP z (j, a) * fderiv ℝ (fun y ↦ (X y).1 j) z (0, vBasisQ i) := by
      have hsub : (fun w ↦ (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) =
          fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat)
            (Fin 0) (canonicalPolyhamiltonianSection X 0 (z.1, w)) := funext fun w ↦
        congrFun htheta_eq (z.1, w)
      have hfold0 : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
            (canonicalPolyhamiltonianSection X 0 (z.1, w))) z.2 =
          verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
            (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X 0 y)) z :=
        (verticalExtDeriv_def (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
          (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X 0 y)) z).symm
      rw [hsub, hfold0, verticalExtDeriv_section_eval hsec_diff (vBasisQ i) a]
      have hfa : (fun y ↦ canonicalPolyhamiltonianSection X 0 y a) =
          fun y ↦ ∑ j : Fin N, ordP y (j, a) * (X y).1 j := by
        ext y; simp [canonicalPolyhamiltonianSection_apply]
      have htd : ∀ j : Fin N, DifferentiableAt ℝ (fun y ↦ ordP y (j, a) * (X y).1 j) z := fun j ↦
        ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp)).mul
          (ordQ_differentiableAt hXz j)
      rw [hfa, fderiv_fun_sum fun j _ ↦ htd j, _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_fun_mul ((ordP_coord_contDiff n N nHat j a).contDiffAt.differentiableAt (by simp))
          (ordQ_differentiableAt hXz j),
        _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        ordP_coord_fderiv_vertical, vBasisQ_def]
      simp [mul_comm]
    rw [hrhs] at hlhs'
    simp only [Pi.zero_apply, fderiv_zero, zero_apply, sub_zero]
    linarith
  · intro hcomp
    rw [isExactPolyhamiltonianOn_iff]
    intro z hz
    have hiω := interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection hU hX hcomp hz
    have hθ_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
        polycanonicalForm (z.1, w)) z.2 := by
      have hpoly : (polycanonicalForm (n := n) (N := N) (nHat := nHat) :
          OrdinaryMultiphaseCoord n N nHat →
            VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) =
          fun y ↦ ∑ i : Fin N, ∑ a : Fin nHat, ordP y (i, a) •
            ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
              (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)) := by
        ext y v a; simp [polycanonicalForm_apply, Pi.single_apply, mul_comm]
      have hθ : ContDiff ℝ (⊤ : ℕ∞) (polycanonicalForm (n := n) (N := N) (nHat := nHat)) := by
        rw [hpoly]
        exact ContDiff.sum fun i _ ↦ ContDiff.sum fun a _ ↦
          (ordP_coord_contDiff n N nHat i a).smul contDiff_const
      exact (hθ.contDiffAt.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)
    have hX_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w)) z.2 :=
      ((hX.contDiffAt (hU.mem_nhds hz)).comp z.2 (contDiffAt_const.prodMk contDiffAt_id))
        |>.differentiableAt (by simp)
    rw [verticalLieDeriv_def, TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add hθ_slice hX_slice]
    have hωz : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ polycanonicalForm (z.1, w)) z.2 =
        -polysymplecticForm N nHat := by
      simpa [verticalExtDeriv_def] using verticalExtDeriv_polycanonicalForm z
    have htheta_eq : (fun w : VerticalOrdinaryCoord N nHat ↦
        (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) =
        fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat)
          (Fin 0) (canonicalPolyhamiltonianSection X 0 (z.1, w)) := by
      ext w u a'
      rw [interiorProduct_polycanonicalForm, ContinuousAlternatingMap.constOfIsEmpty_apply,
        ContinuousAlternatingMap.constOfIsEmpty_apply]
      simp [canonicalPolyhamiltonianSection_apply]
    have hfold : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (canonicalPolyhamiltonianSection X 0 (z.1, w))) z.2 =
        verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
          (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X 0 y)) z :=
      (verticalExtDeriv_def (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X 0 y)) z).symm
    have hneg_cur : (-polysymplecticForm N nHat).curryLeft (X z) =
        -((polysymplecticForm N nHat).curryLeft (X z)) := by ext v a'; simp
    rw [htheta_eq, hfold, ← hiω, hωz, hneg_cur, neg_add_cancel]

/-- Given a potential `f₀` satisfying the repaired component equations, `X` is exact
polyhamiltonian iff `d_V f₀ = 0` (`∂f₀^a/∂q^i = 0`, so `f₀` may be taken to vanish). -/
theorem exactPolyhamiltonianOn_of_components_iff {n N nHat : ℕ}
    {U : Set (OrdinaryMultiphaseCoord n N nHat)}
    {X : OrdinaryMultiphaseCoord n N nHat → VerticalOrdinaryCoord N nHat}
    {f₀ : Fin nHat → OrdinaryMultiphaseCoord n N nHat → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsPolyhamiltonianComponentsWithOn U X f₀) :
    IsExactPolyhamiltonianOn polycanonicalForm U X ↔
      ∀ z ∈ U, ∀ (a : Fin nHat) (i : Fin N), fderiv ℝ (f₀ a) z (0, vBasisQ i) = 0 := by
  have hcomp' := (isPolyhamiltonianComponentsWithOn_iff U X f₀).mp hcomp
  have hθ_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
      polycanonicalForm (z.1, w)) z.2 := by
    intro z _
    have hpoly : (polycanonicalForm (n := n) (N := N) (nHat := nHat) :
        OrdinaryMultiphaseCoord n N nHat →
          VerticalOrdinaryCoord N nHat [⋀^Fin 1]→L[ℝ] (Fin nHat → ℝ)) =
        fun y ↦ ∑ i : Fin N, ∑ a : Fin nHat, ordP y (i, a) •
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)) := by
      ext y v a; simp [polycanonicalForm_apply, Pi.single_apply, mul_comm]
    have hθ : ContDiff ℝ (⊤ : ℕ∞) (polycanonicalForm (n := n) (N := N) (nHat := nHat)) := by
      rw [hpoly]
      exact ContDiff.sum fun i _ ↦ ContDiff.sum fun a _ ↦
        (ordP_coord_contDiff n N nHat i a).smul contDiff_const
    exact (hθ.contDiffAt.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have hlink : ∀ z ∈ U, verticalLieDeriv X polycanonicalForm z =
      -verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (fun a ↦ f₀ a y)) z := by
    intro z hz
    have hX_slice : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦ X (z.1, w)) z.2 :=
      ((hX.contDiffAt (hU.mem_nhds hz)).comp z.2 (contDiffAt_const.prodMk contDiffAt_id))
        |>.differentiableAt (by simp)
    rw [verticalLieDeriv_def,
      TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (hθ_diff z hz) hX_slice]
    have hωz : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦ polycanonicalForm (z.1, w)) z.2 =
        -polysymplecticForm N nHat := by
      simpa [verticalExtDeriv_def] using verticalExtDeriv_polycanonicalForm z
    have hhi := interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection hU hX hcomp hz
    have hev_diff : (fun w ↦ (polycanonicalForm (z.1, w)).curryLeft (X (z.1, w))) =
        (fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat)
          (Fin 0) (canonicalPolyhamiltonianSection X f₀ (z.1, w))) -
        (fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat)
          (Fin 0) (fun a ↦ f₀ a (z.1, w))) := by
      ext w u a
      rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, interiorProduct_polycanonicalForm,
        ContinuousAlternatingMap.constOfIsEmpty_apply,
        ContinuousAlternatingMap.constOfIsEmpty_apply,
        ContinuousAlternatingMap.constOfIsEmpty_apply,
        Pi.sub_apply, canonicalPolyhamiltonianSection_apply]
      ring
    have hpair : DifferentiableAt ℝ
        (fun w : VerticalOrdinaryCoord N nHat ↦ (z.1, w)) z.2 :=
      (differentiableAt_const (c := z.1)).prodMk differentiableAt_id
    have hdiff_s1 : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (canonicalPolyhamiltonianSection X f₀ (z.1, w))) z.2 := by
      let constCLM := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ
        (VerticalOrdinaryCoord N nHat) (Fin nHat → ℝ) (Fin 0)).toLinearIsometry
        |>.toContinuousLinearMap
      have hXz := (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hf₀z : ∀ a, DifferentiableAt ℝ (f₀ a) z := fun a ↦
        ((hcomp'.1 a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hsec : DifferentiableAt ℝ (canonicalPolyhamiltonianSection X f₀) z := by
        refine differentiableAt_pi.mpr fun a ↦ ?_
        have hs : DifferentiableAt ℝ
            (fun y ↦ (∑ i : Fin N, ordP y (i, a) * (X y).1 i) + f₀ a y) z :=
          (DifferentiableAt.fun_sum fun i _ ↦
            ((ordP_coord_contDiff n N nHat i a).contDiffAt.differentiableAt (by simp)).mul
              (ordQ_differentiableAt hXz i)).add (hf₀z a)
        simpa only [canonicalPolyhamiltonianSection_def] using hs
      have hcomp1 : (fun w : VerticalOrdinaryCoord N nHat ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
            (canonicalPolyhamiltonianSection X f₀ (z.1, w))) =
          constCLM ∘ (canonicalPolyhamiltonianSection X f₀ ∘ fun w ↦ (z.1, w)) := rfl
      rw [hcomp1]
      exact constCLM.differentiableAt.comp z.2 (hsec.comp z.2 hpair)
    have hdiff_s2 : DifferentiableAt ℝ (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (fun a ↦ f₀ a (z.1, w))) z.2 := by
      let constCLM := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ
        (VerticalOrdinaryCoord N nHat) (Fin nHat → ℝ) (Fin 0)).toLinearIsometry
        |>.toContinuousLinearMap
      have hf₀z : DifferentiableAt ℝ (fun y a ↦ f₀ a y) z := differentiableAt_pi.mpr fun a ↦
        ((hcomp'.1 a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hcomp2 : (fun w : VerticalOrdinaryCoord N nHat ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
            (fun a ↦ f₀ a (z.1, w))) =
          constCLM ∘ ((fun y a ↦ f₀ a y) ∘ fun w ↦ (z.1, w)) := rfl
      rw [hcomp2]
      exact constCLM.differentiableAt.comp z.2 (hf₀z.comp z.2 hpair)
    have hfold1 : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (canonicalPolyhamiltonianSection X f₀ (z.1, w))) z.2 =
        verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
          (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X f₀ y)) z :=
      (verticalExtDeriv_def (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (canonicalPolyhamiltonianSection X f₀ y)) z).symm
    have hfold2 : extDeriv (fun w : VerticalOrdinaryCoord N nHat ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ (VerticalOrdinaryCoord N nHat) (Fin 0)
          (fun a ↦ f₀ a (z.1, w))) z.2 =
        verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
          (VerticalOrdinaryCoord N nHat) (Fin 0) (fun a ↦ f₀ a y)) z :=
      (verticalExtDeriv_def (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (fun a ↦ f₀ a y)) z).symm
    have hneg_cur : (-polysymplecticForm N nHat).curryLeft (X z) =
        -((polysymplecticForm N nHat).curryLeft (X z)) := by ext v a'; simp
    rw [hev_diff, TauCeti.extDeriv_sub hdiff_s1 hdiff_s2, hωz, hneg_cur, hfold1, hfold2, ← hhi]
    abel
  rw [isExactPolyhamiltonianOn_iff]
  constructor
  · intro hex z hz a i
    have hneg0 : verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (VerticalOrdinaryCoord N nHat) (Fin 0) (fun a' ↦ f₀ a' y)) z = 0 :=
      neg_eq_zero.mp ((hlink z hz).symm.trans (hex z hz))
    have h0 := congrFun (DFunLike.congr_fun hneg0 ![vBasisQ i]) a
    have hf₀z : DifferentiableAt ℝ (fun y a' ↦ f₀ a' y) z := differentiableAt_pi.mpr fun a' ↦
      ((hcomp'.1 a').contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rwa [verticalExtDeriv_section_eval hf₀z (vBasisQ i) a] at h0
  · intro hq0 z hz
    rw [hlink z hz]
    ext v a
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    have hf₀z : DifferentiableAt ℝ (fun y a' ↦ f₀ a' y) z := differentiableAt_pi.mpr fun a' ↦
      ((hcomp'.1 a').contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [ContinuousAlternatingMap.neg_apply, Pi.neg_apply, hv,
      verticalExtDeriv_section_eval hf₀z (v 0) a, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, fderiv_vertical_eq_sum]
    simp_rw [hq0 z hz a, (hcomp'.2 z hz).2.1 a]
    simp

/-! ### Sign Counterexample, `nHat = 1` Boundary, and Non-Vacuous Example -/

/-- Literal `+`-sign counterexample (Equation (27), `main.tex:468–470`): with `n = 1, N = 1,
nHat = 2`, defining `X_0^a := -p_0^a ∂X^0/∂q^0 + ∂f₀^a/∂q^0` using the literal `+` sign printed in
Equation (27) fails `i_X ω̂ = d_V(canonicalPolyhamiltonianSection X f₀)` when `f₀^a = (q^0)^2 / 2`,
whereas the repaired `-` sign matches `i_X ω̂ = d_V f`. -/
theorem polysymplectic_literal_plus_counterexample :
    ∃ (X_lit X_rep : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2)
      (f₀ : Fin 2 → OrdinaryMultiphaseCoord 1 1 2 → ℝ) (z : OrdinaryMultiphaseCoord 1 1 2),
      ContDiff ℝ (⊤ : ℕ∞) X_lit ∧
      ContDiff ℝ (⊤ : ℕ∞) X_rep ∧
      (∀ (a : Fin 2) (i k : Fin 1) (b : Fin 2) (y : OrdinaryMultiphaseCoord 1 1 2),
        fderiv ℝ (fun w ↦ (X_lit w).1 i) y (0, vBasisP k b) = 0 ∧
        fderiv ℝ (f₀ a) y (0, vBasisP k b) = 0) ∧
      (∀ (y : OrdinaryMultiphaseCoord 1 1 2) (i : Fin 1) (a : Fin 2),
        (X_lit y).2 (i, a) =
          -(∑ j : Fin 1, ordP y (j, a) * fderiv ℝ (fun w ↦ (X_lit w).1 j) y (0, vBasisQ i)) +
            fderiv ℝ (f₀ a) y (0, vBasisQ i)) ∧
      (polysymplecticForm 1 2).curryLeft (X_lit z) ≠
        verticalExtDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
          (VerticalOrdinaryCoord 1 2) (Fin 0) (canonicalPolyhamiltonianSection X_lit f₀ y)) z ∧
      IsPolyhamiltonianComponentsWithOn Set.univ X_rep f₀ ∧
      ∀ y : OrdinaryMultiphaseCoord 1 1 2,
        (polysymplecticForm 1 2).curryLeft (X_rep y) =
          verticalExtDeriv (fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
            (VerticalOrdinaryCoord 1 2) (Fin 0)
            (canonicalPolyhamiltonianSection X_rep f₀ w)) y := by
  let f₀ : Fin 2 → OrdinaryMultiphaseCoord 1 1 2 → ℝ := fun _ y ↦ (ordQ y 0) ^ 2 / 2
  let X_lit : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 :=
    fun y ↦ (0, fun _ ↦ ordQ y 0)
  let X_rep : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 :=
    fun y ↦ (0, fun _ ↦ -ordQ y 0)
  let z : OrdinaryMultiphaseCoord 1 1 2 := (0, (fun _ ↦ 1, 0))
  let qCLM : OrdinaryMultiphaseCoord 1 1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 × Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 2)))
  have hqCLM : (fun w : OrdinaryMultiphaseCoord 1 1 2 ↦ ordQ w 0) = qCLM := by
    ext w; simp [qCLM, ordQ_apply]
  have hordQ_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ ordQ y 0) :=
    hqCLM ▸ qCLM.contDiff
  have hf₀_smooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (f₀ a) := fun _ ↦
    (hordQ_smooth.pow 2).div_const 2
  have hf₀_deriv : ∀ a y v, fderiv ℝ (f₀ a) y (0, v) = ordQ y 0 * v.1 0 := by
    intro a y v
    have hfun : f₀ a = (1 / 2 : ℝ) • (⇑qCLM * ⇑qCLM) := by
      ext w; simp only [f₀, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← hqCLM, pow_two]; ring
    have hqd : DifferentiableAt ℝ qCLM y := qCLM.differentiableAt
    rw [hfun, fderiv_const_smul (hqd.mul hqd), fderiv_mul hqd hqd]
    simp [qCLM, ordQ_apply]; ring
  have hXrep_comp : IsPolyhamiltonianComponentsWithOn Set.univ X_rep f₀ := by
    rw [isPolyhamiltonianComponentsWithOn_iff]
    refine ⟨fun a ↦ (hf₀_smooth a).contDiffOn, fun y _ ↦ ?_⟩
    refine ⟨fun _ _ _ ↦ by simp [X_rep], fun a k b ↦ by
        rw [hf₀_deriv a]; simp [vBasisP_def],
      fun i a ↦ ?_⟩
    rw [Fin.eq_zero i, hf₀_deriv a]; simp [X_rep, vBasisQ_def, ordQ_apply]
  have hXlit_cd : ContDiff ℝ (⊤ : ℕ∞) X_lit :=
    contDiff_const.prodMk (contDiff_pi.mpr fun _ ↦ hordQ_smooth)
  have hXrep_cd : ContDiff ℝ (⊤ : ℕ∞) X_rep :=
    contDiff_const.prodMk (contDiff_pi.mpr fun _ ↦ hordQ_smooth.neg)
  have hXrep_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X_rep Set.univ := hXrep_cd.contDiffOn
  refine ⟨X_lit, X_rep, f₀, z, hXlit_cd, hXrep_cd, fun a i k b y ↦ ⟨by simp [X_lit], by
      rw [hf₀_deriv a]; simp [vBasisP_def]⟩,
    fun y i a ↦ by rw [Fin.eq_zero i, hf₀_deriv a]; simp [X_lit, vBasisQ_def, ordQ_apply],
    ?_, hXrep_comp,
    fun y ↦ interiorProduct_eq_verticalExtDeriv_canonicalPolyhamiltonianSection isOpen_univ
      hXrep_smooth hXrep_comp (Set.mem_univ y)⟩
  intro heq
  have h0 := congrFun (DFunLike.congr_fun heq ![vBasisQ 0]) 0
  rw [interiorProduct_polysymplecticForm_apply] at h0
  have hsec_diff : DifferentiableAt ℝ (canonicalPolyhamiltonianSection X_lit f₀) z := by
    refine differentiableAt_pi.mpr fun a ↦ ?_
    have heq_f : (fun y ↦ canonicalPolyhamiltonianSection X_lit f₀ y a) = f₀ a := by
      ext y; simp [canonicalPolyhamiltonianSection_apply, X_lit]
    rw [heq_f]; exact (hf₀_smooth a).contDiffAt.differentiableAt (by simp)
  rw [verticalExtDeriv_section_eval hsec_diff (vBasisQ 0) 0] at h0
  have heq_f : (fun y ↦ canonicalPolyhamiltonianSection X_lit f₀ y 0) = f₀ 0 := by
    ext y; simp [canonicalPolyhamiltonianSection_apply, X_lit]
  rw [heq_f, hf₀_deriv 0] at h0
  simp [X_lit, z, ordQ_apply, vBasisQ_def] at h0
  linarith

/-- Boundary counterexample at `nHat = 1`: `OrdinaryMultiphaseCoord 1 1 1` still satisfies
`IsPolysymplecticBundleForm`, and `X = p_0^0 ∂/∂q^0` is globally (and locally) polyhamiltonian
with `f^0 = (p_0^0)^2 / 2`, yet `X` violates condition (1) of Theorem 2 (`2 ≤ nHat` is sharp). -/
theorem polysymplectic_nHat_one_counterexample :
    IsPolysymplecticBundleForm 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ)
      (fun z : OrdinaryMultiphaseCoord 1 1 1 ↦ z.1) 1 1 1
      (ordPolysymplecticBundleForm 1 1 1) ∧
    (let X : OrdinaryMultiphaseCoord 1 1 1 → VerticalOrdinaryCoord 1 1 :=
      fun z ↦ (fun _ ↦ ordP z (0, 0), 0);
    IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 1) Set.univ X ∧
    IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 1) Set.univ X ∧
    ¬ IsPolyhamiltonianComponentsOn Set.univ X) := by
  refine ⟨isPolysymplecticBundleForm_polysymplecticForm 1 1 1 Nat.one_pos, ?_⟩
  dsimp only
  let X : OrdinaryMultiphaseCoord 1 1 1 → VerticalOrdinaryCoord 1 1 :=
    fun z ↦ (fun _ ↦ ordP z (0, 0), 0)
  let f : OrdinaryMultiphaseCoord 1 1 1 → (Fin 1 → ℝ) := fun z _ ↦ (ordP z (0, 0)) ^ 2 / 2
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ := by
    refine contDiffOn_pi.mpr fun _ ↦ ?_
    exact (((ordP_coord_contDiff 1 1 1 0 0).pow 2).div_const 2).contDiffOn
  have hf_diff : Differentiable ℝ f := fun z ↦
    (hf_smooth.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ z))).differentiableAt (by simp)
  have hf_deriv : ∀ z v, fderiv ℝ (fun y ↦ f y 0) z (0, v) = ordP z (0, 0) * v.2 (0, 0) := by
    intro z v
    let pCLM : OrdinaryMultiphaseCoord 1 1 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 × Fin 1 ↦ ℝ) (0, 0)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 × Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 1)))
    have hpCLM : (fun y : OrdinaryMultiphaseCoord 1 1 1 ↦ ordP y (0, 0)) = pCLM := by
      ext y; simp [pCLM, ordP_apply]
    have hfun : (fun y ↦ f y 0) = (1 / 2 : ℝ) • (⇑pCLM * ⇑pCLM) := by
      ext y; simp only [f, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← hpCLM, pow_two]; ring
    rw [hfun, fderiv_const_smul (pCLM.differentiableAt.mul pCLM.differentiableAt),
      fderiv_mul pCLM.differentiableAt pCLM.differentiableAt]
    simp [pCLM, ordP_apply]; ring
  have hglob : IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 1) Set.univ X := by
    rw [isGloballyPolyhamiltonianOn_iff]
    refine ⟨f, hf_smooth, fun z _ ↦ ?_⟩
    ext v a
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [Fin.eq_zero a, hv, verticalExtDeriv_section_eval (hf_diff z) (v 0) 0,
      interiorProduct_polysymplecticForm_apply, hf_deriv]
    simp [X]
  refine ⟨hglob, hglob.isLocallyPolyhamiltonianOn isOpen_univ, ?_⟩
  intro hcomp
  rw [isPolyhamiltonianComponentsOn_iff] at hcomp
  rcases hcomp with ⟨f₀, hf₀⟩
  rw [isPolyhamiltonianComponentsWithOn_iff] at hf₀
  have h0 := (hf₀.2 0 (Set.mem_univ 0)).1 0 0 0
  have hX0 : (fun y : OrdinaryMultiphaseCoord 1 1 1 ↦ (X y).1 0) =
      fun y ↦ ordP y (0, 0) := rfl
  rw [hX0, ordP_coord_fderiv_vertical] at h0
  simp [vBasisP_def] at h0

/-- Non-vacuous polysymplectic Hamiltonian example (`n = 1, N = 1, nHat = 2`):
`X^0 = x^0 q^0`, `f₀^a = (q^0)^2 / 2`, and `X_0^a = -p_0^a x^0 - q^0` satisfy
`IsPolyhamiltonianComponentsWithOn`, `IsGloballyPolyhamiltonianOn`, and
`IsLocallyPolyhamiltonianOn` on `Set.univ`. -/
theorem polysymplectic_example_nonvacuous :
    let X : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 := fun z ↦
      (fun _ ↦ ordX z 0 * ordQ z 0, fun (_, a) ↦ -(ordP z (0, a) * ordX z 0) - ordQ z 0)
    let f₀ : Fin 2 → OrdinaryMultiphaseCoord 1 1 2 → ℝ := fun _ z ↦ (ordQ z 0) ^ 2 / 2
    IsPolyhamiltonianComponentsWithOn Set.univ X f₀ ∧
    IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X ∧
    IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X := by
  dsimp only
  let xCLM : OrdinaryMultiphaseCoord 1 1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 2))
  let qCLM : OrdinaryMultiphaseCoord 1 1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 × Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 2)))
  let X : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 := fun z ↦
    (fun _ ↦ ordX z 0 * ordQ z 0, fun (_, a) ↦ -(ordP z (0, a) * ordX z 0) - ordQ z 0)
  let f₀ : Fin 2 → OrdinaryMultiphaseCoord 1 1 2 → ℝ := fun _ z ↦ (ordQ z 0) ^ 2 / 2
  have hxCLM : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ ordX y 0) = xCLM := by
    ext y; simp [xCLM, ordX_apply]
  have hqCLM : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ ordQ y 0) = qCLM := by
    ext y; simp [qCLM, ordQ_apply]
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ := by
    refine ContDiff.contDiffOn ?_
    refine (contDiff_pi.mpr fun _ ↦ (hxCLM ▸ xCLM.contDiff).mul (hqCLM ▸ qCLM.contDiff)).prodMk
      (contDiff_pi.mpr fun p ↦ ?_)
    exact (((ordP_coord_contDiff 1 1 2 0 p.2).mul (hxCLM ▸ xCLM.contDiff)).neg).sub
      (hqCLM ▸ qCLM.contDiff)
  have hf₀_smooth : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ a) Set.univ := fun a ↦
    ContDiff.contDiffOn ((((hqCLM ▸ qCLM.contDiff).pow 2).div_const 2))
  have hXQ_deriv : ∀ z v, fderiv ℝ (fun y ↦ (X y).1 0) z (0, v) = ordX z 0 * v.1 0 := by
    intro z v
    have hfun : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ (X y).1 0) = ⇑xCLM * ⇑qCLM := by
      ext y; simp [X, xCLM, qCLM, ordX_apply, ordQ_apply]
    rw [hfun, fderiv_mul xCLM.differentiableAt qCLM.differentiableAt]
    simp [xCLM, qCLM, ordX_apply]
  have hf₀_deriv : ∀ a z v, fderiv ℝ (f₀ a) z (0, v) = ordQ z 0 * v.1 0 := by
    intro a z v
    have hfun : f₀ a = (1 / 2 : ℝ) • (⇑qCLM * ⇑qCLM) := by
      ext y; simp [f₀, qCLM, ordQ_apply, pow_two]; ring
    rw [hfun, fderiv_const_smul (qCLM.differentiableAt.mul qCLM.differentiableAt),
      fderiv_mul qCLM.differentiableAt qCLM.differentiableAt]
    simp [qCLM, ordQ_apply]; ring
  have hcomp : IsPolyhamiltonianComponentsWithOn Set.univ X f₀ := by
    rw [isPolyhamiltonianComponentsWithOn_iff]
    refine ⟨hf₀_smooth, fun z _ ↦ ?_⟩
    refine ⟨fun i k b ↦ ?_, fun a k b ↦ ?_, fun i a ↦ ?_⟩
    · rw [Fin.eq_zero i, hXQ_deriv]; simp [vBasisP_def]
    · rw [hf₀_deriv a z (vBasisP k b)]; simp [vBasisP_def]
    · rw [Fin.eq_zero i, Fin.sum_univ_one, hXQ_deriv z (vBasisQ 0), hf₀_deriv a z (vBasisQ 0)]
      simp [X, vBasisQ_def]
  have hglob : IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X :=
    IsPolyhamiltonianComponentsOn.isGloballyPolyhamiltonianOn isOpen_univ hX_smooth
      ((isPolyhamiltonianComponentsOn_iff Set.univ X).mpr ⟨f₀, hcomp⟩)
  exact ⟨hcomp, hglob, hglob.isLocallyPolyhamiltonianOn isOpen_univ⟩

/-- Unconditional non-vacuous exact polyhamiltonian example (`n = 1, N = 1, nHat = 2`):
`X^0 = x^0 q^0` and `X_0^a = -p_0^a x^0` satisfy `ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ`,
`IsPolyhamiltonianComponentsWithOn Set.univ X 0`, `IsExactPolyhamiltonianOn polycanonicalForm
Set.univ X`, `IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X`, and
`IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X`. -/
theorem polysymplectic_exact_example_nonvacuous :
    let X : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 := fun z ↦
      (fun _ ↦ ordX z 0 * ordQ z 0, fun (_, a) ↦ -(ordP z (0, a) * ordX z 0))
    ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ ∧
    IsPolyhamiltonianComponentsWithOn Set.univ X 0 ∧
    IsExactPolyhamiltonianOn polycanonicalForm Set.univ X ∧
    IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X ∧
    IsLocallyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X := by
  dsimp only
  let xCLM : OrdinaryMultiphaseCoord 1 1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 2))
  let qCLM : OrdinaryMultiphaseCoord 1 1 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 × Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (VerticalOrdinaryCoord 1 2)))
  let X : OrdinaryMultiphaseCoord 1 1 2 → VerticalOrdinaryCoord 1 2 := fun z ↦
    (fun _ ↦ ordX z 0 * ordQ z 0, fun (_, a) ↦ -(ordP z (0, a) * ordX z 0))
  have hxCLM : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ ordX y 0) = xCLM := by
    ext y; simp [xCLM, ordX_apply]
  have hqCLM : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ ordQ y 0) = qCLM := by
    ext y; simp [qCLM, ordQ_apply]
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ := by
    refine ContDiff.contDiffOn ?_
    refine (contDiff_pi.mpr fun _ ↦ (hxCLM ▸ xCLM.contDiff).mul (hqCLM ▸ qCLM.contDiff)).prodMk
      (contDiff_pi.mpr fun p ↦ ?_)
    exact ((ordP_coord_contDiff 1 1 2 0 p.2).mul (hxCLM ▸ xCLM.contDiff)).neg
  have hXQ_deriv : ∀ z v, fderiv ℝ (fun y ↦ (X y).1 0) z (0, v) = ordX z 0 * v.1 0 := by
    intro z v
    have hfun : (fun y : OrdinaryMultiphaseCoord 1 1 2 ↦ (X y).1 0) = ⇑xCLM * ⇑qCLM := by
      ext y; simp [X, xCLM, qCLM, ordX_apply, ordQ_apply]
    rw [hfun, fderiv_mul xCLM.differentiableAt qCLM.differentiableAt]
    simp [xCLM, qCLM, ordX_apply]
  have hcomp : IsPolyhamiltonianComponentsWithOn Set.univ X 0 := by
    rw [isPolyhamiltonianComponentsWithOn_iff]
    refine ⟨fun _ ↦ contDiffOn_const, fun z _ ↦ ?_⟩
    refine ⟨fun i k b ↦ ?_, fun _ _ _ ↦ by simp, fun i a ↦ ?_⟩
    · rw [Fin.eq_zero i, hXQ_deriv]; simp [vBasisP_def]
    · rw [Fin.eq_zero i, Fin.sum_univ_one, hXQ_deriv z (vBasisQ 0)]
      simp [X, vBasisQ_def]
  have hexact : IsExactPolyhamiltonianOn polycanonicalForm Set.univ X :=
    (exactPolyhamiltonianOn_iff_components le_rfl isOpen_univ hX_smooth).mpr hcomp
  have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (polycanonicalForm (n := 1) (N := 1) (nHat := 2)) Set.univ := by
    refine ContDiff.contDiffOn ?_
    have hpoly : (polycanonicalForm (n := 1) (N := 1) (nHat := 2) :
        OrdinaryMultiphaseCoord 1 1 2 →
          VerticalOrdinaryCoord 1 2 [⋀^Fin 1]→L[ℝ] (Fin 2 → ℝ)) =
        fun z ↦ ∑ i : Fin 1, ∑ a : Fin 2, ordP z (i, a) •
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (Pi.single a (1 : ℝ))).compContinuousAlternatingMap (vdqForm i)) := by
      ext z v a; fin_cases a <;> simp [polycanonicalForm_apply, mul_comm]
    rw [hpoly]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun a _ ↦
      (ordP_coord_contDiff 1 1 2 i a).smul contDiff_const
  have hglob : IsGloballyPolyhamiltonianOn (fun _ ↦ polysymplecticForm 1 2) Set.univ X :=
    IsExactPolyhamiltonianOn.isGloballyPolyhamiltonianOn isOpen_univ hθ hX_smooth
      (fun z _ ↦ by rw [verticalExtDeriv_polycanonicalForm, neg_neg]) hexact
  exact ⟨hX_smooth, hcomp, hexact, hglob, hglob.isLocallyPolyhamiltonianOn isOpen_univ⟩

end

end Papers.arxiv_1010_0337
