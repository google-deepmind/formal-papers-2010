module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soley Ersoy, Murat Tosun, Hiroo Matsuda,
   "Generalized Mannheim Curves in Minkowski space-time $E_1^4$", arXiv:1006.4470 (v1),
   https://arxiv.org/abs/1006.4470v1, DOI: https://doi.org/10.14492/hokmj/1351086223. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_4470.Witnesses

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Non-Constant Curvature Witness for the Converse Mannheim Mate Theorem in $E_1^4$

Intended-domain non-vacuity witness for the converse generalized spacelike Mannheim mate theorem
(Theorem 3.2, `main.tex` lines 537–552) of Ersoy, Tosun, and Matsuda (`arXiv:1006.4470v1`) with
strictly non-constant curvatures $k_1$ and $k_2$, proved under standard Lean axioms:

- Starting from the Case 1 (`.timelikeFourth`) parametric curve `parametricMannheimCurve 1
  (fun u ↦ 2 * u) (fun _ ↦ 2) 0` on `Metric.ball 0 (1 / 2)` (proved in `Witnesses.lean` to have
  strictly non-constant curvatures `k₁, k₂` satisfying `k₁ = k₁² + k₂²`), we compute the exact
  fourth-order Taylor jet at `u = 0` of its constant-offset curve
  `mannheimOffsetCurve cUnit (frenetFrame cUnit) 1`.
- Parity orthogonality at `u = 0` yields `⟨e₁*'(0), e₁*'(0)⟩ < 0`, `⟨rem₂*(0), rem₂*(0)⟩ > 0`, and
  `det ![γ*', γ*'', γ*''', γ*''''] = 7808 / 50625 ≠ 0`, so by continuity on an open convex
  neighborhood `L` of `0`, the unit-speed reparametrization of the offset curve is a Case 3
  (`.timelikeSecond`) special spacelike Frenet curve forming a generalized spacelike Mannheim mate
  pair with `cUnit` (`witness_theorem32_nonconstant_curvatures`).

## Main declarations

- `Papers.arxiv_1006_4470.witness_theorem32_nonconstant_curvatures`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 3, Theorem 3.2
  (lines 537–552).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_1006_4470

section NonConstantConverseWitness

private noncomputable def witnessW (t : ℝ) : ℝ :=
  (75 + 40 * t - 16 * t ^ 2) ^ (-(1 : ℝ) / 2)

private noncomputable def witnessF (t : ℝ) : ℝ :=
  (5 + 4 * t) ^ (-(3 : ℝ) / 2) * (15 - 4 * t) ^ (-(5 : ℝ) / 2) *
    ((15 - 4 * t) ^ 3 - (5 + 4 * t) ^ 3 * (4 * t - 12))

private noncomputable def witnessE2 (u : ℝ) : Fin 4 → ℝ :=
  witnessW (u ^ 2) •
    ![(5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u,
      (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u,
      10,
      -(8 * u)]

private noncomputable def witnessOffsetU (u : ℝ) : Fin 4 → ℝ :=
  parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0 u + witnessE2 u

private lemma contDiffOn_minkowskiInner'' {v w : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hv : ContDiffOn ℝ ∞ v L) (hw : ContDiffOn ℝ ∞ w L) :
    ContDiffOn ℝ ∞ (fun t ↦ minkowskiInner (v t) (w t)) L := by
  have hvi := contDiffOn_pi.mp hv; have hwi := contDiffOn_pi.mp hw
  exact (((((hvi 0).neg.mul (hwi 0)).add ((hvi 1).mul (hwi 1))).add
    ((hvi 2).mul (hwi 2))).add ((hvi 3).mul (hwi 3))).congr fun _ _ ↦ by
      simp [minkowskiInner_apply]

private lemma contDiffOn_smul_vec'' {f : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f L) (hv : ContDiffOn ℝ ∞ v L) :
    ContDiffOn ℝ ∞ (fun t ↦ f t • v t) L :=
  contDiffOn_pi.mpr fun i ↦ hf.mul (contDiffOn_pi.mp hv i)

private lemma contDiffOn_deriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (deriv f) U :=
  hf.deriv_of_isOpen hU (by simp)

private lemma hasDerivAt_of_contDiffOn' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {u : ℝ} (hu : u ∈ U) :
    HasDerivAt f (deriv f u) u :=
  ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_smul_comp' {a φ : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ} {L I : Set ℝ} {s : ℝ}
    (hL_open : IsOpen L) (hI_open : IsOpen I) (ha : ContDiffOn ℝ ∞ a L)
    (hφ : ContDiffOn ℝ ∞ φ L) (hφ_maps : Set.MapsTo φ L I) (hv : ContDiffOn ℝ ∞ v I)
    (hs : s ∈ L) :
    HasDerivAt (fun t ↦ a t • v (φ t))
      (deriv a s • v (φ s) + (a s * deriv φ s) • deriv v (φ s)) s := by
  have hda := hasDerivAt_of_contDiffOn' hL_open ha hs
  have hdφ := hasDerivAt_of_contDiffOn' hL_open hφ hs
  have hdv := hasDerivAt_of_contDiffOn' hI_open hv (hφ_maps hs)
  have hcomp : HasDerivAt (fun t ↦ v (φ t)) (deriv φ s • deriv v (φ s)) s := hdv.scomp s hdφ
  convert hda.smul hcomp using 1
  rw [smul_smul, add_comm]

private lemma witnessE2_eq_frenetE2 {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    frenetE2 (unitSpeedReparam (parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0)
        (Metric.ball 0 (1 / 2)) 0)
      (arcLengthMap (parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0) 0 u) =
      witnessE2 u := by
  let c := parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0
  let cUnit := unitSpeedReparam c (Metric.ball 0 (1 / 2)) 0
  let φ := Function.invFunOn (arcLengthMap c 0) (Metric.ball 0 (1 / 2))
  let s := arcLengthMap c 0 u
  have hu₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 2) := by simp [Metric.mem_ball]
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 2 * x) (Metric.ball 0 (1 / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) (Metric.ball 0 (1 / 2)) := contDiffOn_const
  have hc_cd := contDiffOn_parametricMannheimCurve 1 Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hg hh (fun t ht ↦ (linearParametric_domain_pos ht).1)
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve Metric.isOpen_ball
    (convex_ball 0 (1 / 2)) hu₀ one_ne_zero hg hh (fun t ht ↦ (linearParametric_domain_pos ht).1)
  have hL_open := isOpen_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
    hc_cd hc_sp
  have hs : s ∈ arcLengthMap c 0 '' Metric.ball (0 : ℝ) (1 / 2) := ⟨u, hu, rfl⟩
  have hφs : φ s = u := invFunOn_arcLengthMap_apply Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hc_cd hc_sp hu
  obtain ⟨hA, hQ, _⟩ := linearParametric_quad_formulas u
  obtain ⟨hf_pos_u, hQ_pos, _⟩ := linearParametric_domain_pos hu
  have hA_pos : 0 < 5 + 4 * u ^ 2 := by nlinarith [sq_nonneg u]
  rw [hQ] at hQ_pos
  have hdφ : HasDerivAt φ
      (mannheimWeight (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) u * Real.sqrt (5 + 4 * u ^ 2))⁻¹ s := by
    have hd0 : HasDerivAt φ (minkowskiNorm (deriv c (φ s)))⁻¹ s :=
      hasDerivAt_invFunOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
        hu₀ hc_cd hc_sp hs
    rwa [hφs, minkowskiNorm_deriv_parametricMannheimCurve 1 Metric.isOpen_ball
      (convex_ball 0 (1 / 2)) hu₀ hg hh (fun t ht ↦ (linearParametric_domain_pos ht).1) hu,
      hA, abs_one, one_mul] at hd0
  let G : ℝ → Fin 4 → ℝ := fun t ↦
    (Real.sqrt (5 + 4 * t ^ 2))⁻¹ • ![Real.sinh t, Real.cosh t, 2 * t, 2]
  have hdG : HasDerivAt G
      ((Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3 •
        ![(5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u,
          (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u,
          10, -(8 * u)]) u := by
    have hdA : HasDerivAt (fun t : ℝ ↦ 5 + 4 * t ^ 2) (8 * u) u := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ (5 : ℝ)) 0 u := hasDerivAt_const u (5 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (4 : ℝ) using 1; ring
      simpa using h1.fun_add h2
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (5 + 4 * t ^ 2))⁻¹)
        (-(4 * u) * (Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3) u := by
      convert (hdA.sqrt hA_pos.ne').inv (Real.sqrt_pos.mpr hA_pos).ne' using 1
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne']; ring
    have hd_vec : HasDerivAt (fun t : ℝ ↦ ![Real.sinh t, Real.cosh t, 2 * t, 2])
        ![Real.cosh u, Real.sinh u, 2, 0] u := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact Real.hasDerivAt_sinh u
      · exact Real.hasDerivAt_cosh u
      · simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      · exact hasDerivAt_const u (2 : ℝ)
    convert hd_inv.smul hd_vec using 1
    have hsqA := Real.sq_sqrt hA_pos.le
    have hsqrt_ne := (Real.sqrt_pos.mpr hA_pos).ne'
    ext i
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hsqrt_ne]; rw [hsqA]; ring
  have hev : frenetE1 cUnit =ᶠ[𝓝 s] G ∘ φ := by
    filter_upwards [hL_open.mem_nhds hs] with r hr
    have hu' := invFunOn_arcLengthMap_mem hr
    have h1 := frenetE1_unitSpeedReparam_parametricMannheimCurve
      Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_ne_zero hg hh
      (fun t ht ↦ (linearParametric_domain_pos ht).1) hu'
    rw [arcLengthMap_invFunOn_apply hr] at h1
    change frenetE1 cUnit r =
      (1 / |(1 : ℝ)| * (Real.sqrt (mannheimQuadA (fun x ↦ 2 * x) (fun _ ↦ 2) (φ r)))⁻¹) •
        ![Real.sinh (φ r), Real.cosh (φ r), 2 * φ r, 2] at h1
    rw [h1, (linearParametric_quad_formulas (φ r)).1]
    simp [G]
  have hde1 : deriv (frenetE1 cUnit) s =
      ((mannheimWeight (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) u * Real.sqrt (5 + 4 * u ^ 2))⁻¹ *
        (Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3) •
        ![(5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u,
          (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u,
          10, -(8 * u)] := by
    have hcomp : HasDerivAt (G ∘ φ)
        ((mannheimWeight (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) u * Real.sqrt (5 + 4 * u ^ 2))⁻¹ •
          ((Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3 •
            ![(5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u,
              (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u,
              10, -(8 * u)])) s := by
      have hdG' : HasDerivAt G
          ((Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3 •
            ![(5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u,
              (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u,
              10, -(8 * u)]) (φ s) := by rwa [hφs]
      exact hdG'.scomp s hdφ
    rw [hev.deriv_eq, hcomp.deriv, smul_smul]
  have hk1 := frenetK1_unitSpeedReparam_parametricMannheimCurve
    Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_ne_zero hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1) hu
  change frenetE2 cUnit s = witnessE2 u
  rw [frenetE2_def, hde1, hk1, hA, hQ, abs_one, one_mul, abs_of_pos hQ_pos, smul_smul]
  congr 1
  have hprod : 75 + 40 * u ^ 2 - 16 * (u ^ 2) ^ 2 = (5 + 4 * u ^ 2) * (15 - 4 * u ^ 2) := by ring
  have hpow3 : (5 + 4 * u ^ 2) ^ (-(3 : ℝ) / 2) = (Real.sqrt (5 + 4 * u ^ 2))⁻¹ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le,
      show ((5 + 4 * u ^ 2) ^ (-((1 : ℝ) / 2))) ^ (3 : ℕ) =
        ((5 + 4 * u ^ 2) ^ (-((1 : ℝ) / 2))) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_mul hA_pos.le]
    norm_num
  rw [witnessW, hprod, Real.mul_rpow hA_pos.le hQ_pos.le, hpow3,
    show (5 + 4 * u ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (5 + 4 * u ^ 2))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le]; norm_num,
    show (15 - 4 * u ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (15 - 4 * u ^ 2))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hQ_pos.le]; norm_num]
  have h1 : mannheimWeight (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) u ≠ 0 := hf_pos_u.ne'
  have h2 : Real.sqrt (5 + 4 * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  have h3 : Real.sqrt (15 - 4 * u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  field_simp [h1, h2, h3]

private lemma deriv_of_even_sq {F : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0U : (0 : ℝ) ∈ U) (hF : ContDiffOn ℝ ∞ F U) :
    deriv (fun u ↦ F (u ^ 2)) 0 = 0 ∧
    deriv (deriv (fun u ↦ F (u ^ 2))) 0 = 2 * deriv F 0 ∧
    deriv (deriv (deriv (fun u ↦ F (u ^ 2)))) 0 = 0 ∧
    deriv (deriv (deriv (deriv (fun u ↦ F (u ^ 2))))) 0 = 12 * deriv (deriv F) 0 := by
  have hF1 := contDiffOn_deriv' hU hF
  have hF2 := contDiffOn_deriv' hU hF1
  have hF3 := contDiffOn_deriv' hU hF2
  have hmem : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 ∈ U := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 := (continuous_pow 2).continuousAt
    have hU0 : U ∈ 𝓝 ((0 : ℝ) ^ 2) := by simpa using hU.mem_nhds h0U
    exact hcont.eventually hU0
  let sqf : ℝ → ℝ := fun r ↦ r ^ 2
  have hd_sq (u : ℝ) : HasDerivAt sqf (2 * u) u := by
    simpa [sqf] using hasDerivAt_pow 2 u
  have hd1_ev : deriv (fun u ↦ F (u ^ 2)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ 2 * u * deriv F (u ^ 2) := by
    filter_upwards [hmem] with u hu
    have hc : HasDerivAt (F ∘ sqf) (deriv F (sqf u) * (2 * u)) u :=
      HasDerivAt.comp u (hasDerivAt_of_contDiffOn' hU hF hu) (hd_sq u)
    change deriv (F ∘ sqf) u = _
    rw [hc.deriv]; dsimp only [sqf]; ring
  have hd1_0 : deriv (fun u ↦ F (u ^ 2)) 0 = 0 := by rw [hd1_ev.eq_of_nhds]; ring
  have hd2_ev : deriv (deriv (fun u ↦ F (u ^ 2))) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ 2 * deriv F (u ^ 2) + 4 * u ^ 2 * deriv (deriv F) (u ^ 2) := by
    filter_upwards [hd1_ev.eventuallyEq_nhds, hmem] with u hu hmu
    rw [hu.deriv_eq]
    have hcomp : HasDerivAt (deriv F ∘ sqf) (deriv (deriv F) (sqf u) * (2 * u)) u :=
      HasDerivAt.comp u (hasDerivAt_of_contDiffOn' hU hF1 hmu) (hd_sq u)
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    change deriv (fun i ↦ 2 * i * (deriv F ∘ sqf) i) u = _
    rw [(hlin.fun_mul hcomp).deriv]; dsimp only [sqf, Function.comp_apply]; ring
  have hd2_0 : deriv (deriv (fun u ↦ F (u ^ 2))) 0 = 2 * deriv F 0 := by
    rw [hd2_ev.eq_of_nhds]; simp
  have hd3_ev : deriv (deriv (deriv (fun u ↦ F (u ^ 2)))) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ 12 * u * deriv (deriv F) (u ^ 2) +
        8 * u ^ 3 * deriv (deriv (deriv F)) (u ^ 2) := by
    filter_upwards [hd2_ev.eventuallyEq_nhds, hmem] with u hu hmu
    rw [hu.deriv_eq]
    have hcomp1 : HasDerivAt (deriv F ∘ sqf) (deriv (deriv F) (sqf u) * (2 * u)) u :=
      HasDerivAt.comp u (hasDerivAt_of_contDiffOn' hU hF1 hmu) (hd_sq u)
    have h1 : HasDerivAt (fun r ↦ 2 * (deriv F ∘ sqf) r)
        (4 * u * deriv (deriv F) (sqf u)) u := by
      have hm := hcomp1.const_mul (2 : ℝ)
      change HasDerivAt (fun r ↦ 2 * (deriv F ∘ sqf) r) (2 * (deriv (deriv F) (sqf u) * (2 * u))) u
        at hm
      convert hm using 1; ring
    have h4sq : HasDerivAt (fun r : ℝ ↦ 4 * r ^ 2) (8 * u) u := by
      convert (hd_sq u).const_mul (4 : ℝ) using 1; ring
    have hcomp2 : HasDerivAt (deriv (deriv F) ∘ sqf)
        (deriv (deriv (deriv F)) (sqf u) * (2 * u)) u :=
      HasDerivAt.comp u (hasDerivAt_of_contDiffOn' hU hF2 hmu) (hd_sq u)
    change deriv (fun i ↦ 2 * (deriv F ∘ sqf) i + 4 * i ^ 2 * (deriv (deriv F) ∘ sqf) i) u = _
    rw [(h1.fun_add (h4sq.fun_mul hcomp2)).deriv]; dsimp only [sqf, Function.comp_apply]; ring
  have hd3_0 : deriv (deriv (deriv (fun u ↦ F (u ^ 2)))) 0 = 0 := by
    rw [hd3_ev.eq_of_nhds]; simp
  have hd4_0 : deriv (deriv (deriv (deriv (fun u ↦ F (u ^ 2))))) 0 =
      12 * deriv (deriv F) 0 := by
    rw [hd3_ev.deriv_eq]
    have hdF2 : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) 0) (sqf 0) := by
      simpa [sqf] using hasDerivAt_of_contDiffOn' hU hF2 h0U
    have hdF3 : HasDerivAt (deriv (deriv (deriv F)))
        (deriv (deriv (deriv (deriv F))) 0) (sqf 0) := by
      simpa [sqf] using hasDerivAt_of_contDiffOn' hU hF3 h0U
    have h12 : HasDerivAt (fun r : ℝ ↦ 12 * r) 12 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (12 : ℝ)
    have h8c : HasDerivAt (fun r : ℝ ↦ 8 * r ^ 3) 0 0 := by
      convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul (8 : ℝ) using 1; simp
    have hcomp2 : HasDerivAt (deriv (deriv F) ∘ sqf)
        (deriv (deriv (deriv F)) 0 * (2 * 0)) 0 := HasDerivAt.comp 0 hdF2 (hd_sq 0)
    have hcomp3 : HasDerivAt (deriv (deriv (deriv F)) ∘ sqf)
        (deriv (deriv (deriv (deriv F))) 0 * (2 * 0)) 0 := HasDerivAt.comp 0 hdF3 (hd_sq 0)
    change deriv (fun i ↦ 12 * i * (deriv (deriv F) ∘ sqf) i +
      8 * i ^ 3 * (deriv (deriv (deriv F)) ∘ sqf) i) 0 = _
    rw [((h12.fun_mul hcomp2).fun_add (h8c.fun_mul hcomp3)).deriv]; simp [sqf]
  exact ⟨hd1_0, hd2_0, hd3_0, hd4_0⟩

private lemma deriv_mul_at_zero {a b : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0U : (0 : ℝ) ∈ U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    deriv (fun u ↦ a u * b u) 0 = deriv a 0 * b 0 + a 0 * deriv b 0 ∧
    deriv (deriv (fun u ↦ a u * b u)) 0 =
      deriv (deriv a) 0 * b 0 + 2 * deriv a 0 * deriv b 0 + a 0 * deriv (deriv b) 0 ∧
    deriv (deriv (deriv (fun u ↦ a u * b u))) 0 =
      deriv (deriv (deriv a)) 0 * b 0 + 3 * deriv (deriv a) 0 * deriv b 0 +
      3 * deriv a 0 * deriv (deriv b) 0 + a 0 * deriv (deriv (deriv b)) 0 ∧
    deriv (deriv (deriv (deriv (fun u ↦ a u * b u)))) 0 =
      deriv (deriv (deriv (deriv a))) 0 * b 0 + 4 * deriv (deriv (deriv a)) 0 * deriv b 0 +
      6 * deriv (deriv a) 0 * deriv (deriv b) 0 + 4 * deriv a 0 * deriv (deriv (deriv b)) 0 +
      a 0 * deriv (deriv (deriv (deriv b))) 0 := by
  have ha1 := contDiffOn_deriv' hU ha; have hb1 := contDiffOn_deriv' hU hb
  have ha2 := contDiffOn_deriv' hU ha1; have hb2 := contDiffOn_deriv' hU hb1
  have ha3 := contDiffOn_deriv' hU ha2; have hb3 := contDiffOn_deriv' hU hb2
  have hd_of {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) {u : ℝ} (hu : u ∈ U) :
      HasDerivAt f (deriv f u) u := hasDerivAt_of_contDiffOn' hU hf hu
  have hd1_ev : deriv (fun u ↦ a u * b u) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv a u * b u + a u * deriv b u := by
    filter_upwards [hU.mem_nhds h0U] with u hu
    exact ((hd_of ha hu).fun_mul (hd_of hb hu)).deriv
  have hd2_ev : deriv (deriv (fun u ↦ a u * b u)) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv (deriv a) u * b u + 2 * deriv a u * deriv b u + a u * deriv (deriv b) u := by
    filter_upwards [hd1_ev.eventuallyEq_nhds, hU.mem_nhds h0U] with u hu hmu
    rw [hu.deriv_eq]
    have h1 := (hd_of ha1 hmu).fun_mul (hd_of hb hmu)
    have h2 := (hd_of ha hmu).fun_mul (hd_of hb1 hmu)
    rw [(h1.fun_add h2).deriv]; ring
  have hd3_ev : deriv (deriv (deriv (fun u ↦ a u * b u))) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv (deriv (deriv a)) u * b u + 3 * deriv (deriv a) u * deriv b u +
        3 * deriv a u * deriv (deriv b) u + a u * deriv (deriv (deriv b)) u := by
    filter_upwards [hd2_ev.eventuallyEq_nhds, hU.mem_nhds h0U] with u hu hmu
    rw [hu.deriv_eq]
    have h1 := (hd_of ha2 hmu).fun_mul (hd_of hb hmu)
    have h2 := ((hd_of ha1 hmu).const_mul (2 : ℝ)).fun_mul (hd_of hb1 hmu)
    have h3 := (hd_of ha hmu).fun_mul (hd_of hb2 hmu)
    rw [((h1.fun_add h2).fun_add h3).deriv]; ring
  refine ⟨hd1_ev.eq_of_nhds, hd2_ev.eq_of_nhds, hd3_ev.eq_of_nhds, ?_⟩
  rw [hd3_ev.deriv_eq]
  have h1 := (hd_of ha3 h0U).fun_mul (hd_of hb h0U)
  have h2 := ((hd_of ha2 h0U).const_mul (3 : ℝ)).fun_mul (hd_of hb1 h0U)
  have h3 := ((hd_of ha1 h0U).const_mul (3 : ℝ)).fun_mul (hd_of hb2 h0U)
  have h4 := (hd_of ha h0U).fun_mul (hd_of hb3 h0U)
  rw [(((h1.fun_add h2).fun_add h3).fun_add h4).deriv]; ring

private lemma witnessW_jets :
    ContDiffOn ℝ ∞ witnessW (Metric.ball 0 (1 / 4)) ∧
    witnessW 0 = Real.sqrt 3 / 15 ∧
    deriv witnessW 0 = -4 * Real.sqrt 3 / 225 ∧
    deriv (deriv witnessW) 0 = 32 * Real.sqrt 3 / 1125 := by
  let p : ℝ → ℝ := fun t ↦ 75 + 40 * t - 16 * t ^ 2
  have hp_pos : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), 0 < p t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h := abs_lt.mp ht; dsimp only [p]; nlinarith
  have hp_cd : ContDiff ℝ ∞ p :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul (contDiff_id.pow 2)))
  have hW_cd : ContDiffOn ℝ ∞ witnessW (Metric.ball 0 (1 / 4)) := fun t ht ↦
    (hp_cd.contDiffAt.rpow_const_of_ne (hp_pos t ht).ne').contDiffWithinAt
  have hp0 : p 0 = 75 := by norm_num [p]
  have hsq25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h75 : (75 : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt 3 / 15 := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hs75 : Real.sqrt 75 = 5 * Real.sqrt 3 := by
      rw [show (75 : ℝ) = 25 * 3 by norm_num, Real.sqrt_mul (by norm_num), hsq25]
    rw [hs75]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hW0 : witnessW 0 = Real.sqrt 3 / 15 := by simpa [witnessW, p, hp0] using h75
  have hdp (t : ℝ) : HasDerivAt p (40 - 32 * t) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 75 + 40 * x) 40 t := by
      have ha : HasDerivAt (fun _ : ℝ ↦ (75 : ℝ)) 0 t := hasDerivAt_const t (75 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ 40 * x) 40 t := by
        simpa using (hasDerivAt_id t).const_mul (40 : ℝ)
      simpa using ha.fun_add hb
    have h2 : HasDerivAt (fun x : ℝ ↦ 16 * x ^ 2) (32 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (16 : ℝ) using 1; ring
    exact h1.fun_sub h2
  have hd1_ev : deriv witnessW =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ -(1 / 2 : ℝ) * p t ^ (-(3 : ℝ) / 2) * (40 - 32 * t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simp [Metric.mem_ball] : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 4))] with t ht
    have hd := (hdp t).rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hp_pos t ht).ne')
    rw [show (fun y ↦ p y ^ (-(1 : ℝ) / 2)) = witnessW from rfl] at hd
    rw [hd.deriv]; norm_num; ring
  have h75_3 : (75 : ℝ) ^ (-(3 : ℝ) / 2) = Real.sqrt 3 / 1125 := by
    rw [show (-(3 : ℝ) / 2) = (-(1 : ℝ) / 2) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num), h75, Real.rpow_neg_one]; ring
  have h75_5 : (75 : ℝ) ^ (-(5 : ℝ) / 2) = Real.sqrt 3 / 84375 := by
    rw [show (-(5 : ℝ) / 2) = (-(3 : ℝ) / 2) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num), h75_3, Real.rpow_neg_one]; ring
  have hd1_0 : deriv witnessW 0 = -4 * Real.sqrt 3 / 225 := by
    rw [hd1_ev.eq_of_nhds]; rw [hp0, h75_3]; ring
  have hd2_0 : deriv (deriv witnessW) 0 = 32 * Real.sqrt 3 / 1125 := by
    rw [hd1_ev.deriv_eq]
    have hrpow : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * p t ^ (-(3 : ℝ) / 2))
        (-(1 / 2 : ℝ) * ((40 - 32 * 0) * (-(3 : ℝ) / 2) * p 0 ^ (-(3 : ℝ) / 2 - 1))) 0 :=
      ((hdp 0).rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by rw [hp0]; norm_num))).const_mul _
    have hlin : HasDerivAt (fun t : ℝ ↦ 40 - 32 * t) (-32) 0 := by
      have ha := hasDerivAt_const (0 : ℝ) (40 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ 32 * x) 32 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (32 : ℝ)
      simpa using ha.fun_sub hb
    rw [(hrpow.fun_mul hlin).deriv, hp0, show (-(3 : ℝ) / 2 - 1) = -(5 : ℝ) / 2 by ring,
      h75_3, h75_5]
    ring
  exact ⟨hW_cd, hW0, hd1_0, hd2_0⟩

private lemma witnessF_jets :
    ContDiffOn ℝ ∞ witnessF (Metric.ball 0 (1 / 4)) ∧
    witnessF 0 = 13 * Real.sqrt 3 / 45 ∧
    deriv witnessF 0 = -88 * Real.sqrt 3 / 675 := by
  let a : ℝ → ℝ := fun t ↦ 5 + 4 * t
  let q : ℝ → ℝ := fun t ↦ 15 - 4 * t
  let D : ℝ → ℝ := fun t ↦ q t ^ 3 - a t ^ 3 * (4 * t - 12)
  have ha0 : a 0 = 5 := by norm_num [a]
  have hq0 : q 0 = 15 := by norm_num [q]
  have hD0 : D 0 = 4875 := by norm_num [D, a, q]
  have ha_pos : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), 0 < a t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h := abs_lt.mp ht; dsimp only [a]; linarith
  have hq_pos : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), 0 < q t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h := abs_lt.mp ht; dsimp only [q]; linarith
  have ha_cd : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hD_cd : ContDiff ℝ ∞ D :=
    (hq_cd.pow 3).sub ((ha_cd.pow 3).mul ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hF_cd : ContDiffOn ℝ ∞ witnessF (Metric.ball 0 (1 / 4)) := fun t ht ↦
    (((ha_cd.contDiffAt.rpow_const_of_ne (ha_pos t ht).ne').mul
      (hq_cd.contDiffAt.rpow_const_of_ne (hq_pos t ht).ne')).mul hD_cd.contDiffAt).contDiffWithinAt
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h75_sqrt : Real.sqrt 5 * Real.sqrt 15 = 5 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (5 : ℝ) * 15 = 25 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), hsq25]
  have hprod0 : (5 : ℝ) ^ (-(3 : ℝ) / 2) * (15 : ℝ) ^ (-(5 : ℝ) / 2) = Real.sqrt 3 / 16875 := by
    rw [show (-(3 : ℝ) / 2) = (-1 : ℝ) + -((1 : ℝ) / 2) by ring,
      show (-(5 : ℝ) / 2) = (-2 : ℝ) + -((1 : ℝ) / 2) by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_neg_one, show (15 : ℝ) ^ (-2 : ℝ) = (225 : ℝ)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hmul : (Real.sqrt 5)⁻¹ * (Real.sqrt 15)⁻¹ = (5 * Real.sqrt 3)⁻¹ := by
      rw [← mul_inv, h75_sqrt]
    calc (5 : ℝ)⁻¹ * (Real.sqrt 5)⁻¹ * ((225 : ℝ)⁻¹ * (Real.sqrt 15)⁻¹)
        = (5 : ℝ)⁻¹ * (225 : ℝ)⁻¹ * ((Real.sqrt 5)⁻¹ * (Real.sqrt 15)⁻¹) := by ring
      _ = (5 : ℝ)⁻¹ * (225 : ℝ)⁻¹ * (5 * Real.sqrt 3)⁻¹ := by rw [hmul]
      _ = Real.sqrt 3 / 16875 := by field_simp [hsq3_ne]; nlinarith [hsq3]
  have hF0 : witnessF 0 = 13 * Real.sqrt 3 / 45 := by
    change (a 0) ^ (-(3 : ℝ) / 2) * (q 0) ^ (-(5 : ℝ) / 2) * D 0 = _
    rw [ha0, hq0, hD0, hprod0]; ring
  have hda0 : HasDerivAt a 4 0 := by
    have h1 := hasDerivAt_const (0 : ℝ) (5 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
    simpa [a] using h1.fun_add h2
  have hdq0 : HasDerivAt q (-4) 0 := by
    have h1 := hasDerivAt_const (0 : ℝ) (15 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
    simpa [q] using h1.fun_sub h2
  have hdD0 : HasDerivAt D 400 0 := by
    have hd1 := hdq0.fun_pow 3
    have hd2 := hda0.fun_pow 3
    have hd3 : HasDerivAt (fun t : ℝ ↦ 4 * t - 12) 4 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
      simpa using h1.fun_sub (hasDerivAt_const (0 : ℝ) (12 : ℝ))
    convert hd1.fun_sub (hd2.fun_mul hd3) using 1; rw [ha0, hq0]; norm_num
  have hdar := hda0.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by rw [ha0]; norm_num))
  have hdqr := hdq0.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (by rw [hq0]; norm_num))
  have hF_d : HasDerivAt witnessF _ 0 := (hdar.fun_mul hdqr).fun_mul hdD0
  have h5_5 : (5 : ℝ) ^ (-(3 : ℝ) / 2 - 1) = (5 : ℝ)⁻¹ * (5 : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [show (-(3 : ℝ) / 2 - 1) = (-1 : ℝ) + (-(3 : ℝ) / 2) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]
  have h15_7 : (15 : ℝ) ^ (-(5 : ℝ) / 2 - 1) = (15 : ℝ)⁻¹ * (15 : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [show (-(5 : ℝ) / 2 - 1) = (-1 : ℝ) + (-(5 : ℝ) / 2) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]
  have hdF0 : deriv witnessF 0 = -88 * Real.sqrt 3 / 675 := by
    rw [hF_d.deriv, ha0, hq0, h5_5, h15_7]
    linear_combination (-2200 : ℝ) * hprod0
  exact ⟨hF_cd, hF0, hdF0⟩

private lemma deriv_q0_q1_jets :
    let q₀ : ℝ → ℝ := fun u ↦ (5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u
    let q₁ : ℝ → ℝ := fun u ↦ (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u
    (q₀ 0 = 5 ∧ deriv q₀ 0 = 0 ∧ deriv (deriv q₀) 0 = 5 ∧
      deriv (deriv (deriv q₀)) 0 = 0 ∧ deriv (deriv (deriv (deriv q₀))) 0 = 37) ∧
    (q₁ 0 = 0 ∧ deriv q₁ 0 = 1 ∧ deriv (deriv q₁) 0 = 0 ∧
      deriv (deriv (deriv q₁)) 0 = 17 ∧ deriv (deriv (deriv (deriv q₁))) 0 = 0) := by
  intro q₀ q₁
  have hstep (a b : ℝ) :
      (deriv (fun u : ℝ ↦ (a + 4 * u ^ 2) * Real.cosh u + b * u * Real.sinh u) =
        fun u ↦ ((a + b) + 4 * u ^ 2) * Real.sinh u + (b + 8) * u * Real.cosh u) ∧
      (deriv (fun u : ℝ ↦ (a + 4 * u ^ 2) * Real.sinh u + b * u * Real.cosh u) =
        fun u ↦ ((a + b) + 4 * u ^ 2) * Real.cosh u + (b + 8) * u * Real.sinh u) := by
    constructor <;> refine funext fun u ↦ ?_
    · have h1 : HasDerivAt (fun x : ℝ ↦ a + 4 * x ^ 2) (8 * u) u := by
        have ha := hasDerivAt_const u a
        have hb : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (8 * u) u := by
          convert (hasDerivAt_pow 2 u).const_mul (4 : ℝ) using 1; ring
        simpa using ha.fun_add hb
      have h2 : HasDerivAt (fun x : ℝ ↦ b * x) b u := by
        simpa using (hasDerivAt_id u).const_mul b
      rw [((h1.fun_mul (Real.hasDerivAt_cosh u)).fun_add
        (h2.fun_mul (Real.hasDerivAt_sinh u))).deriv]; ring
    · have h1 : HasDerivAt (fun x : ℝ ↦ a + 4 * x ^ 2) (8 * u) u := by
        have ha := hasDerivAt_const u a
        have hb : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (8 * u) u := by
          convert (hasDerivAt_pow 2 u).const_mul (4 : ℝ) using 1; ring
        simpa using ha.fun_add hb
      have h2 : HasDerivAt (fun x : ℝ ↦ b * x) b u := by
        simpa using (hasDerivAt_id u).const_mul b
      rw [((h1.fun_mul (Real.hasDerivAt_sinh u)).fun_add
        (h2.fun_mul (Real.hasDerivAt_cosh u))).deriv]; ring
  have hq0_eq : q₀ = fun u ↦ (5 + 4 * u ^ 2) * Real.cosh u + (-4) * u * Real.sinh u :=
    funext fun u ↦ by dsimp [q₀]; ring
  have hq1_eq : q₁ = fun u ↦ (5 + 4 * u ^ 2) * Real.sinh u + (-4) * u * Real.cosh u :=
    funext fun u ↦ by dsimp [q₁]; ring
  have d0_1 : deriv q₀ = fun u ↦ (1 + 4 * u ^ 2) * Real.sinh u + 4 * u * Real.cosh u := by
    rw [hq0_eq, (hstep 5 (-4)).1]; norm_num
  have d0_2 : deriv (deriv q₀) = fun u ↦ (5 + 4 * u ^ 2) * Real.cosh u + 12 * u * Real.sinh u := by
    rw [d0_1, (hstep 1 4).2]; norm_num
  have d0_3 : deriv (deriv (deriv q₀)) =
      fun u ↦ (17 + 4 * u ^ 2) * Real.sinh u + 20 * u * Real.cosh u := by
    rw [d0_2, (hstep 5 12).1]; norm_num
  have d0_4 : deriv (deriv (deriv (deriv q₀))) =
      fun u ↦ (37 + 4 * u ^ 2) * Real.cosh u + 28 * u * Real.sinh u := by
    rw [d0_3, (hstep 17 20).2]; norm_num
  have d1_1 : deriv q₁ = fun u ↦ (1 + 4 * u ^ 2) * Real.cosh u + 4 * u * Real.sinh u := by
    rw [hq1_eq, (hstep 5 (-4)).2]; norm_num
  have d1_2 : deriv (deriv q₁) = fun u ↦ (5 + 4 * u ^ 2) * Real.sinh u + 12 * u * Real.cosh u := by
    rw [d1_1, (hstep 1 4).1]; norm_num
  have d1_3 : deriv (deriv (deriv q₁)) =
      fun u ↦ (17 + 4 * u ^ 2) * Real.cosh u + 20 * u * Real.sinh u := by
    rw [d1_2, (hstep 5 12).2]; norm_num
  have d1_4 : deriv (deriv (deriv (deriv q₁))) =
      fun u ↦ (37 + 4 * u ^ 2) * Real.sinh u + 28 * u * Real.cosh u := by
    rw [d1_3, (hstep 17 20).1]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [q₀]
  · simp [d0_1]
  · simp [d0_2]
  · simp [d0_3]
  · simp [d0_4]
  · simp [q₁]
  · simp [d1_1]
  · simp [d1_2]
  · simp [d1_3]
  · simp [d1_4]

private lemma deriv_witnessOffsetU_jets :
    let v := deriv witnessOffsetU
    v 0 = ![0, 16 * Real.sqrt 3 / 45, 0, 2 * Real.sqrt 3 / 45] ∧
    deriv v 0 = ![4 * Real.sqrt 3 / 9, 0, 2 * Real.sqrt 3 / 9, 0] ∧
    deriv (deriv v) 0 = ![0, 712 * Real.sqrt 3 / 675, 0, 224 * Real.sqrt 3 / 675] ∧
    deriv (deriv (deriv v)) 0 = ![196 * Real.sqrt 3 / 75, 0, 416 * Real.sqrt 3 / 225, 0] := by
  intro v
  let B := Metric.ball (0 : ℝ) (1 / 2)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have h0B : (0 : ℝ) ∈ B := by simp [B, Metric.mem_ball]
  have h0Q : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 4) := by simp [Metric.mem_ball]
  obtain ⟨hW_cd, hW0, hW1, hW2⟩ := witnessW_jets
  obtain ⟨hF_cd, hF0, hF1⟩ := witnessF_jets
  obtain ⟨hWu1, hWu2, hWu3, hWu4⟩ := deriv_of_even_sq Metric.isOpen_ball h0Q hW_cd
  obtain ⟨hFu1, hFu2, hFu3, _⟩ := deriv_of_even_sq Metric.isOpen_ball h0Q hF_cd
  have hsq_maps : Set.MapsTo (fun u : ℝ ↦ u ^ 2) B (Metric.ball 0 (1 / 4)) := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_sq]
    dsimp only [B] at hu; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have h1 := sq_lt_sq' (by linarith [abs_nonneg u]) hu
    rw [sq_abs] at h1; linarith
  have hWu_cd : ContDiffOn ℝ ∞ (fun u ↦ witnessW (u ^ 2)) B :=
    hW_cd.comp (contDiff_id.pow 2).contDiffOn hsq_maps
  have hFu_cd : ContDiffOn ℝ ∞ (fun u ↦ witnessF (u ^ 2)) B :=
    hF_cd.comp (contDiff_id.pow 2).contDiffOn hsq_maps
  have hf_eq : ∀ u ∈ B, mannheimWeight (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) u = witnessF (u ^ 2) := by
    intro u hu
    obtain ⟨hA, hQ, hN⟩ := linearParametric_quad_formulas u
    obtain ⟨_, hQ_pos, hN_neg⟩ := linearParametric_domain_pos hu
    have hA_pos : 0 < 5 + 4 * u ^ 2 := by nlinarith [sq_nonneg u]
    rw [hQ] at hQ_pos; rw [hN] at hN_neg
    have hD_pos : 0 < (15 - 4 * u ^ 2) ^ 3 - (5 + 4 * u ^ 2) ^ 3 * (4 * u ^ 2 - 12) := by
      have hneg := mul_neg_of_pos_of_neg (pow_pos hA_pos 3) hN_neg
      linarith [pow_pos hQ_pos 3]
    rw [mannheimWeight_eq_quad, hA, hQ, hN, abs_of_pos hQ_pos, abs_of_pos hD_pos, witnessF]
  let q₀ : ℝ → ℝ := fun u ↦ (5 + 4 * u ^ 2) * Real.cosh u - 4 * u * Real.sinh u
  let q₁ : ℝ → ℝ := fun u ↦ (5 + 4 * u ^ 2) * Real.sinh u - 4 * u * Real.cosh u
  have hq0_cd : ContDiffOn ℝ ∞ q₀ B :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul Real.contDiff_cosh).sub
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_sinh)).contDiffOn
  have hq1_cd : ContDiffOn ℝ ∞ q₁ B :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul Real.contDiff_sinh).sub
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_cosh)).contDiffOn
  have he2_cd : ContDiffOn ℝ ∞ witnessE2 B := by
    refine contDiffOn_smul_vec'' hWu_cd (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hq0_cd
    · exact hq1_cd
    · exact contDiffOn_const
    · exact (contDiff_const.mul contDiff_id).neg.contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 2 * x) B := (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) B := contDiffOn_const
  have hc_cd := contDiffOn_parametricMannheimCurve 1 hB_open (convex_ball 0 (1 / 2)) h0B hg hh
    (fun t ht ↦ (linearParametric_domain_pos ht).1)
  have hv_cd : ContDiffOn ℝ ∞ v B := contDiffOn_deriv' hB_open (hc_cd.add he2_cd)
  have hv_ev : v =ᶠ[𝓝 (0 : ℝ)] fun u ↦
      ![witnessF (u ^ 2) * Real.sinh u, witnessF (u ^ 2) * Real.cosh u,
        witnessF (u ^ 2) * (2 * u), witnessF (u ^ 2) * 2] + deriv witnessE2 u := by
    filter_upwards [hB_open.mem_nhds h0B] with u hu
    have hc1 := hasDerivAt_parametricMannheimCurve 1 hB_open (convex_ball 0 (1 / 2)) h0B hg hh
      (fun t ht ↦ (linearParametric_domain_pos ht).1) hu
    have he2d := hasDerivAt_of_contDiffOn' hB_open he2_cd hu
    change deriv (fun x ↦ parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0 x +
      witnessE2 x) u = _
    rw [(hc1.fun_add he2d).deriv]
    congr 1; ext i; fin_cases i <;> simp [hf_eq u hu]
  have hsh_d : deriv Real.sinh = Real.cosh := funext fun x ↦ (Real.hasDerivAt_sinh x).deriv
  have hch_d : deriv Real.cosh = Real.sinh := funext fun x ↦ (Real.hasDerivAt_cosh x).deriv
  have hsh_d2 : deriv (deriv Real.sinh) = Real.sinh := by rw [hsh_d, hch_d]
  have hsh_d3 : deriv (deriv (deriv Real.sinh)) = Real.cosh := by rw [hsh_d2, hsh_d]
  have hch_d2 : deriv (deriv Real.cosh) = Real.cosh := by rw [hch_d, hsh_d]
  have hch_d3 : deriv (deriv (deriv Real.cosh)) = Real.sinh := by rw [hch_d2, hch_d]
  obtain ⟨hq0_j, hq1_j⟩ := deriv_q0_q1_jets
  change q₀ 0 = 5 ∧ deriv q₀ 0 = 0 ∧ deriv (deriv q₀) 0 = 5 ∧
    deriv (deriv (deriv q₀)) 0 = 0 ∧ deriv (deriv (deriv (deriv q₀))) 0 = 37 at hq0_j
  change q₁ 0 = 0 ∧ deriv q₁ 0 = 1 ∧ deriv (deriv q₁) 0 = 0 ∧
    deriv (deriv (deriv q₁)) 0 = 17 ∧ deriv (deriv (deriv (deriv q₁))) 0 = 0 at hq1_j
  have hFsh := deriv_mul_at_zero hB_open h0B hFu_cd Real.contDiff_sinh.contDiffOn
  have hFch := deriv_mul_at_zero hB_open h0B hFu_cd Real.contDiff_cosh.contDiffOn
  have hF2u := deriv_mul_at_zero hB_open h0B hFu_cd hg
  have hF2 := deriv_mul_at_zero hB_open h0B hFu_cd (contDiffOn_const (c := (2 : ℝ)))
  have hWq0 := deriv_mul_at_zero hB_open h0B hWu_cd hq0_cd
  have hWq1 := deriv_mul_at_zero hB_open h0B hWu_cd hq1_cd
  have hW10 := deriv_mul_at_zero hB_open h0B hWu_cd (contDiffOn_const (c := (10 : ℝ)))
  have hm8_cd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ -(8 * u)) B :=
    ((contDiff_const (c := (8 : ℝ))).mul contDiff_id).neg.contDiffOn
  have hW8u := deriv_mul_at_zero hB_open h0B hWu_cd hm8_cd
  have hcoord (f : ℝ → Fin 4 → ℝ) (i : Fin 4) (hf : ContDiffOn ℝ ∞ f B) :
      deriv f 0 i = deriv (fun u ↦ f u i) 0 ∧
      deriv (deriv f) 0 i = deriv (deriv (fun u ↦ f u i)) 0 ∧
      deriv (deriv (deriv f)) 0 i = deriv (deriv (deriv (fun u ↦ f u i))) 0 := by
    have hf1 := contDiffOn_deriv' hB_open hf
    have hf2 := contDiffOn_deriv' hB_open hf1
    have h1 : (fun u ↦ deriv f u i) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ deriv (fun r ↦ f r i) u := by
      filter_upwards [hB_open.mem_nhds h0B] with u hu
      exact ((hasDerivAt_pi.mp (hasDerivAt_of_contDiffOn' hB_open hf hu)) i).deriv.symm
    have h2 : (fun u ↦ deriv (deriv f) u i) =ᶠ[𝓝 (0 : ℝ)]
        fun u ↦ deriv (deriv (fun r ↦ f r i)) u := by
      filter_upwards [h1.eventuallyEq_nhds, hB_open.mem_nhds h0B] with u hu1 hu
      rw [← hu1.deriv_eq]
      exact ((hasDerivAt_pi.mp (hasDerivAt_of_contDiffOn' hB_open hf1 hu)) i).deriv.symm
    refine ⟨h1.eq_of_nhds, h2.eq_of_nhds, ?_⟩
    rw [← h2.deriv_eq]
    exact ((hasDerivAt_pi.mp (hasDerivAt_of_contDiffOn' hB_open hf2 h0B)) i).deriv.symm
  have hsum_d (a b : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a B) (hb : ContDiffOn ℝ ∞ b B) :
      deriv (fun u ↦ a u + b u) 0 = deriv a 0 + deriv b 0 ∧
      deriv (deriv (fun u ↦ a u + b u)) 0 = deriv (deriv a) 0 + deriv (deriv b) 0 ∧
      deriv (deriv (deriv (fun u ↦ a u + b u))) 0 =
        deriv (deriv (deriv a)) 0 + deriv (deriv (deriv b)) 0 := by
    have ha1 := contDiffOn_deriv' hB_open ha; have hb1 := contDiffOn_deriv' hB_open hb
    have ha2 := contDiffOn_deriv' hB_open ha1; have hb2 := contDiffOn_deriv' hB_open hb1
    have e1 : deriv (fun u ↦ a u + b u) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ deriv a u + deriv b u := by
      filter_upwards [hB_open.mem_nhds h0B] with u hu
      exact ((hasDerivAt_of_contDiffOn' hB_open ha hu).fun_add
        (hasDerivAt_of_contDiffOn' hB_open hb hu)).deriv
    have e2 : deriv (deriv (fun u ↦ a u + b u)) =ᶠ[𝓝 (0 : ℝ)]
        fun u ↦ deriv (deriv a) u + deriv (deriv b) u := by
      filter_upwards [e1.eventuallyEq_nhds, hB_open.mem_nhds h0B] with u hu hmu
      rw [hu.deriv_eq]
      exact ((hasDerivAt_of_contDiffOn' hB_open ha1 hmu).fun_add
        (hasDerivAt_of_contDiffOn' hB_open hb1 hmu)).deriv
    refine ⟨e1.eq_of_nhds, e2.eq_of_nhds, ?_⟩
    rw [e2.deriv_eq]
    exact ((hasDerivAt_of_contDiffOn' hB_open ha2 h0B).fun_add
      (hasDerivAt_of_contDiffOn' hB_open hb2 h0B)).deriv
  have h_eval (i : Fin 4) {a b : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a B) (hb : ContDiffOn ℝ ∞ b B)
      (hev : (fun u ↦ v u i) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ a u + deriv b u) :
      v 0 i = a 0 + deriv b 0 ∧
      deriv v 0 i = deriv a 0 + deriv (deriv b) 0 ∧
      deriv (deriv v) 0 i = deriv (deriv a) 0 + deriv (deriv (deriv b)) 0 ∧
      deriv (deriv (deriv v)) 0 i =
        deriv (deriv (deriv a)) 0 + deriv (deriv (deriv (deriv b))) 0 := by
    obtain ⟨hc1, hc2, hc3⟩ := hcoord v i hv_cd
    obtain ⟨hs1, hs2, hs3⟩ := hsum_d a (deriv b) ha (contDiffOn_deriv' hB_open hb)
    have h1 := Filter.EventuallyEq.deriv hev
    have h2 := Filter.EventuallyEq.deriv h1
    refine ⟨hev.eq_of_nhds, ?_, ?_, ?_⟩
    · rw [hc1, h1.eq_of_nhds, hs1]
    · rw [hc2, h2.eq_of_nhds, hs2]
    · rw [hc3, h2.deriv_eq, hs3]
  have hvev_c (i : Fin 4) : (fun u ↦ v u i) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ (![witnessF (u ^ 2) * Real.sinh u, witnessF (u ^ 2) * Real.cosh u,
        witnessF (u ^ 2) * (2 * u), witnessF (u ^ 2) * 2] i) + deriv (fun r ↦ witnessE2 r i) u := by
    filter_upwards [hv_ev, hB_open.mem_nhds h0B] with u hu hmu
    have h1 := congr_fun hu i; simp only [Pi.add_apply] at h1
    have h2 : deriv witnessE2 u i = deriv (fun r ↦ witnessE2 r i) u :=
      ((hasDerivAt_pi.mp (hasDerivAt_of_contDiffOn' hB_open he2_cd hmu)) i).deriv.symm
    rw [h1, h2]
  have h0 := h_eval 0 (hFu_cd.mul Real.contDiff_sinh.contDiffOn) (hWu_cd.mul hq0_cd)
    (by simpa [witnessE2, q₀] using hvev_c 0)
  have h1 := h_eval 1 (hFu_cd.mul Real.contDiff_cosh.contDiffOn) (hWu_cd.mul hq1_cd)
    (by simpa [witnessE2, q₁] using hvev_c 1)
  have h2 := h_eval 2 (hFu_cd.mul hg) (hWu_cd.mul (contDiffOn_const (c := (10 : ℝ))))
    (by simpa [witnessE2] using hvev_c 2)
  have h3 := h_eval 3 (hFu_cd.mul (contDiffOn_const (c := (2 : ℝ)))) (hWu_cd.mul hm8_cd)
    (by simpa [witnessE2] using hvev_c 3)
  have h2u1 : deriv (fun u : ℝ ↦ 2 * u) = fun _ ↦ (2 : ℝ) :=
    funext fun u ↦ (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u).deriv
  have h2u2 : deriv (deriv (fun u : ℝ ↦ 2 * u)) = fun _ ↦ (0 : ℝ) := by
    rw [h2u1]; exact funext fun u ↦ deriv_const u (2 : ℝ)
  have h2u3 : deriv (deriv (deriv (fun u : ℝ ↦ 2 * u))) = fun _ ↦ (0 : ℝ) := by
    rw [h2u2]; exact funext fun u ↦ deriv_const u (0 : ℝ)
  have hm8u1 : deriv (fun u : ℝ ↦ -(8 * u)) = fun _ ↦ (-8 : ℝ) := funext fun u ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(8 * x)) (-8) u := by
      have h8 : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 u := by
        simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
      exact h8.fun_neg
    exact hd.deriv
  have hm8u2 : deriv (deriv (fun u : ℝ ↦ -(8 * u))) = fun _ ↦ (0 : ℝ) := by
    rw [hm8u1]; exact funext fun u ↦ deriv_const u (-8 : ℝ)
  have hm8u3 : deriv (deriv (deriv (fun u : ℝ ↦ -(8 * u)))) = fun _ ↦ (0 : ℝ) := by
    rw [hm8u2]; exact funext fun u ↦ deriv_const u (0 : ℝ)
  have hm8u4 : deriv (deriv (deriv (deriv (fun u : ℝ ↦ -(8 * u))))) = fun _ ↦ (0 : ℝ) := by
    rw [hm8u3]; exact funext fun u ↦ deriv_const u (0 : ℝ)
  have hc_d (c : ℝ) :
      deriv (fun _ : ℝ ↦ c) = (fun _ ↦ (0 : ℝ)) ∧
      deriv (deriv (fun _ : ℝ ↦ c)) = (fun _ ↦ (0 : ℝ)) ∧
      deriv (deriv (deriv (fun _ : ℝ ↦ c))) = (fun _ ↦ (0 : ℝ)) ∧
      deriv (deriv (deriv (deriv (fun _ : ℝ ↦ c)))) = (fun _ ↦ (0 : ℝ)) := by
    have d1 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := funext fun u ↦ deriv_const u c
    have d2 : deriv (deriv (fun _ : ℝ ↦ c)) = fun _ ↦ (0 : ℝ) := by
      rw [d1]; exact funext fun u ↦ deriv_const u (0 : ℝ)
    have d3 : deriv (deriv (deriv (fun _ : ℝ ↦ c))) = fun _ ↦ (0 : ℝ) := by
      rw [d2]; exact funext fun u ↦ deriv_const u (0 : ℝ)
    have d4 : deriv (deriv (deriv (deriv (fun _ : ℝ ↦ c)))) = fun _ ↦ (0 : ℝ) := by
      rw [d3]; exact funext fun u ↦ deriv_const u (0 : ℝ)
    exact ⟨d1, d2, d3, d4⟩
  obtain ⟨h10_1, h10_2, h10_3, h10_4⟩ := hc_d 10
  obtain ⟨h2_1, h2_2, h2_3, _⟩ := hc_d 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; match i with
    | 0 => rw [h0.1, hWq0.1, hWu1, hq0_j.2.1]; simp
    | 1 => rw [h1.1, hWq1.1, hWu1, hq1_j.2.1]; simp [hF0, hW0]; ring
    | 2 => rw [h2.1, hW10.1, hWu1, h10_1]; simp
    | 3 => rw [h3.1, hW8u.1, hm8u1, hWu1]; simp [hF0, hW0]; ring
  · ext i; match i with
    | 0 =>
      rw [h0.2.1, hFsh.1, hWq0.2.1, hsh_d, hWu2, hWu1, hFu1, hq0_j.2.2.1, hq0_j.2.1, hq0_j.1]
      simp [hF0, hW0, hW1]; ring
    | 1 =>
      rw [h1.2.1, hFch.1, hWq1.2.1, hch_d, hWu2, hWu1, hFu1, hq1_j.2.2.1, hq1_j.2.1, hq1_j.1]
      simp
    | 2 =>
      rw [h2.2.1, hF2u.1, hW10.2.1, h2u1, h10_2, h10_1, hWu2, hWu1, hFu1]
      simp [hF0, hW1]; ring
    | 3 =>
      rw [h3.2.1, hF2.1, hW8u.2.1, h2_1, hm8u2, hm8u1, hWu2, hWu1, hFu1]; simp
  · ext i; match i with
    | 0 =>
      rw [h0.2.2.1, hFsh.2.1, hWq0.2.2.1, hsh_d2, hsh_d, hWu3, hWu2, hWu1, hFu2, hFu1,
        hq0_j.2.2.2.1, hq0_j.2.2.1, hq0_j.2.1, hq0_j.1]
      simp
    | 1 =>
      rw [h1.2.2.1, hFch.2.1, hWq1.2.2.1, hch_d2, hch_d, hWu3, hWu2, hWu1, hFu2, hFu1,
        hq1_j.2.2.2.1, hq1_j.2.2.1, hq1_j.2.1, hq1_j.1]
      simp [hF0, hF1, hW0, hW1]; ring
    | 2 =>
      rw [h2.2.2.1, hF2u.2.1, hW10.2.2.1, h2u2, h2u1, h10_3, h10_2, h10_1, hWu3, hWu2, hWu1,
        hFu2, hFu1]
      simp
    | 3 =>
      rw [h3.2.2.1, hF2.2.1, hW8u.2.2.1, h2_2, h2_1, hm8u3, hm8u2, hm8u1, hWu3, hWu2, hWu1, hFu2]
      simp [hF1, hW1]; ring
  · ext i; match i with
    | 0 =>
      rw [h0.2.2.2, hFsh.2.2.1, hWq0.2.2.2, hsh_d3, hsh_d2, hsh_d, hWu4, hWu3, hWu2, hWu1,
        hFu3, hFu2, hFu1, hq0_j.2.2.2.2, hq0_j.2.2.2.1, hq0_j.2.2.1, hq0_j.2.1, hq0_j.1]
      simp [hF0, hF1, hW0, hW1, hW2]; ring
    | 1 =>
      rw [h1.2.2.2, hFch.2.2.1, hWq1.2.2.2, hch_d3, hch_d2, hch_d, hWu4, hWu3, hWu2, hWu1,
        hFu3, hFu2, hFu1, hq1_j.2.2.2.2, hq1_j.2.2.2.1, hq1_j.2.2.1, hq1_j.2.1, hq1_j.1]
      simp
    | 2 =>
      rw [h2.2.2.2, hF2u.2.2.1, hW10.2.2.2, h2u3, h2u2, h2u1, h10_4, h10_3, h10_2, h10_1,
        hWu4, hWu3, hWu2, hWu1, hFu3, hFu2, hFu1]
      simp [hF1, hW2]; ring
    | 3 =>
      rw [h3.2.2.2, hF2.2.2.1, hW8u.2.2.2, h2_3, h2_2, h2_1, hm8u4, hm8u3, hm8u2, hm8u1,
        hWu4, hWu3, hWu2, hWu1, hFu3]
      simp

private lemma witnessOffsetU_frenet_near_zero
    (hγU_cd : ContDiffOn ℝ ∞ witnessOffsetU (Metric.ball 0 (1 / 2)))
    (hγU_sp : IsSpacelikeCurveOn witnessOffsetU (Metric.ball 0 (1 / 2))) :
    let γU_unit := unitSpeedReparam witnessOffsetU (Metric.ball 0 (1 / 2)) 0
    ∃ δ > 0, Metric.ball (0 : ℝ) δ ⊆ arcLengthMap witnessOffsetU 0 '' Metric.ball 0 (1 / 2) ∧
      (∀ r ∈ Metric.ball (0 : ℝ) δ,
        minkowskiInner (deriv (frenetE1 γU_unit) r) (deriv (frenetE1 γU_unit) r) < 0 ∧
        0 < minkowskiInner (frenetRem2 γU_unit r) (frenetRem2 γU_unit r) ∧
        frenetK3 γU_unit r ≠ 0) := by
  intro γU_unit
  let B := Metric.ball (0 : ℝ) (1 / 2)
  let LStar₀ := arcLengthMap witnessOffsetU 0 '' B
  let φU := Function.invFunOn (arcLengthMap witnessOffsetU 0) B
  have hu₀ : (0 : ℝ) ∈ B := by simp [B, Metric.mem_ball]
  have hLS₀_open := isOpen_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hγU_cd hγU_sp
  have h0LS₀ : (0 : ℝ) ∈ LStar₀ := ⟨0, hu₀, arcLengthMap_self witnessOffsetU 0⟩
  have hγU_unit_cd := contDiffOn_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hγU_cd hγU_sp
  have hφU_cd := contDiffOn_invFunOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hγU_cd hγU_sp
  have hφU0 : φU 0 = 0 := by
    have h := invFunOn_arcLengthMap_apply Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
      hγU_cd hγU_sp hu₀
    rwa [arcLengthMap_self] at h
  obtain ⟨hv0, hv1, hv2, hv3⟩ := deriv_witnessOffsetU_jets
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv0_v1 : minkowskiInner (deriv witnessOffsetU 0) (deriv (deriv witnessOffsetU) 0) = 0 := by
    rw [hv0, hv1, minkowskiInner_apply]; simp
  have hv1_sq : minkowskiInner (deriv (deriv witnessOffsetU) 0)
      (deriv (deriv witnessOffsetU) 0) = -(4 / 9 : ℝ) := by
    rw [hv1, minkowskiInner_apply]; simp; linear_combination (-12 / 81 : ℝ) * hsq3
  have hv1_v2 : minkowskiInner (deriv (deriv witnessOffsetU) 0)
      (deriv (deriv (deriv witnessOffsetU)) 0) = 0 := by
    rw [hv1, hv2, minkowskiInner_apply]; simp
  have hdet_v : Matrix.det ![deriv witnessOffsetU 0, deriv (deriv witnessOffsetU) 0,
      deriv (deriv (deriv witnessOffsetU)) 0,
      deriv (deriv (deriv (deriv witnessOffsetU))) 0] = 7808 / 50625 := by
    rw [hv0, hv1, hv2, hv3, ← signedInner_signedCross4 isCausalSignVec_minkowski13Sign,
      ← minkowskiInner_def, minkowskiInner_apply,
      signedCross4_apply_zero, signedCross4_apply_one, signedCross4_apply_two,
      signedCross4_apply_three,
      minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq3
    linear_combination (7808 / 455625 : ℝ) * hsq3_4
  let ρ : ℝ → ℝ := fun u ↦ minkowskiNorm (deriv witnessOffsetU u)
  have hρ_pos0 : 0 < ρ 0 := minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hγU_sp hu₀
  have hρ_cd : ContDiffOn ℝ ∞ ρ B :=
    contDiffOn_minkowskiNorm_of_ne_zero Metric.isOpen_ball
      (contDiffOn_deriv' Metric.isOpen_ball hγU_cd)
      (fun u hu ↦ (hγU_sp u hu).ne')
  have hdρ0 : HasDerivAt ρ 0 0 := by
    have hdv := hasDerivAt_of_contDiffOn' Metric.isOpen_ball
      (contDiffOn_deriv' Metric.isOpen_ball hγU_cd) hu₀
    have hq_d : HasDerivAt (fun u ↦ minkowskiInner (deriv witnessOffsetU u)
        (deriv witnessOffsetU u)) 0 0 := by
      have h1 := hasDerivAt_minkowskiInner hdv hdv
      rw [minkowskiInner_comm (deriv (deriv witnessOffsetU) 0) _, hv0_v1, add_zero] at h1
      exact h1
    have hev : ρ =ᶠ[𝓝 (0 : ℝ)]
        fun u ↦ Real.sqrt (minkowskiInner (deriv witnessOffsetU u) (deriv witnessOffsetU u)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu₀] with u hu
      dsimp only [ρ]
      rw [minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def, abs_of_pos (hγU_sp u hu)]
    simpa using (hq_d.sqrt (hγU_sp 0 hu₀).ne').congr_of_eventuallyEq hev
  have hdφU0 : HasDerivAt φU (ρ 0)⁻¹ 0 := by
    have hd : HasDerivAt φU (ρ (φU 0))⁻¹ 0 :=
      hasDerivAt_invFunOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
        hu₀ hγU_cd hγU_sp h0LS₀
    rwa [hφU0] at hd
  have he1_ev : frenetE1 γU_unit =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ (ρ (φU r))⁻¹ • deriv witnessOffsetU (φU r) := by
    filter_upwards [hLS₀_open.mem_nhds h0LS₀] with r hr
    rw [frenetE1_def,
      (hasDerivAt_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
        hγU_cd hγU_sp hr).deriv]
  have hde1_0 : deriv (frenetE1 γU_unit) 0 = ((ρ 0)⁻¹ ^ 2) • deriv (deriv witnessOffsetU) 0 := by
    rw [he1_ev.deriv_eq]
    have hd_inv : HasDerivAt (fun r ↦ (ρ (φU r))⁻¹) 0 0 := by
      have hdρ0' : HasDerivAt ρ 0 (φU 0) := by rwa [hφU0]
      have h1 : HasDerivAt (ρ ∘ φU) 0 0 := by
        convert hdρ0'.comp 0 hdφU0 using 1; ring
      have hne : (ρ ∘ φU) 0 ≠ 0 := by change ρ (φU 0) ≠ 0; rw [hφU0]; exact hρ_pos0.ne'
      have h2 : HasDerivAt (fun r ↦ (ρ (φU r))⁻¹) (-0 / (ρ (φU 0)) ^ 2) 0 := h1.inv hne
      simpa using h2
    have hdv : HasDerivAt (deriv witnessOffsetU) (deriv (deriv witnessOffsetU) (φU 0)) (φU 0) := by
      rw [hφU0]
      exact hasDerivAt_of_contDiffOn' Metric.isOpen_ball
        (contDiffOn_deriv' Metric.isOpen_ball hγU_cd) hu₀
    have hd_comp : HasDerivAt (deriv witnessOffsetU ∘ φU)
        ((ρ 0)⁻¹ • deriv (deriv witnessOffsetU) 0) 0 := by
      convert hdv.scomp 0 hdφU0 using 1; rw [hφU0]
    have hd := hd_inv.fun_smul hd_comp
    change deriv (fun i ↦ (ρ (φU i))⁻¹ • (deriv witnessOffsetU ∘ φU) i) 0 = _
    rw [hd.deriv, zero_smul, add_zero, hφU0, smul_smul, sq]
  have hstep2_0 : minkowskiInner (deriv (frenetE1 γU_unit) 0) (deriv (frenetE1 γU_unit) 0) < 0 := by
    rw [hde1_0, minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
      ← minkowskiInner_def, hv1_sq]
    have hpos : 0 < (ρ 0)⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hρ_pos0.ne')
    nlinarith
  have hde1_cd : ContDiffOn ℝ ∞ (deriv (frenetE1 γU_unit)) LStar₀ :=
    contDiffOn_deriv' hLS₀_open (contDiffOn_deriv' hLS₀_open hγU_unit_cd)
  have hstep2_ev : ∀ᶠ r in 𝓝 (0 : ℝ),
      minkowskiInner (deriv (frenetE1 γU_unit) r) (deriv (frenetE1 γU_unit) r) < 0 :=
    ((contDiffOn_minkowskiInner'' hde1_cd hde1_cd).contDiffAt
      (hLS₀_open.mem_nhds h0LS₀)).continuousAt.eventually (gt_mem_nhds hstep2_0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hstep2_ev.and (hLS₀_open.mem_nhds h0LS₀))
  let U₁ := Metric.ball (0 : ℝ) δ₁
  have h0U₁ : (0 : ℝ) ∈ U₁ := Metric.mem_ball_self hδ₁_pos
  have hU₁_sub : U₁ ⊆ LStar₀ := fun r hr ↦ (hδ₁_sub r hr).2
  have hde1_ne_U₁ : ∀ r ∈ U₁,
      minkowskiInner (deriv (frenetE1 γU_unit) r) (deriv (frenetE1 γU_unit) r) ≠ 0 :=
    fun r hr ↦ (hδ₁_sub r hr).1.ne
  have hk1_cd_U₁ : ContDiffOn ℝ ∞ (frenetK1 γU_unit) U₁ :=
    contDiffOn_minkowskiNorm_of_ne_zero Metric.isOpen_ball (hde1_cd.mono hU₁_sub) hde1_ne_U₁
  have hk1_ne_U₁ : ∀ r ∈ U₁, frenetK1 γU_unit r ≠ 0 := fun r hr ↦
    ((signedNorm_pos_iff minkowski13Sign _).mpr (hde1_ne_U₁ r hr)).ne'
  have he2_cd_U₁ : ContDiffOn ℝ ∞ (frenetE2 γU_unit) U₁ :=
    contDiffOn_smul_vec'' (hk1_cd_U₁.inv hk1_ne_U₁) (hde1_cd.mono hU₁_sub)
  have hrem2_cd_U₁ : ContDiffOn ℝ ∞ (frenetRem2 γU_unit) U₁ :=
    (contDiffOn_deriv' Metric.isOpen_ball he2_cd_U₁).sub
      (contDiffOn_smul_vec'' ((contDiffOn_minkowskiInner'' he2_cd_U₁ he2_cd_U₁).neg.mul hk1_cd_U₁)
        ((contDiffOn_deriv' hLS₀_open hγU_unit_cd).mono hU₁_sub))
  have hrem2_0_pos : 0 < minkowskiInner (frenetRem2 γU_unit 0) (frenetRem2 γU_unit 0) := by
    have hk1_ne0 : frenetK1 γU_unit 0 ≠ 0 := hk1_ne_U₁ 0 h0U₁
    have he1_0 : frenetE1 γU_unit 0 = (ρ 0)⁻¹ • deriv witnessOffsetU 0 := by
      have h := he1_ev.eq_of_nhds; rwa [hφU0] at h
    have he2_0 : frenetE2 γU_unit 0 =
        ((frenetK1 γU_unit 0)⁻¹ * (ρ 0)⁻¹ ^ 2) • deriv (deriv witnessOffsetU) 0 := by
      rw [frenetE2_def, hde1_0, smul_smul]
    have hlam_cd_U₁ : ContDiffOn ℝ ∞ (fun r ↦ (ρ (φU r))⁻¹) U₁ :=
      ((hρ_cd.comp (hφU_cd.mono hU₁_sub) (fun r hr ↦ invFunOn_arcLengthMap_mem (hU₁_sub hr))).inv
        fun r hr ↦ (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hγU_sp
          (invFunOn_arcLengthMap_mem (hU₁_sub hr))).ne')
    have hdφU_cd_U₁ : ContDiffOn ℝ ∞ (deriv φU) U₁ :=
      contDiffOn_deriv' Metric.isOpen_ball (hφU_cd.mono hU₁_sub)
    let a₁₀ : ℝ → ℝ := fun r ↦ (frenetK1 γU_unit r)⁻¹ * deriv (fun t ↦ (ρ (φU t))⁻¹) r
    let a₁₁ : ℝ → ℝ := fun r ↦ (frenetK1 γU_unit r)⁻¹ * ((ρ (φU r))⁻¹ * deriv φU r)
    have ha₁₀_cd : ContDiffOn ℝ ∞ a₁₀ U₁ :=
      (hk1_cd_U₁.inv hk1_ne_U₁).mul (contDiffOn_deriv' Metric.isOpen_ball hlam_cd_U₁)
    have ha₁₁_cd : ContDiffOn ℝ ∞ a₁₁ U₁ :=
      (hk1_cd_U₁.inv hk1_ne_U₁).mul (hlam_cd_U₁.mul hdφU_cd_U₁)
    have he2_ev : frenetE2 γU_unit =ᶠ[𝓝 (0 : ℝ)]
        fun r ↦ a₁₀ r • deriv witnessOffsetU (φU r) +
          a₁₁ r • deriv (deriv witnessOffsetU) (φU r) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0U₁] with r hr
      have hev1 : frenetE1 γU_unit =ᶠ[𝓝 r]
          fun t ↦ (ρ (φU t))⁻¹ • deriv witnessOffsetU (φU t) := by
        filter_upwards [hLS₀_open.mem_nhds (hU₁_sub hr)] with t ht
        rw [frenetE1_def,
          (hasDerivAt_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
            hγU_cd hγU_sp ht).deriv]
      have hd := hasDerivAt_smul_comp' Metric.isOpen_ball Metric.isOpen_ball hlam_cd_U₁
        (hφU_cd.mono hU₁_sub) (fun t ht ↦ invFunOn_arcLengthMap_mem (hU₁_sub ht))
        (contDiffOn_deriv' Metric.isOpen_ball hγU_cd) hr
      rw [frenetE2_def, hev1.deriv_eq, hd.deriv, smul_add, smul_smul, smul_smul]
    have hde2_0 : deriv (frenetE2 γU_unit) 0 =
        (deriv a₁₀ 0 • deriv witnessOffsetU 0 +
          (a₁₀ 0 * deriv φU 0) • deriv (deriv witnessOffsetU) 0) +
        (deriv a₁₁ 0 • deriv (deriv witnessOffsetU) 0 +
          (a₁₁ 0 * deriv φU 0) • deriv (deriv (deriv witnessOffsetU)) 0) := by
      rw [he2_ev.deriv_eq]
      have h1 := hasDerivAt_smul_comp' Metric.isOpen_ball Metric.isOpen_ball ha₁₀_cd
        (hφU_cd.mono hU₁_sub) (fun t ht ↦ invFunOn_arcLengthMap_mem (hU₁_sub ht))
        (contDiffOn_deriv' Metric.isOpen_ball hγU_cd) h0U₁
      have h2 := hasDerivAt_smul_comp' Metric.isOpen_ball Metric.isOpen_ball ha₁₁_cd
        (hφU_cd.mono hU₁_sub) (fun t ht ↦ invFunOn_arcLengthMap_mem (hU₁_sub ht))
        (contDiffOn_deriv' Metric.isOpen_ball (contDiffOn_deriv' Metric.isOpen_ball hγU_cd)) h0U₁
      have hadd := (h1.fun_add h2).deriv
      change deriv (fun r ↦ a₁₀ r • deriv witnessOffsetU (φU r) +
        a₁₁ r • deriv (deriv witnessOffsetU) (φU r)) 0 =
        (deriv a₁₀ 0 • deriv witnessOffsetU (φU 0) +
          (a₁₀ 0 * deriv φU 0) • deriv (deriv witnessOffsetU) (φU 0)) +
        (deriv a₁₁ 0 • deriv (deriv witnessOffsetU) (φU 0) +
          (a₁₁ 0 * deriv φU 0) • deriv (deriv (deriv witnessOffsetU)) (φU 0)) at hadd
      rwa [hφU0] at hadd
    have he2_const : ∀ r ∈ U₁, minkowskiInner (frenetE2 γU_unit r) (frenetE2 γU_unit r) = -1 := by
      intro r hr
      have hlt := (hδ₁_sub r hr).1
      have hsq : frenetK1 γU_unit r ^ 2 =
          -minkowskiInner (deriv (frenetE1 γU_unit) r) (deriv (frenetE1 γU_unit) r) := by
        rw [frenetK1_def, minkowskiNorm_def, sq_signedNorm, ← minkowskiInner_def, abs_of_neg hlt]
      rw [frenetE2_def, minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
        ← minkowskiInner_def]
      have hk := hk1_ne_U₁ r hr
      field_simp [hk]; linarith
    have horth2 : minkowskiInner (deriv (frenetE2 γU_unit) 0) (frenetE2 γU_unit 0) = 0 := by
      have hd := hasDerivAt_of_contDiffOn' Metric.isOpen_ball he2_cd_U₁ h0U₁
      have heq := (hasDerivAt_minkowskiInner hd hd).unique
        ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0U₁) he2_const))
      rw [minkowskiInner_comm (frenetE2 γU_unit 0) _] at heq; linarith
    have hv1_coeff_zero : a₁₀ 0 * deriv φU 0 + deriv a₁₁ 0 = 0 := by
      rw [hde2_0, he2_0, minkowskiInner_def, signedInner_add_left, signedInner_add_left,
        signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
        signedInner_smul_left, signedInner_smul_left, signedInner_smul_right,
        signedInner_smul_right, signedInner_smul_right,
        ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def,
        hv0_v1, hv1_sq, minkowskiInner_comm _ (deriv (deriv witnessOffsetU) 0), hv1_v2] at horth2
      have hc_ne : (frenetK1 γU_unit 0)⁻¹ * (ρ 0)⁻¹ ^ 2 ≠ 0 :=
        mul_ne_zero (inv_ne_zero hk1_ne0) (pow_ne_zero 2 (inv_ne_zero hρ_pos0.ne'))
      have hfac : ((a₁₀ 0 * deriv φU 0 + deriv a₁₁ 0) * ((frenetK1 γU_unit 0)⁻¹ * (ρ 0)⁻¹ ^ 2)) *
          (-(4 / 9 : ℝ)) = 0 := by linarith
      have hprod := (mul_eq_zero.mp hfac).resolve_right (by norm_num)
      exact (mul_eq_zero.mp hprod).resolve_right hc_ne
    let c₀ : ℝ := deriv a₁₀ 0 - frenetMu1 γU_unit 0 * frenetK1 γU_unit 0 * (ρ 0)⁻¹
    let c₂ : ℝ := a₁₁ 0 * deriv φU 0
    have hrem2_eq : frenetRem2 γU_unit 0 =
        c₀ • deriv witnessOffsetU 0 + c₂ • deriv (deriv (deriv witnessOffsetU)) 0 := by
      rw [frenetRem2_def, hde2_0, he1_0]
      ext i; simp only [c₀, c₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination deriv (deriv witnessOffsetU) 0 i * hv1_coeff_zero
    have hc₂_ne : c₂ ≠ 0 := by
      dsimp only [c₂, a₁₁]
      rw [hφU0, hdφU0.deriv]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hk1_ne0)
        (mul_ne_zero (inv_ne_zero hρ_pos0.ne') (inv_ne_zero hρ_pos0.ne')))
        (inv_ne_zero hρ_pos0.ne')
    rw [hrem2_eq, hv0, hv2, minkowskiInner_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero, neg_zero, zero_add]
    have hdet2 :
        (c₀ * (16 * Real.sqrt 3 / 45) + c₂ * (712 * Real.sqrt 3 / 675)) * (2 * Real.sqrt 3 / 45) -
        (c₀ * (2 * Real.sqrt 3 / 45) + c₂ * (224 * Real.sqrt 3 / 675)) * (16 * Real.sqrt 3 / 45) =
        -(16 / 75 : ℝ) * c₂ := by
      linear_combination -(16 / 225 : ℝ) * c₂ * hsq3
    set x := c₀ * (16 * Real.sqrt 3 / 45) + c₂ * (712 * Real.sqrt 3 / 675)
    set y := c₀ * (2 * Real.sqrt 3 / 45) + c₂ * (224 * Real.sqrt 3 / 675)
    have hnotboth : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨hx, hy⟩; rw [hx, hy, zero_mul, zero_mul, sub_zero] at hdet2
      exact hc₂_ne (by linarith)
    rcases eq_or_ne x 0 with hx | hx
    · nlinarith [sq_pos_of_ne_zero (fun hy ↦ hnotboth ⟨hx, hy⟩)]
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  have hstep3_ev : ∀ᶠ r in 𝓝 (0 : ℝ),
      0 < minkowskiInner (frenetRem2 γU_unit r) (frenetRem2 γU_unit r) :=
    ((contDiffOn_minkowskiInner'' hrem2_cd_U₁ hrem2_cd_U₁).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0U₁)).continuousAt.eventually (lt_mem_nhds hrem2_0_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hstep3_ev.and (Metric.isOpen_ball.mem_nhds h0U₁))
  let U₂ := Metric.ball (0 : ℝ) δ₂
  have h0U₂ : (0 : ℝ) ∈ U₂ := Metric.mem_ball_self hδ₂_pos
  have hU₂_sub_U₁ : U₂ ⊆ U₁ := fun r hr ↦ (hδ₂_sub r hr).2
  have hU₂_sub : U₂ ⊆ LStar₀ := hU₂_sub_U₁.trans hU₁_sub
  have hrem2_ne_U₂ : ∀ r ∈ U₂,
      minkowskiInner (frenetRem2 γU_unit r) (frenetRem2 γU_unit r) ≠ 0 :=
    fun r hr ↦ (hδ₂_sub r hr).1.ne'
  have hk3_0_ne : frenetK3 γU_unit 0 ≠ 0 := by
    have hdet' : Matrix.det ![deriv witnessOffsetU (φU 0),
        deriv (deriv witnessOffsetU) (φU 0),
        deriv (deriv (deriv witnessOffsetU)) (φU 0),
        deriv (deriv (deriv (deriv witnessOffsetU))) (φU 0)] ≠ 0 := by
      have hmat : ![deriv witnessOffsetU (φU 0), deriv (deriv witnessOffsetU) (φU 0),
          deriv (deriv (deriv witnessOffsetU)) (φU 0),
          deriv (deriv (deriv (deriv witnessOffsetU))) (φU 0)] =
          ![deriv witnessOffsetU 0, deriv (deriv witnessOffsetU) 0,
          deriv (deriv (deriv witnessOffsetU)) 0,
          deriv (deriv (deriv (deriv witnessOffsetU))) 0] := by
        ext i j; fin_cases i <;> simp [hφU0]
      rw [hmat, hdet_v]; norm_num
    exact frenetK3_ne_zero_of_scaled_reparam_det_ne_zero Metric.isOpen_ball Metric.isOpen_ball
      h0U₂ (hγU_unit_cd.mono hU₂_sub)
      ((hρ_cd.comp (hφU_cd.mono hU₂_sub) (fun r hr ↦ invFunOn_arcLengthMap_mem (hU₂_sub hr))).inv
        fun r hr ↦ (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hγU_sp
          (invFunOn_arcLengthMap_mem (hU₂_sub hr))).ne')
      (hφU_cd.mono hU₂_sub) (fun r hr ↦ invFunOn_arcLengthMap_mem (hU₂_sub hr))
      (contDiffOn_deriv' Metric.isOpen_ball hγU_cd)
      (fun r hr ↦ inv_ne_zero (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hγU_sp
        (invFunOn_arcLengthMap_mem (hU₂_sub hr))).ne')
      (fun r hr ↦ by
        rw [(hasDerivAt_invFunOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
          hu₀ hγU_cd hγU_sp (hU₂_sub hr)).deriv]
        exact inv_ne_zero (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hγU_sp
          (invFunOn_arcLengthMap_mem (hU₂_sub hr))).ne')
      (fun r hr ↦ by
        rw [frenetE1_def,
          (hasDerivAt_unitSpeedReparam Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
            hγU_cd hγU_sp (hU₂_sub hr)).deriv]
        rfl)
      (fun r hr ↦ hde1_ne_U₁ r (hU₂_sub_U₁ hr)) hrem2_ne_U₂ hdet'
  have hk2_cd_U₂ := contDiffOn_minkowskiNorm_of_ne_zero Metric.isOpen_ball
    (hrem2_cd_U₁.mono hU₂_sub_U₁) hrem2_ne_U₂
  have hk2_ne_U₂ : ∀ r ∈ U₂, frenetK2 γU_unit r ≠ 0 := fun r hr ↦
    ((signedNorm_pos_iff minkowski13Sign _).mpr (hrem2_ne_U₂ r hr)).ne'
  have he3_cd_U₂ := contDiffOn_smul_vec'' (hk2_cd_U₂.inv hk2_ne_U₂) (hrem2_cd_U₁.mono hU₂_sub_U₁)
  have heps4_cd_U₂ : ContDiffOn ℝ ∞ (frenetEps4 γU_unit) U₂ :=
    (contDiffOn_minkowskiInner'' (he2_cd_U₁.mono hU₂_sub_U₁) (he2_cd_U₁.mono hU₂_sub_U₁)).neg.mul
      (contDiffOn_minkowskiInner'' he3_cd_U₂ he3_cd_U₂)
  have he4_cd_U₂ : ContDiffOn ℝ ∞ (frenetE4 γU_unit) U₂ := by
    have he1_cd_U₂ := (contDiffOn_deriv' hLS₀_open hγU_unit_cd).mono hU₂_sub
    have ha := contDiffOn_pi.mp he1_cd_U₂
    have hb := contDiffOn_pi.mp (he2_cd_U₁.mono hU₂_sub_U₁)
    have hc := contDiffOn_pi.mp he3_cd_U₂
    have hd3 (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun r ↦
        frenetE1 γU_unit r i * (frenetE2 γU_unit r j * frenetE3 γU_unit r k -
          frenetE2 γU_unit r k * frenetE3 γU_unit r j) -
        frenetE1 γU_unit r j * (frenetE2 γU_unit r i * frenetE3 γU_unit r k -
          frenetE2 γU_unit r k * frenetE3 γU_unit r i) +
        frenetE1 γU_unit r k * (frenetE2 γU_unit r i * frenetE3 γU_unit r j -
          frenetE2 γU_unit r j * frenetE3 γU_unit r i)) U₂ :=
      ((((ha i).mul (((hb j).mul (hc k)).sub ((hb k).mul (hc j)))).sub
        ((ha j).mul (((hb i).mul (hc k)).sub ((hb k).mul (hc i))))).add
        ((ha k).mul (((hb i).mul (hc j)).sub ((hb j).mul (hc i)))))
    refine contDiffOn_smul_vec'' heps4_cd_U₂.neg (contDiffOn_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact (hd3 1 2 3).neg.congr fun _ _ ↦ by
        simp [lorentzCross4_def, signedCross4_apply_zero]; ring
    · exact (hd3 0 2 3).neg.congr fun _ _ ↦ by
        simp [lorentzCross4_def, signedCross4_apply_one]; ring
    · exact (hd3 0 1 3).congr fun _ _ ↦ by
        simp [lorentzCross4_def, signedCross4_apply_two]; ring
    · exact (hd3 0 1 2).neg.congr fun _ _ ↦ by
        simp [lorentzCross4_def, signedCross4_apply_three]; ring
  have hk3_cd_U₂ : ContDiffOn ℝ ∞ (frenetK3 γU_unit) U₂ :=
    heps4_cd_U₂.mul (contDiffOn_minkowskiInner''
      (contDiffOn_deriv' Metric.isOpen_ball he3_cd_U₂) he4_cd_U₂)
  have hk3_ev : ∀ᶠ r in 𝓝 (0 : ℝ), frenetK3 γU_unit r ≠ 0 :=
    (hk3_cd_U₂.contDiffAt (Metric.isOpen_ball.mem_nhds h0U₂)).continuousAt.eventually
      (isOpen_ne.mem_nhds hk3_0_ne)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hk3_ev.and (Metric.isOpen_ball.mem_nhds h0U₂))
  refine ⟨δ, hδ_pos, fun r hr ↦ hU₂_sub (hδ_sub r hr).2, fun r hr ↦ ?_⟩
  have hr2 := (hδ_sub r hr).2
  exact ⟨(hδ₁_sub r (hU₂_sub_U₁ hr2)).1, (hδ₂_sub r hr2).1, (hδ_sub r hr).1⟩

/-- **Non-constant curvature intended-domain witness for the converse mate theorem**:
there exists a Case 1 (`.timelikeFourth`) special spacelike Frenet curve `(c, e, k₁, k₂, k₃)` on
an open convex neighborhood `L` of `0` with **strictly non-constant** curvatures `k₁` and `k₂`
satisfying `k₁(s) = α(k₁(s)² + k₂(s)²)` (`α = 1`) such that the constant-offset curve
`mannheimOffsetCurve c e 1` is spacelike and its unit-speed reparametrization is a Case 3
(`.timelikeSecond`) special spacelike Frenet curve forming a generalized spacelike Mannheim mate
pair with `c`. -/
theorem witness_theorem32_nonconstant_curvatures :
    ∃ (L : Set ℝ) (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (α : ℝ),
      IsOpen L ∧ Convex ℝ L ∧ (0 : ℝ) ∈ L ∧ α ≠ 0 ∧
      IsSpecialSpacelikeFrenetCurveOn .timelikeFourth c e k₁ k₂ k₃ L ∧
      (∀ s ∈ L, k₁ s = -α * (muSign .timelikeFourth 0 * k₁ s ^ 2 +
        muSign .timelikeFourth 1 * k₂ s ^ 2)) ∧
      (∃ s₁ ∈ L, ∃ s₂ ∈ L, k₁ s₁ ≠ k₁ s₂) ∧
      (∃ s₁ ∈ L, ∃ s₂ ∈ L, k₂ s₁ ≠ k₂ s₂) ∧
      IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L ∧
      (let γ := mannheimOffsetCurve c e α
       let γUnit := unitSpeedReparam γ L 0
       let LStar := arcLengthMap γ 0 '' L
       IsSpecialSpacelikeFrenetCurveOn .timelikeSecond γUnit
         (frenetFrame γUnit) (frenetK1 γUnit) (frenetK2 γUnit) (frenetK3 γUnit) LStar ∧
       IsGeneralizedMannheimMateOn .timelikeFourth .timelikeSecond c e k₁ k₂ k₃ L
         γUnit (frenetFrame γUnit) (frenetK1 γUnit) (frenetK2 γUnit) (frenetK3 γUnit) LStar
         (arcLengthMap γ 0)) := by
  let B := Metric.ball (0 : ℝ) (1 / 2)
  let c₀ := parametricMannheimCurve 1 (fun x : ℝ ↦ 2 * x) (fun _ ↦ 2) 0
  let cUnit := unitSpeedReparam c₀ B 0
  let ψ := arcLengthMap c₀ 0
  let L₀ := ψ '' B
  let γ := mannheimOffsetCurve cUnit (frenetFrame cUnit) 1
  have hu₀ : (0 : ℝ) ∈ B := by simp [B, Metric.mem_ball]
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 2 * x) B := (contDiff_const.mul contDiff_id).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ)) B := contDiffOn_const
  have hc₀_cd := contDiffOn_parametricMannheimCurve 1 Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hg hh (fun t ht ↦ (linearParametric_domain_pos ht).1)
  have hc₀_sp := isSpacelikeCurveOn_parametricMannheimCurve Metric.isOpen_ball
    (convex_ball 0 (1 / 2)) hu₀ one_ne_zero hg hh (fun t ht ↦ (linearParametric_domain_pos ht).1)
  have hL₀_open := isOpen_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hc₀_cd hc₀_sp
  have hL₀_conv := convex_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2))
    hu₀ hc₀_cd
  have hF₀ := isSpecialSpacelikeFrenetCurveOn_linearParametric one_ne_zero
  have hrel₀ : ∀ s ∈ L₀, frenetK1 cUnit s =
      -(1 : ℝ) * (muSign .timelikeFourth 0 * frenetK1 cUnit s ^ 2 +
        muSign .timelikeFourth 1 * frenetK2 cUnit s ^ 2) := fun s hs ↦ by
    have h1 := (curvature_relation_parametricMannheimCurve_timelikeFourth
      Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ one_pos hg hh
      (fun t ht ↦ (linearParametric_domain_pos ht).1) hF₀).1 s hs
    simp only [muSign_timelikeFourth_zero, muSign_timelikeFourth_one]; linarith
  have hγ_sp : IsSpacelikeCurveOn γ L₀ := by
    rw [isSpacelikeCurveOn_mannheimOffsetCurve_iff hF₀ hrel₀]
    intro s hs; have h1 := hrel₀ s hs
    change 0 < 1 + muSign .timelikeFourth 0 * 1 * frenetK1 cUnit s
    simp only [muSign_timelikeFourth_zero, muSign_timelikeFourth_one] at h1 ⊢
    nlinarith [hF₀.k₁_pos hs, hF₀.k₂_pos hs]
  have hγ_cd : ContDiffOn ℝ ∞ γ L₀ := contDiffOn_mannheimOffsetCurve hF₀ 1
  have h0L₀ : (0 : ℝ) ∈ L₀ := ⟨0, hu₀, arcLengthMap_self c₀ 0⟩
  have hγ_comp : ∀ u ∈ B, γ (ψ u) = witnessOffsetU u := fun u hu ↦ by
    simp only [γ, mannheimOffsetCurve_apply, one_smul, frenetFrame_one, witnessOffsetU, cUnit, ψ,
      c₀, B]
    rw [unitSpeedReparam_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
      hc₀_cd hc₀_sp hu, witnessE2_eq_frenetE2 hu]
  have hψ_cd := contDiffOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hc₀_cd hc₀_sp
  have hγU_cd : ContDiffOn ℝ ∞ witnessOffsetU B :=
    (hγ_cd.comp hψ_cd (Set.mapsTo_image ψ B)).congr fun u hu ↦ (hγ_comp u hu).symm
  have hγU_sp : IsSpacelikeCurveOn witnessOffsetU B := fun u hu ↦ by
    have hdγ := hasDerivAt_of_contDiffOn' hL₀_open hγ_cd ⟨u, hu, rfl⟩
    have hdψ := hasDerivAt_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hc₀_cd hu
    have hev : witnessOffsetU =ᶠ[𝓝 u] γ ∘ ψ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun t ht ↦ (hγ_comp t ht).symm
    rw [hev.deriv_eq, (hdγ.scomp u hdψ).deriv, minkowskiInner_def, signedInner_smul_left,
      signedInner_smul_right, ← minkowskiInner_def]
    nlinarith [sq_pos_of_ne_zero (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc₀_sp hu).ne',
      hγ_sp (ψ u) ⟨u, hu, rfl⟩]
  have harc_eq : ∀ u ∈ B, arcLengthMap γ 0 (ψ u) = arcLengthMap witnessOffsetU 0 u := by
    intro u hu
    let diff : ℝ → ℝ := fun r ↦ arcLengthMap γ 0 (ψ r) - arcLengthMap witnessOffsetU 0 r
    have hd_eq : ∀ t ∈ B, HasDerivAt diff 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun r ↦ arcLengthMap γ 0 (ψ r))
          (minkowskiNorm (deriv γ (ψ t)) * minkowskiNorm (deriv c₀ t)) t :=
        (hasDerivAt_arcLengthMap hL₀_open hL₀_conv h0L₀ hγ_cd ⟨t, ht, rfl⟩).comp t
          (hasDerivAt_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hc₀_cd ht)
      have h2 := hasDerivAt_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hγU_cd ht
      have hdγ := hasDerivAt_of_contDiffOn' hL₀_open hγ_cd ⟨t, ht, rfl⟩
      have hdψ := hasDerivAt_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀ hc₀_cd ht
      have hev : witnessOffsetU =ᶠ[𝓝 t] γ ∘ ψ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun r hr ↦ (hγ_comp r hr).symm
      have hder : deriv witnessOffsetU t = minkowskiNorm (deriv c₀ t) • deriv γ (ψ t) := by
        rw [hev.deriv_eq, (hdγ.scomp t hdψ).deriv]
      have hnorm : minkowskiNorm (deriv witnessOffsetU t) =
          minkowskiNorm (deriv γ (ψ t)) * minkowskiNorm (deriv c₀ t) := by
        have hpos := minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc₀_sp ht
        rw [hder, minkowskiNorm_def, signedNorm_smul, abs_of_pos hpos, ← minkowskiNorm_def,
          mul_comm]
      convert h1.fun_sub h2 using 1; linarith
    have hcont : ContinuousOn diff B := fun t ht ↦ (hd_eq t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ diff (interior B) := fun t ht ↦
      (hd_eq t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn diff B :=
      monotoneOn_of_deriv_nonneg (convex_ball 0 (1 / 2)) hcont hdiff fun t ht ↦ by
        rw [(hd_eq t (interior_subset ht)).deriv]
    have hanti : AntitoneOn diff B :=
      antitoneOn_of_deriv_nonpos (convex_ball 0 (1 / 2)) hcont hdiff fun t ht ↦ by
        rw [(hd_eq t (interior_subset ht)).deriv]
    have hconst : diff u = diff 0 := by
      rcases le_total u 0 with hle | hle
      · exact le_antisymm (hmono hu hu₀ hle) (hanti hu hu₀ hle)
      · exact (le_antisymm (hmono hu₀ hu hle) (hanti hu₀ hu hle)).symm
    simp only [diff, ψ, arcLengthMap_self, sub_self] at hconst; linarith
  obtain ⟨δ, hδ_pos, _, hδ_prop⟩ := witnessOffsetU_frenet_near_zero hγU_cd hγU_sp
  let γU_unit := unitSpeedReparam witnessOffsetU B 0
  have hpre : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ B ∧ arcLengthMap witnessOffsetU 0 u ∈ Metric.ball 0 δ := by
    have hcont := ((contDiffOn_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
      hγU_cd hγU_sp).contDiffAt (Metric.isOpen_ball.mem_nhds hu₀)).continuousAt
    have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝 (arcLengthMap witnessOffsetU 0 0) := by
      rw [arcLengthMap_self]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hu₀) (hcont.eventually hmem)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp hpre
  let I₁ := Metric.ball (0 : ℝ) r₁
  have hI₁_sub : I₁ ⊆ B := fun u hu ↦ (hr₁_prop u hu).1
  have h0I₁ : (0 : ℝ) ∈ I₁ := Metric.mem_ball_self hr₁_pos
  let L₁ := ψ '' I₁
  have hL₁_sub : L₁ ⊆ L₀ := Set.image_mono hI₁_sub
  have hL₁_open := isOpen_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 r₁) h0I₁
    (hc₀_cd.mono hI₁_sub) (fun u hu ↦ hc₀_sp u (hI₁_sub hu))
  have hL₁_conv := convex_image_arcLengthMap Metric.isOpen_ball (convex_ball 0 r₁) h0I₁
    (hc₀_cd.mono hI₁_sub)
  have h0L₁ : (0 : ℝ) ∈ L₁ := ⟨0, h0I₁, arcLengthMap_self c₀ 0⟩
  let γUnit := unitSpeedReparam γ L₁ 0
  let LStar₁ := arcLengthMap γ 0 '' L₁
  have hLStar₁_eq : LStar₁ = arcLengthMap witnessOffsetU 0 '' I₁ := by
    ext r; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (harc_eq u (hI₁_sub hu)).symm⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨ψ u, ⟨u, hu, rfl⟩, harc_eq u (hI₁_sub hu)⟩
  have hLStar₁_open : IsOpen LStar₁ :=
    isOpen_image_arcLengthMap hL₁_open hL₁_conv h0L₁ (hγ_cd.mono hL₁_sub)
      (fun s hs ↦ hγ_sp s (hL₁_sub hs))
  have hγUnit_eq : ∀ r ∈ LStar₁, γUnit r = γU_unit r := by
    rintro r ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 := unitSpeedReparam_arcLengthMap hL₁_open hL₁_conv h0L₁ (hγ_cd.mono hL₁_sub)
      (fun s hs ↦ hγ_sp s (hL₁_sub hs)) ⟨u, hu, rfl⟩
    have h2 := unitSpeedReparam_arcLengthMap Metric.isOpen_ball (convex_ball 0 (1 / 2)) hu₀
      hγU_cd hγU_sp (hI₁_sub hu)
    change unitSpeedReparam γ L₁ 0 _ = unitSpeedReparam witnessOffsetU B 0 _
    rw [h1, harc_eq u (hI₁_sub hu), h2, hγ_comp u (hI₁_sub hu)]
  have he1_all : ∀ r ∈ LStar₁, frenetE1 γUnit r = frenetE1 γU_unit r := fun r hr ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hLStar₁_open.mem_nhds hr) hγUnit_eq)
  have hde1_all : ∀ r ∈ LStar₁, deriv (frenetE1 γUnit) r = deriv (frenetE1 γU_unit) r :=
    fun r hr ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hLStar₁_open.mem_nhds hr) he1_all)
  have hk1_all : ∀ r ∈ LStar₁, frenetK1 γUnit r = frenetK1 γU_unit r := fun r hr ↦ by
    rw [frenetK1_def, frenetK1_def, hde1_all r hr]
  have he2_all : ∀ r ∈ LStar₁, frenetE2 γUnit r = frenetE2 γU_unit r := fun r hr ↦ by
    rw [frenetE2_def, frenetE2_def, hk1_all r hr, hde1_all r hr]
  have hrem2_all : ∀ r ∈ LStar₁, frenetRem2 γUnit r = frenetRem2 γU_unit r := fun r hr ↦ by
    rw [frenetRem2_def, frenetRem2_def, frenetMu1_def, frenetMu1_def,
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hLStar₁_open.mem_nhds hr) he2_all),
      he2_all r hr, hk1_all r hr, he1_all r hr]
  have hk2_all : ∀ r ∈ LStar₁, frenetK2 γUnit r = frenetK2 γU_unit r := fun r hr ↦ by
    rw [frenetK2_def, frenetK2_def, hrem2_all r hr]
  have he3_all : ∀ r ∈ LStar₁, frenetE3 γUnit r = frenetE3 γU_unit r := fun r hr ↦ by
    rw [frenetE3_def, frenetE3_def, hk2_all r hr, hrem2_all r hr]
  have he4_all : ∀ r ∈ LStar₁, frenetE4 γUnit r = frenetE4 γU_unit r := fun r hr ↦ by
    rw [frenetE4_def, frenetE4_def, frenetEps4_def, frenetEps4_def,
      he1_all r hr, he2_all r hr, he3_all r hr]
  have hk3_all : ∀ r ∈ LStar₁, frenetK3 γUnit r = frenetK3 γU_unit r := fun r hr ↦ by
    rw [frenetK3_def, frenetK3_def, frenetEps4_def, frenetEps4_def,
      he2_all r hr, he3_all r hr, he4_all r hr,
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hLStar₁_open.mem_nhds hr) he3_all)]
  have hStar : IsSpecialSpacelikeFrenetCurveOn .timelikeSecond γUnit
      (frenetFrame γUnit) (frenetK1 γUnit) (frenetK2 γUnit) (frenetK3 γUnit) LStar₁ := by
    refine isSpecialSpacelikeFrenetCurveOn_frenetFrame hLStar₁_open
      (contDiffOn_unitSpeedReparam hL₁_open hL₁_conv h0L₁ (hγ_cd.mono hL₁_sub)
        (fun s hs ↦ hγ_sp s (hL₁_sub hs)))
      (isUnitSpeedSpacelikeOn_unitSpeedReparam hL₁_open hL₁_conv h0L₁ (hγ_cd.mono hL₁_sub)
        (fun s hs ↦ hγ_sp s (hL₁_sub hs))) ?_ ?_ ?_
    · intro r hr; rw [hde1_all r hr, frameSign_timelikeSecond, singleTimelikeSign_def]
      simp only [Fin.isValue, ↓reduceIte, neg_one_mul, neg_pos]
      rw [hLStar₁_eq] at hr; rcases hr with ⟨u, hu, rfl⟩
      exact (hδ_prop _ (hr₁_prop u hu).2).1
    · intro r hr; rw [hrem2_all r hr, frameSign_timelikeSecond, singleTimelikeSign_def]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
      rw [hLStar₁_eq] at hr; rcases hr with ⟨u, hu, rfl⟩
      exact (hδ_prop _ (hr₁_prop u hu).2).2.1
    · intro r hr; rw [hk3_all r hr]
      rw [hLStar₁_eq] at hr; rcases hr with ⟨u, hu, rfl⟩
      exact (hδ_prop _ (hr₁_prop u hu).2).2.2
  have hu₁ : r₁ / 2 ∈ I₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₁_pos)]; linarith
  obtain ⟨hk1_ne, hk2_ne⟩ :=
    frenetK1_k2_ne_zero_linearParametric (hI₁_sub hu₁) (half_pos hr₁_pos).ne'
  have hMate := isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve
    hL₁_open hL₁_conv h0L₁ (hF₀.mono hL₁_sub) (fun s hs ↦ hrel₀ s (hL₁_sub hs))
    (fun s hs ↦ hγ_sp s (hL₁_sub hs)) hStar
  exact ⟨L₁, cUnit, frenetFrame cUnit, frenetK1 cUnit, frenetK2 cUnit, frenetK3 cUnit, 1,
    hL₁_open, hL₁_conv, h0L₁, one_ne_zero, hF₀.mono hL₁_sub, fun s hs ↦ hrel₀ s (hL₁_sub hs),
    ⟨_, ⟨r₁ / 2, hu₁, rfl⟩, _, ⟨0, h0I₁, rfl⟩, hk1_ne⟩,
    ⟨_, ⟨r₁ / 2, hu₁, rfl⟩, _, ⟨0, h0I₁, rfl⟩, hk2_ne⟩,
    fun s hs ↦ hγ_sp s (hL₁_sub hs), hStar, hMate⟩

end NonConstantConverseWitness

end Papers.arxiv_1006_4470
