module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Bailey, "An asymptotic equivalence
   between two frame perturbation theorems", arXiv:1009.2045 (v1),
   https://arxiv.org/abs/1009.2045. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2045.SunZhouFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Equivalence Between Two Frame Perturbation Radii

This module formalizes Proposition 3 and Theorem 4 of Section 2 of B. A. Bailey, *"An asymptotic
equivalence between two frame perturbation theorems"* (`arXiv:1009.2045v1`), under standard Lean
axioms, establishing the asymptotic comparison between the explicit logarithmic perturbation radius
$\omega_d = \frac{1}{\pi d} \ln(1 + A / B)$ and the implicit Sun–Zhou root $x_d \in (0, 1 / 4]$
solving $D_d(x_d) = A / B$:

1. **Three asymptotic limits** (Proposition 3):
   - $\lim_{d \to \infty} d (A / B - D_d(\omega_d)) = \frac{A}{6 B} [\ln(1 + A / B)]^2$,
   - $\lim_{d \to \infty} \frac{1}{d} D_d'(\omega_d) = \pi (1 + A / B)$,
   - $\lim_{d \to \infty} \frac{1}{d} D_d'(x_d) = \pi (1 + A / B)$.
2. **Second-order asymptotic equivalence** (Theorem 4):
   $$\lim_{d \to \infty}
     \frac{x_d - \frac{1}{\pi d} \ln(1 + A / B)}
          {\frac{[\ln(1 + A / B)]^2}{6 \pi (1 + B / A) d^2}} = 1,$$
   together with the first-order ratio limit $\lim_{d \to \infty} x_d / \omega_d = 1$.

## Main declarations

* `Papers.arxiv_1009_2045.tendsto_mul_sub_sunZhouD_baileyRadius`,
  `Papers.arxiv_1009_2045.tendsto_div_deriv_sunZhouD_baileyRadius`,
  `Papers.arxiv_1009_2045.tendsto_div_deriv_sunZhouD_sunZhouRoot`,
  `Papers.arxiv_1009_2045.tendsto_div_deriv_sunZhouD_of_sunZhouD_eq`,
  `Papers.arxiv_1009_2045.baileyRadius_asymptotics`: asymptotic limits for $D_d(\omega_d)$,
  $D_d'(\omega_d)$, and $D_d'(x_d)$.
* `Papers.arxiv_1009_2045.eventually_baileyRadius_lt_sunZhouRoot`: strict ordering
  $\omega_d < x_d$ for all sufficiently large $d$.
* `Papers.arxiv_1009_2045.tendsto_asymptotic_sunZhouRoot`,
  `Papers.arxiv_1009_2045.tendsto_asymptotic_of_sunZhouD_eq`,
  `Papers.arxiv_1009_2045.tendsto_asymptotic_of_mem_Ioo_sunZhouD_eq`,
  `Papers.arxiv_1009_2045.tendsto_sunZhouRoot_div_baileyRadius_one`: second-order asymptotic
  expansion and first-order asymptotic equivalence of $x_d$ and $\omega_d$.

## Source correspondence

* `main.tex`:
  - Proposition 3 (`main.tex:259–266`): `tendsto_mul_sub_sunZhouD_baileyRadius`,
    `tendsto_div_deriv_sunZhouD_baileyRadius`, `tendsto_div_deriv_sunZhouD_sunZhouRoot`,
    `tendsto_div_deriv_sunZhouD_of_sunZhouD_eq`, `baileyRadius_asymptotics`.
  - Theorem 4 (`main.tex:199–202`): `tendsto_asymptotic_sunZhouRoot`,
    `tendsto_asymptotic_of_sunZhouD_eq`, `tendsto_asymptotic_of_mem_Ioo_sunZhouD_eq`,
    `tendsto_sunZhouRoot_div_baileyRadius_one`.

## Formalization notes

In Theorem 4 (`main.tex:200`), the root condition is written $0 < x_d < 1/4$, whereas for $d = 1$
and $A = B$ we have $D_1(1/4) = 1$ and $x_1 = 1/4$ (see `Papers/arxiv_1009_2045/README.md`).
Accordingly, `tendsto_asymptotic_sunZhouRoot` and `tendsto_asymptotic_of_sunZhouD_eq` use
`Set.Ioc 0 (1 / 4)` for all $0 < A \le B$, while `tendsto_asymptotic_of_mem_Ioo_sunZhouD_eq`
retains `Set.Ioo 0 (1 / 4)`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1009_2045

/-! ### Logarithmic Taylor asymptotics and derivative limits -/

private lemma cos_le_one_sub_sq_add_fourth {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let p : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hp_mono : MonotoneOn p (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [p]; fun_prop)
    · intro t _
      dsimp [p]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt p (Real.sin t - (t - t ^ 3 / 6)) t := by
        have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
          ring
        have ht4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
          convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1
          ring
        convert (((hasDerivAt_const t (1 : ℝ)).sub ht2).add ht4).sub (Real.hasDerivAt_cos t) using 1
        ring
      rw [hd.deriv]
      exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have h0 : p 0 ≤ p u := hp_mono Set.self_mem_Ici hu hu
  dsimp [p] at h0
  linarith [Real.cos_zero]

private lemma sin_le_sub_cube_add_fifth {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let p : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hp_mono : MonotoneOn p (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [p]; fun_prop)
    · intro t _
      dsimp [p]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt p (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
        have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1
          ring
        have ht5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
          convert (hasDerivAt_pow 5 t).div_const (120 : ℝ) using 1
          ring
        have hp_eq : p = fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s := rfl
        rw [hp_eq]
        convert (((hasDerivAt_id t).sub ht3).add ht5).sub (Real.hasDerivAt_sin t) using 1
        ext s; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      rw [hd.deriv]
      exact sub_nonneg.mpr (cos_le_one_sub_sq_add_fourth ht.le)
  have h0 : p 0 ≤ p u := hp_mono Set.self_mem_Ici hu hu
  dsimp [p] at h0
  linarith [Real.sin_zero]

private lemma log_one_add_bounds_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let q₁ : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)
  have hq₁_mono : MonotoneOn q₁ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine Real.continuousOn_log.comp (by fun_prop) fun s hs ↦ ?_
      simp only [Set.mem_Ici] at hs
      exact (by linarith : (1 + s : ℝ) ≠ 0)
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := hs
      have hlog : DifferentiableAt ℝ (fun u ↦ Real.log (1 + u)) s :=
        (differentiableAt_id.const_add 1).log (by simp; linarith)
      exact (hlog.sub (by fun_prop)).differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs1 : 0 < 1 + s := by linarith [show (0 : ℝ) < s from hs]
      have hd_log : HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hs1.ne'
      have hd_poly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1
          ring
        convert (hasDerivAt_id s).sub hsq using 1
        ext u; simp only [Pi.sub_apply, id_eq]
      have hd : HasDerivAt q₁ (s ^ 2 / (1 + s)) s := by
        convert hd_log.sub hd_poly using 1
        field_simp [hs1.ne']
        ring
      rw [hd.deriv]
      exact div_nonneg (sq_nonneg s) hs1.le
  let q₂ : ℝ → ℝ := fun s ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)
  have hq₂_mono : MonotoneOn q₂ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub (by fun_prop) ?_
      refine Real.continuousOn_log.comp (by fun_prop) fun s hs ↦ ?_
      simp only [Set.mem_Ici] at hs
      exact (by linarith : (1 + s : ℝ) ≠ 0)
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := hs
      have hlog : DifferentiableAt ℝ (fun u ↦ Real.log (1 + u)) s :=
        (differentiableAt_id.const_add 1).log (by simp; linarith)
      exact ((by fun_prop : DifferentiableAt ℝ (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) s).sub
        hlog).differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs1 : 0 < 1 + s := by linarith [show (0 : ℝ) < s from hs]
      have hd_log : HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hs1.ne'
      have hd_poly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3) (1 - s + s ^ 2) s := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1
          ring
        have hcu : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1
          ring
        convert ((hasDerivAt_id s).sub hsq).add hcu using 1
        ext u; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      have hd : HasDerivAt q₂ (s ^ 3 / (1 + s)) s := by
        convert hd_poly.sub hd_log using 1
        field_simp [hs1.ne']
        ring
      rw [hd.deriv]
      exact div_nonneg (pow_nonneg hs.le 3) hs1.le
  have h1 : q₁ 0 ≤ q₁ t := hq₁_mono Set.self_mem_Ici ht ht
  have h2 : q₂ 0 ≤ q₂ t := hq₂_mono Set.self_mem_Ici ht ht
  dsimp [q₁, q₂] at h1 h2
  simp only [add_zero, Real.log_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma sub_sq_le_log_one_add {t : ℝ} (ht₀ : -1 / 2 ≤ t) (ht₁ : t ≤ 0) :
    t - t ^ 2 ≤ Real.log (1 + t) := by
  let q : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2)
  have hq_anti : AntitoneOn q (Set.Icc (-1 / 2) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine Real.continuousOn_log.comp (by fun_prop) fun s hs ↦ ?_
      exact (by linarith [hs.1] : (1 + s : ℝ) ≠ 0)
    · intro s hs
      rw [interior_Icc] at hs
      have hlog : DifferentiableAt ℝ (fun u ↦ Real.log (1 + u)) s :=
        (differentiableAt_id.const_add 1).log (by simp; linarith [hs.1])
      exact (hlog.sub (by fun_prop)).differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hd_log : HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).log hs1.ne'
      have hd_poly : HasDerivAt (fun u : ℝ ↦ u - u ^ 2) (1 - 2 * s) s := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
          convert hasDerivAt_pow 2 s using 1
          ring
        convert (hasDerivAt_id s).sub hsq using 1
        ext u; simp only [Pi.sub_apply, id_eq]
      have hd : HasDerivAt q (s * (1 + 2 * s) / (1 + s)) s := by
        convert hd_log.sub hd_poly using 1
        field_simp [hs1.ne']
        ring
      rw [hd.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hs1.le
      exact mul_nonpos_of_nonpos_of_nonneg hs.2.le (by linarith [hs.1])
  have h0 : q 0 ≤ q t := hq_anti ⟨ht₀, ht₁⟩ ⟨by norm_num, le_rfl⟩ ht₁
  dsimp [q] at h0
  simp only [add_zero, Real.log_one] at h0
  linarith

private lemma tendsto_log_sunZhouF_sub_div_sq :
    Filter.Tendsto (fun u ↦ (Real.log (sunZhouF u) - u) / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
  have h_lower : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 - 3 / 2 * u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 - 3 / 2 * u) (nhds 0)
        (nhds (-1 / 6 - 3 / 2 * (0 : ℝ))) := (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have h_upper : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 + 8 / 3 * u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 + 8 / 3 * u) (nhds 0)
        (nhds (-1 / 6 + 8 / 3 * (0 : ℝ))) := (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 :=
      cos_le_one_sub_sq_add_fourth hu0.le
    have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
    have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu0.le
    have hsin_ub : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := sin_le_sub_cube_add_fifth hu0.le
    have hsinc_lb : 1 - u ^ 2 / 6 ≤ Real.sinc u := by
      rw [Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0]
      linarith
    have hsinc_ub : Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
      rw [Real.sinc_of_ne_zero hu0.ne', div_le_iff₀ hu0]
      linarith
    let t := sunZhouF u - 1
    have ht_eq : sunZhouF u = 1 + t := by ring
    have ht_def : t = -Real.cos u + Real.sin u + Real.sinc u := by
      dsimp [t]
      rw [sunZhouF_def]
      ring
    have hu4_le : u ^ 4 ≤ u ^ 3 := by nlinarith [sq_nonneg u]
    have hu5_le : u ^ 5 ≤ u ^ 3 := by nlinarith [sq_nonneg u, hu4_le]
    have ht_lb : u + u ^ 2 / 3 - u ^ 3 ≤ t := by linarith
    have ht_ge_u : u ≤ t := by
      have : u + u ^ 2 / 3 - 5 / 24 * u ^ 3 ≤ t := by linarith
      nlinarith [sq_pos_of_pos hu0]
    have ht_ub : t ≤ u + u ^ 2 / 3 := by linarith
    have ht_sq_ub : t ^ 2 ≤ u ^ 2 + u ^ 3 := by
      have hsq : t ^ 2 ≤ (u + u ^ 2 / 3) ^ 2 :=
        pow_le_pow_left₀ (hu0.le.trans ht_ge_u) ht_ub 2
      nlinarith [hu4_le]
    have hlog := (log_one_add_bounds_nonneg (hu0.le.trans ht_ge_u)).1
    rw [ht_eq, le_div_iff₀ (sq_pos_of_pos hu0)]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 :=
      cos_le_one_sub_sq_add_fourth hu0.le
    have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
    have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu0.le
    have hsin_ub : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := sin_le_sub_cube_add_fifth hu0.le
    have hsinc_lb : 1 - u ^ 2 / 6 ≤ Real.sinc u := by
      rw [Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0]
      linarith
    have hsinc_ub : Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
      rw [Real.sinc_of_ne_zero hu0.ne', div_le_iff₀ hu0]
      linarith
    let t := sunZhouF u - 1
    have ht_eq : sunZhouF u = 1 + t := by ring
    have ht_def : t = -Real.cos u + Real.sin u + Real.sinc u := by
      dsimp [t]
      rw [sunZhouF_def]
      ring
    have hu4_le : u ^ 4 ≤ u ^ 3 := by nlinarith [sq_nonneg u]
    have hu5_le : u ^ 5 ≤ u ^ 3 := by nlinarith [sq_nonneg u, hu4_le]
    have ht_ge_u : u ≤ t := by
      have : u + u ^ 2 / 3 - 5 / 24 * u ^ 3 ≤ t := by linarith
      nlinarith [sq_pos_of_pos hu0]
    have ht_ub : t ≤ u + u ^ 2 / 3 := by linarith
    have ht_le_2u : t ≤ 2 * u := by nlinarith
    have ht_sq_lb : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu0.le ht_ge_u 2
    have ht_cube_ub : t ^ 3 ≤ 8 * u ^ 3 := by
      calc
        t ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (hu0.le.trans ht_ge_u) ht_le_2u 3
        _ = 8 * u ^ 3 := by ring
    have hlog := (log_one_add_bounds_nonneg (hu0.le.trans ht_ge_u)).2
    rw [ht_eq, div_le_iff₀ (sq_pos_of_pos hu0)]
    linarith

private lemma tendsto_log_sunZhouG_div_sq :
    Filter.Tendsto (fun u ↦ Real.log (sunZhouG u) / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
  have h_lower : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 - u ^ 2 / 36)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 - u ^ 2 / 36) (nhds 0)
        (nhds (-1 / 6 - (0 : ℝ) ^ 2 / 36)) := (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have h_upper : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 + u ^ 2 / 120)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 6)) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ -1 / 6 + u ^ 2 / 120) (nhds 0)
        (nhds (-1 / 6 + (0 : ℝ) ^ 2 / 120)) := (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu0.le
    have hsinc_lb : 1 - u ^ 2 / 6 ≤ sunZhouG u := by
      rw [sunZhouG_def, Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0]
      linarith
    have hsinc_ub : sunZhouG u ≤ 1 := Real.sinc_le_one u
    let t := sunZhouG u - 1
    have ht_eq : sunZhouG u = 1 + t := by ring
    have ht_lb : -u ^ 2 / 6 ≤ t := by dsimp [t]; linarith
    have ht_ub : t ≤ 0 := by dsimp [t]; linarith
    have ht_half : -1 / 2 ≤ t := by nlinarith [hu0, hu1]
    have ht_sq : t ^ 2 ≤ u ^ 4 / 36 := by nlinarith
    have hlog := sub_sq_le_log_one_add ht_half ht_ub
    rw [ht_eq, le_div_iff₀ (sq_pos_of_pos hu0)]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    have hu0 : 0 < u := hu.1
    have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := Real.sin_ge_sub_cube hu0.le
    have hsin_ub : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := sin_le_sub_cube_add_fifth hu0.le
    have hsinc_pos : 0 < sunZhouG u := by
      have : 1 - u ^ 2 / 6 ≤ sunZhouG u := by
        rw [sunZhouG_def, Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0]
        linarith
      nlinarith [hu.2]
    have hsinc_ub : sunZhouG u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
      rw [sunZhouG_def, Real.sinc_of_ne_zero hu0.ne', div_le_iff₀ hu0]
      linarith
    have hlog : Real.log (sunZhouG u) ≤ sunZhouG u - 1 := Real.log_le_sub_one_of_pos hsinc_pos
    rw [div_le_iff₀ (sq_pos_of_pos hu0)]
    linarith

private lemma tendsto_deriv_sunZhouG_nhdsGT :
    Filter.Tendsto (deriv sunZhouG) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_lower : Filter.Tendsto (fun u : ℝ ↦ -u / 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ -u / 3) (nhds 0) (nhds (-(0 : ℝ) / 3)) :=
      (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact neg_div_three_le_deriv_sunZhouG hu
  · filter_upwards [Ioo_mem_nhdsGT (by positivity [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)] with u hu
    exact (deriv_sunZhouG_neg hu).le

private lemma tendsto_deriv_sunZhouF_nhdsGT :
    Filter.Tendsto (deriv sunZhouF) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have htrig : Filter.Tendsto (fun u : ℝ ↦ Real.sin u + Real.cos u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ Real.sin u + Real.cos u) (nhds 0)
        (nhds (Real.sin 0 + Real.cos 0)) := (by fun_prop : Continuous _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hsum : Filter.Tendsto (fun u : ℝ ↦ Real.sin u + Real.cos u + deriv sunZhouG u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using htrig.add tendsto_deriv_sunZhouG_nhdsGT
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [(hasDerivAt_sunZhouF hu.ne').deriv, (hasDerivAt_sunZhouG hu.ne').deriv]

private lemma tendsto_pi_mul_baileyRadius_nhdsGT {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ Real.pi * baileyRadius d A B)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  have hB : 0 < B := hA.trans_le hAB
  have hc : 1 < 1 + A / B := by linarith [div_pos hA hB]
  have hlog : 0 < Real.log (1 + A / B) := Real.log_pos hc
  have h0 : Filter.Tendsto (fun d : ℕ ↦ Real.pi * baileyRadius d A B)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun d : ℕ ↦ Real.log (1 + A / B) * ((d : ℝ)⁻¹))
        Filter.atTop (nhds (Real.log (1 + A / B) * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [baileyRadius_def]
    field_simp [Real.pi_ne_zero, hd0]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Set.mem_Ioi, baileyRadius_def]
  positivity [Real.pi_pos]

private lemma tendsto_sunZhouF_pow_baileyRadius_sub {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ) * ((1 + A / B) - sunZhouF (Real.pi * baileyRadius d A B) ^ d))
      Filter.atTop
      (nhds (((1 + A / B) / 6) * (Real.log (1 + A / B)) ^ 2)) := by
  let c := 1 + A / B
  have hB : 0 < B := hA.trans_le hAB
  have hc_gt : 1 < c := by dsimp [c]; linarith [div_pos hA hB]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  let u : ℕ → ℝ := fun d ↦ Real.pi * baileyRadius d A B
  have hu_gt : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_pi_mul_baileyRadius_nhdsGT hA hAB
  let α : ℕ → ℝ := fun d ↦ (d : ℝ) * Real.log (sunZhouF (u d)) - Real.log c
  have hdα : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) * α d) Filter.atTop
      (nhds (-(Real.log c) ^ 2 / 6)) := by
    have hcomp := tendsto_log_sunZhouF_sub_div_sq.comp hu_gt
    have hmul := hcomp.const_mul ((Real.log c) ^ 2)
    have hlim_eq : (Real.log c) ^ 2 * (-1 / 6) = -(Real.log c) ^ 2 / 6 := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hud : u d = Real.log c / (d : ℝ) := by
      dsimp [u, c]
      rw [baileyRadius_def]
      field_simp [Real.pi_ne_zero, hd0]
    have hlog_ne : Real.log c ≠ 0 := (Real.log_pos hc_gt).ne'
    dsimp [α, Function.comp]
    rw [hud]
    field_simp [hd0, hlog_ne]
  have hα_zero : Filter.Tendsto α Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ) * α d) * ((d : ℝ)⁻¹))
        Filter.atTop (nhds (-(Real.log c) ^ 2 / 6 * 0)) :=
      hdα.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd0]
  have hdslope : Filter.Tendsto (fun d : ℕ ↦ dslope Real.exp 0 (α d)) Filter.atTop (nhds 1) := by
    have hcont : ContinuousAt (dslope Real.exp 0) 0 :=
      continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have hval : dslope Real.exp 0 0 = 1 := by
      rw [dslope_same, Real.deriv_exp, Real.exp_zero]
    rw [← hval]
    exact hcont.tendsto.comp hα_zero
  have hprod : Filter.Tendsto (fun d : ℕ ↦ -c * ((d : ℝ) * α d) * dslope Real.exp 0 (α d))
      Filter.atTop (nhds ((c / 6) * (Real.log c) ^ 2)) := by
    have h1 := (hdα.const_mul (-c)).mul hdslope
    convert h1 using 2
    ring
  refine hprod.congr' ?_
  have hu_lt : ∀ᶠ d : ℕ in Filter.atTop, u d ∈ Set.Ioo 0 (Real.pi / 4) :=
    hu_gt.eventually (Ioo_mem_nhdsGT (by positivity [Real.pi_pos]))
  filter_upwards [eventually_ge_atTop 1, hu_lt] with d _hd hu_mem
  have hf_pos : 0 < sunZhouF (u d) := zero_lt_one.trans (one_lt_sunZhouF_of_mem_Ioo hu_mem)
  have hexp_f : sunZhouF (u d) ^ d = c * Real.exp (α d) := by
    have h1 : sunZhouF (u d) ^ d = Real.exp ((d : ℝ) * Real.log (sunZhouF (u d))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hf_pos, mul_comm]
    have h2 : (d : ℝ) * Real.log (sunZhouF (u d)) = Real.log c + α d := by
      dsimp [α]
      ring
    rw [h1, h2, Real.exp_add, Real.exp_log hc_pos]
  have hsl : Real.exp (α d) - 1 = α d * dslope Real.exp 0 (α d) := by
    have h := sub_smul_dslope Real.exp 0 (α d)
    simpa [smul_eq_mul] using h.symm
  rw [hexp_f]
  calc
    -c * ((d : ℝ) * α d) * dslope Real.exp 0 (α d) =
        -(d : ℝ) * c * (α d * dslope Real.exp 0 (α d)) := by ring
    _ = -(d : ℝ) * c * (Real.exp (α d) - 1) := by rw [← hsl]
    _ = (d : ℝ) * (c - c * Real.exp (α d)) := by ring

private lemma tendsto_sunZhouG_pow_baileyRadius_sub {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ) * (1 - sunZhouG (Real.pi * baileyRadius d A B) ^ d))
      Filter.atTop
      (nhds ((1 / 6) * (Real.log (1 + A / B)) ^ 2)) := by
  let c := 1 + A / B
  have hB : 0 < B := hA.trans_le hAB
  have hc_gt : 1 < c := by dsimp [c]; linarith [div_pos hA hB]
  let u : ℕ → ℝ := fun d ↦ Real.pi * baileyRadius d A B
  have hu_gt : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_pi_mul_baileyRadius_nhdsGT hA hAB
  let β : ℕ → ℝ := fun d ↦ (d : ℝ) * Real.log (sunZhouG (u d))
  have hdβ : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) * β d) Filter.atTop
      (nhds (-(Real.log c) ^ 2 / 6)) := by
    have hcomp := tendsto_log_sunZhouG_div_sq.comp hu_gt
    have hmul := hcomp.const_mul ((Real.log c) ^ 2)
    have hlim_eq : (Real.log c) ^ 2 * (-1 / 6) = -(Real.log c) ^ 2 / 6 := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hud : u d = Real.log c / (d : ℝ) := by
      dsimp [u, c]
      rw [baileyRadius_def]
      field_simp [Real.pi_ne_zero, hd0]
    have hlog_ne : Real.log c ≠ 0 := (Real.log_pos hc_gt).ne'
    dsimp [β, Function.comp]
    rw [hud]
    field_simp [hd0, hlog_ne]
  have hβ_zero : Filter.Tendsto β Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ) * β d) * ((d : ℝ)⁻¹))
        Filter.atTop (nhds (-(Real.log c) ^ 2 / 6 * 0)) :=
      hdβ.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd0]
  have hdslope : Filter.Tendsto (fun d : ℕ ↦ dslope Real.exp 0 (β d)) Filter.atTop (nhds 1) := by
    have hcont : ContinuousAt (dslope Real.exp 0) 0 :=
      continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have hval : dslope Real.exp 0 0 = 1 := by
      rw [dslope_same, Real.deriv_exp, Real.exp_zero]
    rw [← hval]
    exact hcont.tendsto.comp hβ_zero
  have hprod : Filter.Tendsto (fun d : ℕ ↦ -((d : ℝ) * β d) * dslope Real.exp 0 (β d))
      Filter.atTop (nhds ((1 / 6) * (Real.log c) ^ 2)) := by
    have h1 := hdβ.neg.mul hdslope
    convert h1 using 2
    ring
  refine hprod.congr' ?_
  have hu_lt : ∀ᶠ d : ℕ in Filter.atTop, u d ∈ Set.Ioo 0 (Real.pi / 4) :=
    hu_gt.eventually (Ioo_mem_nhdsGT (by positivity [Real.pi_pos]))
  filter_upwards [hu_lt] with d hu_mem
  have hg_pos : 0 < sunZhouG (u d) := (sunZhouG_pos_lt_one_of_mem_Ioo hu_mem).1
  have hexp_g : sunZhouG (u d) ^ d = Real.exp (β d) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos, mul_comm]
  have hsl : Real.exp (β d) - 1 = β d * dslope Real.exp 0 (β d) := by
    have h := sub_smul_dslope Real.exp 0 (β d)
    simpa [smul_eq_mul] using h.symm
  rw [hexp_g]
  calc
    -((d : ℝ) * β d) * dslope Real.exp 0 (β d) =
        -(d : ℝ) * (β d * dslope Real.exp 0 (β d)) := by ring
    _ = -(d : ℝ) * (Real.exp (β d) - 1) := by rw [← hsl]
    _ = (d : ℝ) * (1 - Real.exp (β d)) := by ring

/-- First asymptotic limit for $\omega_d$:
$\lim_{d \to \infty} d \left(\frac{A}{B} - D_d(\omega_d)\right)
  = \frac{A}{6 B} [\ln(1 + A / B)]^2$. -/
theorem tendsto_mul_sub_sunZhouD_baileyRadius {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B)))
      Filter.atTop (nhds ((A / (6 * B)) * (Real.log (1 + A / B)) ^ 2)) := by
  have hsub := (tendsto_sunZhouF_pow_baileyRadius_sub hA hAB).sub
    (tendsto_sunZhouG_pow_baileyRadius_sub hA hAB)
  have hlim :
      ((1 + A / B) / 6) * (Real.log (1 + A / B)) ^ 2 -
        (1 / 6) * (Real.log (1 + A / B)) ^ 2 =
      (A / (6 * B)) * (Real.log (1 + A / B)) ^ 2 := by
    have hB : B ≠ 0 := (hA.trans_le hAB).ne'
    field_simp [hB]
    ring
  rw [hlim] at hsub
  refine hsub.congr fun d ↦ ?_
  rw [sunZhouD_eq_sunZhouF_sub_sunZhouG]
  ring

private lemma tendsto_sunZhouF_pow_baileyRadius {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ sunZhouF (Real.pi * baileyRadius d A B) ^ d)
      Filter.atTop (nhds (1 + A / B)) := by
  have hdiff : Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) * ((1 + A / B) - sunZhouF (Real.pi * baileyRadius d A B) ^ d)) *
        ((d : ℝ)⁻¹))
      Filter.atTop (nhds (((1 + A / B) / 6) * (Real.log (1 + A / B)) ^ 2 * 0)) :=
    (tendsto_sunZhouF_pow_baileyRadius_sub hA hAB).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hdiff
  have hsub : Filter.Tendsto
      (fun d : ℕ ↦ (1 + A / B) -
        ((d : ℝ) * ((1 + A / B) - sunZhouF (Real.pi * baileyRadius d A B) ^ d)) * ((d : ℝ)⁻¹))
      Filter.atTop (nhds ((1 + A / B) - 0)) :=
    tendsto_const_nhds.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd0]
  ring

private lemma tendsto_sunZhouG_pow_baileyRadius {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ sunZhouG (Real.pi * baileyRadius d A B) ^ d)
      Filter.atTop (nhds 1) := by
  have hdiff : Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) * (1 - sunZhouG (Real.pi * baileyRadius d A B) ^ d)) * ((d : ℝ)⁻¹))
      Filter.atTop (nhds ((1 / 6) * (Real.log (1 + A / B)) ^ 2 * 0)) :=
    (tendsto_sunZhouG_pow_baileyRadius_sub hA hAB).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hdiff
  have hsub : Filter.Tendsto
      (fun d : ℕ ↦ 1 - ((d : ℝ) * (1 - sunZhouG (Real.pi * baileyRadius d A B) ^ d)) *
        ((d : ℝ)⁻¹))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd0]
  ring

/-- Second asymptotic limit for $\omega_d$:
$\lim_{d \to \infty} \frac{1}{d} D_d'(\omega_d) = \pi (1 + A / B)$. -/
theorem tendsto_div_deriv_sunZhouD_baileyRadius {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ (1 / (d : ℝ)) * deriv (sunZhouD d) (baileyRadius d A B))
      Filter.atTop (nhds (Real.pi * (1 + A / B))) := by
  let u : ℕ → ℝ := fun d ↦ Real.pi * baileyRadius d A B
  have hu_gt : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_pi_mul_baileyRadius_nhdsGT hA hAB
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) :=
    hu_gt.mono_right nhdsWithin_le_nhds
  have hf_val : Filter.Tendsto (fun d : ℕ ↦ sunZhouF (u d)) Filter.atTop (nhds 1) := by
    rw [← sunZhouF_zero]
    exact (continuous_sunZhouF.tendsto 0).comp hu_zero
  have hg_val : Filter.Tendsto (fun d : ℕ ↦ sunZhouG (u d)) Filter.atTop (nhds 1) := by
    rw [← sunZhouG_zero]
    exact (continuous_sunZhouG.tendsto 0).comp hu_zero
  have hf_pow1 : Filter.Tendsto (fun d : ℕ ↦ sunZhouF (u d) ^ d / sunZhouF (u d))
      Filter.atTop (nhds ((1 + A / B) / 1)) :=
    (tendsto_sunZhouF_pow_baileyRadius hA hAB).div hf_val one_ne_zero
  have hg_pow1 : Filter.Tendsto (fun d : ℕ ↦ sunZhouG (u d) ^ d / sunZhouG (u d))
      Filter.atTop (nhds (1 / 1)) :=
    (tendsto_sunZhouG_pow_baileyRadius hA hAB).div hg_val one_ne_zero
  have hf'_lim : Filter.Tendsto (fun d : ℕ ↦ deriv sunZhouF (u d)) Filter.atTop (nhds 1) :=
    tendsto_deriv_sunZhouF_nhdsGT.comp hu_gt
  have hg'_lim : Filter.Tendsto (fun d : ℕ ↦ deriv sunZhouG (u d)) Filter.atTop (nhds 0) :=
    tendsto_deriv_sunZhouG_nhdsGT.comp hu_gt
  have hmain : Filter.Tendsto
      (fun d : ℕ ↦ Real.pi *
        ((sunZhouF (u d) ^ d / sunZhouF (u d)) * deriv sunZhouF (u d) -
          (sunZhouG (u d) ^ d / sunZhouG (u d)) * deriv sunZhouG (u d)))
      Filter.atTop (nhds (Real.pi * (1 + A / B))) := by
    have h1 := ((hf_pow1.mul hf'_lim).sub (hg_pow1.mul hg'_lim)).const_mul Real.pi
    convert h1 using 2
    ring
  refine hmain.congr' ?_
  have hu_mem : ∀ᶠ d : ℕ in Filter.atTop, u d ∈ Set.Ioo 0 (Real.pi / 4) :=
    hu_gt.eventually (Ioo_mem_nhdsGT (by positivity [Real.pi_pos]))
  filter_upwards [eventually_ge_atTop 1, hu_mem] with d hd hu_d
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_ne : baileyRadius d A B ≠ 0 := by
    intro h0
    have : u d = 0 := by dsimp [u]; rw [h0, mul_zero]
    exact hu_d.1.ne' this
  have hf_ne : sunZhouF (u d) ≠ 0 := (zero_lt_one.trans (one_lt_sunZhouF_of_mem_Ioo hu_d)).ne'
  have hg_ne : sunZhouG (u d) ≠ 0 := (sunZhouG_pos_lt_one_of_mem_Ioo hu_d).1.ne'
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_add_of_le' hd
  rw [(hasDerivAt_sunZhouD (k + 1) hω_ne).deriv]
  change Real.pi *
      ((sunZhouF (u (k + 1)) ^ (k + 1) / sunZhouF (u (k + 1))) * deriv sunZhouF (u (k + 1)) -
        (sunZhouG (u (k + 1)) ^ (k + 1) / sunZhouG (u (k + 1))) * deriv sunZhouG (u (k + 1))) =
    (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * Real.pi *
      (sunZhouF (u (k + 1)) ^ (k + 1 - 1) * deriv sunZhouF (u (k + 1)) -
        sunZhouG (u (k + 1)) ^ (k + 1 - 1) * deriv sunZhouG (u (k + 1))))
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [hd0, hf_ne, hg_ne]

private lemma eventually_baileyRadius_lt_of_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ᶠ d in Filter.atTop, x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    ∀ᶠ d in Filter.atTop,
      baileyRadius d A B ∈ Set.Ioo 0 (1 / 4) ∧
        x d ∈ Set.Ioo 0 (1 / 4) ∧
        baileyRadius d A B < x d := by
  have hB : 0 < B := hA.trans_le hAB
  have hc : 1 < 1 + A / B := by linarith [div_pos hA hB]
  have hlog : 0 < Real.log (1 + A / B) := Real.log_pos hc
  have hlim_pos : 0 < (A / (6 * B)) * (Real.log (1 + A / B)) ^ 2 := by positivity
  have hev_diff : ∀ᶠ d : ℕ in Filter.atTop,
      0 < (d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B)) :=
    (tendsto_mul_sub_sunZhouD_baileyRadius hA hAB).eventually (eventually_gt_nhds hlim_pos)
  have hu_gt := tendsto_pi_mul_baileyRadius_nhdsGT hA hAB
  have hev_ω : ∀ᶠ d : ℕ in Filter.atTop,
      Real.pi * baileyRadius d A B ∈ Set.Ioo 0 (Real.pi / 4) :=
    hu_gt.eventually (Ioo_mem_nhdsGT (by positivity [Real.pi_pos]))
  have hx_lt : ∀ᶠ d : ℕ in Filter.atTop, x d < 1 / 4 :=
    (tendsto_zero_of_sunZhouD_eq hA hAB hx).eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 1, hx, hev_diff, hev_ω, hx_lt] with d hd hxd hdiff hω hxd_lt
  have hω_Ioo : baileyRadius d A B ∈ Set.Ioo 0 (1 / 4) :=
    ⟨pos_of_mul_pos_right hω.1 Real.pi_pos.le, by nlinarith [Real.pi_pos, hω.2]⟩
  have hxd_Ioo : x d ∈ Set.Ioo 0 (1 / 4) := ⟨hxd.1.1, hxd_lt⟩
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hD_lt : sunZhouD d (baileyRadius d A B) < sunZhouD d (x d) := by
    have : 0 < A / B - sunZhouD d (baileyRadius d A B) :=
      pos_of_mul_pos_right hdiff hd_pos.le
    linarith [hxd.2]
  have hω_lt_x : baileyRadius d A B < x d := by
    by_contra! hge
    have hle := (strictMonoOn_sunZhouD hd).monotoneOn ⟨hxd_Ioo.1.le, hxd_Ioo.2.le⟩
      ⟨hω_Ioo.1.le, hω_Ioo.2.le⟩ hge
    linarith
  exact ⟨hω_Ioo, hxd_Ioo, hω_lt_x⟩

/-- For all sufficiently large $d$, the explicit radius $\omega_d$ is strictly smaller than the
Sun–Zhou root $x_d$. -/
theorem eventually_baileyRadius_lt_sunZhouRoot {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∀ᶠ d in Filter.atTop, baileyRadius d A B < sunZhouRoot d (A / B) := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  have hev := eventually_baileyRadius_lt_of_sunZhouD_eq hA hAB
    (x := fun d ↦ sunZhouRoot d (A / B)) (by
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact ⟨sunZhouRoot_mem_Ioc hd hr₀ hr₁, sunZhouD_sunZhouRoot hd hr₀ hr₁⟩)
  filter_upwards [hev] with _ hd using hd.2.2

/-- Third asymptotic limit for any sequence $(x_d)$ eventually solving $D_d(x_d) = A / B$ on
$(0, 1 / 4]$: $\lim_{d \to \infty} \frac{1}{d} D_d'(x_d) = \pi (1 + A / B)$. -/
theorem tendsto_div_deriv_sunZhouD_of_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ᶠ d in Filter.atTop, x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto (fun d : ℕ ↦ (1 / (d : ℝ)) * deriv (sunZhouD d) (x d))
      Filter.atTop (nhds (Real.pi * (1 + A / B))) := by
  let v : ℕ → ℝ := fun d ↦ Real.pi * x d
  have hx_zero : Filter.Tendsto x Filter.atTop (nhds 0) :=
    tendsto_zero_of_sunZhouD_eq hA hAB hx
  have hv_gt : Filter.Tendsto v Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    have hv0 : Filter.Tendsto v Filter.atTop (nhds 0) := by
      simpa [v] using hx_zero.const_mul Real.pi
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv0 ?_
    filter_upwards [hx] with d hd
    exact mul_pos Real.pi_pos hd.1.1
  have hv_zero : Filter.Tendsto v Filter.atTop (nhds 0) := hv_gt.mono_right nhdsWithin_le_nhds
  have hf_val : Filter.Tendsto (fun d : ℕ ↦ sunZhouF (v d)) Filter.atTop (nhds 1) := by
    rw [← sunZhouF_zero]
    exact (continuous_sunZhouF.tendsto 0).comp hv_zero
  have hf'_lim : Filter.Tendsto (fun d : ℕ ↦ deriv sunZhouF (v d)) Filter.atTop (nhds 1) :=
    tendsto_deriv_sunZhouF_nhdsGT.comp hv_gt
  have hg'_lim : Filter.Tendsto (fun d : ℕ ↦ deriv sunZhouG (v d)) Filter.atTop (nhds 0) :=
    tendsto_deriv_sunZhouG_nhdsGT.comp hv_gt
  have hupper_lim : Filter.Tendsto
      (fun d : ℕ ↦ Real.pi * (((1 + A / B) / sunZhouF (v d)) * deriv sunZhouF (v d) -
        deriv sunZhouG (v d)))
      Filter.atTop (nhds (Real.pi * (1 + A / B))) := by
    have h1 := (((tendsto_const_nhds (x := 1 + A / B)).div hf_val one_ne_zero).mul hf'_lim).sub
      hg'_lim |>.const_mul Real.pi
    convert h1 using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_div_deriv_sunZhouD_baileyRadius hA hAB) hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hx,
      eventually_baileyRadius_lt_of_sunZhouD_eq hA hAB hx] with d hd _hxd hord
    have hmono_deriv : StrictMonoOn (deriv (sunZhouD d)) (Set.Ioo 0 (1 / 4)) :=
      (strictConvexOn_sunZhouD_Ioo hd).strictMonoOn_deriv fun z hz ↦
        differentiableAt_sunZhouD d hz.1.ne'
    have hlt := hmono_deriv hord.1 hord.2.1 hord.2.2
    exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
  · filter_upwards [eventually_ge_atTop 1, hx,
      eventually_baileyRadius_lt_of_sunZhouD_eq hA hAB hx] with d hd hxd hord
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_add_of_le' hd
    have hv_Ioo : v (k + 1) ∈ Set.Ioo 0 (Real.pi / 4) :=
      ⟨mul_pos Real.pi_pos hord.2.1.1, by dsimp [v]; nlinarith [Real.pi_pos, hord.2.1.2]⟩
    have hf_pos : 0 < sunZhouF (v (k + 1)) :=
      zero_lt_one.trans (one_lt_sunZhouF_of_mem_Ioo hv_Ioo)
    have hf'_pos : 0 < deriv sunZhouF (v (k + 1)) := deriv_sunZhouF_pos_of_mem_Ioo hv_Ioo
    have hg := sunZhouG_pos_lt_one_of_mem_Ioo hv_Ioo
    have hg'_neg : deriv sunZhouG (v (k + 1)) < 0 := deriv_sunZhouG_neg hv_Ioo
    have hd0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hf_pow_eq : sunZhouF (v (k + 1)) ^ (k + 1) = A / B + sunZhouG (v (k + 1)) ^ (k + 1) := by
      have hD := hxd.2
      rw [sunZhouD_eq_sunZhouF_sub_sunZhouG] at hD
      change sunZhouF (v (k + 1)) ^ (k + 1) - sunZhouG (v (k + 1)) ^ (k + 1) = A / B at hD
      linarith
    have hg_pow_le : sunZhouG (v (k + 1)) ^ (k + 1) ≤ 1 := pow_le_one₀ hg.1.le hg.2.le
    have hg_powk_le : sunZhouG (v (k + 1)) ^ k ≤ 1 := pow_le_one₀ hg.1.le hg.2.le
    rw [(hasDerivAt_sunZhouD (k + 1) hord.2.1.1.ne').deriv]
    have hid :
        (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * Real.pi *
          (sunZhouF (v (k + 1)) ^ (k + 1 - 1) * deriv sunZhouF (v (k + 1)) -
            sunZhouG (v (k + 1)) ^ (k + 1 - 1) * deriv sunZhouG (v (k + 1)))) =
        Real.pi * (((A / B + sunZhouG (v (k + 1)) ^ (k + 1)) / sunZhouF (v (k + 1))) *
            deriv sunZhouF (v (k + 1)) -
          sunZhouG (v (k + 1)) ^ k * deriv sunZhouG (v (k + 1))) := by
      simp only [Nat.add_sub_cancel]
      have hfk : sunZhouF (v (k + 1)) ^ k =
          sunZhouF (v (k + 1)) ^ (k + 1) / sunZhouF (v (k + 1)) := by
        rw [pow_succ]
        field_simp [hf_pos.ne']
      rw [hfk, hf_pow_eq]
      field_simp [hd0]
    rw [hid]
    have hterm1 :
        ((A / B + sunZhouG (v (k + 1)) ^ (k + 1)) / sunZhouF (v (k + 1))) *
          deriv sunZhouF (v (k + 1)) ≤
        ((1 + A / B) / sunZhouF (v (k + 1))) * deriv sunZhouF (v (k + 1)) := by
      refine mul_le_mul_of_nonneg_right ?_ hf'_pos.le
      exact div_le_div_of_nonneg_right (by linarith) hf_pos.le
    have hterm2 :
        -sunZhouG (v (k + 1)) ^ k * deriv sunZhouG (v (k + 1)) ≤ -deriv sunZhouG (v (k + 1)) := by
      nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

/-- Third asymptotic limit for the canonical root $x_d = \text{sunZhouRoot } d\; (A / B)$:
$\lim_{d \to \infty} \frac{1}{d} D_d'(x_d) = \pi (1 + A / B)$. -/
theorem tendsto_div_deriv_sunZhouD_sunZhouRoot {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto
      (fun d : ℕ ↦ (1 / (d : ℝ)) * deriv (sunZhouD d) (sunZhouRoot d (A / B)))
      Filter.atTop (nhds (Real.pi * (1 + A / B))) := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  refine tendsto_div_deriv_sunZhouD_of_sunZhouD_eq hA hAB ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact ⟨sunZhouRoot_mem_Ioc hd hr₀ hr₁, sunZhouD_sunZhouRoot hd hr₀ hr₁⟩

/-- Combined package of all three asymptotic limits for $\omega_d$ and $x_d$. -/
theorem baileyRadius_asymptotics {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B)))
        Filter.atTop (nhds ((A / (6 * B)) * (Real.log (1 + A / B)) ^ 2)) ∧
      Filter.Tendsto (fun d : ℕ ↦ (1 / (d : ℝ)) * deriv (sunZhouD d) (baileyRadius d A B))
        Filter.atTop (nhds (Real.pi * (1 + A / B))) ∧
      Filter.Tendsto
        (fun d : ℕ ↦ (1 / (d : ℝ)) * deriv (sunZhouD d) (sunZhouRoot d (A / B)))
        Filter.atTop (nhds (Real.pi * (1 + A / B))) :=
  ⟨tendsto_mul_sub_sunZhouD_baileyRadius hA hAB,
    tendsto_div_deriv_sunZhouD_baileyRadius hA hAB,
    tendsto_div_deriv_sunZhouD_sunZhouRoot hA hAB⟩

/-! ### Second-order asymptotic equivalence of perturbation radii -/

private lemma tendsto_sq_mul_sub_baileyRadius {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ᶠ d in Filter.atTop, x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * (x d - baileyRadius d A B))
      Filter.atTop
      (nhds ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A)))) := by
  have hB : 0 < B := hA.trans_le hAB
  have hdenom_ne : Real.pi * (1 + A / B) ≠ 0 := by positivity [Real.pi_pos]
  have halg :
      ((A / (6 * B)) * (Real.log (1 + A / B)) ^ 2) / (Real.pi * (1 + A / B)) =
        (Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A)) := by
    have hAB_pos : 0 < A + B := by linarith
    field_simp [hA.ne', hB.ne', Real.pi_ne_zero, hAB_pos.ne']
    ring
  have hleft : Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B))) /
        ((1 / (d : ℝ)) * deriv (sunZhouD d) (x d)))
      Filter.atTop
      (nhds ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A)))) := by
    rw [← halg]
    exact (tendsto_mul_sub_sunZhouD_baileyRadius hA hAB).div
      (tendsto_div_deriv_sunZhouD_of_sunZhouD_eq hA hAB hx) hdenom_ne
  have hright : Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B))) /
        ((1 / (d : ℝ)) * deriv (sunZhouD d) (baileyRadius d A B)))
      Filter.atTop
      (nhds ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A)))) := by
    rw [← halg]
    exact (tendsto_mul_sub_sunZhouD_baileyRadius hA hAB).div
      (tendsto_div_deriv_sunZhouD_baileyRadius hA hAB) hdenom_ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hx,
      eventually_baileyRadius_lt_of_sunZhouD_eq hA hAB hx] with d hd hxd hord
    have hsl : slope (sunZhouD d) (baileyRadius d A B) (x d) < deriv (sunZhouD d) (x d) :=
      (strictConvexOn_sunZhouD_Ioo hd).slope_lt_deriv hord.1 hord.2.1 hord.2.2
        (differentiableAt_sunZhouD d hord.2.1.1.ne')
    rw [slope_def_field, hxd.2] at hsl
    have hsub_pos : 0 < x d - baileyRadius d A B := sub_pos.mpr hord.2.2
    have hder_pos : 0 < deriv (sunZhouD d) (x d) := deriv_sunZhouD_pos hd hord.2.1
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 : (A / B - sunZhouD d (baileyRadius d A B)) / deriv (sunZhouD d) (x d) ≤
        x d - baileyRadius d A B := by
      rw [div_le_iff₀ hder_pos]
      exact ((div_lt_iff₀ hsub_pos).mp hsl).le.trans_eq (mul_comm _ _)
    have h2 :
        ((d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B))) /
          ((1 / (d : ℝ)) * deriv (sunZhouD d) (x d)) =
        (d : ℝ) ^ 2 * ((A / B - sunZhouD d (baileyRadius d A B)) / deriv (sunZhouD d) (x d)) := by
      field_simp [hd_pos.ne', hder_pos.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))
  · filter_upwards [eventually_ge_atTop 1, hx,
      eventually_baileyRadius_lt_of_sunZhouD_eq hA hAB hx] with d hd hxd hord
    have hsl : deriv (sunZhouD d) (baileyRadius d A B) <
        slope (sunZhouD d) (baileyRadius d A B) (x d) :=
      (strictConvexOn_sunZhouD_Ioo hd).deriv_lt_slope hord.1 hord.2.1 hord.2.2
        (differentiableAt_sunZhouD d hord.1.1.ne')
    rw [slope_def_field, hxd.2] at hsl
    have hsub_pos : 0 < x d - baileyRadius d A B := sub_pos.mpr hord.2.2
    have hder_pos : 0 < deriv (sunZhouD d) (baileyRadius d A B) := deriv_sunZhouD_pos hd hord.1
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 : x d - baileyRadius d A B ≤
        (A / B - sunZhouD d (baileyRadius d A B)) / deriv (sunZhouD d) (baileyRadius d A B) := by
      rw [le_div_iff₀ hder_pos]
      have := (lt_div_iff₀ hsub_pos).mp hsl
      linarith
    have h2 :
        ((d : ℝ) * (A / B - sunZhouD d (baileyRadius d A B))) /
          ((1 / (d : ℝ)) * deriv (sunZhouD d) (baileyRadius d A B)) =
        (d : ℝ) ^ 2 *
          ((A / B - sunZhouD d (baileyRadius d A B)) /
            deriv (sunZhouD d) (baileyRadius d A B)) := by
      field_simp [hd_pos.ne', hder_pos.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))

private lemma tendsto_asymptotic_of_eventually_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ᶠ d in Filter.atTop, x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto (fun d : ℕ ↦
      (x d - (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) /
        ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A) * (d : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have hB : 0 < B := hA.trans_le hAB
  have hc : 1 < 1 + A / B := by linarith [div_pos hA hB]
  have hlog : 0 < Real.log (1 + A / B) := Real.log_pos hc
  let K := (Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A))
  have hK_pos : 0 < K := by dsimp [K]; positivity [Real.pi_pos]
  have hdiv : Filter.Tendsto
      (fun d : ℕ ↦ ((d : ℝ) ^ 2 * (x d - baileyRadius d A B)) / K)
      Filter.atTop (nhds (K / K)) :=
    (tendsto_sq_mul_sub_baileyRadius hA hAB hx).div_const K
  rw [div_self hK_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBA : 1 + B / A ≠ 0 := by positivity
  dsimp [K]
  rw [baileyRadius_def]
  field_simp [hd0, Real.pi_ne_zero, hBA, hlog.ne']

/-- Second-order asymptotic relation between the Sun–Zhou root $x_d = \text{sunZhouRoot } d\; (A/B)$
and $\frac{1}{\pi d} \ln(1 + A / B)$ as $d \to \infty$. -/
theorem tendsto_asymptotic_sunZhouRoot {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦
      (sunZhouRoot d (A / B) - (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) /
        ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A) * (d : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  refine tendsto_asymptotic_of_eventually_sunZhouD_eq hA hAB ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact ⟨sunZhouRoot_mem_Ioc hd hr₀ hr₁, sunZhouD_sunZhouRoot hd hr₀ hr₁⟩

/-- Second-order asymptotic relation for any sequence $(x_d)$ satisfying $x_d \in (0, 1 / 4]$ and
$D_d(x_d) = A / B$ for all $d \ge 1$ (with $0 < A \le B$). -/
theorem tendsto_asymptotic_of_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ d : ℕ, 1 ≤ d → x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto (fun d : ℕ ↦
      (x d - (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) /
        ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A) * (d : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  refine tendsto_asymptotic_of_eventually_sunZhouD_eq hA hAB ?_
  filter_upwards [eventually_ge_atTop 1] with d hd using hx d hd

/-- Second-order asymptotic relation for any sequence $(x_d)$ satisfying $x_d \in (0, 1 / 4)$ and
$D_d(x_d) = A / B$ for all $d \ge 1$ (with $0 < A \le B$). -/
theorem tendsto_asymptotic_of_mem_Ioo_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {x : ℕ → ℝ}
    (hx : ∀ d : ℕ, 1 ≤ d → x d ∈ Set.Ioo 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto (fun d : ℕ ↦
      (x d - (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) /
        ((Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A) * (d : ℝ) ^ 2)))
      Filter.atTop (nhds 1) :=
  tendsto_asymptotic_of_sunZhouD_eq hA hAB fun d hd ↦
    ⟨Ioo_subset_Ioc_self (hx d hd).1, (hx d hd).2⟩

/-- First-order asymptotic equivalence:
$\lim_{d \to \infty} \frac{\text{sunZhouRoot } d\; (A / B)}{\omega_d} = 1$. -/
theorem tendsto_sunZhouRoot_div_baileyRadius_one {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ sunZhouRoot d (A / B) / baileyRadius d A B)
      Filter.atTop (nhds 1) := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  have hc : 1 < 1 + A / B := by linarith
  have hlog : 0 < Real.log (1 + A / B) := Real.log_pos hc
  let K := (Real.log (1 + A / B)) ^ 2 / (6 * Real.pi * (1 + B / A))
  have hsq : Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ) ^ 2 * (sunZhouRoot d (A / B) - baileyRadius d A B))
      Filter.atTop (nhds K) := by
    refine tendsto_sq_mul_sub_baileyRadius hA hAB ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact ⟨sunZhouRoot_mem_Ioc hd hr₀ hr₁, sunZhouD_sunZhouRoot hd hr₀ hr₁⟩
  have hinv : Filter.Tendsto
      (fun d : ℕ ↦ (Real.pi / Real.log (1 + A / B)) * ((d : ℝ)⁻¹))
      Filter.atTop (nhds ((Real.pi / Real.log (1 + A / B)) * 0)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at hinv
  have hprod : Filter.Tendsto
      (fun d : ℕ ↦ 1 + ((d : ℝ) ^ 2 * (sunZhouRoot d (A / B) - baileyRadius d A B)) *
        ((Real.pi / Real.log (1 + A / B)) * ((d : ℝ)⁻¹)))
      Filter.atTop (nhds (1 + K * 0)) :=
    tendsto_const_nhds.add (hsq.mul hinv)
  rw [mul_zero, add_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_ne : baileyRadius d A B ≠ 0 := by
    rw [baileyRadius_def]
    positivity [Real.pi_pos]
  have hlog_ba : Real.log ((B + A) / B) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div hB]; linarith)).ne'
  have hmul : baileyRadius d A B * ((Real.pi / Real.log (1 + A / B)) * ((d : ℝ)⁻¹)) =
      (d : ℝ)⁻¹ ^ 2 := by
    rw [baileyRadius_def]
    field_simp [hd0, Real.pi_ne_zero, hlog.ne']
  calc
    1 + (d : ℝ) ^ 2 * (sunZhouRoot d (A / B) - baileyRadius d A B) *
          ((Real.pi / Real.log (1 + A / B)) * (d : ℝ)⁻¹)
      = 1 + (d : ℝ) ^ 2 * (sunZhouRoot d (A / B) - baileyRadius d A B) *
          (baileyRadius d A B * ((Real.pi / Real.log (1 + A / B)) * (d : ℝ)⁻¹)) /
            baileyRadius d A B := by
        field_simp [hω_ne]
    _ = 1 + (d : ℝ) ^ 2 * (sunZhouRoot d (A / B) - baileyRadius d A B) *
          ((d : ℝ)⁻¹ ^ 2) / baileyRadius d A B := by
        rw [hmul]
    _ = sunZhouRoot d (A / B) / baileyRadius d A B := by
        field_simp [hd0, hω_ne, hlog_ba]
        ring

end Papers.arxiv_1009_2045
