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

public import Papers.arxiv_1003_1441.GoverningEquation
public import Papers.arxiv_1003_1441.ShootingPartition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Governing Equivalence, Shift Uniqueness, Critical Slope Regularity, and A Priori Bounds

This module formalizes the Section 3 governing-equation equivalence chain, Lemmas 7 and 8 from
Section 4, and the a priori positivity, strict monotonicity, and reduction of radial monopole
solutions from Sections 2–3 of Chen and Pei (*Existence and uniqueness of generalized monopoles
in six-dimensional non-Abelian gauge theory*, `arXiv:1003.1441v1`), under standard Lean axioms:

1. Equivalence `(3.2) ↔ (3.5) ↔ (3.12)` (`main.tex:373-467`): `isLogEq_of_isSqEq`,
   `isSqEq_of_isLogEq`, `isModifiedBVP_of_isLogEq`, `isLogEq_of_isModifiedBVP`,
   `isSqEq_iff_exists_isLogEq`, and `isLogEq_iff_exists_isModifiedBVP`.
2. Lemma 7 (`main.tex:757-773`): `isModifiedBVP_shift` and `existsUnique_shift_of_isModifiedBVP`.
3. Lemma 8 (`main.tex:879-926`): `shiftOfM`, `continuousOn_shootSlope`, `strictAntiOn_shootSlope`,
   `shootSlope_gt_of_lt`, `tendsto_shootSlope_neg_one_left`, `tendsto_shootSlope_atBot`,
   `continuous_shootSlope`, and `continuousOn_critSol`.
4. A priori bounds and reduction of `(2.12)` (`main.tex:330-351, 367-426`):
   `isMonopoleBVP_K_bounds`, `isMonopoleBVP_U_bounds`, `isMonopoleBVP_strictAntiOn_K`,
   `isMonopoleBVP_strictMonoOn_U`, `modifiedFromMonopole`, `isModifiedBVP_of_isMonopoleBVP`,
   `eq_on_Ioi_of_isMonopoleBVP`, and the repaired combined second-order equation `(3.1)`
   (`isCombinedRadialEq_of_isMonopoleBVP`, `isCombinedRadialEq_iff_isSqEq`).

## Main declarations

- `Papers.«arxiv-1003.1441».IsCombinedRadialEq`: repaired combined second-order radial equation
  `(3.1)` on $\tau \in (0, \infty)$.
- `Papers.«arxiv-1003.1441».isCombinedRadialEq_of_isMonopoleBVP`,
  `Papers.«arxiv-1003.1441».isCombinedRadialEq_iff_isSqEq`: derivation from `(2.12)` and
  equivalence `(3.1) ↔ (3.2)`.
- `Papers.«arxiv-1003.1441».isLogEq_of_isSqEq`, `Papers.«arxiv-1003.1441».isSqEq_of_isLogEq`,
  `Papers.«arxiv-1003.1441».isModifiedBVP_of_isLogEq`,
  `Papers.«arxiv-1003.1441».isLogEq_of_isModifiedBVP`,
  `Papers.«arxiv-1003.1441».isSqEq_iff_exists_isLogEq`,
  `Papers.«arxiv-1003.1441».isLogEq_iff_exists_isModifiedBVP`.
- `Papers.«arxiv-1003.1441».isModifiedBVP_shift`,
  `Papers.«arxiv-1003.1441».existsUnique_shift_of_isModifiedBVP`.
- `Papers.«arxiv-1003.1441».shiftOfM`, `Papers.«arxiv-1003.1441».continuousOn_shootSlope`,
  `Papers.«arxiv-1003.1441».strictAntiOn_shootSlope`,
  `Papers.«arxiv-1003.1441».shootSlope_gt_of_lt`,
  `Papers.«arxiv-1003.1441».tendsto_shootSlope_neg_one_left`,
  `Papers.«arxiv-1003.1441».tendsto_shootSlope_atBot`,
  `Papers.«arxiv-1003.1441».continuous_shootSlope`,
  `Papers.«arxiv-1003.1441».continuousOn_critSol`.
- `Papers.«arxiv-1003.1441».isMonopoleBVP_K_bounds`,
  `Papers.«arxiv-1003.1441».isMonopoleBVP_U_bounds`,
  `Papers.«arxiv-1003.1441».isMonopoleBVP_strictAntiOn_K`,
  `Papers.«arxiv-1003.1441».isMonopoleBVP_strictMonoOn_U`,
  `Papers.«arxiv-1003.1441».modifiedFromMonopole`,
  `Papers.«arxiv-1003.1441».isModifiedBVP_of_isMonopoleBVP`,
  `Papers.«arxiv-1003.1441».eq_on_Ioi_of_isMonopoleBVP`.

## Source correspondence

- `main.tex:367-426` (`(3.1)`–`(3.12)`): `IsCombinedRadialEq`,
  `isCombinedRadialEq_of_isMonopoleBVP`, `isCombinedRadialEq_iff_isSqEq`,
  `isLogEq_of_isSqEq`, `isSqEq_of_isLogEq`, `isModifiedBVP_of_isLogEq`,
  `isLogEq_of_isModifiedBVP`, `isSqEq_iff_exists_isLogEq`,
  `isLogEq_iff_exists_isModifiedBVP`.
- `main.tex:757-773` (Lemma 7): `isModifiedBVP_shift`, `existsUnique_shift_of_isModifiedBVP`.
- `main.tex:879-926` (Lemma 8): `shiftOfM`, `continuousOn_shootSlope`,
  `strictAntiOn_shootSlope`, `shootSlope_gt_of_lt`, `tendsto_shootSlope_neg_one_left`,
  `tendsto_shootSlope_atBot`, `continuous_shootSlope`, `continuousOn_critSol`.
- `main.tex:330-351, 367-426`: `isMonopoleBVP_K_bounds`, `isMonopoleBVP_U_bounds`,
  `isMonopoleBVP_strictAntiOn_K`, `isMonopoleBVP_strictMonoOn_U`, `modifiedFromMonopole`,
  `isModifiedBVP_of_isMonopoleBVP`, `eq_on_Ioi_of_isMonopoleBVP`.

## Formalization notes

- In `main.tex:369-370` (`(3.1)`), the printed equation
  $\frac{d((1 - K^2)/(\tau^2 K))}{d\tau}\frac{dK}{d\tau} + \frac{1 - K^2}{\tau^4} = 0$ pulls
  $\frac{dK}{d\tau}$ outside the $\tau$-derivative and omits the square on $(1 - K^2)^2$; the
  true combined equation obtained from `(2.12)` is
  $\frac{d}{d\tau}\left(\frac{1 - K^2}{\tau^2 K}\frac{dK}{d\tau}\right) +
  \frac{(1 - K^2)^2}{\tau^4} = 0$ (`IsCombinedRadialEq`).
- In `main.tex:394` (`(3.4)`), $f' = e^G G$ omits the prime on $G'$; in `main.tex:410` (`(3.7)`),
  $(G - e^G)'$ omits the second prime $(G - e^G)''$.
- In `main.tex:890, 899, 905, 912-913`, the proof of Lemma 8 prints $m_0 < 0$ and $m \to 0^-$
  where the domain threshold of `(3.12)` is $-1$ ($m_0 < -1$ and $m \to (-1)^-$).
-/

public section

namespace Papers.arxiv_1003_1441

open Filter MeasureTheory Set Topology

/-! ### 1. Equivalence Chain `(3.1) ↔ (3.2) ↔ (3.5) ↔ (3.12)` -/

/-- Repaired combined second-order radial equation on $\tau \in (0, \infty)$ obtained by
eliminating $U$ from the radial Bogomolny system:
$\frac{d}{d\tau}\left(\frac{1 - K_\tau^2}{\tau^2 K_\tau} K_\tau'\right) +
\frac{(1 - K_\tau^2)^2}{\tau^4} = 0$, together with $0 < K_\tau(\tau) < 1$ and boundary limits
$K_\tau(0^+) = 1$, $K_\tau(+\infty) = 0$. -/
@[expose] def IsCombinedRadialEq (Kτ : ℝ → ℝ) : Prop :=
  ∃ Kτ' : ℝ → ℝ,
    (∀ τ > (0 : ℝ), 0 < Kτ τ ∧ Kτ τ < 1) ∧
    (∀ τ > (0 : ℝ), HasDerivAt Kτ (Kτ' τ) τ) ∧
    (∀ τ > (0 : ℝ), HasDerivAt (fun x ↦ ((1 - Kτ x ^ 2) / (x ^ 2 * Kτ x)) * Kτ' x)
      (-((1 - Kτ τ ^ 2) ^ 2 / τ ^ 4)) τ) ∧
    Tendsto Kτ (𝓝[>] 0) (𝓝 1) ∧
    Tendsto Kτ atTop (𝓝 0)

lemma isCombinedRadialEq_iff {Kτ : ℝ → ℝ} :
    IsCombinedRadialEq Kτ ↔
      ∃ Kτ' : ℝ → ℝ,
        (∀ τ > (0 : ℝ), 0 < Kτ τ ∧ Kτ τ < 1) ∧
        (∀ τ > (0 : ℝ), HasDerivAt Kτ (Kτ' τ) τ) ∧
        (∀ τ > (0 : ℝ), HasDerivAt (fun x ↦ ((1 - Kτ x ^ 2) / (x ^ 2 * Kτ x)) * Kτ' x)
          (-((1 - Kτ τ ^ 2) ^ 2 / τ ^ 4)) τ) ∧
        Tendsto Kτ (𝓝[>] 0) (𝓝 1) ∧
        Tendsto Kτ atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalence between the repaired combined radial equation on $\tau \in (0, \infty)$ and
the squared logarithmic profile equation on $s = \ln \tau$ (`f(s) = K_\tau(e^s)^2`). -/
theorem isCombinedRadialEq_iff_isSqEq {Kτ : ℝ → ℝ} :
    IsCombinedRadialEq Kτ ↔
      (∀ τ > (0 : ℝ), 0 < Kτ τ ∧ Kτ τ < 1) ∧
        IsSqEq (fun s ↦ Kτ (Real.exp s) ^ 2) := by
  constructor
  · rintro ⟨Kτ', hK, hK_d, hflux_d, hK0, hKinf⟩
    refine ⟨hK, ?_⟩
    rw [isSqEq_iff]
    refine ⟨fun u ↦ 2 * Kτ (Real.exp u) * Kτ' (Real.exp u) * Real.exp u,
      fun u ↦ ⟨sq_pos_of_pos (hK _ (Real.exp_pos u)).1,
        by nlinarith [(hK _ (Real.exp_pos u)).1, (hK _ (Real.exp_pos u)).2]⟩,
      fun u ↦ by
        have hcomp : HasDerivAt (fun x ↦ Kτ (Real.exp x)) (Kτ' (Real.exp u) * Real.exp u) u :=
          (hK_d (Real.exp u) (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u)
        exact (hcomp.pow 2).congr_deriv (by ring),
      fun u ↦ ?_,
      ?_, ?_⟩
    · set τ : ℝ := Real.exp u
      have hτ : 0 < τ := Real.exp_pos u
      have hK_pos : 0 < Kτ τ := (hK τ hτ).1
      have hK_lt : Kτ τ < 1 := (hK τ hτ).2
      have h1K : 0 < 1 - Kτ τ ^ 2 := by nlinarith
      have hflux_u : HasDerivAt (fun x ↦ ((1 - Kτ (Real.exp x) ^ 2) /
            (Real.exp x ^ 2 * Kτ (Real.exp x))) * Kτ' (Real.exp x))
          (-((1 - Kτ τ ^ 2) ^ 2 / τ ^ 4) * τ) u := by
        simpa only [Function.comp_def] using (hflux_d τ hτ).comp u (Real.hasDerivAt_exp u)
      have hratio_u : HasDerivAt (fun x ↦
            2 * Real.exp x ^ 3 * Kτ (Real.exp x) ^ 2 / (1 - Kτ (Real.exp x) ^ 2))
          (2 * τ ^ 3 * (3 * Kτ τ ^ 2 * (1 - Kτ τ ^ 2) +
            2 * Kτ τ * (Kτ' τ * τ)) / (1 - Kτ τ ^ 2) ^ 2) u := by
        have hexp_d : HasDerivAt (fun x ↦ Real.exp x ^ 3) (3 * τ ^ 2 * τ) u :=
          (Real.hasDerivAt_exp u).pow 3
        have hK_u : HasDerivAt (fun x ↦ Kτ (Real.exp x)) (Kτ' τ * τ) u :=
          (hK_d τ hτ).comp u (Real.hasDerivAt_exp u)
        have hK2_u : HasDerivAt (fun x ↦ Kτ (Real.exp x) ^ 2) (2 * Kτ τ * (Kτ' τ * τ)) u :=
          (hK_u.pow 2).congr_deriv (by ring)
        have hnum_u : HasDerivAt (fun x ↦ 2 * Real.exp x ^ 3 * Kτ (Real.exp x) ^ 2)
            (2 * (3 * τ ^ 2 * τ) * Kτ τ ^ 2 + 2 * τ ^ 3 * (2 * Kτ τ * (Kτ' τ * τ))) u := by
          simpa only [Pi.mul_apply, τ] using (hexp_d.const_mul 2).fun_mul hK2_u
        have hden_u : HasDerivAt (fun x ↦ 1 - Kτ (Real.exp x) ^ 2)
            (-(2 * Kτ τ * (Kτ' τ * τ))) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hK2_u
        refine (hnum_u.fun_div hden_u h1K.ne').congr_deriv ?_
        dsimp [τ]; field_simp [h1K.ne']; ring
      have hcongr : (fun x ↦ 2 * Kτ (Real.exp x) * Kτ' (Real.exp x) * Real.exp x) =
          fun x ↦ (2 * Real.exp x ^ 3 * Kτ (Real.exp x) ^ 2 / (1 - Kτ (Real.exp x) ^ 2)) *
            (((1 - Kτ (Real.exp x) ^ 2) / (Real.exp x ^ 2 * Kτ (Real.exp x))) *
              Kτ' (Real.exp x)) := funext fun x ↦ by
        have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
        have hK_ne : Kτ (Real.exp x) ≠ 0 := (hK _ (Real.exp_pos x)).1.ne'
        have h1_ne : 1 - Kτ (Real.exp x) ^ 2 ≠ 0 := by
          nlinarith [(hK _ (Real.exp_pos x)).1, (hK _ (Real.exp_pos x)).2]
        field_simp [hexp_ne, hK_ne, h1_ne]
      rw [hcongr]
      refine (hratio_u.fun_mul hflux_u).congr_deriv ?_
      have hK_ne' : Kτ τ ≠ 0 := hK_pos.ne'
      have h1K_ne : 1 - Kτ τ ^ 2 ≠ 0 := h1K.ne'
      have h1K_sq : (1 - Kτ τ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1K_ne
      dsimp [τ] at hτ hK_ne' h1K_ne h1K_sq ⊢
      field_simp [hτ.ne', hK_ne', h1K_ne, h1K_sq]
      ring
    · have hexp_bot : Tendsto Real.exp atBot (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
          (Filter.Eventually.of_forall Real.exp_pos)
      simpa only [Function.comp_def, one_pow] using (hK0.comp hexp_bot).pow 2
    · simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using (hKinf.comp Real.tendsto_exp_atTop).pow 2
  · rintro ⟨hK, hSq⟩
    rw [isSqEq_iff] at hSq
    obtain ⟨f', _, hf_d, hf'_d, hbot, htop⟩ := hSq
    refine ⟨fun τ ↦ f' (Real.log τ) / (2 * Kτ τ * τ), hK, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_,
      ?_, ?_⟩
    · have hf_sq_d : HasDerivAt (fun x ↦ Real.sqrt (Kτ (Real.exp (Real.log x)) ^ 2))
          (f' (Real.log τ) * τ⁻¹ / (2 * Real.sqrt (Kτ τ ^ 2))) τ := by
        have hcomp : HasDerivAt (fun x ↦ Kτ (Real.exp (Real.log x)) ^ 2)
            (f' (Real.log τ) * τ⁻¹) τ := by
          simpa only [Function.comp_def] using
            (hf_d (Real.log τ)).comp τ (Real.hasDerivAt_log hτ.ne')
        have hne : Kτ (Real.exp (Real.log τ)) ^ 2 ≠ 0 := by
          rw [Real.exp_log hτ]; exact (sq_pos_of_pos (hK τ hτ).1).ne'
        simpa [Real.exp_log hτ] using hcomp.sqrt hne
      have hev : (fun x ↦ Real.sqrt (Kτ (Real.exp (Real.log x)) ^ 2)) =ᶠ[𝓝 τ] Kτ := by
        filter_upwards [Ioi_mem_nhds hτ] with x hx
        rw [Real.exp_log hx, Real.sqrt_sq (hK x hx).1.le]
      refine (hf_sq_d.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [Real.sqrt_sq (hK τ hτ).1.le]
      field_simp [(hK τ hτ).1.ne', hτ.ne']
    · set s : ℝ := Real.log τ
      have hK_pos : 0 < Kτ τ := (hK τ hτ).1
      have hK_lt : Kτ τ < 1 := (hK τ hτ).2
      have h1K : 0 < 1 - Kτ τ ^ 2 := by nlinarith
      have hev : (fun x ↦ ((1 - Kτ (Real.exp (Real.log x)) ^ 2) /
            (2 * x ^ 3 * Kτ (Real.exp (Real.log x)) ^ 2)) * f' (Real.log x)) =ᶠ[𝓝 τ]
          fun x ↦ ((1 - Kτ x ^ 2) / (x ^ 2 * Kτ x)) *
            (f' (Real.log x) / (2 * Kτ x * x)) := by
        filter_upwards [Ioi_mem_nhds hτ] with x hx
        have hx_ne : x ≠ 0 := hx.ne'
        have hKx_ne : Kτ x ≠ 0 := (hK x hx).1.ne'
        rw [Real.exp_log hx]
        field_simp [hx_ne, hKx_ne]
      have hcomp_sq : HasDerivAt (fun x ↦ Kτ (Real.exp (Real.log x)) ^ 2)
          (f' s * τ⁻¹) τ := by
        simpa only [Function.comp_def] using (hf_d s).comp τ (Real.hasDerivAt_log hτ.ne')
      have hnum_d : HasDerivAt (fun x ↦ 1 - Kτ (Real.exp (Real.log x)) ^ 2)
          (-(f' s * τ⁻¹)) τ := by
        simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hcomp_sq
      have hden_d : HasDerivAt (fun x ↦ 2 * x ^ 3 * Kτ (Real.exp (Real.log x)) ^ 2)
          (6 * τ ^ 2 * Kτ τ ^ 2 + 2 * τ ^ 3 * (f' s * τ⁻¹)) τ := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * τ ^ 2) τ := by
          simpa using ((hasDerivAt_pow 3 τ).const_mul 2).congr_deriv (by ring)
        simpa [s, Real.exp_log hτ] using h1.fun_mul hcomp_sq
      have hden_ne : 2 * τ ^ 3 * Kτ (Real.exp (Real.log τ)) ^ 2 ≠ 0 := by
        rw [Real.exp_log hτ]; positivity
      have hratio_d := hnum_d.fun_div hden_d hden_ne
      have hf'_comp : HasDerivAt (fun x ↦ f' (Real.log x))
          (((3 + f' s / (Kτ τ ^ 2 * (1 - Kτ τ ^ 2))) * f' s -
            2 * Kτ τ ^ 2 * (1 - Kτ τ ^ 2)) * τ⁻¹) τ := by
        have hc := (hf'_d s).comp τ (Real.hasDerivAt_log hτ.ne')
        simpa only [Function.comp_def, s, Real.exp_log hτ] using hc
      refine ((hratio_d.fun_mul hf'_comp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [Real.exp_log hτ]
      field_simp [hτ.ne', hK_pos.ne', h1K.ne']
      ring
    · have hlog0 : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
      have hsq : Tendsto (fun τ ↦ Kτ τ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        refine (hbot.comp hlog0).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        simp [Real.exp_log (mem_Ioi.mp hτ)]
      have hsqrt := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hsq
      simp only [Function.comp_def, Real.sqrt_one] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact Real.sqrt_sq (hK τ (mem_Ioi.mp hτ)).1.le
    · have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
      have hsq : Tendsto (fun τ ↦ Kτ τ ^ 2) atTop (𝓝 0) := by
        refine (htop.comp hlog_top).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        simp [Real.exp_log hτ]
      have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
      simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      exact Real.sqrt_sq (hK τ hτ).1.le

/-- Logarithmic change of variable $G(s) = \ln f(s)$ from squared profiles to log profiles. -/
theorem isLogEq_of_isSqEq {f : ℝ → ℝ} (hf : IsSqEq f) :
    IsLogEq (fun s ↦ Real.log (f s)) := by
  rw [isSqEq_iff] at hf
  obtain ⟨f', hbounds, hf_deriv, hf'_deriv, hbot, htop⟩ := hf
  rw [isLogEq_iff]
  refine ⟨fun s ↦ f' s / f s, fun s ↦ Real.log_neg (hbounds s).1 (hbounds s).2,
    fun s ↦ (hf_deriv s).log (hbounds s).1.ne', fun s ↦ ?_,
    by simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hbot,
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f
      htop (Filter.Eventually.of_forall fun s ↦ (hbounds s).1))⟩
  have hf_ne : f s ≠ 0 := (hbounds s).1.ne'
  have h1f_ne : 1 - f s ≠ 0 := (sub_pos.mpr (hbounds s).2).ne'
  refine ((hf'_deriv s).div (hf_deriv s) hf_ne).congr_deriv ?_
  rw [Real.exp_log (hbounds s).1]; field_simp [hf_ne, h1f_ne]; ring

/-- Exponential change of variable $f(s) = e^{G(s)}$ from log profiles to squared profiles. -/
theorem isSqEq_of_isLogEq {G : ℝ → ℝ} (hG : IsLogEq G) :
    IsSqEq (fun s ↦ Real.exp (G s)) := by
  rw [isLogEq_iff] at hG
  obtain ⟨G', hneg, hG_deriv, hG'_deriv, hbot, htop⟩ := hG
  rw [isSqEq_iff]
  refine ⟨fun s ↦ Real.exp (G s) * G' s,
    fun s ↦ ⟨Real.exp_pos (G s), Real.exp_lt_one_iff.mpr (hneg s)⟩,
    fun s ↦ (hG_deriv s).exp, fun s ↦ ?_,
    by simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hbot,
    Real.tendsto_exp_atBot.comp htop⟩
  have hexp_ne : Real.exp (G s) ≠ 0 := (Real.exp_pos (G s)).ne'
  have h1_ne : 1 - Real.exp (G s) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (hneg s))).ne'
  refine ((hG_deriv s).exp.mul (hG'_deriv s)).congr_deriv ?_
  field_simp [hexp_ne, h1_ne]; ring

/-- Forward change of variable $V(s) = G(s) - e^{G(s)}$ from `IsLogEq` to `IsModifiedBVP`. -/
theorem isModifiedBVP_of_isLogEq {G : ℝ → ℝ} (hG : IsLogEq G) :
    IsModifiedBVP (fun s ↦ vOfG (G s)) := by
  rw [isLogEq_iff] at hG
  obtain ⟨G', hneg, hG_deriv, hG'_deriv, hbot, htop⟩ := hG
  rw [isModifiedBVP_iff]
  refine ⟨fun s ↦ (1 - Real.exp (G s)) * G' s,
    fun s ↦ (hasDerivAt_vOfG (G s)).comp s (hG_deriv s), fun s ↦ ?_,
    by simpa only [Function.comp_def, vOfG_zero] using
      continuous_vOfG.continuousAt.tendsto.comp hbot,
    tendsto_vOfG_atBot.comp htop⟩
  have h1_ne : 1 - Real.exp (G s) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (hneg s))).ne'
  have h1_deriv : HasDerivAt (fun u ↦ 1 - Real.exp (G u)) (-(Real.exp (G s) * G' s)) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hG_deriv s).exp)
  refine (h1_deriv.mul (hG'_deriv s)).congr_deriv ?_
  rw [monopoleRHS_of_lt (vOfG_lt_neg_one (hneg s)), qOfV_vOfG (hneg s)]
  field_simp [h1_ne]; ring

/-- Inverse change of variable $G(s) = Q(V(s))$ from `IsModifiedBVP` to `IsLogEq`. -/
theorem isLogEq_of_isModifiedBVP {V : ℝ → ℝ} (hV : IsModifiedBVP V) :
    IsLogEq (fun s ↦ qOfV (V s)) := by
  have hlt : ∀ s : ℝ, V s < -1 := isModifiedBVP_lt_neg_one hV
  rw [isModifiedBVP_iff] at hV
  obtain ⟨V', hV_deriv, hV'_deriv, hbot, htop⟩ := hV
  have hG_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ qOfV (V u)) (V' s / (1 - Real.exp (qOfV (V s)))) s := fun s ↦
    ((hasDerivAt_qOfV (hlt s)).comp s (hV_deriv s)).congr_deriv (by ring)
  rw [isLogEq_iff]
  refine ⟨fun s ↦ V' s / (1 - Real.exp (qOfV (V s))), fun s ↦ qOfV_lt_zero (hlt s),
    hG_deriv, fun s ↦ ?_,
    by simpa only [Function.comp_def, qOfV_neg_one] using
      continuous_qOfV.continuousAt.tendsto.comp hbot,
    tendsto_qOfV_atBot.comp htop⟩
  have h1_ne : 1 - Real.exp (qOfV (V s)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero (hlt s)))).ne'
  have hdenom : HasDerivAt (fun u ↦ 1 - Real.exp (qOfV (V u)))
      (-(Real.exp (qOfV (V s)) * (V' s / (1 - Real.exp (qOfV (V s)))))) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub ((hG_deriv s).exp)
  refine ((hV'_deriv s).div hdenom h1_ne).congr_deriv ?_
  rw [monopoleRHS_of_lt (hlt s)]; field_simp [h1_ne]; ring

/-- Equivalence between squared-profile solutions and exponentials of log-profile solutions. -/
theorem isSqEq_iff_exists_isLogEq {f : ℝ → ℝ} :
    IsSqEq f ↔ ∃ G : ℝ → ℝ, IsLogEq G ∧ f = fun s ↦ Real.exp (G s) := by
  refine ⟨fun hf ↦ ⟨fun s ↦ Real.log (f s), isLogEq_of_isSqEq hf, ?_⟩,
    fun ⟨_, hG, hEq⟩ ↦ hEq ▸ isSqEq_of_isLogEq hG⟩
  rw [isSqEq_iff] at hf; obtain ⟨_, hbounds, _, _, _, _⟩ := hf
  exact funext fun s ↦ (Real.exp_log (hbounds s).1).symm

/-- Equivalence between log-profile solutions and $Q$-images of `IsModifiedBVP` solutions. -/
theorem isLogEq_iff_exists_isModifiedBVP {G : ℝ → ℝ} :
    IsLogEq G ↔ ∃ V : ℝ → ℝ, IsModifiedBVP V ∧ G = fun s ↦ qOfV (V s) := by
  refine ⟨fun hG ↦ ⟨fun s ↦ vOfG (G s), isModifiedBVP_of_isLogEq hG, ?_⟩,
    fun ⟨_, hV, hEq⟩ ↦ hEq ▸ isLogEq_of_isModifiedBVP hV⟩
  rw [isLogEq_iff] at hG; obtain ⟨_, hneg, _, _, _, _⟩ := hG
  exact funext fun s ↦ (qOfV_vOfG (hneg s)).symm


/-! ### 2. Uniqueness of `(3.12)` up to Translation (Lemma 7) -/

/-- Every solution of `IsModifiedBVP` is continuous on $\mathbb{R}$. -/
lemma isModifiedBVP_continuous {V : ℝ → ℝ} (h : IsModifiedBVP V) : Continuous V := by
  rw [isModifiedBVP_iff] at h; obtain ⟨_, hV, _, _, _⟩ := h
  exact continuous_iff_continuousAt.mpr fun s ↦ (hV s).continuousAt

/-- Every solution of `IsModifiedBVP` has range equal to $(-\infty, -1)$. -/
lemma isModifiedBVP_range {V : ℝ → ℝ} (h : IsModifiedBVP V) : range V = Iio (-1) := by
  ext y
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ isModifiedBVP_lt_neg_one h s, fun hy ↦ ?_⟩
  have hcont : Continuous V := isModifiedBVP_continuous h
  have hanti : StrictAnti V := isModifiedBVP_strictAnti h
  rw [isModifiedBVP_iff] at h; obtain ⟨_, _, _, hbot, htop⟩ := h
  obtain ⟨a, ha⟩ := (hbot.eventually (Ioi_mem_nhds hy)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (eventually_lt_atBot y)).exists
  have hab : a ≤ b := le_of_not_gt fun hba ↦ by linarith [hanti hba, ha, hb]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨s, hs⟩

/-- Every value $y < -1$ is attained at a unique point by any `IsModifiedBVP` solution. -/
lemma existsUnique_eq_of_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V) {y : ℝ} (hy : y < -1) :
    ∃! s : ℝ, V s = y := by
  obtain ⟨s₀, hs₀⟩ : y ∈ range V := by rwa [isModifiedBVP_range h]
  exact ⟨s₀, hs₀, fun s hs ↦ (isModifiedBVP_strictAnti h).injective (hs.trans hs₀.symm)⟩

/-- Horizontal translation invariance of `IsModifiedBVP`. -/
theorem isModifiedBVP_shift {V : ℝ → ℝ} (h : IsModifiedBVP V) (s₀ : ℝ) :
    IsModifiedBVP (fun s ↦ V (s + s₀)) := by
  rw [isModifiedBVP_iff] at h ⊢; obtain ⟨V', hV, hV', hbot, htop⟩ := h
  refine ⟨fun s ↦ V' (s + s₀), fun s ↦ ?_, fun s ↦ ?_,
    hbot.comp (tendsto_atBot_add_const_right atBot s₀ tendsto_id),
    htop.comp (tendsto_atTop_add_const_right atTop s₀ tendsto_id)⟩
  · simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
      (hV (s + s₀)).comp s ((hasDerivAt_id s).add_const s₀)
  · simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
      (hV' (s + s₀)).comp s ((hasDerivAt_id s).add_const s₀)

/-- Any two solutions of `IsModifiedBVP` are related by a unique horizontal shift. -/
theorem existsUnique_shift_of_isModifiedBVP {V₁ V₂ : ℝ → ℝ}
    (h₁ : IsModifiedBVP V₁) (h₂ : IsModifiedBVP V₂) :
    ∃! s₀ : ℝ, ∀ s : ℝ, V₁ s = V₂ (s + s₀) := by
  obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_eq_of_isModifiedBVP h₂ (isModifiedBVP_lt_neg_one h₁ 0)
  have h₃ : IsModifiedBVP (fun s ↦ V₂ (s + s₀)) := isModifiedBVP_shift h₂ s₀
  refine ⟨s₀, fun s ↦ ?_, fun s₁ hs₁ ↦ huniq s₁ (by simpa only [zero_add] using (hs₁ 0).symm)⟩
  have hV₁_eq := (isModifiedBVP_eq_critSol_zero h₁).2 s
  have hV₃_eq := (isModifiedBVP_eq_critSol_zero h₃).2 s
  rw [zero_add, hs₀] at hV₃_eq; exact hV₁_eq.trans hV₃_eq.symm

/-! ### 3. Continuity, Strict Monotonicity, and Limits of `shootSlope` (Lemma 8) -/

private lemma neg_two_lt_neg_one : (-2 : ℝ) < -1 := by norm_num

/-- Horizontal shift $s(m)$ relating `critSol m` to the reference solution `critSol (-2)` for
$m < -1$, extended by $0$ for $m \ge -1$. -/
noncomputable def shiftOfM (m : ℝ) : ℝ :=
  if hm : m < -1 then
    Classical.choose (existsUnique_shift_of_isModifiedBVP (isModifiedBVP_critSol hm)
      (isModifiedBVP_critSol (by norm_num : (-2 : ℝ) < -1))).exists
  else 0

lemma shiftOfM_def :
    shiftOfM = fun m ↦ if hm : m < -1 then
      Classical.choose (existsUnique_shift_of_isModifiedBVP (isModifiedBVP_critSol hm)
        (isModifiedBVP_critSol (by norm_num : (-2 : ℝ) < -1))).exists
    else 0 := by rfl

lemma shiftOfM_apply_of_ge {m : ℝ} (hm : -1 ≤ m) : shiftOfM m = 0 := by
  rw [shiftOfM_def]; dsimp only; split_ifs with h
  · exact absurd h (not_lt.mpr hm)
  · rfl

@[simp]
lemma shiftOfM_neg_one : shiftOfM (-1) = 0 := shiftOfM_apply_of_ge le_rfl

lemma critSol_eq_critSol_neg_two_shift {m : ℝ} (hm : m < -1) (s : ℝ) :
    critSol m s = critSol (-2) (s + shiftOfM m) := by
  have hspec := Classical.choose_spec
    (existsUnique_shift_of_isModifiedBVP (isModifiedBVP_critSol hm)
      (isModifiedBVP_critSol (by norm_num : (-2 : ℝ) < -1))).exists
  have hshift : shiftOfM m = Classical.choose
      (existsUnique_shift_of_isModifiedBVP (isModifiedBVP_critSol hm)
        (isModifiedBVP_critSol (by norm_num : (-2 : ℝ) < -1))).exists := by
    rw [shiftOfM_def]; dsimp only; split_ifs; rfl
  rw [hshift]; exact hspec s

lemma critSol_neg_two_shiftOfM {m : ℝ} (hm : m < -1) :
    critSol (-2) (shiftOfM m) = m := by
  have h0 := critSol_eq_critSol_neg_two_shift hm 0
  rw [critSol_zero, zero_add] at h0
  exact h0.symm

@[simp]
lemma shiftOfM_neg_two : shiftOfM (-2) = 0 :=
  (strictAnti_critSol neg_two_lt_neg_one).injective
    ((critSol_neg_two_shiftOfM neg_two_lt_neg_one).trans (critSol_zero (-2)).symm)

lemma critVel_eq_critVel_neg_two_shift {m : ℝ} (hm : m < -1) (s : ℝ) :
    critVel m s = critVel (-2) (s + shiftOfM m) := by
  have hd₁ : HasDerivAt (critSol m) (critVel m s) s := hasDerivAt_critSol m s
  have hd₂ : HasDerivAt (fun u ↦ critSol (-2) (u + shiftOfM m))
      (critVel (-2) (s + shiftOfM m)) s := by
    simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
      (hasDerivAt_critSol (-2) (s + shiftOfM m)).comp s ((hasDerivAt_id s).add_const (shiftOfM m))
  rw [funext (critSol_eq_critSol_neg_two_shift hm)] at hd₁
  exact hd₁.unique hd₂

lemma shootSlope_eq_neg_critVel_shiftOfM {m : ℝ} (hm : m < -1) :
    shootSlope m = -critVel (-2) (shiftOfM m) := by
  have h0 := critVel_eq_critVel_neg_two_shift hm 0
  rw [critVel_zero, zero_add] at h0; linarith

lemma strictAntiOn_shiftOfM : StrictAntiOn shiftOfM (Iio (-1)) := by
  intro m₁ hm₁ m₂ hm₂ hm₁₂; by_contra hle
  have hanti := (strictAnti_critSol neg_two_lt_neg_one).antitone (not_lt.mp hle)
  rw [critSol_neg_two_shiftOfM hm₁, critSol_neg_two_shiftOfM hm₂] at hanti; linarith

lemma continuousAt_shiftOfM {m : ℝ} (hm : m < -1) : ContinuousAt shiftOfM m := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let s₀ : ℝ := shiftOfM m
  have ha : critSol (-2) (s₀ + ε / 2) < m := by
    rw [← critSol_neg_two_shiftOfM hm]
    exact strictAnti_critSol neg_two_lt_neg_one (by dsimp [s₀]; linarith)
  have hb : m < critSol (-2) (s₀ - ε / 2) := by
    rw [← critSol_neg_two_shiftOfM hm]
    exact strictAnti_critSol neg_two_lt_neg_one (by dsimp [s₀]; linarith)
  have hb_lt : critSol (-2) (s₀ - ε / 2) < -1 :=
    critSol_lt_neg_one neg_two_lt_neg_one (s₀ - ε / 2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ha hb)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hymem := hball hy
  have hy_lt : y < -1 := hymem.2.trans hb_lt
  have h1 : shiftOfM y < s₀ + ε / 2 := lt_of_not_ge fun hge ↦ by
    have hle := (strictAnti_critSol neg_two_lt_neg_one).antitone hge
    rw [critSol_neg_two_shiftOfM hy_lt] at hle; linarith [hymem.1]
  have h2 : s₀ - ε / 2 < shiftOfM y := lt_of_not_ge fun hle' ↦ by
    have hge := (strictAnti_critSol neg_two_lt_neg_one).antitone hle'
    rw [critSol_neg_two_shiftOfM hy_lt] at hge; linarith [hymem.2]
  rw [Real.dist_eq, abs_lt]; dsimp [s₀] at h1 h2; exact ⟨by linarith, by linarith⟩

lemma continuousOn_shiftOfM : ContinuousOn shiftOfM (Iio (-1)) :=
  fun _ hm ↦ (continuousAt_shiftOfM hm).continuousWithinAt

lemma tendsto_shiftOfM_neg_one_left : Tendsto shiftOfM (𝓝[<] (-1)) atBot := by
  rw [tendsto_atBot]; intro B
  filter_upwards [Ioo_mem_nhdsLT (critSol_lt_neg_one neg_two_lt_neg_one B)] with m hm
  refine le_of_not_gt fun hgt ↦ ?_
  have hle := (strictAnti_critSol neg_two_lt_neg_one).antitone hgt.le
  rw [critSol_neg_two_shiftOfM hm.2] at hle; linarith [hm.1]

lemma tendsto_shiftOfM_atBot : Tendsto shiftOfM atBot atTop := by
  rw [tendsto_atTop]; intro B
  have hB : critSol (-2) B < -1 := critSol_lt_neg_one neg_two_lt_neg_one B
  filter_upwards [eventually_le_atBot (critSol (-2) B)] with m hm
  refine le_of_not_gt fun hlt ↦ ?_
  have hgt := strictAnti_critSol neg_two_lt_neg_one hlt
  rw [critSol_neg_two_shiftOfM (hm.trans_lt hB)] at hgt; linarith

/-- Continuity of `shootSlope` at every $m < -1$. -/
lemma continuousAt_shootSlope_of_lt {m : ℝ} (hm : m < -1) : ContinuousAt shootSlope m :=
  ((continuous_critVel (-2)).neg.continuousAt.comp (continuousAt_shiftOfM hm)).congr
    (Filter.eventually_of_mem (Iio_mem_nhds hm) fun _ hx ↦
      (shootSlope_eq_neg_critVel_shiftOfM hx).symm)

/-- The critical shooting slope `shootSlope` is continuous on $(-\infty, -1)$. -/
theorem continuousOn_shootSlope : ContinuousOn shootSlope (Iio (-1)) :=
  fun _ hm ↦ (continuousAt_shootSlope_of_lt hm).continuousWithinAt

/-- The critical shooting slope `shootSlope` is strictly decreasing on $(-\infty, -1)$. -/
theorem strictAntiOn_shootSlope : StrictAntiOn shootSlope (Iio (-1)) := by
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  rw [shootSlope_eq_neg_critVel_shiftOfM hm₁, shootSlope_eq_neg_critVel_shiftOfM hm₂]
  exact neg_lt_neg (strictAnti_critVel neg_two_lt_neg_one (strictAntiOn_shiftOfM hm₁ hm₂ hm₁₂))

/-- Explicit strict monotonicity and positivity of the critical shooting slope:
for $m_1 < m_2 < -1$, $0 < n(m_2) < n(m_1)$. -/
theorem shootSlope_gt_of_lt {m₁ m₂ : ℝ} (hm₁₂ : m₁ < m₂) (hm₂ : m₂ < -1) :
    shootSlope m₂ < shootSlope m₁ ∧ 0 < shootSlope m₂ :=
  ⟨strictAntiOn_shootSlope (hm₁₂.trans hm₂) hm₂ hm₁₂, shootSlope_pos hm₂⟩

/-- For $m < -1$, the critical velocity `critVel m` tends to $0$ as $s \to -\infty$. -/
lemma tendsto_critVel_atBot {m : ℝ} (hm : m < -1) :
    Tendsto (critVel m) atBot (𝓝 0) := by
  have hlow : ∀ s : ℝ, critSol m (s + 1) - critSol m s ≤ critVel m s := fun s ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (critSol m) (critVel m)
      (by linarith : s < s + 1) (continuous_critSol m).continuousOn
      fun x _ ↦ hasDerivAt_critSol m x
    have hdiff : critVel m ξ = critSol m (s + 1) - critSol m s := by
      simpa [add_sub_cancel_left] using hslope
    linarith [strictAnti_critVel hm hξ.1]
  have hlim_sub : Tendsto (fun s ↦ critSol m (s + 1) - critSol m s) atBot (𝓝 0) := by
    have hshift : Tendsto (fun s ↦ critSol m (s + 1)) atBot (𝓝 (-1)) := by
      simpa only [Function.comp_def, id_eq] using
        (tendsto_critSol_atBot hm).comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)
    simpa using hshift.sub (tendsto_critSol_atBot hm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_sub tendsto_const_nhds hlow
    fun s ↦ (critVel_neg hm s).le

/-- As $m \to (-1)^-$, the critical shooting slope `shootSlope m` tends to $0$. -/
theorem tendsto_shootSlope_neg_one_left :
    Tendsto shootSlope (𝓝[<] (-1)) (𝓝 0) := by
  have hcomp : Tendsto (fun m ↦ -critVel (-2) (shiftOfM m)) (𝓝[<] (-1)) (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using
      ((tendsto_critVel_atBot neg_two_lt_neg_one).neg).comp tendsto_shiftOfM_neg_one_left
  exact hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hm ↦
    (shootSlope_eq_neg_critVel_shiftOfM hm).symm)

/-- Global continuity of `shootSlope` on $\mathbb{R}$. -/
theorem continuous_shootSlope : Continuous shootSlope := by
  rw [continuous_iff_continuousAt]; intro m
  rcases lt_trichotomy m (-1) with hlt | rfl | hgt
  · exact continuousAt_shootSlope_of_lt hlt
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hlt⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp tendsto_shootSlope_neg_one_left ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    by_cases hy1 : y < -1
    · simpa [shootSlope_apply_of_ge le_rfl] using hlt hy1 hy
    · rw [shootSlope_apply_of_ge (not_lt.mp hy1), shootSlope_apply_of_ge le_rfl, dist_self]
      exact hε
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦
        (shootSlope_apply_of_ge hy.le).symm)

/-- Exponential lower bound on `-critVel m s` for $m < -1$ and $s \ge 0$. -/
lemma neg_critVel_ge_shootSlope_mul_exp {m s : ℝ} (hm : m < -1) (hs : 0 ≤ s) :
    shootSlope m * Real.exp (3 * s) ≤ -critVel m s := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-3 * u) * critVel m u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.exp (-3 * u) * monopoleRHS (critSol m u)) u :=
    fun u ↦ (((hasDerivAt_id u).const_mul (-3)).exp.mul (hasDerivAt_critVel m u)).congr_deriv
      (by simp only [id_eq]; ring)
  have hg_anti : StrictAnti g := strictAnti_of_deriv_neg fun u ↦
    (hg_deriv u).deriv ▸ mul_neg_of_pos_of_neg (Real.exp_pos _)
      (monopoleRHS_lt_zero (critSol_lt_neg_one hm u))
  have hle : g s ≤ -shootSlope m := by simpa [g] using hg_anti.antitone hs
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (3 * s)).le
  have hcancel : g s * Real.exp (3 * s) = critVel m s := by
    dsimp [g]; rw [mul_comm (Real.exp (-3 * s)), mul_assoc, ← Real.exp_add]; simp
  linarith

/-- As $m \to -\infty$, the critical shooting slope `shootSlope m` diverges to $+\infty$. -/
theorem tendsto_shootSlope_atBot : Tendsto shootSlope atBot atTop := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (3 * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hlin : Tendsto (fun s : ℝ ↦ shootSlope (-2) * Real.exp (3 * s)) atTop atTop :=
    hexp.const_mul_atTop' (shootSlope_pos neg_two_lt_neg_one)
  have hvel : Tendsto (fun s : ℝ ↦ -critVel (-2) s) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun _ hs ↦
      neg_critVel_ge_shootSlope_mul_exp neg_two_lt_neg_one hs) hlin
  exact (hvel.comp tendsto_shiftOfM_atBot).congr'
    ((eventually_lt_atBot (-1 : ℝ)).mono fun _ hm ↦ (shootSlope_eq_neg_critVel_shiftOfM hm).symm)

/-- Joint continuity of `critSol` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_critSol_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ critSol p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ critSol p.1 p.2) =
    fun p : ℝ × ℝ ↦ shootSol p.1 (shootSlope p.1) (-p.2) from funext fun p ↦ critSol_apply p.1 p.2]
  exact continuous_shootSol.comp
    (continuous_snd.neg.prodMk (continuous_fst.prodMk (continuous_shootSlope.comp continuous_fst)))

/-- Joint continuity of `critSol` on $(-\infty, -1) \times \mathbb{R}$. -/
theorem continuousOn_critSol :
    ContinuousOn (fun p : ℝ × ℝ ↦ critSol p.1 p.2) (Iio (-1) ×ˢ univ) :=
  continuous_critSol_uncurry.continuousOn

/-- Joint continuity of `critVel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_critVel_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ critVel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ critVel p.1 p.2) =
    fun p : ℝ × ℝ ↦ -shootVel p.1 (shootSlope p.1) (-p.2) from
      funext fun p ↦ critVel_apply p.1 p.2]
  exact (continuous_shootVel.comp
    (continuous_snd.neg.prodMk
      (continuous_fst.prodMk (continuous_shootSlope.comp continuous_fst)))).neg

/-- Joint continuity of `critVel` on $(-\infty, -1) \times \mathbb{R}$. -/
theorem continuousOn_critVel :
    ContinuousOn (fun p : ℝ × ℝ ↦ critVel p.1 p.2) (Iio (-1) ×ˢ univ) :=
  continuous_critVel_uncurry.continuousOn

/-! ### 4. A Priori Positivity, Strict Monotonicity, and Reduction of `IsMonopoleBVP` -/

private lemma monotoneOn_of_hasDerivAt_nonneg {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ (hf x (interior_subset hx)).deriv ▸ hnn x (interior_subset hx)

private lemma antitoneOn_of_hasDerivAt_nonpos {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hnp : ∀ x ∈ s, f' x ≤ 0) : AntitoneOn f s := by
  have hmono : MonotoneOn (fun x ↦ -f x) s :=
    monotoneOn_of_hasDerivAt_nonneg hs (fun x hx ↦ (hf x hx).neg)
      fun x hx ↦ neg_nonneg.mpr (hnp x hx)
  exact fun _ ha _ hb hab ↦ neg_le_neg_iff.mp (hmono ha hb hab)

private lemma isMonopoleBVP_K_rel {g H₀ : ℝ} {K U K' : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (heqK : ∀ r > (0 : ℝ),
      K r * U r = -((1 - K r ^ 2) / (monopoleScale g H₀ ^ 3 * r ^ 2)) * K' r)
    {r : ℝ} (hr : 0 < r) :
    (1 - K r ^ 2) * K' r = -monopoleScale g H₀ ^ 3 * r ^ 2 * K r * U r := by
  have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
  have hden : monopoleScale g H₀ ^ 3 * r ^ 2 ≠ 0 := by positivity
  have h := heqK r hr
  field_simp [hden] at h
  linarith

private lemma isMonopoleBVP_apriori_aux {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    (∀ r > (0 : ℝ), 0 < K r ∧ K r < 1) ∧
      (∀ r > (0 : ℝ), 0 < U r ∧ U r < 1) ∧
      (∀ r > (0 : ℝ), deriv K r < 0 ∧ 0 < deriv U r) ∧
      StrictAntiOn K (Ioi 0) ∧ StrictMonoOn U (Ioi 0) := by
  rw [isMonopoleBVP_iff] at hBVP
  obtain ⟨K', U', hderiv, heq, hK0, hKinf, hU0, hUinf⟩ := hBVP
  let a : ℝ := monopoleScale g H₀
  have ha : 0 < a := monopoleScale_pos hg hH
  have hK_cont : ContinuousOn K (Ioi 0) :=
    fun r hr ↦ ((hderiv r hr).1).continuousAt.continuousWithinAt
  have hU_cont : ContinuousOn U (Ioi 0) :=
    fun r hr ↦ ((hderiv r hr).2).continuousAt.continuousWithinAt
  have hU_mono : MonotoneOn U (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) (fun r hr ↦ (hderiv r hr).2) fun r hr ↦ by
      rw [(heq r hr).2]
      change 0 ≤ (1 - K r ^ 2) ^ 2 / (a ^ 3 * r ^ 4)
      positivity
  have hU_bds01 : ∀ r > (0 : ℝ), 0 ≤ U r ∧ U r ≤ 1 := fun r hr ↦
    ⟨le_of_tendsto hU0 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ hx ↦
      hU_mono hx.1 hr hx.2.le),
      ge_of_tendsto hUinf ((eventually_ge_atTop r).mono fun _ hx ↦
        hU_mono hr (hr.trans_le hx) hx)⟩
  let w : ℝ → ℝ := fun x ↦ (1 - K x ^ 2) ^ 2
  have hw_deriv : ∀ r > (0 : ℝ),
      HasDerivAt w (4 * a ^ 3 * r ^ 2 * K r ^ 2 * U r) r := fun r hr ↦ by
    have hsq : HasDerivAt (fun x ↦ K x ^ 2) (2 * K r * K' r) r :=
      (((hderiv r hr).1).pow 2).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x ↦ 1 - K x ^ 2) (-(2 * K r * K' r)) r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_sub hsq).congr_deriv (by ring)
    have hrel : (1 - K r ^ 2) * K' r = -a ^ 3 * r ^ 2 * K r * U r :=
      isMonopoleBVP_K_rel hg hH (fun y hy ↦ (heq y hy).1) hr
    refine (h1.pow 2).congr_deriv ?_
    calc
      2 * (1 - K r ^ 2) ^ (2 - 1) * -(2 * K r * K' r)
          = -4 * K r * ((1 - K r ^ 2) * K' r) := by ring
      _ = -4 * K r * (-a ^ 3 * r ^ 2 * K r * U r) := by rw [hrel]
      _ = 4 * a ^ 3 * r ^ 2 * K r ^ 2 * U r := by ring
  have hw_mono : MonotoneOn w (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) hw_deriv fun r hr ↦ by
      have hUnn := (hU_bds01 r hr).1
      positivity
  have hU_pos : ∀ r > (0 : ℝ), 0 < U r := fun r₀ hr₀ ↦ by
    by_contra hle
    have hUr₀ : U r₀ = 0 := le_antisymm (not_lt.mp hle) (hU_bds01 r₀ hr₀).1
    let S : Set ℝ := {x : ℝ | 0 < x ∧ U x = 0}
    have hS_ne : S.Nonempty := ⟨r₀, hr₀, hUr₀⟩
    obtain ⟨B, hB⟩ := eventually_atTop.mp
      (hUinf.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hS_bdd : BddAbove S := ⟨B, fun x hx ↦
      le_of_not_gt fun hxB ↦ by linarith [hB x hxB.le, hx.2]⟩
    let Rstar : ℝ := sSup S
    have hRstar_pos : 0 < Rstar := hr₀.trans_le (le_csSup hS_bdd ⟨hr₀, hUr₀⟩)
    have hU_Ioo : ∀ x ∈ Ioo 0 Rstar, U x = 0 := fun x hx ↦ by
      obtain ⟨s, hsS, hxs⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hx.2
      exact le_antisymm ((hU_mono hx.1 hsS.1 hxs.le).trans_eq hsS.2) (hU_bds01 x hx.1).1
    have hU_Rstar : U Rstar = 0 := tendsto_nhds_unique
      (((hderiv Rstar hRstar_pos).2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hRstar_pos) fun x hx ↦ (hU_Ioo x hx).symm))
    have hw_Ioo : ∀ x ∈ Ioo 0 Rstar, w x = 0 := fun x hx ↦ by
      have hd0 : HasDerivAt U 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hU_Ioo y hy)
      have hU'0 : U' x = 0 := ((hderiv x hx.1).2).unique hd0
      rw [(heq x hx.1).2] at hU'0
      have hden : a ^ 3 * x ^ 4 ≠ 0 := by
        have hx_pos : 0 < x := hx.1
        positivity
      exact (div_eq_zero_iff.mp hU'0).resolve_right hden
    have hw_Rstar : w Rstar = 0 := tendsto_nhds_unique
      ((hw_deriv Rstar hRstar_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hRstar_pos) fun x hx ↦ (hw_Ioo x hx).symm))
    let R₁ : ℝ := max B Rstar + 1
    have hR₁ : Rstar < R₁ := by dsimp [R₁]; linarith [le_max_right B Rstar]
    let φ : ℝ → ℝ := fun x ↦ max (4 * a ^ 3 * x ^ 2 * K x ^ 2) (1 / (a ^ 3 * x ^ 4))
    have hsub_R : Icc Rstar R₁ ⊆ Ioi 0 := fun _ hx ↦ hRstar_pos.trans_le hx.1
    have hc1 : ContinuousOn (fun x ↦ 4 * a ^ 3 * x ^ 2 * K x ^ 2) (Icc Rstar R₁) :=
      (continuousOn_const.mul (continuousOn_pow 2)).mul ((hK_cont.mono hsub_R).pow 2)
    have hc2 : ContinuousOn (fun x ↦ 1 / (a ^ 3 * x ^ 4)) (Icc Rstar R₁) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 4)) fun x hx ↦ by
        have hx_pos : 0 < x := hsub_R hx; positivity
    obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR₁.le)
      (fun x hx ↦ (hc1 x hx).max (hc2 x hx))
    let M : ℝ := φ x₀
    let F : ℝ → ℝ := fun x ↦ Real.exp (-M * x) * (w x + U x)
    have hF_deriv : ∀ x ∈ Icc Rstar R₁, HasDerivAt F
        (Real.exp (-M * x) * (4 * a ^ 3 * x ^ 2 * K x ^ 2 * U x + U' x - M * (w x + U x))) x :=
      fun x hx ↦ (((hasDerivAt_id x).const_mul (-M)).exp.mul
        ((hw_deriv x (hsub_R hx)).fun_add (hderiv x (hsub_R hx)).2)).congr_deriv
        (by simp only [id_eq]; ring)
    have hF_anti : AntitoneOn F (Icc Rstar R₁) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Icc Rstar R₁) hF_deriv fun x hx ↦ by
        have hx_pos : 0 < x := hsub_R hx
        rw [(heq x hx_pos).2]
        have h1 := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (hx₀_max hx)) (hU_bds01 x hx_pos).1
        have h2 : w x / (a ^ 3 * x ^ 4) ≤ M * w x := by
          rw [div_eq_inv_mul, ← one_div]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hx₀_max hx)) (sq_nonneg _)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by dsimp [w, a] at h2 ⊢; linarith)
    have hFR₁ : F R₁ ≤ 0 := by
      simpa [F, hw_Rstar, hU_Rstar] using hF_anti ⟨le_rfl, hR₁.le⟩ ⟨hR₁.le, le_rfl⟩ hR₁.le
    have hsum_le : w R₁ + U R₁ ≤ 0 := nonpos_of_mul_nonpos_right hFR₁ (Real.exp_pos _)
    have hhalf : (1 / 2 : ℝ) < U R₁ := hB R₁ (by dsimp [R₁]; linarith [le_max_left B Rstar])
    linarith [sq_nonneg (1 - K R₁ ^ 2)]
  have hK2_lt : ∀ r > (0 : ℝ), K r ^ 2 < 1 := fun r hr ↦ by
    have hw_pos : ∀ r₁ > (0 : ℝ), 0 < w r₁ := fun r₁ hr₁ ↦ by
      by_contra hle
      have hwr₁ : w r₁ = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      have hU_anti : AntitoneOn U (Ioc 0 r₁) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Ioc 0 r₁) (fun x hx ↦ (hderiv x hx.1).2)
          fun x hx ↦ by
            have hw0 : (1 - K x ^ 2) ^ 2 = 0 :=
              le_antisymm ((hw_mono hx.1 hr₁ hx.2).trans_eq hwr₁) (sq_nonneg _)
            rw [(heq x hx.1).2, hw0, zero_div]
      have hU_const : ∀ x ∈ Ioo 0 r₁, U x = U r₁ := fun x hx ↦
        le_antisymm (hU_mono hx.1 hr₁ hx.2.le) (hU_anti ⟨hx.1, hx.2.le⟩ ⟨hr₁, le_rfl⟩ hx.2.le)
      have hUr₁_eq : U r₁ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₁) fun x hx ↦ (hU_const x hx).symm)) hU0
      exact (hU_pos r₁ hr₁).ne' hUr₁_eq
    have hne_one : ∀ x > (0 : ℝ), K x ^ 2 ≠ 1 := fun x hx hsq ↦
      (hw_pos x hx).ne' (by simp [w, hsq])
    by_contra hge
    have hgt : 1 < K r ^ 2 := lt_of_le_of_ne (not_lt.mp hge) (hne_one r hr).symm
    have hK2_inf : Tendsto (fun x ↦ K x ^ 2) atTop (𝓝 0) := by simpa using hKinf.pow 2
    obtain ⟨r₂, hr₂_lt, hr₂_ge⟩ :=
      ((hK2_inf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop r)).exists
    have hsub_r : Icc r r₂ ⊆ Ioi 0 := fun _ hx ↦ hr.trans_le hx.1
    have hc_K2 : ContinuousOn (fun x ↦ K x ^ 2) (Icc r r₂) := (hK_cont.mono hsub_r).pow 2
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hr₂_ge hc_K2 ⟨by linarith, hgt.le⟩
    exact hne_one c (hsub_r hc_mem) hc_eq
  have hK_bds : ∀ r > (0 : ℝ), 0 < K r ∧ K r < 1 := fun r hr ↦ by
    have hK_ne_zero : ∀ r₀ > (0 : ℝ), K r₀ ≠ 0 := fun r₀ hr₀ hKr₀ ↦ by
      have hK_zero_Ioo : ∀ α ∈ Ioo 0 r₀, K α = 0 := fun α hα ↦ by
        let ψ : ℝ → ℝ := fun x ↦ 2 * a ^ 3 * x ^ 2 * U x / (1 - K x ^ 2)
        have hsub_α : Icc α r₀ ⊆ Ioi 0 := fun _ hx ↦ hα.1.trans_le hx.1
        have hψ_cont : ContinuousOn ψ (Icc α r₀) :=
          (((continuousOn_const.mul (continuousOn_pow 2)).mul (hU_cont.mono hsub_α)).div
            (continuousOn_const.sub ((hK_cont.mono hsub_α).pow 2)) fun x hx ↦
              (sub_pos.mpr (hK2_lt x (hsub_α hx))).ne')
        obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hα.2.le) hψ_cont
        let M : ℝ := ψ x₀
        let G : ℝ → ℝ := fun x ↦ Real.exp (M * x) * K x ^ 2
        have hG_deriv : ∀ x ∈ Icc α r₀,
            HasDerivAt G (Real.exp (M * x) * (M - ψ x) * K x ^ 2) x := fun x hx ↦ by
          have hx_pos : 0 < x := hsub_α hx
          have h1K : 1 - K x ^ 2 ≠ 0 := (sub_pos.mpr (hK2_lt x hx_pos)).ne'
          have hrel : (1 - K x ^ 2) * K' x = -a ^ 3 * x ^ 2 * K x * U x :=
            isMonopoleBVP_K_rel hg hH (fun y hy ↦ (heq y hy).1) hx_pos
          have hK'_eq : K' x = -a ^ 3 * x ^ 2 * K x * U x / (1 - K x ^ 2) := by
            rw [eq_div_iff h1K, mul_comm, hrel]
          refine (((hasDerivAt_id x).const_mul M).exp.mul
            (((hderiv x hx_pos).1).pow 2)).congr_deriv ?_
          simp only [id_eq]; rw [hK'_eq]; dsimp [ψ]; ring
        have hG_mono : MonotoneOn G (Icc α r₀) :=
          monotoneOn_of_hasDerivAt_nonneg (convex_Icc α r₀) hG_deriv fun x hx ↦
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hx₀_max hx)))
              (sq_nonneg _)
        have hGα_le : G α ≤ 0 := by
          simpa [G, hKr₀] using hG_mono ⟨le_rfl, hα.2.le⟩ ⟨hα.2.le, le_rfl⟩ hα.2.le
        exact sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_right hGα_le (Real.exp_pos _)) (sq_nonneg _))
      have htend0 : Tendsto K (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun α hα ↦ (hK_zero_Ioo α hα).symm)
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend0 hK0
      norm_num at h01
    obtain ⟨r₁, hr₁_gt, hr₁_pos⟩ :=
      ((hK0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        self_mem_nhdsWithin).exists
    have hKr_pos : 0 < K r := by
      by_contra hle
      have hlt : K r < 0 := lt_of_le_of_ne (not_lt.mp hle) (hK_ne_zero r hr)
      rcases le_total r r₁ with hrr₁ | hr₁r
      · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hrr₁
          (hK_cont.mono fun _ hx ↦ hr.trans_le hx.1) ⟨hlt.le, by linarith⟩
        exact hK_ne_zero c (hr.trans_le hc_mem.1) hc_eq
      · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hr₁r
          (hK_cont.mono fun _ hx ↦ hr₁_pos.trans_le hx.1) ⟨hlt.le, by linarith⟩
        exact hK_ne_zero c (hr₁_pos.trans_le hc_mem.1) hc_eq
    exact ⟨hKr_pos, by nlinarith [hK2_lt r hr]⟩
  have hderiv_signs : ∀ r > (0 : ℝ), deriv K r < 0 ∧ 0 < deriv U r := fun r hr ↦ by
    have hK_pos := (hK_bds r hr).1
    have hU_p := hU_pos r hr
    have h1K : 0 < 1 - K r ^ 2 := sub_pos.mpr (hK2_lt r hr)
    have hrel : (1 - K r ^ 2) * K' r = -a ^ 3 * r ^ 2 * K r * U r :=
      isMonopoleBVP_K_rel hg hH (fun y hy ↦ (heq y hy).1) hr
    refine ⟨?_, ?_⟩
    · rw [((hderiv r hr).1).deriv]
      have hprod_neg : (1 - K r ^ 2) * K' r < 0 := by
        rw [hrel]; linarith [show 0 < a ^ 3 * r ^ 2 * K r * U r by positivity]
      by_contra hge; nlinarith [not_lt.mp hge]
    · rw [((hderiv r hr).2).deriv, (heq r hr).2]
      change 0 < (1 - K r ^ 2) ^ 2 / (a ^ 3 * r ^ 4); positivity
  have hK_anti : StrictAntiOn K (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hK_cont fun r hr ↦
      (hderiv_signs r (by rwa [interior_Ioi] at hr)).1
  have hU_smono : StrictMonoOn U (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hU_cont fun r hr ↦
      (hderiv_signs r (by rwa [interior_Ioi] at hr)).2
  have hU_bds : ∀ r > (0 : ℝ), 0 < U r ∧ U r < 1 := fun r hr ↦
    ⟨hU_pos r hr, (hU_smono hr (by linarith : 0 < r + 1) (by linarith)).trans_le
      (hU_bds01 (r + 1) (by linarith)).2⟩
  exact ⟨hK_bds, hU_bds, hderiv_signs, hK_anti, hU_smono⟩

/-- Strict positivity $U(r) > 0$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_U_pos {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    0 < U r := ((isMonopoleBVP_apriori_aux hg hH hBVP).2.1 r hr).1

/-- Strict bounds $0 < K(r) < 1$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_K_bounds {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    0 < K r ∧ K r < 1 := (isMonopoleBVP_apriori_aux hg hH hBVP).1 r hr

/-- Strict bound $K(r)^2 < 1$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_K_sq_lt_one {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    K r ^ 2 < 1 := by
  have hb := isMonopoleBVP_K_bounds hg hH hBVP hr; nlinarith [hb.1, hb.2]

/-- Strict bounds $0 < U(r) < 1$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_U_bounds {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    0 < U r ∧ U r < 1 := (isMonopoleBVP_apriori_aux hg hH hBVP).2.1 r hr

/-- Strict derivative sign $K'(r) < 0$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_deriv_K_neg {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    deriv K r < 0 := ((isMonopoleBVP_apriori_aux hg hH hBVP).2.2.1 r hr).1

/-- Strict derivative sign $U'(r) > 0$ for all $r > 0$ for any radial monopole solution. -/
theorem isMonopoleBVP_deriv_U_pos {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) {r : ℝ} (hr : 0 < r) :
    0 < deriv U r := ((isMonopoleBVP_apriori_aux hg hH hBVP).2.2.1 r hr).2

/-- Strict decrease of $K$ on $(0, \infty)$ for any radial monopole solution. -/
theorem isMonopoleBVP_strictAntiOn_K {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    StrictAntiOn K (Ioi 0) := (isMonopoleBVP_apriori_aux hg hH hBVP).2.2.2.1

/-- Strict increase of $U$ on $(0, \infty)$ for any radial monopole solution. -/
theorem isMonopoleBVP_strictMonoOn_U {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    StrictMonoOn U (Ioi 0) := (isMonopoleBVP_apriori_aux hg hH hBVP).2.2.2.2

/-- Transformation $V(s) = vOfG(2 \ln K(e^s / a))$ mapping a radial gauge profile $K$ to a
modified second-order profile on $\mathbb{R}$. -/
noncomputable def modifiedFromMonopole (g H₀ : ℝ) (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  vOfG (2 * Real.log (K (Real.exp s / monopoleScale g H₀)))

lemma modifiedFromMonopole_def (g H₀ : ℝ) (K : ℝ → ℝ) :
    modifiedFromMonopole g H₀ K =
      fun s ↦ vOfG (2 * Real.log (K (Real.exp s / monopoleScale g H₀))) := by rfl

@[simp, grind =]
lemma modifiedFromMonopole_apply (g H₀ : ℝ) (K : ℝ → ℝ) (s : ℝ) :
    modifiedFromMonopole g H₀ K s =
      vOfG (2 * Real.log (K (Real.exp s / monopoleScale g H₀))) := by
  rw [modifiedFromMonopole_def]

/-- Reduction of any radial monopole solution $(K, U)$ to a solution of `IsModifiedBVP`,
together with its explicit derivative, asymptotic slope at $+\infty$, and exact radial
inversion formulas on $(0, \infty)$. -/
theorem isModifiedBVP_of_isMonopoleBVP {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    let V := modifiedFromMonopole g H₀ K
    IsModifiedBVP V ∧
      (∀ s : ℝ, HasDerivAt V (-2 * Real.exp (3 * s) * U (Real.exp s / monopoleScale g H₀)) s) ∧
      Tendsto (fun s ↦ -deriv V s * Real.exp (-3 * s)) atTop (𝓝 2) ∧
      ∀ r > (0 : ℝ),
        K r = Real.exp (qOfV (V (Real.log (monopoleScale g H₀ * r))) / 2) ∧
        U r = -deriv V (Real.log (monopoleScale g H₀ * r)) /
          (2 * (monopoleScale g H₀ * r) ^ 3) := by
  intro V
  have hK_bds : ∀ r > (0 : ℝ), 0 < K r ∧ K r < 1 :=
    fun r hr ↦ isMonopoleBVP_K_bounds hg hH hBVP hr
  rw [isMonopoleBVP_iff] at hBVP
  obtain ⟨K', U', hderiv, heq, hK0, hKinf, _, hUinf⟩ := hBVP
  have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
  have ha_ne : monopoleScale g H₀ ≠ 0 := ha.ne'
  have hrs_pos : ∀ s : ℝ, 0 < Real.exp s / monopoleScale g H₀ :=
    fun s ↦ div_pos (Real.exp_pos s) ha
  have hexp3 : ∀ s : ℝ, Real.exp (3 * s) = Real.exp s ^ 3 := fun s ↦ by
    rw [show (3 : ℝ) * s = s + s + s by ring, Real.exp_add, Real.exp_add]; ring
  have hG_neg : ∀ s : ℝ, 2 * Real.log (K (Real.exp s / monopoleScale g H₀)) < 0 := fun s ↦
    by linarith [Real.log_neg (hK_bds _ (hrs_pos s)).1 (hK_bds _ (hrs_pos s)).2]
  have hexpG : ∀ s : ℝ, Real.exp (2 * Real.log (K (Real.exp s / monopoleScale g H₀))) =
      K (Real.exp s / monopoleScale g H₀) ^ 2 := fun s ↦ by
    rw [two_mul, Real.exp_add, Real.exp_log (hK_bds _ (hrs_pos s)).1, sq]
  have hV_deriv : ∀ s : ℝ,
      HasDerivAt V (-2 * Real.exp (3 * s) * U (Real.exp s / monopoleScale g H₀)) s := fun s ↦ by
    let rs : ℝ := Real.exp s / monopoleScale g H₀
    have hK_d : HasDerivAt (fun u ↦ K (Real.exp u / monopoleScale g H₀)) (K' rs * rs) s :=
      ((hderiv rs (hrs_pos s)).1).comp s ((Real.hasDerivAt_exp s).div_const (monopoleScale g H₀))
    have hK_ne : K rs ≠ 0 := (hK_bds rs (hrs_pos s)).1.ne'
    have hcomp : HasDerivAt V ((1 - Real.exp (2 * Real.log (K rs))) *
        (2 * (K' rs * rs / K rs))) s := by
      rw [show V = modifiedFromMonopole g H₀ K from rfl, modifiedFromMonopole_def]
      exact (hasDerivAt_vOfG _).comp s ((hK_d.log hK_ne).const_mul 2)
    have hrel := isMonopoleBVP_K_rel hg hH (fun y hy ↦ (heq y hy).1) (hrs_pos s)
    refine hcomp.congr_deriv ?_
    calc
      (1 - Real.exp (2 * Real.log (K rs))) * (2 * (K' rs * rs / K rs))
          = 2 * ((1 - K rs ^ 2) * K' rs) * rs / K rs := by
            rw [show rs = Real.exp s / monopoleScale g H₀ from rfl, hexpG s]; ring
      _ = 2 * (-monopoleScale g H₀ ^ 3 * rs ^ 2 * K rs * U rs) * rs / K rs := by
            rw [show rs = Real.exp s / monopoleScale g H₀ from rfl, hrel]
      _ = -2 * Real.exp (3 * s) * U (Real.exp s / monopoleScale g H₀) := by
            dsimp [rs] at hK_ne ⊢; rw [hexp3 s]; field_simp [hK_ne, ha_ne]
  let V' : ℝ → ℝ := fun s ↦ -2 * Real.exp (3 * s) * U (Real.exp s / monopoleScale g H₀)
  have hV'_deriv : ∀ s : ℝ, HasDerivAt V' (3 * V' s + monopoleRHS (V s)) s := fun s ↦ by
    have hexp_d : HasDerivAt (fun u ↦ -2 * Real.exp (3 * u)) (-6 * Real.exp (3 * s)) s :=
      (((hasDerivAt_id s).const_mul 3).exp.const_mul (-2)).congr_deriv (by simp only [id_eq]; ring)
    have hU_d : HasDerivAt (fun u ↦ U (Real.exp u / monopoleScale g H₀))
        (U' (Real.exp s / monopoleScale g H₀) * (Real.exp s / monopoleScale g H₀)) s :=
      ((hderiv _ (hrs_pos s)).2).comp s ((Real.hasDerivAt_exp s).div_const (monopoleScale g H₀))
    have hRHS : monopoleRHS (V s) =
        -2 * (1 - K (Real.exp s / monopoleScale g H₀) ^ 2) ^ 2 := by
      rw [show V s = vOfG (2 * Real.log (K (Real.exp s / monopoleScale g H₀))) from
        modifiedFromMonopole_apply g H₀ K s,
        monopoleRHS_of_lt (vOfG_lt_neg_one (hG_neg s)), qOfV_vOfG (hG_neg s), hexpG s]
    refine (hexp_d.mul hU_d).congr_deriv ?_
    rw [(heq _ (hrs_pos s)).2, hRHS]; dsimp [V']; rw [hexp3 s]; field_simp [ha_ne]; ring
  have hbot : Tendsto V atBot (𝓝 (-1)) := by
    have hr_bot : Tendsto (fun s ↦ Real.exp s / monopoleScale g H₀) atBot (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using Real.tendsto_exp_atBot.div_const (monopoleScale g H₀))
        (Filter.Eventually.of_forall hrs_pos)
    have hG_bot : Tendsto (fun s ↦ 2 * Real.log (K (Real.exp s / monopoleScale g H₀)))
        atBot (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one, mul_zero] using
        (((Real.continuousAt_log one_ne_zero).tendsto.comp (hK0.comp hr_bot)).const_mul 2)
    rw [show V = modifiedFromMonopole g H₀ K from rfl, modifiedFromMonopole_def]
    simpa only [Function.comp_def, vOfG_zero] using
      continuous_vOfG.continuousAt.tendsto.comp hG_bot
  have hr_top : Tendsto (fun s ↦ Real.exp s / monopoleScale g H₀) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const ha
  have htop : Tendsto V atTop atBot := by
    have hK_top : Tendsto (fun s ↦ K (Real.exp s / monopoleScale g H₀)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hKinf.comp hr_top)
        (Filter.Eventually.of_forall fun s ↦ (hK_bds _ (hrs_pos s)).1)
    have hG_top : Tendsto (fun s ↦ 2 * Real.log (K (Real.exp s / monopoleScale g H₀)))
        atTop atBot := (Real.tendsto_log_nhdsGT_zero.comp hK_top).const_mul_atBot (by norm_num)
    rw [show V = modifiedFromMonopole g H₀ K from rfl, modifiedFromMonopole_def]
    simpa only [Function.comp_def] using tendsto_vOfG_atBot.comp hG_top
  have hMod : IsModifiedBVP V := isModifiedBVP_iff.mpr ⟨V', hV_deriv, hV'_deriv, hbot, htop⟩
  have hslope_top : Tendsto (fun s ↦ -deriv V s * Real.exp (-3 * s)) atTop (𝓝 2) := by
    have hcongr : (fun s ↦ -deriv V s * Real.exp (-3 * s)) =
        fun s ↦ 2 * U (Real.exp s / monopoleScale g H₀) := funext fun s ↦ by
      rw [(hV_deriv s).deriv]
      calc
        -(-2 * Real.exp (3 * s) * U (Real.exp s / monopoleScale g H₀)) * Real.exp (-3 * s)
            = 2 * U (Real.exp s / monopoleScale g H₀) *
                (Real.exp (3 * s) * Real.exp (-3 * s)) := by ring
        _ = 2 * U (Real.exp s / monopoleScale g H₀) := by rw [← Real.exp_add]; simp
    rw [hcongr]
    simpa only [Function.comp_def, mul_one] using (hUinf.comp hr_top).const_mul 2
  refine ⟨hMod, hV_deriv, hslope_top, fun r hr ↦ ?_⟩
  have har_pos : 0 < monopoleScale g H₀ * r := mul_pos ha hr
  let s : ℝ := Real.log (monopoleScale g H₀ * r)
  have hexps_div : Real.exp s / monopoleScale g H₀ = r := by
    dsimp [s]; rw [Real.exp_log har_pos, mul_div_cancel_left₀ r ha_ne]
  constructor
  · have hVs : V s = vOfG (2 * Real.log (K r)) := by
      change modifiedFromMonopole g H₀ K s = _; rw [modifiedFromMonopole_apply, hexps_div]
    have hlog_neg : 2 * Real.log (K r) < 0 := by
      linarith [Real.log_neg (hK_bds r hr).1 (hK_bds r hr).2]
    change K r = Real.exp (qOfV (V s) / 2)
    rw [hVs, qOfV_vOfG hlog_neg, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (hK_bds r hr).1]
  · change U r = -deriv V s / (2 * (monopoleScale g H₀ * r) ^ 3)
    rw [(hV_deriv s).deriv, hexps_div, hexp3 s, Real.exp_log har_pos]
    have hden_ne : 2 * (monopoleScale g H₀ * r) ^ 3 ≠ 0 := by positivity
    field_simp [hden_ne]

/-- Uniqueness of radial monopole solutions on $(0, \infty)$: any two solutions of
`IsMonopoleBVP g H₀` coincide at every $r > 0$. -/
theorem eq_on_Ioi_of_isMonopoleBVP {g H₀ : ℝ} {K₁ U₁ K₂ U₂ : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀)
    (h₁ : IsMonopoleBVP g H₀ K₁ U₁) (h₂ : IsMonopoleBVP g H₀ K₂ U₂) :
    ∀ r > (0 : ℝ), K₁ r = K₂ r ∧ U₁ r = U₂ r := by
  obtain ⟨hMod₁, hV₁_d, hlim₁, hrec₁⟩ := isModifiedBVP_of_isMonopoleBVP hg hH h₁
  obtain ⟨hMod₂, hV₂_d, hlim₂, hrec₂⟩ := isModifiedBVP_of_isMonopoleBVP hg hH h₂
  let V₁ : ℝ → ℝ := modifiedFromMonopole g H₀ K₁
  let V₂ : ℝ → ℝ := modifiedFromMonopole g H₀ K₂
  obtain ⟨s₀, hs₀, _⟩ := existsUnique_shift_of_isModifiedBVP hMod₁ hMod₂
  have hd_shift : ∀ s : ℝ, deriv V₁ s = deriv V₂ (s + s₀) := fun s ↦ by
    have hd₁ : HasDerivAt (fun u ↦ V₂ (u + s₀))
        (-2 * Real.exp (3 * s) * U₁ (Real.exp s / monopoleScale g H₀)) s :=
      (hV₁_d s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (hs₀ u).symm)
    have hd₂ : HasDerivAt (fun u ↦ V₂ (u + s₀))
        (-2 * Real.exp (3 * (s + s₀)) * U₂ (Real.exp (s + s₀) / monopoleScale g H₀)) s := by
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
        (hV₂_d (s + s₀)).comp s ((hasDerivAt_id s).add_const s₀)
    rw [(hV₁_d s).deriv, (hV₂_d (s + s₀)).deriv]
    exact hd₁.unique hd₂
  have hlim_shift :
      Tendsto (fun s ↦ -deriv V₁ s * Real.exp (-3 * s)) atTop
        (𝓝 (2 * Real.exp (3 * s₀))) := by
    have hcongr : (fun s ↦ -deriv V₁ s * Real.exp (-3 * s)) =
        fun s ↦ (-deriv V₂ (s + s₀) * Real.exp (-3 * (s + s₀))) * Real.exp (3 * s₀) := by
      funext s
      rw [hd_shift s, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hcongr]
    exact (hlim₂.comp (tendsto_atTop_add_const_right atTop s₀ tendsto_id)).mul_const
      (Real.exp (3 * s₀))
  have hexp_eq : (2 : ℝ) = 2 * Real.exp (3 * s₀) := tendsto_nhds_unique hlim₁ hlim_shift
  have hexp_zero : Real.exp (3 * s₀) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  have hs₀_zero : s₀ = 0 := by linarith [Real.exp_injective hexp_zero]
  have hV_eq : V₁ = V₂ := funext fun s ↦ by simpa only [hs₀_zero, add_zero] using hs₀ s
  intro r hr
  obtain ⟨hK₁, hU₁⟩ := hrec₁ r hr
  obtain ⟨hK₂, hU₂⟩ := hrec₂ r hr
  rw [hK₁, hK₂, hU₁, hU₂]
  simp only [show modifiedFromMonopole g H₀ K₁ = V₁ from rfl,
    show modifiedFromMonopole g H₀ K₂ = V₂ from rfl, hV_eq, and_self]

/-- Every radial monopole solution `(K, U)` yields a solution `Kτ(τ) = K(τ / a)` of the repaired
combined second-order radial equation `(3.1)` on $\tau \in (0, \infty)$. -/
theorem isCombinedRadialEq_of_isMonopoleBVP {g H₀ : ℝ} {K U : ℝ → ℝ}
    (hg : 0 < g) (hH : 0 < H₀) (hBVP : IsMonopoleBVP g H₀ K U) :
    IsCombinedRadialEq (fun τ ↦ K (τ / monopoleScale g H₀)) := by
  have hK_bds : ∀ r > (0 : ℝ), 0 < K r ∧ K r < 1 :=
    fun r hr ↦ isMonopoleBVP_K_bounds hg hH hBVP hr
  rw [isMonopoleBVP_iff] at hBVP
  obtain ⟨K', U', hderiv, heq, hK0, hKinf, -, -⟩ := hBVP
  set a : ℝ := monopoleScale g H₀
  have ha : 0 < a := monopoleScale_pos hg hH
  have ha_ne : a ≠ 0 := ha.ne'
  refine ⟨fun τ ↦ K' (τ / a) / a, fun τ hτ ↦ hK_bds (τ / a) (div_pos hτ ha),
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, ?_, ?_⟩
  · have hd := (hderiv (τ / a) (div_pos hτ ha)).1
    have hdiv : HasDerivAt (fun x ↦ x / a) (1 / a) τ := (hasDerivAt_id τ).div_const a
    exact (hd.comp τ hdiv).congr_deriv (by ring)
  · have hτa : 0 < τ / a := div_pos hτ ha
    have hU_d : HasDerivAt (fun x ↦ -U (x / a)) (-(U' (τ / a) * (1 / a))) τ := by
      have hdiv : HasDerivAt (fun x ↦ x / a) (1 / a) τ := (hasDerivAt_id τ).div_const a
      exact ((hderiv (τ / a) hτa).2.comp τ hdiv).fun_neg
    have hev : (fun x ↦ -U (x / a)) =ᶠ[𝓝 τ]
        fun x ↦ ((1 - K (x / a) ^ 2) / (x ^ 2 * K (x / a))) * (K' (x / a) / a) := by
      filter_upwards [Ioi_mem_nhds hτ] with x hx
      have hx_pos : 0 < x := hx
      have hxa : 0 < x / a := div_pos hx_pos ha
      have hK_pos : 0 < K (x / a) := (hK_bds (x / a) hxa).1
      have hKU := (heq (x / a) hxa).1
      have hx_div : a ^ 3 * (x / a) ^ 2 = a * x ^ 2 := by field_simp [ha_ne]
      rw [hx_div] at hKU
      have hden1 : a * x ^ 2 ≠ 0 := by positivity
      have hden2 : x ^ 2 * K (x / a) * a ≠ 0 := by positivity
      have hKU1 : a * x ^ 2 * K (x / a) * U (x / a) = -((1 - K (x / a) ^ 2) * K' (x / a)) := by
        calc
          a * x ^ 2 * K (x / a) * U (x / a)
              = (a * x ^ 2) * (K (x / a) * U (x / a)) := by ring
          _ = (a * x ^ 2) * (-((1 - K (x / a) ^ 2) / (a * x ^ 2)) * K' (x / a)) := by rw [hKU]
          _ = -((1 - K (x / a) ^ 2) * K' (x / a)) := by field_simp [hden1]
      field_simp [hden2]
      linarith
    refine (hU_d.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [(heq (τ / a) hτa).2]
    field_simp [ha_ne, hτ.ne']
  · have hdiv0 : Tendsto (fun τ : ℝ ↦ τ / a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun τ : ℝ ↦ τ / a) (𝓝 0) (𝓝 (0 / a)) :=
          (continuous_id.div_const a).continuousAt.tendsto
        rw [zero_div] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact div_pos (mem_Ioi.mp hτ) ha
    exact hK0.comp hdiv0
  · exact hKinf.comp (tendsto_id.atTop_div_const ha)

end Papers.arxiv_1003_1441
