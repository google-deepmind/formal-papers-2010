module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aaron Bailey, "Sampling and
   Recovery of Multidimensional Bandlimited Functions via Frames", arXiv:1009.2043,
   https://arxiv.org/abs/1009.2043. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2043.Section6b

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 6 (Part 3): Uniqueness and Asymptotics of the Sun–Zhou Root (Theorem 6.3)

Formalizes Theorem 6.3 (`main.tex:740–743`) from Section 6 (`\label{S:5}`, lines 739–746) of
Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
Frames*, `arXiv:1009.2043`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-1009.2043».existsUnique_sunZhouRoot`: for every dimension `d ≥ 2`, there exists a
  unique `x_d ∈ (0, 1/4)` satisfying `sunZhouBound d x_d = 1` (`main.tex:739–741`; for `d = 1`,
  `sunZhou_bound_lt_one_finOne` in `Section6b` shows no root exists in `(0, 1/4)`).
* `Papers.«arxiv-1009.2043».sunZhouRoot`: the unique root `x_d ∈ (0, 1/4)` for `d ≥ 2`.
* `Papers.«arxiv-1009.2043».tendsto_sunZhouRoot_asymptotic`: **Theorem 6.3** (`main.tex:740–743`),
  `lim_{d → ∞} (x_d - ln 2 / (π d)) / ((ln 2)^2 / (12 π d^2)) = 1`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_1009_2043

section SunZhouRootAsymptotics

private noncomputable def szG1 (u : ℝ) : ℝ :=
  1 - Real.cos u + Real.sin u + Real.sinc u

private lemma continuous_szG1 : Continuous szG1 := by
  unfold szG1
  exact ((continuous_const.sub Real.continuous_cos).add Real.continuous_sin).add
    Real.continuous_sinc

private lemma sin_sub_mul_cos_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u - u * Real.cos u ≤ u ^ 2 / 2 := by
  have hn := nonneg_of_deriv_nonneg_Icc hu
    (f := fun t ↦ t ^ 2 / 2 - (Real.sin t - t * Real.cos t))
    (f' := fun t ↦ t * (1 - Real.sin t)) (by simp)
    (fun x _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
          (1 * Real.cos x - x * Real.sin x) x :=
        ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x)).congr_deriv (by dsimp only [id]; ring)
      exact (hd1.sub ((Real.hasDerivAt_sin x).sub hd2)).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg hx.1 (sub_nonneg.mpr (Real.sin_le_one x))) ⟨hu, le_rfl⟩
  linarith

private lemma strictMonoOn_szG1 : StrictMonoOn szG1 (Set.Icc 0 (Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 4)) continuous_szG1.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx₀, hx₁⟩ := hx
  have heq : szG1 =ᶠ[𝓝 x] fun t ↦ 1 - Real.cos t + Real.sin t + Real.sin t / t := by
    filter_upwards [Ioi_mem_nhds hx₀] with t ht
    simp [szG1, Real.sinc_of_ne_zero (ne_of_gt ht)]
  have hd : HasDerivAt szG1
      (Real.sin x + Real.cos x + (Real.cos x * x - Real.sin x * 1) / x ^ 2) x := by
    have hd_main := ((((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).add
      (Real.hasDerivAt_sin x)).add
      ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx₀.ne')).congr_of_eventuallyEq heq
    exact hd_main.congr_deriv (by dsimp only [id]; ring)
  rw [hd.deriv]
  have hdiv_ge : -(1 / 2 : ℝ) ≤ (Real.cos x * x - Real.sin x * 1) / x ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx₀)]
    linarith [sin_sub_mul_cos_le_sq_div_two hx₀.le]
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx₀.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hx₁
  rw [Real.cos_pi_div_four] at hcos_gt
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx₀ (by linarith [Real.pi_pos])
  linarith

private lemma strictMonoOn_szDiff {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun u : ℝ ↦ szG1 u ^ d - Real.sinc u ^ d) (Set.Icc 0 (Real.pi / 4)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hd_ne : d ≠ 0 := by omega
  have hg1_0 : szG1 0 = 1 := by simp [szG1]
  have hg1_ge1 : 1 ≤ szG1 u₁ := by
    rcases eq_or_lt_of_le hu₁.1 with rfl | hpos
    · rw [hg1_0]
    · exact hg1_0 ▸ (strictMonoOn_szG1 ⟨le_rfl, by positivity⟩ hu₁ hpos).le
  have hg1_lt : szG1 u₁ ^ d < szG1 u₂ ^ d :=
    pow_lt_pow_left₀ (strictMonoOn_szG1 hu₁ hu₂ hlt) (by linarith) hd_ne
  have hsinc_pos : 0 < Real.sinc (Real.pi / 4) := by
    rw [Real.sinc_of_ne_zero (by positivity)]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      (by positivity)
  have hsinc_u2_nn : 0 ≤ Real.sinc u₂ :=
    hsinc_pos.le.trans (sinc_le_sinc_of_abs_le (by rw [abs_of_nonneg hu₂.1]; exact hu₂.2)
      (by linarith [Real.pi_pos]))
  have hsinc_le : Real.sinc u₂ ^ d ≤ Real.sinc u₁ ^ d :=
    pow_le_pow_left₀ hsinc_u2_nn
      (sinc_le_sinc_of_abs_le (by rw [abs_of_nonneg hu₁.1]; exact hlt.le)
        (hu₂.2.trans (by linarith [Real.pi_pos]))) d
  linarith

private lemma one_lt_one_add_pow_sub_pow {s : ℝ} (hs : 0 < s) :
    ∀ {d : ℕ}, 2 ≤ d → 1 < (1 + s) ^ d - s ^ d
  | 0, hd => absurd hd (by omega)
  | 1, hd => absurd hd (by omega)
  | 2, _ => by nlinarith
  | d + 3, _ => by
      have ih := one_lt_one_add_pow_sub_pow hs (d := d + 2) (by omega)
      have h_id : (1 + s) ^ (d + 3) - s ^ (d + 3) =
          (1 + s) * ((1 + s) ^ (d + 2) - s ^ (d + 2)) + s ^ (d + 2) := by
        have h1 : (1 + s) ^ (d + 3) = (1 + s) * (1 + s) ^ (d + 2) := pow_succ' (1 + s) (d + 2)
        have h2 : s ^ (d + 3) = s * s ^ (d + 2) := pow_succ' s (d + 2)
        rw [h1, h2]; ring
      rw [h_id]
      have hsp : 0 < s ^ (d + 2) := pow_pos hs (d + 2)
      nlinarith

/-- **Theorem 6.3 (Existence and Uniqueness)** (`main.tex:739–741`): for every dimension `d ≥ 2`,
there exists a unique `x_d ∈ (0, 1/4)` such that `sunZhouBound d x_d = 1`. -/
theorem existsUnique_sunZhouRoot {d : ℕ} (hd : 2 ≤ d) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ sunZhouBound d x = 1 := by
  let F : ℝ → ℝ := fun u ↦ szG1 u ^ d - Real.sinc u ^ d
  have hF_cont : ContinuousOn F (Set.Icc 0 (Real.pi / 4)) :=
    ((continuous_szG1.pow d).sub (Real.continuous_sinc.pow d)).continuousOn
  have hF_mono : StrictMonoOn F (Set.Icc 0 (Real.pi / 4)) := strictMonoOn_szDiff (by omega)
  have hF0 : F 0 = 0 := by dsimp only [F, szG1]; simp
  have hsinc_pi4 : 0 < Real.sinc (Real.pi / 4) := by
    rw [Real.sinc_of_ne_zero (by positivity)]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      (by positivity)
  have hg1_pi4 : szG1 (Real.pi / 4) = 1 + Real.sinc (Real.pi / 4) := by
    dsimp only [szG1]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hF_pi4 : 1 < F (Real.pi / 4) := by
    dsimp only [F]
    rw [hg1_pi4]
    exact one_lt_one_add_pow_sub_pow hsinc_pi4 hd
  have hmem : (1 : ℝ) ∈ Set.Icc (F 0) (F (Real.pi / 4)) := ⟨by linarith, hF_pi4.le⟩
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 4) hF_cont hmem
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1 fun h ↦ by subst h; linarith
  have hu₀_lt : u₀ < Real.pi / 4 := lt_of_le_of_ne hu₀_mem.2 fun h ↦ by subst h; linarith
  let x₀ : ℝ := u₀ / Real.pi
  have hx₀_pos : 0 < x₀ := div_pos hu₀_pos Real.pi_pos
  have hx₀_lt : x₀ < 1 / 4 := by
    dsimp only [x₀]
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have hpi_x₀ : Real.pi * x₀ = u₀ := mul_div_cancel₀ u₀ Real.pi_ne_zero
  refine ⟨x₀, ⟨⟨hx₀_pos, hx₀_lt⟩, ?_⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  · rw [sunZhouBound_eq_sinc d hx₀_pos.ne', hpi_x₀]
    exact hu₀_eq
  · have hy_u : Real.pi * y ∈ Set.Icc 0 (Real.pi / 4) :=
      ⟨mul_nonneg Real.pi_pos.le hy_mem.1.le, by nlinarith [Real.pi_pos, hy_mem.2]⟩
    have hFy : F (Real.pi * y) = F u₀ := by
      rw [hu₀_eq, ← hy_eq, sunZhouBound_eq_sinc d hy_mem.1.ne']
      rfl
    have heq_u : Real.pi * y = u₀ := hF_mono.injOn hy_u hu₀_mem hFy
    dsimp only [x₀]
    rw [← heq_u, mul_div_cancel_left₀ y Real.pi_ne_zero]

/-- The unique root `x_d ∈ (0, 1/4)` of `sunZhouBound d x_d = 1` for `d ≥ 2` (and `0` for `d < 2`)
(`main.tex:739–741`). -/
def sunZhouRoot (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then Classical.choose (existsUnique_sunZhouRoot hd) else 0

theorem sunZhouRoot_spec {d : ℕ} (hd : 2 ≤ d) :
    sunZhouRoot d ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ sunZhouBound d (sunZhouRoot d) = 1 := by
  simp only [sunZhouRoot, hd, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_sunZhouRoot hd)).1

/-- Strict sign dichotomy around `sunZhouRoot d` (`main.tex:739`): for `d ≥ 2` and
`L ∈ (0, 1/4)`, `sunZhouBound d L < 1 ↔ L < sunZhouRoot d`. -/
theorem sunZhouBound_lt_one_iff_lt_sunZhouRoot {d : ℕ} (hd : 2 ≤ d) {L : ℝ}
    (hL : L ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    sunZhouBound d L < 1 ↔ L < sunZhouRoot d := by
  obtain ⟨hr_mem, hr_eq⟩ := sunZhouRoot_spec hd
  have hmono := strictMonoOn_szDiff (d := d) (by omega)
  have hL_u : Real.pi * L ∈ Set.Icc 0 (Real.pi / 4) :=
    ⟨mul_nonneg Real.pi_pos.le hL.1.le, by nlinarith [Real.pi_pos, hL.2]⟩
  have hr_u : Real.pi * sunZhouRoot d ∈ Set.Icc 0 (Real.pi / 4) :=
    ⟨mul_nonneg Real.pi_pos.le hr_mem.1.le, by nlinarith [Real.pi_pos, hr_mem.2]⟩
  have h1 : sunZhouBound d L = szG1 (Real.pi * L) ^ d - Real.sinc (Real.pi * L) ^ d :=
    sunZhouBound_eq_sinc d hL.1.ne'
  have h2 : szG1 (Real.pi * sunZhouRoot d) ^ d - Real.sinc (Real.pi * sunZhouRoot d) ^ d = 1 := by
    rw [← hr_eq, sunZhouBound_eq_sinc d hr_mem.1.ne']; rfl
  rw [h1, ← h2, hmono.lt_iff_lt hL_u hr_u]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

private lemma trig_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    (1 - u ^ 2 / 2 ≤ Real.cos u ∧ Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24) ∧
    (u - u ^ 3 / 6 ≤ Real.sin u ∧ Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120) ∧
    (1 - u ^ 2 / 6 ≤ Real.sinc u ∧ Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120) := by
  have hcos_low : 1 - u ^ 2 / 2 ≤ Real.cos u := by
    have hn := nonneg_of_deriv_nonneg_Icc hu (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t ↦ t - Real.sin t) (by simp)
      (fun x _ ↦ ((Real.hasDerivAt_cos x).sub
        (((hasDerivAt_const x (1 : ℝ)).sub
          ((hasDerivAt_pow 2 x).div_const 2)))).congr_deriv (by ring))
      (fun x hx ↦ sub_nonneg.mpr (Real.sin_le hx.1)) ⟨hu, le_rfl⟩
    linarith
  have hsin_low_all : ∀ x ∈ Set.Icc 0 u, x - x ^ 3 / 6 ≤ Real.sin x := fun x hx ↦ by
    have hn := nonneg_of_deriv_nonneg_Icc hx.1 (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by simp)
      (fun t _ ↦ ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      (fun t ht ↦ by
        have hc := nonneg_of_deriv_nonneg_Icc ht.1 (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2))
          (f' := fun s ↦ s - Real.sin s) (by simp)
          (fun s _ ↦ ((Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s (1 : ℝ)).sub
              ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring))
          (fun s hs ↦ sub_nonneg.mpr (Real.sin_le hs.1)) ⟨ht.1, le_rfl⟩
        linarith) ⟨hx.1, le_rfl⟩
    linarith
  have hsin_low : u - u ^ 3 / 6 ≤ Real.sin u := hsin_low_all u ⟨hu, le_rfl⟩
  have hcos_high_all : ∀ x ∈ Set.Icc 0 u, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx ↦ by
    have hn := nonneg_of_deriv_nonneg_Icc hx.1
      (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by simp)
      (fun t _ ↦ (((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))).congr_deriv (by ring))
      (fun t ht ↦ sub_nonneg.mpr (hsin_low_all t ⟨ht.1, ht.2.trans hx.2⟩)) ⟨hx.1, le_rfl⟩
    linarith
  have hcos_high : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := hcos_high_all u ⟨hu, le_rfl⟩
  have hsin_high : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
    have hn := nonneg_of_deriv_nonneg_Icc hu
      (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
      (fun t _ ↦ (((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t))).congr_deriv (by ring))
      (fun t ht ↦ sub_nonneg.mpr (hcos_high_all t ht)) ⟨hu, le_rfl⟩
    linarith
  have hsinc : 1 - u ^ 2 / 6 ≤ Real.sinc u ∧ Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp
    · rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos, div_le_iff₀ hpos]
      exact ⟨by linarith, by linarith⟩
  exact ⟨⟨hcos_low, hcos_high⟩, ⟨hsin_low, hsin_high⟩, hsinc⟩

private lemma log_one_add_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  constructor
  · have hn := nonneg_of_deriv_nonneg_Icc ht
      (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2))
      (f' := fun x ↦ x ^ 2 / (1 + x)) (by simp)
      (fun x hx ↦ by
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_id x).const_add 1).log hpos.ne'
        have hd2 := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
        exact (hd1.sub hd2).congr_deriv
          (by dsimp only [id, Pi.add_apply, Pi.sub_apply]; field_simp [hpos.ne']; ring))
      (fun x hx ↦ div_nonneg (sq_nonneg x) (by linarith [hx.1])) ⟨ht, le_rfl⟩
    linarith
  · have hn := nonneg_of_deriv_nonneg_Icc ht
      (f := fun x ↦ (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x))
      (f' := fun x ↦ x ^ 3 / (1 + x)) (by simp)
      (fun x hx ↦ by
        have hpos : 0 < 1 + x := by linarith [hx.1]
        have hd1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 3)
        have hd2 := ((hasDerivAt_id x).const_add 1).log hpos.ne'
        exact (hd1.sub hd2).congr_deriv
          (by dsimp only [id, Pi.add_apply, Pi.sub_apply]; field_simp [hpos.ne']; ring))
      (fun x hx ↦ div_nonneg (pow_nonneg hx.1 3) (by linarith [hx.1])) ⟨ht, le_rfl⟩
    linarith

private lemma log_one_sub_bounds {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    -r - r ^ 2 ≤ Real.log (1 - r) ∧ Real.log (1 - r) ≤ -r := by
  constructor
  · have hn := nonneg_of_deriv_nonneg_Icc hr₀
      (f := fun x ↦ Real.log (1 - x) - (-x - x ^ 2))
      (f' := fun x ↦ x * (1 - 2 * x) / (1 - x)) (by simp)
      (fun x hx ↦ by
        have hpos : 0 < 1 - x := by linarith [hx.2, hr₁]
        have hd1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hpos.ne'
        have hd2 := (hasDerivAt_id x).neg.sub (hasDerivAt_pow 2 x)
        exact (hd1.sub hd2).congr_deriv
          (by dsimp only [id, Pi.sub_apply, Pi.neg_apply]; field_simp [hpos.ne']; ring))
      (fun x hx ↦ div_nonneg (mul_nonneg hx.1 (by linarith [hx.2, hr₁]))
        (by linarith [hx.2, hr₁])) ⟨hr₀, le_rfl⟩
    linarith
  · have hn := nonneg_of_deriv_nonneg_Icc hr₀
      (f := fun x ↦ -x - Real.log (1 - x))
      (f' := fun x ↦ x / (1 - x)) (by simp)
      (fun x hx ↦ by
        have hpos : 0 < 1 - x := by linarith [hx.2, hr₁]
        have hd1 := (hasDerivAt_id x).neg
        have hd2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hpos.ne'
        exact (hd1.sub hd2).congr_deriv
          (by dsimp only [id, Pi.sub_apply, Pi.neg_apply]; field_simp [hpos.ne']; ring))
      (fun x hx ↦ div_nonneg hx.1 (by linarith [hx.2, hr₁])) ⟨hr₀, le_rfl⟩
    linarith

private lemma log_one_add_exp_neg_bounds {s : ℝ} (hs : 0 ≤ s) :
    Real.log 2 - s / 2 ≤ Real.log (1 + Real.exp (-s)) ∧
      Real.log (1 + Real.exp (-s)) ≤ Real.log 2 - s / 2 + s ^ 2 / 8 := by
  have hd_log : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.log (1 + Real.exp (-t)))
      (-Real.exp (-x) / (1 + Real.exp (-x))) x := fun x ↦ by
    have hpos : 0 < 1 + Real.exp (-x) := by positivity
    exact (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x).neg.exp).log hpos.ne').congr_deriv
      (by dsimp only [id, Pi.add_apply, Pi.neg_apply]; ring)
  constructor
  · have hn := nonneg_of_deriv_nonneg_Icc hs
      (f := fun x ↦ Real.log (1 + Real.exp (-x)) - (Real.log 2 - x / 2))
      (f' := fun x ↦ (1 - Real.exp (-x)) / (2 * (1 + Real.exp (-x))))
      (by norm_num)
      (fun x _ ↦ by
        have hpos : 0 < 1 + Real.exp (-x) := by positivity
        have hd2 := (hasDerivAt_const x (Real.log 2)).sub ((hasDerivAt_id x).div_const 2)
        exact ((hd_log x).sub hd2).congr_deriv
          (by field_simp [hpos.ne']; ring))
      (fun x hx ↦ by
        have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
        exact div_nonneg (by linarith) (by positivity))
      ⟨hs, le_rfl⟩
    linarith
  · have hφ_nn : ∀ x ∈ Set.Icc 0 s,
        0 ≤ -(1 / 2 : ℝ) + x / 4 + Real.exp (-x) / (1 + Real.exp (-x)) := fun x hx ↦ by
      refine nonneg_of_deriv_nonneg_Icc hx.1
        (f := fun t ↦ -(1 / 2 : ℝ) + t / 4 + Real.exp (-t) / (1 + Real.exp (-t)))
        (f' := fun t ↦ (1 - Real.exp (-t)) ^ 2 / (4 * (1 + Real.exp (-t)) ^ 2))
        (by norm_num)
        (fun t _ ↦ by
          have hpos : 0 < 1 + Real.exp (-t) := by positivity
          have hd1 := (hasDerivAt_const t (-(1 / 2 : ℝ))).add ((hasDerivAt_id t).div_const 4)
          have hd_num : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-t)) t :=
            (hasDerivAt_id t).neg.exp.congr_deriv (by dsimp only [id, Pi.neg_apply]; ring)
          have hd_den : HasDerivAt (fun y ↦ 1 + Real.exp (-y)) (-Real.exp (-t)) t :=
            ((hasDerivAt_const t (1 : ℝ)).add hd_num).congr_deriv (by ring)
          have hd_div := hd_num.div hd_den hpos.ne'
          exact (hd1.add hd_div).congr_deriv
            (by field_simp [hpos.ne']; ring))
        (fun t _ ↦ div_nonneg (sq_nonneg _) (by positivity)) ⟨hx.1, le_rfl⟩
    have hn := nonneg_of_deriv_nonneg_Icc hs
      (f := fun x ↦ (Real.log 2 - x / 2 + x ^ 2 / 8) - Real.log (1 + Real.exp (-x)))
      (f' := fun x ↦ -(1 / 2 : ℝ) + x / 4 + Real.exp (-x) / (1 + Real.exp (-x)))
      (by norm_num)
      (fun x _ ↦ by
        have hd1 := ((hasDerivAt_const x (Real.log 2)).sub
          ((hasDerivAt_id x).div_const 2)).add ((hasDerivAt_pow 2 x).div_const 8)
        exact (hd1.sub (hd_log x)).congr_deriv (by ring))
      hφ_nn ⟨hs, le_rfl⟩
    linarith

private lemma asymptotic_quotient_eq (x L p r : ℝ) (hr : r ≠ 0) (hp : p ≠ 0) :
    (r * (r * (p * x) - L)) / (L ^ 2 / 12) =
      (x - L / (p * r)) / (L ^ 2 / (12 * p * r ^ 2)) := by
  by_cases hL : L = 0
  · subst hL; simp
  · have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
    field_simp [hr, hp, hL2]

private lemma sunZhouRoot_mul_pi_props {d : ℕ} (hd : 2 ≤ d) :
    let u : ℝ := Real.pi * sunZhouRoot d
    0 < u ∧ u ≤ 1 ∧ (d : ℝ) * u ≤ 1 ∧ szG1 u ^ d = 1 + Real.sinc u ^ d := by
  intro u
  obtain ⟨hmem, hroot⟩ := sunZhouRoot_spec hd
  have hu_pos : 0 < u := mul_pos Real.pi_pos hmem.1
  have hu_lt_pi4 : u < Real.pi / 4 := by dsimp only [u]; nlinarith [Real.pi_pos, hmem.2]
  have hu_le1 : u ≤ 1 := by linarith [Real.pi_lt_four]
  obtain ⟨⟨_, hcos_h⟩, ⟨hsin_l, _⟩, ⟨hsinc_l, _⟩⟩ := trig_taylor_bounds hu_pos.le
  have hg1_ge_1pu : 1 + u ≤ szG1 u := by
    dsimp only [szG1]
    have hq : 0 ≤ u ^ 2 * (8 - 4 * u - u ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hg1_pow_eq : szG1 u ^ d = 1 + Real.sinc u ^ d := by
    rw [sunZhouBound_eq_sinc d hmem.1.ne'] at hroot
    change szG1 u ^ d - Real.sinc u ^ d = 1 at hroot
    linarith
  have hdu : (d : ℝ) * u ≤ 1 := by
    have hbern : 1 + (d : ℝ) * u ≤ (1 + u) ^ d := one_add_mul_le_pow (by linarith) d
    have hpow_le2 : (1 + u) ^ d ≤ 2 := by
      calc (1 + u) ^ d ≤ szG1 u ^ d := pow_le_pow_left₀ (by positivity) hg1_ge_1pu d
        _ = 1 + Real.sinc u ^ d := hg1_pow_eq
        _ ≤ 1 + 1 := by
            have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [hu_pos, hu_le1]
            have hs_nn : 0 ≤ Real.sinc u := by linarith
            linarith [pow_le_one₀ (n := d) hs_nn (Real.sinc_le_one u)]
        _ = 2 := by norm_num
    linarith
  exact ⟨hu_pos, hu_le1, hdu, hg1_pow_eq⟩

private lemma abs_log_szG1_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    |Real.log (szG1 u) - (u - u ^ 2 / 6)| ≤ 12 * u ^ 3 := by
  obtain ⟨⟨hcos_l, hcos_h⟩, ⟨hsin_l, hsin_h⟩, ⟨hsinc_l, hsinc_h⟩⟩ := trig_taylor_bounds hu₀
  have hpow4 : u ^ 4 ≤ u ^ 3 := by
    have : u ^ 4 = u ^ 3 * u := by ring
    nlinarith [pow_nonneg hu₀ 3]
  have hpow5 : u ^ 5 ≤ u ^ 3 := by
    have : u ^ 5 = u ^ 4 * u := by ring
    nlinarith [pow_nonneg hu₀ 4]
  have hu2_le_u : u ^ 2 ≤ u := by simpa [sq] using mul_le_of_le_one_right hu₀ hu₁
  have hu3_le_u : u ^ 3 ≤ u := by
    calc u ^ 3 = u ^ 2 * u := by ring
      _ ≤ u * 1 := mul_le_mul hu2_le_u hu₁ hu₀ hu₀
      _ = u := mul_one _
  have hg1_ge_1pu : 1 + u ≤ szG1 u := by
    dsimp only [szG1]
    have hq : 0 ≤ u ^ 2 * (8 - 4 * u - u ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  let w : ℝ := szG1 u - 1
  have hw_nn : 0 ≤ w := by dsimp only [w]; linarith
  have hw_low : u + u ^ 2 / 3 - u ^ 3 ≤ w := by dsimp only [w, szG1]; linarith
  have hw_high : w ≤ u + u ^ 2 / 3 + u ^ 3 := by dsimp only [w, szG1]; linarith
  have hw_le_3u : w ≤ 3 * u := by linarith
  obtain ⟨hlog1_l, hlog1_h⟩ := log_one_add_bounds hw_nn
  have h1pw : 1 + w = szG1 u := by dsimp only [w]; ring
  rw [h1pw] at hlog1_l hlog1_h
  have hw_sq_l : u ^ 2 - 3 * u ^ 3 ≤ w ^ 2 := by
    have hpos_l : 0 ≤ u + u ^ 2 / 3 - u ^ 3 := by linarith [sq_nonneg u]
    have hsq1 : (u + u ^ 2 / 3 - u ^ 3) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hpos_l hw_low 2
    have hexp1 : (u + u ^ 2 / 3 - u ^ 3) ^ 2 =
        u ^ 2 + 2 / 3 * u ^ 3 - 17 / 9 * u ^ 4 - 2 / 3 * u ^ 5 + u ^ 6 := by ring
    linarith [pow_nonneg hu₀ 3, pow_nonneg hu₀ 6]
  have hw_sq_h : w ^ 2 ≤ u ^ 2 + 5 * u ^ 3 := by
    have hsq2 : w ^ 2 ≤ (u + u ^ 2 / 3 + u ^ 3) ^ 2 := pow_le_pow_left₀ hw_nn hw_high 2
    have hexp2 : (u + u ^ 2 / 3 + u ^ 3) ^ 2 =
        u ^ 2 + 2 / 3 * u ^ 3 + 19 / 9 * u ^ 4 + 2 / 3 * u ^ 5 + u ^ 6 := by ring
    have hu6 : u ^ 6 ≤ u ^ 3 := by
      calc u ^ 6 = u ^ 5 * u := by ring
        _ ≤ u ^ 3 * 1 := mul_le_mul hpow5 hu₁ hu₀ (pow_nonneg hu₀ 3)
        _ = u ^ 3 := mul_one _
    linarith [pow_nonneg hu₀ 3]
  have hw_cube : w ^ 3 ≤ 27 * u ^ 3 := by
    calc w ^ 3 ≤ (3 * u) ^ 3 := pow_le_pow_left₀ hw_nn hw_le_3u 3
      _ = 27 * u ^ 3 := by ring
  rw [abs_le]
  exact ⟨by linarith [pow_nonneg hu₀ 3], by linarith [pow_nonneg hu₀ 3]⟩

private lemma abs_neg_mul_log_sinc_sub_le {d : ℕ} (hd : 2 ≤ d) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hdu : (d : ℝ) * u ≤ 1) :
    let s : ℝ := -(d : ℝ) * Real.log (Real.sinc u)
    0 ≤ s ∧ s ≤ 2 / (d : ℝ) ∧ |s - (d : ℝ) * u ^ 2 / 6| ≤ (d : ℝ) * u ^ 4 := by
  intro s
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hu_le_inv : u ≤ 1 / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
  have hu2_le_u : u ^ 2 ≤ u := by simpa [sq] using mul_le_of_le_one_right hu₀ hu₁
  obtain ⟨_, _, ⟨hsinc_l, hsinc_h⟩⟩ := trig_taylor_bounds hu₀
  let r : ℝ := 1 - Real.sinc u
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (Real.sinc_le_one u)
  have hr_high : r ≤ u ^ 2 / 6 := by dsimp only [r]; linarith
  have hr_low : u ^ 2 / 6 - u ^ 4 / 120 ≤ r := by dsimp only [r]; linarith
  have hr₁ : r ≤ 1 / 2 := by linarith
  obtain ⟨hlog2_l, hlog2_h⟩ := log_one_sub_bounds hr₀ hr₁
  have h1mr : 1 - r = Real.sinc u := by dsimp only [r]; ring
  rw [h1mr] at hlog2_l hlog2_h
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hs_diff : |s - (d : ℝ) * u ^ 2 / 6| ≤ (d : ℝ) * u ^ 4 := by
    have hr_sq : r ^ 2 ≤ u ^ 4 / 36 := by
      calc r ^ 2 ≤ (u ^ 2 / 6) ^ 2 := pow_le_pow_left₀ hr₀ hr_high 2
        _ = u ^ 4 / 36 := by ring
    have hlog_sinc_l : -(u ^ 2 / 6) - u ^ 4 ≤ Real.log (Real.sinc u) := by
      linarith [pow_nonneg hu₀ 4]
    have hlog_sinc_h : Real.log (Real.sinc u) ≤ -(u ^ 2 / 6) + u ^ 4 := by
      linarith [pow_nonneg hu₀ 4]
    have hm1 : -(d : ℝ) * u ^ 2 / 6 - (d : ℝ) * u ^ 4 ≤ (d : ℝ) * Real.log (Real.sinc u) := by
      have h := mul_le_mul_of_nonneg_left hlog_sinc_l hd_pos.le
      linarith [show (d : ℝ) * (-(u ^ 2 / 6) - u ^ 4) =
        -(d : ℝ) * u ^ 2 / 6 - (d : ℝ) * u ^ 4 by ring]
    have hm2 : (d : ℝ) * Real.log (Real.sinc u) ≤ -(d : ℝ) * u ^ 2 / 6 + (d : ℝ) * u ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hlog_sinc_h hd_pos.le
      linarith [show (d : ℝ) * (-(u ^ 2 / 6) + u ^ 4) =
        -(d : ℝ) * u ^ 2 / 6 + (d : ℝ) * u ^ 4 by ring]
    have hs_eq : s = -((d : ℝ) * Real.log (Real.sinc u)) := by dsimp only [s]; ring
    rw [hs_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hs_le : s ≤ 2 / (d : ℝ) := by
    have h1 : s ≤ (d : ℝ) * u ^ 2 / 6 + (d : ℝ) * u ^ 4 := by linarith [(abs_le.mp hs_diff).2]
    have hu4_le_u2 : u ^ 4 ≤ u ^ 2 := by
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (hu2_le_u.trans hu₁) (sq_nonneg _)
        _ = u ^ 2 := mul_one _
    have hd_u4_le : (d : ℝ) * u ^ 4 ≤ (d : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hu4_le_u2 hd_pos.le
    have hs_u2 : s ≤ 2 * ((d : ℝ) * u ^ 2) := by linarith [mul_nonneg hd_pos.le (sq_nonneg u)]
    have hdu2 : (d : ℝ) * u ^ 2 ≤ 1 / (d : ℝ) := by
      calc (d : ℝ) * u ^ 2 = ((d : ℝ) * u) * u := by ring
        _ ≤ 1 * (1 / (d : ℝ)) := mul_le_mul hdu hu_le_inv hu₀ zero_le_one
        _ = 1 / (d : ℝ) := one_mul _
    calc s ≤ 2 * ((d : ℝ) * u ^ 2) := hs_u2
      _ ≤ 2 * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hdu2 zero_le_two
      _ = 2 / (d : ℝ) := by ring
  exact ⟨hs_nn, hs_le, hs_diff⟩

private lemma sunZhouRoot_asymptotic_main_bound {d : ℕ} (hd : 2 ≤ d) :
    let u : ℝ := Real.pi * sunZhouRoot d
    (d : ℝ) * u ≤ 1 ∧ |(d : ℝ) * ((d : ℝ) * u - Real.log 2) - ((d : ℝ) * u) ^ 2 / 12| ≤
      14 / (d : ℝ) := by
  intro u
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hu_pos, hu_le1, hdu, hg1_pow_eq⟩ := sunZhouRoot_mul_pi_props hd
  have hu_le_inv : u ≤ 1 / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
  have hpow4 : u ^ 4 ≤ u ^ 3 := by
    have : u ^ 4 = u ^ 3 * u := by ring
    nlinarith [pow_nonneg hu_pos.le 3]
  have hlog_g1_diff := abs_log_szG1_sub_le hu_pos.le hu_le1
  let s : ℝ := -(d : ℝ) * Real.log (Real.sinc u)
  obtain ⟨hs_nn, hs_le, hs_diff⟩ := abs_neg_mul_log_sinc_sub_le hd hu_pos.le hu_le1 hdu
  have hsinc_pos : 0 < Real.sinc u := by
    have hsinc_l := (trig_taylor_bounds hu_pos.le).2.2.1
    have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [hu_pos, hu_le1]
    linarith
  have hexp_ms : Real.exp (-s) = Real.sinc u ^ d := by
    dsimp only [s]
    rw [show -(-(d : ℝ) * Real.log (Real.sinc u)) = Real.log (Real.sinc u) * (d : ℝ) by ring,
      Real.exp_mul, Real.exp_log hsinc_pos, Real.rpow_natCast]
  have hlog_eq : (d : ℝ) * Real.log (szG1 u) = Real.log (1 + Real.exp (-s)) := by
    rw [hexp_ms, ← hg1_pow_eq, Real.log_pow]
  obtain ⟨hlog3_l, hlog3_h⟩ := log_one_add_exp_neg_bounds hs_nn
  rw [← hlog_eq] at hlog3_l hlog3_h
  have hlog3_diff : |(d : ℝ) * Real.log (szG1 u) - (Real.log 2 - s / 2)| ≤ s ^ 2 / 8 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h_step1 : |((d : ℝ) * u - Real.log 2) - (d : ℝ) * u ^ 2 / 12| ≤
      12 * ((d : ℝ) * u ^ 3) + (d : ℝ) * u ^ 4 / 2 + s ^ 2 / 8 := by
    have hd_g1 : |(d : ℝ) * (Real.log (szG1 u) - (u - u ^ 2 / 6))| ≤ 12 * ((d : ℝ) * u ^ 3) := by
      rw [abs_mul, abs_of_pos hd_pos]
      have hm := mul_le_mul_of_nonneg_left hlog_g1_diff hd_pos.le
      linarith [show (d : ℝ) * (12 * u ^ 3) = 12 * ((d : ℝ) * u ^ 3) by ring]
    have h_id : ((d : ℝ) * u - Real.log 2) - (d : ℝ) * u ^ 2 / 12 =
        -((d : ℝ) * (Real.log (szG1 u) - (u - u ^ 2 / 6))) +
          ((d : ℝ) * Real.log (szG1 u) - (Real.log 2 - s / 2)) -
          (s - (d : ℝ) * u ^ 2 / 6) / 2 := by ring
    rw [h_id, abs_le]
    have ha1 := abs_le.mp hd_g1
    have ha2 := abs_le.mp hlog3_diff
    have ha3 := abs_le.mp hs_diff
    exact ⟨by linarith, by linarith⟩
  have h_u3 : (d : ℝ) * u ^ 3 ≤ 1 / (d : ℝ) ^ 2 := by
    have h1 : u ^ 2 ≤ 1 / (d : ℝ) ^ 2 := by
      calc u ^ 2 ≤ (1 / (d : ℝ)) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le_inv 2
        _ = 1 / (d : ℝ) ^ 2 := by ring
    calc (d : ℝ) * u ^ 3 = ((d : ℝ) * u) * u ^ 2 := by ring
      _ ≤ 1 * (1 / (d : ℝ) ^ 2) := mul_le_mul hdu h1 (sq_nonneg _) zero_le_one
      _ = 1 / (d : ℝ) ^ 2 := one_mul _
  have h_u4 : (d : ℝ) * u ^ 4 ≤ 1 / (d : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hpow4 hd_pos.le).trans h_u3
  have h_s2 : s ^ 2 / 8 ≤ 1 / (2 * (d : ℝ) ^ 2) := by
    have hs2 : s ^ 2 ≤ (2 / (d : ℝ)) ^ 2 := pow_le_pow_left₀ hs_nn hs_le 2
    have h_eq : (2 / (d : ℝ)) ^ 2 / 8 = 1 / (2 * (d : ℝ) ^ 2) := by ring
    linarith
  have h_step2 : |((d : ℝ) * u - Real.log 2) - (d : ℝ) * u ^ 2 / 12| ≤ 14 / (d : ℝ) ^ 2 := by
    have hsum_le : 12 * (1 / (d : ℝ) ^ 2) + (1 / (d : ℝ) ^ 2) / 2 + 1 / (2 * (d : ℝ) ^ 2) ≤
        14 / (d : ℝ) ^ 2 := by
      rw [show 12 * (1 / (d : ℝ) ^ 2) + (1 / (d : ℝ) ^ 2) / 2 + 1 / (2 * (d : ℝ) ^ 2) =
        13 / (d : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  refine ⟨hdu, ?_⟩
  calc |(d : ℝ) * ((d : ℝ) * u - Real.log 2) - ((d : ℝ) * u) ^ 2 / 12|
      = |(d : ℝ) * (((d : ℝ) * u - Real.log 2) - (d : ℝ) * u ^ 2 / 12)| := by congr 1; ring
    _ = (d : ℝ) * |((d : ℝ) * u - Real.log 2) - (d : ℝ) * u ^ 2 / 12| := by
          rw [abs_mul, abs_of_pos hd_pos]
    _ ≤ (d : ℝ) * (14 / (d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h_step2 hd_pos.le
    _ = 14 / (d : ℝ) := by field_simp [hd_pos.ne']

private lemma tendsto_mul_sunZhouRoot_mul_pi :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * (Real.pi * sunZhouRoot d)) atTop (𝓝 (Real.log 2)) := by
  let u (d : ℕ) : ℝ := Real.pi * sunZhouRoot d
  have h15_div : Tendsto (fun d : ℕ ↦ (15 : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (15 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have h15_zero : Tendsto (fun d : ℕ ↦ Real.log 2 - 15 / (d : ℝ)) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).sub h15_div
  have h15_high : Tendsto (fun d : ℕ ↦ Real.log 2 + 15 / (d : ℝ)) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).add h15_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h15_zero h15_high
    (eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩) (eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hb := (abs_le.mp (sunZhouRoot_asymptotic_main_bound hd).2).1
    have hnn : 0 ≤ ((d : ℝ) * u d) ^ 2 / 12 := by positivity
    have hdiv := div_le_div_of_nonneg_right (by linarith : -(14 / (d : ℝ)) ≤
      (d : ℝ) * ((d : ℝ) * u d - Real.log 2)) hd_pos.le
    have hr : (d : ℝ) * ((d : ℝ) * u d - Real.log 2) / (d : ℝ) =
        (d : ℝ) * u d - Real.log 2 := mul_div_cancel_left₀ _ hd_pos.ne'
    have hl : -(14 / (d : ℝ)) / (d : ℝ) ≥ -(15 / (d : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        simpa [sq] using le_mul_of_one_le_left hd_pos.le hd1
      have : 14 / (d : ℝ) ^ 2 ≤ 15 / (d : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
        linarith
      linarith [show -(14 / (d : ℝ)) / (d : ℝ) = -(14 / (d : ℝ) ^ 2) by ring]
    linarith
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    obtain ⟨hdu_le1, hmb⟩ := sunZhouRoot_asymptotic_main_bound hd
    have hdu_nn : 0 ≤ (d : ℝ) * u d :=
      mul_nonneg hd_pos.le (mul_nonneg Real.pi_pos.le (sunZhouRoot_spec hd).1.1.le)
    have hb := (abs_le.mp hmb).2
    have hsq_le1 : ((d : ℝ) * u d) ^ 2 / 12 ≤ 1 := by
      have h1 : ((d : ℝ) * u d) ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hdu_nn hdu_le1
      linarith
    have h14_le14 : 14 / (d : ℝ) ≤ 14 :=
      div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (d : ℝ) * ((d : ℝ) * u d - Real.log 2) ≤ 15) hd_pos.le
    rw [mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
    linarith

/-- **Theorem 6.3 (Asymptotic Expansion)** (`main.tex:740–743`):
`lim_{d → ∞} (x_d - ln 2 / (π d)) / ((ln 2)^2 / (12 π d^2)) = 1`. -/
theorem tendsto_sunZhouRoot_asymptotic :
    Tendsto
      (fun d : ℕ ↦
        (sunZhouRoot d - Real.log 2 / (Real.pi * (d : ℝ))) /
          ((Real.log 2) ^ 2 / (12 * Real.pi * (d : ℝ) ^ 2)))
      atTop (𝓝 1) := by
  let u (d : ℕ) : ℝ := Real.pi * sunZhouRoot d
  have h14_zero : Tendsto (fun d : ℕ ↦ (14 : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (14 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hsq_tendsto : Tendsto (fun d : ℕ ↦ ((d : ℝ) * u d) ^ 2 / 12) atTop
      (𝓝 ((Real.log 2) ^ 2 / 12)) :=
    (tendsto_mul_sunZhouRoot_mul_pi.pow 2).div_const 12
  have hlow_lim : Tendsto (fun d : ℕ ↦ ((d : ℝ) * u d) ^ 2 / 12 - 14 / (d : ℝ))
      atTop (𝓝 ((Real.log 2) ^ 2 / 12)) := by
    simpa only [sub_zero] using hsq_tendsto.sub h14_zero
  have hhigh_lim : Tendsto (fun d : ℕ ↦ ((d : ℝ) * u d) ^ 2 / 12 + 14 / (d : ℝ))
      atTop (𝓝 ((Real.log 2) ^ 2 / 12)) := by
    simpa only [add_zero] using hsq_tendsto.add h14_zero
  have hnum_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) * u d - Real.log 2)) atTop
      (𝓝 ((Real.log 2) ^ 2 / 12)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
      (eventually_atTop.mpr ⟨2, fun d hd ↦
        by linarith [(abs_le.mp (sunZhouRoot_asymptotic_main_bound hd).2).1]⟩)
      (eventually_atTop.mpr ⟨2, fun d hd ↦
        by linarith [(abs_le.mp (sunZhouRoot_asymptotic_main_bound hd).2).2]⟩)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_ne : (Real.log 2) ^ 2 / 12 ≠ 0 := by positivity
  have hdiv_one : Tendsto
      (fun d : ℕ ↦ ((d : ℝ) * ((d : ℝ) * u d - Real.log 2)) / ((Real.log 2) ^ 2 / 12))
      atTop (𝓝 1) := by
    have h := hnum_tendsto.div_const ((Real.log 2) ^ 2 / 12)
    rwa [div_self hc_ne] at h
  refine hdiv_one.congr' (eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  exact asymptotic_quotient_eq (sunZhouRoot d) (Real.log 2) Real.pi (d : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd)))
    Real.pi_ne_zero

end SunZhouRootAsymptotics

end Papers.arxiv_1009_2043
