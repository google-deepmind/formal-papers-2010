module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.ChooseInv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Int

/-!
# Smooth Lovász Shadow Bound Function and Elasticity

This module constructs and analyzes the glued smooth lower bound `smoothLovasz` (`LL_r`) for the
shadow size of `r`-uniform set families in Boris Bukh's multidimensional Kruskal–Katona theorem
(`arXiv:1009.2375v2`), building on `Papers.«arxiv-1009.2375».ChooseInv` under standard Lean
axioms.

Specifically:
1. **Glued smooth lower bound (`smoothLovasz`)**: extends `lovaszUpper r` from `[1, ∞)` to
   `[0, 1]` via `(r * ε / (1 - α)) * u ^ α + (r * (1 - ε - α) / (1 - α)) * u` with
   `ε = lovaszEps r` and `α = (1 - ε) / 2`. For `2 ≤ r`, `smoothLovasz r` vanishes at `0`, is
   nonnegative, continuous, strictly increasing, and concave on `[0, ∞)`, is `C¹` on `(0, ∞)`,
   has strictly positive strictly decreasing derivative on `(0, ∞)`, bounds `#(∂ 𝒜)` below for
   every `r`-uniform family `𝒜`, and has strictly increasing elasticity
   `u ↦ u * (deriv (smoothLovasz r) u / smoothLovasz r u)` on `(0, ∞)`.
2. **Simultaneous binomial integrality (`exists_nat_eq_of_choose_eq_nat`)**: if `2 ≤ r`, `x ≥ r`,
   and both `Ring.choose x r` and `Ring.choose x (r - 1)` are natural numbers, then `x` is
   itself a natural number `t ≥ r`.

## Main declarations

- `Papers.«arxiv-1009.2375».smoothLovasz`, `smoothLovasz_def`, `smoothLovasz_zero`,
  `smoothLovasz_of_nonpos`, `smoothLovasz_of_one_le`, `smoothLovasz_one`, `smoothLovasz_choose`:
  piecewise definition and basic evaluations.
- `continuousOn_smoothLovasz`, `contDiffOn_smoothLovasz`, `deriv_smoothLovasz_pos`,
  `strictAntiOn_deriv_smoothLovasz`, `strictMonoOn_smoothLovasz`, `smoothLovasz_monotone_nonneg`,
  `concaveOn_smoothLovasz`, `smoothLovasz_pos`, `smoothLovasz_nonneg`,
  `elasticity_strictMonoOn_smoothLovasz`: analytical, monotonicity, concavity, and elasticity
  properties.
- `smoothLovasz_card_le_card_shadow`: Kruskal–Katona shadow bound for `smoothLovasz`.
- `exists_nat_eq_of_choose_eq_nat`: simultaneous binomial integrality for equality rigidity.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`):

- Equation `(2)` (`\label{llfup}`): `smoothLovasz_choose`.
- Equation `(3)` (`\label{superlogconc}`): `elasticity_strictMonoOn_smoothLovasz`.
- Equation `(4)` (`\label{llfdown}`): repaired extension `smoothLovasz`.
- Lemma 4 (`\label{lemma_llr_check}` and `\label{lemma_llr_check_proof}`):
  `continuousOn_smoothLovasz`, `contDiffOn_smoothLovasz`, `strictMonoOn_smoothLovasz`,
  `concaveOn_smoothLovasz`, `elasticity_strictMonoOn_smoothLovasz`,
  `smoothLovasz_card_le_card_shadow`.

## Formalization notes

Two statement discrepancies in `kkmultidim.tex` affect Lemma 4 (`\label{lemma_llr_check}`):

1. Equation `(3)` (`\label{superlogconc}`) is printed with a reversed inequality
   `x f'(x) / f(x) < y f'(y) / f(y)` for `x > y`. Both the proof of Lemma 4 (lines 426–428,
   where `(x - r + 1) / (x - t) = 1 - (r - 1 - t) / (x - t)` is strictly increasing in `x` for
   `t < r - 1`, making `f(u) / (u f'(u))` strictly decreasing and `u f'(u) / f(u)` strictly
   increasing) and the proof of Claim 5 (`\label{claim_final}`, lines 315–320) require the
   elasticity `u ↦ u f'(u) / f(u)` to be strictly increasing on `(0, ∞)`.
2. Equation `(4)` (`\label{llfdown}`) proposes the quadratic extension `r (x + ε (x - x²))` on
   `[0, 1]` (`bukhLovaszQuad`). Its elasticity `2 - (1 + ε) / (1 + ε (1 - x))` is strictly
   decreasing on `(0, 1)` rather than strictly increasing; indeed, any concave function on
   `[0, 1]` vanishing at `0` that is `C¹` up to `0` with `f'(0) > 0` has elasticity tending to `1`
   at `0⁺` while bounded above by `1`. Following the source remark (lines 186–187) that any
   extension to `[0, ∞)` satisfying the required conditions suffices, `smoothLovasz` glues
   `lovaszUpper r` at `u = 1` with `c₁ u ^ α + c₂ u` on `[0, 1]`, preserving continuity on
   `[0, ∞)`, `C¹` regularity on `(0, ∞)`, concavity, strict monotonicity, the shadow bound, and
   strictly increasing elasticity on `(0, ∞)`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter Set
open scoped Topology Finset

/-! ### Smooth Lovász lower bound `smoothLovasz` and elasticity -/

section SmoothLovasz

/-- Smooth concave lower bound `LL_r` on `[0, ∞)` for the `r`-uniform shadow function: equal to
`0` on `(-∞, 0]`, `(r * ε / (1 - α)) * u ^ α + (r * (1 - ε - α) / (1 - α)) * u` on `(0, 1)`
with `ε = lovaszEps r` and `α = (1 - ε) / 2`, and `lovaszUpper r u` on `[1, ∞)`. -/
noncomputable def smoothLovasz (r : ℕ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if u < 1 then
    let α := (1 - lovaszEps r) / 2
    (r * lovaszEps r / (1 - α)) * u ^ α + (r * (1 - lovaszEps r - α) / (1 - α)) * u
  else lovaszUpper r u

/-- Definitional unfolding of `smoothLovasz`. -/
theorem smoothLovasz_def (r : ℕ) (u : ℝ) :
    smoothLovasz r u =
      if u ≤ 0 then 0
      else if u < 1 then
        let α := (1 - lovaszEps r) / 2
        (r * lovaszEps r / (1 - α)) * u ^ α + (r * (1 - lovaszEps r - α) / (1 - α)) * u
      else lovaszUpper r u := by rfl

private noncomputable def lovaszLower (r : ℕ) (u : ℝ) : ℝ :=
  let α := (1 - lovaszEps r) / 2
  (r * lovaszEps r / (1 - α)) * u ^ α + (r * (1 - lovaszEps r - α) / (1 - α)) * u

private lemma lovaszExp_bounds {r : ℕ} (hr : 2 ≤ r) :
    0 < (1 - lovaszEps r) / 2 ∧ (1 - lovaszEps r) / 2 < 1 / 2 ∧
      0 < 1 - (1 - lovaszEps r) / 2 := by
  have := lovaszEps_pos (by omega : 1 ≤ r); have := lovaszEps_lt_one hr
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma lovaszCoeff_pos {r : ℕ} (hr : 2 ≤ r) :
    let α := (1 - lovaszEps r) / 2
    0 < (r : ℝ) * lovaszEps r / (1 - α) ∧
      0 < (r : ℝ) * (1 - lovaszEps r - α) / (1 - α) := by
  dsimp only
  have hpos := lovaszEps_pos (by omega : 1 ≤ r); have hlt := lovaszEps_lt_one hr
  have hr_pos : (0 : ℝ) < r := by positivity
  exact ⟨div_pos (mul_pos hr_pos hpos) (by linarith),
    div_pos (mul_pos hr_pos (by linarith)) (by linarith)⟩

/-- Value of `smoothLovasz r` at `0`. -/
@[simp, grind =]
theorem smoothLovasz_zero {r : ℕ} : smoothLovasz r 0 = 0 := by simp [smoothLovasz_def]

/-- For `u ≤ 0`, `smoothLovasz r u = 0`. -/
theorem smoothLovasz_of_nonpos {r : ℕ} {u : ℝ} (hu : u ≤ 0) : smoothLovasz r u = 0 := by
  simp only [smoothLovasz_def, hu, ↓reduceIte]

/-- On `[1, ∞)`, `smoothLovasz r` coincides with `lovaszUpper r`. -/
theorem smoothLovasz_of_one_le {r : ℕ} {u : ℝ} (hu : 1 ≤ u) :
    smoothLovasz r u = lovaszUpper r u := by
  have h1 : ¬ u ≤ 0 := by linarith
  have h2 : ¬ u < 1 := not_lt.mpr hu
  simp only [smoothLovasz_def, h1, h2, ↓reduceIte]

/-- At `u = 1`, `smoothLovasz r 1 = r` for `2 ≤ r`. -/
@[simp, grind =]
theorem smoothLovasz_one {r : ℕ} (hr : 2 ≤ r) : smoothLovasz r 1 = (r : ℝ) := by
  rw [smoothLovasz_of_one_le le_rfl, lovaszUpper_one (by omega)]

/-- For `2 ≤ r` and `x ≥ r`, `smoothLovasz r (Ring.choose x r) = Ring.choose x (r - 1)`. -/
theorem smoothLovasz_choose {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) :
    smoothLovasz r (Ring.choose x r) = Ring.choose x (r - 1) := by
  have hr1 : 1 ≤ r := by omega
  have hr_ge : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
  have h1 : 1 ≤ Ring.choose x r := by
    rw [← show Ring.choose (r : ℝ) r = 1 by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]]
    exact (strictMonoOn_choose_real hr1).monotoneOn (mem_Ici.mpr hr_ge)
      (mem_Ici.mpr (hr_ge.trans hx)) hx
  rw [smoothLovasz_of_one_le h1, lovaszUpper_choose hr1 (hr_ge.trans hx)]

private lemma lovaszLower_zero {r : ℕ} (hr : 2 ≤ r) : lovaszLower r 0 = 0 := by
  obtain ⟨hα_pos, -, -⟩ := lovaszExp_bounds hr
  simp [lovaszLower, Real.zero_rpow hα_pos.ne']

private lemma lovaszLower_one {r : ℕ} (hr : 2 ≤ r) : lovaszLower r 1 = (r : ℝ) := by
  have hpos := lovaszEps_pos (by omega : 1 ≤ r)
  dsimp only [lovaszLower]
  rw [Real.one_rpow, show 1 - (1 - lovaszEps r) / 2 = (1 + lovaszEps r) / 2 by ring]
  field_simp; ring

private lemma smoothLovasz_eq_lovaszLower_of_mem_Icc {r : ℕ} (hr : 2 ≤ r) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : smoothLovasz r u = lovaszLower r u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [smoothLovasz_zero, lovaszLower_zero hr]
  · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · rw [smoothLovasz_one hr, lovaszLower_one hr]
    · have hnp : ¬ u ≤ 0 := not_le.mpr hu_pos
      simp only [smoothLovasz_def, hnp, hu_lt, ↓reduceIte]; rfl

private lemma hasDerivAt_lovaszLower {r : ℕ} {u : ℝ} (hu : 0 < u) :
    let α := (1 - lovaszEps r) / 2
    HasDerivAt (lovaszLower r)
      ((r * lovaszEps r / (1 - α)) * α * u ^ (α - 1) +
        r * (1 - lovaszEps r - α) / (1 - α)) u := by
  intro α
  have h1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hu.ne')).const_mul
    ((r : ℝ) * lovaszEps r / (1 - α))
  have h2 : HasDerivAt (fun t : ℝ ↦ (r * (1 - lovaszEps r - α) / (1 - α)) * t)
      (r * (1 - lovaszEps r - α) / (1 - α)) u := by
    simpa using (hasDerivAt_id u).const_mul (r * (1 - lovaszEps r - α) / (1 - α))
  have hsum := h1.fun_add h2
  change HasDerivAt (lovaszLower r) _ u at hsum
  convert hsum using 1; ring

private lemma lovaszLower_deriv_one_eq {r : ℕ} (hr : 2 ≤ r) :
    let α := (1 - lovaszEps r) / 2
    (r : ℝ) * lovaszEps r / (1 - α) * α * (1 : ℝ) ^ (α - 1) +
      (r : ℝ) * (1 - lovaszEps r - α) / (1 - α) = (r : ℝ) * (1 - lovaszEps r) := by
  have hpos := lovaszEps_pos (by omega : 1 ≤ r)
  dsimp only
  rw [Real.one_rpow, show 1 - (1 - lovaszEps r) / 2 = (1 + lovaszEps r) / 2 by ring]
  field_simp; ring

private lemma hasDerivAt_lovaszLower_one {r : ℕ} (hr : 2 ≤ r) :
    HasDerivAt (lovaszLower r) (r * (1 - lovaszEps r)) 1 := by
  rw [← lovaszLower_deriv_one_eq hr]; exact hasDerivAt_lovaszLower zero_lt_one

private lemma hasDerivAt_smoothLovasz_of_mem_Ioo {r : ℕ} (hr : 2 ≤ r) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    let α := (1 - lovaszEps r) / 2
    HasDerivAt (smoothLovasz r)
      ((r * lovaszEps r / (1 - α)) * α * u ^ (α - 1) +
        r * (1 - lovaszEps r - α) / (1 - α)) u := by
  intro α
  refine (hasDerivAt_lovaszLower hu.1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
  exact smoothLovasz_eq_lovaszLower_of_mem_Icc hr ⟨hy.1.le, hy.2.le⟩

private lemma hasDerivAt_smoothLovasz_one {r : ℕ} (hr : 2 ≤ r) :
    HasDerivAt (smoothLovasz r) (r * (1 - lovaszEps r)) 1 := by
  have hleft : HasDerivWithinAt (smoothLovasz r) (r * (1 - lovaszEps r)) (Set.Iic 1) 1 := by
    refine (hasDerivAt_lovaszLower_one hr).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (smoothLovasz_eq_lovaszLower_of_mem_Icc hr ⟨zero_le_one, le_rfl⟩)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with y hy1 hy2 using smoothLovasz_eq_lovaszLower_of_mem_Icc hr ⟨hy1.le, hy2⟩
  have hright : HasDerivWithinAt (smoothLovasz r) (r * (1 - lovaszEps r)) (Set.Ici 1) 1 := by
    have hd : HasDerivAt (lovaszUpper r) (r * (1 - lovaszEps r)) 1 := by
      rw [← deriv_lovaszUpper_one hr]
      exact (hasDerivAt_lovaszUpper hr zero_lt_one).differentiableAt.hasDerivAt
    exact hd.hasDerivWithinAt.congr (fun y hy ↦ smoothLovasz_of_one_le hy)
      (smoothLovasz_of_one_le le_rfl)
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_smoothLovasz_of_one_lt {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (smoothLovasz r)
      ((((chooseInv r u - r + 1) +
        (∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j))⁻¹) / r)⁻¹) u := by
  refine (hasDerivAt_lovaszUpper hr (zero_lt_one.trans hu)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with y hy using smoothLovasz_of_one_le hy.le

private lemma differentiableAt_smoothLovasz {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (smoothLovasz r) u := by
  rcases lt_trichotomy u 1 with hu_lt | rfl | hu_gt
  · exact (hasDerivAt_smoothLovasz_of_mem_Ioo hr ⟨hu, hu_lt⟩).differentiableAt
  · exact (hasDerivAt_smoothLovasz_one hr).differentiableAt
  · exact (hasDerivAt_smoothLovasz_of_one_lt hr hu_gt).differentiableAt

/-- For `2 ≤ r`, `smoothLovasz r` is continuous on `[0, ∞)`. -/
theorem continuousOn_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    ContinuousOn (smoothLovasz r) (Set.Ici 0) := by
  obtain ⟨hα_pos, -, -⟩ := lovaszExp_bounds hr
  have hlow_cont : Continuous (lovaszLower r) := by
    unfold lovaszLower
    exact (continuous_const.mul (Real.continuous_rpow_const hα_pos.le)).add
      (continuous_const.mul continuous_id)
  intro u hu
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
  · have hmem : Set.Icc 0 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one))
        fun y hy ↦ ⟨hy.1, hy.2.le⟩
    exact hlow_cont.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun y hy ↦ smoothLovasz_eq_lovaszLower_of_mem_Icc hr hy)
      (smoothLovasz_eq_lovaszLower_of_mem_Icc hr ⟨le_rfl, zero_le_one⟩)
  · exact (differentiableAt_smoothLovasz hr hu_pos).continuousAt.continuousWithinAt

private lemma deriv_smoothLovasz_of_mem_Ioc {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    let α := (1 - lovaszEps r) / 2
    deriv (smoothLovasz r) u =
      (r * lovaszEps r / (1 - α)) * α * u ^ (α - 1) +
        r * (1 - lovaszEps r - α) / (1 - α) := by
  intro α
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · rw [(hasDerivAt_smoothLovasz_one hr).deriv, ← lovaszLower_deriv_one_eq hr]
  · exact (hasDerivAt_smoothLovasz_of_mem_Ioo hr ⟨hu.1, hu_lt⟩).deriv

private lemma deriv_smoothLovasz_of_one_le {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    deriv (smoothLovasz r) u = deriv (lovaszUpper r) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_gt
  · rw [(hasDerivAt_smoothLovasz_one hr).deriv, deriv_lovaszUpper_one hr]
  · rw [(hasDerivAt_smoothLovasz_of_one_lt hr hu_gt).deriv,
      (hasDerivAt_lovaszUpper hr (zero_lt_one.trans hu_gt)).deriv]

/-- For `2 ≤ r`, `smoothLovasz r` is continuously differentiable (`C¹`) on `(0, ∞)`. -/
theorem contDiffOn_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    ContDiffOn ℝ 1 (smoothLovasz r) (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun u hu ↦ (differentiableAt_smoothLovasz hr hu).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ fun u hu ↦ derivWithin_of_isOpen isOpen_Ioi hu
  let α := (1 - lovaszEps r) / 2
  let dLow : ℝ → ℝ := fun u ↦
    (r * lovaszEps r / (1 - α)) * α * u ^ (α - 1) + r * (1 - lovaszEps r - α) / (1 - α)
  have hdLow_cont : ContinuousOn dLow (Set.Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hu ↦
      Or.inl (mem_Ioi.mp hu).ne')).add continuousOn_const
  have hpoly : ContDiff ℝ 1 (fun t : ℝ ↦ Ring.choose t (r - 1)) := by
    simp_rw [choose_real_eq_prod]; fun_prop
  have hup_cd : ContDiffOn ℝ 1 (lovaszUpper r) (Set.Ioi 0) := by
    have hfn : (fun u ↦ Ring.choose (chooseInv r u) (r - 1)) = lovaszUpper r :=
      funext fun u ↦ (lovaszUpper_def r u).symm
    rw [← hfn]
    exact hpoly.comp_contDiffOn (contDiffOn_chooseInv (by omega))
  have hdUp_cont : ContinuousOn (deriv (lovaszUpper r)) (Set.Ioi 0) :=
    hup_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  intro u hu
  rcases lt_trichotomy u 1 with hu_lt | rfl | hu_gt
  · have hev : deriv (smoothLovasz r) =ᶠ[𝓝 u] dLow := by
      filter_upwards [Ioo_mem_nhds hu hu_lt] with y hy
      exact deriv_smoothLovasz_of_mem_Ioc hr ⟨hy.1, hy.2.le⟩
    exact ((hdLow_cont.continuousAt (Ioi_mem_nhds hu)).congr hev.symm).continuousWithinAt
  · refine (continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩).continuousWithinAt
    · refine (hdLow_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).continuousWithinAt
        |>.congr_of_eventuallyEq ?_ (deriv_smoothLovasz_of_mem_Ioc hr ⟨zero_lt_one, le_rfl⟩)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with y hy1 hy2 using deriv_smoothLovasz_of_mem_Ioc hr ⟨hy1, hy2⟩
    · exact (hdUp_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).continuousWithinAt.congr
        (fun _ hy ↦ deriv_smoothLovasz_of_one_le hr hy) (deriv_smoothLovasz_of_one_le hr le_rfl)
  · have hev : deriv (smoothLovasz r) =ᶠ[𝓝 u] deriv (lovaszUpper r) := by
      filter_upwards [Ioi_mem_nhds hu_gt] with y hy using deriv_smoothLovasz_of_one_le hr hy.le
    exact ((hdUp_cont.continuousAt (Ioi_mem_nhds (zero_lt_one.trans hu_gt))).congr
      hev.symm).continuousWithinAt

/-- For `2 ≤ r` and `u > 0`, `deriv (smoothLovasz r) u` is strictly positive. -/
theorem deriv_smoothLovasz_pos {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) :
    0 < deriv (smoothLovasz r) u := by
  rcases le_or_gt u 1 with hu_le | hu_gt
  · rw [deriv_smoothLovasz_of_mem_Ioc hr ⟨hu, hu_le⟩]
    obtain ⟨hα_pos, -, -⟩ := lovaszExp_bounds hr
    obtain ⟨hc1, hc2⟩ := lovaszCoeff_pos hr
    have hrpow : 0 < u ^ ((1 - lovaszEps r) / 2 - 1) := Real.rpow_pos_of_pos hu _
    positivity
  · rw [deriv_smoothLovasz_of_one_le hr hu_gt.le, (hasDerivAt_lovaszUpper hr hu).deriv]
    exact inv_pos.mpr (div_pos (add_pos (chooseInv_sub_add_one_pos (by omega) hu)
      (inv_pos.mpr (sum_inv_sub_range_pred_pos hr hu))) (by positivity))

/-- For `2 ≤ r`, `deriv (smoothLovasz r)` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_deriv_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    StrictAntiOn (deriv (smoothLovasz r)) (Set.Ioi 0) := by
  have hlow_anti : StrictAntiOn (deriv (smoothLovasz r)) (Set.Ioc 0 1) := by
    intro y hy x hx hyx
    rw [deriv_smoothLovasz_of_mem_Ioc hr hy, deriv_smoothLovasz_of_mem_Ioc hr hx]
    obtain ⟨hα_pos, hα_lt, -⟩ := lovaszExp_bounds hr
    obtain ⟨hc1, -⟩ := lovaszCoeff_pos hr
    have hrpow_lt :=
      Real.rpow_lt_rpow_of_neg hy.1 hyx (by linarith : (1 - lovaszEps r) / 2 - 1 < 0)
    linarith [mul_lt_mul_of_pos_left hrpow_lt (mul_pos hc1 hα_pos)]
  have hup_anti : StrictAntiOn (deriv (smoothLovasz r)) (Set.Ici 1) := by
    intro y hy x hx hyx
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hx_pos : 0 < x := hy_pos.trans hyx
    rw [← inv_lt_inv₀ (deriv_smoothLovasz_pos hr hy_pos) (deriv_smoothLovasz_pos hr hx_pos),
      deriv_smoothLovasz_of_one_le hr hy, deriv_smoothLovasz_of_one_le hr hx,
      inv_deriv_lovaszUpper hr hy_pos, inv_deriv_lovaszUpper hr hx_pos]
    have hci_lt : chooseInv r y < chooseInv r x :=
      strictMonoOn_chooseInv (by omega) (mem_Ici.mpr hy_pos.le) (mem_Ici.mpr hx_pos.le) hyx
    have hsum_gt : ∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r x - j) <
        ∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r y - j) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j hj ↦ ?_
      have hj' : j ∈ Finset.range r :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      exact one_div_lt_one_div_of_lt (chooseInv_sub_natCast_pos (by omega) hj' hy_pos)
        (sub_lt_sub_right hci_lt _)
    have hinv_lt := inv_strictAnti₀ (sum_inv_sub_range_pred_pos hr hx_pos) hsum_gt
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  intro y hy x hx hyx
  rcases le_or_gt x 1 with hx_le | hx_gt
  · exact hlow_anti ⟨hy, hyx.le.trans hx_le⟩ ⟨hx, hx_le⟩ hyx
  · rcases le_or_gt 1 y with hy_ge | hy_lt
    · exact hup_anti hy_ge (hy_ge.trans hyx.le) hyx
    · exact (hup_anti le_rfl hx_gt.le hx_gt).trans
        (hlow_anti ⟨hy, hy_lt.le⟩ ⟨zero_lt_one, le_rfl⟩ hy_lt)

/-- For `2 ≤ r`, `smoothLovasz r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    StrictMonoOn (smoothLovasz r) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_smoothLovasz hr) ?_
  rw [interior_Ici]; exact fun _ hu ↦ deriv_smoothLovasz_pos hr hu

/-- For `2 ≤ r`, `smoothLovasz r` is monotone on `[0, ∞)`. -/
theorem smoothLovasz_monotone_nonneg {r : ℕ} (hr : 2 ≤ r) :
    MonotoneOn (smoothLovasz r) (Set.Ici 0) :=
  (strictMonoOn_smoothLovasz hr).monotoneOn

/-- For `2 ≤ r`, `smoothLovasz r` is concave on `[0, ∞)`. -/
theorem concaveOn_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    ConcaveOn ℝ (Set.Ici 0) (smoothLovasz r) := by
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuousOn_smoothLovasz hr) ?_).concaveOn
  rw [interior_Ici]; exact strictAntiOn_deriv_smoothLovasz hr

/-- For `2 ≤ r` and `u > 0`, `0 < smoothLovasz r u`. -/
theorem smoothLovasz_pos {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) : 0 < smoothLovasz r u := by
  rw [← smoothLovasz_zero (r := r)]
  exact strictMonoOn_smoothLovasz hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu

/-- For `2 ≤ r` and every `u : ℝ`, `0 ≤ smoothLovasz r u`. -/
theorem smoothLovasz_nonneg {r : ℕ} (hr : 2 ≤ r) (u : ℝ) : 0 ≤ smoothLovasz r u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [smoothLovasz_of_nonpos hu]
  · exact (smoothLovasz_pos hr hu).le

/-- For `2 ≤ r`, the elasticity `u ↦ u * (deriv (smoothLovasz r) u / smoothLovasz r u)` is
strictly increasing on `(0, ∞)`. -/
theorem elasticity_strictMonoOn_smoothLovasz {r : ℕ} (hr : 2 ≤ r) :
    ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv (smoothLovasz r) y / smoothLovasz r y) <
        x * (deriv (smoothLovasz r) x / smoothLovasz r x) := by
  let E : ℝ → ℝ := fun u ↦ u * (deriv (smoothLovasz r) u / smoothLovasz r u)
  have hlow_mono : StrictMonoOn E (Set.Ioc 0 1) := by
    let α := (1 - lovaszEps r) / 2
    let c₁ := (r : ℝ) * lovaszEps r / (1 - α)
    let c₂ := (r : ℝ) * (1 - lovaszEps r - α) / (1 - α)
    obtain ⟨_, _, h1α_pos⟩ := lovaszExp_bounds hr
    obtain ⟨hc1, hc2⟩ := lovaszCoeff_pos hr
    have hc1' : 0 < c₁ := hc1; have hc2' : 0 < c₂ := hc2
    have hE_eq : ∀ u ∈ Set.Ioc 0 1, E u = 1 - c₁ * (1 - α) / (c₁ + c₂ * u ^ (1 - α)) := by
      intro u hu; dsimp only [E]
      have hf : smoothLovasz r u = c₁ * u ^ α + c₂ * u :=
        smoothLovasz_eq_lovaszLower_of_mem_Icc hr ⟨hu.1.le, hu.2⟩
      rw [hf, deriv_smoothLovasz_of_mem_Ioc hr hu]
      have hu_rpow1 : u * u ^ (α - 1) = u ^ α := by
        calc u * u ^ (α - 1) = u ^ (1 : ℝ) * u ^ (α - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (α - 1)) := (Real.rpow_add hu.1 1 (α - 1)).symm
          _ = u ^ α := by ring_nf
      have hu_rpow2 : u ^ α * u ^ (1 - α) = u := by
        rw [← Real.rpow_add hu.1, add_sub_cancel, Real.rpow_one]
      have hpos_uα : 0 < u ^ α := Real.rpow_pos_of_pos hu.1 α
      have hden2 : c₁ + c₂ * u ^ (1 - α) ≠ 0 :=
        (add_pos hc1' (mul_pos hc2' (Real.rpow_pos_of_pos hu.1 (1 - α)))).ne'
      have hnum_fac : u * (c₁ * α * u ^ (α - 1) + c₂) =
          u ^ α * (c₁ * α + c₂ * u ^ (1 - α)) := by
        calc u * (c₁ * α * u ^ (α - 1) + c₂)
            = c₁ * α * (u * u ^ (α - 1)) + c₂ * u := by ring
          _ = c₁ * α * u ^ α + c₂ * (u ^ α * u ^ (1 - α)) := by rw [hu_rpow1, hu_rpow2]
          _ = u ^ α * (c₁ * α + c₂ * u ^ (1 - α)) := by ring
      have hden_fac : c₁ * u ^ α + c₂ * u = u ^ α * (c₁ + c₂ * u ^ (1 - α)) := by
        calc c₁ * u ^ α + c₂ * u = c₁ * u ^ α + c₂ * (u ^ α * u ^ (1 - α)) := by rw [hu_rpow2]
          _ = u ^ α * (c₁ + c₂ * u ^ (1 - α)) := by ring
      rw [mul_div_assoc', hnum_fac, hden_fac, mul_div_mul_left _ _ hpos_uα.ne',
        eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden2]; ring
    intro y hy x hx hyx
    rw [hE_eq y hy, hE_eq x hx]
    have hrpow_lt := Real.rpow_lt_rpow hy.1.le hyx h1α_pos
    have hden_y_pos : 0 < c₁ + c₂ * y ^ (1 - α) :=
      add_pos hc1' (mul_pos hc2' (Real.rpow_pos_of_pos hy.1 _))
    linarith [div_lt_div_of_pos_left (mul_pos hc1' h1α_pos) hden_y_pos
      (by linarith [mul_lt_mul_of_pos_left hrpow_lt hc2'] :
        c₁ + c₂ * y ^ (1 - α) < c₁ + c₂ * x ^ (1 - α))]
  have hup_mono : StrictMonoOn E (Set.Ici 1) := by
    let T : ℝ → ℝ := fun u ↦
      ∑ j ∈ Finset.range (r - 1), (chooseInv r u - r + 1) / (chooseInv r u - j)
    have hT_pos : ∀ u ∈ Set.Ici 1, 0 < T u := by
      intro u hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu
      refine Finset.sum_pos
        (fun j hj ↦ div_pos (chooseInv_sub_add_one_pos (by omega) hu_pos) ?_)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
      exact chooseInv_sub_natCast_pos (by omega)
        (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) hu_pos
    have hE_eq : ∀ u ∈ Set.Ici 1, E u = 1 - 1 / (1 + T u) := by
      intro u hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu
      have hf_pos := lovaszUpper_pos (by omega : 1 ≤ r) hu_pos
      dsimp only [E]
      rw [smoothLovasz_of_one_le hu, deriv_smoothLovasz_of_one_le hr hu,
        (hasDerivAt_lovaszUpper hr hu_pos).deriv]
      have habs := mul_lovaszUpper_eq (by omega : 1 ≤ r) hu_pos.le
      have hxr_pos := chooseInv_sub_add_one_pos (by omega : 1 ≤ r) hu_pos
      let S : ℝ := ∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j)
      have hS_pos : 0 < S := sum_inv_sub_range_pred_pos hr hu_pos
      have hT_mul : T u = (chooseInv r u - r + 1) * S := by
        dsimp only [T, S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1T_pos : 0 < 1 + T u := by linarith [hT_pos u hu]
      have hr_pos : (0 : ℝ) < r := by positivity
      change u * ((((chooseInv r u - r + 1 + S⁻¹) / r)⁻¹) / lovaszUpper r u) =
        1 - 1 / (1 + T u)
      rw [hT_mul]; field_simp
      calc u * ↑r * S * (1 + (chooseInv r u - ↑r + 1) * S)
          = ((chooseInv r u - ↑r + 1) * lovaszUpper r u) * S *
              (1 + (chooseInv r u - ↑r + 1) * S) := by rw [habs]; ring
        _ = ((chooseInv r u - ↑r + 1) * S + 1) * lovaszUpper r u *
              (1 + (chooseInv r u - ↑r + 1) * S - 1) := by ring
    intro y hy x hx hyx
    rw [hE_eq y hy, hE_eq x hx]
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hci_lt : chooseInv r y < chooseInv r x :=
      strictMonoOn_chooseInv (by omega) (mem_Ici.mpr hy_pos.le)
        (mem_Ici.mpr (hy_pos.trans hyx).le) hyx
    have hT_lt : T y < T x := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j hj ↦ ?_
      have hj_lt : j < r - 1 := Finset.mem_range.mp hj
      have hj' : j ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hpos_y : 0 < chooseInv r y - j := chooseInv_sub_natCast_pos (by omega) hj' hy_pos
      have hpos_x : 0 < chooseInv r x - j := hpos_y.trans (sub_lt_sub_right hci_lt _)
      have hnum_pos : 0 < (r : ℝ) - 1 - (j : ℝ) := by
        have : (j : ℝ) + 1 ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hj_lt
        have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        linarith
      have hrewrite : ∀ t : ℝ, t - j ≠ 0 →
          (t - r + 1) / (t - j) = 1 - ((r : ℝ) - 1 - j) / (t - j) := fun t ht ↦ by
        field_simp [ht]; ring
      rw [hrewrite (chooseInv r y) hpos_y.ne', hrewrite (chooseInv r x) hpos_x.ne']
      linarith [div_lt_div_of_pos_left hnum_pos hpos_y (sub_lt_sub_right hci_lt _)]
    have hinv_lt := one_div_lt_one_div_of_lt (by linarith [hT_pos y hy] : 0 < 1 + T y)
      (by linarith : 1 + T y < 1 + T x)
    linarith
  intro x y hy hyx
  rcases le_or_gt x 1 with hx_le | hx_gt
  · exact hlow_mono ⟨hy, hyx.le.trans hx_le⟩ ⟨hy.trans hyx, hx_le⟩ hyx
  · rcases le_or_gt 1 y with hy_ge | hy_lt
    · exact hup_mono hy_ge (hy_ge.trans hyx.le) hyx
    · exact (hlow_mono ⟨hy, hy_lt.le⟩ ⟨zero_lt_one, le_rfl⟩ hy_lt).trans
        (hup_mono le_rfl hx_gt.le hx_gt)

/-- For `2 ≤ r` and any `r`-uniform finite family `𝒜`, `smoothLovasz r (#𝒜)` bounds the
shadow cardinality `#(∂ 𝒜)` from below. -/
theorem smoothLovasz_card_le_card_shadow {α : Type*} [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    smoothLovasz r (#𝒜 : ℝ) ≤ (#(Finset.shadow 𝒜) : ℝ) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hr1 : 1 ≤ r := by omega
    have hcard_ge : (1 : ℝ) ≤ (#𝒜 : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne
    rw [smoothLovasz_of_one_le hcard_ge, lovaszUpper_def]
    exact choose_pred_le_card_shadow hr1 (le_chooseInv_of_one_le hr1 hcard_ge) h𝒜
      (choose_chooseInv hr1 (Nat.cast_nonneg _)).le

end SmoothLovasz

/-! ### Simultaneous binomial integrality -/

section Integrality

private lemma exists_mem_dvd_of_prime_dvd_prod {ι : Type*} {p : ℤ} (hp : _root_.Prime p)
    {s : Finset ι} {f : ι → ℤ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hdvd)).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- If `2 ≤ r`, `x ≥ r`, and both `Ring.choose x r` and `Ring.choose x (r - 1)` are natural
numbers, then `x` is itself a natural number `t ≥ r`. -/
theorem exists_nat_eq_of_choose_eq_nat {r m k : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x)
    (hm : Ring.choose x r = (m : ℝ)) (hk : Ring.choose x (r - 1) = (k : ℝ)) :
    ∃ t : ℕ, r ≤ t ∧ x = (t : ℝ) := by
  have hr1 : 1 ≤ r - 1 := by omega
  have hk_pos : 0 < (k : ℝ) := by
    rw [← hk]; refine choose_real_pos_of_sub_one_lt hr1 ?_
    exact (by exact_mod_cast (by omega : r - 1 - 1 < r) : (((r - 1) - 1 : ℕ) : ℝ) < r).trans_le hx
  have habs := choose_real_sub_one_add_one x (r - 1)
  have hr_cast : ((r - 1 : ℕ) + 1 : ℝ) = (r : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel]
  rw [show (r - 1) + 1 = r by omega, hr_cast, hm, hk] at habs
  let q : ℚ := ((r : ℚ) * (m : ℚ)) / (k : ℚ) + ((r - 1 : ℕ) : ℚ)
  have hxq : x = (q : ℝ) := by
    have hq_cast : (q : ℝ) = ((r : ℝ) * (m : ℝ)) / (k : ℝ) + ((r - 1 : ℕ) : ℝ) := by
      dsimp only [q]; push_cast; rfl
    rw [hq_cast]; field_simp [hk_pos.ne']; linarith
  have hprod_int : ∏ i ∈ Finset.range (r - 1), (q.num - (i : ℤ) * (q.den : ℤ)) =
      (k : ℤ) * ((r - 1).factorial : ℤ) * (q.den : ℤ) ^ (r - 1) := by
    have hch_q : Ring.choose (q : ℝ) (r - 1) = (k : ℝ) := hxq ▸ hk
    rw [choose_real_eq_prod] at hch_q
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hfac_ne : ((r - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hterm : ∀ i : ℕ, (q : ℝ) - (i : ℝ) =
        ((q.num : ℝ) - (i : ℝ) * (q.den : ℝ)) / (q.den : ℝ) := fun i ↦ by
      rw [Rat.cast_def]; field_simp [hden_ne]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range] at hch_q
    have hreal_eq : ∏ i ∈ Finset.range (r - 1), ((q.num : ℝ) - (i : ℝ) * (q.den : ℝ)) =
        (k : ℝ) * ((r - 1).factorial : ℝ) * (q.den : ℝ) ^ (r - 1) := by
      have hpow_ne : (q.den : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hden_ne
      field_simp [hpow_ne, hfac_ne] at hch_q; linarith
    exact_mod_cast hreal_eq
  have hden_one : q.den = 1 := by
    by_contra hne1
    let p : ℕ := q.den.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hne1
    have hp_dvd_den : p ∣ q.den := Nat.minFac_dvd q.den
    have hp_dvd_den_int : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_den
    have hp_dvd_rhs : (p : ℤ) ∣ (k : ℤ) * ((r - 1).factorial : ℤ) * (q.den : ℤ) ^ (r - 1) :=
      dvd_mul_of_dvd_right (hp_dvd_den_int.trans (dvd_pow_self _ (by omega))) _
    rw [← hprod_int] at hp_dvd_rhs
    obtain ⟨i, -, hp_dvd_term⟩ :=
      exists_mem_dvd_of_prime_dvd_prod (Nat.prime_iff_prime_int.mp hp_prime) hp_dvd_rhs
    have hp_dvd_num : (p : ℤ) ∣ q.num := by
      simpa using dvd_add hp_dvd_term (dvd_mul_of_dvd_right hp_dvd_den_int (i : ℤ))
    exact hp_prime.not_dvd_one
      (q.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hp_dvd_num) hp_dvd_den)
  have hxq_num : x = (q.num : ℝ) := by rw [hxq, Rat.cast_def, hden_one, Nat.cast_one, div_one]
  have hnum_ge : (r : ℤ) ≤ q.num := by
    exact_mod_cast (show ((r : ℤ) : ℝ) ≤ (q.num : ℝ) by simpa [hxq_num] using hx)
  have hnum_nonneg : 0 ≤ q.num := le_trans (by positivity) hnum_ge
  refine ⟨q.num.toNat, ?_, ?_⟩
  · exact_mod_cast (show (r : ℤ) ≤ (q.num.toNat : ℤ) by rwa [Int.toNat_of_nonneg hnum_nonneg])
  · rw [hxq_num]; exact_mod_cast (Int.toNat_of_nonneg hnum_nonneg).symm

end Integrality

end Papers.arxiv_1009_2375
