module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.OneDimLovasz
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inverse Binomial Coefficient and Upper Lovász Shadow Branch

This module constructs and analyzes the inverse real binomial coefficient `chooseInv`, the harmonic
parameter `lovaszEps`, the upper Lovász branch `lovaszUpper`, and the quadratic lower-branch
candidate `bukhLovaszQuad` for Boris Bukh's multidimensional Kruskal–Katona theorem
(`arXiv:1009.2375v2`), proved entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1009.2375».chooseInv`, `chooseInv_spec`, `strictMonoOn_chooseInv`,
  `chooseInv_sub_natCast_pos`, `continuousOn_chooseInv`, `hasStrictDerivAt_chooseInv`,
  `hasDerivAt_chooseInv`, `contDiffOn_chooseInv`: inverse of `x ↦ Ring.choose x r` on
  `[r - 1, ∞)`.
- `Papers.«arxiv-1009.2375».harmonicSum`, `lovaszEps`, `lovaszUpper`, `hasDerivAt_lovaszUpper`,
  `inv_deriv_lovaszUpper`, `deriv_lovaszUpper_one`, `lovaszUpper_two_eq`: harmonic parameter,
  upper Lovász branch, derivative formulas, and `r = 2` closed form.
- `Papers.«arxiv-1009.2375».bukhLovaszQuad`, `hasDerivAt_bukhLovaszQuad`,
  `deriv_bukhLovaszQuad`: Bukh's quadratic candidate on `[0, 1]` and its derivative.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`):

- Equation `(2)` (`\label{llfup}`): `lovaszUpper`, `lovaszUpper_choose`.
- Equation `(4)` (`\label{llfdown}`): `bukhLovaszQuad`, `hasDerivAt_bukhLovaszQuad`.
- Lemma 4 (`\label{lemma_llr_check}` and `\label{lemma_llr_check_proof}`):
  `inv_deriv_lovaszUpper`, `deriv_lovaszUpper_one`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter Set
open scoped Topology Finset

/-! ### General real and binomial derivative helpers -/

section Helpers

private lemma cast_pred_of_one_le {r : ℕ} (hr : 1 ≤ r) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
  rw [Nat.cast_sub hr, Nat.cast_one]

private lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasStrictDerivAt_ringChoose_of_lt {r : ℕ} {x : ℝ}
    (hx : ∀ j ∈ Finset.range r, (j : ℝ) < x) :
    HasStrictDerivAt (fun t : ℝ ↦ Ring.choose t r)
      (Ring.choose x r * ∑ j ∈ Finset.range r, 1 / (x - j)) x := by
  have hprod : HasStrictDerivAt (fun t : ℝ ↦ ∏ j ∈ Finset.range r, (t - (j : ℝ)))
      (∑ i ∈ Finset.range r, (∏ j ∈ (Finset.range r).erase i, (x - (j : ℝ))) • (1 : ℝ)) x :=
    HasStrictDerivAt.fun_finsetProd fun i _ ↦ (hasStrictDerivAt_id x).sub_const (i : ℝ)
  have hdiv := hprod.div_const (r.factorial : ℝ)
  have hfn : (fun t : ℝ ↦ (∏ j ∈ Finset.range r, (t - (j : ℝ))) / (r.factorial : ℝ)) =
      fun t : ℝ ↦ Ring.choose t r := funext fun t ↦ (choose_real_eq_prod t r).symm
  rw [hfn] at hdiv; convert hdiv using 1
  rw [choose_real_eq_prod x r, div_mul_eq_mul_div, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxi : x - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (hx i hi).ne'
  rw [smul_eq_mul, mul_one, mul_one_div, div_eq_iff hxi]
  exact (Finset.prod_erase_mul (Finset.range r) (fun j ↦ x - (j : ℝ)) hi).symm

private lemma sub_natCast_pos_of_sub_one_lt {r j : ℕ} (hj : j ∈ Finset.range r) {x : ℝ}
    (hx : ((r - 1 : ℕ) : ℝ) < x) : 0 < x - (j : ℝ) := by
  have hj_le : (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  linarith

end Helpers

/-! ### Inverse real binomial coefficient `chooseInv` -/

section ChooseInv

/-- For `1 ≤ r` and `0 ≤ u`, `chooseInv r u` is the unique real number `x ≥ r - 1` satisfying
`Ring.choose x r = u`; outside this domain it takes the value `0`. -/
noncomputable def chooseInv (r : ℕ) (u : ℝ) : ℝ :=
  if h : 1 ≤ r ∧ 0 ≤ u then (exists_choose_real_eq h.1 h.2).choose else 0

/-- Definitional unfolding of `chooseInv`. -/
theorem chooseInv_def (r : ℕ) (u : ℝ) :
    chooseInv r u =
      if h : 1 ≤ r ∧ 0 ≤ u then (exists_choose_real_eq h.1 h.2).choose else 0 := by rfl

/-- Defining specification of `chooseInv`: for `1 ≤ r` and `0 ≤ u`, `chooseInv r u ≥ r - 1` and
`Ring.choose (chooseInv r u) r = u`. -/
theorem chooseInv_spec {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    ((r - 1 : ℕ) : ℝ) ≤ chooseInv r u ∧ Ring.choose (chooseInv r u) r = u := by
  simp only [chooseInv_def, hr, hu, and_self, ↓reduceDIte]
  exact (exists_choose_real_eq hr hu).choose_spec

/-- Right-inverse property of `chooseInv` on `[0, ∞)` for `1 ≤ r`. -/
@[simp, grind =]
theorem choose_chooseInv {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    Ring.choose (chooseInv r u) r = u := (chooseInv_spec hr hu).2

/-- Left-inverse property of `chooseInv` on `[r - 1, ∞)` for `1 ≤ r`. -/
@[grind =]
theorem chooseInv_choose {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : ((r - 1 : ℕ) : ℝ) ≤ x) :
    chooseInv r (Ring.choose x r) = x := by
  obtain ⟨hge, heq⟩ := chooseInv_spec hr (choose_real_nonneg_of_sub_one_le hx)
  exact (strictMonoOn_choose_real hr).injOn (mem_Ici.mpr hge) (mem_Ici.mpr hx) heq

/-- Value of `chooseInv r` at `0` for `1 ≤ r`. -/
@[simp, grind =]
theorem chooseInv_zero {r : ℕ} (hr : 1 ≤ r) : chooseInv r 0 = ((r - 1 : ℕ) : ℝ) := by
  rw [← choose_real_self_sub_one hr, chooseInv_choose hr le_rfl]

/-- Value of `chooseInv r` at `1` for `1 ≤ r`. -/
@[simp, grind =]
theorem chooseInv_one {r : ℕ} (hr : 1 ≤ r) : chooseInv r 1 = (r : ℝ) := by
  have h1 : Ring.choose (r : ℝ) r = 1 := by
    rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [← h1, chooseInv_choose hr (by exact_mod_cast Nat.sub_le r 1)]

/-- For `1 ≤ r`, `chooseInv r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_chooseInv {r : ℕ} (hr : 1 ≤ r) : StrictMonoOn (chooseInv r) (Set.Ici 0) := by
  intro u hu v hv huv
  obtain ⟨hu_ge, hu_eq⟩ := chooseInv_spec hr (mem_Ici.mp hu)
  obtain ⟨hv_ge, hv_eq⟩ := chooseInv_spec hr (mem_Ici.mp hv)
  by_contra! hle
  have hch := (strictMonoOn_choose_real hr).monotoneOn (mem_Ici.mpr hv_ge)
    (mem_Ici.mpr hu_ge) hle
  rw [hu_eq, hv_eq] at hch; exact huv.not_ge hch

/-- For `1 ≤ r` and `0 < u`, `r - 1 < chooseInv r u`. -/
theorem lt_chooseInv_of_pos {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    ((r - 1 : ℕ) : ℝ) < chooseInv r u := by
  rw [← chooseInv_zero hr]
  exact strictMonoOn_chooseInv hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu

/-- For `1 ≤ r`, `j ∈ Finset.range r`, and `0 < u`, `0 < chooseInv r u - j`. -/
theorem chooseInv_sub_natCast_pos {r j : ℕ} (hr : 1 ≤ r) (hj : j ∈ Finset.range r)
    {u : ℝ} (hu : 0 < u) : 0 < chooseInv r u - (j : ℝ) :=
  sub_natCast_pos_of_sub_one_lt hj (lt_chooseInv_of_pos hr hu)

/-- For `1 ≤ r` and `0 < u`, `0 < chooseInv r u - r + 1`. -/
theorem chooseInv_sub_add_one_pos {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    0 < chooseInv r u - (r : ℝ) + 1 := by
  linarith [lt_chooseInv_of_pos hr hu, cast_pred_of_one_le hr]

/-- For `1 ≤ r` and `1 ≤ u`, `(r : ℝ) ≤ chooseInv r u`. -/
theorem le_chooseInv_of_one_le {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 1 ≤ u) :
    (r : ℝ) ≤ chooseInv r u := by
  rw [← chooseInv_one hr]
  exact (strictMonoOn_chooseInv hr).monotoneOn (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr (zero_le_one.trans hu)) hu

/-- For `1 ≤ r`, `chooseInv r` is continuous on `[0, ∞)`. -/
theorem continuousOn_chooseInv {r : ℕ} (hr : 1 ≤ r) : ContinuousOn (chooseInv r) (Set.Ici 0) := by
  have himg : chooseInv r '' Set.Ici 0 = Set.Ici ((r - 1 : ℕ) : ℝ) := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩; exact mem_Ici.mpr (chooseInv_spec hr (mem_Ici.mp hu)).1
    · intro hx
      exact ⟨Ring.choose x r, mem_Ici.mpr (choose_real_nonneg_of_sub_one_le (mem_Ici.mp hx)),
        chooseInv_choose hr (mem_Ici.mp hx)⟩
  intro u hu
  rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
  · refine (strictMonoOn_chooseInv hr).continuousWithinAt_right_of_surjOn self_mem_nhdsWithin ?_
    intro x hx; rw [mem_Ioi, chooseInv_zero hr] at hx
    exact ⟨Ring.choose x r, mem_Ici.mpr (choose_real_nonneg_of_sub_one_le hx.le),
      chooseInv_choose hr hx.le⟩
  · refine ((strictMonoOn_chooseInv hr).continuousAt_of_image_mem_nhds (Ici_mem_nhds hu_pos) ?_
      ).continuousWithinAt
    rw [himg]; exact Ici_mem_nhds (lt_chooseInv_of_pos hr hu_pos)

/-- Strict derivative of `chooseInv r` at `u > 0` for `1 ≤ r`. -/
theorem hasStrictDerivAt_chooseInv {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    HasStrictDerivAt (chooseInv r)
      (u * ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j))⁻¹ u := by
  have hx_lt := lt_chooseInv_of_pos hr hu
  have hcont := (continuousOn_chooseInv hr).continuousAt (Ici_mem_nhds hu)
  have hf : HasStrictDerivAt (fun t : ℝ ↦ Ring.choose t r)
      (u * ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j)) (chooseInv r u) := by
    have h := hasStrictDerivAt_ringChoose_of_lt (r := r) (x := chooseInv r u) fun j hj ↦
      sub_pos.mp (sub_natCast_pos_of_sub_one_lt hj hx_lt)
    rwa [choose_chooseInv hr hu.le] at h
  have hsum_pos : 0 < ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j) :=
    Finset.sum_pos (fun j hj ↦ one_div_pos.mpr (sub_natCast_pos_of_sub_one_lt hj hx_lt))
      ⟨0, Finset.mem_range.mpr hr⟩
  have hev : ∀ᶠ y in 𝓝 u, Ring.choose (chooseInv r y) r = y := by
    filter_upwards [Ici_mem_nhds hu] with y hy using choose_chooseInv hr (mem_Ici.mp hy)
  exact hf.of_local_left_inverse hcont (mul_pos hu hsum_pos).ne' hev

/-- Derivative of `chooseInv r` at `u > 0` for `1 ≤ r`. -/
theorem hasDerivAt_chooseInv {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (chooseInv r) (u * ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j))⁻¹ u :=
  (hasStrictDerivAt_chooseInv hr hu).hasDerivAt

/-- For `1 ≤ r`, `chooseInv r` is continuously differentiable (`C¹`) on `(0, ∞)`. -/
theorem contDiffOn_chooseInv {r : ℕ} (hr : 1 ≤ r) : ContDiffOn ℝ 1 (chooseInv r) (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun u hu ↦ (hasDerivAt_chooseInv hr hu).differentiableAt.differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ fun u hu ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioi hu, (hasDerivAt_chooseInv hr hu).deriv]
  have hci : ContinuousOn (chooseInv r) (Set.Ioi 0) :=
    (continuousOn_chooseInv hr).mono Ioi_subset_Ici_self
  have hsum_cont : ContinuousOn (fun u ↦ ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j))
      (Set.Ioi 0) :=
    continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.div continuousOn_const
      (hci.sub continuousOn_const) fun u hu ↦
        (sub_natCast_pos_of_sub_one_lt hj (lt_chooseInv_of_pos hr hu)).ne'
  refine (continuousOn_id.mul hsum_cont).inv₀ fun u hu ↦ ?_
  have hsum_pos : 0 < ∑ j ∈ Finset.range r, 1 / (chooseInv r u - j) :=
    Finset.sum_pos (fun j hj ↦ one_div_pos.mpr
      (sub_natCast_pos_of_sub_one_lt hj (lt_chooseInv_of_pos hr hu))) ⟨0, Finset.mem_range.mpr hr⟩
  exact (mul_pos hu hsum_pos).ne'

end ChooseInv

/-! ### Harmonic parameter, upper Lovász branch, and quadratic branch -/

section LovaszUpper

/-- The `r`-th harmonic sum `∑ i ∈ Finset.Icc 1 r, 1 / i` in `ℝ`. -/
noncomputable def harmonicSum (r : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / i

/-- Definitional unfolding of `harmonicSum`. -/
theorem harmonicSum_def (r : ℕ) : harmonicSum r = ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / i := by rfl

/-- For `1 ≤ r`, `0 < harmonicSum r`. -/
theorem harmonicSum_pos {r : ℕ} (hr : 1 ≤ r) : 0 < harmonicSum r := by
  rw [harmonicSum_def]
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; positivity

/-- For `2 ≤ r`, `3 / 2 ≤ harmonicSum r`. -/
theorem three_div_two_le_harmonicSum {r : ℕ} (hr : 2 ≤ r) : (3 : ℝ) / 2 ≤ harmonicSum r := by
  rw [harmonicSum_def]
  have h2 : ∑ i ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (i : ℝ) = 3 / 2 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; norm_num
  rw [← h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr)
    fun _ _ _ ↦ by positivity

/-- Reciprocal harmonic parameter `ε_r = (harmonicSum r)⁻¹`. -/
noncomputable def lovaszEps (r : ℕ) : ℝ := (harmonicSum r)⁻¹

/-- Definitional unfolding of `lovaszEps`. -/
theorem lovaszEps_def (r : ℕ) : lovaszEps r = (harmonicSum r)⁻¹ := by rfl

/-- For `1 ≤ r`, `0 < lovaszEps r`. -/
theorem lovaszEps_pos {r : ℕ} (hr : 1 ≤ r) : 0 < lovaszEps r := inv_pos.mpr (harmonicSum_pos hr)

/-- For `2 ≤ r`, `lovaszEps r ≤ 2 / 3`. -/
theorem lovaszEps_le_two_div_three {r : ℕ} (hr : 2 ≤ r) : lovaszEps r ≤ 2 / 3 := by
  rw [lovaszEps_def]
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 3 / 2) (three_div_two_le_harmonicSum hr)
  norm_num at hinv; exact hinv

/-- For `2 ≤ r`, `lovaszEps r < 1`. -/
theorem lovaszEps_lt_one {r : ℕ} (hr : 2 ≤ r) : lovaszEps r < 1 :=
  (lovaszEps_le_two_div_three hr).trans_lt (by norm_num)

/-- Upper Lovász branch `lovaszUpper r u = Ring.choose (chooseInv r u) (r - 1)`. -/
noncomputable def lovaszUpper (r : ℕ) (u : ℝ) : ℝ := Ring.choose (chooseInv r u) (r - 1)

/-- Definitional unfolding of `lovaszUpper`. -/
theorem lovaszUpper_def (r : ℕ) (u : ℝ) :
    lovaszUpper r u = Ring.choose (chooseInv r u) (r - 1) := by rfl

/-- Evaluation of `lovaszUpper r` on `Ring.choose x r` for `x ≥ r - 1`. -/
@[grind =]
theorem lovaszUpper_choose {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : ((r - 1 : ℕ) : ℝ) ≤ x) :
    lovaszUpper r (Ring.choose x r) = Ring.choose x (r - 1) := by
  rw [lovaszUpper_def, chooseInv_choose hr hx]

/-- Value of `lovaszUpper r` at `1` for `1 ≤ r`. -/
@[simp, grind =]
theorem lovaszUpper_one {r : ℕ} (hr : 1 ≤ r) : lovaszUpper r 1 = (r : ℝ) := by
  rw [lovaszUpper_def, chooseInv_one hr, Ring.choose_natCast]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]

/-- Absorption identity relating `lovaszUpper r u` and `chooseInv r u` for `1 ≤ r` and `0 ≤ u`. -/
theorem mul_lovaszUpper_eq {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (chooseInv r u - (r : ℝ) + 1) * lovaszUpper r u = (r : ℝ) * u := by
  have habs := choose_real_sub_one_add_one (chooseInv r u) (r - 1)
  have hr_cast := cast_pred_of_one_le hr
  have hr_cast' : ((r - 1 : ℕ) + 1 : ℝ) = (r : ℝ) := by rw [hr_cast, sub_add_cancel]
  rw [Nat.sub_add_cancel hr, hr_cast', choose_chooseInv hr hu, hr_cast] at habs
  rw [lovaszUpper_def]; linarith

/-- Positivity of `lovaszUpper r u` for `1 ≤ r` and `0 < u`. -/
theorem lovaszUpper_pos {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    0 < lovaszUpper r u := by
  have hmul : 0 < (chooseInv r u - (r : ℝ) + 1) * lovaszUpper r u := by
    rw [mul_lovaszUpper_eq hr hu.le]; positivity
  exact pos_of_mul_pos_right hmul (chooseInv_sub_add_one_pos hr hu).le

/-- Positivity of the partial reciprocal sum `∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j)`
for `2 ≤ r` and `0 < u`. -/
theorem sum_inv_sub_range_pred_pos {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) :
    0 < ∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j) := by
  have hx := lt_chooseInv_of_pos (by omega : 1 ≤ r) hu
  refine Finset.sum_pos (fun j hj ↦ one_div_pos.mpr ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  exact sub_natCast_pos_of_sub_one_lt
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) hx

/-- Derivative of `lovaszUpper r` on `(0, ∞)` for `2 ≤ r`. -/
theorem hasDerivAt_lovaszUpper {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (lovaszUpper r)
      ((((chooseInv r u - r + 1) +
        (∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j))⁻¹) / r)⁻¹) u := by
  have hr1 : 1 ≤ r := by omega
  let x := chooseInv r u
  have hx_lt : ((r - 1 : ℕ) : ℝ) < x := lt_chooseInv_of_pos hr1 hu
  have hch_deriv : HasDerivAt (fun t : ℝ ↦ Ring.choose t (r - 1))
      (lovaszUpper r u * ∑ j ∈ Finset.range (r - 1), 1 / (x - j)) x := by
    have h := (hasStrictDerivAt_ringChoose_of_lt (r := r - 1) (x := x) fun j hj ↦ by
      have hj' : j ∈ Finset.range r :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      exact sub_pos.mp (sub_natCast_pos_of_sub_one_lt hj' hx_lt)).hasDerivAt
    rwa [← lovaszUpper_def] at h
  have hcomp := HasDerivAt.comp (h₂ := fun t : ℝ ↦ Ring.choose t (r - 1)) (h := chooseInv r) u
    hch_deriv (hasDerivAt_chooseInv hr1 hu)
  change HasDerivAt (lovaszUpper r) _ u at hcomp
  convert hcomp using 1
  let S : ℝ := ∑ j ∈ Finset.range (r - 1), 1 / (x - j)
  have hS_pos : 0 < S := sum_inv_sub_range_pred_pos hr hu
  have hL_pos : 0 < lovaszUpper r u := lovaszUpper_pos hr1 hu
  have hxr_pos : 0 < x - (r : ℝ) + 1 := chooseInv_sub_add_one_pos hr1 hu
  have hsum_r : ∑ j ∈ Finset.range r, 1 / (x - j) = S + 1 / (x - (r : ℝ) + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, Finset.sum_range_succ]
    rw [show x - ((r - 1 : ℕ) : ℝ) = x - (r : ℝ) + 1 by linarith [cast_pred_of_one_le hr1]]
  change (((x - (r : ℝ) + 1 + S⁻¹) / (r : ℝ))⁻¹) =
    (lovaszUpper r u * S) * (u * ∑ j ∈ Finset.range r, 1 / (x - j))⁻¹
  rw [hsum_r]
  have habs : (x - (r : ℝ) + 1) * lovaszUpper r u = (r : ℝ) * u := mul_lovaszUpper_eq hr1 hu.le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  field_simp; nlinarith

/-- Explicit reciprocal-derivative formula for `lovaszUpper r` on `(0, ∞)` when `2 ≤ r`. -/
theorem inv_deriv_lovaszUpper {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) :
    (deriv (lovaszUpper r) u)⁻¹ =
      ((chooseInv r u - r + 1) +
        (∑ j ∈ Finset.range (r - 1), 1 / (chooseInv r u - j))⁻¹) / r := by
  rw [(hasDerivAt_lovaszUpper hr hu).deriv, inv_inv]

/-- At `u = 1`, the derivative of `lovaszUpper r` equals `r * (1 - lovaszEps r)` for `2 ≤ r`. -/
theorem deriv_lovaszUpper_one {r : ℕ} (hr : 2 ≤ r) :
    deriv (lovaszUpper r) 1 = r * (1 - lovaszEps r) := by
  have hd := (hasDerivAt_lovaszUpper hr zero_lt_one).deriv
  rw [chooseInv_one (by omega)] at hd
  have hsum_eq : ∑ j ∈ Finset.range (r - 1), 1 / ((r : ℝ) - j) = harmonicSum r - 1 := by
    have hbij : ∑ j ∈ Finset.range (r - 1), 1 / ((r : ℝ) - j) =
        ∑ i ∈ Finset.Icc 2 r, (1 : ℝ) / i := by
      refine Finset.sum_nbij (fun j ↦ r - j) ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      · intro i hi; obtain ⟨hi2, hir⟩ := Finset.mem_Icc.mp hi
        exact ⟨r - i, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j hj; rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega : j ≤ r)]
    have hsplit : harmonicSum r = 1 + ∑ i ∈ Finset.Icc 2 r, (1 : ℝ) / i := by
      rw [harmonicSum_def, show Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      norm_num
    linarith
  have hH_gt : 1 < harmonicSum r := by linarith [three_div_two_le_harmonicSum hr]
  have hH_pos : 0 < harmonicSum r := by linarith
  have hH_sub_pos : 0 < harmonicSum r - 1 := by linarith
  rw [hd, hsum_eq, lovaszEps_def]; field_simp; ring

/-- Closed-form benchmark identity for `lovaszUpper` at `r = 2`:
`lovaszUpper 2 u = (1 + √(1 + 8 u)) / 2` for every `u ≥ 0`. -/
theorem lovaszUpper_two_eq {u : ℝ} (hu : 0 ≤ u) :
    lovaszUpper 2 u = (1 + Real.sqrt (1 + 8 * u)) / 2 := by
  obtain ⟨hx_ge, hx_ch⟩ := chooseInv_spec (r := 2) (by omega) hu
  norm_num at hx_ge
  have hup : lovaszUpper 2 u = chooseInv 2 u := by simp [lovaszUpper_def]
  rw [choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one] at hx_ch
  norm_num at hx_ch
  have hsq : (2 * chooseInv 2 u - 1) ^ 2 = 1 + 8 * u := by nlinarith
  rw [hup, show Real.sqrt (1 + 8 * u) = 2 * chooseInv 2 u - 1 by
    rw [← hsq, Real.sqrt_sq (by linarith)]]; ring

/-- Bukh's quadratic lower-branch candidate `r * (u + lovaszEps r * (u - u ^ 2))`. -/
noncomputable def bukhLovaszQuad (r : ℕ) (u : ℝ) : ℝ := r * (u + lovaszEps r * (u - u ^ 2))

/-- Function-level unfolding of `bukhLovaszQuad`. -/
theorem bukhLovaszQuad_def (r : ℕ) :
    bukhLovaszQuad r = fun u ↦ r * (u + lovaszEps r * (u - u ^ 2)) := by rfl

/-- Pointwise evaluation of `bukhLovaszQuad`. -/
@[simp, grind =]
theorem bukhLovaszQuad_apply (r : ℕ) (u : ℝ) :
    bukhLovaszQuad r u = r * (u + lovaszEps r * (u - u ^ 2)) := by rfl

/-- Derivative of `bukhLovaszQuad r` at every `u : ℝ`. -/
theorem hasDerivAt_bukhLovaszQuad (r : ℕ) (u : ℝ) :
    HasDerivAt (bukhLovaszQuad r) (r * (1 + lovaszEps r * (1 - 2 * u))) u := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hsq : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * u) u := by
    have hpow : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := funext fun t ↦ sq t
    have hd := hid.fun_sub (hpow ▸ hid.fun_mul hid)
    convert hd using 1; ring
  have hsum := hid.fun_add (hsq.const_mul (lovaszEps r))
  have hmul := hsum.const_mul (r : ℝ)
  have hfn : (fun t : ℝ ↦ (r : ℝ) * (t + lovaszEps r * (t - t ^ 2))) = bukhLovaszQuad r :=
    funext fun t ↦ (bukhLovaszQuad_apply r t).symm
  rwa [hfn] at hmul

/-- Explicit `deriv` formula for `bukhLovaszQuad r` at every `u : ℝ`. -/
theorem deriv_bukhLovaszQuad (r : ℕ) (u : ℝ) :
    deriv (bukhLovaszQuad r) u = r * (1 + lovaszEps r * (1 - 2 * u)) :=
  (hasDerivAt_bukhLovaszQuad r u).deriv

end LovaszUpper

end Papers.arxiv_1009_2375
