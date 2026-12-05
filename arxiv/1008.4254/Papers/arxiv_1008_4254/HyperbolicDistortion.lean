module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barkat A. Bhayo, Vladimir Božin, David Kalaj,
   and Matti Vuorinen, "Norm inequalities for vector functions", arXiv:1008.4254 (v1),
   https://arxiv.org/abs/1008.4254. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_1008_4254.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_1008_4254.Preliminaries

/-!
# Hyperbolic and Poincaré-Ball Radial Distortion Inequalities

Inverse-hyperbolic monotonicity lemmas, Cayley-logarithm power inequalities, Poincaré-ball radial
distortion from the origin (with $K^{9 / 10}$ sharpness), and the hyperbolic minorant
$p_K(r) = 1 / \cosh(\mathrm{arcosh}(1 / r) / K)$ from the second half of Section 2 of Barkat A.
Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions*
(`arXiv:1008.4254v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».strictAntiOn_mul_artanh_inv_cosh_mul_sinh`,
  `Papers.«arxiv-1008.4254».strictMonoOn_mul_artanh_inv_cosh_mul_sinh`,
  `Papers.«arxiv-1008.4254».tendsto_mul_artanh_inv_cosh_mul_sinh_nhds_one`,
  `Papers.«arxiv-1008.4254».tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhds_one`: monotonicity and
  $K \to 1$ limits of hyperbolic expressions in $u = \mathrm{arcosh}(1 / r) / K$.
- `Papers.«arxiv-1008.4254».logShiftQuotient`, `Papers.«arxiv-1008.4254».tanhHalfDecayQuotient`,
  `Papers.«arxiv-1008.4254».not_monotoneOn_logShiftQuotient_exp_one`,
  `Papers.«arxiv-1008.4254».strictMonoOn_logShiftQuotient`,
  `Papers.«arxiv-1008.4254».monotoneOn_logShiftQuotient`,
  `Papers.«arxiv-1008.4254».image_logShiftQuotient_tanhHalf_Ioi`,
  `Papers.«arxiv-1008.4254».strictMonoOn_tanhHalfDecayQuotient`,
  `Papers.«arxiv-1008.4254».image_tanhHalfDecayQuotient_Ioi`: shift and decay quotients,
  counterexample at $t = e$, and sharp monotonicity and range on $(1, \infty)$.
- `Papers.«arxiv-1008.4254».log_one_add_rpow_inv_div_sub_le_mul_log`,
  `Papers.«arxiv-1008.4254».log_one_add_rpow_inv_div_sub_le_mul_log_rpow`,
  `Papers.«arxiv-1008.4254».log_one_add_rpow_inv_div_sub_le_mul_max`: Cayley-logarithm radial
  power bounds.
- `Papers.«arxiv-1008.4254».poincareBallDist_zero_radialTwoExp_le`,
  `Papers.«arxiv-1008.4254».poincareBallDist_zero_radialTwoExp_complex_le`,
  `Papers.«arxiv-1008.4254».poincareBallDist_zero_radialTwoExp_euclidean_le`,
  `Papers.«arxiv-1008.4254».exists_lt_poincareBallDist_radialTwoExp_nine_tenths`,
  `Papers.«arxiv-1008.4254».exists_complex_lt_poincareBallDist_radialTwoExp_nine_tenths`:
  Poincaré-ball radial distortion from the origin and $K^{9 / 10}$ sharpness.
- `Papers.«arxiv-1008.4254».sechArcoshDiv`, `Papers.«arxiv-1008.4254».sechDistortionConst`,
  `Papers.«arxiv-1008.4254».strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max_Ioc`,
  `Papers.«arxiv-1008.4254».strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max_Ico`,
  `Papers.«arxiv-1008.4254».log_one_add_sechArcoshDiv_div_sub_le`,
  `Papers.«arxiv-1008.4254».tendsto_sechDistortionConst_nhdsGE_one`: hyperbolic minorant $p_K(r)$,
  distortion constant $c_3(K)$, unimodality, and $K \to 1$ limit.

## Source correspondence

Read against Section 2 of `main.tex` (`arXiv:1008.4254v1`):
- Lemma 2.5: `strictAntiOn_mul_artanh_inv_cosh_mul_sinh`,
  `strictMonoOn_mul_artanh_inv_cosh_mul_sinh`, `tendsto_mul_artanh_inv_cosh_mul_sinh_nhds_one`,
  `tendsto_mul_artanh_inv_cosh_mul_sinh_nhdsGT_one`,
  `tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhds_one`,
  `tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhdsGT_one`.
- Lemma 2.6: `logShiftQuotient`, `tanhHalfDecayQuotient`, `logShiftQuotient_exp_one_denom_pos`,
  `logShiftQuotient_exp_one_four_lt_two`, `not_monotoneOn_logShiftQuotient_exp_one`,
  `strictMonoOn_logShiftQuotient`, `monotoneOn_logShiftQuotient`,
  `tendsto_logShiftQuotient_nhdsGT_one`, `tendsto_logShiftQuotient_atTop`,
  `image_logShiftQuotient_tanhHalf_Ioi`, `strictMonoOn_tanhHalfDecayQuotient`,
  `tendsto_tanhHalfDecayQuotient_nhdsGT_one`, `tendsto_tanhHalfDecayQuotient_atTop`,
  `image_tanhHalfDecayQuotient_Ioi`.
- Lemma 2.7 / Eq. (2.8), Lemma 2.9 / Eq. (2.10), Corollary 2.11 / Eq. (2.12):
  `log_one_add_rpow_inv_div_sub_le_mul_log`, `log_one_add_rpow_inv_div_sub_le_mul_log_rpow`,
  `log_one_add_rpow_inv_div_sub_le_mul_log_rpow_of_mem_Icc`,
  `log_one_add_rpow_inv_div_sub_le_mul_max`.
- Theorem 2.13 / Eq. (2.14) and Remark 2.15: `poincareBallDist_zero_radialTwoExp_le`,
  `poincareBallDist_zero_radialTwoExp_complex_le`,
  `poincareBallDist_zero_radialTwoExp_euclidean_le`,
  `exists_lt_poincareBallDist_radialTwoExp_nine_tenths`,
  `exists_complex_lt_poincareBallDist_radialTwoExp_nine_tenths`.
- Lemma 2.16, Theorem 2.18: `sechArcoshDiv`, `sechDistortionConst`, `sechArcoshDiv_mem_Ioo`,
  `sechArcoshDiv_one`, `sechDistortionConst_one`,
  `strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max_Ioc`,
  `strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max`,
  `strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max_Ico`,
  `strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max`, `log_one_add_sechArcoshDiv_div_sub_le`,
  `tendsto_sechDistortionConst_nhds_one`, `tendsto_sechDistortionConst_nhdsGE_one`,
  `tendsto_sechDistortionConst_nhdsGT_one`.

## Formalization notes

- Lemma 2.6(1) (`arXiv:1008.4254v1`): the source text states a $t > 0$ monotonicity hypothesis for
  $K \mapsto (K - \log(1 / t)) / (t^{2 / K} (K + \log(1 / t)))$ on $K > 1$. This statement
  discrepancy occurs for $t > 1$: at $t = e$, where the denominator $e^{2 / K} (K - 1)$ is
  strictly positive on $(1, \infty)$, the value at $K = 4$ is strictly less than at $K = 2$
  (`not_monotoneOn_logShiftQuotient_exp_one`). Strict monotonicity holds for $t \in (0, 1)$ and
  non-strict monotonicity for $t \in (0, 1]$, covering $t = t_0 \in (0, 1)$. See
  `Papers/arxiv-1008.4254/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_1008_4254

/-! ### Private calculus and interval-image helpers -/

private lemma strictMonoOn_Ioi_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x > a, HasDerivAt f (f' x) x) (hpos : ∀ x > a, 0 < f' x) : StrictMonoOn f (Ioi a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hd x hx).deriv]; exact hpos x hx

private lemma strictAntiOn_Ioi_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x > a, HasDerivAt f (f' x) x) (hneg : ∀ x > a, f' x < 0) : StrictAntiOn f (Ioi a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hd x hx).deriv]; exact hneg x hx

private lemma strictMonoOn_Ioo_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hpos x hx

private lemma strictAntiOn_Ioo_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Ioo a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hneg x hx

private lemma strictMonoOn_Ico_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ico a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Ico a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ico] at hx; rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]; exact hpos x hx

private lemma hasDerivAt_const_rpow_div {c a x : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c ^ (a / y)) (c ^ (a / x) * (-a * Real.log c / x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log c * (a * y⁻¹))
      (Real.log c * (a * (-(x ^ 2)⁻¹))) x :=
    ((hasDerivAt_inv hx).const_mul a).const_mul (Real.log c)
  refine (h1.exp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [rpow_def_of_pos hc, div_eq_mul_inv]
  · rw [rpow_def_of_pos hc]; field_simp [hx]

private lemma hasDerivAt_rpow_const_of_pos {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
  have he := ((hasDerivAt_log hx.ne').mul_const p).exp
  refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hx] with y hy
    rw [rpow_def_of_pos hy]
  · rw [← rpow_def_of_pos hx, rpow_sub hx, rpow_one]; field_simp [hx.ne']

private lemma sq_rpow_one_div {s K : ℝ} (hs : 0 ≤ s) : (s ^ (1 / K)) ^ 2 = s ^ (2 / K) := by
  rw [← rpow_natCast, ← rpow_mul hs]; congr 1; push_cast; ring

private lemma log_one_add_div_one_sub_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) = 2 * Real.artanh t := by
  rw [Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩]; ring

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hsq : Real.log x = 2 * Real.log √x := by
    conv_lhs => rw [← sq_sqrt hx.le, Real.log_pow]
    ring
  linarith [Real.log_le_sub_one_of_pos (sqrt_pos.mpr hx)]


private lemma image_Ioi_eq_Ioo_of_continuousOn_tendsto {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Ioi a)) (hmono : StrictMonoOn f (Ioi a))
    (ha : Tendsto f (𝓝[>] a) (𝓝 b)) (htop : Tendsto f atTop (𝓝 c)) :
    f '' Ioi a = Ioo b c := by
  ext y
  refine ⟨fun ⟨x, hx, hfx⟩ ↦ ?_, fun ⟨hyb, hyc⟩ ↦ ?_⟩
  · subst hfx
    have hxa : a < x := mem_Ioi.mp hx
    obtain ⟨z₁, hz₁a, hz₁x⟩ := exists_between hxa
    have hmem : ∀ᶠ t in 𝓝[>] a, f t ≤ f z₁ := by
      filter_upwards [Ioo_mem_nhdsGT hz₁a] with t ht using (hmono ht.1 hz₁a ht.2).le
    have hx1 : x < x + 1 := by linarith
    have hge : f (x + 1) ≤ c := ge_of_tendsto htop
      ((eventually_gt_atTop (x + 1)).mono fun t ht ↦
        (hmono (hxa.trans hx1) ((hxa.trans hx1).trans ht) ht).le)
    exact ⟨(le_of_tendsto ha hmem).trans_lt (hmono hz₁a hx hz₁x),
      (hmono hx (hxa.trans hx1) hx1).trans_le hge⟩
  · obtain ⟨x₁, hx₁_lt, hx₁_gt⟩ :=
      ((ha.eventually (eventually_lt_nhds hyb)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, hx₂_gt, hx₁₂⟩ :=
      ((htop.eventually (eventually_gt_nhds hyc)).and (eventually_gt_atTop x₁)).exists
    have hsub : Icc x₁ x₂ ⊆ Ioi a := fun _ ht ↦ hx₁_gt.trans_le ht.1
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hx₁₂.le (hcont.mono hsub)
      ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact ⟨x, hsub hx_mem, hfx⟩


/-! ### Inverse-hyperbolic auxiliary functions in `u = \mathrm{arcosh}(1 / r) / K` -/

private lemma strictMonoOn_artanh_Ioo : StrictMonoOn Real.artanh (Ioo (-1 : ℝ) 1) :=
  strictMonoOn_Ioo_of_hasDerivAt_pos (fun _ hx ↦ Real.hasDerivAt_artanh hx) fun x hx ↦
    inv_pos.mpr (by nlinarith [hx.1, hx.2])

private lemma self_lt_artanh {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t < Real.artanh t := by
  have hmono := strictMonoOn_Ico_of_hasDerivAt_pos (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ Real.artanh x - x)
    (fun x hx ↦ (Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩).sub (hasDerivAt_id' x))
    fun x hx ↦ sub_pos.mpr ((one_lt_inv₀ (by nlinarith [hx.1, hx.2])).mpr (by nlinarith [hx.1]))
  simpa using hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

private lemma artanh_lt_self_div_one_sub_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.artanh t < t / (1 - t ^ 2) := by
  have hmono := strictMonoOn_Ico_of_hasDerivAt_pos (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ x / (1 - x ^ 2) - Real.artanh x)
    (f' := fun x ↦ 2 * x ^ 2 / (1 - x ^ 2) ^ 2) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · simpa using hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  · have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact (((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).const_sub 1) h1x.ne').sub
      (Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩)).congr_deriv
      (by field_simp [h1x.ne']; ring)
  · have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hx0 : 0 < x := hx.1
    positivity

private lemma inv_cosh_mem_Ioo {u : ℝ} (hu : 0 < u) : (Real.cosh u)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (Real.cosh_pos u), inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr hu.ne')⟩

private lemma one_sub_inv_cosh_sq {u : ℝ} :
    1 - ((Real.cosh u)⁻¹) ^ 2 = Real.sinh u ^ 2 / Real.cosh u ^ 2 := by
  have hc_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc_ne]; linarith

private lemma hasDerivAt_artanh_inv_cosh {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ ↦ Real.artanh (Real.cosh u)⁻¹) (-(Real.sinh u)⁻¹) u := by
  have hc_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hs_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hmem := inv_cosh_mem_Ioo hu
  have hinv : HasDerivAt (fun u : ℝ ↦ (Real.cosh u)⁻¹) (-Real.sinh u / Real.cosh u ^ 2) u :=
    ((Real.hasDerivAt_cosh u).inv hc_ne).congr_deriv (by ring)
  refine (hinv.artanh ⟨by linarith [hmem.1], hmem.2⟩).congr_deriv ?_
  rw [one_sub_inv_cosh_sq]; field_simp [hc_ne, hs_ne]

private lemma strictMonoOn_artanh_inv_cosh_mul_sinh :
    StrictMonoOn (fun u : ℝ ↦ Real.artanh (Real.cosh u)⁻¹ * Real.sinh u) (Ioi 0) := by
  refine strictMonoOn_Ioi_of_hasDerivAt_pos
    (f' := fun u ↦ Real.artanh (Real.cosh u)⁻¹ * Real.cosh u - 1) (fun u hu ↦ ?_) fun u hu ↦ ?_
  · have hs_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    exact ((hasDerivAt_artanh_inv_cosh hu).mul (Real.hasDerivAt_sinh u)).congr_deriv
      (by field_simp [hs_ne]; ring)
  · have hmul := mul_lt_mul_of_pos_right (self_lt_artanh (inv_cosh_mem_Ioo hu)) (Real.cosh_pos u)
    rw [inv_mul_cancel₀ (Real.cosh_pos u).ne'] at hmul
    linarith

private lemma tendsto_artanh_inv_cosh_mul_sinh_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ Real.artanh (Real.cosh u)⁻¹ * Real.sinh u) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun u : ℝ ↦ 2 * √((Real.cosh u + 1) * Real.sinh u)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ 2 * √((Real.cosh u + 1) * Real.sinh u)) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds.squeeze' hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using
      mul_nonneg (Real.artanh_nonneg (inv_cosh_mem_Ioo hu).1.le) (Real.sinh_pos_iff.mpr hu).le
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hc_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hc_gt : 1 < Real.cosh u := Real.one_lt_cosh.mpr hu.ne'
    have hs_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hmem := inv_cosh_mem_Ioo hu
    rw [Real.artanh_eq_half_log ⟨by linarith [hmem.1], hmem.2.le⟩]
    have harg : (1 + (Real.cosh u)⁻¹) / (1 - (Real.cosh u)⁻¹) =
        ((Real.cosh u + 1) / Real.sinh u) ^ 2 := by
      rw [show (1 + (Real.cosh u)⁻¹) / (1 - (Real.cosh u)⁻¹) =
          (Real.cosh u + 1) / (Real.cosh u - 1) by
        field_simp [hc_pos.ne', (by linarith [hmem.2] : 1 - (Real.cosh u)⁻¹ ≠ 0)]]
      field_simp [(sub_pos.mpr hc_gt).ne', hs_pos.ne']
      nlinarith [Real.cosh_sq_sub_sinh_sq u]
    rw [harg, Real.log_pow]
    calc
      1 / 2 * (↑(2 : ℕ) * Real.log ((Real.cosh u + 1) / Real.sinh u)) * Real.sinh u
        = Real.log ((Real.cosh u + 1) / Real.sinh u) * Real.sinh u := by push_cast; ring
      _ ≤ 2 * √((Real.cosh u + 1) / Real.sinh u) * Real.sinh u :=
        mul_le_mul_of_nonneg_right (log_le_two_mul_sqrt (by positivity)) hs_pos.le
      _ = 2 * √((Real.cosh u + 1) * Real.sinh u) := by
        rw [sqrt_div (by positivity), sqrt_mul (by positivity)]
        field_simp [(sqrt_pos.mpr hs_pos).ne']; rw [sq_sqrt hs_pos.le]

private lemma self_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.sinh x - x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sinh y - y) (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
    rw [hd.deriv]; linarith [Real.one_le_cosh x]
  simpa using hmono self_mem_Ici hu hu

private lemma strictAntiOn_artanh_inv_cosh_mul_sinh_div :
    StrictAntiOn (fun u : ℝ ↦ Real.artanh (Real.cosh u)⁻¹ * Real.sinh u / u) (Ioi 0) := by
  set N : ℝ → ℝ := fun u ↦
    if u ≤ 0 then 0 else u * (Real.artanh (Real.cosh u)⁻¹ * Real.cosh u - 1) -
      Real.artanh (Real.cosh u)⁻¹ * Real.sinh u
  have hN_deriv : ∀ u > (0 : ℝ), HasDerivAt N
      (u * (Real.artanh (Real.cosh u)⁻¹ * Real.sinh u - Real.cosh u / Real.sinh u)) u := by
    intro u hu
    have hs_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    have h1 := ((hasDerivAt_artanh_inv_cosh hu).mul (Real.hasDerivAt_cosh u)).sub_const 1
    have h2 : HasDerivAt
        (fun x ↦ x * (Real.artanh (Real.cosh x)⁻¹ * Real.cosh x - 1) -
          Real.artanh (Real.cosh x)⁻¹ * Real.sinh x)
        (1 * (Real.artanh (Real.cosh u)⁻¹ * Real.cosh u - 1) +
          u * (-(Real.sinh u)⁻¹ * Real.cosh u + Real.artanh (Real.cosh u)⁻¹ * Real.sinh u) -
          (-(Real.sinh u)⁻¹ * Real.sinh u + Real.artanh (Real.cosh u)⁻¹ * Real.cosh u)) u :=
      ((hasDerivAt_id' u).mul h1).sub ((hasDerivAt_artanh_inv_cosh hu).mul (Real.hasDerivAt_sinh u))
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by field_simp [hs_ne]; ring)
    filter_upwards [eventually_gt_nhds hu] with x hx using by simp [N, not_le.mpr hx]
  have hN_tendsto : Tendsto N (𝓝[>] 0) (𝓝 0) := by
    have hphi := tendsto_artanh_inv_cosh_mul_sinh_nhdsGT_zero
    have hup : Tendsto (fun u : ℝ ↦
        Real.artanh (Real.cosh u)⁻¹ * Real.sinh u * Real.cosh u) (𝓝[>] 0) (𝓝 0) := by
      simpa using hphi.mul (Real.continuous_cosh.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    have hu_artanh : Tendsto (fun u : ℝ ↦ u * Real.artanh (Real.cosh u)⁻¹ * Real.cosh u)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.squeeze' hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using mul_nonneg
          (mul_nonneg hu.le (Real.artanh_nonneg (inv_cosh_mem_Ioo hu).1.le)) (Real.cosh_pos u).le
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        rw [mul_comm u]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (self_le_sinh hu.le)
          (Real.artanh_nonneg (inv_cosh_mem_Ioo hu).1.le)) (Real.cosh_pos u).le
    have hlin : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hdiff := (hu_artanh.sub hlin).sub hphi
    rw [sub_zero, sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp only [N, ite_eq_right (not_le.mpr hu)]; ring
  have hN_anti : StrictAntiOn N (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun u hu ↦ ?_
    · intro u hu
      rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hpos
      · change Tendsto N (𝓝[Ici 0] 0) (𝓝 (N 0))
        rw [← insert_Ioi, nhdsWithin_insert, Filter.tendsto_sup]
        exact ⟨tendsto_pure_nhds _ _, by simpa [N] using hN_tendsto⟩
      · exact (hN_deriv u hpos).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [(hN_deriv u hu0).deriv]
      have hlt := artanh_lt_self_div_one_sub_sq (inv_cosh_mem_Ioo hu0)
      have hs_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
      rw [one_sub_inv_cosh_sq] at hlt
      have hmul := mul_lt_mul_of_pos_right hlt hs_pos
      rw [show (Real.cosh u)⁻¹ / (Real.sinh u ^ 2 / Real.cosh u ^ 2) * Real.sinh u =
          Real.cosh u / Real.sinh u by field_simp [(Real.cosh_pos u).ne', hs_pos.ne']] at hmul
      exact mul_neg_of_pos_of_neg hu0 (sub_neg.mpr hmul)
  refine strictAntiOn_Ioi_of_hasDerivAt_neg (f' := fun u ↦ N u / u ^ 2)
    (fun u hu ↦ ?_) fun u hu ↦ ?_
  · have hs_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    have hphi : HasDerivAt (fun u : ℝ ↦ Real.artanh (Real.cosh u)⁻¹ * Real.sinh u)
        (Real.artanh (Real.cosh u)⁻¹ * Real.cosh u - 1) u :=
      ((hasDerivAt_artanh_inv_cosh hu).mul (Real.hasDerivAt_sinh u)).congr_deriv
        (by field_simp [hs_ne]; ring)
    refine (hphi.div (hasDerivAt_id' u) hu.ne').congr_deriv ?_
    simp only [N, ite_eq_right (not_le.mpr hu)]; ring
  · exact div_neg_of_neg_of_pos (by simpa [N] using hN_anti self_mem_Ici hu.le hu)
      (sq_pos_of_pos hu)

private lemma one_lt_inv_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 1 < r⁻¹ :=
  (one_lt_inv₀ hr.1).mpr hr.2

private lemma cosh_arcosh_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.cosh (Real.arcosh r⁻¹) = r⁻¹ :=
  Real.cosh_arcosh (one_lt_inv_of_mem_Ioo hr).le

private lemma sinh_arcosh_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.sinh (Real.arcosh r⁻¹) = √(1 - r ^ 2) / r := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [Real.sinh_arcosh (one_lt_inv_of_mem_Ioo hr).le]
  have hsq : (r⁻¹) ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 := by
    field_simp [hr0.ne']
  rw [hsq, Real.sqrt_div h1r, Real.sqrt_sq hr0.le]

private lemma hasDerivAt_arcosh_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.arcosh t⁻¹) (-(r * √(1 - r ^ 2))⁻¹) r := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsqrt : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have hcomp := (Real.hasDerivAt_arcosh (one_lt_inv_of_mem_Ioo hr)).comp r (hasDerivAt_inv hr0.ne')
  refine hcomp.congr_deriv ?_
  rw [← Real.sinh_arcosh (one_lt_inv_of_mem_Ioo hr).le, sinh_arcosh_inv hr]
  field_simp [hr0.ne', hsqrt.ne']

private lemma strictAntiOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero {r : ℝ} (hr : r ∈ Ioo 0 1) :
    StrictAntiOn (fun K : ℝ ↦ r * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  dsimp only
  have hc : 0 < Real.arcosh r⁻¹ := Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)
  have hphi := strictMonoOn_artanh_inv_cosh_mul_sinh (div_pos hc hK₂) (div_pos hc hK₁)
    (div_lt_div_of_pos_left hc hK₁ hlt)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hphi hr.1

/-- For $r \in (0, 1)$, the function
$K \mapsto r\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K)$ is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_mul_artanh_inv_cosh_mul_sinh {r : ℝ} (hr : r ∈ Ioo 0 1) :
    StrictAntiOn (fun K : ℝ ↦ r * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (Ioi 1) :=
  (strictAntiOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero hr).mono fun _ hK ↦ zero_lt_one.trans hK

private lemma strictMonoOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero {r : ℝ} (hr : r ∈ Ioo 0 1) :
    StrictMonoOn (fun K : ℝ ↦ r * K * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  dsimp only
  set c := Real.arcosh r⁻¹
  have hc : 0 < c := Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)
  have hpsi := strictAntiOn_artanh_inv_cosh_mul_sinh_div (div_pos hc hK₂) (div_pos hc hK₁)
    (div_lt_div_of_pos_left hc hK₁ hlt)
  have hmul := mul_lt_mul_of_pos_left hpsi (mul_pos hr.1 hc)
  have heq : ∀ {K : ℝ}, 0 < K →
      r * c * (Real.artanh (Real.cosh (c / K))⁻¹ * Real.sinh (c / K) / (c / K)) =
        r * K * Real.artanh (Real.cosh (c / K))⁻¹ * Real.sinh (c / K) := fun {K} hK ↦ by
    field_simp [hc.ne', hK.ne']
  rwa [heq hK₁, heq hK₂] at hmul

/-- For $r \in (0, 1)$, the function
$K \mapsto r K\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K)$ is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_mul_artanh_inv_cosh_mul_sinh {r : ℝ} (hr : r ∈ Ioo 0 1) :
    StrictMonoOn (fun K : ℝ ↦ r * K * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (Ioi 1) :=
  (strictMonoOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero hr).mono fun _ hK ↦ zero_lt_one.trans hK

private lemma eval_mul_artanh_inv_cosh_mul_sinh_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    r * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / 1))⁻¹ *
        Real.sinh (Real.arcosh r⁻¹ / 1) = √(1 - r ^ 2) * Real.artanh r := by
  rw [div_one, cosh_arcosh_inv hr, inv_inv, sinh_arcosh_inv hr]; field_simp [hr.1.ne']

/-- As $K \to 1$, $r\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K) \to \sqrt{1 - r^2}\,\mathrm{artanh}(r)$ for $r \in (0, 1)$. -/
theorem tendsto_mul_artanh_inv_cosh_mul_sinh_nhds_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun K : ℝ ↦ r * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (𝓝 1) (𝓝 (√(1 - r ^ 2) * Real.artanh r)) := by
  rw [← eval_mul_artanh_inv_cosh_mul_sinh_one hr]
  have hdiv : ContinuousAt (fun K : ℝ ↦ Real.arcosh r⁻¹ / K) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hinv : ContinuousAt (fun K : ℝ ↦ (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹) 1 :=
    ContinuousAt.inv₀ (Real.continuous_cosh.continuousAt.comp hdiv) (Real.cosh_pos _).ne'
  have hval : (Real.cosh (Real.arcosh r⁻¹ / (1 : ℝ)))⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    rw [div_one, cosh_arcosh_inv hr, inv_inv]; exact ⟨by linarith [hr.1], hr.2⟩
  exact ((continuousAt_const.mul (ContinuousAt.comp (g := Real.artanh)
    (f := fun K ↦ (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹) (Real.continuousAt_artanh hval) hinv)).mul
    (Real.continuous_sinh.continuousAt.comp hdiv)).tendsto

/-- Right-hand limit $r\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K) \to \sqrt{1 - r^2}\,\mathrm{artanh}(r)$ as $K \to 1^+$ for
$r \in (0, 1)$. -/
theorem tendsto_mul_artanh_inv_cosh_mul_sinh_nhdsGT_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun K : ℝ ↦ r * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (𝓝[>] 1) (𝓝 (√(1 - r ^ 2) * Real.artanh r)) :=
  (tendsto_mul_artanh_inv_cosh_mul_sinh_nhds_one hr).mono_left nhdsWithin_le_nhds

/-- As $K \to 1$, $r K\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K) \to \sqrt{1 - r^2}\,\mathrm{artanh}(r)$ for $r \in (0, 1)$. -/
theorem tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhds_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun K : ℝ ↦ r * K * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (𝓝 1) (𝓝 (√(1 - r ^ 2) * Real.artanh r)) := by
  have h := (continuous_id.tendsto (1 : ℝ)).mul (tendsto_mul_artanh_inv_cosh_mul_sinh_nhds_one hr)
  dsimp only [id] at h; rw [one_mul] at h
  exact h.congr fun K ↦ by ring

/-- Right-hand limit $r K\,\mathrm{artanh}(1 / \cosh(\mathrm{arcosh}(1 / r) / K))
\sinh(\mathrm{arcosh}(1 / r) / K) \to \sqrt{1 - r^2}\,\mathrm{artanh}(r)$ as $K \to 1^+$ for
$r \in (0, 1)$. -/
theorem tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhdsGT_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun K : ℝ ↦ r * K * Real.artanh (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ *
      Real.sinh (Real.arcosh r⁻¹ / K)) (𝓝[>] 1) (𝓝 (√(1 - r ^ 2) * Real.artanh r)) :=
  (tendsto_mul_mul_artanh_inv_cosh_mul_sinh_nhds_one hr).mono_left nhdsWithin_le_nhds

/-! ### Logarithmic shift and `tanhHalf` decay quotients -/

/-- The logarithmic shift quotient $f_t(K) = (K - \log(1 / t)) / (t^{2 / K} (K + \log(1 / t)))$. -/
@[expose]
noncomputable def logShiftQuotient (t K : ℝ) : ℝ :=
  (K - Real.log (1 / t)) / (t ^ (2 / K) * (K + Real.log (1 / t)))

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».logShiftQuotient`. -/
theorem logShiftQuotient_def (t K : ℝ) :
    logShiftQuotient t K =
      (K - Real.log (1 / t)) / (t ^ (2 / K) * (K + Real.log (1 / t))) := (rfl)

/-- The critical `tanhHalf` decay quotient
$g(K) = t_0^{1 / K} \log(1 / t_0^2) / (K (1 - t_0^{2 / K}))$ with $t_0 = \mathrm{tanhHalf}$. -/
@[expose]
noncomputable def tanhHalfDecayQuotient (K : ℝ) : ℝ :=
  tanhHalf ^ (1 / K) * Real.log (1 / tanhHalf ^ 2) /
    (K * (1 - tanhHalf ^ (2 / K)))

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».tanhHalfDecayQuotient`. -/
theorem tanhHalfDecayQuotient_def (K : ℝ) :
    tanhHalfDecayQuotient K =
      tanhHalf ^ (1 / K) * Real.log (1 / tanhHalf ^ 2) /
        (K * (1 - tanhHalf ^ (2 / K))) := (rfl)

/-- At $t = e > 0$, the denominator of `logShiftQuotient` is strictly positive for $K > 1$. -/
theorem logShiftQuotient_exp_one_denom_pos {K : ℝ} (hK : 1 < K) :
    0 < (Real.exp 1) ^ (2 / K) * (K + Real.log (1 / Real.exp 1)) := by
  rw [one_div, Real.log_inv, Real.log_exp]
  exact mul_pos (rpow_pos_of_pos (Real.exp_pos 1) _) (by linarith)

/-- At $t = e > 0$, `logShiftQuotient` is strictly smaller at $K = 4$ than at $K = 2$. -/
theorem logShiftQuotient_exp_one_four_lt_two :
    logShiftQuotient (Real.exp 1) 4 < logShiftQuotient (Real.exp 1) 2 := by
  have hlog : Real.log (1 / Real.exp 1) = -1 := by rw [one_div, Real.log_inv, Real.log_exp]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hr4 : (Real.exp 1) ^ (2 / (4 : ℝ)) = √(Real.exp 1) := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  rw [logShiftQuotient_def, logShiftQuotient_def, hlog,
    show (Real.exp 1) ^ (2 / (2 : ℝ)) = Real.exp 1 by norm_num, hr4]
  have hs_pos : 0 < √(Real.exp 1) := sqrt_pos.mpr he_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsq : (5 * √(Real.exp 1)) ^ 2 < 9 ^ 2 := by
    rw [mul_pow, sq_sqrt he_pos.le]; linarith [Real.exp_one_lt_d9]
  have hlt : 5 * √(Real.exp 1) < 9 := by nlinarith
  nlinarith [mul_self_sqrt he_pos.le]

/-- `logShiftQuotient` at $t = e > 0$ is not monotone increasing on $(1, \infty)$. -/
theorem not_monotoneOn_logShiftQuotient_exp_one :
    ¬ MonotoneOn (logShiftQuotient (Real.exp 1)) (Ioi 1) := fun hmono ↦
  not_lt_of_ge (hmono (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num : (4 : ℝ) ∈ Ioi 1) (by norm_num))
    logShiftQuotient_exp_one_four_lt_two

private lemma strictMonoOn_logShiftQuotient_Ioi_zero {t : ℝ} (ht : t ∈ Ioo 0 1) :
    StrictMonoOn (logShiftQuotient t) (Ioi 0) := by
  set L := Real.log (1 / t)
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [one_div, Real.log_inv]; linarith [Real.log_neg ht.1 ht.2]
  refine strictMonoOn_Ioi_of_hasDerivAt_pos
    (f' := fun K ↦ 2 * Real.exp (2 * L / K) * L ^ 3 / (K ^ 2 * (K + L) ^ 2))
    (fun K hK ↦ ?_) fun K hK ↦ ?_
  · have hKL_pos : 0 < K + L := by linarith
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * L / x))
        (Real.exp (2 * L / K) * (-2 * L / K ^ 2)) K := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * L / x) (-2 * L / K ^ 2) K := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hK.ne').const_mul (2 * L)
      exact h1.exp
    have hrat : HasDerivAt (fun x : ℝ ↦ (x - L) / (x + L)) (2 * L / (K + L) ^ 2) K :=
      (((hasDerivAt_id' K).sub_const L).div ((hasDerivAt_id' K).add_const L)
        hKL_pos.ne').congr_deriv (by field_simp [hKL_pos.ne']; ring)
    refine ((hexp.mul hrat).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_gt_nhds hK] with x hx
      change logShiftQuotient t x = Real.exp (2 * L / x) * ((x - L) / (x + L))
      have hxL : x + L ≠ 0 := by linarith
      rw [logShiftQuotient_def, rpow_def_of_pos ht.1,
        show Real.log t * (2 / x) = -(2 * L / x) by
          dsimp only [L]; rw [one_div, Real.log_inv]; ring,
        Real.exp_neg]
      dsimp only [L] at hxL ⊢
      field_simp [hxL, (Real.exp_pos _).ne']
    · field_simp [hK.ne', hKL_pos.ne']; ring
  · have hKL_pos : 0 < K + L := by linarith
    positivity

/-- For $t \in (0, 1)$, `logShiftQuotient` $t$ is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_logShiftQuotient {t : ℝ} (ht : t ∈ Ioo 0 1) :
    StrictMonoOn (logShiftQuotient t) (Ioi 1) :=
  (strictMonoOn_logShiftQuotient_Ioi_zero ht).mono fun _ hK ↦ zero_lt_one.trans hK

/-- For $t \in (0, 1]$, `logShiftQuotient` $t$ is monotone increasing on $(1, \infty)$. -/
theorem monotoneOn_logShiftQuotient {t : ℝ} (ht : t ∈ Ioc 0 1) :
    MonotoneOn (logShiftQuotient t) (Ioi 1) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact (strictMonoOn_logShiftQuotient ⟨ht.1, hlt⟩).monotoneOn
  · intro K₁ hK₁ K₂ hK₂ _
    simp [logShiftQuotient_def, div_self (zero_lt_one.trans hK₁).ne',
      div_self (zero_lt_one.trans hK₂).ne']

/-- Right-hand limit of `logShiftQuotient` $t$ as $K \to 1^+$ for $t \in (0, 1)$. -/
theorem tendsto_logShiftQuotient_nhdsGT_one {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (logShiftQuotient t) (𝓝[>] 1)
      (𝓝 ((1 + Real.log t) / (t ^ 2 * (1 - Real.log t)))) := by
  have hlog : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  have hden : t ^ 2 * (1 - Real.log t) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht.1.ne') (by linarith [Real.log_neg ht.1 ht.2])
  rw [show (1 + Real.log t) / (t ^ 2 * (1 - Real.log t)) = logShiftQuotient t 1 by
    rw [logShiftQuotient_def, hlog, div_one, rpow_two]; ring]
  refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
  rw [funext (logShiftQuotient_def t)]
  refine (continuousAt_id.sub continuousAt_const).div
    ((ContinuousAt.rpow continuousAt_const (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inl ht.1.ne')).mul (continuousAt_id.add continuousAt_const)) ?_
  rw [div_one, rpow_two, hlog, ← sub_eq_add_neg]; exact hden

/-- For $t > 0$, $\lim_{K \to \infty} \mathrm{logShiftQuotient}\;t\;K = 1$. -/
theorem tendsto_logShiftQuotient_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (logShiftQuotient t) atTop (𝓝 1) := by
  set L := Real.log (1 / t)
  have h0 : Tendsto (fun K : ℝ ↦ L / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun K : ℝ ↦ 2 / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Tendsto (fun K : ℝ ↦ t ^ (2 / K)) atTop (𝓝 1) := by
    have hc : Tendsto (fun x : ℝ ↦ t ^ x) (𝓝 0) (𝓝 1) := by
      simpa using (ContinuousAt.rpow continuousAt_const (continuousAt_id (x := (0 : ℝ)))
        (Or.inl ht.ne')).tendsto
    exact hc.comp h2
  have hq := (show Tendsto (fun K : ℝ ↦ 1 - L / K) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub h0).div
    (show Tendsto (fun K : ℝ ↦ t ^ (2 / K) * (1 + L / K)) atTop (𝓝 1) by
      simpa using hrpow.mul (tendsto_const_nhds.add h0)) one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  rw [logShiftQuotient_def, show K - L = K * (1 - L / K) by field_simp [hK.ne'],
    show K + L = K * (1 + L / K) by field_simp [hK.ne'], ← mul_assoc,
    mul_comm (t ^ (2 / K)) K, mul_assoc, mul_div_mul_left _ _ hK.ne']
  rfl

/-- At $t = \mathrm{tanhHalf}$, `logShiftQuotient` maps $(1, \infty)$ onto
$\left(\frac{1 + \log t_0}{t_0^2 (1 - \log t_0)}, 1\right)$. -/
theorem image_logShiftQuotient_tanhHalf_Ioi :
    logShiftQuotient tanhHalf '' Ioi 1 =
      Ioo ((1 + Real.log tanhHalf) /
        (tanhHalf ^ 2 * (1 - Real.log tanhHalf))) 1 := by
  have ht := tanhHalf_mem_Ioo
  refine image_Ioi_eq_Ioo_of_continuousOn_tendsto ?_ (strictMonoOn_logShiftQuotient ht)
    (tendsto_logShiftQuotient_nhdsGT_one ht) (tendsto_logShiftQuotient_atTop ht.1)
  rw [funext (logShiftQuotient_def tanhHalf)]
  have hL_pos : 0 < Real.log (1 / tanhHalf) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_neg ht.1 ht.2]
  refine (continuousOn_id.sub continuousOn_const).div
    ((ContinuousOn.rpow continuousOn_const
      (continuousOn_const.div continuousOn_id fun _ hx ↦ (zero_lt_one.trans hx).ne')
      fun _ _ ↦ Or.inl ht.1.ne').mul (continuousOn_id.add continuousOn_const))
    fun K hK ↦ (mul_pos (rpow_pos_of_pos ht.1 _)
      (by linarith [zero_lt_one.trans (mem_Ioi.mp hK)])).ne'

private lemma tanhHalfDecayQuotient_eq_div_sinh {K : ℝ} (hK : 0 < K) :
    tanhHalfDecayQuotient K =
      (-Real.log tanhHalf / K) / Real.sinh (-Real.log tanhHalf / K) := by
  have ht := tanhHalf_mem_Ioo
  set u := -Real.log tanhHalf / K
  have hu_pos : 0 < u := div_pos (by linarith [Real.log_neg ht.1 ht.2]) hK
  have hlog2 : Real.log (1 / tanhHalf ^ 2) = 2 * (K * u) := by
    rw [one_div, Real.log_inv, Real.log_pow]; dsimp only [u]; push_cast; field_simp [hK.ne']
  have hr1 : tanhHalf ^ (1 / K) = Real.exp (-u) := by
    rw [rpow_def_of_pos ht.1]; congr 1; dsimp only [u]; ring
  have hr2 : tanhHalf ^ (2 / K) = Real.exp (-2 * u) := by
    rw [rpow_def_of_pos ht.1]; congr 1; dsimp only [u]; ring
  have hden_eq : 1 - Real.exp (-2 * u) = Real.exp (-u) * (2 * Real.sinh u) := by
    rw [Real.sinh_eq, mul_div_cancel₀ _ two_ne_zero, mul_sub, ← Real.exp_add, ← Real.exp_add]
    have h0 : -u + u = 0 := by ring
    have h2u : -u + -u = -2 * u := by ring
    rw [h0, h2u, Real.exp_zero]
  rw [tanhHalfDecayQuotient_def, hlog2, hr1, hr2, hden_eq]
  field_simp [hK.ne', (Real.exp_pos (-u)).ne', (Real.sinh_pos_iff.mpr hu_pos).ne']

private lemma strictAntiOn_div_sinh_Ioi_zero :
    StrictAntiOn (fun u : ℝ ↦ u / Real.sinh u) (Ioi 0) := by
  have hnum_mono : StrictMonoOn (fun u : ℝ ↦ u * Real.cosh u - Real.sinh u) (Ici 0) := by
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.cosh u - Real.sinh u)
        (u * Real.sinh u) u := fun u ↦
      (((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)).congr_deriv
        (by ring)
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [(hd u).deriv]; exact mul_pos hu0 (Real.sinh_pos_iff.mpr hu0)
  refine strictAntiOn_Ioi_of_hasDerivAt_neg
    (f' := fun u ↦ (Real.sinh u - u * Real.cosh u) / Real.sinh u ^ 2)
    (fun u hu ↦ ((hasDerivAt_id' u).div (Real.hasDerivAt_sinh u)
      (Real.sinh_pos_iff.mpr hu).ne').congr_deriv (by ring))
    fun u hu ↦ ?_
  have hpos : 0 < u * Real.cosh u - Real.sinh u := by simpa using hnum_mono self_mem_Ici hu.le hu
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hu))

/-- `tanhHalfDecayQuotient` is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_tanhHalfDecayQuotient : StrictMonoOn tanhHalfDecayQuotient (Ioi 1) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  have ht := tanhHalf_mem_Ioo
  have hL : 0 < -Real.log tanhHalf := by linarith [Real.log_neg ht.1 ht.2]
  have hK₁0 : 0 < K₁ := zero_lt_one.trans hK₁
  have hK₂0 : 0 < K₂ := zero_lt_one.trans hK₂
  rw [tanhHalfDecayQuotient_eq_div_sinh hK₁0, tanhHalfDecayQuotient_eq_div_sinh hK₂0]
  exact strictAntiOn_div_sinh_Ioi_zero (div_pos hL hK₂0) (div_pos hL hK₁0)
    (div_lt_div_of_pos_left hL hK₁0 hlt)

/-- Right-hand limit $\lim_{K \to 1^+} \mathrm{tanhHalfDecayQuotient}\;K =
2 t_0 \log t_0 / (t_0^2 - 1)$ with $t_0 = \mathrm{tanhHalf}$. -/
theorem tendsto_tanhHalfDecayQuotient_nhdsGT_one :
    Tendsto tanhHalfDecayQuotient (𝓝[>] 1)
      (𝓝 (2 * tanhHalf * Real.log tanhHalf / (tanhHalf ^ 2 - 1))) := by
  have ht := tanhHalf_mem_Ioo
  have h1t : 1 - tanhHalf ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  rw [show 2 * tanhHalf * Real.log tanhHalf / (tanhHalf ^ 2 - 1) =
      tanhHalfDecayQuotient 1 by
    rw [tanhHalfDecayQuotient_def, div_one, rpow_one, show (2 : ℝ) / 1 = 2 by norm_num, rpow_two,
      one_div, Real.log_inv, Real.log_pow]
    push_cast; field_simp [h1t, (by nlinarith [ht.1, ht.2] : tanhHalf ^ 2 - 1 ≠ 0)]; ring]
  refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
  rw [funext tanhHalfDecayQuotient_def]
  have hr (c : ℝ) : ContinuousAt (fun K : ℝ ↦ tanhHalf ^ (c / K)) 1 :=
    ContinuousAt.rpow continuousAt_const (continuousAt_const.div continuousAt_id one_ne_zero)
      (Or.inl ht.1.ne')
  refine ((hr 1).mul continuousAt_const).div (continuousAt_id.mul (continuousAt_const.sub (hr 2)))
    ?_
  simpa [show (2 : ℝ) / 1 = 2 by norm_num, rpow_two] using h1t

/-- Asymptotic limit $\lim_{K \to \infty} \mathrm{tanhHalfDecayQuotient}\;K = 1$. -/
theorem tendsto_tanhHalfDecayQuotient_atTop : Tendsto tanhHalfDecayQuotient atTop (𝓝 1) := by
  have ht := tanhHalf_mem_Ioo
  have hL : 0 < -Real.log tanhHalf := by linarith [Real.log_neg ht.1 ht.2]
  have hsinh_slope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    exact hd.tendsto_slope_zero.congr fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hdiv_sinh : Tendsto (fun u : ℝ ↦ u / Real.sinh u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [inv_div] using hsinh_slope.inv₀ one_ne_zero
  have hu_tendsto : Tendsto (fun K : ℝ ↦ -Real.log tanhHalf / K) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK using (div_pos hL hK).ne'
  refine (hdiv_sinh.comp hu_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  exact (tanhHalfDecayQuotient_eq_div_sinh hK).symm

/-- `tanhHalfDecayQuotient` maps $(1, \infty)$ onto
$(2 t_0 \log t_0 / (t_0^2 - 1), 1)$ with $t_0 = \mathrm{tanhHalf}$. -/
theorem image_tanhHalfDecayQuotient_Ioi :
    tanhHalfDecayQuotient '' Ioi 1 =
      Ioo (2 * tanhHalf * Real.log tanhHalf / (tanhHalf ^ 2 - 1)) 1 := by
  have ht := tanhHalf_mem_Ioo
  refine image_Ioi_eq_Ioo_of_continuousOn_tendsto ?_ strictMonoOn_tanhHalfDecayQuotient
    tendsto_tanhHalfDecayQuotient_nhdsGT_one tendsto_tanhHalfDecayQuotient_atTop
  rw [funext tanhHalfDecayQuotient_def]
  have hr (c : ℝ) : ContinuousOn (fun K : ℝ ↦ tanhHalf ^ (c / K)) (Ioi 1) :=
    ContinuousOn.rpow continuousOn_const
      (continuousOn_const.div continuousOn_id fun _ hK ↦ (zero_lt_one.trans hK).ne')
      fun _ _ ↦ Or.inl ht.1.ne'
  refine ((hr 1).mul continuousOn_const).div
    (continuousOn_id.mul (continuousOn_const.sub (hr 2))) fun K hK ↦ ?_
  have hK0 : 0 < K := zero_lt_one.trans (mem_Ioi.mp hK)
  exact (mul_pos hK0 (sub_pos.mpr (rpow_lt_one ht.1.le ht.2 (div_pos zero_lt_two hK0)))).ne'

private lemma tanhHalfDecayQuotient_lt_one {K : ℝ} (hK : 1 < K) : tanhHalfDecayQuotient K < 1 :=
  (image_tanhHalfDecayQuotient_Ioi.subset ⟨K, hK, rfl⟩).2

/-! ### Cayley-logarithm radial power inequalities -/

private lemma hasDerivAt_two_mul_artanh_tanhHalf_rpow_inv {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K : ℝ ↦ 2 * Real.artanh (tanhHalf ^ (1 / K)))
      (tanhHalfDecayQuotient K / K) K := by
  have ht := tanhHalf_mem_Ioo
  have hr_pos : 0 < tanhHalf ^ (1 / K) := rpow_pos_of_pos ht.1 _
  have hr_lt : tanhHalf ^ (1 / K) < 1 := rpow_lt_one ht.1.le ht.2 (one_div_pos.mpr hK)
  refine (((hasDerivAt_const_rpow_div (a := 1) ht.1 hK.ne').artanh
    ⟨by linarith, hr_lt⟩).const_mul 2).congr_deriv ?_
  have hsq := sq_rpow_one_div (K := K) ht.1.le
  have hlog2 : Real.log (1 / tanhHalf ^ 2) = -2 * Real.log tanhHalf := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have h1r : 1 - tanhHalf ^ (2 / K) ≠ 0 := by rw [← hsq]; nlinarith [hr_pos, hr_lt]
  rw [tanhHalfDecayQuotient_def, hsq, hlog2]; field_simp [hK.ne', h1r]

private lemma two_mul_artanh_tanhHalf_rpow_inv_le {K : ℝ} (hK : 1 ≤ K) :
    2 * Real.artanh (tanhHalf ^ (1 / K)) ≤ K := by
  set φ : ℝ → ℝ := fun x ↦ x - 2 * Real.artanh (tanhHalf ^ (1 / x))
  have hd : ∀ x ≥ (1 : ℝ), HasDerivAt φ (1 - tanhHalfDecayQuotient x / x) x := fun x hx ↦
    (hasDerivAt_id' x).sub (hasDerivAt_two_mul_artanh_tanhHalf_rpow_inv (zero_lt_one.trans_le hx))
  have hmono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    rw [(hd x hx1.le).deriv]
    linarith [(div_lt_one (zero_lt_one.trans hx1)).mpr
      ((tanhHalfDecayQuotient_lt_one hx1).trans hx1)]
  have h0 : φ 1 ≤ φ K := hmono self_mem_Ici hK hK
  have hφ1 : φ 1 = 0 := by simp [φ, artanh_tanhHalf]
  rw [hφ1] at h0; dsimp only [φ] at h0; linarith

private lemma exp_neg_one_lt_tanhHalf : Real.exp (-1) < tanhHalf := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, tanhHalf_def, inv_eq_one_div, div_lt_div_iff₀ he_pos (by positivity)]
  nlinarith [Real.exp_one_gt_d9]

/-- For $K \ge 1$ and $t \in [t_0, 1)$ with $t_0 = \mathrm{tanhHalf}$,
$\log((1 + t^{1 / K}) / (1 - t^{1 / K})) \le K \log((1 + t) / (1 - t))$. -/
theorem log_one_add_rpow_inv_div_sub_le_mul_log {K t : ℝ} (hK : 1 ≤ K)
    (ht : t ∈ Ico tanhHalf 1) :
    Real.log ((1 + t ^ (1 / K)) / (1 - t ^ (1 / K))) ≤
      K * Real.log ((1 + t) / (1 - t)) := by
  rcases eq_or_lt_of_le hK with rfl | hK1
  · simp
  have ht0 := tanhHalf_mem_Ioo
  have hK0 : 0 < K := zero_lt_one.trans hK1
  have hr_mem : ∀ s ∈ Ico tanhHalf 1, s ^ (1 / K) ∈ Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨rpow_pos_of_pos (ht0.1.trans_le hs.1) _,
      rpow_lt_one (ht0.1.trans_le hs.1).le hs.2 (one_div_pos.mpr hK0)⟩
  set h : ℝ → ℝ := fun s ↦ K * Real.artanh s - Real.artanh (s ^ (1 / K))
  have hh_deriv : ∀ s ∈ Ico tanhHalf 1, HasDerivAt h
      ((K ^ 2 * s * (1 - s ^ (2 / K)) - s ^ (1 / K) * (1 - s ^ 2)) /
        (K * s * (1 - s ^ 2) * (1 - s ^ (2 / K)))) s := by
    intro s hs
    have hs_pos : 0 < s := ht0.1.trans_le hs.1
    have hrs_mem := hr_mem s hs
    refine (((Real.hasDerivAt_artanh ⟨by linarith, hs.2⟩).const_mul K).sub
      ((hasDerivAt_rpow_const_of_pos (p := 1 / K) hs_pos).artanh
        ⟨by linarith [hrs_mem.1], hrs_mem.2⟩)).congr_deriv ?_
    have hsq := sq_rpow_one_div (K := K) hs_pos.le
    have h1sr : 1 - s ^ (2 / K) ≠ 0 := by rw [← hsq]; nlinarith [hrs_mem.1, hrs_mem.2]
    rw [hsq, rpow_sub hs_pos, rpow_one]
    field_simp [hK0.ne', hs_pos.ne', (by nlinarith [hs_pos, hs.2] : 1 - s ^ 2 ≠ 0), h1sr]
  have hh_mono : MonotoneOn h (Ico tanhHalf 1) := by
    refine (strictMonoOn_Ico_of_hasDerivAt_pos hh_deriv fun s hs ↦ ?_).monotoneOn
    have hs_pos : 0 < s := ht0.1.trans hs.1
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs_pos, hs.2]
    have h1sr : 0 < 1 - s ^ (2 / K) := by
      linarith [rpow_lt_one hs_pos.le hs.2 (div_pos zero_lt_two hK0)]
    have hstep1 : 1 - s ^ 2 < K * (1 - s ^ (2 / K)) := by
      simpa using strictMonoOn_mul_one_sub_rpow_two_div_Ioi_zero ⟨hs_pos, hs.2⟩
        zero_lt_one hK0 hK1
    have hstep2 : s ^ (1 / K) < K * s := by
      have hlogs : -Real.log s < 1 := by
        have := Real.log_lt_log (Real.exp_pos (-1)) (exp_neg_one_lt_tanhHalf.trans hs.1)
        rw [Real.log_exp] at this; linarith
      have hfK : 1 < K * Real.log K / (K - 1) := by
        have hlt := lt_add_one_mul_log_of_pos (sub_pos.mpr hK1)
        rw [show 1 + (K - 1) = K by ring] at hlt
        exact (one_lt_div (sub_pos.mpr hK1)).mpr hlt
      have hm := mul_lt_mul_of_pos_left (hlogs.trans hfK) (div_pos (sub_pos.mpr hK1) hK0)
      rw [show (K - 1) / K * (-Real.log s) = (1 / K - 1) * Real.log s by field_simp [hK0.ne']; ring,
        show (K - 1) / K * (K * Real.log K / (K - 1)) = Real.log K by
          field_simp [hK0.ne', (sub_pos.mpr hK1).ne']] at hm
      have hexp_lt := mul_lt_mul_of_pos_right (Real.exp_strictMono hm) hs_pos
      rw [Real.exp_log hK0, show Real.exp ((1 / K - 1) * Real.log s) * s = s ^ (1 / K) by
        rw [← Real.exp_log hs_pos, ← Real.exp_add, Real.exp_log hs_pos, rpow_def_of_pos hs_pos]
        congr 1; ring] at hexp_lt
      exact hexp_lt
    have hA := mul_lt_mul_of_pos_left hstep1 (mul_pos hK0 hs_pos)
    have hB := mul_lt_mul_of_pos_right hstep2 h1s
    exact div_pos (by linarith) (by positivity)
  have hht : 0 ≤ h t :=
    (show 0 ≤ h tanhHalf by
      dsimp only [h]; rw [artanh_tanhHalf]
      linarith [two_mul_artanh_tanhHalf_rpow_inv_le hK]).trans (hh_mono ⟨le_rfl, ht0.2⟩ ht ht.1)
  dsimp only [h] at hht
  have htr := hr_mem t ht
  rw [log_one_add_div_one_sub_eq (ht0.1.trans_le ht.1).le ht.2,
    log_one_add_div_one_sub_eq htr.1.le htr.2]
  linarith

private lemma strictAntiOn_one_sub_sq_div_mul_artanh :
    StrictAntiOn (fun s : ℝ ↦ (1 - s ^ 2) / s * Real.artanh s) (Ioo 0 1) := by
  refine strictAntiOn_Ioo_of_hasDerivAt_neg
    (f' := fun s ↦ s⁻¹ - (1 + s ^ 2) / s ^ 2 * Real.artanh s) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hq : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) / x) (-(1 + s ^ 2) / s ^ 2) s :=
      (((hasDerivAt_pow 2 s).const_sub 1).div (hasDerivAt_id' s) hs.1.ne').congr_deriv
        (by field_simp [hs.1.ne']; ring)
    exact (hq.mul (Real.hasDerivAt_artanh ⟨by linarith [hs.1], hs.2⟩)).congr_deriv
      (by field_simp [hs.1.ne', h1s]; ring)
  · have hs0 : 0 < s := hs.1
    have hm := mul_le_mul_of_nonneg_left (Real.self_le_artanh hs0.le hs.2)
      (show 0 ≤ (1 + s ^ 2) / s ^ 2 by positivity)
    have hgt : s⁻¹ < (1 + s ^ 2) / s ^ 2 * s := by
      field_simp [hs0.ne']; linarith [sq_pos_of_pos hs0]
    linarith

/-- For $K \ge 1$ and $t \in (0, t_0]$ with $t_0 = \mathrm{tanhHalf}$,
$\log((1 + t^{1 / K}) / (1 - t^{1 / K})) \le K (\log((1 + t) / (1 - t)))^{1 / K}$. -/
theorem log_one_add_rpow_inv_div_sub_le_mul_log_rpow {K t : ℝ} (hK : 1 ≤ K)
    (ht : t ∈ Ioc 0 tanhHalf) :
    Real.log ((1 + t ^ (1 / K)) / (1 - t ^ (1 / K))) ≤
      K * (Real.log ((1 + t) / (1 - t))) ^ (1 / K) := by
  rcases eq_or_lt_of_le hK with rfl | hK1
  · simp
  have ht0 := tanhHalf_mem_Ioo
  have hK0 : 0 < K := zero_lt_one.trans hK1
  set G : ℝ → ℝ := fun s ↦
    Real.log (2 * Real.artanh (s ^ (1 / K))) - (1 / K) * Real.log (2 * Real.artanh s)
  have hG_mono : StrictMonoOn G (Ioo 0 1) := by
    refine strictMonoOn_Ioo_of_hasDerivAt_pos
      (f' := fun s ↦ (K * s)⁻¹ * (s ^ (1 / K) / ((1 - s ^ (2 / K)) * Real.artanh (s ^ (1 / K))) -
        s / ((1 - s ^ 2) * Real.artanh s))) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hrs_pos : 0 < s ^ (1 / K) := rpow_pos_of_pos hs.1 _
      have hrs_lt : s ^ (1 / K) < 1 := rpow_lt_one hs.1.le hs.2 (one_div_pos.mpr hK0)
      have ha_pos : 0 < Real.artanh s := Real.artanh_pos hs
      have har_pos : 0 < Real.artanh (s ^ (1 / K)) := Real.artanh_pos ⟨hrs_pos, hrs_lt⟩
      have hd1 := (((hasDerivAt_rpow_const_of_pos (p := 1 / K) hs.1).artanh
        ⟨by linarith, hrs_lt⟩).const_mul 2).log (by positivity)
      have hd2 := (((Real.hasDerivAt_artanh ⟨by linarith [hs.1], hs.2⟩).const_mul 2).log
        (by positivity)).const_mul (1 / K)
      refine (hd1.sub hd2).congr_deriv ?_
      have hsq := sq_rpow_one_div (K := K) hs.1.le
      have h1sr : 1 - s ^ (2 / K) ≠ 0 := by rw [← hsq]; nlinarith [hrs_pos, hrs_lt]
      rw [hsq, rpow_sub hs.1, rpow_one]
      field_simp [hK0.ne', hs.1.ne', (by nlinarith [hs.1, hs.2] : 1 - s ^ 2 ≠ 0), h1sr,
        ha_pos.ne', har_pos.ne']
    · have hrs_pos : 0 < s ^ (1 / K) := rpow_pos_of_pos hs.1 _
      have hrs_lt : s ^ (1 / K) < 1 := rpow_lt_one hs.1.le hs.2 (one_div_pos.mpr hK0)
      have hs_lt_rs : s < s ^ (1 / K) := by
        conv_lhs => rw [← rpow_one s]
        exact rpow_lt_rpow_of_exponent_gt hs.1 hs.2
          (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hK1)
      have hanti := strictAntiOn_one_sub_sq_div_mul_artanh hs ⟨hrs_pos, hrs_lt⟩ hs_lt_rs
      have ha_pos : 0 < Real.artanh s := Real.artanh_pos hs
      have har_pos : 0 < Real.artanh (s ^ (1 / K)) := Real.artanh_pos ⟨hrs_pos, hrs_lt⟩
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := sq_rpow_one_div (K := K) hs.1.le
      have h1sr : 0 < 1 - s ^ (2 / K) := by rw [← hsq]; nlinarith [hrs_pos, hrs_lt]
      have hden_pos : 0 < (1 - (s ^ (1 / K)) ^ 2) / s ^ (1 / K) * Real.artanh (s ^ (1 / K)) := by
        rw [hsq]; positivity
      have hinv := inv_strictAnti₀ hden_pos hanti
      rw [show ((1 - s ^ 2) / s * Real.artanh s)⁻¹ = s / ((1 - s ^ 2) * Real.artanh s) by
          field_simp [hs.1.ne', h1s.ne', ha_pos.ne'],
        show ((1 - (s ^ (1 / K)) ^ 2) / s ^ (1 / K) * Real.artanh (s ^ (1 / K)))⁻¹ =
          s ^ (1 / K) / ((1 - s ^ (2 / K)) * Real.artanh (s ^ (1 / K))) by
          rw [hsq]; field_simp [hrs_pos.ne', h1sr.ne', har_pos.ne']] at hinv
      exact mul_pos (inv_pos.mpr (mul_pos hK0 hs.1)) (sub_pos.mpr hinv)
  have ht_lt1 : t < 1 := ht.2.trans_lt ht0.2
  have hexp_le := Real.exp_monotone
    (show G t ≤ Real.log (2 * Real.artanh (tanhHalf ^ (1 / K))) by
      simpa [G, artanh_tanhHalf] using hG_mono.monotoneOn ⟨ht.1, ht_lt1⟩ ht0 ht.2)
  have htr_mem : t ^ (1 / K) ∈ Ioo (0 : ℝ) 1 :=
    ⟨rpow_pos_of_pos ht.1 _, rpow_lt_one ht.1.le ht_lt1 (one_div_pos.mpr hK0)⟩
  have har_t : 0 < 2 * Real.artanh (t ^ (1 / K)) := by linarith [Real.artanh_pos htr_mem]
  have ha_t : 0 < 2 * Real.artanh t := by linarith [Real.artanh_pos ⟨ht.1, ht_lt1⟩]
  have har_t0 : 0 < 2 * Real.artanh (tanhHalf ^ (1 / K)) := by
    linarith [Real.artanh_pos ⟨rpow_pos_of_pos ht0.1 _,
      rpow_lt_one ht0.1.le ht0.2 (one_div_pos.mpr hK0)⟩]
  rw [Real.exp_sub, Real.exp_log har_t, Real.exp_log har_t0,
    show Real.exp (1 / K * Real.log (2 * Real.artanh t)) = (2 * Real.artanh t) ^ (1 / K) by
      rw [rpow_def_of_pos ha_t, mul_comm],
    div_le_iff₀ (rpow_pos_of_pos ha_t _)] at hexp_le
  rw [log_one_add_div_one_sub_eq ht.1.le ht_lt1,
    log_one_add_div_one_sub_eq htr_mem.1.le htr_mem.2]
  exact hexp_le.trans (mul_le_mul_of_nonneg_right
    (two_mul_artanh_tanhHalf_rpow_inv_le hK) (rpow_nonneg ha_t.le _))

/-- Closed-left-endpoint extension: for $K \ge 1$ and $t \in [0, t_0]$ with
$t_0 = \mathrm{tanhHalf}$,
$\log((1 + t^{1 / K}) / (1 - t^{1 / K})) \le K (\log((1 + t) / (1 - t)))^{1 / K}$. -/
theorem log_one_add_rpow_inv_div_sub_le_mul_log_rpow_of_mem_Icc {K t : ℝ} (hK : 1 ≤ K)
    (ht : t ∈ Icc 0 tanhHalf) :
    Real.log ((1 + t ^ (1 / K)) / (1 - t ^ (1 / K))) ≤
      K * (Real.log ((1 + t) / (1 - t))) ^ (1 / K) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hK_ne : (1 / K : ℝ) ≠ 0 := (one_div_pos.mpr (zero_lt_one.trans_le hK)).ne'
    rw [zero_rpow hK_ne, add_zero, sub_zero, div_one, Real.log_one, zero_rpow hK_ne, mul_zero]
  · exact log_one_add_rpow_inv_div_sub_le_mul_log_rpow hK ⟨ht0, ht.2⟩

/-- For $K \ge 1$ and $t \in [0, 1)$,
$\log((1 + t^{1 / K}) / (1 - t^{1 / K})) \le
K \max\{(\log((1 + t) / (1 - t)))^{1 / K}, \log((1 + t) / (1 - t))\}$. -/
theorem log_one_add_rpow_inv_div_sub_le_mul_max {K t : ℝ} (hK : 1 ≤ K) (ht : t ∈ Ico 0 1) :
    Real.log ((1 + t ^ (1 / K)) / (1 - t ^ (1 / K))) ≤
      K * max ((Real.log ((1 + t) / (1 - t))) ^ (1 / K)) (Real.log ((1 + t) / (1 - t))) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  rcases le_or_gt t tanhHalf with hle | hgt
  · exact (log_one_add_rpow_inv_div_sub_le_mul_log_rpow_of_mem_Icc hK ⟨ht.1, hle⟩).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK0)
  · exact (log_one_add_rpow_inv_div_sub_le_mul_log hK ⟨hgt.le, ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hK0)

/-! ### Poincaré-ball radial distortion from the origin and `K^{9/10}` sharpness -/

/-- For $K \ge 1$ and $\|z\| < 1$ in a real normed space $E$,
$\rho(0, \mathcal{A}_{1 / K, K}(z)) \le K \max\{\rho(0, z), \rho(0, z)^{1 / K}\}$. -/
theorem poincareBallDist_zero_radialTwoExp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : 1 ≤ K) {z : E} (hz : ‖z‖ < 1) :
    poincareBallDist (0 : E) (radialTwoExp (1 / K) K z) ≤
      K * max (poincareBallDist (0 : E) z) (poincareBallDist (0 : E) z ^ (1 / K)) := by
  have hK_pos : 0 < 1 / K := one_div_pos.mpr (zero_lt_one.trans_le hK)
  have hnorm : ‖radialTwoExp (1 / K) K z‖ = ‖z‖ ^ (1 / K) :=
    norm_radialTwoExp_of_norm_lt_one hK_pos hz
  have hz_lt : ‖radialTwoExp (1 / K) K z‖ < 1 := by
    rw [hnorm]; exact Real.rpow_lt_one (norm_nonneg z) hz hK_pos
  rw [poincareBallDist_zero_left hz_lt, hnorm, poincareBallDist_zero_left hz, max_comm]
  exact log_one_add_rpow_inv_div_sub_le_mul_max hK ⟨norm_nonneg z, hz⟩

/-- Complex open-unit-disc form of the Poincaré radial distortion bound: for $K \ge 1$ and
$\|z\| < 1$ in $\mathbb{C}$,
$\rho(0, \mathcal{A}_{1 / K, K}(z)) \le K \max\{\rho(0, \|z\|), \rho(0, \|z\|)^{1 / K}\}$. -/
theorem poincareBallDist_zero_radialTwoExp_complex_le {K : ℝ} (hK : 1 ≤ K) {z : ℂ}
    (hz : ‖z‖ < 1) :
    poincareBallDist (0 : ℂ) (radialTwoExp (1 / K) K z) ≤
      K * max (poincareBallDist (0 : ℂ) (‖z‖ : ℂ))
        (poincareBallDist (0 : ℂ) (‖z‖ : ℂ) ^ (1 / K)) := by
  rw [poincareBallDist_zero_ofReal_norm hz]
  exact poincareBallDist_zero_radialTwoExp_le hK hz

/-- Euclidean-ball specialization on `EuclideanSpace ℝ (Fin n)`: for $K \ge 1$ and $\|z\| < 1$,
$\rho(0, \mathcal{A}_{1 / K, K}(z)) \le K \max\{\rho(0, z), \rho(0, z)^{1 / K}\}$. -/
theorem poincareBallDist_zero_radialTwoExp_euclidean_le {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    poincareBallDist (0 : EuclideanSpace ℝ (Fin n)) (radialTwoExp (1 / K) K z) ≤
      K * max (poincareBallDist (0 : EuclideanSpace ℝ (Fin n)) z)
        (poincareBallDist (0 : EuclideanSpace ℝ (Fin n)) z ^ (1 / K)) :=
  poincareBallDist_zero_radialTwoExp_le hK hz

private lemma exists_rpow_nine_tenths_lt_two_mul_artanh :
    ∃ K : ℝ, 1 < K ∧ K ^ (9 / 10 : ℝ) < 2 * Real.artanh (tanhHalf ^ (1 / K)) := by
  have he_gt : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_mem : (Real.exp 1)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr he_pos, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hcub : (Real.exp 1)⁻¹ + ((Real.exp 1)⁻¹) ^ 3 / 3 < Real.artanh (Real.exp 1)⁻¹ := by
    have hmono := strictMonoOn_Ico_of_hasDerivAt_pos (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ Real.artanh x - x - x ^ 3 / 3) (f' := fun x ↦ x ^ 4 / (1 - x ^ 2))
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hinv_mem.1.le, hinv_mem.2⟩ hinv_mem.1
      dsimp only at h0
      rw [Real.artanh_zero, sub_zero, zero_pow (by norm_num), zero_div, sub_zero] at h0
      linarith
    · have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (x ^ 2) x :=
        ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by push_cast; ring)
      exact (((Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩).sub
        (hasDerivAt_id' x)).sub hpow).congr_deriv (by field_simp [h1x]; ring)
    · have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hx0 : 0 < x := hx.1
      positivity
  have hlog_t0 : -Real.log tanhHalf = 2 * Real.artanh (Real.exp 1)⁻¹ := by
    rw [Real.artanh_eq_half_log ⟨by linarith [hinv_mem.1], hinv_mem.2.le⟩]
    have harg : (1 + (Real.exp 1)⁻¹) / (1 - (Real.exp 1)⁻¹) = (tanhHalf)⁻¹ := by
      rw [tanhHalf_def]
      field_simp [he_pos.ne', (by linarith : Real.exp 1 - 1 ≠ 0),
        (by linarith [hinv_mem.2] : 1 - (Real.exp 1)⁻¹ ≠ 0)]
    rw [harg, Real.log_inv]; ring
  have hsinh_id : 2 * tanhHalf / (1 - tanhHalf ^ 2) =
      (Real.exp 1 - (Real.exp 1)⁻¹) / 2 := by
    have ht := tanhHalf_mem_Ioo
    have h1t : 1 - tanhHalf ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    rw [tanhHalf_def] at h1t ⊢
    field_simp [he_pos.ne', (by positivity : Real.exp 1 + 1 ≠ 0), h1t]
    linear_combination ((Real.exp 1) ^ 2 - 1) * mul_inv_cancel₀ he_pos.ne'
  have hm2_eq : tanhHalfDecayQuotient 1 =
      (Real.exp 1 - (Real.exp 1)⁻¹) * Real.artanh (Real.exp 1)⁻¹ := by
    have hlog_sq : Real.log (1 / tanhHalf ^ 2) = 2 * (-Real.log tanhHalf) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have h1 : tanhHalfDecayQuotient 1 =
        (2 * tanhHalf / (1 - tanhHalf ^ 2)) * (-Real.log tanhHalf) := by
      rw [tanhHalfDecayQuotient_def, hlog_sq, div_one, Real.rpow_one, one_mul,
        show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two]; ring
    rw [h1, hsinh_id, hlog_t0]; ring
  have hm2_gt : (9 / 10 : ℝ) < tanhHalfDecayQuotient 1 := by
    rw [hm2_eq]
    have hrat : (Real.exp 1 - (Real.exp 1)⁻¹) * ((Real.exp 1)⁻¹ + ((Real.exp 1)⁻¹) ^ 3 / 3) -
        9 / 10 = (3 * (Real.exp 1) ^ 4 - 20 * (Real.exp 1) ^ 2 - 10) /
          (30 * (Real.exp 1) ^ 4) := by field_simp [he_pos.ne']; ring
    have hpos : 0 < (3 * (Real.exp 1) ^ 4 - 20 * (Real.exp 1) ^ 2 - 10) /
        (30 * (Real.exp 1) ^ 4) :=
      div_pos (by nlinarith [sq_nonneg ((Real.exp 1) ^ 2 - 7)]) (by positivity)
    exact (show (9 / 10 : ℝ) < (Real.exp 1 - (Real.exp 1)⁻¹) *
      ((Real.exp 1)⁻¹ + ((Real.exp 1)⁻¹) ^ 3 / 3) by linarith).trans
      (mul_lt_mul_of_pos_left hcub (by linarith [hinv_mem.2]))
  set ψ : ℝ → ℝ := fun K ↦ 2 * Real.artanh (tanhHalf ^ (1 / K)) - K ^ (9 / 10 : ℝ)
  have hψ1 : ψ 1 = 0 := by simp [ψ, artanh_tanhHalf]
  have hd_ψ : HasDerivAt ψ (tanhHalfDecayQuotient 1 - 9 / 10) 1 := by
    have hd1 := (hasDerivAt_two_mul_artanh_tanhHalf_rpow_inv zero_lt_one).congr_deriv
      (div_one _)
    have hd2 : HasDerivAt (fun K : ℝ ↦ K ^ (9 / 10 : ℝ)) (9 / 10) 1 :=
      (hasDerivAt_rpow_const_of_pos zero_lt_one).congr_deriv (by norm_num)
    exact hd1.sub hd2
  have hslope : Tendsto (slope ψ 1) (𝓝[>] 1) (𝓝 (tanhHalfDecayQuotient 1 - 9 / 10)) :=
    hd_ψ.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ (hx : 1 < _) ↦ hx.ne')
  obtain ⟨K, hslope_pos, hK1⟩ := ((hslope.eventually
    (eventually_gt_nhds (sub_pos.mpr hm2_gt))).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hψ1, sub_zero] at hslope_pos
  have hm := mul_lt_mul_of_pos_right hslope_pos (sub_pos.mpr hK1)
  rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hK1).ne'] at hm
  exact ⟨K, hK1, sub_pos.mp hm⟩

/-- The factor $K$ in `poincareBallDist_zero_radialTwoExp_le` cannot be replaced by
$K^{9 / 10}$ on any nontrivial real normed space $E$. -/
theorem exists_lt_poincareBallDist_radialTwoExp_nine_tenths (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (K : ℝ) (z : E), 1 < K ∧ ‖z‖ < 1 ∧
      K ^ (9 / 10 : ℝ) * max (poincareBallDist (0 : E) z) (poincareBallDist (0 : E) z ^ (1 / K)) <
        poincareBallDist (0 : E) (radialTwoExp (1 / K) K z) := by
  obtain ⟨K, hK, hlt⟩ := exists_rpow_nine_tenths_lt_two_mul_artanh
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set z : E := (tanhHalf * ‖v‖⁻¹) • v
  have hnorm_z : ‖z‖ = tanhHalf := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos tanhHalf_pos (inv_pos.mpr (norm_pos_iff.mpr hv))), mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
  have hz_lt : ‖z‖ < 1 := hnorm_z.trans_lt tanhHalf_lt_one
  refine ⟨K, z, hK, hz_lt, ?_⟩
  have hK_pos : 0 < 1 / K := one_div_pos.mpr (zero_lt_one.trans hK)
  have hdist_z : poincareBallDist (0 : E) z = 1 := by
    rw [poincareBallDist_zero_left hz_lt, hnorm_z, log_one_add_div_one_sub_tanhHalf]
  have hnorm_A : ‖radialTwoExp (1 / K) K z‖ = tanhHalf ^ (1 / K) := by
    rw [norm_radialTwoExp_of_norm_lt_one hK_pos hz_lt, hnorm_z]
  have hA_lt : ‖radialTwoExp (1 / K) K z‖ < 1 := by
    rw [hnorm_A]; exact Real.rpow_lt_one tanhHalf_pos.le tanhHalf_lt_one hK_pos
  rw [hdist_z, Real.one_rpow, max_self, mul_one,
    poincareBallDist_zero_left_eq_two_mul_artanh hA_lt, hnorm_A]
  exact hlt

/-- Complex specialization of $K^{9 / 10}$ sharpness on the open unit disc in $\mathbb{C}$. -/
theorem exists_complex_lt_poincareBallDist_radialTwoExp_nine_tenths :
    ∃ (K : ℝ) (z : ℂ), 1 < K ∧ ‖z‖ < 1 ∧
      K ^ (9 / 10 : ℝ) * max (poincareBallDist (0 : ℂ) z) (poincareBallDist (0 : ℂ) z ^ (1 / K)) <
        poincareBallDist (0 : ℂ) (radialTwoExp (1 / K) K z) :=
  exists_lt_poincareBallDist_radialTwoExp_nine_tenths ℂ

/-! ### Hyperbolic minorant `p(r) = 1 / \cosh(\mathrm{arcosh}(1 / r) / K)` and `c_3(K)` bound -/

/-- The hyperbolic distortion minorant $p_K(r) = 1 / \cosh(\mathrm{arcosh}(1 / r) / K)$. -/
@[expose]
noncomputable def sechArcoshDiv (K r : ℝ) : ℝ :=
  (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».sechArcoshDiv`. -/
theorem sechArcoshDiv_def (K r : ℝ) :
    sechArcoshDiv K r = (Real.cosh (Real.arcosh r⁻¹ / K))⁻¹ := (rfl)

/-- The sharp distortion constant $c_3(K) = 2\,\mathrm{artanh}(p_K(t_0))$ at
$t_0 = \mathrm{tanhHalf}$. -/
@[expose]
noncomputable def sechDistortionConst (K : ℝ) : ℝ :=
  2 * Real.artanh (sechArcoshDiv K tanhHalf)

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».sechDistortionConst`. -/
theorem sechDistortionConst_def (K : ℝ) :
    sechDistortionConst K = 2 * Real.artanh (sechArcoshDiv K tanhHalf) := (rfl)

/-- For $K > 0$ and $r \in (0, 1)$, `sechArcoshDiv` $K\;r$ lies in $(0, 1)$. -/
theorem sechArcoshDiv_mem_Ioo {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo 0 1) :
    sechArcoshDiv K r ∈ Ioo 0 1 := by
  rw [sechArcoshDiv_def]
  exact inv_cosh_mem_Ioo (div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK)

/-- At $K = 1$, $p_1(r) = r$ for every $r \in (0, 1)$. -/
@[simp, grind =]
theorem sechArcoshDiv_one {r : ℝ} (hr : r ∈ Ioo 0 1) : sechArcoshDiv 1 r = r := by
  rw [sechArcoshDiv_def, div_one, cosh_arcosh_inv hr, inv_inv]

/-- At $K = 1$, $c_3(1) = 1$. -/
@[simp, grind =]
theorem sechDistortionConst_one : sechDistortionConst 1 = 1 := by
  rw [sechDistortionConst_def, sechArcoshDiv_one tanhHalf_mem_Ioo, artanh_tanhHalf]
  norm_num

private lemma hasDerivAt_artanh_sechArcoshDiv {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ Real.artanh (sechArcoshDiv K t))
      ((K * r * √(1 - r ^ 2) * Real.sinh (Real.arcosh r⁻¹ / K))⁻¹) r := by
  have hu_pos : 0 < Real.arcosh r⁻¹ / K :=
    div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK
  have h1r : 0 < √(1 - r ^ 2) := sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
  have hs_pos : 0 < Real.sinh (Real.arcosh r⁻¹ / K) := Real.sinh_pos_iff.mpr hu_pos
  have hcomp := (hasDerivAt_artanh_inv_cosh hu_pos).comp r
    ((hasDerivAt_arcosh_inv hr).div_const K)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [sechArcoshDiv_def]; rfl
  · field_simp [hK.ne', hr.1.ne', h1r.ne', hs_pos.ne']

private lemma strictAntiOn_artanh_sechArcoshDiv_div_artanh {K : ℝ} (hK : 1 < K) :
    StrictAntiOn (fun r : ℝ ↦ Real.artanh (sechArcoshDiv K r) / Real.artanh r) (Ioo 0 1) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  refine strictAntiOn_Ioo_of_hasDerivAt_neg
    (f' := fun r ↦ (√(1 - r ^ 2) * Real.artanh r -
        r * K * Real.artanh (sechArcoshDiv K r) * Real.sinh (Real.arcosh r⁻¹ / K)) /
      (K * r * (1 - r ^ 2) * Real.sinh (Real.arcosh r⁻¹ / K) * Real.artanh r ^ 2))
    (fun r hr ↦ ?_) fun r hr ↦ ?_
  · have ha_pos : 0 < Real.artanh r := Real.artanh_pos hr
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hs_pos : 0 < Real.sinh (Real.arcosh r⁻¹ / K) :=
      Real.sinh_pos_iff.mpr (div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK0)
    refine ((hasDerivAt_artanh_sechArcoshDiv hK0 hr).div
      (Real.hasDerivAt_artanh ⟨by linarith [hr.1], hr.2⟩) ha_pos.ne').congr_deriv ?_
    have hss : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt h1r_pos.le
    field_simp [hK0.ne', hr.1.ne', (sqrt_pos.mpr h1r_pos).ne', h1r_pos.ne', hs_pos.ne', ha_pos.ne']
    rw [sechArcoshDiv_def]
    linear_combination -Real.artanh r * hss
  · have hr0 : 0 < r := hr.1
    have hlt := strictMonoOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero hr zero_lt_one hK0 hK
    dsimp only at hlt
    rw [mul_one, eval_mul_artanh_inv_cosh_mul_sinh_one hr, ← sechArcoshDiv_def] at hlt
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hs_pos : 0 < Real.sinh (Real.arcosh r⁻¹ / K) :=
      Real.sinh_pos_iff.mpr (div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK0)
    have ha_pos : 0 < Real.artanh r := Real.artanh_pos hr
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by positivity)

private lemma strictMonoOn_two_mul_artanh_sechArcoshDiv_div_rpow {K : ℝ} (hK : 1 < K) :
    StrictMonoOn
      (fun r : ℝ ↦ 2 * Real.artanh (sechArcoshDiv K r) / (2 * Real.artanh r) ^ (1 / K))
      (Ioo 0 1) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  set L : ℝ → ℝ := fun r ↦
    Real.log (2 * Real.artanh (sechArcoshDiv K r)) - (1 / K) * Real.log (2 * Real.artanh r)
  have hL_mono : StrictMonoOn L (Ioo 0 1) := by
    refine strictMonoOn_Ioo_of_hasDerivAt_pos
      (f' := fun r ↦ (√(1 - r ^ 2) * Real.artanh r -
          r * Real.artanh (sechArcoshDiv K r) * Real.sinh (Real.arcosh r⁻¹ / K)) /
        (K * r * (1 - r ^ 2) * Real.sinh (Real.arcosh r⁻¹ / K) *
          Real.artanh (sechArcoshDiv K r) * Real.artanh r))
      (fun r hr ↦ ?_) fun r hr ↦ ?_
    · have ha_pos : 0 < Real.artanh r := Real.artanh_pos hr
      have hap_pos : 0 < Real.artanh (sechArcoshDiv K r) :=
        Real.artanh_pos (sechArcoshDiv_mem_Ioo hK0 hr)
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hs_pos : 0 < Real.sinh (Real.arcosh r⁻¹ / K) :=
        Real.sinh_pos_iff.mpr (div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK0)
      have hd1 := (((hasDerivAt_artanh_sechArcoshDiv hK0 hr).const_mul 2).log (by positivity))
      have hd2 := (((Real.hasDerivAt_artanh ⟨by linarith [hr.1], hr.2⟩).const_mul 2).log
        (by positivity)).const_mul (1 / K)
      refine (hd1.sub hd2).congr_deriv ?_
      have hss : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt h1r_pos.le
      field_simp [hK0.ne', hr.1.ne', (sqrt_pos.mpr h1r_pos).ne', h1r_pos.ne', hs_pos.ne',
        ha_pos.ne', hap_pos.ne']
      linear_combination -Real.artanh r * hss
    · have hr0 : 0 < r := hr.1
      have hlt := strictAntiOn_mul_artanh_inv_cosh_mul_sinh_Ioi_zero hr zero_lt_one hK0 hK
      dsimp only at hlt
      rw [eval_mul_artanh_inv_cosh_mul_sinh_one hr, ← sechArcoshDiv_def] at hlt
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hs_pos : 0 < Real.sinh (Real.arcosh r⁻¹ / K) :=
        Real.sinh_pos_iff.mpr (div_pos (Real.arcosh_pos (one_lt_inv_of_mem_Ioo hr)) hK0)
      have ha_pos : 0 < Real.artanh r := Real.artanh_pos hr
      have hap_pos : 0 < Real.artanh (sechArcoshDiv K r) :=
        Real.artanh_pos (sechArcoshDiv_mem_Ioo hK0 hr)
      exact div_pos (sub_pos.mpr hlt) (by positivity)
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  have hl := Real.exp_strictMono (hL_mono hr₁ hr₂ hlt)
  have heq : ∀ {r : ℝ}, r ∈ Ioo 0 1 →
      Real.exp (L r) = 2 * Real.artanh (sechArcoshDiv K r) / (2 * Real.artanh r) ^ (1 / K) := by
    intro r hr
    have ha_pos : 0 < 2 * Real.artanh r := by linarith [Real.artanh_pos hr]
    have hap_pos : 0 < 2 * Real.artanh (sechArcoshDiv K r) := by
      linarith [Real.artanh_pos (sechArcoshDiv_mem_Ioo hK0 hr)]
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_log hap_pos, rpow_def_of_pos ha_pos, mul_comm (Real.log _)]
  rwa [heq hr₁, heq hr₂] at hl

/-- For $K > 1$, the quotient
$r \mapsto 2\,\mathrm{artanh}(p_K(r)) / \max\{2\,\mathrm{artanh}(r),
(2\,\mathrm{artanh}(r))^{1 / K}\}$ is strictly increasing on $(0, t_0]$ with
$t_0 = \mathrm{tanhHalf}$. -/
theorem strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max_Ioc {K : ℝ} (hK : 1 < K) :
    StrictMonoOn
      (fun r : ℝ ↦ 2 * Real.artanh (sechArcoshDiv K r) /
        max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)))
      (Ioc 0 tanhHalf) := by
  have ht0 := tanhHalf_mem_Ioo
  have hmax : ∀ {r : ℝ}, r ∈ Ioc 0 tanhHalf →
      max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)) = (2 * Real.artanh r) ^ (1 / K) := by
    intro r hr
    have hr_lt1 : r < 1 := hr.2.trans_lt ht0.2
    have ha_pos : 0 < 2 * Real.artanh r := by linarith [Real.artanh_pos ⟨hr.1, hr_lt1⟩]
    have ha_le : 2 * Real.artanh r ≤ 1 := by
      have hm := strictMonoOn_artanh_Ioo.monotoneOn ⟨by linarith [hr.1], hr_lt1⟩
        ⟨by linarith [ht0.1], ht0.2⟩ hr.2
      linarith [artanh_tanhHalf]
    refine max_eq_right ?_
    conv_lhs => rw [← rpow_one (2 * Real.artanh r)]
    exact rpow_le_rpow_of_exponent_ge ha_pos ha_le
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hK.le)
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [hmax hr₁, hmax hr₂]
  exact strictMonoOn_two_mul_artanh_sechArcoshDiv_div_rpow hK
    ⟨hr₁.1, hr₁.2.trans_lt ht0.2⟩ ⟨hr₂.1, hr₂.2.trans_lt ht0.2⟩ hlt

/-- For $K > 1$, the quotient
$r \mapsto 2\,\mathrm{artanh}(p_K(r)) / \max\{2\,\mathrm{artanh}(r),
(2\,\mathrm{artanh}(r))^{1 / K}\}$ is strictly increasing on $(0, t_0)$ with
$t_0 = \mathrm{tanhHalf}$. -/
theorem strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max {K : ℝ} (hK : 1 < K) :
    StrictMonoOn
      (fun r : ℝ ↦ 2 * Real.artanh (sechArcoshDiv K r) /
        max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)))
      (Ioo 0 tanhHalf) :=
  (strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max_Ioc hK).mono Ioo_subset_Ioc_self

/-- For $K > 1$, the quotient
$r \mapsto 2\,\mathrm{artanh}(p_K(r)) / \max\{2\,\mathrm{artanh}(r),
(2\,\mathrm{artanh}(r))^{1 / K}\}$ is strictly decreasing on $[t_0, 1)$ with
$t_0 = \mathrm{tanhHalf}$. -/
theorem strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max_Ico {K : ℝ} (hK : 1 < K) :
    StrictAntiOn
      (fun r : ℝ ↦ 2 * Real.artanh (sechArcoshDiv K r) /
        max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)))
      (Ico tanhHalf 1) := by
  have ht0 := tanhHalf_mem_Ioo
  have hmax : ∀ {r : ℝ}, r ∈ Ico tanhHalf 1 →
      max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)) = 2 * Real.artanh r := by
    intro r hr
    have one_le_a : 1 ≤ 2 * Real.artanh r := by
      have hm := strictMonoOn_artanh_Ioo.monotoneOn ⟨by linarith [ht0.1], ht0.2⟩
        ⟨by linarith [ht0.1.trans_le hr.1], hr.2⟩ hr.1
      linarith [artanh_tanhHalf]
    exact max_eq_left (rpow_le_self_of_one_le one_le_a
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hK.le))
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [hmax hr₁, hmax hr₂, mul_div_mul_left _ _ two_ne_zero, mul_div_mul_left _ _ two_ne_zero]
  exact strictAntiOn_artanh_sechArcoshDiv_div_artanh hK
    ⟨ht0.1.trans_le hr₁.1, hr₁.2⟩ ⟨ht0.1.trans_le hr₂.1, hr₂.2⟩ hlt

/-- For $K > 1$, the quotient
$r \mapsto 2\,\mathrm{artanh}(p_K(r)) / \max\{2\,\mathrm{artanh}(r),
(2\,\mathrm{artanh}(r))^{1 / K}\}$ is strictly decreasing on $(t_0, 1)$ with
$t_0 = \mathrm{tanhHalf}$. -/
theorem strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max {K : ℝ} (hK : 1 < K) :
    StrictAntiOn
      (fun r : ℝ ↦ 2 * Real.artanh (sechArcoshDiv K r) /
        max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)))
      (Ioo tanhHalf 1) :=
  (strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max_Ico hK).mono Ioo_subset_Ico_self

/-- For $K \ge 1$ and $r \in (0, 1)$,
$\log((1 + p_K(r)) / (1 - p_K(r))) \le c_3(K) \max\{\log((1 + r) / (1 - r)),
(\log((1 + r) / (1 - r)))^{1 / K}\}$. -/
theorem log_one_add_sechArcoshDiv_div_sub_le {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo 0 1) :
    Real.log ((1 + sechArcoshDiv K r) / (1 - sechArcoshDiv K r)) ≤
      sechDistortionConst K * max (Real.log ((1 + r) / (1 - r)))
        ((Real.log ((1 + r) / (1 - r))) ^ (1 / K)) := by
  rcases eq_or_lt_of_le hK with rfl | hK1
  · simp [hr]
  have ht0 := tanhHalf_mem_Ioo
  have hsech := sechArcoshDiv_mem_Ioo (zero_lt_one.trans hK1) hr
  rw [log_one_add_div_one_sub_eq hr.1.le hr.2, log_one_add_div_one_sub_eq hsech.1.le hsech.2]
  have hmax_pos : 0 < max (2 * Real.artanh r) ((2 * Real.artanh r) ^ (1 / K)) :=
    lt_max_of_lt_left (by linarith [Real.artanh_pos hr])
  rw [← div_le_iff₀ hmax_pos,
    show sechDistortionConst K = 2 * Real.artanh (sechArcoshDiv K tanhHalf) /
        max (2 * Real.artanh tanhHalf) ((2 * Real.artanh tanhHalf) ^ (1 / K)) by
      simp [sechDistortionConst_def, artanh_tanhHalf]]
  rcases le_or_gt r tanhHalf with hle | hgt
  · exact (strictMonoOn_two_mul_artanh_sechArcoshDiv_div_max_Ioc hK1).monotoneOn
      ⟨hr.1, hle⟩ ⟨ht0.1, le_rfl⟩ hle
  · exact (strictAntiOn_two_mul_artanh_sechArcoshDiv_div_max_Ico hK1).antitoneOn
      ⟨le_rfl, ht0.2⟩ ⟨hgt.le, hr.2⟩ hgt.le

/-- As $K \to 1$, the distortion constant $c_3(K)$ tends to $1$. -/
theorem tendsto_sechDistortionConst_nhds_one :
    Tendsto sechDistortionConst (𝓝 1) (𝓝 1) := by
  conv_rhs => rw [← sechDistortionConst_one]
  have ht0 := tanhHalf_mem_Ioo
  have hdiv : ContinuousAt (fun K : ℝ ↦ Real.arcosh tanhHalf⁻¹ / K) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hinv : ContinuousAt (fun K : ℝ ↦ (Real.cosh (Real.arcosh tanhHalf⁻¹ / K))⁻¹) 1 :=
    ContinuousAt.inv₀ (Real.continuous_cosh.continuousAt.comp hdiv) (Real.cosh_pos _).ne'
  have hval : (Real.cosh (Real.arcosh tanhHalf⁻¹ / (1 : ℝ)))⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    rw [div_one, cosh_arcosh_inv ht0, inv_inv]; exact ⟨by linarith [ht0.1], ht0.2⟩
  have hc : ContinuousAt
      (fun K : ℝ ↦ 2 * Real.artanh (Real.cosh (Real.arcosh tanhHalf⁻¹ / K))⁻¹) 1 :=
    continuousAt_const.mul (ContinuousAt.comp (g := Real.artanh)
      (f := fun K ↦ (Real.cosh (Real.arcosh tanhHalf⁻¹ / K))⁻¹)
      (Real.continuousAt_artanh hval) hinv)
  have heq : sechDistortionConst =
      fun K : ℝ ↦ 2 * Real.artanh (Real.cosh (Real.arcosh tanhHalf⁻¹ / K))⁻¹ := by
    ext K; rw [sechDistortionConst_def, sechArcoshDiv_def]
  rw [heq]
  exact hc.tendsto

/-- Right-hand closed limit $\lim_{K \to 1, K \ge 1} c_3(K) = 1$. -/
theorem tendsto_sechDistortionConst_nhdsGE_one :
    Tendsto sechDistortionConst (𝓝[≥] 1) (𝓝 1) :=
  tendsto_sechDistortionConst_nhds_one.mono_left nhdsWithin_le_nhds

/-- Right-hand strict limit $\lim_{K \to 1^+} c_3(K) = 1$. -/
theorem tendsto_sechDistortionConst_nhdsGT_one :
    Tendsto sechDistortionConst (𝓝[>] 1) (𝓝 1) :=
  tendsto_sechDistortionConst_nhds_one.mono_left nhdsWithin_le_nhds

end Papers.arxiv_1008_4254

end
