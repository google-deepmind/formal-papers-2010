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

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Preliminary Logarithmic, Power, and Grötzsch-Modulus Inequalities

Grötzsch ring modulus $\mu(r)$, Hersch–Pfluger distortion $\varphi_K(r)$, and elementary
logarithmic and power monotonicity inequalities from the first half of Section 2 of Barkat A.
Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions*
(`arXiv:1008.4254v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».grotzschMu`, `Papers.«arxiv-1008.4254».grotzschMuHomeomorph`,
  `Papers.«arxiv-1008.4254».herschPflugerPhi`,
  `Papers.«arxiv-1008.4254».legendreK_eq_integral_inv_sqrt`: Grötzsch ring modulus $\mu(r)$ as a
  decreasing homeomorphism $(0, 1) \simeq_t (0, \infty)$ and Hersch–Pfluger distortion
  $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$.
- `Papers.«arxiv-1008.4254».strictMonoOn_add_one_mul_log_div`,
  `Papers.«arxiv-1008.4254».image_add_one_mul_log_div_Ioi`,
  `Papers.«arxiv-1008.4254».lt_add_one_mul_log_of_pos`,
  `Papers.«arxiv-1008.4254».strictMonoOn_self_div_log_one_add`,
  `Papers.«arxiv-1008.4254».image_self_div_log_one_add_Ioi`,
  `Papers.«arxiv-1008.4254».strictMonoOn_mul_one_sub_rpow_two_div`: monotonicity and range of
  logarithmic quotients and $K(1 - t^{2 / K})$.
- `Papers.«arxiv-1008.4254».strictAntiOn_one_add_mul_rpow_inv`,
  `Papers.«arxiv-1008.4254».strictMonoOn_log_one_add_rpow_inv`,
  `Papers.«arxiv-1008.4254».log_one_add_rpow_le_max`: power-logarithmic monotonicity and $\max$
  bound.

## Source correspondence

Read against Section 2 of `main.tex` (`arXiv:1008.4254v1`):
- Eq. (2.2): `grotzschMu`, `legendreK_eq_integral_inv_sqrt`, `grotzschMu_pos`,
  `strictAntiOn_grotzschMu`, `continuousOn_grotzschMu`, `tendsto_grotzschMu_nhdsGT_zero`,
  `tendsto_grotzschMu_nhdsLT_one`, `image_grotzschMu_Ioo`, `grotzschMuHomeomorph`,
  `herschPflugerPhi`, `herschPflugerPhi_mem_Ioo`, `grotzschMu_herschPflugerPhi`,
  `herschPflugerPhi_one`.
- Lemma 2.3: `strictMonoOn_add_one_mul_log_div`, `tendsto_add_one_mul_log_div_nhdsGT_zero`,
  `tendsto_add_one_mul_log_div_atTop`, `image_add_one_mul_log_div_Ioi`,
  `lt_add_one_mul_log_of_pos`, `strictMonoOn_self_div_log_one_add`,
  `tendsto_self_div_log_one_add_nhdsGT_zero`, `tendsto_self_div_log_one_add_atTop`,
  `image_self_div_log_one_add_Ioi`, `strictMonoOn_mul_one_sub_rpow_two_div_Ioi_zero`,
  `strictMonoOn_mul_one_sub_rpow_two_div`.
- Corollary 2.4: `strictAntiOn_one_add_mul_rpow_inv_of_pos`,
  `strictAntiOn_one_add_mul_rpow_inv_Ioi_zero`, `strictAntiOn_one_add_mul_rpow_inv`,
  `strictMonoOn_log_one_add_rpow_inv_Ioi_zero`, `strictMonoOn_log_one_add_rpow_inv`,
  `log_one_add_rpow_le_max`.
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


private lemma hasDerivAt_const_rpow_div {c a x : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c ^ (a / y)) (c ^ (a / x) * (-a * Real.log c / x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log c * (a * y⁻¹))
      (Real.log c * (a * (-(x ^ 2)⁻¹))) x :=
    ((hasDerivAt_inv hx).const_mul a).const_mul (Real.log c)
  refine (h1.exp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [rpow_def_of_pos hc, div_eq_mul_inv]
  · rw [rpow_def_of_pos hc]; field_simp [hx]


private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hsq : Real.log x = 2 * Real.log √x := by
    conv_lhs => rw [← sq_sqrt hx.le, Real.log_pow]
    ring
  linarith [Real.log_le_sub_one_of_pos (sqrt_pos.mpr hx)]

private lemma image_Ioi_eq_Ioi_of_continuousOn_tendsto {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Ioi a)) (hmono : StrictMonoOn f (Ioi a))
    (ha : Tendsto f (𝓝[>] a) (𝓝 b)) (htop : Tendsto f atTop atTop) :
    f '' Ioi a = Ioi b := by
  ext y
  refine ⟨fun ⟨x, hx, hfx⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hfx
    obtain ⟨z, hza, hzx⟩ := exists_between (mem_Ioi.mp hx)
    have hmem : ∀ᶠ t in 𝓝[>] a, f t ≤ f z := by
      filter_upwards [Ioo_mem_nhdsGT hza] with t ht using (hmono ht.1 hza ht.2).le
    exact (le_of_tendsto ha hmem).trans_lt (hmono hza hx hzx)
  · obtain ⟨x₁, hx₁_lt, hx₁_gt⟩ :=
      ((ha.eventually (eventually_lt_nhds hy)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, hx₂_gt, hx₁₂⟩ :=
      ((htop.eventually (eventually_gt_atTop y)).and (eventually_gt_atTop x₁)).exists
    have hsub : Icc x₁ x₂ ⊆ Ioi a := fun _ ht ↦ hx₁_gt.trans_le ht.1
    obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hx₁₂.le (hcont.mono hsub)
      ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact ⟨x, hsub hx_mem, hfx⟩


/-! ### Grötzsch modulus `\mu` and Hersch–Pfluger distortion `\varphi_K` -/

/-- Algebraic integral representation of Legendre's complete elliptic integral of the first kind on
$(0, 1)$: $\mathcal{K}(r) = \int_0^1 \frac{dx}{\sqrt{(1 - x^2)(1 - r^2 x^2)}}$. -/
theorem legendreK_eq_integral_inv_sqrt {r : ℝ} (hr : r ∈ Ioo 0 1) :
    TauCeti.Real.legendreK r =
      ∫ x in (0 : ℝ)..1, (√((1 - x ^ 2) * (1 - r ^ 2 * x ^ 2)))⁻¹ := by
  rw [TauCeti.Real.legendreK_eq_integral_algebraic]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : 0 ≤ 1 - r ^ 2 * x ^ 2 := by nlinarith [hr.1, hr.2, hx.1, hx.2, sq_nonneg x]
  rw [neg_div, rpow_neg (mul_nonneg h1 h2), sqrt_eq_rpow]

/-- The Grötzsch ring modulus
$\mu(r) = \frac{\pi}{2} \frac{\mathcal{K}(\sqrt{1 - r^2})}{\mathcal{K}(r)}$ for $r \in (0, 1)$. -/
@[expose]
noncomputable def grotzschMu (r : ℝ) : ℝ :=
  (Real.pi / 2) * (TauCeti.Real.legendreK √(1 - r ^ 2) / TauCeti.Real.legendreK r)

/-- Definitional unfolding of `grotzschMu`. -/
theorem grotzschMu_def (r : ℝ) :
    grotzschMu r =
      (Real.pi / 2) * (TauCeti.Real.legendreK √(1 - r ^ 2) / TauCeti.Real.legendreK r) := (rfl)

private lemma sq_lt_one_of_mem_Ioo_zero_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r ^ 2 < 1 := by
  nlinarith [hr.1, hr.2]

private lemma sqrt_one_sub_sq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact ⟨sqrt_pos.mpr h1, (sqrt_lt_sqrt h1.le (by nlinarith [hr.1])).trans_eq sqrt_one⟩

/-- On $(0, 1)$, the Grötzsch modulus `grotzschMu` is strictly positive. -/
theorem grotzschMu_pos {r : ℝ} (hr : r ∈ Ioo 0 1) : 0 < grotzschMu r := by
  rw [grotzschMu_def]
  exact mul_pos pi_div_two_pos
    (div_pos (TauCeti.Real.legendreK_pos
      (sq_lt_one_of_mem_Ioo_zero_one (sqrt_one_sub_sq_mem_Ioo hr)))
      (TauCeti.Real.legendreK_pos (sq_lt_one_of_mem_Ioo_zero_one hr)))

/-- `grotzschMu` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_grotzschMu : StrictAntiOn grotzschMu (Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hk_lt := TauCeti.Real.strictMonoOn_legendreK ⟨hr₁.1.le, hr₁.2⟩ ⟨hr₂.1.le, hr₂.2⟩ hlt
  have hr₁' := sqrt_one_sub_sq_mem_Ioo hr₁
  have hr₂' := sqrt_one_sub_sq_mem_Ioo hr₂
  have hk'_lt := TauCeti.Real.strictMonoOn_legendreK ⟨hr₂'.1.le, hr₂'.2⟩ ⟨hr₁'.1.le, hr₁'.2⟩
    (sqrt_lt_sqrt (by nlinarith [hr₂.1, hr₂.2]) (by nlinarith [hr₁.1, hr₂.1, hlt]))
  have hk₁_pos := TauCeti.Real.legendreK_pos (sq_lt_one_of_mem_Ioo_zero_one hr₁)
  have hk₂_pos := TauCeti.Real.legendreK_pos (sq_lt_one_of_mem_Ioo_zero_one hr₂)
  have hk₂'_pos := TauCeti.Real.legendreK_pos (sq_lt_one_of_mem_Ioo_zero_one hr₂')
  rw [grotzschMu_def, grotzschMu_def]
  exact mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hk₂_pos hk₁_pos).mpr (by nlinarith))
    pi_div_two_pos

/-- `grotzschMu` is continuous on $(0, 1)$. -/
theorem continuousOn_grotzschMu : ContinuousOn grotzschMu (Ioo 0 1) := by
  have hK : ContinuousOn TauCeti.Real.legendreK (Ioo 0 1) :=
    TauCeti.Real.continuousOn_legendreK.mono fun _ hr ↦ sq_lt_one_of_mem_Ioo_zero_one hr
  have hK' : ContinuousOn (fun r : ℝ ↦ TauCeti.Real.legendreK √(1 - r ^ 2)) (Ioo 0 1) :=
    TauCeti.Real.continuousOn_legendreK.comp (by fun_prop) fun _ hr ↦
      sq_lt_one_of_mem_Ioo_zero_one (sqrt_one_sub_sq_mem_Ioo hr)
  rw [funext grotzschMu_def]
  exact continuousOn_const.mul (hK'.div hK fun _ hr ↦
    (TauCeti.Real.legendreK_pos (sq_lt_one_of_mem_Ioo_zero_one hr)).ne')

private lemma continuousAt_legendreK_zero : ContinuousAt TauCeti.Real.legendreK 0 :=
  TauCeti.Real.continuousOn_legendreK.continuousAt
    ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (by norm_num))

/-- As $r \to 0^+$, the Grötzsch modulus $\mu(r)$ tends to $+\infty$. -/
theorem tendsto_grotzschMu_nhdsGT_zero : Tendsto grotzschMu (𝓝[>] 0) atTop := by
  have hcomp : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous (fun r : ℝ ↦ √(1 - r ^ 2)) := by fun_prop
      simpa using h.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using (sqrt_one_sub_sq_mem_Ioo hr).2
  have hnum := TauCeti.Real.tendsto_legendreK_nhdsLT_one.comp hcomp
  have h0 : Tendsto TauCeti.Real.legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    simpa [TauCeti.Real.legendreK_zero] using
      continuousAt_legendreK_zero.tendsto.mono_left nhdsWithin_le_nhds
  have hq := (tendsto_const_nhds (x := Real.pi / 2)).div h0 pi_div_two_pos.ne'
  rw [div_self pi_div_two_pos.ne'] at hq
  refine (Tendsto.pos_mul_atTop zero_lt_one (hq.congr fun _ ↦ rfl) hnum).congr fun r ↦ ?_
  change (Real.pi / 2 / TauCeti.Real.legendreK r) * TauCeti.Real.legendreK √(1 - r ^ 2) =
    grotzschMu r
  rw [grotzschMu_def]; ring

/-- As $r \to 1^-$, the Grötzsch modulus $\mu(r)$ tends to $0$. -/
theorem tendsto_grotzschMu_nhdsLT_one : Tendsto grotzschMu (𝓝[<] 1) (𝓝 0) := by
  have hcomp : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun r : ℝ ↦ √(1 - r ^ 2)) := by fun_prop
    simpa using h.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hnum := continuousAt_legendreK_zero.tendsto.comp hcomp
  rw [TauCeti.Real.legendreK_zero] at hnum
  have hinv := tendsto_inv_atTop_zero.comp TauCeti.Real.tendsto_legendreK_nhdsLT_one
  have hprod := (tendsto_const_nhds (x := Real.pi / 2)).mul (hnum.mul hinv)
  rw [mul_zero, mul_zero] at hprod
  exact hprod.congr fun r ↦ by rw [grotzschMu_def, div_eq_mul_inv]; rfl

/-- The image of $(0, 1)$ under `grotzschMu` is $(0, \infty)$. -/
theorem image_grotzschMu_Ioo : grotzschMu '' Ioo 0 1 = Ioi 0 := by
  ext y
  refine ⟨fun ⟨r, hr, hfr⟩ ↦ hfr ▸ grotzschMu_pos hr, fun hy ↦ ?_⟩
  obtain ⟨r₁, hr₁_gt, hr₁_mem⟩ := ((tendsto_grotzschMu_nhdsGT_zero.eventually
    (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨r₂, hr₂_lt, hr₂_mem⟩ := ((tendsto_grotzschMu_nhdsLT_one.eventually
    (eventually_lt_nhds hy)).and (Ioo_mem_nhdsLT (by linarith [hr₁_mem.2] : r₁ < 1))).exists
  have hsub : Icc r₁ r₂ ⊆ Ioo 0 1 := fun _ hr ↦ ⟨hr₁_mem.1.trans_le hr.1, hr.2.trans_lt hr₂_mem.2⟩
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc' hr₂_mem.1.le
    (continuousOn_grotzschMu.mono hsub) ⟨hr₂_lt.le, hr₁_gt.le⟩
  exact ⟨r, hsub hr_mem, hfr⟩

/-- `grotzschMu` bundled as a decreasing homeomorphism $(0, 1) \simeq_t (0, \infty)$. -/
@[expose]
noncomputable def grotzschMuHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ) :=
  (StrictMono.orderIsoOfSurjective
    (fun r : Ioo (0 : ℝ) 1 ↦ OrderDual.toDual (⟨grotzschMu r.1, grotzschMu_pos r.2⟩ : Ioi (0 : ℝ)))
    (fun r₁ r₂ hlt ↦ strictAntiOn_grotzschMu r₁.2 r₂.2 hlt)
    (fun y ↦ by
      obtain ⟨r, hr, hfr⟩ := image_grotzschMu_Ioo.symm.subset (OrderDual.ofDual y).2
      exact ⟨⟨r, hr⟩, Subtype.ext hfr⟩)).toHomeomorph.trans
    { toEquiv := OrderDual.ofDual
      continuous_toFun := continuous_ofDual
      continuous_invFun := continuous_toDual }

@[simp, grind =]
theorem grotzschMuHomeomorph_apply (r : Ioo (0 : ℝ) 1) :
    (grotzschMuHomeomorph r : ℝ) = grotzschMu r := (rfl)

@[simp, grind =]
theorem grotzschMu_grotzschMuHomeomorph_symm (y : Ioi (0 : ℝ)) :
    grotzschMu (grotzschMuHomeomorph.symm y : ℝ) = y := by
  simpa only [grotzschMuHomeomorph_apply] using
    congrArg Subtype.val (grotzschMuHomeomorph.apply_symm_apply y)

/-- The Hersch–Pfluger distortion function $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$ for $K > 0$ and
$r \in (0, 1)$, totalized to $0$ outside that domain. -/
@[expose]
noncomputable def herschPflugerPhi (K r : ℝ) : ℝ :=
  if h : 0 < K ∧ r ∈ Ioo (0 : ℝ) 1 then
    (grotzschMuHomeomorph.symm ⟨grotzschMu r / K, div_pos (grotzschMu_pos h.2) h.1⟩ : ℝ)
  else 0

/-- Definitional unfolding of `herschPflugerPhi`. -/
theorem herschPflugerPhi_def (K r : ℝ) :
    herschPflugerPhi K r =
      if h : 0 < K ∧ r ∈ Ioo (0 : ℝ) 1 then
        (grotzschMuHomeomorph.symm ⟨grotzschMu r / K, div_pos (grotzschMu_pos h.2) h.1⟩ : ℝ)
      else 0 := (rfl)

/-- For $K > 0$ and $r \in (0, 1)$, $\varphi_K(r)$ lies in $(0, 1)$. -/
theorem herschPflugerPhi_mem_Ioo {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo 0 1) :
    herschPflugerPhi K r ∈ Ioo 0 1 := by
  rw [herschPflugerPhi_def, dite_eq_left ⟨hK, hr⟩]; exact (grotzschMuHomeomorph.symm _).2

/-- Defining functional equation $\mu(\varphi_K(r)) = \mu(r) / K$ for $K > 0$ and $r \in (0, 1)$. -/
@[simp, grind =]
theorem grotzschMu_herschPflugerPhi {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo 0 1) :
    grotzschMu (herschPflugerPhi K r) = grotzschMu r / K := by
  rw [herschPflugerPhi_def, dite_eq_left ⟨hK, hr⟩, grotzschMu_grotzschMuHomeomorph_symm]

/-- At $K = 1$, $\varphi_1(r) = r$ for every $r \in (0, 1)$. -/
@[simp, grind =]
theorem herschPflugerPhi_one {r : ℝ} (hr : r ∈ Ioo 0 1) : herschPflugerPhi 1 r = r :=
  strictAntiOn_grotzschMu.injOn (herschPflugerPhi_mem_Ioo zero_lt_one hr) hr
    (by rw [grotzschMu_herschPflugerPhi zero_lt_one hr, div_one])

/-! ### Logarithmic quotients and power differences -/

private lemma tendsto_log_one_add_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
  have hs : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) :=
    hd.tendsto_slope_zero.congr fun x ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  exact hs.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp hx).ne')

/-- The quotient $x \mapsto (1 + x)\log(1 + x) / x$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_add_one_mul_log_div :
    StrictMonoOn (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) / x) (Ioi 0) := by
  refine strictMonoOn_Ioi_of_hasDerivAt_pos (f' := fun x ↦ (x - Real.log (1 + x)) / x ^ 2)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h1x : 0 < 1 + x := by linarith
    have hnum : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + x) + 1) x :=
      (((hasDerivAt_id' x).const_add 1).mul
        (((hasDerivAt_id' x).const_add 1).log h1x.ne')).congr_deriv (by field_simp [h1x.ne'])
    exact (hnum.div (hasDerivAt_id' x) hx.ne').congr_deriv (by ring)
  · exact div_pos (sub_pos.mpr
      (by linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by linarith)]))
      (sq_pos_of_pos hx)

/-- Right-hand limit $\lim_{x \to 0^+} \frac{(1 + x)\log(1 + x)}{x} = 1$. -/
theorem tendsto_add_one_mul_log_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) / x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ 1 + x) := by fun_prop
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  simpa [mul_div_assoc] using h1.mul tendsto_log_one_add_div_nhdsGT_zero

/-- Asymptotic growth $\lim_{x \to \infty} \frac{(1 + x)\log(1 + x)}{x} = +\infty$. -/
theorem tendsto_add_one_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) / x) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [mul_comm, mul_div_assoc]
  exact le_mul_of_one_le_right (Real.log_nonneg (by linarith)) ((one_le_div hx).mpr (by linarith))

/-- The function $x \mapsto \frac{(1 + x)\log(1 + x)}{x}$ maps $(0, \infty)$ onto $(1, \infty)$. -/
theorem image_add_one_mul_log_div_Ioi :
    (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) / x) '' Ioi 0 = Ioi 1 :=
  image_Ioi_eq_Ioi_of_continuousOn_tendsto
    (ContinuousOn.div ((continuousOn_const.add continuousOn_id).mul
      (ContinuousOn.log (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by linarith [mem_Ioi.mp hx]))
      continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne')
    strictMonoOn_add_one_mul_log_div tendsto_add_one_mul_log_div_nhdsGT_zero
    tendsto_add_one_mul_log_div_atTop

/-- For every $x > 0$, $x < (1 + x) \log(1 + x)$. -/
theorem lt_add_one_mul_log_of_pos {x : ℝ} (hx : 0 < x) :
    x < (1 + x) * Real.log (1 + x) := by
  have hmem : (1 + x) * Real.log (1 + x) / x ∈ Ioi 1 :=
    image_add_one_mul_log_div_Ioi ▸ ⟨x, hx, rfl⟩
  exact (one_lt_div hx).mp hmem

/-- The quotient $x \mapsto \frac{x}{\log(1 + x)}$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_self_div_log_one_add :
    StrictMonoOn (fun x : ℝ ↦ x / Real.log (1 + x)) (Ioi 0) := by
  refine strictMonoOn_Ioi_of_hasDerivAt_pos
    (f' := fun x ↦ ((1 + x) * Real.log (1 + x) - x) / ((1 + x) * Real.log (1 + x) ^ 2))
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h1x : 1 < 1 + x := by linarith
    have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos h1x
    exact ((hasDerivAt_id' x).div
      (((hasDerivAt_id' x).const_add 1).log (zero_lt_one.trans h1x).ne')
      hlog_pos.ne').congr_deriv (by field_simp [(zero_lt_one.trans h1x).ne', hlog_pos.ne'])
  · have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    have h1x_pos : 0 < 1 + x := by linarith
    exact div_pos (sub_pos.mpr (lt_add_one_mul_log_of_pos hx)) (by positivity)

/-- Right-hand limit $\lim_{x \to 0^+} \frac{x}{\log(1 + x)} = 1$. -/
theorem tendsto_self_div_log_one_add_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x / Real.log (1 + x)) (𝓝[>] 0) (𝓝 1) := by
  simpa [inv_div] using tendsto_log_one_add_div_nhdsGT_zero.inv₀ one_ne_zero

/-- Asymptotic growth $\lim_{x \to \infty} \frac{x}{\log(1 + x)} = +\infty$. -/
theorem tendsto_self_div_log_one_add_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log (1 + x)) atTop atTop := by
  have hc_pos : (0 : ℝ) < 2 * √2 := by positivity
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.atTop_div_const hc_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + x) ≤ 2 * √2 * √x := by
    have hsub : √(1 + x) ≤ √2 * √x := by
      rw [← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt (by linarith)
    linarith [log_le_two_mul_sqrt (by linarith : 0 < 1 + x)]
  calc
    √x / (2 * √2) = x / (2 * √2 * √x) := by
      have hxs : √x * √x = x := mul_self_sqrt hx0.le
      field_simp [(sqrt_pos.mpr hx0).ne', hc_pos.ne']
      linarith
    _ ≤ x / Real.log (1 + x) := div_le_div_of_nonneg_left hx0.le hlog_pos hlog_le

/-- The function $x \mapsto \frac{x}{\log(1 + x)}$ maps $(0, \infty)$ onto $(1, \infty)$. -/
theorem image_self_div_log_one_add_Ioi :
    (fun x : ℝ ↦ x / Real.log (1 + x)) '' Ioi 0 = Ioi 1 :=
  image_Ioi_eq_Ioi_of_continuousOn_tendsto
    (ContinuousOn.div continuousOn_id
      (ContinuousOn.log (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by linarith [mem_Ioi.mp hx])
      fun _ hx ↦ (Real.log_pos (by linarith [mem_Ioi.mp hx])).ne')
    strictMonoOn_self_div_log_one_add tendsto_self_div_log_one_add_nhdsGT_zero
    tendsto_self_div_log_one_add_atTop

/-- For $t \in (0, 1)$, the function $K \mapsto K(1 - t^{2 / K})$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_mul_one_sub_rpow_two_div_Ioi_zero {t : ℝ} (ht : t ∈ Ioo 0 1) :
    StrictMonoOn (fun K : ℝ ↦ K * (1 - t ^ (2 / K))) (Ioi 0) := by
  refine strictMonoOn_Ioi_of_hasDerivAt_pos
    (f' := fun K ↦ 1 - (1 - 2 * Real.log t / K) * t ^ (2 / K)) (fun K hK ↦ ?_) fun K hK ↦ ?_
  · refine ((hasDerivAt_id' K).mul
      ((hasDerivAt_const_rpow_div ht.1 hK.ne').const_sub 1)).congr_deriv ?_
    field_simp [hK.ne']; ring
  · set w := 2 * Real.log t / K
    have hw_neg : w < 0 := div_neg_of_neg_of_pos (by linarith [Real.log_neg ht.1 ht.2]) hK
    have hrw : t ^ (2 / K) = Real.exp w := by
      rw [rpow_def_of_pos ht.1]; congr 1; dsimp only [w]; ring
    rw [hrw]
    have hlt : 1 - w < Real.exp (-w) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hw_neg.ne)]
    have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos w)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    linarith

/-- For $t \in (0, 1)$, the function $K \mapsto K(1 - t^{2 / K})$ is strictly increasing on
$(1, \infty)$. -/
theorem strictMonoOn_mul_one_sub_rpow_two_div {t : ℝ} (ht : t ∈ Ioo 0 1) :
    StrictMonoOn (fun K : ℝ ↦ K * (1 - t ^ (2 / K))) (Ioi 1) :=
  (strictMonoOn_mul_one_sub_rpow_two_div_Ioi_zero ht).mono fun _ hK ↦ zero_lt_one.trans hK

/-! ### Power-logarithmic corollaries -/

/-- For any $x > 0$, the function $a \mapsto (1 + a x)^{1 / a}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_one_add_mul_rpow_inv_of_pos {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun a : ℝ ↦ (1 + a * x) ^ (1 / a)) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 < a := mem_Ioi.mp ha
  have hb0 : 0 < b := mem_Ioi.mp hb
  have hlt := strictMonoOn_self_div_log_one_add (mul_pos ha0 hx) (mul_pos hb0 hx)
    (mul_lt_mul_of_pos_right hab hx)
  have hpos_a : 0 < a * x / Real.log (1 + a * x) :=
    div_pos (mul_pos ha0 hx) (Real.log_pos (by linarith [mul_pos ha0 hx]))
  have hmul := mul_lt_mul_of_pos_left (inv_strictAnti₀ hpos_a hlt) hx
  have hlog_lt : Real.log (1 + b * x) * (1 / b) < Real.log (1 + a * x) * (1 / a) := by
    have h1 : x * (b * x / Real.log (1 + b * x))⁻¹ = Real.log (1 + b * x) * (1 / b) := by
      field_simp [hx.ne', hb0.ne']
    have h2 : x * (a * x / Real.log (1 + a * x))⁻¹ = Real.log (1 + a * x) * (1 / a) := by
      field_simp [hx.ne', ha0.ne']
    rwa [← h1, ← h2]
  rw [rpow_def_of_pos (by linarith [mul_pos hb0 hx] : 0 < 1 + b * x),
    rpow_def_of_pos (by linarith [mul_pos ha0 hx] : 0 < 1 + a * x)]
  exact Real.exp_strictMono hlog_lt

/-- For $x \in (0, 1)$, the function $a \mapsto (1 + a x)^{1 / a}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_one_add_mul_rpow_inv_Ioi_zero {x : ℝ} (hx : x ∈ Ioo 0 1) :
    StrictAntiOn (fun a : ℝ ↦ (1 + a * x) ^ (1 / a)) (Ioi 0) :=
  strictAntiOn_one_add_mul_rpow_inv_of_pos hx.1

/-- For $x \in (0, 1)$, the function $a \mapsto (1 + a x)^{1 / a}$ is strictly decreasing on
$(1, \infty)$. -/
theorem strictAntiOn_one_add_mul_rpow_inv {x : ℝ} (hx : x ∈ Ioo 0 1) :
    StrictAntiOn (fun a : ℝ ↦ (1 + a * x) ^ (1 / a)) (Ioi 1) :=
  (strictAntiOn_one_add_mul_rpow_inv_Ioi_zero hx).mono fun _ ha ↦ zero_lt_one.trans ha

/-- For $x \in (0, 1)$, the function $a \mapsto (\log(1 + x^a))^{1 / a}$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_log_one_add_rpow_inv_Ioi_zero {x : ℝ} (hx : x ∈ Ioo 0 1) :
    StrictMonoOn (fun a : ℝ ↦ (Real.log (1 + x ^ a)) ^ (1 / a)) (Ioi 0) := by
  set L : ℝ → ℝ := fun a ↦ Real.log (Real.log (1 + x ^ a)) / a
  have hL_mono : StrictMonoOn L (Ioi 0) := by
    refine strictMonoOn_Ioi_of_hasDerivAt_pos
      (f' := fun a ↦ (x ^ a * Real.log (x ^ a) / ((1 + x ^ a) * Real.log (1 + x ^ a)) -
        Real.log (Real.log (1 + x ^ a))) / a ^ 2) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · have hxa_pos : 0 < x ^ a := rpow_pos_of_pos hx.1 a
      have h1xa : 1 < 1 + x ^ a := by linarith
      have hlog_pos : 0 < Real.log (1 + x ^ a) := Real.log_pos h1xa
      have hd_rpow : HasDerivAt (fun a : ℝ ↦ x ^ a) (x ^ a * Real.log x) a := by
        refine (((hasDerivAt_id' a).const_mul (Real.log x)).exp.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by rw [rpow_def_of_pos hx.1])).congr_deriv ?_
        rw [rpow_def_of_pos hx.1]; ring
      have hd_log2 := ((hd_rpow.const_add 1).log (zero_lt_one.trans h1xa).ne').log hlog_pos.ne'
      refine (hd_log2.div (hasDerivAt_id' a) ha.ne').congr_deriv ?_
      rw [Real.log_rpow hx.1]
      field_simp [(zero_lt_one.trans h1xa).ne', hlog_pos.ne', ha.ne']
    · set y := x ^ a
      have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨rpow_pos_of_pos hx.1 a, rpow_lt_one hx.1.le hx.2 ha⟩
      have h1y_pos : 0 < 1 + y := by linarith [hy.1]
      have hlog_pos : 0 < Real.log (1 + y) := Real.log_pos (by linarith [hy.1])
      have h1 : Real.log (Real.log (1 + y)) < Real.log y :=
        Real.log_lt_log hlog_pos
          (by linarith [Real.log_lt_sub_one_of_pos h1y_pos (by linarith [hy.1])])
      have hquot : y / ((1 + y) * Real.log (1 + y)) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one_mul_log_of_pos hy.1)
      have h2 : Real.log y < y * Real.log y / ((1 + y) * Real.log (1 + y)) := by
        simpa [mul_div_right_comm] using mul_lt_mul_of_neg_right hquot (Real.log_neg hy.1 hy.2)
      exact div_pos (sub_pos.mpr (h1.trans h2)) (sq_pos_of_pos ha)
  intro a ha b hb hab
  dsimp only
  rw [rpow_def_of_pos (Real.log_pos (by linarith [rpow_pos_of_pos hx.1 a])),
    rpow_def_of_pos (Real.log_pos (by linarith [rpow_pos_of_pos hx.1 b]))]
  simpa [L, div_eq_mul_inv] using Real.exp_strictMono (hL_mono ha hb hab)

/-- For $x \in (0, 1)$, the function $a \mapsto (\log(1 + x^a))^{1 / a}$ is strictly increasing on
$(1, \infty)$. -/
theorem strictMonoOn_log_one_add_rpow_inv {x : ℝ} (hx : x ∈ Ioo 0 1) :
    StrictMonoOn (fun a : ℝ ↦ (Real.log (1 + x ^ a)) ^ (1 / a)) (Ioi 1) :=
  (strictMonoOn_log_one_add_rpow_inv_Ioi_zero hx).mono fun _ ha ↦ zero_lt_one.trans ha

/-- For $x \ge 0$ and $a \in [0, 1]$,
$\log(1 + x^a) \le \max\{\log(1 + x), \log(1 + x)^a\}$. -/
theorem log_one_add_rpow_le_max {x a : ℝ} (hx : 0 ≤ x) (ha : a ∈ Icc 0 1) :
    Real.log (1 + x ^ a) ≤ max (Real.log (1 + x)) (Real.log (1 + x) ^ a) := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [rpow_zero, rpow_zero, one_add_one_eq_two, ← Real.log_exp 1]
    exact le_max_of_le_right (Real.log_le_log zero_lt_two (by linarith [Real.exp_one_gt_d9]))
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [rpow_one]; exact le_max_left _ _
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [zero_rpow ha0.ne', add_zero, Real.log_one, zero_rpow ha0.ne', max_self]
  rcases lt_or_ge x 1 with hx1 | hx1
  · refine le_max_of_le_right ?_
    have hlt : (Real.log (1 + x ^ a)) ^ (1 / a) < (Real.log (1 + x ^ (1 : ℝ))) ^ (1 / (1 : ℝ)) :=
      strictMonoOn_log_one_add_rpow_inv_Ioi_zero ⟨hx0, hx1⟩ ha0 zero_lt_one ha1
    rw [rpow_one, div_one, rpow_one] at hlt
    have hpos : 0 ≤ Real.log (1 + x ^ a) := Real.log_nonneg (by linarith [rpow_pos_of_pos hx0 a])
    have hr := rpow_le_rpow (rpow_nonneg hpos _) hlt.le ha0.le
    rwa [← rpow_mul hpos, one_div_mul_cancel ha0.ne', rpow_one] at hr
  · exact le_max_of_le_left (Real.log_le_log (by linarith [rpow_pos_of_pos hx0 a])
      (by linarith [rpow_le_self_of_one_le hx1 ha.2]))


end Papers.arxiv_1008_4254

end
