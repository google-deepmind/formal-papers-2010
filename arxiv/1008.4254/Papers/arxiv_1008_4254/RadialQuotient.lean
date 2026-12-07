module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barkat A. Bhayo, Vladimir Božin, David Kalaj,
   and Matti Vuorinen, "Norm inequalities for vector functions", arXiv:1008.4254 (v3),
   https://arxiv.org/abs/1008.4254. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_1008_4254.Defs
public import TauCeti.Geometry.Euclidean.Inversion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Radial Homeomorphisms, Sphere Inversion Ray Bounds, and the Extremal Ray Distortion Constant

Radial homeomorphisms on the one-point compactification $\overline{E} = E \cup \{\infty\}$,
sphere-inversion distance and ray comparison bounds, trigonometric-power inequalities, and the exact
extremal constant $C(a, b) = 2 / (3^a - 1)$ for the two-exponent radial mapping $\mathcal{A}_{a, b}$
from Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for
vector functions* (`arXiv:1008.4254v3`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».onePointInversion`,
  `Papers.«arxiv-1008.4254».norm_inversion_sub_inversion`,
  `Papers.«arxiv-1008.4254».inversion_zero_ray_bounds`,
  `Papers.«arxiv-1008.4254».norm_smul_div_norm_sq_ray_bounds`,
  `Papers.«arxiv-1008.4254».norm_inversion_zero_sub_eq_three_mul_of_eq_neg`: sphere inversion
  extended to `OnePoint E ≃ₜ OnePoint E` swapping $a$ and $\infty$, the chordal-type inversion
  distance formula $\|h(x) - h(y)\| = r^2 \|x - y\| / (\|x - a\| \|y - a\|)$, and the sharp
  two-sided ray comparison bounds $\|h(x) - h(z)\| \le \|h(x) - h(y)\| \le 3 \|h(x) - h(z)\|$ with
  attainment at $x = -y$.
- `Papers.«arxiv-1008.4254».IsRadialHomeomorph`,
  `Papers.«arxiv-1008.4254».IsStrictRadialHomeomorph`,
  `Papers.«arxiv-1008.4254».onePointUnitInversion`,
  `Papers.«arxiv-1008.4254».onePointRadialTwoExpHomeomorph`,
  `Papers.«arxiv-1008.4254».isStrictRadialHomeomorph_onePointUnitInversion`,
  `Papers.«arxiv-1008.4254».isRadialHomeomorph_onePointRadialTwoExpHomeomorph`,
  `Papers.«arxiv-1008.4254».isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff`,
  `Papers.«arxiv-1008.4254».not_isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_half_two`:
  continuous-factor and homeomorphic-factor radial homeomorphism predicates on `OnePoint E`,
  unit-sphere inversion and $\mathcal{A}_{a, b}$ on `OnePoint E`, and the sharp characterization
  $(a - 1)(b - 1) > 0$.
- `Papers.«arxiv-1008.4254».sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_mul_le`,
  `Papers.«arxiv-1008.4254».sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le`,
  `Papers.«arxiv-1008.4254».one_add_rpow_div_two_add_rpow_sub_one_le`: two-parameter
  trigonometric-power and radial ratio inequalities for $0 < a \le 1 \le p$.
- `Papers.«arxiv-1008.4254».radialDistQuotient_le`,
  `Papers.«arxiv-1008.4254».radialDistQuotient_neg_self`,
  `Papers.«arxiv-1008.4254».radialDistSup_eq`,
  `Papers.«arxiv-1008.4254».tendsto_radialDistSup_nhdsLE_one`,
  `Papers.«arxiv-1008.4254».radialDistSup_euclideanSpace`: sharp pointwise upper bound, antipodal
  attainment, exact supremum $C(a, b) = 2 / (3^a - 1)$ for $0 < a \le 1 \le b$, and limit
  $\lim_{a \to 1} C(a, b) = 1$.

## Source correspondence

Read against `main.tex` (`arXiv:1008.4254v3`):
- Section 4, Definition 4.1 and Examples 4.1(1)–(2) (lines 613–623) and Abstract (lines 78–80):
  `IsRadialHomeomorph`, `IsStrictRadialHomeomorph`,
  `IsStrictRadialHomeomorph.isRadialHomeomorph`, `onePointUnitInversion`,
  `isStrictRadialHomeomorph_onePointUnitInversion`, `isRadialHomeomorph_onePointUnitInversion`,
  `onePointRadialTwoExpHomeomorph`, `isRadialHomeomorph_onePointRadialTwoExpHomeomorph`,
  `isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff`,
  `not_isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_half_two`.
- Section 4, Lemma 4.3 / Eq. (4.4) (lines 650–656): `inversion_eq_add_smul`,
  `norm_inversion_sub_inversion`, `onePointInversion`.
- Section 4, Lemma 4.5 (lines 662–683): `inversion_zero_ray_bounds`,
  `norm_smul_div_norm_sq_ray_bounds`, `norm_inversion_zero_sub_eq_three_mul_of_eq_neg`.
- Section 4, Lemma 4.12 (lines 771–799):
  `sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_mul_le`,
  `sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le`,
  `sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le_of_lt_or_lt`.
- Section 4, Lemma 4.13 / Eq. (4.14) (lines 802–821): `one_add_rpow_div_two_add_rpow_sub_one_le`.
- Section 1, Theorem 1.6 (lines 174–182; proof lines 826–895): `radialDistQuotient_le`,
  `radialDistQuotient_neg_self`, `radialDistQuotient_set_nonempty`,
  `radialDistQuotient_set_bddAbove`, `radialDistSup_eq`, `tendsto_radialDistSup_nhdsLE_one`,
  `tendsto_radialDistSup_nhdsLT_one`, `radialDistSup_euclideanSpace`,
  `tendsto_radialDistSup_euclideanSpace_nhdsLE_one`.

## Formalization notes

- In `arXiv:1008.4254v3`, Section 4, Definition 4.1 (lines 613–622), a homeomorphism
  $f : \overline{\mathbb{R}}^n \to \overline{\mathbb{R}}^n$ is called a radial function when
  $f(x) = g(|x|) x$ on $\mathbb{R}^n \setminus \{0\}$ for a homeomorphism
  $g : (0, \infty) \to (0, \infty)$ (whereas the Abstract, lines 79–80, requires
  $g : (0, \infty) \to (0, \infty)$ only to be continuous), and Example 4.1(2) lists
  $\mathcal{A}_{a, b}$ for all $a, b > 0$. On any nontrivial normed space, the radial scalar factor
  $g(t) = t^{a - 1}$ ($t \le 1$), $t^{b - 1}$ ($t > 1$) of $\mathcal{A}_{a, b}$ is uniquely
  determined on $(0, \infty)$: it is continuous into $(0, \infty)$ for all $a, b > 0$
  (`isRadialHomeomorph_onePointRadialTwoExpHomeomorph`), while $g$ itself is a homeomorphism of
  $(0, \infty)$ onto $(0, \infty)$ if and only if $(a - 1)(b - 1) > 0$
  (`isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff`). For instance, at
  $(a, b) = (1 / 2, 2)$ on $\mathbb{R}^2$, $g(1 / 4) = 2 = g(2)$ and
  $g((0, \infty)) = [1, \infty)$
  (`not_isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_half_two`). See
  `Papers/arxiv-1008.4254/README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology
open scoped OnePoint RealInnerProductSpace

namespace Papers.arxiv_1008_4254

/-! ### Sphere inversion on `OnePoint E`, distance formula, and ray comparison bounds -/

section InversionFormula

open EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector-space formula for sphere inversion in $S(a, r)$:
$h(x) = a + (r^2 / \|x - a\|^2) (x - a)$. -/
theorem inversion_eq_add_smul (a : E) (r : ℝ) (x : E) :
    inversion a r x = a + (r ^ 2 / ‖x - a‖ ^ 2) • (x - a) := by
  have hsub := inversion_vsub_center a r x
  rw [vsub_eq_sub, vsub_eq_sub, dist_eq_norm, div_pow, sub_eq_iff_eq_add] at hsub
  rw [hsub, add_comm]

private lemma inversion_zero_eq_smul (r : ℝ) (w : E) :
    inversion 0 r w = (r ^ 2 / ‖w‖ ^ 2) • w := by
  rw [inversion_eq_add_smul, zero_add, sub_zero]

/-- Distance formula for inversion in the sphere $S(a, r)$: for $x \ne a$ and $y \ne a$,
$\|h(x) - h(y)\| = r^2 \|x - y\| / (\|x - a\| \|y - a\|)$. -/
theorem norm_inversion_sub_inversion {a x y : E} (r : ℝ) (hx : x ≠ a) (hy : y ≠ a) :
    ‖inversion a r x - inversion a r y‖ = r ^ 2 * ‖x - y‖ / (‖x - a‖ * ‖y - a‖) := by
  simp_rw [← dist_eq_norm]
  rw [dist_inversion_inversion hx hy r, div_mul_eq_mul_div]

end InversionFormula

section OnePointInversion

open EuclideanGeometry

private lemma onePointInversion_involutive_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) {r : ℝ} (hr : r ≠ 0) :
    Function.Involutive (fun p : OnePoint E ↦ p.elim (OnePoint.some a) fun x ↦
      @ite _ (x = a) (Classical.propDecidable _) ∞ (OnePoint.some (inversion a r x))) := by
  intro p
  classical
  induction p using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe x =>
    rcases eq_or_ne x a with rfl | hx
    · dsimp only [OnePoint.elim_some]
      rw [ite_eq_left rfl, OnePoint.elim_infty]
    · have hinv : inversion a r x ≠ a := (inversion_eq_center hr).not.mpr hx
      dsimp only [OnePoint.elim_some]
      rw [ite_eq_right hx, OnePoint.elim_some, ite_eq_right hinv, inversion_inversion a hr x]

private lemma continuous_onePointInversion_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) :
    Continuous (fun p : OnePoint E ↦ p.elim (OnePoint.some a) fun x ↦
      @ite _ (x = a) (Classical.propDecidable _) ∞ (OnePoint.some (inversion a r x))) := by
  classical
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    dsimp only [OnePoint.elim_infty]
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hinv_a : Tendsto (inversion a r) (Bornology.cobounded E) (𝓝 a) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have htop : Tendsto (fun x : E ↦ r ^ 2 / dist x a) (Bornology.cobounded E) (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp (Metric.tendsto_dist_right_cobounded_atTop a)).const_mul
            (r ^ 2)
      filter_upwards [htop (Iio_mem_nhds hε)] with x hx
      rw [dist_inversion_center]
      exact hx
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp hinv_a).congr' ?_
    filter_upwards [Bornology.isBounded_singleton (x := a)] with x hx
    exact (ite_eq_right (mem_compl_singleton_iff.mp hx)).symm
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    rcases eq_or_ne a x with rfl | hax
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have hinfty : Tendsto (fun y : E ↦ OnePoint.some (inversion a r y)) (𝓝[≠] a) (𝓝 ∞) :=
        TauCeti.tendsto_coe_infty_of_tendsto_cobounded
          (tendsto_inversion_nhdsNE_center_cobounded (c := a) hr)
      dsimp only [Function.comp_def, OnePoint.elim_some]
      rw [ite_eq_left rfl]
      exact hinfty.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (ite_eq_right hy).symm)
    · have hx : x ≠ a := hax.symm
      have hcont : ContinuousAt (fun y : E ↦ OnePoint.some (inversion a r y)) x :=
        OnePoint.continuous_coe.continuousAt.comp
          (continuousAt_const.inversion continuousAt_const continuousAt_id hx)
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (ite_eq_right hy).symm

/-- Sphere inversion in $S(a, r)$ ($r \ne 0$) extended to a self-homeomorphism of `OnePoint E`
swapping the center $a$ with $\infty$. -/
@[expose]
noncomputable def onePointInversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) : OnePoint E ≃ₜ OnePoint E where
  toFun p := p.elim (OnePoint.some a) fun x ↦
    @ite _ (x = a) (Classical.propDecidable _) ∞ (OnePoint.some (inversion a r x))
  invFun p := p.elim (OnePoint.some a) fun x ↦
    @ite _ (x = a) (Classical.propDecidable _) ∞ (OnePoint.some (inversion a r x))
  left_inv := by exact onePointInversion_involutive_aux a hr
  right_inv := by exact onePointInversion_involutive_aux a hr
  continuous_toFun := by exact continuous_onePointInversion_aux a hr
  continuous_invFun := by exact continuous_onePointInversion_aux a hr

@[simp, grind =]
theorem onePointInversion_infty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) :
    onePointInversion a hr ∞ = OnePoint.some a := rfl

@[simp, grind =]
theorem onePointInversion_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) :
    onePointInversion a hr (OnePoint.some a) = ∞ := by
  classical
  exact ite_eq_left rfl

@[simp, grind =]
theorem onePointInversion_coe_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {a x : E} {r : ℝ} (hr : r ≠ 0) (hx : x ≠ a) :
    onePointInversion a hr (OnePoint.some x) = OnePoint.some (inversion a r x) := by
  classical
  exact ite_eq_right hx

@[simp, grind =]
theorem onePointInversion_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) :
    (onePointInversion a hr).symm = onePointInversion a hr := rfl

@[simp, grind =]
theorem onePointInversion_apply_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (a : E) {r : ℝ} (hr : r ≠ 0) (p : OnePoint E) :
    onePointInversion a hr (onePointInversion a hr p) = p :=
  onePointInversion_involutive_aux a hr p

end OnePointInversion

section RayBounds

open EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_radialRayPoint {x y : E} (hx : x ≠ 0) :
    ‖x - radialRayPoint x y‖ = ‖x - y‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsub : x - radialRayPoint x y = -(‖x - y‖ / ‖x‖) • x := by
    rw [radialRayPoint_def]
    calc
      x - ((‖x‖ + ‖x - y‖) / ‖x‖) • x
          = (1 : ℝ) • x - (1 + ‖x - y‖ / ‖x‖) • x := by
              rw [one_smul, add_div, div_self hpos.ne']
      _ = (1 - (1 + ‖x - y‖ / ‖x‖)) • x := (sub_smul _ _ x).symm
      _ = -(‖x - y‖ / ‖x‖) • x := by ring_nf
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Two-sided radial ray comparison bounds for origin-centered sphere inversion
$h(w) = \mathrm{inversion}\;0\;r\;w$ ($r > 0$): for nonzero $x, y \in E$ with $\|x\| \le \|y\|$ and
$z = (\|x\| + \|x - y\|) \|x\|^{-1} x$,
$\|h(x) - h(z)\| \le \|h(x) - h(y)\| \le 3 \|h(x) - h(z)\|$. -/
theorem inversion_zero_ray_bounds {r : ℝ} (hr : 0 < r) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖) :
    ‖inversion 0 r x - inversion 0 r (radialRayPoint x y)‖ ≤
        ‖inversion 0 r x - inversion 0 r y‖ ∧
      ‖inversion 0 r x - inversion 0 r y‖ ≤
        3 * ‖inversion 0 r x - inversion 0 r (radialRayPoint x y)‖ := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hz0 : 0 < ‖radialRayPoint x y‖ := by
    rw [norm_radialRayPoint hx]
    linarith [norm_nonneg (x - y)]
  have hz_ne : radialRayPoint x y ≠ 0 := norm_pos_iff.mp hz0
  rw [norm_inversion_sub_inversion r hx hz_ne, norm_inversion_sub_inversion r hx hy,
    sub_zero, sub_zero, sub_zero, norm_sub_radialRayPoint hx,
    norm_radialRayPoint hx]
  have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa [norm_radialRayPoint hx] using
      norm_right_le_norm_radialRayPoint hx (y := y)
  have hupper_sum : ‖x‖ + ‖x - y‖ ≤ 3 * ‖y‖ := by
    linarith [norm_sub_le x y]
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_left (mul_nonneg hr2.le (norm_nonneg _))
      (mul_pos hx0 hy0) (mul_le_mul_of_nonneg_left hy_le hx0.le)
  · rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hx0 hy0) (mul_pos hx0 (by positivity))]
    have hfactor : 0 ≤ r ^ 2 * ‖x - y‖ * ‖x‖ :=
      mul_nonneg (mul_nonneg hr2.le (norm_nonneg _)) hx0.le
    calc
      r ^ 2 * ‖x - y‖ * (‖x‖ * (‖x‖ + ‖x - y‖))
          = (r ^ 2 * ‖x - y‖ * ‖x‖) * (‖x‖ + ‖x - y‖) := by ring
      _ ≤ (r ^ 2 * ‖x - y‖ * ‖x‖) * (3 * ‖y‖) := mul_le_mul_of_nonneg_left hupper_sum hfactor
      _ = 3 * (r ^ 2 * ‖x - y‖) * (‖x‖ * ‖y‖) := by ring

/-- Explicit scalar-multiplication form of `inversion_zero_ray_bounds` for
$h(w) = (r^2 / \|w\|^2) w$ ($r > 0$, $x, y \ne 0$, $\|x\| \le \|y\|$). -/
theorem norm_smul_div_norm_sq_ray_bounds {r : ℝ} (hr : 0 < r) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    ‖(r ^ 2 / ‖x‖ ^ 2) • x -
        (r ^ 2 / ‖radialRayPoint x y‖ ^ 2) • radialRayPoint x y‖ ≤
      ‖(r ^ 2 / ‖x‖ ^ 2) • x - (r ^ 2 / ‖y‖ ^ 2) • y‖ ∧
    ‖(r ^ 2 / ‖x‖ ^ 2) • x - (r ^ 2 / ‖y‖ ^ 2) • y‖ ≤
      3 * ‖(r ^ 2 / ‖x‖ ^ 2) • x -
        (r ^ 2 / ‖radialRayPoint x y‖ ^ 2) • radialRayPoint x y‖ := by
  simp_rw [← inversion_zero_eq_smul]
  exact inversion_zero_ray_bounds hr hx hy hxy

/-- Attainment of the factor $3$ in `inversion_zero_ray_bounds` when $x = -y$ and
$x \ne 0$. -/
theorem norm_inversion_zero_sub_eq_three_mul_of_eq_neg {r : ℝ} {x y : E} (hx : x ≠ 0)
    (hxy : x = -y) :
    ‖inversion 0 r x - inversion 0 r y‖ =
      3 * ‖inversion 0 r x - inversion 0 r (radialRayPoint x y)‖ := by
  have hy_eq : y = -x := by rw [hxy, neg_neg]
  subst hy_eq
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hneg_ne : -x ≠ 0 := neg_ne_zero.mpr hx
  have hsub : ‖x - -x‖ = 2 * ‖x‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat]
  have hz_ne : radialRayPoint x (-x) ≠ 0 := by
    rw [← norm_pos_iff, norm_radialRayPoint hx, hsub]
    linarith
  rw [norm_inversion_sub_inversion r hx hneg_ne, norm_inversion_sub_inversion r hx hz_ne,
    sub_zero, sub_zero, sub_zero, norm_neg, norm_sub_radialRayPoint hx,
    norm_radialRayPoint hx, hsub]
  have hne : ‖x‖ ≠ 0 := hx0.ne'
  field_simp
  ring

end RayBounds

/-! ### Radial homeomorphisms on `OnePoint E` and Examples 4.1(1)–(2) -/

section RadialDefs

/-- A self-homeomorphism $f$ of `OnePoint E` is a radial homeomorphism (with continuous radial
scalar factor) if there exists a continuous map $g : (0, \infty) \to (0, \infty)$ such that
$f(x) = g(\|x\|) x$ for every $x \in E \setminus \{0\}$. -/
@[expose]
def IsRadialHomeomorph {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) ∧ Set.MapsTo g (Set.Ioi 0) (Set.Ioi 0) ∧
    ∀ x : E, x ≠ 0 → f (OnePoint.some x) = OnePoint.some (g ‖x‖ • x)

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».IsRadialHomeomorph`. -/
theorem isRadialHomeomorph_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) :
    IsRadialHomeomorph f =
      (∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) ∧ Set.MapsTo g (Set.Ioi 0) (Set.Ioi 0) ∧
        ∀ x : E, x ≠ 0 → f (OnePoint.some x) = OnePoint.some (g ‖x‖ • x)) := rfl

@[grind =]
theorem isRadialHomeomorph_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) :
    IsRadialHomeomorph f ↔
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) ∧ Set.MapsTo g (Set.Ioi 0) (Set.Ioi 0) ∧
        ∀ x : E, x ≠ 0 → f (OnePoint.some x) = OnePoint.some (g ‖x‖ • x) := Iff.rfl

/-- A self-homeomorphism $f$ of `OnePoint E` is a strict radial homeomorphism if its radial scalar
factor $g$ in $f(x) = g(\|x\|) x$ ($x \ne 0$) is itself a homeomorphism of $(0, \infty)$ onto
$(0, \infty)$. -/
@[expose]
def IsStrictRadialHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) : Prop :=
  ∃ g : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ),
    ∀ x : E, (hx : x ≠ 0) →
      f (OnePoint.some x) = OnePoint.some ((g ⟨‖x‖, norm_pos_iff.mpr hx⟩ : ℝ) • x)

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».IsStrictRadialHomeomorph`. -/
theorem isStrictRadialHomeomorph_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) :
    IsStrictRadialHomeomorph f =
      (∃ g : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ),
        ∀ x : E, (hx : x ≠ 0) →
          f (OnePoint.some x) = OnePoint.some ((g ⟨‖x‖, norm_pos_iff.mpr hx⟩ : ℝ) • x)) := rfl

@[grind =]
theorem isStrictRadialHomeomorph_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : OnePoint E ≃ₜ OnePoint E) :
    IsStrictRadialHomeomorph f ↔
      ∃ g : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ),
        ∀ x : E, (hx : x ≠ 0) →
          f (OnePoint.some x) = OnePoint.some ((g ⟨‖x‖, norm_pos_iff.mpr hx⟩ : ℝ) • x) :=
  Iff.rfl

/-- Every strict radial homeomorphism of `OnePoint E` is a radial homeomorphism. -/
theorem IsStrictRadialHomeomorph.isRadialHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : OnePoint E ≃ₜ OnePoint E} (hf : IsStrictRadialHomeomorph f) :
    IsRadialHomeomorph f := by
  rcases hf with ⟨g, hg⟩
  let gExt : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioi (0 : ℝ) then (g ⟨t, ht⟩ : ℝ) else 1
  refine ⟨gExt, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Ioi (0 : ℝ)).domRestrict gExt = fun t : Set.Ioi (0 : ℝ) ↦ (g t : ℝ) := by
      ext t
      exact dite_eq_left t.2
    rw [hfun]
    exact continuous_subtype_val.comp g.continuous
  · intro t ht
    change (if h : t ∈ Set.Ioi (0 : ℝ) then (g ⟨t, h⟩ : ℝ) else 1) ∈ Set.Ioi (0 : ℝ)
    rw [dite_eq_left ht]
    exact (g ⟨t, ht⟩).2
  · intro x hx
    have hx_mem : ‖x‖ ∈ Set.Ioi (0 : ℝ) := norm_pos_iff.mpr hx
    change f (OnePoint.some x) =
      OnePoint.some ((if ht : ‖x‖ ∈ Set.Ioi (0 : ℝ) then (g ⟨‖x‖, ht⟩ : ℝ) else 1) • x)
    rw [dite_eq_left hx_mem]
    exact hg x hx

end RadialDefs

section UnitInversionExample

/-- Unit-sphere inversion $h(x) = \|x\|^{-2} x$ ($x \ne 0$), $h(0) = \infty$, $h(\infty) = 0$ as a
self-homeomorphism of `OnePoint E`. -/
@[expose]
noncomputable def onePointUnitInversion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] : OnePoint E ≃ₜ OnePoint E :=
  onePointInversion (0 : E) one_ne_zero

/-- Definitional unfolding of `onePointUnitInversion`. -/
theorem onePointUnitInversion_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    onePointUnitInversion E = onePointInversion (0 : E) one_ne_zero := rfl

@[simp, grind =]
theorem onePointUnitInversion_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    onePointUnitInversion E (OnePoint.some 0) = ∞ :=
  onePointInversion_center (0 : E) one_ne_zero

@[simp, grind =]
theorem onePointUnitInversion_infty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    onePointUnitInversion E ∞ = OnePoint.some 0 := rfl

@[simp, grind =]
theorem onePointUnitInversion_coe_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {x : E} (hx : x ≠ 0) :
    onePointUnitInversion E (OnePoint.some x) = OnePoint.some ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [onePointUnitInversion_def, onePointInversion_coe_of_ne one_ne_zero hx,
    inversion_eq_add_smul, zero_add, sub_zero, one_pow, one_div]

/-- Away from the origin, `onePointUnitInversion` agrees with
`EuclideanGeometry.inversion 0 1`. -/
theorem onePointUnitInversion_coe_eq_inversion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {x : E} (hx : x ≠ 0) :
    onePointUnitInversion E (OnePoint.some x) =
      OnePoint.some (EuclideanGeometry.inversion 0 1 x) :=
  onePointInversion_coe_of_ne one_ne_zero hx

@[simp, grind =]
theorem onePointUnitInversion_symm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    (onePointUnitInversion E).symm = onePointUnitInversion E := rfl

@[simp, grind =]
theorem onePointUnitInversion_apply_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (p : OnePoint E) :
    onePointUnitInversion E (onePointUnitInversion E p) = p :=
  onePointInversion_apply_apply (0 : E) one_ne_zero p

/-- Unit-sphere inversion on `OnePoint E` is a strict radial homeomorphism with radial factor
$g(t) = t^{-2}$ on $(0, \infty)$. -/
theorem isStrictRadialHomeomorph_onePointUnitInversion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    IsStrictRadialHomeomorph (onePointUnitInversion E) := by
  refine ⟨{
    toFun := fun t ↦ ⟨(t.1 ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos t.2)⟩
    invFun := fun u ↦ ⟨(√u.1)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr u.2)⟩
    left_inv := fun t ↦ Subtype.ext <| by
      dsimp
      rw [Real.sqrt_inv, Real.sqrt_sq t.2.le, inv_inv]
    right_inv := fun u ↦ Subtype.ext <| by
      dsimp
      rw [inv_pow, Real.sq_sqrt u.2.le, inv_inv]
    continuous_toFun :=
      ((continuous_subtype_val.pow 2).inv₀ fun t ↦ pow_ne_zero 2 t.2.ne').subtype_mk _
    continuous_invFun :=
      ((Real.continuous_sqrt.comp continuous_subtype_val).inv₀
        fun u ↦ (Real.sqrt_pos.mpr u.2).ne').subtype_mk _ }, ?_⟩
  intro x hx
  exact onePointUnitInversion_coe_of_ne_zero hx

/-- Unit-sphere inversion on `OnePoint E` is a radial homeomorphism. -/
theorem isRadialHomeomorph_onePointUnitInversion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    IsRadialHomeomorph (onePointUnitInversion E) :=
  (isStrictRadialHomeomorph_onePointUnitInversion E).isRadialHomeomorph

end UnitInversionExample

section TwoExpExample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extension of the two-exponent radial homeomorphism $\mathcal{A}_{a, b}$ ($a, b > 0$) to
`OnePoint E ≃ₜ OnePoint E` fixing $\infty$. -/
@[expose]
noncomputable def onePointRadialTwoExpHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    OnePoint E ≃ₜ OnePoint E :=
  (radialTwoExpHomeomorph (E := E) ha hb).onePointCongr

/-- Definitional unfolding of `onePointRadialTwoExpHomeomorph`. -/
theorem onePointRadialTwoExpHomeomorph_def {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    onePointRadialTwoExpHomeomorph (E := E) ha hb =
      (radialTwoExpHomeomorph (E := E) ha hb).onePointCongr := rfl

@[simp, grind =]
theorem onePointRadialTwoExpHomeomorph_infty {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    onePointRadialTwoExpHomeomorph (E := E) ha hb ∞ = ∞ := rfl

@[simp, grind =]
theorem onePointRadialTwoExpHomeomorph_coe {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    onePointRadialTwoExpHomeomorph ha hb (OnePoint.some x) =
      OnePoint.some (radialTwoExp a b x) := rfl

@[simp, grind =]
theorem onePointRadialTwoExpHomeomorph_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (onePointRadialTwoExpHomeomorph (E := E) ha hb).symm =
      onePointRadialTwoExpHomeomorph (one_div_pos.mpr ha) (one_div_pos.mpr hb) := by
  ext p
  induction p using OnePoint.rec <;> rfl

private noncomputable def twoExpScalarFun (p q : ℝ) (t : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨if (t : ℝ) ≤ 1 then (t : ℝ) ^ p else (t : ℝ) ^ q, by
    split_ifs <;> exact Real.rpow_pos_of_pos t.2 _⟩

private lemma continuous_twoExpScalarFun (p q : ℝ) : Continuous (twoExpScalarFun p q) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_if_le continuous_subtype_val continuous_const
    (continuous_subtype_val.rpow_const fun t ↦ Or.inl t.2.ne').continuousOn
    (continuous_subtype_val.rpow_const fun t ↦ Or.inl t.2.ne').continuousOn fun t ht ↦ ?_
  rw [ht, Real.one_rpow, Real.one_rpow]

private lemma twoExpScalarFun_left_inv_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (t : Set.Ioi (0 : ℝ)) :
    twoExpScalarFun p⁻¹ q⁻¹ (twoExpScalarFun p q t) = t := by
  ext
  change (if (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ≤ 1 then
      (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ^ p⁻¹
    else (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ^ q⁻¹) = t.1
  rcases le_or_gt t.1 1 with ht | ht
  · have hle : t.1 ^ p ≤ 1 := Real.rpow_le_one t.2.le ht hp.le
    rw [ite_eq_left ht, ite_eq_left hle, ← Real.rpow_mul t.2.le, mul_inv_cancel₀ hp.ne',
      Real.rpow_one]
  · have hgt : 1 < t.1 ^ q := Real.one_lt_rpow ht hq
    rw [ite_eq_right ht.not_ge, ite_eq_right hgt.not_ge, ← Real.rpow_mul t.2.le,
      mul_inv_cancel₀ hq.ne', Real.rpow_one]

private lemma twoExpScalarFun_left_inv_of_neg {p q : ℝ} (hp : p < 0) (hq : q < 0)
    (t : Set.Ioi (0 : ℝ)) :
    twoExpScalarFun q⁻¹ p⁻¹ (twoExpScalarFun p q t) = t := by
  ext
  change (if (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ≤ 1 then
      (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ^ q⁻¹
    else (if t.1 ≤ 1 then t.1 ^ p else t.1 ^ q) ^ p⁻¹) = t.1
  rcases lt_trichotomy t.1 1 with ht | ht | ht
  · have hgt : 1 < t.1 ^ p := Real.one_lt_rpow_of_pos_of_lt_one_of_neg t.2 ht hp
    rw [ite_eq_left ht.le, ite_eq_right hgt.not_ge, ← Real.rpow_mul t.2.le,
      mul_inv_cancel₀ hp.ne, Real.rpow_one]
  · rw [ht, ite_eq_left le_rfl, Real.one_rpow, ite_eq_left le_rfl, Real.one_rpow]
  · have hlt : t.1 ^ q < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht hq
    rw [ite_eq_right ht.not_ge, ite_eq_left hlt.le, ← Real.rpow_mul t.2.le,
      mul_inv_cancel₀ hq.ne, Real.rpow_one]

/-- For all $a, b > 0$, `onePointRadialTwoExpHomeomorph` is a radial homeomorphism
with continuous scalar factor $g(t) = t^{a - 1}$ ($t \le 1$), $t^{b - 1}$ ($t > 1$). -/
theorem isRadialHomeomorph_onePointRadialTwoExpHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRadialHomeomorph (onePointRadialTwoExpHomeomorph (E := E) ha hb) := by
  refine ⟨fun t ↦ if t ≤ 1 then t ^ (a - 1) else t ^ (b - 1), ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (continuous_twoExpScalarFun (a - 1) (b - 1))
  · intro t ht
    change (if t ≤ 1 then t ^ (a - 1) else t ^ (b - 1)) ∈ Set.Ioi (0 : ℝ)
    split_ifs <;> exact Real.rpow_pos_of_pos ht _
  · intro x _
    rw [onePointRadialTwoExpHomeomorph_coe, radialTwoExp_eq_ite_le]
    congr 1
    exact (apply_ite (· • x) (‖x‖ ≤ 1) (‖x‖ ^ (a - 1)) (‖x‖ ^ (b - 1))).symm

/-- On a nontrivial real normed space, `onePointRadialTwoExpHomeomorph` ($a, b > 0$) is
a strict radial homeomorphism (whose scalar factor $g : (0, \infty) \to (0, \infty)$ is itself a
homeomorphism) if and only if $(a - 1)(b - 1) > 0$. -/
theorem isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff [Nontrivial E] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsStrictRadialHomeomorph (onePointRadialTwoExpHomeomorph (E := E) ha hb) ↔
      0 < (a - 1) * (b - 1) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let u : E := ‖v₀‖⁻¹ • v₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv₀_pos.ne']
    have hg_eq : ∀ t : Set.Ioi (0 : ℝ),
        (g t : ℝ) = if t.1 ≤ 1 then t.1 ^ (a - 1) else t.1 ^ (b - 1) := by
      intro t
      have hx_norm : ‖t.1 • u‖ = t.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos t.2, hu_norm, mul_one]
      have hx_ne : t.1 • u ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ t.2)
      have hsub : (⟨‖t.1 • u‖, norm_pos_iff.mpr hx_ne⟩ : Set.Ioi (0 : ℝ)) = t :=
        Subtype.ext hx_norm
      have hspec := hg (t.1 • u) hx_ne
      rw [onePointRadialTwoExpHomeomorph_coe, OnePoint.some_eq_iff, radialTwoExp_eq_ite_le,
        hsub, hx_norm, ← apply_ite (· • (t.1 • u))] at hspec
      exact (smul_left_injective ℝ hx_ne hspec).symm
    by_contra hnot
    have hle : (a - 1) * (b - 1) ≤ 0 := not_lt.mp hnot
    rcases eq_or_ne a 1 with rfl | ha_ne
    · let t₁ : Set.Ioi (0 : ℝ) := ⟨1 / 2, by norm_num⟩
      let t₂ : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
      have h12 : g t₁ = g t₂ := Subtype.ext (by rw [hg_eq t₁, hg_eq t₂]; norm_num)
      have := congrArg Subtype.val (g.injective h12)
      norm_num [t₁, t₂] at this
    · rcases eq_or_ne b 1 with rfl | hb_ne
      · let t₁ : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
        let t₂ : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
        have h12 : g t₁ = g t₂ := Subtype.ext (by rw [hg_eq t₁, hg_eq t₂]; norm_num)
        have := congrArg Subtype.val (g.injective h12)
        norm_num [t₁, t₂] at this
      · rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt
        · have hb_gt : 1 < b := by
            rcases lt_or_gt_of_ne hb_ne with hb_lt | hb_gt
            · exfalso
              linarith [mul_pos_of_neg_of_neg (sub_neg.mpr ha_lt) (sub_neg.mpr hb_lt)]
            · exact hb_gt
          obtain ⟨t, ht⟩ := g.surjective ⟨1 / 2, by norm_num⟩
          have hval : (g t : ℝ) = 1 / 2 := congrArg Subtype.val ht
          rw [hg_eq t] at hval
          split_ifs at hval with ht1
          · have hge : 1 ≤ t.1 ^ (a - 1) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos t.2 ht1 (sub_nonpos.mpr ha_lt.le)
            linarith
          · have hge : 1 ≤ t.1 ^ (b - 1) :=
              Real.one_le_rpow (lt_of_not_ge ht1).le (sub_nonneg.mpr hb_gt.le)
            linarith
        · have hb_lt : b < 1 := lt_of_le_of_ne (by nlinarith) hb_ne
          obtain ⟨t, ht⟩ := g.surjective ⟨2, by norm_num⟩
          have hval : (g t : ℝ) = 2 := congrArg Subtype.val ht
          rw [hg_eq t] at hval
          split_ifs at hval with ht1
          · have hle1 : t.1 ^ (a - 1) ≤ 1 :=
              Real.rpow_le_one t.2.le ht1 (sub_nonneg.mpr ha_gt.le)
            linarith
          · have hle1 : t.1 ^ (b - 1) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (lt_of_not_ge ht1).le (sub_nonpos.mpr hb_lt.le)
            linarith
  · have ⟨g, hg_val⟩ : ∃ g : Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ),
        ∀ t, g t = twoExpScalarFun (a - 1) (b - 1) t := by
      rcases mul_pos_iff.mp hab with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · exact ⟨{
          toFun := twoExpScalarFun (a - 1) (b - 1)
          invFun := twoExpScalarFun (a - 1)⁻¹ (b - 1)⁻¹
          left_inv := twoExpScalarFun_left_inv_of_pos ha1 hb1
          right_inv := fun u ↦ by
            simpa only [inv_inv] using
              twoExpScalarFun_left_inv_of_pos (inv_pos.mpr ha1) (inv_pos.mpr hb1) u
          continuous_toFun := continuous_twoExpScalarFun _ _
          continuous_invFun := continuous_twoExpScalarFun _ _ }, fun _ ↦ rfl⟩
      · exact ⟨{
          toFun := twoExpScalarFun (a - 1) (b - 1)
          invFun := twoExpScalarFun (b - 1)⁻¹ (a - 1)⁻¹
          left_inv := twoExpScalarFun_left_inv_of_neg ha1 hb1
          right_inv := fun u ↦ by
            simpa only [inv_inv] using
              twoExpScalarFun_left_inv_of_neg (inv_lt_zero.mpr hb1) (inv_lt_zero.mpr ha1) u
          continuous_toFun := continuous_twoExpScalarFun _ _
          continuous_invFun := continuous_twoExpScalarFun _ _ }, fun _ ↦ rfl⟩
    refine ⟨g, fun x hx ↦ ?_⟩
    rw [onePointRadialTwoExpHomeomorph_coe, radialTwoExp_eq_ite_le, hg_val]
    congr 1
    exact (apply_ite (· • x) (‖x‖ ≤ 1) (‖x‖ ^ (a - 1)) (‖x‖ ^ (b - 1))).symm

/-- Explicit counterexample on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) at $(a, b) = (1 / 2, 2)$:
`onePointRadialTwoExpHomeomorph` is not a strict radial homeomorphism because
$(1 / 2 - 1)(2 - 1) = -1 / 2 \le 0$. -/
theorem not_isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_half_two :
    ¬ IsStrictRadialHomeomorph
      (onePointRadialTwoExpHomeomorph (E := EuclideanSpace ℝ (Fin 2))
        (a := 1 / 2) (b := 2) one_half_pos two_pos) := by
  rw [isStrictRadialHomeomorph_onePointRadialTwoExpHomeomorph_iff]
  norm_num

end TwoExpExample

/-! ### Trigonometric-power and radial ratio inequalities -/

section TrigPower

open Real

private lemma one_add_rpow_le_one_add_mul {t r : ℝ} (ht : 0 ≤ 1 + t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + t) ^ r ≤ 1 + r * t := by
  have h := geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1) ht zero_le_one
    (add_sub_cancel r 1)
  rw [one_rpow, mul_one] at h
  linarith

private lemma one_add_sq_sub_two_mul_cos_nonneg {p : ℝ} (hp : 0 ≤ p) (s : ℝ) :
    0 ≤ 1 + p ^ 2 - 2 * p * cos s := by
  have hcos : cos s ≤ 1 := cos_le_one s
  have hdecomp : 1 + p ^ 2 - 2 * p * cos s = (p - 1) ^ 2 + 2 * p * (1 - cos s) := by ring
  rw [hdecomp]
  have : 0 ≤ 2 * p * (1 - cos s) := mul_nonneg (by positivity) (sub_nonneg.mpr hcos)
  positivity

/-- For $p \ge 1$, the chord length $X = \sqrt{1 + p^2 - 2 p \cos s}$ is strictly positive if and
only if $p > 1$ or $\cos s < 1$. -/
theorem sqrt_one_add_sq_sub_two_mul_cos_pos_iff {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    0 < √(1 + p ^ 2 - 2 * p * cos s) ↔ 1 < p ∨ cos s < 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcos : cos s ≤ 1 := cos_le_one s
  have hdecomp : 1 + p ^ 2 - 2 * p * cos s = (p - 1) ^ 2 + 2 * p * (1 - cos s) := by ring
  rw [sqrt_pos, hdecomp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    rw [le_antisymm hle.1 hp, le_antisymm hcos hle.2] at h
    norm_num at h
  · rcases h with hp1 | hc1
    · have : 0 < (p - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp1)
      have : 0 ≤ 2 * p * (1 - cos s) := mul_nonneg (by positivity) (sub_nonneg.mpr hcos)
      linarith
    · have : 0 ≤ (p - 1) ^ 2 := sq_nonneg _
      have : 0 < 2 * p * (1 - cos s) := mul_pos (by positivity) (sub_pos.mpr hc1)
      linarith

private lemma radialQuadQuotient_monotoneOn {a A C : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hA : 0 < A) (hC : C ≤ 0) :
    MonotoneOn (fun t : ℝ ↦ (A * t ^ 2 + C) / ((1 + t) ^ a - 1) ^ 2) (Set.Ioi 0) := by
  let N : ℝ → ℝ := fun t ↦ A * t ^ 2 + C
  let D : ℝ → ℝ := fun t ↦ (1 + t) ^ a - 1
  let q : ℝ → ℝ := fun t ↦ N t / D t ^ 2
  have hderiv : ∀ t : ℝ, 0 < t → ∃ q' : ℝ, HasDerivAt q q' t ∧ 0 ≤ q' := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hDt : 0 < D t := sub_pos.mpr (one_lt_rpow (by linarith) ha0)
    have hN_deriv : HasDerivAt N (A * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul A).add_const C
    have hD_deriv : HasDerivAt D (1 * (a * (1 + t) ^ (a - 1))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ a) (a * (1 + t) ^ (a - 1) * 1) t :=
        (hasDerivAt_rpow_const (p := a) (Or.inl h1t.ne')).comp t ((hasDerivAt_id t).const_add 1)
      rw [mul_comm] at h1
      exact h1.sub_const 1
    have hD2_deriv : HasDerivAt (fun u : ℝ ↦ D u ^ 2)
        ((2 : ℕ) * D t ^ (2 - 1) * (1 * (a * (1 + t) ^ (a - 1)))) t := hD_deriv.pow 2
    have hdiv : HasDerivAt q _ t := hN_deriv.div hD2_deriv (pow_ne_zero 2 hDt.ne')
    refine ⟨_, hdiv, div_nonneg ?_ (by positivity)⟩
    have hNt_le : N t ≤ A * t ^ 2 := by dsimp only [N]; linarith
    have hbern : (1 + t) ^ (1 - a) ≤ 1 + (1 - a) * t :=
      one_add_rpow_le_one_add_mul h1t.le (sub_nonneg.mpr ha1) (by linarith)
    have hcore : 0 ≤ D t - a * t * (1 + t) ^ (a - 1) := by
      have hmul1 : (1 + t) ^ (a - 1) * (1 + t) = (1 + t) ^ a := by
        rw [← rpow_add_one h1t.ne', sub_add_cancel]
      have hmul2 : (1 + t) ^ (a - 1) * (1 + t) ^ (1 - a) = 1 := by
        rw [← rpow_add h1t, sub_add_sub_cancel, sub_self, rpow_zero]
      have hstep : 0 ≤ (1 + t) ^ (a - 1) * (1 + (1 - a) * t - (1 + t) ^ (1 - a)) :=
        mul_nonneg (rpow_nonneg h1t.le _) (sub_nonneg.mpr hbern)
      have hid : (1 + t) ^ (a - 1) * (1 + (1 - a) * t - (1 + t) ^ (1 - a)) =
          D t - a * t * (1 + t) ^ (a - 1) := by
        dsimp only [D]
        calc
          (1 + t) ^ (a - 1) * (1 + (1 - a) * t - (1 + t) ^ (1 - a))
              = (1 + t) ^ (a - 1) * (1 + t) - (1 + t) ^ (a - 1) * (1 + t) ^ (1 - a) -
                  a * t * (1 + t) ^ (a - 1) := by ring
          _ = (1 + t) ^ a - 1 - a * t * (1 + t) ^ (a - 1) := by rw [hmul1, hmul2]
      rwa [← hid]
    have hbound : N t * (a * (1 + t) ^ (a - 1)) ≤ A * t ^ 2 * (a * (1 + t) ^ (a - 1)) :=
      mul_le_mul_of_nonneg_right hNt_le (mul_nonneg ha0.le (rpow_nonneg h1t.le _))
    have hprod_nonneg : 0 ≤ 2 * A * t * D t * (D t - a * t * (1 + t) ^ (a - 1)) :=
      mul_nonneg (by positivity) hcore
    have hcast1 : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t := by norm_num
    have hcast2 : ((2 : ℕ) : ℝ) * D t ^ (2 - 1) * (1 * (a * (1 + t) ^ (a - 1))) =
        2 * D t * (a * (1 + t) ^ (a - 1)) := by norm_num
    rw [hcast1, hcast2]
    nlinarith
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) ?_ (f' := deriv q) ?_ ?_
  · intro t ht
    obtain ⟨q', hq', -⟩ := hderiv t ht
    exact hq'.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht ⊢
    obtain ⟨q', hq', -⟩ := hderiv t ht
    rw [hq'.deriv]
    exact hq'.hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    obtain ⟨q', hq', hq'0⟩ := hderiv t ht
    rwa [hq'.deriv]

/-- Cleared-denominator trigonometric-power inequality: for $0 < a \le 1$, $p \ge 1$, and all
$s \in \mathbb{R}$, with $X = \sqrt{1 + p^2 - 2 p \cos s}$,
$\sqrt{1 + p^{2 a} - 2 p^a \cos s} ((2 + p)^a - 1) \le (1 + p^a) ((1 + X)^a - 1)$. -/
theorem sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_mul_le {a p : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hp : 1 ≤ p) (s : ℝ) :
    √(1 + p ^ (2 * a) - 2 * p ^ a * cos s) * ((2 + p) ^ a - 1) ≤
      (1 + p ^ a) * ((1 + √(1 + p ^ 2 - 2 * p * cos s)) ^ a - 1) := by
  let X := √(1 + p ^ 2 - 2 * p * cos s)
  change √(1 + p ^ (2 * a) - 2 * p ^ a * cos s) * ((2 + p) ^ a - 1) ≤
    (1 + p ^ a) * ((1 + X) ^ a - 1)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le (sqrt_nonneg (1 + p ^ 2 - 2 * p * cos s)) with hX0 | hX_pos
  · have hnot : ¬ (1 < p ∨ cos s < 1) :=
      (sqrt_one_add_sq_sub_two_mul_cos_pos_iff hp s).not.mp (by rw [← hX0]; exact lt_irrefl 0)
    push Not at hnot
    rw [show X = 0 from hX0.symm, le_antisymm hnot.1 hp, le_antisymm (cos_le_one s) hnot.2]
    norm_num
  · have hX_sq : X ^ 2 = 1 + p ^ 2 - 2 * p * cos s :=
      sq_sqrt (one_add_sq_sub_two_mul_cos_nonneg hp0.le s)
    have hX_le : X ≤ 1 + p :=
      (sqrt_le_iff).mpr ⟨by positivity, by nlinarith [neg_one_le_cos s]⟩
    let A : ℝ := p ^ (a - 1)
    let C : ℝ := (1 - p ^ (a + 1)) * (1 - p ^ (a - 1))
    have hC_nonpos : C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (one_le_rpow hp (by linarith)))
      (sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hp (by linarith)))
    have hpa1 : p ^ (a - 1) * p = p ^ a := by rw [← rpow_add_one hp0.ne', sub_add_cancel]
    have hpa2 : p ^ (a - 1) * p ^ 2 = p ^ (a + 1) := by
      rw [← rpow_natCast p 2, ← rpow_add hp0]; congr 1; ring
    have hpa2a : p ^ (a + 1) * p ^ (a - 1) = p ^ (2 * a) := by
      rw [← rpow_add hp0]; congr 1; ring
    have hp2a_sq : p ^ (2 * a) = (p ^ a) ^ 2 := by rw [mul_comm 2 a, rpow_mul hp0.le, rpow_two]
    have hNX : A * X ^ 2 + C = 1 + p ^ (2 * a) - 2 * p ^ a * cos s := by
      dsimp only [A, C]
      rw [hX_sq]
      linear_combination -2 * cos s * hpa1 + hpa2 + hpa2a
    have hN1p : A * (1 + p) ^ 2 + C = (1 + p ^ a) ^ 2 := by
      dsimp only [A, C]
      linear_combination 2 * hpa1 + hpa2 + hpa2a + hp2a_sq
    have hNX_nonneg : 0 ≤ A * X ^ 2 + C := by
      rw [hNX, hp2a_sq]
      exact one_add_sq_sub_two_mul_cos_nonneg (rpow_nonneg hp0.le a) s
    have h1p_pos : (1 + p) ∈ Set.Ioi (0 : ℝ) := add_pos zero_lt_one hp0
    have hq_le := radialQuadQuotient_monotoneOn ha0 ha1 (rpow_pos_of_pos hp0 (a - 1)) hC_nonpos
      hX_pos h1p_pos hX_le
    have hDX : 0 < (1 + X) ^ a - 1 := sub_pos.mpr (one_lt_rpow (by linarith) ha0)
    have hD1p : 0 < (2 + p) ^ a - 1 := sub_pos.mpr (one_lt_rpow (by linarith) ha0)
    have h11p : (1 + (1 + p)) ^ a - 1 = (2 + p) ^ a - 1 := by ring_nf
    have hsq_le : (√(1 + p ^ (2 * a) - 2 * p ^ a * cos s) / ((1 + X) ^ a - 1)) ^ 2 ≤
        ((1 + p ^ a) / ((2 + p) ^ a - 1)) ^ 2 := by
      rw [div_pow, div_pow, ← hNX, sq_sqrt hNX_nonneg, ← hN1p, ← h11p]
      exact hq_le
    have h1pa : 0 ≤ 1 + p ^ a := add_nonneg zero_le_one (rpow_nonneg hp0.le a)
    exact (div_le_div_iff₀ hDX hD1p).mp (le_of_sq_le_sq hsq_le (div_nonneg h1pa hD1p.le))

/-- Ratio form of the trigonometric-power inequality when $X = \sqrt{1 + p^2 - 2 p \cos s} > 0$:
for $0 < a \le 1$ and $p \ge 1$,
$\sqrt{1 + p^{2 a} - 2 p^a \cos s} / (-1 + (1 + X)^a) \le (1 + p^a) / (-1 + (2 + p)^a)$. -/
theorem sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le {a p s : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hp : 1 ≤ p) (hX : 0 < √(1 + p ^ 2 - 2 * p * cos s)) :
    √(1 + p ^ (2 * a) - 2 * p ^ a * cos s) / (-1 + (1 + √(1 + p ^ 2 - 2 * p * cos s)) ^ a) ≤
      (1 + p ^ a) / (-1 + (2 + p) ^ a) := by
  let X := √(1 + p ^ 2 - 2 * p * cos s)
  have hDX : 0 < -1 + (1 + X) ^ a := by linarith [one_lt_rpow (by linarith : 1 < 1 + X) ha0]
  have hD2 : 0 < -1 + (2 + p) ^ a := by linarith [one_lt_rpow (by linarith : 1 < 2 + p) ha0]
  rw [div_le_div_iff₀ hDX hD2]
  linarith [sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_mul_le ha0 ha1 hp s]

/-- Ratio form of the trigonometric-power inequality under $1 < p \vee \cos s < 1$. -/
theorem sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le_of_lt_or_lt {a p s : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hp : 1 ≤ p) (h : 1 < p ∨ cos s < 1) :
    √(1 + p ^ (2 * a) - 2 * p ^ a * cos s) / (-1 + (1 + √(1 + p ^ 2 - 2 * p * cos s)) ^ a) ≤
      (1 + p ^ a) / (-1 + (2 + p) ^ a) :=
  sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le ha0 ha1 hp
    ((sqrt_one_add_sq_sub_two_mul_cos_pos_iff hp s).mpr h)

/-- Monotone upper bound on $(1 + p^d) / ((2 + p)^d - 1)$ for $p \ge 1$ and $0 < d \le 1$:
$(1 + p^d) / ((2 + p)^d - 1) \le 2 / (3^d - 1)$. -/
theorem one_add_rpow_div_two_add_rpow_sub_one_le {p d : ℝ} (hp : 1 ≤ p) (hd0 : 0 < d)
    (hd1 : d ≤ 1) :
    (1 + p ^ d) / ((2 + p) ^ d - 1) ≤ 2 / (3 ^ d - 1) := by
  have hden_p : 0 < (2 + p) ^ d - 1 := sub_pos.mpr (one_lt_rpow (by linarith) hd0)
  have hden_3 : 0 < (3 : ℝ) ^ d - 1 := sub_pos.mpr (one_lt_rpow (by norm_num) hd0)
  rw [div_le_div_iff₀ hden_p hden_3]
  let h : ℝ → ℝ := fun x ↦ ((3 : ℝ) ^ d - 1) * (1 + x ^ d) - 2 * ((2 + x) ^ d - 1)
  suffices hle : h p ≤ h 1 by
    have h1 : h 1 = 0 := by dsimp only [h]; rw [one_rpow]; norm_num; ring
    rw [h1] at hle
    dsimp only [h] at hle
    linarith
  have hh_deriv : ∀ x : ℝ, 1 ≤ x → ∃ h' : ℝ, HasDerivAt h h' x ∧ h' ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h2x0 : 0 < 2 + x := by positivity
    have hd_x : HasDerivAt (fun u : ℝ ↦ ((3 : ℝ) ^ d - 1) * (1 + u ^ d))
        (((3 : ℝ) ^ d - 1) * (d * x ^ (d - 1))) x := by
      have h1 := (hasDerivAt_rpow_const (p := d) (Or.inl hx0.ne')).const_add 1
      exact h1.const_mul ((3 : ℝ) ^ d - 1)
    have hd_2x : HasDerivAt (fun u : ℝ ↦ 2 * ((2 + u) ^ d - 1))
        (2 * (1 * (d * (2 + x) ^ (d - 1)))) x := by
      have hcomp : HasDerivAt (fun u : ℝ ↦ (2 + u) ^ d) (d * (2 + x) ^ (d - 1) * 1) x :=
        (hasDerivAt_rpow_const (p := d) (Or.inl h2x0.ne')).comp x ((hasDerivAt_id x).const_add 2)
      rw [mul_comm] at hcomp
      exact (hcomp.sub_const 1).const_mul 2
    refine ⟨_, hd_x.sub hd_2x, ?_⟩
    have hratio : (2 + x) / x ≤ 3 := (div_le_iff₀ hx0).mpr (by linarith)
    have hrpow1 : ((2 + x) / x) ^ (1 - d) ≤ (3 : ℝ) ^ (1 - d) :=
      rpow_le_rpow (by positivity) hratio (sub_nonneg.mpr hd1)
    have h3_ge : 1 ≤ (3 : ℝ) ^ (1 - d) := one_le_rpow (by norm_num) (sub_nonneg.mpr hd1)
    have h3_prod : (3 : ℝ) ^ (1 - d) * ((3 : ℝ) ^ d - 1) ≤ 2 := by
      have hmul : (3 : ℝ) ^ (1 - d) * (3 : ℝ) ^ d = 3 := by
        rw [← rpow_add (by norm_num : (0 : ℝ) < 3), sub_add_cancel, rpow_one]
      linarith
    have hprod : ((2 + x) / x) ^ (1 - d) * ((3 : ℝ) ^ d - 1) ≤ 2 :=
      (mul_le_mul_of_nonneg_right hrpow1 hden_3.le).trans h3_prod
    have hcancel : ((2 + x) / x) ^ (1 - d) * (2 + x) ^ (d - 1) = x ^ (d - 1) := by
      rw [div_rpow h2x0.le hx0.le, div_eq_mul_inv, mul_right_comm, ← rpow_add h2x0,
        sub_add_sub_cancel, sub_self, rpow_zero, one_mul, ← rpow_neg hx0.le, neg_sub]
    have hterm_le : ((3 : ℝ) ^ d - 1) * x ^ (d - 1) ≤ 2 * (2 + x) ^ (d - 1) := by
      have hm := mul_le_mul_of_nonneg_right hprod (rpow_nonneg h2x0.le (d - 1))
      calc
        ((3 : ℝ) ^ d - 1) * x ^ (d - 1)
            = ((2 + x) / x) ^ (1 - d) * ((3 : ℝ) ^ d - 1) * (2 + x) ^ (d - 1) := by
                rw [← hcancel]; ring
        _ ≤ 2 * (2 + x) ^ (d - 1) := hm
    nlinarith
  have hanti : AntitoneOn h (Set.Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) ?_ (f' := deriv h) ?_ ?_
    · intro x hx
      obtain ⟨h', hh', -⟩ := hh_deriv x hx
      exact hh'.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx ⊢
      obtain ⟨h', hh', -⟩ := hh_deriv x hx.le
      rw [hh'.deriv]
      exact hh'.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨h', hh', hh'0⟩ := hh_deriv x hx.le
      rwa [hh'.deriv]
  exact hanti (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hp hp

end TrigPower

/-! ### Extremal ray distortion constant `C(a, b) = 2 / (3^a - 1)` and limit as `a → 1` -/

section ExtremalQuotient

private lemma radialTwoExp_eq_norm_smul_inv_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) (x : E) :
    radialTwoExp a b x = ‖radialTwoExp a b x‖ • (‖x‖⁻¹ • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · rw [norm_radialTwoExp_of_norm_lt_one ha hlt, radialTwoExp_of_norm_lt_one hlt, smul_smul,
        ← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]
    · rw [norm_radialTwoExp_of_one_le_norm a b hge, radialTwoExp_of_one_le_norm hge, smul_smul,
        ← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]

private lemma norm_radialTwoExp_strictMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x z : E} (hx : ‖x‖ < ‖z‖) :
    ‖radialTwoExp a b x‖ < ‖radialTwoExp a b z‖ := by
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hx1 : ‖x‖ ≤ 1 := hx.le.trans hz1
    rw [norm_radialTwoExp_of_norm_le_one ha hx1, norm_radialTwoExp_of_norm_le_one ha hz1]
    exact Real.rpow_lt_rpow (norm_nonneg x) hx ha
  · rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
    · rw [norm_radialTwoExp_of_norm_lt_one ha hx1, norm_radialTwoExp_of_one_le_norm a b hz1.le]
      exact (Real.rpow_lt_one (norm_nonneg x) hx1 ha).trans (Real.one_lt_rpow hz1 hb)
    · rw [norm_radialTwoExp_of_one_le_norm a b hx1, norm_radialTwoExp_of_one_le_norm a b hz1.le]
      exact Real.rpow_lt_rpow (norm_nonneg x) hx hb

/-- Along the positive ray through $x \ne 0$, the denominator of `radialDistQuotient`
equals $\|\mathcal{A}_{a, b}(z)\| - \|\mathcal{A}_{a, b}(x)\|$. -/
theorem norm_radialTwoExp_sub_radialRayPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : E} (hx : x ≠ 0) (hxy : x ≠ y) :
    ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y)‖ =
      ‖radialTwoExp a b (radialRayPoint x y)‖ - ‖radialTwoExp a b x‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlt : ‖x‖ < ‖radialRayPoint x y‖ := norm_left_lt_norm_radialRayPoint hx hxy
  have hz0 : 0 < ‖radialRayPoint x y‖ := hx0.trans hlt
  have hunit_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx0.ne']
  have hz_unit : ‖radialRayPoint x y‖⁻¹ • radialRayPoint x y = ‖x‖⁻¹ • x := by
    conv_lhs => arg 2; rw [radialRayPoint_eq_smul hx]
    rw [← norm_radialRayPoint hx, inv_smul_smul₀ hz0.ne']
  have hdiff : radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y) =
      (‖radialTwoExp a b x‖ - ‖radialTwoExp a b (radialRayPoint x y)‖) • (‖x‖⁻¹ • x) := by
    conv_lhs =>
      rw [radialTwoExp_eq_norm_smul_inv_norm ha x,
        radialTwoExp_eq_norm_smul_inv_norm ha (radialRayPoint x y)]
    rw [hz_unit, sub_smul]
  have hlt_exp : ‖radialTwoExp a b x‖ < ‖radialTwoExp a b (radialRayPoint x y)‖ :=
    norm_radialTwoExp_strictMono ha hb hlt
  rw [hdiff, norm_smul, hunit_norm, mul_one, Real.norm_eq_abs, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hlt_exp)]

private lemma one_le_two_div_three_rpow_sub_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 ≤ 2 / ((3 : ℝ) ^ a - 1) := by
  have hpos : 0 < (3 : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha0)
  have hle : (3 : ℝ) ^ a ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ha1
  rw [le_div_iff₀ hpos]
  linarith

private lemma radialDistQuotient_le_one_of_scalar_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha0 : 0 < a) (hb : 1 ≤ b) {x y : E} (hx : x ≠ 0) (hxy : x ≠ y)
    (h1y : 1 ≤ ‖y‖) {cx : ℝ} (hcx_smul : radialTwoExp a b x = cx • x)
    (hcx_norm : ‖radialTwoExp a b x‖ = cx * ‖x‖) (hcx_le : cx ≤ ‖y‖ ^ (b - 1)) :
    radialDistQuotient a b x y ≤ 1 := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one h1y
  have hyz : ‖y‖ ≤ ‖radialRayPoint x y‖ := norm_right_le_norm_radialRayPoint hx
  have h1z : 1 ≤ ‖radialRayPoint x y‖ := h1y.trans hyz
  have hden_eq := norm_radialTwoExp_sub_radialRayPoint ha0 hb0 hx hxy
  have hlt_rz := norm_left_lt_norm_radialRayPoint hx hxy
  have hden_pos : 0 < ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y)‖ := by
    rw [hden_eq]
    exact sub_pos.mpr (norm_radialTwoExp_strictMono ha0 hb0 hlt_rz)
  rw [radialDistQuotient_def, div_le_one hden_pos, hden_eq,
    norm_radialTwoExp_of_one_le_norm a b h1z, norm_radialRayPoint hx, hcx_norm,
    radialTwoExp_of_one_le_norm h1y, hcx_smul]
  let cy : ℝ := ‖y‖ ^ (b - 1)
  have hcy_nonneg : 0 ≤ cy := Real.rpow_nonneg hy_pos.le _
  have htri : ‖cx • x - cy • y‖ ≤ (cy - cx) * ‖x‖ + cy * ‖x - y‖ := by
    calc
      ‖cx • x - cy • y‖ = ‖(cx • x - cy • x) + (cy • x - cy • y)‖ := by abel_nf
      _ ≤ ‖cx • x - cy • x‖ + ‖cy • x - cy • y‖ := norm_add_le _ _
      _ = (cy - cx) * ‖x‖ + cy * ‖x - y‖ := by
          rw [← sub_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcx_le), abs_of_nonneg hcy_nonneg]
  have hrpow_mono : cy ≤ (‖x‖ + ‖x - y‖) ^ (b - 1) := by
    dsimp only [cy]
    rw [← norm_radialRayPoint hx]
    exact Real.rpow_le_rpow hy_pos.le hyz (sub_nonneg.mpr hb)
  have hz_pos : 0 < ‖x‖ + ‖x - y‖ := by
    rw [← norm_radialRayPoint hx]
    exact lt_of_lt_of_le zero_lt_one h1z
  have hpow_z : (‖x‖ + ‖x - y‖) ^ (b - 1) * (‖x‖ + ‖x - y‖) = (‖x‖ + ‖x - y‖) ^ b := by
    rw [← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
  have hmul_le : cy * (‖x‖ + ‖x - y‖) ≤ (‖x‖ + ‖x - y‖) ^ b :=
    (mul_le_mul_of_nonneg_right hrpow_mono hz_pos.le).trans_eq hpow_z
  linarith

private lemma norm_smul_sub_smul_eq_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : ℝ) (x y : E) :
    ‖c₁ • x - c₂ • y‖ =
      √((c₁ * ‖x‖) ^ 2 + (c₂ * ‖y‖) ^ 2 -
        2 * (c₁ * ‖x‖) * (c₂ * ‖y‖) * Real.cos (InnerProductGeometry.angle x y)) := by
  rw [← Real.sqrt_sq (norm_nonneg (c₁ • x - c₂ • y))]
  congr 1
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm x y]
  ring

private lemma radialDistQuotient_ratio_core {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {x y : E} (hx : x ≠ 0)
    (hxy : x ≠ y) (hnorm : ‖x‖ ≤ ‖y‖) {cx cy : ℝ} (hcx : cx * ‖x‖ = ‖x‖ ^ c)
    (hcy : cy * ‖y‖ = ‖x‖ ^ c * (‖y‖ / ‖x‖) ^ c) :
    ‖cx • x - cy • y‖ / ((‖x‖ + ‖x - y‖) ^ c - ‖x‖ ^ c) ≤ 2 / ((3 : ℝ) ^ c - 1) := by
  let r : ℝ := ‖x‖
  let R : ℝ := ‖y‖
  let p : ℝ := R / r
  let s : ℝ := InnerProductGeometry.angle x y
  let X : ℝ := √(1 + p ^ 2 - 2 * p * Real.cos s)
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hp : 1 ≤ p := (one_le_div hr).mpr hnorm
  have hRp : R = r * p := (mul_div_cancel₀ R hr.ne').symm
  have hd_eq : ‖x - y‖ = r * X := by
    have h1 := norm_smul_sub_smul_eq_sqrt 1 1 x y
    rw [one_smul, one_smul, one_mul, one_mul] at h1
    change ‖x - y‖ = √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos s) at h1
    rw [h1, hRp]
    have hfac : r ^ 2 + (r * p) ^ 2 - 2 * r * (r * p) * Real.cos s =
        r ^ 2 * (1 + p ^ 2 - 2 * p * Real.cos s) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hX_pos : 0 < X := pos_of_mul_pos_right (hd_eq ▸ hd_pos) hr.le
  have hrc_pos : 0 < r ^ c := Real.rpow_pos_of_pos hr c
  have hnum_eq : ‖cx • x - cy • y‖ = r ^ c * √(1 + p ^ (2 * c) - 2 * p ^ c * Real.cos s) := by
    rw [norm_smul_sub_smul_eq_sqrt, hcx, hcy]
    change √((r ^ c) ^ 2 + (r ^ c * p ^ c) ^ 2 -
        2 * r ^ c * (r ^ c * p ^ c) * Real.cos s) = _
    have hp2c : p ^ (2 * c) = (p ^ c) ^ 2 := by
      rw [mul_comm 2 c, Real.rpow_mul (by positivity), Real.rpow_two]
    have hfac : (r ^ c) ^ 2 + (r ^ c * p ^ c) ^ 2 - 2 * r ^ c * (r ^ c * p ^ c) * Real.cos s =
        (r ^ c) ^ 2 * (1 + p ^ (2 * c) - 2 * p ^ c * Real.cos s) := by rw [hp2c]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrc_pos.le]
  have hden_eq : (r + ‖x - y‖) ^ c - r ^ c = r ^ c * ((1 + X) ^ c - 1) := by
    rw [hd_eq, show r + r * X = r * (1 + X) by ring, Real.mul_rpow hr.le (by positivity)]
    ring
  change ‖cx • x - cy • y‖ / ((r + ‖x - y‖) ^ c - r ^ c) ≤ _
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hrc_pos.ne']
  have hle1 := sqrt_one_add_rpow_two_mul_sub_two_mul_rpow_mul_cos_div_le hc0 hc1 hp hX_pos
  rw [show (1 + X) ^ c - 1 = -1 + (1 + X) ^ c by ring]
  exact hle1.trans (by
    rw [show -1 + (2 + p) ^ c = (2 + p) ^ c - 1 by ring]
    exact one_add_rpow_div_two_add_rpow_sub_one_le hp hc0 hc1)

private lemma radialDistQuotient_le_of_cross_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hnorm : ‖x‖ ≤ ‖y‖) (hr1 : ‖x‖ < 1)
    (h1R : 1 < ‖y‖) (hscalar : ‖y‖ ^ (b - 1) < ‖x‖ ^ (a - 1)) :
    radialDistQuotient a b x y ≤ 2 / (3 ^ a - 1) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hR : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let α : ℝ := ‖x‖ ^ a / ‖y‖ ^ b
  let β : ℝ := ‖x‖ / ‖y‖
  have hα_pos : 0 < α := div_pos (Real.rpow_pos_of_pos hr a) (Real.rpow_pos_of_pos hR b)
  have hβ_pos : 0 < β := div_pos hr hR
  have hlogβ_neg : Real.log β < 0 := Real.log_neg hβ_pos ((div_lt_one hR).mpr (hr1.trans h1R))
  have hβ_lt_α : β < α := by
    have hra : ‖x‖ ^ a = ‖x‖ ^ (a - 1) * ‖x‖ := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    have hRb : ‖y‖ ^ b = ‖y‖ ^ (b - 1) * ‖y‖ := by rw [← Real.rpow_add_one hR.ne', sub_add_cancel]
    dsimp only [α, β]
    rw [hra, hRb, mul_div_mul_comm]
    exact lt_mul_of_one_lt_left hβ_pos ((one_lt_div (Real.rpow_pos_of_pos hR _)).mpr hscalar)
  have hα_le_βa : α ≤ β ^ a := by
    dsimp only [α, β]
    rw [Real.div_rpow hr.le hR.le]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le a) (Real.rpow_pos_of_pos hR a)
      (Real.rpow_le_rpow_of_exponent_le h1R.le (ha1.trans hb))
  let c : ℝ := Real.log α / Real.log β
  have hβc : β ^ c = α := by
    rw [Real.rpow_def_of_pos hβ_pos, mul_div_cancel₀ _ hlogβ_neg.ne, Real.exp_log hα_pos]
  have hac : a ≤ c := by
    rw [le_div_iff_of_neg hlogβ_neg, ← Real.log_rpow hβ_pos]
    exact Real.log_le_log hα_pos hα_le_βa
  have hc1 : c ≤ 1 :=
    ((div_lt_one_of_neg hlogβ_neg).mpr (Real.log_lt_log hβ_pos hβ_lt_α)).le
  have hc0 : 0 < c := ha0.trans_le hac
  have hRb_eq : ‖y‖ ^ b = ‖x‖ ^ a * (‖y‖ / ‖x‖) ^ c := by
    rw [show ‖y‖ / ‖x‖ = β⁻¹ from (inv_div ‖x‖ ‖y‖).symm, Real.inv_rpow hβ_pos.le, hβc]
    dsimp only [α]
    field_simp [(Real.rpow_pos_of_pos hr a).ne', (Real.rpow_pos_of_pos hR b).ne']
  have h1z : 1 ≤ ‖radialRayPoint x y‖ := h1R.le.trans (norm_right_le_norm_radialRayPoint hx)
  have hz_pos : 0 < ‖x‖ + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  have hzb_ge : ‖x‖ ^ a * ((‖x‖ + ‖x - y‖) / ‖x‖) ^ c ≤ (‖x‖ + ‖x - y‖) ^ b := by
    have hzR_ge : 1 ≤ (‖x‖ + ‖x - y‖) / ‖y‖ := by
      rw [one_le_div hR, ← norm_radialRayPoint hx]
      exact norm_right_le_norm_radialRayPoint hx
    have step1 := Real.rpow_le_rpow_of_exponent_le hzR_ge (hc1.trans hb)
    have lhs_eq : ‖y‖ ^ b * ((‖x‖ + ‖x - y‖) / ‖y‖) ^ c =
        ‖x‖ ^ a * ((‖x‖ + ‖x - y‖) / ‖x‖) ^ c := by
      rw [hRb_eq, Real.div_rpow hR.le hr.le, Real.div_rpow hz_pos.le hR.le,
        Real.div_rpow hz_pos.le hr.le]
      field_simp [(Real.rpow_pos_of_pos hr c).ne', (Real.rpow_pos_of_pos hR c).ne']
    have rhs_eq : ‖y‖ ^ b * ((‖x‖ + ‖x - y‖) / ‖y‖) ^ b = (‖x‖ + ‖x - y‖) ^ b := by
      rw [Real.div_rpow hz_pos.le hR.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hR b).ne']
    exact lhs_eq.symm.trans_le
      ((mul_le_mul_of_nonneg_left step1 (Real.rpow_nonneg hR.le b)).trans_eq rhs_eq)
  let scale : ℝ := ‖x‖ ^ (a - c)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hr _
  have hscale_mul : scale * ‖x‖ ^ c = ‖x‖ ^ a := by rw [← Real.rpow_add hr, sub_add_cancel]
  have hden_c_pos : 0 < (‖x‖ + ‖x - y‖) ^ c - ‖x‖ ^ c := by
    rw [← norm_radialRayPoint hx]
    exact sub_pos.mpr (Real.rpow_lt_rpow hr.le (norm_left_lt_norm_radialRayPoint hx hxy) hc0)
  have hden_sc : scale * ((‖x‖ + ‖x - y‖) ^ c - ‖x‖ ^ c) ≤ (‖x‖ + ‖x - y‖) ^ b - ‖x‖ ^ a := by
    have hterm : scale * (‖x‖ + ‖x - y‖) ^ c = ‖x‖ ^ a * ((‖x‖ + ‖x - y‖) / ‖x‖) ^ c := by
      rw [Real.div_rpow hz_pos.le hr.le, ← hscale_mul]
      field_simp [(Real.rpow_pos_of_pos hr c).ne']
    linarith [show scale * ((‖x‖ + ‖x - y‖) ^ c - ‖x‖ ^ c) =
      scale * (‖x‖ + ‖x - y‖) ^ c - scale * ‖x‖ ^ c by ring]
  have hnum_sc : ‖‖x‖ ^ (a - 1) • x - ‖y‖ ^ (b - 1) • y‖ =
      scale * ‖(scale⁻¹ * ‖x‖ ^ (a - 1)) • x - (scale⁻¹ * ‖y‖ ^ (b - 1)) • y‖ := by
    have hvec : scale • ((scale⁻¹ * ‖x‖ ^ (a - 1)) • x - (scale⁻¹ * ‖y‖ ^ (b - 1)) • y) =
        ‖x‖ ^ (a - 1) • x - ‖y‖ ^ (b - 1) • y := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel_left₀ hscale_pos.ne',
        mul_inv_cancel_left₀ hscale_pos.ne']
    rw [← hvec, norm_smul, Real.norm_of_nonneg hscale_pos.le]
  have hquot_le_c : radialDistQuotient a b x y ≤ 2 / ((3 : ℝ) ^ c - 1) := by
    rw [radialDistQuotient_def, norm_radialTwoExp_sub_radialRayPoint ha0 hb0 hx hxy,
      norm_radialTwoExp_of_one_le_norm a b h1z, norm_radialRayPoint hx,
      norm_radialTwoExp_of_norm_lt_one ha0 hr1, radialTwoExp_of_norm_lt_one hr1,
      radialTwoExp_of_one_le_norm h1R.le]
    refine (div_le_div_of_nonneg_left (norm_nonneg _)
      (mul_pos hscale_pos hden_c_pos) hden_sc).trans ?_
    rw [hnum_sc, mul_div_mul_left _ _ hscale_pos.ne']
    refine radialDistQuotient_ratio_core hc0 hc1 hx hxy hnorm ?_ ?_
    · have h1 : ‖x‖ ^ (a - 1) * ‖x‖ = ‖x‖ ^ a := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      rw [mul_assoc, h1, ← hscale_mul, inv_mul_cancel_left₀ hscale_pos.ne']
    · have h2 : ‖y‖ ^ (b - 1) * ‖y‖ = ‖y‖ ^ b := by rw [← Real.rpow_add_one hR.ne', sub_add_cancel]
      rw [mul_assoc, h2, hRb_eq, ← hscale_mul, mul_assoc, inv_mul_cancel_left₀ hscale_pos.ne']
  have h3_mono : (3 : ℝ) ^ a - 1 ≤ (3 : ℝ) ^ c - 1 :=
    sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hac) 1
  exact hquot_le_c.trans (div_le_div_of_nonneg_left (by norm_num)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha0)) h3_mono)

/-- Sharp pointwise upper bound for the two-exponent radial distance comparison quotient: for
$0 < a \le 1 \le b$ and $x, y \in E \setminus \{0\}$ with $x \ne y$ and $\|x\| \le \|y\|$,
`radialDistQuotient` $a\;b\;x\;y \le 2 / (3^a - 1)$. -/
theorem radialDistQuotient_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (hnorm : ‖x‖ ≤ ‖y‖) :
    radialDistQuotient a b x y ≤ 2 / (3 ^ a - 1) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hR : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases le_or_gt 1 ‖x‖ with h1r | hr1
  · have h1R : 1 ≤ ‖y‖ := h1r.trans hnorm
    have hcx_norm : ‖radialTwoExp a b x‖ = ‖x‖ ^ (b - 1) * ‖x‖ := by
      rw [norm_radialTwoExp_of_one_le_norm a b h1r, ← Real.rpow_add_one hr.ne', sub_add_cancel]
    exact (radialDistQuotient_le_one_of_scalar_le ha0 hb hx hxy h1R
      (radialTwoExp_of_one_le_norm h1r) hcx_norm
      (Real.rpow_le_rpow hr.le hnorm (sub_nonneg.mpr hb))).trans
      (one_le_two_div_three_rpow_sub_one ha0 ha1)
  · rcases le_or_gt ‖y‖ 1 with hR1 | h1R
    · have hden_eq := norm_radialTwoExp_sub_radialRayPoint ha0 hb0 hx hxy
      have hz_ge : (‖x‖ + ‖x - y‖) ^ a ≤ ‖radialTwoExp a b (radialRayPoint x y)‖ := by
        rcases le_or_gt ‖radialRayPoint x y‖ 1 with hz1 | hz1
        · rw [norm_radialTwoExp_of_norm_le_one ha0 hz1, norm_radialRayPoint hx]
        · rw [norm_radialTwoExp_of_one_le_norm a b hz1.le, ← norm_radialRayPoint hx]
          exact Real.rpow_le_rpow_of_exponent_le hz1.le (ha1.trans hb)
      have hden_lower : 0 < (‖x‖ + ‖x - y‖) ^ a - ‖x‖ ^ a := by
        rw [← norm_radialRayPoint hx]
        exact sub_pos.mpr (Real.rpow_lt_rpow hr.le (norm_left_lt_norm_radialRayPoint hx hxy) ha0)
      have hquot_le : radialDistQuotient a b x y ≤
          ‖‖x‖ ^ (a - 1) • x - ‖y‖ ^ (a - 1) • y‖ / ((‖x‖ + ‖x - y‖) ^ a - ‖x‖ ^ a) := by
        rw [radialDistQuotient_def, hden_eq, norm_radialTwoExp_of_norm_lt_one ha0 hr1,
          radialTwoExp_of_norm_lt_one hr1, radialTwoExp_of_norm_le_one hR1]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hden_lower (by linarith)
      refine hquot_le.trans (radialDistQuotient_ratio_core ha0 ha1 hx hxy hnorm ?_ ?_)
      · rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      · rw [← Real.rpow_add_one hR.ne', sub_add_cancel, Real.div_rpow hR.le hr.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr a).ne']
    · rcases le_or_gt (‖x‖ ^ (a - 1)) (‖y‖ ^ (b - 1)) with hscalar | hscalar
      · have hcx_norm : ‖radialTwoExp a b x‖ = ‖x‖ ^ (a - 1) * ‖x‖ := by
          rw [norm_radialTwoExp_of_norm_lt_one ha0 hr1, ← Real.rpow_add_one hr.ne', sub_add_cancel]
        exact (radialDistQuotient_le_one_of_scalar_le ha0 hb hx hxy h1R.le
          (radialTwoExp_of_norm_lt_one hr1) hcx_norm hscalar).trans
          (one_le_two_div_three_rpow_sub_one ha0 ha1)
      · exact radialDistQuotient_le_of_cross_unit ha0 ha1 hb hx hy hxy hnorm hr1 h1R hscalar

/-- Attainment of the upper bound $2 / (3^a - 1)$ at antipodal pairs $(x, -x)$ with $x \ne 0$ and
$3 \|x\| \le 1$: for all $a > 0$ and $b \in \mathbb{R}$,
`radialDistQuotient` $a\;b\;x\;(-x) = 2 / (3^a - 1)$. -/
theorem radialDistQuotient_neg_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha0 : 0 < a) {x : E} (hx : x ≠ 0) (hx3 : 3 * ‖x‖ ≤ 1) :
    radialDistQuotient a b x (-x) = 2 / (3 ^ a - 1) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have hsub : ‖x - -x‖ = 2 * ‖x‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat]
  have hz_eq : radialRayPoint x (-x) = (3 : ℝ) • x := by
    rw [radialRayPoint_def, hsub, show ‖x‖ + 2 * ‖x‖ = 3 * ‖x‖ by ring,
      mul_div_cancel_right₀ _ hx0.ne']
  have hz_norm : ‖(3 : ℝ) • x‖ = 3 * ‖x‖ := by rw [norm_smul, Real.norm_ofNat]
  have hz1 : ‖(3 : ℝ) • x‖ ≤ 1 := hz_norm.trans_le hx3
  have hnum : ‖radialTwoExp a b x - radialTwoExp a b (-x)‖ = 2 * ‖x‖ ^ a := by
    rw [radialTwoExp_neg, sub_neg_eq_add, ← two_smul ℝ _, norm_smul, Real.norm_ofNat,
      norm_radialTwoExp_of_norm_le_one ha0 hx1]
  have hden : ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x (-x))‖ =
      ((3 : ℝ) ^ a - 1) * ‖x‖ ^ a := by
    rw [hz_eq, radialTwoExp_of_norm_le_one hx1, radialTwoExp_of_norm_le_one hz1, hz_norm,
      Real.mul_rpow (by norm_num) hx0.le, smul_smul]
    have h3 : (3 : ℝ) ^ (a - 1) * 3 = (3 : ℝ) ^ a := by
      rw [← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
    have hvec : ‖x‖ ^ (a - 1) • x - ((3 : ℝ) ^ (a - 1) * ‖x‖ ^ (a - 1) * 3) • x =
        (1 - (3 : ℝ) ^ a) • (‖x‖ ^ (a - 1) • x) := by
      rw [smul_smul, ← sub_smul]
      congr 1
      linear_combination -‖x‖ ^ (a - 1) * h3
    have hnorm_ax : ‖‖x‖ ^ (a - 1) • x‖ = ‖x‖ ^ a := by
      rw [← radialTwoExp_of_norm_le_one hx1 (a := a) (b := b),
        norm_radialTwoExp_of_norm_le_one ha0 hx1]
    rw [hvec, norm_smul, hnorm_ax, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha0))]
  rw [radialDistQuotient_def, hnum, hden,
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx0 a).ne']

/-- On any nontrivial real normed space, the admissible quotient set defining
`radialDistSup` is nonempty and contains $2 / (3^a - 1)$ whenever $a > 0$. -/
theorem mem_radialDistQuotient_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {a : ℝ} (ha0 : 0 < a) (b : ℝ) :
    2 / (3 ^ a - 1) ∈
      {q : ℝ | ∃ x y : E, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧ q = radialDistQuotient a b x y} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := (3 * ‖v‖)⁻¹ • v
  have hx_norm : ‖x‖ = 1 / 3 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    field_simp
  have hx_ne : x ≠ 0 := by rw [← norm_ne_zero_iff, hx_norm]; norm_num
  have hx_ne_neg : x ≠ -x := by
    intro h
    have h0 : ‖x - -x‖ = 0 := by rw [← h, sub_self, norm_zero]
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat, hx_norm] at h0
    norm_num at h0
  exact ⟨x, -x, hx_ne, neg_ne_zero.mpr hx_ne, hx_ne_neg, by rw [norm_neg],
    (radialDistQuotient_neg_self ha0 hx_ne (by linarith)).symm⟩

/-- Non-vacuity of the supremum domain in `radialDistSup` on any nontrivial real normed
space. -/
theorem radialDistQuotient_set_nonempty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (a b : ℝ) :
    {q : ℝ | ∃ x y : E, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧
      q = radialDistQuotient a b x y}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hx_ne_neg : v ≠ -v := by
    intro h
    have h0 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel v
    exact hv ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
  exact ⟨radialDistQuotient a b v (-v), v, -v, hv, neg_ne_zero.mpr hv, hx_ne_neg,
    by rw [norm_neg], rfl⟩

/-- Boundedness above of the supremum domain in `radialDistSup` on any real inner
product space when $0 < a \le 1 \le b$. -/
theorem radialDistQuotient_set_bddAbove (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    BddAbove {q : ℝ | ∃ x y : E, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧
      q = radialDistQuotient a b x y} := by
  refine ⟨2 / (3 ^ a - 1), ?_⟩
  rintro q ⟨x, y, hx, hy, hxy, hnorm, rfl⟩
  exact radialDistQuotient_le ha0 ha1 hb hx hy hxy hnorm

/-- On any nontrivial real inner product space, the extremal radial distortion constant for
$0 < a \le 1 \le b$ is $C(a, b) = 2 / (3^a - 1)$. -/
theorem radialDistSup_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    radialDistSup E a b = 2 / (3 ^ a - 1) := by
  rw [radialDistSup_def]
  refine IsGreatest.csSup_eq ⟨mem_radialDistQuotient_set ha0 b, ?_⟩
  rintro q ⟨x, y, hx, hy, hxy, hnorm, rfl⟩
  exact radialDistQuotient_le ha0 ha1 hb hx hy hxy hnorm

/-- As $a \to 1$ within $(0, 1]$, the extremal radial distortion constant $C(a, b)$ tends to $1$
for every $b \ge 1$ on a nontrivial real inner product space. -/
theorem tendsto_radialDistSup_nhdsLE_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {b : ℝ} (hb : 1 ≤ b) :
    Tendsto (fun a ↦ radialDistSup E a b) (𝓝[Set.Ioc 0 1] 1) (𝓝 1) := by
  have hcont : Tendsto (fun a : ℝ ↦ 2 / ((3 : ℝ) ^ a - 1)) (𝓝 1) (𝓝 1) := by
    have hden : ContinuousAt (fun a : ℝ ↦ (3 : ℝ) ^ a - 1) 1 :=
      (Real.continuous_const_rpow (by norm_num)).continuousAt.sub continuousAt_const
    have hc : ContinuousAt (fun a : ℝ ↦ 2 / ((3 : ℝ) ^ a - 1)) 1 :=
      continuousAt_const.div hden (by norm_num)
    have hval : (2 : ℝ) / ((3 : ℝ) ^ (1 : ℝ) - 1) = 1 := by norm_num
    simpa only [hval] using hc.tendsto
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (radialDistSup_eq E ha.1 ha.2 hb).symm

/-- Left-hand limit $\lim_{a \to 1^-} C(a, b) = 1$ for $b \ge 1$ on a nontrivial real inner
product space. -/
theorem tendsto_radialDistSup_nhdsLT_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {b : ℝ} (hb : 1 ≤ b) :
    Tendsto (fun a ↦ radialDistSup E a b) (𝓝[<] 1) (𝓝 1) := by
  refine (tendsto_radialDistSup_nhdsLE_one E hb).mono_left ?_
  rw [nhdsWithin_le_iff]
  exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun a ha ↦ ⟨ha.1, ha.2.le⟩

/-- Specialization of `radialDistSup_eq` to finite-dimensional Euclidean space
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`, $n \ne 0$). -/
theorem radialDistSup_euclideanSpace (n : ℕ) [NeZero n] {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b) :
    radialDistSup (EuclideanSpace ℝ (Fin n)) a b = 2 / (3 ^ a - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact radialDistSup_eq (EuclideanSpace ℝ (Fin n)) ha0 ha1 hb

/-- Specialization of `tendsto_radialDistSup_nhdsLE_one` to $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`, $n \ne 0$). -/
theorem tendsto_radialDistSup_euclideanSpace_nhdsLE_one (n : ℕ) [NeZero n] {b : ℝ} (hb : 1 ≤ b) :
    Tendsto (fun a ↦ radialDistSup (EuclideanSpace ℝ (Fin n)) a b) (𝓝[Set.Ioc 0 1] 1) (𝓝 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact tendsto_radialDistSup_nhdsLE_one (EuclideanSpace ℝ (Fin n)) hb

end ExtremalQuotient

end Papers.arxiv_1008_4254
