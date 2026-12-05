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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Power Radial Maps and $p$-Angular Distance Inequalities

Nonlinear power radial map `Papers.«arxiv-1008.4254».radialPow` ($\phi_p(x) = \|x\|^{p - 1} x$)
and Maligranda's $p$-angular distance `Papers.«arxiv-1008.4254».pAngularDist`
($\alpha_p[x, y] = \|\phi_p(x) - \phi_p(y)\|$) on real seminormed, normed, and inner product
spaces, covering Section 1 (Eq. (1.1) and cited background Theorems 1.2–1.4) of Barkat A. Bhayo,
Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions*
(`arXiv:1008.4254v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».radialPow`: the power radial map $x \mapsto \|x\|^{p - 1} x$, together
  with norm evaluation, positive homogeneity, multiplicative composition, and punctured injectivity.
- `Papers.«arxiv-1008.4254».pAngularDist`: Maligranda's $p$-angular distance
  $\alpha_p[x, y] = \|\|x\|^{p - 1} x - \|y\|^{p - 1} y\|$.
- `Papers.«arxiv-1008.4254».PuncturedPAngular`,
  `Papers.«arxiv-1008.4254».puncturedPAngularMetricSpace`: type synonym for `{x : E // x ≠ 0}`
  carrying the $p$-angular pseudometric (all $p \in \mathbb{R}$) and metric ($p \ne 0$).
- `Papers.«arxiv-1008.4254».pAngularDist_zero_eq_two_mul_sin_half_angle`: chordal identity
  $\alpha_0[x, y] = 2 \sin(\theta(x, y) / 2)$ in real inner product spaces.
- `Papers.«arxiv-1008.4254».pAngularDist_le_dragomir_of_one_le`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_dragomir_of_one_lt`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_dragomir_of_mem_Icc`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_dragomir_of_neg`: Dragomir's refinements across
  $p \ge 1$, $p \in [0, 1]$, and $p < 0$ (Theorem 1.3).
- `Papers.«arxiv-1008.4254».pAngularDist_le_maligranda_of_neg`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_maligranda_of_mem_Icc`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_maligranda_of_one_le`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_maligranda_of_one_lt`: Maligranda's $p$-angular
  distance bounds (Theorem 1.2).
- `Papers.«arxiv-1008.4254».pAngularDist_le_bystrom`,
  `Papers.«arxiv-1008.4254».pAngularDist_eq_bystrom_of_eq_neg`,
  `Papers.«arxiv-1008.4254».not_forall_pAngularDist_le_bystrom_two`: Byström's sharp
  $(0, 1)$-Hölder inequality on real inner product spaces, antipodal attainment, and failure at
  $p = 2$ on $\mathbb{R}$ (Theorem 1.4).

## Source correspondence

Read against Section 1 of `main.tex` (`arXiv:1008.4254v1`):
- Eq. (1.1) (lines 95–102): `radialPow`, `pAngularDist`, `PuncturedPAngular`,
  `puncturedPAngularMetricSpace`, `pAngularDist_zero_eq_two_mul_sin_half_angle`.
- Theorem 1.2 (lines 105–120): `pAngularDist_le_maligranda_of_neg`,
  `pAngularDist_le_maligranda_of_mem_Icc`, `pAngularDist_le_maligranda_of_one_le`,
  `pAngularDist_le_maligranda_of_one_lt`.
- Theorem 1.3 (lines 122–146): `pAngularDist_le_dragomir_of_one_le`,
  `pAngularDist_le_dragomir_of_one_lt`, `pAngularDist_le_dragomir_of_mem_Icc`,
  `pAngularDist_le_dragomir_of_neg`.
- Theorem 1.4 (lines 148–153): `pAngularDist_le_bystrom`, `pAngularDist_eq_bystrom_of_eq_neg`,
  `not_forall_pAngularDist_le_bystrom_two`.
-/

public section

noncomputable section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1008_4254

/-! ### Section 1: Power radial map `radialPow` -/

section RadialPowDef

variable {E : Type*} [Norm E] [SMul ℝ E]

/-- The power radial map $\phi_p(x) = \|x\|^{p - 1} x$ on a space equipped with a norm and real
scalar multiplication. -/
@[expose]
def radialPow (p : ℝ) (x : E) : E :=
  ‖x‖ ^ (p - 1) • x

/-- Defining formula for `Papers.«arxiv-1008.4254».radialPow`. -/
theorem radialPow_def (p : ℝ) (x : E) : radialPow p x = ‖x‖ ^ (p - 1) • x :=
  rfl

end RadialPowDef

section RadialPowSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The power radial map sends `0` to `0` for every real exponent `p`. -/
@[simp, grind =]
theorem radialPow_zero (p : ℝ) : radialPow p (0 : E) = 0 := by
  simp only [radialPow, smul_zero]

/-- At exponent `p = 1`, `radialPow 1` is the identity map. -/
@[simp, grind =]
theorem radialPow_one (x : E) : radialPow 1 x = x := by
  simp only [radialPow, sub_self, rpow_zero, one_smul]

/-- Oddness of the power radial map: `radialPow p (-x) = -radialPow p x`. -/
@[simp, grind =]
theorem radialPow_neg (p : ℝ) (x : E) : radialPow p (-x) = -radialPow p x := by
  simp only [radialPow, norm_neg, smul_neg]

end RadialPowSeminormed

section RadialPowNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every $p \in \mathbb{R}$ and every nonzero $x \in E$, `‖radialPow p x‖ = ‖x‖ ^ p`. -/
theorem norm_radialPow_of_ne_zero (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖radialPow p x‖ = ‖x‖ ^ p := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialPow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx_pos.le _),
    ← rpow_add_one hx_pos.ne', sub_add_cancel]

/-- For $p > 0$ and every $x \in E$, `‖radialPow p x‖ = ‖x‖ ^ p`. -/
theorem norm_radialPow_of_pos {p : ℝ} (hp : 0 < p) (x : E) :
    ‖radialPow p x‖ = ‖x‖ ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialPow_zero, norm_zero, zero_rpow hp.ne']
  · exact norm_radialPow_of_ne_zero p hx

/-- On a normed space, `radialPow p x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem radialPow_eq_zero_iff (p : ℝ) (x : E) : radialPow p x = 0 ↔ x = 0 := by
  rw [radialPow, smul_eq_zero]
  refine ⟨fun h ↦ ?_, Or.inr⟩
  rcases h with hpow | hx0
  · by_contra hx
    exact (rpow_pos_of_pos (norm_pos_iff.mpr hx) (p - 1)).ne' hpow
  · exact hx0

/-- Positive homogeneity of degree $p$: for $c > 0$,
`radialPow p (c • x) = c ^ p • radialPow p x`. -/
theorem radialPow_smul_of_pos (p : ℝ) {c : ℝ} (hc : 0 < c) (x : E) :
    radialPow p (c • x) = c ^ p • radialPow p x := by
  rw [radialPow, radialPow, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_rpow hc.le (norm_nonneg x), smul_smul, smul_smul]
  congr 1
  rw [mul_right_comm, ← rpow_add_one hc.ne', sub_add_cancel]

/-- Multiplicative composition law for `radialPow` on nonzero vectors:
`radialPow a (radialPow b x) = radialPow (a * b) x`. -/
theorem radialPow_comp_radialPow_of_ne_zero (a b : ℝ) {x : E} (hx : x ≠ 0) :
    radialPow a (radialPow b x) = radialPow (a * b) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialPow, norm_radialPow_of_ne_zero b hx, radialPow, radialPow, smul_smul,
    ← rpow_mul hx_pos.le, ← rpow_add hx_pos]
  congr 2
  ring

/-- Multiplicative composition law for `radialPow` on all vectors when $a > 0$ and $b > 0$. -/
theorem radialPow_comp_radialPow_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialPow a (radialPow b x) = radialPow (a * b) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : radialPow a (radialPow b (0 : E)) = 0 := by
      rw [← norm_eq_zero, norm_radialPow_of_pos ha, norm_radialPow_of_pos hb, norm_zero,
        zero_rpow hb.ne', zero_rpow ha.ne']
    have h2 : radialPow (a * b) (0 : E) = 0 := by
      rw [← norm_eq_zero, norm_radialPow_of_pos (mul_pos ha hb), norm_zero,
        zero_rpow (mul_pos ha hb).ne']
    exact h1.trans h2.symm
  · exact radialPow_comp_radialPow_of_ne_zero a b hx

/-- For $p \ne 0$, `radialPow p` is injective on the punctured space `{0}ᶜ`. -/
theorem radialPow_injOn_compl_zero {p : ℝ} (hp : p ≠ 0) :
    Set.InjOn (radialPow p : E → E) ({0}ᶜ) := by
  intro x hx y hy hxy
  have h := congrArg (radialPow p⁻¹) hxy
  rw [radialPow_comp_radialPow_of_ne_zero p⁻¹ p hx,
    radialPow_comp_radialPow_of_ne_zero p⁻¹ p hy, inv_mul_cancel₀ hp, radialPow_one,
    radialPow_one] at h
  exact h

end RadialPowNormed

/-! ### Section 2: $p$-angular distance, punctured metric space, and angle formula -/

section PAngularDistSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Maligranda's $p$-angular distance $\alpha_p[x, y] = \|\|x\|^{p - 1} x - \|y\|^{p - 1} y\|$. -/
@[expose]
def pAngularDist (p : ℝ) (x y : E) : ℝ :=
  ‖radialPow p x - radialPow p y‖

/-- Defining formula for `Papers.«arxiv-1008.4254».pAngularDist`. -/
theorem pAngularDist_def (p : ℝ) (x y : E) :
    pAngularDist p x y = ‖radialPow p x - radialPow p y‖ :=
  rfl

/-- Reflexivity of the $p$-angular distance: `pAngularDist p x x = 0`. -/
@[simp, grind =]
theorem pAngularDist_self (p : ℝ) (x : E) : pAngularDist p x x = 0 := by
  simp only [pAngularDist, sub_self, norm_zero]

/-- Symmetry of the $p$-angular distance: `pAngularDist p x y = pAngularDist p y x`. -/
theorem pAngularDist_comm (p : ℝ) (x y : E) : pAngularDist p x y = pAngularDist p y x :=
  norm_sub_rev (radialPow p x) (radialPow p y)

/-- Nonnegativity of the $p$-angular distance. -/
theorem pAngularDist_nonneg (p : ℝ) (x y : E) : 0 ≤ pAngularDist p x y :=
  norm_nonneg _

/-- Triangle inequality for the $p$-angular distance. -/
theorem pAngularDist_triangle (p : ℝ) (x y z : E) :
    pAngularDist p x z ≤ pAngularDist p x y + pAngularDist p y z :=
  norm_sub_le_norm_sub_add_norm_sub (radialPow p x) (radialPow p y) (radialPow p z)

/-- Simultaneous negation invariance of the $p$-angular distance. -/
@[simp, grind =]
theorem pAngularDist_neg_neg (p : ℝ) (x y : E) :
    pAngularDist p (-x) (-y) = pAngularDist p x y := by
  simp only [pAngularDist, radialPow_neg, neg_sub_neg]
  exact norm_sub_rev _ _

/-- At $p = 1$, the $p$-angular distance coincides with the norm distance `‖x - y‖`. -/
@[simp, grind =]
theorem pAngularDist_one (x y : E) : pAngularDist 1 x y = ‖x - y‖ := by
  simp only [pAngularDist, radialPow_one]

end PAngularDistSeminormed

section PAngularDistNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $p \ne 0$ and nonzero vectors $x, y \in E$, `pAngularDist p x y = 0` holds if and only if
`x = y`. -/
theorem pAngularDist_eq_zero_iff_of_ne_zero {p : ℝ} (hp : p ≠ 0) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) : pAngularDist p x y = 0 ↔ x = y := by
  rw [pAngularDist, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ radialPow_injOn_compl_zero hp hx hy h, congrArg (radialPow p)⟩

end PAngularDistNormed

/-- Type synonym for the punctured space `{x : E // x ≠ 0}` equipped with Maligranda's
$p$-angular distance `pAngularDist p`. -/
@[expose]
def PuncturedPAngular (_p : ℝ) (E : Type*) [Zero E] : Type _ :=
  {x : E // x ≠ 0}

namespace PuncturedPAngular

section Equiv

variable {p : ℝ} {E : Type*} [Zero E]

/-- Canonical equivalence from `{x : E // x ≠ 0}` to `PuncturedPAngular p E`. -/
@[expose]
def ofSubtype : {x : E // x ≠ 0} ≃ PuncturedPAngular p E :=
  ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence from `PuncturedPAngular p E` to `{x : E // x ≠ 0}`. -/
@[expose]
def toSubtype : PuncturedPAngular p E ≃ {x : E // x ≠ 0} :=
  ofSubtype.symm

/-- `ofSubtype.symm` is `toSubtype`. -/
@[simp]
theorem ofSubtype_symm_eq : (@ofSubtype p E _).symm = toSubtype :=
  rfl

/-- `toSubtype.symm` is `ofSubtype`. -/
@[simp]
theorem toSubtype_symm_eq : (@toSubtype p E _).symm = ofSubtype :=
  rfl

/-- Left inverse identity `toSubtype (ofSubtype x) = x`. -/
@[simp, grind =]
theorem toSubtype_ofSubtype (x : {x : E // x ≠ 0}) :
    toSubtype (ofSubtype (p := p) x) = x :=
  rfl

/-- Right inverse identity `ofSubtype (toSubtype x) = x`. -/
@[simp, grind =]
theorem ofSubtype_toSubtype (x : PuncturedPAngular p E) :
    ofSubtype (toSubtype x) = x :=
  rfl

/-- Extensionality on `PuncturedPAngular p E` via underlying vectors in `E`. -/
@[ext]
theorem ext {x y : PuncturedPAngular p E} (h : (toSubtype x).1 = (toSubtype y).1) : x = y :=
  Subtype.ext h

end Equiv

section PseudoMetric

variable {p : ℝ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical pseudometric space structure on `PuncturedPAngular p E` for arbitrary
$p \in \mathbb{R}$, with distance `dist x y = pAngularDist p x.1 y.1`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (PuncturedPAngular p E) where
  dist x y := pAngularDist p (toSubtype x).1 (toSubtype y).1
  dist_self _ := pAngularDist_self p _
  dist_comm _ _ := pAngularDist_comm p _ _
  dist_triangle _ _ _ := pAngularDist_triangle p _ _ _
  edist x y := ENNReal.ofReal (pAngularDist p (toSubtype x).1 (toSubtype y).1)
  edist_dist _ _ := rfl

/-- Evaluation of `dist` on `PuncturedPAngular p E` in terms of `pAngularDist`. -/
@[simp, grind =]
theorem dist_eq (x y : PuncturedPAngular p E) :
    dist x y = pAngularDist p (toSubtype x).1 (toSubtype y).1 :=
  rfl

end PseudoMetric

end PuncturedPAngular

/-- Metric space structure on `PuncturedPAngular p E` when $E$ is normed and $p \ne 0$, with
`dist x y = pAngularDist p x.1 y.1`. -/
@[expose, instance_reducible]
def puncturedPAngularMetricSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : p ≠ 0) : MetricSpace (PuncturedPAngular p E) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero {x y} h :=
    PuncturedPAngular.ext <|
      (pAngularDist_eq_zero_iff_of_ne_zero hp (PuncturedPAngular.toSubtype x).2
        (PuncturedPAngular.toSubtype y).2).mp h

section AngleZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chordal angle identity for Clarkson's angular distance ($p = 0$) in a real inner product space:
for nonzero $x, y \in E$,
`pAngularDist 0 x y = 2 * Real.sin (InnerProductGeometry.angle x y / 2)`. -/
theorem pAngularDist_zero_eq_two_mul_sin_half_angle {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist 0 x y = 2 * Real.sin (InnerProductGeometry.angle x y / 2) := by
  set θ := InnerProductGeometry.angle x y
  have hθ_nonneg : 0 ≤ θ / 2 := div_nonneg (InnerProductGeometry.angle_nonneg x y) zero_le_two
  have hθ_le_pi : θ / 2 ≤ π := by
    linarith [InnerProductGeometry.angle_le_pi x y, Real.pi_nonneg]
  have hrhs_nonneg : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le_pi)
  have hu_norm : ‖radialPow 0 x‖ = 1 := by
    rw [norm_radialPow_of_ne_zero 0 hx, rpow_zero]
  have hv_norm : ‖radialPow 0 y‖ = 1 := by
    rw [norm_radialPow_of_ne_zero 0 hy, rpow_zero]
  have huv_inner : ⟪radialPow 0 x, radialPow 0 y⟫ = Real.cos θ := by
    rw [radialPow, radialPow, zero_sub, rpow_neg_one, rpow_neg_one, real_inner_smul_left,
      real_inner_smul_right, inv_mul_eq_div, inv_mul_eq_div, div_div, mul_comm ‖y‖ ‖x‖,
      ← InnerProductGeometry.cos_angle x y]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  have hsq : pAngularDist 0 x y ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [pAngularDist, norm_sub_sq_real, hu_norm, hv_norm, huv_inner, hcos]
    ring
  exact (sq_eq_sq₀ (pAngularDist_nonneg 0 x y) hrhs_nonneg).mp hsq

end AngleZero

/-! ### Section 3: Dragomir's refinements (Theorem 1.3) -/

section Dragomir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental triangle-inequality decomposition of `pAngularDist p x y`:
`pAngularDist p x y ≤ ‖x - y‖ * ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * ‖x‖`. -/
private lemma pAngularDist_le_add_abs_sub (p : ℝ) (x y : E) :
    pAngularDist p x y ≤
      ‖x - y‖ * ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * ‖x‖ := by
  have hdecomp : radialPow p x - radialPow p y =
      ‖y‖ ^ (p - 1) • (x - y) + (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) • x := by
    rw [radialPow, radialPow]
    module
  rw [pAngularDist, hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (norm_nonneg y) _), mul_comm (‖y‖ ^ (p - 1)) ‖x - y‖]

/-- Sharp ordered intermediate estimate for $p \le 1$ and $0 < \|x\| \le \|y\|$:
$\alpha_p[x, y] \le \|x - y\| / \|y\|^{1 - p} + (\|y\|^{1 - p} - \|x\|^{1 - p})
(\|x\|^p / \|y\|^{1 - p})$. -/
private lemma pAngularDist_le_ordered_of_le_one {p : ℝ} (hp : p ≤ 1) {x y : E}
    (hx : x ≠ 0) (hle : ‖x‖ ≤ ‖y‖) :
    pAngularDist p x y ≤
      ‖x - y‖ / ‖y‖ ^ (1 - p) +
        (‖y‖ ^ (1 - p) - ‖x‖ ^ (1 - p)) * (‖x‖ ^ p / ‖y‖ ^ (1 - p)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := hx_pos.trans_le hle
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hx1p_pos : 0 < ‖x‖ ^ (1 - p) := rpow_pos_of_pos hx_pos _
  have hy1p_pos : 0 < ‖y‖ ^ (1 - p) := rpow_pos_of_pos hy_pos _
  have hrpow_le : ‖x‖ ^ (1 - p) ≤ ‖y‖ ^ (1 - p) := rpow_le_rpow hx_pos.le hle h1p
  have hx_neg : ‖x‖ ^ (p - 1) = (‖x‖ ^ (1 - p))⁻¹ := by
    rw [show p - 1 = -(1 - p) by ring, rpow_neg hx_pos.le]
  have hy_neg : ‖y‖ ^ (p - 1) = (‖y‖ ^ (1 - p))⁻¹ := by
    rw [show p - 1 = -(1 - p) by ring, rpow_neg hy_pos.le]
  refine (pAngularDist_le_add_abs_sub p x y).trans (le_of_eq ?_)
  have hsub : |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| =
      (‖y‖ ^ (1 - p) - ‖x‖ ^ (1 - p)) / (‖x‖ ^ (1 - p) * ‖y‖ ^ (1 - p)) := by
    rw [hx_neg, hy_neg, inv_sub_inv hx1p_pos.ne' hy1p_pos.ne',
      abs_div, abs_of_nonneg (sub_nonneg.mpr hrpow_le),
      abs_of_pos (mul_pos hx1p_pos hy1p_pos)]
  have hxp : ‖x‖ / ‖x‖ ^ (1 - p) = ‖x‖ ^ p := by
    calc
      ‖x‖ / ‖x‖ ^ (1 - p) = ‖x‖ ^ (1 : ℝ) / ‖x‖ ^ (1 - p) := by rw [rpow_one]
      _ = ‖x‖ ^ (1 - (1 - p)) := (rpow_sub hx_pos 1 (1 - p)).symm
      _ = ‖x‖ ^ p := by ring_nf
  rw [hsub, hy_neg, ← div_eq_mul_inv]
  calc
    ‖x - y‖ / ‖y‖ ^ (1 - p) +
        (‖y‖ ^ (1 - p) - ‖x‖ ^ (1 - p)) / (‖x‖ ^ (1 - p) * ‖y‖ ^ (1 - p)) * ‖x‖
      = ‖x - y‖ / ‖y‖ ^ (1 - p) +
          (‖y‖ ^ (1 - p) - ‖x‖ ^ (1 - p)) * ((‖x‖ / ‖x‖ ^ (1 - p)) / ‖y‖ ^ (1 - p)) := by
        ring
    _ = ‖x - y‖ / ‖y‖ ^ (1 - p) +
          (‖y‖ ^ (1 - p) - ‖x‖ ^ (1 - p)) * (‖x‖ ^ p / ‖y‖ ^ (1 - p)) := by
        rw [hxp]

/-- Dragomir's refinement for $p \ge 1$:
$\alpha_p[x, y] \le \|x - y\| (\max\{\|x\|, \|y\|\})^{p - 1}
+ |\|x\|^{p - 1} - \|y\|^{p - 1}| \min\{\|x\|, \|y\|\}$. -/
theorem pAngularDist_le_dragomir_of_one_le {p : ℝ} (hp : 1 ≤ p) (x y : E) :
    pAngularDist p x y ≤
      ‖x - y‖ * max ‖x‖ ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * min ‖x‖ ‖y‖ := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have haux : ∀ u v : E, ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤
        ‖u - v‖ * max ‖u‖ ‖v‖ ^ (p - 1) + |‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)| * min ‖u‖ ‖v‖ := by
    intro u v huv
    refine (pAngularDist_le_add_abs_sub p u v).trans ?_
    rw [min_eq_left huv]
    gcongr
    exact le_max_right ‖u‖ ‖v‖
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux x y hxy
  · rw [pAngularDist_comm, norm_sub_rev, max_comm, abs_sub_comm, min_comm]
    exact haux y x hyx

/-- Dragomir's refinement for $p > 1$:
$\alpha_p[x, y] \le \|x - y\| (\max\{\|x\|, \|y\|\})^{p - 1}
+ |\|x\|^{p - 1} - \|y\|^{p - 1}| \min\{\|x\|, \|y\|\}$. -/
theorem pAngularDist_le_dragomir_of_one_lt {p : ℝ} (hp : 1 < p) (x y : E) :
    pAngularDist p x y ≤
      ‖x - y‖ * max ‖x‖ ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * min ‖x‖ ‖y‖ :=
  pAngularDist_le_dragomir_of_one_le hp.le x y

/-- Dragomir's refinement for $p \in [0, 1]$ on nonzero vectors:
$\alpha_p[x, y] \le \|x - y\| / (\min\{\|x\|, \|y\|\})^{1 - p}
+ |\|x\|^{1 - p} - \|y\|^{1 - p}| \min\{\|x\|^p / \|y\|^{1 - p}, \|y\|^p / \|x\|^{1 - p}\}$. -/
theorem pAngularDist_le_dragomir_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤
      ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
        |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| *
          min (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p)) := by
  have hp0 : 0 ≤ p := hp.1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have haux : ∀ {u v : E}, u ≠ 0 → ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤
        ‖u - v‖ / min ‖u‖ ‖v‖ ^ (1 - p) +
          |‖u‖ ^ (1 - p) - ‖v‖ ^ (1 - p)| *
            min (‖u‖ ^ p / ‖v‖ ^ (1 - p)) (‖v‖ ^ p / ‖u‖ ^ (1 - p)) := by
    intro u v hu huv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hu_pos.trans_le huv
    have hrpow_le : ‖u‖ ^ (1 - p) ≤ ‖v‖ ^ (1 - p) := rpow_le_rpow hu_pos.le huv h1p
    have hmin_ratio : ‖u‖ ^ p / ‖v‖ ^ (1 - p) ≤ ‖v‖ ^ p / ‖u‖ ^ (1 - p) :=
      (div_le_div_of_nonneg_right (rpow_le_rpow hu_pos.le huv hp0)
        (rpow_nonneg hv_pos.le _)).trans
        (div_le_div_of_nonneg_left (rpow_nonneg hv_pos.le _)
          (rpow_pos_of_pos hu_pos _) hrpow_le)
    refine (pAngularDist_le_ordered_of_le_one hp.2 hu huv).trans ?_
    rw [min_eq_left huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrpow_le),
      min_eq_left hmin_ratio]
    gcongr
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux hx hxy
  · rw [pAngularDist_comm, norm_sub_rev, min_comm ‖x‖ ‖y‖, abs_sub_comm,
      min_comm (‖x‖ ^ p / _) _]
    exact haux hy hyx

/-- Dragomir's refinement for $p < 0$ on nonzero vectors:
$\alpha_p[x, y] \le \|x - y\| / (\min\{\|x\|, \|y\|\})^{1 - p}
+ |\|x\|^{1 - p} - \|y\|^{1 - p}| / \max\{\|x\|^{-p}\|y\|^{1 - p}, \|y\|^{-p}\|x\|^{1 - p}\}$. -/
theorem pAngularDist_le_dragomir_of_neg {p : ℝ} (hp : p < 0)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤
      ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
        |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| /
          max (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p)) := by
  have hp_le : p ≤ 1 := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have haux : ∀ {u v : E}, u ≠ 0 → ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤
        ‖u - v‖ / min ‖u‖ ‖v‖ ^ (1 - p) +
          |‖u‖ ^ (1 - p) - ‖v‖ ^ (1 - p)| /
            max (‖u‖ ^ (-p) * ‖v‖ ^ (1 - p)) (‖v‖ ^ (-p) * ‖u‖ ^ (1 - p)) := by
    intro u v hu huv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hu_pos.trans_le huv
    have hrpow_le : ‖u‖ ^ (1 - p) ≤ ‖v‖ ^ (1 - p) := rpow_le_rpow hu_pos.le huv h1p
    have hprod_u : ‖v‖ ^ (-p) * ‖u‖ ^ (1 - p) = (‖u‖ * ‖v‖) ^ (-p) * ‖u‖ := by
      rw [show (1 : ℝ) - p = -p + 1 by ring, rpow_add_one hu_pos.ne',
        mul_rpow hu_pos.le hv_pos.le]
      ring
    have hprod_v : ‖u‖ ^ (-p) * ‖v‖ ^ (1 - p) = (‖u‖ * ‖v‖) ^ (-p) * ‖v‖ := by
      rw [show (1 : ℝ) - p = -p + 1 by ring, rpow_add_one hv_pos.ne',
        mul_rpow hu_pos.le hv_pos.le]
      ring
    have hmax_prod : ‖v‖ ^ (-p) * ‖u‖ ^ (1 - p) ≤ ‖u‖ ^ (-p) * ‖v‖ ^ (1 - p) := by
      rw [hprod_u, hprod_v]
      exact mul_le_mul_of_nonneg_left huv (rpow_nonneg (mul_nonneg hu_pos.le hv_pos.le) _)
    have hratio_eq : ‖u‖ ^ p / ‖v‖ ^ (1 - p) = (‖u‖ ^ (-p) * ‖v‖ ^ (1 - p))⁻¹ := by
      have hup : ‖u‖ ^ p = (‖u‖ ^ (-p))⁻¹ := by
        conv_lhs => rw [show p = -(-p) by ring]
        exact rpow_neg hu_pos.le (-p)
      rw [hup, div_eq_mul_inv, mul_inv]
    refine (pAngularDist_le_ordered_of_le_one hp_le hu huv).trans ?_
    rw [min_eq_left huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrpow_le),
      max_eq_left hmax_prod, div_eq_mul_inv (‖v‖ ^ (1 - p) - _), hratio_eq]
    gcongr
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux hx hxy
  · rw [pAngularDist_comm, norm_sub_rev, min_comm ‖x‖ ‖y‖, abs_sub_comm, max_comm]
    exact haux hy hyx

end Dragomir

/-! ### Section 4: Maligranda's bounds (Theorem 1.2) -/

section Maligranda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Core weighted AM-GM power inequality: for $q > 1$ and $0 \le r \le R$,
$q R^{q - 1} r \le (q - 1) R^q + r^q$. -/
private lemma mul_rpow_sub_one_mul_le {q r R : ℝ} (hq : 1 < q) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    q * R ^ (q - 1) * r ≤ (q - 1) * R ^ q + r ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hw1 : 0 ≤ (q - 1) / q := div_nonneg (by linarith) hq_pos.le
  have hw2 : 0 ≤ 1 / q := div_nonneg zero_le_one hq_pos.le
  have hw_sum : (q - 1) / q + 1 / q = 1 := by
    rw [← add_div, sub_add_cancel, div_self hq_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (rpow_nonneg hR q) (rpow_nonneg hr q) hw_sum
  have h1 : (R ^ q) ^ ((q - 1) / q) = R ^ (q - 1) := by
    rw [← rpow_mul hR, mul_div_cancel₀ _ hq_pos.ne']
  have h2 : (r ^ q) ^ (1 / q) = r := by
    rw [← rpow_mul hr, mul_one_div_cancel hq_pos.ne', rpow_one]
  rw [h1, h2] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hq_pos.le
  have hrhs : q * ((q - 1) / q * R ^ q + 1 / q * r ^ q) = (q - 1) * R ^ q + r ^ q := by
    field_simp [hq_pos.ne']
  linarith

/-- Helper identity `x ^ (q - 1) * x = x ^ q` for $q > 0$ and $x \ge 0$. -/
private lemma rpow_sub_one_mul_self {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    x ^ (q - 1) * x = x ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [mul_zero, zero_rpow hq.ne']
  · rw [← rpow_add_one hx_pos.ne', sub_add_cancel]

/-- Maligranda's bound for $p < 0$ on nonzero vectors:
`pAngularDist p x y ≤ (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖)`. -/
theorem pAngularDist_le_maligranda_of_neg {p : ℝ} (hp : p < 0)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤
      (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖) := by
  have hp_le : p ≤ 1 := by linarith
  have hq : 1 < 1 - p := by linarith
  have haux : ∀ {u v : E}, u ≠ 0 → ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤
        (2 - p) * (‖u - v‖ * max (‖u‖ ^ p) (‖v‖ ^ p) / max ‖u‖ ‖v‖) := by
    intro u v hu huv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hu_pos.trans_le huv
    have hrpow_ge : ‖v‖ ^ p ≤ ‖u‖ ^ p := by
      have hneg_le : ‖u‖ ^ (-p) ≤ ‖v‖ ^ (-p) := rpow_le_rpow hu_pos.le huv (by linarith)
      rw [show p = -(-p) by ring, rpow_neg hv_pos.le, rpow_neg hu_pos.le]
      exact inv_anti₀ (rpow_pos_of_pos hu_pos _) hneg_le
    have hdiff_norm : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le v u
    have hstep1 : ‖u - v‖ / ‖v‖ ^ (1 - p) ≤ ‖u - v‖ * ‖u‖ ^ p / ‖v‖ := by
      have hv_rewrite : ‖u - v‖ / ‖v‖ ^ (1 - p) = ‖u - v‖ * ‖v‖ ^ p / ‖v‖ := by
        rw [show (1 : ℝ) - p = 1 - p by rfl, rpow_sub hv_pos, rpow_one, div_div_eq_mul_div]
      rw [hv_rewrite]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_ge (norm_nonneg _)) hv_pos.le
    have hamgm := mul_rpow_sub_one_mul_le hq hu_pos.le hv_pos.le
    have hA : ‖v‖ ^ ((1 - p) - 1) * ‖v‖ = ‖v‖ ^ (1 - p) :=
      rpow_sub_one_mul_self (zero_lt_one.trans hq) hv_pos.le
    have hmvt : ‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p) ≤ (1 - p) * ‖v‖ ^ (-p) * ‖u - v‖ := by
      have h1 : ‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p) ≤ (1 - p) * ‖v‖ ^ ((1 - p) - 1) * (‖v‖ - ‖u‖) := by
        have hlin : (1 - p) * ‖v‖ ^ ((1 - p) - 1) * (‖v‖ - ‖u‖) =
            (1 - p) * (‖v‖ ^ ((1 - p) - 1) * ‖v‖) - (1 - p) * ‖v‖ ^ ((1 - p) - 1) * ‖u‖ := by
          ring
        rw [hlin, hA]
        linarith [hamgm]
      rw [show (1 - p) - 1 = -p by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff_norm
        (mul_nonneg (by linarith) (rpow_nonneg hv_pos.le _)))
    have hstep2 : (‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p)) * (‖u‖ ^ p / ‖v‖ ^ (1 - p)) ≤
        (1 - p) * (‖u - v‖ * ‖u‖ ^ p / ‖v‖) := by
      have hnonneg : 0 ≤ ‖u‖ ^ p / ‖v‖ ^ (1 - p) :=
        div_nonneg (rpow_nonneg hu_pos.le _) (rpow_nonneg hv_pos.le _)
      refine (mul_le_mul_of_nonneg_right hmvt hnonneg).trans (le_of_eq ?_)
      have hv_split : ‖v‖ ^ (1 - p) = ‖v‖ ^ (-p) * ‖v‖ := by
        rw [show (1 : ℝ) - p = -p + 1 by ring, rpow_add_one hv_pos.ne']
      have hv_np_ne : ‖v‖ ^ (-p) ≠ 0 := (rpow_pos_of_pos hv_pos _).ne'
      rw [hv_split]
      field_simp [hv_np_ne, hv_pos.ne']
    rw [max_eq_left hrpow_ge, max_eq_right huv]
    have hmain := (pAngularDist_le_ordered_of_le_one hp_le hu huv).trans (add_le_add hstep1 hstep2)
    linarith
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux hx hxy
  · rw [pAngularDist_comm, norm_sub_rev, max_comm (‖x‖ ^ p) _, max_comm ‖x‖ ‖y‖]
    exact haux hy hyx

/-- Maligranda's bound for $p \in [0, 1]$ on nonzero vectors:
`pAngularDist p x y ≤ (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p))`. -/
theorem pAngularDist_le_maligranda_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤ (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p)) := by
  have hp0 : 0 ≤ p := hp.1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have haux : ∀ {u v : E}, u ≠ 0 → ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤ (2 - p) * (‖u - v‖ / max ‖u‖ ‖v‖ ^ (1 - p)) := by
    intro u v hu huv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hu_pos.trans_le huv
    have hamgm : ‖v‖ ^ (1 - p) * ‖u‖ ^ p ≤ (1 - p) * ‖v‖ + p * ‖u‖ :=
      Real.geom_mean_le_arith_mean2_weighted h1p hp0 hv_pos.le hu_pos.le (by ring)
    have hu_prod : ‖u‖ ^ (1 - p) * ‖u‖ ^ p = ‖u‖ := by
      rw [← rpow_add hu_pos, sub_add_cancel, rpow_one]
    have hdiff_norm : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le v u
    have hnum : (‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p)) * ‖u‖ ^ p ≤ (1 - p) * ‖u - v‖ := by
      have h1 : (‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p)) * ‖u‖ ^ p ≤ (1 - p) * (‖v‖ - ‖u‖) := by
        linarith [show (‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p)) * ‖u‖ ^ p =
          ‖v‖ ^ (1 - p) * ‖u‖ ^ p - ‖u‖ ^ (1 - p) * ‖u‖ ^ p by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff_norm h1p)
    have hstep2 : (‖v‖ ^ (1 - p) - ‖u‖ ^ (1 - p)) * (‖u‖ ^ p / ‖v‖ ^ (1 - p)) ≤
        (1 - p) * (‖u - v‖ / ‖v‖ ^ (1 - p)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (rpow_nonneg hv_pos.le _)
    rw [max_eq_right huv]
    have hmain := (pAngularDist_le_ordered_of_le_one hp.2 hu huv).trans
      (add_le_add le_rfl hstep2)
    linarith
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux hx hxy
  · rw [pAngularDist_comm, norm_sub_rev, max_comm]
    exact haux hy hyx

/-- Maligranda's bound for $p > 1$:
`pAngularDist p x y ≤ p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖`. -/
theorem pAngularDist_le_maligranda_of_one_lt {p : ℝ} (hp : 1 < p) (x y : E) :
    pAngularDist p x y ≤ p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := by linarith
  have haux : ∀ u v : E, ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤ p * max ‖u‖ ‖v‖ ^ (p - 1) * ‖u - v‖ := by
    intro u v huv
    have hrpow_le : ‖u‖ ^ (p - 1) ≤ ‖v‖ ^ (p - 1) := rpow_le_rpow (norm_nonneg u) huv hp1
    have hamgm := mul_rpow_sub_one_mul_le hp (norm_nonneg u) (norm_nonneg v)
    have hA : ‖v‖ ^ (p - 1) * ‖v‖ = ‖v‖ ^ p := rpow_sub_one_mul_self hp_pos (norm_nonneg v)
    have hB : ‖u‖ ^ (p - 1) * ‖u‖ = ‖u‖ ^ p := rpow_sub_one_mul_self hp_pos (norm_nonneg u)
    have hdiff_norm : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le v u
    have hstep2 : |‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)| * ‖u‖ ≤
        (p - 1) * ‖v‖ ^ (p - 1) * ‖u - v‖ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrpow_le)]
      have h1 : (‖v‖ ^ (p - 1) - ‖u‖ ^ (p - 1)) * ‖u‖ ≤
          (p - 1) * ‖v‖ ^ (p - 1) * (‖v‖ - ‖u‖) := by
        have hl : (‖v‖ ^ (p - 1) - ‖u‖ ^ (p - 1)) * ‖u‖ = ‖v‖ ^ (p - 1) * ‖u‖ - ‖u‖ ^ p := by
          rw [sub_mul, hB]
        have hr : (p - 1) * ‖v‖ ^ (p - 1) * (‖v‖ - ‖u‖) =
            (p - 1) * ‖v‖ ^ p - (p - 1) * ‖v‖ ^ (p - 1) * ‖u‖ := by
          calc
            (p - 1) * ‖v‖ ^ (p - 1) * (‖v‖ - ‖u‖)
              = (p - 1) * (‖v‖ ^ (p - 1) * ‖v‖) - (p - 1) * ‖v‖ ^ (p - 1) * ‖u‖ := by ring
            _ = (p - 1) * ‖v‖ ^ p - (p - 1) * ‖v‖ ^ (p - 1) * ‖u‖ := by rw [hA]
        rw [hl, hr]
        linarith [hamgm]
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff_norm
        (mul_nonneg hp1 (rpow_nonneg (norm_nonneg v) _)))
    rw [max_eq_right huv]
    have hmain := (pAngularDist_le_add_abs_sub p u v).trans (add_le_add le_rfl hstep2)
    linarith
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux x y hxy
  · rw [pAngularDist_comm, norm_sub_rev, max_comm]
    exact haux y x hyx

/-- Maligranda's bound for $p \ge 1$:
`pAngularDist p x y ≤ p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖`. -/
theorem pAngularDist_le_maligranda_of_one_le {p : ℝ} (hp : 1 ≤ p) (x y : E) :
    pAngularDist p x y ≤ p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖ := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · simp only [pAngularDist_one, sub_self, rpow_zero, one_mul, le_rfl]
  · exact pAngularDist_le_maligranda_of_one_lt hp_lt x y

end Maligranda

/-! ### Section 5: Byström's sharp inner-product inequality (Theorem 1.4) -/

section Bystrom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar concavity bound underlying Byström's inequality: for $p \in (0, 1)$, $r \in [0, 1]$,
and $t \in [-1, 1]$, $(r^p)^2 + 1 - 2 r^p t \le 4^{1 - p} (r^2 + 1 - 2 r t)^p$. -/
private lemma bystrom_scalar_sq_le {p r t : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    (r ^ p) ^ 2 + 1 - 2 * r ^ p * t ≤ 4 ^ (1 - p) * (r ^ 2 + 1 - 2 * r * t) ^ p := by
  have hp0 : 0 ≤ p := hp.1.le
  have hp1 : p ≤ 1 := hp.2.le
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2_ge_one : (1 : ℝ) ≤ 2 ^ (1 - p) := one_le_rpow (by norm_num) h1p
  have h4_eq : (4 : ℝ) ^ (1 - p) = (2 ^ (1 - p)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← rpow_two 2, ← rpow_mul zero_le_two,
      mul_comm (2 : ℝ) (1 - p), rpow_mul zero_le_two, rpow_two]
  have hrp_le_one : r ^ p ≤ 1 := by
    simpa only [one_rpow] using rpow_le_rpow hr0 hr1 hp0
  have hr_le_rp : r ≤ r ^ p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' hr0 hr1 hp0 hp1
  have h1mr_le : 1 - r ≤ (1 - r) ^ p := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hr1) (by linarith) hp0 hp1
  have hsub_le : 1 - r ^ p ≤ 2 ^ (1 - p) * (1 - r) ^ p := by
    have h1 : 1 - r ^ p ≤ (1 - r) ^ p := by linarith
    exact h1.trans (le_mul_of_one_le_left (rpow_nonneg (sub_nonneg.mpr hr1) p) h2_ge_one)
  have hbound1 : (1 - r ^ p) ^ 2 ≤ 4 ^ (1 - p) * ((1 - r) ^ 2) ^ p := by
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hrp_le_one) hsub_le 2
    have hrhs_eq : (2 ^ (1 - p) * (1 - r) ^ p) ^ 2 = 4 ^ (1 - p) * ((1 - r) ^ 2) ^ p := by
      rw [mul_pow, ← h4_eq, ← rpow_two ((1 - r) ^ p), ← rpow_mul (sub_nonneg.mpr hr1),
        mul_comm p (2 : ℝ), rpow_mul (sub_nonneg.mpr hr1), rpow_two]
    exact hsq.trans_eq hrhs_eq
  have hconc := Real.concaveOn_rpow hp0 hp1
  have hmid := hconc.2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hr0)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, one_rpow, mul_one] at hmid
  have hadd_le : 1 + r ^ p ≤ 2 ^ (1 - p) * (1 + r) ^ p := by
    have h2mid : 1 + r ^ p ≤ 2 * ((1 + r) / 2) ^ p := by
      have harg : 1 / 2 + 1 / 2 * r = (1 + r) / 2 := by ring
      rw [harg] at hmid
      linarith
    have hrhs_rewrite : 2 * ((1 + r) / 2) ^ p = 2 ^ (1 - p) * (1 + r) ^ p := by
      rw [div_rpow (by linarith) zero_le_two, rpow_sub zero_lt_two, rpow_one]
      ring
    exact h2mid.trans_eq hrhs_rewrite
  have hbound2 : (1 + r ^ p) ^ 2 ≤ 4 ^ (1 - p) * ((1 + r) ^ 2) ^ p := by
    have hsq := pow_le_pow_left₀ (by positivity) hadd_le 2
    have hrhs_eq : (2 ^ (1 - p) * (1 + r) ^ p) ^ 2 = 4 ^ (1 - p) * ((1 + r) ^ 2) ^ p := by
      rw [mul_pow, ← h4_eq, ← rpow_two ((1 + r) ^ p), ← rpow_mul (by linarith),
        mul_comm p (2 : ℝ), rpow_mul (by linarith), rpow_two]
    exact hsq.trans_eq hrhs_eq
  set w₁ := (1 + t) / 2
  set w₂ := (1 - t) / 2
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) zero_le_two
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) zero_le_two
  have hw_sum : w₁ + w₂ = 1 := by ring
  have hconc_main := hconc.2 (mem_Ici.mpr (sq_nonneg (1 - r))) (mem_Ici.mpr (sq_nonneg (1 + r)))
    hw₁ hw₂ hw_sum
  simp only [smul_eq_mul] at hconc_main
  have hid1 : w₁ * (1 - r) ^ 2 + w₂ * (1 + r) ^ 2 = r ^ 2 + 1 - 2 * r * t := by
    dsimp only [w₁, w₂]; ring
  have hid2 : w₁ * (1 - r ^ p) ^ 2 + w₂ * (1 + r ^ p) ^ 2 = (r ^ p) ^ 2 + 1 - 2 * r ^ p * t := by
    dsimp only [w₁, w₂]; ring
  rw [hid1] at hconc_main
  calc
    (r ^ p) ^ 2 + 1 - 2 * r ^ p * t
      = w₁ * (1 - r ^ p) ^ 2 + w₂ * (1 + r ^ p) ^ 2 := hid2.symm
    _ ≤ w₁ * (4 ^ (1 - p) * ((1 - r) ^ 2) ^ p) + w₂ * (4 ^ (1 - p) * ((1 + r) ^ 2) ^ p) :=
      add_le_add (mul_le_mul_of_nonneg_left hbound1 hw₁) (mul_le_mul_of_nonneg_left hbound2 hw₂)
    _ = 4 ^ (1 - p) * (w₁ * ((1 - r) ^ 2) ^ p + w₂ * ((1 + r) ^ 2) ^ p) := by ring
    _ ≤ 4 ^ (1 - p) * (r ^ 2 + 1 - 2 * r * t) ^ p :=
      mul_le_mul_of_nonneg_left hconc_main (rpow_nonneg (by norm_num) _)

/-- Byström's sharp $(0, 1)$-Hölder inequality on a real inner product space:
for $p \in (0, 1)$ and all $x, y \in E$, `pAngularDist p x y ≤ 2 ^ (1 - p) * ‖x - y‖ ^ p`. -/
theorem pAngularDist_le_bystrom {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x y : E) :
    pAngularDist p x y ≤ 2 ^ (1 - p) * ‖x - y‖ ^ p := by
  have hzero : ∀ z : E, pAngularDist p 0 z ≤ 2 ^ (1 - p) * ‖(0 : E) - z‖ ^ p := by
    intro z
    rw [pAngularDist, radialPow_zero, zero_sub, norm_neg, norm_radialPow_of_pos hp.1,
      zero_sub, norm_neg]
    exact le_mul_of_one_le_left (rpow_nonneg (norm_nonneg z) p)
      (one_le_rpow (by norm_num) (by linarith [hp.2]))
  rcases eq_or_ne x 0 with rfl | hx
  · exact hzero y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [pAngularDist_comm, norm_sub_rev]
    exact hzero x
  have haux : ∀ {u v : E}, u ≠ 0 → v ≠ 0 → ‖u‖ ≤ ‖v‖ →
      pAngularDist p u v ≤ 2 ^ (1 - p) * ‖u - v‖ ^ p := by
    intro u v hu hv huv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hu_pos.trans_le huv
    set r := ‖u‖ / ‖v‖
    set t := ⟪u, v⟫ / (‖u‖ * ‖v‖)
    have hr0 : 0 ≤ r := div_nonneg hu_pos.le hv_pos.le
    have hr1 : r ≤ 1 := div_le_one_of_le₀ huv hv_pos.le
    have ht_abs : |t| ≤ 1 := abs_real_inner_div_norm_mul_norm_le_one u v
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht_abs
    have hu_eq : ‖u‖ = r * ‖v‖ := (div_mul_cancel₀ ‖u‖ hv_pos.ne').symm
    have hinner_eq : ⟪u, v⟫ = t * (‖u‖ * ‖v‖) :=
      (div_mul_cancel₀ ⟪u, v⟫ (mul_ne_zero hu_pos.ne' hv_pos.ne')).symm
    have hquad_pos : 0 ≤ r ^ 2 + 1 - 2 * r * t := by
      have hrt : 2 * r * t ≤ 2 * r * 1 :=
        mul_le_mul_of_nonneg_left ht_hi (mul_nonneg zero_le_two hr0)
      linarith [sq_nonneg (1 - r)]
    have hnorm_sub_sq : ‖u - v‖ ^ 2 = ‖v‖ ^ 2 * (r ^ 2 + 1 - 2 * r * t) := by
      rw [norm_sub_sq_real, hinner_eq, hu_eq]
      ring
    have hang_sq : pAngularDist p u v ^ 2 = (‖v‖ ^ p) ^ 2 * ((r ^ p) ^ 2 + 1 - 2 * r ^ p * t) := by
      have hup : ‖radialPow p u‖ = r ^ p * ‖v‖ ^ p := by
        rw [norm_radialPow_of_ne_zero p hu, hu_eq, mul_rpow hr0 hv_pos.le]
      have hvp : ‖radialPow p v‖ = ‖v‖ ^ p := norm_radialPow_of_ne_zero p hv
      have hinner_rad : ⟪radialPow p u, radialPow p v⟫ = t * (r ^ p * ‖v‖ ^ p) * ‖v‖ ^ p := by
        rw [radialPow, radialPow, real_inner_smul_left, real_inner_smul_right, hinner_eq]
        have ha : ‖u‖ ^ (p - 1) * ‖u‖ = r ^ p * ‖v‖ ^ p := by
          rw [← rpow_add_one hu_pos.ne', sub_add_cancel, hu_eq, mul_rpow hr0 hv_pos.le]
        have hb : ‖v‖ ^ (p - 1) * ‖v‖ = ‖v‖ ^ p := by
          rw [← rpow_add_one hv_pos.ne', sub_add_cancel]
        calc
          ‖u‖ ^ (p - 1) * (‖v‖ ^ (p - 1) * (t * (‖u‖ * ‖v‖)))
            = t * (‖u‖ ^ (p - 1) * ‖u‖) * (‖v‖ ^ (p - 1) * ‖v‖) := by ring
          _ = t * (r ^ p * ‖v‖ ^ p) * ‖v‖ ^ p := by rw [ha, hb]
      rw [pAngularDist, norm_sub_sq_real, hup, hvp, hinner_rad]
      ring
    have hrhs_sq : (2 ^ (1 - p) * ‖u - v‖ ^ p) ^ 2 =
        (‖v‖ ^ p) ^ 2 * (4 ^ (1 - p) * (r ^ 2 + 1 - 2 * r * t) ^ p) := by
      have h4_eq : (2 ^ (1 - p)) ^ 2 = (4 : ℝ) ^ (1 - p) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← rpow_two 2, ← rpow_mul zero_le_two,
          mul_comm (2 : ℝ) (1 - p), rpow_mul zero_le_two, rpow_two]
      have hsub_pow : (‖u - v‖ ^ p) ^ 2 = (‖u - v‖ ^ 2) ^ p := by
        rw [← rpow_two (‖u - v‖ ^ p), ← rpow_mul (norm_nonneg _), mul_comm p (2 : ℝ),
          rpow_mul (norm_nonneg _), rpow_two]
      have hv_pow : (‖v‖ ^ 2) ^ p = (‖v‖ ^ p) ^ 2 := by
        rw [← rpow_two ‖v‖, ← rpow_mul hv_pos.le, mul_comm (2 : ℝ) p,
          rpow_mul hv_pos.le, rpow_two]
      rw [mul_pow, h4_eq, hsub_pow, hnorm_sub_sq, mul_rpow (sq_nonneg ‖v‖) hquad_pos, hv_pow]
      ring
    have hsq_le : pAngularDist p u v ^ 2 ≤ (2 ^ (1 - p) * ‖u - v‖ ^ p) ^ 2 := by
      rw [hang_sq, hrhs_sq]
      exact mul_le_mul_of_nonneg_left (bystrom_scalar_sq_le hp hr0 hr1 ht_lo ht_hi)
        (sq_nonneg (‖v‖ ^ p))
    have hrhs_nonneg : 0 ≤ 2 ^ (1 - p) * ‖u - v‖ ^ p :=
      mul_nonneg (rpow_nonneg zero_le_two _) (rpow_nonneg (norm_nonneg _) _)
    exact (sq_le_sq₀ (pAngularDist_nonneg p u v) hrhs_nonneg).mp hsq_le
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact haux hx hy hxy
  · rw [pAngularDist_comm, norm_sub_rev]
    exact haux hy hx hyx

/-- Antipodal equality case of Byström's inequality: whenever $x = -y$ and $p \in (0, 1)$,
`pAngularDist p x y = 2 ^ (1 - p) * ‖x - y‖ ^ p`. -/
theorem pAngularDist_eq_bystrom_of_eq_neg {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {x y : E} (hxy : x = -y) :
    pAngularDist p x y = 2 ^ (1 - p) * ‖x - y‖ ^ p := by
  subst hxy
  have h1 : radialPow p (-y) - radialPow p y = -(2 : ℝ) • radialPow p y := by
    rw [radialPow_neg]
    module
  have h2 : -y - y = -(2 : ℝ) • y := by module
  rw [pAngularDist, h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, norm_radialPow_of_pos hp.1,
    show |-(2 : ℝ)| = 2 by norm_num, mul_rpow zero_le_two (norm_nonneg y), ← mul_assoc,
    ← rpow_add zero_lt_two, sub_add_cancel, rpow_one]

end Bystrom

/-! ### Section 6: Exponent-range sharpness witness -/

/-- Sharpness of the hypothesis $p \in (0, 1)$ in Byström's inequality: at $p = 2$ on $\mathbb{R}$,
the pair $x = 2$, $y = 1$ violates `pAngularDist p x y ≤ 2 ^ (1 - p) * ‖x - y‖ ^ p`
($3 > 1 / 2$). -/
theorem not_forall_pAngularDist_le_bystrom_two :
    ¬ ∀ x y : ℝ, pAngularDist 2 x y ≤ 2 ^ (1 - (2 : ℝ)) * ‖x - y‖ ^ (2 : ℝ) := by
  intro h
  have h21 := h 2 1
  have hlhs : pAngularDist 2 (2 : ℝ) (1 : ℝ) = 3 := by
    rw [pAngularDist, radialPow, radialPow]
    norm_num
  have hrhs : (2 : ℝ) ^ (1 - (2 : ℝ)) * ‖(2 : ℝ) - 1‖ ^ (2 : ℝ) = 1 / 2 := by
    norm_num
  rw [hlhs, hrhs] at h21
  norm_num at h21

end Papers.arxiv_1008_4254

end
