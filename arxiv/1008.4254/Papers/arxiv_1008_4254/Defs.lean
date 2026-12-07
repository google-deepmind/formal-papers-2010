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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Definitions and Basic Properties for Two-Exponent Radial Maps and Ball Metrics

Core constants, radial mappings, ray comparison quotients, boundary distance, distance-ratio
metric, and curvature-$(-1)$ Poincaré ball distance formulas for Barkat A. Bhayo, Vladimir Božin,
David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions* (`arXiv:1008.4254v3`),
formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».tanhHalf`: critical threshold
  $t_0 = (e - 1) / (e + 1) = \tanh(1 / 2) \in (0, 1)$ at which $\mathrm{artanh}(t_0) = 1 / 2$ and
  $\log((1 + t_0) / (1 - t_0)) = 1$.
- `Papers.«arxiv-1008.4254».radialTwoExp`, `Papers.«arxiv-1008.4254».radialTwoExpHomeomorph`: the
  two-exponent radial map $\mathcal{A}_{a, b}(x)$ agreeing with $\|x\|^{a - 1} x$ on $\|x\| \le 1$
  and $\|x\|^{b - 1} x$ on $\|x\| \ge 1$, together with its norm laws, composition monoid law
  $\mathcal{A}_{a, b} \circ \mathcal{A}_{c, d} = \mathcal{A}_{ac, bd}$, inversion law
  $\mathcal{A}_{a, b}^{-1} = \mathcal{A}_{1 / a, 1 / b}$, continuity, bundled homeomorphism, and
  Hölder bound at the origin.
- `Papers.«arxiv-1008.4254».radialRayPoint`, `Papers.«arxiv-1008.4254».radialDistQuotient`,
  `Papers.«arxiv-1008.4254».radialDistSup`: the radial ray comparison point
  $z = \frac{\|x\| + \|x - y\|}{\|x\|} x$, distance distortion quotient
  $Q(x, y) = \|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(y)\| /
  \|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(z)\|$, and extremal constant
  $C(a, b) = \sup_{0 < \|x\| \le \|y\|,\, x \ne y} Q(x, y)$.
- `Papers.«arxiv-1008.4254».boundaryDist`, `Papers.«arxiv-1008.4254».distRatio`: boundary distance
  $d_s(x) = \mathrm{infDist}(x, s^c)$ and Vuorinen's distance-ratio metric
  $j_s(x, y) = \log(1 + \mathrm{dist}(x, y) / \min(d_s(x), d_s(y)))$.
- `Papers.«arxiv-1008.4254».poincareBallDist`: the curvature-$(-1)$ Poincaré distance
  $\rho(x, y) = 2\,\mathrm{arsinh}(\mathrm{dist}(x, y) / \sqrt{(1 - \|x\|^2)(1 - \|y\|^2)})$ on
  the open unit ball, bridged to `TauCeti.hyperbolicDist` and the origin radial formula
  $\rho(0, z) = \log((1 + \|z\|) / (1 - \|z\|))$.

## Source correspondence

Read against `main.tex` (`arXiv:1008.4254v3`):
- Eq. (1.5) and Section 4 Definition 4.1(2), Remark 4.2: `radialTwoExp`, `radialTwoExp_def`,
  `radialTwoExp_eq_ite_le`, `radialTwoExp_comp_of_norm_lt_one`,
  `radialTwoExp_comp_of_one_lt_norm`, `radialTwoExp_comp_radialTwoExp`,
  `radialTwoExp_inv_mul_of_pos`, `radialTwoExp_mul_inv_of_pos`, `radialTwoExp_inv_left`,
  `radialTwoExp_inv_right`, `continuous_radialTwoExp`, `radialTwoExpHomeomorph`,
  `norm_radialTwoExp_sub_zero_le`.
- Theorem 1.6: `radialRayPoint`, `radialDistQuotient`, `radialDistSup`.
- Section 2 (Lemmas 2.6, 2.7, 2.9 and Theorem 2.18): `tanhHalf`, `tanhHalf_eq_tanh`,
  `artanh_tanhHalf`, `log_one_add_div_one_sub_tanhHalf`.
- Theorem 2.13: `poincareBallDist`, `poincareBallDist_complex_eq_two_mul_hyperbolicDist`,
  `poincareBallDist_zero_left_eq_two_mul_artanh`, `poincareBallDist_zero_left`,
  `poincareBallDist_zero_ofReal_norm`.
- Section 3 (lines 582–587): `boundaryDist`, `boundaryDist_compl_singleton`, `distRatio`.
-/

public section

namespace Papers.arxiv_1008_4254

/-! ### Critical hyperbolic threshold `t₀ = (e - 1) / (e + 1)` -/

section TanhHalf

open Real

/-- The critical constant $t_0 = (e - 1) / (e + 1) = \tanh(1 / 2)$ where the hyperbolic radial
distance $\log((1 + t_0) / (1 - t_0))$ from the origin equals $1$. -/
@[expose]
noncomputable def tanhHalf : ℝ := (Real.exp 1 - 1) / (Real.exp 1 + 1)

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».tanhHalf`. -/
theorem tanhHalf_def : tanhHalf = (Real.exp 1 - 1) / (Real.exp 1 + 1) := rfl

/-- `Papers.«arxiv-1008.4254».tanhHalf` equals $\tanh(1 / 2)$. -/
theorem tanhHalf_eq_tanh : tanhHalf = Real.tanh (1 / 2) := by
  have hpos : exp (1 / 2 : ℝ) ≠ 0 := (exp_pos _).ne'
  have h1 : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by
    rw [← exp_add]; norm_num
  have h2 : exp (-(1 / 2 : ℝ)) * exp (1 / 2 : ℝ) = 1 := by
    rw [← exp_add]; norm_num
  rw [tanh_eq, ← mul_div_mul_right _ _ hpos, sub_mul, add_mul, h1, h2, ← tanhHalf_def]

/-- `Papers.«arxiv-1008.4254».tanhHalf` is strictly positive. -/
theorem tanhHalf_pos : 0 < tanhHalf := by
  rw [tanhHalf_def]
  exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_one)) (by positivity)

/-- `Papers.«arxiv-1008.4254».tanhHalf` is strictly less than $1$. -/
theorem tanhHalf_lt_one : tanhHalf < 1 := by
  rw [tanhHalf_eq_tanh]
  exact tanh_lt_one (1 / 2)

/-- `Papers.«arxiv-1008.4254».tanhHalf` lies in the open unit interval $(0, 1)$. -/
theorem tanhHalf_mem_Ioo : tanhHalf ∈ Set.Ioo 0 1 :=
  ⟨tanhHalf_pos, tanhHalf_lt_one⟩

/-- The inverse hyperbolic tangent of `Papers.«arxiv-1008.4254».tanhHalf` is $1 / 2$. -/
@[simp, grind =]
theorem artanh_tanhHalf : Real.artanh tanhHalf = 1 / 2 := by
  rw [tanhHalf_eq_tanh, artanh_tanh]

/-- The Cayley ratio $(1 + t_0) / (1 - t_0)$ at `Papers.«arxiv-1008.4254».tanhHalf` equals $e$. -/
theorem one_add_div_one_sub_tanhHalf : (1 + tanhHalf) / (1 - tanhHalf) = Real.exp 1 := by
  have hden : exp 1 + 1 ≠ 0 := by positivity
  rw [tanhHalf_def]
  field_simp [hden]
  ring

/-- At `Papers.«arxiv-1008.4254».tanhHalf`, $\log((1 + t_0) / (1 - t_0)) = 1$. -/
@[simp, grind =]
theorem log_one_add_div_one_sub_tanhHalf :
    Real.log ((1 + tanhHalf) / (1 - tanhHalf)) = 1 := by
  rw [one_add_div_one_sub_tanhHalf, log_exp]

end TanhHalf

/-! ### Two-exponent radial mapping `\mathcal{A}_{a, b}` -/

section Piecewise

/-- The two-exponent radial map $\mathcal{A}_{a, b}(x)$, equal to $\|x\|^{a - 1} x$ for
$\|x\| < 1$ and to $\|x\|^{b - 1} x$ for $\|x\| \ge 1$. -/
@[expose]
noncomputable def radialTwoExp {E : Type*} [Norm E] [SMul ℝ E] (a b : ℝ) (x : E) : E :=
  if ‖x‖ < 1 then ‖x‖ ^ (a - 1) • x else ‖x‖ ^ (b - 1) • x

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».radialTwoExp`. -/
theorem radialTwoExp_def {E : Type*} [Norm E] [SMul ℝ E] (a b : ℝ) (x : E) :
    radialTwoExp a b x = if ‖x‖ < 1 then ‖x‖ ^ (a - 1) • x else ‖x‖ ^ (b - 1) • x := rfl

/-- `Papers.«arxiv-1008.4254».radialTwoExp` fixes the origin. -/
@[simp, grind =]
theorem radialTwoExp_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    radialTwoExp a b (0 : E) = 0 := by
  rw [radialTwoExp_def, norm_zero, ite_eq_left zero_lt_one, smul_zero]

/-- On the open unit ball $\|x\| < 1$, $\mathcal{A}_{a, b}(x) = \|x\|^{a - 1} x$. -/
theorem radialTwoExp_of_norm_lt_one {E : Type*} [Norm E] [SMul ℝ E] {a b : ℝ} {x : E}
    (h : ‖x‖ < 1) : radialTwoExp a b x = ‖x‖ ^ (a - 1) • x :=
  ite_eq_left h

/-- Outside the open unit ball ($\|x\| \ge 1$), $\mathcal{A}_{a, b}(x) = \|x\|^{b - 1} x$. -/
theorem radialTwoExp_of_one_le_norm {E : Type*} [Norm E] [SMul ℝ E] {a b : ℝ} {x : E}
    (h : 1 ≤ ‖x‖) : radialTwoExp a b x = ‖x‖ ^ (b - 1) • x :=
  ite_eq_right (not_lt.mpr h)

/-- Strictly outside the closed unit ball ($\|x\| > 1$),
$\mathcal{A}_{a, b}(x) = \|x\|^{b - 1} x$. -/
theorem radialTwoExp_of_one_lt_norm {E : Type*} [Norm E] [SMul ℝ E] {a b : ℝ} {x : E}
    (h : 1 < ‖x‖) : radialTwoExp a b x = ‖x‖ ^ (b - 1) • x :=
  radialTwoExp_of_one_le_norm h.le

/-- `Papers.«arxiv-1008.4254».radialTwoExp` fixes every vector on the unit sphere $\|x\| = 1$. -/
@[simp, grind =]
theorem radialTwoExp_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {x : E} (h : ‖x‖ = 1) : radialTwoExp a b x = x := by
  rw [radialTwoExp_of_one_le_norm h.ge, h, Real.one_rpow, one_smul]

/-- On the closed unit ball $\|x\| \le 1$, $\mathcal{A}_{a, b}(x) = \|x\|^{a - 1} x$ because both
branches agree on the unit sphere $\|x\| = 1$. -/
theorem radialTwoExp_of_norm_le_one {E : Type*} [Norm E] [SMul ℝ E] {a b : ℝ} {x : E}
    (h : ‖x‖ ≤ 1) : radialTwoExp a b x = ‖x‖ ^ (a - 1) • x := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact radialTwoExp_of_norm_lt_one hlt
  · rw [radialTwoExp_of_one_le_norm heq.ge, heq, Real.one_rpow, Real.one_rpow]

/-- Equivalent piecewise representation of `Papers.«arxiv-1008.4254».radialTwoExp` splitting on
$\|x\| \le 1$ versus $\|x\| > 1$. -/
theorem radialTwoExp_eq_ite_le {E : Type*} [Norm E] [SMul ℝ E] (a b : ℝ) (x : E) :
    radialTwoExp a b x = if ‖x‖ ≤ 1 then ‖x‖ ^ (a - 1) • x else ‖x‖ ^ (b - 1) • x := by
  by_cases h : ‖x‖ ≤ 1
  · rw [ite_eq_left h, radialTwoExp_of_norm_le_one h]
  · rw [ite_eq_right h, radialTwoExp_of_one_lt_norm (lt_of_not_ge h)]

/-- When the two exponents coincide, $\mathcal{A}_{a, a}(x) = \|x\|^{a - 1} x$ everywhere. -/
theorem radialTwoExp_self {E : Type*} [Norm E] [SMul ℝ E] (a : ℝ) (x : E) :
    radialTwoExp a a x = ‖x‖ ^ (a - 1) • x := by
  rw [radialTwoExp_def, ite_self]

/-- At exponents $(1, 1)$, `Papers.«arxiv-1008.4254».radialTwoExp` is the identity map. -/
@[simp, grind =]
theorem radialTwoExp_one_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    radialTwoExp 1 1 x = x := by
  rw [radialTwoExp_self, sub_self, Real.rpow_zero, one_smul]

/-- `Papers.«arxiv-1008.4254».radialTwoExp` is odd:
$\mathcal{A}_{a, b}(-x) = -\mathcal{A}_{a, b}(x)$. -/
@[simp, grind =]
theorem radialTwoExp_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ)
    (x : E) : radialTwoExp a b (-x) = -radialTwoExp a b x := by
  rw [radialTwoExp_def, radialTwoExp_def, norm_neg]
  split_ifs <;> exact smul_neg _ x

end Piecewise

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $a > 0$ and $\|x\| < 1$, $\|\mathcal{A}_{a, b}(x)\| = \|x\|^a$. -/
theorem norm_radialTwoExp_of_norm_lt_one {a b : ℝ} (ha : 0 < a) {x : E} (h : ‖x‖ < 1) :
    ‖radialTwoExp a b x‖ = ‖x‖ ^ a := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialTwoExp_zero, norm_zero, Real.zero_rpow ha.ne']
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [radialTwoExp_of_norm_lt_one h, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add_one hpos.ne', sub_add_cancel]

/-- For $a > 0$ and $\|x\| \le 1$, $\|\mathcal{A}_{a, b}(x)\| = \|x\|^a$. -/
theorem norm_radialTwoExp_of_norm_le_one {a b : ℝ} (ha : 0 < a) {x : E} (h : ‖x‖ ≤ 1) :
    ‖radialTwoExp a b x‖ = ‖x‖ ^ a := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact norm_radialTwoExp_of_norm_lt_one ha hlt
  · rw [radialTwoExp_of_norm_eq_one heq, heq, Real.one_rpow]

/-- For $\|x\| \ge 1$, $\|\mathcal{A}_{a, b}(x)\| = \|x\|^b$. -/
theorem norm_radialTwoExp_of_one_le_norm (a b : ℝ) {x : E} (h : 1 ≤ ‖x‖) :
    ‖radialTwoExp a b x‖ = ‖x‖ ^ b := by
  have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one h
  rw [radialTwoExp_of_one_le_norm h, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add_one hpos.ne', sub_add_cancel]

/-- `Papers.«arxiv-1008.4254».radialTwoExp` vanishes if and only if its input vanishes. -/
@[simp, grind =]
theorem radialTwoExp_eq_zero_iff (a b : ℝ) (x : E) : radialTwoExp a b x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, radialTwoExp_zero]⟩
  by_contra hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialTwoExp_def] at h
  split_ifs at h with hlt
  · exact (smul_eq_zero.mp h).elim (Real.rpow_pos_of_pos hpos _).ne' hx
  · exact (smul_eq_zero.mp h).elim (Real.rpow_pos_of_pos hpos _).ne' hx

/-- For $a, b > 0$, `Papers.«arxiv-1008.4254».radialTwoExp` preserves the open unit ball
$\|x\| < 1$. -/
theorem norm_radialTwoExp_lt_one_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    ‖radialTwoExp a b x‖ < 1 ↔ ‖x‖ < 1 := by
  rcases lt_or_ge ‖x‖ 1 with hlt | hge
  · rw [norm_radialTwoExp_of_norm_lt_one ha hlt]
    exact iff_of_true (Real.rpow_lt_one (norm_nonneg x) hlt ha) hlt
  · rw [norm_radialTwoExp_of_one_le_norm a b hge]
    exact iff_of_false (not_lt.mpr (Real.one_le_rpow hge hb.le)) (not_lt.mpr hge)

/-- For $a, b > 0$, `Papers.«arxiv-1008.4254».radialTwoExp` preserves the exterior region
$\|x\| \ge 1$. -/
theorem one_le_norm_radialTwoExp_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    1 ≤ ‖radialTwoExp a b x‖ ↔ 1 ≤ ‖x‖ := by
  rw [← not_lt, norm_radialTwoExp_lt_one_iff ha hb, not_lt]

/-- For $a, b > 0$, `Papers.«arxiv-1008.4254».radialTwoExp` preserves the strict exterior
$\|x\| > 1$. -/
theorem one_lt_norm_radialTwoExp_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    1 < ‖radialTwoExp a b x‖ ↔ 1 < ‖x‖ := by
  rcases le_or_gt ‖x‖ 1 with hle | hgt
  · rw [norm_radialTwoExp_of_norm_le_one ha hle]
    exact iff_of_false (not_lt.mpr (Real.rpow_le_one (norm_nonneg x) hle ha.le)) (not_lt.mpr hle)
  · rw [norm_radialTwoExp_of_one_le_norm a b hgt.le]
    exact iff_of_true (Real.one_lt_rpow hgt hb) hgt

/-- Polar decomposition $\mathcal{A}_{a, b}(x) = \|\mathcal{A}_{a, b}(x)\| \cdot (\|x\|^{-1} x)$
separating radial modulus from unit direction for $a, b > 0$. -/
private lemma radialTwoExp_eq_norm_smul_unit {a b : ℝ} (ha : 0 < a) {x : E} :
    radialTwoExp a b x = ‖radialTwoExp a b x‖ • (‖x‖⁻¹ • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · rw [norm_radialTwoExp_of_norm_lt_one ha hlt, radialTwoExp_of_norm_lt_one hlt, smul_smul,
        ← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]
    · rw [norm_radialTwoExp_of_one_le_norm a b hge, radialTwoExp_of_one_le_norm hge, smul_smul,
        ← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]

/-- On the open unit ball $\|x\| < 1$ with $c > 0$,
$\mathcal{A}_{a, b}(\mathcal{A}_{c, d}(x)) = \|x\|^{ac - 1} x$. -/
theorem radialTwoExp_comp_of_norm_lt_one {a b c d : ℝ} (hc : 0 < c) {x : E} (hx : ‖x‖ < 1) :
    radialTwoExp a b (radialTwoExp c d x) = ‖x‖ ^ (a * c - 1) • x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hy_lt : ‖radialTwoExp c d x‖ < 1 := by
      rw [norm_radialTwoExp_of_norm_lt_one hc hx]
      exact Real.rpow_lt_one hpos.le hx hc
    rw [radialTwoExp_of_norm_lt_one hy_lt, norm_radialTwoExp_of_norm_lt_one hc hx,
      radialTwoExp_of_norm_lt_one hx, smul_smul, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 2
    ring

/-- Strictly outside the closed unit ball ($\|x\| > 1$) with $d > 0$,
$\mathcal{A}_{a, b}(\mathcal{A}_{c, d}(x)) = \|x\|^{bd - 1} x$. -/
theorem radialTwoExp_comp_of_one_lt_norm {a b c d : ℝ} (hd : 0 < d) {x : E} (hx : 1 < ‖x‖) :
    radialTwoExp a b (radialTwoExp c d x) = ‖x‖ ^ (b * d - 1) • x := by
  have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
  have hy_gt : 1 < ‖radialTwoExp c d x‖ := by
    rw [norm_radialTwoExp_of_one_le_norm c d hx.le]
    exact Real.one_lt_rpow hx hd
  rw [radialTwoExp_of_one_lt_norm hy_gt, norm_radialTwoExp_of_one_le_norm c d hx.le,
    radialTwoExp_of_one_lt_norm hx, smul_smul, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 2
  ring

/-- Composition law for positive exponents:
$\mathcal{A}_{a, b}(\mathcal{A}_{c, d}(x)) = \mathcal{A}_{ac, bd}(x)$. -/
@[simp, grind =]
theorem radialTwoExp_comp_radialTwoExp {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (x : E) :
    radialTwoExp a b (radialTwoExp c d x) = radialTwoExp (a * c) (b * d) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_ne : radialTwoExp c d x ≠ 0 := (radialTwoExp_eq_zero_iff c d x).not.mpr hx
    have hy_pos : 0 < ‖radialTwoExp c d x‖ := norm_pos_iff.mpr hy_ne
    have hunit : ‖radialTwoExp c d x‖⁻¹ • radialTwoExp c d x = ‖x‖⁻¹ • x := by
      conv_lhs => arg 2; rw [radialTwoExp_eq_norm_smul_unit hc]
      exact inv_smul_smul₀ hy_pos.ne' _
    rw [radialTwoExp_eq_norm_smul_unit ha, hunit,
      radialTwoExp_eq_norm_smul_unit (mul_pos ha hc)]
    congr 1
    rcases lt_or_ge ‖radialTwoExp (a * c) (b * d) x‖ 1 with hlt_bd | hge_bd
    · have hlt : ‖x‖ < 1 :=
        (norm_radialTwoExp_lt_one_iff (mul_pos ha hc) (mul_pos hb hd) x).mp hlt_bd
      have hy_lt : ‖radialTwoExp c d x‖ < 1 :=
        (norm_radialTwoExp_lt_one_iff hc hd x).mpr hlt
      rw [norm_radialTwoExp_of_norm_lt_one ha hy_lt, norm_radialTwoExp_of_norm_lt_one hc hlt,
        norm_radialTwoExp_of_norm_lt_one (mul_pos ha hc) hlt, ← Real.rpow_mul hpos.le, mul_comm]
    · have hge : 1 ≤ ‖x‖ :=
        (one_le_norm_radialTwoExp_iff (mul_pos ha hc) (mul_pos hb hd) x).mp hge_bd
      have hy_ge : 1 ≤ ‖radialTwoExp c d x‖ :=
        (one_le_norm_radialTwoExp_iff hc hd x).mpr hge
      rw [norm_radialTwoExp_of_one_le_norm a b hy_ge, norm_radialTwoExp_of_one_le_norm c d hge,
        norm_radialTwoExp_of_one_le_norm (a * c) (b * d) hge, ← Real.rpow_mul hpos.le, mul_comm]

/-- Simp-normal-form cancellation $\mathcal{A}_{a^{-1} a, b^{-1} b}(x) = x$ for $a, b > 0$. -/
@[simp, grind =]
theorem radialTwoExp_inv_mul_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialTwoExp (a⁻¹ * a) (b⁻¹ * b) x = x := by
  rw [inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', radialTwoExp_one_one]

/-- Simp-normal-form cancellation $\mathcal{A}_{a a^{-1}, b b^{-1}}(x) = x$ for $a, b > 0$. -/
@[simp, grind =]
theorem radialTwoExp_mul_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialTwoExp (a * a⁻¹) (b * b⁻¹) x = x := by
  rw [mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne', radialTwoExp_one_one]

/-- Left inverse law $\mathcal{A}_{1 / a, 1 / b}(\mathcal{A}_{a, b}(x)) = x$ for $a, b > 0$. -/
@[grind =]
theorem radialTwoExp_inv_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialTwoExp (1 / a) (1 / b) (radialTwoExp a b x) = x := by
  simp [ha, hb]

/-- Right inverse law $\mathcal{A}_{a, b}(\mathcal{A}_{1 / a, 1 / b}(x)) = x$ for $a, b > 0$. -/
@[grind =]
theorem radialTwoExp_inv_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialTwoExp a b (radialTwoExp (1 / a) (1 / b) x) = x := by
  simp [ha, hb]

private lemma continuous_norm_rpow_sub_one_smul {c : ℝ} (hc : 0 < c) :
    Continuous (fun x : E ↦ ‖x‖ ^ (c - 1) • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun y : E ↦ ‖‖y‖ ^ (c - 1) • y‖) = fun y : E ↦ ‖y‖ ^ c := by
      ext y
      rcases eq_or_ne y 0 with rfl | hy
      · rw [smul_zero, norm_zero, Real.zero_rpow hc.ne']
      · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
          ← Real.rpow_add_one hpos.ne', sub_add_cancel]
    rw [hnorm, ← Real.zero_rpow hc.ne', ← norm_zero (E := E)]
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hc.le).continuousAt
  · exact (continuous_norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hx))).smul continuousAt_id

/-- For $a, b > 0$, `Papers.«arxiv-1008.4254».radialTwoExp` is continuous on $E$. -/
theorem continuous_radialTwoExp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (radialTwoExp a b : E → E) := by
  have hfun : (radialTwoExp a b : E → E) =
      fun x ↦ if ‖x‖ ≤ 1 then ‖x‖ ^ (a - 1) • x else ‖x‖ ^ (b - 1) • x :=
    funext (radialTwoExp_eq_ite_le a b)
  rw [hfun]
  refine continuous_if_le continuous_norm continuous_const
    (continuous_norm_rpow_sub_one_smul ha).continuousOn
    (continuous_norm_rpow_sub_one_smul hb).continuousOn fun x hx ↦ ?_
  rw [hx, Real.one_rpow, Real.one_rpow]

/-- `Papers.«arxiv-1008.4254».radialTwoExp` bundled as a homeomorphism $E \simeq_t E$ for
$a, b > 0$, with inverse $\mathcal{A}_{1 / a, 1 / b}$. -/
@[expose]
noncomputable def radialTwoExpHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : E ≃ₜ E where
  toFun := radialTwoExp a b
  invFun := radialTwoExp (1 / a) (1 / b)
  left_inv := radialTwoExp_inv_left ha hb
  right_inv := radialTwoExp_inv_right ha hb
  continuous_toFun := continuous_radialTwoExp ha hb
  continuous_invFun := continuous_radialTwoExp (one_div_pos.mpr ha) (one_div_pos.mpr hb)

@[simp, grind =]
theorem radialTwoExpHomeomorph_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    radialTwoExpHomeomorph ha hb x = radialTwoExp a b x := rfl

@[simp, grind =]
theorem radialTwoExpHomeomorph_symm_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E) :
    (radialTwoExpHomeomorph (E := E) ha hb).symm x = radialTwoExp (1 / a) (1 / b) x := rfl

/-- Hölder continuity bound at the origin: for $a \in (0, 1)$ and $\|x\| \le 1$,
$\|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(0)\| \le \|x - 0\|^a$. -/
theorem norm_radialTwoExp_sub_zero_le {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖radialTwoExp a b x - radialTwoExp a b 0‖ ≤ ‖x - 0‖ ^ a := by
  rw [radialTwoExp_zero, sub_zero, sub_zero, norm_radialTwoExp_of_norm_le_one ha.1 hx]

end Normed

/-! ### Radial ray comparison target and distortion supremum -/

section RadialRay

/-- The radial ray comparison point $z = \frac{\|x\| + \|x - y\|}{\|x\|} x$ lying on the positive
ray through $x$ at distance $\|x - y\|$ farther from the origin than $x$. -/
@[expose]
noncomputable def radialRayPoint {E : Type*} [Norm E] [Sub E] [SMul ℝ E] (x y : E) : E :=
  ((‖x‖ + ‖x - y‖) / ‖x‖) • x

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».radialRayPoint`. -/
theorem radialRayPoint_def {E : Type*} [Norm E] [Sub E] [SMul ℝ E] (x y : E) :
    radialRayPoint x y = ((‖x‖ + ‖x - y‖) / ‖x‖) • x := rfl

/-- For $x \ne 0$, `Papers.«arxiv-1008.4254».radialRayPoint` decomposes into modulus
$\|x\| + \|x - y\|$ times the unit vector $\|x\|^{-1} x$. -/
theorem radialRayPoint_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hx : x ≠ 0) : radialRayPoint x y = (‖x‖ + ‖x - y‖) • (‖x‖⁻¹ • x) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [smul_comm, eq_inv_smul_iff₀ hnorm, radialRayPoint_def, smul_smul, mul_div_cancel₀ _ hnorm]

/-- For $x \ne 0$, the norm of `Papers.«arxiv-1008.4254».radialRayPoint` $x\;y$ equals
$\|x\| + \|x - y\|$. -/
theorem norm_radialRayPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hx : x ≠ 0) : ‖radialRayPoint x y‖ = ‖x‖ + ‖x - y‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsum : 0 ≤ ‖x‖ + ‖x - y‖ := by positivity
  rw [radialRayPoint_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsum hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- The norm of `Papers.«arxiv-1008.4254».radialRayPoint` $x\;y$ is always at least $\|x\|$. -/
theorem norm_left_le_norm_radialRayPoint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ‖x‖ ≤ ‖radialRayPoint x y‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hzero | hpos
  · rw [← hzero]
    exact norm_nonneg _
  · have hsum : 0 ≤ ‖x‖ + ‖x - y‖ := by positivity
    rw [radialRayPoint_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsum hpos.le),
      div_mul_cancel₀ _ hpos.ne']
    linarith [norm_nonneg (x - y)]

/-- For $x \ne 0$, the norm of `Papers.«arxiv-1008.4254».radialRayPoint` $x\;y$ is at least
$\|y\|$. -/
theorem norm_right_le_norm_radialRayPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) : ‖y‖ ≤ ‖radialRayPoint x y‖ := by
  rw [norm_radialRayPoint hx, norm_sub_rev]
  exact norm_le_norm_add_norm_sub' y x

/-- For $x \ne 0$ and $x \ne y$, $\|x\| < \|\mathrm{radialRayPoint}\;x\;y\|$. -/
theorem norm_left_lt_norm_radialRayPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hxy : x ≠ y) : ‖x‖ < ‖radialRayPoint x y‖ := by
  rw [norm_radialRayPoint hx]
  linarith [norm_sub_pos_iff.mpr hxy]

/-- The radial distance comparison quotient
$Q(x, y) = \|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(y)\| /
\|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(\mathrm{radialRayPoint}\;x\;y)\|$. -/
@[expose]
noncomputable def radialDistQuotient {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x y : E) : ℝ :=
  ‖radialTwoExp a b x - radialTwoExp a b y‖ /
    ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y)‖

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».radialDistQuotient`. -/
theorem radialDistQuotient_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x y : E) :
    radialDistQuotient a b x y =
      ‖radialTwoExp a b x - radialTwoExp a b y‖ /
        ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y)‖ := rfl

/-- The extremal radial comparison constant
$C(a, b) = \sup \{Q(x, y) \mid x \ne 0,\, y \ne 0,\, x \ne y,\, \|x\| \le \|y\|\}$. -/
@[expose]
noncomputable def radialDistSup (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x y : E, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧ q = radialDistQuotient a b x y}

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».radialDistSup`. -/
theorem radialDistSup_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    radialDistSup E a b =
      sSup {q : ℝ | ∃ x y : E, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ‖x‖ ≤ ‖y‖ ∧
        q = radialDistQuotient a b x y} := rfl

end RadialRay

/-! ### Boundary distance and Vuorinen's distance-ratio metric -/

section BoundaryAndDistRatio

variable {X : Type*} [PseudoMetricSpace X]

/-- Boundary distance $d_s(x) = \mathrm{infDist}(x, s^c)$ of $x \in X$ relative to $s \subseteq X$.
-/
@[expose]
noncomputable def boundaryDist (s : Set X) (x : X) : ℝ :=
  Metric.infDist x sᶜ

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».boundaryDist`. -/
theorem boundaryDist_def (s : Set X) (x : X) : boundaryDist s x = Metric.infDist x sᶜ := rfl

/-- On the complement $\{p\}^c$ of a singleton, the boundary distance equals `dist x p`. -/
@[simp, grind =]
theorem boundaryDist_compl_singleton (p x : X) : boundaryDist ({p}ᶜ : Set X) x = dist x p := by
  simp [boundaryDist_def]

/-- Vuorinen's distance-ratio functional
$j_s(x, y) = \log(1 + \mathrm{dist}(x, y) / \min(d_s(x), d_s(y)))$ relative to $s \subseteq X$. -/
@[expose]
noncomputable def distRatio (s : Set X) (x y : X) : ℝ :=
  Real.log (1 + dist x y / min (boundaryDist s x) (boundaryDist s y))

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».distRatio`. -/
theorem distRatio_def (s : Set X) (x y : X) :
    distRatio s x y = Real.log (1 + dist x y / min (boundaryDist s x) (boundaryDist s y)) := rfl

/-- Reflexivity of `Papers.«arxiv-1008.4254».distRatio`. -/
@[simp, grind =]
theorem distRatio_self (s : Set X) (x : X) : distRatio s x x = 0 := by
  simp [distRatio_def]

/-- Symmetry of `Papers.«arxiv-1008.4254».distRatio`. -/
theorem distRatio_comm (s : Set X) (x y : X) : distRatio s x y = distRatio s y x := by
  rw [distRatio_def, distRatio_def, dist_comm, min_comm]

end BoundaryAndDistRatio

/-! ### Curvature-`(-1)` Poincaré distance on the open unit ball -/

section PoincareBallDist

open scoped ComplexConjugate

/-- The curvature-$(-1)$ Poincaré hyperbolic distance
$\rho(x, y) = 2\,\mathrm{arsinh}(\mathrm{dist}(x, y) / \sqrt{(1 - \|x\|^2)(1 - \|y\|^2)})$ on the
open unit ball of a seminormed group $E$. -/
@[expose]
noncomputable def poincareBallDist {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  2 * Real.arsinh (dist x y / √((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)))

/-- Definitional unfolding of `Papers.«arxiv-1008.4254».poincareBallDist`. -/
theorem poincareBallDist_def {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    poincareBallDist x y = 2 * Real.arsinh (dist x y / √((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := rfl

private lemma hyperbolicDist_eq_arsinh {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    TauCeti.hyperbolicDist z w =
      Real.arsinh (dist z w / √((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) := by
  have hmem : TauCeti.pseudoHyperbolicExpr z w ∈ Set.Ioo (-1 : ℝ) 1 :=
    TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hz hw
  have hden_pos : 0 < ‖(1 : ℂ) - conj w * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hdefect := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
  have hcx := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hcy := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  rw [← Real.arsinh_sinh (TauCeti.hyperbolicDist z w), TauCeti.hyperbolicDist_def,
    Real.sinh_artanh hmem, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, dist_eq_norm]
  congr 1
  have h1_sub : 1 - (‖z - w‖ / ‖(1 : ℂ) - conj w * z‖) ^ 2 =
      ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - conj w * z‖ ^ 2 := by
    rw [div_pow, one_sub_div (by positivity), hdefect]
  rw [h1_sub, Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le,
    div_div_div_cancel_right₀ hden_pos.ne']

/-- On the complex open unit disc, `Papers.«arxiv-1008.4254».poincareBallDist` is twice
`TauCeti.hyperbolicDist`. -/
theorem poincareBallDist_complex_eq_two_mul_hyperbolicDist {z w : ℂ} (hz : z ∈ Metric.ball 0 1)
    (hw : w ∈ Metric.ball 0 1) : poincareBallDist z w = 2 * TauCeti.hyperbolicDist z w := by
  rw [poincareBallDist_def,
    hyperbolicDist_eq_arsinh (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw)]

/-- From the origin to any point $z$ with $\|z\| < 1$,
$\rho(0, z) = 2\,\mathrm{artanh}\|z\|$. -/
theorem poincareBallDist_zero_left_eq_two_mul_artanh {E : Type*} [SeminormedAddCommGroup E]
    {z : E} (hz : ‖z‖ < 1) : poincareBallDist (0 : E) z = 2 * Real.artanh ‖z‖ := by
  have hmem : ‖z‖ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg z], hz⟩
  rw [poincareBallDist_def, dist_zero_left, norm_zero, zero_pow two_ne_zero, sub_zero, one_mul,
    ← Real.sinh_artanh hmem, Real.arsinh_sinh]

/-- Logarithmic formula for the curvature-$(-1)$ Poincaré distance from the origin: for
$\|z\| < 1$, $\rho(0, z) = \log((1 + \|z\|) / (1 - \|z\|))$. -/
theorem poincareBallDist_zero_left {E : Type*} [SeminormedAddCommGroup E] {z : E} (hz : ‖z‖ < 1) :
    poincareBallDist (0 : E) z = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hmem : ‖z‖ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg z], hz.le⟩
  rw [poincareBallDist_zero_left_eq_two_mul_artanh hz, Real.artanh_eq_half_log hmem]
  ring

/-- Radial rotational invariance from the origin in $\mathbb{C}$: for $\|z\| < 1$,
$\rho(0, \|z\|) = \rho(0, z)$. -/
@[simp, grind =]
theorem poincareBallDist_zero_ofReal_norm {z : ℂ} (hz : ‖z‖ < 1) :
    poincareBallDist (0 : ℂ) (‖z‖ : ℂ) = poincareBallDist (0 : ℂ) z := by
  have hnorm : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by simp
  rw [poincareBallDist_zero_left_eq_two_mul_artanh (hnorm.trans_lt hz),
    poincareBallDist_zero_left_eq_two_mul_artanh hz, hnorm]

end PoincareBallDist

end Papers.arxiv_1008_4254
