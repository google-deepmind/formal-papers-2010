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

public import Papers.arxiv_1008_4254.AngularDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1008_4254.Defs

/-!
# Majorization by Two-Exponent Radial Maps and Mutual Non-Dominance of Angular Bounds

Majorization of Maligranda's $p$-angular distance $\alpha_p(x, y)$ by the two-exponent radial map
$\mathcal{A}_{p, 1 / p}$ for $p \in (0, 1)$, together with systematic comparison of the five upper
bounds $M$, $D$, $B$, $K$, and Eq. (4.9) (Corollary 4.8) for Barkat A. Bhayo, Vladimir Božin,
David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions* (`arXiv:1008.4254v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».pAngularDist_le_norm_radialTwoExp_sub`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_norm_radialTwoExp_sub_euclidean`: for $p \in (0, 1)$
  and all vectors $x, y$ in a real inner product space (in particular `EuclideanSpace ℝ (Fin n)`),
  $\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\|$.
- `Papers.«arxiv-1008.4254».maligrandaBound`, `Papers.«arxiv-1008.4254».dragomirBound`,
  `Papers.«arxiv-1008.4254».bystromBound`, `Papers.«arxiv-1008.4254».kalajRadialBound`,
  `Papers.«arxiv-1008.4254».inversionHolderBound`: the five upper-bound functionals $M$, $D$, $B$,
  $K$, and Eq. (4.9) (Corollary 4.8) on $\alpha_p(x, y)$, together with their definitional
  unfoldings, reflexivity and symmetry properties, and upper-bound bridges from `pAngularDist`.
- `Papers.«arxiv-1008.4254».exists_kalajRadialBound_lt_min_complex`,
  `Papers.«arxiv-1008.4254».exists_dragomirBound_lt_min_complex`,
  `Papers.«arxiv-1008.4254».exists_bystromBound_lt_min_complex`,
  `Papers.«arxiv-1008.4254».exists_maligrandaBound_lt_min_complex` (and `*_euclidean` lifts for
  $n \ge 2$): mutual non-dominance of $K$, $D$, $B$, and $M$ at $p = 1 / 2$.
- `Papers.«arxiv-1008.4254».exists_maligrandaBound_lt_min_ext_complex`,
  `Papers.«arxiv-1008.4254».exists_inversionHolderBound_lt_min_ext_complex`,
  `Papers.«arxiv-1008.4254».exists_dragomirBound_lt_min_ext_complex` (and `*_euclidean` lifts for
  $n \ge 2$): mutual non-dominance of $M$, Eq. (4.9), and $D$ outside the open unit ball at
  $p = -3 / 5$.
- `Papers.«arxiv-1008.4254».bystromBound_lt_kalajRadialBound_at_sample_pair_one`,
  `Papers.«arxiv-1008.4254».not_kalajRadialBound_lt_min_at_sample_pair_one`,
  `Papers.«arxiv-1008.4254».bystromBound_lt_dragomirBound_at_sample_pair_two`,
  `Papers.«arxiv-1008.4254».not_dragomirBound_lt_min_at_sample_pair_two`,
  `Papers.«arxiv-1008.4254».inversionHolderBound_lt_maligrandaBound_at_ext_sample_pair_one`,
  `Papers.«arxiv-1008.4254».not_maligrandaBound_lt_min_at_ext_sample_pair_one`: evaluation of the
  printed first-row sample pairs where transposed table columns reverse the stated ordering.

## Source correspondence

Read against `main.tex` (`arXiv:1008.4254v1`):
- Theorem 1.7 (first inequality, Eq. (1.8)) and Section 5.1 proof:
  `pAngularDist_le_norm_radialTwoExp_sub`, `pAngularDist_le_norm_radialTwoExp_sub_euclidean`.
- Theorems 1.2–1.4, Theorem 1.6, Corollary 4.8 / Eq. (4.9), and Section 5.2: `maligrandaBound`,
  `dragomirBound`, `bystromBound`, `kalajRadialBound`, `inversionHolderBound`,
  `pAngularDist_le_maligrandaBound`, `pAngularDist_le_dragomirBound`,
  `pAngularDist_le_bystromBound`.
- Section 5.2 (Tables 1–4, $p = 0.5$): `exists_kalajRadialBound_lt_min_complex`,
  `exists_kalajRadialBound_lt_min_euclidean`, `exists_dragomirBound_lt_min_complex`,
  `exists_dragomirBound_lt_min_euclidean`, `exists_bystromBound_lt_min_complex`,
  `exists_bystromBound_lt_min_euclidean`, `exists_maligrandaBound_lt_min_complex`,
  `exists_maligrandaBound_lt_min_euclidean`.
- Section 5.2 (Tables 5–7, $p = -0.6$ on $\mathbb{R}^n \setminus \mathbb{B}^n$):
  `exists_maligrandaBound_lt_min_ext_complex`, `exists_maligrandaBound_lt_min_ext_euclidean`,
  `exists_inversionHolderBound_lt_min_ext_complex`,
  `exists_inversionHolderBound_lt_min_ext_euclidean`, `exists_dragomirBound_lt_min_ext_complex`,
  `exists_dragomirBound_lt_min_ext_euclidean`.

## Formalization notes

The qualitative conclusions of Section 5.2 — that each of $(M, D, B, K)$ at $p = 1 / 2$ and each
of $(M, \text{(4.9)}, D)$ on $\mathbb{R}^n \setminus \mathbb{B}^n$ at $p = -3 / 5$ can be strictly
smaller than the minimum of the remaining bounds — hold unconditionally and are proved via explicit
complex and Euclidean witnesses above. In three printed numerical tables of `arXiv:1008.4254v1`,
however, transposed column labels reverse the stated ordering at the printed sample points:
- In Table 1 Row 1 ($x_1 = -2 - 2.65 i$, $y_1 = 2.65 - 2.65 i$, $p = 0.5$), the printed columns for
  $D$ and $K$ were transposed ($K \approx 143.4290$, $D \approx 2.6591$, and $B \approx 3.0496 < K$;
  see `not_kalajRadialBound_lt_min_at_sample_pair_one`).
- In Table 2 Row 1 ($x_1 = 0.80 - 0.50 i$, $y_1 = -1.80 + 1.45 i$, $p = 0.5$), the printed columns
  for $B$ and $D$ were transposed ($D \approx 3.6968$ and $B \approx 2.5495 < D$; see
  `not_dragomirBound_lt_min_at_sample_pair_two`).
- In Table 5 Row 1 ($x_1 = 2.25 + 2.45 i$, $y_1 = -0.01 + 2.95 i$, $p = -0.6$), the inversion
  Hölder bound Eq. (4.9) $\approx 0.5547$ is strictly smaller than $M \approx 0.9453$ (see
  `not_maligrandaBound_lt_min_at_ext_sample_pair_one`). See `Papers/arxiv-1008.4254/README.md`
  (`## Formalization Notes`).
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1008_4254

/-! ### Section 1: Majorization of `\alpha_p` by `\mathcal{A}_{p, 1 / p}` -/

section Majorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of increments of $t \mapsto t^{1 / p} - t^p$ on $[1, \infty)$ for $p \in (0, 1)$:
for $1 \le r \le R$, $R^p - r^p \le R^{1 / p} - r^{1 / p}$. -/
private lemma rpow_sub_rpow_le_inv {p r R : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hr1 : 1 ≤ r) (hrR : r ≤ R) :
    R ^ p - r ^ p ≤ R ^ (1 / p) - r ^ (1 / p) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hp_le_inv : p ≤ 1 / p := hp.2.le.trans (one_lt_one_div hp.1 hp.2).le
  set q := R / r
  have hq1 : 1 ≤ q := (one_le_div hr_pos).mpr hrR
  have hrq : r * q = R := mul_div_cancel₀ R hr_pos.ne'
  have hqp_ge : 1 ≤ q ^ p := one_le_rpow hq1 hp.1.le
  have hq_le : q ^ p - 1 ≤ q ^ (1 / p) - 1 :=
    sub_le_sub_right (rpow_le_rpow_of_exponent_le hq1 hp_le_inv) 1
  have hr_le : r ^ p ≤ r ^ (1 / p) := rpow_le_rpow_of_exponent_le hr1 hp_le_inv
  have hmul : r ^ p * (q ^ p - 1) ≤ r ^ (1 / p) * (q ^ (1 / p) - 1) :=
    mul_le_mul hr_le hq_le (sub_nonneg.mpr hqp_ge) (rpow_nonneg hr_pos.le _)
  have hlhs : r ^ p * (q ^ p - 1) = R ^ p - r ^ p := by
    rw [mul_sub, mul_one, ← mul_rpow hr_pos.le ( zero_le_one.trans hq1), hrq]
  have hrhs : r ^ (1 / p) * (q ^ (1 / p) - 1) = R ^ (1 / p) - r ^ (1 / p) := by
    rw [mul_sub, mul_one, ← mul_rpow hr_pos.le (zero_le_one.trans hq1), hrq]
  linarith

/-- Ordered nonzero case of `pAngularDist_le_norm_radialTwoExp_sub`. -/
private lemma pAngularDist_le_norm_radialTwoExp_sub_ordered {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (hle : ‖u‖ ≤ ‖v‖) :
    pAngularDist p u v ≤ ‖radialTwoExp p (1 / p) u - radialTwoExp p (1 / p) v‖ := by
  have hp_pos : 0 < p := hp.1
  have hinv_gt : 1 < 1 / p := one_lt_one_div hp.1 hp.2
  have hp_le_inv : p ≤ 1 / p := hp.2.le.trans hinv_gt.le
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := hu_pos.trans_le hle
  rcases le_or_gt ‖v‖ 1 with hv1 | hv1
  · -- Case `‖u‖ ≤ ‖v‖ ≤ 1`: exact equality.
    have hu1 : ‖u‖ ≤ 1 := hle.trans hv1
    rw [pAngularDist_def, radialPow_def, radialPow_def, radialTwoExp_of_norm_le_one hu1,
      radialTwoExp_of_norm_le_one hv1]
  · -- `1 < ‖v‖`; split on `‖u‖ ≤ 1` vs. `1 < ‖u‖`.
    set r := ‖u‖
    set R := ‖v‖
    set s := ⟪u, v⟫
    have hs_le : s ≤ r * R := real_inner_le_norm u v
    have hlhs_sq : pAngularDist p u v ^ 2 =
        (r ^ p) ^ 2 + (R ^ p) ^ 2 - 2 * (r ^ (p - 1) * (R ^ (p - 1) * s)) := by
      rw [pAngularDist_def, norm_sub_sq_real, norm_radialPow_of_ne_zero p hu,
        norm_radialPow_of_ne_zero p hv, radialPow_def, radialPow_def,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hr_mul : r ^ (p - 1) * r = r ^ p := by
      rw [← rpow_add_one hu_pos.ne', sub_add_cancel]
    have hR_mul_p : R ^ (p - 1) * R = R ^ p := by
      rw [← rpow_add_one hv_pos.ne', sub_add_cancel]
    have hR_mul_inv : R ^ (1 / p - 1) * R = R ^ (1 / p) := by
      rw [← rpow_add_one hv_pos.ne', sub_add_cancel]
    have hR_exp_le : R ^ (p - 1) ≤ R ^ (1 / p - 1) :=
      rpow_le_rpow_of_exponent_le hv1.le (sub_le_sub_right hp_le_inv 1)
    rcases le_or_gt ‖u‖ 1 with hu1 | hu1
    · -- Mixed regime `‖u‖ ≤ 1 < ‖v‖`.
      have hrhs_sq : ‖radialTwoExp p (1 / p) u - radialTwoExp p (1 / p) v‖ ^ 2 =
          (r ^ p) ^ 2 + (R ^ (1 / p)) ^ 2 - 2 * (r ^ (p - 1) * (R ^ (1 / p - 1) * s)) := by
        rw [norm_sub_sq_real, norm_radialTwoExp_of_norm_le_one hp_pos hu1,
          norm_radialTwoExp_of_one_le_norm p (1 / p) hv1.le,
          radialTwoExp_of_norm_le_one hu1, radialTwoExp_of_one_lt_norm hv1,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have hcoeff_nonneg : 0 ≤ 2 * r ^ (p - 1) * (R ^ (1 / p - 1) - R ^ (p - 1)) :=
        mul_nonneg (mul_nonneg zero_le_two (rpow_nonneg hu_pos.le _)) (sub_nonneg.mpr hR_exp_le)
      have hinner_bound :
          2 * r ^ (p - 1) * (R ^ (1 / p - 1) - R ^ (p - 1)) * s ≤
            2 * r ^ p * (R ^ (1 / p) - R ^ p) := by
        refine (mul_le_mul_of_nonneg_left hs_le hcoeff_nonneg).trans_eq ?_
        calc
          2 * r ^ (p - 1) * (R ^ (1 / p - 1) - R ^ (p - 1)) * (r * R)
            = 2 * (r ^ (p - 1) * r) * (R ^ (1 / p - 1) * R - R ^ (p - 1) * R) := by ring
          _ = 2 * r ^ p * (R ^ (1 / p) - R ^ p) := by rw [hr_mul, hR_mul_inv, hR_mul_p]
      have hrp_le_one : r ^ p ≤ 1 := rpow_le_one hu_pos.le hu1 hp_pos.le
      have hRp_gt_one : 1 < R ^ p := one_lt_rpow hv1 hp_pos
      have hRinv_gt_one : 1 < R ^ (1 / p) := one_lt_rpow hv1 (zero_lt_one.trans hinv_gt)
      have hR_diff_nonneg : 0 ≤ R ^ (1 / p) - R ^ p :=
        sub_nonneg.mpr (rpow_le_rpow_of_exponent_le hv1.le hp_le_inv)
      have hprod_le :
          2 * r ^ p * (R ^ (1 / p) - R ^ p) ≤ (R ^ (1 / p)) ^ 2 - (R ^ p) ^ 2 := by
        have h1 : 2 * r ^ p ≤ R ^ (1 / p) + R ^ p := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hR_diff_nonneg
        linarith [show (R ^ (1 / p) + R ^ p) * (R ^ (1 / p) - R ^ p) =
          (R ^ (1 / p)) ^ 2 - (R ^ p) ^ 2 by ring]
      have hsq_le : pAngularDist p u v ^ 2 ≤
          ‖radialTwoExp p (1 / p) u - radialTwoExp p (1 / p) v‖ ^ 2 := by
        rw [hlhs_sq, hrhs_sq]
        linarith
      exact (sq_le_sq₀ (pAngularDist_nonneg p u v) (norm_nonneg _)).mp hsq_le
    · -- Exterior regime `1 < ‖u‖ ≤ ‖v‖`.
      have hrhs_sq : ‖radialTwoExp p (1 / p) u - radialTwoExp p (1 / p) v‖ ^ 2 =
          (r ^ (1 / p)) ^ 2 + (R ^ (1 / p)) ^ 2 -
            2 * (r ^ (1 / p - 1) * (R ^ (1 / p - 1) * s)) := by
        rw [norm_sub_sq_real, norm_radialTwoExp_of_one_le_norm p (1 / p) hu1.le,
          norm_radialTwoExp_of_one_le_norm p (1 / p) hv1.le,
          radialTwoExp_of_one_lt_norm hu1, radialTwoExp_of_one_lt_norm hv1,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have hr_mul_inv : r ^ (1 / p - 1) * r = r ^ (1 / p) := by
        rw [← rpow_add_one hu_pos.ne', sub_add_cancel]
      have hr_exp_le : r ^ (p - 1) ≤ r ^ (1 / p - 1) :=
        rpow_le_rpow_of_exponent_le hu1.le (sub_le_sub_right hp_le_inv 1)
      have hprod_exp_le : r ^ (p - 1) * R ^ (p - 1) ≤ r ^ (1 / p - 1) * R ^ (1 / p - 1) :=
        mul_le_mul hr_exp_le hR_exp_le (rpow_nonneg hv_pos.le _) (rpow_nonneg hu_pos.le _)
      have hcoeff_nonneg :
          0 ≤ 2 * (r ^ (1 / p - 1) * R ^ (1 / p - 1) - r ^ (p - 1) * R ^ (p - 1)) :=
        mul_nonneg zero_le_two (sub_nonneg.mpr hprod_exp_le)
      have hinner_bound :
          2 * (r ^ (1 / p - 1) * R ^ (1 / p - 1) - r ^ (p - 1) * R ^ (p - 1)) * s ≤
            2 * (r ^ (1 / p) * R ^ (1 / p) - r ^ p * R ^ p) := by
        refine (mul_le_mul_of_nonneg_left hs_le hcoeff_nonneg).trans_eq ?_
        calc
          2 * (r ^ (1 / p - 1) * R ^ (1 / p - 1) - r ^ (p - 1) * R ^ (p - 1)) * (r * R)
            = 2 * ((r ^ (1 / p - 1) * r) * (R ^ (1 / p - 1) * R) -
                (r ^ (p - 1) * r) * (R ^ (p - 1) * R)) := by ring
          _ = 2 * (r ^ (1 / p) * R ^ (1 / p) - r ^ p * R ^ p) := by
            rw [hr_mul_inv, hR_mul_inv, hr_mul, hR_mul_p]
      have hdiff_le : R ^ p - r ^ p ≤ R ^ (1 / p) - r ^ (1 / p) :=
        rpow_sub_rpow_le_inv hp hu1.le hle
      have hdiff_nonneg : 0 ≤ R ^ p - r ^ p :=
        sub_nonneg.mpr (rpow_le_rpow hu_pos.le hle hp_pos.le)
      have hsq_diff : (R ^ p - r ^ p) ^ 2 ≤ (R ^ (1 / p) - r ^ (1 / p)) ^ 2 :=
        pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
      have hsq_le : pAngularDist p u v ^ 2 ≤
          ‖radialTwoExp p (1 / p) u - radialTwoExp p (1 / p) v‖ ^ 2 := by
        rw [hlhs_sq, hrhs_sq]
        linarith [show (R ^ p - r ^ p) ^ 2 = (r ^ p) ^ 2 + (R ^ p) ^ 2 - 2 * (r ^ p * R ^ p)
          by ring, show (R ^ (1 / p) - r ^ (1 / p)) ^ 2 =
          (r ^ (1 / p)) ^ 2 + (R ^ (1 / p)) ^ 2 - 2 * (r ^ (1 / p) * R ^ (1 / p)) by ring]
      exact (sq_le_sq₀ (pAngularDist_nonneg p u v) (norm_nonneg _)).mp hsq_le

/-- For $p \in (0, 1)$ and all vectors $x, y$ in a real inner product space $E$, Maligranda's
$p$-angular distance is majorized by the Euclidean distance between the images of $x$ and $y$
under the two-exponent radial map $\mathcal{A}_{p, 1 / p}$:
$\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\|$. -/
theorem pAngularDist_le_norm_radialTwoExp_sub {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x y : E) :
    pAngularDist p x y ≤ ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ := by
  have hzero : ∀ z : E,
      pAngularDist p 0 z ≤ ‖radialTwoExp p (1 / p) 0 - radialTwoExp p (1 / p) z‖ := by
    intro z
    rw [pAngularDist_def, radialPow_zero, zero_sub, norm_neg, norm_radialPow_of_pos hp.1,
      radialTwoExp_zero, zero_sub, norm_neg]
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [norm_radialTwoExp_of_norm_le_one hp.1 hz]
    · rw [norm_radialTwoExp_of_one_le_norm p (1 / p) hz.le]
      exact rpow_le_rpow_of_exponent_le hz.le (hp.2.le.trans (one_lt_one_div hp.1 hp.2).le)
  rcases eq_or_ne x 0 with rfl | hx
  · exact hzero y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [pAngularDist_comm, norm_sub_rev]
    exact hzero x
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact pAngularDist_le_norm_radialTwoExp_sub_ordered hp hx hy hxy
  · rw [pAngularDist_comm, norm_sub_rev]
    exact pAngularDist_le_norm_radialTwoExp_sub_ordered hp hy hx hyx

end Majorization

/-- Specialization of `pAngularDist_le_norm_radialTwoExp_sub` to finite-dimensional
Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`): for $p \in (0, 1)$ and all
$x, y \in \mathbb{R}^n$,
$\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\|$. -/
theorem pAngularDist_le_norm_radialTwoExp_sub_euclidean {n : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (x y : EuclideanSpace ℝ (Fin n)) :
    pAngularDist p x y ≤ ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ :=
  pAngularDist_le_norm_radialTwoExp_sub hp x y

/-! ### Section 2: Upper-bound functionals `M`, `D`, `B`, `K`, and `inversionHolderBound` -/

section NormOnlyBoundDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Maligranda's piecewise upper-bound functional $M(p, x, y)$ on the $p$-angular distance
$\alpha_p(x, y)$ across $p < 0$, $p \in [0, 1]$, and $p > 1$. -/
@[expose]
noncomputable def maligrandaBound (p : ℝ) (x y : E) : ℝ :=
  if p < 0 then
    (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖)
  else if p ≤ 1 then
    (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p))
  else
    p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖

/-- Definitional unfolding of `maligrandaBound`. -/
theorem maligrandaBound_def (p : ℝ) (x y : E) :
    maligrandaBound p x y =
      if p < 0 then
        (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖)
      else if p ≤ 1 then
        (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p))
      else
        p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖ := rfl

@[simp, grind =]
theorem maligrandaBound_self (p : ℝ) (x : E) : maligrandaBound p x x = 0 := by
  rw [maligrandaBound_def, sub_self, norm_zero]
  split_ifs <;> simp

/-- Symmetry of `maligrandaBound` in its vector arguments. -/
theorem maligrandaBound_comm (p : ℝ) (x y : E) :
    maligrandaBound p x y = maligrandaBound p y x := by
  rw [maligrandaBound_def, maligrandaBound_def, norm_sub_rev, max_comm ‖x‖ ‖y‖,
    max_comm (‖x‖ ^ p) (‖y‖ ^ p)]

private lemma maligrandaBound_of_neg {p : ℝ} (hp : p < 0) (x y : E) :
    maligrandaBound p x y = (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖) := by
  rw [maligrandaBound_def, ite_eq_left hp]

private lemma maligrandaBound_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x y : E) :
    maligrandaBound p x y = (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p)) := by
  rw [maligrandaBound_def, ite_eq_right (not_lt.mpr hp.1), ite_eq_left hp.2]

/-- Dragomir's piecewise upper-bound functional $D(p, x, y)$ on the $p$-angular distance
$\alpha_p(x, y)$ across $p > 1$, $p \in [0, 1]$, and $p < 0$. -/
@[expose]
noncomputable def dragomirBound (p : ℝ) (x y : E) : ℝ :=
  if 1 < p then
    ‖x - y‖ * max ‖x‖ ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * min ‖x‖ ‖y‖
  else if 0 ≤ p then
    ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
      |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| *
        min (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p))
  else
    ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
      |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| /
        max (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p))

/-- Definitional unfolding of `dragomirBound`. -/
theorem dragomirBound_def (p : ℝ) (x y : E) :
    dragomirBound p x y =
      if 1 < p then
        ‖x - y‖ * max ‖x‖ ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * min ‖x‖ ‖y‖
      else if 0 ≤ p then
        ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
          |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| *
            min (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p))
      else
        ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
          |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| /
            max (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p)) := rfl

@[simp, grind =]
theorem dragomirBound_self (p : ℝ) (x : E) : dragomirBound p x x = 0 := by
  rw [dragomirBound_def, sub_self, norm_zero, sub_self, sub_self, abs_zero]
  split_ifs <;> simp

/-- Symmetry of `dragomirBound` in its vector arguments. -/
theorem dragomirBound_comm (p : ℝ) (x y : E) :
    dragomirBound p x y = dragomirBound p y x := by
  rw [dragomirBound_def, dragomirBound_def, norm_sub_rev, max_comm ‖x‖ ‖y‖, min_comm ‖x‖ ‖y‖,
    abs_sub_comm (‖x‖ ^ (p - 1)) (‖y‖ ^ (p - 1)),
    abs_sub_comm (‖x‖ ^ (1 - p)) (‖y‖ ^ (1 - p)),
    min_comm (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p)),
    max_comm (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p))]

private lemma dragomirBound_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x y : E) :
    dragomirBound p x y =
      ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
        |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| *
          min (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p)) := by
  rw [dragomirBound_def, ite_eq_right (not_lt.mpr hp.2), ite_eq_left hp.1]

private lemma dragomirBound_of_neg {p : ℝ} (hp : p < 0) (x y : E) :
    dragomirBound p x y =
      ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
        |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| /
          max (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p)) := by
  rw [dragomirBound_def, ite_eq_right (not_lt.mpr (hp.le.trans zero_le_one)),
    ite_eq_right (not_le.mpr hp)]

/-- Byström's $(0, 1)$-Hölder upper-bound functional $B(p, x, y) = 2^{1 - p} \|x - y\|^p$. -/
@[expose]
noncomputable def bystromBound (p : ℝ) (x y : E) : ℝ :=
  2 ^ (1 - p) * ‖x - y‖ ^ p

/-- Definitional unfolding of `bystromBound`. -/
theorem bystromBound_def (p : ℝ) (x y : E) :
    bystromBound p x y = 2 ^ (1 - p) * ‖x - y‖ ^ p := rfl

@[simp, grind =]
theorem bystromBound_self {p : ℝ} (hp : p ≠ 0) (x : E) : bystromBound p x x = 0 := by
  rw [bystromBound_def, sub_self, norm_zero, zero_rpow hp, mul_zero]

/-- Symmetry of `bystromBound` in its vector arguments. -/
theorem bystromBound_comm (p : ℝ) (x y : E) : bystromBound p x y = bystromBound p y x := by
  rw [bystromBound_def, bystromBound_def, norm_sub_rev]

/-- Inversion Hölder upper-bound functional
$2^{1 + p} \|x - y\|^{-p} / (\|x\| \|y\|)^{-p}$ for negative exponents $p < 0$ (corresponding to
quasiconformal dilatation $K = -1 / p \ge 1$ outside the open unit ball). -/
@[expose]
noncomputable def inversionHolderBound (p : ℝ) (x y : E) : ℝ :=
  2 ^ (1 + p) * ‖x - y‖ ^ (-p) / (‖x‖ * ‖y‖) ^ (-p)

/-- Definitional unfolding of `inversionHolderBound`. -/
theorem inversionHolderBound_def (p : ℝ) (x y : E) :
    inversionHolderBound p x y = 2 ^ (1 + p) * ‖x - y‖ ^ (-p) / (‖x‖ * ‖y‖) ^ (-p) := rfl

@[simp, grind =]
theorem inversionHolderBound_self {p : ℝ} (hp : p ≠ 0) (x : E) :
    inversionHolderBound p x x = 0 := by
  rw [inversionHolderBound_def, sub_self, norm_zero, zero_rpow (neg_ne_zero.mpr hp), mul_zero,
    zero_div]

/-- Symmetry of `inversionHolderBound` in its vector arguments. -/
theorem inversionHolderBound_comm (p : ℝ) (x y : E) :
    inversionHolderBound p x y = inversionHolderBound p y x := by
  rw [inversionHolderBound_def, inversionHolderBound_def, norm_sub_rev, mul_comm ‖x‖ ‖y‖]

end NormOnlyBoundDefs

section RadialBoundDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial ray distortion upper-bound functional $K(p, x, y)$ obtained by ordering $(x, y)$ by norm
and comparing $\mathcal{A}_{p, 1 / p}$ along the positive ray through the smaller-norm vector. -/
@[expose]
noncomputable def kalajRadialBound (p : ℝ) (x y : E) : ℝ :=
  if ‖x‖ ≤ ‖y‖ then
    (2 / (3 ^ p - 1)) *
      ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖
  else
    (2 / (3 ^ p - 1)) *
      ‖radialTwoExp p (1 / p) y - radialTwoExp p (1 / p) (radialRayPoint y x)‖

/-- Definitional unfolding of `kalajRadialBound`. -/
theorem kalajRadialBound_def (p : ℝ) (x y : E) :
    kalajRadialBound p x y =
      if ‖x‖ ≤ ‖y‖ then
        (2 / (3 ^ p - 1)) *
          ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖
      else
        (2 / (3 ^ p - 1)) *
          ‖radialTwoExp p (1 / p) y - radialTwoExp p (1 / p) (radialRayPoint y x)‖ := rfl

/-- Ordered branch of `kalajRadialBound` when $\|x\| \le \|y\|$. -/
theorem kalajRadialBound_of_norm_le (p : ℝ) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    kalajRadialBound p x y =
      (2 / (3 ^ p - 1)) *
        ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖ :=
  ite_eq_left h

end RadialBoundDefs

section BoundBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem kalajRadialBound_self (p : ℝ) (x : E) : kalajRadialBound p x x = 0 := by
  rw [kalajRadialBound_of_norm_le p le_rfl]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialRayPoint_def, smul_zero, sub_self, norm_zero, mul_zero]
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [radialRayPoint_def, sub_self, norm_zero, add_zero, div_self hnorm, one_smul, sub_self,
      norm_zero, mul_zero]

/-- For nonzero vectors $x, y \in E$ and every $p \in \mathbb{R}$, Maligranda's functional
`maligrandaBound` upper-bounds `pAngularDist`. -/
theorem pAngularDist_le_maligrandaBound (p : ℝ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤ maligrandaBound p x y := by
  rw [maligrandaBound_def]
  split_ifs with hp0 hp1
  · exact pAngularDist_le_maligranda_of_neg hp0 hx hy
  · exact pAngularDist_le_maligranda_of_mem_Icc ⟨not_lt.mp hp0, hp1⟩ hx hy
  · exact pAngularDist_le_maligranda_of_one_lt (lt_of_not_ge hp1) x y

/-- For nonzero vectors $x, y \in E$ and every $p \in \mathbb{R}$, Dragomir's functional
`dragomirBound` upper-bounds `pAngularDist`. -/
theorem pAngularDist_le_dragomirBound (p : ℝ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤ dragomirBound p x y := by
  rw [dragomirBound_def]
  split_ifs with hp1 hp0
  · exact pAngularDist_le_dragomir_of_one_lt hp1 x y
  · exact pAngularDist_le_dragomir_of_mem_Icc ⟨hp0, not_lt.mp hp1⟩ hx hy
  · exact pAngularDist_le_dragomir_of_neg (lt_of_not_ge hp0) hx hy

end BoundBridges

/-- On a real inner product space, Byström's functional `bystromBound` upper-bounds
`pAngularDist` for all $p \in (0, 1)$ and all $x, y \in E$. -/
theorem pAngularDist_le_bystromBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x y : E) :
    pAngularDist p x y ≤ bystromBound p x y :=
  pAngularDist_le_bystrom hp x y

/-! ### Section 3: Linear-isometry invariance and radial evaluation helpers -/

section Helpers

section LinearIsometryInvariance

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma map_radialTwoExp_linearIsometry (f : E →ₗᵢ[ℝ] F) (a b : ℝ) (x : E) :
    radialTwoExp a b (f x) = f (radialTwoExp a b x) := by
  rw [radialTwoExp_def, radialTwoExp_def, f.norm_map]
  split_ifs <;> exact (f.map_smul _ x).symm

private lemma map_radialRayPoint_linearIsometry (f : E →ₗᵢ[ℝ] F) (x y : E) :
    radialRayPoint (f x) (f y) = f (radialRayPoint x y) := by
  rw [radialRayPoint_def, radialRayPoint_def, f.norm_map, ← f.map_sub, f.norm_map, f.map_smul]

private lemma maligrandaBound_map_linearIsometry (f : E →ₗᵢ[ℝ] F) (p : ℝ) (x y : E) :
    maligrandaBound p (f x) (f y) = maligrandaBound p x y := by
  rw [maligrandaBound_def, maligrandaBound_def, ← f.map_sub, f.norm_map, f.norm_map, f.norm_map]

private lemma dragomirBound_map_linearIsometry (f : E →ₗᵢ[ℝ] F) (p : ℝ) (x y : E) :
    dragomirBound p (f x) (f y) = dragomirBound p x y := by
  rw [dragomirBound_def, dragomirBound_def, ← f.map_sub, f.norm_map, f.norm_map, f.norm_map]

private lemma bystromBound_map_linearIsometry (f : E →ₗᵢ[ℝ] F) (p : ℝ) (x y : E) :
    bystromBound p (f x) (f y) = bystromBound p x y := by
  rw [bystromBound_def, bystromBound_def, ← f.map_sub, f.norm_map]

private lemma kalajRadialBound_map_linearIsometry (f : E →ₗᵢ[ℝ] F) (p : ℝ) (x y : E) :
    kalajRadialBound p (f x) (f y) = kalajRadialBound p x y := by
  rw [kalajRadialBound_def, kalajRadialBound_def, f.norm_map, f.norm_map,
    map_radialTwoExp_linearIsometry, map_radialRayPoint_linearIsometry,
    map_radialTwoExp_linearIsometry, ← f.map_sub, f.norm_map,
    map_radialTwoExp_linearIsometry, map_radialRayPoint_linearIsometry,
    map_radialTwoExp_linearIsometry, ← f.map_sub, f.norm_map]

private lemma inversionHolderBound_map_linearIsometry (f : E →ₗᵢ[ℝ] F) (p : ℝ) (x y : E) :
    inversionHolderBound p (f x) (f y) = inversionHolderBound p x y := by
  rw [inversionHolderBound_def, inversionHolderBound_def, ← f.map_sub, f.norm_map, f.norm_map,
    f.norm_map]

end LinearIsometryInvariance

private lemma complex_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Canonical real-linear isometric embedding $\mathbb{C} \hookrightarrow \mathbb{R}^n$ into the
first two coordinates of `EuclideanSpace ℝ (Fin n)` for $n \ge 2$. -/
private noncomputable def complexToEuclidean {n : ℕ} (hn : 2 ≤ n) :
    ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun i : Fin n ↦
    if (i : ℕ) = 0 then z.re else if (i : ℕ) = 1 then z.im else 0
  map_add' z w := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' z := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
    have hsq : ‖(WithLp.toLp 2 fun i : Fin n ↦
        if (i : ℕ) = 0 then z.re else if (i : ℕ) = 1 then z.im else 0)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add i₀ i₁ hi]
      · simp only [i₀, i₁, ↓reduceIte, Nat.one_ne_zero, Real.norm_eq_abs, sq_abs]
        exact (complex_norm_sq z).symm
      · rintro i ⟨hi₀, hi₁⟩
        have h0 : (i : ℕ) ≠ 0 := fun h ↦ hi₀ (Fin.ext h)
        have h1 : (i : ℕ) ≠ 1 := fun h ↦ hi₁ (Fin.ext h)
        simp [h0, h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Along a common positive ray through $x \ne 0$, the distance between $\mathcal{A}_{a, b}(x)$ and
$\mathcal{A}_{a, b}(\mathrm{radialRayPoint}\;x\;y)$ equals the difference of their norms for
$a, b > 0$. -/
private lemma norm_radialTwoExp_sub_radialRayPoint_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : E} (hx : x ≠ 0) :
    ‖radialTwoExp a b x - radialTwoExp a b (radialRayPoint x y)‖ =
      ‖radialTwoExp a b (radialRayPoint x y)‖ - ‖radialTwoExp a b x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hunit_apply :
      ∀ {w : E}, w ≠ 0 → radialTwoExp a b w = ‖radialTwoExp a b w‖ • (‖w‖⁻¹ • w) := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rcases lt_or_ge ‖w‖ 1 with hlt | hge
    · rw [norm_radialTwoExp_of_norm_lt_one ha hlt, radialTwoExp_of_norm_lt_one hlt, smul_smul,
        ← rpow_neg_one, ← rpow_add hw_pos, sub_eq_add_neg]
    · rw [norm_radialTwoExp_of_one_le_norm a b hge, radialTwoExp_of_one_le_norm hge, smul_smul,
        ← rpow_neg_one, ← rpow_add hw_pos, sub_eq_add_neg]
  set z := radialRayPoint x y
  have hz_norm : ‖z‖ = ‖x‖ + ‖x - y‖ := norm_radialRayPoint hx
  have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg (x - y)]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_unit : ‖z‖⁻¹ • z = u := by
    change ‖radialRayPoint x y‖⁻¹ • radialRayPoint x y = u
    rw [norm_radialRayPoint hx, radialRayPoint_eq_smul hx, inv_smul_smul₀ (by linarith)]
  have hdiff : radialTwoExp a b x - radialTwoExp a b z =
      (‖radialTwoExp a b x‖ - ‖radialTwoExp a b z‖) • u := by
    conv_lhs => rw [hunit_apply hx, hunit_apply hz_ne]
    rw [hz_unit, ← sub_smul]
  have hle_norm : ‖radialTwoExp a b x‖ ≤ ‖radialTwoExp a b z‖ := by
    have hxz : ‖x‖ ≤ ‖z‖ := norm_left_le_norm_radialRayPoint x y
    rcases le_or_gt ‖z‖ 1 with hz1 | hz1
    · rw [norm_radialTwoExp_of_norm_le_one ha (hxz.trans hz1),
        norm_radialTwoExp_of_norm_le_one ha hz1]
      exact rpow_le_rpow hx_pos.le hxz ha.le
    · rcases le_or_gt ‖x‖ 1 with hx1 | hx1
      · rw [norm_radialTwoExp_of_norm_le_one ha hx1,
          norm_radialTwoExp_of_one_le_norm a b hz1.le]
        exact (rpow_le_one hx_pos.le hx1 ha.le).trans (one_le_rpow hz1.le hb.le)
      · rw [norm_radialTwoExp_of_one_le_norm a b hx1.le,
          norm_radialTwoExp_of_one_le_norm a b hz1.le]
        exact rpow_le_rpow hx_pos.le hxz hb.le
  rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle_norm)]

/-- Exact formula for `kalajRadialBound (1 / 2) x y` when $0 < \|x\| \le \|y\|$ and
$\|x\| + \|x - y\| \le 1$. -/
private lemma kalajRadialBound_half_of_sum_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hx : x ≠ 0) (hle : ‖x‖ ≤ ‖y‖)
    (hsum : ‖x‖ + ‖x - y‖ ≤ 1) :
    kalajRadialBound (1 / 2) x y =
      (2 / (3 ^ (1 / 2 : ℝ) - 1)) *
        ((‖x‖ + ‖x - y‖) ^ (1 / 2 : ℝ) - ‖x‖ ^ (1 / 2 : ℝ)) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hinv : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
  have hx1 : ‖x‖ ≤ 1 := by linarith [norm_nonneg (x - y)]
  have hz1 : ‖radialRayPoint x y‖ ≤ 1 := (norm_radialRayPoint hx).trans_le hsum
  rw [kalajRadialBound_of_norm_le (1 / 2) hle,
    norm_radialTwoExp_sub_radialRayPoint_of_pos hp hinv hx,
    norm_radialTwoExp_of_norm_le_one hp hz1, norm_radialTwoExp_of_norm_le_one hp hx1,
    norm_radialRayPoint hx]

/-- Exact formula for `kalajRadialBound (1 / 2) x y` when $1 \le \|x\| \le \|y\|$. -/
private lemma kalajRadialBound_half_of_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hx1 : 1 ≤ ‖x‖) (hle : ‖x‖ ≤ ‖y‖) :
    kalajRadialBound (1 / 2) x y =
      (2 / (3 ^ (1 / 2 : ℝ) - 1)) * (‖x - y‖ * (2 * ‖x‖ + ‖x - y‖)) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hx1).ne'
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hinv_eq : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have hinv : (0 : ℝ) < 1 / (1 / 2 : ℝ) := by norm_num
  have hz1 : 1 ≤ ‖radialRayPoint x y‖ := hx1.trans (norm_left_le_norm_radialRayPoint x y)
  rw [kalajRadialBound_of_norm_le (1 / 2) hle,
    norm_radialTwoExp_sub_radialRayPoint_of_pos hp hinv hx,
    norm_radialTwoExp_of_one_le_norm _ _ hz1, norm_radialTwoExp_of_one_le_norm _ _ hx1,
    norm_radialRayPoint hx, hinv_eq, rpow_two, rpow_two]
  ring

private lemma three_rpow_half_mem_Ioo : (3 : ℝ) ^ (1 / 2 : ℝ) ∈ Set.Ioo 1 2 := by
  refine ⟨one_lt_rpow (by norm_num) (by norm_num), ?_⟩
  have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← rpow_two, ← rpow_mul (by norm_num)]
    norm_num
  exact (sq_lt_sq₀ (rpow_nonneg (by norm_num) _) (by norm_num)).mp hsq

/-- Lower bound on `kalajRadialBound (1 / 2) x y` when $1 \le \|x\| \le \|y\|$ and $x \ne y$. -/
private lemma mul_lt_kalajRadialBound_half_of_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hx1 : 1 ≤ ‖x‖) (hle : ‖x‖ ≤ ‖y‖) (hxy : x ≠ y) :
    ‖x - y‖ * (2 * ‖x‖ + ‖x - y‖) < kalajRadialBound (1 / 2) x y := by
  obtain ⟨h3_gt, h3_lt⟩ := three_rpow_half_mem_Ioo
  have hden_pos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) - 1 := by linarith
  have hfac_gt : 1 < 2 / ((3 : ℝ) ^ (1 / 2 : ℝ) - 1) := (one_lt_div hden_pos).mpr (by linarith)
  have hprod_pos : 0 < ‖x - y‖ * (2 * ‖x‖ + ‖x - y‖) := by
    have hd : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    positivity
  rw [kalajRadialBound_half_of_one_le hx1 hle]
  exact lt_mul_of_one_lt_left hprod_pos hfac_gt

private lemma sq_rpow_half {c : ℝ} (hc : 0 ≤ c) : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
  rw [← rpow_two, ← rpow_mul hc]
  norm_num

private lemma rpow_half_eq_sqrt (c : ℝ) : c ^ (1 / 2 : ℝ) = √c :=
  (Real.sqrt_eq_rpow c).symm

private lemma pow_five_rpow_div_five {c : ℝ} (hc : 0 < c) (k : ℤ) :
    (c ^ 5) ^ ((k : ℝ) / 5) = c ^ k := by
  rw [← rpow_natCast c 5, ← rpow_mul hc.le, show (5 : ℕ) * ((k : ℝ) / 5) = (k : ℝ) by ring,
    rpow_intCast]

private lemma rpow_div_five_pow_five {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (c ^ ((k : ℝ) / 5)) ^ 5 = c ^ k := by
  rw [← rpow_natCast _ 5, ← rpow_mul hc, show ((k : ℝ) / 5) * (5 : ℕ) = (k : ℝ) by ring,
    rpow_natCast]

private lemma complex_norm_eq_of_sq {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : z.re ^ 2 + z.im ^ 2 = c ^ 2) : ‖z‖ = c :=
  (sq_eq_sq₀ (norm_nonneg z) hc).mp ((complex_norm_sq z).trans h)

private lemma complex_norm_lt_of_sq {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : z.re ^ 2 + z.im ^ 2 < c ^ 2) : ‖z‖ < c :=
  (sq_lt_sq₀ (norm_nonneg z) hc).mp ((complex_norm_sq z).trans_lt h)

private lemma complex_le_norm_of_sq {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : c ≤ ‖z‖ :=
  (sq_le_sq₀ hc (norm_nonneg z)).mp (h.trans_eq (complex_norm_sq z).symm)

end Helpers

/-! ### Section 4: Mutual non-dominance of `(M, D, B, K)` at `p = 1 / 2` -/

/-- At $p = 1 / 2$ in $\mathbb{C}$, there exist nonzero distinct points $x, y \in \mathbb{C}$ for
which $K(1 / 2, x, y) < \min\{B(1 / 2, x, y), D(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_kalajRadialBound_lt_min_complex :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      kalajRadialBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (dragomirBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  let x : ℂ := 9 / 100
  let y : ℂ := 9 / 200 + ((√943 / 200 : ℝ) : ℂ) * Complex.I
  have hx_norm : ‖x‖ = 9 / 100 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x]
  have hy_norm : ‖y‖ = 4 / 25 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 943)]
    norm_num
  have hxy_norm : ‖x - y‖ = 4 / 25 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 943)]
    norm_num
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  refine ⟨x, y, hx_ne, hy_ne, hxy, ?_⟩
  have hle : ‖x‖ ≤ ‖y‖ := by linarith
  have hsum : ‖x‖ + ‖x - y‖ ≤ 1 := by linarith
  have hr9 : (9 / 100 : ℝ) ^ (1 / 2 : ℝ) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hr4 : (4 / 25 : ℝ) ^ (1 / 2 : ℝ) = 2 / 5 := by
    rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hr25 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hK : kalajRadialBound (1 / 2) x y = (√3 + 1) / 5 := by
    have h3_ne : √3 - 1 ≠ 0 := by
      rw [← rpow_half_eq_sqrt 3]
      linarith [three_rpow_half_mem_Ioo.1]
    rw [kalajRadialBound_half_of_sum_le_one hx_ne hle hsum, hx_norm, hxy_norm,
      show (9 / 100 : ℝ) + 4 / 25 = 1 / 4 by norm_num, hr25, hr9, rpow_half_eq_sqrt 3]
    field_simp [h3_ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hB : bystromBound (1 / 2) x y = 2 * √2 / 5 := by
    rw [bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr4,
      rpow_half_eq_sqrt 2]
    ring
  have hM : maligrandaBound (1 / 2) x y = 3 / 5 := by
    rw [maligrandaBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show max (9 / 100 : ℝ) (4 / 25) = 4 / 25 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr4]
    norm_num
  have hD : dragomirBound (1 / 2) x y = 73 / 120 := by
    rw [dragomirBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show min (9 / 100 : ℝ) (4 / 25) = 9 / 100 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr9, hr4]
    norm_num
  have hKB : (√3 + 1) / 5 < 2 * √2 / 5 := by
    have hsq : (√3 + 1) ^ 2 < (2 * √2) ^ 2 := by
      have hsqrt3_lt : √3 < 2 := by
        rw [← rpow_half_eq_sqrt 3]
        exact three_rpow_half_mem_Ioo.2
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlt := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
    linarith
  have hBM : 2 * √2 / 5 < 3 / 5 := by
    have hsq : (2 * √2) ^ 2 < (3 : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlt := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
    linarith
  rw [hK, hB, hD, hM, lt_min_iff, lt_min_iff]
  exact ⟨hKB, by linarith, by linarith⟩

/-- At $p = 1 / 2$ in $\mathbb{C}$, there exist nonzero distinct points $x, y \in \mathbb{C}$ for
which $D(1 / 2, x, y) < \min\{B(1 / 2, x, y), K(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_dragomirBound_lt_min_complex :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      dragomirBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (kalajRadialBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  let x : ℂ := 4
  let y : ℂ := 4 * Complex.I
  have hx_norm : ‖x‖ = 4 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x]
  have hy_norm : ‖y‖ = 4 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y]
  have hxy_norm : ‖x - y‖ = 4 * √2 := by
    refine complex_norm_eq_of_sq (by positivity) ?_
    simp [x, y, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; positivity))
  refine ⟨x, y, hx_ne, hy_ne, hxy, ?_⟩
  have hr4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hD : dragomirBound (1 / 2) x y = 2 * √2 := by
    rw [dragomirBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      min_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr4, sub_self, abs_zero, zero_mul,
      add_zero]
    ring
  have hM : maligrandaBound (1 / 2) x y = 3 * √2 := by
    rw [maligrandaBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      max_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr4]
    ring
  have hDB : dragomirBound (1 / 2) x y < bystromBound (1 / 2) x y := by
    rw [hD, bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hsq : (2 * √2) ^ 2 < ((2 : ℝ) ^ (1 / 2 : ℝ) * (4 * √2) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hsqrt2_gt : 1 < √2 := by
        have h1 : (1 : ℝ) ^ 2 < (√2) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
        exact (sq_lt_sq₀ zero_le_one (by positivity)).mp h1
      conv_rhs => rw [mul_pow, ← rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul zero_le_two,
        ← rpow_two ((4 * √2) ^ (1 / 2 : ℝ)), ← rpow_mul (by positivity)]
      norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  have hDK : dragomirBound (1 / 2) x y < kalajRadialBound (1 / 2) x y := by
    have hK := mul_lt_kalajRadialBound_half_of_one_le (by linarith : 1 ≤ ‖x‖)
      (by linarith : ‖x‖ ≤ ‖y‖) hxy
    rw [hx_norm, hxy_norm] at hK
    rw [hD]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hDM : dragomirBound (1 / 2) x y < maligrandaBound (1 / 2) x y := by
    rw [hD, hM]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact lt_min hDB (lt_min hDK hDM)

/-- At $p = 1 / 2$ in $\mathbb{C}$, there exist nonzero distinct points $x, y \in \mathbb{C}$ for
which $B(1 / 2, x, y) < \min\{D(1 / 2, x, y), K(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_bystromBound_lt_min_complex :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      bystromBound (1 / 2) x y <
        min (dragomirBound (1 / 2) x y)
          (min (kalajRadialBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  let x : ℂ := 1
  let y : ℂ := -4
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy_norm : ‖y‖ = 4 := by simp [y]
  have hxy_norm : ‖x - y‖ = 5 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  refine ⟨x, y, hx_ne, hy_ne, hxy, ?_⟩
  have hr4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hB_lt : bystromBound (1 / 2) x y < 7 / 2 := by
    rw [bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (7 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, ← rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul zero_le_two,
        ← rpow_two ((5 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  have hM : maligrandaBound (1 / 2) x y = 15 / 4 := by
    rw [maligrandaBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show max (1 : ℝ) 4 = 4 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr4]
    norm_num
  have hD : dragomirBound (1 / 2) x y = 11 / 2 := by
    rw [dragomirBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show min (1 : ℝ) 4 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_rpow, hr4]
    norm_num
  have hK : 35 < kalajRadialBound (1 / 2) x y := by
    have h := mul_lt_kalajRadialBound_half_of_one_le (by linarith : 1 ≤ ‖x‖)
      (by linarith : ‖x‖ ≤ ‖y‖) hxy
    rw [hx_norm, hxy_norm] at h
    linarith
  rw [lt_min_iff, lt_min_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At $p = 1 / 2$ in $\mathbb{C}$, there exist nonzero distinct points $x, y \in \mathbb{C}$ for
which $M(1 / 2, x, y) < \min\{B(1 / 2, x, y), D(1 / 2, x, y), K(1 / 2, x, y)\}$. -/
theorem exists_maligrandaBound_lt_min_complex :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      maligrandaBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (dragomirBound (1 / 2) x y) (kalajRadialBound (1 / 2) x y)) := by
  let x : ℂ := 1
  let y : ℂ := 9 / 4
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy_norm : ‖y‖ = 9 / 4 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y]
  have hxy_norm : ‖x - y‖ = 5 / 4 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  refine ⟨x, y, hx_ne, hy_ne, hxy, ?_⟩
  have hr94 : (9 / 4 : ℝ) ^ (1 / 2 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have hM : maligrandaBound (1 / 2) x y = 5 / 4 := by
    rw [maligrandaBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show max (1 : ℝ) (9 / 4) = 9 / 4 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hr94]
    norm_num
  have hMB : 5 / 4 < bystromBound (1 / 2) x y := by
    rw [bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hsq : (5 / 4 : ℝ) ^ 2 < ((2 : ℝ) ^ (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, ← rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul zero_le_two,
        ← rpow_two ((5 / 4 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hD : dragomirBound (1 / 2) x y = 19 / 12 := by
    rw [dragomirBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hx_norm, hy_norm, hxy_norm,
      show min (1 : ℝ) (9 / 4) = 1 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_rpow, hr94]
    norm_num
  have hK : 65 / 16 < kalajRadialBound (1 / 2) x y := by
    have h := mul_lt_kalajRadialBound_half_of_one_le (by linarith : 1 ≤ ‖x‖)
      (by linarith : ‖x‖ ≤ ‖y‖) hxy
    rw [hx_norm, hxy_norm] at h
    linarith
  rw [hM, lt_min_iff, lt_min_iff]
  exact ⟨hMB, by linarith, by linarith⟩

/-- For $n \ge 2$ and $p = 1 / 2$, there exist nonzero distinct vectors
$x, y \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with
$K(1 / 2, x, y) < \min\{B(1 / 2, x, y), D(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_kalajRadialBound_lt_min_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      kalajRadialBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (dragomirBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_kalajRadialBound_lt_min_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, (map_ne_zero_iff f f.injective).mpr hx,
    (map_ne_zero_iff f f.injective).mpr hy, f.injective.ne hxy, ?_⟩
  rwa [kalajRadialBound_map_linearIsometry, bystromBound_map_linearIsometry,
    dragomirBound_map_linearIsometry, maligrandaBound_map_linearIsometry]

/-- For $n \ge 2$ and $p = 1 / 2$, there exist nonzero distinct vectors
$x, y \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with
$D(1 / 2, x, y) < \min\{B(1 / 2, x, y), K(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_dragomirBound_lt_min_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      dragomirBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (kalajRadialBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_dragomirBound_lt_min_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, (map_ne_zero_iff f f.injective).mpr hx,
    (map_ne_zero_iff f f.injective).mpr hy, f.injective.ne hxy, ?_⟩
  rwa [dragomirBound_map_linearIsometry, bystromBound_map_linearIsometry,
    kalajRadialBound_map_linearIsometry, maligrandaBound_map_linearIsometry]

/-- For $n \ge 2$ and $p = 1 / 2$, there exist nonzero distinct vectors
$x, y \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with
$B(1 / 2, x, y) < \min\{D(1 / 2, x, y), K(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem exists_bystromBound_lt_min_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      bystromBound (1 / 2) x y <
        min (dragomirBound (1 / 2) x y)
          (min (kalajRadialBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_bystromBound_lt_min_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, (map_ne_zero_iff f f.injective).mpr hx,
    (map_ne_zero_iff f f.injective).mpr hy, f.injective.ne hxy, ?_⟩
  rwa [bystromBound_map_linearIsometry, dragomirBound_map_linearIsometry,
    kalajRadialBound_map_linearIsometry, maligrandaBound_map_linearIsometry]

/-- For $n \ge 2$ and $p = 1 / 2$, there exist nonzero distinct vectors
$x, y \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with
$M(1 / 2, x, y) < \min\{B(1 / 2, x, y), D(1 / 2, x, y), K(1 / 2, x, y)\}$. -/
theorem exists_maligrandaBound_lt_min_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      maligrandaBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (dragomirBound (1 / 2) x y) (kalajRadialBound (1 / 2) x y)) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_maligrandaBound_lt_min_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, (map_ne_zero_iff f f.injective).mpr hx,
    (map_ne_zero_iff f f.injective).mpr hy, f.injective.ne hxy, ?_⟩
  rwa [maligrandaBound_map_linearIsometry, bystromBound_map_linearIsometry,
    dragomirBound_map_linearIsometry, kalajRadialBound_map_linearIsometry]

/-! ### Section 5: Mutual non-dominance of `M`, `inversionHolderBound`, and `D` at `p = -3 / 5` -/

/-- Outside the open unit disc in $\mathbb{C}$ ($\|x\| \ge 1$ and $\|y\| \ge 1$) at $p = -3 / 5$,
there exist distinct points $x, y \in \mathbb{C}$ for which `maligrandaBound (-3 / 5) x y` is
strictly smaller than both `inversionHolderBound (-3 / 5) x y` and
`dragomirBound (-3 / 5) x y`. -/
theorem exists_maligrandaBound_lt_min_ext_complex :
    ∃ x y : ℂ, 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      maligrandaBound (-3 / 5) x y <
        min (inversionHolderBound (-3 / 5) x y) (dragomirBound (-3 / 5) x y) := by
  let x : ℂ := 5
  let y : ℂ := 6
  have hx_norm : ‖x‖ = 5 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x]
  have hy_norm : ‖y‖ = 6 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y]
  have hxy_norm : ‖x - y‖ = 1 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  refine ⟨x, y, by linarith, by linarith, hxy, ?_⟩
  set c := (5 : ℝ) ^ (-3 / 5 : ℝ)
  have hc_pos : 0 < c := rpow_pos_of_pos (by norm_num) _
  have h5_inv : ((5 : ℝ) ^ (3 / 5 : ℝ))⁻¹ = c := by
    rw [← rpow_neg (by norm_num)]
    norm_num [c]
  have hM : maligrandaBound (-3 / 5) x y = (13 / 30) * c := by
    have hmax_pow : max c ((6 : ℝ) ^ (-3 / 5 : ℝ)) = c := by
      refine max_eq_left ?_
      have hle : (5 : ℝ) ^ (3 / 5 : ℝ) ≤ (6 : ℝ) ^ (3 / 5 : ℝ) :=
        rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by norm_num, rpow_neg (by norm_num),
        show c = ((5 : ℝ) ^ (3 / 5 : ℝ))⁻¹ from h5_inv.symm]
      exact inv_anti₀ (rpow_pos_of_pos (by norm_num) _) hle
    rw [maligrandaBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm, hmax_pow,
      show max (5 : ℝ) 6 = 6 by norm_num]
    ring
  have hJ : inversionHolderBound (-3 / 5) x y =
      ((2 : ℝ) ^ (2 / 5 : ℝ) / (6 : ℝ) ^ (3 / 5 : ℝ)) * c := by
    rw [inversionHolderBound_def, hx_norm, hy_norm, hxy_norm,
      show (1 : ℝ) + -3 / 5 = 2 / 5 by norm_num, show -(-3 / 5 : ℝ) = 3 / 5 by norm_num,
      one_rpow, mul_one, mul_rpow (by norm_num) (by norm_num), ← h5_inv]
    ring
  have hMJ : maligrandaBound (-3 / 5) x y < inversionHolderBound (-3 / 5) x y := by
    rw [hM, hJ]
    refine mul_lt_mul_of_pos_right ?_ hc_pos
    have h6_pos : 0 < (6 : ℝ) ^ (3 / 5 : ℝ) := rpow_pos_of_pos (by norm_num) _
    rw [lt_div_iff₀ h6_pos]
    have hp5 : ((13 / 30 : ℝ) * (6 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 < ((2 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 := by
      rw [mul_pow, show (3 / 5 : ℝ) = ((3 : ℕ) : ℝ) / 5 by norm_num,
        rpow_div_five_pow_five (by norm_num) 3,
        show (2 / 5 : ℝ) = ((2 : ℕ) : ℝ) / 5 by norm_num,
        rpow_div_five_pow_five (by norm_num) 2]
      norm_num
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp hp5
  have hD : dragomirBound (-3 / 5) x y = (6 / 5 - (5 / 6 : ℝ) ^ (8 / 5 : ℝ)) * c := by
    have h58 : (5 : ℝ) ^ (8 / 5 : ℝ) = 5 * (5 : ℝ) ^ (3 / 5 : ℝ) := by
      rw [show (8 / 5 : ℝ) = 3 / 5 + 1 by norm_num, rpow_add_one (by norm_num), mul_comm]
    have h68 : (6 : ℝ) ^ (8 / 5 : ℝ) = 6 * (6 : ℝ) ^ (3 / 5 : ℝ) := by
      rw [show (8 / 5 : ℝ) = 3 / 5 + 1 by norm_num, rpow_add_one (by norm_num), mul_comm]
    have hle8 : (5 : ℝ) ^ (8 / 5 : ℝ) ≤ (6 : ℝ) ^ (8 / 5 : ℝ) :=
      rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hmax_den : max ((5 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (8 / 5 : ℝ))
        ((6 : ℝ) ^ (3 / 5 : ℝ) * (5 : ℝ) ^ (8 / 5 : ℝ)) =
          (5 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (8 / 5 : ℝ) := by
      refine max_eq_left ?_
      rw [h58, h68]
      have hpos : 0 < (5 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (3 / 5 : ℝ) := by positivity
      nlinarith
    have h53_ne : (5 : ℝ) ^ (3 / 5 : ℝ) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
    have h68_ne : (6 : ℝ) ^ (8 / 5 : ℝ) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
    rw [dragomirBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm,
      show min (5 : ℝ) 6 = 5 by norm_num, show (1 : ℝ) - -3 / 5 = 8 / 5 by norm_num,
      show -(-3 / 5 : ℝ) = 3 / 5 by norm_num, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle8), hmax_den, div_rpow (by norm_num) (by norm_num),
      ← h5_inv]
    conv_lhs => arg 1; rw [h58]
    field_simp [h53_ne, h68_ne]
    ring
  have hMD : maligrandaBound (-3 / 5) x y < dragomirBound (-3 / 5) x y := by
    rw [hM, hD]
    refine mul_lt_mul_of_pos_right ?_ hc_pos
    have hlt8 : (5 / 6 : ℝ) ^ (8 / 5 : ℝ) < 23 / 30 := by
      have hp5 : ((5 / 6 : ℝ) ^ (8 / 5 : ℝ)) ^ 5 < (23 / 30 : ℝ) ^ 5 := by
        rw [show (8 / 5 : ℝ) = ((8 : ℕ) : ℝ) / 5 by norm_num,
          rpow_div_five_pow_five (by norm_num) 8]
        norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 5 ≠ 0)).mp hp5
    linarith
  exact lt_min hMJ hMD

/-- Outside the open unit disc in $\mathbb{C}$ ($\|x\| \ge 1$ and $\|y\| \ge 1$) at $p = -3 / 5$,
there exist distinct points $x, y \in \mathbb{C}$ for which
`inversionHolderBound (-3 / 5) x y` is strictly smaller than both `dragomirBound (-3 / 5) x y`
and `maligrandaBound (-3 / 5) x y`. -/
theorem exists_inversionHolderBound_lt_min_ext_complex :
    ∃ x y : ℂ, 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      inversionHolderBound (-3 / 5) x y <
        min (dragomirBound (-3 / 5) x y) (maligrandaBound (-3 / 5) x y) := by
  let x : ℂ := 1
  let y : ℂ := 32
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy_norm : ‖y‖ = 32 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y]
  have hxy_norm : ‖x - y‖ = 31 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  refine ⟨x, y, by linarith, by linarith, hxy, ?_⟩
  have h32_3 : (32 : ℝ) ^ (3 / 5 : ℝ) = 8 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (3 / 5 : ℝ) = ((3 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two 3]
    norm_num
  have h32_m3 : (32 : ℝ) ^ (-3 / 5 : ℝ) = 1 / 8 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (-3 / 5 : ℝ) = ((-3 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two (-3)]
    norm_num
  have h32_8 : (32 : ℝ) ^ (8 / 5 : ℝ) = 256 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (8 / 5 : ℝ) = ((8 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two 8]
    norm_num
  have hJ_lt : inversionHolderBound (-3 / 5) x y < 2 := by
    have h2_lt : (2 : ℝ) ^ (2 / 5 : ℝ) < 2 := by
      simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (2 / 5 : ℝ) < 1)
    have h31_le : (31 : ℝ) ^ (3 / 5 : ℝ) ≤ 8 := by
      rw [← h32_3]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [inversionHolderBound_def, hx_norm, hy_norm, hxy_norm,
      show (1 : ℝ) + -3 / 5 = 2 / 5 by norm_num, show -(-3 / 5 : ℝ) = 3 / 5 by norm_num,
      one_mul, h32_3]
    calc
      (2 : ℝ) ^ (2 / 5 : ℝ) * (31 : ℝ) ^ (3 / 5 : ℝ) / 8
        ≤ (2 : ℝ) ^ (2 / 5 : ℝ) * 8 / 8 := by gcongr
      _ = (2 : ℝ) ^ (2 / 5 : ℝ) := by ring
      _ < 2 := h2_lt
  have hM : maligrandaBound (-3 / 5) x y = 403 / 160 := by
    rw [maligrandaBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm, one_rpow, h32_m3]
    norm_num
  have hD : dragomirBound (-3 / 5) x y = 8191 / 256 := by
    rw [dragomirBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm,
      show min (1 : ℝ) 32 = 1 by norm_num, show (1 : ℝ) - -3 / 5 = 8 / 5 by norm_num,
      show -(-3 / 5 : ℝ) = 3 / 5 by norm_num, one_rpow, h32_8, h32_3]
    norm_num
  rw [lt_min_iff]
  exact ⟨by linarith, by linarith⟩

/-- Outside the open unit disc in $\mathbb{C}$ ($\|x\| \ge 1$ and $\|y\| \ge 1$) at $p = -3 / 5$,
there exist distinct points $x, y \in \mathbb{C}$ for which `dragomirBound (-3 / 5) x y` is
strictly smaller than both `inversionHolderBound (-3 / 5) x y` and
`maligrandaBound (-3 / 5) x y`. -/
theorem exists_dragomirBound_lt_min_ext_complex :
    ∃ x y : ℂ, 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      dragomirBound (-3 / 5) x y <
        min (inversionHolderBound (-3 / 5) x y) (maligrandaBound (-3 / 5) x y) := by
  let x : ℂ := 32
  let y : ℂ := 32 * Complex.I
  have hx_norm : ‖x‖ = 32 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x]
  have hy_norm : ‖y‖ = 32 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [y]
  have hxy_norm : ‖x - y‖ = 32 * √2 := by
    refine complex_norm_eq_of_sq (by positivity) ?_
    simp [x, y, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; positivity))
  refine ⟨x, y, by linarith, by linarith, hxy, ?_⟩
  have h32_3 : (32 : ℝ) ^ (3 / 5 : ℝ) = 8 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (3 / 5 : ℝ) = ((3 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two 3]
    norm_num
  have h32_m3 : (32 : ℝ) ^ (-3 / 5 : ℝ) = 1 / 8 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (-3 / 5 : ℝ) = ((-3 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two (-3)]
    norm_num
  have h32_8 : (32 : ℝ) ^ (8 / 5 : ℝ) = 256 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      show (8 / 5 : ℝ) = ((8 : ℤ) : ℝ) / 5 by norm_num,
      pow_five_rpow_div_five zero_lt_two 8]
    norm_num
  have hD : dragomirBound (-3 / 5) x y = √2 / 8 := by
    rw [dragomirBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm, min_self,
      show (1 : ℝ) - -3 / 5 = 8 / 5 by norm_num, h32_8, sub_self, abs_zero, zero_div, add_zero]
    ring
  have hM : maligrandaBound (-3 / 5) x y = 13 * √2 / 40 := by
    rw [maligrandaBound_of_neg (by norm_num), hx_norm, hy_norm, hxy_norm, max_self, max_self,
      h32_m3]
    ring
  have hJ : inversionHolderBound (-3 / 5) x y = (2 : ℝ) ^ (7 / 10 : ℝ) / 8 := by
    have hsqrt2_3 : (√2) ^ (3 / 5 : ℝ) = (2 : ℝ) ^ (3 / 10 : ℝ) := by
      rw [← rpow_half_eq_sqrt 2, ← rpow_mul zero_le_two]
      norm_num
    rw [inversionHolderBound_def, hx_norm, hy_norm, hxy_norm,
      show (1 : ℝ) + -3 / 5 = 2 / 5 by norm_num, show -(-3 / 5 : ℝ) = 3 / 5 by norm_num,
      mul_rpow (by norm_num) (by positivity), mul_rpow (by norm_num) (by norm_num), h32_3,
      hsqrt2_3]
    calc
      (2 : ℝ) ^ (2 / 5 : ℝ) * (8 * (2 : ℝ) ^ (3 / 10 : ℝ)) / (8 * 8)
        = ((2 : ℝ) ^ (2 / 5 : ℝ) * (2 : ℝ) ^ (3 / 10 : ℝ)) / 8 := by ring
      _ = (2 : ℝ) ^ (7 / 10 : ℝ) / 8 := by
        rw [← rpow_add zero_lt_two]
        norm_num
  have hDJ : dragomirBound (-3 / 5) x y < inversionHolderBound (-3 / 5) x y := by
    rw [hD, ← rpow_half_eq_sqrt 2, hJ]
    exact div_lt_div_of_pos_right
      (rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)) (by norm_num)
  have hDM : dragomirBound (-3 / 5) x y < maligrandaBound (-3 / 5) x y := by
    rw [hD, hM]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact lt_min hDJ hDM

/-- For $n \ge 2$ and $p = -3 / 5$, there exist distinct vectors
$x, y \in \mathbb{R}^n \setminus B(0, 1)$ (`1 ≤ ‖x‖`, `1 ≤ ‖y‖` in `EuclideanSpace ℝ (Fin n)`)
for which `maligrandaBound (-3 / 5) x y` is strictly smaller than both
`inversionHolderBound (-3 / 5) x y` and `dragomirBound (-3 / 5) x y`. -/
theorem exists_maligrandaBound_lt_min_ext_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      maligrandaBound (-3 / 5) x y <
        min (inversionHolderBound (-3 / 5) x y) (dragomirBound (-3 / 5) x y) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_maligrandaBound_lt_min_ext_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, by rwa [f.norm_map], by rwa [f.norm_map], f.injective.ne hxy, ?_⟩
  rwa [maligrandaBound_map_linearIsometry, inversionHolderBound_map_linearIsometry,
    dragomirBound_map_linearIsometry]

/-- For $n \ge 2$ and $p = -3 / 5$, there exist distinct vectors
$x, y \in \mathbb{R}^n \setminus B(0, 1)$ (`1 ≤ ‖x‖`, `1 ≤ ‖y‖` in `EuclideanSpace ℝ (Fin n)`)
for which `inversionHolderBound (-3 / 5) x y` is strictly smaller than both
`dragomirBound (-3 / 5) x y` and `maligrandaBound (-3 / 5) x y`. -/
theorem exists_inversionHolderBound_lt_min_ext_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      inversionHolderBound (-3 / 5) x y <
        min (dragomirBound (-3 / 5) x y) (maligrandaBound (-3 / 5) x y) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_inversionHolderBound_lt_min_ext_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, by rwa [f.norm_map], by rwa [f.norm_map], f.injective.ne hxy, ?_⟩
  rwa [inversionHolderBound_map_linearIsometry, dragomirBound_map_linearIsometry,
    maligrandaBound_map_linearIsometry]

/-- For $n \ge 2$ and $p = -3 / 5$, there exist distinct vectors
$x, y \in \mathbb{R}^n \setminus B(0, 1)$ (`1 ≤ ‖x‖`, `1 ≤ ‖y‖` in `EuclideanSpace ℝ (Fin n)`)
for which `dragomirBound (-3 / 5) x y` is strictly smaller than both
`inversionHolderBound (-3 / 5) x y` and `maligrandaBound (-3 / 5) x y`. -/
theorem exists_dragomirBound_lt_min_ext_euclidean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧ x ≠ y ∧
      dragomirBound (-3 / 5) x y <
        min (inversionHolderBound (-3 / 5) x y) (maligrandaBound (-3 / 5) x y) := by
  obtain ⟨x, y, hx, hy, hxy, hlt⟩ := exists_dragomirBound_lt_min_ext_complex
  let f := complexToEuclidean hn
  refine ⟨f x, f y, by rwa [f.norm_map], by rwa [f.norm_map], f.injective.ne hxy, ?_⟩
  rwa [dragomirBound_map_linearIsometry, inversionHolderBound_map_linearIsometry,
    maligrandaBound_map_linearIsometry]

/-! ### Section 6: Ordering reversals at transposed-column sample pairs -/

/-- At $p = 1 / 2$ and the complex sample pair $x = -2 - \frac{53}{20} i$,
$y = \frac{53}{20} - \frac{53}{20} i$, Byström's bound is strictly smaller than the radial bound
$K(1 / 2, x, y)$. -/
theorem bystromBound_lt_kalajRadialBound_at_sample_pair_one :
    let x : ℂ := -2 - (53 / 20) * Complex.I
    let y : ℂ := 53 / 20 - (53 / 20) * Complex.I
    bystromBound (1 / 2) x y < kalajRadialBound (1 / 2) x y := by
  intro x y
  have hx_ge : 3 ≤ ‖x‖ := by
    refine complex_le_norm_of_sq (by norm_num) ?_
    simp [x]; norm_num
  have hle : ‖x‖ ≤ ‖y‖ := by
    have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [complex_norm_sq, complex_norm_sq]
      simp [x, y]; norm_num
    exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp hsq
  have hxy_norm : ‖x - y‖ = 93 / 20 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hxy : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  have hB_lt : bystromBound (1 / 2) x y < 4 := by
    rw [bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ) * (93 / 20 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (4 : ℝ) ^ 2 := by
      rw [mul_pow, ← rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul zero_le_two,
        ← rpow_two ((93 / 20 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  have hK_gt : 4 < kalajRadialBound (1 / 2) x y := by
    have h := mul_lt_kalajRadialBound_half_of_one_le (by linarith : 1 ≤ ‖x‖) hle hxy
    rw [hxy_norm] at h
    nlinarith
  exact hB_lt.trans hK_gt

/-- At $p = 1 / 2$ and the complex sample pair $x = -2 - \frac{53}{20} i$,
$y = \frac{53}{20} - \frac{53}{20} i$, `kalajRadialBound (1 / 2) x y` does not lie strictly below
$\min\{B(1 / 2, x, y), D(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem not_kalajRadialBound_lt_min_at_sample_pair_one :
    let x : ℂ := -2 - (53 / 20) * Complex.I
    let y : ℂ := 53 / 20 - (53 / 20) * Complex.I
    ¬ kalajRadialBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (dragomirBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  intro x y hlt
  exact not_lt.mpr (min_le_left _ _)
    (bystromBound_lt_kalajRadialBound_at_sample_pair_one.trans hlt)

/-- At $p = 1 / 2$ and the complex sample pair $x = \frac{4}{5} - \frac{1}{2} i$,
$y = -\frac{9}{5} + \frac{29}{20} i$, Byström's bound is strictly smaller than Dragomir's bound. -/
theorem bystromBound_lt_dragomirBound_at_sample_pair_two :
    let x : ℂ := 4 / 5 - (1 / 2) * Complex.I
    let y : ℂ := -9 / 5 + (29 / 20) * Complex.I
    bystromBound (1 / 2) x y < dragomirBound (1 / 2) x y := by
  intro x y
  have hx_pos : 0 < ‖x‖ := by
    have hge : 4 / 5 ≤ ‖x‖ := by
      refine complex_le_norm_of_sq (by norm_num) ?_
      simp [x]
    linarith
  have hx_lt : ‖x‖ < 1 := by
    refine complex_norm_lt_of_sq (by norm_num) ?_
    simp [x]; norm_num
  have hy_ge : 1 ≤ ‖y‖ := by
    refine complex_le_norm_of_sq (by norm_num) ?_
    simp [y]; norm_num
  have hxy_norm : ‖x - y‖ = 13 / 4 := by
    refine complex_norm_eq_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hB_lt : bystromBound (1 / 2) x y < 3 := by
    rw [bystromBound_def, hxy_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ) * (13 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, ← rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul zero_le_two,
        ← rpow_two ((13 / 4 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  have hD_gt : 3 < dragomirBound (1 / 2) x y := by
    rw [dragomirBound_of_mem_Icc ⟨by norm_num, by norm_num⟩, hxy_norm,
      min_eq_left (hx_lt.le.trans hy_ge), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hx_rpow_pos : 0 < ‖x‖ ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx_pos _
    have hx_rpow_lt : ‖x‖ ^ (1 / 2 : ℝ) < 1 := rpow_lt_one hx_pos.le hx_lt (by norm_num)
    have hfirst : 13 / 4 < (13 / 4 : ℝ) / ‖x‖ ^ (1 / 2 : ℝ) :=
      (lt_div_iff₀ hx_rpow_pos).mpr (by linarith)
    have hsecond : 0 ≤ |‖x‖ ^ (1 / 2 : ℝ) - ‖y‖ ^ (1 / 2 : ℝ)| *
        min (‖x‖ ^ (1 / 2 : ℝ) / ‖y‖ ^ (1 / 2 : ℝ))
          (‖y‖ ^ (1 / 2 : ℝ) / ‖x‖ ^ (1 / 2 : ℝ)) :=
      mul_nonneg (abs_nonneg _) (le_min (by positivity) (by positivity))
    linarith
  exact hB_lt.trans hD_gt

/-- At $p = 1 / 2$ and the complex sample pair $x = \frac{4}{5} - \frac{1}{2} i$,
$y = -\frac{9}{5} + \frac{29}{20} i$, `dragomirBound (1 / 2) x y` does not lie strictly below
$\min\{B(1 / 2, x, y), K(1 / 2, x, y), M(1 / 2, x, y)\}$. -/
theorem not_dragomirBound_lt_min_at_sample_pair_two :
    let x : ℂ := 4 / 5 - (1 / 2) * Complex.I
    let y : ℂ := -9 / 5 + (29 / 20) * Complex.I
    ¬ dragomirBound (1 / 2) x y <
        min (bystromBound (1 / 2) x y)
          (min (kalajRadialBound (1 / 2) x y) (maligrandaBound (1 / 2) x y)) := by
  intro x y hlt
  exact not_lt.mpr (min_le_left _ _)
    (bystromBound_lt_dragomirBound_at_sample_pair_two.trans hlt)

/-- At $p = -3 / 5$ and the exterior complex sample pair $x = \frac{9}{4} + \frac{49}{20} i$,
$y = -\frac{1}{100} + \frac{59}{20} i$, both points satisfy $\|x\| \ge 1$ and $\|y\| \ge 1$, and
`inversionHolderBound (-3 / 5) x y` is strictly smaller than `maligrandaBound (-3 / 5) x y`. -/
theorem inversionHolderBound_lt_maligrandaBound_at_ext_sample_pair_one :
    let x : ℂ := 9 / 4 + (49 / 20) * Complex.I
    let y : ℂ := -1 / 100 + (59 / 20) * Complex.I
    1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧
      inversionHolderBound (-3 / 5) x y < maligrandaBound (-3 / 5) x y := by
  intro x y
  have hy_ge : 1 ≤ ‖y‖ := by
    refine complex_le_norm_of_sq (by norm_num) ?_
    simp [y]; norm_num
  have hyx_le : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [complex_norm_sq, complex_norm_sq]
      simp [x, y]; norm_num
    exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hsq
  have hx_lt : ‖x‖ < 4 := by
    refine complex_norm_lt_of_sq (by norm_num) ?_
    simp [x]; norm_num
  have hxy_ge : 2 ≤ ‖x - y‖ := by
    refine complex_le_norm_of_sq (by norm_num) ?_
    simp [x, y]; norm_num
  have hx_ge : 1 ≤ ‖x‖ := hy_ge.trans hyx_le
  refine ⟨hx_ge, hy_ge, ?_⟩
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx_ge
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy_ge
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hmax_pow : max (‖x‖ ^ (-3 / 5 : ℝ)) (‖y‖ ^ (-3 / 5 : ℝ)) = ‖y‖ ^ (-3 / 5 : ℝ) := by
    refine max_eq_right ?_
    have hle : ‖y‖ ^ (3 / 5 : ℝ) ≤ ‖x‖ ^ (3 / 5 : ℝ) :=
      rpow_le_rpow hy_pos.le hyx_le (by norm_num)
    rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by norm_num, rpow_neg hx_pos.le, rpow_neg hy_pos.le]
    exact inv_anti₀ (rpow_pos_of_pos hy_pos _) hle
  have hM : maligrandaBound (-3 / 5) x y =
      ((13 / 5) * ‖x - y‖ ^ (2 / 5 : ℝ)) *
        (‖x - y‖ ^ (3 / 5 : ℝ) / (‖x‖ * ‖y‖ ^ (3 / 5 : ℝ))) := by
    rw [maligrandaBound_of_neg (by norm_num), hmax_pow, max_eq_left hyx_le,
      show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by norm_num, rpow_neg hy_pos.le]
    have hsplit : ‖x - y‖ = ‖x - y‖ ^ (2 / 5 : ℝ) * ‖x - y‖ ^ (3 / 5 : ℝ) := by
      rw [← rpow_add hxy_pos]
      norm_num
    conv_lhs => rw [hsplit]
    ring
  have hJ : inversionHolderBound (-3 / 5) x y =
      ((2 * ‖x‖) ^ (2 / 5 : ℝ)) *
        (‖x - y‖ ^ (3 / 5 : ℝ) / (‖x‖ * ‖y‖ ^ (3 / 5 : ℝ))) := by
    have hx_split : ‖x‖ = ‖x‖ ^ (2 / 5 : ℝ) * ‖x‖ ^ (3 / 5 : ℝ) := by
      rw [← rpow_add hx_pos]
      norm_num
    have hx3_ne : ‖x‖ ^ (3 / 5 : ℝ) ≠ 0 := (rpow_pos_of_pos hx_pos _).ne'
    have hy3_ne : ‖y‖ ^ (3 / 5 : ℝ) ≠ 0 := (rpow_pos_of_pos hy_pos _).ne'
    rw [inversionHolderBound_def, show (1 : ℝ) + -3 / 5 = 2 / 5 by norm_num,
      show -(-3 / 5 : ℝ) = 3 / 5 by norm_num, mul_rpow hx_pos.le hy_pos.le,
      mul_rpow zero_le_two hx_pos.le]
    conv_rhs => arg 2; arg 2; arg 1; rw [hx_split]
    field_simp [hx3_ne, hy3_ne, hx_pos.ne']
  rw [hJ, hM]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have hp5 : ((2 * ‖x‖) ^ (2 / 5 : ℝ)) ^ 5 < ((13 / 5) * ‖x - y‖ ^ (2 / 5 : ℝ)) ^ 5 := by
    rw [show (2 / 5 : ℝ) = ((2 : ℕ) : ℝ) / 5 by norm_num,
      rpow_div_five_pow_five (by positivity) 2, mul_pow (13 / 5),
      rpow_div_five_pow_five hxy_pos.le 2]
    have hx_sq : (2 * ‖x‖) ^ 2 < 64 := by nlinarith
    have hxy_sq : (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by nlinarith
    nlinarith
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp hp5

/-- At $p = -3 / 5$ and the exterior complex sample pair $x = \frac{9}{4} + \frac{49}{20} i$,
$y = -\frac{1}{100} + \frac{59}{20} i$, both points lie outside the open unit disc and
`maligrandaBound (-3 / 5) x y` does not lie strictly below the minimum of
`inversionHolderBound (-3 / 5) x y` and `dragomirBound (-3 / 5) x y`. -/
theorem not_maligrandaBound_lt_min_at_ext_sample_pair_one :
    let x : ℂ := 9 / 4 + (49 / 20) * Complex.I
    let y : ℂ := -1 / 100 + (59 / 20) * Complex.I
    1 ≤ ‖x‖ ∧ 1 ≤ ‖y‖ ∧
      ¬ maligrandaBound (-3 / 5) x y <
          min (inversionHolderBound (-3 / 5) x y) (dragomirBound (-3 / 5) x y) := by
  obtain ⟨hx, hy, hlt⟩ := inversionHolderBound_lt_maligrandaBound_at_ext_sample_pair_one
  exact ⟨hx, hy, fun h ↦ not_lt.mpr (min_le_left _ _) (hlt.trans h)⟩

end Papers.arxiv_1008_4254
