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

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_1008_4254.BoundComparisons

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Papers.arxiv_1008_4254.RadialQuotient

/-!
# Two-Step Radial Ray Majorization of $p$-Angular Distance and Closed-Ball Hölder Continuity

Full two-step inequality chain bounding Maligranda's $p$-angular distance $\alpha_p(x, y)$ via the
two-exponent radial mapping $\mathcal{A}_{p, 1 / p}$ and its radial ray comparison point, global
majorization by the symmetric ray functional $K(p, x, y)$, uniform $a$-Hölder continuity of
$\mathcal{A}_{a, b}$ on the closed unit ball, and a concrete non-collinear cross-sphere witness on
$\mathbb{R}^2$ for Barkat A. Bhayo, Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm
inequalities for vector functions* (`arXiv:1008.4254v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».pAngularDist_le_norm_radialTwoExp_and_ray`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_norm_radialTwoExp_and_ray_euclidean`: for
  $p \in (0, 1)$ and $x, y$ in a real inner product space (in particular
  `EuclideanSpace ℝ (Fin n)`) with $x \ne 0$ and $\|x\| \le \|y\|$,
  $\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\| \le
  \frac{2}{3^p - 1} \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(z)\|$ where
  $z = \frac{\|x\| + \|x - y\|}{\|x\|} x$.
- `Papers.«arxiv-1008.4254».norm_radialTwoExp_sub_le_kalajRadialBound`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_kalajRadialBound`: global norm-ordered majorization
  $\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\| \le K(p, x, y)$
  for all nonzero $x, y$ and $p \in (0, 1)$.
- `Papers.«arxiv-1008.4254».norm_radialTwoExp_sub_le_bystrom_on_closedBall`,
  `Papers.«arxiv-1008.4254».holderOnWith_radialTwoExp_closedBall`: uniform $a$-Hölder continuity of
  $\mathcal{A}_{a, b}$ with constant $2^{1 - a}$ on `Metric.closedBall (0 : E) 1` for
  $a \in (0, 1)$ and arbitrary $b \in \mathbb{R}$.
- `Papers.«arxiv-1008.4254».exists_intended_domain_cross_sphere_witness`: concrete non-collinear
  nonzero vectors $x, y \in \mathbb{R}^2$ crossing the unit sphere ($\|x\| < 1 < \|y\|$) at which
  all inequalities in the $p = 1 / 2$ radial majorization chain hold strictly.

## Source correspondence

Read against `main.tex` (`arXiv:1008.4254v1`):
- Theorem 1.7 (second display, Eq. (1.9), combining Eq. (1.8) with Theorem 1.6) and Section 5.2
  (`kalajRadialBound`): `pAngularDist_le_norm_radialTwoExp_and_ray`,
  `pAngularDist_le_norm_radialTwoExp_and_ray_euclidean`,
  `norm_radialTwoExp_sub_le_kalajRadialBound`, `pAngularDist_le_kalajRadialBound`,
  `exists_intended_domain_cross_sphere_witness`.
- Section 1 (Eq. (1.5), line 165, Hölder continuity of $\mathcal{A}_{a, b}$ for $a \in (0, 1)$):
  `norm_radialTwoExp_sub_le_bystrom_on_closedBall`, `holderOnWith_radialTwoExp_closedBall`.
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1008_4254

/-! ### Section 1: Two-step radial ray majorization of `\alpha_p` and global `K` bound -/

section MainInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For $p \in (0, 1)$ and vectors $x, y$ in a real inner product space $E$ with $x \ne 0$ and
$\|x\| \le \|y\|$, Maligranda's $p$-angular distance satisfies the two-step majorization chain
$\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\| \le
\frac{2}{3^p - 1} \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(z)\|$, where
$z = \frac{\|x\| + \|x - y\|}{\|x\|} x$ is `radialRayPoint` $x\;y$. -/
theorem pAngularDist_le_norm_radialTwoExp_and_ray {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {x y : E}
    (hx : x ≠ 0) (hnorm : ‖x‖ ≤ ‖y‖) :
    pAngularDist p x y ≤ ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ ∧
      ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ ≤
        (2 / (3 ^ p - 1)) *
          ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖ := by
  refine ⟨pAngularDist_le_norm_radialTwoExp_sub hp x y, ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    have h3 : 0 < (3 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp.1)
    positivity
  · have hy : y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le hnorm)
    have hinv_ge : 1 ≤ 1 / p := (one_lt_one_div hp.1 hp.2).le
    have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp.1
    have hxz : x ≠ radialRayPoint x y :=
      fun h ↦ (norm_left_lt_norm_radialRayPoint hx hxy).ne (congrArg norm h)
    have himg_ne : radialTwoExp p (1 / p) x ≠ radialTwoExp p (1 / p) (radialRayPoint x y) := by
      intro h
      rw [← radialTwoExpHomeomorph_apply hp.1 hinv_pos,
        ← radialTwoExpHomeomorph_apply hp.1 hinv_pos] at h
      exact hxz ((radialTwoExpHomeomorph (E := E) hp.1 hinv_pos).injective h)
    have hden_pos :
        0 < ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖ :=
      norm_sub_pos_iff.mpr himg_ne
    have hquot := radialDistQuotient_le hp.1 hp.2.le hinv_ge hx hy hxy hnorm
    rwa [radialDistQuotient_def, div_le_iff₀ hden_pos] at hquot

/-- For $p \in (0, 1)$ and all nonzero vectors $x, y$ in a real inner product space $E$,
the image distance $\|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\|$ is bounded above by
the norm-ordered ray distortion functional `kalajRadialBound` $p\;x\;y$. -/
theorem norm_radialTwoExp_sub_le_kalajRadialBound {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ ≤ kalajRadialBound p x y := by
  rw [kalajRadialBound_def]
  split_ifs with hxy
  · exact (pAngularDist_le_norm_radialTwoExp_and_ray hp hx hxy).2
  · rw [norm_sub_rev]
    exact (pAngularDist_le_norm_radialTwoExp_and_ray hp hy (le_of_not_ge hxy)).2

/-- For $p \in (0, 1)$ and all nonzero vectors $x, y$ in a real inner product space $E$,
`kalajRadialBound` $p\;x\;y$ upper-bounds Maligranda's $p$-angular distance
`pAngularDist` $p\;x\;y$. -/
theorem pAngularDist_le_kalajRadialBound {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    pAngularDist p x y ≤ kalajRadialBound p x y :=
  (pAngularDist_le_norm_radialTwoExp_sub hp x y).trans
    (norm_radialTwoExp_sub_le_kalajRadialBound hp hx hy)

end MainInequality

/-- Specialization of `pAngularDist_le_norm_radialTwoExp_and_ray` to finite-dimensional
Euclidean space $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`): for $p \in (0, 1)$ and
$x, y \in \mathbb{R}^n$ with $x \ne 0$ and $\|x\| \le \|y\|$,
$\alpha_p(x, y) \le \|\mathcal{A}_{p, 1 / p}(x) - \mathcal{A}_{p, 1 / p}(y)\| \le
\frac{2}{3^p - 1} \|\mathcal{A}_{p, 1 / p}(x) -
\mathcal{A}_{p, 1 / p}(\mathrm{radialRayPoint}\;x\;y)\|$. -/
theorem pAngularDist_le_norm_radialTwoExp_and_ray_euclidean {n : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hnorm : ‖x‖ ≤ ‖y‖) :
    pAngularDist p x y ≤ ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ ∧
      ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) y‖ ≤
        (2 / (3 ^ p - 1)) *
          ‖radialTwoExp p (1 / p) x - radialTwoExp p (1 / p) (radialRayPoint x y)‖ :=
  pAngularDist_le_norm_radialTwoExp_and_ray hp hx hnorm

/-! ### Section 2: Uniform `a`-Hölder continuity of `\mathcal{A}_{a, b}` on the closed unit ball -/

section HolderClosedBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the closed unit ball $\overline{\mathbb{B}}_E(0, 1)$ of a real inner product space $E$,
the two-exponent radial map $\mathcal{A}_{a, b}$ ($a \in (0, 1)$, $b \in \mathbb{R}$ arbitrary)
satisfies Byström's uniform $a$-Hölder estimate
$\|\mathcal{A}_{a, b}(x) - \mathcal{A}_{a, b}(y)\| \le 2^{1 - a} \|x - y\|^a$. -/
theorem norm_radialTwoExp_sub_le_bystrom_on_closedBall {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) (hy : y ∈ Metric.closedBall (0 : E) 1) :
    ‖radialTwoExp a b x - radialTwoExp a b y‖ ≤ 2 ^ (1 - a) * ‖x - y‖ ^ a := by
  rw [radialTwoExp_of_norm_le_one (mem_closedBall_zero_iff.mp hx),
    radialTwoExp_of_norm_le_one (mem_closedBall_zero_iff.mp hy),
    ← radialPow_def, ← radialPow_def, ← pAngularDist_def]
  exact pAngularDist_le_bystrom ha x y

/-- For $a \in (0, 1)$ and arbitrary $b \in \mathbb{R}$, `radialTwoExp` $a\;b$ is
uniformly $a$-Hölder continuous with constant $2^{1 - a}$ on the closed unit ball
`Metric.closedBall (0 : E) 1` of any real inner product space $E$. -/
theorem holderOnWith_radialTwoExp_closedBall {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    HolderOnWith (Real.toNNReal (2 ^ (1 - a))) (Real.toNNReal a) (radialTwoExp a b)
      (Metric.closedBall (0 : E) 1) := by
  intro x hx y hy
  have hC0 : 0 ≤ (2 : ℝ) ^ (1 - a) := Real.rpow_nonneg zero_le_two _
  have hC : ((Real.toNNReal (2 ^ (1 - a)) : NNReal) : ENNReal) = ENNReal.ofReal (2 ^ (1 - a)) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC0]
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal a ha.1.le, hC,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.1.le, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (norm_radialTwoExp_sub_le_bystrom_on_closedBall ha hx hy)

end HolderClosedBall

/-! ### Section 3: Non-collinear cross-sphere joint non-vacuity witness on `\mathbb{R}^2` -/

section CrossSphereWitness

private lemma euclideanTwo_norm_eq_of_sq {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (h : v 0 ^ 2 + v 1 ^ 2 = c ^ 2) : ‖v‖ = c := by
  have hsq : ‖v‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, h]
  exact (sq_eq_sq₀ (norm_nonneg v) hc).mp hsq

/-- Concrete non-collinear cross-sphere witness on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):
there exist linearly independent nonzero vectors $x, y \in \mathbb{R}^2$ crossing the unit sphere
($\|x\| < 1 < \|y\|$) at which both steps of the $p = 1 / 2$ radial majorization chain hold
strictly:
$0 < \alpha_{1 / 2}(x, y) < \|\mathcal{A}_{1 / 2, 2}(x) - \mathcal{A}_{1 / 2, 2}(y)\| <
\frac{2}{3^{1 / 2} - 1} \|\mathcal{A}_{1 / 2, 2}(x) -
\mathcal{A}_{1 / 2, 2}(\mathrm{radialRayPoint}\;x\;y)\|$. -/
theorem exists_intended_domain_cross_sphere_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧ LinearIndependent ℝ ![x, y] ∧ ‖x‖ < 1 ∧ 1 < ‖y‖ ∧
        0 < pAngularDist (1 / 2) x y ∧
        pAngularDist (1 / 2) x y < ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ ∧
        ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ <
          (2 / (3 ^ (1 / 2 : ℝ) - 1)) *
            ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 (radialRayPoint x y)‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 16, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5 / 2]
  have hx0 : x 0 = 9 / 16 := rfl
  have hx1 : x 1 = 0 := rfl
  have hy0 : y 0 = 0 := rfl
  have hy1 : y 1 = 5 / 2 := rfl
  have hx_norm : ‖x‖ = 9 / 16 :=
    euclideanTwo_norm_eq_of_sq (by norm_num) (by rw [hx0, hx1]; norm_num)
  have hy_norm : ‖y‖ = 5 / 2 :=
    euclideanTwo_norm_eq_of_sq (by norm_num) (by rw [hy0, hy1]; norm_num)
  have hxy_norm : ‖x - y‖ = 41 / 16 := by
    refine euclideanTwo_norm_eq_of_sq (by norm_num) ?_
    simp only [PiLp.sub_apply, hx0, hx1, hy0, hy1]
    norm_num
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; norm_num)
  have hxy_ne : x ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hxy_norm]; norm_num))
  have hlin : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      hx0, hx1, hy0, hy1] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hinner : ⟪x, y⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, star_trivial, hx0, hx1, hy0, hy1]
    norm_num
  have hx_lt : ‖x‖ < 1 := by rw [hx_norm]; norm_num
  have hy_gt : 1 < ‖y‖ := by rw [hy_norm]; norm_num
  have halpha_sq : pAngularDist (1 / 2) x y ^ 2 = 49 / 16 := by
    rw [pAngularDist_def, norm_sub_sq_real,
      norm_radialPow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      norm_radialPow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      radialPow_def, radialPow_def, real_inner_smul_left, real_inner_smul_right, hinner,
      hx_norm, hy_norm, ← rpow_natCast _ 2, ← rpow_natCast _ 2,
      ← rpow_mul (by norm_num), ← rpow_mul (by norm_num)]
    norm_num
  have halpha_eq : pAngularDist (1 / 2) x y = 7 / 4 := by
    have hsq : pAngularDist (1 / 2) x y ^ 2 = (7 / 4 : ℝ) ^ 2 := by rw [halpha_sq]; norm_num
    exact (sq_eq_sq₀ (pAngularDist_nonneg _ _ _) (by norm_num)).mp hsq
  have hrad_sq : ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ ^ 2 = 634 / 16 := by
    rw [norm_sub_sq_real, norm_radialTwoExp_of_norm_lt_one (by norm_num) hx_lt,
      norm_radialTwoExp_of_one_le_norm _ _ hy_gt.le,
      radialTwoExp_of_norm_lt_one hx_lt, radialTwoExp_of_one_lt_norm hy_gt,
      real_inner_smul_left, real_inner_smul_right, hinner, hx_norm, hy_norm,
      ← rpow_natCast ((9 / 16 : ℝ) ^ (1 / 2 : ℝ)) 2, ← rpow_mul (by norm_num), rpow_two]
    norm_num
  have hstep1 :
      pAngularDist (1 / 2) x y < ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ := by
    refine (sq_lt_sq₀ (pAngularDist_nonneg _ _ _) (norm_nonneg _)).mp ?_
    rw [halpha_sq, hrad_sq]
    norm_num
  have hray_norm : 1 ≤ ‖radialRayPoint x y‖ := by
    rw [norm_radialRayPoint hx_ne, hx_norm, hxy_norm]
    norm_num
  have hx_rpow : (9 / 16 : ℝ) ^ (1 / 2 : ℝ) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, ← rpow_two, ← rpow_mul (by norm_num)]
    norm_num
  have hray_diff :
      ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 (radialRayPoint x y)‖ = 577 / 64 := by
    rw [norm_radialTwoExp_sub_radialRayPoint (by norm_num) (by norm_num) hx_ne hxy_ne,
      norm_radialTwoExp_of_one_le_norm _ _ hray_norm,
      norm_radialTwoExp_of_norm_lt_one (by norm_num) hx_lt,
      norm_radialRayPoint hx_ne, hx_norm, hxy_norm, hx_rpow, rpow_two]
    norm_num
  have hrad_lt_ray :
      ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ < 577 / 64 := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hrad_sq]
    norm_num
  have h3_gt : 1 < (3 : ℝ) ^ (1 / 2 : ℝ) := one_lt_rpow (by norm_num) (by norm_num)
  have h3_lt : (3 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    refine (sq_lt_sq₀ (rpow_nonneg (by norm_num) _) (by norm_num)).mp ?_
    rw [← rpow_two, ← rpow_mul (by norm_num)]
    norm_num
  have hfac_gt : 1 < 2 / ((3 : ℝ) ^ (1 / 2 : ℝ) - 1) :=
    (one_lt_div (sub_pos.mpr h3_gt)).mpr (by linarith)
  have hstep2 :
      ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 y‖ <
        (2 / (3 ^ (1 / 2 : ℝ) - 1)) *
          ‖radialTwoExp (1 / 2) 2 x - radialTwoExp (1 / 2) 2 (radialRayPoint x y)‖ := by
    rw [hray_diff]
    exact hrad_lt_ray.trans (lt_mul_of_one_lt_left (by norm_num) hfac_gt)
  exact ⟨x, y, hx_ne, hy_ne, hlin, hx_lt, hy_gt, by rw [halpha_eq]; norm_num, hstep1, hstep2⟩

end CrossSphereWitness

end Papers.arxiv_1008_4254
