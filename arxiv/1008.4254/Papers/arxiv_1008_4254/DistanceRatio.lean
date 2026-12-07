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

public import Papers.arxiv_1008_4254.AngularDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1008_4254.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_1008_4254.Preliminaries
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Euclidean Angular Distance, Distance-Ratio Quasiinvariance, and Exterior Inversion Bounds

Euclidean specializations of $p$-angular distance inequalities, quasiinvariance of the
distance-ratio metric under the two-exponent radial mapping $\mathcal{A}_{1/K, K}$, and exterior
power radial bounds together with their spherical-inversion corollaries for Barkat A. Bhayo,
Vladimir Božin, David Kalaj, and Matti Vuorinen, *Norm inequalities for vector functions*
(`arXiv:1008.4254v3`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1008.4254».pAngularDist_zero_euclidean`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_maligranda_euclidean`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_dragomir_euclidean`,
  `Papers.«arxiv-1008.4254».pAngularDist_le_bystrom_euclidean`,
  `Papers.«arxiv-1008.4254».pAngularDist_eq_bystrom_of_eq_neg_euclidean`: specializations of
  Clarkson's chordal angle identity, Maligranda's piecewise bound, Dragomir's piecewise refinement,
  and Byström's sharp $(0, 1)$-Hölder inequality to `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-1008.4254».log_one_add_norm_radialTwoExp_sub_div_min_le`,
  `Papers.«arxiv-1008.4254».log_one_add_norm_radialTwoExp_sub_div_min_le_euclidean`: logarithmic
  distortion bound for $\mathcal{A}_{1/K, K}$ on punctured open unit balls of real inner product
  spaces and $\mathbb{R}^n$.
- `Papers.«arxiv-1008.4254».infDist_frontier_eq_boundaryDist`: identification of
  $\mathrm{infDist}(z, \partial G)$ with `Papers.«arxiv-1008.4254».boundaryDist G z` for every
  point $z$ of an open proper subset $G$ of a real normed space, linking Vuorinen's frontier
  distance $d(z)$ to `Papers.«arxiv-1008.4254».distRatio G`.
- `Papers.«arxiv-1008.4254».distRatio_compl_zero_radialTwoExp_le`,
  `Papers.«arxiv-1008.4254».distRatio_compl_zero_radialTwoExp_le_euclidean`: quasiinvariance of the
  punctured-space distance-ratio metric $j_{E \setminus \{0\}}$ under $\mathcal{A}_{1/K, K}$ on the
  punctured open unit ball.
- `Papers.«arxiv-1008.4254».pAngularDist_le_exp_pi_mul_max`,
  `Papers.«arxiv-1008.4254».norm_radialTwoExp_sub_le_exp_pi_mul_max`,
  `Papers.«arxiv-1008.4254».norm_rpow_smul_sub_le_exp_pi_mul_max_complex`: exterior power-map
  distortion bounds with factor $\exp(\pi (K - 1 / K)) \|x\|^{K - 1 / K}$ on normed spaces and on
  $\mathbb{C} \setminus \overline{\mathbb{B}}^2$.
- `Papers.«arxiv-1008.4254».quasiconformalPowerConst`,
  `Papers.«arxiv-1008.4254».norm_radialTwoExp_sub_le_quasiconformalPowerConst`,
  `Papers.«arxiv-1008.4254».norm_rpow_smul_sub_le_quasiconformalPowerConst`: the constant
  $c(K) = 2^{K - 1} K^K \exp(4 K (K + 1) \sqrt{K - 1})$ and the $n$-dimensional exterior radial
  power inequality with exponents $\alpha = K^{1 / (1 - n)}$ and $\beta = 1 / \alpha$.
- `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le`,
  `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le_euclidean`,
  `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le_quasiconformalPowerConst`,
  `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le_exp_pi`,
  `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le_exp_pi_complex`,
  `Papers.«arxiv-1008.4254».norm_inv_rpow_smul_sub_le_exp_pi_euclidean_two`: spherical-inversion
  corollaries on the exterior of the open unit ball and on punctured open unit balls.

## Source correspondence

Read against `main.tex` (`arXiv:1008.4254v3`):
- Section 1 (Eq. (1.1)): `pAngularDist_zero_euclidean`.
- Theorem 1.2: `pAngularDist_le_maligranda_euclidean`.
- Theorem 1.3: `pAngularDist_le_dragomir_euclidean`.
- Theorem 1.4: `pAngularDist_le_bystrom_euclidean`, `pAngularDist_eq_bystrom_of_eq_neg_euclidean`.
- Section 3 (Lemma 3.1 / Eq. (3.2)): `log_one_add_norm_radialTwoExp_sub_div_min_le`,
  `log_one_add_norm_radialTwoExp_sub_div_min_le_euclidean`.
- Section 3 frontier-distance and $j_G$ bridge: `infDist_frontier_eq_boundaryDist`.
- Corollary 3.3: `distRatio_compl_zero_radialTwoExp_le`,
  `distRatio_compl_zero_radialTwoExp_le_euclidean`.
- Section 4 (Lemma 4.6): `pAngularDist_le_exp_pi_mul_max`,
  `norm_radialTwoExp_sub_le_exp_pi_mul_max`, `norm_rpow_smul_sub_le_exp_pi_mul_max_complex`.
- Lemma 4.7: `quasiconformalPowerConst`, `quasiconformalPowerConst_def`,
  `quasiconformalPowerConst_one`, `norm_radialTwoExp_sub_le_quasiconformalPowerConst`,
  `norm_rpow_smul_sub_le_quasiconformalPowerConst`.
- Corollary 4.8 / Eq. (4.9): `norm_inv_rpow_smul_sub_le`, `norm_inv_rpow_smul_sub_le_euclidean`.
- Corollary 4.8 / Eq. (4.10): `norm_inv_rpow_smul_sub_le_quasiconformalPowerConst`.
- Corollary 4.8 / Eq. (4.11): `norm_inv_rpow_smul_sub_le_exp_pi`,
  `norm_inv_rpow_smul_sub_le_exp_pi_complex`, `norm_inv_rpow_smul_sub_le_exp_pi_euclidean_two`.

## Implementation notes

- **Puncturing at the origin in Lemma 3.1 and Eqs. (4.10)–(4.11)**: The denominators
  $\min\{|x|, |y|\}$ in Lemma 3.1 and $|x||y|$ in Eqs. (4.10)–(4.11) require $x \ne 0$ and
  $y \ne 0$ on the open unit ball $\mathbb{B}^n$ (matching the explicit punctured domain
  $\mathbb{B}^n \cap (\mathbb{R}^n \setminus \{0\})$ in Corollary 3.3).
- **Dimension bound $n \ge 2$ in Lemma 4.7 and Eq. (4.10)**: The $n$-dimensional quasiconformal
  radial exponent $\alpha = K^{1 / (1 - n)}$ requires $n \ge 2$ so $1 - n \ne 0$.
-/

public section

namespace Papers.arxiv_1008_4254

section EuclideanIntro

/-- Chordal angle formula for the $0$-angular distance on $\mathbb{R}^n$: for nonzero vectors
$x, y \in \mathbb{R}^n$, $\alpha_0(x, y) = 2 \sin(\omega / 2)$, where $\omega$ is the unoriented
angle between $x$ and $y$. -/
theorem pAngularDist_zero_euclidean {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist 0 x y = 2 * Real.sin (InnerProductGeometry.angle x y / 2) :=
  pAngularDist_zero_eq_two_mul_sin_half_angle hx hy

/-- Maligranda's unified piecewise upper bound for the $p$-angular distance on $\mathbb{R}^n$ across
$p < 0$, $p \in [0, 1]$, and $p > 1$ for nonzero vectors $x, y$. -/
theorem pAngularDist_le_maligranda_euclidean {n : ℕ} (p : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤
      if p < 0 then
        (2 - p) * (‖x - y‖ * max (‖x‖ ^ p) (‖y‖ ^ p) / max ‖x‖ ‖y‖)
      else if p ≤ 1 then
        (2 - p) * (‖x - y‖ / max ‖x‖ ‖y‖ ^ (1 - p))
      else
        p * max ‖x‖ ‖y‖ ^ (p - 1) * ‖x - y‖ := by
  split_ifs with hp0 hp1
  · exact pAngularDist_le_maligranda_of_neg hp0 hx hy
  · exact pAngularDist_le_maligranda_of_mem_Icc ⟨not_lt.mp hp0, hp1⟩ hx hy
  · exact pAngularDist_le_maligranda_of_one_lt (not_le.mp hp1) x y

/-- Dragomir's unified piecewise upper bound for the $p$-angular distance on $\mathbb{R}^n$ across
$p > 1$, $p \in [0, 1]$, and $p < 0$ for nonzero vectors $x, y$. -/
theorem pAngularDist_le_dragomir_euclidean {n : ℕ} (p : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    pAngularDist p x y ≤
      if 1 < p then
        ‖x - y‖ * max ‖x‖ ‖y‖ ^ (p - 1) + |‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)| * min ‖x‖ ‖y‖
      else if 0 ≤ p then
        ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
          |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| *
            min (‖x‖ ^ p / ‖y‖ ^ (1 - p)) (‖y‖ ^ p / ‖x‖ ^ (1 - p))
      else
        ‖x - y‖ / min ‖x‖ ‖y‖ ^ (1 - p) +
          |‖x‖ ^ (1 - p) - ‖y‖ ^ (1 - p)| /
            max (‖x‖ ^ (-p) * ‖y‖ ^ (1 - p)) (‖y‖ ^ (-p) * ‖x‖ ^ (1 - p)) := by
  split_ifs with hp1 hp0
  · exact pAngularDist_le_dragomir_of_one_lt hp1 x y
  · exact pAngularDist_le_dragomir_of_mem_Icc ⟨hp0, not_lt.mp hp1⟩ hx hy
  · exact pAngularDist_le_dragomir_of_neg (not_le.mp hp0) hx hy

/-- Byström's $(0, 1)$-Hölder inequality for the $p$-angular distance on $\mathbb{R}^n$:
for $p \in (0, 1)$ and all $x, y \in \mathbb{R}^n$, $\alpha_p(x, y) \le 2^{1 - p} \|x - y\|^p$. -/
theorem pAngularDist_le_bystrom_euclidean {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    pAngularDist p x y ≤ 2 ^ (1 - p) * ‖x - y‖ ^ p :=
  pAngularDist_le_bystrom hp x y

/-- Equality case of Byström's inequality on $\mathbb{R}^n$: for $p \in (0, 1)$ and $x = -y$,
$\alpha_p(x, y) = 2^{1 - p} \|x - y\|^p$. -/
theorem pAngularDist_eq_bystrom_of_eq_neg_euclidean {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x = -y) :
    pAngularDist p x y = 2 ^ (1 - p) * ‖x - y‖ ^ p :=
  pAngularDist_eq_bystrom_of_eq_neg hp hxy

end EuclideanIntro

/-! ### Quasiinvariance of the distance-ratio metric under `\mathcal{A}_{1 / K, K}` -/

section DistRatioQuasiinvariance

/-- Bernoulli's inequality $1 + c u \le (1 + u)^c$ for $c \ge 1$ and $u \ge 0$. -/
private lemma one_add_mul_le_one_add_rpow {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) :
    1 + c * u ≤ (1 + u) ^ c :=
  one_add_mul_self_le_rpow_one_add (by linarith) hc

/-- Byström bound extended cleanly to $K \ge 1$ ($p = 1 / K \in (0, 1]$) on a real inner product
space: $\alpha_{1/K}(x, y) \le 2^{1 - 1/K} \|x - y\|^{1/K}$. -/
private lemma pAngularDist_one_div_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ} (hK : 1 ≤ K) (x y : E) :
    pAngularDist (1 / K) x y ≤ 2 ^ (1 - 1 / K) * ‖x - y‖ ^ (1 / K) := by
  rcases eq_or_lt_of_le hK with rfl | hK_lt
  · simp only [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one,
      pAngularDist_one, le_rfl]
  · have hK_pos : 0 < K := zero_lt_one.trans hK_lt
    exact pAngularDist_le_bystrom
      ⟨one_div_pos.mpr hK_pos, (div_lt_one hK_pos).mpr hK_lt⟩ x y

/-- Logarithmic distortion inequality for $\mathcal{A}_{1 / K, K}$ on the punctured open unit ball
of a real inner product space: for $K \ge 1$ and nonzero $x, y$ with $\|x\| < 1$ and $\|y\| < 1$,
setting $t = 1 + \|x - y\| / \min(\|x\|, \|y\|)$ gives
$\log(1 + \|\mathcal{A}_{1/K, K}(x) - \mathcal{A}_{1/K, K}(y)\| /
\min(\|\mathcal{A}_{1/K, K}(x)\|, \|\mathcal{A}_{1/K, K}(y)\|)) \le
2^{1 - 1/K} \max((\log t)^{1/K}, \log t)$. -/
theorem log_one_add_norm_radialTwoExp_sub_div_min_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℝ} (hK : 1 ≤ K) {x y : E}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : ‖x‖ < 1) (hy1 : ‖y‖ < 1) :
    let t := 1 + ‖x - y‖ / min ‖x‖ ‖y‖
    Real.log (1 + ‖radialTwoExp (1 / K) K x - radialTwoExp (1 / K) K y‖ /
      min ‖radialTwoExp (1 / K) K x‖ ‖radialTwoExp (1 / K) K y‖) ≤
      2 ^ (1 - 1 / K) * max (Real.log t ^ (1 / K)) (Real.log t) := by
  intro t
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ha_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
  have ha_le_one : 1 / K ≤ 1 := div_le_one_of_le₀ hK hK_pos.le
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hmin_pos : 0 < min ‖x‖ ‖y‖ := lt_min hx_pos hy_pos
  have hmin_rpow : min (‖x‖ ^ (1 / K)) (‖y‖ ^ (1 / K)) = min ‖x‖ ‖y‖ ^ (1 / K) := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [min_eq_left hxy, min_eq_left (Real.rpow_le_rpow hx_pos.le hxy ha_pos.le)]
    · rw [min_eq_right hyx, min_eq_right (Real.rpow_le_rpow hy_pos.le hyx ha_pos.le)]
  have hnum_eq : ‖radialTwoExp (1 / K) K x - radialTwoExp (1 / K) K y‖ =
      pAngularDist (1 / K) x y := by
    rw [radialTwoExp_of_norm_lt_one hx1, radialTwoExp_of_norm_lt_one hy1,
      ← radialPow_def, ← radialPow_def, ← pAngularDist_def]
  have hden_eq :
      min ‖radialTwoExp (1 / K) K x‖ ‖radialTwoExp (1 / K) K y‖ =
        min ‖x‖ ‖y‖ ^ (1 / K) := by
    rw [norm_radialTwoExp_of_norm_lt_one ha_pos hx1,
      norm_radialTwoExp_of_norm_lt_one ha_pos hy1, hmin_rpow]
  rw [hnum_eq, hden_eq]
  set w := ‖x - y‖ / min ‖x‖ ‖y‖
  have hw_nonneg : 0 ≤ w := div_nonneg (norm_nonneg _) hmin_pos.le
  have hden_pos : 0 < min ‖x‖ ‖y‖ ^ (1 / K) := Real.rpow_pos_of_pos hmin_pos _
  have hstep1 : 1 + pAngularDist (1 / K) x y / min ‖x‖ ‖y‖ ^ (1 / K) ≤
      1 + 2 ^ (1 - 1 / K) * w ^ (1 / K) := by
    have hdiv : pAngularDist (1 / K) x y / min ‖x‖ ‖y‖ ^ (1 / K) ≤
        (2 ^ (1 - 1 / K) * ‖x - y‖ ^ (1 / K)) / min ‖x‖ ‖y‖ ^ (1 / K) :=
      div_le_div_of_nonneg_right (pAngularDist_one_div_le hK x y) hden_pos.le
    rw [mul_div_assoc, ← Real.div_rpow (norm_nonneg _) hmin_pos.le] at hdiv
    linarith
  have hc_ge_one : (1 : ℝ) ≤ 2 ^ (1 - 1 / K) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr ha_le_one)
  have hstep2 : 1 + 2 ^ (1 - 1 / K) * w ^ (1 / K) ≤
      (1 + w ^ (1 / K)) ^ ((2 : ℝ) ^ (1 - 1 / K)) :=
    one_add_mul_le_one_add_rpow hc_ge_one (Real.rpow_nonneg hw_nonneg _)
  have hlhs_pos : 0 < 1 + pAngularDist (1 / K) x y / min ‖x‖ ‖y‖ ^ (1 / K) :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (pAngularDist_nonneg _ _ _) hden_pos.le)
  calc Real.log (1 + pAngularDist (1 / K) x y / min ‖x‖ ‖y‖ ^ (1 / K))
      ≤ Real.log ((1 + w ^ (1 / K)) ^ ((2 : ℝ) ^ (1 - 1 / K))) :=
        Real.log_le_log hlhs_pos (hstep1.trans hstep2)
    _ = 2 ^ (1 - 1 / K) * Real.log (1 + w ^ (1 / K)) :=
        Real.log_rpow (by positivity) _
    _ ≤ 2 ^ (1 - 1 / K) * max (Real.log (1 + w)) (Real.log (1 + w) ^ (1 / K)) :=
        mul_le_mul_of_nonneg_left (log_one_add_rpow_le_max hw_nonneg ⟨ha_pos.le, ha_le_one⟩)
          (by positivity)
    _ = 2 ^ (1 - 1 / K) * max (Real.log t ^ (1 / K)) (Real.log t) := by
        rw [max_comm]

/-- Specialization of `log_one_add_norm_radialTwoExp_sub_div_min_le` to punctured open unit
balls in $\mathbb{R}^n$. -/
theorem log_one_add_norm_radialTwoExp_sub_div_min_le_euclidean {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {x y : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : ‖x‖ < 1)
    (hy1 : ‖y‖ < 1) :
    let t := 1 + ‖x - y‖ / min ‖x‖ ‖y‖
    Real.log (1 + ‖radialTwoExp (1 / K) K x - radialTwoExp (1 / K) K y‖ /
      min ‖radialTwoExp (1 / K) K x‖ ‖radialTwoExp (1 / K) K y‖) ≤
      2 ^ (1 - 1 / K) * max (Real.log t ^ (1 / K)) (Real.log t) :=
  log_one_add_norm_radialTwoExp_sub_div_min_le hK hx0 hy0 hx1 hy1

/-- Segment witness: for $z \in G$ and $w \in G^c$ in a real normed space, the segment joining $z$
and $w$ meets $\partial G$ at distance at most $\mathrm{dist}(z, w)$ from $z$. -/
private lemma exists_mem_frontier_dist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} {z w : E} (hz : z ∈ G) (hw : w ∈ Gᶜ) :
    ∃ m ∈ frontier G, dist z m ≤ dist z w := by
  let φ : Set.Icc (0 : ℝ) 1 → E := fun t ↦ (1 - (t : ℝ)) • z + (t : ℝ) • w
  have hφ_cont : Continuous φ := by fun_prop
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have ht₀ : t₀ ∈ φ ⁻¹' G := by
    change (1 - (0 : ℝ)) • z + (0 : ℝ) • w ∈ G
    simpa using hz
  have ht₁ : t₁ ∉ φ ⁻¹' G := by
    change ¬ ((1 - (1 : ℝ)) • z + (1 : ℝ) • w ∈ G)
    simpa using hw
  have hne_univ : φ ⁻¹' G ≠ Set.univ := fun h ↦ ht₁ (h ▸ Set.mem_univ t₁)
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨⟨t₀, ht₀⟩, hne_univ⟩
  refine ⟨φ t, hφ_cont.frontier_preimage_subset G ht, ?_⟩
  have hdiff : z - φ t = (t : ℝ) • (z - w) := by
    dsimp only [φ]
    module
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

/-- On an open proper subset $G \subsetneq E$ of a real normed space, the infimum distance from any
point $z \in G$ to the topological frontier $\partial G$ equals `boundaryDist G z`
($\mathrm{infDist}(z, G^c)$). -/
theorem infDist_frontier_eq_boundaryDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} (hG_open : IsOpen G) (hG_ne_univ : G ≠ Set.univ) {z : E} (hz : z ∈ G) :
    Metric.infDist z (frontier G) = boundaryDist G z := by
  rw [boundaryDist_def]
  have hGc_ne : Gᶜ.Nonempty := Set.nonempty_compl.mpr hG_ne_univ
  rcases hGc_ne with ⟨w₀, hw₀⟩
  obtain ⟨m₀, hm₀, -⟩ := exists_mem_frontier_dist_le hz hw₀
  have hfront_ne : (frontier G).Nonempty := ⟨m₀, hm₀⟩
  have hsub : frontier G ⊆ Gᶜ := by
    rw [hG_open.frontier_eq]
    exact fun x hx ↦ hx.2
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset hsub hfront_ne)
  rw [Metric.le_infDist ⟨w₀, hw₀⟩]
  intro w hw
  obtain ⟨m, hm, hzm⟩ := exists_mem_frontier_dist_le hz hw
  exact (Metric.infDist_le_dist_of_mem hm).trans hzm

/-- Quasiinvariance of the punctured-space distance-ratio metric $j_{E \setminus \{0\}}$ under
$\mathcal{A}_{1 / K, K}$ on the punctured open unit ball of a real inner product space:
for $K \ge 1$ and $x, y \in B(0, 1) \cap (E \setminus \{0\})$,
$j_{E \setminus \{0\}}(\mathcal{A}_{1/K, K}(x), \mathcal{A}_{1/K, K}(y)) \le
2^{1 - 1/K} \max(j_{E \setminus \{0\}}(x, y), j_{E \setminus \{0\}}(x, y)^{1/K})$. -/
theorem distRatio_compl_zero_radialTwoExp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℝ} (hK : 1 ≤ K) {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1 ∩ {(0 : E)}ᶜ)
    (hy : y ∈ Metric.ball (0 : E) 1 ∩ {(0 : E)}ᶜ) :
    distRatio ({(0 : E)}ᶜ) (radialTwoExp (1 / K) K x)
        (radialTwoExp (1 / K) K y) ≤
      2 ^ (1 - 1 / K) *
        max (distRatio ({(0 : E)}ᶜ) x y)
          (distRatio ({(0 : E)}ᶜ) x y ^ (1 / K)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
  have hx0 : x ≠ 0 := hx.2
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy.1
  have hy0 : y ≠ 0 := hy.2
  have hmain := log_one_add_norm_radialTwoExp_sub_div_min_le hK hx0 hy0 hx1 hy1
  rw [distRatio_def, distRatio_def, boundaryDist_compl_singleton,
    boundaryDist_compl_singleton, boundaryDist_compl_singleton,
    boundaryDist_compl_singleton, dist_zero_right, dist_zero_right, dist_zero_right,
    dist_zero_right, dist_eq_norm, dist_eq_norm, max_comm]
  exact hmain

/-- Specialization of `distRatio_compl_zero_radialTwoExp_le` to punctured open unit balls in
$\mathbb{R}^n$. -/
theorem distRatio_compl_zero_radialTwoExp_le_euclidean {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1 ∩ {0}ᶜ) (hy : y ∈ Metric.ball 0 1 ∩ {0}ᶜ) :
    distRatio ({0}ᶜ) (radialTwoExp (1 / K) K x)
        (radialTwoExp (1 / K) K y) ≤
      2 ^ (1 - 1 / K) *
        max (distRatio ({0}ᶜ) x y) (distRatio ({0}ᶜ) x y ^ (1 / K)) :=
  distRatio_compl_zero_radialTwoExp_le hK hx hy

end DistRatioQuasiinvariance

/-! ### Exterior power radial bounds and spherical-inversion corollaries -/

section ExteriorAndInversion

/-- Elementary exterior bound on the $p$-angular distance for $p \ge 1$ and $\|x\| \ge 1$ in a real
normed space: $\alpha_p(x, y) \le p \cdot 2^{p - 1} \|x\|^{p - 1 / p}
\max(\|x - y\|^{1 / p}, \|x - y\|^p)$. -/
private lemma pAngularDist_le_mul_two_rpow_mul_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) {x y : E} (hx : 1 ≤ ‖x‖) :
    pAngularDist p x y ≤
      p * 2 ^ (p - 1) * ‖x‖ ^ (p - 1 / p) * max (‖x - y‖ ^ (1 / p)) (‖x - y‖ ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have h1p_le_one : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  set r := ‖x‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hx
  set u := r⁻¹ • x
  set v := r⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hx_eq : x = r • u := (smul_inv_smul₀ hr_pos.ne' x).symm
  have hy_eq : y = r • v := (smul_inv_smul₀ hr_pos.ne' y).symm
  have hscale : pAngularDist p x y = r ^ p * pAngularDist p u v := by
    rw [pAngularDist_def, pAngularDist_def, hx_eq, hy_eq, radialPow_smul_of_pos p hr_pos,
      radialPow_smul_of_pos p hr_pos, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hr_pos p)]
  set t := ‖u - v‖
  have ht_nonneg : 0 ≤ t := norm_nonneg _
  have ht_eq : t = ‖x - y‖ / r := by
    have huv : u - v = r⁻¹ • (x - y) := (smul_sub r⁻¹ x y).symm
    dsimp only [t]
    rw [huv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_eq_div]
  have hrt : r * t = ‖x - y‖ := by
    rw [ht_eq, mul_div_cancel₀ _ hr_pos.ne']
  have hv_le : ‖v‖ ≤ 1 + t := by
    have hv_tri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u - v)
    rwa [hu_norm] at hv_tri
  have hmax_uv : max ‖u‖ ‖v‖ ≤ 1 + t := by
    rw [hu_norm]
    exact max_le (by linarith) hv_le
  have hmal : pAngularDist p u v ≤ p * (1 + t) ^ (p - 1) * t := by
    refine (pAngularDist_le_maligranda_of_one_le hp u v).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_of_le_left (by rw [hu_norm]; norm_num)) hmax_uv hp1) hp_pos.le)
      ht_nonneg
  have ht_bound : (1 + t) ^ (p - 1) * t ≤ 2 ^ (p - 1) * max (t ^ (1 / p)) (t ^ p) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
      · rw [← ht0, mul_zero]
        positivity
      · have h1t_pow : (1 + t) ^ (p - 1) ≤ 2 ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hp1
        have ht_le_rpow : t ≤ t ^ (1 / p) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 h1p_le_one
        exact (mul_le_mul h1t_pow ht_le_rpow ht_nonneg (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · have h1t_pow : (1 + t) ^ (p - 1) ≤ 2 ^ (p - 1) * t ^ (p - 1) := by
        calc (1 + t) ^ (p - 1)
            ≤ (2 * t) ^ (p - 1) := Real.rpow_le_rpow (by positivity) (by linarith) hp1
          _ = 2 ^ (p - 1) * t ^ (p - 1) := Real.mul_rpow zero_le_two ht_nonneg
      have hmul_tp : 2 ^ (p - 1) * t ^ (p - 1) * t = 2 ^ (p - 1) * t ^ p := by
        rw [mul_assoc, ← Real.rpow_add_one (zero_lt_one.trans ht1).ne', sub_add_cancel]
      exact (mul_le_mul_of_nonneg_right h1t_pow ht_nonneg).trans
        (hmul_tp.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  have hr_scale :
      r ^ p * max (t ^ (1 / p)) (t ^ p) ≤
        r ^ (p - 1 / p) * max (‖x - y‖ ^ (1 / p)) (‖x - y‖ ^ p) := by
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hr_pos.le _),
      mul_max_of_nonneg _ _ (Real.rpow_nonneg hr_pos.le _)]
    refine max_le_max ?_ ?_
    · refine le_of_eq ?_
      rw [ht_eq, Real.div_rpow (norm_nonneg _) hr_pos.le, Real.rpow_sub hr_pos]
      ring
    · have hr_tp : r ^ p * t ^ p = ‖x - y‖ ^ p := by
        rw [← Real.mul_rpow hr_pos.le ht_nonneg, hrt]
      have h1_le_rpow : 1 ≤ r ^ (p - 1 / p) :=
        Real.one_le_rpow hx (sub_nonneg.mpr (h1p_le_one.trans hp))
      rw [hr_tp]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) h1_le_rpow
  rw [hscale]
  calc r ^ p * pAngularDist p u v
      ≤ r ^ p * (p * (1 + t) ^ (p - 1) * t) :=
        mul_le_mul_of_nonneg_left hmal (Real.rpow_nonneg hr_pos.le _)
    _ = p * r ^ p * ((1 + t) ^ (p - 1) * t) := by ring
    _ ≤ p * r ^ p * (2 ^ (p - 1) * max (t ^ (1 / p)) (t ^ p)) :=
        mul_le_mul_of_nonneg_left ht_bound (by positivity)
    _ = p * 2 ^ (p - 1) * (r ^ p * max (t ^ (1 / p)) (t ^ p)) := by ring
    _ ≤ p * 2 ^ (p - 1) * (r ^ (p - 1 / p) * max (‖x - y‖ ^ (1 / p)) (‖x - y‖ ^ p)) :=
        mul_le_mul_of_nonneg_left hr_scale (by positivity)
    _ = p * 2 ^ (p - 1) * r ^ (p - 1 / p) * max (‖x - y‖ ^ (1 / p)) (‖x - y‖ ^ p) := by ring

/-- Scalar constant bound $K \cdot 2^{K - 1} \le \exp(\pi (K - 1 / K))$ for $K \ge 1$. -/
private lemma mul_two_rpow_le_exp_pi {K : ℝ} (hK : 1 ≤ K) :
    K * 2 ^ (K - 1) ≤ Real.exp (Real.pi * (K - 1 / K)) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK1 : 0 ≤ K - 1 := sub_nonneg.mpr hK
  have hlogK : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK_pos
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have h1K : 1 / K ≤ 1 := div_le_one_of_le₀ hK hK_pos.le
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hexp_arg : Real.log K + Real.log 2 * (K - 1) ≤ Real.pi * (K - 1 / K) := by
    have h1 : Real.log K + Real.log 2 * (K - 1) ≤ 2 * (K - 1) := by
      nlinarith
    have h2 : 2 * (K - 1) ≤ Real.pi * (K - 1) := mul_le_mul_of_nonneg_right hpi hK1
    have h3 : Real.pi * (K - 1) ≤ Real.pi * (K - 1 / K) :=
      mul_le_mul_of_nonneg_left (by linarith) Real.pi_nonneg
    exact h1.trans (h2.trans h3)
  calc K * 2 ^ (K - 1)
      = Real.exp (Real.log K) * Real.exp (Real.log 2 * (K - 1)) := by
        rw [Real.exp_log hK_pos, Real.rpow_def_of_pos zero_lt_two]
    _ = Real.exp (Real.log K + Real.log 2 * (K - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.pi * (K - 1 / K)) := Real.exp_le_exp.mpr hexp_arg

/-- Exterior $K$-angular distance bound on any real normed space: for $K \ge 1$ and $\|x\| \ge 1$,
$\alpha_K(x, y) \le \exp(\pi (K - 1 / K)) \|x\|^{K - 1 / K}
\max(\|x - y\|^{1 / K}, \|x - y\|^K)$. -/
theorem pAngularDist_le_exp_pi_mul_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : 1 ≤ K) {x y : E} (hx : 1 ≤ ‖x‖) :
    pAngularDist K x y ≤
      Real.exp (Real.pi * (K - 1 / K)) * ‖x‖ ^ (K - 1 / K) *
        max (‖x - y‖ ^ (1 / K)) (‖x - y‖ ^ K) := by
  refine (pAngularDist_le_mul_two_rpow_mul_max hK hx).trans ?_
  have hnonneg : 0 ≤ ‖x‖ ^ (K - 1 / K) * max (‖x - y‖ ^ (1 / K)) (‖x - y‖ ^ K) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _))
  rw [mul_assoc (K * _), mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_two_rpow_le_exp_pi hK) hnonneg

/-- Exterior distortion bound for $\mathcal{A}_{a, K}$ on any real normed space: for $K \ge 1$ and
$\|x\| \ge 1$, $\|y\| \ge 1$,
$\|\mathcal{A}_{a, K}(x) - \mathcal{A}_{a, K}(y)\| \le
\exp(\pi (K - 1 / K)) \|x\|^{K - 1 / K} \max(\|x - y\|^{1 / K}, \|x - y\|^K)$. -/
theorem norm_radialTwoExp_sub_le_exp_pi_mul_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) {K : ℝ} (hK : 1 ≤ K) {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖radialTwoExp a K x - radialTwoExp a K y‖ ≤
      Real.exp (Real.pi * (K - 1 / K)) * ‖x‖ ^ (K - 1 / K) *
        max (‖x - y‖ ^ (1 / K)) (‖x - y‖ ^ K) := by
  rw [radialTwoExp_of_one_le_norm hx, radialTwoExp_of_one_le_norm hy, ← radialPow_def,
    ← radialPow_def, ← pAngularDist_def]
  exact pAngularDist_le_exp_pi_mul_max hK hx

private lemma one_lt_norm_of_mem_compl_closedBall {E : Type*} [SeminormedAddCommGroup E] {z : E}
    (hz : z ∈ (Metric.closedBall (0 : E) 1)ᶜ) : 1 < ‖z‖ :=
  not_le.mp (mem_closedBall_zero_iff.not.mp hz)

private lemma one_le_norm_of_mem_compl_ball {E : Type*} [SeminormedAddCommGroup E] {z : E}
    (hz : z ∈ (Metric.ball (0 : E) 1)ᶜ) : 1 ≤ ‖z‖ :=
  not_lt.mp (mem_ball_zero_iff.not.mp hz)

/-- Exterior power-map distortion bound on $\mathbb{C} \setminus \overline{\mathbb{B}}^2$: for
$K \ge 1$ and $x, y \notin \overline{B}(0, 1)$,
$\|\|x\|^{K - 1} x - \|y\|^{K - 1} y\| \le \exp(\pi (K - 1 / K)) \|x\|^{K - 1 / K}
\max(\|x - y\|^{1 / K}, \|x - y\|^K)$. -/
theorem norm_rpow_smul_sub_le_exp_pi_mul_max_complex {K : ℝ} (hK : 1 ≤ K) {x y : ℂ}
    (hx : x ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ) (hy : y ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ) :
    ‖‖x‖ ^ (K - 1) • x - ‖y‖ ^ (K - 1) • y‖ ≤
      Real.exp (Real.pi * (K - 1 / K)) * ‖x‖ ^ (K - 1 / K) *
        max (‖x - y‖ ^ (1 / K)) (‖x - y‖ ^ K) := by
  have hx1 : 1 < ‖x‖ := one_lt_norm_of_mem_compl_closedBall hx
  have hy1 : 1 < ‖y‖ := one_lt_norm_of_mem_compl_closedBall hy
  rw [← radialTwoExp_of_one_lt_norm (a := 1 / K) (b := K) hx1,
    ← radialTwoExp_of_one_lt_norm (a := 1 / K) (b := K) hy1]
  exact norm_radialTwoExp_sub_le_exp_pi_mul_max (1 / K) hK hx1.le hy1.le

/-- The distortion constant $c(K) = 2^{K - 1} K^K \exp(4 K (K + 1) \sqrt{K - 1})$ governing
higher-dimensional quasiconformal power mappings. -/
@[expose]
noncomputable def quasiconformalPowerConst (K : ℝ) : ℝ :=
  2 ^ (K - 1) * K ^ K * Real.exp (4 * K * (K + 1) * √(K - 1))

/-- Definitional unfolding of `quasiconformalPowerConst`. -/
theorem quasiconformalPowerConst_def (K : ℝ) :
    quasiconformalPowerConst K =
      2 ^ (K - 1) * K ^ K * Real.exp (4 * K * (K + 1) * √(K - 1)) := rfl

/-- At $K = 1$, `quasiconformalPowerConst` evaluates to $1$. -/
@[simp, grind =]
theorem quasiconformalPowerConst_one : quasiconformalPowerConst 1 = 1 := by
  rw [quasiconformalPowerConst_def, sub_self, Real.rpow_zero, Real.one_rpow, Real.sqrt_zero,
    mul_zero, Real.exp_zero, mul_one, mul_one]

/-- Scalar domination $\beta \cdot 2^{\beta - 1} \le c(K)$ whenever $1 \le \beta \le K$. -/
private lemma mul_two_rpow_le_quasiconformalPowerConst {β K : ℝ} (hβ1 : 1 ≤ β) (hβK : β ≤ K) :
    β * 2 ^ (β - 1) ≤ quasiconformalPowerConst K := by
  have hK : 1 ≤ K := hβ1.trans hβK
  have h2_le : (2 : ℝ) ^ (β - 1) ≤ 2 ^ (K - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hβ_le_KK : β ≤ K ^ K := by
    have hK_le_KK : K ≤ K ^ K := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hK
    exact hβK.trans hK_le_KK
  have hexp_ge_one : 1 ≤ Real.exp (4 * K * (K + 1) * √(K - 1)) :=
    Real.one_le_exp (by positivity)
  rw [quasiconformalPowerConst_def, mul_comm (2 ^ (K - 1)) (K ^ K)]
  calc β * 2 ^ (β - 1)
      ≤ (K ^ K * 2 ^ (K - 1)) * 1 := by
        rw [mul_one]
        exact mul_le_mul hβ_le_KK h2_le (by positivity) (by positivity)
    _ ≤ K ^ K * 2 ^ (K - 1) * Real.exp (4 * K * (K + 1) * √(K - 1)) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)

/-- Exterior distortion bound for $\mathcal{A}_{\alpha, \beta}$ with $\alpha = K^{1 / (1 - n)}$ and
$\beta = 1 / \alpha$ ($n \ge 2$, $K \ge 1$) on any real normed space when $\|x\| \ge 1$ and
$\|y\| \ge 1$. -/
theorem norm_radialTwoExp_sub_le_quasiconformalPowerConst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 1 ≤ K) {x y : E}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    let α := K ^ (1 / (1 - (n : ℝ)))
    let β := 1 / α
    ‖radialTwoExp α β x - radialTwoExp α β y‖ ≤
      quasiconformalPowerConst K * ‖x‖ ^ (β - α) * max (‖x - y‖ ^ α) (‖x - y‖ ^ β) := by
  intro α β
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_sub_ge_one : 1 ≤ (n : ℝ) - 1 := by linarith
  have hn_sub_pos : 0 < (n : ℝ) - 1 := lt_of_lt_of_le zero_lt_one hn_sub_ge_one
  have hβ_eq : β = K ^ (1 / ((n : ℝ) - 1)) := by
    have h1n_ne : 1 - (n : ℝ) ≠ 0 := by linarith
    dsimp only [β, α]
    rw [one_div, ← Real.rpow_neg hK_pos.le]
    congr 1
    field_simp [h1n_ne, hn_sub_pos.ne']
    ring
  have hβ_ge_one : 1 ≤ β := by
    rw [hβ_eq]
    exact Real.one_le_rpow hK (by positivity)
  have hβ_le_K : β ≤ K := by
    rw [hβ_eq]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hK (div_le_one_of_le₀ hn_sub_ge_one hn_sub_pos.le)
  have h1β : 1 / β = α := one_div_one_div α
  rw [radialTwoExp_of_one_le_norm hx, radialTwoExp_of_one_le_norm hy, ← radialPow_def,
    ← radialPow_def, ← pAngularDist_def]
  have hbase := pAngularDist_le_mul_two_rpow_mul_max (y := y) hβ_ge_one hx
  rw [h1β] at hbase
  refine hbase.trans ?_
  have hnonneg : 0 ≤ ‖x‖ ^ (β - α) * max (‖x - y‖ ^ α) (‖x - y‖ ^ β) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
      (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _))
  rw [mul_assoc (β * _), mul_assoc (quasiconformalPowerConst K)]
  exact mul_le_mul_of_nonneg_right (mul_two_rpow_le_quasiconformalPowerConst hβ_ge_one hβ_le_K)
    hnonneg

/-- Exterior power-map distortion bound on $\mathbb{R}^n \setminus \overline{\mathbb{B}}^n$ for
$n \ge 2$ and $K \ge 1$: with $\alpha = K^{1 / (1 - n)}$ and $\beta = 1 / \alpha$,
$\|\|x\|^{\beta - 1} x - \|y\|^{\beta - 1} y\| \le c(K) \|x\|^{\beta - \alpha}
\max(\|x - y\|^\alpha, \|x - y\|^\beta)$ for all $x, y \notin \overline{B}(0, 1)$. -/
theorem norm_rpow_smul_sub_le_quasiconformalPowerConst {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 1 ≤ K)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (Metric.closedBall 0 1)ᶜ) (hy : y ∈ (Metric.closedBall 0 1)ᶜ) :
    let α := K ^ (1 / (1 - (n : ℝ)))
    let β := 1 / α
    ‖‖x‖ ^ (β - 1) • x - ‖y‖ ^ (β - 1) • y‖ ≤
      quasiconformalPowerConst K * ‖x‖ ^ (β - α) * max (‖x - y‖ ^ α) (‖x - y‖ ^ β) := by
  intro α β
  have hx1 : 1 < ‖x‖ := one_lt_norm_of_mem_compl_closedBall hx
  have hy1 : 1 < ‖y‖ := one_lt_norm_of_mem_compl_closedBall hy
  rw [← radialTwoExp_of_one_lt_norm (a := α) (b := β) hx1,
    ← radialTwoExp_of_one_lt_norm (a := α) (b := β) hy1]
  exact norm_radialTwoExp_sub_le_quasiconformalPowerConst hn hK hx1.le hy1.le

/-- Power radial map composed with unit-sphere inversion about the origin in a real inner product
space: for $z \ne 0$, $\phi_p(z / \|z\|^2) = \|z\|^{-(1 + p)} z$. -/
private lemma radialPow_inversion_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {z : E} (hz : z ≠ 0) :
    radialPow p (EuclideanGeometry.inversion (0 : E) 1 z) = (‖z‖ ^ (1 + p))⁻¹ • z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv_vec : EuclideanGeometry.inversion (0 : E) 1 z = (‖z‖ ^ (-2 : ℝ)) • z := by
    have hv := EuclideanGeometry.inversion_vsub_center (0 : E) 1 z
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, dist_zero_right, one_div, inv_pow,
      ← Real.rpow_two, ← Real.rpow_neg hz_pos.le] at hv
    exact hv
  rw [radialPow_def, EuclideanGeometry.norm_inversion_zero_one, hinv_vec, smul_smul,
    Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos,
    ← Real.rpow_neg hz_pos.le]
  congr 2
  ring

/-- Chordal distance formula under unit-sphere inversion about the origin: for nonzero vectors
$x, y$ in a real inner product space,
$\|x / \|x\|^2 - y / \|y\|^2\| = \|x - y\| / (\|x\| \|y\|)$. -/
private lemma norm_inversion_zero_one_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖EuclideanGeometry.inversion (0 : E) 1 x - EuclideanGeometry.inversion (0 : E) 1 y‖ =
      ‖x - y‖ / (‖x‖ * ‖y‖) := by
  rw [← dist_eq_norm, EuclideanGeometry.dist_inversion_inversion hx hy 1, dist_zero_right,
    dist_zero_right, dist_eq_norm, one_pow, one_div_mul_eq_div]

/-- Spherical-inversion Byström inequality outside the open unit ball of a real inner product
space: for $K \ge 1$ and $x, y \notin B(0, 1)$,
$\|\|x\|^{-(1 + 1/K)} x - \|y\|^{-(1 + 1/K)} y\| \le
2^{1 - 1/K} \|x - y\|^{1/K} / (\|x\| \|y\|)^{1/K}$. -/
theorem norm_inv_rpow_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ} (hK : 1 ≤ K) {x y : E}
    (hx : x ∈ (Metric.ball (0 : E) 1)ᶜ) (hy : y ∈ (Metric.ball (0 : E) 1)ᶜ) :
    ‖(‖x‖ ^ (1 + 1 / K))⁻¹ • x - (‖y‖ ^ (1 + 1 / K))⁻¹ • y‖ ≤
      2 ^ (1 - 1 / K) * ‖x - y‖ ^ (1 / K) / (‖x‖ * ‖y‖) ^ (1 / K) := by
  have hx1 : 1 ≤ ‖x‖ := one_le_norm_of_mem_compl_ball hx
  have hy1 : 1 ≤ ‖y‖ := one_le_norm_of_mem_compl_ball hy
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hx1).ne'
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hy1).ne'
  rw [← radialPow_inversion_zero_one (1 / K) hx0, ← radialPow_inversion_zero_one (1 / K) hy0,
    ← pAngularDist_def]
  have hbyst := pAngularDist_one_div_le hK
    (EuclideanGeometry.inversion (0 : E) 1 x) (EuclideanGeometry.inversion (0 : E) 1 y)
  rw [norm_inversion_zero_one_sub hx0 hy0,
    Real.div_rpow (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg y)),
    ← mul_div_assoc] at hbyst
  exact hbyst

/-- Specialization of `norm_inv_rpow_smul_sub_le` to $\mathbb{R}^n \setminus
\mathbb{B}^n$. -/
theorem norm_inv_rpow_smul_sub_le_euclidean {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (Metric.ball 0 1)ᶜ) (hy : y ∈ (Metric.ball 0 1)ᶜ) :
    ‖(‖x‖ ^ (1 + 1 / K))⁻¹ • x - (‖y‖ ^ (1 + 1 / K))⁻¹ • y‖ ≤
      2 ^ (1 - 1 / K) * ‖x - y‖ ^ (1 / K) / (‖x‖ * ‖y‖) ^ (1 / K) :=
  norm_inv_rpow_smul_sub_le hK hx hy

/-- Helper: unit-sphere inversion sends any nonzero vector in the open unit ball into the strict
exterior of the closed unit ball. -/
private lemma inversion_zero_one_mem_compl_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : E} (hz : z ∈ Metric.ball (0 : E) 1) (hz0 : z ≠ 0) :
    EuclideanGeometry.inversion (0 : E) 1 z ∈ (Metric.closedBall (0 : E) 1)ᶜ := by
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le, ← dist_zero_right]
  exact (TauCeti.lt_dist_inversion_center_iff zero_lt_one hz0).mpr
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)

/-- Spherical-inversion power bound on the punctured open unit ball of $\mathbb{R}^n$ ($n \ge 2$,
$K \ge 1$): with $\alpha = K^{1 / (1 - n)}$ and $\beta = 1 / \alpha$,
$\|\|x\|^{-(1 + \beta)} x - \|y\|^{-(1 + \beta)} y\| \le (c(K) / \|x\|^{\beta - \alpha})
\max((\|x - y\| / (\|x\| \|y\|))^\alpha, (\|x - y\| / (\|x\| \|y\|))^\beta)$. -/
theorem norm_inv_rpow_smul_sub_le_quasiconformalPowerConst {n : ℕ} (hn : 2 ≤ n) {K : ℝ}
    (hK : 1 ≤ K) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    let α := K ^ (1 / (1 - (n : ℝ)))
    let β := 1 / α
    ‖(‖x‖ ^ (1 + β))⁻¹ • x - (‖y‖ ^ (1 + β))⁻¹ • y‖ ≤
      (quasiconformalPowerConst K / ‖x‖ ^ (β - α)) *
        max ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ α) ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ β) := by
  intro α β
  have hx_inv := inversion_zero_one_mem_compl_closedBall hx hx0
  have hy_inv := inversion_zero_one_mem_compl_closedBall hy hy0
  rw [← radialPow_inversion_zero_one β hx0, ← radialPow_inversion_zero_one β hy0, radialPow_def,
    radialPow_def]
  refine (norm_rpow_smul_sub_le_quasiconformalPowerConst hn hK hx_inv hy_inv).trans_eq ?_
  rw [EuclideanGeometry.norm_inversion_zero_one, Real.inv_rpow (norm_nonneg x), ← div_eq_mul_inv,
    norm_inversion_zero_one_sub hx0 hy0]

/-- Spherical-inversion exponential-$\pi$ bound on the punctured open unit ball of any real inner
product space: for $K \ge 1$ and nonzero $x, y \in B(0, 1)$,
$\|\|x\|^{-(1 + K)} x - \|y\|^{-(1 + K)} y\| \le (\exp(\pi (K - 1 / K)) / \|x\|^{K - 1 / K})
\max((\|x - y\| / (\|x\| \|y\|))^{1 / K}, (\|x - y\| / (\|x\| \|y\|))^K)$. -/
theorem norm_inv_rpow_smul_sub_le_exp_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℝ} (hK : 1 ≤ K) {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ‖(‖x‖ ^ (1 + K))⁻¹ • x - (‖y‖ ^ (1 + K))⁻¹ • y‖ ≤
      (Real.exp (Real.pi * (K - 1 / K)) / ‖x‖ ^ (K - 1 / K)) *
        max ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ (1 / K)) ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ K) := by
  have hx_inv := inversion_zero_one_mem_compl_closedBall hx hx0
  have hy_inv := inversion_zero_one_mem_compl_closedBall hy hy0
  have hx_ge : 1 ≤ ‖EuclideanGeometry.inversion (0 : E) 1 x‖ :=
    (one_lt_norm_of_mem_compl_closedBall hx_inv).le
  have hy_ge : 1 ≤ ‖EuclideanGeometry.inversion (0 : E) 1 y‖ :=
    (one_lt_norm_of_mem_compl_closedBall hy_inv).le
  rw [← radialPow_inversion_zero_one K hx0, ← radialPow_inversion_zero_one K hy0, radialPow_def,
    radialPow_def, ← radialTwoExp_of_one_le_norm (a := 1 / K) (b := K) hx_ge,
    ← radialTwoExp_of_one_le_norm (a := 1 / K) (b := K) hy_ge]
  refine (norm_radialTwoExp_sub_le_exp_pi_mul_max (1 / K) hK hx_ge hy_ge).trans_eq ?_
  rw [EuclideanGeometry.norm_inversion_zero_one, Real.inv_rpow (norm_nonneg x), ← div_eq_mul_inv,
    norm_inversion_zero_one_sub hx0 hy0]

/-- Specialization of `norm_inv_rpow_smul_sub_le_exp_pi` to the punctured complex open
unit disc $\mathbb{B}^2 \setminus \{0\} \subset \mathbb{C}$. -/
theorem norm_inv_rpow_smul_sub_le_exp_pi_complex {K : ℝ} (hK : 1 ≤ K) {x y : ℂ}
    (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ‖(‖x‖ ^ (1 + K))⁻¹ • x - (‖y‖ ^ (1 + K))⁻¹ • y‖ ≤
      (Real.exp (Real.pi * (K - 1 / K)) / ‖x‖ ^ (K - 1 / K)) *
        max ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ (1 / K)) ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ K) :=
  norm_inv_rpow_smul_sub_le_exp_pi hK hx hy hx0 hy0

/-- Specialization of `norm_inv_rpow_smul_sub_le_exp_pi` to the punctured planar open
unit disc $\mathbb{B}^2 \setminus \{0\} \subset \mathbb{R}^2$. -/
theorem norm_inv_rpow_smul_sub_le_exp_pi_euclidean_two {K : ℝ} (hK : 1 ≤ K)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball 0 1) (hy : y ∈ Metric.ball 0 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ‖(‖x‖ ^ (1 + K))⁻¹ • x - (‖y‖ ^ (1 + K))⁻¹ • y‖ ≤
      (Real.exp (Real.pi * (K - 1 / K)) / ‖x‖ ^ (K - 1 / K)) *
        max ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ (1 / K)) ((‖x - y‖ / (‖x‖ * ‖y‖)) ^ K) :=
  norm_inv_rpow_smul_sub_le_exp_pi hK hx hy hx0 hy0

end ExteriorAndInversion

end Papers.arxiv_1008_4254
