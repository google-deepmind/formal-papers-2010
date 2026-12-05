module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouxin Chen, Long Pei, "Existence and
   uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory",
   arXiv:1003.1441 (v1), https://arxiv.org/abs/1003.1441. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_1441.GoverningEquation
public import Papers.arxiv_1003_1441.ShootingPartition
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Behavior and Canonical Radial Monopole Profiles

This module formalizes the asymptotic estimates and original-variable profile reconstruction in
Section 4 of Chen and Pei (*Existence and uniqueness of generalized monopoles in six-dimensional
non-Abelian gauge theory*, `arXiv:1003.1441v1`), using standard Lean axioms:

1. Sharp two-sided exponential decay of $V(t; m, n) + 1$ as $t \to \infty$ for the critical
   shooting trajectory and of $V(s) + 1$ as $s \to -\infty$ for any solution of `IsModifiedBVP`.
2. Strict antitonicity of the critical shooting velocity, the finite-difference bound `(4.27)`,
   and exponential decay of $V'(s)$ as $s \to -\infty$ (`(4.21)` and `(4.28)`).
3. The forward blow-up integral `sigmaIntegral`, its limit `sigmaLimit`, exact derivative
   representations `(4.18)`–`(4.19)`, and the repaired exponential blow-up rate `(4.20)` as
   $s \to +\infty$.
4. Asymptotics of $G(s) = Q(V(s))$ and $G'(s)$ as $s \to \pm\infty$ (`(4.22)`–`(4.30)`).
5. Reconstruction of radial monopole profiles `(profileKFromV, profileUFromV)` solving
   `IsMonopoleBVP` from a normalized solution of `IsModifiedBVP`, together with the sharp radial
   asymptotics `(4.33)` and `(4.35)`–`(4.37)` at $r \to \infty$ and $r \to 0^+$.

## Main declarations

- `Papers.«arxiv-1003.1441».shootSol_two_sided_exp_four`,
  `exists_two_sided_exp_four_of_isModifiedBVP`, `shootSol_add_one_decay`,
  `isModifiedBVP_decay_atBot`, `isModifiedBVP_deriv2_neg`.
- `deriv_shootVel_neg_of_mem_betaZero`, `strictAntiOn_shootVel_of_mem_betaZero`,
  `shootVel_lt_sub_prev`, `deriv_isBigO_exp_four_atBot`, `deriv_isBigO_exp_three_atBot`,
  `tendsto_deriv_mul_exp_neg_three_atBot`.
- `sigmaIntegral`, `sigmaLimit`, `exp_neg_three_mul_deriv_eq`,
  `deriv_eq_neg_add_sigmaIntegral_mul_exp`, `tendsto_sigmaIntegral_atTop`,
  `tendsto_mul_exp_neg_three_atTop`, `isModifiedBVP_isTheta_exp_three_atTop`.
- `hasDerivAt_qOfV_comp`, `tendsto_qOfV_div_atTop`, `eventually_qOfV_sandwich_atTop`,
  `deriv_qOfV_sub_isBigO_atTop`, `add_one_add_half_sq_qOfV_isBigO_atBot`,
  `qOfV_isTheta_exp_two_atBot`, `one_sub_exp_qOfV_div_isBigO_atBot`,
  `deriv_qOfV_isBigO_exp_two_atBot`.
- `profileKFromV`, `profileUFromV`, `isMonopoleBVP_profileFromV`,
  `strictMono_and_anti_profileFromV`, `profileFromV_asymptotics`.

## Source correspondence

- `main.tex:684-720` (`(4.16)`–`(4.17)` and $V'' < 0$): `shootSol_two_sided_exp_four`,
  `exists_two_sided_exp_four_of_isModifiedBVP`, `shootSol_add_one_decay`,
  `shootSol_add_one_decay_of_mem_betaZero`, `isModifiedBVP_decay_atBot`, `critSol_decay_atBot`,
  `isModifiedBVP_deriv2_neg`.
- `main.tex:723-743` (`(4.18)`–`(4.20)`): `sigmaIntegral`, `sigmaLimit`,
  `exp_neg_three_mul_deriv_eq`, `deriv_eq_neg_add_sigmaIntegral_mul_exp`,
  `tendsto_sigmaIntegral_atTop`, `tendsto_mul_exp_neg_three_atTop`,
  `isModifiedBVP_isTheta_exp_three_atTop`.
- `main.tex:744-753, 814-826` (`(4.21)`, `(4.27)`, `(4.28)`):
  `deriv_shootVel_neg_of_mem_betaZero`, `strictAntiOn_shootVel_of_mem_betaZero`,
  `shootVel_lt_sub_prev`, `deriv_isBigO_exp_four_atBot`, `deriv_isBigO_exp_three_atBot`,
  `deriv_isBigO_exp_four_sub_atBot`, `tendsto_deriv_mul_exp_neg_three_atBot`.
- `main.tex:774-837` (`(4.22)`–`(4.26)`, `(4.29)`–`(4.30)`): `hasDerivAt_qOfV_comp`,
  `tendsto_inv_one_sub_exp_qOfV_atTop`, `tendsto_qOfV_div_atTop`,
  `eventually_qOfV_sandwich_atTop`, `deriv_qOfV_sub_isBigO_atTop`,
  `add_one_add_half_sq_qOfV_isBigO_atBot`, `qOfV_isTheta_exp_two_atBot`, `qOfV_decay_atBot`,
  `one_sub_exp_qOfV_div_isBigO_atBot`, `deriv_qOfV_isBigO_exp_two_atBot`,
  `deriv_qOfV_isBigO_exp_two_sub_atBot`.
- `main.tex:839-876` (`(4.31)`–`(4.37)`): `profileKFromV`, `profileUFromV`,
  `hasDerivAt_profileKFromV`, `hasDerivAt_profileUFromV`, `isMonopoleBVP_profileFromV`,
  `strictMono_and_anti_profileFromV`, `profileFromV_asymptotics`.

## Formalization notes

- In `(4.20)` (`main.tex:739`), integrating $V'(s) = -(n + \sigma(s)) e^{3s}$ from `(4.19)` yields
  the asymptotic coefficient $-(n + \lim_{s \to \infty} \sigma(s)) / 3$ rather than an exact
  equality without $1/3$; `tendsto_mul_exp_neg_three_atTop` proves
  $\lim_{s \to \infty} V(s) e^{-3s} = -(-V'(0) + \sigma(\infty)) / 3$.
- In `main.tex:815`, `(4.3)` reads $V_{tt} + 3 V_t = R(V) < 0$, so $V_t > 0$ implies $V_{tt} < 0$
  (rather than the printed typo $V_{tt} > 0$), which is why $V_t$ is strictly decreasing on
  $[0, \infty)$ (`deriv_shootVel_neg_of_mem_betaZero`, `strictAntiOn_shootVel_of_mem_betaZero`).
-/

public section

namespace Papers.arxiv_1003_1441

open Asymptotics Filter MeasureTheory Set Topology

/-! ### 1. Critical Velocity Antitonicity and Sharp Exponential Decay as $t \to \infty$ -/

private lemma hasDerivAt_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    HasDerivAt V (deriv V s) s := by
  obtain ⟨V', hV, _, _, _⟩ := h
  exact (hV s).deriv ▸ hV s

private lemma hasDerivAt_deriv_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    HasDerivAt (deriv V) (3 * deriv V s + monopoleRHS (V s)) s := by
  obtain ⟨V', hV, hV', _, _⟩ := h
  have heq : deriv V = V' := funext fun u ↦ (hV u).deriv
  exact heq ▸ hV' s

private lemma hasDerivAt_exp_linear (c t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t :=
  ((hasDerivAt_id t).const_mul c).exp.congr_deriv (by simp only [id_eq]; ring)

private lemma mul_exp_cancel (c t x : ℝ) :
    Real.exp (c * t) * x * Real.exp (-c * t) = x := by
  rw [mul_right_comm, ← Real.exp_add]
  simp [neg_mul]

private lemma tendsto_exp_neg_const_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun t ↦ by simp [neg_mul]
  exact Real.tendsto_exp_atBot.comp hlin

private lemma monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hpos : ∀ t > a, 0 ≤ f' t) :
    MonotoneOn f (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact (hf t).deriv ▸ hpos t ht

private lemma antitoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hneg : ∀ t > a, f' t ≤ 0) :
    AntitoneOn f (Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact (hf t).deriv ▸ hneg t ht

private lemma qOfV_sq_sandwich_of_ge_neg_one {V : ℝ} (hV : V < -1) (hG : -1 ≤ qOfV V) :
    2 * (-(V + 1)) ≤ (-qOfV V) ^ 2 ∧ (-qOfV V) ^ 2 ≤ 2 * Real.exp 1 * (-(V + 1)) := by
  set G : ℝ := qOfV V
  have hG0 : G < 0 := qOfV_lt_zero hV
  have hv_eq : -(V + 1) = Real.exp G - 1 - G := by linarith [qOfV_sub_exp hV]
  have hquad := exp_sub_one_sub_bounds hG hG0.le
  refine ⟨by nlinarith [hv_eq, hquad.2], ?_⟩
  have h1 : Real.exp (-1) / 2 * (-G) ^ 2 ≤ -(V + 1) := by nlinarith [hv_eq, hquad.1]
  have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * Real.exp 1 by positivity)
  have he1 : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- For $m < -1$ and $n \in \beta^0(m)$, $V_{tt}(t; m, n) < 0$ for all $t \ge 0$. -/
lemma deriv_shootVel_neg_of_mem_betaZero {m n t : ℝ} (hm : m < -1) (hn : n ∈ betaZero m)
    (ht : 0 ≤ t) : deriv (shootVel m n) t < 0 := by
  rw [(hasDerivAt_shootVel m n t).deriv]
  have hsol : shootSol m n t < -1 := shootSol_lt_neg_one_of_mem_betaZero hm hn ht
  have hvel : 0 < shootVel m n t := by
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa using pos_of_mem_betaZero hm hn
    · exact ((mem_betaZero_iff.mp hn) t ht0).1
  linarith [monopoleRHS_lt_zero hsol]

/-- For $m < -1$ and $n \in \beta^0(m)$, $V_t(t; m, n)$ is strictly decreasing on
$[0, \infty)$. -/
lemma strictAntiOn_shootVel_of_mem_betaZero {m n : ℝ} (hm : m < -1) (hn : n ∈ betaZero m) :
    StrictAntiOn (shootVel m n) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_shootVel_apply m n).continuousOn
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact deriv_shootVel_neg_of_mem_betaZero hm hn ht.le

private lemma shootVel_bounds_of_mem_betaZero {m n t : ℝ} (hm : m < -1) (hn : n ∈ betaZero m)
    (ht : 0 ≤ t) : 0 < shootVel m n t ∧ shootVel m n t ≤ n := by
  refine ⟨?_,
    by simpa using (strictAntiOn_shootVel_of_mem_betaZero hm hn).antitoneOn le_rfl ht ht⟩
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simpa using pos_of_mem_betaZero hm hn
  · exact ((mem_betaZero_iff.mp hn) t ht0).1

/-- Sharp two-sided $e^{-4t}$ decay of $V(t; m, \mathrm{shootSlope}\ m) + 1$ on $[0, \infty)$. -/
theorem shootSol_two_sided_exp_four {m : ℝ} (hm : m < -1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ t ≥ (0 : ℝ),
      -C₂ * Real.exp (-4 * t) ≤ shootSol m (shootSlope m) t + 1 ∧
        shootSol m (shootSlope m) t + 1 ≤ -C₁ * Real.exp (-4 * t) := by
  set n : ℝ := shootSlope m
  have hn : n ∈ betaZero m := shootSlope_mem_betaZero hm
  let v : ℝ → ℝ := fun t ↦ shootSol m n t + 1
  let w : ℝ → ℝ := fun t ↦ shootVel m n t + 4 * v t
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (shootVel m n t) t := fun t ↦
    (hasDerivAt_shootSol m n t).add_const 1
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (shootVel m n t + monopoleRHS (shootSol m n t)) t :=
    fun t ↦ ((hasDerivAt_shootVel m n t).fun_add ((hv_deriv t).const_mul 4)).congr_deriv (by ring)
  have hv_bounds : ∀ t ≥ (0 : ℝ), m + 1 ≤ v t ∧ v t < 0 := fun t ht ↦ by
    have hge : m ≤ shootSol m n t := by
      simpa using (strictMonoOn_shootSol_of_mem_betaZero hn).monotoneOn le_rfl ht ht
    have hlt := shootSol_lt_neg_one_of_mem_betaZero hm hn ht
    exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  let W : ℝ → ℝ := fun t ↦ Real.exp (-1 * t) * w t
  have hW_deriv : ∀ t : ℝ,
      HasDerivAt W (Real.exp (-1 * t) * (monopoleRHS (shootSol m n t) - 4 * v t)) t := fun t ↦
    ((hasDerivAt_exp_linear (-1) t).mul (hw_deriv t)).congr_deriv (by dsimp [w]; ring)
  have hW_mono : StrictMonoOn W (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hW_deriv t).continuousAt).continuousOn
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hW_deriv t).deriv]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr
      (four_mul_add_one_lt_monopoleRHS (shootSol_lt_neg_one_of_mem_betaZero hm hn ht.le)))
  have hW_tendsto : Tendsto W atTop (𝓝 0) := by
    have hexp1 := tendsto_exp_neg_const_atTop (c := 1) one_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [zero_mul] using hexp1.mul_const (4 * (m + 1)))
      (by simpa only [zero_mul] using hexp1.mul_const n) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [W, w]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(hv_bounds t ht).1, (shootVel_bounds_of_mem_betaZero hm hn ht).1])
        (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [W, w]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(hv_bounds t ht).2, (shootVel_bounds_of_mem_betaZero hm hn ht).2])
        (Real.exp_pos _).le
  have hw_neg : ∀ t ≥ (0 : ℝ), w t < 0 := fun t ht ↦ by
    have hlt : W t < W (t + 1) := hW_mono ht (mem_Ici.mpr (by linarith)) (by linarith)
    have hle0 : W (t + 1) ≤ 0 := ge_of_tendsto hW_tendsto
      ((eventually_ge_atTop (t + 1)).mono fun u hu ↦
        hW_mono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hu)
    exact neg_of_mul_neg_right (hlt.trans_le hle0) (Real.exp_pos _).le
  let F : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * v t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (Real.exp (4 * t) * w t) t := fun t ↦
    ((hasDerivAt_exp_linear 4 t).mul (hv_deriv t)).congr_deriv (by dsimp [w]; ring)
  have hF_anti : AntitoneOn F (Ici 0) := antitoneOn_Ici_of_hasDerivAt hF_deriv fun t ht ↦
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (hw_neg t ht.le)).le
  -- Bootstrap lower bound via z(t) = V_t + (7/2) v(t) and cubic remainder on R(V) - 4(V + 1).
  have hG_tendsto : Tendsto (fun t ↦ qOfV (shootSol m n t)) atTop (𝓝 0) := by
    rw [← qOfV_neg_one]
    exact (continuous_qOfV.continuousAt (x := -1)).tendsto.comp
      (tendsto_shootSol_atTop_of_mem_betaZero hm hn)
  have hδ : 0 < min (1 : ℝ) (Real.exp (-1) / 4) := lt_min one_pos (by positivity)
  obtain ⟨T₀, hT₀_ge, hT₀_G⟩ : ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      -min (1 : ℝ) (Real.exp (-1) / 4) < qOfV (shootSol m n t) := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hG_tendsto.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ)))
    exact ⟨max 0 T₁, le_max_left 0 T₁,
      fun t ht ↦ mem_Ioi.mp (hT₁ t ((le_max_right 0 T₁).trans ht))⟩
  have hRHS_lt : ∀ t ≥ T₀, monopoleRHS (shootSol m n t) < (7 / 4 : ℝ) * v t := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT₀_ge.trans ht
    have hsol : shootSol m n t < -1 := shootSol_lt_neg_one_of_mem_betaZero hm hn ht0
    set G : ℝ := qOfV (shootSol m n t)
    have hG0 : G < 0 := qOfV_lt_zero hsol
    have hG1 : -1 ≤ G := by linarith [hT₀_G t ht, min_le_left (1 : ℝ) (Real.exp (-1) / 4)]
    have hG_small : -G < Real.exp (-1) / 4 := by
      linarith [hT₀_G t ht, min_le_right (1 : ℝ) (Real.exp (-1) / 4)]
    have hv_eq : -v t = Real.exp G - 1 - G := by dsimp [v]; linarith [qOfV_sub_exp hsol]
    have hquad := (exp_sub_one_sub_bounds hG1 hG0.le).1
    have hcub := (monopoleRHS_sub_four_mul_le hsol).2
    have hstep : 4 * (-G) ^ 3 < Real.exp (-1) * G ^ 2 := by
      have hsq_pos : 0 < G ^ 2 := sq_pos_of_neg hG0
      nlinarith
    have hv_neg : v t < 0 := (hv_bounds t ht0).2
    dsimp [v] at hv_eq hcub hv_neg ⊢
    linarith
  let z : ℝ → ℝ := fun t ↦ shootVel m n t + (7 / 2 : ℝ) * v t
  let Z : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t) * z t
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z
      (Real.exp (-(1 / 2 : ℝ) * t) * (monopoleRHS (shootSol m n t) - (7 / 4 : ℝ) * v t)) t :=
    fun t ↦
      ((hasDerivAt_exp_linear (-(1 / 2 : ℝ)) t).mul
        ((hasDerivAt_shootVel m n t).fun_add ((hv_deriv t).const_mul (7 / 2 : ℝ)))).congr_deriv
        (by ring)
  have hZ_anti : StrictAntiOn Z (Ici T₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici T₀)
      (continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t).continuousAt).continuousOn
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hZ_deriv t).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (hRHS_lt t ht.le))
  have hZ_tendsto : Tendsto Z atTop (𝓝 0) := by
    have hexp_half := tendsto_exp_neg_const_atTop (c := 1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [zero_mul] using hexp_half.mul_const ((7 / 2 : ℝ) * (m + 1)))
      (by simpa only [zero_mul] using hexp_half.mul_const n) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Z, z]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(hv_bounds t ht).1, (shootVel_bounds_of_mem_betaZero hm hn ht).1])
        (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Z, z]
      exact mul_le_mul_of_nonneg_left
        (by linarith [(hv_bounds t ht).2, (shootVel_bounds_of_mem_betaZero hm hn ht).2])
        (Real.exp_pos _).le
  have hz_pos : ∀ t ≥ T₀, 0 < z t := fun t ht ↦ by
    have hgt : Z (t + 1) < Z t := hZ_anti ht (mem_Ici.mpr (by linarith)) (by linarith)
    have hge0 : 0 ≤ Z (t + 1) := le_of_tendsto hZ_tendsto
      ((eventually_ge_atTop (t + 1)).mono fun u hu ↦
        hZ_anti.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hu)
    exact pos_of_mul_pos_right (hge0.trans_lt hgt) (Real.exp_pos _).le
  let H : ℝ → ℝ := fun t ↦ Real.exp ((7 / 2 : ℝ) * t) * v t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.exp ((7 / 2 : ℝ) * t) * z t) t := fun t ↦
    ((hasDerivAt_exp_linear (7 / 2 : ℝ) t).mul (hv_deriv t)).congr_deriv (by dsimp [z]; ring)
  have hH_mono : MonotoneOn H (Ici T₀) := monotoneOn_Ici_of_hasDerivAt hH_deriv fun t ht ↦
    (mul_pos (Real.exp_pos _) (hz_pos t ht.le)).le
  let K₁ : ℝ := -H T₀
  have hK₁_pos : 0 < K₁ :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (hv_bounds T₀ hT₀_ge).2)
  have hv_stepA : ∀ t ≥ T₀, -v t ≤ K₁ * Real.exp (-(7 / 2 : ℝ) * t) := fun t ht ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hH_mono le_rfl ht ht)
      (Real.exp_pos (-(7 / 2 : ℝ) * t)).le
    dsimp only [H] at hmul
    rw [mul_exp_cancel (7 / 2 : ℝ) t (v t)] at hmul
    dsimp only [K₁, H]
    linarith
  let K₂ : ℝ := Real.sqrt (2 * Real.exp 1 * K₁)
  have hK₂_pos : 0 < K₂ := Real.sqrt_pos.mpr (by positivity)
  let C₃ : ℝ := 4 * K₂ ^ 3
  have hW'_le : ∀ t ≥ T₀,
      Real.exp (-1 * t) * (monopoleRHS (shootSol m n t) - 4 * v t) ≤
        C₃ * Real.exp (-(25 / 4 : ℝ) * t) := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT₀_ge.trans ht
    have hsol : shootSol m n t < -1 := shootSol_lt_neg_one_of_mem_betaZero hm hn ht0
    set G : ℝ := qOfV (shootSol m n t)
    have hG0 : G < 0 := qOfV_lt_zero hsol
    have hG1 : -1 ≤ G := by linarith [hT₀_G t ht, min_le_left (1 : ℝ) (Real.exp (-1) / 4)]
    have hsq_le : (-G) ^ 2 ≤ (K₂ * Real.exp (-(7 / 4 : ℝ) * t)) ^ 2 := by
      have hsand := (qOfV_sq_sandwich_of_ge_neg_one hsol hG1).2
      have hstep := hv_stepA t ht
      have hrhs : (K₂ * Real.exp (-(7 / 4 : ℝ) * t)) ^ 2 =
          2 * Real.exp 1 * (K₁ * Real.exp (-(7 / 2 : ℝ) * t)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        ring_nf
      dsimp only [v] at hstep
      have hle2 : 2 * Real.exp 1 * -(shootSol m n t + 1) ≤
          2 * Real.exp 1 * (K₁ * Real.exp (-(7 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      linarith
    have hG_le : -G ≤ K₂ * Real.exp (-(7 / 4 : ℝ) * t) := by
      have hb : 0 < K₂ * Real.exp (-(7 / 4 : ℝ) * t) := by positivity
      nlinarith
    have hcub_le : 4 * (-G) ^ 3 ≤ C₃ * Real.exp (-(21 / 4 : ℝ) * t) := by
      have hpow : (-G) ^ 3 ≤ (K₂ * Real.exp (-(7 / 4 : ℝ) * t)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hG_le 3
      calc
        4 * (-G) ^ 3 ≤ 4 * (K₂ * Real.exp (-(7 / 4 : ℝ) * t)) ^ 3 := by linarith
        _ = C₃ * (Real.exp (-(7 / 4 : ℝ) * t)) ^ 3 := by dsimp [C₃]; ring
        _ = C₃ * Real.exp (-(21 / 4 : ℝ) * t) := by rw [← Real.exp_nat_mul]; ring_nf
    calc
      Real.exp (-1 * t) * (monopoleRHS (shootSol m n t) - 4 * v t) ≤
          Real.exp (-1 * t) * (4 * (-G) ^ 3) :=
        mul_le_mul_of_nonneg_left (monopoleRHS_sub_four_mul_le hsol).2 (Real.exp_pos _).le
      _ ≤ Real.exp (-1 * t) * (C₃ * Real.exp (-(21 / 4 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hcub_le (Real.exp_pos _).le
      _ = C₃ * (Real.exp (-1 * t) * Real.exp (-(21 / 4 : ℝ) * t)) := by ring
      _ = C₃ * Real.exp (-(25 / 4 : ℝ) * t) := by rw [← Real.exp_add]; ring_nf
  let Ψ : ℝ → ℝ := fun t ↦ -((4 / 25 : ℝ) * C₃) * Real.exp (-(25 / 4 : ℝ) * t)
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (C₃ * Real.exp (-(25 / 4 : ℝ) * t)) t := fun t ↦
    ((hasDerivAt_exp_linear (-(25 / 4 : ℝ)) t).const_mul (-((4 / 25 : ℝ) * C₃))).congr_deriv
      (by ring)
  have hWΨ_anti : AntitoneOn (fun t ↦ W t - Ψ t) (Ici T₀) :=
    antitoneOn_Ici_of_hasDerivAt (fun t ↦ (hW_deriv t).fun_sub (hΨ_deriv t)) fun t ht ↦ by
      linarith [hW'_le t ht.le]
  have hWΨ_tendsto : Tendsto (fun t ↦ W t - Ψ t) atTop (𝓝 0) := by
    have hΨ0 : Tendsto Ψ atTop (𝓝 0) := by
      simpa [Ψ] using (tendsto_exp_neg_const_atTop (c := 25 / 4) (by norm_num)).const_mul
        (-((4 / 25 : ℝ) * C₃))
    simpa using hW_tendsto.sub hΨ0
  let C₄ : ℝ := (4 / 25 : ℝ) * C₃
  have hF'_ge : ∀ t ≥ T₀, -C₄ * Real.exp (-(5 / 4 : ℝ) * t) ≤ Real.exp (4 * t) * w t :=
    fun t ht ↦ by
      have hge0 : 0 ≤ W t - Ψ t :=
        le_of_tendsto hWΨ_tendsto ((eventually_ge_atTop t).mono fun u hu ↦
          hWΨ_anti ht (ht.trans hu) hu)
      have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hge0) (Real.exp_pos (5 * t)).le
      have hleft : Real.exp (5 * t) * Ψ t = -C₄ * Real.exp (-(5 / 4 : ℝ) * t) := by
        dsimp [Ψ, C₄]
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
      have hright : Real.exp (5 * t) * W t = Real.exp (4 * t) * w t := by
        dsimp [W]
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
      rwa [hleft, hright] at hmul
  let Φ : ℝ → ℝ := fun t ↦ (4 / 5 : ℝ) * C₄ * Real.exp (-(5 / 4 : ℝ) * t)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (-C₄ * Real.exp (-(5 / 4 : ℝ) * t)) t := fun t ↦
    ((hasDerivAt_exp_linear (-(5 / 4 : ℝ)) t).const_mul ((4 / 5 : ℝ) * C₄)).congr_deriv (by ring)
  have hFΦ_mono : MonotoneOn (fun t ↦ F t - Φ t) (Ici T₀) :=
    monotoneOn_Ici_of_hasDerivAt (fun t ↦ (hF_deriv t).fun_sub (hΦ_deriv t)) fun t ht ↦ by
      linarith [hF'_ge t ht.le]
  let C₁ : ℝ := -(m + 1)
  let C₂ : ℝ := Φ T₀ - F T₀
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  have hΦ_pos : ∀ t : ℝ, 0 < Φ t := fun t ↦ by dsimp [Φ, C₄, C₃]; positivity
  have hF_bounds : ∀ t ≥ (0 : ℝ), -C₂ ≤ F t ∧ F t ≤ -C₁ := fun t ht ↦ by
    have hupper : F t ≤ -C₁ := by
      have h0 : F 0 = -C₁ := by simp [F, v, C₁]
      exact h0 ▸ hF_anti le_rfl ht ht
    have hlower : -C₂ ≤ F t := by
      by_cases htT : t ≤ T₀
      · have hge := hF_anti ht hT₀_ge htT
        dsimp [C₂]; linarith [hΦ_pos T₀]
      · have ht_ge : T₀ ≤ t := (not_le.mp htT).le
        have hge := hFΦ_mono le_rfl ht_ge ht_ge
        dsimp [C₂]; linarith [hΦ_pos t]
    exact ⟨hlower, hupper⟩
  refine ⟨C₁, C₂, hC₁_pos, by linarith [(hF_bounds 0 le_rfl).1, (hF_bounds 0 le_rfl).2],
    fun t ht ↦ ?_⟩
  have hb := hF_bounds t ht
  have h1 := mul_le_mul_of_nonneg_right hb.1 (Real.exp_pos (-4 * t)).le
  have h2 := mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos (-4 * t)).le
  dsimp only [F, v] at h1 h2
  rw [mul_exp_cancel 4 t (shootSol m n t + 1)] at h1 h2
  exact ⟨h1, h2⟩

/-- Every solution $V$ of `IsModifiedBVP` satisfies a sharp two-sided $e^{4s}$ bound on
$(-\infty, 0]$. -/
theorem exists_two_sided_exp_four_of_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ s ≤ (0 : ℝ),
      -C₂ * Real.exp (4 * s) ≤ V s + 1 ∧ V s + 1 ≤ -C₁ * Real.exp (4 * s) := by
  obtain ⟨C₁, C₂, hC₁, hle, hbound⟩ := shootSol_two_sided_exp_four (isModifiedBVP_lt_neg_one h 0)
  refine ⟨C₁, C₂, hC₁, hle, fun s hs ↦ ?_⟩
  have hb := hbound (-s) (neg_nonneg.mpr hs)
  rw [(isModifiedBVP_eq_critSol_zero h).2 s, critSol_apply]
  simpa [mul_neg] using hb

/-- Exponential decay of $V(t; m, \mathrm{shootSlope}\ m) + 1$ on $[0, \infty)$ for
$\varepsilon \in (0, 1)$. -/
theorem shootSol_add_one_decay {m ε : ℝ} (hm : m < -1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      -C * Real.exp (-4 * (1 - ε) * t) < shootSol m (shootSlope m) t + 1 ∧
        shootSol m (shootSlope m) t + 1 < 0 := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hbound⟩ := shootSol_two_sided_exp_four hm
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hC₂_lt : C₂ < C₂ / (1 - ε) := (lt_div_iff₀ h1ε).mpr (by nlinarith)
  refine ⟨C₂ / (1 - ε), div_pos hC₂ h1ε, fun t ht ↦ ?_⟩
  have hb := hbound t ht
  have hexp_le : Real.exp (-4 * t) ≤ Real.exp (-4 * (1 - ε) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hstrict : -(C₂ / (1 - ε)) * Real.exp (-4 * (1 - ε) * t) < -C₂ * Real.exp (-4 * t) := by
    nlinarith [Real.exp_pos (-4 * (1 - ε) * t), Real.exp_pos (-4 * t)]
  have hneg : -C₁ * Real.exp (-4 * t) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC₁) (Real.exp_pos _)
  exact ⟨hstrict.trans_le hb.1, hb.2.trans_lt hneg⟩

/-- Exponential decay of $V(t; m, n) + 1$ on $[0, \infty)$ for $n \in \beta^0(m)$ and
$\varepsilon \in (0, 1)$. -/
theorem shootSol_add_one_decay_of_mem_betaZero {m n ε : ℝ} (hm : m < -1) (hn : n ∈ betaZero m)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      -C * Real.exp (-4 * (1 - ε) * t) < shootSol m n t + 1 ∧ shootSol m n t + 1 < 0 := by
  rw [eq_shootSlope_of_mem_betaZero hm hn]
  exact shootSol_add_one_decay hm hε₀ hε₁

/-- Exponential decay of $V(s)$ toward $-1$ on $(-\infty, 0]$ for $\varepsilon \in (0, 1)$. -/
theorem isModifiedBVP_decay_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ s ≤ (0 : ℝ),
      -1 - C * Real.exp (4 * (1 - ε) * s) < V s ∧ V s < -1 := by
  obtain ⟨C, hC, hdec⟩ := shootSol_add_one_decay (isModifiedBVP_lt_neg_one h 0) hε₀ hε₁
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have hb := hdec (-s) (neg_nonneg.mpr hs)
  rw [(isModifiedBVP_eq_critSol_zero h).2 s, critSol_apply]
  have hexp : -4 * (1 - ε) * (-s) = 4 * (1 - ε) * s := by ring
  rw [hexp] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Exponential decay of `critSol m` toward $-1$ on $(-\infty, 0]$ for $m < -1$ and
$\varepsilon \in (0, 1)$. -/
theorem critSol_decay_atBot {m ε : ℝ} (hm : m < -1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ s ≤ (0 : ℝ),
      -1 - C * Real.exp (4 * (1 - ε) * s) < critSol m s ∧ critSol m s < -1 :=
  isModifiedBVP_decay_atBot (isModifiedBVP_critSol hm) hε₀ hε₁

/-- Any solution $V$ of `IsModifiedBVP` has strictly negative second derivative everywhere on
$\mathbb{R}$. -/
lemma isModifiedBVP_deriv2_neg {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    deriv (deriv V) s < 0 := by
  rw [(hasDerivAt_deriv_isModifiedBVP h s).deriv]
  linarith [isModifiedBVP_deriv_neg h s, monopoleRHS_lt_zero (isModifiedBVP_lt_neg_one h s)]

/-! ### 2. Finite-Difference Velocity Bound and Derivative Decay as $s \to -\infty$ -/

/-- For $m < -1$ and $t \ge 1$, $0 < V_t(t) < V(t) - V(t - 1)$. -/
theorem shootVel_lt_sub_prev {m t : ℝ} (hm : m < -1) (ht : 1 ≤ t) :
    0 < shootVel m (shootSlope m) t ∧
      shootVel m (shootSlope m) t <
        shootSol m (shootSlope m) t - shootSol m (shootSlope m) (t - 1) := by
  have hn : shootSlope m ∈ betaZero m := shootSlope_mem_betaZero hm
  refine ⟨((mem_betaZero_iff.mp hn) t (by linarith)).1, ?_⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (shootSol m (shootSlope m))
    (shootVel m (shootSlope m)) (by linarith : t - 1 < t)
    (continuous_shootSol_apply m (shootSlope m)).continuousOn
    fun u _ ↦ hasDerivAt_shootSol m (shootSlope m) u
  have hlt := strictAntiOn_shootVel_of_mem_betaZero hm hn
    (mem_Ici.mpr (by linarith [hξ.1])) (mem_Ici.mpr (by linarith)) hξ.2
  have hsub : (shootSol m (shootSlope m) t - shootSol m (shootSlope m) (t - 1)) /
      (t - (t - 1)) = shootSol m (shootSlope m) t - shootSol m (shootSlope m) (t - 1) := by ring
  rwa [hslope, hsub] at hlt

private lemma neg_deriv_lt_sub_succ_of_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V)
    {s : ℝ} (hs : s ≤ -1) : 0 < -deriv V s ∧ -deriv V s < V s - V (s + 1) := by
  set m : ℝ := V 0
  have hm : m < -1 := isModifiedBVP_lt_neg_one h 0
  have hV_s := (isModifiedBVP_eq_critSol_zero h).2
  have hV_fn : V = critSol m := funext hV_s
  have hderiv_eq : -deriv V s = shootVel m (shootSlope m) (-s) := by
    rw [hV_fn, (hasDerivAt_critSol m s).deriv, critVel_apply, neg_neg]
  have hprev := shootVel_lt_sub_prev hm (by linarith : 1 ≤ -s)
  have h1 : V s = shootSol m (shootSlope m) (-s) := by rw [hV_s s, critSol_apply]
  have h2 : V (s + 1) = shootSol m (shootSlope m) (-s - 1) := by
    have harg : -(s + 1) = -s - 1 := by ring
    rw [hV_s (s + 1), critSol_apply, harg]
  exact ⟨by linarith [hprev.1, hderiv_eq], by linarith [hprev.2, hderiv_eq, h1, h2]⟩

private lemma neg_deriv_le_exp_four_of_isModifiedBVP {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    ∃ K > (0 : ℝ), ∀ s ≤ (-1 : ℝ), 0 < -deriv V s ∧ -deriv V s ≤ K * Real.exp (4 * s) := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, htwo⟩ := exists_two_sided_exp_four_of_isModifiedBVP h
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  refine ⟨C₂ * Real.exp 4, by positivity, fun s hs ↦ ?_⟩
  obtain ⟨hpos, hdiff⟩ := neg_deriv_lt_sub_succ_of_isModifiedBVP h hs
  have hb_s1 := (htwo (s + 1) (by linarith)).1
  have hv_s : V s + 1 < 0 := by linarith [isModifiedBVP_lt_neg_one h s]
  have hexp_add : C₂ * Real.exp (4 * (s + 1)) = C₂ * Real.exp 4 * Real.exp (4 * s) := by
    rw [show 4 * (s + 1) = 4 * s + 4 by ring, Real.exp_add]
    ring
  exact ⟨hpos, by linarith⟩

/-- Sharp $O(e^{4s})$ decay of $V'(s)$ as $s \to -\infty$ for any solution of `IsModifiedBVP`. -/
theorem deriv_isBigO_exp_four_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    deriv V =O[atBot] (fun s ↦ Real.exp (4 * s)) := by
  obtain ⟨K, _, hK⟩ := neg_deriv_le_exp_four_of_isModifiedBVP h
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
  obtain ⟨hpos, hle⟩ := hK s hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_neg (by linarith), abs_of_pos (Real.exp_pos _)]
  exact hle

/-- Exponential $O(e^{3s})$ decay of $V'(s)$ as $s \to -\infty$. -/
theorem deriv_isBigO_exp_three_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    deriv V =O[atBot] (fun s ↦ Real.exp (3 * s)) := by
  refine (deriv_isBigO_exp_four_atBot h).trans (IsBigO.of_bound' ?_)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Exponential $O(e^{4(1 - \varepsilon)s})$ decay of $V'(s)$ as $s \to -\infty$ for
$\varepsilon \in (0, 1)$. -/
theorem deriv_isBigO_exp_four_sub_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    deriv V =O[atBot] (fun s ↦ Real.exp (4 * (1 - ε) * s)) := by
  obtain ⟨C, _, hdec⟩ := isModifiedBVP_decay_atBot h hε₀ hε₁
  refine IsBigO.of_bound (C * Real.exp (4 * (1 - ε))) ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
  obtain ⟨hpos, hdiff⟩ := neg_deriv_lt_sub_succ_of_isModifiedBVP h hs
  have hb_s1 := (hdec (s + 1) (by linarith)).1
  have hv_s : V s < -1 := (hdec s (by linarith)).2
  have hexp_add : C * Real.exp (4 * (1 - ε) * (s + 1)) =
      C * Real.exp (4 * (1 - ε)) * Real.exp (4 * (1 - ε) * s) := by
    rw [show 4 * (1 - ε) * (s + 1) = 4 * (1 - ε) * s + 4 * (1 - ε) by ring, Real.exp_add]
    ring
  simp only [Real.norm_eq_abs]
  rw [abs_of_neg (by linarith), abs_of_pos (Real.exp_pos _)]
  linarith

/-- For any solution $V$ of `IsModifiedBVP`, $V'(s) e^{-3s} \to 0$ as $s \to -\infty$. -/
theorem tendsto_deriv_mul_exp_neg_three_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ deriv V s * Real.exp (-3 * s)) atBot (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := neg_deriv_le_exp_four_of_isModifiedBVP h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using Real.tendsto_exp_atBot.const_mul (-K)) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    have hmul := mul_le_mul_of_nonneg_right (hK s hs).2 (Real.exp_pos (-3 * s)).le
    have hexp : K * Real.exp (4 * s) * Real.exp (-3 * s) = K * Real.exp s := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    linarith
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    exact (mul_neg_of_neg_of_pos (by linarith [(hK s hs).1]) (Real.exp_pos _)).le

/-! ### 3. Forward Blow-Up Integral $\sigma(s)$ and Sharp Rate as $s \to +\infty$ -/

/-- Forward blow-up integral $\sigma(s) = 2 \int_0^s (1 - e^{Q(V(u))})^2 e^{-3u}\,du$. -/
noncomputable def sigmaIntegral (V : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..s, (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u)

lemma sigmaIntegral_def :
    sigmaIntegral = fun V s ↦
      2 * ∫ u in (0 : ℝ)..s, (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u) := by
  rfl

@[simp, grind =]
lemma sigmaIntegral_apply (V : ℝ → ℝ) (s : ℝ) :
    sigmaIntegral V s =
      2 * ∫ u in (0 : ℝ)..s, (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u) := by
  rfl

lemma sigmaIntegral_zero (V : ℝ → ℝ) : sigmaIntegral V 0 = 0 := by
  simp [sigmaIntegral_apply]

private lemma continuous_sigmaIntegrand {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Continuous fun u ↦ (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u) := by
  have hV : Continuous V :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_isModifiedBVP h s).continuousAt
  have hq : Continuous fun u ↦ qOfV (V u) := continuous_qOfV.comp hV
  fun_prop

private lemma hasDerivAt_exp_neg_three_mul_deriv {V : ℝ → ℝ} (h : IsModifiedBVP V) (u : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-3 * x) * deriv V x)
      (-2 * ((1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u))) u := by
  have hmul : HasDerivAt (fun x ↦ Real.exp (-3 * x) * deriv V x)
      (Real.exp (-3 * u) * monopoleRHS (V u)) u :=
    ((hasDerivAt_exp_linear (-3) u).mul (hasDerivAt_deriv_isModifiedBVP h u)).congr_deriv
      (by ring)
  exact hmul.congr_deriv (by rw [monopoleRHS_of_lt (isModifiedBVP_lt_neg_one h u)]; ring)

/-- Exact integrated identity $e^{-3s} V'(s) = V'(0) - \sigma(s)$ on $\mathbb{R}$. -/
theorem exp_neg_three_mul_deriv_eq {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    Real.exp (-3 * s) * deriv V s = deriv V 0 - sigmaIntegral V s := by
  have hcont : Continuous fun u ↦ -2 * ((1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u)) :=
    continuous_const.mul (continuous_sigmaIntegrand h)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_exp_neg_three_mul_deriv h u) (hcont.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [mul_zero, Real.exp_zero, one_mul] at hftc
  rw [sigmaIntegral_apply]
  linarith

/-- Exact forward velocity representation $V'(s) = -(-V'(0) + \sigma(s)) e^{3s}$ on
$\mathbb{R}$. -/
theorem deriv_eq_neg_add_sigmaIntegral_mul_exp {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    deriv V s = -(-deriv V 0 + sigmaIntegral V s) * Real.exp (3 * s) := by
  have hmul := congrArg (fun x ↦ x * Real.exp (3 * s)) (exp_neg_three_mul_deriv_eq h s)
  have hleft : Real.exp (-3 * s) * deriv V s * Real.exp (3 * s) = deriv V s := by
    simpa using mul_exp_cancel (-3) s (deriv V s)
  change Real.exp (-3 * s) * deriv V s * Real.exp (3 * s) =
    (deriv V 0 - sigmaIntegral V s) * Real.exp (3 * s) at hmul
  rw [hleft] at hmul
  linarith

/-- For any solution $V$ of `IsModifiedBVP`, `sigmaIntegral V` is strictly increasing on
$[0, \infty)$. -/
lemma strictMonoOn_sigmaIntegral {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    StrictMonoOn (sigmaIntegral V) (Ici 0) := by
  intro a _ b _ hab
  have hcont := continuous_sigmaIntegrand h
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  have hpos : 0 < ∫ u in a..b, (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable a b)
      (fun u _ ↦ ?_) hab
    have hexp_lt := Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one h u))
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hexp_lt)) (Real.exp_pos _)
  rw [sigmaIntegral_apply, sigmaIntegral_apply]
  linarith

/-- For any solution $V$ of `IsModifiedBVP` and $s \ge 0$, $\sigma(s) < 2 / 3$. -/
lemma sigmaIntegral_lt_two_thirds {V : ℝ → ℝ} (h : IsModifiedBVP V) {s : ℝ} (hs : 0 ≤ s) :
    sigmaIntegral V s < 2 / 3 := by
  have hcont := continuous_sigmaIntegrand h
  have hcont_exp : Continuous fun u : ℝ ↦ Real.exp (-3 * u) := by fun_prop
  have hint_le : ∫ u in (0 : ℝ)..s, (1 - Real.exp (qOfV (V u))) ^ 2 * Real.exp (-3 * u) ≤
      ∫ u in (0 : ℝ)..s, Real.exp (-3 * u) := by
    refine intervalIntegral.integral_mono_on hs (hcont.intervalIntegrable 0 s)
      (hcont_exp.intervalIntegrable 0 s) fun u _ ↦ ?_
    have h0 : 0 < Real.exp (qOfV (V u)) := Real.exp_pos _
    have h1 := Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one h u))
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith)
  have hprim : ∀ u : ℝ,
      HasDerivAt (fun x ↦ -(1 / 3 : ℝ) * Real.exp (-3 * x)) (Real.exp (-3 * u)) u := fun u ↦
    ((hasDerivAt_exp_linear (-3) u).const_mul (-(1 / 3 : ℝ))).congr_deriv (by ring)
  have hcalc : ∫ u in (0 : ℝ)..s, Real.exp (-3 * u) = (1 - Real.exp (-3 * s)) / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hprim u)
      (hcont_exp.intervalIntegrable 0 s)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [sigmaIntegral_apply]
  linarith [Real.exp_pos (-3 * s)]

/-- Asymptotic limit $\sigma(\infty) = \sup_{s \in \mathbb{R}} \sigma(\max(0, s))$ of the forward
blow-up integral. -/
noncomputable def sigmaLimit (V : ℝ → ℝ) : ℝ :=
  ⨆ s : ℝ, sigmaIntegral V (max 0 s)

lemma sigmaLimit_def : sigmaLimit = fun V ↦ ⨆ s : ℝ, sigmaIntegral V (max 0 s) := by rfl

@[simp, grind =]
lemma sigmaLimit_apply (V : ℝ → ℝ) : sigmaLimit V = ⨆ s : ℝ, sigmaIntegral V (max 0 s) := by rfl

/-- For any solution $V$ of `IsModifiedBVP`, $\sigma(s) \to \mathrm{sigmaLimit}\ V$ as
$s \to +\infty$. -/
theorem tendsto_sigmaIntegral_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (sigmaIntegral V) atTop (𝓝 (sigmaLimit V)) := by
  let f : ℝ → ℝ := fun s ↦ sigmaIntegral V (max 0 s)
  have hf_mono : Monotone f := fun a b hab ↦
    (strictMonoOn_sigmaIntegral h).monotoneOn (le_max_left 0 a) (le_max_left 0 b)
      (max_le_max le_rfl hab)
  have hf_bdd : BddAbove (range f) := ⟨2 / 3, fun _ ⟨s, hs⟩ ↦
    hs ▸ (sigmaIntegral_lt_two_thirds h (le_max_left 0 s)).le⟩
  rw [sigmaLimit_apply]
  exact (tendsto_atTop_ciSup hf_mono hf_bdd).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by simp [f, max_eq_right hs])

/-- For any solution $V$ of `IsModifiedBVP`, $0 < \mathrm{sigmaLimit}\ V \le 2 / 3$. -/
theorem sigmaLimit_bounds {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    0 < sigmaLimit V ∧ sigmaLimit V ≤ 2 / 3 := by
  let f : ℝ → ℝ := fun s ↦ sigmaIntegral V (max 0 s)
  have hf_bdd : BddAbove (range f) := ⟨2 / 3, fun _ ⟨s, hs⟩ ↦
    hs ▸ (sigmaIntegral_lt_two_thirds h (le_max_left 0 s)).le⟩
  rw [sigmaLimit_apply]
  refine ⟨?_, ciSup_le fun s ↦ (sigmaIntegral_lt_two_thirds h (le_max_left 0 s)).le⟩
  have hpos1 : 0 < sigmaIntegral V 1 := by
    simpa [sigmaIntegral_zero] using
      strictMonoOn_sigmaIntegral h (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) one_pos
  have hf1 : f 1 = sigmaIntegral V 1 := by simp [f]
  exact hpos1.trans_le (hf1 ▸ le_ciSup hf_bdd 1)

/-- For any solution $V$ of `IsModifiedBVP`, $-V'(0) + \mathrm{sigmaLimit}\ V > 0$. -/
lemma neg_deriv_zero_add_sigmaLimit_pos {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    0 < -deriv V 0 + sigmaLimit V := by
  linarith [isModifiedBVP_deriv_neg h 0, (sigmaLimit_bounds h).1]

/-- For any solution $V$ of `IsModifiedBVP`,
$-V'(s) e^{-3s} \to -V'(0) + \mathrm{sigmaLimit}\ V$ as $s \to +\infty$. -/
theorem tendsto_neg_deriv_mul_exp_neg_three_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ -deriv V s * Real.exp (-3 * s)) atTop
      (𝓝 (-deriv V 0 + sigmaLimit V)) := by
  have heq : (fun s ↦ -deriv V s * Real.exp (-3 * s)) =
      fun s ↦ -deriv V 0 + sigmaIntegral V s :=
    funext fun s ↦ by linarith [exp_neg_three_mul_deriv_eq h s]
  exact heq ▸ tendsto_const_nhds.add (tendsto_sigmaIntegral_atTop h)

/-- Sharp forward blow-up limit $\lim_{s \to +\infty} V(s) e^{-3s} =
-(-V'(0) + \mathrm{sigmaLimit}\ V) / 3$ for any solution of `IsModifiedBVP`. -/
theorem tendsto_mul_exp_neg_three_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ V s * Real.exp (-3 * s)) atTop
      (𝓝 (-((-deriv V 0 + sigmaLimit V) / 3))) := by
  set L : ℝ := -deriv V 0 + sigmaLimit V
  let w : ℝ → ℝ := fun s ↦ V s + (L / 3) * Real.exp (3 * s)
  have hw_deriv : ∀ s : ℝ,
      HasDerivAt w ((deriv V s * Real.exp (-3 * s) + L) * Real.exp (3 * s)) s := fun s ↦ by
    refine ((hasDerivAt_isModifiedBVP h s).fun_add
      ((hasDerivAt_exp_linear 3 s).const_mul (L / 3))).congr_deriv ?_
    have hc : Real.exp (-3 * s) * Real.exp (3 * s) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination -(deriv V s * hc)
  have herr : Tendsto (fun s ↦ deriv V s * Real.exp (-3 * s) + L) atTop (𝓝 0) := by
    have ht : Tendsto (fun s ↦ -(-deriv V s * Real.exp (-3 * s)) + L) atTop (𝓝 (-L + L)) :=
      (tendsto_neg_deriv_mul_exp_neg_three_atTop h).neg.add_const L
    rw [neg_add_cancel] at ht
    exact ht.congr fun s ↦ by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp herr ε hε)
  have h_upper : MonotoneOn (fun u ↦ (ε / 3) * Real.exp (3 * u) - w u) (Ici S) :=
    monotoneOn_Ici_of_hasDerivAt
      (f' := fun u ↦ (ε - (deriv V u * Real.exp (-3 * u) + L)) * Real.exp (3 * u))
      (fun u ↦ (((hasDerivAt_exp_linear 3 u).const_mul (ε / 3)).fun_sub (hw_deriv u)).congr_deriv
        (by ring))
      fun u hu ↦ by
        have hu_lt : |deriv V u * Real.exp (-3 * u) + L| < ε := by
          simpa [Real.dist_eq] using hS u hu.le
        exact mul_nonneg (by linarith [(abs_lt.mp hu_lt).2]) (Real.exp_pos _).le
  have h_lower : MonotoneOn (fun u ↦ (ε / 3) * Real.exp (3 * u) + w u) (Ici S) :=
    monotoneOn_Ici_of_hasDerivAt
      (f' := fun u ↦ (ε + (deriv V u * Real.exp (-3 * u) + L)) * Real.exp (3 * u))
      (fun u ↦ (((hasDerivAt_exp_linear 3 u).const_mul (ε / 3)).fun_add (hw_deriv u)).congr_deriv
        (by ring))
      fun u hu ↦ by
        have hu_lt : |deriv V u * Real.exp (-3 * u) + L| < ε := by
          simpa [Real.dist_eq] using hS u hu.le
        exact mul_nonneg (by linarith [(abs_lt.mp hu_lt).1]) (Real.exp_pos _).le
  have htail : Tendsto (fun s : ℝ ↦ |w S| * Real.exp (-3 * s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_const_atTop (c := 3) (by norm_num)).const_mul |w S|
  filter_upwards [eventually_ge_atTop S,
    htail.eventually (Iio_mem_nhds (half_pos hε))] with s hs htail_s
  have h1 := h_upper le_rfl hs hs
  have h2 := h_lower le_rfl hs hs
  dsimp only at h1 h2
  have hS_pos : 0 < (ε / 3) * Real.exp (3 * S) := by positivity
  have habs_w : |w s - w S| ≤ (ε / 3) * Real.exp (3 * s) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hws : |w s| ≤ |w S| + (ε / 3) * Real.exp (3 * s) := by
    linarith [abs_sub_abs_le_abs_sub (w s) (w S)]
  have hmul := mul_le_mul_of_nonneg_right hws (Real.exp_pos (-3 * s)).le
  have hexp_cancel : (|w S| + ε / 3 * Real.exp (3 * s)) * Real.exp (-3 * s) =
      |w S| * Real.exp (-3 * s) + ε / 3 := by
    rw [add_mul, mul_assoc, ← Real.exp_add]; simp
  have hid : V s * Real.exp (-3 * s) - -(L / 3) = w s * Real.exp (-3 * s) := by
    dsimp only [w]
    rw [add_mul, mul_assoc, ← Real.exp_add]
    simp [sub_eq_add_neg]
  rw [Real.dist_eq, hid, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hexp_cancel] at hmul
  linarith [mem_Iio.mp htail_s]

/-- Every solution $V$ of `IsModifiedBVP` satisfies $V(s) = \Theta(e^{3s})$ as $s \to +\infty$. -/
theorem isModifiedBVP_isTheta_exp_three_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    V =Θ[atTop] (fun s ↦ Real.exp (3 * s)) := by
  refine (isTheta_of_div_tendsto_nhds_ne_zero
    (c := -((-deriv V 0 + sigmaLimit V) / 3)) ?_ ?_).symm
  · refine (tendsto_mul_exp_neg_three_atTop h).congr fun s ↦ ?_
    rw [show -3 * s = -(3 * s) by ring, Real.exp_neg, div_eq_mul_inv]
  · linarith [neg_deriv_zero_add_sigmaLimit_pos h]

/-! ### 4. Asymptotics of the Log-Profile $G = Q \circ V$ as $s \to \pm\infty$ -/

/-- Derivative formula for the log-profile $G(s) = Q(V(s))$ of any solution of `IsModifiedBVP`. -/
lemma hasDerivAt_qOfV_comp {V : ℝ → ℝ} (h : IsModifiedBVP V) (s : ℝ) :
    HasDerivAt (fun u ↦ qOfV (V u)) (deriv V s / (1 - Real.exp (qOfV (V s)))) s :=
  ((hasDerivAt_qOfV (isModifiedBVP_lt_neg_one h s)).comp s
    (hasDerivAt_isModifiedBVP h s)).congr_deriv (by ring)

private lemma tendsto_qOfV_comp_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ qOfV (V s)) atTop atBot := by
  obtain ⟨_, _, _, _, htop⟩ := h
  exact tendsto_qOfV_atBot.comp htop

private lemma tendsto_qOfV_comp_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ qOfV (V s)) atBot (𝓝 0) := by
  obtain ⟨_, _, _, hbot, _⟩ := h
  rw [← qOfV_neg_one]
  exact (continuous_qOfV.continuousAt (x := -1)).tendsto.comp hbot

/-- As $s \to +\infty$, $(1 - e^{Q(V(s))})^{-1} \to 1$ for any solution of `IsModifiedBVP`. -/
theorem tendsto_inv_one_sub_exp_qOfV_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ 1 / (1 - Real.exp (qOfV (V s)))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun s ↦ Real.exp (qOfV (V s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_qOfV_comp_atTop h)
  have hsub : Tendsto (fun s ↦ 1 - Real.exp (qOfV (V s))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hinv : Tendsto (fun s ↦ (1 - Real.exp (qOfV (V s)))⁻¹) atTop (𝓝 1) := by
    simpa using hsub.inv₀ one_ne_zero
  exact hinv.congr fun _ ↦ (one_div _).symm

/-- Asymptotic equivalence $\lim_{s \to +\infty} Q(V(s)) / V(s) = 1$ for any solution of
`IsModifiedBVP`. -/
theorem tendsto_qOfV_div_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    Tendsto (fun s ↦ qOfV (V s) / V s) atTop (𝓝 1) := by
  have ⟨_, _, _, _, htop⟩ := h
  have hexp0 : Tendsto (fun s ↦ Real.exp (qOfV (V s)) / V s) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_qOfV_comp_atTop h)
    have hinv := tendsto_inv_atBot_zero.comp htop
    simpa [div_eq_mul_inv] using hexp.mul hinv
  have hlim : Tendsto (fun s ↦ 1 + Real.exp (qOfV (V s)) / V s) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp0
  refine hlim.congr fun s ↦ ?_
  have hlt : V s < -1 := isModifiedBVP_lt_neg_one h s
  have hVne : V s ≠ 0 := by linarith
  have hq : V s + Real.exp (qOfV (V s)) = qOfV (V s) := by linarith [qOfV_sub_exp hlt]
  calc
    1 + Real.exp (qOfV (V s)) / V s = (V s + Real.exp (qOfV (V s))) / V s := by
      field_simp [hVne]
    _ = qOfV (V s) / V s := by rw [hq]

/-- Two-sided asymptotic sandwich $(1 + \varepsilon) V(s) \le Q(V(s)) \le (1 - \varepsilon) V(s)$
for large $s > 0$. -/
theorem eventually_qOfV_sandwich_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, (1 + ε) * V s ≤ qOfV (V s) ∧ qOfV (V s) ≤ (1 - ε) * V s := by
  have hdiv := (tendsto_qOfV_div_atTop h).eventually
    (Ioo_mem_nhds (by linarith : 1 - ε < 1) (by linarith : 1 < 1 + ε))
  filter_upwards [hdiv] with s hs
  have hVneg : V s < 0 := by linarith [isModifiedBVP_lt_neg_one h s]
  exact ⟨((div_lt_iff_of_neg hVneg).mp hs.2).le, ((lt_div_iff_of_neg hVneg).mp hs.1).le⟩

/-- Asymptotic expansion $G'(s) - (1 + e^{G(s)}) V'(s) = O(e^{2 G(s)} V'(s))$ as
$s \to +\infty$. -/
theorem deriv_qOfV_sub_isBigO_atTop {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    (fun s ↦ deriv (fun u ↦ qOfV (V u)) s - (1 + Real.exp (qOfV (V s))) * deriv V s) =O[atTop]
      (fun s ↦ Real.exp (2 * qOfV (V s)) * deriv V s) := by
  have hexp0 : Tendsto (fun s ↦ Real.exp (qOfV (V s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_qOfV_comp_atTop h)
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hexp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
  set x : ℝ := Real.exp (qOfV (V s))
  have hx_lt : x < 1 / 2 := mem_Iio.mp hs
  have h1x_pos : 0 < 1 - x := by linarith
  have hx_sq : x ^ 2 = Real.exp (2 * qOfV (V s)) := by
    dsimp [x]; rw [← Real.exp_nat_mul]; ring_nf
  have hid : deriv (fun u ↦ qOfV (V u)) s - (1 + x) * deriv V s =
      (1 / (1 - x)) * (Real.exp (2 * qOfV (V s)) * deriv V s) := by
    rw [(hasDerivAt_qOfV_comp h s).deriv, ← hx_sq]
    change deriv V s / (1 - x) - (1 + x) * deriv V s = 1 / (1 - x) * (x ^ 2 * deriv V s)
    field_simp [h1x_pos.ne']
    ring
  rw [hid, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h1x_pos).mpr (by linarith)) (norm_nonneg _)

/-- Quadratic Taylor expansion $V(s) + 1 + \frac{1}{2} Q(V(s))^2 = O(Q(V(s))^3)$ as
$s \to -\infty$. -/
theorem add_one_add_half_sq_qOfV_isBigO_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    (fun s ↦ V s + 1 + (1 / 2 : ℝ) * qOfV (V s) ^ 2) =O[atBot]
      (fun s ↦ qOfV (V s) ^ 3) := by
  let φ : ℝ → ℝ := fun g ↦ Real.exp g - 1 - g - (1 / 2 : ℝ) * g ^ 2
  have hφ_deriv : ∀ g : ℝ, HasDerivAt φ (Real.exp g - 1 - g) g := fun g ↦ by
    have h1 := ((Real.hasDerivAt_exp g).fun_sub (hasDerivAt_const g 1)).fun_sub (hasDerivAt_id g)
    exact (h1.fun_sub ((hasDerivAt_pow 2 g).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  refine IsBigO.of_bound (1 / 2) ?_
  filter_upwards [(tendsto_qOfV_comp_atBot h).eventually
    (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with s hs
  set G : ℝ := qOfV (V s)
  have hG0 : G < 0 := qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)
  have hG1 : -1 ≤ G := (mem_Ioi.mp hs).le
  have hbound : ∀ g ∈ Icc G 0, ‖Real.exp g - 1 - g‖ ≤ (1 / 2 : ℝ) * G ^ 2 := fun g hg ↦ by
    have hb := exp_sub_one_sub_bounds (hG1.trans hg.1) hg.2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
    nlinarith [hb.2, hg.1, hg.2]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun g _ ↦ (hφ_deriv g).hasDerivWithinAt) hbound (convex_Icc G 0)
    ⟨hG0.le, le_rfl⟩ ⟨le_rfl, hG0.le⟩
  change ‖φ G - φ 0‖ ≤ (1 / 2 : ℝ) * G ^ 2 * ‖G - 0‖ at hmvt
  have hφ0 : φ 0 = 0 := by simp [φ]
  have heq : V s + 1 + (1 / 2 : ℝ) * G ^ 2 = -φ G := by
    dsimp [φ]; linarith [qOfV_sub_exp (isModifiedBVP_lt_neg_one h s)]
  rw [hφ0, sub_zero, sub_zero] at hmvt
  rw [heq, norm_neg]
  refine hmvt.trans_eq ?_
  rw [norm_pow, Real.norm_eq_abs, ← sq_abs G]
  ring

private lemma qOfV_two_sided_exp_two_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    ∃ (S₀ : ℝ) (K₁ K₂ : ℝ), S₀ ≤ 0 ∧ 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ s ≤ S₀, -1 ≤ qOfV (V s) ∧
        K₁ * Real.exp (2 * s) ≤ -qOfV (V s) ∧ -qOfV (V s) ≤ K₂ * Real.exp (2 * s) := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, htwo⟩ := exists_two_sided_exp_four_of_isModifiedBVP h
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  obtain ⟨S₁, hS₁⟩ := eventually_atBot.mp ((tendsto_qOfV_comp_atBot h).eventually
    (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  let K₁ : ℝ := Real.sqrt (2 * C₁)
  let K₂ : ℝ := Real.sqrt (2 * Real.exp 1 * C₂)
  have hK₁ : 0 < K₁ := Real.sqrt_pos.mpr (by positivity)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hK₁₂ : K₁ ≤ K₂ := Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨min 0 S₁, K₁, K₂, min_le_left 0 S₁, hK₁, hK₁₂, fun s hs ↦ ?_⟩
  have hs0 : s ≤ 0 := hs.trans (min_le_left 0 S₁)
  have hG1 : -1 ≤ qOfV (V s) := (mem_Ioi.mp (hS₁ s (hs.trans (min_le_right 0 S₁)))).le
  have hsand := qOfV_sq_sandwich_of_ge_neg_one (isModifiedBVP_lt_neg_one h s) hG1
  have hV_b := htwo s hs0
  have hsq1 : (K₁ * Real.exp (2 * s)) ^ 2 ≤ (-qOfV (V s)) ^ 2 := by
    have hlhs : (K₁ * Real.exp (2 * s)) ^ 2 = 2 * (C₁ * Real.exp (4 * s)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; ring_nf
    linarith [hV_b.2, hsand.1]
  have hsq2 : (-qOfV (V s)) ^ 2 ≤ (K₂ * Real.exp (2 * s)) ^ 2 := by
    have hrhs : (K₂ * Real.exp (2 * s)) ^ 2 = 2 * Real.exp 1 * (C₂ * Real.exp (4 * s)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; ring_nf
    have hle2 : 2 * Real.exp 1 * -(V s + 1) ≤ 2 * Real.exp 1 * (C₂ * Real.exp (4 * s)) :=
      mul_le_mul_of_nonneg_left (by linarith [hV_b.1]) (by positivity)
    linarith [hsand.2]
  have hp1 : 0 < K₁ * Real.exp (2 * s) := by positivity
  have hp2 : 0 < K₂ * Real.exp (2 * s) := by positivity
  exact ⟨hG1, by nlinarith [qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)], by nlinarith⟩

/-- Sharp two-sided asymptotic order $Q(V(s)) = \Theta(e^{2s})$ as $s \to -\infty$. -/
theorem qOfV_isTheta_exp_two_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    (fun s ↦ qOfV (V s)) =Θ[atBot] (fun s ↦ Real.exp (2 * s)) := by
  obtain ⟨S₀, K₁, K₂, _, hK₁, _, hb⟩ := qOfV_two_sided_exp_two_atBot h
  refine IsBigO.antisymm (IsBigO.of_bound K₂ ?_) (IsBigO.of_bound K₁⁻¹ ?_)
  · filter_upwards [eventually_le_atBot S₀] with s hs
    simp only [Real.norm_eq_abs]
    rw [abs_of_neg (qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)), abs_of_pos (Real.exp_pos _)]
    exact (hb s hs).2.2
  · filter_upwards [eventually_le_atBot S₀] with s hs
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (Real.exp_pos _), abs_of_neg (qOfV_lt_zero (isModifiedBVP_lt_neg_one h s))]
    exact (le_inv_mul_iff₀ hK₁).mpr (hb s hs).2.1

private lemma exists_global_qOfV_exp_two_bound {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    ∃ C > (0 : ℝ), ∀ s ≤ (0 : ℝ), -C * Real.exp (2 * s) < qOfV (V s) ∧ qOfV (V s) < 0 := by
  obtain ⟨S₀, K₁, K₂, _, hK₁, hK₁₂, hb⟩ := qOfV_two_sided_exp_two_atBot h
  have hK₂ : 0 < K₂ := hK₁.trans_le hK₁₂
  let C : ℝ := max K₂ ((-qOfV (V 0)) / Real.exp (2 * S₀)) + 1
  have hK₂C : K₂ < C := by
    have := le_max_left K₂ ((-qOfV (V 0)) / Real.exp (2 * S₀)); linarith
  refine ⟨C, hK₂.trans hK₂C, fun s hs ↦ ⟨?_, qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)⟩⟩
  by_cases hsS : s ≤ S₀
  · nlinarith [(hb s hsS).2.2, Real.exp_pos (2 * s)]
  · have hq_ge : qOfV (V 0) ≤ qOfV (V s) :=
      strictMonoOn_qOfV.monotoneOn (isModifiedBVP_lt_neg_one h 0) (isModifiedBVP_lt_neg_one h s)
        ((isModifiedBVP_strictAnti h).antitone hs)
    have hexp_ge : Real.exp (2 * S₀) ≤ Real.exp (2 * s) :=
      Real.exp_le_exp.mpr (by linarith [not_le.mp hsS])
    have hdiv_lt : (-qOfV (V 0)) / Real.exp (2 * S₀) < C := by
      have := le_max_right K₂ ((-qOfV (V 0)) / Real.exp (2 * S₀)); linarith
    have hmul := (div_lt_iff₀ (Real.exp_pos _)).mp hdiv_lt
    nlinarith

/-- Exponential decay $-C e^{2(1 - \varepsilon)s} < Q(V(s)) < 0$ on $(-\infty, 0]$ for
$\varepsilon \in (0, 1)$. -/
theorem qOfV_decay_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > (0 : ℝ), ∀ s ≤ (0 : ℝ),
      -C * Real.exp (2 * (1 - ε) * s) < qOfV (V s) ∧ qOfV (V s) < 0 := by
  obtain ⟨C, hC, hb⟩ := exists_global_qOfV_exp_two_bound h
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hC_lt : C < C / (1 - ε) := (lt_div_iff₀ h1ε).mpr (by nlinarith)
  refine ⟨C / (1 - ε), div_pos hC h1ε, fun s hs ↦ ⟨?_, (hb s hs).2⟩⟩
  have hexp_le : Real.exp (2 * s) ≤ Real.exp (2 * (1 - ε) * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith [(hb s hs).1, Real.exp_pos (2 * (1 - ε) * s)]

/-- Asymptotic expansion $(1 - e^{G(s)}) / (-G(s)) - 1 = O(G(s))$ as $s \to -\infty$. -/
theorem one_sub_exp_qOfV_div_isBigO_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    (fun s ↦ (1 - Real.exp (qOfV (V s))) / (-qOfV (V s)) - 1) =O[atBot]
      (fun s ↦ qOfV (V s)) := by
  refine IsBigO.of_bound (1 / 2) ?_
  filter_upwards [(tendsto_qOfV_comp_atBot h).eventually
    (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with s hs
  set G : ℝ := qOfV (V s)
  have hG0 : G < 0 := qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)
  have hG1 : -1 ≤ G := (mem_Ioi.mp hs).le
  have hb := exp_sub_one_sub_bounds hG1 hG0.le
  have hid : (1 - Real.exp G) / (-G) - 1 = -(Real.exp G - 1 - G) / (-G) := by
    field_simp [hG0.ne]
    ring
  rw [hid]
  simp only [Real.norm_eq_abs]
  rw [abs_div, abs_neg, abs_of_nonneg (le_trans (by positivity) hb.1),
    abs_of_pos (neg_pos.mpr hG0), abs_of_neg hG0, div_le_iff₀ (neg_pos.mpr hG0)]
  nlinarith [hb.2]

/-- Sharp $O(e^{2s})$ decay of $G'(s) = \frac{d}{ds} Q(V(s))$ as $s \to -\infty$. -/
theorem deriv_qOfV_isBigO_exp_two_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) :
    deriv (fun u ↦ qOfV (V u)) =O[atBot] (fun s ↦ Real.exp (2 * s)) := by
  obtain ⟨K, hK, hderivV⟩ := neg_deriv_le_exp_four_of_isModifiedBVP h
  obtain ⟨S₀, K₁, _, _, hK₁, _, hq⟩ := qOfV_two_sided_exp_two_atBot h
  refine IsBigO.of_bound (2 * K / K₁) ?_
  filter_upwards [eventually_le_atBot (min (-1) S₀)] with s hs
  have hs1 : s ≤ -1 := hs.trans (min_le_left _ _)
  have hs0 : s ≤ S₀ := hs.trans (min_le_right _ _)
  set G : ℝ := qOfV (V s)
  have hG1 : -1 ≤ G := (hq s hs0).1
  have hG0 : G < 0 := qOfV_lt_zero (isModifiedBVP_lt_neg_one h s)
  have hquad := (exp_sub_one_sub_bounds hG1 hG0.le).2
  have hdenom_ge : (1 / 2 : ℝ) * K₁ * Real.exp (2 * s) ≤ 1 - Real.exp G := by
    have h1exp : (1 / 2 : ℝ) * (-G) ≤ 1 - Real.exp G := by nlinarith
    linarith [(hq s hs0).2.1]
  have hdenom_pos : 0 < 1 - Real.exp G :=
    (by positivity : 0 < (1 / 2 : ℝ) * K₁ * Real.exp (2 * s)).trans_le hdenom_ge
  have hdV := hderivV s hs1
  rw [(hasDerivAt_qOfV_comp h s).deriv, norm_div]
  simp only [Real.norm_eq_abs]
  rw [abs_of_neg (by linarith [hdV.1]), abs_of_pos hdenom_pos, abs_of_pos (Real.exp_pos _),
    div_le_iff₀ hdenom_pos]
  calc
    -deriv V s ≤ K * Real.exp (4 * s) := hdV.2
    _ = (2 * K / K₁ * Real.exp (2 * s)) * ((1 / 2 : ℝ) * K₁ * Real.exp (2 * s)) := by
      have hexp : Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; field_simp [hK₁.ne']
    _ ≤ 2 * K / K₁ * Real.exp (2 * s) * (1 - Real.exp G) :=
      mul_le_mul_of_nonneg_left hdenom_ge (by positivity)

/-- Exponential $O(e^{2(1 - \varepsilon)s})$ decay of $G'(s) = \frac{d}{ds} Q(V(s))$ as
$s \to -\infty$. -/
theorem deriv_qOfV_isBigO_exp_two_sub_atBot {V : ℝ → ℝ} (h : IsModifiedBVP V) {ε : ℝ}
    (hε₀ : 0 < ε) :
    deriv (fun u ↦ qOfV (V u)) =O[atBot] (fun s ↦ Real.exp (2 * (1 - ε) * s)) := by
  refine (deriv_qOfV_isBigO_exp_two_atBot h).trans (IsBigO.of_bound' ?_)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-! ### 5. Canonical Radial Profiles $(K, U)$ and Original-Variable Asymptotics -/

/-- Canonical gauge-field profile $K(r) = \exp(Q(V(\ln(a r))) / 2)$ for $r > 0$, extended by $1$
for $r \le 0$. -/
noncomputable def profileKFromV (g H₀ : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then Real.exp (qOfV (V (Real.log (monopoleScale g H₀ * r))) / 2) else 1

lemma profileKFromV_def :
    profileKFromV = fun g H₀ V r ↦
      if 0 < r then Real.exp (qOfV (V (Real.log (monopoleScale g H₀ * r))) / 2) else 1 := by
  rfl

lemma profileKFromV_of_pos {g H₀ : ℝ} {V : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    profileKFromV g H₀ V r = Real.exp (qOfV (V (Real.log (monopoleScale g H₀ * r))) / 2) := by
  rw [profileKFromV_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

lemma profileKFromV_of_nonpos {g H₀ : ℝ} {V : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    profileKFromV g H₀ V r = 1 := by
  rw [profileKFromV_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)

@[simp]
lemma profileKFromV_zero (g H₀ : ℝ) (V : ℝ → ℝ) : profileKFromV g H₀ V 0 = 1 :=
  profileKFromV_of_nonpos le_rfl

/-- Canonical Higgs profile $U(r) = -V'(\ln(a r)) / (2 (a r)^3)$ for $r > 0$, extended by $0$
for $r \le 0$. -/
noncomputable def profileUFromV (g H₀ : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then
    -deriv V (Real.log (monopoleScale g H₀ * r)) / (2 * (monopoleScale g H₀ * r) ^ 3)
  else 0

lemma profileUFromV_def :
    profileUFromV = fun g H₀ V r ↦
      if 0 < r then
        -deriv V (Real.log (monopoleScale g H₀ * r)) / (2 * (monopoleScale g H₀ * r) ^ 3)
      else 0 := by
  rfl

lemma profileUFromV_of_pos {g H₀ : ℝ} {V : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    profileUFromV g H₀ V r =
      -deriv V (Real.log (monopoleScale g H₀ * r)) / (2 * (monopoleScale g H₀ * r) ^ 3) := by
  rw [profileUFromV_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

lemma profileUFromV_of_nonpos {g H₀ : ℝ} {V : ℝ → ℝ} {r : ℝ} (hr : r ≤ 0) :
    profileUFromV g H₀ V r = 0 := by
  rw [profileUFromV_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)

@[simp]
lemma profileUFromV_zero (g H₀ : ℝ) (V : ℝ → ℝ) : profileUFromV g H₀ V 0 = 0 :=
  profileUFromV_of_nonpos le_rfl

private lemma exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

private lemma hasDerivAt_log_monopoleScale {g H₀ r : ℝ} (hg : 0 < g) (hH : 0 < H₀) (hr : 0 < r) :
    HasDerivAt (fun x ↦ Real.log (monopoleScale g H₀ * x)) (1 / r) r := by
  have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
  have hmul : HasDerivAt (fun x ↦ monopoleScale g H₀ * x) (monopoleScale g H₀) r := by
    simpa using (hasDerivAt_id r).const_mul (monopoleScale g H₀)
  refine (hmul.log (mul_pos ha hr).ne').congr_deriv ?_
  field_simp [ha.ne', hr.ne']

private lemma profileKFromV_sq_of_pos {g H₀ : ℝ} {V : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    profileKFromV g H₀ V r ^ 2 = Real.exp (qOfV (V (Real.log (monopoleScale g H₀ * r)))) := by
  rw [profileKFromV_of_pos hr, ← Real.exp_nat_mul]
  ring_nf

private lemma profileUFromV_eq_exp_of_pos {g H₀ r : ℝ} (hg : 0 < g) (hH : 0 < H₀) (V : ℝ → ℝ)
    (hr : 0 < r) :
    profileUFromV g H₀ V r = -(1 / 2 : ℝ) *
      (Real.exp (-3 * Real.log (monopoleScale g H₀ * r)) *
        deriv V (Real.log (monopoleScale g H₀ * r))) := by
  have har : 0 < monopoleScale g H₀ * r := mul_pos (monopoleScale_pos hg hH) hr
  have hexp : Real.exp (-3 * Real.log (monopoleScale g H₀ * r)) =
      ((monopoleScale g H₀ * r) ^ 3)⁻¹ := by
    rw [show -3 * Real.log (monopoleScale g H₀ * r) =
      -((3 : ℕ) * Real.log (monopoleScale g H₀ * r)) by norm_num,
      Real.exp_neg, exp_nat_mul_log har 3]
  rw [profileUFromV_of_pos hr, hexp]
  ring

/-- Radial derivative of `profileKFromV` on $(0, \infty)$ for any solution of `IsModifiedBVP`. -/
lemma hasDerivAt_profileKFromV {g H₀ r : ℝ} {V : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (hV : IsModifiedBVP V) (hr : 0 < r) :
    HasDerivAt (profileKFromV g H₀ V)
      (profileKFromV g H₀ V r * deriv V (Real.log (monopoleScale g H₀ * r)) /
        (2 * (1 - profileKFromV g H₀ V r ^ 2) * r)) r := by
  set s : ℝ := Real.log (monopoleScale g H₀ * r)
  have hG : HasDerivAt (fun x ↦ qOfV (V (Real.log (monopoleScale g H₀ * x))))
      ((deriv V s / (1 - Real.exp (qOfV (V s)))) * (1 / r)) r := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp r (hasDerivAt_qOfV_comp hV s) (hasDerivAt_log_monopoleScale hg hH hr)
  have hexp := (hG.div_const 2).exp
  have h1ne : 1 - Real.exp (qOfV (V s)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV s)))).ne'
  have hcongr : HasDerivAt (profileKFromV g H₀ V) _ r := hexp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ profileKFromV_of_pos hx)
  refine hcongr.congr_deriv ?_
  rw [profileKFromV_sq_of_pos hr, profileKFromV_of_pos hr]
  change Real.exp (qOfV (V s) / 2) * (((deriv V s / (1 - Real.exp (qOfV (V s)))) * (1 / r)) / 2) =
    Real.exp (qOfV (V s) / 2) * deriv V s / (2 * (1 - Real.exp (qOfV (V s))) * r)
  field_simp [h1ne, hr.ne']

/-- Radial derivative $\frac{dU}{dr} = \frac{(1 - K(r)^2)^2}{a^3 r^4}$ of `profileUFromV` on
$(0, \infty)$ for any solution of `IsModifiedBVP`. -/
lemma hasDerivAt_profileUFromV {g H₀ r : ℝ} {V : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (hV : IsModifiedBVP V) (hr : 0 < r) :
    HasDerivAt (profileUFromV g H₀ V)
      ((1 - profileKFromV g H₀ V r ^ 2) ^ 2 / (monopoleScale g H₀ ^ 3 * r ^ 4)) r := by
  set a : ℝ := monopoleScale g H₀
  have ha : 0 < a := monopoleScale_pos hg hH
  set s : ℝ := Real.log (a * r)
  have hcomp : HasDerivAt
      (fun x ↦ -(1 / 2 : ℝ) * (Real.exp (-3 * Real.log (a * x)) * deriv V (Real.log (a * x))))
      (-(1 / 2 : ℝ) * ((-2 * ((1 - Real.exp (qOfV (V s))) ^ 2 * Real.exp (-3 * s))) * (1 / r)))
      r := by
    simpa only [Function.comp_def] using
      ((hasDerivAt_exp_neg_three_mul_deriv hV s).comp r
        (hasDerivAt_log_monopoleScale hg hH hr)).const_mul (-(1 / 2 : ℝ))
  have hcongr : HasDerivAt (profileUFromV g H₀ V) _ r := hcomp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ profileUFromV_eq_exp_of_pos hg hH V hx)
  refine hcongr.congr_deriv ?_
  have hexp3 : Real.exp (-3 * s) = ((a * r) ^ 3)⁻¹ := by
    dsimp [s]
    rw [show -3 * Real.log (a * r) = -((3 : ℕ) * Real.log (a * r)) by norm_num,
      Real.exp_neg, exp_nat_mul_log (mul_pos ha hr) 3]
  rw [profileKFromV_sq_of_pos hr]
  change -(1 / 2 : ℝ) * ((-2 * ((1 - Real.exp (qOfV (V s))) ^ 2 * Real.exp (-3 * s))) * (1 / r)) =
    (1 - Real.exp (qOfV (V s))) ^ 2 / (a ^ 3 * r ^ 4)
  rw [hexp3]
  field_simp [ha.ne', hr.ne']

private lemma tendsto_log_scale_nhdsGT_zero {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    Tendsto (fun r ↦ Real.log (monopoleScale g H₀ * r)) (𝓝[>] 0) atBot := by
  have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
  have hmul : Tendsto (fun r ↦ monopoleScale g H₀ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (f := fun r : ℝ ↦ monopoleScale g H₀ * r) ?_ ?_
    · have hc : Continuous fun r : ℝ ↦ monopoleScale g H₀ * r :=
        continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos ha (mem_Ioi.mp hr)
  exact Real.tendsto_log_nhdsGT_zero.comp hmul

private lemma tendsto_log_scale_atTop {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    Tendsto (fun r ↦ Real.log (monopoleScale g H₀ * r)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (monopoleScale_pos hg hH))

/-- Any solution $V$ of `IsModifiedBVP` normalized so that
$\lim_{s \to +\infty} -V'(s) e^{-3s} = 2$ yields a solution
`(profileKFromV g H₀ V, profileUFromV g H₀ V)` of `IsMonopoleBVP g H₀`. -/
theorem isMonopoleBVP_profileFromV {g H₀ : ℝ} {V : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (hV : IsModifiedBVP V)
    (hnorm : Tendsto (fun s ↦ -deriv V s * Real.exp (-3 * s)) atTop (𝓝 2)) :
    IsMonopoleBVP g H₀ (profileKFromV g H₀ V) (profileUFromV g H₀ V) := by
  set K := profileKFromV g H₀ V
  set U := profileUFromV g H₀ V
  set a := monopoleScale g H₀
  have ha : 0 < a := monopoleScale_pos hg hH
  refine ⟨fun r ↦ K r * deriv V (Real.log (a * r)) / (2 * (1 - K r ^ 2) * r),
    fun r ↦ (1 - K r ^ 2) ^ 2 / (a ^ 3 * r ^ 4),
    fun r hr ↦ ⟨hasDerivAt_profileKFromV hg hH hV hr, hasDerivAt_profileUFromV hg hH hV hr⟩,
    fun r hr ↦ ⟨?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have h1ne : 1 - K r ^ 2 ≠ 0 := by
      rw [profileKFromV_sq_of_pos hr]
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV _)))).ne'
    dsimp [U]
    rw [profileUFromV_of_pos hr]
    change K r * (-deriv V (Real.log (a * r)) / (2 * (a * r) ^ 3)) =
      -((1 - K r ^ 2) / (a ^ 3 * r ^ 2)) *
        (K r * deriv V (Real.log (a * r)) / (2 * (1 - K r ^ 2) * r))
    field_simp [h1ne, ha.ne', hr.ne']
  · have hG0 : Tendsto (fun r ↦ qOfV (V (Real.log (a * r))) / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using
        ((tendsto_qOfV_comp_atBot hV).comp (tendsto_log_scale_nhdsGT_zero hg hH)).div_const 2
    have hexp1 : Tendsto (fun r ↦ Real.exp (qOfV (V (Real.log (a * r))) / 2)) (𝓝[>] 0) (𝓝 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hG0
    exact hexp1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      (profileKFromV_of_pos (mem_Ioi.mp hr)).symm)
  · have hGbot : Tendsto (fun r ↦ qOfV (V (Real.log (a * r))) / 2) atTop atBot :=
      ((tendsto_qOfV_comp_atTop hV).comp (tendsto_log_scale_atTop hg hH)).atBot_div_const
        zero_lt_two
    exact (Real.tendsto_exp_atBot.comp hGbot).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ (profileKFromV_of_pos hr).symm)
  · have ht := (tendsto_deriv_mul_exp_neg_three_atBot hV).comp
      (tendsto_log_scale_nhdsGT_zero hg hH)
    have ht' : Tendsto (fun r ↦ Real.exp (-3 * Real.log (a * r)) * deriv V (Real.log (a * r)))
        (𝓝[>] 0) (𝓝 0) := ht.congr fun _ ↦ mul_comm _ _
    have hd0 : Tendsto (fun r ↦
        -(1 / 2 : ℝ) * (Real.exp (-3 * Real.log (a * r)) * deriv V (Real.log (a * r))))
        (𝓝[>] 0) (𝓝 0) := by simpa using ht'.const_mul (-(1 / 2 : ℝ))
    exact hd0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      (profileUFromV_eq_exp_of_pos hg hH V (mem_Ioi.mp hr)).symm)
  · have hd1 : Tendsto (fun r ↦
        (1 / 2 : ℝ) * (-deriv V (Real.log (a * r)) * Real.exp (-3 * Real.log (a * r))))
        atTop (𝓝 1) := by
      have hc := (hnorm.comp (tendsto_log_scale_atTop hg hH)).const_mul (1 / 2 : ℝ)
      simpa only [Function.comp_def, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ)] using hc
    refine hd1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    dsimp [U]
    rw [profileUFromV_eq_exp_of_pos hg hH V hr]
    ring

/-- Strict monotonicity of the radial profiles on $(0, \infty)$: $K$ is strictly decreasing and
$U$ is strictly increasing. -/
theorem strictMono_and_anti_profileFromV {g H₀ : ℝ} {V : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (hV : IsModifiedBVP V) :
    StrictAntiOn (profileKFromV g H₀ V) (Ioi (0 : ℝ)) ∧
      StrictMonoOn (profileUFromV g H₀ V) (Ioi (0 : ℝ)) := by
  have ha : 0 < monopoleScale g H₀ := monopoleScale_pos hg hH
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (fun r hr ↦ (hasDerivAt_profileKFromV hg hH hV hr).continuousAt.continuousWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    have hr_pos : 0 < r := hr
    rw [(hasDerivAt_profileKFromV hg hH hV hr_pos).deriv]
    have hKpos : 0 < profileKFromV g H₀ V r := profileKFromV_of_pos hr_pos ▸ Real.exp_pos _
    have h1pos : 0 < 1 - profileKFromV g H₀ V r ^ 2 := by
      rw [profileKFromV_sq_of_pos hr_pos]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV _)))
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hKpos (isModifiedBVP_deriv_neg hV _)) (by positivity)
  · refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      (fun r hr ↦ (hasDerivAt_profileUFromV hg hH hV hr).continuousAt.continuousWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    have hr_pos : 0 < r := hr
    rw [(hasDerivAt_profileUFromV hg hH hV hr_pos).deriv]
    have h1pos : 0 < 1 - profileKFromV g H₀ V r ^ 2 := by
      rw [profileKFromV_sq_of_pos hr_pos]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV _)))
    exact div_pos (sq_pos_of_pos h1pos) (by positivity)

/-- Complete original-variable asymptotic estimates for the canonical radial monopole profiles
`(profileKFromV g H₀ V, profileUFromV g H₀ V)` as $r \to \infty$ and $r \to 0^+$. -/
theorem profileFromV_asymptotics {g H₀ : ℝ} {V : ℝ → ℝ} (hg : 0 < g) (hH : 0 < H₀)
    (hV : IsModifiedBVP V)
    (hnorm : Tendsto (fun s ↦ -deriv V s * Real.exp (-3 * s)) atTop (𝓝 2)) :
    (∃ C > (0 : ℝ), profileKFromV g H₀ V =O[atTop] (fun r ↦ Real.exp (-C * r ^ 3))) ∧
      deriv (fun r ↦ profileUFromV g H₀ V r - 1) =O[atTop] (fun r ↦ r ^ (-4 : ℤ)) ∧
      (fun r ↦ profileUFromV g H₀ V r - 1) =O[atTop] (fun r ↦ r ^ (-3 : ℤ)) ∧
      (fun r ↦ profileKFromV g H₀ V r - 1) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) ∧
      profileUFromV g H₀ V =O[𝓝[>] (0 : ℝ)] id := by
  set K := profileKFromV g H₀ V
  set U := profileUFromV g H₀ V
  set a := monopoleScale g H₀
  have ha : 0 < a := monopoleScale_pos hg hH
  have hBVP := isMonopoleBVP_profileFromV hg hH hV hnorm
  -- 1. Super-exponential decay K(r) = O(exp(-C r^3)) as r -> infty
  have hK_top : ∃ C > (0 : ℝ), K =O[atTop] (fun r ↦ Real.exp (-C * r ^ 3)) := by
    have hL_eq : -deriv V 0 + sigmaLimit V = 2 :=
      tendsto_nhds_unique (tendsto_neg_deriv_mul_exp_neg_three_atTop hV) hnorm
    have hV_lim : Tendsto (fun s ↦ V s * Real.exp (-3 * s)) atTop (𝓝 (-(2 / 3 : ℝ))) := by
      have ht := tendsto_mul_exp_neg_three_atTop hV
      rwa [hL_eq] at ht
    have hev_V := hV_lim.eventually (Iio_mem_nhds (by norm_num : -(2 / 3 : ℝ) < -1 / 2))
    have hev_G := eventually_qOfV_sandwich_atTop hV (ε := 1 / 2) (by norm_num)
    have hev_r := (tendsto_log_scale_atTop hg hH).eventually (hev_V.and hev_G)
    refine ⟨a ^ 3 / 8, by positivity, IsBigO.of_bound' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_r] with r hr hsr
    set s : ℝ := Real.log (a * r)
    have hVs : V s < -(1 / 2 : ℝ) * Real.exp (3 * s) := by
      have hmul := mul_lt_mul_of_pos_right (mem_Iio.mp hsr.1) (Real.exp_pos (3 * s))
      have hc : V s * Real.exp (-3 * s) * Real.exp (3 * s) = V s := by
        rw [mul_assoc, ← Real.exp_add]; simp
      linarith
    have hexp3 : Real.exp (3 * s) = a ^ 3 * r ^ 3 := by
      dsimp [s]
      rw [show (3 : ℝ) * Real.log (a * r) = (3 : ℕ) * Real.log (a * r) by norm_num,
        exp_nat_mul_log (mul_pos ha hr) 3, mul_pow]
    dsimp [K]
    rw [profileKFromV_of_pos hr, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hsr.2.2, hexp3])
  -- 2. Derivative decay (U - 1)'(r) = O(r^{-4}) as r -> infty
  have hU'_top : deriv (fun r ↦ U r - 1) =O[atTop] (fun r ↦ r ^ (-4 : ℤ)) := by
    refine IsBigO.of_bound (1 / a ^ 3) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hd := (hasDerivAt_profileUFromV hg hH hV hr).sub_const 1
    have h0K : 0 < K r ^ 2 ∧ K r ^ 2 < 1 := by
      rw [profileKFromV_sq_of_pos hr]
      exact ⟨Real.exp_pos _,
        Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV _))⟩
    have hzpow : r ^ (-4 : ℤ) = (r ^ 4)⁻¹ := by simp [zpow_neg]
    rw [hd.deriv, hzpow]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    have hsq_le : (1 - K r ^ 2) ^ 2 ≤ 1 := by nlinarith
    calc
      (1 - K r ^ 2) ^ 2 / (a ^ 3 * r ^ 4) ≤ 1 / (a ^ 3 * r ^ 4) := by gcongr
      _ = 1 / a ^ 3 * (r ^ 4)⁻¹ := by ring
  -- 3. Decay U(r) - 1 = O(r^{-3}) as r -> infty
  have hU_top : (fun r ↦ U r - 1) =O[atTop] (fun r ↦ r ^ (-3 : ℤ)) := by
    have hU_mono := (strictMono_and_anti_profileFromV hg hH hV).2
    have hU_lim : Tendsto U atTop (𝓝 1) := hBVP.choose_spec.choose_spec.2.2.2.2.2
    have hU_le_one : ∀ r > (0 : ℝ), U r ≤ 1 := fun r hr ↦
      ge_of_tendsto hU_lim ((eventually_ge_atTop r).mono fun R hR ↦
        hU_mono.monotoneOn hr (hr.trans_le hR) hR)
    let Φ : ℝ → ℝ := fun r ↦ U r - 1 + (1 / (3 * a ^ 3)) * (r ^ 3)⁻¹
    have hΦ_deriv : ∀ r > (0 : ℝ), HasDerivAt Φ
        (((1 - K r ^ 2) ^ 2 - 1) / (a ^ 3 * r ^ 4)) r := fun r hr ↦ by
      have hd1 := (hasDerivAt_profileUFromV hg hH hV hr).sub_const 1
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by
        simpa using hasDerivAt_pow 3 r
      have hd2 := (hpow.inv (pow_ne_zero 3 hr.ne')).const_mul (1 / (3 * a ^ 3))
      refine (hd1.fun_add hd2).congr_deriv ?_
      change (1 - K r ^ 2) ^ 2 / (a ^ 3 * r ^ 4) +
          1 / (3 * a ^ 3) * (-(3 * r ^ 2) / (r ^ 3) ^ 2) =
        ((1 - K r ^ 2) ^ 2 - 1) / (a ^ 3 * r ^ 4)
      field_simp [ha.ne', hr.ne']
      ring
    have hΦ_anti : AntitoneOn Φ (Ioi (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
        (fun r hr ↦ (hΦ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦
          (hΦ_deriv r (by rwa [interior_Ioi] at hr)).differentiableAt.differentiableWithinAt)
        fun r hr ↦ ?_
      rw [interior_Ioi] at hr
      have hr_pos : 0 < r := hr
      rw [(hΦ_deriv r hr_pos).deriv]
      have h0K : 0 < K r ^ 2 ∧ K r ^ 2 < 1 := by
        rw [profileKFromV_sq_of_pos hr_pos]
        exact ⟨Real.exp_pos _,
          Real.exp_lt_one_iff.mpr (qOfV_lt_zero (isModifiedBVP_lt_neg_one hV _))⟩
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun r ↦ U r - 1) atTop (𝓝 0) := by simpa using hU_lim.sub_const 1
      have hinv0 : Tendsto (fun r : ℝ ↦ (1 / (3 * a ^ 3)) * (r ^ 3)⁻¹) atTop (𝓝 0) := by
        have ht := (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (n := 3) (by norm_num))).const_mul (1 / (3 * a ^ 3))
        rwa [mul_zero] at ht
      simpa [Φ] using hsub0.add hinv0
    refine IsBigO.of_bound (1 / (3 * a ^ 3)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hΦ_ge0 : 0 ≤ Φ r :=
      le_of_tendsto hΦ_lim ((eventually_ge_atTop r).mono fun R hR ↦
        hΦ_anti hr (hr.trans_le hR) hR)
    have hzpow : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by simp [zpow_neg]
    rw [hzpow]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr (hU_le_one r hr)), abs_of_pos (by positivity)]
    dsimp [Φ] at hΦ_ge0
    linarith
  -- 4. Origin asymptotics K(r) - 1 = O(r^2) as r -> 0+
  have hK_zero : (fun r ↦ K r - 1) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) := by
    obtain ⟨C, hC, hq_global⟩ := exists_global_qOfV_exp_two_bound hV
    refine IsBigO.of_bound (C * a ^ 2 / 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / a by positivity)] with r hr
    have hr_pos : 0 < r := hr.1
    have hs_le : Real.log (a * r) ≤ 0 :=
      (Real.log_neg (mul_pos ha hr_pos) ((lt_div_iff₀' ha).mp hr.2)).le
    set s : ℝ := Real.log (a * r)
    have hqb := hq_global s hs_le
    set u : ℝ := qOfV (V s) / 2
    have hu_neg : u < 0 := by dsimp [u]; linarith [hqb.2]
    have h1_sub : 0 ≤ 1 - Real.exp u ∧ 1 - Real.exp u ≤ -u :=
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hu_neg.le), by linarith [Real.add_one_le_exp u]⟩
    have hexp2s : Real.exp (2 * s) = a ^ 2 * r ^ 2 := by
      dsimp [s]
      rw [show (2 : ℝ) * Real.log (a * r) = (2 : ℕ) * Real.log (a * r) by norm_num,
        exp_nat_mul_log (mul_pos ha hr_pos) 2, mul_pow]
    dsimp [K]
    rw [profileKFromV_of_pos hr_pos, abs_of_nonpos (by linarith [h1_sub.1]),
      abs_of_pos (sq_pos_of_pos hr_pos)]
    have hqb1 : -C * (a ^ 2 * r ^ 2) < qOfV (V s) := hexp2s ▸ hqb.1
    have hu_le : -u ≤ C * a ^ 2 / 2 * r ^ 2 := by dsimp [u]; linarith [hqb1]
    linarith [h1_sub.2]
  -- 5. Origin asymptotics U(r) = O(r) as r -> 0+
  have hU_zero : U =O[𝓝[>] (0 : ℝ)] id := by
    obtain ⟨M, _, hderivV⟩ := neg_deriv_le_exp_four_of_isModifiedBVP hV
    refine IsBigO.of_bound (M * a / 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.exp (-1) / a by positivity)] with r hr
    have hr_pos : 0 < r := hr.1
    set s : ℝ := Real.log (a * r)
    have hs_le : s ≤ -1 :=
      ((Real.log_lt_log (mul_pos ha hr_pos) ((lt_div_iff₀' ha).mp hr.2)).trans_eq
        (Real.log_exp (-1))).le
    have hdV := hderivV s hs_le
    have hexp4s : Real.exp (4 * s) = (a * r) ^ 4 := by
      dsimp [s]
      rw [show (4 : ℝ) * Real.log (a * r) = (4 : ℕ) * Real.log (a * r) by norm_num,
        exp_nat_mul_log (mul_pos ha hr_pos) 4]
    dsimp [U]
    rw [profileUFromV_of_pos hr_pos, abs_of_pos (div_pos hdV.1 (by positivity)),
      abs_of_pos hr_pos, div_le_iff₀ (by positivity)]
    calc
      -deriv V s ≤ M * Real.exp (4 * s) := hdV.2
      _ = M * a / 2 * r * (2 * (a * r) ^ 3) := by rw [hexp4s]; ring
  exact ⟨hK_top, hU'_top, hU_top, hK_zero, hU_zero⟩

end Papers.arxiv_1003_1441
