module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Árpád Baricz, Jetro Vesti, Matti Vuorinen,
   "On Kaluza's sign criterion for reciprocal power series", arXiv:1010.5337,
   https://arxiv.org/abs/1010.5337, DOI: https://doi.org/10.2478/v10062-011-0009-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_5337.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Means and Sharpness of Kaluza's Sign Criterion (Section 1)

This module proves the power-mean monotonicity and limit properties from Section 1 of
Baricz–Vesti–Vuorinen (`arXiv:1010.5337`), together with Theorem 1.5 showing that Kaluza's
log-convexity condition $a_n \le \sqrt{a_{n-1} a_{n+1}}$ cannot be relaxed to
$a_n \le m(a_{n-1}, a_{n+1}, t)$ for any $t \ge 1/100$ (and in fact for any $t > 0$).

## Main declarations

- `Papers.arxiv_1010_5337.powerMean`: the two-variable power mean
  $m(a, b, t) = ((a^t + b^t)/2)^{1/t}$.
- `Papers.arxiv_1010_5337.sqrt_mul_le_powerMean`, `Papers.arxiv_1010_5337.powerMean_mono`,
  and `Papers.arxiv_1010_5337.tendsto_powerMean_zero`: comparison with $\sqrt{ab}$, monotonicity
  in $t > 0$, and limit as $t \to 0^+$.
- `Papers.arxiv_1010_5337.sharpnessSeq`: the sequence $a_0 = c$, $a_n = 1/n$ ($n \ge 1$).
- `Papers.arxiv_1010_5337.kaluza_powerMean_sharpness`: Theorem 1.5 ($t \ge 1/100$,
  with $c = 1.999$).
- `Papers.arxiv_1010_5337.kaluza_powerMean_sharpness_forall_pos`: remark after Theorem 1.5
  (sharpness for every $t > 0$).

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 1:
  - Power mean properties (L183–190): `powerMean`, `sqrt_mul_le_powerMean`, `powerMean_mono`,
    `tendsto_powerMean_zero`.
  - Theorem 1.5 (L198–206) and proof (L211–227): `sharpnessSeq`, `kaluza_powerMean_sharpness`.
  - Sharpness remark for smaller $t > 0$ (L229–234): `kaluza_powerMean_sharpness_forall_pos`.
-/

public section

namespace Papers.arxiv_1010_5337

open Filter Topology

/-! ### Two-Variable Power Mean -/

/-- The two-variable power mean $m(a, b, t) = ((a^t + b^t) / 2)^{1/t}$. -/
noncomputable def powerMean (a b t : ℝ) : ℝ :=
  ((a ^ t + b ^ t) / 2) ^ (1 / t)

/-- Definitional equation for `powerMean`. -/
lemma powerMean_def (a b t : ℝ) :
    powerMean a b t = ((a ^ t + b ^ t) / 2) ^ (1 / t) := by
  rfl

@[simp]
lemma powerMean_apply (a b t : ℝ) :
    powerMean a b t = ((a ^ t + b ^ t) / 2) ^ (1 / t) := by
  rfl

/-- Geometric-mean lower bound $\sqrt{ab} \le m(a, b, t)$ for $a, b, t > 0$. -/
theorem sqrt_mul_le_powerMean {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (a * b) ≤ powerMean a b t := by
  rw [powerMean_def]
  have hat : 0 < a ^ t := Real.rpow_pos_of_pos ha t
  have hbt : 0 < b ^ t := Real.rpow_pos_of_pos hb t
  have hamgm : Real.sqrt (a ^ t * b ^ t) ≤ (a ^ t + b ^ t) / 2 := by
    have hsq : 0 ≤ (Real.sqrt (a ^ t) - Real.sqrt (b ^ t)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (a ^ t * b ^ t) = Real.sqrt (a ^ t) * Real.sqrt (b ^ t) :=
      Real.sqrt_mul hat.le (b ^ t)
    rw [hmul]
    nlinarith [Real.sq_sqrt hat.le, Real.sq_sqrt hbt.le]
  have hrhs : Real.sqrt (a * b) = (Real.sqrt (a ^ t * b ^ t)) ^ (1 / t) := by
    rw [← Real.mul_rpow ha.le hb.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg ha.le hb.le), ← Real.rpow_mul (mul_nonneg ha.le hb.le)]
    congr 1
    field_simp [ht.ne']
  rw [hrhs]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hamgm (by positivity)

/-- Monotonicity of the power mean $t \mapsto m(a, b, t)$ on $(0, \infty)$ for fixed $a, b > 0$. -/
theorem powerMean_mono {a b t u : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (htu : t ≤ u) :
    powerMean a b t ≤ powerMean a b u := by
  rw [powerMean_def, powerMean_def]
  have hu : 0 < u := lt_of_lt_of_le ht htu
  have hp : 1 ≤ u / t := (one_le_div ht).mpr htu
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let z : Fin 2 → ℝ := ![a ^ t, b ^ t]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun _ _ ↦ by norm_num [w]
  have hw' : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by simp [w]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i
    · exact Real.rpow_nonneg ha.le t
    · exact Real.rpow_nonneg hb.le t
  have hineq := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z hw hw' hz hp
  simp only [Fin.sum_univ_two, w, z, Matrix.cons_val_zero, Matrix.cons_val_one] at hineq
  have h1 : (1 / 2 : ℝ) * a ^ t + (1 / 2 : ℝ) * b ^ t = (a ^ t + b ^ t) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * (a ^ t) ^ (u / t) + (1 / 2 : ℝ) * (b ^ t) ^ (u / t) =
      (a ^ u + b ^ u) / 2 := by
    rw [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_div_cancel₀ u ht.ne']
    ring
  rw [h1, h2] at hineq
  have hpos : 0 ≤ ((a ^ t + b ^ t) / 2) ^ (u / t) :=
    Real.rpow_nonneg (by positivity) _
  have hpow := Real.rpow_le_rpow hpos hineq (by positivity : (0 : ℝ) ≤ 1 / u)
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (a ^ t + b ^ t) / 2)] at hpow
  have hexp : u / t * (1 / u) = 1 / t := by field_simp [ht.ne', hu.ne']
  rw [hexp] at hpow
  exact hpow

/-- Limit of the power mean as $t \to 0^+$: $\lim_{t \to 0^+} m(a, b, t) = \sqrt{ab}$. -/
theorem tendsto_powerMean_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (powerMean a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (a * b))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log ((a ^ t + b ^ t) / 2)
  have hderiv_a : HasDerivAt (fun t : ℝ ↦ a ^ t) (Real.log a) 0 := by
    have hfun : (fun t : ℝ ↦ a ^ t) = fun t : ℝ ↦ Real.exp (Real.log a * t) := by
      ext t
      rw [Real.rpow_def_of_pos ha]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log a)).exp
  have hderiv_b : HasDerivAt (fun t : ℝ ↦ b ^ t) (Real.log b) 0 := by
    have hfun : (fun t : ℝ ↦ b ^ t) = fun t : ℝ ↦ Real.exp (Real.log b * t) := by
      ext t
      rw [Real.rpow_def_of_pos hb]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log b)).exp
  have hderiv_avg :
      HasDerivAt (fun t : ℝ ↦ (a ^ t + b ^ t) / 2) ((Real.log a + Real.log b) / 2) 0 :=
    (hderiv_a.add hderiv_b).div_const 2
  have hval0 : (a ^ (0 : ℝ) + b ^ (0 : ℝ)) / 2 = 1 := by norm_num
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv_g : HasDerivAt g ((Real.log a + Real.log b) / 2) 0 := by
    have hlog := HasDerivAt.log hderiv_avg (by rw [hval0]; norm_num)
    simpa [g, hval0] using hlog
  have hslope : Tendsto (fun t : ℝ ↦ g t / t) (nhdsWithin 0 {0}ᶜ)
      (nhds ((Real.log a + Real.log b) / 2)) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_g).congr fun t ↦ ?_
    simp only [smul_eq_mul, zero_add, hg0, sub_zero, div_eq_inv_mul]
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
  have hexp := (Real.continuous_exp.tendsto _).comp (hslope.mono_left hsub)
  have hsqrt_eq : Real.exp ((Real.log a + Real.log b) / 2) = Real.sqrt (a * b) := by
    rw [← Real.log_mul ha.ne' hb.ne', Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (mul_pos ha hb)]
    ring_nf
  rw [hsqrt_eq] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, powerMean_def, g]
  have havg_pos : 0 < (a ^ t + b ^ t) / 2 := by positivity
  rw [Real.rpow_def_of_pos havg_pos]
  congr 1
  ring

/-! ### Sharpness of Kaluza's Condition (Theorem 1.5) -/

/-- The sharpness witness sequence $a_0 = c$, $a_n = 1/n$ ($n \ge 1$) for relaxed power-mean
log-convexity. -/
noncomputable def sharpnessSeq (c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then c else 1 / (n : ℝ)

/-- Definitional equation for `sharpnessSeq`. -/
lemma sharpnessSeq_def (c : ℝ) :
    sharpnessSeq c = fun n : ℕ ↦ if n = 0 then c else 1 / (n : ℝ) := by
  rfl

@[simp]
lemma sharpnessSeq_zero (c : ℝ) : sharpnessSeq c 0 = c := by
  simp [sharpnessSeq]

@[simp]
lemma sharpnessSeq_succ (c : ℝ) (n : ℕ) : sharpnessSeq c (n + 1) = 1 / ((n : ℝ) + 1) := by
  simp [sharpnessSeq]

private lemma sharpnessSeq_summable (c : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ sharpnessSeq c n * x ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg x) hx
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ |x| ^ n) hgeom ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hn0
  apply hn
  have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  simp only [sharpnessSeq, hn0, ite_false, Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hle1 : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hnpos (by linarith)
  calc
    1 / (n : ℝ) * |x| ^ n ≤ 1 * |x| ^ n :=
      mul_le_mul_of_nonneg_right hle1 (pow_nonneg (abs_nonneg x) n)
    _ = |x| ^ n := one_mul _

private lemma sharpnessSeq_not_summable_of_one_le (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ¬ Summable (fun n : ℕ ↦ sharpnessSeq c n * x ^ n) := by
  intro hs
  have hshift : Summable (fun n : ℕ ↦ sharpnessSeq c (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hharm : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
    have h := Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1] at h
    simpa using h
  apply hharm
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hshift
  rw [sharpnessSeq_succ]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)

private lemma sharpnessSeq_tail_powerMean (c : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 2 ≤ n) :
    sharpnessSeq c n ≤ powerMean (sharpnessSeq c (n - 1)) (sharpnessSeq c (n + 1)) t := by
  have hn0 : n ≠ 0 := by omega
  have hnm1 : n - 1 ≠ 0 := by omega
  have hnp1 : n + 1 ≠ 0 := by omega
  simp only [sharpnessSeq, hn0, hnm1, hnp1, ite_false]
  have ha : (0 : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  have hb : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  refine le_trans ?_ (sqrt_mul_le_powerMean ha hb ht)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
  have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, hcast2]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsq : (1 / (n : ℝ)) ^ 2 = 1 / ((n : ℝ) ^ 2) := by ring
  rw [hsq, one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

private lemma sharpnessSeq_coeff_inv_two {c : ℝ} (hc : 0 < c) :
    PowerSeries.coeff 2 (PowerSeries.mk (sharpnessSeq c))⁻¹ = (1 - c / 2) / c ^ 3 := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk (sharpnessSeq c)) ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk, sharpnessSeq_zero]
    exact hc.ne'
  rw [coeff_inv_two _ hconst]
  simp only [PowerSeries.constantCoeff_mk, PowerSeries.coeff_mk, sharpnessSeq_zero]
  have h1 : sharpnessSeq c 1 = 1 := by simp [sharpnessSeq]
  have h2 : sharpnessSeq c 2 = 1 / 2 := by norm_num [sharpnessSeq]
  rw [h1, h2]
  ring

private lemma one_add_sq_div_two_le_avg_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u ^ 2 / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
  let h : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  let h' : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hneg_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_neg t).exp
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 := hneg_exp t
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 := Real.hasDerivAt_exp t
    have h2 := hneg_exp t
    have h3 := hasDerivAt_const t (2 : ℝ)
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert ((h1.add h2).sub h3).sub h4 using 1
    dsimp only [h']
    ring
  have hh'_mono : MonotoneOn h' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ ?_)
    rw [(hh'_deriv t).deriv]
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hh_deriv t).deriv]
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hh'_mono (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht)
  have h0 : h 0 = 0 := by norm_num [h]
  have hge : 0 ≤ h u := by
    rw [← h0]
    exact hh_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [h] at hge
  linarith

private lemma one_lt_powerMean_1999_half :
    1 < powerMean (1999 / 1000 : ℝ) (1 / 2 : ℝ) (1 / 100 : ℝ) := by
  rw [powerMean_def]
  have h100 : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
  rw [h100]
  have havg :
      (1 : ℝ) < ((1999 / 1000 : ℝ) ^ (1 / 100 : ℝ) + (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) / 2 := by
    have ha : (0 : ℝ) < 1999 / 1000 := by norm_num
    have hb : (0 : ℝ) < 1 / 2 := by norm_num
    have hq : (1999 / 1000 : ℝ) / (1 / 2 : ℝ) = 1999 / 500 := by norm_num
    let u : ℝ := Real.log (1999 / 500 : ℝ) / 200
    have hratio : Real.exp 1 < (1999 / 500 : ℝ) := by
      have he := Real.exp_one_lt_d9
      linarith
    have hu_gt : (1 : ℝ) / 200 < u := by
      have hlog : (1 : ℝ) < Real.log (1999 / 500 : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos 1) hratio
        rwa [Real.log_exp] at h
      dsimp only [u]
      linarith
    have hcosh : 1 + u ^ 2 / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 :=
      one_add_sq_div_two_le_avg_exp (by linarith)
    have hfactor :
        ((1999 / 1000 : ℝ) ^ (1 / 100 : ℝ) + (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) / 2 =
          (1999 / 2000 : ℝ) ^ (1 / 200 : ℝ) * ((Real.exp u + Real.exp (-u)) / 2) := by
      have hab : (1999 / 1000 : ℝ) * (1 / 2 : ℝ) = 1999 / 2000 := by norm_num
      have hlog_prod : Real.log (1999 / 2000 : ℝ) = Real.log (1999 / 1000) + Real.log (1 / 2) := by
        rw [← hab, Real.log_mul ha.ne' hb.ne']
      have hlog_div : Real.log (1999 / 500 : ℝ) = Real.log (1999 / 1000) - Real.log (1 / 2) := by
        rw [← hq, Real.log_div ha.ne' hb.ne']
      rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1999 / 2000)]
      have h1 :
          Real.exp (Real.log (1999 / 2000) * (1 / 200)) * Real.exp u =
            Real.exp (Real.log (1999 / 1000) * (1 / 100)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [u]
        rw [hlog_prod, hlog_div]
        ring
      have h2 :
          Real.exp (Real.log (1999 / 2000) * (1 / 200)) * Real.exp (-u) =
            Real.exp (Real.log (1 / 2) * (1 / 100)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [u]
        rw [hlog_prod, hlog_div]
        ring
      linarith
    rw [hfactor]
    have hbern : (2000 / 1999 : ℝ) < (1 + u ^ 2 / 2) ^ (200 : ℕ) := by
      have hge : (-2 : ℝ) ≤ u ^ 2 / 2 := by nlinarith
      have hpow : 1 + (200 : ℝ) * (u ^ 2 / 2) ≤ (1 + u ^ 2 / 2) ^ (200 : ℕ) := by
        simpa using one_add_mul_le_pow hge 200
      have hsq : (1 / 200 : ℝ) ^ 2 < u ^ 2 := by nlinarith
      have hlin : (2000 / 1999 : ℝ) < 1 + (200 : ℝ) * (u ^ 2 / 2) := by linarith
      exact lt_of_lt_of_le hlin hpow
    have hbase_pos : 0 < 1 + u ^ 2 / 2 := by positivity
    have hrpow_lt : (2000 / 1999 : ℝ) ^ (1 / 200 : ℝ) < 1 + u ^ 2 / 2 := by
      have h1 := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 2000 / 1999) hbern
        (by norm_num : (0 : ℝ) < 1 / 200)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le] at h1
      have hexp : ((200 : ℕ) : ℝ) * (1 / 200 : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hinv_eq : (1999 / 2000 : ℝ) ^ (1 / 200 : ℝ) * (2000 / 1999 : ℝ) ^ (1 / 200 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      have h1 : (1999 / 2000 : ℝ) * (2000 / 1999 : ℝ) = 1 := by norm_num
      rw [h1, Real.one_rpow]
    have hlt1 : 1 < (1999 / 2000 : ℝ) ^ (1 / 200 : ℝ) * (1 + u ^ 2 / 2) := by
      calc
        (1 : ℝ) = (1999 / 2000 : ℝ) ^ (1 / 200 : ℝ) * (2000 / 1999 : ℝ) ^ (1 / 200 : ℝ) :=
          hinv_eq.symm
        _ < (1999 / 2000 : ℝ) ^ (1 / 200 : ℝ) * (1 + u ^ 2 / 2) :=
          mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos (by norm_num) _)
    exact lt_of_lt_of_le hlt1
      (mul_le_mul_of_nonneg_left hcosh (Real.rpow_nonneg (by norm_num) _))
  exact Real.one_lt_rpow havg (by norm_num)

/-- **Theorem 1.5: Sharpness of Kaluza's log-convexity condition for $t \ge 1/100$**
(label: `theorem2`, Eq. (1.6), label: `Kaluza4`, `main.tex:198-206`): for every $t \ge 1/100$, the
convergent Maclaurin series $q(x) = 1.999 + \sum_{n \ge 1} x^n / n$ has radius of convergence
$1 > 0$, positive coefficients, and satisfies the relaxed power-mean inequality
$a_n \le m(a_{n-1}, a_{n+1}, t)$ for all $n \ge 1$, yet its reciprocal has positive degree-2
coefficient and therefore fails the Kaluza sign property. -/
theorem kaluza_powerMean_sharpness {t : ℝ} (ht : 1 / 100 ≤ t) :
    (let a := sharpnessSeq (1999 / 1000);
    (∀ n : ℕ, 0 < a n) ∧
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ x → ¬ Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ n : ℕ, 1 ≤ n → a n ≤ powerMean (a (n - 1)) (a (n + 1)) t) ∧
      0 < PowerSeries.coeff 2 (PowerSeries.mk a)⁻¹ ∧
      ¬ HasKaluzaSignProperty (PowerSeries.mk a)) := by
  intro a
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    cases n with
    | zero => norm_num [a]
    | succ k => simp only [a, sharpnessSeq_succ]; positivity
  have hpm : ∀ n : ℕ, 1 ≤ n → a n ≤ powerMean (a (n - 1)) (a (n + 1)) t := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have h1 : a 1 = 1 := by simp [a]
      have h0 : a 0 = 1999 / 1000 := sharpnessSeq_zero _
      have h2 : a 2 = 1 / 2 := by norm_num [a, sharpnessSeq]
      rw [h1, Nat.sub_self, h0, show (1 : ℕ) + 1 = 2 by rfl, h2]
      exact le_trans one_lt_powerMean_1999_half.le
        (powerMean_mono (by norm_num) (by norm_num) (by norm_num) ht)
    · exact sharpnessSeq_tail_powerMean (1999 / 1000) ht_pos hgt
  have hcoeff2 : 0 < PowerSeries.coeff 2 (PowerSeries.mk a)⁻¹ := by
    rw [sharpnessSeq_coeff_inv_two (by norm_num : (0 : ℝ) < 1999 / 1000)]
    norm_num
  exact ⟨hpos, fun _ hx ↦ sharpnessSeq_summable _ hx, fun _ hx ↦
    sharpnessSeq_not_summable_of_one_le _ hx, hpm, hcoeff2,
    not_hasKaluzaSignProperty_of_pos (by omega) hcoeff2⟩

/-- **Sharpness of Kaluza's log-convexity condition for arbitrary $t > 0$** (`main.tex:229-234`):
for every $t > 0$, there exists $c \in (0, 2)$ such that $q_c(x) = c + \sum_{n \ge 1} x^n / n$ has
radius of convergence $1 > 0$, positive coefficients, and satisfies $a_n \le m(a_{n-1}, a_{n+1}, t)$
for all $n \ge 1$, yet fails the Kaluza sign property. -/
theorem kaluza_powerMean_sharpness_forall_pos {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 2,
      (let a := sharpnessSeq c;
      (∀ n : ℕ, 0 < a n) ∧
        (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
        (∀ x : ℝ, 1 ≤ x → ¬ Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
        (∀ n : ℕ, 1 ≤ n → a n ≤ powerMean (a (n - 1)) (a (n + 1)) t) ∧
        0 < PowerSeries.coeff 2 (PowerSeries.mk a)⁻¹ ∧
        ¬ HasKaluzaSignProperty (PowerSeries.mk a)) := by
  have hstrict : (1 : ℝ) < powerMean 2 (1 / 2) t := by
    rw [powerMean_def]
    have hgt1 : (1 : ℝ) < ((2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t) / 2 := by
      have h2t : (1 : ℝ) < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht
      have hinv : (1 / 2 : ℝ) ^ t = ((2 : ℝ) ^ t)⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num)]
      rw [hinv]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ t := by linarith
      have hsq : 0 < ((2 : ℝ) ^ t - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hmul := mul_lt_mul_of_pos_right hsq (inv_pos.mpr hpos2)
      field_simp [hpos2.ne'] at hmul ⊢
      linarith
    exact Real.one_lt_rpow hgt1 (by positivity)
  have hcont : ContinuousAt (fun c : ℝ ↦ powerMean c (1 / 2) t) 2 := by
    simp only [powerMean_def]
    have h1 : ContinuousAt (fun c : ℝ ↦ c ^ t) 2 :=
      continuousAt_id.rpow_const (Or.inl (by norm_num))
    have h2 : ContinuousAt (fun c : ℝ ↦ (c ^ t + (1 / 2 : ℝ) ^ t) / 2) 2 :=
      (h1.add continuousAt_const).div_const 2
    exact h2.rpow_const (Or.inl (by positivity))
  have hev : ∀ᶠ c in 𝓝 (2 : ℝ), 1 < powerMean c (1 / 2) t :=
    hcont.eventually (lt_mem_nhds hstrict)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let c : ℝ := max 1 (2 - δ / 2)
  have hc_lt2 : c < 2 := max_lt (by norm_num) (by linarith)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_dist : dist c 2 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 2 - δ / 2 ≤ c := le_max_right _ _
    linarith
  have hc_pm : 1 < powerMean c (1 / 2) t := hδ hc_dist
  refine ⟨c, ⟨hc_pos, hc_lt2⟩, ?_⟩
  dsimp only
  have hpos : ∀ n : ℕ, 0 < sharpnessSeq c n := fun n ↦ by
    cases n with
    | zero => simpa using hc_pos
    | succ k => simp only [sharpnessSeq_succ]; positivity
  have hpm : ∀ n : ℕ, 1 ≤ n →
      sharpnessSeq c n ≤ powerMean (sharpnessSeq c (n - 1)) (sharpnessSeq c (n + 1)) t := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have h1 : sharpnessSeq c 1 = 1 := by simp [sharpnessSeq]
      have h2 : sharpnessSeq c 2 = 1 / 2 := by norm_num [sharpnessSeq]
      rw [h1, Nat.sub_self, sharpnessSeq_zero, show (1 : ℕ) + 1 = 2 by rfl, h2]
      exact hc_pm.le
    · exact sharpnessSeq_tail_powerMean c ht hgt
  have hcoeff2 : 0 < PowerSeries.coeff 2 (PowerSeries.mk (sharpnessSeq c))⁻¹ := by
    rw [sharpnessSeq_coeff_inv_two hc_pos]
    exact div_pos (by linarith) (pow_pos hc_pos 3)
  exact ⟨hpos, fun _ hx ↦ sharpnessSeq_summable c hx, fun _ hx ↦
    sharpnessSeq_not_summable_of_one_le c hx, hpm, hcoeff2,
    not_hasKaluzaSignProperty_of_pos (by omega) hcoeff2⟩

end Papers.arxiv_1010_5337
