module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1009_5021.CrowdODE
public import Papers.arxiv_1009_5021.CrowdStationary

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Crowd Dynamics Pre-Limit Drift and Kurtz Jump/Error Estimates

Formalizes the rescaled chat parameter $c_N(s) = s / N$ (Eq. (16)), the pre-limit drift vector
$V^N(y)$ (Eq. (19), `ex.tex:59`), the explicit convexity error bound $a_N(s) \to 0$ (`ex.tex:99`),
and Kurtz's three drift/jump conditions Eqs. (23)--(25) (`ex.tex:87-120`) from Section 5 of
Jean-Yves Le Boudec's paper *The Stationary Behaviour of Fluid Limits of Reversible Processes is
Concentrated on Stationary Points* (`arXiv:1009.5021v4`).

## Main declarations

- `Papers.arxiv_1009_5021.crowdChatRate`, `Papers.arxiv_1009_5021.crowdChatRate_of_lt`,
  `Papers.arxiv_1009_5021.crowdChatRate_nonneg`, `Papers.arxiv_1009_5021.crowdChatRate_lt_one`.
- `Papers.arxiv_1009_5021.crowdDriftApprox`,
  `Papers.arxiv_1009_5021.crowdDriftApprox_of_scaleConfig`.
- `Papers.arxiv_1009_5021.crowdErrorBound`,
  `Papers.arxiv_1009_5021.tendsto_crowdErrorBound_zero`,
  `Papers.arxiv_1009_5021.abs_crowd_term_sub_le`,
  `Papers.arxiv_1009_5021.norm_crowdDriftApprox_sub_crowdDrift_le`.
- `Papers.arxiv_1009_5021.norm_scaleConfig_moveConfig_sub`,
  `Papers.arxiv_1009_5021.crowdJumpNormBound`,
  `Papers.arxiv_1009_5021.crowdJumpNormBound_le`,
  `Papers.arxiv_1009_5021.crowdJumpTruncNormBound`,
  `Papers.arxiv_1009_5021.crowdJumpTruncNormBound_eq_zero`.

## Source correspondence

Corresponds to `ex.tex` (Section 5):
- Eq. (16) (line 41) and pre-limit drift $V^N(y)$ (Eq. (19), lines 52--60): `crowdChatRate`,
  `crowdDriftApprox`, `crowdDriftApprox_of_scaleConfig`.
- Eq. (23) (lines 87, 92--107): `crowdErrorBound`, `tendsto_crowdErrorBound_zero`,
  `abs_crowd_term_sub_le`, `norm_crowdDriftApprox_sub_crowdDrift_le`.
- Eq. (24) (lines 88, 109--115): `crowdJumpNormBound`, `crowdJumpNormBound_le`.
- Eq. (25) (lines 89, 117--120): `crowdJumpTruncNormBound`,
  `crowdJumpTruncNormBound_eq_zero`.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter TopologicalSpace
open scoped NNReal Topology

section KurtzDriftBounds

variable {V : Type*} [Fintype V]

/-- Rescaled chat probability `c_N(s) = s / N`, guarded by `s < N` so that `0 ≤ c < 1` holds for
all `s ≥ 0` and every `N : ℕ+`, with `crowdChatRate s N = s / N` whenever `s < N`. -/
noncomputable def crowdChatRate (s : ℝ) (N : ℕ+) : ℝ :=
  if s < (N : ℝ) then s / (N : ℝ) else 0

/-- Unfolding identity for `crowdChatRate`. -/
theorem crowdChatRate_def (s : ℝ) (N : ℕ+) :
    crowdChatRate s N = if s < (N : ℝ) then s / (N : ℝ) else 0 := by rfl

/-- When `s < N`, `crowdChatRate s N` equals `s / N`. -/
theorem crowdChatRate_of_lt {s : ℝ} {N : ℕ+} (hs : s < (N : ℝ)) :
    crowdChatRate s N = s / (N : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ (h hs).elim

/-- Nonnegativity of `crowdChatRate s N` for `0 ≤ s`. -/
theorem crowdChatRate_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) : 0 ≤ crowdChatRate s N := by
  dsimp only [crowdChatRate]
  split_ifs
  · positivity
  · exact le_rfl

/-- Strict upper bound `crowdChatRate s N < 1` for every `s : ℝ` and `N : ℕ+`. -/
theorem crowdChatRate_lt_one {s : ℝ} (N : ℕ+) : crowdChatRate s N < 1 := by
  dsimp only [crowdChatRate]
  split_ifs with hs
  · exact (div_lt_one (Nat.cast_pos.mpr N.pos)).mpr hs
  · exact zero_lt_one

/-- Pre-limit drift vector `V^N(y)` at occupancy vector `y : V → ℝ`:
`V^N(y)_i = -y_i (1 - c_N(s))^{⌊N y_i⌋₊ - 1} + ∑_j y_j (1 - c_N(s))^{⌊N y_j⌋₊ - 1} Q_{j, i}`. -/
noncomputable def crowdDriftApprox (G : SimpleGraph V) (s : ℝ) (N : ℕ+)
    (y : V → ℝ) (i : V) : ℝ :=
  -(y i * (1 - crowdChatRate s N) ^ (Nat.floor ((N : ℝ) * y i) - 1)) +
    ∑ j : V, y j * (1 - crowdChatRate s N) ^ (Nat.floor ((N : ℝ) * y j) - 1) *
      routingMatrix G j i

/-- On feasible grid points `scaleConfig V N n`, `crowdDriftApprox` matches the exact
finite-population mean drift of `X^N / N`. -/
theorem crowdDriftApprox_of_scaleConfig (G : SimpleGraph V) (s : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) (i : V) :
    crowdDriftApprox G s N (scaleConfig V N n).1 i =
      -((n.1 i : ℝ) / (N : ℝ) * crowdDepRate (crowdChatRate s N) (n.1 i)) +
        ∑ j : V, (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (crowdChatRate s N) (n.1 j) *
          routingMatrix G j i := by
  have hfloor (k : V) : Nat.floor ((N : ℝ) * ((n.1 k : ℝ) / (N : ℝ))) = n.1 k := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    rw [mul_div_cancel₀ _ hN, Nat.floor_natCast]
  simp only [crowdDriftApprox, crowdDepRate_apply, scaleConfig_apply, hfloor]

/-- Explicit drift approximation error bound
$a_N(s) = \max(s / N, |(N - 1)\log(1 - s / N) + s|)$. -/
noncomputable def crowdErrorBound (s : ℝ) (N : ℕ+) : ℝ :=
  max (s / (N : ℝ)) |((N : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s|

/-- Nonnegativity of `crowdErrorBound s N` when `0 ≤ s`. -/
theorem crowdErrorBound_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) : 0 ≤ crowdErrorBound s N :=
  le_max_of_le_left (div_nonneg hs (Nat.cast_nonneg _))

/-- Convergence `crowdErrorBound s N → 0` as `N → ∞` for every `s ≥ 0`. -/
theorem tendsto_crowdErrorBound_zero {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ+ ↦ crowdErrorBound s N) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun N : ℕ+ ↦ s / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hmul_log : Tendsto
      (fun N : ℕ+ ↦ ((N : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s) atTop (𝓝 0) := by
    have hlog_eq : ∀ᶠ N : ℕ+ in atTop,
        ((N : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s =
          -((N : ℝ) * (-Real.log (1 - s / (N : ℝ))) - s) - Real.log (1 - s / (N : ℝ)) := by
      filter_upwards with N
      ring
    have hlog_ratio : Tendsto (fun N : ℕ+ ↦ (N : ℝ) * Real.log (1 - s / (N : ℝ)))
        atTop (𝓝 (-s)) := by
      by_cases hs0 : s = 0
      · subst hs0
        simp
      · have hzero : Tendsto (fun N : ℕ+ ↦ -(s / (N : ℝ))) atTop (𝓝 0) := by
          simpa using hdiv.neg
        have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := (hasDerivAt_id' 0).const_add 1
          have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + (0 : ℝ))) 0 :=
            h1.log (by norm_num)
          simpa using h2
        have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
          have hst := hderiv.tendsto_slope_zero
          simpa only [add_zero, zero_add, Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]
            using hst
        have hne : ∀ᶠ N : ℕ+ in atTop, -(s / (N : ℝ)) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
          filter_upwards with N
          exact neg_ne_zero.mpr (div_ne_zero hs0 (Nat.cast_ne_zero.mpr N.ne_zero))
        have hcomp :=
          hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hne)
        have hmul := hcomp.const_mul (-s)
        simp only [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards with N
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
        dsimp only [Function.comp_def]
        rw [← sub_eq_add_neg]
        field_simp [hN, hs0]
    have hlog_sub : Tendsto (fun N : ℕ+ ↦ Real.log (1 - s / (N : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ+ ↦ 1 - s / (N : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hneg_zero : Tendsto
        (fun N : ℕ+ ↦ -((N : ℝ) * (-Real.log (1 - s / (N : ℝ))) - s) -
          Real.log (1 - s / (N : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ+ ↦ (N : ℝ) * (-Real.log (1 - s / (N : ℝ))) - s)
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun N : ℕ+ ↦ -((N : ℝ) * Real.log (1 - s / (N : ℝ))) - s)
            atTop (𝓝 0) := by
          simpa using hlog_ratio.neg.sub (tendsto_const_nhds (x := s))
        simpa [mul_neg] using h2
      simpa using (h1.neg).sub hlog_sub
    exact hneg_zero.congr' (hlog_eq.mono fun _ h ↦ h.symm)
  have heq : (fun N : ℕ+ ↦ crowdErrorBound s N) =
      fun N : ℕ+ ↦ max (s / (N : ℝ)) |((N : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s| := rfl
  rw [heq]
  simpa using hdiv.max (hmul_log.abs)

private lemma abs_exp_sub_exp_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hderiv : ∀ z ∈ Set.Icc (0 : ℝ) (max x y),
      HasDerivWithinAt (fun u ↦ Real.exp (-u)) (-Real.exp (-z)) (Set.Icc (0 : ℝ) (max x y)) z :=
    fun z _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-z) * (-1)) z :=
        (hasDerivAt_id' z).neg.exp
      rw [mul_neg, mul_one] at hd
      exact hd.hasDerivWithinAt
  have hbdd : ∀ z ∈ Set.Icc (0 : ℝ) (max x y), ‖-Real.exp (-z)‖ ≤ 1 := by
    intro z hz
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.1)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbdd
    (convex_Icc (0 : ℝ) (max x y)) ⟨hy, le_max_right x y⟩ ⟨hx, le_max_left x y⟩
  simpa only [Real.norm_eq_abs, one_mul] using hmv

/-- Coordinatewise `crowdErrorBound` estimate for `(k / N) * (1 - s / N)^{k - 1}` against
`(k / N) * exp(-s k / N)` for `0 ≤ k ≤ N` and `0 ≤ s < N`. -/
theorem abs_crowd_term_sub_le {s : ℝ} (hs : 0 ≤ s) {N : ℕ+} (hN : s < (N : ℝ)) (k : ℕ)
    (hk : k ≤ (N : ℕ)) :
    |(k : ℝ) / (N : ℝ) * (1 - s / (N : ℝ)) ^ (k - 1) -
        ((k : ℝ) / (N : ℝ)) * Real.exp (-s * ((k : ℝ) / (N : ℝ)))| ≤
      crowdErrorBound s N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [crowdErrorBound_nonneg hs N]
  · have hc_pos : 0 < 1 - s / (N : ℝ) := by
      have : s / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hN
      linarith
    have hlog_np : Real.log (1 - s / (N : ℝ)) ≤ 0 := Real.log_nonpos hc_pos.le (by
      have : 0 ≤ s / (N : ℝ) := div_nonneg hs hN_pos.le
      linarith)
    have hx_nn : 0 ≤ -(((k - 1 : ℕ) : ℝ) * Real.log (1 - s / (N : ℝ))) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_np)
    have hy_nn : 0 ≤ s * ((k : ℝ) / (N : ℝ)) :=
      mul_nonneg hs (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
    have hpow : (1 - s / (N : ℝ)) ^ (k - 1) =
        Real.exp (-(-(((k - 1 : ℕ) : ℝ) * Real.log (1 - s / (N : ℝ))))) := by
      rw [neg_neg, mul_comm, Real.exp_mul, Real.exp_log hc_pos, Real.rpow_natCast]
    have hdiff_le :
        |(1 - s / (N : ℝ)) ^ (k - 1) - Real.exp (-s * ((k : ℝ) / (N : ℝ)))| ≤
          |(((k : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s * ((k : ℝ) / (N : ℝ)))| := by
      rw [hpow, show -s * ((k : ℝ) / (N : ℝ)) = -(s * ((k : ℝ) / (N : ℝ))) by ring]
      refine (abs_exp_sub_exp_le hx_nn hy_nn).trans_eq ?_
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      rw [hk1, abs_sub_comm]
      congr 1
      ring
    have hconv :
        |((k : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s * ((k : ℝ) / (N : ℝ))| ≤
          crowdErrorBound s N := by
      let A : ℝ := s / (N : ℝ)
      let B : ℝ := ((N : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s
      let t : ℝ := ((k : ℝ) - 1) / ((N : ℝ) - 1)
      have hN1_cases : (N : ℕ) = 1 ∨ 1 < (N : ℕ) := by
        have := N.pos; omega
      rcases hN1_cases with hN1 | hN1
      · have hk1 : k = 1 := by omega
        subst hk1
        have hN_eq : (N : ℝ) = 1 := by exact_mod_cast hN1
        rw [Nat.cast_one, sub_self, zero_mul, zero_add, hN_eq, div_one, mul_one,
          abs_of_nonneg hs]
        exact (le_max_left _ _).trans_eq (by rw [crowdErrorBound, hN_eq, div_one])
      · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          linarith
        have ht0 : 0 ≤ t := div_nonneg (by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          linarith) hN1_pos.le
        have ht1 : t ≤ 1 := (div_le_one hN1_pos).mpr (by
          have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          linarith)
        have hlin : ((k : ℝ) - 1) * Real.log (1 - s / (N : ℝ)) + s * ((k : ℝ) / (N : ℝ)) =
            (1 - t) * A + t * B := by
          dsimp only [A, B, t]
          field_simp [hN_pos.ne', hN1_pos.ne']
          ring
        rw [hlin]
        calc |(1 - t) * A + t * B| ≤ |(1 - t) * A| + |t * B| := abs_add_le _ _
          _ = (1 - t) * |A| + t * |B| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
          _ ≤ (1 - t) * crowdErrorBound s N + t * crowdErrorBound s N := by
              have hA_nn : 0 ≤ A := div_nonneg hs hN_pos.le
              have hA_le : |A| ≤ crowdErrorBound s N := by
                rw [abs_of_nonneg hA_nn]
                exact le_max_left _ _
              have hB_le : |B| ≤ crowdErrorBound s N := le_max_right _ _
              exact add_le_add
                (mul_le_mul_of_nonneg_left hA_le (sub_nonneg.mpr ht1))
                (mul_le_mul_of_nonneg_left hB_le ht0)
          _ = crowdErrorBound s N := by ring
    have hy_nonneg : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hy_le_one : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    calc |(k : ℝ) / (N : ℝ) * (1 - s / (N : ℝ)) ^ (k - 1) -
            ((k : ℝ) / (N : ℝ)) * Real.exp (-s * ((k : ℝ) / (N : ℝ)))|
        = ((k : ℝ) / (N : ℝ)) *
            |(1 - s / (N : ℝ)) ^ (k - 1) - Real.exp (-s * ((k : ℝ) / (N : ℝ)))| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hy_nonneg]
      _ ≤ 1 * crowdErrorBound s N :=
          mul_le_mul hy_le_one (hdiff_le.trans hconv) (abs_nonneg _) zero_le_one
      _ = crowdErrorBound s N := one_mul _

/-- Uniform sup-norm drift approximation bound on $\Delta_V^N$:
`‖V^N(scaleConfig V N n) - V(scaleConfig V N n)‖ ≤ (1 + card V) * a_N(s)` for `0 ≤ s < N`. -/
theorem norm_crowdDriftApprox_sub_crowdDrift_le (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ+} (hN : s < (N : ℝ)) (n : CrowdConfig V N) :
    ‖crowdDriftApprox G s N (scaleConfig V N n).1 - crowdDrift G s (scaleConfig V N n).1‖ ≤
      (1 + (Fintype.card V : ℝ)) * crowdErrorBound s N := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (crowdErrorBound_nonneg hs N))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, crowdDriftApprox_of_scaleConfig,
    crowdChatRate_of_lt hN, crowdDrift_apply]
  let err (j : V) : ℝ :=
    (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 j) -
      (scaleConfig V N n).1 j * Real.exp (-s * (scaleConfig V N n).1 j)
  have herr_le : ∀ j : V, |err j| ≤ crowdErrorBound s N := by
    intro j
    have hnj : n.1 j ≤ (N : ℕ) := by
      have hle : n.1 j ≤ ∑ k : V, n.1 k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    simpa only [err, scaleConfig_apply, crowdDepRate_apply] using
      abs_crowd_term_sub_le hs hN (n.1 j) hnj
  have hsub :
      -((n.1 i : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 i)) +
          ∑ j : V, (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 j) *
            routingMatrix G j i -
        (-((scaleConfig V N n).1 i * Real.exp (-s * (scaleConfig V N n).1 i)) +
          ∑ j : V, (scaleConfig V N n).1 j * Real.exp (-s * (scaleConfig V N n).1 j) *
            routingMatrix G j i) =
        -err i + ∑ j : V, err j * routingMatrix G j i := by
    have hsum_diff :
        ∑ j : V, (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 j) * routingMatrix G j i -
          ∑ j : V, (scaleConfig V N n).1 j * Real.exp (-s * (scaleConfig V N n).1 j) *
            routingMatrix G j i =
          ∑ j : V, err j * routingMatrix G j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [err]
      ring
    calc -((n.1 i : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 i)) +
            ∑ j : V, (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 j) *
              routingMatrix G j i -
          (-((scaleConfig V N n).1 i * Real.exp (-s * (scaleConfig V N n).1 i)) +
            ∑ j : V, (scaleConfig V N n).1 j * Real.exp (-s * (scaleConfig V N n).1 j) *
              routingMatrix G j i)
        = -((n.1 i : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 i) -
              (scaleConfig V N n).1 i * Real.exp (-s * (scaleConfig V N n).1 i)) +
            (∑ j : V, (n.1 j : ℝ) / (N : ℝ) * crowdDepRate (s / (N : ℝ)) (n.1 j) *
              routingMatrix G j i -
            ∑ j : V, (scaleConfig V N n).1 j * Real.exp (-s * (scaleConfig V N n).1 j) *
              routingMatrix G j i) := by ring
      _ = -err i + ∑ j : V, err j * routingMatrix G j i := by
          rw [hsum_diff]
  rw [hsub]
  calc |-err i + ∑ j : V, err j * routingMatrix G j i|
      ≤ |-err i| + |∑ j : V, err j * routingMatrix G j i| := abs_add_le _ _
    _ ≤ crowdErrorBound s N + ∑ j : V, |err j * routingMatrix G j i| := by
        rw [abs_neg]
        exact add_le_add (herr_le i) (Finset.abs_sum_le_sum_abs _ _)
    _ = crowdErrorBound s N + ∑ j : V, |err j| * routingMatrix G j i := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (routingMatrix_nonneg G j i)]
    _ ≤ crowdErrorBound s N + ∑ _j : V, crowdErrorBound s N * 1 := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_mul (herr_le j) (routingMatrix_le_one G j i)
          (routingMatrix_nonneg G j i) (crowdErrorBound_nonneg hs N)
    _ = (1 + (Fintype.card V : ℝ)) * crowdErrorBound s N := by simp; ring

end KurtzDriftBounds

section KurtzJumpBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every single-person move `moveConfig n hij hi` changes `scaleConfig V N n` by sup-norm
exactly `1 / N`. -/
theorem norm_scaleConfig_moveConfig_sub {N : ℕ+} (n : CrowdConfig V N) {i j : V} (hij : i ≠ j)
    (hi : 1 ≤ n.1 i) :
    ‖(scaleConfig V N (moveConfig n hij hi)).1 - (scaleConfig V N n).1‖ = (1 : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hle : ‖(scaleConfig V N (moveConfig n hij hi)).1 - (scaleConfig V N n).1‖ ≤
      (1 : ℝ) / (N : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs, scaleConfig_apply, scaleConfig_apply]
    by_cases hki : k = i
    · subst hki
      rw [moveConfig_apply_left, Nat.cast_sub hi, Nat.cast_one]
      have heq : ((n.1 k : ℝ) - 1) / (N : ℝ) - (n.1 k : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by ring
      rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
    · by_cases hkj : k = j
      · subst hkj
        rw [moveConfig_apply_right, Nat.cast_add, Nat.cast_one]
        have heq : ((n.1 k : ℝ) + 1) / (N : ℝ) - (n.1 k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        rw [heq, abs_of_pos (one_div_pos.mpr hN_pos)]
      · rw [moveConfig_apply_of_ne n hij hi hki hkj, sub_self, abs_zero]
        positivity
  have hge : (1 : ℝ) / (N : ℝ) ≤
      ‖(scaleConfig V N (moveConfig n hij hi)).1 - (scaleConfig V N n).1‖ := by
    have hc := norm_le_pi_norm
      ((scaleConfig V N (moveConfig n hij hi)).1 - (scaleConfig V N n).1) j
    rw [Pi.sub_apply, Real.norm_eq_abs, scaleConfig_apply, scaleConfig_apply,
      moveConfig_apply_right, Nat.cast_add, Nat.cast_one] at hc
    have heq : ((n.1 j : ℝ) + 1) / (N : ℝ) - (n.1 j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    rwa [heq, abs_of_pos (one_div_pos.mpr hN_pos)] at hc
  exact le_antisymm hle hge

/-- Expected sup-norm of jump per unit time $A^N(n / N)$ at configuration `n`. -/
noncomputable def crowdJumpNormBound (G : SimpleGraph V) (s : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : ℝ :=
  ∑ n' : CrowdConfig V N, crowdJumpRate G (crowdChatRate s N) N n n' *
    ‖(scaleConfig V N n').1 - (scaleConfig V N n).1‖

/-- Uniform bound `crowdJumpNormBound G s N n ≤ 1` for all `N : ℕ+`, `n : CrowdConfig V N`, and
`s ≥ 0` on a connected nontrivial graph. -/
theorem crowdJumpNormBound_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ+) (n : CrowdConfig V N) :
    crowdJumpNormBound G s N n ≤ 1 := by
  dsimp only [crowdJumpNormBound]
  rw [sum_crowdJumpRate_mul]
  have hterm_le : ∀ i j : V,
      (if h : i ≠ j ∧ 1 ≤ n.1 i then
        (n.1 i : ℝ) * crowdDepRate (crowdChatRate s N) (n.1 i) * routingMatrix G i j *
          ‖(scaleConfig V N (moveConfig n h.1 h.2)).1 - (scaleConfig V N n).1‖
      else 0) ≤ ((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j := by
    intro i j
    split_ifs with h
    · rw [norm_scaleConfig_moveConfig_sub n h.1 h.2]
      have hdep : crowdDepRate (crowdChatRate s N) (n.1 i) ≤ 1 :=
        crowdDepRate_le_one (crowdChatRate_nonneg hs N) (crowdChatRate_lt_one N).le (n.1 i)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
      have hnn : 0 ≤ ((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) (routingMatrix_nonneg G i j)
      calc (n.1 i : ℝ) * crowdDepRate (crowdChatRate s N) (n.1 i) * routingMatrix G i j *
              ((1 : ℝ) / (N : ℝ))
          = crowdDepRate (crowdChatRate s N) (n.1 i) *
              (((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j) := by ring
        _ ≤ 1 * (((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j) :=
            mul_le_mul_of_nonneg_right hdep hnn
        _ = ((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j := one_mul _
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (routingMatrix_nonneg G i j)
  calc ∑ i : V, ∑ j : V,
        (if h : i ≠ j ∧ 1 ≤ n.1 i then
          (n.1 i : ℝ) * crowdDepRate (crowdChatRate s N) (n.1 i) * routingMatrix G i j *
            ‖(scaleConfig V N (moveConfig n h.1 h.2)).1 - (scaleConfig V N n).1‖
        else 0)
      ≤ ∑ i : V, ∑ j : V, ((n.1 i : ℝ) / (N : ℝ)) * routingMatrix G i j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
    _ = ∑ i : V, ((n.1 i : ℝ) / (N : ℝ)) * ∑ j : V, routingMatrix G i j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : V, (n.1 i : ℝ) / (N : ℝ) := by simp [sum_routingMatrix_row hG]
    _ = 1 := (scaleConfig V N n).2.2

/-- Expected sup-norm of jumps per unit time exceeding threshold $\delta_N = 1 / N$. -/
noncomputable def crowdJumpTruncNormBound (G : SimpleGraph V) (s : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : ℝ :=
  ∑ n' : CrowdConfig V N,
    if (1 : ℝ) / (N : ℝ) < ‖(scaleConfig V N n').1 - (scaleConfig V N n).1‖ then
      crowdJumpRate G (crowdChatRate s N) N n n' *
        ‖(scaleConfig V N n').1 - (scaleConfig V N n).1‖
    else 0

/-- Because every admissible jump of $Y^N$ has sup-norm `1 / N`, the truncated jump norm rate
`crowdJumpTruncNormBound G s N n` vanishes identically. -/
theorem crowdJumpTruncNormBound_eq_zero (G : SimpleGraph V) (s : ℝ) (N : ℕ+)
    (n : CrowdConfig V N) : crowdJumpTruncNormBound G s N n = 0 := by
  dsimp only [crowdJumpTruncNormBound]
  refine Finset.sum_eq_zero fun n' _ ↦ ?_
  split_ifs with hgt
  · have hnot : ∀ ⦃i j : V⦄ (hij : i ≠ j) (hi : 1 ≤ n.1 i), n' ≠ moveConfig n hij hi := by
      intro i j hij hi heq
      have hle := (norm_scaleConfig_moveConfig_sub n hij hi).le
      rw [← heq] at hle
      exact (not_lt_of_ge hle) hgt
    rw [crowdJumpRate_eq_zero_of_not_move G (crowdChatRate s N) N hnot, zero_mul]
  · rfl

end KurtzJumpBounds

end Papers.arxiv_1009_5021
