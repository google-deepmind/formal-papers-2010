module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hoheisel, C. Kanzow, B. S. Mordukhovich,
   H. Phan, "Generalized Newton's Method based on Graphical Derivatives", arXiv:1009.0410v1,
   https://arxiv.org/abs/1009.0410v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_0410.GraphicalDerivatives
public import Papers.arxiv_1009_0410.ThibaultRegularity

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dyadic Piecewise-Linear Oscillatory Example: Metric Regularity without Semismoothness

This module formalizes the dyadic piecewise-linear oscillatory mapping of Hoheisel, Kanzow,
Mordukhovich, and Phan (`arXiv:1009.0410v1`, Section 4, Example 4.11) under standard Lean axioms:

1. **Explicit dyadic wedge construction (`dyadicOscNode`, `dyadicOscPiecewiseFun`)**: on each
   dyadic interval `(2^{-k}, 2^{-(k-1)}]` (`k ≥ 1`), the mapping oscillates between `x` and
   `(1 - 2^{-k}) x + 4^{-k}` along geometric breakpoints `2^{-k} + dyadicOscNode k n` with slopes
   `1 + 4^{-k}` (`Even n`) and `1 - 2^{-k} - 4^{-k}` (`Odd n`), extended by `0` at `0`, `x` on
   `(1, ∞)`, and odd symmetry on `(-∞, 0)`.
2. **Wedge envelope and uniform bi-Lipschitz regularity**: the dyadic envelope inequality, sharp
   slope bounds on each dyadic interval, global uniform bi-Lipschitz monotonicity (`[1/4, 5/4]`),
   continuity, strict monotonicity, bijectivity, directional boundedness, metric regularity,
   coderivative kernel triviality, and the global generalized-Newton directional bound.
3. **Graphical derivative bounds and quadratic Newton approximation**: sharp interval bounds on
   `graphicalDeriv` at `x ∈ (2^{-k}, 2^{-(k-1)}]` in direction `0 - x`, the dyadic estimate
   `|H(x) - H(0) + v| ≤ 2^{-k} |x| + 2 · 4^{-k}`, the uniform quadratic estimate
   `|H(x) - H(0) + v| ≤ 4 x^2` on `[-1, 1]`, and `o(|x|)` Newton approximation at `0`.
4. **Failure of directional differentiability around `0`**: exact computation
   `D H(2^{-k})(1) = [1 - 2^{-k}, 1]` (`k ≥ 1`), non-existence of right directional derivatives
   at every dyadic node `2^{-k}`, and failure of eventual right directional differentiability.

## Main declarations (in `Papers.arxiv_1009_0410`)

- `dyadicOscNode`, `dyadicOscPiecewiseFun`, `dyadicOscPiecewiseFun_zero`,
  `dyadicOscPiecewiseFun_one`, `dyadicOscPiecewiseFun_neg`, `dyadicOscPiecewiseFun_dyadic`,
  `dyadicOscPiecewiseFun_eq_even_subinterval`, `dyadicOscPiecewiseFun_eq_odd_subinterval`.
- `dyadicOscPiecewiseFun_envelope`, `dyadicOscPiecewiseFun_sub_bounds_on_dyadic`,
  `dyadicOscPiecewiseFun_sub_bounds`, `lipschitzWith_dyadicOscPiecewiseFun`,
  `continuous_dyadicOscPiecewiseFun`, `strictMono_dyadicOscPiecewiseFun`,
  `bijective_dyadicOscPiecewiseFun`, `locallyLipschitzAt_dyadicOscPiecewiseFun_zero`,
  `isDirectionallyBoundedAround_dyadicOscPiecewiseFun_zero`,
  `isMetricallyRegularAt_dyadicOscPiecewiseFun_zero`,
  `ker_coderivative_dyadicOscPiecewiseFun_zero`,
  `exists_mem_restrGraphicalDeriv_sub_le_dyadicOscPiecewiseFun`.
- `graphicalDeriv_dyadicOscPiecewiseFun_neg_self_bounds`,
  `abs_dyadicOscPiecewiseFun_newton_approx_le_dyadic`,
  `abs_dyadicOscPiecewiseFun_newton_approx_le_sq`,
  `eventually_abs_dyadicOscPiecewiseFun_newton_approx_le`,
  `graphicalDeriv_dyadicOscPiecewiseFun_dyadic`,
  `not_exists_hasRightDirDerivAt_dyadicOscPiecewiseFun_dyadic`,
  `not_eventually_hasRightDirDerivAt_dyadicOscPiecewiseFun_zero`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 4, lines 1387–1468,
`Example 4.11`, equation (4.16)).

## Formalization Notes

- **Line 1437 sign misprint**: Multiplying `[1 - 2^{-k} - 2^{-2k}, 1 + 2^{-2k}]` by
  `0 - x = -x < 0` gives `v ≤ -(1 - 2^{-k} - 2^{-2k}) x` rather than `+(1 - 2^{-k} - 2^{-2k}) x`
  (`graphicalDeriv_dyadicOscPiecewiseFun_neg_self_bounds`); lines 1441–1446 immediately use the
  true negative sign so `x - (1 - 2^{-k} - 2^{-2k}) x = (2^{-k} + 2^{-2k}) x = O(2^{-2k})`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_1009_0410

/-! ### Part 1: Dyadic Wedge Breakpoints and Piecewise-Linear Construction -/

/-- Local geometric breakpoint offset `2^{-k} · (2^k + 1)^{-n}` inside `(2^{-k}, 2^{-(k-1)}]`. -/
noncomputable def dyadicOscNode (k n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k * (1 / ((2 : ℝ) ^ k + 1)) ^ n

/-- Definitional unfolding of `dyadicOscNode`. -/
theorem dyadicOscNode_def (k n : ℕ) :
    dyadicOscNode k n = (1 / 2 : ℝ) ^ k * (1 / ((2 : ℝ) ^ k + 1)) ^ n := by rfl

/-- At `n = 0`, `dyadicOscNode k 0 = (1 / 2) ^ k`. -/
@[simp, grind =]
theorem dyadicOscNode_zero (k : ℕ) : dyadicOscNode k 0 = (1 / 2 : ℝ) ^ k := by
  simp [dyadicOscNode]

/-- One-step geometric recurrence for `dyadicOscNode`. -/
theorem dyadicOscNode_succ (k n : ℕ) :
    dyadicOscNode k (n + 1) = dyadicOscNode k n * (1 / ((2 : ℝ) ^ k + 1)) := by
  rw [dyadicOscNode, dyadicOscNode, pow_succ, mul_assoc]

private lemma two_pow_add_one_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k + 1 := by positivity
private lemma two_pow_mul_half_pow (k : ℕ) : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num
private lemma quarter_pow_eq_sq_half_pow (k : ℕ) : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma half_pow_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ^ (k - 1) = (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
  rcases k with _ | m
  · cases Nat.not_succ_le_zero 0 hk
  · simp only [Nat.add_sub_cancel, pow_succ]; ring

private lemma dyadicOscNode_eq_mul_succ (k n : ℕ) :
    dyadicOscNode k n = ((2 : ℝ) ^ k + 1) * dyadicOscNode k (n + 1) := by
  rw [dyadicOscNode_succ]; field_simp [(two_pow_add_one_pos k).ne']

private lemma dyadic_ratio_pos (k : ℕ) : (0 : ℝ) < 1 / ((2 : ℝ) ^ k + 1) :=
  div_pos zero_lt_one (two_pow_add_one_pos k)
private lemma dyadic_ratio_lt_one (k : ℕ) : 1 / ((2 : ℝ) ^ k + 1) < 1 := by
  rw [div_lt_iff₀ (two_pow_add_one_pos k), one_mul]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

/-- Every dyadic node offset `dyadicOscNode k n` is strictly positive. -/
theorem dyadicOscNode_pos (k n : ℕ) : 0 < dyadicOscNode k n :=
  mul_pos (by positivity) (pow_pos (dyadic_ratio_pos k) n)

/-- For fixed `k`, `dyadicOscNode k` is strictly decreasing in `n`. -/
theorem dyadicOscNode_strictAnti (k : ℕ) : StrictAnti (dyadicOscNode k) :=
  strictAnti_nat_of_succ_lt fun n ↦
    (dyadicOscNode_succ k n).symm ▸
      mul_lt_of_lt_one_right (dyadicOscNode_pos k n) (dyadic_ratio_lt_one k)

/-- For fixed `k`, `dyadicOscNode k n → 0` as `n → ∞`. -/
theorem tendsto_dyadicOscNode (k : ℕ) : Tendsto (dyadicOscNode k) atTop (𝓝 (0 : ℝ)) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (dyadic_ratio_pos k).le
    (dyadic_ratio_lt_one k)).const_mul ((1 / 2 : ℝ) ^ k)
  rwa [mul_zero] at hlim

private noncomputable def dyadicOscPieceVal (k n : ℕ) (u : ℝ) : ℝ :=
  if n % 2 = 0 then dyadicOscNode k n + (1 + (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k n)
  else (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k n +
    (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k n)

private lemma dyadicOscPieceVal_succ_even {k n : ℕ} (hn : Even n) :
    dyadicOscPieceVal k n (dyadicOscNode k (n + 1)) =
      (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k (n + 1) := by
  simp only [dyadicOscPieceVal, Nat.even_iff.mp hn, ↓reduceIte]
  rw [dyadicOscNode_eq_mul_succ k n, quarter_pow_eq_sq_half_pow k]
  linear_combination -((1 / 2 : ℝ) ^ k * dyadicOscNode k (n + 1)) * two_pow_mul_half_pow k

private lemma dyadicOscPieceVal_succ_odd {k n : ℕ} (hn : ¬ Even n) :
    dyadicOscPieceVal k n (dyadicOscNode k (n + 1)) = dyadicOscNode k (n + 1) := by
  have hm : n % 2 ≠ 0 := fun h ↦ hn (Nat.even_iff.mpr h)
  simp only [dyadicOscPieceVal, hm, ↓reduceIte]
  rw [dyadicOscNode_eq_mul_succ k n, quarter_pow_eq_sq_half_pow k]
  linear_combination ((1 / 2 : ℝ) ^ k * dyadicOscNode k (n + 1)) * two_pow_mul_half_pow k

private lemma dyadicOscPieceVal_match_succ (k n : ℕ) :
    dyadicOscPieceVal k (n + 1) (dyadicOscNode k (n + 1)) =
      dyadicOscPieceVal k n (dyadicOscNode k (n + 1)) := by
  by_cases hn : Even n
  · have hm1 : (n + 1) % 2 ≠ 0 := by have := Nat.even_iff.mp hn; omega
    rw [dyadicOscPieceVal_succ_even hn]; simp [dyadicOscPieceVal, hm1]
  · have hm1 : (n + 1) % 2 = 0 := by
      have : n % 2 ≠ 0 := fun h ↦ hn (Nat.even_iff.mpr h); omega
    rw [dyadicOscPieceVal_succ_odd hn]; simp [dyadicOscPieceVal, hm1]

private lemma exists_succ_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 (0 : ℝ)))
    {u : ℝ} (hu : 0 < u) : ∃ n : ℕ, f (n + 1) < u :=
  ((hf.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hu)).exists

private noncomputable def strictAntiIdx (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 (0 : ℝ)))
    (u : ℝ) (hu : 0 < u) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_succ_lt_of_tendsto_zero hf hu)

private lemma mem_Ioc_strictAntiIdx {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 (0 : ℝ)))
    {u : ℝ} (hu : 0 < u) (hu0 : u ≤ f 0) :
    u ∈ Set.Ioc (f (strictAntiIdx f hf u hu + 1)) (f (strictAntiIdx f hf u hu)) := by
  let hEx := exists_succ_lt_of_tendsto_zero hf hu
  refine ⟨@Nat.find_spec _ (Classical.decPred _) hEx, ?_⟩
  dsimp only [strictAntiIdx]; generalize hm : @Nat.find _ (Classical.decPred _) hEx = m
  rcases m with _ | m'
  · exact hu0
  · exact not_lt.mp (@Nat.find_min _ (Classical.decPred _) hEx m' (by omega))

private lemma strictAntiIdx_eq_of_mem_Ioc {f : ℕ → ℝ} (hanti : StrictAnti f)
    (hf : Tendsto f atTop (𝓝 (0 : ℝ))) {u : ℝ} (hu : 0 < u) {n₀ : ℕ}
    (hmem : u ∈ Set.Ioc (f (n₀ + 1)) (f n₀)) : strictAntiIdx f hf u hu = n₀ := by
  let hEx := exists_succ_lt_of_tendsto_zero hf hu
  dsimp only [strictAntiIdx]
  have hle := @Nat.find_min' _ (Classical.decPred _) hEx n₀ hmem.1
  have hge : n₀ ≤ @Nat.find _ (Classical.decPred _) hEx := by
    by_contra hlt; push Not at hlt
    have h1 : f n₀ ≤ f (@Nat.find _ (Classical.decPred _) hEx + 1) := hanti.antitone (by omega)
    linarith [@Nat.find_spec _ (Classical.decPred _) hEx, hmem.2]
  omega

private lemma tendsto_pow_half : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 (0 : ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
private lemma strictAnti_pow_half : StrictAnti (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num)
private noncomputable def dyadicIdx (x : ℝ) (hx : 0 < x) : ℕ :=
  strictAntiIdx (fun m ↦ (1 / 2 : ℝ) ^ m) tendsto_pow_half x hx + 1
private lemma dyadicIdx_pos {x : ℝ} (hx : 0 < x) : 1 ≤ dyadicIdx x hx := Nat.succ_pos _

private lemma mem_Ioc_dyadicIdx {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    x ∈ Set.Ioc ((1 / 2 : ℝ) ^ dyadicIdx x hx) ((1 / 2 : ℝ) ^ (dyadicIdx x hx - 1)) := by
  simpa [dyadicIdx] using mem_Ioc_strictAntiIdx tendsto_pow_half hx (by simpa using hx1)

private lemma dyadicIdx_eq_of_mem_Ioc {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k)
    (hmem : x ∈ Set.Ioc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1))) : dyadicIdx x hx = k := by
  rcases k with _ | m₀
  · cases Nat.not_succ_le_zero 0 hk
  · rw [Nat.add_sub_cancel] at hmem
    rw [dyadicIdx, strictAntiIdx_eq_of_mem_Ioc strictAnti_pow_half tendsto_pow_half hx hmem]

private noncomputable def dyadicNodeIdx (k : ℕ) (u : ℝ) (hu : 0 < u) : ℕ :=
  strictAntiIdx (dyadicOscNode k) (tendsto_dyadicOscNode k) u hu

private noncomputable def dyadicOscPos (x : ℝ) : ℝ :=
  if hx : 0 < x then
    if hx1 : x ≤ 1 then
      let k := dyadicIdx x hx; let u := x - (1 / 2 : ℝ) ^ k
      (1 / 2 : ℝ) ^ k + dyadicOscPieceVal k
        (dyadicNodeIdx k u (sub_pos.mpr (mem_Ioc_dyadicIdx hx hx1).1)) u
    else x
  else 0

/-- The dyadic oscillatory piecewise-linear function `H : ℝ → ℝ`, equal to `0` at `0`, defined on
each dyadic interval `(2^{-k}, 2^{-(k-1)}]` (`k ≥ 1`) by alternating affine segments of slopes
`1 + 4^{-k}` and `1 - 2^{-k} - 4^{-k}` between `(1 - 2^{-k}) x + 4^{-k}` and `x`, equal to `x` for
`x > 1`, and extended oddly to `(-∞, 0)`. -/
noncomputable def dyadicOscPiecewiseFun (x : ℝ) : ℝ :=
  if 0 < x then dyadicOscPos x else if x < 0 then -dyadicOscPos (-x) else 0

/-- `dyadicOscPiecewiseFun` vanishes at the origin. -/
@[simp, grind =]
theorem dyadicOscPiecewiseFun_zero : dyadicOscPiecewiseFun 0 = 0 := by
  simp [dyadicOscPiecewiseFun]

/-- Odd symmetry `dyadicOscPiecewiseFun (-x) = -dyadicOscPiecewiseFun x` for all `x : ℝ`. -/
theorem dyadicOscPiecewiseFun_neg (x : ℝ) :
    dyadicOscPiecewiseFun (-x) = -dyadicOscPiecewiseFun x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [dyadicOscPiecewiseFun, hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp
  · simp [dyadicOscPiecewiseFun, hx, neg_neg_of_pos hx, not_lt.mpr (neg_neg_of_pos hx).le]

private lemma dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Ioc {k n : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hu : x - (1 / 2 : ℝ) ^ k ∈ Set.Ioc (dyadicOscNode k (n + 1)) (dyadicOscNode k n)) :
    dyadicOscPiecewiseFun x = (1 / 2 : ℝ) ^ k + dyadicOscPieceVal k n (x - (1 / 2 : ℝ) ^ k) := by
  have hx_gt : (1 / 2 : ℝ) ^ k < x := sub_pos.mp ((dyadicOscNode_pos k (n + 1)).trans hu.1)
  have hx_pos : 0 < x := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k).trans hx_gt
  have hu_top : dyadicOscNode k n ≤ (1 / 2 : ℝ) ^ k := by
    simpa using (dyadicOscNode_strictAnti k).antitone (Nat.zero_le n)
  have hx_pred : x ≤ (1 / 2 : ℝ) ^ (k - 1) := by rw [half_pow_pred_eq hk]; linarith [hu.2, hu_top]
  have hx_le_one : x ≤ 1 := hx_pred.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hk_eq : dyadicIdx x hx_pos = k := dyadicIdx_eq_of_mem_Ioc hx_pos hk ⟨hx_gt, hx_pred⟩
  simp only [dyadicOscPiecewiseFun, dyadicOscPos, hx_pos, hx_le_one, ↓reduceIte, ↓reduceDIte]
  generalize_proofs hu'; revert hu'; rw [hk_eq]; intro hu'
  rw [dyadicNodeIdx, strictAntiIdx_eq_of_mem_Ioc (dyadicOscNode_strictAnti k)
    (tendsto_dyadicOscNode k) hu' hu]

private lemma dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Icc {k n : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((1 / 2 : ℝ) ^ k + dyadicOscNode k (n + 1))
      ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) :
    dyadicOscPiecewiseFun x = (1 / 2 : ℝ) ^ k + dyadicOscPieceVal k n (x - (1 / 2 : ℝ) ^ k) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have hnext : ((1 / 2 : ℝ) ^ k + dyadicOscNode k (n + 1)) - (1 / 2 : ℝ) ^ k ∈
        Set.Ioc (dyadicOscNode k (n + 2)) (dyadicOscNode k (n + 1)) := by
      rw [add_sub_cancel_left]; exact ⟨dyadicOscNode_strictAnti k (Nat.lt_succ_self _), le_rfl⟩
    rw [dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Ioc hk hnext, add_sub_cancel_left,
      dyadicOscPieceVal_match_succ]
  · exact dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Ioc hk ⟨by linarith, by linarith [hx.2]⟩

/-- Explicit affine formula for `dyadicOscPiecewiseFun` on even subintervals (`Even n`), where the
slope is `1 + (1 / 4) ^ k`. -/
theorem dyadicOscPiecewiseFun_eq_even_subinterval {k n : ℕ} (hk : 1 ≤ k) (hn : Even n) {x : ℝ}
    (hx : x ∈ Set.Icc ((1 / 2 : ℝ) ^ k + dyadicOscNode k (n + 1))
      ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) :
    dyadicOscPiecewiseFun x = (1 / 2 : ℝ) ^ k + dyadicOscNode k n +
      (1 + (1 / 4 : ℝ) ^ k) * (x - ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) := by
  rw [dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Icc hk hx]
  simp only [dyadicOscPieceVal, Nat.even_iff.mp hn, ↓reduceIte]; ring

/-- Explicit affine formula for `dyadicOscPiecewiseFun` on odd subintervals (`Odd n`), where the
slope is `1 - (1 / 2) ^ k - (1 / 4) ^ k`. -/
theorem dyadicOscPiecewiseFun_eq_odd_subinterval {k n : ℕ} (hk : 1 ≤ k) (hn : Odd n) {x : ℝ}
    (hx : x ∈ Set.Icc ((1 / 2 : ℝ) ^ k + dyadicOscNode k (n + 1))
      ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) :
    dyadicOscPiecewiseFun x = (1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k n +
      (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (x - ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) := by
  have hm : n % 2 ≠ 0 := fun h ↦ (Nat.not_even_iff_odd.mpr hn) (Nat.even_iff.mpr h)
  rw [dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Icc hk hx]
  simp only [dyadicOscPieceVal, hm, ↓reduceIte]; ring

/-- Value of `dyadicOscPiecewiseFun` at every dyadic power `(1 / 2) ^ k` (`k : ℕ`). -/
theorem dyadicOscPiecewiseFun_dyadic (k : ℕ) :
    dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
  have h1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hx_eq : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + dyadicOscNode (k + 1) 0 := by
    rw [dyadicOscNode_zero, ← half_pow_pred_eq h1, Nat.add_sub_cancel]
  have hle : (1 / 2 : ℝ) ^ (k + 1) + dyadicOscNode (k + 1) 1 ≤ (1 / 2 : ℝ) ^ k :=
    hx_eq.symm ▸ add_le_add_right ((dyadicOscNode_strictAnti (k + 1) zero_lt_one).le) _
  rw [dyadicOscPiecewiseFun_eq_even_subinterval h1 Even.zero ⟨hle, hx_eq.le⟩, ← hx_eq, sub_self,
    mul_zero, add_zero]

/-- `simp`-normal form of `dyadicOscPiecewiseFun_dyadic` at `((2 : ℝ) ^ k)⁻¹`. -/
@[simp, grind =]
theorem dyadicOscPiecewiseFun_inv_two_pow (k : ℕ) :
    dyadicOscPiecewiseFun (((2 : ℝ) ^ k)⁻¹) = ((2 : ℝ) ^ k)⁻¹ := by
  simpa using dyadicOscPiecewiseFun_dyadic k

/-- `dyadicOscPiecewiseFun` fixes `1`. -/
@[simp, grind =]
theorem dyadicOscPiecewiseFun_one : dyadicOscPiecewiseFun 1 = 1 := by
  simpa using dyadicOscPiecewiseFun_dyadic 0

/-- `dyadicOscPiecewiseFun x = x` for all `x ≥ 1`. -/
theorem dyadicOscPiecewiseFun_of_one_le {x : ℝ} (hx : 1 ≤ x) : dyadicOscPiecewiseFun x = x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · exact dyadicOscPiecewiseFun_one
  · simp [dyadicOscPiecewiseFun, dyadicOscPos, zero_lt_one.trans hgt, not_le.mpr hgt]

/-- `dyadicOscPiecewiseFun x = x` for all `x ≤ -1`. -/
theorem dyadicOscPiecewiseFun_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    dyadicOscPiecewiseFun x = x := by
  rw [← neg_neg x, dyadicOscPiecewiseFun_neg, dyadicOscPiecewiseFun_of_one_le (by linarith),
    neg_neg]

/-! ### Part 2: Dyadic Wedge Envelope and Uniform Bi-Lipschitz Regularity -/

private lemma dyadicOscPieceVal_bounds {k n : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc (dyadicOscNode k (n + 1)) (dyadicOscNode k n)) :
    (1 - (1 / 2 : ℝ) ^ k) * u ≤ dyadicOscPieceVal k n u ∧ dyadicOscPieceVal k n u ≤ u := by
  have hq4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  have hq2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hd_low : 0 ≤ u - dyadicOscNode k (n + 1) := sub_nonneg.mpr hu.1
  have hd_high : u - dyadicOscNode k n ≤ 0 := sub_nonpos.mpr hu.2
  by_cases hn : Even n
  · have hsucc := dyadicOscPieceVal_succ_even (k := k) hn
    simp only [dyadicOscPieceVal, Nat.even_iff.mp hn, ↓reduceIte] at hsucc ⊢
    have hleft : dyadicOscNode k n + (1 + (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k n) =
        (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k (n + 1) +
          (1 + (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k (n + 1)) := by linarith
    exact ⟨by rw [hleft]; nlinarith, by nlinarith⟩
  · have hm : n % 2 ≠ 0 := fun h ↦ hn (Nat.even_iff.mpr h)
    have hsucc := dyadicOscPieceVal_succ_odd (k := k) hn
    simp only [dyadicOscPieceVal, hm, ↓reduceIte] at hsucc ⊢
    have hleft : (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k n +
          (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k n) =
        dyadicOscNode k (n + 1) +
          (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (u - dyadicOscNode k (n + 1)) := by linarith
    exact ⟨by nlinarith, by rw [hleft]; nlinarith⟩

/-- Dyadic wedge envelope inequality on `(2^{-k}, 2^{-(k-1)}]`:
`(1 - 2^{-k}) x + 4^{-k} ≤ dyadicOscPiecewiseFun x ≤ x` for every `k ≥ 1`. -/
theorem dyadicOscPiecewiseFun_envelope {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1))) :
    (1 - (1 / 2 : ℝ) ^ k) * x + (1 / 4 : ℝ) ^ k ≤ dyadicOscPiecewiseFun x ∧
      dyadicOscPiecewiseFun x ≤ x := by
  set u : ℝ := x - (1 / 2 : ℝ) ^ k
  have hu_pos : 0 < u := sub_pos.mpr hx.1
  have hu_le : u ≤ (1 / 2 : ℝ) ^ k := by linarith [half_pow_pred_eq hk, hx.2]
  have hu_mem : u ∈ Set.Ioc (dyadicOscNode k (dyadicNodeIdx k u hu_pos + 1))
      (dyadicOscNode k (dyadicNodeIdx k u hu_pos)) :=
    mem_Ioc_strictAntiIdx (tendsto_dyadicOscNode k) hu_pos (by simpa using hu_le)
  have hval := dyadicOscPiecewiseFun_eq_pieceVal_of_mem_Ioc hk hu_mem
  obtain ⟨hlow, hhigh⟩ := dyadicOscPieceVal_bounds ⟨hu_mem.1.le, hu_mem.2⟩
  have hux : x = (1 / 2 : ℝ) ^ k + u := by dsimp [u]; ring
  rw [hval, quarter_pow_eq_sq_half_pow k]
  refine ⟨?_, by linarith⟩
  calc (1 - (1 / 2 : ℝ) ^ k) * x + ((1 / 2 : ℝ) ^ k) ^ 2
      = (1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * u := by rw [hux]; ring
    _ ≤ (1 / 2 : ℝ) ^ k + dyadicOscPieceVal k (dyadicNodeIdx k u hu_pos) u := by linarith

private def HasSlopeBoundsOn (m M : ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≤ y →
    m * (y - x) ≤ dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ∧
      dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ≤ M * (y - x)

private lemma hasSlopeBoundsOn_Icc_trans {m M a b c : ℝ}
    (h1 : HasSlopeBoundsOn m M (Set.Icc a b)) (h2 : HasSlopeBoundsOn m M (Set.Icc b c)) :
    HasSlopeBoundsOn m M (Set.Icc a c) := by
  intro x y hx hy hxy
  by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · by_cases hbx : b ≤ x
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy
    · push Not at hyb hbx
      obtain ⟨hl1, hu1⟩ := h1 ⟨hx.1, hbx.le⟩ ⟨hx.1.trans hbx.le, le_rfl⟩ hbx.le
      obtain ⟨hl2, hu2⟩ := h2 ⟨le_rfl, hyb.le.trans hy.2⟩ ⟨hyb.le, hy.2⟩ hyb.le
      exact ⟨by linarith, by linarith⟩

private lemma hasSlopeBoundsOn_dyadic_subinterval {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    HasSlopeBoundsOn (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) (1 + (1 / 4 : ℝ) ^ k)
      (Set.Icc ((1 / 2 : ℝ) ^ k + dyadicOscNode k (n + 1))
        ((1 / 2 : ℝ) ^ k + dyadicOscNode k n)) := by
  intro x y hx hy hxy
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hq2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hq4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  have hm := mul_le_mul_of_nonneg_right
    (show 1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k ≤ 1 + (1 / 4 : ℝ) ^ k by linarith) hdiff
  by_cases hn : Even n
  · rw [dyadicOscPiecewiseFun_eq_even_subinterval hk hn hx,
      dyadicOscPiecewiseFun_eq_even_subinterval hk hn hy]
    exact ⟨by linarith, by linarith⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [dyadicOscPiecewiseFun_eq_odd_subinterval hk hodd hx,
      dyadicOscPiecewiseFun_eq_odd_subinterval hk hodd hy]
    exact ⟨by linarith, by linarith⟩

private lemma hasSlopeBoundsOn_dyadic_tail {k : ℕ} (hk : 1 ≤ k) :
    ∀ N : ℕ, HasSlopeBoundsOn (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) (1 + (1 / 4 : ℝ) ^ k)
      (Set.Icc ((1 / 2 : ℝ) ^ k + dyadicOscNode k N) ((1 / 2 : ℝ) ^ (k - 1)))
  | 0 => fun x y hx hy _ ↦ by
    have heq : (1 / 2 : ℝ) ^ k + dyadicOscNode k 0 = (1 / 2 : ℝ) ^ (k - 1) := by
      rw [dyadicOscNode_zero, ← half_pow_pred_eq hk]
    rw [le_antisymm hx.2 (heq ▸ hx.1), le_antisymm hy.2 (heq ▸ hy.1)]; simp
  | N + 1 =>
    hasSlopeBoundsOn_Icc_trans (hasSlopeBoundsOn_dyadic_subinterval hk N)
      (hasSlopeBoundsOn_dyadic_tail hk N)

/-- Sharp piecewise slope bounds on `[2^{-k}, 2^{-(k-1)}]` (`k ≥ 1`): every secant slope lies in
`[1 - 2^{-k} - 4^{-k}, 1 + 4^{-k}]`. -/
theorem dyadicOscPiecewiseFun_sub_bounds_on_dyadic {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : x ∈ Set.Icc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1)))
    (hy : y ∈ Set.Icc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1))) (hxy : x ≤ y) :
    (1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * (y - x) ≤
        dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ∧
      dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ≤ (1 + (1 / 4 : ℝ) ^ k) * (y - x) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨hlow, hhigh⟩ := dyadicOscPiecewiseFun_envelope hk ⟨hlt, hy.2⟩
      rw [dyadicOscPiecewiseFun_dyadic k]; rw [quarter_pow_eq_sq_half_pow k] at hlow
      have hq4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hdiff : 0 ≤ y - (1 / 2 : ℝ) ^ k := sub_nonneg.mpr hlt.le
      exact ⟨(mul_le_mul_of_nonneg_right
          (show 1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k ≤ 1 - (1 / 2 : ℝ) ^ k by linarith)
          hdiff).trans (by nlinarith),
        le_trans (by linarith) (mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 1 + (1 / 4 : ℝ) ^ k by linarith) hdiff)⟩
  · obtain ⟨N, hN⟩ := exists_succ_lt_of_tendsto_zero (tendsto_dyadicOscNode k) (sub_pos.mpr hx_gt)
    exact hasSlopeBoundsOn_dyadic_tail hk (N + 1)
      ⟨by linarith, hx.2⟩ ⟨(by linarith : _ ≤ x).trans hxy, hy.2⟩ hxy

private lemma hasBiLipBoundsOn_dyadic_Icc {k : ℕ} (hk : 1 ≤ k) :
    HasSlopeBoundsOn (1 / 4) (5 / 4) (Set.Icc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1))) := by
  intro x y hx hy hxy
  obtain ⟨hl, hu⟩ := dyadicOscPiecewiseFun_sub_bounds_on_dyadic hk hx hy hxy
  have h2 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (pow_one _)
  have h4 : (1 / 4 : ℝ) ^ k ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (pow_one _)
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hd).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd)⟩

private lemma hasBiLipBoundsOn_Icc_dyadic_one :
    ∀ K : ℕ, HasSlopeBoundsOn (1 / 4) (5 / 4) (Set.Icc ((1 / 2 : ℝ) ^ K) 1)
  | 0 => fun x y hx hy _ ↦ by
    rw [le_antisymm hx.2 (by simpa using hx.1), le_antisymm hy.2 (by simpa using hy.1)]; simp
  | K + 1 =>
    hasSlopeBoundsOn_Icc_trans (by simpa using hasBiLipBoundsOn_dyadic_Icc (Nat.succ_pos K))
      (hasBiLipBoundsOn_Icc_dyadic_one K)

private lemma hasBiLipBoundsOn_Ici_zero : HasSlopeBoundsOn (1 / 4) (5 / 4) (Set.Ici 0) := by
  have h01 : HasSlopeBoundsOn (1 / 4) (5 / 4) (Set.Icc 0 1) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rcases eq_or_lt_of_le hxy with rfl | hy_pos
      · simp
      · obtain ⟨hl, hu⟩ := dyadicOscPiecewiseFun_envelope (dyadicIdx_pos hy_pos)
          (mem_Ioc_dyadicIdx hy_pos hy.2)
        have h2 : (1 / 2 : ℝ) ^ dyadicIdx y hy_pos ≤ 1 / 2 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (dyadicIdx_pos hy_pos)).trans_eq
            (pow_one _)
        have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ dyadicIdx y hy_pos := by positivity
        rw [dyadicOscPiecewiseFun_zero, sub_zero, sub_zero]
        exact ⟨by nlinarith, by linarith⟩
    · obtain ⟨K, hK⟩ := exists_succ_lt_of_tendsto_zero tendsto_pow_half hx_pos
      exact hasBiLipBoundsOn_Icc_dyadic_one (K + 1) ⟨hK.le, hx.2⟩ ⟨hK.le.trans hxy, hy.2⟩ hxy
  intro x y hx hy hxy
  have h1max : HasSlopeBoundsOn (1 / 4) (5 / 4) (Set.Icc 1 (max 1 y)) := fun a b ha hb hab ↦ by
    rw [dyadicOscPiecewiseFun_of_one_le ha.1, dyadicOscPiecewiseFun_of_one_le hb.1]
    exact ⟨by linarith, by linarith⟩
  exact hasSlopeBoundsOn_Icc_trans h01 h1max
    ⟨hx, hxy.trans (le_max_right 1 y)⟩ ⟨hy, le_max_right 1 y⟩ hxy

/-- Global uniform bi-Lipschitz monotonicity of `dyadicOscPiecewiseFun`: for all `x ≤ y` in `ℝ`,
`(1 / 4) * (y - x) ≤ dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ≤ (5 / 4) * (y - x)`. -/
theorem dyadicOscPiecewiseFun_sub_bounds {x y : ℝ} (hxy : x ≤ y) :
    (1 / 4 : ℝ) * (y - x) ≤ dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ∧
      dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun x ≤ (5 / 4 : ℝ) * (y - x) := by
  have hneg : ∀ {a b : ℝ}, a ≤ b → b ≤ 0 →
      (1 / 4 : ℝ) * (b - a) ≤ dyadicOscPiecewiseFun b - dyadicOscPiecewiseFun a ∧
        dyadicOscPiecewiseFun b - dyadicOscPiecewiseFun a ≤ (5 / 4 : ℝ) * (b - a) := by
    intro a b hab hb0
    obtain ⟨hl, hu⟩ := hasBiLipBoundsOn_Ici_zero (show (0 : ℝ) ≤ -b by linarith)
      (show (0 : ℝ) ≤ -a by linarith) (neg_le_neg hab)
    rw [dyadicOscPiecewiseFun_neg, dyadicOscPiecewiseFun_neg] at hl hu
    exact ⟨by linarith, by linarith⟩
  by_cases hy0 : y ≤ 0
  · exact hneg hxy hy0
  · by_cases hx0 : 0 ≤ x
    · exact hasBiLipBoundsOn_Ici_zero hx0 (hx0.trans hxy) hxy
    · push Not at hy0 hx0
      obtain ⟨hl1, hu1⟩ := hneg hx0.le le_rfl
      obtain ⟨hl2, hu2⟩ := hasBiLipBoundsOn_Ici_zero le_rfl hy0.le hy0.le
      exact ⟨by linarith, by linarith⟩

private lemma dyadicOscPiecewiseFun_abs_sub_bounds (x y : ℝ) :
    (1 / 4 : ℝ) * |x - y| ≤ |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun y| ∧
      |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun y| ≤ (5 / 4 : ℝ) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y x (le_of_not_ge hxy)
  obtain ⟨hl, hu⟩ := dyadicOscPiecewiseFun_sub_bounds hxy
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_sub_comm (dyadicOscPiecewiseFun x), abs_of_nonneg (by linarith)]
  exact ⟨hl, hu⟩

/-- Lower bi-Lipschitz distance bound `(1 / 4) * |x - y| ≤ |H(x) - H(y)|` on all of `ℝ`. -/
theorem quarter_mul_abs_sub_le_dyadicOscPiecewiseFun (x y : ℝ) :
    (1 / 4 : ℝ) * |x - y| ≤ |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun y| :=
  (dyadicOscPiecewiseFun_abs_sub_bounds x y).1

/-- `dyadicOscPiecewiseFun` is globally `(5 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_dyadicOscPiecewiseFun :
    LipschitzWith (5 / 4 : ℝ≥0) dyadicOscPiecewiseFun :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa [Real.dist_eq] using (dyadicOscPiecewiseFun_abs_sub_bounds x y).2

/-- `dyadicOscPiecewiseFun` is continuous on `ℝ`. -/
theorem continuous_dyadicOscPiecewiseFun : Continuous dyadicOscPiecewiseFun :=
  lipschitzWith_dyadicOscPiecewiseFun.continuous

/-- `dyadicOscPiecewiseFun` is locally Lipschitz at every point `x : ℝ`. -/
theorem locallyLipschitzAt_dyadicOscPiecewiseFun (x : ℝ) :
    VariationalAnalysis.LocallyLipschitzAt dyadicOscPiecewiseFun x :=
  lipschitzWith_dyadicOscPiecewiseFun.locallyLipschitzAt x

/-- `dyadicOscPiecewiseFun` is locally Lipschitz at `0`. -/
theorem locallyLipschitzAt_dyadicOscPiecewiseFun_zero :
    VariationalAnalysis.LocallyLipschitzAt dyadicOscPiecewiseFun 0 :=
  locallyLipschitzAt_dyadicOscPiecewiseFun 0

/-- `dyadicOscPiecewiseFun` is directionally bounded around `0`. -/
theorem isDirectionallyBoundedAround_dyadicOscPiecewiseFun_zero :
    IsDirectionallyBoundedAround dyadicOscPiecewiseFun 0 :=
  isDirectionallyBoundedAround_of_locallyLipschitzAt locallyLipschitzAt_dyadicOscPiecewiseFun_zero

/-- `dyadicOscPiecewiseFun` is strictly increasing on `ℝ`. -/
theorem strictMono_dyadicOscPiecewiseFun : StrictMono dyadicOscPiecewiseFun :=
  fun _ _ hxy ↦ by linarith [(dyadicOscPiecewiseFun_sub_bounds hxy.le).1]

/-- `dyadicOscPiecewiseFun` is a bijection from `ℝ` onto `ℝ`. -/
theorem bijective_dyadicOscPiecewiseFun : Function.Bijective dyadicOscPiecewiseFun := by
  refine ⟨strictMono_dyadicOscPiecewiseFun.injective, fun y ↦ ?_⟩
  have hab : min (-1) y ≤ max 1 y :=
    (min_le_left (-1) y).trans ((by norm_num : (-1 : ℝ) ≤ 1).trans (le_max_left 1 y))
  have hy : y ∈ Set.Icc (dyadicOscPiecewiseFun (min (-1) y))
      (dyadicOscPiecewiseFun (max 1 y)) := by
    rw [dyadicOscPiecewiseFun_of_le_neg_one (min_le_left _ _),
      dyadicOscPiecewiseFun_of_one_le (le_max_left _ _)]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  exact (intermediate_value_Icc hab continuous_dyadicOscPiecewiseFun.continuousOn hy).imp
    fun _ h ↦ h.2

/-- `dyadicOscPiecewiseFun` is metrically regular at every point `xBar : ℝ` (with modulus `4`). -/
theorem isMetricallyRegularAt_dyadicOscPiecewiseFun (xBar : ℝ) :
    VariationalAnalysis.IsMetricallyRegularAt dyadicOscPiecewiseFun xBar := by
  rw [VariationalAnalysis.isMetricallyRegularAt_iff]
  refine ⟨4, by norm_num, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := bijective_dyadicOscPiecewiseFun.2 y
  exact ⟨z, rfl, by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [quarter_mul_abs_sub_le_dyadicOscPiecewiseFun z x]⟩

/-- `dyadicOscPiecewiseFun` is metrically regular at `0`. -/
theorem isMetricallyRegularAt_dyadicOscPiecewiseFun_zero :
    VariationalAnalysis.IsMetricallyRegularAt dyadicOscPiecewiseFun 0 :=
  isMetricallyRegularAt_dyadicOscPiecewiseFun 0

/-- Triviality of the limiting coderivative kernel of `dyadicOscPiecewiseFun` at `(0, 0)`. -/
theorem ker_coderivative_dyadicOscPiecewiseFun_zero {z : ℝ}
    (hz : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun x ↦ {dyadicOscPiecewiseFun x}) 0 0 z) : z = 0 := by
  have hcrit := (isMetricallyRegularAt_iff_ker_coderivative_eq_zero
    continuous_dyadicOscPiecewiseFun 0).mp isMetricallyRegularAt_dyadicOscPiecewiseFun_zero
  rw [dyadicOscPiecewiseFun_zero] at hcrit; exact hcrit z hz

/-- Global generalized-Newton regularity estimate for `dyadicOscPiecewiseFun`: whenever
`-H(x) ∈ D H(x)(d)`, there exists `w ∈ D̃ H(x)(z)` with `(1 / 4) * |d - z| ≤ |w + H(x)|`. -/
theorem exists_mem_restrGraphicalDeriv_sub_le_dyadicOscPiecewiseFun {x z d : ℝ}
    (hd : -dyadicOscPiecewiseFun x ∈ VariationalAnalysis.graphicalDeriv
      (fun u ↦ {dyadicOscPiecewiseFun u}) x (dyadicOscPiecewiseFun x) d) :
    ∃ w ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x (dyadicOscPiecewiseFun x) z,
      (1 / 4 : ℝ) * |d - z| ≤ |w + dyadicOscPiecewiseFun x| := by
  rw [← restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
    (locallyLipschitzAt_dyadicOscPiecewiseFun x) d, mem_restrGraphicalDeriv_iff_secant] at hd
  rcases hd with ⟨tSeq, ySeq, htPos, htLim, hyEq, hSecD⟩
  let qSeq : ℕ → ℝ := fun m ↦
    (tSeq m)⁻¹ * (dyadicOscPiecewiseFun (x + tSeq m * z) - dyadicOscPiecewiseFun x)
  have hqMem : ∀ m, qSeq m ∈ Set.Icc (-((5 / 4 : ℝ) * |z|)) ((5 / 4 : ℝ) * |z|) := fun m ↦ by
    have hlip := (dyadicOscPiecewiseFun_abs_sub_bounds (x + tSeq m * z) x).2
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (htPos m)] at hlip
    refine abs_le.mp ?_
    dsimp only [qSeq]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (htPos m)), inv_mul_le_iff₀ (htPos m)]
    linarith
  obtain ⟨w, _, φ, hφ, hwLim⟩ := isCompact_Icc.tendsto_subseq hqMem
  refine ⟨w, mem_restrGraphicalDeriv_iff_secant.mpr ⟨tSeq ∘ φ,
    fun m ↦ dyadicOscPiecewiseFun (x + tSeq (φ m) • z), fun m ↦ htPos (φ m),
    htLim.comp hφ.tendsto_atTop, fun _ ↦ rfl,
    hwLim.congr fun m ↦ by simp [qSeq, smul_eq_mul]⟩, ?_⟩
  have hdLim : Tendsto (fun m ↦ (tSeq (φ m))⁻¹ *
      (dyadicOscPiecewiseFun (x + tSeq (φ m) * d) - dyadicOscPiecewiseFun x))
      atTop (𝓝 (-dyadicOscPiecewiseFun x)) :=
    (hSecD.comp hφ.tendsto_atTop).congr fun m ↦ by
      simp [mem_singleton_iff.mp (hyEq (φ m)), smul_eq_mul]
  have hstep : ∀ m, (1 / 4 : ℝ) * |d - z| ≤
      |(tSeq (φ m))⁻¹ * (dyadicOscPiecewiseFun (x + tSeq (φ m) * d) - dyadicOscPiecewiseFun x) -
        qSeq (φ m)| := fun m ↦ by
    have htm : 0 < tSeq (φ m) := htPos (φ m)
    have hbilip := quarter_mul_abs_sub_le_dyadicOscPiecewiseFun
      (x + tSeq (φ m) * d) (x + tSeq (φ m) * z)
    rw [show (x + tSeq (φ m) * d) - (x + tSeq (φ m) * z) = tSeq (φ m) * (d - z) by ring,
      abs_mul, abs_of_pos htm] at hbilip
    dsimp only [qSeq]
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr htm),
      le_inv_mul_iff₀ htm]
    linarith
  have hlim_le := ge_of_tendsto (hdLim.sub hwLim).abs (Eventually.of_forall hstep)
  rwa [show |(-dyadicOscPiecewiseFun x) - w| = |w + dyadicOscPiecewiseFun x| by
    rw [← abs_neg]; ring_nf] at hlim_le

/-! ### Part 3: Graphical Derivative Bounds and Quadratic Newton Approximation -/

/-- Sharp interval bounds on the graphical derivative of `dyadicOscPiecewiseFun` at
`x ∈ (2^{-k}, 2^{-(k-1)}]` (`k ≥ 1`) in direction `0 - x`: every `v ∈ D H(x)(0 - x)` satisfies
`-(1 + 4^{-k}) * x ≤ v ≤ -(1 - 2^{-k} - 4^{-k}) * x`. -/
theorem graphicalDeriv_dyadicOscPiecewiseFun_neg_self_bounds {k : ℕ} (hk : 1 ≤ k) {x v : ℝ}
    (hx : x ∈ Set.Ioc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1)))
    (hv : v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x
      (dyadicOscPiecewiseFun x) (0 - x)) :
    -(1 + (1 / 4 : ℝ) ^ k) * x ≤ v ∧ v ≤ -(1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x := by
  rw [← restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
      (locallyLipschitzAt_dyadicOscPiecewiseFun x) (0 - x),
    mem_restrGraphicalDeriv_iff_secant] at hv
  rcases hv with ⟨tSeq, ySeq, htPos, htLim, hyEq, hSec⟩
  have hx_pos : 0 < x := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k).trans hx.1
  have hxm_lim : Tendsto (fun m ↦ x + tSeq m * (0 - x)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (htLim.mul_const (0 - x))
  have hsec_bounds : ∀ᶠ m in atTop,
      -(1 + (1 / 4 : ℝ) ^ k) * x ≤ (tSeq m)⁻¹ • (ySeq m - dyadicOscPiecewiseFun x) ∧
        (tSeq m)⁻¹ • (ySeq m - dyadicOscPiecewiseFun x) ≤
          -(1 - (1 / 2 : ℝ) ^ k - (1 / 4 : ℝ) ^ k) * x := by
    filter_upwards [hxm_lim.eventually (Ioi_mem_nhds hx.1)] with m hm
    have htm : 0 < tSeq m := htPos m
    have hxm_le : x + tSeq m * (0 - x) ≤ x := by nlinarith
    obtain ⟨hl, hu⟩ := dyadicOscPiecewiseFun_sub_bounds_on_dyadic hk
      ⟨hm.le, hxm_le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hxm_le
    rw [show x - (x + tSeq m * (0 - x)) = tSeq m * x by ring] at hl hu
    have hyHm : ySeq m = dyadicOscPiecewiseFun (x + tSeq m * (0 - x)) := by
      simpa [smul_eq_mul] using mem_singleton_iff.mp (hyEq m)
    rw [hyHm, smul_eq_mul, le_inv_mul_iff₀ htm, inv_mul_le_iff₀ htm]
    exact ⟨by linarith, by linarith⟩
  exact ⟨ge_of_tendsto hSec (hsec_bounds.mono fun _ h ↦ h.1),
    le_of_tendsto hSec (hsec_bounds.mono fun _ h ↦ h.2)⟩

/-- Dyadic Newton-approximation estimate on `(2^{-k}, 2^{-(k-1)}]` (`k ≥ 1`): for every
`v ∈ D H(x)(0 - x)`, `|H(x) - H(0) + v| ≤ 2^{-k} |x| + 2 · 4^{-k}`. -/
theorem abs_dyadicOscPiecewiseFun_newton_approx_le_dyadic {k : ℕ} (hk : 1 ≤ k) {x v : ℝ}
    (hx : x ∈ Set.Ioc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1)))
    (hv : v ∈ VariationalAnalysis.graphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x
      (dyadicOscPiecewiseFun x) (0 - x)) :
    |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun 0 + v| ≤
      (1 / 2 : ℝ) ^ k * |x| + 2 * (1 / 4 : ℝ) ^ k := by
  obtain ⟨hH_low, hH_high⟩ := dyadicOscPiecewiseFun_envelope hk hx
  obtain ⟨hv_low, hv_high⟩ := graphicalDeriv_dyadicOscPiecewiseFun_neg_self_bounds hk hx hv
  have hx_pos : 0 < x := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k).trans hx.1
  have hx_le_one : x ≤ 1 := hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hq4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  rw [dyadicOscPiecewiseFun_zero, sub_zero, abs_of_pos hx_pos, abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma neg_mem_restrGraphicalDeriv_neg_self {x v : ℝ}
    (hv : v ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x
      (dyadicOscPiecewiseFun x) (0 - x)) :
    -v ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) (-x)
      (dyadicOscPiecewiseFun (-x)) (0 - (-x)) := by
  rw [mem_restrGraphicalDeriv_iff_secant] at hv ⊢
  rcases hv with ⟨tSeq, ySeq, htPos, htLim, hyEq, hSec⟩
  refine ⟨tSeq, fun m ↦ -ySeq m, htPos, htLim, fun m ↦ ?_, ?_⟩
  · rw [mem_singleton_iff]; dsimp only
    rw [mem_singleton_iff.mp (hyEq m), ← dyadicOscPiecewiseFun_neg]
    congr 1; simp [smul_eq_mul]; ring
  · refine hSec.neg.congr fun m ↦ ?_
    rw [dyadicOscPiecewiseFun_neg]; simp [smul_eq_mul]; ring

/-- Uniform quadratic Newton-approximation bound on `[-1, 1]`: for every `x ∈ [-1, 1]` and every
`v ∈ D̃ H(x)(0 - x)`, `|H(x) - H(0) + v| ≤ 4 * x ^ 2`. -/
theorem abs_dyadicOscPiecewiseFun_newton_approx_le_sq {x v : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hv : v ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x
      (dyadicOscPiecewiseFun x) (0 - x)) :
    |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun 0 + v| ≤ 4 * x ^ 2 := by
  have hpos_case : ∀ {y w : ℝ}, 0 < y → y ≤ 1 →
      w ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) y
        (dyadicOscPiecewiseFun y) (0 - y) →
      |dyadicOscPiecewiseFun y - dyadicOscPiecewiseFun 0 + w| ≤ 4 * y ^ 2 := by
    intro y w hy_pos hy_le hw
    set k : ℕ := dyadicIdx y hy_pos
    have hy_mem := mem_Ioc_dyadicIdx hy_pos hy_le
    rw [restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
      (locallyLipschitzAt_dyadicOscPiecewiseFun y) (0 - y)] at hw
    have hdy := abs_dyadicOscPiecewiseFun_newton_approx_le_dyadic (dyadicIdx_pos hy_pos) hy_mem hw
    rw [abs_of_pos hy_pos, quarter_pow_eq_sq_half_pow k] at hdy
    have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy_mem.1.le 2
    exact hdy.trans (by nlinarith [hy_mem.1])
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hb := hpos_case (neg_pos.mpr hx_neg) (by linarith [hx.1])
      (neg_mem_restrGraphicalDeriv_neg_self hv)
    rw [dyadicOscPiecewiseFun_neg] at hb
    rw [dyadicOscPiecewiseFun_zero, sub_zero] at hb ⊢
    have heq : |-dyadicOscPiecewiseFun x + -v| = |dyadicOscPiecewiseFun x + v| := by
      rw [← abs_neg]; ring_nf
    simpa [heq] using hb
  · rw [sub_self, mem_restrGraphicalDeriv_iff_secant] at hv
    rcases hv with ⟨tSeq, ySeq, _, _, hyEq, hSec⟩
    have hv0 : v = 0 := tendsto_nhds_unique hSec
      (tendsto_const_nhds.congr fun m ↦ by simp [mem_singleton_iff.mp (hyEq m)])
    simp [hv0]
  · exact hpos_case hx_pos hx.2 hv

/-- Little-`o(|x|)` Newton-approximation property at the origin: for every `ε > 0`, eventually for
`x` near `0` and all `v ∈ D̃ H(x)(0 - x)`, `|H(x) - H(0) + v| ≤ ε * |x|`. -/
theorem eventually_abs_dyadicOscPiecewiseFun_newton_approx_le :
    ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ℝ),
      ∀ v ∈ restrGraphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u}) x
        (dyadicOscPiecewiseFun x) (0 - x),
        |dyadicOscPiecewiseFun x - dyadicOscPiecewiseFun 0 + v| ≤ ε * |x| := by
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (by positivity : 0 < ε / 4))]
    with x hx v hv
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hx1 : |x| ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hxε : |x| ≤ ε / 4 := (hx.trans_le (min_le_right _ _)).le
  have hsq := abs_dyadicOscPiecewiseFun_newton_approx_le_sq (abs_le.mp hx1) hv
  rw [show x ^ 2 = |x| * |x| by rw [← sq_abs, sq]] at hsq
  exact hsq.trans (by nlinarith [abs_nonneg x])

/-! ### Part 4: Exact Graphical Derivative at Dyadic Nodes and Non-Semismoothness -/

private lemma dyadicOscPiecewiseFun_add_even_node {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k + dyadicOscNode k (2 * m)) =
      (1 / 2 : ℝ) ^ k + dyadicOscNode k (2 * m) := by
  rw [dyadicOscPiecewiseFun_eq_even_subinterval hk (even_two_mul m)
    ⟨add_le_add_right (dyadicOscNode_strictAnti k (Nat.lt_succ_self _)).le _, le_rfl⟩]; ring

private lemma dyadicOscPiecewiseFun_add_odd_node {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k + dyadicOscNode k (2 * m + 1)) =
      (1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k) * dyadicOscNode k (2 * m + 1) := by
  rw [dyadicOscPiecewiseFun_eq_odd_subinterval hk ⟨m, rfl⟩
    ⟨add_le_add_right (dyadicOscNode_strictAnti k (Nat.lt_succ_self _)).le _, le_rfl⟩]; ring

/-- Exact contingent graphical derivative of `dyadicOscPiecewiseFun` at every dyadic node
`x_k = (1 / 2) ^ k` (`k ≥ 1`) in direction `1`: `D H(2^{-k})(1) = [1 - 2^{-k}, 1]`. -/
theorem graphicalDeriv_dyadicOscPiecewiseFun_dyadic {k : ℕ} (hk : 1 ≤ k) :
    VariationalAnalysis.graphicalDeriv (fun u ↦ {dyadicOscPiecewiseFun u})
      ((1 / 2 : ℝ) ^ k) (dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k)) 1 =
      Set.Icc (1 - (1 / 2 : ℝ) ^ k) 1 := by
  rw [← restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
    (locallyLipschitzAt_dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k)) 1]
  set xk : ℝ := (1 / 2 : ℝ) ^ k
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rw [mem_restrGraphicalDeriv_iff_secant] at hw
    rcases hw with ⟨tSeq, ySeq, htPos, htLim, hyEq, hSec⟩
    have hsec_mem : ∀ᶠ m in atTop,
        1 - xk ≤ (tSeq m)⁻¹ • (ySeq m - dyadicOscPiecewiseFun xk) ∧
          (tSeq m)⁻¹ • (ySeq m - dyadicOscPiecewiseFun xk) ≤ 1 := by
      filter_upwards [htLim.eventually (Iio_mem_nhds (by positivity : 0 < xk))] with m hm
      have htm : 0 < tSeq m := htPos m
      have hmem : xk + tSeq m ∈ Set.Ioc ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ (k - 1)) :=
        ⟨by dsimp [xk]; linarith, by rw [half_pow_pred_eq hk]; dsimp [xk]; linarith⟩
      obtain ⟨hl, hu⟩ := dyadicOscPiecewiseFun_envelope hk hmem
      rw [quarter_pow_eq_sq_half_pow k] at hl
      have hyHm : ySeq m = dyadicOscPiecewiseFun (xk + tSeq m) := by
        simpa [smul_eq_mul] using mem_singleton_iff.mp (hyEq m)
      rw [hyHm, dyadicOscPiecewiseFun_dyadic k, smul_eq_mul, le_inv_mul_iff₀ htm,
        inv_mul_le_iff₀ htm]
      dsimp [xk] at hl hu ⊢; exact ⟨by nlinarith, by linarith⟩
    exact ⟨ge_of_tendsto hSec (hsec_mem.mono fun _ h ↦ h.1),
      le_of_tendsto hSec (hsec_mem.mono fun _ h ↦ h.2)⟩
  · let g : ℝ → ℝ := fun t ↦ t⁻¹ * (dyadicOscPiecewiseFun (xk + t) - xk)
    have hex : ∀ m : ℕ, ∃ t ∈ Set.Icc (dyadicOscNode k (2 * m + 1)) (dyadicOscNode k (2 * m)),
        g t = w := fun m ↦ by
      set a := dyadicOscNode k (2 * m + 1); set b := dyadicOscNode k (2 * m)
      have ha_pos : 0 < a := dyadicOscNode_pos k (2 * m + 1)
      have hab : a ≤ b := (dyadicOscNode_strictAnti k (Nat.lt_succ_self (2 * m))).le
      have hg_cont : ContinuousOn g (Set.Icc a b) :=
        ((continuousOn_id' (Set.Icc a b)).inv₀ fun t ht ↦ (ha_pos.trans_le ht.1).ne').mul
          ((continuous_dyadicOscPiecewiseFun.comp
            (continuous_const.add continuous_id)).sub continuous_const).continuousOn
      have hga : g a = 1 - xk := by
        dsimp only [g, a, xk]
        rw [dyadicOscPiecewiseFun_add_odd_node hk m, add_sub_cancel_left,
          mul_comm (1 - (1 / 2 : ℝ) ^ k), inv_mul_cancel_left₀ ha_pos.ne']
      have hgb : g b = 1 := by
        dsimp only [g, b, xk]
        rw [dyadicOscPiecewiseFun_add_even_node hk m, add_sub_cancel_left,
          inv_mul_cancel₀ (dyadicOscNode_pos k (2 * m)).ne']
      exact intermediate_value_Icc hab hg_cont (by rw [hga, hgb]; exact hw)
    choose tSeq htMem hgt using hex
    have htPos : ∀ m, 0 < tSeq m :=
      fun m ↦ (dyadicOscNode_pos k (2 * m + 1)).trans_le (htMem m).1
    have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun n ↦ ⟨n, by omega⟩
    rw [mem_restrGraphicalDeriv_iff_secant]
    refine ⟨tSeq, fun m ↦ dyadicOscPiecewiseFun (xk + tSeq m • (1 : ℝ)), htPos,
      squeeze_zero (fun m ↦ (htPos m).le) (fun m ↦ (htMem m).2)
        ((tendsto_dyadicOscNode k).comp h2m),
      fun _ ↦ rfl, tendsto_const_nhds.congr fun m ↦ ?_⟩
    rw [← hgt m, dyadicOscPiecewiseFun_dyadic k]; simp [g, xk, smul_eq_mul]

/-- `dyadicOscPiecewiseFun` is not right directionally differentiable at any dyadic node
`x_k = (1 / 2) ^ k` (`k ≥ 1`). -/
theorem not_exists_hasRightDirDerivAt_dyadicOscPiecewiseFun_dyadic {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ D, Optimization.HasRightDirDerivAt dyadicOscPiecewiseFun D ((1 / 2 : ℝ) ^ k) := by
  rintro ⟨D, hD⟩
  have h1 := restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt hD 1
  rw [restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
      (locallyLipschitzAt_dyadicOscPiecewiseFun ((1 / 2 : ℝ) ^ k)) 1,
    graphicalDeriv_dyadicOscPiecewiseFun_dyadic hk] at h1
  have hq_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hmem1 : (1 : ℝ) = D 1 := mem_singleton_iff.mp (h1 ▸ ⟨by linarith, le_rfl⟩)
  have hmem2 : 1 - (1 / 2 : ℝ) ^ k = D 1 := mem_singleton_iff.mp (h1 ▸ ⟨le_rfl, by linarith⟩)
  linarith

/-- `dyadicOscPiecewiseFun` is not right directionally differentiable on any neighborhood of `0`
(and hence fails semismoothness around `0` in the Facchinei–Pang sense). -/
theorem not_eventually_hasRightDirDerivAt_dyadicOscPiecewiseFun_zero :
    ¬ (∀ᶠ x in 𝓝 (0 : ℝ), ∃ D, Optimization.HasRightDirDerivAt dyadicOscPiecewiseFun D x) := by
  intro hev
  obtain ⟨m, hm⟩ := ((tendsto_pow_half.comp (tendsto_add_atTop_nat 1)).eventually hev).exists
  exact not_exists_hasRightDirDerivAt_dyadicOscPiecewiseFun_dyadic (Nat.succ_pos m) hm

end Papers.arxiv_1009_0410
