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

public import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz

import Papers.arxiv_1010_5337.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unimodal Power Series Quotients (Section 4)

This module formalizes Theorem 4.6 (Section 4 unimodal power series quotient theorem) of
Baricz–Vesti–Vuorinen (`arXiv:1010.5337`), together with an intended-domain interior-peak witness
and two explicit counterexamples documenting the sharp hypotheses of the repaired theorem.

## Main declarations

- `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_exists_peak`: if $f(x) = \sum a_n x^n$
  and $g(x) = \sum b_n x^n$ converge on $(-r, r)$ with $r > 0$, $b_n > 0$ for all $n$, and
  $n \mapsto a_n / b_n$ is unimodal (increasing up to some $n_0$ and decreasing from $n_0$
  onward), then there exists $x_0 \in [0, r]$ such that $f / g$ is increasing on $(0, x_0)$ and
  decreasing on $(x_0, r)$.
- `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_interior_peak_witness`: explicit power
  series with exact radius of convergence $1$, positive denominator coefficients, unimodal ratio
  peaking at $n_0 = 1$, and a genuine interior peak $x_0 = 3/4 \in (0, 1)$.
- `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_neg_b_counterexample`: counterexample
  showing that dropping $b_n > 0$ (even while keeping $b_n \neq 0$ and $g(x) > 0$ on $(0, 1)$)
  can produce a strict valley and destroy unimodality for every $x_0 \in [0, 1]$.
- `Papers.arxiv_1010_5337.unimodal_powerSeries_quot_open_endpoint_counterexample`: counterexample
  showing that even when $a_n > 0$, $b_n > 0$, and $a_n / b_n$ is strictly unimodal at $n_0 = 1$,
  the quotient $f / g$ can be strictly increasing on the entire interval $(0, 1)$, so the peak
  $x_0$ must be allowed in $[0, r]$ rather than strictly in $(0, r)$.

## Source correspondence

- `main.tex` (`arXiv:1010.5337`), Section 4:
  - Theorem 4.6 (L845–854): `unimodal_powerSeries_quot_exists_peak`,
    `unimodal_powerSeries_quot_interior_peak_witness`,
    `unimodal_powerSeries_quot_neg_b_counterexample`,
    `unimodal_powerSeries_quot_open_endpoint_counterexample`.

## Formalization notes

- In `main.tex` (L845–854), Theorem 4.6 omits the positivity
  hypothesis $b_n > 0$ (cf. `unimodal_powerSeries_quot_neg_b_counterexample`) and states
  $x_0 \in (0, r)$ instead of $x_0 \in [0, r]$
  (cf. `unimodal_powerSeries_quot_open_endpoint_counterexample`), in addition to typographical
  omissions in the ratio notation (`a_k b_k` for `a_k / b_k`) and peak index range.
-/

public section

namespace Papers.arxiv_1010_5337

open Filter Topology

/-! ### Order-Theoretic Peak Extraction -/

/-- If a real function on `(0, r)` has no strict valley `q v < q u` and `q v < q w` for
`0 < u < v < w < r`, then there exists `x₀ ∈ [0, r]` such that `q` is monotone on `(0, x₀)` and
antitone on `(x₀, r)`. -/
private lemma exists_peak_of_no_strict_valley {q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hnov : ∀ u ∈ Set.Ioo 0 r, ∀ v ∈ Set.Ioo 0 r, ∀ w ∈ Set.Ioo 0 r,
      u < v → v < w → ¬ (q v < q u ∧ q v < q w)) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) r, MonotoneOn q (Set.Ioo 0 x₀) ∧ AntitoneOn q (Set.Ioo x₀ r) := by
  let D : Set ℝ := {y ∈ Set.Ioo 0 r | ∃ x ∈ Set.Ioo 0 y, q y < q x}
  by_cases hD : D.Nonempty
  · have hbdd : BddBelow D := ⟨0, fun z hz ↦ le_of_lt hz.1.1⟩
    have hinf_le : sInf D ≤ r := by
      rcases hD with ⟨y, hy⟩
      exact (csInf_le hbdd hy).trans (le_of_lt hy.1.2)
    refine ⟨sInf D, ⟨le_csInf hD (fun y hy ↦ le_of_lt hy.1.1), hinf_le⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · by_contra hgt
        push Not at hgt
        have hle := csInf_le hbdd ⟨⟨hy.1, lt_of_lt_of_le hy.2 hinf_le⟩, ⟨x, ⟨hx.1, hlt⟩, hgt⟩⟩
        linarith [hy.2]
    · intro y hy z hz hyz
      rcases eq_or_lt_of_le hyz with rfl | hlt
      · exact le_rfl
      · obtain ⟨w, ⟨⟨hw0, hwr⟩, ⟨u, ⟨hu0, huw⟩, hwu⟩⟩, hwy⟩ := exists_lt_of_csInf_lt hD hy.1
        have hu_mem : u ∈ Set.Ioo 0 r := ⟨hu0, lt_trans huw hwr⟩
        have hy_mem : y ∈ Set.Ioo 0 r := ⟨lt_trans hw0 hwy, hy.2⟩
        have hz_mem : z ∈ Set.Ioo 0 r := ⟨lt_trans hy_mem.1 hlt, hz.2⟩
        have hyw : q y ≤ q w := by
          by_contra h; push Not at h
          exact hnov u hu_mem w ⟨hw0, hwr⟩ y hy_mem huw hwy ⟨hwu, h⟩
        by_contra h; push Not at h
        exact hnov u hu_mem y hy_mem z hz_mem (lt_trans huw hwy) hlt ⟨lt_of_le_of_lt hyw hwu, h⟩
  · refine ⟨r, ⟨le_of_lt hr, le_rfl⟩, ?_, fun x hx ↦ by linarith [hx.1, hx.2]⟩
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      exact hD ⟨y, hy, ⟨x, ⟨hx.1, hlt⟩, hgt⟩⟩

/-! ### Term-by-Term Differentiation of Convergent Real Power Series -/

/-- If `∑' n, d n * s ^ n` converges at `s > 0`, then `|d n| * s ^ n` is uniformly bounded. -/
private lemma exists_bound_mul_pow_of_summable {d : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hd : Summable (fun n : ℕ ↦ d n * s ^ n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |d n| * s ^ n ≤ M := by
  have h0 : Tendsto (fun n : ℕ ↦ |d n * s ^ n|) atTop (nhds 0) := by
    simpa using hd.tendsto_atTop_zero.abs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  refine ⟨1 + ∑ k ∈ Finset.range N, |d k * s ^ k|, by positivity, fun n ↦ ?_⟩
  rw [show |d n| * s ^ n = |d n * s ^ n| by rw [abs_mul, abs_pow, abs_of_pos hs]]
  by_cases hn : n < N
  · linarith [Finset.single_le_sum (fun k _ ↦ abs_nonneg (d k * s ^ k)) (Finset.mem_range.mpr hn)]
  · have hlt : |d n * s ^ n| < 1 := by
      have h := hN n (not_lt.mp hn)
      rwa [Real.dist_eq, sub_zero, abs_abs] at h
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, |d k * s ^ k| := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    linarith

/-- For a real power series convergent on `(-r, r)`, the weighted series `∑' n, n * d n * x ^ n`
is summable for every `|x| < r`. -/
private lemma summable_nat_mul_pow {d : ℕ → ℝ} {r : ℝ}
    (hd : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ d n * x ^ n))
    {x : ℝ} (hx : |x| < r) :
    Summable (fun n : ℕ ↦ (n : ℝ) * d n * x ^ n) := by
  let s : ℝ := (|x| + r) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith [abs_nonneg x]
  have hxs : |x| < s := by dsimp only [s]; linarith
  have hsr : s < r := by dsimp only [s]; linarith
  obtain ⟨M, -, hbound⟩ := exists_bound_mul_pow_of_summable hs_pos
    (hd s (by rwa [abs_of_pos hs_pos]))
  have hratio_lt : ‖|x| / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg x) (le_of_lt hs_pos)),
      div_lt_one hs_pos]
    exact hxs
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) * (|x| / s) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hratio_lt
  refine Summable.of_norm_bounded (hgeom.mul_left M) (fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  have hpow : |x| ^ n = s ^ n * (|x| / s) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hs_pos)]
  calc
    (n : ℝ) * |d n| * |x| ^ n
        = (|d n| * s ^ n) * ((n : ℝ) * (|x| / s) ^ n) := by rw [hpow]; ring
    _ ≤ M * ((n : ℝ) * (|x| / s) ^ n) :=
      mul_le_mul_of_nonneg_right (hbound n) (by positivity)

/-- Term-by-term derivative of a real power series convergent on `(-r, r)`. -/
private lemma hasDerivAt_tsum_pow {d : ℕ → ℝ} {r : ℝ}
    (hd : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ d n * x ^ n))
    {x : ℝ} (hx : |x| < r) :
    HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, d n * y ^ n)
      (∑' n : ℕ, (n : ℝ) * d n * x ^ (n - 1)) x := by
  let ρ : ℝ := (|x| + r) / 2
  let s : ℝ := (ρ + r) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [abs_nonneg x]
  have hxρ : |x| < ρ := by dsimp only [ρ]; linarith
  have hρs : ρ < s := by dsimp only [s, ρ]; linarith
  have hsr : s < r := by dsimp only [s, ρ]; linarith
  have hs_pos : 0 < s := lt_trans hρ_pos hρs
  obtain ⟨M, -, hbound⟩ := exists_bound_mul_pow_of_summable hs_pos
    (hd s (by rwa [abs_of_pos hs_pos]))
  have hratio_lt : ‖ρ / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hρ_pos hs_pos), div_lt_one hs_pos]
    exact hρs
  have hmaj : Summable (fun n : ℕ ↦ (M / ρ) * ((n : ℝ) * (ρ / s) ^ n)) := by
    have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) * (ρ / s) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hratio_lt
    exact hgeom.mul_left (M / ρ)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ d n * y ^ n)
    (g' := fun n y ↦ (n : ℝ) * d n * y ^ (n - 1)) hmaj isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨by linarith, hρ_pos⟩
    (hd 0 (by simpa using lt_trans hρ_pos (lt_trans hρs hsr))) (abs_lt.mp hxρ)
  · convert (hasDerivAt_pow n y).const_mul (d n) using 1; ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    cases n with
    | zero => simp
    | succ m =>
      have hpow_le : |y| ^ m ≤ ρ ^ m :=
        pow_le_pow_left₀ (abs_nonneg y) (le_of_lt (abs_lt.mpr hy)) m
      have hps : ρ ^ m = s ^ (m + 1) * (ρ / s) ^ (m + 1) / ρ := by
        rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hs_pos), pow_succ,
          mul_div_cancel_right₀ _ (ne_of_gt hρ_pos)]
      calc
        ((m + 1 : ℕ) : ℝ) * |d (m + 1)| * |y| ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * |d (m + 1)| * ρ ^ m :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (|d (m + 1)| * s ^ (m + 1)) / ρ * (((m + 1 : ℕ) : ℝ) * (ρ / s) ^ (m + 1)) := by
              rw [hps]; ring
        _ ≤ (M / ρ) * (((m + 1 : ℕ) : ℝ) * (ρ / s) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hbound (m + 1)) (le_of_lt hρ_pos)) (by positivity)

/-- Derivative of `y ↦ y ^ (-p) * ∑' n, d n * y ^ n` on `(0, r)`. -/
private lemma hasDerivAt_zpow_mul_tsum_pow {d : ℕ → ℝ} {r : ℝ} (p : ℕ)
    (hd : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ d n * x ^ n))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 r) :
    HasDerivAt (fun y : ℝ ↦ y ^ (-(p : ℤ)) * ∑' n : ℕ, d n * y ^ n)
      (x ^ (-(p : ℤ) - 1) * ∑' n : ℕ, ((n : ℝ) - p) * d n * x ^ n) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
  have hzpow : HasDerivAt (fun y : ℝ ↦ y ^ (-(p : ℤ)))
      (-((p : ℝ) * x ^ (-(p : ℤ) - 1))) x := by
    have hinv := (hasDerivAt_pow p x).inv (pow_ne_zero p hx0)
    have hfun : (fun y : ℝ ↦ y ^ (-(p : ℤ))) = (fun y : ℝ ↦ y ^ p)⁻¹ := by
      ext y; simp [zpow_neg, zpow_natCast]
    rw [hfun]
    convert hinv using 1
    cases p with
    | zero => simp
    | succ m =>
      have h1 : x ^ (-((m + 1 : ℕ) : ℤ) - 1) = (x ^ (m + 2))⁻¹ := by
        rw [show (-((m + 1 : ℕ) : ℤ) - 1) = -((m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [h1, Nat.add_sub_cancel]
      field_simp [hx0]; ring
  have hprod := hzpow.mul (hasDerivAt_tsum_pow hd hx_abs)
  have hshift : x * ∑' n : ℕ, (n : ℝ) * d n * x ^ (n - 1) =
      ∑' n : ℕ, (n : ℝ) * d n * x ^ n := by
    rw [← tsum_mul_left]; congr 1; ext n
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hsub : ∑' n : ℕ, ((n : ℝ) - p) * d n * x ^ n =
      (∑' n : ℕ, (n : ℝ) * d n * x ^ n) - (p : ℝ) * (∑' n : ℕ, d n * x ^ n) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - p) * d n * x ^ n) =
        fun n : ℕ ↦ (n : ℝ) * d n * x ^ n - (p : ℝ) * (d n * x ^ n) := by ext n; ring
    rw [heq, (summable_nat_mul_pow hd hx_abs).tsum_sub ((hd x hx_abs).mul_left (p : ℝ)),
      tsum_mul_left]
  convert hprod using 1
  have hxp : x ^ (-(p : ℤ)) = x ^ (-(p : ℤ) - 1) * x := by
    rw [← zpow_add_one₀ hx0]; congr 1; omega
  rw [hsub, hxp, mul_assoc, hshift]
  ring

/-! ### Auxiliary `zpow` Comparisons and No-Strict-Valley Argument -/

/-- Distributing `x ^ (-k)` inside a power series on `(0, ∞)` and preserving summability. -/
private lemma summable_and_zpow_mul_tsum_pow {c : ℕ → ℝ} (k : ℕ) {x : ℝ} (hx : 0 < x)
    (hc : Summable (fun n : ℕ ↦ c n * x ^ n)) :
    Summable (fun n : ℕ ↦ c n * x ^ ((n : ℤ) - k)) ∧
      x ^ (-(k : ℤ)) * ∑' n : ℕ, c n * x ^ n = ∑' n : ℕ, c n * x ^ ((n : ℤ) - k) := by
  have hterm : ∀ n : ℕ, x ^ (-(k : ℤ)) * (c n * x ^ n) = c n * x ^ ((n : ℤ) - k) := fun n ↦ by
    rw [← zpow_natCast x n, show x ^ (-(k : ℤ)) * (c n * x ^ (n : ℤ)) =
      c n * (x ^ (n : ℤ) * x ^ (-(k : ℤ))) by ring, ← zpow_add₀ (ne_of_gt hx), sub_eq_add_neg]
  refine ⟨(hc.mul_left (x ^ (-(k : ℤ)))).congr hterm, ?_⟩
  rw [← tsum_mul_left]; congr 1; exact funext hterm

/-- Monotonicity of `x ↦ x ^ ((n : ℤ) - k)` for `n ≥ k` on `(0, ∞)`. -/
private lemma zpow_sub_le_of_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {n k : ℕ} (hkn : k ≤ n) :
    u ^ ((n : ℤ) - k) ≤ v ^ ((n : ℤ) - k) := by
  rw [show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  exact pow_le_pow_left₀ (le_of_lt hu) huv (n - k)

/-- Antitonicity of `x ↦ x ^ ((n : ℤ) - k)` for `n ≤ k` on `(0, ∞)`. -/
private lemma zpow_sub_anti_of_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {n k : ℕ} (hnk : n ≤ k) :
    v ^ ((n : ℤ) - k) ≤ u ^ ((n : ℤ) - k) := by
  rw [show (n : ℤ) - k = -((k - n : ℕ) : ℤ) by omega,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hu (k - n)) (pow_le_pow_left₀ (le_of_lt hu) huv (k - n))

/-- A unimodal power series quotient with positive denominator coefficients has no strict valley
on `(0, r)`. -/
private lemma no_strict_valley_unimodal_quot {a b : ℕ → ℝ} {r : ℝ}
    (ha : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) {n₀ : ℕ}
    (hmono : MonotoneOn (fun n : ℕ ↦ a n / b n) (Set.Iic n₀))
    (hanti : AntitoneOn (fun n : ℕ ↦ a n / b n) (Set.Ici n₀))
    {u v w : ℝ} (hu : u ∈ Set.Ioo 0 r) (hv : v ∈ Set.Ioo 0 r) (hw : w ∈ Set.Ioo 0 r)
    (huv : u < v) (hvw : v < w) :
    let q := fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)
    ¬ (q v < q u ∧ q v < q w) := by
  intro q ⟨hvu, hvw_q⟩
  let lam : ℝ := (q v + min (q u) (q w)) / 2
  have hlam_gt : q v < lam := by dsimp only [lam]; linarith [lt_min hvu hvw_q]
  have hlam_lt_u : lam < q u := by dsimp only [lam]; linarith [min_le_left (q u) (q w)]
  have hlam_lt_w : lam < q w := by dsimp only [lam]; linarith [min_le_right (q u) (q w)]
  let d : ℕ → ℝ := fun n ↦ a n - lam * b n
  have hd_sum : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ d n * x ^ n) := fun x hx ↦
    ((ha x hx).sub ((hb x hx).mul_left lam)).congr (fun n ↦ by dsimp only [d]; ring)
  let h : ℝ → ℝ := fun y ↦ ∑' n : ℕ, d n * y ^ n
  have hb_sum_pos : ∀ y ∈ Set.Ioo 0 r, 0 < ∑' n : ℕ, b n * y ^ n := fun y hy ↦ by
    have hp := PaperLib.Real.le_tsum_pow_of_pos hb hb_pos ⟨le_of_lt hy.1, hy.2⟩
    exact lt_of_lt_of_le hp.1 hp.2
  have hh_eq : ∀ y ∈ Set.Ioo 0 r, h y = (q y - lam) * ∑' n : ℕ, b n * y ^ n := fun y hy ↦ by
    have hy_abs : |y| < r := by rw [abs_of_pos hy.1]; exact hy.2
    have hbg := hb_sum_pos y hy
    have heq : (fun n : ℕ ↦ d n * y ^ n) = fun n : ℕ ↦ a n * y ^ n - lam * (b n * y ^ n) := by
      ext n; dsimp only [d]; ring
    change ∑' n : ℕ, d n * y ^ n = _
    rw [heq, (ha y hy_abs).tsum_sub ((hb y hy_abs).mul_left lam), tsum_mul_left]
    dsimp only [q]; field_simp [ne_of_gt hbg]
  have hhu : 0 < h u := by rw [hh_eq u hu]; exact mul_pos (sub_pos.mpr hlam_lt_u) (hb_sum_pos u hu)
  have hhv : h v < 0 := by
    rw [hh_eq v hv]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hlam_gt) (hb_sum_pos v hv)
  have hhw : 0 < h w := by rw [hh_eq w hw]; exact mul_pos (sub_pos.mpr hlam_lt_w) (hb_sum_pos w hw)
  have hmax_ratio : ∀ n : ℕ, a n / b n ≤ a n₀ / b n₀ := fun n ↦ by
    rcases le_total n n₀ with hle | hle
    · exact hmono hle (Set.mem_Iic.mpr le_rfl) hle
    · exact hanti (Set.mem_Ici.mpr le_rfl) hle hle
  have hex_pos : ∃ k : ℕ, 0 < d k := by
    by_contra hall; push Not at hall
    have hle : h u ≤ 0 := tsum_nonpos (fun n ↦
      mul_nonpos_of_nonpos_of_nonneg (hall n) (pow_nonneg (le_of_lt hu.1) n))
    linarith
  have hd_n0_pos : 0 < d n₀ := by
    obtain ⟨k, hk⟩ := hex_pos
    have h1 : lam < a k / b k := (lt_div_iff₀ (hb_pos k)).mpr (by dsimp only [d] at hk; linarith)
    have h2 : lam < a n₀ / b n₀ := lt_of_lt_of_le h1 (hmax_ratio k)
    rw [lt_div_iff₀ (hb_pos n₀)] at h2; dsimp only [d]; linarith
  classical
  let p : ℕ := Nat.find (⟨n₀, hd_n0_pos⟩ : ∃ k : ℕ, 0 < d k)
  have hp_pos : 0 < d p := Nat.find_spec (⟨n₀, hd_n0_pos⟩ : ∃ k : ℕ, 0 < d k)
  have hp_le_n0 : p ≤ n₀ := Nat.find_min' (⟨n₀, hd_n0_pos⟩ : ∃ k : ℕ, 0 < d k) hd_n0_pos
  have hd_lt_p : ∀ n : ℕ, n < p → d n ≤ 0 := fun n hn ↦
    not_lt.mp (Nat.find_min (⟨n₀, hd_n0_pos⟩ : ∃ k : ℕ, 0 < d k) hn)
  have hd_p_to_n0 : ∀ n : ℕ, p ≤ n → n ≤ n₀ → 0 < d n := fun n hpn hnn0 ↦ by
    have h1 : lam < a p / b p :=
      (lt_div_iff₀ (hb_pos p)).mpr (by dsimp only [d] at hp_pos; linarith)
    have h2 : lam < a n / b n := lt_of_lt_of_le h1 (hmono hp_le_n0 hnn0 hpn)
    rw [lt_div_iff₀ (hb_pos n)] at h2; dsimp only [d]; linarith
  let φ : ℝ → ℝ := fun y ↦ y ^ (-(p : ℤ)) * h y
  have hφu : 0 < φ u := mul_pos (zpow_pos hu.1 _) hhu
  have hφv : φ v < 0 := mul_neg_of_pos_of_neg (zpow_pos hv.1 _) hhv
  have hφw : 0 < φ w := mul_pos (zpow_pos hw.1 _) hhw
  by_cases htail : ∀ n : ℕ, n₀ ≤ n → 0 ≤ d n
  · have hd_ge_p : ∀ n : ℕ, p ≤ n → 0 ≤ d n := fun n hpn ↦ by
      rcases le_total n n₀ with hnn0 | hn0n
      · exact le_of_lt (hd_p_to_n0 n hpn hnn0)
      · exact htail n hn0n
    have hsu := summable_and_zpow_mul_tsum_pow p hu.1
      (hd_sum u (by rw [abs_of_pos hu.1]; exact hu.2))
    have hsv := summable_and_zpow_mul_tsum_pow p hv.1
      (hd_sum v (by rw [abs_of_pos hv.1]; exact hv.2))
    have hφ_le : φ u ≤ φ v := by
      change u ^ (-(p : ℤ)) * _ ≤ v ^ (-(p : ℤ)) * _
      rw [hsu.2, hsv.2]
      refine hsu.1.tsum_le_tsum (fun n ↦ ?_) hsv.1
      by_cases hn : n < p
      · exact mul_le_mul_of_nonpos_left
          (zpow_sub_anti_of_le hu.1 (le_of_lt huv) (le_of_lt hn)) (hd_lt_p n hn)
      · exact mul_le_mul_of_nonneg_left
          (zpow_sub_le_of_le hu.1 (le_of_lt huv) (not_lt.mp hn)) (hd_ge_p n (not_lt.mp hn))
    linarith
  · push Not at htail
    have hex_neg : ∃ m : ℕ, n₀ < m ∧ d m < 0 := by
      obtain ⟨m, hm_ge, hm_neg⟩ := htail
      exact ⟨m, lt_of_le_of_ne hm_ge (fun hEq ↦ by subst hEq; linarith), hm_neg⟩
    let q₀ : ℕ := Nat.find hex_neg
    have hq₀_spec : n₀ < q₀ ∧ d q₀ < 0 := Nat.find_spec hex_neg
    let q_idx : ℕ := q₀ - 1
    have hp_le_q : p ≤ q_idx := le_trans hp_le_n0 (by omega)
    have hd_mid : ∀ n : ℕ, p ≤ n → n ≤ q_idx → 0 ≤ d n := fun n hpn hnq ↦ by
      rcases le_or_gt n n₀ with hnn0 | hn0n
      · exact le_of_lt (hd_p_to_n0 n hpn hnn0)
      · have hnot := Nat.find_min hex_neg (show n < q₀ by omega)
        push Not at hnot; exact hnot hn0n
    have hd_hi : ∀ n : ℕ, q_idx < n → d n ≤ 0 := fun n hqn ↦ by
      have hq0n : q₀ ≤ n := by omega
      have h1 : a q₀ / b q₀ < lam :=
        (div_lt_iff₀ (hb_pos q₀)).mpr (by have := hq₀_spec.2; dsimp only [d] at this; linarith)
      have h2 : a n / b n < lam :=
        lt_of_le_of_lt (hanti (le_of_lt hq₀_spec.1) (le_trans (le_of_lt hq₀_spec.1) hq0n) hq0n) h1
      rw [div_lt_iff₀ (hb_pos n)] at h2; dsimp only [d]; linarith
    let φ' : ℝ → ℝ := fun x ↦ x ^ (-(p : ℤ) - 1) * ∑' n : ℕ, ((n : ℝ) - p) * d n * x ^ n
    have hφ_deriv : ∀ x ∈ Set.Ioo 0 r, HasDerivAt φ (φ' x) x := fun x hx ↦
      hasDerivAt_zpow_mul_tsum_pow p hd_sum hx
    have hφ_cont : ∀ {a₁ b₁ : ℝ}, 0 < a₁ → b₁ < r → ContinuousOn φ (Set.Icc a₁ b₁) :=
      fun ha₁ hb₁ x hx ↦ (hφ_deriv x ⟨lt_of_lt_of_le ha₁ hx.1,
        lt_of_le_of_lt hx.2 hb₁⟩).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' huv (hφ_cont hu.1 hv.2)
      (fun x hx ↦ hφ_deriv x ⟨lt_trans hu.1 hx.1, lt_trans hx.2 hv.2⟩)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hvw (hφ_cont hv.1 hw.2)
      (fun x hx ↦ hφ_deriv x ⟨lt_trans hv.1 hx.1, lt_trans hx.2 hw.2⟩)
    have hc₁_mem : c₁ ∈ Set.Ioo 0 r := ⟨lt_trans hu.1 hc₁.1, lt_trans hc₁.2 hv.2⟩
    have hc₂_mem : c₂ ∈ Set.Ioo 0 r := ⟨lt_trans hv.1 hc₂.1, lt_trans hc₂.2 hw.2⟩
    have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hφ'₁ : φ' c₁ < 0 := by
      rw [hc₁_eq]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv)
    have hφ'₂ : 0 < φ' c₂ := by rw [hc₂_eq]; exact div_pos (by linarith) (sub_pos.mpr hvw)
    have hS₁ : ∑' n : ℕ, ((n : ℝ) - p) * d n * c₁ ^ n < 0 := by
      have hp1 : 0 < c₁ ^ (-(p : ℤ) - 1) := zpow_pos hc₁_mem.1 _; nlinarith
    have hS₂ : 0 < ∑' n : ℕ, ((n : ℝ) - p) * d n * c₂ ^ n := by
      have hp2 : 0 < c₂ ^ (-(p : ℤ) - 1) := zpow_pos hc₂_mem.1 _; nlinarith
    have hsum_w : ∀ x ∈ Set.Ioo 0 r,
        Summable (fun n : ℕ ↦ ((n : ℝ) - p) * d n * x ^ ((n : ℤ) - q_idx)) ∧
          x ^ (-(q_idx : ℤ)) * ∑' n : ℕ, ((n : ℝ) - p) * d n * x ^ n =
            ∑' n : ℕ, ((n : ℝ) - p) * d n * x ^ ((n : ℤ) - q_idx) := fun x hx ↦ by
      have hx_abs : |x| < r := by rw [abs_of_pos hx.1]; exact hx.2
      have hw : Summable (fun n : ℕ ↦ ((n : ℝ) - p) * d n * x ^ n) :=
        ((summable_nat_mul_pow hd_sum hx_abs).sub ((hd_sum x hx_abs).mul_left (p : ℝ))).congr
          (fun n ↦ by ring)
      exact summable_and_zpow_mul_tsum_pow q_idx hx.1 hw
    have hψ₁ : c₁ ^ (-(q_idx : ℤ)) * ∑' n : ℕ, ((n : ℝ) - p) * d n * c₁ ^ n < 0 :=
      mul_neg_of_pos_of_neg (zpow_pos hc₁_mem.1 _) hS₁
    have hψ₂ : 0 < c₂ ^ (-(q_idx : ℤ)) * ∑' n : ℕ, ((n : ℝ) - p) * d n * c₂ ^ n :=
      mul_pos (zpow_pos hc₂_mem.1 _) hS₂
    have hψ_le : c₂ ^ (-(q_idx : ℤ)) * ∑' n : ℕ, ((n : ℝ) - p) * d n * c₂ ^ n ≤
        c₁ ^ (-(q_idx : ℤ)) * ∑' n : ℕ, ((n : ℝ) - p) * d n * c₁ ^ n := by
      rw [(hsum_w c₂ hc₂_mem).2, (hsum_w c₁ hc₁_mem).2]
      refine (hsum_w c₂ hc₂_mem).1.tsum_le_tsum (fun n ↦ ?_) (hsum_w c₁ hc₁_mem).1
      by_cases hnq : n ≤ q_idx
      · have hcoeff : 0 ≤ ((n : ℝ) - p) * d n := by
          by_cases hnp : n < p
          · exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_lt hnp))) (hd_lt_p n hnp)
          · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (not_lt.mp hnp)))
              (hd_mid n (not_lt.mp hnp) hnq)
        exact mul_le_mul_of_nonneg_left
          (zpow_sub_anti_of_le hc₁_mem.1 (le_of_lt hc₁₂) hnq) hcoeff
      · have hqn : q_idx < n := not_le.mp hnq
        have hcoeff : ((n : ℝ) - p) * d n ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (Nat.cast_le.mpr (le_trans hp_le_q (le_of_lt hqn)))) (hd_hi n hqn)
        exact mul_le_mul_of_nonpos_left
          (zpow_sub_le_of_le hc₁_mem.1 (le_of_lt hc₁₂) (le_of_lt hqn)) hcoeff
    linarith

/-! ### Main Repaired Theorem -/

/-- **Theorem 4.6** (`main.tex:845-854`): if the real power series `∑' n, a n * x ^ n` and
`∑' n, b n * x ^ n` converge on `(-r, r)` with `r > 0`, `b n > 0` for all `n`, and the coefficient
ratio `n ↦ a n / b n` is unimodal (monotone on `Set.Iic n₀` and antitone on `Set.Ici n₀` for some
`n₀ : ℕ`), then there exists `x₀ ∈ [0, r]` such that the quotient
`(∑' n, a n * x ^ n) / (∑' n, b n * x ^ n)` is monotone on `(0, x₀)` and antitone on
`(x₀, r)`. -/
theorem unimodal_powerSeries_quot_exists_peak {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < r → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n)
    (hpeak : ∃ n₀ : ℕ,
      MonotoneOn (fun n : ℕ ↦ a n / b n) (Set.Iic n₀) ∧
        AntitoneOn (fun n : ℕ ↦ a n / b n) (Set.Ici n₀)) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) r,
      MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo 0 x₀) ∧
      AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo x₀ r) := by
  obtain ⟨n₀, hmono, hanti⟩ := hpeak
  exact exists_peak_of_no_strict_valley hr (fun u hu v hv w hw huv hvw ↦
    no_strict_valley_unimodal_quot ha hb hb_pos hmono hanti hu hv hw huv hvw)

/-! ### Helpers for Radius-1 Witnesses and Counterexamples -/

/-- Geometric series with unit coefficients on `(-1, 1)`. -/
private lemma summable_and_tsum_one_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (1 : ℝ) * x ^ n) ∧ ∑' n : ℕ, (1 : ℝ) * x ^ n = (1 - x)⁻¹ := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · simpa using summable_geometric_of_norm_lt_one hnorm
  · simpa using tsum_geometric_of_norm_lt_one hnorm

/-- A sequence with `|c n| ≥ 1` eventually yields a non-summable power series for `|x| ≥ 1`. -/
private lemma not_summable_pow_of_ge_one {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ n : ℕ, N ≤ n → 1 ≤ |c n|) {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ Summable (fun n : ℕ ↦ c n * x ^ n) := by
  intro hs
  have h0 : Tendsto (fun n : ℕ ↦ |c n * x ^ n|) atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.abs
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h0 (1 / 2) (by norm_num)
  let n := max N M
  have hlt : |c n * x ^ n| < 1 / 2 := by
    have h := hM n (le_max_right N M); rwa [Real.dist_eq, sub_zero, abs_abs] at h
  have hge : 1 ≤ |c n * x ^ n| := by
    rw [abs_mul, abs_pow]
    exact one_le_mul_of_one_le_of_one_le (hc n (le_max_left N M)) (one_le_pow₀ hx)
  linarith

/-- Adding a single-index delta to a power series changes its sum by `c * x ^ k`. -/
private lemma summable_and_tsum_single_perturbation {f : ℕ → ℝ} {k : ℕ} {c x : ℝ}
    (hf : Summable (fun n : ℕ ↦ f n * x ^ n)) :
    Summable (fun n : ℕ ↦ (f n + if n = k then c else 0) * x ^ n) ∧
      ∑' n : ℕ, (f n + if n = k then c else 0) * x ^ n =
        (∑' n : ℕ, f n * x ^ n) + c * x ^ k := by
  have heq : (fun n : ℕ ↦ (f n + if n = k then c else 0) * x ^ n) =
      fun n : ℕ ↦ f n * x ^ n + if n = k then c * x ^ k else 0 := by
    ext n; split_ifs with h
    · subst h; ring
    · ring
  have hsingle : Summable (fun n : ℕ ↦ if n = k then c * x ^ k else 0) :=
    (hasSum_ite_eq k (c * x ^ k)).summable
  rw [heq]
  exact ⟨hf.add hsingle, by rw [hf.tsum_add hsingle, tsum_ite_eq]⟩

/-! ### Intended-Domain Witness with Genuine Interior Peak -/

/-- Explicit intended-domain witness with exact radius of convergence `1`, positive denominator
coefficients `b n = 1`, unimodal ratio `(0, 3, 1, 1, ...)` peaking at `n₀ = 1`, and quotient
`q(x) = 3 x - 2 x ^ 2` attaining a genuine interior peak at `x₀ = 3 / 4 ∈ (0, 1)`. -/
theorem unimodal_powerSeries_quot_interior_peak_witness :
    ∃ (a b : ℕ → ℝ),
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ n : ℕ, 0 < b n) ∧
      (MonotoneOn (fun n : ℕ ↦ a n / b n) (Set.Iic 1) ∧
        AntitoneOn (fun n : ℕ ↦ a n / b n) (Set.Ici 1)) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) = 3 * x - 2 * x ^ 2) ∧
      StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo (0 : ℝ) (3 / 4)) ∧
      StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo (3 / 4 : ℝ) 1) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 3 else 1
  let b : ℕ → ℝ := fun _ ↦ 1
  have ha_sum : ∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ ↦ a n * x ^ n) ∧ ∑' n : ℕ, a n * x ^ n = (1 - x)⁻¹ - 1 + 2 * x := by
    intro x hx
    have h1 := summable_and_tsum_single_perturbation (k := 0) (c := -1)
      (summable_and_tsum_one_pow hx).1
    have h2 := summable_and_tsum_single_perturbation (k := 1) (c := 2) h1.1
    have heq : (fun n : ℕ ↦ (((1 : ℝ) + if n = 0 then (-1 : ℝ) else 0) +
        if n = 1 then (2 : ℝ) else 0) * x ^ n) = fun n : ℕ ↦ a n * x ^ n := by
      ext n; dsimp only [a]
      by_cases h0 : n = 0
      · subst h0; norm_num
      · by_cases h1 : n = 1
        · subst h1; norm_num
        · simp [h0, h1]
    rw [heq] at h2
    exact ⟨h2.1, by rw [h2.2, h1.2, (summable_and_tsum_one_pow hx).2]; ring⟩
  have hq_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) = 3 * x - 2 * x ^ 2 := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    rw [(ha_sum x hx_abs).2, (summable_and_tsum_one_pow hx_abs).2]
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    field_simp [h1x]; ring
  refine ⟨a, b, fun x hx ↦ (ha_sum x hx).1, ?_, fun x hx ↦ (summable_and_tsum_one_pow hx).1, ?_,
    fun _ ↦ zero_lt_one, ⟨?_, ?_⟩, hq_eq, ?_, ?_⟩
  · intro x hx
    exact not_summable_pow_of_ge_one (N := 2)
      (fun n hn ↦ by simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]) hx
  · intro x hx
    exact not_summable_pow_of_ge_one (N := 0) (fun _ _ ↦ by simp [b]) hx
  · intro m hm n hn hmn
    dsimp only [a, b]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> norm_num at *
  · intro m hm n hn hmn
    have hm1 : 1 ≤ m := hm; have hn1 : 1 ≤ n := hn
    dsimp only [a, b]
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    by_cases hmeq : m = 1
    · subst hmeq
      by_cases hneq : n = 1
      · subst hneq; simp
      · simp [hm0, hn0, hneq]
    · simp [hm0, hn0, hmeq, show n ≠ 1 by omega]
  · intro x hx y hy hxy
    dsimp only
    rw [hq_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      hq_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    nlinarith [hx.2, hy.2]
  · intro x hx y hy hxy
    dsimp only
    rw [hq_eq x ⟨by linarith [hx.1], hx.2⟩, hq_eq y ⟨by linarith [hy.1], hy.2⟩]
    nlinarith [hx.1, hy.1]

/-! ### Erratum Counterexample 1: Missing `b n > 0` Hypothesis -/

/-- Counterexample showing that the positivity hypothesis `∀ n, 0 < b n` cannot be omitted even
when `∀ n, b n ≠ 0`, `∀ x ∈ (0, 1), 0 < ∑' n, b n * x ^ n`, both series have exact radius of
convergence `1`, and `n ↦ a n / b n` is unimodal with peak `n₀ = 1`. -/
theorem unimodal_powerSeries_quot_neg_b_counterexample :
    ∃ (a b : ℕ → ℝ),
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ n : ℕ, b n ≠ 0) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ∑' n : ℕ, b n * x ^ n) ∧
      (MonotoneOn (fun n : ℕ ↦ a n / b n) (Set.Iic 1) ∧
        AntitoneOn (fun n : ℕ ↦ a n / b n) (Set.Ici 1)) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) =
          1 - x * (1 - x) / (1 - 2 * x + 2 * x ^ 2)) ∧
      ¬ ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
        MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
          (Set.Ioo 0 x₀) ∧
        AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
          (Set.Ioo x₀ 1) := by
  let a : ℕ → ℝ := fun n ↦ if n = 1 then -2 else 1
  let b : ℕ → ℝ := fun n ↦ if n = 1 then -1 else 1
  have hb_sum : ∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ ↦ b n * x ^ n) ∧ ∑' n : ℕ, b n * x ^ n = (1 - x)⁻¹ - 2 * x := by
    intro x hx
    have h1 := summable_and_tsum_single_perturbation (k := 1) (c := -2)
      (summable_and_tsum_one_pow hx).1
    have heq : (fun n : ℕ ↦ ((1 : ℝ) + if n = 1 then (-2 : ℝ) else 0) * x ^ n) =
        fun n : ℕ ↦ b n * x ^ n := by
      ext n; dsimp only [b]; by_cases h : n = 1
      · simp [h]; ring
      · simp [h]
    rw [heq] at h1
    exact ⟨h1.1, by rw [h1.2, (summable_and_tsum_one_pow hx).2]; ring⟩
  have ha_sum : ∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ ↦ a n * x ^ n) ∧ ∑' n : ℕ, a n * x ^ n = (1 - x)⁻¹ - 3 * x := by
    intro x hx
    have h1 := summable_and_tsum_single_perturbation (k := 1) (c := -3)
      (summable_and_tsum_one_pow hx).1
    have heq : (fun n : ℕ ↦ ((1 : ℝ) + if n = 1 then (-3 : ℝ) else 0) * x ^ n) =
        fun n : ℕ ↦ a n * x ^ n := by
      ext n; dsimp only [a]; by_cases h : n = 1
      · simp [h]; ring
      · simp [h]
    rw [heq] at h1
    exact ⟨h1.1, by rw [h1.2, (summable_and_tsum_one_pow hx).2]; ring⟩
  have hden_pos : ∀ x : ℝ, 0 < 1 - 2 * x + 2 * x ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg (1 - x), sq_nonneg x]
  have hb_pos_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ∑' n : ℕ, b n * x ^ n := by
    intro x hx
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    rw [(hb_sum x hx_abs).2]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [show (1 - x)⁻¹ - 2 * x = (1 - 2 * x + 2 * x ^ 2) / (1 - x) by
      field_simp [ne_of_gt h1x]; ring]
    exact div_pos (hden_pos x) h1x
  have hq_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) =
        1 - x * (1 - x) / (1 - 2 * x + 2 * x ^ 2) := by
    intro x hx
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hd : 1 - 2 * x + 2 * x ^ 2 ≠ 0 := ne_of_gt (hden_pos x)
    rw [(ha_sum x hx_abs).2, (hb_sum x hx_abs).2,
      show (1 - x)⁻¹ - 3 * x = (1 - 3 * x + 3 * x ^ 2) / (1 - x) by field_simp [h1x]; ring,
      show (1 - x)⁻¹ - 2 * x = (1 - 2 * x + 2 * x ^ 2) / (1 - x) by field_simp [h1x]; ring,
      div_div_div_cancel_right₀ h1x, eq_sub_iff_add_eq, ← add_div]
    rw [div_eq_one_iff_eq hd]
    ring
  refine ⟨a, b, fun x hx ↦ (ha_sum x hx).1, ?_, fun x hx ↦ (hb_sum x hx).1, ?_,
    fun n ↦ by dsimp only [b]; split_ifs <;> norm_num, hb_pos_Ioo, ⟨?_, ?_⟩, hq_eq, ?_⟩
  · intro x hx
    exact not_summable_pow_of_ge_one (N := 2) (fun n hn ↦ by simp [a, show n ≠ 1 by omega]) hx
  · intro x hx
    exact not_summable_pow_of_ge_one (N := 2) (fun n hn ↦ by simp [b, show n ≠ 1 by omega]) hx
  · intro m hm n hn hmn
    dsimp only [a, b]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> norm_num at *
  · intro m hm n hn hmn
    have hm1 : 1 ≤ m := hm; have hn1 : 1 ≤ n := hn
    dsimp only [a, b]
    by_cases hmeq : m = 1
    · subst hmeq
      by_cases hneq : n = 1
      · subst hneq; simp
      · simp [hneq]
    · simp [hmeq, show n ≠ 1 by omega]
  · rintro ⟨x₀, -, hmono, hanti⟩
    by_cases hx₀ : (1 / 2 : ℝ) < x₀
    · have hle := hmono (show (1 / 4 : ℝ) ∈ Set.Ioo 0 x₀ by constructor <;> linarith)
        (show (1 / 2 : ℝ) ∈ Set.Ioo 0 x₀ by constructor <;> linarith) (by norm_num)
      dsimp only at hle
      rw [hq_eq (1 / 4) (by norm_num), hq_eq (1 / 2) (by norm_num)] at hle
      norm_num at hle
    · have hle := hanti (show (5 / 8 : ℝ) ∈ Set.Ioo x₀ 1 by constructor <;> linarith)
        (show (3 / 4 : ℝ) ∈ Set.Ioo x₀ 1 by constructor <;> linarith) (by norm_num)
      dsimp only at hle
      rw [hq_eq (5 / 8) (by norm_num), hq_eq (3 / 4) (by norm_num)] at hle
      norm_num at hle

/-! ### Erratum Counterexample 2: Failure of Strict Open-Interval Peak `x₀ ∈ (0, r)` -/

/-- Counterexample showing that even when both power series have exact radius of convergence `1`,
`a n > 0` and `b n > 0` for all `n`, and `n ↦ a n / b n` is strictly unimodal at `n₀ = 1`, the
quotient `(∑' n, a n * x ^ n) / (∑' n, b n * x ^ n)` can be strictly increasing on all of `(0, 1)`,
so no open-interval peak `x₀ ∈ (0, 1)` exists. -/
theorem unimodal_powerSeries_quot_open_endpoint_counterexample :
    ∃ (a b : ℕ → ℝ),
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ x : ℝ, 1 ≤ |x| → ¬ Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      (∀ n : ℕ, 0 < b n) ∧
      (∀ n : ℕ, 0 < a n) ∧
      (a 0 / b 0 < a 1 / b 1 ∧ StrictAntiOn (fun n : ℕ ↦ a n / b n) (Set.Ici 1)) ∧
      StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo (0 : ℝ) 1) ∧
      ¬ ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
        MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
          (Set.Ioo 0 x₀) ∧
        AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
          (Set.Ioo x₀ 1) := by
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then 1 / 4 else if n = 1 then 5 / 4 else 1 + 1 / (16 * (2 : ℝ) ^ n)
  let b : ℕ → ℝ := fun _ ↦ 1
  have hbase_sum : ∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ ↦ (1 + 1 / (16 * (2 : ℝ) ^ n)) * x ^ n) ∧
        ∑' n : ℕ, (1 + 1 / (16 * (2 : ℝ) ^ n)) * x ^ n = (1 - x)⁻¹ + (1 / 8) * (2 - x)⁻¹ := by
    intro x hx
    have hnorm2 : ‖x / 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hs2 : Summable (fun n : ℕ ↦ (1 / 16 : ℝ) * (x / 2) ^ n) :=
      (summable_geometric_of_norm_lt_one hnorm2).mul_left (1 / 16)
    have heq : (fun n : ℕ ↦ (1 + 1 / (16 * (2 : ℝ) ^ n)) * x ^ n) =
        fun n : ℕ ↦ (1 : ℝ) * x ^ n + (1 / 16 : ℝ) * (x / 2) ^ n := by
      ext n; rw [div_pow]; ring
    rw [heq]
    refine ⟨(summable_and_tsum_one_pow hx).1.add hs2, ?_⟩
    rw [(summable_and_tsum_one_pow hx).1.tsum_add hs2, (summable_and_tsum_one_pow hx).2,
      tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm2]
    have h2x : 2 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have h1x2 : 1 - x / 2 ≠ 0 := by linarith [(abs_lt.mp hx).2]
    field_simp [h2x, h1x2]; ring
  have ha_sum : ∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ ↦ a n * x ^ n) ∧
        ∑' n : ℕ, a n * x ^ n = (1 - x)⁻¹ + (1 / 8) * (2 - x)⁻¹ - 13 / 16 + (7 / 32) * x := by
    intro x hx
    have h1 := summable_and_tsum_single_perturbation (k := 0) (c := -13 / 16) (hbase_sum x hx).1
    have h2 := summable_and_tsum_single_perturbation (k := 1) (c := 7 / 32) h1.1
    have heq : (fun n : ℕ ↦ (((1 + 1 / (16 * (2 : ℝ) ^ n)) +
        if n = 0 then (-13 / 16 : ℝ) else 0) + if n = 1 then (7 / 32 : ℝ) else 0) * x ^ n) =
        fun n : ℕ ↦ a n * x ^ n := by
      ext n; dsimp only [a]
      by_cases h0 : n = 0
      · subst h0; norm_num
      · by_cases h1 : n = 1
        · subst h1; norm_num
        · simp [h0, h1]
    rw [heq] at h2
    exact ⟨h2.1, by rw [h2.2, h1.2, (hbase_sum x hx).2]; ring⟩
  let f : ℝ → ℝ := fun x ↦ 1 / 4 + x - x ^ 2 / 4 + x ^ 2 * (1 - x) / (32 * (2 - x))
  have hq_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) = f x := by
    intro x hx
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    rw [(ha_sum x hx_abs).2, (summable_and_tsum_one_pow hx_abs).2]
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h2x : 2 - x ≠ 0 := by linarith [hx.2]
    dsimp only [f]; field_simp [h1x, h2x]; ring
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f
        ((14 * (1 - x) ^ 3 + 47 * (1 - x) ^ 2 + 52 * (1 - x) + 15) /
          (32 * (2 - x) ^ 2)) x := by
    intro x hx
    have h2x : 2 - x ≠ 0 := by linarith [hx.2]
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 / 4 + t - t ^ 2 / 4) (1 - x / 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 / 4 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (2 * x / 4) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (4 : ℝ)
      convert h1.sub h2 using 1; ring
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - t)) (2 * x * (1 - x) - x ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert h1.mul h2 using 1; ring
    have hden : HasDerivAt (fun t : ℝ ↦ 32 * (2 - t)) (-32) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
      convert h1.const_mul (32 : ℝ) using 1; ring
    have hrat := hnum.div hden (mul_ne_zero (by norm_num) h2x)
    convert hpoly.add hrat using 1
    field_simp [h2x]; ring
  have hq_strictMono :
      StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo (0 : ℝ) 1) := by
    have hf_mono : StrictMonoOn f (Set.Ioo (0 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
      rw [interior_Ioo] at hx; rw [(hf_deriv x hx).deriv]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h2x : 0 < 2 - x := by linarith [hx.2]
      positivity
    intro x hx y hy hxy
    dsimp only; rw [hq_eq x hx, hq_eq y hy]
    exact hf_mono hx hy hxy
  refine ⟨a, b, fun x hx ↦ (ha_sum x hx).1, ?_, fun x hx ↦ (summable_and_tsum_one_pow hx).1, ?_,
    fun _ ↦ zero_lt_one, fun n ↦ by dsimp only [a]; split_ifs <;> positivity,
    ⟨by norm_num [a, b], ?_⟩, hq_strictMono, ?_⟩
  · intro x hx
    refine not_summable_pow_of_ge_one (N := 2) (fun n hn ↦ ?_) hx
    have hpos : (0 : ℝ) ≤ 1 / (16 * (2 : ℝ) ^ n) := by positivity
    simp only [a, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]; linarith
  · intro x hx
    exact not_summable_pow_of_ge_one (N := 0) (fun _ _ ↦ by simp [b]) hx
  · intro m hm n hn hmn
    have hm1 : 1 ≤ m := hm
    dsimp only [a, b]
    simp only [show m ≠ 0 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte, div_one]
    by_cases hmeq : m = 1
    · subst hmeq; simp only [↓reduceIte]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (16 * (2 : ℝ) ^ n) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · simp only [hmeq, ↓reduceIte]
      have hdiv : 1 / (16 * (2 : ℝ) ^ n) < 1 / (16 * (2 : ℝ) ^ m) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hmn]
      linarith
  · rintro ⟨x₀, hx₀, -, hanti⟩
    let y : ℝ := (2 * x₀ + 1) / 3
    let z : ℝ := (x₀ + 2) / 3
    have hyz : y < z := by dsimp only [y, z]; linarith [hx₀.2]
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [y]; constructor <;> linarith [hx₀.1, hx₀.2]
    have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [z]; constructor <;> linarith [hx₀.1, hx₀.2]
    have hyx : y ∈ Set.Ioo x₀ 1 := by dsimp only [y]; constructor <;> linarith [hx₀.2]
    have hzx : z ∈ Set.Ioo x₀ 1 := by dsimp only [z]; constructor <;> linarith [hx₀.2]
    have hlt := hq_strictMono hy01 hz01 hyz
    have hge := hanti hyx hzx (le_of_lt hyz)
    linarith

end Papers.arxiv_1010_5337
