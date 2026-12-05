module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, Mehmet Acikgoz, "A New
   Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function",
   arXiv:1001.3400 (v1), https://arxiv.org/abs/1001.3400, DOI:
   https://doi.org/10.1155/2010/769095. Original paper copyright (c) 2010 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1001_3400.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interpolation Function of the ($q$-) Bernstein Type Polynomials

This module formalizes Section 5 of Yilmaz Simsek and Mehmet Acikgoz,
*A New Generating Function of (q-) Bernstein Type Polynomials and their Interpolation Function*
(`arXiv:1001.3400v1`), using Mathlib's `mellin`, `HasMellin`, `Complex.Gamma`, and
`iteratedDeriv`, together with `Complex.hasSum_stirlingSecond_div_factorial` and
`Complex.hasSum_choose_mul_pow`.

## Main declarations

- `Papers.arxiv_1001_3400.qBernsteinInterp`,
  `Papers.arxiv_1001_3400.classicalBernsteinInterp`:
  interpolation functions $S_q(z, k; x) = \frac{(-1)^k}{k!} [x]_q^k [1-x]_q^{-z}$ and
  $S(z, k; x) = \frac{(-1)^k}{k!} x^k (1-x)^{-z}$ (Section 5, Definition 1, Eq. (5.1))
- `Papers.arxiv_1001_3400.hasMellin_qBernsteinGenFun_neg`,
  `Papers.arxiv_1001_3400.qBernsteinInterp_eq_mellin_div_gamma`:
  Mellin transform representation
  $S_q(z, k; x) = \frac{1}{\Gamma(z)} \int_0^{\infty} t^{z-k-1} F_{k,q}(-t, x)\, dt$
  (Section 5, line 599, with $\Gamma(s)$ normalized to $\Gamma(z)$)
- `Papers.arxiv_1001_3400.qBernsteinInterp_eq_tsum`,
  `Papers.arxiv_1001_3400.qBernsteinInterp_neg_nat_eq_tsum`:
  double-series formula Eq. (5.1) and its corrected specialization at $z = -n$
- `Papers.arxiv_1001_3400.tendsto_qBernsteinInterp_one`,
  `Papers.arxiv_1001_3400.tendsto_norm_classicalBernsteinInterp_one_left`:
  classical limit $S_q(z, k; x) \to S(z, k; x)$ as $q \to 1$ and blowup
  $\|S(z, k; x)\| \to \infty$ as $x \to 1^-$ for $\mathrm{Re}(z) > 0$
- `Papers.arxiv_1001_3400.iteratedDeriv_classicalBernsteinInterp_ne_one`,
  `Papers.arxiv_1001_3400.iteratedDeriv_classicalBernsteinInterp`:
  $m$-th $z$-derivative formula Eq. (5.2) for $x \neq 1$ and $x < 1$
- `Papers.arxiv_1001_3400.qBernsteinInterp_neg_nat`,
  `Papers.arxiv_1001_3400.classicalBernsteinInterp_neg_nat`,
  `Papers.arxiv_1001_3400.tendsto_qBernsteinInterp_neg_nat_one`,
  `Papers.arxiv_1001_3400.iteratedDeriv_classicalBernsteinInterp_neg_nat`:
  Section 5, Theorem 4, Remark 3, and Corollary 3 interpolating $Y_{n+k}(k; x; q)$ and
  $B_{k, n+k}(x)$ at negative integers

## Source correspondence

- `main.tex` (`arXiv:1001.3400v1`), Section 5 (Mellin integral line 599 with printed $\Gamma(s)$
  normalized to $\Gamma(z)$, Definition 1 / Eq. (5.1), Eq. (5.2), Theorem 4, Remark 3,
  Corollary 3); see `README.md#formalization-notes` for details on normalization, convergence
  domains, and repaired formulas.
-/

public section

namespace Papers.arxiv_1001_3400

open Filter MeasureTheory Set Topology

/-! ### 1. Interpolation functions and basic properties -/

section InterpolationDefs

/-- The ($q$-) Bernstein type interpolation function
$S_q(z, k; x) = \frac{(-1)^k}{k!} [x]_q^k [1-x]_q^{-z}$ (Section 5, Definition 1, Eq. (5.1)). -/
noncomputable def qBernsteinInterp (q : ℝ) (z : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (Real.qBracket q x : ℂ) ^ k *
    (Real.qBracket q (1 - x) : ℂ) ^ (-z)

/-- Definitional unfolding of `qBernsteinInterp`. -/
theorem qBernsteinInterp_def (q : ℝ) (z : ℂ) (k : ℕ) (x : ℝ) :
    qBernsteinInterp q z k x =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (Real.qBracket q x : ℂ) ^ k *
        (Real.qBracket q (1 - x) : ℂ) ^ (-z) := by
  rw [qBernsteinInterp]

/-- The classical ($q = 1$) Bernstein interpolation function
$S(z, k; x) = \frac{(-1)^k}{k!} x^k (1-x)^{-z}$ (Section 5, line 625). -/
noncomputable def classicalBernsteinInterp (z : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (x : ℂ) ^ k * ((1 - x : ℝ) : ℂ) ^ (-z)

/-- Definitional unfolding of `classicalBernsteinInterp`. -/
theorem classicalBernsteinInterp_def (z : ℂ) (k : ℕ) (x : ℝ) :
    classicalBernsteinInterp z k x =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (x : ℂ) ^ k * ((1 - x : ℝ) : ℂ) ^ (-z) := by
  rw [classicalBernsteinInterp]

/-- Specialization $S_1(z, k; x) = S(z, k; x)$ at $q = 1$. -/
@[simp, grind =]
theorem qBernsteinInterp_one_left (z : ℂ) (k : ℕ) (x : ℝ) :
    qBernsteinInterp 1 z k x = classicalBernsteinInterp z k x := by
  simp [qBernsteinInterp_def, classicalBernsteinInterp_def]

end InterpolationDefs

/-! ### 2. Mellin transform derivation (Section 5, line 599) -/

section MellinDerivation

private lemma qBracket_pos_of_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    0 < Real.qBracket q x := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · rw [Real.qBracket_def, ite_eq_right hq1.ne]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq.le hq1 hx)) (sub_pos.mpr hq1)
  · simpa [Real.qBracket_one_left] using hx
  · rw [Real.qBracket_def, ite_eq_right hq1.ne']
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow hq1 hx)) (sub_neg.mpr hq1)

private lemma hasMellin_exp_neg {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) z (Complex.Gamma z) := by
  refine ⟨?_, ?_⟩
  · have hconv := Complex.GammaIntegral_convergent hz
    refine hconv.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_comm]
  · rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, mul_comm]

/-- Mellin transform identity for $F_{k,q}(-t, x)$ (Section 5, line 599, with $\Gamma(s)$
normalized to $\Gamma(z)$): for $q > 0$, $x < 1$, and $\mathrm{Re}(z) > 0$,
$\mathrm{mellin}(t \mapsto F_{k,q}(-t, x))(z - k) = \Gamma(z) S_q(z, k; x)$. -/
theorem hasMellin_qBernsteinGenFun_neg {q x : ℝ} (hq : 0 < q) (hx : x < 1) {z : ℂ}
    (hz : 0 < z.re) (k : ℕ) :
    HasMellin (fun t : ℝ ↦ (qBernsteinGenFun k q (-t) x : ℂ)) (z - k)
      (Complex.Gamma z * qBernsteinInterp q z k x) := by
  set a : ℝ := Real.qBracket q (1 - x)
  have ha : 0 < a := qBracket_pos_of_pos hq (sub_pos.mpr hx)
  set c : ℂ := ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (Real.qBracket q x : ℂ) ^ k
  have hbase := hasMellin_exp_neg hz
  have hcomp_conv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ)) z := by
    simpa only [neg_mul] using
      (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := z) ha).mpr
        hbase.1
  have hcomp_val : mellin (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ)) z =
      (a : ℂ) ^ (-z) * Complex.Gamma z := by
    have hm := mellin_comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) z ha
    rw [hbase.2, smul_eq_mul] at hm
    simpa only [neg_mul] using hm
  have heqOn : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((z - (k : ℂ)) - 1) •
        (qBernsteinGenFun k q (-t) x : ℂ))
      (fun t : ℝ ↦ c * ((t : ℂ) ^ (z - 1) • (Real.exp (-(a * t)) : ℂ))) (Ioi 0) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [qBernsteinGenFun_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_neg, mul_neg]
    have hpow : (-((Real.qBracket q x : ℂ) * (t : ℂ))) ^ k =
        (-1 : ℂ) ^ k * (Real.qBracket q x : ℂ) ^ k * (t : ℂ) ^ (k : ℂ) := by
      have hneg :
          -((Real.qBracket q x : ℂ) * (t : ℂ)) =
            (-1 : ℂ) * (Real.qBracket q x : ℂ) * t := by
        ring
      rw [hneg, mul_pow, mul_pow, Complex.cpow_natCast]
    have hexp : (t : ℂ) ^ (z - (k : ℂ) - 1) * (t : ℂ) ^ (k : ℂ) = (t : ℂ) ^ (z - 1) := by
      rw [← Complex.cpow_add _ _ ht0]
      congr 1; ring
    rw [hpow]
    calc
      (t : ℂ) ^ (z - (k : ℂ) - 1) *
          ((-1 : ℂ) ^ k * (Real.qBracket q x : ℂ) ^ k * (t : ℂ) ^ (k : ℂ) / (k.factorial : ℂ) *
            (Real.exp (-(a * t)) : ℂ))
        = c * (((t : ℂ) ^ (z - (k : ℂ) - 1) * (t : ℂ) ^ (k : ℂ)) *
            (Real.exp (-(a * t)) : ℂ)) := by
          simp only [c]; ring
      _ = c * ((t : ℂ) ^ (z - 1) * (Real.exp (-(a * t)) : ℂ)) := by rw [hexp]
  refine ⟨?_, ?_⟩
  · refine Integrable.congr (hcomp_conv.smul c) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (heqOn ht).symm
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi heqOn, integral_const_mul]
    change c * mellin (fun t : ℝ ↦ (Real.exp (-(a * t)) : ℂ)) z = _
    rw [hcomp_val, qBernsteinInterp_def]
    simp only [c, a]
    ring

/-- Explicit Mellin-transform formula for $S_q(z, k; x)$ (Section 5, line 599):
$S_q(z, k; x) = \frac{1}{\Gamma(z)} \mathrm{mellin}(t \mapsto F_{k,q}(-t, x))(z - k)$. -/
theorem qBernsteinInterp_eq_mellin_div_gamma {q x : ℝ} (hq : 0 < q) (hx : x < 1) {z : ℂ}
    (hz : 0 < z.re) (k : ℕ) :
    qBernsteinInterp q z k x =
      (Complex.Gamma z)⁻¹ * mellin (fun t : ℝ ↦ (qBernsteinGenFun k q (-t) x : ℂ)) (z - k) := by
  have hm := (hasMellin_qBernsteinGenFun_neg hq hx hz k).2
  have hg : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  rw [hm, inv_mul_cancel_left₀ hg]

end MellinDerivation

/-! ### 3. Double-series identity, limits, derivatives, and negative-integer interpolation -/

section SeriesAndInterpolation

private lemma ring_choose_add_sub_one_complex (z : ℂ) (l : ℕ) :
    Ring.choose (z + (l : ℂ) - 1) l = (-1 : ℂ) ^ l * Ring.choose (-z) l := by
  rw [Ring.choose_neg, Int.negOnePow_def, Units.smul_def, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, zsmul_eq_mul]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h2 : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by rw [← mul_pow]; norm_num
  calc
    Ring.choose (z + (l : ℂ) - 1) l
      = ((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) * Ring.choose (z + (l : ℂ) - 1) l := by rw [h2, one_mul]
    _ = (-1 : ℂ) ^ l * ((-1 : ℂ) ^ l * Ring.choose (z + (l : ℂ) - 1) l) := by ring

private lemma hasSum_choose_add_sub_one_rpow {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : x < 1)
    (z : ℂ) :
    HasSum (fun l : ℕ ↦ Ring.choose (z + (l : ℂ) - 1) l * ((q ^ ((l : ℝ) * (1 - x)) : ℝ) : ℂ))
      (((1 - q ^ (1 - x) : ℝ) : ℂ) ^ (-z)) := by
  have hqx_pos : 0 < q ^ (1 - x) := Real.rpow_pos_of_pos hq0 (1 - x)
  have hqx_lt : q ^ (1 - x) < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hx)
  have hnorm : ‖-((q ^ (1 - x) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqx_pos]
    exact hqx_lt
  have hbin := Complex.hasSum_choose_mul_pow (-z) hnorm
  have hsub : (1 : ℂ) + -((q ^ (1 - x) : ℝ) : ℂ) = ((1 - q ^ (1 - x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub] at hbin
  refine hbin.congr_fun fun l ↦ ?_
  rw [ring_choose_add_sub_one_complex z l, neg_pow ((q ^ (1 - x) : ℝ) : ℂ) l,
    ← Complex.ofReal_pow, ← Real.rpow_mul_natCast hq0.le, mul_comm (1 - x) (l : ℝ)]
  ring

private lemma tsum_stirlingSecond_complex (k : ℕ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∑' m : ℕ, (Nat.stirlingSecond m k : ℂ) * ((x * Real.log q : ℝ) : ℂ) ^ m /
        (m.factorial : ℂ)) =
      (-1 : ℂ) ^ k * ((1 - q ^ x : ℝ) : ℂ) ^ k / (k.factorial : ℂ) := by
  have hs := (Complex.hasSum_stirlingSecond_div_factorial k ((x * Real.log q : ℝ) : ℂ)).tsum_eq
  rw [hs, ← Complex.ofReal_exp, mul_comm x (Real.log q), ← Real.rpow_def_of_pos hq]
  have hpow : ((q ^ x : ℝ) : ℂ) - 1 = (-1 : ℂ) * ((1 - q ^ x : ℝ) : ℂ) := by push_cast; ring
  rw [hpow, mul_pow]

/-- Double-series formula for $S_q(z, k; x)$ (Section 5, Definition 1, Eq. (5.1)) for
$0 < q < 1$, $x < 1$, $z \in \mathbb{C}$, and $k \in \mathbb{N}$. -/
theorem qBernsteinInterp_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : x < 1)
    (z : ℂ) (k : ℕ) :
    qBernsteinInterp q z k x =
      ((1 - q : ℝ) : ℂ) ^ (z - (k : ℂ)) *
        (∑' m : ℕ, (Nat.stirlingSecond m k : ℂ) * ((x * Real.log q : ℝ) : ℂ) ^ m /
          (m.factorial : ℂ)) *
        (∑' l : ℕ, Ring.choose (z + (l : ℂ) - 1) l * ((q ^ ((l : ℝ) * (1 - x)) : ℝ) : ℂ)) := by
  have hqne1 : q ≠ 1 := hq1.ne
  have h1qpos : 0 < 1 - q := sub_pos.mpr hq1
  have h1qxpos : 0 < 1 - q ^ (1 - x) :=
    sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hx))
  have h1qC : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1qpos.ne'
  rw [qBernsteinInterp_def, tsum_stirlingSecond_complex k hq0 x,
    (hasSum_choose_add_sub_one_rpow hq0 hq1 hx z).tsum_eq]
  rw [Real.qBracket_def, ite_eq_right hqne1, Real.qBracket_def, ite_eq_right hqne1]
  have hpow_split : ((1 - q : ℝ) : ℂ) ^ (z - (k : ℂ)) =
      ((1 - q : ℝ) : ℂ) ^ z / ((1 - q : ℝ) : ℂ) ^ k := by
    rw [Complex.cpow_sub _ _ h1qC, Complex.cpow_natCast]
  have hcpow_div : (((1 - q ^ (1 - x)) / (1 - q) : ℝ) : ℂ) ^ (-z) =
      ((1 - q : ℝ) : ℂ) ^ z * ((1 - q ^ (1 - x) : ℝ) : ℂ) ^ (-z) := by
    have hdiv_pos : 0 < (1 - q ^ (1 - x)) / (1 - q) := div_pos h1qxpos h1qpos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
      Complex.cpow_def_of_ne_zero h1qC,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1qxpos.ne'),
      ← Complex.ofReal_log hdiv_pos.le, ← Complex.ofReal_log h1qpos.le,
      ← Complex.ofReal_log h1qxpos.le, Real.log_div h1qxpos.ne' h1qpos.ne',
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hpow_split, hcpow_div, Complex.ofReal_div, div_pow]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1qk : ((1 - q : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero k h1qC
  field_simp [hk0, h1qk]

/-- Repaired negative-integer double-series formula (Section 5, line 640, with prefactor
$(1 - q)^{-(n + k)}$ restored in place of $(1 - q)^{-n}$). -/
theorem qBernsteinInterp_neg_nat_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : x < 1)
    (n k : ℕ) :
    qBernsteinInterp q (-(n : ℂ)) k x =
      (((1 - q : ℝ) : ℂ) ^ (n + k))⁻¹ *
        (∑' m : ℕ, (Nat.stirlingSecond m k : ℂ) * ((x * Real.log q : ℝ) : ℂ) ^ m /
          (m.factorial : ℂ)) *
        (∑' l : ℕ, Ring.choose (-(n : ℂ) + (l : ℂ) - 1) l *
          ((q ^ ((l : ℝ) * (1 - x)) : ℝ) : ℂ)) := by
  rw [qBernsteinInterp_eq_tsum hq0 hq1 hx (-(n : ℂ)) k]
  have h1qpos : 0 < 1 - q := sub_pos.mpr hq1
  have h1qC : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1qpos.ne'
  have hexp : ((1 - q : ℝ) : ℂ) ^ (-(n : ℂ) - (k : ℂ)) = (((1 - q : ℝ) : ℂ) ^ (n + k))⁻¹ := by
    have hsub : -(n : ℂ) - (k : ℂ) = -((n + k : ℕ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hexp]

private lemma tendsto_qBracket_one_interp (x : ℝ) :
    Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhds 1) (nhds x) := by
  have h1 := tendsto_qBernsteinType_one 1 1 x
  simpa [qBernsteinType_self, classicalBernstein_eq_choose] using h1

/-- Classical limit $\lim_{q \to 1} S_q(z, k; x) = S(z, k; x)$ for $x < 1$
(Section 5, lines 622–626). -/
theorem tendsto_qBernsteinInterp_one {x : ℝ} (hx : x < 1) (z : ℂ) (k : ℕ) :
    Tendsto (fun q : ℝ ↦ qBernsteinInterp q z k x) (nhds 1)
      (nhds (classicalBernsteinInterp z k x)) := by
  have hfn : (fun q : ℝ ↦ qBernsteinInterp q z k x) = fun q ↦
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (Real.qBracket q x : ℂ) ^ k *
        (Real.qBracket q (1 - x) : ℂ) ^ (-z) := by
    ext q; exact qBernsteinInterp_def q z k x
  rw [hfn, classicalBernsteinInterp_def]
  have h1 : Tendsto (fun q : ℝ ↦ (Real.qBracket q x : ℂ) ^ k) (nhds 1) (nhds ((x : ℂ) ^ k)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_one_interp x)).pow k
  have h2 : Tendsto (fun q : ℝ ↦ (Real.qBracket q (1 - x) : ℂ) ^ (-z)) (nhds 1)
      (nhds (((1 - x : ℝ) : ℂ) ^ (-z))) := by
    have hlim : Tendsto (fun q : ℝ ↦ (Real.qBracket q (1 - x) : ℂ)) (nhds 1)
        (nhds ((1 - x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_one_interp (1 - x))
    have hslit : ((1 - x : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp [sub_pos.mpr hx])
    have hcont : ContinuousAt (fun w : ℂ ↦ w ^ (-z)) ((1 - x : ℝ) : ℂ) :=
      continuousAt_cpow_const hslit
    exact hcont.tendsto.comp hlim
  exact (tendsto_const_nhds.mul h1).mul h2

/-- Pole/blowup at $x = 1$ (Section 5, lines 627–630): for $\mathrm{Re}(z) > 0$,
$\|S(z, k; x)\| \to +\infty$ as $x \to 1^-$. -/
theorem tendsto_norm_classicalBernsteinInterp_one_left {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ ‖classicalBernsteinInterp z k x‖) (nhdsWithin 1 (Iio 1)) atTop := by
  have hnorm : ∀ᶠ x in nhdsWithin (1 : ℝ) (Iio 1),
      ‖classicalBernsteinInterp z k x‖ =
        ((x ^ k / (k.factorial : ℝ)) * (1 - x) ^ (-z.re)) := by
    have hpos : Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
      Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hpos] with x hx
    rw [classicalBernsteinInterp_def, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx.1]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h1x, Complex.neg_re]
    ring
  refine Tendsto.congr' (hnorm.mono fun _ h ↦ h.symm) ?_
  have hcoeff : Tendsto (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ)) (nhdsWithin 1 (Iio 1))
      (nhds (1 / (k.factorial : ℝ))) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ)) (nhds 1)
        (nhds ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
      ((continuous_pow k).div_const (k.factorial : ℝ)).continuousAt.tendsto
    simpa [one_pow] using h1.mono_left nhdsWithin_le_nhds
  have hpos_coeff : 0 < 1 / (k.factorial : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hblow : Tendsto (fun x : ℝ ↦ (1 - x) ^ (-z.re)) (nhdsWithin 1 (Iio 1)) atTop := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
        simpa [sub_self] using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr hx
    have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hrpow : Tendsto (fun y : ℝ ↦ y ^ z.re) atTop atTop :=
      tendsto_rpow_atTop hz
    have hcomp := (hrpow.comp hinv).comp hsub
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply]
    rw [Real.inv_rpow (sub_pos.mpr hx).le, ← Real.rpow_neg (sub_pos.mpr hx).le]
  exact Filter.Tendsto.pos_mul_atTop hpos_coeff hcoeff hblow

private lemma iteratedDeriv_const_mul_cexp (c a : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ c * Complex.exp (a * w)) z =
      a ^ m * (c * Complex.exp (a * z)) := by
  induction m generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv m (fun w : ℂ ↦ c * Complex.exp (a * w)) =
        fun w : ℂ ↦ a ^ m * (c * Complex.exp (a * w)) := by
      ext w; exact ih w
    rw [hfn]
    have hd : HasDerivAt (fun w : ℂ ↦ a ^ m * (c * Complex.exp (a * w)))
        (a ^ m * (c * (Complex.exp (a * z) * a))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
        simpa using (hasDerivAt_id z).const_mul a
      exact ((h1.cexp).const_mul c).const_mul (a ^ m)
    rw [hd.deriv, pow_succ]
    ring

/-- $m$-th $z$-derivative of the classical Bernstein interpolation function for all $x \neq 1$
(Section 5, Eq. (5.2), lines 631–636):
$\frac{\partial^m}{\partial z^m} S(z, k; x) = (-\log(1-x))^m S(z, k; x)$. -/
theorem iteratedDeriv_classicalBernsteinInterp_ne_one {x : ℝ} (hx : x ≠ 1) (k m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ classicalBernsteinInterp w k x) z =
      (-Complex.log ((1 - x : ℝ) : ℂ)) ^ m * classicalBernsteinInterp z k x := by
  have h1x : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr hx.symm
  set c : ℂ := ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * (x : ℂ) ^ k
  set a : ℂ := -Complex.log ((1 - x : ℝ) : ℂ)
  have hfn : (fun w : ℂ ↦ classicalBernsteinInterp w k x) =
      fun w : ℂ ↦ c * Complex.exp (a * w) := by
    ext w
    rw [classicalBernsteinInterp_def,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1x),
      show Complex.log ((1 - x : ℝ) : ℂ) * -w = a * w by simp only [a]; ring]
  have hz : classicalBernsteinInterp z k x = c * Complex.exp (a * z) := congrFun hfn z
  rw [hfn, iteratedDeriv_const_mul_cexp c a m z, ← hz]

/-- $m$-th $z$-derivative of the classical Bernstein interpolation function (Section 5,
Eq. (5.2), lines 631–636): for $x < 1$,
$\frac{\partial^m}{\partial z^m} S(z, k; x) = \log^m\bigl(\frac{1}{1-x}\bigr) S(z, k; x)$. -/
theorem iteratedDeriv_classicalBernsteinInterp {x : ℝ} (hx : x < 1) (k m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ classicalBernsteinInterp w k x) z =
      ((Real.log (1 / (1 - x)) : ℝ) : ℂ) ^ m * classicalBernsteinInterp z k x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  rw [iteratedDeriv_classicalBernsteinInterp_ne_one hx.ne k m z, ← Complex.ofReal_log h1x.le,
    ← Complex.ofReal_neg, ← Real.log_inv, ← one_div]

/-- Section 5, Theorem 4 (lines 651–656):
$S_q(-n, k; x) = \frac{(-1)^k n!}{(n+k)!} Y_{n+k}(k; x; q)$, holding for all $n, k \in \mathbb{N}$
and $q, x \in \mathbb{R}$. -/
theorem qBernsteinInterp_neg_nat (q : ℝ) (n k : ℕ) (x : ℝ) :
    qBernsteinInterp q (-(n : ℂ)) k x =
      ((-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        (qBernsteinType (n + k) k q x : ℂ) := by
  rw [qBernsteinInterp_def, qBernsteinType_add, neg_neg, Complex.cpow_natCast]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  have hch : (((n + k).choose k : ℕ) : ℂ) * (k.factorial : ℂ) * (n.factorial : ℂ) =
      ((n + k).factorial : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hcoeff : (1 : ℂ) / (k.factorial : ℂ) =
      ((n.factorial : ℂ) / ((n + k).factorial : ℂ)) * (((n + k).choose k : ℕ) : ℂ) := by
    field_simp [hk0, hnk0]
    rw [← hch]
    ring
  calc
    (-1 : ℂ) ^ k / (k.factorial : ℂ) * (Real.qBracket q x : ℂ) ^ k *
        (Real.qBracket q (1 - x) : ℂ) ^ n
      = (-1 : ℂ) ^ k * ((1 : ℂ) / (k.factorial : ℂ)) * (Real.qBracket q x : ℂ) ^ k *
          (Real.qBracket q (1 - x) : ℂ) ^ n := by ring
    _ = (-1 : ℂ) ^ k *
          (((n.factorial : ℂ) / ((n + k).factorial : ℂ)) * (((n + k).choose k : ℕ) : ℂ)) *
          (Real.qBracket q x : ℂ) ^ k * (Real.qBracket q (1 - x) : ℂ) ^ n := by rw [hcoeff]
    _ = (-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ) *
          ((((n + k).choose k : ℕ) : ℂ) * (Real.qBracket q x : ℂ) ^ k *
            (Real.qBracket q (1 - x) : ℂ) ^ n) := by ring

/-- Classical $q = 1$ specialization of Section 5, Theorem 4 and Remark 3 (line 662):
$S(-n, k; x) = \frac{(-1)^k n!}{(n+k)!} B_{k, n+k}(x)$. -/
theorem classicalBernsteinInterp_neg_nat (n k : ℕ) (x : ℝ) :
    classicalBernsteinInterp (-(n : ℂ)) k x =
      ((-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        (classicalBernstein (n + k) k x : ℂ) := by
  simpa only [qBernsteinInterp_one_left, qBernsteinType_one_left] using
    qBernsteinInterp_neg_nat 1 n k x

/-- Section 5, Remark 3 (lines 658–663):
$\lim_{q \to 1} S_q(-n, k; x) = S(-n, k; x) = \frac{(-1)^k n!}{(n+k)!} B_{k, n+k}(x)$
for $x < 1$. -/
theorem tendsto_qBernsteinInterp_neg_nat_one {x : ℝ} (hx : x < 1) (n k : ℕ) :
    Tendsto (fun q : ℝ ↦ qBernsteinInterp q (-(n : ℂ)) k x) (nhds 1)
      (nhds (((-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        (classicalBernstein (n + k) k x : ℂ))) := by
  rw [← classicalBernsteinInterp_neg_nat n k x]
  exact tendsto_qBernsteinInterp_one hx (-(n : ℂ)) k

/-- Section 5, Corollary 3 (lines 674–680): for $x < 1$,
$\frac{\partial^m}{\partial z^m} S(-n, k; x) =
\frac{(-1)^k n!}{(n+k)!} B_{k, n+k}(x) \log^m\bigl(\frac{1}{1-x}\bigr)$. -/
theorem iteratedDeriv_classicalBernsteinInterp_neg_nat {x : ℝ} (hx : x < 1) (n k m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ classicalBernsteinInterp w k x) (-(n : ℂ)) =
      ((-1 : ℂ) ^ k * (n.factorial : ℂ) / ((n + k).factorial : ℂ)) *
        (classicalBernstein (n + k) k x : ℂ) * ((Real.log (1 / (1 - x)) : ℝ) : ℂ) ^ m := by
  rw [iteratedDeriv_classicalBernsteinInterp hx k m (-(n : ℂ)),
    classicalBernsteinInterp_neg_nat n k x, mul_comm]

end SeriesAndInterpolation

end Papers.arxiv_1001_3400
