module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilmaz Simsek, "Construction a new
   generating function of Bernstein type polynomials", arXiv:1010.3711 (v1),
   https://arxiv.org/abs/1010.3711, DOI: https://doi.org/10.1016/j.amc.2011.01.074. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_1010_3711.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Papers.arxiv_1010_3711.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Mellin Transform and Analytic Interpolation of Bernstein-Type Polynomials

This module formalizes Section 4 of Yilmaz Simsek, *Construction a new generating function of
Bernstein type polynomials* (`arXiv:1010.3711v1`), under standard Lean axioms. It establishes:
- convergence and explicit evaluation of the Mellin transform of $\mathcal{F}(-t, b, s : x)$,
- agreement of the Gamma-ratio formula $\mathfrak{B}(z, bs; x)$ with its entire analytic
  continuation `simsekInterp` away from the poles of $\Gamma$,
- the Beta-integral representation of $\mathfrak{B}(z, bs; x)$ and blow-up as $x \to 1^-$,
- the residue limit of $\Gamma(z)$ at negative integers $z = -n$, the corresponding limit of
  $\mathfrak{B}(z, bs; x)$ yielding $\mathfrak{S}_n(bs, x)$, the exact evaluation of the entire
  interpolation function at $z = -n$ for all $x \in \mathbb{R}$, and its $s = 1$ reduction to the
  classical Bernstein polynomials.

## Main declarations

- `Papers.arxiv_1010_3711.mellinConvergent_generatingFun_neg`,
  `Papers.arxiv_1010_3711.mellin_generatingFun_neg_eq_simsekInterpGamma`:
  Mellin transform convergence and evaluation yielding $\mathfrak{B}(z, bs; x)$
- `Papers.arxiv_1010_3711.simsekInterp_eq_simsekInterpGamma`,
  `Papers.arxiv_1010_3711.simsekInterp_eq_simsekInterpGamma_of_re_pos`,
  `Papers.arxiv_1010_3711.differentiable_simsekInterp`:
  agreement on $\mathbb{C} \setminus (-\mathbb{N})$ and entirety of the continuation
- `Papers.arxiv_1010_3711.simsekInterpGamma_eq_betaIntegral`,
  `Papers.arxiv_1010_3711.tendsto_norm_simsekInterpGamma_atTop_one`:
  Euler Beta-function form and singularity as $x \to 1^-$
- `Papers.arxiv_1010_3711.tendsto_add_nat_mul_Gamma_neg_nat`,
  `Papers.arxiv_1010_3711.tendsto_simsekInterpGamma_neg_nat`,
  `Papers.arxiv_1010_3711.simsekInterp_neg_nat`,
  `Papers.arxiv_1010_3711.simsekInterp_neg_nat_s_one`:
  residue limit at $z = -n$, interpolation of $\mathfrak{S}_n(bs, x)$, and $s = 1$ Bernstein
  specialization

## Source correspondence

- `main.tex` (`arXiv:1010.3711v1`), Section 4:
  - `main.tex:388-395`: `mellinConvergent_generatingFun_neg`,
    `mellin_generatingFun_neg_eq_simsekInterpGamma`
  - `main.tex:397-404` (Definition 1, Eq. (4.1)):
    `simsekInterp_eq_simsekInterpGamma`, `simsekInterp_eq_simsekInterpGamma_of_re_pos`,
    `differentiable_simsekInterp`
  - `main.tex:406-415` (Remark 4): `simsekInterpGamma_eq_betaIntegral`,
    `tendsto_norm_simsekInterpGamma_atTop_one`
  - `main.tex:417-438` (Theorem 6): `tendsto_add_nat_mul_Gamma_neg_nat`,
    `tendsto_simsekInterpGamma_neg_nat`, `simsekInterp_neg_nat`, `simsekInterp_neg_nat_s_one`
-/

public section

namespace Papers.arxiv_1010_3711

/-! ### 1. Mellin transform evaluation -/

private lemma generatingFun_neg_real (b s : ℕ) (x t : ℝ) :
    generatingFun (-(t : ℂ)) b s x =
      ((-1 : ℂ) ^ (b * s) * (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
        ((b * s).factorial : ℂ)) •
        ((t : ℂ) ^ ((b * s : ℕ) : ℂ) • (Real.exp (-((1 - x) * t)) : ℂ)) := by
  rw [generatingFun_def, Complex.cpow_natCast, smul_eq_mul, smul_eq_mul]
  have h2 := two_pow_mul_div_two_pow_eq_zpow_complex b s (-(t : ℂ))
  have hneg : (-(t : ℂ)) ^ (b * s) = (-1 : ℂ) ^ (b * s) * (t : ℂ) ^ (b * s) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hexp : Complex.exp (-(t : ℂ) * (1 - (x : ℂ))) = (Real.exp (-((1 - x) * t)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp]
  calc
    (2 : ℂ) ^ b * (x : ℂ) ^ (b * s) * (-(t : ℂ) / 2) ^ (b * s) *
        (Real.exp (-((1 - x) * t)) : ℂ) / ((b * s).factorial : ℂ)
      = ((2 : ℂ) ^ b * (-(t : ℂ) / 2) ^ (b * s)) * (x : ℂ) ^ (b * s) *
          (Real.exp (-((1 - x) * t)) : ℂ) / ((b * s).factorial : ℂ) := by ring
    _ = ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (-(t : ℂ)) ^ (b * s)) * (x : ℂ) ^ (b * s) *
          (Real.exp (-((1 - x) * t)) : ℂ) / ((b * s).factorial : ℂ) := by rw [h2]
    _ = ((-1 : ℂ) ^ (b * s) * (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
          ((b * s).factorial : ℂ)) *
          ((t : ℂ) ^ (b * s) * (Real.exp (-((1 - x) * t)) : ℂ)) := by
        rw [hneg]
        ring

private lemma mellinConvergent_exp_neg {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) w := by
  have h := Complex.GammaIntegral_convergent hw
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

private lemma re_add_nat_pos {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    0 < (z + (k : ℂ)).re := by
  rw [Complex.add_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- For $\mathrm{Re}(z) > 0$ and $x < 1$, the Mellin integral of
$t \mapsto \mathcal{F}(-t, b, s : x)$ converges absolutely on $(0, \infty)$. -/
theorem mellinConvergent_generatingFun_neg {z : ℂ} (hz : 0 < z.re) (b s : ℕ) {x : ℝ}
    (hx : x < 1) :
    MellinConvergent (fun t : ℝ ↦ generatingFun (-(t : ℂ)) b s x) z := by
  have hfn : (fun t : ℝ ↦ generatingFun (-(t : ℂ)) b s x) =
      fun t : ℝ ↦
        ((-1 : ℂ) ^ (b * s) * (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
          ((b * s).factorial : ℂ)) •
          ((t : ℂ) ^ ((b * s : ℕ) : ℂ) • (Real.exp (-((1 - x) * t)) : ℂ)) :=
    funext (generatingFun_neg_real b s x)
  rw [hfn]
  have h1 : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (z + ((b * s : ℕ) : ℂ)) :=
    mellinConvergent_exp_neg (re_add_nat_pos hz (b * s))
  have h2 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-((1 - x) * t)) : ℂ))
      (z + ((b * s : ℕ) : ℂ)) :=
    (MellinConvergent.comp_mul_left (f := fun u : ℝ ↦ (Real.exp (-u) : ℂ))
      (sub_pos.mpr hx)).mpr h1
  have h3 : MellinConvergent
      (fun t : ℝ ↦ (t : ℂ) ^ ((b * s : ℕ) : ℂ) • (Real.exp (-((1 - x) * t)) : ℂ)) z :=
    (MellinConvergent.cpow_smul (f := fun t : ℝ ↦ (Real.exp (-((1 - x) * t)) : ℂ))).mpr h2
  exact h3.const_smul _

/-- For $\mathrm{Re}(z) > 0$ and $x < 1$, the normalized Mellin transform
$\Gamma(z)^{-1} \int_0^\infty t^{z - 1} \mathcal{F}(-t, b, s : x)\,dt$ equals the Gamma-ratio
interpolation function $\mathfrak{B}(z, bs; x)$. -/
theorem mellin_generatingFun_neg_eq_simsekInterpGamma {z : ℂ} (hz : 0 < z.re) (b s : ℕ)
    {x : ℝ} (hx : x < 1) :
    (Complex.Gamma z)⁻¹ * mellin (fun t : ℝ ↦ generatingFun (-(t : ℂ)) b s x) z =
      simsekInterpGamma z b s x := by
  have hfn : (fun t : ℝ ↦ generatingFun (-(t : ℂ)) b s x) =
      fun t : ℝ ↦
        ((-1 : ℂ) ^ (b * s) * (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
          ((b * s).factorial : ℂ)) •
          ((t : ℂ) ^ ((b * s : ℕ) : ℂ) • (Real.exp (-((1 - x) * t)) : ℂ)) :=
    funext (generatingFun_neg_real b s x)
  rw [hfn, mellin_const_smul, mellin_cpow_smul,
    mellin_comp_mul_left (f := fun u : ℝ ↦ (Real.exp (-u) : ℂ)) _ (sub_pos.mpr hx)]
  have hw : 0 < (z + ((b * s : ℕ) : ℂ)).re := re_add_nat_pos hz (b * s)
  have hmellin : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (z + ((b * s : ℕ) : ℂ)) =
      Complex.Gamma (z + ((b * s : ℕ) : ℂ)) := by
    rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hw]
  rw [hmellin, simsekInterpGamma_def]
  have hfac : ((b * s).factorial : ℂ) = Complex.Gamma (((b * s : ℕ) : ℂ) + 1) :=
    (Complex.Gamma_nat_eq_factorial (b * s)).symm
  have h1x : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; ring
  have hbs : ((b * s : ℕ) : ℂ) = (b * s : ℂ) := Nat.cast_mul b s
  rw [hfac, h1x, hbs, Complex.cpow_neg]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-! ### 2. Analytic continuation and entirety of the interpolation function -/

/-- Away from the non-positive integers $z \in -\mathbb{N}$ and for $x \neq 1$, the entire
interpolation function `simsekInterp` agrees with the Gamma-ratio formula `simsekInterpGamma`. -/
theorem simsekInterp_eq_simsekInterpGamma {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) (b s : ℕ)
    {x : ℝ} (hx : x ≠ 1) :
    simsekInterp z b s x = simsekInterpGamma z b s x := by
  have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
  have hcpow : (1 - (x : ℂ)) ^ (-(z + (b * s : ℂ))) =
      ((1 - (x : ℂ)) ^ (z + (b * s : ℂ)))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero h1x, mul_neg,
      Complex.exp_neg]
  have hpoch : (ascPochhammer ℂ (b * s)).eval z =
      Complex.Gamma (z + (b * s : ℂ)) / Complex.Gamma z := by
    have h := (Complex.Gamma_add_nat_div_Gamma_eq (n := b * s) z hz).symm
    simpa [Nat.cast_mul] using h
  have hfac : ((b * s).factorial : ℂ) = Complex.Gamma ((b * s : ℂ) + 1) := by
    have h := (Complex.Gamma_nat_eq_factorial (b * s)).symm
    simpa [Nat.cast_mul] using h
  rw [simsekInterp_def, simsekInterpGamma_def, hcpow, hpoch, hfac]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- On the open right half-plane $\mathrm{Re}(z) > 0$ and for $x \neq 1$, `simsekInterp`
coincides with `simsekInterpGamma`. -/
theorem simsekInterp_eq_simsekInterpGamma_of_re_pos {z : ℂ} (hz : 0 < z.re) (b s : ℕ)
    {x : ℝ} (hx : x ≠ 1) :
    simsekInterp z b s x = simsekInterpGamma z b s x := by
  refine simsekInterp_eq_simsekInterpGamma (fun k hzk ↦ ?_) b s hx
  have hre : z.re = -(k : ℝ) := by simpa using congrArg Complex.re hzk
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma differentiable_eval_poly (p : Polynomial ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    fun_prop
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

/-- For every $x \neq 1$, the interpolation function $z \mapsto \mathfrak{B}(z, bs; x)$ given by
`simsekInterp` is entire on $\mathbb{C}$. -/
theorem differentiable_simsekInterp (b s : ℕ) {x : ℝ} (hx : x ≠ 1) :
    Differentiable ℂ (fun z : ℂ ↦ simsekInterp z b s x) := by
  have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
  have hfn : (fun z : ℂ ↦ simsekInterp z b s x) =
      fun z : ℂ ↦
        (-1 : ℂ) ^ (b * s) *
          ((ascPochhammer ℂ (b * s)).eval z / ((b * s).factorial : ℂ)) *
          ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) *
            Complex.exp (Complex.log (1 - (x : ℂ)) * (-(z + (b * s : ℂ))))) := by
    funext z
    rw [simsekInterp_def, Complex.cpow_def_of_ne_zero h1x]
  rw [hfn]
  have hpoly : Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ (b * s)).eval z) :=
    differentiable_eval_poly (ascPochhammer ℂ (b * s))
  have hexp : Differentiable ℂ
      (fun z : ℂ ↦ Complex.exp (Complex.log (1 - (x : ℂ)) * (-(z + (b * s : ℂ))))) :=
    ((differentiable_id.add (differentiable_const _)).neg.const_mul _).cexp
  exact ((differentiable_const _).mul (hpoly.div_const _)).mul
    ((differentiable_const _).mul hexp)

/-! ### 3. Beta-function representation and singularity at $x = 1$ -/

/-- For $\mathrm{Re}(z) > 0$, $bs \ge 1$, and $x \neq 1$, the interpolation function admits
the Euler Beta-integral form
$\mathfrak{B}(z, bs; x) = \frac{(-1)^{bs} 2^{b(1-s)} x^{bs}}{bs \, B(z, bs) (1 - x)^{z + bs}}$. -/
theorem simsekInterpGamma_eq_betaIntegral {z : ℂ} (hz : 0 < z.re) {b s : ℕ} (hbs : 1 ≤ b * s)
    {x : ℝ} (hx : x ≠ 1) :
    simsekInterpGamma z b s x =
      (-1 : ℂ) ^ (b * s) * (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
        (((b * s : ℕ) : ℂ) * Complex.betaIntegral z (b * s : ℂ) *
          (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) := by
  have hbs_pos : (0 : ℝ) < ((b * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbs_re : 0 < (b * s : ℂ).re := by
    have : (b * s : ℂ).re = ((b * s : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      simp
    linarith
  have hbs_ne : (b * s : ℂ) ≠ 0 := by
    have h0 : ((b * s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_mul] using h0
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div z (b * s : ℂ) hz hbs_re
  have hGadd : Complex.Gamma ((b * s : ℂ) + 1) = (b * s : ℂ) * Complex.Gamma (b * s : ℂ) :=
    Complex.Gamma_add_one (b * s : ℂ) hbs_ne
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hGbs : Complex.Gamma (b * s : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hbs_re
  have hGzbs : Complex.Gamma (z + (b * s : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    rw [Complex.add_re]
    linarith
  have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
  have hcpow_ne : (1 - (x : ℂ)) ^ (z + (b * s : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1x]
    exact Complex.exp_ne_zero _
  rw [simsekInterpGamma_def, hbeta, hGadd, Nat.cast_mul]
  field_simp [hbs_ne, hGz, hGbs, hGzbs, hcpow_ne]

/-- For $\mathrm{Re}(z) > 0$ and arbitrary $b, s \in \mathbb{N}$, the modulus
$\|\mathfrak{B}(z, bs; x)\|$ diverges to $+\infty$ as $x \to 1^-$. -/
theorem tendsto_norm_simsekInterpGamma_atTop_one {z : ℂ} (hz : 0 < z.re) (b s : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ ‖simsekInterpGamma z b s x‖)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  set c : ℂ :=
    (-1 : ℂ) ^ (b * s) *
      (Complex.Gamma (z + (b * s : ℂ)) /
        (Complex.Gamma ((b * s : ℂ) + 1) * Complex.Gamma z)) *
      (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ)))
  have hzbs_re : 0 < (z + (b * s : ℂ)).re := by
    have h := re_add_nat_pos hz (b * s)
    simpa [Nat.cast_mul] using h
  have hbs1_re : 0 < ((b * s : ℂ) + 1).re := by
    have : ((b * s : ℂ) + 1).re = ((b * s : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_mul]
      simp
    linarith [Nat.cast_nonneg (α := ℝ) (b * s)]
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
      (zpow_ne_zero _ (by norm_num))
    exact div_ne_zero (Complex.Gamma_ne_zero_of_re_pos hzbs_re)
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hbs1_re)
        (Complex.Gamma_ne_zero_of_re_pos hz))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hpref : Filter.Tendsto (fun x : ℝ ↦ ‖c‖ * |x| ^ (b * s))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ‖c‖) := by
    have hcont : Continuous (fun x : ℝ ↦ ‖c‖ * |x| ^ (b * s)) := by fun_prop
    have ht := hcont.continuousAt (x := 1).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using ht
  have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - x)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Filter.Tendsto (fun x : ℝ ↦ 1 - x) (nhds 1) (nhds (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa using ht.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx
  have hrpow : Filter.Tendsto (fun u : ℝ ↦ u ^ (z + (b * s : ℂ)).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun u : ℝ ↦ u ^ (z + (b * s : ℂ)).re) :=
        Real.continuous_rpow_const (le_of_lt hzbs_re)
      have ht := hcont.continuousAt (x := 0).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [Real.zero_rpow (ne_of_gt hzbs_re)] at ht
      exact ht
    · exact eventually_nhdsWithin_of_forall fun u hu ↦ Real.rpow_pos_of_pos hu _
  have hinv : Filter.Tendsto (fun x : ℝ ↦ ((1 - x) ^ (z + (b * s : ℂ)).re)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (hrpow.comp hsub)
  have hprod : Filter.Tendsto
      (fun x : ℝ ↦ (‖c‖ * |x| ^ (b * s)) * ((1 - x) ^ (z + (b * s : ℂ)).re)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop hc_pos hpref hinv
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  dsimp only
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx
  have hnorm_cpow : ‖(1 - (x : ℂ)) ^ (z + (b * s : ℂ))‖ = (1 - x) ^ (z + (b * s : ℂ)).re := by
    have hcast : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos h1x_pos]
  rw [simsekInterpGamma_def]
  have hfac : (-1 : ℂ) ^ (b * s) *
      (Complex.Gamma (z + (b * s : ℂ)) /
        (Complex.Gamma ((b * s : ℂ) + 1) * Complex.Gamma z)) *
      ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
        (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) =
      c * ((x : ℂ) ^ (b * s) / (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) := by
    simp only [c]
    ring
  rw [hfac]
  have hnorm : ‖c * ((x : ℂ) ^ (b * s) / (1 - (x : ℂ)) ^ (z + (b * s : ℂ)))‖ =
      ‖c‖ * (|x| ^ (b * s) / (1 - x) ^ (z + (b * s : ℂ)).re) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnorm_cpow]
  rw [hnorm, div_eq_mul_inv]
  ring

/-! ### 4. Gamma residue at negative integers and interpolation of $\mathfrak{S}_n(bs, x)$ -/

/-- Simple-pole residue of Euler's Gamma function at $z = -n$:
$\lim_{z \to -n} (z + n) \Gamma(z) = (-1)^n / n!$. -/
theorem tendsto_add_nat_mul_Gamma_neg_nat (n : ℕ) :
    Filter.Tendsto (fun z : ℂ ↦ (z + (n : ℂ)) * Complex.Gamma z)
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) (nhds ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hderiv := Complex.hasDerivAt_inv_Gamma_neg_nat n
  have hslope := hderiv.tendsto_slope
  have hL : (-1 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hinv := hslope.inv₀ hL
  have hlim : ((-1 : ℂ) ^ n * (n.factorial : ℂ))⁻¹ = (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
    have hsign : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    rw [mul_inv, hsign, div_eq_mul_inv]
  rw [hlim] at hinv
  refine hinv.congr fun z ↦ ?_
  simp only [slope_def_field, sub_neg_eq_add, Complex.Gamma_neg_nat_eq_zero, inv_zero, sub_zero,
    div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Taking $z \to -n$ ($z \neq -n$) in the Gamma-ratio formula $\mathfrak{B}(z, bs; x)$ for
$bs \le n$ and $x \neq 1$ recovers the Bernstein-type polynomial $\mathfrak{S}_n(bs, x)$ via the
residue of $\Gamma$ at $-n$ and $-(n - bs)$. -/
theorem tendsto_simsekInterpGamma_neg_nat {b n s : ℕ} (h : b * s ≤ n) {x : ℝ} (hx : x ≠ 1) :
    Filter.Tendsto (fun z : ℂ ↦ simsekInterpGamma z b s x)
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) (nhds (simsekPoly n b s x : ℂ)) := by
  set m : ℕ := n - b * s
  have hmn : m + b * s = n := Nat.sub_add_cancel h
  have hmnC : (m : ℂ) + (b * s : ℂ) = (n : ℂ) := by
    have : ((m + b * s : ℕ) : ℂ) = (n : ℂ) := congrArg Nat.cast hmn
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hshift : Filter.Tendsto (fun z : ℂ ↦ z + (b * s : ℂ))
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) (nhdsWithin (-(m : ℂ)) {-(m : ℂ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Filter.Tendsto (fun z : ℂ ↦ z + (b * s : ℂ))
          (nhds (-(n : ℂ))) (nhds (-(n : ℂ) + (b * s : ℂ))) :=
        (continuous_id.add continuous_const).continuousAt.tendsto
      have heq : -(n : ℂ) + (b * s : ℂ) = -(m : ℂ) := by linear_combination hmnC
      rw [heq] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun z hz heq ↦ hz ?_
      simp only [Set.mem_singleton_iff] at heq ⊢
      linear_combination heq - hmnC
  have hnum : Filter.Tendsto (fun z : ℂ ↦ (z + (n : ℂ)) * Complex.Gamma (z + (b * s : ℂ)))
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) (nhds ((-1 : ℂ) ^ m / (m.factorial : ℂ))) := by
    have hcomp := (tendsto_add_nat_mul_Gamma_neg_nat m).comp hshift
    refine hcomp.congr fun z ↦ ?_
    change ((z + (b * s : ℂ)) + (m : ℂ)) * Complex.Gamma (z + (b * s : ℂ)) =
      (z + (n : ℂ)) * Complex.Gamma (z + (b * s : ℂ))
    have : (z + (b * s : ℂ)) + (m : ℂ) = z + (n : ℂ) := by linear_combination hmnC
    rw [this]
  have hden := tendsto_add_nat_mul_Gamma_neg_nat n
  have hden_ne : (-1 : ℂ) ^ n / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hratio : Filter.Tendsto (fun z : ℂ ↦ Complex.Gamma (z + (b * s : ℂ)) / Complex.Gamma z)
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ)
      (nhds (((-1 : ℂ) ^ m / (m.factorial : ℂ)) / ((-1 : ℂ) ^ n / (n.factorial : ℂ)))) := by
    refine (hnum.div hden hden_ne).congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have hzn : z + (n : ℂ) ≠ 0 := by
      intro h0
      apply hz
      simp only [Set.mem_singleton_iff]
      linear_combination h0
    exact mul_div_mul_left _ _ hzn
  have h1x : (1 : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
  have hcpow_cont : Continuous (fun z : ℂ ↦ (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) := by
    have hfun : (fun z : ℂ ↦ (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) =
        fun z : ℂ ↦ Complex.exp (Complex.log (1 - (x : ℂ)) * (z + (b * s : ℂ))) := by
      funext z
      exact Complex.cpow_def_of_ne_zero h1x _
    rw [hfun]
    fun_prop
  have hcpow_tendsto : Filter.Tendsto (fun z : ℂ ↦ (1 - (x : ℂ)) ^ (z + (b * s : ℂ)))
      (nhdsWithin (-(n : ℂ)) {-(n : ℂ)}ᶜ) (nhds (((1 - (x : ℂ)) ^ m)⁻¹)) := by
    have ht := hcpow_cont.continuousAt (x := -(n : ℂ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ))
    have hval : (1 - (x : ℂ)) ^ (-(n : ℂ) + (b * s : ℂ)) = ((1 - (x : ℂ)) ^ m)⁻¹ := by
      have hexp : -(n : ℂ) + (b * s : ℂ) = -(m : ℂ) := by linear_combination hmnC
      rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]
    rwa [hval] at ht
  have hcpow_lim_ne : ((1 - (x : ℂ)) ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m h1x)
  have hleft :=
    (hratio.div_const (Complex.Gamma ((b * s : ℂ) + 1))).const_mul ((-1 : ℂ) ^ (b * s))
  have hright :=
    (tendsto_const_nhds (x := (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s))).div
      hcpow_tendsto hcpow_lim_ne
  have htot := hleft.mul hright
  have hlim :
      (-1 : ℂ) ^ (b * s) *
        ((((-1 : ℂ) ^ m / (m.factorial : ℂ)) / ((-1 : ℂ) ^ n / (n.factorial : ℂ))) /
          Complex.Gamma ((b * s : ℂ) + 1)) *
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) / ((1 - (x : ℂ)) ^ m)⁻¹) =
      (simsekPoly n b s x : ℂ) := by
    rw [simsekPoly_explicit h x]
    have hGfac : Complex.Gamma ((b * s : ℂ) + 1) = ((b * s).factorial : ℂ) := by
      have hg := Complex.Gamma_nat_eq_factorial (b * s)
      simpa [Nat.cast_mul] using hg
    have hch : (n.choose (b * s) : ℂ) * ((b * s).factorial : ℂ) * (m.factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have hsign : (-1 : ℂ) ^ (b * s) * (-1 : ℂ) ^ m = (-1 : ℂ) ^ n := by
      rw [← pow_add, add_comm, hmn]
    have h2pow : (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) =
        ((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ := by
      rw [← zpow_neg]
      congr 1
      ring
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hbs0 : ((b * s).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b * s))
    have hsign_m0 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hsign_bs0 : (-1 : ℂ) ^ (b * s) ≠ 0 := pow_ne_zero (b * s) (by norm_num)
    have h2z : (2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [hGfac, h2pow, div_inv_eq_mul, ← hch, ← hsign]
    push_cast
    change (-1 : ℂ) ^ (b * s) *
        ((((-1 : ℂ) ^ m / (m.factorial : ℂ)) /
          ((-1 : ℂ) ^ (b * s) * (-1 : ℂ) ^ m /
            ((n.choose (b * s) : ℂ) * ((b * s).factorial : ℂ) * (m.factorial : ℂ)))) /
          ((b * s).factorial : ℂ)) *
        (((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ * (x : ℂ) ^ (b * s) * (1 - (x : ℂ)) ^ m) =
      (n.choose (b * s) : ℂ) *
        ((x : ℂ) ^ (b * s) * (1 - (x : ℂ)) ^ m / (2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))
    field_simp [hm0, hbs0, hsign_m0, hsign_bs0, h2z]
  rw [hlim] at htot
  refine htot.congr fun z ↦ ?_
  dsimp only [Pi.div_apply]
  rw [simsekInterpGamma_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Exact evaluation of the entire interpolation function at negative integers: for $bs \le n$
and every $x \in \mathbb{R}$, $\mathfrak{B}(-n, bs; x) = \mathfrak{S}_n(bs, x)$. -/
theorem simsekInterp_neg_nat {b n s : ℕ} (h : b * s ≤ n) (x : ℝ) :
    simsekInterp (-(n : ℂ)) b s x = (simsekPoly n b s x : ℂ) := by
  rw [simsekInterp_def, simsekPoly_explicit h x]
  have hpoch : (ascPochhammer ℂ (b * s)).eval (-(n : ℂ)) / ((b * s).factorial : ℂ) =
      (-1 : ℂ) ^ (b * s) * (n.choose (b * s) : ℂ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (n : ℂ) (b * s), mul_div_assoc,
      ← Nat.cast_choose_eq_descPochhammer_div]
  have hsign : (-1 : ℂ) ^ (b * s) * (-1 : ℂ) ^ (b * s) = 1 := by
    rw [← mul_pow]
    norm_num
  have hexp : -(-(n : ℂ) + (b * s : ℂ)) = ((n - b * s : ℕ) : ℂ) := by
    rw [Nat.cast_sub h, Nat.cast_mul]
    ring
  have hcpow : (1 - (x : ℂ)) ^ (-(-(n : ℂ) + (b * s : ℂ))) = (1 - (x : ℂ)) ^ (n - b * s) := by
    rw [hexp, Complex.cpow_natCast]
  have h2pow : (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) =
      ((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    ring
  rw [hpoch, hcpow, h2pow]
  push_cast
  calc
    (-1 : ℂ) ^ (b * s) * ((-1 : ℂ) ^ (b * s) * (n.choose (b * s) : ℂ)) *
        (((2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1)))⁻¹ * (x : ℂ) ^ (b * s) *
          (1 - (x : ℂ)) ^ (n - b * s))
      = ((-1 : ℂ) ^ (b * s) * (-1 : ℂ) ^ (b * s)) * (n.choose (b * s) : ℂ) *
          ((x : ℂ) ^ (b * s) * (1 - (x : ℂ)) ^ (n - b * s) /
            (2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1))) := by
        rw [div_eq_mul_inv]
        ring
    _ = (n.choose (b * s) : ℂ) *
          ((x : ℂ) ^ (b * s) * (1 - (x : ℂ)) ^ (n - b * s) /
            (2 : ℂ) ^ ((b : ℤ) * ((s : ℤ) - 1))) := by
        rw [hsign, one_mul]

/-- At $s = 1$, evaluating the interpolation function at $z = -n$ for $b \le n$ recovers the
classical Bernstein basis polynomial $B_n(b, x)$. -/
theorem simsekInterp_neg_nat_s_one {b n : ℕ} (h : b ≤ n) (x : ℝ) :
    simsekInterp (-(n : ℂ)) b 1 x = (((bernsteinPolynomial ℝ n b).eval x : ℝ) : ℂ) := by
  rw [simsekInterp_neg_nat (by simpa using h) x, simsekPoly_s_one]

end Papers.arxiv_1010_3711

end
