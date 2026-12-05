module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Najman, "The Diophantine equation
   $x^4\pm y^4=iz^2$ in Gaussian integers", arXiv:1005.1528 (v1),
   https://arxiv.org/abs/1005.1528v1. Original paper copyright (c) 2010 the author(s), licensed
   under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import Papers.arxiv_1005_1528.Definitions

import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Multiples
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# The Extended Lutz–Nagell Theorem over $\mathbb{Q}(i)$

This module proves Najman's Extended Lutz–Nagell Theorem (`main.tex` Section 1, `arXiv:1005.1528v1`)
for short Weierstrass curves $E : y^2 = x^3 + A x + B$ with $A, B \in \mathbb{Z}[i]$ over
$\mathbb{Q}(i)$, realized canonically on `GaussianInt` and `Qi := FractionRing GaussianInt`.

A subtlety over $\mathbb{Z}[i]$ is that $2 = -i(1 + i)^2$ is **not** squarefree in $\mathbb{Z}[i]$,
so the standard order-four integrality lemma (which requires `Squarefree (2 : R)`) does not apply.
Instead, for any torsion point $P = (x, y) \in E(\mathbb{Q}(i))$:
- If `addOrderOf P = 2`, then $y = 0$, so $x^3 + A x + B = 0$ is monic over $\mathbb{Z}[i]$ and
  integral closure gives $x \in \mathbb{Z}[i]$.
- If `2 ∣ addOrderOf P` with `addOrderOf P ≠ 2`, then $Q := (\mathrm{ord}(P) / 2) \cdot P$ has
  order $2$, hence integral coordinates; integrality descent
  (`WeierstrassCurve.mem_integralPointSet_of_nsmul_mem`) pulls integrality back to $P$.
- Otherwise `addOrderOf P` is odd and $> 1$, so it has an odd prime factor $p \ne 2$; every odd
  rational prime $p$ is squarefree in $\mathbb{Z}[i]$
  (`squarefree_natCast_gaussianInt_of_prime_ne_two`), so `(addOrderOf P / p) • P` has order $p$
  and is integral, and descent pulls integrality back to $P$.

For the discriminant divisibility `y₀ = 0 ∨ y₀ ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2`, when `y₀ ≠ 0` we
apply Ayad's doubling integrality criterion (`2 • P ∈ W.integralPointSet Qi`) together with
`WeierstrassCurve.sq_dvd_cubic_discr`.

Note that, just as in `TauCeti`'s `ShortNagellLutz`, the hypothesis $\Delta \ne 0$ from `main.tex`
is unnecessary for nonsingular points `(x, y)` (so we omit it here to avoid unused hypotheses; it
follows automatically whenever `E.IsElliptic` holds).

## Main declarations

* `Papers.arxiv_1005_1528.squarefree_natCast_gaussianInt_of_prime_ne_two`: odd primes in `ℕ`
  remain squarefree in `GaussianInt`.
* `Papers.arxiv_1005_1528.isInteger_shortCurve_of_isOfFinAddOrder`: every torsion point `(x, y)`
  of `shortCurve A B` over `Qi` has `x, y ∈ GaussianInt`.
* `Papers.arxiv_1005_1528.extended_lutz_nagell`: the Extended Lutz–Nagell Theorem over `Qi`
  (`main.tex` Section 1).

## Source correspondence

* `main.tex` Section 1 (Extended Lutz–Nagell Theorem): `extended_lutz_nagell`.
-/

@[expose] public section

namespace Papers.arxiv_1005_1528

open Polynomial WeierstrassCurve

/-- Every odd rational prime `p : ℕ` is squarefree as an element of `GaussianInt`. -/
theorem squarefree_natCast_gaussianInt_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Squarefree (p : GaussianInt) := by
  intro d hd
  rcases hd with ⟨c, hpc⟩
  have hnorm : (p : ℤ) ^ 2 = d.norm * d.norm * c.norm := by
    have := congrArg Zsqrtd.norm hpc
    simpa [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, sq, mul_assoc] using this
  have hd_nn : 0 ≤ d.norm := GaussianInt.norm_nonneg d
  have hc_nn : 0 ≤ c.norm := GaussianInt.norm_nonneg c
  by_contra hnu
  have hd1 : d.norm ≠ 1 := fun h1 ↦
    hnu ((Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) d).mp h1)
  have hd0 : d.norm ≠ 0 := fun h0 ↦ by
    have hp0 : (p : ℤ) ^ 2 = 0 := by rw [hnorm, h0]; ring
    exact hp.ne_zero (by exact_mod_cast sq_eq_zero_iff.mp hp0)
  have hd_gt : 1 < d.norm := by omega
  have hdvd_sq : d.norm.natAbs ^ 2 ∣ p ^ 2 := by
    refine ⟨c.norm.natAbs, ?_⟩
    zify
    rw [abs_of_nonneg hd_nn, abs_of_nonneg hc_nn]
    linear_combination hnorm
  have hdvd_p : d.norm.natAbs ∣ p := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd_sq
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with hd_nat1 | hd_natp
  · have : d.norm = 1 := by
      rw [← Int.natAbs_of_nonneg hd_nn, hd_nat1]; rfl
    exact hd1 this
  · have hdn_eq : d.norm = p := by
      rw [← Int.natAbs_of_nonneg hd_nn, hd_natp]
    have hc1 : c.norm = 1 := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      nlinarith
    have huc : IsUnit c := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) c).mp hc1
    have hc_cases : c = 1 ∨ c = -1 ∨ c = iGauss ∨ c = -iGauss :=
      gaussianInt_isUnit_iff.mp huc
    have hre_d : (p : ℤ) = d.re * d.re + d.im * d.im := by
      rw [← hdn_eq, Zsqrtd.norm_def]
      ring
    have hpc_re : (p : ℤ) = (d * d * c).re := congrArg Zsqrtd.re hpc
    have hpc_im : (0 : ℤ) = (d * d * c).im := by
      have := congrArg Zsqrtd.im hpc
      simpa using this
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have hodd := hp.odd_of_ne_two hp2
      exact_mod_cast Nat.odd_iff.mp hodd
    have hmod : (d.re * d.re + d.im * d.im) % 2 = 1 := by
      rw [← hre_d]; exact hp_odd
    have hsq_re : (d * d).re = d.re * d.re - d.im * d.im := by
      simp; ring
    have hsq_im : (d * d).im = 2 * d.re * d.im := by
      simp; ring
    rcases hc_cases with rfl | rfl | rfl | rfl
    · rw [mul_one, hsq_re] at hpc_re
      rw [mul_one, hsq_im] at hpc_im
      rcases Int.mul_eq_zero.mp (by linear_combination -hpc_im : 2 * (d.re * d.im) = 0) with
        h0 | h0
      · exact absurd h0 (by decide)
      · rcases Int.mul_eq_zero.mp h0 with hr | hi
        · have : (p : ℤ) ≤ 0 := by
            rw [hpc_re, hr]; nlinarith
          have : (0 : ℤ) < p := by exact_mod_cast hp.pos
          omega
        · have hp_sq : p = d.re.natAbs * d.re.natAbs := by
            rw [hi, mul_zero, add_zero] at hre_d
            zify
            rw [abs_mul_abs_self]
            exact hre_d
          have hdvd_r : d.re.natAbs ∣ p := ⟨d.re.natAbs, hp_sq⟩
          rcases hp.eq_one_or_self_of_dvd _ hdvd_r with h1 | hs
          · rw [h1, mul_one] at hp_sq
            exact hp.ne_one hp_sq
          · rw [hs] at hp_sq
            have : p = 1 := by nlinarith
            exact hp.ne_one this
    · rw [mul_neg_one] at hpc_re hpc_im
      have hre' : (p : ℤ) = -(d * d).re := by simpa using hpc_re
      have him' : (0 : ℤ) = -(d * d).im := by simpa using hpc_im
      rw [hsq_re] at hre'
      rw [hsq_im] at him'
      rcases Int.mul_eq_zero.mp (by linear_combination him' : 2 * (d.re * d.im) = 0) with
        h0 | h0
      · exact absurd h0 (by decide)
      · rcases Int.mul_eq_zero.mp h0 with hr | hi
        · have hp_sq : p = d.im.natAbs * d.im.natAbs := by
            rw [hr, mul_zero, zero_add] at hre_d
            zify
            rw [abs_mul_abs_self]
            exact hre_d
          have hdvd_i : d.im.natAbs ∣ p := ⟨d.im.natAbs, hp_sq⟩
          rcases hp.eq_one_or_self_of_dvd _ hdvd_i with h1 | hs
          · rw [h1, mul_one] at hp_sq
            exact hp.ne_one hp_sq
          · rw [hs] at hp_sq
            have : p = 1 := by nlinarith
            exact hp.ne_one this
        · have : (p : ℤ) ≤ 0 := by
            rw [hre', hi]; nlinarith
          have : (0 : ℤ) < p := by exact_mod_cast hp.pos
          omega
    · have hci : (d * d * iGauss).re = -(d * d).im := by
        simp [iGauss_def]
      rw [hci, hsq_im] at hpc_re
      have : (2 : ℤ) ∣ p := ⟨-(d.re * d.im), by linear_combination hpc_re⟩
      omega
    · have hci : (d * d * (-iGauss)).re = (d * d).im := by
        simp [iGauss_def]
      rw [hci, hsq_im] at hpc_re
      have : (2 : ℤ) ∣ p := ⟨d.re * d.im, by linear_combination hpc_re⟩
      omega

private lemma isInteger_of_addOrderOf_eq_two {A B : GaussianInt} {x y : Qi}
    (hns : ((shortCurve A B).baseChange Qi).toAffine.Nonsingular x y)
    (hord : addOrderOf (Affine.Point.some x y hns) = 2) :
    IsLocalization.IsInteger GaussianInt x ∧ IsLocalization.IsInteger GaussianInt y := by
  have h2 : (2 : ℕ) • (Affine.Point.some x y hns) = 0 := by
    rw [← hord]; exact addOrderOf_nsmul_eq_zero _
  have hy : y = 0 := y_eq_zero_of_order_two (two_ne_zero) hns h2
  refine ⟨?_, hy ▸ ⟨0, by simp⟩⟩
  have hmonic : (X ^ 3 + C A * X + C B : Polynomial GaussianInt).Monic := by
    simpa [add_assoc] using monic_X_pow_add (n := 3) (by compute_degree!)
  have heq := hns.left
  rw [Affine.equation_iff] at heq
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    map_zero, zero_mul, add_zero] at heq
  rw [hy] at heq
  refine isInteger_of_is_root_of_monic hmonic ?_
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination -heq

private lemma isInteger_of_odd_prime_dvd_order {A B : GaussianInt} {x y : Qi}
    (hns : ((shortCurve A B).baseChange Qi).toAffine.Nonsingular x y)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : p ∣ addOrderOf (Affine.Point.some x y hns))
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    IsLocalization.IsInteger GaussianInt x ∧ IsLocalization.IsInteger GaussianInt y := by
  set P := Affine.Point.some x y hns
  have hord : addOrderOf ((addOrderOf P / p) • P) = p :=
    addOrderOf_nsmul_addOrderOf_sub htor.addOrderOf_pos.ne' hpm
  have hQ_ne : (addOrderOf P / p) • P ≠ 0 := fun h ↦ by
    rw [h, addOrderOf_zero] at hord
    exact hp.ne_one hord.symm
  have hpQ : p • ((addOrderOf P / p) • P) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd
  obtain ⟨x', y', hns', hQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_ne
  have hsf : Squarefree ((p : ℤ) : GaussianInt) := by
    simpa using squarefree_natCast_gaussianInt_of_prime_ne_two hp hp2
  have hx' : IsLocalization.IsInteger GaussianInt x' :=
    isInteger_x_of_odd_torsion_of_squarefree (shortCurve A B) hns'
      (Int.not_even_iff_odd.mpr ((Int.odd_natCast p).mpr (hp.odd_of_ne_two hp2)))
      (zsmul_fromAffine_eq_zero_iff.mpr (hQ_eq ▸ hpQ)) hsf
  have hy' : IsLocalization.IsInteger GaussianInt y' :=
    isInteger_y_of_equation_of_isInteger_x (shortCurve A B) hns'.left hx'
  have hQ_mem : (addOrderOf P / p) • P ∈
      PaperLib.WeierstrassCurve.integralPointSet (shortCurve A B) Qi := by
    rw [hQ_eq, PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff (shortCurve A B) hns']
    exact ⟨hx', hy'⟩
  exact (PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff (shortCurve A B) hns).mp
    (PaperLib.WeierstrassCurve.mem_integralPointSet_of_nsmul_mem (shortCurve A B) hQ_mem)

/-- **Extended Lutz–Nagell theorem, integrality half**: every torsion point `(x, y)` on
`y ^ 2 = x ^ 3 + A x + B` with `A, B : GaussianInt` has Gaussian integer coordinates. -/
theorem isInteger_shortCurve_of_isOfFinAddOrder (A B : GaussianInt) {x y : Qi}
    (hns : ((shortCurve A B).baseChange Qi).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    IsLocalization.IsInteger GaussianInt x ∧ IsLocalization.IsInteger GaussianInt y := by
  set P := Affine.Point.some x y hns
  have hpos : 0 < addOrderOf P := htor.addOrderOf_pos
  have hne1 : addOrderOf P ≠ 1 := fun h1 ↦
    Affine.Point.some_ne_zero hns (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  by_cases h2dvd : 2 ∣ addOrderOf P
  · by_cases hord2 : addOrderOf P = 2
    · exact isInteger_of_addOrderOf_eq_two hns hord2
    · set Q := (addOrderOf P / 2) • P
      have hordQ : addOrderOf Q = 2 := addOrderOf_nsmul_addOrderOf_sub hpos.ne' h2dvd
      have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h, addOrderOf_zero] at hordQ; omega
      obtain ⟨x', y', hns', hQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_ne
      have hQ_int := isInteger_of_addOrderOf_eq_two hns' (by rwa [← hQ_eq])
      have hQ_mem : Q ∈ PaperLib.WeierstrassCurve.integralPointSet (shortCurve A B) Qi := by
        rw [hQ_eq, PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff (shortCurve A B) hns']
        exact hQ_int
      exact (PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff (shortCurve A B) hns).mp
        (PaperLib.WeierstrassCurve.mem_integralPointSet_of_nsmul_mem (shortCurve A B) hQ_mem)
  · have hm_gt : 1 < addOrderOf P := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_gt.ne'
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2dvd hpm
    exact isInteger_of_odd_prime_dvd_order hns hp hp2 hpm htor

/-- **Extended Lutz–Nagell theorem** over $\mathbb{Q}(i)$: if `(x, y)` is a finite-order
point on $E : y^2 = x^3 + A x + B$ over $\mathbb{Q}(i)$ with $A, B \in \mathbb{Z}[i]$, then
`x, y ∈ ℤ[i]` and either `y = 0` or `y ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2` in `ℤ[i]`.

As with standard Nagell–Lutz over `ℚ`, ellipticity ($\Delta \ne 0$) is unnecessary for nonsingular
points and follows automatically whenever `E.IsElliptic`. -/
theorem extended_lutz_nagell (A B : GaussianInt) {x y : Qi}
    (hns : ((shortCurve A B).baseChange Qi).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    ∃ x₀ y₀ : GaussianInt,
      algebraMap GaussianInt Qi x₀ = x ∧
      algebraMap GaussianInt Qi y₀ = y ∧
      (y₀ = 0 ∨ y₀ ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2) := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := isInteger_shortCurve_of_isOfFinAddOrder A B hns htor
  refine ⟨x₀, y₀, hx₀, hy₀, ?_⟩
  by_cases hy0 : y₀ = 0
  · exact Or.inl hy0
  · refine Or.inr ?_
    set P := Affine.Point.some x y hns
    have h2ne : (2 : ℕ) • P ≠ 0 := by
      intro h2
      have hy : y = 0 := y_eq_zero_of_order_two two_ne_zero hns h2
      apply hy0
      apply IsFractionRing.injective GaussianInt Qi
      rw [hy₀, hy, map_zero]
    have h2tor : IsOfFinAddOrder ((2 : ℕ) • P) := htor.nsmul
    obtain ⟨x₂, y₂, hns₂, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne
    have h2int := isInteger_shortCurve_of_isOfFinAddOrder A B hns₂ (h2eq ▸ h2tor)
    have h2mem : (2 : ℕ) • P ∈
        PaperLib.WeierstrassCurve.integralPointSet (shortCurve A B) Qi := by
      rw [h2eq, PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff (shortCurve A B) hns₂]
      exact h2int
    have hΨ :=
      (PaperLib.WeierstrassCurve.two_nsmul_mem_integralPointSet_iff_sq_evalEval_ψ₂_dvd_eval_Ψ₃
        (shortCurve A B) hns hx₀ hy₀).mp h2mem
    have hψ₂_eval : (shortCurve A B).ψ₂.evalEval x₀ y₀ = 2 * y₀ := by
      rw [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
      simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
    rw [hψ₂_eval] at hΨ
    have hdvd_Ψ₃ : y₀ ^ 2 ∣ (shortCurve A B).Ψ₃.eval x₀ := by
      rcases hΨ.2 with ⟨k, hk⟩
      refine ⟨4 * k, ?_⟩
      linear_combination hk
    have hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B := by
      have hEq := hns.left
      rw [← hx₀, ← hy₀, baseChange_shortCurve, shortCurve_equation_iff] at hEq
      have hEq0 : algebraMap GaussianInt Qi (y₀ ^ 2) =
          algebraMap GaussianInt Qi (x₀ ^ 3 + A * x₀ + B) := by
        simpa [map_pow, map_add, map_mul] using hEq
      exact IsFractionRing.injective GaussianInt Qi hEq0
    have hΨ₃_eval : (shortCurve A B).Ψ₃.eval x₀ =
        3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2 := by
      simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortCurve_a₁, shortCurve_a₂,
        shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
        eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
      ring
    rw [hΨ₃_eval] at hdvd_Ψ₃
    have hdvd_f : y₀ ^ 2 ∣ x₀ ^ 3 + A * x₀ + B := ⟨1, by rw [hcurve, mul_one]⟩
    have hid : 4 * A ^ 3 + 27 * B ^ 2 =
        (9 * x₀ ^ 3 + 21 * A * x₀ + 27 * B) * (x₀ ^ 3 + A * x₀ + B) -
          (3 * x₀ ^ 2 + 4 * A) *
            (3 * x₀ ^ 4 + 6 * A * x₀ ^ 2 + 12 * B * x₀ - A ^ 2) := by
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_f _) (dvd_mul_of_dvd_right hdvd_Ψ₃ _)

end Papers.arxiv_1005_1528
