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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Core Definitions for Bernstein-Type Polynomials and Their Interpolation Function

This module introduces the generating function $\mathcal{F}(t, b, s : x)$, the Bernstein-type
polynomials $\mathfrak{S}_n(bs, x)$ (together with their index-shifted family
$\mathfrak{S}_n^{(b,s)}(k, x)$ preserving the scaling factor $2^{b(1-s)}$ and the integer-degree
extension $\mathfrak{S}_m(bs, x)$), the normalized basis $\mathfrak{g}_n(bs, x)$, the
Bernstein-type operator $\mathbb{S}_n$, the Gamma-ratio and analytically continued interpolation
functions $\mathfrak{B}(z, bs; x)$, and the Bézier curve constructions from Yilmaz Simsek,
*Construction a new generating function of Bernstein type polynomials* (`arXiv:1010.3711v1`).

## Main declarations

- `Papers.arxiv_1010_3711.generatingFun`, `Papers.arxiv_1010_3711.shiftedGeneratingFun`:
  complex exponential generating function $\mathcal{F}(t, b, s : x)$ and its index-shifted form
- `Papers.arxiv_1010_3711.generatingPowerSeries`,
  `Papers.arxiv_1010_3711.shiftedGeneratingPowerSeries`: formal exponential generating series
  in $\mathbb{R}\llbracket X \rrbracket$
- `Papers.arxiv_1010_3711.simsekPoly`, `Papers.arxiv_1010_3711.simsekPolyShift`,
  `Papers.arxiv_1010_3711.simsekPolyInt`:
  Bernstein-type polynomials $\mathfrak{S}_n(bs, x)$, index-shifted variants, and integer-degree
  zero-extension
- `Papers.arxiv_1010_3711.simsekNormalizedPoly`,
  `Papers.arxiv_1010_3711.simsekNormalizedBasis`,
  `Papers.arxiv_1010_3711.simsekBernsteinOperator`: normalized polynomials
  $\mathfrak{g}_n(bs, x) = 2^{b(s-1)} \mathfrak{S}_n(bs, x)$ and operator $\mathbb{S}_n$
- `Papers.arxiv_1010_3711.simsekInterpGamma`, `Papers.arxiv_1010_3711.simsekInterp`:
  the Mellin/Gamma interpolation function $\mathfrak{B}(z, bs; x)$ and its entire analytic
  continuation in $z$
- `Papers.arxiv_1010_3711.cubicBezierWeight`,
  `Papers.arxiv_1010_3711.bezierCurve`, `Papers.arxiv_1010_3711.unifiedBezierCurve`:
  cubic Bézier weights and degree-$n$ Bézier curve constructions on real vector spaces

## Source correspondence

- `main.tex` (`arXiv:1010.3711v1`):
  - Section 2 (`main.tex:143-154`, Eq. (2.1)): `generatingFun`, `generatingPowerSeries`,
    `simsekPoly`, `simsekPolyShift`, `simsekPolyInt`
  - Section 2 (`main.tex:214-228`, Eq. (2.2)): `simsekNormalizedPoly`,
    `simsekNormalizedBasis`, `simsekBernsteinOperator`
  - Section 4 (`main.tex:397-404`, Definition 1, Eq. (4.1)): `simsekInterpGamma`,
    `simsekInterp`
  - Section 5 (`main.tex:465-536`, Eq. (5.1)): `cubicBezierWeight`, `bezierCurve`,
    `unifiedBezierCurve`

## Formalization notes

None in definitions; statement discrepancies in downstream theorems are documented in
`Papers/arxiv_1010_3711/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1010_3711

open Finset

/-! ### 1. Generating functions and Bernstein-type polynomials -/

/-- The complex exponential generating function
$\mathcal{F}(t, b, s : x) = \frac{2^b x^{bs} (t / 2)^{bs} e^{t(1 - x)}}{(bs)!}$
of the Bernstein-type polynomials. -/
noncomputable def generatingFun (t : ℂ) (b s : ℕ) (x : ℝ) : ℂ :=
  (2 : ℂ) ^ b * (x : ℂ) ^ (b * s) * (t / 2) ^ (b * s) *
    Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ)

/-- Definitional formula for `generatingFun`. -/
theorem generatingFun_def (t : ℂ) (b s : ℕ) (x : ℝ) :
    generatingFun t b s x =
      (2 : ℂ) ^ b * (x : ℂ) ^ (b * s) * (t / 2) ^ (b * s) *
        Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ) := by
  rfl

/-- The index-shifted generating function
$\mathcal{F}_{b,s}(t, k; x) = 2^{b(1-s)} \frac{(xt)^k e^{t(1-x)}}{k!}$ for $k \ge 0$ (and $0$ for
$k < 0$), preserving the scaling factor $2^{b(1-s)}$ as $k$ varies. -/
noncomputable def shiftedGeneratingFun (t : ℂ) (b s : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  if 0 ≤ k then
    (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ k.toNat * t ^ k.toNat *
      Complex.exp (t * (1 - (x : ℂ))) / (k.toNat.factorial : ℂ)
  else 0

/-- Definitional formula for `shiftedGeneratingFun`. -/
theorem shiftedGeneratingFun_def (t : ℂ) (b s : ℕ) (k : ℤ) (x : ℝ) :
    shiftedGeneratingFun t b s k x =
      if 0 ≤ k then
        (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ k.toNat * t ^ k.toNat *
          Complex.exp (t * (1 - (x : ℂ))) / (k.toNat.factorial : ℂ)
      else 0 := by
  rfl

@[simp]
theorem shiftedGeneratingFun_of_neg (t : ℂ) (b s : ℕ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    shiftedGeneratingFun t b s k x = 0 := by
  rw [shiftedGeneratingFun_def, ite_eq_right (not_le.mpr hk)]

@[simp]
theorem shiftedGeneratingFun_natCast (t : ℂ) (b s k : ℕ) (x : ℝ) :
    shiftedGeneratingFun t b s (k : ℤ) x =
      (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ k * t ^ k *
        Complex.exp (t * (1 - (x : ℂ))) / (k.factorial : ℂ) := by
  rw [shiftedGeneratingFun_def, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]

/-- Helper identity rewriting $2^b \cdot (t / 2)^{bs}$ as $2^{b(1-s)} t^{bs}$ in $\mathbb{C}$. -/
theorem two_pow_mul_div_two_pow_eq_zpow_complex (b s : ℕ) (t : ℂ) :
    (2 : ℂ) ^ b * (t / 2) ^ (b * s) = (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ (b * s) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 : ℂ) ^ b / (2 : ℂ) ^ (b * s) = (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) := by
    rw [← zpow_natCast (2 : ℂ) b, ← zpow_natCast (2 : ℂ) (b * s), ← zpow_sub₀ h2]
    congr 1
    push_cast
    ring
  rw [div_pow, ← hpow]
  ring

/-- Helper identity rewriting $2^b \cdot (1/2)^{bs}$ as $2^{b(1-s)}$ in $\mathbb{R}$. -/
theorem two_pow_mul_half_pow_eq_zpow_real (b s : ℕ) :
    (2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * s) = (2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← zpow_natCast (2 : ℝ) b,
    ← zpow_natCast (2 : ℝ) (b * s), ← zpow_sub₀ h2]
  congr 1
  push_cast
  ring

/-- At index $k = bs$, `shiftedGeneratingFun` coincides with `generatingFun`. -/
theorem shiftedGeneratingFun_mul (t : ℂ) (b s : ℕ) (x : ℝ) :
    shiftedGeneratingFun t b s ((b * s : ℕ) : ℤ) x = generatingFun t b s x := by
  rw [shiftedGeneratingFun_natCast, generatingFun_def]
  have h := two_pow_mul_div_two_pow_eq_zpow_complex b s t
  calc
    (2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) * t ^ (b * s) *
        Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ)
      = ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * t ^ (b * s)) * (x : ℂ) ^ (b * s) *
          Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ) := by ring
    _ = ((2 : ℂ) ^ b * (t / 2) ^ (b * s)) * (x : ℂ) ^ (b * s) *
          Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ) := by rw [← h]
    _ = (2 : ℂ) ^ b * (x : ℂ) ^ (b * s) * (t / 2) ^ (b * s) *
          Complex.exp (t * (1 - (x : ℂ))) / ((b * s).factorial : ℂ) := by ring

/-- Formal exponential generating series of $\mathfrak{S}_n(bs, x)$ in $\mathbb{R}\llbracket X
\rrbracket$: $\frac{2^b x^{bs} (X / 2)^{bs} \exp((1 - x) X)}{(bs)!}$. -/
noncomputable def generatingPowerSeries (b s : ℕ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.C ((2 : ℝ) ^ b * x ^ (b * s) / ((b * s).factorial : ℝ)) *
    (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X) ^ (b * s) *
    PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ)

/-- Definitional formula for `generatingPowerSeries`. -/
theorem generatingPowerSeries_def (b s : ℕ) (x : ℝ) :
    generatingPowerSeries b s x =
      PowerSeries.C ((2 : ℝ) ^ b * x ^ (b * s) / ((b * s).factorial : ℝ)) *
        (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X) ^ (b * s) *
        PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ) := by
  rfl

/-- Formal exponential generating series of the index-shifted Bernstein-type polynomials
$\mathfrak{S}_n^{(b,s)}(k, x)$ in $\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def shiftedGeneratingPowerSeries (b s : ℕ) (k : ℤ) (x : ℝ) : PowerSeries ℝ :=
  if 0 ≤ k then
    PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ k.toNat / (k.toNat.factorial : ℝ)) *
      PowerSeries.X ^ k.toNat * PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ)
  else 0

/-- Definitional formula for `shiftedGeneratingPowerSeries`. -/
theorem shiftedGeneratingPowerSeries_def (b s : ℕ) (k : ℤ) (x : ℝ) :
    shiftedGeneratingPowerSeries b s k x =
      if 0 ≤ k then
        PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ k.toNat /
          (k.toNat.factorial : ℝ)) *
          PowerSeries.X ^ k.toNat * PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ)
      else 0 := by
  rfl

@[simp]
theorem shiftedGeneratingPowerSeries_of_neg (b s : ℕ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    shiftedGeneratingPowerSeries b s k x = 0 := by
  rw [shiftedGeneratingPowerSeries_def, ite_eq_right (not_le.mpr hk)]

@[simp]
theorem shiftedGeneratingPowerSeries_natCast (b s k : ℕ) (x : ℝ) :
    shiftedGeneratingPowerSeries b s (k : ℤ) x =
      PowerSeries.C ((2 : ℝ) ^ ((b : ℤ) * (1 - (s : ℤ))) * x ^ k / (k.factorial : ℝ)) *
        PowerSeries.X ^ k * PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ) := by
  rw [shiftedGeneratingPowerSeries_def, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]

/-- At index $k = bs$, `shiftedGeneratingPowerSeries` coincides with `generatingPowerSeries`. -/
theorem shiftedGeneratingPowerSeries_mul (b s : ℕ) (x : ℝ) :
    shiftedGeneratingPowerSeries b s ((b * s : ℕ) : ℤ) x = generatingPowerSeries b s x := by
  rw [shiftedGeneratingPowerSeries_natCast, generatingPowerSeries_def, mul_pow, ← map_pow,
    ← mul_assoc, ← map_mul]
  congr 2
  congr 1
  rw [← two_pow_mul_half_pow_eq_zpow_real b s]
  ring

/-- The Bernstein-type polynomial $\mathfrak{S}_n(bs, x)$ defined as the $n$-th exponential
generating function coefficient of `generatingPowerSeries b s x`. -/
noncomputable def simsekPoly (n b s : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (generatingPowerSeries b s x)

/-- Definitional formula for `simsekPoly`. -/
theorem simsekPoly_def (n b s : ℕ) (x : ℝ) :
    simsekPoly n b s x = (n.factorial : ℝ) * PowerSeries.coeff n (generatingPowerSeries b s x) := by
  rfl

/-- The index-shifted Bernstein-type polynomial $\mathfrak{S}_n^{(b,s)}(k, x)$ with fixed scaling
factor $2^{b(1-s)}$ and integer index $k \in \mathbb{Z}$, vanishing for $k < 0$ or $k > n$. -/
noncomputable def simsekPolyShift (n b s : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (shiftedGeneratingPowerSeries b s k x)

/-- Definitional formula for `simsekPolyShift`. -/
theorem simsekPolyShift_def (n b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyShift n b s k x =
      (n.factorial : ℝ) * PowerSeries.coeff n (shiftedGeneratingPowerSeries b s k x) := by
  rfl

@[simp]
theorem simsekPolyShift_of_neg (n b s : ℕ) {k : ℤ} (hk : k < 0) (x : ℝ) :
    simsekPolyShift n b s k x = 0 := by
  rw [simsekPolyShift_def, shiftedGeneratingPowerSeries_of_neg b s hk x, map_zero, mul_zero]

/-- At index $k = bs$, `simsekPolyShift` coincides with `simsekPoly`. -/
@[simp]
theorem simsekPolyShift_mul (n b s : ℕ) (x : ℝ) :
    simsekPolyShift n b s ((b : ℤ) * (s : ℤ)) x = simsekPoly n b s x := by
  rw [← Nat.cast_mul, simsekPolyShift_def, shiftedGeneratingPowerSeries_mul, simsekPoly_def]

/-- Integer-degree zero-extension of the index-shifted Bernstein-type polynomial
$\mathfrak{S}_m^{(b,s)}(k, x)$, equal to `simsekPolyShift m.toNat b s k x` for $m \ge 0$ and $0$
for $m < 0$. -/
noncomputable def simsekPolyInt (m : ℤ) (b s : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ m then simsekPolyShift m.toNat b s k x else 0

/-- Definitional formula for `simsekPolyInt`. -/
theorem simsekPolyInt_def (m : ℤ) (b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyInt m b s k x = if 0 ≤ m then simsekPolyShift m.toNat b s k x else 0 := by
  rfl

@[simp]
theorem simsekPolyInt_of_neg {m : ℤ} (hm : m < 0) (b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyInt m b s k x = 0 := by
  rw [simsekPolyInt_def, ite_eq_right (not_le.mpr hm)]

@[simp]
theorem simsekPolyInt_natCast (n b s : ℕ) (k : ℤ) (x : ℝ) :
    simsekPolyInt (n : ℤ) b s k x = simsekPolyShift n b s k x := by
  rw [simsekPolyInt_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-! ### 2. Normalized polynomials and Bernstein-type operator -/

/-- The normalized Bernstein-type polynomial
$\mathfrak{g}_n(bs, x) = 2^{b(s-1)} \mathfrak{S}_n(bs, x)$. -/
noncomputable def simsekNormalizedPoly (n b s : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1)) * simsekPoly n b s x

/-- Definitional formula for `simsekNormalizedPoly`. -/
theorem simsekNormalizedPoly_def (n b s : ℕ) (x : ℝ) :
    simsekNormalizedPoly n b s x =
      (2 : ℝ) ^ ((b : ℤ) * ((s : ℤ) - 1)) * simsekPoly n b s x := by
  rfl

/-- The single-index normalized basis polynomial $\mathfrak{g}_n(j, x)$, obtained by setting
$b = j$ and $s = 1$ in $\mathfrak{g}_n(bs, x)$. -/
noncomputable def simsekNormalizedBasis (n j : ℕ) (x : ℝ) : ℝ :=
  simsekNormalizedPoly n j 1 x

/-- Definitional formula for `simsekNormalizedBasis`. -/
theorem simsekNormalizedBasis_def (n j : ℕ) (x : ℝ) :
    simsekNormalizedBasis n j x = simsekNormalizedPoly n j 1 x := by
  rfl

/-- The unified Bernstein-type operator
$\mathbb{S}_n(f)(x) = \sum_{j=0}^n f(j / n) \mathfrak{g}_n(j; x)$. -/
noncomputable def simsekBernsteinOperator (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * simsekNormalizedBasis n j x

/-- Definitional formula for `simsekBernsteinOperator`. -/
theorem simsekBernsteinOperator_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    simsekBernsteinOperator n f x =
      ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) / (n : ℝ)) * simsekNormalizedBasis n j x := by
  rfl

/-! ### 3. Interpolation function $\mathfrak{B}(z, bs; x)$ -/

/-- The Gamma-ratio interpolation function
$\mathfrak{B}(z, bs; x) = (-1)^{bs} \frac{\Gamma(z + bs)}{\Gamma(bs + 1) \Gamma(z)}
\frac{2^{b(1-s)} x^{bs}}{(1 - x)^{z + bs}}$. -/
noncomputable def simsekInterpGamma (z : ℂ) (b s : ℕ) (x : ℝ) : ℂ :=
  (-1 : ℂ) ^ (b * s) *
    (Complex.Gamma (z + (b * s : ℂ)) /
      (Complex.Gamma ((b * s : ℂ) + 1) * Complex.Gamma z)) *
    ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
      (1 - (x : ℂ)) ^ (z + (b * s : ℂ)))

/-- Definitional formula for `simsekInterpGamma`. -/
theorem simsekInterpGamma_def (z : ℂ) (b s : ℕ) (x : ℝ) :
    simsekInterpGamma z b s x =
      (-1 : ℂ) ^ (b * s) *
        (Complex.Gamma (z + (b * s : ℂ)) /
          (Complex.Gamma ((b * s : ℂ) + 1) * Complex.Gamma z)) *
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) /
          (1 - (x : ℂ)) ^ (z + (b * s : ℂ))) := by
  rfl

/-- The entire analytic continuation in $z \in \mathbb{C}$ of the interpolation function
$\mathfrak{B}(z, bs; x)$, replacing $\Gamma(z + bs)/\Gamma(z)$ by the rising factorial
$(z)_{bs}$ and $(1 - x)^{-(z + bs)}$ for the denominator power. -/
noncomputable def simsekInterp (z : ℂ) (b s : ℕ) (x : ℝ) : ℂ :=
  (-1 : ℂ) ^ (b * s) *
    ((ascPochhammer ℂ (b * s)).eval z / ((b * s).factorial : ℂ)) *
    ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) *
      (1 - (x : ℂ)) ^ (-(z + (b * s : ℂ))))

/-- Definitional formula for `simsekInterp`. -/
theorem simsekInterp_def (z : ℂ) (b s : ℕ) (x : ℝ) :
    simsekInterp z b s x =
      (-1 : ℂ) ^ (b * s) *
        ((ascPochhammer ℂ (b * s)).eval z / ((b * s).factorial : ℂ)) *
        ((2 : ℂ) ^ ((b : ℤ) * (1 - (s : ℤ))) * (x : ℂ) ^ (b * s) *
          (1 - (x : ℂ)) ^ (-(z + (b * s : ℂ)))) := by
  rfl

/-! ### 4. Bézier curve constructions -/

/-- The cubic Bézier blending weights $m_i(x) = B_3(i, x)$ for $i \in \{0, 1, 2, 3\}$. -/
noncomputable def cubicBezierWeight (i : Fin 4) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ 3 i).eval x

/-- Definitional formula for `cubicBezierWeight`. -/
theorem cubicBezierWeight_def (i : Fin 4) (x : ℝ) :
    cubicBezierWeight i x = (bernsteinPolynomial ℝ 3 i).eval x := by
  rfl

/-- The degree-$n$ classical Bézier curve $B(x) = \sum_{k=0}^n B_n(k, x) \cdot P_k$. -/
noncomputable def bezierCurve {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) (x : ℝ) : E :=
  ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x • P k

/-- Definitional formula for `bezierCurve`. -/
theorem bezierCurve_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) (x : ℝ) :
    bezierCurve n P x = ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x • P k := by
  rfl

/-- The unified Bézier curve $\mathbb{B}_n(x) = \sum_{k=0}^n \mathfrak{g}_n(k; x) \cdot P_k$
defined via the normalized Bernstein-type polynomials. -/
noncomputable def unifiedBezierCurve {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) (x : ℝ) : E :=
  ∑ k : Fin (n + 1), simsekNormalizedBasis n k x • P k

/-- Definitional formula for `unifiedBezierCurve`. -/
theorem unifiedBezierCurve_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (P : Fin (n + 1) → E) (x : ℝ) :
    unifiedBezierCurve n P x = ∑ k : Fin (n + 1), simsekNormalizedBasis n k x • P k := by
  rfl

end Papers.arxiv_1010_3711

end
