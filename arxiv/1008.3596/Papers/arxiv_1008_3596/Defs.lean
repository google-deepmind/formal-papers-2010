module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Feng, Wenyuan Wu, Jingzhong Zhang,
   "Exact Bivariate Polynomial Factorization in Q by Approximation of Roots", arXiv:1008.3596,
   https://arxiv.org/abs/1008.3596v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Bivariate Polynomials, Homotopy Continuation Setup, and Genericity

Foundational definitions and Section 2 preliminaries for *Exact Bivariate Polynomial Factorization
in Q by Approximation of Roots* (`arXiv:1008.3596v1`): bivariate polynomials represented canonically
in `Polynomial R[X]` alongside a bridge to `MvPolynomial (Fin 2) R`, bidegree `(deg_x, deg_y)`,
square-free and variable-separation reductions, univariate straight-line and gamma-trick
homotopies, Zariski genericity, and both a counterexample and repaired formulations for the
line-homotopy avoidance lemma.

## Main declarations

- **Bivariate polynomial operations**: `evalY`, `evalX`, `degY`, `degX`, `bidegree`,
  `coeffXPoly`, `liftX`, `liftY`, `partialX`, `toMvPolynomial`.
- **Reductions**: `partialX_liftY`, `partialX_mul_liftY`, `dvd_liftY_of_dvd_self_partialX`.
- **Univariate homotopy & gamma trick**: `unityRoot`, `unityRoot_pow_eq_one`, `uniHomotopy`,
  `gammaHomotopy`, `gammaHomotopy_zero_unityRoot`, `gammaHomotopy_one`,
  `uniHomotopy_deriv_along_path`, `gammaHomotopy_bad_gamma_finite`.
- **Genericity & line homotopy**: `IsGenericallyOn`, `IsProperAlgebraicSet`, `IsZariskiGeneric`,
  `not_line_homo_zariskiGeneric`, `not_line_homo_zariskiGeneric_witness`,
  `line_homo_finite_inter_of_nonvanishing_line`, `line_homo_avoid_unit_disk_complement`,
  `line_homo_badSet_volume_zero`, `line_homo_avoid_ae`, `dense_line_homo_avoid`.

## Source correspondence

Corresponds to Section 2 (`Preparation`) of `main.tex`:
- Eqs. (1)–(4): `unityRoot`, `uniHomotopy`, `gammaHomotopy`,
  `uniHomotopy_deriv_along_path`, `gammaHomotopy_bad_gamma_finite`.
- Definition 1 (`Generic`): `IsGenericallyOn`, `IsProperAlgebraicSet`, `IsZariskiGeneric`.
- Lemma 1: `not_line_homo_zariskiGeneric`, `not_line_homo_zariskiGeneric_witness`,
  `line_homo_finite_inter_of_nonvanishing_line`, `line_homo_avoid_unit_disk_complement`,
  `line_homo_badSet_volume_zero`, `line_homo_avoid_ae`, `dense_line_homo_avoid`.
- Subsection 2.4 (`Reductions`): `partialX_mul_liftY`, `dvd_liftY_of_dvd_self_partialX`.

## Formalization notes

In Section 2.3 of `main.tex`, Lemma 1 asserts that for a
fixed $q \in \mathbb{C}^m$ and proper algebraic set $Y \subsetneq \mathbb{C}^m$, a generic point
$p \in \mathbb{C}^m$ satisfies $(1 - t)p + t q \in \mathbb{C}^m \setminus Y$ for all
$t \in [0, 1)$. Under the paper's Zariski definition of genericity (Definition 1), this
fails already for $m = 1$, $Y = \{0\}$, and $q = 1$, because the bad parameter set is the infinite
negative real ray $(-\infty, 0]$, which is Zariski-dense in $\mathbb{C}$
(`not_line_homo_zariskiGeneric`, `not_line_homo_zariskiGeneric_witness`). We prove the
Zariski-generic finite-intersection bound (`line_homo_finite_inter_of_nonvanishing_line`), the
1D ray-complement bound (`line_homo_avoid_unit_disk_complement`), and the general $\mathbb{C}^m$
Lebesgue measure-zero / almost-everywhere / dense-complement avoidance repair
(`line_homo_badSet_volume_zero`, `line_homo_avoid_ae`, `dense_line_homo_avoid`).
-/

@[expose] public section

namespace Papers.arxiv_1008_3596

open Polynomial

/-! ## Bivariate Polynomials in `Polynomial R[X]` -/

section BivariatePolynomial
variable {R : Type*} [CommRing R]

private lemma sum_coeff_eq {S : Type*} [Semiring S] {ι : Type*} (s : Finset ι)
    (f : ι → S[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Evaluate a bivariate polynomial `f ∈ Polynomial R[X]` at `y = y₀`, yielding a univariate
polynomial in `R[X]`. -/
noncomputable def evalY (y₀ : R) (f : Polynomial R[X]) : R[X] :=
  f.eval (Polynomial.C y₀)

theorem evalY_def (y₀ : R) (f : Polynomial R[X]) : evalY y₀ f = f.eval (Polynomial.C y₀) := rfl

@[simp, grind =]
theorem evalY_add (y₀ : R) (f g : Polynomial R[X]) :
    evalY y₀ (f + g) = evalY y₀ f + evalY y₀ g :=
  Polynomial.eval_add

@[simp, grind =]
theorem evalY_mul (y₀ : R) (f g : Polynomial R[X]) :
    evalY y₀ (f * g) = evalY y₀ f * evalY y₀ g :=
  Polynomial.eval_mul

@[simp, grind =]
theorem evalY_C (y₀ : R) (p : R[X]) : evalY y₀ (Polynomial.C p) = p :=
  Polynomial.eval_C

@[simp, grind =]
theorem evalY_X (y₀ : R) : evalY y₀ (Polynomial.X : Polynomial R[X]) = Polynomial.C y₀ :=
  Polynomial.eval_X

@[simp, grind =]
theorem evalY_monomial (y₀ : R) (d : ℕ) (p : R[X]) :
    evalY y₀ (Polynomial.monomial d p) = p * Polynomial.C (y₀ ^ d) := by
  simp [evalY_def, Polynomial.eval_monomial]

/-- Evaluate a bivariate polynomial `f ∈ Polynomial R[X]` at `x = x₀`, yielding a univariate
polynomial in `R[X]`. -/
noncomputable def evalX (x₀ : R) (f : Polynomial R[X]) : R[X] :=
  f.map (Polynomial.evalRingHom x₀)

theorem evalX_def (x₀ : R) (f : Polynomial R[X]) :
    evalX x₀ f = f.map (Polynomial.evalRingHom x₀) := rfl

@[simp, grind =]
theorem evalX_add (x₀ : R) (f g : Polynomial R[X]) :
    evalX x₀ (f + g) = evalX x₀ f + evalX x₀ g :=
  Polynomial.map_add _

@[simp, grind =]
theorem evalX_mul (x₀ : R) (f g : Polynomial R[X]) :
    evalX x₀ (f * g) = evalX x₀ f * evalX x₀ g :=
  Polynomial.map_mul _

theorem evalY_eval_comm (x₀ y₀ : R) (f : Polynomial R[X]) :
    (evalY y₀ f).eval x₀ = (evalX x₀ f).eval y₀ := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial d p => simp [evalX_def, Polynomial.eval_monomial]

/-- The degree of `f ∈ Polynomial R[X]` with respect to `y`. -/
noncomputable def degY (f : Polynomial R[X]) : ℕ :=
  f.natDegree

theorem degY_def (f : Polynomial R[X]) : degY f = f.natDegree := rfl

/-- The degree of `f ∈ Polynomial R[X]` with respect to `x`. -/
noncomputable def degX (f : Polynomial R[X]) : ℕ :=
  f.support.sup fun d ↦ (f.coeff d).natDegree

theorem degX_def (f : Polynomial R[X]) : degX f = f.support.sup fun d ↦ (f.coeff d).natDegree := rfl

/-- The 2-tuple degree `[deg_x(f), deg_y(f)]` of a bivariate polynomial `f ∈ Polynomial R[X]`. -/
noncomputable def bidegree (f : Polynomial R[X]) : ℕ × ℕ :=
  (degX f, degY f)

theorem bidegree_def (f : Polynomial R[X]) : bidegree f = (degX f, degY f) := rfl

/-- Extract the coefficient of `x^j` in `f ∈ Polynomial R[X]` as a univariate polynomial in `y`. -/
noncomputable def coeffXPoly (f : Polynomial R[X]) (j : ℕ) : R[X] :=
  ∑ d ∈ f.support, Polynomial.monomial d ((f.coeff d).coeff j)

theorem coeffXPoly_def (f : Polynomial R[X]) (j : ℕ) :
    coeffXPoly f j = ∑ d ∈ f.support, Polynomial.monomial d ((f.coeff d).coeff j) := rfl

@[simp, grind =]
theorem coeff_coeffXPoly (f : Polynomial R[X]) (j d : ℕ) :
    (coeffXPoly f j).coeff d = (f.coeff d).coeff j := by
  rw [coeffXPoly_def, sum_coeff_eq]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd; simp [Polynomial.coeff_monomial, hkd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hd, Polynomial.coeff_zero]
    intro k hk
    have hkd : k ≠ d := fun h ↦ hd (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkd]

/-- Reconstruct `f ∈ Polynomial R[X]` from its `x`-coefficient polynomials `c_0(y), ..., c_m(y)`. -/
theorem eq_sum_coeffXPoly (f : Polynomial R[X]) {m : ℕ} (hm : degX f ≤ m) :
    f = ∑ j ∈ Finset.range (m + 1),
      (coeffXPoly f j).map Polynomial.C * Polynomial.C (Polynomial.X ^ j) := by
  ext d j
  rw [sum_coeff_eq, sum_coeff_eq]
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_map, coeff_coeffXPoly]
  by_cases hj : j ≤ m
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Polynomial.coeff_X_pow, hkj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
  · have hjd : (f.coeff d).natDegree < j := by
      by_cases hd : d ∈ f.support
      · exact lt_of_le_of_lt ((Finset.le_sup hd).trans hm) (not_le.mp hj)
      · rw [Polynomial.notMem_support_iff.mp hd, Polynomial.natDegree_zero]; omega
    rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hjd]
    intro k hk
    have hkj : j ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.coeff_X_pow, hkj]

/-- Embed a univariate polynomial in `x` into `Polynomial R[X]`. -/
noncomputable def liftX (p : R[X]) : Polynomial R[X] :=
  Polynomial.C p

/-- Embed a univariate polynomial in `y` into `Polynomial R[X]`. -/
noncomputable def liftY (q : R[X]) : Polynomial R[X] :=
  q.map Polynomial.C

theorem liftX_def (p : R[X]) : liftX p = Polynomial.C p := rfl

theorem liftY_def (q : R[X]) : liftY q = q.map Polynomial.C := rfl

@[simp, grind =]
theorem evalY_liftY (y₀ : R) (q : R[X]) : evalY y₀ (liftY q) = Polynomial.C (q.eval y₀) := by
  rw [evalY_def, liftY_def, Polynomial.eval_map_apply]

/-- Partial derivative with respect to `x` on `Polynomial R[X]`. -/
noncomputable def partialX (f : Polynomial R[X]) : Polynomial R[X] :=
  ∑ d ∈ f.support, Polynomial.monomial d (Polynomial.derivative (f.coeff d))

theorem partialX_def (f : Polynomial R[X]) :
    partialX f = ∑ d ∈ f.support, Polynomial.monomial d (Polynomial.derivative (f.coeff d)) := rfl

@[simp, grind =]
theorem coeff_partialX (f : Polynomial R[X]) (d : ℕ) :
    (partialX f).coeff d = Polynomial.derivative (f.coeff d) := by
  rw [partialX_def, sum_coeff_eq]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd; simp [Polynomial.coeff_monomial, hkd]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hd, Polynomial.derivative_zero]
    intro k hk
    have hkd : k ≠ d := fun h ↦ hd (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkd]

/-- Any polynomial depending only on `y` has zero `x`-partial derivative. -/
theorem partialX_liftY (q : R[X]) : partialX (liftY q) = 0 := by
  ext d
  simp [liftY_def, Polynomial.derivative_C]

/-- Product rule `(f(x, y) g(y))_x = f_x(x, y) g(y)` in `Polynomial R[X]`. -/
theorem partialX_mul_liftY (f : Polynomial R[X]) (q : R[X]) :
    partialX (f * liftY q) = partialX f * liftY q := by
  ext d j
  simp only [coeff_partialX, liftY_def, Polynomial.coeff_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_map]
  rw [sum_coeff_eq, sum_coeff_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_derivative]
  ring

/-- Canonical conversion from `Polynomial R[X]` to `MvPolynomial (Fin 2) R`. -/
noncomputable def toMvPolynomial (f : Polynomial R[X]) : MvPolynomial (Fin 2) R :=
  f.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem toMvPolynomial_def (f : Polynomial R[X]) :
    toMvPolynomial f =
      f.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1) :=
  rfl

@[simp, grind =]
theorem eval_toMvPolynomial (f : Polynomial R[X]) (x₀ y₀ : R) :
    (toMvPolynomial f).eval ![x₀, y₀] = (evalY y₀ f).eval x₀ := by
  rw [toMvPolynomial_def, evalY_def]
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, ihp, ihq]
  | monomial d p =>
    simp only [Polynomial.eval₂_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval_monomial, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    congr 1
    induction p using Polynomial.induction_on' with
    | add a b iha ihb =>
      simp only [Polynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, iha, ihb]
    | monomial k c =>
      simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

end BivariatePolynomial

/-! ## Section 2.4: Variable Separation via GCD -/

section Reductions
variable {R : Type*} [CommRing R]

/-- If `F(x, y) = f(x, y) g(y)` in `Polynomial R[X]` with `IsCoprime f (partialX f)`, then any
common divisor of `F` and `F_x` divides `g(y)` (Subsection 2.4). -/
theorem dvd_liftY_of_dvd_self_partialX {f h : Polynomial R[X]} {q : R[X]}
    (hcop : IsCoprime f (partialX f)) (hf : h ∣ f * liftY q)
    (hfx : h ∣ partialX (f * liftY q)) : h ∣ liftY q := by
  rw [partialX_mul_liftY] at hfx
  obtain ⟨u, v, huv⟩ := hcop
  have hmul : h ∣ (u * f + v * partialX f) * liftY q := by
    calc h ∣ u * (f * liftY q) + v * (partialX f * liftY q) :=
          dvd_add (dvd_mul_of_dvd_right hf u) (dvd_mul_of_dvd_right hfx v)
      _ = (u * f + v * partialX f) * liftY q := by ring
  rwa [huv, one_mul] at hmul

end Reductions

/-! ## Section 2.1: Univariate Homotopy and the Gamma Trick -/

section UnivariateHomotopy

/-- The `k`-th `d`-th root of unity `z_k^0 = exp(2 k π i / d)` (Eq. (1)). -/
noncomputable def unityRoot (d k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / d)

theorem unityRoot_def (d k : ℕ) :
    unityRoot d k = Complex.exp (2 * Real.pi * Complex.I * k / d) := rfl

/-- Every `unityRoot d k` satisfies `z^d = 1` when `d ≠ 0`. -/
theorem unityRoot_pow_eq_one {d : ℕ} (hd : d ≠ 0) (k : ℕ) : unityRoot d k ^ d = 1 := by
  rw [unityRoot_def, ← Complex.exp_nat_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I * k / d) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hd0]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Straight-line univariate homotopy `H(z, t) = t f(z) + (1 - t)(z^d - 1)`
(Eq. (2)). -/
noncomputable def uniHomotopy (f : ℂ[X]) (d : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * f.eval z + (1 - (t : ℂ)) * (z ^ d - 1)

theorem uniHomotopy_def (f : ℂ[X]) (d : ℕ) (z : ℂ) (t : ℝ) :
    uniHomotopy f d z t = (t : ℂ) * f.eval z + (1 - (t : ℂ)) * (z ^ d - 1) := rfl

/-- Gamma-trick modified univariate homotopy `H(z, t) = t f(z) + e^{iθ}(1 - t)(z^d - 1)`
(Eq. (4)). -/
noncomputable def gammaHomotopy (f : ℂ[X]) (d : ℕ) (θ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * f.eval z + Complex.exp (Complex.I * θ) * (1 - (t : ℂ)) * (z ^ d - 1)

theorem gammaHomotopy_def (f : ℂ[X]) (d : ℕ) (θ : ℝ) (z : ℂ) (t : ℝ) :
    gammaHomotopy f d θ z t =
      (t : ℂ) * f.eval z + Complex.exp (Complex.I * θ) * (1 - (t : ℂ)) * (z ^ d - 1) := rfl

@[simp, grind =]
theorem gammaHomotopy_zero_unityRoot (f : ℂ[X]) {d : ℕ} (hd : d ≠ 0) (θ : ℝ) (k : ℕ) :
    gammaHomotopy f d θ (unityRoot d k) 0 = 0 := by
  simp [gammaHomotopy_def, unityRoot_pow_eq_one hd k]

@[simp, grind =]
theorem gammaHomotopy_one (f : ℂ[X]) (d : ℕ) (θ : ℝ) (z : ℂ) :
    gammaHomotopy f d θ z 1 = f.eval z := by
  simp [gammaHomotopy_def]

/-- Implicit differentiation ODE along a smooth solution curve `z_k(t)` of `H(z_k(t), t) = 0`
(Eq. (3)). -/
theorem uniHomotopy_deriv_along_path (f : ℂ[X]) (d : ℕ) {z : ℝ → ℂ} {t : ℝ} {z' : ℂ}
    (hz : HasDerivAt z z' t) (hpath : ∀ s : ℝ, uniHomotopy f d (z s) s = 0) :
    ((t : ℂ) * f.derivative.eval (z t) + (1 - (t : ℂ)) * ((d : ℂ) * z t ^ (d - 1))) * z' +
      (f.eval (z t) - (z t ^ d - 1)) = 0 := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h1t : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ)) (-1) t := by
    have hsub := (hasDerivAt_const t (1 : ℂ)).sub ht
    convert hsub using 1
    simp
  have hf : HasDerivAt (fun s : ℝ ↦ f.eval (z s)) (f.derivative.eval (z t) * z') t := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using (f.hasDerivAt (z t)).scomp t hz
  have hpow : HasDerivAt (fun s : ℝ ↦ z s ^ d - 1) ((d : ℂ) * z t ^ (d - 1) * z') t := by
    simpa using (hz.pow d).sub_const 1
  have hH : HasDerivAt (fun s : ℝ ↦ uniHomotopy f d (z s) s)
      (1 * f.eval (z t) + (t : ℂ) * (f.derivative.eval (z t) * z') +
        ((-1) * (z t ^ d - 1) + (1 - (t : ℂ)) * ((d : ℂ) * z t ^ (d - 1) * z'))) t := by
    unfold uniHomotopy
    exact (ht.mul hf).add (h1t.mul hpow)
  have hzero : HasDerivAt (fun s : ℝ ↦ uniHomotopy f d (z s) s) 0 t := by
    simpa [hpath] using hasDerivAt_const t (0 : ℂ)
  have heq := hH.unique hzero
  linear_combination heq

/-- Algebraic gamma-trick finiteness: for a polynomial `f ∈ ℂ[X]` coprime to `X^d - 1` (`d ≥ 1`),
there are only finitely many unimodular parameters `γ ∈ ℂ` (`‖γ‖ = 1`, i.e., `γ = e^{iθ}`) for
which `t f(z) + γ(1 - t)(z^d - 1)` and its `z`-derivative share a common root
`(z, t) ∈ ℂ × (0, 1)`. -/
theorem gammaHomotopy_bad_gamma_finite {f : ℂ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime f (X ^ d - 1)) :
    {γ : ℂ | ‖γ‖ = 1 ∧ ∃ (z : ℂ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (t : ℂ) * f.eval z + γ * (1 - (t : ℂ)) * (z ^ d - 1) = 0 ∧
      (t : ℂ) * f.derivative.eval z + γ * (1 - (t : ℂ)) * ((d : ℂ) * z ^ (d - 1)) = 0}.Finite := by
  let Q : ℂ[X] := C (d : ℂ) * X ^ (d - 1) * f - (X ^ d - 1) * f.derivative
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hdiv : (X ^ d - 1) ∣ C (d : ℂ) * X ^ (d - 1) * f :=
      ⟨f.derivative, sub_eq_zero.mp hQ0⟩
    have hdiv1 : (X ^ d - 1) ∣ C (d : ℂ) * X ^ (d - 1) :=
      hcop.symm.dvd_of_dvd_mul_right hdiv
    have hdeg_le : (X ^ d - 1 : ℂ[X]).natDegree ≤ (C (d : ℂ) * X ^ (d - 1) : ℂ[X]).natDegree := by
      refine Polynomial.natDegree_le_of_dvd hdiv1 ?_
      simp [show d ≠ 0 by omega]
    have hdeg1 : (X ^ d - 1 : ℂ[X]).natDegree = d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp; omega
    have hdeg2 : (C (d : ℂ) * X ^ (d - 1) : ℂ[X]).natDegree ≤ d - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    omega
  refine (Q.roots.toFinset.image fun z ↦ -(f.eval z / (z ^ d - 1)) *
    ((‖z ^ d - 1‖ / ‖f.eval z‖ : ℝ) : ℂ)).finite_toSet.subset ?_
  rintro γ ⟨hγ_norm, z, t, ⟨ht0, ht1⟩, hH, hdH⟩
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_ne : (1 - (t : ℂ)) ≠ 0 := by
    intro h
    have : (1 - t : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast h)
    linarith
  have hfz_ne : f.eval z ≠ 0 := by
    intro hfz
    have hzd : z ^ d - 1 = 0 := by
      rw [hfz, mul_zero, zero_add] at hH
      have hγ_ne : γ ≠ 0 := fun h ↦ by simp [h] at hγ_norm
      exact (mul_eq_zero.mp hH).resolve_left (mul_ne_zero hγ_ne h1t_ne)
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (Polynomial.eval z) huv
    simp [hfz, hzd] at this
  have hzd_ne : z ^ d - 1 ≠ 0 := by
    intro hzd
    rw [hzd, mul_zero, add_zero] at hH
    exact hfz_ne ((mul_eq_zero.mp hH).resolve_left ht_ne)
  have hγ_ne : γ ≠ 0 := fun h ↦ by simp [h] at hγ_norm
  have hQz : Q.eval z = 0 := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : γ * (1 - (t : ℂ)) * (z ^ d - 1) = -((t : ℂ) * f.eval z) :=
      eq_neg_of_add_eq_zero_right hH
    have h2 : γ * (1 - (t : ℂ)) * ((d : ℂ) * z ^ (d - 1)) = -((t : ℂ) * f.derivative.eval z) :=
      eq_neg_of_add_eq_zero_right hdH
    have hmul :
        (γ * (1 - (t : ℂ))) * ((d : ℂ) * z ^ (d - 1) * f.eval z -
          (z ^ d - 1) * f.derivative.eval z) = 0 := by
      calc (γ * (1 - (t : ℂ))) * ((d : ℂ) * z ^ (d - 1) * f.eval z -
            (z ^ d - 1) * f.derivative.eval z)
          = (γ * (1 - (t : ℂ)) * ((d : ℂ) * z ^ (d - 1))) * f.eval z -
              (γ * (1 - (t : ℂ)) * (z ^ d - 1)) * f.derivative.eval z := by ring
        _ = (-((t : ℂ) * f.derivative.eval z)) * f.eval z -
              (-((t : ℂ) * f.eval z)) * f.derivative.eval z := by rw [h1, h2]
        _ = 0 := by ring
    have hfac := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hγ_ne h1t_ne)
    simpa [mul_assoc] using hfac
  have hz_mem : z ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr hQz)
  refine Finset.mem_image.mpr ⟨z, hz_mem, ?_⟩
  have hγ_eq : γ = -(f.eval z / (z ^ d - 1)) * (((t / (1 - t) : ℝ) : ℂ)) := by
    rw [← sub_eq_zero]
    push_cast
    field_simp [h1t_ne, hzd_ne]
    linear_combination hH
  have hnorm_eq : 1 = (‖f.eval z‖ / ‖z ^ d - 1‖) * (t / (1 - t)) := by
    have h := congrArg norm hγ_eq
    rw [hγ_norm, norm_mul, norm_neg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ht0.le h1t_pos.le)] at h
    exact h
  have hratio : t / (1 - t) = ‖z ^ d - 1‖ / ‖f.eval z‖ := by
    have hf_pos : 0 < ‖f.eval z‖ := norm_pos_iff.mpr hfz_ne
    have hzd_pos : 0 < ‖z ^ d - 1‖ := norm_pos_iff.mpr hzd_ne
    field_simp [hf_pos.ne', hzd_pos.ne'] at hnorm_eq ⊢
    linarith
  rw [hratio] at hγ_eq
  exact hγ_eq.symm

end UnivariateHomotopy

/-! ## Section 2.2–2.3: Genericity and Line-Homotopy Avoidance -/

section GenericityAndLineHomotopy

/-- A property `P` holds **generically** on a topological space `X` if the failure locus is
contained in a proper closed subset `Y ⊂ X` (`Define [Generic]`). -/
def IsGenericallyOn {X : Type*} [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∃ Y : Set X, IsClosed Y ∧ Y ≠ Set.univ ∧ {x | ¬ P x} ⊆ Y

theorem isGenericallyOn_def {X : Type*} [TopologicalSpace X] (P : X → Prop) :
    IsGenericallyOn P ↔ ∃ Y : Set X, IsClosed Y ∧ Y ≠ Set.univ ∧ {x | ¬ P x} ⊆ Y :=
  Iff.rfl

/-- A subset `Y ⊆ ℂ^m` is a **proper algebraic set** if there exists a nonzero polynomial
`g ∈ ℂ[X_1, ..., X_m]` vanishing identically on `Y`. -/
def IsProperAlgebraicSet {m : ℕ} (Y : Set (Fin m → ℂ)) : Prop :=
  ∃ g : MvPolynomial (Fin m) ℂ, g ≠ 0 ∧ ∀ x ∈ Y, g.eval x = 0

/-- A property `P` on `ℂ^m` holds **Zariski-generically** if its failure locus is contained in a
proper algebraic set (Definition 1). -/
def IsZariskiGeneric {m : ℕ} (P : (Fin m → ℂ) → Prop) : Prop :=
  ∃ Y : Set (Fin m → ℂ), IsProperAlgebraicSet Y ∧ {x | ¬ P x} ⊆ Y

/-- **Counterexample to Lemma 1 under Zariski-genericity**: for `m = 1`,
`Y = {0} ⊂ ℂ` (a proper algebraic set), and `q = 1`, every proper algebraic set `Z ⊂ ℂ` misses
some point `p` on the negative real ray `(-∞, 0]`, so the open segment `(1 - t)p + t q`
(`t ∈ [0, 1)`) intersects `Y` at `t = -p / (1 - p)`. -/
theorem not_line_homo_zariskiGeneric :
    ∃ (Y : Set (Fin 1 → ℂ)) (q : Fin 1 → ℂ),
      IsProperAlgebraicSet Y ∧
      ¬ IsZariskiGeneric (fun p : Fin 1 → ℂ ↦
        ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → (1 - (t : ℂ)) • p + (t : ℂ) • q ∉ Y) := by
  refine ⟨{x : Fin 1 → ℂ | x 0 = 0}, fun _ ↦ (1 : ℂ),
    ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, fun x hx ↦ by simpa using hx⟩, ?_⟩
  rintro ⟨Z, ⟨g, hg0, hgZ⟩, hsub⟩
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] ℂ[X] :=
    (MvPolynomial.finSuccEquiv ℂ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
  let g₁ : ℂ[X] := e g
  have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hg0 (e.injective (h0.trans (map_zero e).symm))
  have he_eq : (e : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X]) =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  have hg₁_eval : ∀ (h : MvPolynomial (Fin 1) ℂ) (z : ℂ),
      (e h).eval z = h.eval (fun _ : Fin 1 ↦ z) := by
    intro h z
    change ((e : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X]) h).eval z = h.eval (fun _ : Fin 1 ↦ z)
    rw [he_eq]
    induction h using MvPolynomial.induction_on with
    | C c => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul_X p i ih =>
      fin_cases i
      simp [ih]
  have hbad_eq :
      ({p : Fin 1 → ℂ | ∃ r : ℝ, 0 ≤ r ∧ p 0 = -(r : ℂ)} : Set (Fin 1 → ℂ)) =
        (fun r : ℝ ↦ (fun _ : Fin 1 ↦ -(r : ℂ))) '' Set.Ici (0 : ℝ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
    refine ⟨fun ⟨r, hr, hp⟩ ↦ ⟨r, hr, funext fun i ↦ by fin_cases i; exact hp.symm⟩,
      fun ⟨r, hr, hp⟩ ↦ ⟨r, hr, by rw [← hp]⟩⟩
  have hbad_inf :
      ({p : Fin 1 → ℂ | ∃ r : ℝ, 0 ≤ r ∧ p 0 = -(r : ℂ)} : Set (Fin 1 → ℂ)).Infinite := by
    rw [hbad_eq]
    refine Set.Infinite.image (fun r₁ _ r₂ _ h ↦ ?_) (Set.Ici_infinite (0 : ℝ))
    have h0 := congrFun h 0
    simp only [neg_inj, Complex.ofReal_inj] at h0
    exact h0
  have hZ_fin : Z.Finite := by
    refine (g₁.roots.toFinset.image fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)).finite_toSet.subset ?_
    intro p hpZ
    refine Finset.mem_image.mpr
      ⟨p 0, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg₁0).mpr ?_),
        funext fun i ↦ by fin_cases i; rfl⟩
    change g₁.eval (p 0) = 0
    rw [hg₁_eval]
    have hp_eq : (fun _ : Fin 1 ↦ p 0) = p := funext fun i ↦ by fin_cases i; rfl
    rw [hp_eq]
    exact hgZ p hpZ
  obtain ⟨p, ⟨r, hr0, hp0⟩, hpZ⟩ := (hbad_inf.sdiff hZ_fin).nonempty
  have hnotP : ¬ (∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 →
      (1 - (t : ℂ)) • p + (t : ℂ) • (fun _ : Fin 1 ↦ (1 : ℂ)) ∉
        {x : Fin 1 → ℂ | x 0 = 0}) := by
    intro hall
    have hr1 : 0 < r + 1 := by linarith
    refine hall (r / (r + 1)) ⟨div_nonneg hr0 hr1.le, (div_lt_one hr1).mpr (by linarith)⟩ ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, mul_one]
    push_cast
    have hr1c : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast hr1.ne'
    field_simp [hr1c]
    ring
  exact hpZ (hsub hnotP)

/-- **Repaired Lemma 1 (real-codimension-one avoidance)**: for `m = 1`, `Y = {0}`, and `q = 1`,
for every `p ∈ ℂ` outside the negative real ray `(-∞, 0]` (a proper real semi-algebraic set of
Lebesgue measure zero), the entire half-open segment `(1 - t)p + t q` (`t ∈ [0, 1)`) lies in
`ℂ \ Y`. -/
theorem line_homo_avoid_unit_disk_complement (p : ℂ)
    (hp : ¬ (p.im = 0 ∧ p.re ≤ 0)) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (1 - (t : ℂ)) * p + (t : ℂ) * 1 ≠ 0 := by
  intro heq
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have hp_eq : p = -((t / (1 - t) : ℝ) : ℂ) := by
    have h1c : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast h1t
    rw [← sub_eq_zero]
    push_cast
    field_simp [h1c]
    linear_combination heq
  apply hp
  rw [hp_eq]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    Left.neg_nonpos_iff, true_and]
  exact div_nonneg ht.1 (by linarith [ht.2])

/-- **Repaired Lemma 1 (Zariski-generic finite intersection)**: for any proper algebraic set
`Y ⊂ ℂ^m` (witnessed by a nonzero polynomial `g`) and any `q ∈ ℂ^m`, if `g` does not vanish
identically along the complex line `s ↦ (1 - s) p + s q`, then the real open segment
`t ↦ (1 - t) p + t q` (`t ∈ [0, 1)`) meets `Y` in only finitely many points. -/
theorem line_homo_finite_inter_of_nonvanishing_line {m : ℕ}
    {Y : Set (Fin m → ℂ)} {g : MvPolynomial (Fin m) ℂ} (hgY : ∀ x ∈ Y, g.eval x = 0)
    (p q : Fin m → ℂ)
    (hline : ∃ s : ℂ, g.eval ((1 - s) • p + s • q) ≠ 0) :
    {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ (1 - (t : ℂ)) • p + (t : ℂ) • q ∈ Y}.Finite := by
  let lineHom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval fun i : Fin m ↦ Polynomial.C (p i) * (1 - Polynomial.X) +
      Polynomial.C (q i) * Polynomial.X
  let P : ℂ[X] := lineHom g
  have hPeval : ∀ (h : MvPolynomial (Fin m) ℂ) (s : ℂ),
      (lineHom h).eval s = h.eval ((1 - s) • p + s • q) := by
    intro h s
    induction h using MvPolynomial.induction_on with
    | C c => simp [lineHom]
    | add a b iha ihb => simp [lineHom, iha, ihb]
    | mul_X a i ih =>
      simp only [lineHom, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih]
      ring
  have hP0 : P ≠ 0 := by
    obtain ⟨s, hs⟩ := hline
    intro h0
    have h0s := congrArg (Polynomial.eval s) h0
    rw [Polynomial.eval_zero] at h0s
    change (lineHom g).eval s = 0 at h0s
    rw [hPeval] at h0s
    exact hs h0s
  have hinj : Set.InjOn (fun t : ℝ ↦ (t : ℂ))
      ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' (P.roots.toFinset : Set ℂ)) :=
    fun _ _ _ _ h ↦ Complex.ofReal_injective h
  refine (P.roots.toFinset.preimage (fun t : ℝ ↦ (t : ℂ)) hinj).finite_toSet.subset ?_
  intro t ht
  rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
  change (lineHom g).eval (t : ℂ) = 0
  rw [hPeval]
  exact hgY _ ht.2

/-- Non-degenerate counterexample witness for Lemma 1 under Zariski-genericity:
`Y = {0} ⊂ ℂ` is a nonempty proper algebraic set, `q = 1 ∉ Y`, and the bad locus `(-∞, 0]` is
not contained in any proper algebraic set. -/
theorem not_line_homo_zariskiGeneric_witness :
    ∃ (Y : Set (Fin 1 → ℂ)) (q : Fin 1 → ℂ),
      IsProperAlgebraicSet Y ∧ Y.Nonempty ∧ q ∉ Y ∧
      ¬ IsZariskiGeneric (fun p : Fin 1 → ℂ ↦
        ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → (1 - (t : ℂ)) • p + (t : ℂ) • q ∉ Y) := by
  refine ⟨{x : Fin 1 → ℂ | x 0 = 0}, fun _ ↦ (1 : ℂ),
    ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, fun x hx ↦ by simpa using hx⟩,
    ⟨0, rfl⟩, by simp, ?_⟩
  rintro ⟨Z, ⟨g, hg0, hgZ⟩, hsub⟩
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] ℂ[X] :=
    (MvPolynomial.finSuccEquiv ℂ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
  have hg₁0 : e g ≠ 0 := fun h0 ↦ hg0 (e.injective (h0.trans (map_zero e).symm))
  have he_eq : (e : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X]) =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  have he_eval : ∀ (h : MvPolynomial (Fin 1) ℂ) (z : ℂ),
      (e h).eval z = h.eval (fun _ : Fin 1 ↦ z) := by
    intro h z
    change ((e : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ[X]) h).eval z = h.eval (fun _ : Fin 1 ↦ z)
    rw [he_eq]
    induction h using MvPolynomial.induction_on with
    | C c => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul_X p i ih => fin_cases i; simp [ih]
  have hbad_inf :
      ((fun r : ℝ ↦ (fun _ : Fin 1 ↦ -(r : ℂ))) '' Set.Ici (0 : ℝ)).Infinite := by
    refine Set.Infinite.image (fun r₁ _ r₂ _ h ↦ ?_) (Set.Ici_infinite (0 : ℝ))
    have h0 := congrFun h 0
    simp only [neg_inj, Complex.ofReal_inj] at h0
    exact h0
  have hZ_fin : Z.Finite := by
    refine ((e g).roots.toFinset.image fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)).finite_toSet.subset ?_
    intro p hpZ
    refine Finset.mem_image.mpr
      ⟨p 0, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg₁0).mpr ?_),
        funext fun i ↦ by fin_cases i; rfl⟩
    change (e g).eval (p 0) = 0
    rw [he_eval]
    have hp_eq : (fun _ : Fin 1 ↦ p 0) = p := funext fun i ↦ by fin_cases i; rfl
    rw [hp_eq]
    exact hgZ p hpZ
  obtain ⟨p, ⟨r, hr0, rfl⟩, hpZ⟩ := (hbad_inf.sdiff hZ_fin).nonempty
  refine hpZ (hsub fun hall ↦ ?_)
  have hr0' : 0 ≤ r := hr0
  have hr1 : 0 < r + 1 := by linarith
  refine hall (r / (r + 1)) ⟨div_nonneg hr0' hr1.le, (div_lt_one hr1).mpr (by linarith)⟩ ?_
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  push_cast
  have hr1c : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast hr1.ne'
  field_simp [hr1c]
  ring

private lemma continuous_mvPoly_eval {m : ℕ} (h : MvPolynomial (Fin m) ℂ) :
    Continuous fun v : Fin m → ℂ ↦ h.eval v := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    simp_rw [MvPolynomial.eval_C]
    exact continuous_const
  | add a b iha ihb =>
    simp_rw [MvPolynomial.eval_add]
    exact iha.add ihb
  | mul_X a i ih =>
    simp_rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact ih.mul (continuous_apply i)

private lemma measurableSet_rayBadSet {m : ℕ} (h : MvPolynomial (Fin m) ℂ) :
    MeasurableSet
      {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 ∧ h.eval ((u : ℂ) • v) = 0} := by
  have heq :
      {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 ∧ h.eval ((u : ℂ) • v) = 0} =
        ⋃ n : ℕ, {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Icc (1 / ((n : ℝ) + 1)) 1 ∧
          h.eval ((u : ℂ) • v) = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, hzero⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu0
      exact ⟨n, u, ⟨hn.le, hu1⟩, hzero⟩
    · rintro ⟨n, u, ⟨hn, hu1⟩, hzero⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨u, ⟨lt_of_lt_of_le hpos hn, hu1⟩, hzero⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ IsClosed.measurableSet ?_
  let K : Set ℝ := Set.Icc (1 / ((n : ℝ) + 1)) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (K × (Fin m → ℂ)) := {p | h.eval ((p.1.1 : ℂ) • p.2) = 0}
  have hS : IsClosed S :=
    isClosed_singleton.preimage <|
      (continuous_mvPoly_eval h).comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          continuous_snd)
  have himg :
      Prod.snd '' S = {v : Fin m → ℂ | ∃ u : ℝ, u ∈ K ∧ h.eval ((u : ℂ) • v) = 0} := by
    ext v
    simp only [Set.mem_image, Prod.exists, S, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨u, hu, _, hzero, hv⟩ ↦ ⟨u, hu, hv ▸ hzero⟩,
      fun ⟨u, hu, hzero⟩ ↦ ⟨u, hu, v, hzero, rfl⟩⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace S hS

private lemma exp_ofReal_mul_I_injOn :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn1 : (-1 : ℝ) < (n : ℝ) := by nlinarith [hθ₁.1, hθ₂.2]
  have hn2 : (n : ℝ) < (1 : ℝ) := by nlinarith [hθ₁.2, hθ₂.1]
  have hn1' : (-1 : ℤ) < n := by exact_mod_cast hn1
  have hn2' : n < (1 : ℤ) := by exact_mod_cast hn2
  have hn0 : n = 0 := by omega
  subst hn0
  simpa using him

private lemma measurePreserving_smul_expI (m : ℕ) (θ : ℝ) :
    MeasureTheory.MeasurePreserving
      (fun v : Fin m → ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) • v)
      MeasureTheory.volume MeasureTheory.volume := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let uInv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_inv : u * uInv = 1 := by simp [u, uInv, ← Complex.exp_add]
  have hinv_u : uInv * u = 1 := by simp [u, uInv, ← Complex.exp_add]
  let f : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
      invFun := fun z ↦ uInv * z
      left_inv := fun z ↦ by
        change uInv * (u * z) = z
        rw [← mul_assoc, hinv_u, one_mul]
      right_inv := fun z ↦ by
        change u * (uInv * z) = z
        rw [← mul_assoc, hu_inv, one_mul]
      norm_map' := fun z ↦ by
        change ‖u * z‖ = ‖z‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] }
  have h1 : MeasureTheory.MeasurePreserving (fun z : ℂ ↦ u * z)
      MeasureTheory.volume MeasureTheory.volume := f.measurePreserving
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h1

private lemma volume_rayBadSet_eq_zero {m : ℕ} {h : MvPolynomial (Fin m) ℂ} (hh : h ≠ 0) :
    MeasureTheory.volume
      {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 ∧ h.eval ((u : ℂ) • v) = 0} = 0 := by
  let B : Set (Fin m → ℂ) :=
    {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 ∧ h.eval ((u : ℂ) • v) = 0}
  have hB_meas : MeasurableSet B := measurableSet_rayBadSet h
  have hex : ∃ k₀ ∈ Finset.range (h.totalDegree + 1), h.homogeneousComponent k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hh
    rw [← MvPolynomial.sum_homogeneousComponent h]
    exact Finset.sum_eq_zero hall
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
  let Z : Set (Fin m → ℂ) := {v | (h.homogeneousComponent k₀).eval v = 0}
  have hZ_vol : MeasureTheory.volume Z = 0 :=
    MvPolynomial.volume_setOfPred_eval_eq_zero _ hk₀_ne
  let I : Set ℝ := Set.Ico (0 : ℝ) (2 * Real.pi)
  have hslice_fin : ∀ v, v ∉ Z →
      ({θ : ℝ | θ ∈ I ∧ Complex.exp ((θ : ℂ) * Complex.I) • v ∈ B}).Finite := by
    intro v hvZ
    let P : ℂ[X] := ∑ k ∈ Finset.range (h.totalDegree + 1),
      Polynomial.C ((h.homogeneousComponent k).eval v) * Polynomial.X ^ k
    have hPeval : ∀ z : ℂ, P.eval z = h.eval (z • v) := by
      intro z
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent h]
      rw [← Polynomial.coe_evalRingHom, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [(MvPolynomial.homogeneousComponent_isHomogeneous k h).eval_smul z v, mul_comm]
    have hPne : P ≠ 0 := by
      intro hP0
      have hc : P.coeff k₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
      rw [sum_coeff_eq] at hc
      rw [Finset.sum_eq_single k₀] at hc
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc
        exact hvZ hc
      · intro k _ hkk₀
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkk₀.symm]
      · intro hnot; exact absurd hk₀_mem hnot
    let E : Set ℝ := {θ : ℝ | θ ∈ I ∧ Complex.exp ((θ : ℂ) * Complex.I) • v ∈ B}
    have hsub_img : (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' E ⊆
        (fun z : ℂ ↦ z / (‖z‖ : ℂ)) '' (P.roots.toFinset : Set ℂ) := by
      rintro w ⟨θ, ⟨_, u, ⟨hu0, _⟩, hzero⟩, rfl⟩
      refine ⟨(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        change P.eval ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0
        rw [hPeval, mul_smul]
        exact hzero
      · dsimp only
        have hnorm : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = u := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
        field_simp [hu_ne]
    exact Set.Finite.of_finite_image
      ((P.roots.toFinset.finite_toSet.image _).subset hsub_img)
      (exp_ofReal_mul_I_injOn.mono fun θ hθ ↦ hθ.1)
  let μ : MeasureTheory.Measure ℝ :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict I
  have : MeasureTheory.IsFiniteMeasure μ := by
    constructor
    simp only [μ, I, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
    exact ENNReal.ofReal_lt_top
  let F : ℝ → (Fin m → ℂ) → ENNReal := fun θ v ↦
    B.indicator (1 : (Fin m → ℂ) → ENNReal) (Complex.exp ((θ : ℂ) * Complex.I) • v)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hrot_meas : Measurable fun p : ℝ × (Fin m → ℂ) ↦
        Complex.exp ((p.1 : ℂ) * Complex.I) • p.2 :=
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).smul
          continuous_snd).measurable
    exact (measurable_const.indicator hB_meas).comp hrot_meas
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := MeasureTheory.volume)
    hF_meas.aemeasurable
  have hlhs : ∫⁻ θ, (∫⁻ v, F θ v ∂MeasureTheory.volume) ∂μ =
      MeasureTheory.volume B * μ Set.univ := by
    have hinner : ∀ θ : ℝ, ∫⁻ v, F θ v ∂MeasureTheory.volume = MeasureTheory.volume B := by
      intro θ
      have mp := measurePreserving_smul_expI m θ
      have h1 : ∫⁻ v, B.indicator (1 : (Fin m → ℂ) → ENNReal)
            (Complex.exp ((θ : ℂ) * Complex.I) • v) ∂MeasureTheory.volume =
          ∫⁻ v, B.indicator (1 : (Fin m → ℂ) → ENNReal) v ∂MeasureTheory.volume := by
        have hmeas : Measurable (B.indicator (1 : (Fin m → ℂ) → ENNReal)) :=
          measurable_one.indicator hB_meas
        rw [← MeasureTheory.lintegral_map hmeas mp.measurable, mp.map_eq]
      rw [h1, MeasureTheory.lintegral_indicator_one hB_meas]
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_const]
  have hrhs : ∫⁻ v, (∫⁻ θ, F θ v ∂μ) ∂MeasureTheory.volume = 0 := by
    have hae : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℂ)),
        ∫⁻ θ, F θ v ∂μ = 0 := by
      have hnotZ : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℂ)), v ∉ Z :=
        MeasureTheory.ae_iff.mpr (by simpa using hZ_vol)
      filter_upwards [hnotZ] with v hvZ
      have hF_eq : (fun θ ↦ F θ v) =
          ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) • v) ⁻¹' B).indicator 1 := rfl
      have hpre_meas :
          MeasurableSet ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) • v) ⁻¹' B) :=
        hB_meas.preimage
          (((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).smul continuous_const).measurable)
      rw [hF_eq, MeasureTheory.lintegral_indicator_one hpre_meas,
        MeasureTheory.Measure.restrict_apply' measurableSet_Ico]
      have hset_eq : ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) • v) ⁻¹' B) ∩ I =
          {θ : ℝ | θ ∈ I ∧ Complex.exp ((θ : ℂ) * Complex.I) • v ∈ B} := by
        ext θ
        simp [and_comm]
      rw [hset_eq]
      exact (hslice_fin v hvZ).measure_zero _
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_zero]
  have hprod0 : MeasureTheory.volume B * μ Set.univ = 0 := by
    rw [← hlhs, hswap, hrhs]
  have hμ_ne : μ Set.univ ≠ 0 := by
    simp only [μ, I, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (mul_eq_zero.mp hprod0).resolve_right hμ_ne

/-- **Repaired Lemma 1 (general `ℂ^m` Lebesgue measure-zero bad locus)**: for any proper
algebraic set `Y ⊂ ℂ^m` and any base point `q ∈ ℂ^m`, the set of starting points `p ∈ ℂ^m`
whose half-open segment `(1 - t)p + t q` (`t ∈ [0, 1)`) meets `Y` has Lebesgue measure zero. -/
theorem line_homo_badSet_volume_zero {m : ℕ} {Y : Set (Fin m → ℂ)}
    (hY : IsProperAlgebraicSet Y) (q : Fin m → ℂ) :
    MeasureTheory.volume {p : Fin m → ℂ | ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 - (t : ℂ)) • p + (t : ℂ) • q ∈ Y} = 0 := by
  obtain ⟨g, hg0, hgY⟩ := hY
  let τ : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (q i))
      (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (q i))
      (by
        apply MvPolynomial.algHom_ext
        intro i
        simp)
      (by
        apply MvPolynomial.algHom_ext
        intro i
        simp)
  have hτ_eval : ∀ (p : MvPolynomial (Fin m) ℂ) (v : Fin m → ℂ),
      (τ p).eval v = p.eval (q + v) := by
    intro p v
    change (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (q i)) p).eval v =
      p.eval (q + v)
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul_X a i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Pi.add_apply, ih]
      ring
  let h : MvPolynomial (Fin m) ℂ := τ g
  have hh0 : h ≠ 0 := fun h0 ↦ hg0 (τ.injective (h0.trans (map_zero τ).symm))
  let B : Set (Fin m → ℂ) :=
    {v : Fin m → ℂ | ∃ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 ∧ h.eval ((u : ℂ) • v) = 0}
  have hsub : {p : Fin m → ℂ | ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 - (t : ℂ)) • p + (t : ℂ) • q ∈ Y} ⊆ (fun v ↦ q + v) '' B := by
    rintro p ⟨t, ⟨ht0, ht1⟩, hmem⟩
    refine ⟨p - q, ⟨1 - t, ⟨sub_pos.mpr ht1, by linarith⟩, ?_⟩, add_sub_cancel q p⟩
    rw [hτ_eval]
    have hpt : q + ((1 - t : ℝ) : ℂ) • (p - q) = (1 - (t : ℂ)) • p + (t : ℂ) • q := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      ring
    rw [hpt]
    exact hgY _ hmem
  have htrans : MeasureTheory.volume ((fun v ↦ q + v) '' B) = 0 := by
    have himg : (fun v ↦ q + v) '' B = (fun p ↦ (-q) + p) ⁻¹' B := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hqv⟩ ↦ by rwa [← hqv, neg_add_cancel_left],
        fun hp ↦ ⟨-q + p, hp, add_neg_cancel_left q p⟩⟩
    rw [himg, MeasureTheory.measure_preimage_add]
    exact volume_rayBadSet_eq_zero hh0
  exact MeasureTheory.measure_mono_null hsub htrans

/-- **Repaired Lemma 1 (almost-everywhere avoidance on `ℂ^m`)**: for any proper algebraic set
`Y ⊂ ℂ^m` and any `q ∈ ℂ^m`, for Lebesgue-almost every `p ∈ ℂ^m`, the entire half-open segment
`(1 - t)p + t q` (`t ∈ [0, 1)`) avoids `Y`. -/
theorem line_homo_avoid_ae {m : ℕ} {Y : Set (Fin m → ℂ)}
    (hY : IsProperAlgebraicSet Y) (q : Fin m → ℂ) :
    ∀ᵐ p ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℂ)),
      ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → (1 - (t : ℂ)) • p + (t : ℂ) • q ∉ Y := by
  rw [MeasureTheory.ae_iff]
  have heq :
      {p : Fin m → ℂ | ¬ ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 →
        (1 - (t : ℂ)) • p + (t : ℂ) • q ∉ Y} =
        {p : Fin m → ℂ | ∃ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∧
          (1 - (t : ℂ)) • p + (t : ℂ) • q ∈ Y} := by
    ext p
    simp [and_assoc]
  rw [heq]
  exact line_homo_badSet_volume_zero hY q

/-- **Repaired Lemma 1 (dense-complement avoidance on `ℂ^m`)**: for any proper algebraic set
`Y ⊂ ℂ^m` and any `q ∈ ℂ^m`, the set of starting points `p ∈ ℂ^m` whose half-open segment
`(1 - t)p + t q` (`t ∈ [0, 1)`) avoids `Y` is dense in `ℂ^m`. -/
theorem dense_line_homo_avoid {m : ℕ} {Y : Set (Fin m → ℂ)}
    (hY : IsProperAlgebraicSet Y) (q : Fin m → ℂ) :
    Dense {p : Fin m → ℂ | ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 →
      (1 - (t : ℂ)) • p + (t : ℂ) • q ∉ Y} :=
  MeasureTheory.Measure.dense_of_ae (line_homo_avoid_ae hY q)

end GenericityAndLineHomotopy

end Papers.arxiv_1008_3596
