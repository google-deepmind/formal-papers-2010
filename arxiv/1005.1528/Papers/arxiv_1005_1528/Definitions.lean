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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# Definitions and Arithmetic Infrastructure for $x^4 \pm y^4 = i z^2$ over $\mathbb{Z}[i]$

This module sets up the canonical algebraic and geometric objects used in the formalization of
Najman's paper *The Diophantine equation $x^4 \pm y^4 = i z^2$ in Gaussian integers*
(`arXiv:1005.1528v1`):

1. **The Gaussian rational field $\mathbb{Q}(i)$**: realized as `FractionRing GaussianInt` (`Qi`),
   together with the Gaussian unit `iGauss = ⟨0, 1⟩`, its image `iQi` in `Qi`, the decomposition
   of every element of `Qi` into rational real and imaginary parts, and complex conjugation
   `qiConj : Qi ≃ₐ[ℚ] Qi` whose fixed field is `ℚ`.
2. **Trivial solutions**: `IsTrivialSolution x y z`, defined by `x * y * z = 0`.
3. **The two elliptic curves**: `curvePlus R : y^2 = x^3 + x` (`shortCurve 1 0`) and
   `curveMinus R : y^2 = x^3 - x` (`shortCurve (-1) 0`, identical to
   `TauCeti.CurveX3SubX.curve R`), both elliptic away from characteristic `2`.

## Main declarations

* `Papers.arxiv_1005_1528.Qi`, `Papers.arxiv_1005_1528.iGauss`,
  `Papers.arxiv_1005_1528.iQi`, `Papers.arxiv_1005_1528.qiConj`.
* `Papers.arxiv_1005_1528.IsTrivialSolution`.
* `Papers.arxiv_1005_1528.curvePlus`, `Papers.arxiv_1005_1528.curveMinus`.

## Source correspondence

* `main.tex` Sections 1–2 (Definition 1): `IsTrivialSolution`, `curvePlus`, `curveMinus`, `Qi`.
-/

@[expose] public section

namespace Papers.arxiv_1005_1528

open WeierstrassCurve

/-! ### 1. Gaussian Integers, Gaussian Rationals, and Complex Conjugation -/

/-- The field $\mathbb{Q}(i)$ of Gaussian rationals, realized as the fraction field of
$\mathbb{Z}[i]$. -/
abbrev Qi : Type := FractionRing GaussianInt

/-- The imaginary unit $i = \langle 0, 1 \rangle$ in `GaussianInt`. -/
def iGauss : GaussianInt := ⟨0, 1⟩

/-- Definitional formula for `iGauss`. -/
theorem iGauss_def : iGauss = ⟨0, 1⟩ := rfl

@[simp, grind =]
theorem iGauss_re : iGauss.re = 0 := rfl

@[simp, grind =]
theorem iGauss_im : iGauss.im = 1 := rfl

/-- The square of `iGauss` is `-1`. -/
@[simp, grind =]
theorem iGauss_sq : iGauss ^ 2 = -1 := by
  ext <;> simp [sq]

/-- The fourth power of `iGauss` is `1`. -/
@[simp, grind =]
theorem iGauss_pow_four : iGauss ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, iGauss_sq]
  norm_num

/-- `iGauss` is nonzero in `GaussianInt`. -/
@[simp]
theorem iGauss_ne_zero : iGauss ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.im h
  simp at this

/-- Every unit in `GaussianInt` belongs to `{1, -1, iGauss, -iGauss}`. -/
theorem gaussianInt_isUnit_iff {u : GaussianInt} :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = iGauss ∨ u = -iGauss := by
  constructor
  · intro hu
    have hnorm : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) u).mpr hu
    rw [Zsqrtd.norm_def] at hnorm
    have hsq : u.re * u.re + u.im * u.im = 1 := by linear_combination hnorm
    have hre1 : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have him1 : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases u with ⟨a, b⟩
    dsimp only at hsq hre1 him1
    have ha1 : -1 ≤ a := hre1.1
    have ha2 : a ≤ 1 := hre1.2
    have hb1 : -1 ≤ b := him1.1
    have hb2 : b ≤ 1 := him1.2
    interval_cases a <;> interval_cases b <;>
      first
      | (exfalso; omega)
      | simp [Zsqrtd.ext_iff, iGauss_def]
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) iGauss).mp (by decide)
    · exact ((Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) iGauss).mp (by decide)).neg

/-- Characterization of `iGauss` and `-iGauss` in `{1, -1, iGauss, -iGauss}` for fourth powers. -/
theorem gaussianInt_pow_four_eq_one_iff {u : GaussianInt} :
    u ^ 4 = 1 ↔ u = 1 ∨ u = -1 ∨ u = iGauss ∨ u = -iGauss := by
  constructor
  · intro h
    have hnorm : u.norm ^ 4 = 1 := by
      calc u.norm ^ 4 = (u * u * u * u).norm := by
            simp only [Zsqrtd.norm_mul]; ring
        _ = (u ^ 4).norm := by congr 1; ring
        _ = (1 : GaussianInt).norm := by rw [h]
        _ = 1 := by simp
    have hnn : 0 ≤ u.norm := GaussianInt.norm_nonneg u
    have hu2 : u.norm ^ 2 = 1 := by nlinarith [sq_nonneg u.norm]
    have hu1 : u.norm = 1 := by nlinarith
    exact gaussianInt_isUnit_iff.mp ((Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) u).mp hu1)
  · rintro (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact iGauss_pow_four
    · calc (-iGauss) ^ 4 = iGauss ^ 4 := by ring
        _ = 1 := iGauss_pow_four

/-- The imaginary unit $i$ in $\mathbb{Q}(i)$. -/
noncomputable def iQi : Qi := algebraMap GaussianInt Qi iGauss

/-- Definitional formula for `iQi`. -/
theorem iQi_def : iQi = algebraMap GaussianInt Qi iGauss := rfl

/-- The square of `iQi` is `-1`. -/
@[simp, grind =]
theorem iQi_sq : iQi ^ 2 = -1 := by
  rw [iQi_def, ← map_pow, iGauss_sq, map_neg, map_one]

/-- The fourth power of `iQi` is `1`. -/
@[simp, grind =]
theorem iQi_pow_four : iQi ^ 4 = 1 := by
  rw [iQi_def, ← map_pow, iGauss_pow_four, map_one]

/-- `iQi` is nonzero in `Qi`. -/
@[simp]
theorem iQi_ne_zero : iQi ≠ 0 := by
  intro h
  have h1 : (-1 : Qi) = 0 := by rw [← iQi_sq, h]; ring
  exact neg_ne_zero.mpr one_ne_zero h1

/-- Any Gaussian integer `z` equals `z.re + z.im * iGauss`. -/
theorem gaussianInt_eq_re_add_im_mul_iGauss (z : GaussianInt) :
    z = (z.re : GaussianInt) + (z.im : GaussianInt) * iGauss := by
  ext <;> simp [iGauss_def]

/-- Every element of `Qi` has the form `a + b * iQi` with `a, b : ℚ`. -/
theorem exists_rat_add_mul_iQi (x : Qi) :
    ∃ a b : ℚ, x = algebraMap ℚ Qi a + algebraMap ℚ Qi b * iQi := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hnorm_pos : 0 < v.norm := GaussianInt.norm_pos.mpr hv0
  have hnorm_ne : (v.norm : ℚ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  set w : GaussianInt := u * star v
  refine ⟨(w.re : ℚ) / (v.norm : ℚ), (w.im : ℚ) / (v.norm : ℚ), ?_⟩
  have hvv : v * star v = (v.norm : GaussianInt) := by
    ext <;> simp [Zsqrtd.norm_def]; ring
  have hw : w = (w.re : GaussianInt) + (w.im : GaussianInt) * iGauss :=
    gaussianInt_eq_re_add_im_mul_iGauss w
  have hvQi : algebraMap GaussianInt Qi v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective GaussianInt Qi)).mpr hv0
  have hstar0 : algebraMap GaussianInt Qi (star v) ≠ 0 := by
    intro h0
    have hs : star v = 0 :=
      IsFractionRing.injective GaussianInt Qi (h0.trans (map_zero _).symm)
    exact hv0 (by simpa using congrArg star hs)
  have hnormQi : algebraMap GaussianInt Qi (v.norm : GaussianInt) ≠ 0 := by
    rw [← hvv, map_mul]
    exact mul_ne_zero hvQi hstar0
  have hdiv : algebraMap GaussianInt Qi u / algebraMap GaussianInt Qi v =
      algebraMap GaussianInt Qi w / algebraMap GaussianInt Qi (v.norm : GaussianInt) := by
    rw [div_eq_div_iff hvQi hnormQi]
    simp only [w, ← map_mul]
    congr 1
    rw [← hvv]
    ring
  rw [hdiv]
  conv_lhs => rw [hw]
  simp only [map_add, map_mul, map_intCast, ← iQi_def, map_div₀]
  have hnormQ : algebraMap ℚ Qi (v.norm : ℚ) ≠ 0 := by
    simpa [map_intCast] using hnormQi
  field_simp [hnormQ]

/-- `iQi` is not in the image of `ℚ → Qi`. -/
theorem iQi_notMem_range_rat : iQi ∉ Set.range (algebraMap ℚ Qi) := by
  rintro ⟨q, hq⟩
  have h0 : algebraMap ℚ Qi (q ^ 2 + 1) = 0 := by
    simp only [map_add, map_pow, map_one, hq, iQi_sq]
    ring
  have hq2 : q ^ 2 + 1 = 0 := (RingHom.injective (algebraMap ℚ Qi)) (h0.trans (map_zero _).symm)
  nlinarith [sq_nonneg q]

/-- Representation `a + b * iQi` with `a, b : ℚ` is unique. -/
theorem rat_add_mul_iQi_inj {a₁ b₁ a₂ b₂ : ℚ}
    (h : algebraMap ℚ Qi a₁ + algebraMap ℚ Qi b₁ * iQi =
      algebraMap ℚ Qi a₂ + algebraMap ℚ Qi b₂ * iQi) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hb : b₁ = b₂
  · subst hb
    have ha : algebraMap ℚ Qi a₁ = algebraMap ℚ Qi a₂ := by linear_combination h
    exact ⟨RingHom.injective (algebraMap ℚ Qi) ha, rfl⟩
  · exfalso
    apply iQi_notMem_range_rat
    refine ⟨(a₁ - a₂) / (b₂ - b₁), ?_⟩
    have hne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    have hneQ : algebraMap ℚ Qi (b₂ - b₁) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (algebraMap ℚ Qi))).mpr hne
    rw [map_div₀, div_eq_iff hneQ, map_sub, map_sub]
    linear_combination h

/-- Complex conjugation on `GaussianInt` as a ring automorphism `⟨a, b⟩ ↦ ⟨a, -b⟩`. -/
def gaussianIntConj : GaussianInt ≃+* GaussianInt where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by simp
  map_add' x y := star_add x y

@[simp]
theorem gaussianIntConj_apply (z : GaussianInt) : gaussianIntConj z = star z := rfl

/-- Complex conjugation on `GaussianInt` maps `iGauss` to `-iGauss`. -/
theorem gaussianIntConj_iGauss : gaussianIntConj iGauss = -iGauss := by
  ext <;> simp [iGauss_def]

/-- `gaussianIntConj` is its own inverse. -/
theorem gaussianIntConj_symm : gaussianIntConj.symm = gaussianIntConj := rfl

/-- Applying `gaussianIntConj.symm` agrees with `star`. -/
@[simp]
theorem gaussianIntConj_symm_apply (z : GaussianInt) : gaussianIntConj.symm z = star z := rfl

/-- Complex conjugation on $\mathbb{Q}(i)$ as a `ℚ`-algebra automorphism fixing $\mathbb{Q}$ and
sending `iQi ↦ -iQi`. -/
noncomputable def qiConj : Qi ≃ₐ[ℚ] Qi :=
  let e := IsFractionRing.ringEquivOfRingEquiv (K := Qi) (L := Qi) gaussianIntConj
  { e with
    commutes' := fun q ↦ by
      obtain ⟨n, d, -, hq⟩ := IsFractionRing.div_surjective (A := ℤ) q
      have hq' : q = (n : ℚ) / (d : ℚ) := by simpa using hq.symm
      rw [hq']
      change e (algebraMap ℚ Qi ((n : ℚ) / (d : ℚ))) = algebraMap ℚ Qi ((n : ℚ) / (d : ℚ))
      simp only [map_div₀, map_intCast] }

/-- `qiConj` sends `algebraMap GaussianInt Qi z` to `algebraMap GaussianInt Qi (star z)`. -/
@[simp]
theorem qiConj_algebraMap_gaussianInt (z : GaussianInt) :
    qiConj (algebraMap GaussianInt Qi z) = algebraMap GaussianInt Qi (star z) := by
  change (IsFractionRing.ringEquivOfRingEquiv (K := Qi) (L := Qi) gaussianIntConj)
    (algebraMap GaussianInt Qi z) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- `qiConj` sends `iQi` to `-iQi`. -/
@[simp]
theorem qiConj_iQi : qiConj iQi = -iQi := by
  rw [iQi_def, qiConj_algebraMap_gaussianInt, ← map_neg]
  congr 1

/-- `qiConj` is an involution. -/
@[simp]
theorem qiConj_qiConj (x : Qi) : qiConj (qiConj x) = x := by
  obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_iQi x
  simp [map_add, map_mul]

/-- `qiConj` is its own inverse. -/
theorem qiConj_symm : qiConj.symm = qiConj := by
  ext x
  exact qiConj.symm_apply_eq.mpr (qiConj_qiConj x).symm

/-- Applying `qiConj.symm` agrees with `qiConj`. -/
@[simp]
theorem qiConj_symm_apply (x : Qi) : qiConj.symm x = qiConj x := by
  rw [qiConj_symm]

/-- An element of $\mathbb{Q}(i)$ is fixed by `qiConj` if and only if it lies in $\mathbb{Q}$. -/
theorem qiConj_eq_self_iff (x : Qi) : qiConj x = x ↔ x ∈ Set.range (algebraMap ℚ Qi) := by
  constructor
  · intro hx
    obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_iQi x
    have hconj : algebraMap ℚ Qi a + algebraMap ℚ Qi (-b) * iQi =
        algebraMap ℚ Qi a + algebraMap ℚ Qi b * iQi := by
      simpa [map_add, map_mul, AlgEquiv.commutes, map_neg] using hx
    have hb : -b = b := (rat_add_mul_iQi_inj hconj).2
    have hb0 : b = 0 := by linarith
    refine ⟨a, ?_⟩
    simp [hb0]
  · rintro ⟨q, rfl⟩
    exact qiConj.commutes q

/-! ### 2. Trivial Solutions and the Two Elliptic Curves -/

/-- A solution `(x, y, z)` of `x ^ 4 ± y ^ 4 = c * z ^ 2` is *trivial* if `x * y * z = 0`. -/
def IsTrivialSolution {R : Type*} [Mul R] [Zero R] (x y z : R) : Prop :=
  x * y * z = 0

/-- Definitional formula for `IsTrivialSolution`. -/
theorem isTrivialSolution_def {R : Type*} [Mul R] [Zero R] (x y z : R) :
    IsTrivialSolution x y z = (x * y * z = 0) := rfl

@[simp, grind =]
theorem isTrivialSolution_iff {R : Type*} [Mul R] [Zero R] (x y z : R) :
    IsTrivialSolution x y z ↔ x * y * z = 0 := Iff.rfl

/-- Over an integral domain, `(x, y, z)` is trivial iff one of `x, y, z` vanishes. -/
theorem isTrivialSolution_iff_or {R : Type*} [CommRing R] [IsDomain R] (x y z : R) :
    IsTrivialSolution x y z ↔ x = 0 ∨ y = 0 ∨ z = 0 := by
  simp [mul_eq_zero, or_assoc]

/-- The elliptic curve $E_+ : y^2 = x^3 + x$. -/
def curvePlus (R : Type*) [CommRing R] : WeierstrassCurve R := shortCurve 1 0

/-- Definitional formula for `curvePlus`. -/
theorem curvePlus_def (R : Type*) [CommRing R] : curvePlus R = shortCurve 1 0 := rfl

@[simp]
theorem curvePlus_a₁ (R : Type*) [CommRing R] : (curvePlus R).a₁ = 0 := by
  rw [curvePlus_def]; simp

@[simp]
theorem curvePlus_a₂ (R : Type*) [CommRing R] : (curvePlus R).a₂ = 0 := by
  rw [curvePlus_def]; simp

@[simp]
theorem curvePlus_a₃ (R : Type*) [CommRing R] : (curvePlus R).a₃ = 0 := by
  rw [curvePlus_def]; simp

@[simp]
theorem curvePlus_a₄ (R : Type*) [CommRing R] : (curvePlus R).a₄ = 1 := by
  rw [curvePlus_def]; simp

@[simp]
theorem curvePlus_a₆ (R : Type*) [CommRing R] : (curvePlus R).a₆ = 0 := by
  rw [curvePlus_def]; simp

/-- The discriminant of `curvePlus` is `-64`. -/
@[simp]
theorem Δ_curvePlus (R : Type*) [CommRing R] : (curvePlus R).Δ = -64 := by
  rw [curvePlus_def]
  simp

/-- `curvePlus` is preserved by every ring homomorphism. -/
@[simp]
theorem map_curvePlus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (curvePlus R).map f = curvePlus S := by
  rw [curvePlus_def, curvePlus_def]
  simp

/-- `curvePlus` is preserved by base change. -/
@[simp]
theorem baseChange_curvePlus {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    (curvePlus R).baseChange S = curvePlus S :=
  map_curvePlus _

/-- Affine points of `curvePlus R` are solutions to `y ^ 2 = x ^ 3 + x`. -/
@[simp]
theorem curvePlus_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (curvePlus R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [curvePlus_def, shortCurve_equation_iff]
  ring_nf

/-- Away from characteristic `2`, `y^2 = x^3 + x` is an elliptic curve. -/
instance instIsEllipticCurvePlus (K : Type*) [Field K] [NeZero (2 : K)] :
    (curvePlus K).IsElliptic := by
  rw [isElliptic_iff, Δ_curvePlus]
  have h2 : IsUnit (2 : K) := Ne.isUnit (NeZero.ne (2 : K))
  convert (h2.pow 6).neg using 1
  norm_num

/-- The elliptic curve $E_- : y^2 = x^3 - x$. -/
def curveMinus (R : Type*) [CommRing R] : WeierstrassCurve R := shortCurve (-1) 0

/-- Definitional formula for `curveMinus`. -/
theorem curveMinus_def (R : Type*) [CommRing R] : curveMinus R = shortCurve (-1) 0 := rfl

@[simp]
theorem curveMinus_a₁ (R : Type*) [CommRing R] : (curveMinus R).a₁ = 0 := by
  rw [curveMinus_def]; simp

@[simp]
theorem curveMinus_a₂ (R : Type*) [CommRing R] : (curveMinus R).a₂ = 0 := by
  rw [curveMinus_def]; simp

@[simp]
theorem curveMinus_a₃ (R : Type*) [CommRing R] : (curveMinus R).a₃ = 0 := by
  rw [curveMinus_def]; simp

@[simp]
theorem curveMinus_a₄ (R : Type*) [CommRing R] : (curveMinus R).a₄ = -1 := by
  rw [curveMinus_def]; simp

@[simp]
theorem curveMinus_a₆ (R : Type*) [CommRing R] : (curveMinus R).a₆ = 0 := by
  rw [curveMinus_def]; simp

/-- `curveMinus R` coincides with `TauCeti.CurveX3SubX.curve R`. -/
theorem curveMinus_eq_curveX3SubX (R : Type*) [CommRing R] :
    curveMinus R = TauCeti.CurveX3SubX.curve R := by
  ext <;> simp [curveMinus_def]

/-- The discriminant of `curveMinus` is `64`. -/
@[simp]
theorem Δ_curveMinus (R : Type*) [CommRing R] : (curveMinus R).Δ = 64 := by
  rw [curveMinus_eq_curveX3SubX, TauCeti.CurveX3SubX.Δ_curve]

/-- `curveMinus` is preserved by every ring homomorphism. -/
@[simp]
theorem map_curveMinus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (curveMinus R).map f = curveMinus S := by
  rw [curveMinus_eq_curveX3SubX, curveMinus_eq_curveX3SubX, TauCeti.CurveX3SubX.map_curve]

/-- `curveMinus` is preserved by base change. -/
@[simp]
theorem baseChange_curveMinus {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    (curveMinus R).baseChange S = curveMinus S :=
  map_curveMinus _

/-- Affine points of `curveMinus R` are solutions to `y ^ 2 = x ^ 3 - x`. -/
@[simp]
theorem curveMinus_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (curveMinus R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [curveMinus_eq_curveX3SubX, TauCeti.CurveX3SubX.equation_iff]

/-- Away from characteristic `2`, `y^2 = x^3 - x` is an elliptic curve. -/
instance instIsEllipticCurveMinus (K : Type*) [Field K] [NeZero (2 : K)] :
    (curveMinus K).IsElliptic := by
  rw [curveMinus_eq_curveX3SubX]
  infer_instance

end Papers.arxiv_1005_1528
