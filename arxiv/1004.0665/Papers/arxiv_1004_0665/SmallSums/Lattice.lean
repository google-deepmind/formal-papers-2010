/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Papers.arxiv_1004_0665.SmallSums.Estimates
public import Papers.arxiv_1004_0665.VanishingSums.RealSums

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD

/-!
# Sums `ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` with small house: the geometry of numbers argument

This file formalizes the geometry of numbers argument of Section 4.2 ("Estimates") of Calegari,
Morrison, Snyder, *Cyclotomic integers, fusion categories, and subfactors* (arXiv:1004.0665v2),
which follows A. J. Jones. For `β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` the Galois conjugates of
`β` are the numbers `2 cos(2πr/N) + 2 cos(2πs/N)` for `(r, s)` a vector of the lattice
`Λ_{a,b,N}` that is coprime to `N`. A short such vector gives a large conjugate (Lemma 4.2.9),
and the Jacobsthal function bounds of `Papers.arxiv_1004_0665.SmallSums.Estimates` produce one
unless `(a, b)` satisfies one of a few explicit linear relations modulo `N` (Theorem 4.2.6).
A one-dimensional version of the argument treats `η + ζ_N^a + ζ_N^{-a}` (Lemma 4.2.5).

## Main definitions

* `latticeLambda a b N`: the lattice `Λ_{a,b,N} = {(x, y) ∈ ℤ² | x * a - y * b ≡ 0 mod N}`
  (Definition 4.2.8).
* `IsCoprimeLatticeVector a b N p`: the vector `p` is congruent modulo `N` to `k • (b, a)` for some
  `k`
  coprime to `N`.

## Main results

* `four_cos_le_house_of_short_coprime_vector`: Lemma 4.2.9, a vector `p` coprime to `N` with
  `‖p‖² ≤ (2/49) N²` forces `4 cos(2π/7) ≤ house β`.
* `gauss_reduction`: a rank two sublattice of `ℤ²` of index `N` has a reduced basis, with Gram
  form `A x² + B x y + C y²`, `|B| ≤ A ≤ C` and `4AC - B² = 4N²`.
* `fourZeta_exists_large_conj_strong`: Theorem 4.2.6 in the form used later. For `N > 230`,
  `N ≠ 330, 390` and `gcd(a, b) = 1`, either `numRoots β ≤ 2` or `β` has a real conjugate `z` with
  `|z| > 4 cos(2π/7)` and, in addition, `numRoots (1 + β) ≤ 2` or `|1 + z| > 4 cos(2π/7)`.
* `fourZeta_classification`, `fourZeta_house_classification`: Theorem 4.2.6 with the three
  alternatives of the paper, item (3) being stated with `|z|`, respectively with `house β`.
* `house_eta3_add_classification`: Lemma 4.2.5, for `β = η + ζ_N^a + ζ_N^{-a}` with
  `gcd(a, N) = 1`, either `house β = 2 cos(2π/60)`, or `β` is conjugate to `η`, or
  `4 cos(2π/7) ≤ house β`.

## Implementation notes

* Item (3) of the printed Theorem 4.2.6 asserts that `β` has a *positive* conjugate larger than
  `4 cos(2π/7)`. This fails for `N = 232`, `(a, b) = (116, 1)`: every conjugate of `β` is
  `-2 + 2 cos(πk/116)` with `k` odd, hence negative, while `β` is neither a sum of at most two
  roots of unity nor conjugate to `(1 + √5)/√2` or `√6`. The statements here therefore use the
  absolute value of a real conjugate, which is what the conclusion `4 cos(2π/7) ≤ house β` needs.
* The printed proof reduces to a lattice vector `(x, y)` with `x² + y² ≤ 24` and `gcd(x, y) > 1`
  and lists `(2, 2)`, `(3, 3)`, `(2, 4)` up to sign and order. Vectors with a zero coordinate
  also occur (the example above has `(2, 0) ∈ Λ_{a,b,N}`). The proof here works with
  `x² + y² ≤ 26` and treats `(0, 2)`, `(0, 3)`, `(0, 4)`, `(0, 5)`, `(2, 2)`, `(3, 3)`, `(2, 4)`.
  In several of these cases the large conjugate that is produced is negative.
* Under the hypotheses of Theorem 4.2.6 the alternative "conjugate to `(1 + √5)/√2` or `√6`"
  is not needed: `fourZeta_classification` is deduced from
  `fourZeta_exists_large_conj_strong`, which has only the other two alternatives.
* Lemma 4.2.5 is stated with the hypothesis `gcd(a, N) = 1`, which the paper leaves implicit.
  The finitely many `N` left over by Lemma 4.2.3 are handled by a `decide` computation
  (`etaCaseOk_all`) instead of the numerical table of houses described in the paper.
-/

public section

open scoped BigOperators Real Polynomial ArithmeticFunction.omega
open Complex Polynomial ArithmeticFunction

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### The lattice `Λ_{a,b,N}` and Lemma 4.2.9 -/

private lemma sq_of_abs {x c : ℝ} (hc : 0 ≤ c) (h : |x| ≤ c) : x ^ 2 ≤ c ^ 2 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma two_cos_zeta {N : ℕ} (hN : 0 < N) {x : ℤ} {c : ℝ}
    (h : zeta N ^ x + zeta N ^ (-x) = (c : ℂ)) : 2 * Real.cos (2 * π * (x : ℝ) / N) = c := by
  rw [zeta_add_inv_eq_two_cos hN x] at h; have hre := congr_arg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre; linarith

/-- **Definition 4.2.8.** The lattice `Λ_{a,b,N}` of integer vectors `(x, y)` with
`x * a - y * b ≡ 0` modulo `N`. -/
def latticeLambda (a b : ℤ) (N : ℕ) : Set (ℤ × ℤ) := { p | p.fst * a - p.snd * b ≡ 0 [ZMOD N] }

/-- The vector `p` is *coprime to `N`* (relative to `a` and `b`) if `p ≡ k • (b, a)` modulo `N`
for some `k` coprime to `N`. Such a vector lies in `latticeLambda a b N`. When `gcd(a, b) = 1`
this is the paper's condition that the image of `p` under the reduction map
`Λ_{a,b,N} → ℤ/Nℤ` is a unit. -/
def IsCoprimeLatticeVector (a b : ℤ) (N : ℕ) (p : ℤ × ℤ) : Prop :=
  ∃ k : ℕ, Nat.Coprime k N ∧ p.fst ≡ (k : ℤ) * b [ZMOD N] ∧ p.snd ≡ (k : ℤ) * a [ZMOD N]

/-- The sum `β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` studied in Section 4.2. -/
private noncomputable abbrev fourZeta (N : ℕ) (a b : ℤ) : ℂ :=
  zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)

private noncomputable abbrev cN (N : ℕ) (x : ℝ) : ℝ := Real.cos (2 * π * x / N)

private lemma cycRoot {z : ℂ} (h : IsRootOfUnity z) : IsCyclotomicInt z :=
  IsCyclotomicInt.of_isRootOfUnity h

private lemma fourZeta_int {N : ℕ} (hN : 0 < N) (a b : ℤ) : IsCyclotomicInt (fourZeta N a b) := by
  have hz := isRootOfUnity_zeta hN
  exact (((cycRoot (hz.zpow a)).add (cycRoot (hz.zpow (-a)))).add (cycRoot (hz.zpow b))).add
    (cycRoot (hz.zpow (-b)))

/-- For `k` coprime to `N`, the real number `2 cos(2πka/N) + 2 cos(2πkb/N)` is a Galois conjugate
of `fourZeta N a b`. -/
private lemma fourZeta_conj {N : ℕ} (hN : 0 < N) (a b k : ℤ) (hk : Int.gcd k N = 1) :
    ((2 * cN N (k * a : ℤ) + 2 * cN N (k * b : ℤ) : ℝ) : ℂ) ∈
      (minpoly ℚ (fourZeta N a b)).rootSet ℂ := by
  have : NeZero N := ⟨hN.ne'⟩; obtain ⟨u, hu⟩ := exists_unit_val_modEq (L := N) hk
  have hmap : Complex.cyclotomicRingHom N u (fourZeta N a b) =
      ((2 * cN N (k * a : ℤ) + 2 * cN N (k * b : ℤ) : ℝ) : ℂ) := by
    simp only [fourZeta, cN, map_add, cyclotomicRingHom_zeta_zpow_of_dvd hN dvd_rfl]; rw
        [zeta_zpow_eq_of_modEq (hu.mul_right a),
      zeta_zpow_eq_of_modEq
          (show _ * (-a) ≡ -(k * a) [ZMOD N] by rw [mul_neg]; exact (hu.mul_right a).neg),
      zeta_zpow_eq_of_modEq (hu.mul_right b),
      zeta_zpow_eq_of_modEq
          (show _ * (-b) ≡ -(k * b) [ZMOD N] by rw [mul_neg]; exact (hu.mul_right b).neg),
      add_assoc (zeta N ^ (k * a) + zeta N ^ (-(k * a))),
      zeta_add_inv_eq_two_cos hN (k * a), zeta_add_inv_eq_two_cos hN (k * b)]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact hmap ▸ cyclotomicRingHom_mem_rootSet u (fourZeta_int hN a b).isAlgebraic

/-- Lemma 4.2.9 with an explicit conjugate: a vector `p` coprime to `N` with
`‖p‖² ≤ (2/49) N²` yields a real conjugate `z ≥ 4 cos(2π/7)` of `fourZeta N a b`, with strict
inequality when `‖p‖² < (2/49) N²`. -/
private lemma exists_conj_fourZeta_ge_of_short_coprime_vector {N : ℕ} (hN : 0 < N) {a b : ℤ}
    {p : ℤ × ℤ}
    (hcop : IsCoprimeLatticeVector a b N p)
    (hle : (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 ≤ (2 / 49 : ℝ) * (N : ℝ) ^ 2) :
    ∃ z ∈ (minpoly ℚ (fourZeta N a b)).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) ≤ z.re ∧
      ((p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 < (2 / 49 : ℝ) * (N : ℝ) ^ 2 →
        4 * Real.cos (2 * π / 7) < z.re) := by
  rcases p with ⟨px, py⟩; rcases hcop with ⟨k, hk, hp1, hp2⟩
  have hk_gcd : Int.gcd (k : ℤ) N = 1 := (Int.gcd_natCast_natCast k N).trans hk.gcd_eq_one
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcos_eq : 2 * cN N ((k : ℤ) * a : ℤ) + 2 * cN N ((k : ℤ) * b : ℤ) =
      2 * Real.cos (2 * π * ((py : ℝ) / N)) + 2 * Real.cos (2 * π * ((px : ℝ) / N)) := by
    rw [cN, cN, cos_two_pi_mul_div_eq_of_modEq hN hp2.symm, cos_two_pi_mul_div_eq_of_modEq hN
        hp1.symm, mul_div_assoc, mul_div_assoc]
  obtain ⟨h1, h2⟩ := four_cos_le_cos_add_cos_of_sq_add_sq_le
      (show ((py : ℝ) / N) ^ 2 + ((px : ℝ) / N) ^ 2 ≤ 2 / 49 by
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (sq_pos_of_pos hN_pos)]; linarith)
  refine ⟨_, fourZeta_conj hN a b (k : ℤ) hk_gcd, Complex.ofReal_im _,
    by simpa only [Complex.ofReal_re, hcos_eq] using h1, fun hlt => by
      simpa only [Complex.ofReal_re, hcos_eq] using h2 (by
        rw [div_pow, div_pow, ← add_div, div_lt_iff₀ (sq_pos_of_pos hN_pos)]; linarith)⟩

/-- **Lemma 4.2.9.** If the vector `p` is coprime to `N` (see `IsCoprimeLatticeVector`) and
`p.1² + p.2² ≤ (2/49) N²`, then `β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` satisfies
`4 cos(2π/7) ≤ house β`. -/
theorem four_cos_le_house_of_short_coprime_vector {N : ℕ} (hN : 0 < N) {a b : ℤ} {p : ℤ × ℤ}
    (hcop : IsCoprimeLatticeVector a b N p)
    (hle : (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 ≤ (2 / 49 : ℝ) * (N : ℝ) ^ 2) :
    4 * Real.cos (2 * π / 7) ≤ house (zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)) := by
  obtain ⟨z, hz, him, hge, _⟩ := exists_conj_fourZeta_ge_of_short_coprime_vector hN hcop hle
  exact hge.trans ((le_abs_self _).trans ((norm_eq_abs_re_of_im_eq_zero him) ▸
    norm_le_house (fourZeta_int hN a b).isAlgebraic hz))

/-! ### Gauss reduction -/

/-- Gauss reduction of binary quadratic forms, as used in the proof of Theorem 4.2.6. If
`u, v ∈ ℤ²` satisfy `|det(u, v)| = N > 0`, then the lattice they span has a basis
`μ = p u + q v`, `ν = r u + s v` with `|p s - q r| = 1` such that `A = ‖μ‖²`, `B = 2 ⟨μ, ν⟩` and
`C = ‖ν‖²` satisfy `0 < A`, `|B| ≤ A ≤ C` and `4AC - B² = 4N²`. -/
theorem gauss_reduction {N : ℕ} (hN : 0 < N) (u v : ℤ × ℤ)
    (hdet : |u.fst * v.snd - u.snd * v.fst| = (N : ℤ)) :
    ∃ (μ ν : ℤ × ℤ) (p q r s : ℤ), |p * s - q * r| = 1 ∧
      μ = (p * u.fst + q * v.fst, p * u.snd + q * v.snd) ∧
      ν = (r * u.fst + s * v.fst, r * u.snd + s * v.snd) ∧
      let A := μ.fst ^ 2 + μ.snd ^ 2; let B := 2 * (μ.fst * ν.fst + μ.snd * ν.snd)
      let C := ν.fst ^ 2 + ν.snd ^ 2
      0 < A ∧ |B| ≤ A ∧ A ≤ C ∧ 4 * A * C - B ^ 2 = 4 * (N : ℤ) ^ 2 := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  let P : ℕ → Prop := fun n => ∃ (μ ν : ℤ × ℤ) (p q r s : ℤ), |p * s - q * r| = 1 ∧
    μ = (p * ux + q * vx, p * uy + q * vy) ∧ ν = (r * ux + s * vx, r * uy + s * vy) ∧
    μ.fst ^ 2 + μ.snd ^ 2 + (ν.fst ^ 2 + ν.snd ^ 2) = (n : ℤ)
  have hne : ∃ n : ℕ, P n := ⟨(ux ^ 2 + uy ^ 2 + (vx ^ 2 + vy ^ 2)).toNat, (ux, uy), (vx, vy),
    1, 0, 0, 1, by norm_num, by simp, by simp, (Int.toNat_of_nonneg (by positivity)).symm⟩
  let _ := Classical.decPred P; let n₀ := Nat.find hne
  obtain ⟨μ₀, ν₀, p₀, q₀, r₀, s₀, hdet₀, hμ₀, hν₀, hsum₀⟩ := Nat.find_spec hne
  obtain ⟨μ, ν, p, q, r, s, hdet1, hμ, hν, hsum, hAC⟩ : ∃ (μ ν : ℤ × ℤ) (p q r s : ℤ),
      |p * s - q * r| = 1 ∧ μ = (p * ux + q * vx, p * uy + q * vy) ∧
        ν = (r * ux + s * vx, r * uy + s * vy) ∧ μ.fst ^ 2 + μ.snd ^ 2 +
        (ν.fst ^ 2 + ν.snd ^ 2) = n₀ ∧ μ.fst ^ 2 + μ.snd ^ 2 ≤ ν.fst ^ 2 + ν.snd ^ 2 := by
    by_cases hle : μ₀.fst ^ 2 + μ₀.snd ^ 2 ≤ ν₀.fst ^ 2 + ν₀.snd ^ 2
    · exact ⟨μ₀, ν₀, p₀, q₀, r₀, s₀, hdet₀, hμ₀, hν₀, hsum₀, hle⟩
    · exact ⟨ν₀, μ₀, r₀, s₀, p₀, q₀, by rwa [show r₀ * q₀ - s₀ * p₀ = -(p₀ * s₀ - q₀ * r₀) by ring,
        abs_neg], hν₀, hμ₀, by linarith, by linarith⟩
  have hdisc : 4 * (μ.fst ^ 2 + μ.snd ^ 2) * (ν.fst ^ 2 + ν.snd ^ 2) -
      (2 * (μ.fst * ν.fst + μ.snd * ν.snd)) ^ 2 = 4 * (N : ℤ) ^ 2 := by
    have h1 : (p * s - q * r) ^ 2 = 1 := by
      have h := congr_arg (· ^ 2) hdet1; rwa [sq_abs, one_pow] at h
    have h2 : (ux * vy - uy * vx) ^ 2 = (N : ℤ) ^ 2 := by
      have h := congr_arg (· ^ 2) hdet; rwa [sq_abs] at h
    have hdm : μ.fst * ν.snd - μ.snd * ν.fst = (p * s - q * r) * (ux * vy - uy * vx) := by
      rw [hμ, hν]; ring
    rw [show 4 * (μ.fst ^ 2 + μ.snd ^ 2) * (ν.fst ^ 2 + ν.snd ^ 2) -
      (2 * (μ.fst * ν.fst + μ.snd * ν.snd)) ^ 2 = 4 * (μ.fst * ν.snd - μ.snd * ν.fst) ^ 2 by ring,
      hdm, mul_pow, h1, one_mul, h2]
  have hA_pos : 0 < μ.fst ^ 2 + μ.snd ^ 2 := by
    nlinarith [show (0 : ℤ) < 4 * (N : ℤ) ^ 2 by positivity,
      sq_nonneg (2 * (μ.fst * ν.fst + μ.snd * ν.snd)), sq_nonneg μ.fst, sq_nonneg μ.snd]
  have hstep : ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ¬ (2 * σ * (μ.fst * ν.fst + μ.snd * ν.snd) + (μ.fst ^ 2 + μ.snd ^ 2) < 0) := fun σ hσ h => by
    let ν' : ℤ × ℤ := (ν.fst + σ * μ.fst, ν.snd + σ * μ.snd)
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hsum' : μ.fst ^ 2 + μ.snd ^ 2 + (ν'.fst ^ 2 + ν'.snd ^ 2) < (n₀ : ℤ) := by
      have : ν'.fst ^ 2 + ν'.snd ^ 2 = ν.fst ^ 2 + ν.snd ^ 2 +
          2 * σ * (μ.fst * ν.fst + μ.snd * ν.snd) + σ ^ 2 * (μ.fst ^ 2 + μ.snd ^ 2) := by
        simp only [ν']; ring
      rw [hσ2, one_mul] at this; linarith
    exact Nat.find_min hne (by omega) ⟨μ, ν', p, q, r + σ * p, s + σ * q,
      by rwa [show p * (s + σ * q) - q * (r + σ * p) = p * s - q * r by ring], hμ,
      by simp only [ν', hμ, hν]; ext <;> simp <;> ring, (Int.toNat_of_nonneg (by positivity)).symm⟩
  exact ⟨μ, ν, p, q, r, s, hdet1, hμ, hν, hA_pos, abs_le.mpr
    ⟨by linarith [not_lt.mp (hstep 1 (Or.inl rfl))],
      by linarith [not_lt.mp (hstep (-1) (Or.inr rfl))]⟩, hAC, hdisc⟩

/-! ### Theorem 4.2.6 -/

/-- The lattice step in the proof of Theorem 4.2.6: either `fourZeta N a b` has a real conjugate
larger than `4 cos(2π/7)`, or `Λ_{a,b,N}` contains a nonzero vector `μ` with `‖μ‖² ≤ 26` whose
coordinates are not coprime. -/
private lemma lattice_step_useful1 {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b : ℤ} (hab : Int.gcd a b = 1) :
    (∃ z ∈ (minpoly ℚ (fourZeta N a b)).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < z.re) ∨
      ∃ μ : ℤ × ℤ, μ ∈ latticeLambda a b N ∧ 0 < μ.fst ^ 2 + μ.snd ^ 2 ∧
        μ.fst ^ 2 + μ.snd ^ 2 ≤ 26 ∧ 1 < Int.gcd μ.fst μ.snd := by
  by_contra hnone; push Not at hnone; rcases hnone with ⟨hno_conj, hno_small⟩
  have hbez := Int.gcd_eq_gcd_ab a b; rw [hab, Nat.cast_one] at hbez
  let s₀ : ℤ := Int.gcdA a b; let t₀ : ℤ := -Int.gcdB a b
  have hst : s₀ * a - t₀ * b = 1 := by simp only [s₀, t₀]; linarith
  let u : ℤ × ℤ := (b, a); let v : ℤ × ℤ := ((N : ℤ) * s₀, (N : ℤ) * t₀)
  have hdet : |u.fst * v.snd - u.snd * v.fst| = (N : ℤ) := by
    have : u.fst * v.snd - u.snd * v.fst = -(N : ℤ) := by
      simp only [u, v]; linear_combination -(N : ℤ) * hst
    rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
  obtain ⟨μ, ν, p, q, r, s, hdet1, hμ, hν, hA_pos, hB_le, hAC, hdisc⟩ :=
    gauss_reduction (by omega : 0 < N) u v hdet
  set A : ℤ := μ.fst ^ 2 + μ.snd ^ 2; set B : ℤ := 2 * (μ.fst * ν.fst + μ.snd * ν.snd)
  set C : ℤ := ν.fst ^ 2 + ν.snd ^ 2; have h3R : 3 * (A : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    exact_mod_cast (show 3 * A ^ 2 ≤ 4 * (N : ℤ) ^ 2 by
      have : B ^ 2 ≤ A ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hA_pos]); nlinarith)
  have hμ_mem : μ ∈ latticeLambda a b N := by
    dsimp only [latticeLambda, Set.mem_ofPred_eq]; rw [hμ]; simp only [u, v]
    exact Int.modEq_iff_dvd.mpr ⟨-q * (s₀ * a - t₀ * b), by ring⟩
  have hcop_iff : ∀ (c₁ c₂ : ℤ), Int.gcd c₁ N = 1 →
      IsCoprimeLatticeVector a b N (c₁ * u.fst + c₂ * v.fst, c₁ * u.snd + c₂ * v.snd) := fun c₁ c₂
          hc₁ => by
    have : NeZero N := ⟨by omega⟩; obtain ⟨uN, huN⟩ := exists_unit_val_modEq (L := N) hc₁
    exact ⟨(uN : ZMod N).val, ZMod.val_coe_unit_coprime uN,
      (Int.modEq_iff_dvd.mpr ⟨-(c₂ * s₀), by simp only [u, v]; ring⟩).trans (huN.symm.mul_right b),
      (Int.modEq_iff_dvd.mpr ⟨-(c₂ * t₀), by simp only [u, v]; ring⟩).trans (huN.symm.mul_right a)⟩
  have hN231R : (231 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 231 ≤ N by omega)
  have hp_not_cop : Int.gcd p N ≠ 1 := fun hp1 => by
    have hμ_lt : (μ.fst : ℝ) ^ 2 + (μ.snd : ℝ) ^ 2 < (2 / 49 : ℝ) * (N : ℝ) ^ 2 := by
      have : (μ.fst : ℝ) ^ 2 + (μ.snd : ℝ) ^ 2 = (A : ℝ) := by exact_mod_cast rfl
      nlinarith [sq_nonneg ((N : ℝ) - 231)]
    obtain ⟨z, hz, him, _, hgt⟩ := exists_conj_fourZeta_ge_of_short_coprime_vector (by omega)
        (hμ ▸ hcop_iff p q hp1) hμ_lt.le
    exact (hno_conj z hz him).not_gt (hgt hμ_lt)
  obtain ⟨q₀, hq₀_prime, hq₀_dvd⟩ := Nat.exists_prime_and_dvd hp_not_cop
  have hq₀_N : q₀ ∣ N := hq₀_dvd.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right p N))
  have hq₀_p : (q₀ : ℤ) ∣ p := (Int.natCast_dvd_natCast.mpr hq₀_dvd).trans (Int.gcd_dvd_left p N)
  have hA_ge_27 : 27 ≤ A := by
    have hqN : (q₀ : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hq₀_N
    have hdvd_c : ∀ x y : ℤ, (q₀ : ℤ) ∣ p * x + q * ((N : ℤ) * y) := fun x y =>
      dvd_add (dvd_mul_of_dvd_left hq₀_p _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqN _) _)
    have h1 : q₀ ∣ Int.gcd μ.fst μ.snd := Int.gcd_eq_natAbs_gcd_natAbs μ.fst μ.snd ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp (by rw [hμ]; exact hdvd_c _ _))
        (Int.natCast_dvd.mp (by rw [hμ]; exact hdvd_c _ _))
    have hpos : 0 < Int.gcd μ.fst μ.snd := Nat.pos_of_ne_zero fun h0 => by
      obtain ⟨h01, h02⟩ := Int.gcd_eq_zero_iff.mp h0; simp only [A, h01, h02] at hA_pos; omega
    have := Nat.le_of_dvd hpos h1; have := hq₀_prime.two_le
    by_contra hlt; exact (hno_small μ hμ_mem hA_pos (by omega)).not_gt (by omega)
  have hdet_dvd_one : ∀ d : ℤ, d ∣ p → d ∣ r → d ∣ 1 := fun d hdp hdr => by
    have hd1 := dvd_sub (dvd_mul_of_dvd_left hdp s) (dvd_mul_of_dvd_right hdr q)
    rcases abs_cases (p * s - q * r) with ⟨h, _⟩ | ⟨h, _⟩
    · exact (h ▸ hdet1) ▸ hd1
    · rw [show p * s - q * r = -1 by linarith] at hd1; exact dvd_neg.mp hd1
  have hcop_rp : Int.gcd r p = 1 := by
    have : Int.gcd r p.natAbs = 1 := int_gcd_natCast_eq_one_iff.mpr fun pr hpr hprp hprr =>
      hpr.not_dvd_one (Int.natCast_dvd_natCast.mp (hdet_dvd_one pr (Int.natCast_dvd.mpr hprp) hprr))
    simpa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_abs] using this
  obtain ⟨hM_dvd, hM_pos, _, hωM, hother⟩ := ordCompl_dvd_and_cardDistinctFactors
      (by omega : 1 ≤ N) hq₀_prime hq₀_N
  set M : ℕ := N / q₀ ^ (N.factorization q₀)
  have hjacR : (11 : ℝ) * (Nat.jacobsthal M : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast eleven_mul_jacobsthal_sq_le hM_dvd (by omega) hωM (by omega) h330 h390
  obtain ⟨k, hk_dist, hk_copM⟩ := exists_ap_coprime_centered hM_pos r p
    (exists_gcd_add_mul_eq_one hcop_rp hM_pos) (-(B : ℝ) / (2 * (A : ℝ)))
  have hk_copN : Int.gcd (r + k * p) N = 1 := int_gcd_natCast_eq_one_iff.mpr fun pr hpr hprN hdiv
      => by
    by_cases heq : pr = q₀
    · rw [heq] at hdiv; exact hq₀_prime.not_dvd_one (Int.natCast_dvd_natCast.mp
        (hdet_dvd_one q₀ hq₀_p (by simpa using dvd_sub hdiv (dvd_mul_of_dvd_right hq₀_p k))))
    · exact int_gcd_natCast_eq_one_iff.mp hk_copM pr hpr (hother pr hpr hprN heq) hdiv
  let w : ℤ × ℤ := (k * μ.fst + ν.fst, k * μ.snd + ν.snd)
  have hw_ge : (2 / 49 : ℝ) * (N : ℝ) ^ 2 ≤ (w.fst : ℝ) ^ 2 + (w.snd : ℝ) ^ 2 := by
    have hw_eq : w = ((r + k * p) * u.fst + (s + k * q) * v.fst,
        (r + k * p) * u.snd + (s + k * q) * v.snd) := by ext <;> simp only [w, hμ, hν] <;> ring
    by_contra hlt; push Not at hlt; obtain ⟨z, hz, him, _, hgt⟩ :=
      exists_conj_fourZeta_ge_of_short_coprime_vector (by omega)
          (hw_eq ▸ hcop_iff (r + k * p) (s + k * q) hk_copN) hlt.le
    exact (hno_conj z hz him).not_gt (hgt hlt)
  have hA_posR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hw_val : (w.fst : ℝ) ^ 2 + (w.snd : ℝ) ^ 2 =
      (A : ℝ) * ((k : ℝ) + (B : ℝ) / (2 * (A : ℝ))) ^ 2 + (N : ℝ) ^ 2 / (A : ℝ) := by
    have hdiscR : 4 * (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = 4 * (N : ℝ) ^ 2 := by exact_mod_cast hdisc
    have hwR : (w.fst : ℝ) ^ 2 + (w.snd : ℝ) ^ 2 =
        (A : ℝ) * (k : ℝ) ^ 2 + (B : ℝ) * (k : ℝ) + (C : ℝ) := by
      exact_mod_cast (show w.fst ^ 2 + w.snd ^ 2 = A * k ^ 2 + B * k + C by
        simp only [w, A, B, C]; ring)
    rw [hwR]; field_simp [hA_posR.ne']; linarith
  have hk_sq : ((k : ℝ) + (B : ℝ) / (2 * (A : ℝ))) ^ 2 ≤ (Nat.jacobsthal M : ℝ) ^ 2 / 4 := by
    linarith [sq_of_abs (by positivity)
      (show |(k : ℝ) + (B : ℝ) / (2 * (A : ℝ))| ≤ (Nat.jacobsthal M : ℝ) / 2 by
        convert hk_dist using 2; ring)]
  have hquad : 88 * (N : ℝ) * (A : ℝ) ≤ 49 * (A : ℝ) ^ 2 + 2156 * (N : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (show (2 / 49 : ℝ) * (N : ℝ) ^ 2 ≤
        (A : ℝ) * ((Nat.jacobsthal M : ℝ) ^ 2 / 4) + (N : ℝ) ^ 2 / (A : ℝ) by
      nlinarith [hw_ge, hw_val, hk_sq]) hA_posR.le
    field_simp [hA_posR.ne'] at h2; have : (2 / 49 : ℝ) * (N : ℝ) ^ 2 * (A : ℝ) ≤
        ((N : ℝ) / 11) * (A : ℝ) ^ 2 / 4 + (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (A : ℝ)]
    nlinarith
  have h5A : 5 * (A : ℝ) ≤ 6 * (N : ℝ) := by nlinarith [sq_nonneg (5 * (A : ℝ) - 6 * (N : ℝ))]
  have hA27R : (27 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge_27
  nlinarith [show 88 * (N : ℝ) * (A : ℝ) - 49 * (A : ℝ) ^ 2 - 2156 * (N : ℝ) =
    ((A : ℝ) - 27) * (88 * (N : ℝ) - 49 * (A : ℝ) - 1323) + (220 * (N : ℝ) - 35721) by ring]

/-- If `N / gcd(a, N)` is at least `116` (resp. `77`), there is `k` coprime to `N` such that
`2πka/N` is within `π/11` (resp. `π/7`) of `π` modulo `2π`. -/
private lemma ex_near_half {N c : ℕ} (hN : 1 ≤ N) (a : ℤ)
    (hc : (c = 11 ∧ 116 ≤ N / Int.gcd a N) ∨ (c = 7 ∧ 77 ≤ N / Int.gcd a N)) :
    ∃ (k : ℤ) (δ : ℝ), Int.gcd k N = 1 ∧ |δ| ≤ π / c ∧
      cN N (k * a : ℤ) = -Real.cos δ ∧ cN N (2 * (k * a) : ℤ) = Real.cos (2 * δ) := by
  set g := Int.gcd a N; set M := N / g
  have hM1 : 1 ≤ M := by rcases hc with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hmulN : g * M = N := Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a N))
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmulN; omega
  obtain ⟨x₀, hx₀_dist, hx₀_cop⟩ := exists_ap_coprime_centered hM1 0 1 ⟨1, by simp⟩ ((M : ℝ) / 2)
  simp only [zero_add, mul_one] at hx₀_cop; obtain ⟨k, hk_cop, hka⟩ := exists_gcd_eq_one_mul_modEq
      hN a x₀ hx₀_cop
  let δ : ℝ := 2 * π * ((x₀ : ℝ) - (M : ℝ) / 2) / M
  have hc_pos : (0 : ℝ) < (c : ℝ) := by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  have hmulR : (g : ℝ) * (M : ℝ) = (N : ℝ) := by exact_mod_cast hmulN
  refine ⟨k, δ, hk_cop, ?_, ?_, ?_⟩
  · have : (c : ℝ) * (Nat.jacobsthal M : ℝ) ≤ (M : ℝ) := by exact_mod_cast mul_jacobsthal_le_self hc
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hM0,
      div_le_div_iff₀ hM0 hc_pos]
    have := mul_le_mul_of_nonneg_left hx₀_dist (by positivity : (0 : ℝ) ≤ 2 * π * c)
    nlinarith [Real.pi_pos]
  · rw [cN, cos_two_pi_mul_div_eq_of_modEq hN hka, show 2 * π * (((g : ℤ) * x₀ : ℤ) : ℝ) / N = δ +
        π by
      simp only [δ]; rw [← hmulR]; push_cast
      field_simp [(by positivity : (g : ℝ) ≠ 0), hM0.ne']; ring, Real.cos_add_pi]
  · rw [cN, cos_two_pi_mul_div_eq_of_modEq hN (hka.mul_left 2), ← Real.cos_add_two_pi (2 * δ)]
    congr 1; simp only [δ]; rw [← hmulR]; push_cast
    field_simp [(by positivity : (g : ℝ) ≠ 0), hM0.ne']; ring

private lemma gcd_dvd_mul {N d : ℕ} {a b : ℤ} (hab : Int.gcd a b = 1)
    (hdvd : (N : ℤ) ∣ (d : ℤ) * b) : Int.gcd a N ∣ d :=
  (Nat.Coprime.coprime_dvd_left (Int.natCast_dvd.mp (Int.gcd_dvd_left a N)) (by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs, Nat.coprime_iff_gcd_eq_one] using hab)
  ).dvd_of_dvd_mul_right ((Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a N)).trans
    (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd))

/-- If `a ≡ c * b` modulo `N` with `c ∈ {0, 1, 2}`, then `fourZeta N a b` has a real conjugate
larger than `4 cos(2π/7)`. -/
private lemma case_linear_pos {N : ℕ} (hN : 230 < N) {a b : ℤ} (hab : Int.gcd a b = 1)
    (c : ℤ) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hdvd : (N : ℤ) ∣ a - c * b) :
    ∃ z ∈ (minpoly ℚ (fourZeta N a b)).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < z.re := by
  have hbN : Int.gcd b N = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hpN hpb => by
    have hpa : (p : ℤ) ∣ a := by
      simpa using dvd_add ((Int.natCast_dvd_natCast.mpr hpN).trans hdvd)
        (dvd_mul_of_dvd_right hpb c)
    exact hp.not_dvd_one (hab ▸ (Int.gcd_eq_natAbs_gcd_natAbs a b ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp hpb)))
  obtain ⟨k, hk, hkb⟩ := exists_gcd_eq_one_mul_modEq (by omega : 1 ≤ N) b 1 (by simp [hbN])
  rw [hbN, Nat.cast_one, one_mul] at hkb
  have hka : k * a ≡ c [ZMOD N] := (Int.ModEq.mul_left k (Int.modEq_iff_dvd.mpr hdvd).symm).trans
    (by rw [show k * (c * b) = c * (k * b) by ring]; simpa using hkb.mul_left c)
  refine ⟨_, fourZeta_conj (by omega : 0 < N) a b k hk, Complex.ofReal_im _, ?_⟩
  simp only [Complex.ofReal_re]
  rw [cN, cN, cos_two_pi_mul_div_eq_of_modEq (by omega : 0 < N) hka, cos_two_pi_mul_div_eq_of_modEq
      (by omega : 0 < N) hkb]
  have hN14 : (14 : ℝ) < (N : ℝ) := by exact_mod_cast (show 14 < N by omega)
  have hcos_lt : ∀ m : ℤ, 0 ≤ m → m ≤ 2 →
      Real.cos (2 * π / 7) < Real.cos (2 * π * (m : ℝ) / N) := fun m hm0 hm2 => by
    have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
    exact Real.strictAntiOn_cos
      ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos])
  have hgt : 4 * Real.cos (2 * π / 7) <
      2 * Real.cos (2 * π * (c : ℝ) / N) + 2 * Real.cos (2 * π * ((1 : ℤ) : ℝ) / N) := by
    rcases hc with rfl | rfl | rfl <;>
      linarith [hcos_lt 1 (by omega) (by omega), hcos_lt 0 (by omega) (by omega),
        hcos_lt 2 (by omega) (by omega)]
  exact hgt

/-- The case `(0, 5) ∈ Λ_{a,b,N}`, that is `N ∣ 5 * b`: `fourZeta N a b` has a real conjugate
larger than `4 cos(2π/7)`. -/
private lemma case_0_5 {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b : ℤ} (hab : Int.gcd a b = 1) (h5b : (N : ℤ) ∣ 5 * b) :
    ∃ z ∈ (minpoly ℚ (fourZeta N a b)).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < z.re := by
  by_cases hNb : (N : ℤ) ∣ b
  · rw [show fourZeta N a b = fourZeta N b a by simp only [fourZeta]; ring]
    exact case_linear_pos hN (by rwa [Int.gcd_comm]) 0 (Or.inl rfl) (by simpa using hNb)
  have h5N : 5 ∣ N := by
    by_contra hndvd; exact hNb
        (natCast_dvd_of_gcd_eq_one_of_dvd_mul ((Int.gcd_natCast_natCast 5 N).trans
      (Nat.prime_five.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one) h5b)
  obtain ⟨m, hm⟩ := h5N; have hm_pos : 47 ≤ m := by omega
  obtain ⟨b₀, hb₀⟩ := h5b; have h5m : (5 : ℤ) * (m : ℤ) = (N : ℤ) := by exact_mod_cast hm.symm
  have hb_m : b = (m : ℤ) * b₀ :=
    mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) (by linear_combination hb₀ - b₀ * h5m)
  have hg5 : ∀ z : ℤ, Int.gcd z 5 = 1 ↔ ¬ (5 : ℤ) ∣ z := fun z =>
    int_gcd_natCast_eq_one_iff.trans ⟨fun h => h 5 Nat.prime_five dvd_rfl,
      fun h p hp hp5 => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hp5 ▸ h⟩
  have h5p : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)
  have hb₀_cop : Int.gcd b₀ 5 = 1 := (hg5 b₀).mpr fun ⟨c, hc⟩ =>
    hNb ⟨c, by rw [hb_m, hc]; linear_combination c * h5m⟩
  obtain ⟨r₅, hr₅_cop, hr₅_b₀'⟩ := exists_gcd_eq_one_mul_modEq (by norm_num : 1 ≤ 5) b₀ 1
      (by simp [hb₀_cop])
  have hr₅_b₀ : r₅ * b₀ ≡ 1 [ZMOD 5] := by simpa [hb₀_cop] using hr₅_b₀'
  have hkb_mod5 : ∀ k : ℤ, k ≡ r₅ [ZMOD 5] → cN N (k * b : ℤ) = Real.cos (2 * π / 5) :=
    fun k hk5 => by
      obtain ⟨q, hq⟩ := Int.ModEq.dvd ((hk5.mul_right b₀).trans hr₅_b₀)
      rw [cN, cos_two_pi_mul_div_eq_of_modEq (by omega : 0 < N) (Int.modEq_iff_dvd.mpr
        ⟨q, by rw [hb_m, ← h5m]; linear_combination (m : ℤ) * hq⟩ : k * b ≡ (m : ℤ) [ZMOD N])]
      congr 1; have hNR : (N : ℝ) = 5 * (m : ℝ) := by exact_mod_cast hm
      rw [hNR]; push_cast; field_simp [(by positivity : (m : ℝ) ≠ 0)]
  have hg_dvd5 : Int.gcd a N ∣ 5 := gcd_dvd_mul hab ⟨b₀, hb₀⟩; by_cases h5a : (5 : ℤ) ∣ a
  · obtain ⟨a', ha'⟩ := h5a
    have hcop5m : Nat.gcd 5 m = 1 := (Nat.prime_five.coprime_iff_not_dvd.mpr fun h5m_d =>
      Nat.prime_five.not_dvd_one (hab ▸ (Int.gcd_eq_natAbs_gcd_natAbs a b ▸ Nat.dvd_gcd
        (Int.natCast_dvd.mp ⟨a', ha'⟩) (Int.natCast_dvd.mp (hb_m ▸
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h5m_d) _))))).gcd_eq_one
    have ha'm : Int.gcd a' m = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hpm hpa' =>
      hp.not_dvd_one (hab ▸ (Int.gcd_eq_natAbs_gcd_natAbs a b ▸ Nat.dvd_gcd
        (Int.natCast_dvd.mp (ha' ▸ dvd_mul_of_dvd_right hpa' 5))
        (Int.natCast_dvd.mp (hb_m ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) _))))
    obtain ⟨rm, hrm_cop, hrm_a'⟩ := exists_gcd_eq_one_mul_modEq (by omega : 1 ≤ m) a' 1
        (by simp [ha'm])
    rw [ha'm, Nat.cast_one, one_mul] at hrm_a'
    obtain ⟨k, hk_lcm, hk5, hkm⟩ := exists_gcd_lcm_eq_one_modEq hr₅_cop hrm_cop
        (by rw [hcop5m]; exact Int.modEq_one)
    rw [show Nat.lcm 5 m = N by
      have := Nat.gcd_mul_lcm 5 m; rw [hcop5m, one_mul, ← hm] at this; exact this] at hk_lcm
    obtain ⟨q, hq⟩ := Int.ModEq.dvd ((hkm.mul_right a').trans hrm_a')
    refine ⟨_, fourZeta_conj (by omega : 0 < N) a b k hk_lcm, Complex.ofReal_im _, ?_⟩
    simp only [Complex.ofReal_re]
    have h5N : 2 * π * ((5 : ℤ) : ℝ) / N = 2 * π / m := by
      have hNR : (N : ℝ) = 5 * (m : ℝ) := by exact_mod_cast hm
      rw [hNR]; push_cast; field_simp [(by positivity : (m : ℝ) ≠ 0)]
    rw [hkb_mod5 k hk5, cN, cos_two_pi_mul_div_eq_of_modEq (by omega : 0 < N) (Int.modEq_iff_dvd.mpr
        ⟨q, by rw [ha', ← h5m]; linear_combination 5 * hq⟩ : k * a ≡ 5 [ZMOD N]), h5N]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * π / m); have hmR : (47 : ℝ) ≤ (m : ℝ) :=
        by exact_mod_cast hm_pos
    have hpi_hi := Real.pi_lt_d4
    have : 2 * π / m < 0.14 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have : (2 * π / m) ^ 2 < (0.14 : ℝ) ^ 2 := by
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (by positivity : (0 : ℝ) ≤ m)]
    linarith [lt_two_cos_two_pi_div_five, four_cos_two_pi_div_seven_lt_five_halves]
  · have haN : Int.gcd a N = 1 :=
      ((Nat.dvd_prime Nat.prime_five).mp hg_dvd5).resolve_right fun h5 => by
        have hd := Int.gcd_dvd_left a N; rw [h5] at hd; exact h5a hd
    obtain ⟨hM₀_dvd, hM₀_pos, _, hωM₀, hother⟩ :=
      ordCompl_dvd_and_cardDistinctFactors (by omega : 1 ≤ N) Nat.prime_five ⟨m, hm⟩
    set M₀ : ℕ := N / 5 ^ (N.factorization 5)
    have hjacR : (11 : ℝ) * (Nat.jacobsthal M₀ : ℝ) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast eleven_mul_jacobsthal_sq_le hM₀_dvd (by omega) hωM₀ (by omega) h330 h390
    let c : ℤ := r₅ * a; have hc5 : Int.gcd c 5 = 1 := (hg5 c).mpr fun hpc =>
      (h5p.dvd_or_dvd hpc).elim ((hg5 r₅).mp hr₅_cop) h5a
    obtain ⟨t, ht_dist, ht_copM₀⟩ := exists_ap_coprime_centered hM₀_pos c 5
      (exists_gcd_add_mul_eq_one (by simpa using hc5) hM₀_pos) (-(c : ℝ) / 5)
    let x : ℤ := c + t * 5; have hx_copN : Int.gcd x N = 1 := int_gcd_natCast_eq_one_iff.mpr fun p
        hp hpN hpx => by
      by_cases hp5 : p = 5
      · subst hp5; exact (hg5 c).mp hc5 (by simpa [x] using dvd_sub hpx (dvd_mul_left (5 : ℤ) t))
      · exact int_gcd_natCast_eq_one_iff.mp ht_copM₀ p hp (hother p hp hpN hp5) hpx
    obtain ⟨k, hk_cop, hka⟩ := exists_gcd_eq_one_mul_modEq (by omega : 1 ≤ N) a x
        (by simp [haN, hx_copN])
    rw [haN, Nat.cast_one, one_mul] at hka; have hk5 : k ≡ r₅ [ZMOD 5] := by
      obtain ⟨q, hq⟩ := Int.ModEq.dvd ((hka.of_dvd (Int.natCast_dvd_natCast.mpr ⟨m, hm⟩)).trans
        (Int.modEq_iff_dvd.mpr ⟨-t, by simp only [x, c]; ring⟩ : x ≡ r₅ * a [ZMOD 5]))
      exact Int.modEq_iff_dvd.mpr ((h5p.dvd_or_dvd
        (⟨q, by linear_combination hq⟩ : (5 : ℤ) ∣ (r₅ - k) * a)).resolve_right h5a)
    refine ⟨_, fourZeta_conj (by omega : 0 < N) a b k hk_cop, Complex.ofReal_im _, ?_⟩
    simp only [Complex.ofReal_re]; rw
        [hkb_mod5 k hk5, cN, cos_two_pi_mul_div_eq_of_modEq (by omega : 0 < N) hka]
    have hx_abs : |(x : ℝ)| ≤ 5 * (Nat.jacobsthal M₀ : ℝ) / 2 := by
      rw [show (x : ℝ) = 5 * ((t : ℝ) + (c : ℝ) / 5) by simp only [x]; push_cast; ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith [show |(t : ℝ) + (c : ℝ) / 5| ≤ (Nat.jacobsthal M₀ : ℝ) / 2 by
        convert ht_dist using 2; ring]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (x : ℝ) / N); have hpi_hi := Real.pi_lt_d4
    have hNR : (231 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 231 ≤ N by omega)
    have hsq : (2 * π * (x : ℝ) / N) ^ 2 ≤ 25 * π ^ 2 / (11 * (N : ℝ)) := by
      have hx2 : (x : ℝ) ^ 2 ≤ 25 * (Nat.jacobsthal M₀ : ℝ) ^ 2 / 4 := by
        linarith [sq_of_abs (by positivity) hx_abs]
      rw [show (2 * π * (x : ℝ) / N) ^ 2 = 4 * π ^ 2 * (x : ℝ) ^ 2 / (N : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left
        (show 4 * (x : ℝ) ^ 2 * (11 * (N : ℝ)) ≤ 25 * (N : ℝ) ^ 2 by nlinarith) (sq_nonneg π)]
    have : 25 * π ^ 2 / (11 * (N : ℝ)) < (98 : ℝ) / 1000 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith [lt_two_cos_two_pi_div_five, four_cos_two_pi_div_seven_lt_five_halves]

/-- The conclusion of `fourZeta_exists_large_conj_strong` for a number `β`. -/
private abbrev U1S (β : ℂ) : Prop :=
  numRoots β ≤ 2 ∨ ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < |z.re| ∧
    (numRoots (1 + β) ≤ 2 ∨ 4 * Real.cos (2 * π / 7) < |1 + z.re|)

private lemma u1s_pos {β : ℂ} (h : ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧
    4 * Real.cos (2 * π / 7) < z.re) : U1S β := by
  rcases h with ⟨z, hz, him, hgt⟩; have h0 : 0 < 4 * Real.cos (2 * π / 7) := mul_pos (by norm_num)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  exact Or.inr ⟨z, hz, him, hgt.trans_le (le_abs_self _),
    Or.inr ((by linarith : 4 * Real.cos (2 * π / 7) < 1 + z.re).trans_le (le_abs_self _))⟩

private lemma jac_zpow_one {N : ℕ} (d : ℕ) (c : ℤ) (hd : (N : ℤ) ∣ (d : ℤ) * c) (hN : 0 < N) :
    (zeta N ^ c) ^ d = 1 := by rw
        [← zpow_natCast, ← zpow_mul, mul_comm, zeta_zpow_eq_one_iff hN]; exact hd

private lemma jac_div_ge {N : ℕ} (c : ℤ) (d : ℕ) (hd : 0 < d) (h : Int.gcd c N ∣ d) :
    N ≤ d * (N / Int.gcd c N) :=
  (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right c N))).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd hd h))

private lemma jac_neg_conj {N : ℕ} (hN : 0 < N) {a b k : ℤ} (hk : Int.gcd k N = 1)
    (hlt : 2 * cN N (k * a : ℤ) + 2 * cN N (k * b : ℤ) < -(1 + 4 * Real.cos (2 * π / 7))) :
    U1S (fourZeta N a b) := Or.inr ⟨_, fourZeta_conj hN a b k hk, Complex.ofReal_im _,
  by simp only [Complex.ofReal_re]; exact lt_of_lt_of_le (by linarith) (neg_le_abs _),
  Or.inr (by simp only [Complex.ofReal_re]; exact lt_of_lt_of_le (by linarith) (neg_le_abs _))⟩

/-- If `ζ_N ^ b = 1` then `fourZeta N a b` satisfies `U1S`. -/
private lemma u1s_fourZeta_of_zpow_eq_one {N : ℕ} (hN : 230 < N) {a b : ℤ}
    (hab : Int.gcd a b = 1) (h1 : zeta N ^ b = 1) : U1S (fourZeta N a b) :=
  u1s_pos (by
    rw [show fourZeta N a b = fourZeta N b a by simp only [fourZeta]; ring]
    exact case_linear_pos hN (by rwa [Int.gcd_comm]) 0 (Or.inl rfl)
      (by simpa using (zeta_zpow_eq_one_iff (by omega) b).mp h1))

/-- If `N ∣ 2 * b` then `fourZeta N a b` satisfies `U1S`. -/
private lemma u1s_fourZeta_of_dvd_two_mul {N : ℕ} (hN : 230 < N) {a b : ℤ}
    (hab : Int.gcd a b = 1) (h2b : (N : ℤ) ∣ 2 * b) : U1S (fourZeta N a b) := by
  rcases sq_eq_one_iff.mp (jac_zpow_one 2 b (by simpa using h2b) (by omega)) with h1 | hm1
  · exact u1s_fourZeta_of_zpow_eq_one hN hab h1
  · have hM_ge : 116 ≤ N / Int.gcd a N := by
      have := jac_div_ge a 2 (by norm_num) (gcd_dvd_mul hab h2b); omega
    obtain ⟨k, δ, hk_cop, hδ, hcos_a, _⟩ :=
      ex_near_half (by omega : 1 ≤ N) a (Or.inl ⟨rfl, hM_ge⟩)
    have hcos_b := two_cos_zeta (by omega : 0 < N) (x := k * b) (c := -2)
      (by rw [zpow_neg, zeta_zpow_mul_eq_neg_one (by omega) hm1 hk_cop]; norm_num)
    refine jac_neg_conj (by omega) hk_cop ?_; rw [hcos_a, cN, hcos_b]
    have := Real.one_sub_sq_div_two_le_cos (x := δ); have hpi_hi := Real.pi_lt_d4
    have : δ ^ 2 ≤ (0.29 : ℝ) ^ 2 := sq_of_abs (by norm_num) (hδ.trans (by linarith))
    linarith [four_cos_two_pi_div_seven_lt_five_halves]

/-- The case analysis in the proof of Theorem 4.2.6: if `Λ_{a,b,N}` contains `(x, y)` with
`0 ≤ x ≤ y`, `0 < x² + y² ≤ 26` and `gcd(x, y) > 1`, then the conclusion of
`fourZeta_exists_large_conj_strong` holds. The vector is one of `(0, 2)`, `(0, 3)`, `(0, 4)`,
`(0, 5)`, `(2, 2)`, `(3, 3)`, `(2, 4)`. -/
private lemma small_vector_reduced {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b x y : ℤ} (hab : Int.gcd a b = 1) (hlam : x * a - y * b ≡ 0 [ZMOD N])
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hpos : 0 < x ^ 2 + y ^ 2) (hle26 : x ^ 2 + y ^ 2 ≤ 26)
    (hgcd : 1 < Int.gcd x y) : U1S (fourZeta N a b) := by
  have ⟨hx_le, hy_le⟩ : x ≤ 3 ∧ y ≤ 5 := ⟨by nlinarith, by nlinarith⟩
  have hcases : (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 4) ∨ (x = 0 ∧ y = 5) ∨
      (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 3) ∨ (x = 2 ∧ y = 4) := by
    interval_cases x <;> interval_cases y <;>
      first | (simp_all; done) | (exfalso; revert hgcd; decide)
  have hlam_d : (N : ℤ) ∣ x * a - y * b := Int.modEq_zero_iff_dvd.mp hlam
  have hz := isRootOfUnity_zeta (by omega : 0 < N)
  have hcase_b1 : zeta N ^ b = 1 → U1S (fourZeta N a b) := u1s_fourZeta_of_zpow_eq_one hN hab
  have hcase_0_2 : (N : ℤ) ∣ 2 * b → U1S (fourZeta N a b) := u1s_fourZeta_of_dvd_two_mul hN hab
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcase_0_2 (by simpa [dvd_neg] using hlam_d)
  · have h3b : (N : ℤ) ∣ 3 * b := by simpa [dvd_neg] using hlam_d
    by_cases h1 : zeta N ^ b = 1
    · exact hcase_b1 h1
    · have hM_ge : 77 ≤ N / Int.gcd a N := by
        have := jac_div_ge a 3 (by norm_num) (gcd_dvd_mul hab h3b); omega
      obtain ⟨k, δ, hk_cop, hδ, hcos_a, _⟩ :=
        ex_near_half (by omega : 1 ≤ N) a (Or.inr ⟨rfl, hM_ge⟩)
      obtain ⟨hq0, hinv0⟩ := sq_add_self_add_one_eq_zero_of_cube_eq_one
          (jac_zpow_one 3 b (by simpa using h3b) (by omega)) h1
      obtain ⟨hqk, hinvk⟩ := sq_add_self_add_one_eq_zero_of_cube_eq_one (jac_zpow_one 3 (k * b) (by
        rw [show ((3 : ℕ) : ℤ) * (k * b) = k * (3 * b) by norm_num; ring]
        exact dvd_mul_of_dvd_right h3b k) (by omega))
            (fun hk1 => h1 ((zeta_zpow_eq_one_iff (by omega) b).mpr
        (natCast_dvd_of_gcd_eq_one_of_dvd_mul hk_cop ((zeta_zpow_eq_one_iff (by omega) _).mp hk1))))
      have hcos_b := two_cos_zeta (by omega : 0 < N) (x := k * b) (c := -1)
        (by rw [zpow_neg, hinvk]; push_cast; linear_combination hqk)
      refine Or.inr ⟨_, fourZeta_conj (by omega : 0 < N) a b k hk_cop, Complex.ofReal_im _, ?_,
        Or.inl ?_⟩
      · simp only [Complex.ofReal_re]; rw [hcos_a, cN, hcos_b]
        have := Real.one_sub_sq_div_two_le_cos (x := δ); have hpi_hi := Real.pi_lt_d4
        have : δ ^ 2 ≤ (0.45 : ℝ) ^ 2 := sq_of_abs (by norm_num) (hδ.trans (by linarith))
        exact lt_of_lt_of_le (by linarith [four_cos_two_pi_div_seven_lt_five_halves]) (neg_le_abs _)
      · rw [show 1 + fourZeta N a b = zeta N ^ a + zeta N ^ (-a) by
          simp only [fourZeta]; rw [zpow_neg (zeta N) b, hinv0]; linear_combination hq0]
        exact numRoots_le_two_of_add (hz.zpow a) (hz.zpow (-a))
  · rcases sq_eq_one_iff.mp (show ((zeta N ^ b) ^ 2) ^ 2 = 1 by
        rw [← pow_mul]; exact jac_zpow_one 4 b (by simpa [dvd_neg] using hlam_d)
          (by omega)) with h2 | hm2
    · exact hcase_0_2 ((zeta_zpow_eq_one_iff (by omega) (2 * b)).mp
        (by rwa [mul_comm, zpow_mul, zpow_two, ← sq]))
    · left; have hinv : zeta N ^ (-b) = -zeta N ^ b := mul_left_cancel₀
        (zpow_ne_zero b (zeta_ne_zero N)) (by rw [← zpow_add₀ (zeta_ne_zero N), add_neg_cancel,
          zpow_zero, mul_neg, ← sq, hm2, neg_neg])
      rw [show fourZeta N a b = zeta N ^ a + zeta N ^ (-a) by simp only [fourZeta, hinv]; ring]
      exact numRoots_le_two_of_add (hz.zpow a) (hz.zpow (-a))
  · exact u1s_pos (case_0_5 hN h330 h390 hab (by simpa [dvd_neg] using hlam_d))
  · rcases sq_eq_one_iff.mp (jac_zpow_one 2 (a - b) (by
        simpa [show 2 * a - 2 * b = 2 * (a - b) by ring] using hlam_d) (by omega)) with h1 | hm1
    · exact u1s_pos (case_linear_pos hN hab 1 (Or.inr (Or.inl rfl))
        (by simpa using (zeta_zpow_eq_one_iff (by omega) _).mp h1))
    · left; have ha_eq : zeta N ^ a = -zeta N ^ b := by
        have := congr_arg (· * zeta N ^ b) hm1
        rwa [← zpow_add₀ (zeta_ne_zero N), sub_add_cancel, neg_one_mul] at this
      rw [show fourZeta N a b = 0 by
        simp only [fourZeta]; rw [zpow_neg, zpow_neg, ha_eq, inv_neg]; ring, numRoots_zero]
      exact Nat.zero_le 2
  · by_cases h1 : zeta N ^ (a - b) = 1
    · exact u1s_pos (case_linear_pos hN hab 1 (Or.inr (Or.inl rfl))
        (by simpa using (zeta_zpow_eq_one_iff (by omega) _).mp h1))
    · left; set w := zeta N ^ (a - b)
      obtain ⟨hq, hinv⟩ := sq_add_self_add_one_eq_zero_of_cube_eq_one (jac_zpow_one 3 (a - b) (by
        simpa [show 3 * a - 3 * b = 3 * (a - b) by ring] using hlam_d) (by omega)) h1
      have ha_eq : zeta N ^ a = w * zeta N ^ b := by
        simp only [w, ← zpow_add₀ (zeta_ne_zero N), sub_add_cancel]
      rw [show fourZeta N a b = (-(w ^ 2) * zeta N ^ b) + (-w * zeta N ^ (-b)) by
        simp only [fourZeta]; rw [zpow_neg, ha_eq, mul_inv, hinv, ← zpow_neg]
        linear_combination (zeta N ^ b + zeta N ^ (-b)) * hq]
      exact numRoots_le_two_of_add (((hz.zpow (a - b)).pow 2).neg.mul (hz.zpow b))
        ((hz.zpow (a - b)).neg.mul (hz.zpow (-b)))
  · rcases sq_eq_one_iff.mp (jac_zpow_one 2 (a - 2 * b) (by
        simpa [show 2 * a - 4 * b = 2 * (a - 2 * b) by ring] using hlam_d) (by omega)) with h1 | hm1
    · exact u1s_pos (case_linear_pos hN hab 2 (Or.inr (Or.inr rfl))
        ((zeta_zpow_eq_one_iff (by omega) _).mp h1))
    · have hM_ge : 116 ≤ N / Int.gcd b N := by
        have h2a : (Int.gcd b N : ℤ) ∣ 2 * a := by
          simpa using dvd_add ((Int.gcd_dvd_right b N).trans hlam_d)
            (dvd_mul_of_dvd_right (Int.gcd_dvd_left b N) 4)
        have hcop : Int.gcd a (Int.gcd b N) = 1 := int_gcd_natCast_eq_one_iff.mpr fun p hp hp1 hpa
            =>
          hp.not_dvd_one (hab ▸ (Int.gcd_eq_natAbs_gcd_natAbs a b ▸ Nat.dvd_gcd
            (Int.natCast_dvd.mp hpa) (Int.natCast_dvd.mp
              ((Int.natCast_dvd_natCast.mpr hp1).trans (Int.gcd_dvd_left b N)))))
        have := jac_div_ge b 2 (by norm_num) (Int.natCast_dvd_natCast.mp
          (natCast_dvd_of_gcd_eq_one_of_dvd_mul hcop (by simpa [mul_comm] using h2a))); omega
      obtain ⟨k, δ, hk_cop, hδ, hcos_b, hcos_2b⟩ :=
        ex_near_half (by omega : 1 ≤ N) b (Or.inl ⟨rfl, hM_ge⟩)
      have hka_rel : zeta N ^ (k * a) = -(zeta N ^ (2 * (k * b))) := by
        have h2 := congr_arg (· * zeta N ^ (2 * (k * b)))
            (zeta_zpow_mul_eq_neg_one (by omega) hm1 hk_cop)
        rwa [← zpow_add₀ (zeta_ne_zero N), show k * (a - 2 * b) + 2 * (k * b) = k * a by ring,
          neg_one_mul] at h2
      have hcos_a : 2 * cN N (k * a : ℤ) = -(2 * Real.cos (2 * δ)) :=
        two_cos_zeta (by omega : 0 < N) (by
          rw [hka_rel, show zeta N ^ (-(k * a)) = -(zeta N ^ (-(2 * (k * b)))) by
              rw [zpow_neg, hka_rel, inv_neg, ← zpow_neg],
            ← neg_add, zeta_add_inv_eq_two_cos (by omega : 0 < N),
            show Real.cos _ = Real.cos (2 * δ) from hcos_2b]
          simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat])
      refine jac_neg_conj (by omega) hk_cop ?_; rw [hcos_a, hcos_b]; have hpi_hi := Real.pi_lt_d4
      have : δ ^ 2 ≤ (0.29 : ℝ) ^ 2 := sq_of_abs (by norm_num) (hδ.trans (by linarith))
      linarith [Real.one_sub_sq_div_two_le_cos (x := δ), Real.one_sub_sq_div_two_le_cos
          (x := 2 * δ),
          four_cos_two_pi_div_seven_lt_five_halves]

/-- **Theorem 4.2.6** (strengthened, absolute value form). Let `N > 230`, `N ≠ 330, 390`,
`gcd(a, b) = 1` and `β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}`. Then either `numRoots β ≤ 2`, or
`β` has a real Galois conjugate `z` with `|z| > 4 cos(2π/7)` such that, moreover,
`numRoots (1 + β) ≤ 2` or `|1 + z| > 4 cos(2π/7)`.

This differs from the printed statement in two ways. The paper claims a *positive* conjugate
larger than `4 cos(2π/7)`, which is false for `N = 232`, `(a, b) = (116, 1)`, where all
conjugates are negative; the absolute value is used instead. The final clause about `1 + β`
replaces the use of positivity when the paper applies the theorem to `β - 1` in the proof of
Theorem 4.2.10. -/
theorem fourZeta_exists_large_conj_strong {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b : ℤ} (hab : Int.gcd a b = 1) :
    let β := zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)
    numRoots β ≤ 2 ∨ ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < |z.re| ∧
      (numRoots (1 + β) ≤ 2 ∨ 4 * Real.cos (2 * π / 7) < |1 + z.re|) := by
  change U1S (fourZeta N a b) -- fold `U1S` and `fourZeta` abbreviations
  rcases lattice_step_useful1 hN h330 h390 hab with hpos_l | ⟨⟨x, y⟩, hlam, hqpos, hqle, hgcd⟩
  · exact u1s_pos hpos_l
  · let sa : ℤ := if 0 ≤ x then 1 else -1; let sb : ℤ := if 0 ≤ y then 1 else -1
    let a₁ : ℤ := sa * a; let b₁ : ℤ := sb * b; let x₁ : ℤ := sa * x; let y₁ : ℤ := sb * y
    have hβeq : fourZeta N a₁ b₁ = fourZeta N a b := by
      simp only [fourZeta, a₁, b₁, sa, sb]; split_ifs <;> simp [add_comm] <;> ring
    have hab₁ : Int.gcd a₁ b₁ = 1 := by simp only [a₁, b₁, sa, sb]; split_ifs <;> simp [hab]
    have hlam₁ : x₁ * a₁ - y₁ * b₁ ≡ 0 [ZMOD N] := by
      rwa [show x₁ * a₁ - y₁ * b₁ = x * a - y * b by
        simp only [a₁, b₁, x₁, y₁, sa, sb]; split_ifs <;> ring]
    have hx₁ : 0 ≤ x₁ := by simp only [x₁, sa]; split_ifs <;> omega
    have hy₁ : 0 ≤ y₁ := by simp only [y₁, sb]; split_ifs <;> omega
    have hq₁ : x₁ ^ 2 + y₁ ^ 2 = x ^ 2 + y ^ 2 := by simp only [x₁, y₁, sa, sb]; split_ifs <;> ring
    have hg₁ : Int.gcd x₁ y₁ = Int.gcd x y := by simp only [x₁, y₁, sa, sb]; split_ifs <;> simp
    rw [← hβeq]; by_cases hxy : x₁ ≤ y₁
    · exact small_vector_reduced hN h330 h390 hab₁ hlam₁ hx₁ hxy (hq₁ ▸ hqpos) (hq₁ ▸ hqle)
        (hg₁ ▸ hgcd)
    · rw [show fourZeta N a₁ b₁ = fourZeta N b₁ a₁ by simp only [fourZeta]; ring]
      exact small_vector_reduced hN h330 h390 (by rwa [Int.gcd_comm])
        (by simpa [neg_sub] using hlam₁.neg) hy₁ (by omega) (by linarith [hq₁, hqpos])
        (by linarith [hq₁, hqle]) (by rwa [Int.gcd_comm, hg₁])

/-- **Theorem 4.2.6** (absolute value form). Let `N > 230`, `N ≠ 330, 390`, `gcd(a, b) = 1` and
`β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}`. Then `numRoots β ≤ 2`, or `β` is Galois conjugate to
`(1 + √5)/√2` or to `√6`, or `β` has a real conjugate `z` with `|z| > 4 cos(2π/7)`.

The printed item (3) asks for a positive conjugate, which is false in general (see
`fourZeta_exists_large_conj_strong`). The two middle alternatives are kept to match the paper;
the proof never produces them. -/
theorem fourZeta_classification {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b : ℤ} (hab : Int.gcd a b = 1) :
    let β := zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)
    numRoots β ≤ 2 ∨ IsGaloisConjugate β (((1 : ℂ) + Real.sqrt 5) / Real.sqrt 2) ∨
      IsGaloisConjugate β (Real.sqrt 6) ∨
      ∃ z ∈ (minpoly ℚ β).rootSet ℂ, z.im = 0 ∧ 4 * Real.cos (2 * π / 7) < |z.re| :=
  (fourZeta_exists_large_conj_strong hN h330 h390 hab).imp_right fun ⟨z, hz, him, hgt, _⟩ =>
    Or.inr (Or.inr ⟨z, hz, him, hgt⟩)

/-- **Theorem 4.2.6** (house form). Let `N > 230`, `N ≠ 330, 390`, `gcd(a, b) = 1` and
`β = ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}`. Then `numRoots β ≤ 2`, or `β` is Galois conjugate to
`(1 + √5)/√2` or to `√6`, or `4 cos(2π/7) ≤ house β`. -/
theorem fourZeta_house_classification {N : ℕ} (hN : 230 < N) (h330 : N ≠ 330) (h390 : N ≠ 390)
    {a b : ℤ} (hab : Int.gcd a b = 1) :
    let β := zeta N ^ a + zeta N ^ (-a) + zeta N ^ b + zeta N ^ (-b)
    numRoots β ≤ 2 ∨ IsGaloisConjugate β (((1 : ℂ) + Real.sqrt 5) / Real.sqrt 2) ∨
      IsGaloisConjugate β (Real.sqrt 6) ∨ 4 * Real.cos (2 * π / 7) ≤ house β :=
  (fourZeta_classification hN h330 h390 hab).imp_right fun h => h.imp_right fun h =>
    h.imp_right fun ⟨z, hz, him, hgt⟩ => hgt.le.trans ((norm_eq_abs_re_of_im_eq_zero him) ▸
      norm_le_house (fourZeta_int (by omega : 0 < N) a b).isAlgebraic hz)

/-! ### The number `η` and Lemma 4.2.5 -/

private noncomputable abbrev c60 (x : ℝ) : ℝ := Real.cos (2 * π * x / 60)

private noncomputable abbrev z60 : ℂ := zeta 60

private lemma cycHom_z60 {L : ℕ} [NeZero L] (h60 : 60 ∣ L) (u : (ZMod L)ˣ) (a : ℤ) :
    cyclotomicRingHom L u (z60 ^ a) = z60 ^ (((u : ZMod L).val : ℤ) * a) :=
        cyclotomicRingHom_zeta_zpow_of_dvd
        (by norm_num) h60 u a

private lemma z60_rels : z60 ^ 30 = -1 ∧
    z60 ^ 27 + z60 ^ 25 - z60 ^ 21 - z60 ^ 9 + z60 ^ 5 + z60 ^ 3 = 0 ∧
    z60 ^ 29 + z60 ^ 17 - z60 ^ 13 - z60 + z60 ^ 5 + z60 ^ 3 - z60 ^ 21 = 0 := by
  have hpr := isPrimitiveRoot_zeta (by norm_num : 0 < 60); have h30 : z60 ^ 30 = -1 :=
    (sq_eq_one_iff.mp (by rw [← pow_mul]; exact zeta_pow_self 60)).resolve_left fun h => by
      have := (hpr.pow_eq_one_iff_dvd 30).mp h; omega
  have h20 : z60 ^ 20 - z60 ^ 10 + 1 = 0 := (mul_eq_zero.mp (show (z60 ^ 10 + 1) *
    (z60 ^ 20 - z60 ^ 10 + 1) = 0 by linear_combination h30)).resolve_left fun h => by
      have := (hpr.pow_eq_one_iff_dvd 20).mp (by linear_combination (z60 ^ 10 - 1) * h); omega
  have hphi : z60 ^ 16 + z60 ^ 14 - z60 ^ 10 - z60 ^ 8 - z60 ^ 6 + z60 ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp (show (z60 ^ 4 - z60 ^ 2 + 1) * (z60 ^ 16 + z60 ^ 14 - z60 ^ 10 - z60 ^ 8 -
      z60 ^ 6 + z60 ^ 2 + 1) = 0 by linear_combination h20)).resolve_left fun h => by
        have := (hpr.pow_eq_one_iff_dvd 12).mp
          (by linear_combination ((z60 ^ 6 - 1) * (z60 ^ 2 + 1)) * h); omega
  exact ⟨h30, by linear_combination (z60 ^ 11 + z60 ^ 3) * hphi,
    by linear_combination (z60 ^ 13 - z60 ^ 11 + z60 ^ 9 - z60 ^ 5 + 2 * z60 ^ 3 - z60) * hphi⟩

private lemma z60_red {n : ℕ} (hn : 30 ≤ n) : z60 ^ n = -z60 ^ (n - 30) := by
  rw [← neg_one_mul, ← z60_rels.left, ← pow_add, Nat.add_sub_of_le hn]

private lemma eta_z60 : eta3 = z60 ^ 5 + z60 ^ 3 + z60 ^ 51 := by
  simp only [eta3_def, z60, zeta_eq_zeta_pow_div (by norm_num : 0 < 12) (by norm_num : 0 < 60)
      (by norm_num),
    zeta_eq_zeta_pow_div (by norm_num : 0 < 20) (by norm_num : 0 < 60) (by norm_num)]; norm_num
        [← pow_mul]

private lemma eta_int : IsCyclotomicInt eta3 := by
  rw [eta_z60]; have hz := isRootOfUnity_zeta (by norm_num : 0 < 60)
  exact ((cycRoot (hz.pow 5)).add (cycRoot (hz.pow 3))).add (cycRoot (hz.pow 51))

private lemma eta_inv : eta3 = z60 ^ (-5 : ℤ) + z60 ^ (-3 : ℤ) + z60 ^ (-51 : ℤ) := by
  rw [eta_z60, zeta_zpow_eq_of_modEq (show (-5 : ℤ) ≡ (55 : ℕ) [ZMOD 60] by decide),
    zeta_zpow_eq_of_modEq (show (-3 : ℤ) ≡ (57 : ℕ) [ZMOD 60] by decide),
    zeta_zpow_eq_of_modEq (show (-51 : ℤ) ≡ (9 : ℕ) [ZMOD 60] by decide), zpow_natCast,
        zpow_natCast,
    zpow_natCast, z60_red (n := 51) (by omega), z60_red (n := 55) (by omega),
    z60_red (n := 57) (by omega)]; linear_combination z60_rels.right.left

private lemma cycHom_eta {L : ℕ} [NeZero L] (h60 : 60 ∣ L) (u : (ZMod L)ˣ) :
    cyclotomicRingHom L u eta3 = ((c60 ((((u : ZMod L).val : ℤ) * 5 : ℤ) : ℝ) +
      c60 ((((u : ZMod L).val : ℤ) * 3 : ℤ) : ℝ) +
      c60 ((((u : ZMod L).val : ℤ) * 51 : ℤ) : ℝ) : ℝ) : ℂ) := by
  set v : ℤ := ((u : ZMod L).val : ℤ)
  have h1 : cyclotomicRingHom L u eta3 = z60 ^ (v * 5) + z60 ^ (v * 3) + z60 ^ (v * 51) := by
    conv_lhs => rw [show eta3 = z60 ^ (5 : ℤ) + z60 ^ (3 : ℤ) + z60 ^ (51 : ℤ) by
      rw [eta_z60]; rfl]
    simp only [map_add, cycHom_z60 h60]; rfl
  have h2 : cyclotomicRingHom L u eta3 = z60 ^ (-(v * 5)) + z60 ^ (-(v * 3)) + z60 ^
      (-(v * 51)) := by
    conv_lhs => rw [eta_inv]
    simp only [map_add, cycHom_z60 h60, mul_neg]; rfl
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [show 2 * cyclotomicRingHom L u eta3 = (z60 ^ (v * 5) + z60 ^ (-(v * 5))) +
      (z60 ^ (v * 3) + z60 ^ (-(v * 3))) + (z60 ^ (v * 51) + z60 ^ (-(v * 51))) by
      linear_combination h1 + h2, z60, zeta_add_inv_eq_two_cos (by norm_num : 0 < 60),
    zeta_add_inv_eq_two_cos (by norm_num : 0 < 60), zeta_add_inv_eq_two_cos (by norm_num : 0 < 60)]
  simp only [c60, Nat.cast_ofNat, Complex.ofReal_add]; ring

private lemma eta_cos : eta3 = ((c60 5 + c60 3 + c60 51 : ℝ) : ℂ) := by
  have h1 : ((1 : (ZMod 60)ˣ) : ZMod 60).val = 1 := rfl; have h := cycHom_eta (L := 60) dvd_rfl 1
  have hfix : cyclotomicRingHom 60 1 eta3 = eta3 := by
    rw [eta_z60, ← zpow_natCast z60 5, ← zpow_natCast z60 3, ← zpow_natCast z60 51, map_add,
      map_add, cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl, h1]; simp
  rw [hfix, h1] at h; simpa only [Nat.cast_one, one_mul, Int.cast_ofNat] using h

private lemma eta_re_gt : (239 : ℝ) / 100 < eta3.re ∧ eta3.im = 0 := by
  refine ⟨?_, by rw [eta_cos, Complex.ofReal_im]⟩
  rw [eta_cos, Complex.ofReal_re, c60, c60, c60, show 2 * π * 5 / 60 = π / 6 by ring]
  rw [show 2 * π * 3 / 60 = π / 10 by ring, show 2 * π * 51 / 60 = 2 * π - (π / 2 - π / 5) by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_two_sub]
  have hlo := Real.pi_gt_d4; have hhi := Real.pi_lt_d4
  have := Real.one_sub_sq_div_two_le_cos (x := π / 6)
  have := Real.one_sub_sq_div_two_le_cos (x := π / 10); have :=
      sin_ge_sub_cube_div_six (x := π / 5) (by positivity)
  have : (π / 6) ^ 2 < (0.5236 : ℝ) ^ 2 := by nlinarith
  have : (π / 10) ^ 2 < (0.3142 : ℝ) ^ 2 := by nlinarith
  linarith [show (π / 5) ^ 3 < (0.6284 : ℝ) ^ 3 by nlinarith [sq_nonneg (π / 5), Real.pi_pos]]

private lemma cos60_mod {x y : ℤ} (h : x ≡ y [ZMOD 60]) : c60 x = c60 y :=
  by simpa only [c60, Nat.cast_ofNat] using cos_two_pi_mul_div_eq_of_modEq (by norm_num : 0 < 60) h

private lemma c60_eq {x y : ℤ} (h : x ≡ y [ZMOD 60] ∨ x ≡ -y [ZMOD 60]) : c60 x = c60 y :=
  h.elim cos60_mod fun h => by
    rw [cos60_mod h, c60, c60, show 2 * π * ((-y : ℤ) : ℝ) / 60 = -(2 * π * (y : ℝ) / 60) by
      push_cast; ring, Real.cos_neg]

private lemma c60_neg {x y : ℤ} (h : x ≡ y + 30 [ZMOD 60] ∨ x ≡ 30 - y [ZMOD 60]) :
    c60 x = -c60 y := h.elim (fun h => by
    rw [cos60_mod h, c60, c60, show 2 * π * ((y + 30 : ℤ) : ℝ) / 60 =
      2 * π * (y : ℝ) / 60 + π by push_cast; ring, Real.cos_add_pi]) fun h => by
    rw [cos60_mod h, c60, c60, show 2 * π * ((30 - y : ℤ) : ℝ) / 60 =
      π - 2 * π * (y : ℝ) / 60 by push_cast; ring, Real.cos_pi_sub]

private def rel60 (a b : ℕ) : Bool :=
  a % 60 == b || a % 60 + b == 60 || a % 60 + b == 30 || a % 60 == b + 30

private lemma abs_cos60 {a b : ℕ} (h : rel60 a b = true) : |c60 a| = |c60 b| := by
  have hmod : (a : ℤ) ≡ ((a % 60 : ℕ) : ℤ) [ZMOD 60] := by exact_mod_cast (Nat.mod_modEq a 60).symm
  simp only [rel60, Bool.or_eq_true, beq_iff_eq] at h
  rw [← Int.cast_natCast a, ← Int.cast_natCast b]; rcases h with ((h | h) | h) | h
  · rw [c60_eq (Or.inl (hmod.trans (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩ : _ ≡ (b : ℤ) [ZMOD 60])))]
  · rw [c60_eq (Or.inr (hmod.trans (Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩ :
      _ ≡ -(b : ℤ) [ZMOD 60])))]
  · rw [c60_neg (Or.inr (hmod.trans (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩ :
      _ ≡ 30 - (b : ℤ) [ZMOD 60]))), abs_neg]
  · rw [c60_neg (Or.inl (hmod.trans (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩ :
      _ ≡ (b : ℤ) + 30 [ZMOD 60]))), abs_neg]

private lemma house_eq_cycHom60 {α β : ℂ} (hα : IsCyclotomicInt α) (u : (ZMod 60)ˣ)
    (hmap : cyclotomicRingHom 60 u α = β) : house β = house α :=
  hmap ▸ house_eq_of_isGaloisConjugate ((isGaloisConjugate_iff_mem_rootSet hα.isAlgebraic).mpr
    (cyclotomicRingHom_mem_rootSet u hα.isAlgebraic)).symm

/-- `η` is its own largest conjugate in absolute value. -/
private lemma house_eta3 : house eta3 = ‖eta3‖ := by
  refine le_antisymm ((house_le_iff eta_int.isAlgebraic).mpr fun z hz => ?_)
    (self_norm_le_house eta_int.isAlgebraic)
  have hz60 := zeta_mem_cyclotomicIntermediateField (N := 60)
  have hmem : eta3 ∈ Complex.cyclotomicIntermediateField 60 :=
    eta_z60 ▸ add_mem (add_mem (pow_mem hz60 5) (pow_mem hz60 3)) (pow_mem hz60 51)
  obtain ⟨u, rfl⟩ := exists_cyclotomicRingHom_eq_of_mem_rootSet hmem eta_int.isAlgebraic hz; set v
      : ℕ := (u : ZMod 60).val
  have hv_cop : Nat.gcd v 60 = 1 := (ZMod.val_coe_unit_coprime u).gcd_eq_one
  rw [cycHom_eta (L := 60) dvd_rfl u, Complex.norm_real, Real.norm_eq_abs]
  have hdec : (List.range 60).all (fun k => Nat.gcd k 60 != 1 || (rel60 (k * 5) 5 &&
      ((rel60 (k * 3) 3 && rel60 (k * 51) 9) || (rel60 (k * 3) 9 && rel60 (k * 51) 3)))) = true :=
    by decide
  have hm := List.all_eq_true.mp hdec v (List.mem_range.mpr (ZMod.val_lt _))
  simp only [hv_cop, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hm
  have hm5 : |c60 (v * 5 : ℕ)| = |c60 5| := by simpa using abs_cos60 hm.left
  have hm39 : |c60 (v * 3 : ℕ)| + |c60 (v * 51 : ℕ)| = |c60 3| + |c60 51| := by
    have h951 : |c60 (9 : ℕ)| = |c60 51| := by
      simpa using (abs_cos60 (a := 51) (b := 9) (by decide)).symm
    rcases hm.right with ⟨h3, h51⟩ | ⟨h3, h51⟩ <;>
      rw [abs_cos60 h3, abs_cos60 h51, h951] <;> simp [add_comm]
  have hp : 0 ≤ c60 5 ∧ 0 ≤ c60 3 ∧ 0 ≤ c60 51 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
     Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
      rw [c60, show 2 * π * 51 / 60 = 2 * π - 3 * π / 10 by ring, Real.cos_two_pi_sub]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hnorm : ‖eta3‖ = c60 5 + c60 3 + c60 51 := by
    rw [norm_eq_abs_re_of_im_eq_zero eta_re_gt.right, eta_cos, Complex.ofReal_re, abs_of_nonneg
        (by linarith)]
  have htri : |c60 (((v : ℤ) * 5 : ℤ) : ℝ) + c60 (((v : ℤ) * 3 : ℤ) : ℝ) +
      c60 (((v : ℤ) * 51 : ℤ) : ℝ)| ≤
      |c60 (v * 5 : ℕ)| + |c60 (v * 3 : ℕ)| + |c60 (v * 51 : ℕ)| := by
    push_cast; linarith [abs_add_le (c60 ((v : ℝ) * 5) + c60 ((v : ℝ) * 3)) (c60 ((v : ℝ) * 51)),
      abs_add_le (c60 ((v : ℝ) * 5)) (c60 ((v : ℝ) * 3))]
  rw [hnorm]; linarith [abs_of_nonneg hp.left, abs_of_nonneg hp.right.left,
    abs_of_nonneg hp.right.right]

private lemma house_z60 : house (z60 + z60 ^ (-1 : ℤ)) = 2 * Real.cos (2 * π / 60) := by
  have hz := isRootOfUnity_zeta (by norm_num : 0 < 60)
  have hint : IsCyclotomicInt (z60 + z60 ^ (-1 : ℤ)) := (cycRoot hz).add (cycRoot (hz.zpow (-1)))
  have hmem : z60 + z60 ^ (-1 : ℤ) ∈ Complex.cyclotomicIntermediateField 60 :=
    add_mem zeta_mem_cyclotomicIntermediateField (zpow_mem zeta_mem_cyclotomicIntermediateField _)
  have hcos_nn := Real.cos_nonneg_of_mem_Icc (x := 2 * π / 60)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_antisymm ((house_le_iff hint.isAlgebraic).mpr fun z hz => ?_) ?_
  · obtain ⟨u, rfl⟩ := exists_cyclotomicRingHom_eq_of_mem_rootSet hmem hint.isAlgebraic hz; set v :
        ℕ := (u : ZMod 60).val
    have hv : Nat.gcd v 60 = 1 := (ZMod.val_coe_unit_coprime u).gcd_eq_one
    rw [show cyclotomicRingHom 60 u (z60 + z60 ^ (-1 : ℤ)) = ((2 * c60 v : ℝ) : ℂ) by
        rw [show z60 + z60 ^ (-1 : ℤ) = z60 ^ (1 : ℤ) + z60 ^ (-1 : ℤ) by rw [zpow_one], map_add,
          cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl, mul_one, mul_neg_one, z60,
          zeta_add_inv_eq_two_cos (by norm_num : 0 < 60)]
        simp only [c60, Int.cast_natCast, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
        rfl, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hdec : (List.range 60).all (fun k => Nat.gcd k 60 != 1 ||
        (List.range 15).any (fun j => rel60 k (j + 1))) = true := by decide
    have hm := List.all_eq_true.mp hdec v (List.mem_range.mpr (ZMod.val_lt _))
    simp only [hv, bne_self_eq_false, Bool.false_or, List.any_eq_true, List.mem_range] at hm
    obtain ⟨j, hj, hrel⟩ := hm
    have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have : ((j + 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : j + 1 ≤ 15)
    rw [abs_cos60 hrel, c60, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)]
    linarith [Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos] : 2 * π / 60 ≤ 2 * π * ((j + 1 : ℕ) : ℝ) / 60)]
  · have hself := self_norm_le_house hint.isAlgebraic
    have heq : z60 + z60 ^ (-1 : ℤ) = ((2 * Real.cos (2 * π / 60) : ℝ) : ℂ) := by
      have h := zeta_add_inv_eq_two_cos (by norm_num : 0 < 60) 1; rw [zpow_one] at h; rw [z60, h]
      simp only [Int.cast_one, Nat.cast_ofNat, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    conv_lhs at hself => rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hself

/-- For `k` coprime to `lcm 60 N`, the absolute value of the conjugate of `η + ζ_N^a + ζ_N^{-a}`
under `ζ ↦ ζ^k` is at most its house. -/
private lemma eta_conj {N : ℕ} (hN : 1 ≤ N) (a k : ℤ) (hk : Int.gcd k (Nat.lcm 60 N) = 1) :
    |c60 (k * 5 : ℤ) + c60 (k * 3 : ℤ) + c60 (k * 51 : ℤ) +
      2 * Real.cos (2 * π * ((k * a : ℤ) : ℝ) / N)| ≤
      house (eta3 + zeta N ^ a + zeta N ^ (-a)) := by
  set L := Nat.lcm 60 N; have : NeZero L := ⟨(Nat.lcm_pos (by norm_num) hN).ne'⟩
  obtain ⟨u, hu⟩ := exists_unit_val_modEq (L := L) hk; have hz := isRootOfUnity_zeta
      (by omega : 0 < N)
  have h60L := Nat.dvd_lcm_left 60 N; have hNL := Nat.dvd_lcm_right 60 N
  have hβ_int : IsCyclotomicInt (eta3 + zeta N ^ a + zeta N ^ (-a)) :=
    (eta_int.add (cycRoot (hz.zpow a))).add (cycRoot (hz.zpow (-a)))
  set v : ℤ := ((u : ZMod L).val : ℤ); have hv60 := hu.of_dvd (Int.natCast_dvd_natCast.mpr h60L)
  have hvN := hu.of_dvd (Int.natCast_dvd_natCast.mpr hNL)
  have hmap : cyclotomicRingHom L u (eta3 + zeta N ^ a + zeta N ^ (-a)) =
      ((c60 (k * 5 : ℤ) + c60 (k * 3 : ℤ) + c60 (k * 51 : ℤ) +
        2 * Real.cos (2 * π * ((k * a : ℤ) : ℝ) / N) : ℝ) : ℂ) := by
    rw [map_add, map_add, cycHom_eta h60L u, cyclotomicRingHom_zeta_zpow_of_dvd (by omega : 0 < N)
        hNL,
      cyclotomicRingHom_zeta_zpow_of_dvd (by omega : 0 < N) hNL, add_assoc, zeta_zpow_eq_of_modEq
          (hvN.mul_right a),
      zeta_zpow_eq_of_modEq
          (by rw [mul_neg]; exact (hvN.mul_right a).neg : v * (-a) ≡ -(k * a) [ZMOD N]),
      zeta_add_inv_eq_two_cos (by omega : 0 < N) (k * a), cos60_mod (hv60.mul_right 5),
      cos60_mod (hv60.mul_right 3), cos60_mod (hv60.mul_right 51)]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hle := norm_le_house hβ_int.isAlgebraic
    (hmap ▸ cyclotomicRingHom_mem_rootSet u hβ_int.isAlgebraic)
  rwa [Complex.norm_real, Real.norm_eq_abs] at hle

/-- Lemma 4.2.5 for `N = A` and `a = r` in the eight listed cases `(A, ±r)`, which are treated
individually. -/
private lemma eta_special_cases {A r : ℕ} (hr_lt : r < A)
    (hspec : (A, min r (A - r)) ∈ [(4, 1), (12, 5), (20, 7), (20, 9),
      (60, 17), (60, 19), (60, 23), (60, 29)]) :
    let β := eta3 + zeta A ^ (r : ℤ) + zeta A ^ (-(r : ℤ))
    house β = 2 * Real.cos (2 * π / 60) ∨ (IsGaloisConjugate β eta3 ∧ house β = ‖eta3‖) ∨
      4 * Real.cos (2 * π / 7) ≤ house β := by
  set r' := min r (A - r); have hsym : zeta A ^ (r : ℤ) + zeta A ^ (-(r : ℤ)) =
      zeta A ^ (r' : ℤ) + zeta A ^ (-(r' : ℤ)) := by
    by_cases hle : r ≤ A - r
    · simp only [r', min_eq_left hle]
    · simp only [r', min_eq_right (le_of_not_ge hle)]
      rw [add_comm, zeta_zpow_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩ :
          (r : ℤ) ≡ -((A - r : ℕ) : ℤ) [ZMOD A]),
        zeta_zpow_eq_of_modEq
            (Int.modEq_iff_dvd.mpr ⟨1, by omega⟩ : -(r : ℤ) ≡ ((A - r : ℕ) : ℤ) [ZMOD A])]
  rw [show eta3 + zeta A ^ (r : ℤ) + zeta A ^ (-(r : ℤ)) =
      eta3 + zeta A ^ (r' : ℤ) + zeta A ^ (-(r' : ℤ)) by rw [add_assoc, hsym, ← add_assoc]]
  obtain ⟨_, h6, h7⟩ := z60_rels
  have hz_sum : ∀ B k q : ℕ, 0 < B → B ∣ 60 → (-(k : ℤ) ≡ (q : ℕ) [ZMOD B]) →
      zeta B ^ (k : ℤ) + zeta B ^ (-(k : ℤ)) = z60 ^ (60 / B * k) + z60 ^ (60 / B * q) :=
    fun B k q hB hB60 hq => by
      rw [zeta_zpow_eq_of_modEq hq, zpow_natCast, zpow_natCast, zeta_eq_zeta_pow_div hB
          (by norm_num : 0 < 60) hB60,
        ← pow_mul, ← pow_mul]
  have hconj_eta : ∀ v : ℕ, Nat.gcd v 60 = 1 → ∀ β : ℂ,
      β = z60 ^ (v * 5 % 60) + z60 ^ (v * 3 % 60) + z60 ^ (v * 51 % 60) →
      IsGaloisConjugate β eta3 ∧ house β = ‖eta3‖ := fun v hv β hβ => by
    obtain ⟨u, hu⟩ := exists_unit_val_modEq (L := 60) ((Int.gcd_natCast_natCast v 60).trans hv)
    have hzpow : ∀ c : ℕ, z60 ^ (((u : ZMod 60).val : ℤ) * (c : ℤ)) = z60 ^ (v * c % 60) :=
      fun c => by rw [z60, zeta_zpow_eq_of_modEq ((hu.mul_right (c : ℤ)).trans
        (show (v : ℤ) * (c : ℤ) ≡ ((v * c % 60 : ℕ) : ℤ) [ZMOD 60] by
          exact_mod_cast (Nat.mod_modEq (v * c) 60).symm)), zpow_natCast]
    have hmap : cyclotomicRingHom 60 u eta3 = β := by
      rw [hβ, eta_z60, ← zpow_natCast z60 5, ← zpow_natCast z60 3, ← zpow_natCast z60 51,
        map_add, map_add, cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl,
        hzpow 5, hzpow 3, hzpow 51]
    exact ⟨((isGaloisConjugate_iff_mem_rootSet eta_int.isAlgebraic).mpr
      (hmap ▸ cyclotomicRingHom_mem_rootSet u eta_int.isAlgebraic)).symm,
      by rw [house_eq_cycHom60 eta_int u hmap, house_eta3]⟩
  have hconj_z60 : ∀ v : ℕ, Nat.gcd v 60 = 1 → ∀ β : ℂ,
      β = z60 ^ (v : ℤ) + z60 ^ (-(v : ℤ)) → house β = 2 * Real.cos (2 * π / 60) :=
    fun v hv β hβ => by
      obtain ⟨u, hu⟩ := exists_unit_val_modEq (L := 60) ((Int.gcd_natCast_natCast v 60).trans hv)
      have hz := isRootOfUnity_zeta (by norm_num : 0 < 60)
      rw [house_eq_cycHom60 ((cycRoot hz).add (cycRoot (hz.zpow (-1)))) u (by
        rw [show z60 + z60 ^ (-1 : ℤ) = z60 ^ (1 : ℤ) + z60 ^ (-1 : ℤ) by rw [zpow_one],
          map_add, cycHom_z60 dvd_rfl, cycHom_z60 dvd_rfl, mul_one, mul_neg_one, z60,
          zeta_zpow_eq_of_modEq hu, zeta_zpow_eq_of_modEq hu.neg, hβ]), house_z60]
  have hpi_hi := Real.pi_lt_d4; have hcos30 : (99 : ℝ) / 100 < Real.cos (2 * π / 60) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * π / 60)
    nlinarith [Real.pi_pos, show (2 * π / 60) ^ 2 < (0.11 : ℝ) ^ 2 by nlinarith [Real.pi_pos]]
  have hre : eta3.re = c60 5 + c60 3 + c60 51 := by rw [eta_cos, Complex.ofReal_re]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hspec
  rcases hspec with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ |
      ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ <;> rw [hr']
  · right; left; rw [add_assoc, hz_sum 4 1 3 (by norm_num) (by norm_num) (by decide)]
    norm_num; rw [z60_red (n := 45) (by omega), add_neg_cancel, add_zero]
    exact ⟨IsGaloisConjugate.refl eta_int.isAlgebraic, house_eta3⟩
  · right; left; refine hconj_eta 19 (by decide) _ ?_
    rw [add_assoc, hz_sum 12 5 7 (by norm_num) (by norm_num) (by decide), eta_z60]; norm_num
    rw [z60_red (n := 51) (by omega), z60_red (n := 35) (by omega), z60_red (n := 57) (by omega)]
    linear_combination h6
  · right; left; refine hconj_eta 13 (by decide) _ ?_
    rw [add_assoc, hz_sum 20 7 13 (by norm_num) (by norm_num) (by decide), eta_z60]; norm_num
    rw [z60_red (n := 51) (by omega), z60_red (n := 39) (by omega)]; ring
  · right; left; refine hconj_eta 23 (by decide) _ ?_
    rw [add_assoc, hz_sum 20 9 11 (by norm_num) (by norm_num) (by decide), eta_z60]; norm_num
    rw [z60_red (n := 51) (by omega), z60_red (n := 55) (by omega)]; linear_combination h6
  · left; refine hconj_z60 1 (by decide) _ ?_
    rw [add_assoc, hz_sum 60 17 43 (by norm_num) dvd_rfl (by decide),
      hz_sum 60 1 59 (by norm_num) dvd_rfl (by decide), eta_z60]; norm_num
    rw [z60_red (n := 51) (by omega), z60_red (n := 43) (by omega), z60_red (n := 59) (by omega)]
    linear_combination h7
  · right; right; have hle := eta_conj (N := 60) (by norm_num) 19 19 (by decide)
    rw [cos_two_pi_mul_div_eq_of_modEq (by norm_num : 0 < 60)
        (show (19 * 19 : ℤ) ≡ 1 [ZMOD 60] by decide),
      c60_neg (x := 19 * 5) (y := 5) (Or.inl (by decide)),
      c60_eq (x := 19 * 3) (y := 3) (Or.inr (by decide)),
      c60_eq (x := 19 * 51) (y := 51) (Or.inr (by decide))] at hle
    have hcos5 : c60 5 < (87 : ℝ) / 100 := by
      rw [c60, show 2 * π * 5 / 60 = π / 6 by ring, Real.cos_pi_div_six]
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < 1.74 ^ 2)]
    have hle' := (le_abs_self _).trans hle; push_cast at hle'; rw [mul_one] at hle'
    linarith [eta_re_gt.left, four_cos_two_pi_div_seven_lt_five_halves]
  · right; right; have hle := eta_conj (N := 60) (by norm_num) 23 47 (by decide)
    rw [cos_two_pi_mul_div_eq_of_modEq (by norm_num : 0 < 60)
        (show (47 * 23 : ℤ) ≡ 1 [ZMOD 60] by decide),
      c60_eq (x := 47 * 5) (y := 5) (Or.inr (by decide)),
      c60_neg (x := 47 * 3) (y := 51) (Or.inl (by decide)),
      c60_eq (x := 47 * 51) (y := 3) (Or.inr (by decide))] at hle
    have hcos51 : c60 51 < (63 : ℝ) / 100 := by
      rw [c60, show 2 * π * 51 / 60 = 2 * π - (π / 2 - π / 5) by ring, Real.cos_two_pi_sub,
        Real.cos_pi_div_two_sub]; linarith [Real.sin_le (by positivity : (0 : ℝ) ≤ π / 5)]
    have hle' := (le_abs_self _).trans hle; push_cast at hle'; rw [mul_one] at hle'
    linarith [eta_re_gt.left, four_cos_two_pi_div_seven_lt_five_halves]
  · left; refine hconj_z60 13 (by decide) _ ?_
    rw [add_assoc, hz_sum 60 29 31 (by norm_num) dvd_rfl (by decide),
      hz_sum 60 13 47 (by norm_num) dvd_rfl (by decide), eta_z60]; norm_num
    rw [z60_red (n := 51) (by omega), z60_red (n := 47) (by omega), z60_red (n := 31) (by omega)]
    linear_combination h7

/-- Boolean certificate for Lemma 4.2.5 at `N = A * M`, `A = gcd(N, 60)`, `a ≡ r` modulo `A`:
either `M = 1` and `(A, ±r)` is one of the cases of `eta_special_cases`, or some `b` coprime to
`M` with `b ≡ r` modulo `A` has `|b| ≤ 7N/30`, or some `b` coprime to `M` with `b ≡ 29 r` modulo
`A` has `|b - N/2| ≤ 7N/30`. -/
private def etaCaseOk (A M r : ℕ) : Bool :=
  let N := A * M
  (M == 1 && (A, min r (A - r)) ∈ [(4, 1), (12, 5), (20, 7), (20, 9),
      (60, 17), (60, 19), (60, 23), (60, 29)]) ||
  (List.range 7).any (fun t => let b : ℤ := (r : ℤ) + ((t : ℤ) - 3) * (A : ℤ)
    b.natAbs * 30 ≤ 7 * N && Nat.gcd b.natAbs M == 1) ||
  (List.range 8).any (fun t => let b : ℕ := (29 * r) % A + t * A
    (2 * (b : ℤ) - (N : ℤ)).natAbs * 30 ≤ 14 * N && Nat.gcd b M == 1)

private lemma etaCaseOk_all : (List.range 61).all (fun A => !(decide (A ∣ 60)) ||
    ([1, 2, 3, 4, 5, 6, 7, 10, 12] : List ℕ).all (fun M => Nat.gcd (A * M) 60 != A ||
      (List.range A).all (fun r => Nat.gcd r A != 1 || etaCaseOk A M r))) = true := by decide

/-- The bound `4 cos(2π/7) ≤ house (η + ζ_N^a + ζ_N^{-a})` used in Lemma 4.2.5: it holds as soon
as some `b` prime to `N` with `b ≡ c * a` modulo `gcd(N, 60)` has `2 * b - s * N` small, for
`(c, s) = (1, 0)` or `(29, 1)`. -/
private lemma four_cos_le_house_eta3_add_of_small {N : ℕ} (hN : 1 ≤ N) {a : ℤ}
    (haN : Int.gcd a N = 1) {c s : ℤ} (hcs : (c = 1 ∧ s = 0) ∨ (c = 29 ∧ s = 1)) {b : ℤ}
    (hb_mod : b ≡ c * a [ZMOD (Nat.gcd N 60 : ℕ)]) (hbN : Int.gcd b N = 1)
    (hbd : (2 * b - s * (N : ℤ)).natAbs * 30 ≤ 14 * N) :
    4 * Real.cos (2 * π / 7) ≤ house (eta3 + zeta N ^ a + zeta N ^ (-a)) := by
  set A := Nat.gcd N 60
  have hAN := Nat.gcd_dvd_left N 60
  have hcos_7pi15 : (20 : ℝ) / 100 < 2 * Real.cos (7 * π / 15) := by
    rw [show 7 * π / 15 = π / 2 - π / 30 by ring, Real.cos_pi_div_two_sub]
    have := sin_ge_sub_cube_div_six (x := π / 30) (by positivity); have hlo := Real.pi_gt_d4
    have hhi := Real.pi_lt_d4
    linarith [show (π / 30) ^ 3 < (0.11 : ℝ) ^ 3 by nlinarith [sq_nonneg (π / 30), Real.pi_pos]]
  have haA : Int.gcd a A = 1 :=
    int_gcd_natCast_eq_one_iff.mpr fun p hp hpA hpa => int_gcd_natCast_eq_one_iff.mp haN p hp
        (hpA.trans hAN) hpa
  have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hc60 : Int.gcd c 60 = 1 := by rcases hcs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨k₂, hk₂_cop, hk₂a⟩ := exists_gcd_eq_one_mul_modEq hN a b (by simp [haN, hbN])
  rw [haN, Nat.cast_one, one_mul] at hk₂a; have hk₂c : k₂ ≡ c [ZMOD A] := by
    obtain ⟨q, hq⟩ := Int.ModEq.dvd
      ((hk₂a.of_dvd (Int.natCast_dvd_natCast.mpr hAN)).trans hb_mod)
    exact Int.modEq_iff_dvd.mpr (natCast_dvd_of_gcd_eq_one_of_dvd_mul haA
      (⟨q, by linarith⟩ : (A : ℤ) ∣ a * (c - k₂)))
  obtain ⟨k, hk_cop, hk60, hkN⟩ :=
    exists_gcd_lcm_eq_one_modEq hc60 hk₂_cop (by rw [Nat.gcd_comm]; exact hk₂c.symm)
  have hle := eta_conj hN a k hk_cop
  rw [cos60_mod (hk60.mul_right 5), cos60_mod (hk60.mul_right 3), cos60_mod (hk60.mul_right 51),
    cos_two_pi_mul_div_eq_of_modEq (by omega : 0 < N) ((hkN.mul_right a).trans hk₂a)] at hle
  have hcos_shift : Real.cos (7 * π / 15) ≤
      Real.cos (π * (2 * (b : ℝ) - (s : ℝ) * (N : ℝ)) / N) := by
    apply cos_le_cos_of_abs_le (by linarith [Real.pi_pos])
    have hbdR : |2 * (b : ℝ) - (s : ℝ) * (N : ℝ)| * 30 ≤ 14 * (N : ℝ) := by
      have h := hnatAbs_cast (2 * b - s * (N : ℤ)); push_cast at h; rw [← h]; exact_mod_cast hbd
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < N),
      div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show c60 (1 * 5 : ℤ) + c60 (1 * 3 : ℤ) + c60 (1 * 51 : ℤ) = eta3.re by
        rw [eta_cos, Complex.ofReal_re]; norm_num] at hle
    rw [show 2 * π * (b : ℝ) / N = π * (2 * (b : ℝ) - ((0 : ℤ) : ℝ) * N) / N by
        push_cast; ring] at hle
    linarith [eta_re_gt.left, four_cos_two_pi_div_seven_lt_five_halves, (le_abs_self _).trans
        hle]
  · rw [c60_neg (x := 29 * 5) (y := 5) (Or.inr (by decide)),
      c60_neg (x := 29 * 3) (y := 3) (Or.inr (by decide)),
      c60_neg (x := 29 * 51) (y := 51) (Or.inr (by decide)), -- negate eta3.re
      show -c60 (5 : ℤ) + -c60 (3 : ℤ) + -c60 (51 : ℤ) = -eta3.re by
        rw [eta_cos, Complex.ofReal_re]; norm_num; ring, -- shift s = 1 angle
      show 2 * π * (b : ℝ) / N = π * (2 * (b : ℝ) - ((1 : ℤ) : ℝ) * N) / N + π by
        push_cast; field_simp [(by positivity : (N : ℝ) ≠ 0)]; ring, Real.cos_add_pi] at hle
    linarith [eta_re_gt.left, four_cos_two_pi_div_seven_lt_five_halves, (neg_le_abs _).trans
        hle]

/-- **Lemma 4.2.5.** Let `N ≥ 1`, `gcd(a, N) = 1` and `β = η + ζ_N^a + ζ_N^{-a}` with
`η = ζ₁₂ + ζ₂₀ + ζ₂₀¹⁷`. Then `house β = 2 cos(2π/60)`, or `β` is Galois conjugate to `η` and
`house β = ‖η‖` (which is `η` itself, a positive real number), or `4 cos(2π/7) ≤ house β`.

The hypothesis `gcd(a, N) = 1` is implicit in the paper. In the second alternative the paper only
states `house β = η`; conjugacy to `η` is recorded as well because Theorem 4.2.10 needs it. -/
theorem house_eta3_add_classification {N : ℕ} (hN : 1 ≤ N) (a : ℤ) (haN : Int.gcd a N = 1) :
    let β := eta3 + zeta N ^ a + zeta N ^ (-a)
    house β = 2 * Real.cos (2 * π / 60) ∨ (IsGaloisConjugate β eta3 ∧ house β = ‖eta3‖) ∨
      4 * Real.cos (2 * π / 7) ≤ house β := by
  set A := Nat.gcd N 60; set M := N / A
  have hAN := Nat.gcd_dvd_left N 60; have hA60 := Nat.gcd_dvd_right N 60
  have hA_pos : 0 < A := Nat.gcd_pos_of_pos_left 60 hN
  have hAM : A * M = N := Nat.mul_div_cancel' hAN
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hAM; omega
  have haA : Int.gcd a A = 1 :=
    int_gcd_natCast_eq_one_iff.mpr fun p hp hpA hpa => int_gcd_natCast_eq_one_iff.mp haN p hp
        (hpA.trans hAN) hpa
  have hgcd_bN : ∀ b : ℤ, Int.gcd b A = 1 → Int.gcd b M = 1 → Int.gcd b N = 1 := fun b hA hM =>
    int_gcd_natCast_eq_one_iff.mpr fun p hp hpN hpb => (hp.dvd_mul.mp (hAM ▸ hpN)).elim
      (fun hpA => int_gcd_natCast_eq_one_iff.mp hA p hp hpA hpb)
          (fun hpM => int_gcd_natCast_eq_one_iff.mp hM p hp hpM hpb)
  have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hfrom_eta : ∀ (c s : ℤ), (c = 1 ∧ s = 0) ∨ (c = 29 ∧ s = 1) →
      ∀ b : ℤ, b ≡ c * a [ZMOD A] → Int.gcd b N = 1 → (2 * b - s * (N : ℤ)).natAbs * 30 ≤ 14 * N →
      4 * Real.cos (2 * π / 7) ≤ house (eta3 + zeta N ^ a + zeta N ^ (-a)) :=
    fun _ _ hcs _ hb_mod hbN hbd => four_cos_le_house_eta3_add_of_small hN haN hcs hb_mod hbN hbd
  let r : ℕ := (a % (A : ℤ)).toNat
  have hr_mod : (r : ℤ) = a % (A : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hr_lt : r < A := by have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < A); omega
  have hr_a : (r : ℤ) ≡ a [ZMOD A] := by rw [hr_mod]; exact Int.mod_modEq a (A : ℤ)
  have hr_cop : Nat.gcd r A = 1 := (Int.gcd_natCast_natCast r A).symm.trans
      (int_gcd_eq_one_of_modEq hr_a haA)
  by_cases hM_exc : M ∈ ({1, 2, 3, 4, 5, 6, 7, 10, 12} : Finset ℕ)
  · have hokA := List.all_eq_true.mp etaCaseOk_all A (List.mem_range.mpr (by
      have := Nat.le_of_dvd (by norm_num) hA60; omega))
    simp only [A, hA60, decide_true, Bool.not_true, Bool.false_or] at hokA
    have hok := List.all_eq_true.mp hokA M (by simpa using hM_exc)
    simp only [hAM, show Nat.gcd N 60 = A from rfl, bne_self_eq_false, Bool.false_or] at hok
    have hok_r := List.all_eq_true.mp hok r (List.mem_range.mpr hr_lt)
    simp only [hr_cop, bne_self_eq_false, Bool.false_or, etaCaseOk, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hok_r
    rcases hok_r with (⟨hM1, hspec⟩ | ⟨t, _, hbd, hcopM⟩) | ⟨t, _, hbd, hcopM⟩
    · have hAN_eq : A = N := by rw [hM1, mul_one] at hAM; exact hAM
      rw [show eta3 + zeta N ^ a + zeta N ^ (-a) =
          eta3 + zeta A ^ (r : ℤ) + zeta A ^ (-(r : ℤ)) by
        rw [add_assoc, ← hAN_eq, zeta_zpow_eq_of_modEq hr_a.symm, zeta_zpow_eq_of_modEq
            hr_a.symm.neg, ← add_assoc]]
      exact eta_special_cases hr_lt hspec
    · right; right; let b : ℤ := (r : ℤ) + ((t : ℤ) - 3) * (A : ℤ); have hb_mod : b ≡ a [ZMOD A] :=
        (Int.modEq_iff_dvd.mpr ⟨-((t : ℤ) - 3), by simp only [b]; ring⟩).trans hr_a
      exact hfrom_eta 1 0 (Or.inl ⟨rfl, rfl⟩) b (by simpa using hb_mod)
        (hgcd_bN b (int_gcd_eq_one_of_modEq hb_mod haA)
            (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcopM))
        (by rw [zero_mul, sub_zero, Int.natAbs_mul]; rw [hAM] at hbd; norm_num; omega)
    · right; right; let b : ℤ := (((29 * r) % A + t * A : ℕ) : ℤ)
      have hb_mod : b ≡ 29 * a [ZMOD A] :=
        ((Int.modEq_iff_dvd.mpr ⟨-(t : ℤ), by simp only [b]; push_cast; ring⟩ :
          b ≡ ((29 * r % A : ℕ) : ℤ) [ZMOD A]).trans
          (by exact_mod_cast Nat.mod_modEq (29 * r) A)).trans (hr_a.mul_left 29)
      have hbA : Int.gcd b A = 1 := int_gcd_eq_one_of_modEq hb_mod
          (int_gcd_natCast_eq_one_iff.mpr fun p hp hpA h29a =>
        ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h29a).elim
          (fun h29 => by
            have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.natCast_dvd_natCast.mp h29)
            subst this; exact absurd (hpA.trans hA60) (by decide))
                (int_gcd_natCast_eq_one_iff.mp haA p hp hpA))
      exact hfrom_eta 29 1 (Or.inr ⟨rfl, rfl⟩) b hb_mod
        (hgcd_bN b hbA ((Int.gcd_natCast_natCast _ M).trans hcopM)) (by rwa [one_mul, ← hAM])
  · right; right; have hjac := five_mul_jacobsthal_succ_le hM_pos hM_exc
    have hex_t : ∃ t : ℤ, Int.gcd ((r : ℤ) + t * (A : ℤ)) M = 1 := by
      obtain ⟨q, hq⟩ := Int.ModEq.dvd hr_a; refine ⟨q, ?_⟩
      rw [show (r : ℤ) + q * (A : ℤ) = a by linarith]; exact int_gcd_natCast_eq_one_iff.mpr fun p
          hp hpM hpa =>
        int_gcd_natCast_eq_one_iff.mp haN p hp (hAM ▸ dvd_mul_of_dvd_right hpM A) hpa
    obtain ⟨t, ht_dist, ht_copM⟩ :=
      exists_ap_coprime_centered hM_pos (r : ℤ) (A : ℤ) hex_t (-(r : ℝ) / (A : ℝ))
    let b : ℤ := (r : ℤ) + t * (A : ℤ)
    have hb_mod : b ≡ a [ZMOD A] := (Int.modEq_iff_dvd.mpr ⟨-t, by simp only [b]; ring⟩).trans hr_a
    have hbd : (2 * b - 0 * (N : ℤ)).natAbs * 30 ≤ 14 * N := by
      have h1 : |(b : ℝ)| ≤ (A : ℝ) * (Nat.jacobsthal M : ℝ) / 2 := by
        rw [show (b : ℝ) = (A : ℝ) * ((t : ℝ) + (r : ℝ) / (A : ℝ)) by
          simp only [b]; push_cast; field_simp [(by positivity : (A : ℝ) ≠ 0)]; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ))]
        nlinarith [show |(t : ℝ) + (r : ℝ) / (A : ℝ)| ≤ (Nat.jacobsthal M : ℝ) / 2 by
          convert ht_dist using 2; ring]
      have hjacR : (5 : ℝ) * ((Nat.jacobsthal M : ℝ) + 1) ≤ 2 * (M : ℝ) := by exact_mod_cast hjac
      have hAMR : (A : ℝ) * (M : ℝ) = (N : ℝ) := by exact_mod_cast hAM
      exact_mod_cast (show (((2 * b - 0 * (N : ℤ)).natAbs : ℕ) : ℝ) * 30 ≤ 14 * (N : ℝ) by
        rw [zero_mul, sub_zero, hnatAbs_cast]; push_cast; rw [abs_mul, abs_of_pos two_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) A])
    exact hfrom_eta 1 0 (Or.inl ⟨rfl, rfl⟩) b (by simpa using hb_mod)
      (hgcd_bN b (int_gcd_eq_one_of_modEq hb_mod haA) ht_copM) hbd

end Papers.arxiv_1004_0665
