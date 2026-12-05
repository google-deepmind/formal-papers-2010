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

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLApprox
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Minimal Polynomial Recovery by LLL Lattice Reduction

Formalization of Section 3 (`Minimal Polynomial by Approximation`) of *Exact Bivariate Polynomial
Factorization in Q by Approximation of Roots* (`arXiv:1008.3596v1`): polynomial Euclidean length
`polyL2Norm` and
height `polyHeight`, KLL precision threshold `kllThreshold` and minimal bit-precision
`kllPrecision`, binary-point rounding `kllRoundRe`/`kllRoundIm`, lattice basis matrix
`kllLatticeMatrix`/`kllRoundedMatrix`, exact-bound LLL short-vector existence for all `1 ≤ n₀ ≤ d`,
sharp KLL Sylvester–Hadamard soundness under the exact paper threshold `2^s > kllThreshold d H`,
degree minimality, exact primitive minimal polynomial recovery, and unified arbitrary-`α` recovery
via the reciprocal transformation. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1008_3596

open Polynomial

private lemma sum_poly_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-! ## Polynomial Euclidean Length and Height -/

section PolynomialNorms

/-- The Euclidean length `|p| = (∑_{i=0}^{deg p} p_i^2)^{1/2}` of a real univariate polynomial. -/
noncomputable def polyL2Norm (p : ℝ[X]) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i) ^ 2)

theorem polyL2Norm_def (p : ℝ[X]) :
    polyL2Norm p = Real.sqrt (∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i) ^ 2) := by
  rw [polyL2Norm]

/-- The height `|p|_∞ = max_{0 ≤ i ≤ deg p} |p_i|` of a real univariate polynomial. -/
noncomputable def polyHeight (p : ℝ[X]) : ℝ :=
  (Finset.range (p.natDegree + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun i ↦ |p.coeff i|

theorem polyHeight_def (p : ℝ[X]) :
    polyHeight p = (Finset.range (p.natDegree + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun i ↦ |p.coeff i| := by rw [polyHeight]

theorem polyL2Norm_nonneg (p : ℝ[X]) : 0 ≤ polyL2Norm p := by
  rw [polyL2Norm_def]; exact Real.sqrt_nonneg _

theorem polyHeight_nonneg (p : ℝ[X]) : 0 ≤ polyHeight p := by
  rw [polyHeight_def]
  exact (abs_nonneg (p.coeff 0)).trans
    (Finset.le_sup' (fun i ↦ |p.coeff i|) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

theorem abs_coeff_le_polyHeight (p : ℝ[X]) (i : ℕ) : |p.coeff i| ≤ polyHeight p := by
  by_cases hi : i ≤ p.natDegree
  · rw [polyHeight_def]
    exact Finset.le_sup' (fun j ↦ |p.coeff j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), abs_zero]
    exact polyHeight_nonneg p

theorem abs_coeff_le_polyL2Norm (p : ℝ[X]) (i : ℕ) : |p.coeff i| ≤ polyL2Norm p := by
  by_cases hi : i ≤ p.natDegree
  · rw [polyL2Norm_def, ← Real.sqrt_sq (abs_nonneg (p.coeff i))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), abs_zero]
    exact polyL2Norm_nonneg p

theorem polyL2Norm_le_sqrt_mul_polyHeight (p : ℝ[X]) :
    polyL2Norm p ≤ Real.sqrt (p.natDegree + 1) * polyHeight p := by
  rw [polyL2Norm_def, ← Real.sqrt_sq (polyHeight_nonneg p), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i ^ 2
      ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), polyHeight p ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeff_le_polyHeight p i) 2
    _ = (p.natDegree + 1 : ℝ) * polyHeight p ^ 2 := by simp

private lemma polyHeight_reverse_map_le (m : ℤ[X]) :
    polyHeight (m.reverse.map (Int.castRingHom ℝ)) ≤ polyHeight (m.map (Int.castRingHom ℝ)) := by
  rw [polyHeight_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse]
  simpa [Polynomial.coeff_map] using
    abs_coeff_le_polyHeight (m.map (Int.castRingHom ℝ)) (Polynomial.revAt m.natDegree k)

end PolynomialNorms

/-! ## KLL Precision Threshold, Rounding, and Lattice Basis Matrix -/

section KLLLattice

/-- The KLL precision threshold `2^(d² / 2) * (d + 1)^((3d + 4) / 2) * H^(2d)`. -/
noncomputable def kllThreshold (d : ℕ) (H : ℝ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) * (d + 1 : ℝ) ^ ((3 * (d : ℝ) + 4) / 2) * H ^ (2 * d)

theorem kllThreshold_def (d : ℕ) (H : ℝ) :
    kllThreshold d H =
      (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) * (d + 1 : ℝ) ^ ((3 * (d : ℝ) + 4) / 2) * H ^ (2 * d) := by
  rw [kllThreshold]

theorem kllThreshold_pos {d : ℕ} {H : ℝ} (hH : 0 < H) : 0 < kllThreshold d H := by
  rw [kllThreshold_def]; positivity

theorem one_le_kllThreshold (d : ℕ) {H : ℝ} (hH : 1 ≤ H) : 1 ≤ kllThreshold d H := by
  rw [kllThreshold_def]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)))
    (one_le_pow₀ hH)

theorem sixteen_le_kllThreshold {d : ℕ} {H : ℝ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    16 ≤ kllThreshold d H := by
  rw [kllThreshold_def]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hd1 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ (d + 1 : ℝ) ^ ((3 * (d : ℝ) + 4) / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity))
  have hHpow : (1 : ℝ) ≤ H ^ (2 * d) := one_le_pow₀ hH
  calc (16 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (7 / 2 : ℝ) * 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
    _ ≤ _ := by gcongr

private lemma exists_kllPrecision (d : ℕ) (H : ℝ) :
    ∃ s : ℕ, 1 ≤ s ∧ kllThreshold d H < (2 : ℝ) ^ s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (kllThreshold d H)
  refine ⟨max 1 n, le_max_left _ _, hn.trans_le ?_⟩
  exact_mod_cast (le_max_right 1 n).trans (Nat.lt_two_pow_self (n := max 1 n)).le

/-- The smallest positive integer `s` such that `2^s > kllThreshold d H`. -/
noncomputable def kllPrecision (d : ℕ) (H : ℝ) : ℕ := Nat.find (exists_kllPrecision d H)

theorem kllPrecision_pos (d : ℕ) (H : ℝ) : 1 ≤ kllPrecision d H :=
  (Nat.find_spec (exists_kllPrecision d H)).1

theorem kllThreshold_lt_two_pow_kllPrecision (d : ℕ) (H : ℝ) :
    kllThreshold d H < (2 : ℝ) ^ kllPrecision d H := (Nat.find_spec (exists_kllPrecision d H)).2

theorem two_pow_kllPrecision_pred_le {d : ℕ} {H : ℝ} (hH : 1 ≤ H) :
    (2 : ℝ) ^ (kllPrecision d H - 1) ≤ kllThreshold d H := by
  have hs1 := kllPrecision_pos d H
  by_cases h1 : kllPrecision d H = 1
  · rw [h1]; simpa using one_le_kllThreshold d hH
  · have hmin := Nat.find_min (exists_kllPrecision d H) (show kllPrecision d H - 1 <
      kllPrecision d H by omega)
    push Not at hmin; exact hmin (by omega)

/-- The KLL reduced-vector Euclidean norm bound `2^(d / 2) * (d + 1) * H`. -/
noncomputable def kllNormBound (d : ℕ) (H : ℝ) : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (d + 1 : ℝ) * H

theorem kllNormBound_def (d : ℕ) (H : ℝ) :
    kllNormBound d H = (2 : ℝ) ^ ((d : ℝ) / 2) * (d + 1 : ℝ) * H := by rw [kllNormBound]

theorem kllNormBound_pos {d : ℕ} {H : ℝ} (hH : 0 < H) : 0 < kllNormBound d H := by
  rw [kllNormBound_def]; positivity

theorem one_le_kllNormBound (d : ℕ) {H : ℝ} (hH : 1 ≤ H) : 1 ≤ kllNormBound d H := by
  rw [kllNormBound_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by positivity))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])) hH

/-- Nearest-integer rounding of `2^s * Re(αBar^i)` for the KLL lattice basis. -/
noncomputable def kllRoundRe (s : ℕ) (αBar : ℂ) (i : ℕ) : ℤ := round ((2 : ℝ) ^ s * (αBar ^ i).re)

theorem kllRoundRe_def (s : ℕ) (αBar : ℂ) (i : ℕ) :
    kllRoundRe s αBar i = round ((2 : ℝ) ^ s * (αBar ^ i).re) := by rw [kllRoundRe]

/-- Nearest-integer rounding of `2^s * Im(αBar^i)` for the KLL lattice basis. -/
noncomputable def kllRoundIm (s : ℕ) (αBar : ℂ) (i : ℕ) : ℤ := round ((2 : ℝ) ^ s * (αBar ^ i).im)

theorem kllRoundIm_def (s : ℕ) (αBar : ℂ) (i : ℕ) :
    kllRoundIm s αBar i = round ((2 : ℝ) ^ s * (αBar ^ i).im) := by rw [kllRoundIm]

@[simp, grind =]
theorem kllRoundRe_zero (s : ℕ) (αBar : ℂ) : kllRoundRe s αBar 0 = (2 : ℤ) ^ s := by
  rw [kllRoundRe_def, pow_zero, Complex.one_re, mul_one,
    show ((2 : ℝ) ^ s) = (((2 : ℤ) ^ s : ℤ) : ℝ) by push_cast; rfl, round_intCast]

@[simp, grind =]
theorem kllRoundIm_zero (s : ℕ) (αBar : ℂ) : kllRoundIm s αBar 0 = 0 := by
  rw [kllRoundIm_def, pow_zero, Complex.one_im, mul_zero, round_zero]

/-- Rounding `2^s * Re(αBar^i)` and `2^s * Im(αBar^i)` to nearest integers achieves Euclidean error
at most `2^(-1/2)`, matching Algorithm 1's `|αBar_i - αBar^i| ≤ 2^(-s - 1/2)`. -/
theorem kllRoundPow_err_le (s : ℕ) (αBar : ℂ) (i : ℕ) :
    ‖((kllRoundRe s αBar i : ℂ) + (kllRoundIm s αBar i : ℂ) * Complex.I) -
      Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let z : ℂ := ((kllRoundRe s αBar i : ℂ) + (kllRoundIm s αBar i : ℂ) * Complex.I) -
    Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i
  have hre : z.re ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs, show z.re = (kllRoundRe s αBar i : ℝ) - (2 : ℝ) ^ s * (αBar ^ i).re by
      simp [z, Complex.ofReal_re, Complex.ofReal_im, -Complex.ofReal_pow], abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
  have him : z.im ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs, show z.im = (kllRoundIm s αBar i : ℝ) - (2 : ℝ) ^ s * (αBar ^ i).im by
      simp [z, Complex.ofReal_re, Complex.ofReal_im, -Complex.ofReal_pow], abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
  have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine (sq_le_sq₀ (norm_nonneg z) (Real.rpow_nonneg (by norm_num) _)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hpow]; linarith

/-- The `(n + 3) × (n + 1)` integer KLL lattice basis matrix (Eq. (6), transposed
into column-basis form) whose `i`-th column is `(e_i, reInt i, imInt i)`. -/
def kllLatticeMatrix (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 3)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r i ↦
    if r.1 < n + 1 then (if r.1 = i.1 then 1 else 0)
    else if r.1 = n + 1 then reInt i else imInt i

theorem kllLatticeMatrix_def (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) :
    kllLatticeMatrix n reInt imInt = Matrix.of fun r i ↦
      if r.1 < n + 1 then (if r.1 = i.1 then 1 else 0)
      else if r.1 = n + 1 then reInt i else imInt i := by rw [kllLatticeMatrix]

/-- The KLL integer lattice matrix built from binary-rounded powers of `αBar` at precision `s`. -/
noncomputable def kllRoundedMatrix (n s : ℕ) (αBar : ℂ) : Matrix (Fin (n + 3)) (Fin (n + 1)) ℤ :=
  kllLatticeMatrix n (fun i ↦ kllRoundRe s αBar i.1) (fun i ↦ kllRoundIm s αBar i.1)

theorem kllRoundedMatrix_def (n s : ℕ) (αBar : ℂ) :
    kllRoundedMatrix n s αBar =
      kllLatticeMatrix n (fun i ↦ kllRoundRe s αBar i.1) (fun i ↦ kllRoundIm s αBar i.1) := by
  rw [kllRoundedMatrix]

@[simp, grind =]
theorem kllLatticeMatrix_apply_lt (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) (k i : Fin (n + 1)) :
    kllLatticeMatrix n reInt imInt ⟨k.1, by omega⟩ i = if k = i then 1 else 0 := by
  rw [kllLatticeMatrix_def, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd k.2 h)]
  simp [Fin.ext_iff]

@[simp, grind =]
theorem kllLatticeMatrix_apply_re (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    kllLatticeMatrix n reInt imInt ⟨n + 1, by omega⟩ i = reInt i := by simp [kllLatticeMatrix_def]

@[simp, grind =]
theorem kllLatticeMatrix_apply_im (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    kllLatticeMatrix n reInt imInt ⟨n + 2, by omega⟩ i = imInt i := by simp [kllLatticeMatrix_def]

private lemma sum_colVec_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (c : Fin n →
    ℝ) (r : Fin m) :
    (∑ i : Fin n, c i • B.colVec i) r = ∑ i : Fin n, c i * (B r i : ℝ) := by
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Matrix.colVec_apply]

private lemma kllLatticeVec_norm_sq {n : ℕ} (reInt imInt : Fin (n + 1) → ℤ) (c : Fin (n + 1) → ℝ) :
    ‖∑ i : Fin (n + 1), c i • (kllLatticeMatrix n reInt imInt).colVec i‖ ^ 2 =
      (∑ i : Fin (n + 1), c i ^ 2) +
        ((∑ i : Fin (n + 1), c i * (reInt i : ℝ)) ^ 2 +
          (∑ i : Fin (n + 1), c i * (imInt i : ℝ)) ^ 2) := by
  let B := kllLatticeMatrix n reInt imInt
  let w : EuclideanSpace ℝ (Fin (n + 3)) := ∑ i : Fin (n + 1), c i • B.colVec i
  change ‖w‖ ^ 2 = _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hhead : ∑ i : Fin (n + 1), ‖w i.castSucc.castSucc‖ ^ 2 = ∑ i : Fin (n + 1), c i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w i.castSucc.castSucc = c i := by
      change (∑ j : Fin (n + 1), c j • B.colVec j) ⟨i.1, by omega⟩ = c i
      rw [sum_colVec_apply]; simp only [B, kllLatticeMatrix_apply_lt]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [hwi, Real.norm_eq_abs, sq_abs]
  have hre : w (Fin.last (n + 1)).castSucc = ∑ i : Fin (n + 1), c i * (reInt i : ℝ) := by
    change (∑ j : Fin (n + 1), c j • B.colVec j) ⟨n + 1, by omega⟩ =
      _; rw [sum_colVec_apply]; simp [B]
  have him : w (Fin.last (n + 2)) = ∑ i : Fin (n + 1), c i * (imInt i : ℝ) := by
    change (∑ j : Fin (n + 1), c j • B.colVec j) ⟨n + 2, by omega⟩ =
      _; rw [sum_colVec_apply]; simp [B]
  rw [hhead, hre, him, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

/-- The columns of `kllLatticeMatrix n reInt imInt` are linearly independent over `ℝ`. -/
theorem linearIndependent_colVec_kllLatticeMatrix (n : ℕ) (reInt imInt : Fin (n + 1) → ℤ) :
    LinearIndependent ℝ (kllLatticeMatrix n reInt imInt).colVec := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hsq : ‖∑ i : Fin (n + 1), c i • (kllLatticeMatrix n reInt imInt).colVec i‖ ^ 2 = 0 := by
    rw [hc, norm_zero, zero_pow two_ne_zero]
  rw [kllLatticeVec_norm_sq] at hsq
  have hle := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ c i ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h0 : c k ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (∑ i, c i * (reInt i : ℝ)), sq_nonneg (∑ i, c i * (imInt i : ℝ))]
  exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))

end KLLLattice

/-! ## Existence of a Short LLL-Reduced Vector at the True Degree -/

section ShortVectorExistence

private lemma norm_pow_sub_pow_le_of_le {α αBar : ℂ} {r : ℝ}
    (hr1 : 1 ≤ r) (hα : ‖α‖ ≤ r) (hαBar : ‖αBar‖ ≤ 1) (k : ℕ) :
    ‖αBar ^ k - α ^ k‖ ≤ (k : ℝ) * r ^ k * ‖α - αBar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrk : 1 ≤ r ^ (k + 1) := one_le_pow₀ hr1
    calc ‖αBar ^ (k + 1) - α ^ (k + 1)‖
        = ‖(αBar - α) * αBar ^ k + α * (αBar ^ k - α ^ k)‖ := by ring_nf
      _ ≤ ‖α - αBar‖ * ‖αBar‖ ^ k + ‖α‖ * ‖αBar ^ k - α ^ k‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_pow, norm_sub_rev])
      _ ≤ ‖α - αBar‖ * r ^ (k + 1) + r * ((k : ℝ) * r ^ k * ‖α - αBar‖) := by
          have : ‖αBar‖ ^ k ≤ r ^ (k + 1) := (pow_le_one₀ (norm_nonneg _) hαBar).trans hrk
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) * ‖α - αBar‖ := by rw [pow_succ]; push_cast; ring

private lemma one_add_inv_128_pow_le_two {d : ℕ} (hd : 1 ≤ d) :
    (1 + 1 / (128 * (d : ℝ))) ^ d ≤ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 + 1 / (128 * (d : ℝ))) ^ d ≤ Real.exp (1 / 128 : ℝ) := by
    calc (1 + 1 / (128 * (d : ℝ))) ^ d
        ≤ Real.exp (1 / (128 * (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (1 / (128 * (d : ℝ)))]) d
      _ = Real.exp (1 / 128 : ℝ) := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hd_pos.ne']
  have h3 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans
    (le_of_lt ((sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp h3)))

private lemma entry_err_le_one_of_pow_diff {α αBar : ℂ} {reInt imInt : ℤ} {k s : ℕ}
    (hpow : (2 : ℝ) ^ s * ‖αBar ^ k - α ^ k‖ ≤ 1 / 4)
    (hround : ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) -
      Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k‖ ≤ 1 := by
  have hα_diff :
      ‖Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k‖ ≤ 1 / 4 := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact hpow
  have hrpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / 4 ≤ 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← one_div]
    have h2 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith [(sq_le_sq₀ (by norm_num) (by positivity)).mp hsq]
    linarith
  have htri : ((reInt : ℂ) + (imInt : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k =
      (((reInt : ℂ) + (imInt : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k) +
      (Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k) := by ring
  rw [htri]; exact (norm_add_le _ _).trans ((add_le_add hround hα_diff).trans hrpow)

private lemma entry_err_le_one_of_unit {α αBar : ℂ} {reInt imInt : ℤ} {d k s : ℕ}
    (hkd : k ≤ d) (hα : ‖α‖ ≤ 1) (hαBar : ‖αBar‖ ≤ 1)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (4 * (d : ℝ)))
    (hround : ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) -
      Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k‖ ≤ 1 := by
  refine entry_err_le_one_of_pow_diff ?_ hround
  have hk_le : (k : ℝ) * ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / 4 := by
    by_cases hd0 : d = 0
    · subst hd0; rw [Nat.eq_zero_of_le_zero hkd]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      exact (mul_le_mul (Nat.cast_le.mpr hkd) hα_approx (norm_nonneg _) hd_pos.le).trans_eq
        (by field_simp [hd_pos.ne'])
  calc (2 : ℝ) ^ s * ‖αBar ^ k - α ^ k‖
      ≤ (2 : ℝ) ^ s * ((k : ℝ) * 1 ^ k * ‖α - αBar‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le_of_le le_rfl hα hαBar k) (by positivity)
    _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ (-(s : ℝ)) / 4) := by
        simpa using mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)
    _ = 1 / 4 := by
        rw [mul_div_assoc', ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num),
          add_neg_cancel, Real.rpow_zero]

private lemma norm_le_one_add_inv_128 {α αBar : ℂ} {d s : ℕ}
    (hd : 1 ≤ d) (hαBar : ‖αBar‖ ≤ 1) (h16 : (16 : ℝ) ≤ (2 : ℝ) ^ s)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ))) :
    ‖α‖ ≤ 1 + 1 / (128 * (d : ℝ)) := by
  have hinv : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]; exact inv_anti₀ (by norm_num) h16
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : ‖α - αBar‖ ≤ 1 / (128 * (d : ℝ)) :=
    hα_approx.trans ((div_le_div_of_nonneg_right hinv (by positivity)).trans_eq (by ring))
  calc ‖α‖ = ‖αBar + (α - αBar)‖ := by ring_nf
    _ ≤ ‖αBar‖ + ‖α - αBar‖ := norm_add_le _ _
    _ ≤ 1 + 1 / (128 * (d : ℝ)) := add_le_add hαBar hdiff

private lemma entry_err_le_one_of_near_unit {α αBar : ℂ} {reInt imInt : ℤ} {d k s : ℕ}
    (hd : 1 ≤ d) (hkd : k ≤ d) (hαBar : ‖αBar‖ ≤ 1) (h16 : (16 : ℝ) ≤ (2 : ℝ) ^ s)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ)))
    (hround : ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) -
      Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ k‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    ‖((reInt : ℂ) + (imInt : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * α ^ k‖ ≤ 1 := by
  refine entry_err_le_one_of_pow_diff ?_ hround
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := 1 + 1 / (128 * (d : ℝ))
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [show (0 : ℝ) ≤ 1 / (128 * (d : ℝ)) by positivity]
  have hrk : r ^ k ≤ 2 := (pow_le_pow_right₀ hr1 hkd).trans (one_add_inv_128_pow_le_two hd)
  have hpow_le : (k : ℝ) * r ^ k * ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / 4 := by
    calc (k : ℝ) * r ^ k * ‖α - αBar‖ ≤ (d : ℝ) * 2 * ((2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ))) := by
          gcongr
      _ = (2 : ℝ) ^ (-(s : ℝ)) / 4 := by field_simp [hd_pos.ne']; ring
  calc (2 : ℝ) ^ s * ‖αBar ^ k - α ^ k‖
      ≤ (2 : ℝ) ^ s * ((k : ℝ) * r ^ k * ‖α - αBar‖) := mul_le_mul_of_nonneg_left
        (norm_pow_sub_pow_le_of_le hr1 (norm_le_one_add_inv_128 hd hαBar h16 hα_approx) hαBar k)
        (by positivity)
    _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ (-(s : ℝ)) / 4) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 1 / 4 := by
        rw [mul_div_assoc', ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num),
          add_neg_cancel, Real.rpow_zero]

private lemma kll_exists_short_reduced_vector_of_err
    {d n₀ s : ℕ} {H : ℝ} {α : ℂ} {reInt imInt : Fin (n₀ + 1) → ℤ} {m : ℤ[X]}
    (hm : m ≠ 0) (hm_deg : m.natDegree = n₀) (hn₀d : n₀ ≤ d) (hα_root : m.aeval α = 0)
    (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H)
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (herr : ∀ i : Fin (n₀ + 1), i ≠ 0 →
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1‖ ≤ 1) :
    ∃ U : GL (Fin (n₀ + 1)) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        ((kllLatticeMatrix n₀ reInt imInt) *
          (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec ∧
      ‖((kllLatticeMatrix n₀ reInt imInt) *
        (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H := by
  let B := kllLatticeMatrix n₀ reInt imInt
  obtain ⟨U, hred, hfirst⟩ := Matrix.exists_gl_isLovaszReduced_first_norm_le B
    (linearIndependent_colVec_kllLatticeMatrix n₀ reInt imInt)
    (Nat.succ_pos n₀) (δ := 3 / 4) (by norm_num) (by norm_num)
  have hH_nn : 0 ≤ H := (polyHeight_nonneg _).trans hm_height
  have hm_c : ∀ k : ℕ, |(m.coeff k : ℝ)| ≤ H := fun k ↦ by
    simpa [Polynomial.coeff_map] using
      (abs_coeff_le_polyHeight (m.map (Int.castRingHom ℝ)) k).trans hm_height
  have hw : ‖∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) • B.colVec i‖ ≤ (n₀ + 1 : ℝ) * H := by
    have hroot : ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℂ) * α ^ i.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (m.coeff k : ℂ) * α ^ k), ← hm_deg]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hα_root
    let wRe : ℝ := ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) * (reInt i : ℝ)
    let wIm : ℝ := ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) * (imInt i : ℝ)
    have hw_tail : ‖(wRe : ℂ) + (wIm : ℂ) * Complex.I‖ ≤ (n₀ : ℝ) * H := by
      have hall : (wRe : ℂ) + (wIm : ℂ) * Complex.I =
          ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℂ) *
            (((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
              Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1) := by
        have hz : Complex.ofReal ((2 : ℝ) ^ s) * ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℂ) * α ^ i.1 =
            0 := by rw [hroot, mul_zero]
        rw [← sub_zero ((wRe : ℂ) + (wIm : ℂ) * Complex.I), ← hz]
        simp only [wRe, wIm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h0term : (((reInt 0 : ℂ) + (imInt 0 : ℂ) * Complex.I) -
          Complex.ofReal ((2 : ℝ) ^ s) * α ^ (0 : Fin (n₀ + 1)).1) = 0 := by simp [hre0, him0]
      rw [hall, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n₀ + 1))),
        h0term, mul_zero, zero_add]
      calc ‖∑ i ∈ Finset.univ.erase (0 : Fin (n₀ + 1)), _‖
          ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (n₀ + 1)), H := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i hi ↦ by
              rw [norm_mul, Complex.norm_intCast]
              exact (mul_le_mul (by exact_mod_cast hm_c i.1) (herr i (Finset.mem_erase.mp hi).1)
                (norm_nonneg _) hH_nn).trans_eq (mul_one H))
        _ = (n₀ : ℝ) * H := by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n₀ + 1)))]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [kllLatticeVec_norm_sq]
    have hhead : ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) ^ 2 ≤ (n₀ + 1 : ℝ) * H ^ 2 := by
      calc ∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) ^ 2 ≤ ∑ _i : Fin (n₀ + 1), H ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_c i.1) 2
        _ = (n₀ + 1 : ℝ) * H ^ 2 := by simp
    have htail : wRe ^ 2 + wIm ^ 2 ≤ ((n₀ : ℝ) * H) ^ 2 := by
      rw [show wRe ^ 2 + wIm ^ 2 = ‖(wRe : ℂ) + (wIm : ℂ) * Complex.I‖ ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
      exact pow_le_pow_left₀ (norm_nonneg _) hw_tail 2
    change (∑ i : Fin (n₀ + 1), (m.coeff i.1 : ℝ) ^ 2) + (wRe ^ 2 + wIm ^ 2) ≤ _
    nlinarith [sq_nonneg H, Nat.cast_nonneg (α := ℝ) n₀]
  have hz_ne : (fun i : Fin (n₀ + 1) ↦ m.coeff i.1) ≠ 0 := fun hz0 ↦ hm <| by
    have hc : m.coeff n₀ = 0 := congrFun hz0 ⟨n₀, Nat.lt_succ_self n₀⟩
    rwa [← hm_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at hc
  have hbound := hfirst (fun i ↦ m.coeff i.1) hz_ne
  rw [ZLattice.lovaszApproxBase_three_fourths] at hbound
  have hndR : (n₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hn₀d
  have h2pow : (2 : ℝ) ^ ((((n₀ + 1) - 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); simp only [Nat.add_sub_cancel]; linarith
  refine ⟨U, hred, hbound.trans ?_⟩
  calc (2 : ℝ) ^ ((((n₀ + 1) - 1 : ℕ) : ℝ) / 2) *
          ‖∑ j : Fin (n₀ + 1), (m.coeff j.1 : ℝ) • B.colVec j‖
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * ((n₀ + 1 : ℝ) * H) :=
        mul_le_mul h2pow hw (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * ((d + 1 : ℝ) * H) := by gcongr
    _ = kllNormBound d H := by rw [kllNormBound_def]; ring

/-- **Existence of a short LLL-reduced basis vector at `n = deg α` (exact KLL bound)**:
for every `1 ≤ n₀ ≤ d`, LLL reduction at `δ = 3/4` on `kllLatticeMatrix n₀ reInt imInt` produces a
unimodular `U ∈ GL_{n₀+1}(ℤ)` whose reduced basis has first vector of norm `≤ kllNormBound d H`. -/
theorem kll_exists_short_reduced_vector
    {d n₀ s : ℕ} {H : ℝ} {α αBar : ℂ} {reInt imInt : Fin (n₀ + 1) → ℤ} {m : ℤ[X]}
    (hm : m ≠ 0) (hm_deg : m.natDegree = n₀) (_hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d)
    (hα_root : m.aeval α = 0) (hα_norm : ‖α‖ ≤ 1)
    (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H) (hαBar_norm : ‖αBar‖ ≤ 1)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (4 * (d : ℝ)))
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (hround : ∀ i : Fin (n₀ + 1),
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i.1‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ U : GL (Fin (n₀ + 1)) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        ((kllLatticeMatrix n₀ reInt imInt) *
          (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec ∧
      ‖((kllLatticeMatrix n₀ reInt imInt) *
        (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H :=
  kll_exists_short_reduced_vector_of_err hm hm_deg hn₀d hα_root hm_height hre0 him0
    (fun i _ ↦ entry_err_le_one_of_unit (by omega) hα_norm hαBar_norm hα_approx (hround i))

end ShortVectorExistence

/-! ## Sharp KLL Sylvester–Hadamard Soundness and Minimal Polynomial Recovery -/

section SoundnessAndRecovery

private lemma coeff_sum_monomial_fin {R : Type*} [Semiring R] {n : ℕ}
    (z : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), Polynomial.monomial j.1 (z j)).coeff i.1 = z i := by
  rw [sum_poly_coeff, Finset.sum_eq_single i (fun j _ hji ↦ by
    simp [Polynomial.coeff_monomial, show j.1 ≠ i.1 from fun h ↦ hji (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

private lemma sum_monomial_fin_ne_zero {n : ℕ} {z : Fin (n + 1) → ℤ} (hz : z ≠ 0) :
    (∑ i : Fin (n + 1), Polynomial.monomial i.1 (z i)) ≠ 0 := fun hv0 ↦ hz <| funext fun i ↦ by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff i.1) hv0
  rwa [coeff_sum_monomial_fin, Polynomial.coeff_zero] at hc

private lemma sum_monomial_fin_natDegree_le {n : ℕ} (z : Fin (n + 1) → ℤ) :
    (∑ i : Fin (n + 1), Polynomial.monomial i.1 (z i)).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le n,
    fun i _ ↦ (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.2)⟩

private lemma det_updateRow_add_finset {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (i₀ : Fin N) (s : Finset (Fin N)) (hs : i₀ ∉ s) (w : Fin N → ℂ) :
    (M.updateRow i₀ (fun j ↦ M i₀ j + ∑ r ∈ s, w r * M r j)).det = M.det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
  | @insert a s ha ih =>
    have hi₀a : i₀ ≠ a := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
    let M' := M.updateRow i₀ (fun j ↦ M i₀ j + ∑ r ∈ s, w r * M r j)
    have hstep : M.updateRow i₀ (fun j ↦ M i₀ j + ∑ r ∈ insert a s, w r * M r j) =
        M'.updateRow i₀ (M' i₀ + w a • M' a) := by
      ext i j; by_cases hi : i = i₀
      · subst hi; simp only [M', Matrix.updateRow_self, Finset.sum_insert ha,
          Matrix.updateRow_ne hi₀a.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp [M', Matrix.updateRow_ne hi]
    rw [hstep, Matrix.det_updateRow_add_smul_self M' hi₀a (w a),
      ih (fun h ↦ hs (Finset.mem_insert_of_mem h))]

private lemma sylvester_col_eq (f g : ℂ[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (j : Fin (m + n)) (i : Fin (m + n)) :
    f.sylvester g m n i j =
      if j.1 < m then (Polynomial.X ^ j.1 * g).coeff i.1
      else (Polynomial.X ^ (j.1 - m) * f).coeff i.1 := by
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc,
      Fin.val_castAdd, j₁.2, ↓reduceIte, Polynomial.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega |
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
      Fin.val_natAdd, show ¬(m + j₁.1 < m) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Polynomial.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega |
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma eval_eq_sum_fin {N : ℕ} (p : ℂ[X]) (hp : p.natDegree < N) (α : ℂ) :
    p.eval α = ∑ r : Fin N, α ^ r.1 * p.coeff r.1 := by
  rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun r ↦ α ^ r * p.coeff r),
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp)) fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sqrt_sum_X_pow_mul_coeff_le_polyL2Norm {N : ℕ} (p : ℤ[X]) (k : ℕ)
    (hpk : k + p.natDegree < N) :
    Real.sqrt (∑ r : Fin N, ‖(Polynomial.X ^ k * p.map (Int.castRingHom ℂ)).coeff r.1‖ ^ 2) ≤
      polyL2Norm (p.map (Int.castRingHom ℝ)) := by
  rw [polyL2Norm_def]; apply Real.sqrt_le_sqrt
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) p]
  let f : ℕ → ℝ := fun r ↦ ‖(Polynomial.X ^ k * p.map (Int.castRingHom ℂ)).coeff r‖ ^ 2
  change ∑ r : Fin N, f r.1 ≤ _; rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.Ico k (k + p.natDegree + 1) ⊆ Finset.range N := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub fun r _ hr ↦ by
    simp only [Finset.mem_Ico, not_and, not_lt] at hr; dsimp [f]; rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hkr
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hr hkr; omega)]
      simp
    · simp]
  refine le_of_eq (Finset.sum_bij (fun r _ ↦ r - k) (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; exact ⟨k +
      i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr; dsimp [f]
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hr.1 h),
        Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, eq_intCast,
        Complex.norm_intCast, sq_abs]))

private lemma sylvester_minor_hadamard_le {v m : ℤ[X]} {N : ℕ}
    (hN1 : N + 1 = v.natDegree + m.natDegree) (hm_deg : 1 ≤ m.natDegree)
    (j : Fin (N + 1)) (hj : v.natDegree ≤ j.1) :
    let vC := v.map (Int.castRingHom ℂ); let mC := m.map (Int.castRingHom ℂ)
    let e : Fin (N + 1) ≃ Fin (v.natDegree + m.natDegree) := finCongr hN1
    let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      (vC.sylvester mC v.natDegree m.natDegree).submatrix e e
    ‖(A.submatrix Fin.succ j.succAbove).det‖ ≤
      polyL2Norm (m.map (Int.castRingHom ℝ)) ^ v.natDegree *
        polyL2Norm (v.map (Int.castRingHom ℝ)) ^ (m.natDegree - 1) := by
  intro vC mC e A
  let nv := v.natDegree; let n₀ := m.natDegree
  let Lm := polyL2Norm (m.map (Int.castRingHom ℝ)); let Lv := polyL2Norm (v.map (Int.castRingHom ℝ))
  let M : Matrix (Fin N) (Fin N) ℂ := A.submatrix Fin.succ j.succAbove
  have hmC_deg : mC.natDegree = n₀ :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) m
  have hvC_deg : vC.natDegree = nv :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) v
  have hcol_le : ∀ c : Fin N,
      ‖WithLp.toLp 2 (M.transpose c)‖ ≤ if (j.succAbove c).1 < nv then Lm else Lv := by
    intro c
    rw [show ‖WithLp.toLp 2 (M.transpose c)‖ =
        Real.sqrt (∑ i : Fin N, ‖A i.succ (j.succAbove c)‖ ^ 2) by rw [EuclideanSpace.norm_eq]; rfl]
    let S := vC.sylvester mC nv n₀
    let emb : Fin N ↪ Fin (nv + n₀) :=
      ⟨fun i ↦ e i.succ, fun _ _ h ↦ Fin.succ_injective _ (e.injective h)⟩
    have hsqrt := Real.sqrt_le_sqrt (show ∑ i : Fin N, ‖A i.succ (j.succAbove c)‖ ^ 2 ≤
        ∑ r : Fin (nv + n₀), ‖S r (e (j.succAbove c))‖ ^ 2 by
      rw [show ∑ i : Fin N, ‖A i.succ (j.succAbove c)‖ ^ 2 =
        ∑ r ∈ Finset.univ.map emb, ‖S r (e (j.succAbove c))‖ ^ 2 by rw [Finset.sum_map]; rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    have hcol : ∀ r, S r (e (j.succAbove c)) = if (j.succAbove c).1 < nv then
        (Polynomial.X ^ (j.succAbove c).1 * mC).coeff r.1
      else (Polynomial.X ^ ((j.succAbove c).1 - nv) * vC).coeff r.1 := fun r ↦
      sylvester_col_eq vC mC hvC_deg.le hmC_deg.le (e (j.succAbove c)) r
    simp_rw [hcol] at hsqrt
    split_ifs at hsqrt ⊢ with hc
    · exact hsqrt.trans (sqrt_sum_X_pow_mul_coeff_le_polyL2Norm m _ (by omega))
    · exact hsqrt.trans (sqrt_sum_X_pow_mul_coeff_le_polyL2Norm v _ (by omega))
  have hcard_lt : (Finset.univ.filter fun c : Fin N ↦ (j.succAbove c).1 < nv).card = nv := by
    have himg : (Finset.univ.filter fun c : Fin N ↦ (j.succAbove c).1 < nv).image
        (fun c : Fin N ↦ (j.succAbove c).1) = Finset.range nv := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc, fun hx ↦ ?_⟩
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (show (⟨x, by omega⟩ : Fin (N + 1)) ≠ j from
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      exact ⟨c, by rw [hc]; exact hx, by rw [hc]⟩
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Fin.succAbove_right_injective (Fin.ext h)),
      himg, Finset.card_range]
  have hcard_ge : (Finset.univ.filter fun c : Fin N ↦ ¬((j.succAbove c).1 < nv)).card = n₀ - 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun c : Fin N ↦ (j.succAbove c).1 < nv)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot; omega
  calc ‖M.det‖ = ‖M.transpose.det‖ := by rw [Matrix.det_transpose]
    _ ≤ ∏ c : Fin N, ‖WithLp.toLp 2 (M.transpose c)‖ :=
        Matrix.norm_det_le_prod_norm_toLp M.transpose
    _ ≤ ∏ c : Fin N, (if (j.succAbove c).1 < nv then Lm else Lv) := by
      gcongr with c _; exact hcol_le c
    _ = Lm ^ nv * Lv ^ (n₀ - 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge]

/-- **Sharp KLL (1988) Lemma 1.6 Sylvester–Hadamard resultant bound** (valid for arbitrary `α`). -/
private lemma norm_resultant_le_sum_pow_mul_norm_aeval {v m : ℤ[X]} {α : ℂ}
    (hv_deg : 1 ≤ v.natDegree) (hm_deg : 1 ≤ m.natDegree) (hm_root : m.aeval α = 0) :
    ‖(v.resultant m : ℂ)‖ ≤
      (∑ k ∈ Finset.range m.natDegree, ‖α‖ ^ k) * ‖v.aeval α‖ *
        polyL2Norm (m.map (Int.castRingHom ℝ)) ^ v.natDegree *
        polyL2Norm (v.map (Int.castRingHom ℝ)) ^ (m.natDegree - 1) := by
  let vC := v.map (Int.castRingHom ℂ); let mC := m.map (Int.castRingHom ℂ)
  let nv := v.natDegree; let n₀ := m.natDegree; let N := nv + n₀ - 1
  have hN1 : N + 1 = nv + n₀ := by omega
  let e : Fin (N + 1) ≃ Fin (nv + n₀) := finCongr hN1
  have hmC_deg : mC.natDegree = n₀ :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) m
  have hvC_deg : vC.natDegree = nv :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) v
  have hmC_ne : mC ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hmC_deg; omega
  have hvC_ne : vC ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hvC_deg; omega
  let S : Matrix (Fin (nv + n₀)) (Fin (nv + n₀)) ℂ := vC.sylvester mC nv n₀
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := S.submatrix e e
  let A' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    A.updateRow 0 (fun j ↦ A 0 j + ∑ r ∈ Finset.univ.erase (0 : Fin (N + 1)), α ^ r.1 * A r j)
  have hA'_det : A'.det = (v.resultant m : ℂ) := by
    rw [det_updateRow_add_finset A 0 (Finset.univ.erase 0) (Finset.notMem_erase 0 _)
      (fun r ↦ α ^ r.1), Matrix.det_submatrix_equiv_self e S]
    simpa [S, vC, mC, Polynomial.resultant, nv, n₀] using
      Polynomial.resultant_map_map v m nv n₀ (Int.castRingHom ℂ)
  have hrow0 : ∀ j : Fin (N + 1), A' 0 j = if j.1 < nv then 0 else α ^ (j.1 - nv) * v.aeval α := by
    intro j
    have hsum : A' 0 j = ∑ r : Fin (nv + n₀), α ^ r.1 * S r (e j) := by
      have h1 : A' 0 j = ∑ r : Fin (N + 1), α ^ r.1 * A r j := by
        simp only [A', Matrix.updateRow_self]
        rw [← Finset.add_sum_erase Finset.univ (fun r : Fin (N + 1) ↦ α ^ r.1 * A r j)
          (Finset.mem_univ 0)]; simp
      rw [h1]
      exact Fintype.sum_equiv e (fun r ↦ α ^ r.1 * A r j) (fun r ↦ α ^ r.1 * S r (e j)) fun r ↦ by
        simp only [A, Matrix.submatrix_apply, e, finCongr_apply, Fin.val_cast]
    rw [hsum]; simp_rw [S, sylvester_col_eq vC mC hvC_deg.le hmC_deg.le (e j)]
    simp only [e, finCongr_apply, Fin.val_cast]
    split_ifs with hj
    · rw [← eval_eq_sum_fin _ (by rw [Polynomial.natDegree_X_pow_mul j.1 hmC_ne, hmC_deg]; omega) α,
        Polynomial.eval_mul, show mC.eval α =
          0 by simpa [mC, Polynomial.aeval_def, Polynomial.eval_map]
          using hm_root, mul_zero]
    · rw [← eval_eq_sum_fin _ (by rw [Polynomial.natDegree_X_pow_mul _ hvC_ne, hvC_deg]; omega) α,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        show vC.eval α = v.aeval α by simp [vC, Polynomial.aeval_def, Polynomial.eval_map]]
  let Lm := polyL2Norm (m.map (Int.castRingHom ℝ)); let Lv := polyL2Norm (v.map (Int.castRingHom ℝ))
  rw [← hA'_det, Matrix.det_succ_row_zero A']
  calc ‖∑ j : Fin (N + 1), (-1) ^ (j : ℕ) * A' 0 j * (A'.submatrix Fin.succ j.succAbove).det‖
      ≤ ∑ j : Fin (N + 1), ‖A' 0 j‖ * ‖(A.submatrix Fin.succ j.succAbove).det‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [show A'.submatrix Fin.succ j.succAbove = A.submatrix Fin.succ j.succAbove by
            ext i c; simp only [Matrix.submatrix_apply, A',
              Matrix.updateRow_ne (Fin.succ_ne_zero i)],
            norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
    _ ≤ ∑ j : Fin (N + 1),
          (if nv ≤ j.1 then ‖α‖ ^ (j.1 - nv) * ‖v.aeval α‖ * (Lm ^ nv * Lv ^ (n₀ - 1)) else 0) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hrow0 j]; split_ifs with hj1 hj2 hj2
          · omega
          · simp
          · rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (sylvester_minor_hadamard_le hN1 hm_deg j (by omega)) (by positivity)
          · omega
    _ = ∑ k ∈ Finset.range n₀, ‖α‖ ^ k * ‖v.aeval α‖ * (Lm ^ nv * Lv ^ (n₀ - 1)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ j.1 - nv)
          (fun j hj ↦ by rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega)
          (fun a ha b hb h ↦ by rw [Finset.mem_filter] at ha hb; exact Fin.ext (by omega))
          (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            exact ⟨⟨nv + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by simp⟩)
          fun _ _ ↦ rfl
    _ = (∑ k ∈ Finset.range n₀, ‖α‖ ^ k) * ‖v.aeval α‖ * Lm ^ nv * Lv ^ (n₀ - 1) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private lemma aeval_map_rat_eq {p : ℤ[X]} {α : ℂ} :
    (p.map (Int.castRingHom ℚ)).aeval α = p.aeval α := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ by ext; simp,
    ← Polynomial.aeval_def]

private lemma irreducible_map_rat_dvd_of_aeval_eq_zero {m v : ℤ[X]} {α : ℂ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_root : m.aeval α = 0) (hv_root : v.aeval α = 0) :
    (m.map (Int.castRingHom ℚ)) ∣ (v.map (Int.castRingHom ℚ)) := by
  by_contra hndvd
  obtain ⟨a, b, hab⟩ := hm_irr.coprime_iff_not_dvd.mpr hndvd
  have h1 := congrArg (Polynomial.aeval α) hab
  simp [aeval_map_rat_eq, hm_root, hv_root] at h1

private lemma norm_aeval_and_l2_of_kll_short
    {d n s : ℕ} {C : ℝ} {α : ℂ} {reInt imInt : Fin (n + 1) → ℤ}
    {v : ℤ[X]} {z : Fin (n + 1) → ℤ}
    (hnd : n ≤ d) (hC0 : 0 ≤ C) (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (herr : ∀ i : Fin (n + 1), i ≠ 0 →
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1‖ ≤ 1)
    (hv_deg : v.natDegree ≤ n) (hv_eq : v = ∑ i : Fin (n + 1), Polynomial.monomial i.1 (z i))
    (hshort : ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllLatticeMatrix n reInt imInt).colVec i‖ ≤ C) :
    polyL2Norm (v.map (Int.castRingHom ℝ)) ≤ C ∧
      ‖v.aeval α‖ ≤ Real.sqrt (d + 1 : ℝ) * C * (2 : ℝ) ^ (-(s : ℝ)) := by
  let yRe : ℝ := ∑ i : Fin (n + 1), (z i : ℝ) * (reInt i : ℝ)
  let yIm : ℝ := ∑ i : Fin (n + 1), (z i : ℝ) * (imInt i : ℝ)
  have hy_split : (∑ i : Fin (n + 1), (z i : ℝ) ^ 2) + (yRe ^ 2 + yIm ^ 2) ≤ C ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hshort 2; rwa [kllLatticeVec_norm_sq] at hsq
  have hv_l2 : polyL2Norm (v.map (Int.castRingHom ℝ)) ≤ C := by
    rw [polyL2Norm_def, ← Real.sqrt_sq hC0]; refine Real.sqrt_le_sqrt ?_
    have hdeg_le : (v.map (Int.castRingHom ℝ)).natDegree ≤ n :=
      Polynomial.natDegree_map_le.trans hv_deg
    calc ∑ k ∈ Finset.range ((v.map (Int.castRingHom ℝ)).natDegree + 1),
            ((v.map (Int.castRingHom ℝ)).coeff k) ^ 2
        ≤ ∑ k ∈ Finset.range (n + 1), ((v.map (Int.castRingHom ℝ)).coeff k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ sq_nonneg _
      _ = ∑ i : Fin (n + 1), (z i : ℝ) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Polynomial.coeff_map, hv_eq, coeff_sum_monomial_fin]; rfl
      _ ≤ C ^ 2 := by nlinarith [sq_nonneg yRe, sq_nonneg yIm]
  have hscaled : Complex.ofReal ((2 : ℝ) ^ s) * v.aeval α =
      ((yRe : ℂ) + (yIm : ℂ) * Complex.I) -
        ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (z i : ℂ) *
          (((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
            Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1) := by
    have hsub_sum :
        ∑ i : Fin (n + 1), (z i : ℂ) * (((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
          Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (z i : ℂ) *
          (((reInt i : ℂ) +
            (imInt i : ℂ) * Complex.I) - Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n +
        1)))]; simp [hre0, him0]
    rw [← hsub_sum, show v.aeval α = ∑ i : Fin (n + 1), (z i : ℂ) * α ^ i.1 by
      rw [hv_eq, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    simp only [yRe, yIm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.mul_sum, Finset.sum_mul, mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let a : Fin (n + 1) → ℝ := fun i ↦
    if i = 0 then ‖(yRe : ℂ) + (yIm : ℂ) * Complex.I‖ else |(z i : ℝ)|
  have ha_sum : (2 : ℝ) ^ s * ‖v.aeval α‖ ≤ ∑ i : Fin (n + 1), a i := by
    rw [show (2 : ℝ) ^ s * ‖v.aeval α‖ = ‖Complex.ofReal ((2 : ℝ) ^ s) * v.aeval α‖ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
      hscaled, ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ 0),
      show a 0 = ‖(yRe : ℂ) + (yIm : ℂ) * Complex.I‖ by simp [a]]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)))
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp only [a, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), norm_mul, Complex.norm_intCast]
    exact mul_le_of_le_one_right (by positivity) (herr i hi0)
  have ha_sq : ∑ i : Fin (n + 1), a i ^ 2 ≤ C ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i ^ 2) (Finset.mem_univ 0),
      show a 0 ^ 2 = yRe ^ 2 + yIm ^ 2 by
        rw [show a 0 = ‖(yRe : ℂ) + (yIm : ℂ) * Complex.I‖ by simp [a],
          Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)), a i ^ 2 ≤
        ∑ i : Fin (n + 1), (z i : ℝ) ^ 2 :=
      (Finset.sum_congr rfl fun i hi ↦ by
        simp [a, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hi).1),
          sq_abs]).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    linarith
  have hcs : (∑ i : Fin (n + 1), a i) ^ 2 ≤ (Real.sqrt (n + 1 : ℝ) * C) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n +
      1))) a (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right ha_sq (by positivity)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))
  have hprod : (2 : ℝ) ^ s * ‖v.aeval α‖ ≤ Real.sqrt (d + 1 : ℝ) * C := by
    have hndR : (n : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hnd
    exact ha_sum.trans (((sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ by
      dsimp [a]; split_ifs <;> positivity) (by positivity)).mp hcs).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hC0))
  refine ⟨hv_l2, ?_⟩
  rw [show ‖v.aeval α‖ = ((2 : ℝ) ^ s * ‖v.aeval α‖) * (2 : ℝ) ^ (-(s : ℝ)) by
    rw [mul_comm ((2 : ℝ) ^ s), mul_assoc, ← Real.rpow_natCast (2 : ℝ) s,
      ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]]
  exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by norm_num) _)

private lemma kll_short_vector_aeval_eq_zero_of_err
    {d n₀ n s : ℕ} {H : ℝ} {α : ℂ} {reInt imInt : Fin (n + 1) → ℤ}
    {m v : ℤ[X]} {z : Fin (n + 1) → ℤ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d) (hnd : n ≤ d)
    (hα_root : m.aeval α = 0) (hα_sum : ∑ k ∈ Finset.range n₀, ‖α‖ ^ k ≤ 2 * (d : ℝ))
    (hH1 : 1 ≤ H) (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H)
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (herr : ∀ i : Fin (n + 1), i ≠ 0 →
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1‖ ≤ 1)
    (hv_ne : v ≠ 0) (hv_deg : v.natDegree ≤ n)
    (hv_eq : v = ∑ i : Fin (n + 1), Polynomial.monomial i.1 (z i))
    (hshort : ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllLatticeMatrix n reInt imInt).colVec i‖ ≤
      kllNormBound d H)
    (hs : kllThreshold d H < (2 : ℝ) ^ s) : v.aeval α = 0 := by
  by_contra hv_aeval
  let C : ℝ := kllNormBound d H
  have hC1 : 1 ≤ C := one_le_kllNormBound d hH1
  obtain ⟨hv_l2_le, haeval_upper⟩ := norm_aeval_and_l2_of_kll_short hnd (by linarith) hre0 him0
    herr hv_deg hv_eq hshort
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have h2s_cancel : (2 : ℝ) ^ s * (2 : ℝ) ^ (-(s : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num), add_neg_cancel,
      Real.rpow_zero]
  by_cases hv_deg0 : v.natDegree = 0
  · have hv_const := Polynomial.eq_C_of_natDegree_eq_zero hv_deg0
    have hv0_ge1 : (1 : ℝ) ≤ ‖v.aeval α‖ := by
      conv_rhs => rw [hv_const]; simp
      exact_mod_cast Int.one_le_abs fun h ↦ hv_ne (by rw [hv_const, h, map_zero])
    have hT : Real.sqrt (d + 1 : ℝ) * C ≤ kllThreshold d H := by
      rw [kllThreshold_def]; change Real.sqrt (d + 1 : ℝ) * kllNormBound d H ≤
        _; rw [kllNormBound_def]
      have h2_le : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have hd1_le : Real.sqrt (d + 1 : ℝ) * (d + 1 : ℝ) ≤
        (d + 1 : ℝ) ^ ((3 * (d : ℝ) + 4) / 2) := by
        rw [Real.sqrt_eq_rpow, show ((d : ℝ) + 1) ^ (1 / 2 : ℝ) * ((d : ℝ) + 1) =
          ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) by
            conv_lhs => rhs; rw [← Real.rpow_one ((d : ℝ) + 1)]
            rw [← Real.rpow_add hd1_pos]; congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by linarith)
      have hH_le : H ≤ H ^ (2 * d) := by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 2 * d by omega)
      calc Real.sqrt (d + 1 : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * (d + 1 : ℝ) * H)
          = (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt (d + 1 : ℝ) * (d + 1 : ℝ)) * H := by ring
        _ ≤ _ := by gcongr
    linarith [haeval_upper.trans_lt
      ((mul_lt_mul_of_pos_right (hT.trans_lt hs) (Real.rpow_pos_of_pos (by norm_num) _)).trans_eq
        h2s_cancel)]
  · have hv_deg_pos : 1 ≤ v.natDegree := Nat.one_le_iff_ne_zero.mpr hv_deg0
    have hresQ_ne : (v.map (Int.castRingHom ℚ)).resultant (m.map (Int.castRingHom ℚ)) ≠ 0 :=
      Polynomial.resultant_ne_zero _ _ (hm_irr.coprime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ by
        have hq' := congrArg (Polynomial.aeval α) hq
        simp [aeval_map_rat_eq, hα_root, hv_aeval] at hq').symm
    rw [Polynomial.resultant_map_map,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) v,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) m] at hresQ_ne
    have hres_ge1 : (1 : ℝ) ≤ ‖(v.resultant m : ℂ)‖ := by
      simp only [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs fun h ↦ hresQ_ne (by simp [h])
    have hm_l2 : polyL2Norm (m.map (Int.castRingHom ℝ)) ≤ Real.sqrt (d + 1 : ℝ) * H := by
      have hdeg : ((m.map (Int.castRingHom ℝ)).natDegree : ℝ) ≤ (d : ℝ) :=
        Nat.cast_le.mpr (Polynomial.natDegree_map_le.trans (by omega))
      exact (polyL2Norm_le_sqrt_mul_polyHeight _).trans
        (mul_le_mul (Real.sqrt_le_sqrt (by linarith)) hm_height (polyHeight_nonneg _)
          (Real.sqrt_nonneg _))
    have hm_ge1 : 1 ≤ Real.sqrt ((d : ℝ) + 1) * H := by
      have hs1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) :=
        Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    have hm_nn := polyL2Norm_nonneg (m.map (Int.castRingHom ℝ))
    have hv_nn := polyL2Norm_nonneg (v.map (Int.castRingHom ℝ))
    have hm_pow : polyL2Norm (m.map (Int.castRingHom ℝ)) ^ v.natDegree ≤
        ((d : ℝ) + 1) ^ ((d : ℝ) / 2) * H ^ d :=
      ((pow_le_pow_left₀ hm_nn hm_l2 _).trans
        (pow_le_pow_right₀ hm_ge1 (hv_deg.trans hnd))).trans_eq
        (by rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_eq_div])
    have hv_pow : polyL2Norm (v.map (Int.castRingHom ℝ)) ^ (m.natDegree - 1) ≤ C ^ (d - 1) :=
      (pow_le_pow_left₀ hv_nn hv_l2_le _).trans (pow_le_pow_right₀ hC1 (by omega))
    have hsum_m : ∑ k ∈ Finset.range m.natDegree, ‖α‖ ^ k ≤ 2 * (d : ℝ) := by rwa [hm_deg]
    have h2d_le : 2 * (d : ℝ) ≤ ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [← Real.rpow_natCast (((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hd1_pos.le,
        show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [sq_nonneg ((d : ℝ) - 1)]
    have hCd : C ^ d = (2 : ℝ) ^ ((d : ℝ) ^ 2 / 2) * ((d : ℝ) + 1) ^ d * H ^ d := by
      dsimp [C]; rw [kllNormBound_def, mul_pow, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) d, ← Real.rpow_mul (by norm_num),
        show (d : ℝ) / 2 * (d : ℝ) = (d : ℝ) ^ 2 / 2 by ring]
    have hd1_exp : ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((d : ℝ) + 1) *
        ((d : ℝ) + 1) ^ ((d : ℝ) / 2) * ((d : ℝ) + 1) ^ d =
        ((d : ℝ) + 1) ^ ((3 * (d : ℝ) + 4) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((d : ℝ) + 1) d,
        ← Real.rpow_add hd1_pos, ← Real.rpow_add hd1_pos, ← Real.rpow_add hd1_pos]; congr 1; ring
    have hres_upper : ‖(v.resultant m : ℂ)‖ ≤ kllThreshold d H * (2 : ℝ) ^ (-(s : ℝ)) := by
      have hm_pow_nn := pow_nonneg hm_nn v.natDegree
      have hv_pow_nn := pow_nonneg hv_nn (m.natDegree - 1)
      calc ‖(v.resultant m : ℂ)‖
          ≤ (∑ k ∈ Finset.range m.natDegree, ‖α‖ ^ k) * ‖v.aeval α‖ *
              polyL2Norm (m.map (Int.castRingHom ℝ)) ^ v.natDegree *
              polyL2Norm (v.map (Int.castRingHom ℝ)) ^ (m.natDegree - 1) :=
            norm_resultant_le_sum_pow_mul_norm_aeval hv_deg_pos (hm_deg ▸ hn₀) hα_root
        _ ≤ (2 * (d : ℝ)) * (Real.sqrt ((d : ℝ) + 1) * C * (2 : ℝ) ^ (-(s : ℝ))) *
              (((d : ℝ) + 1) ^ ((d : ℝ) / 2) * H ^ d) * C ^ (d - 1) := by gcongr
        _ = (2 * (d : ℝ)) * Real.sqrt ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) * H ^ d *
              C ^ d * (2 : ℝ) ^ (-(s : ℝ)) := by
            rw [show C ^ d = C ^ (d - 1) * C by rw [← pow_succ, show (d - 1) + 1 =
              d by omega]]; ring
        _ ≤ ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((d : ℝ) + 1) *
              ((d : ℝ) + 1) ^ ((d : ℝ) / 2) * H ^ d * C ^ d * (2 : ℝ) ^ (-(s : ℝ)) := by gcongr
        _ = kllThreshold d H * (2 : ℝ) ^ (-(s : ℝ)) := by
            rw [hCd, kllThreshold_def, ← hd1_exp, two_mul, pow_add]; ring
    linarith [hres_upper.trans_lt
      ((mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos (by norm_num) _)).trans_eq h2s_cancel)]

private lemma sum_norm_pow_le_two_mul_of_unit {n₀ d : ℕ} {α : ℂ}
    (hn₀d : n₀ ≤ d) (hα : ‖α‖ ≤ 1) : ∑ k ∈ Finset.range n₀, ‖α‖ ^ k ≤ 2 * (d : ℝ) :=
  (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (norm_nonneg _) hα).trans (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : (n₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hn₀d; linarith)

/-- **Soundness of short KLL lattice vectors (exact paper threshold)**: if `m : ℤ[X]` is
irreducible over `ℚ` with root `α` (`‖α‖ ≤ 1`, `m.natDegree = n₀`, `1 ≤ n₀ ≤ d`, height `≤ H`),
and `v : ℤ[X]` is nonzero of degree `≤ n ≤ d` with lattice norm `≤ kllNormBound d H` at precision
`2^s > kllThreshold d H`, then `v(α) = 0`. -/
theorem kll_short_vector_aeval_eq_zero
    {d n₀ n s : ℕ} {H : ℝ} {α αBar : ℂ} {reInt imInt : Fin (n + 1) → ℤ}
    {m v : ℤ[X]} {z : Fin (n + 1) → ℤ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d) (hnd : n ≤ d)
    (hα_root : m.aeval α = 0) (hα_norm : ‖α‖ ≤ 1) (hH1 : 1 ≤ H)
    (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H) (hαBar_norm : ‖αBar‖ ≤ 1)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (4 * (d : ℝ)))
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (hround : ∀ i : Fin (n + 1),
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i.1‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hv_ne : v ≠ 0) (hv_deg : v.natDegree ≤ n)
    (hv_eq : v = ∑ i : Fin (n + 1), Polynomial.monomial i.1 (z i))
    (hshort : ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllLatticeMatrix n reInt imInt).colVec i‖ ≤
      kllNormBound d H)
    (hs : kllThreshold d H < (2 : ℝ) ^ s) : v.aeval α = 0 :=
  kll_short_vector_aeval_eq_zero_of_err hm_irr hm_deg hn₀ hn₀d hnd hα_root
    (sum_norm_pow_le_two_mul_of_unit hn₀d hα_norm) hH1 hm_height hre0 him0
    (fun i _ ↦ entry_err_le_one_of_unit (by omega) hα_norm hαBar_norm hα_approx (hround i))
    hv_ne hv_deg hv_eq hshort hs

private lemma map_rat_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : p.map (Int.castRingHom ℚ) ≠ 0 := by
  have h := (Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)).ne hp
  rwa [Polynomial.map_zero] at h

private lemma not_aeval_eq_zero_below_deg {m v : ℤ[X]} {α : ℂ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hα_root : m.aeval α = 0) (hv_ne : v ≠ 0) (hv_lt : v.natDegree < m.natDegree)
    (hv_root : v.aeval α = 0) : False := by
  have hdeg_le := Polynomial.natDegree_le_of_dvd
    (irreducible_map_rat_dvd_of_aeval_eq_zero hm_irr hα_root hv_root) (map_rat_ne_zero hv_ne)
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at hdeg_le
  omega

/-- **No short vector below the true minimal polynomial degree**: for `n < n₀`, no nonzero
integer vector `z : Fin (n + 1) → ℤ` satisfies the exact KLL norm bound under the exact paper
threshold `kllThreshold d H < 2^s`. -/
theorem kll_no_short_vector_below_deg
    {d n₀ n s : ℕ} {H : ℝ} {α αBar : ℂ} {reInt imInt : Fin (n + 1) → ℤ}
    {m : ℤ[X]} {z : Fin (n + 1) → ℤ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d) (hnn₀ : n < n₀)
    (hα_root : m.aeval α = 0) (hα_norm : ‖α‖ ≤ 1) (hH1 : 1 ≤ H)
    (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H) (hαBar_norm : ‖αBar‖ ≤ 1)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (4 * (d : ℝ)))
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (hround : ∀ i : Fin (n + 1),
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i.1‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hz : z ≠ 0)
    (hshort : ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllLatticeMatrix n reInt imInt).colVec i‖ ≤
      kllNormBound d H)
    (hs : kllThreshold d H < (2 : ℝ) ^ s) : False :=
  not_aeval_eq_zero_below_deg hm_irr hα_root (sum_monomial_fin_ne_zero hz)
    ((sum_monomial_fin_natDegree_le z).trans_lt (hm_deg.symm ▸ hnn₀))
    (kll_short_vector_aeval_eq_zero hm_irr hm_deg hn₀ hn₀d (by omega) hα_root hα_norm hH1
      hm_height hαBar_norm hα_approx hre0 him0 hround (sum_monomial_fin_ne_zero hz)
      (sum_monomial_fin_natDegree_le z) rfl hshort hs)

private lemma primPart_eq_or_neg_of_aeval_eq_zero {m v : ℤ[X]} {α : ℂ}
    (hm_prim : m.IsPrimitive) (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hα_root : m.aeval α = 0) (hv_ne : v ≠ 0) (hv_deg : v.natDegree ≤ m.natDegree)
    (hv_root : v.aeval α = 0) : v.primPart = m ∨ v.primPart = -m := by
  obtain ⟨q, hq⟩ := irreducible_map_rat_dvd_of_aeval_eq_zero hm_irr hα_root hv_root
  have hq_ne : q ≠ 0 := fun h ↦ map_rat_ne_zero hv_ne (by rw [hq, h, mul_zero])
  obtain ⟨r, hr_eq⟩ := Polynomial.natDegree_eq_zero.mp (show q.natDegree = 0 by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (map_rat_ne_zero hm_prim.ne_zero) hq_ne,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at hdeg; omega)
  have hnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr fun h ↦ hq_ne (by rw [← hr_eq, h, map_zero])
  have hint_eq : Polynomial.C (r.den : ℤ) * v = Polynomial.C r.num * m := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    simpa [Polynomial.map_mul, Polynomial.map_C] using
      (show Polynomial.C (r.den : ℚ) * (v.map (Int.castRingHom ℚ)) =
          Polynomial.C (r.num : ℚ) * (m.map (Int.castRingHom ℚ)) by
        rw [hq, ← hr_eq, ← mul_assoc, mul_right_comm, ← map_mul, Rat.den_mul_eq_num])
  have hcont_eq : Polynomial.C ((r.den : ℤ) * v.content) * v.primPart = Polynomial.C r.num * m := by
    rw [map_mul, mul_assoc, ← Polynomial.eq_C_content_mul_primPart, hint_eq]
  have hcont := congrArg Polynomial.content hcont_eq
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul, Polynomial.content_primPart,
    hm_prim.content_eq_one, mul_one, mul_one, normalize_apply, normalize_apply] at hcont
  have hprod_ne : (r.den : ℤ) * v.content ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (show Polynomial.C r.num * m = 0 by
      rw [← hcont_eq, h0, map_zero, zero_mul]) with hc | hm0
    · exact hnum_ne (Polynomial.C_eq_zero.mp hc)
    · exact hm_prim.ne_zero hm0
  have hcases : r.num = (r.den : ℤ) * v.content ∨ r.num = -((r.den : ℤ) * v.content) := by
    rcases Int.units_eq_one_or (normUnit ((r.den : ℤ) * v.content)) with hu1 | hu1 <;>
      rcases Int.units_eq_one_or (normUnit r.num) with hu2 | hu2 <;>
      simp only [hu1, hu2, Units.val_one, Units.val_neg, mul_one, mul_neg_one] at hcont <;> omega
  rcases hcases with hrnum | hrnum
  · left; rw [hrnum] at hcont_eq
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hprod_ne) hcont_eq
  · right; rw [hrnum, map_neg, neg_mul, ← mul_neg] at hcont_eq
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hprod_ne) hcont_eq

/-- **Exact minimal polynomial recovery at `n = deg α` (exact paper threshold)**: at `n₀ = deg α`,
any nonzero short lattice vector `z` satisfying the exact KLL norm bound at precision
`2^s > kllThreshold d H` yields `v = ∑ i, z_i X^i` with primitive part `m` or `-m`. -/
theorem kll_minpoly_recovery
    {d n₀ s : ℕ} {H : ℝ} {α αBar : ℂ} {reInt imInt : Fin (n₀ + 1) → ℤ}
    {m : ℤ[X]} {z : Fin (n₀ + 1) → ℤ}
    (hm_prim : m.IsPrimitive) (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d)
    (hα_root : m.aeval α = 0) (hα_norm : ‖α‖ ≤ 1) (hH1 : 1 ≤ H)
    (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H) (hαBar_norm : ‖αBar‖ ≤ 1)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (4 * (d : ℝ)))
    (hre0 : reInt 0 = (2 : ℤ) ^ s) (him0 : imInt 0 = 0)
    (hround : ∀ i : Fin (n₀ + 1),
      ‖((reInt i : ℂ) + (imInt i : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * αBar ^ i.1‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hz : z ≠ 0)
    (hshort : ‖∑ i : Fin (n₀ + 1), (z i : ℝ) • (kllLatticeMatrix n₀ reInt imInt).colVec i‖ ≤
      kllNormBound d H)
    (hs : kllThreshold d H < (2 : ℝ) ^ s) :
    (∑ i : Fin (n₀ + 1), Polynomial.monomial i.1 (z i)).primPart = m ∨
      (∑ i : Fin (n₀ + 1), Polynomial.monomial i.1 (z i)).primPart = -m :=
  primPart_eq_or_neg_of_aeval_eq_zero hm_prim hm_irr hα_root (sum_monomial_fin_ne_zero hz)
    ((sum_monomial_fin_natDegree_le z).trans_eq hm_deg.symm)
    (kll_short_vector_aeval_eq_zero hm_irr hm_deg hn₀ hn₀d hn₀d hα_root hα_norm hH1 hm_height
      hαBar_norm hα_approx hre0 him0 hround (sum_monomial_fin_ne_zero hz)
      (sum_monomial_fin_natDegree_le z) rfl hshort hs)

end SoundnessAndRecovery

/-! ## Reciprocal Transformation and Unified Arbitrary-`α` Recovery -/

section ReciprocalAndArbitrary

/-- If `α ≠ 0` is a root of `h : R[X]`, then `α⁻¹` is a root of the reciprocal `h.reverse`. -/
theorem reverse_aeval_inv_eq_zero {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {h : R[X]} {α : F} (hroot : h.aeval α = 0) (hα : α ≠ 0) : h.reverse.aeval α⁻¹ = 0 := by
  let _ : Invertible α := invertibleOfNonzero hα
  rw [Polynomial.aeval_def, ← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff]
  simpa [Polynomial.aeval_def] using hroot

/-- If `1 < ‖α‖` and `‖α - αBar‖ ≤ ε ≤ 2/3`, then `‖α⁻¹ - αBar⁻¹‖ ≤ 3 * ε`. -/
theorem norm_inv_sub_inv_le_three_mul {α αBar : ℂ} {ε : ℝ}
    (hα : 1 < ‖α‖) (happrox : ‖α - αBar‖ ≤ ε) (hε : ε ≤ 2 / 3) : ‖α⁻¹ - αBar⁻¹‖ ≤ 3 * ε := by
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hα)
  have hαBar_ge : 1 / 3 ≤ ‖αBar‖ := by linarith [norm_sub_norm_le α αBar]
  have hαBar_ne : αBar ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show α⁻¹ - αBar⁻¹ = (αBar - α) / (α * αBar) by field_simp [hα_ne, hαBar_ne],
    norm_div, norm_mul, norm_sub_rev]
  calc ‖α - αBar‖ / (‖α‖ * ‖αBar‖) ≤ ε / (1 / 3) :=
        div_le_div₀ (by linarith [norm_nonneg (α - αBar)]) happrox (by norm_num) (by nlinarith)
    _ = 3 * ε := by ring

private lemma coeff_zero_ne_zero_of_irreducible_root {m : ℤ[X]} {α : ℂ}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hα_root : m.aeval α = 0) (hα_ne : α ≠ 0) : m.coeff 0 ≠ 0 := by
  intro hc0
  obtain ⟨q, hq⟩ : Polynomial.X ∣ m.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, hc0, map_zero]
  obtain ⟨u, hu_u, hu_eq⟩ := Polynomial.isUnit_iff.mp ((hm_irr.isUnit_or_isUnit hq).resolve_left
    fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at this)
  have heval := congrArg (Polynomial.aeval α) hq
  rw [aeval_map_rat_eq, hα_root, map_mul, Polynomial.aeval_X, ← hu_eq, Polynomial.aeval_C] at heval
  rcases mul_eq_zero.mp heval.symm with h1 | h2
  · exact hα_ne h1
  · exact hu_u.ne_zero (by simpa [map_eq_zero_iff _ (algebraMap ℚ ℂ).injective] using h2)

private lemma natDegree_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {p : R[X]}
    (h0 : p.coeff 0 ≠ 0) : p.reverse.natDegree = p.natDegree := by
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0),
    Nat.sub_zero]

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {p : R[X]}
    (h0 : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  change (p.reflect p.natDegree).reflect p.reverse.natDegree = p
  rw [natDegree_reverse_of_coeff_zero_ne_zero h0, Polynomial.reflect_reflect]

private lemma isPrimitive_reverse {R : Type*} [CommRing R] {m : R[X]} (hm : m.IsPrimitive) :
    m.reverse.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hm ⊢; intro r hr
  refine hm r ((Polynomial.C_dvd_iff_dvd_coeff r m).mpr fun i ↦ ?_)
  have h := (Polynomial.C_dvd_iff_dvd_coeff r m.reverse).mp hr (Polynomial.revAt m.natDegree i)
  rwa [Polynomial.coeff_reverse, Polynomial.revAt_invol] at h

private lemma irreducible_reverse_rat {m : ℤ[X]}
    (hm_irr : Irreducible (m.map (Int.castRingHom ℚ))) (hm0 : m.coeff 0 ≠ 0) :
    Irreducible (m.reverse.map (Int.castRingHom ℚ)) := by
  let p := m.map (Int.castRingHom ℚ)
  have hp0 : p.coeff 0 ≠ 0 := by simp [p, Polynomial.coeff_map, hm0]
  rw [show m.reverse.map (Int.castRingHom ℚ) = p.reverse by
    change (m.reflect m.natDegree).map (Int.castRingHom ℚ) = p.reflect p.natDegree
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) m,
      Polynomial.reflect_map]]
  have hp_rev_deg := natDegree_reverse_of_coeff_zero_ne_zero hp0
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra hlt
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (show p.natDegree = 0 by omega)
    exact hm_irr.not_isUnit (show IsUnit p by
      rw [← hc]; exact Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr fun h ↦ hm_irr.ne_zero (show p = 0 by rw [← hc, h, map_zero])))
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have hab0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
    rw [← Polynomial.mul_coeff_zero, ← hab, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hm_irr.ne_zero
  have ha0 := left_ne_zero_of_mul hab0; have hb0 := right_ne_zero_of_mul hab0
  have hrev_eq : p = a.reverse * b.reverse := by
    rw [← reverse_reverse_of_coeff_zero_ne_zero hp0, hab, Polynomial.reverse_mul_of_domain]
  have unit_of_rev : ∀ {q : ℚ[X]}, q.coeff 0 ≠ 0 → IsUnit q.reverse → IsUnit q := fun hq0 hu ↦ by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp
      ((natDegree_reverse_of_coeff_zero_ne_zero hq0).symm.trans
        (Polynomial.natDegree_eq_zero_of_isUnit hu))
    rw [← hc]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h ↦ hq0 (by rw [← hc, h]; simp))
  exact (hm_irr.isUnit_or_isUnit hrev_eq).imp (unit_of_rev ha0) (unit_of_rev hb0)

private lemma kll_recovery_near_unit
    {d n₀ s : ℕ} {H : ℝ} {α αBar : ℂ} {m : ℤ[X]}
    (hm_prim : m.IsPrimitive) (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d) (hα_root : m.aeval α = 0)
    (hH1 : 1 ≤ H) (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H)
    (hαBar_norm : ‖αBar‖ ≤ 1) (hs : kllThreshold d H < (2 : ℝ) ^ s)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ))) :
    (∀ (n : ℕ), 1 ≤ n → n < n₀ → ∀ (z : Fin (n + 1) → ℤ), z ≠ 0 →
      kllNormBound d H < ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllRoundedMatrix n s αBar).colVec i‖) ∧
    (∃ U : GL (Fin (n₀ + 1)) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        ((kllRoundedMatrix n₀ s αBar) * (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec ∧
      ‖((kllRoundedMatrix n₀ s αBar) *
        (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H) ∧
    (∀ (z : Fin (n₀ + 1) → ℤ), z ≠ 0 →
      ‖∑ i : Fin (n₀ + 1), (z i : ℝ) • (kllRoundedMatrix n₀ s αBar).colVec i‖ ≤ kllNormBound d H →
      (∑ i : Fin (n₀ + 1), Polynomial.monomial i.1 (z i)).primPart = m ∨
        (∑ i : Fin (n₀ + 1), Polynomial.monomial i.1 (z i)).primPart = -m) := by
  have hd : 1 ≤ d := le_trans hn₀ hn₀d
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ s := (sixteen_le_kllThreshold hd hH1).trans hs.le
  have hα_sum : ∑ k ∈ Finset.range n₀, ‖α‖ ^ k ≤ 2 * (d : ℝ) := by
    let r : ℝ := 1 + 1 / (128 * (d : ℝ))
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [show (0 : ℝ) ≤ 1 / (128 * (d : ℝ)) by positivity]
    calc ∑ k ∈ Finset.range n₀, ‖α‖ ^ k ≤ ∑ _k ∈ Finset.range n₀, (2 : ℝ) :=
          Finset.sum_le_sum fun k hk ↦
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_one_add_inv_128 hd hαBar_norm h16 hα_approx) k).trans
              ((pow_le_pow_right₀ hr1 (by rw [Finset.mem_range] at hk; omega)).trans
                (one_add_inv_128_pow_le_two hd))
      _ = 2 * (n₀ : ℝ) := by simp; ring
      _ ≤ 2 * (d : ℝ) := by gcongr
  have herr_fn : ∀ {k : ℕ} (hkd : k ≤ d) (i : Fin (k + 1)), i ≠ 0 →
      ‖((kllRoundRe s αBar i.1 : ℂ) + (kllRoundIm s αBar i.1 : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * α ^ i.1‖ ≤ 1 := fun hkd i _ ↦
    entry_err_le_one_of_near_unit hd (by omega) hαBar_norm h16 hα_approx
      (kllRoundPow_err_le s αBar i.1)
  simp only [kllRoundedMatrix_def]
  refine ⟨?_, ?_, ?_⟩
  · intro n _ hnn₀ z hz; by_contra hle; push Not at hle
    exact not_aeval_eq_zero_below_deg hm_irr hα_root (sum_monomial_fin_ne_zero hz)
      ((sum_monomial_fin_natDegree_le z).trans_lt (hm_deg.symm ▸ hnn₀))
      (kll_short_vector_aeval_eq_zero_of_err hm_irr hm_deg hn₀ hn₀d (by omega) hα_root hα_sum hH1
        hm_height (kllRoundRe_zero s αBar) (kllRoundIm_zero s αBar) (herr_fn (by omega))
        (sum_monomial_fin_ne_zero hz) (sum_monomial_fin_natDegree_le z) rfl hle hs)
  · exact kll_exists_short_reduced_vector_of_err hm_prim.ne_zero hm_deg hn₀d hα_root hm_height
      (kllRoundRe_zero s αBar) (kllRoundIm_zero s αBar) (herr_fn hn₀d)
  · intro z hz hshort
    exact primPart_eq_or_neg_of_aeval_eq_zero hm_prim hm_irr hα_root (sum_monomial_fin_ne_zero hz)
      ((sum_monomial_fin_natDegree_le z).trans_eq hm_deg.symm)
      (kll_short_vector_aeval_eq_zero_of_err hm_irr hm_deg hn₀ hn₀d hn₀d hα_root hα_sum hH1
        hm_height (kllRoundRe_zero s αBar) (kllRoundIm_zero s αBar) (herr_fn hn₀d)
        (sum_monomial_fin_ne_zero hz) (sum_monomial_fin_natDegree_le z) rfl hshort hs)

/-- **Unified minimal polynomial recovery for arbitrary algebraic `α : ℂ`** (Theorem 2
correctness without `‖α‖ ≤ 1`): given `‖α - αBar‖ ≤ 2^(-s) / (12 d)` and
`2^s > kllThreshold d H`, applying Algorithm 1 to `βBar = αBar` when `‖αBar‖ ≤ 1` or to
`βBar = αBar⁻¹` when `1 < ‖αBar‖` guarantees:
1. no nonzero lattice vector achieves norm `≤ kllNormBound d H` for any `1 ≤ n < n₀`;
2. LLL reduction at `n = n₀` produces a reduced basis whose first vector satisfies the norm bound;
3. any nonzero short vector at `n = n₀` recovers `±m` (after reversal if `1 < ‖αBar‖`). -/
theorem kll_minpoly_recovery_arbitrary
    {d n₀ s : ℕ} {H : ℝ} {α αBar : ℂ} {m : ℤ[X]}
    (hm_prim : m.IsPrimitive) (hm_irr : Irreducible (m.map (Int.castRingHom ℚ)))
    (hm_deg : m.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d) (hα_root : m.aeval α = 0)
    (hH1 : 1 ≤ H) (hm_height : polyHeight (m.map (Int.castRingHom ℝ)) ≤ H)
    (hs : kllThreshold d H < (2 : ℝ) ^ s)
    (hα_approx : ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (12 * (d : ℝ))) :
    let βBar : ℂ := if ‖αBar‖ ≤ 1 then αBar else αBar⁻¹
    (∀ (n : ℕ), 1 ≤ n → n < n₀ → ∀ (z : Fin (n + 1) → ℤ), z ≠ 0 →
      kllNormBound d H < ‖∑ i : Fin (n + 1), (z i : ℝ) • (kllRoundedMatrix n s βBar).colVec i‖) ∧
    (∃ U : GL (Fin (n₀ + 1)) ℤ,
      ZLattice.IsLovaszReduced (3 / 4)
        ((kllRoundedMatrix n₀ s βBar) * (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec ∧
      ‖((kllRoundedMatrix n₀ s βBar) *
        (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H) ∧
    (∀ (z : Fin (n₀ + 1) → ℤ), z ≠ 0 →
      ‖∑ i : Fin (n₀ + 1), (z i : ℝ) • (kllRoundedMatrix n₀ s βBar).colVec i‖ ≤ kllNormBound d H →
      let p := (∑ i : Fin (n₀ + 1), Polynomial.monomial i.1 (z i)).primPart
      let res := if ‖αBar‖ ≤ 1 then p else p.reverse
      res = m ∨ res = -m) := by
  dsimp only
  have hd : 1 ≤ d := le_trans hn₀ hn₀d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hnorm : ‖αBar‖ ≤ 1
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hnorm h)]
    exact kll_recovery_near_unit hm_prim hm_irr hm_deg hn₀ hn₀d hα_root hH1 hm_height hnorm hs
      (hα_approx.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
        (by positivity) (by linarith)))
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnorm)]
    have hgt1 : 1 < ‖αBar‖ := lt_of_not_ge hnorm
    have h2s_inv : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 / 16 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) ((sixteen_le_kllThreshold hd hH1).trans hs.le)
    have herr_small : ‖α - αBar‖ ≤ 1 / 3 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      calc ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (12 * (d : ℝ)) := hα_approx
        _ ≤ (1 / 16) / (12 * 1) := div_le_div₀ (by positivity) h2s_inv (by norm_num) (by linarith)
        _ ≤ 1 / 3 := by norm_num
    have hα_ge : 2 / 3 < ‖α‖ := by
      have hsub := norm_sub_norm_le αBar α; rw [norm_sub_rev] at hsub; linarith
    have hα_ne : α ≠ 0 := norm_pos_iff.mp (by linarith)
    have hαBar_ne : αBar ≠ 0 := norm_pos_iff.mp (by linarith)
    have hβ_approx : ‖α⁻¹ - αBar⁻¹‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ)) := by
      rw [show α⁻¹ - αBar⁻¹ = (αBar - α) / (α * αBar) by field_simp [hα_ne, hαBar_ne],
        norm_div, norm_mul, norm_sub_rev]
      calc ‖α - αBar‖ / (‖α‖ * ‖αBar‖)
          ≤ ((2 : ℝ) ^ (-(s : ℝ)) / (12 * (d : ℝ))) / (2 / 3) :=
            div_le_div₀ (by positivity) hα_approx (by norm_num) (by nlinarith)
        _ = (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ)) := by ring
    have hm0 := coeff_zero_ne_zero_of_irreducible_root hm_irr hα_root hα_ne
    obtain ⟨h1, h2, h3⟩ := kll_recovery_near_unit (isPrimitive_reverse hm_prim)
      (irreducible_reverse_rat hm_irr hm0)
      ((natDegree_reverse_of_coeff_zero_ne_zero hm0).trans hm_deg) hn₀ hn₀d
      (reverse_aeval_inv_eq_zero hα_root hα_ne) hH1
      ((polyHeight_reverse_map_le m).trans hm_height)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt1.le) hs hβ_approx
    refine ⟨h1, h2, fun z hz hshort ↦ ?_⟩
    rcases h3 z hz hshort with hp | hp
    · left; rw [hp, reverse_reverse_of_coeff_zero_ne_zero hm0]
    · right; rw [hp, Polynomial.reverse_neg, reverse_reverse_of_coeff_zero_ne_zero hm0]

end ReciprocalAndArbitrary

end Papers.arxiv_1008_3596
