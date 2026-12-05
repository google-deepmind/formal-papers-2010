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

public import Papers.arxiv_1008_3596.MiniPoly
public import Papers.arxiv_1008_3596.IntLLL

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Minimal Polynomial Recovery Complexity (Theorem 2)

Formalization of Theorem 2 of *Exact Bivariate Polynomial Factorization
in Q by Approximation of Roots* (`arXiv:1008.3596v1`, citing Kannan–Lenstra–Lovász):
rank-2 Gram prefix determinant bounds for the KLL lattice, precision-parameter bounds, per-degree
exact-integer LLL arithmetic and bit-length bounds, the full degree-loop minimal polynomial
recovery algorithm `kllMiniPolyRun`, the unconditional recovery and complexity theorem
`thm_minipoly` under standard Lean axioms, and a concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_1008_3596

open Polynomial ZLattice
open scoped Matrix

/-! ## Rank-2 Gram Determinant, Precision, and Per-Degree LLL Complexity Bounds -/

section KLLRank2Bounds

private lemma linearIndependent_colVec_kllRoundedMatrix (n s : ℕ) (αBar : ℂ) :
    LinearIndependent ℝ (kllRoundedMatrix n s αBar).colVec := by
  rw [kllRoundedMatrix_def]; exact linearIndependent_colVec_kllLatticeMatrix n _ _

private lemma kll_det_gramPrefix_le {n : ℕ} (reInt imInt : Fin (n + 1) → ℤ)
    (k : ℕ) (hk : k ≤ n + 1) :
    ((kllLatticeMatrix n reInt imInt).gramPrefix k hk).det ≤
      (1 + ∑ i : Fin k, reInt (Fin.castLE hk i) ^ 2) *
        (1 + ∑ i : Fin k, imInt (Fin.castLE hk i) ^ 2) := by
  let B := kllLatticeMatrix n reInt imInt
  let A : Matrix (Fin k) (Fin 2) ℤ := Matrix.of fun i j ↦
    if j = 0 then reInt (Fin.castLE hk i) else imInt (Fin.castLE hk i)
  have hgram : B.gramPrefix k hk = 1 + A * Aᵀ := by
    ext i j
    change (Bᵀ * B) (Fin.castLE hk i) (Fin.castLE hk j) =
      (1 + A * Aᵀ : Matrix (Fin k) (Fin k) ℤ) i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, A]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlt : ∑ x : Fin (n + 1), B x.castSucc.castSucc (Fin.castLE hk i) *
        B x.castSucc.castSucc (Fin.castLE hk j) = if i = j then 1 else 0 := by
      have hterm : ∀ x : Fin (n + 1), B x.castSucc.castSucc (Fin.castLE hk i) *
          B x.castSucc.castSucc (Fin.castLE hk j) =
          if x = Fin.castLE hk i then (if x = Fin.castLE hk j then 1 else 0) else 0 := fun x ↦ by
        have h1 : B x.castSucc.castSucc (Fin.castLE hk i) = if x = Fin.castLE hk i then 1 else 0 :=
          kllLatticeMatrix_apply_lt n reInt imInt x (Fin.castLE hk i)
        have h2 : B x.castSucc.castSucc (Fin.castLE hk j) = if x = Fin.castLE hk j then 1 else 0 :=
          kllLatticeMatrix_apply_lt n reInt imInt x (Fin.castLE hk j)
        rw [h1, h2]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h ↦ hij (Fin.castLE_injective hk h)
        simp [hij, hne]
    have hre1 : B (Fin.last (n + 1)).castSucc (Fin.castLE hk i) = reInt (Fin.castLE hk i) :=
      kllLatticeMatrix_apply_re n reInt imInt (Fin.castLE hk i)
    have hre2 : B (Fin.last (n + 1)).castSucc (Fin.castLE hk j) = reInt (Fin.castLE hk j) :=
      kllLatticeMatrix_apply_re n reInt imInt (Fin.castLE hk j)
    have him1 : B (Fin.last (n + 2)) (Fin.castLE hk i) = imInt (Fin.castLE hk i) :=
      kllLatticeMatrix_apply_im n reInt imInt (Fin.castLE hk i)
    have him2 : B (Fin.last (n + 2)) (Fin.castLE hk j) = imInt (Fin.castLE hk j) :=
      kllLatticeMatrix_apply_im n reInt imInt (Fin.castLE hk j)
    rw [hlt, hre1, hre2, him1, him2]; simp [add_assoc]
  change (B.gramPrefix k hk).det ≤ _
  rw [hgram, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, A, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  have hsq : ∀ x : Fin k, reInt (Fin.castLE hk x) * reInt (Fin.castLE hk x) =
      reInt (Fin.castLE hk x) ^ 2 := fun _ ↦ (sq _).symm
  have hsq2 : ∀ x : Fin k, imInt (Fin.castLE hk x) * imInt (Fin.castLE hk x) =
      imInt (Fin.castLE hk x) ^ 2 := fun _ ↦ (sq _).symm
  have hcross : (∑ x : Fin k, reInt (Fin.castLE hk x) * imInt (Fin.castLE hk x)) =
      (∑ x : Fin k, imInt (Fin.castLE hk x) * reInt (Fin.castLE hk x)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hsq, hsq2, ← hcross]
  nlinarith [sq_nonneg (∑ x : Fin k, reInt (Fin.castLE hk x) * imInt (Fin.castLE hk x))]

private lemma kllRound_natAbs_le {s : ℕ} {βBar : ℂ} (hβ : ‖βBar‖ ≤ 1) (i : ℕ) :
    (kllRoundRe s βBar i).natAbs ≤ 2 ^ s + 1 ∧ (kllRoundIm s βBar i).natAbs ≤ 2 ^ s + 1 := by
  set z : ℂ := (kllRoundRe s βBar i : ℂ) + (kllRoundIm s βBar i : ℂ) * Complex.I
  have herr : ‖z - Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i‖ ≤ 1 :=
    (kllRoundPow_err_le s βBar i).trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by norm_num))
  have hpow : ‖Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i‖ ≤ (2 : ℝ) ^ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hβ)
  have hzn : ‖z‖ ≤ ((2 ^ s + 1 : ℕ) : ℝ) := by
    have htri := norm_add_le (z - Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i)
      (Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i)
    rw [sub_add_cancel] at htri; push_cast; linarith
  have hre : |(kllRoundRe s βBar i : ℝ)| ≤ ‖z‖ := by
    simpa [z] using Complex.abs_re_le_norm z
  have him : |(kllRoundIm s βBar i : ℝ)| ≤ ‖z‖ := by
    simpa [z] using Complex.abs_im_le_norm z
  exact ⟨natAbs_le_of_cast_le (hre.trans hzn), natAbs_le_of_cast_le (him.trans hzn)⟩

private lemma kllPrecision_le {d : ℕ} {H : ℝ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    (kllPrecision d H : ℝ) ≤ 9 * (d : ℝ) * ((d : ℝ) + Real.log H) := by
  set s := kllPrecision d H
  have hs1 : 1 ≤ s := kllPrecision_pos d H
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hHpos : 0 < H := by linarith
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogd : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
  have hstep : Real.log ((2 : ℝ) ^ (s - 1)) ≤ Real.log (kllThreshold d H) :=
    Real.log_le_log (by positivity) (two_pow_kllPrecision_pred_le hH)
  rw [Real.log_pow, kllThreshold_def, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow (by positivity), Real.log_pow] at hstep
  have hrhs : ((d : ℝ) ^ 2 / 2) * Real.log 2 + ((3 * (d : ℝ) + 4) / 2) * Real.log ((d : ℝ) + 1) +
      ((2 * d : ℕ) : ℝ) * Real.log H ≤ 4 * (d : ℝ) ^ 2 + 2 * (d : ℝ) * Real.log H := by
    have h1 : ((d : ℝ) ^ 2 / 2) * Real.log 2 ≤ (d : ℝ) ^ 2 / 2 :=
      mul_le_of_le_one_right (by positivity) hlog2_le
    have h2 : ((3 * (d : ℝ) + 4) / 2) * Real.log ((d : ℝ) + 1) ≤
        ((3 * (d : ℝ) + 4) / 2) * (d : ℝ) := mul_le_mul_of_nonneg_left hlogd (by positivity)
    push_cast; nlinarith
  have hpred : ((s - 1 : ℕ) : ℝ) ≤ 8 * (d : ℝ) ^ 2 + 4 * (d : ℝ) * Real.log H := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (s - 1)]
  have hs_eq : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hs1]; push_cast; ring
  nlinarith

private lemma kll_intLLL_arith_combine {d n s swaps ops bits : ℕ} {H : ℝ}
    (hd : 1 ≤ d) (hnd : n ≤ d) (hH : 1 ≤ H)
    (hsR : (s : ℝ) ≤ 9 * (d : ℝ) * ((d : ℝ) + Real.log H))
    (hswaps_le : swaps ≤ 3 * (d + 1) * (2 * d + 4 * s + 6))
    (hops : ops ≤ (2 * swaps + (n + 1)) * ((n + 1) * (6 + 4 * (n + 3) + 6 * (n + 1)) + 6))
    (hbits_nat : bits ≤ (d + 5) * (3 * d + 4 * s + 10) + 1) :
    (ops : ℝ) ≤ 40000 * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) ∧
    (bits : ℝ) ≤ 300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hdlR : (1 : ℝ) ≤ (d : ℝ) + Real.log H := by linarith
  have hndR : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnd
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd2_dl : (d : ℝ) ≤ (d : ℝ) * ((d : ℝ) + Real.log H) := by nlinarith
  refine ⟨?_, ?_⟩
  · have hsw1 : (swaps : ℝ) ≤ 3 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4 * (s : ℝ) + 6) := by
      exact_mod_cast hswaps_le
    have hswR : (swaps : ℝ) ≤ 264 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
      have h1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
      have h2 : 2 * (d : ℝ) + 4 * (s : ℝ) + 6 ≤ 44 * (d : ℝ) * ((d : ℝ) + Real.log H) := by
        nlinarith
      have h3 : 3 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 4 * (s : ℝ) + 6) ≤
          3 * (2 * (d : ℝ)) * (44 * (d : ℝ) * ((d : ℝ) + Real.log H)) := by gcongr
      linarith
    have hopsR : (ops : ℝ) ≤
        (2 * (swaps : ℝ) + ((n : ℝ) + 1)) *
          (((n : ℝ) + 1) * (6 + 4 * ((n : ℝ) + 3) + 6 * ((n : ℝ) + 1)) + 6) := by
      exact_mod_cast hops
    have hfac1 : 2 * (swaps : ℝ) + ((n : ℝ) + 1) ≤
        530 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by nlinarith
    have hfac2 : ((n : ℝ) + 1) * (6 + 4 * ((n : ℝ) + 3) + 6 * ((n : ℝ) + 1)) + 6 ≤
        74 * (d : ℝ) ^ 2 := by
      have h1 : (n : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
      have h2 : 6 + 4 * ((n : ℝ) + 3) + 6 * ((n : ℝ) + 1) ≤ 34 * (d : ℝ) := by linarith
      have h3 : ((n : ℝ) + 1) * (6 + 4 * ((n : ℝ) + 3) + 6 * ((n : ℝ) + 1)) ≤
          (2 * (d : ℝ)) * (34 * (d : ℝ)) := by gcongr
      nlinarith
    have hmul := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    have hconst : (530 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H)) * (74 * (d : ℝ) ^ 2) ≤
        40000 * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) := by
      have : 0 ≤ (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) := by positivity
      linarith
    exact hopsR.trans (hmul.trans hconst)
  · have hbR : (bits : ℝ) ≤ ((d : ℝ) + 5) * (3 * (d : ℝ) + 4 * (s : ℝ) + 10) + 1 := by
      exact_mod_cast hbits_nat
    have h1 : (d : ℝ) + 5 ≤ 6 * (d : ℝ) := by linarith
    have h2 : 3 * (d : ℝ) + 4 * (s : ℝ) + 10 ≤ 49 * (d : ℝ) * ((d : ℝ) + Real.log H) := by
      nlinarith
    have h3 : ((d : ℝ) + 5) * (3 * (d : ℝ) + 4 * (s : ℝ) + 10) ≤
        (6 * (d : ℝ)) * (49 * (d : ℝ) * ((d : ℝ) + Real.log H)) := by gcongr
    have h4 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by nlinarith
    linarith

private lemma kll_intLLL_bounds {d n : ℕ} {H : ℝ} {βBar : ℂ}
    (hd : 1 ≤ d) (hnd : n ≤ d) (hH : 1 ≤ H) (hβ : ‖βBar‖ ≤ 1) :
    let s := kllPrecision d H
    let B := kllRoundedMatrix n s βBar
    let res := intLLL B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
    (res.ops : ℝ) ≤ 40000 * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) ∧
    (bitLength res.maxAbs : ℝ) ≤ 300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
  dsimp only
  set s := kllPrecision d H
  set B := kllRoundedMatrix n s βBar
  set res := intLLL B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
  obtain ⟨_, _, hsw_pot, hops, hmax⟩ :=
    intLLL_spec B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
  have hre_sq : ∀ i : Fin (n + 1), kllRoundRe s βBar i.1 ^ 2 ≤ ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 :=
    fun i ↦ by
    have h1 := (kllRound_natAbs_le (s := s) hβ i.1).1
    have h2 : (kllRoundRe s βBar i.1).natAbs ≤ 2 ^ (s + 1) := by
      have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num); rw [pow_succ]; omega
    have h3 : (kllRoundRe s βBar i.1).natAbs ^ 2 ≤ (2 ^ (s + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    rw [← Int.natAbs_sq]; exact_mod_cast h3
  have him_sq : ∀ i : Fin (n + 1), kllRoundIm s βBar i.1 ^ 2 ≤ ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 :=
    fun i ↦ by
    have h1 := (kllRound_natAbs_le (s := s) hβ i.1).2
    have h2 : (kllRoundIm s βBar i.1).natAbs ≤ 2 ^ (s + 1) := by
      have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num); rw [pow_succ]; omega
    have h3 : (kllRoundIm s βBar i.1).natAbs ^ 2 ≤ (2 ^ (s + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    rw [← Int.natAbs_sq]; exact_mod_cast h3
  have hpow1 : (1 : ℤ) ≤ ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast Nat.one_le_pow 2 (2 ^ (s + 1)) (Nat.pow_pos (by norm_num))
  have hdet_le : ∀ (k : ℕ) (hk : k ≤ n + 1),
      (B.gramPrefix k hk).det.toNat ≤ (d + 2) ^ 2 * 2 ^ (4 * s + 4) := fun k hk ↦ by
    have h1 : (B.gramPrefix k hk).det ≤
        (1 + ∑ i : Fin k, kllRoundRe s βBar (Fin.castLE hk i).1 ^ 2) *
          (1 + ∑ i : Fin k, kllRoundIm s βBar (Fin.castLE hk i).1 ^ 2) := by
      simpa [B, kllRoundedMatrix_def] using
        kll_det_gramPrefix_le (fun i : Fin (n + 1) ↦ kllRoundRe s βBar i.1)
          (fun i : Fin (n + 1) ↦ kllRoundIm s βBar i.1) k hk
    have hsum_re : 1 + ∑ i : Fin k, kllRoundRe s βBar (Fin.castLE hk i).1 ^ 2 ≤
        ((d + 2 : ℕ) : ℤ) * ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 := by
      have hle : ∑ i : Fin k, kllRoundRe s βBar (Fin.castLE hk i).1 ^ 2 ≤
          ∑ _i : Fin k, ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hre_sq (Fin.castLE hk i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hk_le : (k : ℤ) + 1 ≤ ((d + 2 : ℕ) : ℤ) := by omega
      nlinarith
    have hsum_im : 1 + ∑ i : Fin k, kllRoundIm s βBar (Fin.castLE hk i).1 ^ 2 ≤
        ((d + 2 : ℕ) : ℤ) * ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 := by
      have hle : ∑ i : Fin k, kllRoundIm s βBar (Fin.castLE hk i).1 ^ 2 ≤
          ∑ _i : Fin k, ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ him_sq (Fin.castLE hk i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hk_le : (k : ℤ) + 1 ≤ ((d + 2 : ℕ) : ℤ) := by omega
      nlinarith
    have hnn2 : 0 ≤ 1 + ∑ i : Fin k, kllRoundIm s βBar (Fin.castLE hk i).1 ^ 2 := by
      have := Finset.sum_nonneg (s := Finset.univ)
        (f := fun i : Fin k ↦ kllRoundIm s βBar (Fin.castLE hk i).1 ^ 2) (fun _ _ ↦ sq_nonneg _)
      omega
    have hprod : (B.gramPrefix k hk).det ≤ (((d + 2) ^ 2 * 2 ^ (4 * s + 4) : ℕ) : ℤ) := by
      calc (B.gramPrefix k hk).det
          ≤ (((d + 2 : ℕ) : ℤ) * ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2) *
              (((d + 2 : ℕ) : ℤ) * ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2) :=
            h1.trans (mul_le_mul hsum_re hsum_im hnn2 (by positivity))
        _ = (((d + 2) ^ 2 * 2 ^ (4 * s + 4) : ℕ) : ℤ) := by
            push_cast; rw [show 4 * s + 4 = (s + 1) * 4 by omega, pow_mul]; ring
    omega
  set M_d := max 1 (Finset.univ.sup fun l : Fin (n + 2) ↦
    (B.gramPrefix l.1 (Nat.le_of_lt_succ l.2)).det.toNat)
  set M_b := max 1 (Finset.univ.sup fun j : Fin (n + 1) ↦ ((Bᵀ * B) j j).toNat)
  have hMd_le : M_d ≤ (d + 2) ^ 2 * 2 ^ (4 * s + 4) := by
    refine max_le (Nat.mul_pos (by positivity) (by positivity)) ?_
    exact Finset.sup_le fun l _ ↦ hdet_le l.1 (Nat.le_of_lt_succ l.2)
  have hMb_le : M_b ≤ (d + 2) ^ 2 * 2 ^ (4 * s + 4) := by
    refine max_le (Nat.mul_pos (by positivity) (by positivity)) (Finset.sup_le fun j _ ↦ ?_)
    have hdiag : (Bᵀ * B) j j = 1 + kllRoundRe s βBar j.1 ^ 2 + kllRoundIm s βBar j.1 ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, kllRoundedMatrix_def]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlt : ∑ x : Fin (n + 1), kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
          (fun i ↦ kllRoundIm s βBar i.1) x.castSucc.castSucc j *
          kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
          (fun i ↦ kllRoundIm s βBar i.1) x.castSucc.castSucc j = 1 := by
        have ht : ∀ x : Fin (n + 1), kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
            (fun i ↦ kllRoundIm s βBar i.1) x.castSucc.castSucc j *
            kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
            (fun i ↦ kllRoundIm s βBar i.1) x.castSucc.castSucc j =
            if x = j then 1 else 0 := fun x ↦ by
          have h1 : kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
              (fun i ↦ kllRoundIm s βBar i.1) x.castSucc.castSucc j =
              if x = j then 1 else 0 := kllLatticeMatrix_apply_lt n _ _ x j
          rw [h1]; split_ifs <;> simp
        simp_rw [ht]; rw [Finset.sum_ite_eq']; simp
      have hre : kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
          (fun i ↦ kllRoundIm s βBar i.1) (Fin.last (n + 1)).castSucc j =
          kllRoundRe s βBar j.1 := kllLatticeMatrix_apply_re n _ _ j
      have him : kllLatticeMatrix n (fun i ↦ kllRoundRe s βBar i.1)
          (fun i ↦ kllRoundIm s βBar i.1) (Fin.last (n + 2)) j =
          kllRoundIm s βBar j.1 := kllLatticeMatrix_apply_im n _ _ j
      rw [hlt, hre, him]; ring
    have h1 := hre_sq j; have h2 := him_sq j
    have hle : (Bᵀ * B) j j ≤ (((d + 2) ^ 2 * 2 ^ (4 * s + 4) : ℕ) : ℤ) := by
      have hd2 : (3 : ℤ) ≤ ((d + 2 : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have h4 : (((2 ^ (s + 1) : ℕ) : ℤ) ^ 2) ≤ ((2 ^ (4 * s + 4) : ℕ) : ℤ) := by
        have : (2 ^ (s + 1)) ^ 2 ≤ 2 ^ (4 * s + 4) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hbound : (((d + 2) ^ 2 * 2 ^ (4 * s + 4) : ℕ) : ℤ) =
          ((d + 2 : ℕ) : ℤ) ^ 2 * ((2 ^ (4 * s + 4) : ℕ) : ℤ) := by push_cast; rfl
      rw [hdiag, hbound]; nlinarith
    omega
  have hd2_pow : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self (n := d + 1)
  have hd3_pow : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self (n := d + 2)
  have hbound_pow : (d + 2) ^ 2 * 2 ^ (4 * s + 4) ≤ 2 ^ (2 * d + 4 * s + 6) :=
    calc (d + 2) ^ 2 * 2 ^ (4 * s + 4) ≤ (2 ^ (d + 1)) ^ 2 * 2 ^ (4 * s + 4) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd2_pow 2)
      _ = 2 ^ (2 * d + 4 * s + 6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpot_pow : B.lllPotential ≤ 2 ^ ((d + 1) * (2 * d + 4 * s + 6)) := by
    calc B.lllPotential = ∏ j : Fin (n + 1), (B.gramPrefix (j.1 + 1) _).det.toNat := rfl
      _ ≤ ∏ _j : Fin (n + 1), 2 ^ (2 * d + 4 * s + 6) :=
            Finset.prod_le_prod fun j _ ↦
              (hdet_le (j.1 + 1) (Nat.succ_le_of_lt j.2)).trans hbound_pow
      _ = (2 ^ (2 * d + 4 * s + 6)) ^ (n + 1) := by simp
      _ = 2 ^ ((n + 1) * (2 * d + 4 * s + 6)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((d + 1) * (2 * d + 4 * s + 6)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hswaps_le : res.swaps ≤ 3 * (d + 1) * (2 * d + 4 * s + 6) := by
    have h54 : 2 ^ res.swaps * 27 ^ res.swaps ≤ 27 ^ res.swaps * B.lllPotential ^ 3 := by
      calc 2 ^ res.swaps * 27 ^ res.swaps = 54 ^ res.swaps := by rw [← mul_pow]; norm_num
        _ ≤ 64 ^ res.swaps := Nat.pow_le_pow_left (by norm_num) _
        _ = (4 ^ res.swaps) ^ 3 := by
          rw [show (64 : ℕ) = 4 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ (3 ^ res.swaps * B.lllPotential) ^ 3 := Nat.pow_le_pow_left hsw_pot 3
        _ = 27 ^ res.swaps * B.lllPotential ^ 3 := by
            rw [mul_pow, ← pow_mul, mul_comm res.swaps 3, pow_mul]; norm_num
    have h2sw : 2 ^ res.swaps ≤ 2 ^ (3 * (d + 1) * (2 * d + 4 * s + 6)) := by
      have h1 : 2 ^ res.swaps ≤ B.lllPotential ^ 3 :=
        Nat.le_of_mul_le_mul_right (by linarith) (pow_pos (by norm_num : 0 < 27) res.swaps)
      exact h1.trans ((Nat.pow_le_pow_left hpot_pow 3).trans_eq
        (by rw [← pow_mul]; congr 1; ring))
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2sw
  have hM_pow : 3 * (M_b + (n + 1) * M_d + 1) ≤ 2 ^ (3 * d + 4 * s + 10) := by
    have h1 : M_b + (n + 1) * M_d + 1 ≤ (d + 3) * ((d + 2) ^ 2 * 2 ^ (4 * s + 4)) := by
      have hpos : 1 ≤ (d + 2) ^ 2 * 2 ^ (4 * s + 4) := Nat.mul_pos (by positivity) (by positivity)
      have hn1 : (n + 1) * M_d ≤ (d + 1) * ((d + 2) ^ 2 * 2 ^ (4 * s + 4)) :=
        Nat.mul_le_mul (by omega) hMd_le
      nlinarith
    calc 3 * (M_b + (n + 1) * M_d + 1)
        ≤ 4 * ((d + 3) * ((d + 2) ^ 2 * 2 ^ (4 * s + 4))) := by nlinarith
      _ ≤ 2 ^ 2 * (2 ^ (d + 2) * ((2 ^ (d + 1)) ^ 2 * 2 ^ (4 * s + 4))) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hd3_pow
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd2_pow 2)))
      _ = 2 ^ (3 * d + 4 * s + 10) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hbits_nat : bitLength res.maxAbs ≤ (d + 5) * (3 * d + 4 * s + 10) + 1 := by
    rw [bitLength_def]
    refine Nat.add_le_add_right ?_ 1
    have hmax2 : res.maxAbs ≤ 2 ^ ((d + 5) * (3 * d + 4 * s + 10)) :=
      hmax.trans ((Nat.pow_le_pow_left hM_pow _).trans
        (by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_right _ (by omega))))
    exact (Nat.log_mono_right hmax2).trans_eq (Nat.log_pow (by norm_num : 1 < 2) _)
  exact kll_intLLL_arith_combine hd hnd hH (kllPrecision_le hd hH) hswaps_le hops hbits_nat

end KLLRank2Bounds

/-! ## Full KLL Minimal Polynomial Recovery Algorithm and Theorem 2 -/

section Theorem2

/-- Output of the Kannan–Lenstra–Lovász minimal polynomial recovery algorithm (`kllMiniPolyRun`),
recording the recovered polynomial, stopping degree, exact integer arithmetic operation count,
maximum integer magnitude touched, and binary bit-length bound. -/
structure KLLMiniPolyResult where
  /-- Integer polynomial produced at the stopping degree (reversed if `1 < ‖αBar‖`). -/
  poly : ℤ[X]
  /-- Degree `n` at which the short-vector stopping criterion succeeded. -/
  stopDeg : ℕ
  /-- Total integer `+`, `-`, `*`, `/` arithmetic operations executed across degrees `1..n`. -/
  totalOps : ℕ
  /-- Maximum `Int.natAbs` over all integer operands and results touched across degrees `1..n`. -/
  maxAbs : ℕ
  /-- Binary bit-length `bitLength maxAbs` of the largest integer touched. -/
  maxBits : ℕ

private noncomputable def kllDegreeLoop (d s : ℕ) (H : ℝ) (αBar βBar : ℂ) :
    ℕ → ℕ → ℕ → ℕ → KLLMiniPolyResult
  | 0, n, opsAcc, maxAcc => ⟨0, n, opsAcc, maxAcc, bitLength maxAcc⟩
  | fuel + 1, n, opsAcc, maxAcc =>
    let B := kllRoundedMatrix n s βBar
    let res := intLLL B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
    let ops' := opsAcc + res.ops
    let max' := max maxAcc res.maxAbs
    if ‖res.B.colVec 0‖ ≤ kllNormBound d H then
      let p : ℤ[X] := ∑ i : Fin (n + 1), Polynomial.monomial i.1 (res.B ⟨i.1, by omega⟩ 0)
      let out := if ‖αBar‖ ≤ 1 then p else p.reverse
      ⟨out, n, ops', max', bitLength max'⟩
    else kllDegreeLoop d s H αBar βBar fuel (n + 1) ops' max'

/-- Full Kannan–Lenstra–Lovász minimal polynomial recovery algorithm running exact-integer LLL
(`intLLL`) on `kllRoundedMatrix n (kllPrecision d H) βBar` for `n = 1, 2, ..., d`, stopping at the
first degree whose reduced first basis vector has norm `≤ kllNormBound d H`. -/
noncomputable def kllMiniPolyRun (d : ℕ) (H : ℝ) (αBar : ℂ) : KLLMiniPolyResult :=
  let s := kllPrecision d H
  let βBar : ℂ := if ‖αBar‖ ≤ 1 then αBar else αBar⁻¹
  kllDegreeLoop d s H αBar βBar d 1 0 1

private lemma kll_near_unit_poly_norm_le {d n₀ s : ℕ} {H : ℝ} {β βBar : ℂ} {m' : ℤ[X]}
    (hm'_deg : m'.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d)
    (hβ_root : m'.aeval β = 0) (hH1 : 1 ≤ H)
    (hm'_h : polyHeight (m'.map (Int.castRingHom ℝ)) ≤ H) (hβBar : ‖βBar‖ ≤ 1)
    (hs : kllThreshold d H < (2 : ℝ) ^ s)
    (hβ_approx : ‖β - βBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ))) :
    ‖∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) • (kllRoundedMatrix n₀ s βBar).colVec i‖ ≤
      ((n₀ + 1 : ℕ) : ℝ) * H := by
  have hd : 1 ≤ d := hn₀.trans hn₀d
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ s := (sixteen_le_kllThreshold hd hH1).trans hs.le
  have h2s_inv : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) h16
  have hβ_le : ‖β‖ ≤ 1 + 1 / (128 * (d : ℝ)) := by
    have htri := norm_add_le (β - βBar) βBar; rw [sub_add_cancel] at htri
    have hstep : (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ)) ≤ 1 / (128 * (d : ℝ)) := by
      rw [show (1 : ℝ) / (128 * (d : ℝ)) = (1 / 16) / (8 * (d : ℝ)) by ring]
      exact div_le_div_of_nonneg_right h2s_inv (by positivity)
    linarith
  have hpow2 : (1 + 1 / (128 * (d : ℝ))) ^ d ≤ 2 := by
    have hexp := Real.add_one_le_exp (1 / (128 * (d : ℝ)))
    calc (1 + 1 / (128 * (d : ℝ))) ^ d ≤ (Real.exp (1 / (128 * (d : ℝ)))) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = Real.exp ((d : ℝ) * (1 / (128 * (d : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 128) := by congr 1; field_simp
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 2 := by
          refine (sq_le_sq₀ (Real.exp_nonneg _) (by norm_num)).mp ?_
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  have herr : ∀ i : Fin (n₀ + 1),
      ‖((kllRoundRe s βBar i.1 : ℂ) + (kllRoundIm s βBar i.1 : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * β ^ i.1‖ ≤ 1 := fun i ↦ by
    have hrnd : ‖((kllRoundRe s βBar i.1 : ℂ) + (kllRoundIm s βBar i.1 : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i.1‖ ≤ 3 / 4 :=
      (kllRoundPow_err_le s βBar i.1).trans (by
        refine (sq_le_sq₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)).mp ?_
        rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num)
    have hdiff : ‖β ^ i.1 - βBar ^ i.1‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / 4 := by
      have hgeom : β ^ i.1 - βBar ^ i.1 =
          (β - βBar) * ∑ k ∈ Finset.range i.1, β ^ k * βBar ^ (i.1 - 1 - k) := by
        have h := geom_sum₂_mul β βBar i.1; rw [mul_comm] at h; exact h.symm
      rw [hgeom, norm_mul]
      have hsum : ‖∑ k ∈ Finset.range i.1, β ^ k * βBar ^ (i.1 - 1 - k)‖ ≤ 2 * (d : ℝ) := by
        calc ‖∑ k ∈ Finset.range i.1, β ^ k * βBar ^ (i.1 - 1 - k)‖
            ≤ ∑ k ∈ Finset.range i.1, ‖β ^ k * βBar ^ (i.1 - 1 - k)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range i.1, (2 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
              rw [norm_mul, norm_pow, norm_pow]
              have hk' : k ≤ d := by rw [Finset.mem_range] at hk; omega
              have h1 : ‖β‖ ^ k ≤ 2 := (pow_le_pow_left₀ (norm_nonneg _) hβ_le k).trans
                ((pow_le_pow_right₀
                  (by linarith [show (0 : ℝ) ≤ 1 / (128 * (d : ℝ)) by positivity])
                  hk').trans hpow2)
              exact (mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (norm_nonneg _) hβBar)).trans h1
          _ = (i.1 : ℝ) * 2 := by simp
          _ ≤ 2 * (d : ℝ) := by
              have : (i.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : i.1 ≤ d)
              linarith
      exact (mul_le_mul hβ_approx hsum (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp; ring)
    have hsplit : ((kllRoundRe s βBar i.1 : ℂ) + (kllRoundIm s βBar i.1 : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * β ^ i.1 =
        (((kllRoundRe s βBar i.1 : ℂ) + (kllRoundIm s βBar i.1 : ℂ) * Complex.I) -
          Complex.ofReal ((2 : ℝ) ^ s) * βBar ^ i.1) -
        Complex.ofReal ((2 : ℝ) ^ s) * (β ^ i.1 - βBar ^ i.1) := by ring
    rw [hsplit]
    have h2 : ‖Complex.ofReal ((2 : ℝ) ^ s) * (β ^ i.1 - βBar ^ i.1)‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (2 : ℝ) ^ s * ‖β ^ i.1 - βBar ^ i.1‖
          ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ (-(s : ℝ)) / 4) := by gcongr
        _ = 1 / 4 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
    exact (norm_sub_le _ _).trans (by linarith)
  set B := kllRoundedMatrix n₀ s βBar
  have hm_c : ∀ k, |(m'.coeff k : ℝ)| ≤ H := fun k ↦ by
    have := abs_coeff_le_polyHeight (m'.map (Int.castRingHom ℝ)) k
    simpa [Polynomial.coeff_map] using this.trans hm'_h
  have hroot : ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℂ) * β ^ i.1 = 0 := by
    have h1 := hβ_root
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hm'_deg,
      ← Fin.sum_univ_eq_sum_range] at h1
    simpa using h1
  set w := ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) • B.colVec i
  set wRe : ℝ := ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) * (kllRoundRe s βBar i.1 : ℝ)
  set wIm : ℝ := ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) * (kllRoundIm s βBar i.1 : ℝ)
  have hnorm_sq : ‖w‖ ^ 2 = (∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) ^ 2) + (wRe ^ 2 + wIm ^ 2) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hcoord : ∀ a : Fin (n₀ + 3),
        w a = ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) * (B a i : ℝ) := fun a ↦ by
      simp [w, Matrix.colVec_apply]
    have hhead : ∑ x : Fin (n₀ + 1), ‖w x.castSucc.castSucc‖ ^ 2 =
        ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [hcoord x.castSucc.castSucc]
        have h1 : ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) *
            (B x.castSucc.castSucc i : ℝ) = (m'.coeff x.1 : ℝ) := by
          have ht : ∀ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) * (B x.castSucc.castSucc i : ℝ) =
              if x = i then (m'.coeff i.1 : ℝ) else 0 := fun i ↦ by
            have hBentry : B x.castSucc.castSucc i = if x = i then 1 else 0 := by
              simp only [B, kllRoundedMatrix_def]; exact kllLatticeMatrix_apply_lt n₀ _ _ x i
            rw [hBentry]; split_ifs <;> simp
          simp_rw [ht]; rw [Finset.sum_ite_eq]; simp
        rw [h1, Real.norm_eq_abs, sq_abs]
    have hre : ‖w (Fin.last (n₀ + 1)).castSucc‖ ^ 2 = wRe ^ 2 := by
      rw [hcoord, Real.norm_eq_abs, sq_abs]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hBentry : B (Fin.last (n₀ + 1)).castSucc i = kllRoundRe s βBar i.1 := by
          simp only [B, kllRoundedMatrix_def]; exact kllLatticeMatrix_apply_re n₀ _ _ i
        rw [hBentry]
    have him : ‖w (Fin.last (n₀ + 2))‖ ^ 2 = wIm ^ 2 := by
      rw [hcoord, Real.norm_eq_abs, sq_abs]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hBentry : B (Fin.last (n₀ + 2)) i = kllRoundIm s βBar i.1 := by
          simp only [B, kllRoundedMatrix_def]; exact kllLatticeMatrix_apply_im n₀ _ _ i
        rw [hBentry]
    rw [hhead, hre, him]; ring
  have hw_tail : ‖(wRe : ℂ) + (wIm : ℂ) * Complex.I‖ ≤ (n₀ : ℝ) * H := by
    have hall : (wRe : ℂ) + (wIm : ℂ) * Complex.I = ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℂ) *
        (((kllRoundRe s βBar i.1 : ℂ) + (kllRoundIm s βBar i.1 : ℂ) * Complex.I) -
          Complex.ofReal ((2 : ℝ) ^ s) * β ^ i.1) := by
      rw [← sub_zero ((wRe : ℂ) + (wIm : ℂ) * Complex.I),
        ← show Complex.ofReal ((2 : ℝ) ^ s) * ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℂ) * β ^ i.1 =
          0 by rw [hroot, mul_zero]]
      simp only [wRe, wIm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h0 : ((kllRoundRe s βBar 0 : ℂ) + (kllRoundIm s βBar 0 : ℂ) * Complex.I) -
        Complex.ofReal ((2 : ℝ) ^ s) * β ^ 0 = 0 := by simp [kllRoundRe_zero, kllRoundIm_zero]
    rw [hall, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n₀ + 1))),
      show (0 : Fin (n₀ + 1)).1 = 0 from rfl, h0, mul_zero, zero_add]
    calc ‖∑ i ∈ Finset.univ.erase (0 : Fin (n₀ + 1)), _‖
        ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (n₀ + 1)), H := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_intCast]
            exact (mul_le_mul (by exact_mod_cast hm_c i.1) (herr i)
              (norm_nonneg _) (by linarith)).trans_eq (mul_one H))
      _ = (n₀ : ℝ) * H := by simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n₀ + 1)))]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm_sq]
  have hhead : ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) ^ 2 ≤ (n₀ + 1 : ℝ) * H ^ 2 := by
    calc ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) ^ 2 ≤ ∑ _i : Fin (n₀ + 1), H ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_c i.1) 2
      _ = (n₀ + 1 : ℝ) * H ^ 2 := by simp
  have htail : wRe ^ 2 + wIm ^ 2 ≤ ((n₀ : ℝ) * H) ^ 2 := by
    rw [show wRe ^ 2 + wIm ^ 2 = ‖(wRe : ℂ) + (wIm : ℂ) * Complex.I‖ ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_tail 2
  push_cast; nlinarith [sq_nonneg H, Nat.cast_nonneg (α := ℝ) n₀]

private lemma kll_near_unit_any_reduced_le {d n₀ s : ℕ} {H : ℝ} {β βBar : ℂ} {m' : ℤ[X]}
    (hm' : m' ≠ 0) (hm'_deg : m'.natDegree = n₀) (hn₀ : 1 ≤ n₀) (hn₀d : n₀ ≤ d)
    (hβ_root : m'.aeval β = 0) (hH1 : 1 ≤ H)
    (hm'_h : polyHeight (m'.map (Int.castRingHom ℝ)) ≤ H) (hβBar : ‖βBar‖ ≤ 1)
    (hs : kllThreshold d H < (2 : ℝ) ^ s)
    (hβ_approx : ‖β - βBar‖ ≤ (2 : ℝ) ^ (-(s : ℝ)) / (8 * (d : ℝ)))
    (U : GL (Fin (n₀ + 1)) ℤ)
    (hred : IsLovaszReduced (3 / 4)
      ((kllRoundedMatrix n₀ s βBar) * (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec) :
    ‖((kllRoundedMatrix n₀ s βBar) *
      (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H := by
  set B := kllRoundedMatrix n₀ s βBar
  have hB : LinearIndependent ℝ B.colVec := linearIndependent_colVec_kllRoundedMatrix n₀ s βBar
  have hw := kll_near_unit_poly_norm_le hm'_deg hn₀ hn₀d hβ_root hH1 hm'_h hβBar hs hβ_approx
  let UM : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ := U
  let Uinv : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ := (U⁻¹ : GL (Fin (n₀ + 1)) ℤ)
  let z : Fin (n₀ + 1) → ℤ := Uinv *ᵥ (fun i : Fin (n₀ + 1) ↦ m'.coeff i.1)
  have hz_ne : z ≠ 0 := fun hz0 ↦ hm' <| by
    have hmul : (UM *ᵥ z) ⟨n₀, Nat.lt_succ_self n₀⟩ = 0 := by rw [hz0]; simp
    have hid : UM *ᵥ z = fun i : Fin (n₀ + 1) ↦ m'.coeff i.1 := by
      simp [z, UM, Uinv, Matrix.mulVec_mulVec]
    have hc : m'.coeff n₀ = 0 := by simpa [hid] using hmul
    rwa [← hm'_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at hc
  have hlin : ∑ j : Fin (n₀ + 1), (z j : ℝ) • (B * UM).colVec j =
      ∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) • B.colVec i := by
    simp_rw [Matrix.colVec_mul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    have h1 : ∑ j : Fin (n₀ + 1), UM i j * z j = m'.coeff i.1 := by
      have hid : (UM *ᵥ z) i = m'.coeff i.1 := by simp [z, UM, Uinv, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using hid
    have : (∑ j : Fin (n₀ + 1), UM i j * z j : ℝ) = (m'.coeff i.1 : ℝ) := by exact_mod_cast h1
    simpa [mul_comm] using this
  have hfirst := hred.first_norm_le (by norm_num) (by norm_num)
    (Matrix.linearIndependent_colVec_mul_gl hB U) (Nat.succ_pos n₀) hz_ne
  rw [lovaszApproxBase_three_fourths, hlin] at hfirst
  have h2pow : (2 : ℝ) ^ ((((n₀ + 1) - 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    simp only [Nat.add_sub_cancel]
    have hnd : (n₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn₀d
    linarith
  have hn₀R : ((n₀ + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn₀d
  calc ‖(B * UM).colVec 0‖
      ≤ (2 : ℝ) ^ ((((n₀ + 1) - 1 : ℕ) : ℝ) / 2) *
          ‖∑ i : Fin (n₀ + 1), (m'.coeff i.1 : ℝ) • B.colVec i‖ := hfirst
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (((n₀ + 1 : ℕ) : ℝ) * H) :=
          mul_le_mul h2pow hw (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (((d : ℝ) + 1) * H) := by gcongr
    _ = kllNormBound d H := by rw [kllNormBound_def]; ring

private lemma primPart_reverse_eq_of_isPrimitive {p : ℤ[X]} (hp : p ≠ 0)
    (hprim : p.primPart.reverse.IsPrimitive) : p.reverse.primPart = p.primPart.reverse := by
  have hfac : p.reverse = Polynomial.C p.content * p.primPart.reverse := by
    conv_lhs => rw [p.eq_C_content_mul_primPart]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
  have hc_ne : p.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hp
  have hC_ne : Polynomial.C p.content ≠ (0 : ℤ[X]) := Polynomial.C_ne_zero.mpr hc_ne
  have hpr_ne : p.primPart.reverse ≠ 0 := hprim.ne_zero
  have hC_prim : (Polynomial.C p.content).primPart = 1 := by
    have hnorm : normalize p.content = p.content := by
      rw [Polynomial.content]; exact Finset.normalize_gcd
    have hc_eq : (Polynomial.C p.content).content = p.content := by
      rw [Polynomial.content_C, hnorm]
    have hmul := (Polynomial.C p.content).eq_C_content_mul_primPart
    rw [hc_eq] at hmul
    exact mul_left_cancel₀ hC_ne (hmul.symm.trans (mul_one _).symm)
  rw [hfac, Polynomial.primPart_mul (mul_ne_zero hC_ne hpr_ne), hC_prim, one_mul, hprim.primPart_eq]

/-- **Theorem 2 (Kannan–Lenstra–Lovász minimal polynomial recovery and
arithmetic/bit-complexity bound)**:
Given an algebraic number `α : ℂ` with primitive irreducible minimal polynomial `m : ℤ[X]` of
degree `n₀` (`1 ≤ n₀ ≤ d`) and height `≤ H` (`1 ≤ H`), and an approximation `αBar : ℂ` satisfying
`‖α - αBar‖ ≤ 2^(-s) / (12 d)` where `s = kllPrecision d H` is the smallest positive integer with
`2^s > 2^(d^2/2) (d + 1)^((3d + 4)/2) H^(2d)`, running exact-integer LLL (`kllMiniPolyRun d H αBar`)
recovers `±m` at stopping degree `n₀` in `O(n₀ · d⁴ · (d + log H))` exact-integer arithmetic
operations on integers of binary bit-length `O(d² · (d + log H))`. -/
theorem thm_minipoly :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {d n₀ : ℕ} {H : ℝ} {α αBar : ℂ} {m : ℤ[X]},
        m.IsPrimitive → Irreducible (m.map (Int.castRingHom ℚ)) → m.natDegree = n₀ →
        1 ≤ n₀ → n₀ ≤ d → m.aeval α = 0 → 1 ≤ H →
        polyHeight (m.map (Int.castRingHom ℝ)) ≤ H →
        ‖α - αBar‖ ≤ (2 : ℝ) ^ (-(kllPrecision d H : ℝ)) / (12 * (d : ℝ)) →
        let res := kllMiniPolyRun d H αBar
        (res.poly.primPart = m ∨ res.poly.primPart = -m) ∧
        res.stopDeg = n₀ ∧
        (res.totalOps : ℝ) ≤ C₁ * (n₀ : ℝ) * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) ∧
        (res.maxBits : ℝ) ≤ C₂ * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
  refine ⟨40000, 300, by norm_num, by norm_num, ?_⟩
  intro d n₀ H α αBar m hm_prim hm_irr hm_deg hn₀ hn₀d hα_root hH1 hm_height hα_approx
  dsimp only
  set s := kllPrecision d H
  set βBar : ℂ := if ‖αBar‖ ≤ 1 then αBar else αBar⁻¹
  have hd : 1 ≤ d := hn₀.trans hn₀d
  have hs : kllThreshold d H < (2 : ℝ) ^ s := kllThreshold_lt_two_pow_kllPrecision d H
  have hβBar_le : ‖βBar‖ ≤ 1 := by
    dsimp only [βBar]; split_ifs with h
    · exact h
    · rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  obtain ⟨hno_short, _, hrecover⟩ := kll_minpoly_recovery_arbitrary hm_prim hm_irr hm_deg hn₀ hn₀d
    hα_root hH1 hm_height hs hα_approx
  have hcol_extract : ∀ (n : ℕ) (U : GL (Fin (n + 1)) ℤ),
      let B := kllRoundedMatrix n s βBar
      let UM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := U
      let z : Fin (n + 1) → ℤ := fun i ↦ (B * UM) ⟨i.1, by omega⟩ 0
      z ≠ 0 ∧ (B * UM).colVec 0 = ∑ i : Fin (n + 1), (z i : ℝ) • B.colVec i := by
    intro n U B UM z
    have hz_eq : ∀ i : Fin (n + 1), z i = UM i 0 := fun i ↦ by
      change ∑ j : Fin (n + 1), B ⟨i.1, by omega⟩ j * UM j 0 = _
      have ht : ∀ j : Fin (n + 1), B ⟨i.1, by omega⟩ j * UM j 0 =
          if i = j then UM j 0 else 0 := fun j ↦ by
        have hBentry : B ⟨i.1, by omega⟩ j = if i = j then 1 else 0 := by
          simp only [B, kllRoundedMatrix_def]; exact kllLatticeMatrix_apply_lt n _ _ i j
        rw [hBentry]; split_ifs <;> simp
      simp_rw [ht]; rw [Finset.sum_ite_eq]; simp
    refine ⟨fun hz0 ↦ ?_, ?_⟩
    · let Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (U⁻¹ : GL (Fin (n + 1)) ℤ)
      have h1 : (Uinv * UM) 0 0 = 1 := by simp [Uinv, UM]
      have h0 : ∑ i : Fin (n + 1), Uinv 0 i * UM i 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← hz_eq i, show z i = 0 from congrFun hz0 i, mul_zero]
      rw [Matrix.mul_apply] at h1; exact one_ne_zero (h1.symm.trans h0)
    · rw [Matrix.colVec_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
  have hstop_at_n0 : ∀ (U : GL (Fin (n₀ + 1)) ℤ),
      IsLovaszReduced (3 / 4)
        ((kllRoundedMatrix n₀ s βBar) * (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec →
      ‖((kllRoundedMatrix n₀ s βBar) *
        (U : Matrix (Fin (n₀ + 1)) (Fin (n₀ + 1)) ℤ)).colVec 0‖ ≤ kllNormBound d H := by
    intro U hred
    have hm_ne : m ≠ 0 := fun h ↦ hm_irr.ne_zero (by simp [h])
    by_cases hnorm : ‖αBar‖ ≤ 1
    · have hβ_eq : βBar = αBar := ite_eq_left_iff.mpr fun h ↦ absurd hnorm h
      rw [hβ_eq] at hred ⊢
      exact kll_near_unit_any_reduced_le hm_ne hm_deg hn₀ hn₀d hα_root hH1 hm_height hnorm hs
        (hα_approx.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
          (by positivity) (by linarith [show (0 : ℝ) < (d : ℝ) by positivity]))) U hred
    · have hβ_eq : βBar = αBar⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h hnorm
      rw [hβ_eq] at hred ⊢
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
      have hm0 : m.coeff 0 ≠ 0 := by
        intro hc0
        have hX : Polynomial.X ∣ m.map (Int.castRingHom ℚ) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, hc0, map_zero]
        obtain ⟨q, hq⟩ := hX
        rcases hm_irr.isUnit_or_isUnit hq with hu | hu
        · exact Polynomial.not_isUnit_X hu
        · have hq0 : q ≠ 0 := hu.ne_zero
          have hdq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hα0 : α * (q.map (Rat.castHom ℂ)).eval α = 0 := by
            have h1 := congrArg (fun p : ℚ[X] ↦ (p.map (Rat.castHom ℂ)).eval α) hq
            have hcomp : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := by
              ext; simp
            rw [Polynomial.map_map, hcomp, Polynomial.eval_map, ← Polynomial.aeval_def, hα_root,
              Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at h1
            exact h1.symm
          have hqα : (q.map (Rat.castHom ℂ)).eval α = 0 := (mul_eq_zero.mp hα0).resolve_left hα_ne
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdq
          rw [← hc, Polynomial.map_C, Polynomial.eval_C] at hqα
          exact hq0 (by rw [← hc, show c = 0 from Rat.cast_eq_zero.mp hqα, map_zero])
      have hrev_deg : m.reverse.natDegree = n₀ := by
        have hle : m.reverse.natDegree ≤ m.natDegree :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            rw [Polynomial.coeff_reverse,
              show Polynomial.revAt m.natDegree k = k from
                Polynomial.revAt_eq_self_of_lt hk]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hk
        have hge : m.natDegree ≤ m.reverse.natDegree := Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]; exact hm0)
        omega
      have hrev_ne : m.reverse ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hrev_deg; omega
      have hrev_h : polyHeight (m.reverse.map (Int.castRingHom ℝ)) ≤ H := by
        rw [polyHeight_def]
        refine Finset.sup'_le _ _ fun k _ ↦ ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_reverse]
        have h := abs_coeff_le_polyHeight (m.map (Int.castRingHom ℝ))
          (Polynomial.revAt m.natDegree k)
        rw [Polynomial.coeff_map] at h; exact h.trans hm_height
      exact kll_near_unit_any_reduced_le hrev_ne hrev_deg hn₀ hn₀d
        (reverse_aeval_inv_eq_zero hα_root hα_ne) hH1 hrev_h
        (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt1.le) hs hβ_approx U hred
  have hloop : ∀ (fuel n opsAcc maxAcc : ℕ), 1 ≤ n → n ≤ n₀ → n₀ - n < fuel →
      (opsAcc : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (40000 * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H)) →
      (bitLength maxAcc : ℝ) ≤ 300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) →
      let res := kllDegreeLoop d s H αBar βBar fuel n opsAcc maxAcc
      (res.poly.primPart = m ∨ res.poly.primPart = -m) ∧
      res.stopDeg = n₀ ∧
      (res.totalOps : ℝ) ≤ 40000 * (n₀ : ℝ) * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H) ∧
      (res.maxBits : ℝ) ≤ 300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro n opsAcc maxAcc hn hnn0 hfuel hopsAcc hmaxAcc
      dsimp only [kllDegreeLoop]
      set B := kllRoundedMatrix n s βBar
      set lll := intLLL B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
      obtain ⟨⟨U, hU⟩, hred, _, _, _⟩ :=
        intLLL_spec B (linearIndependent_colVec_kllRoundedMatrix n s βBar)
      obtain ⟨hstep_ops, hstep_bits⟩ := kll_intLLL_bounds hd (hnn0.trans hn₀d) hH1 hβBar_le
      have hmax'_bits : (bitLength (max maxAcc lll.maxAbs) : ℝ) ≤
          300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
        rcases le_total maxAcc lll.maxAbs with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      have hops'_le : ((opsAcc + lll.ops : ℕ) : ℝ) ≤
          (n : ℝ) * (40000 * (d : ℝ) ^ 4 * ((d : ℝ) + Real.log H)) := by
        have hnm1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; push_cast; ring
        push_cast; nlinarith
      by_cases hlt : n < n₀
      · have hgt : kllNormBound d H < ‖lll.B.colVec 0‖ := by
          obtain ⟨hz_ne, hcol⟩ := hcol_extract n U
          rw [hU, hcol]; exact hno_short n hn hlt _ hz_ne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
        exact ih (n + 1) (opsAcc + lll.ops) (max maxAcc lll.maxAbs) (by omega) hlt (by omega)
          (by simpa using hops'_le) hmax'_bits
      · have hneq : n = n₀ := by omega
        subst hneq
        have hshort : ‖lll.B.colVec 0‖ ≤ kllNormBound d H := by
          rw [hU]; exact hstop_at_n0 U (hU ▸ hred)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hshort h]
        obtain ⟨hz_ne, hcol⟩ := hcol_extract n U
        have hz_ne' : (fun i : Fin (n + 1) ↦ lll.B ⟨i.1, by omega⟩ 0) ≠ 0 := by rwa [hU]
        have hshort_sum : ‖∑ i : Fin (n + 1),
            ((lll.B ⟨i.1, by omega⟩ 0 : ℤ) : ℝ) • B.colVec i‖ ≤ kllNormBound d H := by
          rw [hU] at hshort ⊢; rwa [← hcol]
        have hrec := hrecover (fun i ↦ lll.B ⟨i.1, by omega⟩ 0) hz_ne' hshort_sum
        refine ⟨?_, rfl, by linarith, hmax'_bits⟩
        set rawP : ℤ[X] := ∑ i : Fin (n + 1), Polynomial.monomial i.1 (lll.B ⟨i.1, by omega⟩ 0)
        by_cases hnorm : ‖αBar‖ ≤ 1
        · simpa [hnorm] using hrec
        · simp only [hnorm, ↓reduceIte] at hrec ⊢
          have hraw_ne : rawP ≠ 0 := by
            intro h0; apply hz_ne'; ext i
            have hcoeff : rawP.coeff i.1 = 0 := by rw [h0, Polynomial.coeff_zero]
            have hsum : rawP.coeff i.1 = lll.B ⟨i.1, by omega⟩ 0 := by
              have h1 := map_sum (Polynomial.lcoeff ℤ i.1)
                (fun j : Fin (n + 1) ↦ Polynomial.monomial j.1 (lll.B ⟨j.1, by omega⟩ 0))
                Finset.univ
              simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
                Finsupp.single_apply] at h1
              rw [show rawP.coeff i.1 = ∑ j : Fin (n + 1),
                  if j.1 = i.1 then lll.B ⟨j.1, by omega⟩ 0 else 0 from h1,
                Finset.sum_eq_single i
                  (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hji))
                  (fun h ↦ absurd (Finset.mem_univ i) h),
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact hsum.symm.trans hcoeff
          have hprim_rev : rawP.primPart.reverse.IsPrimitive := by
            rcases hrec with h | h
            · rw [h]; exact hm_prim
            · rw [h]; rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
              intro r hr
              exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hm_prim r
                (by simpa using dvd_neg.mp hr)
          rwa [primPart_reverse_eq_of_isPrimitive hraw_ne hprim_rev]
  have hbit1 : (bitLength 1 : ℝ) ≤ 300 * (d : ℝ) ^ 2 * ((d : ℝ) + Real.log H) := by
    have : bitLength 1 = 1 := by simp [bitLength_def]
    rw [this]; push_cast
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
    nlinarith
  exact hloop d 1 0 1 le_rfl hn₀ (by omega) (by simp) hbit1

/-- Concrete non-vacuity witness for `thm_minipoly` with `α = √2`, `m = X² - 2`, `d = 2`, `H = 2`,
and exact approximation `αBar = √2`. -/
theorem thm_minipoly_witness :
    let m : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C 2
    let α : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    m.IsPrimitive ∧ Irreducible (m.map (Int.castRingHom ℚ)) ∧ m.natDegree = 2 ∧
    1 ≤ 2 ∧ 2 ≤ 2 ∧ m.aeval α = 0 ∧ (1 : ℝ) ≤ 2 ∧
    polyHeight (m.map (Int.castRingHom ℝ)) ≤ 2 ∧
    ‖α - α‖ ≤ (2 : ℝ) ^ (-(kllPrecision 2 2 : ℝ)) / (12 * (2 : ℝ)) := by
  dsimp only
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (2 : ℤ)).natDegree = 2 := by compute_degree!
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (2 : ℤ)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; simp
  refine ⟨hmonic.isPrimitive, ?_, hdeg, by omega, le_rfl, ?_, by norm_num, ?_, ?_⟩
  · have hq : (Polynomial.X ^ 2 - Polynomial.C (2 : ℤ)).map (Int.castRingHom ℚ) =
        Polynomial.X ^ 2 - 2 := by simp
    rw [hq]
    set p : ℚ[X] := Polynomial.X ^ 2 - 2
    have hdegQ : p.natDegree = 2 := by dsimp [p]; compute_degree!
    have hp0 : p ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp0)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegQ]
    by_cases ha1 : a.natDegree = 0
    · left; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp ha1
      rw [← hc]; exact Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr fun h ↦ ha0 (by rw [← hc, h, map_zero]))
    · by_cases hb1 : b.natDegree = 0
      · right; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hb1
        rw [← hc]; exact Polynomial.isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr fun h ↦ hb0 (by rw [← hc, h, map_zero]))
      · exfalso
        have hda : a.natDegree = 1 := by omega
        have hlead : a.coeff 1 ≠ 0 := by
          rw [← hda, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : ℚ := -(a.coeff 0) / a.coeff 1
        have ha_eval : a.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, hda, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, mul_one, pow_one, r]; field_simp [hlead]; ring
        have hp_eval : r ^ 2 = 2 := by
          have h1 : p.eval r = 0 := by rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
          simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_ofNat] at h1
          linarith
        have hnum_den : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
        have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hsqQ : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
          rw [← hnum_den, div_pow] at hp_eval
          have := (div_eq_iff (pow_ne_zero 2 hden0)).mp hp_eval; linarith
        have hsqN : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
          have hsqZ : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hsqQ
          have := congrArg Int.natAbs hsqZ
          simpa [Int.natAbs_pow, Int.natAbs_mul] using this
        have h2a : 2 ∣ r.num.natAbs :=
          Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨r.den ^ 2, hsqN⟩
        obtain ⟨c, hc⟩ := h2a
        have h2b : 2 ∣ r.den :=
          Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨c ^ 2, by nlinarith⟩
        have hgcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨c, hc⟩ h2b
        rw [r.reduced] at hgcd; omega
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · rw [polyHeight_def]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ 2 := by
      have h1 := Finset.mem_range.mp hk
      have hdR : ((Polynomial.X ^ 2 - Polynomial.C (2 : ℤ)).map (Int.castRingHom ℝ)).natDegree =
        2 := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
      omega
    interval_cases k <;> simp [Polynomial.coeff_X_pow]
  · rw [sub_self, norm_zero]; positivity

end Theorem2


end Papers.arxiv_1008_3596
