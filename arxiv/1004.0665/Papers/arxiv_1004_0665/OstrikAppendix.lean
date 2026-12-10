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

public import Papers.arxiv_1004_0665.CyclotomicDefs
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
/-! # Appendix A: A Pseudo-Unitary Fusion Category with an Object of Dimension `(√3 + √7)/2`
Formalization of Appendix A (by Victor Ostrik) of Calegari–Morrison–Snyder (arXiv:1004.0665v2):
`dim_G2_level3_eq`, Lemma A.4.2 (`ostrik_lemma_decom`), Proposition A.4.1 (`prop_izumi_xu`),
Theorem A.5.1 (`thm_ostrik_main`), Proposition A.6.1 (`prop_ostrik_fusion_rules`), `OstrikVRing`. -/
public section
open scoped BigOperators ComplexConjugate Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Complex Polynomial TauCeti
  PaperLib.CategoryTheory
open IntermediateField (adjoin normalClosure le_normalClosure subset_adjoin fixedField)
open SimpleClasses (classOf)
open SplitK0 (simpleBasis)
open Finset (univ filter mem_univ mem_filter mem_insert sum_congr sum_pair sum_insert sum_singleton
  sum_filter sum_mul mul_sum sum_add_distrib card_eq_three card_eq_one card_le_card
  card_union_of_disjoint sum_subset subset_univ single_le_sum mem_erase mem_sdiff)
open Multiset (mem_map mem_cons map_cons map_singleton sum_cons sum_nonneg exists_cons_of_mem)
open Finsupp (single_eq_same single_eq_of_ne single_apply)
namespace Papers.arxiv_1004_0665
/-! ### Section 1: Square-Root and Trigonometric Identities -/
private lemma sq_s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_s7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private lemma sq_s21 : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
private lemma s3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
private lemma s7_pos : (0 : ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)
private lemma s21_pos : (0 : ℝ) < √21 := Real.sqrt_pos.mpr (by norm_num)
private lemma s3_mul_s7 : √3 * √7 = √21 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
lemma sqrt_fifteen_add_three_sqrt_21 : √((15 + 3 * √21) / 2) = (3 + √21) / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; nlinarith [sq_s21]
lemma sqrt_five_add_sqrt_21 : √((5 + √21) / 2) = (√3 + √7) / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; nlinarith [s3_mul_s7, sq_s3, sq_s7]
private lemma sin_triple_prod_eq (a b c : ℝ) : 4 * Real.sin a * Real.sin b * Real.sin c =
    Real.sin (a + b - c) + Real.sin (a - b + c) + Real.sin (-a + b + c) - Real.sin (a + b + c) := by
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_neg, Real.cos_neg]
  ring
/-- **Exact trigonometric evaluation of `dim C(g_{G_2}, 3)`** (Appendix A, §A.4). -/
theorem dim_G2_level3_eq :
    147 / (64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
      Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7)) ^ 2 =
      3 * ((7 + √21) / 2) ^ 2 := by
  set t : ℝ := π / 7; have hpi := Real.pi_pos
  have hps (a b : ℝ) : 2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) :=
    (by rw [Real.sin_add, Real.sin_sub]; ring)
  have hss (a b : ℝ) : 2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) :=
    (by rw [Real.cos_sub, Real.cos_add]; ring)
  have hc1 : Real.cos (6 * t) = -Real.cos t :=
    (by rw [show 6 * t = π - t by simp only [t]; ring, Real.cos_pi_sub])
  have hcos_sum : Real.cos (2 * t) + Real.cos (4 * t) + Real.cos (6 * t) = -1 / 2 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := t) (by positivity) (by simp only [t]; linarith)
    have h1 := hps t (2 * t); have h2 := hps t (4 * t); have h3 := hps t (6 * t)
    rw [show t + 2 * t = 3 * t by ring, show t - 2 * t = -t by ring, Real.sin_neg] at h1
    rw [show t + 4 * t = 5 * t by ring, show t - 4 * t = -(3 * t) by ring, Real.sin_neg] at h2
    rw [show t + 6 * t = π by simp only [t]; ring, show t - 6 * t = -(5 * t) by ring, Real.sin_pi,
      Real.sin_neg] at h3; nlinarith
  have hS : Real.sin (2 * t) + Real.sin (4 * t) - Real.sin t = √7 / 2 := by
    have hsq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
      have := hss x x; rw [sub_self, Real.cos_zero, ← two_mul, mul_assoc, ← sq] at this; exact this
    have h1 := hsq t; have h2 := hsq (2 * t); have h4 := hsq (4 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at h2
    rw [show 2 * (4 * t) = 2 * π - 6 * t by simp only [t]; ring, Real.cos_two_pi_sub] at h4
    have x1 := hss (4 * t) (2 * t); have x2 := hss (2 * t) t; have x3 := hss (4 * t) t
    rw [show 4 * t - 2 * t = 2 * t by ring, show 4 * t + 2 * t = 6 * t by ring] at x1
    rw [show 2 * t - t = t by ring, show 2 * t + t = 3 * t by ring] at x2
    rw [show 4 * t - t = 3 * t by ring, show 4 * t + t = π - 2 * t by simp only [t]; ring,
      Real.cos_pi_sub] at x3
    have := Real.sin_pos_of_pos_of_lt_pi (x := 4 * t) (by positivity) (by simp only [t]; linarith)
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t) (y := 2 * t)
      (by simp only [t]; linarith) (by simp only [t]; linarith) (by simp only [t]; linarith)
    have : (Real.sin (2 * t) + Real.sin (4 * t) - Real.sin t) ^ 2 = 7 / 4 := (by nlinarith)
    nlinarith [sq_s7, s7_pos]
  have h7prod : 8 * Real.sin t * Real.sin (2 * t) * Real.sin (3 * t) = √7 := by
    have hprod := sin_triple_prod_eq t (2 * t) (3 * t)
    rw [show t + 2 * t - 3 * t = 0 by ring, show t - 2 * t + 3 * t = 2 * t by ring,
      show -t + 2 * t + 3 * t = 4 * t by ring, -- simplify angle multiples of t
      show t + 2 * t + 3 * t = π - t by simp only [t]; ring, -- 6t = π - t
      Real.sin_zero, zero_add, Real.sin_pi_sub] at hprod; linarith
  have h21prod :
      8 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) = (√7 - √3) / 2 := by
    have hprod := sin_triple_prod_eq (π / 21) (4 * π / 21) (5 * π / 21)
    have hsub (θ : ℝ) : Real.sin (2 * π / 3 - θ) = √3 / 2 * Real.cos θ + 1 / 2 * Real.sin θ := by
      rw [Real.sin_sub, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    rw [show π / 21 + 4 * π / 21 - 5 * π / 21 = 0 by ring, -- t = π / 7
      show π / 21 - 4 * π / 21 + 5 * π / 21 = 2 * π / 3 - 4 * t by simp only [t]; ring, -- 2π/21
      show -(π / 21) + 4 * π / 21 + 5 * π / 21 = 2 * π / 3 - 2 * t by simp only [t]; ring, -- 8π/21
      show π / 21 + 4 * π / 21 + 5 * π / 21 = π - (2 * π / 3 - t) by simp only [t]; ring,
      Real.sin_zero, zero_add, Real.sin_pi_sub, hsub, hsub, hsub] at hprod
    linear_combination 2 * hprod + √3 * (hcos_sum - hc1) + hS
  have hP : 64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
      Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7) = (7 - √21) / 2 := by
    have hm := congr_arg₂ (· * ·) h21prod h7prod; simp only [t] at hm
    rw [show 2 * π / 7 = 2 * (π / 7) by ring, show 3 * π / 7 = 3 * (π / 7) by ring]
    nlinarith [s3_mul_s7, sq_s7]
  rw [hP, div_eq_iff (by have : √21 < 7 := (by nlinarith [sq_s21, s21_pos]); positivity)]
  nlinarith [sq_s21]
/-! ### Section 2: Lemma A.4.2 (`ostrik_lemma_decom`) and Non-Closure -/
/-- Totally positive real algebraic integer `α ∈ ℂ` attaining its house (`house α = α.re`). -/
def IsTotallyPosMax (α : ℂ) : Prop :=
  IsIntegral ℤ α ∧ IsTotallyReal α ∧ (∀ z ∈ (minpoly ℚ α).rootSet ℂ, 0 < z.re) ∧ house α = α.re
private lemma sq_s21_C : ((√21 : ℂ)) ^ 2 = 21 := by rw [← ofReal_pow, sq_s21]; norm_num
private lemma irrational_sqrt_of_sq_bounds {n m : ℕ} (h1 : m * m < n) (h2 : n < (m + 1) * (m + 1)) :
    Irrational √n :=
  irrational_sqrt_natCast_iff.mpr fun ⟨k, hk⟩ => by rcases le_or_gt k m with h | h <;> nlinarith
private lemma rat_sq_ne_of_irrational {r : ℚ} {N : ℕ} (hirr : Irrational √N) : r ^ 2 ≠ N := fun h =>
  (sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; exact_mod_cast h : (r : ℝ) ^ 2 = √N ^ 2)).elim
    (fun hp => hirr ⟨r, hp⟩) (fun hn => hirr ⟨-r, by push_cast; linarith⟩)
private lemma irrational_sqrt_21 : Irrational √21 :=
  irrational_sqrt_of_sq_bounds (m := 4) (by norm_num) (by norm_num)
private lemma rat_linear_indep_sqrt_21 {q₁ r₁ q₂ r₂ : ℚ}
    (h : (q₁ : ℝ) + (r₁ : ℝ) * √21 = (q₂ : ℝ) + (r₂ : ℝ) * √21) : q₁ = q₂ ∧ r₁ = r₂ := by
  by_cases hr : r₁ = r₂
  · subst hr; exact ⟨Rat.cast_injective (by linarith : (q₁ : ℝ) = q₂), rfl⟩
  · have hne : (r₁ : ℝ) - r₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
    exact (irrational_sqrt_21
      ⟨(q₂ - q₁) / (r₁ - r₂), by push_cast; rw [div_eq_iff hne]; linarith⟩).elim
private lemma monic_quad_poly {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X + C c).Monic ∧ (X ^ 2 - C b * X + C c).natDegree = 2 := by
  have hd : (X ^ 2 - C b * X + C c).natDegree = 2 := (by compute_degree!)
  exact ⟨by rw [Monic, leadingCoeff, hd]; simp, hd⟩
private lemma minpoly_quadratic_21 {q r : ℚ} (hr : r ≠ 0) :
    minpoly ℚ ((q : ℂ) + (r : ℂ) * (√21 : ℂ)) = X ^ 2 - C (2 * q) * X + C (q ^ 2 - 21 * r ^ 2) := by
  set α : ℂ := (q : ℂ) + (r : ℂ) * (√21 : ℂ)
  set P : ℚ[X] := X ^ 2 - C (2 * q) * X + C (q ^ 2 - 21 * r ^ 2)
  obtain ⟨hP_mon, hP_deg⟩ := monic_quad_poly (2 * q) (q ^ 2 - 21 * r ^ 2)
  have hP_eval : aeval α P = 0 := by
    simp only [P, α, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast; linear_combination (r : ℂ) ^ 2 * sq_s21_C
  have hα_int : IsIntegral ℚ α := ⟨P, hP_mon, hP_eval⟩
  have hmin_ge : 2 ≤ (minpoly ℚ α).natDegree := by
    by_contra hlt; have h1 : (minpoly ℚ α).natDegree = 1 :=
      (by have := minpoly.natDegree_pos hα_int; omega)
    have hlin := eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    rw [show (minpoly ℚ α).coeff 1 = 1 by
      rw [← h1, ← leadingCoeff, (minpoly.monic hα_int).leadingCoeff], map_one, one_mul] at hlin
    have h0 := minpoly.aeval ℚ α; rw [hlin, map_add, aeval_X, aeval_C, eq_ratCast] at h0
    have hre := congr_arg Complex.re h0
    simp only [α, add_re, mul_re, ofReal_re, ofReal_im, ratCast_re, ratCast_im, mul_zero, sub_zero,
      zero_re] at hre
    exact hr (rat_linear_indep_sqrt_21 (q₁ := q + (minpoly ℚ α).coeff 0) (r₁ := r) (q₂ := 0)
      (r₂ := 0) (by push_cast; linarith)).right
  rcases minpoly.dvd ℚ α hP_eval with ⟨Q, hQ⟩
  have hQd0 : Q.natDegree = 0 := by
    have := natDegree_mul (minpoly.ne_zero hα_int) (show Q ≠ 0 from fun h0 =>
      hP_mon.ne_zero (by change P = 0; rw [hQ, h0, mul_zero])); rw [← hQ, hP_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hQd0] at hQ; have h1 := congr_arg leadingCoeff hQ
  rw [hP_mon.leadingCoeff, leadingCoeff_mul, (minpoly.monic hα_int).leadingCoeff, one_mul,
    leadingCoeff_C] at h1; rw [hQ, ← h1, map_one, mul_one]
private lemma mem_adjoin_sqrt_21_iff (α : ℂ) :
    α ∈ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) ↔ ∃ q r : ℚ, α = (q : ℂ) + (r : ℂ) * (√21 : ℂ) := by
  refine ⟨fun hα => ?_, fun ⟨q, r, h⟩ => h ▸ add_mem (algebraMap_mem _ q)
    (mul_mem (algebraMap_mem _ r) (subset_adjoin ℚ _ (Set.mem_singleton _)))⟩
  let pb := adjoin.powerBasis (⟨X ^ 2 - C 21, monic_X_pow_sub_C 21 (by norm_num), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_ratCast, Rat.cast_ofNat, sq_s21_C]; norm_num⟩ :
    IsIntegral ℚ (√21 : ℂ))
  have hdim : pb.dim = 2 := by
    change (minpoly ℚ (√21 : ℂ)).natDegree = 2 -- unfold pb.dim
    rw [show minpoly ℚ (√21 : ℂ) = X ^ 2 - C 0 * X + C (-21) by
      simpa using minpoly_quadratic_21 (q := 0) (r := 1) one_ne_zero]
    exact (monic_quad_poly 0 _).right
  have hval := pb.basis.sum_repr ⟨α, hα⟩
  rw [← Fintype.sum_equiv (finCongr hdim.symm) _ _ (fun _ => rfl), Fin.sum_univ_two] at hval
  exact ⟨pb.basis.repr ⟨α, hα⟩ (finCongr hdim.symm 0), pb.basis.repr ⟨α, hα⟩ (finCongr hdim.symm 1),
    by simpa [Algebra.smul_def, pow_zero, pow_one, mul_one,
        show (pb.gen : ℂ) = √21 from rfl] using (congr_arg Subtype.val hval).symm⟩
private lemma ring_of_integers_sqrt_21 {q r : ℚ}
    (hint : IsIntegral ℤ ((q : ℂ) + (r : ℂ) * (√21 : ℂ))) :
    ∃ a b : ℤ, Even (a - b) ∧
      ((q : ℂ) + (r : ℂ) * (√21 : ℂ)) = ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2 := by
  by_cases hr : r = 0
  · subst hr; obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp (by simpa using hint))
    exact ⟨2 * m, 0, ⟨m, by ring⟩, by have : (m : ℚ) = q := hm; simp [← this]⟩
  · have hgauss := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    rw [minpoly_quadratic_21 hr] at hgauss
    set f : ℤ[X] := minpoly ℤ ((q : ℂ) + (r : ℂ) * (√21 : ℂ))
    have hc (k : ℕ) := congr_arg (fun p : ℚ[X] => p.coeff k) hgauss
    have hc1 : (f.coeff 1 : ℚ) = -(2 * q) := by
      have h := hc 1; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h; norm_num at h; linarith
    have hc0 : (f.coeff 0 : ℚ) = q ^ 2 - 21 * r ^ 2 := by
      have h := hc 0; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        coeff_map, eq_intCast] at h; norm_num at h; linarith
    set a : ℤ := -f.coeff 1; have ha : (a : ℚ) = 2 * q := (by simp [a, hc1]); set s : ℚ := 2 * r
    have hs_den : s.den = 1 := by
      have hmulZ : (21 : ℤ) * s.num ^ 2 = (a ^ 2 - 4 * f.coeff 0) * (s.den : ℤ) ^ 2 := by
        have hrat : (21 : ℚ) * ((s.num : ℚ) / s.den) ^ 2 = ((a ^ 2 - 4 * f.coeff 0 : ℤ) : ℚ) :=
          (by rw [Rat.num_div_den]; push_cast; rw [ha, hc0]; ring)
        exact_mod_cast (by field_simp [Nat.cast_ne_zero.mpr s.den_nz] at hrat; linarith :
          (21 : ℚ) * (s.num : ℚ) ^ 2 = ((a ^ 2 - 4 * f.coeff 0 : ℤ) : ℚ) * (s.den : ℚ) ^ 2)
      have hcop : IsCoprime ((s.den : ℤ) ^ 2) (s.num ^ 2) := ((Int.isCoprime_iff_nat_coprime.mpr
        (by rw [Int.natAbs_natCast]; exact s.reduced.symm)).pow_left).pow_right
      have hdvd : s.den ^ 2 ∣ 21 := by exact_mod_cast
        (hcop.dvd_of_dvd_mul_right ⟨a ^ 2 - 4 * f.coeff 0, by linarith⟩ : (s.den : ℤ) ^ 2 ∣ 21)
      have := Nat.le_of_dvd (by norm_num) hdvd; have := s.pos; have : s.den ≤ 4 := (by nlinarith)
      interval_cases h : s.den <;> first | rfl | norm_num [h] at hdvd
    set b : ℤ := s.num
    have hb : (b : ℚ) = 2 * r := (by have := Rat.num_div_den s; rw [hs_den] at this; simpa [b, s])
    have heven : Even (a - b) := by
      have h4 : (4 : ℤ) * f.coeff 0 = a ^ 2 - 21 * b ^ 2 := by exact_mod_cast (by
        push_cast; rw [ha, hb, hc0]; ring :
          ((4 * f.coeff 0 : ℤ) : ℚ) = ((a ^ 2 - 21 * b ^ 2 : ℤ) : ℚ))
      refine Int.even_iff.mpr ?_
      rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2 <;>
        have h0 : (a ^ 2 - 21 * b ^ 2) % 2 = 0 := (by omega) <;>
        simp [sq, Int.sub_emod, Int.mul_emod, ha2, hb2] at h0 ⊢
    exact ⟨a, b, heven, by
      rw [show (q : ℂ) = (a : ℂ) / 2 by exact_mod_cast (by linarith : (q : ℚ) = a / 2), -- cast
        show (r : ℂ) = (b : ℂ) / 2 by exact_mod_cast (by linarith : (r : ℚ) = b / 2)]; ring⟩
private lemma norm_eq_re_of_im_zero {z : ℂ} (him : z.im = 0) (hpos : 0 < z.re) : ‖z‖ = z.re := by
  conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext (ofReal_re z.re).symm (by simpa)]
  rw [norm_real, Real.norm_of_nonneg hpos.le]
private lemma isTotallyPosMax_of_roots {α : ℂ} (hint : IsIntegral ℤ α) (him : α.im = 0)
    (hpos : 0 < α.re)
    (hroots : ∀ z ∈ (minpoly ℚ α).rootSet ℂ, z.im = 0 ∧ 0 < z.re ∧ ‖z‖ ≤ α.re) :
    IsTotallyPosMax α := by
  have halg := (hint.tower_top : IsIntegral ℚ α).isAlgebraic
  refine ⟨hint, isTotallyReal_iff.mpr ⟨halg, fun z hz => (hroots z hz).left⟩,
    fun z hz => (hroots z hz).right.left, le_antisymm
      (by rw [house_le_iff halg]; exact fun z hz => (hroots z hz).right.right)
      (by rw [← norm_eq_re_of_im_zero him hpos]; exact self_norm_le_house halg)⟩
private lemma isTotallyPosMax_quadratic_21_iff {a b : ℤ} (heven : Even (a - b)) :
    IsTotallyPosMax (((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2) ↔ 0 ≤ b ∧ (b : ℝ) * √21 < a := by
  set α : ℂ := ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2
  set α' : ℂ := ((a : ℂ) - (b : ℂ) * (√21 : ℂ)) / 2
  have hint_α : IsIntegral ℤ α := by
    rcases heven with ⟨k, hk⟩; have hab : a = b + 2 * k := (by omega)
    refine ⟨X ^ 2 - C a * X + C (k ^ 2 + k * b - 5 * b ^ 2), (monic_quad_poly a _).left, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    simp only [α, hab, eq_intCast]; push_cast; linear_combination (b : ℂ) ^ 2 * sq_s21_C / 4
  have hα_re : α.re = ((a : ℝ) + b * √21) / 2 := (by simp [α])
  have hα'_re : α'.re = ((a : ℝ) - b * √21) / 2 := (by simp [α'])
  have hα_im : α.im = 0 := (by simp [α]); have hα'_im : α'.im = 0 := (by simp [α'])
  by_cases hb0 : b = 0
  · subst hb0; rcases heven with ⟨k, hk⟩; have ha : a = 2 * k := (by omega)
    have hα_eq : α = (k : ℂ) := (by simp [α, ha])
    have hroots (z : ℂ) : z ∈ (minpoly ℚ α).rootSet ℂ ↔ z = k := by
      rw [show minpoly ℚ α = X - C (k : ℚ) by
        rw [hα_eq]; exact minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap ℚ ℂ).injective,
        mem_rootSet]
      exact ⟨fun ⟨_, h⟩ => sub_eq_zero.mp (by simpa using h),
        fun hz => ⟨X_sub_C_ne_zero _, by simp [hz]⟩⟩
    refine ⟨fun ⟨_, _, hpos, _⟩ => ⟨le_refl 0, by
      have : (0 : ℝ) < k := (by simpa using hpos k ((hroots _).mpr rfl))
      rw [ha]; push_cast; linarith⟩, fun ⟨_, hlt⟩ => ?_⟩
    have hkR : (0 : ℝ) < k := (by rw [ha] at hlt; push_cast at hlt; linarith)
    have hkZ : 0 < k := (by exact_mod_cast hkR)
    exact isTotallyPosMax_of_roots hint_α hα_im (by rw [hα_eq]; simpa) fun z hz => by
      rw [(hroots z).mp hz, hα_eq]; exact ⟨by simp, by simpa, by simp [abs_of_pos hkR]⟩
  · have hr_ne : ((b : ℚ) / 2) ≠ 0 := fun h =>
      hb0 (by exact_mod_cast (div_eq_zero_iff.mp h).resolve_right (by norm_num))
    have hmin : minpoly ℚ α = X ^ 2 - C (a : ℚ) * X + C (((a : ℚ) ^ 2 - 21 * b ^ 2) / 4) := by
      rw [show α = (((a : ℚ) / 2 : ℚ) : ℂ) + (((b : ℚ) / 2 : ℚ) : ℂ) * (√21 : ℂ) by
          simp only [α]; push_cast; ring, minpoly_quadratic_21 hr_ne,
        show 2 * ((a : ℚ) / 2) = a by ring, -- clear /2 in coefficients
        show ((a : ℚ) / 2) ^ 2 - 21 * ((b : ℚ) / 2) ^ 2 = ((a : ℚ) ^ 2 - 21 * b ^ 2) / 4 by ring]
    have hroots (z : ℂ) : z ∈ (minpoly ℚ α).rootSet ℂ ↔ z = α ∨ z = α' := by
      rw [hmin, mem_rootSet]; have hne0 := hmin ▸ minpoly.ne_zero hint_α.tower_top
      simp only [hne0, ne_eq, not_false_eq_true, true_and, map_add, map_sub, map_mul, map_pow,
        aeval_X, aeval_C, eq_ratCast]
      rw [show z ^ 2 - ((a : ℚ) : ℂ) * z + (((a : ℚ) ^ 2 - 21 * b ^ 2) / 4 : ℚ) =
          (z - α) * (z - α') by
        simp only [α, α']; push_cast; linear_combination ((b : ℂ) ^ 2 * sq_s21_C) / 4,
        mul_eq_zero, sub_eq_zero, sub_eq_zero]
    refine ⟨fun ⟨_, _, hpos, hhouse⟩ => ?_, fun ⟨hb_nn, hlt⟩ => ?_⟩
    · have h2 := hpos α' ((hroots α').mpr (Or.inr rfl))
      have hle := norm_le_house hint_α.tower_top.isAlgebraic ((hroots α').mpr (Or.inr rfl))
      rw [norm_eq_re_of_im_zero hα'_im h2, hhouse, hα_re, hα'_re] at hle; rw [hα'_re] at h2
      exact ⟨by exact_mod_cast (by nlinarith [s21_pos] : (0 : ℝ) ≤ b), by linarith⟩
    · have hbR : (0 : ℝ) ≤ b := (by exact_mod_cast hb_nn)
      have hα_pos : 0 < α.re := (by rw [hα_re]; nlinarith [s21_pos])
      have hα'_pos : 0 < α'.re := (by rw [hα'_re]; linarith)
      exact isTotallyPosMax_of_roots hint_α hα_im hα_pos fun z hz => by
        rcases (hroots z).mp hz with rfl | rfl
        · exact ⟨hα_im, hα_pos, (norm_eq_re_of_im_zero hα_im hα_pos).le⟩
        · exact ⟨hα'_im, hα'_pos, by
            rw [norm_eq_re_of_im_zero hα'_im hα'_pos, hα'_re, hα_re]; nlinarith [s21_pos]⟩
private lemma multiset_eq_zero_of_sum_zero {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {T : Multiset M} (hnn : ∀ x ∈ T, 0 ≤ x) (h0 : T.sum = 0) :
    ∀ x ∈ T, x = 0 := fun x hx => by
  obtain ⟨U, rfl⟩ := exists_cons_of_mem hx; rw [sum_cons] at h0
  exact le_antisymm (h0 ▸ le_add_of_nonneg_right (sum_nonneg fun y hy =>
    hnn y (mem_cons.mpr (Or.inr hy)))) (hnn x (Multiset.mem_cons_self _ _))
private lemma multiset_le_sum_map {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {T : Multiset α} {f : α → M} (hnn : ∀ x ∈ T, 0 ≤ f x) {a : α}
    (ha : a ∈ T) : f a ≤ (T.map f).sum := by
  obtain ⟨U, hU⟩ := exists_cons_of_mem ha; rw [hU, map_cons, sum_cons]
  exact le_add_of_nonneg_right (sum_nonneg fun r hr => by
    rcases mem_map.mp hr with ⟨x, hx, rfl⟩; exact hnn x (hU ▸ mem_cons.mpr (Or.inr hx)))
private lemma multiset_sum_lin {α R : Type*} [CommRing R] (T : Multiset α) (f g : α → R) (u v : R) :
    (T.map (fun x => u * f x + v * g x)).sum = u * (T.map f).sum + v * (T.map g).sum := by
  induction T using Multiset.induction_on with
  | empty => simp | cons x t ih => simp only [map_cons, sum_cons, ih]; ring
private lemma multiset_sum_cast {α R : Type*} [CommRing R] (T : Multiset α) (f : α → ℤ) :
    (T.map (fun x => (f x : R))).sum = ((T.map f).sum : R) := by
  rw [show (fun x => (f x : R)) = (Int.castRingHom R) ∘ f from rfl, ← Multiset.map_map,
    ← map_multiset_sum]; rfl
private lemma normalClosure_adjoin_galois (s : Set ℂ) [Finite s]
    (hint : ∀ x ∈ s, IsIntegral ℚ x) : let L := normalClosure ℚ (adjoin ℚ s) ℂ
    FiniteDimensional ℚ L ∧ Normal ℚ L ∧ IsGalois ℚ L ∧ ∀ x ∈ s, x ∈ L := by
  let L := normalClosure ℚ (adjoin ℚ s) ℂ
  have _ : FiniteDimensional ℚ (adjoin ℚ s) := IntermediateField.finiteDimensional_adjoin hint
  have _ : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional _ _ _
  have _ : Normal ℚ L := ((Algebra.IsAlgebraic.of_finite ℚ _).isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _).normal
  have _ : Algebra.IsSeparable ℚ L := Algebra.IsSeparable.of_integral _ _
  exact ⟨inferInstance, inferInstance, ⟨⟩, fun x hx => le_normalClosure _ (subset_adjoin ℚ s hx)⟩
private lemma ostrik_galois_mem_quad21 (S : Multiset ℂ) (hS : ∀ α ∈ S, IsTotallyPosMax α)
    (hsum : S.sum = (15 + 3 * (√21 : ℂ)) / 2) :
    ∀ α ∈ S, α ∈ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) := by
  classical
  let s : Set ℂ := insert (√21 : ℂ) (S.toFinset : Set ℂ)
  have _ : Finite s := (S.toFinset.finite_toSet.insert _).to_subtype
  obtain ⟨_, _, _, hmemS⟩ := normalClosure_adjoin_galois s fun x hx =>
    (Set.mem_insert_iff.mp hx).elim (· ▸ ⟨X ^ 2 - C 21, monic_X_pow_sub_C 21 (by norm_num), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_ratCast, Rat.cast_ofNat, sq_s21_C]; norm_num⟩)
      fun hxS => (hS x (Multiset.mem_toFinset.mp hxS)).left.tower_top
  let L : IntermediateField ℚ ℂ := normalClosure ℚ (adjoin ℚ s) ℂ
  have hmem_L (α : ℂ) (hα : α ∈ S) : α ∈ L :=
    hmemS α (Set.mem_insert_of_mem _ (Multiset.mem_toFinset.mpr hα))
  let rL : L := ⟨(√21 : ℂ), hmemS _ (Set.mem_insert _ _)⟩
  let M : IntermediateField ℚ L := adjoin ℚ ({rL} : Set L)
  have hfix (α : ℂ) (hα : α ∈ S) : (⟨α, hmem_L α hα⟩ : L) ∈ fixedField M.fixingSubgroup := by
    intro σ; let τ : L ≃ₐ[ℚ] L := σ
    have hτ_r : τ rL = rL := σ.property ⟨rL, subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    set S' : Multiset L := S.attach.map (fun x => ⟨x.val, hmem_L x.val x.property⟩)
    have hS'_val : S'.map L.val = S := by
      simpa only [S', Multiset.map_map, Function.comp_def, IntermediateField.coe_val] using
        Multiset.attach_map_val S
    have hroot (x : L) (hx : x.val ∈ S) : L.val (τ x) ∈ (minpoly ℚ x.val).rootSet ℂ :=
      mem_rootSet.mpr ⟨minpoly.ne_zero (hS x.val hx).left.tower_top, by
        rw [aeval_algHom_apply L.val, aeval_algHom_apply τ,
          show aeval x (minpoly ℚ x.val) = 0 from L.val.injective <| by
            change L.val (aeval x (minpoly ℚ x.val)) = L.val 0 -- coe_val
            rw [map_zero, ← aeval_algHom_apply L.val]; exact minpoly.aeval ℚ x.val,
          map_zero, map_zero]⟩
    have hle (x : L) (hx : x ∈ S') : (L.val (τ x)).re ≤ x.val.re := by
      have hxS : x.val ∈ S := hS'_val ▸ Multiset.mem_map_of_mem L.val hx; have hr := hroot x hxS
      obtain ⟨hxi, hxr, hxp, hxh⟩ := hS x.val hxS
      rw [← norm_eq_re_of_im_zero (hxr.conj_im_eq_zero hr) (hxp _ hr), ← hxh]
      exact norm_le_house hxi.tower_top.isAlgebraic hr
    have hdiff0 : (S'.map (fun x => x.val.re - (L.val (τ x)).re)).sum = 0 := by
      have hsub (T : Multiset L) : (T.map (fun x => x.val.re - (L.val (τ x)).re)).sum =
          (L.val T.sum).re - (L.val (τ T.sum)).re := by
        induction T using Multiset.induction_on with
        | empty => simp | cons a t ih =>
          simp only [map_cons, sum_cons, map_add, add_re, ih]; change _ = (a.val.re + _) - _; ring
      rw [hsub, show S'.sum = (15 + 3 * rL) / 2 from L.val.injective <| by
        change L.val S'.sum = L.val ((15 + 3 * rL) / 2) -- coe_val
        rw [map_multiset_sum, hS'_val, hsum, map_div₀, map_add, map_mul]; rfl,
        show τ ((15 + 3 * rL) / 2) = (15 + 3 * rL) / 2 by -- τ fixes rL
          simp only [map_div₀, map_add, map_mul, map_ofNat, hτ_r], sub_self]
    let αL : L := ⟨α, hmem_L α hα⟩
    have hre_eq : (L.val (τ αL)).re = α.re := by
      have h0 := multiset_eq_zero_of_sum_zero (fun r hr => by
        rcases mem_map.mp hr with ⟨x, hx, rfl⟩; linarith [hle x hx]) hdiff0 _
        (mem_map.mpr ⟨αL, mem_map.mpr ⟨⟨α, hα⟩, Multiset.mem_attach _ _, rfl⟩, rfl⟩)
      change α.re - (L.val (τ αL)).re = 0 at h0; linarith -- unfold αL
    exact L.val.injective (Complex.ext hre_eq (by
      change (L.val (τ αL)).im = α.im -- unfold αL
      rw [(hS α hα).right.left.conj_im_eq_zero (hroot αL hα), (hS α hα).right.left.im_eq_zero]))
  intro α hα
  have hmap : M.map L.val ≤ adjoin ℚ ({(√21 : ℂ)} : Set ℂ) :=
    IntermediateField.map_le_iff_le_comap.mpr <| IntermediateField.adjoin_le_iff.mpr fun x hx =>
      (Set.mem_singleton_iff.mp hx) ▸ subset_adjoin ℚ _ (Set.mem_singleton _)
  exact hmap ⟨⟨α, hmem_L α hα⟩,
    by rw [← IsGalois.fixedField_fixingSubgroup M]; exact hfix α hα, rfl⟩
private lemma multiset_pos_sum_three {B : Multiset ℤ} (hpos : ∀ k ∈ B, 1 ≤ k) (hsum : B.sum = 3) :
    B = {3} ∨ B = {1, 2} ∨ B = {1, 1, 1} := by
  induction B using Quot.inductionOn with
  | h l =>
    simp only [Multiset.quot_mk_to_coe'', Multiset.mem_coe, Multiset.sum_coe] at hpos hsum ⊢
    match l with
    | [] => simp at hsum
    | [a] => simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
    | [a, b] =>
      have := hpos a (by simp); have := hpos b (by simp); simp at hsum
      rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inl (Multiset.cons_swap 2 1 0))]
    | [a, b, c] =>
      have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp); simp at hsum
      rcases (by omega : a = 1 ∧ b = 1 ∧ c = 1) with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr rfl)
    | a :: b :: c :: d :: t =>
      have := hpos a (by simp); have := hpos b (by simp)
      have := hpos c (by simp); have := hpos d (by simp)
      have : 0 ≤ t.sum := List.sum_nonneg fun x hx => by linarith [hpos x (by simp [hx])]
      simp only [List.sum_cons] at hsum; omega
/-- **Lemma A.4.2** (`decom`): the 3 decompositions of `(15 + 3 √21) / 2` in `IsTotallyPosMax`. -/
theorem ostrik_lemma_decom (S : Multiset ℂ) (hS : ∀ α ∈ S, IsTotallyPosMax α)
    (hsum : S.sum = (15 + 3 * (√21 : ℂ)) / 2) :
    S = {(15 + 3 * (√21 : ℂ)) / 2} ∨ S = {(5 + (√21 : ℂ)) / 2, 5 + (√21 : ℂ)} ∨
    S = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} := by
  classical
  have hmemQ (α : ℂ) (hα : α ∈ S) : ∃ a b : ℤ, Even (a - b) ∧ 0 ≤ b ∧ (b : ℝ) * √21 < a ∧
      α = ((a : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2 := by
    obtain ⟨q, r, hqr⟩ := (mem_adjoin_sqrt_21_iff α).mp (ostrik_galois_mem_quad21 S hS hsum α hα)
    obtain ⟨a, b, heven, hab⟩ := ring_of_integers_sqrt_21 (hqr ▸ (hS α hα).left)
    have hc := (isTotallyPosMax_quadratic_21_iff heven).mp ((hqr.trans hab) ▸ hS α hα)
    exact ⟨a, b, heven, hc.left, hc.right, hqr.trans hab⟩
  let aFn : ℂ → ℤ := fun α => if h : α ∈ S then (hmemQ α h).choose else 0
  let bFn : ℂ → ℤ := fun α => if h : α ∈ S then (hmemQ α h).choose_spec.choose else 0
  have hprop (α : ℂ) (hα : α ∈ S) : Even (aFn α - bFn α) ∧ 0 ≤ bFn α ∧ (bFn α : ℝ) * √21 < aFn α ∧
      α = ((aFn α : ℂ) + (bFn α : ℂ) * (√21 : ℂ)) / 2 :=
    (by simp only [aFn, bFn, hα, ↓reduceDIte]; exact (hmemQ α hα).choose_spec.choose_spec)
  have hab_sums : (S.map aFn).sum = 15 ∧ (S.map bFn).sum = 3 := by
    have h1 : S.sum = (((S.map aFn).sum : ℂ) + ((S.map bFn).sum : ℂ) * (√21 : ℂ)) / 2 := by
      rw [show S.sum = (S.map (fun x => (1 / 2 : ℂ) * aFn x + ((√21 : ℂ) / 2) * bFn x)).sum by
        conv_lhs => rw [← Multiset.map_id' S]
        exact congr_arg Multiset.sum (Multiset.map_congr rfl fun α hα => by
          conv_lhs => rw [(hprop α hα).right.right.right]
          ring), multiset_sum_lin, multiset_sum_cast, multiset_sum_cast]; ring
    set A : ℤ := (S.map aFn).sum; set B : ℤ := (S.map bFn).sum; rw [hsum] at h1
    have hre := congr_arg Complex.re h1
    simp only [div_ofNat_re, add_re, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im,
      re_ofNat, mul_zero, sub_zero] at hre
    have h := rat_linear_indep_sqrt_21 (q₁ := A) (r₁ := B) (q₂ := 15) (r₂ := 3)
      (by push_cast; linarith)
    exact ⟨by exact_mod_cast h.left, by exact_mod_cast h.right⟩
  have hb_pos (α : ℂ) (hα : α ∈ S) : 1 ≤ bFn α := by
    by_contra hlt; have hb0 : bFn α = 0 := (by linarith [(hprop α hα).right.left])
    have ha_ge2 : (2 : ℝ) ≤ aFn α := by
      rcases (by simpa [hb0] using (hprop α hα).left : Even (aFn α)) with ⟨k, hk⟩
      have : 0 < aFn α := (by simpa [hb0] using (hprop α hα).right.right.left)
      exact_mod_cast (by omega : (2 : ℤ) ≤ aFn α)
    have hle := multiset_le_sum_map (f := fun x => (1 : ℝ) * aFn x + (-√21) * bFn x)
      (fun x hx => by linarith [(hprop x hx).right.right.left]) hα
    rw [multiset_sum_lin, multiset_sum_cast, multiset_sum_cast, hab_sums.left, hab_sums.right,
      hb0, Int.cast_zero, mul_zero, add_zero, one_mul] at hle
    push_cast at hle; nlinarith [sq_s21, s21_pos]
  have ha_ge_5b (α : ℂ) (hα : α ∈ S) : 5 * bFn α ≤ aFn α := by
    obtain ⟨he, -, hlt, -⟩ := hprop α hα; have hb1 := hb_pos α hα; rcases he with ⟨k, hk⟩
    have hb3 : bFn α ≤ 3 :=
      hab_sums.right ▸ multiset_le_sum_map (f := bFn) (fun x hx => (hprop x hx).right.left) hα
    have hbd (m : ℤ) (hm : (m : ℝ) < (bFn α : ℝ) * √21) : m < aFn α :=
      (by exact_mod_cast lt_trans hm hlt)
    rcases (by omega : bFn α = 1 ∨ bFn α = 2 ∨ bFn α = 3) with hb | hb | hb
    · have := hbd 4 (by rw [hb]; push_cast; nlinarith [sq_s21, s21_pos]); omega
    · have := hbd 9 (by rw [hb]; push_cast; nlinarith [sq_s21, s21_pos]); omega
    · have := hbd 13 (by rw [hb]; push_cast; nlinarith [sq_s21, s21_pos]); omega
  have ha_eq_5b (α : ℂ) (hα : α ∈ S) : aFn α = 5 * bFn α := by
    have h0 := multiset_eq_zero_of_sum_zero (T := S.map (fun x => (1 : ℤ) * aFn x + (-5) * bFn x))
      (fun r hr => by rcases mem_map.mp hr with ⟨x, hx, rfl⟩; linarith [ha_ge_5b x hx])
      (by rw [multiset_sum_lin S aFn bFn 1 (-5), hab_sums.left, hab_sums.right]; norm_num)
      _ (mem_map.mpr ⟨α, hα, rfl⟩); omega
  have hS_eq : S = (S.map bFn).map (fun k : ℤ => (k : ℂ) * ((5 + (√21 : ℂ)) / 2)) := by
    rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' S]
    refine Multiset.map_congr rfl fun α hα => ?_; change α = (bFn α : ℂ) * ((5 + (√21 : ℂ)) / 2)
    conv_lhs => rw [(hprop α hα).right.right.right, ha_eq_5b α hα]
    push_cast; ring
  rw [hS_eq]
  rcases multiset_pos_sum_three (fun k hk => by
    rcases mem_map.mp hk with ⟨x, hx, rfl⟩; exact hb_pos x hx) hab_sums.right with h1 | h2 | h3
  · rw [h1, map_singleton]; left; congr 1; push_cast; ring
  · rw [h2]; right; left
    simp only [Multiset.insert_eq_cons, map_cons, map_singleton, Int.cast_one, one_mul]
    congr 2; push_cast; ring
  · rw [h3]; right; right; simp
/-- Converse of Lemma A.4.2: all 3 multisets satisfy `IsTotallyPosMax` and sum to `(15+3√21)/2`. -/
theorem ostrik_lemma_decom_converse :
    let α1 : ℂ := (5 + (√21 : ℂ)) / 2; let α2 : ℂ := 5 + (√21 : ℂ)
    let α3 : ℂ := (15 + 3 * (√21 : ℂ)) / 2
    ((∀ α ∈ ({α3} : Multiset ℂ), IsTotallyPosMax α) ∧ ({α3} : Multiset ℂ).sum = α3) ∧
    ((∀ α ∈ ({α1, α2} : Multiset ℂ), IsTotallyPosMax α) ∧ ({α1, α2} : Multiset ℂ).sum = α3) ∧
    ((∀ α ∈ ({α1, α1, α1} : Multiset ℂ), IsTotallyPosMax α) ∧
      ({α1, α1, α1} : Multiset ℂ).sum = α3) := by
  have hk (b : ℤ) (hb : 0 < b) :
      IsTotallyPosMax ((((5 * b : ℤ) : ℂ) + (b : ℂ) * (√21 : ℂ)) / 2) :=
    (isTotallyPosMax_quadratic_21_iff ⟨2 * b, by omega⟩).mpr ⟨hb.le, by
      have : (0 : ℝ) < b := (by exact_mod_cast hb); push_cast; nlinarith [sq_s21, s21_pos]⟩
  have h1 : IsTotallyPosMax ((5 + (√21 : ℂ)) / 2) := (by simpa using hk 1 (by omega))
  have h2 : IsTotallyPosMax (5 + (√21 : ℂ)) := (by convert hk 2 (by omega) using 1; push_cast; ring)
  have h3 : IsTotallyPosMax ((15 + 3 * (√21 : ℂ)) / 2) := (by simpa using hk 3 (by omega))
  exact ⟨⟨by simp [h3], by simp⟩, ⟨by simp [h1, h2], by rw [Multiset.sum_pair]; ring⟩,
    ⟨by simp [h1], by simp only [Multiset.insert_eq_cons, sum_cons, Multiset.sum_singleton]; ring⟩⟩
/-- Non-closure under multiplication in Case (2) of Lemma A.4.2. -/
theorem ostrik_decom_case2_not_closed :
    ¬ ∃ k m n : ℤ, ((√3 + √7) / 2) ^ 2 =
      (k : ℝ) + (m : ℝ) * ((√3 + √7) / 2) + (n : ℝ) * √(5 + √21) := by
  rintro ⟨k, m, n, h⟩
  rw [show √(5 + √21) = √2 * ((√3 + √7) / 2) by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    nlinarith [s3_mul_s7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_s3, sq_s7]] at h
  set c : ℤ := 5 - 2 * k; set u : ℝ := √3 + √7
  have hu2 : u ^ 2 = 10 + 2 * √21 := (by simp only [u]; nlinarith [s3_mul_s7, sq_s3, sq_s7])
  have hA : (c : ℝ) + √21 = ((m : ℝ) + (n : ℝ) * √2) * u :=
    (by simp only [c, u]; push_cast; nlinarith [s3_mul_s7, sq_s3, sq_s7])
  by_cases hm0 : m = 0
  · subst hm0
    have hsq := rat_linear_indep_sqrt_21 (q₁ := c ^ 2 + 21) (r₁ := 2 * c)
      (q₂ := 20 * n ^ 2) (r₂ := 4 * n ^ 2) (by
        have h0 : ((c : ℝ) + √21) ^ 2 = (n : ℝ) ^ 2 * √2 ^ 2 * u ^ 2 :=
          (by rw [show (c : ℝ) + √21 = (n : ℝ) * √2 * u by simpa using hA]; ring)
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hu2] at h0; push_cast; nlinarith [sq_s21])
    have : 2 * c = 4 * n ^ 2 := (by exact_mod_cast hsq.right); omega
  · have hlin : (c : ℝ) + √21 - (m : ℝ) * u = (n : ℝ) * √2 * u := (by linarith)
    set P : ℚ := (c : ℚ) ^ 2 + 21 + 10 * ((m : ℚ) ^ 2 - 2 * (n : ℚ) ^ 2)
    set Q : ℚ := 2 * (c : ℚ) + 2 * ((m : ℚ) ^ 2 - 2 * (n : ℚ) ^ 2)
    have hAu : 2 * (m : ℝ) * ((c : ℝ) + √21) * u = (P : ℝ) + (Q : ℝ) * √21 := by
      simp only [P, Q]; push_cast
      linear_combination -(congr_arg (· ^ 2) hlin) + ((m : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2) * hu2 -
        (n : ℝ) ^ 2 * u ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) + sq_s21
    have hden_ne : (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm0))
        (sub_ne_zero.mpr (rat_sq_ne_of_irrational (N := 21) irrational_sqrt_21))
    have hdenR : (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) ≠ 0 := (by exact_mod_cast hden_ne)
    set p : ℚ := (P * (c : ℚ) - 21 * Q) / (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21))
    set q : ℚ := (Q * (c : ℚ) - P) / (2 * (m : ℚ) * ((c : ℚ) ^ 2 - 21))
    have hu_quad : u = (p : ℝ) + (q : ℝ) * √21 := mul_left_cancel₀ hdenR <| by
      linear_combination congr_arg (fun x : ℝ => ((c : ℝ) - √21) * x) hAu +
        2 * (m : ℝ) * u * sq_s21 - (Q : ℝ) * sq_s21 -
        (by simp only [p]; push_cast; exact mul_div_cancel₀ _ hdenR :
          (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) * p = (P : ℝ) * c - 21 * Q) -
        (by simp only [q]; push_cast; exact mul_div_cancel₀ _ hdenR :
          (2 * (m : ℝ) * ((c : ℝ) ^ 2 - 21)) * q = (Q : ℝ) * c - P) * √21
    have hpq := rat_linear_indep_sqrt_21 (q₁ := p ^ 2 + 21 * q ^ 2) (r₁ := 2 * p * q)
      (q₂ := 10) (r₂ := 2) (by
        have : u ^ 2 = ((p : ℝ) + (q : ℝ) * √21) ^ 2 := (by rw [hu_quad])
        push_cast; linear_combination -this + hu2 - (q : ℝ) ^ 2 * sq_s21)
    have hp0 : p ≠ 0 := fun h0 => by rw [h0] at hpq; norm_num at hpq
    rcases mul_eq_zero.mp (by
      have h1 := hpq.left; rw [show q = 1 / p by field_simp [hp0]; linarith [hpq.right]] at h1
      field_simp [pow_ne_zero 2 hp0] at h1; linarith : (p ^ 2 - 3) * (p ^ 2 - 7) = 0) with h | h
    exacts [rat_sq_ne_of_irrational (N := 3) (irrational_sqrt_of_sq_bounds (m := 1)
      (by norm_num) (by norm_num)) (sub_eq_zero.mp h),
      rat_sq_ne_of_irrational (N := 7) (irrational_sqrt_of_sq_bounds (m := 2)
      (by norm_num) (by norm_num)) (sub_eq_zero.mp h)]
/-- Non-closure under multiplication in Case (3) of Lemma A.4.2 (corollary of Case (2) at `n=0`). -/
theorem ostrik_decom_case3_not_closed :
    ¬ ∃ k m : ℤ, ((√3 + √7) / 2) ^ 2 = (k : ℝ) + (m : ℝ) * ((√3 + √7) / 2) :=
  fun ⟨k, m, h⟩ => ostrik_decom_case2_not_closed ⟨k, m, 0, by simpa using h⟩
/-! ### Section 3: Unconditional Fusion-Category Lemmas -/
private abbrev SC (C : Type*) [Category* C] [Abelian C] := SimpleClasses C
private noncomputable abbrev k0b (C : Type*) [Category* C] [Abelian C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{0} C] := SplitK0.simpleBasis.{0} C
private noncomputable abbrev k0e (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [Simple (𝟙_ C)] : SC C := SimpleClasses.classOf (𝟙_ C)
section FusionCategoryLemmas
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [IsFusionCategory ℂ C]
private noncomputable abbrev fc := fusionCoeff (C := C) ℂ
private lemma fc_dl (A B U : SC C) : fc A.dual B U = fc A U B := fusionCoeff_dual_left ℂ A B U
private lemma fc_dr (A B U : SC C) : fc A B.dual U = fc U B A := fusionCoeff_dual_right ℂ A B U
private lemma fc_unit [Simple (𝟙_ C)] [DecidableEq (SC C)] (A B : SC C) :
    fc A B (k0e C) = if A = B.dual then 1 else 0 := fusionCoeff_classOf_unit ℂ A B
variable [EssentiallySmall.{0} C]
private lemma repr_mul_basis (A B U : SC C) : (k0b C).repr (k0b C A * k0b C B) U = fc A B U :=
  SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff ℂ A B U
private lemma fusionCoeff_of_mul_basis {A B D : SC C} (h : k0b C A * k0b C B = k0b C D) :
    fc A B D = 1 := by
  have h1 := congr_arg (fun x => (k0b C).repr x D) h
  rw [repr_mul_basis, (k0b C).repr_self, single_eq_same] at h1; exact_mod_cast h1
/-- Product of Frobenius–Perron dimensions of two simple objects expanded in fusion coefficients. -/
theorem frobeniusPerronDim_mul_eq_sum_fusionCoeff [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]
    (S T : SimpleClasses C) : frobeniusPerronDim.{0} ℂ S.repr * frobeniusPerronDim.{0} ℂ T.repr =
      ∑ U : SimpleClasses C, (fusionCoeff ℂ S T U : ℝ) * frobeniusPerronDim.{0} ℂ U.repr := by
  simpa [map_mul, map_sum, zsmul_eq_mul] using congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C)
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ S T)
section FiniteSimple
variable [Simple (𝟙_ C)] [Finite (SimpleClasses C)]
private noncomputable abbrev fpDim (S : SC C) : ℝ := frobeniusPerronDim.{0} ℂ S.repr
private lemma fpPos (S : SC C) : 0 < fpDim S := frobeniusPerronDim_pos_of_simple ℂ S.repr
private lemma fpDim_dual (S : SC C) : fpDim S.dual = fpDim S :=
  (frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.dualReprIso S)).trans
    (frobeniusPerronDim_rightDual ℂ S.repr)
/-- In any complex fusion category, `(FPdim S)^2` of any simple `S` satisfies `IsTotallyPosMax`. -/
theorem isTotallyPosMax_sq_frobeniusPerronDim (S : SimpleClasses C) :
    IsTotallyPosMax (((frobeniusPerronDim.{0} ℂ S.repr) ^ 2 : ℝ) : ℂ) := by
  let _ : Fintype (SC C) := Fintype.ofFinite _; let d : SC C → ℝ := fun T ↦ fpDim T
  have hd_int (T : SC C) : IsIntegral ℤ (d T : ℂ) := by
    simpa [d, fpDim] using SplitK0.isIntegral_ringHom_apply
      ((algebraMap ℝ ℂ).comp (SplitK0.frobeniusPerronChar.{0} ℂ C)) (SplitK0.of T.repr)
  let s : Set ℂ := Set.range fun T : SC C ↦ (d T : ℂ)
  have _ : Finite s := (Set.finite_range _).to_subtype
  obtain ⟨_, hE_norm, _, hmemS⟩ := normalClosure_adjoin_galois s fun _ ⟨T, hT⟩ =>
    hT ▸ (hd_int T).tower_top
  let E : IntermediateField ℚ ℂ := normalClosure ℚ (adjoin ℚ s) ℂ
  have hmemE (T : SC C) : (d T : ℂ) ∈ E := hmemS _ ⟨T, rfl⟩
  let dE : SC C → E := fun T => ⟨(d T : ℂ), hmemE T⟩
  let φ : SplitK0.{0} C →+* E :=
    { toFun := fun x => ⟨((SplitK0.frobeniusPerronChar.{0} ℂ C x : ℝ) : ℂ), by
        rw [← (k0b C).sum_repr x, map_sum, ofReal_sum]; refine sum_mem fun T _ => by
          simp only [zsmul_eq_mul, map_mul, map_intCast, ofReal_mul, ofReal_intCast, k0b,
            SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of]
          exact mul_mem (intCast_mem E _) (hmemE T)⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ => Subtype.ext (by simp) }
  set α : ℂ := (((d S) ^ 2 : ℝ) : ℂ); set αE : E := dE S ^ 2
  have hα_int : IsIntegral ℤ α := (by simpa [α] using (hd_int S).pow 2)
  refine isTotallyPosMax_of_roots hα_int (ofReal_im _)
    (by rw [ofReal_re]; exact sq_pos_of_pos (fpPos S)) fun z hz => ?_
  have hminE : minpoly ℚ αE = minpoly ℚ α :=
    (show α = E.val αE by simp [αE, dE, α]) ▸ (minpoly.algHom_eq E.val E.val.injective αE).symm
  have hz_root : z ∈ ((minpoly ℚ α).map (algebraMap ℚ E)).roots.map E.val := by
    have hcardE := (hminE ▸ hE_norm.splits αE).natDegree_eq_card_roots; rw [natDegree_map] at hcardE
    rw [show ((minpoly ℚ α).map (algebraMap ℚ E)).roots.map E.val =
      ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots by
        rw [show (minpoly ℚ α).map (algebraMap ℚ ℂ) =
          ((minpoly ℚ α).map (algebraMap ℚ E)).map E.val.toRingHom by rw [Polynomial.map_map]; rfl]
        exact roots_map_of_injective_of_card_eq_natDegree E.val.injective
          (by rw [← hcardE, natDegree_map]),
      mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hα_int.tower_top)), IsRoot.def,
      ← eval₂_eq_eval_map, ← aeval_def]; exact (mem_rootSet.mp hz).right
  rcases mem_map.mp hz_root with ⟨zE, _, rfl⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsIntegral.isIntegral αE).isAlgebraic (E.val.injective <| by
      change E.val (aeval zE (minpoly ℚ αE)) = E.val 0 -- coe_val
      rw [map_zero, ← aeval_algHom_apply E.val, hminE]; exact (mem_rootSet.mp hz).right)
  let ψ : SplitK0.{0} C →+* ℂ := (E.val.toRingHom.comp σ.toRingHom).comp φ
  have hψ (T : SC C) : ψ (k0b C T) = E.val (σ (dE T)) := (by simp [ψ, φ, dE, d, fpDim, k0b])
  have hσ_im : (E.val (σ (dE S))).im = 0 := conj_eq_iff_im.mp <| by
    have h1 := SplitK0.ringHom_apply_simpleBasis_dual.{0} ℂ ψ S
    rw [show simpleBasis C S.dual = k0b C S.dual from rfl, show simpleBasis C S = k0b C S from rfl,
      hψ S.dual, hψ S, show dE S.dual = dE S from Subtype.ext (by simp [dE, d, fpDim_dual])] at h1
    exact h1.symm
  have hnorm : ‖E.val (σ (dE S))‖ ≤ d S := by
    rw [← hψ]; simpa only [d, fpDim, k0b, SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of]
      using SplitK0.norm_ringHom_simpleBasis_le_frobeniusPerronChar.{0} ℂ ψ S
  have hz_sq : E.val zE = (E.val (σ (dE S))) ^ 2 := (by rw [← hσ, map_pow, map_pow])
  have hσ_ne : (E.val (σ (dE S))).re ≠ 0 := fun h0 => (fpPos S).ne' <| by
    have h2 := congr_arg Subtype.val (σ.injective (E.val.injective
      (by rw [map_zero, map_zero]; exact Complex.ext h0 hσ_im)) : dE S = 0)
    simpa only [dE, d, ZeroMemClass.coe_zero, ofReal_eq_zero] using h2
  have hz_re : E.val zE = (((E.val (σ (dE S))).re ^ 2 : ℝ) : ℂ) := by
    rw [hz_sq, ofReal_pow]; exact congr_arg (· ^ 2) (Complex.ext (ofReal_re _).symm (by simpa))
  exact ⟨by rw [hz_re, ofReal_im], by rw [hz_re, ofReal_re]; exact sq_pos_of_ne_zero hσ_ne,
    by rw [hz_sq, norm_pow, ofReal_re]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2⟩
/-- A nonzero object of Frobenius–Perron dimension `< 2` in a fusion category is simple. -/
theorem simple_of_frobeniusPerronDim_lt_two {X : C} (hX : ¬ IsZero X)
    (hlt : frobeniusPerronDim.{0} ℂ X < 2) : Simple X := by
  classical
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hsum := frobeniusPerronDim_eq_sum.{0} ℂ X
  have htot_lt2 : ∑ S : SC C, simpleMultiplicities X S < 2 := by
    have hle : (∑ S : SC C, (simpleMultiplicities X S : ℝ)) ≤ frobeniusPerronDim.{0} ℂ X := by
      rw [hsum]; exact Finset.sum_le_sum fun S _ => by
        nlinarith [one_le_frobeniusPerronDim ℂ (Simple.not_isZero S.repr),
          (Nat.cast_nonneg (simpleMultiplicities X S) : (0 : ℝ) ≤ _)]
    exact_mod_cast (by push_cast; linarith : ((∑ S : SC C, simpleMultiplicities X S : ℕ) : ℝ) < 2)
  have htot_ne0 : ∑ S : SC C, simpleMultiplicities X S ≠ 0 := fun h0 =>
    hX ((frobeniusPerronDim_eq_zero_iff ℂ X).mp (by
      rw [hsum]; simp [fun S => (Finset.sum_eq_zero_iff.mp h0) S (mem_univ S)]))
  have htot1 : ∑ S : SC C, simpleMultiplicities X S = 1 := (by omega)
  obtain ⟨S, -, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htot_ne0
  have hS1 : simpleMultiplicities X S = 1 := le_antisymm
    (htot1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ S)) (Nat.pos_of_ne_zero hSne)
  obtain ⟨e⟩ := (SplitK0.of_eq_of_iff_nonempty_iso X S.repr).mp <| (k0b C).repr.injective <|
    Finsupp.ext fun T => by
      rw [show (k0b C).repr = (simpleBasis C).repr from rfl, SplitK0.simpleBasis_repr_of,
        SplitK0.simpleBasis_repr_of]
      by_cases hTS : T = S; · subst hTS; simp [hS1]
      · have h0 : simpleMultiplicities X T = 0 := by
          have := Finset.add_sum_erase univ (simpleMultiplicities X) (mem_univ S)
          rw [hS1, htot1] at this
          exact (Finset.sum_eq_zero_iff.mp (by omega)) T (mem_erase.mpr ⟨hTS, mem_univ T⟩)
        simp [h0, Ne.symm hTS]
  exact Simple.of_iso e
omit [Simple (𝟙_ C)] in
private lemma basis_mul_eq_sum_of_supp (A B : SC C) (s : Finset (SC C))
    (h0 : ∀ U, U ∉ s → fc A B U = 0) : k0b C A * k0b C B = ∑ U ∈ s, (fc A B U : ℤ) • k0b C U := by
  let _ : Fintype (SC C) := Fintype.ofFinite _
  rw [show k0b C A * k0b C B = ∑ U : SC C, (fc A B U : ℤ) • k0b C U from
    SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ A B, ← sum_subset (subset_univ s)]
  intro U _ hU; rw [h0 U hU, Nat.cast_zero, zero_smul]
private lemma z3_invertible_dims {g g2 : SC C} (hgg : k0b C g * k0b C g = k0b C g2)
    (hgg2 : k0b C g * k0b C g2 = k0b C (k0e C)) :
    fpDim (k0e C) = 1 ∧ fpDim g = 1 ∧ fpDim g2 = 1 := by
  have hfe : fpDim (k0e C) = 1 :=
    (frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _)).trans
      (frobeniusPerronDim_tensorUnit ℂ)
  have hm1 := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C) hgg
  have hm2 := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ C) hgg2
  simp only [map_mul, k0b, SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] at hm1 hm2
  dsimp only [fpDim, k0e] at hfe ⊢
  rw [hfe] at hm2; have hfg : fpDim g = 1 := (by nlinarith [fpPos g, sq_nonneg (fpDim g - 1)])
  exact ⟨hfe, hfg, by dsimp only [fpDim] at hfg ⊢; rw [hfg] at hm1; linarith⟩
private lemma dim_le_of_pos_fusionCoeff {A B z : SC C} (hpos : 0 < fc A B z) :
    fpDim z ≤ fpDim A * fpDim B := by
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hm : fpDim A * fpDim B = ∑ U : SC C, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  have hle := single_le_sum (f := fun U => (fc A B U : ℝ) * fpDim U)
    (fun U _ => mul_nonneg (Nat.cast_nonneg _) (fpPos U).le) (mem_univ z)
  have : (1 : ℝ) ≤ (fc A B z : ℝ) := (by exact_mod_cast hpos); nlinarith [fpPos z]
private lemma mul_invertible_core {A B : SC C}
    (hge : ∀ z, 0 < fc A B z → fpDim A * fpDim B ≤ fpDim z) :
    ∃ z : SC C, k0b C A * k0b C B = k0b C z ∧ 0 < fc A B z ∧ fpDim z = fpDim A * fpDim B := by
  classical
  let _ : Fintype (SC C) := Fintype.ofFinite _
  have hm : fpDim A * fpDim B = ∑ U : SC C, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  obtain ⟨z, hpos⟩ : ∃ z : SC C, 0 < fc A B z := by
    by_contra hnone; push Not at hnone
    have : ∑ U : SC C, (fc A B U : ℝ) * fpDim U = 0 :=
      Finset.sum_eq_zero fun U _ => by simp [Nat.eq_zero_of_le_zero (hnone U)]
    linarith [mul_pos (fpPos A) (fpPos B)]
  have hfz : fpDim z = fpDim A * fpDim B :=
    le_antisymm (dim_le_of_pos_fusionCoeff hpos) (hge z hpos)
  have hc1 : fc A B z = 1 := by
    have hle := single_le_sum (f := fun U => (fc A B U : ℝ) * fpDim U)
      (fun U _ => mul_nonneg (Nat.cast_nonneg _) (fpPos U).le) (mem_univ z)
    have : (1 : ℝ) ≤ (fc A B z : ℝ) := (by exact_mod_cast hpos)
    exact_mod_cast (by nlinarith [fpPos z] : (fc A B z : ℝ) = 1)
  refine ⟨z, ?_, hpos, hfz⟩
  rw [basis_mul_eq_sum_of_supp A B {z} (fun U hU => by
    by_contra hne
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (s := ({z, U} : Finset _)) (subset_univ _)
      (f := fun W : SC C => (fc A B W : ℝ) * fpDim W)
      (fun W _ _ => mul_nonneg (Nat.cast_nonneg _) (fpPos W).le)
    rw [sum_pair (Ne.symm (Finset.notMem_singleton.mp hU)), ← hm, hc1, hfz] at hle2
    have : (1 : ℝ) ≤ (fc A B U : ℝ) := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    push_cast at hle2; nlinarith [fpPos U]), sum_singleton, hc1]; simp
private lemma mul_invertible_left {u w : SC C} (hfu : fpDim u = 1) :
    ∃ z : SC C, k0b C u * k0b C w = k0b C z ∧ 0 < fc u w z ∧ fpDim z = fpDim w := by
  obtain ⟨z, hbz, hz, hfz⟩ := mul_invertible_core (A := u) (B := w) fun z hz => by
    have := dim_le_of_pos_fusionCoeff (by rwa [fc_dl] : 0 < fc u.dual z w)
    rw [fpDim_dual] at this; rw [hfu, one_mul] at this ⊢; exact this
  exact ⟨z, hbz, hz, by rw [hfz, hfu, one_mul]⟩
private lemma mul_invertible_right {w u : SC C} (hfu : fpDim u = 1) :
    ∃ z : SC C, k0b C w * k0b C u = k0b C z ∧ 0 < fc w u z ∧ fpDim z = fpDim w := by
  obtain ⟨z, hbz, hz, hfz⟩ := mul_invertible_core (A := w) (B := u) fun z hz => by
    have := dim_le_of_pos_fusionCoeff (by rwa [fc_dr] : 0 < fc z u.dual w)
    rw [fpDim_dual] at this; rw [hfu, mul_one] at this ⊢; exact this
  exact ⟨z, hbz, hz, by rw [hfz, hfu, mul_one]⟩
private lemma fpDim_eq_ostrik_of_sq_C (U : SC C)
    (hU : ((fpDim U ^ 2 : ℝ) : ℂ) = (5 + (√21 : ℂ)) / 2) : fpDim U = (√3 + √7) / 2 := by
  have hsq := congr_arg Complex.re hU; simp only [ofReal_re, div_ofNat_re, add_re, re_ofNat] at hsq
  rw [← sqrt_five_add_sqrt_21, ← hsq, Real.sqrt_sq (fpPos U).le]
private lemma ostrik_decom_of_finset (R : Finset (SC C))
    (hR : ∑ S ∈ R, fpDim S ^ 2 = (15 + 3 * √21) / 2) :
    let M : Multiset ℂ := R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
    M = {(15 + 3 * (√21 : ℂ)) / 2} ∨ M = {(5 + (√21 : ℂ)) / 2, 5 + (√21 : ℂ)} ∨
    M = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} :=
  ostrik_lemma_decom _ (fun _ hα => by
    rcases mem_map.mp hα with ⟨S, _, rfl⟩; exact isTotallyPosMax_sq_frobeniusPerronDim S)
    (by
      rw [show (R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))).sum =
            ((∑ S ∈ R, fpDim S ^ 2 : ℝ) : ℂ) by
          rw [Finset.sum_eq_multiset_sum]; change (R.val.map (ofRealHom ∘ _)).sum = _
          rw [← Multiset.map_map, ← map_multiset_sum]; rfl, hR]; push_cast; ring)
end FiniteSimple
end FusionCategoryLemmas
/-! ### Section 4: Theorems A.2.1–A.2.2, Propositions A.4.1 & A.6.1, Theorem A.5.1 -/
private lemma finset_sum_three {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → M) :
    ∑ x ∈ ({a, b, c} : Finset α), f x = f a + f b + f c := by
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc]
private lemma finset_sum_four {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (f : α → M) : ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  rw [sum_insert (by simp [hab, hac, had]), finset_sum_three hbc hbd hcd, ← add_assoc, ← add_assoc]
private lemma finset_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
private lemma finset_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), finset_card_three hbc hbd hcd]
/-- Exact value of `dim C(g_{G_2}, 3)` via the trigonometric formula in Appendix A (§A.4). -/
noncomputable def dimG2Level3Formula : ℝ :=
  147 / (64 * Real.sin (π / 21) * Real.sin (4 * π / 21) * Real.sin (5 * π / 21) *
    Real.sin (π / 7) * Real.sin (2 * π / 7) * Real.sin (3 * π / 7)) ^ 2
section IzumiXu
variable (IX : Type*) [Category* IX] [Abelian IX] [Linear ℂ IX] [MonoidalCategory IX]
  [MonoidalPreadditive IX] [MonoidalLinear ℂ IX] [RigidCategory IX] [PivotalCategory IX]
  [IsFiniteSemisimpleCategory IX] [EssentiallySmall.{0} IX] [IsSphericalFusionCategory ℂ IX]
  [Simple (𝟙_ IX)] [Fintype (SimpleClasses IX)]
/-- Cited input for Prop A.4.1 (`IzX`): Theorem A.2.1(i) on `(ĝ_{G_2})_3 ⊂ (ĝ_{E_6})_1`. -/
structure IzumiXuInput where
  /-- Frobenius–Perron dimension of the algebra `A₁`. -/ dimA1 : ℝ
  dimA1_pos : 0 < dimA1
  dim_IX_eq : frobeniusPerronGlobalDim.{0} ℂ IX = dimG2Level3Formula / dimA1
  dim_IX0_eq : (3 : ℝ) = dimG2Level3Formula / dimA1 ^ 2
  /-- Invertible simple `g` of order `3` in `IX`. -/ g : SimpleClasses IX
  /-- Invertible simple `g²` of order `3` in `IX`. -/ g2 : SimpleClasses IX
  g_ne_unit : g ≠ classOf (𝟙_ IX)
  g2_ne_unit : g2 ≠ classOf (𝟙_ IX)
  g_ne_g2 : g ≠ g2
  g_mul_g : simpleBasis.{0} IX g * simpleBasis.{0} IX g = simpleBasis.{0} IX g2
  g_mul_g2 : simpleBasis.{0} IX g * simpleBasis.{0} IX g2 = simpleBasis.{0} IX (classOf (𝟙_ IX))
variable {IX}
/-- **Proposition A.4.1** (`IzX`): `IX` has simples `1, g, g², X` with `FPdim(X) = (3+√21)/2`. -/
theorem prop_izumi_xu (h : IzumiXuInput IX) :
    h.dimA1 = (7 + √21) / 2 ∧ frobeniusPerronGlobalDim.{0} ℂ IX = (21 + 3 * √21) / 2 ∧
    ∃ X : SimpleClasses IX, let e := classOf (𝟙_ IX); let b := simpleBasis.{0} IX
      X ≠ e ∧ X ≠ h.g ∧ X ≠ h.g2 ∧ (∀ S : SimpleClasses IX, S = e ∨ S = h.g ∨ S = h.g2 ∨ S = X) ∧
      frobeniusPerronDim.{0} ℂ X.repr = (3 + √21) / 2 ∧
      b h.g * b X = b X ∧ b h.g2 * b X = b X ∧ b X * b h.g = b X ∧ b X * b h.g2 = b X ∧
      b X * b X = b e + b h.g + b h.g2 + (3 : ℤ) • b X := by
  classical
  have hG2 : dimG2Level3Formula = 3 * ((7 + √21) / 2) ^ 2 := dim_G2_level3_eq
  have hdimA1 : h.dimA1 = (7 + √21) / 2 := by
    have h1 := h.dim_IX0_eq; rw [hG2, eq_div_iff (pow_ne_zero 2 h.dimA1_pos.ne')] at h1
    nlinarith [h.dimA1_pos, s21_pos]
  have hdimIX : frobeniusPerronGlobalDim.{0} ℂ IX = (21 + 3 * √21) / 2 := by
    rw [h.dim_IX_eq, hG2, hdimA1]; field_simp [(by positivity : (7 + √21) / 2 ≠ 0)]; ring
  set e := k0e IX; set b := k0b IX
  obtain ⟨hfe, hfg, hfg2⟩ := z3_invertible_dims h.g_mul_g h.g_mul_g2
  let P : Finset (SC IX) := {e, h.g, h.g2}; let R := univ \ P
  have hR_sum : ∑ S ∈ R, fpDim S ^ 2 = (15 + 3 * √21) / 2 := by
    have : ∑ S ∈ R, fpDim S ^ 2 + ∑ S ∈ P, fpDim S ^ 2 = frobeniusPerronGlobalDim.{0} ℂ IX := by
      rw [frobeniusPerronGlobalDim_def, ← Finset.sum_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (subset_univ P)]
    rw [finset_sum_three h.g_ne_unit.symm h.g2_ne_unit.symm h.g_ne_g2, hfe, hfg, hfg2] at this
    linarith
  let S_mult : Multiset ℂ := R.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
  have hcase1 : S_mult = {(15 + 3 * (√21 : ℂ)) / 2} := by
    have hno_23 : (5 + (√21 : ℂ)) / 2 ∈ S_mult →
        (∀ α ∈ S_mult, α = (5 + (√21 : ℂ)) / 2 ∨ α = 5 + (√21 : ℂ)) → False := by
      intro hmem1 hmem23; rcases mem_map.mp hmem1 with ⟨S₁, _, hS₁⟩
      set d1 := (√3 + √7) / 2; set d2 := √(5 + √21)
      have hd1 : fpDim S₁ = d1 := fpDim_eq_ostrik_of_sq_C S₁ hS₁
      have hvals (U : SC IX) : fpDim U = 1 ∨ fpDim U = d1 ∨ fpDim U = d2 := by
        by_cases hUP : U ∈ P
        · simp only [P, mem_insert, Finset.mem_singleton] at hUP
          rcases hUP with rfl | rfl | rfl <;> exact Or.inl ‹_›
        · rcases hmem23 _ (mem_map.mpr ⟨U, mem_sdiff.mpr ⟨mem_univ U, hUP⟩, rfl⟩) with hU1 | hU2
          · exact Or.inr (Or.inl (fpDim_eq_ostrik_of_sq_C U hU1))
          · right; right; have hsq := congr_arg Complex.re hU2
            simp only [ofReal_re, add_re, re_ofNat] at hsq
            simp only [d2]; rw [← hsq, Real.sqrt_sq (fpPos U).le]
      refine ostrik_decom_case2_not_closed
        ⟨∑ U : SC IX, if fpDim U = 1 then (fc S₁ S₁ U : ℤ) else 0,
         ∑ U : SC IX, if fpDim U ≠ 1 ∧ fpDim U = d1 then (fc S₁ S₁ U : ℤ) else 0,
         ∑ U : SC IX, if fpDim U ≠ 1 ∧ fpDim U ≠ d1 then (fc S₁ S₁ U : ℤ) else 0, ?_⟩
      change d1 ^ 2 = _; conv_lhs => rw [sq, ← hd1] -- fold d1
      rw [show fpDim S₁ * fpDim S₁ = ∑ U : SC IX, (fc S₁ S₁ U : ℝ) * fpDim U from
        frobeniusPerronDim_mul_eq_sum_fusionCoeff S₁ S₁]
      simp only [Int.cast_sum, sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun U _ => ?_
      by_cases h1 : fpDim U = 1
      · simp [h1]
      · by_cases h2 : fpDim U = d1
        · simp only [ne_eq, h1, not_false_eq_true, true_and, ↓reduceIte]; simp [h2, d1]
        · have h3 := (hvals U).resolve_left h1 |>.resolve_left h2
          simp only [ne_eq, h1, h2, not_false_eq_true, and_self, and_false, ↓reduceIte]
          rw [h3]; simp [d2]
    have hdec : S_mult = _ ∨ S_mult = _ ∨ S_mult = _ := ostrik_decom_of_finset R hR_sum
    rcases hdec with h1 | h2 | h3
    · exact h1
    · exact (hno_23 (by rw [h2]; exact Multiset.mem_cons_self _ _) fun α hα => by
        rw [h2] at hα; exact (mem_cons.mp hα).elim Or.inl fun h' =>
          Or.inr (Multiset.mem_singleton.mp h')).elim
    · exact (hno_23 (by rw [h3]; exact Multiset.mem_cons_self _ _) fun α hα => by
        rw [h3] at hα; exact (mem_cons.mp hα).elim Or.inl fun h' =>
          (mem_cons.mp h').elim Or.inl fun h'' => Or.inl (Multiset.mem_singleton.mp h'')).elim
  obtain ⟨X, hRX⟩ := card_eq_one.mp (by simpa [S_mult] using congr_arg Multiset.card hcase1)
  have hX_notP : X ∉ P := (mem_sdiff.mp (hRX ▸ Finset.mem_singleton_self X)).right
  have hXne (u : SC IX) (hu : u ∈ P) : X ≠ u := fun h => hX_notP (h ▸ hu)
  have hXe := hXne e (by simp [P]); have hXg := hXne h.g (by simp [P])
  have hXg2 := hXne h.g2 (by simp [P])
  have hall (S : SC IX) : S = e ∨ S = h.g ∨ S = h.g2 ∨ S = X :=
    if hSP : S ∈ P then by simp only [P, mem_insert, Finset.mem_singleton] at hSP; tauto
    else Or.inr <| Or.inr <| Or.inr <|
      Finset.mem_singleton.mp (hRX ▸ mem_sdiff.mpr ⟨mem_univ S, hSP⟩)
  have hfX : fpDim X = (3 + √21) / 2 := by
    rw [hRX, sum_singleton] at hR_sum
    rw [← sqrt_fifteen_add_three_sqrt_21, ← hR_sum, Real.sqrt_sq (fpPos X).le]
  have h_uniq_X (S : SC IX) (hS : fpDim S = (3 + √21) / 2) : S = X := by
    rcases hall S with rfl | rfl | rfl | rfl <;> first | rfl | nlinarith [s21_pos]
  have hX_dual : X.dual = X := h_uniq_X X.dual (by rw [fpDim_dual, hfX])
  have h_g_X : b h.g * b X = b X := by
    obtain ⟨z, hz, _, hfz⟩ := mul_invertible_left hfg (w := X)
    rwa [h_uniq_X z (hfz.trans hfX)] at hz
  have h_g2_X : b h.g2 * b X = b X := (by rw [← h.g_mul_g, mul_assoc, h_g_X, h_g_X])
  have h_X_g : b X * b h.g = b X := by
    obtain ⟨z, hz, _, hfz⟩ := mul_invertible_right hfg (w := X)
    rwa [h_uniq_X z (hfz.trans hfX)] at hz
  have h_X_g2 : b X * b h.g2 = b X := (by rw [← h.g_mul_g, ← mul_assoc, h_X_g, h_X_g])
  have h_X_X : b X * b X = b e + b h.g + b h.g2 + (3 : ℤ) • b X := by
    have hNe : fc X X e = 1 := (by rw [fc_unit, hX_dual]; simp)
    have hNu {u : SC IX} (hu : b X * b u = b X) : fc X X u = 1 := by
      rw [← hX_dual, fc_dl, hX_dual]; exact fusionCoeff_of_mul_basis hu
    have hNg := hNu h_X_g; have hNg2 := hNu h_X_g2
    have huniv : (univ : Finset (SC IX)) = {e, h.g, h.g2, X} := by
      ext U; simp only [mem_univ, mem_insert, Finset.mem_singleton, true_iff]; exact hall U
    have hNX : fc X X X = 3 := by
      have hm : fpDim X * fpDim X = ∑ U : SC IX, (fc X X U : ℝ) * fpDim U :=
        frobeniusPerronDim_mul_eq_sum_fusionCoeff X X
      rw [huniv, finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm hXe.symm
        h.g_ne_g2 hXg.symm hXg2.symm, hNe, hNg, hNg2, hfe, hfg, hfg2, hfX] at hm
      exact_mod_cast (by nlinarith [sq_s21, s21_pos] : (fc X X X : ℝ) = 3)
    rw [show b X * b X = ∑ U : SC IX, (fc X X U : ℤ) • b U from
      SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ X X, huniv,
      finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm hXe.symm h.g_ne_g2 hXg.symm hXg2.symm,
      hNe, hNg, hNg2, hNX]; simp only [Nat.cast_one, one_smul, Nat.cast_ofNat]; rfl
  exact ⟨hdimA1, hdimIX, X, hXe, hXg, hXg2, hall, hfX, h_g_X, h_g2_X, h_X_g, h_X_g2, h_X_X⟩
end IzumiXu
section OstrikTheory
variable (V : Type*) [Category* V] [Abelian V] [Linear ℂ V] [MonoidalCategory V]
  [MonoidalPreadditive V] [MonoidalLinear ℂ V] [RigidCategory V] [PivotalCategory V]
  [IsFiniteSemisimpleCategory V] [EssentiallySmall.{0} V] [IsSphericalFusionCategory ℂ V]
  [Simple (𝟙_ V)] [Fintype (SimpleClasses V)]
/-- Cited input data for Theorem A.5.1 and Proposition A.6.1 (Thm A.2.2, Rmk A.4.3, ENO 8.49). -/
structure OstrikCategoryInput where
  /-- `ℤ/2ℤ`-grading on simple classes of `V`. -/ deg : SimpleClasses V → ZMod 2
  deg_unit : deg (classOf (𝟙_ V)) = 0
  deg_mul : ∀ S T U : SimpleClasses V, 0 < fusionCoeff ℂ S T U → deg U = deg S + deg T
  deg_dual : ∀ S : SimpleClasses V, deg S.dual = deg S
  /-- Invertible simple `g` in `V₀`. -/ g : SimpleClasses V
  /-- Invertible simple `g²` in `V₀`. -/ g2 : SimpleClasses V
  /-- Non-invertible simple `X` in `V₀`. -/ X : SimpleClasses V
  g_deg : deg g = 0
  g2_deg : deg g2 = 0
  X_deg : deg X = 0
  g_ne_unit : g ≠ classOf (𝟙_ V)
  g2_ne_unit : g2 ≠ classOf (𝟙_ V)
  X_ne_unit : X ≠ classOf (𝟙_ V)
  g_ne_g2 : g ≠ g2
  g_ne_X : g ≠ X
  g2_ne_X : g2 ≠ X
  V0_complete : ∀ S : SimpleClasses V, deg S = 0 → S = classOf (𝟙_ V) ∨ S = g ∨ S = g2 ∨ S = X
  g_mul_g : simpleBasis.{0} V g * simpleBasis.{0} V g = simpleBasis.{0} V g2
  g_mul_g2 : simpleBasis.{0} V g * simpleBasis.{0} V g2 = simpleBasis.{0} V (classOf (𝟙_ V))
  X_mul_X : simpleBasis.{0} V X * simpleBasis.{0} V X = simpleBasis.{0} V (classOf (𝟙_ V)) +
    simpleBasis.{0} V g + simpleBasis.{0} V g2 + (3 : ℤ) • simpleBasis.{0} V X
  /-- Object `M` of Frobenius–Perron dimension `√3` in `V`. -/ mObj : V
  mObj_dim : frobeniusPerronDim.{0} ℂ mObj = √3
  eno_lemma_8_49 : (∀ x y : SplitK0.{0} V, x * y = y * x) →
    ∀ x : SplitK0.{0} V, ∃ n : ℕ, 0 < n ∧ SplitK0.dual (n • x) = n • x
variable {V}
private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma ostrik_g2_mul_g (h : OstrikCategoryInput V) :
    k0b V h.g2 * k0b V h.g = k0b V (k0e V) := by rw [← h.g_mul_g, mul_assoc, h.g_mul_g, h.g_mul_g2]
private lemma ostrik_g2_mul_g2 (h : OstrikCategoryInput V) :
    k0b V h.g2 * k0b V h.g2 = k0b V h.g := by
  conv_lhs => arg 1; rw [← h.g_mul_g]
  rw [mul_assoc, h.g_mul_g2, ← SplitK0.one_eq_simpleBasis, mul_one]
private lemma ostrik_V0_filter [DecidableEq (SC V)] (h : OstrikCategoryInput V) :
    univ.filter (fun Z : SC V => h.deg Z = 0) = {k0e V, h.g, h.g2, h.X} := by
  ext Z; simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_singleton]
  exact ⟨h.V0_complete Z, fun hZ => by
    rcases hZ with rfl | rfl | rfl | rfl; exacts [h.deg_unit, h.g_deg, h.g2_deg, h.X_deg]⟩
private lemma ostrik_V0_dims (h : OstrikCategoryInput V) :
    fpDim (k0e V) = 1 ∧ fpDim h.g = 1 ∧ fpDim h.g2 = 1 ∧ fpDim h.X = (3 + √21) / 2 ∧
    h.g.dual = h.g2 ∧ h.g2.dual = h.g ∧ h.X.dual = h.X := by
  classical
  obtain ⟨hfe, hfg, hfg2⟩ := z3_invertible_dims h.g_mul_g h.g_mul_g2
  have hfX : fpDim h.X = (3 + √21) / 2 := by
    have hm := congr_arg (SplitK0.frobeniusPerronChar.{0} ℂ V) h.X_mul_X
    rw [map_mul, map_add, map_add, map_add, map_zsmul, zsmul_eq_mul, Int.cast_ofNat] at hm
    simp only [SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] at hm -- fold fpDim
    change fpDim h.X * fpDim h.X = fpDim (k0e V) + fpDim h.g + fpDim h.g2 + 3 * fpDim h.X at hm
    rw [hfe, hfg, hfg2] at hm
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by nlinarith [sq_s21] : (fpDim h.X - 3 / 2) ^ 2 = (√21 / 2) ^ 2)).elim
      (fun _ => by linarith) (fun _ => by nlinarith [s21_pos, fpPos h.X])
  have hg_dual : h.g.dual = h.g2 := by
    have h1 := fusionCoeff_of_mul_basis h.g_mul_g2; rw [fc_unit] at h1; split_ifs at h1 with heq
    exact (congr_arg SimpleClasses.dual heq).trans (SimpleClasses.dual_dual h.g2)
  have hX_dual : h.X.dual = h.X := by
    have hfd : fpDim h.X.dual = (3 + √21) / 2 := (by rw [fpDim_dual, hfX])
    have hne1 : (3 + √21) / 2 ≠ 1 := (by nlinarith [s21_pos])
    rcases h.V0_complete h.X.dual (by rw [h.deg_dual, h.X_deg]) with heq | heq | heq | heq
    exacts [absurd (by rw [heq, show fpDim (k0e V) = 1 from hfe] at hfd; exact hfd.symm) hne1,
      absurd (by rw [heq, hfg] at hfd; exact hfd.symm) hne1,
      absurd (by rw [heq, hfg2] at hfd; exact hfd.symm) hne1, heq]
  exact ⟨hfe, hfg, hfg2, hfX, hg_dual, by rw [← hg_dual, SimpleClasses.dual_dual], hX_dual⟩
private lemma ostrik_sum_deg0_mul (h : OstrikCategoryInput V) {A B : SC V}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1) :
    fpDim A * fpDim B = (fc A B (k0e V) : ℝ) + (fc A B h.g : ℝ) + (fc A B h.g2 : ℝ) +
      (fc A B h.X : ℝ) * ((3 + √21) / 2) ∧ ∀ Z : SC V, h.deg Z ≠ 0 → fc A B Z = 0 := by
  classical
  obtain ⟨hfe, hfg, hfg2, hfX, -, -, -⟩ := ostrik_V0_dims h
  have hZ0 (Z : SC V) (hZ : h.deg Z ≠ 0) : fc A B Z = 0 := by
    by_contra hne; have hd0 := h.deg_mul A B Z (Nat.pos_of_ne_zero hne)
    rw [hAd, hBd, show (1 + 1 : ZMod 2) = 0 by decide] at hd0; exact hZ hd0
  have hm : fpDim A * fpDim B = ∑ U : SC V, (fc A B U : ℝ) * fpDim U :=
    frobeniusPerronDim_mul_eq_sum_fusionCoeff A B
  rw [← sum_subset (subset_univ (univ.filter (fun Z => h.deg Z = 0)))
    (fun Z _ hZ => by simp [hZ0 Z (by simpa using hZ)]), ostrik_V0_filter h,
    finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm
      h.g_ne_g2 h.g_ne_X h.g2_ne_X, hfe, hfg, hfg2, hfX] at hm; exact ⟨by linarith, hZ0⟩
private lemma ostrik_mul_deg1_eq (h : OstrikCategoryInput V) {A B : SC V}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1) :
    k0b V A * k0b V B = (fc A B (k0e V) : ℤ) • k0b V (k0e V) + (fc A B h.g : ℤ) • k0b V h.g +
      (fc A B h.g2 : ℤ) • k0b V h.g2 + (fc A B h.X : ℤ) • k0b V h.X := by
  classical
  rw [basis_mul_eq_sum_of_supp A B {k0e V, h.g, h.g2, h.X} fun U hU =>
    (ostrik_sum_deg0_mul h hAd hBd).right U fun h0 => hU (by
      rcases h.V0_complete U h0 with rfl | rfl | rfl | rfl <;> simp [k0e]),
    finset_sum_four h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm
      h.g_ne_g2 h.g_ne_X h.g2_ne_X]
private lemma ostrik_deg0_coeffs_of_prod (h : OstrikCategoryInput V) {A B : SC V} {m : ℕ}
    (hAd : h.deg A = 1) (hBd : h.deg B = 1)
    (hAB : fpDim A * fpDim B = ((2 * m + 3 : ℕ) + √21) / 2) :
    fc A B h.X = 1 ∧ fc A B (k0e V) + fc A B h.g + fc A B h.g2 = m := by
  obtain ⟨hm, -⟩ := ostrik_sum_deg0_mul h hAd hBd; rw [hAB] at hm
  have hrat := rat_linear_indep_sqrt_21
    (q₁ := (fc A B (k0e V) : ℚ) + (fc A B h.g : ℚ) + (fc A B h.g2 : ℚ) + (3 / 2 : ℚ) * fc A B h.X)
    (r₁ := (1 / 2 : ℚ) * fc A B h.X) (q₂ := (m : ℚ) + 3 / 2) (r₂ := 1 / 2)
    (by push_cast at hm ⊢; linarith)
  have hNX : fc A B h.X = 1 := (by exact_mod_cast (by linarith [hrat.right] : (fc A B h.X : ℚ) = 1))
  have h1 := hrat.left; rw [hNX] at h1
  exact ⟨hNX, by exact_mod_cast (by push_cast at h1 ⊢; linarith :
    ((fc A B (k0e V) + fc A B h.g + fc A B h.g2 : ℕ) : ℚ) = m)⟩
private lemma ostrik_V1_dim_eq_V0 (h : OstrikCategoryInput V) (T : SC V) (hT : h.deg T = 1) :
    ∑ S ∈ univ.filter (fun S => h.deg S = 1), fpDim S ^ 2 =
      ∑ S ∈ univ.filter (fun S => h.deg S = 0), fpDim S ^ 2 := by
  let F (c : ZMod 2) := univ.filter (fun S : SC V => h.deg S = c)
  have hfilt (A B : SC V) (c : ZMod 2) (hc : h.deg A + h.deg B = c) :
      fpDim A * fpDim B = ∑ U ∈ F c, (fc A B U : ℝ) * fpDim U := by
    rw [show fpDim A * fpDim B = ∑ U : SC V, (fc A B U : ℝ) * fpDim U from
      frobeniusPerronDim_mul_eq_sum_fusionCoeff A B, sum_filter]
    refine sum_congr rfl fun U _ => ?_; split_ifs with hU
    exacts [rfl, by simp [show fc A B U = 0 by
      by_contra hne; exact hU ((h.deg_mul A B U (Nat.pos_of_ne_zero hne)).trans hc)]]
  have heq : fpDim T * ∑ S ∈ F 0, fpDim S ^ 2 = fpDim T * ∑ U ∈ F 1, fpDim U ^ 2 := calc
    _ = ∑ S ∈ F 0, ∑ U ∈ F 1, (fc T S U : ℝ) * fpDim S * fpDim U := by
      rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
      rw [sq, ← mul_assoc, hfilt T S 1 (by rw [hT, (mem_filter.mp hS).right, add_zero]), sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm, mul_sum]; refine sum_congr rfl fun U hU => ?_
      have hm := hfilt T.dual U 0 (by rw [h.deg_dual, hT, (mem_filter.mp hU).right]; decide)
      rw [fpDim_dual] at hm; simp_rw [← fc_dl T U]; rw [← sum_mul, ← hm]; ring
  nlinarith [fpPos T]
private lemma ostrik_exists_fixed_of_involution {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → α) (hf : Function.Involutive f)
    (hclosed : ∀ x, (x = a ∨ x = b ∨ x = c) → (f x = a ∨ f x = b ∨ f x = c)) :
    ∃ x, (x = a ∨ x = b ∨ x = c) ∧ f x = x := by
  by_contra hno; push Not at hno
  have h1 := hf a; have h2 := hf b; have h3 := hf c
  rcases hclosed a (by simp) with ha | ha | ha <;> rcases hclosed b (by simp) with hb | hb | hb <;>
    rcases hclosed c (by simp) with hc | hc | hc <;> simp_all
private lemma ostrik_comm_K0_absurd (h : OstrikCategoryInput V) {M v gv g2v : SC V}
    (hall : ∀ S : SC V, S = k0e V ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v)
    (hg_dual : h.g.dual = h.g2) (h_g_v : k0b V h.g * k0b V v = k0b V gv)
    (h_g2_v : k0b V h.g2 * k0b V v = k0b V g2v)
    (hvv : k0b V v * k0b V v = k0b V (k0e V) + k0b V h.X)
    (hXv : k0b V h.X * k0b V v = k0b V M + k0b V v + k0b V gv + k0b V g2v)
    (hcomm_gv : k0b V v * k0b V h.g = k0b V h.g * k0b V v) : False := by
  set b := k0b V; set R := Subring.closure ({b h.g, b v} : Set (SplitK0.{0} V))
  have hgR : b h.g ∈ R := Subring.subset_closure (by simp)
  have hvR : b v ∈ R := Subring.subset_closure (by simp)
  have heR : b (k0e V) ∈ R := (by rw [← SplitK0.one_eq_simpleBasis]; exact one_mem R)
  have hg2R : b h.g2 ∈ R := h.g_mul_g ▸ mul_mem hgR hgR
  have hXR : b h.X ∈ R := (by rw [eq_sub_of_add_eq' hvv.symm]; exact sub_mem (mul_mem hvR hvR) heR)
  have hgvR : b gv ∈ R := h_g_v ▸ mul_mem hgR hvR; have hg2vR := h_g2_v ▸ mul_mem hg2R hvR
  have hMR : b M ∈ R := by
    rw [show b M = b h.X * b v - b v - b gv - b g2v by rw [hXv]; abel]
    exact sub_mem (sub_mem (sub_mem (mul_mem hXR hvR) hvR) hgvR) hg2vR
  have htop : R = ⊤ := eq_top_iff.mpr fun x _ => by
    rw [← b.sum_repr x]; refine sum_mem fun S _ => zsmul_mem ?_ _
    rcases hall S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcent (a : SplitK0.{0} V) (hag : b h.g * a = a * b h.g) (hav : b v * a = a * b v)
      (y : SplitK0.{0} V) : y * a = a * y :=
    Subring.closure_induction (p := fun z _ => z * a = a * z)
      (fun _ hz => (Set.mem_insert_iff.mp hz).elim (· ▸ hag) fun h' =>
        (Set.mem_singleton_iff.mp h') ▸ hav)
      (by simp) (by simp) (fun _ _ _ _ hx hy => by rw [add_mul, mul_add, hx, hy])
      (fun _ _ hx => by rw [neg_mul, mul_neg, hx])
      (fun _ _ _ _ hx hy => by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc])
      (by change y ∈ R; rw [htop]; trivial)
  obtain ⟨n, hn_pos, hn_dual⟩ := h.eno_lemma_8_49 (fun x y =>
    hcent y (hcent (b h.g) rfl hcomm_gv y).symm (hcent (b v) hcomm_gv.symm rfl y).symm x) (b h.g)
  rw [map_nsmul, SplitK0.dual_simpleBasis, hg_dual] at hn_dual
  have hcoord := congr_arg (fun x => b.repr x h.g) hn_dual
  rw [map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply, b.repr_self, b.repr_self,
    single_eq_of_ne h.g_ne_g2, single_eq_same, smul_zero, nsmul_eq_mul, mul_one] at hcoord; omega
private lemma ostrik_XM_sq (h : OstrikCategoryInput V) {M : SC V} (hX_dual : h.X.dual = h.X)
    (hgM : k0b V h.g * k0b V M = k0b V M) (hg2M : k0b V h.g2 * k0b V M = k0b V M)
    (hXM_M : fc h.X M M = 0) : ∑ U : SC V, fc h.X M U ^ 2 = 3 := by
  set b := k0b V
  have hlhs : b.repr ((b h.X * b h.X) * b M) M = 3 := by
    rw [h.X_mul_X, add_mul, add_mul, add_mul, smul_mul_assoc, ← SplitK0.one_eq_simpleBasis,
      one_mul, hgM, hg2M, map_add, map_add, map_add, map_zsmul]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, b.repr_self, single_eq_same]
    rw [show b.repr (b h.X * b M) M = 0 by rw [repr_mul_basis, hXM_M]; rfl]; norm_num
  have hrhs : b.repr ((b h.X * b h.X) * b M) M = ∑ U, (fc h.X M U : ℤ) ^ 2 := by
    rw [mul_assoc, SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ h.X M, mul_sum,
      map_sum, show (∑ U : SC V, b.repr (b h.X * ((fc h.X M U : ℤ) • b U))) M =
        ∑ U : SC V, b.repr (b h.X * ((fc h.X M U : ℤ) • b U)) M from
        map_sum (AddMonoidHom.mk' (fun f : SC V →₀ ℤ => f M) fun _ _ => rfl) _ _]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, repr_mul_basis,
      (by simpa [hX_dual] using (fc_dl h.X M U).symm : fc h.X U M = fc h.X M U), sq]; rfl
  exact_mod_cast (by push_cast; exact hrhs.symm.trans hlhs : ((∑ U, fc h.X M U ^ 2 : ℕ) : ℤ) = 3)
/-- **Theorem A.5.1** (Ostrik): `V₁` consists of one self-dual simple `M` of dimension `√3` and
three simples `V₁, V₂, V₃` of dimension `(√3 + √7) / 2`, with `M² = 1 ⊕ g ⊕ g²` and `X M = ∑ Vᵢ`. -/
theorem thm_ostrik_main (h : OstrikCategoryInput V) :
    ∃ (M V₁ V₂ V₃ : SimpleClasses V), let b := simpleBasis.{0} V
      h.deg M = 1 ∧ h.deg V₁ = 1 ∧ h.deg V₂ = 1 ∧ h.deg V₃ = 1 ∧
      M ≠ V₁ ∧ M ≠ V₂ ∧ M ≠ V₃ ∧ V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      (∀ S : SimpleClasses V, h.deg S = 1 → S = M ∨ S = V₁ ∨ S = V₂ ∨ S = V₃) ∧
      frobeniusPerronDim.{0} ℂ M.repr = √3 ∧ frobeniusPerronDim.{0} ℂ V₁.repr = (√3 + √7) / 2 ∧
      frobeniusPerronDim.{0} ℂ V₂.repr = (√3 + √7) / 2 ∧
      frobeniusPerronDim.{0} ℂ V₃.repr = (√3 + √7) / 2 ∧
      M.dual = M ∧ b M * b M = b (classOf (𝟙_ V)) + b h.g + b h.g2 ∧
      b h.X * b M = b V₁ + b V₂ + b V₃ := by
  classical
  obtain ⟨hfe, hfg, hfg2, hfX, -, -, hX_dual⟩ := ostrik_V0_dims h
  set e := k0e V; set b := k0b V; set d := (√3 + √7) / 2
  have : Simple h.mObj := simple_of_frobeniusPerronDim_lt_two
    (by rw [← frobeniusPerronDim_pos_iff ℂ, h.mObj_dim]; exact s3_pos)
    (by rw [h.mObj_dim]; nlinarith [sq_s3, s3_pos])
  set M : SC V := classOf h.mObj
  have hfM : fpDim M = √3 := by
    rw [fpDim, frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _), h.mObj_dim]
  have hM_deg : h.deg M = 1 := (zmod2_eq_zero_or_one _).elim (fun h0 => False.elim <| by
    have : fpDim M = 1 ∨ fpDim M = (3 + √21) / 2 := by
      rcases h.V0_complete M h0 with heq | heq | heq | heq
      exacts [Or.inl (by rw [heq]; exact hfe), Or.inl (by rw [heq]; exact hfg),
        Or.inl (by rw [heq]; exact hfg2), Or.inr (by rw [heq]; exact hfX)]
    rcases this with h1 | h1 <;> nlinarith [sq_s3, s3_pos, sq_s21, s21_pos]) id
  have hMdual_deg : h.deg M.dual = 1 := (by rw [h.deg_dual, hM_deg])
  obtain ⟨hMMd_dim, -⟩ := ostrik_sum_deg0_mul h hM_deg hMdual_deg
  rw [hfM, fpDim_dual, hfM] at hMMd_dim
  have hMMd_X : fc M M.dual h.X = 0 := by
    by_contra hne; have : (1 : ℝ) ≤ fc M M.dual h.X := (by exact_mod_cast Nat.pos_of_ne_zero hne)
    nlinarith [sq_s3, sq_s21, s21_pos, Nat.cast_nonneg (α := ℝ) (fc M M.dual h.g),
      Nat.cast_nonneg (α := ℝ) (fc M M.dual h.g2)]
  have hMMd_sum : fc M M.dual h.g + fc M M.dual h.g2 = 2 := by
    rw [fc_unit, SimpleClasses.dual_dual, hMMd_X] at hMMd_dim; simp only [ite_true] at hMMd_dim
    exact_mod_cast (by push_cast; nlinarith [sq_s3] :
      ((fc M M.dual h.g + fc M M.dual h.g2 : ℕ) : ℝ) = 2)
  have h_g_M : b h.g * b M = b M := by
    have hfix (u : SC V) (hfu : fpDim u = 1) (hp : 0 < fc u M M) : b u * b M = b M := by
      obtain ⟨z, hz, _, _⟩ := mul_invertible_left hfu (w := M)
      have := congr_arg (fun x => b.repr x M) hz
      rw [repr_mul_basis, b.repr_self, single_apply] at this
      split_ifs at this with heq <;> [exact heq ▸ hz; omega]
    rcases (by have := fc_dr M M h.g; have := fc_dr M M h.g2; omega :
        0 < fc h.g M M ∨ 0 < fc h.g2 M M) with h1 | h2
    · exact hfix h.g hfg h1
    · have hg2M := hfix h.g2 hfg2 h2; rw [← ostrik_g2_mul_g2 h, mul_assoc, hg2M, hg2M]
  have h_g2_M : b h.g2 * b M = b M := (by rw [← h.g_mul_g, mul_assoc, h_g_M, h_g_M])
  have hXM_M : fc h.X M M = 0 := (by rw [← fc_dr M M h.X]; exact hMMd_X)
  have hXM_sq := ostrik_XM_sq h hX_dual h_g_M h_g2_M hXM_M
  let S_XM : Finset (SC V) := univ.filter (fun U => 0 < fc h.X M U)
  have hXM_le1 (U : SC V) : fc h.X M U ≤ 1 := by
    have := single_le_sum (f := fun W => fc h.X M W ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ U)
    rw [hXM_sq] at this; nlinarith
  have hXM_card : S_XM.card = 3 := by
    simpa using (show ∑ U ∈ S_XM, 1 = 3 by
      rw [← hXM_sq, sum_filter]; refine sum_congr rfl fun U _ => ?_
      have := hXM_le1 U; split_ifs <;> nlinarith)
  obtain ⟨V₁, V₂, V₃, h12, h13, h23, hS_XM_eq⟩ := card_eq_three.mp hXM_card
  have hV_mem (U : SC V) (hU : U ∈ ({V₁, V₂, V₃} : Finset _)) :
      h.deg U = 1 ∧ U ≠ M ∧ fc h.X M U = 1 := by
    have hp : 0 < fc h.X M U := (mem_filter.mp (hS_XM_eq ▸ hU : U ∈ S_XM)).right
    have hdU := h.deg_mul h.X M U hp; rw [h.X_deg, hM_deg, zero_add] at hdU
    exact ⟨hdU, fun heq => by rw [heq, hXM_M] at hp; omega, by have := hXM_le1 U; omega⟩
  have hV1 := hV_mem V₁ (by simp); have hV2 := hV_mem V₂ (by simp); have hV3 := hV_mem V₃ (by simp)
  let V1_set := univ.filter (fun S : SC V => h.deg S = 1); let R1 := V1_set.erase M
  have hR1_sum : ∑ S ∈ R1, fpDim S ^ 2 = (15 + 3 * √21) / 2 := by
    have hsp := Finset.add_sum_erase V1_set (fun S => fpDim S ^ 2)
      (mem_filter.mpr ⟨mem_univ M, hM_deg⟩)
    rw [hfM, sq_s3, ostrik_V1_dim_eq_V0 h M hM_deg, ostrik_V0_filter h, finset_sum_four
      h.g_ne_unit.symm h.g2_ne_unit.symm h.X_ne_unit.symm h.g_ne_g2 h.g_ne_X h.g2_ne_X,
      hfe, hfg, hfg2, hfX] at hsp; nlinarith [sq_s21]
  have hsub3 : ({V₁, V₂, V₃} : Finset (SC V)) ⊆ R1 := fun U hU => mem_erase.mpr
    ⟨(hV_mem U hU).right.left, mem_filter.mpr ⟨mem_univ U, (hV_mem U hU).left⟩⟩
  have hR1_ge3 : 3 ≤ R1.card := finset_card_three h12 h13 h23 ▸ card_le_card hsub3
  let S1_mult : Multiset ℂ := R1.val.map (fun S => ((fpDim S ^ 2 : ℝ) : ℂ))
  have hS1_case3 : S1_mult = {(5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2, (5 + (√21 : ℂ)) / 2} := by
    have hdec : S1_mult = _ ∨ S1_mult = _ ∨ S1_mult = _ := ostrik_decom_of_finset R1 hR1_sum
    have hcs : S1_mult.card = R1.card := by simp [S1_mult]
    rcases hdec with h1 | h2 | h3
    · have := congr_arg Multiset.card h1; rw [hcs, Multiset.card_singleton] at this; omega
    · have := congr_arg Multiset.card h2; rw [hcs, Multiset.card_pair] at this; omega
    · exact h3
  have hR1_eq : R1 = {V₁, V₂, V₃} := (Finset.eq_of_subset_of_card_le hsub3 (by
    have : R1.card = 3 := (by simpa [S1_mult] using congr_arg Multiset.card hS1_case3)
    rw [finset_card_three h12 h13 h23]; omega)).symm
  have hV_dim (U : SC V) (hU : U ∈ ({V₁, V₂, V₃} : Finset _)) : fpDim U = d :=
    fpDim_eq_ostrik_of_sq_C U <| by
      have hUm : ((fpDim U ^ 2 : ℝ) : ℂ) ∈ S1_mult := mem_map.mpr ⟨U, hR1_eq ▸ hU, rfl⟩
      rw [hS1_case3] at hUm
      exact (mem_cons.mp hUm).elim id fun h' => (mem_cons.mp h').elim id Multiset.mem_singleton.mp
  have hmemV3 (S : SC V) (hS1 : h.deg S = 1) (hSM : S ≠ M) : S = V₁ ∨ S = V₂ ∨ S = V₃ := by
    have hSR : S ∈ R1 := mem_erase.mpr ⟨hSM, mem_filter.mpr ⟨mem_univ _, hS1⟩⟩
    simpa only [hR1_eq, mem_insert, Finset.mem_singleton] using hSR
  have hM_dual : M.dual = M := by
    by_contra hne; rcases hmemV3 M.dual hMdual_deg hne with h1 | h1 | h1 <;>
      · have := hV_dim M.dual (by simp [h1]); rw [fpDim_dual, hfM] at this
        simp only [d] at this; nlinarith [sq_s3, sq_s7, s3_pos, s7_pos]
  have hMM_eq : b M * b M = b e + b h.g + b h.g2 := by
    have hMu {u : SC V} (hu : b u * b M = b M) : fc M M u = 1 := by
      rw [← hM_dual, fc_dr, hM_dual]; exact fusionCoeff_of_mul_basis hu
    rw [ostrik_mul_deg1_eq h hM_deg hM_deg, show fc M M (k0e V) = 1 by rw [fc_unit, hM_dual]; simp,
      hMu h_g_M, hMu h_g2_M, show fc M M h.X = 0 by simpa [hM_dual] using hMMd_X]
    simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl
  have hXM_eq : b h.X * b M = b V₁ + b V₂ + b V₃ := by
    rw [basis_mul_eq_sum_of_supp h.X M {V₁, V₂, V₃} (fun U hU => by
      by_contra hne; exact hU (hS_XM_eq ▸ mem_filter.mpr ⟨mem_univ U, Nat.pos_of_ne_zero hne⟩)),
      finset_sum_three h12 h13 h23, hV1.right.right, hV2.right.right, hV3.right.right]
    simp only [Nat.cast_one, one_smul]; rfl
  exact ⟨M, V₁, V₂, V₃, hM_deg, hV1.left, hV2.left, hV3.left, hV1.right.left.symm,
    hV2.right.left.symm, hV3.right.left.symm, h12, h13, h23,
    fun S hS1 => if hSM : S = M then Or.inl hSM else Or.inr (hmemV3 S hS1 hSM),
    hfM, hV_dim V₁ (by simp), hV_dim V₂ (by simp), hV_dim V₃ (by simp), hM_dual, hMM_eq, hXM_eq⟩
private lemma ostrik_fusion_V1_products (h : OstrikCategoryInput V) {M v gv g2v : SC V}
    (hMd : h.deg M = 1) (hvd : h.deg v = 1) (hgvd : h.deg gv = 1) (hg2vd : h.deg g2v = 1)
    (hfM : fpDim M = √3) (hfv : fpDim v = (√3 + √7) / 2) (hfgv : fpDim gv = (√3 + √7) / 2)
    (hfg2v : fpDim g2v = (√3 + √7) / 2) (hM_dual : M.dual = M) (hv_dual : v.dual = v)
    (hMM : k0b V M * k0b V M = k0b V (k0e V) + k0b V h.g + k0b V h.g2)
    (hV1 : ∀ S : SC V, h.deg S = 1 → S = M ∨ S = v ∨ S = gv ∨ S = g2v)
    (hvM : v ≠ M) (hgvM : gv ≠ M) (hg2vM : g2v ≠ M) (hgvv : gv ≠ v) (hg2vv : g2v ≠ v)
    (hgvg2v : gv ≠ g2v) : let b := k0b V
    b M * b v = b h.X ∧ b v * b M = b h.X ∧ b M * b h.X = b v + b gv + b g2v ∧
    b h.X * b v = b M + b v + b gv + b g2v ∧ b v * b h.X = b M + b v + b gv + b g2v := by
  classical
  set b := k0b V; set d := (√3 + √7) / 2
  have hd_sq : d * d = ((2 * 1 + 3 : ℕ) + √21) / 2 :=
    (by simp only [d]; push_cast; nlinarith [s3_mul_s7, sq_s3, sq_s7])
  have hprod_X (A B : SC V) (hAd : h.deg A = 1) (hBd : h.deg B = 1)
      (hAB : fpDim A * fpDim B = √3 * d) : b A * b B = b h.X := by
    obtain ⟨hNX, hsum0⟩ := ostrik_deg0_coeffs_of_prod h (m := 0) hAd hBd
      (by rw [hAB]; simp only [d]; push_cast; nlinarith [s3_mul_s7, sq_s3])
    rw [ostrik_mul_deg1_eq h hAd hBd, show fc A B (k0e V) = 0 by omega, -- from hsum0
      show fc A B h.g = 0 by omega, show fc A B h.g2 = 0 by omega, hNX]
    simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_one, one_smul]; rfl
  have hMU (U : SC V) (hUd : h.deg U = 1) (hUf : fpDim U = d) :
      b M * b U = b h.X ∧ b U * b M = b h.X :=
    ⟨hprod_X M U hMd hUd (by rw [hfM, hUf]), hprod_X U M hUd hMd (by rw [hfM, hUf, mul_comm])⟩
  have hV1_1 (A B : SC V) (hd : h.deg A + h.deg B = 1) (cM : ℕ) (hM : fc A B M = cM)
      (hU : ∀ U, h.deg U = 1 → fpDim U = d → fc A B U = 1) :
      b A * b B = (cM : ℤ) • b M + b v + b gv + b g2v := by
    rw [basis_mul_eq_sum_of_supp A B {M, v, gv, g2v} (fun U hU' => by
      by_contra hne; rcases hV1 U ((h.deg_mul A B U (Nat.pos_of_ne_zero hne)).trans hd) with
        rfl | rfl | rfl | rfl <;> exact hU' (by simp)),
      finset_sum_four hvM.symm hgvM.symm hg2vM.symm hgvv.symm hg2vv.symm hgvg2v,
      hM, hU v hvd hfv, hU gv hgvd hfgv, hU g2v hg2vd hfg2v]
    simp only [Nat.cast_one, one_smul]; rfl
  have hNM : fc M h.X M = 0 := by
    rw [show fc M h.X M = fc M M h.X by simpa [hM_dual] using fc_dl M h.X M]
    have hX := congr_arg (fun x => b.repr x h.X) hMM; rw [repr_mul_basis] at hX
    simp only [map_add, Finsupp.add_apply, b.repr_self, single_eq_of_ne h.X_ne_unit,
      single_eq_of_ne h.g_ne_X.symm, single_eq_of_ne h.g2_ne_X.symm, add_zero] at hX
    exact_mod_cast hX
  refine ⟨(hMU v hvd hfv).left, (hMU v hvd hfv).right, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_smul, zero_add] using
      hV1_1 M h.X (by rw [hMd, h.X_deg, add_zero]) 0 hNM fun U hUd hUf => by
        rw [show fc M h.X U = fc M U h.X by simpa [hM_dual] using fc_dl M h.X U]
        exact fusionCoeff_of_mul_basis (hMU U hUd hUf).left
  · simpa only [Nat.cast_one, one_smul] using hV1_1 h.X v (by rw [h.X_deg, hvd, zero_add]) 1
      (by rw [← fc_dr M v h.X, hv_dual]; exact fusionCoeff_of_mul_basis (hMU v hvd hfv).left)
      fun U hUd hUf => by
        rw [← fc_dr U v h.X, hv_dual]
        exact (ostrik_deg0_coeffs_of_prod h (m := 1) hUd hvd (by rw [hUf, hfv, hd_sq])).left
  · simpa only [Nat.cast_one, one_smul] using hV1_1 v h.X (by rw [hvd, h.X_deg, add_zero]) 1
      (by rw [show fc v h.X M = fc v M h.X by simpa [hv_dual] using fc_dl v h.X M]
          exact fusionCoeff_of_mul_basis (hMU v hvd hfv).right) fun U hUd hUf => by
        rw [show fc v h.X U = fc v U h.X by simpa [hv_dual] using fc_dl v h.X U]
        exact (ostrik_deg0_coeffs_of_prod h (m := 1) hvd hUd (by rw [hfv, hUf, hd_sq])).left
/-- **Proposition A.6.1** (Ostrik): `V` has 8 simple classes `1, g, g², X, M, V, gV, g²V` with `V`
self-dual and complete non-commutative fusion rules in `SplitK0 V`. -/
theorem prop_ostrik_fusion_rules (h : OstrikCategoryInput V) :
    ∃ (M v gv g2v : SimpleClasses V), let e := classOf (𝟙_ V); let b := simpleBasis.{0} V
      (∀ S : SimpleClasses V,
        S = e ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v) ∧
      Fintype.card (SimpleClasses V) = 8 ∧ v.dual = v ∧
      frobeniusPerronDim.{0} ℂ v.repr = (√3 + √7) / 2 ∧
      b h.g * b v = b gv ∧ b h.g2 * b v = b g2v ∧ b v * b h.g = b g2v ∧
      b h.X * b M = b v + b gv + b g2v ∧ b M * b h.X = b v + b gv + b g2v ∧
      b h.X * b v = b M + b v + b gv + b g2v ∧ b v * b h.X = b M + b v + b gv + b g2v ∧
      b M * b M = b e + b h.g + b h.g2 ∧ b M * b v = b h.X ∧ b v * b M = b h.X ∧
      b v * b v = b e + b h.X := by
  classical
  obtain ⟨-, hfg, hfg2, -, hg_dual, -, -⟩ := ostrik_V0_dims h
  obtain ⟨M, V₁, V₂, V₃, hM_deg, hV1_deg, hV2_deg, hV3_deg, hMV1, hMV2, hMV3, h12, h13, h23,
    hV1_orig, hfM, hfV1, hfV2, hfV3, hM_dual, hMM_eq, hXM_eq⟩ := thm_ostrik_main h -- fold fpDim
  change fpDim M = √3 at hfM; set e := k0e V; set b := k0b V; set d := (√3 + √7) / 2
  have hmemV3 (S : SC V) (hS1 : h.deg S = 1) (hSM : S ≠ M) : S = V₁ ∨ S = V₂ ∨ S = V₃ :=
    (hV1_orig S hS1).resolve_left hSM
  have hd_ne_M : d ≠ √3 := (by simp only [d]; nlinarith [sq_s3, sq_s7, s3_pos, s7_pos])
  obtain ⟨v, hv_mem, hv_dual⟩ := ostrik_exists_fixed_of_involution h12 h13 h23
    SimpleClasses.dual SimpleClasses.dual_dual fun U hU => hmemV3 U.dual
      (by rw [h.deg_dual]; rcases hU with rfl | rfl | rfl; exacts [hV1_deg, hV2_deg, hV3_deg])
      (fun heq => by
        have h1 := congr_arg SimpleClasses.dual heq; rw [SimpleClasses.dual_dual, hM_dual] at h1
        rcases hU with rfl | rfl | rfl; exacts [hMV1 h1.symm, hMV2 h1.symm, hMV3 h1.symm])
  have hv_deg : h.deg v = 1 := (by rcases hv_mem with rfl | rfl | rfl <;> assumption)
  have hfv : fpDim v = d := (by rcases hv_mem with rfl | rfl | rfl <;> assumption)
  have hvv : b v * b v = b e + b h.X := by
    obtain ⟨hNX, hsum1⟩ := ostrik_deg0_coeffs_of_prod h (m := 1) hv_deg hv_deg
      (by rw [hfv]; simp only [d]; push_cast; nlinarith [s3_mul_s7, sq_s3, sq_s7])
    have hve : fc v v (k0e V) = 1 := (by rw [fc_unit, hv_dual]; simp)
    rw [ostrik_mul_deg1_eq h hv_deg hv_deg, hve, show fc v v h.g = 0 by omega, -- from hsum1
      show fc v v h.g2 = 0 by omega, hNX]
    simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl
  obtain ⟨gv, h_g_v, hgv_pos, hfgv⟩ := mul_invertible_left hfg (w := v)
  obtain ⟨g2v, h_g2_v, hg2v_pos, hfg2v⟩ := mul_invertible_left hfg2 (w := v)
  have hdeg1 {u w : SC V} (hu : h.deg u = 0) (hp : 0 < fc u v w) : h.deg w = 1 := by
    have := h.deg_mul u v w hp; rwa [hu, hv_deg, zero_add] at this
  have hgv_deg := hdeg1 h.g_deg hgv_pos; have hg2v_deg := hdeg1 h.g2_deg hg2v_pos
  rw [hfv] at hfgv hfg2v
  have hvv_g0 (u : SC V) (hue : u ≠ e) (huX : u ≠ h.X) : fc v v u = 0 := by
    have := congr_arg (fun x => b.repr x u) hvv; rw [repr_mul_basis] at this
    simp only [map_add, Finsupp.add_apply, b.repr_self, single_eq_of_ne hue,
      single_eq_of_ne huX, add_zero] at this; exact_mod_cast this
  have hne_v (u w : SC V) (hue : u ≠ e) (huX : u ≠ h.X) (hp : 0 < fc u v w) : w ≠ v := fun heq => by
    have := fc_dr v v u; rw [hv_dual] at this; have := hvv_g0 u hue huX; rw [heq] at hp; omega
  have hgvv := hne_v h.g gv h.g_ne_unit h.g_ne_X hgv_pos
  have hg2vv := hne_v h.g2 g2v h.g2_ne_unit h.g2_ne_X hg2v_pos
  have hgvg2v : gv ≠ g2v := fun heq => by
    have h1 : b h.g2 * (b h.g * b v) = b h.g2 * (b h.g2 * b v) := (by rw [h_g_v, h_g2_v, heq])
    rw [← mul_assoc, ← mul_assoc, ostrik_g2_mul_g h, ostrik_g2_mul_g2 h,
      ← SplitK0.one_eq_simpleBasis, one_mul, h_g_v] at h1; exact hgvv (b.injective h1.symm)
  have hne_M (U : SC V) (hU : fpDim U = d) : U ≠ M := fun heq => hd_ne_M (by rw [← hU, heq, hfM])
  have hvM := hne_M v hfv; have hgvM := hne_M gv hfgv; have hg2vM := hne_M g2v hfg2v
  have hV3_eq : ({v, gv, g2v} : Finset (SC V)) = {V₁, V₂, V₃} :=
    Finset.eq_of_subset_of_card_le (fun U hU => by
      simp only [mem_insert, Finset.mem_singleton] at hU ⊢; rcases hU with hU | hU | hU
      exacts [hU ▸ hv_mem, hU ▸ hmemV3 gv hgv_deg hgvM, hU ▸ hmemV3 g2v hg2v_deg hg2vM])
      (by rw [finset_card_three h12 h13 h23, finset_card_three hgvv.symm hg2vv.symm hgvg2v])
  have hV1_in (S : SC V) (hS1 : h.deg S = 1) : S = M ∨ S = v ∨ S = gv ∨ S = g2v :=
    if hSM : S = M then Or.inl hSM else Or.inr <| by
      simpa only [← hV3_eq, mem_insert, Finset.mem_singleton] using
        (by simpa using hmemV3 S hS1 hSM : S ∈ ({V₁, V₂, V₃} : Finset _))
  have hall8 (S : SC V) :
      S = e ∨ S = h.g ∨ S = h.g2 ∨ S = h.X ∨ S = M ∨ S = v ∨ S = gv ∨ S = g2v :=
    (zmod2_eq_zero_or_one (h.deg S)).elim
      (fun h0 => by rcases h.V0_complete S h0 with rfl | rfl | rfl | rfl <;> simp [e, k0e])
      (fun h1 => by rcases hV1_in S h1 with rfl | rfl | rfl | rfl <;> simp)
  have hcard8 : Fintype.card (SC V) = 8 := by
    have hdisj : Disjoint ({e, h.g, h.g2, h.X} : Finset _) ({M, v, gv, g2v} : Finset _) :=
      Finset.disjoint_left.mpr fun S hS hT => by
        simp only [mem_insert, Finset.mem_singleton] at hS hT
        have h0 : h.deg S = 0 := by
          rcases hS with rfl | rfl | rfl | rfl; exacts [h.deg_unit, h.g_deg, h.g2_deg, h.X_deg]
        have h1 : h.deg S = 1 := (by rcases hT with rfl | rfl | rfl | rfl <;> assumption)
        rw [h1] at h0; exact absurd h0 (by decide)
    rw [← Finset.card_univ, show (univ : Finset (SC V)) = {e, h.g, h.g2, h.X} ∪ {M, v, gv, g2v} by
      ext S; simp only [mem_univ, Finset.mem_union, mem_insert, Finset.mem_singleton, true_iff]
      rcases hall8 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      card_union_of_disjoint hdisj, finset_card_four h.g_ne_unit.symm h.g2_ne_unit.symm
      h.X_ne_unit.symm h.g_ne_g2 h.g_ne_X h.g2_ne_X,
      finset_card_four hvM.symm hgvM.symm hg2vM.symm hgvv.symm hg2vv.symm hgvg2v]
  have hXM_v : b h.X * b M = b v + b gv + b g2v := by
    rw [hXM_eq, ← finset_sum_three h12 h13 h23, ← hV3_eq,
      finset_sum_three hgvv.symm hg2vv.symm hgvg2v]
  obtain ⟨hMv, hvM, hMX_v, hXv, hvX⟩ := ostrik_fusion_V1_products h hM_deg hv_deg hgv_deg hg2v_deg
    hfM hfv hfgv hfg2v hM_dual hv_dual hMM_eq hV1_in hvM hgvM hg2vM hgvv hg2vv hgvg2v
  obtain ⟨w, h_v_g, hvg_pos, hfw⟩ := mul_invertible_right hfg (w := v)
  have hw_eq_g2v : w = g2v := by
    rcases hV1_in w (by
      have := h.deg_mul v h.g w hvg_pos; rwa [hv_deg, h.g_deg, add_zero] at this) with p | p | p | p
    exacts [absurd (by rw [← hfv, ← hfw, p, hfM]) hd_ne_M,
      by have := fc_dl v v h.g; rw [hv_dual] at this
         have := hvv_g0 h.g h.g_ne_unit h.g_ne_X; rw [p] at hvg_pos; omega,
      by rw [p] at h_v_g; exact (ostrik_comm_K0_absurd h hall8 hg_dual h_g_v h_g2_v hvv hXv
        (h_v_g.trans h_g_v.symm)).elim, p]
  rw [hw_eq_g2v] at h_v_g
  exact ⟨M, v, gv, g2v, hall8, hcard8, hv_dual, hfv, h_g_v, h_g2_v, h_v_g, hXM_v, hMX_v, hXv, hvX,
    hMM_eq, hMv, hvM, hvv⟩
end OstrikTheory
/-! ### Section 5: Non-Vacuity Witness — The Explicit 8-Element `ℤ₊`-Fusion Ring `OstrikVRing` -/
/-- Structure constants `N_{i,j}^k` on `Fin 8` (`0=1, 1=g, 2=g², 3=X, 4=M, 5=V, 6=gV, 7=g²V`). -/
@[expose] def ostrikMult (i j k : Fin 8) : ℕ := match i.val, j.val with
  | 0, b => if k.val = b then 1 else 0 | a, 0 => if k.val = a then 1 else 0
  | 1, 1 => if k.val = 2 then 1 else 0 | 1, 2 | 2, 1 => if k.val = 0 then 1 else 0
  | 2, 2 => if k.val = 1 then 1 else 0
  | 1, 3 | 2, 3 | 3, 1 | 3, 2 => if k.val = 3 then 1 else 0
  | 1, 4 | 2, 4 | 4, 1 | 4, 2 => if k.val = 4 then 1 else 0
  | 1, 5 | 5, 2 => if k.val = 6 then 1 else 0 | 1, 6 | 6, 2 => if k.val = 7 then 1 else 0
  | 1, 7 | 7, 2 => if k.val = 5 then 1 else 0 | 2, 5 | 5, 1 => if k.val = 7 then 1 else 0
  | 2, 6 | 6, 1 => if k.val = 5 then 1 else 0 | 2, 7 | 7, 1 => if k.val = 6 then 1 else 0
  | 3, 3 => if k.val ≤ 2 then 1 else if k.val = 3 then 3 else 0
  | 4, 4 => if k.val ≤ 2 then 1 else 0 | 3, 4 | 4, 3 => if 5 ≤ k.val then 1 else 0
  | 4, 5 | 4, 6 | 4, 7 | 5, 4 | 6, 4 | 7, 4 => if k.val = 3 then 1 else 0
  | 3, 5 | 3, 6 | 3, 7 | 5, 3 | 6, 3 | 7, 3 => if 4 ≤ k.val then 1 else 0
  | 5, 5 | 6, 6 | 7, 7 => if k.val = 0 ∨ k.val = 3 then 1 else 0
  | 5, 6 | 6, 7 | 7, 5 => if k.val = 2 ∨ k.val = 3 then 1 else 0
  | 5, 7 | 6, 5 | 7, 6 => if k.val = 1 ∨ k.val = 3 then 1 else 0 | _, _ => 0
private lemma ostrikMult_assoc (i j k m : Fin 8) : ∑ a, ostrikMult i j a * ostrikMult a k m =
    ∑ b, ostrikMult i b m * ostrikMult j k b := by revert i j k m; decide
private lemma ostrikMult_zero : (∀ j k : Fin 8, ostrikMult 0 j k = if k = j then 1 else 0) ∧
    (∀ i k : Fin 8, ostrikMult i 0 k = if k = i then 1 else 0) := by decide
private lemma fin8_sum_rot {R : Type*} [AddCommMonoid R] (f : Fin 8 → Fin 8 → Fin 8 → R) :
    ∑ k, ∑ i, ∑ j, f i j k = ∑ i, ∑ j, ∑ k, f i j k :=
  Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ => Finset.sum_comm
/-- Concrete witness: Ostrik's non-commutative 8-element `ℤ₊`-fusion ring `OstrikVRing ≅ ℤ^8`. -/
@[ext] structure OstrikVRing where
  /-- Coordinate map on the 8 basis elements. -/ coeff : Fin 8 → ℤ
namespace OstrikVRing
/-- Basis element `e_i` of `OstrikVRing`. -/
@[expose] def basis (i : Fin 8) : OstrikVRing := ⟨fun k => if k = i then 1 else 0⟩
instance : Zero OstrikVRing := ⟨⟨fun _ => 0⟩⟩
instance : One OstrikVRing := ⟨basis 0⟩
instance : Add OstrikVRing := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩
instance : Neg OstrikVRing := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩
instance : Sub OstrikVRing := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩
instance : Mul OstrikVRing :=
  ⟨fun x y => ⟨fun k => ∑ i, ∑ j, x.coeff i * y.coeff j * (ostrikMult i j k : ℤ)⟩⟩
private lemma zero_coeff (k : Fin 8) : (0 : OstrikVRing).coeff k = 0 := rfl
private lemma one_coeff (k : Fin 8) : (1 : OstrikVRing).coeff k = if k = 0 then 1 else 0 := rfl
private lemma add_coeff (x y : OstrikVRing) (k) : (x + y).coeff k = x.coeff k + y.coeff k := rfl
private lemma mul_coeff (x y : OstrikVRing) (k : Fin 8) :
    (x * y).coeff k = ∑ i, ∑ j, x.coeff i * y.coeff j * (ostrikMult i j k : ℤ) := rfl
instance : Ring OstrikVRing where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _); add_comm _ _ := (by ext; exact add_comm _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  neg_add_cancel a := (by ext k; exact neg_add_cancel _)
  sub_eq_add_neg a b := (by ext k; exact sub_eq_add_neg _ _)
  zero_mul a := (by ext k; simp [mul_coeff, zero_coeff])
  mul_zero a := (by ext k; simp [mul_coeff, zero_coeff])
  one_mul a := (by ext k; simp [mul_coeff, one_coeff, ostrikMult_zero.left])
  mul_one a := (by ext k; simp [mul_coeff, one_coeff, ostrikMult_zero.right])
  left_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  right_distrib a b c := by
    ext k; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  mul_assoc a b c := by
    ext m; simp only [mul_coeff]
    trans ∑ i, ∑ j, ∑ k, a.coeff i * b.coeff j * c.coeff k *
        ((∑ x, ostrikMult i j x * ostrikMult x k m : ℕ) : ℤ)
    · simp_rw [sum_mul, Nat.cast_sum, Nat.cast_mul, mul_sum]; rw [fin8_sum_rot]
      refine (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
        (fin8_sum_rot _).trans <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp_rw [ostrikMult_assoc _ _ _ m, mul_sum, sum_mul, Nat.cast_sum, Nat.cast_mul, mul_sum]
      exact (sum_congr rfl fun _ _ => (fin8_sum_rot _).trans <| sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring).symm
/-- Non-commutativity of `OstrikVRing`: `V * g ≠ g * V` (`V * g = g²V` while `g * V = gV`). -/
theorem noncommutative : basis 5 * basis 1 ≠ basis 1 * basis 5 := fun h => by
  have h7 := congr_arg (fun x : OstrikVRing => x.coeff 7) h; revert h7; decide
/-- The Frobenius–Perron dimensions on the 8 basis elements of `OstrikVRing`. -/
noncomputable def fpVal (i : Fin 8) : ℝ :=
  match i.val with | 0 | 1 | 2 => 1 | 3 => (3 + √21) / 2 | 4 => √3 | _ => (√3 + √7) / 2
private def dimClass (i : Fin 8) : Fin 4 :=
  match i.val with | 0 | 1 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3
private lemma ostrikMult_class_sum (i j : Fin 8) :
    (ostrikMult i j 0 + ostrikMult i j 1 + ostrikMult i j 2, ostrikMult i j 3,
      ostrikMult i j 4, ostrikMult i j 5 + ostrikMult i j 6 + ostrikMult i j 7) =
    match (dimClass i).val, (dimClass j).val with
    | 0, 0 => (1, 0, 0, 0) | 0, 1 | 1, 0 => (0, 1, 0, 0) | 0, 2 | 2, 0 => (0, 0, 1, 0)
    | 0, 3 | 3, 0 => (0, 0, 0, 1) | 1, 1 => (3, 3, 0, 0) | 1, 2 | 2, 1 => (0, 0, 0, 3)
    | 1, 3 | 3, 1 => (0, 0, 1, 3) | 2, 2 => (3, 0, 0, 0) | 2, 3 | 3, 2 => (0, 1, 0, 0)
    | 3, 3 => (1, 1, 0, 0) | _, _ => (0, 0, 0, 0) := by revert i j; decide
private lemma fpVal_mul (i j : Fin 8) :
    fpVal i * fpVal j = ∑ k : Fin 8, (ostrikMult i j k : ℝ) * fpVal k := by
  have hfp (x : Fin 8) : fpVal x = match (dimClass x).val with
      | 0 => 1 | 1 => (3 + √21) / 2 | 2 => √3 | _ => (√3 + √7) / 2 := (by fin_cases x <;> rfl)
  have hc := ostrikMult_class_sum i j
  have hc1 := congr_arg Prod.fst hc; have hc2 := congr_arg (fun p => p.snd.fst) hc
  have hc3 := congr_arg (fun p => p.snd.snd.fst) hc
  have hc4 := congr_arg (fun p => p.snd.snd.snd) hc; dsimp only at hc1 hc2 hc3 hc4
  rw [hfp i, hfp j, show ∑ k : Fin 8, (ostrikMult i j k : ℝ) * fpVal k =
      ((ostrikMult i j 0 + ostrikMult i j 1 + ostrikMult i j 2 : ℕ) : ℝ) * 1 +
      (ostrikMult i j 3 : ℝ) * ((3 + √21) / 2) + (ostrikMult i j 4 : ℝ) * √3 +
      ((ostrikMult i j 5 + ostrikMult i j 6 + ostrikMult i j 7 : ℕ) : ℝ) * ((√3 + √7) / 2) by
    rw [Fin.sum_univ_eight]; simp only [fpVal, Fin.val_zero, Fin.val_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl]; push_cast; ring, hc1, hc2, hc3, hc4]
  clear hc hc1 hc2 hc3 hc4 hfp; generalize dimClass i = a; generalize dimClass j = b
  fin_cases a <;> fin_cases b <;> norm_num <;>
    (rw [← s3_mul_s7]; ring_nf; simp only [sq_s3, sq_s7]; ring)
/-- The Frobenius–Perron character `OstrikVRing →+* ℝ`. -/
noncomputable def fpChar : OstrikVRing →+* ℝ where
  toFun x := ∑ i : Fin 8, (x.coeff i : ℝ) * fpVal i
  map_one' := (by simp [one_coeff, fpVal])
  map_zero' := (by simp [zero_coeff])
  map_add' x y := (by simp only [add_coeff, Int.cast_add, add_mul, Finset.sum_add_distrib])
  map_mul' x y := by
    simp only [mul_coeff, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; simp_rw [sum_mul, mul_sum]
    rw [fin8_sum_rot]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]; rw [← mul_sum, ← mul_sum, ← fpVal_mul]; ring
/-- The Frobenius–Perron character of `OstrikVRing` sends `V = basis 5` to `(√3 + √7) / 2`. -/
theorem fpChar_V : fpChar (basis 5) = (√3 + √7) / 2 := (by simp [fpChar, basis, fpVal])
/-- `fpChar` is nonnegative on every basis element. -/
theorem fpChar_basis_nonneg (i : Fin 8) : 0 ≤ fpChar (basis i) := by
  have : fpChar (basis i) = fpVal i := (by simp [fpChar, basis])
  rw [this]; fin_cases i <;> simp only [fpVal] <;> positivity
end OstrikVRing
end Papers.arxiv_1004_0665
