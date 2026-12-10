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

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Core Analytic and Algebraic Lemmas of Sections 5, 6, and 9
Formalizes Sections 5, 6, and 9 of Calegari–Morrison–Snyder (arXiv:1004.0665v2) under standard Lean
axioms: Lemma 5.1.1, Lemma 5.2.1, cyclotomic decompositions, Cassels Equations (1)–(2), Lemmas
6.0.1/6.4.1/6.4.2, Cassels' Lemmas 1–3, `normTrace_one_add_zeta`, and rationality of `normTrace`. -/
public section
open scoped BigOperators ComplexConjugate Real Polynomial ArithmeticFunction.Moebius
open Complex Polynomial Finset
namespace Papers.arxiv_1004_0665
attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField
/-- Shorthand for the cyclotomic intermediate field `ℚ(ζ_M) ⊆ ℂ`. -/
noncomputable abbrev CF := Complex.cyclotomicIntermediateField
/-- Shorthand for the cyclotomic Galois automorphism ring hom on `ℂ`. -/
noncomputable abbrev cHom := Complex.cyclotomicRingHom
/-- Support (nonzero indices) of a tuple `f : Fin p → ℂ`. -/
noncomputable abbrev nzFin {p : ℕ} (f : Fin p → ℂ) := univ.filter (fun i => f i ≠ 0)
/-- Frequency of a value `v : ℂ` in a tuple `f : Fin p → ℂ`. -/
noncomputable abbrev freqFin {p : ℕ} (f : Fin p → ℂ) (v : ℂ) := (univ.filter (f · = v)).card
private lemma ciOfMem {M : ℕ} (hM : 0 < M) {x : ℂ} (hx : IsIntegral ℤ x ∧ x ∈ CF M) :
    IsCyclotomicInt x := isCyclotomicInt_iff.mpr ⟨hx.left, M, hM, hx.right⟩
/-! ### 1. Lemma 5.1.1: Relationship between $\mathrm{house}(\beta)$ and $\mathscr{M}(\beta)$ -/
private lemma norm_sq_coe_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← normSq_eq_norm_sq, Complex.star_def, mul_conj]
private lemma map_aeval_int {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (P : ℤ[X]) : f (aeval x P) = aeval (f x) P := by
  simp only [aeval_def]; rw [hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ R)) _]
private lemma isIntegral_subtype {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K)
    (hint : IsIntegral ℤ x) : IsIntegral ℤ (⟨x, hx⟩ : K) := by
  rcases hint with ⟨q, hqm, hq0⟩; refine ⟨q, hqm, K.val.injective ?_⟩
  simpa [aeval_def, map_zero] using (map_aeval_int K.val.toRingHom ⟨x, hx⟩ q).trans hq0
private lemma prod_conjFinset_aeval_norm_ge_one {β : ℂ} (hint : IsIntegral ℤ β)
    (P : ℤ[X]) (hne : aeval β P ≠ 0) : 1 ≤ ∏ z ∈ conjFinset β, ‖aeval z P‖ := by
  have hβ : IsAlgebraic ℚ β := hint.tower_top.isAlgebraic; have hβQ := hβ.isIntegral
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβQ
  let pb := IntermediateField.adjoin.powerBasis hβQ
  let βK : K := IntermediateField.AdjoinSimple.gen ℚ β; let γK : K := aeval βK P
  have hγK_int : IsIntegral ℤ γK := by
    rw [show γK = aeval βK P from rfl, aeval_eq_sum_range]
    exact IsIntegral.sum _ fun i _ => by simpa [zsmul_eq_mul] using
      (isIntegral_algebraMap (x := P.coeff i)).mul ((isIntegral_subtype βK.property hint).pow i)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hγK_int)
  have hm_ne : m ≠ 0 := fun h => (Algebra.norm_ne_zero_iff.mpr fun (h0 : γK = 0) => hne
    ((map_aeval_int K.val.toRingHom βK P).symm.trans (by
      rw [show aeval βK P = γK from rfl, h0, map_zero]))) (by rw [← hm, h, map_zero])
  have hbij : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ γK‖ = ∏ z ∈ conjFinset β, ‖aeval z P‖ :=
    prod_bij (fun (σ : K →ₐ[ℚ] ℂ) _ => σ βK) (fun σ _ => by
      rw [mem_conjFinset_iff hβ, mem_rootSet]; refine ⟨minpoly.ne_zero hβQ, ?_⟩
      rw [aeval_algHom_apply σ βK (minpoly ℚ β), show aeval βK (minpoly ℚ β) = 0 from
        K.val.injective (by
          change K.val (aeval βK (minpoly ℚ β)) = K.val 0 -- view Subtype.val as K.val
          rw [map_zero, ← aeval_algHom_apply K.val βK]; exact minpoly.aeval ℚ β), map_zero])
      (fun _ _ _ _ heq => pb.algHom_ext (by
        simpa [pb, IntermediateField.adjoin.powerBasis_gen] using heq))
      (fun z hz => by
        have hr : aeval z (minpoly ℚ pb.gen) = 0 := by
          rw [IntermediateField.adjoin.powerBasis_gen,
            (minpoly.algHom_eq K.val K.val.injective βK).symm]
          exact (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right
        exact ⟨pb.lift z hr, mem_univ _, by
          simpa [pb, IntermediateField.adjoin.powerBasis_gen, βK] using pb.lift_gen z hr⟩)
      (fun σ _ => by congr 1; exact map_aeval_int σ.toRingHom βK P)
  rw [← hbij, ← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ γK, ← hm,
    (by simp : (algebraMap ℚ ℂ) ((algebraMap ℤ ℚ) m) = (m : ℂ)), Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hm_ne
private lemma exp_quarter_bounds (k : ℕ) :
    (5459 / 100 : ℝ) ^ (k / 16) * (878 / 323 : ℝ) ^ ((k % 16) / 4) * (321 / 250 : ℝ) ^ (k % 4) ≤
      Real.exp ((k : ℝ) / 4) ∧ Real.exp ((k : ℝ) / 4) ≤
      (5461 / 100 : ℝ) ^ (k / 16) * (193 / 71 : ℝ) ^ ((k % 16) / 4) * (113 / 88 : ℝ) ^ (k % 4) := by
  have he1l : (878 / 323 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1u : Real.exp 1 < (193 / 71 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he4l : (5459 / 100 : ℝ) < Real.exp 4 :=
    lt_of_lt_of_le (by norm_num : (5459 / 100 : ℝ) < (878 / 323) ^ 4) (by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 878/323) he1l.le 4)
  have he4u : Real.exp 4 < (5461 / 100 : ℝ) := lt_of_le_of_lt
    (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos _).le he1u.le 4)
    (by norm_num : (193/71 : ℝ)^4 < 5461/100)
  have hp : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have heql : (321 / 250 : ℝ) < Real.exp (1 / 4 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le (by rw [hp]; linarith [Real.exp_one_gt_d9])
  have hequ : Real.exp (1 / 4 : ℝ) < (113 / 88 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hp]; linarith [Real.exp_one_lt_d9])
  have hd : (k : ℝ) = 16 * ((k / 16 : ℕ) : ℝ) + 4 * (((k % 16) / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : k = 16 * (k / 16) + 4 * ((k % 16) / 4) + k % 4)
  rw [show (k : ℝ) / 4 = ((k / 16 : ℕ) : ℝ) * 4 + (((k % 16) / 4 : ℕ) : ℝ) * 1 +
      ((k % 4 : ℕ) : ℝ) * (1 / 4) by linarith, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_nat_mul]; exact ⟨by gcongr, by gcongr⟩
private noncomputable def thetaAux (x : ℝ) : ℝ :=
  120 * (23 / 6 - x) - (36 * Real.log |x - 4| + 160 * Real.log |x - 5| +
    9 * Real.log |x - 3| + 2 * Real.log |x ^ 2 - 7 * x + 9|)
private noncomputable def thetaLin (u4 u5 u3 m4 c4 m5 c5 m3 c3 y : ℝ) : ℝ :=
  120 * (23 / 6 - y) - (36 * ((m4 * y + c4) / u4 - 1) + 160 * ((m5 * y + c5) / u5 - 1) +
    9 * ((m3 * y + c3) / u3 - 1))
private lemma theta_cert {x a b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hh : x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 3 ∧ x ^ 2 - 7 * x + 9 ≠ 0) (u4 u5 u3 Bq m4 c4 m5 c5 m3 c3 : ℝ)
    (neg : Bool) (k : ℕ)
    (hpow : if neg then u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 * ((5461 / 100 : ℝ) ^ (k / 16) *
        (193 / 71 : ℝ) ^ ((k % 16) / 4) * (113 / 88 : ℝ) ^ (k % 4)) < 1
      else u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 < (5459 / 100 : ℝ) ^ (k / 16) *
        (878 / 323 : ℝ) ^ ((k % 16) / 4) * (321 / 250 : ℝ) ^ (k % 4) := by norm_num)
    (ha : (|a - 4| ≤ m4 * a + c4 ∧ |b - 4| ≤ m4 * b + c4) ∧
      (|a - 5| ≤ m5 * a + c5 ∧ |b - 5| ≤ m5 * b + c5) ∧
      (|a - 3| ≤ m3 * a + c3 ∧ |b - 3| ≤ m3 * b + c3) ∧
      (a ^ 2 - 7 * a + 9 ≤ Bq ∧ b ^ 2 - 7 * b + 9 ≤ Bq) ∧
      (13 / 4 ≤ Bq ∨ b ≤ 7 / 2 ∧ -Bq ≤ b ^ 2 - 7 * b + 9 ∨ 7 / 2 ≤ a ∧ -Bq ≤ a ^ 2 - 7 * a + 9) ∧
      0 < u4 ∧ 0 < u5 ∧ 0 < u3 ∧ 0 < Bq := by norm_num)
    (hL : (if neg then -((k : ℝ) / 4) else (k : ℝ) / 4) ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 a ∧
      (if neg then -((k : ℝ) / 4) else (k : ℝ) / 4) ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 b := by
      unfold thetaLin; norm_num) : 0 < thetaAux x := by
  rcases ha with ⟨ha4, ha5, ha3, hqhi, hqlo, hu4, hu5, hu3, hBq⟩; rcases hL with ⟨hLa, hLb⟩
  set M : ℝ := if neg then -((k : ℝ) / 4) else (k : ℝ) / 4
  have hpow' : u4 ^ 36 * u5 ^ 160 * u3 ^ 9 * Bq ^ 2 < Real.exp M := by
    cases neg <;> simp only [M, Bool.false_eq_true, ↓reduceIte] at hpow ⊢
    · exact lt_of_lt_of_le hpow (exp_quarter_bounds k).left
    · rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (exp_quarter_bounds k).right (by positivity)).trans_lt hpow
  have hll : ∀ {c m d u : ℝ}, x ≠ c → 0 < u → |a - c| ≤ m * a + d ∧ |b - c| ≤ m * b + d →
      Real.log |x - c| ≤ (m * x + d) / u - 1 + Real.log u := fun {c m d u} hne hu ⟨ha, hb⟩ => by
    have hx : |x - c| ≤ m * x + d := by
      rw [abs_le] at ha hb ⊢; constructor
      · by_cases h : 0 ≤ m + 1 <;> nlinarith only [hax, hxb, ha.left, hb.left, h]
      · by_cases h : 0 ≤ 1 - m <;> nlinarith only [hax, hxb, ha.right, hb.right, h]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hu)
    rw [Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hne)) hu.ne'] at h1
    linarith [div_le_div_of_nonneg_right hx hu.le]
  rcases hh with ⟨h4, h5, h3, hq⟩
  have hl4 := hll h4 hu4 ha4; have hl5 := hll h5 hu5 ha5; have hl3 := hll h3 hu3 ha3
  have hlq : Real.log |x ^ 2 - 7 * x + 9| ≤ Real.log Bq := by
    refine Real.log_le_log (abs_pos.mpr hq) (abs_le.mpr ⟨?_, ?_⟩)
    · rcases hqlo with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · nlinarith only [h, sq_nonneg (x - 7 / 2)]
      · nlinarith only [hxb, h1, h2]
      · nlinarith only [hax, h1, h2]
    · have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) (sub_nonpos.mpr hxb)
      by_cases h : 0 ≤ a + b - 7 <;> nlinarith only [hax, hxb, hqhi.left, hqhi.right, h, hmul]
  have hlp : 36 * Real.log u4 + 160 * Real.log u5 + 9 * Real.log u3 + 2 * Real.log Bq < M := by
    have hlt := Real.log_lt_log (by positivity) hpow'
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith
  have hLx : M ≤ thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 x := by
    set sl := -120 - (36 * (m4 / u4) + 160 * (m5 / u5) + 9 * (m3 / u3))
    set ic := 120 * (23 / 6) - (36 * (c4 / u4 - 1) + 160 * (c5 / u5 - 1) + 9 * (c3 / u3 - 1))
    have hf : ∀ y, thetaLin u4 u5 u3 m4 c4 m5 c5 m3 c3 y = sl * y + ic := fun y => by
      simp only [thetaLin, sl, ic]; ring
    rw [hf a] at hLa; rw [hf b] at hLb; rw [hf x]
    by_cases hsl : 0 ≤ sl <;> nlinarith only [hax, hxb, hLa, hLb, hsl]
  unfold thetaAux; unfold thetaLin at hLx; linarith only [hl4, hl5, hl3, hlq, hlp, hLx]
private lemma theta_pos {x : ℝ} (hx0 : 0 ≤ x) (hhi : x ≤ 663 / 125)
    (h4 : x ≠ 4) (h5 : x ≠ 5) (h3 : x ≠ 3) (hq : x ^ 2 - 7 * x + 9 ≠ 0) : 0 < thetaAux x := by
  have hh := And.intro h4 (And.intro h5 (And.intro h3 hq))
  by_cases h1 : x ≤ 23 / 10
  · exact theta_cert hx0 h1 hh (43/20) (63/20) (23/20) 9 (-1) 4 (-1) 5 (-1) 3 false 871
  push Not at h1; by_cases h2 : x ≤ 3
  · exact theta_cert h1.le h2 hh (27/20) (47/20) (7/20) 3 (-1) 4 (-1) 5 (-1) 3 false 567
  push Not at h2; by_cases h3' : x ≤ 67 / 20
  · exact theta_cert h2.le h3' hh (7/10) (17/10) (3/10) (13/4) (-1) 4 (-1) 5 1 (-3) false 255
  push Not at h3'; by_cases h4' : x ≤ 37 / 10
  · exact theta_cert h3'.le h4' hh (3/5) (8/5) (2/5) (13/4) (-1) 4 (-1) 5 1 (-3) false 204
  push Not at h4'; by_cases h5' : x ≤ 89 / 20
  · exact theta_cert h4'.le h5' hh (9/20) (23/20) (17/20) (13/4) 0 (9/20) (-1) 5 1 (-3) true 14
  push Not at h5'; by_cases h6' : x ≤ 5
  · exact theta_cert h5'.le h6' hh (11/20) (9/20) (31/20) (47/20) 1 (-4) (-1) 5 1 (-3) true 410
  push Not at h6'; by_cases h7 : x ≤ 529 / 100
  · exact theta_cert h6'.le h7 hh (5/4) (1/4) (9/4) 1 1 (-4) 1 (-5) 1 (-3) true 807
  push Not at h7
  exact theta_cert h7.le hhi hh (13/10) (3/10) (23/10) (1/20) 1 (-4) 1 (-5) 1 (-3) true 715
private lemma normTrace_of_quad_pm_three {β : ℂ} (hint : IsIntegral ℤ β) (htr : IsTotallyReal β)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hquad : β ^ 2 - (s : ℂ) * β - 3 = 0) : normTrace β = 7 / 2 := by
  have hβ := htr.isAlgebraic; let P : ℚ[X] := X ^ 2 - C (s : ℚ) * X - C 3
  have hdvd : minpoly ℚ β ∣ P := minpoly.dvd ℚ β (by simp [P, hquad])
  have hsub : conjFinset β ⊆ {β, (s : ℂ) - β} := fun z hz => by
    rcases hdvd with ⟨q, hq⟩
    have hr : z ^ 2 - (s : ℂ) * z - 3 = 0 := by
      simpa [P, (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right] using congrArg (aeval z) hq
    rcases mul_eq_zero.mp (show (z - β) * (z - ((s : ℂ) - β)) = 0 by linear_combination hr - hquad)
      with h1 | h2 <;> simp [sub_eq_zero.mp ‹_›]
  have hcard_ge : 2 ≤ (conjFinset β).card := by
    rw [card_conjFinset hβ]; by_contra hlt
    have hdeg1 : (minpoly ℚ β).natDegree = 1 := by
      have := minpoly.natDegree_pos hβ.isIntegral; omega
    have hdegZ : (minpoly ℤ β).natDegree = 1 := by
      have h := congr_arg natDegree (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint)
      rwa [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hdeg1, eq_comm] at h
    have hmonZ := minpoly.monic hint
    have heq := eq_X_add_C_of_degree_le_one (p := minpoly ℤ β)
      (by rw [degree_eq_natDegree hmonZ.ne_zero, hdegZ]; exact le_refl _)
    rw [show (minpoly ℤ β).coeff 1 = 1 from hdegZ ▸ hmonZ.coeff_natDegree, map_one, one_mul] at heq
    have hroot := minpoly.aeval ℤ β; rw [heq, map_add, aeval_X, aeval_C] at hroot
    set m : ℤ := -((minpoly ℤ β).coeff 0)
    have hZ : m ^ 2 - s * m - 3 = 0 := by
      rw [show β = (m : ℂ) by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left hroot] at hquad
      exact_mod_cast hquad
    have ⟨_, _⟩ : -2 ≤ m ∧ m ≤ 2 := by rcases hs with rfl | rfl <;> constructor <;> nlinarith
    rcases hs with rfl | rfl <;> interval_cases m <;> norm_num at hZ
  have hne : β ≠ (s : ℂ) - β := fun heq => by
    have : (conjFinset β).card ≤ 1 := (card_le_card (t := {β}) fun z hz => by
      have := hsub hz; rw [← heq] at this; simpa using this).trans (by simp)
    omega
  have him := htr.im_eq_zero
  have hre : β.re ^ 2 - (s : ℝ) * β.re - 3 = 0 := ofReal_eq_zero.mp (by
    push_cast; rwa [← show β = (β.re : ℂ) from Complex.ext rfl (by simp [him])])
  rw [normTrace_of_isAlgebraic hβ,
    eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact hcard_ge),
    sum_pair hne, card_pair hne,
    (by rw [← normSq_eq_norm_sq, normSq_apply, him]; ring : ‖β‖ ^ 2 = β.re ^ 2),
    (by rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, intCast_re, intCast_im, him]; ring
      : ‖(s : ℂ) - β‖ ^ 2 = ((s : ℝ) - β.re) ^ 2)]
  rcases hs with rfl | rfl <;> push_cast at hre ⊢ <;> nlinarith
/-- **Lemma 5.1.1 (`lemma:bound`)**: if $\beta$ is a totally real algebraic integer with
$\mathrm{house}(\beta) < 76 / 33$, then $\beta^2 = 4$, $\beta^2 = 5$, or
$\mathscr{M}(\beta) < 23 / 6$. -/
theorem lemma_bound {β : ℂ} (hint : IsIntegral ℤ β) (htr : IsTotallyReal β)
    (hhouse : house β < 76 / 33) : β ^ 2 = 4 ∨ β ^ 2 = 5 ∨ normTrace β < 23 / 6 := by
  by_cases h4 : β ^ 2 = 4; · exact Or.inl h4
  by_cases h5 : β ^ 2 = 5; · exact Or.inr (Or.inl h5)
  right; right; have hβ := htr.isAlgebraic
  by_cases h3 : β ^ 2 = 3
  · rw [normTrace_of_isAlgebraic hβ]
    have ⟨q, hq⟩ : minpoly ℚ β ∣ (X ^ 2 - 3 : ℚ[X]) := minpoly.dvd ℚ β (by simp [h3, map_ofNat])
    rw [show ∑ z ∈ conjFinset β, ‖z‖ ^ 2 = ∑ _z ∈ conjFinset β, (3 : ℝ) from
      sum_congr rfl fun z hz => by
        simpa [sub_eq_zero.mp (by
          simpa [map_ofNat, (mem_rootSet.mp ((mem_conjFinset_iff hβ).mp hz)).right]
            using congr_arg (aeval z) hq)] using (norm_pow z 2).symm,
      sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ).card_pos.ne')]; norm_num
  by_cases hq : β ^ 4 - 7 * β ^ 2 + 9 = 0
  · rcases mul_eq_zero.mp (show (β ^ 2 - β - 3) * (β ^ 2 + β - 3) = 0 by linear_combination hq)
      with h1 | h2
    · linarith [normTrace_of_quad_pm_three hint htr 1 (Or.inl rfl) (by simpa using h1)]
    · linarith [normTrace_of_quad_pm_three hint htr (-1) (Or.inr rfl)
        (by push_cast; linear_combination h2)]
  by_contra hge; push Not at hge
  have hsum_neg : ∑ z ∈ conjFinset β, (23 / 6 - ‖z‖ ^ 2) ≤ 0 := by
    rw [normTrace_of_isAlgebraic hβ,
      le_div_iff₀ (Nat.cast_pos.mpr (conjFinset_nonempty hβ).card_pos)] at hge
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]; linarith
  have hreal_sq : ∀ z ∈ conjFinset β, z = (z.re : ℂ) ∧ ‖z‖ ^ 2 = z.re ^ 2 := fun z hz => by
    have him := htr.conj_im_eq_zero ((mem_conjFinset_iff hβ).mp hz)
    exact ⟨Complex.ext rfl (by simp [him]), by rw [← normSq_eq_norm_sq, normSq_apply, him]; ring⟩
  have hpoly : ∀ (P : ℤ[X]) (f : ℝ → ℝ), aeval β P ≠ 0 →
      (∀ z ∈ conjFinset β, aeval z P = (f (‖z‖ ^ 2) : ℂ)) →
      (∀ z ∈ conjFinset β, f (‖z‖ ^ 2) ≠ 0) ∧
      0 ≤ ∑ z ∈ conjFinset β, Real.log |f (‖z‖ ^ 2)| := fun P f hPne hf => by
    have hne : ∀ z ∈ conjFinset β, f (‖z‖ ^ 2) ≠ 0 := fun z hz h0 => by
      have hdvd := minpoly.dvd ℚ z (show aeval z (P.map (algebraMap ℤ ℚ)) = 0 by
        rw [aeval_map_algebraMap, hf z hz, h0, ofReal_zero])
      rw [← (isGaloisConjugate_iff.mp
        ((isGaloisConjugate_iff_mem_rootSet hβ).mpr ((mem_conjFinset_iff hβ).mp hz))).right] at hdvd
      rcases hdvd with ⟨q, hqP⟩
      exact hPne (by rw [← aeval_map_algebraMap ℚ, hqP, map_mul, minpoly.aeval, zero_mul])
    refine ⟨hne, by
      have hlog := Real.log_nonneg (show 1 ≤ ∏ z ∈ conjFinset β, |f (‖z‖ ^ 2)| by
        rw [← prod_congr rfl fun z hz => show ‖aeval z P‖ = |f (‖z‖ ^ 2)| by
          rw [hf z hz, Complex.norm_real, Real.norm_eq_abs]]
        exact prod_conjFinset_aeval_norm_ge_one hint P hPne)
      rwa [Real.log_prod fun z hz => abs_ne_zero.mpr (hne z hz)] at hlog⟩
  have hsub : ∀ (c : ℤ), β ^ 2 ≠ (c : ℂ) → (∀ z ∈ conjFinset β, ‖z‖ ^ 2 ≠ (c : ℝ)) ∧
      0 ≤ ∑ z ∈ conjFinset β, Real.log |‖z‖ ^ 2 - (c : ℝ)| := fun c hc => by
    obtain ⟨hne, hlg⟩ := hpoly (X ^ 2 - C c) (· - (c : ℝ)) (by simpa [sub_eq_zero] using hc)
      fun z hz => by
        rcases hreal_sq z hz with ⟨hz_eq, hns⟩
        rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast, hns, hz_eq, ofReal_re]; push_cast; ring
    exact ⟨fun z hz => sub_ne_zero.mp (hne z hz), hlg⟩
  obtain ⟨hne4, hlg4⟩ := hsub 4 (by simpa using h4)
  obtain ⟨hne5, hlg5⟩ := hsub 5 (by simpa using h5)
  obtain ⟨hne3, hlg3⟩ := hsub 3 (by simpa using h3)
  obtain ⟨hneq, hlgq⟩ := hpoly (X ^ 4 - 7 * X ^ 2 + 9) (fun x => x ^ 2 - 7 * x + 9)
    (by simp [map_ofNat, hq]) fun z hz => by
      rcases hreal_sq z hz with ⟨hz_eq, hns⟩
      rw [map_add, map_sub, map_mul, map_pow, map_pow, aeval_X, map_ofNat, map_ofNat, hns, hz_eq,
        ofReal_re]; push_cast; ring
  have hsum_theta_pos : 0 < ∑ z ∈ conjFinset β, thetaAux (‖z‖ ^ 2) :=
    sum_pos (fun z hz => theta_pos (sq_nonneg _) (by
        have := pow_le_pow_left₀ (norm_nonneg z)
          ((norm_le_house hβ ((mem_conjFinset_iff hβ).mp hz)).trans hhouse.le) 2
        linarith [show (76 / 33 : ℝ) ^ 2 ≤ 663 / 125 by norm_num])
      (by simpa using hne4 z hz) (by simpa using hne5 z hz) (by simpa using hne3 z hz)
      (hneq z hz)) (conjFinset_nonempty hβ)
  simp only [thetaAux, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum_theta_pos
  rw [sum_sub_distrib] at hsum_neg; simp only [Int.cast_ofNat] at hlg4 hlg5 hlg3; linarith
/-! ### 2. Galois Restriction, Character Orthogonality, and Lemma 5.2.1 -/
private lemma cHom_mem {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) {x : ℂ} (hx : x ∈ CF N) :
    cHom N u x ∈ CF N := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N u ⟨x, hx⟩]
  exact (cyclotomicSubfieldAut N u ⟨x, hx⟩).property
private lemma cHom_one {N : ℕ} [NeZero N] {x : ℂ} (hx : x ∈ CF N) : cHom N 1 x = x := by
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N 1 ⟨x, hx⟩]; simp [cyclotomicSubfieldAut]
private lemma pow_eq_pow_of_modEq_local {n a b : ℕ} {z : ℂ} (h : a ≡ b [MOD n])
    (hz : z ^ n = 1) : z ^ a = z ^ b := by
  have h1 : ∀ k : ℕ, z ^ k = z ^ (k % n) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k n]; rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [h1 a, h1 b, h]
lemma cyclotomicRingHom_eq_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N)
    (u : (ZMod N)ˣ) (v : (ZMod M)ˣ) (hmod : (u : ZMod N).val ≡ (v : ZMod M).val [MOD M])
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField M) :
    cyclotomicRingHom N u x = cyclotomicRingHom M v x := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {y : ℂ | cHom N u y = cHom M v y}
      add_mem' := fun ha hb => by change _ = _; rw [map_add, map_add, ha, hb]
      mul_mem' := fun ha hb => by change _ = _; rw [map_mul, map_mul, ha, hb]
      zero_mem' := by simp
      one_mem' := by simp
      inv_mem' := fun {a} ha => by change _ = _; rw [map_inv₀, map_inv₀, ha]
      algebraMap_mem' := fun _ => by simp }
  exact (cyclotomicIntermediateField_le_iff (F := S).mpr fun z _ hzM => by
    have hzN : z ^ N = 1 := by rcases hdvd with ⟨k, rfl⟩; rw [pow_mul, hzM, one_pow]
    change cHom N u z = cHom M v z -- unfold S carrier membership
    rw [cyclotomicRingHom_apply_of_pow_eq_one u hzN, cyclotomicRingHom_apply_of_pow_eq_one v hzM]
    exact pow_eq_pow_of_modEq_local hmod hzM) hx
lemma cyclotomicRingHom_eq_self_of_mod_one {M N : ℕ} [NeZero M] [NeZero N] (hdvd : M ∣ N)
    (u : (ZMod N)ˣ) (hmod : (u : ZMod N).val ≡ 1 [MOD M])
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField M) : cyclotomicRingHom N u x = x := by
  have hval : ((1 : (ZMod M)ˣ) : ZMod M).val ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp
  rw [cyclotomicRingHom_eq_of_dvd hdvd u 1 (hmod.trans hval.symm) hx]; exact cHom_one hx
lemma cyclotomicRingHom_mul_apply {N : ℕ} [NeZero N] (u₁ u₂ : (ZMod N)ˣ)
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField N) :
    cyclotomicRingHom N (u₁ * u₂) x = cyclotomicRingHom N u₁ (cyclotomicRingHom N u₂ x) := by
  have hmem₂ := cHom_mem u₂ hx
  rw [cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N (u₁ * u₂) ⟨x, hx⟩,
    cyclotomicRingHom_apply, cyclotomicRingEquiv_coe N u₁ ⟨cHom N u₂ x, hmem₂⟩]
  have hsub : (⟨cHom N u₂ x, hmem₂⟩ : CF N) = cyclotomicSubfieldAut N u₂ ⟨x, hx⟩ :=
    Subtype.ext (show cHom N u₂ x = _ by
      rw [cyclotomicRingHom_apply]; exact cyclotomicRingEquiv_coe N u₂ ⟨x, hx⟩)
  rw [hsub, show cyclotomicSubfieldAut N (u₁ * u₂) =
      cyclotomicSubfieldAut N u₁ * cyclotomicSubfieldAut N u₂ from
    map_mul (cyclotomicGalEquivUnitsZMod N).symm u₁ u₂]; rfl
lemma cyclotomicRingHom_comm_star {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    {x : ℂ} (hx : x ∈ cyclotomicIntermediateField N) :
    star (cyclotomicRingHom N u x) = cyclotomicRingHom N u (star x) := by
  rw [← cyclotomicRingHom_neg_one_eq_star hx, ← cyclotomicRingHom_neg_one_eq_star (cHom_mem u hx),
    ← cyclotomicRingHom_mul_apply (-1) u hx, ← cyclotomicRingHom_mul_apply u (-1) hx, mul_comm]
private lemma sum_zpow_primitive_root {q : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q) (d : ℤ) :
    ∑ t : Fin q, ξ ^ ((t.val : ℤ) * d) = if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  simp_rw [show ∀ t : Fin q, ξ ^ ((t.val : ℤ) * d) = (ξ ^ d) ^ t.val from
    fun t => by rw [mul_comm, zpow_mul, zpow_natCast]]
  have h1_iff : ξ ^ d = 1 ↔ (q : ℤ) ∣ d := hξ.zpow_eq_one_iff_dvd d; split_ifs with hdvd
  · rw [h1_iff.mpr hdvd]; simp
  · have hpow : (ξ ^ d) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hξ.pow_eq_one, one_zpow]
    have hmul := geom_sum_mul (ξ ^ d) q; rw [hpow, sub_self] at hmul
    rw [Fin.sum_univ_eq_sum_range (fun t => (ξ ^ d) ^ t) q,
      (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (mt h1_iff.mp hdvd))]
private lemma dft_inversion {q : ℕ} (hq : 0 < q) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {S : Finset ℤ} (hS : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    (c : ℤ → ℂ) {i₀ : ℤ} (hi₀ : i₀ ∈ S) :
    ∑ t : Fin q, ξ ^ (-((t.val : ℤ) * i₀)) * (∑ i ∈ S, c i * ξ ^ ((t.val : ℤ) * i)) =
      (q : ℂ) * c i₀ := by
  simp_rw [mul_sum]; rw [sum_comm]
  trans ∑ i ∈ S, c i * ∑ t : Fin q, ξ ^ ((t.val : ℤ) * (i - i₀))
  · refine sum_congr rfl fun i _ => ?_; rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [show ξ ^ ((t.val : ℤ) * (i - i₀)) = ξ ^ (-((t.val : ℤ) * i₀)) * ξ ^ ((t.val : ℤ) * i) by
      rw [← zpow_add₀ (hξ.ne_zero hq.ne')]; congr 1; ring]; ring
  rw [sum_eq_single i₀ (fun i hi hne => by
      rw [sum_zpow_primitive_root hξ (i - i₀)]
      simp [show ¬ (q : ℤ) ∣ (i - i₀) from fun hd => hne (hS i hi i₀ hi₀ hd)])
    (fun h => absurd hi₀ h), sub_self, sum_zpow_primitive_root hξ 0]
  simp only [dvd_zero, ↓reduceIte]; ring
private lemma sum_norm_sq_dft {q : ℕ} (hq : 0 < q) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {S : Finset ℤ} (hS : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j) (c : ℤ → ℂ) :
    ∑ t : Fin q, ‖∑ i ∈ S, c i * ξ ^ ((t.val : ℤ) * i)‖ ^ 2 = (q : ℝ) * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have hξr : IsRootOfUnity ξ := isRootOfUnity_iff.mpr ⟨q, hq, hξ.pow_eq_one⟩; apply ofReal_injective
  simp only [ofReal_sum, ofReal_mul, ofReal_natCast, norm_sq_coe_eq_mul_star, star_sum, sum_mul,
    mul_sum, star_mul', star_zpow₀, hξr.star_eq_inv, inv_zpow, ← zpow_neg]; rw [sum_comm]
  trans ∑ j ∈ S, ∑ i ∈ S, c i * star (c j) * ∑ t : Fin q, ξ ^ ((t.val : ℤ) * (i - j))
  · refine sum_congr rfl fun j _ => ?_; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [show ξ ^ ((t.val : ℤ) * (i - j)) = ξ ^ ((t.val : ℤ) * i) * ξ ^ (-((t.val : ℤ) * j)) by
      rw [← zpow_add₀ hξr.ne_zero]; congr 1; ring]; ring
  rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single i (fun j hj hji => by
      rw [sum_zpow_primitive_root hξ (i - j)]
      simp [show ¬ (q : ℤ) ∣ (i - j) from fun hd => hji (hS i hi j hj hd).symm])
    (fun h => absurd hi h), sub_self, sum_zpow_primitive_root hξ 0]
  simp only [dvd_zero, ↓reduceIte]; ring
private lemma not_dvd_fin_sub {p : ℕ} {i j : Fin p} (hne : i ≠ j) :
    ¬ (p : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) := fun ⟨c, hc⟩ => by
  have : (i.val : ℤ) < p ∧ (j.val : ℤ) < p := ⟨Nat.cast_lt.mpr i.isLt, Nat.cast_lt.mpr j.isLt⟩
  have : (i.val : ℤ) - (j.val : ℤ) = 0 := by rw [hc, (by nlinarith : c = 0), mul_zero]
  exact hne (Fin.ext (by omega))
private def finCastSet (p : ℕ) : Finset ℤ := univ.image (fun i : Fin p => (i.val : ℤ))
private def finExt {p : ℕ} (f : Fin p → ℂ) (k : ℤ) : ℂ :=
  if h : 0 ≤ k ∧ k.toNat < p then f ⟨k.toNat, h.right⟩ else 0
private lemma finExt_val {p : ℕ} (f : Fin p → ℂ) (i : Fin p) : finExt f (i.val : ℤ) = f i := by
  simp [finExt, i.isLt]
private lemma sum_finCastSet {α : Type*} [AddCommMonoid α] {p : ℕ} (g : ℤ → α) :
    ∑ i ∈ finCastSet p, g i = ∑ i : Fin p, g (i.val : ℤ) :=
  sum_image fun _ _ _ _ h => Fin.ext (Int.ofNat.inj h)
private lemma finCastSet_inj (p : ℕ) :
    ∀ i ∈ finCastSet p, ∀ j ∈ finCastSet p, (p : ℤ) ∣ (i - j) → i = j := fun i hi j hj hd => by
  rcases mem_image.mp hi with ⟨a, _, rfl⟩; rcases mem_image.mp hj with ⟨b, _, rfl⟩
  exact not_not.mp fun hne =>
    not_dvd_fin_sub (fun h => hne (congr_arg (fun x : Fin p => (x.val : ℤ)) h)) hd
private lemma coprime_one_add_mul {q M : ℕ} (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) (t : ℕ) :
    Nat.Coprime (1 + t * M) (q * M) := by
  rw [Nat.coprime_mul_iff_right]; refine ⟨?_, by rw [Nat.coprime_comm]; simp [add_comm]⟩
  by_contra hnot; obtain ⟨r, hrp, hr1, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  exact hrp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right (hprime r hrp hrq) t)).mp hr1)
private lemma totient_mul_of_prime_dvd {q M : ℕ} (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) : (q * M).totient = q * M.totient := by
  rw [mul_comm q M, mul_comm q M.totient]
  exact Nat.totient_mul_of_primeFactors_subset fun r hr => by
    rw [Nat.mem_primeFactors] at hr ⊢; exact ⟨hr.left, hprime r hr.left hr.right.left, hM.ne'⟩
private def case2_ker {q M : ℕ} (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    (t : Fin q) : (ZMod (q * M))ˣ :=
  ZMod.unitOfCoprime (1 + t.val * M) (coprime_one_add_mul hprime t.val)
private lemma case2_ker_modEq {q M : ℕ} [NeZero (q * M)]
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) (t : Fin q) :
    (case2_ker hprime t : ZMod (q * M)).val ≡ 1 + t.val * M [MOD q * M] ∧
    (case2_ker hprime t : ZMod (q * M)).val ≡ 1 [MOD M] := by
  have hN : (case2_ker hprime t : ZMod (q * M)).val ≡ 1 + t.val * M [MOD q * M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp [case2_ker, ZMod.coe_unitOfCoprime]
  exact ⟨hN, (hN.of_dvd (dvd_mul_left M q)).trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])⟩
private lemma case2_ker_apply_sum {q M : ℕ} [NeZero M] [NeZero (q * M)]
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M) {ζ : ℂ} (hζN : ζ ^ (q * M) = 1)
    {S : Finset ℤ} {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ CF M) (t : Fin q) :
    cHom (q * M) (case2_ker hprime t) (∑ i ∈ S, α i * ζ ^ i) =
      ∑ i ∈ S, α i * ζ ^ i * (ζ ^ M) ^ ((t.val : ℤ) * i) := by
  obtain ⟨hN, hM⟩ := case2_ker_modEq hprime t; rw [map_sum]; refine sum_congr rfl fun i hi => ?_
  rw [map_mul, cyclotomicRingHom_eq_self_of_mod_one (dvd_mul_left M q) _ hM (hα i hi), map_zpow₀,
    cyclotomicRingHom_apply_of_modEq _ hζN hN, pow_add, pow_one, mul_zpow,
    show (ζ ^ (t.val * M)) ^ i = (ζ ^ M) ^ ((t.val : ℤ) * i) by -- rewrite zpow exponent
      rw [mul_comm t.val M, pow_mul, ← zpow_natCast (ζ ^ M), ← zpow_mul], mul_assoc]
private lemma case2_setup {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (∀ r : ℕ, r.Prime → r ∣ p ^ (m - 1) → r ∣ M) ∧
    ζ ^ (p ^ (m - 1) * M) = 1 ∧ IsPrimitiveRoot (ζ ^ M) (p ^ (m - 1)) := by
  rcases hpM with ⟨M', rfl⟩
  have hm_eq : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine ⟨fun r hrp hrd => (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow hrd) ▸
      dvd_mul_right p M', by
    rw [show p ^ (m - 1) * (p * M') = p ^ m * M' by rw [hm_eq]; ring, pow_mul, hζ.pow_eq_one,
      one_pow], ?_⟩
  have h1 := hζ.pow_of_dvd hp.ne_zero (by rw [hm_eq]; exact dvd_mul_right p _)
  rw [hm_eq, Nat.mul_div_cancel_left _ hp.pos] at h1; rw [pow_mul]; exact h1.pow_of_coprime M'
    ((hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => hp2M ⟨k, by rw [hk]; ring⟩).symm.pow_right _)
/-- General uniqueness of cyclotomic expansion for $N = q M$. -/
theorem cyclotomic_decomp_unique {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) (hζprim : IsPrimitiveRoot (ζ ^ M) q)
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    {α γ : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M)
    (hγ : ∀ i ∈ S, γ i ∈ cyclotomicIntermediateField M)
    (heq : ∑ i ∈ S, α i * ζ ^ i = ∑ i ∈ S, γ i * ζ ^ i) : ∀ i ∈ S, α i = γ i := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (q * M) := ⟨hNpos.ne'⟩
  have hζ_ne : ζ ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_pow hNpos.ne'] at hζN)
  have hdiff : ∑ i ∈ S, (α i - γ i) * ζ ^ i = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, heq, sub_self]
  intro i₀ hi₀; have hinv := dft_inversion hq hζprim hS_inj (fun i => (α i - γ i) * ζ ^ i) hi₀
  rw [sum_eq_zero fun t _ => by
      rw [← case2_ker_apply_sum hprime hζN (fun i hi => sub_mem (hα i hi) (hγ i hi)) t, hdiff,
        map_zero, mul_zero]] at hinv
  exact sub_eq_zero.mp <| ((mul_eq_zero.mp hinv.symm).resolve_left (Nat.cast_ne_zero.mpr hq.ne') |>
    mul_eq_zero.mp).resolve_right (zpow_ne_zero i₀ hζ_ne)
/-- General form of **Lemma 5.2.1 (`lemma:Mcase2`)**. -/
theorem normTrace_sum_case2_general {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hprime : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) (hζprim : IsPrimitiveRoot (ζ ^ M) q)
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, (q : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i) := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (q * M) := ⟨hNpos.ne'⟩
  have hβ_mem : (∑ i ∈ S, α i * ζ ^ i) ∈ CF (q * M) := sum_mem fun i hi =>
    mul_mem (cyclotomicIntermediateField_le_of_dvd hNpos.ne' (dvd_mul_left M q) (hα i hi))
      (zpow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hζN) i)
  rw [normTrace_eq_avg_cyclotomic hβ_mem]
  let lift : (ZMod M)ˣ → (ZMod (q * M))ˣ := fun v =>
    ZMod.unitOfCoprime (v : ZMod M).val (Nat.coprime_mul_iff_right.mpr ⟨by
      by_contra hnot; obtain ⟨r, hrp, hr1, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      exact hrp.not_dvd_one ((ZMod.val_coe_unit_coprime v).gcd_eq_one ▸
        Nat.dvd_gcd hr1 (hprime r hrp hrq)), ZMod.val_coe_unit_coprime v⟩)
  have hlift : ∀ v : (ZMod M)ˣ, (lift v : ZMod (q * M)).val = (v : ZMod M).val := fun v => by
    simpa only [lift, ZMod.coe_unitOfCoprime] using
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_mul_of_pos_left M hq))
  let e : (ZMod M)ˣ × Fin q → (ZMod (q * M))ˣ := fun ⟨v, t⟩ => lift v * case2_ker hprime t
  have he_bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr ⟨by
    rintro ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ heq
    have hv_eq : v₁ = v₂ := Units.ext (by
      simpa [e, lift, case2_ker, ZMod.coe_unitOfCoprime, map_mul, map_add] using congr_arg
        (fun u : (ZMod (q * M))ˣ => ZMod.castHom (dvd_mul_left M q) (ZMod M) u) heq)
    subst hv_eq; have hkt : case2_ker hprime t₁ = case2_ker hprime t₂ := mul_left_cancel heq
    have hm := (case2_ker_modEq hprime t₁).left.symm.trans (hkt ▸ (case2_ker_modEq hprime t₂).left)
    rcases Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm) with ⟨k, hk⟩
    exact Prod.ext rfl (not_not.mp fun hne => not_dvd_fin_sub (Ne.symm hne)
      ⟨k, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
        (by push_cast at hk; linear_combination hk)⟩), by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, totient_mul_of_prime_dvd hM hprime, mul_comm]⟩
  have hinner : ∀ v : (ZMod M)ˣ,
      ∑ t : Fin q, ‖cHom (q * M) (e (v, t)) (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 =
        (q : ℝ) * ∑ i ∈ S, ‖cHom M v (α i)‖ ^ 2 := fun v => by
    set w := cHom (q * M) (lift v) ζ
    rw [sum_congr rfl fun t _ => by
        rw [cyclotomicRingHom_mul_apply (lift v) (case2_ker hprime t) hβ_mem,
          case2_ker_apply_sum hprime hζN hα t, map_sum, sum_congr rfl fun i hi => by
            rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_pow,
              cyclotomicRingHom_eq_of_dvd (dvd_mul_left M q) (lift v) v
                (by rw [hlift v]) (hα i hi)]],
      sum_norm_sq_dft hq ((map_pow (cHom (q * M) (lift v)) ζ M) ▸
        hζprim.map_of_injective (cHom (q * M) (lift v)).injective) hS_inj
        (fun i => cHom M v (α i) * w ^ i)]
    have hw_root : IsRootOfUnity w :=
      isRootOfUnity_iff.mpr ⟨q * M, hNpos, by rw [← map_pow, hζN, map_one]⟩
    congr 1; exact sum_congr rfl fun i _ => by rw [norm_mul, (hw_root.zpow i).norm_eq_one, mul_one]
  rw [show ∑ u : (ZMod (q * M))ˣ, ‖cHom (q * M) u (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 =
      ∑ v : (ZMod M)ˣ, ∑ t : Fin q, ‖cHom (q * M) (e (v, t)) (∑ i ∈ S, α i * ζ ^ i)‖ ^ 2 by
    rw [← Fintype.sum_prod_type']; exact (Fintype.sum_bijective e he_bij _ _ fun _ => rfl).symm]
  simp_rw [hinner, ← mul_sum]; rw [sum_comm, ZMod.card_units_eq_totient,
    totient_mul_of_prime_dvd hM hprime, Nat.cast_mul, ← ZMod.card_units_eq_totient,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne'), sum_div]
  exact sum_congr rfl fun i hi => (normTrace_eq_avg_cyclotomic (hα i hi)).symm
/-- **Lemma 5.2.1 (`lemma:Mcase2`)** in the exact setting of Section 5.2. -/
theorem lemma_Mcase2 {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, normTrace (α i) := by
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup hp hm hpM hp2M hζ
  exact normTrace_sum_case2_general (pow_pos hp.pos _) hM hprime hζN hζprim hS_inj hα
/-- One-step specialization of **Lemma 5.2.1**: $N = p M$ with $p \mid M$. -/
theorem lemma_Mcase2_step {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hpM : p ∣ M)
    {α : Fin p → ℂ} (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M) :
    normTrace (∑ i : Fin p, α i * zeta (p * M) ^ (i : ℕ)) = ∑ i : Fin p, normTrace (α i) := by
  have hζprim : IsPrimitiveRoot (zeta (p * M) ^ M) p := by
    have h1 := (isPrimitiveRoot_zeta (Nat.mul_pos hp.pos hM)).pow_of_dvd hM.ne' (dvd_mul_left M p)
    rwa [Nat.mul_div_cancel _ hM] at h1
  rw [← (sum_finCastSet (fun i => finExt α i * zeta (p * M) ^ i)).trans
      (sum_congr rfl fun a _ => by rw [finExt_val, zpow_natCast]),
    ← (sum_finCastSet (fun i => normTrace (finExt α i))).trans
      (sum_congr rfl fun a _ => by rw [finExt_val])]
  exact normTrace_sum_case2_general hp.pos hM
    (fun r hrp hrd => by rwa [(Nat.prime_dvd_prime_iff_eq hrp hp).mp hrd])
    (zeta_pow_self (p * M)) hζprim (finCastSet_inj p)
    fun i hi => by rcases mem_image.mp hi with ⟨a, _, rfl⟩; rw [finExt_val]; exact hα a
private lemma exists_int_poly_zeta {n : ℕ} (hn : 0 < n) {β : ℂ} (hint : IsIntegral ℤ β)
    (hmem : β ∈ CF n) : ∃ P : ℤ[X], β = aeval (zeta n) P := by
  have : NeZero n := ⟨hn.ne'⟩; let K := CF n
  let ζK : K := ⟨zeta n, zeta_mem_cyclotomicIntermediateField⟩
  have hprimK : IsPrimitiveRoot ζK n := IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot (K.val ζK) n from isPrimitiveRoot_zeta hn) K.val.injective
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (n := n) (K := K) hprimK
  obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp (isIntegral_subtype hmem hint)
  rcases (show (y : K) ∈ (aeval ζK : ℤ[X] →ₐ[ℤ] K).range by
    rw [← Algebra.adjoin_singleton_eq_range_aeval ℤ ζK]; exact y.property) with ⟨P, hP⟩
  exact ⟨P, ((congr_arg Subtype.val (hP.trans hy)).symm).trans (map_aeval_int K.val.toRingHom ζK P)⟩
private lemma exists_integral_decomp_of_zeta_factor {q M : ℕ} (hq : 0 < q) (hM : 0 < M)
    {ζ : ℂ} (hζN : ζ ^ (q * M) = 1) {w : ℂ} (hwM : w ^ M = 1) {r : ℤ}
    (hfac : zeta (q * M) = w * ζ ^ r) {S : Finset ℤ} (hS_rep : ∀ k : ℤ, ∃ i ∈ S, (q : ℤ) ∣ (k - i))
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ CF (q * M)) :
    ∃ α : ℤ → ℂ, (∀ i ∈ S, IsIntegral ℤ (α i) ∧ α i ∈ CF M) ∧ β = ∑ i ∈ S, α i * ζ ^ i := by
  have hNpos := Nat.mul_pos hq hM; have : NeZero M := ⟨hM.ne'⟩
  have hζ_ne : ζ ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_pow hNpos.ne'] at hζN)
  obtain ⟨P, hP⟩ := exists_int_poly_zeta hNpos hint hmem
  choose rep hrep_mem hrep_dvd using fun k : ℕ => hS_rep ((k : ℤ) * r)
  choose quot hquot using fun k : ℕ => hrep_dvd k
  have hζqM : (ζ ^ q) ^ M = 1 := by rw [← pow_mul, hζN]
  let cf : ℕ → ℂ := fun k => (P.coeff k : ℂ) * w ^ k * (ζ ^ q) ^ (quot k)
  refine ⟨fun i => ∑ k ∈ (range (P.natDegree + 1)).filter (fun k => rep k = i), cf k,
    fun i _ => ⟨IsIntegral.sum _ fun k _ => ((isIntegral_algebraMap (x := P.coeff k)).mul
        ((isRootOfUnity_iff.mpr ⟨M, hM, hwM⟩).pow k).isIntegral).mul
        ((isRootOfUnity_iff.mpr ⟨M, hM, hζqM⟩).zpow _).isIntegral,
      sum_mem fun k _ => mul_mem (mul_mem (by simp)
        (pow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hwM) k))
        (zpow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one hζqM) (quot k))⟩, ?_⟩
  rw [hP, aeval_eq_sum_range, sum_congr rfl fun k _ => show P.coeff k • zeta (q * M) ^ k =
      cf k * ζ ^ (rep k) by
    rw [zsmul_eq_mul, hfac, mul_pow, show (ζ ^ r) ^ k = (ζ ^ q) ^ (quot k) * ζ ^ (rep k) by
      rw [← zpow_natCast (ζ ^ r), ← zpow_mul, ← zpow_natCast ζ q, ← zpow_mul, ← zpow_add₀ hζ_ne]
      congr 1; linarith [hquot k]]; simp only [cf]; ring,
    ← sum_fiberwise_of_maps_to (g := rep) (t := S) (fun k _ => hrep_mem k)]
  exact sum_congr rfl fun i _ => by
    rw [sum_mul]; exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).right]
private lemma bezout_zeta_factor {A B M q : ℕ} (hA : 0 < A) (hcop : Nat.Coprime A B)
    (hN : q * M = A * B) (hBM : B ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ A) :
    ∃ (w : ℂ) (r : ℕ), w ^ M = 1 ∧ zeta (q * M) = w * ζ ^ (r : ℤ) := by
  have : NeZero A := ⟨hA.ne'⟩
  have hbez := Nat.gcd_eq_gcd_ab A B; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let a := Nat.gcdA A B; let b := Nat.gcdB A B; let zN := zeta (q * M)
  have hwM : (zN ^ ((A : ℤ) * a)) ^ M = 1 := by
    rcases hBM with ⟨c, hc⟩
    rw [← zpow_natCast, ← zpow_mul, show (A : ℤ) * a * (M : ℤ) = ((q * M : ℕ) : ℤ) * (a * c) by
      rw [hN, hc]; push_cast; ring, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
  have huA : (zN ^ ((B : ℤ) * b)) ^ A = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show (B : ℤ) * b * (A : ℤ) = ((q * M : ℕ) : ℤ) * b by
      rw [hN]; push_cast; ring, zpow_mul, zpow_natCast, zeta_pow_self, one_zpow]
  obtain ⟨r, _, hr⟩ := hζ.eq_pow_of_pow_eq_one huA
  exact ⟨zN ^ ((A : ℤ) * a), r, hwM, (show zN = zN ^ ((A : ℤ) * a) * zN ^ ((B : ℤ) * b) by
    rw [← zpow_add₀ (zeta_ne_zero _), ← hbez, zpow_one]).trans (by rw [zpow_natCast, hr])⟩
private lemma exists_fin_decomp_of_zeta_factor {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {ζ : ℂ} (hζN : ζ ^ (p * M) = 1) {w : ℂ} (hwM : w ^ M = 1) {r : ℤ}
    (hfac : zeta (p * M) = w * ζ ^ r) {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ CF (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ CF M) ∧
      β = ∑ i : Fin p, α i * ζ ^ (i : ℕ) := by
  have hrep : ∀ k : ℤ, ∃ i ∈ finCastSet p, (p : ℤ) ∣ (k - i) := fun k => by
    have h0 := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hlt : (k % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hp.pos); omega
    refine ⟨((k % (p : ℤ)).toNat : ℤ), mem_image.mpr ⟨⟨_, hlt⟩, mem_univ _, rfl⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]; exact ⟨k / (p : ℤ), by linarith [Int.mul_ediv_add_emod k (p : ℤ)]⟩
  obtain ⟨α', hα', hβ⟩ :=
    exists_integral_decomp_of_zeta_factor hp.pos hM hζN hwM hfac hrep hint hmem
  exact ⟨fun i => α' (i.val : ℤ), fun i => hα' _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩),
    by rw [hβ, sum_finCastSet]; exact sum_congr rfl fun i _ => by simp⟩
/-- Existence of integral cyclotomic decomposition in the one-step case $N = p M$. -/
theorem exists_cyclotomic_decomp_step {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i : Fin p, α i * zeta (p * M) ^ (i : ℕ) :=
  exists_fin_decomp_of_zeta_factor hp hM (zeta_pow_self _) (one_pow M) (r := 1) (by simp) hint hmem
/-- Existence of integral cyclotomic decomposition in Section 5.2 ($p^m \parallel N$). -/
theorem exists_cyclotomic_decomp_case2 {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_rep : ∀ k : ℤ, ∃ i ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (k - i))
    {β : ℂ} (hint : IsIntegral ℤ β) (hmem : β ∈ cyclotomicIntermediateField (p ^ (m - 1) * M)) :
    ∃ α : ℤ → ℂ, (∀ i ∈ S, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i ∈ S, α i * ζ ^ i := by
  obtain ⟨_, hζN, _⟩ := case2_setup hp hm hpM hp2M hζ; rcases hpM with ⟨M', rfl⟩
  obtain ⟨w, r, hwM, hfac⟩ := bezout_zeta_factor (pow_pos hp.pos _)
    ((hp.coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ => hp2M ⟨k, by rw [hk]; ring⟩).pow_left m)
    (show p ^ (m - 1) * (p * M') = p ^ m * M' by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]) (dvd_mul_left M' p) hζ
  exact exists_integral_decomp_of_zeta_factor (pow_pos hp.pos _) hM hζN hwM hfac hS_rep hint hmem
/-- Reality condition in Section 5.2 for odd prime $p$. -/
theorem cyclotomic_decomp_real_odd {p m M : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hM : 0 < M)
    (hpM : p ∣ M) (hp2M : ¬ p ^ 2 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ m))
    {S : Finset ℤ} (hS_symm : ∀ i ∈ S, -i ∈ S)
    (hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((p ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j)
    {α : ℤ → ℂ} (hα : ∀ i ∈ S, α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i ∈ S, α i * ζ ^ i).im = 0) : ∀ i ∈ S, star (α i) = α (-i) := by
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup hp hm hpM hp2M hζ
  have hζ_root : IsRootOfUnity ζ := isRootOfUnity_iff.mpr ⟨p ^ m, pow_pos hp.pos _, hζ.pow_eq_one⟩
  have huniq := cyclotomic_decomp_unique (pow_pos hp.pos _) hM hprime hζN hζprim hS_inj
    (fun i hi => star_mem_cyclotomicIntermediateField (hα (-i) (hS_symm i hi))) hα (by
      rw [← show star (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, α i * ζ ^ i from conj_eq_iff_im.mpr hreal,
        star_sum]
      exact sum_bij (fun i _ => -i) (fun i hi => hS_symm i hi) (fun _ _ _ _ h => neg_inj.mp h)
        (fun j hj => ⟨-j, hS_symm j hj, neg_neg j⟩) fun i _ => by
          rw [star_mul', star_zpow₀, hζ_root.star_eq_inv, inv_zpow, zpow_neg, inv_inv, mul_comm])
  intro i hi; simpa [neg_neg] using huniq (-i) (hS_symm i hi)
/-- Reality condition in Section 5.2 for $p = 2$, $m \ge 2$. -/
theorem cyclotomic_decomp_real_two {m M : ℕ} (hm : 2 ≤ m) (hM : 0 < M)
    (h2M : 2 ∣ M) (h4M : ¬ 4 ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 ^ m)) {α : ℤ → ℂ}
    (hα : ∀ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ),
      α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ), α i * ζ ^ i).im = 0) :
    (∀ i ∈ Icc (-((2 ^ (m - 2) : ℤ) - 1)) (2 ^ (m - 2) : ℤ),
      i < 2 ^ (m - 2) → star (α i) = α (-i)) ∧
    star (ζ ^ (2 ^ (m - 2) : ℤ) * α (2 ^ (m - 2) : ℤ)) =
      ζ ^ (2 ^ (m - 2) : ℤ) * α (2 ^ (m - 2) : ℤ) := by
  set H : ℤ := (2 ^ (m - 2) : ℤ); set S : Finset ℤ := Icc (-(H - 1)) H
  have hH_pos : 0 < H := by positivity
  have hq_eq : ((2 ^ (m - 1) : ℕ) : ℤ) = 2 * H := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; push_cast [H]; ring
  obtain ⟨hprime, hζN, hζprim⟩ := case2_setup Nat.prime_two hm h2M (by simpa using h4M) hζ
  have hS_inj : ∀ i ∈ S, ∀ j ∈ S, ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (i - j) → i = j :=
    fun i hi j hj ⟨k, hk⟩ => by
      rw [hq_eq] at hk; simp only [S, mem_Icc] at hi hj
      have : i - j = 0 := by rw [hk, (by nlinarith : k = 0), mul_zero]
      omega
  have hζ_root : IsRootOfUnity ζ :=
    isRootOfUnity_iff.mpr ⟨2 ^ m, pow_pos (by norm_num) _, hζ.pow_eq_one⟩
  have hζ_half : ζ ^ (2 * H) = -1 := by
    rw [← hq_eq, zpow_natCast]; exact (sq_eq_one_iff.mp (by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hζ.pow_eq_one])).resolve_left
      fun heq => by
        have := Nat.le_of_dvd (pow_pos (by norm_num) _) (hζ.dvd_of_pow_eq_one _ heq)
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : m - 1 < m); omega
  have hζH_star : star (ζ ^ H) = -(ζ ^ H) := by
    rw [star_zpow₀, hζ_root.star_eq_inv, inv_zpow, ← zpow_neg]
    have hmul : ζ ^ (-H) * ζ ^ (2 * H) = ζ ^ H := by rw [← zpow_add₀ hζ_root.ne_zero]; congr 1; ring
    rw [hζ_half] at hmul; linear_combination -hmul
  let γ : ℤ → ℂ := fun i => if i = H then -star (α H) else star (α (-i))
  have hH_mem : H ∈ S := by simp only [S, mem_Icc]; omega
  have huniq := cyclotomic_decomp_unique (pow_pos (by norm_num) _) hM hprime hζN hζprim hS_inj
    (α := γ) (γ := α) (fun i hi => by
      simp only [γ]; split_ifs with hiH
      · exact neg_mem (star_mem_cyclotomicIntermediateField (hα H hH_mem))
      · exact star_mem_cyclotomicIntermediateField
          (hα (-i) (by simp only [S, mem_Icc] at hi ⊢; omega))) hα (by
      rw [← show star (∑ i ∈ S, α i * ζ ^ i) = ∑ i ∈ S, α i * ζ ^ i from conj_eq_iff_im.mpr hreal,
        star_sum, ← add_sum_erase _ _ hH_mem, ← add_sum_erase _ _ hH_mem]
      congr 1; · simp only [γ, ↓reduceIte, star_mul', hζH_star]; ring
      · exact sum_bij (fun i _ => -i)
          (fun i hi => by simp only [mem_erase, S, mem_Icc] at hi ⊢; omega)
          (fun _ _ _ _ h => neg_inj.mp h)
          (fun j hj => ⟨-j, by simp only [mem_erase, S, mem_Icc] at hj ⊢; omega, neg_neg j⟩)
          fun i hi => by
            simp only [γ, (mem_erase.mp hi).left, ↓reduceIte]
            rw [star_mul', star_zpow₀, hζ_root.star_eq_inv, inv_zpow, zpow_neg, inv_inv, mul_comm])
  refine ⟨fun i hi hlt => ?_, ?_⟩
  · simpa [γ, show -i ≠ H by simp only [S, mem_Icc] at hi; omega, neg_neg] using
      huniq (-i) (by simp only [S, mem_Icc] at hi ⊢; omega)
  · have h := huniq H hH_mem; simp only [γ, ↓reduceIte] at h
    rw [star_mul', hζH_star, show star (α H) = -(α H) by linear_combination -h]; ring
/-! ### 3. Squarefree Prime Step, Cassels Equations (1)–(2), and Lemmas 6.0.1 & 6.4.1 -/
/-- Existence of integral cyclotomic decomposition in the coprime case $N = p M$ ($p \nmid M$). -/
theorem exists_cyclotomic_decomp_coprime {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {β : ℂ} (hint : IsIntegral ℤ β)
    (hmem : β ∈ cyclotomicIntermediateField (p * M)) :
    ∃ α : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) ∧
      β = ∑ i : Fin p, α i * ζ ^ (i : ℕ) := by
  obtain ⟨w, r, hwM, hfac⟩ :=
    bezout_zeta_factor hp.pos (hp.coprime_iff_not_dvd.mpr hndvd) rfl (dvd_refl M) hζ
  exact exists_fin_decomp_of_zeta_factor hp hM (by simp [pow_mul, hζ.pow_eq_one]) hwM hfac hint hmem
private noncomputable def units_crt_equiv {p M : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ M) :
    (ZMod (p * M))ˣ ≃* (ZMod p)ˣ × (ZMod M)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd)).toMulEquiv).trans
    MulEquiv.prodUnits
private lemma crt_hom_apply_sum {p M : ℕ} [NeZero p] [NeZero M] [NeZero (p * M)] (hp : p.Prime)
    (hndvd : ¬ p ∣ M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ} (hα : ∀ i, α i ∈ CF M)
    (k : (ZMod p)ˣ) (v : (ZMod M)ˣ) :
    cHom (p * M) ((units_crt_equiv hp hndvd).symm (k, v)) (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ∑ i : Fin p, cHom M v (α i) * ζ ^ ((k : ZMod p).val * (i : ℕ)) := by
  set u := (units_crt_equiv hp hndvd).symm (k, v)
  have hap : ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hndvd) (u : ZMod (p * M)) =
      ((k : ZMod p), (v : ZMod M)) := by
    have h := (units_crt_equiv hp hndvd).apply_symm_apply (k, v)
    exact Prod.ext (congrArg (fun x => (x.fst : ZMod p)) h) (congrArg (fun x => (x.snd : ZMod M)) h)
  rw [← ZMod.natCast_zmod_val (u : ZMod (p * M)), map_natCast] at hap; rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul, map_pow, cyclotomicRingHom_eq_of_dvd (dvd_mul_left M p) u v
        ((ZMod.natCast_eq_natCast_iff ..).mp (by
          simpa [ZMod.natCast_zmod_val] using congr_arg Prod.snd hap)) (hα i),
      cyclotomicRingHom_eq_of_dvd (dvd_mul_right p M) u k
        ((ZMod.natCast_eq_natCast_iff ..).mp (by
          simpa [ZMod.natCast_zmod_val] using congr_arg Prod.fst hap))
        (mem_cyclotomicIntermediateField_of_pow_eq_one hζ.pow_eq_one),
      cyclotomicRingHom_apply_of_pow_eq_one k hζ.pow_eq_one, ← pow_mul]
/-- Uniqueness up to a constant in the coprime prime step $N = p M$ ($p \nmid M$). -/
theorem cyclotomic_decomp_coprime_unique {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α γ : Fin p → ℂ}
    (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M)
    (hγ : ∀ i : Fin p, γ i ∈ cyclotomicIntermediateField M)
    (heq : ∑ i : Fin p, α i * ζ ^ (i : ℕ) = ∑ i : Fin p, γ i * ζ ^ (i : ℕ)) :
    ∃ c ∈ cyclotomicIntermediateField M, ∀ i : Fin p, α i = γ i + c := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp.pos hM).ne'⟩
  let d : Fin p → ℂ := fun i => α i - γ i
  have hd_mem : ∀ i : Fin p, d i ∈ CF M := fun i => sub_mem (hα i) (hγ i)
  have hd_sum : ∑ i : Fin p, d i * ζ ^ (i : ℕ) = 0 := by
    simp_rw [d, sub_mul, sum_sub_distrib, heq, sub_self]
  have hsum_nz : ∀ t : Fin p, t.val ≠ 0 → ∑ i : Fin p, d i * ζ ^ (t.val * i.val) = 0 :=
    fun t ht0 => by
    let k : (ZMod p)ˣ := ZMod.unitOfCoprime t.val ((hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) t.isLt)).symm)
    have h0 : ∑ i : Fin p, cHom M 1 (d i) * ζ ^ ((k : ZMod p).val * (i : ℕ)) = 0 :=
      (crt_hom_apply_sum hp hndvd hζ hd_mem k 1).symm.trans (by rw [hd_sum, map_zero])
    rw [← h0, ← show (k : ZMod p).val = t.val by
        simp only [k, ZMod.coe_unitOfCoprime]; exact ZMod.val_natCast_of_lt t.isLt]
    exact sum_congr rfl fun i _ => by rw [cHom_one (hd_mem i)]
  have hd_const : ∀ j : Fin p, (p : ℂ) * d j = ∑ i : Fin p, d i := fun j => by
    have hinv := dft_inversion hp.pos hζ (finCastSet_inj p) (finExt d)
      (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    rw [finExt_val] at hinv; rw [← hinv, sum_eq_single (⟨0, hp.pos⟩ : Fin p) (fun t _ ht => by
        rw [sum_finCastSet, show ∑ i : Fin p, finExt d (i.val : ℤ) * ζ ^ ((t.val : ℤ) * i.val) =
            ∑ i : Fin p, d i * ζ ^ (t.val * i.val) from sum_congr rfl fun a _ => by
              rw [finExt_val, ← Nat.cast_mul, zpow_natCast],
          hsum_nz t (fun h => ht (Fin.ext h)), mul_zero]) (fun h => absurd (mem_univ _) h)]
    simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, one_mul, mul_one, sum_finCastSet]
    exact sum_congr rfl fun a _ => finExt_val d a
  let i₀ : Fin p := ⟨0, hp.pos⟩; exact ⟨d i₀, hd_mem i₀, fun i => eq_add_of_sub_eq' <|
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) ((hd_const i).trans (hd_const i₀).symm)⟩
/-- Symmetric form of **Cassels' Equation (1)**. -/
theorem cassels_eq_one_symm {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {α : Fin p → ℂ} (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M) :
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      (∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j)) / 2 := by
  have hNpos := Nat.mul_pos hp.pos hM
  have : Fact p.Prime := ⟨hp⟩; have : NeZero M := ⟨hM.ne'⟩; have : NeZero (p * M) := ⟨hNpos.ne'⟩
  have hβ_mem : (∑ i : Fin p, α i * ζ ^ (i : ℕ)) ∈ CF (p * M) := sum_mem fun i _ =>
    mul_mem (cyclotomicIntermediateField_le_of_dvd hNpos.ne' (dvd_mul_left M p) (hα i))
      (pow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one (by rw [pow_mul, hζ.pow_eq_one,
        one_pow])) _)
  let e := units_crt_equiv hp hndvd
  rw [normTrace_eq_avg_cyclotomic hβ_mem, show (Fintype.card (ZMod (p * M))ˣ : ℝ) =
      ((p - 1 : ℕ) : ℝ) * (Fintype.card (ZMod M)ˣ : ℝ) by
      rw [show Fintype.card (ZMod (p * M))ˣ = Fintype.card (ZMod p)ˣ * Fintype.card (ZMod M)ˣ by
        rw [← Fintype.card_prod]; exact Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]; push_cast; rfl,
    ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt))]
  have hinner : ∀ a : Fin p → ℂ,
      ∑ k : (ZMod p)ˣ, ‖∑ i : Fin p, a i * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 =
        (∑ i : Fin p, ∑ j : Fin p, ‖a i - a j‖ ^ 2) / 2 := fun a => by
    have hparseval : ∑ t : Fin p, ‖∑ i : Fin p, a i * ζ ^ (t.val * i.val)‖ ^ 2 =
        (p : ℝ) * ∑ i : Fin p, ‖a i‖ ^ 2 := by
      have hp' := sum_norm_sq_dft hp.pos hζ (finCastSet_inj p) (finExt a)
      simp_rw [sum_finCastSet, finExt_val, ← Nat.cast_mul, zpow_natCast] at hp'; exact hp'
    have hsplit0 : ∑ t : Fin p, ‖∑ i : Fin p, a i * ζ ^ (t.val * i.val)‖ ^ 2 =
        ‖∑ i : Fin p, a i‖ ^ 2 +
        ∑ k : (ZMod p)ˣ, ‖∑ i : Fin p, a i * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (⟨0, hp.pos⟩ : Fin p))]; congr 1; · simp
      refine sum_bij (fun (t : Fin p) ht => ZMod.unitOfCoprime t.val ((hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero fun h => (mem_erase.mp ht).left (Fin.ext h))
            t.isLt)).symm)) (fun _ _ => mem_univ _)
        (fun t₁ _ t₂ _ heq => Fin.ext (by
          simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt t₁.isLt,
            ZMod.val_natCast_of_lt t₂.isLt] using
            congr_arg (fun u : (ZMod p)ˣ => (u : ZMod p).val) heq))
        (fun k _ => ⟨⟨(k : ZMod p).val, ZMod.val_lt _⟩, mem_erase.mpr ⟨fun h => k.ne_zero (by
          rw [← ZMod.natCast_zmod_val (k : ZMod p),
            (show (k : ZMod p).val = 0 from congr_arg Fin.val h), Nat.cast_zero]),
          mem_univ _⟩, by ext; simp [ZMod.coe_unitOfCoprime]⟩)
        (fun t _ => by simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt t.isLt])
    have hlagrange : ∑ i : Fin p, ∑ j : Fin p, ‖a i - a j‖ ^ 2 =
        2 * ((p : ℝ) * ∑ i : Fin p, ‖a i‖ ^ 2 - ‖∑ i : Fin p, a i‖ ^ 2) := by
      apply ofReal_injective; simp only [ofReal_sum, ofReal_mul, ofReal_sub, ofReal_natCast,
        ofReal_ofNat, norm_sq_coe_eq_mul_star, star_sub, star_sum]
      simp_rw [show ∀ i j : Fin p, (a i - a j) * (star (a i) - star (a j)) =
          a i * star (a i) - a i * star (a j) - a j * star (a i) + a j * star (a j) from
        fun _ _ => by ring, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, ← mul_sum]; ring
    linarith
  rw [show ∑ u : (ZMod (p * M))ˣ, ‖cHom (p * M) u (∑ i : Fin p, α i * ζ ^ (i : ℕ))‖ ^ 2 =
      ∑ v : (ZMod M)ˣ, ∑ k : (ZMod p)ˣ,
        ‖∑ i : Fin p, cHom M v (α i) * ζ ^ ((k : ZMod p).val * (i : ℕ))‖ ^ 2 by
      rw [sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_bijective e.symm e.symm.bijective _ _ fun ⟨k, v⟩ => by
        rw [crt_hom_apply_sum hp hndvd hζ hα k v]).symm]
  simp_rw [hinner]; rw [← sum_div, sum_comm, show (∑ i : Fin p, ∑ v : (ZMod M)ˣ, ∑ j : Fin p,
        ‖cHom M v (α i) - cHom M v (α j)‖ ^ 2) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ v : (ZMod M)ˣ, ‖cHom M v (α i - α j)‖ ^ 2 from
      sum_congr rfl fun i _ => (sum_comm).trans
        (sum_congr rfl fun j _ => sum_congr rfl fun v _ => by rw [map_sub]),
    div_right_comm, sum_div]; congr 1
  exact sum_congr rfl fun i _ => (sum_div ..).trans <|
    sum_congr rfl fun j _ => (normTrace_eq_avg_cyclotomic (sub_mem (hα i) (hα j))).symm
private lemma normTrace_sub_comm {M : ℕ} (hM : 0 < M) {x y : ℂ}
    (hx : IsIntegral ℤ x ∧ x ∈ CF M) (hy : IsIntegral ℤ y ∧ y ∈ CF M) :
    normTrace (y - x) = normTrace (x - y) := by
  simpa [neg_sub] using
    normTrace_neg (isCyclotomicInt_iff.mpr ⟨hx.left.sub hy.left, M, hM, sub_mem hx.right hy.right⟩)
private lemma sum_double_eq_two_mul_sum_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) (hsym : ∀ i ∈ s, ∀ j ∈ s, f j i = f i j) (hdiag : ∀ i ∈ s, f i i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = 2 * ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, f i j =
      (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j) + (∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i hi => ?_
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    exact (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun j hj hnot => by
      simp only [mem_union, mem_filter, hj, true_and, not_or, not_lt] at hnot
      rw [le_antisymm hnot.right hnot.left, hdiag j hj]).symm
  have hgt : ∑ i ∈ s, ∑ j ∈ s.filter (· < i), f i j = ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), f i j := by
    simp_rw [sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      split_ifs <;> [exact hsym i hi j hj; rfl]
  linarith
private lemma sum_ne_eq_sq_sub_sum_fiber_sq {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (g : ι → α) :
    ∑ i ∈ s, ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) =
      (s.card : ℝ) ^ 2 - ∑ v ∈ s.image g, ((s.filter (fun i => g i = v)).card : ℝ) ^ 2 := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) =
      (s.card : ℝ) - ((s.filter (fun j => g j = g i)).card : ℝ) := fun i _ => by
    have hcompl : ∑ j ∈ s, (if g i ≠ g j then (1 : ℝ) else 0) +
        ∑ j ∈ s, (if g j = g i then (1 : ℝ) else 0) = (s.card : ℝ) := by
      rw [← sum_add_distrib, show ∑ j ∈ s, ((if g i ≠ g j then (1 : ℝ) else 0) +
          if g j = g i then 1 else 0) = ∑ _j ∈ s, (1 : ℝ) from
        sum_congr rfl fun j _ => by by_cases he : g j = g i <;> simp [he, Ne.symm]]; simp
    have heq : ∑ j ∈ s, (if g j = g i then (1 : ℝ) else 0) =
        ((s.filter (fun j => g j = g i)).card : ℝ) := by rw [← sum_filter]; simp
    linarith
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sq]; congr 1
  rw [← sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun i hi => mem_image_of_mem g hi)]
  exact sum_congr rfl fun v _ =>
    (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).right]).trans
      (by rw [sum_const, nsmul_eq_mul, ← sq])
/-- Ordered-pair form of **Cassels' Equation (1)**. -/
theorem cassels_eq_one_lt {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ∑ i : Fin p, ∑ j ∈ univ.filter (i < ·), normTrace (α i - α j) := by
  rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right),
    sum_double_eq_two_mul_sum_lt univ (fun i j => normTrace (α i - α j))
      (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
      (fun i _ => by rw [sub_self, normTrace_zero])]; ring
/-- **Cassels' Equation (1)** (`equation:one` of Section 6.4). -/
theorem cassels_eq_one {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) =
      ((p - Snz.card : ℕ) : ℝ) * (∑ i ∈ Snz, normTrace (α i)) +
      ∑ i ∈ Snz, ∑ j ∈ Snz.filter (i < ·), normTrace (α i - α j) := by
  intro Snz; rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right)]
  set Sz := univ.filter (fun i : Fin p => α i = 0)
  have hpart : ∀ f : Fin p → ℝ, ∑ i : Fin p, f i = (∑ i ∈ Snz, f i) + (∑ i ∈ Sz, f i) := fun f => by
    simpa [Snz, Sz] using (sum_filter_add_sum_filter_not univ (fun i : Fin p => α i ≠ 0) f).symm
  have hSz_card : Sz.card = p - Snz.card := by
    have h1 := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin p => α i ≠ 0)
    simp only [card_univ, Fintype.card_fin, not_not] at h1; dsimp only [Snz, Sz]; omega
  have hfull : ∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j) =
      2 * ((Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i)) +
      ∑ i ∈ Snz, ∑ j ∈ Snz, normTrace (α i - α j) := by
    rw [hpart]; simp_rw [hpart (fun j => normTrace (α _ - α j)), sum_add_distrib]
    have hzz : ∑ i ∈ Sz, ∑ j ∈ Sz, normTrace (α i - α j) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
        rw [(mem_filter.mp hi).right, (mem_filter.mp hj).right, sub_self, normTrace_zero]
    have hnz : ∑ i ∈ Snz, ∑ j ∈ Sz, normTrace (α i - α j) =
        (Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).right, sub_zero]]; simp
    have hzn : ∑ i ∈ Sz, ∑ j ∈ Snz, normTrace (α i - α j) =
        (Sz.card : ℝ) * ∑ i ∈ Snz, normTrace (α i) := by
      rw [sum_comm, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun i hi => by
        rw [(mem_filter.mp hi).right, zero_sub, normTrace_neg (ciOfMem hM (hα j))]]; simp
    rw [hzz, hnz, hzn]; ring
  rw [hfull, sum_double_eq_two_mul_sum_lt Snz (fun i j => normTrace (α i - α j))
    (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
    (fun i _ => by rw [sub_self, normTrace_zero]), hSz_card]; ring
/-- **Cassels' Equation (2)** (`equation:two` of Section 6.4). -/
theorem cassels_eq_two {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    ((p - Snz.card : ℕ) : ℝ) * (∑ i ∈ Snz, normTrace (α i)) +
      ((Snz.card : ℝ) ^ 2 -
        ∑ v ∈ Snz.image α, ((Snz.filter (fun i => α i = v)).card : ℝ) ^ 2) / 2 ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) := by
  intro Snz; rw [cassels_eq_one hp hM hndvd hζ hα]
  have : ∑ i ∈ Snz, ∑ j ∈ Snz, (if α i ≠ α j then (1 : ℝ) else 0) ≤
      ∑ i ∈ Snz, ∑ j ∈ Snz, normTrace (α i - α j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      split_ifs with hne <;> [exact one_le_normTrace_of_ne_zero ((hα i).left.sub (hα j).left)
        (sub_ne_zero.mpr hne); exact normTrace_nonneg _]
  rw [sum_ne_eq_sq_sub_sum_fiber_sq Snz α, sum_double_eq_two_mul_sum_lt Snz
    (fun i j => normTrace (α i - α j)) (fun i _ j _ => normTrace_sub_comm hM (hα i) (hα j))
    (fun i _ => by rw [sub_self, normTrace_zero])] at this; linarith
/-- Reality condition in the coprime prime step. -/
theorem cyclotomic_decomp_coprime_real {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i : Fin p, α i * ζ ^ (i : ℕ)).im = 0) :
    ∃ lam ∈ cyclotomicIntermediateField M, ∀ i : Fin p, star (α i) = α (-i) + lam := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hstar_pow : ∀ i : Fin p, star (ζ ^ (i : ℕ)) = ζ ^ ((-i : Fin p) : ℕ) := fun i => by
    rw [star_pow, (isRootOfUnity_iff.mpr ⟨p, hp.pos, hζ.pow_eq_one⟩).star_eq_inv, inv_pow]
    have hne : ζ ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hp.ne_zero)
    refine mul_right_cancel₀ hne ((inv_mul_cancel₀ hne).trans ?_)
    rw [← pow_add]; by_cases hi0 : i = 0; · subst hi0; simp
    · simp [Fin.val_neg, hi0, Nat.sub_add_cancel i.isLt.le, hζ.pow_eq_one]
  obtain ⟨lam, hlam_mem, hlam⟩ := cyclotomic_decomp_coprime_unique hp hM hndvd hζ
    (fun j => star_mem_cyclotomicIntermediateField (hα (-j))) hα (by
      rw [← show star (∑ i : Fin p, α i * ζ ^ (i : ℕ)) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) from
        conj_eq_iff_im.mpr hreal, star_sum]
      exact sum_bij (fun j _ => -j) (fun _ _ => mem_univ _) (fun _ _ _ _ h => neg_inj.mp h)
        (fun i _ => ⟨-i, mem_univ _, neg_neg i⟩) fun j _ => by
          rw [star_mul', hstar_pow (-j), neg_neg, mul_comm])
  exact ⟨lam, hlam_mem, fun i => by simpa [neg_neg] using hlam (-i)⟩
/-- **Lemma 6.0.1 (`lemma:balanced`)** of Calegari–Morrison–Snyder. -/
theorem lemma_balanced {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    {α : Fin p → ℂ} {lam : ℂ} (hbal : ∀ i : Fin p, star (α i) = α (-i) + lam) :
    let Snz := univ.filter (fun i : Fin p => α i ≠ 0)
    star lam = -lam ∧ (lam ≠ 0 → (p + 1) / 2 ≤ Snz.card) ∧
    (IsRootOfUnity lam → lam = I ∨ lam = -I) := by
  have : NeZero p := ⟨hp.ne_zero⟩; intro Snz
  have hstar_lam : star lam = -lam := by
    have h0 := hbal 0; rw [neg_zero] at h0
    have h0' := congr_arg star h0; rw [star_star, star_add, h0] at h0'; linear_combination -h0'
  refine ⟨hstar_lam, fun hne => ?_, fun hroot => ?_⟩
  · have hcover : Snz ∪ Snz.image (fun i : Fin p => -i) = univ := by
      ext i; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, iff_true, Snz]
      by_cases hi : α i ≠ 0; · exact Or.inl hi
      · right; push Not at hi; exact ⟨-i, fun hni => hne (by
          have h := hbal i; rw [hi, hni, star_zero, zero_add] at h; exact h.symm), neg_neg i⟩
    have hα0 : α 0 ≠ 0 := fun h0 =>
      hne (by have h := hbal 0; rw [neg_zero, h0, star_zero, zero_add] at h; exact h.symm)
    have hcard_ui := card_union_add_card_inter Snz (Snz.image (fun i : Fin p => -i))
    rw [card_image_of_injective Snz neg_injective, hcover, card_univ, Fintype.card_fin] at hcard_ui
    have : 1 ≤ (Snz ∩ Snz.image (fun i : Fin p => -i)).card := card_pos.mpr ⟨0, by simp [Snz, hα0]⟩
    omega
  · have hre : lam.re = 0 := by
      have h := congrArg re hstar_lam; rw [Complex.star_def, conj_re, neg_re] at h; linarith
    have hsq : lam.im ^ 2 = 1 := by
      have h1 : ‖lam‖ ^ 2 = 1 := by rw [hroot.norm_eq_one]; norm_num
      rw [← normSq_eq_norm_sq, normSq_apply, hre] at h1; linarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;>
      exact Complex.ext (by simp [hre]) (by simp [h])
/-- **Lemma 6.4.1 (`lemma:zero`)**. -/
theorem lemma_zero {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (α : Fin p → ℂ) (c : ℂ) :
    ∑ i : Fin p, (α i - c) * ζ ^ (i : ℕ) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) ∧
    (univ.filter (fun i : Fin p => α i - c ≠ 0)).card =
      p - (univ.filter (fun i : Fin p => α i = c)).card := by
  constructor
  · have hnd : ¬ (p : ℤ) ∣ 1 := fun hd => by
      have := Int.le_of_dvd zero_lt_one hd; have : (2 : ℤ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le
      omega
    have hsum_zeta : ∑ i : Fin p, ζ ^ (i : ℕ) = 0 := by
      simpa [hnd] using sum_zpow_primitive_root hζ 1
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hsum_zeta, mul_zero, sub_zero]
  · have h1 := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin p => α i - c ≠ 0)
    simp only [card_univ, Fintype.card_fin, not_not, sub_eq_zero] at h1; omega
/-! ### 4. Cassels' Lemmas 1, 2, 3 and Lemma 6.4.2 (`lemma_thirteen`) -/
private lemma sum_sq_le_two_mul_sq_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ)
    (hsum : ∑ x ∈ s, f x = 2 * k + 1) (hle : ∀ x ∈ s, f x ≤ k) :
    ∑ x ∈ s, f x ^ 2 ≤ 2 * k ^ 2 + 1 := by
  classical
  by_cases hk1 : k ≤ 1
  · have h1 : k = 1 := by
      by_contra h; have hk0 : k = 0 := by omega
      rw [hk0, sum_eq_zero fun x hx => Nat.le_zero.mp (hk0 ▸ hle x hx)] at hsum; omega
    subst h1; rw [show ∑ x ∈ s, f x ^ 2 = ∑ x ∈ s, f x from sum_congr rfl fun x hx => by
      have := hle x hx; interval_cases f x <;> norm_num, hsum]; norm_num
  set Sk := s.filter (fun x => f x = k); set Slt := s.filter (fun x => f x ≠ k)
  set R := ∑ x ∈ Slt, f x
  have hpart : Sk.card * k + R = 2 * k + 1 := by
    have h1 := sum_filter_add_sum_filter_not s (fun x => f x = k) f
    rwa [hsum, sum_congr rfl fun x hx => (mem_filter.mp hx).right, sum_const, smul_eq_mul] at h1
  have hdiff : ∑ x ∈ s, f x ^ 2 + ∑ x ∈ s, f x * (k - f x) = k * (2 * k + 1) := by
    rw [← sum_add_distrib, ← hsum, mul_sum]; exact sum_congr rfl fun x hx => by
      have := hle x hx; rw [sq, ← mul_add, Nat.add_sub_of_le this, mul_comm]
  have hge : k - 1 ≤ ∑ x ∈ Slt, f x * (k - f x) := by
    by_cases h2 : Sk.card = 2
    · have hR1 : R = 1 := by rw [h2] at hpart; omega
      have h1 : R * (k - 1) ≤ ∑ x ∈ Slt, f x * (k - f x) := by
        rw [sum_mul]; exact sum_le_sum fun x hx => Nat.mul_le_mul_left _ (by
          have : f x ≤ R := single_le_sum (fun _ _ => Nat.zero_le _) hx; omega)
      rwa [hR1, one_mul] at h1
    · have hR : k + 1 ≤ R := by
        have : Sk.card ≤ 2 := by nlinarith
        nlinarith [show Sk.card ≤ 1 by omega]
      exact le_trans (by omega : k - 1 ≤ R) (le_trans (by simp [R] : R ≤ ∑ x ∈ Slt, f x * 1)
        (sum_le_sum fun x hx => Nat.mul_le_mul_left _ (by
          have := hle x (mem_filter.mp hx).left; have := (mem_filter.mp hx).right; omega)))
  have := hge.trans (sum_le_sum_of_subset (filter_subset _ _))
  have : 2 * k ^ 2 + k = k * (2 * k + 1) := by ring
  omega
/-- **Cassels' Lemma 1**. -/
theorem cassels_lemma1 {p M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M)
    (hsmall : normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) < ((p : ℝ) + 3) / 4) :
    ∃ c ∈ cyclotomicIntermediateField M, IsIntegral ℤ c ∧
      (p + 1) / 2 ≤ (univ.filter (fun i : Fin p => α i = c)).card := by
  by_contra hno; push Not at hno; have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  set k := (p - 1) / 2; have hp_eq : p = 2 * k + 1 := by omega
  let S := univ.image α; let f : ℂ → ℕ := fun v => (univ.filter (fun i : Fin p => α i = v)).card
  have hf_sum : ∑ v ∈ S, f v = 2 * k + 1 := by
    have h := card_eq_sum_card_fiberwise (f := α) (s := univ) (t := S)
      (fun i _ => mem_image_of_mem α (mem_univ i))
    simp only [card_univ, Fintype.card_fin] at h; rw [← h, hp_eq]
  have hsq_le : ∑ v ∈ S, f v ^ 2 ≤ 2 * k ^ 2 + 1 :=
    sum_sq_le_two_mul_sq_add_one S f k hf_sum fun v hv => by
      rcases mem_image.mp hv with ⟨i₀, _, rfl⟩
      have hlt : f (α i₀) < (p + 1) / 2 := hno (α i₀) (hα i₀).right (hα i₀).left; omega
  have hge : ((p : ℝ) ^ 2 - ∑ v ∈ S, (f v : ℝ) ^ 2) / 2 ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) := by
    rw [cassels_eq_one_symm hp hM hndvd hζ (fun i => (hα i).right)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : ∑ i : Fin p, ∑ j : Fin p, (if α i ≠ α j then (1 : ℝ) else 0) ≤
        ∑ i : Fin p, ∑ j : Fin p, normTrace (α i - α j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        split_ifs with hne <;> [exact one_le_normTrace_of_ne_zero ((hα i).left.sub (hα j).left)
          (sub_ne_zero.mpr hne); exact normTrace_nonneg _]
    have h2 := sum_ne_eq_sq_sub_sum_fiber_sq (univ : Finset (Fin p)) α
    simp only [card_univ, Fintype.card_fin] at h2; linarith
  have : ∑ v ∈ S, (f v : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 1 := by exact_mod_cast hsq_le
  have : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hp_eq
  have : ((p - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : p - 1 = 2 * k)
  have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hp.two_le; omega); nlinarith
/-- **Lemma 6.4.2 (`lemma:thirteen`)** of Calegari–Morrison–Snyder. -/
theorem lemma_thirteen {p M : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {α : Fin p → ℂ}
    (hα : ∀ i : Fin p, IsIntegral ℤ (α i) ∧ α i ∈ cyclotomicIntermediateField M)
    (hreal : (∑ i : Fin p, α i * ζ ^ (i : ℕ)).im = 0)
    (hsmall : normTrace (∑ i : Fin p, α i * ζ ^ (i : ℕ)) < 23 / 6) :
    ∃ α' : Fin p → ℂ, (∀ i : Fin p, IsIntegral ℤ (α' i) ∧ α' i ∈ cyclotomicIntermediateField M) ∧
      ∑ i : Fin p, α' i * ζ ^ (i : ℕ) = ∑ i : Fin p, α i * ζ ^ (i : ℕ) ∧
      (univ.filter (fun i : Fin p => α' i ≠ 0)).card ≤ (p - 1) / 2 ∧
      ∀ i : Fin p, star (α' i) = α' (-i) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have hp2 : p ≠ 2 := by omega
  have hp_odd := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨c, hc_mem, hc_int, hfreq⟩ := cassels_lemma1 hp hp2 hM hndvd hζ hα
    (by have : (13 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp13; linarith)
  let α' : Fin p → ℂ := fun i => α i - c
  have hα' : ∀ i : Fin p, IsIntegral ℤ (α' i) ∧ α' i ∈ CF M :=
    fun i => ⟨(hα i).left.sub hc_int, sub_mem (hα i).right hc_mem⟩
  obtain ⟨hsum_eq, hcard_eq⟩ := lemma_zero hp hζ α c
  obtain ⟨lam, _, hbal⟩ := cyclotomic_decomp_coprime_real hp hM hndvd hζ (fun i => (hα' i).right)
    (by rw [hsum_eq]; exact hreal)
  have hX_le : (univ.filter (fun i : Fin p => α' i ≠ 0)).card ≤ (p - 1) / 2 := by
    rw [hcard_eq]; omega
  have hlam0 : lam = 0 := by
    by_contra hne; have := (lemma_balanced hp hp2 hbal).right.left hne; omega
  exact ⟨α', hα', hsum_eq, hX_le, fun i => by rw [hbal i, hlam0, add_zero]⟩
private lemma normTrace_ge_three_of_mem_cyclotomic_six {α : ℂ}
    (hint : IsIntegral ℤ α) (hmem : α ∈ CF 6) (hnum : 2 ≤ numRoots α) : 3 ≤ normTrace α := by
  have h6 : 0 < 6 := by norm_num
  have : NeZero 6 := ⟨by norm_num⟩; let ζ6 := zeta 6
  obtain ⟨P, hα_eq⟩ := exists_int_poly_zeta h6 hint hmem
  have hζ6_val : ζ6 = (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * I := by
    rw [show ζ6 = exp (2 * Real.pi * I / 6) from zeta_def_of_ne_zero (by norm_num),
      (by push_cast; ring : (2 : ℂ) * Real.pi * I / 6 = ((Real.pi / 3 : ℝ) : ℂ) * I),
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hζ6_sq : ζ6 ^ 2 = ζ6 - 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hζ6_val]; push_cast; linear_combination (1 / 4 : ℂ) * I ^ 2 * h3 + (3 / 4 : ℂ) * I_sq
  have ⟨a, b, hα_eq_ab⟩ : ∃ a b : ℤ, α = (a : ℂ) + (b : ℂ) * ζ6 := by
    rw [hα_eq]; refine Polynomial.induction_on' P (fun _ _ ⟨a₁, b₁, h1⟩ ⟨a₂, b₂, h2⟩ =>
      ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, h1, h2]; push_cast; ring⟩) fun n c => ?_
    have hex : ∀ k : ℕ, ∃ a b : ℤ, ζ6 ^ k = (a : ℂ) + (b : ℂ) * ζ6 := fun k => by
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih => rcases ih with ⟨a, b, hk⟩; exact ⟨-b, a + b, by
          rw [pow_succ, hk, add_mul, mul_assoc, ← sq, hζ6_sq]; push_cast; ring⟩
    rcases hex n with ⟨a, b, hn⟩
    exact ⟨c * a, c * b, by simp only [aeval_monomial, eq_intCast]; change (c : ℂ) * ζ6 ^ n = _
                            rw [hn]; push_cast; ring⟩
  have hnt_eq : normTrace α = ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
    have h6u : ∀ u : (ZMod 6)ˣ, u = 1 ∨ u = -1 := by decide
    rw [normTrace_eq_avg_cyclotomic hmem,
      sum_congr rfl fun u _ => show ‖cHom 6 u α‖ ^ 2 = ‖α‖ ^ 2 by
        rcases h6u u with rfl | rfl <;>
          [rw [cHom_one hmem]; rw [cyclotomicRingHom_neg_one_eq_star hmem, norm_star]],
      sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by rw [ZMod.card_units_eq_totient]; norm_num),
      hα_eq_ab, hζ6_val, ← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, intCast_re, mul_re, ofReal_re, I_re, mul_zero, sub_zero, intCast_im,
      zero_mul, add_im, ofReal_im, mul_im, I_im, mul_one, add_zero, zero_add]
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hnt_eq]; set q : ℤ := a ^ 2 + a * b + b ^ 2
  have h4q : 4 * q = (2 * a + b) ^ 2 + 3 * b ^ 2 := by simp only [q]; ring
  by_contra hlt; push Not at hlt
  have hq_le : q ≤ 2 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (q : ℝ) < 3))
  have hζ6_3 : ζ6 ^ 3 = -1 := by linear_combination (ζ6 + 1) * hζ6_sq
  have hζ6_2 : (ζ6 - 1) ^ 6 = 1 := by
    rw [← hζ6_sq]; linear_combination (ζ6 ^ 9 - ζ6 ^ 6 + ζ6 ^ 3 - 1) * hζ6_3
  have hnot_ru : α ^ 6 ≠ 1 := fun h1 =>
    absurd ((numRoots_eq_one_iff (ciOfMem h6 ⟨hint, hmem⟩)).mpr (isRootOfUnity_iff.mpr ⟨6, h6, h1⟩))
      (by omega)
  have ⟨_, _⟩ : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have ⟨_, _⟩ : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
  interval_cases b <;> interval_cases a <;>
    first | omega | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; norm_num; done)
          | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; linear_combination hζ6_2)
          | (refine hnot_ru ?_; rw [hα_eq_ab]; push_cast; linear_combination (ζ6 ^ 3 - 1) * hζ6_3)
          | (rw [(by rw [hα_eq_ab]; simp : α = 0), numRoots_zero] at hnum; omega)
private lemma dvd_six_of_sf {n : ℕ} (hsf : Squarefree n) (h : ∀ q, q.Prime → q ∣ n → q ≤ 3) :
    n ∣ 6 := by
  simpa [Nat.prod_primeFactors_of_squarefree hsf] using
    prod_dvd_prod_of_subset n.primeFactors {2, 3} id fun q hq => by
      have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      have := h q hqp hqd; have := hqp.two_le; simp only [mem_insert, mem_singleton]; omega
private lemma cassels_strong_ind (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB3 : B ≤ 3)
    (hstep_sq : ∀ {p M : ℕ}, p.Prime → 0 < M → p ∣ M → ∀ {γ : Fin p → ℂ},
      (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
      k ≤ numRoots (∑ i : Fin p, γ i * zeta (p * M) ^ (i : ℕ)) →
      2 ≤ (nzFin γ).card → B ≤ ∑ i : Fin p, normTrace (γ i))
    (hstep_cop : ∀ {p M : ℕ}, p.Prime → 5 ≤ p → 0 < M → ¬ p ∣ M →
      Squarefree M → (∀ q, q.Prime → q ∣ M → q ≤ p) → ∀ {γ₀ : Fin p → ℂ} {i_c : Fin p},
      let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
      (∀ i, IsIntegral ℤ (γ₀ i) ∧ γ₀ i ∈ CF M) → (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
      (∀ v, freqFin γ₀ v ≤ freqFin γ₀ (γ₀ i_c)) → (nzFin γ).card = p - freqFin γ₀ (γ₀ i_c) →
      ∑ i : Fin p, γ i * zeta p ^ (i : ℕ) = ∑ i : Fin p, γ₀ i * zeta p ^ (i : ℕ) →
      1 ≤ freqFin γ₀ (γ₀ i_c) → k ≤ numRoots (∑ i : Fin p, γ i * zeta p ^ (i : ℕ)) →
      2 ≤ (nzFin γ).card → B ≤ normTrace (∑ i : Fin p, γ i * zeta p ^ (i : ℕ))) :
    ∀ {α : ℂ}, IsCyclotomicInt α → k ≤ numRoots α → B ≤ normTrace α := by
  suffices h : ∀ N : ℕ, 0 < N → ∀ β : ℂ, IsIntegral ℤ β → β ∈ CF N → k ≤ numRoots β →
      B ≤ normTrace β by
    intro α hα hnum; rcases hα.exists_mem_cyclotomic with ⟨N, hN, hmem⟩
    exact h N hN α hα.isIntegral hmem hnum
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN β hint hmem hnum
    have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, numRoots_zero] at hnum; omega
    have hred : ∀ {p M : ℕ} (hM : 0 < M) (hMlt : M < N) {γ : Fin p → ℂ} {ζ : ℂ},
        IsRootOfUnity ζ → (∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) →
        β = ∑ i : Fin p, γ i * ζ ^ (i : ℕ) →
        (2 ≤ (nzFin γ).card → B ≤ normTrace β) → B ≤ normTrace β :=
      fun {p M} hM hMlt {γ ζ} hζ hγ hβ_eq hge2 => by
      by_cases hX2 : 2 ≤ (nzFin γ).card; · exact hge2 hX2
      rcases eq_empty_or_nonempty (nzFin γ) with hemp | ⟨i₀, hi₀⟩
      · exact absurd (hβ_eq.trans (sum_eq_zero fun i _ => by
          have hnot : i ∉ nzFin γ := hemp ▸ notMem_empty i
          simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at hnot
          rw [hnot, zero_mul])) hβ_ne
      · have hse : β = ζ ^ (i₀ : ℕ) * γ i₀ := hβ_eq.trans (by
          rw [sum_eq_single i₀ (fun j _ hne => by
            have : j ∉ nzFin γ := fun hj =>
              hne (card_le_one.mp (by omega : (nzFin γ).card ≤ 1) j hj i₀ hi₀)
            simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at this; rw [this, zero_mul])
            (fun h => absurd (mem_univ i₀) h), mul_comm])
        have hci := ciOfMem hM (hγ i₀); rw [hse, normTrace_mul_rootOfUnity hci (hζ.pow i₀.val)]
        exact ih M hMlt hM (γ i₀) (hγ i₀).left (hγ i₀).right
          (by rwa [hse, numRoots_mul_rootOfUnity hci (hζ.pow i₀.val)] at hnum)
    by_cases h6 : N ∣ 6
    · linarith [normTrace_ge_three_of_mem_cyclotomic_six hint
        (cyclotomicIntermediateField_le_of_dvd (by norm_num) h6 hmem) (by omega)]
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ N
    · rcases hsq with ⟨p, hp, r, hr⟩; let M := p * r
      have hN_eq : N = p * M := by simp only [M]; linarith
      have hM : 0 < M := Nat.pos_of_mul_pos_left (hN_eq ▸ hN)
      obtain ⟨γ, hγ, hβ_eq⟩ := exists_cyclotomic_decomp_step hp hM hint (hN_eq ▸ hmem)
      exact hred hM (hN_eq ▸ lt_mul_of_one_lt_left hM hp.one_lt)
        (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM)) hγ hβ_eq fun hX2 => by
          rw [hβ_eq, lemma_Mcase2_step hp hM (dvd_mul_right p r) (fun i => (hγ i).right)]
          exact hstep_sq hp hM (dvd_mul_right p r) hγ (hβ_eq ▸ hnum) hX2
    · push Not at hsq
      have hsf : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun r hr hr2 =>
        hsq r hr (by simpa [sq] using hr2)
      obtain ⟨p, hp_mem, hp_max⟩ := exists_max_image N.primeFactors id (by
        obtain ⟨q, hq, hqd⟩ :=
          Nat.exists_prime_and_dvd (n := N) (fun h => h6 (by rw [h]; exact one_dvd 6))
        exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, hN.ne'⟩⟩)
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp_pr, hp_dvd, _⟩
      have hp5 : 5 ≤ p := by
        by_contra hlt; apply h6; refine dvd_six_of_sf hsf fun q hqp hqN => ?_
        have : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have hle : q ≤ p := hp_max q (Nat.mem_primeFactors.mpr ⟨hqp, hqN, hN.ne'⟩); omega
      rcases hp_dvd with ⟨M, hN_eq⟩; have hM : 0 < M := Nat.pos_of_mul_pos_left (hN_eq ▸ hN)
      have hndvd : ¬ p ∣ M := fun ⟨r, hr⟩ => hsq p hp_pr ⟨r, by rw [hN_eq, hr]; ring⟩
      obtain ⟨γ₀, hγ₀, hβ_eq0⟩ := exists_cyclotomic_decomp_coprime hp_pr hM hndvd
        (isPrimitiveRoot_zeta hp_pr.pos) hint (hN_eq ▸ hmem)
      have : Nonempty (Fin p) := ⟨⟨0, hp_pr.pos⟩⟩
      obtain ⟨c, hcS, hcmax⟩ :=
        exists_max_image (univ.image γ₀) (freqFin γ₀) (univ_nonempty.image γ₀)
      rcases mem_image.mp hcS with ⟨i_c, _, rfl⟩
      have hmax : ∀ v, freqFin γ₀ v ≤ freqFin γ₀ (γ₀ i_c) := fun v => by
        by_cases hv : v ∈ univ.image γ₀; · exact hcmax v hv
        · rw [freqFin, filter_eq_empty_iff.mpr fun i _ h => hv (mem_image.mpr ⟨i, mem_univ i, h⟩)]
          simp
      let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
      have hγ : ∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M :=
        fun i => ⟨(hγ₀ i).left.sub (hγ₀ i_c).left, sub_mem (hγ₀ i).right (hγ₀ i_c).right⟩
      obtain ⟨hsum_eq, hcard_eq⟩ :=
        lemma_zero hp_pr (isPrimitiveRoot_zeta hp_pr.pos) γ₀ (γ₀ i_c)
      have hβ_eq : β = ∑ i : Fin p, γ i * zeta p ^ (i : ℕ) := hβ_eq0.trans hsum_eq.symm
      exact hred hM (hN_eq ▸ lt_mul_of_one_lt_left hM hp_pr.one_lt)
        (isRootOfUnity_zeta hp_pr.pos) hγ hβ_eq fun hX2 => by
          rw [hβ_eq]; exact hstep_cop hp_pr hp5 hM hndvd
            (hsf.squarefree_of_dvd (hN_eq ▸ dvd_mul_left M p))
            (fun q hqp hqM => hp_max q (Nat.mem_primeFactors.mpr
              ⟨hqp, dvd_trans hqM (hN_eq ▸ dvd_mul_left M p), hN.ne'⟩))
            hγ₀ hγ hmax hcard_eq hsum_eq (card_pos.mpr ⟨i_c, by simp⟩) (hβ_eq ▸ hnum) hX2
private lemma card_le_sum_normTrace {p : ℕ} {γ : Fin p → ℂ} (hγ : ∀ i, IsIntegral ℤ (γ i)) :
    ((nzFin γ).card : ℝ) ≤ ∑ i ∈ nzFin γ, normTrace (γ i) :=
  (by simp : ((nzFin γ).card : ℝ) = ∑ _i ∈ nzFin γ, (1 : ℝ)).trans_le <|
    sum_le_sum fun i hi => one_le_normTrace_of_ne_zero (hγ i) (mem_filter.mp hi).right
private lemma two_nz_sum_normTrace_ge {p M : ℕ} (hM : 0 < M) {γ : Fin p → ℂ} {ζ : ℂ}
    (hζ : IsRootOfUnity ζ) (hγ : ∀ i : Fin p, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M)
    (hnum : 3 ≤ numRoots (∑ i : Fin p, γ i * ζ ^ (i : ℕ))) (h2 : (nzFin γ).card = 2)
    {B : ℝ} (hB : ∀ i : Fin p, 2 ≤ numRoots (γ i) → B ≤ normTrace (γ i)) :
    1 + B ≤ ∑ i ∈ nzFin γ, normTrace (γ i) := by
  obtain ⟨i₁, i₂, hne12, hpair⟩ := card_eq_two.mp h2
  have htwo : ∑ i : Fin p, γ i * ζ ^ (i : ℕ) = ζ ^ i₁.val * γ i₁ + ζ ^ i₂.val * γ i₂ := by
    rw [← sum_subset (subset_univ (nzFin γ)) (fun j _ hj => by
        simp only [nzFin, mem_filter, mem_univ, true_and, not_not] at hj; rw [hj, zero_mul]),
      hpair, sum_pair hne12, mul_comm (γ i₁), mul_comm (γ i₂)]
  have hle : numRoots (∑ i : Fin p, γ i * ζ ^ (i : ℕ)) ≤ numRoots (γ i₁) + numRoots (γ i₂) := by
    rw [htwo]
    have h := numRoots_add_le ((IsCyclotomicInt.of_isRootOfUnity (hζ.pow i₁.val)).mul
      (ciOfMem hM (hγ i₁))) ((IsCyclotomicInt.of_isRootOfUnity (hζ.pow i₂.val)).mul
      (ciOfMem hM (hγ i₂)))
    rwa [numRoots_mul_rootOfUnity (ciOfMem hM (hγ i₁)) (hζ.pow i₁.val),
      numRoots_mul_rootOfUnity (ciOfMem hM (hγ i₂)) (hζ.pow i₂.val)] at h
  have hnt1 := one_le_normTrace_of_ne_zero (hγ i₁).left
    (mem_filter.mp (show i₁ ∈ nzFin γ by rw [hpair]; simp)).right
  have hnt2 := one_le_normTrace_of_ne_zero (hγ i₂).left
    (mem_filter.mp (show i₂ ∈ nzFin γ by rw [hpair]; simp)).right
  rw [hpair, sum_pair hne12]
  by_cases h1 : 2 ≤ numRoots (γ i₁) <;> [linarith [hB i₁ h1]; linarith [hB i₂ (by omega)]]
private lemma cassels_eq_one_le {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hndvd : ¬ p ∣ M)
    {γ : Fin p → ℂ} (hγ : ∀ i, IsIntegral ℤ (γ i) ∧ γ i ∈ CF M) :
    ((p - (nzFin γ).card : ℕ) : ℝ) * (∑ i ∈ nzFin γ, normTrace (γ i)) ≤
      ((p - 1 : ℕ) : ℝ) * normTrace (∑ i : Fin p, γ i * zeta p ^ (i : ℕ)) := by
  have h := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hγ; dsimp only at h
  have hrem : (0 : ℝ) ≤ ∑ i ∈ nzFin γ, ∑ j ∈ (nzFin γ).filter (i < ·), normTrace (γ i - γ j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => normTrace_nonneg _
  simp only [nzFin] at hrem ⊢; linarith
private lemma normTrace_ge_half_p_of_max_freq_one {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {γ₀ : Fin p → ℂ} {i_c : Fin p}
    (hγ₀ : ∀ i : Fin p, IsIntegral ℤ (γ₀ i) ∧ γ₀ i ∈ CF M) (hmax1 : ∀ v, freqFin γ₀ v ≤ 1) :
    (p : ℝ) / 2 ≤ normTrace (∑ i : Fin p, (γ₀ i - γ₀ i_c) * zeta p ^ (i : ℕ)) := by
  let γ : Fin p → ℂ := fun i => γ₀ i - γ₀ i_c
  have hinj : Function.Injective γ := fun i j heq => by
    by_contra hne
    have : 2 ≤ freqFin γ₀ (γ₀ i) := (card_pair hne).symm.trans_le (card_le_card fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [sub_left_inj.mp heq])
    linarith [hmax1 (γ₀ i)]
  have hsym := cassels_eq_one_symm hp hM hndvd (isPrimitiveRoot_zeta hp.pos)
    (fun i => sub_mem (hγ₀ i).right (hγ₀ i_c).right)
  have hge : (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin p, normTrace (γ i - γ j) :=
    (by simp : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = ∑ _i : Fin p, ((p - 1 : ℕ) : ℝ)).trans_le <|
      sum_le_sum fun i _ => ((by simp [card_erase_of_mem (mem_univ i)] : ((p - 1 : ℕ) : ℝ) =
          ∑ _j ∈ univ.erase i, (1 : ℝ)).trans_le (sum_le_sum fun j hj => one_le_normTrace_of_ne_zero
          (((hγ₀ i).left.sub (hγ₀ i_c).left).sub ((hγ₀ j).left.sub (hγ₀ i_c).left))
          (sub_ne_zero.mpr fun he => (mem_erase.mp hj).left (hinj he).symm))).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
  have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt); nlinarith
/-- **Cassels' Lemma 2**: $\mathscr{N}(\alpha) \ge 2 \implies \mathscr{M}(\alpha) \ge 3 / 2$. -/
theorem cassels_lemma2 {α : ℂ} (hα : IsCyclotomicInt α) (hnum : 2 ≤ numRoots α) :
    3 / 2 ≤ normTrace α := by
  refine cassels_strong_ind 2 (le_refl 2) (3 / 2) (by norm_num) ?_ ?_ hα hnum
  · intro p M _ _ _ γ hγ _ hX2
    have := (card_le_sum_normTrace fun i => (hγ i).left).trans
      (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
    have : (2 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr hX2; linarith
  · intro p M hp hp5 hM hndvd _ _ γ₀ i_c γ hγ₀ hγ hcmax hcard_eq _ hY_pos _ hX2
    by_cases hX_max : (nzFin γ).card = p - 1
    · have hY1 : freqFin γ₀ (γ₀ i_c) = 1 := by omega
      have := normTrace_ge_half_p_of_max_freq_one hp hM hndvd (i_c := i_c) hγ₀
        (fun v => hY1 ▸ hcmax v)
      have : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp5; linarith
    · have h1 := (mul_le_mul_of_nonneg_left (card_le_sum_normTrace fun i => (hγ i).left)
        (Nat.cast_nonneg (p - (nzFin γ).card))).trans (cassels_eq_one_le hp hM hndvd hγ)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h1
      have : (2 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr hX2
      have : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp5
      have : ((nzFin γ).card : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : _ + 2 ≤ p)
      nlinarith
/-- **Cassels' Lemma 3**: $\mathscr{N}(\alpha) \ge 3 \implies \mathscr{M}(\alpha) \ge 2$. -/
theorem cassels_lemma3 {α : ℂ} (hα : IsCyclotomicInt α) (hnum : 3 ≤ numRoots α) :
    2 ≤ normTrace α := by
  refine cassels_strong_ind 3 (by norm_num) 2 (by norm_num) ?_ ?_ hα hnum
  · intro p M hp hM _ γ hγ hnum hX2
    by_cases h2 : (nzFin γ).card = 2
    · linarith [(two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM)) hγ hnum h2
          (B := 3 / 2) fun i hi => cassels_lemma2 (ciOfMem hM (hγ i)) hi).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)]
    · have := (card_le_sum_normTrace fun i => (hγ i).left).trans
        (sum_le_univ_sum_of_nonneg fun _ => normTrace_nonneg _)
      have : (3 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
  · intro p M hp hp5 hM hndvd hM_sf hpmax γ₀ i_c γ hγ₀ hγ hcmax hcard_eq hsum_eq hY_pos hnum hX2
    by_contra hlt2; push Not at hlt2; have hle1 := cassels_eq_one_le hp hM hndvd hγ
    by_cases hp7 : 7 ≤ p
    · obtain ⟨c₁, _, _, hfreq₁⟩ := cassels_lemma1 hp (by omega) hM hndvd
        (isPrimitiveRoot_zeta hp.pos) hγ₀ (by
          rw [← hsum_eq]; have : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp7; linarith)
      have hY_ge : (p + 1) / 2 ≤ freqFin γ₀ (γ₀ i_c) := hfreq₁.trans (hcmax c₁)
      have hp7R : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp7
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : (nzFin γ).card ≤ p),
        Nat.cast_one] at hle1
      by_cases h2 : (nzFin γ).card = 2
      · have hsum_ge := two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta hp.pos) hγ hnum h2
          (B := 3 / 2) fun i hi => cassels_lemma2 (ciOfMem hM (hγ i)) hi
        rw [h2] at hle1; norm_num at hle1; nlinarith
      · have h3R : (3 : ℝ) ≤ ((nzFin γ).card : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hhiR : ((nzFin γ).card : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast (by omega : _ + 3 ≤ p)
        have := mul_le_mul_of_nonneg_left (card_le_sum_normTrace fun i => (hγ i).left)
          (show (0 : ℝ) ≤ (p : ℝ) - ((nzFin γ).card : ℝ) by linarith); nlinarith
    · have hp_eq5 : p = 5 := by have : p ≠ 6 := fun h => absurd (h ▸ hp) (by decide); omega
      subst hp_eq5
      have hM_dvd6 : M ∣ 6 := dvd_six_of_sf hM_sf fun q hqp hqM => by
        have : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have := hpmax q hqp hqM; have : q ≠ 5 := fun h => hndvd (h ▸ hqM); omega
      rcases (by omega : (nzFin γ).card = 2 ∨ (nzFin γ).card = 3 ∨ (nzFin γ).card = 4)
        with h2 | h3 | h4
      · have hsum_ge := two_nz_sum_normTrace_ge hM (isRootOfUnity_zeta hp.pos) hγ hnum h2 (B := 3)
          fun i hi => normTrace_ge_three_of_mem_cyclotomic_six (hγ i).left
            (cyclotomicIntermediateField_le_of_dvd (by norm_num) hM_dvd6 (hγ i).right) hi
        rw [h2] at hle1; norm_num at hle1; linarith
      · have heq2 := cassels_eq_two hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hγ; dsimp only at heq2
        have hsum_ge : 3 ≤ ∑ i ∈ nzFin γ, normTrace (γ i) := by
          have h := card_le_sum_normTrace fun i => (hγ i).left; rw [h3] at h; norm_num at h; exact h
        let f : ℂ → ℕ := fun v => ((nzFin γ).filter (fun i => γ i = v)).card
        have hf_sum : ∑ v ∈ (nzFin γ).image γ, f v = 3 := h3 ▸
          (card_eq_sum_card_fiberwise (f := γ) (s := nzFin γ) (t := (nzFin γ).image γ)
            fun i hi => mem_image_of_mem γ hi).symm
        have hf_bnd : ∀ v ∈ (nzFin γ).image γ, 1 ≤ f v ∧ f v ≤ 2 := fun v hv => by
          rcases mem_image.mp hv with ⟨i, hi, rfl⟩
          exact ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩, (card_le_card fun j hj => by
            simp only [nzFin, mem_filter, mem_univ, true_and, γ] at hj ⊢
            exact eq_add_of_sub_eq hj.right).trans ((hcmax _).trans (by omega))⟩
        have hfib_sqR : ∑ v ∈ (nzFin γ).image γ, (f v : ℝ) ^ 2 ≤ 5 := by
          have hle := sum_le_sum fun v hv => (hf_bnd v hv).right; rw [hf_sum, sum_const] at hle
          have hid : ∑ v ∈ (nzFin γ).image γ, (f v ^ 2 + 2) = ∑ v ∈ (nzFin γ).image γ, 3 * f v :=
            sum_congr rfl fun v hv => by rcases hf_bnd v hv with ⟨_, _⟩; interval_cases f v <;> rfl
          rw [sum_add_distrib, sum_const, ← mul_sum, hf_sum] at hid
          exact_mod_cast (by simp only [smul_eq_mul] at hle hid; omega :
            ∑ v ∈ (nzFin γ).image γ, f v ^ 2 ≤ 5)
        simp only [nzFin, f] at h3 hsum_ge hfib_sqR; rw [h3] at heq2; norm_num at heq2; linarith
      · have hY1 : freqFin γ₀ (γ₀ i_c) = 1 := by omega
        have hge := normTrace_ge_half_p_of_max_freq_one hp hM hndvd (i_c := i_c) hγ₀
          (fun v => hY1 ▸ hcmax v); norm_num at hge; linarith
/-! ### 5. Exact Formula for $\mathscr{M}(1 + \zeta_n)$ (Section 9) -/
/-- For $n \ge 1$, $\mathscr{M}(1 + \zeta_n) = 2 (1 + \mu(n) / \varphi(n))$. -/
theorem normTrace_one_add_zeta {n : ℕ} (hn : 0 < n) :
    normTrace (1 + zeta n) = 2 * (1 + (μ n : ℝ) / (n.totient : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmem : 1 + zeta n ∈ CF n := add_mem (one_mem _) zeta_mem_cyclotomicIntermediateField
  rw [normTrace_eq_avg_cyclotomic hmem, ZMod.card_units_eq_totient]
  have hram : ∑ u : (ZMod n)ˣ, zeta n ^ (u : ZMod n).val = (μ n : ℂ) := by
    by_cases hn1 : n = 1
    · subst hn1; simp [show zeta 1 = 1 by simpa using zeta_pow_self 1]
    rw [← PaperLib.Complex.ramanujanExpSum_one_right n, PaperLib.Complex.ramanujanExpSum_def]
    refine sum_bij (fun (u : (ZMod n)ˣ) _ => (u : ZMod n).val)
      (fun u _ => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => hn1 (by
        have hcop := ZMod.val_coe_unit_coprime u; rwa [h0, Nat.coprime_zero_left] at hcop),
        (ZMod.val_lt _).le⟩, ZMod.val_coe_unit_coprime u⟩)
      (fun _ _ _ _ h => Units.ext (ZMod.val_injective n h)) (fun a ha => by
        rcases mem_filter.mp ha with ⟨haI, hcop⟩
        refine ⟨ZMod.unitOfCoprime a hcop, mem_univ _, ?_⟩; simp only [ZMod.coe_unitOfCoprime]
        exact ZMod.val_natCast_of_lt (lt_of_le_of_ne (mem_Icc.mp haI).right fun he =>
          hn1 (by subst he; exact (Nat.coprime_self a).mp hcop)))
      (fun u _ => by rw [zeta_def_of_ne_zero hn.ne', mul_one])
  have hsum_sq : ∑ u : (ZMod n)ˣ, ‖cHom n u (1 + zeta n)‖ ^ 2 =
      2 * (n.totient : ℝ) + 2 * (μ n : ℝ) := by
    apply ofReal_injective; simp only [ofReal_sum, ofReal_add, ofReal_mul, ofReal_ofNat,
      ofReal_natCast, ofReal_intCast]
    rw [sum_congr rfl fun u _ => show ((‖cHom n u (1 + zeta n)‖ ^ 2 : ℝ) : ℂ) =
        2 + zeta n ^ (u : ZMod n).val + star (zeta n ^ (u : ZMod n).val) by
      rw [map_add, map_one, cyclotomicRingHom_apply_of_pow_eq_one u (zeta_pow_self n)]
      have hw : zeta n ^ (u : ZMod n).val * star (zeta n ^ (u : ZMod n).val) = 1 := by
        rw [← norm_sq_coe_eq_mul_star, norm_pow, norm_zeta, one_pow]; norm_num
      rw [norm_sq_coe_eq_mul_star, star_add, star_one]; linear_combination hw]
    simp_rw [sum_add_distrib, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, ← star_sum, hram]; rw [Complex.star_def, map_intCast]; ring
  have : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
  rw [hsum_sq]; field_simp
/-! ### 6. Rationality of $\mathscr{M}(\beta)$ (Remark 2.0.3 & Section 9.1) -/
/-- For any cyclotomic integer $\beta$, $\deg(\beta) \cdot \mathscr{M}(\beta)$ is an integer. -/
theorem normTrace_mul_deg_mem_int {β : ℂ} (hβ : IsCyclotomicInt β) :
    ∃ m : ℤ, ((conjFinset β).card : ℝ) * normTrace β = (m : ℝ) := by
  rcases hβ.exists_mem_cyclotomic with ⟨n, hn, hmem⟩; have : NeZero n := ⟨hn.ne'⟩
  rw [normTrace_of_isAlgebraic hβ.isAlgebraic,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ.isAlgebraic).card_pos.ne')]
  let K := CF n
  have hconj_mem : ∀ z ∈ conjFinset β, z ∈ K := fun z hz =>
    let ⟨u, _, hu⟩ := mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hz)
    hu ▸ cHom_mem u hmem
  have hconj_int : ∀ z ∈ conjFinset β, IsIntegral ℤ z := fun z hz => ⟨minpoly ℤ β,
    minpoly.monic hβ.isIntegral, by
    have hrootQ : aeval z (minpoly ℚ β) = 0 := by
      rw [(isGaloisConjugate_iff.mp ((isGaloisConjugate_iff_mem_rootSet hβ.isAlgebraic).mpr
        ((mem_conjFinset_iff hβ.isAlgebraic).mp hz))).right]; exact minpoly.aeval ℚ z
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ.isIntegral, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℂ)] at hrootQ⟩
  let S : ℂ := ∑ z ∈ conjFinset β, z * star z
  have hS_mem : S ∈ K := sum_mem fun z hz =>
    mul_mem (hconj_mem z hz) (star_mem_cyclotomicIntermediateField (hconj_mem z hz))
  have hS_int : IsIntegral ℤ S := IsIntegral.sum _ fun z hz => (hconj_int z hz).mul
    (IsCyclotomicInt.star_conj (ciOfMem hn ⟨hconj_int z hz, hconj_mem z hz⟩)).isIntegral
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hS_bot : (⟨S, hS_mem⟩ : K) ∈ (⊥ : IntermediateField ℚ K) := by
    rw [← IsGalois.fixedField_top (F := ℚ) (E := K)]; rintro ⟨σ, _⟩
    let u := cyclotomicGalEquivUnitsZMod n σ; apply Subtype.ext; change (σ ⟨S, hS_mem⟩ : ℂ) = S
    rw [show (σ ⟨S, hS_mem⟩ : ℂ) = ∑ z ∈ conjFinset β, cHom n u (z * star z) by
      rw [← map_sum, ← show S = ∑ z ∈ conjFinset β, z * star z from rfl, cyclotomicRingHom_apply,
        cyclotomicRingEquiv_coe n u ⟨S, hS_mem⟩, cyclotomicSubfieldAut_cyclotomicGalEquivUnitsZMod]]
    refine sum_bij (fun z _ => cHom n u z) (fun z hz => by
        rcases mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hz) with ⟨v, -, rfl⟩
        exact image_cyclotomicRingHom_eq_conjFinset hmem ▸ mem_image.mpr
          ⟨u * v, mem_univ _, cyclotomicRingHom_mul_apply u v hmem⟩)
      (fun _ _ _ _ heq => (cHom n u).injective heq) (fun w hw => by
        rcases mem_image.mp (image_cyclotomicRingHom_eq_conjFinset hmem ▸ hw) with ⟨v, -, rfl⟩
        exact ⟨cHom n (u⁻¹ * v) β, image_cyclotomicRingHom_eq_conjFinset hmem ▸
          mem_image_of_mem _ (mem_univ _), by
            rw [← cyclotomicRingHom_mul_apply u _ hmem, ← mul_assoc, mul_inv_cancel, one_mul]⟩)
      (fun z hz => by rw [map_mul, cyclotomicRingHom_comm_star u (hconj_mem z hz)])
  rcases IntermediateField.mem_bot.mp hS_bot with ⟨q, hq⟩
  have hSq : S = (q : ℂ) := by simpa using (congr_arg Subtype.val hq).symm
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ q from by
    rcases hS_int with ⟨P, hPm, hP0⟩; refine ⟨P, hPm, (algebraMap ℚ ℂ).injective ?_⟩
    rw [map_zero, ← aeval_def]
    exact (map_aeval_int (algebraMap ℚ ℂ) q P).trans (by simpa [aeval_def, hSq] using hP0))
  exact ⟨m, ofReal_injective (by
    simp only [ofReal_sum, norm_sq_coe_eq_mul_star, ofReal_intCast]; simpa [S, ← hm] using hSq)⟩
/-- For any cyclotomic integer $\beta$, $\mathscr{M}(\beta)$ is a rational number. -/
theorem normTrace_mem_rat {β : ℂ} (hβ : IsCyclotomicInt β) : ∃ q : ℚ, normTrace β = (q : ℝ) := by
  obtain ⟨m, hm⟩ := normTrace_mul_deg_mem_int hβ
  refine ⟨(m : ℚ) / ((conjFinset β).card : ℚ), by push_cast; rw [eq_div_iff
    (Nat.cast_ne_zero.mpr (conjFinset_nonempty hβ.isAlgebraic).card_pos.ne'), mul_comm]; exact hm⟩
end Papers.arxiv_1004_0665
