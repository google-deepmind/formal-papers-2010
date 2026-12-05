module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manwah Lilian Wong, "Point mass insertion
   on the real line and non-exponential perturbation of the recursion coefficients",
   arXiv:1009.1631, https://arxiv.org/abs/1009.1631. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_1631.BernsteinSzego
public import Papers.arxiv_1009_1631.SupportAndSymmetry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.UrysohnsLemma

/-!
# Measure Existence, Pure Absolute Continuity, and Full Existential Theorem 1.1

This module combines `BernsteinSzego.lean` and `SupportAndSymmetry.lean` with an elliptic two-step
transfer-matrix Lyapunov quadratic form to establish the full measure-level existential version of
Theorem 1.1 of Manwah Lilian Wong, *Point mass insertion on the real line and non-exponential
perturbation of the recursion coefficients* (`arXiv:1009.1631v1`), under standard Lean axioms:

1. **Monic OPRL Verification for Szegő-Mapped and Rescaled Measures**:
   `isMonicOPRL_szegoOPRL` and `isMonicOPRL_realScaleMeasure`.
2. **Elliptic Two-Step Lyapunov Form & Uniform Bernstein–Szegő Density Bound**:
   `lyapunovE`, exact one-step invariance on `Circle`, telescoping lower bound for monotone
   sequences `τ_m ↗ τ_∞ ∈ (-1, 0)`, and uniform upper bound
   `exists_uniform_bound_bernsteinSzegoDensity_twoPeriodic` away from the spectral gap.
3. **Pure Absolute Continuity (`γ_y ≪ volume` and `γ₀ ≪ volume`)**:
   Passing the uniform Bernstein–Szegő bound through weak convergence along the cluster filter `l`,
   changing variables `x = 2 cos θ` on `[0, π]`, and applying Urysohn's lemma together with outer
   and inner regularity yields `szegoMap_absolutelyContinuous_volume` and
   `realScaleMeasure_absolutelyContinuous_volume`.
4. **Full Existential Measure-Level Theorem 1.1**:
   `theorem_1_1_existential_non_exponential_perturbation` for every `x₀ ∈ ℝ \ [-2, 2]` (both
   `x₀ > 2` and `x₀ < -2` via reflection symmetry) and every `0 < β < 1`.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Topology

/-! ### Part 1: Monic OPRL Verification for Szegő-Mapped and Rescaled Measures -/

private lemma chebyshevC_natDegree_and_coeff :
    ∀ m : ℕ, (chebyshevC m).natDegree = m ∧ (chebyshevC m).coeff m = if m = 0 then 2 else 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · obtain ⟨hd1, hc1⟩ := ih (m + 1) (Nat.lt_succ_self (m + 1))
      obtain ⟨hd0, _⟩ := ih m (Nat.lt_succ_of_le (Nat.le_succ m))
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hc1 ⊢
      have hX_monic : (X * chebyshevC (m + 1)).Monic := by
        refine Polynomial.monic_X.mul ?_
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hd1, hc1]
      have hX_deg : (X * chebyshevC (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        have hne1 : chebyshevC (m + 1) ≠ 0 := by
          intro h0; rw [h0, coeff_zero] at hc1; norm_num at hc1
        rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hne1, hd1]
        norm_cast; omega
      have hlt : (chebyshevC m).degree < (X * chebyshevC (m + 1)).degree := by
        rw [hX_deg]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (by rw [hd0]; exact_mod_cast (by omega : m < m + 2))
      rw [chebyshevC_add_two]
      have hmon : (X * chebyshevC (m + 1) - chebyshevC m).Monic := hX_monic.sub_of_left hlt
      have hdeg : (X * chebyshevC (m + 1) - chebyshevC m).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, hX_deg]
      have hnd : (X * chebyshevC (m + 1) - chebyshevC m).natDegree = m + 2 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdeg
      refine ⟨hnd, ?_⟩
      simpa [Polynomial.leadingCoeff, hnd] using hmon.leadingCoeff

private lemma simonVerblunskyShift_two_mul_pos {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ} (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) (n : ℕ) :
    0 < 1 - (simonVerblunskyShift ξ (2 * n)).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    rw [h2n, simonVerblunskyShift_succ, hα (2 * n - 1), Complex.ofReal_re]
    have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n - 1)
    rw [hα (2 * n - 1), Complex.norm_real, Real.norm_eq_abs] at hlt
    linarith [(abs_lt.mp hlt).2]

private lemma szegoOPRL_natDegree_and_coeff {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ} (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) (n : ℕ) :
    (szegoOPRL ξ n).natDegree = n ∧ (szegoOPRL ξ n).coeff n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < 1 - (simonVerblunskyShift ξ (2 * n)).re :=
      simonVerblunskyShift_two_mul_pos hsupp hα n
    have hcoeff_sum : ∀ j, n ≤ j →
        (∑ k ∈ range (2 * n + 1),
          C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re *
            chebyshevC (max k n - min k n)).coeff j =
          if j = n then 1 - (simonVerblunskyShift ξ (2 * n)).re else 0 := by
      intro j hj
      rw [show (∑ k ∈ range (2 * n + 1),
          C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re *
            chebyshevC (max k n - min k n)).coeff j =
        ∑ k ∈ range (2 * n + 1),
          (C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re *
            chebyshevC (max k n - min k n)).coeff j from
        map_sum (Polynomial.lcoeff ℝ j) _ _]
      have hterm : ∀ k ∈ range (2 * n + 1),
          (C ((Polynomial.opucPhi ξ (2 * n)).coeff k).re *
            chebyshevC (max k n - min k n)).coeff j =
          if j = n ∧ (k = 0 ∨ k = 2 * n) then ((Polynomial.opucPhi ξ (2 * n)).coeff k).re
          else 0 := by
        intro k hk
        have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [coeff_C_mul]
        have hdiff_le : max k n - min k n ≤ n := by omega
        by_cases hcond : j = n ∧ (k = 0 ∨ k = 2 * n)
        · rcases hcond with ⟨hjn, rfl | rfl⟩
          · subst j
            simp only [true_and, true_or, ↓reduceIte]
            have hm : max 0 n - min 0 n = n := by omega
            rw [hm, (chebyshevC_natDegree_and_coeff n).2]
            simp [hn]
          · subst j
            simp only [true_and, or_true, ↓reduceIte]
            have hm : max (2 * n) n - min (2 * n) n = n := by omega
            rw [hm, (chebyshevC_natDegree_and_coeff n).2]
            simp [hn]
        · simp only [hcond, ↓reduceIte]
          have hlt : max k n - min k n < j := by omega
          have hzero : (chebyshevC (max k n - min k n)).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [(chebyshevC_natDegree_and_coeff _).1]; exact hlt)
          rw [hzero, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hjn
      · subst j
        have h0 : (0 : ℕ) ∈ range (2 * n + 1) := Finset.mem_range.mpr (by omega)
        have h2n : 2 * n ∈ range (2 * n + 1) := Finset.mem_range.mpr (by omega)
        have hne02 : (0 : ℕ) ≠ 2 * n := by omega
        rw [Finset.sum_eq_add 0 (2 * n) hne02
          (fun k _ ⟨hk0, hk2n⟩ ↦ by simp [hk0, hk2n]) (fun h ↦ absurd h0 h) (fun h ↦ absurd h2n h)]
        simp only [true_and, true_or, or_true, ↓reduceIte]
        have hc0 : ((Polynomial.opucPhi ξ (2 * n)).coeff 0).re =
            -(simonVerblunskyShift ξ (2 * n)).re := by
          have h2n_eq : 2 * n = (2 * n - 1) + 1 := by omega
          have hverb : simonVerblunskyShift ξ (2 * n) =
              -starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).coeff 0) := by
            conv_lhs => rw [h2n_eq, simonVerblunskyShift_succ]
            rw [simonVerblunsky_def, Polynomial.verblunskyAlpha_def, ← h2n_eq,
              Polynomial.coeff_zero_eq_eval_zero]
          rw [hverb, Complex.neg_re, Complex.conj_re, neg_neg]
        have hc2n : ((Polynomial.opucPhi ξ (2 * n)).coeff (2 * n)).re = 1 := by
          have hm := (Polynomial.opucPhi_monic ξ (2 * n)).leadingCoeff
          rw [Polynomial.leadingCoeff,
            Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_opucPhi ξ (2 * n))] at hm
          rw [hm, Complex.one_re]
        rw [hc0, hc2n]; ring
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [hjn]
    have hcn : (szegoOPRL ξ n).coeff n = 1 := by
      rw [szegoOPRL_def, coeff_C_mul, hcoeff_sum n le_rfl]
      simp [inv_mul_cancel₀ hpos.ne']
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero)),
      hcn⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [szegoOPRL_def, coeff_C_mul, hcoeff_sum j hj.le]
    simp [hj.ne']

private lemma integral_chebyshevC_mul_szegoOPRL_eq_zero {ξ : Measure Circle} [IsFiniteMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ} (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ))
    {j n : ℕ} (hjn : j < n) :
    ∫ z : Circle,
      (chebyshevC j).eval (szegoProj z) * (szegoOPRL ξ n).eval (szegoProj z) ∂ξ = 0 := by
  have hpos : 0 < 1 - (simonVerblunskyShift ξ (2 * n)).re :=
    simonVerblunskyShift_two_mul_pos hsupp hα n
  have hP := isSzegoOPRL_szegoOPRL hsupp hα
  let Ψ : ℂ[X] := Polynomial.opucPhi ξ (2 * n) + Polynomial.opucPhiStar ξ (2 * n)
  have horth_k : ∀ k : ℕ, 1 ≤ k → k < 2 * n →
      MeasureTheory.circlePolyInner ξ Ψ (X ^ k) = 0 := by
    intro k hk1 hk2
    dsimp [Ψ]
    rw [MeasureTheory.circlePolyInner_add_left,
      Polynomial.opucPhi_orthog_X_pow hsupp (2 * n) hk2, zero_add]
    have hstar := Polynomial.circlePolyInner_circleStar_X_pow ξ
      (Polynomial.degree_opucPhi ξ (2 * n)).le (k := k) hk2.le
    rw [← Polynomial.opucPhiStar_def] at hstar
    rw [hstar, Polynomial.opucPhi_orthog_X_pow hsupp (2 * n) (by omega), map_zero]
  have hsum_zero :
      MeasureTheory.circlePolyInner ξ Ψ (X ^ (n - j)) +
        MeasureTheory.circlePolyInner ξ Ψ (X ^ (n + j)) = 0 := by
    rw [horth_k (n - j) (by omega) (by omega), horth_k (n + j) (by omega) (by omega), add_zero]
  have hpoint : ∀ z : Circle,
      (1 - (simonVerblunskyShift ξ (2 * n)).re) *
          ((chebyshevC j).eval (szegoProj z) * (szegoOPRL ξ n).eval (szegoProj z)) =
        (Ψ.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n - j)).eval (z : ℂ)) +
          Ψ.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n + j)).eval (z : ℂ))).re := by
    intro z
    have hcoe_C := coe_eval_chebyshevC_szegoProj j z
    have hcoe_P :
        (((szegoOPRL ξ n).eval (szegoProj z) * (1 - (simonVerblunskyShift ξ (2 * n)).re) : ℝ) : ℂ) =
          starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ) := by
      have hre : (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)).re =
          (szegoOPRL ξ n).eval (szegoProj z) * (1 - (simonVerblunskyShift ξ (2 * n)).re) := by
        dsimp [Ψ]
        rw [eval_add]
        exact ((isSzegoOPRL_def ξ (szegoOPRL ξ)).mp hP n z).symm
      have him : (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ)).im = 0 := by
        dsimp [Ψ]
        rw [eval_add, Polynomial.opucPhiStar_def,
          Polynomial.eval_circleStar_circle (2 * n) (Polynomial.degree_opucPhi ξ (2 * n)).le z]
        have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
        have hpow : starRingEnd ℂ ((z : ℂ) ^ n) * (z : ℂ) ^ (2 * n) = (z : ℂ) ^ n := by
          rw [show 2 * n = n + n by omega, pow_add, map_pow]
          calc
            starRingEnd ℂ (z : ℂ) ^ n * ((z : ℂ) ^ n * (z : ℂ) ^ n)
              = ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ n * (z : ℂ) ^ n := by rw [mul_pow]; ring
            _ = (z : ℂ) ^ n := by rw [hz_one, one_pow, one_mul]
        have heq :
            starRingEnd ℂ ((z : ℂ) ^ n) *
              ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
                (z : ℂ) ^ (2 * n) * starRingEnd ℂ ((Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ))) =
              starRingEnd ℂ ((z : ℂ) ^ n) * (Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ) +
                starRingEnd ℂ (starRingEnd ℂ ((z : ℂ) ^ n) *
                  (Polynomial.opucPhi ξ (2 * n)).eval (z : ℂ)) := by
          rw [mul_add, ← mul_assoc, hpow, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [heq, Complex.add_conj, Complex.ofReal_im]
      exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])
    have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have hpow_sub :
        (z : ℂ) ^ j * starRingEnd ℂ ((z : ℂ) ^ n) = starRingEnd ℂ ((z : ℂ) ^ (n - j)) := by
      conv_lhs => rw [show n = (n - j) + j by omega]
      rw [pow_add, map_mul, map_pow, map_pow]
      calc
        (z : ℂ) ^ j * (starRingEnd ℂ (z : ℂ) ^ (n - j) * starRingEnd ℂ (z : ℂ) ^ j)
          = ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ j * starRingEnd ℂ (z : ℂ) ^ (n - j) := by
              rw [mul_pow]; ring
        _ = starRingEnd ℂ (z : ℂ) ^ (n - j) := by rw [hz_one, one_pow, one_mul]
    have hpow_add : starRingEnd ℂ ((z : ℂ) ^ j) * starRingEnd ℂ ((z : ℂ) ^ n) =
        starRingEnd ℂ ((z : ℂ) ^ (n + j)) := by
      rw [← map_mul, ← pow_add, add_comm]
    have hprod_coe :
        (((1 - (simonVerblunskyShift ξ (2 * n)).re) *
            ((chebyshevC j).eval (szegoProj z) * (szegoOPRL ξ n).eval (szegoProj z)) : ℝ) : ℂ) =
          Ψ.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n - j)).eval (z : ℂ)) +
            Ψ.eval (z : ℂ) * starRingEnd ℂ ((X ^ (n + j)).eval (z : ℂ)) := by
      have h1 : (((1 - (simonVerblunskyShift ξ (2 * n)).re) *
            ((chebyshevC j).eval (szegoProj z) * (szegoOPRL ξ n).eval (szegoProj z)) : ℝ) : ℂ) =
          (((chebyshevC j).eval (szegoProj z) : ℝ) : ℂ) *
            (((szegoOPRL ξ n).eval (szegoProj z) *
              (1 - (simonVerblunskyShift ξ (2 * n)).re) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, hcoe_C, hcoe_P]
      simp only [eval_pow, eval_X]
      calc
        ((z : ℂ) ^ j + starRingEnd ℂ ((z : ℂ) ^ j)) * (starRingEnd ℂ ((z : ℂ) ^ n) * Ψ.eval (z : ℂ))
          = Ψ.eval (z : ℂ) * ((z : ℂ) ^ j * starRingEnd ℂ ((z : ℂ) ^ n)) +
              Ψ.eval (z : ℂ) * (starRingEnd ℂ ((z : ℂ) ^ j) * starRingEnd ℂ ((z : ℂ) ^ n)) := by
              ring
        _ = Ψ.eval (z : ℂ) * starRingEnd ℂ ((z : ℂ) ^ (n - j)) +
              Ψ.eval (z : ℂ) * starRingEnd ℂ ((z : ℂ) ^ (n + j)) := by rw [hpow_sub, hpow_add]
    have hre := congrArg Complex.re hprod_coe
    simpa [Complex.ofReal_re] using hre
  have hre_int :
      (1 - (simonVerblunskyShift ξ (2 * n)).re) *
          ∫ z : Circle, (chebyshevC j).eval (szegoProj z) * (szegoOPRL ξ n).eval (szegoProj z) ∂ξ =
        (MeasureTheory.circlePolyInner ξ Ψ (X ^ (n - j)) +
          MeasureTheory.circlePolyInner ξ Ψ (X ^ (n + j))).re := by
    rw [← integral_const_mul]
    simp_rw [hpoint]
    rw [MeasureTheory.circlePolyInner_def, MeasureTheory.circlePolyInner_def,
      ← integral_add (MeasureTheory.integrable_mul_star_eval_circle ξ Ψ (X ^ (n - j)))
        (MeasureTheory.integrable_mul_star_eval_circle ξ Ψ (X ^ (n + j)))]
    simpa only [Complex.reCLM_apply, Pi.add_apply] using
      Complex.reCLM.integral_comp_comm
        ((MeasureTheory.integrable_mul_star_eval_circle ξ Ψ (X ^ (n - j))).add
          (MeasureTheory.integrable_mul_star_eval_circle ξ Ψ (X ^ (n + j))))
  rw [hsum_zero, Complex.zero_re] at hre_int
  exact (mul_eq_zero.mp hre_int).resolve_left hpos.ne'

/-- For any probability measure `ξ` on `Circle` with infinite support and real Verblunsky
coefficients, `szegoOPRL ξ` is the monic orthogonal polynomial family of `szegoMap ξ`. -/
theorem isMonicOPRL_szegoOPRL {ξ : Measure Circle} [IsProbabilityMeasure ξ]
    (hsupp : ξ.support.Infinite) {α : ℕ → ℝ} (hα : ∀ k, simonVerblunsky ξ k = (α k : ℂ)) :
    IsMonicOPRL (szegoMap ξ) (szegoOPRL ξ) where
  monic n := by
    obtain ⟨hd, hc⟩ := szegoOPRL_natDegree_and_coeff hsupp hα n
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
  natDegree n := (szegoOPRL_natDegree_and_coeff hsupp hα n).1
  integrable f g := by
    have hfg : Continuous (fun x : ℝ ↦ f.eval x * g.eval x) := f.continuous.mul g.continuous
    rw [szegoMap_def,
      integrable_map_measure hfg.aestronglyMeasurable continuous_szegoProj.aemeasurable]
    exact (hfg.comp continuous_szegoProj).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  normSq_pos n := by
    rw [← oprlNormSq_def, oprlNormSq_szegoMap hsupp hα (isSzegoOPRL_szegoOPRL hsupp hα) n]
    have hden_pos : 0 < 1 - (if n = 0 then -1 else α (2 * n - 1)) := by
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · simp only [hn, ↓reduceIte]
        have hlt := norm_simonVerblunsky_lt_one hsupp (2 * n - 1)
        rw [hα (2 * n - 1), Complex.norm_real, Real.norm_eq_abs] at hlt
        linarith [(abs_lt.mp hlt).2]
    exact mul_pos (div_pos two_pos hden_pos) (Polynomial.opucNormSq_pos hsupp (2 * n))
  orthog m n hmn := by
    have horth_lt : ∀ a b : ℕ, a < b → realPolyInner (szegoMap ξ) (szegoOPRL ξ a) (szegoOPRL ξ b) =
        0 := by
      intro a b hab
      have hab_cont : Continuous (fun x : ℝ ↦ (szegoOPRL ξ a).eval x * (szegoOPRL ξ b).eval x) :=
        (szegoOPRL ξ a).continuous.mul (szegoOPRL ξ b).continuous
      rw [realPolyInner_def, integral_szegoMap ξ hab_cont.aestronglyMeasurable]
      have hfactor : ∀ z : Circle,
          (szegoOPRL ξ a).eval (szegoProj z) * (szegoOPRL ξ b).eval (szegoProj z) =
            (1 - (simonVerblunskyShift ξ (2 * a)).re)⁻¹ *
              ∑ k ∈ range (2 * a + 1),
                ((Polynomial.opucPhi ξ (2 * a)).coeff k).re *
                  ((chebyshevC (max k a - min k a)).eval (szegoProj z) *
                    (szegoOPRL ξ b).eval (szegoProj z)) := fun z ↦ by
        rw [szegoOPRL_def]
        simp only [eval_mul, eval_C, eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
        congr 1; ext k; ring
      simp_rw [hfactor]
      rw [integral_const_mul]
      have hint_term : ∀ k : ℕ,
          Integrable (fun z : Circle ↦
            ((Polynomial.opucPhi ξ (2 * a)).coeff k).re *
              ((chebyshevC (max k a - min k a)).eval (szegoProj z) *
                (szegoOPRL ξ b).eval (szegoProj z))) ξ := fun k ↦
        (continuous_const.mul
          (((chebyshevC (max k a - min k a)).continuous.comp continuous_szegoProj).mul
            ((szegoOPRL ξ b).continuous.comp continuous_szegoProj))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsum_int : ∀ s : Finset ℕ,
          Integrable (fun z : Circle ↦
            ∑ k ∈ s, ((Polynomial.opucPhi ξ (2 * a)).coeff k).re *
              ((chebyshevC (max k a - min k a)).eval (szegoProj z) *
                (szegoOPRL ξ b).eval (szegoProj z))) ξ ∧
          ∫ z : Circle,
            ∑ k ∈ s, ((Polynomial.opucPhi ξ (2 * a)).coeff k).re *
              ((chebyshevC (max k a - min k a)).eval (szegoProj z) *
                (szegoOPRL ξ b).eval (szegoProj z)) ∂ξ =
          ∑ k ∈ s, ∫ z : Circle,
            ((Polynomial.opucPhi ξ (2 * a)).coeff k).re *
              ((chebyshevC (max k a - min k a)).eval (szegoProj z) *
                (szegoOPRL ξ b).eval (szegoProj z)) ∂ξ := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨by simp, by simp⟩
        | insert k s hk ih =>
          refine ⟨?_, ?_⟩
          · simp_rw [Finset.sum_insert hk]
            exact (hint_term k).add ih.1
          · simp_rw [Finset.sum_insert hk]
            rw [integral_add (hint_term k) ih.1, ih.2]
      rw [(hsum_int _).2]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ ?_)
      have hk_le : k ≤ 2 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [integral_const_mul,
        integral_chebyshevC_mul_szegoOPRL_eq_zero hsupp hα (by omega), mul_zero]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact horth_lt m n hlt
    · rw [realPolyInner_comm]; exact horth_lt n m hgt

private lemma coeff_comp_C_mul_X (f : ℝ[X]) (c : ℝ) (k : ℕ) :
    (f.comp (C c * X)).coeff k = c ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul,
      coeff_X_pow, coeff_monomial]
    rcases eq_or_ne k n with rfl | h
    · simp [mul_comm]
    · simp [h]

/-- Positive linear scaling `x ↦ (y / 2) * x` preserves `IsMonicOPRL`, sending `P` to
`rescaledMonicPoly P y`. -/
theorem isMonicOPRL_realScaleMeasure {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    {y : ℝ} (hy : 0 < y) :
    IsMonicOPRL (realScaleMeasure γ y) (rescaledMonicPoly P y) := by
  have hdeg_coeff : ∀ n,
      (rescaledMonicPoly P y n).natDegree = n ∧ (rescaledMonicPoly P y n).coeff n = 1 := by
    intro n
    have hcoeff : ∀ k, (rescaledMonicPoly P y n).coeff k =
        (y / 2) ^ n * ((2 / y) ^ k * (P n).coeff k) := fun k ↦ by
      rw [rescaledMonicPoly_def, coeff_C_mul, coeff_comp_C_mul_X]
    have hcn : (rescaledMonicPoly P y n).coeff n = 1 := by
      have hlead : (P n).coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hP.natDegree n] using (hP.monic n).leadingCoeff
      rw [hcoeff n, hlead, mul_one, ← mul_pow,
        show (y / 2) * (2 / y) = 1 by field_simp [hy.ne'], one_pow]
    refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero)),
      hcn⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree]; exact hk)]
    ring
  refine
    { monic := fun n ↦ by
        obtain ⟨hd, hc⟩ := hdeg_coeff n
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
      natDegree := fun n ↦ (hdeg_coeff n).1
      integrable := fun f g ↦ by
        have hfg : Continuous (fun x : ℝ ↦ f.eval x * g.eval x) := f.continuous.mul g.continuous
        have hcont : Continuous (fun x : ℝ ↦ (y / 2) * x) := continuous_const.mul continuous_id
        rw [realScaleMeasure_def,
          integrable_map_measure hfg.aestronglyMeasurable hcont.aemeasurable]
        exact (hP.integrable (f.comp (C (y / 2) * X)) (g.comp (C (y / 2) * X))).congr
          (Filter.Eventually.of_forall fun x ↦ by simp)
      normSq_pos := fun n ↦ by
        rw [realPolyInner_rescaledMonicPoly γ P hy.ne' n n]
        exact mul_pos (by positivity) (hP.normSq_pos n)
      orthog := fun m n hmn ↦ by
        rw [realPolyInner_rescaledMonicPoly γ P hy.ne' m n, hP.orthog m n hmn, mul_zero] }

private lemma isProbabilityMeasure_realScaleMeasure (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (y : ℝ) : IsProbabilityMeasure (realScaleMeasure γ y) :=
  ⟨by
    have hcont : Continuous (fun x : ℝ ↦ (y / 2) * x) := continuous_const.mul continuous_id
    rw [realScaleMeasure_def, Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-! ### Part 2: Elliptic Two-Step Lyapunov Form & Uniform Bernstein–Szegő Density Bound -/

private def normAlgPhi (τ : ℕ → ℝ) (m : ℕ) (z : Circle) : ℂ :=
  (((Real.sqrt (algNormSq (twoPeriodicVerblunsky τ) (2 * m)))⁻¹ : ℝ) : ℂ) *
    (algPhi (twoPeriodicVerblunsky τ) (2 * m)).eval (z : ℂ)

private def normAlgPhiStar (τ : ℕ → ℝ) (m : ℕ) (z : Circle) : ℂ :=
  (((Real.sqrt (algNormSq (twoPeriodicVerblunsky τ) (2 * m)))⁻¹ : ℝ) : ℂ) *
    (algPhiStar (twoPeriodicVerblunsky τ) (2 * m)).eval (z : ℂ)

/-- The elliptic two-step transfer-matrix Lyapunov Hermitian form `E_m(z)` at step `m` for a
two-periodic Verblunsky sequence `0, τ_0, 0, τ_1, ...` on `Circle`. -/
private def lyapunovE (τ : ℕ → ℝ) (m : ℕ) (z : Circle) : ℝ :=
  (z : ℂ).im * (‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2) +
    2 * τ m *
      (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
        normAlgPhiStar τ m z).re

private lemma lyapunovE_def (τ : ℕ → ℝ) (m : ℕ) (z : Circle) :
    lyapunovE τ m z =
      (z : ℂ).im * (‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2) +
        2 * τ m *
          (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z).re := by rfl

private lemma norm_twoPeriodicVerblunsky_lt_one {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (k : ℕ) :
    |twoPeriodicVerblunsky τ k| < 1 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp
  · simpa using hτ j

private lemma norm_normAlgPhi_eq_star (τ : ℕ → ℝ) (m : ℕ) (z : Circle) :
    ‖normAlgPhi τ m z‖ = ‖normAlgPhiStar τ m z‖ := by
  dsimp [normAlgPhi, normAlgPhiStar]
  rw [norm_mul, norm_mul, algPhiStar_def,
    Polynomial.eval_circleStar_circle (2 * m) (degree_algPhi _ (2 * m)).le z,
    norm_mul, norm_pow, z.norm_coe, one_pow, one_mul, RCLike.norm_conj]

private lemma norm_sq_normAlgPhiStar_eq_inv_density {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ)
    (z : Circle) :
    ‖normAlgPhiStar τ m z‖ ^ 2 =
      (bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * m) (z : ℂ))⁻¹ := by
  have hpos : 0 < algNormSq (twoPeriodicVerblunsky τ) (2 * m) :=
    algNormSq_pos (norm_twoPeriodicVerblunsky_lt_one hτ) (2 * m)
  dsimp [normAlgPhiStar]
  rw [bernsteinSzegoDensity_def, inv_div, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hpos.le, div_eq_inv_mul]

private lemma normAlgPhi_succ {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) (z : Circle) :
    normAlgPhi τ (m + 1) z =
      (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
        ((z : ℂ) ^ 2 * normAlgPhi τ m z - (τ m : ℂ) * normAlgPhiStar τ m z) ∧
    normAlgPhiStar τ (m + 1) z =
      (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
        (normAlgPhiStar τ m z - (τ m : ℂ) * (z : ℂ) ^ 2 * normAlgPhi τ m z) := by
  let α := twoPeriodicVerblunsky τ
  have hα : ∀ k, |α k| < 1 := norm_twoPeriodicVerblunsky_lt_one hτ
  have h1 : algPhi α (2 * m + 1) = X * algPhi α (2 * m) := by
    rw [algPhi_succ]; simp [α]
  have h1s : algPhiStar α (2 * m + 1) = algPhiStar α (2 * m) := by
    rw [algPhiStar_succ]; simp [α]
  have h2 : algPhi α (2 * (m + 1)) =
      X ^ 2 * algPhi α (2 * m) - C (τ m : ℂ) * algPhiStar α (2 * m) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, algPhi_succ, h1, h1s]
    simp only [α, twoPeriodicVerblunsky_odd]; ring
  have h2s : algPhiStar α (2 * (m + 1)) =
      algPhiStar α (2 * m) - C (τ m : ℂ) * X ^ 2 * algPhi α (2 * m) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, algPhiStar_succ, h1, h1s]
    simp only [α, twoPeriodicVerblunsky_odd]; ring
  have hnsq : algNormSq α (2 * (m + 1)) = algNormSq α (2 * m) * (1 - τ m ^ 2) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, algNormSq_succ, algNormSq_succ]
    simp [α]
  have hsqrt : Real.sqrt (algNormSq α (2 * (m + 1))) =
      Real.sqrt (algNormSq α (2 * m)) * Real.sqrt (1 - τ m ^ 2) := by
    rw [hnsq, Real.sqrt_mul (algNormSq_pos hα (2 * m)).le]
  have hinv : (((Real.sqrt (algNormSq α (2 * (m + 1))))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (algNormSq α (2 * m)))⁻¹ : ℝ) : ℂ) := by
    rw [hsqrt, mul_inv, Complex.ofReal_mul, mul_comm]
  constructor
  · dsimp [normAlgPhi, normAlgPhiStar]
    change (((Real.sqrt (algNormSq α (2 * (m + 1))))⁻¹ : ℝ) : ℂ) *
      (algPhi α (2 * (m + 1))).eval (z : ℂ) = _
    rw [hinv, h2]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  · dsimp [normAlgPhi, normAlgPhiStar]
    change (((Real.sqrt (algNormSq α (2 * (m + 1))))⁻¹ : ℝ) : ℂ) *
      (algPhiStar α (2 * (m + 1))).eval (z : ℂ) = _
    rw [hinv, h2s]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring

private lemma lyapunov_form_invariant_alg (z : Circle) (t : ℝ) (U V : ℂ) :
    let A : ℂ := (z : ℂ) * U - (t : ℂ) * V
    let B : ℂ := starRingEnd ℂ (z : ℂ) * V - (t : ℂ) * U
    (z : ℂ).im * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 2 * t * (Complex.I * starRingEnd ℂ A * B).re =
      (1 - t ^ 2) *
        ((z : ℂ).im * (‖U‖ ^ 2 + ‖V‖ ^ 2) + 2 * t * (Complex.I * starRingEnd ℂ U * V).re) := by
  intro A B
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := z.norm_coe
    have h2 := hnorm (z : ℂ)
    rw [h1, one_pow] at h2
    exact h2.symm
  rw [hnorm A, hnorm B, hnorm U, hnorm V]
  dsimp [A, B]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, sub_zero, add_zero, mul_neg, neg_mul, neg_neg]
  linear_combination
    ((z : ℂ).im * (U.re ^ 2 + U.im ^ 2 + V.re ^ 2 + V.im ^ 2) -
      2 * t * (U.re * V.im - U.im * V.re)) * hz

private lemma lyapunovE_one_step_invariant {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) (z : Circle) :
    (z : ℂ).im * (‖normAlgPhi τ (m + 1) z‖ ^ 2 + ‖normAlgPhiStar τ (m + 1) z‖ ^ 2) +
      2 * τ m *
        (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z) *
          normAlgPhiStar τ (m + 1) z).re =
      lyapunovE τ m z := by
  have h1t : 0 < 1 - τ m ^ 2 := by
    have hlt := hτ m; nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  obtain ⟨hu_rec, hv_rec⟩ := normAlgPhi_succ hτ m z
  let U : ℂ := (z : ℂ) * normAlgPhi τ m z
  let V : ℂ := normAlgPhiStar τ m z
  let A : ℂ := (z : ℂ) * U - (τ m : ℂ) * V
  let B : ℂ := starRingEnd ℂ (z : ℂ) * V - (τ m : ℂ) * U
  let r : ℝ := Real.sqrt (1 - τ m ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1t
  have hz_one : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hU' : (z : ℂ) * normAlgPhi τ (m + 1) z = (z : ℂ) * ((r⁻¹ : ℝ) : ℂ) * A := by
    rw [hu_rec]; dsimp [A, U, V, r]; ring
  have hV' : normAlgPhiStar τ (m + 1) z = (z : ℂ) * ((r⁻¹ : ℝ) : ℂ) * B := by
    rw [hv_rec]; dsimp [B, U, V, r]
    calc
      (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
          (normAlgPhiStar τ m z - (τ m : ℂ) * (z : ℂ) ^ 2 * normAlgPhi τ m z)
        = (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
            (((z : ℂ) * starRingEnd ℂ (z : ℂ)) * normAlgPhiStar τ m z -
              (τ m : ℂ) * (z : ℂ) ^ 2 * normAlgPhi τ m z) := by rw [hz_one, one_mul]
      _ = (z : ℂ) * (((Real.sqrt (1 - τ m ^ 2))⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ (z : ℂ) * normAlgPhiStar τ m z -
              (τ m : ℂ) * ((z : ℂ) * normAlgPhi τ m z)) := by ring
  have hnorm_u' : ‖normAlgPhi τ (m + 1) z‖ ^ 2 = (1 - τ m ^ 2)⁻¹ * ‖A‖ ^ 2 := by
    have h1 : ‖(z : ℂ) * normAlgPhi τ (m + 1) z‖ = ‖normAlgPhi τ (m + 1) z‖ := by
      rw [norm_mul, z.norm_coe, one_mul]
    rw [← h1, hU', norm_mul, norm_mul, z.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), mul_pow, inv_pow, Real.sq_sqrt h1t.le]
  have hnorm_v' : ‖normAlgPhiStar τ (m + 1) z‖ ^ 2 = (1 - τ m ^ 2)⁻¹ * ‖B‖ ^ 2 := by
    rw [hV', norm_mul, norm_mul, z.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), mul_pow, inv_pow, Real.sq_sqrt h1t.le]
  have hcross' :
      (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z) *
          normAlgPhiStar τ (m + 1) z).re =
        (1 - τ m ^ 2)⁻¹ * (Complex.I * starRingEnd ℂ A * B).re := by
    have hprod :
        Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z) *
            normAlgPhiStar τ (m + 1) z =
          (((1 - τ m ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ A * B) := by
      have hconj_U' : starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z) =
          starRingEnd ℂ (z : ℂ) * ((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ A := by
        rw [← map_mul, hU', map_mul, map_mul, Complex.conj_ofReal]
      have hrr : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (((1 - τ m ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt h1t.le]
      calc
        Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z) *
            normAlgPhiStar τ (m + 1) z
          = Complex.I * (starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ (m + 1) z)) *
              normAlgPhiStar τ (m + 1) z := by ring
        _ = Complex.I * (starRingEnd ℂ (z : ℂ) * ((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ A) *
              ((z : ℂ) * ((r⁻¹ : ℝ) : ℂ) * B) := by rw [hconj_U', hV']
        _ = ((z : ℂ) * starRingEnd ℂ (z : ℂ)) * (((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) *
              (Complex.I * starRingEnd ℂ A * B) := by ring
        _ = (((1 - τ m ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ A * B) := by
              rw [hz_one, one_mul, hrr]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm_U : ‖U‖ = ‖normAlgPhi τ m z‖ := by
    dsimp [U]; rw [norm_mul, z.norm_coe, one_mul]
  have hcross_U :
      Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
          normAlgPhiStar τ m z =
        Complex.I * starRingEnd ℂ U * V := by
    dsimp [U, V]; rw [map_mul]; ring
  rw [hnorm_u', hnorm_v', hcross', lyapunovE_def, ← hnorm_U, hcross_U]
  have hinv := lyapunov_form_invariant_alg z (τ m) U V
  dsimp only at hinv
  have hfac :
      (z : ℂ).im * ((1 - τ m ^ 2)⁻¹ * ‖A‖ ^ 2 + (1 - τ m ^ 2)⁻¹ * ‖B‖ ^ 2) +
          2 * τ m * ((1 - τ m ^ 2)⁻¹ * (Complex.I * starRingEnd ℂ A * B).re) =
        (1 - τ m ^ 2)⁻¹ *
          ((z : ℂ).im * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 2 * τ m * (Complex.I * starRingEnd ℂ A * B).re) := by
    ring
  rw [hfac, hinv, inv_mul_cancel_left₀ h1t.ne']

private lemma abs_two_mul_cross_re_le (τ : ℕ → ℝ) (m : ℕ) (z : Circle) :
    |2 * (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
        normAlgPhiStar τ m z).re| ≤
      ‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2 := by
  have h1 :
      |(Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
          normAlgPhiStar τ m z).re| ≤
        ‖normAlgPhi τ m z‖ * ‖normAlgPhiStar τ m z‖ := by
    calc
      |(Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z).re|
        ≤ ‖Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.I‖ * ‖starRingEnd ℂ (z : ℂ)‖ * ‖starRingEnd ℂ (normAlgPhi τ m z)‖ *
            ‖normAlgPhiStar τ m z‖ := by rw [norm_mul, norm_mul, norm_mul]
      _ = ‖normAlgPhi τ m z‖ * ‖normAlgPhiStar τ m z‖ := by
            rw [Complex.norm_I, RCLike.norm_conj, z.norm_coe, RCLike.norm_conj, one_mul, one_mul]
  rw [abs_mul, abs_of_pos two_pos]
  nlinarith [sq_nonneg (‖normAlgPhi τ m z‖ - ‖normAlgPhiStar τ m z‖)]

/-- Uniform upper bound on the even Bernstein–Szegő densities `bernsteinSzegoDensity α (2 * m)`
on `{z : Circle | |τInf| + δ ≤ |(z : ℂ).im|}` for any monotone real sequence `τ_m ↗ τInf ∈ (-1, 0)`
with `|τ_m| < 1`. -/
theorem exists_uniform_bound_bernsteinSzegoDensity_twoPeriodic {τ : ℕ → ℝ}
    (hτ : ∀ j, |τ j| < 1) (hτ_mono : ∀ j, τ j ≤ τ (j + 1)) {τInf : ℝ}
    (hτInf : -1 < τInf ∧ τInf < 0) (hτ_lim : Tendsto τ atTop (𝓝 τInf)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (m₁ : ℕ), 0 < C ∧
      ∀ m ≥ m₁, ∀ z : Circle, |τInf| + δ ≤ |(z : ℂ).im| →
        bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * m) (z : ℂ) ≤ C := by
  have hmono : Monotone τ := monotone_nat_of_le_succ hτ_mono
  have hτ_le_inf : ∀ m, τ m ≤ τInf := fun m ↦
    ge_of_tendsto hτ_lim (eventually_atTop.mpr ⟨m, fun k hk ↦ hmono hk⟩)
  have habs_lim : Tendsto (fun m ↦ |τ m|) atTop (𝓝 |τInf|) :=
    (continuous_abs.tendsto τInf).comp hτ_lim
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp habs_lim).2 (|τInf| + δ / 2) (by linarith))
  have hE_bounds : ∀ m ≥ m₁, ∀ z : Circle, |τInf| + δ ≤ (z : ℂ).im →
      (δ / 2) * (‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2) ≤ lyapunovE τ m z ∧
      lyapunovE τ m z ≤ 2 * (‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2) := by
    intro m hm z hz
    have hcross := abs_two_mul_cross_re_le τ m z
    have hterm :
        |2 * τ m * (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z).re| ≤
          |τ m| * (‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2) := by
      rw [show 2 * τ m * (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z).re =
          τ m * (2 * (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m z) *
            normAlgPhiStar τ m z).re) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left hcross (abs_nonneg _)
    have hsum_nn : 0 ≤ ‖normAlgPhi τ m z‖ ^ 2 + ‖normAlgPhiStar τ m z‖ ^ 2 := by positivity
    have hzm : |τ m| < |τInf| + δ / 2 := hm₁ m hm
    have hzim_le : (z : ℂ).im ≤ 1 := by
      have h1 : |(z : ℂ).im| ≤ 1 := by simpa [z.norm_coe] using Complex.abs_im_le_norm (z : ℂ)
      exact (abs_le.mp h1).2
    have hτm_lt : |τ m| < 1 := hτ m
    rw [lyapunovE_def]
    constructor
    · have h1 := (abs_le.mp hterm).1
      nlinarith
    · have h2 := (abs_le.mp hterm).2
      nlinarith
  have hstep : ∀ m ≥ m₁, ∀ z : Circle, |τInf| + δ ≤ (z : ℂ).im →
      lyapunovE τ m z ≤ Real.exp ((τ (m + 1) - τ m) / (δ / 2)) * lyapunovE τ (m + 1) z := by
    intro m hm z hz
    have hinv := lyapunovE_one_step_invariant hτ m z
    have hdiff :
        lyapunovE τ (m + 1) z - lyapunovE τ m z =
          (τ (m + 1) - τ m) *
            (2 * (Complex.I * starRingEnd ℂ (z : ℂ) *
              starRingEnd ℂ (normAlgPhi τ (m + 1) z) * normAlgPhiStar τ (m + 1) z).re) := by
      rw [← hinv, lyapunovE_def]; ring
    have hdτ : 0 ≤ τ (m + 1) - τ m := sub_nonneg.mpr (hτ_mono m)
    have hcross := (abs_le.mp (abs_two_mul_cross_re_le τ (m + 1) z)).1
    have hlow := (hE_bounds (m + 1) (by omega) z hz).1
    have hE_nn : 0 ≤ lyapunovE τ (m + 1) z := le_trans (by positivity) hlow
    have hsum_le :
        ‖normAlgPhi τ (m + 1) z‖ ^ 2 + ‖normAlgPhiStar τ (m + 1) z‖ ^ 2 ≤
          lyapunovE τ (m + 1) z / (δ / 2) :=
      (le_div_iff₀ (by positivity : 0 < δ / 2)).mpr (by linarith)
    have hdiff_ge :
        -((τ (m + 1) - τ m) / (δ / 2)) * lyapunovE τ (m + 1) z ≤
          lyapunovE τ (m + 1) z - lyapunovE τ m z := by
      have h1 :
          -(τ (m + 1) - τ m) *
              (‖normAlgPhi τ (m + 1) z‖ ^ 2 + ‖normAlgPhiStar τ (m + 1) z‖ ^ 2) ≤
            lyapunovE τ (m + 1) z - lyapunovE τ m z := by
        rw [hdiff]; nlinarith
      have h2 :
          (τ (m + 1) - τ m) *
              (‖normAlgPhi τ (m + 1) z‖ ^ 2 + ‖normAlgPhiStar τ (m + 1) z‖ ^ 2) ≤
            ((τ (m + 1) - τ m) / (δ / 2)) * lyapunovE τ (m + 1) z := by
        calc
          (τ (m + 1) - τ m) *
              (‖normAlgPhi τ (m + 1) z‖ ^ 2 + ‖normAlgPhiStar τ (m + 1) z‖ ^ 2)
            ≤ (τ (m + 1) - τ m) * (lyapunovE τ (m + 1) z / (δ / 2)) :=
              mul_le_mul_of_nonneg_left hsum_le hdτ
          _ = ((τ (m + 1) - τ m) / (δ / 2)) * lyapunovE τ (m + 1) z := by ring
      linarith
    have hlin :
        lyapunovE τ m z ≤ (1 + (τ (m + 1) - τ m) / (δ / 2)) * lyapunovE τ (m + 1) z := by
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_right
      (by simpa [add_comm] using Real.add_one_le_exp ((τ (m + 1) - τ m) / (δ / 2))) hE_nn)
  have htele : ∀ k : ℕ, ∀ z : Circle, |τInf| + δ ≤ (z : ℂ).im →
      lyapunovE τ m₁ z ≤ Real.exp ((τ (m₁ + k) - τ m₁) / (δ / 2)) * lyapunovE τ (m₁ + k) z := by
    intro k z hz
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (m₁ + k) (Nat.le_add_right m₁ k) z hz
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((τ (m₁ + k) - τ m₁) / (δ / 2))).le
      rw [← mul_assoc, ← Real.exp_add] at h2
      have hexp :
          (τ (m₁ + k) - τ m₁) / (δ / 2) + (τ (m₁ + k + 1) - τ (m₁ + k)) / (δ / 2) =
            (τ (m₁ + (k + 1)) - τ m₁) / (δ / 2) := by
        rw [Nat.add_assoc]; ring
      rw [hexp] at h2
      exact ih.trans h2
  let K : Set Circle := {z : Circle | |τInf| + δ ≤ (z : ℂ).im}
  have hK_closed : IsClosed K :=
    isClosed_le (f := fun _ : Circle ↦ |τInf| + δ) (g := fun z : Circle ↦ (z : ℂ).im)
      continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hK_compact : IsCompact K := hK_closed.isCompact
  by_cases hK_ne : K.Nonempty
  · have hE_cont : Continuous (lyapunovE τ m₁) := by
      have hu_cont : Continuous (normAlgPhi τ m₁) :=
        continuous_const.mul ((algPhi _ _).continuous.comp continuous_subtype_val)
      have hv_cont : Continuous (normAlgPhiStar τ m₁) :=
        continuous_const.mul ((algPhiStar _ _).continuous.comp continuous_subtype_val)
      have hfun : lyapunovE τ m₁ = fun z : Circle ↦
          (z : ℂ).im * (‖normAlgPhi τ m₁ z‖ ^ 2 + ‖normAlgPhiStar τ m₁ z‖ ^ 2) +
            2 * τ m₁ *
              (Complex.I * starRingEnd ℂ (z : ℂ) * starRingEnd ℂ (normAlgPhi τ m₁ z) *
                normAlgPhiStar τ m₁ z).re := by
        ext z; exact lyapunovE_def τ m₁ z
      rw [hfun]
      refine ((Complex.continuous_im.comp continuous_subtype_val).mul
        ((hu_cont.norm.pow 2).add (hv_cont.norm.pow 2))).add (continuous_const.mul ?_)
      exact Complex.continuous_re.comp
        (((continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)).mul
          (Complex.continuous_conj.comp hu_cont)).mul hv_cont)
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne hE_cont.continuousOn
    set c₀ : ℝ := lyapunovE τ m₁ z₀
    have hc₀_pos : 0 < c₀ := by
      have hlow := (hE_bounds m₁ le_rfl z₀ hz₀_mem).1
      have hv_pos : 0 < ‖normAlgPhiStar τ m₁ z₀‖ ^ 2 := by
        rw [norm_sq_normAlgPhiStar_eq_inv_density hτ m₁ z₀]
        exact inv_pos.mpr (bernsteinSzegoDensity_pos (norm_twoPeriodicVerblunsky_lt_one hτ) _ z₀)
      have hu_nn : 0 ≤ ‖normAlgPhi τ m₁ z₀‖ ^ 2 := sq_nonneg _
      nlinarith
    let C : ℝ := 4 * Real.exp ((τInf - τ m₁) / (δ / 2)) / c₀
    have hC_pos : 0 < C := by positivity
    refine ⟨C, m₁, hC_pos, fun m hm z hz_abs ↦ ?_⟩
    have hupper : ∀ w : Circle, |τInf| + δ ≤ (w : ℂ).im →
        bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * m) (w : ℂ) ≤ C := by
      intro w hw
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hlow_w : c₀ ≤ lyapunovE τ m₁ w := hz₀_min hw
      have htele_w := htele k w hw
      have hup_w := (hE_bounds (m₁ + k) hm w hw).2
      have hE_nn : 0 ≤ lyapunovE τ (m₁ + k) w := le_trans (by positivity)
        (hE_bounds (m₁ + k) hm w hw).1
      have hexp_le : Real.exp ((τ (m₁ + k) - τ m₁) / (δ / 2)) ≤
          Real.exp ((τInf - τ m₁) / (δ / 2)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hτ_le_inf (m₁ + k)])
          (by positivity))
      have hnorm_eq : ‖normAlgPhi τ (m₁ + k) w‖ = ‖normAlgPhiStar τ (m₁ + k) w‖ :=
        norm_normAlgPhi_eq_star τ (m₁ + k) w
      have hchain : c₀ ≤ 4 * Real.exp ((τInf - τ m₁) / (δ / 2)) *
          ‖normAlgPhiStar τ (m₁ + k) w‖ ^ 2 := by
        calc
          c₀ ≤ lyapunovE τ m₁ w := hlow_w
          _ ≤ Real.exp ((τ (m₁ + k) - τ m₁) / (δ / 2)) * lyapunovE τ (m₁ + k) w := htele_w
          _ ≤ Real.exp ((τInf - τ m₁) / (δ / 2)) * lyapunovE τ (m₁ + k) w :=
              mul_le_mul_of_nonneg_right hexp_le hE_nn
          _ ≤ Real.exp ((τInf - τ m₁) / (δ / 2)) *
                (2 * (‖normAlgPhi τ (m₁ + k) w‖ ^ 2 + ‖normAlgPhiStar τ (m₁ + k) w‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hup_w (Real.exp_pos _).le
          _ = 4 * Real.exp ((τInf - τ m₁) / (δ / 2)) * ‖normAlgPhiStar τ (m₁ + k) w‖ ^ 2 := by
              rw [hnorm_eq]; ring
      have hd_pos : 0 < bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * (m₁ + k)) (w : ℂ) :=
        bernsteinSzegoDensity_pos (norm_twoPeriodicVerblunsky_lt_one hτ) _ w
      rw [norm_sq_normAlgPhiStar_eq_inv_density hτ (m₁ + k) w] at hchain
      have hmul : c₀ * bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * (m₁ + k)) (w : ℂ) ≤
          4 * Real.exp ((τInf - τ m₁) / (δ / 2)) := by
        have h1 := mul_le_mul_of_nonneg_right hchain hd_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at h1
      exact (le_div_iff₀ hc₀_pos).mpr (by linarith)
    rcases le_total 0 (z : ℂ).im with him_nn | him_np
    · rw [abs_of_nonneg him_nn] at hz_abs
      exact hupper z hz_abs
    · rw [abs_of_nonpos him_np] at hz_abs
      have hinv_im : |τInf| + δ ≤ ((z⁻¹ : Circle) : ℂ).im := by
        rw [Circle.coe_inv_eq_conj, Complex.conj_im]; exact hz_abs
      have hd_eq : bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * m) (z : ℂ) =
          bernsteinSzegoDensity (twoPeriodicVerblunsky τ) (2 * m) ((z⁻¹ : Circle) : ℂ) := by
        rw [bernsteinSzegoDensity_def, bernsteinSzegoDensity_def, norm_eval_algPhiStar_inv]
      rw [hd_eq]
      exact hupper z⁻¹ hinv_im
  · refine ⟨1, m₁, zero_lt_one, fun m _ z hz_abs ↦ ?_⟩
    exfalso
    rcases le_total 0 (z : ℂ).im with him_nn | him_np
    · rw [abs_of_nonneg him_nn] at hz_abs
      exact hK_ne ⟨z, hz_abs⟩
    · rw [abs_of_nonpos him_np] at hz_abs
      refine hK_ne ⟨z⁻¹, ?_⟩
      change |τInf| + δ ≤ ((z⁻¹ : Circle) : ℂ).im
      rw [Circle.coe_inv_eq_conj, Complex.conj_im]
      exact hz_abs

/-! ### Part 3: Pure Absolute Continuity `γ_y ≪ volume` and `γ₀ ≪ volume` -/

private lemma integral_circle_comp_cos_le_volume {y ε : ℝ} (hy0 : 0 < y) (hy2 : y < 2)
    (hε0 : 0 < ε) (hεy : ε < y) {f : ℝ → ℝ} (hf : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, y - ε < |x| → f x = 0) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.cos θ) ≤
      (2 * Real.pi * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ * ∫ x : ℝ, f x ∂volume := by
  have hrad_pos : 0 < 1 - (y / 2) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (y / 2) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hf_cos_cont : Continuous (fun θ : ℝ ↦ f (2 * Real.cos θ)) :=
    hf.comp (continuous_const.mul Real.continuous_cos)
  -- Fold `[0, 2π]` to `2 * ∫_{0}^{π}` via `cos (2π - θ) = cos θ`.
  have hfold :
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.cos θ) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cos_cont.intervalIntegrable 0 Real.pi)
      (hf_cos_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have hsecond :
        ∫ θ in Real.pi..2 * Real.pi, f (2 * Real.cos θ) =
          ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ f (2 * Real.cos θ)) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      have h2pi : 2 * Real.pi - Real.pi = Real.pi := by ring
      rw [sub_zero, h2pi] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.cos_two_pi_sub]
    rw [hsecond]; ring
  -- Pointwise bound on `[0, π]`: `f (2 cos θ) ≤ (2 √(1 - (y/2)²))⁻¹ * (f (2 cos θ) * (2 sin θ))`.
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      f (2 * Real.cos θ) ≤
        (2 * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ * (f (2 * Real.cos θ) * (2 * Real.sin θ)) := by
    intro θ hθ
    by_cases hcos : y - ε < |2 * Real.cos θ|
    · rw [hf_supp (2 * Real.cos θ) hcos, zero_mul, mul_zero]
    · push Not at hcos
      have hcos_le : |Real.cos θ| ≤ y / 2 := by
        rw [abs_mul, abs_of_pos two_pos] at hcos; linarith
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have hsin_sq : 1 - (y / 2) ^ 2 ≤ Real.sin θ ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 : Real.cos θ ^ 2 ≤ (y / 2) ^ 2 := by
          rw [← sq_abs (Real.cos θ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
        linarith
      have hsin_ge : Real.sqrt (1 - (y / 2) ^ 2) ≤ Real.sin θ := by
        rw [← Real.sqrt_sq hsin_nn]
        exact Real.sqrt_le_sqrt hsin_sq
      have hratio : 1 ≤ (2 * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ * (2 * Real.sin θ) := by
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hratio (hf_nn (2 * Real.cos θ))
      linarith
  have hmono :
      ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) ≤
        (2 * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hf_cos_cont.intervalIntegrable 0 Real.pi)
      ((continuous_const.mul (hf_cos_cont.mul
        (continuous_const.mul Real.continuous_sin))).intervalIntegrable 0 Real.pi)
      hpt
  -- Substitution `u(θ) = 2 * cos θ`, `u'(θ) = -2 * sin θ` on `[0, π]`.
  have hsub :
      ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ) =
        ∫ x in (-2 : ℝ)..2, f x := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t) (-2 * Real.sin θ) θ := fun θ _ ↦ by
      have h := (Real.hasDerivAt_cos θ).const_mul (2 : ℝ)
      convert h using 1; ring
    have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv
      (continuous_const.mul Real.continuous_sin).continuousOn hf
    simp only [Function.comp_apply, Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one] at hcomp
    rw [intervalIntegral.integral_symm (-2 : ℝ) 2] at hcomp
    have hneg :
        ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (-2 * Real.sin θ) =
          -(∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ by ring
    linarith
  -- Extend `∫_{-2}^{2} f = ∫_{ℝ} f` since `f` vanishes outside `[-(y - ε), y - ε] ⊆ (-2, 2]`.
  have hfull : ∫ x in (-2 : ℝ)..2, f x = ∫ x : ℝ, f x ∂volume := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    apply hf_supp
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  calc
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.cos θ)
      = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) := by
          rw [hfold]; field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi⁻¹ *
          ((2 * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ *
            ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ)) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)
    _ = (2 * Real.pi * Real.sqrt (1 - (y / 2) ^ 2))⁻¹ * ∫ x : ℝ, f x ∂volume := by
        rw [hsub, hfull]; field_simp [Real.pi_ne_zero, hsqrt_pos.ne']

private lemma integral_szegoMap_le_const_mul_volume {y ε : ℝ} (hy0 : 0 < y) (hy2 : y < 2)
    (hε0 : 0 < ε) (hεy : ε < y) {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    (hτ_mono : ∀ j, τ j ≤ τ (j + 1)) (hτ_lim : Tendsto τ atTop (𝓝 (tauInfty y)))
    {μ : Measure Circle} {l : Filter ℕ} (hl_neBot : l.NeBot)
    (hl_le : l ≤ atTop)
    (hweak : ∀ g : BoundedContinuousFunction Circle ℝ,
      Tendsto (fun m ↦ ∫ z, g z ∂bernsteinSzegoMeasure (twoPeriodicVerblunsky τ) (2 * m)) l
        (𝓝 (∫ z, g z ∂μ))) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (f : ℝ → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x, y - ε < |x| → f x = 0) →
        ∫ x : ℝ, f x ∂szegoMap μ ≤ M * ∫ x : ℝ, f x ∂volume := by
  obtain ⟨hτInf, hτInf_sq⟩ := tauInfty_bounds_and_sq hy0 hy2
  have hrad_pos : 0 < 1 - (y / 2) ^ 2 := by nlinarith
  have hrad_lt : 1 - (y / 2) ^ 2 < 1 - ((y - ε) / 2) ^ 2 := by nlinarith
  let δ : ℝ := Real.sqrt (1 - ((y - ε) / 2) ^ 2) - Real.sqrt (1 - (y / 2) ^ 2)
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt)
  have hτInf_abs : |tauInfty y| = Real.sqrt (1 - (y / 2) ^ 2) := by
    rw [tauInfty_def, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨C, m₁, hC_pos, hC_bound⟩ :=
    exists_uniform_bound_bernsteinSzegoDensity_twoPeriodic hτ hτ_mono hτInf hτ_lim hδ_pos
  have hsqrt_pos : 0 < Real.sqrt (1 - (y / 2) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  refine ⟨C * (2 * Real.pi * Real.sqrt (1 - (y / 2) ^ 2))⁻¹, by positivity,
    fun f hf hf_nn hf_supp ↦ ?_⟩
  let g : BoundedContinuousFunction Circle ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z : Circle ↦ f (szegoProj z),
      hf.comp continuous_szegoProj⟩
  have hstep_m : ∀ m ≥ m₁,
      ∫ z : Circle, g z ∂bernsteinSzegoMeasure (twoPeriodicVerblunsky τ) (2 * m) ≤
        C * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.cos θ)) := by
    intro m hm
    let α := twoPeriodicVerblunsky τ
    have hα : ∀ k, |α k| < 1 := norm_twoPeriodicVerblunsky_lt_one hτ
    have hdens_cont :
        Continuous (fun θ : ℝ ↦ bernsteinSzegoDensity α (2 * m) (circleMap 0 1 θ)) := by
      have heq : (fun θ : ℝ ↦ bernsteinSzegoDensity α (2 * m) (circleMap 0 1 θ)) =
          (fun z : Circle ↦ bernsteinSzegoDensity α (2 * m) (z : ℂ)) ∘ Circle.exp := by
        ext θ; simp [Function.comp_apply, Circle.coe_exp, circleMap]
      rw [heq]
      exact (continuous_bernsteinSzegoDensity_circle hα (2 * m)).comp Circle.exp.continuous
    have hg_eq : (fun z : Circle ↦ g z) = fun z : Circle ↦ f (2 * (z : ℂ).re) := by
      ext z; simp [g, szegoProj_def]
    rw [hg_eq, bernsteinSzegoMeasure_def,
      TauCeti.integral_circleDensityMeasure hdens_cont.aestronglyMeasurable
        (fun z hz ↦ (bernsteinSzegoDensity_pos hα (2 * m) ⟨z, hz⟩).le) (fun ζ ↦ f (2 * ζ.re)),
      Real.circleAverage_def, smul_eq_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    rw [← intervalIntegral.integral_const_mul]
    have hcos_eq : ∀ θ : ℝ, 2 * (circleMap 0 1 θ).re = 2 * Real.cos θ := fun θ ↦ by
      simp [circleMap]
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((hdens_cont.mul (hf.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_circleMap 0 1))))).intervalIntegrable 0
        (2 * Real.pi))
      ((continuous_const.mul (hf.comp (continuous_const.mul
        Real.continuous_cos))).intervalIntegrable 0 (2 * Real.pi))
      fun θ _ ↦ ?_
    simp only [smul_eq_mul, hcos_eq]
    by_cases hgt : y - ε < |2 * Real.cos θ|
    · rw [hf_supp (2 * Real.cos θ) hgt, mul_zero, mul_zero]
    · push Not at hgt
      have hre_le : |(Circle.exp θ : ℂ).re| ≤ (y - ε) / 2 := by
        have hre : (Circle.exp θ : ℂ).re = Real.cos θ := by
          simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hre]
        rw [abs_mul, abs_of_pos two_pos] at hgt; linarith
      have him_sq : 1 - ((y - ε) / 2) ^ 2 ≤ (Circle.exp θ : ℂ).im ^ 2 := by
        have h1 : (Circle.exp θ : ℂ).re ^ 2 + (Circle.exp θ : ℂ).im ^ 2 = 1 := by
          have hn := (Circle.exp θ).norm_coe
          have hnsq := Complex.normSq_eq_norm_sq (Circle.exp θ : ℂ)
          rw [hn, one_pow, Complex.normSq_apply] at hnsq
          linarith
        have h2 : (Circle.exp θ : ℂ).re ^ 2 ≤ ((y - ε) / 2) ^ 2 := by
          rw [← sq_abs (Circle.exp θ : ℂ).re]
          exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
        linarith
      have him_ge : |tauInfty y| + δ ≤ |(Circle.exp θ : ℂ).im| := by
        rw [hτInf_abs]; dsimp [δ]; rw [add_sub_cancel, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt him_sq
      have hcm : circleMap 0 1 θ = (Circle.exp θ : ℂ) := by
        simp [circleMap, Circle.coe_exp]
      rw [hcm]
      exact mul_le_mul_of_nonneg_right (hC_bound m hm (Circle.exp θ) him_ge) (hf_nn _)
  have hlim_le :
      ∫ z : Circle, g z ∂μ ≤
        C * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (2 * Real.cos θ)) := by
    have : l.NeBot := hl_neBot
    exact le_of_tendsto (hweak g) (hl_le (eventually_atTop.mpr ⟨m₁, hstep_m⟩))
  have hsz : ∫ x : ℝ, f x ∂szegoMap μ = ∫ z : Circle, g z ∂μ :=
    integral_szegoMap μ hf.aestronglyMeasurable
  rw [hsz, mul_assoc]
  exact hlim_le.trans (mul_le_mul_of_nonneg_left
    (integral_circle_comp_cos_le_volume hy0 hy2 hε0 hεy hf hf_nn hf_supp) hC_pos.le)

/-- Pure absolute continuity of the Szegő-mapped measure `szegoMap μ` with respect to Lebesgue
measure `volume`, given weak convergence of even Bernstein–Szegő approximants for a monotone
sequence `τ_m ↗ tauInfty y` and vanishing mass outside `(-y, y)`. -/
theorem szegoMap_absolutelyContinuous_volume {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2)
    {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (hτ_mono : ∀ j, τ j ≤ τ (j + 1))
    (hτ_lim : Tendsto τ atTop (𝓝 (tauInfty y)))
    {μ : Measure Circle} [IsProbabilityMeasure μ] {l : Filter ℕ} (hl_neBot : l.NeBot)
    (hl_le : l ≤ atTop)
    (hweak : ∀ g : BoundedContinuousFunction Circle ℝ,
      Tendsto (fun m ↦ ∫ z, g z ∂bernsteinSzegoMeasure (twoPeriodicVerblunsky τ) (2 * m)) l
        (𝓝 (∫ z, g z ∂μ)))
    (hcompl : szegoMap μ (Set.Icc (-y) y)ᶜ = 0)
    (hpos_pt : szegoMap μ {y} = 0) (hneg_pt : szegoMap μ {-y} = 0) :
    szegoMap μ ≪ volume := by
  let γ := szegoMap μ
  have hIoo_sub : ∀ ε : ℝ, 0 < ε → ε < y →
      ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioo (-(y - ε)) (y - ε) → volume E = 0 → γ E = 0 := by
    intro ε hε0 hεy
    obtain ⟨M, hM_pos, hM⟩ :=
      integral_szegoMap_le_const_mul_volume hy0 hy2 hε0 hεy hτ hτ_mono hτ_lim hl_neBot hl_le hweak
    have hcompact : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo (-(y - ε)) (y - ε) →
        volume K = 0 → γ K = 0 := by
      intro K hK hKI hvolK
      have hreal_le : ∀ η : ℝ, 0 < η → (γ K).toReal ≤ M * η := by
        intro η hη
        obtain ⟨V, hKV, hV_open, hV_lt⟩ :=
          Set.exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ)) K (ENNReal.ofReal η)
            (by rw [hvolK]; exact ENNReal.ofReal_pos.mpr hη)
        let U : Set ℝ := V ∩ Set.Ioo (-(y - ε)) (y - ε)
        have hKU : K ⊆ U := Set.subset_inter hKV hKI
        have hU_open : IsOpen U := hV_open.inter isOpen_Ioo
        have hU_lt : volume U < ENNReal.ofReal η :=
          lt_of_le_of_lt (measure_mono Set.inter_subset_left) hV_lt
        have hU_ne_top : volume U ≠ ⊤ := (lt_of_lt_of_le hU_lt le_top).ne
        have hU_real : (volume U).toReal ≤ η := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_lt.le
          rwa [ENNReal.toReal_ofReal hη.le] at h1
        have hdisj : Disjoint Uᶜ K := Set.disjoint_compl_left_iff_subset.mpr hKU
        obtain ⟨f, hf0, hf1, hf01⟩ :=
          exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl hK.isClosed hdisj
        have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (hf01 x).1
        have hf_le1 : ∀ x, f x ≤ 1 := fun x ↦ (hf01 x).2
        have hf_supp : ∀ x, y - ε < |x| → f x = 0 := fun x hx ↦ by
          apply hf0
          intro hxU
          have hxI := hxU.2
          rw [Set.mem_Ioo] at hxI
          have habs : |x| < y - ε := abs_lt.mpr hxI
          linarith
        have hf_int_γ : Integrable (fun x : ℝ ↦ f x) γ := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) f.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
          exact hf_le1 x
        have hK_le : (γ K).toReal ≤ ∫ x : ℝ, f x ∂γ := by
          have hintK : Integrable (K.indicator fun _ : ℝ ↦ (1 : ℝ)) γ :=
            (integrable_indicator_iff hK.isClosed.measurableSet).mpr
              (integrableOn_const (hs := measure_ne_top γ K))
          have hle := integral_mono hintK hf_int_γ fun x ↦ by
            by_cases hx : x ∈ K
            · rw [Set.indicator_of_mem hx, hf1 hx]; rfl
            · rw [Set.indicator_of_notMem hx]; exact hf_nn x
          simpa [integral_indicator_const _ hK.isClosed.measurableSet, Measure.real] using hle
        have hintU : Integrable (U.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
          (integrable_indicator_iff hU_open.measurableSet).mpr
            (integrableOn_const (hs := hU_ne_top))
        have hf_int_vol : Integrable (fun x : ℝ ↦ f x) volume := by
          refine Integrable.mono' hintU f.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
          by_cases hx : x ∈ U
          · rw [Set.indicator_of_mem hx]; exact hf_le1 x
          · rw [Set.indicator_of_notMem hx, hf0 hx]; rfl
        have hvol_le : ∫ x : ℝ, f x ∂volume ≤ (volume U).toReal := by
          have hle := integral_mono hf_int_vol hintU fun x ↦ by
            by_cases hx : x ∈ U
            · rw [Set.indicator_of_mem hx]; exact hf_le1 x
            · rw [Set.indicator_of_notMem hx, hf0 hx]; rfl
          simpa [integral_indicator_const _ hU_open.measurableSet, Measure.real] using hle
        calc
          (γ K).toReal ≤ ∫ x : ℝ, f x ∂γ := hK_le
          _ ≤ M * ∫ x : ℝ, f x ∂volume := hM f f.continuous hf_nn hf_supp
          _ ≤ M * (volume U).toReal := mul_le_mul_of_nonneg_left hvol_le hM_pos.le
          _ ≤ M * η := mul_le_mul_of_nonneg_left hU_real hM_pos.le
      have hreal0 : (γ K).toReal = 0 := by
        by_contra hne
        have hpos : 0 < (γ K).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        have hbad := hreal_le ((γ K).toReal / (2 * M)) (by positivity)
        have hsimp : M * ((γ K).toReal / (2 * M)) = (γ K).toReal / 2 := by
          field_simp [hM_pos.ne']
        linarith
      exact (ENNReal.toReal_eq_zero_iff (γ K)).mp hreal0 |>.resolve_right (measure_ne_top γ K)
    intro E hE hEI hvolE
    have hinner : γ E = ⨆ (K : Set ℝ) (_ : K ⊆ E) (_ : IsCompact K), γ K :=
      hE.measure_eq_iSup_isCompact γ
    rw [hinner]
    refine le_antisymm ?_ zero_le
    refine iSup_le fun K ↦ iSup_le fun hKE ↦ iSup_le fun hK ↦ ?_
    exact (hcompact K hK (hKE.trans hEI) (measure_mono_null hKE hvolE)).le
  refine Measure.AbsolutelyContinuous.mk fun E hE hvolE ↦ ?_
  have hIoo_null : γ (E ∩ Set.Ioo (-y) y) = 0 := by
    have hsub : E ∩ Set.Ioo (-y) y ⊆
        ⋃ k : ℕ, E ∩ Set.Ioo (-(y - y / ((k : ℝ) + 2))) (y - y / ((k : ℝ) + 2)) := by
      intro x ⟨hxE, hx1, hx2⟩
      have hpos_gap : 0 < y - |x| := sub_pos.mpr (abs_lt.mpr ⟨hx1, hx2⟩)
      obtain ⟨k, hk⟩ := exists_nat_gt (y / (y - |x|))
      refine Set.mem_iUnion.mpr ⟨k, hxE, ?_⟩
      have hdiv : y / ((k : ℝ) + 2) < y - |x| := by
        rw [div_lt_iff₀ (by positivity)]
        have hk' := (div_lt_iff₀ hpos_gap).mp hk
        nlinarith
      have habs : |x| < y - y / ((k : ℝ) + 2) := by linarith
      exact abs_lt.mp habs
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    have hε0 : 0 < y / ((k : ℝ) + 2) := by positivity
    have hεy : y / ((k : ℝ) + 2) < y := by
      rw [div_lt_iff₀ (by positivity)]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    exact hIoo_sub (y / ((k : ℝ) + 2)) hε0 hεy _ (hE.inter measurableSet_Ioo)
      Set.inter_subset_right (measure_mono_null Set.inter_subset_left hvolE)
  have hcover : E ⊆ ((E ∩ Set.Ioo (-y) y) ∪ (Set.Icc (-y) y)ᶜ) ∪ ({y} ∪ {-y}) := by
    intro x hxE
    by_cases hIcc : x ∈ Set.Icc (-y) y
    · rcases eq_or_lt_of_le hIcc.1 with rfl | hlt1
      · exact Or.inr (Or.inr rfl)
      · rcases eq_or_lt_of_le hIcc.2 with rfl | hlt2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl ⟨hxE, hlt1, hlt2⟩)
    · exact Or.inl (Or.inr hIcc)
  refine measure_mono_null hcover ?_
  exact measure_union_null (measure_union_null hIoo_null hcompl)
    (measure_union_null hpos_pt hneg_pt)

/-- Positive linear scaling preserves absolute continuity with respect to Lebesgue measure. -/
theorem realScaleMeasure_absolutelyContinuous_volume {γ : Measure ℝ} (hγ : γ ≪ volume)
    {c : ℝ} (hc : c ≠ 0) :
    realScaleMeasure γ c ≪ volume := by
  have hc2 : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
  have hcont : Continuous (fun x : ℝ ↦ (c / 2) * x) := continuous_const.mul continuous_id
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [realScaleMeasure_def, Measure.map_apply hcont.measurable hs]
  refine hγ ?_
  rw [Real.volume_preimage_mul_left hc2 s, hvol, mul_zero]

/-! ### Part 4: Full Existential Measure-Level Theorem 1.1 -/

private lemma theorem_1_1_existential_pos {x₀ : ℝ} (hx₀ : 2 < x₀) {β : ℝ}
    (hβ : 0 < β ∧ β < 1) :
    ∃ (γ₀ : Measure ℝ) (P₀ PPert : ℕ → ℝ[X]),
      IsProbabilityMeasure γ₀ ∧
      γ₀.map Neg.neg = γ₀ ∧
      γ₀ ≪ volume ∧
      γ₀ (Set.Icc (-2 : ℝ) 2)ᶜ = 0 ∧
      (∀ x : ℝ, γ₀ {x} = 0) ∧
      IsMonicOPRL γ₀ P₀ ∧
      IsMonicOPRL (realPointMassMeasure γ₀ β x₀) PPert ∧
      (∀ n, oprlRecB γ₀ P₀ (n + 1) = 0) ∧
      Tendsto (fun n ↦ oprlRecA γ₀ P₀ (n + 1)) atTop (𝓝 1) ∧
      (∃ N, ∀ n ≥ N, oprlRecA γ₀ P₀ (n + 1) < oprlRecA γ₀ P₀ (n + 2)) ∧
      ¬ Summable (fun n ↦ |oprlRecA γ₀ P₀ (n + 1) - 1| ^ 2) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)))
        atTop (𝓝 (-x₀ ^ 2 / 8)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)))
        atTop (𝓝 (-x₀ / 2)) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)| ≤
            M * r ^ n)) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)| ≤
            M * r ^ n)) := by
  have hx₀_abs : 2 < |x₀| := by rwa [abs_of_pos (by linarith)]
  let y : ℝ := scalingParam x₀
  obtain ⟨hy0, hy2⟩ := scalingParam_mem_Ioo hx₀_abs
  have hy_eq : y = 4 / x₀ := by dsimp [y]; rw [scalingParam_def, abs_of_pos (by linarith)]
  have h4y_pos : 0 < 4 / y := div_pos (by norm_num) hy0
  obtain ⟨k₀, -, hτ_all, hτ_eq, hτ_mono, ha_le⟩ := exists_cutoff_modelTau_recA_le_one hy0 hy2
  let τ : ℕ → ℝ := modelTau (tauInfty y) k₀
  let α : ℕ → ℝ := twoPeriodicVerblunsky τ
  have hτ : ∀ j, |τ j| < 1 := fun j ↦ (hτ_all j).1
  have hα_lt : ∀ k, |α k| < 1 := norm_twoPeriodicVerblunsky_lt_one hτ
  obtain ⟨μ, l, hl_neBot, hl_le, hμ_prob, hμ_supp, hμ_conj, hμ_neg_imp, hμ_verb, hweak⟩ :=
    exists_measure_of_real_verblunsky hα_lt
  have : IsProbabilityMeasure μ := hμ_prob
  have hμ_neg : μ.map Neg.neg = μ := hμ_neg_imp (twoPeriodicVerblunsky_even τ)
  have h_even : ∀ j, simonVerblunsky μ (2 * j) = 0 := fun j ↦ by
    rw [hμ_verb (2 * j)]; simp [α]
  have h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ) := fun j ↦ by
    rw [hμ_verb (2 * j + 1)]; simp [α]
  let γ_y : Measure ℝ := szegoMap μ
  let γ₀ : Measure ℝ := realScaleMeasure γ_y (4 / y)
  let μPert : Measure Circle := circlePointMassMeasure μ β 1
  let γPert : Measure ℝ := realScaleMeasure (szegoMap μPert) (4 / y)
  let P₀ : ℕ → ℝ[X] := rescaledMonicPoly (szegoOPRL μ) (4 / y)
  let PPert : ℕ → ℝ[X] := rescaledMonicPoly (szegoOPRL μPert) (4 / y)
  have hγ₀_prob : IsProbabilityMeasure γ₀ := isProbabilityMeasure_realScaleMeasure γ_y (4 / y)
  have : IsProbabilityMeasure γ₀ := hγ₀_prob
  have hγ₀_neg : γ₀.map Neg.neg = γ₀ := by
    dsimp [γ₀, γ_y]
    rw [← realScaleMeasure_map_neg, ← szegoMap_map_neg, hμ_neg]
  have hP₀_oprl : IsMonicOPRL γ₀ P₀ :=
    isMonicOPRL_realScaleMeasure (isMonicOPRL_szegoOPRL hμ_supp hμ_verb) h4y_pos
  have hμPert_prob : IsProbabilityMeasure μPert := by
    refine ⟨?_⟩
    dsimp [μPert]
    rw [circlePointMassMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, mul_one,
      ← ENNReal.ofReal_add (by linarith) hβ.1.le]
    norm_num
  have : IsProbabilityMeasure μPert := hμPert_prob
  have hμPert_supp : μPert.support.Infinite :=
    support_circlePointMassMeasure_infinite hμ_supp hβ.2 1
  have hμPert_verb : ∀ k, simonVerblunsky μPert k = (perturbedVerblunsky τ β k : ℂ) :=
    simonVerblunsky_circlePointMassMeasure_one_twoPeriodic hμ_supp h_even h_odd hβ.1 hβ.2
  have hPPert_oprl : IsMonicOPRL γPert PPert :=
    isMonicOPRL_realScaleMeasure (isMonicOPRL_szegoOPRL hμPert_supp hμPert_verb) h4y_pos
  obtain ⟨hγPert_eq, hb0, ha0_lim, ha0_mono, hnot_sum, ha_diff, hb_diff, ha_noexp, hb_noexp⟩ :=
    main_theorem_measure_non_exponential_perturbation hx₀ hβ hμ_supp hμ_conj h_even h_odd hτ_eq
  have ha0_le_one : ∀ n, oprlRecA γ₀ P₀ (n + 1) ≤ 1 := by
    intro n
    have h4y_div2 : (4 / y) / 2 = 2 / y := by ring
    have hnn : 0 ≤ oprlRecA (szegoMap μ) (szegoOPRL μ) (n + 1) := by
      rw [oprlRecA_succ]; exact Real.sqrt_nonneg _
    have hRecA : oprlRecA γ₀ P₀ (n + 1) = (2 / y) * Real.sqrt (geronimusRecASq α n) := by
      dsimp [γ₀, P₀, γ_y]
      rw [oprlRecA_realScaleMeasure (szegoMap μ) (szegoOPRL μ) h4y_pos n, h4y_div2,
        ← Real.sqrt_sq hnn,
        oprlRecA_sq_szegoMap_eq_geronimusRecASq hμ_supp hμ_verb
          (isSzegoOPRL_szegoOPRL hμ_supp hμ_verb) n]
    rw [hRecA]
    exact ha_le n
  have hγ₀_compl : γ₀ (Set.Icc (-2 : ℝ) 2)ᶜ = 0 :=
    measure_compl_Icc_two_eq_zero_of_recA_le_one hP₀_oprl hb0 ha0_le_one
  have hγ₀_two : γ₀ {2} = 0 :=
    measure_singleton_two_eq_zero_of_recA_le_one hP₀_oprl hb0 ha0_le_one
  have hγ₀_neg_two : γ₀ {-2} = 0 :=
    measure_singleton_neg_two_eq_zero_of_recA_le_one hP₀_oprl hb0 ha0_le_one
  -- Transport support and endpoint non-atomicity back from `γ₀ = γ_y.map ((2 / y) * ·)` to `γ_y`.
  have hy_ne : y ≠ 0 := hy0.ne'
  have hscale_m : Measurable (fun x : ℝ ↦ (4 / y / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  have hγy_compl : γ_y (Set.Icc (-y) y)ᶜ = 0 := by
    have hpre : (fun x : ℝ ↦ (4 / y / 2) * x) ⁻¹' (Set.Icc (-2 : ℝ) 2)ᶜ = (Set.Icc (-y) y)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
      have hdiv : 4 / y / 2 = 2 / y := by ring
      rw [hdiv]
      constructor <;> intro h ⟨h1, h2⟩ <;> apply h <;> constructor
      · have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / y)
        have hmul : (2 / y) * (-y) = -2 := by field_simp [hy_ne]
        linarith
      · have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / y)
        have hmul : (2 / y) * y = 2 := by field_simp [hy_ne]
        linarith
      · have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ y / 2)
        have hmul : (y / 2) * ((2 / y) * x) = x := by field_simp [hy_ne]
        linarith
      · have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ y / 2)
        have hmul : (y / 2) * ((2 / y) * x) = x := by field_simp [hy_ne]
        linarith
    rw [← hpre, ← Measure.map_apply hscale_m measurableSet_Icc.compl]
    simpa [γ₀, realScaleMeasure_def] using hγ₀_compl
  have hγy_pos_pt : γ_y {y} = 0 := by
    have hpre : (fun x : ℝ ↦ (4 / y / 2) * x) ⁻¹' {(2 : ℝ)} = {y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · have := congrArg (fun t : ℝ ↦ (y / 2) * t) h
        have h1 : (y / 2) * ((4 / y / 2) * x) = x := by field_simp [hy_ne]; ring
        linarith
      · subst h; field_simp [hy_ne]; ring
    rw [← hpre, ← Measure.map_apply hscale_m (measurableSet_singleton 2)]
    simpa [γ₀, realScaleMeasure_def] using hγ₀_two
  have hγy_neg_pt : γ_y {-y} = 0 := by
    have hpre : (fun x : ℝ ↦ (4 / y / 2) * x) ⁻¹' {(-2 : ℝ)} = {-y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · have := congrArg (fun t : ℝ ↦ (y / 2) * t) h
        have h1 : (y / 2) * ((4 / y / 2) * x) = x := by field_simp [hy_ne]; ring
        linarith
      · subst h; field_simp [hy_ne]; ring
    rw [← hpre, ← Measure.map_apply hscale_m (measurableSet_singleton (-2))]
    simpa [γ₀, realScaleMeasure_def] using hγ₀_neg_two
  have hτ_lim : Tendsto τ atTop (𝓝 (tauInfty y)) := by
    have h1 : Tendsto (fun m : ℕ ↦ tauInfty y - 1 / Real.sqrt (m : ℝ)) atTop (𝓝 (tauInfty y)) := by
      have hinv : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hinv
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with m hm
    exact (hτ_eq m hm).symm
  have hγy_ac : γ_y ≪ volume :=
    szegoMap_absolutelyContinuous_volume hy0 hy2 hτ hτ_mono hτ_lim hl_neBot hl_le hweak
      hγy_compl hγy_pos_pt hγy_neg_pt
  have hγ₀_ac : γ₀ ≪ volume :=
    realScaleMeasure_absolutelyContinuous_volume hγy_ac h4y_pos.ne'
  have hγ₀_no_atoms : ∀ x : ℝ, γ₀ {x} = 0 := fun x ↦ hγ₀_ac (Real.volume_singleton)
  have hC_eq : -2 / y ^ 2 = -x₀ ^ 2 / 8 := by
    rw [hy_eq]; field_simp [show x₀ ≠ 0 by linarith]; ring
  have hD_eq : -2 / y = -x₀ / 2 := by
    rw [hy_eq]; field_simp [show x₀ ≠ 0 by linarith]; ring
  have hγPert_eq' : γPert = realPointMassMeasure γ₀ β x₀ := hγPert_eq
  rw [hγPert_eq'] at hPPert_oprl
  rw [hγPert_eq] at ha_diff hb_diff ha_noexp hb_noexp
  rw [hC_eq] at ha_diff
  rw [hD_eq] at hb_diff
  exact ⟨γ₀, P₀, PPert, hγ₀_prob, hγ₀_neg, hγ₀_ac, hγ₀_compl, hγ₀_no_atoms, hP₀_oprl, hPPert_oprl,
    hb0, ha0_lim, ha0_mono, hnot_sum, ha_diff, hb_diff, ha_noexp, hb_noexp⟩

/-- **Full Existential Measure-Level Theorem 1.1 (`\label{addx0}`, lines 102–107)**:
For every `x₀ ∈ ℝ \ [-2, 2]` (`2 < |x₀|`, covering both `x₀ > 2` and `x₀ < -2`) and every point
mass weight `0 < β < 1`, there exist a purely absolutely continuous probability measure
`γ₀ : Measure ℝ` supported on `[-2, 2]` (`γ₀ ≪ volume`, `γ₀ (Icc (-2) 2)ᶜ = 0`, `∀ x, γ₀ {x} = 0`)
and monic orthogonal polynomial families `P₀`, `PPert` for `γ₀` and the point-mass perturbation
`γ̃ = (1 - β) dγ₀ + β δ_{x₀}` (`realPointMassMeasure γ₀ β x₀`) such that:
1. `b_{n+1}(dγ₀) = 0`, `a_{n+1}(dγ₀) ↗ 1`, and `∑_n |a_{n+1}(dγ₀) - 1|² = ∞`.
2. `n^{3/2} (a_{n+1}(dγ̃) - a_{n+1}(dγ₀)) → -x₀² / 8 ≠ 0` and
   `n^{3/2} (b_{n+1}(dγ̃) - b_{n+1}(dγ₀)) → -x₀ / 2 ≠ 0`.
3. Neither `|a_{n+1}(dγ̃) - a_{n+1}(dγ₀)|` nor `|b_{n+1}(dγ̃) - b_{n+1}(dγ₀)|` decays
   exponentially `O(r^n)` for any `0 < r < 1`. -/
theorem theorem_1_1_existential_non_exponential_perturbation {x₀ : ℝ} (hx₀ : 2 < |x₀|)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) :
    ∃ (γ₀ : Measure ℝ) (P₀ PPert : ℕ → ℝ[X]),
      IsProbabilityMeasure γ₀ ∧
      γ₀ ≪ volume ∧
      γ₀ (Set.Icc (-2 : ℝ) 2)ᶜ = 0 ∧
      (∀ x : ℝ, γ₀ {x} = 0) ∧
      IsMonicOPRL γ₀ P₀ ∧
      IsMonicOPRL (realPointMassMeasure γ₀ β x₀) PPert ∧
      (∀ n, oprlRecB γ₀ P₀ (n + 1) = 0) ∧
      Tendsto (fun n ↦ oprlRecA γ₀ P₀ (n + 1)) atTop (𝓝 1) ∧
      (∃ N, ∀ n ≥ N, oprlRecA γ₀ P₀ (n + 1) < oprlRecA γ₀ P₀ (n + 2)) ∧
      ¬ Summable (fun n ↦ |oprlRecA γ₀ P₀ (n + 1) - 1| ^ 2) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)))
        atTop (𝓝 (-x₀ ^ 2 / 8)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (3 / 2 : ℝ) *
          (oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)))
        atTop (𝓝 (-x₀ / 2)) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)| ≤
            M * r ^ n)) ∧
      (∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)| ≤
            M * r ^ n)) := by
  rcases lt_abs.mp hx₀ with hpos | hneg
  · obtain ⟨γ₀, P₀, PPert, hprob, -, hac, hcompl, hatoms, hP₀, hPPert, hb0, ha_lim, ha_mono,
      hnot_sum, ha_diff, hb_diff, ha_noexp, hb_noexp⟩ := theorem_1_1_existential_pos hpos hβ
    exact ⟨γ₀, P₀, PPert, hprob, hac, hcompl, hatoms, hP₀, hPPert, hb0, ha_lim, ha_mono, hnot_sum,
      ha_diff, hb_diff, ha_noexp, hb_noexp⟩
  · have hpos : 2 < -x₀ := by linarith
    obtain ⟨γ₀, P₀, PPertPos, hprob, hγ₀_neg, hac, hcompl, hatoms, hP₀, hPPertPos, hb0, ha_lim,
      ha_mono, hnot_sum, ha_diffPos, hb_diffPos, ha_noexpPos, hb_noexpPos⟩ :=
      theorem_1_1_existential_pos hpos hβ
    let γPertPos : Measure ℝ := realPointMassMeasure γ₀ β (-x₀)
    have hmap_pert : γPertPos.map Neg.neg = realPointMassMeasure γ₀ β x₀ := by
      dsimp [γPertPos]
      rw [realPointMassMeasure_def, realPointMassMeasure_def,
        Measure.map_add _ _ continuous_neg.measurable, Measure.map_smul, Measure.map_smul, hγ₀_neg,
        Measure.map_dirac' continuous_neg.measurable (-x₀), neg_neg]
      all_goals exact continuous_neg.aemeasurable
    let PPert : ℕ → ℝ[X] := reflectedMonicPoly PPertPos
    have hPPert : IsMonicOPRL (realPointMassMeasure γ₀ β x₀) PPert := by
      rw [← hmap_pert]
      exact isMonicOPRL_map_neg hPPertPos
    have hRecA_eq : ∀ n,
        oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) =
          oprlRecA γPertPos PPertPos (n + 1) := fun n ↦ by
      rw [← hmap_pert]
      exact oprlRecA_map_neg γPertPos PPertPos (n + 1)
    have hRecB_eq : ∀ n,
        oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) =
          -oprlRecB γPertPos PPertPos (n + 1) := fun n ↦ by
      rw [← hmap_pert]
      exact oprlRecB_map_neg γPertPos PPertPos (n + 1)
    have ha_diff :
        Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ (3 / 2 : ℝ) *
            (oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)))
          atTop (𝓝 (-x₀ ^ 2 / 8)) := by
      simpa only [hRecA_eq, neg_sq] using ha_diffPos
    have hb_diff :
        Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ (3 / 2 : ℝ) *
            (oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)))
          atTop (𝓝 (-x₀ / 2)) := by
      have hneg_lim := hb_diffPos.neg
      have htarget : -(-(-x₀) / 2) = -x₀ / 2 := by ring
      rw [htarget] at hneg_lim
      refine hneg_lim.congr fun n ↦ ?_
      rw [hRecB_eq n, hb0 n]; ring
    have ha_noexp : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecA (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecA γ₀ P₀ (n + 1)| ≤
            M * r ^ n) := by
      intro r hr0 hr1 M
      simpa only [hRecA_eq] using ha_noexpPos hr0 hr1 M
    have hb_noexp : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ M : ℝ,
        ¬ (∀ᶠ n in atTop,
          |oprlRecB (realPointMassMeasure γ₀ β x₀) PPert (n + 1) - oprlRecB γ₀ P₀ (n + 1)| ≤
            M * r ^ n) := by
      intro r hr0 hr1 M hbound
      refine hb_noexpPos hr0 hr1 M ?_
      filter_upwards [hbound] with n hn
      rw [hRecB_eq n, hb0 n, sub_zero, abs_neg] at hn
      rwa [hb0 n, sub_zero]
    exact ⟨γ₀, P₀, PPert, hprob, hac, hcompl, hatoms, hP₀, hPPert, hb0, ha_lim, ha_mono, hnot_sum,
      ha_diff, hb_diff, ha_noexp, hb_noexp⟩

end Papers.arxiv_1009_1631
