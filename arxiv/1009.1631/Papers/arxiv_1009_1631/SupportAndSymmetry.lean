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

public import Papers.arxiv_1009_1631.MainResults

import Mathlib.Topology.Algebra.Polynomial

/-!
# OPRL Three-Term Recurrence, Support, Endpoint Non-Atomicity, and Reflection Symmetry

This module proves four results supporting the measure-level realization of Theorem 1.1 of
Manwah Lilian Wong, *Point mass insertion on the real line and non-exponential perturbation of the
recursion coefficients* (`arXiv:1009.1631v1`), under standard Lean axioms:

1. **Three-term recurrence for any `IsMonicOPRL`**:
   `isMonicOPRL_three_term_recursion` and `oprlNormPoly_three_term_recursion_of_isMonicOPRL`.
2. **Support on `[-2, 2]` and endpoint non-atomicity at `±2`**:
   `realPolyInner_X_mul_le_four_mul`, `integral_pow_two_mul_le_four_pow`,
   `measure_compl_Icc_two_eq_zero_of_recA_le_one`,
   `measure_singleton_eq_zero_of_not_mem_Icc_two`, `eval_two_oprlNormPoly_ge_one`,
   `abs_eval_neg_two_oprlNormPoly_ge_one`, `measure_singleton_two_eq_zero_of_recA_le_one`, and
   `measure_singleton_neg_two_eq_zero_of_recA_le_one`.
3. **Reflection symmetry on `ℝ` and `Circle` (Case 2, `x₀ < -2`)**:
   `reflectedMonicPoly`, `isMonicOPRL_map_neg`, `oprlRecA_map_neg`, `oprlRecB_map_neg`,
   `szegoMap_map_neg`, and `realScaleMeasure_map_neg`.
4. **Cutoff choice ensuring `a₀ n ≤ 1` for all `n`**:
   `exists_cutoff_modelTau_recA_le_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped Topology

/-! ### Part 1: Monic Three-Term Recurrence for Any `IsMonicOPRL` -/

private lemma oprlNormSq_pos {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) (n : ℕ) :
    0 < oprlNormSq γ P n := by
  rw [oprlNormSq_def]; exact hP.normSq_pos n

private lemma coeff_natDegree_monicOPRL {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (n : ℕ) : (P n).coeff n = 1 := by
  have h := (hP.monic n).leadingCoeff
  rwa [Polynomial.leadingCoeff, hP.natDegree n] at h

private lemma monic_poly_zero_eq_one {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) :
    P 0 = 1 :=
  Polynomial.eq_one_of_monic_natDegree_zero (hP.monic 0) (hP.natDegree 0)

private lemma realPolyInner_zero_left (γ : Measure ℝ) (g : ℝ[X]) :
    realPolyInner γ 0 g = 0 := by simp [realPolyInner_def]

private lemma realPolyInner_add_left {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (f₁ f₂ g : ℝ[X]) :
    realPolyInner γ (f₁ + f₂) g = realPolyInner γ f₁ g + realPolyInner γ f₂ g := by
  simp only [realPolyInner_def, eval_add, add_mul]
  exact integral_add (hP.integrable f₁ g) (hP.integrable f₂ g)

private lemma realPolyInner_sub_left {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (f₁ f₂ g : ℝ[X]) :
    realPolyInner γ (f₁ - f₂) g = realPolyInner γ f₁ g - realPolyInner γ f₂ g := by
  simp only [realPolyInner_def, eval_sub, sub_mul]
  exact integral_sub (hP.integrable f₁ g) (hP.integrable f₂ g)

private lemma realPolyInner_sub_right {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (f g₁ g₂ : ℝ[X]) :
    realPolyInner γ f (g₁ - g₂) = realPolyInner γ f g₁ - realPolyInner γ f g₂ := by
  rw [realPolyInner_comm, realPolyInner_sub_left hP, realPolyInner_comm γ g₁,
    realPolyInner_comm γ g₂]

private lemma realPolyInner_C_mul_left (γ : Measure ℝ) (c : ℝ) (f g : ℝ[X]) :
    realPolyInner γ (C c * f) g = c * realPolyInner γ f g := by
  simp only [realPolyInner_def, eval_mul, eval_C, mul_assoc, integral_const_mul]

private lemma realPolyInner_C_mul_right (γ : Measure ℝ) (c : ℝ) (f g : ℝ[X]) :
    realPolyInner γ f (C c * g) = c * realPolyInner γ f g := by
  rw [realPolyInner_comm, realPolyInner_C_mul_left, realPolyInner_comm]

private lemma realPolyInner_sum_left {ι : Type*} {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (s : Finset ι) (f : ι → ℝ[X]) (g : ℝ[X]) :
    realPolyInner γ (∑ i ∈ s, f i) g = ∑ i ∈ s, realPolyInner γ (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realPolyInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, realPolyInner_add_left hP, ih, Finset.sum_insert ha]

private lemma realPolyInner_sum_right {ι : Type*} {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (s : Finset ι) (f : ℝ[X]) (g : ι → ℝ[X]) :
    realPolyInner γ f (∑ i ∈ s, g i) = ∑ i ∈ s, realPolyInner γ f (g i) := by
  rw [realPolyInner_comm, realPolyInner_sum_left hP]
  exact Finset.sum_congr rfl fun i _ ↦ realPolyInner_comm γ (g i) f

private lemma exists_expand_monicOPRL {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) :
    ∀ (m : ℕ) (q : ℝ[X]), q.natDegree ≤ m →
      ∃ c : ℕ → ℝ, q = ∑ k ∈ range (m + 1), C (c k) * P k
  | 0, q, hq => by
    refine ⟨fun _ ↦ q.coeff 0, ?_⟩
    rw [Finset.sum_range_one, monic_poly_zero_eq_one hP, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  | m + 1, q, hq => by
    let a : ℝ := q.coeff (m + 1)
    let r : ℝ[X] := q - C a * P (m + 1)
    have hr_deg : r.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [r, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · simp [a, coeff_natDegree_monicOPRL hP (m + 1)]
      · have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt)
        have hP0 : (P (m + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree]; exact hgt)
        simp [hq0, hP0]
    obtain ⟨c, hc⟩ := exists_expand_monicOPRL hP m r hr_deg
    refine ⟨fun k ↦ if k = m + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ k ∈ range (m + 1), C (if k = m + 1 then a else c k) * P k =
          ∑ k ∈ range (m + 1), C (c k) * P k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne]
    rw [hsum, ← hc]
    simp [r]

private lemma realPolyInner_orthog_of_natDegree_le_lt {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) {m n : ℕ} (hmn : m < n) {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    realPolyInner γ (P n) q = 0 := by
  obtain ⟨c, rfl⟩ := exists_expand_monicOPRL hP m q hq
  rw [realPolyInner_sum_right hP]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [realPolyInner_C_mul_right, hP.orthog n k (by have := Finset.mem_range.mp hk; omega), mul_zero]

private lemma natDegree_X_mul_monicOPRL_sub_succ_le {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (n : ℕ) :
    (X * P n - P (n + 1)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [coeff_sub, coeff_X_mul]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hgt
  · rw [coeff_natDegree_monicOPRL hP n, coeff_natDegree_monicOPRL hP (n + 1), sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree]; exact hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree]; omega), sub_self]

/-- Monic three-term recurrence relation for any monic orthogonal polynomial family
`IsMonicOPRL γ P` on `ℝ`:
`X * P n = P (n + 1) + C (b_{n+1}) * P n + C (a_n²) * P_{n-1}` (with `P_{-1} = 0`). -/
theorem isMonicOPRL_three_term_recursion {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (n : ℕ) :
    X * P n =
      P (n + 1) + C (oprlRecB γ P (n + 1)) * P n +
        C (oprlRecA γ P n ^ 2) * (if n = 0 then 0 else P (n - 1)) := by
  let q : ℝ[X] := X * P n - P (n + 1)
  obtain ⟨c, hq⟩ := exists_expand_monicOPRL hP n q (natDegree_X_mul_monicOPRL_sub_succ_le hP n)
  have hcoeff : ∀ k ∈ range (n + 1), c k = realPolyInner γ (X * P n) (P k) / oprlNormSq γ P k := by
    intro k hk
    have hinner : realPolyInner γ q (P k) = c k * oprlNormSq γ P k := by
      rw [hq, realPolyInner_sum_left hP,
        Finset.sum_eq_single k (fun j _ hjk ↦ by
          rw [realPolyInner_C_mul_left, hP.orthog j k hjk, mul_zero])
          (fun hnot ↦ absurd hk hnot),
        realPolyInner_C_mul_left, oprlNormSq_def]
    have hq_inner : realPolyInner γ q (P k) = realPolyInner γ (X * P n) (P k) := by
      dsimp [q]
      rw [realPolyInner_sub_left hP,
        hP.orthog (n + 1) k (by have := Finset.mem_range.mp hk; omega), sub_zero]
    rw [hq_inner] at hinner
    exact (eq_div_iff (oprlNormSq_pos hP k).ne').mpr hinner.symm
  have hcn : c n = oprlRecB γ P (n + 1) := by
    rw [hcoeff n (Finset.mem_range.mpr (Nat.lt_succ_self n)), oprlRecB_succ]
  have hq_eq :
      q = C (oprlRecB γ P (n + 1)) * P n +
        C (oprlRecA γ P n ^ 2) * (if n = 0 then 0 else P (n - 1)) := by
    rcases n with _ | m
    · rw [hq, Finset.sum_range_one, hcn]; simp
    · rw [hq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∑ k ∈ range m, C (c k) * P k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hck : c k = 0 := by
          rw [hcoeff k (Finset.mem_range.mpr (by omega)), realPolyInner_X_mul_left]
          have hdeg : (X * P k).natDegree ≤ k + 1 :=
            Polynomial.natDegree_mul_le.trans
              (by rw [Polynomial.natDegree_X, hP.natDegree]; omega)
          rw [realPolyInner_orthog_of_natDegree_le_lt hP (by omega) hdeg, zero_div]
        simp [hck]
      have hcm : c m = oprlRecA γ P (m + 1) ^ 2 := by
        rw [hcoeff m (Finset.mem_range.mpr (by omega)), realPolyInner_X_mul_left,
          oprlRecA_succ_sq hP m]
        have hsub : realPolyInner γ (P (m + 1)) (X * P m - P (m + 1)) = 0 :=
          realPolyInner_orthog_of_natDegree_le_lt hP (Nat.lt_succ_self m)
            (natDegree_X_mul_monicOPRL_sub_succ_le hP m)
        rw [realPolyInner_sub_right hP] at hsub
        have heq : realPolyInner γ (P (m + 1)) (X * P m) = oprlNormSq γ P (m + 1) := by
          rw [oprlNormSq_def]; linarith
        rw [heq]
      rw [hzero, zero_add, hcm, hcn]
      simp [add_comm]
  calc
    X * P n = P (n + 1) + q := by dsimp [q]; ring
    _ = P (n + 1) + C (oprlRecB γ P (n + 1)) * P n +
          C (oprlRecA γ P n ^ 2) * (if n = 0 then 0 else P (n - 1)) := by rw [hq_eq]; ring

/-- Normalized three-term recurrence relation derived directly from `IsMonicOPRL γ P`. -/
theorem oprlNormPoly_three_term_recursion_of_isMonicOPRL {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (n : ℕ) :
    X * oprlNormPoly γ P n =
      C (oprlRecA γ P (n + 1)) * oprlNormPoly γ P (n + 1) +
        C (oprlRecB γ P (n + 1)) * oprlNormPoly γ P n +
        C (oprlRecA γ P n) * (if n = 0 then 0 else oprlNormPoly γ P (n - 1)) :=
  oprlNormPoly_three_term_recursion hP n (isMonicOPRL_three_term_recursion hP n)

/-! ### Part 2: Support on `[-2, 2]` and Endpoint Non-Atomicity at `±2` -/

private lemma realPolyInner_oprlNormPoly {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (m n : ℕ) :
    realPolyInner γ (oprlNormPoly γ P m) (oprlNormPoly γ P n) = if m = n then 1 else 0 := by
  rw [oprlNormPoly_def, oprlNormPoly_def, realPolyInner_C_mul_left, realPolyInner_C_mul_right]
  split_ifs with hmn
  · subst hmn
    have hpos : 0 < oprlNormSq γ P m := oprlNormSq_pos hP m
    rw [← oprlNormSq_def, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · rw [hP.orthog m n hmn, mul_zero, mul_zero]

private lemma realPolyInner_sum_oprlNormPoly_self {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (N : ℕ) (c : ℕ → ℝ) :
    realPolyInner γ
        (∑ k ∈ range N, C (c k) * oprlNormPoly γ P k)
        (∑ k ∈ range N, C (c k) * oprlNormPoly γ P k) =
      ∑ k ∈ range N, c k ^ 2 := by
  rw [realPolyInner_sum_left hP]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [realPolyInner_sum_right hP,
    Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [realPolyInner_C_mul_left, realPolyInner_C_mul_right,
        realPolyInner_oprlNormPoly hP k j]
      simp [hjk.symm])
      (fun hnot ↦ absurd hk hnot),
    realPolyInner_C_mul_left, realPolyInner_C_mul_right,
    realPolyInner_oprlNormPoly hP k k]
  simp [sq]

private lemma exists_expand_oprlNormPoly {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (q : ℝ[X]) :
    ∃ (N : ℕ) (c : ℕ → ℝ), q = ∑ k ∈ range N, C (c k) * oprlNormPoly γ P k := by
  obtain ⟨c, hc⟩ := exists_expand_monicOPRL hP q.natDegree q le_rfl
  refine ⟨q.natDegree + 1, fun k ↦ c k * Real.sqrt (oprlNormSq γ P k), ?_⟩
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : Real.sqrt (oprlNormSq γ P k) ≠ 0 := (Real.sqrt_pos.mpr (oprlNormSq_pos hP k)).ne'
  rw [oprlNormPoly_def, ← mul_assoc, ← C_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Operator norm bound `‖X q‖² ≤ 4 ‖q‖²` in `L²(ℝ, dγ)` when `b_{n+1} = 0` and `a_{n+1} ≤ 1`. -/
theorem realPolyInner_X_mul_le_four_mul {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (hb : ∀ n, oprlRecB γ P (n + 1) = 0)
    (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) (q : ℝ[X]) :
    realPolyInner γ (X * q) (X * q) ≤ 4 * realPolyInner γ q q := by
  obtain ⟨N, c, rfl⟩ := exists_expand_oprlNormPoly hP q
  let p := oprlNormPoly γ P
  let a := oprlRecA γ P
  let c' : ℕ → ℝ := fun k ↦ if k < N then c k else 0
  let d : ℕ → ℝ := fun k ↦ (if k = 0 then 0 else a k * c' (k - 1)) + a (k + 1) * c' (k + 1)
  have hXq :
      X * ∑ k ∈ range N, C (c k) * p k = ∑ k ∈ range (N + 1), C (d k) * p k := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ range N,
        X * (C (c k) * p k) =
          C (a (k + 1) * c k) * p (k + 1) +
            (if k = 0 then 0 else C (a k * c k) * p (k - 1)) := by
      intro k _
      have hrec := oprlNormPoly_three_term_recursion_of_isMonicOPRL hP k
      rw [hb k, map_zero, zero_mul, add_zero] at hrec
      rw [show X * (C (c k) * p k) = C (c k) * (X * p k) by ring, hrec, mul_add]
      congr 1
      · rw [← mul_assoc, ← C_mul, mul_comm (c k)]
      · split_ifs
        · simp
        · rw [← mul_assoc, ← C_mul, mul_comm (c k)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 :
        ∑ k ∈ range N, C (a (k + 1) * c k) * p (k + 1) =
          ∑ k ∈ range (N + 1), C (if k = 0 then 0 else a k * c' (k - 1)) * p k := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
    have hsum2 :
        ∑ k ∈ range N, (if k = 0 then 0 else C (a k * c k) * p (k - 1)) =
          ∑ k ∈ range (N + 1), C (a (k + 1) * c' (k + 1)) * p k := by
      cases N with
      | zero => simp [c']
      | succ M =>
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hM1 : c' (M + 1 + 1) = 0 := by simp [c']
        have hM0 : c' (M + 1) = 0 := by simp [c']
        simp only [hM1, hM0, mul_zero, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkM : k < M := Finset.mem_range.mp hk
        simp [c', hkM]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [d, map_add, add_mul]
  rw [hXq, realPolyInner_sum_oprlNormPoly_self hP, realPolyInner_sum_oprlNormPoly_self hP]
  have ha_sq : ∀ k, a k ^ 2 ≤ 1 := by
    intro k
    cases k with
    | zero => simp [a]
    | succ m =>
      have h0 : 0 ≤ a (m + 1) := (oprlRecA_succ_pos hP m).le
      have h1 : a (m + 1) ≤ 1 := ha m
      nlinarith
  have hd_le : ∀ k, d k ^ 2 ≤
      2 * (if k = 0 then 0 else c' (k - 1) ^ 2) + 2 * c' (k + 1) ^ 2 := by
    intro k
    have hsq2 : d k ^ 2 ≤
        2 * (if k = 0 then 0 else a k * c' (k - 1)) ^ 2 + 2 * (a (k + 1) * c' (k + 1)) ^ 2 := by
      dsimp [d]
      nlinarith [sq_nonneg ((if k = 0 then 0 else a k * c' (k - 1)) - a (k + 1) * c' (k + 1))]
    have hleft : (if k = 0 then 0 else a k * c' (k - 1)) ^ 2 ≤
        if k = 0 then 0 else c' (k - 1) ^ 2 := by
      split_ifs
      · simp
      · rw [mul_pow]; nlinarith [ha_sq k, sq_nonneg (c' (k - 1))]
    have hright : (a (k + 1) * c' (k + 1)) ^ 2 ≤ c' (k + 1) ^ 2 := by
      rw [mul_pow]; nlinarith [ha_sq (k + 1), sq_nonneg (c' (k + 1))]
    linarith
  have hsum_left :
      ∑ k ∈ range (N + 1), (if k = 0 then 0 else c' (k - 1) ^ 2) = ∑ k ∈ range N, c k ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [c', Finset.mem_range.mp hk]
  have hsum_right :
      ∑ k ∈ range (N + 1), c' (k + 1) ^ 2 ≤ ∑ k ∈ range N, c k ^ 2 := by
    cases N with
    | zero => simp [c']
    | succ M =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hM1 : c' (M + 1 + 1) = 0 := by simp [c']
      have hM0 : c' (M + 1) = 0 := by simp [c']
      simp only [hM1, hM0, zero_pow two_ne_zero, add_zero]
      have hsub : ∑ k ∈ range M, c' (k + 1) ^ 2 = ∑ k ∈ range M, c (k + 1) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkM : k < M := Finset.mem_range.mp hk
          simp [c', hkM]
      rw [hsub, Finset.sum_range_succ']
      linarith [sq_nonneg (c 0)]
  calc
    ∑ k ∈ range (N + 1), d k ^ 2
      ≤ ∑ k ∈ range (N + 1), (2 * (if k = 0 then 0 else c' (k - 1) ^ 2) + 2 * c' (k + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hd_le k
    _ = 2 * ∑ k ∈ range (N + 1), (if k = 0 then 0 else c' (k - 1) ^ 2) +
          2 * ∑ k ∈ range (N + 1), c' (k + 1) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * ∑ k ∈ range N, c k ^ 2 := by linarith

/-- Even-moment bound `∫ x^(2k) dγ ≤ 4^k` for a probability measure with `b_{n+1} = 0` and
`a_{n+1} ≤ 1`. -/
theorem integral_pow_two_mul_le_four_pow {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1)
    (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂γ ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : ∀ m : ℕ, ∫ x : ℝ, x ^ (2 * m) ∂γ = realPolyInner γ (X ^ m) (X ^ m) := fun m ↦ by
      rw [realPolyInner_def]
      congr 1; ext x; simp only [eval_pow, eval_X, ← pow_add, two_mul]
    rw [hpow (k + 1), pow_succ']
    calc
      realPolyInner γ (X * X ^ k) (X * X ^ k)
        ≤ 4 * realPolyInner γ (X ^ k) (X ^ k) :=
          realPolyInner_X_mul_le_four_mul hP hb ha (X ^ k)
      _ = 4 * ∫ x : ℝ, x ^ (2 * k) ∂γ := by rw [← hpow k]
      _ ≤ 4 * 4 ^ k := by linarith
      _ = 4 ^ (k + 1) := by rw [pow_succ']

/-- A probability measure on `ℝ` with `b_{n+1} = 0` and `a_{n+1} ≤ 1` for all `n` is supported in
`[-2, 2]`: `γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0`. -/
theorem measure_compl_Icc_two_eq_zero_of_recA_le_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) :
    γ (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  have htail : ∀ ε : ℝ, 0 < ε → γ {x : ℝ | 2 + ε ≤ |x|} = 0 := by
    intro ε hε
    let S : Set ℝ := {x : ℝ | 2 + ε ≤ |x|}
    have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
    have hbound : ∀ k : ℕ, γ.real S ≤ ((2 / (2 + ε)) ^ 2) ^ k := by
      intro k
      have hint_pow : Integrable (fun x : ℝ ↦ x ^ (2 * k)) γ :=
        (hP.integrable (X ^ k) (X ^ k)).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [eval_pow, eval_X, ← pow_add, two_mul])
      have hint_ind : Integrable (S.indicator fun _ : ℝ ↦ (2 + ε) ^ (2 * k)) γ :=
        (integrable_indicator_iff hS).mpr (integrableOn_const (hs := measure_ne_top γ S))
      have hle :
          ∫ x : ℝ, S.indicator (fun _ : ℝ ↦ (2 + ε) ^ (2 * k)) x ∂γ ≤
            ∫ x : ℝ, x ^ (2 * k) ∂γ := by
        refine integral_mono hint_ind hint_pow fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          have h1 : (2 + ε) ^ (2 * k) ≤ |x| ^ (2 * k) :=
            pow_le_pow_left₀ (by linarith) hx (2 * k)
          have h2 : |x| ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
          linarith
        · rw [Set.indicator_of_notMem hx, pow_mul]
          exact pow_nonneg (sq_nonneg x) k
      rw [integral_indicator_const _ hS, smul_eq_mul] at hle
      have h4 : γ.real S * (2 + ε) ^ (2 * k) ≤ 4 ^ k :=
        hle.trans (integral_pow_two_mul_le_four_pow hP hb ha k)
      have hdiv : γ.real S ≤ 4 ^ k / (2 + ε) ^ (2 * k) := (le_div_iff₀ (by positivity)).mpr h4
      have hrhs : 4 ^ k / (2 + ε) ^ (2 * k) = ((2 / (2 + ε)) ^ 2) ^ k := by
        rw [div_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul]
      rwa [hrhs] at hdiv
    have hlt1 : (2 / (2 + ε)) ^ 2 < 1 := by
      have h1 : 2 / (2 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h0 : 0 ≤ 2 / (2 + ε) := by positivity
      nlinarith
    have hle0 : γ.real S ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hlt1) hbound
    have hreal0 : γ.real S = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (γ S)).mp hreal0 |>.resolve_right (measure_ne_top γ S)
  have hsub :
      (Set.Icc (-2 : ℝ) 2)ᶜ ⊆ ⋃ m : ℕ, {x : ℝ | 2 + 1 / ((m : ℝ) + 1) ≤ |x|} := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hgt : 2 < |x| := by
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    change 2 + 1 / ((m : ℝ) + 1) ≤ |x|
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun m ↦ htail _ (by positivity))

/-- Corollary of `measure_compl_Icc_two_eq_zero_of_recA_le_one`: every point outside `[-2, 2]` has
zero measure. -/
theorem measure_singleton_eq_zero_of_not_mem_Icc_two {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1)
    {x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) 2) :
    γ {x} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hx)
    (measure_compl_Icc_two_eq_zero_of_recA_le_one hP hb ha)

private lemma oprlNormPoly_zero_eq_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) :
    oprlNormPoly γ P 0 = 1 := by
  rw [oprlNormPoly_def, monic_poly_zero_eq_one hP, oprlNormSq_def, realPolyInner_def,
    monic_poly_zero_eq_one hP]
  simp

/-- Lower bound `1 ≤ p_n(2)` for the orthonormal polynomials when `b_{n+1} = 0` and
`a_{n+1} ≤ 1`. -/
theorem eval_two_oprlNormPoly_ge_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) (n : ℕ) :
    1 ≤ (oprlNormPoly γ P n).eval 2 := by
  let p : ℕ → ℝ := fun k ↦ (oprlNormPoly γ P k).eval 2
  have hmono : ∀ m, 1 ≤ p m ∧ p m ≤ p (m + 1) := by
    intro m
    induction m with
    | zero =>
      have hp0 : p 0 = 1 := by simp [p, oprlNormPoly_zero_eq_one hP]
      have hrec0 := congrArg (Polynomial.eval (2 : ℝ))
        (oprlNormPoly_three_term_recursion_of_isMonicOPRL hP 0)
      simp only [eval_mul, eval_X, eval_add, eval_C, hb 0, oprlRecA_zero, ↓reduceIte,
        zero_mul, add_zero] at hrec0
      change 2 * p 0 = oprlRecA γ P 1 * p 1 at hrec0
      have ha1_pos : 0 < oprlRecA γ P 1 := oprlRecA_succ_pos hP 0
      have ha1_le : oprlRecA γ P 1 ≤ 1 := ha 0
      exact ⟨by linarith, by nlinarith⟩
    | succ m ih =>
      have hrec := congrArg (Polynomial.eval (2 : ℝ))
        (oprlNormPoly_three_term_recursion_of_isMonicOPRL hP (m + 1))
      simp only [eval_mul, eval_X, eval_add, eval_C, hb (m + 1), Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, zero_mul, add_zero] at hrec
      change 2 * p (m + 1) = oprlRecA γ P (m + 2) * p (m + 2) + oprlRecA γ P (m + 1) * p m at hrec
      have ha1_pos : 0 < oprlRecA γ P (m + 1) := oprlRecA_succ_pos hP m
      have ha2_pos : 0 < oprlRecA γ P (m + 2) := oprlRecA_succ_pos hP (m + 1)
      have ha1_le : oprlRecA γ P (m + 1) ≤ 1 := ha m
      have ha2_le : oprlRecA γ P (m + 2) ≤ 1 := ha (m + 1)
      have hdiff :
          0 ≤ oprlRecA γ P (m + 2) * (p (m + 2) - p (m + 1)) := by
        have h1 : 0 ≤ oprlRecA γ P (m + 1) * (p (m + 1) - p m) :=
          mul_nonneg ha1_pos.le (by linarith [ih.2])
        have h2 : 0 ≤ (2 - oprlRecA γ P (m + 2) - oprlRecA γ P (m + 1)) * p (m + 1) :=
          mul_nonneg (by linarith) (by linarith [ih.1, ih.2])
        linarith
      have hstep : 0 ≤ p (m + 2) - p (m + 1) := nonneg_of_mul_nonneg_right hdiff ha2_pos
      exact ⟨by linarith [ih.1, ih.2], by linarith⟩
  exact (hmono n).1

private lemma eval_neg_oprlNormPoly_of_recB_zero {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (x : ℝ) :
    ∀ n, (oprlNormPoly γ P n).eval (-x) = (-1 : ℝ) ^ n * (oprlNormPoly γ P n).eval x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [oprlNormPoly_def, monic_poly_zero_eq_one hP]; simp
    | 1 =>
      have hrec0 := oprlNormPoly_three_term_recursion_of_isMonicOPRL hP 0
      rw [hb 0, oprlRecA_zero] at hrec0
      simp only [↓reduceIte, map_zero, zero_mul, add_zero] at hrec0
      have h1 := congrArg (Polynomial.eval (-x)) hrec0
      have h2 := congrArg (Polynomial.eval x) hrec0
      simp only [eval_mul, eval_X, eval_C] at h1 h2
      have h0 : (oprlNormPoly γ P 0).eval (-x) = (oprlNormPoly γ P 0).eval x := by
        rw [oprlNormPoly_def, monic_poly_zero_eq_one hP]; simp
      apply mul_left_cancel₀ (oprlRecA_succ_pos hP 0).ne'
      rw [← h1, h0]; linarith
    | m + 2 =>
      have hrec := oprlNormPoly_three_term_recursion_of_isMonicOPRL hP (m + 1)
      rw [hb (m + 1)] at hrec
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_zero, zero_mul,
        add_zero] at hrec
      have h1 := congrArg (Polynomial.eval (-x)) hrec
      have h2 := congrArg (Polynomial.eval x) hrec
      simp only [eval_mul, eval_X, eval_add, eval_C] at h1 h2
      have ihm := ih m (by omega)
      have ihm1 := ih (m + 1) (by omega)
      apply mul_left_cancel₀ (oprlRecA_succ_pos hP (m + 1)).ne'
      have hstep :
          oprlRecA γ P (m + 2) * (oprlNormPoly γ P (m + 2)).eval (-x) =
            (-1 : ℝ) ^ (m + 2) * (oprlRecA γ P (m + 2) * (oprlNormPoly γ P (m + 2)).eval x) := by
        rw [pow_succ] at ihm1
        rw [ihm1, ihm] at h1
        rw [pow_succ, pow_succ]
        linear_combination -h1 + (-1 : ℝ) ^ m * h2
      linarith

/-- Lower bound `1 ≤ |p_n(-2)|` for the orthonormal polynomials when `b_{n+1} = 0` and
`a_{n+1} ≤ 1`. -/
theorem abs_eval_neg_two_oprlNormPoly_ge_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) (n : ℕ) :
    1 ≤ |(oprlNormPoly γ P n).eval (-2)| := by
  rw [eval_neg_oprlNormPoly_of_recB_zero hP hb 2 n, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  exact (eval_two_oprlNormPoly_ge_one hP hb ha n).trans (le_abs_self _)

private lemma measure_singleton_mul_sum_sq_le_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) (x : ℝ) (N : ℕ) :
    (γ {x}).toReal * ∑ k ∈ range N, ((oprlNormPoly γ P k).eval x) ^ 2 ≤ 1 := by
  let w : ℝ := (γ {x}).toReal
  let s : ℝ := ∑ k ∈ range N, ((oprlNormPoly γ P k).eval x) ^ 2
  let q : ℝ[X] := ∑ k ∈ range N, C ((oprlNormPoly γ P k).eval x) * oprlNormPoly γ P k
  have hqx : q.eval x = s := by
    change Polynomial.evalRingHom x q = s
    simp only [q, s, map_sum, map_mul, Polynomial.coe_evalRingHom, eval_C, sq]
  have hq_norm : realPolyInner γ q q = s := by
    simpa [q, s] using
      realPolyInner_sum_oprlNormPoly_self hP N (fun k ↦ (oprlNormPoly γ P k).eval x)
  let ind : ℝ → ℝ := ({x} : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  have hms : MeasurableSet ({x} : Set ℝ) := measurableSet_singleton x
  have hint1 : Integrable ind γ :=
    (integrable_indicator_iff hms).mpr (integrableOn_const (hs := measure_ne_top γ {x}))
  have hprod_eq : (fun t : ℝ ↦ ind t * q.eval t) = ({x} : Set ℝ).indicator (fun _ ↦ q.eval x) := by
    ext t; by_cases ht : t = x <;> simp [ind, ht]
  have hint2 : Integrable (fun t : ℝ ↦ ind t * q.eval t) γ := by
    rw [hprod_eq]
    exact (integrable_indicator_iff hms).mpr (integrableOn_const (hs := measure_ne_top γ {x}))
  have hint2' : Integrable (fun t : ℝ ↦ 2 * w * (ind t * q.eval t)) γ := hint2.const_mul (2 * w)
  have hint12 : Integrable (fun t : ℝ ↦ ind t - 2 * w * (ind t * q.eval t)) γ := hint1.sub hint2'
  have hint3' : Integrable (fun t : ℝ ↦ w ^ 2 * (q.eval t * q.eval t)) γ :=
    (hP.integrable q q).const_mul (w ^ 2)
  have hsq_eq :
      (fun t : ℝ ↦ (ind t - w * q.eval t) ^ 2) =
        fun t : ℝ ↦ ind t - 2 * w * (ind t * q.eval t) + w ^ 2 * (q.eval t * q.eval t) := by
    ext t
    have hind_sq : ind t ^ 2 = ind t := by by_cases ht : t = x <;> simp [ind, ht]
    linear_combination hind_sq
  have hnonneg : 0 ≤ ∫ t : ℝ, (ind t - w * q.eval t) ^ 2 ∂γ :=
    integral_nonneg fun t ↦ sq_nonneg _
  rw [hsq_eq, integral_add hint12 hint3', integral_sub hint1 hint2',
    integral_const_mul, integral_const_mul, hprod_eq,
    integral_indicator_const _ hms, integral_indicator_const _ hms,
    ← realPolyInner_def, hq_norm, hqx] at hnonneg
  simp only [smul_eq_mul, mul_one, Measure.real] at hnonneg
  have hkey : 0 ≤ w * (1 - w * s) := by dsimp [w] at hnonneg ⊢; linarith
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := γ {x})) with hw0 | hw_pos
  · change w * s ≤ 1; dsimp [w]; rw [← hw0, zero_mul]; norm_num
  · have h1 : 0 ≤ 1 - w * s := nonneg_of_mul_nonneg_right hkey hw_pos
    change w * s ≤ 1; linarith

private lemma measure_singleton_eq_zero_of_abs_eval_ge_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) {x : ℝ}
    (hge : ∀ n, 1 ≤ |(oprlNormPoly γ P n).eval x|) :
    γ {x} = 0 := by
  have htoReal : (γ {x}).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (γ {x}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (γ {x}).toReal)
    have hsum_ge : (N : ℝ) ≤ ∑ k ∈ range N, ((oprlNormPoly γ P k).eval x) ^ 2 := by
      have h1 : ∑ k ∈ range N, (1 : ℝ) ≤ ∑ k ∈ range N, ((oprlNormPoly γ P k).eval x) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk := hge k; nlinarith [sq_abs ((oprlNormPoly γ P k).eval x)]
      simpa using h1
    have hmul : (γ {x}).toReal * (N : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsum_ge hpos.le).trans (measure_singleton_mul_sum_sq_le_one hP x N)
    have := (div_lt_iff₀ hpos).mp hN
    linarith
  exact (ENNReal.toReal_eq_zero_iff (γ {x})).mp htoReal |>.resolve_right (measure_ne_top γ {x})

/-- Non-atomicity at `x = 2`: if `b_{n+1} = 0` and `a_{n+1} ≤ 1` for all `n`, then `γ {2} = 0`. -/
theorem measure_singleton_two_eq_zero_of_recA_le_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) :
    γ {2} = 0 :=
  measure_singleton_eq_zero_of_abs_eval_ge_one hP fun n ↦
    (eval_two_oprlNormPoly_ge_one hP hb ha n).trans (le_abs_self _)

/-- Non-atomicity at `x = -2`: if `b_{n+1} = 0` and `a_{n+1} ≤ 1` for all `n`, then
`γ {-2} = 0`. -/
theorem measure_singleton_neg_two_eq_zero_of_recA_le_one {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P)
    (hb : ∀ n, oprlRecB γ P (n + 1) = 0) (ha : ∀ n, oprlRecA γ P (n + 1) ≤ 1) :
    γ {-2} = 0 :=
  measure_singleton_eq_zero_of_abs_eval_ge_one hP
    (abs_eval_neg_two_oprlNormPoly_ge_one hP hb ha)

/-! ### Part 3: Reflection Symmetry on `ℝ` and `Circle` (Case 2, `x₀ < -2`) -/

/-- The reflected monic polynomial family `P̃_n(x) = (-1)^n P_n(-x)` associated with the reflected
measure `γ.map Neg.neg` on `ℝ`. -/
def reflectedMonicPoly (P : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ n) * (P n).comp (-X)

theorem reflectedMonicPoly_def (P : ℕ → ℝ[X]) (n : ℕ) :
    reflectedMonicPoly P n = C ((-1 : ℝ) ^ n) * (P n).comp (-X) := by rfl

@[simp]
theorem eval_reflectedMonicPoly (P : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) :
    (reflectedMonicPoly P n).eval x = (-1 : ℝ) ^ n * (P n).eval (-x) := by
  simp [reflectedMonicPoly_def]

private lemma coeff_comp_neg_X (f : ℝ[X]) (k : ℕ) :
    (f.comp (-X)).coeff k = (-1 : ℝ) ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    rcases eq_or_ne k n with rfl | h
    · simp [mul_comm]
    · simp [h]

private lemma reflectedMonicPoly_natDegree_and_coeff {γ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOPRL γ P) (n : ℕ) :
    (reflectedMonicPoly P n).natDegree = n ∧ (reflectedMonicPoly P n).coeff n = 1 := by
  have hcoeff : ∀ k, (reflectedMonicPoly P n).coeff k =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (P n).coeff k) := fun k ↦ by
    rw [reflectedMonicPoly_def, coeff_C_mul, coeff_comp_neg_X]
  have hcn : (reflectedMonicPoly P n).coeff n = 1 := by
    rw [hcoeff n, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      coeff_natDegree_monicOPRL hP n]
  refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero)), hcn⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [hcoeff k, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP.natDegree]; exact hk)]
  ring

private lemma realPolyInner_map_neg_reflected (γ : Measure ℝ) (P : ℕ → ℝ[X]) (m n : ℕ) :
    realPolyInner (γ.map Neg.neg) (reflectedMonicPoly P m) (reflectedMonicPoly P n) =
      (-1 : ℝ) ^ (m + n) * realPolyInner γ (P m) (P n) := by
  rw [realPolyInner_def]
  have hsm : AEStronglyMeasurable
      (fun x : ℝ ↦ (reflectedMonicPoly P m).eval x * (reflectedMonicPoly P n).eval x)
      (γ.map Neg.neg) :=
    ((reflectedMonicPoly P m).continuous.mul
      (reflectedMonicPoly P n).continuous).aestronglyMeasurable
  rw [integral_map continuous_neg.aemeasurable hsm]
  simp only [eval_reflectedMonicPoly, neg_neg]
  have hfactor : ∀ x : ℝ,
      (-1 : ℝ) ^ m * (P m).eval x * ((-1 : ℝ) ^ n * (P n).eval x) =
        (-1 : ℝ) ^ (m + n) * ((P m).eval x * (P n).eval x) := fun x ↦ by
    rw [pow_add]; ring
  simp_rw [hfactor]
  rw [integral_const_mul, ← realPolyInner_def]

private lemma oprlNormSq_map_neg (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlNormSq (γ.map Neg.neg) (reflectedMonicPoly P) n = oprlNormSq γ P n := by
  rw [oprlNormSq_def, realPolyInner_map_neg_reflected, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul, ← oprlNormSq_def]

/-- Reflection `x ↦ -x` preserves `IsMonicOPRL`, sending `P` to `reflectedMonicPoly P`. -/
theorem isMonicOPRL_map_neg {γ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOPRL γ P) :
    IsMonicOPRL (γ.map Neg.neg) (reflectedMonicPoly P) where
  monic n := by
    obtain ⟨hdeg, hcn⟩ := reflectedMonicPoly_natDegree_and_coeff hP n
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn]
  natDegree n := (reflectedMonicPoly_natDegree_and_coeff hP n).1
  integrable f g := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ f.eval x * g.eval x) (γ.map Neg.neg) :=
      (f.continuous.mul g.continuous).aestronglyMeasurable
    rw [integrable_map_measure hsm continuous_neg.aemeasurable]
    exact (hP.integrable (f.comp (-X)) (g.comp (-X))).congr (Filter.Eventually.of_forall fun x ↦ by
      simp)
  normSq_pos n := by
    rw [← oprlNormSq_def, oprlNormSq_map_neg, oprlNormSq_def]
    exact hP.normSq_pos n
  orthog m n hmn := by
    rw [realPolyInner_map_neg_reflected, hP.orthog m n hmn, mul_zero]

/-- Reflection `x ↦ -x` leaves `oprlRecA` invariant. -/
theorem oprlRecA_map_neg (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecA (γ.map Neg.neg) (reflectedMonicPoly P) n = oprlRecA γ P n := by
  simp only [oprlRecA_def, oprlNormSq_map_neg]

/-- Reflection `x ↦ -x` negates `oprlRecB`. -/
theorem oprlRecB_map_neg (γ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    oprlRecB (γ.map Neg.neg) (reflectedMonicPoly P) n = -oprlRecB γ P n := by
  rcases n with _ | m
  · simp
  · simp only [oprlRecB_succ, oprlNormSq_map_neg]
    rw [realPolyInner_def]
    have hsm : AEStronglyMeasurable
        (fun x : ℝ ↦ (X * reflectedMonicPoly P m).eval x * (reflectedMonicPoly P m).eval x)
        (γ.map Neg.neg) :=
      ((X * reflectedMonicPoly P m).continuous.mul
        (reflectedMonicPoly P m).continuous).aestronglyMeasurable
    rw [integral_map continuous_neg.aemeasurable hsm]
    have hfactor : ∀ x : ℝ,
        (X * reflectedMonicPoly P m).eval (-x) * (reflectedMonicPoly P m).eval (-x) =
          -((X * P m).eval x * (P m).eval x) := fun x ↦ by
      simp only [eval_mul, eval_X, eval_reflectedMonicPoly, neg_neg]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        -x * ((-1 : ℝ) ^ m * (P m).eval x) * ((-1 : ℝ) ^ m * (P m).eval x)
          = -(((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (x * (P m).eval x * (P m).eval x)) := by ring
        _ = -(x * (P m).eval x * (P m).eval x) := by rw [hsq, one_mul]
    simp_rw [hfactor]
    rw [integral_neg, ← realPolyInner_def, neg_div]

/-- The Szegő mapping commutes with rotation by `π` on `Circle` and reflection on `ℝ`. -/
theorem szegoMap_map_neg (μ : Measure Circle) :
    szegoMap (μ.map Neg.neg) = (szegoMap μ).map Neg.neg := by
  rw [szegoMap_def, szegoMap_def,
    Measure.map_map continuous_szegoProj.measurable continuous_neg.measurable,
    Measure.map_map continuous_neg.measurable continuous_szegoProj.measurable]
  congr 1; ext z; simp [szegoProj_def]

/-- Linear scaling on `ℝ` commutes with reflection `x ↦ -x`. -/
theorem realScaleMeasure_map_neg (γ : Measure ℝ) (y : ℝ) :
    realScaleMeasure (γ.map Neg.neg) y = (realScaleMeasure γ y).map Neg.neg := by
  have hm : Measurable (fun x : ℝ ↦ (y / 2) * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [realScaleMeasure_def, realScaleMeasure_def,
    Measure.map_map hm continuous_neg.measurable,
    Measure.map_map continuous_neg.measurable hm]
  congr 1; ext x; simp [mul_neg]

/-! ### Part 4: Cutoff Choice Ensuring `a₀ n ≤ 1` for All `n` -/

/-- For every `0 < y < 2`, there exists a cutoff `k₀ ≥ 1` such that the model sequence
`τ := modelTau (tauInfty y) k₀` and its two-periodic Verblunsky lift `α := twoPeriodicVerblunsky τ`
satisfy `|τ k| < 1`, `τ k < 0`, `τ k = tauInfty y - 1 / √k` for `k ≥ k₀`, monotonicity
`τ k ≤ τ (k + 1)`, and the global bound `(2 / y) √(geronimusRecASq α n) ≤ 1` for all `n : ℕ`. -/
theorem exists_cutoff_modelTau_recA_le_one {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      let τ := modelTau (tauInfty y) k₀
      let α := twoPeriodicVerblunsky τ
      (∀ k, |τ k| < 1 ∧ τ k < 0) ∧
      (∀ k ≥ k₀, τ k = tauInfty y - 1 / Real.sqrt (k : ℝ)) ∧
      (∀ k, τ k ≤ τ (k + 1)) ∧
      (∀ n, (2 / y) * Real.sqrt (geronimusRecASq α n) ≤ 1) := by
  obtain ⟨hτInf, hτInf_sq⟩ := tauInfty_bounds_and_sq hy0 hy2
  let τInf : ℝ := tauInfty y
  let t : ℝ := 1 + τInf
  have ht_pos : 0 < t := by dsimp [t, τInf]; linarith [hτInf.1]
  have ht_lt1 : t < 1 := by dsimp [t, τInf]; linarith [hτInf.2]
  let k₀ : ℕ := Nat.floor (1 / t ^ 2) + 1
  have hk₀_ge1 : 1 ≤ k₀ := Nat.le_add_left 1 _
  have hk₀_gt : 1 / t ^ 2 < (k₀ : ℝ) := by
    dsimp [k₀]; push_cast; exact Nat.lt_floor_add_one (1 / t ^ 2)
  have hk₀_sqrt : 1 / t < Real.sqrt (k₀ : ℝ) := by
    have hsq : (1 / t) ^ 2 < (Real.sqrt (k₀ : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k₀)]; exact hk₀_gt
    nlinarith [Real.sqrt_nonneg (k₀ : ℝ), show 0 ≤ 1 / t by positivity]
  have hk₀_le : (k₀ : ℝ) ≤ 4 / t ^ 4 := by
    have hfl : (Nat.floor (1 / t ^ 2) : ℝ) ≤ 1 / t ^ 2 := Nat.floor_le (by positivity)
    have hcast : (k₀ : ℝ) = (Nat.floor (1 / t ^ 2) : ℝ) + 1 := by dsimp [k₀]; push_cast; rfl
    have hmul : (1 / t ^ 2 + 1) * t ^ 4 ≤ 4 := by
      have h1 : (1 / t ^ 2 + 1) * t ^ 4 = t ^ 2 + t ^ 4 := by field_simp [ht_pos.ne']
      rw [h1]; nlinarith
    have hbound : 1 / t ^ 2 + 1 ≤ 4 / t ^ 4 := (le_div_iff₀ (by positivity : 0 < t ^ 4)).mpr hmul
    linarith
  refine ⟨k₀, hk₀_ge1, abs_modelTau_lt_one hτInf hk₀_sqrt, fun k hk ↦ modelTau_of_ge τInf hk,
    ?_, ?_⟩
  · intro k
    simp only [modelTau_def]
    have hpos : 0 < Real.sqrt ((max k₀ k : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_left k₀ k)))
    have hle : Real.sqrt ((max k₀ k : ℕ) : ℝ) ≤ Real.sqrt ((max k₀ (k + 1) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (max_le_max_left k₀ (Nat.le_succ k)))
    linarith [one_div_le_one_div_of_le hpos hle]
  · intro n
    let τ := modelTau τInf k₀
    let α := twoPeriodicVerblunsky τ
    have hASq_le : geronimusRecASq α n ≤ (y / 2) ^ 2 := by
      rw [← hτInf_sq]
      rcases n with _ | m
      · rw [geronimusRecASq_zero_of_twoPeriodic (twoPeriodicVerblunsky_even τ)
          (twoPeriodicVerblunsky_odd τ)]
        have hτ0 : τ 0 = τInf - 1 / Real.sqrt (k₀ : ℝ) := by simp [τ, modelTau_def]
        rw [hτ0]
        have hsk_pos : 0 < Real.sqrt (k₀ : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        have hsk_le : Real.sqrt (k₀ : ℝ) ≤ 2 / t ^ 2 := by
          have hsq : Real.sqrt (k₀ : ℝ) ^ 2 ≤ (2 / t ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg k₀), div_pow, ← pow_mul]
            simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hk₀_le
          nlinarith [show 0 ≤ 2 / t ^ 2 by positivity]
        have hinv : t ^ 2 / 2 ≤ 1 / Real.sqrt (k₀ : ℝ) := by
          rw [div_le_div_iff₀ two_pos hsk_pos, one_mul]
          linarith [(le_div_iff₀ (by positivity : 0 < t ^ 2)).mp hsk_le]
        have hid : 1 - τInf ^ 2 = (2 - t) * t := by dsimp [t]; ring
        have h1 : 1 + (τInf - 1 / Real.sqrt (k₀ : ℝ)) = t - 1 / Real.sqrt (k₀ : ℝ) := by
          dsimp [t]; ring
        rw [hid, h1]; linarith
      · rw [geronimusRecASq_succ_of_twoPeriodic (twoPeriodicVerblunsky_even τ)
          (twoPeriodicVerblunsky_odd τ) m]
        let δ₁ : ℝ := 1 / Real.sqrt ((max k₀ m : ℕ) : ℝ)
        let δ₂ : ℝ := 1 / Real.sqrt ((max k₀ (m + 1) : ℕ) : ℝ)
        have hδ₁_pos : 0 < δ₁ :=
          one_div_pos.mpr (Real.sqrt_pos.mpr
            (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_left k₀ m))))
        have hδ₂_pos : 0 < δ₂ :=
          one_div_pos.mpr (Real.sqrt_pos.mpr
            (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_left k₀ (m + 1)))))
        have hident :
            (1 - τ m) * (1 + τ (m + 1)) - (1 - τInf ^ 2) =
              (δ₁ - δ₂) * t + 2 * τInf * δ₂ - δ₁ * δ₂ := by
          dsimp [τ, t, δ₁, δ₂]
          rw [modelTau_def τInf k₀ m, modelTau_def τInf k₀ (m + 1)]
          ring
        have hdiff_le : (δ₁ - δ₂) * t ≤ δ₁ * δ₂ := by
          rcases le_or_gt (m + 1) k₀ with hm_le | hm_gt
          · have hδeq : δ₁ = δ₂ := by
              dsimp [δ₁, δ₂]; rw [max_eq_left (by omega), max_eq_left hm_le]
            rw [hδeq, sub_self, zero_mul]; positivity
          · have hmk₀ : k₀ ≤ m := by omega
            have hm1 : 1 ≤ m := le_trans hk₀_ge1 hmk₀
            have hsm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
            have hsm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
            have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
              Real.sqrt_pos.mpr (by positivity)
            have hsub_sqrt : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) ≤ 1 := by
              have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
                rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
              have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
              nlinarith
            have hδ_diff : δ₁ - δ₂ ≤ δ₁ * δ₂ := by
              dsimp [δ₁, δ₂]
              rw [max_eq_right hmk₀, max_eq_right (by omega)]
              have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
              have hrewrite :
                  1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
                    (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
                      (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
                field_simp [hsm_pos.ne', hsm1_pos.ne']
              rw [hrewrite, show (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) =
                1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) by ring]
              exact div_le_div_of_nonneg_right hsub_sqrt hden_pos.le
            have hδ_nonneg : 0 ≤ δ₁ - δ₂ := by
              dsimp [δ₁, δ₂]
              rw [max_eq_right hmk₀, max_eq_right (by omega)]
              linarith [one_div_le_one_div_of_le hsm_pos
                (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ m)))]
            nlinarith
        have hneg : 2 * τInf * δ₂ ≤ 0 := by nlinarith [hτInf.2]
        linarith
    have hsqrt : Real.sqrt (geronimusRecASq α n) ≤ y / 2 := by
      have := Real.sqrt_le_sqrt hASq_le
      rwa [Real.sqrt_sq (by positivity : 0 ≤ y / 2)] at this
    calc
      (2 / y) * Real.sqrt (geronimusRecASq α n)
        ≤ (2 / y) * (y / 2) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 1 := by field_simp [hy0.ne']

/-- **Counterexample to the Literal `+` Sign in `a_{N+1}(dγ_y)² - a_N(dγ_y)²`
(`article_1_.tex:303`)**:
Under the paper's standing assumptions (`τInf = -1 / 2 ∈ (-1, 0)`, `|τ j| < 1`, `τ j < 0`,
`τ m = τInf - 1 / √m` for `m ≥ m₀`, monotone increasing, and `α = twoPeriodicVerblunsky τ`),
writing `geronimusRecASq α k = a_{k+1}²`, the literal identity with
`+ (1 + τ_{N-1})(τ_{N-1} - τ_{N-2})` at `article_1_.tex:303` fails (here at `m₀ = 9`, `n = 10`,
i.e., `N = n + 1 = 11`), because the true difference has `- (1 + τ_n)(τ_n - τ_{n-1})`
(`geronimusRecASq_sub_of_twoPeriodic`) and `(1 + τ 10) * (τ 10 - τ 9) > 0`. -/
theorem exists_counterexample_recASq_sub_sign :
    ∃ (τ : ℕ → ℝ) (τInf : ℝ) (m₀ n : ℕ),
      (-1 < τInf ∧ τInf < 0) ∧
      (∀ j, |τ j| < 1 ∧ τ j < 0) ∧
      (1 ≤ m₀ ∧ ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) ∧
      (∀ j, τ j ≤ τ (j + 1)) ∧
      2 ≤ n ∧
      geronimusRecASq (twoPeriodicVerblunsky τ) (n + 1) -
          geronimusRecASq (twoPeriodicVerblunsky τ) n ≠
        (1 - τ n) * (τ (n + 1) - τ n) + (1 + τ n) * (τ n - τ (n - 1)) := by
  let τInf : ℝ := -1 / 2
  have hτInf : -1 < τInf ∧ τInf < 0 := by dsimp [τInf]; norm_num
  have hk9 : 1 / (1 + τInf) < Real.sqrt ((9 : ℕ) : ℝ) := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [τInf]; rw [h9]; norm_num
  let τ : ℕ → ℝ := modelTau τInf 9
  have hτ_all : ∀ j, |τ j| < 1 ∧ τ j < 0 := abs_modelTau_lt_one hτInf hk9
  have hτ_eq : ∀ m ≥ 9, τ m = τInf - 1 / Real.sqrt (m : ℝ) := fun m hm ↦ modelTau_of_ge τInf hm
  have hτ_mono : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ by
    simp only [τ, modelTau_def]
    have hpos : 0 < Real.sqrt ((max 9 j : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_left 9 j)))
    have hle : Real.sqrt ((max 9 j : ℕ) : ℝ) ≤ Real.sqrt ((max 9 (j + 1) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (max_le_max_left 9 (Nat.le_succ j)))
    linarith [one_div_le_one_div_of_le hpos hle]
  refine ⟨τ, τInf, 9, 10, hτInf, hτ_all, ⟨by decide, hτ_eq⟩, hτ_mono, by decide, ?_⟩
  intro heq
  have htrue := geronimusRecASq_sub_of_twoPeriodic
    (twoPeriodicVerblunsky_even τ) (twoPeriodicVerblunsky_odd τ) 9
  have hzero : (1 + τ 10) * (τ 10 - τ 9) = 0 := by
    have h9_10 : (10 : ℕ) - 1 = 9 := rfl
    rw [h9_10] at heq
    linarith
  have h1_pos : 0 < 1 + τ 10 := by linarith [(abs_lt.mp (hτ_all 10).1).1]
  have hdiff_pos : 0 < τ 10 - τ 9 := by
    rw [hτ_eq 10 (by decide), hτ_eq 9 (by decide)]
    have hs9 : 0 < Real.sqrt ((9 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs_lt : Real.sqrt ((9 : ℕ) : ℝ) < Real.sqrt ((10 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hinv : 1 / Real.sqrt ((10 : ℕ) : ℝ) < 1 / Real.sqrt ((9 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt hs9 hs_lt
    linarith
  nlinarith

end Papers.arxiv_1009_1631
