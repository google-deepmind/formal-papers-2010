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

public import Papers.arxiv_1004_0665.FusionSubfactors
public import Papers.arxiv_1004_0665.FirstBound
public import Papers.arxiv_1004_0665.FinalReduction
public import Papers.arxiv_1004_0665.DiscreteTrace
public import Papers.arxiv_1004_0665.LoxtonClosed
public import Papers.arxiv_1004_0665.GraphGalois
public import Papers.arxiv_1004_0665.GraphExamples
public import Papers.arxiv_1004_0665.GraphHeights
public import Papers.arxiv_1004_0665.OstrikAppendix

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum

/-!
# Main Theorems of Calegari–Morrison–Snyder (`arXiv:1004.0665v2`)

This module combines the conductor reduction (Theorem 5.0.13), the final $p = 5$ reduction
(Section 8), the Kronecker cosine classification (Example 2.0.4), the fusion-category and
subfactor bridges (Section 3), and the graph Galois/height theorems (Sections 10–11) to prove all
headline theorems of Section 1 completely unconditionally under standard Lean axioms:

- **Theorem 1.0.5** (`theorem_main`, `theorem_main_strong`, `theorem_1_0_5_main_stmt`):
  Complete classification of real cyclotomic integers $\beta$ with $\mathrm{house}(\beta) < 76/33$.
- **Theorem 1.0.1** (`theorem_fusion_unconditional`): Classification of Frobenius–Perron dimensions
  in $(2, 76/33]$ for objects of fusion categories satisfying `ENOCyclotomic`.
- **Theorem 1.0.3** (`theorem_graphs`): For any connected finite graph $\Gamma$ with base vertex
  $v$, for all sufficiently large $m$ either $\Gamma_m$ is $A_n$ or $D_n$ or $\Gamma_m$ cannot be
  the principal graph of a finite-depth subfactor satisfying `ENOCyclotomic` with index
  $\rho(\Gamma_m)^2$.
- **Theorem 1.0.8** (`theorem_submain_unconditional`, `theorem_submain_arith_unconditional`):
  Finite-depth subfactors of index in $(4, 4 + 10/33)$ have index $3 + 2\cos(2\pi/7)$ or
  $(5 + \sqrt{13})/2$.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Real Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Complex Matrix PaperLib.CategoryTheory SimpleGraph TauCeti

universe u v w

namespace Papers.arxiv_1004_0665

/-! ### 1. Exact Houses of the Five Exceptional Real Cyclotomic Integers -/

private lemma house_exc1 : house (exc1 : ℂ) = exc1 := by
  have h1 : (exc1 : ℂ) = gamma7b := gamma7b_eq_exc1.symm
  have hci : IsCyclotomicInt (exc1 : ℂ) := by
    rw [h1, gamma7b_def]
    have h84 := isRootOfUnity_zeta (by norm_num : 0 < 84)
    exact (((IsCyclotomicInt.of_isRootOfUnity (h84.zpow (-9))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow (-7)))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow 3))).add
      (IsCyclotomicInt.of_isRootOfUnity (h84.zpow 27))
  have hpos : 0 ≤ exc1 := by rw [exc1_def]; positivity
  refine le_antisymm ?_ ?_
  · rw [house_le_iff hci.isAlgebraic]
    intro z hz
    -- `z` is a root of `P(X) = X^4 - 5 X^2 + 1 = (X^2 - (5 + √21)/2)(X^2 - (5 - √21)/2)`
    let P : Polynomial ℚ := Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 1
    have hP0 : Polynomial.aeval (exc1 : ℂ) P = 0 := by
      simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
      rw [exc1_def]; push_cast
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have h34 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
      have h74 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 4 = 49 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h7]; norm_num
      have h32 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h3]
      have h72 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 3 = 7 * (Real.sqrt 7 : ℂ) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, h7]
      ring_nf
      rw [h34, h74, h32, h72, h3, h7]; ring
    have hPz : Polynomial.aeval z P = 0 := by
      obtain ⟨q, hq⟩ := minpoly.dvd ℚ (exc1 : ℂ) hP0
      have hz0 : Polynomial.aeval z (minpoly ℚ (exc1 : ℂ)) = 0 :=
        (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hci.isAlgebraic.isIntegral)).mp hz
      rw [hq, map_mul, hz0, zero_mul]
    simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X] at hPz
    have hfac : (z ^ 2 - (((5 + Real.sqrt 21) / 2 : ℝ) : ℂ)) *
        (z ^ 2 - (((5 - Real.sqrt 21) / 2 : ℝ) : ℂ)) = 0 := by
      have h21 : ((Real.sqrt 21 : ℝ) : ℂ) ^ 2 = 21 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      push_cast
      linear_combination hPz - (1 / 4 : ℂ) * h21
    have hsq_eq : exc1 ^ 2 = (5 + Real.sqrt 21) / 2 := by
      rw [exc1_def]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have h21 : Real.sqrt 3 * Real.sqrt 7 = Real.sqrt 21 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · have hzsq : z ^ 2 = (((5 + Real.sqrt 21) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hz1
      have hnsq : ‖z‖ ^ 2 = (5 + Real.sqrt 21) / 2 := by
        rw [← norm_pow, hzsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg z]
    · have hzsq : z ^ 2 = (((5 - Real.sqrt 21) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hz2
      have h21_lt : Real.sqrt 21 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hnsq : ‖z‖ ^ 2 = (5 - Real.sqrt 21) / 2 := by
        rw [← norm_pow, hzsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h21 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
      nlinarith [norm_nonneg z]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

private lemma house_exc2 : house (exc2 : ℂ) = exc2 := by
  have hci : IsCyclotomicInt (exc2 : ℂ) := by
    have h := exc2_mem_CF420
    have hint : IsIntegral ℤ (exc2 : ℂ) := by
      refine ⟨Polynomial.X ^ 2 - 5, Polynomial.monic_X_pow_sub_C 5 (by norm_num), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat, exc2_def]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact isCyclotomicInt_iff.mpr ⟨hint, 420, by norm_num, h⟩
  have hpos : 0 ≤ exc2 := by rw [exc2_def]; positivity
  refine le_antisymm ?_ ?_
  · rw [house_le_iff hci.isAlgebraic]
    intro z hz
    let P : Polynomial ℚ := Polynomial.X ^ 2 - 5
    have hP0 : Polynomial.aeval (exc2 : ℂ) P = 0 := by
      simp only [P, map_sub, map_pow, map_ofNat, Polynomial.aeval_X, exc2_def]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ (exc2 : ℂ) hP0
    have hz0 : Polynomial.aeval z (minpoly ℚ (exc2 : ℂ)) = 0 :=
      (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hci.isAlgebraic.isIntegral)).mp hz
    have hPz : Polynomial.aeval z P = 0 := by rw [hq, map_mul, hz0, zero_mul]
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hPz
    have hnsq : ‖z‖ ^ 2 = 5 := by
      rw [← norm_pow, sub_eq_zero.mp hPz]; norm_num
    rw [exc2_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5, norm_nonneg z]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

private lemma house_exc3 : house (exc3 : ℂ) = exc3 := by
  have heq : (exc3 : ℂ) = 1 + zeta 7 + (zeta 7)⁻¹ := by
    rw [exc3_def, add_assoc, show zeta 7 = zeta 7 ^ 1 from (pow_one _).symm,
      zeta_pow_add_inv (by norm_num : 0 < 7) 1]
    norm_cast; ring_nf
  have hci : IsCyclotomicInt (exc3 : ℂ) := by
    rw [heq]
    exact (IsCyclotomicInt.one.add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 7)))).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta (by norm_num : 0 < 7)).inv)
  have hmem7 : (exc3 : ℂ) ∈ Complex.cyclotomicIntermediateField 7 := by
    rw [heq]
    exact (Complex.cyclotomicIntermediateField 7).add_mem
      ((Complex.cyclotomicIntermediateField 7).add_mem
        (Complex.cyclotomicIntermediateField 7).one_mem
        (zeta_mem_cyclotomicIntermediateField (N := 7)))
      ((Complex.cyclotomicIntermediateField 7).inv_mem
        (zeta_mem_cyclotomicIntermediateField (N := 7)))
  have hpos : 0 ≤ exc3 := by
    rw [exc3_def]
    have : 0 < Real.cos (2 * Real.pi / 7) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  refine le_antisymm ?_ ?_
  · rw [house_eq_sup_cyclotomic (n := 7) hmem7, Finset.sup'_le_iff]
    intro u _
    have hmap : Complex.cyclotomicRingHom 7 u (exc3 : ℂ) =
        ((1 + 2 * Real.cos (2 * Real.pi * ((u : ZMod 7).val : ℝ) / 7) : ℝ) : ℂ) := by
      rw [heq, map_add, map_add, map_one, map_inv₀,
        show zeta 7 = zeta 7 ^ 1 from (pow_one _).symm,
        cyclotomicRingHom_zeta_pow, mul_one, Nat.mod_eq_of_lt (ZMod.val_lt _),
        add_assoc, zeta_pow_add_inv (by norm_num : 0 < 7)]
      push_cast; ring
    rw [hmap, Complex.norm_real, Real.norm_eq_abs, exc3_def]
    have hne0 : (u : ZMod 7).val ≠ 0 := by
      intro h0
      have hu0 : (u : ZMod 7) = 0 := by rw [← ZMod.natCast_zmod_val (u : ZMod 7), h0]; simp
      have hmul : (u : ZMod 7) * (u⁻¹ : (ZMod 7)ˣ) = 1 := u.mul_inv
      rw [hu0, zero_mul] at hmul
      exact absurd (congrArg ZMod.val hmul) (by decide)
    have hlt7 : (u : ZMod 7).val < 7 := ZMod.val_lt _
    have hcos_pos : 0 < Real.cos (2 * Real.pi / 7) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lb : (0.5 : ℝ) < Real.cos (2 * Real.pi / 7) := by
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hsq : (2 * Real.pi / 7) ^ 2 < (0.9 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 7)]
    have hval : (u : ZMod 7).val = 1 ∨ (u : ZMod 7).val = 2 ∨ (u : ZMod 7).val = 3 ∨
        (u : ZMod 7).val = 4 ∨ (u : ZMod 7).val = 5 ∨ (u : ZMod 7).val = 6 := by omega
    rcases hval with h | h | h | h | h | h <;> rw [h] <;> push_cast
    · rw [show 2 * Real.pi * 1 / 7 = 2 * Real.pi / 7 by ring, abs_of_nonneg (by linarith)]
    · rw [show 2 * Real.pi * 2 / 7 = 4 * Real.pi / 7 by ring]
      have hneg : Real.cos (4 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (4 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 3 / 7 = 6 * Real.pi / 7 by ring]
      have hneg : Real.cos (6 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (6 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 4 / 7 = -(6 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      have hneg : Real.cos (6 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (6 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 5 / 7 = -(4 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      have hneg : Real.cos (4 * Real.pi / 7) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hge : -1 ≤ Real.cos (4 * Real.pi / 7) := Real.neg_one_le_cos _
      rw [abs_le]; constructor <;> linarith
    · rw [show 2 * Real.pi * 6 / 7 = -(2 * Real.pi / 7) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, abs_of_nonneg (by linarith)]
  · have hself := self_norm_le_house hci.isAlgebraic
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hself

private lemma house_mem_exceptionalSmallHouses_of_corrUsefulExc {β : ℂ} (hβ : IsCyclotomicInt β)
    (he : CorrUsefulExc β) : house β ∈ exceptionalSmallHouses := by
  rw [corrUsefulExc_iff] at he
  simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases he with (h1 | h1) | (h2 | h2) | (h3 | h3) | (h4 | h4)
  · left; rw [house_eq_of_isGaloisConjugate h1, house_exc1, exc1_def]; ring
  · left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h1, house_exc1, exc1_def]; ring
  · right; left; rw [house_eq_of_isGaloisConjugate h2, house_exc2, exc2_def]
  · right; left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h2, house_exc2, exc2_def]
  · right; right; left; rw [house_eq_of_isGaloisConjugate h3, house_exc3, exc3_def]
  · right; right; left; rw [← house_neg hβ, house_eq_of_isGaloisConjugate h3, house_exc3, exc3_def]
  · right; right; right; left; rw [house_eq_of_isGaloisConjugate h4, house_exc4, exc4_def]
  · right; right; right; left
    rw [← house_neg hβ, house_eq_of_isGaloisConjugate h4, house_exc4, exc4_def]

/-! ### 2. Main Arithmetic Classification: Theorem 1.0.5 (`theorem_main`) -/

/-- **Theorem 1.0.5 (`theorem:main`, sharp conjugacy form)**:
If $\beta$ is a real cyclotomic integer with $\mathrm{house}(\beta) < 76/33$, then either:
1. $\mathrm{house}(\beta) \le 2$ (with $\mathscr{N}(\beta) \le 2$), or
2. $\pm\beta$ is Galois conjugate over $\mathbb{Q}$ to one of the five exceptional numbers
   $(\sqrt{3} + \sqrt{7})/2$, $\sqrt{5}$, $1 + 2\cos(2\pi/7)$, $(1 + \sqrt{5})/\sqrt{2}$, or
   $(1 + \sqrt{13})/2$. -/
theorem theorem_main_strong {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : β.im = 0)
    (hhouse : house β < 76 / 33) :
    house β ≤ 2 ∨
    CorrUsefulExc β ∨
    IsGaloisConjugate β (((1 + Real.sqrt 13) / 2 : ℝ) : ℂ) ∨
    IsGaloisConjugate (-β) (((1 + Real.sqrt 13) / 2 : ℝ) : ℂ) := by
  obtain ⟨n, hn, hmem⟩ := hβ.exists_mem_cyclotomic
  have : NeZero n := ⟨hn.ne'⟩
  have htot : IsTotallyReal β := isTotallyReal_of_mem_cyclotomic_of_im_zero hmem hreal
  by_cases hle2 : numRoots β ≤ 2
  · left
    exact (house_le_numRoots hβ).trans (by exact_mod_cast hle2)
  have h3 : 3 ≤ numRoots β := by omega
  rcases theorem_firstbound_strong hβ htot hhouse h3 with h13 | h4 | h420
  · exact Or.inr (Or.inr h13)
  · right; left; rw [corrUsefulExc_iff]; exact Or.inr (Or.inr (Or.inr h4))
  · rcases theorem_final_reduction hβ htot h420 hhouse with hle2' | hexc
    · omega
    · exact Or.inr (Or.inl hexc)

/-- Proof of `FusionSubfactors.Theorem105MainStmt`: every real cyclotomic integer $\beta$ with
$2 < \mathrm{house}(\beta) < 76/33$ satisfies
$\mathrm{house}(\beta) \in \mathrm{exceptionalSmallHouses}$. -/
theorem theorem_1_0_5_main_stmt : Theorem105MainStmt := by
  intro β hβ hreal hgt hlt
  rcases theorem_main_strong hβ hreal hlt with hle2 | hexc | h13 | h13n
  · linarith
  · exact house_mem_exceptionalSmallHouses_of_corrUsefulExc hβ hexc
  · simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
    right; right; right; right
    rw [house_eq_of_isGaloisConjugate h13, house_alpha13]
  · simp only [exceptionalSmallHouses, Set.mem_insert_iff, Set.mem_singleton_iff]
    right; right; right; right
    rw [← house_neg hβ, house_eq_of_isGaloisConjugate h13n, house_alpha13]

/-- **Theorem 1.0.5 (`theorem:main`, complete sharp statement)**:
If $\beta$ is a real cyclotomic integer with $\mathrm{house}(\beta) < 76/33$, then either:
- $\mathrm{house}(\beta) = 2$ (boundary case, e.g. $\beta = 2$), or
- $\mathrm{house}(\beta) = 2\cos(\pi/n)$ for some integer $n \ge 2$, or
- $\mathrm{house}(\beta) \in \{(\sqrt{7}+\sqrt{3})/2, \sqrt{5}, 1+2\cos(2\pi/7),
  (1+\sqrt{5})/\sqrt{2}, (1+\sqrt{13})/2\}$. -/
theorem theorem_main {β : ℂ} (hβ : IsCyclotomicInt β) (hreal : β.im = 0)
    (hhouse : house β < 76 / 33) :
    house β = 2 ∨
    (∃ n : ℕ, 2 ≤ n ∧ house β = 2 * Real.cos (Real.pi / n)) ∨
    house β ∈ exceptionalSmallHouses := by
  by_cases hle2 : house β ≤ 2
  · rcases lemma_joe1_arith hβ hreal hle2 with h2 | hcos
    · exact Or.inl h2
    · exact Or.inr (Or.inl hcos)
  · exact Or.inr (Or.inr (theorem_1_0_5_main_stmt β hβ hreal (lt_of_not_ge hle2) hhouse))

/-! ### 3. Unconditional Section 1 Applications (Theorems 1.0.1, 1.0.3, and 1.0.8) -/

/-- **Theorem 1.0.1 (`theorem:fusion`, unconditional)**:
Let $\mathcal{C}$ be a fusion category over $\mathbb{C}$ satisfying `ENOCyclotomic`. If
$X \in \mathcal{C}$ has Frobenius–Perron dimension $2 < \mathrm{FP}(X) \le 76/33$, then
$\mathrm{FP}(X) \in \{(\sqrt{7}+\sqrt{3})/2, \sqrt{5}, 1+2\cos(2\pi/7), (1+\sqrt{5})/\sqrt{2},
(1+\sqrt{13})/2\}$. -/
theorem theorem_fusion_unconditional {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    (hENO : ENOCyclotomic.{u, v, w} C) (X : C)
    (hgt :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      2 < TauCeti.frobeniusPerronDim.{w} ℂ X)
    (hle :
      have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
      have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
      TauCeti.frobeniusPerronDim.{w} ℂ X ≤ 76 / 33) :
    have : Finite (SimpleClasses C) := IsFusionCategory.finiteSimpleClasses (k := ℂ) (C := C)
    have : Simple (𝟙_ C) := IsFusionCategory.simpleUnit (k := ℂ) (C := C)
    TauCeti.frobeniusPerronDim.{w} ℂ X ∈ exceptionalSmallHouses :=
  theorem_fusion theorem_1_0_5_main_stmt hENO X hgt hle

/-- **Theorem 1.0.3 (`theorem:graphs`, unconditional)**:
For any finite connected simple graph $\Gamma$ on $V$ and vertex $v \in V$, there exists
$M \in \mathbb{N}$ such that for all $m \ge M$, either `extendGraph Γ v m` is a Dynkin diagram
$A_n$ or $D_n$, or `extendGraph Γ v m` cannot be the principal graph of any finite-depth subfactor
satisfying `ENOCyclotomic` whose index equals $\rho(\Gamma_m)^2$. -/
theorem theorem_graphs {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ M : ℕ, ∀ m ≥ M,
      IsDynkinAD (extendGraph Γ v m) ∨
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
        [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
        [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
        [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
        (_ : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C),
        (extendGraph Γ v m).adjSpectralRadius ^ 2 ≠ D.index := by
  obtain ⟨M, hM⟩ := theorem_galois2 Γ hΓ v
  refine ⟨M, theorem_graphs_of_galoisintro (fun m hm => ?_)⟩
  rcases hM m hm with ⟨hAD, _⟩ | hnonab
  · exact Or.inl hAD
  · exact Or.inr hnonab

/-- **Theorem 1.0.8 (`theorem:submain`, arithmetic form, unconditional)**:
If $\alpha \in \mathbb{R}$ is a cyclotomic integer with $4 < \alpha < 4 + 10/33$ whose Galois
conjugates all lie in $[0, \alpha]$, then $\alpha = 3 + 2\cos(2\pi/7)$ or
$\alpha = (5 + \sqrt{13})/2$. -/
theorem theorem_submain_arith_unconditional {α : ℝ}
    (hcyc : IsCyclotomicInt (α : ℂ))
    (hconj : ∀ w ∈ (minpoly ℚ (α : ℂ)).rootSet ℂ, w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ α)
    (hgt : 4 < α) (hlt : α < 4 + 10 / 33) :
    α = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ α = (5 + Real.sqrt 13) / 2 :=
  theorem_submain_arith theorem_1_0_5_main_stmt hcyc hconj hgt hlt

/-- **Theorem 1.0.8 (`theorem:submain`, subfactor form, unconditional)**:
If $A < B$ is a finite-depth subfactor whose principal even part satisfies `ENOCyclotomic` and
whose index satisfies $4 < [B : A] < 4 + 10/33$, then $[B : A] = 3 + 2\cos(2\pi/7)$ or
$[B : A] = (5 + \sqrt{13})/2$. -/
theorem theorem_submain_unconditional {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w} C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]
    (hENO : ENOCyclotomic.{u, v, w} C) (D : FiniteDepthSubfactorData.{u, v, w} C)
    (hgt : 4 < D.index) (hlt : D.index < 4 + 10 / 33) :
    D.index = 3 + 2 * Real.cos (2 * Real.pi / 7) ∨ D.index = (5 + Real.sqrt 13) / 2 :=
  theorem_submain theorem_1_0_5_main_stmt hENO D hgt hlt

end Papers.arxiv_1004_0665
