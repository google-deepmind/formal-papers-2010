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

public import Papers.arxiv_1004_0665.NormalizedTrace.SquarefreeSmall

/-!
# A prime `p ≥ 11` exactly dividing the conductor: five or six nonzero coefficients

This file continues the case analysis of Section 6 of Calegari, Morrison, Snyder, *Cyclotomic
integers, fusion categories, and subfactors* (arXiv:1004.0665v2), in the setting of
`NormalizedTrace/SquarefreeSmall.lean`: `p ≥ 11` is a prime not dividing `M`,
`β = ∑ i : Fin p, α i * ζ_p ^ i` with `α i ∈ ℚ(ζ_M)` integral and `star (α i) = α (-i)`
(that is, `λ = 0`), and `X` is the number of nonzero `α i`. It treats `X = 5` (Section 6.6) and
`X = 6` (Section 6.7).

## Main results

* `squarefree_conductor_X5`: **Section 6.6**. The case `X = 5` is impossible when
  `6 ≤ numRoots β`, `house β < 76 / 33` and `normTrace β < 23 / 6`.
* `squarefree_conductor_X6_lam0`: **Section 6.7**. If `X = 6`, `house β < 76 / 33` and
  `normTrace β < 23 / 6`, then `p = 13` and `β` or `-β` is Galois conjugate to `(1 + √13) / 2`.
* `sum_normTrace_sub_eq_two_mul_lt`: the double sum of `normTrace (α i - α j)` over the support
  is twice the sum over pairs `i < j`.

## Implementation notes

The private lemmas follow the paper's subdivision: Section 6.6.1 (the outer coefficients are
roots of unity and `normTrace (α 0) ≥ 3 / 2`), Section 6.6.2 (an outer coefficient is not a root
of unity), Section 6.7.1 (all coefficients are roots of unity) and Section 6.7.2 (some
coefficient is not a root of unity).
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex Finset

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Section 6.6: the case `X = 5` -/

/-- If `0 ≤ x * y`, then `|x + y| = |x| + |y|`. -/
lemma abs_add_eq_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rcases le_or_gt 0 x with h1 | h1
  · rcases eq_or_lt_of_le h1 with h0 | h1p
    · rw [← h0]; simp
    · have h2 : 0 ≤ y := by nlinarith
      rw [abs_of_pos h1p, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
  · have h2 : y ≤ 0 := by nlinarith
    rw [abs_of_neg h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]; ring

/-- `numRoots (∑ i ∈ s, α i * ζ_p ^ i) ≤ ∑ i ∈ s, numRoots (α i)`. -/
private lemma numRoots_sum_zeta_le {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ CF M) (s : Finset (Fin p)) :
    numRoots (∑ i ∈ s, α i * zeta p ^ (i : ℕ)) ≤ ∑ i ∈ s, numRoots (α i) := by
  have hζroot : IsRootOfUnity (zeta p) := isRootOfUnity_zeta hp
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  induction s using Finset.induction_on with
  | empty => simp [numRoots_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h1 : IsCyclotomicInt (α x * zeta p ^ (x : ℕ)) :=
      (hci x).mul (.of_isRootOfUnity (hζroot.pow _))
    have h2 : IsCyclotomicInt (∑ i ∈ s, α i * zeta p ^ (i : ℕ)) := by
      clear ih hx
      induction s using Finset.induction_on with
      | empty => simpa using IsCyclotomicInt.zero
      | @insert y t hy iht =>
        rw [Finset.sum_insert hy]
        exact ((hci y).mul (.of_isRootOfUnity (hζroot.pow _))).add iht
    have hnr : numRoots (α x * zeta p ^ (x : ℕ)) = numRoots (α x) := by
      rw [mul_comm]; exact numRoots_mul_rootOfUnity (hci x) (hζroot.pow _)
    have := numRoots_add_le h1 h2; omega

/-- If `A` and `B` are sets of indices in the support of `α` such that `α x ≠ α y` for `x ∈ A`,
`y ∈ B`, then there are at least `2 * |A| * |B|` ordered pairs `(i, j)` in the support with
`α i ≠ α j`. -/
private lemma ordered_pairs_ge_of_sep {p : ℕ} {α : Fin p → ℂ} {A B : Finset (Fin p)}
    (hA : A ⊆ nzFin α) (hB : B ⊆ nzFin α) (hsep : ∀ x ∈ A, ∀ y ∈ B, α x ≠ α y) :
    (2 * (A.card * B.card : ℕ) : ℝ) ≤
      ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact hsep x hxA x hxB rfl
  have hAB : A ∪ B ⊆ nzFin α := Finset.union_subset hA hB
  calc (2 * (A.card * B.card : ℕ) : ℝ)
      = (∑ _i ∈ A, ∑ _j ∈ B, (1 : ℝ)) + (∑ _i ∈ B, ∑ _j ∈ A, (1 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]; ring
    _ ≤ (∑ i ∈ A, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0)) +
        (∑ i ∈ B, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0)) := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun i hi => ?_
          calc ∑ _j ∈ B, (1 : ℝ) = ∑ j ∈ B, (if α i ≠ α j then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [ite_eq_left_iff.mpr (fun hh => (hh (hsep i hi j hj)).elim)]
            _ ≤ ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => by split_ifs <;> norm_num
        · refine Finset.sum_le_sum fun i hi => ?_
          calc ∑ _j ∈ A, (1 : ℝ) = ∑ j ∈ A, (if α i ≠ α j then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [ite_eq_left_iff.mpr (fun hh => (hh (hsep j hj i hi).symm).elim)]
            _ ≤ ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => by split_ifs <;> norm_num
    _ = ∑ i ∈ A ∪ B, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- For algebraic integers `α i ∈ ℚ(ζ_M)`, the sum of `normTrace (α i - α j)` over all ordered
pairs of indices in the support of `α` is twice the sum over the pairs with `i < j`. -/
lemma sum_normTrace_sub_eq_two_mul_lt {p M : ℕ} (hM : 0 < M) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M) :
    ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0),
        ∑ j ∈ Finset.univ.filter (fun i => α i ≠ 0), normTrace (α i - α j) =
      2 * ∑ i ∈ Finset.univ.filter (fun i => α i ≠ 0),
        ∑ j ∈ (Finset.univ.filter (fun i => α i ≠ 0)).filter (i < ·), normTrace (α i - α j) := by
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hcomm : ∀ i j : Fin p, normTrace (α j - α i) = normTrace (α i - α j) := fun i j => by
    rw [show α j - α i = -(α i - α j) by ring, normTrace_neg ((hci i).sub (hci j))]
  have hsplit : ∀ i ∈ nzFin α, ∑ j ∈ nzFin α, normTrace (α i - α j) =
      ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) +
      ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) := fun i hi => by
    have hd : Disjoint ((nzFin α).filter (i < ·)) ((nzFin α).filter (· < i)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      exact lt_asymm (Finset.mem_filter.mp hj1).right (Finset.mem_filter.mp hj2).right
    have hsub : (nzFin α).filter (i < ·) ∪ (nzFin α).filter (· < i) = (nzFin α).erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
        · exact ⟨hlt.ne', hj⟩
        · exact ⟨hlt.ne, hj⟩
      · rintro ⟨hne, hj⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl ⟨hj, hlt⟩
    rw [← Finset.sum_union hd, hsub,
      ← Finset.add_sum_erase (nzFin α) (fun j => normTrace (α i - α j)) hi,
      sub_self, normTrace_zero, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) =
      ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) := by
    have h1 : ∀ i : Fin p, ∑ j ∈ (nzFin α).filter (· < i), normTrace (α i - α j) =
        ∑ j ∈ nzFin α, if j < i then normTrace (α i - α j) else 0 := fun _ => Finset.sum_filter _ _
    have h2 : ∀ i : Fin p, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) =
        ∑ j ∈ nzFin α, if i < j then normTrace (α i - α j) else 0 := fun _ => Finset.sum_filter _ _
    simp_rw [h1, h2]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact hcomm i j
    · rfl
  linarith

/-- Section 6.6.2: in the case `X = 5` with support `{0, ±j₁, ±j₂}`, it is impossible that
`2 ≤ numRoots (α j₁)` (that is, that `α j₁` is not a root of unity). -/
private lemma squarefree_conductor_X5_caseA {p M : ℕ} [NeZero p] (hp : p.Prime) (hp11 : 11 ≤ p)
    (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 5)
    {j₁ j₂ : Fin p} (hj₁0 : j₁ ≠ 0) (hj₂0 : j₂ ≠ 0) (h1p : j₁ ≠ -j₁) (h2p : j₂ ≠ -j₂)
    (h12' : j₁ ≠ j₂) (h12n' : j₁ ≠ -j₂) (hSnz0 : nzFin α = {0, j₁, -j₁, j₂, -j₂})
    (hnum1 : 2 ≤ numRoots (α j₁)) : False := by
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have h0_mem : (0 : Fin p) ∈ nzFin α := by rw [hSnz0]; simp
  have hM0_1 : 1 ≤ normTrace (α 0) :=
    one_le_normTrace_of_ne_zero (hα 0).left (Finset.mem_filter.mp h0_mem).right
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  have hp5_cast : ((p - 5 : ℕ) : ℝ) = (p : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hnj10 : -j₁ ≠ 0 := fun h => hj₁0 (neg_eq_zero.mp h)
  have hnj20 : -j₂ ≠ 0 := fun h => hj₂0 (neg_eq_zero.mp h)
  have hnj1_ne_j2 : -j₁ ≠ j₂ := fun h => h12n' (by rw [← neg_neg j₁, h])
  have hnj1_ne_nj2 : -j₁ ≠ -j₂ := fun h => h12' (neg_injective h)
  have hM1 : 3 / 2 ≤ normTrace (α j₁) := three_halves_le_normTrace_of_two_le_numRoots (hci j₁) hnum1
  have hj₂_mem : j₂ ∈ nzFin α := by rw [hSnz0]; simp
  have hj₂_nz : α j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).right
  have hSM' : ∑ i ∈ nzFin α, normTrace (α i) =
      normTrace (α 0) + 2 * normTrace (α j₁) + 2 * normTrace (α j₂) := by
    rw [hSnz0, Finset.sum_insert (by simp [hj₁0.symm, hnj10.symm, hj₂0.symm, hnj20.symm]),
      Finset.sum_insert (by simp [h1p, h12', h12n']),
      Finset.sum_insert (by simp [hnj1_ne_j2, hnj1_ne_nj2]),
      Finset.sum_pair h2p, ← hstar j₁, ← hstar j₂,
      normTrace_star (hci j₁), normTrace_star (hci j₂)]; ring
  by_cases hnum2 : 2 ≤ numRoots (α j₂)
  · have hM2 : 3 / 2 ≤ normTrace (α j₂) := three_halves_le_normTrace_of_two_le_numRoots (hci j₂)
        hnum2
    have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 7) (D := 0)
      (by linarith) (by
        have : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith)
    rw [hX, hp5_cast, hp1_cast] at hbd; nlinarith
  · have hM2_eq1 : normTrace (α j₂) = 1 := by
      have := numRoots_pos_of_ne_zero (hci j₂) hj₂_nz
      exact normTrace_rootOfUnity ((numRoots_eq_one_iff (hci j₂)).mp (by omega))
    by_cases hnum0 : 2 ≤ numRoots (α 0)
    · have hM0 : 3 / 2 ≤ normTrace (α 0) := three_halves_le_normTrace_of_two_le_numRoots (hci 0)
          hnum0
      have hsep : ∀ x ∈ ({0, j₁, -j₁} : Finset (Fin p)),
          ∀ y ∈ ({j₂, -j₂} : Finset (Fin p)), α x ≠ α y := by
        intro x hx y hy heq
        have hMx : 3 / 2 ≤ normTrace (α x) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hM0
          · exact hM1
          · rw [← hstar j₁, normTrace_star (hci j₁)]; exact hM1
        have hMy : normTrace (α y) = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hM2_eq1
          · rw [← hstar j₂, normTrace_star (hci j₂)]; exact hM2_eq1
        rw [heq] at hMx; linarith
      have hD := ordered_pairs_ge_of_sep (α := α) (A := {0, j₁, -j₁}) (B := {j₂, -j₂})
        (by rw [hSnz0]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp)
        (by rw [hSnz0]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp)
        hsep
      have hcA : ({0, j₁, -j₁} : Finset (Fin p)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hj₁0.symm, hnj10.symm]), Finset.card_pair h1p]
      have hcB : ({j₂, -j₂} : Finset (Fin p)).card = 2 := Finset.card_pair h2p
      rw [hcA, hcB] at hD
      have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 13 / 2) (D := 6)
        (by linarith) (by norm_num at hD ⊢; linarith)
      rw [hX, hp5_cast, hp1_cast] at hbd; nlinarith
    · have h0mem : (0 : Fin p) ∈ nzFin α := by rw [hSnz0]; simp
      have hM0_eq1 : normTrace (α 0) = 1 := by
        have := numRoots_pos_of_ne_zero (hci 0) (Finset.mem_filter.mp h0mem).right
        exact normTrace_rootOfUnity ((numRoots_eq_one_iff (hci 0)).mp (by omega))
      have hsep : ∀ x ∈ ({j₁, -j₁} : Finset (Fin p)),
          ∀ y ∈ ({0, j₂, -j₂} : Finset (Fin p)), α x ≠ α y := by
        intro x hx y hy heq
        have hMx : 3 / 2 ≤ normTrace (α x) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hM1
          · rw [← hstar j₁, normTrace_star (hci j₁)]; exact hM1
        have hMy : normTrace (α y) = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hM0_eq1
          · exact hM2_eq1
          · rw [← hstar j₂, normTrace_star (hci j₂)]; exact hM2_eq1
        rw [heq] at hMx; linarith
      have hD := ordered_pairs_ge_of_sep (α := α) (A := {j₁, -j₁}) (B := {0, j₂, -j₂})
        (by rw [hSnz0]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp)
        (by rw [hSnz0]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp)
        hsep
      have hcA : ({j₁, -j₁} : Finset (Fin p)).card = 2 := Finset.card_pair h1p
      have hcB : ({0, j₂, -j₂} : Finset (Fin p)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hj₂0.symm, hnj20.symm]), Finset.card_pair h2p]
      rw [hcA, hcB] at hD
      have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 6) (D := 6)
        (by linarith) (by norm_num at hD ⊢; linarith)
      rw [hX, hp5_cast, hp1_cast] at hbd; nlinarith

/-- Section 6.6.1 at `p = 11`: the case `X = 5` is impossible when the four coefficients
`α (±i₁)`, `α (±i₂)` are one and the same real root of unity and `normTrace (α 0) ≥ 3 / 2`. -/
private lemma squarefree_conductor_X5_p11_all_eq {M : ℕ} (hM : 0 < M) (hndvd : ¬ 11 ∣ M) {β : ℂ}
    (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33) {α : Fin 11 → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin 11, α i * zeta 11 ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i)) {i₁ i₂ : Fin 11}
    (hi₁0 : i₁ ≠ 0) (hi₂0 : i₂ ≠ 0) (h12 : i₁ ≠ i₂) (h12n : i₁ ≠ -i₂)
    (hsum5 : ∀ {R : Type} [AddCommMonoid R] (f : Fin 11 → R),
      ∑ i ∈ nzFin α, f i = f 0 + f i₁ + f (-i₁) + f i₂ + f (-i₂))
    (hM0 : 3 / 2 ≤ normTrace (α 0)) (h1root : IsRootOfUnity (α i₁))
    (hall : star (α i₁) = α i₁ ∧ α i₂ = α i₁ ∧ star (α i₂) = α i₁) : False := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero (11 * M) := ⟨(mul_pos (by norm_num) hM).ne'⟩
  have hp : Nat.Prime 11 := by decide
  have ha1_pm : α i₁ = 1 ∨ α i₁ = -1 := by
    have hsq : α i₁ * α i₁ = 1 := by
      have hinv := h1root.star_eq_inv; rw [hall.left] at hinv
      calc α i₁ * α i₁ = α i₁ * (α i₁)⁻¹ := congrArg (α i₁ * ·) hinv
        _ = 1 := mul_inv_cancel₀ h1root.ne_zero
    exact sq_eq_one_iff.mp (by rw [sq]; exact hsq)
  set s : ℝ := if α i₁ = 1 then 1 else -1
  have hs_eq : α i₁ = (s : ℂ) := by
    rcases ha1_pm with h | h
    · simp [s, h]
    · simp only [s, h]; norm_num
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have hd_star : star (α 0) = α 0 := by simpa using hstar 0
  obtain ⟨v, hv⟩ := exists_cyclotomicRingHom_norm_sq_ge_normTrace (hα 0).right
  set d' := cHom M v (α 0)
  have hd'_im : d'.im = 0 := by
    have hst : star d' = d' := by
      dsimp only [d', cHom]; rw [cyclotomicRingHom_comm_star v (hα 0).right, hd_star]
    have hst_im := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at hst_im
    linarith
  have hd'_ge : (122 / 100 : ℝ) ≤ |d'.re| := by
    have hd'_sq : 3 / 2 ≤ ‖d'‖ ^ 2 := le_trans hM0 hv
    have hnd : ‖d'‖ = |d'.re| := by rw [← Complex.re_add_im d', hd'_im]; simp
    rw [hnd] at hd'_sq; nlinarith [abs_nonneg d'.re]
  have hS4_conj := exists_conj_S4_p11 hi₁0 hi₂0 h12 h12n
  set S₄ := zeta 11 ^ (i₁ : ℕ) + zeta 11 ^ ((-i₁ : Fin 11) : ℕ) +
            zeta 11 ^ (i₂ : ℕ) + zeta 11 ^ ((-i₂ : Fin 11) : ℕ)
  have hβ_form : β = α 0 + (s : ℂ) * S₄ := by
    rw [hβsum, sum_eq_sum_nzFin]
    -- fold `Finset.univ.filter (fun i => α i ≠ 0)` into `nzFin α`
    change ∑ i ∈ nzFin α, α i * zeta 11 ^ (i : ℕ) = _
    rw [hsum5, ← hstar i₁, ← hstar i₂, hall.right.right, hall.right.left, hall.left, hs_eq]
    simp only [S₄, Fin.val_zero, pow_zero, mul_one]; ring
  have hS4_mem : S₄ ∈ CF 11 := by
    have hz : zeta 11 ∈ CF 11 := zeta_mem_cyclotomicIntermediateField
    exact add_mem (add_mem (add_mem (pow_mem hz _) (pow_mem hz _)) (pow_mem hz _)) (pow_mem hz _)
  have hpick_k : ∃ k : (ZMod 11)ˣ, (135 / 100 : ℝ) + |d'.re| ≤
      |(d' + (s : ℂ) * cHom 11 k S₄).re| := by
    by_cases hsign : 0 ≤ s * d'.re
    · rcases hS4_conj.left with ⟨k, hk⟩
      -- fold `cHom 11 k S₄`
      change (135 / 100 : ℝ) ≤ (cHom 11 k S₄).re at hk
      refine ⟨k, ?_⟩
      have hre : (d' + (s : ℂ) * cHom 11 k S₄).re = d'.re + s * (cHom 11 k S₄).re := by
        simp [Complex.add_re, Complex.mul_re]
      have habsS : |(cHom 11 k S₄).re| = (cHom 11 k S₄).re := abs_of_nonneg (by linarith)
      rw [hre, abs_add_eq_of_mul_nonneg (by
        have : d'.re * (s * (cHom 11 k S₄).re) = (s * d'.re) * (cHom 11 k S₄).re := by ring
        rw [this]; exact mul_nonneg hsign (by linarith)),
        abs_mul, hs_abs, one_mul, habsS]
      linarith
    · rcases hS4_conj.right with ⟨k, hk⟩
      -- fold `cHom 11 k S₄`
      change (cHom 11 k S₄).re ≤ -(135 / 100 : ℝ) at hk
      refine ⟨k, ?_⟩
      have hre : (d' + (s : ℂ) * cHom 11 k S₄).re = d'.re + s * (cHom 11 k S₄).re := by
        simp [Complex.add_re, Complex.mul_re]
      have hneg_sd : s * d'.re < 0 := lt_of_not_ge hsign
      have habsS : |(cHom 11 k S₄).re| = -(cHom 11 k S₄).re := abs_of_nonpos (by linarith)
      rw [hre, abs_add_eq_of_mul_nonneg (by
        have : d'.re * (s * (cHom 11 k S₄).re) = (s * d'.re) * (cHom 11 k S₄).re := by ring
        rw [this]; nlinarith),
        abs_mul, hs_abs, one_mul, habsS]
      linarith
  rcases hpick_k with ⟨k, hk⟩
  set u := (unitsCrtEquiv hp hndvd).symm (k, v)
  have hlr := crt_cyclotomicRingHom_apply_left_right hp hndvd k v (hα 0).right hS4_mem
  have hs_fix : cHom (11 * M) u (s : ℂ) = (s : ℂ) := by simp only [s]; split_ifs <;> simp
  have hconj : cHom (11 * M) u β = d' + (s : ℂ) * cHom 11 k S₄ := by
    rw [hβ_form, map_add, map_mul, hlr.left, hlr.right, hs_fix]
  have hhouse_ge : (135 / 100 : ℝ) + |d'.re| ≤ house β := by
    calc (135 / 100 : ℝ) + |d'.re| ≤ |(cHom (11 * M) u β).re| := by rw [hconj]; exact hk
      _ ≤ ‖cHom (11 * M) u β‖ := Complex.abs_re_le_norm _
      _ ≤ house β := norm_le_house hβ.isAlgebraic
          (cyclotomicRingHom_mem_rootSet u hβ.isAlgebraic)
  linarith

/-- Section 6.6.1 at `p = 11`: the case `X = 5` is impossible when the four coefficients
`α (±i₁)`, `α (±i₂)` are not all equal and all differ from `α 0` (there are then at least `16`
ordered pairs of distinct coefficients). -/
private lemma squarefree_conductor_X5_p11_not_all_eq {M : ℕ} (hM : 0 < M) (hndvd : ¬ 11 ∣ M) {β : ℂ}
    (hMlt : normTrace β < 23 / 6) {α : Fin 11 → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin 11, α i * zeta 11 ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 5)
    {i₁ i₂ : Fin 11} (hi₁0 : i₁ ≠ 0) (hi₂0 : i₂ ≠ 0) (h1pm : i₁ ≠ -i₁) (h2pm : i₂ ≠ -i₂)
    (h12 : i₁ ≠ i₂) (h12n : i₁ ≠ -i₂) (hSnz' : nzFin α = {0, i₁, -i₁, i₂, -i₂})
    (hSM : (11 / 2 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i))
    (h0_sep : ∀ y ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), α 0 ≠ α y)
    (hall : ¬ (star (α i₁) = α i₁ ∧ α i₂ = α i₁ ∧ star (α i₂) = α i₁)) : False := by
  have hp : Nat.Prime 11 := by decide
  have hni1_ne0 : -i₁ ≠ 0 := fun h => hi₁0 (neg_eq_zero.mp h)
  have hni2_ne0 : -i₂ ≠ 0 := fun h => hi₂0 (neg_eq_zero.mp h)
  have hni1_ne_i2 : -i₁ ≠ i₂ := fun h => h12n (by rw [← neg_neg i₁, h])
  have hni1_ne_ni2 : -i₁ ≠ -i₂ := fun h => h12 (neg_injective h)
  have hD16 : (16 : ℝ) ≤
      ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) := by
    have h4 : (8 : ℝ) ≤ ∑ i ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)),
        ∑ j ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α i ≠ α j then (1 : ℝ) else 0) := by
      have hexp4 : ∀ f : Fin 11 → ℝ,
          ∑ i ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), f i =
            f i₁ + f (-i₁) + f i₂ + f (-i₂) := fun f => by
        rw [Finset.sum_insert (by simp [h1pm, h12, h12n]),
          Finset.sum_insert (by simp [hni1_ne_i2, hni1_ne_ni2]), Finset.sum_pair h2pm]; ring
      rw [hexp4]; simp_rw [hexp4, ← hstar i₁, ← hstar i₂]
      set a1 := α i₁; set a2 := α i₂
      have hnn : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
        split_ifs <;> norm_num
      by_cases h1r : star a1 = a1
      · by_cases h2r : star a2 = a2
        · have h12ne : a2 ≠ a1 := fun h => hall ⟨h1r, h, by rw [h2r, h]⟩
          simp only [h1r, h2r, h12ne, h12ne.symm, ne_eq, not_true_eq_false, not_false_eq_true,
            ↓reduceIte]; norm_num
        · have h1 : a1 ≠ a2 := fun h => h2r (by rw [← h, h1r])
          have h2 : a1 ≠ star a2 := fun h => h2r (calc
            star a2 = a1 := h.symm
            _ = star a1 := h1r.symm
            _ = star (star a2) := congrArg star h
            _ = a2 := star_star a2)
          simp only [h1r, h1, h2, h1.symm, h2.symm, h2r, Ne.symm h2r, ne_eq,
            not_false_eq_true, not_true_eq_false, ↓reduceIte]; norm_num
      · by_cases h2eq : a2 = a1 ∨ a2 = star a1
        · rcases h2eq with h | h
          · simp only [h, h1r, Ne.symm h1r, ne_eq,
              not_false_eq_true, not_true_eq_false, ↓reduceIte]; norm_num
          · simp only [h, star_star, h1r, Ne.symm h1r, ne_eq,
              not_false_eq_true, not_true_eq_false, ↓reduceIte]; norm_num
        · push Not at h2eq
          have h1 : a1 ≠ a2 := h2eq.left.symm
          have h2 : a1 ≠ star a2 := fun h => h2eq.right (by rw [h, star_star])
          have h3 : star a1 ≠ a2 := h2eq.right.symm
          have h4' : star a1 ≠ star a2 := fun h => h2eq.left (star_injective h.symm)
          simp only [h1, h2, h3, h4', h1.symm, h2.symm, h3.symm, h4'.symm, ne_eq,
            not_false_eq_true, not_true_eq_false, ↓reduceIte]
          linarith [hnn (¬ a1 = star a1), hnn (¬ star a1 = a1),
            hnn (¬ a2 = star a2), hnn (¬ star a2 = a2)]
    have h0_pairs : (8 : ℝ) =
        (∑ j ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α 0 ≠ α j then (1 : ℝ) else 0)) +
        (∑ i ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α i ≠ α 0 then (1 : ℝ) else 0)) := by
      have hc4 : ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h1pm, h12, h12n]),
          Finset.card_insert_of_notMem (by simp [hni1_ne_i2, hni1_ne_ni2]), Finset.card_pair h2pm]
      rw [Finset.sum_congr rfl fun j hj =>
          ite_eq_left_iff.mpr (fun hh => (hh (h0_sep j hj)).elim),
        Finset.sum_congr rfl fun i hi =>
          ite_eq_left_iff.mpr (fun hh => (hh (h0_sep i hi).symm).elim)]
      simp only [Finset.sum_const, hc4, nsmul_eq_mul, mul_one]; norm_num
    have hsplit0 : ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) =
        (∑ j ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α 0 ≠ α j then (1 : ℝ) else 0)) +
        (∑ i ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α i ≠ α 0 then (1 : ℝ) else 0)) +
        ∑ i ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)),
          ∑ j ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)), (if α i ≠ α j then (1 : ℝ) else 0) := by
      have h0not4 : (0 : Fin 11) ∉ ({i₁, -i₁, i₂, -i₂} : Finset (Fin 11)) := by
        simp [hi₁0.symm, hni1_ne0.symm, hi₂0.symm, hni2_ne0.symm]
      rw [hSnz', Finset.sum_insert h0not4]
      simp only [Finset.sum_insert h0not4, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      rw [Finset.sum_add_distrib]; ring
    linarith
  have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 11 / 2) (D := 8) hSM
    (by linarith)
  rw [hX] at hbd; norm_num at hbd; linarith

/-- **Section 6.6** (`X = 5`). Let `p ≥ 11` be a prime not dividing `M` and let
`β = ∑ i : Fin p, α i * ζ_p ^ i` be a cyclotomic integer with `6 ≤ numRoots β`,
`house β < 76 / 33` and `normTrace β < 23 / 6`, where the `α i` are algebraic integers in
`ℚ(ζ_M)` with `star (α i) = α (-i)`. Then it is impossible that exactly five `α i` are
nonzero. -/
lemma squarefree_conductor_X5 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M)
    {β : ℂ} (hβ : IsCyclotomicInt β) (hnum : 6 ≤ numRoots β) (hhouse : house β < 76 / 33)
    (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 5) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨i₁, i₂, hi₁0, hi₂0, h1pm, h2pm, h12, h12n, hSnz⟩ :=
    exists_zero_two_pairs_of_card_five hp hp2 hstar hX
  have hSnz' : nzFin α = {0, i₁, -i₁, i₂, -i₂} := hSnz
  have hni1_ne0 : -i₁ ≠ 0 := fun h => hi₁0 (neg_eq_zero.mp h)
  have hni2_ne0 : -i₂ ≠ 0 := fun h => hi₂0 (neg_eq_zero.mp h)
  have hni1_ne_i2 : -i₁ ≠ i₂ := fun h => h12n (by rw [← neg_neg i₁, h])
  have hni1_ne_ni2 : -i₁ ≠ -i₂ := fun h => h12 (neg_injective h)
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hsum5 : ∀ {R : Type} [AddCommMonoid R] (f : Fin p → R),
      ∑ i ∈ nzFin α, f i = f 0 + f i₁ + f (-i₁) + f i₂ + f (-i₂) := fun f => by
    rw [hSnz', Finset.sum_insert (by simp [hi₁0.symm, hni1_ne0.symm, hi₂0.symm, hni2_ne0.symm]),
      Finset.sum_insert (by simp [h1pm, h12, h12n]),
      Finset.sum_insert (by simp [hni1_ne_i2, hni1_ne_ni2]), Finset.sum_pair h2pm]
    simp only [← add_assoc]
  have hSM_eq : ∑ i ∈ nzFin α, normTrace (α i) =
      normTrace (α 0) + 2 * normTrace (α i₁) + 2 * normTrace (α i₂) := by
    rw [hsum5, ← hstar i₁, ← hstar i₂, normTrace_star (hci i₁), normTrace_star (hci i₂)]; ring
  have hsome2 : 2 ≤ numRoots (α i₁) ∨ 2 ≤ numRoots (α i₂) ∨ 2 ≤ numRoots (α 0) := by
    by_contra h; push Not at h
    have h5 := numRoots_sum_zeta_le hp.pos hM hα (nzFin α)
    rw [← sum_eq_sum_nzFin, ← hβsum, hsum5, ← hstar i₁, ← hstar i₂,
      numRoots_star (hci i₁), numRoots_star (hci i₂)] at h5
    omega
  by_cases hnum1 : 2 ≤ numRoots (α i₁)
  · exact squarefree_conductor_X5_caseA hp hp11 hM hndvd hMlt hα hβsum hstar hX hi₁0 hi₂0 h1pm h2pm
        h12 h12n
      hSnz' hnum1
  by_cases hnum2 : 2 ≤ numRoots (α i₂)
  · have hSnz_sw : nzFin α = {0, i₂, -i₂, i₁, -i₁} := by
      rw [hSnz']; ext x; simp [or_comm, or_left_comm, or_assoc]
    exact squarefree_conductor_X5_caseA hp hp11 hM hndvd hMlt hα hβsum hstar hX hi₂0 hi₁0 h2pm h1pm
        h12.symm
      (fun h => h12n (by rw [← neg_neg i₁, ← h])) hSnz_sw hnum2
  have hnum0 : 2 ≤ numRoots (α 0) := by rcases hsome2 with h | h | h <;> tauto
  have hM0 : 3 / 2 ≤ normTrace (α 0) := three_halves_le_normTrace_of_two_le_numRoots (hci 0) hnum0
  have hi1_mem : i₁ ∈ nzFin α := by rw [hSnz']; simp
  have hi2_mem : i₂ ∈ nzFin α := by rw [hSnz']; simp
  have h1root : IsRootOfUnity (α i₁) := (numRoots_eq_one_iff (hci i₁)).mp (by
    have := numRoots_pos_of_ne_zero (hci i₁) (Finset.mem_filter.mp hi1_mem).right; omega)
  have h2root : IsRootOfUnity (α i₂) := (numRoots_eq_one_iff (hci i₂)).mp (by
    have := numRoots_pos_of_ne_zero (hci i₂) (Finset.mem_filter.mp hi2_mem).right; omega)
  have hM1_eq1 : normTrace (α i₁) = 1 := normTrace_rootOfUnity h1root
  have hM2_eq1 : normTrace (α i₂) = 1 := normTrace_rootOfUnity h2root
  have h0_sep : ∀ y ∈ ({i₁, -i₁, i₂, -i₂} : Finset (Fin p)), α 0 ≠ α y := by
    intro y hy heq
    have hMy : normTrace (α y) = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hM1_eq1
      · rw [← hstar i₁, normTrace_star (hci i₁)]; exact hM1_eq1
      · exact hM2_eq1
      · rw [← hstar i₂, normTrace_star (hci i₂)]; exact hM2_eq1
    rw [heq] at hM0; linarith
  by_cases hp13 : 13 ≤ p
  · have hD := ordered_pairs_ge_of_sep (α := α) (A := {0}) (B := {i₁, -i₁, i₂, -i₂})
      (by rw [hSnz']; intro x hx; rw [Finset.mem_singleton.mp hx]; simp)
      (by rw [hSnz']; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp)
      (fun x hx y hy => by rw [Finset.mem_singleton.mp hx]; exact h0_sep y hy)
    have hc4 : ({i₁, -i₁, i₂, -i₂} : Finset (Fin p)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h1pm, h12, h12n]),
        Finset.card_insert_of_notMem (by simp [hni1_ne_i2, hni1_ne_ni2]), Finset.card_pair h2pm]
    rw [Finset.card_singleton, hc4] at hD
    have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 11 / 2) (D := 4)
      (by linarith) (by norm_num at hD ⊢; linarith)
    have hp5_cast : ((p - 5 : ℕ) : ℝ) = (p : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hX, hp5_cast, hp1_cast] at hbd
    have hp13R : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    nlinarith
  · have hp_eq11 : p = 11 := by
      have : p = 11 ∨ p = 12 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd hp (by decide)
    subst hp_eq11
    by_cases hall : star (α i₁) = α i₁ ∧ α i₂ = α i₁ ∧ star (α i₂) = α i₁
    · exact squarefree_conductor_X5_p11_all_eq hM hndvd hβ hhouse hα hβsum hstar hi₁0 hi₂0 h12 h12n
        hsum5 hM0 h1root hall
    · exact squarefree_conductor_X5_p11_not_all_eq hM hndvd hMlt hα hβsum hstar hX hi₁0 hi₂0 h1pm
          h2pm
        h12 h12n hSnz' (by linarith) h0_sep hall

/-! ### Section 6.7: the case `X = 6`, `λ = 0` -/

/-- Section 6.7.2: in the case `X = 6` with support `{±i₁, ±i₂, ±i₃}`, it is impossible that some
coefficient has `numRoots ≥ 2` (that is, is not a root of unity). -/
private lemma squarefree_conductor_X6_lam0_subcase_big {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6)
    {i₁ i₂ i₃ : Fin p} (h1pm : i₁ ≠ -i₁) (h2pm : i₂ ≠ -i₂) (h3pm : i₃ ≠ -i₃)
    (hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃})
    (hsum6 : ∀ {R : Type} [AddCommMonoid R] (f : Fin p → R),
      ∑ i ∈ nzFin α, f i = f i₁ + f (-i₁) + f i₂ + f (-i₂) + f i₃ + f (-i₃))
    (hbig : 2 ≤ numRoots (α i₁) ∨ 2 ≤ numRoots (α i₂) ∨ 2 ≤ numRoots (α i₃)) : False := by
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hM_ge1 : ∀ i ∈ nzFin α, 1 ≤ normTrace (α i) := fun i hi =>
    one_le_normTrace_of_ne_zero (hα i).left (Finset.mem_filter.mp hi).right
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  have hp6_cast : ((p - 6 : ℕ) : ℝ) = (p : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  set A := (nzFin α).filter (fun i => 2 ≤ numRoots (α i))
  set B := (nzFin α).filter (fun i => ¬ 2 ≤ numRoots (α i))
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : A ∪ B = nzFin α := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hX]
  have hA_ge2 : 2 ≤ A.card := by
    have hpair_in : ∀ j, j ∈ nzFin α → j ≠ -j → 2 ≤ numRoots (α j) →
        ({j, -j} : Finset (Fin p)) ⊆ A := fun j hj _ hn => by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hj, hn⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← hstar j]; exact star_ne_zero.mpr hj
        · rw [← hstar j, numRoots_star (hci j)]; exact hn
    rcases hbig with h | h | h
    · calc 2 = ({i₁, -i₁} : Finset (Fin p)).card := (Finset.card_pair h1pm).symm
        _ ≤ A.card := Finset.card_le_card (hpair_in i₁ (by rw [hSnz']; simp) h1pm h)
    · calc 2 = ({i₂, -i₂} : Finset (Fin p)).card := (Finset.card_pair h2pm).symm
        _ ≤ A.card := Finset.card_le_card (hpair_in i₂ (by rw [hSnz']; simp) h2pm h)
    · calc 2 = ({i₃, -i₃} : Finset (Fin p)).card := (Finset.card_pair h3pm).symm
        _ ≤ A.card := Finset.card_le_card (hpair_in i₃ (by rw [hSnz']; simp) h3pm h)
  have hA_even : Even A.card := by
    have hA_iff : ∀ j, j ∈ A ↔ -j ∈ A := fun j => by
      simp only [A, nzFin, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : α (-j) = star (α j) := (hstar j).symm
      rw [h1, star_ne_zero, numRoots_star (hci j)]
    have hc : A.card = (if i₁ ∈ A then 2 else 0) + (if i₂ ∈ A then 2 else 0) +
        (if i₃ ∈ A then 2 else 0) := by
      have h1 : (A.card : ℕ) = ∑ i ∈ nzFin α, (if i ∈ A then 1 else 0) := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      rw [h1, hsum6]; simp only [← hA_iff i₁, ← hA_iff i₂, ← hA_iff i₃]; split_ifs <;> omega
    rw [hc]; exact ⟨(if i₁ ∈ A then 1 else 0) + (if i₂ ∈ A then 1 else 0) +
      (if i₃ ∈ A then 1 else 0), by split_ifs <;> omega⟩
  by_cases hA4 : 4 ≤ A.card
  · have hSM8 : (8 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i) := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : (A.card : ℝ) * (3 / 2) ≤ ∑ i ∈ A, normTrace (α i) := by
        calc (A.card : ℝ) * (3 / 2) = ∑ _i ∈ A, (3 / 2 : ℝ) := by simp
          _ ≤ ∑ i ∈ A, normTrace (α i) := Finset.sum_le_sum fun i hi =>
              three_halves_le_normTrace_of_two_le_numRoots (hci i) (Finset.mem_filter.mp hi).right
      have h2 : (B.card : ℝ) ≤ ∑ i ∈ B, normTrace (α i) := by
        calc (B.card : ℝ) = ∑ _i ∈ B, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ B, normTrace (α i) := Finset.sum_le_sum fun i hi =>
              hM_ge1 i (Finset.mem_filter.mp hi).left
      have hA4R : (4 : ℝ) ≤ A.card := by exact_mod_cast hA4
      have hsumR : (A.card : ℝ) + (B.card : ℝ) = 6 := by exact_mod_cast hcard_sum
      linarith
    have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 8) (D := 0) hSM8
      (by
        have : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, (if α i ≠ α j then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith)
    rw [hX, hp6_cast, hp1_cast] at hbd; nlinarith
  · have hA2 : A.card = 2 := by rcases hA_even with ⟨r, hr⟩; omega
    have hB4 : B.card = 4 := by omega
    have hSM7 : (7 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i) := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : (3 : ℝ) ≤ ∑ i ∈ A, normTrace (α i) := by
        calc (3 : ℝ) = ∑ _i ∈ A, (3 / 2 : ℝ) := by
              simp only [Finset.sum_const, hA2, nsmul_eq_mul]; norm_num
          _ ≤ ∑ i ∈ A, normTrace (α i) := Finset.sum_le_sum fun i hi =>
              three_halves_le_normTrace_of_two_le_numRoots (hci i) (Finset.mem_filter.mp hi).right
      have h2 : (4 : ℝ) ≤ ∑ i ∈ B, normTrace (α i) := by
        calc (4 : ℝ) = ∑ _i ∈ B, (1 : ℝ) := by simp [hB4]
          _ ≤ ∑ i ∈ B, normTrace (α i) := Finset.sum_le_sum fun i hi =>
              hM_ge1 i (Finset.mem_filter.mp hi).left
      linarith
    have hD := ordered_pairs_ge_of_sep (α := α) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (fun x hx y hy heq => by
        have h1 : 2 ≤ numRoots (α x) := (Finset.mem_filter.mp hx).right
        have h2 : ¬ 2 ≤ numRoots (α y) := (Finset.mem_filter.mp hy).right
        rw [heq] at h1; exact h2 h1)
    rw [hA2, hB4] at hD
    have hbd := cassels_ordered_pair_bound hp hM hndvd hα hβsum (S_M := 7) (D := 8) hSM7
      (by norm_num at hD ⊢; linarith)
    rw [hX, hp6_cast, hp1_cast] at hbd; nlinarith

/-- Section 6.7.1, non-real coefficients: in the case `X = 6` with
`∑ i, normTrace (α i) ≥ 6`, it is impossible that some coefficient is not real (by Equation (2),
`cassels_eq_two`). -/
private lemma squarefree_conductor_X6_lam0_nonreal {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6)
    {i₁ i₂ i₃ : Fin p} (hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃})
    (hSM6 : (6 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i))
    (hnonreal : star (α i₁) ≠ α i₁ ∨ star (α i₂) ≠ α i₂ ∨ star (α i₃) ≠ α i₃) : False := by
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  have hp6_cast : ((p - 6 : ℕ) : ℝ) = (p : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hceq2 := cassels_eq_two hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
  dsimp only at hceq2
  rw [← hβsum, show (Finset.univ.filter (fun i => α i ≠ 0)).card = 6 from hX] at hceq2
  set V := (nzFin α).image α
  let f : ℂ → ℕ := fun v => ((nzFin α).filter (fun i => α i = v)).card
  have hf_sum : ∑ v ∈ V, f v = 6 := by
    rw [← Finset.card_biUnion (by
      intro u _ v _ huv
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => huv (h1.symm.trans h2))]
    have : V.biUnion (fun v => (nzFin α).filter (fun i => α i = v)) = nzFin α := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, V, Finset.mem_image]
      exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨α i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
    rw [this, hX]
  have hf_star : ∀ v : ℂ, f (star v) = f v := fun v => by
    have himg : (nzFin α).filter (fun i => α i = star v) =
        ((nzFin α).filter (fun i => α i = v)).image (-·) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_image, nzFin, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, heq⟩
        refine ⟨-i, ⟨?_, ?_⟩, neg_neg i⟩
        · rw [← hstar i]; exact star_ne_zero.mpr hi
        · rw [← hstar i, heq, star_star]
      · rintro ⟨j, ⟨hj, heq⟩, rfl⟩
        exact ⟨by rw [← hstar j]; exact star_ne_zero.mpr hj, by rw [← hstar j, heq]⟩
    rw [show f (star v) = ((nzFin α).filter (fun i => α i = star v)).card from rfl, himg,
      Finset.card_image_of_injective _ neg_injective]
  obtain ⟨v₀, hv₀V, hv₀_nr⟩ : ∃ v₀ ∈ V, star v₀ ≠ v₀ := by
    rcases hnonreal with h | h | h
    · exact ⟨α i₁, Finset.mem_image.mpr ⟨i₁, by rw [hSnz']; simp, rfl⟩, h⟩
    · exact ⟨α i₂, Finset.mem_image.mpr ⟨i₂, by rw [hSnz']; simp, rfl⟩, h⟩
    · exact ⟨α i₃, Finset.mem_image.mpr ⟨i₃, by rw [hSnz']; simp, rfl⟩, h⟩
  have hv₀_starV : star v₀ ∈ V := by
    rcases Finset.mem_image.mp hv₀V with ⟨j, hj, rfl⟩
    refine Finset.mem_image.mpr ⟨-j, ?_, (hstar j).symm⟩
    simp only [nzFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hstar j]; exact star_ne_zero.mpr hj
  have hv₀_pos : 1 ≤ f v₀ := by
    rcases Finset.mem_image.mp hv₀V with ⟨j, hj, rfl⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
  have hsubV : ({v₀, star v₀} : Finset ℂ) ⊆ V := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  set R := V \ {v₀, star v₀}
  have hsplit : ∑ v ∈ V, f v = f v₀ + f (star v₀) + ∑ v ∈ R, f v := by
    rw [← Finset.sum_sdiff hsubV, Finset.sum_pair hv₀_nr.symm]; ring
  have hsplit_sq : ∑ v ∈ V, f v ^ 2 = f v₀ ^ 2 + f (star v₀) ^ 2 + ∑ v ∈ R, f v ^ 2 := by
    rw [← Finset.sum_sdiff hsubV, Finset.sum_pair hv₀_nr.symm]; ring
  have hR_sq : ∑ v ∈ R, f v ^ 2 ≤ (∑ v ∈ R, f v) ^ 2 := by
    have : ∀ s : Finset ℂ, ∑ v ∈ s, f v ^ 2 ≤ (∑ v ∈ s, f v) ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
        exact le_trans (Nat.add_le_add_left ih _) (Nat.le_add_of_sub_le (by omega))
    exact this R
  rw [hf_sum, hf_star v₀] at hsplit
  have hf_le3 : f v₀ ≤ 3 := by omega
  have hsum_sq_le18 : ∑ v ∈ V, f v ^ 2 ≤ 18 := by
    rw [hsplit_sq, hf_star v₀]
    have hR_sum : ∑ v ∈ R, f v = 6 - 2 * f v₀ := by omega
    rw [hR_sum] at hR_sq
    have h1 : 2 * f v₀ ^ 2 + (6 - 2 * f v₀) ^ 2 ≤ 18 := by
      have : f v₀ = 1 ∨ f v₀ = 2 ∨ f v₀ = 3 := by omega
      rcases this with h | h | h <;> simp [h]
    have h2 : f v₀ ^ 2 + f v₀ ^ 2 + ∑ v ∈ R, f v ^ 2 ≤ 2 * f v₀ ^ 2 + (6 - 2 * f v₀) ^ 2 := by
      have := Nat.add_le_add_left hR_sq (2 * f v₀ ^ 2); omega
    exact le_trans h2 h1
  have hsum_sqR : ∑ v ∈ V, (f v : ℝ) ^ 2 ≤ 18 := by exact_mod_cast hsum_sq_le18
  rw [hp6_cast, hp1_cast] at hceq2
  nlinarith

/-- Section 6.7.1 at `p = 11`, all six coefficients equal to the same sign: then `β = ±S₆` for a
sum `S₆` of three pairs `ζ ^ i + ζ ^ (-i)`, and passing to the complementary two pairs gives
`house β ≥ 235 / 100 > 76 / 33`. -/
private lemma squarefree_conductor_X6_lam0_p11_alleq {β : ℂ} (hβ : IsCyclotomicInt β)
    (hhouse : house β < 76 / 33) {α : Fin 11 → ℂ} (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6)
    {i₁ i₂ i₃ : Fin 11} (hi₁0 : i₁ ≠ 0) (hi₂0 : i₂ ≠ 0) (hi₃0 : i₃ ≠ 0)
    (hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃})
    (hsum6 : ∀ {R : Type} [AddCommMonoid R] (f : Fin 11 → R),
      ∑ i ∈ nzFin α, f i = f i₁ + f (-i₁) + f i₂ + f (-i₂) + f i₃ + f (-i₃))
    (hβ_pm : ∀ (S₆ : ℂ), S₆ = (zeta 11 ^ (i₁ : ℕ) + zeta 11 ^ ((-i₁ : Fin 11) : ℕ)) +
      (zeta 11 ^ (i₂ : ℕ) + zeta 11 ^ ((-i₂ : Fin 11) : ℕ)) +
      (zeta 11 ^ (i₃ : ℕ) + zeta 11 ^ ((-i₃ : Fin 11) : ℕ)) →
      β = S₆ ∨ β = -S₆) : False := by
  have hp : Nat.Prime 11 := by decide
  have hp2 : (11 : ℕ) ≠ 2 := by omega
  set S₆ := (zeta 11 ^ (i₁ : ℕ) + zeta 11 ^ ((-i₁ : Fin 11) : ℕ)) +
            (zeta 11 ^ (i₂ : ℕ) + zeta 11 ^ ((-i₂ : Fin 11) : ℕ)) +
            (zeta 11 ^ (i₃ : ℕ) + zeta 11 ^ ((-i₃ : Fin 11) : ℕ))
  set αc : Fin 11 → ℂ := fun i => if i = 0 ∨ i ∈ nzFin α then 0 else 1
  have hstarc : ∀ i, star (αc i) = αc (-i) := fun i => by
    simp only [αc]
    have hiff : (i = 0 ∨ i ∈ nzFin α) ↔ (-i = 0 ∨ -i ∈ nzFin α) := by
      simp only [neg_eq_zero, nzFin, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hstar i, star_ne_zero]
    by_cases h : i = 0 ∨ i ∈ nzFin α
    · simp only [h, hiff.mp h, ↓reduceIte, star_zero]
    · simp only [h, mt hiff.mpr h, ↓reduceIte, star_one]
  have h0not : (0 : Fin 11) ∉ nzFin α := by
    have hni10 : -i₁ ≠ 0 := fun h => hi₁0 (neg_eq_zero.mp h)
    have hni20 : -i₂ ≠ 0 := fun h => hi₂0 (neg_eq_zero.mp h)
    have hni30 : -i₃ ≠ 0 := fun h => hi₃0 (neg_eq_zero.mp h)
    rw [hSnz']; simp [hi₁0.symm, hi₂0.symm, hi₃0.symm, hni10.symm, hni20.symm, hni30.symm]
  have hnz_c : nzFin αc = (Finset.univ.erase 0) \ nzFin α := by
    ext i; simp only [nzFin, αc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_erase, ne_eq]
    split_ifs with h
    · simp only [not_true_eq_false, false_iff, not_and, not_not]
      exact fun ⟨hi0, _⟩ => h.resolve_left hi0
    · push Not at h; simp [h]
  have hcard_c : (nzFin αc).card = 4 := by
    have hsub : nzFin α ⊆ Finset.univ.erase 0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => h0not (h ▸ hx), Finset.mem_univ _⟩
    rw [hnz_c, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, hX]
  obtain ⟨j₁, j₂, hj₁0, hj₂0, hj1p, hj2p, hj12, hj12n, hSnz_c⟩ :=
    exists_two_pairs_of_card_four hp hp2 hstarc hcard_c
  set S₄ := zeta 11 ^ (j₁ : ℕ) + zeta 11 ^ ((-j₁ : Fin 11) : ℕ) +
            zeta 11 ^ (j₂ : ℕ) + zeta 11 ^ ((-j₂ : Fin 11) : ℕ)
  have hsum_all : (1 : ℂ) + S₆ + S₄ = 0 := by
    have hprim : IsPrimitiveRoot (zeta 11) 11 := isPrimitiveRoot_zeta (by norm_num)
    have hgeom : ∑ i : Fin 11, zeta 11 ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => zeta 11 ^ k) 11]
      exact hprim.geom_sum_eq_zero (by norm_num)
    have hdisj : Disjoint (nzFin α) (nzFin αc) := by rw [hnz_c]; exact Finset.disjoint_sdiff
    have hunion : nzFin α ∪ nzFin αc = Finset.univ.erase 0 := by
      have hsub : nzFin α ⊆ Finset.univ.erase 0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => h0not (h ▸ hx), Finset.mem_univ _⟩
      rw [hnz_c, Finset.union_sdiff_of_subset hsub]
    have hS6_sum : S₆ = ∑ i ∈ nzFin α, zeta 11 ^ (i : ℕ) := by rw [hsum6]; simp only [S₆]; ring
    have hS4_sum : S₄ = ∑ i ∈ nzFin αc, zeta 11 ^ (i : ℕ) := by
      have hnj1_j2 : -j₁ ≠ j₂ := fun h => hj12n (by rw [← neg_neg j₁, h])
      have hnj1_nj2 : -j₁ ≠ -j₂ := fun h => hj12 (neg_injective h)
      dsimp only [nzFin]
      rw [hSnz_c, Finset.sum_insert (by simp [hj1p, hj12, hj12n]),
        Finset.sum_insert (by simp [hnj1_j2, hnj1_nj2]), Finset.sum_pair hj2p]
      simp only [S₄]; ring
    have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin 11 => zeta 11 ^ (i : ℕ))
      (Finset.mem_univ 0)
    simp only [Fin.val_zero, pow_zero] at hadd
    rw [hS6_sum, hS4_sum, add_assoc, ← Finset.sum_union hdisj, hunion, hadd, hgeom]
  have hS6_eq : S₆ = -1 - S₄ := by linear_combination hsum_all
  obtain ⟨k, hk⟩ := (exists_conj_S4_p11 hj₁0 hj₂0 hj12 hj12n).left
  have hhouse_S6 : (76 / 33 : ℝ) ≤ house S₆ := by
    have hS6_alg : IsAlgebraic ℚ S₆ := by
      rcases hβ_pm S₆ rfl with h | h
      · rw [← h]; exact hβ.isAlgebraic
      · rw [show S₆ = -β by linear_combination h]; exact hβ.neg.isAlgebraic
    have hconj : cHom 11 k S₆ = -1 - cHom 11 k S₄ := by
      rw [hS6_eq, map_sub, map_neg, map_one]
    have habs : (235 / 100 : ℝ) ≤ |(cHom 11 k S₆).re| := by
      rw [hconj, Complex.sub_re, Complex.neg_re, Complex.one_re,
        abs_of_nonpos (by linarith)]; linarith
    calc (76 / 33 : ℝ) ≤ (235 / 100 : ℝ) := by norm_num
      _ ≤ |(cHom 11 k S₆).re| := habs
      _ ≤ ‖cHom 11 k S₆‖ := Complex.abs_re_le_norm _
      _ ≤ house S₆ := norm_le_house hS6_alg (cyclotomicRingHom_mem_rootSet k hS6_alg)
  rcases hβ_pm S₆ rfl with h | h
  · rw [h] at hhouse; linarith
  · have hS6_ci : IsCyclotomicInt S₆ := by
      rw [show S₆ = -β by linear_combination h]; exact hβ.neg
    rw [h, house_neg hS6_ci] at hhouse; linarith

/-- Section 6.7.1, all six coefficients equal to the same sign `±1`: then `p = 13` and `β` or
`-β` is Galois conjugate to `(1 + √13) / 2`. -/
private lemma squarefree_conductor_X6_lam0_alleq {p M : ℕ} [NeZero p] (hp : p.Prime) (hp11 : 11 ≤ p)
    (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33)
    (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6)
    {i₁ i₂ i₃ : Fin p} (hi₁0 : i₁ ≠ 0) (hi₂0 : i₂ ≠ 0) (hi₃0 : i₃ ≠ 0)
    (h12 : i₁ ≠ i₂) (h12n : i₁ ≠ -i₂) (h13 : i₁ ≠ i₃) (h13n : i₁ ≠ -i₃)
    (h23 : i₂ ≠ i₃) (h23n : i₂ ≠ -i₃)
    (hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃})
    (hsum6 : ∀ {R : Type} [AddCommMonoid R] (f : Fin p → R),
      ∑ i ∈ nzFin α, f i = f i₁ + f (-i₁) + f i₂ + f (-i₂) + f i₃ + f (-i₃))
    (hSM6 : (6 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i))
    (hnonreal : star (α i₁) = α i₁ ∧ star (α i₂) = α i₂ ∧ star (α i₃) = α i₃)
    (hpm1 : α i₁ = 1 ∨ α i₁ = -1) (halleq : α i₁ = α i₂ ∧ α i₁ = α i₃) :
    p = 13 ∧ (IsGaloisConjugate β ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) ∨
      IsGaloisConjugate (-β) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ))) := by
  have hp6_cast : ((p - 6 : ℕ) : ℝ) = (p : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hceq1 := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
  dsimp only at hceq1
  rw [← hβsum, show (Finset.univ.filter (fun i => α i ≠ 0)).card = 6 from hX] at hceq1
  have hp_le13 : p ≤ 13 := by
    by_contra h14; push Not at h14
    have hdiff_nn : 0 ≤ ∑ i ∈ nzFin α, ∑ j ∈ (nzFin α).filter (i < ·), normTrace (α i - α j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _
    have hp17 : 17 ≤ p := by
      have : p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 := ⟨by intro h; subst h; exact absurd hp (by decide),
        by intro h; subst h; exact absurd hp (by decide),
        by intro h; subst h; exact absurd hp (by decide)⟩
      omega
    have hp17R : (17 : ℝ) ≤ p := by exact_mod_cast hp17
    rw [hp6_cast, hp1_cast] at hceq1; nlinarith
  have hp_cases : p = 11 ∨ p = 13 := by
    have : p = 11 ∨ p = 12 ∨ p = 13 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hp (by decide)
    · exact Or.inr rfl
  have hβ_pm : ∀ (S₆ : ℂ), S₆ = (zeta p ^ (i₁ : ℕ) + zeta p ^ ((-i₁ : Fin p) : ℕ)) +
      (zeta p ^ (i₂ : ℕ) + zeta p ^ ((-i₂ : Fin p) : ℕ)) +
      (zeta p ^ (i₃ : ℕ) + zeta p ^ ((-i₃ : Fin p) : ℕ)) →
      β = S₆ ∨ β = -S₆ := fun S₆ hS6 => by
    have hβ_eq : β = α i₁ * S₆ := by
      rw [hβsum, sum_eq_sum_nzFin]
      -- fold `Finset.univ.filter (fun i => α i ≠ 0)` into `nzFin α`
      change ∑ i ∈ nzFin α, α i * zeta p ^ (i : ℕ) = _
      rw [hsum6, ← hstar i₁, ← hstar i₂, ← hstar i₃,
        hnonreal.left, hnonreal.right.left, hnonreal.right.right,
        ← halleq.left, ← halleq.right, hS6]; ring
    rcases hpm1 with h1 | hm1
    · left; rw [hβ_eq, h1, one_mul]
    · right; rw [hβ_eq, hm1]; ring
  rcases hp_cases with rfl | rfl
  · exact False.elim (squarefree_conductor_X6_lam0_p11_alleq hβ hhouse hstar hX hi₁0 hi₂0 hi₃0
        hSnz' hsum6
      hβ_pm)
  · set S₆ := (zeta 13 ^ (i₁ : ℕ) + zeta 13 ^ ((-i₁ : Fin 13) : ℕ)) +
              (zeta 13 ^ (i₂ : ℕ) + zeta 13 ^ ((-i₂ : Fin 13) : ℕ)) +
              (zeta 13 ^ (i₃ : ℕ) + zeta 13 ^ ((-i₃ : Fin 13) : ℕ))
    rcases p13_six_term_classification hi₁0 hi₂0 hi₃0 h12 h12n h13 h13n h23 h23n with hbig | hqr
    · exfalso
      rcases hβ_pm S₆ rfl with h | h
      · rw [h] at hhouse; linarith
      · have hS6_ci : IsCyclotomicInt S₆ := by
          rw [show S₆ = -β by linear_combination h]; exact hβ.neg
        rw [h, house_neg hS6_ci] at hhouse; linarith
    · refine ⟨rfl, ?_⟩
      rcases hβ_pm S₆ rfl with h | h
      · exact Or.inr (by rw [h]; exact hqr)
      · exact Or.inl (by rw [h]; exact hqr)

/-- Section 6.7.1, coefficients `±1` of both signs: the eight pairs of coefficients of opposite
sign each contribute `normTrace (±2) = 4` to Equation (1), contradicting
`normTrace β < 23 / 6`. -/
private lemma squarefree_conductor_X6_lam0_mixed_pm {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6)
    {i₁ i₂ i₃ : Fin p} (hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃})
    (hsum6 : ∀ {R : Type} [AddCommMonoid R] (f : Fin p → R),
      ∑ i ∈ nzFin α, f i = f i₁ + f (-i₁) + f i₂ + f (-i₂) + f i₃ + f (-i₃))
    (hSM6 : (6 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i))
    (hnonreal : star (α i₁) = α i₁ ∧ star (α i₂) = α i₂ ∧ star (α i₃) = α i₃)
    (hpm : ∀ j ∈ ({i₁, i₂, i₃} : Finset (Fin p)), α j = 1 ∨ α j = -1)
    (halleq : ¬ (α i₁ = α i₂ ∧ α i₁ = α i₃)) : False := by
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
  have hp6_cast : ((p - 6 : ℕ) : ℝ) = (p : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hceq1 := cassels_eq_one hp hM hndvd (isPrimitiveRoot_zeta hp.pos) hα
  dsimp only at hceq1
  rw [← hβsum, show (Finset.univ.filter (fun i => α i ≠ 0)).card = 6 from hX] at hceq1
  set A := (nzFin α).filter (fun i => α i = 1)
  set B := (nzFin α).filter (fun i => α i = -1)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    rw [h1] at h2; norm_num at h2
  have hunion : A ∪ B = nzFin α := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hpm_i : α i = 1 ∨ α i = -1 := by
        have hi' : i ∈ nzFin α := Finset.mem_filter.mpr hi
        rw [hSnz'] at hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with h | h | h | h | h | h <;> rw [h]
        · exact hpm i₁ (by simp)
        · rw [← hstar i₁, hnonreal.left]; exact hpm i₁ (by simp)
        · exact hpm i₂ (by simp)
        · rw [← hstar i₂, hnonreal.right.left]; exact hpm i₂ (by simp)
        · exact hpm i₃ (by simp)
        · rw [← hstar i₃, hnonreal.right.right]; exact hpm i₃ (by simp)
      rcases hpm_i with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  have hA_ne : A.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hB : B = nzFin α := by rw [← hunion, h, Finset.empty_union]
    have hm1 : i₁ ∈ B := hB ▸ (by rw [hSnz']; simp)
    have hm2 : i₂ ∈ B := hB ▸ (by rw [hSnz']; simp)
    have hm3 : i₃ ∈ B := hB ▸ (by rw [hSnz']; simp)
    exact halleq ⟨(Finset.mem_filter.mp hm1).right.trans (Finset.mem_filter.mp hm2).right.symm,
      (Finset.mem_filter.mp hm1).right.trans (Finset.mem_filter.mp hm3).right.symm⟩
  have hB_ne : B.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hA : A = nzFin α := by rw [← hunion, h, Finset.union_empty]
    have hm1 : i₁ ∈ A := hA ▸ (by rw [hSnz']; simp)
    have hm2 : i₂ ∈ A := hA ▸ (by rw [hSnz']; simp)
    have hm3 : i₃ ∈ A := hA ▸ (by rw [hSnz']; simp)
    exact halleq ⟨(Finset.mem_filter.mp hm1).right.trans (Finset.mem_filter.mp hm2).right.symm,
      (Finset.mem_filter.mp hm1).right.trans (Finset.mem_filter.mp hm3).right.symm⟩
  have hAB_sum : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hX]
  have hA_even : Even A.card := by
    have hiff : ∀ j, j ∈ A ↔ -j ∈ A := fun j => by
      simp only [A, nzFin, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hstar j, star_ne_zero]
      constructor
      · rintro ⟨_, h1⟩; rw [h1]; simp
      · rintro ⟨hj, h1⟩; exact ⟨hj, by simpa using congrArg star h1⟩
    have hc : A.card = (if i₁ ∈ A then 2 else 0) + (if i₂ ∈ A then 2 else 0) +
        (if i₃ ∈ A then 2 else 0) := by
      have h1 : A.card = ∑ i ∈ nzFin α, (if i ∈ A then 1 else 0) := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      rw [h1, hsum6]; simp only [← hiff i₁, ← hiff i₂, ← hiff i₃]; split_ifs <;> omega
    rw [hc]; exact ⟨(if i₁ ∈ A then 1 else 0) + (if i₂ ∈ A then 1 else 0) +
      (if i₃ ∈ A then 1 else 0), by split_ifs <;> omega⟩
  have hprod_ge8 : 8 ≤ A.card * B.card := by
    have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
    have hB_pos : 0 < B.card := Finset.card_pos.mpr hB_ne
    rcases hA_even with ⟨r, hr⟩
    have : A.card = 2 ∨ A.card = 4 := by omega
    rcases this with h | h <;> nlinarith
  have hM2 : normTrace (2 : ℂ) = 4 := by
    have : (2 : ℂ) ∈ CF 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact add_mem (CF 1).one_mem (CF 1).one_mem
    rw [normTrace_eq_avg_cyclotomic this]
    have hc : Fintype.card (ZMod 1)ˣ = 1 := by rw [ZMod.card_units_eq_totient]; decide
    simp only [map_ofNat, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul]; norm_num
  have hci2 : IsCyclotomicInt (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one
  have hMneg2 : normTrace (-2 : ℂ) = 4 := by rw [normTrace_neg hci2, hM2]
  have hsym_eq := sum_normTrace_sub_eq_two_mul_lt hM hα
  have hdiff_ge64 : (64 : ℝ) ≤ ∑ i ∈ nzFin α, ∑ j ∈ nzFin α, normTrace (α i - α j) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : (4 * (A.card * B.card : ℕ) : ℝ) ≤
        ∑ i ∈ A, ∑ j ∈ nzFin α, normTrace (α i - α j) := by
      calc (4 * (A.card * B.card : ℕ) : ℝ) = ∑ _i ∈ A, ∑ _j ∈ B, (4 : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
        _ = ∑ i ∈ A, ∑ j ∈ B, normTrace (α i - α j) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
              rw [(Finset.mem_filter.mp hi).right, (Finset.mem_filter.mp hj).right]
              norm_num [hM2]
        _ ≤ ∑ i ∈ A, ∑ j ∈ nzFin α, normTrace (α i - α j) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => normTrace_nonneg _
    have h2 : (4 * (A.card * B.card : ℕ) : ℝ) ≤
        ∑ i ∈ B, ∑ j ∈ nzFin α, normTrace (α i - α j) := by
      calc (4 * (A.card * B.card : ℕ) : ℝ) = ∑ _i ∈ B, ∑ _j ∈ A, (4 : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; ring
        _ = ∑ i ∈ B, ∑ j ∈ A, normTrace (α i - α j) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
              have hsub : (-1 : ℂ) - 1 = -2 := by ring
              rw [(Finset.mem_filter.mp hi).right, (Finset.mem_filter.mp hj).right, hsub, hMneg2]
        _ ≤ ∑ i ∈ B, ∑ j ∈ nzFin α, normTrace (α i - α j) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => normTrace_nonneg _
    have h8R : (8 : ℝ) ≤ (A.card * B.card : ℕ) := by exact_mod_cast hprod_ge8
    rw [← hunion] at h1 h2
    push_cast at h1 h2 h8R; linarith
  rw [hp6_cast, hp1_cast] at hceq1; nlinarith

/-- **Section 6.7** (`X = 6`, `λ = 0`). Let `p ≥ 11` be a prime not dividing `M` and let
`β = ∑ i : Fin p, α i * ζ_p ^ i` be a cyclotomic integer with `house β < 76 / 33` and
`normTrace β < 23 / 6`, where the `α i` are algebraic integers in `ℚ(ζ_M)` with
`star (α i) = α (-i)`. If exactly six `α i` are nonzero, then `p = 13` and `β` or `-β` is Galois
conjugate to `(1 + √13) / 2`. -/
lemma squarefree_conductor_X6_lam0 {p M : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hM : 0 < M)
    (hndvd : ¬ p ∣ M) {β : ℂ} (hβ : IsCyclotomicInt β) (hhouse : house β < 76 / 33)
    (hMlt : normTrace β < 23 / 6) {α : Fin p → ℂ}
    (hα : ∀ i, IsIntegral ℤ (α i) ∧ α i ∈ Complex.cyclotomicIntermediateField M)
    (hβsum : β = ∑ i : Fin p, α i * zeta p ^ (i : ℕ))
    (hstar : ∀ i, star (α i) = α (-i))
    (hX : (Finset.univ.filter (fun i => α i ≠ 0)).card = 6) :
    p = 13 ∧ (IsGaloisConjugate β ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ)) ∨
      IsGaloisConjugate (-β) ((((1 + Real.sqrt 13) / 2 : ℝ) : ℂ))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨i₁, i₂, i₃, hi₁0, hi₂0, hi₃0, h1pm, h2pm, h3pm, h12, h12n, h13, h13n, h23, h23n, hSnz⟩ :=
    exists_three_pairs_of_card_six hp hp2 hstar hX
  have hSnz' : nzFin α = {i₁, -i₁, i₂, -i₂, i₃, -i₃} := hSnz
  have hci : ∀ i : Fin p, IsCyclotomicInt (α i) := fun i =>
    isCyclotomicInt_iff.mpr ⟨(hα i).left, M, hM, (hα i).right⟩
  have hsum6 : ∀ {R : Type} [AddCommMonoid R] (f : Fin p → R),
      ∑ i ∈ nzFin α, f i = f i₁ + f (-i₁) + f i₂ + f (-i₂) + f i₃ + f (-i₃) := fun f => by
    have hni1_i2 : -i₁ ≠ i₂ := fun h => h12n (by rw [← neg_neg i₁, h])
    have hni1_ni2 : -i₁ ≠ -i₂ := fun h => h12 (neg_injective h)
    have hni1_i3 : -i₁ ≠ i₃ := fun h => h13n (by rw [← neg_neg i₁, h])
    have hni1_ni3 : -i₁ ≠ -i₃ := fun h => h13 (neg_injective h)
    have hni2_i3 : -i₂ ≠ i₃ := fun h => h23n (by rw [← neg_neg i₂, h])
    have hni2_ni3 : -i₂ ≠ -i₃ := fun h => h23 (neg_injective h)
    rw [hSnz', Finset.sum_insert (by simp [h1pm, h12, h12n, h13, h13n]),
      Finset.sum_insert (by simp [hni1_i2, hni1_ni2, hni1_i3, hni1_ni3]),
      Finset.sum_insert (by simp [h2pm, h23, h23n]),
      Finset.sum_insert (by simp [hni2_i3, hni2_ni3]), Finset.sum_pair h3pm]
    simp only [← add_assoc]
  have hSM_eq : ∑ i ∈ nzFin α, normTrace (α i) =
      2 * normTrace (α i₁) + 2 * normTrace (α i₂) + 2 * normTrace (α i₃) := by
    rw [hsum6, ← hstar i₁, ← hstar i₂, ← hstar i₃,
      normTrace_star (hci i₁), normTrace_star (hci i₂), normTrace_star (hci i₃)]; ring
  by_cases hbig : 2 ≤ numRoots (α i₁) ∨ 2 ≤ numRoots (α i₂) ∨ 2 ≤ numRoots (α i₃)
  · exact False.elim (squarefree_conductor_X6_lam0_subcase_big hp hp11 hM hndvd hMlt hα hβsum hstar
        hX
      h1pm h2pm h3pm hSnz' hsum6 hbig)
  push Not at hbig
  have hroot : ∀ j ∈ ({i₁, i₂, i₃} : Finset (Fin p)), IsRootOfUnity (α j) := by
    intro j hj
    have hj_mem : j ∈ nzFin α := by
      rw [hSnz']; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp
    have hpos := numRoots_pos_of_ne_zero (hci j) (Finset.mem_filter.mp hj_mem).right
    have hlt : numRoots (α j) < 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> tauto
    exact (numRoots_eq_one_iff (hci j)).mp (by omega)
  have hSM6 : (6 : ℝ) ≤ ∑ i ∈ nzFin α, normTrace (α i) := by
    rw [hSM_eq, normTrace_rootOfUnity (hroot i₁ (by simp)),
      normTrace_rootOfUnity (hroot i₂ (by simp)),
      normTrace_rootOfUnity (hroot i₃ (by simp))]
    norm_num
  by_cases hnonreal : star (α i₁) ≠ α i₁ ∨ star (α i₂) ≠ α i₂ ∨ star (α i₃) ≠ α i₃
  · exact False.elim (squarefree_conductor_X6_lam0_nonreal hp hp11 hM hndvd hMlt hα hβsum hstar hX
        hSnz'
      hSM6 hnonreal)
  push Not at hnonreal
  have hpm : ∀ j ∈ ({i₁, i₂, i₃} : Finset (Fin p)), α j = 1 ∨ α j = -1 := by
    intro j hj
    have hr := hroot j hj
    have hreal_j : star (α j) = α j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> tauto
    have hsq : α j * α j = 1 := by
      have hinv := hr.star_eq_inv; rw [hreal_j] at hinv
      calc α j * α j = α j * (α j)⁻¹ := congrArg (α j * ·) hinv
        _ = 1 := mul_inv_cancel₀ hr.ne_zero
    exact sq_eq_one_iff.mp (by rw [sq]; exact hsq)
  by_cases halleq : α i₁ = α i₂ ∧ α i₁ = α i₃
  · exact squarefree_conductor_X6_lam0_alleq hp hp11 hM hndvd hβ hhouse hMlt hα hβsum hstar hX
      hi₁0 hi₂0 hi₃0 h12 h12n h13 h13n h23 h23n hSnz' hsum6 hSM6 hnonreal (hpm i₁ (by simp))
      halleq
  · exact False.elim (squarefree_conductor_X6_lam0_mixed_pm hp hp11 hM hndvd hMlt hα hβsum hstar hX
        hSnz'
      hsum6 hSM6 hnonreal hpm halleq)

end Papers.arxiv_1004_0665
