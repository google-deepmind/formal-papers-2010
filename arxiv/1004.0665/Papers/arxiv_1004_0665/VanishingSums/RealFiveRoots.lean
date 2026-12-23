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

public import Papers.arxiv_1004_0665.VanishingSums.RealTenTerm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Real cyclotomic integers that are sums of at most five roots of unity

This file proves Lemma 4.1.3 of Calegari, Morrison, Snyder (arXiv:1004.0665v2): a nonzero real
cyclotomic integer `β` with `numRoots β ≤ 5` (the paper's `𝒩(β) ≤ 5`) is either a sum of pairs
`ω + ω⁻¹` and possibly `±1`, or is Galois conjugate to one of finitely many explicit exceptional
numbers and families. The case analysis of the paper's proof is carried out in
`VanishingSums/RealSums.lean` and `VanishingSums/RealTenTerm.lean`; here the cases are assembled
by induction on `numRoots β`.

## Main definitions

* `RealFiveRootCases β`: the disjunction of the alternatives (1) to (8) of Lemma 4.1.3, with two
  further alternatives in item (8).

## Main results

* `real_numRoots_le_five_cases`: Lemma 4.1.3, in the form `RealFiveRootCases β`.
* `gamma10a1_real_and_house_gt`, `gamma10a2_real_and_house_gt`: `gamma10a1` and `gamma10a2` are
  real cyclotomic integers with `numRoots ≤ 5` and `house > 4 * cos (2 * π / 7)`.

## Implementation notes

* Deviation from the paper. Item (8) of `RealFiveRootCases` has two alternatives that the
  statement of Lemma 4.1.3 in the paper does not have: `β` Galois conjugate to `gamma10a1` or to
  `gamma10a2`. The paper's proof finds these two Galois orbits in the case of the first 10-term
  vanishing sum (and records their minimal polynomials and houses), but they were left out of
  the list in the statement. So the Lean statement is weaker than the printed one. It is not
  proved here that `numRoots gamma10a1 = 5` or `numRoots gamma10a2 = 5`, nor that these two
  numbers fall outside the alternatives listed in the paper; the lower bounds on their houses
  are what later files use to dispose of the two extra alternatives.
* The paper's "up to sign" is spelled out: items (1), (3), (5), (7c), (8b) and (8c) list `β` and
  `-β` separately, and the other items are closed under negation.
* The paper writes the non-exceptional alternatives with powers `ζ ^ a`, `ζ ^ b` of a single
  root of unity `ζ`; here they are written with two roots of unity `ω₁`, `ω₂`.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Lemma 4.1.3 -/

/-- The conclusion of **Lemma 4.1.3** for a nonzero real cyclotomic integer `β` with
`numRoots β ≤ 5`: one of the alternatives (1) to (8) of the lemma holds. Item (8) has two more
alternatives than the paper's statement, namely that `β` is Galois conjugate to `gamma10a1` or to
`gamma10a2`; these arise in the paper's proof but are missing from its statement. -/
def RealFiveRootCases (β : ℂ) : Prop :=
  -- (1) `numRoots β = 1`, `β = ±1`
  (numRoots β = 1 ∧ (β = 1 ∨ β = -1)) ∨
  -- (2) `numRoots β = 2`, `β = ω + ω⁻¹`
  (numRoots β = 2 ∧ ∃ ω : ℂ, IsRootOfUnity ω ∧ β = ω + ω⁻¹) ∨
  -- (3) `numRoots β = 3`, `β = ±(ω + ω⁻¹ + 1)`
  (numRoots β = 3 ∧ ∃ ω : ℂ, IsRootOfUnity ω ∧ (β = ω + ω⁻¹ + 1 ∨ β = -(ω + ω⁻¹ + 1))) ∨
  -- (4) `numRoots β = 4`, `β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹`
  (numRoots β = 4 ∧ ∃ ω₁ ω₂ : ℂ, IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
    β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) ∨
  -- (5) `numRoots β = 5`, `β = ±(ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1)`
  (numRoots β = 5 ∧ ∃ ω₁ ω₂ : ℂ, IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
    (β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1 ∨ β = -(ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1))) ∨
  -- (6) `numRoots β = 3`, `β` Galois conjugate to `eta3`
  (numRoots β = 3 ∧ IsGaloisConjugate β eta3) ∨
  -- (7) `numRoots β = 4`, `β` Galois conjugate to `gamma7a`, `gamma7b`, or `±(1 + eta3)`
  (numRoots β = 4 ∧ (IsGaloisConjugate β gamma7a ∨ IsGaloisConjugate β gamma7b ∨
    IsGaloisConjugate β (1 + eta3) ∨ IsGaloisConjugate β (-(1 + eta3)))) ∨
  -- (8) `numRoots β = 5`, `β` Galois conjugate to `eta3 + ω + ω⁻¹`, `±(1 + gamma7a)`,
  --     `±(1 + gamma7b)`, `gamma8d`, `gamma8e`, `gamma10a1`, or `gamma10a2`
  (numRoots β = 5 ∧ ((∃ ω : ℂ, IsRootOfUnity ω ∧ IsGaloisConjugate β (eta3 + ω + ω⁻¹)) ∨
    IsGaloisConjugate β (1 + gamma7a) ∨ IsGaloisConjugate β (-(1 + gamma7a)) ∨
    IsGaloisConjugate β (1 + gamma7b) ∨ IsGaloisConjugate β (-(1 + gamma7b)) ∨
    IsGaloisConjugate β gamma8d ∨ IsGaloisConjugate β gamma8e ∨
    IsGaloisConjugate β gamma10a1 ∨ IsGaloisConjugate β gamma10a2))

/-- Unfolding lemma for `RealFiveRootCases`. -/
lemma realFiveRootCases_iff (β : ℂ) : RealFiveRootCases β ↔
    (numRoots β = 1 ∧ (β = 1 ∨ β = -1)) ∨
    (numRoots β = 2 ∧ ∃ ω : ℂ, IsRootOfUnity ω ∧ β = ω + ω⁻¹) ∨
    (numRoots β = 3 ∧ ∃ ω : ℂ, IsRootOfUnity ω ∧ (β = ω + ω⁻¹ + 1 ∨ β = -(ω + ω⁻¹ + 1))) ∨
    (numRoots β = 4 ∧ ∃ ω₁ ω₂ : ℂ, IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
      β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹) ∨
    (numRoots β = 5 ∧ ∃ ω₁ ω₂ : ℂ, IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
      (β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1 ∨ β = -(ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1))) ∨
    (numRoots β = 3 ∧ IsGaloisConjugate β eta3) ∨
    (numRoots β = 4 ∧ (IsGaloisConjugate β gamma7a ∨ IsGaloisConjugate β gamma7b ∨
      IsGaloisConjugate β (1 + eta3) ∨ IsGaloisConjugate β (-(1 + eta3)))) ∨
    (numRoots β = 5 ∧ ((∃ ω : ℂ, IsRootOfUnity ω ∧ IsGaloisConjugate β (eta3 + ω + ω⁻¹)) ∨
      IsGaloisConjugate β (1 + gamma7a) ∨ IsGaloisConjugate β (-(1 + gamma7a)) ∨
      IsGaloisConjugate β (1 + gamma7b) ∨ IsGaloisConjugate β (-(1 + gamma7b)) ∨
      IsGaloisConjugate β gamma8d ∨ IsGaloisConjugate β gamma8e ∨
      IsGaloisConjugate β gamma10a1 ∨ IsGaloisConjugate β gamma10a2)) := by
  rfl

/-- Any Galois conjugate of `eta3` is a cyclotomic integer with `numRoots ≤ 3`. -/
private lemma isCyclotomicInt_and_numRoots_le_three_of_conj_eta3 {z : ℂ}
    (hz : IsGaloisConjugate z eta3) : IsCyclotomicInt z ∧ numRoots z ≤ 3 := by
  have heta_mem : eta3 ∈ Complex.cyclotomicIntermediateField 60 := by
    rw [eta3_def]
    have h1 : zeta 12 = zeta 60 ^ 5 :=
      zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num)
    have h2 : zeta 20 = zeta 60 ^ 3 :=
      zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)
    rw [h1, h2]
    exact add_mem (add_mem
      (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 5)
      (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 3))
      (pow_mem (pow_mem
        (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self 60)) 3) 17)
  have hmem_c : z ∈ conjFinset eta3 :=
    (mem_conjFinset_iff hz.isAlgebraic_right).mpr hz.symm.mem_rootSet
  have himg := image_cyclotomicRingHom_eq_conjFinset heta_mem
  rw [← himg] at hmem_c
  obtain ⟨u, -, hu⟩ : ∃ u : (ZMod 60)ˣ, u ∈ (Finset.univ : Finset (ZMod 60)ˣ) ∧
      Complex.cyclotomicRingHom 60 u eta3 = z := by
    rwa [Finset.mem_image] at hmem_c
  let σ := Complex.cyclotomicRingHom 60 u
  have hmap_root : ∀ w : ℂ, IsRootOfUnity w → IsRootOfUnity (σ w) := fun w hw => by
    rcases isRootOfUnity_iff.mp hw with ⟨d, hd, hwd⟩
    exact isRootOfUnity_iff.mpr ⟨d, hd, by rw [← map_pow, hwd, map_one]⟩
  have hz_eq : z = σ (zeta 12) + σ (zeta 20) + σ (zeta 20 ^ 17) := by
    rw [← hu, eta3_def, map_add, map_add]
  have hr1 : IsRootOfUnity (σ (zeta 12)) := hmap_root _ (isRootOfUnity_zeta (by norm_num))
  have hr2 : IsRootOfUnity (σ (zeta 20)) := hmap_root _ (isRootOfUnity_zeta (by norm_num))
  have hr3 : IsRootOfUnity (σ (zeta 20 ^ 17)) :=
    hmap_root _ (isRootOfUnity_zeta_pow 20 (by norm_num) 17)
  refine ⟨?_, ?_⟩
  · rw [hz_eq]
    exact ((IsCyclotomicInt.of_isRootOfUnity hr1).add
      (IsCyclotomicInt.of_isRootOfUnity hr2)).add (IsCyclotomicInt.of_isRootOfUnity hr3)
  · exact numRoots_le_of_sum ![σ (zeta 12), σ (zeta 20), σ (zeta 20 ^ 17)]
      (fun i => by fin_cases i <;> [exact hr1; exact hr2; exact hr3])
      (by rw [Fin.sum_univ_three, hz_eq]; rfl)

/-- If `α` is Galois conjugate to `1 + β`, then `α - 1` is Galois conjugate to `β`. -/
private lemma fiveRoots_conj_sub_one_of_conj_one_add {α β : ℂ}
    (h : IsGaloisConjugate α (1 + β)) : IsGaloisConjugate (α - 1) β := by
  rcases isGaloisConjugate_iff.mp h with ⟨hα, hmp⟩
  have h1a : IsAlgebraic ℚ (α - 1) := hα.sub isAlgebraic_one
  have hroot : Polynomial.aeval β (minpoly ℚ (α - 1)) = 0 := by
    let p := minpoly ℚ (α - 1)
    have hpα : Polynomial.aeval α (p.comp (Polynomial.X - 1)) = 0 := by
      rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, map_one]
      exact minpoly.aeval ℚ (α - 1)
    have hdvd : minpoly ℚ α ∣ p.comp (Polynomial.X - 1) := minpoly.dvd ℚ α hpα
    rw [hmp] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq2 := congr_arg (Polynomial.aeval (1 + β)) hq
    rw [map_mul, minpoly.aeval, zero_mul, Polynomial.aeval_comp, map_sub,
      Polynomial.aeval_X, map_one, add_sub_cancel_left] at hq2
    exact hq2
  exact (isGaloisConjugate_iff_mem_rootSet h1a).mpr
    ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero h1a.isIntegral)).mpr hroot)

/-- Adding `ε ∈ {1, -1}` to a `RealFiveRootCases` element of smaller `numRoots` stays in
`RealFiveRootCases` (when the new `numRoots` increases by 1 and is `≤ 5`). -/
private lemma fiveRoots_step_add_pm_one {γ ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hγ_cls : RealFiveRootCases γ) (hinc : numRoots (γ + ε) = numRoots γ + 1)
    (hle5 : numRoots (γ + ε) ≤ 5) :
    RealFiveRootCases (γ + ε) := by
  rcases hγ_cls with ⟨h1, rfl | rfl⟩ | ⟨h2, ω, hω, rfl⟩ | ⟨h3, ω, hω, rfl | rfl⟩ |
      ⟨h4, ω₁, ω₂, hω₁, hω₂, rfl⟩ | ⟨h5, _⟩ | ⟨h3, hη⟩ | ⟨h4, h7⟩ | ⟨h5, _⟩
  · rcases hε with rfl | rfl
    · right; left; exact ⟨by omega, 1, isRootOfUnity_one, by norm_num⟩
    · exfalso; rw [add_neg_cancel, numRoots_zero] at hinc; omega
  · rcases hε with rfl | rfl
    · exfalso; rw [neg_add_cancel, numRoots_zero] at hinc; omega
    · right; left; exact ⟨by omega, -1, isRootOfUnity_neg_one, by norm_num⟩
  · right; right; left
    rcases hε with rfl | rfl
    · exact ⟨by omega, ω, hω, Or.inl rfl⟩
    · exact ⟨by omega, -ω, hω.neg, Or.inr (by rw [inv_neg]; ring)⟩
  · right; right; right; left
    rcases hε with rfl | rfl
    · exact ⟨by omega, ω, 1, hω, isRootOfUnity_one, by ring⟩
    · exfalso
      have hle2 : numRoots (ω + ω⁻¹ + 1 + (-1 : ℂ)) ≤ 2 := by
        rw [show ω + ω⁻¹ + 1 + (-1 : ℂ) = ω + ω⁻¹ by ring]
        exact numRoots_le_of_sum ![ω, ω⁻¹] (fun i => by fin_cases i <;> [exact hω; exact hω.inv])
          (by rw [Fin.sum_univ_two]; rfl)
      omega
  · right; right; right; left
    rcases hε with rfl | rfl
    · exfalso
      have hle2 : numRoots (-(ω + ω⁻¹ + 1) + (1 : ℂ)) ≤ 2 := by
        rw [show -(ω + ω⁻¹ + 1) + (1 : ℂ) = (-ω) + (-ω)⁻¹ by rw [inv_neg]; ring]
        exact numRoots_le_of_sum ![-ω, (-ω)⁻¹]
          (fun i => by fin_cases i <;> [exact hω.neg; exact hω.neg.inv])
          (by rw [Fin.sum_univ_two]; rfl)
      omega
    · exact ⟨by omega, -ω, -1, hω.neg, isRootOfUnity_neg_one, by rw [inv_neg]; norm_num; ring⟩
  · right; right; right; right; left
    rcases hε with rfl | rfl
    · exact ⟨by omega, ω₁, ω₂, hω₁, hω₂, Or.inl rfl⟩
    · exact ⟨by omega, -ω₁, -ω₂, hω₁.neg, hω₂.neg, Or.inr (by rw [inv_neg, inv_neg]; ring)⟩
  · omega
  · right; right; right; right; right; right; left
    refine ⟨by omega, ?_⟩
    rcases hε with rfl | rfl
    · right; right; left; rw [add_comm]; exact isGaloisConjugate_one_add hη
    · right; right; right
      have hneg_γ : IsGaloisConjugate (-γ) eta3 :=
        (isGaloisConjugate_neg hη).trans isGaloisConjugate_eta3_neg.symm
      rw [show γ + (-1 : ℂ) = -(1 + (-γ)) by ring]
      exact isGaloisConjugate_neg (isGaloisConjugate_one_add hneg_γ)
  · rcases h7 with h7a | h7b | h1η | hm1η
    · right; right; right; right; right; right; right
      refine ⟨by omega, ?_⟩
      rcases hε with rfl | rfl
      · right; left; rw [add_comm]; exact isGaloisConjugate_one_add h7a
      · right; right; left
        have hneg_γ : IsGaloisConjugate (-γ) gamma7a :=
          (isGaloisConjugate_neg h7a).trans isGaloisConjugate_gamma7a_neg.symm
        rw [show γ + (-1 : ℂ) = -(1 + (-γ)) by ring]
        exact isGaloisConjugate_neg (isGaloisConjugate_one_add hneg_γ)
    · right; right; right; right; right; right; right
      refine ⟨by omega, ?_⟩
      rcases hε with rfl | rfl
      · right; right; right; left; rw [add_comm]; exact isGaloisConjugate_one_add h7b
      · right; right; right; right; left
        have hneg_γ : IsGaloisConjugate (-γ) gamma7b :=
          (isGaloisConjugate_neg h7b).trans isGaloisConjugate_gamma7b_neg.symm
        rw [show γ + (-1 : ℂ) = -(1 + (-γ)) by ring]
        exact isGaloisConjugate_neg (isGaloisConjugate_one_add hneg_γ)
    · rcases hε with rfl | rfl
      · right; right; right; right; right; right; right
        refine ⟨by omega, Or.inl ⟨1, isRootOfUnity_one, ?_⟩⟩
        rw [add_comm γ 1, show eta3 + 1 + (1 : ℂ)⁻¹ = 1 + (1 + eta3) by norm_num; ring]
        exact isGaloisConjugate_one_add h1η
      · exfalso
        have hγm1 : IsGaloisConjugate (γ + (-1 : ℂ)) eta3 := by
          rw [← sub_eq_add_neg]; exact fiveRoots_conj_sub_one_of_conj_one_add h1η
        have hle3 := (isCyclotomicInt_and_numRoots_le_three_of_conj_eta3 hγm1).right
        omega
    · rcases hε with rfl | rfl
      · exfalso
        have hneg : IsGaloisConjugate (-γ) (1 + eta3) := by simpa using isGaloisConjugate_neg hm1η
        have hγp1 : IsGaloisConjugate (-(γ + 1)) eta3 := by
          rw [show -(γ + 1) = -γ - 1 by ring]; exact fiveRoots_conj_sub_one_of_conj_one_add hneg
        obtain ⟨hci_n, hle3⟩ := isCyclotomicInt_and_numRoots_le_three_of_conj_eta3 hγp1
        have hci_gp1 : IsCyclotomicInt (γ + 1) := by simpa using hci_n.neg
        rw [numRoots_neg hci_gp1] at hle3
        omega
      · right; right; right; right; right; right; right
        refine ⟨by omega, Or.inl ⟨-1, isRootOfUnity_neg_one, ?_⟩⟩
        have hneg : IsGaloisConjugate (-γ) (1 + eta3) := by simpa using isGaloisConjugate_neg hm1η
        have h2 : IsGaloisConjugate (-(1 + (-γ))) (-(1 + (1 + eta3))) :=
          isGaloisConjugate_neg (isGaloisConjugate_one_add hneg)
        have h3 : IsGaloisConjugate (-(1 + (1 + eta3))) (eta3 + (-1 : ℂ) + (-1 : ℂ)⁻¹) := by
          have h6 := isGaloisConjugate_neg
            (isGaloisConjugate_one_add (isGaloisConjugate_one_add isGaloisConjugate_eta3_neg))
          rwa [show -(1 + (1 + -eta3)) = eta3 + (-1 : ℂ) + (-1 : ℂ)⁻¹ by norm_num] at h6
        rw [show γ + (-1 : ℂ) = -(1 + -γ) by ring]
        exact h2.trans h3
  · omega

/-- Adding `ω + ω⁻¹` to a `RealFiveRootCases` element of `numRoots ≤ 3` stays in
`RealFiveRootCases` (when `numRoots` increases by 2). -/
private lemma fiveRoots_step_add_symm {γ ω : ℂ} (hω : IsRootOfUnity ω)
    (hγ_cls : RealFiveRootCases γ) (hinc : numRoots (γ + (ω + ω⁻¹)) = numRoots γ + 2)
    (hle5 : numRoots (γ + (ω + ω⁻¹)) ≤ 5) :
    RealFiveRootCases (γ + (ω + ω⁻¹)) := by
  rcases hγ_cls with ⟨h1, rfl | rfl⟩ | ⟨h2, ω₁, hω₁, rfl⟩ | ⟨h3, ω₁, hω₁, rfl | rfl⟩ |
      ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h3, hη⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
  · right; right; left; refine ⟨by omega, ω, hω, Or.inl (by ring)⟩
  · right; right; left; refine ⟨by omega, -ω, hω.neg, Or.inr (by rw [inv_neg]; ring)⟩
  · right; right; right; left
    refine ⟨by omega, ω₁, ω, hω₁, hω, by ring⟩
  · right; right; right; right; left
    refine ⟨by omega, ω₁, ω, hω₁, hω, Or.inl (by ring)⟩
  · right; right; right; right; left
    refine ⟨by omega, ω₁, -ω, hω₁, hω.neg, Or.inr (by rw [inv_neg]; ring)⟩
  · omega
  · omega
  · right; right; right; right; right; right; right
    refine ⟨by omega, Or.inl ?_⟩
    obtain ⟨ω', hω', hconj⟩ := isGaloisConjugate_eta3_add_symm hη hω
    refine ⟨ω', hω', ?_⟩
    simpa only [add_assoc] using hconj
  · omega
  · omega

/-- Sum over a part `P` vanishes when the `orderEmbOfFin` restriction of `v` is minimal. -/
private lemma fiveRoots_finset_sum_zero_of_min {n : ℕ} {v : Fin n → ℂ} {P : Finset (Fin n)}
    (hminP : rootsOfUnity.IsMinimalVanishingRootSum (fun j => v (P.orderEmbOfFin rfl j))) :
    ∑ x ∈ P, v x = 0 := by
  rw [← hminP.isVanishingRootSum.sum_eq_zero]
  refine Finset.sum_bij (fun x hx => (P.orderIsoOfFin rfl).symm ⟨x, hx⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congr_arg Subtype.val ((P.orderIsoOfFin rfl).symm.injective h))
    (fun j _ => ⟨(P.orderIsoOfFin rfl j).val, (P.orderIsoOfFin rfl j).property,
      (P.orderIsoOfFin rfl).symm_apply_apply j⟩)
    (fun x hx => by
      dsimp only [Finset.orderEmbOfFin_apply]
      have h := congr_arg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
      exact congr_arg v h.symm)

/-- `numRoots` of a finite sum of roots of unity over `S : Finset (Fin k)` is at most
`S.card`. -/
private lemma fiveRoots_numRoots_le_card_of_sum {k : ℕ} {S : Finset (Fin k)} {f : Fin k → ℂ}
    (hf : ∀ i, IsRootOfUnity (f i)) {z : ℂ} (hz : z = ∑ i ∈ S, f i) :
    numRoots z ≤ S.card := by
  let e := S.equivFin.symm
  refine numRoots_le_of_sum (fun j => f (e j).val) (fun j => hf _) ?_
  rw [hz]
  exact Finset.sum_bij (fun j _ => (e j).val) (fun j _ => (e j).property)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)

/-- `numRoots` of the sum of two finite sums of roots of unity is at most the sum of their
cardinalities. -/
private lemma fiveRoots_numRoots_le_card_add_of_sum {k : ℕ} {S T : Finset (Fin k)}
    {f g : Fin k → ℂ} (hf : ∀ i, IsRootOfUnity (f i)) (hg : ∀ i, IsRootOfUnity (g i))
    {z : ℂ} (hz : z = ∑ i ∈ S, f i + ∑ i ∈ T, g i) :
    numRoots z ≤ S.card + T.card := by
  let e1 := S.equivFin.symm
  let e2 := T.equivFin.symm
  refine numRoots_le_of_sum (Fin.append (fun j => f (e1 j).val) (fun j => g (e2 j).val))
    (fun j => Fin.addCases (fun i => by simp [hf _]) (fun i => by simp [hg _]) j) ?_
  rw [Fin.sum_univ_add, hz]
  congr 1
  · simp only [Fin.append_left]
    exact Finset.sum_bij (fun j _ => (e1 j).val) (fun j _ => (e1 j).property)
      (fun _ _ _ _ h => e1.injective (Subtype.ext h))
      (fun i hi => ⟨e1.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  · simp only [Fin.append_right]
    exact Finset.sum_bij (fun j _ => (e2 j).val) (fun j _ => (e2 j).property)
      (fun _ _ _ _ h => e2.injective (Subtype.ext h))
      (fun i hi => ⟨e2.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)

/-- Step A of Lemma 4.1.3: every minimal vanishing part `P` of `Fin.append ξ' (fun i => -(ξ' i)⁻¹)`
has even cardinality when `β = ∑ ξ' i` is real with `numRoots β = k`. -/
private lemma fiveRoots_part_even {k : ℕ} {β : ℂ} {ξ' : Fin k → ℂ}
    (hξ' : ∀ i, IsRootOfUnity (ξ' i)) (hreal : β.im = 0) (hk : numRoots β = k)
    (hβ_sum' : β = ∑ i : Fin k, ξ' i) {P : Finset (Fin (k + k))}
    (hminP : rootsOfUnity.IsMinimalVanishingRootSum
      (fun j => (Fin.append ξ' (fun i => -(ξ' i)⁻¹)) (P.orderEmbOfFin rfl j))) :
    Even P.card := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  let A : Finset (Fin k) := Finset.univ.filter fun i => Fin.castAdd k i ∈ P
  let B : Finset (Fin k) := Finset.univ.filter fun i => Fin.natAdd k i ∈ P
  have hdisj : Disjoint (A.image (Fin.castAdd k)) (B.image (Fin.natAdd k)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
    have hval := congr_arg Fin.val hj
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  have hP_eq : P = A.image (Fin.castAdd k) ∪ B.image (Fin.natAdd k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hx => Fin.addCases (fun i hi => Or.inl ⟨i, hi, rfl⟩)
      (fun i hi => Or.inr ⟨i, hi, rfl⟩) x hx,
      fun h => by rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi⟩
  have hP_card : P.card = A.card + B.card := by
    rw [hP_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective k k),
      Finset.card_image_of_injective _ (Fin.natAdd_injective k k)]
  have hP_sum0 : ∑ i ∈ A, ξ' i = ∑ i ∈ B, (ξ' i)⁻¹ := by
    have hsumP := fiveRoots_finset_sum_zero_of_min hminP
    rw [hP_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective k k h),
      Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective k k h)] at hsumP
    simp only [Fin.append_left, Fin.append_right, Finset.sum_neg_distrib] at hsumP
    linear_combination hsumP
  have hne_ab : A.card ≠ B.card := by rcases hodd with ⟨m, hm⟩; omega
  rcases lt_or_gt_of_ne hne_ab with hlt | hgt
  · have hβ_alt : β = ∑ i ∈ Finset.univ \ B, (ξ' i)⁻¹ + ∑ i ∈ A, ξ' i := by
      have hstar : β = ∑ i : Fin k, (ξ' i)⁻¹ := by
        calc β = star β := (Complex.conj_eq_iff_im.mpr hreal).symm
          _ = ∑ i : Fin k, star (ξ' i) := by rw [hβ_sum', star_sum]
          _ = ∑ i : Fin k, (ξ' i)⁻¹ := Finset.sum_congr rfl fun i _ => (hξ' i).star_eq_inv
      rw [hstar, ← Finset.sum_sdiff (Finset.subset_univ B), hP_sum0]
    have hle := fiveRoots_numRoots_le_card_add_of_sum (fun i => (hξ' i).inv) hξ' hβ_alt
    have hcard_sdiff : (Finset.univ \ B).card = k - B.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
    have hBle : B.card ≤ k := by simpa using Finset.card_le_univ B
    omega
  · have hβ_alt : β = ∑ i ∈ Finset.univ \ A, ξ' i + ∑ i ∈ B, (ξ' i)⁻¹ := by
      rw [hβ_sum', ← Finset.sum_sdiff (Finset.subset_univ A), hP_sum0]
    have hle := fiveRoots_numRoots_le_card_add_of_sum hξ' (fun i => (hξ' i).inv) hβ_alt
    have hcard_sdiff : (Finset.univ \ A).card = k - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    have hAle : A.card ≤ k := by simpa using Finset.card_le_univ A
    omega

/-- Step B cross-term induction step for Lemma 4.1.3: given `ξ' i + (-(ξ' j)⁻¹) = 0`,
reduce `β` to a smaller sum of roots of unity and conclude `RealFiveRootCases β`. -/
private lemma fiveRoots_step_cross {k : ℕ} {β : ℂ} {ξ' : Fin k → ℂ}
    (hk_pos : 0 < k) (hk5 : k ≤ 5) (hreal : β.im = 0) (hk : numRoots β = k)
    (hξ' : ∀ i, IsRootOfUnity (ξ' i)) (hβ_sum' : β = ∑ i : Fin k, ξ' i)
    (ih : ∀ m < k, m ≤ 5 → ∀ γ : ℂ, IsCyclotomicInt γ → γ ≠ 0 → γ.im = 0 →
      numRoots γ = m → RealFiveRootCases γ)
    {i j : Fin k} (hij : ξ' i + (-(ξ' j)⁻¹) = 0) : RealFiveRootCases β := by
  by_cases heq : i = j
  · subst heq
    have hsq : ξ' i ^ 2 = 1 := by
      have h1 : ξ' i = (ξ' i)⁻¹ := by linear_combination hij
      calc ξ' i ^ 2 = ξ' i * ξ' i := sq _
        _ = ξ' i * (ξ' i)⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ (hξ' i).ne_zero
    have hε : ξ' i = 1 ∨ ξ' i = -1 := sq_eq_one_iff.mp hsq
    let γ : ℂ := ∑ t ∈ Finset.univ.erase i, ξ' t
    have hβ_eq : β = γ + ξ' i := by
      rw [hβ_sum', ← Finset.add_sum_erase Finset.univ ξ' (Finset.mem_univ i), add_comm]
    have hγ_ci : IsCyclotomicInt γ :=
      IsCyclotomicInt.sum _ fun t _ => IsCyclotomicInt.of_isRootOfUnity (hξ' t)
    have hγ_real : γ.im = 0 := by
      have hε_im : (ξ' i).im = 0 := by rcases hε with h | h <;> simp [h]
      have h1 := congr_arg Complex.im hβ_eq
      simp only [hreal, Complex.add_im, hε_im, add_zero] at h1; exact h1.symm
    have hγ_le : numRoots γ ≤ k - 1 := by
      have h1 := fiveRoots_numRoots_le_card_of_sum hξ' (z := γ) rfl
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hγ_ge : k - 1 ≤ numRoots γ := by
      have htri := numRoots_add_le hγ_ci (IsCyclotomicInt.of_isRootOfUnity (hξ' i))
      rw [← hβ_eq, hk, (numRoots_eq_one_iff (IsCyclotomicInt.of_isRootOfUnity (hξ' i))).mpr
        (hξ' i)] at htri
      omega
    have hγ_num : numRoots γ = k - 1 := le_antisymm hγ_le hγ_ge
    by_cases hk1 : k = 1
    · left
      have hγ0 : γ = 0 := (numRoots_eq_zero_iff hγ_ci).mp (by omega)
      have hβ_simp : β = ξ' i := by rw [hβ_eq, hγ0, zero_add]
      exact ⟨by omega, hβ_simp ▸ hε⟩
    · have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, numRoots_zero] at hγ_num; omega
      have hγ_cls := ih (k - 1) (by omega) (by omega) γ hγ_ci hγ_ne hγ_real hγ_num
      rw [hβ_eq]
      exact fiveRoots_step_add_pm_one hε hγ_cls (by rw [← hβ_eq, hk, hγ_num]; omega)
        (by rw [← hβ_eq, hk]; exact hk5)
  · have hξj : ξ' j = (ξ' i)⁻¹ := by
      have h1 : ξ' i = (ξ' j)⁻¹ := by linear_combination hij
      rw [h1, inv_inv]
    let S2 : Finset (Fin k) := (Finset.univ.erase i).erase j
    let γ : ℂ := ∑ t ∈ S2, ξ' t
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩
    have hβ_eq : β = γ + (ξ' i + (ξ' i)⁻¹) := by
      have h1 := Finset.add_sum_erase Finset.univ ξ' (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i) ξ' hj_mem
      rw [hβ_sum', ← h1, ← h2, hξj]; dsimp only [γ, S2]; ring
    have hγ_ci : IsCyclotomicInt γ :=
      IsCyclotomicInt.sum _ fun t _ => IsCyclotomicInt.of_isRootOfUnity (hξ' t)
    have hpair_real : (ξ' i + (ξ' i)⁻¹).im = 0 := by rw [← (hξ' i).star_eq_inv]; simp
    have hγ_real : γ.im = 0 := by
      have h1 := congr_arg Complex.im hβ_eq
      simp only [hreal, Complex.add_im, hpair_real, add_zero] at h1; exact h1.symm
    have hS2_card : S2.card = k - 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
    have hγ_le : numRoots γ ≤ k - 2 := by
      have h1 := fiveRoots_numRoots_le_card_of_sum hξ' (z := γ) rfl; omega
    have hγ_ge : k - 2 ≤ numRoots γ := by
      have hpair_ci : IsCyclotomicInt (ξ' i + (ξ' i)⁻¹) :=
        (IsCyclotomicInt.of_isRootOfUnity (hξ' i)).add
          (IsCyclotomicInt.of_isRootOfUnity (hξ' i).inv)
      have htri := numRoots_add_le hγ_ci hpair_ci
      have hpair_le2 : numRoots (ξ' i + (ξ' i)⁻¹) ≤ 2 :=
        numRoots_le_of_sum ![ξ' i, (ξ' i)⁻¹]
          (fun t => by fin_cases t <;> [exact hξ' i; exact (hξ' i).inv])
          (by rw [Fin.sum_univ_two]; rfl)
      rw [← hβ_eq, hk] at htri; omega
    have hγ_num : numRoots γ = k - 2 := le_antisymm hγ_le hγ_ge
    have hk2_ge : 2 ≤ k := by
      have hcard : ({i, j} : Finset (Fin k)).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_univ _
      rw [Finset.card_pair heq, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard
    by_cases hk2 : k = 2
    · right; left
      have hγ0 : γ = 0 := (numRoots_eq_zero_iff hγ_ci).mp (by omega)
      exact ⟨by omega, ξ' i, hξ' i, by rw [hβ_eq, hγ0, zero_add]⟩
    · have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, numRoots_zero] at hγ_num; omega
      have hγ_cls := ih (k - 2) (by omega) (by omega) γ hγ_ci hγ_ne hγ_real hγ_num
      rw [hβ_eq]
      exact fiveRoots_step_add_symm (hξ' i) hγ_cls (by rw [← hβ_eq, hk, hγ_num]; omega)
        (by rw [← hβ_eq, hk]; exact hk5)

/-- Step C (minimality): if a partition of `Fin (k + k)` (`0 < k ≤ 5`) into minimal vanishing parts
has all parts even and none of size `2`, then `v` itself is minimal. -/
private lemma fiveRoots_minimal_of_no_pair {k : ℕ} {v : Fin (k + k) → ℂ}
    (hk_pos : 0 < k) (hk5 : k ≤ 5) {parts : Finset (Finset (Fin (k + k)))}
    (hparts_ne : ∀ P ∈ parts, P.Nonempty)
    (hparts_disj : (parts : Set (Finset (Fin (k + k)))).PairwiseDisjoint id)
    (hparts_bi : parts.biUnion id = Finset.univ)
    (hparts_min : ∀ P ∈ parts,
      rootsOfUnity.IsMinimalVanishingRootSum (fun j => v (P.orderEmbOfFin rfl j)))
    (hparts_even : ∀ P ∈ parts, Even P.card) (hno2 : ∀ P ∈ parts, P.card ≠ 2) :
    rootsOfUnity.IsMinimalVanishingRootSum v := by
  have hcard_sum : ∑ P ∈ parts, P.card = k + k := by
    have hc := Finset.card_biUnion (fun P hP Q hQ hne => hparts_disj hP hQ hne)
    rw [hparts_bi, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm
  have hne_ge6 : ∀ P ∈ parts, 6 ≤ P.card := by
    intro P hP
    have hpos : 0 < P.card := Finset.card_pos.mpr (hparts_ne P hP)
    have hminP := hparts_min P hP
    have hev := hparts_even P hP
    have hne2 := hno2 P hP
    have hne4 : P.card ≠ 4 := by
      intro h4
      let e : Fin 4 ≃ Fin P.card := finCongr h4.symm
      exact not_minimalVanishing_four _
        ((rootsOfUnity.isMinimalVanishingRootSum_comp_equiv_iff e).mpr hminP)
    rcases hev with ⟨m, hm⟩; omega
  have hcard1 : parts.card = 1 := by
    have hge : 6 * parts.card ≤ k + k := by
      calc 6 * parts.card = ∑ _P ∈ parts, 6 := by simp [mul_comm]
        _ ≤ ∑ P ∈ parts, P.card := Finset.sum_le_sum hne_ge6
        _ = k + k := hcard_sum
    have hpos : 0 < parts.card := by
      by_contra h0
      have hmt : parts = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hmt, Finset.sum_empty] at hcard_sum; omega
    omega
  obtain ⟨P₀, hP₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hP₀_mem : P₀ ∈ parts := hP₀_eq ▸ Finset.mem_singleton_self P₀
  have hP₀_univ : P₀ = Finset.univ := by
    rw [← hparts_bi, hP₀_eq, Finset.singleton_biUnion, id_eq]
  have hcard_eq : P₀.card = k + k := by rw [hP₀_univ, Finset.card_univ, Fintype.card_fin]
  let f_emb : Fin P₀.card → Fin (k + k) := fun j => (P₀.orderEmbOfFin rfl j)
  have hf_bij : Function.Bijective f_emb :=
    (Fintype.bijective_iff_injective_and_card f_emb).mpr
      ⟨(P₀.orderEmbOfFin rfl).injective, by rw [Fintype.card_fin, Fintype.card_fin, hcard_eq]⟩
  let e_bij : Fin (k + k) ≃ Fin P₀.card := (Equiv.ofBijective f_emb hf_bij).symm
  have hv_comp : v = (fun j => v (P₀.orderEmbOfFin rfl j)) ∘ e_bij := by
    ext x; dsimp only [Function.comp_def]
    exact congr_arg v ((Equiv.ofBijective f_emb hf_bij).apply_symm_apply x).symm
  rw [hv_comp]
  exact (rootsOfUnity.isMinimalVanishingRootSum_comp_equiv_iff e_bij).mpr (hparts_min P₀ hP₀_mem)

/-- Step C (classification): when `v = Fin.append ξ' (fun i => -(ξ' i)⁻¹)` is a minimal vanishing
sum of length `2k ≤ 10`, classify `β = ∑ ξ' i` via `minimalVanishing_even_le_ten_cosetSplit`. -/
private lemma fiveRoots_step_minimal {k : ℕ} {β : ℂ} {ξ' : Fin k → ℂ}
    (hk_pos : 0 < k) (hk5 : k ≤ 5) (hk : numRoots β = k)
    (hξ' : ∀ i, IsRootOfUnity (ξ' i)) (hβ_sum' : β = ∑ i : Fin k, ξ' i)
    (hv_min : rootsOfUnity.IsMinimalVanishingRootSum (Fin.append ξ' (fun i => -(ξ' i)⁻¹))) :
    RealFiveRootCases β := by
  let v : Fin (k + k) → ℂ := Fin.append ξ' (fun i => -(ξ' i)⁻¹)
  have hv_split : ∀ (ρ : ℂ),
      (Finset.univ.val.map fun j : Fin (k + k) => ρ * v j) =
      (Finset.univ.val.map fun i : Fin k => ρ * ξ' i) +
      (Finset.univ.val.map fun i : Fin k => -(ρ * (ξ' i)⁻¹)) := by
    intro ρ
    have hdisj : Disjoint (Finset.univ.image (Fin.castAdd k))
        (Finset.univ.image (Fin.natAdd k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
      have hval := congr_arg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
    have huniv : (Finset.univ : Finset (Fin (k + k))) =
        (Finset.univ.image (Fin.castAdd k)).disjUnion
          (Finset.univ.image (Fin.natAdd k)) hdisj := by
      ext x; simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_image, true_and,
        true_iff]
      exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) x
    conv_lhs => rw [huniv, Finset.disjUnion_val]
    rw [Multiset.map_add,
      Finset.image_val_of_injOn (fun _ _ _ _ h => Fin.castAdd_injective k k h),
      Finset.image_val_of_injOn (fun _ _ _ _ h => Fin.natAdd_injective k k h),
      Multiset.map_map, Multiset.map_map]
    congr 1
    · exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp_def, v, Fin.append_left]
    · exact Multiset.map_congr rfl fun i _ => by
        simp only [Function.comp_def, v, Fin.append_right]; ring
  have heq_mult : ∀ {m : ℕ} {η : Fin m → ℂ}, EqUpToRotPerm v η →
      ∃ ρ : ℂ, IsRootOfUnity ρ ∧
        (Finset.univ.val.map fun i : Fin k => ρ * ξ' i) +
        (Finset.univ.val.map fun i : Fin k => -(ρ * (ξ' i)⁻¹)) =
        Finset.univ.val.map η := by
    intro m η h
    rcases eqUpToRotPerm_iff.mp h with ⟨ρ, σ, hρ, hσ⟩
    refine ⟨ρ, hρ, ?_⟩
    rw [← hv_split ρ, show (fun j => ρ * v j) = η ∘ σ from funext hσ, ← Multiset.map_map]
    have hσu : Finset.univ.val.map σ = (Finset.univ : Finset (Fin m)).val := by
      have him : Finset.univ.image σ = Finset.univ := Finset.image_univ_of_surjective σ.surjective
      conv_rhs => rw [← him]
      exact (Finset.image_val_of_injOn (fun _ _ _ _ h => σ.injective h)).symm
    rw [hσu]
  rcases minimalVanishing_even_le_ten_cosetSplit hv_min (by omega) (by omega) ⟨k, rfl⟩ with
    ⟨h2, _⟩ | ⟨h6, hpoo6⟩ | ⟨h8, hpoo8a | hsplit5⟩ | ⟨h10, hpoo10a | hsplit7⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    have hv0 := hv_min.isVanishingRootSum.sum_eq_zero
    rw [Fin.sum_univ_two] at hv0
    have hξ0 : ξ' 0 = (ξ' 0)⁻¹ := by
      have h1 : Fin.append ξ' (fun i => -(ξ' i)⁻¹) 0 = ξ' 0 := rfl
      have h2 : Fin.append ξ' (fun i => -(ξ' i)⁻¹) 1 = -(ξ' 0)⁻¹ := rfl
      rw [h1, h2] at hv0; linear_combination hv0
    have hsq : ξ' 0 ^ 2 = 1 := by
      calc ξ' 0 ^ 2 = ξ' 0 * ξ' 0 := sq _
        _ = ξ' 0 * (ξ' 0)⁻¹ := by rw [← hξ0]
        _ = 1 := mul_inv_cancel₀ (hξ' 0).ne_zero
    left; rw [hβ_sum', Fin.sum_univ_one]
    exact ⟨by simpa [hβ_sum'] using hk, sq_eq_one_iff.mp hsq⟩
  · have hk3 : k = 3 := by omega
    subst hk3
    obtain ⟨ρ, hρ, hm⟩ := heq_mult hpoo6
    right; right; right; right; right; left
    exact ⟨hk, hβ_sum' ▸ real_case_vanishingSum6 hξ' hρ hm⟩
  · have hk4 : k = 4 := by omega
    subst hk4
    obtain ⟨ρ, hρ, hm⟩ := heq_mult hpoo8a
    right; right; right; right; right; right; left
    rcases real_case_vanishingSum8a hξ' hρ hm with h7a | h7b
    · exact ⟨hk, Or.inl (hβ_sum' ▸ h7a)⟩
    · exact ⟨hk, Or.inr (Or.inl (hβ_sum' ▸ h7b))⟩
  · have hk4 : k = 4 := by omega
    subst hk4
    rcases isFiveCosetSplit_iff.mp hsplit5 with ⟨D, ρ, hρ, hm⟩
    rw [hv_split ρ] at hm
    obtain ⟨ω₁, ω₂, hω₁, hω₂, hsum⟩ := real_case_fiveCosetSplit hξ' (hβ_sum' ▸ hk) hρ hm
    right; right; right; left
    exact ⟨hk, ω₁, ω₂, hω₁, hω₂, hβ_sum'.trans hsum⟩
  · have hk5' : k = 5 := by omega
    subst hk5'
    obtain ⟨ρ, hρ, hm⟩ := heq_mult hpoo10a
    right; right; right; right; right; right; right
    rcases real_case_vanishingSum10a hξ' hρ hm with h1 | h2
    · exact ⟨hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hβ_sum' ▸ h1))))))))⟩
    · exact ⟨hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hβ_sum' ▸ h2))))))))⟩
  · have hk5' : k = 5 := by omega
    subst hk5'
    rcases isSevenCosetSplit_iff.mp hsplit7 with ⟨D, ρ, hρ, hm⟩
    rw [hv_split ρ] at hm
    right; right; right; right; right; right; right
    rcases real_case_sevenCosetSplit hξ' (hβ_sum' ▸ hk) hρ hm with h8d | h8e
    · exact ⟨hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hβ_sum' ▸ h8d))))))⟩
    · exact ⟨hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hβ_sum' ▸ h8e)))))))⟩

/-- **Lemma 4.1.3.** Let `β ≠ 0` be a real cyclotomic integer with `numRoots β ≤ 5`. Then
`RealFiveRootCases β` holds, that is, one of:
1. `numRoots β = 1` and `β = ±1`;
2. `numRoots β = 2` and `β = ω + ω⁻¹`;
3. `numRoots β = 3` and `β = ±(ω + ω⁻¹ + 1)`;
4. `numRoots β = 4` and `β = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹`;
5. `numRoots β = 5` and `β = ±(ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ + 1)`;
6. `numRoots β = 3` and `β` is Galois conjugate to `eta3`;
7. `numRoots β = 4` and `β` is Galois conjugate to `gamma7a`, `gamma7b` or `±(1 + eta3)`;
8. `numRoots β = 5` and `β` is Galois conjugate to `eta3 + ω + ω⁻¹`, `±(1 + gamma7a)`,
   `±(1 + gamma7b)`, `gamma8d`, `gamma8e`, `gamma10a1` or `gamma10a2`;

where `ω`, `ω₁`, `ω₂` denote roots of unity.

This differs from the statement in the paper: the alternatives `gamma10a1` and `gamma10a2` in
item (8) are not in the paper's list, although the paper's proof produces them. -/
theorem real_numRoots_le_five_cases {β : ℂ} (hβ : IsCyclotomicInt β) (hne : β ≠ 0)
    (hreal : β.im = 0)
    (hnum : numRoots β ≤ 5) : RealFiveRootCases β := by
  suffices ∀ k : ℕ, k ≤ 5 → ∀ β : ℂ, IsCyclotomicInt β → β ≠ 0 → β.im = 0 →
      numRoots β = k → RealFiveRootCases β from this (numRoots β) hnum β hβ hne hreal rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk5 β hβ hne hreal hk
    have hk_pos : 0 < k := by have := numRoots_pos_of_ne_zero hβ hne; omega
    obtain ⟨ξ, hξ, hβ_sum⟩ := numRoots_mem_of_isCyclotomicInt hβ
    let e_k : Fin k ≃ Fin (numRoots β) := finCongr hk.symm
    let ξ' : Fin k → ℂ := ξ ∘ e_k
    have hξ' : ∀ i : Fin k, IsRootOfUnity (ξ' i) := fun i => hξ (e_k i)
    have hβ_sum' : β = ∑ i : Fin k, ξ' i := by rw [hβ_sum]; exact (Equiv.sum_comp e_k ξ).symm
    let v : Fin (k + k) → ℂ := Fin.append ξ' (fun i => -(ξ' i)⁻¹)
    have hv_van : rootsOfUnity.IsVanishingRootSum v := by
      rw [rootsOfUnity.isVanishingRootSum_iff]
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [v, Fin.append_left]; exact isRootOfUnity_iff_isOfFinOrder.mp (hξ' i)
        · simp only [v, Fin.append_right]; exact isRootOfUnity_iff_isOfFinOrder.mp (hξ' i).inv.neg
      · rw [Fin.sum_univ_add]
        have hL : ∑ i : Fin k, v (Fin.castAdd k i) = β := by
          simp only [v, Fin.append_left]; exact hβ_sum'.symm
        have hR : ∑ i : Fin k, v (Fin.natAdd k i) = -star β := by
          simp only [v, Fin.append_right, Finset.sum_neg_distrib]
          congr 1; rw [hβ_sum', star_sum]
          exact Finset.sum_congr rfl fun i _ => (hξ' i).star_eq_inv.symm
        rw [hL, hR, Complex.star_def, Complex.conj_eq_iff_im.mpr hreal, add_neg_cancel]
    obtain ⟨parts, hparts_ne, hparts_disj, hparts_bi, hparts_min⟩ :=
      (rootsOfUnity.isVanishingRootSum_iff_exists_partition (ζ := v)).mp hv_van
    have hparts_even : ∀ P ∈ parts, Even P.card := fun P hP =>
      fiveRoots_part_even hξ' hreal hk hβ_sum' (hparts_min P hP)
    by_cases hex2 : ∃ P ∈ parts, P.card = 2
    · rcases hex2 with ⟨P, hP, hP2⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
      have hsum2 : v x + v y = 0 := by
        have hsumP := fiveRoots_finset_sum_zero_of_min (hparts_min {x, y} hP)
        rwa [Finset.sum_pair hxy] at hsumP
      have hcancel : ∀ (i j : Fin k), i ≠ j → ξ' i + ξ' j = 0 → False := by
        intro i j hij h0
        let S2 : Finset (Fin k) := (Finset.univ.erase i).erase j
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hβ_alt : β = ∑ t ∈ S2, ξ' t := by
          have h1 := Finset.add_sum_erase Finset.univ ξ' (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) ξ' hj_mem
          rw [hβ_sum', ← h1, ← h2]; dsimp only [S2]; linear_combination h0
        have hle := fiveRoots_numRoots_le_card_of_sum hξ' hβ_alt
        have hS2_card : S2.card = k - 2 := by
          rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]; omega
        have hk2_ge : 2 ≤ k := by
          have hcard : ({i, j} : Finset (Fin k)).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_univ _
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard
        omega
      refine Fin.addCases (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) y)
        (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) y) x hxy hsum2
      · intro hxy' h0
        simp only [v, Fin.append_left] at h0
        exact False.elim (hcancel i j (fun h => hxy' (congr_arg _ h)) h0)
      · intro _ h0
        simp only [v, Fin.append_left, Fin.append_right] at h0
        exact fiveRoots_step_cross hk_pos hk5 hreal hk hξ' hβ_sum' ih h0
      · intro _ h0
        simp only [v, Fin.append_left, Fin.append_right] at h0
        exact fiveRoots_step_cross hk_pos hk5 hreal hk hξ' hβ_sum' ih (i := j) (j := i)
          (by linear_combination h0)
      · intro hxy' h0
        simp only [v, Fin.append_right] at h0
        have hstar0 : ξ' i + ξ' j = 0 := by
          have h1 := congr_arg star h0
          rw [star_add, star_neg, star_neg, star_zero, ← (hξ' i).star_eq_inv,
            ← (hξ' j).star_eq_inv, star_star, star_star] at h1
          linear_combination -h1
        exact False.elim (hcancel i j (fun h => hxy' (congr_arg _ h)) hstar0)
    · push Not at hex2
      have hv_min := fiveRoots_minimal_of_no_pair hk_pos hk5 hparts_ne hparts_disj hparts_bi
        hparts_min hparts_even hex2
      exact fiveRoots_step_minimal hk_pos hk5 hk hξ' hβ_sum' hv_min

/-! ### Realness and a lower bound for the house of `gamma10a1` and `gamma10a2` -/

private lemma cos_two_pi_div_seven_lt : 4 * Real.cos (2 * Real.pi / 7) < 2.53 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hx0 : (0 : ℝ) ≤ 2 * Real.pi / 7 := by positivity
  have hx1 : (2 * Real.pi / 7 : ℝ) ≤ 1 := by linarith [Real.pi_lt_d4]
  have hb := Real.cos_bound (x := 2 * Real.pi / 7) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [abs_le, abs_of_nonneg hx0] at hb
  have hcos_le : Real.cos (2 * Real.pi / 7) ≤ 1 - (2 * Real.pi / 7) ^ 2 / 2 +
      (2 * Real.pi / 7) ^ 4 * (5 / 96) := by linarith [hb.right]
  have hx_ge : (0.897 : ℝ) < 2 * Real.pi / 7 := by linarith
  have hx_le : (2 * Real.pi / 7 : ℝ) < 0.898 := by linarith [Real.pi_lt_d4]
  have hx2_ge : (0.897 : ℝ) ^ 2 < (2 * Real.pi / 7) ^ 2 := by nlinarith
  have hx4_le : (2 * Real.pi / 7) ^ 4 < (0.898 : ℝ) ^ 4 := by
    have h2 : (2 * Real.pi / 7) ^ 2 < (0.898 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * Real.pi / 7)]
  nlinarith

private lemma re_zeta140_pow (k : ℕ) :
    (zeta 140 ^ k).re = Real.cos (2 * Real.pi * k / 140) := by
  rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
  have hexp : (k : ℂ) * (2 * Real.pi * Complex.I / (140 : ℕ)) =
      ((2 * Real.pi * k / 140 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- `gamma10a1` is a real cyclotomic integer with `numRoots gamma10a1 ≤ 5` and
`4 * cos (2 * π / 7) < house gamma10a1`. The paper reports `house gamma10a1 = 3.7294849…`; only
the stated lower bound is proved, and `numRoots gamma10a1 = 5` is not proved. -/
theorem gamma10a1_real_and_house_gt :
    IsCyclotomicInt gamma10a1 ∧ gamma10a1.im = 0 ∧ numRoots gamma10a1 ≤ 5 ∧
      4 * Real.cos (2 * Real.pi / 7) < house gamma10a1 := by
  have h140 : gamma10a1 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 95 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a1_def]
    have hz4 : zeta 4 = zeta 140 ^ 35 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
    have hz7 : zeta 7 = zeta 140 ^ 20 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
    have hz5 : zeta 5 = zeta 140 ^ 28 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 28) (by norm_num) (by norm_num)
    have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 3 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have hci : IsCyclotomicInt gamma10a1 := by
    rw [h140]
    exact ((((isCyclotomicInt_zeta_pow 140 (by norm_num) 55).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 75)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 95)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 133)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 21)
  have hnum : numRoots gamma10a1 ≤ 5 := by
    rw [h140]
    exact numRoots_le_of_sum
      ![zeta 140 ^ 55, zeta 140 ^ 75, zeta 140 ^ 95, zeta 140 ^ 133, zeta 140 ^ 21]
      (fun i => by fin_cases i <;> exact isRootOfUnity_zeta_pow 140 (by norm_num) _)
      (by rw [Fin.sum_univ_five]; rfl)
  have hreal : gamma10a1.im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, gamma10a1_def]
    have h7 : zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = -1 := by
      have h1 : (zeta 7 - 1) * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
          zeta 7 ^ 5 + zeta 7 ^ 6) = zeta 7 ^ 7 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 7 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      linear_combination (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have h5 : zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = -1 := by
      have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
          zeta 5 ^ 5 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 5 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      linear_combination (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have hsz4 : star (zeta 4) = -(zeta 4) := by
      rw [(isRootOfUnity_zeta (by norm_num : 0 < 4)).star_eq_inv]
      have hz4sq : zeta 4 ^ 2 = -1 := by
        rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
        have h2 : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
          push_cast; ring
        rw [h2, Complex.exp_pi_mul_I]
      exact (eq_inv_of_mul_eq_one_right (by calc zeta 4 * -(zeta 4) = -(zeta 4 ^ 2) := by ring
        _ = 1 := by rw [hz4sq]; norm_num)).symm
    have hsz7 : ∀ k : ℕ, k ≤ 7 → star (zeta 7 ^ k) = zeta 7 ^ (7 - k) := fun k hk => by
      rw [star_pow, (isRootOfUnity_zeta (by norm_num : 0 < 7)).star_eq_inv, inv_pow]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← pow_add, Nat.add_sub_cancel' hk, zeta_pow_self])).symm
    have hsz5 : ∀ k : ℕ, k ≤ 5 → star (zeta 5 ^ k) = zeta 5 ^ (5 - k) := fun k hk => by
      rw [star_pow, (isRootOfUnity_zeta (by norm_num : 0 < 5)).star_eq_inv, inv_pow]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← pow_add, Nat.add_sub_cancel' hk, zeta_pow_self])).symm
    have hsz7_1 : star (zeta 7) = zeta 7 ^ 6 := by simpa using hsz7 1 (by norm_num)
    have hsz5_1 : star (zeta 5) = zeta 5 ^ 4 := by simpa using hsz5 1 (by norm_num)
    simp only [star_mul', star_sub, star_add, hsz4, hsz7_1, hsz7 2 (by norm_num),
      hsz7 3 (by norm_num), hsz5_1, hsz5 2 (by norm_num)]
    linear_combination -zeta 4 * (h7 - h5)
  refine ⟨hci, hreal, hnum, ?_⟩
  let u : (ZMod 140)ˣ := ZMod.unitOfCoprime 99 (by decide)
  have hle_house : ‖Complex.cyclotomicRingHom 140 u gamma10a1‖ ≤ house gamma10a1 :=
    norm_le_house hci.isAlgebraic (cyclotomicRingHom_mem_rootSet u hci.isAlgebraic)
  have hre_le : (Complex.cyclotomicRingHom 140 u gamma10a1).re ≤
      ‖Complex.cyclotomicRingHom 140 u gamma10a1‖ := Complex.re_le_norm _
  have hre_eq : (Complex.cyclotomicRingHom 140 u gamma10a1).re =
      Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 14) + Real.cos (5 * Real.pi / 14) +
      Real.cos (Real.pi / 10) + Real.cos (3 * Real.pi / 10) := by
    rw [h140, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow]
    have hu : (u : ZMod 140).val = 99 := by decide
    rw [hu]
    simp only [Complex.add_re, Nat.reduceMul, Nat.reduceMod, re_zeta140_pow]
    have h125 : Real.cos (2 * Real.pi * (125 : ℕ) / 140) = Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (125 : ℕ) / 140 = -(3 * Real.pi / 14) + 2 * Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h5 : Real.cos (2 * Real.pi * (5 : ℕ) / 140) = Real.cos (Real.pi / 14) := by
      congr 1; push_cast; ring
    have h25 : Real.cos (2 * Real.pi * (25 : ℕ) / 140) = Real.cos (5 * Real.pi / 14) := by
      congr 1; push_cast; ring
    have h7 : Real.cos (2 * Real.pi * (7 : ℕ) / 140) = Real.cos (Real.pi / 10) := by
      congr 1; push_cast; ring
    have h119 : Real.cos (2 * Real.pi * (119 : ℕ) / 140) = Real.cos (3 * Real.pi / 10) := by
      have : 2 * Real.pi * (119 : ℕ) / 140 = -(3 * Real.pi / 10) + 2 * Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [h125, h5, h25, h7, h119]
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.7 : ℝ) < Real.cos (3 * Real.pi / 14) := by nlinarith [hcos_lb (3 * Real.pi / 14)]
  have hc2 : (0.9 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hc3 : (0 : ℝ) < Real.cos (5 * Real.pi / 14) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc4 : (0.9 : ℝ) < Real.cos (Real.pi / 10) := by nlinarith [hcos_lb (Real.pi / 10)]
  have hc5 : (0.5 : ℝ) < Real.cos (3 * Real.pi / 10) := by nlinarith [hcos_lb (3 * Real.pi / 10)]
  linarith [cos_two_pi_div_seven_lt]

/-- `gamma10a2` is a real cyclotomic integer with `numRoots gamma10a2 ≤ 5` and
`4 * cos (2 * π / 7) < house gamma10a2`. The paper reports `house gamma10a2 = 2.861717…`; only
the stated lower bound is proved, and `numRoots gamma10a2 = 5` is not proved. -/
theorem gamma10a2_real_and_house_gt :
    IsCyclotomicInt gamma10a2 ∧ gamma10a2.im = 0 ∧ numRoots gamma10a2 ≤ 5 ∧
      4 * Real.cos (2 * Real.pi / 7) < house gamma10a2 := by
  have h140 : gamma10a2 = zeta 140 ^ 55 + zeta 140 ^ 75 + zeta 140 ^ 115 +
      zeta 140 ^ 133 + zeta 140 ^ 21 := by
    rw [gamma10a2_def]
    have hz4 : zeta 4 = zeta 140 ^ 35 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 35) (by norm_num) (by norm_num)
    have hz7 : zeta 7 = zeta 140 ^ 20 :=
      zeta_eq_zeta_mul_pow (d := 7) (k := 20) (by norm_num) (by norm_num)
    have hz5 : zeta 5 = zeta 140 ^ 28 :=
      zeta_eq_zeta_mul_pow (d := 5) (k := 28) (by norm_num) (by norm_num)
    have hm1 : (-1 : ℂ) = zeta 140 ^ 70 := neg_one_eq_zeta_even 70 (by norm_num)
    calc zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)
        = zeta 4 * zeta 7 + zeta 4 * zeta 7 ^ 2 + zeta 4 * zeta 7 ^ 4 +
          (zeta 4 * (-1) * zeta 5) + (zeta 4 * (-1) * zeta 5 ^ 2) := by ring
      _ = _ := by simp only [hz4, hz7, hz5, hm1, ← pow_mul, zeta_mul_zeta_pow]
  have hci : IsCyclotomicInt gamma10a2 := by
    rw [h140]
    exact ((((isCyclotomicInt_zeta_pow 140 (by norm_num) 55).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 75)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 115)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 133)).add
      (isCyclotomicInt_zeta_pow 140 (by norm_num) 21)
  have hnum : numRoots gamma10a2 ≤ 5 := by
    rw [h140]
    exact numRoots_le_of_sum
      ![zeta 140 ^ 55, zeta 140 ^ 75, zeta 140 ^ 115, zeta 140 ^ 133, zeta 140 ^ 21]
      (fun i => by fin_cases i <;> exact isRootOfUnity_zeta_pow 140 (by norm_num) _)
      (by rw [Fin.sum_univ_five]; rfl)
  have hreal : gamma10a2.im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, gamma10a2_def]
    have h7 : zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 + zeta 7 ^ 5 + zeta 7 ^ 6 = -1 := by
      have h1 : (zeta 7 - 1) * (1 + zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 + zeta 7 ^ 4 +
          zeta 7 ^ 5 + zeta 7 ^ 6) = zeta 7 ^ 7 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 7 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      linear_combination (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have h5 : zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = -1 := by
      have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
          zeta 5 ^ 5 - 1 := by ring
      rw [zeta_pow_self, sub_self] at h1
      have hne : zeta 5 ≠ 1 := by
        intro h; have := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
          (by simpa using h); norm_num at this
      linear_combination (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    have hsz4 : star (zeta 4) = -(zeta 4) := by
      rw [(isRootOfUnity_zeta (by norm_num : 0 < 4)).star_eq_inv]
      have hz4sq : zeta 4 ^ 2 = -1 := by
        rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
        have h2 : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
          push_cast; ring
        rw [h2, Complex.exp_pi_mul_I]
      exact (eq_inv_of_mul_eq_one_right (by calc zeta 4 * -(zeta 4) = -(zeta 4 ^ 2) := by ring
        _ = 1 := by rw [hz4sq]; norm_num)).symm
    have hsz7 : ∀ k : ℕ, k ≤ 7 → star (zeta 7 ^ k) = zeta 7 ^ (7 - k) := fun k hk => by
      rw [star_pow, (isRootOfUnity_zeta (by norm_num : 0 < 7)).star_eq_inv, inv_pow]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← pow_add, Nat.add_sub_cancel' hk, zeta_pow_self])).symm
    have hsz5 : ∀ k : ℕ, k ≤ 5 → star (zeta 5 ^ k) = zeta 5 ^ (5 - k) := fun k hk => by
      rw [star_pow, (isRootOfUnity_zeta (by norm_num : 0 < 5)).star_eq_inv, inv_pow]
      exact (eq_inv_of_mul_eq_one_right (by
        rw [← pow_add, Nat.add_sub_cancel' hk, zeta_pow_self])).symm
    have hsz7_1 : star (zeta 7) = zeta 7 ^ 6 := by simpa using hsz7 1 (by norm_num)
    have hsz5_1 : star (zeta 5) = zeta 5 ^ 4 := by simpa using hsz5 1 (by norm_num)
    simp only [star_mul', star_sub, star_add, hsz4, hsz7_1, hsz7 2 (by norm_num),
      hsz7 4 (by norm_num), hsz5_1, hsz5 2 (by norm_num)]
    linear_combination -zeta 4 * (h7 - h5)
  refine ⟨hci, hreal, hnum, ?_⟩
  let u : (ZMod 140)ˣ := ZMod.unitOfCoprime 99 (by decide)
  have hle_house : ‖Complex.cyclotomicRingHom 140 u gamma10a2‖ ≤ house gamma10a2 :=
    norm_le_house hci.isAlgebraic (cyclotomicRingHom_mem_rootSet u hci.isAlgebraic)
  have hre_le : (Complex.cyclotomicRingHom 140 u gamma10a2).re ≤
      ‖Complex.cyclotomicRingHom 140 u gamma10a2‖ := Complex.re_le_norm _
  have hre_eq : (Complex.cyclotomicRingHom 140 u gamma10a2).re =
      Real.cos (3 * Real.pi / 14) + Real.cos (Real.pi / 14) - Real.sin (Real.pi / 7) +
      Real.cos (Real.pi / 10) + Real.cos (3 * Real.pi / 10) := by
    rw [h140, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
      cyclotomicRingHom_zeta_pow]
    have hu : (u : ZMod 140).val = 99 := by decide
    rw [hu]
    simp only [Complex.add_re, Nat.reduceMul, Nat.reduceMod, re_zeta140_pow]
    have h125 : Real.cos (2 * Real.pi * (125 : ℕ) / 140) = Real.cos (3 * Real.pi / 14) := by
      have : 2 * Real.pi * (125 : ℕ) / 140 = -(3 * Real.pi / 14) + 2 * Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    have h5 : Real.cos (2 * Real.pi * (5 : ℕ) / 140) = Real.cos (Real.pi / 14) := by
      congr 1; push_cast; ring
    have h45 : Real.cos (2 * Real.pi * (45 : ℕ) / 140) = -Real.sin (Real.pi / 7) := by
      have : 2 * Real.pi * (45 : ℕ) / 140 = Real.pi / 7 + Real.pi / 2 := by push_cast; ring
      rw [this, Real.cos_add_pi_div_two]
    have h7 : Real.cos (2 * Real.pi * (7 : ℕ) / 140) = Real.cos (Real.pi / 10) := by
      congr 1; push_cast; ring
    have h119 : Real.cos (2 * Real.pi * (119 : ℕ) / 140) = Real.cos (3 * Real.pi / 10) := by
      have : 2 * Real.pi * (119 : ℕ) / 140 = -(3 * Real.pi / 10) + 2 * Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [h125, h5, h45, h7, h119]; ring
  have hcos_lb : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x => Real.one_sub_sq_div_two_le_cos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : (0.77 : ℝ) < Real.cos (3 * Real.pi / 14) := by nlinarith [hcos_lb (3 * Real.pi / 14)]
  have hc2 : (0.97 : ℝ) < Real.cos (Real.pi / 14) := by nlinarith [hcos_lb (Real.pi / 14)]
  have hs3 : Real.sin (Real.pi / 7) ≤ Real.pi / 7 := Real.sin_le (by positivity)
  have hc4 : (0.95 : ℝ) < Real.cos (Real.pi / 10) := by nlinarith [hcos_lb (Real.pi / 10)]
  have hc5 : (0.55 : ℝ) < Real.cos (3 * Real.pi / 10) := by nlinarith [hcos_lb (3 * Real.pi / 10)]
  linarith [cos_two_pi_div_seven_lt]

end Papers.arxiv_1004_0665
