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

public import Papers.arxiv_1004_0665.VanishingSumsClass

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Section 4.1 (cont.): Lemma 4.1.3 — Real Cyclotomic Integers with $\mathscr{N}(\beta) \le 5$

This module formalizes **Lemma 4.1.3** (`lemma_84`) of Calegari–Morrison–Snyder
(arXiv:1004.0665v2) completely under standard Lean axioms, classifying all nonzero real cyclotomic
integers $\beta$ with $\mathscr{N}(\beta) \le 5$.

We also include unconditional witnesses (`gamma10a1_real_and_large_house`,
`gamma10a2_real_and_large_house`) for the two genuine real $\mathscr{N}(\beta) = 5$ Galois orbits
arising from the $\zeta_7/\zeta_{10}$ 10-term vanishing sum (`pooSum10a`) that are computed in the
manuscript's proof of Lemma 4.1.3 (lines 566–570) and omitted from item (8) of the statement; both
have house $> 4\cos(2\pi/7)$ so all downstream results are unaffected.
-/

public section

open scoped BigOperators ComplexConjugate Polynomial
open Complex

namespace Papers.arxiv_1004_0665

/-! ### 1. Named exceptional real cyclotomic integers from Lemma 4.1.3 -/

/-- $\eta_3 = \zeta_{12} + \zeta_{20} + \zeta_{20}^{17}$ (Lemma 4.1.3 item (6)). -/
noncomputable def eta3 : ℂ := zeta 12 + zeta 20 + zeta 20 ^ 17

lemma eta3_def : eta3 = zeta 12 + zeta 20 + zeta 20 ^ 17 := by rfl

/-- $\gamma_{7a} = \zeta_{84}^{-9} + \zeta_{84}^{-7} + \zeta_{84}^3 + \zeta_{84}^{15}$
(Lemma 4.1.3 item (7a)). -/
noncomputable def gamma7a : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (15 : ℤ)

lemma gamma7a_def : gamma7a =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (15 : ℤ) := by rfl

/-- $\gamma_{7b} = \zeta_{84}^{-9} + \zeta_{84}^{-7} + \zeta_{84}^3 + \zeta_{84}^{27}$
(Lemma 4.1.3 item (7b), equal to $(\sqrt{3} + \sqrt{7})/2$). -/
noncomputable def gamma7b : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ)

lemma gamma7b_def : gamma7b =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (27 : ℤ) := by rfl

/-- $\gamma_{8d} = \zeta_{84}^{-9} + \zeta_{84}^{-7} + \zeta_{84} + \zeta_{84}^3
+ \zeta_{84}^{13}$ (Lemma 4.1.3 item (8d)). -/
noncomputable def gamma8d : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (13 : ℤ)

lemma gamma8d_def : gamma8d =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 + zeta 84 ^ (3 : ℤ) + zeta 84 ^ (13 : ℤ) := by
  rfl

/-- $\gamma_{8e} = \zeta_{84}^{-9} + \zeta_{84}^{-7} + \zeta_{84}^{15} + \zeta_{84}^{25}
+ \zeta_{84}^{73}$ (Lemma 4.1.3 item (8e)). -/
noncomputable def gamma8e : ℂ :=
  zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (15 : ℤ) +
    zeta 84 ^ (25 : ℤ) + zeta 84 ^ (73 : ℤ)

lemma gamma8e_def : gamma8e =
    zeta 84 ^ (-9 : ℤ) + zeta 84 ^ (-7 : ℤ) + zeta 84 ^ (15 : ℤ) +
      zeta 84 ^ (25 : ℤ) + zeta 84 ^ (73 : ℤ) := by rfl

/-- First real 5-root orbit from `pooSum10a` (computed in the proof of Lemma 4.1.3,
lines 566–570, house $\approx 3.7295$). -/
noncomputable def gamma10a1 : ℂ :=
  zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2)

lemma gamma10a1_def : gamma10a1 =
    zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 3 - zeta 5 - zeta 5 ^ 2) := by rfl

/-- Second real 5-root orbit from `pooSum10a` (computed in the proof of Lemma 4.1.3,
lines 566–570, house $\approx 2.8617$). -/
noncomputable def gamma10a2 : ℂ :=
  zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2)

lemma gamma10a2_def : gamma10a2 =
    zeta 4 * (zeta 7 + zeta 7 ^ 2 + zeta 7 ^ 4 - zeta 5 - zeta 5 ^ 2) := by rfl

lemma isCyclotomicInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsCyclotomicInt (f i)) : IsCyclotomicInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCyclotomicInt.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Galois-conjugacy closure lemmas -/

lemma isGaloisConjugate_neg {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsGaloisConjugate (-α) (-β) := by
  rcases isGaloisConjugate_iff.mp h with ⟨hα, hmp⟩
  have hna : IsAlgebraic ℚ (-α) := hα.neg
  have hroot : Polynomial.aeval (-β) (minpoly ℚ (-α)) = 0 := by
    let p : ℚ[X] := minpoly ℚ (-α)
    have hpα : Polynomial.aeval α (p.comp (-Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
      exact minpoly.aeval ℚ (-α)
    have hdvd : minpoly ℚ α ∣ p.comp (-Polynomial.X) := minpoly.dvd ℚ α hpα
    rw [hmp] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hqβ := congr_arg (Polynomial.aeval β) hq
    rw [map_mul, minpoly.aeval, zero_mul, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hqβ
    exact hqβ
  exact (isGaloisConjugate_iff_mem_rootSet hna).mpr
    ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hna.isIntegral)).mpr hroot)

lemma isGaloisConjugate_one_add {α β : ℂ} (h : IsGaloisConjugate α β) :
    IsGaloisConjugate (1 + α) (1 + β) := by
  rcases isGaloisConjugate_iff.mp h with ⟨hα, hmp⟩
  have h1a : IsAlgebraic ℚ (1 + α) := isAlgebraic_one.add hα
  have hroot : Polynomial.aeval (1 + β) (minpoly ℚ (1 + α)) = 0 := by
    let p : ℚ[X] := minpoly ℚ (1 + α)
    have hpα : Polynomial.aeval α (p.comp (1 + Polynomial.X)) = 0 := by
      rw [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X]
      exact minpoly.aeval ℚ (1 + α)
    have hdvd : minpoly ℚ α ∣ p.comp (1 + Polynomial.X) := minpoly.dvd ℚ α hpα
    rw [hmp] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hqβ := congr_arg (Polynomial.aeval β) hq
    rw [map_mul, minpoly.aeval, zero_mul, Polynomial.aeval_comp, map_add, map_one,
      Polynomial.aeval_X] at hqβ
    exact hqβ
  exact (isGaloisConjugate_iff_mem_rootSet h1a).mpr
    ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero h1a.isIntegral)).mpr hroot)

lemma isCyclotomicInt_zeta_pow (N : ℕ) (hN : 0 < N) (a : ℕ) :
    IsCyclotomicInt (zeta N ^ a) :=
  IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a)

private lemma isCyclotomicInt_zeta_zpow (N : ℕ) (hN : 0 < N) (z : ℤ) :
    IsCyclotomicInt (zeta N ^ z) :=
  IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_zpow N hN z)

private lemma mem_cyclotomic_zeta_pow {N : ℕ} (hN : 0 < N) (a : ℕ) :
    zeta N ^ a ∈ Complex.cyclotomicIntermediateField N := by
  have : NeZero N := ⟨hN.ne'⟩
  exact pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (zeta_pow_self N)) a

private lemma mem_cyclotomic_zeta_zpow {N : ℕ} (hN : 0 < N) (z : ℤ) :
    zeta N ^ z ∈ Complex.cyclotomicIntermediateField N := by
  rw [zeta_zpow_eq_pow hN]; exact mem_cyclotomic_zeta_pow hN _

private lemma cyclotomicRingHom_zeta_zpow {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (z : ℤ) :
    Complex.cyclotomicRingHom N u (zeta N ^ z) =
      zeta N ^ ((u : ZMod N).val * (z % (N : ℤ)).toNat % N) := by
  have hN : 0 < N := NeZero.pos N
  rw [zeta_zpow_eq_pow hN, cyclotomicRingHom_zeta_pow]

/-- Convenience helper: given `N > 0`, `a : ℕ` with `Nat.Coprime a N`, and `x` algebraic over `ℚ`,
`cyclotomicRingHom N (ZMod.unitOfCoprime a hcop) x` is Galois conjugate to `x`. -/
lemma isGaloisConjugate_of_unit {N : ℕ} [NeZero N] (a : ℕ) (hcop : Nat.Coprime a N)
    {x y : ℂ} (hx : IsAlgebraic ℚ x)
    (heq : Complex.cyclotomicRingHom N (ZMod.unitOfCoprime a hcop) x = y) :
    IsGaloisConjugate x y := by
  rw [← heq]
  exact isGaloisConjugate_cyclotomicRingHom (ZMod.unitOfCoprime a hcop) hx

/-- `eta3` is Galois conjugate to `-eta3` (via `u = 31` in `(ZMod 60)ˣ`). -/
lemma isGaloisConjugate_eta3_neg : IsGaloisConjugate eta3 (-eta3) := by
  have heta_eq : eta3 = zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by
    unfold eta3
    rw [zeta_pow_eq_zeta_mul (d := 20) (k := 3) (a := 17) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num),
      zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)]
  have halg : IsAlgebraic ℚ eta3 := by
    rw [heta_eq]
    exact (((isCyclotomicInt_zeta_pow 60 (by norm_num) 5).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 60 (by norm_num) 51)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 60) 31 (by decide) halg ?_
  rw [heta_eq, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 31 (by decide : Nat.Coprime 31 60) : ZMod 60)).val = 31 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 60 ^ 30 := neg_one_eq_zeta_even 30 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 60 ^ k) = zeta 60 ^ ((30 + k) % 60) := fun k => by
    calc -(zeta 60 ^ k) = (-1 : ℂ) * zeta 60 ^ k := by ring
      _ = zeta 60 ^ 30 * zeta 60 ^ k := by rw [hm1]
      _ = zeta 60 ^ ((30 + k) % 60) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, hneg 5, hneg 3, hneg 51]

/-- `gamma7a` is Galois conjugate to `-gamma7a` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma7a_neg : IsGaloisConjugate gamma7a (-gamma7a) := by
  have h7a_eq : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
    unfold gamma7a
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma7a := by
    rw [h7a_eq]
    exact ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h7a_eq, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 3, hneg 15]

/-- `gamma7b` is Galois conjugate to `-gamma7b` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma7b_neg : IsGaloisConjugate gamma7b (-gamma7b) := by
  have h7b_eq : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
    unfold gamma7b
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma7b := by
    rw [h7b_eq]
    exact ((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 27)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h7b_eq, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 3, hneg 27]

/-- `gamma8d` is Galois conjugate to `-gamma8d` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma8d_neg : IsGaloisConjugate gamma8d (-gamma8d) := by
  have h8d_eq : gamma8d =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 1 + zeta 84 ^ 3 + zeta 84 ^ 13 := by
    unfold gamma8d
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num), pow_one]
    norm_num
  have halg : IsAlgebraic ℚ gamma8d := by
    rw [h8d_eq]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 1)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 3)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 13)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h8d_eq, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 1, hneg 3, hneg 13]

/-- `gamma8e` is Galois conjugate to `-gamma8e` (via `u = 43` in `(ZMod 84)ˣ`). -/
lemma isGaloisConjugate_gamma8e_neg : IsGaloisConjugate gamma8e (-gamma8e) := by
  have h8e_eq : gamma8e =
      zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 15 + zeta 84 ^ 25 + zeta 84 ^ 73 := by
    unfold gamma8e
    rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
      zeta_zpow_eq_pow (by norm_num)]
    norm_num
  have halg : IsAlgebraic ℚ gamma8e := by
    rw [h8e_eq]
    exact (((((isCyclotomicInt_zeta_pow 84 (by norm_num) 75).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 77)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 15)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 25)).add
      (isCyclotomicInt_zeta_pow 84 (by norm_num) 73)).isAlgebraic
  refine isGaloisConjugate_of_unit (N := 84) 43 (by decide) halg ?_
  rw [h8e_eq, map_add, map_add, map_add, map_add, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
    cyclotomicRingHom_zeta_pow]
  have hu : ((ZMod.unitOfCoprime 43 (by decide : Nat.Coprime 43 84) : ZMod 84)).val = 43 := by
    decide
  rw [hu]
  have hm1 : (-1 : ℂ) = zeta 84 ^ 42 := neg_one_eq_zeta_even 42 (by norm_num)
  have hneg : ∀ k : ℕ, -(zeta 84 ^ k) = zeta 84 ^ ((42 + k) % 84) := fun k => by
    calc -(zeta 84 ^ k) = (-1 : ℂ) * zeta 84 ^ k := by ring
      _ = zeta 84 ^ 42 * zeta 84 ^ k := by rw [hm1]
      _ = zeta 84 ^ ((42 + k) % 84) := zeta_mul_zeta_pow
  rw [neg_add, neg_add, neg_add, neg_add, hneg 75, hneg 77, hneg 15, hneg 25, hneg 73]

/-! ### 3. General pairing infrastructure for `β - conj β = 0` -/

/-- If `A + B = P` as multisets where `P` consists of `k` pairwise-distinct conjugate pairs
`((pairs j).1, (pairs j).2)` with `(pairs j).1 * (pairs j).2 = 1`, `A = {ρ ξ_i}`,
`B = {-ρ ξ_i⁻¹}`, and `-ρ^2 = 1`, then `A` picks exactly one element from each pair. -/
lemma multiset_pairing_choice {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρsq : -(ρ ^ 2) = 1)
    {pairs : Fin k → ℂ × ℂ}
    (hprod : ∀ j, (pairs j).1 * (pairs j).2 = 1)
    (hnodup : ((Finset.univ.val.map fun j => (pairs j).1) +
      (Finset.univ.val.map fun j => (pairs j).2)).Nodup)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (Finset.univ.val.map fun j => (pairs j).1) +
          (Finset.univ.val.map fun j => (pairs j).2)) :
    ∃ s : Fin k → Bool,
      ∑ i : Fin k, ρ * ξ i = ∑ j : Fin k, if s j then (pairs j).1 else (pairs j).2 := by
  classical
  let A : Multiset ℂ := Finset.univ.val.map fun i => ρ * ξ i
  let B : Multiset ℂ := Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)
  let P : Multiset ℂ := (Finset.univ.val.map fun j => (pairs j).1) +
    (Finset.univ.val.map fun j => (pairs j).2)
  have hAB : A + B = P := hm
  have hmem_inv : ∀ z : ℂ, z ∈ A ↔ z⁻¹ ∈ B := by
    intro z
    simp only [A, B, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      have h1 : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 * 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero]
          _ = 1 := mul_one 1
      exact eq_inv_of_mul_eq_one_right h1
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : (-(ρ * (ξ i)⁻¹)) * (ρ * ξ i) = 1 := by
        calc (-(ρ * (ξ i)⁻¹)) * (ρ * ξ i) = (-(ρ ^ 2)) * ((ξ i)⁻¹ * ξ i) := by ring
          _ = 1 * 1 := by rw [hρsq, inv_mul_cancel₀ (hξ i).ne_zero]
          _ = 1 := mul_one 1
      have h2 : (-(ρ * (ξ i)⁻¹))⁻¹ = ρ * ξ i := (eq_inv_of_mul_eq_one_right h1).symm
      rw [← h2, hi, inv_inv]
  have hchoose : ∀ j : Fin k,
      ((pairs j).1 ∈ A ∧ (pairs j).2 ∉ A) ∨ ((pairs j).2 ∈ A ∧ (pairs j).1 ∉ A) := by
    intro j
    have h1P : (pairs j).1 ∈ P :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
    have hinv_eq : (pairs j).2 = ((pairs j).1)⁻¹ := eq_inv_of_mul_eq_one_right (hprod j)
    have hcount2 : Multiset.count (pairs j).2 P = 1 := by
      have h2P : (pairs j).2 ∈ P :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
      exact (Multiset.nodup_iff_count_eq_one.mp hnodup) _ h2P
    have hcount1 : Multiset.count (pairs j).1 P = 1 :=
      (Multiset.nodup_iff_count_eq_one.mp hnodup) _ h1P
    rw [← hAB, Multiset.mem_add] at h1P
    rcases h1P with h1A | h1B
    · left
      refine ⟨h1A, fun h2A => ?_⟩
      have h2B : (pairs j).2 ∈ B := by rw [hinv_eq]; exact (hmem_inv _).mp h1A
      have hge1 : 1 ≤ Multiset.count (pairs j).2 A := Multiset.count_pos.mpr h2A
      have hge2 : 1 ≤ Multiset.count (pairs j).2 B := Multiset.count_pos.mpr h2B
      rw [← hAB, Multiset.count_add] at hcount2
      omega
    · right
      have h2A : (pairs j).2 ∈ A := by
        have : ((pairs j).2)⁻¹ ∈ B := by rw [hinv_eq, inv_inv]; exact h1B
        exact (hmem_inv _).mpr this
      refine ⟨h2A, fun h1A => ?_⟩
      have hge1 : 1 ≤ Multiset.count (pairs j).1 A := Multiset.count_pos.mpr h1A
      have hge2 : 1 ≤ Multiset.count (pairs j).1 B := Multiset.count_pos.mpr h1B
      rw [← hAB, Multiset.count_add] at hcount1
      omega
  let s : Fin k → Bool := fun j => decide ((pairs j).1 ∈ A)
  refine ⟨s, ?_⟩
  let Q : Multiset ℂ := Finset.univ.val.map fun j => if s j then (pairs j).1 else (pairs j).2
  have hAQ : A = Q := by
    have hQ_sub : Q ≤ P := by
      rw [Multiset.le_iff_count]
      intro z
      simp only [Q, P, Multiset.count_add, Multiset.count_map, eq_comm (a := z)]
      change (Finset.univ.filter fun x =>
          (if s x = true then (pairs x).1 else (pairs x).2) = z).card ≤
        (Finset.univ.filter fun x => (pairs x).1 = z).card +
        (Finset.univ.filter fun x => (pairs x).2 = z).card
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      by_cases hs : s j = true <;> simp [hs]
    have hQ_nodup : Q.Nodup := Multiset.nodup_of_le hQ_sub hnodup
    have hQ_le_A : Q ≤ A := by
      rw [Multiset.le_iff_subset hQ_nodup]
      intro z hz
      simp only [Q, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨j, rfl⟩
      dsimp only [s]
      by_cases h1 : (pairs j).1 ∈ A
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ((hchoose j).resolve_left fun h => h1 h.1).1
    have hcard_eq : Q.card = A.card := by simp [Q, A]
    exact (Multiset.eq_of_le_of_card_le hQ_le_A hcard_eq.ge).symm
  have hsum := congr_arg Multiset.sum hAQ
  simpa [A, Q, Finset.sum] using hsum

lemma mul_inv_mem_of_pairing {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρ : IsRootOfUnity ρ) {S : Multiset ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S)
    {x : ℂ} (hx : x ∈ S) :
    (-(ρ ^ 2)) * x⁻¹ ∈ S := by
  rw [← hm, Multiset.mem_add] at hx ⊢
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · right; refine ⟨i, ?_⟩; field_simp [hρ.ne_zero, (hξ i).ne_zero]
  · left; refine ⟨i, ?_⟩; field_simp [hρ.ne_zero, (hξ i).ne_zero]

lemma prod_eq_of_pairing {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) {S : Multiset ℂ}
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S) :
    S.prod = (-(ρ ^ 2)) ^ k := by
  rw [← hm, Multiset.prod_add]
  change (∏ i : Fin k, ρ * ξ i) * (∏ i : Fin k, -(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) ^ k
  rw [← Finset.prod_mul_distrib]
  calc ∏ i : Fin k, (ρ * ξ i) * (-(ρ * (ξ i)⁻¹))
      = ∏ _i : Fin k, (-(ρ ^ 2)) := by
          apply Finset.prod_congr rfl; intro i _
          calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
            _ = -(ρ ^ 2) := by rw [mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
    _ = (-(ρ ^ 2)) ^ k := by simp

/-- If `-ρ^2 = 1`, then `ρ⁻¹ = zeta 4` or `ρ⁻¹ = -zeta 4`. -/
lemma inv_eq_pm_zeta4 {ρ : ℂ} (hρsq : -(ρ ^ 2) = 1) :
    ρ⁻¹ = zeta 4 ∨ ρ⁻¹ = -(zeta 4) := by
  have hz4 : zeta 4 ^ 2 = -1 := by
    have h1 : zeta 4 ^ 2 = zeta 4 ^ (2 : ℕ) := rfl
    rw [zeta_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h2, Complex.exp_pi_mul_I]
  have hne : ρ ≠ 0 := by intro h0; rw [h0] at hρsq; norm_num at hρsq
  have hinv_sq : (ρ⁻¹) ^ 2 = zeta 4 ^ 2 := by
    rw [inv_pow, hz4]
    have : ρ ^ 2 = -1 := by linear_combination -hρsq
    rw [this]; norm_num
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hinv_sq

/-- Helper: distinctness of powers of `zeta N` on a nodup list of exponents `< N`. -/
lemma nodup_map_zeta_pow {N : ℕ} (hN : 0 < N) {l : List ℕ}
    (hl : l.Nodup) (hlt : ∀ a ∈ l, a < N) :
    (l.map fun a => zeta N ^ a).Nodup := by
  rw [List.nodup_map_iff_inj_on hl]
  intro a ha b hb heq
  exact (isPrimitiveRoot_zeta hN).pow_inj (hlt a ha) (hlt b hb) heq

/-- Helper: `1 ∉ S` whenever `S` is `Nodup` and `A + B = S` with `-ρ^2 = 1`. -/
lemma one_not_mem_of_pairing_nodup {k : ℕ} {ξ : Fin k → ℂ} {ρ : ℂ}
    (hξ : ∀ i, IsRootOfUnity (ξ i)) (hρsq : -(ρ ^ 2) = 1) {S : Multiset ℂ}
    (hnodup : S.Nodup)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) = S) :
    (1 : ℂ) ∉ S := by
  intro h1
  have hcount : Multiset.count (1 : ℂ) S = 1 := (Multiset.nodup_iff_count_eq_one.mp hnodup) 1 h1
  rw [← hm, Multiset.mem_add] at h1
  have hboth : (1 : ℂ) ∈ (Finset.univ.val.map fun i => ρ * ξ i) ∧
      (1 : ℂ) ∈ (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at h1 ⊢
    rcases h1 with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨⟨i, hi⟩, ⟨i, ?_⟩⟩
      have hmul : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
      rwa [hi, one_mul] at hmul
    · refine ⟨⟨i, ?_⟩, ⟨i, hi⟩⟩
      have hmul : (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = 1 := by
        calc (ρ * ξ i) * (-(ρ * (ξ i)⁻¹)) = (-(ρ ^ 2)) * (ξ i * (ξ i)⁻¹) := by ring
          _ = 1 := by rw [hρsq, mul_inv_cancel₀ (hξ i).ne_zero, mul_one]
      rwa [hi, mul_one] at hmul
  have hc1 : 1 ≤ Multiset.count (1 : ℂ) (Finset.univ.val.map fun i => ρ * ξ i) :=
    Multiset.count_pos.mpr hboth.1
  have hc2 : 1 ≤ Multiset.count (1 : ℂ) (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) :=
    Multiset.count_pos.mpr hboth.2
  rw [← hm, Multiset.count_add] at hcount
  omega

/-- Helper: `numRoots β ≤ m` from an explicit `Fin m → ℂ` sum of roots of unity. -/
lemma numRoots_le_of_sum {β : ℂ} {m : ℕ} (f : Fin m → ℂ)
    (hf : ∀ i, IsRootOfUnity (f i)) (hsum : ∑ i, f i = β) : numRoots β ≤ m :=
  numRoots_le_of_eq_sum f hf hsum.symm

/-! ### 4. The five irreducible pairing cases of Lemma 4.1.3 -/

/-- Case $2k = 6$ (`pooSum6`): yields `IsGaloisConjugate β eta3`. -/
lemma real_case_pooSum6 {ξ : Fin 3 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          Finset.univ.val.map pooSum6) :
    IsGaloisConjugate (∑ i, ξ i) eta3 := by
  have hfin6 : (Finset.univ : Finset (Fin 6)).val = ↑([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
    decide
  have hS_list : Finset.univ.val.map pooSum6 =
      ↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) := by
    rw [hfin6, pooSum6_eq]; simp
  rw [hS_list] at hm
  -- Step 1: `(-ρ^2)^3 = 1` (product of `pooSum6` is `1`).
  have hc3 : (-(ρ ^ 2)) ^ 3 = 1 := by
    have hp := prod_eq_of_pairing hξ hm
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 6 * (zeta 6 ^ 5 * (zeta 5 * (zeta 5 ^ 2 * (zeta 5 ^ 3 * zeta 5 ^ 4)))) = 1 := by
      calc zeta 6 * (zeta 6 ^ 5 * (zeta 5 * (zeta 5 ^ 2 * (zeta 5 ^ 3 * zeta 5 ^ 4))))
          = zeta 6 ^ 6 * (zeta 5 ^ 5) ^ 2 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  -- Step 2: `(-ρ^2) * ζ_5⁻¹ ∈ S` forces `(-ρ^2) = 1`!
  have hc1 : -(ρ ^ 2) = 1 := by
    have hmem : (-(ρ ^ 2)) * (zeta 5)⁻¹ ∈
        (↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) :
          Multiset ℂ) :=
      mul_inv_mem_of_pairing hξ hρ hm (by simp)
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have h5_to_1' : ∀ y : ℂ, y ^ 5 = 1 → (-(ρ ^ 2)) * (zeta 5)⁻¹ = y → -(ρ ^ 2) = 1 := by
      intro y hy5 hy
      have hc_eq : -(ρ ^ 2) = y * zeta 5 := by
        have := congr_arg (· * zeta 5) hy
        simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 5)] using this
      have hc5 : (-(ρ ^ 2)) ^ 5 = 1 := by rw [hc_eq, mul_pow, hy5, zeta_pow_self, one_mul]
      have hc6 : (-(ρ ^ 2)) ^ 6 = 1 := by
        calc (-(ρ ^ 2)) ^ 6 = ((-(ρ ^ 2)) ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hc3, one_pow]
      have h1 : (-(ρ ^ 2)) ^ 5 * (-(ρ ^ 2)) = (-(ρ ^ 2)) ^ 6 := by ring
      rw [hc5, one_mul, hc6] at h1; exact h1
    have h6_imp : ∀ y : ℂ, y ^ 3 = -1 → (-(ρ ^ 2)) * (zeta 5)⁻¹ = y → False := by
      intro y hy3 hy
      have hc_eq : -(ρ ^ 2) = y * zeta 5 := by
        have := congr_arg (· * zeta 5) hy
        simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 5)] using this
      have h1 : (y * zeta 5) ^ 3 = 1 := hc_eq ▸ hc3
      rw [mul_pow, hy3] at h1
      have h2 : zeta 5 ^ 3 = -1 := by linear_combination -h1
      have h3 : (zeta 5 ^ 3) ^ 5 = (-1 : ℂ) ^ 5 := congr_arg (· ^ 5) h2
      rw [← pow_mul, show 3 * 5 = 5 * 3 from rfl, pow_mul, zeta_pow_self, one_pow] at h3
      norm_num at h3
    have hz6_3 : zeta 6 ^ 3 = -1 := (neg_one_eq_zeta_even 3 (by norm_num)).symm
    have hz65_3 : (zeta 6 ^ 5) ^ 3 = -1 := by
      calc (zeta 6 ^ 5) ^ 3 = (zeta 6 ^ 6) ^ 2 * zeta 6 ^ 3 := by ring
        _ = -1 := by rw [zeta_pow_self, one_pow, one_mul, hz6_3]
    rcases hmem with h | h | h | h | h | h
    · exact absurd h (fun h' => h6_imp _ hz6_3 h')
    · exact absurd h (fun h' => h6_imp _ hz65_3 h')
    · exact h5_to_1' _ (zeta_pow_self 5) h
    · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h5_to_1' _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  -- Step 3: Apply `multiset_pairing_choice` to the 3 conjugate pairs of `pooSum6`!
  let pairs : Fin 3 → ℂ × ℂ :=
    ![(zeta 6, zeta 6 ^ 5), (zeta 5, zeta 5 ^ 4), (zeta 5 ^ 2, zeta 5 ^ 3)]
  have hprod : ∀ j : Fin 3, (pairs j).1 * (pairs j).2 = 1 := by
    intro j; fin_cases j
    · change zeta 6 * zeta 6 ^ 5 = 1; rw [← pow_succ', zeta_pow_self]
    · change zeta 5 * zeta 5 ^ 4 = 1; rw [← pow_succ', zeta_pow_self]
    · change zeta 5 ^ 2 * zeta 5 ^ 3 = 1; rw [← pow_add, zeta_pow_self]
  have hP_eq : (Finset.univ.val.map fun j : Fin 3 => (pairs j).1) +
      (Finset.univ.val.map fun j : Fin 3 => (pairs j).2) =
      ↑([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) := by
    have hfin3 : (Finset.univ : Finset (Fin 3)).val = ↑([0, 1, 2] : List (Fin 3)) := by decide
    rw [hfin3]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 3 => (pairs j).1) +
      (Finset.univ.val.map fun j : Fin 3 => (pairs j).2)).Nodup := by
    rw [hP_eq]
    have h6_30 : ∀ a : ℕ, zeta 6 ^ a = zeta 30 ^ (5 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 6) (k := 5) (a := a) (by norm_num) (by norm_num)
    have h5_30 : ∀ a : ℕ, zeta 5 ^ a = zeta 30 ^ (6 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 5) (k := 6) (a := a) (by norm_num) (by norm_num)
    have hconv : ([zeta 6, zeta 6 ^ 5, zeta 5, zeta 5 ^ 2, zeta 5 ^ 3, zeta 5 ^ 4] : List ℂ) =
        ([5, 25, 6, 12, 18, 24] : List ℕ).map (fun a => zeta 30 ^ a) := by
      simp only [List.map_cons, List.map_nil]
      rw [h6_30 5, h5_30 2, h5_30 3, h5_30 4,
        show zeta 6 = zeta 30 ^ 5 by simpa using h6_30 1,
        show zeta 5 = zeta 30 ^ 6 by simpa using h5_30 1]
    rw [hconv, Multiset.coe_nodup]
    exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hm.trans hP_eq.symm)
  -- Express `∑ i, ξ i = ρ⁻¹ * (if s 0 then ζ_6 else ζ_6^5 + ...)` where `ρ⁻¹ = ±ζ_4`.
  have hβ_eq : ∑ i : Fin 3, ξ i = ρ⁻¹ * ∑ j : Fin 3, if s j then (pairs j).1 else (pairs j).2 := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]
  -- Every one of the 8 choices `s : Fin 3 → Bool` with `+ζ_4` maps to `eta3` via `(ZMod 60)ˣ`,
  -- and `-ζ_4` follows from `isGaloisConjugate_neg` + `isGaloisConjugate_eta3_neg`!
  have hpos : ∀ (b0 b1 b2 : Bool),
      IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
        (if b1 then zeta 5 else zeta 5 ^ 4) + (if b2 then zeta 5 ^ 2 else zeta 5 ^ 3))) eta3 := by
    -- Express every term as a power of `zeta 60`!
    have hz4 : zeta 4 = zeta 60 ^ 15 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 15) (by norm_num) (by norm_num)
    have hz6 : zeta 6 = zeta 60 ^ 10 :=
      zeta_eq_zeta_mul_pow (d := 6) (k := 10) (by norm_num) (by norm_num)
    have hz65 : zeta 6 ^ 5 = zeta 60 ^ 50 := by
      simpa using zeta_pow_eq_zeta_mul (d := 6) (k := 10) (a := 5) (by norm_num) (by norm_num)
    have hz5 : ∀ a : ℕ, zeta 5 ^ a = zeta 60 ^ (12 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 5) (k := 12) (a := a) (by norm_num) (by norm_num)
    have heta60 : eta3 = zeta 60 ^ 5 + zeta 60 ^ 3 + zeta 60 ^ 51 := by
      unfold eta3
      rw [zeta_pow_eq_zeta_mul (d := 20) (k := 3) (a := 17) (by norm_num) (by norm_num),
        zeta_eq_zeta_mul_pow (d := 12) (k := 5) (by norm_num) (by norm_num),
        zeta_eq_zeta_mul_pow (d := 20) (k := 3) (by norm_num) (by norm_num)]
    have hcheck : ∀ (a b c u : ℕ) (hcop : Nat.Coprime u 60),
        (u * a % 60 = 5 ∧ ((u * b % 60 = 3 ∧ u * c % 60 = 51) ∨
          (u * b % 60 = 51 ∧ u * c % 60 = 3))) →
        IsGaloisConjugate (zeta 60 ^ a + zeta 60 ^ b + zeta 60 ^ c) eta3 := by
      intro a b c u hcop hcond
      have halg : IsAlgebraic ℚ (zeta 60 ^ a + zeta 60 ^ b + zeta 60 ^ c) :=
        (((isCyclotomicInt_zeta_pow 60 (by norm_num) a).add
          (isCyclotomicInt_zeta_pow 60 (by norm_num) b)).add
          (isCyclotomicInt_zeta_pow 60 (by norm_num) c)).isAlgebraic
      refine isGaloisConjugate_of_unit (N := 60) u hcop halg ?_
      rw [map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
        cyclotomicRingHom_zeta_pow, heta60]
      have hu : ((ZMod.unitOfCoprime u hcop : ZMod 60)).val = u % 60 := by
        simp [ZMod.unitOfCoprime, ZMod.val_natCast]
      rw [hu, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
      rcases hcond with ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
      · rw [ha, hb, hc]
      · rw [ha, hb, hc]; ring
    intro b0 b1 b2
    have hsimp : zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
        (if b1 then zeta 5 else zeta 5 ^ 4) + (if b2 then zeta 5 ^ 2 else zeta 5 ^ 3)) =
        zeta 60 ^ ((15 + if b0 then 10 else 50) % 60) +
        zeta 60 ^ ((15 + if b1 then 12 else 48) % 60) +
        zeta 60 ^ ((15 + if b2 then 24 else 36) % 60) := by
      have hz51 : zeta 5 = zeta 60 ^ 12 := by simpa using hz5 1
      rw [mul_add, mul_add, hz4]
      cases b0 <;> cases b1 <;> cases b2 <;>
        simp only [↓reduceIte, Bool.false_eq_true, hz6, hz51, ← pow_mul, zeta_mul_zeta_pow]
    rw [hsimp]
    -- All 8 combinations of `(b0, b1, b2)` have an explicit `u ∈ (ZMod 60)ˣ`!
    cases b0 <;> cases b1 <;> cases b2
    · exact hcheck _ _ _ 1 (by decide) (by decide)
    · exact hcheck _ _ _ 37 (by decide) (by decide)
    · exact hcheck _ _ _ 13 (by decide) (by decide)
    · exact hcheck _ _ _ 49 (by decide) (by decide)
    · exact hcheck _ _ _ 41 (by decide) (by decide)
    · exact hcheck _ _ _ 17 (by decide) (by decide)
    · exact hcheck _ _ _ 53 (by decide) (by decide)
    · exact hcheck _ _ _ 29 (by decide) (by decide)
  rw [hβ_eq, Fin.sum_univ_three]
  change IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 5 else zeta 5 ^ 4) + (if s 2 then zeta 5 ^ 2 else zeta 5 ^ 3))) eta3
  rcases inv_eq_pm_zeta4 hc1 with hρ4 | hρ4
  · rw [hρ4]; exact hpos (s 0) (s 1) (s 2)
  · rw [hρ4, neg_mul]
    exact (isGaloisConjugate_neg (hpos (s 0) (s 1) (s 2))).trans isGaloisConjugate_eta3_neg.symm

/-- Case $2k = 8$ (`pooSum8a`): yields `IsGaloisConjugate β gamma7a` or `gamma7b`. -/
lemma real_case_pooSum8a {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          Finset.univ.val.map pooSum8a) :
    IsGaloisConjugate (∑ i, ξ i) gamma7a ∨ IsGaloisConjugate (∑ i, ξ i) gamma7b := by
  have hfin8 : (Finset.univ : Finset (Fin 8)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
  have hS_list : Finset.univ.val.map pooSum8a =
      ↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
         zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) := by
    rw [hfin8, pooSum8a_eq]; simp
  rw [hS_list] at hm
  have hc4 : (-(ρ ^ 2)) ^ 4 = 1 := by
    have hp := prod_eq_of_pairing hξ hm
    rw [Multiset.prod_coe] at hp
    simp only [List.prod_cons, List.prod_nil, mul_one] at hp
    have h1 : zeta 6 * (zeta 6 ^ 5 * (zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 *
        (zeta 7 ^ 4 * (zeta 7 ^ 5 * zeta 7 ^ 6)))))) = 1 := by
      calc zeta 6 * (zeta 6 ^ 5 * (zeta 7 * (zeta 7 ^ 2 * (zeta 7 ^ 3 *
              (zeta 7 ^ 4 * (zeta 7 ^ 5 * zeta 7 ^ 6))))))
          = zeta 6 ^ 6 * (zeta 7 ^ 7) ^ 3 := by ring
        _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
    exact hp.symm.trans h1
  have hc1 : -(ρ ^ 2) = 1 := by
    have hmem : (-(ρ ^ 2)) * (zeta 7)⁻¹ ∈
        (↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
            zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) : Multiset ℂ) :=
      mul_inv_mem_of_pairing hξ hρ hm (by simp)
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have h7_to_1 : ∀ y : ℂ, y ^ 7 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → -(ρ ^ 2) = 1 := by
      intro y hy7 hy
      have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
        have := congr_arg (· * zeta 7) hy
        simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
      have hc7 : (-(ρ ^ 2)) ^ 7 = 1 := by rw [hc_eq, mul_pow, hy7, zeta_pow_self, one_mul]
      have hc8 : (-(ρ ^ 2)) ^ 8 = 1 := by
        calc (-(ρ ^ 2)) ^ 8 = ((-(ρ ^ 2)) ^ 4) ^ 2 := by ring
          _ = 1 := by rw [hc4, one_pow]
      have h1 : (-(ρ ^ 2)) ^ 7 * (-(ρ ^ 2)) = (-(ρ ^ 2)) ^ 8 := by ring
      rw [hc7, one_mul, hc8] at h1; exact h1
    have h6_imp : ∀ y : ℂ, y ^ 6 = 1 → (-(ρ ^ 2)) * (zeta 7)⁻¹ = y → False := by
      intro y hy6 hy
      have hc_eq : -(ρ ^ 2) = y * zeta 7 := by
        have := congr_arg (· * zeta 7) hy
        simpa [mul_assoc, inv_mul_cancel₀ (zeta_ne_zero 7)] using this
      have h1 : (y * zeta 7) ^ 12 = 1 := by
        calc (y * zeta 7) ^ 12 = ((-(ρ ^ 2)) ^ 4) ^ 3 := by rw [hc_eq]; ring
          _ = 1 := by rw [hc4, one_pow]
      rw [mul_pow, show y ^ 12 = (y ^ 6) ^ 2 by ring, hy6, one_pow, one_mul] at h1
      have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 7)).dvd_of_pow_eq_one 12 h1
      norm_num at hdvd
    have hz65 : (zeta 6 ^ 5) ^ 6 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
    rcases hmem with h | h | h | h | h | h | h | h
    · exact absurd h (h6_imp _ (zeta_pow_self 6))
    · exact absurd h (h6_imp _ hz65)
    · exact h7_to_1 _ (zeta_pow_self 7) h
    · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
    · exact h7_to_1 _ (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]) h
  let pairs : Fin 4 → ℂ × ℂ :=
    ![(zeta 6, zeta 6 ^ 5), (zeta 7, zeta 7 ^ 6), (zeta 7 ^ 2, zeta 7 ^ 5),
      (zeta 7 ^ 3, zeta 7 ^ 4)]
  have hprod : ∀ j : Fin 4, (pairs j).1 * (pairs j).2 = 1 := by
    intro j; fin_cases j
    · change zeta 6 * zeta 6 ^ 5 = 1; rw [← pow_succ', zeta_pow_self]
    · change zeta 7 * zeta 7 ^ 6 = 1; rw [← pow_succ', zeta_pow_self]
    · change zeta 7 ^ 2 * zeta 7 ^ 5 = 1; rw [← pow_add, zeta_pow_self]
    · change zeta 7 ^ 3 * zeta 7 ^ 4 = 1; rw [← pow_add, zeta_pow_self]
  have hP_eq : (Finset.univ.val.map fun j : Fin 4 => (pairs j).1) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).2) =
      ↑([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
         zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) := by
    have hfin4 : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := by decide
    rw [hfin4]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]; ring
  have hnodup : ((Finset.univ.val.map fun j : Fin 4 => (pairs j).1) +
      (Finset.univ.val.map fun j : Fin 4 => (pairs j).2)).Nodup := by
    rw [hP_eq]
    have h6_42 : ∀ a : ℕ, zeta 6 ^ a = zeta 42 ^ (7 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 6) (k := 7) (a := a) (by norm_num) (by norm_num)
    have h7_42 : ∀ a : ℕ, zeta 7 ^ a = zeta 42 ^ (6 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 7) (k := 6) (a := a) (by norm_num) (by norm_num)
    have hconv : ([zeta 6, zeta 6 ^ 5, zeta 7, zeta 7 ^ 2, zeta 7 ^ 3,
        zeta 7 ^ 4, zeta 7 ^ 5, zeta 7 ^ 6] : List ℂ) =
        ([7, 35, 6, 12, 18, 24, 30, 36] : List ℕ).map (fun a => zeta 42 ^ a) := by
      simp only [List.map_cons, List.map_nil]
      rw [h6_42 5, h7_42 2, h7_42 3, h7_42 4, h7_42 5, h7_42 6,
        show zeta 6 = zeta 42 ^ 7 by simpa using h6_42 1,
        show zeta 7 = zeta 42 ^ 6 by simpa using h7_42 1]
    rw [hconv, Multiset.coe_nodup]
    exact nodup_map_zeta_pow (N := 42) (by norm_num) (by decide) (by decide)
  obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hm.trans hP_eq.symm)
  have hβ_eq : ∑ i : Fin 4, ξ i = ρ⁻¹ * ∑ j : Fin 4, if s j then (pairs j).1 else (pairs j).2 := by
    rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ.ne_zero, one_mul]
  -- Reduce the 16 sign choices `(b0, b1, b2, b3)` to `gamma7a` or `gamma7b` via `(ZMod 84)ˣ`!
  have hpos : ∀ (b0 b1 b2 b3 : Bool),
      IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
        (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
        (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7a ∨
      IsGaloisConjugate (zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
        (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
        (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7b := by
    have hz4 : zeta 4 = zeta 84 ^ 21 :=
      zeta_eq_zeta_mul_pow (d := 4) (k := 21) (by norm_num) (by norm_num)
    have hz6 : zeta 6 = zeta 84 ^ 14 :=
      zeta_eq_zeta_mul_pow (d := 6) (k := 14) (by norm_num) (by norm_num)
    have hz65 : zeta 6 ^ 5 = zeta 84 ^ 70 := by
      simpa using zeta_pow_eq_zeta_mul (d := 6) (k := 14) (a := 5) (by norm_num) (by norm_num)
    have hz7 : ∀ a : ℕ, zeta 7 ^ a = zeta 84 ^ (12 * a) := fun a =>
      zeta_pow_eq_zeta_mul (d := 7) (k := 12) (a := a) (by norm_num) (by norm_num)
    have h7a_84 : gamma7a = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 15 := by
      unfold gamma7a
      rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
        zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
      norm_num
    have h7b_84 : gamma7b = zeta 84 ^ 75 + zeta 84 ^ 77 + zeta 84 ^ 3 + zeta 84 ^ 27 := by
      unfold gamma7b
      rw [zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num),
        zeta_zpow_eq_pow (by norm_num), zeta_zpow_eq_pow (by norm_num)]
      norm_num
    have hcheck : ∀ (e0 e1 e2 e3 t0 t1 t2 t3 u : ℕ) (hcop : Nat.Coprime u 84),
        ([u * e0 % 84, u * e1 % 84, u * e2 % 84, u * e3 % 84] : Multiset ℕ) =
          ↑([t0, t1, t2, t3] : List ℕ) →
        IsGaloisConjugate (zeta 84 ^ e0 + zeta 84 ^ e1 + zeta 84 ^ e2 + zeta 84 ^ e3)
          (zeta 84 ^ t0 + zeta 84 ^ t1 + zeta 84 ^ t2 + zeta 84 ^ t3) := by
      intro e0 e1 e2 e3 t0 t1 t2 t3 u hcop hm_eq
      have halg : IsAlgebraic ℚ (zeta 84 ^ e0 + zeta 84 ^ e1 + zeta 84 ^ e2 + zeta 84 ^ e3) :=
        ((((isCyclotomicInt_zeta_pow 84 (by norm_num) e0).add
          (isCyclotomicInt_zeta_pow 84 (by norm_num) e1)).add
          (isCyclotomicInt_zeta_pow 84 (by norm_num) e2)).add
          (isCyclotomicInt_zeta_pow 84 (by norm_num) e3)).isAlgebraic
      refine isGaloisConjugate_of_unit (N := 84) u hcop halg ?_
      rw [map_add, map_add, map_add, cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow,
        cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow]
      have hu : ((ZMod.unitOfCoprime u hcop : ZMod 84)).val = u % 84 := by
        simp [ZMod.unitOfCoprime, ZMod.val_natCast]
      rw [hu, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
      have hsum := congr_arg (fun m : Multiset ℕ => (m.map fun k => zeta 84 ^ k).sum) hm_eq
      simpa only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
        List.sum_cons, List.sum_nil, add_zero, add_assoc] using hsum
    have hms_eq : ∀ (a b c d x y z w : ℕ),
        (∀ k : ℕ, [a, b, c, d].count k = [x, y, z, w].count k) →
        (([a, b, c, d] : List ℕ) : Multiset ℕ) = ↑([x, y, z, w] : List ℕ) := by
      intro a b c d x y z w hcnt
      ext k; simp only [Multiset.coe_count]; exact hcnt k
    -- Note: checking `u ∈ {1, 5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41}` for the 16 booleans!
    -- Even cleaner: reduce `b0 = false` via `u = 29` (swaps `ζ_6 ↔ ζ_6^5`, fixes `ζ_4, ζ_7`),
    -- and `b1 = false` via `u = 13` (swaps `ζ_7^k ↔ ζ_7^{-k}`, fixes `ζ_4, ζ_6`),
    -- leaving ONLY the 4 cases `b0 = true, b1 = true`!
    have h4 : ∀ (b2 b3 : Bool),
        IsGaloisConjugate (zeta 84 ^ 35 + zeta 84 ^ 33 +
          zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) gamma7a ∨
        IsGaloisConjugate (zeta 84 ^ 35 + zeta 84 ^ 33 +
          zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) gamma7b := by
      intro b2 b3
      rw [h7a_84, h7b_84]
      cases b2 <;> cases b3
      · left; exact hcheck _ _ _ _ _ _ _ _ 79 (by decide) (by decide)
      · left; exact hcheck _ _ _ _ _ _ _ _ 31 (by decide) (by decide)
      · right; exact hcheck _ _ _ _ _ _ _ _ 43 (by decide) (by decide)
      · left; exact hcheck _ _ _ _ _ _ _ _ 43 (by decide) (by decide)
    intro b0 b1 b2 b3
    have hsimp : zeta 4 * ((if b0 then zeta 6 else zeta 6 ^ 5) +
        (if b1 then zeta 7 else zeta 7 ^ 6) + (if b2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
        (if b3 then zeta 7 ^ 3 else zeta 7 ^ 4)) =
        zeta 84 ^ ((21 + if b0 then 14 else 70) % 84) +
        zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
        zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
        zeta 84 ^ ((21 + if b3 then 36 else 48) % 84) := by
      have hz71 : zeta 7 = zeta 84 ^ 12 := by simpa using hz7 1
      rw [mul_add, mul_add, mul_add, hz4]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [↓reduceIte, Bool.false_eq_true, hz6, hz71, ← pow_mul, zeta_mul_zeta_pow]
    rw [hsimp]
    -- Apply `u = 29` if `b0 = false`, then `u = 13` if `b1 = false`!
    have hstep1 : ∀ (b1' b2' b3' : Bool),
        IsGaloisConjugate (zeta 84 ^ 35 +
          zeta 84 ^ ((21 + if b1' then 12 else 72) % 84) +
          zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3' then 36 else 48) % 84)) gamma7a ∨
        IsGaloisConjugate (zeta 84 ^ 35 +
          zeta 84 ^ ((21 + if b1' then 12 else 72) % 84) +
          zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
          zeta 84 ^ ((21 + if b3' then 36 else 48) % 84)) gamma7b := by
      intro b1' b2' b3'
      cases b1'
      · -- Map by `u = 13` (fixes `35`, flips `9 ↔ 33`, `81 ↔ 45`, `69 ↔ 57`)!
        have hconj : IsGaloisConjugate
            (zeta 84 ^ 35 + zeta 84 ^ ((21 + 72) % 84) +
              zeta 84 ^ ((21 + if b2' then 24 else 60) % 84) +
              zeta 84 ^ ((21 + if b3' then 36 else 48) % 84))
            (zeta 84 ^ 35 + zeta 84 ^ 33 +
              zeta 84 ^ ((21 + if !b2' then 24 else 60) % 84) +
              zeta 84 ^ ((21 + if !b3' then 36 else 48) % 84)) := by
          cases b2' <;> cases b3' <;> exact hcheck _ _ _ _ _ _ _ _ 13 (by decide) (by decide)
        rcases h4 (!b2') (!b3') with h | h
        · exact Or.inl (hconj.trans h)
        · exact Or.inr (hconj.trans h)
      · exact h4 b2' b3'
    cases b0
    · -- Map by `u = 29` (flips `7 ↔ 35`, fixes `ζ_7` exponents)!
      have hconj : IsGaloisConjugate
          (zeta 84 ^ ((21 + 70) % 84) +
            zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
            zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
            zeta 84 ^ ((21 + if b3 then 36 else 48) % 84))
          (zeta 84 ^ 35 +
            zeta 84 ^ ((21 + if b1 then 12 else 72) % 84) +
            zeta 84 ^ ((21 + if b2 then 24 else 60) % 84) +
            zeta 84 ^ ((21 + if b3 then 36 else 48) % 84)) := by
        cases b1 <;> cases b2 <;> cases b3 <;>
          exact hcheck _ _ _ _ _ _ _ _ 29 (by decide) (by decide)
      rcases hstep1 b1 b2 b3 with h | h
      · exact Or.inl (hconj.trans h)
      · exact Or.inr (hconj.trans h)
    · exact hstep1 b1 b2 b3
  rw [hβ_eq, Fin.sum_univ_four]
  change IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 7 else zeta 7 ^ 6) + (if s 2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
    (if s 3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7a ∨
    IsGaloisConjugate (ρ⁻¹ * ((if s 0 then zeta 6 else zeta 6 ^ 5) +
    (if s 1 then zeta 7 else zeta 7 ^ 6) + (if s 2 then zeta 7 ^ 2 else zeta 7 ^ 5) +
    (if s 3 then zeta 7 ^ 3 else zeta 7 ^ 4))) gamma7b
  rcases inv_eq_pm_zeta4 hc1 with hρ4 | hρ4
  · rw [hρ4]; exact hpos (s 0) (s 1) (s 2) (s 3)
  · rw [hρ4, neg_mul]
    rcases hpos (s 0) (s 1) (s 2) (s 3) with h | h
    · exact Or.inl ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma7a_neg.symm)
    · exact Or.inr ((isGaloisConjugate_neg h).trans isGaloisConjugate_gamma7b_neg.symm)

/-- Case $2k = 8$ (`IsFiveCosetSplit` with $|D| = 3$): every real sum of 4 roots of unity
either collapses to $\mathscr{N}(\beta) \le 3$ (contradicting `hnum : numRoots β = 4`) OR equals
`±(ζ_12 + ζ_12⁻¹ + ω + ω⁻¹)` (item (4) of Lemma 4.1.3)! -/
lemma real_case_fiveCosetSplit {ξ : Fin 4 → ℂ} (hξ : ∀ i, IsRootOfUnity (ξ i))
    (hnum : numRoots (∑ i, ξ i) = 4)
    {D : Finset (Fin 5)} {ρ : ℂ} (hρ : IsRootOfUnity ρ)
    (hm : (Finset.univ.val.map fun i => ρ * ξ i) +
          (Finset.univ.val.map fun i => -(ρ * (ξ i)⁻¹)) =
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6) +
          (D.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
          ((Finset.univ \ D).val.map fun a => zeta 5 ^ a.val)) :
    ∃ (ω₁ ω₂ : ℂ), IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
      ∑ i, ξ i = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by
  -- Shift `D` by `c = 3 * ∑ a ∈ D, a` in `Fin 5` so `∑ a ∈ D', a = 0`.
  have hD3 : D.card = 3 := by
    have hcard := congr_arg Multiset.card hm
    simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hcard
    have hsdiff : (Finset.univ \ D).card = 5 - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
    have hle : D.card ≤ 5 := by simpa using Finset.card_le_univ D
    omega
  let c : Fin 5 := (3 : Fin 5) * ∑ a ∈ D, a
  let D' : Finset (Fin 5) := D.image (c + ·)
  let ρ' : ℂ := zeta 5 ^ c.val * ρ
  have hρ' : IsRootOfUnity ρ' := (isRootOfUnity_zeta_pow 5 (by norm_num) _).mul hρ
  have hm' : (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6) +
      (D'.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) +
      ((Finset.univ \ D').val.map fun a => zeta 5 ^ a.val) := by
    have hinj : Function.Injective (fun a : Fin 5 => c + a) := add_right_injective c
    have hmul := congr_arg (Multiset.map (fun z : ℂ => zeta 5 ^ c.val * z)) hm
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hmul
    have hlhs : (Finset.univ.val.map fun i => ρ' * ξ i) +
        (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
        (Finset.univ.val.map fun i => zeta 5 ^ c.val * (ρ * ξ i)) +
        (Finset.univ.val.map fun i => zeta 5 ^ c.val * -(ρ * (ξ i)⁻¹)) := by
      congr 1
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
      · apply Multiset.map_congr rfl; intro i _; dsimp only [ρ']; ring
    rw [hlhs, hmul]
    have hsdiff : Finset.univ \ D' = (Finset.univ \ D).image (c + ·) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, D', Finset.mem_image]
      constructor
      · intro hx; exact ⟨x - c, fun hD => hx ⟨x - c, hD, add_sub_cancel c x⟩, add_sub_cancel c x⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hcb⟩; exact ha (hinj hcb ▸ hb)
    have hsh : ∀ a : Fin 5, zeta 5 ^ c.val * zeta 5 ^ a.val = zeta 5 ^ (c + a).val := fun a => by
      rw [← pow_add, zeta_pow_mod, Fin.val_add]
    have h1 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6)) =
        (D'.val.map fun a => zeta 5 ^ a.val * zeta 6) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h2 : (D.val.map fun a => zeta 5 ^ c.val * (zeta 5 ^ a.val * zeta 6 ^ 5)) =
        (D'.val.map fun a => zeta 5 ^ a.val * zeta 6 ^ 5) := by
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; dsimp only [Function.comp_def]
      rw [← mul_assoc, hsh]
    have h3 : ((Finset.univ \ D).val.map fun a => zeta 5 ^ c.val * zeta 5 ^ a.val) =
        ((Finset.univ \ D').val.map fun a => zeta 5 ^ a.val) := by
      rw [hsdiff, Finset.image_val_of_injOn (fun _ _ _ _ h => hinj h), Multiset.map_map]
      apply Multiset.map_congr rfl; intro a _; exact hsh a
    rw [h1, h2, h3]
  have hD'3 : D'.card = 3 := by
    rw [Finset.card_image_of_injective _ (add_right_injective c), hD3]
  have hD'_sum : ∑ a ∈ D', a = 0 := by
    have hsum : ∑ a ∈ D', a = ∑ a ∈ D, (c + a) :=
      Finset.sum_image (fun _ _ _ _ h => add_right_injective c h)
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, hD3]
    dsimp only [c]
    generalize hS : (∑ a ∈ D, a) = S
    fin_cases S <;> decide
  -- Every subset `D' ⊆ Fin 5` with `D'.card = 3` and `∑ a ∈ D', a = 0` is `{0,1,4}` or `{0,2,3}`.
  have hD'_cases : D' = {0, 1, 4} ∨ D' = {0, 2, 3} := by
    obtain ⟨a, b, d, hab, had, hbd, hEq⟩ := Finset.card_eq_three.mp hD'3
    rw [hEq] at hD'_sum ⊢
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
      Finset.sum_singleton] at hD'_sum
    have htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → x + (y + z) = 0 →
        ({x, y, z} : Finset (Fin 5)) = {0, 1, 4} ∨
        ({x, y, z} : Finset (Fin 5)) = {0, 2, 3} := by decide
    exact htri a b d hab had hbd hD'_sum
  -- For either `{0, 1, 4}` (so `x = 1, a = 2`) or `{0, 2, 3}` (so `x = 2, a = 1`),
  -- we have the 4 conjugate pairs `(ζ_5^a, ζ_5^(5-a))`, `(ζ_6, ζ_6^5)`,
  -- `(ζ_5^x * ζ_6, ζ_5^(5-x) * ζ_6^5)`, `(ζ_5^(5-x) * ζ_6, ζ_5^x * ζ_6^5)`!
  have hhandle : ∀ (a x : ℕ), (a = 2 ∧ x = 1) ∨ (a = 1 ∧ x = 2) →
      (Finset.univ.val.map fun i => ρ' * ξ i) +
      (Finset.univ.val.map fun i => -(ρ' * (ξ i)⁻¹)) =
      ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
         zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
         zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) →
      ∃ (ω₁ ω₂ : ℂ), IsRootOfUnity ω₁ ∧ IsRootOfUnity ω₂ ∧
        ∑ i, ξ i = ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹ := by
    intro a x hax hmS
    -- Step 1: `(-ρ'^2)^4 = 1`.
    have hc4 : (-(ρ' ^ 2)) ^ 4 = 1 := by
      have hp := prod_eq_of_pairing hξ hmS
      rw [Multiset.prod_coe] at hp
      simp only [List.prod_cons, List.prod_nil, mul_one] at hp
      have h1 : zeta 5 ^ a * (zeta 5 ^ (5 - a) * (zeta 6 * (zeta 6 ^ 5 *
          (zeta 5 ^ x * zeta 6 * (zeta 5 ^ (5 - x) * zeta 6 ^ 5 *
            (zeta 5 ^ (5 - x) * zeta 6 * (zeta 5 ^ x * zeta 6 ^ 5))))))) = 1 := by
        rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc zeta 5 ^ 2 * (zeta 5 ^ 3 * (zeta 6 * (zeta 6 ^ 5 *
                (zeta 5 ^ 1 * zeta 6 * (zeta 5 ^ 4 * zeta 6 ^ 5 *
                  (zeta 5 ^ 4 * zeta 6 * (zeta 5 ^ 1 * zeta 6 ^ 5)))))))
              = (zeta 5 ^ 5) ^ 3 * (zeta 6 ^ 6) ^ 3 := by ring
            _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
        · calc zeta 5 ^ 1 * (zeta 5 ^ 4 * (zeta 6 * (zeta 6 ^ 5 *
                (zeta 5 ^ 2 * zeta 6 * (zeta 5 ^ 3 * zeta 6 ^ 5 *
                  (zeta 5 ^ 3 * zeta 6 * (zeta 5 ^ 2 * zeta 6 ^ 5)))))))
              = (zeta 5 ^ 5) ^ 3 * (zeta 6 ^ 6) ^ 3 := by ring
            _ = 1 := by rw [zeta_pow_self, zeta_pow_self]; ring
      exact hp.symm.trans h1
    -- Step 2: `(-ρ'^2) * (zeta 5 ^ a)⁻¹ ∈ S` forces `(-ρ'^2) = 1`!
    have hc1 : -(ρ' ^ 2) = 1 := by
      have hmem : (-(ρ' ^ 2)) * (zeta 5 ^ a)⁻¹ ∈
          (↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
             zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
             zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) : Multiset ℂ) :=
        mul_inv_mem_of_pairing hξ hρ' hmS (by simp)
      -- Every `y ∈ S` has `y^30 = 1`, so `c = y * zeta 5 ^ a` has `c^30 = 1`, hence `c^2 = 1`.
      have hc30 : (-(ρ' ^ 2)) ^ 30 = 1 := by
        have hy30 : ∀ y ∈ ([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
             zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
             zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ), y ^ 30 = 1 := by
          intro y hy
          have h5 : ∀ k : ℕ, (zeta 5 ^ k) ^ 30 = 1 := fun k => by
            rw [← pow_mul, show k * 30 = 5 * (6 * k) by ring, pow_mul, zeta_pow_self, one_pow]
          have h6 : ∀ k : ℕ, (zeta 6 ^ k) ^ 30 = 1 := fun k => by
            rw [← pow_mul, show k * 30 = 6 * (5 * k) by ring, pow_mul, zeta_pow_self, one_pow]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [mul_pow, h5, h6, show zeta 6 ^ 30 = 1 by simpa using h6 1]
        have h1 := hy30 _ (Multiset.mem_coe.mp hmem)
        have hc_eq : -(ρ' ^ 2) = (-(ρ' ^ 2) * (zeta 5 ^ a)⁻¹) * zeta 5 ^ a := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero 5)), mul_one]
        rw [hc_eq, mul_pow, h1, one_mul, ← pow_mul, show a * 30 = 5 * (6 * a) by ring,
          pow_mul, zeta_pow_self, one_pow]
      have hc2 : (-(ρ' ^ 2)) ^ 2 = 1 := by
        have h32 : (-(ρ' ^ 2)) ^ 32 = 1 := by
          calc (-(ρ' ^ 2)) ^ 32 = ((-(ρ' ^ 2)) ^ 4) ^ 8 := by ring
            _ = 1 := by rw [hc4, one_pow]
        have h1 : (-(ρ' ^ 2)) ^ 30 * (-(ρ' ^ 2)) ^ 2 = (-(ρ' ^ 2)) ^ 32 := by ring
        rw [hc30, one_mul, h32] at h1; exact h1
      rcases sq_eq_one_iff.mp hc2 with h1 | hm1
      · exact h1
      · -- If `-(ρ' ^ 2) = -1`, `(-(zeta 5 ^ a)⁻¹)^5 = -1`, impossible as no `y ∈ S` has `y^5 = -1`.
        exfalso
        rw [hm1] at hmem
        have h5_eq : ((-1 : ℂ) * (zeta 5 ^ a)⁻¹) ^ 5 = -1 := by
          rw [mul_pow, inv_pow, ← pow_mul, mul_comm a 5, pow_mul, zeta_pow_self, one_pow, inv_one,
            mul_one]
          norm_num
        have h5_ne : ∀ y ∈ ([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
             zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
             zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ), y ^ 5 ≠ -1 := by
          intro y hy
          have h5 : ∀ k : ℕ, (zeta 5 ^ k) ^ 5 = 1 := fun k => by
            rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
          have hz65_ne : zeta 6 ^ 5 ≠ -1 := by
            intro h
            have h6 : (zeta 6 ^ 5) ^ 2 = 1 := by rw [h]; norm_num
            rw [← pow_mul] at h6
            have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 6)).dvd_of_pow_eq_one 10 h6
            norm_num at hdvd
          have hz6_ne : zeta 6 ≠ -1 := by
            intro h
            have h6 : zeta 6 ^ 2 = 1 := by rw [h]; norm_num
            have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 6)).dvd_of_pow_eq_one 2 h6
            norm_num at hdvd
          have hz6_25 : (zeta 6 ^ 5) ^ 5 = zeta 6 := by
            rw [← pow_mul, zeta_pow_mod]; norm_num
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [h5]; norm_num
          · rw [h5]; norm_num
          · exact hz65_ne
          · rw [hz6_25]; exact hz6_ne
          · rw [mul_pow, h5, one_mul]; exact hz65_ne
          · rw [mul_pow, h5, one_mul, hz6_25]; exact hz6_ne
          · rw [mul_pow, h5, one_mul]; exact hz65_ne
          · rw [mul_pow, h5, one_mul, hz6_25]; exact hz6_ne
        exact h5_ne _ (Multiset.mem_coe.mp hmem) h5_eq
    -- Step 3: Apply `multiset_pairing_choice` to the 4 conjugate pairs!
    let pairs : Fin 4 → ℂ × ℂ :=
      ![(zeta 5 ^ a, zeta 5 ^ (5 - a)), (zeta 6, zeta 6 ^ 5),
        (zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5),
        (zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5)]
    have hprod : ∀ j : Fin 4, (pairs j).1 * (pairs j).2 = 1 := by
      intro j
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;>
        simp only [pairs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rw [← pow_add]; exact zeta_pow_self 5
      · rw [← pow_succ']; exact zeta_pow_self 6
      · calc zeta 5 ^ 1 * zeta 6 * (zeta 5 ^ 4 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
      · calc zeta 5 ^ 4 * zeta 6 * (zeta 5 ^ 1 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
      · rw [← pow_add]; exact zeta_pow_self 5
      · rw [← pow_succ']; exact zeta_pow_self 6
      · calc zeta 5 ^ 2 * zeta 6 * (zeta 5 ^ 3 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
      · calc zeta 5 ^ 3 * zeta 6 * (zeta 5 ^ 2 * zeta 6 ^ 5) = zeta 5 ^ 5 * zeta 6 ^ 6 := by ring
          _ = 1 := by rw [zeta_pow_self, zeta_pow_self, mul_one]
    have hP_eq : (Finset.univ.val.map fun j : Fin 4 => (pairs j).1) +
        (Finset.univ.val.map fun j : Fin 4 => (pairs j).2) =
        ↑([zeta 5 ^ a, zeta 5 ^ (5 - a), zeta 6, zeta 6 ^ 5,
           zeta 5 ^ x * zeta 6, zeta 5 ^ (5 - x) * zeta 6 ^ 5,
           zeta 5 ^ (5 - x) * zeta 6, zeta 5 ^ x * zeta 6 ^ 5] : List ℂ) := by
      have hfin4 : (Finset.univ : Finset (Fin 4)).val = ↑([0, 1, 2, 3] : List (Fin 4)) := by decide
      rw [hfin4]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil, pairs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
      ring
    have hnodup : ((Finset.univ.val.map fun j : Fin 4 => (pairs j).1) +
        (Finset.univ.val.map fun j : Fin 4 => (pairs j).2)).Nodup := by
      rw [hP_eq]
      have h5_30 : ∀ k : ℕ, zeta 5 ^ k = zeta 30 ^ (6 * k) := fun k =>
        zeta_pow_eq_zeta_mul (d := 5) (k := 6) (a := k) (by norm_num) (by norm_num)
      have h6_30 : ∀ k : ℕ, zeta 6 ^ k = zeta 30 ^ (5 * k) := fun k =>
        zeta_pow_eq_zeta_mul (d := 6) (k := 5) (a := k) (by norm_num) (by norm_num)
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hconv : ([zeta 5 ^ 2, zeta 5 ^ 3, zeta 6, zeta 6 ^ 5,
            zeta 5 ^ 1 * zeta 6, zeta 5 ^ 4 * zeta 6 ^ 5,
            zeta 5 ^ 4 * zeta 6, zeta 5 ^ 1 * zeta 6 ^ 5] : List ℂ) =
            ([12, 18, 5, 25, 11, 19, 29, 1] : List ℕ).map (fun k => zeta 30 ^ k) := by
          simp only [List.map_cons, List.map_nil]
          rw [h6_30 5]
          simp only [h5_30, show zeta 6 = zeta 30 ^ 5 by simpa using h6_30 1, zeta_mul_zeta_pow]
        rw [hconv, Multiset.coe_nodup]
        exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
      · have hconv : ([zeta 5 ^ 1, zeta 5 ^ 4, zeta 6, zeta 6 ^ 5,
            zeta 5 ^ 2 * zeta 6, zeta 5 ^ 3 * zeta 6 ^ 5,
            zeta 5 ^ 3 * zeta 6, zeta 5 ^ 2 * zeta 6 ^ 5] : List ℂ) =
            ([6, 24, 5, 25, 17, 13, 23, 7] : List ℕ).map (fun k => zeta 30 ^ k) := by
          simp only [List.map_cons, List.map_nil]
          rw [h6_30 5]
          simp only [h5_30, show zeta 6 = zeta 30 ^ 5 by simpa using h6_30 1, zeta_mul_zeta_pow]
        rw [hconv, Multiset.coe_nodup]
        exact nodup_map_zeta_pow (N := 30) (by norm_num) (by decide) (by decide)
    obtain ⟨s, hs⟩ := multiset_pairing_choice hξ hc1 hprod hnodup (hmS.trans hP_eq.symm)
    have hβ_eq : ∑ i : Fin 4, ξ i =
        ρ'⁻¹ * ∑ j : Fin 4, if s j then (pairs j).1 else (pairs j).2 := by
      rw [← hs, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hρ'.ne_zero, one_mul]
    -- Key algebraic identities for `ζ_6` and `ζ_5`:
    have hz6_add : zeta 6 + zeta 6 ^ 5 = 1 := by
      have h3 : 1 + zeta 3 + zeta 3 ^ 2 = 0 := by
        have h1 : (zeta 3 - 1) * (1 + zeta 3 + zeta 3 ^ 2) = zeta 3 ^ 3 - 1 := by ring
        rw [zeta_pow_self, sub_self] at h1
        have hne : zeta 3 ≠ 1 := by
          intro h
          have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 3)).dvd_of_pow_eq_one 1
            (by simpa using h)
          norm_num at hdvd
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
      have hz6_1 : zeta 6 = -(zeta 3 ^ 2) := by
        have hm1 : (-1 : ℂ) = zeta 6 ^ 3 := neg_one_eq_zeta_even 3 (by norm_num)
        have h36 : zeta 3 ^ 2 = zeta 6 ^ 4 :=
          zeta_pow_eq_zeta_mul (d := 3) (k := 2) (a := 2) (by norm_num) (by norm_num)
        calc zeta 6 = zeta 6 ^ 7 := by rw [zeta_pow_mod]; norm_num
          _ = zeta 6 ^ 3 * zeta 6 ^ 4 := by ring
          _ = -(zeta 3 ^ 2) := by rw [← hm1, ← h36]; ring
      have hz6_5 : zeta 6 ^ 5 = -(zeta 3) := by
        have hm1 : (-1 : ℂ) = zeta 6 ^ 3 := neg_one_eq_zeta_even 3 (by norm_num)
        have h36 : zeta 3 = zeta 6 ^ 2 :=
          zeta_eq_zeta_mul_pow (d := 3) (k := 2) (by norm_num) (by norm_num)
        calc zeta 6 ^ 5 = zeta 6 ^ 3 * zeta 6 ^ 2 := by ring
          _ = -(zeta 3) := by rw [← hm1, ← h36]; ring
      rw [hz6_5, hz6_1]; linear_combination -h3
    have hz5_sum : 1 + zeta 5 ^ x + zeta 5 ^ (5 - x) + zeta 5 ^ a + zeta 5 ^ (5 - a) = 0 := by
      have h5 : 1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
        have h1 : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) =
            zeta 5 ^ 5 - 1 := by ring
        rw [zeta_pow_self, sub_self] at h1
        have hne : zeta 5 ≠ 1 := by
          intro h
          have hdvd := (isPrimitiveRoot_zeta (by norm_num : 0 < 5)).dvd_of_pow_eq_one 1
            (by simpa using h)
          norm_num at hdvd
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination h5
    -- Helper: if `s 2 ≠ s 3`, collapse to 3 terms (`numRoots ≤ 3 < 4`, contradiction)!
    -- If `s 2 = s 3 = s 1`, collapse to 2 terms (`numRoots ≤ 2 < 4`, contradiction)!
    -- If `s 2 = s 3 ≠ s 1`, express directly as `ω₁ + ω₁⁻¹ + ω₂ + ω₂⁻¹`!
    conv_rhs at hβ_eq => rw [Fin.sum_univ_four]
    change ∑ i : Fin 4, ξ i = ρ'⁻¹ * ((if s 0 then zeta 5 ^ a else zeta 5 ^ (5 - a)) +
      (if s 1 then zeta 6 else zeta 6 ^ 5) +
      (if s 2 then zeta 5 ^ x * zeta 6 else zeta 5 ^ (5 - x) * zeta 6 ^ 5) +
      (if s 3 then zeta 5 ^ (5 - x) * zeta 6 else zeta 5 ^ x * zeta 6 ^ 5)) at hβ_eq
    have hρ'inv : IsRootOfUnity ρ'⁻¹ := hρ'.inv
    -- Case split on `(s 1, s 2, s 3)` (8 cases):
    generalize hb0 : s 0 = b0 at hβ_eq
    generalize hb1 : s 1 = b1 at hβ_eq
    generalize hb2 : s 2 = b2 at hβ_eq
    generalize hb3 : s 3 = b3 at hβ_eq
    -- Let `u = zeta 5 ^ a` if `b0` else `zeta 5 ^ (5 - a)`, and `u' = u⁻¹`.
    let u : ℂ := if b0 then zeta 5 ^ a else zeta 5 ^ (5 - a)
    let u' : ℂ := if b0 then zeta 5 ^ (5 - a) else zeta 5 ^ a
    have hu_root : IsRootOfUnity u := by
      dsimp only [u]; split_ifs <;> exact isRootOfUnity_zeta_pow 5 (by norm_num) _
    have hu'_root : IsRootOfUnity u' := by
      dsimp only [u']; split_ifs <;> exact isRootOfUnity_zeta_pow 5 (by norm_num) _
    have hu_inv : u * u' = 1 := by
      dsimp only [u, u']
      rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b0 <;>
        simp only [↓reduceIte, Bool.false_eq_true, ← pow_add] <;> exact zeta_pow_self 5
    have hu_sum : 1 + zeta 5 ^ x + zeta 5 ^ (5 - x) = -(u + u') := by
      dsimp only [u, u']
      cases b0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination hz5_sum
    have hpair_inv : ∀ z : ℂ, z ≠ 0 → -(ρ'⁻¹ * z⁻¹) = (ρ'⁻¹ * z)⁻¹ := by
      intro z hz
      have hmul : (ρ'⁻¹ * z) * (-(ρ'⁻¹ * z⁻¹)) = 1 := by
        have hinv2 : -(ρ'⁻¹ ^ 2) = 1 := by
          rw [inv_pow]
          have hsq : ρ' ^ 2 = -1 := by linear_combination -hc1
          rw [hsq]; norm_num
        calc (ρ'⁻¹ * z) * (-(ρ'⁻¹ * z⁻¹)) = (-(ρ'⁻¹ ^ 2)) * (z * z⁻¹) := by ring
          _ = 1 := by rw [hinv2, mul_inv_cancel₀ hz, mul_one]
      exact eq_inv_of_mul_eq_one_right hmul
    cases b2 <;> cases b3
    · -- `b2 = false, b3 = false`: `ζ_6^5 * (ζ_5^x + ζ_5^(5-x))`!
      cases b1
      · -- `b1 = false`: collapses to 2 roots (`numRoots ≤ 2 < 4`)!
        exfalso
        have hcol : ∑ i : Fin 4, ξ i = ρ'⁻¹ * (u * zeta 6) + (-(ρ'⁻¹ * (u' * zeta 6 ^ 5))) := by
          rw [hβ_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          change ρ'⁻¹ * (u + zeta 6 ^ 5 + zeta 5 ^ (5 - x) * zeta 6 ^ 5 +
              zeta 5 ^ x * zeta 6 ^ 5) = _
          linear_combination ρ'⁻¹ * zeta 6 ^ 5 * hu_sum - ρ'⁻¹ * u * hz6_add
        have hle2 : numRoots (∑ i : Fin 4, ξ i) ≤ 2 :=
          numRoots_le_of_sum ![ρ'⁻¹ * (u * zeta 6), -(ρ'⁻¹ * (u' * zeta 6 ^ 5))]
            (fun i => by
              fin_cases i
              · exact hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta (by norm_num)))
              · exact (hρ'inv.mul (hu'_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5))).neg)
            (by rw [Fin.sum_univ_two]; exact hcol.symm)
        omega
      · -- `b1 = true`: equals `(ρ'⁻¹ * ζ_6) + (ρ'⁻¹ * ζ_6)⁻¹ + (ρ'⁻¹ * u * ζ_6) + ...`.
        refine ⟨ρ'⁻¹ * zeta 6, ρ'⁻¹ * (u * zeta 6),
          hρ'inv.mul (isRootOfUnity_zeta (by norm_num)),
          hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta (by norm_num))), ?_⟩
        have hz6_inv : (zeta 6)⁻¹ = zeta 6 ^ 5 :=
          (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', zeta_pow_self])).symm
        have huz_inv : (u * zeta 6)⁻¹ = u' * zeta 6 ^ 5 := by
          rw [mul_inv, eq_inv_of_mul_eq_one_right hu_inv, hz6_inv]
        rw [← hpair_inv (zeta 6) (zeta_ne_zero 6), hz6_inv,
          ← hpair_inv (u * zeta 6) (mul_ne_zero hu_root.ne_zero (zeta_ne_zero 6)), huz_inv, hβ_eq]
        simp only [↓reduceIte, Bool.false_eq_true]
        change ρ'⁻¹ * (u + zeta 6 + zeta 5 ^ (5 - x) * zeta 6 ^ 5 + zeta 5 ^ x * zeta 6 ^ 5) = _
        linear_combination ρ'⁻¹ * zeta 6 ^ 5 * hu_sum - ρ'⁻¹ * u * hz6_add
    · -- `b2 = false, b3 = true`: `ζ_5^(5-x) * (ζ_6^5 + ζ_6) = ζ_5^(5-x)` → 3 roots!
      exfalso
      have hcol : ∑ i : Fin 4, ξ i =
          ρ'⁻¹ * u + ρ'⁻¹ * (if b1 then zeta 6 else zeta 6 ^ 5) + ρ'⁻¹ * zeta 5 ^ (5 - x) := by
        rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
        change ρ'⁻¹ * (u + (if b1 then zeta 6 else zeta 6 ^ 5) +
            zeta 5 ^ (5 - x) * zeta 6 ^ 5 + zeta 5 ^ (5 - x) * zeta 6) = _
        linear_combination ρ'⁻¹ * zeta 5 ^ (5 - x) * hz6_add
      have hle3 : numRoots (∑ i : Fin 4, ξ i) ≤ 3 :=
        numRoots_le_of_sum
          ![ρ'⁻¹ * u, ρ'⁻¹ * (if b1 then zeta 6 else zeta 6 ^ 5), ρ'⁻¹ * zeta 5 ^ (5 - x)]
          (fun i => by
            fin_cases i
            · exact hρ'inv.mul hu_root
            · cases b1
              · exact hρ'inv.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5)
              · exact hρ'inv.mul (isRootOfUnity_zeta (by norm_num))
            · exact hρ'inv.mul (isRootOfUnity_zeta_pow 5 (by norm_num) _))
          (by rw [Fin.sum_univ_three]; exact hcol.symm)
      omega
    · -- `b2 = true, b3 = false`: `ζ_5^x * (ζ_6 + ζ_6^5) = ζ_5^x` → 3 roots!
      exfalso
      have hcol : ∑ i : Fin 4, ξ i =
          ρ'⁻¹ * u + ρ'⁻¹ * (if b1 then zeta 6 else zeta 6 ^ 5) + ρ'⁻¹ * zeta 5 ^ x := by
        rw [hβ_eq]; simp only [↓reduceIte, Bool.false_eq_true]
        change ρ'⁻¹ * (u + (if b1 then zeta 6 else zeta 6 ^ 5) +
            zeta 5 ^ x * zeta 6 + zeta 5 ^ x * zeta 6 ^ 5) = _
        linear_combination ρ'⁻¹ * zeta 5 ^ x * hz6_add
      have hle3 : numRoots (∑ i : Fin 4, ξ i) ≤ 3 :=
        numRoots_le_of_sum
          ![ρ'⁻¹ * u, ρ'⁻¹ * (if b1 then zeta 6 else zeta 6 ^ 5), ρ'⁻¹ * zeta 5 ^ x]
          (fun i => by
            fin_cases i
            · exact hρ'inv.mul hu_root
            · cases b1
              · exact hρ'inv.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5)
              · exact hρ'inv.mul (isRootOfUnity_zeta (by norm_num))
            · exact hρ'inv.mul (isRootOfUnity_zeta_pow 5 (by norm_num) _))
          (by rw [Fin.sum_univ_three]; exact hcol.symm)
      omega
    · -- `b2 = true, b3 = true`: `ζ_6 * (ζ_5^x + ζ_5^(5-x))`!
      cases b1
      · -- `b1 = false`: equals `(ρ'⁻¹ * ζ_6^5) + (ρ'⁻¹ * ζ_6^5)⁻¹ + (ρ'⁻¹ * u * ζ_6^5) + ...`!
        refine ⟨ρ'⁻¹ * zeta 6 ^ 5, ρ'⁻¹ * (u * zeta 6 ^ 5),
          hρ'inv.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5),
          hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5)), ?_⟩
        have hz65_inv : (zeta 6 ^ 5)⁻¹ = zeta 6 :=
          (eq_inv_of_mul_eq_one_right (by rw [← pow_succ, zeta_pow_self])).symm
        have huz_inv : (u * zeta 6 ^ 5)⁻¹ = u' * zeta 6 := by
          rw [mul_inv, eq_inv_of_mul_eq_one_right hu_inv, hz65_inv]
        rw [← hpair_inv (zeta 6 ^ 5) (pow_ne_zero _ (zeta_ne_zero 6)), hz65_inv,
          ← hpair_inv (u * zeta 6 ^ 5)
            (mul_ne_zero hu_root.ne_zero (pow_ne_zero _ (zeta_ne_zero 6))),
          huz_inv, hβ_eq]
        simp only [↓reduceIte, Bool.false_eq_true]
        change ρ'⁻¹ * (u + zeta 6 ^ 5 + zeta 5 ^ x * zeta 6 + zeta 5 ^ (5 - x) * zeta 6) = _
        linear_combination ρ'⁻¹ * zeta 6 * hu_sum - ρ'⁻¹ * u * hz6_add
      · -- `b1 = true`: collapses to 2 roots (`numRoots ≤ 2 < 4`)!
        exfalso
        have hcol : ∑ i : Fin 4, ξ i = ρ'⁻¹ * (u * zeta 6 ^ 5) + (-(ρ'⁻¹ * (u' * zeta 6))) := by
          rw [hβ_eq]; simp only [↓reduceIte]
          change ρ'⁻¹ * (u + zeta 6 + zeta 5 ^ x * zeta 6 + zeta 5 ^ (5 - x) * zeta 6) = _
          linear_combination ρ'⁻¹ * zeta 6 * hu_sum - ρ'⁻¹ * u * hz6_add
        have hle2 : numRoots (∑ i : Fin 4, ξ i) ≤ 2 :=
          numRoots_le_of_sum ![ρ'⁻¹ * (u * zeta 6 ^ 5), -(ρ'⁻¹ * (u' * zeta 6))]
            (fun i => by
              fin_cases i
              · exact hρ'inv.mul (hu_root.mul (isRootOfUnity_zeta_pow 6 (by norm_num) 5))
              · exact (hρ'inv.mul (hu'_root.mul (isRootOfUnity_zeta (by norm_num)))).neg)
            (by rw [Fin.sum_univ_two]; exact hcol.symm)
        omega
  rcases hD'_cases with hD1 | hD2
  · apply hhandle 2 1 (Or.inl ⟨rfl, rfl⟩)
    rw [hD1] at hm'
    have h1 : ({0, 1, 4} : Finset (Fin 5)).val = ↑([0, 1, 4] : List (Fin 5)) := by decide
    have h2 : (Finset.univ \ ({0, 1, 4} : Finset (Fin 5))).val =
        ↑([2, 3] : List (Fin 5)) := by decide
    rw [hm', h1, h2]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, Fin.val_two]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring
  · apply hhandle 1 2 (Or.inr ⟨rfl, rfl⟩)
    rw [hD2] at hm'
    have h1 : ({0, 2, 3} : Finset (Fin 5)).val = ↑([0, 2, 3] : List (Fin 5)) := by decide
    have h2 : (Finset.univ \ ({0, 2, 3} : Finset (Fin 5))).val =
        ↑([1, 4] : List (Fin 5)) := by decide
    rw [hm', h1, h2]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Fin.val_zero, pow_zero, one_mul,
      Fin.val_one, Fin.val_two]
    ext z; simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, List.count_nil]
    norm_num; ring

end Papers.arxiv_1004_0665
