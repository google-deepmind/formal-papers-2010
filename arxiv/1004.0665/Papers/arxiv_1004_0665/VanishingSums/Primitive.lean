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

public import Papers.arxiv_1004_0665.VanishingSums.Classification

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Section 4.1 (cont.): primitivity of the sums listed in Theorem 4.1.2

Theorem 4.1.2 of Calegari–Morrison–Snyder (arXiv:1004.0665v2), due to Conway–Jones and
Poonen–Rubinstein, lists the primitive vanishing sums of roots of unity of even length at most
$10$. `minimalVanishing_even_le_ten_classification` shows that every such sum is, up to rotation
and permutation, one of the 11 sums `vanishingSum2`, ..., `vanishingSum10f` (with the corrected
8-term sums `vanishingSum8b`, `vanishingSum8c`; see the README). This module proves the converse
under standard Lean axioms: each listed sum vanishes and has no vanishing nonempty proper subsum.

## Main results

- `isMinimalVanishingRootSum_vanishingSum2`, `isMinimalVanishingRootSum_vanishingSum6`,
  `isMinimalVanishingRootSum_vanishingSum8a`, ..., `isMinimalVanishingRootSum_vanishingSum10f`:
  each of the 11 sums listed in Theorem 4.1.2 is a minimal vanishing sum of roots of unity.
- `EqUpToRotPerm.isMinimalVanishingRootSum_iff`: minimality is invariant under rotation by a root
  of unity and permutation.
- `isMinimalVanishingRootSum_even_le_ten_iff`: Theorem 4.1.2 as a characterization of the minimal
  vanishing sums of even length $0 < n \le 10$.

## Proof outline

Every term of every listed sum is a power $\zeta_{210}^{e}$. Vanishing of the full sum is an
explicit linear combination of the relations $\zeta_{210}^{210} = 1$, $\zeta_{210}^{105} = -1$ and
$\sum_{k < p} \zeta_{210}^{210k/p} = 0$ for $p \in \{3, 5, 7\}$. For minimality, the minimal
polynomial of $\zeta_{210}$ over $\mathbb{Z}$ is $\Phi_{210}$, and $12$ is a root of $\Phi_{210}$
modulo the prime $1471$ (it has multiplicative order $210$ there). Hence a subsum
$\sum_{i \in s} \zeta_{210}^{e_i}$ can only vanish if $\sum_{i \in s} 12^{e_i} \equiv 0
\pmod{1471}$, and a kernel-checked enumeration of all subsets shows that this never happens for
a nonempty proper subset of the terms of a listed sum.
-/

public section

open scoped BigOperators Polynomial
open Complex

namespace Papers.arxiv_1004_0665

/-! ### 1. A modular certificate for nonvanishing subsums -/

private lemma isPrimitiveRoot_twelve_zmod : IsPrimitiveRoot (12 : ZMod 1471) 210 := by
  have key : ∀ l : ℕ, (12 : ZMod 1471) ^ l = 1 → 12 ^ l % 1471 = 1 := by
    intro l hl
    have h : ((12 ^ l : ℕ) : ZMod 1471) = ((1 : ℕ) : ZMod 1471) := by
      simpa using hl
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  have hpow : (12 : ZMod 1471) ^ 210 = 1 := by
    have h : ((12 ^ 210 : ℕ) : ZMod 1471) = ((1 : ℕ) : ZMod 1471) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by decide +kernel)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  have hlt : ∀ l : ℕ, l < 210 → 0 < l → 12 ^ l % 1471 ≠ 1 := by decide +kernel
  exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) hpow fun l hl0 hl h => hlt l hl hl0 (key l h)

/-- If a sum of powers of `12` is nonzero modulo the prime `1471` (in which `12` has
multiplicative order `210`), then the corresponding sum of powers of $\zeta_{210}$ is nonzero:
the vanishing of the latter forces the cyclotomic polynomial $\Phi_{210}$ to divide
$\sum_i X^{e_i}$, and $\Phi_{210}(12) \equiv 0 \pmod{1471}$. -/
private lemma sum_zeta_pow_ne_zero_of_zmod {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (h : ∑ i ∈ s, (12 : ZMod 1471) ^ e i ≠ 0) : ∑ i ∈ s, zeta 210 ^ e i ≠ 0 := by
  have : Fact (Nat.Prime 1471) := ⟨by norm_num⟩
  intro hsum
  have hζ : IsPrimitiveRoot (zeta 210) 210 := isPrimitiveRoot_zeta (by norm_num)
  have haeval : Polynomial.aeval (zeta 210) (∑ i ∈ s, (Polynomial.X : ℤ[X]) ^ e i) = 0 := by
    simpa [map_sum] using hsum
  have hdvd : Polynomial.cyclotomic 210 ℤ ∣ ∑ i ∈ s, (Polynomial.X : ℤ[X]) ^ e i := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ (by norm_num)]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by norm_num)) haeval
  obtain ⟨Q, hQ⟩ := hdvd
  have hroot : (Polynomial.cyclotomic 210 (ZMod 1471)).IsRoot 12 :=
    isPrimitiveRoot_twelve_zmod.isRoot_cyclotomic (by norm_num)
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod 1471)) 12) hQ
  have hΦ :
      Polynomial.eval₂ (Int.castRingHom (ZMod 1471)) 12 (Polynomial.cyclotomic 210 ℤ) = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hroot.eq_zero]
  rw [Polynomial.eval₂_mul, hΦ, zero_mul] at heval
  simp only [Polynomial.eval₂_eq_eval_map, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] at heval
  exact h heval

/-- All pairs (number of terms, sum) of subsums of a list of natural numbers. -/
private def subsumData : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => subsumData xs ++ (subsumData xs).map fun p => (p.fst + 1, x + p.snd)

private lemma mem_subsumData {t l : List ℕ} (h : t.Sublist l) :
    (t.length, t.sum) ∈ subsumData l := by
  induction h with
  | slnil => simp [subsumData]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih =>
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, ?_⟩)
    simp

/-- The Boolean certificate: no nonempty proper subsum of $\sum_k 12^{l_k}$ vanishes modulo
`1471`. -/
private def subsumCertificate (l : List ℕ) : Bool :=
  (subsumData (l.map fun k => 12 ^ k % 1471)).all fun p =>
    p.fst == 0 || p.fst == l.length || p.snd % 1471 != 0

/-- Soundness of `subsumCertificate`: a tuple of powers of $\zeta_{210}$ whose total sum vanishes
and whose exponents pass the certificate is a minimal vanishing sum. -/
private theorem isMinimalVanishingRootSum_zeta_pow {n : ℕ} (e : Fin n → ℕ)
    (hsum : ∑ i, zeta 210 ^ e i = 0) (hcert : subsumCertificate (List.ofFn e) = true) :
    rootsOfUnity.IsMinimalVanishingRootSum fun i => zeta 210 ^ e i := by
  refine rootsOfUnity.isMinimalVanishingRootSum_iff.mpr
    ⟨rootsOfUnity.isVanishingRootSum_iff.mpr ⟨fun i => isRootOfUnity_iff_isOfFinOrder.mp
      (isRootOfUnity_zeta_pow 210 (by norm_num) _), hsum⟩, fun s hs hne => ?_⟩
  apply sum_zeta_pow_ne_zero_of_zmod
  set f : Fin n → ℕ := fun i => 12 ^ e i % 1471 with hf
  set L : List (Fin n) := (List.finRange n).filter (· ∈ s) with hL
  have hnodup : L.Nodup := (List.nodup_finRange n).filter _
  have hLs : L.toFinset = s := by
    ext i
    simp [hL]
  have hlen : L.length = s.card := by
    rw [← hLs, List.toFinset_card_of_nodup hnodup]
  have hLsum : (L.map f).sum = ∑ i ∈ s, f i := by
    rw [← hLs, List.sum_toFinset f hnodup]
  have hsub : (L.map f).Sublist ((List.ofFn e).map fun k => 12 ^ k % 1471) := by
    rw [List.ofFn_eq_map, List.map_map]
    exact List.filter_sublist.map _
  have hmem := mem_subsumData hsub
  rw [subsumCertificate, List.all_eq_true] at hcert
  have hc := hcert _ hmem
  rw [List.length_map, hlen, hLsum] at hc
  have hcard0 : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have hcardn : s.card ≠ n := fun h => hne ((Finset.card_eq_iff_eq_univ s).mp (by simpa using h))
  have hmod : (∑ i ∈ s, f i) % 1471 ≠ 0 := by
    simpa [hcard0, hcardn] using hc
  intro hz
  apply hmod
  have hcast : ((∑ i ∈ s, f i : ℕ) : ZMod 1471) = 0 := by
    rw [← hz]
    simp [hf]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

/-! ### 2. Relations among powers of $\zeta_{210}$ -/

private lemma zeta_eq_zeta_210_pow :
    zeta 3 = zeta 210 ^ 70 ∧ zeta 5 = zeta 210 ^ 42 ∧ zeta 6 = zeta 210 ^ 35 ∧
    zeta 7 = zeta 210 ^ 30 ∧ zeta 10 = zeta 210 ^ 21 ∧ zeta 21 = zeta 210 ^ 10 ∧
    zeta 42 = zeta 210 ^ 5 :=
  ⟨zeta_eq_zeta_mul_pow (d := 3) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 5) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 6) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 7) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 10) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 21) (by norm_num) (by norm_num),
    zeta_eq_zeta_mul_pow (d := 42) (by norm_num) (by norm_num)⟩

private lemma zeta_210_relations :
    zeta 210 ^ 210 = 1 ∧ zeta 210 ^ 105 = -1 ∧
    1 + zeta 210 ^ 70 + zeta 210 ^ 140 = 0 ∧
    1 + zeta 210 ^ 42 + zeta 210 ^ 84 + zeta 210 ^ 126 + zeta 210 ^ 168 = 0 ∧
    1 + zeta 210 ^ 30 + zeta 210 ^ 60 + zeta 210 ^ 90 + zeta 210 ^ 120 + zeta 210 ^ 150 +
      zeta 210 ^ 180 = 0 := by
  have hζ : IsPrimitiveRoot (zeta 210) 210 := isPrimitiveRoot_zeta (by norm_num)
  have h3 := (hζ.pow (a := 70) (b := 3) (by norm_num) (by norm_num)).geom_sum_eq_zero
    (by norm_num)
  have h5 := (hζ.pow (a := 42) (b := 5) (by norm_num) (by norm_num)).geom_sum_eq_zero
    (by norm_num)
  have h7 := (hζ.pow (a := 30) (b := 7) (by norm_num) (by norm_num)).geom_sum_eq_zero
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul, zero_add] at h3 h5 h7
  norm_num at h3 h5 h7
  exact ⟨zeta_pow_self 210, (neg_one_eq_zeta_even 105 (by norm_num)).symm, h3, h5, h7⟩

/-! ### 3. Each sum listed in Theorem 4.1.2 is a minimal vanishing sum -/

private lemma vanishingSum2_eq_zeta_pow : vanishingSum2 =
    fun i => zeta 210 ^ (![0, 105] : Fin 2 → ℕ) i := by
  have hN := zeta_210_relations.right.left
  funext i
  fin_cases i <;>
    simp [vanishingSum2, hN]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum2`,
$1 + (-1)$, is a primitive vanishing sum of roots of unity: it vanishes and no nonempty proper
subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum2 :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum2 := by
  rw [vanishingSum2_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨-, hN, -, -, -⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 105 = 0 := by
    linear_combination (exp := 1)
      hN
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum6_eq_zeta_pow : vanishingSum6 =
    fun i => zeta 210 ^ (![35, 175, 42, 84, 126, 168] : Fin 6 → ℕ) i := by
  obtain ⟨-, h5, h6, -, -, -, -⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum6, h5, h6, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum6`,
$\zeta_6 + \zeta_6^5 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4$, is a primitive vanishing sum
of roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum6 :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum6 := by
  rw [vanishingSum6_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, h5, -⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 35 + zeta 210 ^ 175 + zeta 210 ^ 42 + zeta 210 ^ 84 + zeta 210 ^ 126 + zeta 210 ^
      168 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 35) * hZ + (zeta 210 ^ 70 + zeta 210 ^ 140) * hN + (-1) * h3 + h5
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum8a_eq_zeta_pow : vanishingSum8a =
    fun i => zeta 210 ^ (![35, 175, 30, 60, 90, 120, 150, 180] : Fin 8 → ℕ) i := by
  obtain ⟨-, -, h6, h7, -, -, -⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum8a, h6, h7, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum8a`,
$\zeta_6 + \zeta_6^5 + \zeta_7 + \dots + \zeta_7^6$, is a primitive vanishing sum of roots of
unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum8a :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum8a := by
  rw [vanishingSum8a_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 35 + zeta 210 ^ 175 + zeta 210 ^ 30 + zeta 210 ^ 60 + zeta 210 ^ 90 + zeta 210 ^
      120 + zeta 210 ^ 150 + zeta 210 ^ 180 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 35) * hZ + (zeta 210 ^ 70 + zeta 210 ^ 140) * hN + (-1) * h3 + h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum8b_eq_zeta_pow : vanishingSum8b =
    fun i => zeta 210 ^ (![35, 175, 77, 217, 119, 259, 126, 168] : Fin 8 → ℕ) i := by
  obtain ⟨-, h5, h6, -, -, -, -⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum8b, h5, h6, ← pow_mul, ← pow_add]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum8b`,
the 30th-root sum obtained by doubling the $\zeta_5$-cosets $\{0, 1, 2\}$, is a primitive vanishing
sum of roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum8b :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum8b := by
  rw [vanishingSum8b_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, h5, -⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 35 + zeta 210 ^ 175 + zeta 210 ^ 77 + zeta 210 ^ 217 + zeta 210 ^ 119 + zeta 210 ^
      259 + zeta 210 ^ 126 + zeta 210 ^ 168 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 35 - zeta 210 ^ 77 - zeta 210 ^ 119) * hZ + (zeta 210 ^ 70 + zeta 210 ^ 112 +
      zeta 210 ^ 140 + zeta 210 ^ 154 + zeta 210 ^ 182 + zeta 210 ^ 224) * hN + (-1 - zeta 210 ^ 42
      - zeta 210 ^ 84) * h3 + h5
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum8c_eq_zeta_pow : vanishingSum8c =
    fun i => zeta 210 ^ (![35, 175, 77, 217, 84, 161, 301, 168] : Fin 8 → ℕ) i := by
  obtain ⟨-, h5, h6, -, -, -, -⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum8c, h5, h6, ← pow_mul, ← pow_add]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum8c`,
the 30th-root sum obtained by doubling the $\zeta_5$-cosets $\{0, 1, 3\}$, is a primitive vanishing
sum of roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum8c :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum8c := by
  rw [vanishingSum8c_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, h5, -⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 35 + zeta 210 ^ 175 + zeta 210 ^ 77 + zeta 210 ^ 217 + zeta 210 ^ 84 + zeta 210 ^
      161 + zeta 210 ^ 301 + zeta 210 ^ 168 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 35 - zeta 210 ^ 77 - zeta 210 ^ 161) * hZ + (zeta 210 ^ 70 + zeta 210 ^ 112 +
      zeta 210 ^ 140 + zeta 210 ^ 182 + zeta 210 ^ 196 + zeta 210 ^ 266) * hN + (-1 - zeta 210 ^ 42
      - zeta 210 ^ 126) * h3 + h5
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10a_eq_zeta_pow : vanishingSum10a =
    fun i => zeta 210 ^ (![30, 60, 90, 120, 150, 180, 21, 63, 147, 189] : Fin 10 → ℕ) i := by
  obtain ⟨-, -, -, h7, h10, -, -⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10a, h7, h10, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10a`,
$\zeta_7 + \dots + \zeta_7^6 + \zeta_{10} + \zeta_{10}^3 + \zeta_{10}^7 + \zeta_{10}^9$, is a
primitive vanishing sum of roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10a :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10a := by
  rw [vanishingSum10a_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, -, h5, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 30 + zeta 210 ^ 60 + zeta 210 ^ 90 + zeta 210 ^ 120 + zeta 210 ^ 150 + zeta 210 ^
      180 + zeta 210 ^ 21 + zeta 210 ^ 63 + zeta 210 ^ 147 + zeta 210 ^ 189 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 21 - zeta 210 ^ 63) * hZ + (zeta 210 ^ 42 + zeta 210 ^ 84 + zeta 210 ^ 126 +
      zeta 210 ^ 168) * hN + (-1) * h5 + h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10b_eq_zeta_pow : vanishingSum10b =
    fun i => zeta 210 ^ (![0, 70, 30, 60, 100, 130, 5, 125, 155, 185] : Fin 10 → ℕ) i := by
  obtain ⟨h3, -, -, h7, -, h21, h42⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10b, h3, h7, h21, h42, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10b`,
the 42nd-root sum with doubled $\zeta_7$-cosets $\{0, 1, 2\}$, is a primitive vanishing sum of
roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10b :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10b := by
  rw [vanishingSum10b_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 70 + zeta 210 ^ 30 + zeta 210 ^ 60 + zeta 210 ^ 100 + zeta 210 ^
      130 + zeta 210 ^ 5 + zeta 210 ^ 125 + zeta 210 ^ 155 + zeta 210 ^ 185 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 5 - zeta 210 ^ 125 - zeta 210 ^ 155 - zeta 210 ^ 185 - zeta 210 ^ 215) * hZ +
      (zeta 210 ^ 230 + zeta 210 ^ 260 + zeta 210 ^ 290 + zeta 210 ^ 320) * hN + (-zeta 210 ^ 90 -
      zeta 210 ^ 120 - zeta 210 ^ 150 - zeta 210 ^ 180) * h3 + (1 + zeta 210 ^ 70) * h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10c_eq_zeta_pow : vanishingSum10c =
    fun i => zeta 210 ^ (![0, 70, 30, 90, 100, 160, 5, 95, 155, 185] : Fin 10 → ℕ) i := by
  obtain ⟨h3, -, -, h7, -, h21, h42⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10c, h3, h7, h21, h42, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10c`,
the 42nd-root sum with doubled $\zeta_7$-cosets $\{0, 1, 3\}$, is a primitive vanishing sum of
roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10c :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10c := by
  rw [vanishingSum10c_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 70 + zeta 210 ^ 30 + zeta 210 ^ 90 + zeta 210 ^ 100 + zeta 210 ^
      160 + zeta 210 ^ 5 + zeta 210 ^ 95 + zeta 210 ^ 155 + zeta 210 ^ 185 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 5 - zeta 210 ^ 95 - zeta 210 ^ 155 - zeta 210 ^ 185 - zeta 210 ^ 215) * hZ +
      (zeta 210 ^ 200 + zeta 210 ^ 260 + zeta 210 ^ 290 + zeta 210 ^ 320) * hN + (-zeta 210 ^ 60 -
      zeta 210 ^ 120 - zeta 210 ^ 150 - zeta 210 ^ 180) * h3 + (1 + zeta 210 ^ 70) * h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10d_eq_zeta_pow : vanishingSum10d =
    fun i => zeta 210 ^ (![0, 70, 30, 120, 100, 190, 5, 95, 125, 185] : Fin 10 → ℕ) i := by
  obtain ⟨h3, -, -, h7, -, h21, h42⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10d, h3, h7, h21, h42, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10d`,
the 42nd-root sum with doubled $\zeta_7$-cosets $\{0, 1, 4\}$, is a primitive vanishing sum of
roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10d :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10d := by
  rw [vanishingSum10d_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 70 + zeta 210 ^ 30 + zeta 210 ^ 120 + zeta 210 ^ 100 + zeta 210 ^
      190 + zeta 210 ^ 5 + zeta 210 ^ 95 + zeta 210 ^ 125 + zeta 210 ^ 185 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 5 - zeta 210 ^ 95 - zeta 210 ^ 125 - zeta 210 ^ 185 - zeta 210 ^ 215) * hZ +
      (zeta 210 ^ 200 + zeta 210 ^ 230 + zeta 210 ^ 290 + zeta 210 ^ 320) * hN + (-zeta 210 ^ 60 -
      zeta 210 ^ 90 - zeta 210 ^ 150 - zeta 210 ^ 180) * h3 + (1 + zeta 210 ^ 70) * h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10e_eq_zeta_pow : vanishingSum10e =
    fun i => zeta 210 ^ (![0, 70, 30, 150, 10, 100, 5, 95, 125, 155] : Fin 10 → ℕ) i := by
  obtain ⟨h3, -, -, h7, -, h21, h42⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10e, h3, h7, h21, h42, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10e`,
the 42nd-root sum with doubled $\zeta_7$-cosets $\{0, 1, 5\}$, is a primitive vanishing sum of
roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10e :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10e := by
  rw [vanishingSum10e_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 70 + zeta 210 ^ 30 + zeta 210 ^ 150 + zeta 210 ^ 10 + zeta 210 ^
      100 + zeta 210 ^ 5 + zeta 210 ^ 95 + zeta 210 ^ 125 + zeta 210 ^ 155 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 5 - zeta 210 ^ 10 - zeta 210 ^ 95 - zeta 210 ^ 125 - zeta 210 ^ 155 - zeta 210 ^
      215) * hZ + (zeta 210 ^ 200 + zeta 210 ^ 230 + zeta 210 ^ 260 + zeta 210 ^ 320) * hN + (-zeta
      210 ^ 60 - zeta 210 ^ 90 - zeta 210 ^ 120 - zeta 210 ^ 180) * h3 + (1 + zeta 210 ^ 70) * h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

private lemma vanishingSum10f_eq_zeta_pow : vanishingSum10f =
    fun i => zeta 210 ^ (![0, 70, 60, 120, 130, 190, 5, 65, 125, 185] : Fin 10 → ℕ) i := by
  obtain ⟨h3, -, -, h7, -, h21, h42⟩ := zeta_eq_zeta_210_pow
  funext i
  fin_cases i <;>
    simp [vanishingSum10f, h3, h7, h21, h42, ← pow_mul]

/-- **Theorem 4.1.2** (converse direction): the listed sum `vanishingSum10f`,
the 42nd-root sum with doubled $\zeta_7$-cosets $\{0, 2, 4\}$, is a primitive vanishing sum of
roots of unity: it vanishes and no nonempty proper subsum vanishes. -/
theorem isMinimalVanishingRootSum_vanishingSum10f :
    rootsOfUnity.IsMinimalVanishingRootSum vanishingSum10f := by
  rw [vanishingSum10f_eq_zeta_pow]
  refine isMinimalVanishingRootSum_zeta_pow _ ?_ (by decide +kernel)
  obtain ⟨hZ, hN, h3, -, h7⟩ := zeta_210_relations
  have hsum :
      zeta 210 ^ 0 + zeta 210 ^ 70 + zeta 210 ^ 60 + zeta 210 ^ 120 + zeta 210 ^ 130 + zeta 210 ^
      190 + zeta 210 ^ 5 + zeta 210 ^ 65 + zeta 210 ^ 125 + zeta 210 ^ 185 = 0 := by
    linear_combination (exp := 1)
      (-zeta 210 ^ 5 - zeta 210 ^ 65 - zeta 210 ^ 125 - zeta 210 ^ 185 - zeta 210 ^ 215) * hZ +
      (zeta 210 ^ 170 + zeta 210 ^ 230 + zeta 210 ^ 290 + zeta 210 ^ 320) * hN + (-zeta 210 ^ 30 -
      zeta 210 ^ 90 - zeta 210 ^ 150 - zeta 210 ^ 180) * h3 + (1 + zeta 210 ^ 70) * h7
  simpa [Fin.sum_univ_succ, add_assoc] using hsum

/-! ### 4. The characterization form of Theorem 4.1.2 -/

/-- Being a minimal vanishing sum of roots of unity is invariant under `EqUpToRotPerm`, the
equivalence (rotation by a root of unity and permutation of the terms) used in Theorem 4.1.2. -/
theorem EqUpToRotPerm.isMinimalVanishingRootSum_iff {n m : ℕ} {ξ : Fin n → ℂ} {η : Fin m → ℂ}
    (h : EqUpToRotPerm ξ η) :
    rootsOfUnity.IsMinimalVanishingRootSum ξ ↔ rootsOfUnity.IsMinimalVanishingRootSum η := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := eqUpToRotPerm_iff.mp h
  have hcomp : η ∘ σ = fun i => ρ * ξ i := funext fun i => (hσ i).symm
  rw [← rootsOfUnity.isMinimalVanishingRootSum_comp_equiv_iff σ (ζ := η), hcomp,
    rootsOfUnity.isMinimalVanishingRootSum_mul_left_iff (isRootOfUnity_iff_isOfFinOrder.mp hρ)]

/-- **Theorem 4.1.2** (Conway–Jones, Poonen–Rubinstein), as a characterization: a tuple
$\xi$ of even length $0 < n \le 10$ is a primitive vanishing sum of roots of unity if and only
if it agrees, up to rotation by a root of unity and permutation, with one of the 11 listed sums
(`vanishingSum2`; `vanishingSum6`; `vanishingSum8a`, `vanishingSum8b`, `vanishingSum8c`;
`vanishingSum10a`, ..., `vanishingSum10f`). The forward direction is
`minimalVanishing_even_le_ten_classification`; the converse is the primitivity of each listed
sum. -/
theorem isMinimalVanishingRootSum_even_le_ten_iff {n : ℕ} {ξ : Fin n → ℂ}
    (hn0 : 0 < n) (hn10 : n ≤ 10) (heven : Even n) :
    rootsOfUnity.IsMinimalVanishingRootSum ξ ↔
    (n = 2 ∧ EqUpToRotPerm ξ vanishingSum2) ∨
    (n = 6 ∧ EqUpToRotPerm ξ vanishingSum6) ∨
    (n = 8 ∧ (EqUpToRotPerm ξ vanishingSum8a ∨ EqUpToRotPerm ξ vanishingSum8b ∨
      EqUpToRotPerm ξ vanishingSum8c)) ∨
    (n = 10 ∧ (EqUpToRotPerm ξ vanishingSum10a ∨ EqUpToRotPerm ξ vanishingSum10b ∨
      EqUpToRotPerm ξ vanishingSum10c ∨ EqUpToRotPerm ξ vanishingSum10d ∨
      EqUpToRotPerm ξ vanishingSum10e ∨ EqUpToRotPerm ξ vanishingSum10f)) := by
  refine ⟨fun h => minimalVanishing_even_le_ten_classification h hn0 hn10 heven, ?_⟩
  rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h | h⟩ | ⟨-, h | h | h | h | h | h⟩)
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum2
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum6
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum8a
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum8b
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum8c
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10a
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10b
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10c
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10d
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10e
  · exact h.isMinimalVanishingRootSum_iff.mpr isMinimalVanishingRootSum_vanishingSum10f

end Papers.arxiv_1004_0665
