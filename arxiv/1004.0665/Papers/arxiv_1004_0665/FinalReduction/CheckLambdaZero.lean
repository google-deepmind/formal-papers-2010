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

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic

import Papers.arxiv_1004_0665.FinalReduction.Certificates
import Papers.arxiv_1004_0665.VanishingSums.Classification
import Mathlib.Tactic.NormNum

/-!
# Finite enumerations for the final reduction: `X = 4` with `λ = 0`

This file carries out the computer enumerations of Section 8.6 of the paper (the prime `p = 5`,
`X = 4`, `λ = 0`). There `β = α ζ₅ + ᾱ ζ₅⁻¹ + γ ζ₅² + γ̄ ζ₅⁻²` with `α, γ ∈ ℤ[ζ₈₄]`, and each
public theorem states that every such `β` in an explicit finite family has `house β > 76 / 33`.

## Main results

* `bigcomp2_house_gt`: the enumeration proving Lemma 8.6.1, with `α` and `γ` both sums of two
  84th roots of unity.
* `case85_lam0_A_house_gt`: Section 8.6.4 with `γ = ζ₈₄^i` a root of unity and
  `α = γ + ζ₈₄^j + ζ₈₄^k` or `α = γ̄ + ζ₈₄^j + ζ₈₄^k`.
* `case85_lam0_B_house_gt`: Section 8.6.4 with `γ = ζ₈₄^i + ζ₈₄^j` and `α = γ + ζ₈₄^k` or
  `α = γ̄ + ζ₈₄^k`.

The names `case85_lam0_*` refer to Section 8.6, not Section 8.5.

## Implementation notes

As in `Papers.arxiv_1004_0665.FinalReduction.CheckLambdaNeZero`, each enumeration is a
`Bool`-valued function evaluated by `decide`. A candidate is discarded without computing a
conjugate when a hypothesis of the theorem fails for it: one of the six differences in Cassels'
identity `cassels_85_lam_zero`,
`4 * normTrace β = 2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) +
2 * normTrace (α - γ̄) + normTrace (α - ᾱ) + normTrace (γ - γ̄)`,
vanishes, or the identity gives `normTrace β ≥ 23 / 6`. For the remaining candidates
`hasLargeConj420` exhibits a Galois conjugate of absolute value greater than `76 / 33`. The
paper's degenerate value `√5` occurs only for candidates excluded by the hypotheses.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### The enumeration for Lemma 8.6.1 -/

/-- The innermost check for `bigcomp2_house_gt` at `α = ζ₈₄^i + ζ₈₄^j`, `γ = ζ₈₄^k + ζ₈₄^l`, with
`base = 24 * (2 * normTrace α + normTrace (α - ᾱ))` precomputed. It passes if one of `γ`,
`γ - γ̄`, `α - γ`, `α - γ̄` vanishes, if a partial sum of the terms of `4 * 24 * normTrace β`
already forces `normTrace β ≥ 23 / 6`, or if `β` has a large conjugate. -/
private def checkBigcomp2KL (i j ni nj : ℕ) (base : ℕ) (k l : ℕ) : Bool :=
  match Nat.beq (l - k) 42 with
  | true => true
  | false =>
    let nk := neg84 k
    let nl := neg84 l
    let mg := m24TwoNat k l
    let mgg := m24Diff22Nat k l nk nl
    let s1 := base + 2 * mg + mgg
    match Nat.beq mgg 0 || Nat.ble 272 s1 with
    | true => true
    | false =>
      let mag := m24Diff22Nat i j k l
      match Nat.beq mag 0 with
      | true => true
      | false =>
        let mags := m24Diff22Nat i j nk nl
        match Nat.beq mags 0 || Nat.ble 368 (s1 + 2 * mag + 2 * mags) with
        | true => true
        | false =>
          hasLargeConj420
            [(1, (5 * i + 84) % 420), (1, (5 * j + 84) % 420),
             (1, (5 * ni + 336) % 420), (1, (5 * nj + 336) % 420),
             (1, (5 * k + 168) % 420), (1, (5 * l + 168) % 420),
             (1, (5 * nk + 252) % 420), (1, (5 * nl + 252) % 420)]

/-- The check for `bigcomp2_house_gt` at `α = ζ₈₄^d + ζ₈₄^j`, over all `γ = ζ₈₄^k + ζ₈₄^l` with
`k ≤ l`. It passes outright if `gcd(j, 84) < d`, if `α = 0`, if `α = ᾱ`, or if
`24 * (2 * normTrace α + normTrace (α - ᾱ)) ≥ 136`; in the last case the hypothesis of
`bigcomp2_house_gt` that this quantity for `α` is at most that for `γ` forces
`normTrace β ≥ 23 / 6`. -/
private def checkBigcomp2DJ (d j : ℕ) : Bool :=
  let i := d % 84
  match Nat.blt (Nat.gcd j 84) d || Nat.beq ((j + 84 - i) % 84) 42 with
  | true => true
  | false =>
    let ni := neg84 i
    let nj := neg84 j
    let base := 2 * m24TwoNat i j + m24Diff22Nat i j ni nj
    match Nat.beq (m24Diff22Nat i j ni nj) 0 || Nat.ble 136 base with
    | true => true
    | false =>
      allRangeTree 84 (fun k =>
        allRangeTree 84 (fun l => checkBigcomp2KL i j ni nj base k l) k 7) 0 7

private def checkBigcomp2Div (d : ℕ) : Bool :=
  allRangeTree 84 (fun j => checkBigcomp2DJ d j) 0 7

private lemma checkBigcomp2_d1 : checkBigcomp2Div 1 = true := by decide

private lemma checkBigcomp2_d2 : checkBigcomp2Div 2 = true := by decide

private lemma checkBigcomp2_d3 : checkBigcomp2Div 3 = true := by decide

private lemma checkBigcomp2_d4 : checkBigcomp2Div 4 = true := by decide

private lemma checkBigcomp2_d6 : checkBigcomp2Div 6 = true := by decide

private lemma checkBigcomp2_d7 : checkBigcomp2Div 7 = true := by decide

private lemma checkBigcomp2_rest :
    ([12, 14, 21, 28, 42, 84] : List ℕ).all checkBigcomp2Div = true := by decide

private lemma checkBigcomp2_div_ok {d : ℕ} (hd : d ∣ 84) (hd0 : 0 < d) :
    checkBigcomp2Div d = true := by
  have hm := divs84_mem hd hd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | hd_rest
  · exact checkBigcomp2_d1
  · exact checkBigcomp2_d2
  · exact checkBigcomp2_d3
  · exact checkBigcomp2_d4
  · exact checkBigcomp2_d6
  · exact checkBigcomp2_d7
  · exact List.all_eq_true.mp checkBigcomp2_rest d (by simpa using hd_rest)

private lemma finalReductionCheckB_ge24_of_m24Diff22 {a b c d : ℕ} {x : ℂ}
    (hx : x = evalTerms84 [(1, a), (1, b), (-1, c), (-1, d)]) (hne : x ≠ 0)
    (hm : 24 * normTrace x = ((m24Diff22Nat a b c d : ℕ) : ℤ)) :
    24 ≤ m24Diff22Nat a b c d := by
  have : (24 : ℝ) ≤ (m24Diff22Nat a b c d : ℕ) := by
    rw [← Int.cast_natCast, ← hm]
    linarith [one_le_normTrace_of_ne_zero (hx ▸ evalTerms84_isIntegral _) hne]
  exact_mod_cast this

private lemma finalReductionCheckB_bigcomp2_hasLargeConj (d : ℕ) (j k l : Fin 84)
    (hd : d ∣ 84) (hd0 : 0 < d) (hdj : d ≤ Nat.gcd j.val 84) (hkl : k.val ≤ l.val)
    (hji42 : (j.val + 84 - d % 84) % 84 ≠ 42) (hlk42 : l.val - k.val ≠ 42)
    (hge1_aa : 24 ≤ m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val))
    (hge1_gg : 24 ≤ m24Diff22Nat k.val l.val (neg84 k.val) (neg84 l.val))
    (hge1_ag : 24 ≤ m24Diff22Nat (d % 84) j.val k.val l.val)
    (hge1_ags : 24 ≤ m24Diff22Nat (d % 84) j.val (neg84 k.val) (neg84 l.val))
    (hsym_nat : 2 * m24TwoNat (d % 84) j.val +
        m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val) ≤
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val (neg84 k.val) (neg84 l.val))
    (htot_lt : 2 * m24TwoNat (d % 84) j.val +
        m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val) +
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val (neg84 k.val) (neg84 l.val) +
      2 * m24Diff22Nat (d % 84) j.val k.val l.val +
      2 * m24Diff22Nat (d % 84) j.val (neg84 k.val) (neg84 l.val) < 368) :
    hasLargeConj420
      [(1, (5 * (d % 84) + 84) % 420), (1, (5 * j.val + 84) % 420),
       (1, (5 * neg84 (d % 84) + 336) % 420), (1, (5 * neg84 j.val + 336) % 420),
       (1, (5 * k.val + 168) % 420), (1, (5 * l.val + 168) % 420),
       (1, (5 * neg84 k.val + 252) % 420), (1, (5 * neg84 l.val + 252) % 420)] = true := by
  have hdj_ok := allRangeTree_sound (checkBigcomp2_div_ok hd hd0)
    (Nat.zero_le j.val) (by omega) j.isLt
  set i := d % 84
  set ni := neg84 i
  set nj := neg84 j.val
  set nk := neg84 k.val
  set nl := neg84 l.val
  have hkl_ok : checkBigcomp2KL i j.val ni nj (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj)
      k.val l.val = true := by
    simp only [checkBigcomp2DJ] at hdj_ok
    have hc1 : Nat.blt (Nat.gcd j.val 84) d = false := by
      cases hb : Nat.blt (Nat.gcd j.val 84) d
      · rfl
      · exfalso; have := Nat.blt_eq.mp hb; omega
    have hc2 : Nat.beq ((j.val + 84 - i) % 84) 42 = false := natBeq_false hji42
    have hc3 : Nat.beq (m24Diff22Nat i j.val ni nj) 0 = false := natBeq_false (by omega)
    have hc4 : Nat.ble 136 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj) = false :=
      natBle_false (by omega)
    simp only [i, ni, nj, hc1, hc2, hc3, hc4, Bool.or_self] at hdj_ok
    have hk_ok := allRangeTree_sound hdj_ok (Nat.zero_le k.val) (by omega) k.isLt
    exact allRangeTree_sound hk_ok hkl (by omega) l.isLt
  simp only [checkBigcomp2KL] at hkl_ok
  have hb0 : Nat.beq (l.val - k.val) 42 = false := natBeq_false hlk42
  have hb1 : Nat.beq (m24Diff22Nat k.val l.val nk nl) 0 = false := natBeq_false (by omega)
  have hb2 : Nat.ble 272 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl) = false := natBle_false (by omega)
  have hb3 : Nat.beq (m24Diff22Nat i j.val k.val l.val) 0 = false := natBeq_false (by omega)
  have hb4 : Nat.beq (m24Diff22Nat i j.val nk nl) 0 = false := natBeq_false (by omega)
  have hb5 : Nat.ble 368 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl +
      2 * m24Diff22Nat i j.val k.val l.val + 2 * m24Diff22Nat i j.val nk nl) = false :=
    natBle_false (by omega)
  simp only [nk, nl, hb0, hb1, hb2, hb3, hb4, hb5, Bool.or_self] at hkl_ok
  exact hkl_ok

/-- **Lemma 8.6.1, enumeration.** Let `α = ζ₈₄^d + ζ₈₄^j` with `d ∣ 84` and `d ≤ gcd(j, 84)`,
let `γ = ζ₈₄^k + ζ₈₄^l` with `k ≤ l`, and let `β = α ζ₅ + ᾱ ζ₅⁴ + γ ζ₅² + γ̄ ζ₅³`. Suppose that
`α` and `γ` are nonzero and not real, that `α ∉ {γ, γ̄}`, that
`2 * normTrace α + normTrace (α - ᾱ) ≤ 2 * normTrace γ + normTrace (γ - γ̄)`, and that
`normTrace β < 23 / 6`. Then `house β > 76 / 33`.

The inequality between `α` and `γ` is a symmetry reduction not made in the paper: it halves the
search, and can be arranged by applying `ζ₅ ↦ ζ₅²`, which exchanges the roles of `α` and `γ`. -/
theorem bigcomp2_house_gt (d : ℕ) (j k l : Fin 84) (hd : d ∣ 84) (hd0 : 0 < d)
    (hdj : d ≤ Nat.gcd j.val 84) (hkl : k.val ≤ l.val)
    (hα0 : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ 0)
    (hγ0 : zeta 84 ^ k.val + zeta 84 ^ l.val ≠ 0)
    (hαs : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val))
    (hγs : zeta 84 ^ k.val + zeta 84 ^ l.val ≠ star (zeta 84 ^ k.val + zeta 84 ^ l.val))
    (hαγ : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hαγs : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ star (zeta 84 ^ k.val + zeta 84 ^ l.val))
    (hsym : 2 * normTrace (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) +
        normTrace ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
          star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)) ≤
      2 * normTrace (zeta 84 ^ k.val + zeta 84 ^ l.val) +
        normTrace ((zeta 84 ^ k.val + zeta 84 ^ l.val) -
          star (zeta 84 ^ k.val + zeta 84 ^ l.val)))
    (hM : normTrace ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 +
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 4 +
      (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 2 +
      star (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 3) < 23 / 6) :
    (76 / 33 : ℝ) < house ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 +
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 4 +
      (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 2 +
      star (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 3) := by
  set i := d % 84
  set ni := neg84 i
  set nj := neg84 j.val
  set nk := neg84 k.val
  set nl := neg84 l.val
  set α := zeta 84 ^ i + zeta 84 ^ j.val
  set γ := zeta 84 ^ k.val + zeta 84 ^ l.val
  have hα_eq : α = evalTerms84 [(1, i), (1, j.val)] := by
    simp [α, evalTerms84_cons, evalTerms84_nil]
  have hγ_eq : γ = evalTerms84 [(1, k.val), (1, l.val)] := by
    simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαs_eq : α - star α = evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)] := by
    simp only [α, ni, nj, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  have hγs_eq : γ - star γ = evalTerms84 [(1, k.val), (1, l.val), (-1, nk), (-1, nl)] := by
    simp only [γ, nk, nl, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  have hαγ_eq : α - γ = evalTerms84 [(1, i), (1, j.val), (-1, k.val), (-1, l.val)] := by
    simp only [α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero]
    ring
  have hαγs_eq : α - star γ = evalTerms84 [(1, i), (1, j.val), (-1, nk), (-1, nl)] := by
    simp only [α, γ, nk, nl, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  have hcas := cassels_85_lam_zero (hα_eq ▸ evalTerms84_isIntegral _)
    (hα_eq ▸ evalTerms84_mem _) (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val)] (by simp)
  have hmg := twenty_four_mul_normTrace_evalTerms84 [(1, k.val), (1, l.val)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)]
    (by simp)
  have hmgg := twenty_four_mul_normTrace_evalTerms84 [(1, k.val), (1, l.val), (-1, nk), (-1, nl)]
    (by simp)
  have hmag := twenty_four_mul_normTrace_evalTerms84
    [(1, i), (1, j.val), (-1, k.val), (-1, l.val)] (by simp)
  have hmags := twenty_four_mul_normTrace_evalTerms84
    [(1, i), (1, j.val), (-1, nk), (-1, nl)] (by simp)
  rw [← hα_eq, ← m24TwoNat_eq i j.val j.isLt] at hma
  rw [← hγ_eq, ← m24TwoNat_eq k.val l.val l.isLt] at hmg
  rw [← hαs_eq, ← m24Diff22Nat_eq i j.val ni nj j.isLt (neg84_lt _) (neg84_lt _)] at hmaa
  rw [← hγs_eq, ← m24Diff22Nat_eq k.val l.val nk nl l.isLt (neg84_lt _) (neg84_lt _)] at hmgg
  rw [← hαγ_eq, ← m24Diff22Nat_eq i j.val k.val l.val j.isLt k.isLt l.isLt] at hmag
  rw [← hαγs_eq, ← m24Diff22Nat_eq i j.val nk nl j.isLt (neg84_lt _) (neg84_lt _)] at hmags
  have hge1_aa := finalReductionCheckB_ge24_of_m24Diff22 hαs_eq (sub_ne_zero.mpr hαs) hmaa
  have hge1_gg := finalReductionCheckB_ge24_of_m24Diff22 hγs_eq (sub_ne_zero.mpr hγs) hmgg
  have hge1_ag := finalReductionCheckB_ge24_of_m24Diff22 hαγ_eq (sub_ne_zero.mpr hαγ) hmag
  have hge1_ags := finalReductionCheckB_ge24_of_m24Diff22 hαγs_eq (sub_ne_zero.mpr hαγs) hmags
  have hsym_nat : 2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj ≤
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl := by
    have hreal : ((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj : ℕ) : ℝ) ≤
        ((2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl : ℕ) : ℝ) := by
      push_cast; simp only [Int.cast_natCast] at hma hmg hmaa hmgg; linarith
    exact_mod_cast hreal
  have htot_lt : 2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl +
      2 * m24Diff22Nat i j.val k.val l.val + 2 * m24Diff22Nat i j.val nk nl < 368 := by
    have hreal : ((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
        2 * m24TwoNat k.val l.val + m24Diff22Nat k.val l.val nk nl +
        2 * m24Diff22Nat i j.val k.val l.val + 2 * m24Diff22Nat i j.val nk nl : ℕ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmg hmaa hmgg hmag hmags; linarith
    exact_mod_cast hreal
  have hji42 : (j.val + 84 - i) % 84 ≠ 42 := by
    intro h42; apply hα0; dsimp only [α]
    have hmod : j.val = (i + 42) % 84 := by
      have hi_lt : i < 84 := Nat.mod_lt _ (by norm_num); omega
    rw [hmod, ← zeta_pow_mod 84 (i + 42), pow_add, zeta84_pow_42]; ring
  have hlk42 : l.val - k.val ≠ 42 := by
    intro h42; apply hγ0; dsimp only [γ]
    have hl_eq : l.val = k.val + 42 := by omega
    rw [hl_eq, pow_add, zeta84_pow_42]; ring
  have hkl_ok := finalReductionCheckB_bigcomp2_hasLargeConj d j k l hd hd0 hdj hkl hji42 hlk42
    hge1_aa hge1_gg hge1_ag hge1_ags hsym_nat htot_lt
  have hho := house_gt_of_hasLargeConj420 _ (by simp) hkl_ok
  convert hho using 2
  simp only [α, γ, i, evalTerms420_cons, evalTerms420_nil, Int.cast_one, one_mul,
    add_zero, star_add, star_zeta84_pow, add_mul, zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  ring

/-! ### Section 8.6.4 with `γ` a root of unity -/

/-- The check for `case85_lam0_A_house_gt` at `γ = ζ₈₄^i` and `α = ζ₈₄^ge + ζ₈₄^j + ζ₈₄^k`, where
`ge` is `i` or `neg84 i` according to `flip`, and `mgg = 24 * normTrace (γ - γ̄)`. It passes if a
difference in Cassels' identity vanishes, if the identity forces `normTrace β ≥ 23 / 6`, or if
`β` has a large conjugate. -/
private def check85Lam0AOne (flip : Bool) (i ni ge nge mgg j k : ℕ) : Bool :=
  match Nat.beq (k - j) 42 with
  | true => true
  | false =>
    let ma := m24ThreeNat ge j k
    let mg2 := m24TwoNat j k
    match Nat.beq ma 0 || Nat.ble 296 (2 * ma + 48 + 2 * mg2 + mgg) with
    | true => true
    | false =>
      let nj := neg84 j
      let nk := neg84 k
      let maa := m24 [(1, ge), (1, j), (1, k), (-1, nge), (-1, nj), (-1, nk)]
      match intEqZero maa with
      | true => true
      | false =>
        let other := if flip then i else ni
        let mother := m24 [(1, ge), (1, j), (1, k), (-1, other)]
        match intEqZero mother ||
            intGe (2 * (ma : ℤ) + 48 + 2 * (mg2 : ℤ) + 2 * mother + maa + (mgg : ℤ)) 368 with
        | true => true
        | false =>
          hasLargeConj420
            [(1, (5 * ge + 84) % 420), (1, (5 * j + 84) % 420), (1, (5 * k + 84) % 420),
             (1, (5 * nge + 336) % 420), (1, (5 * nj + 336) % 420), (1, (5 * nk + 336) % 420),
             (1, (5 * i + 168) % 420), (1, (5 * ni + 252) % 420)]

private def check85Lam0ADiv (flip : Bool) (d : ℕ) : Bool :=
  let i := d % 84
  let ni := neg84 i
  match Nat.beq i ni with
  | true => true
  | false =>
    let ge := if flip then ni else i
    let nge := neg84 ge
    let mgg := 96 - 2 * r84Nat (i + 84 - ni)
    allRangeTree 84 (fun j =>
      allRangeTree 84 (fun k => check85Lam0AOne flip i ni ge nge mgg j k) j 7) 0 7

private lemma check85Lam0A_f1 : check85Lam0ADiv false 1 = true := by decide

private lemma check85Lam0A_f2 : check85Lam0ADiv false 2 = true := by decide

private lemma check85Lam0A_f3 : check85Lam0ADiv false 3 = true := by decide

private lemma check85Lam0A_f4 : check85Lam0ADiv false 4 = true := by decide

private lemma check85Lam0A_f6 : check85Lam0ADiv false 6 = true := by decide

private lemma check85Lam0A_f7 : check85Lam0ADiv false 7 = true := by decide

private lemma check85Lam0A_f12 : check85Lam0ADiv false 12 = true := by decide

private lemma check85Lam0A_f14 : check85Lam0ADiv false 14 = true := by decide

private lemma check85Lam0A_f21 : check85Lam0ADiv false 21 = true := by decide

private lemma check85Lam0A_f28 : check85Lam0ADiv false 28 = true := by decide

private lemma check85Lam0A_f42 : check85Lam0ADiv false 42 = true := by decide

private lemma check85Lam0A_f84 : check85Lam0ADiv false 84 = true := by decide

private lemma check85Lam0A_t1 : check85Lam0ADiv true 1 = true := by decide

private lemma check85Lam0A_t2 : check85Lam0ADiv true 2 = true := by decide

private lemma check85Lam0A_t3 : check85Lam0ADiv true 3 = true := by decide

private lemma check85Lam0A_t4 : check85Lam0ADiv true 4 = true := by decide

private lemma check85Lam0A_t6 : check85Lam0ADiv true 6 = true := by decide

private lemma check85Lam0A_t7 : check85Lam0ADiv true 7 = true := by decide

private lemma check85Lam0A_t12 : check85Lam0ADiv true 12 = true := by decide

private lemma check85Lam0A_t14 : check85Lam0ADiv true 14 = true := by decide

private lemma check85Lam0A_t21 : check85Lam0ADiv true 21 = true := by decide

private lemma check85Lam0A_t28 : check85Lam0ADiv true 28 = true := by decide

private lemma check85Lam0A_t42 : check85Lam0ADiv true 42 = true := by decide

private lemma check85Lam0A_t84 : check85Lam0ADiv true 84 = true := by decide

private lemma check85Lam0A_div_ok (flip : Bool) {d : ℕ} (hd : d ∣ 84) (hd0 : 0 < d) :
    check85Lam0ADiv flip d = true := by
  have hm := divs84_mem hd hd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  cases flip
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check85Lam0A_f1
    · exact check85Lam0A_f2
    · exact check85Lam0A_f3
    · exact check85Lam0A_f4
    · exact check85Lam0A_f6
    · exact check85Lam0A_f7
    · exact check85Lam0A_f12
    · exact check85Lam0A_f14
    · exact check85Lam0A_f21
    · exact check85Lam0A_f28
    · exact check85Lam0A_f42
    · exact check85Lam0A_f84
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check85Lam0A_t1
    · exact check85Lam0A_t2
    · exact check85Lam0A_t3
    · exact check85Lam0A_t4
    · exact check85Lam0A_t6
    · exact check85Lam0A_t7
    · exact check85Lam0A_t12
    · exact check85Lam0A_t14
    · exact check85Lam0A_t21
    · exact check85Lam0A_t28
    · exact check85Lam0A_t42
    · exact check85Lam0A_t84

private lemma finalReductionCheckB_lam0A_diff_and_ne (flip : Bool) (i : ℕ) (j k : Fin 84)
    (hαγ : zeta 84 ^ (if flip then neg84 i else i) + zeta 84 ^ j.val + zeta 84 ^ k.val ≠
      zeta 84 ^ i)
    (hαγs : zeta 84 ^ (if flip then neg84 i else i) + zeta 84 ^ j.val + zeta 84 ^ k.val ≠
      star (zeta 84 ^ i)) :
    let ge := if flip then neg84 i else i
    let other := if flip then i else neg84 i
    let γ := zeta 84 ^ i
    let α := zeta 84 ^ ge + zeta 84 ^ j.val + zeta 84 ^ k.val
    (normTrace (α - γ) + normTrace (α - star γ) =
      normTrace (evalTerms84 [(1, j.val), (1, k.val)]) +
        normTrace (evalTerms84 [(1, ge), (1, j.val), (1, k.val), (-1, other)])) ∧
    evalTerms84 [(1, ge), (1, j.val), (1, k.val), (-1, other)] ≠ 0 := by
  dsimp only
  set ge := if flip then neg84 i else i
  set other := if flip then i else neg84 i
  set γ := zeta 84 ^ i
  set α := zeta 84 ^ ge + zeta 84 ^ j.val + zeta 84 ^ k.val
  cases flip
  · have h1' : α - γ = evalTerms84 [(1, j.val), (1, k.val)] := by
      simp only [α, γ, ge, Bool.false_eq_true, ↓reduceIte, evalTerms84_cons, evalTerms84_nil,
        Int.cast_one, one_mul, add_zero]
      ring
    have h2' : α - star γ = evalTerms84 [(1, ge), (1, j.val), (1, k.val), (-1, other)] := by
      simp only [α, γ, other, Bool.false_eq_true, ↓reduceIte, evalTerms84_cons, evalTerms84_nil,
        Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, star_zeta84_pow]
      ring
    exact ⟨by rw [h1', h2'], by rw [← h2']; exact sub_ne_zero.mpr hαγs⟩
  · have h1' : α - star γ = evalTerms84 [(1, j.val), (1, k.val)] := by
      simp only [α, γ, ge, ↓reduceIte, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul,
        add_zero, star_zeta84_pow]
      ring
    have h2' : α - γ = evalTerms84 [(1, ge), (1, j.val), (1, k.val), (-1, other)] := by
      simp only [α, γ, other, ↓reduceIte, evalTerms84_cons, evalTerms84_nil, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul, add_zero]
      ring
    exact ⟨by rw [h1', h2', add_comm], by rw [← h2']; exact sub_ne_zero.mpr hαγ⟩

private lemma finalReductionCheckB_ge24_of_m24 {l : List (ℤ × ℕ)} {x : ℂ}
    (hx : x = evalTerms84 l) (hne : x ≠ 0) (hm : 24 * normTrace x = (m24 l : ℤ)) :
    24 ≤ m24 l := by
  have : (24 : ℝ) ≤ (m24 l : ℤ) := by
    rw [← hm]; linarith [one_le_normTrace_of_ne_zero (hx ▸ evalTerms84_isIntegral _) hne]
  exact_mod_cast this

private lemma finalReductionCheckB_hmgg_nat (i : ℕ) :
    ((96 - 2 * r84Nat (i + 84 - neg84 i) : ℕ) : ℤ) = m24 [(1, i), (-1, neg84 i)] := by
  have h0 := m24_nonneg [(1, i), (-1, neg84 i)] (by simp)
  have hni_lt : neg84 i < 84 := neg84_lt i
  have hm : m24 [(1, i), (-1, neg84 i)] = 48 - 2 * r84 (i + 84 - neg84 i) := by
    simp only [m24, m24Pairs, Nat.mod_eq_of_lt hni_lt]; ring
  have hle : 2 * r84Nat (i + 84 - neg84 i) ≤ 96 := by
    have hz : ((2 * r84Nat (i + 84 - neg84 i) : ℕ) : ℤ) ≤ 96 := by
      push_cast; rw [r84Nat_eq]; linarith
    exact_mod_cast hz
  rw [Nat.cast_sub hle, hm]; push_cast; rw [r84Nat_eq]; ring

private lemma finalReductionCheckB_lam0A_hasLargeConj (flip : Bool) (d : ℕ) (j k : Fin 84)
    (hd : d ∣ 84) (hd0 : 0 < d) (hjk : j.val ≤ k.val)
    (hi_ne_ni : d % 84 ≠ neg84 (d % 84)) (hkj42 : k.val - j.val ≠ 42)
    (hge1_α : 24 ≤ m24ThreeNat (if flip then neg84 (d % 84) else d % 84) j.val k.val)
    (hge1_aa : 24 ≤ m24 [(1, if flip then neg84 (d % 84) else d % 84), (1, j.val), (1, k.val),
      (-1, neg84 (if flip then neg84 (d % 84) else d % 84)), (-1, neg84 j.val), (-1, neg84 k.val)])
    (hge1_other : 24 ≤ m24 [(1, if flip then neg84 (d % 84) else d % 84), (1, j.val), (1, k.val),
      (-1, if flip then d % 84 else neg84 (d % 84))])
    (htot_lt : 2 * (m24ThreeNat (if flip then neg84 (d % 84) else d % 84) j.val k.val : ℤ) + 48 +
      2 * (m24TwoNat j.val k.val : ℤ) +
      2 * m24 [(1, if flip then neg84 (d % 84) else d % 84), (1, j.val), (1, k.val),
        (-1, if flip then d % 84 else neg84 (d % 84))] +
      m24 [(1, if flip then neg84 (d % 84) else d % 84), (1, j.val), (1, k.val),
        (-1, neg84 (if flip then neg84 (d % 84) else d % 84)),
        (-1, neg84 j.val), (-1, neg84 k.val)] +
      ((96 - 2 * r84Nat (d % 84 + 84 - neg84 (d % 84)) : ℕ) : ℤ) < 368)
    (hpre_lt : 2 * m24ThreeNat (if flip then neg84 (d % 84) else d % 84) j.val k.val + 48 +
      2 * m24TwoNat j.val k.val + (96 - 2 * r84Nat (d % 84 + 84 - neg84 (d % 84))) < 296) :
    let i := d % 84
    let ge := if flip then neg84 i else i
    hasLargeConj420
      [(1, (5 * ge + 84) % 420), (1, (5 * j.val + 84) % 420), (1, (5 * k.val + 84) % 420),
       (1, (5 * neg84 ge + 336) % 420), (1, (5 * neg84 j.val + 336) % 420),
       (1, (5 * neg84 k.val + 336) % 420),
       (1, (5 * i + 168) % 420), (1, (5 * neg84 i + 252) % 420)] = true := by
  dsimp only
  have h1 := check85Lam0A_div_ok flip hd hd0
  set i := d % 84
  set ni := neg84 i
  set ge := if flip then ni else i
  set nge := neg84 ge
  set nj := neg84 j.val
  set nk := neg84 k.val
  set other := if flip then i else ni
  simp only [check85Lam0ADiv] at h1
  have hni_b : Nat.beq i ni = false := natBeq_false hi_ne_ni
  simp only [i, ni, hni_b] at h1
  have h2 := allRangeTree_sound h1 (Nat.zero_le j.val) (by omega) j.isLt
  have h3 := allRangeTree_sound h2 hjk (by omega) k.isLt
  dsimp only [check85Lam0AOne] at h3
  have hb0 : Nat.beq (k.val - j.val) 42 = false := natBeq_false hkj42
  have hb1 : Nat.beq (m24ThreeNat ge j.val k.val) 0 = false := natBeq_false (by omega)
  have hb2 : Nat.ble 296 (2 * m24ThreeNat ge j.val k.val + 48 + 2 * m24TwoNat j.val k.val +
      (96 - 2 * r84Nat (i + 84 - ni))) = false := natBle_false hpre_lt
  have hb3 : intEqZero (m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)]) =
      false := (intEqZero_eq_false _).mpr (by omega)
  have hb4 : intEqZero (m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)]) = false :=
    (intEqZero_eq_false _).mpr (by omega)
  have hb5 : intGe (2 * (m24ThreeNat ge j.val k.val : ℤ) + 48 + 2 * (m24TwoNat j.val k.val : ℤ) +
      2 * m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)] +
      m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] +
      ((96 - 2 * r84Nat (i + 84 - ni) : ℕ) : ℤ)) 368 = false := (intGe_eq_false _ _).mpr htot_lt
  -- Fold local let-bindings (ge, nge, nj, nk, other) in the unfolded checker guards.
  change (match Nat.beq (k.val - j.val) 42 with
    | true => true
    | false =>
      match Nat.beq (m24ThreeNat ge j.val k.val) 0 ||
        Nat.ble 296 (2 * m24ThreeNat ge j.val k.val + 48 + 2 * m24TwoNat j.val k.val +
          (96 - 2 * r84Nat (i + 84 - ni))) with
      | true => true
      | false =>
        match intEqZero (m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)]) with
        | true => true
        | false =>
          match intEqZero (m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)]) ||
            intGe (2 * (m24ThreeNat ge j.val k.val : ℤ) + 48 + 2 * (m24TwoNat j.val k.val : ℤ) +
              2 * m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)] +
              m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] +
              ((96 - 2 * r84Nat (i + 84 - ni) : ℕ) : ℤ)) 368 with
          | true => true
          | false => _) = true at h3
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, Bool.or_self] at h3
  exact h3

/-- **Section 8.6.4, enumeration for `γ` a root of unity.** Let `γ = ζ₈₄^d` with `d ∣ 84`, let
`α = g + ζ₈₄^j + ζ₈₄^k` with `j ≤ k`, where `g = γ` if `flip = false` and `g = γ̄` if
`flip = true`, and let `β = α ζ₅ + ᾱ ζ₅⁴ + γ ζ₅² + γ̄ ζ₅³`. If `γ` is not real, `α` is nonzero
and not real, `α ∉ {γ, γ̄}` and `normTrace β < 23 / 6`, then `house β > 76 / 33`. -/
theorem case85_lam0_A_house_gt (flip : Bool) (d : ℕ) (j k : Fin 84) (hd : d ∣ 84) (hd0 : 0 < d)
    (hjk : j.val ≤ k.val)
    (hγs : zeta 84 ^ (d % 84) ≠ star (zeta 84 ^ (d % 84)))
    (hα0 : (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
      zeta 84 ^ j.val + zeta 84 ^ k.val ≠ 0)
    (hαs : (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
      zeta 84 ^ j.val + zeta 84 ^ k.val ≠
      star ((if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ j.val + zeta 84 ^ k.val))
    (hαγ : (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
      zeta 84 ^ j.val + zeta 84 ^ k.val ≠ zeta 84 ^ (d % 84))
    (hαγs : (if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
      zeta 84 ^ j.val + zeta 84 ^ k.val ≠ star (zeta 84 ^ (d % 84)))
    (hM : normTrace (((if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ j.val + zeta 84 ^ k.val) * zeta 5 +
      star ((if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ j.val + zeta 84 ^ k.val) * zeta 5 ^ 4 +
      zeta 84 ^ (d % 84) * zeta 5 ^ 2 + star (zeta 84 ^ (d % 84)) * zeta 5 ^ 3) < 23 / 6) :
    (76 / 33 : ℝ) < house (((if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ j.val + zeta 84 ^ k.val) * zeta 5 +
      star ((if flip then star (zeta 84 ^ (d % 84)) else zeta 84 ^ (d % 84)) +
        zeta 84 ^ j.val + zeta 84 ^ k.val) * zeta 5 ^ 4 +
      zeta 84 ^ (d % 84) * zeta 5 ^ 2 + star (zeta 84 ^ (d % 84)) * zeta 5 ^ 3) := by
  set i := d % 84
  set ni := neg84 i
  set ge := if flip then ni else i
  set nge := neg84 ge
  set nj := neg84 j.val
  set nk := neg84 k.val
  set other := if flip then i else ni
  have hge_eq : (if flip then star (zeta 84 ^ i) else zeta 84 ^ i) = zeta 84 ^ ge := by
    cases flip
    · rfl
    · dsimp only [ge, ni]; simp only [↓reduceIte]; exact star_zeta84_pow i
  rw [hge_eq] at hα0 hαs hαγ hαγs hM ⊢
  set γ := zeta 84 ^ i
  set α := zeta 84 ^ ge + zeta 84 ^ j.val + zeta 84 ^ k.val
  have hi_ne_ni : i ≠ ni := by
    intro h; apply hγs; rw [star_zeta84_pow]; exact congrArg (zeta 84 ^ ·) h
  have hkj42 : k.val - j.val ≠ 42 := by
    intro h42
    have hk_eq : k.val = j.val + 42 := by omega
    have hα_simp : α = zeta 84 ^ ge := by
      dsimp only [α]; rw [hk_eq, pow_add, zeta84_pow_42]; ring
    cases flip
    · exact hαγ (by simpa [ge] using hα_simp)
    · apply hαγs
      rw [hα_simp, star_zeta84_pow]
      rfl
  have hα_eq : α = evalTerms84 [(1, ge), (1, j.val), (1, k.val)] := by
    simp only [α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul, add_zero]; ring
  have hγ_eq : γ = evalTerms84 [(1, i)] := by simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαs_eq : α - star α =
      evalTerms84 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] := by
    simp only [α, nge, nj, nk, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  have hγs_eq : γ - star γ = evalTerms84 [(1, i), (-1, ni)] := by
    simp only [γ, ni, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_zeta84_pow]
    ring
  obtain ⟨hdiff_sum, hother_ne⟩ := finalReductionCheckB_lam0A_diff_and_ne flip i j k hαγ hαγs
  have hcas := cassels_85_lam_zero (hα_eq ▸ evalTerms84_isIntegral _)
    (hα_eq ▸ evalTerms84_mem _) (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
  have hγ_nt : normTrace γ = 1 := normTrace_rootOfUnity (isRootOfUnity_zeta_pow 84 (by norm_num) i)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, ge), (1, j.val), (1, k.val)] (by simp)
  have hmg2 := twenty_four_mul_normTrace_evalTerms84 [(1, j.val), (1, k.val)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84
    [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] (by simp)
  have hmgg := twenty_four_mul_normTrace_evalTerms84 [(1, i), (-1, ni)] (by simp)
  have hmother := twenty_four_mul_normTrace_evalTerms84
    [(1, ge), (1, j.val), (1, k.val), (-1, other)] (by simp)
  rw [← hα_eq, ← m24ThreeNat_eq ge j.val k.val j.isLt k.isLt] at hma
  rw [← m24TwoNat_eq j.val k.val k.isLt] at hmg2
  rw [← hαs_eq] at hmaa
  rw [← hγs_eq] at hmgg
  have hmgg_nat : ((96 - 2 * r84Nat (i + 84 - ni) : ℕ) : ℤ) = m24 [(1, i), (-1, ni)] :=
    finalReductionCheckB_hmgg_nat i
  have hge1_α : 24 ≤ m24ThreeNat ge j.val k.val := by
    have : (24 : ℝ) ≤ (m24ThreeNat ge j.val k.val : ℕ) := by
      rw [← Int.cast_natCast, ← hma]
      linarith [one_le_normTrace_of_ne_zero (hα_eq ▸ evalTerms84_isIntegral _) hα0]
    exact_mod_cast this
  have hge1_aa := finalReductionCheckB_ge24_of_m24 hαs_eq (sub_ne_zero.mpr hαs) hmaa
  have hge1_other : 24 ≤ m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)] :=
    finalReductionCheckB_ge24_of_m24 rfl hother_ne hmother
  have htot_lt : 2 * (m24ThreeNat ge j.val k.val : ℤ) + 48 + 2 * (m24TwoNat j.val k.val : ℤ) +
      2 * m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)] +
      m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] +
      ((96 - 2 * r84Nat (i + 84 - ni) : ℕ) : ℤ) < 368 := by
    rw [hmgg_nat]
    have hreal : ((2 * (m24ThreeNat ge j.val k.val : ℤ) + 48 + 2 * (m24TwoNat j.val k.val : ℤ) +
        2 * m24 [(1, ge), (1, j.val), (1, k.val), (-1, other)] +
        m24 [(1, ge), (1, j.val), (1, k.val), (-1, nge), (-1, nj), (-1, nk)] +
        m24 [(1, i), (-1, ni)] : ℤ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmg2; linarith
    exact_mod_cast hreal
  have hpre_lt : 2 * m24ThreeNat ge j.val k.val + 48 + 2 * m24TwoNat j.val k.val +
      (96 - 2 * r84Nat (i + 84 - ni)) < 296 := by omega
  have h3 := finalReductionCheckB_lam0A_hasLargeConj flip d j k hd hd0 hjk hi_ne_ni hkj42
    hge1_α hge1_aa hge1_other htot_lt hpre_lt
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h3
  convert hho using 2
  simp only [α, γ, i, ni, ge, evalTerms420_cons, evalTerms420_nil, Int.cast_one,
    one_mul, add_zero, star_add, star_zeta84_pow, add_mul, zeta84_mul_zeta5_eq,
    zeta84_mul_zeta5_one]
  ring

/-! ### Section 8.6.4 with `γ` a sum of two roots of unity -/

/-- The check for `case85_lam0_B_house_gt` at `γ = ζ₈₄^d + ζ₈₄^j`, over all
`α = g + ζ₈₄^k` with `g = γ` or `g = γ̄` according to `flip`. It passes if `gcd(j, 84) < d`, if
`γ = 0`, if a difference in Cassels' identity vanishes, if the identity forces
`normTrace β ≥ 23 / 6`, or if `β` has a large conjugate. -/
private def check85Lam0BOne (flip : Bool) (d j : ℕ) : Bool :=
  let i := d % 84
  match Nat.blt (Nat.gcd j 84) d || Nat.beq ((j + 84 - i) % 84) 42 with
  | true => true
  | false =>
    let ni := neg84 i
    let nj := neg84 j
    let mg := m24TwoNat i j
    let mgg := m24Diff22Nat i j ni nj
    match Nat.beq mgg 0 with
    | true => true
    | false =>
      let g0 := if flip then ni else i
      let g1 := if flip then nj else j
      let o0 := if flip then i else ni
      let o1 := if flip then j else nj
      let ng0 := neg84 g0
      let ng1 := neg84 g1
      let pre := 2 * mg + 48 + mgg
      allRangeTree 84 (fun k =>
        let ma := m24ThreeNat g0 g1 k
        match Nat.beq ma 0 || Nat.ble 296 (2 * ma + pre) with
        | true => true
        | false =>
          let nk := neg84 k
          let maa := m24 [(1, g0), (1, g1), (1, k), (-1, ng0), (-1, ng1), (-1, nk)]
          match intEqZero maa with
          | true => true
          | false =>
            let mother := m24 [(1, g0), (1, g1), (1, k), (-1, o0), (-1, o1)]
            match intEqZero mother ||
                intGe (2 * (ma : ℤ) + (pre : ℤ) + 2 * mother + maa) 368 with
            | true => true
            | false =>
              hasLargeConj420
                [(1, (5 * g0 + 84) % 420), (1, (5 * g1 + 84) % 420), (1, (5 * k + 84) % 420),
                 (1, (5 * ng0 + 336) % 420), (1, (5 * ng1 + 336) % 420),
                 (1, (5 * nk + 336) % 420),
                 (1, (5 * i + 168) % 420), (1, (5 * j + 168) % 420),
                 (1, (5 * ni + 252) % 420), (1, (5 * nj + 252) % 420)]) 0 7

private def check85Lam0BDiv (flip : Bool) (d : ℕ) : Bool :=
  allRangeTree 84 (fun j => check85Lam0BOne flip d j) 0 7

private lemma check85Lam0B_f1 : check85Lam0BDiv false 1 = true := by decide

private lemma check85Lam0B_f2 : check85Lam0BDiv false 2 = true := by decide

private lemma check85Lam0B_f3 : check85Lam0BDiv false 3 = true := by decide

private lemma check85Lam0B_f4 : check85Lam0BDiv false 4 = true := by decide

private lemma check85Lam0B_frest :
    ([6, 7, 12, 14, 21, 28, 42, 84] : List ℕ).all (check85Lam0BDiv false) = true := by decide

private lemma check85Lam0B_t1 : check85Lam0BDiv true 1 = true := by decide

private lemma check85Lam0B_t2 : check85Lam0BDiv true 2 = true := by decide

private lemma check85Lam0B_t3 : check85Lam0BDiv true 3 = true := by decide

private lemma check85Lam0B_t4 : check85Lam0BDiv true 4 = true := by decide

private lemma check85Lam0B_trest :
    ([6, 7, 12, 14, 21, 28, 42, 84] : List ℕ).all (check85Lam0BDiv true) = true := by decide

private lemma check85Lam0B_div_ok (flip : Bool) {d : ℕ} (hd : d ∣ 84) (hd0 : 0 < d) :
    check85Lam0BDiv flip d = true := by
  have hm := divs84_mem hd hd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  cases flip
  · rcases hm with rfl | rfl | rfl | rfl | hd_rest
    · exact check85Lam0B_f1
    · exact check85Lam0B_f2
    · exact check85Lam0B_f3
    · exact check85Lam0B_f4
    · exact List.all_eq_true.mp check85Lam0B_frest d (by simpa using hd_rest)
  · rcases hm with rfl | rfl | rfl | rfl | hd_rest
    · exact check85Lam0B_t1
    · exact check85Lam0B_t2
    · exact check85Lam0B_t3
    · exact check85Lam0B_t4
    · exact List.all_eq_true.mp check85Lam0B_trest d (by simpa using hd_rest)

private lemma finalReductionCheckB_lam0B_diff_and_ne (flip : Bool) (i : ℕ) (j k : Fin 84)
    (hαγ : zeta 84 ^ (if flip then neg84 i else i) +
        zeta 84 ^ (if flip then neg84 j.val else j.val) + zeta 84 ^ k.val ≠
      zeta 84 ^ i + zeta 84 ^ j.val)
    (hαγs : zeta 84 ^ (if flip then neg84 i else i) +
        zeta 84 ^ (if flip then neg84 j.val else j.val) + zeta 84 ^ k.val ≠
      star (zeta 84 ^ i + zeta 84 ^ j.val)) :
    let g0 := if flip then neg84 i else i
    let g1 := if flip then neg84 j.val else j.val
    let o0 := if flip then i else neg84 i
    let o1 := if flip then j.val else neg84 j.val
    let γ := zeta 84 ^ i + zeta 84 ^ j.val
    let α := zeta 84 ^ g0 + zeta 84 ^ g1 + zeta 84 ^ k.val
    (normTrace (α - γ) + normTrace (α - star γ) =
      1 + normTrace (evalTerms84 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)])) ∧
    evalTerms84 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] ≠ 0 := by
  dsimp only
  set g0 := if flip then neg84 i else i
  set g1 := if flip then neg84 j.val else j.val
  set o0 := if flip then i else neg84 i
  set o1 := if flip then j.val else neg84 j.val
  set γ := zeta 84 ^ i + zeta 84 ^ j.val
  set α := zeta 84 ^ g0 + zeta 84 ^ g1 + zeta 84 ^ k.val
  have hzk_nt : normTrace (zeta 84 ^ k.val) = 1 :=
    normTrace_rootOfUnity (isRootOfUnity_zeta_pow 84 (by norm_num) k.val)
  cases flip
  · have h1' : α - γ = zeta 84 ^ k.val := by simp [α, γ, g0, g1]
    have h2' : α - star γ = evalTerms84 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] := by
      simp only [α, γ, o0, o1, Bool.false_eq_true, ↓reduceIte, evalTerms84_cons, evalTerms84_nil,
        Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, star_add, star_zeta84_pow]
      ring
    exact ⟨by rw [h1', hzk_nt, h2'], by rw [← h2']; exact sub_ne_zero.mpr hαγs⟩
  · have h1' : α - star γ = zeta 84 ^ k.val := by
      simp only [α, γ, g0, g1, ↓reduceIte, star_add, star_zeta84_pow]
      ring
    have h2' : α - γ = evalTerms84 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] := by
      simp only [α, γ, o0, o1, ↓reduceIte, evalTerms84_cons, evalTerms84_nil, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul, add_zero]
      ring
    exact ⟨by rw [h1', hzk_nt, h2', add_comm], by rw [← h2']; exact sub_ne_zero.mpr hαγ⟩

private lemma finalReductionCheckB_lam0B_hasLargeConj (flip : Bool) (d : ℕ) (j k : Fin 84)
    (hd : d ∣ 84) (hd0 : 0 < d) (hdj : d ≤ Nat.gcd j.val 84)
    (hji42 : (j.val + 84 - d % 84) % 84 ≠ 42)
    (hge1_gg : 24 ≤ m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val))
    (hge1_α : 24 ≤ m24ThreeNat (if flip then neg84 (d % 84) else d % 84)
      (if flip then neg84 j.val else j.val) k.val)
    (hge1_aa : 24 ≤ m24 [(1, if flip then neg84 (d % 84) else d % 84),
      (1, if flip then neg84 j.val else j.val), (1, k.val),
      (-1, neg84 (if flip then neg84 (d % 84) else d % 84)),
      (-1, neg84 (if flip then neg84 j.val else j.val)), (-1, neg84 k.val)])
    (hge1_other : 24 ≤ m24 [(1, if flip then neg84 (d % 84) else d % 84),
      (1, if flip then neg84 j.val else j.val), (1, k.val),
      (-1, if flip then d % 84 else neg84 (d % 84)),
      (-1, if flip then j.val else neg84 j.val)])
    (htot_lt : 2 * (m24ThreeNat (if flip then neg84 (d % 84) else d % 84)
        (if flip then neg84 j.val else j.val) k.val : ℤ) +
      ((2 * m24TwoNat (d % 84) j.val + 48 +
        m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val) : ℕ) : ℤ) +
      2 * m24 [(1, if flip then neg84 (d % 84) else d % 84),
        (1, if flip then neg84 j.val else j.val), (1, k.val),
        (-1, if flip then d % 84 else neg84 (d % 84)),
        (-1, if flip then j.val else neg84 j.val)] +
      m24 [(1, if flip then neg84 (d % 84) else d % 84),
        (1, if flip then neg84 j.val else j.val), (1, k.val),
        (-1, neg84 (if flip then neg84 (d % 84) else d % 84)),
        (-1, neg84 (if flip then neg84 j.val else j.val)), (-1, neg84 k.val)] < 368)
    (hpre_lt : 2 * m24ThreeNat (if flip then neg84 (d % 84) else d % 84)
        (if flip then neg84 j.val else j.val) k.val +
      (2 * m24TwoNat (d % 84) j.val + 48 +
        m24Diff22Nat (d % 84) j.val (neg84 (d % 84)) (neg84 j.val)) < 296) :
    let i := d % 84
    let g0 := if flip then neg84 i else i
    let g1 := if flip then neg84 j.val else j.val
    hasLargeConj420
      [(1, (5 * g0 + 84) % 420), (1, (5 * g1 + 84) % 420), (1, (5 * k.val + 84) % 420),
       (1, (5 * neg84 g0 + 336) % 420), (1, (5 * neg84 g1 + 336) % 420),
       (1, (5 * neg84 k.val + 336) % 420),
       (1, (5 * i + 168) % 420), (1, (5 * j.val + 168) % 420),
       (1, (5 * neg84 i + 252) % 420), (1, (5 * neg84 j.val + 252) % 420)] = true := by
  dsimp only
  have h2 := allRangeTree_sound (check85Lam0B_div_ok flip hd hd0)
    (Nat.zero_le j.val) (by omega) j.isLt
  set i := d % 84
  set ni := neg84 i
  set nj := neg84 j.val
  set g0 := if flip then ni else i
  set g1 := if flip then nj else j.val
  set o0 := if flip then i else ni
  set o1 := if flip then j.val else nj
  set ng0 := neg84 g0
  set ng1 := neg84 g1
  set nk := neg84 k.val
  dsimp only [check85Lam0BOne] at h2
  have hc1 : Nat.blt (Nat.gcd j.val 84) d = false := by
    cases hb : Nat.blt (Nat.gcd j.val 84) d
    · rfl
    · exfalso; have := Nat.blt_eq.mp hb; omega
  have hc2 : Nat.beq ((j.val + 84 - i) % 84) 42 = false := natBeq_false hji42
  have hc3 : Nat.beq (m24Diff22Nat i j.val ni nj) 0 = false := natBeq_false (by omega)
  -- Fold local let-bindings (i, ni, nj) in the outer checker guards.
  change (match Nat.blt (Nat.gcd j.val 84) d || Nat.beq ((j.val + 84 - i) % 84) 42 with
    | true => true
    | false =>
      match Nat.beq (m24Diff22Nat i j.val ni nj) 0 with
      | true => true
      | false => _) = true at h2
  simp only [hc1, hc2, hc3, Bool.or_self] at h2
  have hk_ok := allRangeTree_sound h2 (Nat.zero_le k.val) (by omega) k.isLt
  have hb1 : Nat.beq (m24ThreeNat g0 g1 k.val) 0 = false := natBeq_false (by omega)
  have hb2 : Nat.ble 296 (2 * m24ThreeNat g0 g1 k.val +
      (2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj)) = false := natBle_false hpre_lt
  have hb3 : intEqZero (m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)]) =
      false := (intEqZero_eq_false _).mpr (by omega)
  have hb4 : intEqZero (m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)]) = false :=
    (intEqZero_eq_false _).mpr (by omega)
  have hb5 : intGe (2 * (m24ThreeNat g0 g1 k.val : ℤ) +
      ((2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj : ℕ) : ℤ) +
      2 * m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] +
      m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)]) 368 = false :=
    (intGe_eq_false _ _).mpr htot_lt
  -- Fold local let-bindings (g0, g1, o0, o1, ng0, ng1, nk) in the inner checker guards.
  change (match Nat.beq (m24ThreeNat g0 g1 k.val) 0 ||
      Nat.ble 296 (2 * m24ThreeNat g0 g1 k.val +
        (2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj)) with
    | true => true
    | false =>
      match intEqZero (m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)]) with
      | true => true
      | false =>
        match intEqZero (m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)]) ||
          intGe (2 * (m24ThreeNat g0 g1 k.val : ℤ) +
            ((2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj : ℕ) : ℤ) +
            2 * m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] +
            m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)]) 368 with
        | true => true
        | false => _) = true at hk_ok
  simp only [hb1, hb2, hb3, hb4, hb5, Bool.or_self] at hk_ok
  exact hk_ok

/-- **Section 8.6.4, enumeration for `γ` a sum of two roots of unity.** Let
`γ = ζ₈₄^d + ζ₈₄^j` with `d ∣ 84` and `d ≤ gcd(j, 84)`, let `α = g + ζ₈₄^k`, where `g = γ` if
`flip = false` and `g = γ̄` if `flip = true`, and let `β = α ζ₅ + ᾱ ζ₅⁴ + γ ζ₅² + γ̄ ζ₅³`. If
`α` and `γ` are nonzero and not real, `α ∉ {γ, γ̄}` and `normTrace β < 23 / 6`, then
`house β > 76 / 33`. -/
theorem case85_lam0_B_house_gt (flip : Bool) (d : ℕ) (j k : Fin 84) (hd : d ∣ 84) (hd0 : 0 < d)
    (hdj : d ≤ Nat.gcd j.val 84)
    (hγ0 : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ 0)
    (hγs : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val))
    (hα0 : (if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val ≠ 0)
    (hαs : (if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val ≠
      star ((if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val))
    (hαγ : (if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val ≠
      zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
    (hαγs : (if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
        else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val ≠
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val))
    (hM : normTrace (((if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
          else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val) * zeta 5 +
      star ((if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
          else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val) * zeta 5 ^ 4 +
      (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 2 +
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 3) < 23 / 6) :
    (76 / 33 : ℝ) < house (((if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
          else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val) * zeta 5 +
      star ((if flip then star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)
          else zeta 84 ^ (d % 84) + zeta 84 ^ j.val) + zeta 84 ^ k.val) * zeta 5 ^ 4 +
      (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 2 +
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) * zeta 5 ^ 3) := by
  set i := d % 84
  set ni := neg84 i
  set nj := neg84 j.val
  set g0 := if flip then ni else i
  set g1 := if flip then nj else j.val
  set o0 := if flip then i else ni
  set o1 := if flip then j.val else nj
  set ng0 := neg84 g0
  set ng1 := neg84 g1
  set nk := neg84 k.val
  have hg_eq : (if flip then star (zeta 84 ^ i + zeta 84 ^ j.val)
      else zeta 84 ^ i + zeta 84 ^ j.val) = zeta 84 ^ g0 + zeta 84 ^ g1 := by
    cases flip
    · rfl
    · dsimp only [g0, g1, ni, nj]; simp only [↓reduceIte]
      rw [star_add, star_zeta84_pow, star_zeta84_pow]
  rw [hg_eq] at hα0 hαs hαγ hαγs hM ⊢
  set γ := zeta 84 ^ i + zeta 84 ^ j.val
  set α := zeta 84 ^ g0 + zeta 84 ^ g1 + zeta 84 ^ k.val
  have hji42 : (j.val + 84 - i) % 84 ≠ 42 := by
    intro h42; apply hγ0; dsimp only [γ]
    have hmod : j.val = (i + 42) % 84 := by
      have hi_lt : i < 84 := Nat.mod_lt _ (by norm_num); omega
    rw [hmod, ← zeta_pow_mod 84 (i + 42), pow_add, zeta84_pow_42]; ring
  have hα_eq : α = evalTerms84 [(1, g0), (1, g1), (1, k.val)] := by
    simp only [α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul, add_zero]; ring
  have hγ_eq : γ = evalTerms84 [(1, i), (1, j.val)] := by
    simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαs_eq : α - star α =
      evalTerms84 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)] := by
    simp only [α, ng0, ng1, nk, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  have hγs_eq : γ - star γ = evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)] := by
    simp only [γ, ni, nj, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    ring
  obtain ⟨hdiff_sum, hother_ne⟩ := finalReductionCheckB_lam0B_diff_and_ne flip i j k hαγ hαγs
  have hcas := cassels_85_lam_zero (hα_eq ▸ evalTerms84_isIntegral _)
    (hα_eq ▸ evalTerms84_mem _) (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
  have hg1_lt : g1 < 84 := by cases flip <;> simp [g1, nj, j.isLt, neg84_lt]
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, g0), (1, g1), (1, k.val)] (by simp)
  have hmg := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84
    [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)] (by simp)
  have hmgg := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)]
    (by simp)
  have hmother := twenty_four_mul_normTrace_evalTerms84
    [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] (by simp)
  rw [← hα_eq, ← m24ThreeNat_eq g0 g1 k.val hg1_lt k.isLt] at hma
  rw [← hγ_eq, ← m24TwoNat_eq i j.val j.isLt] at hmg
  rw [← hαs_eq] at hmaa
  rw [← hγs_eq, ← m24Diff22Nat_eq i j.val ni nj j.isLt (neg84_lt _) (neg84_lt _)] at hmgg
  have hge1_gg := finalReductionCheckB_ge24_of_m24Diff22 hγs_eq (sub_ne_zero.mpr hγs) hmgg
  have hge1_α : 24 ≤ m24ThreeNat g0 g1 k.val := by
    have : (24 : ℝ) ≤ (m24ThreeNat g0 g1 k.val : ℕ) := by
      rw [← Int.cast_natCast, ← hma]
      linarith [one_le_normTrace_of_ne_zero (hα_eq ▸ evalTerms84_isIntegral _) hα0]
    exact_mod_cast this
  have hge1_aa := finalReductionCheckB_ge24_of_m24 hαs_eq (sub_ne_zero.mpr hαs) hmaa
  have hge1_other : 24 ≤ m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] :=
    finalReductionCheckB_ge24_of_m24 rfl hother_ne hmother
  have htot_lt : 2 * (m24ThreeNat g0 g1 k.val : ℤ) +
      ((2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj : ℕ) : ℤ) +
      2 * m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] +
      m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)] < 368 := by
    have hreal : ((2 * (m24ThreeNat g0 g1 k.val : ℤ) +
        ((2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj : ℕ) : ℤ) +
        2 * m24 [(1, g0), (1, g1), (1, k.val), (-1, o0), (-1, o1)] +
        m24 [(1, g0), (1, g1), (1, k.val), (-1, ng0), (-1, ng1), (-1, nk)] : ℤ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmg hmgg; linarith
    exact_mod_cast hreal
  have hpre_lt : 2 * m24ThreeNat g0 g1 k.val +
      (2 * m24TwoNat i j.val + 48 + m24Diff22Nat i j.val ni nj) < 296 := by omega
  have hk_ok := finalReductionCheckB_lam0B_hasLargeConj flip d j k hd hd0 hdj hji42
    hge1_gg hge1_α hge1_aa hge1_other htot_lt hpre_lt
  have hho := house_gt_of_hasLargeConj420 _ (by simp) hk_ok
  convert hho using 2
  simp only [α, γ, i, ni, nj, g0, g1, evalTerms420_cons, evalTerms420_nil,
    Int.cast_one, one_mul, add_zero, star_add, star_zeta84_pow, add_mul, zeta84_mul_zeta5_eq,
    zeta84_mul_zeta5_one]
  ring

end Papers.arxiv_1004_0665
