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
# Finite enumerations for the final reduction: `X ≤ 3`, and `X = 4` with `λ ≠ 0`

Section 8 of the paper (the prime `p = 5`) repeatedly says "enumerating all possibilities, the
smallest largest conjugate is ...". This file carries out those enumerations over `ℚ(ζ₈₄)` for
Sections 8.2, 8.3.2, 8.3.4, 8.4 and 8.5. Each public theorem states that every `β` in an explicit
finite family has `house β > 76 / 33`.

Throughout, `ζ_N` is `zeta N`, and `β` is built from `α, γ ∈ ℤ[ζ₈₄]` and powers of `ζ₅`.

## Main results

* `case82_house_gt`: Section 8.2. For `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)`,
  `house (α ζ₅ + ᾱ ζ₅⁻¹) > 76 / 33`.
* `case832_house_gt`: Section 8.3.2. For `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)` and `γ = ζ₈₄^l + ζ₈₄^(-l)`,
  `β = γ + α ζ₅ + ᾱ ζ₅⁻¹` has `house β > 76 / 33`.
* `case834_house_gt`: Section 8.3.4. The same with `α = ζ₈₄^i + ζ₈₄^j`.
* `case84_one_house_gt`, `case84_two_house_gt`: Section 8.4. For `α = ζ₈₄^r` and for
  `α = ζ₈₄^r (1 + ζ₇)`, `β = α + (α - ᾱ)(ζ₅ + ζ₅²)` has `house β > 76 / 33`.
* `bigcomp1_house_gt`: the enumeration proving Lemma 8.5.1, with `α` and `γ` both sums of two
  84th roots of unity and `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³`, where `λ = α - ᾱ` and `θ = γ̄ + λ`.
* `case85_5b_house_gt`: the enumeration at the end of case 5 of Section 8.5 (reused in case 7),
  with `γ = ζ₈₄^i` and `α = γ + ζ₈₄^j + ζ₈₄^k`.

## Implementation notes

Each enumeration is a `Bool`-valued function evaluated by `decide`. A candidate is discarded
without computing a conjugate when a hypothesis of the theorem fails for it: a coefficient that
must be nonzero vanishes, or the exact value of `4 * normTrace β` given by Cassels' identity
(`cassels_83_normTrace`, `cassels_85_lam_ne_zero`) is at least `4 * 23 / 6`. The normalized traces
are computed exactly as integers `24 * normTrace` by `m24` and its variants. For the remaining
candidates `hasLargeConj420` exhibits a Galois conjugate of absolute value greater than `76 / 33`.
The hypotheses `normTrace β < 23 / 6` and the nonvanishing conditions in the theorems below are
exactly what is needed to rule out the discarded candidates; they hold in the paper's setting
because Lemma 5.1.1 reduces to `normTrace β < 23 / 6` and the coefficients of `β` are distinct.
The paper's degenerate value `√5` occurs only for candidates excluded by these hypotheses.

The large ranges are split into several `decide` calls to keep each one within the kernel's
resource limits.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Section 8.2: `X = 2`, with `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)` -/

/-- The check for `case82_house_gt` at `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)`: the sum
`α ζ₅ + ᾱ ζ₅⁴`, written in 420th roots of unity, has a large conjugate. -/
private def check82Pair (r i j : ℕ) : Bool :=
  let a0 := r % 84
  let a1 := (r + 12 * i) % 84
  let a2 := (r + 12 * j) % 84
  hasLargeConj420
    [(1, (5 * a0 + 84) % 420), (1, (5 * a1 + 84) % 420), (1, (5 * a2 + 84) % 420),
     (1, (5 * neg84 a0 + 336) % 420), (1, (5 * neg84 a1 + 336) % 420),
     (1, (5 * neg84 a2 + 336) % 420)]

private lemma check82_all :
    allRangeTree 84 (fun r =>
      allRangeTree 7 (fun i =>
        allRangeTree 7 (fun j =>
          if 0 < i && i < j then check82Pair r i j else true) 0 3) 0 3) 0 7 = true := by
  decide

/-- **Section 8.2, enumeration.** For `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)` with `i, j` distinct and
nonzero modulo `7`, `house (α ζ₅ + ᾱ ζ₅⁴) > 76 / 33`. The paper enumerates the root of unity
multiples of `(1 + √-7) / 2 = -(ζ₇³ + ζ₇⁵ + ζ₇⁶)`, which are among these `α`. -/
theorem case82_house_gt (r : Fin 84) (i j : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    let α := zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)
    (76 / 33 : ℝ) < house (α * zeta 5 + star α * zeta 5 ^ 4) := by
  wlog hlt : i.val < j.val generalizing i j
  · have hji : j.val < i.val := by omega
    have h := this j i hj hi hij.symm hji
    have heq : zeta 84 ^ r.val * (1 + zeta 7 ^ j.val + zeta 7 ^ i.val) =
        zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) := by ring
    simpa only [heq] using h
  have h1 := allRangeTree_sound check82_all (Nat.zero_le r.val) (by omega) r.isLt
  have h2 := allRangeTree_sound h1 (Nat.zero_le i.val) (by omega) i.isLt
  have h3 := allRangeTree_sound h2 (Nat.zero_le j.val) (by omega) j.isLt
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  simp only [hi0, hlt, decide_true, Bool.and_self, ↓reduceIte, check82Pair] at h3
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h3
  convert hho using 2
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, one_mul, add_zero, mul_add,
    mul_one, add_mul, zeta7_eq_zeta84, zeta_mul_zeta_pow]
  have hz1 : zeta 84 ^ r.val = zeta 84 ^ (r.val % 84) := zeta_pow_mod 84 r.val
  have hz2 : (r.val + 12 * i.val % 84) % 84 = (r.val + 12 * i.val) % 84 := by omega
  have hz3 : (r.val + 12 * j.val % 84) % 84 = (r.val + 12 * j.val) % 84 := by omega
  rw [hz2, hz3, hz1, star_add, star_add, star_zeta84_pow, star_zeta84_pow, star_zeta84_pow]
  simp only [add_mul, zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  ring

/-! ### Sections 8.3.2 and 8.3.4: `X = 3`, `λ = 0`, with `γ = ζ₈₄^l + ζ₈₄^(-l)` -/

/-- The check for `case832_house_gt` at `γ = ζ₈₄^l + ζ₈₄^(-l)`, `α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)`.
It passes if `γ = 0`, if `α = γ`, if
`4 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + normTrace (α - ᾱ) ≥ 4 * 23 / 6`,
or if `γ + α ζ₅ + ᾱ ζ₅⁴` has a large conjugate. -/
private def check832One (l r i j : ℕ) : Bool :=
  let lm := l % 84
  if lm == 21 then true
  else
    let a0 := r % 84
    let a1 := (r + 12 * i) % 84
    let a2 := (r + 12 * j) % 84
    let nlm := neg84 lm
    let na0 := neg84 a0
    let na1 := neg84 a1
    let na2 := neg84 a2
    let ma := m24 [(1, a0), (1, a1), (1, a2)]
    let mg := m24Two lm nlm
    let mag := m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)]
    if intEqZero mag then true
    else
      let maa := m24 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)]
      if intGe (4 * ma + 2 * mg + 2 * mag + maa) 368 then true
      else
        hasLargeConj420
          [(1, 5 * lm % 420), (1, 5 * nlm % 420),
           (1, (5 * a0 + 84) % 420), (1, (5 * a1 + 84) % 420), (1, (5 * a2 + 84) % 420),
           (1, (5 * na0 + 336) % 420), (1, (5 * na1 + 336) % 420), (1, (5 * na2 + 336) % 420)]

private def check832Div (l : ℕ) : Bool :=
  allRangeTree 84 (fun r =>
    allRangeTree 7 (fun i =>
      allRangeTree 7 (fun j =>
        if 0 < i && i < j then check832One l r i j else true) 0 3) 0 3) 0 7

private lemma check832_g1 : ([1, 2, 3] : List ℕ).all check832Div = true := by decide

private lemma check832_g2 : ([4, 6, 7] : List ℕ).all check832Div = true := by decide

private lemma check832_g3 : ([12, 14, 21] : List ℕ).all check832Div = true := by decide

private lemma check832_g4 : ([28, 42, 84] : List ℕ).all check832Div = true := by decide

private lemma check832_div_ok {l : ℕ} (hl : l ∣ 84) (hl0 : 0 < l) : check832Div l = true := by
  have hm := divs84_mem hl hl0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp check832_g1 1 (by simp)
  · exact List.all_eq_true.mp check832_g1 2 (by simp)
  · exact List.all_eq_true.mp check832_g1 3 (by simp)
  · exact List.all_eq_true.mp check832_g2 4 (by simp)
  · exact List.all_eq_true.mp check832_g2 6 (by simp)
  · exact List.all_eq_true.mp check832_g2 7 (by simp)
  · exact List.all_eq_true.mp check832_g3 12 (by simp)
  · exact List.all_eq_true.mp check832_g3 14 (by simp)
  · exact List.all_eq_true.mp check832_g3 21 (by simp)
  · exact List.all_eq_true.mp check832_g4 28 (by simp)
  · exact List.all_eq_true.mp check832_g4 42 (by simp)
  · exact List.all_eq_true.mp check832_g4 84 (by simp)

/-- **Section 8.3.2, enumeration.** Let `γ = ζ₈₄^l + ζ₈₄^(-l)` with `l ∣ 84`, let
`α = ζ₈₄^r (1 + ζ₇^i + ζ₇^j)` with `i, j` distinct and nonzero modulo `7`, and let
`β = γ + α ζ₅ + ᾱ ζ₅⁴`. If `γ ≠ 0`, `α ≠ γ` and `normTrace β < 23 / 6`, then
`house β > 76 / 33`. -/
theorem case832_house_gt (l : ℕ) (r : Fin 84) (i j : Fin 7) (hl : l ∣ 84) (hl0 : 0 < l)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hγ0 : zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)) ≠ 0)
    (hne : zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) ≠
      zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)))
    (hM : normTrace ((zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84))) +
      (zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)) * zeta 5 +
      star (zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)) * zeta 5 ^ 4) < 23 / 6) :
    (76 / 33 : ℝ) < house ((zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84))) +
      (zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)) * zeta 5 +
      star (zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)) * zeta 5 ^ 4) := by
  rw [star_zeta84_pow] at hγ0 hne hM ⊢
  wlog hlt : i.val < j.val generalizing i j
  · have hji : j.val < i.val := by omega
    have heq : zeta 84 ^ r.val * (1 + zeta 7 ^ j.val + zeta 7 ^ i.val) =
        zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val) := by ring
    have h := this j i hj hi hij.symm (heq.symm ▸ hne) (heq.symm ▸ hM) hji
    simpa only [heq] using h
  have h1 := check832_div_ok hl hl0
  have h2 := allRangeTree_sound h1 (Nat.zero_le r.val) (by omega) r.isLt
  have h3 := allRangeTree_sound h2 (Nat.zero_le i.val) (by omega) i.isLt
  have h4 := allRangeTree_sound h3 (Nat.zero_le j.val) (by omega) j.isLt
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  simp only [hi0, hlt, decide_true, Bool.and_self, ↓reduceIte, check832One] at h4
  set lm := l % 84
  set nlm := neg84 lm
  set a0 := r.val % 84
  set a1 := (r.val + 12 * i.val) % 84
  set a2 := (r.val + 12 * j.val) % 84
  set na0 := neg84 a0
  set na1 := neg84 a1
  set na2 := neg84 a2
  set α := zeta 84 ^ r.val * (1 + zeta 7 ^ i.val + zeta 7 ^ j.val)
  set γ := zeta 84 ^ lm + zeta 84 ^ nlm
  have hlm21 : lm ≠ 21 := by
    intro h21
    apply hγ0; dsimp only [γ]
    have hn21 : neg84 21 = 63 := by decide
    rw [show lm = 21 from h21, show nlm = 63 from by simp [nlm, h21, hn21]]
    calc zeta 84 ^ 21 + zeta 84 ^ 63 = zeta 84 ^ 21 * (1 + zeta 84 ^ 42) := by ring
      _ = 0 := by rw [zeta84_pow_42]; ring
  have hα_eq : α = evalTerms84 [(1, a0), (1, a1), (1, a2)] := by
    simp only [α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul, add_zero, mul_add,
      mul_one, zeta7_eq_zeta84, zeta_mul_zeta_pow]
    have h0 : zeta 84 ^ r.val = zeta 84 ^ a0 := zeta_pow_mod 84 r.val
    have h1' : (r.val + 12 * i.val % 84) % 84 = a1 := by simp only [a1]; omega
    have h2' : (r.val + 12 * j.val % 84) % 84 = a2 := by simp only [a2]; omega
    rw [h0, h1', h2']; ring
  have hγ_eq : γ = evalTerms84 [(1, lm), (1, nlm)] := by
    simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαg_eq : α - γ = evalTerms84 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] := by
    rw [hα_eq, hγ_eq]
    simp only [evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      add_zero]
    ring
  have hαs_eq : α - star α =
      evalTerms84 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)] := by
    rw [hα_eq]
    simp only [evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      add_zero, star_add, star_zeta84_pow]
    dsimp only [na0, na1, na2]
    ring
  have hmag_ne : m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] ≠ 0 := by
    intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    rw [← hαg_eq] at h; exact hne (sub_eq_zero.mp h)
  have hγr : star γ = γ := by
    simp only [γ, star_add, star_zeta84_pow]
    have h1' : neg84 lm = nlm := rfl
    have h2' : neg84 nlm = lm := by
      simp only [nlm, neg84]
      have : lm < 84 := Nat.mod_lt _ (by norm_num); omega
    rw [h1', h2', add_comm]
  have hcas := cassels_83_normTrace (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
    hγr (hα_eq ▸ evalTerms84_isIntegral _) (hα_eq ▸ evalTerms84_mem _)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, a0), (1, a1), (1, a2)] (by simp)
  have hmg := twenty_four_mul_normTrace_evalTerms84 [(1, lm), (1, nlm)] (by simp)
  have hmag := twenty_four_mul_normTrace_evalTerms84
    [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84
    [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)] (by simp)
  rw [← hα_eq] at hma; rw [← hγ_eq] at hmg; rw [← hαg_eq] at hmag; rw [← hαs_eq] at hmaa
  have hm96_lt : 4 * m24 [(1, a0), (1, a1), (1, a2)] + 2 * m24Two lm nlm +
      2 * m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] +
      m24 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)] < 368 := by
    rw [m24Two_eq_m24]
    have hreal : ((4 * m24 [(1, a0), (1, a1), (1, a2)] + 2 * m24 [(1, lm), (1, nlm)] +
        2 * m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] +
        m24 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)] : ℤ) : ℝ) < 368 := by
      push_cast; linarith
    exact_mod_cast hreal
  have hb0 : (lm == 21) = false := beq_false_of_ne hlm21
  have hb1 : intEqZero (m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)]) = false :=
    (intEqZero_eq_false _).mpr hmag_ne
  have hb2 : intGe (4 * m24 [(1, a0), (1, a1), (1, a2)] + 2 * m24Two lm nlm +
      2 * m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] +
      m24 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)]) 368 = false :=
    (intGe_eq_false _ _).mpr hm96_lt
  -- Zeta-reduce let-bindings in `check832One` to expose the `if` guards
  change (if (lm == 21) = true then true else
    if intEqZero (m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)]) = true then true else
    if intGe (4 * m24 [(1, a0), (1, a1), (1, a2)] + 2 * m24Two lm nlm +
      2 * m24 [(1, a0), (1, a1), (1, a2), (-1, lm), (-1, nlm)] +
      m24 [(1, a0), (1, a1), (1, a2), (-1, na0), (-1, na1), (-1, na2)]) 368 = true then true
    else _) = true at h4
  simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h4
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h4
  convert hho using 2
  rw [hγ_eq, hα_eq]
  simp only [evalTerms84_cons, evalTerms84_nil, evalTerms420_cons, evalTerms420_nil,
    Int.cast_one, one_mul, add_zero, add_mul, star_add, star_zeta84_pow,
    zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  dsimp only [na0, na1, na2]
  ring

/-- The check for `case834_house_gt` at `γ = ζ₈₄^lm + ζ₈₄^nlm` (with `mg = 24 * normTrace γ`) and
`α = ζ₈₄^i + ζ₈₄^j`. It passes if `α = 0`, if `α = γ`, if the value of `4 * normTrace β` is at
least `4 * 23 / 6`, or if `γ + α ζ₅ + ᾱ ζ₅⁴` has a large conjugate. -/
private def check834One (lm nlm mg i j : ℕ) : Bool :=
  match Nat.beq (j - i) 42 with
  | true => true
  | false =>
    let ma := m24TwoNat i j
    let mag := m24Diff22Nat i j lm nlm
    match Nat.beq mag 0 || Nat.ble 368 (4 * ma + 2 * mg + 2 * mag) with
    | true => true
    | false =>
      let ni := neg84 i
      let nj := neg84 j
      let maa := m24Diff22Nat i j ni nj
      match Nat.ble 368 (4 * ma + 2 * mg + 2 * mag + maa) with
      | true => true
      | false =>
        hasLargeConj420
          [(1, 5 * lm % 420), (1, 5 * nlm % 420),
           (1, (5 * i + 84) % 420), (1, (5 * j + 84) % 420),
           (1, (5 * ni + 336) % 420), (1, (5 * nj + 336) % 420)]

private def check834Div (l : ℕ) : Bool :=
  let lm := l % 84
  match Nat.beq lm 21 with
  | true => true
  | false =>
    let nlm := neg84 lm
    let mg := m24TwoNat lm nlm
    allRangeTree 84 (fun i =>
      allRangeTree 84 (fun j => check834One lm nlm mg i j) i 7) 0 7

private lemma check834_d1 : check834Div 1 = true := by decide

private lemma check834_d2 : check834Div 2 = true := by decide

private lemma check834_d3 : check834Div 3 = true := by decide

private lemma check834_d4 : check834Div 4 = true := by decide

private lemma check834_d6 : check834Div 6 = true := by decide

private lemma check834_d7 : check834Div 7 = true := by decide

private lemma check834_d12 : check834Div 12 = true := by decide

private lemma check834_d14 : check834Div 14 = true := by decide

private lemma check834_d21 : check834Div 21 = true := by decide

private lemma check834_d28 : check834Div 28 = true := by decide

private lemma check834_d42 : check834Div 42 = true := by decide

private lemma check834_d84 : check834Div 84 = true := by decide

private lemma check834_div_ok {l : ℕ} (hl : l ∣ 84) (hl0 : 0 < l) : check834Div l = true := by
  have hm := divs84_mem hl hl0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check834_d1
  · exact check834_d2
  · exact check834_d3
  · exact check834_d4
  · exact check834_d6
  · exact check834_d7
  · exact check834_d12
  · exact check834_d14
  · exact check834_d21
  · exact check834_d28
  · exact check834_d42
  · exact check834_d84

/-- **Section 8.3.4, enumeration.** Let `γ = ζ₈₄^l + ζ₈₄^(-l)` with `l ∣ 84`, let
`α = ζ₈₄^i + ζ₈₄^j` with `i ≤ j`, and let `β = γ + α ζ₅ + ᾱ ζ₅⁴`. If `γ ≠ 0`, `α ≠ 0`, `α ≠ γ`
and `normTrace β < 23 / 6`, then `house β > 76 / 33`. -/
theorem case834_house_gt (l : ℕ) (i j : Fin 84) (hl : l ∣ 84) (hl0 : 0 < l) (hij : i.val ≤ j.val)
    (hγ0 : zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)) ≠ 0)
    (hα0 : zeta 84 ^ i.val + zeta 84 ^ j.val ≠ 0)
    (hne : zeta 84 ^ i.val + zeta 84 ^ j.val ≠
      zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84)))
    (hM : normTrace ((zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84))) +
      (zeta 84 ^ i.val + zeta 84 ^ j.val) * zeta 5 +
      star (zeta 84 ^ i.val + zeta 84 ^ j.val) * zeta 5 ^ 4) < 23 / 6) :
    (76 / 33 : ℝ) < house ((zeta 84 ^ (l % 84) + star (zeta 84 ^ (l % 84))) +
      (zeta 84 ^ i.val + zeta 84 ^ j.val) * zeta 5 +
      star (zeta 84 ^ i.val + zeta 84 ^ j.val) * zeta 5 ^ 4) := by
  rw [star_zeta84_pow] at hγ0 hne hM ⊢
  have h1 := check834_div_ok hl hl0
  set lm := l % 84
  set nlm := neg84 lm
  set ni := neg84 i.val
  set nj := neg84 j.val
  have hlm_lt : lm < 84 := Nat.mod_lt _ (by norm_num)
  have hlm21 : lm ≠ 21 := by
    intro h21
    apply hγ0
    have hn21 : neg84 21 = 63 := by decide
    -- Fold `l % 84` as `lm`
    change zeta 84 ^ lm + zeta 84 ^ neg84 lm = 0
    rw [h21, hn21]
    calc zeta 84 ^ 21 + zeta 84 ^ 63 = zeta 84 ^ 21 * (1 + zeta 84 ^ 42) := by ring
      _ = 0 := by rw [zeta84_pow_42]; ring
  have hji42 : j.val - i.val ≠ 42 := by
    intro h42
    apply hα0
    have hj_eq : j.val = i.val + 42 := by omega
    rw [hj_eq, pow_add, zeta84_pow_42]; ring
  set α := zeta 84 ^ i.val + zeta 84 ^ j.val
  set γ := zeta 84 ^ lm + zeta 84 ^ nlm
  have hα_eq : α = evalTerms84 [(1, i.val), (1, j.val)] := by
    simp [α, evalTerms84_cons, evalTerms84_nil]
  have hγ_eq : γ = evalTerms84 [(1, lm), (1, nlm)] := by
    simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαg_eq : α - γ = evalTerms84 [(1, i.val), (1, j.val), (-1, lm), (-1, nlm)] := by
    simp only [α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero]
    ring
  have hαs_eq : α - star α = evalTerms84 [(1, i.val), (1, j.val), (-1, ni), (-1, nj)] := by
    simp only [α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj]
    ring
  have hγr : star γ = γ := by
    simp only [γ, star_add, star_zeta84_pow]
    have h1' : neg84 lm = nlm := rfl
    have h2' : neg84 nlm = lm := by simp only [nlm, neg84]; omega
    rw [h1', h2', add_comm]
  have hcas := cassels_83_normTrace (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
    hγr (hα_eq ▸ evalTerms84_isIntegral _) (hα_eq ▸ evalTerms84_mem _)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, i.val), (1, j.val)] (by simp)
  have hmg := twenty_four_mul_normTrace_evalTerms84 [(1, lm), (1, nlm)] (by simp)
  have hmag := twenty_four_mul_normTrace_evalTerms84
    [(1, i.val), (1, j.val), (-1, lm), (-1, nlm)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84
    [(1, i.val), (1, j.val), (-1, ni), (-1, nj)] (by simp)
  rw [← hα_eq, ← m24TwoNat_eq i.val j.val j.isLt] at hma
  rw [← hγ_eq, ← m24TwoNat_eq lm nlm (neg84_lt _)] at hmg
  rw [← hαg_eq, ← m24Diff22Nat_eq i.val j.val lm nlm j.isLt hlm_lt (neg84_lt _)] at hmag
  rw [← hαs_eq, ← m24Diff22Nat_eq i.val j.val ni nj j.isLt (neg84_lt _) (neg84_lt _)] at hmaa
  have hmag_ne : m24Diff22Nat i.val j.val lm nlm ≠ 0 := by
    intro h0
    have : normTrace (α - γ) = 0 := by
      simp only [h0, Nat.cast_zero, Int.cast_zero] at hmag; linarith
    exact hne (sub_eq_zero.mp ((normTrace_eq_zero_iff (hαg_eq ▸ evalTerms84_isIntegral _)).mp this))
  have hm96_lt : 4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
      2 * m24Diff22Nat i.val j.val lm nlm + m24Diff22Nat i.val j.val ni nj < 368 := by
    have hreal : ((4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
        2 * m24Diff22Nat i.val j.val lm nlm + m24Diff22Nat i.val j.val ni nj : ℕ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmg hmag hmaa; linarith
    exact_mod_cast hreal
  simp only [check834Div] at h1
  have hlm_b : Nat.beq lm 21 = false := natBeq_false hlm21
  simp only [lm, hlm_b] at h1
  have h2 := allRangeTree_sound h1 (Nat.zero_le i.val) (by omega) i.isLt
  have h3 := allRangeTree_sound h2 hij (by omega) j.isLt
  dsimp only [check834One] at h3
  have hb0 : Nat.beq (j.val - i.val) 42 = false := natBeq_false hji42
  have hb1 : Nat.beq (m24Diff22Nat i.val j.val lm nlm) 0 = false := natBeq_false hmag_ne
  have hb2 : Nat.ble 368 (4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
      2 * m24Diff22Nat i.val j.val lm nlm) = false := natBle_false (by omega)
  have hb3 : Nat.ble 368 (4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
      2 * m24Diff22Nat i.val j.val lm nlm + m24Diff22Nat i.val j.val ni nj) = false :=
    natBle_false hm96_lt
  -- Zeta-reduce let-bindings in `check834One` to expose the match branches
  change (match Nat.beq (j.val - i.val) 42 with
    | true => true
    | false =>
      match Nat.beq (m24Diff22Nat i.val j.val lm nlm) 0 ||
        Nat.ble 368 (4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
          2 * m24Diff22Nat i.val j.val lm nlm) with
      | true => true
      | false =>
        match Nat.ble 368 (4 * m24TwoNat i.val j.val + 2 * m24TwoNat lm nlm +
          2 * m24Diff22Nat i.val j.val lm nlm + m24Diff22Nat i.val j.val ni nj) with
        | true => true
        | false => _) = true at h3
  simp only [hb0, hb1, hb2, hb3, Bool.or_self] at h3
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h3
  convert hho using 2
  dsimp only [α, γ]
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, one_mul, add_zero, add_mul,
    star_add, star_zeta84_pow, zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  ring

/-! ### Section 8.4: `X = 3`, `λ ≠ 0`, with `α = ζ₈₄^r` or `α = ζ₈₄^r (1 + ζ₇)` -/

/-- The check for `case84_one_house_gt` at `α = ζ₈₄^r`: it passes if `α - ᾱ ∈ {0, I, -I}` or if
`α + (α - ᾱ)(ζ₅ + ζ₅²)` has a large conjugate. -/
private def check84One (r : ℕ) : Bool :=
  let nr := neg84 r
  if intEqZero (m24 [(1, r), (-1, nr)]) ||
     intEqZero (m24 [(1, r), (-1, nr), (-1, 21)]) ||
     intEqZero (m24 [(1, r), (-1, nr), (1, 21)]) then true
  else
    hasLargeConj420
      [(1, 5 * r % 420),
       (1, (5 * r + 84) % 420), (-1, (5 * nr + 84) % 420),
       (1, (5 * r + 168) % 420), (-1, (5 * nr + 168) % 420)]

/-- The check for `case84_two_house_gt` at `α = ζ₈₄^r + ζ₈₄^(r + 12)`: it passes if `α = ᾱ` or if
`α + (α - ᾱ)(ζ₅ + ζ₅²)` has a large conjugate. -/
private def check84Two (r : ℕ) : Bool :=
  let r2 := (r + 12) % 84
  let nr := neg84 r
  let nr2 := neg84 r2
  if intEqZero (m24Diff22 r r2 nr nr2) then true
  else
    hasLargeConj420
      [(1, 5 * r % 420), (1, 5 * r2 % 420),
       (1, (5 * r + 84) % 420), (1, (5 * r2 + 84) % 420),
       (-1, (5 * nr + 84) % 420), (-1, (5 * nr2 + 84) % 420),
       (1, (5 * r + 168) % 420), (1, (5 * r2 + 168) % 420),
       (-1, (5 * nr + 168) % 420), (-1, (5 * nr2 + 168) % 420)]

private lemma check84_all :
    allRangeTree 84 check84One 0 7 = true ∧ allRangeTree 84 check84Two 0 7 = true := by
  decide

/-- **Section 8.4, enumeration for `α` a root of unity.** If `α = ζ₈₄^r` is not real and
`α - ᾱ ≠ ±I`, then `house (α + (α - ᾱ)(ζ₅ + ζ₅²)) > 76 / 33`. -/
theorem case84_one_house_gt (r : Fin 84)
    (hne : zeta 84 ^ r.val ≠ star (zeta 84 ^ r.val))
    (hi1 : zeta 84 ^ r.val - star (zeta 84 ^ r.val) ≠ Complex.I)
    (hi2 : zeta 84 ^ r.val - star (zeta 84 ^ r.val) ≠ -Complex.I) :
    let α := zeta 84 ^ r.val
    (76 / 33 : ℝ) < house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) := by
  have h1 := allRangeTree_sound check84_all.left (Nat.zero_le r.val) (by omega) r.isLt
  simp only [check84One] at h1
  set nr := neg84 r.val
  have hst : star (zeta 84 ^ r.val) = zeta 84 ^ nr := star_zeta84_pow r.val
  have hne0 : m24 [(1, r.val), (-1, nr)] ≠ 0 := by
    intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    simp only [evalTerms84_cons, evalTerms84_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero] at h
    exact hne (by rw [hst]; linear_combination h)
  have hne1 : m24 [(1, r.val), (-1, nr), (-1, 21)] ≠ 0 := by
    intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    simp only [evalTerms84_cons, evalTerms84_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, zeta84_pow_21_eq_I] at h
    exact hi1 (by rw [hst]; linear_combination h)
  have hne2 : m24 [(1, r.val), (-1, nr), (1, 21)] ≠ 0 := by
    intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    simp only [evalTerms84_cons, evalTerms84_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero, zeta84_pow_21_eq_I] at h
    exact hi2 (by rw [hst]; linear_combination h)
  have hc : ((intEqZero (m24 [(1, r.val), (-1, nr)]) ||
      intEqZero (m24 [(1, r.val), (-1, nr), (-1, 21)])) ||
      intEqZero (m24 [(1, r.val), (-1, nr), (1, 21)])) = false := by
    simp [(intEqZero_eq_false _).mpr hne0, (intEqZero_eq_false _).mpr hne1,
      (intEqZero_eq_false _).mpr hne2]
  -- Zeta-reduce let-bindings in `check84One` to expose the `if` condition
  change (if (((intEqZero (m24 [(1, r.val), (-1, nr)]) ||
      intEqZero (m24 [(1, r.val), (-1, nr), (-1, 21)])) ||
      intEqZero (m24 [(1, r.val), (-1, nr), (1, 21)])) = true) then true else _) = true at h1
  rw [hc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h1
  convert hho using 2
  rw [hst]
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    add_zero, mul_add, sub_mul, zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  ring

/-- **Section 8.4, enumeration for `normTrace α = 5 / 3`.** If `α = ζ₈₄^r (1 + ζ₇)` is not real,
then `house (α + (α - ᾱ)(ζ₅ + ζ₅²)) > 76 / 33`. -/
theorem case84_two_house_gt (r : Fin 84)
    (hne : zeta 84 ^ r.val * (1 + zeta 7) ≠ star (zeta 84 ^ r.val * (1 + zeta 7))) :
    let α := zeta 84 ^ r.val * (1 + zeta 7)
    (76 / 33 : ℝ) < house (α + (α - star α) * (zeta 5 + zeta 5 ^ 2)) := by
  have h1 := allRangeTree_sound check84_all.right (Nat.zero_le r.val) (by omega) r.isLt
  simp only [check84Two] at h1
  set r2 := (r.val + 12) % 84
  set nr := neg84 r.val
  set nr2 := neg84 r2
  have hα_eq : zeta 84 ^ r.val * (1 + zeta 7) = zeta 84 ^ r.val + zeta 84 ^ r2 := by
    rw [mul_add, mul_one, ← pow_one (zeta 7), zeta7_eq_zeta84, zeta_mul_zeta_pow]
  have hne0 : m24Diff22 r.val r2 nr nr2 ≠ 0 := by
    rw [m24Diff22_eq_m24]; intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    simp only [evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      add_zero] at h
    apply hne
    rw [hα_eq, star_add, star_zeta84_pow, star_zeta84_pow]
    linear_combination h
  have hc : intEqZero (m24Diff22 r.val r2 nr nr2) = false := (intEqZero_eq_false _).mpr hne0
  -- Zeta-reduce let-bindings in `check84Two` to expose the `if` condition
  change (if intEqZero (m24Diff22 r.val r2 nr nr2) = true then true else _) = true at h1
  rw [hc] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h1
  convert hho using 2
  rw [hα_eq]
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    add_zero, star_add, star_zeta84_pow, mul_add, sub_mul, add_mul,
    zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  dsimp only [nr, nr2]
  ring

/-! ### Section 8.5: `X = 4`, `λ ≠ 0`, the enumeration for Lemma 8.5.1

Here `β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³` with `λ = α - ᾱ` and `θ = γ̄ + λ`, and Cassels' identity
(`cassels_85_lam_ne_zero`) reads
`4 * normTrace β = 2 * normTrace α + 2 * normTrace γ + 2 * normTrace (α - γ) + normTrace λ +
2 * normTrace θ + normTrace (θ - γ)`. -/

/-- The innermost check for `bigcomp1_house_gt` at `α = ζ₈₄^i + ζ₈₄^j`, `γ = ζ₈₄^k + ζ₈₄^l`, with
`base = 24 * (2 * normTrace α + normTrace λ)` and `mg = 24 * normTrace γ` precomputed. It passes
if one of `α - γ`, `θ`, `θ - γ`, `λ - γ` vanishes, if a partial sum of the terms of
`4 * 24 * normTrace β` (each remaining term being at least `24`) already reaches `4 * 24 * 23 / 6`,
or if `β` has a large conjugate. -/
private def checkBigcomp1KL (i j ni nj base mg k l : ℕ) : Bool :=
  let mag := m24Diff22Nat i j k l
  match Nat.beq mag 0 || Nat.ble 296 (base + 2 * mg + 2 * mag) with
  | true => true
  | false =>
    let nk := neg84 k
    let nl := neg84 l
    let mth := m24 [(1, nk), (1, nl), (1, i), (1, j), (-1, ni), (-1, nj)]
    let s2 : ℤ := ((base + 2 * mg + 2 * mag : ℕ) : ℤ) + 2 * mth
    match intEqZero mth || intGe s2 344 with
    | true => true
    | false =>
      let mthg := m24 [(1, nk), (1, nl), (1, i), (1, j), (-1, ni), (-1, nj), (-1, k), (-1, l)]
      match intEqZero mthg || intGe (s2 + mthg) 368 with
      | true => true
      | false =>
        match intEqZero (m24 [(1, i), (1, j), (-1, ni), (-1, nj), (-1, k), (-1, l)]) with
        | true => true
        | false =>
          hasLargeConj420
            [(1, 5 * i % 420), (1, 5 * j % 420),
             (1, (5 * i + 84) % 420), (1, (5 * j + 84) % 420),
             (-1, (5 * ni + 84) % 420), (-1, (5 * nj + 84) % 420),
             (1, (5 * nk + 168) % 420), (1, (5 * nl + 168) % 420),
             (1, (5 * i + 168) % 420), (1, (5 * j + 168) % 420),
             (-1, (5 * ni + 168) % 420), (-1, (5 * nj + 168) % 420),
             (1, (5 * k + 252) % 420), (1, (5 * l + 252) % 420)]

/-- The check for `bigcomp1_house_gt` at `α = ζ₈₄^d + ζ₈₄^j`, over all `γ = ζ₈₄^k + ζ₈₄^(k + diff)`.
It passes outright if `gcd(j, 84) < d`, if `α = 0`, if `λ = 0`, or if the terms of
`4 * 24 * normTrace β` involving only `α` already force `normTrace β ≥ 23 / 6`. -/
private def checkBigcomp1DJ (d j : ℕ) : Bool :=
  let i := d % 84
  match Nat.blt (Nat.gcd j 84) d || Nat.beq ((j + 84 - i) % 84) 42 with
  | true => true
  | false =>
    let ni := neg84 i
    let nj := neg84 j
    let ma := m24TwoNat i j
    let maa := m24Diff22Nat i j ni nj
    let base := 2 * ma + maa
    match Nat.beq maa 0 || Nat.ble 200 base with
    | true => true
    | false =>
      allRangeTree 84 (fun diff =>
        let mg := m24TwoNat 0 diff
        match Nat.beq diff 42 || Nat.ble 248 (base + 2 * mg) with
        | true => true
        | false =>
          allRangeTree (84 - diff) (fun k =>
            checkBigcomp1KL i j ni nj base mg k (k + diff)) 0 7) 0 7

private lemma checkBigcomp1_d1a :
    allRangeTree 21 (fun j => checkBigcomp1DJ 1 j) 0 5 = true := by decide

private lemma checkBigcomp1_d1b :
    allRangeTree 42 (fun j => checkBigcomp1DJ 1 j) 21 5 = true := by decide

private lemma checkBigcomp1_d1c1 :
    allRangeTree 53 (fun j => checkBigcomp1DJ 1 j) 42 4 = true := by decide

private lemma checkBigcomp1_d1c2 :
    allRangeTree 63 (fun j => checkBigcomp1DJ 1 j) 53 4 = true := by decide

private lemma checkBigcomp1_d1d :
    allRangeTree 84 (fun j => checkBigcomp1DJ 1 j) 63 5 = true := by decide

private lemma checkBigcomp1_d2a1 :
    allRangeTree 21 (fun j => checkBigcomp1DJ 2 j) 0 5 = true := by decide

private lemma checkBigcomp1_d2a2 :
    allRangeTree 42 (fun j => checkBigcomp1DJ 2 j) 21 5 = true := by decide

private lemma checkBigcomp1_d2b :
    allRangeTree 84 (fun j => checkBigcomp1DJ 2 j) 42 6 = true := by decide

private lemma checkBigcomp1_d3a1 :
    allRangeTree 21 (fun j => checkBigcomp1DJ 3 j) 0 5 = true := by decide

private lemma checkBigcomp1_d3a2 :
    allRangeTree 42 (fun j => checkBigcomp1DJ 3 j) 21 5 = true := by decide

private lemma checkBigcomp1_d3b1 :
    allRangeTree 63 (fun j => checkBigcomp1DJ 3 j) 42 5 = true := by decide

private lemma checkBigcomp1_d3b2 :
    allRangeTree 84 (fun j => checkBigcomp1DJ 3 j) 63 5 = true := by decide

private lemma checkBigcomp1_d4 :
    allRangeTree 84 (fun j => checkBigcomp1DJ 4 j) 0 7 = true := by decide

private lemma checkBigcomp1_d6 :
    allRangeTree 84 (fun j => checkBigcomp1DJ 6 j) 0 7 = true := by decide

private lemma checkBigcomp1_d7 :
    allRangeTree 84 (fun j => checkBigcomp1DJ 7 j) 0 7 = true := by decide

private lemma checkBigcomp1_rest :
    ([12, 14, 21, 28, 42, 84] : List ℕ).all (fun d =>
      allRangeTree 84 (fun j => checkBigcomp1DJ d j) 0 7) = true := by decide

private lemma checkBigcomp1DJ_all (d : ℕ) (hd : d ∣ 84) (hd0 : 0 < d) (j : Fin 84) :
    checkBigcomp1DJ d j.val = true := by
  have hmem := divs84_mem hd hd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | hd_rest
  · by_cases h1 : j.val < 21
    · exact allRangeTree_sound checkBigcomp1_d1a (Nat.zero_le _) (by omega) h1
    · by_cases h2 : j.val < 42
      · exact allRangeTree_sound checkBigcomp1_d1b (by omega) (by omega) h2
      · by_cases h3 : j.val < 53
        · exact allRangeTree_sound checkBigcomp1_d1c1 (by omega) (by omega) h3
        · by_cases h4 : j.val < 63
          · exact allRangeTree_sound checkBigcomp1_d1c2 (by omega) (by omega) h4
          · exact allRangeTree_sound checkBigcomp1_d1d (by omega) (by omega) j.isLt
  · by_cases h1 : j.val < 21
    · exact allRangeTree_sound checkBigcomp1_d2a1 (Nat.zero_le _) (by omega) h1
    · by_cases h2 : j.val < 42
      · exact allRangeTree_sound checkBigcomp1_d2a2 (by omega) (by omega) h2
      · exact allRangeTree_sound checkBigcomp1_d2b (by omega) (by omega) j.isLt
  · by_cases h1 : j.val < 21
    · exact allRangeTree_sound checkBigcomp1_d3a1 (Nat.zero_le _) (by omega) h1
    · by_cases h2 : j.val < 42
      · exact allRangeTree_sound checkBigcomp1_d3a2 (by omega) (by omega) h2
      · by_cases h3 : j.val < 63
        · exact allRangeTree_sound checkBigcomp1_d3b1 (by omega) (by omega) h3
        · exact allRangeTree_sound checkBigcomp1_d3b2 (by omega) (by omega) j.isLt
  · exact allRangeTree_sound checkBigcomp1_d4 (Nat.zero_le _) (by omega) j.isLt
  · exact allRangeTree_sound checkBigcomp1_d6 (Nat.zero_le _) (by omega) j.isLt
  · exact allRangeTree_sound checkBigcomp1_d7 (Nat.zero_le _) (by omega) j.isLt
  · have hrest : d ∈ ([12, 14, 21, 28, 42, 84] : List ℕ) := by simpa using hd_rest
    exact allRangeTree_sound (List.all_eq_true.mp checkBigcomp1_rest d hrest)
      (Nat.zero_le _) (by omega) j.isLt

private lemma m24TwoNat_shift (k diff : ℕ) (hkl : k + diff < 84) :
    m24TwoNat 0 diff = m24TwoNat k (k + diff) := by
  simp only [m24TwoNat]
  have h1 : (0 + 84 - diff) = (k + 84 - (k + diff)) := by omega
  rw [h1]

/-- Under the hypotheses of `bigcomp1_house_gt`, the integers `24 * normTrace` of the nonzero
terms in Cassels' identity are at least `24`, and their weighted sum is less than
`4 * 24 * 23 / 6 = 368`. -/
private lemma bigcomp1_m24_bounds (i : ℕ) (j k l : Fin 84)
    (hγ0 : zeta 84 ^ k.val + zeta 84 ^ l.val ≠ 0)
    (hlam0 : (zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val) ≠ 0)
    (hθ0 : star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
      ((zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val)) ≠ 0)
    (hαγ : zeta 84 ^ i + zeta 84 ^ j.val ≠ zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hθγ : star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
      ((zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val)) ≠
      zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hlamγ : (zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val) ≠
      zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hM : normTrace ((zeta 84 ^ i + zeta 84 ^ j.val) +
      ((zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val)) * zeta 5 +
      (star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
        ((zeta 84 ^ i + zeta 84 ^ j.val) - star (zeta 84 ^ i + zeta 84 ^ j.val))) * zeta 5 ^ 2 +
      (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 3) < 23 / 6) :
    let ni := neg84 i; let nj := neg84 j.val; let nk := neg84 k.val; let nl := neg84 l.val
    24 ≤ m24TwoNat k.val l.val ∧
    24 ≤ m24Diff22Nat i j.val k.val l.val ∧
    24 ≤ m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] ∧
    24 ≤ m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] ∧
    24 ≤ m24Diff22Nat i j.val ni nj ∧
    m24 [(1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] ≠ 0 ∧
    ((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + 2 * m24Diff22Nat i j.val k.val l.val : ℕ) : ℤ) +
      2 * m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] +
      m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] <
      368 := by
  set ni := neg84 i; set nj := neg84 j.val; set nk := neg84 k.val; set nl := neg84 l.val
  set α := zeta 84 ^ i + zeta 84 ^ j.val; set γ := zeta 84 ^ k.val + zeta 84 ^ l.val
  set lam := α - star α; set θ := star γ + lam
  have hα_eq : α = evalTerms84 [(1, i), (1, j.val)] := by
    simp [α, evalTerms84_cons, evalTerms84_nil]
  have hγ_eq : γ = evalTerms84 [(1, k.val), (1, l.val)] := by
    simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hlam_eq : lam = evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)] := by
    simp only [lam, α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj]; ring
  have hαγ_eq : α - γ = evalTerms84 [(1, i), (1, j.val), (-1, k.val), (-1, l.val)] := by
    simp only [α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero]; ring
  have hθ_eq : θ = evalTerms84 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] := by
    simp only [θ, γ, lam, α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj, nk, nl]; ring
  have hθγ_eq : θ - γ =
      evalTerms84 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj),
        (-1, k.val), (-1, l.val)] := by
    simp only [θ, γ, lam, α, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj, nk, nl]; ring
  have hlamγ_eq : lam - γ =
      evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] := by
    simp only [lam, α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj]; ring
  have hcas := cassels_85_lam_ne_zero (hα_eq ▸ evalTerms84_isIntegral _)
    (hα_eq ▸ evalTerms84_mem _) (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val)] (by simp)
  have hmg := twenty_four_mul_normTrace_evalTerms84 [(1, k.val), (1, l.val)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val), (-1, ni), (-1, nj)]
    (by simp)
  have hmag := twenty_four_mul_normTrace_evalTerms84
    [(1, i), (1, j.val), (-1, k.val), (-1, l.val)] (by simp)
  have hmth := twenty_four_mul_normTrace_evalTerms84
    [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] (by simp)
  have hmthg := twenty_four_mul_normTrace_evalTerms84
    [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] (by simp)
  rw [← hα_eq, ← m24TwoNat_eq i j.val j.isLt] at hma
  rw [← hγ_eq, ← m24TwoNat_eq k.val l.val l.isLt] at hmg
  rw [← hlam_eq, ← m24Diff22Nat_eq i j.val ni nj j.isLt (neg84_lt _) (neg84_lt _)] at hmaa
  rw [← hαγ_eq, ← m24Diff22Nat_eq i j.val k.val l.val j.isLt k.isLt l.isLt] at hmag
  rw [← hθ_eq] at hmth; rw [← hθγ_eq] at hmthg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (24 : ℝ) ≤ (m24TwoNat k.val l.val : ℕ) by
      rw [← Int.cast_natCast, ← hmg]
      linarith [one_le_normTrace_of_ne_zero (hγ_eq ▸ evalTerms84_isIntegral _) hγ0])
  · exact_mod_cast (show (24 : ℝ) ≤ (m24Diff22Nat i j.val k.val l.val : ℕ) by
      rw [← Int.cast_natCast, ← hmag]
      linarith [one_le_normTrace_of_ne_zero (hαγ_eq ▸ evalTerms84_isIntegral _)
        (sub_ne_zero.mpr hαγ)])
  · exact_mod_cast (show (24 : ℝ) ≤
        (m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] : ℤ) by
      rw [← hmth]; linarith [one_le_normTrace_of_ne_zero (hθ_eq ▸ evalTerms84_isIntegral _) hθ0])
  · exact_mod_cast (show (24 : ℝ) ≤ (m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni),
        (-1, nj), (-1, k.val), (-1, l.val)] : ℤ) by
      rw [← hmthg]
      linarith [one_le_normTrace_of_ne_zero (hθγ_eq ▸ evalTerms84_isIntegral _)
        (sub_ne_zero.mpr hθγ)])
  · exact_mod_cast (show (24 : ℝ) ≤ (m24Diff22Nat i j.val ni nj : ℕ) by
      rw [← Int.cast_natCast, ← hmaa]
      linarith [one_le_normTrace_of_ne_zero (hlam_eq ▸ evalTerms84_isIntegral _) hlam0])
  · intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    rw [← hlamγ_eq] at h; exact hlamγ (sub_eq_zero.mp h)
  · have hreal : ((((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
        2 * m24TwoNat k.val l.val + 2 * m24Diff22Nat i j.val k.val l.val : ℕ) : ℤ) +
        2 * m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] +
        m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)] :
        ℤ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmg hmaa hmag; linarith
    exact_mod_cast hreal

/-- **Lemma 8.5.1, enumeration.** Let `α = ζ₈₄^d + ζ₈₄^j` with `d ∣ 84` and `d ≤ gcd(j, 84)`,
let `γ = ζ₈₄^k + ζ₈₄^l` with `k ≤ l`, and put `λ = α - ᾱ`, `θ = γ̄ + λ` and
`β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³`. If `α, γ, λ, θ` are nonzero, `γ ∉ {α, θ, λ}` and
`normTrace β < 23 / 6`, then `house β > 76 / 33`.

The paper normalizes the first exponent of `α` by a list of eight cases; here it is normalized
to a divisor `d` of `84` not exceeding `gcd(j, 84)`, which every pair of exponents can be brought
to by a Galois automorphism of `ℚ(ζ₈₄)` and swapping the two terms. -/
theorem bigcomp1_house_gt (d : ℕ) (j k l : Fin 84) (hd : d ∣ 84) (hd0 : 0 < d)
    (hdj : d ≤ Nat.gcd j.val 84) (hkl : k.val ≤ l.val)
    (hα0 : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ 0)
    (hγ0 : zeta 84 ^ k.val + zeta 84 ^ l.val ≠ 0)
    (hlam0 : (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) ≠ 0)
    (hθ0 : star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)) ≠ 0)
    (hαγ : zeta 84 ^ (d % 84) + zeta 84 ^ j.val ≠ zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hθγ : star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)) ≠
      zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hlamγ : (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val) ≠
      zeta 84 ^ k.val + zeta 84 ^ l.val)
    (hM : normTrace ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)) * zeta 5 +
      (star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
        ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
          star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val))) * zeta 5 ^ 2 +
      (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 3) < 23 / 6) :
    (76 / 33 : ℝ) < house ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val)) * zeta 5 +
      (star (zeta 84 ^ k.val + zeta 84 ^ l.val) +
        ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val) -
          star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val))) * zeta 5 ^ 2 +
      (zeta 84 ^ k.val + zeta 84 ^ l.val) * zeta 5 ^ 3) := by
  have hdj_ok := checkBigcomp1DJ_all d hd hd0 j
  set i := d % 84; set ni := neg84 i; set nj := neg84 j.val
  set nk := neg84 k.val; set nl := neg84 l.val
  obtain ⟨hge1_γ, hge1_αγ, hge1_θ, hge1_θγ, hge1_lam, hlamγ_ne, htot_lt⟩ :=
    bigcomp1_m24_bounds i j k l hγ0 hlam0 hθ0 hαγ hθγ hlamγ hM
  have hni : neg84 i = ni := rfl; have hnj : neg84 j.val = nj := rfl
  have hnk : neg84 k.val = nk := rfl; have hnl : neg84 l.val = nl := rfl
  simp only [hni, hnj, hnk, hnl] at hge1_θ hge1_θγ hge1_lam hlamγ_ne htot_lt
  have hji42 : (j.val + 84 - i) % 84 ≠ 42 := by
    intro h42; apply hα0
    have hmod : j.val = (i + 42) % 84 := by
      have hi_lt : i < 84 := Nat.mod_lt _ (by norm_num); omega
    rw [hmod, ← zeta_pow_mod 84 (i + 42), pow_add, zeta84_pow_42]; ring
  have hlk42 : l.val - k.val ≠ 42 := by
    intro h42; apply hγ0
    have hl_eq : l.val = k.val + 42 := by omega
    rw [hl_eq, pow_add, zeta84_pow_42]; ring
  have h1 : checkBigcomp1KL i j.val ni nj (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj)
      (m24TwoNat k.val l.val) k.val l.val = true := by
    simp only [checkBigcomp1DJ] at hdj_ok
    have hc1 : Nat.blt (Nat.gcd j.val 84) d = false := by
      cases hb : Nat.blt (Nat.gcd j.val 84) d
      · rfl
      · exfalso; have := Nat.blt_eq.mp hb; omega
    have hc2 : Nat.beq ((j.val + 84 - i) % 84) 42 = false := natBeq_false hji42
    have hc3 : Nat.beq (m24Diff22Nat i j.val ni nj) 0 = false := natBeq_false (by omega)
    have hc4 : Nat.ble 200 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj) = false :=
      natBle_false (by omega)
    simp only [i, ni, nj, hc1, hc2, hc3, hc4, Bool.or_self] at hdj_ok
    set diff := l.val - k.val
    have hdiff_lt : diff < 84 := by omega
    have hkd_eq : k.val + diff = l.val := by omega
    have hdiff_ok := allRangeTree_sound hdj_ok (Nat.zero_le diff) (by omega) hdiff_lt
    have hsh : m24TwoNat 0 diff = m24TwoNat k.val l.val := by
      rw [m24TwoNat_shift k.val diff (by omega), hkd_eq]
    have hd1 : Nat.beq diff 42 = false := natBeq_false hlk42
    have hd2 : Nat.ble 248 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
        2 * m24TwoNat 0 diff) = false := by
      rw [hsh]; exact natBle_false (by omega)
    -- Zeta-reduce let-bindings in `checkBigcomp1DJ` inner loop to expose match guard
    change (match Nat.beq diff 42 ||
        Nat.ble 248 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj + 2 * m24TwoNat 0 diff) with
      | true => true
      | false => _) = true at hdiff_ok
    simp only [hd1, hd2, Bool.or_self] at hdiff_ok
    have hk_ok := allRangeTree_sound hdiff_ok (Nat.zero_le k.val) (by omega) (by omega)
    simpa only [hkd_eq, hsh] using hk_ok
  simp only [checkBigcomp1KL] at h1
  have hb2 : Nat.beq (m24Diff22Nat i j.val k.val l.val) 0 = false := natBeq_false (by omega)
  have hb3 : Nat.ble 296 (2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + 2 * m24Diff22Nat i j.val k.val l.val) = false :=
    natBle_false (by omega)
  have hb4 : intEqZero (m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)]) = false :=
    (intEqZero_eq_false _).mpr (by omega)
  have hb5 : intGe (((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + 2 * m24Diff22Nat i j.val k.val l.val : ℕ) : ℤ) +
      2 * m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)]) 344 = false :=
    (intGe_eq_false _ _).mpr (by omega)
  have hb6 : intEqZero (m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj),
      (-1, k.val), (-1, l.val)]) = false := (intEqZero_eq_false _).mpr (by omega)
  have hb7 : intGe (((2 * m24TwoNat i j.val + m24Diff22Nat i j.val ni nj +
      2 * m24TwoNat k.val l.val + 2 * m24Diff22Nat i j.val k.val l.val : ℕ) : ℤ) +
      2 * m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj)] +
      m24 [(1, nk), (1, nl), (1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)])
      368 = false := (intGe_eq_false _ _).mpr htot_lt
  have hb8 : intEqZero (m24 [(1, i), (1, j.val), (-1, ni), (-1, nj), (-1, k.val), (-1, l.val)]) =
      false := (intEqZero_eq_false _).mpr hlamγ_ne
  simp only [nk, nl, hb2, hb3, hb4, hb5, hb6, hb7, hb8, Bool.or_self] at h1
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h1
  convert hho using 2
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    add_zero, star_add, star_zeta84_pow, add_mul, sub_mul,
    zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  dsimp only [ni, nj, nk, nl]
  ring

/-! ### Section 8.5: `X = 4`, `λ ≠ 0`, the enumeration in cases 5 and 7 -/

/-- The check for `case85_5b_house_gt` at `γ = ζ₈₄^i`, `α = γ + ζ₈₄^j + ζ₈₄^k`. It passes if one
of `α - γ`, `α`, `λ`, `θ`, `θ - γ`, `λ - γ` vanishes, if a partial sum of the terms of
`4 * 24 * normTrace β` already reaches `4 * 24 * 23 / 6`, or if `β` has a large conjugate. -/
private def check85Case5bOne (i ni j k : ℕ) : Bool :=
  match Nat.beq (k - j) 42 with
  | true => true
  | false =>
    let ma := m24ThreeNat i j k
    let mag := m24TwoNat j k
    let pre := 2 * ma + 48 + 2 * mag
    match Nat.beq ma 0 || Nat.ble 272 pre with
    | true => true
    | false =>
      let nj := neg84 j
      let nk := neg84 k
      let maa := m24 [(1, i), (1, j), (1, k), (-1, ni), (-1, nj), (-1, nk)]
      match intEqZero maa with
      | true => true
      | false =>
        let mth := m24 [(1, i), (1, j), (1, k), (-1, nj), (-1, nk)]
        match intEqZero mth || intGe ((pre : ℤ) + 2 * mth + maa) 344 with
        | true => true
        | false =>
          let mthg := m24 [(1, j), (1, k), (-1, nj), (-1, nk)]
          match intEqZero mthg || intGe ((pre : ℤ) + 2 * mth + maa + mthg) 368 with
          | true => true
          | false =>
            match intEqZero (m24 [(1, j), (1, k), (-1, ni), (-1, nj), (-1, nk)]) with
            | true => true
            | false =>
              hasLargeConj420
                [(1, 5 * i % 420), (1, 5 * j % 420), (1, 5 * k % 420),
                 (1, (5 * i + 84) % 420), (1, (5 * j + 84) % 420), (1, (5 * k + 84) % 420),
                 (-1, (5 * ni + 84) % 420), (-1, (5 * nj + 84) % 420), (-1, (5 * nk + 84) % 420),
                 (1, (5 * i + 168) % 420), (1, (5 * j + 168) % 420), (1, (5 * k + 168) % 420),
                 (-1, (5 * nj + 168) % 420), (-1, (5 * nk + 168) % 420),
                 (1, (5 * i + 252) % 420)]

private def check85Case5bDiv (d : ℕ) : Bool :=
  let i := d % 84
  let ni := neg84 i
  allRangeTree 84 (fun j =>
    allRangeTree 84 (fun k => check85Case5bOne i ni j k) j 7) 0 7

private lemma check85Case5b_d1 : check85Case5bDiv 1 = true := by decide

private lemma check85Case5b_d2 : check85Case5bDiv 2 = true := by decide

private lemma check85Case5b_d3 : check85Case5bDiv 3 = true := by decide

private lemma check85Case5b_d4 : check85Case5bDiv 4 = true := by decide

private lemma check85Case5b_d6 : check85Case5bDiv 6 = true := by decide

private lemma check85Case5b_d7 : check85Case5bDiv 7 = true := by decide

private lemma check85Case5b_d12 : check85Case5bDiv 12 = true := by decide

private lemma check85Case5b_d14 : check85Case5bDiv 14 = true := by decide

private lemma check85Case5b_d21 : check85Case5bDiv 21 = true := by decide

private lemma check85Case5b_d28 : check85Case5bDiv 28 = true := by decide

private lemma check85Case5b_d42 : check85Case5bDiv 42 = true := by decide

private lemma check85Case5b_d84 : check85Case5bDiv 84 = true := by decide

private lemma check85Case5b_div_ok {d : ℕ} (hd : d ∣ 84) (hd0 : 0 < d) :
    check85Case5bDiv d = true := by
  have hm := divs84_mem hd hd0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check85Case5b_d1
  · exact check85Case5b_d2
  · exact check85Case5b_d3
  · exact check85Case5b_d4
  · exact check85Case5b_d6
  · exact check85Case5b_d7
  · exact check85Case5b_d12
  · exact check85Case5b_d14
  · exact check85Case5b_d21
  · exact check85Case5b_d28
  · exact check85Case5b_d42
  · exact check85Case5b_d84

/-- Under the hypotheses of `case85_5b_house_gt`, the integers `24 * normTrace` of the nonzero
terms in Cassels' identity are at least `24`, and their weighted sum is less than `368`. -/
private lemma case85_5b_m24_bounds (i : ℕ) (j k : Fin 84)
    (hα0 : zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val ≠ 0)
    (hlam0 : (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
      star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) ≠ 0)
    (hθ0 : star (zeta 84 ^ i) +
      ((zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val)) ≠ 0)
    (hθγ : star (zeta 84 ^ i) +
      ((zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val)) ≠ zeta 84 ^ i)
    (hlamγ : (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
      star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) ≠ zeta 84 ^ i)
    (hM : normTrace ((zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) +
      ((zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val)) * zeta 5 +
      (star (zeta 84 ^ i) +
        ((zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val) -
          star (zeta 84 ^ i + zeta 84 ^ j.val + zeta 84 ^ k.val))) * zeta 5 ^ 2 +
      zeta 84 ^ i * zeta 5 ^ 3) < 23 / 6) :
    let ni := neg84 i; let nj := neg84 j.val; let nk := neg84 k.val
    24 ≤ m24ThreeNat i j.val k.val ∧
    24 ≤ m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] ∧
    24 ≤ m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] ∧
    24 ≤ m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] ∧
    m24 [(1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] ≠ 0 ∧
    ((2 * m24ThreeNat i j.val k.val + 48 + 2 * m24TwoNat j.val k.val : ℕ) : ℤ) +
      2 * m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] +
      m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] +
      m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] < 368 := by
  set ni := neg84 i; set nj := neg84 j.val; set nk := neg84 k.val
  set γ := zeta 84 ^ i; set α := γ + zeta 84 ^ j.val + zeta 84 ^ k.val
  set lam := α - star α; set θ := star γ + lam
  have hα_eq : α = evalTerms84 [(1, i), (1, j.val), (1, k.val)] := by
    simp only [α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul, add_zero]; ring
  have hγ_eq : γ = evalTerms84 [(1, i)] := by simp [γ, evalTerms84_cons, evalTerms84_nil]
  have hαγ_eq : α - γ = evalTerms84 [(1, j.val), (1, k.val)] := by
    simp only [α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, one_mul, add_zero]; ring
  have hlam_eq : lam =
      evalTerms84 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] := by
    simp only [lam, α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj, nk]; ring
  have hθ_eq : θ = evalTerms84 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] := by
    simp only [θ, lam, α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [nj, nk]; ring
  have hθγ_eq : θ - γ = evalTerms84 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] := by
    simp only [θ, lam, α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [nj, nk]; ring
  have hlamγ_eq : lam - γ =
      evalTerms84 [(1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] := by
    simp only [lam, α, γ, evalTerms84_cons, evalTerms84_nil, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, add_zero, star_add, star_zeta84_pow]
    dsimp only [ni, nj, nk]; ring
  have hcas := cassels_85_lam_ne_zero (hα_eq ▸ evalTerms84_isIntegral _)
    (hα_eq ▸ evalTerms84_mem _) (hγ_eq ▸ evalTerms84_isIntegral _) (hγ_eq ▸ evalTerms84_mem _)
  have hγ_nt : normTrace γ = 1 := normTrace_rootOfUnity (isRootOfUnity_zeta_pow 84 (by norm_num) i)
  have hma := twenty_four_mul_normTrace_evalTerms84 [(1, i), (1, j.val), (1, k.val)] (by simp)
  have hmag := twenty_four_mul_normTrace_evalTerms84 [(1, j.val), (1, k.val)] (by simp)
  have hmaa := twenty_four_mul_normTrace_evalTerms84
    [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] (by simp)
  have hmth := twenty_four_mul_normTrace_evalTerms84
    [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] (by simp)
  have hmthg := twenty_four_mul_normTrace_evalTerms84
    [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] (by simp)
  rw [← hα_eq, ← m24ThreeNat_eq i j.val k.val j.isLt k.isLt] at hma
  rw [← hαγ_eq, ← m24TwoNat_eq j.val k.val k.isLt] at hmag
  rw [← hlam_eq] at hmaa; rw [← hθ_eq] at hmth; rw [← hθγ_eq] at hmthg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (24 : ℝ) ≤ (m24ThreeNat i j.val k.val : ℕ) by
      rw [← Int.cast_natCast, ← hma]
      linarith [one_le_normTrace_of_ne_zero (hα_eq ▸ evalTerms84_isIntegral _) hα0])
  · exact_mod_cast (show (24 : ℝ) ≤
        (m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] : ℤ) by
      rw [← hmaa]
      linarith [one_le_normTrace_of_ne_zero (hlam_eq ▸ evalTerms84_isIntegral _) hlam0])
  · exact_mod_cast (show (24 : ℝ) ≤
        (m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] : ℤ) by
      rw [← hmth]; linarith [one_le_normTrace_of_ne_zero (hθ_eq ▸ evalTerms84_isIntegral _) hθ0])
  · exact_mod_cast (show (24 : ℝ) ≤ (m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] : ℤ) by
      rw [← hmthg]
      linarith [one_le_normTrace_of_ne_zero (hθγ_eq ▸ evalTerms84_isIntegral _)
        (sub_ne_zero.mpr hθγ)])
  · intro h0
    have h := (evalTerms84_eq_zero_iff _ (by simp)).mpr h0
    rw [← hlamγ_eq] at h; exact hlamγ (sub_eq_zero.mp h)
  · have hreal : ((((2 * m24ThreeNat i j.val k.val + 48 + 2 * m24TwoNat j.val k.val : ℕ) : ℤ) +
        2 * m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] +
        m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] +
        m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)] : ℤ) : ℝ) < 368 := by
      push_cast; simp only [Int.cast_natCast] at hma hmag; linarith
    exact_mod_cast hreal

/-- **Section 8.5, enumeration at the end of case 5 (reused in case 7).** Let `γ = ζ₈₄^d` with
`d ∣ 84`, let `α = γ + ζ₈₄^j + ζ₈₄^k` with `j ≤ k`, and put `λ = α - ᾱ`, `θ = γ̄ + λ` and
`β = α + λ ζ₅ + θ ζ₅² + γ ζ₅³`. If `α, λ, θ` are nonzero, `γ ∉ {α, θ, λ}` and
`normTrace β < 23 / 6`, then `house β > 76 / 33`. -/
theorem case85_5b_house_gt (d : ℕ) (j k : Fin 84) (hd : d ∣ 84) (hd0 : 0 < d) (hjk : j.val ≤ k.val)
    (hα0 : zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val ≠ 0)
    (hlam0 : (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) ≠ 0)
    (hθ0 : star (zeta 84 ^ (d % 84)) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val)) ≠ 0)
    (hαγ : zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val ≠ zeta 84 ^ (d % 84))
    (hθγ : star (zeta 84 ^ (d % 84)) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val)) ≠ zeta 84 ^ (d % 84))
    (hlamγ : (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
      star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) ≠ zeta 84 ^ (d % 84))
    (hM : normTrace ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val)) * zeta 5 +
      (star (zeta 84 ^ (d % 84)) +
        ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
          star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val))) * zeta 5 ^ 2 +
      zeta 84 ^ (d % 84) * zeta 5 ^ 3) < 23 / 6) :
    (76 / 33 : ℝ) < house ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) +
      ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
        star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val)) * zeta 5 +
      (star (zeta 84 ^ (d % 84)) +
        ((zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val) -
          star (zeta 84 ^ (d % 84) + zeta 84 ^ j.val + zeta 84 ^ k.val))) * zeta 5 ^ 2 +
      zeta 84 ^ (d % 84) * zeta 5 ^ 3) := by
  have h1 := check85Case5b_div_ok hd hd0
  simp only [check85Case5bDiv] at h1
  have h2 := allRangeTree_sound h1 (Nat.zero_le j.val) (by omega) j.isLt
  have h3 := allRangeTree_sound h2 hjk (by omega) k.isLt
  simp only [check85Case5bOne] at h3
  set i := d % 84; set ni := neg84 i; set nj := neg84 j.val; set nk := neg84 k.val
  obtain ⟨hge1_α, hge1_lam, hge1_θ, hge1_θγ, hlamγ_ne, htot_lt⟩ :=
    case85_5b_m24_bounds i j k hα0 hlam0 hθ0 hθγ hlamγ hM
  have hni : neg84 i = ni := rfl; have hnj : neg84 j.val = nj := rfl
  have hnk : neg84 k.val = nk := rfl
  simp only [hni, hnj, hnk] at hge1_lam hge1_θ hge1_θγ hlamγ_ne htot_lt
  have hkj42 : k.val - j.val ≠ 42 := by
    intro h42; apply hαγ
    have hk_eq : k.val = j.val + 42 := by omega
    rw [hk_eq, pow_add, zeta84_pow_42]; ring
  have hb0 : Nat.beq (k.val - j.val) 42 = false := natBeq_false hkj42
  have hb1 : Nat.beq (m24ThreeNat i j.val k.val) 0 = false := natBeq_false (by omega)
  have hb2 : Nat.ble 272 (2 * m24ThreeNat i j.val k.val + 48 + 2 * m24TwoNat j.val k.val) =
      false := natBle_false (by omega)
  have hb3 : intEqZero (m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)]) =
      false := (intEqZero_eq_false _).mpr (by omega)
  have hb4 : intEqZero (m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)]) = false :=
    (intEqZero_eq_false _).mpr (by omega)
  have hb4b : intGe (((2 * m24ThreeNat i j.val k.val + 48 + 2 * m24TwoNat j.val k.val : ℕ) : ℤ) +
      2 * m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] +
      m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)]) 344 = false :=
    (intGe_eq_false _ _).mpr (by omega)
  have hb5 : intEqZero (m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)]) = false :=
    (intEqZero_eq_false _).mpr (by omega)
  have hb6 : intGe (((2 * m24ThreeNat i j.val k.val + 48 + 2 * m24TwoNat j.val k.val : ℕ) : ℤ) +
      2 * m24 [(1, i), (1, j.val), (1, k.val), (-1, nj), (-1, nk)] +
      m24 [(1, i), (1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)] +
      m24 [(1, j.val), (1, k.val), (-1, nj), (-1, nk)]) 368 = false :=
    (intGe_eq_false _ _).mpr htot_lt
  have hb7 : intEqZero (m24 [(1, j.val), (1, k.val), (-1, ni), (-1, nj), (-1, nk)]) = false :=
    (intEqZero_eq_false _).mpr hlamγ_ne
  simp only [i, ni, nj, nk, hb0, hb1, hb2, hb3, hb4, hb4b, hb5, hb6, hb7, Bool.or_self] at h3
  have hho := house_gt_of_hasLargeConj420 _ (by simp) h3
  convert hho using 2
  simp only [evalTerms420_cons, evalTerms420_nil, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    add_zero, star_add, star_zeta84_pow, add_mul, sub_mul,
    zeta84_mul_zeta5_eq, zeta84_mul_zeta5_one]
  simp only [zeta84_eq_zeta420]
  ring

end Papers.arxiv_1004_0665
