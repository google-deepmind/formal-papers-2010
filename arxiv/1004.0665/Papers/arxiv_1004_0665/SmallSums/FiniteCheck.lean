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

public import Papers.arxiv_1004_0665.SmallSums.Houses

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

/-!
# The finite computation for `N ≤ 230` and `N = 330, 390` in Theorem 4.2.10

The proof of Theorem 4.2.10 of Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2) applies Theorem 4.2.6 to the sums
`ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` and `1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` when `N > 230`
and `N ≠ 330, 390`, and for the remaining `N` says "we compute directly that the largest
conjugates all have absolute value at least `4 cos(2π/7)`, except for the exceptions listed".
This file carries out that computation with `decide`, on natural numbers only.

For each `N` in the range and each pair `(d, b)` with `d ∣ N`, `d² ≤ N`, `b ≤ N/2`,
`d ≤ gcd(b, N)` and `gcd(d, gcd(b, N)) = 1` (every pair of roots of unity can be brought to this
form, see `exists_reduced_pair_of_two_roots` in `Papers.arxiv_1004_0665.SmallSums.Survivors`),
the check establishes one of the following for `(N, a, b)` with `a = d % N`: the sum collapses
to fewer roots of unity (`isCollapse4`, `isCollapse5`); some `k` coprime to `N` gives a conjugate
of absolute value larger than `2.502 > 4 cos(2π/7)`, certified by an integer inequality
(`circleHit4`, `circleHit5`); or `(N, a, b)` is in the explicit list `survivors4` (25 triples) or
`survivors5` (13 triples), which is classified in `Survivors.lean`.

## Main definitions

* `circleHit4`, `circleHit5`: integer tests certifying a conjugate of large absolute value.
* `isCollapse4`, `isCollapse5`: tests certifying that the sum has fewer than 4 (resp. 5) terms.
* `survivors4`, `survivors5`: the triples `(N, a, b)` exempted from the two tests.
* `checkN4`, `checkN5`: the full check for a given `N`.

## Main results

* `house_ge_of_circleHit4`, `house_ge_of_circleHit5`: soundness of the conjugate tests.
* `numRoots_le_three_of_isCollapse4`, `numRoots_le_four_of_isCollapse5`: soundness of the
  collapse tests.
* `checkN4_of_finite`, `checkN5_of_finite`: the checks succeed for `1 ≤ N ≤ 230` and
  `N = 330, 390`.
* `finite_four_term_or_survivor`, `finite_five_term_or_survivor`: for such `N` and a reduced pair
  `(d, b)` whose sum has exactly 4 (resp. 5) terms, either `4 cos(2π/7) ≤ house β` or
  `(N, d % N, b)` is in `survivors4` (resp. `survivors5`).

## Implementation notes

The searches over `b` and `k` are binary trees of depth 8 defined by structural recursion, so
that `decide` can evaluate them in the kernel. The range of `N` is split into blocks of 30 to
keep each `decide` call small.
-/

public section

open scoped BigOperators ComplexConjugate Real
open Complex

namespace Papers.arxiv_1004_0665

/-! ### Decision procedures on natural numbers -/

/-- Distance from `x % N` to `0` modulo `N`, i.e., `min (x % N) (N - x % N)`. -/
def distMod (x N : ℕ) : ℕ :=
  let r := x % N
  min r (N - r)

/-- Twice the distance from `x % N` to `N / 2`, i.e., `|2 * (x % N) - N|`. -/
def distHalf (x N : ℕ) : ℕ :=
  let r := 2 * (x % N)
  if r ≤ N then N - r else r - N

/-- Integer test certifying that `2 cos(2πka/N) + 2 cos(2πkb/N)` has absolute value larger than
`2.502 > 4 cos(2π/7)`, using `1 - x² / 2 ≤ cos x`: either `(ka, kb)` is close to `(0, 0)` modulo
`N` (the value is close to `4`), or it is close to `(N/2, N/2)` (the value is close to `-4`). -/
def circleHit4 (N a b k : ℕ) : Bool :=
  let ra := distMod (k * a) N
  let rb := distMod (k * b) N
  if 1000 * (ra * ra + rb * rb) ≤ 37 * N * N then true
  else
    let ha := distHalf (k * a) N
    let hb := distHalf (k * b) N
    decide (1000 * (ha * ha + hb * hb) ≤ 148 * N * N)

/-- Integer test certifying that `1 + 2 cos(2πka/N) + 2 cos(2πkb/N)` has absolute value larger
than `2.502 > 4 cos(2π/7)`, using `1 - x² / 2 ≤ cos x`: either `(ka, kb)` is close to `(0, 0)`
modulo `N` (the value is close to `5`), or it is close to `(N/2, N/2)` (the value is close to
`-3`). -/
def circleHit5 (N a b k : ℕ) : Bool :=
  let ra := distMod (k * a) N
  let rb := distMod (k * b) N
  if 50 * (ra * ra + rb * rb) ≤ 3 * N * N then true
  else
    let ha := distHalf (k * a) N
    let hb := distHalf (k * b) N
    decide (100 * (ha * ha + hb * hb) ≤ 5 * N * N)

/-- Test for relations that make the four term sum `ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` a sum
of at most three roots of unity: `ζ_N^a` or `ζ_N^b` has order `3`, `4` or `6`, or
`ζ_N^{a - b}` or `ζ_N^{a + b}` has order `2` or `3`. -/
def isCollapse4 (N a b : ℕ) : Bool :=
  let d1 := (a + N - b % N) % N
  let d2 := (a + b) % N
  ((4 * a) % N == 0 && (2 * a) % N != 0) ||
  ((4 * b) % N == 0 && (2 * b) % N != 0) ||
  ((3 * a) % N == 0 && a % N != 0) ||
  ((3 * b) % N == 0 && b % N != 0) ||
  ((6 * a) % N == 0 && (2 * a) % N != 0 && (3 * a) % N != 0) ||
  ((6 * b) % N == 0 && (2 * b) % N != 0 && (3 * b) % N != 0) ||
  ((2 * d1) % N == 0 && d1 != 0) ||
  ((2 * d2) % N == 0 && d2 != 0) ||
  ((3 * d1) % N == 0 && d1 != 0) ||
  ((3 * d2) % N == 0 && d2 != 0)

/-- Test for relations that make the five term sum `1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` a
sum of at most four roots of unity: those of `isCollapse4`, or `ζ_N^a = -1`, or `ζ_N^b = -1`. -/
def isCollapse5 (N a b : ℕ) : Bool :=
  isCollapse4 N a b ||
  ((2 * a) % N == 0 && a % N != 0) ||
  ((2 * b) % N == 0 && b % N != 0)

/-- The 25 reduced triples `(N, a, b)`, with `N ≤ 230` or `N = 330, 390`, that `checkPair4`
exempts from the tests `isCollapse4` and `circleHit4`. They are classified in
`survivors4_classified`. -/
def survivors4 : List (ℕ × ℕ × ℕ) :=
  [(5, 1, 0), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 2), (10, 1, 3), (10, 1, 5),
   (11, 1, 2), (11, 1, 5), (13, 1, 5), (14, 1, 3), (14, 1, 5), (16, 1, 3), (16, 1, 5),
   (22, 1, 5), (22, 1, 9), (24, 1, 5), (26, 1, 5), (40, 1, 9), (56, 1, 15),
   (60, 1, 13), (60, 1, 23), (72, 1, 17), (84, 1, 25), (84, 1, 37)]

lemma survivors4_def : survivors4 =
    [(5, 1, 0), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 2), (10, 1, 3), (10, 1, 5),
     (11, 1, 2), (11, 1, 5), (13, 1, 5), (14, 1, 3), (14, 1, 5), (16, 1, 3), (16, 1, 5),
     (22, 1, 5), (22, 1, 9), (24, 1, 5), (26, 1, 5), (40, 1, 9), (56, 1, 15),
     (60, 1, 13), (60, 1, 23), (72, 1, 17), (84, 1, 25), (84, 1, 37)] := by rfl

/-- The 13 reduced triples `(N, a, b)`, with `N ≤ 230` or `N = 330, 390`, that `checkPair5`
exempts from the tests `isCollapse5` and `circleHit5`. They are classified in
`survivors5_classified`. -/
def survivors5 : List (ℕ × ℕ × ℕ) :=
  [(5, 1, 1), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 3), (11, 1, 3), (11, 1, 4),
   (13, 1, 5), (14, 1, 4), (30, 1, 12), (35, 5, 7), (35, 5, 14), (70, 1, 29)]

lemma survivors5_def : survivors5 =
    [(5, 1, 1), (5, 1, 2), (7, 1, 2), (7, 1, 3), (10, 1, 3), (11, 1, 3), (11, 1, 4),
     (13, 1, 5), (14, 1, 4), (30, 1, 12), (35, 5, 7), (35, 5, 14), (70, 1, 29)] := by rfl

/-- Binary tree search over `k ∈ [lo, lo + 2 ^ depth)` for some `k` coprime to `N` satisfying
`p`; subtrees starting above `N / 2 + 1` are skipped. It is defined by structural recursion on
`depth`. -/
def anyUnitTree (N : ℕ) (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => p lo && (Nat.gcd lo N == 1)
  | depth + 1 =>
    if N / 2 + 1 < lo then false
    else anyUnitTree N p lo depth || anyUnitTree N p (lo + 2 ^ depth) depth

/-- Binary tree check of `f N (d % N) b` for all `b ∈ [lo, lo + 2 ^ depth)` with `b ≤ N / 2`,
`d ≤ gcd(b, N)` and `gcd(d, gcd(b, N)) = 1`. It is defined by structural recursion on `depth`. -/
def checkBTree (N d : ℕ) (f : ℕ → ℕ → ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 =>
    if lo ≤ N / 2 then
      let g := Nat.gcd lo N
      if d ≤ g && Nat.gcd d g == 1 then f N (d % N) lo else true
    else true
  | depth + 1 =>
    if N / 2 < lo then true
    else checkBTree N d f lo depth && checkBTree N d f (lo + 2 ^ depth) depth

/-- Check `f` on all reduced pairs `(d, b)` with `1 ≤ d ≤ hi`, `d² ≤ N`, `d ∣ N` and `b < 256`. -/
def checkD (N : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (if (d + 1) * (d + 1) ≤ N && N % (d + 1) == 0 then
      checkBTree N (d + 1) f 0 8 else true) &&
      checkD N f d

/-- The four term sum at `(N, a, b)` collapses, or is in `survivors4`, or passes `circleHit4`
for some `k` coprime to `N`. -/
def checkPair4 (N a b : ℕ) : Bool :=
  isCollapse4 N a b || survivors4.contains (N, a, b) ||
    anyUnitTree N (circleHit4 N a b) 1 8

/-- The five term sum at `(N, a, b)` collapses, or is in `survivors5`, or passes `circleHit5`
for some `k` coprime to `N`. -/
def checkPair5 (N a b : ℕ) : Bool :=
  isCollapse5 N a b || survivors5.contains (N, a, b) ||
    anyUnitTree N (circleHit5 N a b) 1 8

/-- `checkPair4` holds for all reduced pairs `(d, b)` with `d ≤ 20` and `b < 256`; this covers
all reduced pairs when `N ≤ 400`. -/
def checkN4 (N : ℕ) : Bool := checkD N checkPair4 20

/-- `checkPair5` holds for all reduced pairs `(d, b)` with `d ≤ 20` and `b < 256`; this covers
all reduced pairs when `N ≤ 400`. -/
def checkN5 (N : ℕ) : Bool := checkD N checkPair5 20

/-- Check predicate `f` on `lo, lo + 1, ..., lo + n - 1`. -/
def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f (lo + n) && checkRange f lo n

/-! ### Soundness of `anyUnitTree`, `checkBTree`, `checkD`, `checkRange` -/

/-- If `anyUnitTree N p lo depth` succeeds, then some `m` coprime to `N` satisfies `p`. -/
lemma anyUnitTree_sound {N : ℕ} {p : ℕ → Bool} {lo depth : ℕ}
    (h : anyUnitTree N p lo depth = true) : ∃ m : ℕ, p m = true ∧ Nat.Coprime m N := by
  induction depth generalizing lo with
  | zero =>
    unfold anyUnitTree at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨lo, h.left, Nat.coprime_iff_gcd_eq_one.mpr h.right⟩
  | succ depth ih =>
    unfold anyUnitTree at h
    split_ifs at h with hgt
    rw [Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih h1
    · exact ih h2

/-- If `checkBTree N d f lo depth` succeeds, then `f N (d % N) b` holds for every admissible `b`
in `[lo, lo + 2 ^ depth)`. -/
lemma checkBTree_sound {N d : ℕ} {f : ℕ → ℕ → ℕ → Bool} {lo depth b : ℕ}
    (h : checkBTree N d f lo depth = true) (hlo : lo ≤ b) (hhi : b < lo + 2 ^ depth)
    (hb : b ≤ N / 2) (hdg : d ≤ Nat.gcd b N) (hcop : Nat.Coprime d (Nat.gcd b N)) :
    f N (d % N) b = true := by
  induction depth generalizing lo with
  | zero =>
    have hbeq : b = lo := by omega
    subst hbeq
    unfold checkBTree at h
    simp only [hb, ↓reduceIte, hdg, decide_true, Nat.coprime_iff_gcd_eq_one.mp hcop,
      beq_self_eq_true, Bool.and_self] at h
    exact h
  | succ depth ih =>
    unfold checkBTree at h
    have hnot : ¬ (N / 2 < lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : b < lo + 2 ^ depth
    · exact ih h.left hlo hlt
    · exact ih h.right (by omega) (by rw [pow_succ'] at hhi; omega)

/-- If `checkD N f hi` succeeds, then `f N (d % N) b` holds for every reduced pair `(d, b)` with
`d ≤ hi` and `b < 256`. -/
lemma checkD_sound {N : ℕ} {f : ℕ → ℕ → ℕ → Bool} {hi d b : ℕ}
    (h : checkD N f hi = true) (hd_pos : 0 < d) (hd_hi : d ≤ hi)
    (hdsq : d * d ≤ N) (hdvd : d ∣ N) (hb : b ≤ N / 2) (hb256 : b < 256)
    (hdg : d ≤ Nat.gcd b N) (hcop : Nat.Coprime d (Nat.gcd b N)) :
    f N (d % N) b = true := by
  induction hi with
  | zero => omega
  | succ hi ih =>
    unfold checkD at h
    rw [Bool.and_eq_true] at h
    by_cases hdeq : d = hi + 1
    · subst hdeq
      have h1 := h.left
      have hmod : N % (hi + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hdsq, decide_true, hmod, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h1
      exact checkBTree_sound h1 (Nat.zero_le b) (by simpa using hb256) hb hdg hcop
    · exact ih h.right (by omega)

/-- If `checkRange f lo len` succeeds, then `f N` holds for every `N ∈ [lo, lo + len)`. -/
lemma checkRange_sound {f : ℕ → Bool} {lo len N : ℕ}
    (h : checkRange f lo len = true) (hlo : lo ≤ N) (hhi : N < lo + len) :
    f N = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    by_cases hN : N = lo + len
    · rw [hN]; exact h.left
    · exact ih h.right (by omega)

/-! ### Soundness of `circleHit4`, `circleHit5`, `isCollapse4`, `isCollapse5` -/

private lemma cos_ge_of_distMod {N : ℕ} (hN : 0 < N) (x : ℕ) :
    1 - (2 * Real.pi * (distMod x N : ℝ) / N) ^ 2 / 2 ≤
      Real.cos (2 * Real.pi * (x : ℝ) / N) := by
  have hcos_eq : Real.cos (2 * Real.pi * (x : ℝ) / N) =
      Real.cos (2 * Real.pi * (distMod x N : ℝ) / N) := by
    have hxmod : (x : ℝ) = (N : ℝ) * (x / N : ℕ) + (x % N : ℕ) := by
      exact_mod_cast (Nat.div_add_mod x N).symm
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hper : 2 * Real.pi * (x : ℝ) / N =
        2 * Real.pi * (x % N : ℕ) / N + ((x / N : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hxmod]; field_simp; ring
    rw [hper, Real.cos_add_nat_mul_two_pi]
    dsimp only [distMod]
    by_cases hle : x % N ≤ N - x % N
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle)]
      have hsub : ((N - x % N : ℕ) : ℝ) = (N : ℝ) - (x % N : ℕ) :=
        Nat.cast_sub (le_of_lt (Nat.mod_lt x hN))
      have harg : 2 * Real.pi * ((N - x % N : ℕ) : ℝ) / N =
          -(2 * Real.pi * (x % N : ℕ) / N) + 2 * Real.pi := by
        rw [hsub]; field_simp; ring
      rw [harg, Real.cos_add_two_pi, Real.cos_neg]
  rw [hcos_eq]
  exact Real.one_sub_sq_div_two_le_cos

private lemma neg_cos_ge_of_distHalf {N : ℕ} (hN : 0 < N) (x : ℕ) :
    1 - (Real.pi * (distHalf x N : ℝ) / N) ^ 2 / 2 ≤
      -Real.cos (2 * Real.pi * (x : ℝ) / N) := by
  have hcos_eq : -Real.cos (2 * Real.pi * (x : ℝ) / N) =
      Real.cos (Real.pi * (distHalf x N : ℝ) / N) := by
    have hxmod : (x : ℝ) = (N : ℝ) * (x / N : ℕ) + (x % N : ℕ) := by
      exact_mod_cast (Nat.div_add_mod x N).symm
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hper : 2 * Real.pi * (x : ℝ) / N =
        2 * Real.pi * (x % N : ℕ) / N + ((x / N : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hxmod]; field_simp; ring
    rw [hper, Real.cos_add_nat_mul_two_pi]
    dsimp only [distHalf]
    split_ifs with hle
    · have hsub : ((N - 2 * (x % N) : ℕ) : ℝ) = (N : ℝ) - 2 * (x % N : ℕ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have harg : Real.pi * ((N - 2 * (x % N) : ℕ) : ℝ) / N =
          Real.pi - 2 * Real.pi * (x % N : ℕ) / N := by
        rw [hsub]; field_simp
      rw [harg, Real.cos_pi_sub]
    · have hge : N ≤ 2 * (x % N) := le_of_not_ge hle
      have hsub : ((2 * (x % N) - N : ℕ) : ℝ) = 2 * (x % N : ℕ) - (N : ℝ) := by
        rw [Nat.cast_sub hge]; push_cast; ring
      have harg : Real.pi * ((2 * (x % N) - N : ℕ) : ℝ) / N =
          2 * Real.pi * (x % N : ℕ) / N - Real.pi := by
        rw [hsub]; field_simp
      rw [harg, Real.cos_sub_pi]
  rw [hcos_eq]
  exact Real.one_sub_sq_div_two_le_cos

/-- If `circleHit4 N a b k` succeeds for some `k` coprime to `N`, then
`4 cos(2π/7) ≤ house (ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b})`. -/
lemma house_ge_of_circleHit4 {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N)
    (hhit : circleHit4 N a b k = true) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have : NeZero N := ⟨hN.ne'⟩
  let β : ℂ := zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹
  have halg : IsAlgebraic ℚ β :=
    ((((isCyclotomicInt_zeta_pow N hN a).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a).inv)).add
      (isCyclotomicInt_zeta_pow N hN b)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN b).inv)).isAlgebraic
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime k hcop
  have hle_house : ‖Complex.cyclotomicRingHom N u β‖ ≤ house β :=
    norm_le_house halg (cyclotomicRingHom_mem_rootSet u halg)
  have hu : (u : ZMod N).val = k % N := by simp [u, ZMod.unitOfCoprime, ZMod.val_natCast]
  have hconj_eq : Complex.cyclotomicRingHom N u β =
      ((2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) : ℝ) : ℂ) := by
    dsimp only [β]
    rw [map_add, map_add, map_add, map_inv₀, map_inv₀,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hu,
      Nat.mod_mul_mod, Nat.mod_mul_mod, ← zeta_pow_mod, ← zeta_pow_mod,
      add_assoc (zeta N ^ (k * a) + (zeta N ^ (k * a))⁻¹),
      zeta_pow_add_inv hN (k * a), zeta_pow_add_inv hN (k * b)]
    push_cast; ring
  have hnorm_eq : ‖Complex.cyclotomicRingHom N u β‖ =
      |2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := by
    rw [hconj_eq, Complex.norm_real, Real.norm_eq_abs]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
  dsimp only [circleHit4] at hhit
  split_ifs at hhit with h1
  · have h1r : 1000 * ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) ≤
        37 * (N : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this; linarith
    have ha := cos_ge_of_distMod hN (k * a)
    have hb := cos_ge_of_distMod hN (k * b)
    have hsum_sq : (2 * Real.pi * (distMod (k * a) N : ℝ) / N) ^ 2 +
        (2 * Real.pi * (distMod (k * b) N : ℝ) / N) ^ 2 ≤ 4 * 9.87 * (37 / 1000) := by
      have heq : (2 * Real.pi * (distMod (k * a) N : ℝ) / N) ^ 2 +
          (2 * Real.pi * (distMod (k * b) N : ℝ) / N) ^ 2 =
          4 * Real.pi ^ 2 * (((distMod (k * a) N : ℝ) ^ 2 +
            (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2) := by field_simp; ring
      rw [heq]
      have hdiv : ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
          37 / 1000 := by
        rw [div_le_iff₀ hN2_pos]; linarith
      have hnn : 0 ≤ ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        by positivity
      nlinarith
    have hge : (2.502 : ℝ) < 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) := by linarith
    have habs : 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) ≤
        |2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := le_abs_self _
    linarith [four_cos_two_pi_div_seven_lt]
  · rw [decide_eq_true_eq] at hhit
    have h2r : 1000 * ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) ≤
        148 * (N : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hhit
      push_cast at this; linarith
    have ha := neg_cos_ge_of_distHalf hN (k * a)
    have hb := neg_cos_ge_of_distHalf hN (k * b)
    have hsum_sq : (Real.pi * (distHalf (k * a) N : ℝ) / N) ^ 2 +
        (Real.pi * (distHalf (k * b) N : ℝ) / N) ^ 2 ≤ 9.87 * (148 / 1000) := by
      have heq : (Real.pi * (distHalf (k * a) N : ℝ) / N) ^ 2 +
          (Real.pi * (distHalf (k * b) N : ℝ) / N) ^ 2 =
          Real.pi ^ 2 * (((distHalf (k * a) N : ℝ) ^ 2 +
            (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2) := by field_simp
      rw [heq]
      have hdiv : ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
          148 / 1000 := by
        rw [div_le_iff₀ hN2_pos]; linarith
      have hnn : 0 ≤ ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        by positivity
      nlinarith
    have hge : (2.502 : ℝ) < -(2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)) := by linarith
    have habs : -(2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)) ≤
        |2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := neg_le_abs _
    linarith [four_cos_two_pi_div_seven_lt]

/-- If `circleHit5 N a b k` succeeds for some `k` coprime to `N`, then
`4 cos(2π/7) ≤ house (1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b})`. -/
lemma house_ge_of_circleHit5 {N a b k : ℕ} (hN : 0 < N) (hcop : Nat.Coprime k N)
    (hhit : circleHit5 N a b k = true) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by
  have : NeZero N := ⟨hN.ne'⟩
  let β : ℂ := 1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹
  have halg : IsAlgebraic ℚ β :=
    (((((IsCyclotomicInt.one.add (isCyclotomicInt_zeta_pow N hN a)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN a).inv)).add
      (isCyclotomicInt_zeta_pow N hN b)).add
      (IsCyclotomicInt.of_isRootOfUnity (isRootOfUnity_zeta_pow N hN b).inv))).isAlgebraic
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime k hcop
  have hle_house : ‖Complex.cyclotomicRingHom N u β‖ ≤ house β :=
    norm_le_house halg (cyclotomicRingHom_mem_rootSet u halg)
  have hu : (u : ZMod N).val = k % N := by simp [u, ZMod.unitOfCoprime, ZMod.val_natCast]
  have hconj_eq : Complex.cyclotomicRingHom N u β =
      ((1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) : ℝ) : ℂ) := by
    have hsplit : β = 1 + (zeta N ^ a + (zeta N ^ a)⁻¹) + (zeta N ^ b + (zeta N ^ b)⁻¹) := by
      dsimp only [β]; ring
    rw [hsplit, map_add, map_add, map_one, map_add, map_add, map_inv₀, map_inv₀,
      cyclotomicRingHom_zeta_pow, cyclotomicRingHom_zeta_pow, hu,
      Nat.mod_mul_mod, Nat.mod_mul_mod, ← zeta_pow_mod, ← zeta_pow_mod,
      zeta_pow_add_inv hN (k * a), zeta_pow_add_inv hN (k * b)]
    push_cast; ring
  have hnorm_eq : ‖Complex.cyclotomicRingHom N u β‖ =
      |1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := by
    rw [hconj_eq, Complex.norm_real, Real.norm_eq_abs]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
  dsimp only [circleHit5] at hhit
  split_ifs at hhit with h1
  · have h1r : 50 * ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) ≤
        3 * (N : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this; linarith
    have ha := cos_ge_of_distMod hN (k * a)
    have hb := cos_ge_of_distMod hN (k * b)
    have hsum_sq : (2 * Real.pi * (distMod (k * a) N : ℝ) / N) ^ 2 +
        (2 * Real.pi * (distMod (k * b) N : ℝ) / N) ^ 2 ≤ 4 * 9.87 * (3 / 50) := by
      have heq : (2 * Real.pi * (distMod (k * a) N : ℝ) / N) ^ 2 +
          (2 * Real.pi * (distMod (k * b) N : ℝ) / N) ^ 2 =
          4 * Real.pi ^ 2 * (((distMod (k * a) N : ℝ) ^ 2 +
            (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2) := by field_simp; ring
      rw [heq]
      have hdiv : ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
          3 / 50 := by
        rw [div_le_iff₀ hN2_pos]; linarith
      have hnn : 0 ≤ ((distMod (k * a) N : ℝ) ^ 2 + (distMod (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        by positivity
      nlinarith
    have hge : (2.502 : ℝ) < 1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) := by linarith
    have habs : 1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N) ≤
        |1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := le_abs_self _
    linarith [four_cos_two_pi_div_seven_lt]
  · rw [decide_eq_true_eq] at hhit
    have h2r : 100 * ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) ≤
        5 * (N : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hhit
      push_cast at this; linarith
    have ha := neg_cos_ge_of_distHalf hN (k * a)
    have hb := neg_cos_ge_of_distHalf hN (k * b)
    have hsum_sq : (Real.pi * (distHalf (k * a) N : ℝ) / N) ^ 2 +
        (Real.pi * (distHalf (k * b) N : ℝ) / N) ^ 2 ≤ 9.87 * (5 / 100) := by
      have heq : (Real.pi * (distHalf (k * a) N : ℝ) / N) ^ 2 +
          (Real.pi * (distHalf (k * b) N : ℝ) / N) ^ 2 =
          Real.pi ^ 2 * (((distHalf (k * a) N : ℝ) ^ 2 +
            (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2) := by field_simp
      rw [heq]
      have hdiv : ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤
          5 / 100 := by
        rw [div_le_iff₀ hN2_pos]; linarith
      have hnn : 0 ≤ ((distHalf (k * a) N : ℝ) ^ 2 + (distHalf (k * b) N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        by positivity
      nlinarith
    have hge : (2.502 : ℝ) < -(1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)) := by linarith
    have habs : -(1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)) ≤
        |1 + 2 * Real.cos (2 * Real.pi * ((k * a : ℕ) : ℝ) / N) +
        2 * Real.cos (2 * Real.pi * ((k * b : ℕ) : ℝ) / N)| := neg_le_abs _
    linarith [four_cos_two_pi_div_seven_lt]

private lemma zeta_pow_eq_one_iff {N : ℕ} (hN : 0 < N) (k : ℕ) :
    zeta N ^ k = 1 ↔ N ∣ k := by
  constructor
  · intro h; exact (isPrimitiveRoot_zeta hN).dvd_of_pow_eq_one k h
  · rintro ⟨q, rfl⟩; rw [pow_mul, zeta_pow_self, one_pow]

private lemma add_inv_eq_zero_of_pow4 {ω : ℂ} (h4 : ω ^ 4 = 1) (h2 : ω ^ 2 ≠ 1) :
    ω + ω⁻¹ = 0 := by
  have hfac : (ω ^ 2 - 1) * (ω ^ 2 + 1) = ω ^ 4 - 1 := by ring
  rw [h4, sub_self] at hfac
  have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2)
  have hinv : ω⁻¹ = -ω := (eq_inv_of_mul_eq_one_right (by linear_combination -h0)).symm
  rw [hinv, add_neg_cancel]

private lemma add_inv_eq_neg_one_of_pow3 {ω : ℂ} (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) :
    ω + ω⁻¹ = -1 := by
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
  rw [h3, sub_self] at hfac
  have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
  have hinv : ω⁻¹ = ω ^ 2 := (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', h3])).symm
  rw [hinv]; linear_combination h0

private lemma add_inv_eq_one_of_pow6 {ω : ℂ} (h6 : ω ^ 6 = 1) (h2 : ω ^ 2 ≠ 1) (h3 : ω ^ 3 ≠ 1) :
    ω + ω⁻¹ = 1 := by
  have hfac1 : (ω ^ 3 - 1) * (ω ^ 3 + 1) = ω ^ 6 - 1 := by ring
  rw [h6, sub_self] at hfac1
  have h3m : ω ^ 3 = -1 := by
    linear_combination (mul_eq_zero.mp hfac1).resolve_left (sub_ne_zero.mpr h3)
  have hne_m1 : ω ≠ -1 := by intro h; apply h2; rw [h]; norm_num
  have hfac2 : (ω + 1) * (ω ^ 2 - ω + 1) = ω ^ 3 + 1 := by ring
  rw [h3m, neg_add_cancel] at hfac2
  have h0 := (mul_eq_zero.mp hfac2).resolve_left (by intro h; apply hne_m1; linear_combination h)
  have hinv : ω⁻¹ = -(ω ^ 2) :=
    (eq_inv_of_mul_eq_one_right (by calc ω * -(ω ^ 2) = -(ω ^ 3) := by ring
      _ = 1 := by rw [h3m]; norm_num)).symm
  rw [hinv]; linear_combination -h0

private lemma smallRoot_numRoots_le_three_of_pair_eq {u v c : ℂ} (hv : IsRootOfUnity v)
    (hc_r : IsRootOfUnity c ∨ c = 0) (heq : u + u⁻¹ = c) :
    numRoots (u + u⁻¹ + v + v⁻¹) ≤ 3 := by
  rw [heq]
  rcases hc_r with hr | rfl
  · exact numRoots_le_of_sum ![c, v, v⁻¹]
      (fun i => by fin_cases i <;> [exact hr; exact hv; exact hv.inv])
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  · exact (numRoots_le_of_sum ![v, v⁻¹]
      (fun i => by fin_cases i <;> [exact hv; exact hv.inv])
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add])).trans
        (by norm_num)

private lemma smallRoot_pair_sum_eq_zero {u v : ℂ} (hv : IsRootOfUnity v)
    (hsq : (u * v⁻¹) ^ 2 = 1) (hne : u * v⁻¹ ≠ 1) : u + u⁻¹ + v + v⁻¹ = 0 := by
  have h1 : u * v⁻¹ = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
  have huv : u = -v := by
    have := congr_arg (· * v) h1
    simpa [mul_assoc, inv_mul_cancel₀ hv.ne_zero] using this
  rw [huv, inv_neg]; ring

private lemma smallRoot_pair_numRoots_le_two {u v : ℂ} (hu : IsRootOfUnity u)
    (hv : IsRootOfUnity v) (h3 : (u * v⁻¹) ^ 3 = 1) (hne : u * v⁻¹ ≠ 1) :
    numRoots (u + u⁻¹ + v + v⁻¹) ≤ 2 := by
  let w := u * v⁻¹
  have hw_add : w + 1 = -(w ^ 2) := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
    rw [h3, sub_self] at hfac
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have huv : u + v = -(w ^ 2 * v) := by
    have hu_eq : u = w * v := by simp [w, mul_assoc, inv_mul_cancel₀ hv.ne_zero]
    rw [hu_eq]; linear_combination v * hw_add
  have huv_inv : u⁻¹ + v⁻¹ = -(w ^ 2 * v)⁻¹ := by
    have hu_eq : u = w * v := by simp [w, mul_assoc, inv_mul_cancel₀ hv.ne_zero]
    have hw_inv : w⁻¹ = w ^ 2 := (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', h3])).symm
    have h1 : (w * v)⁻¹ = w⁻¹ * v⁻¹ := mul_inv w v
    have h2 : (w ^ 2 * v)⁻¹ = (w ^ 2)⁻¹ * v⁻¹ := mul_inv (w ^ 2) v
    have h3' : (w ^ 2)⁻¹ = w := by
      rw [← inv_pow, hw_inv, ← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by rfl, pow_succ, h3, one_mul]
    rw [hu_eq, h1, h2, hw_inv, h3']
    linear_combination v⁻¹ * hw_add
  have hr : IsRootOfUnity (-(w ^ 2 * v)) := (((hu.mul hv.inv).pow 2).mul hv).neg
  have hsum : u + u⁻¹ + v + v⁻¹ = -(w ^ 2 * v) + (-(w ^ 2 * v))⁻¹ := by
    rw [inv_neg]; linear_combination huv + huv_inv
  rw [hsum]
  exact numRoots_le_of_sum ![-(w ^ 2 * v), (-(w ^ 2 * v))⁻¹]
    (fun i => by fin_cases i <;> [exact hr; exact hr.inv])
    (by rw [Fin.sum_univ_two]; rfl)

private lemma smallRoot_zeta_mul_inv_eq {N a b : ℕ} (hN : 0 < N) :
    zeta N ^ a * (zeta N ^ b)⁻¹ = zeta N ^ ((a + N - b % N) % N) := by
  have hbm : b % N ≤ N := le_of_lt (Nat.mod_lt b hN)
  have hinv : (zeta N ^ b)⁻¹ = zeta N ^ (N - b % N) := by
    rw [zeta_pow_mod (N := N) (k := b)]
    exact (eq_inv_of_mul_eq_one_right (by
      rw [← pow_add, Nat.add_sub_cancel' hbm, zeta_pow_self])).symm
  rw [hinv, zeta_mul_zeta_pow, show a + (N - b % N) = a + N - b % N by omega]

/-- If `isCollapse4 N a b` succeeds, then `ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` is a sum of at
most three roots of unity. -/
lemma numRoots_le_three_of_isCollapse4 {N a b : ℕ} (hN : 0 < N)
    (hc : isCollapse4 N a b = true) :
    numRoots (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ≤ 3 := by
  have ha_r : IsRootOfUnity (zeta N ^ a) := isRootOfUnity_zeta_pow N hN a
  have hb_r : IsRootOfUnity (zeta N ^ b) := isRootOfUnity_zeta_pow N hN b
  have hswap : zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ =
      zeta N ^ b + (zeta N ^ b)⁻¹ + zeta N ^ a + (zeta N ^ a)⁻¹ := by ring
  have hflip : zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ =
      zeta N ^ a + (zeta N ^ a)⁻¹ + (zeta N ^ b)⁻¹ + ((zeta N ^ b)⁻¹)⁻¹ := by
    rw [inv_inv]; ring
  have hpow : ∀ (x m : ℕ), (zeta N ^ x) ^ m = 1 ↔ (m * x) % N = 0 := fun x m => by
    rw [← pow_mul, mul_comm x m, zeta_pow_eq_one_iff hN, Nat.dvd_iff_mod_eq_zero]
  have hne_of_mod : ∀ {k : ℕ}, k % N ≠ 0 → zeta N ^ (k % N) ≠ 1 := fun {k} hk h =>
    hk (by simpa [Nat.mod_mod] using Nat.mod_eq_zero_of_dvd ((zeta_pow_eq_one_iff hN _).mp h))
  unfold isCollapse4 at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
  · exact smallRoot_numRoots_le_three_of_pair_eq hb_r (Or.inr rfl)
      (add_inv_eq_zero_of_pow4 ((hpow a 4).mpr h1.left) (fun h => h1.right ((hpow a 2).mp h)))
  · rw [hswap]
    exact smallRoot_numRoots_le_three_of_pair_eq ha_r (Or.inr rfl)
      (add_inv_eq_zero_of_pow4 ((hpow b 4).mpr h2.left) (fun h => h2.right ((hpow b 2).mp h)))
  · exact smallRoot_numRoots_le_three_of_pair_eq hb_r (Or.inl isRootOfUnity_neg_one)
      (add_inv_eq_neg_one_of_pow3 ((hpow a 3).mpr h3.left)
        (fun h => h3.right (by simpa using (hpow a 1).mp (by simpa using h))))
  · rw [hswap]
    exact smallRoot_numRoots_le_three_of_pair_eq ha_r (Or.inl isRootOfUnity_neg_one)
      (add_inv_eq_neg_one_of_pow3 ((hpow b 3).mpr h4.left)
        (fun h => h4.right (by simpa using (hpow b 1).mp (by simpa using h))))
  · exact smallRoot_numRoots_le_three_of_pair_eq hb_r (Or.inl isRootOfUnity_one)
      (add_inv_eq_one_of_pow6 ((hpow a 6).mpr h5.left.left)
        (fun h => h5.left.right ((hpow a 2).mp h)) (fun h => h5.right ((hpow a 3).mp h)))
  · rw [hswap]
    exact smallRoot_numRoots_le_three_of_pair_eq ha_r (Or.inl isRootOfUnity_one)
      (add_inv_eq_one_of_pow6 ((hpow b 6).mpr h6.left.left)
        (fun h => h6.left.right ((hpow b 2).mp h)) (fun h => h6.right ((hpow b 3).mp h)))
  · have hq := smallRoot_zeta_mul_inv_eq (a := a) (b := b) hN
    have h0 := smallRoot_pair_sum_eq_zero hb_r
      (by rw [hq]; exact (hpow _ 2).mpr h7.left) (by rw [hq]; exact hne_of_mod h7.right)
    rw [h0, numRoots_zero]; omega
  · have hq : zeta N ^ a * ((zeta N ^ b)⁻¹)⁻¹ = zeta N ^ ((a + b) % N) := by
      rw [inv_inv, zeta_mul_zeta_pow]
    have h0 := smallRoot_pair_sum_eq_zero hb_r.inv
      (by rw [hq]; exact (hpow _ 2).mpr h8.left) (by rw [hq]; exact hne_of_mod h8.right)
    rw [hflip, h0, numRoots_zero]; omega
  · have hq := smallRoot_zeta_mul_inv_eq (a := a) (b := b) hN
    exact (smallRoot_pair_numRoots_le_two ha_r hb_r
      (by rw [hq]; exact (hpow _ 3).mpr h9.left) (by rw [hq]; exact hne_of_mod h9.right)).trans
        (by norm_num)
  · have hq : zeta N ^ a * ((zeta N ^ b)⁻¹)⁻¹ = zeta N ^ ((a + b) % N) := by
      rw [inv_inv, zeta_mul_zeta_pow]
    rw [hflip]
    exact (smallRoot_pair_numRoots_le_two ha_r hb_r.inv
      (by rw [hq]; exact (hpow _ 3).mpr h10.left) (by rw [hq]; exact hne_of_mod h10.right)).trans
        (by norm_num)

/-- If `isCollapse5 N a b` succeeds, then `1 + ζ_N^a + ζ_N^{-a} + ζ_N^b + ζ_N^{-b}` is a sum of
at most four roots of unity. -/
lemma numRoots_le_four_of_isCollapse5 {N a b : ℕ} (hN : 0 < N)
    (hc : isCollapse5 N a b = true) :
    numRoots (1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ≤ 4 := by
  have ha_r : IsRootOfUnity (zeta N ^ a) := isRootOfUnity_zeta_pow N hN a
  have hb_r : IsRootOfUnity (zeta N ^ b) := isRootOfUnity_zeta_pow N hN b
  have h4ci : IsCyclotomicInt (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) :=
    (((IsCyclotomicInt.of_isRootOfUnity ha_r).add (IsCyclotomicInt.of_isRootOfUnity ha_r.inv)).add
      (IsCyclotomicInt.of_isRootOfUnity hb_r)).add (IsCyclotomicInt.of_isRootOfUnity hb_r.inv)
  unfold isCollapse5 at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  rcases hc with (hc4 | h2a) | h2b
  · have h3 := numRoots_le_three_of_isCollapse4 hN hc4
    have htri := numRoots_add_le IsCyclotomicInt.one h4ci
    have h1 : numRoots (1 : ℂ) = 1 :=
      (numRoots_eq_one_iff IsCyclotomicInt.one).mpr isRootOfUnity_one
    have heq : 1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ =
        1 + (zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) := by ring
    rw [heq]; omega
  · have hsq : (zeta N ^ a) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm a 2, zeta_pow_eq_one_iff hN, Nat.dvd_iff_mod_eq_zero]; exact h2a.left
    have hne : zeta N ^ a ≠ 1 := by
      intro h; exact h2a.right (Nat.mod_eq_zero_of_dvd ((zeta_pow_eq_one_iff hN a).mp h))
    have hm1 : zeta N ^ a = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
    have heq : 1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ =
        (-1 : ℂ) + zeta N ^ b + (zeta N ^ b)⁻¹ := by rw [hm1]; norm_num
    rw [heq]
    exact (numRoots_le_of_sum ![-1, zeta N ^ b, (zeta N ^ b)⁻¹]
      (fun i => by fin_cases i <;> [exact isRootOfUnity_neg_one; exact hb_r; exact hb_r.inv])
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])).trans (by norm_num)
  · have hsq : (zeta N ^ b) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm b 2, zeta_pow_eq_one_iff hN, Nat.dvd_iff_mod_eq_zero]; exact h2b.left
    have hne : zeta N ^ b ≠ 1 := by
      intro h; exact h2b.right (Nat.mod_eq_zero_of_dvd ((zeta_pow_eq_one_iff hN b).mp h))
    have hm1 : zeta N ^ b = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
    have heq : 1 + zeta N ^ a + (zeta N ^ a)⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹ =
        (-1 : ℂ) + zeta N ^ a + (zeta N ^ a)⁻¹ := by rw [hm1]; norm_num; ring
    rw [heq]
    exact (numRoots_le_of_sum ![-1, zeta N ^ a, (zeta N ^ a)⁻¹]
      (fun i => by fin_cases i <;> [exact isRootOfUnity_neg_one; exact ha_r; exact ha_r.inv])
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])).trans (by norm_num)

/-! ### Evaluation of `checkN4` and `checkN5` for `N ≤ 230` and `N = 330, 390` -/

private lemma checkN4_1_30 : checkRange checkN4 1 30 = true := by decide

private lemma checkN4_31_60 : checkRange checkN4 31 30 = true := by decide

private lemma checkN4_61_90 : checkRange checkN4 61 30 = true := by decide

private lemma checkN4_91_120 : checkRange checkN4 91 30 = true := by decide

private lemma checkN4_121_150 : checkRange checkN4 121 30 = true := by decide

private lemma checkN4_151_180 : checkRange checkN4 151 30 = true := by decide

private lemma checkN4_181_210 : checkRange checkN4 181 30 = true := by decide

private lemma checkN4_211_230 : checkRange checkN4 211 20 = true := by decide

private lemma checkN4_330 : checkN4 330 = true := by decide

private lemma checkN4_390 : checkN4 390 = true := by decide

private lemma checkN5_1_30 : checkRange checkN5 1 30 = true := by decide

private lemma checkN5_31_60 : checkRange checkN5 31 30 = true := by decide

private lemma checkN5_61_90 : checkRange checkN5 61 30 = true := by decide

private lemma checkN5_91_120 : checkRange checkN5 91 30 = true := by decide

private lemma checkN5_121_150 : checkRange checkN5 121 30 = true := by decide

private lemma checkN5_151_180 : checkRange checkN5 151 30 = true := by decide

private lemma checkN5_181_210 : checkRange checkN5 181 30 = true := by decide

private lemma checkN5_211_230 : checkRange checkN5 211 20 = true := by decide

private lemma checkN5_330 : checkN5 330 = true := by decide

private lemma checkN5_390 : checkN5 390 = true := by decide

/-- `checkN4 N` succeeds for `1 ≤ N ≤ 230` and for `N = 330, 390`. -/
lemma checkN4_of_finite {N : ℕ} (hN : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390) :
    checkN4 N = true := by
  rcases hN with ⟨h1, h230⟩ | rfl | rfl
  · by_cases h30 : N ≤ 30
    · exact checkRange_sound checkN4_1_30 h1 (by omega)
    by_cases h60 : N ≤ 60
    · exact checkRange_sound checkN4_31_60 (by omega) (by omega)
    by_cases h90 : N ≤ 90
    · exact checkRange_sound checkN4_61_90 (by omega) (by omega)
    by_cases h120 : N ≤ 120
    · exact checkRange_sound checkN4_91_120 (by omega) (by omega)
    by_cases h150 : N ≤ 150
    · exact checkRange_sound checkN4_121_150 (by omega) (by omega)
    by_cases h180 : N ≤ 180
    · exact checkRange_sound checkN4_151_180 (by omega) (by omega)
    by_cases h210 : N ≤ 210
    · exact checkRange_sound checkN4_181_210 (by omega) (by omega)
    · exact checkRange_sound checkN4_211_230 (by omega) (by omega)
  · exact checkN4_330
  · exact checkN4_390

/-- `checkN5 N` succeeds for `1 ≤ N ≤ 230` and for `N = 330, 390`. -/
lemma checkN5_of_finite {N : ℕ} (hN : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390) :
    checkN5 N = true := by
  rcases hN with ⟨h1, h230⟩ | rfl | rfl
  · by_cases h30 : N ≤ 30
    · exact checkRange_sound checkN5_1_30 h1 (by omega)
    by_cases h60 : N ≤ 60
    · exact checkRange_sound checkN5_31_60 (by omega) (by omega)
    by_cases h90 : N ≤ 90
    · exact checkRange_sound checkN5_61_90 (by omega) (by omega)
    by_cases h120 : N ≤ 120
    · exact checkRange_sound checkN5_91_120 (by omega) (by omega)
    by_cases h150 : N ≤ 150
    · exact checkRange_sound checkN5_121_150 (by omega) (by omega)
    by_cases h180 : N ≤ 180
    · exact checkRange_sound checkN5_151_180 (by omega) (by omega)
    by_cases h210 : N ≤ 210
    · exact checkRange_sound checkN5_181_210 (by omega) (by omega)
    · exact checkRange_sound checkN5_211_230 (by omega) (by omega)
  · exact checkN5_330
  · exact checkN5_390

/-- The finite computation in the proof of Theorem 4.2.10, four term case. Let `1 ≤ N ≤ 230` or
`N = 330, 390`, let `(d, b)` be a reduced pair (`d ∣ N`, `d² ≤ N`, `b ≤ N/2`, `d ≤ gcd(b, N)`,
`gcd(d, gcd(b, N)) = 1`) and `β = ζ_N^d + ζ_N^{-d} + ζ_N^b + ζ_N^{-b}`. If `numRoots β = 4`, then
`4 cos(2π/7) ≤ house β` or `(N, d % N, b) ∈ survivors4`. -/
theorem finite_four_term_or_survivor {N d b : ℕ}
    (hN : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390)
    (hd_pos : 0 < d) (hdsq : d * d ≤ N) (hdvd : d ∣ N) (hb : b ≤ N / 2)
    (hdg : d ≤ Nat.gcd b N) (hcop : Nat.Coprime d (Nat.gcd b N))
    (hnum : numRoots (zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ +
      zeta N ^ b + (zeta N ^ b)⁻¹) = 4) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      (N, d % N, b) ∈ survivors4 := by
  have hNpos : 0 < N := by rcases hN with ⟨h1, _⟩ | rfl | rfl <;> omega
  have hd20 : d ≤ 20 := by rcases hN with ⟨_, _⟩ | rfl | rfl <;> nlinarith
  have hb256 : b < 256 := by rcases hN with ⟨_, _⟩ | rfl | rfl <;> omega
  have hcheck := checkD_sound (checkN4_of_finite hN) hd_pos hd20 hdsq hdvd hb hb256 hdg hcop
  unfold checkPair4 at hcheck
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with (hcol | hmem) | hhit
  · exfalso
    have hle := numRoots_le_three_of_isCollapse4 hNpos hcol
    omega
  · exact Or.inr (by simpa [List.contains_eq_mem] using hmem)
  · obtain ⟨k, hk, hcopk⟩ := anyUnitTree_sound hhit
    exact Or.inl (house_ge_of_circleHit4 hNpos hcopk hk)

/-- The finite computation in the proof of Theorem 4.2.10, five term case. Let `1 ≤ N ≤ 230` or
`N = 330, 390`, let `(d, b)` be a reduced pair (`d ∣ N`, `d² ≤ N`, `b ≤ N/2`, `d ≤ gcd(b, N)`,
`gcd(d, gcd(b, N)) = 1`) and `β = 1 + ζ_N^d + ζ_N^{-d} + ζ_N^b + ζ_N^{-b}`. If `numRoots β = 5`,
then `4 cos(2π/7) ≤ house β` or `(N, d % N, b) ∈ survivors5`. -/
theorem finite_five_term_or_survivor {N d b : ℕ}
    (hN : (1 ≤ N ∧ N ≤ 230) ∨ N = 330 ∨ N = 390)
    (hd_pos : 0 < d) (hdsq : d * d ≤ N) (hdvd : d ∣ N) (hb : b ≤ N / 2)
    (hdg : d ≤ Nat.gcd b N) (hcop : Nat.Coprime d (Nat.gcd b N))
    (hnum : numRoots (1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ +
      zeta N ^ b + (zeta N ^ b)⁻¹) = 5) :
    4 * Real.cos (2 * Real.pi / 7) ≤
      house (1 + zeta N ^ (d % N) + (zeta N ^ (d % N))⁻¹ + zeta N ^ b + (zeta N ^ b)⁻¹) ∨
      (N, d % N, b) ∈ survivors5 := by
  have hNpos : 0 < N := by rcases hN with ⟨h1, _⟩ | rfl | rfl <;> omega
  have hd20 : d ≤ 20 := by rcases hN with ⟨_, _⟩ | rfl | rfl <;> nlinarith
  have hb256 : b < 256 := by rcases hN with ⟨_, _⟩ | rfl | rfl <;> omega
  have hcheck := checkD_sound (checkN5_of_finite hN) hd_pos hd20 hdsq hdvd hb hb256 hdg hcop
  unfold checkPair5 at hcheck
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with (hcol | hmem) | hhit
  · exfalso
    have hle := numRoots_le_four_of_isCollapse5 hNpos hcol
    omega
  · exact Or.inr (by simpa [List.contains_eq_mem] using hmem)
  · obtain ⟨k, hk, hcopk⟩ := anyUnitTree_sound hhit
    exact Or.inl (house_ge_of_circleHit5 hNpos hcopk hk)

end Papers.arxiv_1004_0665
