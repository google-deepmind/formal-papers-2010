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

public import Papers.arxiv_1004_0665.Graph.Examples.ListPoly

/-!
# Certificate data for the three graph families of Example 10.1.9

This file contains the explicit data, and its verification by kernel `decide`, used to prove
Corollary 10.1.10 of Calegari, Morrison, Snyder (arXiv:1004.0665v2) for the graphs `Γ_{i,n}`,
`i = 1, 2, 3`. None of this data appears in the paper, which says only that the polynomials for
small `n` were enumerated explicitly. The base graphs have `7`, `6`, `8` vertices, and `Γ_{i,n}`
is `extendGraph Γ_i v m` with `n = |Γ_i| + m`.

## Main definitions

* `c1Coeffs`, `c2Coeffs`, `c3Coeffs` (and `c1RevCoeffs`, ...): the non-cyclotomic factors
  `C_i(u)`, `u = t ^ 2`, of the polynomials `A_i(t)` of Example 10.1.9, and their reversals.
* `q10Coeffs`, ..., `q33Coeffs`: the characteristic polynomials of `Γ_{i,n}` for the first four
  values of `n`, written as `x ^ (n % 2) * Q(x ^ 2)`.
* `orderCerts1`, `orderCerts2`, `orderCerts3`: triples `(N, p, r)` accepted by `checkOrderCert`,
  showing that no primitive `N`-th root of unity `u` satisfies `u ^ k * C_i(u) = C_i^rev(u)`.
* `henselEven1A`, ..., `henselOdd3D`: pairs `(k, p)` accepted by `checkHenselQBatch`, giving for
  each listed `n` a prime `p` that certifies that the squared spectral radius of `Γ_{i,n}` is not
  a cyclotomic integer.

## Main results

* `orderCerts1_valid`, `orderCerts2_valid`, `orderCerts3_valid`: the order certificates pass.
* `orderCerts1_cover_210`, ..., `orderCerts3_cover_small`: every order `N` in the finite set
  allowed by Mann's theorem is either one of the expected orders (`{1, 2, 3, 4, 8}`,
  `{1, 2, 3, 4, 6}`, `{1, 2, 3, 4, 6, 8}` for `i = 1, 2, 3`) or has a certificate.
* `henselEven1A_valid`, ..., `henselOdd3D_valid`: the Hensel batches pass.
* `cover_henselEven1A`, ..., `cover_henselOdd3D`: the batches cover every `n` with
  `7 ≤ n ≤ 116` and `n ∉ {7, 8, 10, 14}` for `i = 1`, every `n` with `6 ≤ n ≤ 106` and
  `n ∉ {6, 7, 8, 9, 11}` for `i = 2`, and every `n` with `9 ≤ n ≤ 149` for `i = 3`.
-/

public section

namespace Papers.arxiv_1004_0665

/-! ### Coefficient lists for `C_i` and for the first characteristic polynomials -/

/-- Coefficient list of `C_1(u) = u ^ 3 - u ^ 2 - u - 1`. -/
@[expose] def c1Coeffs : List ℤ := [-1, -1, -1, 1]
/-- Coefficient list of `C_1^rev(u) = u ^ 3 * C_1(u⁻¹) = -u ^ 3 - u ^ 2 - u + 1`. -/
@[expose] def c1RevCoeffs : List ℤ := [1, -1, -1, -1]

/-- Coefficient list of `C_2(u) = u ^ 3 - 2 * u ^ 2 - 1`. -/
@[expose] def c2Coeffs : List ℤ := [-1, 0, -2, 1]
/-- Coefficient list of `C_2^rev(u) = u ^ 3 * C_2(u⁻¹) = -u ^ 3 - 2 * u + 1`. -/
@[expose] def c2RevCoeffs : List ℤ := [1, -2, 0, -1]

/-- Coefficient list of `C_3(u) = u ^ 5 - 2 * u ^ 4 - u ^ 3 - u ^ 2 - 1`. -/
@[expose] def c3Coeffs : List ℤ := [-1, 0, -1, -1, -2, 1]
/-- Coefficient list of `C_3^rev(u) = u ^ 5 * C_3(u⁻¹) = -u ^ 5 - u ^ 3 - u ^ 2 - 2 * u + 1`. -/
@[expose] def c3RevCoeffs : List ℤ := [1, -2, -1, -1, 0, -1]

/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{1,7}`. -/
@[expose] def q10Coeffs : List ℤ := [-4, 10, -6, 1]
/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{1,8}`. -/
@[expose] def q11Coeffs : List ℤ := [0, -8, 14, -7, 1]
/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{1,9}`. -/
@[expose] def q12Coeffs : List ℤ := [4, -18, 20, -8, 1]
/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{1,10}`. -/
@[expose] def q13Coeffs : List ℤ := [0, 12, -32, 27, -9, 1]

/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{2,6}`. -/
@[expose] def q20Coeffs : List ℤ := [-4, 9, -6, 1]
/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{2,7}`. -/
@[expose] def q21Coeffs : List ℤ := [-7, 13, -7, 1]
/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{2,8}`. -/
@[expose] def q22Coeffs : List ℤ := [4, -16, 19, -8, 1]
/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{2,9}`. -/
@[expose] def q23Coeffs : List ℤ := [11, -29, 26, -9, 1]

/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{3,8}`. -/
@[expose] def q30Coeffs : List ℤ := [4, -16, 19, -8, 1]
/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{3,9}`. -/
@[expose] def q31Coeffs : List ℤ := [8, -25, 25, -9, 1]
/-- Coefficient list of `Q`, where `Q(x ^ 2)` is the characteristic polynomial of `Γ_{3,10}`. -/
@[expose] def q32Coeffs : List ℤ := [-4, 24, -44, 33, -10, 1]
/-- Coefficient list of `Q`, where `x * Q(x ^ 2)` is the characteristic polynomial of `Γ_{3,11}`. -/
@[expose] def q33Coeffs : List ℤ := [-12, 49, -69, 42, -11, 1]

/-! ### Certificates excluding unexpected orders of roots of unity -/

/-- Triples `(N, p, r)` for `checkOrderCert`, one for each candidate order `N ∉ {1, 2, 3, 4, 8}`
of a root of unity `u` with `u ^ k * C_1(u) = C_1^rev(u)`. -/
@[expose] def orderCerts1 : List (ℕ × ℕ × ℕ) := [
  (5, 11, 4), (6, 7, 3), (7, 29, 16), (9, 19, 4), (10, 31, 27),
  (12, 13, 2), (14, 29, 4), (15, 61, 16), (18, 37, 4), (20, 41, 36),
  (21, 43, 9), (28, 113, 81), (30, 61, 4), (35, 71, 4), (42, 127, 27),
  (45, 271, 64), (60, 181, 8), (63, 127, 9), (70, 281, 81), (84, 337, 227),
  (90, 181, 4), (105, 211, 4), (126, 379, 8), (140, 281, 9), (210, 1051, 1042),
  (315, 631, 9), (420, 2521, 1515), (630, 6301, 4251)
]

/-- Triples `(N, p, r)` for `checkOrderCert`, one for each candidate order `N ∉ {1, 2, 3, 4, 6}`
of a root of unity `u` with `u ^ k * C_2(u) = C_2^rev(u)`. -/
@[expose] def orderCerts2 : List (ℕ × ℕ × ℕ) := [
  (5, 11, 4), (7, 43, 21), (8, 17, 9), (9, 19, 4), (10, 11, 2),
  (12, 37, 8), (14, 29, 4), (15, 31, 9), (18, 37, 4), (20, 61, 8),
  (21, 211, 180), (28, 197, 128), (30, 151, 75), (35, 71, 4), (42, 211, 32),
  (45, 181, 16), (60, 181, 8), (63, 127, 9), (70, 211, 8), (84, 337, 227),
  (90, 271, 216), (105, 421, 16), (126, 631, 243), (140, 281, 9), (210, 421, 4),
  (315, 631, 9), (420, 2521, 1515), (630, 2521, 328)
]

/-- Triples `(N, p, r)` for `checkOrderCert`, one for each candidate order `N ∉ {1, 2, 3, 4, 6, 8}`
of a root of unity `u` with `u ^ k * C_3(u) = C_3^rev(u)`. -/
@[expose] def orderCerts3 : List (ℕ × ℕ × ℕ) := [
  (5, 11, 4), (7, 29, 16), (9, 37, 16), (10, 41, 25), (11, 23, 4),
  (12, 13, 2), (14, 43, 8), (15, 31, 9), (16, 97, 8), (18, 37, 4),
  (20, 61, 8), (21, 127, 94), (22, 67, 8), (24, 73, 52), (25, 151, 125),
  (28, 113, 81), (30, 151, 75), (33, 67, 4), (35, 211, 64), (40, 281, 220),
  (42, 127, 27), (44, 89, 9), (45, 181, 16), (50, 101, 4), (55, 661, 130),
  (56, 113, 9), (60, 181, 8), (63, 379, 64), (66, 199, 27), (70, 211, 8),
  (75, 751, 273), (77, 463, 64), (84, 337, 227), (88, 353, 81), (90, 181, 4),
  (99, 199, 4), (105, 211, 4), (110, 331, 27), (120, 601, 580), (126, 757, 64),
  (132, 661, 32), (140, 281, 9), (150, 601, 598), (154, 2003, 814), (165, 331, 9),
  (168, 2017, 928), (175, 701, 16), (198, 397, 25), (210, 421, 4), (220, 661, 8),
  (231, 2311, 1024), (264, 1321, 955), (275, 3301, 3281), (280, 2521, 1203), (308, 3389, 919),
  (315, 2521, 256), (330, 661, 4), (350, 701, 4), (385, 2311, 64), (420, 2521, 1515),
  (440, 1321, 876), (462, 2311, 243), (495, 2971, 770), (525, 4201, 256), (550, 3301, 442),
  (616, 7393, 1586), (630, 2521, 328), (660, 1321, 169), (693, 8317, 7194), (770, 2311, 27),
  (825, 3301, 81), (840, 2521, 2392), (924, 4621, 32), (990, 4951, 2825), (1050, 6301, 4442),
  (1155, 2311, 4), (1320, 5281, 2401), (1386, 4159, 27), (1540, 4621, 8), (1650, 9901, 64),
  (1848, 7393, 625), (1925, 3851, 4), (2310, 4621, 4), (3080, 18481, 3268), (3465, 34651, 1024),
  (3850, 11551, 27), (4620, 18481, 10080), (5775, 11551, 49), (6930, 34651, 32),
  (9240, 18481, 169), (11550, 34651, 8)
]

/-- Every triple in `orderCerts1` passes `checkOrderCert`. -/
theorem orderCerts1_valid :
    orderCerts1.all (fun (N, p, r) => checkOrderCert c1Coeffs c1RevCoeffs N p r) = true := by
  decide

/-- Every triple in `orderCerts2` passes `checkOrderCert`. -/
theorem orderCerts2_valid :
    orderCerts2.all (fun (N, p, r) => checkOrderCert c2Coeffs c2RevCoeffs N p r) = true := by
  decide

/-- Every triple in `orderCerts3` passes `checkOrderCert`. -/
theorem orderCerts3_valid :
    orderCerts3.all (fun (N, p, r) => checkOrderCert c3Coeffs c3RevCoeffs N p r) = true := by
  decide

/-- The 16 positive divisors of `210 = 2 * 3 * 5 * 7`. -/
@[expose] def divs210 : List ℕ :=
  [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

/-- The 32 positive divisors of `2310 = 2 * 3 * 5 * 7 * 11`. -/
@[expose] def divs2310 : List ℕ :=
  [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42,
   55, 66, 70, 77, 105, 110, 154, 165, 210, 231, 330, 385, 462, 770, 1155, 2310]

/-- Every `N = d₁ * d₂` with `d₁ ∣ 210` and `1 ≤ d₂ ≤ 3` lies in `{1, 2, 3, 4, 8}` or has a
certificate in `orderCerts1`. -/
theorem orderCerts1_cover_210 :
    (([1, 2, 3] : List ℕ).all fun d2 =>
      divs210.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 8].contains N) || (orderCerts1.any fun c => c.fst == N)) = true := by
  decide

/-- Every divisor `N` of an even `M ≤ 12` lies in `{1, 2, 3, 4, 8}` or has a
certificate in `orderCerts1`. -/
theorem orderCerts1_cover_small :
    (([2, 4, 6, 8, 10, 12] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 8].contains N) || (orderCerts1.any fun c => c.fst == N)) = true := by
  decide

/-- Every `N = d₁ * d₂` with `d₁ ∣ 210` and `1 ≤ d₂ ≤ 3` lies in `{1, 2, 3, 4, 6}` or has a
certificate in `orderCerts2`. -/
theorem orderCerts2_cover_210 :
    (([1, 2, 3] : List ℕ).all fun d2 =>
      divs210.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 6].contains N) || (orderCerts2.any fun c => c.fst == N)) = true := by
  decide

/-- Every divisor `N` of an even `M ≤ 12` lies in `{1, 2, 3, 4, 6}` or has a
certificate in `orderCerts2`. -/
theorem orderCerts2_cover_small :
    (([2, 4, 6, 8, 10, 12] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 6].contains N) || (orderCerts2.any fun c => c.fst == N)) = true := by
  decide

/-- Every `N = d₁ * d₂` with `d₁ ∣ 2310` and `1 ≤ d₂ ≤ 5` lies in `{1, 2, 3, 4, 6, 8}` or has a
certificate in `orderCerts3`. -/
theorem orderCerts3_cover_2310 :
    (([1, 2, 3, 4, 5] : List ℕ).all fun d2 =>
      divs2310.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 6, 8].contains N) || (orderCerts3.any fun c => c.fst == N)) = true := by
  decide

/-- Every divisor `N` of an even `M ≤ 20` lies in `{1, 2, 3, 4, 6, 8}` or has a
certificate in `orderCerts3`. -/
theorem orderCerts3_cover_small :
    (([2, 4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 6, 8].contains N) || (orderCerts3.any fun c => c.fst == N)) = true := by
  decide

/-! ### Hensel primes for small `n`

Each batch is a list of pairs `(k, p)`. In an `Even` batch for `Γ_i` the pair refers to
`m = 2 * k`, and in an `Odd` batch to `m = 1 + 2 * k`, where `n = |Γ_i| + m`. -/

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 7 + 2 * k`, `1 ≤ k ≤ 20`. -/
@[expose] def henselEven1A : List (ℕ × ℕ) :=
  [(1, 5), (2, 11), (3, 5), (4, 5), (5, 3), (6, 11), (7, 11), (8, 2), (9, 11), (10, 5),
   (11, 5), (12, 11), (13, 5), (14, 3), (15, 11), (16, 5), (17, 7), (18, 5), (19, 5), (20, 2)]

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 7 + 2 * k`, `21 ≤ k ≤ 40`. -/
@[expose] def henselEven1B : List (ℕ × ℕ) :=
  [(21, 11), (22, 11), (23, 3), (24, 17), (25, 5), (26, 5), (27, 11), (28, 5), (29, 11), (30, 23),
   (31, 5), (32, 2), (33, 5), (34, 5), (35, 13), (36, 7), (37, 11), (38, 5), (39, 7), (40, 5)]

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 7 + 2 * k`, `41 ≤ k ≤ 54`. -/
@[expose] def henselEven1C : List (ℕ × ℕ) :=
  [(41, 3), (42, 11), (43, 5), (44, 2), (45, 11), (46, 5), (47, 11), (48, 5), (49, 5), (50, 3),
   (51, 11), (52, 11), (53, 5), (54, 13)]

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 8 + 2 * k`, `k = 2` and `4 ≤ k ≤ 22`. -/
@[expose] def henselOdd1A : List (ℕ × ℕ) :=
  [(2, 2), (4, 2), (5, 5), (6, 2), (7, 3), (8, 2), (9, 3), (10, 2), (11, 11), (12, 2),
   (13, 5), (14, 2), (15, 5), (16, 2), (17, 13), (18, 2), (19, 3), (20, 2), (21, 7), (22, 2)]

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 8 + 2 * k`, `23 ≤ k ≤ 42`. -/
@[expose] def henselOdd1B : List (ℕ × ℕ) :=
  [(23, 5), (24, 2), (25, 3), (26, 2), (27, 3), (28, 2), (29, 13), (30, 2), (31, 11), (32, 2),
   (33, 5), (34, 2), (35, 5), (36, 2), (37, 3), (38, 2), (39, 13), (40, 2), (41, 17), (42, 2)]

/-- Pairs `(k, p)` for `Γ_{1,n}` with `n = 8 + 2 * k`, `43 ≤ k ≤ 54`. -/
@[expose] def henselOdd1C : List (ℕ × ℕ) :=
  [(43, 3), (44, 2), (45, 3), (46, 2), (47, 7), (48, 2), (49, 7), (50, 2), (51, 17), (52, 2),
   (53, 5), (54, 2)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 6 + 2 * k`, `2 ≤ k ≤ 21`. -/
@[expose] def henselEven2A : List (ℕ × ℕ) :=
  [(2, 7), (3, 3), (4, 2), (5, 5), (6, 2), (7, 5), (8, 11), (9, 2), (10, 2), (11, 7),
   (12, 2), (13, 2), (14, 7), (15, 3), (16, 2), (17, 5), (18, 2), (19, 11), (20, 5), (21, 2)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 6 + 2 * k`, `22 ≤ k ≤ 41`. -/
@[expose] def henselEven2B : List (ℕ × ℕ) :=
  [(22, 2), (23, 11), (24, 2), (25, 2), (26, 13), (27, 3), (28, 2), (29, 13), (30, 2), (31, 17),
   (32, 17), (33, 2), (34, 2), (35, 5), (36, 2), (37, 2), (38, 7), (39, 3), (40, 2), (41, 11)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 6 + 2 * k`, `42 ≤ k ≤ 50`. -/
@[expose] def henselEven2C : List (ℕ × ℕ) :=
  [(42, 2), (43, 11), (44, 11), (45, 2), (46, 2), (47, 5), (48, 2), (49, 2), (50, 5)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 7 + 2 * k`, `3 ≤ k ≤ 22`. -/
@[expose] def henselOdd2A : List (ℕ × ℕ) :=
  [(3, 7), (4, 3), (5, 11), (6, 13), (7, 5), (8, 7), (9, 17), (10, 7), (11, 13), (12, 5),
   (13, 3), (14, 7), (15, 23), (16, 7), (17, 5), (18, 13), (19, 11), (20, 7), (21, 7), (22, 3)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 7 + 2 * k`, `23 ≤ k ≤ 42`. -/
@[expose] def henselOdd2B : List (ℕ × ℕ) :=
  [(23, 11), (24, 7), (25, 11), (26, 13), (27, 5), (28, 7), (29, 29), (30, 31), (31, 3), (32, 5),
   (33, 17), (34, 7), (35, 7), (36, 7), (37, 5), (38, 7), (39, 23), (40, 3), (41, 31), (42, 5)]

/-- Pairs `(k, p)` for `Γ_{2,n}` with `n = 7 + 2 * k`, `43 ≤ k ≤ 49`. -/
@[expose] def henselOdd2C : List (ℕ × ℕ) :=
  [(43, 11), (44, 7), (45, 7), (46, 13), (47, 5), (48, 7), (49, 3)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 8 + 2 * k`, `1 ≤ k ≤ 20`. -/
@[expose] def henselEven3A : List (ℕ × ℕ) :=
  [(1, 5), (2, 5), (3, 7), (4, 2), (5, 11), (6, 2), (7, 5), (8, 5), (9, 11), (10, 2),
   (11, 19), (12, 2), (13, 3), (14, 17), (15, 7), (16, 2), (17, 5), (18, 2), (19, 13), (20, 11)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 8 + 2 * k`, `21 ≤ k ≤ 40`. -/
@[expose] def henselEven3B : List (ℕ × ℕ) :=
  [(21, 11), (22, 2), (23, 13), (24, 2), (25, 17), (26, 7), (27, 5), (28, 2), (29, 13), (30, 2),
   (31, 3), (32, 5), (33, 11), (34, 2), (35, 13), (36, 2), (37, 5), (38, 5), (39, 23), (40, 2)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 8 + 2 * k`, `41 ≤ k ≤ 60`. -/
@[expose] def henselEven3C : List (ℕ × ℕ) :=
  [(41, 17), (42, 2), (43, 7), (44, 23), (45, 7), (46, 2), (47, 5), (48, 2), (49, 3), (50, 13),
   (51, 11), (52, 2), (53, 37), (54, 2), (55, 7), (56, 13), (57, 5), (58, 2), (59, 7), (60, 2)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 8 + 2 * k`, `61 ≤ k ≤ 70`. -/
@[expose] def henselEven3D : List (ℕ × ℕ) :=
  [(61, 5), (62, 5), (63, 11), (64, 2), (65, 13), (66, 2), (67, 3), (68, 5), (69, 11), (70, 2)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 9 + 2 * k`, `0 ≤ k ≤ 19`. -/
@[expose] def henselOdd3A : List (ℕ × ℕ) :=
  [(0, 11), (1, 2), (2, 2), (3, 5), (4, 2), (5, 2), (6, 7), (7, 2), (8, 2), (9, 5),
   (10, 2), (11, 2), (12, 7), (13, 2), (14, 2), (15, 11), (16, 2), (17, 2), (18, 5), (19, 2)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 9 + 2 * k`, `20 ≤ k ≤ 39`. -/
@[expose] def henselOdd3B : List (ℕ × ℕ) :=
  [(20, 2), (21, 11), (22, 2), (23, 2), (24, 5), (25, 2), (26, 2), (27, 7), (28, 2), (29, 2),
   (30, 11), (31, 2), (32, 2), (33, 5), (34, 2), (35, 2), (36, 19), (37, 2), (38, 2), (39, 5)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 9 + 2 * k`, `40 ≤ k ≤ 59`. -/
@[expose] def henselOdd3C : List (ℕ × ℕ) :=
  [(40, 2), (41, 2), (42, 11), (43, 2), (44, 2), (45, 11), (46, 2), (47, 2), (48, 5), (49, 2),
   (50, 2), (51, 13), (52, 2), (53, 2), (54, 5), (55, 2), (56, 2), (57, 11), (58, 2), (59, 2)]

/-- Pairs `(k, p)` for `Γ_{3,n}` with `n = 9 + 2 * k`, `60 ≤ k ≤ 70`. -/
@[expose] def henselOdd3D : List (ℕ × ℕ) :=
  [(60, 11), (61, 2), (62, 2), (63, 5), (64, 2), (65, 2), (66, 13), (67, 2), (68, 2), (69, 5),
   (70, 2)]

/-- The batch `henselEven1A` passes `checkHenselQBatch`. -/
theorem henselEven1A_valid : checkHenselQBatch q10Coeffs q12Coeffs 1 henselEven1A = true := by
  decide +kernel

/-- The batch `henselEven1B` passes `checkHenselQBatch`. -/
theorem henselEven1B_valid : checkHenselQBatch q10Coeffs q12Coeffs 21 henselEven1B = true := by
  decide +kernel

/-- The batch `henselEven1C` passes `checkHenselQBatch`. -/
theorem henselEven1C_valid : checkHenselQBatch q10Coeffs q12Coeffs 41 henselEven1C = true := by
  decide +kernel

/-- The batch `henselOdd1A` passes `checkHenselQBatch`. -/
theorem henselOdd1A_valid : checkHenselQBatch q11Coeffs q13Coeffs 2 henselOdd1A = true := by
  decide +kernel

/-- The batch `henselOdd1B` passes `checkHenselQBatch`. -/
theorem henselOdd1B_valid : checkHenselQBatch q11Coeffs q13Coeffs 23 henselOdd1B = true := by
  decide +kernel

/-- The batch `henselOdd1C` passes `checkHenselQBatch`. -/
theorem henselOdd1C_valid : checkHenselQBatch q11Coeffs q13Coeffs 43 henselOdd1C = true := by
  decide +kernel

/-- The batch `henselEven2A` passes `checkHenselQBatch`. -/
theorem henselEven2A_valid : checkHenselQBatch q20Coeffs q22Coeffs 2 henselEven2A = true := by
  decide +kernel

/-- The batch `henselEven2B` passes `checkHenselQBatch`. -/
theorem henselEven2B_valid : checkHenselQBatch q20Coeffs q22Coeffs 22 henselEven2B = true := by
  decide +kernel

/-- The batch `henselEven2C` passes `checkHenselQBatch`. -/
theorem henselEven2C_valid : checkHenselQBatch q20Coeffs q22Coeffs 42 henselEven2C = true := by
  decide +kernel

/-- The batch `henselOdd2A` passes `checkHenselQBatch`. -/
theorem henselOdd2A_valid : checkHenselQBatch q21Coeffs q23Coeffs 3 henselOdd2A = true := by
  decide +kernel

/-- The batch `henselOdd2B` passes `checkHenselQBatch`. -/
theorem henselOdd2B_valid : checkHenselQBatch q21Coeffs q23Coeffs 23 henselOdd2B = true := by
  decide +kernel

/-- The batch `henselOdd2C` passes `checkHenselQBatch`. -/
theorem henselOdd2C_valid : checkHenselQBatch q21Coeffs q23Coeffs 43 henselOdd2C = true := by
  decide +kernel

/-- The batch `henselEven3A` passes `checkHenselQBatch`. -/
theorem henselEven3A_valid : checkHenselQBatch q30Coeffs q32Coeffs 1 henselEven3A = true := by
  decide +kernel

/-- The batch `henselEven3B` passes `checkHenselQBatch`. -/
theorem henselEven3B_valid : checkHenselQBatch q30Coeffs q32Coeffs 21 henselEven3B = true := by
  decide +kernel

/-- The batch `henselEven3C` passes `checkHenselQBatch`. -/
theorem henselEven3C_valid : checkHenselQBatch q30Coeffs q32Coeffs 41 henselEven3C = true := by
  decide +kernel

/-- The batch `henselEven3D` passes `checkHenselQBatch`. -/
theorem henselEven3D_valid : checkHenselQBatch q30Coeffs q32Coeffs 61 henselEven3D = true := by
  decide +kernel

/-- The batch `henselOdd3A` passes `checkHenselQBatch`. -/
theorem henselOdd3A_valid : checkHenselQBatch q31Coeffs q33Coeffs 0 henselOdd3A = true := by
  decide +kernel

/-- The batch `henselOdd3B` passes `checkHenselQBatch`. -/
theorem henselOdd3B_valid : checkHenselQBatch q31Coeffs q33Coeffs 20 henselOdd3B = true := by
  decide +kernel

/-- The batch `henselOdd3C` passes `checkHenselQBatch`. -/
theorem henselOdd3C_valid : checkHenselQBatch q31Coeffs q33Coeffs 40 henselOdd3C = true := by
  decide +kernel

/-- The batch `henselOdd3D` passes `checkHenselQBatch`. -/
theorem henselOdd3D_valid : checkHenselQBatch q31Coeffs q33Coeffs 60 henselOdd3D = true := by
  decide +kernel

/-! ### Primality and coverage of the Hensel batches -/

/-- The twelve numbers `2, 3, ..., 37` used as moduli in the Hensel batches are prime. -/
theorem smallPrimes_prime (p : ℕ)
    (hp : p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ)) : p.Prime := by
  fin_cases hp <;> decide

/-- Boolean test for membership in the list of primes up to `37`. -/
@[expose] def isSmallPrime (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].contains p

/-- Every modulus `p` appearing in a Hensel batch is a prime up to `37`. -/
theorem allBatches_primes :
    ([henselEven1A, henselEven1B, henselEven1C, henselOdd1A, henselOdd1B, henselOdd1C,
      henselEven2A, henselEven2B, henselEven2C, henselOdd2A, henselOdd2B, henselOdd2C,
      henselEven3A, henselEven3B, henselEven3C, henselEven3D,
      henselOdd3A, henselOdd3B, henselOdd3C, henselOdd3D].all fun l =>
        l.all fun kp => isSmallPrime kp.snd) = true := by
  decide

/-- Returns `lo + j`, where `j` is the length of the longest prefix of the list whose first
components are `lo, lo + 1, ..., lo + j - 1`. -/
@[expose] def checkConsecK (lo : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => lo
  | (k, _) :: rest => if k == lo then checkConsecK (lo + 1) rest else lo

/-- If `checkConsecK lo l = hi`, then every `k` with `lo ≤ k < hi` occurs in `l`. -/
lemma mem_of_checkConsecK {lo hi k : ℕ} {l : List (ℕ × ℕ)}
    (h : checkConsecK lo l = hi) (hlo : lo ≤ k) (hhi : k < hi) :
    ∃ p : ℕ, (k, p) ∈ l := by
  induction l generalizing lo with
  | nil =>
    simp only [checkConsecK] at h
    omega
  | cons hd rest ih =>
    rcases hd with ⟨k0, p0⟩
    simp only [checkConsecK] at h
    by_cases heq : k0 = lo
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      by_cases hk : k = k0
      · subst hk; exact ⟨p0, List.mem_cons_self⟩
      · obtain ⟨p, hp⟩ := ih h (by omega)
        exact ⟨p, List.mem_cons_of_mem _ hp⟩
    · have hne : (k0 == lo) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      omega

/-- `henselEven1A` contains every `k` with `1 ≤ k < 21`. -/
theorem cover_henselEven1A : checkConsecK 1 henselEven1A = 21 := by decide

/-- `henselEven1B` contains every `k` with `21 ≤ k < 41`. -/
theorem cover_henselEven1B : checkConsecK 21 henselEven1B = 41 := by decide

/-- `henselEven1C` contains every `k` with `41 ≤ k < 55`. -/
theorem cover_henselEven1C : checkConsecK 41 henselEven1C = 55 := by decide

/-- `henselOdd1A` contains every `k < 23` other than `0, 1, 3` (which are `n = 8, 10, 14`). -/
theorem cover_henselOdd1A :
    ((List.range 23).all fun k =>
      ([0, 1, 3].contains k) || (henselOdd1A.any fun kp => kp.fst == k)) = true := by decide

/-- `henselOdd1B` contains every `k` with `23 ≤ k < 43`. -/
theorem cover_henselOdd1B : checkConsecK 23 henselOdd1B = 43 := by decide

/-- `henselOdd1C` contains every `k` with `43 ≤ k < 55`. -/
theorem cover_henselOdd1C : checkConsecK 43 henselOdd1C = 55 := by decide

/-- `henselEven2A` contains every `k` with `2 ≤ k < 22`. -/
theorem cover_henselEven2A : checkConsecK 2 henselEven2A = 22 := by decide

/-- `henselEven2B` contains every `k` with `22 ≤ k < 42`. -/
theorem cover_henselEven2B : checkConsecK 22 henselEven2B = 42 := by decide

/-- `henselEven2C` contains every `k` with `42 ≤ k < 51`. -/
theorem cover_henselEven2C : checkConsecK 42 henselEven2C = 51 := by decide

/-- `henselOdd2A` contains every `k` with `3 ≤ k < 23`. -/
theorem cover_henselOdd2A : checkConsecK 3 henselOdd2A = 23 := by decide

/-- `henselOdd2B` contains every `k` with `23 ≤ k < 43`. -/
theorem cover_henselOdd2B : checkConsecK 23 henselOdd2B = 43 := by decide

/-- `henselOdd2C` contains every `k` with `43 ≤ k < 50`. -/
theorem cover_henselOdd2C : checkConsecK 43 henselOdd2C = 50 := by decide

/-- `henselEven3A` contains every `k` with `1 ≤ k < 21`. -/
theorem cover_henselEven3A : checkConsecK 1 henselEven3A = 21 := by decide

/-- `henselEven3B` contains every `k` with `21 ≤ k < 41`. -/
theorem cover_henselEven3B : checkConsecK 21 henselEven3B = 41 := by decide

/-- `henselEven3C` contains every `k` with `41 ≤ k < 61`. -/
theorem cover_henselEven3C : checkConsecK 41 henselEven3C = 61 := by decide

/-- `henselEven3D` contains every `k` with `61 ≤ k < 71`. -/
theorem cover_henselEven3D : checkConsecK 61 henselEven3D = 71 := by decide

/-- `henselOdd3A` contains every `k` with `0 ≤ k < 20`. -/
theorem cover_henselOdd3A : checkConsecK 0 henselOdd3A = 20 := by decide

/-- `henselOdd3B` contains every `k` with `20 ≤ k < 40`. -/
theorem cover_henselOdd3B : checkConsecK 20 henselOdd3B = 40 := by decide

/-- `henselOdd3C` contains every `k` with `40 ≤ k < 60`. -/
theorem cover_henselOdd3C : checkConsecK 40 henselOdd3C = 60 := by decide

/-- `henselOdd3D` contains every `k` with `60 ≤ k < 71`. -/
theorem cover_henselOdd3D : checkConsecK 60 henselOdd3D = 71 := by decide

end Papers.arxiv_1004_0665
