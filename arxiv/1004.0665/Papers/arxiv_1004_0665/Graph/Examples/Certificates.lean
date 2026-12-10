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
# Section 10: Verified Modular Order & Hensel Certificates for Example 10.1.9

This module holds the finite modular cyclotomic-order refutation certificates and small-`n` Hensel
prime certificates for the three graph families $\Gamma_{1,n}$, $\Gamma_{2,n}$, $\Gamma_{3,n}$
of Example 10.1.9 / Corollary 10.1.10 (Calegari–Morrison–Snyder, arXiv:1004.0665v2), verified
entirely in the Lean kernel (`decide`, zero `native_decide`).
-/

public section

namespace Papers.arxiv_1004_0665

/-! ### 1. Coefficient Lists for $C_1, C_2, C_3$ and Initial $Q_{i, 0..3}$ Polynomials -/

/-- Coefficient list of $C_1(u) = u^3 - u^2 - u - 1$. -/
@[expose] def c1Coeffs : List ℤ := [-1, -1, -1, 1]
/-- Reversed coefficient list of $C_1^{\mathrm{rev}}(u)$. -/
@[expose] def c1RevCoeffs : List ℤ := [1, -1, -1, -1]

/-- Coefficient list of $C_2(u) = u^3 - 2u^2 - 1$. -/
@[expose] def c2Coeffs : List ℤ := [-1, 0, -2, 1]
/-- Reversed coefficient list of $C_2^{\mathrm{rev}}(u)$. -/
@[expose] def c2RevCoeffs : List ℤ := [1, -2, 0, -1]

/-- Coefficient list of $C_3(u) = u^5 - 2u^4 - u^3 - u^2 - 1$. -/
@[expose] def c3Coeffs : List ℤ := [-1, 0, -1, -1, -2, 1]
/-- Reversed coefficient list of $C_3^{\mathrm{rev}}(u)$. -/
@[expose] def c3RevCoeffs : List ℤ := [1, -2, -1, -1, 0, -1]

/-- Initial even $Q$-polynomial coefficients $Q_{1,0}$ for $\Gamma_{1,7}$. -/
@[expose] def q10Coeffs : List ℤ := [-4, 10, -6, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{1,1}$ for $\Gamma_{1,8}$. -/
@[expose] def q11Coeffs : List ℤ := [0, -8, 14, -7, 1]
/-- Initial even $Q$-polynomial coefficients $Q_{1,2}$ for $\Gamma_{1,9}$. -/
@[expose] def q12Coeffs : List ℤ := [4, -18, 20, -8, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{1,3}$ for $\Gamma_{1,10}$. -/
@[expose] def q13Coeffs : List ℤ := [0, 12, -32, 27, -9, 1]

/-- Initial even $Q$-polynomial coefficients $Q_{2,0}$ for $\Gamma_{2,6}$. -/
@[expose] def q20Coeffs : List ℤ := [-4, 9, -6, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{2,1}$ for $\Gamma_{2,7}$. -/
@[expose] def q21Coeffs : List ℤ := [-7, 13, -7, 1]
/-- Initial even $Q$-polynomial coefficients $Q_{2,2}$ for $\Gamma_{2,8}$. -/
@[expose] def q22Coeffs : List ℤ := [4, -16, 19, -8, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{2,3}$ for $\Gamma_{2,9}$. -/
@[expose] def q23Coeffs : List ℤ := [11, -29, 26, -9, 1]

/-- Initial even $Q$-polynomial coefficients $Q_{3,0}$ for $\Gamma_{3,8}$. -/
@[expose] def q30Coeffs : List ℤ := [4, -16, 19, -8, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{3,1}$ for $\Gamma_{3,9}$. -/
@[expose] def q31Coeffs : List ℤ := [8, -25, 25, -9, 1]
/-- Initial even $Q$-polynomial coefficients $Q_{3,2}$ for $\Gamma_{3,10}$. -/
@[expose] def q32Coeffs : List ℤ := [-4, 24, -44, 33, -10, 1]
/-- Initial odd $Q$-polynomial coefficients $Q_{3,3}$ for $\Gamma_{3,11}$. -/
@[expose] def q33Coeffs : List ℤ := [-12, 49, -69, 42, -11, 1]

/-! ### 2. Modular Cyclotomic-Order Refutation Certificates -/

/-- `(N, p, r)` certificates ruling out all candidate orders `N ∉ {1, 2, 3, 4, 8}` for `C_1`. -/
@[expose] def orderCerts1 : List (ℕ × ℕ × ℕ) := [
  (5, 11, 4), (6, 7, 3), (7, 29, 16), (9, 19, 4), (10, 31, 27),
  (12, 13, 2), (14, 29, 4), (15, 61, 16), (18, 37, 4), (20, 41, 36),
  (21, 43, 9), (28, 113, 81), (30, 61, 4), (35, 71, 4), (42, 127, 27),
  (45, 271, 64), (60, 181, 8), (63, 127, 9), (70, 281, 81), (84, 337, 227),
  (90, 181, 4), (105, 211, 4), (126, 379, 8), (140, 281, 9), (210, 1051, 1042),
  (315, 631, 9), (420, 2521, 1515), (630, 6301, 4251)
]

/-- `(N, p, r)` certificates ruling out all candidate orders `N ∉ {1, 2, 3, 4, 6}` for `C_2`. -/
@[expose] def orderCerts2 : List (ℕ × ℕ × ℕ) := [
  (5, 11, 4), (7, 43, 21), (8, 17, 9), (9, 19, 4), (10, 11, 2),
  (12, 37, 8), (14, 29, 4), (15, 31, 9), (18, 37, 4), (20, 61, 8),
  (21, 211, 180), (28, 197, 128), (30, 151, 75), (35, 71, 4), (42, 211, 32),
  (45, 181, 16), (60, 181, 8), (63, 127, 9), (70, 211, 8), (84, 337, 227),
  (90, 271, 216), (105, 421, 16), (126, 631, 243), (140, 281, 9), (210, 421, 4),
  (315, 631, 9), (420, 2521, 1515), (630, 2521, 328)
]

/-- `(N, p, r)` certificates ruling out all candidate orders `N ∉ {1, 2, 3, 4, 6, 8}` for `C_3`. -/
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

theorem orderCerts1_valid :
    orderCerts1.all (fun (N, p, r) => checkOrderCert c1Coeffs c1RevCoeffs N p r) = true := by
  decide

theorem orderCerts2_valid :
    orderCerts2.all (fun (N, p, r) => checkOrderCert c2Coeffs c2RevCoeffs N p r) = true := by
  decide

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

theorem orderCerts1_cover_210 :
    (([1, 2, 3] : List ℕ).all fun d2 =>
      divs210.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 8].contains N) || (orderCerts1.any fun c => c.fst == N)) = true := by
  decide

theorem orderCerts1_cover_small :
    (([2, 4, 6, 8, 10, 12] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 8].contains N) || (orderCerts1.any fun c => c.fst == N)) = true := by
  decide

theorem orderCerts2_cover_210 :
    (([1, 2, 3] : List ℕ).all fun d2 =>
      divs210.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 6].contains N) || (orderCerts2.any fun c => c.fst == N)) = true := by
  decide

theorem orderCerts2_cover_small :
    (([2, 4, 6, 8, 10, 12] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 6].contains N) || (orderCerts2.any fun c => c.fst == N)) = true := by
  decide

theorem orderCerts3_cover_2310 :
    (([1, 2, 3, 4, 5] : List ℕ).all fun d2 =>
      divs2310.all fun d1 =>
        let N := d1 * d2
        ([1, 2, 3, 4, 6, 8].contains N) || (orderCerts3.any fun c => c.fst == N)) = true := by
  decide

theorem orderCerts3_cover_small :
    (([2, 4, 6, 8, 10, 12, 14, 16, 18, 20] : List ℕ).all fun M =>
      ((List.range (M + 1)).filter (fun N => 0 < N && M % N == 0)).all fun N =>
        ([1, 2, 3, 4, 6, 8].contains N) || (orderCerts3.any fun c => c.fst == N)) = true := by
  decide

/-! ### 3. Even/Odd Batched Small-`m` Hensel Prime Certificates -/

/-- Hensel prime batch `henselEven1A` for $\Gamma_{1,n}$. -/
@[expose] def henselEven1A : List (ℕ × ℕ) :=
  [(1, 5), (2, 11), (3, 5), (4, 5), (5, 3), (6, 11), (7, 11), (8, 2), (9, 11), (10, 5),
   (11, 5), (12, 11), (13, 5), (14, 3), (15, 11), (16, 5), (17, 7), (18, 5), (19, 5), (20, 2)]

/-- Hensel prime batch `henselEven1B` for $\Gamma_{1,n}$. -/
@[expose] def henselEven1B : List (ℕ × ℕ) :=
  [(21, 11), (22, 11), (23, 3), (24, 17), (25, 5), (26, 5), (27, 11), (28, 5), (29, 11), (30, 23),
   (31, 5), (32, 2), (33, 5), (34, 5), (35, 13), (36, 7), (37, 11), (38, 5), (39, 7), (40, 5)]

/-- Hensel prime batch `henselEven1C` for $\Gamma_{1,n}$. -/
@[expose] def henselEven1C : List (ℕ × ℕ) :=
  [(41, 3), (42, 11), (43, 5), (44, 2), (45, 11), (46, 5), (47, 11), (48, 5), (49, 5), (50, 3),
   (51, 11), (52, 11), (53, 5), (54, 13)]

/-- Hensel prime batch `henselOdd1A` for $\Gamma_{1,n}$. -/
@[expose] def henselOdd1A : List (ℕ × ℕ) :=
  [(2, 2), (4, 2), (5, 5), (6, 2), (7, 3), (8, 2), (9, 3), (10, 2), (11, 11), (12, 2),
   (13, 5), (14, 2), (15, 5), (16, 2), (17, 13), (18, 2), (19, 3), (20, 2), (21, 7), (22, 2)]

/-- Hensel prime batch `henselOdd1B` for $\Gamma_{1,n}$. -/
@[expose] def henselOdd1B : List (ℕ × ℕ) :=
  [(23, 5), (24, 2), (25, 3), (26, 2), (27, 3), (28, 2), (29, 13), (30, 2), (31, 11), (32, 2),
   (33, 5), (34, 2), (35, 5), (36, 2), (37, 3), (38, 2), (39, 13), (40, 2), (41, 17), (42, 2)]

/-- Hensel prime batch `henselOdd1C` for $\Gamma_{1,n}$. -/
@[expose] def henselOdd1C : List (ℕ × ℕ) :=
  [(43, 3), (44, 2), (45, 3), (46, 2), (47, 7), (48, 2), (49, 7), (50, 2), (51, 17), (52, 2),
   (53, 5), (54, 2)]

/-- Hensel prime batch `henselEven2A` for $\Gamma_{2,n}$. -/
@[expose] def henselEven2A : List (ℕ × ℕ) :=
  [(2, 7), (3, 3), (4, 2), (5, 5), (6, 2), (7, 5), (8, 11), (9, 2), (10, 2), (11, 7),
   (12, 2), (13, 2), (14, 7), (15, 3), (16, 2), (17, 5), (18, 2), (19, 11), (20, 5), (21, 2)]

/-- Hensel prime batch `henselEven2B` for $\Gamma_{2,n}$. -/
@[expose] def henselEven2B : List (ℕ × ℕ) :=
  [(22, 2), (23, 11), (24, 2), (25, 2), (26, 13), (27, 3), (28, 2), (29, 13), (30, 2), (31, 17),
   (32, 17), (33, 2), (34, 2), (35, 5), (36, 2), (37, 2), (38, 7), (39, 3), (40, 2), (41, 11)]

/-- Hensel prime batch `henselEven2C` for $\Gamma_{2,n}$. -/
@[expose] def henselEven2C : List (ℕ × ℕ) :=
  [(42, 2), (43, 11), (44, 11), (45, 2), (46, 2), (47, 5), (48, 2), (49, 2), (50, 5)]

/-- Hensel prime batch `henselOdd2A` for $\Gamma_{2,n}$. -/
@[expose] def henselOdd2A : List (ℕ × ℕ) :=
  [(3, 7), (4, 3), (5, 11), (6, 13), (7, 5), (8, 7), (9, 17), (10, 7), (11, 13), (12, 5),
   (13, 3), (14, 7), (15, 23), (16, 7), (17, 5), (18, 13), (19, 11), (20, 7), (21, 7), (22, 3)]

/-- Hensel prime batch `henselOdd2B` for $\Gamma_{2,n}$. -/
@[expose] def henselOdd2B : List (ℕ × ℕ) :=
  [(23, 11), (24, 7), (25, 11), (26, 13), (27, 5), (28, 7), (29, 29), (30, 31), (31, 3), (32, 5),
   (33, 17), (34, 7), (35, 7), (36, 7), (37, 5), (38, 7), (39, 23), (40, 3), (41, 31), (42, 5)]

/-- Hensel prime batch `henselOdd2C` for $\Gamma_{2,n}$. -/
@[expose] def henselOdd2C : List (ℕ × ℕ) :=
  [(43, 11), (44, 7), (45, 7), (46, 13), (47, 5), (48, 7), (49, 3)]

/-- Hensel prime batch `henselEven3A` for $\Gamma_{3,n}$. -/
@[expose] def henselEven3A : List (ℕ × ℕ) :=
  [(1, 5), (2, 5), (3, 7), (4, 2), (5, 11), (6, 2), (7, 5), (8, 5), (9, 11), (10, 2),
   (11, 19), (12, 2), (13, 3), (14, 17), (15, 7), (16, 2), (17, 5), (18, 2), (19, 13), (20, 11)]

/-- Hensel prime batch `henselEven3B` for $\Gamma_{3,n}$. -/
@[expose] def henselEven3B : List (ℕ × ℕ) :=
  [(21, 11), (22, 2), (23, 13), (24, 2), (25, 17), (26, 7), (27, 5), (28, 2), (29, 13), (30, 2),
   (31, 3), (32, 5), (33, 11), (34, 2), (35, 13), (36, 2), (37, 5), (38, 5), (39, 23), (40, 2)]

/-- Hensel prime batch `henselEven3C` for $\Gamma_{3,n}$. -/
@[expose] def henselEven3C : List (ℕ × ℕ) :=
  [(41, 17), (42, 2), (43, 7), (44, 23), (45, 7), (46, 2), (47, 5), (48, 2), (49, 3), (50, 13),
   (51, 11), (52, 2), (53, 37), (54, 2), (55, 7), (56, 13), (57, 5), (58, 2), (59, 7), (60, 2)]

/-- Hensel prime batch `henselEven3D` for $\Gamma_{3,n}$. -/
@[expose] def henselEven3D : List (ℕ × ℕ) :=
  [(61, 5), (62, 5), (63, 11), (64, 2), (65, 13), (66, 2), (67, 3), (68, 5), (69, 11), (70, 2)]

/-- Hensel prime batch `henselOdd3A` for $\Gamma_{3,n}$. -/
@[expose] def henselOdd3A : List (ℕ × ℕ) :=
  [(0, 11), (1, 2), (2, 2), (3, 5), (4, 2), (5, 2), (6, 7), (7, 2), (8, 2), (9, 5),
   (10, 2), (11, 2), (12, 7), (13, 2), (14, 2), (15, 11), (16, 2), (17, 2), (18, 5), (19, 2)]

/-- Hensel prime batch `henselOdd3B` for $\Gamma_{3,n}$. -/
@[expose] def henselOdd3B : List (ℕ × ℕ) :=
  [(20, 2), (21, 11), (22, 2), (23, 2), (24, 5), (25, 2), (26, 2), (27, 7), (28, 2), (29, 2),
   (30, 11), (31, 2), (32, 2), (33, 5), (34, 2), (35, 2), (36, 19), (37, 2), (38, 2), (39, 5)]

/-- Hensel prime batch `henselOdd3C` for $\Gamma_{3,n}$. -/
@[expose] def henselOdd3C : List (ℕ × ℕ) :=
  [(40, 2), (41, 2), (42, 11), (43, 2), (44, 2), (45, 11), (46, 2), (47, 2), (48, 5), (49, 2),
   (50, 2), (51, 13), (52, 2), (53, 2), (54, 5), (55, 2), (56, 2), (57, 11), (58, 2), (59, 2)]

/-- Hensel prime batch `henselOdd3D` for $\Gamma_{3,n}$. -/
@[expose] def henselOdd3D : List (ℕ × ℕ) :=
  [(60, 11), (61, 2), (62, 2), (63, 5), (64, 2), (65, 2), (66, 13), (67, 2), (68, 2), (69, 5),
   (70, 2)]

theorem henselEven1A_valid : checkHenselQBatch q10Coeffs q12Coeffs 1 henselEven1A = true := by
  decide +kernel

theorem henselEven1B_valid : checkHenselQBatch q10Coeffs q12Coeffs 21 henselEven1B = true := by
  decide +kernel

theorem henselEven1C_valid : checkHenselQBatch q10Coeffs q12Coeffs 41 henselEven1C = true := by
  decide +kernel

theorem henselOdd1A_valid : checkHenselQBatch q11Coeffs q13Coeffs 2 henselOdd1A = true := by
  decide +kernel

theorem henselOdd1B_valid : checkHenselQBatch q11Coeffs q13Coeffs 23 henselOdd1B = true := by
  decide +kernel

theorem henselOdd1C_valid : checkHenselQBatch q11Coeffs q13Coeffs 43 henselOdd1C = true := by
  decide +kernel

theorem henselEven2A_valid : checkHenselQBatch q20Coeffs q22Coeffs 2 henselEven2A = true := by
  decide +kernel

theorem henselEven2B_valid : checkHenselQBatch q20Coeffs q22Coeffs 22 henselEven2B = true := by
  decide +kernel

theorem henselEven2C_valid : checkHenselQBatch q20Coeffs q22Coeffs 42 henselEven2C = true := by
  decide +kernel

theorem henselOdd2A_valid : checkHenselQBatch q21Coeffs q23Coeffs 3 henselOdd2A = true := by
  decide +kernel

theorem henselOdd2B_valid : checkHenselQBatch q21Coeffs q23Coeffs 23 henselOdd2B = true := by
  decide +kernel

theorem henselOdd2C_valid : checkHenselQBatch q21Coeffs q23Coeffs 43 henselOdd2C = true := by
  decide +kernel

theorem henselEven3A_valid : checkHenselQBatch q30Coeffs q32Coeffs 1 henselEven3A = true := by
  decide +kernel

theorem henselEven3B_valid : checkHenselQBatch q30Coeffs q32Coeffs 21 henselEven3B = true := by
  decide +kernel

theorem henselEven3C_valid : checkHenselQBatch q30Coeffs q32Coeffs 41 henselEven3C = true := by
  decide +kernel

theorem henselEven3D_valid : checkHenselQBatch q30Coeffs q32Coeffs 61 henselEven3D = true := by
  decide +kernel

theorem henselOdd3A_valid : checkHenselQBatch q31Coeffs q33Coeffs 0 henselOdd3A = true := by
  decide +kernel

theorem henselOdd3B_valid : checkHenselQBatch q31Coeffs q33Coeffs 20 henselOdd3B = true := by
  decide +kernel

theorem henselOdd3C_valid : checkHenselQBatch q31Coeffs q33Coeffs 40 henselOdd3C = true := by
  decide +kernel

theorem henselOdd3D_valid : checkHenselQBatch q31Coeffs q33Coeffs 60 henselOdd3D = true := by
  decide +kernel

/-! ### 4. Primality and Coverage of the Batched Certificates -/

/-- Every prime appearing in the Hensel batches is in
`[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]`. -/
theorem smallPrimes_prime (p : ℕ)
    (hp : p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ)) : p.Prime := by
  fin_cases hp <;> decide

/-- Decidable membership check for the finite list of small Hensel primes. -/
@[expose] def isSmallPrime (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].contains p

theorem allBatches_primes :
    ([henselEven1A, henselEven1B, henselEven1C, henselOdd1A, henselOdd1B, henselOdd1C,
      henselEven2A, henselEven2B, henselEven2C, henselOdd2A, henselOdd2B, henselOdd2C,
      henselEven3A, henselEven3B, henselEven3C, henselEven3D,
      henselOdd3A, henselOdd3B, henselOdd3C, henselOdd3D].all fun l =>
        l.all fun kp => isSmallPrime kp.snd) = true := by
  decide

/-- Linear `O(n)` check that a list of `(k, p)` pairs covers `lo, lo+1, ..., hi-1` consecutively. -/
@[expose] def checkConsecK (lo : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => lo
  | (k, _) :: rest => if k == lo then checkConsecK (lo + 1) rest else lo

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

theorem cover_henselEven1A : checkConsecK 1 henselEven1A = 21 := by decide

theorem cover_henselEven1B : checkConsecK 21 henselEven1B = 41 := by decide

theorem cover_henselEven1C : checkConsecK 41 henselEven1C = 55 := by decide

theorem cover_henselOdd1A :
    ((List.range 23).all fun k =>
      ([0, 1, 3].contains k) || (henselOdd1A.any fun kp => kp.fst == k)) = true := by decide

theorem cover_henselOdd1B : checkConsecK 23 henselOdd1B = 43 := by decide

theorem cover_henselOdd1C : checkConsecK 43 henselOdd1C = 55 := by decide

theorem cover_henselEven2A : checkConsecK 2 henselEven2A = 22 := by decide

theorem cover_henselEven2B : checkConsecK 22 henselEven2B = 42 := by decide

theorem cover_henselEven2C : checkConsecK 42 henselEven2C = 51 := by decide

theorem cover_henselOdd2A : checkConsecK 3 henselOdd2A = 23 := by decide

theorem cover_henselOdd2B : checkConsecK 23 henselOdd2B = 43 := by decide

theorem cover_henselOdd2C : checkConsecK 43 henselOdd2C = 50 := by decide

theorem cover_henselEven3A : checkConsecK 1 henselEven3A = 21 := by decide

theorem cover_henselEven3B : checkConsecK 21 henselEven3B = 41 := by decide

theorem cover_henselEven3C : checkConsecK 41 henselEven3C = 61 := by decide

theorem cover_henselEven3D : checkConsecK 61 henselEven3D = 71 := by decide

theorem cover_henselOdd3A : checkConsecK 0 henselOdd3A = 20 := by decide

theorem cover_henselOdd3B : checkConsecK 20 henselOdd3B = 40 := by decide

theorem cover_henselOdd3C : checkConsecK 40 henselOdd3C = 60 := by decide

theorem cover_henselOdd3D : checkConsecK 60 henselOdd3D = 71 := by decide

end Papers.arxiv_1004_0665
