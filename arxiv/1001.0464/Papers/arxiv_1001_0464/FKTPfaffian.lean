module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.BSSAlgo
public import Papers.arxiv_1001_0464.Pfaffian

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time BSS Pfaffian Elimination Machine

Implements the `O(m³)` Blum-Shub-Smale Schur-complement elimination machine for skew-symmetric
Pfaffians over any field `K` with `2 ≠ 0`:

* `PfState`, `encPfState`, `pfStep`: SLP prefix + pivot scan + Schur-complement micro-machine.
* `BSSPolyTime.of_slp_pfaffian`: verified polynomial-time BSS evaluator for `± scale * pfaffian A`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Polynomial-Time BSS Pfaffian Elimination Machine -/

/-- Index skipped-pair helper on raw natural numbers (`0 < p < n`): maps `k < n - 2` to the
`k`-th index in `{1, ..., n - 1} \ {p}`. -/
@[expose] def skipIdxNat (p k : ℕ) : ℕ :=
  if k + 1 < p then k + 1 else k + 2

theorem skipIdxNat_eq_skipPair {m : ℕ} (p : Fin (2 * m + 1)) (k : Fin (2 * m)) :
    skipIdxNat (p.val + 1) k.val = (skipPair p k).val := by
  rw [skipIdxNat, skipPair_val]
  split_ifs <;> omega

/-- Discrete state of the BSS SLP + Schur-complement Pfaffian machine.
Tupled directly over standard types so encoding and polynomial-time proofs compose cleanly:
`(prog, ((n, (mat, newMat)), ((acc, (neg, regLen)), ((mode, p), ((a, b), sub)))))`. -/
abbrev PfState : Type :=
  List (SLPOp Empty) ×
    ((ℕ × (List ℕ × List ℕ)) ×
      ((ℕ × (Bool × ℕ)) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))))

/-- Binary encoding of `PfState`. -/
@[expose] def encPfState : PfState ↪ List Bool :=
  encPair (encList (encSLPOp encEmpty))
    (encPair (encPair encNat (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat (encPair encBool encNat))
        (encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encNat))))

/-- One step of the BSS SLP + Pfaffian Schur-complement elimination machine.
- While `prog` is non-empty, executes each `SLPOp.fop` and increments `regLen`.
- When `prog = []` and `n = 0`: if `neg = false`, halts with `acc`; else computes `0 - acc` into
  `regLen`, sets `neg := false`, `acc := regLen`, `regLen := regLen + 1`.
- When `prog = []`, `n ≥ 2`, `mode = 0`: scans `p = 1 .. n - 1` via `fzero` on `mat[p]`.
  If `p ≥ n`, halts with register `0` (value `0`). If nonzero, transitions to `mode = 1`.
- When `mode = 1`: emits `fop .mul acc (mat[p])`, flips `neg` when `p % 2 = 0`, updates `acc`,
  and moves to `mode = 2` (or `n = 0, mode = 0` when `n ≤ 2`).
- When `mode = 2`: builds the `(n - 2) × (n - 2)` Schur-complement register table `newMat` in
  `5` micro-steps (`sub = 0..4`) per entry `(a, b)`, then replaces `(n, mat)` by `(n - 2, newMat)`
  and resets to `mode = 0, p = 1`. -/
@[expose] def pfStep : PfState → BSSAction PfState Empty
  | (prog, ((n, (mat, newMat)), ((acc, (neg, regLen)), ((mode, p), ((a, b), sub))))) =>
      match prog with
      | .fop op i j :: rest =>
          .fop op i j (rest, ((n, (mat, newMat)), ((acc, (neg, regLen + 1)),
            ((mode, p), ((a, b), sub)))))
      | .query q :: _ => q.elim
      | [] =>
          if n = 0 then
            if neg then
              .fop .sub 0 acc ([], ((0, (mat, newMat)), ((regLen, (false, regLen + 1)),
                ((0, 1), ((0, 0), 0)))))
            else
              .halt acc
          else if mode = 0 then
            if p < n then
              .fzero (mat.getD p 0)
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen)), ((0, p + 1), ((0, 0), 0)))))
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen)), ((1, p), ((0, 0), 0)))))
            else
              .halt 0
          else if mode = 1 then
            let neg' := if p % 2 = 0 then !neg else neg
            if n ≤ 2 then
              .fop .mul acc (mat.getD p 0)
                ([], ((0, ([], [])), ((regLen, (neg', regLen + 1)), ((0, 1), ((0, 0), 0)))))
            else
              .fop .mul acc (mat.getD p 0)
                ([], ((n, (mat, [])), ((regLen, (neg', regLen + 1)), ((2, p), ((0, 0), 0)))))
          else
            let n2 := n - 2
            let ia := skipIdxNat p a
            let ib := skipIdxNat p b
            if sub = 0 then
              .fop .mul (mat.getD ia 0) (mat.getD (p * n + ib) 0)
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen + 1)), ((2, p), ((a, b), 1)))))
            else if sub = 1 then
              .fop .mul (mat.getD (p * n + ia) 0) (mat.getD ib 0)
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen + 1)), ((2, p), ((a, b), 2)))))
            else if sub = 2 then
              .fop .sub (regLen - 2) (regLen - 1)
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen + 1)), ((2, p), ((a, b), 3)))))
            else if sub = 3 then
              .fop .div (regLen - 1) (mat.getD p 0)
                ([], ((n, (mat, newMat)), ((acc, (neg, regLen + 1)), ((2, p), ((a, b), 4)))))
            else
              let newMat' := newMat ++ [regLen]
              let r_ij := mat.getD (ia * n + ib) 0
              if b + 1 < n2 then
                .fop .sub r_ij (regLen - 1)
                  ([], ((n, (mat, newMat')), ((acc, (neg, regLen + 1)),
                    ((2, p), ((a, b + 1), 0)))))
              else if a + 1 < n2 then
                .fop .sub r_ij (regLen - 1)
                  ([], ((n, (mat, newMat')), ((acc, (neg, regLen + 1)),
                    ((2, p), ((a + 1, 0), 0)))))
              else
                .fop .sub r_ij (regLen - 1)
                  ([], ((n2, (newMat', [])), ((acc, (neg, regLen + 1)), ((0, 1), ((0, 0), 0)))))

private theorem computableInPolyTime_pfStep :
    ComputableInPolyTime pfStep encPfState (encBSSAction encPfState encEmpty) := by
  -- Extract all coordinate projections via `fun_prop`.
  have hProg : ComputableInPolyTime (fun s : PfState => s.1)
      encPfState (encList (encSLPOp encEmpty)) := by fun_prop
  have hN : ComputableInPolyTime (fun s : PfState => s.2.1.1) encPfState encNat := by fun_prop
  have hMat : ComputableInPolyTime (fun s : PfState => s.2.1.2.1)
      encPfState (encList encNat) := by fun_prop
  have hNewMat : ComputableInPolyTime (fun s : PfState => s.2.1.2.2)
      encPfState (encList encNat) := by fun_prop
  have hAcc : ComputableInPolyTime (fun s : PfState => s.2.2.1.1) encPfState encNat := by fun_prop
  have hNeg : ComputableInPolyTime (fun s : PfState => s.2.2.1.2.1)
      encPfState encBool := by fun_prop
  have hRegLen : ComputableInPolyTime (fun s : PfState => s.2.2.1.2.2)
      encPfState encNat := by fun_prop
  have hMode : ComputableInPolyTime (fun s : PfState => s.2.2.2.1.1)
      encPfState encNat := by fun_prop
  have hP : ComputableInPolyTime (fun s : PfState => s.2.2.2.1.2)
      encPfState encNat := by fun_prop
  have hA : ComputableInPolyTime (fun s : PfState => s.2.2.2.2.1.1)
      encPfState encNat := by fun_prop
  have hB : ComputableInPolyTime (fun s : PfState => s.2.2.2.2.1.2)
      encPfState encNat := by fun_prop
  have hSub : ComputableInPolyTime (fun s : PfState => s.2.2.2.2.2)
      encPfState encNat := by fun_prop
  have mkSt {prog n mat newMat acc neg regLen mode p a b sub}
      (h1 : ComputableInPolyTime prog encPfState (encList (encSLPOp encEmpty)))
      (h2 : ComputableInPolyTime n encPfState encNat)
      (h3 : ComputableInPolyTime mat encPfState (encList encNat))
      (h4 : ComputableInPolyTime newMat encPfState (encList encNat))
      (h5 : ComputableInPolyTime acc encPfState encNat)
      (h6 : ComputableInPolyTime neg encPfState encBool)
      (h7 : ComputableInPolyTime regLen encPfState encNat)
      (h8 : ComputableInPolyTime mode encPfState encNat)
      (h9 : ComputableInPolyTime p encPfState encNat)
      (h10 : ComputableInPolyTime a encPfState encNat)
      (h11 : ComputableInPolyTime b encPfState encNat)
      (h12 : ComputableInPolyTime sub encPfState encNat) :
      ComputableInPolyTime (fun s : PfState =>
        (prog s, ((n s, (mat s, newMat s)), ((acc s, (neg s, regLen s)),
          ((mode s, p s), ((a s, b s), sub s)))))) encPfState encPfState :=
    h1.prod ((h2.prod (h3.prod h4)).prod
      ((h5.prod (h6.prod h7)).prod ((h8.prod h9).prod ((h10.prod h11).prod h12))))
  have hC0 := ComputableInPolyTime.const (encIn := encPfState) (encOut := encNat) (0 : ℕ)
  have hC1 := ComputableInPolyTime.const (encIn := encPfState) (encOut := encNat) (1 : ℕ)
  have hC2 := ComputableInPolyTime.const (encIn := encPfState) (encOut := encNat) (2 : ℕ)
  have hC3 := ComputableInPolyTime.const (encIn := encPfState) (encOut := encNat) (3 : ℕ)
  have hC4 := ComputableInPolyTime.const (encIn := encPfState) (encOut := encNat) (4 : ℕ)
  have hNilP := ComputableInPolyTime.const (encIn := encPfState)
    (encOut := encList (encSLPOp encEmpty)) ([] : List (SLPOp Empty))
  have hNilN := ComputableInPolyTime.const (encIn := encPfState)
    (encOut := encList encNat) ([] : List ℕ)
  have hRegPlus1 := ComputableInPolyTime.binary_add.comp (hRegLen.prod hC1)
  have hRegMinus1 := ComputableInPolyTime.binary_sub.comp (hRegLen.prod hC1)
  have hRegMinus2 := ComputableInPolyTime.binary_sub.comp (hRegLen.prod hC2)
  have hPPlus1 := ComputableInPolyTime.binary_add.comp (hP.prod hC1)
  have hAPlus1 := ComputableInPolyTime.binary_add.comp (hA.prod hC1)
  have hBPlus1 := ComputableInPolyTime.binary_add.comp (hB.prod hC1)
  have hN2 := ComputableInPolyTime.binary_sub.comp (hN.prod hC2)
  -- Helper for `mat.getD idx 0`
  have hGetMat {idx : PfState → ℕ} (hi : ComputableInPolyTime idx encPfState encNat) :
      ComputableInPolyTime (fun s : PfState => s.2.1.2.1.getD (idx s) 0) encPfState encNat :=
    ComputableInPolyTime.listGetD_binary 0 hMat hi
  have hMatP := hGetMat hP
  -- `skipIdxNat p a` and `skipIdxNat p b`
  have hIA : ComputableInPolyTime (fun s : PfState => skipIdxNat s.2.2.2.1.2 s.2.2.2.2.1.1)
      encPfState encNat := by
    have hcond := ComputableInPolyTime.binary_lt' hAPlus1 hP
    have hAPlus2 := ComputableInPolyTime.binary_add.comp (hA.prod hC2)
    convert ComputableInPolyTime.ite' hcond hAPlus1 hAPlus2 using 1
    funext s; simp [skipIdxNat]
  have hIB : ComputableInPolyTime (fun s : PfState => skipIdxNat s.2.2.2.1.2 s.2.2.2.2.1.2)
      encPfState encNat := by
    have hcond := ComputableInPolyTime.binary_lt' hBPlus1 hP
    have hBPlus2 := ComputableInPolyTime.binary_add.comp (hB.prod hC2)
    convert ComputableInPolyTime.ite' hcond hBPlus1 hBPlus2 using 1
    funext s; simp [skipIdxNat]
  have hPN := ComputableInPolyTime.binary_mul.comp (hP.prod hN)
  have hMatIA := hGetMat hIA
  have hMatIB := hGetMat hIB
  have hMatPIb := hGetMat (ComputableInPolyTime.binary_add.comp (hPN.prod hIB))
  have hMatPIa := hGetMat (ComputableInPolyTime.binary_add.comp (hPN.prod hIA))
  have hMatIaIb := hGetMat (ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_mul.comp (hIA.prod hN)).prod hIB))
  -- Mode 2 branches
  have hNewMat' : ComputableInPolyTime (fun s : PfState => s.2.1.2.2 ++ [s.2.2.1.2.2])
      encPfState (encList encNat) :=
    ComputableInPolyTime.listAppend' hNewMat
      (ComputableInPolyTime.cons' hRegLen hNilN)
  have hSub4 : ComputableInPolyTime (fun s : PfState =>
      let n2 := s.2.1.1 - 2
      let ia := skipIdxNat s.2.2.2.1.2 s.2.2.2.2.1.1
      let ib := skipIdxNat s.2.2.2.1.2 s.2.2.2.2.1.2
      let newMat' := s.2.1.2.2 ++ [s.2.2.1.2.2]
      let r_ij := s.2.1.2.1.getD (ia * s.2.1.1 + ib) 0
      if s.2.2.2.2.1.2 + 1 < n2 then
        BSSAction.fop .sub r_ij (s.2.2.1.2.2 - 1)
          ([], ((s.2.1.1, (s.2.1.2.1, newMat')), ((s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2 + 1)),
            ((2, s.2.2.2.1.2), ((s.2.2.2.2.1.1, s.2.2.2.2.1.2 + 1), 0)))))
      else if s.2.2.2.2.1.1 + 1 < n2 then
        BSSAction.fop .sub r_ij (s.2.2.1.2.2 - 1)
          ([], ((s.2.1.1, (s.2.1.2.1, newMat')), ((s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2 + 1)),
            ((2, s.2.2.2.1.2), ((s.2.2.2.2.1.1 + 1, 0), 0)))))
      else
        BSSAction.fop .sub r_ij (s.2.2.1.2.2 - 1)
          ([], ((n2, (newMat', [])), ((s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2 + 1)),
            ((0, 1), ((0, 0), 0)))))) encPfState (encBSSAction encPfState encEmpty) := by
    have hb1 := ComputableInPolyTime.binary_lt' hBPlus1 hN2
    have ha1 := ComputableInPolyTime.binary_lt' hAPlus1 hN2
    have hAct1 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
      (ComputableInPolyTime.const FieldOp.sub)
      hMatIaIb hRegMinus1
      (mkSt hNilP hN hMat hNewMat' hAcc hNeg hRegPlus1 hC2 hP hA hBPlus1 hC0)
    have hAct2 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
      (ComputableInPolyTime.const FieldOp.sub)
      hMatIaIb hRegMinus1
      (mkSt hNilP hN hMat hNewMat' hAcc hNeg hRegPlus1 hC2 hP hAPlus1 hC0 hC0)
    have hAct3 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
      (ComputableInPolyTime.const FieldOp.sub)
      hMatIaIb hRegMinus1
      (mkSt hNilP hN2 hNewMat' hNilN hAcc hNeg hRegPlus1 hC0 hC1 hC0 hC0 hC0)
    convert ComputableInPolyTime.ite' hb1 hAct1
      (ComputableInPolyTime.ite' ha1 hAct2 hAct3) using 1
    funext s; simp only [decide_eq_true_eq, Function.comp_apply]
  have hs0 := ComputableInPolyTime.decide_eq' hSub hC0
  have hs1 := ComputableInPolyTime.decide_eq' hSub hC1
  have hs2 := ComputableInPolyTime.decide_eq' hSub hC2
  have hs3 := ComputableInPolyTime.decide_eq' hSub hC3
  have hA0 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.mul)
    hMatIA hMatPIb (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegPlus1 hC2 hP hA hB hC1)
  have hA1 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.mul)
    hMatPIa hMatIB (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegPlus1 hC2 hP hA hB hC2)
  have hA2 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.sub)
    hRegMinus2 hRegMinus1 (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegPlus1 hC2 hP hA hB hC3)
  have hA3 := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.div)
    hRegMinus1 hMatP (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegPlus1 hC2 hP hA hB hC4)
  have hMode2 := ComputableInPolyTime.ite' hs0 hA0
    (ComputableInPolyTime.ite' hs1 hA1
      (ComputableInPolyTime.ite' hs2 hA2
        (ComputableInPolyTime.ite' hs3 hA3 hSub4)))
  -- Mode 1
  have hPEven := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod.comp (hP.prod hC2)) hC0
  have hNeg' := ComputableInPolyTime.ite' hPEven
    (ComputableInPolyTime.bool_not.comp hNeg) hNeg
  have hNLe2 := ComputableInPolyTime.binary_le' hN hC2
  have hDone := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.mul)
    hAcc hMatP (mkSt hNilP hC0 hNilN hNilN hRegLen hNeg' hRegPlus1 hC0 hC1 hC0 hC0 hC0)
  have hCont := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.mul)
    hAcc hMatP (mkSt hNilP hN hMat hNilN hRegLen hNeg' hRegPlus1 hC2 hP hC0 hC0 hC0)
  have hMode1 := ComputableInPolyTime.ite' hNLe2 hDone hCont
  -- Mode 0
  have hPLtN := ComputableInPolyTime.binary_lt' hP hN
  have hFz := computableInPolyTime_bssAction_fzero (β := Empty) (encB := encEmpty) hMatP
    (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegLen hC0 hPPlus1 hC0 hC0 hC0)
    (mkSt hNilP hN hMat hNewMat hAcc hNeg hRegLen hC1 hP hC0 hC0 hC0)
  have hH0 := computableInPolyTime_bssAction_halt (encS := encPfState) (encB := encEmpty) hC0
  have hMode0 := ComputableInPolyTime.ite' hPLtN hFz hH0
  -- n = 0
  have hSubNeg := computableInPolyTime_bssAction_fop (β := Empty) (encB := encEmpty)
    (ComputableInPolyTime.const FieldOp.sub)
    hC0 hAcc (mkSt hNilP hC0 hMat hNewMat hRegLen
      (ComputableInPolyTime.const false) hRegPlus1 hC0 hC1 hC0 hC0 hC0)
  have hHAcc := computableInPolyTime_bssAction_halt (encS := encPfState) (encB := encEmpty) hAcc
  have hNZeroBranch := ComputableInPolyTime.ite' hNeg hSubNeg hHAcc
  have hEmptyProg :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hN hC0) hNZeroBranch
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hMode hC0) hMode0
        (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hMode hC1) hMode1 hMode2))
  -- Non-empty `prog`: pop head `SLPOp.fop`
  have hConsProg : ComputableInPolyTime (fun s : PfState =>
      match s.1.headD (SLPOp.fop .add 0 0) with
      | .fop op i j =>
          BSSAction.fop op i j (s.1.tail, ((s.2.1.1, (s.2.1.2.1, s.2.1.2.2)),
            ((s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2 + 1)), s.2.2.2)))
      | .query q => q.elim) encPfState (encBSSAction encPfState encEmpty) := by
    have hNext := mkSt ((ComputableInPolyTime.listTail (encSLPOp encEmpty)).comp hProg)
      hN hMat hNewMat hAcc hNeg hRegPlus1 hMode hP hA hB hSub
    have hHd : ComputableInPolyTime
        (fun s : PfState => s.1.headD (SLPOp.fop .add 0 0)) encPfState (encSLPOp encEmpty) :=
      ComputableInPolyTime.listHeadDWithInput hProg
        (ComputableInPolyTime.const (SLPOp.fop .add 0 0))
    let encF := encPair encPfState (encPair encFieldOp (encPair encNat encNat))
    have hFop : ComputableInPolyTime
        (fun p : PfState × (FieldOp × (ℕ × ℕ)) =>
          BSSAction.fop (β := Empty) p.2.1 p.2.2.1 p.2.2.2 p.1)
        encF (encBSSAction encPfState encEmpty) := by
      have h1 : ComputableInPolyTime (fun p : PfState × (FieldOp × (ℕ × ℕ)) => p.2.1)
          encF encFieldOp := by fun_prop
      have h2 : ComputableInPolyTime (fun p : PfState × (FieldOp × (ℕ × ℕ)) => p.2.2.1)
          encF encNat := by fun_prop
      have h3 : ComputableInPolyTime (fun p : PfState × (FieldOp × (ℕ × ℕ)) => p.2.2.2)
          encF encNat := by fun_prop
      have h4 : ComputableInPolyTime (fun p : PfState × (FieldOp × (ℕ × ℕ)) => p.1)
          encF encPfState := by fun_prop
      exact computableInPolyTime_bssAction_fop h1 h2 h3 h4
    have hQ : ComputableInPolyTime
        (fun p : PfState × Empty => p.2.elim)
        (encPair encPfState encEmpty) (encBSSAction encPfState encEmpty) := by
      have hfn : (fun p : PfState × Empty => p.2.elim) =
          (fun _ : PfState × Empty => BSSAction.halt (S := PfState) (β := Empty) 0) :=
        funext fun ⟨_, e⟩ => e.elim
      rw [hfn]; exact ComputableInPolyTime.const _
    have hSum := ComputableInPolyTime.sumElimSnd
      (left := fun (st : PfState) (x : FieldOp × (ℕ × ℕ)) =>
        BSSAction.fop (β := Empty) x.1 x.2.1 x.2.2 st)
      (right := fun (_ : PfState) (q : Empty) => q.elim) hFop hQ
    have hConv : ComputableInPolyTime
        (fun s : PfState =>
          ((s.1.tail, ((s.2.1.1, (s.2.1.2.1, s.2.1.2.2)),
            ((s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2 + 1)), s.2.2.2))),
           slpOpEquiv Empty (s.1.headD (SLPOp.fop .add 0 0))))
        encPfState
        (encPair encPfState (encSum (encPair encFieldOp (encPair encNat encNat)) encEmpty)) :=
      hNext.prod ((ComputableInPolyTime.of_eq (fun _ => rfl)).comp hHd)
    convert hSum.comp hConv using 1
    funext s; cases h : s.1.headD (SLPOp.fop .add 0 0) with
    | fop op i j => simp only [Function.comp_apply, h, slpOpEquiv_fop]; rfl
    | query q => exact q.elim
  have hMain := ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' (encSLPOp encEmpty)).comp hProg)
    hEmptyProg hConsProg
  convert hMain using 1
  funext ⟨prog, ⟨⟨n, ⟨mat, newMat⟩⟩, ⟨⟨acc, ⟨neg, regLen⟩⟩, ⟨⟨mode, p⟩, ⟨⟨a, b⟩, sub⟩⟩⟩⟩⟩
  cases prog with
  | nil =>
      simp only [pfStep, List.isEmpty_nil, ↓reduceIte, decide_eq_true_eq, Function.comp_apply]
  | cons hd tl =>
      cases hd with
      | fop op i j => simp [pfStep]
      | query q => exact q.elim

/-- Extract a `(2 * m) × (2 * m)` matrix from a register bank `regs` and flat index list `mat`. -/
@[expose] def matOfRegs {K : Type*} [Field K] (regs : List K) (mat : List ℕ) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun i j => regs.getD (mat.getD (i.val * (2 * m) + j.val) 0) 0

theorem matOfRegs_entry {K : Type*} [Field K] (regs : List K) (mat : List ℕ) (m : ℕ)
    (i j : Fin (2 * m)) :
    matOfRegs regs mat m i j = regs.getD (mat.getD (i.val * (2 * m) + j.val) 0) 0 := rfl

private def pfStateOK (Lmax Nmax Rmax : ℕ) (s : PfState) : Prop :=
  s.1.length ≤ Lmax ∧
  s.2.1.1 ≤ Nmax ∧
  s.2.1.2.1.length ≤ Nmax * Nmax ∧
  s.2.1.2.2.length ≤ Nmax * Nmax ∧
  (∀ r ∈ s.2.1.2.1, r ≤ Rmax) ∧
  (∀ r ∈ s.2.1.2.2, r ≤ Rmax) ∧
  s.2.2.1.1 ≤ Rmax ∧
  s.2.2.1.2.2 ≤ Rmax ∧
  s.2.2.2.1.1 ≤ 2 ∧
  s.2.2.2.1.2 ≤ Nmax + 1 ∧
  s.2.2.2.2.1.1 ≤ Nmax ∧
  s.2.2.2.2.1.2 ≤ Nmax ∧
  s.2.2.2.2.2 ≤ 4

private theorem pfStateOK_mono {L1 L2 N R1 R2 : ℕ} {s : PfState}
    (hL : L1 ≤ L2) (hR : R1 ≤ R2) (h : pfStateOK L1 N R1 s) : pfStateOK L2 N R2 s :=
  ⟨h.1.trans hL, h.2.1, h.2.2.1, h.2.2.2.1,
    fun r hr => (h.2.2.2.2.1 r hr).trans hR, fun r hr => (h.2.2.2.2.2.1 r hr).trans hR,
    h.2.2.2.2.2.2.1.trans hR, h.2.2.2.2.2.2.2.1.trans hR,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem encPfState_length_bound {Lmax Nmax Rmax : ℕ}
    {s : PfState} (hProgLen : (encList (encSLPOp encEmpty) s.1).length ≤ Lmax)
    (hok : pfStateOK Lmax Nmax Rmax s) :
    (encPfState s).length ≤
      2 * Lmax + 200 * (Nmax * Nmax + 1) * (Rmax + Nmax + 10) + 500 := by
  rcases s with ⟨prog, ⟨⟨n, ⟨mat, newMat⟩⟩, ⟨⟨acc, ⟨neg, regLen⟩⟩, ⟨⟨mode, p⟩, ⟨⟨a, b⟩, sub⟩⟩⟩⟩⟩
  obtain ⟨_, hn, hml, hnml, hmr, hnmr, hacc, hrl, hmode, hp, ha, hb, hsub⟩ := hok
  have hnat : ∀ x : ℕ, (encNat x).length ≤ x + 2 := fun x => by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_self x).trans (by omega)
  have hlist : ∀ l : List ℕ, l.length ≤ Nmax * Nmax → (∀ r ∈ l, r ≤ Rmax) →
      (encList encNat l).length ≤ (Nmax * Nmax) * (2 * Rmax + 6) + 1 := by
    intro l hl hr
    rw [length_encList]
    have hsum : (l.map fun x => 2 * (encNat x).length + 1).sum ≤ l.length * (2 * Rmax + 6) := by
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx := hnat x
          have hxr : x ≤ Rmax := hr x (by simp)
          have hxs := ih (by simp at hl; omega) (fun r h => hr r (by simp [h]))
          nlinarith
    have h1 : l.length * (2 * Rmax + 6) ≤ (Nmax * Nmax) * (2 * Rmax + 6) :=
      Nat.mul_le_mul_right _ hl
    omega
  have hLmat := hlist mat hml hmr
  have hLnew := hlist newMat hnml hnmr
  have hBool : (encBool neg).length ≤ 2 := by cases neg <;> decide
  have hn' := hnat n; have hacc' := hnat acc; have hrl' := hnat regLen
  have hmode' := hnat mode; have hp' := hnat p; have ha' := hnat a
  have hb' := hnat b; have hsub' := hnat sub
  clear hnat hlist hmr hnmr hml hnml
  simp only [encPfState, length_encPair]
  dsimp only at hProgLen hn hacc hrl hmode hp ha hb hsub ⊢
  nlinarith

private theorem pfStateOK_mk {Lmax Nmax Rmax n acc regLen mode p a b sub : ℕ}
    {prog : List (SLPOp Empty)} {mat newMat : List ℕ} {neg : Bool}
    (h1 : prog.length ≤ Lmax) (h2 : n ≤ Nmax) (h3 : mat.length ≤ Nmax * Nmax)
    (h4 : newMat.length ≤ Nmax * Nmax) (h5 : ∀ r ∈ mat, r ≤ Rmax)
    (h6 : ∀ r ∈ newMat, r ≤ Rmax) (h7 : acc ≤ Rmax) (h8 : regLen ≤ Rmax)
    (h9 : mode ≤ 2) (h10 : p ≤ Nmax + 1) (h11 : a ≤ Nmax) (h12 : b ≤ Nmax) (h13 : sub ≤ 4) :
    pfStateOK Lmax Nmax Rmax
      (prog, ((n, (mat, newMat)), ((acc, (neg, regLen)), ((mode, p), ((a, b), sub))))) :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem idx_lt_sq {a b n : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have h : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

private def pfMachine {K : Type*} [Field K] {α : Type} {encA : α ↪ List Bool}
    (consts : List K) (initFn : α → PfState)
    (hinit : ComputableInPolyTime initFn encA encPfState)
    (timeBound stateBound : Polynomial ℕ) : BSSOracleMachine K encA encEmpty :=
  { State := PfState
    encState := encPfState
    consts := consts
    init := initFn
    step := pfStep
    timeBound := timeBound
    stateBound := stateBound
    init_polyTime := hinit
    step_polyTime := computableInPolyTime_pfStep }

/-- Execution correctness of the Schur-complement phase (after `prog = []`). -/
private theorem pfMachine_elim_run {K : Type*} [Field K] [NeZero (2 : K)]
    {α : Type} {encA : α ↪ List Bool}
    (consts : List K) (initFn : α → PfState)
    (hinit : ComputableInPolyTime initFn encA encPfState)
    (timeBound stateBound : Polynomial ℕ)
    (Nmax : ℕ) :
    let M := pfMachine consts initFn hinit timeBound stateBound
    ∀ (m : ℕ) (regs : List K) (mat : List ℕ) (acc : ℕ) (neg : Bool)
      (_hregs0 : regs.getD 0 0 = 0)
      (_hmn : 2 * m ≤ Nmax)
      (_hmat_len : mat.length = (2 * m) * (2 * m))
      (_hmat_lt : ∀ r ∈ mat, r < regs.length)
      (_hacc_lt : acc < regs.length)
      (_hskew : IsSkewSym (matOfRegs regs mat m)),
      ∃ t ≤ 10 * m ^ 3 + 3,
        (M.execOne Empty.elim)^[t]
          (.inr (([], ((2 * m, (mat, [])), ((acc, (neg, regs.length)),
            ((0, 1), ((0, 0), 0))))), regs)) =
          .inl ((if neg then (-1 : K) else 1) * regs.getD acc 0 *
            pfaffian (matOfRegs regs mat m)) ∧
        ∀ k < t, ∃ st regs',
          (M.execOne Empty.elim)^[k]
            (.inr (([], ((2 * m, (mat, [])), ((acc, (neg, regs.length)),
              ((0, 1), ((0, 0), 0))))), regs)) = .inr (st, regs') ∧
          st.1 = [] ∧
          pfStateOK 0 Nmax (regs.length + 10 * m ^ 3 + 3) st := by
  intro M m
  have hstep : M.step = pfStep := rfl
  induction m with
  | zero =>
      intro regs mat acc neg hregs0 _ hmat_len hmat_lt hacc_lt _
      have hpf1 : pfaffian (matOfRegs regs mat 0) = 1 := pfaffian_zero _
      cases neg
      · refine ⟨1, by omega, ?_, ?_⟩
        · rw [Function.iterate_one]
          exact (M.execOne_inr_halt _ (by simp [hstep, pfStep]; rfl)).trans (by simp)
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨_, regs, rfl, rfl, pfStateOK_mk (by simp) (by omega) (by simp [hmat_len])
            (by simp) (fun r hr => (hmat_lt r hr).le.trans (by omega)) (by simp)
            (hacc_lt.le.trans (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)⟩
      · have hs1 : M.execOne Empty.elim
            (.inr (([], ((0, (mat, [])), ((acc, (true, regs.length)),
              ((0, 1), ((0, 0), 0))))), regs)) =
            .inr (([], ((0, (mat, [])), ((regs.length, (false, regs.length + 1)),
              ((0, 1), ((0, 0), 0))))), regs ++ [0 - regs.getD acc 0]) :=
          (M.execOne_inr_fop _ (by simp [hstep, pfStep]; rfl)).trans
            (by simp only [FieldOp.eval_sub, hregs0])
        refine ⟨2, by omega, ?_, ?_⟩
        · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs1,
            Function.iterate_one]
          refine (M.execOne_inr_halt _ (by simp [hstep, pfStep]; rfl)).trans ?_
          simp only [↓reduceIte, zero_sub, hpf1, mul_one, neg_one_mul]
          congr 1
          rw [List.getD_eq_getElem (regs ++ _) _ (by simp), List.getElem_append_right le_rfl]
          simp
        · intro k hk
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
          · exact ⟨_, regs, rfl, rfl, pfStateOK_mk (by simp) (by omega) (by simp [hmat_len])
              (by simp) (fun r hr => (hmat_lt r hr).le.trans (by omega)) (by simp)
              (hacc_lt.le.trans (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)⟩
          · exact ⟨_, _, by simpa using hs1, rfl, pfStateOK_mk (by simp) (by omega)
              (by simp [hmat_len]) (by simp) (fun r hr => (hmat_lt r hr).le.trans (by omega))
              (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)⟩
  | succ m ih =>
      intro regs mat acc neg hregs0 hmn hmat_len hmat_lt hacc_lt hskew
      let n := 2 * (m + 1)
      let A := matOfRegs regs mat (m + 1)
      -- Helper for scanning row 0 from column `p` (`1 ≤ p ≤ n`).
      have hscan : ∀ (p : ℕ), 1 ≤ p → p ≤ n →
          (∀ j : Fin (2 * m + 1), j.val + 1 < p → A 0 j.succ = 0) →
          ∃ t ≤ (n - p) + 1 + 5 * (2 * m) * (2 * m) + (10 * m ^ 3 + 3),
            (M.execOne Empty.elim)^[t]
              (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                ((0, p), ((0, 0), 0))))), regs)) =
              .inl ((if neg then (-1 : K) else 1) * regs.getD acc 0 * pfaffian A) ∧
            ∀ k < t, ∃ st regs',
              (M.execOne Empty.elim)^[k]
                (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                  ((0, p), ((0, 0), 0))))), regs)) = .inr (st, regs') ∧
              st.1 = [] ∧
              pfStateOK 0 Nmax (regs.length + 10 * (m + 1) ^ 3 + 3) st := by
        intro p hp1 hpn
        -- Strong downward induction on `n - p`
        suffices hdown : ∀ (d : ℕ) (p : ℕ), 1 ≤ p → p ≤ n → n - p = d →
            (∀ j : Fin (2 * m + 1), j.val + 1 < p → A 0 j.succ = 0) →
            ∃ t ≤ d + 1 + 5 * (2 * m) * (2 * m) + (10 * m ^ 3 + 3),
              (M.execOne Empty.elim)^[t]
                (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                  ((0, p), ((0, 0), 0))))), regs)) =
                .inl ((if neg then (-1 : K) else 1) * regs.getD acc 0 * pfaffian A) ∧
              ∀ k < t, ∃ st regs',
                (M.execOne Empty.elim)^[k]
                  (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                    ((0, p), ((0, 0), 0))))), regs)) = .inr (st, regs') ∧
                st.1 = [] ∧
                pfStateOK 0 Nmax (regs.length + 10 * (m + 1) ^ 3 + 3) st from
          hdown (n - p) p hp1 hpn rfl
        intro d
        induction d with
        | zero =>
            intro p hp1 hpn hdiff hall0
            have hpeq : p = n := by omega
            have hpf0 : pfaffian A = 0 := pfaffian_eq_zero_of_row_zero A fun j =>
              hall0 j (by omega)
            refine ⟨1, by omega, ?_, ?_⟩
            · have hn0 : n ≠ 0 := by omega
              have hlt : ¬ (p < n) := by omega
              rw [Function.iterate_one]
              exact (M.execOne_inr_halt _ (by simp [hstep, pfStep, hn0, hlt]; rfl)).trans
                (by simp only [hregs0, hpf0, mul_zero])
            · intro k hk
              have hk0 : k = 0 := by omega
              subst hk0
              refine ⟨_, regs, rfl, rfl, pfStateOK_mk (by simp) hmn
                (by rw [hmat_len]; exact Nat.mul_le_mul hmn hmn) (by simp)
                (fun r hr => (hmat_lt r hr).le.trans (by omega)) (by simp)
                (hacc_lt.le.trans (by omega)) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)⟩
        | succ d ihd =>
            intro p hp1 hpn hdiff hall0
            have hplt : p < n := by omega
            have hn0 : n ≠ 0 := by omega
            let pFin : Fin (2 * m + 1) := ⟨p - 1, by omega⟩
            have hpval : pFin.succ.val = p := by simp [pFin]; omega
            have hA0p : regs.getD (mat.getD p 0) 0 = A 0 pFin.succ := by
              simp only [A, matOfRegs, Fin.val_zero, zero_mul, zero_add, hpval]
            by_cases hz : regs.getD (mat.getD p 0) 0 = 0
            · -- Step to `p + 1`
              have hstep1 : M.execOne Empty.elim
                  (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                    ((0, p), ((0, 0), 0))))), regs)) =
                  .inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                    ((0, p + 1), ((0, 0), 0))))), regs) :=
                M.execOne_inr_fzero_eq _ (by simp [hstep, pfStep, hn0, hplt]; rfl) hz
              obtain ⟨t', ht', heval', hok'⟩ := ihd (p + 1) (by omega) (by omega) (by omega)
                (fun j hj => by
                  by_cases hje : j.val + 1 < p
                  · exact hall0 j hje
                  · have : j = pFin := Fin.ext (by simp [pFin]; omega)
                    subst this; rw [← hA0p, hz])
              refine ⟨t' + 1, by omega, ?_, ?_⟩
              · rw [Function.iterate_succ_apply, hstep1]; exact heval'
              · intro k hk
                cases k with
                | zero =>
                    refine ⟨_, regs, rfl, rfl, pfStateOK_mk (by simp) hmn
                      (by rw [hmat_len]; exact Nat.mul_le_mul hmn hmn) (by simp)
                      (fun r hr => (hmat_lt r hr).le.trans (by omega)) (by simp)
                      (hacc_lt.le.trans (by omega)) (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega)⟩
                | succ k' =>
                    rw [Function.iterate_succ_apply, hstep1]
                    exact hok' k' (by omega)
            · -- Pivot found at `p` (`A 0 pFin.succ ≠ 0`)!
              have hAp_ne : A 0 pFin.succ ≠ 0 := by rwa [← hA0p]
              have hstep_fzero : M.execOne Empty.elim
                  (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                    ((0, p), ((0, 0), 0))))), regs)) =
                  .inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                    ((1, p), ((0, 0), 0))))), regs) :=
                M.execOne_inr_fzero_ne _ (by simp [hstep, pfStep, hn0, hplt]; rfl) hz
              let neg' : Bool := if p % 2 = 0 then !neg else neg
              let regs1 := regs ++ [regs.getD acc 0 * regs.getD (mat.getD p 0) 0]
              have hregs1_len : regs1.length = regs.length + 1 := by simp [regs1]
              have hregs1_get : ∀ r < regs.length, regs1.getD r 0 = regs.getD r 0 := fun r hr => by
                rw [List.getD_eq_getElem _ _ (by simp [regs1]; omega),
                  List.getElem_append_left hr, List.getD_eq_getElem _ _ hr]
              have hregs1_acc : regs1.getD regs.length 0 =
                  regs.getD acc 0 * A 0 pFin.succ := by
                rw [List.getD_eq_getElem _ _ (by simp [regs1]),
                  List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, List.getElem_singleton, hA0p]
              have hsign_eq : (if neg' then (-1 : K) else 1) =
                  (if neg then (-1 : K) else 1) * ((-1 : K) ^ pFin.val) := by
                have hpmod : p % 2 = 0 ↔ pFin.val % 2 = 1 := by simp [pFin]; omega
                have hpow : (-1 : K) ^ pFin.val = if pFin.val % 2 = 0 then 1 else -1 := by
                  rcases Nat.even_or_odd pFin.val with ⟨r, hr⟩ | ⟨r, hr⟩
                  · have h1 : pFin.val % 2 = 0 := by omega
                    rw [ite_eq_left h1, hr, ← two_mul, pow_mul]; norm_num
                  · have h1 : pFin.val % 2 ≠ 0 := by omega
                    rw [ite_eq_right h1, hr, pow_succ, pow_mul]; norm_num
                rw [hpow]
                by_cases he : p % 2 = 0
                · have h1 : pFin.val % 2 = 1 := hpmod.mp he
                  have h2 : ¬ (pFin.val % 2 = 0) := by omega
                  simp only [neg', he, h2, ↓reduceIte]; cases neg <;> simp
                · have h1 : pFin.val % 2 = 0 := by
                    have := mt hpmod.mpr he; omega
                  simp only [neg', he, h1, ↓reduceIte]; cases neg <;> simp
              have hpf_red := pfaffian_schurSkew hskew pFin hAp_ne
              have hacc_val : (if neg' then (-1 : K) else 1) * regs1.getD regs.length 0 *
                  pfaffian (schurSkew A pFin) =
                  (if neg then (-1 : K) else 1) * regs.getD acc 0 * pfaffian A := by
                rw [hsign_eq, hregs1_acc, hpf_red]; ring
              have hok_scan : ∀ mode ≤ 1,
                  pfStateOK 0 Nmax (regs.length + 10 * (m + 1) ^ 3 + 3)
                    ([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                      ((mode, p), ((0, 0), 0))))) := fun mode hmode =>
                pfStateOK_mk (by simp) hmn (by rw [hmat_len]; exact Nat.mul_le_mul hmn hmn)
                  (by simp) (fun r hr => (hmat_lt r hr).le.trans (by omega)) (by simp)
                  (hacc_lt.le.trans (by omega)) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega)
              -- Case split: `m = 0` (`n = 2`) vs `m ≥ 1` (`n > 2`)
              cases m with
              | zero =>
                  have hstep_m1 : M.execOne Empty.elim
                      (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                        ((1, p), ((0, 0), 0))))), regs)) =
                      .inr (([], ((0, ([], [])), ((regs.length, (neg', regs1.length)),
                        ((0, 1), ((0, 0), 0))))), regs1) := by
                    have hle2 : n ≤ 2 := by simp [n]
                    exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0, hle2]; rfl)).trans
                      (by simp [neg', regs1])
                  have hregs1_0 : regs1.getD 0 0 = 0 := by
                    by_cases h0 : 0 < regs.length
                    · rw [hregs1_get 0 h0, hregs0]
                    · omega
                  have hschur0 : matOfRegs regs1 [] 0 = schurSkew A pFin := by
                    ext i; exact i.elim0
                  obtain ⟨t2, ht2, hev2, hok2⟩ := ih regs1 [] regs.length neg' hregs1_0
                    (by omega) rfl (by simp) (by simp [regs1])
                    (by rw [hschur0]; exact isSkewSym_schurSkew hskew pFin)
                  rw [hschur0] at hev2
                  refine ⟨t2 + 2, by omega, ?_, ?_⟩
                  · rw [show t2 + 2 = t2 + 1 + 1 from rfl, Function.iterate_succ_apply,
                      hstep_fzero, Function.iterate_succ_apply, hstep_m1, hev2, hacc_val]
                  · intro k hk
                    cases k with
                    | zero => exact ⟨_, regs, rfl, rfl, hok_scan 0 (by omega)⟩
                    | succ k' =>
                        cases k' with
                        | zero => exact ⟨_, regs, by simpa using hstep_fzero, rfl,
                            hok_scan 1 (by omega)⟩
                        | succ k'' =>
                            rw [show k'' + 2 = k'' + 1 + 1 from rfl, Function.iterate_succ_apply,
                              hstep_fzero, Function.iterate_succ_apply, hstep_m1]
                            obtain ⟨st, rg, hrg, hst1, hst_ok⟩ := hok2 k'' (by omega)
                            exact ⟨st, rg, hrg, hst1,
                              pfStateOK_mono le_rfl (by rw [hregs1_len]; omega) hst_ok⟩
              | succ m' =>
                  let m1 := m' + 1
                  let n2 := 2 * m1
                  have hn2_eq : n - 2 = n2 := by simp only [n, n2, m1]; omega
                  have hn_gt2 : ¬ (n ≤ 2) := by simp only [n]; omega
                  have hstep_m1 : M.execOne Empty.elim
                      (.inr (([], ((n, (mat, [])), ((acc, (neg, regs.length)),
                        ((1, p), ((0, 0), 0))))), regs)) =
                      .inr (([], ((n, (mat, [])), ((regs.length, (neg', regs1.length)),
                        ((2, p), ((0, 0), 0))))), regs1) := by
                    exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0, hn_gt2]; rfl)).trans
                      (by simp [neg', regs1])
                  -- Build the `n2 * n2` Schur-complement table via induction on `idx = a * n2 + b`
                  let schurVal (a b : ℕ) : K :=
                    if ha : a < n2 then if hb : b < n2 then
                      schurSkew A pFin ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
                  have hbuild : ∀ (rem : ℕ) (a b : ℕ) (rg : List K) (nm : List ℕ),
                      a < n2 → b < n2 →
                      a * n2 + b + rem = n2 * n2 →
                      nm.length = a * n2 + b →
                      (∀ r < regs1.length, rg.getD r 0 = regs1.getD r 0) →
                      rg.length = regs1.length + 5 * (a * n2 + b) →
                      (∀ r ∈ nm, r < rg.length) →
                      (∀ idx < a * n2 + b,
                        rg.getD (nm.getD idx 0) 0 = schurVal (idx / n2) (idx % n2)) →
                      ∃ (rgEnd : List K) (nmEnd : List ℕ),
                        (M.execOne Empty.elim)^[5 * rem]
                          (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                            ((2, p), ((a, b), 0))))), rg)) =
                          .inr (([], ((n2, (nmEnd, [])), ((regs.length, (neg', rgEnd.length)),
                            ((0, 1), ((0, 0), 0))))), rgEnd) ∧
                        rgEnd.length = regs1.length + 5 * (n2 * n2) ∧
                        (∀ r < regs1.length, rgEnd.getD r 0 = regs1.getD r 0) ∧
                        nmEnd.length = n2 * n2 ∧
                        (∀ r ∈ nmEnd, r < rgEnd.length) ∧
                        (∀ idx < n2 * n2,
                          rgEnd.getD (nmEnd.getD idx 0) 0 = schurVal (idx / n2) (idx % n2)) ∧
                        (∀ k < 5 * rem, ∃ st rg',
                          (M.execOne Empty.elim)^[k]
                            (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                              ((2, p), ((a, b), 0))))), rg)) = .inr (st, rg') ∧
                          st.1 = [] ∧
                          pfStateOK 0 Nmax (regs1.length + 5 * (n2 * n2)) st) := by
                    intro rem
                    induction rem with
                    | zero =>
                        intro a b _ _ ha hb htot
                        have := idx_lt_sq ha hb
                        omega
                    | succ rem ihrem =>
                        intro a b rg nm ha hb htot hnml hrg_pre hrg_len hnm_lt hnm_val
                        -- Execute 5 micro-steps for entry `(a, b)`
                        let ia := skipIdxNat p a
                        let ib := skipIdxNat p b
                        have hia_eq : ia = (skipPair pFin ⟨a, ha⟩).val := by
                          dsimp only [ia]; rw [← hpval]; exact skipIdxNat_eq_skipPair pFin ⟨a, ha⟩
                        have hib_eq : ib = (skipPair pFin ⟨b, hb⟩).val := by
                          dsimp only [ib]; rw [← hpval]; exact skipIdxNat_eq_skipPair pFin ⟨b, hb⟩
                        have hia_lt : ia < n := by rw [hia_eq]; exact (skipPair pFin ⟨a, ha⟩).isLt
                        have hib_lt : ib < n := by rw [hib_eq]; exact (skipPair pFin ⟨b, hb⟩).isLt
                        have hrg_mat : ∀ idx, idx < mat.length →
                            rg.getD (mat.getD idx 0) 0 = regs.getD (mat.getD idx 0) 0 := by
                          intro idx hi
                          have hrlt : mat.getD idx 0 < regs.length := by
                            rw [List.getD_eq_getElem _ _ hi]
                            exact hmat_lt _ (List.getElem_mem hi)
                          rw [hrg_pre _ (by rw [hregs1_len]; omega), hregs1_get _ hrlt]
                        have hA0ia : rg.getD (mat.getD ia 0) 0 = A 0 (skipPair pFin ⟨a, ha⟩) := by
                          rw [hrg_mat ia (by
                            rw [hmat_len]; exact hia_lt.trans_le (Nat.le_mul_self n))]
                          simp only [A, matOfRegs, Fin.val_zero, zero_mul, zero_add, hia_eq]
                        have hA0ib : rg.getD (mat.getD ib 0) 0 = A 0 (skipPair pFin ⟨b, hb⟩) := by
                          rw [hrg_mat ib (by
                            rw [hmat_len]; exact hib_lt.trans_le (Nat.le_mul_self n))]
                          simp only [A, matOfRegs, Fin.val_zero, zero_mul, zero_add, hib_eq]
                        have hApia : rg.getD (mat.getD (p * n + ia) 0) 0 =
                            A pFin.succ (skipPair pFin ⟨a, ha⟩) := by
                          rw [hrg_mat (p * n + ia) (by rw [hmat_len]; exact idx_lt_sq hplt hia_lt)]
                          simp only [A, matOfRegs, n, hpval, hia_eq]
                        have hApib : rg.getD (mat.getD (p * n + ib) 0) 0 =
                            A pFin.succ (skipPair pFin ⟨b, hb⟩) := by
                          rw [hrg_mat (p * n + ib) (by rw [hmat_len]; exact idx_lt_sq hplt hib_lt)]
                          simp only [A, matOfRegs, n, hpval, hib_eq]
                        have hAiaib : rg.getD (mat.getD (ia * n + ib) 0) 0 =
                            A (skipPair pFin ⟨a, ha⟩) (skipPair pFin ⟨b, hb⟩) := by
                          rw [hrg_mat _ (by rw [hmat_len]; exact idx_lt_sq hia_lt hib_lt)]
                          simp only [A, matOfRegs, n, hia_eq, hib_eq]
                        have hA0p_rg : rg.getD (mat.getD p 0) 0 = A 0 pFin.succ := by
                          rw [hrg_mat p (by rw [hmat_len]; exact hplt.trans_le (Nat.le_mul_self n)),
                            hA0p]
                        let v0 := A 0 (skipPair pFin ⟨a, ha⟩) * A pFin.succ (skipPair pFin ⟨b, hb⟩)
                        let v1 := A pFin.succ (skipPair pFin ⟨a, ha⟩) * A 0 (skipPair pFin ⟨b, hb⟩)
                        let v2 := v0 - v1
                        let v3 := v2 / A 0 pFin.succ
                        let v4 := A (skipPair pFin ⟨a, ha⟩) (skipPair pFin ⟨b, hb⟩) - v3
                        let rg1 := rg ++ [v0]
                        let rg2 := rg1 ++ [v1]
                        let rg3 := rg2 ++ [v2]
                        let rg4 := rg3 ++ [v3]
                        let rg5 := rg4 ++ [v4]
                        have happ : ∀ (l : List K) (x : K) (r : ℕ), r < l.length →
                            (l ++ [x]).getD r 0 = l.getD r 0 := fun l x r hr => by
                          rw [List.getD_eq_getElem _ _ (by simp; omega),
                            List.getElem_append_left hr, List.getD_eq_getElem _ _ hr]
                        have hlast : ∀ (l : List K) (x : K), (l ++ [x]).getD l.length 0 = x := by
                          intro l x
                          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
                          simp
                        have hs0 : M.execOne Empty.elim
                            (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                              ((2, p), ((a, b), 0))))), rg)) =
                            .inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg1.length)),
                              ((2, p), ((a, b), 1))))), rg1) := by
                          exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0]; rfl)).trans
                            (by simp only [FieldOp.eval_mul, ← List.getD_eq_getElem?_getD, ia, ib,
                              hA0ia, hApib, rg1, List.length_append, List.length_singleton, v0])
                        have hmat_lt_rg : ∀ idx, idx < mat.length → mat.getD idx 0 < rg.length := by
                          intro idx hi; rw [List.getD_eq_getElem _ _ hi]
                          exact (hmat_lt _ (List.getElem_mem hi)).trans
                            (by rw [hrg_len, hregs1_len]; omega)
                        have hs1 : M.execOne Empty.elim
                            (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg1.length)),
                              ((2, p), ((a, b), 1))))), rg1)) =
                            .inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg2.length)),
                              ((2, p), ((a, b), 2))))), rg2) := by
                          have hl1 : mat.getD (p * n + ia) 0 < rg.length :=
                            hmat_lt_rg _ (by rw [hmat_len]; exact idx_lt_sq hplt hia_lt)
                          have hl2 : mat.getD ib 0 < rg.length :=
                            hmat_lt_rg _ (by
                              rw [hmat_len]; exact hib_lt.trans_le (Nat.le_mul_self n))
                          exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0]; rfl)).trans
                            (by simp only [FieldOp.eval_mul, ← List.getD_eq_getElem?_getD, ia, ib,
                              rg1, happ rg v0 _ hl1, happ rg v0 _ hl2, hApia, hA0ib, rg2,
                              List.length_append, List.length_singleton, v1])
                        have hs2 : M.execOne Empty.elim
                            (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg2.length)),
                              ((2, p), ((a, b), 2))))), rg2)) =
                            .inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg3.length)),
                              ((2, p), ((a, b), 3))))), rg3) := by
                          have hg0 : rg2.getD (rg2.length - 2) 0 = v0 := by
                            have h1 : rg2.length - 2 = rg.length := by simp [rg2, rg1]
                            rw [h1, show rg2 = rg1 ++ [v1] from rfl,
                              happ rg1 v1 rg.length (by simp [rg1]), hlast rg v0]
                          have hg1 : rg2.getD (rg2.length - 1) 0 = v1 := by
                            have h1 : rg2.length - 1 = rg1.length := by simp [rg2, rg1]
                            rw [h1]; exact hlast rg1 v1
                          exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0]; rfl)).trans
                            (by simp only [FieldOp.eval_sub, hg0, hg1, rg3, List.length_append,
                              List.length_singleton, v2])
                        have hs3 : M.execOne Empty.elim
                            (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg3.length)),
                              ((2, p), ((a, b), 3))))), rg3)) =
                            .inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg4.length)),
                              ((2, p), ((a, b), 4))))), rg4) := by
                          have hg2 : rg3.getD (rg3.length - 1) 0 = v2 := by
                            have h1 : rg3.length - 1 = rg2.length := by simp [rg3]
                            rw [h1]; exact hlast rg2 v2
                          have hlp : mat.getD p 0 < rg.length :=
                            hmat_lt_rg _ (by rw [hmat_len]; exact hplt.trans_le (Nat.le_mul_self n))
                          have hgp : rg3.getD (mat.getD p 0) 0 = A 0 pFin.succ := by
                            rw [show rg3 = rg2 ++ [v2] from rfl,
                              happ _ _ _ (by simp only [rg2, rg1, List.length_append,
                                List.length_singleton]; omega),
                              show rg2 = rg1 ++ [v1] from rfl,
                              happ _ _ _ (by simp only [rg1, List.length_append,
                                List.length_singleton]; omega),
                              show rg1 = rg ++ [v0] from rfl, happ _ _ _ hlp, hA0p_rg]
                          exact (M.execOne_inr_fop _ (by simp [hstep, pfStep, hn0]; rfl)).trans
                            (by simp only [FieldOp.eval_div, ← List.getD_eq_getElem?_getD, hg2, hgp,
                              rg4, List.length_append, List.length_singleton, v3])
                        have hrg4_ij : rg4.getD (mat.getD (ia * n + ib) 0) 0 =
                            A (skipPair pFin ⟨a, ha⟩) (skipPair pFin ⟨b, hb⟩) := by
                          have hl : mat.getD (ia * n + ib) 0 < rg.length :=
                            hmat_lt_rg _ (by rw [hmat_len]; exact idx_lt_sq hia_lt hib_lt)
                          rw [show rg4 = rg3 ++ [v3] from rfl,
                            happ _ _ _ (by simp only [rg3, rg2, rg1, List.length_append,
                              List.length_singleton]; omega),
                            show rg3 = rg2 ++ [v2] from rfl,
                            happ _ _ _ (by simp only [rg2, rg1, List.length_append,
                              List.length_singleton]; omega),
                            show rg2 = rg1 ++ [v1] from rfl,
                            happ _ _ _ (by simp only [rg1, List.length_append,
                              List.length_singleton]; omega),
                            show rg1 = rg ++ [v0] from rfl, happ _ _ _ hl, hAiaib]
                        have hrg4_v3 : rg4.getD (rg4.length - 1) 0 = v3 := by
                          have h1 : rg4.length - 1 = rg3.length := by simp [rg4]
                          rw [h1]; exact hlast rg3 v3
                        have hrg5_pre : ∀ r < rg.length, rg5.getD r 0 = rg.getD r 0 := by
                          intro r hr
                          rw [show rg5 = rg4 ++ [v4] from rfl,
                            happ _ _ _ (by simp [rg4, rg3, rg2, rg1]; omega),
                            show rg4 = rg3 ++ [v3] from rfl,
                            happ _ _ _ (by simp [rg3, rg2, rg1]; omega),
                            show rg3 = rg2 ++ [v2] from rfl, happ _ _ _ (by simp [rg2, rg1]; omega),
                            show rg2 = rg1 ++ [v1] from rfl, happ _ _ _ (by simp [rg1]; omega),
                            show rg1 = rg ++ [v0] from rfl, happ _ _ _ hr]
                        have hrg5_len : rg5.length = regs1.length + 5 * (a * n2 + b + 1) := by
                          simp [rg5, rg4, rg3, rg2, rg1, hrg_len]; omega
                        let nm' := nm ++ [rg4.length]
                        have hnm'_lt : ∀ r ∈ nm', r < rg5.length := fun r hr => by
                          rcases List.mem_append.mp hr with hr | hr
                          · exact (hnm_lt r hr).trans (by simp [rg5, rg4, rg3, rg2, rg1])
                          · rw [List.mem_singleton.mp hr]; simp [rg5]
                        have hnm'_val : ∀ idx < a * n2 + b + 1,
                            rg5.getD (nm'.getD idx 0) 0 = schurVal (idx / n2) (idx % n2) := by
                          intro idx hidx
                          by_cases hlt : idx < a * n2 + b
                          · have hgd : nm'.getD idx 0 = nm.getD idx 0 := by
                              rw [List.getD_eq_getElem _ _ (by simp [nm', hnml]; omega),
                                List.getElem_append_left (by omega),
                                List.getD_eq_getElem _ _ (by omega)]
                            rw [hgd, hrg5_pre _ (by
                              rw [List.getD_eq_getElem _ _ (by omega)]
                              exact hnm_lt _ (List.getElem_mem _)), hnm_val idx hlt]
                          · have heq : idx = a * n2 + b := by omega
                            subst heq
                            have hgd : nm'.getD (a * n2 + b) 0 = rg4.length := by
                              rw [List.getD_eq_getElem _ _ (by simp [nm', hnml]),
                                List.getElem_append_right (by omega)]; simp [hnml]
                            rw [hgd, show rg5 = rg4 ++ [v4] from rfl, hlast rg4 v4]
                            have hdiv : (a * n2 + b) / n2 = a := by
                              rw [Nat.mul_comm, Nat.mul_add_div (by omega),
                                Nat.div_eq_of_lt hb]; omega
                            have hmod : (a * n2 + b) % n2 = b := by
                              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
                            rw [hdiv, hmod]
                            simp [schurVal, ha, hb, schurSkew_entry, v4, v3, v2, v1, v0]
                        have hok_micro : ∀ s_idx ≤ 4,
                            pfStateOK 0 Nmax (regs1.length + 5 * (n2 * n2))
                              ([], ((n, (mat, nm)), ((regs.length, (neg', rg.length + s_idx)),
                                ((2, p), ((a, b), s_idx))))) := fun s_idx hs_le =>
                          pfStateOK_mk (by simp) hmn
                            (by rw [hmat_len]; exact Nat.mul_le_mul hmn hmn)
                            (by rw [hnml]; have : a * n2 + b ≤ n2 * n2 := by omega
                                exact this.trans (Nat.mul_le_mul (by omega) (by omega)))
                            (fun r hr => (hmat_lt r hr).le.trans (by rw [hregs1_len]; omega))
                            (fun r hr => (hnm_lt r hr).le.trans (by rw [hrg_len]; omega))
                            (by rw [hregs1_len]; omega) (by rw [hrg_len]; omega)
                            (by omega) (by omega) (by omega) (by omega) hs_le
                        have h5_ok : ∀ k < 5, ∃ st rg',
                            (M.execOne Empty.elim)^[k]
                              (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                                ((2, p), ((a, b), 0))))), rg)) = .inr (st, rg') ∧
                            st.1 = [] ∧
                            pfStateOK 0 Nmax (regs1.length + 5 * (n2 * n2)) st := by
                          intro k hk
                          have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                          rcases hcases with rfl | rfl | rfl | rfl | rfl
                          · exact ⟨_, rg, rfl, rfl, by simpa using hok_micro 0 (by omega)⟩
                          · exact ⟨_, rg1, by simpa using hs0, rfl, by
                              have := hok_micro 1 (by omega)
                              simpa [rg1] using this⟩
                          · refine ⟨([], ((n, (mat, nm)), ((regs.length, (neg', rg2.length)),
                                ((2, p), ((a, b), 2))))), rg2, ?_, rfl, ?_⟩
                            · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs0]
                              simpa using hs1
                            · have := hok_micro 2 (by omega)
                              simpa [rg2, rg1, Nat.add_assoc] using this
                          · refine ⟨([], ((n, (mat, nm)), ((regs.length, (neg', rg3.length)),
                                ((2, p), ((a, b), 3))))), rg3, ?_, rfl, ?_⟩
                            · rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hs0,
                                show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs1]
                              simpa using hs2
                            · have := hok_micro 3 (by omega)
                              simpa [rg3, rg2, rg1, Nat.add_assoc] using this
                          · refine ⟨([], ((n, (mat, nm)), ((regs.length, (neg', rg4.length)),
                                ((2, p), ((a, b), 4))))), rg4, ?_, rfl, ?_⟩
                            · rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply, hs0,
                                show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hs1,
                                show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs2]
                              simpa using hs3
                            · have := hok_micro 4 (by omega)
                              simpa [rg4, rg3, rg2, rg1, Nat.add_assoc] using this
                        -- Branch on `(a, b)` advance in micro-step 4
                        by_cases hb1 : b + 1 < n2
                        · have hs4 : M.execOne Empty.elim
                              (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg4.length)),
                                ((2, p), ((a, b), 4))))), rg4)) =
                              .inr (([], ((n, (mat, nm')), ((regs.length, (neg', rg5.length)),
                                ((2, p), ((a, b + 1), 0))))), rg5) := by
                            exact (M.execOne_inr_fop _
                              (by simp [hstep, pfStep, hn0, hn2_eq, hb1]; rfl)).trans
                              (by simp only [FieldOp.eval_sub, ← List.getD_eq_getElem?_getD, ia, ib,
                                hrg4_ij, hrg4_v3, rg5, nm', List.length_append,
                                List.length_singleton, v4])
                          have h5 : (M.execOne Empty.elim)^[5]
                              (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                                ((2, p), ((a, b), 0))))), rg)) =
                              .inr (([], ((n, (mat, nm')), ((regs.length, (neg', rg5.length)),
                                ((2, p), ((a, b + 1), 0))))), rg5) := by
                            rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply, hs0,
                              show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply, hs1,
                              show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hs2,
                              show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs3]
                            simpa using hs4
                          obtain ⟨rgEnd, nmEnd, hEnd, hLend, hPreEnd, hNmlEnd, hLtEnd, hValEnd,
                              hOkEnd⟩ :=
                            ihrem a (b + 1) rg5 nm' ha hb1 (by omega)
                              (by simp [nm', hnml]; omega)
                              (fun r hr =>
                                (hrg5_pre r (by rw [hrg_len]; omega)).trans (hrg_pre r hr))
                              (by rw [hrg5_len]; ring_nf) hnm'_lt
                              (by simpa [Nat.add_assoc] using hnm'_val)
                          refine ⟨rgEnd, nmEnd, ?_, hLend, hPreEnd, hNmlEnd, hLtEnd, hValEnd, ?_⟩
                          · rw [show 5 * (rem + 1) = 5 * rem + 5 from by omega,
                              Function.iterate_add_apply, h5]; exact hEnd
                          · intro k hk
                            by_cases hk5 : k < 5
                            · exact h5_ok k hk5
                            · rw [show k = (k - 5) + 5 from by omega,
                                Function.iterate_add_apply, h5]
                              exact hOkEnd (k - 5) (by omega)
                        · by_cases ha1 : a + 1 < n2
                          · have hidx_eq : (a + 1) * n2 + 0 = a * n2 + b + 1 := by
                              have hb_eq : b + 1 = n2 := by omega
                              rw [Nat.add_zero, Nat.succ_mul, ← hb_eq]; omega
                            have hs4 : M.execOne Empty.elim
                                (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg4.length)),
                                  ((2, p), ((a, b), 4))))), rg4)) =
                                .inr (([], ((n, (mat, nm')), ((regs.length, (neg', rg5.length)),
                                  ((2, p), ((a + 1, 0), 0))))), rg5) := by
                              exact (M.execOne_inr_fop _
                                (by simp [hstep, pfStep, hn0, hn2_eq, hb1, ha1]; rfl)).trans
                                (by simp only [FieldOp.eval_sub, ← List.getD_eq_getElem?_getD, ia,
                                  ib, hrg4_ij, hrg4_v3, rg5, nm', List.length_append,
                                  List.length_singleton, v4])
                            have h5 : (M.execOne Empty.elim)^[5]
                                (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                                  ((2, p), ((a, b), 0))))), rg)) =
                                .inr (([], ((n, (mat, nm')), ((regs.length, (neg', rg5.length)),
                                  ((2, p), ((a + 1, 0), 0))))), rg5) := by
                              rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply, hs0,
                                show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply, hs1,
                                show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hs2,
                                show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs3]
                              simpa using hs4
                            obtain ⟨rgEnd, nmEnd, hEnd, hLend, hPreEnd, hNmlEnd, hLtEnd, hValEnd,
                                hOkEnd⟩ :=
                              ihrem (a + 1) 0 rg5 nm' ha1 (by simp [n2, m1]) (by omega)
                                (by simp [nm', hnml]; omega)
                                (fun r hr =>
                                  (hrg5_pre r (by rw [hrg_len]; omega)).trans (hrg_pre r hr))
                                (by rw [hrg5_len, hidx_eq]) hnm'_lt
                                (by simpa [hidx_eq] using hnm'_val)
                            refine ⟨rgEnd, nmEnd, ?_, hLend, hPreEnd, hNmlEnd, hLtEnd, hValEnd, ?_⟩
                            · rw [show 5 * (rem + 1) = 5 * rem + 5 from by omega,
                                Function.iterate_add_apply, h5]; exact hEnd
                            · intro k hk
                              by_cases hk5 : k < 5
                              · exact h5_ok k hk5
                              · rw [show k = (k - 5) + 5 from by omega,
                                  Function.iterate_add_apply, h5]
                                exact hOkEnd (k - 5) (by omega)
                          · -- Last entry of `n2 × n2`!
                            have hrem0 : rem = 0 := by
                              have h1 : b + 1 = n2 := by omega
                              have h2 : a + 1 = n2 := by omega
                              have h3 : a * n2 + n2 = n2 * n2 := by
                                rw [← Nat.succ_mul, Nat.succ_eq_add_one, h2]
                              omega
                            subst hrem0
                            have htot_eq : a * n2 + b + 1 = n2 * n2 := by omega
                            have hs4 : M.execOne Empty.elim
                                (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg4.length)),
                                  ((2, p), ((a, b), 4))))), rg4)) =
                                .inr (([], ((n2, (nm', [])), ((regs.length, (neg', rg5.length)),
                                  ((0, 1), ((0, 0), 0))))), rg5) := by
                              exact (M.execOne_inr_fop _
                                (by simp [hstep, pfStep, hn0, hn2_eq, hb1, ha1]; rfl)).trans
                                (by simp only [FieldOp.eval_sub, ← List.getD_eq_getElem?_getD, ia,
                                  ib, hrg4_ij, hrg4_v3, rg5, nm', List.length_append,
                                  List.length_singleton, v4])
                            have h5 : (M.execOne Empty.elim)^[5]
                                (.inr (([], ((n, (mat, nm)), ((regs.length, (neg', rg.length)),
                                  ((2, p), ((a, b), 0))))), rg)) =
                                .inr (([], ((n2, (nm', [])), ((regs.length, (neg', rg5.length)),
                                  ((0, 1), ((0, 0), 0))))), rg5) := by
                              rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply, hs0,
                                show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply, hs1,
                                show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hs2,
                                show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hs3]
                              simpa using hs4
                            refine ⟨rg5, nm', by simpa using h5,
                              by rw [hrg5_len, htot_eq],
                              fun r hr =>
                                (hrg5_pre r (by rw [hrg_len]; omega)).trans (hrg_pre r hr),
                              by simp [nm', hnml]; omega,
                              hnm'_lt, by simpa [htot_eq] using hnm'_val,
                              fun k hk => h5_ok k (by omega)⟩
                  -- Run `hbuild` from `(0, 0)` with `rem = n2 * n2`, then invoke `ih`!
                  obtain ⟨rgEnd, nmEnd, hBuildRun, hLend, hPreEnd, hNmlEnd, hLtEnd, hValEnd,
                      hOkBuild⟩ :=
                    hbuild (n2 * n2) 0 0 regs1 [] (by simp [n2, m1]) (by simp [n2, m1])
                      (by simp) (by simp) (fun _ _ => rfl) (by simp) (by simp) (by simp)
                  have hMatEq : matOfRegs rgEnd nmEnd m1 = schurSkew A pFin := by
                    ext i j
                    simp only [matOfRegs]
                    have hidx : i.val * n2 + j.val < n2 * n2 := idx_lt_sq i.isLt j.isLt
                    have hv := hValEnd (i.val * n2 + j.val) hidx
                    have hdiv : (i.val * n2 + j.val) / n2 = i.val := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by simp [n2, m1]),
                        Nat.div_eq_of_lt j.isLt]; omega
                    have hmod : (i.val * n2 + j.val) % n2 = j.val := by
                      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                    rw [hdiv, hmod] at hv
                    simpa [n2, schurVal, i.isLt, j.isLt] using hv
                  have hrgEnd0 : rgEnd.getD 0 0 = 0 := by
                    rw [hPreEnd 0 (by rw [hregs1_len]; omega),
                      hregs1_get 0 (by omega), hregs0]
                  have hrgEnd_acc : rgEnd.getD regs.length 0 = regs1.getD regs.length 0 :=
                    hPreEnd regs.length (by rw [hregs1_len]; omega)
                  obtain ⟨tRest, htRest, hRestRun, hOkRest⟩ :=
                    ih rgEnd nmEnd regs.length neg' hrgEnd0 (by omega) hNmlEnd hLtEnd
                      (by rw [hLend, hregs1_len]; omega)
                      (by rw [hMatEq]; exact isSkewSym_schurSkew hskew pFin)
                  rw [hMatEq, hrgEnd_acc, hacc_val] at hRestRun
                  have hbound_tot : tRest + (5 * (n2 * n2) + 2) ≤
                      (d + 1) + 1 + 5 * (2 * m1) * (2 * m1) + (10 * m1 ^ 3 + 3) := by
                    have h1 : n2 = 2 * m1 := rfl
                    have h2 : 5 * (n2 * n2) = 5 * (2 * m1) * (2 * m1) := by rw [h1]; ring
                    have h3 : (m' + 1) ^ 3 = m1 ^ 3 := rfl
                    omega
                  refine ⟨tRest + (5 * (n2 * n2) + 2), hbound_tot, ?_, ?_⟩
                  · rw [Function.iterate_add_apply,
                      show 5 * (n2 * n2) + 2 = 5 * (n2 * n2) + 1 + 1 from rfl,
                      Function.iterate_succ_apply, hstep_fzero,
                      Function.iterate_succ_apply, hstep_m1, hBuildRun]
                    exact hRestRun
                  · intro k hk
                    by_cases hk0 : k = 0
                    · subst hk0; exact ⟨_, regs, rfl, rfl, hok_scan 0 (by omega)⟩
                    · by_cases hk1 : k = 1
                      · subst hk1
                        exact ⟨_, regs, by simpa using hstep_fzero, rfl, hok_scan 1 (by omega)⟩
                      · by_cases hkB : k - 2 < 5 * (n2 * n2)
                        · rw [show k = (k - 2) + 1 + 1 from by omega,
                            Function.iterate_succ_apply, hstep_fzero,
                            Function.iterate_succ_apply, hstep_m1]
                          obtain ⟨st, rg', hrg', hst1, hst_ok⟩ := hOkBuild (k - 2) hkB
                          have hRle : regs1.length + 5 * (n2 * n2) ≤
                              regs.length + 10 * (m1 + 1) ^ 3 + 3 := by
                            rw [hregs1_len]
                            have hsq : n2 * n2 = 4 * m1 ^ 2 := by dsimp only [n2]; ring
                            have hcub : (m1 + 1) ^ 3 = m1 ^ 3 + 3 * m1 ^ 2 + 3 * m1 + 1 := by ring
                            omega
                          exact ⟨st, rg', hrg', hst1, pfStateOK_mono le_rfl hRle hst_ok⟩
                        · rw [show k = (k - (5 * (n2 * n2) + 2)) + (5 * (n2 * n2) + 2) from
                              by omega, Function.iterate_add_apply,
                            show 5 * (n2 * n2) + 2 = 5 * (n2 * n2) + 1 + 1 from rfl,
                            Function.iterate_succ_apply, hstep_fzero,
                            Function.iterate_succ_apply, hstep_m1, hBuildRun]
                          obtain ⟨st, rg', hrg', hst1, hst_ok⟩ :=
                            hOkRest (k - (5 * (n2 * n2) + 2)) (by omega)
                          have hRle : rgEnd.length + 10 * m1 ^ 3 + 3 ≤
                              regs.length + 10 * (m1 + 1) ^ 3 + 3 := by
                            rw [hLend, hregs1_len]
                            have hsq : n2 * n2 = 4 * m1 ^ 2 := by dsimp only [n2]; ring
                            have hcub : (m1 + 1) ^ 3 = m1 ^ 3 + 3 * m1 ^ 2 + 3 * m1 + 1 := by ring
                            omega
                          exact ⟨st, rg', hrg', hst1, pfStateOK_mono le_rfl hRle hst_ok⟩
      obtain ⟨t, ht, heval, hok⟩ := hscan 1 (by omega) (by omega) (fun j hj => by omega)
      have ht' : t ≤ 10 * (m + 1) ^ 3 + 3 := by
        have hn_sub : n - 1 + 1 = 2 * (m + 1) := by simp only [n]; omega
        rw [hn_sub] at ht
        nlinarith only [ht]
      exact ⟨t, ht', heval, hok⟩

/-- **Polynomial-time BSS Pfaffian theorem**: any polynomial-time compiler producing an SLP that
initializes a `(2 * m) × (2 * m)` skew-symmetric register matrix `A`, an accumulator register `acc`,
and a sign bit `neg` yields a `BSSPolyTime` algorithm evaluating `± regs[acc] * pfaffian A`. -/
theorem BSSPolyTime.of_slp_pfaffian {K : Type*} [Field K] [NeZero (2 : K)] {α : Type}
    {encA : α ↪ List Bool} {f : α → K}
    (consts : List K) (hconsts0 : consts.getD 0 0 = 0) (hconsts_pos : 0 < consts.length)
    (compile : α → List (SLPOp Empty) × ((ℕ × List ℕ) × (ℕ × Bool)))
    (hcomp : ComputableInPolyTime compile encA
      (encPair (encList (encSLPOp encEmpty))
        (encPair (encPair encNat (encList encNat)) (encPair encNat encBool))))
    (hvalid : ∀ a,
      let res := compile a
      let prog := res.1
      let m := res.2.1.1
      let mat := res.2.1.2
      let acc := res.2.2.1
      let regs := evalSLPRegs Empty.elim consts prog
      mat.length = (2 * m) * (2 * m) ∧
      (∀ r ∈ mat, r < regs.length) ∧
      acc < regs.length ∧
      IsSkewSym (matOfRegs regs mat m))
    (heval : ∀ a,
      let res := compile a
      let prog := res.1
      let m := res.2.1.1
      let mat := res.2.1.2
      let acc := res.2.2.1
      let neg := res.2.2.2
      let regs := evalSLPRegs Empty.elim consts prog
      f a = (if neg then (-1 : K) else 1) * regs.getD acc 0 *
        pfaffian (matOfRegs regs mat m)) :
    BSSPolyTime K encA f := by
  let encOut := encPair (encList (encSLPOp encEmpty))
    (encPair (encPair encNat (encList encNat)) (encPair encNat encBool))
  obtain ⟨P, hP⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le hcomp Polynomial.X
  let initFn : α → PfState := fun a =>
    let res := compile a
    (res.1, ((2 * res.2.1.1, (res.2.1.2, [])),
      ((res.2.2.1, (res.2.2.2, consts.length)), ((0, 1), ((0, 0), 0)))))
  have hinit : ComputableInPolyTime initFn encA encPfState := by
    have hProg : ComputableInPolyTime (fun a => (compile a).1)
        encA (encList (encSLPOp encEmpty)) := (ComputableInPolyTime.fst _ _).comp hcomp
    have hR : ComputableInPolyTime (fun a => (compile a).2)
        encA (encPair (encPair encNat (encList encNat)) (encPair encNat encBool)) :=
      (ComputableInPolyTime.snd _ _).comp hcomp
    have hM : ComputableInPolyTime (fun a => (compile a).2.1.1) encA encNat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hR)
    have h2M : ComputableInPolyTime (fun a => 2 * (compile a).2.1.1) encA encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hM)
    have hMat : ComputableInPolyTime (fun a => (compile a).2.1.2) encA (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hR)
    have hAcc : ComputableInPolyTime (fun a => (compile a).2.2.1) encA encNat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hR)
    have hNeg : ComputableInPolyTime (fun a => (compile a).2.2.2) encA encBool :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hR)
    exact hProg.prod
      ((h2M.prod (hMat.prod (ComputableInPolyTime.const []))).prod
        ((hAcc.prod (hNeg.prod (ComputableInPolyTime.const consts.length))).prod
          ((ComputableInPolyTime.const (0, 1)).prod (ComputableInPolyTime.const ((0, 0), 0)))))
  let B : Polynomial ℕ := P + Polynomial.C (consts.length + 10)
  let timeBound : Polynomial ℕ := B + Polynomial.C 10 * B ^ 3 + Polynomial.C 10
  let stateBound : Polynomial ℕ :=
    Polynomial.C 2 * B + Polynomial.C 200 * (B ^ 2 + Polynomial.C 1) *
      (Polynomial.C consts.length + B + Polynomial.C 10 * B ^ 3 + B + Polynomial.C 20) +
    Polynomial.C 600
  let M : BSSOracleMachine K encA encEmpty :=
    pfMachine consts initFn hinit timeBound stateBound
  have hBounds : ∀ a,
      (encList (encSLPOp encEmpty) (compile a).1).length ≤ P.eval (encA a).length ∧
      (compile a).1.length ≤ P.eval (encA a).length ∧
      (compile a).2.1.2.length ≤ P.eval (encA a).length ∧
      2 * (compile a).2.1.1 ≤ P.eval (encA a).length := by
    intro a
    set res := compile a
    have hPev : (encOut res).length ≤ P.eval (encA a).length := by
      simpa only [Polynomial.eval_X] using hP a
    have hProgEnc : (encList (encSLPOp encEmpty) res.1).length ≤ P.eval (encA a).length :=
      (length_le_encPair_left (encList (encSLPOp encEmpty))
        (encPair (encPair encNat (encList encNat)) (encPair encNat encBool)) res).trans hPev
    have hListLe {γ : Type} (encG : γ ↪ List Bool) :
        ∀ l : List γ, l.length ≤ (encList encG l).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
          rw [length_encList, List.map_cons, List.sum_cons, List.length_cons]
          rw [length_encList] at ih; omega
    have hProgLen : res.1.length ≤ P.eval (encA a).length :=
      (hListLe (encSLPOp encEmpty) res.1).trans hProgEnc
    have hMatEnc : (encList encNat res.2.1.2).length ≤ P.eval (encA a).length := by
      have h1 := length_le_encPair_right (encList (encSLPOp encEmpty))
        (encPair (encPair encNat (encList encNat)) (encPair encNat encBool)) res
      have h2 := length_le_encPair_left (encPair encNat (encList encNat))
        (encPair encNat encBool) res.2
      have h3 := length_le_encPair_right encNat (encList encNat) res.2.1
      exact (h3.trans (h2.trans h1)).trans hPev
    have hMatLenB : res.2.1.2.length ≤ P.eval (encA a).length :=
      (hListLe encNat res.2.1.2).trans hMatEnc
    have hmlen := (hvalid a).1
    change res.2.1.2.length = (2 * res.2.1.1) * (2 * res.2.1.1) at hmlen
    have h2mB : 2 * res.2.1.1 ≤ P.eval (encA a).length := by
      have : 2 * res.2.1.1 ≤ (2 * res.2.1.1) * (2 * res.2.1.1) := Nat.le_mul_self _
      omega
    exact ⟨hProgEnc, hProgLen, hMatLenB, h2mB⟩
  refine ⟨M, ?_, ?_⟩
  · -- Correctness at `timeBound.eval (encA a).length`
    intro a
    set res := compile a
    set prog := res.1
    set m := res.2.1.1
    set mat := res.2.1.2
    set acc := res.2.2.1
    set neg := res.2.2.2
    obtain ⟨hmlen, hmlt, hacclt, hskew⟩ := hvalid a
    obtain ⟨_, hProgLen, _, h2mB⟩ := hBounds a
    change prog.length ≤ P.eval (encA a).length at hProgLen
    change 2 * m ≤ P.eval (encA a).length at h2mB
    -- Run SLP prefix
    have hslp : ∀ (p1 p2 : List (SLPOp Empty)) (rg : List K),
        (M.execOne Empty.elim)^[p1.length]
          (.inr ((p1 ++ p2, ((2 * m, (mat, [])), ((acc, (neg, rg.length)),
            ((0, 1), ((0, 0), 0))))), rg)) =
          .inr ((p2, ((2 * m, (mat, [])), ((acc, (neg, (evalSLPRegs Empty.elim rg p1).length)),
            ((0, 1), ((0, 0), 0))))), evalSLPRegs Empty.elim rg p1) := by
      intro p1
      induction p1 with
      | nil => intro _ _; rfl
      | cons op tl ih =>
          intro p2 rg
          cases op with
          | query q => exact q.elim
          | fop fop i j =>
              rw [List.length_cons, List.cons_append, Function.iterate_succ_apply,
                evalSLPRegs_cons_fop]
              have h1 : M.execOne Empty.elim
                  (.inr ((SLPOp.fop fop i j :: (tl ++ p2), ((2 * m, (mat, [])),
                    ((acc, (neg, rg.length)), ((0, 1), ((0, 0), 0))))), rg)) =
                  .inr ((tl ++ p2, ((2 * m, (mat, [])),
                    ((acc, (neg, rg.length + 1)), ((0, 1), ((0, 0), 0))))),
                    rg ++ [fop.eval (rg.getD i 0) (rg.getD j 0)]) :=
                M.execOne_inr_fop _ (by simp [M, pfMachine, pfStep])
              rw [h1]
              have hlen :
                  (rg ++ [fop.eval (rg.getD i 0) (rg.getD j 0)]).length = rg.length + 1 := by
                simp
              rw [← hlen]
              exact ih p2 (rg ++ [fop.eval (rg.getD i 0) (rg.getD j 0)])
    have hslp0 := hslp prog [] consts
    rw [List.append_nil] at hslp0
    set regs0 := evalSLPRegs Empty.elim consts prog
    have hregs0_0 : regs0.getD 0 0 = 0 :=
      (evalSLPRegs_getD_prefix Empty.elim consts prog hconsts_pos).trans hconsts0
    obtain ⟨tElim, htElim, hElim, _⟩ :=
      pfMachine_elim_run consts initFn hinit timeBound stateBound (B.eval (encA a).length)
        m regs0 mat acc neg hregs0_0 (by simp [B]; omega) hmlen hmlt hacclt hskew
    have hTotal : M.configAt Empty.elim a (tElim + prog.length) = .inl (f a) := by
      rw [M.configAt_add, show prog.length = prog.length + 0 from rfl, M.configAt_add,
        M.configAt_zero_eq_inr]
      change (M.execOne Empty.elim)^[tElim]
        ((M.execOne Empty.elim)^[prog.length]
          (.inr ((prog, ((2 * m, (mat, [])), ((acc, (neg, consts.length)),
            ((0, 1), ((0, 0), 0))))), consts))) = .inl (f a)
      rw [hslp0, hElim, heval a]
    refine BSSOracleMachine.configAt_inl_mono hTotal ?_
    simp only [M, pfMachine, timeBound, B, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C]
    have hmb : m ≤ P.eval (encA a).length + (consts.length + 10) := by omega
    have hpow : m ^ 3 ≤ (P.eval (encA a).length + (consts.length + 10)) ^ 3 :=
      Nat.pow_le_pow_left hmb 3
    omega
  · -- Polynomial discrete-state bound at every step `t ≤ timeBound.eval (encA a).length`
    intro a t ht
    set res := compile a
    set prog := res.1
    set m := res.2.1.1
    set mat := res.2.1.2
    set acc := res.2.2.1
    set neg := res.2.2.2
    obtain ⟨hmlen, hmlt, hacclt, hskew⟩ := hvalid a
    obtain ⟨hProgEnc, hProgLen, _, h2mB⟩ := hBounds a
    change (encList (encSLPOp encEmpty) prog).length ≤ P.eval (encA a).length at hProgEnc
    change prog.length ≤ P.eval (encA a).length at hProgLen
    change 2 * m ≤ P.eval (encA a).length at h2mB
    have hslp_step : ∀ (k : ℕ), k ≤ prog.length →
        ∃ rg,
          M.configAt Empty.elim a k =
            .inr ((prog.drop k, ((2 * m, (mat, [])),
              ((acc, (neg, rg.length)), ((0, 1), ((0, 0), 0))))), rg) ∧
          rg.length = consts.length + k ∧
          rg = evalSLPRegs Empty.elim consts (prog.take k) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨consts, rfl, by simp, rfl⟩
      | succ k ihk =>
          intro hk
          obtain ⟨rg, hcfg, hrgl, hrgeq⟩ := ihk (by omega)
          have hdrop : prog.drop k = prog[k]'(by omega) :: prog.drop (k + 1) :=
            List.drop_eq_getElem_cons (by omega)
          cases hop : prog[k]'(by omega) with
          | query q => exact q.elim
          | fop fop i j =>
              refine ⟨rg ++ [fop.eval (rg.getD i 0) (rg.getD j 0)], ?_, by simp [hrgl]; omega, ?_⟩
              · rw [BSSOracleMachine.configAt_succ, hcfg]
                exact (M.execOne_inr_fop _
                  (by simp [M, pfMachine, pfStep, hdrop, hop]; rfl)).trans
                  (by simp [hrgl, Nat.add_assoc])
              · rw [List.take_succ_eq_append_getElem (by omega), evalSLPRegs_append, ← hrgeq, hop]
                rfl
    set bVal := B.eval (encA a).length
    have hbGeP : P.eval (encA a).length ≤ bVal := by simp [bVal, B]
    have hregs0_len : (evalSLPRegs Empty.elim consts prog).length = consts.length + prog.length :=
      evalSLPRegs_length Empty.elim consts prog
    have hStateStep : 2 * bVal + 200 * (bVal * bVal + 1) *
        (consts.length + bVal + 10 * bVal ^ 3 + 3 + bVal + 10) + 500 ≤
        stateBound.eval (encA a).length := by
      simp only [stateBound, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C]
      change 2 * bVal + 200 * (bVal * bVal + 1) *
          (consts.length + bVal + 10 * bVal ^ 3 + 3 + bVal + 10) + 500 ≤
        2 * bVal + 200 * (bVal ^ 2 + 1) *
          (consts.length + bVal + 10 * bVal ^ 3 + bVal + 20) + 600
      have hsq : bVal * bVal = bVal ^ 2 := by ring
      rw [hsq]
      have hmul : 200 * (bVal ^ 2 + 1) * (consts.length + bVal + 10 * bVal ^ 3 + 3 + bVal + 10) ≤
          200 * (bVal ^ 2 + 1) * (consts.length + bVal + 10 * bVal ^ 3 + bVal + 20) :=
        Nat.mul_le_mul_left _ (by omega)
      exact Nat.add_le_add (Nat.add_le_add le_rfl hmul) (by decide)
    by_cases ht1 : t ≤ prog.length
    · obtain ⟨rg, hcfg, hrgl, _⟩ := hslp_step t ht1
      have hlen_eq : M.configStateLen (M.configAt Empty.elim a t) =
          (encPfState (prog.drop t, ((2 * m, (mat, [])),
            ((acc, (neg, rg.length)), ((0, 1), ((0, 0), 0)))))).length :=
        hcfg ▸ BSSOracleMachine.configStateLen_inr M _ rg
      rw [hlen_eq]
      have hdropEnc : (encList (encSLPOp encEmpty) (prog.drop t)).length ≤ bVal := by
        have hdrop_le : ∀ (l : List (SLPOp Empty)) (k : ℕ),
            (encList (encSLPOp encEmpty) (l.drop k)).length ≤
              (encList (encSLPOp encEmpty) l).length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons x xs ih =>
              intro k; cases k with
              | zero => simp
              | succ k' =>
                  simp only [List.drop_succ_cons]
                  refine (ih k').trans ?_
                  rw [length_encList, length_encList, List.map_cons, List.sum_cons]; omega
        exact ((hdrop_le prog t).trans hProgEnc).trans hbGeP
      have hok : pfStateOK bVal bVal (consts.length + bVal + 10 * bVal ^ 3 + 3)
          (prog.drop t, ((2 * m, (mat, [])),
            ((acc, (neg, rg.length)), ((0, 1), ((0, 0), 0))))) :=
        pfStateOK_mk (by simp; omega) (by omega)
          (by change mat.length = (2 * m) * (2 * m) at hmlen
              rw [hmlen]; exact Nat.mul_le_mul (by omega) (by omega)) (by simp)
          (fun r hr => (hmlt r hr).le.trans (by rw [hregs0_len]; omega)) (by simp)
          (hacclt.le.trans (by rw [hregs0_len]; omega)) (by rw [hrgl]; omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (encPfState_length_bound hdropEnc hok).trans hStateStep
    · -- In the Schur-complement phase (`t > prog.length`)
      obtain ⟨rg0, hcfg0, _, hrgeq0⟩ := hslp_step prog.length le_rfl
      have hdrop0 : prog.drop prog.length = [] := List.drop_length
      have htake0 : prog.take prog.length = prog := List.take_length
      rw [hdrop0] at hcfg0
      rw [htake0] at hrgeq0
      set regs0 := evalSLPRegs Empty.elim consts prog
      have hregs0_0 : regs0.getD 0 0 = 0 :=
        (evalSLPRegs_getD_prefix Empty.elim consts prog hconsts_pos).trans hconsts0
      obtain ⟨tElim, htElim, hElim, hOkElim⟩ :=
        pfMachine_elim_run consts initFn hinit timeBound stateBound bVal m regs0 mat acc neg
          hregs0_0 (by omega) hmlen hmlt hacclt hskew
      have hcfg_t : M.configAt Empty.elim a t =
          (M.execOne Empty.elim)^[t - prog.length]
            (.inr (([], ((2 * m, (mat, [])), ((acc, (neg, regs0.length)),
              ((0, 1), ((0, 0), 0))))), regs0)) := by
        have h1 : t = (t - prog.length) + prog.length := by omega
        conv_lhs => rw [h1, M.configAt_add]
        rw [hcfg0, hrgeq0]
      by_cases hlt : t - prog.length < tElim
      · obtain ⟨st, rg', hst, hst1, hok⟩ := hOkElim (t - prog.length) hlt
        rw [hcfg_t, hst, BSSOracleMachine.configStateLen_inr]
        have hnil : (encList (encSLPOp encEmpty) st.1).length ≤ bVal := by
          rw [hst1]; simp [bVal, B]
        have hok' : pfStateOK bVal bVal (consts.length + bVal + 10 * bVal ^ 3 + 3) st := by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hok
          have hmb : m ≤ bVal := by omega
          have hpow : m ^ 3 ≤ bVal ^ 3 := Nat.pow_le_pow_left hmb 3
          have hRle : regs0.length + 10 * m ^ 3 + 3 ≤ consts.length + bVal + 10 * bVal ^ 3 + 3 := by
            rw [hregs0_len]; omega
          exact ⟨h1.trans (Nat.zero_le _), h2, h3, h4,
            fun r hr => (h5 r hr).trans hRle, fun r hr => (h6 r hr).trans hRle,
            h7.trans hRle, h8.trans hRle, h9, h10, h11, h12, h13⟩
        exact (encPfState_length_bound hnil hok').trans hStateStep
      · have hhalted : M.configAt Empty.elim a t =
            .inl ((if neg then (-1 : K) else 1) * regs0.getD acc 0 *
              pfaffian (matOfRegs regs0 mat m)) := by
          have h1 : M.configAt Empty.elim a (tElim + prog.length) =
              .inl ((if neg then (-1 : K) else 1) * regs0.getD acc 0 *
                pfaffian (matOfRegs regs0 mat m)) := by
            rw [M.configAt_add, hcfg0, hrgeq0, hElim]
          exact BSSOracleMachine.configAt_inl_mono h1 (by omega)
        rw [hhalted, BSSOracleMachine.configStateLen_inl]
        exact Nat.zero_le _

end Papers.arxiv_1001_0464
