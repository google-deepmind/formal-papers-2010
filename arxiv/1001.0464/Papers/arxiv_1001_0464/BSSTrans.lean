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

public import Papers.arxiv_1001_0464.BSS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transitivity and `#P`-Hardness Closure of BSS Oracle Reductions

Proves transitivity (`BSSOracleReducible.trans`) of polynomial-time Blum-Shub-Smale Turing
reductions by constructing a composite BSS oracle machine that simulates an outer machine `M₁`
and expands each oracle query of `M₁` inline using an inner subroutine machine `M₂`.

## Main results

* `Papers.«arxiv-1001.0464».BSSOracleReducible.trans`: `f ≤_T^BSS g` and `g ≤_T^BSS h` imply
  `f ≤_T^BSS h`.
* `Papers.«arxiv-1001.0464».BSSOracleReducible.comp_polyTime`: oracle elimination when the oracle
  is in `BSSPolyTime`.
* `Papers.«arxiv-1001.0464».BSSSharpPHard.trans`, `.of_sharpPHard`,
  `.polyTime_implies_sharpP_subset_bssPolyTime`: `#P`-hardness closure under BSS reductions.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Turing.MultiTapeTM

private theorem polynomial_eval_mono {p : Polynomial ℕ} {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private def remapIdx (c1 c2 base nextReg r : ℕ) : ℕ :=
  if r < c2 then 1 + c1 + r else if base + (r - c2) < nextReg then base + (r - c2) else 0

private theorem remapIdx_lt {c1 c2 base nextReg r : ℕ} (h : 1 + c1 + c2 ≤ nextReg) :
    remapIdx c1 c2 base nextReg r < nextReg := by
  dsimp only [remapIdx]
  split_ifs <;> omega

private theorem computableInPolyTime_remapIdx (c1 c2 : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => remapIdx c1 c2 p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let E := encPair (encPair encNat encNat) encNat
  have hBase : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) E encNat :=
    (ComputableInPolyTime.fst _ _).fst'
  have hNext : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) E encNat :=
    (ComputableInPolyTime.fst _ _).snd'
  have hR : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hSub : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 - c2) E encNat :=
    ComputableInPolyTime.binary_sub.comp (hR.prod (ComputableInPolyTime.const c2))
  have hIdx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + (p.2 - c2)) E encNat :=
    ComputableInPolyTime.binary_add.comp (hBase.prod hSub)
  have hC1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < c2)) E encBool :=
    ComputableInPolyTime.binary_lt.comp (hR.prod (ComputableInPolyTime.const c2))
  have hC2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.1.1 + (p.2 - c2) < p.1.2))
      E encBool :=
    ComputableInPolyTime.binary_lt.comp (hIdx.prod hNext)
  have hThen : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 1 + c1 + p.2) E encNat :=
    ComputableInPolyTime.binary_add.comp ((ComputableInPolyTime.const (1 + c1)).prod hR)
  have hInner := ComputableInPolyTime.ite' hC2 hIdx (ComputableInPolyTime.const 0)
  have hOuter := ComputableInPolyTime.ite' hC1 hThen hInner
  have heq :
      (fun p : (ℕ × ℕ) × ℕ =>
        if decide (p.2 < c2) = true then 1 + c1 + p.2
        else if decide (p.1.1 + (p.2 - c2) < p.1.2) = true then p.1.1 + (p.2 - c2) else 0) =
      (fun p : (ℕ × ℕ) × ℕ => remapIdx c1 c2 p.1.1 p.1.2 p.2) := by
    funext p
    simp [remapIdx]
  rwa [← heq]

private abbrev CompState (S₁ S₂ : Type) : Type :=
  (S₁ × (List ℕ × ℕ)) × Option (S₂ × ℕ)

private abbrev encCompState {S₁ S₂ : Type} (e₁ : S₁ ↪ List Bool) (e₂ : S₂ ↪ List Bool) :
    CompState S₁ S₂ ↪ List Bool :=
  encPair (encPair e₁ (encPair (encList encNat) encNat)) (encOption (encPair e₂ encNat))

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length)
    (d : α) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private theorem list_getD_append_singleton_self {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem list_getD_append_singleton_of_gt {α : Type*} (l : List α) (x d : α) {i : ℕ}
    (hi : l.length + 1 ≤ i) : (l ++ [x]).getD i d = d :=
  List.getD_eq_default _ _ (by simp; omega)

private theorem remapIdx_append_eq {K : Type*} [Field K] {c1 c2 base : ℕ}
    {regs' regs₂ : List K} (v : K)
    (hc12 : 1 + c1 + c2 ≤ regs'.length)
    (hlen : regs'.length = base + (regs₂.length - c2))
    (hc2 : c2 ≤ regs₂.length)
    (hzero : regs'.getD 0 0 = 0)
    (hmap : ∀ r, regs'.getD (remapIdx c1 c2 base regs'.length r) 0 = regs₂.getD r 0) (r : ℕ) :
    (regs' ++ [v]).getD (remapIdx c1 c2 base (regs' ++ [v]).length r) 0 =
      (regs₂ ++ [v]).getD r 0 := by
  dsimp only [remapIdx]
  split_ifs with hr hlt
  · rw [list_getD_append_left _ _ (by omega), list_getD_append_left _ _ (by omega)]
    have := hmap r
    simpa [remapIdx, hr] using this
  · by_cases hr2 : r < regs₂.length
    · have h1 : base + (r - c2) < regs'.length := by omega
      rw [list_getD_append_left _ _ h1, list_getD_append_left _ _ hr2]
      have := hmap r
      simpa [remapIdx, hr, h1] using this
    · have hreq : r = regs₂.length := by simp at hlt; omega
      subst hreq
      have h1 : base + (regs₂.length - c2) = regs'.length := hlen.symm
      rw [h1, list_getD_append_singleton_self, list_getD_append_singleton_self]
  · have hgt : regs₂.length + 1 ≤ r := by simp at hlt; omega
    rw [list_getD_append_left _ _ (by omega), hzero, list_getD_append_singleton_of_gt _ _ _ hgt]

private def compStepFn {K : Type*} [Field K] {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (M₁ : BSSOracleMachine K encA encB) (M₂ : BSSOracleMachine K encB encC) :
    CompState M₁.State M₂.State → BSSAction (CompState M₁.State M₂.State) γ :=
  fun st =>
    let c1 := M₁.consts.length
    let c2 := M₂.consts.length
    match st.2 with
    | none =>
        let s₁ := st.1.1
        let m1Regs := st.1.2.1
        let nextReg := st.1.2.2
        match M₁.step s₁ with
        | .halt r => .halt (m1Regs.getD r 0)
        | .noop s₁' => .noop ((s₁', (m1Regs, nextReg)), none)
        | .fop op i j s₁' =>
            .fop op (m1Regs.getD i 0) (m1Regs.getD j 0)
              ((s₁', (m1Regs ++ [nextReg], nextReg + 1)), none)
        | .fzero r s0 s1 =>
            .fzero (m1Regs.getD r 0)
              ((s0, (m1Regs, nextReg)), none)
              ((s1, (m1Regs, nextReg)), none)
        | .query q s₁' =>
            .noop ((s₁', (m1Regs, nextReg)), some (M₂.init q, nextReg))
    | some (s₂, base) =>
        let s₁' := st.1.1
        let m1Regs := st.1.2.1
        let nextReg := st.1.2.2
        match M₂.step s₂ with
        | .halt r₂ =>
            .noop ((s₁', (m1Regs ++ [remapIdx c1 c2 base nextReg r₂], nextReg)), none)
        | .noop s₂' =>
            .noop ((s₁', (m1Regs, nextReg)), some (s₂', base))
        | .fop op i j s₂' =>
            .fop op (remapIdx c1 c2 base nextReg i) (remapIdx c1 c2 base nextReg j)
              ((s₁', (m1Regs, nextReg + 1)), some (s₂', base))
        | .fzero r s0 s1 =>
            .fzero (remapIdx c1 c2 base nextReg r)
              ((s₁', (m1Regs, nextReg)), some (s0, base))
              ((s₁', (m1Regs, nextReg)), some (s1, base))
        | .query q₂ s₂' =>
            .query q₂ ((s₁', (m1Regs, nextReg + 1)), some (s₂', base))

private theorem computableInPolyTime_compStepFn {K : Type*} [Field K] {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (M₁ : BSSOracleMachine K encA encB) (M₂ : BSSOracleMachine K encB encC) :
    ComputableInPolyTime (compStepFn M₁ M₂)
      (encCompState M₁.encState M₂.encState)
      (encBSSAction (encCompState M₁.encState M₂.encState) encC) := by
  let c1 := M₁.consts.length
  let c2 := M₂.consts.length
  let encCS := encCompState M₁.encState M₂.encState
  have hGetD : ComputableInPolyTime
      (fun p : CompState M₁.State M₂.State × ℕ => p.1.1.2.1.getD p.2 0)
      (encPair encCS encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0 (encL := encList encNat)
      (ComputableInPolyTime.fst encCS encNat).fst'.snd'.fst'
      (ComputableInPolyTime.snd encCS encNat)
  have hNone : ComputableInPolyTime
      (fun st : CompState M₁.State M₂.State =>
        match M₁.step st.1.1 with
        | .halt r =>
            BSSAction.halt (S := CompState M₁.State M₂.State) (β := γ) (st.1.2.1.getD r 0)
        | .noop s₁' => .noop ((s₁', (st.1.2.1, st.1.2.2)), none)
        | .fop op i j s₁' =>
            .fop op (st.1.2.1.getD i 0) (st.1.2.1.getD j 0)
              ((s₁', (st.1.2.1 ++ [st.1.2.2], st.1.2.2 + 1)), none)
        | .fzero r s0 s1 =>
            .fzero (st.1.2.1.getD r 0)
              ((s0, (st.1.2.1, st.1.2.2)), none)
              ((s1, (st.1.2.1, st.1.2.2)), none)
        | .query q s₁' =>
            .noop ((s₁', (st.1.2.1, st.1.2.2)), some (M₂.init q, st.1.2.2)))
      encCS (encBSSAction encCS encC) := by
    have hElim := computableInPolyTime_bssActionElim
      (encG := encCS) (encD := encBSSAction encCS encC)
      (encS := M₁.encState) (encB := encB)
      (fHalt := fun st r => .halt (st.1.2.1.getD r 0))
      (fNoop := fun st s₁' => .noop ((s₁', (st.1.2.1, st.1.2.2)), none))
      (fFop := fun st op i j s₁' =>
        .fop op (st.1.2.1.getD i 0) (st.1.2.1.getD j 0)
          ((s₁', (st.1.2.1 ++ [st.1.2.2], st.1.2.2 + 1)), none))
      (fFzero := fun st r s0 s1 =>
        .fzero (st.1.2.1.getD r 0)
          ((s0, (st.1.2.1, st.1.2.2)), none)
          ((s1, (st.1.2.1, st.1.2.2)), none))
      (fQuery := fun st q s₁' =>
        .noop ((s₁', (st.1.2.1, st.1.2.2)), some (M₂.init q, st.1.2.2)))
      (computableInPolyTime_bssAction_halt hGetD)
      (by
        have h1 := ComputableInPolyTime.fst encCS M₁.encState
        have h2 := ComputableInPolyTime.snd encCS M₁.encState
        exact computableInPolyTime_bssAction_noop
          ((h2.prod (h1.fst'.snd'.fst'.prod h1.fst'.snd'.snd')).prod
            (ComputableInPolyTime.const none)))
      (by
        let encP := encPair (encPair encFieldOp (encPair encNat encNat)) M₁.encState
        have h1 := ComputableInPolyTime.fst encCS encP
        have h2 := ComputableInPolyTime.snd encCS encP
        have hApp := ComputableInPolyTime.listAppend' h1.fst'.snd'.fst'
          (ComputableInPolyTime.cons' h1.fst'.snd'.snd' (ComputableInPolyTime.const []))
        have hSucc := ComputableInPolyTime.binary_add.comp
          (h1.fst'.snd'.snd'.prod (ComputableInPolyTime.const 1))
        exact computableInPolyTime_bssAction_fop
          h2.fst'.fst'
          (hGetD.comp (h1.prod h2.fst'.snd'.fst'))
          (hGetD.comp (h1.prod h2.fst'.snd'.snd'))
          ((h2.snd'.prod (hApp.prod hSucc)).prod (ComputableInPolyTime.const none)))
      (by
        let encP := encPair (encPair encNat M₁.encState) M₁.encState
        have h1 := ComputableInPolyTime.fst encCS encP
        have h2 := ComputableInPolyTime.snd encCS encP
        have hTail := h1.fst'.snd'.fst'.prod h1.fst'.snd'.snd'
        exact computableInPolyTime_bssAction_fzero
          (hGetD.comp (h1.prod h2.fst'.fst'))
          ((h2.fst'.snd'.prod hTail).prod (ComputableInPolyTime.const none))
          ((h2.snd'.prod hTail).prod (ComputableInPolyTime.const none)))
      (by
        let encP := encPair encB M₁.encState
        have h1 := ComputableInPolyTime.fst encCS encP
        have h2 := ComputableInPolyTime.snd encCS encP
        have hM2 := M₂.init_polyTime.comp h2.fst'
        have hSome := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (hM2.prod h1.fst'.snd'.snd')
        exact computableInPolyTime_bssAction_noop
          ((h2.snd'.prod (h1.fst'.snd'.fst'.prod h1.fst'.snd'.snd')).prod hSome))
    have hArg : ComputableInPolyTime (fun st : CompState M₁.State M₂.State => (st, M₁.step st.1.1))
        encCS (encPair encCS (encBSSAction M₁.encState encB)) :=
      ComputableInPolyTime.id'.prod
        (M₁.step_polyTime.comp (ComputableInPolyTime.id' (encIn := encCS)).fst'.fst')
    convert hElim.comp hArg using 1
    funext st
    dsimp only [Function.comp_apply]
    cases M₁.step st.1.1 <;> rfl
  let someFn : CompState M₁.State M₂.State → M₂.State × ℕ →
      BSSAction (CompState M₁.State M₂.State) γ :=
    fun st p =>
      match M₂.step p.1 with
      | .halt r₂ =>
          BSSAction.noop
            ((st.1.1, (st.1.2.1 ++ [remapIdx c1 c2 p.2 st.1.2.2 r₂], st.1.2.2)), none)
      | .noop s₂' => .noop ((st.1.1, (st.1.2.1, st.1.2.2)), some (s₂', p.2))
      | .fop op i j s₂' =>
          .fop op (remapIdx c1 c2 p.2 st.1.2.2 i) (remapIdx c1 c2 p.2 st.1.2.2 j)
            ((st.1.1, (st.1.2.1, st.1.2.2 + 1)), some (s₂', p.2))
      | .fzero r s0 s1 =>
          .fzero (remapIdx c1 c2 p.2 st.1.2.2 r)
            ((st.1.1, (st.1.2.1, st.1.2.2)), some (s0, p.2))
            ((st.1.1, (st.1.2.1, st.1.2.2)), some (s1, p.2))
      | .query q₂ s₂' =>
          .query q₂ ((st.1.1, (st.1.2.1, st.1.2.2 + 1)), some (s₂', p.2))
  have hSomeBranch : ComputableInPolyTime
      (fun p : CompState M₁.State M₂.State × (M₂.State × ℕ) => someFn p.1 p.2)
      (encPair encCS (encPair M₂.encState encNat)) (encBSSAction encCS encC) := by
    let encC2 := encPair encCS (encPair M₂.encState encNat)
    have hRemap := computableInPolyTime_remapIdx c1 c2
    have hElim := computableInPolyTime_bssActionElim
      (encG := encC2) (encD := encBSSAction encCS encC)
      (encS := M₂.encState) (encB := encC)
      (fHalt := fun p r₂ =>
        .noop ((p.1.1.1, (p.1.1.2.1 ++ [remapIdx c1 c2 p.2.2 p.1.1.2.2 r₂], p.1.1.2.2)), none))
      (fNoop := fun p s₂' =>
        .noop ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2)), some (s₂', p.2.2)))
      (fFop := fun p op i j s₂' =>
        .fop op (remapIdx c1 c2 p.2.2 p.1.1.2.2 i) (remapIdx c1 c2 p.2.2 p.1.1.2.2 j)
          ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2 + 1)), some (s₂', p.2.2)))
      (fFzero := fun p r s0 s1 =>
        .fzero (remapIdx c1 c2 p.2.2 p.1.1.2.2 r)
          ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2)), some (s0, p.2.2))
          ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2)), some (s1, p.2.2)))
      (fQuery := fun p q₂ s₂' =>
        .query q₂ ((p.1.1.1, (p.1.1.2.1, p.1.1.2.2 + 1)), some (s₂', p.2.2)))
      (by
        have h1 := ComputableInPolyTime.fst encC2 encNat
        have h2 := ComputableInPolyTime.snd encC2 encNat
        have hR := hRemap.comp ((h1.snd'.snd'.prod h1.fst'.fst'.snd'.snd').prod h2)
        have hApp := ComputableInPolyTime.listAppend' h1.fst'.fst'.snd'.fst'
          (ComputableInPolyTime.cons' hR (ComputableInPolyTime.const []))
        exact computableInPolyTime_bssAction_noop
          ((h1.fst'.fst'.fst'.prod (hApp.prod h1.fst'.fst'.snd'.snd')).prod
            (ComputableInPolyTime.const none)))
      (by
        have h1 := ComputableInPolyTime.fst encC2 M₂.encState
        have h2 := ComputableInPolyTime.snd encC2 M₂.encState
        have hSome := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (h2.prod h1.snd'.snd')
        exact computableInPolyTime_bssAction_noop
          ((h1.fst'.fst'.fst'.prod (h1.fst'.fst'.snd'.fst'.prod h1.fst'.fst'.snd'.snd')).prod
            hSome))
      (by
        let encP := encPair (encPair encFieldOp (encPair encNat encNat)) M₂.encState
        have h1 := ComputableInPolyTime.fst encC2 encP
        have h2 := ComputableInPolyTime.snd encC2 encP
        have hBN := h1.snd'.snd'.prod h1.fst'.fst'.snd'.snd'
        have hSucc := ComputableInPolyTime.binary_add.comp
          (h1.fst'.fst'.snd'.snd'.prod (ComputableInPolyTime.const 1))
        have hSome := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (h2.snd'.prod h1.snd'.snd')
        exact computableInPolyTime_bssAction_fop
          h2.fst'.fst'
          (hRemap.comp (hBN.prod h2.fst'.snd'.fst'))
          (hRemap.comp (hBN.prod h2.fst'.snd'.snd'))
          ((h1.fst'.fst'.fst'.prod (h1.fst'.fst'.snd'.fst'.prod hSucc)).prod hSome))
      (by
        let encP := encPair (encPair encNat M₂.encState) M₂.encState
        have h1 := ComputableInPolyTime.fst encC2 encP
        have h2 := ComputableInPolyTime.snd encC2 encP
        have hBN := h1.snd'.snd'.prod h1.fst'.fst'.snd'.snd'
        have hHead := h1.fst'.fst'.fst'.prod (h1.fst'.fst'.snd'.fst'.prod h1.fst'.fst'.snd'.snd')
        have hSome0 := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (h2.fst'.snd'.prod h1.snd'.snd')
        have hSome1 := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (h2.snd'.prod h1.snd'.snd')
        exact computableInPolyTime_bssAction_fzero
          (hRemap.comp (hBN.prod h2.fst'.fst'))
          (hHead.prod hSome0) (hHead.prod hSome1))
      (by
        let encP := encPair encC M₂.encState
        have h1 := ComputableInPolyTime.fst encC2 encP
        have h2 := ComputableInPolyTime.snd encC2 encP
        have hSucc := ComputableInPolyTime.binary_add.comp
          (h1.fst'.fst'.snd'.snd'.prod (ComputableInPolyTime.const 1))
        have hSome := (ComputableInPolyTime.optionSome (encPair M₂.encState encNat)).comp
          (h2.snd'.prod h1.snd'.snd')
        exact computableInPolyTime_bssAction_query
          h2.fst'
          ((h1.fst'.fst'.fst'.prod (h1.fst'.fst'.snd'.fst'.prod hSucc)).prod hSome))
    have hArg : ComputableInPolyTime
        (fun p : CompState M₁.State M₂.State × (M₂.State × ℕ) => (p, M₂.step p.2.1))
        encC2 (encPair encC2 (encBSSAction M₂.encState encC)) :=
      ComputableInPolyTime.id'.prod
        (M₂.step_polyTime.comp (ComputableInPolyTime.id' (encIn := encC2)).snd'.fst')
    convert hElim.comp hArg using 1
    funext p
    dsimp only [Function.comp_apply, someFn]
    cases M₂.step p.2.1 <;> rfl
  have hFull := ComputableInPolyTime.optionElimWithInput
    (encC := encBSSAction encCS encC) (body := someFn)
    (ComputableInPolyTime.snd _ _) hNone hSomeBranch
  convert hFull using 1
  funext st
  dsimp only [compStepFn, someFn]
  cases st.2 <;> rfl

private def compMachine {K : Type*} [Field K] {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (M₁ : BSSOracleMachine K encA encB) (M₂ : BSSOracleMachine K encB encC)
    (totalTime totalState : Polynomial ℕ) : BSSOracleMachine K encA encC where
  State := CompState M₁.State M₂.State
  encState := encCompState M₁.encState M₂.encState
  consts := 0 :: (M₁.consts ++ M₂.consts)
  init := fun a => ((M₁.init a, ((List.range M₁.consts.length).map (· + 1),
    1 + M₁.consts.length + M₂.consts.length)), none)
  step := compStepFn M₁ M₂
  timeBound := totalTime
  stateBound := totalState
  init_polyTime :=
    (M₁.init_polyTime.prod (ComputableInPolyTime.const _)).prod (ComputableInPolyTime.const _)
  step_polyTime := computableInPolyTime_compStepFn M₁ M₂

private theorem comp_encCS_le {S₁ S₂ : Type} (e₁ : S₁ ↪ List Bool) (e₂ : S₂ ↪ List Bool)
    (s₁ : S₁) (m1Regs : List ℕ) (nextReg : ℕ) (opt : Option (S₂ × ℕ))
    (S₁B S₂B mLen maxR : ℕ)
    (hs₁ : (e₁ s₁).length ≤ S₁B) (hmLen : m1Regs.length ≤ mLen)
    (hmR : ∀ r ∈ m1Regs, r ≤ maxR) (hnext : nextReg ≤ maxR)
    (hopt : ∀ s₂ base, opt = some (s₂, base) → (e₂ s₂).length ≤ S₂B ∧ base ≤ maxR) :
    (encCompState e₁ e₂ ((s₁, (m1Regs, nextReg)), opt)).length ≤
      16 * (S₁B + mLen * (2 * (maxR + 1) + 1) + maxR + S₂B + 20) := by
  have hNatLen : ∀ n, (encNat n).length ≤ n + 1 := by
    intro n
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self n).trans (Nat.le_succ n)
  have hListLen : (encList encNat m1Regs).length ≤ mLen * (2 * (maxR + 1) + 1) := by
    rw [length_encList]
    have h1 : (m1Regs.map fun r => 2 * (encNat r).length + 1).sum ≤
        m1Regs.length * (2 * (maxR + 1) + 1) := by
      induction m1Regs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx := hNatLen x
          have hxm : x ≤ maxR := hmR x (List.mem_cons_self ..)
          have hih := ih (by simp only [List.length_cons] at hmLen; omega)
            (fun r hr => hmR r (List.mem_cons_of_mem _ hr))
          nlinarith
    exact h1.trans (Nat.mul_le_mul_right _ hmLen)
  have hNextLen : (encNat nextReg).length ≤ maxR + 1 := (hNatLen nextReg).trans (by omega)
  have hOptLen : (encOption (encPair e₂ encNat) opt).length ≤ 2 * S₂B + maxR + 6 := by
    cases opt with
    | none => simp [encOption_none]
    | some p =>
        rcases p with ⟨s₂, base⟩
        obtain ⟨hs₂, hbase⟩ := hopt s₂ base rfl
        have hb : (encNat base).length ≤ maxR + 1 :=
          (hNatLen base).trans (Nat.add_le_add_right hbase 1)
        simp only [encOption_some, List.length_cons, length_encPair]
        omega
  simp only [encCompState, length_encPair]
  omega

private theorem comp_simM2 {K : Type*} [Field K] {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (M₁ : BSSOracleMachine K encA encB) (M₂ : BSSOracleMachine K encB encC)
    (tP sP : Polynomial ℕ) (h : γ → K)
    (q : β) (s₁' : M₁.State) (m1Regs : List ℕ) (regs : List K) (k : ℕ)
    (hc12le : 1 + M₁.consts.length + M₂.consts.length ≤ regs.length)
    (hzero0 : regs.getD 0 0 = 0)
    (hconsts2 : ∀ i < M₂.consts.length,
      regs.getD (1 + M₁.consts.length + i) 0 = M₂.consts.getD i 0) :
    let M := compMachine M₁ M₂ tP sP
    let base := regs.length
    let startCfg : M.Config := .inr (((s₁', (m1Regs, base)), some (M₂.init q, base)), regs)
    match M₂.configAt h q k with
    | .inl v =>
        ∃ k' ≤ k, ∃ r₂ regs',
          (M.execOne h)^[k'] startCfg =
            .inr (((s₁', (m1Regs ++ [r₂], regs'.length)), none), regs') ∧
          regs'.length ≤ base + k' ∧
          base ≤ regs'.length ∧
          (∀ j < base, regs'.getD j 0 = regs.getD j 0) ∧
          r₂ < regs'.length ∧
          regs'.getD r₂ 0 = v ∧
          (∀ j < k', ∃ s₂ regs₂',
            (M.execOne h)^[j] startCfg =
              .inr (((s₁', (m1Regs, regs₂'.length)), some (s₂, base)), regs₂') ∧
            regs₂'.length ≤ base + j ∧
            ∃ r₂s, M₂.configAt h q j = .inr (s₂, r₂s))
    | .inr (s₂, regs₂) =>
        ∃ regs',
          (M.execOne h)^[k] startCfg =
            .inr (((s₁', (m1Regs, regs'.length)), some (s₂, base)), regs') ∧
          regs'.length = base + (regs₂.length - M₂.consts.length) ∧
          regs'.length ≤ base + k ∧
          M₂.consts.length ≤ regs₂.length ∧
          (∀ j < base, regs'.getD j 0 = regs.getD j 0) ∧
          (∀ r, regs'.getD (remapIdx M₁.consts.length M₂.consts.length base regs'.length r) 0 =
            regs₂.getD r 0) ∧
          (∀ j ≤ k, ∃ s₂j regs₂',
            (M.execOne h)^[j] startCfg =
              .inr (((s₁', (m1Regs, regs₂'.length)), some (s₂j, base)), regs₂') ∧
            regs₂'.length ≤ base + j ∧
            ∃ r₂s, M₂.configAt h q j = .inr (s₂j, r₂s)) := by
  let M := compMachine M₁ M₂ tP sP
  let c1 := M₁.consts.length
  let c2 := M₂.consts.length
  induction k with
  | zero =>
      simp only [BSSOracleMachine.configAt_zero_eq_inr, Function.iterate_zero, id_eq]
      refine ⟨regs, rfl, by omega, le_rfl, le_rfl, fun _ _ => rfl, fun r => ?_, fun j hj => ?_⟩
      · dsimp only [remapIdx]
        split_ifs with hr hlt
        · exact hconsts2 r hr
        · omega
        · rw [hzero0, List.getD_eq_default _ _ (by omega)]
      · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        exact ⟨M₂.init q, regs, rfl, le_rfl, M₂.consts, rfl⟩
  | succ k ih =>
      cases hc : M₂.configAt h q k with
      | inl v =>
          rw [hc] at ih
          rw [BSSOracleMachine.configAt_succ, hc, BSSOracleMachine.execOne_inl]
          obtain ⟨k', hk', r₂, regs', hrun, hlen, hbase, hpres, hr₂lt, hr₂val, hmid⟩ := ih
          exact ⟨k', Nat.le_succ_of_le hk', r₂, regs', hrun, hlen, hbase, hpres, hr₂lt, hr₂val,
            hmid⟩
      | inr p =>
          rcases p with ⟨s₂, regs₂⟩
          rw [hc] at ih
          obtain ⟨regs', hrun, hlen, hle_k, hc2le, hpres, hmap, hmid⟩ := ih
          have hzero' : regs'.getD 0 0 = 0 := (hpres 0 (by omega)).trans hzero0
          rw [BSSOracleMachine.configAt_succ, hc]
          have hstep : (M.execOne h)^[k + 1]
              (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
              M.execOne h (.inr (((s₁', (m1Regs, regs'.length)), some (s₂, regs.length)),
                regs')) := by
            rw [Function.iterate_succ_apply', hrun]
          cases hact : M₂.step s₂ with
          | halt r₂ =>
              rw [M₂.execOne_inr_halt h hact]
              refine ⟨k + 1, le_rfl, remapIdx c1 c2 regs.length regs'.length r₂, regs', ?_,
                by omega, by omega, hpres, remapIdx_lt (by omega), hmap r₂,
                fun j hj => hmid j (Nat.lt_succ_iff.mp hj)⟩
              rw [hstep]
              exact M.execOne_inr_noop h (by simp [M, compMachine, compStepFn, hact, c1, c2])
          | noop s₂' =>
              rw [M₂.execOne_inr_noop h hact]
              have hstep' : (M.execOne h)^[k + 1]
                  (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
                  .inr (((s₁', (m1Regs, regs'.length)), some (s₂', regs.length)), regs') := by
                rw [hstep]
                exact M.execOne_inr_noop h (by simp [M, compMachine, compStepFn, hact])
              refine ⟨regs', hstep', hlen, by omega, hc2le, hpres, hmap, fun j hj => ?_⟩
              rcases Nat.eq_or_lt_of_le hj with rfl | hlt
              · refine ⟨s₂', regs', hstep', by omega, regs₂, ?_⟩
                rw [BSSOracleMachine.configAt_succ, hc, M₂.execOne_inr_noop h hact]
              · exact hmid j (Nat.lt_succ_iff.mp hlt)
          | fop op i j s₂' =>
              rw [M₂.execOne_inr_fop h hact]
              let v := op.eval (regs₂.getD i 0) (regs₂.getD j 0)
              have hv : op.eval (regs'.getD (remapIdx c1 c2 regs.length regs'.length i) 0)
                  (regs'.getD (remapIdx c1 c2 regs.length regs'.length j) 0) = v := by
                rw [hmap i, hmap j]
              have hstep' : (M.execOne h)^[k + 1]
                  (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
                  .inr (((s₁', (m1Regs, (regs' ++ [v]).length)), some (s₂', regs.length)),
                    regs' ++ [v]) := by
                have hm : M.step ((s₁', (m1Regs, regs'.length)), some (s₂, regs.length)) =
                    .fop op (remapIdx c1 c2 regs.length regs'.length i)
                      (remapIdx c1 c2 regs.length regs'.length j)
                      ((s₁', (m1Regs, regs'.length + 1)), some (s₂', regs.length)) := by
                  simp only [M, compMachine, compStepFn, hact, c1, c2]
                rw [hstep, M.execOne_inr_fop h hm]
                simp only [List.length_append, List.length_singleton, hv]
              refine ⟨regs' ++ [v], hstep', by simp; omega, by simp; omega, by simp; omega,
                fun idx hidx => by rw [list_getD_append_left _ _ (by omega)]; exact hpres idx hidx,
                remapIdx_append_eq v (by omega) hlen hc2le hzero' hmap, fun j' hj' => ?_⟩
              rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
              · refine ⟨s₂', regs' ++ [v], hstep', by simp; omega, regs₂ ++ [v], ?_⟩
                rw [BSSOracleMachine.configAt_succ, hc, M₂.execOne_inr_fop h hact]
              · exact hmid j' (Nat.lt_succ_iff.mp hlt)
          | fzero r s0 s1 =>
              have hrEq : regs'.getD (remapIdx c1 c2 regs.length regs'.length r) 0 =
                  regs₂.getD r 0 := hmap r
              by_cases hz : regs₂.getD r 0 = 0
              · rw [M₂.execOne_inr_fzero_eq h hact hz]
                have hstep' : (M.execOne h)^[k + 1]
                    (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
                    .inr (((s₁', (m1Regs, regs'.length)), some (s0, regs.length)), regs') := by
                  rw [hstep]
                  exact M.execOne_inr_fzero_eq h
                    (by simp only [M, compMachine, compStepFn, hact]; rfl) (hrEq.trans hz)
                refine ⟨regs', hstep', hlen, by omega, hc2le, hpres, hmap, fun j hj => ?_⟩
                rcases Nat.eq_or_lt_of_le hj with rfl | hlt
                · refine ⟨s0, regs', hstep', by omega, regs₂, ?_⟩
                  rw [BSSOracleMachine.configAt_succ, hc, M₂.execOne_inr_fzero_eq h hact hz]
                · exact hmid j (Nat.lt_succ_iff.mp hlt)
              · rw [M₂.execOne_inr_fzero_ne h hact hz]
                have hstep' : (M.execOne h)^[k + 1]
                    (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
                    .inr (((s₁', (m1Regs, regs'.length)), some (s1, regs.length)), regs') := by
                  rw [hstep]
                  exact M.execOne_inr_fzero_ne h
                    (by simp only [M, compMachine, compStepFn, hact]; rfl)
                    (by rw [hrEq]; exact hz)
                refine ⟨regs', hstep', hlen, by omega, hc2le, hpres, hmap, fun j hj => ?_⟩
                rcases Nat.eq_or_lt_of_le hj with rfl | hlt
                · refine ⟨s1, regs', hstep', by omega, regs₂, ?_⟩
                  rw [BSSOracleMachine.configAt_succ, hc, M₂.execOne_inr_fzero_ne h hact hz]
                · exact hmid j (Nat.lt_succ_iff.mp hlt)
          | query q₂ s₂' =>
              rw [M₂.execOne_inr_query h hact]
              let v := h q₂
              have hstep' : (M.execOne h)^[k + 1]
                  (.inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs)) =
                  .inr (((s₁', (m1Regs, (regs' ++ [v]).length)), some (s₂', regs.length)),
                    regs' ++ [v]) := by
                have hm : M.step ((s₁', (m1Regs, regs'.length)), some (s₂, regs.length)) =
                    .query q₂ ((s₁', (m1Regs, regs'.length + 1)), some (s₂', regs.length)) := by
                  simp only [M, compMachine, compStepFn, hact]
                rw [hstep, M.execOne_inr_query h hm]
                simp only [List.length_append, List.length_singleton, v]
              refine ⟨regs' ++ [v], hstep', by simp; omega, by simp; omega, by simp; omega,
                fun idx hidx => by rw [list_getD_append_left _ _ (by omega)]; exact hpres idx hidx,
                remapIdx_append_eq v (by omega) hlen hc2le hzero' hmap, fun j' hj' => ?_⟩
              rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
              · refine ⟨s₂', regs' ++ [v], hstep', by simp; omega, regs₂ ++ [v], ?_⟩
                rw [BSSOracleMachine.configAt_succ, hc, M₂.execOne_inr_query h hact]
              · exact hmid j' (Nat.lt_succ_iff.mp hlt)

namespace BSSOracleReducible

variable {K : Type*} [Field K]

/-- **Transitivity of polynomial-time BSS Turing reductions (`f ≤_T^BSS g ≤_T^BSS h`).** -/
theorem trans {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → K} {g : β → K} {h : γ → K}
    (hfg : BSSOracleReducible K encA encB f g)
    (hgh : BSSOracleReducible K encB encC g h) :
    BSSOracleReducible K encA encC f h := by
  obtain ⟨M₁, hres₁, hst₁⟩ := hfg
  obtain ⟨M₂, hres₂, hst₂⟩ := hgh
  let c1 := M₁.consts.length
  let c2 := M₂.consts.length
  let c12 := 1 + c1 + c2
  let initM1Regs : List ℕ := (List.range c1).map (· + 1)
  obtain ⟨Qpoly, hQpoly⟩ := M₁.step_polyTime.exists_polynomial_eval_length_le Polynomial.X
  let qLenPoly : Polynomial ℕ := Qpoly.comp M₁.stateBound
  let t2Poly : Polynomial ℕ := M₂.timeBound.comp qLenPoly
  let s2Poly : Polynomial ℕ := M₂.stateBound.comp qLenPoly
  let totalTime : Polynomial ℕ := M₁.timeBound * (t2Poly + Polynomial.C 2) + Polynomial.C 1
  let maxReg : Polynomial ℕ := totalTime + Polynomial.C c12
  let regEntryLen : Polynomial ℕ := Polynomial.C 2 * (maxReg + Polynomial.C 1) + Polynomial.C 1
  let listLen : Polynomial ℕ := (M₁.timeBound + Polynomial.C (c1 + 1)) * regEntryLen
  let totalState : Polynomial ℕ :=
    Polynomial.C 16 * (M₁.stateBound + listLen + maxReg + s2Poly + Polynomial.C 20)
  let M : BSSOracleMachine K encA encC := compMachine M₁ M₂ totalTime totalState
  have hSimM1 : ∀ (a : α) (t₁ : ℕ), t₁ ≤ M₁.timeBound.eval (encA a).length →
      let n := (encA a).length
      let t2B := t2Poly.eval n
      let sB := totalState.eval n
      match M₁.configAt g a t₁ with
      | .inl v =>
          ∃ T ≤ t₁ * (t2B + 2) + 1,
            M.configAt h a T = .inl v ∧
            ∀ t ≤ T, M.configStateLen (M.configAt h a t) ≤ sB
      | .inr (s₁, regs₁) =>
          ∃ T ≤ t₁ * (t2B + 2), ∃ m1Regs regs,
            M.configAt h a T = .inr (((s₁, (m1Regs, regs.length)), none), regs) ∧
            m1Regs.length = regs₁.length ∧
            regs₁.length ≤ c1 + t₁ ∧
            c12 ≤ regs.length ∧
            regs.length ≤ c12 + T ∧
            regs.getD 0 0 = 0 ∧
            (∀ i < c2, regs.getD (1 + c1 + i) 0 = M₂.consts.getD i 0) ∧
            (∀ r ∈ m1Regs, r < regs.length) ∧
            (∀ r, regs.getD (m1Regs.getD r 0) 0 = regs₁.getD r 0) ∧
            ∀ t ≤ T, M.configStateLen (M.configAt h a t) ≤ sB := by
    intro a t₁ ht₁
    set n := (encA a).length
    set t1B := M₁.timeBound.eval n
    set t2B := t2Poly.eval n
    set s1B := M₁.stateBound.eval n
    set s2B := s2Poly.eval n
    set sB := totalState.eval n
    have hBoundEval : 16 * (s1B + (t1B + (c1 + 1)) * (2 * (totalTime.eval n + c12 + 1) + 1) +
        (totalTime.eval n + c12) + s2B + 20) = sB := by
      simp [sB, totalState, listLen, regEntryLen, maxReg, s1B, s2B, t1B, Polynomial.eval_add,
        Polynomial.eval_mul]
    induction t₁ with
    | zero =>
        simp only [BSSOracleMachine.configAt_zero_eq_inr]
        have hs10 : (M₁.encState (M₁.init a)).length ≤ s1B := hst₁ a 0 (Nat.zero_le _)
        have hlen0 : (0 :: (M₁.consts ++ M₂.consts)).length = c12 := by
          simp [c12, c1, c2]; omega
        refine ⟨0, Nat.zero_le _, initM1Regs, 0 :: (M₁.consts ++ M₂.consts), ?_,
          by simp [initM1Regs, c1], by simp [c1], by omega, by omega, rfl, ?_, ?_, ?_, ?_⟩
        · simp only [BSSOracleMachine.configAt_zero_eq_inr, M, compMachine,
            hlen0, initM1Regs, c1, c2, c12]
        · intro i hi
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
          have h1 : 1 + c1 + i = (c1 + i) + 1 := by omega
          simp only [h1, List.getElem_cons_succ, List.getElem_append_right (by omega : c1 ≤ c1 + i)]
          congr 1
          omega
        · intro r hr
          simp only [initM1Regs, List.mem_map, List.mem_range] at hr
          rcases hr with ⟨i, hi, rfl⟩
          omega
        · intro r
          by_cases hr : r < c1
          · have hgi : initM1Regs.getD r 0 = r + 1 := by
              rw [List.getD_eq_getElem _ _ (by simp [initM1Regs, hr])]
              simp [initM1Regs]
            rw [hgi, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hr,
              List.getElem_cons_succ, List.getElem_append_left hr]
          · have hgi : initM1Regs.getD r 0 = 0 :=
              List.getD_eq_default _ _ (by simp [initM1Regs]; omega)
            have hge : M₁.consts.length ≤ r := by dsimp only [c1] at hr; omega
            rw [hgi, List.getD_eq_default _ _ hge]
            rfl
        · intro t ht
          have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
          subst ht0
          change (encCompState M₁.encState M₂.encState
            ((M₁.init a, (initM1Regs, c12)), none)).length ≤ sB
          rw [← hBoundEval]
          exact comp_encCS_le M₁.encState M₂.encState (M₁.init a) initM1Regs c12 none s1B s2B
            (t1B + (c1 + 1)) (totalTime.eval n + c12) hs10 (by simp [initM1Regs]; omega)
            (fun r hr => by
              simp only [initM1Regs, List.mem_map, List.mem_range] at hr
              rcases hr with ⟨i, hi, rfl⟩; omega)
            (by omega) (fun _ _ h => by cases h)
    | succ t₁ ih =>
        have ht₁' : t₁ ≤ t1B := Nat.le_of_succ_le ht₁
        have hprev := ih ht₁'
        cases hc1 : M₁.configAt g a t₁ with
        | inl v =>
            rw [hc1] at hprev
            rw [BSSOracleMachine.configAt_succ, hc1, BSSOracleMachine.execOne_inl]
            obtain ⟨T, hT, hrun, hst⟩ := hprev
            exact ⟨T, hT.trans (by nlinarith), hrun, hst⟩
        | inr p =>
            rcases p with ⟨s₁, regs₁⟩
            rw [hc1] at hprev
            obtain ⟨T, hT, m1Regs, regs, hrun, hmLen, hrLen, hc12, hregLen, hzero0, hconsts2,
              hmBound, hmap1, hstT⟩ := hprev
            have hs1_len : (M₁.encState s₁).length ≤ s1B := by
              have := hst₁ a t₁ ht₁'
              rw [hc1] at this
              exact this
            have hT_tot : T + (t2B + 2) ≤ totalTime.eval n := by
              have h1 : (t₁ + 1) * (t2B + 2) ≤ t1B * (t2B + 2) := Nat.mul_le_mul_right _ ht₁
              have h2 : totalTime.eval n = t1B * (t2B + 2) + 1 := by
                simp [totalTime, t1B, t2B, Polynomial.eval_add, Polynomial.eval_mul]
              have h3 : T + (t2B + 2) ≤ (t₁ + 1) * (t2B + 2) := by nlinarith
              omega
            rw [BSSOracleMachine.configAt_succ, hc1]
            have hstepM : M.configAt h a (T + 1) =
                M.execOne h (.inr (((s₁, (m1Regs, regs.length)), none), regs)) := by
              rw [BSSOracleMachine.configAt_succ, hrun]
            cases hact1 : M₁.step s₁ with
            | halt r =>
                rw [M₁.execOne_inr_halt g hact1]
                have hstep' : M.configAt h a (T + 1) = .inl (regs₁.getD r 0) := by
                  have hm : M.step ((s₁, (m1Regs, regs.length)), none) =
                      .halt (m1Regs.getD r 0) := by
                    simp only [M, compMachine, compStepFn, hact1]
                  rw [hstepM, M.execOne_inr_halt h hm, hmap1 r]
                refine ⟨T + 1, by nlinarith, hstep', fun t ht => ?_⟩
                rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                · rw [hstep']; exact Nat.zero_le _
                · exact hstT t (Nat.lt_succ_iff.mp hlt)
            | noop s₁' =>
                rw [M₁.execOne_inr_noop g hact1]
                have hs1'_len : (M₁.encState s₁').length ≤ s1B := by
                  have := hst₁ a (t₁ + 1) ht₁
                  rw [BSSOracleMachine.configAt_succ, hc1, M₁.execOne_inr_noop g hact1,
                    BSSOracleMachine.configStateLen_inr] at this
                  exact this
                have hstep' : M.configAt h a (T + 1) =
                    .inr (((s₁', (m1Regs, regs.length)), none), regs) := by
                  rw [hstepM]
                  exact M.execOne_inr_noop h (by simp [M, compMachine, compStepFn, hact1])
                refine ⟨T + 1, by nlinarith, m1Regs, regs, hstep', hmLen, by omega, hc12, by omega,
                  hzero0, hconsts2, hmBound, hmap1, fun t ht => ?_⟩
                rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                · rw [hstep']
                  change (encCompState M₁.encState M₂.encState
                    ((s₁', (m1Regs, regs.length)), none)).length ≤ sB
                  rw [← hBoundEval]
                  exact comp_encCS_le M₁.encState M₂.encState s₁' m1Regs regs.length none s1B s2B
                    (t1B + (c1 + 1)) (totalTime.eval n + c12) hs1'_len (by omega)
                    (fun r hr => Nat.le_of_lt ((hmBound r hr).trans_le (by omega))) (by omega)
                    (fun _ _ h => by cases h)
                · exact hstT t (Nat.lt_succ_iff.mp hlt)
            | fop op i j s₁' =>
                rw [M₁.execOne_inr_fop g hact1]
                let v := op.eval (regs₁.getD i 0) (regs₁.getD j 0)
                have hv : op.eval (regs.getD (m1Regs.getD i 0) 0)
                    (regs.getD (m1Regs.getD j 0) 0) = v := by
                  rw [hmap1 i, hmap1 j]
                have hs1'_len : (M₁.encState s₁').length ≤ s1B := by
                  have := hst₁ a (t₁ + 1) ht₁
                  rw [BSSOracleMachine.configAt_succ, hc1, M₁.execOne_inr_fop g hact1,
                    BSSOracleMachine.configStateLen_inr] at this
                  exact this
                have hstep' : M.configAt h a (T + 1) =
                    .inr (((s₁', (m1Regs ++ [regs.length], (regs ++ [v]).length)), none),
                      regs ++ [v]) := by
                  have hm : M.step ((s₁, (m1Regs, regs.length)), none) =
                      .fop op (m1Regs.getD i 0) (m1Regs.getD j 0)
                        ((s₁', (m1Regs ++ [regs.length], regs.length + 1)), none) := by
                    simp only [M, compMachine, compStepFn, hact1]
                  rw [hstepM, M.execOne_inr_fop h hm]
                  simp only [List.length_append, List.length_singleton, hv]
                refine ⟨T + 1, by nlinarith, m1Regs ++ [regs.length], regs ++ [v], hstep',
                  by simp [hmLen], by simp; omega, by simp; omega, by simp; omega,
                  by rw [list_getD_append_left _ _ (by omega)]; exact hzero0,
                  fun idx hidx => by
                    rw [list_getD_append_left _ _ (by omega)]; exact hconsts2 idx hidx,
                  fun r hr => ?_, fun r => ?_, fun t ht => ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hr
                  rcases hr with hr | rfl
                  · exact (hmBound r hr).trans (by simp)
                  · simp
                · by_cases hlt : r < regs₁.length
                  · have hltm : r < m1Regs.length := hmLen.symm ▸ hlt
                    rw [list_getD_append_left _ _ hltm, list_getD_append_left _ _ hlt]
                    have hrlt : m1Regs.getD r 0 < regs.length := hmBound _ (by
                      rw [List.getD_eq_getElem _ _ hltm]; exact List.getElem_mem ..)
                    rw [list_getD_append_left _ _ hrlt]
                    exact hmap1 r
                  · by_cases heq : r = regs₁.length
                    · subst heq
                      rw [← hmLen, list_getD_append_singleton_self, hmLen,
                        list_getD_append_singleton_self, list_getD_append_singleton_self]
                    · have hgt : m1Regs.length + 1 ≤ r := by omega
                      have hgt1 : regs₁.length + 1 ≤ r := by omega
                      rw [list_getD_append_singleton_of_gt _ _ _ hgt,
                        list_getD_append_left _ _ (by omega), hzero0,
                        list_getD_append_singleton_of_gt _ _ _ hgt1]
                · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                  · rw [hstep']
                    change (encCompState M₁.encState M₂.encState
                      ((s₁', (m1Regs ++ [regs.length], (regs ++ [v]).length)), none)).length ≤ sB
                    rw [← hBoundEval]
                    exact comp_encCS_le M₁.encState M₂.encState s₁' (m1Regs ++ [regs.length])
                      (regs ++ [v]).length none s1B s2B (t1B + (c1 + 1)) (totalTime.eval n + c12)
                      hs1'_len (by simp; omega)
                      (fun r hr => by
                        simp only [List.mem_append, List.mem_singleton] at hr
                        rcases hr with hr | rfl
                        · exact Nat.le_of_lt ((hmBound r hr).trans_le (by omega))
                        · omega)
                      (by simp; omega) (fun _ _ h => by cases h)
                  · exact hstT t (Nat.lt_succ_iff.mp hlt)
            | fzero r s0 s1 =>
                have hrEq : regs.getD (m1Regs.getD r 0) 0 = regs₁.getD r 0 := hmap1 r
                by_cases hz : regs₁.getD r 0 = 0
                · rw [M₁.execOne_inr_fzero_eq g hact1 hz]
                  have hs0_len : (M₁.encState s0).length ≤ s1B := by
                    have := hst₁ a (t₁ + 1) ht₁
                    rw [BSSOracleMachine.configAt_succ, hc1, M₁.execOne_inr_fzero_eq g hact1 hz,
                      BSSOracleMachine.configStateLen_inr] at this
                    exact this
                  have hstep' : M.configAt h a (T + 1) =
                      .inr (((s0, (m1Regs, regs.length)), none), regs) := by
                    rw [hstepM]
                    exact M.execOne_inr_fzero_eq h
                      (by simp only [M, compMachine, compStepFn, hact1]; rfl) (hrEq.trans hz)
                  refine ⟨T + 1, by nlinarith, m1Regs, regs, hstep', hmLen, by omega, hc12,
                    by omega, hzero0, hconsts2, hmBound, hmap1, fun t ht => ?_⟩
                  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                  · rw [hstep']
                    change (encCompState M₁.encState M₂.encState
                      ((s0, (m1Regs, regs.length)), none)).length ≤ sB
                    rw [← hBoundEval]
                    exact comp_encCS_le M₁.encState M₂.encState s0 m1Regs regs.length none s1B s2B
                      (t1B + (c1 + 1)) (totalTime.eval n + c12) hs0_len (by omega)
                      (fun r hr => Nat.le_of_lt ((hmBound r hr).trans_le (by omega))) (by omega)
                      (fun _ _ h => by cases h)
                  · exact hstT t (Nat.lt_succ_iff.mp hlt)
                · rw [M₁.execOne_inr_fzero_ne g hact1 hz]
                  have hs1_len' : (M₁.encState s1).length ≤ s1B := by
                    have := hst₁ a (t₁ + 1) ht₁
                    rw [BSSOracleMachine.configAt_succ, hc1, M₁.execOne_inr_fzero_ne g hact1 hz,
                      BSSOracleMachine.configStateLen_inr] at this
                    exact this
                  have hstep' : M.configAt h a (T + 1) =
                      .inr (((s1, (m1Regs, regs.length)), none), regs) := by
                    rw [hstepM]
                    exact M.execOne_inr_fzero_ne h
                      (by simp only [M, compMachine, compStepFn, hact1]; rfl)
                      (by rw [hrEq]; exact hz)
                  refine ⟨T + 1, by nlinarith, m1Regs, regs, hstep', hmLen, by omega, hc12,
                    by omega, hzero0, hconsts2, hmBound, hmap1, fun t ht => ?_⟩
                  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                  · rw [hstep']
                    change (encCompState M₁.encState M₂.encState
                      ((s1, (m1Regs, regs.length)), none)).length ≤ sB
                    rw [← hBoundEval]
                    exact comp_encCS_le M₁.encState M₂.encState s1 m1Regs regs.length none s1B s2B
                      (t1B + (c1 + 1)) (totalTime.eval n + c12) hs1_len' (by omega)
                      (fun r hr => Nat.le_of_lt ((hmBound r hr).trans_le (by omega))) (by omega)
                      (fun _ _ h => by cases h)
                  · exact hstT t (Nat.lt_succ_iff.mp hlt)
            | query q s₁' =>
                rw [M₁.execOne_inr_query g hact1]
                have hqLen : (encB q).length ≤ qLenPoly.eval n := by
                  have h1 : (encB q).length ≤
                      (encBSSAction M₁.encState encB (M₁.step s₁)).length := by
                    rw [hact1]; exact length_encBSSAction_query_ge M₁.encState encB q s₁'
                  have h2 : (encBSSAction M₁.encState encB (M₁.step s₁)).length ≤
                      Qpoly.eval (M₁.encState s₁).length := by
                    simpa [Polynomial.eval_X] using hQpoly s₁
                  have h3 : Qpoly.eval (M₁.encState s₁).length ≤ Qpoly.eval s1B :=
                    polynomial_eval_mono hs1_len
                  simpa [qLenPoly, Polynomial.eval_comp, s1B] using h1.trans (h2.trans h3)
                have ht2q : M₂.timeBound.eval (encB q).length ≤ t2B := by
                  simpa [t2B, t2Poly, Polynomial.eval_comp] using polynomial_eval_mono hqLen
                have hs2q : M₂.stateBound.eval (encB q).length ≤ s2B := by
                  simpa [s2B, s2Poly, Polynomial.eval_comp] using polynomial_eval_mono hqLen
                have hsim := comp_simM2 M₁ M₂ totalTime totalState h q s₁' m1Regs regs
                  (M₂.timeBound.eval (encB q).length) hc12 hzero0 hconsts2
                rw [hres₂ q] at hsim
                obtain ⟨k', hk', r₂, regs', hrun2, hlen2, hbase2, hpres2, hr₂lt, hr₂val, hmid2⟩ :=
                  hsim
                have hs1'_len : (M₁.encState s₁').length ≤ s1B := by
                  have := hst₁ a (t₁ + 1) ht₁
                  rw [BSSOracleMachine.configAt_succ, hc1, M₁.execOne_inr_query g hact1,
                    BSSOracleMachine.configStateLen_inr] at this
                  exact this
                have hMstart : M.configAt h a (T + 1) =
                    .inr (((s₁', (m1Regs, regs.length)), some (M₂.init q, regs.length)), regs) := by
                  rw [hstepM]
                  exact M.execOne_inr_noop h (by simp [M, compMachine, compStepFn, hact1])
                have hMend : M.configAt h a (T + 1 + k') =
                    .inr (((s₁', (m1Regs ++ [r₂], regs'.length)), none), regs') := by
                  change (M.execOne h)^[T + 1 + k'] (M.initConfig a) = _
                  rw [Nat.add_comm (T + 1) k', Function.iterate_add_apply,
                    show (M.execOne h)^[T + 1] (M.initConfig a) = M.configAt h a (T + 1) from rfl,
                    hMstart]
                  exact hrun2
                refine ⟨T + 1 + k', by nlinarith, m1Regs ++ [r₂], regs', hMend,
                  by simp [hmLen], by simp; omega, by omega, by omega,
                  (hpres2 0 (by omega)).trans hzero0,
                  fun idx hidx => by rw [hpres2 (1 + c1 + idx) (by omega)]; exact hconsts2 idx hidx,
                  fun r hr => ?_, fun r => ?_, fun t ht => ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hr
                  rcases hr with hr | rfl
                  · exact (hmBound r hr).trans_le hbase2
                  · exact hr₂lt
                · by_cases hlt : r < regs₁.length
                  · have hltm : r < m1Regs.length := hmLen.symm ▸ hlt
                    rw [list_getD_append_left _ _ hltm, list_getD_append_left _ _ hlt]
                    have hrlt : m1Regs.getD r 0 < regs.length := hmBound _ (by
                      rw [List.getD_eq_getElem _ _ hltm]; exact List.getElem_mem ..)
                    rw [hpres2 _ hrlt]
                    exact hmap1 r
                  · by_cases heq : r = regs₁.length
                    · subst heq
                      rw [← hmLen, list_getD_append_singleton_self, hmLen,
                        list_getD_append_singleton_self]
                      exact hr₂val
                    · have hgt : m1Regs.length + 1 ≤ r := by omega
                      have hgt1 : regs₁.length + 1 ≤ r := by omega
                      rw [list_getD_append_singleton_of_gt _ _ _ hgt,
                        hpres2 0 (by omega), hzero0,
                        list_getD_append_singleton_of_gt _ _ _ hgt1]
                · by_cases htT : t ≤ T
                  · exact hstT t htT
                  · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
                    · rw [hMend]
                      change (encCompState M₁.encState M₂.encState
                        ((s₁', (m1Regs ++ [r₂], regs'.length)), none)).length ≤ sB
                      rw [← hBoundEval]
                      exact comp_encCS_le M₁.encState M₂.encState s₁' (m1Regs ++ [r₂]) regs'.length
                        none s1B s2B (t1B + (c1 + 1)) (totalTime.eval n + c12) hs1'_len
                        (by simp; omega)
                        (fun r hr => by
                          simp only [List.mem_append, List.mem_singleton] at hr
                          rcases hr with hr | rfl
                          · exact Nat.le_of_lt ((hmBound r hr).trans_le (by omega))
                          · omega)
                        (by omega) (fun _ _ h => by cases h)
                    · let j := t - (T + 1)
                      have hj : j < k' := by omega
                      have ht_eq : t = T + 1 + j := by omega
                      obtain ⟨s₂j, regs₂', hrunj, hlenj, r₂s, hcfg2j⟩ := hmid2 j hj
                      have hMj : M.configAt h a t =
                          .inr (((s₁', (m1Regs, regs₂'.length)), some (s₂j, regs.length)),
                            regs₂') := by
                        rw [ht_eq]
                        change (M.execOne h)^[T + 1 + j] (M.initConfig a) = _
                        rw [Nat.add_comm (T + 1) j, Function.iterate_add_apply,
                          show (M.execOne h)^[T + 1] (M.initConfig a) = M.configAt h a (T + 1) from
                            rfl,
                          hMstart]
                        exact hrunj
                      rw [hMj]
                      change (encCompState M₁.encState M₂.encState
                        ((s₁', (m1Regs, regs₂'.length)), some (s₂j, regs.length))).length ≤ sB
                      rw [← hBoundEval]
                      have hs2j_len : (M₂.encState s₂j).length ≤ s2B := by
                        have h2 := hst₂ q j (by omega)
                        rw [hcfg2j] at h2
                        exact h2.trans hs2q
                      exact comp_encCS_le M₁.encState M₂.encState s₁' m1Regs regs₂'.length
                        (some (s₂j, regs.length)) s1B s2B (t1B + (c1 + 1)) (totalTime.eval n + c12)
                        hs1'_len (by omega)
                        (fun r hr => Nat.le_of_lt ((hmBound r hr).trans_le (by omega))) (by omega)
                        (fun s₂' b' hopt => by
                          rcases Option.some.inj hopt with hpair
                          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                          exact ⟨hs2j_len, by omega⟩)
  refine ⟨M, fun a => ?_, fun a t ht => ?_⟩
  · have h := hSimM1 a (M₁.timeBound.eval (encA a).length) le_rfl
    rw [hres₁ a] at h
    obtain ⟨T, hT, hrun, _⟩ := h
    have hTle : T ≤ M.timeBound.eval (encA a).length := by
      simpa [M, compMachine, totalTime, Polynomial.eval_add, Polynomial.eval_mul] using hT
    exact BSSOracleMachine.configAt_inl_mono hrun hTle
  · have h := hSimM1 a (M₁.timeBound.eval (encA a).length) le_rfl
    rw [hres₁ a] at h
    obtain ⟨T, hT, hrun, hst⟩ := h
    by_cases htT : t ≤ T
    · exact hst t htT
    · have hhalt := BSSOracleMachine.configAt_inl_mono hrun (by omega : T ≤ t)
      rw [hhalt]
      exact Nat.zero_le _

/-- Oracle elimination: if `f ≤_T^BSS g` and `g` is BSS polynomial-time, then `f` is BSS
polynomial-time. -/
theorem comp_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K}
    (hfg : BSSOracleReducible K encA encB f g) (hg : BSSPolyTime K encB g) :
    BSSPolyTime K encA f :=
  hfg.trans hg

end BSSOracleReducible

namespace BSSSharpPHard

/-- Transitivity of `#P`-hardness under polynomial-time BSS Turing reductions. -/
theorem trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℂ} {g : β → ℂ} (hf : BSSSharpPHard encA f)
    (hfg : BSSOracleReducible ℂ encA encB f g) : BSSSharpPHard encB g :=
  fun _ encX h hh => (hf encX h hh).trans hfg

/-- Every `Cslib.Complexity.SharpPHard` counting problem is `BSSSharpPHard`. -/
theorem of_sharpPHard {β : Type} {encB : β ↪ List Bool} {g : β → ℕ}
    (hg : SharpPHard encB g) : BSSSharpPHard encB (fun b => (g b : ℂ)) :=
  fun _ encX f hf => BSSOracleReducible.of_parsimonious (hg encX f hf)

/-- If a `BSSSharpPHard` problem is in `BSSPolyTime`, then every `#P` function is in
`BSSPolyTime`. -/
theorem polyTime_implies_sharpP_subset_bssPolyTime {β : Type} {encB : β ↪ List Bool} {g : β → ℂ}
    (hHard : BSSSharpPHard encB g) (hPoly : BSSPolyTime ℂ encB g) :
    ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
      f ∈ SharpP encA → BSSPolyTime ℂ encA (fun a => (f a : ℂ)) :=
  fun _ encA f hf => (hHard encA f hf).comp_polyTime hPoly

end BSSSharpPHard

end Papers.arxiv_1001_0464
