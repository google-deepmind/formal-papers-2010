module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.BSSSelectPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Finisher BSS Selection and Homogeneous Lagrange Interpolation

Implements `BSSOracleReducible.of_homLagrange_3x3_select`, the polynomial-time complex BSS Turing
reduction powering `Lemma mainLemma` (both general and planar):

1. **Phase 1 (straight-line matrix-vector powers)**: computes `w_k = M ^ k *ᵥ s` and
   `p_{r,k} = Fs r *ᵥ w_k` for `r ∈ {0, 1, 2}` and `k < N = (n + 2)^3 + 1` in fixed register slots.
2. **Phase 2 (greedy `fzero` selector)**: scans `r = 0, 1, 2` and `k < N`, checking `p_{r,k} ≠ 0`
   and pairwise non-vanishing determinants `u_k v_m - v_k u_m ≠ 0` via `BSSAction.fzero`, guaranteed
   to collect `n + 1` pairwise linearly independent indices by `lemma_linAlg_indices`.
3. **Phase 3 (straight-line queries + Lagrange interpolation)**: queries the oracle on the selected
   `n + 1` pairs `(r, acc[j])` and evaluates the target value via `lagrangeOuterOps` and
   `homLagrange_eq`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Auxiliary Execution Lemmas for the Three-Finisher Selection Machine -/

private def selectInitFn {α β : Type} (n : α → ℕ) (a : α) : SelectState α β :=
  .inl (a, phase1Ops3 ((n a + 2) ^ 3 + 1))

private theorem computableInPolyTime_selectInitFn {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (selectInitFn (β := β) n) encA (encSelectState encA encB) :=
  (ComputableInPolyTime.sumInl _ _).comp
    (ComputableInPolyTime.id'.prod (computableInPolyTime_phase1Ops3 hn))

private def selectMachine {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound : Polynomial ℕ) : BSSOracleMachine ℂ encA encB :=
  { State := SelectState α β
    encState := encSelectState encA encB
    consts := consts3 M s Fs x y
    init := selectInitFn n
    step := selectStepFn n query
    timeBound := timeBound
    stateBound := stateBound
    init_polyTime := computableInPolyTime_selectInitFn hn
    step_polyTime := computableInPolyTime_selectStepFn hn hquery }

private theorem encList_tl_le {γ : Type} (enc : γ ↪ List Bool) (hd : γ) (tl : List γ) :
    (encList enc tl).length ≤ (encList enc (hd :: tl)).length := by
  rw [length_encList, length_encList, List.map_cons, List.sum_cons]; omega

private theorem selectMachine_runP1 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound : Polynomial ℕ) (g : β → ℂ)
    (a : α) (regs : List ℂ) (ops : List (SLPOp β)) :
    let BM := selectMachine M s Fs x y n query hn hquery timeBound stateBound
    (BM.execOne g)^[ops.length] (.inr (.inl (a, ops), regs)) =
      .inr (.inl (a, []), evalSLPRegs g regs ops) ∧
    ∀ t ≤ ops.length,
      BM.configStateLen ((BM.execOne g)^[t] (.inr (.inl (a, ops), regs))) ≤
        (encSelectState encA encB (.inl (a, ops))).length := by
  intro BM
  induction ops generalizing regs with
  | nil =>
      refine ⟨rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; exact le_rfl
  | cons hd tl ih =>
      have hlen_dec : (encSelectState encA encB (.inl (a, tl))).length ≤
          (encSelectState encA encB (.inl (a, hd :: tl))).length := by
        rw [length_encSelectState_inl, length_encSelectState_inl]
        have := encList_tl_le (encSLPOp encB) hd tl; omega
      cases hd with
      | fop op i j =>
          let regs' := regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)]
          have hst1 : BM.execOne g (.inr (.inl (a, .fop op i j :: tl), regs)) =
              .inr (.inl (a, tl), regs') :=
            BM.execOne_inr_fop g (selectStepFn_inl_fop n query a op i j tl)
          obtain ⟨hdone, hsb⟩ := ih regs'
          refine ⟨by rw [List.length_cons, Function.iterate_succ_apply, hst1]; exact hdone,
            fun t ht => ?_⟩
          cases t with
          | zero => exact le_rfl
          | succ t' =>
              rw [Function.iterate_succ_apply, hst1]
              exact (hsb t' (by simp at ht; omega)).trans hlen_dec
      | query q =>
          let regs' := regs ++ [g q]
          have hst1 : BM.execOne g (.inr (.inl (a, .query q :: tl), regs)) =
              .inr (.inl (a, tl), regs') :=
            BM.execOne_inr_query g (selectStepFn_inl_query n query a q tl)
          obtain ⟨hdone, hsb⟩ := ih regs'
          refine ⟨by rw [List.length_cons, Function.iterate_succ_apply, hst1]; exact hdone,
            fun t ht => ?_⟩
          cases t with
          | zero => exact le_rfl
          | succ t' =>
              rw [Function.iterate_succ_apply, hst1]
              exact (hsb t' (by simp at ht; omega)).trans hlen_dec

private theorem selectMachine_runP3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound : Polynomial ℕ) (g : β → ℂ)
    (regs : List ℂ) (ops : List (SLPOp β)) (outReg : ℕ) :
    let BM := selectMachine M s Fs x y n query hn hquery timeBound stateBound
    (BM.execOne g)^[ops.length + 1] (.inr (.inr (.inr (ops, outReg)), regs)) =
      .inl ((evalSLPRegs g regs ops).getD outReg 0) ∧
    ∀ t ≤ ops.length + 1,
      BM.configStateLen ((BM.execOne g)^[t] (.inr (.inr (.inr (ops, outReg)), regs))) ≤
        (encSelectState encA encB (.inr (.inr (ops, outReg)))).length := by
  intro BM
  induction ops generalizing regs with
  | nil =>
      have hm0 : BM.step (.inr (.inr ([], outReg))) = .halt outReg :=
        selectStepFn_inr_inr_nil n query outReg
      refine ⟨by
          rw [List.length_nil, zero_add, Function.iterate_one, evalSLPRegs_nil]
          exact BM.execOne_inr_halt g hm0,
        fun t ht => ?_⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · rw [List.length_nil, zero_add, Function.iterate_one,
          BM.execOne_inr_halt g hm0, BM.configStateLen_inl]
        exact Nat.zero_le _
      · simp only [List.length_nil, zero_add] at hlt
        have ht0 : t = 0 := by omega
        subst ht0; exact le_rfl
  | cons hd tl ih =>
      have hlen_dec : (encSelectState encA encB (.inr (.inr (tl, outReg)))).length ≤
          (encSelectState encA encB (.inr (.inr (hd :: tl, outReg)))).length := by
        rw [length_encSelectState_inr_inr, length_encSelectState_inr_inr]
        have := encList_tl_le (encSLPOp encB) hd tl; omega
      cases hd with
      | fop op i j =>
          let regs' := regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)]
          have hst1 : BM.execOne g (.inr (.inr (.inr (.fop op i j :: tl, outReg)), regs)) =
              .inr (.inr (.inr (tl, outReg)), regs') :=
            BM.execOne_inr_fop g (selectStepFn_inr_inr_fop n query op i j tl outReg)
          obtain ⟨hdone, hsb⟩ := ih regs'
          refine ⟨by
              rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, hst1]
              exact hdone,
            fun t ht => ?_⟩
          cases t with
          | zero => exact le_rfl
          | succ t' =>
              rw [Function.iterate_succ_apply, hst1]
              exact (hsb t' (by simp at ht; omega)).trans hlen_dec
      | query q =>
          let regs' := regs ++ [g q]
          have hst1 : BM.execOne g (.inr (.inr (.inr (.query q :: tl, outReg)), regs)) =
              .inr (.inr (.inr (tl, outReg)), regs') :=
            BM.execOne_inr_query g (selectStepFn_inr_inr_query n query q tl outReg)
          obtain ⟨hdone, hsb⟩ := ih regs'
          refine ⟨by
              rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, hst1]
              exact hdone,
            fun t ht => ?_⟩
          cases t with
          | zero => exact le_rfl
          | succ t' =>
              rw [Function.iterate_succ_apply, hst1]
              exact (hsb t' (by simp at ht; omega)).trans hlen_dec

private theorem selectMachine_p2CheckLoop {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound S2 : Polynomial ℕ) (g : β → ℂ)
    (hS2Bound : ∀ (a : α) (r k : ℕ) (acc : List ℕ) (chk sub rl : ℕ),
      r < 3 → k ≤ (n a + 2) ^ 3 + 1 → acc.length ≤ n a + 1 →
      (∀ m ∈ acc, m < (n a + 2) ^ 3 + 1) → chk ≤ n a + 1 → sub ≤ 5 →
      rl ≤ regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) →
      (encSelectState encA encB (.inr (.inl (a, ((r, k), ((acc, chk), (sub, rl))))))).length ≤
        S2.eval (encA a).length)
    (a : α) (r : Fin 3) (k : ℕ) (acc : List ℕ) (regs : List ℂ)
    (hk : k < (n a + 2) ^ 3 + 1) (haccLt : acc.length < n a + 1)
    (hmem : ∀ m ∈ acc, m < (n a + 2) ^ 3 + 1)
    (hge : regBase3 ((n a + 2) ^ 3 + 1) ≤ regs.length)
    (hpvals : ∀ (r' : Fin 3) (k' : ℕ), k' < (n a + 2) ^ 3 + 1 →
      regs.getD (uReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
      regs.getD (vReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1)
    (chk : ℕ) (hchk : chk ≤ acc.length)
    (hrlBound : regs.length + 3 * (acc.length - chk) ≤
      regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1))
    (hprev : ∀ i < chk,
      (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ (acc.getD i 0) *ᵥ s)) 1 -
      (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ (acc.getD i 0) *ᵥ s)) 0 ≠ 0) :
    let BM := selectMachine M s Fs x y n query hn hquery timeBound stateBound
    ∃ (steps : ℕ) (regs' : List ℂ) (acc' : List ℕ),
      steps ≤ 4 * (acc.length - chk) + 1 ∧
      regs'.length = regs.length + 3 * (steps / 4) ∧
      regs'.length ≤ regs.length + 3 * (acc.length - chk) ∧
      (∀ i < regs.length, regs'.getD i 0 = regs.getD i 0) ∧
      acc' = (if ∀ m ∈ acc,
          (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
          (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0
        then acc ++ [k] else acc) ∧
      (BM.execOne g)^[steps]
        (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs)) =
        .inr (.inr (.inl (a, ((r.val, k + 1), ((acc', 0), (0, regs'.length))))), regs') ∧
      ∀ t ≤ steps,
        BM.configStateLen ((BM.execOne g)^[t]
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs))) ≤
          S2.eval (encA a).length := by
  intro BM
  let N := (n a + 2) ^ 3 + 1
  obtain ⟨rem, hrem⟩ : ∃ rem, acc.length - chk = rem := ⟨acc.length - chk, rfl⟩
  induction rem generalizing chk regs with
  | zero =>
      have hce : chk = acc.length := by omega
      subst hce
      have hall : ∀ m ∈ acc,
          (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
          (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0 := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
        have hp := hprev i hi
        rw [List.getD_eq_getElem _ _ hi] at hp
        exact hp
      have hstep : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, acc.length), (2, regs.length))))), regs)) =
          .inr (.inr (.inl (a, ((r.val, k + 1), ((acc ++ [k], 0), (0, regs.length))))), regs) :=
        BM.execOne_inr_noop g (selectStepFn_phase2_sub2_ge n query a r.val k acc acc.length
          regs.length (by omega) (by omega) (Nat.lt_irrefl _))
      refine ⟨1, regs, acc ++ [k], by omega, by simp, by omega, fun _ _ => rfl,
        (ite_eq_left hall).symm, hstep, fun t ht => ?_⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · rw [Function.iterate_one, hstep]
        exact hS2Bound a r.val (k + 1) (acc ++ [k]) 0 0 regs.length r.isLt (by omega)
          (by simp; omega)
          (fun m hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h | rfl
            · exact hmem m h
            · exact hk)
          (by omega) (by omega) (by omega)
      · have ht0 : t = 0 := by omega
        subst ht0
        exact hS2Bound a r.val k acc acc.length 2 regs.length r.isLt (by omega)
          (by omega) hmem (by omega) (by omega) (by omega)
  | succ rem ih =>
      have hchkLt : chk < acc.length := by omega
      let m := acc.getD chk 0
      have hm_mem : m ∈ acc := by
        rw [show m = acc[chk] from List.getD_eq_getElem _ _ hchkLt]
        exact List.getElem_mem hchkLt
      have hmN : m < N := hmem m hm_mem
      have hget : ∀ (L : List ℂ) (v : ℂ) (i : ℕ), i < L.length →
          (L ++ [v]).getD i 0 = L.getD i 0 := fun L v i hi => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
          List.getD_eq_getElem _ _ hi]
      have hlast : ∀ (L : List ℂ) (v : ℂ), (L ++ [v]).getD L.length 0 = v := fun L v => by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
      have hu_k_lt : uReg3 N r.val k < regs.length := (uReg3_lt_regBase3 r.isLt hk).trans_le hge
      have hv_k_lt : vReg3 N r.val k < regs.length := (vReg3_lt_regBase3 r.isLt hk).trans_le hge
      have hu_m_lt : uReg3 N r.val m < regs.length := (uReg3_lt_regBase3 r.isLt hmN).trans_le hge
      have hv_m_lt : vReg3 N r.val m < regs.length := (vReg3_lt_regBase3 r.isLt hmN).trans_le hge
      let uk := (Fs r *ᵥ (M ^ k *ᵥ s)) 0
      let vk := (Fs r *ᵥ (M ^ k *ᵥ s)) 1
      let um := (Fs r *ᵥ (M ^ m *ᵥ s)) 0
      let vm := (Fs r *ᵥ (M ^ m *ᵥ s)) 1
      let d0 := regs.getD (uReg3 N r.val k) 0 * regs.getD (vReg3 N r.val m) 0
      let regs1 := regs ++ [d0]
      let d1 := regs1.getD (vReg3 N r.val k) 0 * regs1.getD (uReg3 N r.val m) 0
      let regs2 := regs1 ++ [d1]
      let d2 := regs2.getD regs.length 0 - regs2.getD (regs.length + 1) 0
      let regs3 := regs2 ++ [d2]
      have hl1 : regs1.length = regs.length + 1 := by simp [regs1]
      have hl2 : regs2.length = regs.length + 2 := by simp [regs2, hl1]
      have hl3 : regs3.length = regs.length + 3 := by simp [regs3, hl2]
      have hd0 : d0 = uk * vm := by
        dsimp only [d0, uk, vm]; rw [(hpvals r k hk).1, (hpvals r m hmN).2]
      have hd1 : d1 = vk * um := by
        dsimp only [d1, regs1, vk, um]
        rw [hget _ _ _ hv_k_lt, hget _ _ _ hu_m_lt, (hpvals r k hk).2, (hpvals r m hmN).1]
      have hd2 : d2 = uk * vm - vk * um := by
        have h0' : regs2.getD regs.length 0 = d0 := by
          rw [hget _ _ _ (by omega)]; exact hlast regs d0
        have h1' : regs2.getD (regs.length + 1) 0 = d1 := by rw [← hl1]; exact hlast regs1 d1
        rw [show d2 = regs2.getD regs.length 0 - regs2.getD (regs.length + 1) 0 from rfl,
          h0', h1', hd0, hd1]
      have hregs3_last : regs3.getD (regs.length + 2) 0 = uk * vm - vk * um := by
        rw [← hl2, hlast regs2 d2, hd2]
      have hregs3_pre : ∀ i < regs.length, regs3.getD i 0 = regs.getD i 0 := fun i hi => by
        dsimp only [regs3, regs2, regs1]
        rw [hget _ _ _ (by simp; omega), hget _ _ _ (by simp; omega), hget _ _ _ hi]
      have hs1 : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs)) =
          .inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (3, regs.length + 1))))), regs1) := by
        have hm : BM.step (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length)))))) = _ :=
          selectStepFn_phase2_sub2_lt n query a r.val k acc chk regs.length
            (by omega) (by omega) hchkLt
        exact (BM.execOne_inr_fop g hm).trans (by simp only [FieldOp.eval_mul, regs1, d0, m, N])
      have hs2 : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (3, regs.length + 1))))), regs1)) =
          .inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (4, regs.length + 2))))), regs2) := by
        have hm : BM.step (.inr (.inl (a, ((r.val, k), ((acc, chk), (3, regs.length + 1)))))) = _ :=
          selectStepFn_phase2_sub3 n query a r.val k acc chk (regs.length + 1)
            (by omega) (by omega)
        exact (BM.execOne_inr_fop g hm).trans (by simp only [FieldOp.eval_mul, regs2, d1, m, N])
      have hs3 : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (4, regs.length + 2))))), regs2)) =
          .inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (5, regs.length + 3))))), regs3) := by
        have hm : BM.step (.inr (.inl (a, ((r.val, k), ((acc, chk), (4, regs.length + 2)))))) = _ :=
          selectStepFn_phase2_sub4 n query a r.val k acc chk (regs.length + 2)
            (by omega) (by omega)
        exact (BM.execOne_inr_fop g hm).trans (by
          simp only [FieldOp.eval_sub, Nat.add_sub_cancel,
            show regs.length + 2 - 1 = regs.length + 1 by omega, regs3, d2])
      have hb0123 : ∀ t ≤ 3,
          BM.configStateLen ((BM.execOne g)^[t]
            (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs))) ≤
            S2.eval (encA a).length := by
        intro t ht
        interval_cases t
        · exact hS2Bound a r.val k acc chk 2 regs.length r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
        · rw [Function.iterate_one, hs1]
          exact hS2Bound a r.val k acc chk 3 (regs.length + 1) r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
        · change BM.configStateLen (BM.execOne g (BM.execOne g _)) ≤ _
          rw [hs1, hs2]
          exact hS2Bound a r.val k acc chk 4 (regs.length + 2) r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
        · change BM.configStateLen (BM.execOne g (BM.execOne g (BM.execOne g _))) ≤ _
          rw [hs1, hs2, hs3]
          exact hS2Bound a r.val k acc chk 5 (regs.length + 3) r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
      by_cases hdet : uk * vm - vk * um = 0
      · have hs4 : BM.execOne g
            (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (5, regs.length + 3))))), regs3)) =
            .inr (.inr (.inl (a, ((r.val, k + 1), ((acc, 0), (0, regs3.length))))), regs3) := by
          have hm : BM.step (.inr (.inl (a, ((r.val, k), ((acc, chk), (5, regs.length + 3)))))) =
              _ := selectStepFn_phase2_sub5 n query a r.val k acc chk (regs.length + 3)
            (by omega) (by omega)
          rw [BM.execOne_inr_fzero_eq g hm
            (by rw [show regs.length + 3 - 1 = regs.length + 2 by omega, hregs3_last, hdet]), hl3]
        have hrun4 : (BM.execOne g)^[4]
            (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs)) =
            .inr (.inr (.inl (a, ((r.val, k + 1), ((acc, 0), (0, regs3.length))))), regs3) := by
          change BM.execOne g (BM.execOne g (BM.execOne g (BM.execOne g _))) = _
          rw [hs1, hs2, hs3, hs4]
        have hnotall : ¬ ∀ m' ∈ acc,
            (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m' *ᵥ s)) 1 -
            (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m' *ᵥ s)) 0 ≠ 0 := fun h =>
          h m hm_mem hdet
        refine ⟨4, regs3, acc, by omega, by simp [hl3], by omega, hregs3_pre,
          by simp only [hnotall, ↓reduceIte], hrun4, fun t ht => ?_⟩
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · rw [hrun4]
          exact hS2Bound a r.val (k + 1) acc 0 0 regs3.length r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
        · exact hb0123 t (by omega)
      · have hs4 : BM.execOne g
            (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (5, regs.length + 3))))), regs3)) =
            .inr (.inr (.inl (a, ((r.val, k), ((acc, chk + 1), (2, regs3.length))))), regs3) := by
          have hm : BM.step (.inr (.inl (a, ((r.val, k), ((acc, chk), (5, regs.length + 3)))))) =
              _ := selectStepFn_phase2_sub5 n query a r.val k acc chk (regs.length + 3)
            (by omega) (by omega)
          rw [BM.execOne_inr_fzero_ne g hm
            (by rw [show regs.length + 3 - 1 = regs.length + 2 by omega, hregs3_last]; exact hdet),
            hl3]
        have hrun4 : (BM.execOne g)^[4]
            (.inr (.inr (.inl (a, ((r.val, k), ((acc, chk), (2, regs.length))))), regs)) =
            .inr (.inr (.inl (a, ((r.val, k), ((acc, chk + 1), (2, regs3.length))))), regs3) := by
          change BM.execOne g (BM.execOne g (BM.execOne g (BM.execOne g _))) = _
          rw [hs1, hs2, hs3, hs4]
        have hprev' : ∀ i < chk + 1,
            (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ (acc.getD i 0) *ᵥ s)) 1 -
            (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ (acc.getD i 0) *ᵥ s)) 0 ≠ 0 := by
          intro i hi
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
          · exact hdet
          · exact hprev i hlt
        have hpvals3 : ∀ (r' : Fin 3) (k' : ℕ), k' < N →
            regs3.getD (uReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
            regs3.getD (vReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1 := fun r' k' hk' => by
          have hu : uReg3 N r'.val k' < regs.length := (uReg3_lt_regBase3 r'.isLt hk').trans_le hge
          have hv : vReg3 N r'.val k' < regs.length := (vReg3_lt_regBase3 r'.isLt hk').trans_le hge
          rw [hregs3_pre _ hu, hregs3_pre _ hv]
          exact hpvals r' k' hk'
        obtain ⟨st', regs', acc', hst'le, hlen', hlen'le, hpre', hacc', hrun', hsb'⟩ :=
          ih regs3 (by omega) hpvals3 (chk + 1) (by omega) (by omega) hprev' (by omega)
        refine ⟨4 + st', regs', acc', by omega, ?_, by omega,
          fun i hi => by rw [hpre' i (by omega), hregs3_pre i hi], hacc',
          by rw [Nat.add_comm 4 st', Function.iterate_add_apply, hrun4]; exact hrun',
          fun t ht => ?_⟩
        · have hdiv : (4 + st') / 4 = 1 + st' / 4 := by omega
          rw [hdiv, hlen', hl3]; omega
        · by_cases ht4 : t < 4
          · exact hb0123 t (by omega)
          · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 4 := ⟨t - 4, by omega⟩
            rw [Function.iterate_add_apply, hrun4]
            exact hsb' t' (by omega)

private theorem selectMachine_p2OneK {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound S2 : Polynomial ℕ) (g : β → ℂ)
    (hS2Bound : ∀ (a : α) (r k : ℕ) (acc : List ℕ) (chk sub rl : ℕ),
      r < 3 → k ≤ (n a + 2) ^ 3 + 1 → acc.length ≤ n a + 1 →
      (∀ m ∈ acc, m < (n a + 2) ^ 3 + 1) → chk ≤ n a + 1 → sub ≤ 5 →
      rl ≤ regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) →
      (encSelectState encA encB (.inr (.inl (a, ((r, k), ((acc, chk), (sub, rl))))))).length ≤
        S2.eval (encA a).length)
    (a : α) (r : Fin 3) (k : ℕ) (acc : List ℕ) (regs : List ℂ)
    (hk : k < (n a + 2) ^ 3 + 1) (haccLt : acc.length < n a + 1)
    (hmem : ∀ m ∈ acc, m < (n a + 2) ^ 3 + 1)
    (hge : regBase3 ((n a + 2) ^ 3 + 1) ≤ regs.length)
    (hrlBound : regs.length + 3 * (n a + 1) ≤
      regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1))
    (hpvals : ∀ (r' : Fin 3) (k' : ℕ), k' < (n a + 2) ^ 3 + 1 →
      regs.getD (uReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
      regs.getD (vReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1) :
    let BM := selectMachine M s Fs x y n query hn hquery timeBound stateBound
    ∃ (steps : ℕ) (regs' : List ℂ) (acc' : List ℕ),
      steps ≤ 4 * (n a + 1) + 4 ∧
      regs.length ≤ regs'.length ∧
      regs'.length ≤ regs.length + 3 * (n a + 1) ∧
      (∀ i < regs.length, regs'.getD i 0 = regs.getD i 0) ∧
      acc' = greedyAdd (fun t => Fs r *ᵥ (M ^ t *ᵥ s)) k acc ∧
      (BM.execOne g)^[steps]
        (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (0, regs.length))))), regs)) =
        .inr (.inr (.inl (a, ((r.val, k + 1), ((acc', 0), (0, regs'.length))))), regs') ∧
      ∀ t ≤ steps,
        BM.configStateLen ((BM.execOne g)^[t]
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (0, regs.length))))), regs))) ≤
          S2.eval (encA a).length := by
  intro BM
  have hCheck := selectMachine_p2CheckLoop M s Fs x y n query hn hquery timeBound stateBound S2 g
    hS2Bound a r k acc regs hk haccLt hmem hge hpvals 0 (Nat.zero_le _) (by omega)
    (fun i hi => (Nat.not_lt_zero i hi).elim)
  by_cases hu0 : (Fs r *ᵥ (M ^ k *ᵥ s)) 0 = 0
  · have hs0 : BM.execOne g
        (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (0, regs.length))))), regs)) =
        .inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (1, regs.length))))), regs) :=
      BM.execOne_inr_fzero_eq g
        (selectStepFn_phase2_sub0 n query a r.val k acc 0 regs.length (by omega) (by omega))
        (by rw [(hpvals r k hk).1, hu0])
    by_cases hv0 : (Fs r *ᵥ (M ^ k *ᵥ s)) 1 = 0
    · have hs1 : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (1, regs.length))))), regs)) =
          .inr (.inr (.inl (a, ((r.val, k + 1), ((acc, 0), (0, regs.length))))), regs) :=
        BM.execOne_inr_fzero_eq g
          (selectStepFn_phase2_sub1 n query a r.val k acc 0 regs.length (by omega) (by omega))
          (by rw [(hpvals r k hk).2, hv0])
      refine ⟨2, regs, acc, by omega, le_rfl, by omega, fun _ _ => rfl,
        (greedyAdd_of_zero hu0 hv0).symm,
        by change BM.execOne g (BM.execOne g _) = _; rw [hs0, hs1], fun t ht => ?_⟩
      interval_cases t
      · exact hS2Bound a r.val k acc 0 0 regs.length r.isLt (by omega) (by omega) hmem
          (by omega) (by omega) (by omega)
      · rw [Function.iterate_one, hs0]
        exact hS2Bound a r.val k acc 0 1 regs.length r.isLt (by omega) (by omega) hmem
          (by omega) (by omega) (by omega)
      · change BM.configStateLen (BM.execOne g (BM.execOne g _)) ≤ _
        rw [hs0, hs1]
        exact hS2Bound a r.val (k + 1) acc 0 0 regs.length r.isLt (by omega) (by omega) hmem
          (by omega) (by omega) (by omega)
    · have hs1 : BM.execOne g
          (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (1, regs.length))))), regs)) =
          .inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (2, regs.length))))), regs) :=
        BM.execOne_inr_fzero_ne g
          (selectStepFn_phase2_sub1 n query a r.val k acc 0 regs.length (by omega) (by omega))
          (by rw [(hpvals r k hk).2]; exact hv0)
      obtain ⟨st, regs', acc', hstle, hleneq, hlenle, hpre', hacc', hrun', hsb'⟩ := hCheck
      refine ⟨2 + st, regs', acc', by omega, by omega, by omega, hpre', ?_, ?_, fun t ht => ?_⟩
      · rw [hacc']
        by_cases hli : ∀ m ∈ acc,
            (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
            (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0
        · rw [ite_eq_left hli, greedyAdd_of_indep (fun h => hv0 h.2) hli]
        · rw [ite_eq_right hli, greedyAdd_of_dep (by push Not at hli; exact hli)]
      · rw [Nat.add_comm 2 st, Function.iterate_add_apply]
        change (BM.execOne g)^[st] (BM.execOne g (BM.execOne g _)) = _
        rw [hs0, hs1]
        exact hrun'
      · by_cases ht2 : t < 2
        · interval_cases t
          · exact hS2Bound a r.val k acc 0 0 regs.length r.isLt (by omega) (by omega) hmem
              (by omega) (by omega) (by omega)
          · rw [Function.iterate_one, hs0]
            exact hS2Bound a r.val k acc 0 1 regs.length r.isLt (by omega) (by omega) hmem
              (by omega) (by omega) (by omega)
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
          rw [Function.iterate_add_apply]
          change BM.configStateLen ((BM.execOne g)^[t'] (BM.execOne g (BM.execOne g _))) ≤ _
          rw [hs0, hs1]
          exact hsb' t' (by omega)
  · have hs0 : BM.execOne g
        (.inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (0, regs.length))))), regs)) =
        .inr (.inr (.inl (a, ((r.val, k), ((acc, 0), (2, regs.length))))), regs) :=
      BM.execOne_inr_fzero_ne g
        (selectStepFn_phase2_sub0 n query a r.val k acc 0 regs.length (by omega) (by omega))
        (by rw [(hpvals r k hk).1]; exact hu0)
    obtain ⟨st, regs', acc', hstle, hleneq, hlenle, hpre', hacc', hrun', hsb'⟩ := hCheck
    refine ⟨1 + st, regs', acc', by omega, by omega, by omega, hpre', ?_, ?_, fun t ht => ?_⟩
    · rw [hacc']
      by_cases hli : ∀ m ∈ acc,
          (Fs r *ᵥ (M ^ k *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
          (Fs r *ᵥ (M ^ k *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0
      · rw [ite_eq_left hli, greedyAdd_of_indep (fun h => hu0 h.1) hli]
      · rw [ite_eq_right hli, greedyAdd_of_dep (by push Not at hli; exact hli)]
    · rw [Nat.add_comm 1 st, Function.iterate_add_apply, Function.iterate_one, hs0]
      exact hrun'
    · cases t with
      | zero =>
          exact hS2Bound a r.val k acc 0 0 regs.length r.isLt (by omega) (by omega) hmem
            (by omega) (by omega) (by omega)
      | succ t' =>
          rw [Function.iterate_succ_apply, hs0]
          exact hsb' t' (by omega)

private theorem selectMachine_p2ScanFinisher {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (timeBound stateBound S2 : Polynomial ℕ) (g : β → ℂ)
    (hS2Bound : ∀ (a : α) (r k : ℕ) (acc : List ℕ) (chk sub rl : ℕ),
      r < 3 → k ≤ (n a + 2) ^ 3 + 1 → acc.length ≤ n a + 1 →
      (∀ m ∈ acc, m < (n a + 2) ^ 3 + 1) → chk ≤ n a + 1 → sub ≤ 5 →
      rl ≤ regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) →
      (encSelectState encA encB (.inr (.inl (a, ((r, k), ((acc, chk), (sub, rl))))))).length ≤
        S2.eval (encA a).length)
    (a : α) (r : Fin 3) (regs0 : List ℂ)
    (hge0 : regBase3 ((n a + 2) ^ 3 + 1) ≤ regs0.length)
    (hrl0 : regs0.length + 3 * ((n a + 2) ^ 3 + 1) * (n a + 1) ≤
      regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1))
    (hpvals0 : ∀ (r' : Fin 3) (k' : ℕ), k' < (n a + 2) ^ 3 + 1 →
      regs0.getD (uReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
      regs0.getD (vReg3 ((n a + 2) ^ 3 + 1) r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1)
    (K : ℕ) (hKN : K ≤ (n a + 2) ^ 3 + 1) :
    let BM := selectMachine M s Fs x y n query hn hquery timeBound stateBound
    ∃ (steps : ℕ) (k' : ℕ) (acc' : List ℕ) (regs' : List ℂ),
      steps ≤ K * (4 * (n a + 1) + 4) ∧
      k' ≤ K ∧
      acc'.length ≤ n a + 1 ∧
      (∀ m ∈ acc', m < (n a + 2) ^ 3 + 1) ∧
      (∀ m ∈ acc', (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0 ∨ (Fs r *ᵥ (M ^ m *ᵥ s)) 1 ≠ 0) ∧
      (∀ i j : Fin acc'.length, i ≠ j →
        (Fs r *ᵥ (M ^ acc'[i.val] *ᵥ s)) 0 * (Fs r *ᵥ (M ^ acc'[j.val] *ᵥ s)) 1 -
        (Fs r *ᵥ (M ^ acc'[i.val] *ᵥ s)) 1 * (Fs r *ᵥ (M ^ acc'[j.val] *ᵥ s)) 0 ≠ 0) ∧
      (acc'.length = n a + 1 ∨
        (k' = K ∧ ∀ k0 < K,
          ((Fs r *ᵥ (M ^ k0 *ᵥ s)) 0 = 0 ∧ (Fs r *ᵥ (M ^ k0 *ᵥ s)) 1 = 0) ∨
          ∃ m ∈ acc',
            (Fs r *ᵥ (M ^ k0 *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
            (Fs r *ᵥ (M ^ k0 *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 = 0)) ∧
      regs0.length ≤ regs'.length ∧
      regs'.length ≤ regs0.length + 3 * K * (n a + 1) ∧
      (∀ i < regs0.length, regs'.getD i 0 = regs0.getD i 0) ∧
      (BM.execOne g)^[steps]
        (.inr (.inr (.inl (a, ((r.val, 0), (([], 0), (0, regs0.length))))), regs0)) =
        .inr (.inr (.inl (a, ((r.val, k'), ((acc', 0), (0, regs'.length))))), regs') ∧
      ∀ t ≤ steps,
        BM.configStateLen ((BM.execOne g)^[t]
          (.inr (.inr (.inl (a, ((r.val, 0), (([], 0), (0, regs0.length))))), regs0))) ≤
          S2.eval (encA a).length := by
  intro BM
  induction K with
  | zero =>
      refine ⟨0, 0, [], regs0, by omega, le_rfl, by simp, fun _ h => by simp at h,
        fun _ h => by simp at h, fun i => Fin.elim0 i,
        Or.inr ⟨rfl, fun k0 hk0 => (Nat.not_lt_zero k0 hk0).elim⟩,
        le_rfl, by simp, fun _ _ => rfl, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      exact hS2Bound a r.val 0 [] 0 0 regs0.length r.isLt (by omega) (by simp)
        (fun _ h => by simp at h) (by omega) (by omega) (by omega)
  | succ K ih =>
      obtain ⟨st, k', acc', regs', hst, hk', hlen', hmem', hnz', hli', hdisj, hge_r, hrl', hpre',
        hrun', hsb'⟩ := ih (Nat.le_of_succ_le hKN)
      rcases hdisj with hdone | ⟨hk'eq, hcov⟩
      · refine ⟨st, k', acc', regs', by
          have : K * (4 * (n a + 1) + 4) ≤ (K + 1) * (4 * (n a + 1) + 4) :=
            Nat.mul_le_mul_right _ (Nat.le_succ K)
          omega, by omega, by omega, hmem', hnz', hli', Or.inl hdone, hge_r,
          by
            have : 3 * K * (n a + 1) ≤ 3 * (K + 1) * (n a + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.le_succ K))
            omega,
          hpre', hrun', hsb'⟩
      · subst k'
        by_cases hfull : acc'.length = n a + 1
        · refine ⟨st, K, acc', regs', by
            have : K * (4 * (n a + 1) + 4) ≤ (K + 1) * (4 * (n a + 1) + 4) :=
              Nat.mul_le_mul_right _ (Nat.le_succ K)
            omega, by omega, by omega, hmem', hnz', hli', Or.inl hfull, hge_r,
            by
              have : 3 * K * (n a + 1) ≤ 3 * (K + 1) * (n a + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.le_succ K))
              omega,
            hpre', hrun', hsb'⟩
        · have haccLt : acc'.length < n a + 1 := by omega
          have hKN' : K < (n a + 2) ^ 3 + 1 := hKN
          have hge' : regBase3 ((n a + 2) ^ 3 + 1) ≤ regs'.length := hge0.trans hge_r
          have hrlStep : regs'.length + 3 * (n a + 1) ≤
              regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) := by
            have h1 : 3 * K * (n a + 1) + 3 * (n a + 1) = 3 * (K + 1) * (n a + 1) := by ring
            have h2 : 3 * (K + 1) * (n a + 1) ≤ 3 * ((n a + 2) ^ 3 + 1) * (n a + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hKN)
            omega
          have hpvals' : ∀ (r' : Fin 3) (k0 : ℕ), k0 < (n a + 2) ^ 3 + 1 →
              regs'.getD (uReg3 ((n a + 2) ^ 3 + 1) r'.val k0) 0 = (Fs r' *ᵥ (M ^ k0 *ᵥ s)) 0 ∧
              regs'.getD (vReg3 ((n a + 2) ^ 3 + 1) r'.val k0) 0 = (Fs r' *ᵥ (M ^ k0 *ᵥ s)) 1 :=
            fun r' k0 hk0 => by
              have hu : uReg3 ((n a + 2) ^ 3 + 1) r'.val k0 < regs0.length :=
                (uReg3_lt_regBase3 r'.isLt hk0).trans_le hge0
              have hv : vReg3 ((n a + 2) ^ 3 + 1) r'.val k0 < regs0.length :=
                (vReg3_lt_regBase3 r'.isLt hk0).trans_le hge0
              rw [hpre' _ hu, hpre' _ hv]
              exact hpvals0 r' k0 hk0
          obtain ⟨st1, regs'', acc'', hst1, hge'', hrl'', hpre'', hacc'', hrun'', hsb''⟩ :=
            selectMachine_p2OneK M s Fs x y n query hn hquery timeBound stateBound S2 g hS2Bound
              a r K acc' regs' hKN' haccLt hmem' hge' hrlStep hpvals'
          have htotSt : st + st1 ≤ (K + 1) * (4 * (n a + 1) + 4) := by
            have : (K + 1) * (4 * (n a + 1) + 4) =
                K * (4 * (n a + 1) + 4) + (4 * (n a + 1) + 4) := by ring
            omega
          have htotRL : regs''.length ≤ regs0.length + 3 * (K + 1) * (n a + 1) := by
            have : 3 * (K + 1) * (n a + 1) = 3 * K * (n a + 1) + 3 * (n a + 1) := by ring
            omega
          have hpre_all : ∀ i < regs0.length, regs''.getD i 0 = regs0.getD i 0 := fun i hi => by
            rw [hpre'' i (by omega), hpre' i hi]
          have hrun_all : (BM.execOne g)^[st + st1]
              (.inr (.inr (.inl (a, ((r.val, 0), (([], 0), (0, regs0.length))))), regs0)) =
              .inr (.inr (.inl (a, ((r.val, K + 1), ((acc'', 0), (0, regs''.length))))),
                regs'') :=
            by rw [Nat.add_comm st st1, Function.iterate_add_apply, hrun']; exact hrun''
          have hsb_all : ∀ t ≤ st + st1,
              BM.configStateLen ((BM.execOne g)^[t]
                (.inr (.inr (.inl (a, ((r.val, 0), (([], 0), (0, regs0.length))))), regs0))) ≤
                S2.eval (encA a).length := fun t ht => by
            by_cases hts : t ≤ st
            · exact hsb' t hts
            · obtain ⟨t', rfl⟩ : ∃ t', t = t' + st := ⟨t - st, by omega⟩
              rw [Function.iterate_add_apply, hrun']
              exact hsb'' t' (by omega)
          by_cases hzero : (Fs r *ᵥ (M ^ K *ᵥ s)) 0 = 0 ∧ (Fs r *ᵥ (M ^ K *ᵥ s)) 1 = 0
          · have haeq : acc'' = acc' := by rw [hacc'', greedyAdd_of_zero hzero.1 hzero.2]
            rw [haeq] at hrun_all
            refine ⟨st + st1, K + 1, acc', regs'', htotSt, le_rfl, by omega, hmem', hnz', hli',
              Or.inr ⟨rfl, fun k0 hk0 => ?_⟩, hge_r.trans hge'', htotRL, hpre_all, hrun_all,
              hsb_all⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk0) with rfl | hlt
            · exact Or.inl hzero
            · exact hcov k0 hlt
          · have hnzK : (Fs r *ᵥ (M ^ K *ᵥ s)) 0 ≠ 0 ∨ (Fs r *ᵥ (M ^ K *ᵥ s)) 1 ≠ 0 := by
              by_contra h; push Not at h; exact hzero h
            by_cases hall : ∀ m ∈ acc',
                (Fs r *ᵥ (M ^ K *ᵥ s)) 0 * (Fs r *ᵥ (M ^ m *ᵥ s)) 1 -
                (Fs r *ᵥ (M ^ K *ᵥ s)) 1 * (Fs r *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0
            · have haeq : acc'' = acc' ++ [K] := by
                rw [hacc'', greedyAdd_of_indep hzero hall]
              rw [haeq] at hrun_all
              refine ⟨st + st1, K + 1, acc' ++ [K], regs'', htotSt, le_rfl, by simp; omega,
                fun m hm => by
                  simp only [List.mem_append, List.mem_singleton] at hm
                  rcases hm with h | rfl
                  · exact hmem' m h
                  · exact hKN',
                fun m hm => by
                  simp only [List.mem_append, List.mem_singleton] at hm
                  rcases hm with h | rfl
                  · exact hnz' m h
                  · exact hnzK,
                fun i j hij => ?_,
                Or.inr ⟨rfl, fun k0 hk0 => ?_⟩, hge_r.trans hge'', htotRL, hpre_all, hrun_all,
                hsb_all⟩
              · have hlenA : (acc' ++ [K]).length = acc'.length + 1 := by simp
                by_cases hi : i.val < acc'.length <;> by_cases hj : j.val < acc'.length
                · simp only [List.getElem_append_left hi, List.getElem_append_left hj]
                  exact hli' ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by
                    simpa using congrArg Fin.val h)))
                · have hjeq : j.val = acc'.length := by have := j.isLt; omega
                  simp only [List.getElem_append_left hi, hjeq, List.getElem_append_right le_rfl,
                    Nat.sub_self, List.getElem_cons_zero]
                  exact pairwiseLinIndep_symm_fin2 (hall _ (List.getElem_mem hi))
                · have hieq : i.val = acc'.length := by have := i.isLt; omega
                  simp only [hieq, List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_cons_zero, List.getElem_append_left hj]
                  exact hall _ (List.getElem_mem hj)
                · exfalso; apply hij; ext; have := i.isLt; have := j.isLt; omega
              · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk0) with hk0eq | hlt
                · rw [hk0eq]; exact Or.inr ⟨K, by simp, by ring⟩
                · rcases hcov k0 hlt with hz | ⟨m, hm, hd⟩
                  · exact Or.inl hz
                  · exact Or.inr ⟨m, List.mem_append_left _ hm, hd⟩
            · have haeq : acc'' = acc' := by
                rw [hacc'', greedyAdd_of_dep (by push Not at hall; exact hall)]
              rw [haeq] at hrun_all
              push Not at hall
              obtain ⟨m, hm, hd⟩ := hall
              refine ⟨st + st1, K + 1, acc', regs'', htotSt, le_rfl, by omega, hmem', hnz', hli',
                Or.inr ⟨rfl, fun k0 hk0 => ?_⟩, hge_r.trans hge'', htotRL, hpre_all, hrun_all,
                hsb_all⟩
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk0) with rfl | hlt
              · exact Or.inr ⟨m, hm, hd⟩
              · exact hcov k0 hlt

/-! ### Factored Bounds & Phase-3 Evaluation Helpers -/

private theorem select_phase3_bound {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {n : α → ℕ} {query : α × (ℕ × ℕ) → β}
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (Pn : Polynomial ℕ)
    (hPn : ∀ a, (encUnary (n a)).length ≤ Pn.eval (encA a).length) :
    ∃ Q3 : Polynomial ℕ, ∀ (a : α) (r : ℕ) (acc : List ℕ) (rl : ℕ),
      r < 3 → acc.length = n a + 1 → (∀ m ∈ acc, m < (n a + 2) ^ 3 + 1) →
      rl ≤ regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) →
      (encSelectState encA encB (.inr (.inr (phase3Prog n query a r acc rl)))).length ≤
        Q3.eval (encA a).length := by
  have hP3Comp := computableInPolyTime_phase3Prog hn hquery
  obtain ⟨Q, hQ⟩ := hP3Comp.exists_polynomial_eval_length_le Polynomial.X
  let polyN : Polynomial ℕ := Pn + Polynomial.C 2
  let polyM : Polynomial ℕ := polyN ^ 3 + Polynomial.C 1
  let polyRL : Polynomial ℕ :=
    Polynomial.C 34 + Polynomial.C 45 * polyM + Polynomial.C 9 * polyM * (Pn + Polynomial.C 1)
  let polyAcc : Polynomial ℕ :=
    (Pn + Polynomial.C 1) * (Polynomial.C 2 * (polyM + Polynomial.C 2) + Polynomial.C 1)
  let polyIn : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
      (Polynomial.C 2 * Polynomial.C 5 + Polynomial.C 1 +
        (Polynomial.C 2 * polyAcc + Polynomial.C 1 + (polyRL + Polynomial.C 2)))
  refine ⟨Q.comp polyIn + Polynomial.C 4, fun a r acc rl hr hlen hmem hrl => ?_⟩
  have hna : n a ≤ Pn.eval (encA a).length := by
    have h := hPn a
    change (List.replicate (n a) true).length ≤ Pn.eval (encA a).length at h
    simpa using h
  let N := (n a + 2) ^ 3 + 1
  change rl ≤ regBase3 N + 9 * N * (n a + 1) at hrl
  have hNle : N ≤ polyM.eval (encA a).length := by
    simp only [N, polyM, polyN, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 3) 1
  have hAccLen : (encList encNat acc).length ≤ polyAcc.eval (encA a).length := by
    rw [length_encList]
    have h1 : ∀ x ∈ acc.map (fun m => 2 * (encNat m).length + 1), x ≤ 2 * (N + 2) + 1 := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      have := length_encNat_le_add_two m; have := hmem m hm; omega
    have h2 := List.sum_le_length_nsmul _ _ h1
    simp only [List.length_map, smul_eq_mul] at h2
    have h3 : acc.length * (2 * (N + 2) + 1) ≤ polyAcc.eval (encA a).length := by
      simp only [polyAcc, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      rw [hlen]; exact Nat.mul_le_mul (by omega) (by omega)
    exact h2.trans h3
  have hRLle : (encNat rl).length ≤ (polyRL + Polynomial.C 2).eval (encA a).length := by
    have h1 := length_encNat_le_add_two rl
    have hrb : regBase3 N ≤ 34 + 45 * N := regBase3_le N
    have hrl' : rl ≤ polyRL.eval (encA a).length := by
      simp only [polyRL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have hm1 : 45 * N ≤ 45 * polyM.eval (encA a).length := Nat.mul_le_mul_left 45 hNle
      have hm2 : 9 * N * (n a + 1) ≤
          9 * polyM.eval (encA a).length * (Pn.eval (encA a).length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 hNle) (by omega)
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  have hRle : (encNat r).length ≤ 5 := (length_encNat_le_add_two r).trans (by omega)
  have hInLe : (encPair encA (encPair encNat (encPair (encList encNat) encNat))
      (a, (r, (acc, rl)))).length ≤ polyIn.eval (encA a).length := by
    simp only [length_encPair, polyIn, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_C] at hRLle
    omega
  have hQmono : ∀ {u v : ℕ}, u ≤ v → Q.eval u ≤ Q.eval v := fun {u v} huv => by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv i)
  have hP3Out := (hQ (a, (r, (acc, rl)))).trans (hQmono hInLe)
  simp only [Polynomial.eval_X] at hP3Out
  rcases hp : phase3Prog n query a r acc rl with ⟨ops, out⟩
  rw [hp, length_encPair] at hP3Out
  dsimp only at hP3Out
  rw [length_encSelectState_inr_inr]
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
  omega

private theorem select_s2_bound {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {n : α → ℕ}
    (Pn : Polynomial ℕ)
    (hPn : ∀ a, (encUnary (n a)).length ≤ Pn.eval (encA a).length) :
    let polyM : Polynomial ℕ := (Pn + Polynomial.C 2) ^ 3 + Polynomial.C 1
    let polyRL : Polynomial ℕ :=
      Polynomial.C 34 + Polynomial.C 45 * polyM + Polynomial.C 9 * polyM * (Pn + Polynomial.C 1)
    let polyAcc : Polynomial ℕ :=
      (Pn + Polynomial.C 1) * (Polynomial.C 2 * (polyM + Polynomial.C 2) + Polynomial.C 1)
    let S2 : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 20 +
        Polynomial.C 8 * (polyM + Polynomial.C 2) +
        Polynomial.C 8 * polyAcc +
        Polynomial.C 8 * (Pn + Polynomial.C 3) +
        Polynomial.C 8 * (polyRL + Polynomial.C 2)
    ∀ (a : α) (r k : ℕ) (acc : List ℕ) (chk sub rl : ℕ),
      r < 3 → k ≤ (n a + 2) ^ 3 + 1 → acc.length ≤ n a + 1 →
      (∀ m ∈ acc, m < (n a + 2) ^ 3 + 1) → chk ≤ n a + 1 → sub ≤ 5 →
      rl ≤ regBase3 ((n a + 2) ^ 3 + 1) + 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) →
      (encSelectState encA encB (.inr (.inl (a, ((r, k), ((acc, chk), (sub, rl))))))).length ≤
        S2.eval (encA a).length := by
  intro polyM polyRL polyAcc S2 a r k acc chk sub rl hr hk haccLen hmem hchk hsub hrl
  have hna : n a ≤ Pn.eval (encA a).length := by
    have h := hPn a
    change (List.replicate (n a) true).length ≤ Pn.eval (encA a).length at h
    simpa using h
  let N := (n a + 2) ^ 3 + 1
  change rl ≤ regBase3 N + 9 * N * (n a + 1) at hrl
  have hNle : N ≤ polyM.eval (encA a).length := by
    simp only [N, polyM, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 3) 1
  have hR : (encNat r).length ≤ 5 := (length_encNat_le_add_two r).trans (by omega)
  have hK : (encNat k).length ≤ polyM.eval (encA a).length + 2 :=
    (length_encNat_le_add_two k).trans (by omega)
  have hSub : (encNat sub).length ≤ 7 := (length_encNat_le_add_two sub).trans (by omega)
  have hChk : (encNat chk).length ≤ Pn.eval (encA a).length + 3 :=
    (length_encNat_le_add_two chk).trans (by omega)
  have hRL : (encNat rl).length ≤ polyRL.eval (encA a).length + 2 := by
    have h1 := length_encNat_le_add_two rl
    have hrb : regBase3 N ≤ 34 + 45 * N := regBase3_le N
    have hrl' : rl ≤ polyRL.eval (encA a).length := by
      simp only [polyRL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have hm1 : 45 * N ≤ 45 * polyM.eval (encA a).length := Nat.mul_le_mul_left 45 hNle
      have hm2 : 9 * N * (n a + 1) ≤
          9 * polyM.eval (encA a).length * (Pn.eval (encA a).length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 hNle) (by omega)
      omega
    omega
  have hAcc : (encList encNat acc).length ≤ polyAcc.eval (encA a).length := by
    rw [length_encList]
    have h1 : ∀ x ∈ acc.map (fun m => 2 * (encNat m).length + 1), x ≤ 2 * (N + 2) + 1 := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      have := length_encNat_le_add_two m; have := hmem m hm; omega
    have h2 := List.sum_le_length_nsmul _ _ h1
    simp only [List.length_map, smul_eq_mul] at h2
    have h3 : acc.length * (2 * (N + 2) + 1) ≤ polyAcc.eval (encA a).length := by
      simp only [polyAcc, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact h2.trans h3
  simp only [length_encSelectState_inr_inl, length_encPair, S2, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem select_phase3_eval {α β : Type} {f : α → ℂ} {g : β → ℂ}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (rW : Fin 3) (accW : List ℕ) (regs2 : List ℂ)
    (hlenW : accW.length = n a + 1)
    (hmemW : ∀ m ∈ accW, m < (n a + 2) ^ 3 + 1)
    (hliW : ∀ i j : Fin accW.length, i ≠ j →
      (Fs rW *ᵥ (M ^ accW[i.val] *ᵥ s)) 0 * (Fs rW *ᵥ (M ^ accW[j.val] *ᵥ s)) 1 -
      (Fs rW *ᵥ (M ^ accW[i.val] *ᵥ s)) 1 * (Fs rW *ᵥ (M ^ accW[j.val] *ᵥ s)) 0 ≠ 0)
    (hge2 : regBase3 ((n a + 2) ^ 3 + 1) ≤ regs2.length)
    (hpre : ∀ i < 34, regs2.getD i 0 = (consts3 M s Fs x y).getD i 0)
    (hpvals : ∀ (r : Fin 3) (k : ℕ), k < (n a + 2) ^ 3 + 1 →
      regs2.getD (uReg3 ((n a + 2) ^ 3 + 1) r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ∧
      regs2.getD (vReg3 ((n a + 2) ^ 3 + 1) r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 1)
    (hpoly : ∃ z : Fin (n a + 1) → ℂ,
      f a = ∑ j : Fin (n a + 1), z j * x ^ j.val * y ^ (n a - j.val) ∧
      ∀ (r : Fin 3) (k : ℕ), k < (n a + 2) ^ 3 + 1 → g (query (a, (r.val, k))) =
        ∑ j : Fin (n a + 1),
          z j * (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ^ j.val * (Fs r *ᵥ (M ^ k *ᵥ s)) 1 ^ (n a - j.val)) :
    let prog3 := phase3Prog n query a rW.val accW regs2.length
    prog3.1.length = (n a + 1) + (n a + 1) * (8 * (n a + 1) + 2) ∧
    (evalSLPRegs g regs2 prog3.1).getD prog3.2 0 = f a := by
  intro prog3
  let na := n a
  let N := (na + 2) ^ 3 + 1
  have hprog3Len : prog3.1.length = (na + 1) + (na + 1) * (8 * (na + 1) + 2) := by
    dsimp only [prog3]
    rw [phase3Prog_fst, List.length_append, List.length_map, List.length_range,
      lagrangeOuterOps_fst, List.length_flatMap]
    congr 1
    have hbody : ∀ k ∈ List.range (n a + 1),
        ((List.range (n a + 1)).flatMap (fun l =>
          lagrangeInnerOps (β := β)
            (fun j => uReg3 ((n a + 2) ^ 3 + 1) rW.val (accW.getD j 0))
            (fun j => vReg3 ((n a + 2) ^ 3 + 1) rW.val (accW.getD j 0)) k l
            (if l = 0 then 1
              else regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * l - 1)
            (regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * l)) ++
          [SLPOp.fop .mul (regs2.length + k)
            (regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * (n a + 1) - 1),
           SLPOp.fop .add
            (if k = 0 then 0 else regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) - 1)
            (regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * (n a + 1))]).length =
          8 * (n a + 1) + 2 := by
      intro k _
      rw [List.length_append, List.length_flatMap]
      have h8 : ∀ l ∈ List.range (n a + 1),
          (lagrangeInnerOps (β := β)
            (fun j => uReg3 ((n a + 2) ^ 3 + 1) rW.val (accW.getD j 0))
            (fun j => vReg3 ((n a + 2) ^ 3 + 1) rW.val (accW.getD j 0)) k l
            (if l = 0 then 1
              else regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * l - 1)
            (regs2.length + (n a + 1) + k * (8 * (n a + 1) + 2) + 8 * l)).length = 8 :=
        fun l _ => length_lagrangeInnerOps _ _ _ _ _ _
      rw [List.map_congr_left h8, List.map_const', List.sum_replicate, smul_eq_mul,
        List.length_range]
      simp only [List.length_cons, List.length_nil]
      ring
    rw [List.map_congr_left hbody, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range]
  obtain ⟨z, hf, hg⟩ := hpoly
  let qs := (List.range (na + 1)).map fun j =>
    SLPOp.query (query (a, (rW.val, accW.getD j 0)))
  let lag := lagrangeOuterOps (β := β)
    (fun j => uReg3 N rW.val (accW.getD j 0)) (fun j => vReg3 N rW.val (accW.getD j 0))
    regs2.length na
  have hqsEval : ∀ m : ℕ,
      let bm := (List.range m).map fun j => SLPOp.query (query (a, (rW.val, accW.getD j 0)))
      let rm := evalSLPRegs g regs2 bm
      rm.length = regs2.length + m ∧
        (∀ i < regs2.length, rm.getD i 0 = regs2.getD i 0) ∧
        ∀ j < m, rm.getD (regs2.length + j) 0 = g (query (a, (rW.val, accW.getD j 0))) := by
    intro m
    induction m with
    | zero =>
        exact ⟨by simp, fun _ _ => rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ m ih =>
        obtain ⟨hlm, hpm, hqm⟩ := ih
        have hsp : ((List.range (m + 1)).map fun j =>
            SLPOp.query (query (a, (rW.val, accW.getD j 0)))) =
            ((List.range m).map fun j => SLPOp.query (query (a, (rW.val, accW.getD j 0)))) ++
              [SLPOp.query (query (a, (rW.val, accW.getD m 0)))] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        dsimp only
        rw [hsp, evalSLPRegs_append]
        simp only [evalSLPRegs_cons_query, evalSLPRegs_nil]
        have hlen' : (evalSLPRegs g regs2 ((List.range m).map fun j =>
              SLPOp.query (query (a, (rW.val, accW.getD j 0)))) ++
            [g (query (a, (rW.val, accW.getD m 0)))]).length = regs2.length + (m + 1) := by
          rw [List.length_append, List.length_singleton, hlm]; omega
        refine ⟨hlen', fun i hi => ?_, fun j hj => ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hlen']; omega),
            List.getElem_append_left (by rw [hlm]; omega),
            ← List.getD_eq_getElem _ _ (by rw [hlm]; omega)]
          exact hpm i hi
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
          · rw [← hlm, List.getD_eq_getElem _ _ (by simp),
              List.getElem_append_right le_rfl]; simp
          · rw [List.getD_eq_getElem _ _ (by rw [hlen']; omega),
              List.getElem_append_left (by rw [hlm]; omega),
              ← List.getD_eq_getElem _ _ (by rw [hlm]; omega)]
            exact hqm j hlt
  obtain ⟨hlq, hpq, hqq⟩ := hqsEval (na + 1)
  set regs3 := evalSLPRegs g regs2 qs
  have haccLtN : ∀ j ≤ na, accW.getD j 0 < N := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hmemW _ (List.getElem_mem (by omega))
  have h34_r2 : 34 ≤ regs2.length := (thirtyfour_le_regBase3 N).trans hge2
  have hlagEval := evalSLPRegs_lagrangeOuterOps g
    (fun j => uReg3 N rW.val (accW.getD j 0)) (fun j => vReg3 N rW.val (accW.getD j 0))
    regs2.length na x y
    (fun j => (Fs rW *ᵥ (M ^ (accW.getD j 0) *ᵥ s)) 0)
    (fun j => (Fs rW *ᵥ (M ^ (accW.getD j 0) *ᵥ s)) 1)
    (fun j => g (query (a, (rW.val, accW.getD j 0))))
    regs3 hlq (by omega)
    (by rw [hpq 0 (by omega), hpre 0 (by decide)]; rfl)
    (by rw [hpq 1 (by omega), hpre 1 (by decide)]; rfl)
    (by rw [hpq 2 (by omega), hpre 2 (by decide)]; rfl)
    (by rw [hpq 3 (by omega), hpre 3 (by decide)]; rfl)
    (fun j hj => by
      have hlt := haccLtN j hj
      exact ⟨(uReg3_lt_regBase3 rW.isLt hlt).trans_le hge2,
        (vReg3_lt_regBase3 rW.isLt hlt).trans_le hge2⟩)
    (fun j hj => by
      have hlt := haccLtN j hj
      rw [hpq _ ((uReg3_lt_regBase3 rW.isLt hlt).trans_le hge2), (hpvals rW _ hlt).1])
    (fun j hj => by
      have hlt := haccLtN j hj
      rw [hpq _ ((vReg3_lt_regBase3 rW.isLt hlt).trans_le hge2), (hpvals rW _ hlt).2])
    (fun j hj => hqq j (Nat.lt_succ_of_le hj))
  refine ⟨hprog3Len, ?_⟩
  have h1 : (evalSLPRegs g regs2 prog3.1).getD prog3.2 0 =
      ∑ k ∈ Finset.range (na + 1), g (query (a, (rW.val, accW.getD k 0))) *
        ∏ l ∈ Finset.range (na + 1),
          if l = k then 1 else
            (x * (Fs rW *ᵥ (M ^ (accW.getD l 0) *ᵥ s)) 1 -
              y * (Fs rW *ᵥ (M ^ (accW.getD l 0) *ᵥ s)) 0) /
            ((Fs rW *ᵥ (M ^ (accW.getD k 0) *ᵥ s)) 0 *
                (Fs rW *ᵥ (M ^ (accW.getD l 0) *ᵥ s)) 1 -
              (Fs rW *ᵥ (M ^ (accW.getD k 0) *ᵥ s)) 1 *
                (Fs rW *ᵥ (M ^ (accW.getD l 0) *ᵥ s)) 0) := by
    dsimp only [prog3]
    rw [phase3Prog_fst, phase3Prog_snd, evalSLPRegs_append]
    exact hlagEval
  rw [h1, hf, homLagrange_eq
    (fun k : Fin (na + 1) => (Fs rW *ᵥ (M ^ (accW.getD k.val 0) *ᵥ s)) 0)
    (fun k : Fin (na + 1) => (Fs rW *ᵥ (M ^ (accW.getD k.val 0) *ᵥ s)) 1)
    (fun k l hkl => by
      have hk : k.val < accW.length := by omega
      have hl : l.val < accW.length := by omega
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl]
      exact hliW ⟨k.val, hk⟩ ⟨l.val, hl⟩ (fun h => hkl (Fin.ext (by
        simpa using congrArg Fin.val h))))
    z x y]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg rW (accW.getD k.val 0) (haccLtN k.val (Nat.le_of_lt_succ k.isLt))]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [ite_eq_right (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hl))]

/-! ### Main Three-Finisher Selection + Homogeneous Lagrange Theorem -/

/-- **Three-finisher BSS selection and homogeneous Lagrange interpolation** (`Lemma mainLemma`):
given a fixed nonsingular `3 × 3` matrix `M`, a nonzero starter `s` that is never a column
eigenvector of `M ^ k` (`k ≥ 1`), and three rank-2 finishers `Fs 0, Fs 1, Fs 2` with trivial
row-space intersection, any function `f a = ∑ j, z j * x ^ j * y ^ (n a - j)` whose oracle
values at `(a, r, k)` equal
`∑ j, z j * (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ^ j * (Fs r *ᵥ (M ^ k *ᵥ s)) 1 ^ (n a - j)`
reduces to `g` in polynomial time in the complex BSS model. -/
theorem BSSOracleReducible.of_homLagrange_3x3_select {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℂ} {g : β → ℂ}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ) (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ)
    (x y : ℂ) (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB)
    (hM : IsUnit M.det) (hs : s ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ, M ^ k *ᵥ s ≠ c • s)
    (hRank : ∀ r, (Fs r).rank = 2)
    (hInter : ⨅ r : Fin 3, rowSpace (Fs r) = ⊥)
    (hpoly : ∀ a, ∃ z : Fin (n a + 1) → ℂ,
      f a = ∑ j : Fin (n a + 1), z j * x ^ j.val * y ^ (n a - j.val) ∧
      ∀ (r : Fin 3) (k : ℕ), k < (n a + 2) ^ 3 + 1 → g (query (a, (r.val, k))) =
        ∑ j : Fin (n a + 1),
          z j * (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ^ j.val * (Fs r *ᵥ (M ^ k *ᵥ s)) 1 ^ (n a - j.val)) :
    BSSOracleReducible ℂ encA encB f g := by
  let encS := encSelectState encA encB
  have hInit := computableInPolyTime_selectInitFn (encA := encA) (encB := encB) hn
  obtain ⟨Pn, hPn'⟩ := hn.exists_polynomial_eval_length_le Polynomial.X
  have hPn : ∀ a, (encUnary (n a)).length ≤ Pn.eval (encA a).length := fun a => by
    simpa only [Polynomial.eval_X] using hPn' a
  obtain ⟨P1, hP1⟩ := hInit.exists_polynomial_eval_length_le Polynomial.X
  obtain ⟨Q3, hQ3⟩ := select_phase3_bound hn hquery Pn hPn
  let polyM : Polynomial ℕ := (Pn + Polynomial.C 2) ^ 3 + Polynomial.C 1
  let T1 : Polynomial ℕ := Polynomial.C 45 * polyM + Polynomial.C 2
  let T2 : Polynomial ℕ :=
    Polynomial.C 3 * polyM * (Polynomial.C 4 * (Pn + Polynomial.C 1) + Polynomial.C 8) +
      Polynomial.C 6
  let T3 : Polynomial ℕ :=
    (Pn + Polynomial.C 1) * (Polynomial.C 8 * (Pn + Polynomial.C 1) + Polynomial.C 3) +
      Polynomial.C 4
  let totalTime : Polynomial ℕ := T1 + T2 + T3
  let polyRL : Polynomial ℕ :=
    Polynomial.C 34 + Polynomial.C 45 * polyM + Polynomial.C 9 * polyM * (Pn + Polynomial.C 1)
  let polyAcc : Polynomial ℕ :=
    (Pn + Polynomial.C 1) * (Polynomial.C 2 * (polyM + Polynomial.C 2) + Polynomial.C 1)
  let S2 : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 20 +
      Polynomial.C 8 * (polyM + Polynomial.C 2) +
      Polynomial.C 8 * polyAcc +
      Polynomial.C 8 * (Pn + Polynomial.C 3) +
      Polynomial.C 8 * (polyRL + Polynomial.C 2)
  let totalState : Polynomial ℕ := P1 + S2 + Q3
  let BM := selectMachine M s Fs x y n query hn hquery totalTime totalState
  have hS2Bound := select_s2_bound (encA := encA) (encB := encB) Pn hPn
  have hMain : ∀ a : α,
      ∃ (tTot : ℕ), tTot ≤ BM.timeBound.eval (encA a).length ∧
        BM.configAt g a tTot = .inl (f a) ∧
        ∀ t ≤ tTot,
          BM.configStateLen (BM.configAt g a t) ≤ BM.stateBound.eval (encA a).length := by
    intro a
    let na := n a
    let N := (na + 2) ^ 3 + 1
    have hna : na ≤ Pn.eval (encA a).length := by
      have h := hPn a
      change (List.replicate na true).length ≤ Pn.eval (encA a).length at h
      simpa using h
    have hNle : N ≤ polyM.eval (encA a).length := by
      simp only [N, polyM, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 3) 1
    have hP1Len : (encS (selectInitFn n a)).length ≤ P1.eval (encA a).length := by
      simpa only [Polynomial.eval_X] using hP1 a
    -- Phase 1
    let ops1 := phase1Ops3 (β := β) N
    have hops1Len : ops1.length = 15 * (N - 1) + 30 * N := length_phase1Ops3 N
    obtain ⟨hP1Done, hP1SB⟩ := selectMachine_runP1 M s Fs x y n query hn hquery
      totalTime totalState g a (consts3 M s Fs x y) ops1
    set regs1 := evalSLPRegs g (consts3 M s Fs x y) ops1
    obtain ⟨hl1, hpre1, hpvals1⟩ := evalSLPRegs_phase1Ops3 g M s Fs x y N (by omega)
    have hregs1Len : regs1.length = regBase3 N := hl1
    have hP1ToP2 : BM.execOne g (.inr (.inl (a, []), regs1)) =
        .inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1) := by
      have hm : BM.step (.inl (a, [])) = _ := selectStepFn_inl_nil n query a
      rw [BM.execOne_inr_noop g hm, hregs1Len]
    let t1 := ops1.length + 1
    have hAt1 : BM.configAt g a t1 =
        .inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1) := by
      change (BM.execOne g)^[ops1.length + 1] (.inr (.inl (a, ops1), consts3 M s Fs x y)) = _
      rw [Function.iterate_succ_apply', hP1Done, hP1ToP2]
    have hStEval : BM.stateBound.eval (encA a).length =
        P1.eval (encA a).length + S2.eval (encA a).length + Q3.eval (encA a).length := by
      simp only [BM, selectMachine, totalState, Polynomial.eval_add]
    have hSB1 : ∀ t ≤ t1,
        BM.configStateLen (BM.configAt g a t) ≤ BM.stateBound.eval (encA a).length := by
      intro t ht
      rw [hStEval]
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · rw [hAt1]
        have h1 : (encSelectState encA encB
            (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))))).length ≤
            S2.eval (encA a).length :=
          hS2Bound a 0 0 [] 0 0 regs1.length (by decide) (by omega) (by simp)
            (fun _ h => by simp at h) (by omega) (by omega)
            (by rw [hregs1Len]; exact Nat.le_add_right _ _)
        change (encSelectState encA encB _).length ≤ _
        omega
      · have h1 : BM.configStateLen
            ((BM.execOne g)^[t] (.inr (.inl (a, ops1), consts3 M s Fs x y))) ≤
            (encSelectState encA encB (.inl (a, ops1))).length := hP1SB t (by omega)
        change BM.configStateLen
          ((BM.execOne g)^[t] (.inr (.inl (a, ops1), consts3 M s Fs x y))) ≤ _
        have h2 : (encSelectState encA encB (.inl (a, ops1))).length ≤ P1.eval (encA a).length :=
          hP1Len
        omega
    -- Phase 2: scan r = 0, then r = 1, then r = 2
    obtain ⟨r₀, S, hScard, hSli⟩ := lemma_linAlg_indices hM hs hNoEig hRank hInter (na + 2)
    have hS_nz : ∀ k ∈ S,
        (Fs r₀ *ᵥ (M ^ k.val *ᵥ s)) 0 ≠ 0 ∨ (Fs r₀ *ᵥ (M ^ k.val *ᵥ s)) 1 ≠ 0 := by
      intro k hk
      have hne_exists : ∃ k' ∈ S, k' ≠ k := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ {k} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
        have := (Finset.card_le_card hsub).trans (by simp : ({k} : Finset _).card ≤ 1)
        omega
      obtain ⟨k', hk', hne⟩ := hne_exists
      have hli := (pairwiseLinIndep_fin2_iff _ _).mp (hSli hk hk' hne.symm)
      by_contra hz; push Not at hz
      exact hli (by simp [hz.1, hz.2])
    have hS_det : (S : Set (Fin N)).Pairwise fun k₁ k₂ =>
        (Fs r₀ *ᵥ (M ^ k₁.val *ᵥ s)) 0 * (Fs r₀ *ᵥ (M ^ k₂.val *ᵥ s)) 1 -
        (Fs r₀ *ᵥ (M ^ k₁.val *ᵥ s)) 1 * (Fs r₀ *ᵥ (M ^ k₂.val *ᵥ s)) 0 ≠ 0 :=
      fun k₁ hk₁ k₂ hk₂ hne => (pairwiseLinIndep_fin2_iff _ _).mp (hSli hk₁ hk₂ hne)
    have hNotFail_r0 : ∀ (acc : List ℕ),
        acc.length < na + 1 →
        (∀ m ∈ acc, (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 0 ≠ 0 ∨ (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 1 ≠ 0) →
        (∀ k0 < N,
          ((Fs r₀ *ᵥ (M ^ k0 *ᵥ s)) 0 = 0 ∧ (Fs r₀ *ᵥ (M ^ k0 *ᵥ s)) 1 = 0) ∨
          ∃ m ∈ acc,
            (Fs r₀ *ᵥ (M ^ k0 *ᵥ s)) 0 * (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 1 -
            (Fs r₀ *ᵥ (M ^ k0 *ᵥ s)) 1 * (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 0 = 0) → False := by
      intro acc hlt hnz hcov
      have hcovS : ∀ k ∈ S, ∃ m ∈ acc,
          (Fs r₀ *ᵥ (M ^ k.val *ᵥ s)) 0 * (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 1 -
          (Fs r₀ *ᵥ (M ^ k.val *ᵥ s)) 1 * (Fs r₀ *ᵥ (M ^ m *ᵥ s)) 0 = 0 := by
        intro k hk
        rcases hcov k.val k.isLt with hz | hm
        · exfalso; rcases hS_nz k hk with h0 | h1 <;> [exact h0 hz.1; exact h1 hz.2]
        · exact hm
      have hge := greedy_reaches_req (fun t => Fs r₀ *ᵥ (M ^ t *ᵥ s)) N (na + 1) S (by omega)
        hS_nz hS_det acc hnz hcovS
      omega
    have hP2Win : ∃ (t2 : ℕ) (rW : Fin 3) (kW : ℕ) (accW : List ℕ) (regs2 : List ℂ),
        t2 ≤ 3 * N * (4 * (na + 1) + 4) + 2 ∧
        accW.length = na + 1 ∧
        (∀ m ∈ accW, m < N) ∧
        (∀ i j : Fin accW.length, i ≠ j →
          (Fs rW *ᵥ (M ^ accW[i.val] *ᵥ s)) 0 * (Fs rW *ᵥ (M ^ accW[j.val] *ᵥ s)) 1 -
          (Fs rW *ᵥ (M ^ accW[i.val] *ᵥ s)) 1 * (Fs rW *ᵥ (M ^ accW[j.val] *ᵥ s)) 0 ≠ 0) ∧
        regs1.length ≤ regs2.length ∧
        regs2.length ≤ regBase3 N + 9 * N * (na + 1) ∧
        (∀ i < regs1.length, regs2.getD i 0 = regs1.getD i 0) ∧
        (BM.execOne g)^[t2]
          (.inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1)) =
          .inr (.inr (.inl (a, ((rW.val, kW), ((accW, 0), (0, regs2.length))))), regs2) ∧
        ∀ t ≤ t2,
          BM.configStateLen ((BM.execOne g)^[t]
            (.inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1))) ≤
            S2.eval (encA a).length := by
      have h3S : 3 * N * (4 * (na + 1) + 4) =
          N * (4 * (n a + 1) + 4) + N * (4 * (n a + 1) + 4) + N * (4 * (n a + 1) + 4) := by
        dsimp only [na]; ring
      have h9R : 9 * ((n a + 2) ^ 3 + 1) * (n a + 1) =
          3 * ((n a + 2) ^ 3 + 1) * (n a + 1) + 3 * ((n a + 2) ^ 3 + 1) * (n a + 1) +
            3 * ((n a + 2) ^ 3 + 1) * (n a + 1) := by ring
      have hScan := selectMachine_p2ScanFinisher M s Fs x y n query hn hquery
        totalTime totalState S2 g hS2Bound a
      obtain ⟨s0, k0, acc0, rg0, hs0, hk0, hlen0, hmem0, hnz0, hli0, hdisj0, hge0, hrl0, hpre0,
        hrun0, hsb0⟩ := hScan 0 regs1 (by rw [hregs1Len])
          (by rw [hregs1Len]; dsimp only [N, na]; omega) hpvals1 N le_rfl
      dsimp only [Fin.val_zero] at hrun0 hsb0
      by_cases hwin0 : acc0.length = na + 1
      · exact ⟨s0, 0, k0, acc0, rg0, by omega, hwin0, hmem0, hli0, hge0,
          by rw [hregs1Len] at hrl0; dsimp only [N, na] at hrl0 ⊢; omega, hpre0, hrun0, hsb0⟩
      · rcases hdisj0 with h | ⟨rfl, hcov0⟩
        · exact (hwin0 h).elim
        · have htr01 : BM.execOne g
              (.inr (.inr (.inl (a, ((0, N), ((acc0, 0), (0, rg0.length))))), rg0)) =
              .inr (.inr (.inl (a, ((1, 0), (([], 0), (0, rg0.length))))), rg0) :=
            BM.execOne_inr_noop g (selectStepFn_phase2_next_r n query a 0 N acc0 0 0 rg0.length
              (by omega) le_rfl (by decide))
          have hpvals_rg0 : ∀ (r' : Fin 3) (k' : ℕ), k' < N →
              rg0.getD (uReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
              rg0.getD (vReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1 := fun r' k' hk' => by
            have hu : uReg3 N r'.val k' < regs1.length := by
              rw [hregs1Len]; exact uReg3_lt_regBase3 r'.isLt hk'
            have hv : vReg3 N r'.val k' < regs1.length := by
              rw [hregs1Len]; exact vReg3_lt_regBase3 r'.isLt hk'
            rw [hpre0 _ hu, hpre0 _ hv]; exact hpvals1 r' k' hk'
          obtain ⟨s1, k1, acc1, rg1, hs1, hk1, hlen1, hmem1, hnz1, hli1, hdisj1, hge1, hrl1,
            hpre1', hrun1, hsb1⟩ := hScan 1 rg0 (by rw [← hregs1Len]; exact hge0)
              (by rw [hregs1Len] at hrl0; dsimp only [N, na] at hrl0; omega)
              hpvals_rg0 N le_rfl
          dsimp only [Fin.val_one] at hrun1 hsb1
          have hrun01 : (BM.execOne g)^[s0 + 1]
              (.inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1)) =
              .inr (.inr (.inl (a, ((1, 0), (([], 0), (0, rg0.length))))), rg0) := by
            rw [Function.iterate_succ_apply', hrun0, htr01]
          by_cases hwin1 : acc1.length = na + 1
          · refine ⟨s0 + 1 + s1, 1, k1, acc1, rg1, by omega, hwin1, hmem1, hli1, hge0.trans hge1,
              by rw [hregs1Len] at hrl0; dsimp only [N, na] at hrl0 hrl1 ⊢; omega,
              fun i hi => by rw [hpre1' i (by omega), hpre0 i hi],
              by rw [Nat.add_comm (s0 + 1) s1, Function.iterate_add_apply, hrun01]; exact hrun1,
              fun t ht => ?_⟩
            by_cases ht0 : t ≤ s0
            · exact hsb0 t ht0
            · obtain ⟨t', rfl⟩ : ∃ t', t = t' + (s0 + 1) := ⟨t - (s0 + 1), by omega⟩
              rw [Function.iterate_add_apply, hrun01]
              exact hsb1 t' (by omega)
          · rcases hdisj1 with h | ⟨rfl, hcov1⟩
            · exact (hwin1 h).elim
            · have htr12 : BM.execOne g
                  (.inr (.inr (.inl (a, ((1, N), ((acc1, 0), (0, rg1.length))))), rg1)) =
                  .inr (.inr (.inl (a, ((2, 0), (([], 0), (0, rg1.length))))), rg1) :=
                BM.execOne_inr_noop g (selectStepFn_phase2_next_r n query a 1 N acc1 0 0 rg1.length
                  (by omega) le_rfl (by decide))
              have hpvals_rg1 : ∀ (r' : Fin 3) (k' : ℕ), k' < N →
                  rg1.getD (uReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 0 ∧
                  rg1.getD (vReg3 N r'.val k') 0 = (Fs r' *ᵥ (M ^ k' *ᵥ s)) 1 :=
                fun r' k' hk' => by
                  have hu : uReg3 N r'.val k' < rg0.length :=
                    (uReg3_lt_regBase3 r'.isLt hk').trans_le (hregs1Len ▸ hge0)
                  have hv : vReg3 N r'.val k' < rg0.length :=
                    (vReg3_lt_regBase3 r'.isLt hk').trans_le (hregs1Len ▸ hge0)
                  rw [hpre1' _ hu, hpre1' _ hv]; exact hpvals_rg0 r' k' hk'
              obtain ⟨s2, k2, acc2, rg2, hs2, hk2, hlen2, hmem2, hnz2, hli2, hdisj2, hge2, hrl2,
                hpre2', hrun2, hsb2⟩ := hScan 2 rg1
                  (by rw [← hregs1Len]; exact hge0.trans hge1)
                  (by rw [hregs1Len] at hrl0; dsimp only [N, na] at hrl0 hrl1; omega)
                  hpvals_rg1 N le_rfl
              dsimp only [Fin.val_two] at hrun2 hsb2
              have hwin2 : acc2.length = na + 1 := by
                rcases hdisj2 with h | ⟨_, hcov2⟩
                · exact h
                · by_contra hne2
                  fin_cases r₀
                  · exact hNotFail_r0 acc0 (by omega) hnz0 hcov0
                  · exact hNotFail_r0 acc1 (by omega) hnz1 hcov1
                  · exact hNotFail_r0 acc2 (by omega) hnz2 hcov2
              have hrun02 : (BM.execOne g)^[s0 + 1 + s1 + 1]
                  (.inr (.inr (.inl (a, ((0, 0), (([], 0), (0, regs1.length))))), regs1)) =
                  .inr (.inr (.inl (a, ((2, 0), (([], 0), (0, rg1.length))))), rg1) := by
                rw [Function.iterate_succ_apply', Nat.add_comm (s0 + 1) s1,
                  Function.iterate_add_apply, hrun01, hrun1, htr12]
              refine ⟨s0 + 1 + s1 + 1 + s2, 2, k2, acc2, rg2, by omega, hwin2, hmem2, hli2,
                (hge0.trans hge1).trans hge2,
                by rw [hregs1Len] at hrl0; dsimp only [N, na] at hrl0 hrl1 hrl2 ⊢; omega,
                fun i hi => by rw [hpre2' i (by omega), hpre1' i (by omega), hpre0 i hi],
                by rw [Nat.add_comm (s0 + 1 + s1 + 1) s2, Function.iterate_add_apply, hrun02]
                   exact hrun2,
                fun t ht => ?_⟩
              by_cases ht0 : t ≤ s0
              · exact hsb0 t ht0
              · by_cases ht1 : t ≤ s0 + 1 + s1
                · obtain ⟨t', rfl⟩ : ∃ t', t = t' + (s0 + 1) := ⟨t - (s0 + 1), by omega⟩
                  rw [Function.iterate_add_apply, hrun01]
                  exact hsb1 t' (by omega)
                · obtain ⟨t', rfl⟩ : ∃ t', t = t' + (s0 + 1 + s1 + 1) :=
                    ⟨t - (s0 + 1 + s1 + 1), by omega⟩
                  rw [Function.iterate_add_apply, hrun02]
                  exact hsb2 t' (by omega)
    obtain ⟨t2, rW, kW, accW, regs2, ht2, hlenW, hmemW, hliW, hge2, hrl2, hpre2, hrun2, hsb2⟩ :=
      hP2Win
    let prog3 := phase3Prog n query a rW.val accW regs2.length
    have hP2ToP3 : BM.execOne g
        (.inr (.inr (.inl (a, ((rW.val, kW), ((accW, 0), (0, regs2.length))))), regs2)) =
        .inr (.inr (.inr prog3), regs2) :=
      BM.execOne_inr_noop g
        (selectStepFn_phase2_done n query a rW.val kW accW 0 0 regs2.length (by omega))
    let t12 := t1 + t2 + 1
    have hAt12 : BM.configAt g a t12 = .inr (.inr (.inr prog3), regs2) := by
      change (BM.execOne g)^[t1 + t2 + 1] (BM.initConfig a) = _
      rw [Function.iterate_succ_apply', Nat.add_comm t1 t2, Function.iterate_add_apply]
      change BM.execOne g ((BM.execOne g)^[t2] (BM.configAt g a t1)) = _
      rw [hAt1, hrun2, hP2ToP3]
    obtain ⟨hP3Done, hP3SB⟩ := selectMachine_runP3 M s Fs x y n query hn hquery
      totalTime totalState g regs2 prog3.1 prog3.2
    have h34_r1 : 34 ≤ regs1.length := by rw [hregs1Len]; exact thirtyfour_le_regBase3 N
    obtain ⟨hprog3Len, hOutEq⟩ := select_phase3_eval (f := f) (g := g) M s Fs x y n query
      a rW accW regs2 hlenW hmemW hliW (hregs1Len ▸ hge2)
      (fun i hi => by rw [hpre2 i (by omega), hpre1 i hi])
      (fun r k hk => by
        have hu : uReg3 N r.val k < regs1.length := by
          rw [hregs1Len]; exact uReg3_lt_regBase3 r.isLt hk
        have hv : vReg3 N r.val k < regs1.length := by
          rw [hregs1Len]; exact vReg3_lt_regBase3 r.isLt hk
        rw [hpre2 _ hu, hpre2 _ hv]; exact hpvals1 r k hk)
      (hpoly a)
    let tTot := t12 + (prog3.1.length + 1)
    have htTot_le : tTot ≤ BM.timeBound.eval (encA a).length := by
      change t12 + (prog3.1.length + 1) ≤ (T1 + T2 + T3).eval (encA a).length
      simp only [T1, T2, T3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, t12, t1]
      have hT1 : ops1.length + 1 ≤ 45 * polyM.eval (encA a).length + 2 := by omega
      have hT2 : t2 + 1 ≤
          3 * polyM.eval (encA a).length * (4 * (Pn.eval (encA a).length + 1) + 8) + 6 := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hNle)
          (show 4 * (na + 1) + 4 ≤ 4 * (Pn.eval (encA a).length + 1) + 8 by omega)
        omega
      have hT3 : prog3.1.length + 1 ≤
          (Pn.eval (encA a).length + 1) * (8 * (Pn.eval (encA a).length + 1) + 3) + 4 := by
        rw [hprog3Len]
        have h1 : (na + 1) + (na + 1) * (8 * (na + 1) + 2) = (na + 1) * (8 * (na + 1) + 3) := by
          ring
        rw [h1]
        have hm := Nat.mul_le_mul (show na + 1 ≤ Pn.eval (encA a).length + 1 by omega)
          (show 8 * (na + 1) + 3 ≤ 8 * (Pn.eval (encA a).length + 1) + 3 by omega)
        omega
      omega
    have hDoneTot : BM.configAt g a tTot = .inl (f a) := by
      change (BM.execOne g)^[t12 + (prog3.1.length + 1)] (BM.initConfig a) = _
      rw [Nat.add_comm t12 _, Function.iterate_add_apply]
      change (BM.execOne g)^[prog3.1.length + 1] (BM.configAt g a t12) = _
      rw [hAt12, hP3Done, hOutEq]
    have hSBTot : ∀ t ≤ tTot,
        BM.configStateLen (BM.configAt g a t) ≤ BM.stateBound.eval (encA a).length := by
      intro t ht
      by_cases h1 : t ≤ t1
      · exact hSB1 t h1
      · by_cases h2 : t ≤ t1 + t2
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + t1 := ⟨t - t1, by omega⟩
          change BM.configStateLen ((BM.execOne g)^[t' + t1] (BM.initConfig a)) ≤ _
          rw [Function.iterate_add_apply]
          change BM.configStateLen ((BM.execOne g)^[t'] (BM.configAt g a t1)) ≤ _
          rw [hAt1, hStEval]
          have hb := hsb2 t' (by omega)
          omega
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + t12 := ⟨t - t12, by omega⟩
          change BM.configStateLen ((BM.execOne g)^[t' + t12] (BM.initConfig a)) ≤ _
          rw [Function.iterate_add_apply]
          change BM.configStateLen ((BM.execOne g)^[t'] (BM.configAt g a t12)) ≤ _
          rw [hAt12, hStEval]
          have hb1 : BM.configStateLen
              ((BM.execOne g)^[t'] (.inr (.inr (.inr prog3), regs2))) ≤
              (encSelectState encA encB (.inr (.inr prog3))).length := hP3SB t' (by omega)
          have hb2 : (encSelectState encA encB (.inr (.inr prog3))).length ≤
              Q3.eval (encA a).length :=
            hQ3 a rW.val accW regs2.length rW.isLt hlenW hmemW hrl2
          omega
    exact ⟨tTot, htTot_le, hDoneTot, hSBTot⟩
  refine ⟨BM, fun a => ?_, fun a t ht => ?_⟩
  · obtain ⟨tTot, htLe, hDone, _⟩ := hMain a
    exact BSSOracleMachine.configAt_inl_mono hDone htLe
  · obtain ⟨tTot, htLe, hDone, hSB⟩ := hMain a
    by_cases hle : t ≤ tTot
    · exact hSB t hle
    · rw [BSSOracleMachine.configAt_inl_mono hDone (by omega)]
      exact Nat.zero_le _

end Papers.arxiv_1001_0464
