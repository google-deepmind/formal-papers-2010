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

public import Papers.arxiv_1001_0464.BSSInterp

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
# Three-Finisher BSS Selection: Straight-Line Blocks and Polytime Step Machine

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

/-! ### Register Layout and Phase-1 Straight-Line Block for `3 × 3` Recurrences -/

/-- Fixed `34`-element constant bank storing `[0, 1, x, y]`, `M` (`3 × 3`), `s` (`3`),
and `Fs 0, Fs 1, Fs 2` (`2 × 3` each). -/
@[expose] def consts3 (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ) (x y : ℂ) : List ℂ :=
  [0, 1, x, y,
   M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2, M 2 0, M 2 1, M 2 2,
   s 0, s 1, s 2,
   Fs 0 0 0, Fs 0 0 1, Fs 0 0 2, Fs 0 1 0, Fs 0 1 1, Fs 0 1 2,
   Fs 1 0 0, Fs 1 0 1, Fs 1 0 2, Fs 1 1 0, Fs 1 1 1, Fs 1 1 2,
   Fs 2 0 0, Fs 2 0 1, Fs 2 0 2, Fs 2 1 0, Fs 2 1 1, Fs 2 1 2]

/-- Register index holding `(M ^ k *ᵥ s) c` (`c ∈ {0, 1, 2}`). -/
@[expose] def wReg3 (k c : ℕ) : ℕ :=
  if k = 0 then 13 + c else 34 + 15 * (k - 1) + 5 * c + 4

/-- Starting register of the finisher-projection block after `w_0 .. w_{N-1}`. -/
@[expose] def pBase3 (N : ℕ) : ℕ := 34 + 15 * (N - 1)

/-- Register index holding `(Fs r *ᵥ (M ^ k *ᵥ s)) 0`. -/
@[expose] def uReg3 (N r k : ℕ) : ℕ := pBase3 N + (r * N + k) * 10 + 4

/-- Register index holding `(Fs r *ᵥ (M ^ k *ᵥ s)) 1`. -/
@[expose] def vReg3 (N r k : ℕ) : ℕ := pBase3 N + (r * N + k) * 10 + 9

/-- Total register count after Phase 1 (`wBlock3 N ++ pBlock3 N`). -/
@[expose] def regBase3 (N : ℕ) : ℕ := pBase3 N + 30 * N

/-- Five-op dot product `c0 * w0 + c1 * w1 + c2 * w2` placed at registers `base .. base + 4`. -/
@[expose] def dot3Ops {β : Type} (c0 c1 c2 w0 w1 w2 base : ℕ) : List (SLPOp β) :=
  [.fop .mul c0 w0, .fop .mul c1 w1, .fop .add base (base + 1),
   .fop .mul c2 w2, .fop .add (base + 2) (base + 3)]

/-- Phase 1a: compute `w_1 .. w_{N-1}` (`15 * (N - 1)` ops). -/
@[expose] def wBlock3 {β : Type} (N : ℕ) : List (SLPOp β) :=
  (List.range (N - 1)).flatMap fun step =>
    let w0 := wReg3 step 0
    let w1 := wReg3 step 1
    let w2 := wReg3 step 2
    let b := 34 + 15 * step
    dot3Ops 4 5 6 w0 w1 w2 b ++
      dot3Ops 7 8 9 w0 w1 w2 (b + 5) ++
      dot3Ops 10 11 12 w0 w1 w2 (b + 10)

/-- Phase 1b for a single finisher `r ∈ {0, 1, 2}` (`10 * N` ops). -/
@[expose] def pBlock3For {β : Type} (N r : ℕ) : List (SLPOp β) :=
  let f := 16 + 6 * r
  (List.range N).flatMap fun k =>
    let w0 := wReg3 k 0
    let w1 := wReg3 k 1
    let w2 := wReg3 k 2
    let b := pBase3 N + (r * N + k) * 10
    dot3Ops f (f + 1) (f + 2) w0 w1 w2 b ++
      dot3Ops (f + 3) (f + 4) (f + 5) w0 w1 w2 (b + 5)

/-- Full Phase-1 straight-line program computing all `w_k` and `p_{r,k}` (`r < 3, k < N`). -/
@[expose] def phase1Ops3 {β : Type} (N : ℕ) : List (SLPOp β) :=
  wBlock3 N ++ pBlock3For N 0 ++ pBlock3For N 1 ++ pBlock3For N 2

theorem uReg3_lt_regBase3 {N r k : ℕ} (hr : r < 3) (hk : k < N) :
    uReg3 N r k < regBase3 N := by
  unfold uReg3 regBase3; nlinarith

theorem vReg3_lt_regBase3 {N r k : ℕ} (hr : r < 3) (hk : k < N) :
    vReg3 N r k < regBase3 N := by
  unfold vReg3 regBase3; nlinarith

theorem regBase3_le (N : ℕ) : regBase3 N ≤ 34 + 45 * N := by
  unfold regBase3 pBase3; omega

theorem thirtyfour_le_regBase3 (N : ℕ) : 34 ≤ regBase3 N := by
  unfold regBase3 pBase3; omega

theorem length_phase1Ops3 {β : Type} (N : ℕ) :
    (phase1Ops3 (β := β) N).length = 15 * (N - 1) + 30 * N := by
  simp only [phase1Ops3, wBlock3, pBlock3For, dot3Ops, List.length_append, List.length_flatMap,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul]
  ring

theorem regBase3_eq_34_add_length_phase1Ops3 {β : Type} (N : ℕ) :
    34 + (phase1Ops3 (β := β) N).length = regBase3 N := by
  rw [length_phase1Ops3]; unfold regBase3 pBase3; omega

private theorem evalSLPRegs_dot3Ops {β : Type} (O : β → ℂ) (regs : List ℂ)
    (c0 c1 c2 w0 w1 w2 : ℕ) (_hc0 : c0 < regs.length) (hc1 : c1 < regs.length)
    (hc2 : c2 < regs.length) (_hw0 : w0 < regs.length) (hw1 : w1 < regs.length)
    (hw2 : w2 < regs.length) :
    let regs' := evalSLPRegs O regs (dot3Ops c0 c1 c2 w0 w1 w2 regs.length)
    regs'.length = regs.length + 5 ∧
      regs'.getD (regs.length + 4) 0 =
        regs.getD c0 0 * regs.getD w0 0 +
          regs.getD c1 0 * regs.getD w1 0 +
          regs.getD c2 0 * regs.getD w2 0 := by
  have hget : ∀ (L : List ℂ) (v : ℂ) (i : ℕ), i < L.length → (L ++ [v]).getD i 0 = L.getD i 0 :=
    fun L v i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
  have hlast : ∀ (L : List ℂ) (v : ℂ), (L ++ [v]).getD L.length 0 = v := fun L v => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
  dsimp only
  simp only [dot3Ops, evalSLPRegs_cons_fop, evalSLPRegs_nil, FieldOp.eval_mul, FieldOp.eval_add]
  set b := regs.length
  set a0 := regs.getD c0 0 * regs.getD w0 0
  set r1 := regs ++ [a0]
  set a1 := r1.getD c1 0 * r1.getD w1 0
  set r2 := r1 ++ [a1]
  set a2 := r2.getD b 0 + r2.getD (b + 1) 0
  set r3 := r2 ++ [a2]
  set a3 := r3.getD c2 0 * r3.getD w2 0
  set r4 := r3 ++ [a3]
  set a4 := r4.getD (b + 2) 0 + r4.getD (b + 3) 0
  have hl1 : r1.length = b + 1 := by simp [r1, b]
  have hl2 : r2.length = b + 2 := by simp [r2, hl1]
  have hl3 : r3.length = b + 3 := by simp [r3, hl2]
  have hl4 : r4.length = b + 4 := by simp [r4, hl3]
  refine ⟨by simp [List.length_append, hl4], ?_⟩
  rw [← hl4, hlast r4 a4]
  have ha1 : a1 = regs.getD c1 0 * regs.getD w1 0 := by
    dsimp only [a1]; rw [hget _ _ _ hc1, hget _ _ _ hw1]
  have ha2 : a2 = a0 + a1 := by
    have h0' : r2.getD b 0 = a0 := by rw [hget _ _ _ (by omega)]; exact hlast regs a0
    have h1' : r2.getD (b + 1) 0 = a1 := by rw [← hl1]; exact hlast r1 a1
    rw [show a2 = r2.getD b 0 + r2.getD (b + 1) 0 from rfl, h0', h1']
  have ha3 : a3 = regs.getD c2 0 * regs.getD w2 0 := by
    dsimp only [a3]
    rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hc2,
      hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hw2]
  have h2' : r4.getD (b + 2) 0 = a2 := by
    rw [hget _ _ _ (by omega), ← hl2]; exact hlast r2 a2
  have h3' : r4.getD (b + 3) 0 = a3 := by rw [← hl3]; exact hlast r3 a3
  rw [show a4 = r4.getD (b + 2) 0 + r4.getD (b + 3) 0 from rfl, h2', h3', ha2, ha1, ha3]

private theorem evalSLPRegs_wBlock3 {β : Type} (O : β → ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ) (x y : ℂ) (m : ℕ) :
    let cs := consts3 M s Fs x y
    let regs := evalSLPRegs O cs (wBlock3 (m + 1))
    regs.length = 34 + 15 * m ∧
      (∀ r < 34, regs.getD r 0 = cs.getD r 0) ∧
      ∀ k ≤ m, ∀ c : Fin 3, regs.getD (wReg3 k c.val) 0 = (M ^ k *ᵥ s) c := by
  let cs := consts3 M s Fs x y
  induction m with
  | zero =>
      refine ⟨by simp [wBlock3, consts3], fun _ _ => rfl, fun k hk c => ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      fin_cases c <;> simp [wBlock3, wReg3, consts3]
  | succ m ih =>
      obtain ⟨hlen, hpre, hvec⟩ := ih
      have hsplit : wBlock3 (β := β) (m + 2) =
          wBlock3 (m + 1) ++
            (dot3Ops 4 5 6 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m) ++
             dot3Ops 7 8 9 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m + 5) ++
             dot3Ops 10 11 12 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m + 10)) := by
        simp [wBlock3, List.range_succ, List.flatMap_append]
      set r0 := evalSLPRegs O cs (wBlock3 (m + 1))
      have hwlt : ∀ c < 3, wReg3 m c < r0.length := fun c hc => by
        rw [hlen]; unfold wReg3; split_ifs <;> omega
      have hw0 : r0.getD (wReg3 m 0) 0 = (M ^ m *ᵥ s) 0 := hvec m le_rfl 0
      have hw1 : r0.getD (wReg3 m 1) 0 = (M ^ m *ᵥ s) 1 := hvec m le_rfl 1
      have hw2 : r0.getD (wReg3 m 2) 0 = (M ^ m *ᵥ s) 2 := hvec m le_rfl 2
      have hdot0 := evalSLPRegs_dot3Ops O r0 4 5 6 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
        (by omega) (by omega) (by omega)
        (hwlt 0 (by omega)) (hwlt 1 (by omega)) (hwlt 2 (by omega))
      set r1 := evalSLPRegs O r0 (dot3Ops 4 5 6 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) r0.length)
      have hl1 : r1.length = 34 + 15 * m + 5 := by rw [hdot0.1, hlen]
      have hp1 : ∀ r < r0.length, r1.getD r 0 = r0.getD r 0 := fun r hr =>
        evalSLPRegs_getD_prefix O r0 _ hr
      have hdot1 := evalSLPRegs_dot3Ops O r1 7 8 9 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
        (by omega) (by omega) (by omega) (by have := hwlt 0 (by omega); omega)
        (by have := hwlt 1 (by omega); omega) (by have := hwlt 2 (by omega); omega)
      set r2 := evalSLPRegs O r1 (dot3Ops 7 8 9 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) r1.length)
      have hl2 : r2.length = 34 + 15 * m + 10 := by rw [hdot1.1, hl1]
      have hp2 : ∀ r < r1.length, r2.getD r 0 = r1.getD r 0 := fun r hr =>
        evalSLPRegs_getD_prefix O r1 _ hr
      have hdot2 := evalSLPRegs_dot3Ops O r2 10 11 12 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
        (by omega) (by omega) (by omega) (by have := hwlt 0 (by omega); omega)
        (by have := hwlt 1 (by omega); omega) (by have := hwlt 2 (by omega); omega)
      set r3 := evalSLPRegs O r2 (dot3Ops 10 11 12 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) r2.length)
      have hl3 : r3.length = 34 + 15 * (m + 1) := by rw [hdot2.1, hl2]; omega
      have hp3 : ∀ r < r2.length, r3.getD r 0 = r2.getD r 0 := fun r hr =>
        evalSLPRegs_getD_prefix O r2 _ hr
      have heq_r3 : evalSLPRegs O cs (wBlock3 (m + 2)) = r3 := by
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_append, evalSLPRegs_append]
        change evalSLPRegs O (evalSLPRegs O (evalSLPRegs O r0
          (dot3Ops 4 5 6 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m)))
          (dot3Ops 7 8 9 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m + 5)))
          (dot3Ops 10 11 12 (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) (34 + 15 * m + 10)) = r3
        rw [← hl2, ← hl1, ← hlen]
      refine ⟨by rw [heq_r3, hl3], fun r hr => ?_, fun k hk c => ?_⟩
      · rw [heq_r3, hp3 r (by omega), hp2 r (by omega), hp1 r (by omega), hpre r hr]
      · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · rw [heq_r3, pow_succ', ← Matrix.mulVec_mulVec]
          fin_cases c
          · have hidx : wReg3 (m + 1) 0 = r0.length + 4 := by simp [wReg3, hlen]
            rw [hidx, hp3 _ (by omega), hp2 _ (by omega), hdot0.2,
              hpre 4 (by decide), hpre 5 (by decide), hpre 6 (by decide), hw0, hw1, hw2]
            simp [consts3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · have hidx : wReg3 (m + 1) 1 = r1.length + 4 := by simp [wReg3, hl1]
            rw [hidx, hp3 _ (by omega), hdot1.2,
              hp1 7 (by omega), hp1 8 (by omega), hp1 9 (by omega),
              hp1 _ (hwlt 0 (by omega)), hp1 _ (hwlt 1 (by omega)), hp1 _ (hwlt 2 (by omega)),
              hpre 7 (by decide), hpre 8 (by decide), hpre 9 (by decide), hw0, hw1, hw2]
            simp [consts3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · have hidx : wReg3 (m + 1) 2 = r2.length + 4 := by simp [wReg3, hl2]
            rw [hidx, hdot2.2,
              hp2 10 (by omega), hp2 11 (by omega), hp2 12 (by omega),
              hp1 10 (by omega), hp1 11 (by omega), hp1 12 (by omega),
              hp2 _ (by have := hwlt 0 (by omega); omega),
              hp2 _ (by have := hwlt 1 (by omega); omega),
              hp2 _ (by have := hwlt 2 (by omega); omega),
              hp1 _ (hwlt 0 (by omega)), hp1 _ (hwlt 1 (by omega)), hp1 _ (hwlt 2 (by omega)),
              hpre 10 (by decide), hpre 11 (by decide), hpre 12 (by decide), hw0, hw1, hw2]
            simp [consts3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
          have hlt0 : wReg3 k c.val < r0.length := by
            rw [hlen]; unfold wReg3; split_ifs <;> fin_cases c <;> dsimp <;> omega
          rw [heq_r3, hp3 _ (by omega), hp2 _ (by omega), hp1 _ hlt0]
          exact hvec k hle c

private theorem evalSLPRegs_pBlock3For {β : Type} (O : β → ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ) (x y : ℂ) (N : ℕ) (r : Fin 3)
    (regs0 : List ℂ) (hlen0 : regs0.length = pBase3 N + r.val * N * 10)
    (hpre0 : ∀ i < 34, regs0.getD i 0 = (consts3 M s Fs x y).getD i 0)
    (hvec0 : ∀ k < N, ∀ c : Fin 3, regs0.getD (wReg3 k c.val) 0 = (M ^ k *ᵥ s) c) :
    let regs := evalSLPRegs O regs0 (pBlock3For N r.val)
    regs.length = pBase3 N + (r.val + 1) * N * 10 ∧
      (∀ i < regs0.length, regs.getD i 0 = regs0.getD i 0) ∧
      ∀ k < N, regs.getD (uReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ∧
        regs.getD (vReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 1 := by
  have haux : ∀ m ≤ N,
      let f := 16 + 6 * r.val
      let ops := (List.range m).flatMap fun k =>
        let b := pBase3 N + (r.val * N + k) * 10
        dot3Ops (β := β) f (f + 1) (f + 2) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) b ++
          dot3Ops (f + 3) (f + 4) (f + 5) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) (b + 5)
      let regs := evalSLPRegs O regs0 ops
      regs.length = pBase3 N + (r.val * N + m) * 10 ∧
        (∀ i < regs0.length, regs.getD i 0 = regs0.getD i 0) ∧
        ∀ k < m, regs.getD (uReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ∧
          regs.getD (vReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 1 := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨by simp [hlen0], fun _ _ => rfl, ?_⟩
        intro k hk
        exact (Nat.not_lt_zero k hk).elim
    | succ m ih =>
        obtain ⟨hlm, hpm, hvm⟩ := ih (Nat.le_of_succ_le hm)
        let f := 16 + 6 * r.val
        set opsm := (List.range m).flatMap fun k =>
          let b := pBase3 N + (r.val * N + k) * 10
          dot3Ops (β := β) f (f + 1) (f + 2) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) b ++
            dot3Ops (f + 3) (f + 4) (f + 5) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) (b + 5)
        set rm := evalSLPRegs O regs0 opsm
        have hsplit : ((List.range (m + 1)).flatMap fun k =>
            let b := pBase3 N + (r.val * N + k) * 10
            dot3Ops (β := β) f (f + 1) (f + 2) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) b ++
              dot3Ops (f + 3) (f + 4) (f + 5) (wReg3 k 0) (wReg3 k 1) (wReg3 k 2) (b + 5)) =
            opsm ++ (dot3Ops f (f + 1) (f + 2) (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) rm.length ++
              dot3Ops (f + 3) (f + 4) (f + 5) (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
                (rm.length + 5)) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hlm]
        have hmN : m < N := Nat.lt_of_succ_le hm
        have hwlt : ∀ c < 3, wReg3 m c < regs0.length := fun c hc => by
          rw [hlen0]; unfold wReg3 pBase3; split_ifs <;> omega
        have hflt : ∀ d < 6, f + d < regs0.length := fun d hd => by
          rw [hlen0]; unfold pBase3; dsimp only [f]; omega
        have hdot0 := evalSLPRegs_dot3Ops O rm f (f + 1) (f + 2)
          (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
          (by have := hflt 0 (by omega); omega) (by have := hflt 1 (by omega); omega)
          (by have := hflt 2 (by omega); omega) (by have := hwlt 0 (by omega); omega)
          (by have := hwlt 1 (by omega); omega) (by have := hwlt 2 (by omega); omega)
        set r1 := evalSLPRegs O rm
          (dot3Ops f (f + 1) (f + 2) (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) rm.length)
        have hl1 : r1.length = rm.length + 5 := hdot0.1
        have hp1 : ∀ i < rm.length, r1.getD i 0 = rm.getD i 0 := fun i hi =>
          evalSLPRegs_getD_prefix O rm _ hi
        have hdot1 := evalSLPRegs_dot3Ops O r1 (f + 3) (f + 4) (f + 5)
          (wReg3 m 0) (wReg3 m 1) (wReg3 m 2)
          (by have := hflt 3 (by omega); omega) (by have := hflt 4 (by omega); omega)
          (by have := hflt 5 (by omega); omega) (by have := hwlt 0 (by omega); omega)
          (by have := hwlt 1 (by omega); omega) (by have := hwlt 2 (by omega); omega)
        set r2 := evalSLPRegs O r1
          (dot3Ops (f + 3) (f + 4) (f + 5) (wReg3 m 0) (wReg3 m 1) (wReg3 m 2) r1.length)
        have hl2 : r2.length = pBase3 N + (r.val * N + (m + 1)) * 10 := by
          rw [hdot1.1, hl1, hlm]; ring
        have hp2 : ∀ i < r1.length, r2.getD i 0 = r1.getD i 0 := fun i hi =>
          evalSLPRegs_getD_prefix O r1 _ hi
        dsimp only
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_append, ← hl1]
        change r2.length = _ ∧ (∀ i < regs0.length, r2.getD i 0 = regs0.getD i 0) ∧ _
        refine ⟨hl2, fun i hi => by rw [hp2 i (by omega), hp1 i (by omega), hpm i hi],
          fun k hk => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · have hfget : ∀ d (hd : d < 6),
              rm.getD (f + d) 0 = (consts3 M s Fs x y).getD (16 + 6 * r.val + d) 0 := fun d hd => by
            rw [hpm _ (hflt d hd), hpre0 _ (by dsimp only [f]; omega)]
          have hwget : ∀ c : Fin 3, rm.getD (wReg3 k c.val) 0 = (M ^ k *ᵥ s) c := fun c => by
            rw [hpm _ (hwlt c.val c.isLt), hvec0 k hmN c]
          have hw0 : rm.getD (wReg3 k 0) 0 = (M ^ k *ᵥ s) 0 := hwget 0
          have hw1 : rm.getD (wReg3 k 1) 0 = (M ^ k *ᵥ s) 1 := hwget 1
          have hw2 : rm.getD (wReg3 k 2) 0 = (M ^ k *ᵥ s) 2 := hwget 2
          constructor
          · have hu : uReg3 N r.val k = rm.length + 4 := by simp [uReg3, hlm]
            rw [hu, hp2 _ (by omega), hdot0.2,
              show rm.getD f 0 = rm.getD (f + 0) 0 from rfl,
              hfget 0 (by omega), hfget 1 (by omega), hfget 2 (by omega),
              hw0, hw1, hw2]
            fin_cases r <;> simp [consts3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · have hv : vReg3 N r.val k = r1.length + 4 := by simp [vReg3, hl1, hlm]
            rw [hv, hdot1.2,
              hp1 (f + 3) (by have := hflt 3 (by omega); omega),
              hp1 (f + 4) (by have := hflt 4 (by omega); omega),
              hp1 (f + 5) (by have := hflt 5 (by omega); omega),
              hp1 (wReg3 k 0) (by have := hwlt 0 (by omega); omega),
              hp1 (wReg3 k 1) (by have := hwlt 1 (by omega); omega),
              hp1 (wReg3 k 2) (by have := hwlt 2 (by omega); omega),
              hfget 3 (by omega), hfget 4 (by omega), hfget 5 (by omega),
              hw0, hw1, hw2]
            fin_cases r <;> simp [consts3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · have hu_lt : uReg3 N r.val k < rm.length := by rw [hlm]; unfold uReg3; omega
          have hv_lt : vReg3 N r.val k < rm.length := by rw [hlm]; unfold vReg3; omega
          rw [hp2 _ (by omega), hp1 _ hu_lt, hp2 _ (by omega), hp1 _ hv_lt]
          exact hvm k hlt
  have h := haux N le_rfl
  refine ⟨?_, h.2.1, h.2.2⟩
  simpa [pBlock3For, Nat.add_mul, Nat.one_mul] using h.1

theorem evalSLPRegs_phase1Ops3 {β : Type} (O : β → ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ) (x y : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    let cs := consts3 M s Fs x y
    let regs := evalSLPRegs O cs (phase1Ops3 N)
    regs.length = regBase3 N ∧
      (∀ i < 34, regs.getD i 0 = cs.getD i 0) ∧
      ∀ (r : Fin 3) (k : ℕ), k < N →
        regs.getD (uReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 0 ∧
        regs.getD (vReg3 N r.val k) 0 = (Fs r *ᵥ (M ^ k *ᵥ s)) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hlw, hpw, hvw⟩ := evalSLPRegs_wBlock3 (β := β) O M s Fs x y m
  set rw := evalSLPRegs O (consts3 M s Fs x y) (wBlock3 (m + 1))
  have hvw' : ∀ k < m + 1, ∀ c : Fin 3, rw.getD (wReg3 k c.val) 0 = (M ^ k *ᵥ s) c :=
    fun k hk c => hvw k (Nat.lt_succ_iff.mp hk) c
  obtain ⟨hl0, hp0, hv0⟩ := evalSLPRegs_pBlock3For (β := β) O M s Fs x y (m + 1) 0 rw
    (by simp [pBase3, hlw]) hpw hvw'
  dsimp only [Fin.val_zero] at hl0 hp0 hv0
  set r0 := evalSLPRegs O rw (pBlock3For (m + 1) 0)
  have hr0len : r0.length = 34 + 15 * m + 10 * (m + 1) := by
    have := hl0; unfold pBase3 at this; omega
  obtain ⟨hl1, hp1, hv1⟩ := evalSLPRegs_pBlock3For (β := β) O M s Fs x y (m + 1) 1 r0
    (by simpa using hl0) (fun i hi => by rw [hp0 i (by omega), hpw i hi])
    (fun k hk c => by
      have hlt : wReg3 k c.val < rw.length := by
        rw [hlw]; unfold wReg3; split_ifs <;> fin_cases c <;> dsimp <;> omega
      rw [hp0 _ hlt, hvw' k hk c])
  dsimp only [Fin.val_one] at hl1 hp1 hv1
  set r1 := evalSLPRegs O r0 (pBlock3For (m + 1) 1)
  have hr1len : r1.length = 34 + 15 * m + 20 * (m + 1) := by
    have := hl1; unfold pBase3 at this; omega
  obtain ⟨hl2, hp2, hv2⟩ := evalSLPRegs_pBlock3For (β := β) O M s Fs x y (m + 1) 2 r1
    (by simpa using hl1) (fun i hi => by rw [hp1 i (by omega), hp0 i (by omega), hpw i hi])
    (fun k hk c => by
      have hlt : wReg3 k c.val < rw.length := by
        rw [hlw]; unfold wReg3; split_ifs <;> fin_cases c <;> dsimp <;> omega
      rw [hp1 _ (by omega), hp0 _ hlt, hvw' k hk c])
  dsimp only [Fin.val_two] at hl2 hp2 hv2
  set r2 := evalSLPRegs O r1 (pBlock3For (m + 1) 2)
  have heq : evalSLPRegs O (consts3 M s Fs x y) (phase1Ops3 (m + 1)) = r2 := by
    simp only [phase1Ops3, evalSLPRegs_append, rw, r0, r1, r2]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, hl2]; unfold regBase3; omega
  · intro i hi; rw [heq, hp2 i (by omega), hp1 i (by omega), hp0 i (by omega), hpw i hi]
  · intro r k hk
    rw [heq]
    fin_cases r <;> dsimp only
    · have hu : uReg3 (m + 1) 0 k < r0.length := by rw [hl0]; unfold uReg3; omega
      have hv : vReg3 (m + 1) 0 k < r0.length := by rw [hl0]; unfold vReg3; omega
      rw [hp2 _ (by omega), hp1 _ hu, hp2 _ (by omega), hp1 _ hv]
      exact hv0 k hk
    · have hu : uReg3 (m + 1) 1 k < r1.length := by rw [hl1]; unfold uReg3; omega
      have hv : vReg3 (m + 1) 1 k < r1.length := by rw [hl1]; unfold vReg3; omega
      rw [hp2 _ hu, hp2 _ hv]
      exact hv1 k hk
    · exact hv2 k hk

/-! ### Pure Greedy Selection Guarantees -/

/-- Pure specification of one greedy check step: accepts `k` iff `p k ≠ 0` and `p k` is linearly
independent of every `p m` for `m ∈ acc`. -/
@[expose] noncomputable def greedyAdd (p : ℕ → Fin 2 → ℂ) (k : ℕ) (acc : List ℕ) : List ℕ :=
  let _ := Classical.propDecidable
  if p k 0 = 0 ∧ p k 1 = 0 then acc
  else if ∀ m ∈ acc, p k 0 * p m 1 - p k 1 * p m 0 ≠ 0 then acc ++ [k] else acc

theorem greedyAdd_of_zero {p : ℕ → Fin 2 → ℂ} {k : ℕ} {acc : List ℕ}
    (h0 : p k 0 = 0) (h1 : p k 1 = 0) : greedyAdd p k acc = acc := by
  simp [greedyAdd, h0, h1]

theorem greedyAdd_of_indep {p : ℕ → Fin 2 → ℂ} {k : ℕ} {acc : List ℕ}
    (hnz : ¬ (p k 0 = 0 ∧ p k 1 = 0))
    (hli : ∀ m ∈ acc, p k 0 * p m 1 - p k 1 * p m 0 ≠ 0) :
    greedyAdd p k acc = acc ++ [k] := by
  unfold greedyAdd; dsimp only; rw [ite_eq_right hnz, ite_eq_left hli]

theorem greedyAdd_of_dep {p : ℕ → Fin 2 → ℂ} {k : ℕ} {acc : List ℕ}
    (hdep : ∃ m ∈ acc, p k 0 * p m 1 - p k 1 * p m 0 = 0) :
    greedyAdd p k acc = acc := by
  unfold greedyAdd; dsimp only
  split_ifs with h1 h2
  · rfl
  · obtain ⟨m, hm, hdet⟩ := hdep; exact absurd hdet (h2 m hm)
  · rfl

theorem pairwiseLinIndep_symm_fin2 {u v : Fin 2 → ℂ}
    (h : u 0 * v 1 - u 1 * v 0 ≠ 0) : v 0 * u 1 - v 1 * u 0 ≠ 0 := fun h0 =>
  h (by linear_combination -h0)

private theorem det_zero_trans_fin2 {u v w : Fin 2 → ℂ} (hw : w 0 ≠ 0 ∨ w 1 ≠ 0)
    (h1 : u 0 * w 1 - u 1 * w 0 = 0) (h2 : v 0 * w 1 - v 1 * w 0 = 0) :
    u 0 * v 1 - u 1 * v 0 = 0 := by
  rcases hw with hw0 | hw1
  · have : w 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 0 * h1 - u 0 * h2
    exact (mul_eq_zero.mp this).resolve_left hw0
  · have : w 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h1 - u 1 * h2
    exact (mul_eq_zero.mp this).resolve_left hw1

/-- Greedy selection invariant: if `S ⊆ Fin N` has `req ≤ S.card` pairwise linearly independent
nonzero vectors under `p`, then scanning `k = 0 .. N - 1` greedily must reach `acc.length = req`
(stopping early if `req` is already reached). -/
theorem greedy_reaches_req (p : ℕ → Fin 2 → ℂ) (N req : ℕ)
    (S : Finset (Fin N)) (hcard : req ≤ S.card)
    (_hS_ne : ∀ k ∈ S, p k.val 0 ≠ 0 ∨ p k.val 1 ≠ 0)
    (hS_li : (S : Set (Fin N)).Pairwise fun k₁ k₂ =>
      p k₁.val 0 * p k₂.val 1 - p k₁.val 1 * p k₂.val 0 ≠ 0)
    (acc : List ℕ)
    (hacc_nz : ∀ m ∈ acc, p m 0 ≠ 0 ∨ p m 1 ≠ 0)
    (hcov : ∀ k ∈ S, ∃ m ∈ acc, p k.val 0 * p m 1 - p k.val 1 * p m 0 = 0) :
    req ≤ acc.length := by
  classical
  -- Map each k ∈ S to some index in Fin acc.length with zero determinant; this map is injective!
  have hcov' : ∀ k ∈ S, ∃ i : Fin acc.length,
      p k.val 0 * p acc[i.val] 1 - p k.val 1 * p acc[i.val] 0 = 0 := by
    intro k hk
    obtain ⟨m, hm, hdet⟩ := hcov k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, hdet⟩
  choose f hf using fun k (hk : k ∈ S) => hcov' k hk
  have hinj : Set.InjOn (fun k : {x // x ∈ S} => f k.1 k.2) (S.attach : Set {x // x ∈ S}) := by
    intro a _ b _ hEq
    by_contra hne
    have hvalne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hm : acc[(f a.1 a.2).val] ∈ acc := List.getElem_mem _
    have h1 := hf a.1 a.2
    have h2 := hf b.1 b.2
    dsimp only at hEq
    rw [← hEq] at h2
    exact hS_li a.2 b.2 hvalne (det_zero_trans_fin2 (hacc_nz _ hm) h1 h2)
  have hle : S.card ≤ acc.length := by
    calc S.card = S.attach.card := (Finset.card_attach).symm
      _ = (S.attach.image fun k => f k.1 k.2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin acc.length)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = acc.length := Fintype.card_fin _
  omega

/-! ### Three-Phase BSS Machine for `of_homLagrange_3x3_select` -/

/-- Discrete state of the 3-phase selector-and-interpolator BSS machine:
- `Sum.inl (a, ops)`: Phase 1 executing `phase1Ops3 N`.
- `Sum.inr (Sum.inl (a, ((r, k), ((acc, chk), (sub, regLen)))))`: Phase 2 greedy `fzero` selector.
- `Sum.inr (Sum.inr (ops, outReg))`: Phase 3 executing queries + `lagrangeOuterOps`. -/
abbrev SelectState (α β : Type) : Type :=
  (α × List (SLPOp β)) ⊕
    ((α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ)))) ⊕ (List (SLPOp β) × ℕ))

/-- Binary encoding of the three-phase BSS selection state `SelectState α β`. -/
abbrev encSelectState {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    SelectState α β ↪ List Bool :=
  encSum (encPair encA (encList (encSLPOp encB)))
    (encSum
      (encPair encA (encPair (encPair encNat encNat)
        (encPair (encPair (encList encNat) encNat) (encPair encNat encNat))))
      (encPair (encList (encSLPOp encB)) encNat))

theorem length_encSelectState_inl {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (a : α) (ops : List (SLPOp β)) :
    (encSelectState encA encB (.inl (a, ops))).length =
      2 * (encA a).length + 1 + (encList (encSLPOp encB) ops).length + 1 := by
  simp only [encSelectState, length_encSum, Sum.elim_inl, length_encPair]

theorem length_encSelectState_inr_inl {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (x : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ)))) :
    (encSelectState encA encB (.inr (.inl x))).length =
      (encPair encA (encPair (encPair encNat encNat)
        (encPair (encPair (encList encNat) encNat) (encPair encNat encNat))) x).length + 1 + 1 := by
  simp only [encSelectState, length_encSum, Sum.elim_inr, Sum.elim_inl]

theorem length_encSelectState_inr_inr {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (ops : List (SLPOp β)) (outReg : ℕ) :
    (encSelectState encA encB (.inr (.inr (ops, outReg)))).length =
      2 * (encList (encSLPOp encB) ops).length + 1 + (encNat outReg).length + 1 + 1 := by
  simp only [encSelectState, length_encSum, Sum.elim_inr, length_encPair]

/-- Phase 3 straight-line program querying the `n a + 1` selected indices in `acc` and running
`lagrangeOuterOps` starting at register `regLen`. -/
@[expose] def phase3Prog {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r : ℕ) (acc : List ℕ) (regLen : ℕ) : List (SLPOp β) × ℕ :=
  let na := n a
  let N := (na + 2) ^ 3 + 1
  let qs := (List.range (na + 1)).map fun j => SLPOp.query (query (a, (r, acc.getD j 0)))
  let lag := lagrangeOuterOps (β := β)
    (fun j => uReg3 N r (acc.getD j 0)) (fun j => vReg3 N r (acc.getD j 0)) regLen na
  (qs ++ lag.1, lag.2)

theorem phase3Prog_fst {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r : ℕ) (acc : List ℕ) (regLen : ℕ) :
    (phase3Prog n query a r acc regLen).1 =
      ((List.range (n a + 1)).map fun j => SLPOp.query (query (a, (r, acc.getD j 0)))) ++
        (lagrangeOuterOps (β := β)
          (fun j => uReg3 ((n a + 2) ^ 3 + 1) r (acc.getD j 0))
          (fun j => vReg3 ((n a + 2) ^ 3 + 1) r (acc.getD j 0)) regLen (n a)).1 := rfl

theorem phase3Prog_snd {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r : ℕ) (acc : List ℕ) (regLen : ℕ) :
    (phase3Prog n query a r acc regLen).2 =
      (lagrangeOuterOps (β := β)
        (fun j => uReg3 ((n a + 2) ^ 3 + 1) r (acc.getD j 0))
        (fun j => vReg3 ((n a + 2) ^ 3 + 1) r (acc.getD j 0)) regLen (n a)).2 := rfl

/-- Transition function for the three-phase BSS machine performing greedy pairwise-independence
selection and Lagrange interpolation. -/
@[expose] def selectStepFn {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β) :
    SelectState α β → BSSAction (SelectState α β) β
  | .inl (a, []) =>
      let N := (n a + 2) ^ 3 + 1
      .noop (.inr (.inl (a, ((0, 0), (([], 0), (0, regBase3 N))))))
  | .inl (a, .fop op i j :: rest) => .fop op i j (.inl (a, rest))
  | .inl (a, .query q :: rest) => .query q (.inl (a, rest))
  | .inr (.inl (a, ((r, k), ((acc, chk), (sub, regLen))))) =>
      let na := n a
      let N := (na + 2) ^ 3 + 1
      if na + 1 ≤ acc.length then
        .noop (.inr (.inr (phase3Prog n query a r acc regLen)))
      else if N ≤ k then
        if r + 1 < 3 then
          .noop (.inr (.inl (a, ((r + 1, 0), (([], 0), (0, regLen))))))
        else .halt 0
      else if sub = 0 then
        .fzero (uReg3 N r k)
          (.inr (.inl (a, ((r, k), ((acc, 0), (1, regLen))))))
          (.inr (.inl (a, ((r, k), ((acc, 0), (2, regLen))))))
      else if sub = 1 then
        .fzero (vReg3 N r k)
          (.inr (.inl (a, ((r, k + 1), ((acc, 0), (0, regLen))))))
          (.inr (.inl (a, ((r, k), ((acc, 0), (2, regLen))))))
      else if sub = 2 then
        if chk < acc.length then
          .fop .mul (uReg3 N r k) (vReg3 N r (acc.getD chk 0))
            (.inr (.inl (a, ((r, k), ((acc, chk), (3, regLen + 1))))))
        else
          .noop (.inr (.inl (a, ((r, k + 1), ((acc ++ [k], 0), (0, regLen))))))
      else if sub = 3 then
        .fop .mul (vReg3 N r k) (uReg3 N r (acc.getD chk 0))
          (.inr (.inl (a, ((r, k), ((acc, chk), (4, regLen + 1))))))
      else if sub = 4 then
        .fop .sub (regLen - 2) (regLen - 1)
          (.inr (.inl (a, ((r, k), ((acc, chk), (5, regLen + 1))))))
      else
        .fzero (regLen - 1)
          (.inr (.inl (a, ((r, k + 1), ((acc, 0), (0, regLen))))))
          (.inr (.inl (a, ((r, k), ((acc, chk + 1), (2, regLen))))))
  | .inr (.inr ([], outReg)) => .halt outReg
  | .inr (.inr (.fop op i j :: rest, outReg)) => .fop op i j (.inr (.inr (rest, outReg)))
  | .inr (.inr (.query q :: rest, outReg)) => .query q (.inr (.inr (rest, outReg)))

theorem selectStepFn_inl_nil {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β) (a : α) :
    selectStepFn n query (.inl (a, [])) =
      .noop (.inr (.inl (a, ((0, 0), (([], 0), (0, regBase3 ((n a + 2) ^ 3 + 1))))))) := rfl

theorem selectStepFn_inl_fop {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β) (a : α)
    (op : FieldOp) (i j : ℕ) (rest : List (SLPOp β)) :
    selectStepFn n query (.inl (a, .fop op i j :: rest)) = .fop op i j (.inl (a, rest)) := rfl

theorem selectStepFn_inl_query {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β) (a : α)
    (q : β) (rest : List (SLPOp β)) :
    selectStepFn n query (.inl (a, .query q :: rest)) = .query q (.inl (a, rest)) := rfl

theorem selectStepFn_inr_inr_nil {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β) (outReg : ℕ) :
    selectStepFn n query (.inr (.inr ([], outReg))) = .halt outReg := rfl

theorem selectStepFn_inr_inr_fop {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (op : FieldOp) (i j : ℕ) (rest : List (SLPOp β)) (outReg : ℕ) :
    selectStepFn n query (.inr (.inr (.fop op i j :: rest, outReg))) =
      .fop op i j (.inr (.inr (rest, outReg))) := rfl

theorem selectStepFn_inr_inr_query {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (q : β) (rest : List (SLPOp β)) (outReg : ℕ) :
    selectStepFn n query (.inr (.inr (.query q :: rest, outReg))) =
      .query q (.inr (.inr (rest, outReg))) := rfl

theorem selectStepFn_phase2_done {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk sub regLen : ℕ) (h : n a + 1 ≤ acc.length) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (sub, regLen)))))) =
      .noop (.inr (.inr (phase3Prog n query a r acc regLen))) := by
  simp [selectStepFn, h]

theorem selectStepFn_phase2_next_r {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk sub regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : (n a + 2) ^ 3 + 1 ≤ k) (h3 : r + 1 < 3) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (sub, regLen)))))) =
      .noop (.inr (.inl (a, ((r + 1, 0), (([], 0), (0, regLen)))))) := by
  simp [selectStepFn, h1, h2, h3]

theorem selectStepFn_phase2_sub0 {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (0, regLen)))))) =
      .fzero (uReg3 ((n a + 2) ^ 3 + 1) r k)
        (.inr (.inl (a, ((r, k), ((acc, 0), (1, regLen))))))
        (.inr (.inl (a, ((r, k), ((acc, 0), (2, regLen)))))) := by
  simp [selectStepFn, h1, h2]

theorem selectStepFn_phase2_sub1 {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (1, regLen)))))) =
      .fzero (vReg3 ((n a + 2) ^ 3 + 1) r k)
        (.inr (.inl (a, ((r, k + 1), ((acc, 0), (0, regLen))))))
        (.inr (.inl (a, ((r, k), ((acc, 0), (2, regLen)))))) := by
  simp [selectStepFn, h1, h2]

theorem selectStepFn_phase2_sub2_lt {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) (h3 : chk < acc.length) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (2, regLen)))))) =
      .fop .mul (uReg3 ((n a + 2) ^ 3 + 1) r k) (vReg3 ((n a + 2) ^ 3 + 1) r (acc.getD chk 0))
        (.inr (.inl (a, ((r, k), ((acc, chk), (3, regLen + 1)))))) := by
  simp [selectStepFn, h1, h2, h3]

theorem selectStepFn_phase2_sub2_ge {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) (h3 : ¬ chk < acc.length) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (2, regLen)))))) =
      .noop (.inr (.inl (a, ((r, k + 1), ((acc ++ [k], 0), (0, regLen)))))) := by
  simp [selectStepFn, h1, h2, h3]

theorem selectStepFn_phase2_sub3 {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (3, regLen)))))) =
      .fop .mul (vReg3 ((n a + 2) ^ 3 + 1) r k) (uReg3 ((n a + 2) ^ 3 + 1) r (acc.getD chk 0))
        (.inr (.inl (a, ((r, k), ((acc, chk), (4, regLen + 1)))))) := by
  simp [selectStepFn, h1, h2]

theorem selectStepFn_phase2_sub4 {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (4, regLen)))))) =
      .fop .sub (regLen - 2) (regLen - 1)
        (.inr (.inl (a, ((r, k), ((acc, chk), (5, regLen + 1)))))) := by
  simp [selectStepFn, h1, h2]

theorem selectStepFn_phase2_sub5 {α β : Type} (n : α → ℕ) (query : α × (ℕ × ℕ) → β)
    (a : α) (r k : ℕ) (acc : List ℕ) (chk regLen : ℕ)
    (h1 : ¬ (n a + 1 ≤ acc.length)) (h2 : ¬ ((n a + 2) ^ 3 + 1 ≤ k)) :
    selectStepFn n query (.inr (.inl (a, ((r, k), ((acc, chk), (5, regLen)))))) =
      .fzero (regLen - 1)
        (.inr (.inl (a, ((r, k + 1), ((acc, 0), (0, regLen))))))
        (.inr (.inl (a, ((r, k), ((acc, chk + 1), (2, regLen)))))) := by
  simp [selectStepFn, h1, h2]

/-! ### Polynomial-Time Computability of `phase1Ops3`, `phase3Prog`, and `selectStepFn` -/

private theorem computableInPolyTime_wReg3 {γ : Type} {encG : γ ↪ List Bool}
    {k : γ → ℕ} (hk : ComputableInPolyTime k encG encNat) (c : ℕ) :
    ComputableInPolyTime (fun x => wReg3 (k x) c) encG encNat := by
  unfold wReg3
  have hz := ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.const (encIn := encG) (encOut := encNat) (13 + c)
  have h2 := ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.const 34).prod
          (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const 15).prod
              (ComputableInPolyTime.binary_sub.comp
                (hk.prod (ComputableInPolyTime.const 1))))))).prod
        (ComputableInPolyTime.const (5 * c)))).prod
      (ComputableInPolyTime.const 4))
  convert ComputableInPolyTime.ite' hz h1 h2 using 1
  funext x; by_cases h : k x = 0 <;> simp [h]

private theorem computableInPolyTime_pBase3 {γ : Type} {encG : γ ↪ List Bool}
    {N : γ → ℕ} (hN : ComputableInPolyTime N encG encNat) :
    ComputableInPolyTime (fun x => pBase3 (N x)) encG encNat :=
  ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.const 34).prod
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 15).prod
          (ComputableInPolyTime.binary_sub.comp (hN.prod (ComputableInPolyTime.const 1))))))

private theorem computableInPolyTime_uReg3 {γ : Type} {encG : γ ↪ List Bool}
    {N r k : γ → ℕ}
    (hN : ComputableInPolyTime N encG encNat)
    (hr : ComputableInPolyTime r encG encNat)
    (hk : ComputableInPolyTime k encG encNat) :
    ComputableInPolyTime (fun x => uReg3 (N x) (r x) (k x)) encG encNat :=
  ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_pBase3 hN).prod
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.binary_mul.comp (hr.prod hN)).prod hk)).prod
            (ComputableInPolyTime.const 10))))).prod
      (ComputableInPolyTime.const 4))

private theorem computableInPolyTime_vReg3 {γ : Type} {encG : γ ↪ List Bool}
    {N r k : γ → ℕ}
    (hN : ComputableInPolyTime N encG encNat)
    (hr : ComputableInPolyTime r encG encNat)
    (hk : ComputableInPolyTime k encG encNat) :
    ComputableInPolyTime (fun x => vReg3 (N x) (r x) (k x)) encG encNat :=
  ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_pBase3 hN).prod
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.binary_mul.comp (hr.prod hN)).prod hk)).prod
            (ComputableInPolyTime.const 10))))).prod
      (ComputableInPolyTime.const 9))

private theorem computableInPolyTime_dot3Ops {γ β : Type} {encG : γ ↪ List Bool}
    {encB : β ↪ List Bool}
    {c0 c1 c2 w0 w1 w2 base : γ → ℕ}
    (hc0 : ComputableInPolyTime c0 encG encNat)
    (hc1 : ComputableInPolyTime c1 encG encNat)
    (hc2 : ComputableInPolyTime c2 encG encNat)
    (hw0 : ComputableInPolyTime w0 encG encNat)
    (hw1 : ComputableInPolyTime w1 encG encNat)
    (hw2 : ComputableInPolyTime w2 encG encNat)
    (hb : ComputableInPolyTime base encG encNat) :
    ComputableInPolyTime
      (fun x => dot3Ops (β := β) (c0 x) (c1 x) (c2 x) (w0 x) (w1 x) (w2 x) (base x))
      encG (encList (encSLPOp encB)) := by
  have hb1 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 1))
  have hb2 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 2))
  have hb3 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 3))
  have o0 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul) hc0 hw0
  have o1 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul) hc1 hw1
  have o2 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add) hb hb1
  have o3 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul) hc2 hw2
  have o4 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add) hb2 hb3
  exact ComputableInPolyTime.cons' o0 (ComputableInPolyTime.cons' o1
    (ComputableInPolyTime.cons' o2 (ComputableInPolyTime.cons' o3
      (ComputableInPolyTime.cons' o4 (ComputableInPolyTime.const [])))))

theorem computableInPolyTime_phase1Ops3 {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => phase1Ops3 (β := β) ((n a + 2) ^ 3 + 1))
      encA (encList (encSLPOp encB)) := by
  have hNp2U : ComputableInPolyTime (fun a => n a + 2) encA encUnary :=
    ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.unary_succ.comp hn)
  have hCubeU : ComputableInPolyTime (fun a => (n a + 2) ^ 3) encA encUnary :=
    (ComputableInPolyTime.unary_pow 3).comp hNp2U
  have hNU : ComputableInPolyTime (fun a => (n a + 2) ^ 3 + 1) encA encUnary :=
    ComputableInPolyTime.unary_succ.comp hCubeU
  have hNB : ComputableInPolyTime (fun a => (n a + 2) ^ 3 + 1) encA encNat :=
    ComputableInPolyTime.unary_to_binary.comp hNU
  have hrCube := ComputableInPolyTime.unary_range' hCubeU
  have hrN := ComputableInPolyTime.unary_range' hNU
  have hwB : ComputableInPolyTime (fun a => wBlock3 (β := β) ((n a + 2) ^ 3 + 1))
      encA (encList (encSLPOp encB)) := by
    have hmain : ComputableInPolyTime
        (fun a => (List.range ((n a + 2) ^ 3)).flatMap fun step =>
          let w0 := wReg3 step 0; let w1 := wReg3 step 1; let w2 := wReg3 step 2
          let b := 34 + 15 * step
          dot3Ops (β := β) 4 5 6 w0 w1 w2 b ++
            dot3Ops 7 8 9 w0 w1 w2 (b + 5) ++
            dot3Ops 10 11 12 w0 w1 w2 (b + 10))
        encA (encList (encSLPOp encB)) := by
      refine ComputableInPolyTime.flatMapWithInput hrCube ?_
      have hst : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encA encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hw0 := computableInPolyTime_wReg3 hst 0
      have hw1 := computableInPolyTime_wReg3 hst 1
      have hw2 := computableInPolyTime_wReg3 hst 2
      have hb := ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.const 34).prod
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 15).prod hst)))
      have hb5 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 5))
      have hb10 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 10))
      have d0 := computableInPolyTime_dot3Ops (encB := encB)
        (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 5)
        (ComputableInPolyTime.const 6) hw0 hw1 hw2 hb
      have d1 := computableInPolyTime_dot3Ops (encB := encB)
        (ComputableInPolyTime.const 7) (ComputableInPolyTime.const 8)
        (ComputableInPolyTime.const 9) hw0 hw1 hw2 hb5
      have d2 := computableInPolyTime_dot3Ops (encB := encB)
        (ComputableInPolyTime.const 10) (ComputableInPolyTime.const 11)
        (ComputableInPolyTime.const 12) hw0 hw1 hw2 hb10
      exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' d0 d1) d2
    simpa [wBlock3] using hmain
  have hpFor : ∀ r : ℕ, ComputableInPolyTime (fun a => pBlock3For (β := β) ((n a + 2) ^ 3 + 1) r)
      encA (encList (encSLPOp encB)) := fun r => by
    unfold pBlock3For
    dsimp only
    refine ComputableInPolyTime.flatMapWithInput hrN ?_
    have hfA : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair encA encUnary) encA :=
      ComputableInPolyTime.fst _ _
    have hkB : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encA encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hNB' := hNB.comp hfA
    have hw0 := computableInPolyTime_wReg3 hkB 0
    have hw1 := computableInPolyTime_wReg3 hkB 1
    have hw2 := computableInPolyTime_wReg3 hkB 2
    have hb := ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_pBase3 hNB').prod
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.binary_mul.comp
              ((ComputableInPolyTime.const r).prod hNB')).prod hkB)).prod
            (ComputableInPolyTime.const 10))))
    have hb5 := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 5))
    let f := 16 + 6 * r
    have d0 := computableInPolyTime_dot3Ops (encB := encB)
      (ComputableInPolyTime.const f) (ComputableInPolyTime.const (f + 1))
      (ComputableInPolyTime.const (f + 2)) hw0 hw1 hw2 hb
    have d1 := computableInPolyTime_dot3Ops (encB := encB)
      (ComputableInPolyTime.const (f + 3)) (ComputableInPolyTime.const (f + 4))
      (ComputableInPolyTime.const (f + 5)) hw0 hw1 hw2 hb5
    exact ComputableInPolyTime.listAppend' d0 d1
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hwB (hpFor 0)) (hpFor 1))
    (hpFor 2)

theorem computableInPolyTime_phase3Prog {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n : α → ℕ} {query : α × (ℕ × ℕ) → β}
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB) :
    let encIn := encPair encA (encPair encNat (encPair (encList encNat) encNat))
    ComputableInPolyTime
      (fun p : α × (ℕ × (List ℕ × ℕ)) => phase3Prog n query p.1 p.2.1 p.2.2.1 p.2.2.2)
      encIn (encPair (encList (encSLPOp encB)) encNat) := by
  intro encIn
  have hA : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => p.1) encIn encA := by fun_prop
  have hR : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => p.2.1) encIn encNat := by
    fun_prop
  have hAcc : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => p.2.2.1) encIn
      (encList encNat) := by fun_prop
  have hRL : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => p.2.2.2) encIn encNat := by
    fun_prop
  have hnU : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => n p.1) encIn encUnary :=
    hn.comp hA
  have hnp1U : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => n p.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_succ.comp hnU
  have hnp1B : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => n p.1 + 1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnp1U
  have hNB : ComputableInPolyTime (fun p : α × (ℕ × (List ℕ × ℕ)) => (n p.1 + 2) ^ 3 + 1)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp
        ((ComputableInPolyTime.unary_pow 3).comp
          (ComputableInPolyTime.unary_succ.comp hnp1U)))
  have hrangeNp1 := ComputableInPolyTime.unary_range' hnp1U
  -- Queries
  have hqs : ComputableInPolyTime
      (fun p : α × (ℕ × (List ℕ × ℕ)) =>
        (List.range (n p.1 + 1)).map fun j => SLPOp.query (query (p.1, (p.2.1, p.2.2.1.getD j 0))))
      encIn (encList (encSLPOp encB)) := by
    refine ComputableInPolyTime.mapWithInput hrangeNp1 ?_
    let encQ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ => q.1) encQ encIn :=
      ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hK := ComputableInPolyTime.listGetDWithInput (hAcc.comp hP) hJ 0
    exact computableInPolyTime_slpQuery (hquery.comp ((hA.comp hP).prod ((hR.comp hP).prod hK)))
  -- Lagrange outer ops
  have hsBase := ComputableInPolyTime.binary_add.comp (hRL.prod hnp1B)
  have hstride := ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod hnp1B)).prod
      (ComputableInPolyTime.const 2))
  have hlag1 : ComputableInPolyTime
      (fun p : α × (ℕ × (List ℕ × ℕ)) =>
        (lagrangeOuterOps (β := β)
          (fun j => uReg3 ((n p.1 + 2) ^ 3 + 1) p.2.1 (p.2.2.1.getD j 0))
          (fun j => vReg3 ((n p.1 + 2) ^ 3 + 1) p.2.1 (p.2.2.1.getD j 0))
          p.2.2.2 (n p.1)).1)
      encIn (encList (encSLPOp encB)) := by
    simp_rw [lagrangeOuterOps_fst]
    refine ComputableInPolyTime.flatMapWithInput hrangeNp1 ?_
    let encK := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ => q.1) encK encIn :=
      ComputableInPolyTime.fst _ _
    have hkU : ComputableInPolyTime (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ => q.2) encK encUnary :=
      ComputableInPolyTime.snd _ _
    have hkB := ComputableInPolyTime.unary_to_binary.comp hkU
    have hob := ComputableInPolyTime.binary_add.comp
      ((hsBase.comp hP).prod (ComputableInPolyTime.binary_mul.comp (hkB.prod (hstride.comp hP))))
    have haccIn : ComputableInPolyTime
        (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ =>
          if q.2 = 0 then 0 else
            (q.1.2.2.2 + (n q.1.1 + 1) + q.2 * (8 * (n q.1.1 + 1) + 2)) - 1)
        encK encNat := by
      have hz := ComputableInPolyTime.decide_eq' hkB (ComputableInPolyTime.const 0)
      have h1 := ComputableInPolyTime.const (encIn := encK) (encOut := encNat) (0 : ℕ)
      have h2 := ComputableInPolyTime.binary_sub.comp (hob.prod (ComputableInPolyTime.const 1))
      convert ComputableInPolyTime.ite' hz h1 h2 using 1
      funext q; by_cases h : q.2 = 0 <;> simp [h]
    have h8np1 := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 8).prod (hnp1B.comp hP))
    have hprodOut := ComputableInPolyTime.binary_sub.comp
      ((ComputableInPolyTime.binary_add.comp (hob.prod h8np1)).prod (ComputableInPolyTime.const 1))
    have hinner : ComputableInPolyTime
        (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ =>
          let ob := q.1.2.2.2 + (n q.1.1 + 1) + q.2 * (8 * (n q.1.1 + 1) + 2)
          (List.range (n q.1.1 + 1)).flatMap fun l =>
            lagrangeInnerOps (β := β)
              (fun j => uReg3 ((n q.1.1 + 2) ^ 3 + 1) q.1.2.1 (q.1.2.2.1.getD j 0))
              (fun j => vReg3 ((n q.1.1 + 2) ^ 3 + 1) q.1.2.1 (q.1.2.2.1.getD j 0))
              q.2 l (if l = 0 then 1 else ob + 8 * l - 1) (ob + 8 * l))
        encK (encList (encSLPOp encB)) := by
      refine ComputableInPolyTime.flatMapWithInput (hrangeNp1.comp hP) ?_
      let encL := encPair encK encUnary
      have hQ : ComputableInPolyTime (fun z : ((α × (ℕ × (List ℕ × ℕ))) × ℕ) × ℕ => z.1)
          encL encK := ComputableInPolyTime.fst _ _
      have hlU : ComputableInPolyTime (fun z : ((α × (ℕ × (List ℕ × ℕ))) × ℕ) × ℕ => z.2)
          encL encUnary := ComputableInPolyTime.snd _ _
      have hlB := ComputableInPolyTime.unary_to_binary.comp hlU
      have hkU' := hkU.comp hQ
      have hkB' := hkB.comp hQ
      have hP' := hP.comp hQ
      have hob' := hob.comp hQ
      have hbase := ComputableInPolyTime.binary_add.comp
        (hob'.prod (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod hlB)))
      have hprodIn : ComputableInPolyTime
          (fun z : ((α × (ℕ × (List ℕ × ℕ))) × ℕ) × ℕ =>
            let ob := z.1.1.2.2.2 + (n z.1.1.1 + 1) + z.1.2 * (8 * (n z.1.1.1 + 1) + 2)
            if z.2 = 0 then 1 else ob + 8 * z.2 - 1)
          encL encNat := by
        have hz := ComputableInPolyTime.decide_eq' hlB (ComputableInPolyTime.const 0)
        have h1 := ComputableInPolyTime.const (encIn := encL) (encOut := encNat) (1 : ℕ)
        have h2 := ComputableInPolyTime.binary_sub.comp (hbase.prod (ComputableInPolyTime.const 1))
        convert ComputableInPolyTime.ite' hz h1 h2 using 1
        funext z; by_cases h : z.2 = 0 <;> simp [h]
      have hAccK := ComputableInPolyTime.listGetDWithInput (hAcc.comp hP') hkU' 0
      have hAccL := ComputableInPolyTime.listGetDWithInput (hAcc.comp hP') hlU 0
      have huk := computableInPolyTime_uReg3 (hNB.comp hP') (hR.comp hP') hAccK
      have hvk := computableInPolyTime_vReg3 (hNB.comp hP') (hR.comp hP') hAccK
      have hul := computableInPolyTime_uReg3 (hNB.comp hP') (hR.comp hP') hAccL
      have hvl := computableInPolyTime_vReg3 (hNB.comp hP') (hR.comp hP') hAccL
      have hcond := ComputableInPolyTime.decide_eq' hlB hkB'
      have hEqBranch : ComputableInPolyTime
          (fun z : ((α × (ℕ × (List ℕ × ℕ))) × ℕ) × ℕ =>
            let ob := z.1.1.2.2.2 + (n z.1.1.1 + 1) + z.1.2 * (8 * (n z.1.1.1 + 1) + 2)
            let pr := if z.2 = 0 then 1 else ob + 8 * z.2 - 1
            [SLPOp.fop (β := β) .mul pr 1, .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1,
             .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1])
          encL (encList (encSLPOp encB)) := by
        have op := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          hprodIn (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
          (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
            (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
              (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
                (ComputableInPolyTime.const []))))))))
      have hb1 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 1))
      have hb2 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 2))
      have hb3 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 3))
      have hb4 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 4))
      have hb5 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 5))
      have hb6 := ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 6))
      have hNeBranch : ComputableInPolyTime
          (fun z : ((α × (ℕ × (List ℕ × ℕ))) × ℕ) × ℕ =>
            let ob := z.1.1.2.2.2 + (n z.1.1.1 + 1) + z.1.2 * (8 * (n z.1.1.1 + 1) + 2)
            let b := ob + 8 * z.2
            let pr := if z.2 = 0 then 1 else b - 1
            let N := (n z.1.1.1 + 2) ^ 3 + 1
            let r := z.1.1.2.1
            let uk := uReg3 N r (z.1.1.2.2.1.getD z.1.2 0)
            let vk := vReg3 N r (z.1.1.2.2.1.getD z.1.2 0)
            let ul := uReg3 N r (z.1.1.2.2.1.getD z.2 0)
            let vl := vReg3 N r (z.1.1.2.2.1.getD z.2 0)
            [SLPOp.fop (β := β) .mul 2 vl, .fop .mul 3 ul, .fop .sub b (b + 1),
             .fop .mul uk vl, .fop .mul vk ul, .fop .sub (b + 3) (b + 4),
             .fop .div (b + 2) (b + 5), .fop .mul pr (b + 6)])
          encL (encList (encSLPOp encB)) := by
        have o0 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          (ComputableInPolyTime.const 2) hvl
        have o1 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          (ComputableInPolyTime.const 3) hul
        have o2 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .sub)
          hbase hb1
        have o3 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          huk hvl
        have o4 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          hvk hul
        have o5 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .sub)
          hb3 hb4
        have o6 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .div)
          hb2 hb5
        have o7 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          hprodIn hb6
        exact ComputableInPolyTime.cons' o0 (ComputableInPolyTime.cons' o1
          (ComputableInPolyTime.cons' o2 (ComputableInPolyTime.cons' o3
            (ComputableInPolyTime.cons' o4 (ComputableInPolyTime.cons' o5
              (ComputableInPolyTime.cons' o6 (ComputableInPolyTime.cons' o7
                (ComputableInPolyTime.const []))))))))
      convert ComputableInPolyTime.ite' hcond hEqBranch hNeBranch using 1
      funext z
      by_cases h : z.2 = z.1.2
      · rw [lagrangeInnerOps_eq_of_eq _ _ h]; simp [h]
      · rw [lagrangeInnerOps_eq_of_ne _ _ h]; simp [h]
    have htail : ComputableInPolyTime
        (fun q : (α × (ℕ × (List ℕ × ℕ))) × ℕ =>
          let ob := q.1.2.2.2 + (n q.1.1 + 1) + q.2 * (8 * (n q.1.1 + 1) + 2)
          let accIn := if q.2 = 0 then 0 else ob - 1
          let prodOut := ob + 8 * (n q.1.1 + 1) - 1
          [SLPOp.fop (β := β) .mul (q.1.2.2.2 + q.2) prodOut,
           .fop .add accIn (ob + 8 * (n q.1.1 + 1))])
        encK (encList (encSLPOp encB)) := by
      have hqk := ComputableInPolyTime.binary_add.comp ((hRL.comp hP).prod hkB)
      have hmul := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
        hqk hprodOut
      have hob8 := ComputableInPolyTime.binary_add.comp (hob.prod h8np1)
      have hadd := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add)
        haccIn hob8
      exact ComputableInPolyTime.cons' hmul
        (ComputableInPolyTime.cons' hadd (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.listAppend' hinner htail
  have hlag2 : ComputableInPolyTime
      (fun p : α × (ℕ × (List ℕ × ℕ)) =>
        (lagrangeOuterOps (β := β)
          (fun j => uReg3 ((n p.1 + 2) ^ 3 + 1) p.2.1 (p.2.2.1.getD j 0))
          (fun j => vReg3 ((n p.1 + 2) ^ 3 + 1) p.2.1 (p.2.2.1.getD j 0))
          p.2.2.2 (n p.1)).2)
      encIn encNat := by
    simp_rw [lagrangeOuterOps_snd]
    exact ComputableInPolyTime.binary_sub.comp
      ((ComputableInPolyTime.binary_add.comp
        (hsBase.prod (ComputableInPolyTime.binary_mul.comp (hnp1B.prod hstride)))).prod
        (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.listAppend' hqs hlag1).prod hlag2

theorem computableInPolyTime_selectStepFn {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {n : α → ℕ} {query : α × (ℕ × ℕ) → β}
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA (encPair encNat encNat)) encB) :
    ComputableInPolyTime (selectStepFn n query)
      (encSelectState encA encB) (encBSSAction (encSelectState encA encB) encB) := by
  let encS := encSelectState encA encB
  let enc1 := encPair encA (encList (encSLPOp encB))
  let enc2 := encPair encA (encPair (encPair encNat encNat)
    (encPair (encPair (encList encNat) encNat) (encPair encNat encNat)))
  let enc3 := encPair (encList (encSLPOp encB)) encNat
  let encAct := encBSSAction encS encB
  -- Helper: dispatch a single SLPOp with a captured next-state
  have hElimOp : ComputableInPolyTime
      (fun p : SelectState α β × SLPOp β =>
        match p.2 with
        | .fop op i j => BSSAction.fop op i j p.1
        | .query q => BSSAction.query q p.1)
      (encPair encS (encSLPOp encB)) encAct := by
    let encF := encPair encS (encPair encFieldOp (encPair encNat encNat))
    have hFop : ComputableInPolyTime
        (fun p : SelectState α β × (FieldOp × (ℕ × ℕ)) =>
          BSSAction.fop p.2.1 p.2.2.1 p.2.2.2 p.1) encF encAct := by
      have h1 : ComputableInPolyTime (fun p : SelectState α β × (FieldOp × (ℕ × ℕ)) => p.2.1)
          encF encFieldOp := by fun_prop
      have h2 : ComputableInPolyTime (fun p : SelectState α β × (FieldOp × (ℕ × ℕ)) => p.2.2.1)
          encF encNat := by fun_prop
      have h3 : ComputableInPolyTime (fun p : SelectState α β × (FieldOp × (ℕ × ℕ)) => p.2.2.2)
          encF encNat := by fun_prop
      have h4 : ComputableInPolyTime (fun p : SelectState α β × (FieldOp × (ℕ × ℕ)) => p.1)
          encF encS := by fun_prop
      exact computableInPolyTime_bssAction_fop h1 h2 h3 h4
    have hQ : ComputableInPolyTime
        (fun p : SelectState α β × β => BSSAction.query p.2 p.1) (encPair encS encB) encAct :=
      computableInPolyTime_bssAction_query (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)
    have hSum := ComputableInPolyTime.sumElimSnd
      (left := fun (s : SelectState α β) (x : FieldOp × (ℕ × ℕ)) =>
        BSSAction.fop x.1 x.2.1 x.2.2 s)
      (right := fun (s : SelectState α β) (q : β) => BSSAction.query q s) hFop hQ
    have hConv : ComputableInPolyTime
        (fun p : SelectState α β × SLPOp β => (p.1, slpOpEquiv β p.2))
        (encPair encS (encSLPOp encB))
        (encPair encS (encSum (encPair encFieldOp (encPair encNat encNat)) encB)) :=
      (ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.of_eq (fun _ => rfl)).comp (ComputableInPolyTime.snd _ _))
    convert hSum.comp hConv using 1
    funext ⟨s, op⟩; cases op <;> rfl
  -- Branch 1: Phase 1
  have hB1 : ComputableInPolyTime
      (fun p : α × List (SLPOp β) => selectStepFn n query (.inl p)) enc1 encAct := by
    have hA : ComputableInPolyTime (fun p : α × List (SLPOp β) => p.1) enc1 encA :=
      ComputableInPolyTime.fst _ _
    have hOps : ComputableInPolyTime (fun p : α × List (SLPOp β) => p.2) enc1
        (encList (encSLPOp encB)) := ComputableInPolyTime.snd _ _
    have hEmpty := (ComputableInPolyTime.listIsEmpty' (encSLPOp encB)).comp hOps
    have hNB : ComputableInPolyTime (fun p : α × List (SLPOp β) => (n p.1 + 2) ^ 3 + 1)
        enc1 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_succ.comp
          ((ComputableInPolyTime.unary_pow 3).comp
            (ComputableInPolyTime.unary_succ.comp
              (ComputableInPolyTime.unary_succ.comp (hn.comp hA)))))
    have hRegBase : ComputableInPolyTime
        (fun p : α × List (SLPOp β) => regBase3 ((n p.1 + 2) ^ 3 + 1)) enc1 encNat :=
      ComputableInPolyTime.binary_add.comp
        ((computableInPolyTime_pBase3 hNB).prod
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 30).prod hNB)))
    have hNilSt : ComputableInPolyTime
        (fun p : α × List (SLPOp β) =>
          (Sum.inr (Sum.inl (p.1, ((0, 0), (([], 0), (0, regBase3 ((n p.1 + 2) ^ 3 + 1)))))) :
            SelectState α β)) enc1 encS :=
      (ComputableInPolyTime.sumInr enc1 _).comp
        ((ComputableInPolyTime.sumInl enc2 enc3).comp
          (hA.prod ((ComputableInPolyTime.const (0, 0)).prod
            ((ComputableInPolyTime.const ([], 0)).prod
              ((ComputableInPolyTime.const 0).prod hRegBase)))))
    have hNil := computableInPolyTime_bssAction_noop (encB := encB) hNilSt
    have hHd := ComputableInPolyTime.listHeadDWithInput hOps
      (ComputableInPolyTime.const (SLPOp.fop .add 0 0))
    have hTl := (ComputableInPolyTime.listTail (encSLPOp encB)).comp hOps
    have hNext := (ComputableInPolyTime.sumInl enc1 (encSum enc2 enc3)).comp (hA.prod hTl)
    have hCons := hElimOp.comp (hNext.prod hHd)
    convert ComputableInPolyTime.ite' hEmpty hNil hCons using 1
    funext ⟨a, ops⟩; cases ops with
    | nil => rfl
    | cons hd tl => cases hd <;> rfl
  -- Branch 2: Phase 2
  have hB2 : ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) =>
        selectStepFn n query (.inr (.inl p))) enc2 encAct := by
    have hA : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.1) enc2 encA := by fun_prop
    have hR : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.1.1) enc2 encNat := by fun_prop
    have hK : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.1.2) enc2 encNat := by fun_prop
    have hAcc : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.2.1.1) enc2 (encList encNat) := by
      fun_prop
    have hChk : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.2.1.2) enc2 encNat := by fun_prop
    have hSub : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.2.2.1) enc2 encNat := by fun_prop
    have hRL : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => p.2.2.2.2) enc2 encNat := by fun_prop
    have mk2 : ∀ {r' k' chk' sub' rl' : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) → ℕ}
        {acc' : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) → List ℕ},
        ComputableInPolyTime r' enc2 encNat → ComputableInPolyTime k' enc2 encNat →
        ComputableInPolyTime acc' enc2 (encList encNat) → ComputableInPolyTime chk' enc2 encNat →
        ComputableInPolyTime sub' enc2 encNat → ComputableInPolyTime rl' enc2 encNat →
        ComputableInPolyTime
          (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) =>
            (Sum.inr (Sum.inl (p.1, ((r' p, k' p), ((acc' p, chk' p), (sub' p, rl' p))))) :
              SelectState α β)) enc2 encS :=
      fun hr' hk' hacc' hchk' hsub' hrl' =>
        (ComputableInPolyTime.sumInr enc1 _).comp
          ((ComputableInPolyTime.sumInl enc2 enc3).comp
            (hA.prod ((hr'.prod hk').prod ((hacc'.prod hchk').prod (hsub'.prod hrl')))))
    have hnU : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => n p.1) enc2 encUnary := hn.comp hA
    have hnp1U := ComputableInPolyTime.unary_succ.comp hnU
    have hnp1B := ComputableInPolyTime.unary_to_binary.comp hnp1U
    have hNB : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) => (n p.1 + 2) ^ 3 + 1) enc2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_succ.comp
          ((ComputableInPolyTime.unary_pow 3).comp (ComputableInPolyTime.unary_succ.comp hnp1U)))
    have hAccLen := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encNat).comp hAcc)
    have hAccM : ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × ((List ℕ × ℕ) × (ℕ × ℕ))) =>
          p.2.2.1.1.getD p.2.2.1.2 0) enc2 encNat :=
      ComputableInPolyTime.listGetD_binary 0 hAcc hChk
    have hUk := computableInPolyTime_uReg3 hNB hR hK
    have hVk := computableInPolyTime_vReg3 hNB hR hK
    have hUm := computableInPolyTime_uReg3 hNB hR hAccM
    have hVm := computableInPolyTime_vReg3 hNB hR hAccM
    have hR1 := ComputableInPolyTime.binary_add.comp (hR.prod (ComputableInPolyTime.const 1))
    have hK1 := ComputableInPolyTime.binary_add.comp (hK.prod (ComputableInPolyTime.const 1))
    have hChk1 := ComputableInPolyTime.binary_add.comp (hChk.prod (ComputableInPolyTime.const 1))
    have hRL1 := ComputableInPolyTime.binary_add.comp (hRL.prod (ComputableInPolyTime.const 1))
    have hRLm1 := ComputableInPolyTime.binary_sub.comp (hRL.prod (ComputableInPolyTime.const 1))
    have hRLm2 := ComputableInPolyTime.binary_sub.comp (hRL.prod (ComputableInPolyTime.const 2))
    have hAccApp := ComputableInPolyTime.listAppend' hAcc
      (ComputableInPolyTime.cons' hK (ComputableInPolyTime.const ([] : List ℕ)))
    -- Sub-branches from innermost out
    have hSub5 := computableInPolyTime_bssAction_fzero (encB := encB) hRLm1
      (mk2 hR hK1 hAcc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) hRL)
      (mk2 hR hK hAcc hChk1 (ComputableInPolyTime.const 2) hRL)
    have hSub4 := computableInPolyTime_bssAction_fop (encB := encB)
      (ComputableInPolyTime.const .sub) hRLm2 hRLm1
      (mk2 hR hK hAcc hChk (ComputableInPolyTime.const 5) hRL1)
    have hSub3 := computableInPolyTime_bssAction_fop (encB := encB)
      (ComputableInPolyTime.const .mul) hVk hUm
      (mk2 hR hK hAcc hChk (ComputableInPolyTime.const 4) hRL1)
    have hSub2 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_lt.comp (hChk.prod hAccLen))
      (computableInPolyTime_bssAction_fop (encB := encB)
        (ComputableInPolyTime.const .mul) hUk hVm
        (mk2 hR hK hAcc hChk (ComputableInPolyTime.const 3) hRL1))
      (computableInPolyTime_bssAction_noop (encB := encB)
        (mk2 hR hK1 hAccApp (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) hRL))
    have hSub1 := computableInPolyTime_bssAction_fzero (encB := encB) hVk
      (mk2 hR hK1 hAcc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) hRL)
      (mk2 hR hK hAcc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2) hRL)
    have hSub0 := computableInPolyTime_bssAction_fzero (encB := encB) hUk
      (mk2 hR hK hAcc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1) hRL)
      (mk2 hR hK hAcc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2) hRL)
    have hSubChain :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' hSub (ComputableInPolyTime.const 0)) hSub0
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hSub (ComputableInPolyTime.const 1)) hSub1
          (ComputableInPolyTime.ite'
            (ComputableInPolyTime.decide_eq' hSub (ComputableInPolyTime.const 2)) hSub2
            (ComputableInPolyTime.ite'
              (ComputableInPolyTime.decide_eq' hSub (ComputableInPolyTime.const 3)) hSub3
              (ComputableInPolyTime.ite'
                (ComputableInPolyTime.decide_eq' hSub (ComputableInPolyTime.const 4))
                hSub4 hSub5))))
    have hNextR := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_lt.comp (hR1.prod (ComputableInPolyTime.const 3)))
      (computableInPolyTime_bssAction_noop (encB := encB)
        (mk2 hR1 (ComputableInPolyTime.const 0) (ComputableInPolyTime.const [])
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) hRL))
      (computableInPolyTime_bssAction_halt (encS := encS) (encB := encB)
        (ComputableInPolyTime.const 0))
    have hAfterAcc := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le.comp (hNB.prod hK)) hNextR hSubChain
    have hP3 := (computableInPolyTime_phase3Prog hn hquery).comp
      (hA.prod (hR.prod (hAcc.prod hRL)))
    have hDoneAcc := computableInPolyTime_bssAction_noop (encB := encB)
      ((ComputableInPolyTime.sumInr enc1 _).comp
        ((ComputableInPolyTime.sumInr enc2 enc3).comp hP3))
    have hFull := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le.comp (hnp1B.prod hAccLen)) hDoneAcc hAfterAcc
    convert hFull using 1
    funext ⟨a, ⟨⟨r, k⟩, ⟨⟨acc, chk⟩, ⟨sub, rl⟩⟩⟩⟩
    dsimp only [selectStepFn]
    simp only [Function.comp_apply, decide_eq_true_eq]
  -- Branch 3: Phase 3
  have hB3 : ComputableInPolyTime
      (fun p : List (SLPOp β) × ℕ => selectStepFn n query (.inr (.inr p))) enc3 encAct := by
    have hOps : ComputableInPolyTime (fun p : List (SLPOp β) × ℕ => p.1) enc3
        (encList (encSLPOp encB)) := ComputableInPolyTime.fst _ _
    have hOut : ComputableInPolyTime (fun p : List (SLPOp β) × ℕ => p.2) enc3 encNat :=
      ComputableInPolyTime.snd _ _
    have hEmpty := (ComputableInPolyTime.listIsEmpty' (encSLPOp encB)).comp hOps
    have hHalt := computableInPolyTime_bssAction_halt (encS := encS) (encB := encB) hOut
    have hHd := ComputableInPolyTime.listHeadDWithInput hOps
      (ComputableInPolyTime.const (SLPOp.fop .add 0 0))
    have hTl := (ComputableInPolyTime.listTail (encSLPOp encB)).comp hOps
    have hNext := (ComputableInPolyTime.sumInr enc1 _).comp
      ((ComputableInPolyTime.sumInr enc2 enc3).comp (hTl.prod hOut))
    have hCons := hElimOp.comp (hNext.prod hHd)
    convert ComputableInPolyTime.ite' hEmpty hHalt hCons using 1
    funext ⟨ops, out⟩; cases ops with
    | nil => rfl
    | cons hd tl => cases hd <;> rfl
  -- Combine all 3 branches via sumElim
  have hR23 := ComputableInPolyTime.sumElim hB2 hB3
  have hAll := ComputableInPolyTime.sumElim hB1 hR23
  convert hAll using 1
  funext st
  rcases st with p | (p | p) <;> rfl

/-! ### Encoding Length Helper -/

theorem length_encNat_le_add_two (m : ℕ) : (encNat m).length ≤ m + 2 := by
  have h : m.bits.length ≤ m := by
    induction m using Nat.binaryRec with
    | zero => simp
    | bit b m ih =>
        by_cases h0 : m = 0
        · subst h0; cases b <;> simp
        · rw [Nat.bits_append_bit _ _ (fun h => (h0 h).elim)]
          simp only [List.length_cons]
          have : m ≥ 1 := Nat.pos_of_ne_zero h0
          cases b <;> simp [Nat.bit] <;> omega
  change m.bits.length ≤ m + 2
  omega

end Papers.arxiv_1001_0464
