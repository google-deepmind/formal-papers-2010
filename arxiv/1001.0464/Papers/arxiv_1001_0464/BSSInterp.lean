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

public import Papers.arxiv_1001_0464.BSSAlgo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Straight-Line Homogeneous Lagrange Interpolation for `2 × 2` Recurrences

Implements `BSSOracleReducible.of_homLagrange_2x2` (used by `Lemma unaryConstruction` and
`Lemma abEqual`) and exports the reusable Lagrange SLP evaluator `evalSLPRegs_lagrangeOuterOps`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Straight-Line Homogeneous Lagrange Interpolation for a `2 × 2` Recurrence -/

/-- Register layout for `homLagrange2x2Prog`:
- `consts = [0, 1, x, y, M 0 0, M 0 1, M 1 0, M 1 1, s 0, s 1]` (length `10`).
- Block 1 (`k = 0..n`): compute `w_k = M^k *ᵥ s`:
  for `k = 0`: `u_0 = reg 8`, `v_0 = reg 9`;
  for each `step = 0..n-1` (`6` ops): `M00*u, M01*v, u', M10*u, M11*v, v'` at
  `10 + 6*step .. 10 + 6*step + 5`, so `u_{step+1} = 10 + 6*step + 2`,
  `v_{step+1} = 10 + 6*step + 5`.
- Block 2 (`k = 0..n`): query `query (a, k)` at `qBase + k` where `qBase = 10 + 6 * n`.
- Block 3 (`k = 0..n`): for each `k`, compute Lagrange term
  `Y_k * ∏_{l ≠ k} (x*v_l - y*u_l)/(u_k*v_l - v_k*u_l)` using `n + 1` inner steps (for `l = k`,
  multiply by `1` = reg `1`), then add into running sum!
  Each inner `l`-step emits `8` ops (fixed deterministic register addresses). -/
@[expose] def uReg2 (k : ℕ) : ℕ := if k = 0 then 8 else 10 + 6 * (k - 1) + 2

/-- Register address holding the second coordinate `v_k` of the `k`-th iterated pair in the
2-dimensional Lagrange interpolation SLP. -/
@[expose] def vReg2 (k : ℕ) : ℕ := if k = 0 then 9 else 10 + 6 * (k - 1) + 5

/-- Straight-line program block iterating the `2 × 2` linear recurrence `n` times to populate
registers `uReg2 k` and `vReg2 k` for `0 ≤ k ≤ n`. -/
@[expose] def iterBlock2 {β : Type} (n : ℕ) : List (SLPOp β) :=
  (List.range n).flatMap fun step =>
    let u := uReg2 step
    let v := vReg2 step
    let b := 10 + 6 * step
    [.fop .mul 4 u, .fop .mul 5 v, .fop .add b (b + 1),
     .fop .mul 6 u, .fop .mul 7 v, .fop .add (b + 3) (b + 4)]

/-- Fixed-stride (`8`-op) inner Lagrange basis factor step multiplying `prodReg` by
`(x * v_l - y * u_l) / (u_k * v_l - v_k * u_l)` when `l ≠ k` (or by `1` when `l = k`). -/
@[expose] def lagrangeInnerOps {β : Type} (uReg vReg : ℕ → ℕ)
    (k l : ℕ) (prodReg : ℕ) (base : ℕ) : List (SLPOp β) :=
  if l = k then
    -- 8 dummy/copy ops multiplying prodReg by 1 (reg 1) so register stride is uniformly 8
    [.fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1,
     .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1]
  else
    let uk := uReg k; let vk := vReg k; let ul := uReg l; let vl := vReg l
    -- base+0: x*vl, base+1: y*ul, base+2: num = x*vl - y*ul
    -- base+3: uk*vl, base+4: vk*ul, base+5: den = uk*vl - vk*ul
    -- base+6: ratio = num / den, base+7: prodReg * ratio
    [.fop .mul 2 vl, .fop .mul 3 ul, .fop .sub base (base + 1),
     .fop .mul uk vl, .fop .mul vk ul, .fop .sub (base + 3) (base + 4),
     .fop .div (base + 2) (base + 5), .fop .mul prodReg (base + 6)]

theorem lagrangeInnerOps_eq_of_eq {β : Type} (uReg vReg : ℕ → ℕ)
    {k l : ℕ} (h : l = k) (prodReg base : ℕ) :
    lagrangeInnerOps (β := β) uReg vReg k l prodReg base =
      [.fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1,
       .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1, .fop .mul prodReg 1] := by
  simp [lagrangeInnerOps, h]

theorem lagrangeInnerOps_eq_of_ne {β : Type} (uReg vReg : ℕ → ℕ)
    {k l : ℕ} (h : l ≠ k) (prodReg base : ℕ) :
    lagrangeInnerOps (β := β) uReg vReg k l prodReg base =
      [.fop .mul 2 (vReg l), .fop .mul 3 (uReg l), .fop .sub base (base + 1),
       .fop .mul (uReg k) (vReg l), .fop .mul (vReg k) (uReg l), .fop .sub (base + 3) (base + 4),
       .fop .div (base + 2) (base + 5), .fop .mul prodReg (base + 6)] := by
  simp [lagrangeInnerOps, h]

theorem length_lagrangeInnerOps {β : Type} (uReg vReg : ℕ → ℕ)
    (k l prodReg base : ℕ) :
    (lagrangeInnerOps (β := β) uReg vReg k l prodReg base).length = 8 := by
  unfold lagrangeInnerOps; split_ifs <;> rfl

/-- Outer Lagrange interpolation SLP block summing the `n + 1` weighted basis terms from query
registers starting at `qBase`, returning `(ops, outputRegister)`. -/
@[expose] def lagrangeOuterOps {β : Type} (uReg vReg : ℕ → ℕ) (qBase : ℕ) (n : ℕ) :
    List (SLPOp β) × ℕ :=
  -- Each outer k-step has stride S = 8 * (n + 1) + 2:
  --   inner l = 0..n (8 ops each, final prod at outerBase + 8*(n+1) - 1)
  --   outerBase + 8*(n+1)     : Y_k * prod
  --   outerBase + 8*(n+1) + 1 : acc + (Y_k * prod)
  let sBase := qBase + (n + 1)
  let stride := 8 * (n + 1) + 2
  let ops := (List.range (n + 1)).flatMap fun k =>
    let ob := sBase + k * stride
    let accIn := if k = 0 then 0 else ob - 1
    let inner := (List.range (n + 1)).flatMap fun l =>
      let prodIn := if l = 0 then 1 else ob + 8 * l - 1
      lagrangeInnerOps uReg vReg k l prodIn (ob + 8 * l)
    let prodOut := ob + 8 * (n + 1) - 1
    inner ++ [.fop .mul (qBase + k) prodOut, .fop .add accIn (ob + 8 * (n + 1))]
  (ops, sBase + (n + 1) * stride - 1)

theorem lagrangeOuterOps_fst {β : Type} (uReg vReg : ℕ → ℕ) (qBase n : ℕ) :
    (lagrangeOuterOps (β := β) uReg vReg qBase n).1 =
      let sBase := qBase + (n + 1)
      let stride := 8 * (n + 1) + 2
      (List.range (n + 1)).flatMap fun k =>
        let ob := sBase + k * stride
        let accIn := if k = 0 then 0 else ob - 1
        let inner := (List.range (n + 1)).flatMap fun l =>
          let prodIn := if l = 0 then 1 else ob + 8 * l - 1
          lagrangeInnerOps uReg vReg k l prodIn (ob + 8 * l)
        let prodOut := ob + 8 * (n + 1) - 1
        inner ++ [.fop .mul (qBase + k) prodOut, .fop .add accIn (ob + 8 * (n + 1))] := rfl

theorem lagrangeOuterOps_snd {β : Type} (uReg vReg : ℕ → ℕ) (qBase n : ℕ) :
    (lagrangeOuterOps (β := β) uReg vReg qBase n).2 =
      qBase + (n + 1) + (n + 1) * (8 * (n + 1) + 2) - 1 := rfl

theorem evalSLPRegs_iterBlock2 {K : Type*} [Field K] {β : Type}
    (O : β → K) (x y : K) (M : Matrix (Fin 2) (Fin 2) K) (s : Fin 2 → K) (n : ℕ) :
    let consts : List K := [0, 1, x, y, M 0 0, M 0 1, M 1 0, M 1 1, s 0, s 1]
    let regs := evalSLPRegs O consts (iterBlock2 n)
    regs.length = 10 + 6 * n ∧
      (∀ r < 10, regs.getD r 0 = consts.getD r 0) ∧
      ∀ k ≤ n, regs.getD (uReg2 k) 0 = (M ^ k *ᵥ s) 0 ∧
        regs.getD (vReg2 k) 0 = (M ^ k *ᵥ s) 1 := by
  let consts : List K := [0, 1, x, y, M 0 0, M 0 1, M 1 0, M 1 1, s 0, s 1]
  induction n with
  | zero =>
      refine ⟨by simp [iterBlock2], fun r _ => rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp [iterBlock2, uReg2, vReg2]
  | succ n ih =>
      obtain ⟨hlen, hpre, hvec⟩ := ih
      have hsplit : iterBlock2 (β := β) (n + 1) =
          iterBlock2 n ++
            [.fop .mul 4 (uReg2 n), .fop .mul 5 (vReg2 n),
             .fop .add (10 + 6 * n) (10 + 6 * n + 1),
             .fop .mul 6 (uReg2 n), .fop .mul 7 (vReg2 n),
             .fop .add (10 + 6 * n + 3) (10 + 6 * n + 4)] := by
        simp [iterBlock2, List.range_succ, List.flatMap_append]
      set regs₀ := evalSLPRegs O consts (iterBlock2 n)
      have hm00 : regs₀.getD 4 0 = M 0 0 := hpre 4 (by decide)
      have hm01 : regs₀.getD 5 0 = M 0 1 := hpre 5 (by decide)
      have hm10 : regs₀.getD 6 0 = M 1 0 := hpre 6 (by decide)
      have hm11 : regs₀.getD 7 0 = M 1 1 := hpre 7 (by decide)
      obtain ⟨hu, hv⟩ := hvec n le_rfl
      have hget : ∀ (L : List K) (v : K) (i : ℕ), i < L.length → (L ++ [v]).getD i 0 = L.getD i 0 :=
        fun L v i hi => by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
            List.getD_eq_getElem _ _ hi]
      have hlast : ∀ (L : List K) (v : K), (L ++ [v]).getD L.length 0 = v := fun L v => by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
      have hu_lt : uReg2 n < regs₀.length := by
        rw [hlen]; unfold uReg2; split_ifs <;> omega
      have hv_lt : vReg2 n < regs₀.length := by
        rw [hlen]; unfold vReg2; split_ifs <;> omega
      have hlen_new : (evalSLPRegs O consts (iterBlock2 (n + 1))).length = 10 + 6 * (n + 1) := by
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_length, hlen]; simp; omega
      have hpre_new : ∀ r < 10,
          (evalSLPRegs O consts (iterBlock2 (n + 1))).getD r 0 = consts.getD r 0 := by
        intro r hr
        have hr0 : r < regs₀.length := by omega
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_getD_prefix _ _ _ hr0]
        exact hpre r hr
      refine ⟨hlen_new, hpre_new, fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · -- k = n + 1
        rw [hsplit, evalSLPRegs_append]
        change (evalSLPRegs O regs₀ [.fop .mul 4 (uReg2 n), .fop .mul 5 (vReg2 n),
          .fop .add (10 + 6 * n) (10 + 6 * n + 1), .fop .mul 6 (uReg2 n),
          .fop .mul 7 (vReg2 n), .fop .add (10 + 6 * n + 3) (10 + 6 * n + 4)]).getD
          (uReg2 (n + 1)) 0 = _ ∧ _
        simp only [evalSLPRegs_cons_fop, evalSLPRegs_nil, FieldOp.eval_mul, FieldOp.eval_add]
        set a0 := regs₀.getD 4 0 * regs₀.getD (uReg2 n) 0
        set r1 := regs₀ ++ [a0]
        have hr1len : r1.length = 10 + 6 * n + 1 := by simp [r1, hlen]
        have hr1_5 : r1.getD 5 0 = M 0 1 := by rw [hget _ _ _ (by omega), hm01]
        have hr1_v : r1.getD (vReg2 n) 0 = (M ^ n *ᵥ s) 1 := by rw [hget _ _ _ hv_lt, hv]
        set a1 := r1.getD 5 0 * r1.getD (vReg2 n) 0
        set r2 := r1 ++ [a1]
        have hr2len : r2.length = 10 + 6 * n + 2 := by simp [r2, hr1len]
        have hr2_0 : r2.getD (10 + 6 * n) 0 = a0 := by
          rw [hget _ _ _ (by omega), ← hlen]; exact hlast regs₀ a0
        have hr2_1 : r2.getD (10 + 6 * n + 1) 0 = a1 := by
          rw [← hr1len]; exact hlast r1 a1
        set a2 := r2.getD (10 + 6 * n) 0 + r2.getD (10 + 6 * n + 1) 0
        set r3 := r2 ++ [a2]
        have hr3len : r3.length = 10 + 6 * n + 3 := by simp [r3, hr2len]
        have hr3_6 : r3.getD 6 0 = M 1 0 := by
          rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega), hm10]
        have hr3_u : r3.getD (uReg2 n) 0 = (M ^ n *ᵥ s) 0 := by
          rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hu_lt, hu]
        set a3 := r3.getD 6 0 * r3.getD (uReg2 n) 0
        set r4 := r3 ++ [a3]
        have hr4len : r4.length = 10 + 6 * n + 4 := by simp [r4, hr3len]
        have hr4_7 : r4.getD 7 0 = M 1 1 := by
          rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega),
            hget _ _ _ (by omega), hm11]
        have hr4_v : r4.getD (vReg2 n) 0 = (M ^ n *ᵥ s) 1 := by
          rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega),
            hget _ _ _ hv_lt, hv]
        set a4 := r4.getD 7 0 * r4.getD (vReg2 n) 0
        set r5 := r4 ++ [a4]
        have hr5len : r5.length = 10 + 6 * n + 5 := by simp [r5, hr4len]
        have hr5_3 : r5.getD (10 + 6 * n + 3) 0 = a3 := by
          rw [hget _ _ _ (by omega), ← hr3len]; exact hlast r3 a3
        have hr5_4 : r5.getD (10 + 6 * n + 4) 0 = a4 := by
          rw [← hr4len]; exact hlast r4 a4
        set a5 := r5.getD (10 + 6 * n + 3) 0 + r5.getD (10 + 6 * n + 4) 0
        have ha2 : a2 = (M ^ (n + 1) *ᵥ s) 0 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          simp only [a2, hr2_0, hr2_1, a0, a1, hm00, hu, hr1_5, hr1_v, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
        have ha5 : a5 = (M ^ (n + 1) *ᵥ s) 1 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          simp only [a5, hr5_3, hr5_4, a3, a4, hr3_6, hr3_u, hr4_7, hr4_v, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]
        constructor
        · have hu_next : uReg2 (n + 1) = 10 + 6 * n + 2 := by simp [uReg2]
          rw [hu_next, hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega),
            ← hr2len, hlast r2 a2, ha2]
        · have hv_next : vReg2 (n + 1) = 10 + 6 * n + 5 := by simp [vReg2]
          rw [hv_next, ← hr5len, hlast r5 a5, ha5]
      · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
        have huk : uReg2 k < regs₀.length := by rw [hlen]; unfold uReg2; split_ifs <;> omega
        have hvk : vReg2 k < regs₀.length := by rw [hlen]; unfold vReg2; split_ifs <;> omega
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_getD_prefix _ _ _ huk,
          evalSLPRegs_getD_prefix _ _ _ hvk]
        exact hvec k hle

private theorem evalSLPRegs_lagrangeInnerOps {K : Type*} [Field K] {β : Type}
    (O : β → K) (uReg vReg : ℕ → ℕ) (x y : K) (u v : ℕ → K)
    (k l prodReg : ℕ) (regs : List K)
    (h1 : regs.getD 1 0 = 1) (hx : regs.getD 2 0 = x) (hy : regs.getD 3 0 = y)
    (huk : regs.getD (uReg k) 0 = u k) (hvk : regs.getD (vReg k) 0 = v k)
    (hul : regs.getD (uReg l) 0 = u l) (hvl : regs.getD (vReg l) 0 = v l)
    (h1lt : 1 < regs.length) (_hxlt : 2 < regs.length) (hylt : 3 < regs.length)
    (huklt : uReg k < regs.length) (hvklt : vReg k < regs.length)
    (hullt : uReg l < regs.length) (hvllt : vReg l < regs.length)
    (hplt : prodReg < regs.length) :
    let regs' := evalSLPRegs O regs (lagrangeInnerOps uReg vReg k l prodReg regs.length)
    regs'.length = regs.length + 8 ∧
      regs'.getD (regs.length + 7) 0 =
        regs.getD prodReg 0 *
          if l = k then 1 else (x * v l - y * u l) / (u k * v l - v k * u l) := by
  have hget : ∀ (L : List K) (w : K) (i : ℕ), i < L.length → (L ++ [w]).getD i 0 = L.getD i 0 :=
    fun L w i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
  have hlast : ∀ (L : List K) (w : K), (L ++ [w]).getD L.length 0 = w := fun L w => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
  by_cases hlk : l = k
  · have hrep : lagrangeInnerOps (β := β) uReg vReg k l prodReg regs.length =
        List.replicate 8 (SLPOp.fop .mul prodReg 1) := by
      simp [lagrangeInnerOps, hlk]
    have hmulRep : ∀ (m : ℕ) (L : List K),
        prodReg < L.length → 1 < L.length →
        L.getD prodReg 0 = regs.getD prodReg 0 → L.getD 1 0 = 1 →
        (evalSLPRegs O L (List.replicate (m + 1) (SLPOp.fop .mul prodReg 1))).length =
          L.length + (m + 1) ∧
        (evalSLPRegs O L (List.replicate (m + 1) (SLPOp.fop .mul prodReg 1))).getD
          (L.length + m) 0 = regs.getD prodReg 0 := by
      intro m
      induction m with
      | zero =>
          intro L hpL h1L hL_p hL_1
          simp only [List.replicate_succ, List.replicate_zero, evalSLPRegs_cons_fop,
            evalSLPRegs_nil, FieldOp.eval_mul, add_zero]
          refine ⟨by simp, ?_⟩
          rw [hlast L _, hL_p, hL_1, mul_one]
      | succ m ih =>
          intro L hpL h1L hL_p hL_1
          rw [List.replicate_succ (n := m + 1), evalSLPRegs_cons_fop, FieldOp.eval_mul]
          let L' := L ++ [L.getD prodReg 0 * L.getD 1 0]
          have hih := ih L' (by simp [L']; omega) (by simp [L']; omega)
            (by rw [hget _ _ _ hpL, hL_p]) (by rw [hget _ _ _ h1L, hL_1])
          refine ⟨by
            rw [hih.1]; simp only [L', List.length_append, List.length_singleton]; omega, ?_⟩
          have heq : L.length + (m + 1) = L'.length + m := by
            simp only [L', List.length_append, List.length_singleton]; omega
          rw [heq]
          exact hih.2
    dsimp only
    rw [hrep, ite_eq_left hlk, mul_one]
    exact hmulRep 7 regs hplt h1lt rfl h1
  · dsimp only
    simp only [lagrangeInnerOps, hlk, ↓reduceIte, evalSLPRegs_cons_fop, evalSLPRegs_nil,
      FieldOp.eval_mul, FieldOp.eval_sub, FieldOp.eval_div]
    refine ⟨by simp, ?_⟩
    set b := regs.length
    set c0 := regs.getD 2 0 * regs.getD (vReg l) 0
    set r1 := regs ++ [c0]
    set c1 := r1.getD 3 0 * r1.getD (uReg l) 0
    set r2 := r1 ++ [c1]
    set c2 := r2.getD b 0 - r2.getD (b + 1) 0
    set r3 := r2 ++ [c2]
    set c3 := r3.getD (uReg k) 0 * r3.getD (vReg l) 0
    set r4 := r3 ++ [c3]
    set c4 := r4.getD (vReg k) 0 * r4.getD (uReg l) 0
    set r5 := r4 ++ [c4]
    set c5 := r5.getD (b + 3) 0 - r5.getD (b + 4) 0
    set r6 := r5 ++ [c5]
    set c6 := r6.getD (b + 2) 0 / r6.getD (b + 5) 0
    set r7 := r6 ++ [c6]
    set c7 := r7.getD prodReg 0 * r7.getD (b + 6) 0
    have hl1 : r1.length = b + 1 := by simp [r1, b]
    have hl2 : r2.length = b + 2 := by simp [r2, hl1]
    have hl3 : r3.length = b + 3 := by simp [r3, hl2]
    have hl4 : r4.length = b + 4 := by simp [r4, hl3]
    have hl5 : r5.length = b + 5 := by simp [r5, hl4]
    have hl6 : r6.length = b + 6 := by simp [r6, hl5]
    have hl7 : r7.length = b + 7 := by simp [r7, hl6]
    have hc0 : c0 = x * v l := by dsimp only [c0]; rw [hx, hvl]
    have hc1 : c1 = y * u l := by
      dsimp only [c1]
      rw [hget _ _ _ hylt, hget _ _ _ hullt, hy, hul]
    have hc2 : c2 = x * v l - y * u l := by
      have h0' : r2.getD b 0 = c0 := by rw [hget _ _ _ (by omega)]; exact hlast regs c0
      have h1' : r2.getD (b + 1) 0 = c1 := by rw [← hl1]; exact hlast r1 c1
      rw [show c2 = r2.getD b 0 - r2.getD (b + 1) 0 from rfl, h0', h1', hc0, hc1]
    have hc3 : c3 = u k * v l := by
      dsimp only [c3]
      rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ huklt,
        hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hvllt, huk, hvl]
    have hc4 : c4 = v k * u l := by
      dsimp only [c4]
      rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hvklt,
        hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hullt,
        hvk, hul]
    have hc5 : c5 = u k * v l - v k * u l := by
      have h3' : r5.getD (b + 3) 0 = c3 := by
        rw [hget _ _ _ (by omega), ← hl3]; exact hlast r3 c3
      have h4' : r5.getD (b + 4) 0 = c4 := by rw [← hl4]; exact hlast r4 c4
      rw [show c5 = r5.getD (b + 3) 0 - r5.getD (b + 4) 0 from rfl, h3', h4', hc3, hc4]
    have hc6 : c6 = (x * v l - y * u l) / (u k * v l - v k * u l) := by
      have h2' : r6.getD (b + 2) 0 = c2 := by
        rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega), ← hl2]
        exact hlast r2 c2
      have h5' : r6.getD (b + 5) 0 = c5 := by rw [← hl5]; exact hlast r5 c5
      rw [show c6 = r6.getD (b + 2) 0 / r6.getD (b + 5) 0 from rfl, h2', h5', hc2, hc5]
    have hc7 : c7 = regs.getD prodReg 0 * ((x * v l - y * u l) / (u k * v l - v k * u l)) := by
      have hp' : r7.getD prodReg 0 = regs.getD prodReg 0 := by
        rw [hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega),
          hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ (by omega), hget _ _ _ hplt]
      have h6' : r7.getD (b + 6) 0 = c6 := by rw [← hl6]; exact hlast r6 c6
      rw [show c7 = r7.getD prodReg 0 * r7.getD (b + 6) 0 from rfl, hp', h6', hc6]
    rw [← hl7, hlast r7 c7, hc7]

theorem evalSLPRegs_lagrangeOuterOps {K : Type*} [Field K] {β : Type}
    (O : β → K) (uReg vReg : ℕ → ℕ) (qBase n : ℕ) (x y : K) (u v Y : ℕ → K)
    (regs0 : List K) (hlen0 : regs0.length = qBase + (n + 1))
    (hqge : 4 ≤ qBase)
    (h0 : regs0.getD 0 0 = 0) (h1 : regs0.getD 1 0 = 1)
    (hx : regs0.getD 2 0 = x) (hy : regs0.getD 3 0 = y)
    (huv_lt : ∀ k ≤ n, uReg k < qBase ∧ vReg k < qBase)
    (hu : ∀ k ≤ n, regs0.getD (uReg k) 0 = u k)
    (hv : ∀ k ≤ n, regs0.getD (vReg k) 0 = v k)
    (hY : ∀ k ≤ n, regs0.getD (qBase + k) 0 = Y k) :
    let res := lagrangeOuterOps (β := β) uReg vReg qBase n
    (evalSLPRegs O regs0 res.1).getD res.2 0 =
      ∑ k ∈ Finset.range (n + 1), Y k *
        ∏ l ∈ Finset.range (n + 1),
          if l = k then 1 else (x * v l - y * u l) / (u k * v l - v k * u l) := by
  let sBase := qBase + (n + 1)
  let stride := 8 * (n + 1) + 2
  have hget : ∀ (L : List K) (w : K) (i : ℕ), i < L.length → (L ++ [w]).getD i 0 = L.getD i 0 :=
    fun L w i hi => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
  have hlast : ∀ (L : List K) (w : K), (L ++ [w]).getD L.length 0 = w := fun L w => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
  -- Inner loop induction over m ≤ n + 1
  have hInner : ∀ (k : ℕ), k ≤ n → ∀ (ob : ℕ) (regs : List K),
      regs.length = ob → sBase ≤ ob →
      (∀ r < sBase, regs.getD r 0 = regs0.getD r 0) →
      ∀ (m : ℕ), m ≤ n + 1 →
      let ops := (List.range m).flatMap fun l =>
        lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1) (ob + 8 * l)
      let regs' := evalSLPRegs O regs ops
      regs'.length = ob + 8 * m ∧
        regs'.getD (if m = 0 then 1 else ob + 8 * m - 1) 0 =
          ∏ l ∈ Finset.range m,
            if l = k then 1 else (x * v l - y * u l) / (u k * v l - v k * u l) := by
    intro k hk ob regs hlen hob hpres m hm
    induction m with
    | zero =>
        refine ⟨by simp [hlen], ?_⟩
        simp only [List.range_zero, List.flatMap_nil, evalSLPRegs_nil, ↓reduceIte,
          Finset.range_zero, Finset.prod_empty]
        rw [hpres 1 (by omega), h1]
    | succ m ih =>
        obtain ⟨hlenm, hprodm⟩ := ih (Nat.le_of_succ_le hm)
        set opsm := (List.range m).flatMap fun l =>
          lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1)
            (ob + 8 * l)
        set regsm := evalSLPRegs O regs opsm
        have hsplit : ((List.range (m + 1)).flatMap fun l =>
            lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1)
              (ob + 8 * l)) =
            opsm ++ lagrangeInnerOps uReg vReg k m (if m = 0 then 1 else ob + 8 * m - 1)
              regsm.length := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hlenm]
        have hpm : ∀ r < sBase, regsm.getD r 0 = regs0.getD r 0 := fun r hr => by
          rw [evalSLPRegs_getD_prefix O regs opsm (by omega), hpres r hr]
        have hm_le : m ≤ n := by omega
        have hstep := evalSLPRegs_lagrangeInnerOps O uReg vReg x y u v k m
          (if m = 0 then 1 else ob + 8 * m - 1) regsm
          (by rw [hpm 1 (by omega), h1]) (by rw [hpm 2 (by omega), hx])
          (by rw [hpm 3 (by omega), hy])
          (by rw [hpm _ (by have := (huv_lt k hk).1; omega), hu k hk])
          (by rw [hpm _ (by have := (huv_lt k hk).2; omega), hv k hk])
          (by rw [hpm _ (by have := (huv_lt m hm_le).1; omega), hu m hm_le])
          (by rw [hpm _ (by have := (huv_lt m hm_le).2; omega), hv m hm_le])
          (by omega) (by omega) (by omega)
          (by have := (huv_lt k hk).1; omega) (by have := (huv_lt k hk).2; omega)
          (by have := (huv_lt m hm_le).1; omega) (by have := (huv_lt m hm_le).2; omega)
          (by split_ifs <;> omega)
        dsimp only
        rw [hsplit, evalSLPRegs_append]
        refine ⟨by rw [hstep.1, hlenm]; omega, ?_⟩
        have hidx : (if m + 1 = 0 then 1 else ob + 8 * (m + 1) - 1) = regsm.length + 7 := by
          rw [hlenm]; simp; omega
        rw [hidx, hstep.2, hprodm, Finset.prod_range_succ]
  -- Outer loop induction over M ≤ n + 1
  have hOuter : ∀ (M : ℕ), M ≤ n + 1 →
      let ops := (List.range M).flatMap fun k =>
        let ob := sBase + k * stride
        let accIn := if k = 0 then 0 else ob - 1
        let inner := (List.range (n + 1)).flatMap fun l =>
          lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1)
            (ob + 8 * l)
        let prodOut := ob + 8 * (n + 1) - 1
        inner ++ [.fop .mul (qBase + k) prodOut, .fop .add accIn (ob + 8 * (n + 1))]
      let regs' := evalSLPRegs O regs0 ops
      regs'.length = sBase + M * stride ∧
        regs'.getD (if M = 0 then 0 else sBase + M * stride - 1) 0 =
          ∑ k ∈ Finset.range M, Y k *
            ∏ l ∈ Finset.range (n + 1),
              if l = k then 1 else (x * v l - y * u l) / (u k * v l - v k * u l) := by
    intro M hM
    induction M with
    | zero =>
        refine ⟨by simp [hlen0, sBase], ?_⟩
        simpa only [List.range_zero, List.flatMap_nil, evalSLPRegs_nil, ↓reduceIte,
          Finset.range_zero, Finset.sum_empty] using h0
    | succ M ih =>
        obtain ⟨hlenM, hsumM⟩ := ih (Nat.le_of_succ_le hM)
        set opsM := (List.range M).flatMap fun k =>
          let ob := sBase + k * stride
          let accIn := if k = 0 then 0 else ob - 1
          let inner := (List.range (n + 1)).flatMap fun l =>
            lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1)
              (ob + 8 * l)
          let prodOut := ob + 8 * (n + 1) - 1
          inner ++ [.fop .mul (qBase + k) prodOut, .fop .add accIn (ob + 8 * (n + 1))]
        set regsM := evalSLPRegs O regs0 opsM
        let ob := sBase + M * stride
        let inner := (List.range (n + 1)).flatMap fun l =>
          lagrangeInnerOps (β := β) uReg vReg M l (if l = 0 then 1 else ob + 8 * l - 1)
            (ob + 8 * l)
        have hsplit : ((List.range (M + 1)).flatMap fun k =>
            let ob := sBase + k * stride
            let accIn := if k = 0 then 0 else ob - 1
            let inner := (List.range (n + 1)).flatMap fun l =>
              lagrangeInnerOps (β := β) uReg vReg k l (if l = 0 then 1 else ob + 8 * l - 1)
                (ob + 8 * l)
            let prodOut := ob + 8 * (n + 1) - 1
            inner ++ [.fop .mul (qBase + k) prodOut, .fop .add accIn (ob + 8 * (n + 1))]) =
            opsM ++ (inner ++ [.fop .mul (qBase + M) (ob + 8 * (n + 1) - 1),
              .fop .add (if M = 0 then 0 else ob - 1) (ob + 8 * (n + 1))]) := by
          rw [List.range_succ (n := M), List.flatMap_append, List.flatMap_singleton]
        have hpM : ∀ r < sBase, regsM.getD r 0 = regs0.getD r 0 := fun r hr =>
          evalSLPRegs_getD_prefix O regs0 opsM (by omega)
        have hM_le : M ≤ n := by omega
        obtain ⟨hlenI, hprodI⟩ := hInner M hM_le ob regsM hlenM (by omega) hpM (n + 1) le_rfl
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hprodI
        set regsI := evalSLPRegs O regsM inner
        have hYM : regsI.getD (qBase + M) 0 = Y M := by
          rw [evalSLPRegs_getD_prefix O regsM inner (by omega), hpM _ (by omega), hY M hM_le]
        have haccM : regsI.getD (if M = 0 then 0 else ob - 1) 0 =
            ∑ k ∈ Finset.range M, Y k *
              ∏ l ∈ Finset.range (n + 1),
                if l = k then 1 else (x * v l - y * u l) / (u k * v l - v k * u l) := by
          rw [evalSLPRegs_getD_prefix O regsM inner (by split_ifs <;> omega)]
          exact hsumM
        dsimp only
        rw [hsplit, evalSLPRegs_append, evalSLPRegs_append]
        change (evalSLPRegs O regsI [.fop .mul (qBase + M) (ob + 8 * (n + 1) - 1),
          .fop .add (if M = 0 then 0 else ob - 1) (ob + 8 * (n + 1))]).length = _ ∧ _
        simp only [evalSLPRegs_cons_fop, evalSLPRegs_nil, FieldOp.eval_mul, FieldOp.eval_add]
        set term := regsI.getD (qBase + M) 0 * regsI.getD (ob + 8 * (n + 1) - 1) 0
        set r1 := regsI ++ [term]
        have hr1len : r1.length = ob + 8 * (n + 1) + 1 := by simp [r1, hlenI]
        have hlen_tot : (r1 ++ [r1.getD (if M = 0 then 0 else ob - 1) 0 +
            r1.getD (ob + 8 * (n + 1)) 0]).length = sBase + (M + 1) * stride := by
          simp only [List.length_append, List.length_singleton, hr1len, ob, stride]
          ring
        refine ⟨hlen_tot, ?_⟩
        have hidx : (if M + 1 = 0 then 0 else sBase + (M + 1) * stride - 1) = r1.length := by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr1len, ob, stride]
          have : (M + 1) * (8 * (n + 1) + 2) = M * (8 * (n + 1) + 2) + 8 * (n + 1) + 2 := by ring
          omega
        rw [hidx, hlast]
        have hr1_acc : r1.getD (if M = 0 then 0 else ob - 1) 0 =
            regsI.getD (if M = 0 then 0 else ob - 1) 0 :=
          hget _ _ _ (by split_ifs <;> omega)
        have hr1_term : r1.getD (ob + 8 * (n + 1)) 0 = term := by
          rw [← hlenI]; exact hlast regsI term
        rw [hr1_acc, hr1_term, haccM, Finset.sum_range_succ]
        congr 1
        simp only [term, hYM, hprodI]
  have hfin := (hOuter (n + 1) le_rfl).2
  simpa only [lagrangeOuterOps, sBase, stride, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte] using hfin

private theorem computableInPolyTime_uReg2 :
    ComputableInPolyTime uReg2 encNat encNat := by
  unfold uReg2
  have hz := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.id' (encIn := encNat))
    (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) (8 : ℕ)
  have h2 := ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.const 10).prod
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const 6).prod
            (ComputableInPolyTime.binary_sub.comp
              ((ComputableInPolyTime.id' (encIn := encNat)).prod
                (ComputableInPolyTime.const 1))))))).prod
      (ComputableInPolyTime.const 2))
  convert ComputableInPolyTime.ite' hz h1 h2 using 1
  funext k; by_cases h : k = 0 <;> simp [h]

private theorem computableInPolyTime_vReg2 :
    ComputableInPolyTime vReg2 encNat encNat := by
  unfold vReg2
  have hz := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.id' (encIn := encNat))
    (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) (9 : ℕ)
  have h2 := ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.const 10).prod
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const 6).prod
            (ComputableInPolyTime.binary_sub.comp
              ((ComputableInPolyTime.id' (encIn := encNat)).prod
                (ComputableInPolyTime.const 1))))))).prod
      (ComputableInPolyTime.const 5))
  convert ComputableInPolyTime.ite' hz h1 h2 using 1
  funext k; by_cases h : k = 0 <;> simp [h]

/-- Polynomial-time BSS Turing reduction implementing homogeneous Lagrange interpolation for a
fixed `2 × 2` recurrence matrix `M` and starter `s` (`Lemma unaryConstruction`, `Lemma abEqual`). -/
theorem BSSOracleReducible.of_homLagrange_2x2 {K : Type*} [Field K]
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K}
    (M : Matrix (Fin 2) (Fin 2) K) (s : Fin 2 → K) (x y : K)
    (n : α → ℕ) (query : α × ℕ → β)
    (hn : ComputableInPolyTime n encA encUnary)
    (hquery : ComputableInPolyTime query (encPair encA encNat) encB)
    (hli : ∀ a (k l : Fin (n a + 1)), k ≠ l →
      (M ^ k.val *ᵥ s) 0 * (M ^ l.val *ᵥ s) 1 - (M ^ k.val *ᵥ s) 1 * (M ^ l.val *ᵥ s) 0 ≠ 0)
    (hpoly : ∀ a, ∃ z : Fin (n a + 1) → K,
      f a = ∑ j : Fin (n a + 1), z j * x ^ j.val * y ^ (n a - j.val) ∧
      ∀ k : Fin (n a + 1), g (query (a, k.val)) =
        ∑ j : Fin (n a + 1),
          z j * (M ^ k.val *ᵥ s) 0 ^ j.val * (M ^ k.val *ᵥ s) 1 ^ (n a - j.val)) :
    BSSOracleReducible K encA encB f g := by
  let consts : List K := [0, 1, x, y, M 0 0, M 0 1, M 1 0, M 1 1, s 0, s 1]
  let compile : α → List (SLPOp β) × ℕ := fun a =>
    let na := n a
    let b1 := iterBlock2 (β := β) na
    let b2 := (List.range (na + 1)).map fun k => SLPOp.query (query (a, k))
    let lag := lagrangeOuterOps (β := β) uReg2 vReg2 (10 + 6 * na) na
    (b1 ++ b2 ++ lag.1, lag.2)
  have hcomp : ComputableInPolyTime compile encA (encPair (encList (encSLPOp encB)) encNat) := by
    have hnBin : ComputableInPolyTime n encA encNat :=
      ComputableInPolyTime.unary_to_binary.comp hn
    have hnp1U : ComputableInPolyTime (fun a => n a + 1) encA encUnary :=
      ComputableInPolyTime.unary_succ.comp hn
    have hnp1B : ComputableInPolyTime (fun a => n a + 1) encA encNat :=
      ComputableInPolyTime.binary_add.comp (hnBin.prod (ComputableInPolyTime.const 1))
    have hrangeN : ComputableInPolyTime (fun a => List.range (n a)) encA (encList encUnary) :=
      ComputableInPolyTime.unary_range' hn
    have hrangeNp1 :
        ComputableInPolyTime (fun a => List.range (n a + 1)) encA (encList encUnary) :=
      ComputableInPolyTime.unary_range' hnp1U
    -- Block 1: iterBlock2 (n a)
    have hb1 : ComputableInPolyTime (fun a => iterBlock2 (β := β) (n a)) encA
        (encList (encSLPOp encB)) := by
      unfold iterBlock2
      refine ComputableInPolyTime.flatMapWithInput hrangeN ?_
      have hst : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encA encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hu : ComputableInPolyTime (fun p : α × ℕ => uReg2 p.2)
          (encPair encA encUnary) encNat := computableInPolyTime_uReg2.comp hst
      have hv : ComputableInPolyTime (fun p : α × ℕ => vReg2 p.2)
          (encPair encA encUnary) encNat := computableInPolyTime_vReg2.comp hst
      have hb : ComputableInPolyTime (fun p : α × ℕ => 10 + 6 * p.2)
          (encPair encA encUnary) encNat :=
        ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.const 10).prod
            (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hst)))
      have hb1' := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 1))
      have hb3' := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 3))
      have hb4' := ComputableInPolyTime.binary_add.comp (hb.prod (ComputableInPolyTime.const 4))
      have o0 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
        (ComputableInPolyTime.const 4) hu
      have o1 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
        (ComputableInPolyTime.const 5) hv
      have o2 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add)
        hb hb1'
      have o3 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
        (ComputableInPolyTime.const 6) hu
      have o4 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
        (ComputableInPolyTime.const 7) hv
      have o5 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add)
        hb3' hb4'
      exact ComputableInPolyTime.cons' o0 (ComputableInPolyTime.cons' o1
        (ComputableInPolyTime.cons' o2 (ComputableInPolyTime.cons' o3
          (ComputableInPolyTime.cons' o4 (ComputableInPolyTime.cons' o5
            (ComputableInPolyTime.const []))))))
    -- Block 2: queries
    have hb2 : ComputableInPolyTime
        (fun a => (List.range (n a + 1)).map fun k => SLPOp.query (query (a, k))) encA
        (encList (encSLPOp encB)) := by
      refine ComputableInPolyTime.mapWithInput hrangeNp1 ?_
      have harg : ComputableInPolyTime (fun p : α × ℕ => (p.1, p.2))
          (encPair encA encUnary) (encPair encA encNat) :=
        (ComputableInPolyTime.fst _ _).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
      exact computableInPolyTime_slpQuery (hquery.comp harg)
    -- Block 3: lagrangeOuterOps uReg2 vReg2 (10 + 6 * n a) (n a)
    have hqBase : ComputableInPolyTime (fun a => 10 + 6 * n a) encA encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.const 10).prod
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hnBin)))
    have hsBase : ComputableInPolyTime (fun a => 10 + 6 * n a + (n a + 1)) encA encNat :=
      ComputableInPolyTime.binary_add.comp (hqBase.prod hnp1B)
    have hstride : ComputableInPolyTime (fun a => 8 * (n a + 1) + 2) encA encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod hnp1B)).prod
          (ComputableInPolyTime.const 2))
    have hlag1 : ComputableInPolyTime
        (fun a => (lagrangeOuterOps (β := β) uReg2 vReg2 (10 + 6 * n a) (n a)).1) encA
        (encList (encSLPOp encB)) := by
      unfold lagrangeOuterOps
      dsimp only
      refine ComputableInPolyTime.flatMapWithInput hrangeNp1 ?_
      have hfA : ComputableInPolyTime (fun p : α × ℕ => p.1) (encPair encA encUnary) encA :=
        ComputableInPolyTime.fst _ _
      have hkB : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encA encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hob : ComputableInPolyTime
          (fun p : α × ℕ => (10 + 6 * n p.1 + (n p.1 + 1)) + p.2 * (8 * (n p.1 + 1) + 2))
          (encPair encA encUnary) encNat :=
        ComputableInPolyTime.binary_add.comp
          ((hsBase.comp hfA).prod
            (ComputableInPolyTime.binary_mul.comp (hkB.prod (hstride.comp hfA))))
      have haccIn : ComputableInPolyTime
          (fun p : α × ℕ => if p.2 = 0 then 0 else
            ((10 + 6 * n p.1 + (n p.1 + 1)) + p.2 * (8 * (n p.1 + 1) + 2)) - 1)
          (encPair encA encUnary) encNat := by
        have hz := ComputableInPolyTime.decide_eq' hkB (ComputableInPolyTime.const 0)
        have h1 := ComputableInPolyTime.const (encIn := encPair encA encUnary) (encOut := encNat)
          (0 : ℕ)
        have h2 := ComputableInPolyTime.binary_sub.comp (hob.prod (ComputableInPolyTime.const 1))
        convert ComputableInPolyTime.ite' hz h1 h2 using 1
        funext p; by_cases h : p.2 = 0 <;> simp [h]
      have h8np1 : ComputableInPolyTime (fun p : α × ℕ => 8 * (n p.1 + 1))
          (encPair encA encUnary) encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod (hnp1B.comp hfA))
      have hprodOut : ComputableInPolyTime
          (fun p : α × ℕ =>
            ((10 + 6 * n p.1 + (n p.1 + 1)) + p.2 * (8 * (n p.1 + 1) + 2)) + 8 * (n p.1 + 1) - 1)
          (encPair encA encUnary) encNat :=
        ComputableInPolyTime.binary_sub.comp
          ((ComputableInPolyTime.binary_add.comp (hob.prod h8np1)).prod
            (ComputableInPolyTime.const 1))
      have hinner : ComputableInPolyTime
          (fun p : α × ℕ =>
            (List.range (n p.1 + 1)).flatMap fun l =>
              let ob := (10 + 6 * n p.1 + (n p.1 + 1)) + p.2 * (8 * (n p.1 + 1) + 2)
              lagrangeInnerOps (β := β) uReg2 vReg2 p.2 l
                (if l = 0 then 1 else ob + 8 * l - 1) (ob + 8 * l))
          (encPair encA encUnary) (encList (encSLPOp encB)) := by
        refine ComputableInPolyTime.flatMapWithInput (hrangeNp1.comp hfA) ?_
        let encP := encPair (encPair encA encUnary) encUnary
        have hp1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1) encP (encPair encA encUnary) :=
          ComputableInPolyTime.fst _ _
        have hlB : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) encP encNat :=
          ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
        have hkB' : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) encP encNat :=
          hkB.comp hp1
        have hob' : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ =>
              (10 + 6 * n q.1.1 + (n q.1.1 + 1)) + q.1.2 * (8 * (n q.1.1 + 1) + 2)) encP encNat :=
          hob.comp hp1
        have hbase : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ =>
              ((10 + 6 * n q.1.1 + (n q.1.1 + 1)) + q.1.2 * (8 * (n q.1.1 + 1) + 2)) + 8 * q.2)
            encP encNat :=
          ComputableInPolyTime.binary_add.comp
            (hob'.prod (ComputableInPolyTime.binary_mul.comp
              ((ComputableInPolyTime.const 8).prod hlB)))
        have hprodIn : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ => if q.2 = 0 then 1 else
              (((10 + 6 * n q.1.1 + (n q.1.1 + 1)) + q.1.2 * (8 * (n q.1.1 + 1) + 2)) +
                8 * q.2) - 1)
            encP encNat := by
          have hz := ComputableInPolyTime.decide_eq' hlB (ComputableInPolyTime.const 0)
          have h1 := ComputableInPolyTime.const (encIn := encP) (encOut := encNat) (1 : ℕ)
          have h2 := ComputableInPolyTime.binary_sub.comp
            (hbase.prod (ComputableInPolyTime.const 1))
          convert ComputableInPolyTime.ite' hz h1 h2 using 1
          funext q; by_cases h : q.2 = 0 <;> simp [h]
        have huk := computableInPolyTime_uReg2.comp hkB'
        have hvk := computableInPolyTime_vReg2.comp hkB'
        have hul := computableInPolyTime_uReg2.comp hlB
        have hvl := computableInPolyTime_vReg2.comp hlB
        have hcond := ComputableInPolyTime.decide_eq' hlB hkB'
        have hEqBranch : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ =>
              let pr := if q.2 = 0 then 1 else
                (((10 + 6 * n q.1.1 + (n q.1.1 + 1)) + q.1.2 * (8 * (n q.1.1 + 1) + 2)) +
                  8 * q.2) - 1
              [SLPOp.fop (β := β) .mul pr 1, .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1,
               .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1, .fop .mul pr 1])
            encP (encList (encSLPOp encB)) := by
          have op := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            hprodIn (ComputableInPolyTime.const 1)
          exact ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
            (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
              (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
                (ComputableInPolyTime.cons' op (ComputableInPolyTime.cons' op
                  (ComputableInPolyTime.const []))))))))
        have hb1'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 1))
        have hb2'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 2))
        have hb3'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 3))
        have hb4'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 4))
        have hb5'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 5))
        have hb6'' :=
          ComputableInPolyTime.binary_add.comp (hbase.prod (ComputableInPolyTime.const 6))
        have hNeBranch : ComputableInPolyTime
            (fun q : (α × ℕ) × ℕ =>
              let b := ((10 + 6 * n q.1.1 + (n q.1.1 + 1)) + q.1.2 * (8 * (n q.1.1 + 1) + 2)) +
                8 * q.2
              let pr := if q.2 = 0 then 1 else b - 1
              [SLPOp.fop (β := β) .mul 2 (vReg2 q.2), .fop .mul 3 (uReg2 q.2),
               .fop .sub b (b + 1), .fop .mul (uReg2 q.1.2) (vReg2 q.2),
               .fop .mul (vReg2 q.1.2) (uReg2 q.2), .fop .sub (b + 3) (b + 4),
               .fop .div (b + 2) (b + 5), .fop .mul pr (b + 6)])
            encP (encList (encSLPOp encB)) := by
          have o0 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            (ComputableInPolyTime.const 2) hvl
          have o1 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            (ComputableInPolyTime.const 3) hul
          have o2 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .sub)
            hbase hb1''
          have o3 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            huk hvl
          have o4 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            hvk hul
          have o5 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .sub)
            hb3'' hb4''
          have o6 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .div)
            hb2'' hb5''
          have o7 := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
            hprodIn hb6''
          exact ComputableInPolyTime.cons' o0 (ComputableInPolyTime.cons' o1
            (ComputableInPolyTime.cons' o2 (ComputableInPolyTime.cons' o3
              (ComputableInPolyTime.cons' o4 (ComputableInPolyTime.cons' o5
                (ComputableInPolyTime.cons' o6 (ComputableInPolyTime.cons' o7
                  (ComputableInPolyTime.const []))))))))
        convert ComputableInPolyTime.ite' hcond hEqBranch hNeBranch using 1
        funext q; by_cases h : q.2 = q.1.2 <;> simp [lagrangeInnerOps, h]
      have htail : ComputableInPolyTime
          (fun p : α × ℕ =>
            let ob := (10 + 6 * n p.1 + (n p.1 + 1)) + p.2 * (8 * (n p.1 + 1) + 2)
            let accIn := if p.2 = 0 then 0 else ob - 1
            let prodOut := ob + 8 * (n p.1 + 1) - 1
            [SLPOp.fop (β := β) .mul (10 + 6 * n p.1 + p.2) prodOut,
             .fop .add accIn (ob + 8 * (n p.1 + 1))])
          (encPair encA encUnary) (encList (encSLPOp encB)) := by
        have hqk := ComputableInPolyTime.binary_add.comp ((hqBase.comp hfA).prod hkB)
        have hmul := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .mul)
          hqk hprodOut
        have hob8 := ComputableInPolyTime.binary_add.comp (hob.prod h8np1)
        have hadd := computableInPolyTime_slpFop (encB := encB) (ComputableInPolyTime.const .add)
          haccIn hob8
        exact ComputableInPolyTime.cons' hmul
          (ComputableInPolyTime.cons' hadd (ComputableInPolyTime.const []))
      exact ComputableInPolyTime.listAppend' hinner htail
    have hlag2 : ComputableInPolyTime
        (fun a => (lagrangeOuterOps (β := β) uReg2 vReg2 (10 + 6 * n a) (n a)).2) encA encNat := by
      unfold lagrangeOuterOps; dsimp only
      exact ComputableInPolyTime.binary_sub.comp
        ((ComputableInPolyTime.binary_add.comp
          (hsBase.prod (ComputableInPolyTime.binary_mul.comp (hnp1B.prod hstride)))).prod
          (ComputableInPolyTime.const 1))
    exact (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hb1 hb2) hlag1).prod hlag2
  refine BSSOracleReducible.of_slp consts compile hcomp fun a => ?_
  obtain ⟨z, hf, hg⟩ := hpoly a
  let na := n a
  let b1 := iterBlock2 (β := β) na
  let b2 := (List.range (na + 1)).map fun k => SLPOp.query (query (a, k))
  let lag := lagrangeOuterOps (β := β) uReg2 vReg2 (10 + 6 * na) na
  obtain ⟨hlen1, hpre1, hvec1⟩ := evalSLPRegs_iterBlock2 g x y M s na
  set regs1 := evalSLPRegs g consts b1
  set regs2 := evalSLPRegs g regs1 b2
  have hb2_eval : ∀ (m : ℕ),
      let bm := (List.range m).map fun k => SLPOp.query (query (a, k))
      let rm := evalSLPRegs g regs1 bm
      rm.length = regs1.length + m ∧
        (∀ r < regs1.length, rm.getD r 0 = regs1.getD r 0) ∧
        ∀ k < m, rm.getD (regs1.length + k) 0 = g (query (a, k)) := by
    intro m
    induction m with
    | zero => exact ⟨by simp, fun _ _ => rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ m ih =>
        obtain ⟨hlm, hpm, hqm⟩ := ih
        have hsp : ((List.range (m + 1)).map fun k => SLPOp.query (query (a, k))) =
            ((List.range m).map fun k => SLPOp.query (query (a, k))) ++
              [SLPOp.query (query (a, m))] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        dsimp only
        rw [hsp, evalSLPRegs_append]
        simp only [evalSLPRegs_cons_query, evalSLPRegs_nil]
        refine ⟨by simp [hlm]; omega, fun r hr => ?_, fun k hk => ?_⟩
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
            ← List.getD_eq_getElem _ _ (by omega)]
          exact hpm r hr
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
          · rw [← hlm, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hqm k hlt
  obtain ⟨hlen2, hpre2, hq2⟩ := hb2_eval (na + 1)
  have hlag := evalSLPRegs_lagrangeOuterOps g uReg2 vReg2 (10 + 6 * na) na x y
    (fun k => (M ^ k *ᵥ s) 0) (fun k => (M ^ k *ᵥ s) 1) (fun k => g (query (a, k)))
    regs2 (by rw [hlen2, hlen1]) (by omega)
    (by rw [hpre2 0 (by omega), hpre1 0 (by decide)]; rfl)
    (by rw [hpre2 1 (by omega), hpre1 1 (by decide)]; rfl)
    (by rw [hpre2 2 (by omega), hpre1 2 (by decide)]; rfl)
    (by rw [hpre2 3 (by omega), hpre1 3 (by decide)]; rfl)
    (fun k hk => by unfold uReg2 vReg2; split_ifs <;> omega)
    (fun k hk => by
      have hlt : uReg2 k < regs1.length := by rw [hlen1]; unfold uReg2; split_ifs <;> omega
      rw [hpre2 _ hlt, (hvec1 k hk).1])
    (fun k hk => by
      have hlt : vReg2 k < regs1.length := by rw [hlen1]; unfold vReg2; split_ifs <;> omega
      rw [hpre2 _ hlt, (hvec1 k hk).2])
    (fun k hk => by simpa [hlen1] using hq2 k (Nat.lt_succ_of_le hk))
  have hev : evalSLP consts g (compile a).1 (compile a).2 =
      ∑ k ∈ Finset.range (na + 1), g (query (a, k)) *
        ∏ l ∈ Finset.range (na + 1),
          if l = k then 1 else
            (x * (M ^ l *ᵥ s) 1 - y * (M ^ l *ᵥ s) 0) /
              ((M ^ k *ᵥ s) 0 * (M ^ l *ᵥ s) 1 - (M ^ k *ᵥ s) 1 * (M ^ l *ᵥ s) 0) := by
    simpa [evalSLP_eq_getD, compile, evalSLPRegs_append, regs2, regs1, b1, b2, lag, na] using hlag
  rw [hev, hf, homLagrange_eq (fun k : Fin (na + 1) => (M ^ k.val *ᵥ s) 0)
    (fun k : Fin (na + 1) => (M ^ k.val *ᵥ s) 1) (hli a) z x y]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg k]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [ite_eq_right (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hl))]

end Papers.arxiv_1001_0464
