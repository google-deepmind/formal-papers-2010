module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Gu, John M. Hitchcock, A. Pavan,
   "Collapsing and Separating Completeness Notions under Average-Case and Worst-Case
   Hypotheses", arXiv:1001.0117, https://arxiv.org/abs/1001.0117. Original paper copyright (c)
   2010 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0117.Defs
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Triple-exponential padding and tally conversion (Lemma `\label{lm:3_3}`, Section 4)

Formalizes the triple-exponential padding combinator `exists_computableInO_eee_pad`, binary
polynomial-time certificates for `lexVal`, `rankOfBits`, and `bitsOfLexVal`, and Lemma
`\label{lm:3_3}` (`tm.tex:133-143`): converting a quasipolynomial-time partial decider for
`tallyEncode A` into a `2 ^ (2 ^ (2 ^ (k * (l + 1))))`-time 1-bit-advice algorithm deciding `A`
on at least a `1 / 2 + ε / 2` fraction of strings at every length `l`.

## Main results

* `tower3_mono`, `exists_computableInO_eee_pad`: triple-exponential tower monotonicity and unary
  padding combinator.
* `computableInPolyTime_lexVal_binary`, `computableInPolyTime_rankOfBits_binary`,
  `computableInPolyTime_bitsOfLexVal`: binary polynomial-time certificates for rank/lexicographic
  conversions.
* `lemma_3_3`: Lemma `\label{lm:3_3}` (`tm.tex:133-143`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Filter Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Triple-exponential arithmetic and padding combinator -/

/-- Monotonicity of the triple-exponential tower `a ↦ 2 ^ (2 ^ (2 ^ a))`. -/
theorem tower3_mono {a b : ℕ} (h : a ≤ b) :
    2 ^ (2 ^ (2 ^ a)) ≤ 2 ^ (2 ^ (2 ^ b)) :=
  Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))

private lemma two_pow_add_le_tower2 (a b : ℕ) :
    2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_left a b)
  have h2 : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_right a b)
  rw [pow_succ, mul_two]
  omega

private lemma mul_two_pow_le_tower3 {A B : ℕ} :
    (A + 1) * 2 ^ B ≤ 2 ^ (A + B) := by
  have h1 : A + 1 ≤ 2 ^ A := Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc (A + 1) * 2 ^ B ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (A + B) := (pow_add 2 A B).symm

/-- Polynomial upper bound by a single exponential `2 ^ (C * (n + 1))`. -/
theorem poly_le_two_pow_lin (c d n : ℕ) :
    c * (n + 1) ^ d ≤ 2 ^ ((Nat.log 2 (c + 1) + 1 + d) * (n + 1)) := by
  have hc : c ≤ 2 ^ (Nat.log 2 (c + 1) + 1) :=
    (Nat.le_succ c).trans (Nat.lt_pow_succ_log_self (by norm_num) (c + 1)).le
  have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
  calc c * (n + 1) ^ d
      ≤ 2 ^ (Nat.log 2 (c + 1) + 1) * (2 ^ (n + 1)) ^ d :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hn d)
    _ = 2 ^ (Nat.log 2 (c + 1) + 1 + d * (n + 1)) := by
        rw [← pow_mul, mul_comm (n + 1) d, ← pow_add]
    _ ≤ 2 ^ ((Nat.log 2 (c + 1) + 1 + d) * (n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Four copies of `2 ^ (2 ^ (2 ^ (M - 2)))` fit inside `2 ^ (2 ^ (2 ^ M))` for `M ≥ 2`. -/
theorem four_mul_tower3_le {M : ℕ} (hM : 2 ≤ M) :
    4 * 2 ^ (2 ^ (2 ^ (M - 2))) ≤ 2 ^ (2 ^ (2 ^ M)) := by
  have hmul : 4 * 2 ^ (2 ^ (2 ^ (M - 2))) = 2 ^ (2 ^ (2 ^ (M - 2)) + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, add_comm]
  rw [hmul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hpow : 2 ^ (M - 2) + 1 ≤ 2 ^ M := by
    have hpos : 1 ≤ 2 ^ (M - 2) := Nat.one_le_two_pow
    calc 2 ^ (M - 2) + 1 ≤ 2 ^ (M - 2) + 2 ^ (M - 2) := by omega
      _ = 2 ^ (M - 2 + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (2 ^ (M - 2)) + 2 ≤ 2 ^ (2 ^ (M - 2) + 1) := by
    have : 2 ≤ 2 ^ (2 ^ (M - 2)) :=
      Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos _)) 2
    rw [pow_succ, mul_two]; omega
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) hpow)

/-- Computing `2 ^ (2 ^ (2 ^ (c * (|encIn a| + 1))))` in unary takes triple-exponential time and
space `O(2 ^ (2 ^ (2 ^ (k * (|encIn a| + 1)))))`. -/
theorem computableInO_triple_two_pow {α : Type} {encIn : α ↪ List Bool} (c : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧
      ComputableInO (fun a => 2 ^ (2 ^ (2 ^ (c * ((encIn a).length + 1))))) encIn encUnary
        (fun a => 2 ^ (2 ^ (2 ^ (k * ((encIn a).length + 1)))))
        (fun a => 2 ^ (2 ^ (2 ^ (k * ((encIn a).length + 1))))) := by
  have hL : ComputableInPolyTime (fun a => c * ((encIn a).length + 1)) encIn encUnary :=
    unary_mul.comp ((const c).prod
      (unary_add.comp ((length_bits.comp (encoding_comp id')).prod (const 1))))
  obtain ⟨T0, S0, hT0, hS0, h0⟩ := hL.exists_computableInO
  obtain ⟨c0, d0, hc0⟩ := hT0.exists_le
  obtain ⟨c0', d0', hc0'⟩ := hS0.exists_le
  have h1 := ComputableInO.unary_two_pow.comp h0
  have h2 := ComputableInO.unary_two_pow.comp h1
  have h3 := ComputableInO.unary_two_pow.comp h2
  let B0 : ℕ := Nat.log 2 (c0 + c0' + 2) + 1 + max d0 d0'
  let k : ℕ := c + B0 + 6
  refine ⟨k, by dsimp [k]; omega, h3.mono_le (fun a => ?_) (fun a => ?_)⟩
  · set n := (encIn a).length
    set E := c * (n + 1)
    set M := k * (n + 1)
    have hE_le : E + 3 ≤ M := by dsimp [E, M, k]; nlinarith
    have hB0_le : B0 * (n + 1) + 2 ≤ M := by dsimp [M, k]; nlinarith
    have hT0_le : T0 a ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h1' : T0 a ≤ 2 ^ (B0 * (n + 1)) := (hc0 a).trans <|
        (poly_le_two_pow_lin c0 d0 n).trans <| Nat.pow_le_pow_right (by norm_num) <|
          Nat.mul_le_mul_right (n + 1) <| Nat.add_le_add
            (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) (le_max_left d0 d0')
      have h2' : B0 * (n + 1) ≤ 2 ^ (2 ^ (M - 2)) :=
        (by omega : B0 * (n + 1) ≤ M - 2).trans
          (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
      exact h1'.trans (Nat.pow_le_pow_right (by norm_num) h2')
    have hstep1 : (E + 1) * 2 ^ E ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h2' : E + E ≤ 2 ^ (E + 1) := by
        have : E ≤ 2 ^ E := Nat.lt_two_pow_self.le
        rw [pow_succ, mul_two]; omega
      have h3' : 2 ^ (E + 1) ≤ 2 ^ (2 ^ (M - 2)) :=
        Nat.pow_le_pow_right (by norm_num) ((by omega : E + 1 ≤ M - 2).trans Nat.lt_two_pow_self.le)
      exact mul_two_pow_le_tower3.trans (Nat.pow_le_pow_right (by norm_num) (h2'.trans h3'))
    have hstep2 : (2 ^ E + 1) * 2 ^ (2 ^ E) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h2' : 2 ^ E + 2 ^ E = 2 ^ (E + 1) := by rw [pow_succ, mul_two]
      have h3' : 2 ^ (E + 1) ≤ 2 ^ (2 ^ (M - 2)) :=
        Nat.pow_le_pow_right (by norm_num) ((by omega : E + 1 ≤ M - 2).trans Nat.lt_two_pow_self.le)
      exact mul_two_pow_le_tower3.trans (by rw [h2']; exact Nat.pow_le_pow_right (by norm_num) h3')
    have hstep3 : (2 ^ (2 ^ E) + 1) * 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h2' : 2 ^ (2 ^ E) + 2 ^ (2 ^ E) = 2 ^ (2 ^ E + 1) := by rw [pow_succ, mul_two]
      have h3' : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
        have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
        rw [pow_succ, mul_two]; omega
      have h4' : 2 ^ (E + 1) ≤ 2 ^ (M - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact mul_two_pow_le_tower3.trans (by
        rw [h2']; exact Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (h3'.trans h4')))
    have hsum4 := four_mul_tower3_le (show 2 ≤ M by omega)
    change T0 a + (E + 1) * 2 ^ E + (2 ^ E + 1) * 2 ^ 2 ^ E + (2 ^ 2 ^ E + 1) * 2 ^ 2 ^ 2 ^ E ≤
      2 ^ 2 ^ 2 ^ M
    omega
  · set n := (encIn a).length
    set E := c * (n + 1)
    set M := k * (n + 1)
    have hE_le : E + 3 ≤ M := by dsimp [E, M, k]; nlinarith
    have hB0_le : B0 * (n + 1) + 2 ≤ M := by dsimp [M, k]; nlinarith
    have hS0_le : S0 a ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h1' : S0 a ≤ 2 ^ (B0 * (n + 1)) := (hc0' a).trans <|
        (poly_le_two_pow_lin c0' d0' n).trans <| Nat.pow_le_pow_right (by norm_num) <|
          Nat.mul_le_mul_right (n + 1) <| Nat.add_le_add
            (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) (le_max_right d0 d0')
      have h2' : B0 * (n + 1) ≤ 2 ^ (2 ^ (M - 2)) :=
        (by omega : B0 * (n + 1) ≤ M - 2).trans
          (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
      exact h1'.trans (Nat.pow_le_pow_right (by norm_num) h2')
    have hs1 : 2 ^ E ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      Nat.pow_le_pow_right (by norm_num)
        ((by omega : E ≤ M - 2).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hs2 : 2 ^ (2 ^ E) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      Nat.pow_le_pow_right (by norm_num)
        ((Nat.pow_le_pow_right (by norm_num) (by omega : E ≤ M - 2)).trans Nat.lt_two_pow_self.le)
    have hs3 : 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := tower3_mono (by omega)
    have hsum4 := four_mul_tower3_le (show 2 ≤ M by omega)
    change S0 a + 2 ^ E + 2 ^ 2 ^ E + 2 ^ 2 ^ 2 ^ E ≤ 2 ^ 2 ^ 2 ^ M
    omega

/-- **Triple-exponential unary padding**: if `f (a, P)` is polynomial-time in `encPair encIn
encUnary`, then `a ↦ f (a, 2 ^ (2 ^ (2 ^ (c * (|encIn a| + 1)))))` is computable in
triple-exponential time and space `O(2 ^ (2 ^ (2 ^ (k * (|encIn a| + 1)))))`. -/
theorem exists_computableInO_eee_pad {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β}
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encOut) (c : ℕ) :
    ∃ k : ℕ, ComputableInO (fun a => f (a, 2 ^ (2 ^ (2 ^ (c * ((encIn a).length + 1))))))
      encIn encOut
      (fun a => 2 ^ (2 ^ (2 ^ (k * ((encIn a).length + 1)))))
      (fun a => 2 ^ (2 ^ (2 ^ (k * ((encIn a).length + 1))))) := by
  obtain ⟨k0, hk0, hpad⟩ := computableInO_triple_two_pow (encIn := encIn) c
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨cf, df, hcf⟩ := hTf.exists_le
  obtain ⟨cf', df', hcf'⟩ := hSf.exists_le
  have hid : ComputableInO (fun a : α => a) encIn encIn (fun a => (encIn a).length)
      (fun a => (encIn a).length) := ComputableInO.of_eq fun _ => rfl
  have hcomp := hfO.comp (hid.prod hpad)
  let D : ℕ := max df df' + 1
  let B : ℕ := Nat.log 2 (cf + cf' + 2) + 1 + D
  let k : ℕ := max k0 c + B + 6
  have hbound_aux : ∀ (a : α) (c1 d1 : ℕ), c1 ≤ cf + cf' + 2 → d1 ≤ D →
      c1 * ((encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (c * ((encIn a).length + 1)))))).length + 1) ^
          d1 ≤ 2 ^ (2 ^ (2 ^ (k * ((encIn a).length + 1) - 2))) := by
    intro a c1 d1 hc1 hd1
    set n := (encIn a).length
    set E := max k0 c * (n + 1)
    set M := k * (n + 1)
    have hP_ge : 2 * n + 2 ≤ 2 ^ (2 ^ (2 ^ (E + 1))) := by
      have h1 : n + 2 ≤ 2 * (n + 1) := by omega
      have h2 : 2 * n + 2 ≤ 2 ^ (n + 2) := by
        have : n + 2 ≤ 2 ^ (n + 1) := by
          induction n with
          | zero => norm_num
          | succ m ih => rw [pow_succ']; omega
        rw [pow_succ']; omega
      have h3 : n + 2 ≤ 2 ^ (2 ^ (E + 1)) := by
        have hE : 2 * (n + 1) ≤ E + 1 := by
          have : 2 ≤ max k0 c := le_trans hk0 (le_max_left _ _)
          dsimp [E]; nlinarith
        exact (h1.trans hE).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
      exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)
    have hP_le : 2 ^ (2 ^ (2 ^ (c * (n + 1)))) ≤ 2 ^ (2 ^ (2 ^ (E + 1))) :=
      tower3_mono (by
        have : c * (n + 1) ≤ E := Nat.mul_le_mul_right _ (le_max_right _ _)
        omega)
    have hlen_le : (encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (c * (n + 1)))))).length + 1 ≤
        2 * 2 ^ (2 ^ (2 ^ (E + 1))) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hc1_pow : c1 ≤ 2 ^ (Nat.log 2 (cf + cf' + 2) + 1) :=
      hc1.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have h2 : c1 * ((encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (c * (n + 1)))))).length + 1) ^ d1 ≤
        2 ^ (B + D * 2 ^ (2 ^ (E + 1))) := by
      calc c1 * ((encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (c * (n + 1)))))).length + 1) ^ d1
          ≤ 2 ^ (Nat.log 2 (cf + cf' + 2) + 1) * (2 * 2 ^ (2 ^ (2 ^ (E + 1)))) ^ d1 :=
            Nat.mul_le_mul hc1_pow (Nat.pow_le_pow_left hlen_le d1)
        _ = 2 ^ (Nat.log 2 (cf + cf' + 2) + 1 + d1 + d1 * 2 ^ (2 ^ (E + 1))) := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ (2 ^ (E + 1))) d1, ← pow_add, ← pow_add]
            congr 1; omega
        _ ≤ 2 ^ (B + D * 2 ^ (2 ^ (E + 1))) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have h1' : Nat.log 2 (cf + cf' + 2) + 1 + d1 ≤ B := by dsimp [B]; omega
            have h2' := Nat.mul_le_mul_right (2 ^ (2 ^ (E + 1))) hd1
            omega
    have hexp : B + D * 2 ^ (2 ^ (E + 1)) ≤ 2 ^ (2 ^ (M - 2)) := by
      have hBD : B + D ≤ 2 ^ (B + 1) := by
        have : B + D ≤ 2 * B := by dsimp [B]; omega
        have : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
        rw [pow_succ, mul_two]; omega
      have hpos : 1 ≤ 2 ^ (2 ^ (E + 1)) := Nat.one_le_two_pow
      have h1' : B + D * 2 ^ (2 ^ (E + 1)) ≤ (B + D) * 2 ^ (2 ^ (E + 1)) := by nlinarith
      have h2' : (B + D) * 2 ^ (2 ^ (E + 1)) ≤ 2 ^ (B + 1 + 2 ^ (E + 1)) := by
        calc (B + D) * 2 ^ (2 ^ (E + 1))
            ≤ 2 ^ (B + 1) * 2 ^ (2 ^ (E + 1)) := Nat.mul_le_mul_right _ hBD
          _ = 2 ^ (B + 1 + 2 ^ (E + 1)) := (pow_add _ _ _).symm
      have h3' : B + 1 + 2 ^ (E + 1) ≤ 2 ^ (M - 2) := by
        have hB_le : B + 1 ≤ 2 ^ (B + 1) := Nat.lt_two_pow_self.le
        have hmax : max (B + 1) (E + 1) + 1 ≤ M - 2 := by
          have h1'' : max (B + 1) (E + 1) ≤ (max k0 c + B + 2) * (n + 1) := by
            rcases le_total (B + 1) (E + 1) with h | h
            · rw [max_eq_right h]; dsimp [E]; nlinarith
            · rw [max_eq_left h]
              calc B + 1 ≤ (B + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
                _ ≤ (max k0 c + B + 2) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2'' : (max k0 c + B + 2) * (n + 1) + 3 ≤ M := by dsimp [M, k]; nlinarith
          omega
        exact (Nat.add_le_add_right hB_le _).trans
          ((two_pow_add_le_tower2 (B + 1) (E + 1)).trans (Nat.pow_le_pow_right (by norm_num) hmax))
      exact h1'.trans (h2'.trans (Nat.pow_le_pow_right (by norm_num) h3'))
    exact h2.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  refine ⟨k, hcomp.mono_le (fun a => ?_) (fun a => ?_)⟩
  · set n := (encIn a).length
    set M := k * (n + 1)
    have hM2 : 2 ≤ M := by
      have : 6 ≤ k := by dsimp [k]; omega
      calc 2 ≤ 6 * 1 := by norm_num
        _ ≤ k * (n + 1) := Nat.mul_le_mul this (Nat.succ_pos n)
    have h0_le : n ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have hM_n : n + 2 ≤ M := by
        have : 6 ≤ k := by dsimp [k]; omega
        calc n + 2 ≤ 6 * (n + 1) := by omega
          _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ this
      have : n ≤ M - 2 := by omega
      exact this.trans (Nat.lt_two_pow_self.le.trans
        (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hpad_le : 2 ^ (2 ^ (2 ^ (k0 * (n + 1)))) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      tower3_mono (by
        have h1'' : k0 * (n + 1) + 2 ≤ M := by
          have : k0 + 2 ≤ k := by dsimp [k]; omega
          calc k0 * (n + 1) + 2 ≤ k0 * (n + 1) + 2 * (n + 1) := by omega
            _ = (k0 + 2) * (n + 1) := by ring
            _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ this
        omega)
    have hTf_le : Tf (a, 2 ^ (2 ^ (2 ^ (c * (n + 1))))) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      (hcf _).trans (hbound_aux a cf df (by omega) (by dsimp [D]; omega))
    have hsum := four_mul_tower3_le hM2
    change n + 2 ^ 2 ^ 2 ^ (k0 * (n + 1)) + Tf (a, 2 ^ 2 ^ 2 ^ (c * (n + 1))) ≤ 2 ^ 2 ^ 2 ^ M
    omega
  · set n := (encIn a).length
    set M := k * (n + 1)
    have hM2 : 2 ≤ M := by
      have : 6 ≤ k := by dsimp [k]; omega
      calc 2 ≤ 6 * 1 := by norm_num
        _ ≤ k * (n + 1) := Nat.mul_le_mul this (Nat.succ_pos n)
    have h0_le : n ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have hM_n : n + 2 ≤ M := by
        have : 6 ≤ k := by dsimp [k]; omega
        calc n + 2 ≤ 6 * (n + 1) := by omega
          _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ this
      have : n ≤ M - 2 := by omega
      exact this.trans (Nat.lt_two_pow_self.le.trans
        (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hpad_le : 2 ^ (2 ^ (2 ^ (k0 * (n + 1)))) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      tower3_mono (by
        have h1'' : k0 * (n + 1) + 2 ≤ M := by
          have : k0 + 2 ≤ k := by dsimp [k]; omega
          calc k0 * (n + 1) + 2 ≤ k0 * (n + 1) + 2 * (n + 1) := by omega
            _ = (k0 + 2) * (n + 1) := by ring
            _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ this
        omega)
    have hSf_le : Sf (a, 2 ^ (2 ^ (2 ^ (c * (n + 1))))) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      (hcf' _).trans (hbound_aux a cf' df' (by omega) (by dsimp [D]; omega))
    have hsum := four_mul_tower3_le hM2
    change n + 2 ^ 2 ^ 2 ^ (k0 * (n + 1)) + Sf (a, 2 ^ 2 ^ 2 ^ (c * (n + 1))) ≤ 2 ^ 2 ^ 2 ^ M
    omega

/-! ### Binary polynomial-time certificates for `lexVal`, `rankOfBits`, and `bitsOfLexVal` -/

private def lexValStep (x : List Bool) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (st.1 + 1, st.2.1 + (if x.getD st.1 false then st.2.2 else 0), 2 * st.2.2)

private lemma lexValStep_iterate (x : List Bool) :
    ∀ k ≤ x.length,
      (lexValStep x)^[k] (0, 0, 1) = (k, lexVal (x.take k), 2 ^ k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have htake : x.take (k + 1) = x.take k ++ [x[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hlex_app : ∀ (u : List Bool) (b : Bool),
        lexVal (u ++ [b]) = lexVal u + (if b then 2 ^ u.length else 0) := by
      intro u b
      induction u with
      | nil => cases b <;> simp
      | cons c us ihu =>
        simp only [List.cons_append, lexVal_cons, ihu, List.length_cons, pow_succ]
        cases b <;> cases c <;> simp <;> ring
    have hget : x.getD k false = x[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [lexValStep, htake, hlex_app, List.length_take,
      Nat.min_eq_left (by omega : k ≤ x.length), hget, pow_succ']

/-- Both `lexVal x` and `2 ^ x.length` are binary polynomial-time computable. -/
theorem computableInPolyTime_lexVal_and_twoPow :
    ComputableInPolyTime (fun x : List Bool => (lexVal x, 2 ^ x.length))
      encBits (encPair encNat encNat) := by
  let encSt := encPair encUnary (encPair encNat encNat)
  have hstep : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => lexValStep p.1 p.2)
      (encPair encBits encSt) encSt := by
    let encQ := encPair encBits encSt
    have hx : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => p.1) encQ encBits :=
      fst encBits encSt
    have hi : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => p.2.1) encQ encUnary :=
      (fst encUnary _).comp (snd encBits encSt)
    have hacc : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => p.2.2.1) encQ encNat :=
      (fst encNat encNat).comp ((snd encUnary _).comp (snd encBits encSt))
    have hpow : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => p.2.2.2) encQ encNat :=
      (snd encNat encNat).comp ((snd encUnary _).comp (snd encBits encSt))
    have hbit : ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ × ℕ) => p.1.getD p.2.1 false)
        encQ encBool := bitsGetDWithInput hx hi false
    have hadd_term : ComputableInPolyTime
        (fun p : List Bool × (ℕ × ℕ × ℕ) => if p.1.getD p.2.1 false then p.2.2.2 else 0)
        encQ encNat :=
      ite_decide hbit hpow (const 0)
    have hacc' := binary_add.comp (hacc.prod hadd_term)
    have hpow' := binary_mul.comp ((const 2).prod hpow)
    exact (unary_add.comp (hi.prod (const 1))).prod (hacc'.prod hpow')
  have hsize : PolyBounded (fun x : List Bool => (encBits x).length)
      (fun x => 6 * x.length + 12) :=
    ((PolyBounded.const 6).mul length_bits.polyBounded).add (.const 12)
  have hloop := iterateWith_spec (encIn := encBits) (encPar := encBits) (encState := encSt)
    (par := id) (count := List.length) (init := fun _ => (0, 0, 1)) (step := lexValStep)
    id' length_bits (const (0, 0, 1)) hstep
    (fun x i st => st = (i, lexVal (x.take i), 2 ^ i))
    (fun _ => by simp)
    (fun x i st hi hst => by
      subst hst
      dsimp only [id]
      have h1 := lexValStep_iterate x i (by omega)
      have h2 := lexValStep_iterate x (i + 1) (by omega)
      rw [← h1]
      rw [← Function.iterate_succ_apply' (lexValStep x) i (0, 0, 1)]
      exact h2)
    hsize
    (fun x i st hi hst => by
      subst hst
      have hlex : lexVal (x.take i) < 2 ^ i := by
        have hlen : (x.take i).length = i := List.length_take_of_le hi
        simpa [hlen] using lexVal_lt (x.take i)
      have hlen1 : (encNat (lexVal (x.take i))).length ≤ i + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le.2 hlex).trans (Nat.le_succ i)
      have hlen2 : (encNat (2 ^ i)).length ≤ i + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i))
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  have hres := (snd encUnary (encPair encNat encNat)).comp hloop.1
  refine hres.of_enc_eq fun x => ?_
  have hspec := hloop.2 x
  dsimp only [Function.comp_def]
  rw [hspec, List.take_length]

/-- `lexVal` is binary polynomial-time computable. -/
theorem computableInPolyTime_lexVal_binary :
    ComputableInPolyTime lexVal encBits encNat :=
  (fst encNat encNat).comp computableInPolyTime_lexVal_and_twoPow

/-- `rankOfBits` is binary polynomial-time computable. -/
theorem computableInPolyTime_rankOfBits_binary :
    ComputableInPolyTime rankOfBits encBits encNat := by
  have hboth := computableInPolyTime_lexVal_and_twoPow
  have hlex := (fst encNat encNat).comp hboth
  have hpow := (snd encNat encNat).comp hboth
  exact binary_add.comp ((binary_sub.comp (hpow.prod (const 1))).prod hlex)

private lemma bitsOfLexVal_succ_right (i v : ℕ) :
    bitsOfLexVal (i + 1) v = bitsOfLexVal i v ++ [decide ((v / 2 ^ i) % 2 = 1)] := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [bitsOfLexVal_succ, ih (v / 2), bitsOfLexVal_succ]
    simp [Nat.div_div_eq_div_mul, pow_succ']

/-- `bitsOfLexVal` is polynomial-time computable in unary length and binary value. -/
theorem computableInPolyTime_bitsOfLexVal :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitsOfLexVal p.1 p.2)
      (encPair encUnary encNat) encBits := by
  let encIn := encPair encUnary encNat
  let encSt := encPair encNat encBits
  let step (st : ℕ × List Bool) : ℕ × List Bool :=
    (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)])
  have hstep : ComputableInPolyTime step encSt encSt := by
    have hv : ComputableInPolyTime (fun st : ℕ × List Bool => st.1) encSt encNat :=
      fst encNat encBits
    have hacc : ComputableInPolyTime (fun st : ℕ × List Bool => st.2) encSt encBits :=
      snd encNat encBits
    have hdiv := binary_div.comp (hv.prod (const 2))
    have hmod := decide_eq' (binary_mod.comp (hv.prod (const 2))) (const 1)
    have hbit := cons' hmod (const [])
    have hbitB : ComputableInPolyTime (fun st : ℕ × List Bool => [decide (st.1 % 2 = 1)])
        encSt encBits := listToBits.comp hbit
    exact hdiv.prod (bitsAppend hacc hbitB)
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary := fst encUnary encNat
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, ([] : List Bool))) encIn encSt :=
    (snd encUnary encNat).prod (const [])
  have hsize : PolyBounded (fun p : ℕ × ℕ => (encIn p).length)
      (fun p => 4 * (encIn p).length + 4) :=
    ((PolyBounded.const 4).mul (id' (encIn := encIn)).polyBounded_length).add (.const 4)
  have hloop := iterate_spec (encIn := encIn) (encState := encSt)
    hcount hinit hstep
    (fun p i st => st = (p.2 / 2 ^ i, bitsOfLexVal i p.2))
    (fun _ => by simp)
    (fun p i st _ hst => by
      subst hst
      simp only [step, Nat.div_div_eq_div_mul, ← pow_succ, bitsOfLexVal_succ_right])
    hsize
    (fun p i st hi hst => by
      subst hst
      have hdiv_le : p.2 / 2 ^ i ≤ p.2 := Nat.div_le_self _ _
      have hlen1 : (encNat (p.2 / 2 ^ i)).length ≤ (encNat p.2).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hdiv_le
      simp only [encSt, encIn, length_encPair, encBits_apply, length_bitsOfLexVal,
        encUnary_apply, List.length_replicate]
      omega)
  have hres := (snd encNat encBits).comp hloop.1
  refine hres.of_enc_eq fun p => ?_
  have hspec := hloop.2 p
  dsimp only [Function.comp_def]
  rw [hspec]

/-- Minimum of a binary polynomial-time natural and a unary polynomial-time natural in unary. -/
theorem computableInPolyTime_min_binary_unary {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => min (f a) (g a)) encIn encUnary := by
  have h1 := binary_min_unary' hg hf
  exact h1.of_enc_eq fun a => by simp [Nat.min_comm]

/-! ### Lemma `\label{lm:3_3}` (`tm.tex:133-143`) -/

/-- **Lemma `\label{lm:3_3}`** (`tm.tex:133-143`):
Given a quasipolynomial-time partial decider `alg : List Bool → Option Bool` that never errs on
`tallyEncode A` and decides at least an `ε` fraction of strings in `tallyBlock l` for every `l`,
there exist a constant `k`, a 1-bit advice function `adv : ℕ → Bool`, and a
`2 ^ (2 ^ (2 ^ (k * (l + 1))))`-time algorithm `alg'` correctly deciding `A` on at least a
`1 / 2 + ε / 2` fraction of strings at every length `l`. -/
theorem lemma_3_3 {A : Set (List Bool)} {alg : List Bool → Option Bool} {ε : ℝ}
    (hqp : ∃ c : ℕ, alg ∈ FTIME encBits (encOption encBool)
      (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ c))
    (hsound : ∀ l : ℕ, ∀ w ∈ tallyBlock l, ∀ b : Bool,
      alg w = some b → (b = true ↔ w ∈ tallyEncode A))
    (hfrac : ∀ l : ℕ, ε ≤
      (#(univ.filter fun x : BitString l =>
        (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome) : ℝ) /
        (2 : ℝ) ^ l) :
    ∃ (k : ℕ) (adv : ℕ → Bool) (alg' : Bool × List Bool → Bool),
      {p : Bool × List Bool | alg' p = true} ∈
        DTIME (encPair encBool encBits) (fun N => 2 ^ (2 ^ (2 ^ (k * (N + 1))))) ∧
      ∀ l : ℕ, (1 / 2 : ℝ) + ε / 2 ≤
        (#(@Finset.filter (BitString l) (fun x =>
          alg' (adv l, List.ofFn x) = true ↔ List.ofFn x ∈ A)
          (fun _ => Classical.propDecidable _) univ) : ℝ) / (2 : ℝ) ^ l := by
  classical
  obtain ⟨c_qp, c₁, c₂, sFn, halg_ts⟩ := hqp
  obtain ⟨c_lin, halg_lin⟩ := halg_ts.exists_space_linear
  let tQP (n : ℕ) : ℕ := 2 ^ (Nat.log 2 (n + 2)) ^ c_qp
  have halgO : ComputableInO alg encBits (encOption encBool)
      (fun w => tQP w.length) (fun w => tQP w.length) := by
    refine ComputableInO.of_bounds halg_lin ((c_lin + 1) * (c₁ + c₂ + 2) + 4)
      (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · dsimp only [tQP, encBits_apply]
      set T := 2 ^ (Nat.log 2 (w.length + 2)) ^ c_qp
      have h1 : c₁ * T + c₂ ≤ (c₁ + c₂ + 2) * (T + 1) := by
        calc c₁ * T + c₂ ≤ c₁ * T + c₂ * T + 2 * T + c₁ + c₂ + 2 := by omega
          _ = (c₁ + c₂ + 2) * (T + 1) := by ring
      have h2 : c₁ + c₂ + 2 ≤ (c_lin + 1) * (c₁ + c₂ + 2) + 4 := by
        calc c₁ + c₂ + 2 = 1 * (c₁ + c₂ + 2) := (one_mul _).symm
          _ ≤ (c_lin + 1) * (c₁ + c₂ + 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (c_lin + 1) * (c₁ + c₂ + 2) + 4 := Nat.le_add_right _ _
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · dsimp only [tQP, encBits_apply]
      set T := 2 ^ (Nat.log 2 (w.length + 2)) ^ c_qp
      have h1 : c₁ * T + c₂ ≤ (c₁ + c₂ + 2) * (T + 1) := by
        calc c₁ * T + c₂ ≤ c₁ * T + c₂ * T + 2 * T + c₁ + c₂ + 2 := by omega
          _ = (c₁ + c₂ + 2) * (T + 1) := by ring
      have h2 : c_lin * (c₁ * T + c₂) + c_lin ≤
          (c_lin + 1) * ((c₁ + c₂ + 2) * (T + 1)) := by
        have h3 : c_lin ≤ c_lin * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos T)
        have h4 : c_lin * (c₁ * T + c₂) + c_lin ≤ c_lin * (c₁ * T + c₂ + (T + 1)) := by
          calc c_lin * (c₁ * T + c₂) + c_lin
              ≤ c_lin * (c₁ * T + c₂) + c_lin * (T + 1) := Nat.add_le_add_left h3 _
            _ = c_lin * (c₁ * T + c₂ + (T + 1)) := by ring
        have h5 : c₁ * T + c₂ + (T + 1) ≤ (c₁ + c₂ + 2) * (T + 1) := by
          calc c₁ * T + c₂ + (T + 1)
              ≤ c₁ * T + c₂ * T + 2 * T + c₁ + c₂ + 2 := by omega
            _ = (c₁ + c₂ + 2) * (T + 1) := by ring
        calc c_lin * (c₁ * T + c₂) + c_lin
            ≤ c_lin * (c₁ * T + c₂ + (T + 1)) := h4
          _ ≤ c_lin * ((c₁ + c₂ + 2) * (T + 1)) := Nat.mul_le_mul_left c_lin h5
          _ ≤ (c_lin + 1) * ((c₁ + c₂ + 2) * (T + 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_succ c_lin)
      calc c_lin * (c₁ * T + c₂) + c_lin
          ≤ ((c_lin + 1) * (c₁ + c₂ + 2)) * (T + 1) := by rwa [← mul_assoc] at h2
        _ ≤ ((c_lin + 1) * (c₁ + c₂ + 2) + 4) * (T + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · have hopt_len : (encOption encBool (alg w)).length ≤ 2 := by
        cases alg w <;> simp [encOption_none, encOption_some, encBool_apply]
      have h1 : 2 ≤ 4 * (tQP w.length + 1) := by omega
      exact hopt_len.trans (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 4 _)))
  let encIn := encPair encBool encBits
  let towerStep (P acc : ℕ) : ℕ := min (acc * acc) P
  let repPad (q : (Bool × List Bool) × ℕ) : List Bool :=
    let r := min (rankOfBits q.1.2) (Nat.log 2 (Nat.log 2 q.2) + 1)
    let len := (towerStep q.2)^[r] (min 2 q.2)
    List.replicate len false
  have hrepPad_poly : ComputableInPolyTime repPad (encPair encIn encUnary) encBits := by
    let encQ := encPair encIn encUnary
    have hx : ComputableInPolyTime (fun q : (Bool × List Bool) × ℕ => q.1.2) encQ encBits :=
      (snd encBool encBits).comp (fst encIn encUnary)
    have hP : ComputableInPolyTime (fun q : (Bool × List Bool) × ℕ => q.2) encQ encUnary :=
      snd encIn encUnary
    have hloglog : ComputableInPolyTime
        (fun q : (Bool × List Bool) × ℕ => Nat.log 2 (Nat.log 2 q.2) + 1) encQ encUnary :=
      unary_add.comp ((unary_log_two.comp (unary_log_two.comp hP)).prod (const 1))
    have hcount : ComputableInPolyTime
        (fun q : (Bool × List Bool) × ℕ =>
          min (rankOfBits q.1.2) (Nat.log 2 (Nat.log 2 q.2) + 1)) encQ encUnary :=
      computableInPolyTime_min_binary_unary (computableInPolyTime_rankOfBits_binary.comp hx) hloglog
    have hinit : ComputableInPolyTime
        (fun q : (Bool × List Bool) × ℕ => min 2 q.2) encQ encUnary := by
      simpa only [Nat.min_def] using ite_decide (unary_le' (const 2) hP) (const 2) hP
    have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => towerStep p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      have hsq : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 * p.2)
          (encPair encUnary encUnary) encUnary :=
        unary_mul.comp ((snd encUnary encUnary).prod (snd encUnary encUnary))
      have hp1 := fst encUnary encUnary
      simpa only [towerStep, Nat.min_def] using ite_decide (unary_le' hsq hp1) hsq hp1
    have hloop := iterateWith_spec (encIn := encQ) (encPar := encUnary) (encState := encUnary)
      (par := fun q : (Bool × List Bool) × ℕ => q.2)
      (count := fun q => min (rankOfBits q.1.2) (Nat.log 2 (Nat.log 2 q.2) + 1))
      (init := fun q => min 2 q.2) (step := towerStep)
      hP hcount hinit hstep
      (fun q _ st => st ≤ q.2)
      (fun _ => Nat.min_le_right 2 _)
      (fun _ _ _ _ _ => Nat.min_le_right _ _)
      hP.polyBounded
      (fun q _ st _ hst => by simpa [encUnary_apply] using hst)
    exact (bitsReplicate false).comp hloop.1
  obtain ⟨k_pad, hrepO⟩ := exists_computableInO_eee_pad hrepPad_poly 2
  have hrep_eq (p : Bool × List Bool) :
      repPad (p, 2 ^ (2 ^ (2 ^ (2 * ((encIn p).length + 1))))) =
        List.replicate (towerTwo (rankOfBits p.2)) false := by
    set P := 2 ^ (2 ^ (2 ^ (2 * ((encIn p).length + 1))))
    have hlen_p : p.2.length + 3 = (encIn p).length := by
      simp [encIn, encBool_apply, encBits_apply]
    have hr_lt : rankOfBits p.2 ≤ 2 ^ (2 * ((encIn p).length + 1)) := by
      have hb := (rankOfBits_bounds p.2).2
      have hpow : 2 ^ (p.2.length + 1) ≤ 2 ^ (2 * ((encIn p).length + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (hb.trans (Nat.sub_le _ _)).trans hpow
    have hloglogP : Nat.log 2 (Nat.log 2 P) = 2 ^ (2 * ((encIn p).length + 1)) := by
      rw [Nat.log_pow one_lt_two, Nat.log_pow one_lt_two]
    have hmin_r : min (rankOfBits p.2) (Nat.log 2 (Nat.log 2 P) + 1) = rankOfBits p.2 := by
      rw [hloglogP]; exact Nat.min_eq_left (by omega)
    have hstep_it : ∀ i ≤ rankOfBits p.2, (towerStep P)^[i] (min 2 P) = towerTwo i := by
      intro i hi
      induction i with
      | zero =>
        have h2P : 2 ≤ P := by
          have : 1 ≤ 2 ^ (2 ^ (2 * ((encIn p).length + 1))) := Nat.one_le_two_pow
          exact Nat.le_self_pow (by omega) 2
        simp [Nat.min_eq_left h2P]
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hti : towerTwo (i + 1) ≤ P := by
          rw [towerTwo_eq]
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [towerTwo_succ] at hti ⊢
        simp [towerStep, Nat.min_eq_left hti]
    dsimp only [repPad]
    rw [hmin_r, hstep_it (rankOfBits p.2) le_rfl]
  have hrep_exact : ComputableInO
      (fun p : Bool × List Bool => List.replicate (towerTwo (rankOfBits p.2)) false)
      encIn encBits
      (fun p => 2 ^ (2 ^ (2 ^ (k_pad * ((encIn p).length + 1)))))
      (fun p => 2 ^ (2 ^ (2 ^ (k_pad * ((encIn p).length + 1))))) :=
    hrepO.of_enc_eq fun p => by rw [hrep_eq p]
  let alg' (p : Bool × List Bool) : Bool :=
    (alg (List.replicate (towerTwo (rankOfBits p.2)) false)).getD p.1
  have hgetD_poly : ComputableInPolyTime
      (fun q : Bool × Option Bool => q.2.getD q.1)
      (encPair encBool (encOption encBool)) encBool :=
    optionGetDWithInput (snd encBool (encOption encBool)) (fst encBool (encOption encBool))
  obtain ⟨Tg, Sg, hTg, hSg, hgetDO⟩ := hgetD_poly.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfstO⟩ := (fst encBool encBits).exists_computableInO
  obtain ⟨cf1, df1, hcf1⟩ := hTf.exists_le
  obtain ⟨cf2, df2, hcf2⟩ := hSf.exists_le
  obtain ⟨cg1, dg1, hcg1⟩ := hTg.exists_le
  obtain ⟨cg2, dg2, hcg2⟩ := hSg.exists_le
  have halg_rep := halgO.comp hrep_exact
  have hpair_comp := hfstO.prod halg_rep
  have halg'_O := hgetDO.comp hpair_comp
  let B_f := Nat.log 2 (cf1 + cf2 + cg1 + cg2 + 8) + 1 + max (max df1 df2) (max dg1 dg2)
  let k : ℕ := k_pad + c_qp + B_f + 12
  have hDTIME : {p : Bool × List Bool | alg' p = true} ∈
      DTIME encIn (fun N => 2 ^ (2 ^ (2 ^ (k * (N + 1))))) := by
    refine setOf_mem_DTIME_of_computableInO halg'_O fun p => ?_
    set N := (encIn p).length
    set M := k * (N + 1)
    have hM2 : 2 ≤ M := by dsimp [M, k]; nlinarith
    have hlen_p : p.2.length + 3 = N := by
      simp [encIn, length_encPair, encBool_apply, encBits_apply, N]; omega
    have ht1 : Tf p ≤ 2 ^ (2 ^ (2 ^ (M - 2))) := by
      have h1 := (hcf1 p).trans (poly_le_two_pow_lin cf1 df1 N)
      have h2 : (Nat.log 2 (cf1 + 1) + 1 + df1) * (N + 1) ≤ B_f * (N + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add
          (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
          ((le_max_left _ _).trans (le_max_left _ _)))
      have h3 : B_f * (N + 1) ≤ M - 2 := by
        have : B_f * (N + 1) + 2 ≤ M := by dsimp [M, k]; nlinarith
        omega
      exact h1.trans (Nat.pow_le_pow_right (by norm_num)
        ((h2.trans h3).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)))
    have ht2 : 2 ^ (2 ^ (2 ^ (k_pad * (N + 1)))) ≤ 2 ^ (2 ^ (2 ^ (M - 2))) :=
      tower3_mono (by
        have : k_pad * (N + 1) + 2 ≤ M := by dsimp [M, k]; nlinarith
        omega)
    have ht3 : tQP (List.replicate (towerTwo (rankOfBits p.2)) false).length ≤
        2 ^ (2 ^ (2 ^ (M - 2))) := by
      simp only [List.length_replicate, tQP, towerTwo_eq]
      have hr : rankOfBits p.2 ≤ 2 ^ N := by
        have hb := (rankOfBits_bounds p.2).2
        have hp : 2 ^ (p.2.length + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact (hb.trans (Nat.sub_le _ _)).trans hp
      have hlog : Nat.log 2 (2 ^ (2 ^ rankOfBits p.2) + 2) ≤ 2 ^ (2 ^ N) + 2 := by
        have hle : 2 ^ (2 ^ rankOfBits p.2) + 2 ≤ 2 ^ (2 ^ (2 ^ N) + 2) := by
          have h1 : 2 ^ (2 ^ rankOfBits p.2) ≤ 2 ^ (2 ^ (2 ^ N)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
          have h2 : 2 ≤ 2 ^ (2 ^ (2 ^ N)) :=
            Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos _)) 2
          calc 2 ^ (2 ^ rankOfBits p.2) + 2 ≤ 2 ^ (2 ^ (2 ^ N)) + 2 ^ (2 ^ (2 ^ N)) := by omega
            _ = 2 ^ (2 ^ (2 ^ N) + 1) := by rw [pow_succ, mul_two]
            _ ≤ 2 ^ (2 ^ (2 ^ N) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact (Nat.log_mono_right hle).trans_eq (Nat.log_pow one_lt_two _)
      have hlog_pow : (Nat.log 2 (2 ^ (2 ^ rankOfBits p.2) + 2)) ^ c_qp ≤ 2 ^ (2 ^ (M - 2)) := by
        have h1 : 2 ^ (2 ^ N) + 2 ≤ 2 ^ (2 ^ (N + 1)) := by
          have hpos : 2 ≤ 2 ^ (2 ^ N) := Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos _)) 2
          have hex : 2 ^ N + 1 ≤ 2 ^ (N + 1) := by
            have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
            rw [pow_succ, mul_two]; omega
          calc 2 ^ (2 ^ N) + 2 ≤ 2 ^ (2 ^ N) + 2 ^ (2 ^ N) := by omega
            _ = 2 ^ (2 ^ N + 1) := by rw [pow_succ, mul_two]
            _ ≤ 2 ^ (2 ^ (N + 1)) := Nat.pow_le_pow_right (by norm_num) hex
        have h2 : (Nat.log 2 (2 ^ (2 ^ rankOfBits p.2) + 2)) ^ c_qp ≤
            2 ^ (c_qp * 2 ^ (N + 1)) := by
          calc (Nat.log 2 (2 ^ (2 ^ rankOfBits p.2) + 2)) ^ c_qp
              ≤ (2 ^ (2 ^ (N + 1))) ^ c_qp := Nat.pow_le_pow_left (hlog.trans h1) c_qp
            _ = 2 ^ (c_qp * 2 ^ (N + 1)) := by rw [← pow_mul, mul_comm]
        have h3 : c_qp * 2 ^ (N + 1) ≤ 2 ^ (M - 2) := by
          have hc : c_qp ≤ 2 ^ c_qp := Nat.lt_two_pow_self.le
          have hM_c : c_qp + (N + 1) + 2 ≤ M := by dsimp [M, k]; nlinarith
          calc c_qp * 2 ^ (N + 1) ≤ 2 ^ c_qp * 2 ^ (N + 1) := Nat.mul_le_mul_right _ hc
            _ = 2 ^ (c_qp + (N + 1)) := (pow_add _ _ _).symm
            _ ≤ 2 ^ (M - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)
      exact Nat.pow_le_pow_right (by norm_num) hlog_pow
    have ht4 : Tg (p.1, alg (List.replicate (towerTwo (rankOfBits p.2)) false)) ≤
        2 ^ (2 ^ (2 ^ (M - 2))) := by
      have hlen_arg : (encPair encBool (encOption encBool)
          (p.1, alg (List.replicate (towerTwo (rankOfBits p.2)) false))).length ≤ 5 := by
        simp only [length_encPair, encBool_apply, List.length_singleton]
        cases alg (List.replicate (towerTwo (rankOfBits p.2)) false) <;>
          simp [encOption_none, encOption_some, encBool_apply]
      have h1 : Tg (p.1, alg (List.replicate (towerTwo (rankOfBits p.2)) false)) ≤
          cg1 * (5 + 1) ^ dg1 :=
        (hcg1 _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dg1))
      have h2 : cg1 * 6 ^ dg1 ≤ 2 ^ (B_f * 6) := by
        have hcg : cg1 ≤ 2 ^ (Nat.log 2 (cf1 + cf2 + cg1 + cg2 + 8) + 1) :=
          (by omega : cg1 ≤ cf1 + cf2 + cg1 + cg2 + 8).trans
            (Nat.lt_pow_succ_log_self (by norm_num) _).le
        have h6 : 6 ≤ 2 ^ 6 := by norm_num
        calc cg1 * 6 ^ dg1
            ≤ 2 ^ (Nat.log 2 (cf1 + cf2 + cg1 + cg2 + 8) + 1) * (2 ^ 6) ^ dg1 :=
              Nat.mul_le_mul hcg (Nat.pow_le_pow_left h6 dg1)
          _ = 2 ^ (Nat.log 2 (cf1 + cf2 + cg1 + cg2 + 8) + 1 + 6 * dg1) := by
              rw [← pow_mul, mul_comm 6 dg1, ← pow_add]
          _ ≤ 2 ^ (B_f * 6) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have hdg : dg1 ≤ max (max df1 df2) (max dg1 dg2) :=
                (le_max_left _ _).trans (le_max_right _ _)
              dsimp [B_f]; nlinarith
      have h3 : B_f * 6 ≤ 2 ^ (2 ^ (M - 2)) := by
        have hle : B_f * 6 ≤ 2 ^ (B_f + 3) := by
          have hB : B_f ≤ 2 ^ B_f := Nat.lt_two_pow_self.le
          have h6 : 6 ≤ 2 ^ 3 := by norm_num
          calc B_f * 6 ≤ 2 ^ B_f * 2 ^ 3 := Nat.mul_le_mul hB h6
            _ = 2 ^ (B_f + 3) := (pow_add _ _ _).symm
        have hM_B : B_f + 3 + 2 ≤ M := by dsimp [M, k]; nlinarith
        exact hle.trans (Nat.pow_le_pow_right (by norm_num)
          ((by omega : B_f + 3 ≤ M - 2).trans Nat.lt_two_pow_self.le))
      exact h1.trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h3))
    have hsum := four_mul_tower3_le hM2
    dsimp only [Function.comp_def]
    omega
  let undecided (l : ℕ) : Finset (BitString l) :=
    univ.filter fun x => (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isNone
  let adv (l : ℕ) : Bool :=
    decide ((undecided l).card ≤ 2 * ((undecided l).filter fun x => List.ofFn x ∈ A).card)
  refine ⟨k, adv, alg', hDTIME, fun l => ?_⟩
  let decided : Finset (BitString l) :=
    univ.filter fun x => (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome
  let correct : Finset (BitString l) :=
    univ.filter fun x => alg' (adv l, List.ofFn x) = true ↔ List.ofFn x ∈ A
  have hdec_sub : decided ⊆ correct := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ x, ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hx.2
    have hblk : List.replicate (towerTwo (rankOfBits (List.ofFn x))) false ∈ tallyBlock l := by
      have hbnd := rankOfBits_bounds (List.ofFn x)
      rw [List.length_ofFn] at hbnd
      exact ⟨rankOfBits (List.ofFn x), hbnd.1, hbnd.2, rfl⟩
    have hmem_T : List.replicate (towerTwo (rankOfBits (List.ofFn x))) false ∈ tallyEncode A ↔
        List.ofFn x ∈ A := by
      have heq := eq_one A l (List.ofFn x)
      rw [List.length_ofFn] at heq
      constructor
      · intro h; exact (heq.2 ⟨h, hblk⟩).1
      · intro h; exact (heq.1 ⟨h, rfl⟩).1
    dsimp only [alg']
    rw [hb, Option.getD_some]
    exact (hsound l _ hblk b hb).trans hmem_T
  have hundec_good : (undecided l).card ≤ 2 * (correct ∩ undecided l).card := by
    let Upos := (undecided l).filter fun x => List.ofFn x ∈ A
    let Uneg := (undecided l).filter fun x => List.ofFn x ∉ A
    have hpart : Upos.card + Uneg.card = (undecided l).card := by
      simpa [Upos, Uneg] using Finset.card_filter_add_card_filter_not
        (s := undecided l) (p := fun x : BitString l => List.ofFn x ∈ A)
    by_cases hmaj : (undecided l).card ≤ 2 * Upos.card
    · have hadv : adv l = true := decide_eq_true hmaj
      have hsub : Upos ⊆ correct ∩ undecided l := by
        intro x hx
        obtain ⟨hxU, hxA⟩ := mem_filter.1 hx
        have hnone : alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false) = none :=
          Option.isNone_iff_eq_none.1 (mem_filter.1 hxU).2
        refine mem_inter.2 ⟨mem_filter.2 ⟨mem_univ x, ?_⟩, hxU⟩
        dsimp only [alg']; rw [hnone, Option.getD_none, hadv]; exact ⟨fun _ => hxA, fun _ => rfl⟩
      have hle := card_le_card hsub
      omega
    · have hadv : adv l = false := decide_eq_false hmaj
      have hsub : Uneg ⊆ correct ∩ undecided l := by
        intro x hx
        obtain ⟨hxU, hxA⟩ := mem_filter.1 hx
        have hnone : alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false) = none :=
          Option.isNone_iff_eq_none.1 (mem_filter.1 hxU).2
        refine mem_inter.2 ⟨mem_filter.2 ⟨mem_univ x, ?_⟩, hxU⟩
        dsimp only [alg']; rw [hnone, Option.getD_none, hadv]
        exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hxA h).elim⟩
      have hle := card_le_card hsub
      omega
  have hdisj : Disjoint decided (correct ∩ undecided l) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.1 hx1).2
    have h2 := (mem_filter.1 (mem_inter.1 hx2).2).2
    cases h : alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false) <;> simp [h] at h1 h2
  have hcard_corr : decided.card + (correct ∩ undecided l).card ≤ correct.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hdec_sub inter_subset_left)
  have htot : decided.card + (undecided l).card = 2 ^ l := by
    have hdisj_du : Disjoint decided (undecided l) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_filter.1 hx1).2
      have h2 := (mem_filter.1 hx2).2
      cases h : alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false) <;>
        simp [h] at h1 h2
    have hunion : decided ∪ undecided l = univ := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, decided, undecided]
      cases alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false) <;> simp
    rw [← card_union_of_disjoint hdisj_du, hunion, card_univ, BitString.card]
  have h2corr : 2 ^ l + decided.card ≤ 2 * correct.card := by omega
  have h2corr_r : (2 : ℝ) ^ l + (decided.card : ℝ) ≤ 2 * (correct.card : ℝ) := by
    exact_mod_cast h2corr
  have hfrac_l := hfrac l
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  rw [le_div_iff₀ h2pos] at hfrac_l ⊢
  have hce : correct = @Finset.filter (BitString l) (fun x =>
      alg' (adv l, List.ofFn x) = true ↔ List.ofFn x ∈ A)
      (fun _ => Classical.propDecidable _) univ := by
    ext x; simp [correct]
  have hde : decided = univ.filter fun x : BitString l =>
      (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome := rfl
  rw [← hce]
  rw [← hde] at hfrac_l
  linarith

end Papers.arxiv_1001_0117
