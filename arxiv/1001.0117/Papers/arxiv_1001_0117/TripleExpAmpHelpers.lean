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

public import Papers.arxiv_1001_0117.TripleExpRSHadamard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Verifier and list-decoding machines for triple-exponential amplification (Section 4)

Constructs the polynomial-time and `ComputableInO` helper machinery used to prove Lemma
`\label{lm:3_4}` (`tm.tex:159-164`) in `TripleExpAmplify.lean`:

* `minTwoPow`: capped unary power of two `min (2 ^ m) P` and its polynomial-time certificate.
* `computableInPolyTime_unaryDiv`: unary integer division.
* `ampValidLen`, `ampCertLen`, `ampWitLen`, `ampVerifier`: witness-length and verifier functions
  for the Reed–Solomon + Hadamard amplified language in `NTIME(2 ^ 2 ^ 2 ^ n) ∩ coNTIME(...)`.
* `decodeAdvDec`, `ampDecodePad`: padded brute-force Johnson list-decoding machine placing the
  base language `H` in `EEE/log`.

## Main definitions

* `minTwoPow`, `ampValidLen`, `ampCertLen`, `ampWitLen`, `ampVerifier`, `decodeAdvDec`,
  `ampDecodePad`.

## Main results

* `computableInPolyTime_minTwoPow`, `computableInPolyTime_unaryDiv`.
* `computableInPolyTime_ampVerifier`, `exists_computableInO_ampWitLen`,
  `eventually_amp_bound_le_tower3`.
* `computableInPolyTime_ampDecodePad`.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Finset Filter
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-time unary helpers (`minTwoPow`, `unaryDiv`) and flattened block indexing -/

/-- Capped power of two `min (2 ^ m) P`, computed in unary polynomial time by `m` doublings. -/
def minTwoPow (m P : ℕ) : ℕ :=
  (fun acc => min (2 * acc) P)^[m] (min 1 P)

/-- `minTwoPow m P ≤ P`. -/
theorem minTwoPow_le (m P : ℕ) : minTwoPow m P ≤ P := by
  induction m with
  | zero => exact Nat.min_le_right 1 P
  | succ m _ =>
    dsimp only [minTwoPow]
    rw [Function.iterate_succ_apply']
    exact Nat.min_le_right _ P

/-- When `2 ^ m ≤ P`, `minTwoPow m P = 2 ^ m`. -/
theorem minTwoPow_eq {m P : ℕ} (h : 2 ^ m ≤ P) : minTwoPow m P = 2 ^ m := by
  induction m with
  | zero =>
    dsimp only [minTwoPow]
    simpa using Nat.min_eq_left (by simpa using h : 1 ≤ P)
  | succ m ih =>
    dsimp only [minTwoPow]
    rw [Function.iterate_succ_apply']
    have hm : 2 ^ m ≤ P := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)).trans h
    rw [show (fun acc => min (2 * acc) P)^[m] (min 1 P) = 2 ^ m from ih hm]
    rw [← pow_succ']
    exact Nat.min_eq_left h

/-- `minTwoPow` is unary polynomial-time computable. -/
theorem computableInPolyTime_minTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => minTwoPow p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encQ := encPair encUnary encUnary
  let step (P acc : ℕ) : ℕ := min (2 * acc) P
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => step p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2)
        (encPair encUnary encUnary) encUnary :=
      unary_mul.comp ((const 2).prod (snd encUnary encUnary))
    exact unary_min.comp (h2.prod (fst encUnary encUnary))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 1 p.2) encQ encUnary :=
    unary_min.comp ((const 1).prod (snd encUnary encUnary))
  have hloop := iterateWith_spec (encIn := encQ) (encPar := encUnary) (encState := encUnary)
    (par := Prod.snd) (count := Prod.fst) (init := fun p => min 1 p.2) (step := step)
    (snd encUnary encUnary) (fst encUnary encUnary) hinit hstep
    (fun p _ st => st ≤ p.2)
    (fun p => Nat.min_le_right 1 p.2)
    (fun _ _ _ _ _ => Nat.min_le_right _ _)
    (snd encUnary encUnary).polyBounded
    (fun _ _ _ _ hst => by simpa [encUnary_apply] using hst)
  exact hloop.1

/-- Unary integer division is polynomial-time computable. -/
theorem computableInPolyTime_unaryDiv :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encUnary := by
  have hbin : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encNat :=
    binary_div.comp
      ((unary_to_binary.comp (fst encUnary encUnary)).prod
        (unary_to_binary.comp (snd encUnary encUnary)))
  have hmin := computableInPolyTime_min_binary_unary hbin (fst encUnary encUnary)
  exact hmin.of_enc_eq fun p => congrArg encUnary (Nat.min_eq_left (Nat.div_le_self p.1 p.2)).symm

/-- Indexing the `j`-th fixed-length block from `T ++ bs.flatten`. -/
theorem flat_blocks_drop_take (T : List Bool) (bs : List (List Bool)) (CL : ℕ)
    (hCL : ∀ b ∈ bs, b.length = CL) (j : ℕ) (hj : j < bs.length) :
    ((T ++ bs.flatten).drop (T.length + j * CL)).take CL = bs[j] := by
  rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
    List.nil_append, Nat.add_sub_cancel_left]
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    have hb : b.length = CL := hCL b List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      exact List.take_left' hb
    | succ j' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show (j' + 1) * CL = b.length + j' * CL by rw [hb]; ring,
        List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
      exact ih (fun x hx => hCL x (List.mem_cons_of_mem b hx)) j' (by simpa using hj)

/-- Length of flattening a list of equal-length lists. -/
theorem length_flatten_const (bs : List (List Bool)) (CL : ℕ)
    (hCL : ∀ b ∈ bs, b.length = CL) : bs.flatten.length = bs.length * CL := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hCL b List.mem_cons_self, ih (fun x hx => hCL x (List.mem_cons_of_mem b hx))]
    ring

/-! ### Amplified language parameters and `NTIME(2 ^ 2 ^ 2 ^ n)` verifier -/

/-- Valid input length predicate for the amplified language in `lemma_3_4`. -/
@[expose] def ampValidLen (c m₀ : ℕ) (z : List Bool) : Bool :=
  decide (z.length ≠ 0) && decide (z.length % (c + 20) = 0) &&
    decide (m₀ ≤ z.length / (c + 20) - 1)

/-- Characterization of `ampValidLen c m₀ z = true`. -/
theorem ampValidLen_eq_true_iff (c m₀ : ℕ) (z : List Bool) :
    ampValidLen c m₀ z = true ↔
      z.length ≠ 0 ∧ z.length % (c + 20) = 0 ∧ m₀ ≤ z.length / (c + 20) - 1 := by
  simp [ampValidLen, Bool.and_eq_true, and_assoc]

/-- Certificate length per truth-table entry at truth-table parameter `m`. -/
@[expose] def ampCertLen (c m : ℕ) : ℕ :=
  2 ^ (2 ^ (2 ^ ((c + 1) * m + 3)))

/-- `2 ^ m * ampCertLen c m` is bounded by `2 ^ (2 ^ (2 ^ ((c + 1) * m + 5)))`. -/
theorem two_pow_mul_ampCertLen_le (c m : ℕ) :
    2 ^ m * ampCertLen c m ≤ 2 ^ (2 ^ (2 ^ ((c + 1) * m + 5))) := by
  dsimp only [ampCertLen]
  have h2m : 2 ^ m ≤ 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3))) := by
    have : m ≤ (c + 1) * m + 3 := by
      have : m ≤ (c + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    exact Nat.pow_le_pow_right (by norm_num)
      (this.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h1 : 2 ^ m * 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3))) ≤
      2 ^ (2 ^ (2 ^ ((c + 1) * m + 3) + 1)) := by
    calc 2 ^ m * 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3)))
        ≤ 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3))) * 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3))) :=
          Nat.mul_le_mul_right _ h2m
      _ = 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3)) + 2 ^ (2 ^ ((c + 1) * m + 3))) :=
          (pow_add _ _ _).symm
      _ = 2 ^ (2 ^ (2 ^ ((c + 1) * m + 3) + 1)) := by
          set E3 := 2 ^ ((c + 1) * m + 3)
          have hpow : 2 ^ E3 + 2 ^ E3 = 2 ^ (E3 + 1) := by rw [pow_succ, mul_two]
          rw [hpow]
  have h2 : 2 ^ ((c + 1) * m + 3) + 1 ≤ 2 ^ ((c + 1) * m + 5) := by
    have : 1 ≤ 2 ^ ((c + 1) * m + 3) := Nat.one_le_two_pow
    have h2a : 2 ^ ((c + 1) * m + 4) =
        2 ^ ((c + 1) * m + 3) + 2 ^ ((c + 1) * m + 3) := by
      rw [pow_succ, mul_two]
    have : 2 ^ ((c + 1) * m + 3) + 1 ≤ 2 ^ ((c + 1) * m + 4) := by omega
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))

/-- Total witness length `2 ^ m + 2 ^ m * ampCertLen c m` on valid input lengths. -/
@[expose] def ampWitLen (c m₀ : ℕ) (z : List Bool) : ℕ :=
  if ampValidLen c m₀ z then
    let m := z.length / (c + 20) - 1
    2 ^ m + 2 ^ m * ampCertLen c m
  else 0

/-- Value of `ampWitLen c m₀ z` on valid inputs. -/
theorem ampWitLen_of_valid {c m₀ : ℕ} {z : List Bool} (hv : ampValidLen c m₀ z = true) :
    ampWitLen c m₀ z =
      2 ^ (z.length / (c + 20) - 1) +
        2 ^ (z.length / (c + 20) - 1) * ampCertLen c (z.length / (c + 20) - 1) := by
  simp [ampWitLen, hv]

/-- Value of `ampWitLen c m₀ z` on invalid inputs. -/
theorem ampWitLen_of_invalid {c m₀ : ℕ} {z : List Bool} (hv : ampValidLen c m₀ z = false) :
    ampWitLen c m₀ z = 0 := by
  simp [ampWitLen, hv]

private def ampM (c : ℕ) (p : List Bool × List Bool) : ℕ := p.1.length / (c + 20) - 1
private def ampK (c : ℕ) (p : List Bool × List Bool) : ℕ := minTwoPow (ampM c p) p.2.length
private def ampCL (c : ℕ) (p : List Bool × List Bool) : ℕ := (p.2.length - ampK c p) / ampK c p
private def ampT (c : ℕ) (p : List Bool × List Bool) : List Bool := p.2.take (ampK c p)

/-- Nondeterministic verifier for `L` (`targetBit = true`) and `Lᶜ` (`targetBit = false`). -/
@[expose] def ampVerifier (c m₀ : ℕ) (V₁ V₀ : List Bool × List Bool → Bool) (targetBit : Bool)
    (p : List Bool × List Bool) : Bool :=
  let z := p.1
  let W := p.2
  let val := ampValidLen c m₀ z
  let m := z.length / (c + 20) - 1
  let K := minTwoPow m W.length
  let CL := (W.length - K) / K
  let T := W.take K
  let bad := (List.range K).filter fun j =>
    let x := bitsOfLexVal m j
    let cert := (W.drop (K + j * CL)).take CL
    !(if T.getD j false then V₁ (x, cert) else V₀ (x, cert))
  let allOk := bad.isEmpty
  let q := leastPrimeGe (16 * K ^ 4)
  let w := Nat.log 2 q + 1
  let bit := rsHadamardBit q w T z
  if targetBit then val && allOk && bit else !val || (allOk && !bit)

/-- On invalid inputs, `ampVerifier` accepts iff `targetBit = false`. -/
theorem ampVerifier_of_invalid {c m₀ : ℕ} {V₁ V₀ : List Bool × List Bool → Bool}
    {targetBit : Bool} {z W : List Bool} (hv : ampValidLen c m₀ z = false) :
    ampVerifier c m₀ V₁ V₀ targetBit (z, W) = !targetBit := by
  cases targetBit <;> simp [ampVerifier, hv]

/-- Evaluation of `ampVerifier` on valid inputs with precomputed `K` and `CL`. -/
theorem ampVerifier_of_valid {c m₀ : ℕ} {V₁ V₀ : List Bool × List Bool → Bool}
    {targetBit : Bool} {z W : List Bool} (hv : ampValidLen c m₀ z = true)
    {K CL : ℕ} (hK : minTwoPow (z.length / (c + 20) - 1) W.length = K)
    (hCL : (W.length - K) / K = CL) :
    let m := z.length / (c + 20) - 1
    let T := W.take K
    let allOk := ((List.range K).filter fun j =>
      !(if T.getD j false then V₁ (bitsOfLexVal m j, (W.drop (K + j * CL)).take CL)
        else V₀ (bitsOfLexVal m j, (W.drop (K + j * CL)).take CL))).isEmpty
    let q := leastPrimeGe (16 * K ^ 4)
    let bit := rsHadamardBit q (Nat.log 2 q + 1) T z
    ampVerifier c m₀ V₁ V₀ targetBit (z, W) =
      if targetBit then allOk && bit else allOk && !bit := by
  subst hK; subst hCL
  cases targetBit <;> simp [ampVerifier, hv]

/-- `ampValidLen` is polynomial-time computable. -/
theorem computableInPolyTime_ampValidLen (c m₀ : ℕ) :
    ComputableInPolyTime (ampValidLen c m₀) encBits encBool := by
  have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary := length_bits
  have hne : ComputableInPolyTime (fun z : List Bool => decide (z.length ≠ 0)) encBits encBool :=
    (unary_lt' (const 0) hlen).of_enc_eq fun z => by
      congr 1; simp [Nat.pos_iff_ne_zero]
  have hmod : ComputableInPolyTime (fun z : List Bool => decide (z.length % (c + 20) = 0))
      encBits encBool :=
    decide_eq' (binary_mod.comp ((unary_to_binary.comp hlen).prod (const (c + 20)))) (const 0)
  have hdiv : ComputableInPolyTime (fun z : List Bool => z.length / (c + 20) - 1)
      encBits encUnary :=
    unary_sub' (computableInPolyTime_unaryDiv.comp (hlen.prod (const (c + 20)))) (const 1)
  have hge : ComputableInPolyTime (fun z : List Bool => decide (m₀ ≤ z.length / (c + 20) - 1))
      encBits encBool :=
    unary_le' (const m₀) hdiv
  unfold ampValidLen
  fun_prop

private lemma computableInPolyTime_ampParams (c : ℕ) :
    ComputableInPolyTime (ampM c) (encPair encBits encBits) encUnary ∧
    ComputableInPolyTime (ampK c) (encPair encBits encBits) encUnary ∧
    ComputableInPolyTime (ampCL c) (encPair encBits encBits) encUnary ∧
    ComputableInPolyTime (ampT c) (encPair encBits encBits) encBits := by
  let encP := encPair encBits encBits
  have hz : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
    fst encBits encBits
  have hW : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
    snd encBits encBits
  have hm : ComputableInPolyTime (ampM c) encP encUnary :=
    unary_sub'
      (((length_bits.comp hz).prod (const (c + 20))).trans computableInPolyTime_unaryDiv) (const 1)
  have hK : ComputableInPolyTime (ampK c) encP encUnary :=
    (hm.prod (length_bits.comp hW)).trans computableInPolyTime_minTwoPow
  have hCL : ComputableInPolyTime (ampCL c) encP encUnary :=
    ((unary_sub' (length_bits.comp hW) hK).prod hK).trans computableInPolyTime_unaryDiv
  have hT : ComputableInPolyTime (ampT c) encP encBits := bitsTakeWithInput hW hK
  exact ⟨hm, hK, hCL, hT⟩

private lemma computableInPolyTime_ampBad (c : ℕ) {V₁ V₀ : List Bool × List Bool → Bool}
    (hV₁ : ComputableInPolyTime V₁ (encPair encBits encBits) encBool)
    (hV₀ : ComputableInPolyTime V₀ (encPair encBits encBits) encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (List.range (ampK c p)).filter fun j =>
          !(if (ampT c p).getD j false then
              V₁ (bitsOfLexVal (ampM c p) j,
                (p.2.drop (ampK c p + j * ampCL c p)).take (ampCL c p))
            else
              V₀ (bitsOfLexVal (ampM c p) j,
                (p.2.drop (ampK c p + j * ampCL c p)).take (ampCL c p))))
      (encPair encBits encBits) (encList encUnary) := by
  let encP := encPair encBits encBits
  let encQ := encPair encP encUnary
  obtain ⟨hm, hK, hCL, hT⟩ := computableInPolyTime_ampParams c
  have hp : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1) encQ encP :=
    fst encP encUnary
  have hj : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2) encQ encUnary :=
    snd encP encUnary
  have hW : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2) encQ encBits :=
    hp.trans (snd encBits encBits)
  have hx : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => bitsOfLexVal (ampM c q.1) q.2) encQ encBits :=
    ((hp.trans hm).prod (hj.trans unary_to_binary)).trans computableInPolyTime_bitsOfLexVal
  have hoff : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => ampK c q.1 + q.2 * ampCL c q.1) encQ encUnary :=
    unary_add' (hp.trans hK) (unary_mul' hj (hp.trans hCL))
  have hcert : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        (q.1.2.drop (ampK c q.1 + q.2 * ampCL c q.1)).take (ampCL c q.1)) encQ encBits :=
    bitsTakeWithInput (bitsDropWithInput hW hoff) (hp.trans hCL)
  have htbit : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => (ampT c q.1).getD q.2 false) encQ encBool :=
    bitsGetDWithInput (hp.trans hT) hj false
  have hpair := hx.prod hcert
  have hv1 := hpair.trans hV₁
  have hv0 := hpair.trans hV₀
  have hchk :=
    (ComputableInPolyTime.ite htbit hv1 hv0).trans (of_finite (encOut := encBool) Bool.not)
  have hfilt := filterWithInput
    (test := fun (p : List Bool × List Bool) (j : ℕ) =>
      !(if (ampT c p).getD j false then
          V₁ (bitsOfLexVal (ampM c p) j, (p.2.drop (ampK c p + j * ampCL c p)).take (ampCL c p))
        else
          V₀ (bitsOfLexVal (ampM c p) j, (p.2.drop (ampK c p + j * ampCL c p)).take (ampCL c p))))
    (unary_range' hK) hchk
  exact hfilt

/-- `ampVerifier` is polynomial-time computable in `(z, W)`. -/
theorem computableInPolyTime_ampVerifier (c m₀ : ℕ)
    {V₁ V₀ : List Bool × List Bool → Bool}
    (hV₁ : ComputableInPolyTime V₁ (encPair encBits encBits) encBool)
    (hV₀ : ComputableInPolyTime V₀ (encPair encBits encBits) encBool)
    (targetBit : Bool) :
    ComputableInPolyTime (ampVerifier c m₀ V₁ V₀ targetBit)
      (encPair encBits encBits) encBool := by
  let encP := encPair encBits encBits
  obtain ⟨_, hK, _, hT⟩ := computableInPolyTime_ampParams c
  have hz : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
    fst encBits encBits
  have hval := hz.trans (computableInPolyTime_ampValidLen c m₀)
  have hallOk := (computableInPolyTime_ampBad c hV₁ hV₀).trans (listIsEmpty' encUnary)
  have h16K4 := unary_mul' (const 16) (hK.trans (unary_pow 4))
  have hqU := h16K4.trans computableInPolyTime_leastPrimeGe
  have hw := unary_add' (hqU.trans unary_log_two) (const 1)
  have hbit := (((hqU.trans unary_to_binary).prod hw).prod (hT.prod hz)).trans
    computableInPolyTime_rsHadamardBit
  let comb : Bool × Bool × Bool → Bool :=
    fun b => if targetBit then b.1 && b.2.1 && b.2.2 else !b.1 || (b.2.1 && !b.2.2)
  have hres := (hval.prod (hallOk.prod hbit)).trans (of_finite (encOut := encBool) comb)
  exact hres.of_enc_eq fun _ => rfl

private lemma mul_two_pow_le_two_pow_double (k : ℕ) : (k + 1) * 2 ^ k ≤ 2 ^ (2 * k + 1) := by
  have hk : k + 1 ≤ 2 ^ (k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, mul_two]; omega
  calc (k + 1) * 2 ^ k ≤ 2 ^ (k + 1) * 2 ^ k := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

/-- `ampWitLen` is computable in `O((2 ^ 2 ^ 2 ^ ((c + 1) * m + 5) + |z| + 1) ^ D)` time and
space. -/
theorem exists_computableInO_ampWitLen (c m₀ : ℕ) :
    ∃ (C D : ℕ),
      ComputableInO (ampWitLen c m₀) encBits encUnary
        (fun z =>
          C * (2 ^ (2 ^ (2 ^ ((c + 1) * (z.length / (c + 20) - 1) + 5))) + z.length + 1) ^ D)
        (fun z =>
          C * (2 ^ (2 ^ (2 ^ ((c + 1) * (z.length / (c + 20) - 1) + 5))) + z.length + 1) ^ D) := by
  have hm_poly : ComputableInPolyTime (fun z : List Bool => z.length / (c + 20) - 1)
      encBits encUnary :=
    unary_sub' ((length_bits.prod (const (c + 20))).trans computableInPolyTime_unaryDiv) (const 1)
  have he_poly : ComputableInPolyTime
      (fun z : List Bool => (c + 1) * (z.length / (c + 20) - 1) + 3) encBits encUnary :=
    unary_add' (unary_mul' (const (c + 1)) hm_poly) (const 3)
  obtain ⟨Tm, Sm, hTm, hSm, hmO⟩ := hm_poly.exists_computableInO
  obtain ⟨Te, Se, hTe, hSe, heO⟩ := he_poly.exists_computableInO
  obtain ⟨Tv, Sv, hTv, hSv, hvO⟩ := (computableInPolyTime_ampValidLen c m₀).exists_computableInO
  have h2mO := ComputableInO.unary_two_pow.comp hmO
  have hcert1 := ComputableInO.unary_two_pow.comp heO
  have hcert2 := ComputableInO.unary_two_pow.comp hcert1
  have hcert3 := ComputableInO.unary_two_pow.comp hcert2
  let combFn : Bool × ℕ × ℕ → ℕ := fun p => if p.1 then p.2.1 + p.2.1 * p.2.2 else 0
  have hcomb_poly : ComputableInPolyTime combFn (encPair encBool (encPair encUnary encUnary))
      encUnary := by
    let encC := encPair encBool (encPair encUnary encUnary)
    have hb : ComputableInPolyTime (fun p : Bool × ℕ × ℕ => p.1) encC encBool := fst _ _
    have h1 : ComputableInPolyTime (fun p : Bool × ℕ × ℕ => p.2.1) encC encUnary :=
      (snd _ _).trans (fst encUnary encUnary)
    have h2 : ComputableInPolyTime (fun p : Bool × ℕ × ℕ => p.2.2) encC encUnary :=
      (snd _ _).trans (snd encUnary encUnary)
    exact ite_decide hb (unary_add' h1 (unary_mul' h1 h2)) (const 0)
  obtain ⟨Tc, Sc, hTc, hSc, hcombO⟩ := hcomb_poly.exists_computableInO
  have hfull := hcombO.comp (hvO.prod (h2mO.prod hcert3))
  obtain ⟨cm, dm, hcm⟩ := hTm.exists_le
  obtain ⟨cm', dm', hcm'⟩ := hSm.exists_le
  obtain ⟨ce, de, hce⟩ := hTe.exists_le
  obtain ⟨ce', de', hce'⟩ := hSe.exists_le
  obtain ⟨cv, dv, hcv⟩ := hTv.exists_le
  obtain ⟨cv', dv', hcv'⟩ := hSv.exists_le
  obtain ⟨cc, dc, hcc⟩ := hTc.exists_le
  obtain ⟨cc', dc', hcc'⟩ := hSc.exists_le
  let D : ℕ := max (max (max dm dm') (max de de')) (max (max dv dv') (max dc dc')) + 2
  let C : ℕ := 64 * (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D + 64
  refine ⟨C, D, hfull.mono_le (fun z => ?_) (fun z => ?_)⟩
  · set m := z.length / (c + 20) - 1
    set E := (c + 1) * m + 3
    set U := 2 ^ (2 ^ (2 ^ (E + 2)))
    set B := U + z.length + 1
    have hU_ge1 : 1 ≤ U := Nat.one_le_two_pow
    have hB_ge1 : 1 ≤ B := by omega
    have hm_le_E : m ≤ E := by
      have : m ≤ (c + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      dsimp [E]; omega
    have h2m_le : 2 ^ m ≤ U :=
      Nat.pow_le_pow_right (by norm_num)
        ((by omega : m ≤ E + 2).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hE_dbl_le : 2 * E + 1 ≤ 2 ^ (E + 2) := by
      have h1 : E ≤ 2 ^ E := Nat.lt_two_pow_self.le
      have h2 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      have h3 : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
      omega
    have hm_step : (m + 1) * 2 ^ m ≤ U := by
      have h1 := mul_two_pow_le_two_pow_double m
      have h2 : 2 * m + 1 ≤ 2 ^ (2 ^ (E + 2)) :=
        (by omega : 2 * m + 1 ≤ 2 * E + 1).trans (hE_dbl_le.trans Nat.lt_two_pow_self.le)
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
    have hE_step1 : (E + 1) * 2 ^ E ≤ U :=
      (mul_two_pow_le_two_pow_double E).trans
        (Nat.pow_le_pow_right (by norm_num) (hE_dbl_le.trans Nat.lt_two_pow_self.le))
    have hE_step2 : (2 ^ E + 1) * 2 ^ (2 ^ E) ≤ U := by
      have h1 := mul_two_pow_le_two_pow_double (2 ^ E)
      have h2 : 2 * 2 ^ E + 1 ≤ 2 ^ (E + 2) := by
        have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
        have : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
        omega
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (h2.trans Nat.lt_two_pow_self.le))
    have hE_step3 : (2 ^ (2 ^ E) + 1) * 2 ^ (2 ^ (2 ^ E)) ≤ U := by
      have h1 := mul_two_pow_le_two_pow_double (2 ^ (2 ^ E))
      have h2 : 2 * 2 ^ (2 ^ E) + 1 ≤ 2 ^ (2 ^ E + 2) := by
        have : 1 ≤ 2 ^ (2 ^ E) := Nat.one_le_two_pow
        have : 2 ^ (2 ^ E + 2) = 4 * 2 ^ (2 ^ E) := by rw [pow_add]; ring
        omega
      have h3 : 2 ^ E + 2 ≤ 2 ^ (E + 2) := by
        have : 2 ≤ 2 ^ E := by
          have : 1 ≤ E := by dsimp [E]; omega
          exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) this)
        have : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
        omega
      exact h1.trans (Nat.pow_le_pow_right (by norm_num)
        (h2.trans (Nat.pow_le_pow_right (by norm_num) h3)))
    have hcert_le : 2 ^ (2 ^ (2 ^ E)) ≤ U := tower3_mono (by omega)
    have hlen_arg : (encPair encBool (encPair encUnary encUnary)
        (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E)))).length + 1 ≤ 8 * B := by
      simp only [length_encPair, encBool_apply, encUnary_apply, List.length_singleton,
        List.length_replicate]
      omega
    have hBD : ∀ (a deg : ℕ), a ≤ cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4 → deg ≤ D →
        a * (z.length + 1) ^ deg ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D := by
      intro a deg ha hdeg
      calc a * (z.length + 1) ^ deg
          ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ deg :=
            Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega) deg)
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_ge1 hdeg)
    have hv_le := (hcv z).trans (hBD cv dv (by omega) (by dsimp [D]; omega))
    have hm_le := (hcm z).trans (hBD cm dm (by omega) (by dsimp [D]; omega))
    have he_le := (hce z).trans (hBD ce de (by omega) (by dsimp [D]; omega))
    have hc_le : Tc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E))) ≤
        (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D := by
      calc Tc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E)))
          ≤ cc * (8 * B) ^ dc :=
            (hcc _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_arg dc))
        _ ≤ cc * (16 * B) ^ D := by
            refine Nat.mul_le_mul_left _ ?_
            calc (8 * B) ^ dc ≤ (16 * B) ^ dc := Nat.pow_le_pow_left (by omega) dc
              _ ≤ (16 * B) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
        _ = cc * 16 ^ D * B ^ D := by rw [mul_pow, mul_assoc]
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hU_le_BD : U ≤ B ^ D := (by omega : U ≤ B).trans (Nat.le_self_pow (by dsimp [D]; omega) B)
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by norm_num)
    have hK_ge : (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D ≤
        (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D := by
      calc (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D
          = (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 1 * B ^ D := by ring
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_pos)
    have hC_bound : 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D) +
        8 * B ^ D ≤ C * B ^ D := by
      have h1 : 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D) + 8 ≤ C := by
        dsimp [C]; nlinarith
      calc 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D) + 8 * B ^ D
          = (8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D) + 8) * B ^ D := by ring
        _ ≤ C * B ^ D := Nat.mul_le_mul_right _ h1
    change Tv z + (Tm z + (m + 1) * 2 ^ m +
        (Te z + (E + 1) * 2 ^ E + (2 ^ E + 1) * 2 ^ (2 ^ E) +
          (2 ^ (2 ^ E) + 1) * 2 ^ (2 ^ (2 ^ E)))) +
        Tc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E))) ≤ C * B ^ D
    omega
  · set m := z.length / (c + 20) - 1
    set E := (c + 1) * m + 3
    set U := 2 ^ (2 ^ (2 ^ (E + 2)))
    set B := U + z.length + 1
    have hU_ge1 : 1 ≤ U := Nat.one_le_two_pow
    have hB_ge1 : 1 ≤ B := by omega
    have hm_le_E : m ≤ E := by
      have : m ≤ (c + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      dsimp [E]; omega
    have h2m_le : 2 ^ m ≤ U :=
      Nat.pow_le_pow_right (by norm_num)
        ((by omega : m ≤ E + 2).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hE1 : 2 ^ E ≤ U := Nat.pow_le_pow_right (by norm_num)
      ((by omega : E ≤ E + 2).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    have hE2 : 2 ^ (2 ^ E) ≤ U := Nat.pow_le_pow_right (by norm_num)
      ((Nat.pow_le_pow_right (by norm_num) (by omega : E ≤ E + 2)).trans Nat.lt_two_pow_self.le)
    have hE3 : 2 ^ (2 ^ (2 ^ E)) ≤ U := tower3_mono (by omega)
    have hlen_arg : (encPair encBool (encPair encUnary encUnary)
        (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E)))).length + 1 ≤ 8 * B := by
      simp only [length_encPair, encBool_apply, encUnary_apply, List.length_singleton,
        List.length_replicate]
      omega
    have hBD : ∀ (a deg : ℕ), a ≤ cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4 → deg ≤ D →
        a * (z.length + 1) ^ deg ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D := by
      intro a deg ha hdeg
      calc a * (z.length + 1) ^ deg
          ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ deg :=
            Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega) deg)
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_ge1 hdeg)
    have hv_le := (hcv' z).trans (hBD cv' dv' (by omega) (by dsimp [D]; omega))
    have hm_le := (hcm' z).trans (hBD cm' dm' (by omega) (by dsimp [D]; omega))
    have he_le := (hce' z).trans (hBD ce' de' (by omega) (by dsimp [D]; omega))
    have hc_le : Sc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E))) ≤
        (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D := by
      calc Sc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E)))
          ≤ cc' * (8 * B) ^ dc' :=
            (hcc' _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_arg dc'))
        _ ≤ cc' * (16 * B) ^ D := by
            refine Nat.mul_le_mul_left _ ?_
            calc (8 * B) ^ dc' ≤ (16 * B) ^ dc' := Nat.pow_le_pow_left (by omega) dc'
              _ ≤ (16 * B) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
        _ = cc' * 16 ^ D * B ^ D := by rw [mul_pow, mul_assoc]
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hU_le_BD : U ≤ B ^ D := (by omega : U ≤ B).trans (Nat.le_self_pow (by dsimp [D]; omega) B)
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by norm_num)
    have hK_ge : (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D ≤
        (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D := by
      calc (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * B ^ D
          = (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 1 * B ^ D := by ring
        _ ≤ (cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_pos)
    have hC_bound : 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D) +
        8 * B ^ D ≤ C * B ^ D := by
      have h1 : 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D) + 8 ≤ C := by
        dsimp [C]; nlinarith
      calc 8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D * B ^ D) + 8 * B ^ D
          = (8 * ((cm + cm' + ce + ce' + cv + cv' + cc + cc' + 4) * 16 ^ D) + 8) * B ^ D := by ring
        _ ≤ C * B ^ D := Nat.mul_le_mul_right _ h1
    change Sv z + (Sm z + 2 ^ m + (Se z + 2 ^ E + 2 ^ (2 ^ E) + 2 ^ (2 ^ (2 ^ E)))) +
        Sc (ampValidLen c m₀ z, 2 ^ m, 2 ^ (2 ^ (2 ^ E))) ≤ C * B ^ D
    omega

/-- Eventually `C * (2 ^ 2 ^ 2 ^ ((c + 1) * (n / (c + 20) - 1) + 5) + n + 1) ^ D ≤ 2 ^ 2 ^ 2 ^ n`.
-/
theorem eventually_amp_bound_le_tower3 (c C D : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * (2 ^ (2 ^ (2 ^ ((c + 1) * (n / (c + 20) - 1) + 5))) + n + 1) ^ D ≤ 2 ^ (2 ^ (2 ^ n)) := by
  set Lc := Nat.log 2 (C + 2)
  set N₀ : ℕ := (Lc + 4 * D + 20) * (c + 20)
  refine eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
  set E := (c + 1) * (n / (c + 20) - 1) + 5
  have hdiv_ge : 20 ≤ n / (c + 20) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact (Nat.mul_le_mul_right (c + 20) (by omega : 20 ≤ Lc + 4 * D + 20)).trans hn
  have hE_gap : E + 4 ≤ n := by
    have hq : (c + 20) * (n / (c + 20)) ≤ n := Nat.mul_div_le n (c + 20)
    have h1 : (c + 1) * (n / (c + 20)) + 19 * (n / (c + 20)) = (c + 20) * (n / (c + 20)) := by ring
    have h2 : (c + 1) * (n / (c + 20) - 1) ≤ (c + 1) * (n / (c + 20)) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    dsimp [E]; omega
  have hn_le_tower : n + 1 ≤ 2 ^ (2 ^ (2 ^ (E + 1))) := by
    have hstep1 : n ≤ (c + 20) * (n / (c + 20) + 1) := by
      have := Nat.lt_mul_div_succ n (by omega : 0 < c + 20)
      omega
    have h1 : n + 1 ≤ 2 ^ (2 ^ (E + 1)) := by
      have h2 : c + 20 ≤ 2 ^ (E + 1) := by
        have hce : c + 1 ≤ E := by
          have : 1 ≤ n / (c + 20) - 1 := by omega
          calc c + 1 = (c + 1) * 1 := (mul_one _).symm
            _ ≤ (c + 1) * (n / (c + 20) - 1) := Nat.mul_le_mul_left _ this
            _ ≤ E := Nat.le_add_right _ _
        have : 20 ≤ 2 ^ 5 := by norm_num
        have hpow : 2 ^ 5 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega)
        have hlt : c + 1 ≤ 2 ^ E := hce.trans Nat.lt_two_pow_self.le
        rw [pow_succ, mul_two]; omega
      have h3 : n / (c + 20) + 1 ≤ 2 ^ (E + 1) := by
        have : n / (c + 20) + 1 ≤ E + 1 := by
          have : 1 ≤ c + 1 := by omega
          have : n / (c + 20) - 1 ≤ (c + 1) * (n / (c + 20) - 1) :=
            Nat.le_mul_of_pos_left _ this
          dsimp [E]; omega
        exact this.trans Nat.lt_two_pow_self.le
      have hprod : (c + 20) * (n / (c + 20) + 1) + 1 ≤ 2 ^ (2 ^ (E + 1)) := by
        have hmul : (c + 20) * (n / (c + 20) + 1) ≤ 2 ^ (E + 1) * 2 ^ (E + 1) :=
          Nat.mul_le_mul h2 h3
        rw [← pow_add] at hmul
        have hE6 : 6 ≤ E + 1 := by dsimp [E]; omega
        have h2E : (E + 1) + (E + 1) + 1 ≤ 2 ^ (E + 1) := by
          have hsub : ∀ k ≥ 6, 2 * k + 1 ≤ 2 ^ k := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ k hk ih => rw [pow_succ, mul_two]; omega
          have := hsub (E + 1) hE6; omega
        have hpos : 1 ≤ 2 ^ ((E + 1) + (E + 1)) := Nat.one_le_two_pow
        calc (c + 20) * (n / (c + 20) + 1) + 1
            ≤ 2 ^ ((E + 1) + (E + 1)) + 2 ^ ((E + 1) + (E + 1)) := by omega
          _ = 2 ^ ((E + 1) + (E + 1) + 1) := by rw [pow_succ, mul_two]
          _ ≤ 2 ^ (2 ^ (E + 1)) := Nat.pow_le_pow_right (by norm_num) h2E
      omega
    exact h1.trans Nat.lt_two_pow_self.le
  have hbase : 2 ^ (2 ^ (2 ^ E)) + n + 1 ≤ 2 * 2 ^ (2 ^ (2 ^ (E + 1))) := by
    have h1 : 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (E + 1))) := tower3_mono (by omega)
    omega
  have hC_pow : C ≤ 2 ^ (Lc + 1) :=
    (by omega : C ≤ C + 2).trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hstep : C * (2 ^ (2 ^ (2 ^ E)) + n + 1) ^ D ≤
      2 ^ (Lc + 1 + D + D * 2 ^ (2 ^ (E + 1))) := by
    calc C * (2 ^ (2 ^ (2 ^ E)) + n + 1) ^ D
        ≤ 2 ^ (Lc + 1) * (2 * 2 ^ (2 ^ (2 ^ (E + 1)))) ^ D :=
          Nat.mul_le_mul hC_pow (Nat.pow_le_pow_left hbase D)
      _ = 2 ^ (Lc + 1 + D + D * 2 ^ (2 ^ (E + 1))) := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ (2 ^ (E + 1))) D, ← pow_add, ← pow_add]
          congr 1; omega
  have hexp : Lc + 1 + D + D * 2 ^ (2 ^ (E + 1)) ≤ 2 ^ (2 ^ n) := by
    have h1 : Lc + 1 + D + D ≤ n := by
      have : Lc + 4 * D + 20 ≤ N₀ :=
        Nat.le_mul_of_pos_right _ (by omega : 0 < c + 20)
      omega
    have hpos : 1 ≤ 2 ^ (2 ^ (E + 1)) := Nat.one_le_two_pow
    have h2 : Lc + 1 + D + D * 2 ^ (2 ^ (E + 1)) ≤ n * 2 ^ (2 ^ (E + 1)) := by
      have : Lc + 1 + D ≤ (Lc + 1 + D) * 2 ^ (2 ^ (E + 1)) := Nat.le_mul_of_pos_right _ hpos
      calc Lc + 1 + D + D * 2 ^ (2 ^ (E + 1))
          ≤ (Lc + 1 + D) * 2 ^ (2 ^ (E + 1)) + D * 2 ^ (2 ^ (E + 1)) :=
            Nat.add_le_add_right this _
        _ = (Lc + 1 + D + D) * 2 ^ (2 ^ (E + 1)) := by ring
        _ ≤ n * 2 ^ (2 ^ (E + 1)) := Nat.mul_le_mul_right _ h1
    have h3 : n ≤ 2 ^ (2 ^ (n - 2)) := by
      have hn_lt : n ≤ 2 ^ (n - 2) := by
        have hsub : ∀ k ≥ 6, k ≤ 2 ^ (k - 2) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, mul_two]
            omega
        have hn20 : 20 ≤ n := by
          have : 20 ≤ N₀ :=
            (Nat.mul_le_mul (by omega : 20 ≤ Lc + 4 * D + 20) (by omega : 1 ≤ c + 20)).trans'
              (by omega)
          omega
        exact hsub n (by omega)
      exact hn_lt.trans Nat.lt_two_pow_self.le
    have h4 : 2 ^ (2 ^ (E + 1)) ≤ 2 ^ (2 ^ (n - 2)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc Lc + 1 + D + D * 2 ^ (2 ^ (E + 1))
        ≤ n * 2 ^ (2 ^ (E + 1)) := h2
      _ ≤ 2 ^ (2 ^ (n - 2)) * 2 ^ (2 ^ (n - 2)) := Nat.mul_le_mul h3 h4
      _ = 2 ^ (2 ^ (n - 2) + 2 ^ (n - 2)) := (pow_add _ _ _).symm
      _ = 2 ^ (2 ^ (n - 2 + 1)) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact hstep.trans (Nat.pow_le_pow_right (by norm_num) hexp)

/-! ### List-decoding `EEE/log` simulation helpers for `lemma_3_4` -/

/-- Decoder for advice triples `(isLarge, (advOrTruthTable, candidateIndex))`. -/
@[expose] def decodeAdvDec : Decoder (encPair encBool (encPair encBits encNat)) :=
  Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.nat)

private def ampDecMCap (q : (List Bool × List Bool) × ℕ) : ℕ :=
  min q.1.2.length (Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)))

private def ampDecK (q : (List Bool × List Bool) × ℕ) : ℕ :=
  minTwoPow (ampDecMCap q) (Nat.log 2 q.2)

private def ampDecNCap (C_step : ℕ) (q : (List Bool × List Bool) × ℕ) : ℕ :=
  min (C_step * (ampDecMCap q + 1)) (Nat.log 2 q.2)

private def ampDecCut (C_step c_g : ℕ) (q : (List Bool × List Bool) × ℕ) : ℕ :=
  min (2 * (decodeAdvDec.decode q.1.1).2.1.length + 1 + ampDecNCap C_step q)
    (Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)) / (c_g + 1))

private def ampDecGVals (C_step c_g : ℕ) (gRaw : List Bool → Bool)
    (q : (List Bool × List Bool) × ℕ) : List Bool :=
  (BitString.enumList (ampDecNCap C_step q)).map fun z =>
    gRaw ((encPair encBits encBits ((decodeAdvDec.decode q.1.1).2.1, z)).take
      (ampDecCut C_step c_g q))

private def ampDecGood (C_step c_g : ℕ) (gRaw : List Bool → Bool)
    (q : (List Bool × List Bool) × ℕ) : List (List Bool) :=
  let zs := BitString.enumList (ampDecNCap C_step q)
  let gVals := ampDecGVals C_step c_g gRaw q
  let qPrime := leastPrimeGe (16 * (ampDecK q) ^ 4)
  let wBits := Nat.log 2 qPrime + 1
  (BitString.enumList (ampDecK q)).filter fun T =>
    let ag := ((List.range zs.length).filter fun i =>
      decide (rsHadamardBit qPrime wBits T (zs.getD i []) = gVals.getD i false)).length
    decide (zs.length * (ampDecNCap C_step q + 2) ≤ 2 * ampDecNCap C_step q * ag)

/-- Padded brute-force Johnson list-decoding simulator for `lemma_3_4`. -/
@[expose] def ampDecodePad (C_step c_g : ℕ) (gRaw : List Bool → Bool)
    (q : (List Bool × List Bool) × ℕ) : Bool :=
  let a := q.1.1
  let x := q.1.2
  let P := q.2
  let d := decodeAdvDec.decode a
  if !d.1 then d.2.1.getD (lexVal x) false
  else
    let advN := d.2.1
    let idx := d.2.2
    let mCap := min x.length (Nat.log 2 (Nat.log 2 (Nat.log 2 P)))
    let K := minTwoPow mCap (Nat.log 2 P)
    let nCap := min (C_step * (mCap + 1)) (Nat.log 2 P)
    let cutLen := min (2 * advN.length + 1 + nCap)
      (Nat.log 2 (Nat.log 2 (Nat.log 2 P)) / (c_g + 1))
    let zs := BitString.enumList nCap
    let gVals := zs.map fun z => gRaw ((encPair encBits encBits (advN, z)).take cutLen)
    let qPrime := leastPrimeGe (16 * K ^ 4)
    let wBits := Nat.log 2 qPrime + 1
    let cands := BitString.enumList K
    let good := cands.filter fun T =>
      let ag := ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit qPrime wBits T (zs.getD i []) = gVals.getD i false)).length
      decide (zs.length * (nCap + 2) ≤ 2 * nCap * ag)
    let Tsel := good.getD (min idx good.length) []
    Tsel.getD (min (lexVal x) Tsel.length) false

/-- Direct-table branch of `ampDecodePad` when `decodeAdvDec.decode a = (false, (tbl, idx))`. -/
theorem ampDecodePad_of_decode_false {C_step c_g : ℕ} {gRaw : List Bool → Bool}
    {a x tbl : List Bool} {idx P : ℕ} (hdec : decodeAdvDec.decode a = (false, (tbl, idx))) :
    ampDecodePad C_step c_g gRaw ((a, x), P) = tbl.getD (lexVal x) false := by
  simp [ampDecodePad, hdec]

/-- List-decoding branch of `ampDecodePad` when `decodeAdvDec.decode a = (true, (advN, idx))`
and the padding `P` realizes exact parameters `(m, K, n, cutLen)`. -/
theorem ampDecodePad_of_decode_true {C_step c_g : ℕ} {gRaw : List Bool → Bool}
    {a x advN : List Bool} {idx P m K n cutLen : ℕ}
    (hdec : decodeAdvDec.decode a = (true, (advN, idx)))
    (hm : min x.length (Nat.log 2 (Nat.log 2 (Nat.log 2 P))) = m)
    (hK : minTwoPow m (Nat.log 2 P) = K)
    (hn : min (C_step * (m + 1)) (Nat.log 2 P) = n)
    (hcut : min (2 * advN.length + 1 + n)
      (Nat.log 2 (Nat.log 2 (Nat.log 2 P)) / (c_g + 1)) = cutLen) :
    let zs := BitString.enumList n
    let gVals := zs.map fun z => gRaw ((encPair encBits encBits (advN, z)).take cutLen)
    let qPrime := leastPrimeGe (16 * K ^ 4)
    let wBits := Nat.log 2 qPrime + 1
    let good := (BitString.enumList K).filter fun T =>
      let ag := ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit qPrime wBits T (zs.getD i []) = gVals.getD i false)).length
      decide (zs.length * (n + 2) ≤ 2 * n * ag)
    let Tsel := good.getD (min idx good.length) []
    ampDecodePad C_step c_g gRaw ((a, x), P) =
      Tsel.getD (min (lexVal x) Tsel.length) false := by
  subst hm; subst hK; subst hn; subst hcut
  simp [ampDecodePad, hdec]

private lemma computableInPolyTime_ampDecParams (C_step c_g : ℕ) :
    ComputableInPolyTime ampDecMCap (encPair (encPair encBits encBits) encUnary) encUnary ∧
    ComputableInPolyTime ampDecK (encPair (encPair encBits encBits) encUnary) encUnary ∧
    ComputableInPolyTime (ampDecNCap C_step) (encPair (encPair encBits encBits) encUnary) encUnary ∧
    ComputableInPolyTime (ampDecCut C_step c_g)
      (encPair (encPair encBits encBits) encUnary) encUnary := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have ha : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1) encIn encBits :=
    (fst _ _).trans (fst encBits encBits)
  have hx : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2) encIn encBits :=
    (fst _ _).trans (snd encBits encBits)
  have hP : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2) encIn encUnary :=
    snd _ _
  have hadvN : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => (decodeAdvDec.decode q.1.1).2.1) encIn encBits :=
    ((ha.trans decodeAdvDec.computableInPolyTime).trans (snd encBool _)).trans (fst encBits encNat)
  have hlogP := hP.trans unary_log_two
  have hlog3P := (hlogP.trans unary_log_two).trans unary_log_two
  have hmCap : ComputableInPolyTime ampDecMCap encIn encUnary :=
    ((hx.trans length_bits).prod hlog3P).trans unary_min
  have hK : ComputableInPolyTime ampDecK encIn encUnary :=
    (hmCap.prod hlogP).trans computableInPolyTime_minTwoPow
  have hnCap : ComputableInPolyTime (ampDecNCap C_step) encIn encUnary :=
    ((unary_mul' (const C_step) (unary_add' hmCap (const 1))).prod hlogP).trans unary_min
  have hcut : ComputableInPolyTime (ampDecCut C_step c_g) encIn encUnary :=
    ((unary_add' (unary_add' (unary_mul' (const 2) (hadvN.trans length_bits)) (const 1)) hnCap).prod
      ((hlog3P.prod (const (c_g + 1))).trans computableInPolyTime_unaryDiv)).trans unary_min
  exact ⟨hmCap, hK, hnCap, hcut⟩

private lemma computableInPolyTime_ampDecGVals (C_step c_g : ℕ) {gRaw : List Bool → Bool}
    (hgRaw : ComputableInO gRaw encBits encBool
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))) :
    ComputableInPolyTime (ampDecGVals C_step c_g gRaw)
      (encPair (encPair encBits encBits) encUnary) (encList encBool) := by
  let encIn := encPair (encPair encBits encBits) encUnary
  obtain ⟨_, _, hnCap, hcut⟩ := computableInPolyTime_ampDecParams C_step c_g
  have ha : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1) encIn encBits :=
    (fst _ _).trans (fst encBits encBits)
  have hP : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2) encIn encUnary :=
    snd _ _
  have hadvN : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => (decodeAdvDec.decode q.1.1).2.1) encIn encBits :=
    ((ha.trans decodeAdvDec.computableInPolyTime).trans (snd encBool _)).trans (fst encBits encNat)
  have h2log (q : (List Bool × List Bool) × ℕ) : 2 ^ Nat.log 2 q.2 ≤ q.2 + 1 := by
    rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hlenP : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 4 * (q.2 + 1)) :=
    (PolyBounded.const 4).mul (hP.polyBounded.add (.const 1))
  have hpowN : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 2 ^ ampDecNCap C_step q) :=
    hlenP.mono fun q =>
      ((Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)).trans (h2log q)).trans (by omega)
  have hpowCut : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 2 ^ (2 ^ (2 ^ ((c_g + 1) * ampDecCut C_step c_g q)))) := by
    refine hlenP.mono fun q => ?_
    set cut := ampDecCut C_step c_g q
    have hmul : (c_g + 1) * cut ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)) :=
      (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)).trans (Nat.mul_div_le _ _)
    rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
    · have : Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)) = 0 := by simp [h0]
      have hzero : (c_g + 1) * cut = 0 := by omega
      rw [hzero]; norm_num
    · rcases Nat.eq_zero_or_pos (Nat.log 2 q.2) with h1' | h1pos
      · have : Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)) = 0 := by rw [h1']; simp
        have hzero : (c_g + 1) * cut = 0 := by omega
        rw [hzero]; norm_num
      · rcases Nat.eq_zero_or_pos (Nat.log 2 (Nat.log 2 q.2)) with h2' | h2pos
        · have : Nat.log 2 (Nat.log 2 (Nat.log 2 q.2)) = 0 := by rw [h2']; simp
          have hzero : (c_g + 1) * cut = 0 := by omega
          rw [hzero]; norm_num
        · have hs1 : 2 ^ ((c_g + 1) * cut) ≤ Nat.log 2 (Nat.log 2 q.2) :=
            (Nat.pow_le_pow_right (by norm_num) hmul).trans (Nat.pow_log_le_self 2 h2pos.ne')
          have hs2 : 2 ^ (2 ^ ((c_g + 1) * cut)) ≤ Nat.log 2 q.2 :=
            (Nat.pow_le_pow_right (by norm_num) hs1).trans (Nat.pow_log_le_self 2 h1pos.ne')
          have hs3 : 2 ^ (2 ^ (2 ^ ((c_g + 1) * cut))) ≤ q.2 :=
            (Nat.pow_le_pow_right (by norm_num) hs2).trans (Nat.pow_log_le_self 2 hpos.ne')
          omega
  have hzs := bitsEnumList_of_polyBounded hnCap hpowN
  have htakeG := ComputableInO.computableInPolyTime_take
    (T := fun n => 2 ^ (2 ^ (2 ^ ((c_g + 1) * n))))
    (fun _ _ hab => tower3_mono (Nat.mul_le_mul_left (c_g + 1) hab)) hgRaw hcut hpowCut
  have hencPairBits : ComputableInPolyTime
      (fun p : List Bool × List Bool => encPair encBits encBits p)
      (encPair encBits encBits) encBits := id'.of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        gRaw ((encPair encBits encBits ((decodeAdvDec.decode p.1.1.1).2.1, p.2)).take
          (ampDecCut C_step c_g p.1)))
      (encPair encIn encBits) encBool :=
    (((fst encIn encBits).prod
      ((((fst encIn encBits).trans hadvN).prod (snd encIn encBits)).trans hencPairBits)).trans
      htakeG).of_enc_eq fun _ => rfl
  have hmap := mapWithInput
    (f := fun (q : (List Bool × List Bool) × ℕ) (z : List Bool) =>
      gRaw ((encPair encBits encBits ((decodeAdvDec.decode q.1.1).2.1, z)).take
        (ampDecCut C_step c_g q)))
    hzs hstep
  exact hmap

private lemma computableInPolyTime_ampDecGood (C_step c_g : ℕ) {gRaw : List Bool → Bool}
    (hgRaw : ComputableInO gRaw encBits encBool
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))) :
    ComputableInPolyTime (ampDecGood C_step c_g gRaw)
      (encPair (encPair encBits encBits) encUnary) (encList encBits) := by
  let encIn := encPair (encPair encBits encBits) encUnary
  let encQT := encPair encIn encBits
  let encQTI := encPair encQT encUnary
  obtain ⟨_, hK, hnCap, _⟩ := computableInPolyTime_ampDecParams C_step c_g
  have hP : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2) encIn encUnary :=
    snd _ _
  have h2log (q : (List Bool × List Bool) × ℕ) : 2 ^ Nat.log 2 q.2 ≤ q.2 + 1 := by
    rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hlenP : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 2 * (q.2 + 1)) :=
    (PolyBounded.const 2).mul (hP.polyBounded.add (.const 1))
  have hpowN : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 2 ^ ampDecNCap C_step q) :=
    hlenP.mono fun q =>
      ((Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)).trans (h2log q)).trans (by omega)
  have hpowK : PolyBounded (fun q : (List Bool × List Bool) × ℕ => (encIn q).length)
      (fun q => 2 ^ ampDecK q) :=
    hlenP.mono fun q =>
      ((Nat.pow_le_pow_right (by norm_num) (minTwoPow_le _ _)).trans (h2log q)).trans (by omega)
  have hzs := bitsEnumList_of_polyBounded hnCap hpowN
  have hgVals := computableInPolyTime_ampDecGVals C_step c_g hgRaw
  have hqU :=
    (unary_mul' (const 16) (hK.trans (unary_pow 4))).trans computableInPolyTime_leastPrimeGe
  have hwU := unary_add' (hqU.trans unary_log_two) (const 1)
  have hcands := bitsEnumList_of_polyBounded hK hpowK
  have hq_p : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool => p.1)
      encQT encIn := fst encIn encBits
  have hT_p : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool => p.2)
      encQT encBits := snd encIn encBits
  have hzs_len := (hq_p.trans hzs).trans (length_list encBits)
  have hp1 : ComputableInPolyTime
      (fun r : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ => r.1) encQTI encQT :=
    fst encQT encUnary
  have hi1 : ComputableInPolyTime
      (fun r : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ => r.2) encQTI encUnary :=
    snd encQT encUnary
  have hq1 := hp1.trans hq_p
  have hzi := listGetDWithInput (hq1.trans hzs) hi1 []
  have hgi := listGetDWithInput (hq1.trans hgVals) hi1 false
  have hrs := ((((hq1.trans hqU).trans unary_to_binary).prod (hq1.trans hwU)).prod
    ((hp1.trans hT_p).prod hzi)).trans computableInPolyTime_rsHadamardBit
  have hfilt_ag := filterWithInput
    (test := fun (p : ((List Bool × List Bool) × ℕ) × List Bool) (i : ℕ) =>
      decide (rsHadamardBit (leastPrimeGe (16 * (ampDecK p.1) ^ 4))
        (Nat.log 2 (leastPrimeGe (16 * (ampDecK p.1) ^ 4)) + 1) p.2
        ((BitString.enumList (ampDecNCap C_step p.1)).getD i []) =
        (ampDecGVals C_step c_g gRaw p.1).getD i false))
    (unary_range' hzs_len) (decide_eq' hrs hgi)
  have hag := hfilt_ag.trans (length_list encUnary)
  have htest := unary_le'
    (unary_mul' hzs_len (unary_add' (hq_p.trans hnCap) (const 2)))
    (unary_mul' (unary_mul' (const 2) (hq_p.trans hnCap)) hag)
  have hgood := filterWithInput
    (test := fun (q : (List Bool × List Bool) × ℕ) (T : List Bool) =>
      let zs := BitString.enumList (ampDecNCap C_step q)
      let gVals := ampDecGVals C_step c_g gRaw q
      let qPrime := leastPrimeGe (16 * (ampDecK q) ^ 4)
      let wBits := Nat.log 2 qPrime + 1
      let ag := ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit qPrime wBits T (zs.getD i []) = gVals.getD i false)).length
      decide (zs.length * (ampDecNCap C_step q + 2) ≤ 2 * ampDecNCap C_step q * ag))
    hcands htest
  exact hgood

/-- `ampDecodePad` is polynomial-time computable in the unary padding parameter `P`. -/
theorem computableInPolyTime_ampDecodePad (C_step c_g : ℕ)
    {gRaw : List Bool → Bool}
    (hgRaw : ComputableInO gRaw encBits encBool
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g + 1) * y.length))))) :
    ComputableInPolyTime (ampDecodePad C_step c_g gRaw)
      (encPair (encPair encBits encBits) encUnary) encBool := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have ha : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1) encIn encBits :=
    (fst _ _).trans (fst encBits encBits)
  have hx : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2) encIn encBits :=
    (fst _ _).trans (snd encBits encBits)
  have hd := ha.trans decodeAdvDec.computableInPolyTime
  have hisLarge := hd.trans (fst encBool _)
  have hadvN := (hd.trans (snd encBool _)).trans (fst encBits encNat)
  have hidx := (hd.trans (snd encBool _)).trans (snd encBits encNat)
  have hgood := computableInPolyTime_ampDecGood C_step c_g hgRaw
  have hTsel := listGetDWithInput hgood
    (computableInPolyTime_min_binary_unary hidx (hgood.trans (length_list encBits))) []
  have hlexMin := computableInPolyTime_min_binary_unary
    (hx.trans computableInPolyTime_lexVal_binary) (hTsel.trans length_bits)
  have hbrLarge := bitsGetDWithInput hTsel hlexMin false
  have hlexMinSmall := computableInPolyTime_min_binary_unary
    (hx.trans computableInPolyTime_lexVal_binary) (hadvN.trans length_bits)
  have hbrSmall : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        (decodeAdvDec.decode q.1.1).2.1.getD (lexVal q.1.2) false) encIn encBool := by
    refine (bitsGetDWithInput hadvN hlexMinSmall false).of_enc_eq fun q => congrArg encBool ?_
    by_cases h : lexVal q.1.2 < (decodeAdvDec.decode q.1.1).2.1.length
    · rw [Nat.min_eq_left h.le]
    · rw [Nat.min_eq_right (by omega), List.getD_eq_default _ _ le_rfl,
        List.getD_eq_default _ _ (by omega)]
  exact (ComputableInPolyTime.ite hisLarge hbrLarge hbrSmall).of_enc_eq fun q =>
    congrArg encBool (by
      dsimp only [ampDecodePad, ampDecGood, ampDecGVals, ampDecCut, ampDecNCap, ampDecK, ampDecMCap]
      cases (decodeAdvDec.decode q.1.1).1 <;> simp)

end Papers.arxiv_1001_0117
