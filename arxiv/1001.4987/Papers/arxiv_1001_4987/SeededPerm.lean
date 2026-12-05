module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seeded polynomial-time Lehmer permutation sampling with bounded bias

This module provides a deterministic polynomial-time seeded Lehmer permutation decoder together
with a reusable factor-of-two transfer inequality comparing expectations and event probabilities
under uniform fair-bit seeds against exact uniform independent permutations:

* `bitsModUnary m bs`: computes the MSB-first integer value `msbVal bs % m` in unary encoding via
  Horner modular reduction in polynomial time (`computableInPolyTime_bitsModUnary`).
* `lehmerPermList n t bits`: decodes `n` consecutive `t`-bit slices of `bits` via Lehmer
  (factoradic) extraction into a permutation of `{0, ..., n - 1}` in polynomial time
  (`computableInPolyTime_lehmerPermList`).
* `lehmerEquiv n`: exact bijection `((i : Fin n) → Fin (n - i.val)) ≃ Equiv.Perm (Fin n)`.
* `seeded_expectation_le_two_mul_exact`: if `S` independent draws use moduli `1 ≤ d i ≤ D` and
  `2 * S * D ≤ 2 ^ t`, then every nonnegative functional `f` has seeded expectation at most twice
  its exact uniform product expectation.
* `seeded_perms_expectation_le_two_mul_exact`: specialization to `k` independent random
  permutations of sizes `sz : Fin k → ℕ` decoded from `S * t` uniform bits.

## Main definitions

* `Papers.arxiv_1001_4987.msbVal`
* `Papers.arxiv_1001_4987.bitsModUnary`
* `Papers.arxiv_1001_4987.lehmerPermList`
* `Papers.arxiv_1001_4987.LehmerCode`
* `Papers.arxiv_1001_4987.lehmerEquiv`

## Main results

* `Papers.arxiv_1001_4987.computableInPolyTime_bitsModUnary`
* `Papers.arxiv_1001_4987.computableInPolyTime_lehmerPermList`
* `Papers.arxiv_1001_4987.seeded_expectation_le_two_mul_exact`
* `Papers.arxiv_1001_4987.seeded_perms_expectation_le_two_mul_exact`
-/

public section

namespace Papers.arxiv_1001_4987

open Turing.MultiTapeTM

/-! ### MSB-first bit-word valuation and unary Horner modular reduction -/

/-- MSB-first natural number represented by a bit string. -/
@[expose] def msbVal (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + b.toNat) 0

private theorem foldl_msb_shift (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b => 2 * acc + b.toNat) a = a * 2 ^ bs.length + msbVal bs := by
  induction bs generalizing a with
  | nil => simp [msbVal]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, msbVal] at ih ⊢
    rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat)]
    simp only [Nat.mul_zero, Nat.zero_add, pow_succ]
    ring

theorem msbVal_lt_two_pow (bs : List Bool) : msbVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [msbVal]
  | cons b bs ih =>
    simp only [msbVal, List.foldl_cons, Nat.mul_zero, Nat.zero_add, List.length_cons]
    rw [foldl_msb_shift]
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hpow : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by rw [pow_succ]; ring
    nlinarith [Nat.one_le_two_pow (n := bs.length)]

theorem msbVal_eq_ofBits_reverse (bs : List Bool) : msbVal bs = ofBits bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [msbVal, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    rw [foldl_msb_shift, List.reverse_cons, ih, ofBits_append, List.length_reverse]
    have h1 : ofBits [b] = b.toNat := by cases b <;> rfl
    rw [h1]; ring

/-- Bijection between `t`-bit words and `Fin (2 ^ t)` given by `msbVal`. -/
noncomputable def msbValEquiv (t : ℕ) : (Fin t → Bool) ≃ Fin (2 ^ t) :=
  ((Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (Cslib.BitString.equivFin t))

theorem msbValEquiv_val {t : ℕ} (w : Fin t → Bool) :
    (msbValEquiv t w).val = msbVal (List.ofFn w) := by
  rw [msbVal_eq_ofBits_reverse]
  have hrev : (List.ofFn w).reverse = List.ofFn (w ∘ Fin.rev) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply,
      Fin.rev]
    congr 1; apply Fin.ext; dsimp only; omega
  rw [hrev, ofBits_ofFn]
  rfl

/-- Single Horner step for computing `msbVal bs % m` in unary. -/
def bitsModStep (m : ℕ) (st : List Bool × ℕ) : List Bool × ℕ :=
  if st.1.isEmpty || m == 0 then st
  else (st.1.drop 1, (2 * st.2 + (st.1.headD false).toNat) % m)

/-- Unary modular reduction of an MSB-first bit string modulo `m`. -/
def bitsModUnary (m : ℕ) (bs : List Bool) : ℕ :=
  ((bitsModStep m)^[bs.length] (bs, 0)).2

private theorem bitsModStep_iter {m : ℕ} (hm : 0 < m) (bs : List Bool) (acc : ℕ) :
    ((bitsModStep m)^[bs.length] (bs, acc)).2 =
      if bs = [] then acc else (acc * 2 ^ bs.length + msbVal bs) % m := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hm0 : (m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
    have hstep : bitsModStep m (b :: bs, acc) = (bs, (2 * acc + b.toNat) % m) := by
      simp [bitsModStep, hm0]
    rw [hstep, ih]
    simp only [reduceCtorEq, ↓reduceIte]
    cases bs with
    | nil =>
      simp only [↓reduceIte, List.length_nil, msbVal, List.foldl_cons,
        List.foldl_nil, Nat.mul_zero, Nat.zero_add, pow_one]
      ring_nf
    | cons b' bs' =>
      simp only [reduceCtorEq, ↓reduceIte, List.length_cons]
      have hmsb : msbVal (b :: b' :: bs') =
        b.toNat * 2 ^ (bs'.length + 1) + msbVal (b' :: bs') := by
        simp only [msbVal, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
        rw [foldl_msb_shift bs' (2 * b.toNat + b'.toNat), foldl_msb_shift bs' b'.toNat]
        rw [pow_succ]; ring
      rw [hmsb, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1
      rw [pow_succ]
      ring

theorem bitsModUnary_eq_msbVal_mod {m : ℕ} (hm : 0 < m) (bs : List Bool) :
    bitsModUnary m bs = msbVal bs % m := by
  unfold bitsModUnary
  rw [bitsModStep_iter hm]
  cases bs with
  | nil => simp [msbVal]
  | cons b bs => simp

theorem bitsModUnary_lt {m : ℕ} (hm : 0 < m) (bs : List Bool) :
    bitsModUnary m bs < m := by
  rw [bitsModUnary_eq_msbVal_mod hm]
  exact Nat.mod_lt _ hm

theorem computableInPolyTime_bitsModUnary :
    ComputableInPolyTime (fun p : ℕ × List Bool => bitsModUnary p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  let encIn := encPair encUnary encBits
  let encSt := encPair encBits encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hbs : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hbs
  have hinit : ComputableInPolyTime (fun p : ℕ × List Bool => (p.2, 0)) encIn encSt :=
    hbs.prod (.const 0)
  have hstep : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => bitsModStep q.1 q.2)
      (encPair encUnary encSt) encSt := by
    let encQ := encPair encUnary encSt
    have hq_m : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.1) encQ encUnary :=
      ComputableInPolyTime.fst _ _
    have hq_st : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.2) encQ encSt :=
      ComputableInPolyTime.snd _ _
    have hq_rem : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.2.1) encQ encBits :=
      (ComputableInPolyTime.fst encBits encUnary).comp hq_st
    have hq_acc : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.2.2) encQ encUnary :=
      (ComputableInPolyTime.snd encBits encUnary).comp hq_st
    have hemp : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.2.1.isEmpty) encQ encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_lt' (.const 0)
          (ComputableInPolyTime.length_bits.comp hq_rem))).of_enc_eq fun ⟨_, rem, _⟩ => by
        cases rem <;> simp
    have hm0 : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.1 == 0) encQ encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_lt' (.const 0) hq_m)).of_enc_eq fun ⟨m, _, _⟩ => by
        cases m <;> simp
    have hcond : ComputableInPolyTime
        (fun q : ℕ × (List Bool × ℕ) => q.2.1.isEmpty || (q.1 == 0)) encQ encBool :=
      hemp.bool_or' hm0
    have hdrop : ComputableInPolyTime (fun q : ℕ × (List Bool × ℕ) => q.2.1.drop 1) encQ encBits :=
      ComputableInPolyTime.bitsDropWithInput hq_rem (.const 1)
    have hhd : ComputableInPolyTime
        (fun q : ℕ × (List Bool × ℕ) => (q.2.1.headD false).toNat) encQ encUnary :=
      ((ComputableInPolyTime.bitsHeadDWithInput hq_rem (.const false)).ite'
        (.const 1) (.const 0)).of_enc_eq fun q => by cases q.2.1.headD false <;> rfl
    have hacc' : ComputableInPolyTime
        (fun q : ℕ × (List Bool × ℕ) => (2 * q.2.2 + (q.2.1.headD false).toNat) % q.1)
        encQ encUnary :=
      ComputableInPolyTime.unary_mod'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hq_acc) hhd)
        hq_m
    exact hcond.ite' hq_st (hdrop.prod hacc')
  have hiter : ComputableInPolyTime
      (fun p : ℕ × List Bool => (bitsModStep p.1)^[p.2.length] (p.2, 0)) encIn encSt := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth hm hcount hinit hstep
      (growth := fun p => p.1) hm.polyBounded fun p st => ?_
    unfold bitsModStep
    split_ifs with he
    · omega
    · have hppos : 0 < p.1 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at he; omega
      have hdrop_le : (encBits (st.1.drop 1)).length ≤ (encBits st.1).length := by
        simp [encBits_apply]
      have hmod_le : (2 * st.2 + (st.1.headD false).toNat) % p.1 ≤ st.2 + p.1 :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ hppos)) (Nat.le_add_left _ _)
      have hun_le : (encUnary ((2 * st.2 + (st.1.headD false).toNat) % p.1)).length ≤
          (encUnary st.2).length + p.1 := by
        simp only [encUnary_apply, List.length_replicate]; omega
      simp only [encSt, length_encPair]
      omega
  exact (ComputableInPolyTime.snd encBits encUnary).comp hiter

/-! ### Polynomial-time Lehmer permutation decoding -/

/-- Single step of Lehmer (factoradic) permutation extraction from a bit tape of `t`-bit slices. -/
def lehmerStep (t : ℕ) (st : List Bool × List ℕ × List ℕ) : List Bool × List ℕ × List ℕ :=
  let rem := st.1
  let avail := st.2.1
  let out := st.2.2
  let m := avail.length
  if m = 0 then st
  else
    let r := bitsModUnary m (rem.take t)
    let x := avail.getD r 0
    let avail' := avail.take r ++ avail.drop (r + 1)
    (rem.drop t, avail', x :: out)

/-- Decode a permutation of `{0, ..., n - 1}` (as a `List ℕ` of length `n`) from `bits` using
`n` consecutive `t`-bit blocks. -/
def lehmerPermList (n t : ℕ) (bits : List Bool) : List ℕ :=
  ((lehmerStep t)^[n] (bits, List.range n, [])).2.2

theorem computableInPolyTime_lehmerPermList :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => lehmerPermList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encNat) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  let encSt := encPair encBits (encPair (encList encNat) (encList encNat))
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => List.range p.1.1)
      encIn (encList encNat) := by
    have h1 := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hn)
    exact h1.of_enc_eq fun p => by simp
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (p.2, List.range p.1.1, ([] : List ℕ))) encIn encSt :=
    hbits.prod (hrng.prod (.const []))
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (List Bool × List ℕ × List ℕ) => lehmerStep q.1 q.2)
      (encPair encUnary encSt) encSt := by
    let encQ := encPair encUnary encSt
    have hq_t : ComputableInPolyTime (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.1)
        encQ encUnary := ComputableInPolyTime.fst _ _
    have hq_st : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2) encQ encSt :=
      ComputableInPolyTime.snd _ _
    have hq_rem : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.1) encQ encBits :=
      (ComputableInPolyTime.fst _ _).comp hq_st
    have hq_av : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.2.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq_st)
    have hq_out : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.2.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq_st)
    have hq_m : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.2.1.length) encQ encUnary :=
      (ComputableInPolyTime.length encNat).comp hq_av
    have hm0 : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => decide (q.2.2.1.length = 0)) encQ encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_lt' (.const 0) hq_m)).of_enc_eq fun ⟨_, _, avail, _⟩ => by
        cases avail <;> simp
    have hslice : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.1.take q.1) encQ encBits :=
      ComputableInPolyTime.bitsTakeWithInput hq_rem hq_t
    have hr : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => bitsModUnary q.2.2.1.length (q.2.1.take q.1))
        encQ encUnary :=
      computableInPolyTime_bitsModUnary.comp (hq_m.prod hslice)
    have hx : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) =>
          q.2.2.1.getD (bitsModUnary q.2.2.1.length (q.2.1.take q.1)) 0)
        encQ encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hq_av.prod hr)
    have hav' : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) =>
          let r := bitsModUnary q.2.2.1.length (q.2.1.take q.1)
          q.2.2.1.take r ++ q.2.2.1.drop (r + 1))
        encQ (encList encNat) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listTakeWithInput hq_av hr)
        (ComputableInPolyTime.listDropWithInput hq_av
          (ComputableInPolyTime.unary_add' hr (.const 1)))
    have hdrop : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) => q.2.1.drop q.1) encQ encBits :=
      ComputableInPolyTime.bitsDropWithInput hq_rem hq_t
    have hcons : ComputableInPolyTime
        (fun q : ℕ × (List Bool × List ℕ × List ℕ) =>
          q.2.2.1.getD (bitsModUnary q.2.2.1.length (q.2.1.take q.1)) 0 :: q.2.2.2)
        encQ (encList encNat) :=
      ComputableInPolyTime.cons' hx hq_out
    exact (hm0.ite' hq_st (hdrop.prod (hav'.prod hcons))).of_enc_eq fun q => by
      dsimp only [lehmerStep]
      by_cases h : q.2.2.1.length = 0 <;> simp [h]
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (lehmerStep p.1.2)^[p.1.1] (p.2, List.range p.1.1, []))
      encIn encSt := by
    refine ComputableInPolyTime.iterateWith_of_bounded_growth ht hn hinit hstep
      (growth := fun _ => 0) (.const 0) fun p st => ?_
    dsimp only [lehmerStep]
    split_ifs with hm
    · omega
    · have hmpos : 0 < st.2.1.length := Nat.pos_of_ne_zero hm
      set r := bitsModUnary st.2.1.length (st.1.take p.1.2)
      have hrlt : r < st.2.1.length := bitsModUnary_lt hmpos _
      have hget : st.2.1.getD r 0 = st.2.1[r] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]; rfl
      have hsplit : st.2.1 = st.2.1.take r ++ st.2.1[r] :: st.2.1.drop (r + 1) := by
        rw [← List.drop_eq_getElem_cons hrlt, List.take_append_drop]
      have hlen_split : (encList encNat (st.2.1.take r ++ st.2.1.drop (r + 1))).length +
          (encList encNat (st.2.1.getD r 0 :: st.2.2)).length =
          (encList encNat st.2.1).length + (encList encNat st.2.2).length := by
        rw [hget]
        conv_rhs => rw [hsplit]
        simp only [encList_append, encList_cons, List.length_append]
        ring
      have hdrop_le : (encBits (st.1.drop p.1.2)).length ≤ (encBits st.1).length := by
        simp [encBits_apply]
      have hst_len : (encSt (st.1.drop p.1.2,
            st.2.1.take r ++ st.2.1.drop (r + 1), st.2.1.getD r 0 :: st.2.2)).length ≤
          (encSt st).length := by
        simp only [encSt, length_encPair]
        have h1 : (encList encNat (st.2.1.take r ++ st.2.1.drop (r + 1))).length ≤
            (encList encNat st.2.1).length := by
          conv_rhs => rw [hsplit]
          simp only [encList_append, encList_cons, List.length_append]
          omega
        omega
      omega
  exact ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hiter))

/-! ### Exact bijection `LehmerCode n ≃ Equiv.Perm (Fin n)` -/

/-- A Lehmer code of length `n`: choice `r i ∈ Fin (n - i)` for each step `i : Fin n`. -/
abbrev LehmerCode (n : ℕ) : Type := (i : Fin n) → Fin (n - i.val)

/-- Pure recursive Lehmer decoding from a Lehmer code `r : LehmerCode k`. -/
def lehmerDecodeAux : (k : ℕ) → List ℕ → List ℕ → LehmerCode k → List ℕ
  | 0, _, out, _ => out
  | k + 1, avail, out, r =>
    let idx := (r 0).val
    let x := avail.getD idx 0
    let avail' := avail.take idx ++ avail.drop (idx + 1)
    let r' : LehmerCode k := fun i =>
      ⟨(r i.succ).val, by have := (r i.succ).2; simp only [Fin.val_succ] at this; omega⟩
    lehmerDecodeAux k avail' (x :: out) r'

private theorem lehmerDecodeAux_spec : ∀ (k : ℕ) (avail out : List ℕ) (r : LehmerCode k),
    avail.length = k → avail.Nodup → out.Nodup → (∀ x ∈ avail, x ∉ out) →
    (lehmerDecodeAux k avail out r).length = k + out.length ∧
    (lehmerDecodeAux k avail out r).Nodup ∧
    ∀ x, x ∈ lehmerDecodeAux k avail out r ↔ x ∈ avail ∨ x ∈ out := by
  intro k
  induction k with
  | zero =>
    intro avail out r hlen _ hndO _
    have ha : avail = [] := List.eq_nil_of_length_eq_zero hlen
    subst ha
    simp [lehmerDecodeAux, hndO]
  | succ k ih =>
    intro avail out r hlen hndA hndO hdisj
    set idx := (r 0).val
    have hidx : idx < avail.length := by have := (r 0).2; omega
    have hget : avail.getD idx 0 = avail[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    have hsplit : avail = avail.take idx ++ avail[idx] :: avail.drop (idx + 1) := by
      rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
    set avail' := avail.take idx ++ avail.drop (idx + 1)
    have hlen' : avail'.length = k := by
      have : avail.length = avail'.length + 1 := by
        conv_lhs => rw [hsplit]
        simp [avail']; omega
      omega
    have hndA_split : (avail.take idx ++ avail[idx] :: avail.drop (idx + 1)).Nodup :=
      hsplit ▸ hndA
    have hndA' : avail'.Nodup := by
      rw [List.nodup_append] at hndA_split ⊢
      obtain ⟨h1, h2, h3⟩ := hndA_split
      obtain ⟨_, h2'⟩ := List.nodup_cons.mp h2
      exact ⟨h1, h2', fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hx_not_av' : avail[idx] ∉ avail' := by
      rw [List.nodup_append] at hndA_split
      obtain ⟨_, h2, h3⟩ := hndA_split
      obtain ⟨hnot_drop, _⟩ := List.nodup_cons.mp h2
      intro hm
      rcases List.mem_append.mp hm with h1 | h2'
      · exact h3 _ h1 _ List.mem_cons_self rfl
      · exact hnot_drop h2'
    have hx_not_out : avail[idx] ∉ out := hdisj _ (List.getElem_mem hidx)
    have hndO' : (avail[idx] :: out).Nodup := List.nodup_cons.mpr ⟨hx_not_out, hndO⟩
    have hdisj' : ∀ x ∈ avail', x ∉ avail[idx] :: out := by
      intro x hx hm
      have hxA : x ∈ avail := by
        rw [hsplit]; rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      rcases List.mem_cons.mp hm with rfl | hmo
      · exact hx_not_av' hx
      · exact hdisj x hxA hmo
    dsimp only [lehmerDecodeAux]
    rw [hget]
    obtain ⟨hl, hn, hm⟩ := ih avail' (avail[idx] :: out) _ hlen' hndA' hndO' hdisj'
    refine ⟨by
        change (lehmerDecodeAux k avail' (avail[idx] :: out) _).length = k + 1 + out.length
        rw [hl]; simp; omega,
      hn, fun x => ?_⟩
    rw [hm x]
    constructor
    · rintro (h | h)
      · left; rw [hsplit]
        rcases List.mem_append.mp h with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      · rcases List.mem_cons.mp h with rfl | h2
        · exact Or.inl (List.getElem_mem hidx)
        · exact Or.inr h2
    · rintro (h | h)
      · rw [hsplit] at h
        rcases List.mem_append.mp h with h1 | h2
        · exact Or.inl (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inr List.mem_cons_self
          · exact Or.inl (List.mem_append_right _ h3)
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem lehmerDecodeAux_suffix : ∀ (k : ℕ) (avail out : List ℕ) (r : LehmerCode k),
    ∃ pref : List ℕ, pref.length = k ∧ lehmerDecodeAux k avail out r = pref ++ out := by
  intro k
  induction k with
  | zero => intro _ out _; exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro avail out r
    dsimp only [lehmerDecodeAux]
    obtain ⟨pref, hlen, heq⟩ := ih _ (avail.getD (r 0).val 0 :: out) _
    refine ⟨pref ++ [avail.getD (r 0).val 0], by simp [hlen], ?_⟩
    rw [heq, List.append_assoc]; rfl

private theorem lehmerDecodeAux_inj : ∀ (k : ℕ) (avail out : List ℕ),
    avail.length = k → avail.Nodup →
    Function.Injective (fun r : LehmerCode k => lehmerDecodeAux k avail out r) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ r₁ r₂ _
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro avail out hlen hnd r₁ r₂ heq
    have hr0 : r₁ 0 = r₂ 0 := by
      have h1lt : (r₁ 0).val < avail.length := by have := (r₁ 0).2; omega
      have h2lt : (r₂ 0).val < avail.length := by have := (r₂ 0).2; omega
      obtain ⟨p₁, hp₁, he₁⟩ := lehmerDecodeAux_suffix k
        (avail.take (r₁ 0).val ++ avail.drop ((r₁ 0).val + 1)) (avail.getD (r₁ 0).val 0 :: out) _
      obtain ⟨p₂, hp₂, he₂⟩ := lehmerDecodeAux_suffix k
        (avail.take (r₂ 0).val ++ avail.drop ((r₂ 0).val + 1)) (avail.getD (r₂ 0).val 0 :: out) _
      dsimp only [lehmerDecodeAux] at heq
      rw [he₁, he₂] at heq
      have hgetk := congrArg (fun l : List ℕ => l[k]?) heq
      rw [List.getElem?_append_right (by omega), hp₁, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_right (by omega), hp₂, Nat.sub_self, List.getElem?_cons_zero] at hgetk
      have hval := Option.some.inj hgetk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2lt] at hval
      simp only [Option.getD_some] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
    let r₁' : LehmerCode k := fun i =>
      ⟨(r₁ i.succ).val, by have := (r₁ i.succ).2; simp only [Fin.val_succ] at this; omega⟩
    let r₂' : LehmerCode k := fun i =>
      ⟨(r₂ i.succ).val, by have := (r₂ i.succ).2; simp only [Fin.val_succ] at this; omega⟩
    dsimp only [lehmerDecodeAux] at heq
    rw [hr0] at heq
    have hidx : (r₂ 0).val < avail.length := by have := (r₂ 0).2; omega
    have hsplit : avail =
      avail.take (r₂ 0).val ++ avail[(r₂ 0).val] :: avail.drop ((r₂ 0).val + 1) := by
      rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
    have hlen' : (avail.take (r₂ 0).val ++ avail.drop ((r₂ 0).val + 1)).length = k := by
      have : avail.length = (avail.take (r₂ 0).val ++ avail.drop ((r₂ 0).val + 1)).length + 1 := by
        conv_lhs => rw [hsplit]
        simp; omega
      omega
    have hnd' : (avail.take (r₂ 0).val ++ avail.drop ((r₂ 0).val + 1)).Nodup := by
      have hndS := hsplit ▸ hnd
      rw [List.nodup_append] at hndS ⊢
      obtain ⟨h1, h2, h3⟩ := hndS
      exact ⟨h1, (List.nodup_cons.mp h2).2, fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩
    have htail : r₁' = r₂' := ih _ _ hlen' hnd' heq
    funext i
    cases i using Fin.cases with
    | zero => exact hr0
    | succ j =>
      have := congrArg Fin.val (congrFun htail j)
      exact Fin.ext this

/-- Map a Lehmer code `r : LehmerCode n` to a permutation `Equiv.Perm (Fin n)`. -/
noncomputable def lehmerToPerm (n : ℕ) (r : LehmerCode n) : Equiv.Perm (Fin n) :=
  let l := lehmerDecodeAux n (List.range n) [] r
  have hspec := lehmerDecodeAux_spec n (List.range n) [] r (List.length_range) List.nodup_range
    List.nodup_nil (fun _ _ => by simp)
  have hlen_l : l.length = n := by simpa [l] using hspec.1
  let f : Fin n → Fin n := fun i =>
    ⟨l[i.val]'(by omega), by
      have hm := (hspec.2.2 (l[i.val]'(by omega))).mp (List.getElem_mem (by omega))
      simp only [List.mem_range, List.not_mem_nil, or_false] at hm; exact hm⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij => by
    have hval : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hspec.2.1).mp hval))

theorem lehmerToPerm_apply {n : ℕ} (r : LehmerCode n) (i : Fin n) :
    (lehmerToPerm n r i).val = (lehmerDecodeAux n (List.range n) [] r).getD i.val 0 := by
  have hspec := lehmerDecodeAux_spec n (List.range n) [] r List.length_range List.nodup_range
    List.nodup_nil (fun _ _ => by simp)
  have hlt : i.val < (lehmerDecodeAux n (List.range n) [] r).length := by
    have := hspec.1; simp at this; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rfl

private theorem card_lehmerCode (n : ℕ) : Fintype.card (LehmerCode n) = n.factorial := by
  induction n with
  | zero => simp [LehmerCode]
  | succ n ih =>
    let e : LehmerCode (n + 1) ≃ Fin (n + 1) × LehmerCode n :=
      ⟨fun r => (r 0, fun i => ⟨(r i.succ).val, by
          have := (r i.succ).2; simp only [Fin.val_succ] at this; omega⟩),
       fun p i =>
         if h : i.val = 0 then ⟨p.1.val, by have := p.1.2; omega⟩
         else ⟨(p.2 ⟨i.val - 1, by omega⟩).val, by
           have := (p.2 ⟨i.val - 1, by omega⟩).2; dsimp only at this; omega⟩,
       fun r => by
         funext i
         cases i using Fin.cases with
         | zero => apply Fin.ext; simp
         | succ j => apply Fin.ext; simp,
       fun ⟨a, b⟩ => Prod.ext (by apply Fin.ext; simp)
         (funext fun j => by apply Fin.ext; simp)⟩
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ih, Nat.factorial_succ]

/-- Exact bijection between Lehmer codes and permutations of `Fin n`. -/
noncomputable def lehmerEquiv (n : ℕ) : LehmerCode n ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (lehmerToPerm n) <|
    (Fintype.bijective_iff_injective_and_card (lehmerToPerm n)).mpr
      ⟨fun r₁ r₂ heq => by
        refine lehmerDecodeAux_inj n (List.range n) [] List.length_range List.nodup_range ?_
        have hs1 := lehmerDecodeAux_spec n (List.range n) [] r₁ List.length_range List.nodup_range
          List.nodup_nil (fun _ _ => by simp)
        have hs2 := lehmerDecodeAux_spec n (List.range n) [] r₂ List.length_range List.nodup_range
          List.nodup_nil (fun _ _ => by simp)
        have hl1 : (lehmerDecodeAux n (List.range n) [] r₁).length = n := by simpa using hs1.1
        have hl2 : (lehmerDecodeAux n (List.range n) [] r₂).length = n := by simpa using hs2.1
        dsimp only
        refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
        have hi : i < n := by omega
        have h1 := lehmerToPerm_apply r₁ ⟨i, hi⟩
        have h2 := lehmerToPerm_apply r₂ ⟨i, hi⟩
        rw [heq] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at h2
        exact h1.symm.trans h2,
       by rw [card_lehmerCode, Fintype.card_perm, Fintype.card_fin]⟩

theorem lehmerEquiv_apply {n : ℕ} (r : LehmerCode n) :
    lehmerEquiv n r = lehmerToPerm n r := by rfl

/-- Link between the executable `lehmerStep` iterator and pure `lehmerDecodeAux`. -/
private theorem lehmerStep_iter_eq : ∀ (k t : ℕ) (bits : List Bool) (avail out : List ℕ),
    avail.length = k →
    ((lehmerStep t)^[k] (bits, avail, out)).2.2 =
      lehmerDecodeAux k avail out (fun i : Fin k =>
        ⟨msbVal ((bits.drop (i.val * t)).take t) % (k - i.val),
          Nat.mod_lt _ (by omega)⟩) ∧
    ((lehmerStep t)^[k] (bits, avail, out)).1 = bits.drop (k * t) := by
  intro k
  induction k with
  | zero => intro t bits avail out _; simp [lehmerDecodeAux]
  | succ k ih =>
    intro t bits avail out hlen
    rw [Function.iterate_succ_apply]
    have hstep : lehmerStep t (bits, avail, out) =
        (bits.drop t,
          avail.take (msbVal (bits.take t) % (k + 1)) ++
            avail.drop (msbVal (bits.take t) % (k + 1) + 1),
          avail.getD (msbVal (bits.take t) % (k + 1)) 0 :: out) := by
      dsimp only [lehmerStep]
      rw [hlen]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        bitsModUnary_eq_msbVal_mod (Nat.succ_pos k)]
    rw [hstep]
    set idx := msbVal (bits.take t) % (k + 1)
    have hidx : idx < avail.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
    have hlen' : (avail.take idx ++ avail.drop (idx + 1)).length = k := by
      have hsplit : avail = avail.take idx ++ avail[idx] :: avail.drop (idx + 1) := by
        rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
      have : avail.length = (avail.take idx ++ avail.drop (idx + 1)).length + 1 := by
        conv_lhs => rw [hsplit]
        simp; omega
      omega
    obtain ⟨h1, h2⟩ := ih t (bits.drop t) _ _ hlen'
    refine ⟨?_, ?_⟩
    · rw [h1]
      dsimp only [lehmerDecodeAux]
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Nat.sub_zero]
      congr 1
      funext i
      apply Fin.ext
      simp only [Fin.val_succ, List.drop_drop]
      have hmul : t + i.val * t = (i.val + 1) * t := by ring
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      rw [hmul, hsub]
    · rw [h2, List.drop_drop]
      congr 1; ring

theorem lehmerPermList_eq_decode (n t : ℕ) (bits : List Bool) :
    lehmerPermList n t bits =
      lehmerDecodeAux n (List.range n) [] (fun i : Fin n =>
        ⟨msbVal ((bits.drop (i.val * t)).take t) % (n - i.val),
          Nat.mod_lt _ (by omega)⟩) :=
  (lehmerStep_iter_eq n t bits (List.range n) [] List.length_range).1

/-! ### Universal factor-of-2 seeded-to-exact expectation transfer -/

private theorem card_mod_fiber_le {M d : ℕ} (r : ℕ) :
    (Finset.univ.filter fun x : Fin M => x.val % d = r).card ≤ M / d + 1 := by
  have hinj : Set.InjOn (fun x : Fin M => x.val / d)
      (Finset.univ.filter fun x : Fin M => x.val % d = r) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    apply Fin.ext
    have h1 := Nat.div_add_mod x.val d
    have h2 := Nat.div_add_mod y.val d
    rw [hdiv, hx] at h1
    rw [hy] at h2
    omega
  have hmaps : Set.MapsTo (fun x : Fin M => x.val / d)
      (Finset.univ.filter fun x : Fin M => x.val % d = r)
      (Finset.range (M / d + 1)) := by
    intro x _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.2))
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Splitting a flat `(S * t)`-bit string into `S` independent `Fin (2 ^ t)` blocks via `msbVal`. -/
private noncomputable def bitBlocksEquiv (S t : ℕ) : (Fin (S * t) → Bool) ≃ (Fin S → Fin (2 ^ t)) :=
  let e1 : (Fin (S * t) → Bool) ≃ (Fin S → Fin t → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.curry (Fin S) (Fin t) Bool)
  e1.trans (Equiv.piCongrRight fun _ => msbValEquiv t)

private theorem bitBlocksEquiv_val {S t : ℕ} (w : Fin (S * t) → Bool) (i : Fin S) :
    (bitBlocksEquiv S t w i).val = msbVal (((List.ofFn w).drop (i.val * t)).take t) := by
  change (msbValEquiv t (fun j : Fin t => w (finProdFinEquiv (i, j)))).val = _
  rw [msbValEquiv_val]
  congr 1
  refine List.ext_getElem (by
      have h1 : (i.val + 1) * t ≤ S * t := Nat.mul_le_mul_right t i.2
      rw [Nat.add_mul, one_mul] at h1
      simp; omega) fun j hj1 hj2 => ?_
  have hj : j < t := by simpa using hj1
  have hlt : i.val * t + j < S * t := by
    have hi : i.val + 1 ≤ S := i.2
    nlinarith
  simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  change w (finProdFinEquiv (i, ⟨j, hj⟩)) = w ⟨i.val * t + j, hlt⟩
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]; ring

/-- **Universal factor-of-2 seeded expectation inequality**: if `S` independent uniform `t`-bit
blocks are reduced modulo positive integers `d i ≤ D` with `2 * S * D ≤ 2 ^ t`, then for every
nonnegative function `f`, the expectation over uniform `(S * t)`-bit seeds is at most twice the
exact uniform expectation over `(i : Fin S) → Fin (d i)`. -/
theorem seeded_expectation_le_two_mul_exact {S D t : ℕ} {d : Fin S → ℕ}
    (hd : ∀ i, 0 < d i ∧ d i ≤ D) (ht : 2 * S * D ≤ 2 ^ t)
    (f : ((i : Fin S) → Fin (d i)) → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ w : Fin (S * t) → Bool,
        f (fun i => ⟨msbVal (((List.ofFn w).drop (i.val * t)).take t) % d i,
          Nat.mod_lt _ (hd i).1⟩)) / (2 : ℝ) ^ (S * t) ≤
      2 * ((∑ r : (i : Fin S) → Fin (d i), f r) / ∏ i : Fin S, (d i : ℝ)) := by
  let extract (u : Fin S → Fin (2 ^ t)) : (i : Fin S) → Fin (d i) :=
    fun i => ⟨(u i).val % d i, Nat.mod_lt _ (hd i).1⟩
  have hrew : (∑ w : Fin (S * t) → Bool,
        f (fun i => ⟨msbVal (((List.ofFn w).drop (i.val * t)).take t) % d i,
          Nat.mod_lt _ (hd i).1⟩)) =
      ∑ u : Fin S → Fin (2 ^ t), f (extract u) := by
    refine Fintype.sum_equiv (bitBlocksEquiv S t) _ _ fun w => ?_
    congr 1; funext i; apply Fin.ext; exact (bitBlocksEquiv_val w i).symm ▸ rfl
  rw [hrew]
  -- Group `∑ u` by the fibers of `extract`.
  have hfib : (∑ u : Fin S → Fin (2 ^ t), f (extract u)) =
      ∑ r : (i : Fin S) → Fin (d i),
        ((Finset.univ.filter fun u : Fin S → Fin (2 ^ t) => extract u = r).card : ℝ) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := extract) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  have hpow : (2 : ℝ) ^ (S * t) = ∏ _ : Fin S, (2 : ℝ) ^ t := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  -- Bound the fiber probability for fixed `r`.
  have hcard_le : ((Finset.univ.filter fun u : Fin S → Fin (2 ^ t) => extract u = r).card : ℝ) /
      (2 : ℝ) ^ (S * t) ≤ 2 / ∏ i : Fin S, (d i : ℝ) := by
    have hprod_eq : (Finset.univ.filter fun u : Fin S → Fin (2 ^ t) => extract u = r) =
        Fintype.piFinset fun i : Fin S =>
          Finset.univ.filter fun x : Fin (2 ^ t) => x.val % d i = (r i).val := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
        Fin.ext_iff, extract]
    rw [hprod_eq, Fintype.card_piFinset, hpow, Nat.cast_prod, ← Finset.prod_div_distrib]
    have hfac : ∀ i : Fin S,
        ((Finset.univ.filter fun x : Fin (2 ^ t) => x.val % d i = (r i).val).card : ℝ) /
          (2 : ℝ) ^ t ≤
        (1 / (d i : ℝ)) * Real.exp ((D : ℝ) / (2 : ℝ) ^ t) := by
      intro i
      have hdi_pos : (0 : ℝ) < d i := by exact_mod_cast (hd i).1
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hcm : ((Finset.univ.filter fun x : Fin (2 ^ t) =>
            x.val % d i = (r i).val).card : ℝ) ≤ (2 ^ t / d i : ℕ) + 1 := by
        exact_mod_cast card_mod_fiber_le (r i).val
      have hdiv_le : ((2 ^ t / d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ t / (d i : ℝ) := by
        rw [le_div_iff₀ hdi_pos]
        exact_mod_cast Nat.div_mul_le_self (2 ^ t) (d i)
      have hstep1 : ((Finset.univ.filter fun x : Fin (2 ^ t) =>
            x.val % d i = (r i).val).card : ℝ) / (2 : ℝ) ^ t ≤
          (1 / (d i : ℝ)) * (1 + (d i : ℝ) / (2 : ℝ) ^ t) := by
        calc _ ≤ ((2 : ℝ) ^ t / (d i : ℝ) + 1) / (2 : ℝ) ^ t := by
              gcongr; linarith
          _ = (1 / (d i : ℝ)) * (1 + (d i : ℝ) / (2 : ℝ) ^ t) := by
              field_simp
      have hdi_le : (d i : ℝ) ≤ D := by exact_mod_cast (hd i).2
      have hexp : 1 + (d i : ℝ) / (2 : ℝ) ^ t ≤ Real.exp ((D : ℝ) / (2 : ℝ) ^ t) := by
        calc 1 + (d i : ℝ) / (2 : ℝ) ^ t
            ≤ 1 + (D : ℝ) / (2 : ℝ) ^ t := by gcongr
          _ = (D : ℝ) / (2 : ℝ) ^ t + 1 := by ring
          _ ≤ Real.exp ((D : ℝ) / (2 : ℝ) ^ t) := Real.add_one_le_exp _
      exact hstep1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    calc (∏ i : Fin S, ((Finset.univ.filter fun x : Fin (2 ^ t) =>
            x.val % d i = (r i).val).card : ℝ) / (2 : ℝ) ^ t)
        ≤ ∏ i : Fin S, ((1 / (d i : ℝ)) * Real.exp ((D : ℝ) / (2 : ℝ) ^ t)) := by
          gcongr with i _; exact hfac i
      _ = (∏ i : Fin S, (1 / (d i : ℝ))) * ∏ _ : Fin S, Real.exp ((D : ℝ) / (2 : ℝ) ^ t) :=
          Finset.prod_mul_distrib
      _ = (1 / ∏ i : Fin S, (d i : ℝ)) * Real.exp (S * ((D : ℝ) / (2 : ℝ) ^ t)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_nat_mul]
      _ ≤ (1 / ∏ i : Fin S, (d i : ℝ)) * Real.exp (1 / 2) := by
          gcongr
          have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          have htR : 2 * (S : ℝ) * (D : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast ht
          rw [mul_div_assoc', div_le_div_iff₀ h2t_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
      _ ≤ (1 / ∏ i : Fin S, (d i : ℝ)) * 2 := by
          gcongr; exact exp_half_le_two
      _ = 2 / ∏ i : Fin S, (d i : ℝ) := by ring
  calc ((Finset.univ.filter fun u : Fin S → Fin (2 ^ t) => extract u = r).card : ℝ) * f r /
        (2 : ℝ) ^ (S * t)
      = ((Finset.univ.filter fun u : Fin S → Fin (2 ^ t) => extract u = r).card : ℝ) /
          (2 : ℝ) ^ (S * t) * f r := by rw [mul_div_right_comm]
    _ ≤ (2 / ∏ i : Fin S, (d i : ℝ)) * f r := mul_le_mul_of_nonneg_right hcard_le (hf r)
    _ = 2 * (f r / ∏ i : Fin S, (d i : ℝ)) := by ring

/-- Specialization of `seeded_expectation_le_two_mul_exact` to `k` independent uniform permutations
of fixed common size `n` decoded sequentially from `k * n` consecutive `t`-bit slices. -/
theorem seeded_uniform_perms_expectation_le {k n t : ℕ} (ht : 2 * (k * n) * n ≤ 2 ^ t)
    (F : (Fin k → Equiv.Perm (Fin n)) → ℝ) (hF : ∀ π, 0 ≤ F π) :
    (∑ w : Fin (k * n * t) → Bool,
        F (fun j => lehmerEquiv n (fun i : Fin n =>
          ⟨msbVal (((List.ofFn w).drop ((j.val * n + i.val) * t)).take t) % (n - i.val),
            Nat.mod_lt _ (by omega)⟩))) / (2 : ℝ) ^ (k * n * t) ≤
      2 * ((∑ π : Fin k → Equiv.Perm (Fin n), F π) / ((n.factorial : ℝ) ^ k)) := by
  let d : Fin (k * n) → ℕ := fun idx => n - (finProdFinEquiv.symm idx).2.val
  have hd : ∀ idx : Fin (k * n), 0 < d idx ∧ d idx ≤ n := fun idx => by
    have h2 := (finProdFinEquiv.symm idx).2.2
    dsimp only [d]; omega
  let dec (r : (idx : Fin (k * n)) → Fin (d idx)) : Fin k → Equiv.Perm (Fin n) :=
    fun j => lehmerEquiv n (fun i =>
      ⟨(r (finProdFinEquiv (j, i))).val, by
        have h := (r (finProdFinEquiv (j, i))).2
        have hv : (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2.val = i.val :=
          congrArg (fun p : Fin k × Fin n => p.2.val) (Equiv.symm_apply_apply _ _)
        dsimp only [d] at h; omega⟩)
  have hmain := seeded_expectation_le_two_mul_exact (S := k * n) (D := n) (t := t) (d := d)
    hd ht (fun r => F (dec r)) (fun r => hF (dec r))
  have hlhs : (∑ w : Fin (k * n * t) → Bool,
        F (fun j => lehmerEquiv n (fun i : Fin n =>
          ⟨msbVal (((List.ofFn w).drop ((j.val * n + i.val) * t)).take t) % (n - i.val),
            Nat.mod_lt _ (by omega)⟩))) =
      ∑ w : Fin (k * n * t) → Bool,
        F (dec fun idx => ⟨msbVal (((List.ofFn w).drop (idx.val * t)).take t) % d idx,
          Nat.mod_lt _ (hd idx).1⟩) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1; funext j; congr 1; funext i; apply Fin.ext
    change msbVal (((List.ofFn w).drop ((j.val * n + i.val) * t)).take t) % (n - i.val) =
      msbVal (((List.ofFn w).drop ((finProdFinEquiv (j, i)).val * t)).take t) %
        d (finProdFinEquiv (j, i))
    have hv : (finProdFinEquiv (j, i)).val = j.val * n + i.val := by simp [finProdFinEquiv]; ring
    have hdv : d (finProdFinEquiv (j, i)) = n - i.val := by
      dsimp only [d]; rw [Equiv.symm_apply_apply]
    rw [hv, hdv]
  -- Bijection between `((idx : Fin (k * n)) → Fin (d idx))` and `Fin k → Equiv.Perm (Fin n)`.
  let eCode : ((idx : Fin (k * n)) → Fin (d idx)) ≃ (Fin k → LehmerCode n) :=
    { toFun := fun r j i => ⟨(r (finProdFinEquiv (j, i))).val, by
        have h := (r (finProdFinEquiv (j, i))).2
        have hv : (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2.val = i.val :=
          congrArg (fun p : Fin k × Fin n => p.2.val) (Equiv.symm_apply_apply _ _)
        dsimp only [d] at h; omega⟩
      invFun := fun c idx => ⟨(c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).val,
        (c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).2⟩
      left_inv := fun r => by
        funext idx; apply Fin.ext
        change (r (finProdFinEquiv (finProdFinEquiv.symm idx))).val = (r idx).val
        rw [Equiv.apply_symm_apply]
      right_inv := fun c => by
        funext j i; apply Fin.ext
        change (c (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2).val = (c j i).val
        rw [Equiv.symm_apply_apply] }
  let ePerm : ((idx : Fin (k * n)) → Fin (d idx)) ≃ (Fin k → Equiv.Perm (Fin n)) :=
    eCode.trans (Equiv.piCongrRight fun _ => lehmerEquiv n)
  have hrhs_sum : (∑ r : (idx : Fin (k * n)) → Fin (d idx), F (dec r)) =
      ∑ π : Fin k → Equiv.Perm (Fin n), F π :=
    Fintype.sum_equiv ePerm _ _ fun _ => rfl
  have hrhs_prod : (∏ idx : Fin (k * n), (d idx : ℝ)) = (n.factorial : ℝ) ^ k := by
    have hcard : ∏ idx : Fin (k * n), d idx = n.factorial ^ k := by
      calc ∏ idx : Fin (k * n), d idx
          = Fintype.card ((idx : Fin (k * n)) → Fin (d idx)) := by
            simp [Fintype.card_pi]
        _ = Fintype.card (Fin k → Equiv.Perm (Fin n)) := Fintype.card_congr ePerm
        _ = n.factorial ^ k := by simp [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hlhs]
  rw [hrhs_sum, hrhs_prod] at hmain
  exact hmain

end Papers.arxiv_1001_4987
