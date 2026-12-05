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

public import Papers.arxiv_1001_0117.TripleExpAmplify
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Turing vs. many-one completeness under `NEEE ∩ coNEEE ⊈ EEE/log` (Section 4)

Formalizes the separating construction of Section 4 (`tm.tex:36-41, 169-234`):

* `satBits`: the bit-string encoding `encCNF '' SAT` of `SAT`, proved `NPComplete encBits`.
* `zeroStar`: the unary language `{0}*` of all-`false` bit strings, proved in `NP encBits`.
* `satZeroLang`, `satOneLang`, `turingCompleteSepLang`: the separating language
  `A = SAT_0 ∪ SAT_1` (`tm.tex:189-191`) built from a language
  `L ∈ NTIME(2 ^ 2 ^ 2 ^ n) ∩ coNTIME(2 ^ 2 ^ 2 ^ n)`.
* `turingCompleteSepLang_two_tt_reducible`, `turingCompleteSepLang_npTuringComplete`: `A` is
  polynomial-time `2-tt`-complete and hence `NPTuringComplete`.
* `observation_easyobs` (`\label{easyobs}`, `tm.tex:204-207`): bit-recovery observation for a
  reduction `f` from `{0}*` to `A`.
* `lemma_3_5` (`\label{lm:3_5}`, `tm.tex:36-41`): under `(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, there
  exists a language that is `NPTuringComplete` (in fact `2-tt`-complete) for `NP` but not
  `NPCompleteViaQPLI`.

## Main definitions

* `satBits`, `zeroStar`, `satZeroLang`, `satOneLang`, `turingCompleteSepLang`.

## Main results

* `satBits_npComplete`, `zeroStar_mem_NP`.
* `turingCompleteSepLang_mem_NP`, `turingCompleteSepLang_two_tt_reducible`,
  `turingCompleteSepLang_npTuringComplete`.
* `observation_easyobs`: Observation `\label{easyobs}` (`tm.tex:204-207`).
* `lemma_3_5`: Lemma `\label{lm:3_5}` (`tm.tex:36-41`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Filter Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoded `SAT` on `{0,1}*`, `{0}*`, and the separating language `A = SAT_0 ∪ SAT_1` -/

/-- Encoded `SAT` as a binary language `encCNF '' SAT ⊆ {0,1}*`. -/
@[expose] def satBits : Set (List Bool) := encCNF '' SAT

/-- `satBits ∈ NP encBits`. -/
theorem satBits_mem_NP : satBits ∈ NP encBits := image_SAT_mem_NP

/-- `satBits` is `NP`-hard under polynomial-time many-one reductions. -/
theorem satBits_npHard : NPHard encBits satBits := by
  intro α enc B hB
  obtain ⟨f, hf, hiff⟩ := CookLevin.SAT_npHard enc B hB
  have henc : ComputableInPolyTime (fun φ => encCNF φ) encCNF encBits := .of_eq fun _ => rfl
  refine ⟨fun a => encCNF (f a), hf.trans henc, fun a => ?_⟩
  exact (hiff a).trans (encCNF.injective.mem_set_image.symm)

/-- `satBits` is `NP`-complete on binary strings. -/
theorem satBits_npComplete : NPComplete encBits satBits :=
  ⟨satBits_mem_NP, satBits_npHard⟩

/-- The unary language `{0}*` of all-`false` bit strings. -/
@[expose] def zeroStar : Set (List Bool) :=
  {w | ∀ b ∈ w, b = false}

/-- Membership characterization for `zeroStar`. -/
theorem mem_zeroStar {w : List Bool} : w ∈ zeroStar ↔ ∀ b ∈ w, b = false := Iff.rfl

/-- `zeroStar ∈ P encBits`. -/
theorem zeroStar_mem_P : zeroStar ∈ P encBits := by
  have hdec : ComputableInPolyTime (fun w : List Bool => w.all (! ·)) encBits encBool := by
    have hfilt : ComputableInPolyTime (fun w : List Bool => (List.range w.length).filter
        fun i => w.getD i false) encBits (encList encUnary) :=
      filterWithInput (test := fun (w : List Bool) (i : ℕ) => w.getD i false)
        (unary_range' length_bits)
        (bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false)
    have hres := hfilt.trans (listIsEmpty' encUnary)
    refine hres.of_enc_eq fun w => congrArg encBool ?_
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff,
      List.filter_eq_nil_iff, List.all_eq_true]
    constructor
    · intro h i hi
      have hlt : i < w.length := List.mem_range.1 hi
      have hget : w.getD i false = w[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hget]
      have hbi := h w[i] (List.getElem_mem hlt)
      cases hwi : w[i]
      · simp
      · rw [hwi] at hbi; simp at hbi
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      have hnot := h i (List.mem_range.2 hi)
      have hget : w.getD i false = w[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget] at hnot
      cases hwi : w[i]
      · rfl
      · rw [hwi] at hnot; exact (hnot rfl).elim
  refine mem_P.mpr ⟨fun w => w.all (! ·), hdec, fun w => ?_⟩
  simp only [zeroStar, Set.mem_ofPred_eq, List.all_eq_true, Bool.not_eq_true']

/-- `zeroStar ∈ NP encBits`. -/
theorem zeroStar_mem_NP : zeroStar ∈ NP encBits :=
  P_subset_NP zeroStar_mem_P

/-- `SAT_0 = {0x | 0 ^ (t_{τ(|x|)}) ∉ T_L ∧ x ∈ SAT}` (`tm.tex:189`). -/
@[expose] def satZeroLang (L : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x : List Bool, w = false :: x ∧
    List.replicate (towerTwo (tauIndex x.length)) false ∉ tallyEncode L ∧ x ∈ satBits}

/-- `SAT_1 = {1x | 0 ^ (t_{τ(|x|)}) ∈ T_L ∧ x ∈ SAT}` (`tm.tex:190`). -/
@[expose] def satOneLang (L : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x : List Bool, w = true :: x ∧
    List.replicate (towerTwo (tauIndex x.length)) false ∈ tallyEncode L ∧ x ∈ satBits}

/-- The separating language `A = SAT_0 ∪ SAT_1` (`tm.tex:191`). -/
@[expose] def turingCompleteSepLang (L : Set (List Bool)) : Set (List Bool) :=
  satZeroLang L ∪ satOneLang L

/-! ### Polynomial-time helpers for `bitsOfRank`, `NP` membership, and `2-tt` completeness -/

private lemma mem_tallyEncode_towerTwo (L : Set (List Bool)) (i : ℕ) :
    List.replicate (towerTwo i) false ∈ tallyEncode L ↔ bitsOfRank i ∈ L := by
  constructor
  · rintro ⟨x, hxL, heq⟩
    have hlen : towerTwo i = towerTwo (rankOfBits x) := by
      simpa using congrArg List.length heq
    have hr : i = rankOfBits x := towerTwo_injective hlen
    rw [hr, bitsOfRank_rankOfBits]
    exact hxL
  · intro hiL
    exact ⟨bitsOfRank i, hiL, by rw [rankOfBits_bitsOfRank]⟩

private lemma tower3_length_bitsOfRank_le (i : ℕ) :
    2 ^ (2 ^ (2 ^ (bitsOfRank i).length)) ≤ (towerTwo i) ^ 2 := by
  set l := Nat.log 2 (i + 1)
  have hlen : (bitsOfRank i).length = l := length_bitsOfRank i
  rw [hlen, towerTwo_eq, ← pow_mul, mul_comm (2 ^ i) 2, ← pow_succ']
  have h1 : 2 ^ l ≤ i + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)

private lemma towerTwo_tauIndex_le (n : ℕ) : towerTwo (tauIndex n) ≤ max n 2 := by
  by_cases hn : 2 ≤ n
  · exact ((towerTwo_le_iff_le_tauIndex hn (tauIndex n)).2 le_rfl).trans (le_max_left n 2)
  · rw [tauIndex_eq_zero_of_lt_two (by omega), towerTwo_zero]; exact le_max_right n 2

private lemma computableInPolyTime_bitsOfRank_unary :
    ComputableInPolyTime bitsOfRank encUnary encBits := by
  have hi1 : ComputableInPolyTime (fun i : ℕ => i + 1) encUnary encUnary :=
    unary_add' id' (const 1)
  have hl : ComputableInPolyTime (fun i : ℕ => Nat.log 2 (i + 1)) encUnary encUnary :=
    hi1.trans unary_log_two
  have hpow : ComputableInPolyTime (fun i : ℕ => minTwoPow (Nat.log 2 (i + 1)) (i + 1))
      encUnary encUnary :=
    (hl.prod hi1).trans computableInPolyTime_minTwoPow
  have hv : ComputableInPolyTime
      (fun i : ℕ => i - (minTwoPow (Nat.log 2 (i + 1)) (i + 1) - 1)) encUnary encUnary :=
    unary_sub' id' (unary_sub' hpow (const 1))
  have hres := (hl.prod (hv.trans unary_to_binary)).trans computableInPolyTime_bitsOfLexVal
  refine hres.of_enc_eq fun i => congrArg encBits ?_
  have h2l : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)
  exact bitsOfRank_eq_bitsOfLexVal rfl (minTwoPow_eq h2l)

private lemma tail_bitsOfRank_mem_NP {M : Set (List Bool)}
    (hM : M ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n)))) :
    {w : List Bool | bitsOfRank (tauIndex (w.drop 1).length) ∈ M} ∈ NP encBits := by
  obtain ⟨V, C, hVO, hV_iff⟩ := exists_verifier_of_mem_NTIME hM
  have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool :=
    hVO.computableInPolyTime (id' (encIn := encPair encBits encBits)).polyBounded_length
      (id' (encIn := encPair encBits encBits)).polyBounded_length
  let V' (p : List Bool × List Bool) : Bool :=
    let x := p.1.drop 1
    V (bitsOfRank (tauIndex x.length), p.2.take (C * ((max x.length 2) ^ 2 + 1)))
  have hV'_poly : ComputableInPolyTime V' (encPair encBits encBits) encBool := by
    let encP := encPair encBits encBits
    have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
      fst encBits encBits
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
      snd encBits encBits
    have hx := bitsDropWithInput hw (const 1)
    have hxlen := hx.trans length_bits
    have htau : ComputableInPolyTime (fun p : List Bool × List Bool => tauIndex (p.1.drop 1).length)
        encP encUnary :=
      (hxlen.trans unary_log_two).trans unary_log_two
    have hr := htau.trans computableInPolyTime_bitsOfRank_unary
    have hmax2 : ComputableInPolyTime
        (fun p : List Bool × List Bool => max (p.1.drop 1).length 2) encP encUnary := by
      simpa only [Nat.max_def] using ite_decide (unary_le' hxlen (const 2)) (const 2) hxlen
    have htlen := unary_mul' (const C) (unary_add' (hmax2.trans (unary_pow 2)) (const 1))
    have hctake := bitsTakeWithInput hc htlen
    exact (hr.prod hctake).trans hV_poly
  let pBound : Polynomial ℕ :=
    Polynomial.C (C + 1) * (Polynomial.X + Polynomial.C 2) ^ 2 + Polynomial.C (C + 1)
  refine mem_NP.mpr ⟨pBound, V', hV'_poly, fun w => ?_⟩
  have hcert_le :
      C * 2 ^ (2 ^ (2 ^ (bitsOfRank (tauIndex (w.drop 1).length)).length)) + C ≤
        C * ((max (w.drop 1).length 2) ^ 2 + 1) := by
    have h1 : 2 ^ (2 ^ (2 ^ (bitsOfRank (tauIndex (w.drop 1).length)).length)) ≤
        (max (w.drop 1).length 2) ^ 2 :=
      (tower3_length_bitsOfRank_le _).trans (Nat.pow_le_pow_left (towerTwo_tauIndex_le _) 2)
    calc C * 2 ^ (2 ^ (2 ^ (bitsOfRank (tauIndex (w.drop 1).length)).length)) + C
        ≤ C * (max (w.drop 1).length 2) ^ 2 + C := by nlinarith
      _ = C * ((max (w.drop 1).length 2) ^ 2 + 1) := by ring
  have hlen_le : C * ((max (w.drop 1).length 2) ^ 2 + 1) ≤ pBound.eval w.length := by
    simp only [pBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hmax : max (w.drop 1).length 2 ≤ w.length + 2 := by rw [List.length_drop]; omega
    have hsq : (max (w.drop 1).length 2) ^ 2 ≤ (w.length + 2) ^ 2 := Nat.pow_le_pow_left hmax 2
    nlinarith
  simp only [Set.mem_ofPred_eq, encBits_apply]
  constructor
  · intro hwM
    obtain ⟨c, hclen, hcok⟩ := (hV_iff _ _ hcert_le).1 hwM
    let pad := List.replicate (pBound.eval w.length - c.length) false
    refine ⟨c ++ pad, by simp [pad]; omega, ?_⟩
    change V (bitsOfRank (tauIndex (w.drop 1).length),
      (c ++ pad).take (C * ((max (w.drop 1).length 2) ^ 2 + 1))) = true
    rw [← hclen, List.take_left]
    exact hcok
  · rintro ⟨c, hclen, hcok⟩
    have htake_len : (c.take (C * ((max (w.drop 1).length 2) ^ 2 + 1))).length =
        C * ((max (w.drop 1).length 2) ^ 2 + 1) :=
      List.length_take_of_le (hclen.symm ▸ hlen_le)
    exact (hV_iff _ _ hcert_le).2 ⟨_, htake_len, hcok⟩

/-- If `L, Lᶜ ∈ NTIME(2 ^ 2 ^ 2 ^ n)`, then `turingCompleteSepLang L ∈ NP encBits`. -/
theorem turingCompleteSepLang_mem_NP {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n))))
    (hLc : Lᶜ ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n)))) :
    turingCompleteSepLang L ∈ NP encBits := by
  have hsat_tail : {w : List Bool | w.drop 1 ∈ satBits} ∈ NP encBits :=
    PolyTimeReducible.mem_NP ⟨fun w => w.drop 1, bitsDropWithInput id' (const 1), fun _ => Iff.rfl⟩
      satBits_mem_NP
  have hL_tail := tail_bitsOfRank_mem_NP hL
  have hLc_tail := tail_bitsOfRank_mem_NP hLc
  have hpos : ComputableInPolyTime (fun w : List Bool => decide (0 < w.length)) encBits encBool :=
    unary_lt' (const 0) length_bits
  have hhd : ComputableInPolyTime (fun w : List Bool => w.getD 0 false) encBits encBool :=
    bitsGetDWithInput id' (const 0) false
  have hzero_np : satZeroLang L ∈ NP encBits := by
    refine mem_NP_of_guard
      (c := fun w : List Bool => decide (0 < w.length) && !w.getD 0 false)
      ((hpos.prod (hhd.trans (of_finite Bool.not))).trans bool_and)
      (inter_mem_NP hsat_tail hLc_tail) fun w => ?_
    cases w with
    | nil => simp [satZeroLang]
    | cons b x =>
      cases b
      · simp [satZeroLang, mem_tallyEncode_towerTwo, and_comm]
      · simp [satZeroLang]
  have hone_np : satOneLang L ∈ NP encBits := by
    refine mem_NP_of_guard
      (c := fun w : List Bool => decide (0 < w.length) && w.getD 0 false)
      ((hpos.prod hhd).trans bool_and)
      (inter_mem_NP hsat_tail hL_tail) fun w => ?_
    cases w with
    | nil => simp [satOneLang]
    | cons b x =>
      cases b
      · simp [satOneLang]
      · simp [satOneLang, mem_tallyEncode_towerTwo, and_comm]
  exact union_mem_NP hzero_np hone_np

/-- `satBits` reduces to `turingCompleteSepLang L` via a polynomial-time `2-tt` reduction
(`tm.tex:192-195`). -/
theorem turingCompleteSepLang_two_tt_reducible (L : Set (List Bool)) :
    PolyTimeKTruthTableReducible 2 encBits encBits satBits (turingCompleteSepLang L) := by
  let q (p : List Bool × ℕ) : List Bool := (if p.2 = 0 then [false] else [true]) ++ p.1
  let d (p : List Bool × List Bool) : Bool := p.2.getD 0 false || p.2.getD 1 false
  have hq : ComputableInPolyTime q (encPair encBits encUnary) encBits := by
    have hp1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
        (encPair encBits encUnary) encBits := fst encBits encUnary
    have hp2 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encPair encBits encUnary) encUnary := snd encBits encUnary
    have hpre : ComputableInPolyTime
        (fun p : List Bool × ℕ => if p.2 = 0 then [false] else [true])
        (encPair encBits encUnary) encBits :=
      ite_decide (decide_eq' hp2 (const 0)) (const [false]) (const [true])
    exact bitsAppend hpre hp1
  have hd : ComputableInPolyTime d (encPair encBits encBits) encBool := by
    have hans : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := snd encBits encBits
    exact ((bitsGetDWithInput hans (const 0) false).prod
      (bitsGetDWithInput hans (const 1) false)).trans bool_or
  refine ⟨fun _ => 2, q, d, ⟨const 2, hq, hd, fun _ => le_rfl⟩, fun x => ?_⟩
  classical
  have hans : truthTableAnswers (q ⁻¹' turingCompleteSepLang L) (fun _ => 2) x =
      [decide (false :: x ∈ turingCompleteSepLang L),
        decide (true :: x ∈ turingCompleteSepLang L)] := by
    simp [truthTableAnswers, q]
  rw [hans]
  simp only [d, List.getD_cons_zero, List.getD_cons_succ, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    by_cases hT : List.replicate (towerTwo (tauIndex x.length)) false ∈ tallyEncode L
    · exact Or.inr (Or.inr ⟨x, rfl, hT, hx⟩)
    · exact Or.inl (Or.inl ⟨x, rfl, hT, hx⟩)
  · rintro (h0 | h1)
    · rcases h0 with ⟨x', heq, _, hx'⟩ | ⟨x', heq, _, _⟩
      · cases heq; exact hx'
      · cases heq
    · rcases h1 with ⟨x', heq, _, _⟩ | ⟨x', heq, _, hx'⟩
      · cases heq
      · cases heq; exact hx'

/-- If `L, Lᶜ ∈ NTIME(2 ^ 2 ^ 2 ^ n)`, then `turingCompleteSepLang L` is `NPTuringComplete`
(`tm.tex:195`). -/
theorem turingCompleteSepLang_npTuringComplete {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n))))
    (hLc : Lᶜ ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n)))) :
    NPTuringComplete encBits (turingCompleteSepLang L) :=
  ⟨turingCompleteSepLang_mem_NP hL hLc,
    satBits_npHard.polyTimeTuringHard_of_turing
      (turingCompleteSepLang_two_tt_reducible L).polyTimeTuringReducible⟩

/-! ### Observation `\label{easyobs}` (`tm.tex:204-207`) -/

/-- **Observation `\label{easyobs}`** (`tm.tex:204-207`):
If `f` reduces `{0}*` to `turingCompleteSepLang L` and `f(0 ^ t_i) = b :: y`, then
`0 ^ t_{τ(|y|)} ∈ T_L` if and only if `b = true`. -/
theorem observation_easyobs {L : Set (List Bool)} {f : List Bool → List Bool}
    (hf_red : ∀ w, w ∈ zeroStar ↔ f w ∈ turingCompleteSepLang L)
    {i : ℕ} {b : Bool} {y : List Bool}
    (hf_eq : f (List.replicate (towerTwo i) false) = b :: y) :
    List.replicate (towerTwo (tauIndex y.length)) false ∈ tallyEncode L ↔ b = true := by
  have hmem0 : List.replicate (towerTwo i) false ∈ zeroStar := by
    intro c hc; exact List.eq_of_mem_replicate hc
  have hmemA : b :: y ∈ turingCompleteSepLang L := hf_eq ▸ (hf_red _).1 hmem0
  cases b
  · rcases hmemA with ⟨x, heq, hnot, _⟩ | ⟨x, heq, _, _⟩
    · cases heq
      exact ⟨fun h => (hnot h).elim, fun h => (Bool.false_ne_true h).elim⟩
    · cases heq
  · rcases hmemA with ⟨x, heq, _, _⟩ | ⟨x, heq, hmem, _⟩
    · cases heq
    · cases heq
      exact ⟨fun _ => rfl, fun _ => hmem⟩

/-! ### Block-partition partial decider helpers for Lemma `\label{lm:3_5}` -/

private def towerTwoCap (i P : ℕ) : ℕ :=
  (fun st => min (st * st) P)^[i] (min 2 P)

private lemma towerTwoCap_le (i P : ℕ) : towerTwoCap i P ≤ P := by
  induction i with
  | zero => exact Nat.min_le_right 2 P
  | succ i _ =>
    dsimp only [towerTwoCap]
    rw [Function.iterate_succ_apply']
    exact Nat.min_le_right _ P

private lemma towerTwoCap_eq {i P : ℕ} (h : towerTwo i ≤ P) : towerTwoCap i P = towerTwo i := by
  induction i with
  | zero =>
    dsimp only [towerTwoCap]
    exact Nat.min_eq_left h
  | succ i ih =>
    dsimp only [towerTwoCap]
    rw [Function.iterate_succ_apply']
    have hi : towerTwo i ≤ P := (towerTwo_strictMono (Nat.lt_succ_self i)).le.trans h
    rw [show (fun st => min (st * st) P)^[i] (min 2 P) = towerTwo i from ih hi]
    exact Nat.min_eq_left h

private lemma computableInPolyTime_towerTwoCap :
    ComputableInPolyTime (fun p : ℕ × ℕ => towerTwoCap p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encQ := encPair encUnary encUnary
  let step (P st : ℕ) : ℕ := min (st * st) P
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => step p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
    ((unary_mul' (snd encUnary encUnary) (snd encUnary encUnary)).prod
      (fst encUnary encUnary)).trans unary_min
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 2 p.2) encQ encUnary :=
    ((const 2).prod (snd encUnary encUnary)).trans unary_min
  have hloop := iterateWith_spec (encIn := encQ) (encPar := encUnary) (encState := encUnary)
    (par := Prod.snd) (count := Prod.fst) (init := fun p => min 2 p.2) (step := step)
    (snd encUnary encUnary) (fst encUnary encUnary) hinit hstep
    (fun p _ st => st ≤ p.2)
    (fun p => Nat.min_le_right 2 p.2)
    (fun _ _ _ _ _ => Nat.min_le_right _ _)
    (snd encUnary encUnary).polyBounded
    (fun _ _ _ _ hst => by simpa [encUnary_apply] using hst)
  exact hloop.1

private def blockStart (step j : ℕ) : ℕ :=
  let l := Nat.log 2 (j + 1)
  let s := minTwoPow l (j + 1) - 1
  s + ((j - s) / step) * step

private lemma blockStart_le (step j : ℕ) : blockStart step j ≤ j := by
  dsimp only [blockStart]
  have h2l : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero j)
  have h1 : 1 ≤ 2 ^ Nat.log 2 (j + 1) := Nat.one_le_two_pow
  rw [minTwoPow_eq h2l]
  have hdiv : ((j - (2 ^ Nat.log 2 (j + 1) - 1)) / step) * step ≤
      j - (2 ^ Nat.log 2 (j + 1) - 1) :=
    Nat.div_mul_le_self _ step
  omega

private lemma blockStart_eq_of_mem {step l j : ℕ}
    (hlo : 2 ^ l - 1 ≤ j) (hhi : j ≤ 2 ^ (l + 1) - 2) :
    blockStart step j = (2 ^ l - 1) + ((j - (2 ^ l - 1)) / step) * step := by
  have hpos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hlog : Nat.log 2 (j + 1) = l := by
    refine (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).2 ⟨by omega, ?_⟩
    rw [pow_succ]; omega
  dsimp only [blockStart]
  rw [hlog, minTwoPow_eq (by omega)]

private lemma computableInPolyTime_blockStart (step : ℕ) :
    ComputableInPolyTime (blockStart step) encUnary encUnary := by
  have hj1 : ComputableInPolyTime (fun j : ℕ => j + 1) encUnary encUnary :=
    unary_add' id' (const 1)
  have hl := hj1.trans unary_log_two
  have hs := unary_sub' ((hl.prod hj1).trans computableInPolyTime_minTwoPow) (const 1)
  have hq := ((unary_sub' id' hs).prod (const step)).trans computableInPolyTime_unaryDiv
  exact unary_add' hs (unary_mul' hq (const step))

private lemma poly_le_qp_const (c_p d_p : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, c_p * (n + 1) ^ d_p ≤ K * 2 ^ (Nat.log 2 (n + 2)) ^ 2 + K := by
  let N₀ := 2 ^ (2 * d_p + 4)
  refine ⟨c_p * (N₀ + 1) ^ d_p + c_p + 1, fun n => ?_⟩
  by_cases hn : n < N₀
  · have h1 : (n + 1) ^ d_p ≤ (N₀ + 1) ^ d_p := Nat.pow_le_pow_left (by omega) d_p
    have h2 : c_p * (n + 1) ^ d_p ≤ c_p * (N₀ + 1) ^ d_p := Nat.mul_le_mul_left c_p h1
    omega
  · have hlog_ge : 2 * d_p + 4 ≤ Nat.log 2 (n + 2) := by
      have : 2 ^ (2 * d_p + 4) ≤ n + 2 := by dsimp [N₀] at hn; omega
      exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 this
    have hn1_le : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
      (by omega : n + 1 ≤ n + 2).trans (Nat.lt_pow_succ_log_self one_lt_two (n + 2)).le
    have hpow : (n + 1) ^ d_p ≤ 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by
      calc (n + 1) ^ d_p ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d_p := Nat.pow_le_pow_left hn1_le d_p
        _ = 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : d_p * (Nat.log 2 (n + 2) + 1) ≤ (Nat.log 2 (n + 2)) ^ 2 := by nlinarith
    have hle : (n + 1) ^ d_p ≤ 2 ^ (Nat.log 2 (n + 2)) ^ 2 :=
      hpow.trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hmul : c_p * (n + 1) ^ d_p ≤ c_p * 2 ^ (Nat.log 2 (n + 2)) ^ 2 :=
      Nat.mul_le_mul_left c_p hle
    have hcoeff : c_p ≤ c_p * (N₀ + 1) ^ d_p + c_p + 1 := by omega
    calc c_p * (n + 1) ^ d_p ≤ c_p * 2 ^ (Nat.log 2 (n + 2)) ^ 2 := hmul
      _ ≤ (c_p * (N₀ + 1) ^ d_p + c_p + 1) * 2 ^ (Nat.log 2 (n + 2)) ^ 2 :=
          Nat.mul_le_mul_right _ hcoeff
      _ ≤ _ := Nat.le_add_right _ _

private lemma poly_of_qp_le_qp (c_f C D : ℕ) (hcf : 2 ≤ c_f) :
    ∃ K : ℕ, ∀ n : ℕ,
      C * (2 ^ (Nat.log 2 (n + 2)) ^ c_f + n + 2) ^ D ≤
        K * 2 ^ (Nat.log 2 (n + 2)) ^ (c_f + 2) + K := by
  let M₀ := 2 ^ (4 * D + 8)
  refine ⟨C * (2 ^ (Nat.log 2 (M₀ + 2)) ^ c_f + M₀ + 2) ^ D + C + 1, fun n => ?_⟩
  by_cases hn : n ≤ M₀
  · have hlog : Nat.log 2 (n + 2) ≤ Nat.log 2 (M₀ + 2) := Nat.log_mono_right (by omega)
    have hpow : 2 ^ (Nat.log 2 (n + 2)) ^ c_f ≤ 2 ^ (Nat.log 2 (M₀ + 2)) ^ c_f :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hlog c_f)
    have hle : C * (2 ^ (Nat.log 2 (n + 2)) ^ c_f + n + 2) ^ D ≤
        C * (2 ^ (Nat.log 2 (M₀ + 2)) ^ c_f + M₀ + 2) ^ D :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
    omega
  · set L := Nat.log 2 (n + 2)
    have hL_ge : 4 * D + 8 ≤ L := by
      have : 2 ^ (4 * D + 8) ≤ n + 2 := by dsimp [M₀] at hn; omega
      exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 this
    have hn2_le : n + 2 ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self one_lt_two (n + 2)).le
    have hL1_le : L + 1 ≤ L ^ c_f := by
      have hsq : L + 1 ≤ L ^ 2 := by nlinarith
      exact hsq.trans (Nat.pow_le_pow_right (by omega) hcf)
    have hbase : 2 ^ L ^ c_f + n + 2 ≤ 2 ^ (L ^ c_f + 1) := by
      have h1 : n + 2 ≤ 2 ^ L ^ c_f := hn2_le.trans (Nat.pow_le_pow_right (by norm_num) hL1_le)
      rw [pow_succ, mul_two]; omega
    have hpow : (2 ^ L ^ c_f + n + 2) ^ D ≤ 2 ^ (D * (L ^ c_f + 1)) := by
      calc (2 ^ L ^ c_f + n + 2) ^ D ≤ (2 ^ (L ^ c_f + 1)) ^ D := Nat.pow_le_pow_left hbase D
        _ = 2 ^ (D * (L ^ c_f + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : D * (L ^ c_f + 1) ≤ L ^ (c_f + 2) := by
      have h1 : 1 ≤ L ^ c_f := Nat.one_le_pow _ _ (by omega)
      have h2 : D * (L ^ c_f + 1) ≤ (2 * D) * L ^ c_f := by nlinarith
      have h3 : 2 * D ≤ L ^ 2 := by nlinarith
      calc D * (L ^ c_f + 1) ≤ (2 * D) * L ^ c_f := h2
        _ ≤ L ^ 2 * L ^ c_f := Nat.mul_le_mul_right _ h3
        _ = L ^ (c_f + 2) := by rw [← pow_add, add_comm]
    have hle := hpow.trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hmul : C * (2 ^ L ^ c_f + n + 2) ^ D ≤ C * 2 ^ L ^ (c_f + 2) :=
      Nat.mul_le_mul_left C hle
    have hcoeff : C ≤ C * (2 ^ (Nat.log 2 (M₀ + 2)) ^ c_f + M₀ + 2) ^ D + C + 1 := by omega
    exact (hmul.trans (Nat.mul_le_mul_right _ hcoeff)).trans (Nat.le_add_right _ _)

/-! ### Helpers for `lemma_3_5` -/

private lemma card_div_two_pow_ge_of_block {step B C l : ℕ}
    (hstep : 0 < step) (h2B : 2 ^ l ≤ 2 * step * B) (hBC : B ≤ C) :
    (1 : ℝ) / (2 * (step : ℝ)) ≤ (C : ℝ) / (2 : ℝ) ^ l := by
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hden_pos : (0 : ℝ) < 2 * (step : ℝ) := by positivity
  rw [div_le_div_iff₀ hden_pos h2l_pos, one_mul]
  have hle : 2 ^ l ≤ C * (2 * step) := by
    have : 2 * step * B ≤ 2 * step * C := Nat.mul_le_mul_left (2 * step) hBC
    calc 2 ^ l ≤ 2 * step * B := h2B
      _ ≤ 2 * step * C := this
      _ = C * (2 * step) := mul_comm _ _
  exact_mod_cast hle

private lemma lift_one_bit_eee_to_log {k_e : ℕ} (adv1 : ℕ → Bool)
    (alg' : Bool × List Bool → Bool)
    (halg'_dt : {q : Bool × List Bool | alg' q = true} ∈
      DTIME (encPair encBool encBits) (fun N => 2 ^ (2 ^ (2 ^ (k_e * (N + 1)))))) :
    let adv (l : ℕ) : List Bool := [adv1 l]
    let g (p : List Bool × List Bool) : Bool := alg' (p.1.getD 0 false, p.2)
    IsLogAdvice adv ∧ IsEEEComputablePair g := by
  intro adv g
  refine ⟨⟨1, fun l => by simp [adv]⟩, ?_⟩
  let mapP : List Bool × List Bool → Bool × List Bool := fun p => (p.1.getD 0 false, p.2)
  have hmap_poly :
      ComputableInPolyTime mapP (encPair encBits encBits) (encPair encBool encBits) :=
    (bitsGetDWithInput (fst encBits encBits) (const 0) false).prod (snd encBits encBits)
  obtain ⟨Tm, Sm, hTm, hSm, hmapO⟩ := hmap_poly.exists_computableInO
  obtain ⟨cm, dm, hcm⟩ := hTm.exists_le
  let k_g : ℕ := 2 * k_e + 4
  have hpre : mapP ⁻¹' {q : Bool × List Bool | alg' q = true} ∈
      DTIME (encPair encBits encBits)
        (fun N => cm * (N + 1) ^ dm + 2 ^ (2 ^ (2 ^ (k_e * (N + 4))))) := by
    refine preimage_mem_DTIME halg'_dt hmapO (C := 1) fun p => ?_
    have hlen : (encPair encBool encBits (mapP p)).length + 1 ≤
        (encPair encBits encBits p).length + 4 := by
      simp only [mapP, length_encPair, encBool_apply, List.length_singleton, encBits_apply]
      omega
    have h1 : Tm p ≤ cm * ((encPair encBits encBits p).length + 1) ^ dm := hcm p
    have h2 : 2 ^ (2 ^ (2 ^ (k_e * ((encPair encBool encBits (mapP p)).length + 1)))) ≤
        2 ^ (2 ^ (2 ^ (k_e * ((encPair encBits encBits p).length + 4)))) :=
      tower3_mono (Nat.mul_le_mul_left k_e hlen)
    simp only [one_mul]; omega
  have hev : ∀ᶠ N : ℕ in atTop,
      cm * (N + 1) ^ dm + 2 ^ (2 ^ (2 ^ (k_e * (N + 4)))) ≤ 2 ^ (2 ^ (2 ^ (k_g * N))) := by
    set Bm := Nat.log 2 (cm + 2) + 1 + dm
    refine eventually_atTop.2 ⟨Bm + 8, fun N hN => ?_⟩
    have hM : 2 ≤ k_g * N := by dsimp [k_g]; nlinarith
    have h1 : cm * (N + 1) ^ dm ≤ 2 ^ (2 ^ (2 ^ (k_g * N - 2))) := by
      have hp := poly_le_two_pow_lin cm dm N
      have hlog : Nat.log 2 (cm + 1) ≤ Nat.log 2 (cm + 2) := Nat.log_mono_right (by omega)
      have hle1 : Nat.log 2 (cm + 1) + 1 + dm ≤ Bm := by dsimp [Bm]; omega
      have hN_pow : N + 1 ≤ 2 ^ N := by have : N < 2 ^ N := Nat.lt_two_pow_self; omega
      have hle3 : (Nat.log 2 (cm + 1) + 1 + dm) * (N + 1) ≤ 2 ^ (2 * N) := by
        calc (Nat.log 2 (cm + 1) + 1 + dm) * (N + 1)
            ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
          _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hN_pow hN_pow
          _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
      have hle4 : 2 * N ≤ 2 ^ (k_g * N - 2) := by
        have hN8 : 8 ≤ N := by omega
        have hsub : 2 * N + 2 ≤ k_g * N := by dsimp [k_g]; nlinarith
        exact (by omega : 2 * N ≤ k_g * N - 2).trans Nat.lt_two_pow_self.le
      exact hp.trans (Nat.pow_le_pow_right (by norm_num)
        (hle3.trans (Nat.pow_le_pow_right (by norm_num) hle4)))
    have h2 : 2 ^ (2 ^ (2 ^ (k_e * (N + 4)))) ≤ 2 ^ (2 ^ (2 ^ (k_g * N - 2))) := by
      have hN8 : 8 ≤ N := by omega
      have hsub : k_e * (N + 4) + 2 ≤ k_g * N := by dsimp [k_g]; nlinarith
      exact tower3_mono (by omega)
    have hsum4 := four_mul_tower3_le hM
    omega
  exact ⟨k_g, DTIME_mono_of_eventually_le hev hpre⟩

private lemma qpli_partial_decider_ft {f prep : List Bool → List Bool}
    {post : List Bool × List Bool → Option Bool} {c_p d_p c_f : ℕ}
    (hd_p1 : 1 ≤ d_p) (hc_f2 : 2 ≤ c_f)
    (hlen_f : ∀ w : List Bool, (f w).length ≤ c_p * (w.length + 1) ^ d_p)
    (hprep_len : ∀ w : List Bool, (prep w).length ≤ w.length)
    (hfO : ComputableInO f encBits encBits
      (fun w => 2 ^ (Nat.log 2 (w.length + 2)) ^ c_f)
      (fun w => 2 ^ (Nat.log 2 (w.length + 2)) ^ c_f))
    (hprep_poly : ComputableInPolyTime prep encBits encBits)
    (hpost_poly : ComputableInPolyTime post (encPair encBits encBits) (encOption encBool)) :
    ∃ c : ℕ, (fun w => post (w, f (prep w))) ∈ FTIME encBits (encOption encBool)
      (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ c) := by
  let tQP (n : ℕ) : ℕ := 2 ^ (Nat.log 2 (n + 2)) ^ c_f
  obtain ⟨Tp, Sp, hTp, hSp, hprepO⟩ := hprep_poly.exists_computableInO
  obtain ⟨Tq, Sq, hTq, hSq, hpostO⟩ := hpost_poly.exists_computableInO
  have hfprepO := hfO.comp hprepO
  have hidO : ComputableInO (fun w : List Bool => w) encBits encBits
      (fun w => w.length) (fun w => w.length) :=
    ComputableInO.of_eq (encIn := encBits) (encMid := encBits) fun _ => rfl
  have halgO := hpostO.comp (hidO.prod hfprepO)
  obtain ⟨cp, dp, hcp⟩ := hTp.exists_le
  obtain ⟨cq, dq, hcq⟩ := hTq.exists_le
  obtain ⟨Calg, ⟨kM, QM, _, tmM, htmM⟩, _⟩ := halgO
  let D_tot : ℕ := max dp dq + 2
  let C_tot : ℕ := Calg * (cp + cq + 4) * (c_p + 4) ^ D_tot * 16 ^ D_tot + Calg + 8
  obtain ⟨K_fin, hK_fin⟩ := poly_of_qp_le_qp c_f C_tot (D_tot * d_p + D_tot) hc_f2
  have htqp_mono (w : List Bool) : tQP (prep w).length ≤ tQP w.length :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_left (Nat.log_mono_right (by have := hprep_len w; omega)) c_f)
  have harg_len (w : List Bool) :
      (encPair encBits encBits (w, f (prep w))).length + 1 ≤
        2 * w.length + 1 + c_p * (w.length + 1) ^ d_p + 1 := by
    simp only [length_encPair, encBits_apply]
    have h1 := hlen_f (prep w)
    have h2 : (prep w).length + 1 ≤ w.length + 1 := Nat.add_le_add_right (hprep_len w) 1
    have h3 : c_p * ((prep w).length + 1) ^ d_p ≤ c_p * (w.length + 1) ^ d_p :=
      Nat.mul_le_mul_left c_p (Nat.pow_le_pow_left h2 d_p)
    omega
  have hbound_w (w : List Bool) :
      Calg * ((w.length + (Tp w + tQP (prep w).length) + Tq (w, f (prep w))) + 1) ≤
        K_fin * 2 ^ (Nat.log 2 (w.length + 2)) ^ (c_f + 2) + K_fin := by
    set B := tQP w.length + w.length + 2
    have hB1 : 1 ≤ B := by omega
    have hTp_le : Tp w ≤ cp * B ^ D_tot := by
      calc Tp w ≤ cp * (w.length + 1) ^ dp := hcp w
        _ ≤ cp * B ^ dp := Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
        _ ≤ cp * B ^ D_tot :=
            Nat.mul_le_mul_left cp (Nat.pow_le_pow_right hB1 (by dsimp [D_tot]; omega))
    have harg_B : (encPair encBits encBits (w, f (prep w))).length + 1 ≤
        (c_p + 4) * B ^ d_p := by
      have h1 := harg_len w
      have h2 : (w.length + 1) ^ d_p ≤ B ^ d_p := Nat.pow_le_pow_left (by omega) d_p
      have h3 : 2 * w.length + 2 ≤ 4 * B ^ d_p := by
        have : B ≤ B ^ d_p := Nat.le_self_pow (by omega) B
        omega
      nlinarith
    have hTq_le : Tq (w, f (prep w)) ≤ cq * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p) := by
      calc Tq (w, f (prep w))
          ≤ cq * ((c_p + 4) * B ^ d_p) ^ dq :=
            (hcq _).trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left harg_B dq))
        _ ≤ cq * ((c_p + 4) * B ^ d_p) ^ D_tot :=
            Nat.mul_le_mul_left cq (Nat.pow_le_pow_right (by nlinarith) (by dsimp [D_tot]; omega))
        _ = cq * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p) := by
            rw [mul_pow, ← pow_mul, mul_comm d_p D_tot, mul_assoc]
    have hB_pow : B ^ D_tot ≤ B ^ (D_tot * d_p + D_tot) :=
      Nat.pow_le_pow_right hB1 (Nat.le_add_left _ _)
    have hB_pow2 : B ^ (D_tot * d_p) ≤ B ^ (D_tot * d_p + D_tot) :=
      Nat.pow_le_pow_right hB1 (Nat.le_add_right _ _)
    have hB_le : B ≤ B ^ (D_tot * d_p + D_tot) :=
      Nat.le_self_pow (by dsimp [D_tot]; omega) B
    have hcp_ge : 1 ≤ (c_p + 4) ^ D_tot := Nat.one_le_pow _ _ (by omega)
    have h16_ge : 1 ≤ 16 ^ D_tot := Nat.one_le_pow _ _ (by norm_num)
    have hsum : w.length + (Tp w + tQP (prep w).length) + Tq (w, f (prep w)) + 1 ≤
        (cp + cq + 4) * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by
      have ht1 : w.length + tQP (prep w).length + 1 ≤ B := by
        have := htqp_mono w; omega
      have ht2 : Tp w ≤ cp * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by
        calc Tp w ≤ cp * B ^ D_tot := hTp_le
          _ ≤ cp * B ^ (D_tot * d_p + D_tot) := Nat.mul_le_mul_left cp hB_pow
          _ = cp * 1 * B ^ (D_tot * d_p + D_tot) := by ring
          _ ≤ cp * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cp hcp_ge)
      have ht3 : Tq (w, f (prep w)) ≤ cq * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) :=
        hTq_le.trans (Nat.mul_le_mul_left _ hB_pow2)
      have ht4 : B ≤ 4 * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by
        calc B ≤ B ^ (D_tot * d_p + D_tot) := hB_le
          _ ≤ 4 * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) :=
              Nat.le_mul_of_pos_left _ (by nlinarith)
      calc w.length + (Tp w + tQP (prep w).length) + Tq (w, f (prep w)) + 1
          = (w.length + tQP (prep w).length + 1) + Tp w + Tq (w, f (prep w)) := by omega
        _ ≤ 4 * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) +
            cp * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) +
            cq * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by omega
        _ = (cp + cq + 4) * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by ring
    have hfin : Calg * (w.length + (Tp w + tQP (prep w).length) + Tq (w, f (prep w)) + 1) ≤
        C_tot * B ^ (D_tot * d_p + D_tot) := by
      calc Calg * (w.length + (Tp w + tQP (prep w).length) + Tq (w, f (prep w)) + 1)
          ≤ Calg * ((cp + cq + 4) * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot)) :=
            Nat.mul_le_mul_left Calg hsum
        _ = Calg * (cp + cq + 4) * (c_p + 4) ^ D_tot * B ^ (D_tot * d_p + D_tot) := by ring
        _ ≤ C_tot * B ^ (D_tot * d_p + D_tot) := by
            refine Nat.mul_le_mul_right _ ?_
            have : Calg * (cp + cq + 4) * (c_p + 4) ^ D_tot ≤
                Calg * (cp + cq + 4) * (c_p + 4) ^ D_tot * 16 ^ D_tot :=
              Nat.le_mul_of_pos_right _ h16_ge
            dsimp [C_tot]; omega
    exact hfin.trans (hK_fin w.length)
  have hts_alg :
      ComputableInTimeAndSpace (fun w => post (w, f (prep w))) encBits (encOption encBool)
      (fun w => K_fin * 2 ^ (Nat.log 2 (w.length + 2)) ^ (c_f + 2) + K_fin)
      (fun w => Calg * ((w.length + (Sp w + tQP (prep w).length) + Sq (w, f (prep w))) + 1)) :=
    ⟨kM, QM, inferInstance, tmM, fun w =>
      ⟨(htmM w).1, (htmM w).2.1.mono (hbound_w w), (htmM w).2.2⟩⟩
  obtain ⟨c_sp, hlin_alg⟩ := hts_alg.exists_space_linear
  exact ⟨c_f + 2, K_fin, K_fin, fun n =>
    c_sp * (K_fin * 2 ^ (Nat.log 2 (n + 2)) ^ (c_f + 2) + K_fin) + c_sp, hlin_alg⟩

/-! ### Main Theorem: Lemma `\label{lm:3_5}` (`tm.tex:36-41, 169-234`) -/

/-- **Lemma `\label{lm:3_5}`** (`tm.tex:36-41`):
If `(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, then there exists a language `A` that is `NPTuringComplete`
(in fact `2-tt`-complete for `NP`) but not complete for `NP` via quasipolynomial-time,
polynomially bounded, length-increasing reductions (`¬ NPCompleteViaQPLI A`). -/
theorem lemma_3_5 (hHyp : ∃ H ∈ NEEE ∩ coNEEE, H ∉ EEELog) :
    ∃ A : Set (List Bool),
      NPTuringComplete encBits A ∧
      PolyTimeKTruthTableReducible 2 encBits encBits satBits A ∧
      ¬ NPCompleteViaQPLI A := by
  classical
  obtain ⟨L, hL_nt, hLc_nt, hL_hard⟩ := lemma_3_4 hHyp
  refine ⟨turingCompleteSepLang L, turingCompleteSepLang_npTuringComplete hL_nt hLc_nt,
    turingCompleteSepLang_two_tt_reducible L, ?_⟩
  intro hQPLI
  obtain ⟨f, hf_qp, ⟨p_f, hp_f⟩, hf_li, hf_red⟩ := hQPLI.2 zeroStar zeroStar_mem_NP
  -- Extract degree bound `(f w).length ≤ c_p * (w.length + 1) ^ d_p`
  have hpoly_f : ∃ c_p d_p : ℕ, 1 ≤ d_p ∧
      ∀ w : List Bool, (f w).length ≤ c_p * (w.length + 1) ^ d_p := by
    let deg := max p_f.natDegree 1
    let coeffSum := (Finset.range (p_f.natDegree + 1)).sum fun i => p_f.coeff i
    refine ⟨coeffSum + 1, deg, le_max_right _ _, fun w => ?_⟩
    refine (hp_f w).trans ?_
    rw [Polynomial.eval_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (p_f.natDegree + 1), p_f.coeff i * w.length ^ i ≤
        coeffSum * (w.length + 1) ^ deg := by
      calc ∑ i ∈ Finset.range (p_f.natDegree + 1), p_f.coeff i * w.length ^ i
          ≤ ∑ i ∈ Finset.range (p_f.natDegree + 1), p_f.coeff i * (w.length + 1) ^ deg := by
            refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
            have hi_le : i ≤ deg :=
              (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans (le_max_left _ _)
            exact (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
              (Nat.pow_le_pow_right (by omega) hi_le)
        _ = coeffSum * (w.length + 1) ^ deg := by rw [← Finset.sum_mul]
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨c_p, d_p, hd_p1, hlen_f⟩ := hpoly_f
  -- Upgrade `f` to `ComputableInO` in time & space `2 ^ (log (|w| + 2)) ^ c_f` with `2 ≤ c_f`
  obtain ⟨c_f0, hf_ft⟩ := hf_qp
  let c_f : ℕ := max c_f0 2
  have hc_f2 : 2 ≤ c_f := le_max_right _ _
  have hf_ft' : f ∈ FTIME encBits encBits (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ c_f) :=
    FTIME_mono (fun n => Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right
      ((Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega : 2 ^ 1 ≤ n + 2))
      (le_max_left _ _))) hf_ft
  obtain ⟨cf1, cf2, sf, hf_ts⟩ := hf_ft'
  obtain ⟨c_lin, hf_lin⟩ := hf_ts.exists_space_linear
  obtain ⟨K_len, hK_len⟩ := poly_le_qp_const c_p d_p
  let tQP (n : ℕ) : ℕ := 2 ^ (Nat.log 2 (n + 2)) ^ c_f
  have hfO : ComputableInO f encBits encBits (fun w => tQP w.length) (fun w => tQP w.length) := by
    let Kf := (c_lin + 1) * (cf1 + cf2 + 2) + K_len + 4
    refine ComputableInO.of_bounds hf_lin Kf (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · dsimp only [tQP, encBits_apply]
      set T := 2 ^ (Nat.log 2 (w.length + 2)) ^ c_f
      have h1 : cf1 * T + cf2 ≤ (cf1 + cf2 + 2) * (T + 1) := by nlinarith
      have h2 : cf1 + cf2 + 2 ≤ Kf := by dsimp [Kf]; nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · dsimp only [tQP, encBits_apply]
      set T := 2 ^ (Nat.log 2 (w.length + 2)) ^ c_f
      have h0 : cf1 * T + cf2 + 1 ≤ (cf1 + cf2 + 2) * (T + 1) := by nlinarith
      have h1 : c_lin * (cf1 * T + cf2) + c_lin ≤ c_lin * ((cf1 + cf2 + 2) * (T + 1)) := by
        calc c_lin * (cf1 * T + cf2) + c_lin
            = c_lin * (cf1 * T + cf2 + 1) := by ring
          _ ≤ c_lin * ((cf1 + cf2 + 2) * (T + 1)) := Nat.mul_le_mul_left c_lin h0
      have h2 : c_lin * (cf1 + cf2 + 2) ≤ Kf := by
        have : c_lin * (cf1 + cf2 + 2) ≤ (c_lin + 1) * (cf1 + cf2 + 2) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        dsimp [Kf]; omega
      calc c_lin * (cf1 * T + cf2) + c_lin
          ≤ c_lin * ((cf1 + cf2 + 2) * (T + 1)) := h1
        _ = c_lin * (cf1 + cf2 + 2) * (T + 1) := (mul_assoc _ _ _).symm
        _ ≤ Kf * (T + 1) := Nat.mul_le_mul_right _ h2
    · dsimp only [tQP, encBits_apply]
      have h1 := (hlen_f w).trans (hK_len w.length)
      have h2 : 2 ^ (Nat.log 2 (w.length + 2)) ^ 2 ≤ 2 ^ (Nat.log 2 (w.length + 2)) ^ c_f :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right
          ((Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)) hc_f2)
      have h3 : K_len * 2 ^ (Nat.log 2 (w.length + 2)) ^ 2 + K_len ≤
          K_len * (2 ^ (Nat.log 2 (w.length + 2)) ^ c_f + 1) := by nlinarith
      have h4 : K_len ≤ Kf := by dsimp [Kf]; omega
      exact h1.trans (h3.trans (Nat.mul_le_mul_right _ h4))
  -- Choose block step size `step` so `a ≤ tauIndex |y| < a + step` whenever `f (0^{t_a}) = b :: y`
  let step : ℕ := Nat.log 2 (Nat.log 2 (c_p + 2) + 2 * d_p + 4) + 4
  have hstep_ge : 4 ≤ step := by dsimp [step]; omega
  have hstep_bound (a : ℕ) (b : Bool) (y : List Bool)
      (hfy : f (List.replicate (towerTwo a) false) = b :: y) :
      a ≤ tauIndex y.length ∧ tauIndex y.length < a + step := by
    have hli := hf_li (List.replicate (towerTwo a) false)
    rw [hfy, List.length_cons, List.length_replicate] at hli
    have hta_ge2 : 2 ≤ towerTwo a := by
      rw [towerTwo_eq]; exact Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos a)) 2
    have hy_ge : towerTwo a ≤ y.length := by omega
    have hlo : a ≤ tauIndex y.length := (towerTwo_le_iff_le_tauIndex (by omega) a).1 hy_ge
    have hhi : tauIndex y.length < a + step := by
      by_contra hge
      push Not at hge
      have hge_len : towerTwo (a + step) ≤ y.length :=
        (towerTwo_le_iff_le_tauIndex (by omega) (a + step)).2 hge
      have hup := hlen_f (List.replicate (towerTwo a) false)
      rw [hfy, List.length_cons, List.length_replicate] at hup
      have hcp_le : c_p ≤ 2 ^ (Nat.log 2 (c_p + 2) + 1) :=
        (by omega : c_p ≤ c_p + 2).trans (Nat.lt_pow_succ_log_self one_lt_two _).le
      have hta1 : towerTwo a + 1 ≤ 2 ^ (2 * 2 ^ a) := by
        rw [towerTwo_eq, two_mul, pow_add]
        have : 2 ≤ 2 ^ 2 ^ a := by rw [← towerTwo_eq]; exact hta_ge2
        nlinarith
      have hup2 : c_p * (towerTwo a + 1) ^ d_p ≤
          2 ^ ((Nat.log 2 (c_p + 2) + 1 + 2 * d_p) * 2 ^ a) := by
        calc c_p * (towerTwo a + 1) ^ d_p
            ≤ 2 ^ (Nat.log 2 (c_p + 2) + 1) * (2 ^ (2 * 2 ^ a)) ^ d_p :=
              Nat.mul_le_mul hcp_le (Nat.pow_le_pow_left hta1 d_p)
          _ = 2 ^ (Nat.log 2 (c_p + 2) + 1 + 2 * d_p * 2 ^ a) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ ((Nat.log 2 (c_p + 2) + 1 + 2 * d_p) * 2 ^ a) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
              nlinarith
      have hexp_lt : (Nat.log 2 (c_p + 2) + 1 + 2 * d_p) * 2 ^ a < 2 ^ (a + step) := by
        have hlt : Nat.log 2 (c_p + 2) + 2 * d_p + 4 < 2 ^ (step - 3) := by
          have : step - 3 = Nat.log 2 (Nat.log 2 (c_p + 2) + 2 * d_p + 4) + 1 := by
            dsimp [step]; omega
          rw [this]
          exact Nat.lt_pow_succ_log_self one_lt_two _
        have hpow_le : 2 ^ (step - 3) ≤ 2 ^ step :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_add, mul_comm (2 ^ a)]
        exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega) hpow_le) (Nat.two_pow_pos a)
      have hlt_tower : c_p * (towerTwo a + 1) ^ d_p < towerTwo (a + step) :=
        calc c_p * (towerTwo a + 1) ^ d_p
            ≤ 2 ^ ((Nat.log 2 (c_p + 2) + 1 + 2 * d_p) * 2 ^ a) := hup2
          _ < 2 ^ (2 ^ (a + step)) := Nat.pow_lt_pow_right one_lt_two hexp_lt
          _ = towerTwo (a + step) := (towerTwo_eq _).symm
      omega
    exact ⟨hlo, hhi⟩
  -- Build the quasipolynomial-time partial decider `alg : List Bool → Option Bool` for `T_L`
  let l₀ : ℕ := Nat.log 2 (2 * step) + 1
  let table : List Bool := (List.range (2 ^ l₀)).map fun j => decide (bitsOfRank j ∈ L)
  have htable_len : table.length = 2 ^ l₀ := by simp [table]
  let prep (w : List Bool) : List Bool :=
    w.take (towerTwoCap (blockStart step (tauIndex w.length)) w.length)
  let post (p : List Bool × List Bool) : Option Bool :=
    let j := tauIndex p.1.length
    if j < 2 ^ l₀ then some (table.getD j false)
    else
      if p.2.length = 0 then none
      else if tauIndex (p.2.drop 1).length = j then some (p.2.getD 0 false)
      else none
  let alg (w : List Bool) : Option Bool := post (w, f (prep w))
  have hprep_poly : ComputableInPolyTime prep encBits encBits := by
    have htau : ComputableInPolyTime (fun w : List Bool => tauIndex w.length) encBits encUnary :=
      (length_bits.trans unary_log_two).trans unary_log_two
    have ha := htau.trans (computableInPolyTime_blockStart step)
    have hta := (ha.prod length_bits).trans computableInPolyTime_towerTwoCap
    exact bitsTakeWithInput id' hta
  have hpost_poly : ComputableInPolyTime post (encPair encBits encBits) (encOption encBool) := by
    let encP := encPair encBits encBits
    have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
      fst encBits encBits
    have hout : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
      snd encBits encBits
    have hj : ComputableInPolyTime (fun p : List Bool × List Bool => tauIndex p.1.length)
        encP encUnary :=
      ((hw.trans length_bits).trans unary_log_two).trans unary_log_two
    have hsmall_cond := unary_lt' hj (const (2 ^ l₀))
    have htab_bit := bitsGetDWithInput (const table) hj false
    have hsmall_val : ComputableInPolyTime
        (fun p : List Bool × List Bool => some (table.getD (tauIndex p.1.length) false))
        encP (encOption encBool) :=
      htab_bit.trans (ComputableInPolyTime.optionSome encBool)
    have hempty := decide_eq' (hout.trans length_bits) (const 0)
    have hy_tau : ComputableInPolyTime
        (fun p : List Bool × List Bool => tauIndex (p.2.drop 1).length) encP encUnary :=
      (((bitsDropWithInput hout (const 1)).trans length_bits).trans unary_log_two).trans
        unary_log_two
    have hmatch := decide_eq' hy_tau hj
    have hbit_some : ComputableInPolyTime
        (fun p : List Bool × List Bool => some (p.2.getD 0 false)) encP (encOption encBool) :=
      (bitsGetDWithInput hout (const 0) false).trans (ComputableInPolyTime.optionSome encBool)
    have hinner := ite_decide hmatch hbit_some (const none)
    have hlarge := ite_decide hempty (const none) hinner
    exact ite_decide hsmall_cond hsmall_val hlarge
  have halg_qp : ∃ c : ℕ, alg ∈ FTIME encBits (encOption encBool)
      (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ c) :=
    qpli_partial_decider_ft hd_p1 hc_f2 hlen_f
      (fun w => by simp only [prep, List.length_take]; exact Nat.min_le_right _ _)
      hfO hprep_poly hpost_poly
  -- Soundness of `alg` on every `tallyBlock l`
  have hsound : ∀ l : ℕ, ∀ w ∈ tallyBlock l, ∀ b : Bool,
      alg w = some b → (b = true ↔ w ∈ tallyEncode L) := by
    intro l w hw b halg_eq
    obtain ⟨j, hj_lo, hj_hi, rfl⟩ := hw
    have htau_w : tauIndex (List.replicate (towerTwo j) false).length = j := by
      rw [List.length_replicate, tauIndex_towerTwo]
    dsimp only [alg, post] at halg_eq
    rw [htau_w] at halg_eq
    by_cases hsmall : j < 2 ^ l₀
    · rw [ite_eq_left hsmall] at halg_eq
      have hb_eq : table.getD j false = b := Option.some.inj halg_eq
      have htab : table.getD j false = decide (bitsOfRank j ∈ L) := by
        have hlt : j < table.length := by rw [htable_len]; exact hsmall
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp [table]
      rw [← hb_eq, htab, decide_eq_true_eq, mem_tallyEncode_towerTwo]
    · rw [ite_eq_right hsmall] at halg_eq
      have hprep_eq : prep (List.replicate (towerTwo j) false) =
          List.replicate (towerTwo (blockStart step j)) false := by
        dsimp only [prep]
        rw [List.length_replicate, tauIndex_towerTwo]
        have hle : towerTwo (blockStart step j) ≤ towerTwo j :=
          towerTwo_strictMono.monotone (blockStart_le step j)
        rw [towerTwoCap_eq hle, List.take_replicate, Nat.min_eq_left hle]
      rw [hprep_eq] at halg_eq
      rcases hf_eq : f (List.replicate (towerTwo (blockStart step j)) false) with _ | ⟨b', y⟩
      · rw [hf_eq] at halg_eq; simp at halg_eq
      · rw [hf_eq] at halg_eq
        simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.drop_succ_cons,
          List.drop_zero, List.getD_cons_zero] at halg_eq
        by_cases hmatch : tauIndex y.length = j
        · rw [ite_eq_left hmatch] at halg_eq
          have hb_eq : b' = b := Option.some.inj halg_eq
          rw [← hb_eq, ← hmatch]
          exact (observation_easyobs hf_red hf_eq).symm
        · rw [ite_eq_right hmatch] at halg_eq
          simp at halg_eq
  -- Fraction of `tallyBlock l` decided by `alg`: at least `1 / (2 * step)` for every `l`
  have hfrac : ∀ l : ℕ, (1 : ℝ) / (2 * (step : ℝ)) ≤
      (#(univ.filter fun x : BitString l =>
        (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome) : ℝ) /
        (2 : ℝ) ^ l := by
    intro l
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (step : ℝ)) h2l_pos]
    by_cases hl : l < l₀
    · -- All `2 ^ l` strings are decided via `table`
      have hall : ∀ x : BitString l,
          (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome = true := by
        intro x
        have hbnd := rankOfBits_bounds (List.ofFn x)
        rw [List.length_ofFn] at hbnd
        have hlt : rankOfBits (List.ofFn x) < 2 ^ l₀ := by
          have h1 : 2 ^ (l + 1) ≤ 2 ^ l₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
          have h3 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
          omega
        dsimp only [alg, post]
        rw [List.length_replicate, tauIndex_towerTwo, ite_eq_left hlt]
        rfl
      have hcard : #(univ.filter fun x : BitString l =>
          (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome) = 2 ^ l := by
        rw [Finset.filter_true_of_mem fun x _ => hall x, Finset.card_univ, BitString.card]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      have hstep1 : (1 : ℝ) ≤ 2 * (step : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * step)
      calc (1 : ℝ) * (2 : ℝ) ^ l = (2 : ℝ) ^ l := one_mul _
        _ ≤ (2 : ℝ) ^ l * (2 * (step : ℝ)) := le_mul_of_one_le_right (by positivity) hstep1
    · -- At least `2 ^ l / step` complete blocks, each yielding ≥ 1 decided string in `tallyBlock l`
      have h2l_ge : 2 * step ≤ 2 ^ l := by
        have h1 : 2 * step < 2 ^ l₀ := Nat.lt_pow_succ_log_self one_lt_two (2 * step)
        have h2 : 2 ^ l₀ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      let s := 2 ^ l - 1
      let B := 2 ^ l / step
      have hblock_hit (k : ℕ) (hk : k < B) :
          ∃ x : BitString l,
            (rankOfBits (List.ofFn x) - s) / step = k ∧
            (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome = true := by
        let a := s + k * step
        have hli := hf_li (List.replicate (towerTwo a) false)
        rcases hf_eq : f (List.replicate (towerTwo a) false) with _ | ⟨b', y⟩
        · rw [hf_eq, List.length_nil] at hli; omega
        · obtain ⟨hlo, hhi⟩ := hstep_bound a b' y hf_eq
          set j := tauIndex y.length
          have hks : (k + 1) * step ≤ 2 ^ l := by
            calc (k + 1) * step ≤ B * step := Nat.mul_le_mul_right step (by omega)
              _ ≤ 2 ^ l := Nat.div_mul_le_self (2 ^ l) step
          have hpos2l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
          have hj_lo : 2 ^ l - 1 ≤ j := by dsimp [a, s] at hlo; omega
          have hj_hi : j ≤ 2 ^ (l + 1) - 2 := by
            rw [pow_succ, mul_two]
            dsimp [a, s] at hhi
            have : k * step + step = (k + 1) * step := by ring
            omega
          let xList := bitsOfRank j
          have hxlen : xList.length = l := by
            have hlog : Nat.log 2 (j + 1) = l := by
              refine (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).2 ⟨by omega, ?_⟩
              rw [pow_succ]; omega
            rw [show xList.length = Nat.log 2 (j + 1) from length_bitsOfRank j, hlog]
          let x : BitString l := BitString.ofList l xList
          have hofFn : List.ofFn x = xList := by
            refine List.ext_getElem (by simp [hxlen]) fun i hi1 hi2 => ?_
            simp only [x, BitString.ofList, List.getElem_ofFn, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem hi2, Option.getD_some]
          have hrank : rankOfBits (List.ofFn x) = j := by rw [hofFn]; exact rankOfBits_bitsOfRank j
          have hdiv_k : (j - s) / step = k := by
            have h1 : k * step ≤ j - s := by dsimp [a] at hlo; omega
            have h2 : j - s < (k + 1) * step := by
              dsimp [a] at hhi
              have hmul : k * step + step = (k + 1) * step := by ring
              omega
            have h3 : (j - s) / step = (j - s - k * step) / step + k := by
              have heq : j - s = (j - s - k * step) + step * k := by
                have hcomm : step * k = k * step := mul_comm _ _
                omega
              conv_lhs => rw [heq]
              exact Nat.add_mul_div_left _ _ (by omega)
            have h4 : (j - s - k * step) / step = 0 := by
              refine Nat.div_eq_of_lt ?_
              have hmul : (k + 1) * step = k * step + step := by ring
              omega
            omega
          refine ⟨x, by rw [hrank]; exact hdiv_k, ?_⟩
          rw [hrank]
          dsimp only [alg, post]
          rw [List.length_replicate, tauIndex_towerTwo]
          by_cases hsmall : j < 2 ^ l₀
          · rw [ite_eq_left hsmall]; rfl
          · rw [ite_eq_right hsmall]
            have hbs : blockStart step j = a := by
              rw [blockStart_eq_of_mem hj_lo hj_hi, hdiv_k]
            have hprep_eq : prep (List.replicate (towerTwo j) false) =
                List.replicate (towerTwo a) false := by
              dsimp only [prep]
              rw [List.length_replicate, tauIndex_towerTwo, hbs]
              have hle : towerTwo a ≤ towerTwo j := towerTwo_strictMono.monotone hlo
              rw [towerTwoCap_eq hle, List.take_replicate, Nat.min_eq_left hle]
            rw [hprep_eq, hf_eq]
            simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.drop_succ_cons,
              List.drop_zero, List.getD_cons_zero]
            have hteq : tauIndex y.length = j := rfl
            rw [ite_eq_left hteq]
            rfl
      have hcard_ge : B ≤ #(univ.filter fun x : BitString l =>
          (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome) := by
        let g : ℕ → BitString l := fun k =>
          if hk : k < B then (hblock_hit k hk).choose else fun _ => false
        have hinj : Set.InjOn g (Finset.range B : Set ℕ) := by
          intro k1 hk1 k2 hk2 heq
          have h1 : k1 < B := Finset.mem_range.1 (mem_coe.1 hk1)
          have h2 : k2 < B := Finset.mem_range.1 (mem_coe.1 hk2)
          have hs1 := (hblock_hit k1 h1).choose_spec.1
          have hs2 := (hblock_hit k2 h2).choose_spec.1
          have hg1 : g k1 = (hblock_hit k1 h1).choose := by dsimp [g]; rw [dite_eq_left h1]
          have hg2 : g k2 = (hblock_hit k2 h2).choose := by dsimp [g]; rw [dite_eq_left h2]
          rw [← hs1, ← hs2, ← hg1, ← hg2, heq]
        have hmaps : Set.MapsTo g (Finset.range B : Set ℕ)
            ((univ.filter fun x : BitString l =>
              (alg (List.replicate (towerTwo (rankOfBits (List.ofFn x))) false)).isSome) :
              Set (BitString l)) := by
          intro k hk
          have hlt : k < B := Finset.mem_range.1 (mem_coe.1 hk)
          rw [mem_coe, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          dsimp [g]; rw [dite_eq_left hlt]
          exact (hblock_hit k hlt).choose_spec.2
        simpa using Finset.card_le_card_of_injOn g hmaps hinj
      have h2B : 2 ^ l ≤ 2 * step * B := by
        have h1 : 2 ^ l < (B + 1) * step := by
          have := Nat.lt_mul_div_succ (2 ^ l) (by omega : 0 < step)
          dsimp [B]; nlinarith
        have h2 : step ≤ B * step := by
          have : 1 ≤ B := (Nat.le_div_iff_mul_le (by omega : 0 < step)).2 (by omega)
          nlinarith
        nlinarith
      have hdiv := card_div_two_pow_ge_of_block (by omega) h2B hcard_ge
      rwa [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (step : ℝ))
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ l)] at hdiv
  -- Apply `lemma_3_3` to obtain a 1-bit-advice `EEE` average-case algorithm for `L`
  obtain ⟨k_e, adv1, alg', halg'_dt, hagree⟩ := lemma_3_3 halg_qp hsound hfrac
  -- Lift `(adv1, alg')` to `EEE/log`
  let adv (l : ℕ) : List Bool := [adv1 l]
  let g (p : List Bool × List Bool) : Bool := alg' (p.1.getD 0 false, p.2)
  obtain ⟨hadv_log, hg_eee⟩ := lift_one_bit_eee_to_log adv1 alg' halg'_dt
  -- Contradict `hL_hard adv g`
  have hio := hL_hard adv g hadv_log hg_eee
  obtain ⟨l, hl_ge, hl_le⟩ := Filter.frequently_atTop.1 hio (4 * step + 1)
  have hl_ag := hagree l
  have h1 : (1 : ℝ) / (l : ℝ) < (1 : ℝ) / (4 * (step : ℝ)) := by
    refine one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 4 * (step : ℝ)) ?_
    exact_mod_cast (by omega : 4 * step < l)
  have hrew : ((1 : ℝ) / (2 * (step : ℝ))) / 2 = 1 / (4 * (step : ℝ)) := by ring
  have hag_eq :
      (#(@Finset.filter (BitString l) (fun z =>
        g (adv l, List.ofFn z) = true ↔ List.ofFn z ∈ L)
        (fun _ => Classical.propDecidable _) univ) : ℝ) =
      (#(@Finset.filter (BitString l) (fun z =>
        alg' (adv1 l, List.ofFn z) = true ↔ List.ofFn z ∈ L)
        (fun _ => Classical.propDecidable _) univ) : ℝ) := rfl
  rw [hag_eq] at hl_le
  linarith

end Papers.arxiv_1001_0117
