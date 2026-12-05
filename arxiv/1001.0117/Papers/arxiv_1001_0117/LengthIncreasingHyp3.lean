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
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import Papers.arxiv_1001_0117.PippengerFischer
import Papers.arxiv_1001_0117.TwoApprox
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Length-increasing `P/poly` reductions under Hypothesis 3 (Theorem `\label{NPthm}`)

Formalizes Section 3.1 (`li.tex:34-132`): if there exists `L ∈ NP` and `ε > 0` such that
`circuitComplexity L n > 2 ^ (n ^ ε)` for all sufficiently large `n` (`Hypothesis3`), then every
`NP`-complete language `A` is complete for `NP` via `P/poly`-computable, length-increasing
many-one reductions.

## Main definitions

* `SATBits`: bit-string language `cnfDecoder.decode ⁻¹' SAT` (`NP`-complete and paddable).
* `rootD`: integer `d`-th root `⌊n ^ (1 / d)⌋`, computable in unary polynomial time.
* `majThreeLang`: intermediate majority language `S` (`li.tex:50-51`).
* `honestPairs`: set `T_n` of pairs `(x, z)` forcing length-increasing outputs (`li.tex:58-60`).

## Main results

* `PPolyLIReducible.comp_polyTimeLI`: composing a polynomial-time length-increasing reduction with
  a `P/poly` length-increasing reduction yields a `P/poly` length-increasing reduction.
* `lemma_NPlemma`: Lemma `\label{NPlemma}` (`li.tex:61-63`), showing `T_n` is eventually nonempty.
* `theorem_NPthm`: Theorem `\label{NPthm}` (`li.tex:34-39`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Filter

/-! ### Bit-string SAT, integer `d`-th root, and shared `P/poly` LI reduction utilities -/

/-- Bit-string encoding of `SAT` through `cnfDecoder` (paddable and `NP`-complete). -/
@[expose] def SATBits : Set (List Bool) :=
  cnfDecoder.decode ⁻¹' SAT

/-- `SATBits` is `NP`-complete under `encBits`. -/
theorem SATBits_npComplete : NPComplete encBits SATBits :=
  CookLevin.SAT_npComplete.preimage_decode cnfDecoder

/-- `SATBits` is paddable under `encBits`. -/
theorem SATBits_paddable : Paddable encBits SATBits :=
  SAT_paddable.preimage_decode cnfDecoder

/-- Integer `d`-th root `⌊n ^ (1 / d)⌋`, computed in unary polynomial time by counting
`m ∈ {0, ..., n}` with `m ^ d ≤ n`. -/
@[expose] def rootD (d n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter fun m => decide (m ^ d ≤ n)).length - 1

private lemma filter_range_le :
    ∀ (N r : ℕ), (List.range N).filter (fun m => decide (m ≤ r)) = List.range (min N (r + 1))
  | 0, _ => by simp
  | N + 1, r => by
    rw [List.range_succ, List.filter_append, filter_range_le N r]
    by_cases h : N ≤ r
    · simp [h, Nat.min_eq_left (by omega : N ≤ r + 1), List.range_succ]
    · simp [h, Nat.min_eq_right (by omega : r + 1 ≤ N),
        Nat.min_eq_right (by omega : r + 1 ≤ N + 1)]

private lemma exists_unique_rootD {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ r : ℕ, r ^ d ≤ n ∧ n < (r + 1) ^ d := by
  have hex : ∃ m : ℕ, n < (m + 1) ^ d :=
    ⟨n, (Nat.lt_succ_self n).trans_le (Nat.le_self_pow (by omega) (n + 1))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  set r := Nat.find hex
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0, Nat.zero_pow (by omega : 0 < d)]
  · have hlt : ¬ n < (r - 1 + 1) ^ d := Nat.find_min hex (by omega)
    rw [Nat.sub_add_cancel hrpos] at hlt
    omega

/-- `rootD d n` satisfies `(rootD d n) ^ d ≤ n < (rootD d n + 1) ^ d` for `d ≥ 1`. -/
theorem rootD_spec {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (rootD d n) ^ d ≤ n ∧ n < (rootD d n + 1) ^ d := by
  obtain ⟨r, hr1, hr2⟩ := exists_unique_rootD hd n
  have hcongr :
      (List.range (n + 1)).filter (fun m => decide (m ^ d ≤ n)) =
        (List.range (n + 1)).filter (fun m => decide (m ≤ r)) := by
    refine List.filter_congr fun m _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro hmd
      by_contra hgt
      have h1 : r + 1 ≤ m := by omega
      have h2 : (r + 1) ^ d ≤ m ^ d := Nat.pow_le_pow_left h1 d
      omega
    · intro hmr
      exact (Nat.pow_le_pow_left hmr d).trans hr1
  have hrn : r ≤ n := (Nat.le_self_pow (by omega) r).trans hr1
  have hval : rootD d n = r := by
    rw [rootD, hcongr, filter_range_le, List.length_range, Nat.min_eq_right (by omega)]
    omega
  rw [hval]
  exact ⟨hr1, hr2⟩

/-- For `d ≥ 1`, `rootD d (m ^ d) = m`. -/
theorem rootD_pow {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : rootD d (m ^ d) = m := by
  obtain ⟨h1, h2⟩ := rootD_spec hd (m ^ d)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (rootD d (m ^ d) + 1) ^ d ≤ m ^ d := Nat.pow_le_pow_left (by omega) d
    omega
  · have : (m + 1) ^ d ≤ (rootD d (m ^ d)) ^ d := Nat.pow_le_pow_left (by omega) d
    have : m ^ d < (m + 1) ^ d := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    omega

/-- Unary exponentiation by a fixed constant `d` is polynomial-time. -/
theorem computableInPolyTime_unary_pow_const (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ => x ^ d) encUnary encUnary := by
  induction d with
  | zero => simpa using (const (encIn := encUnary) (encOut := encUnary) 1)
  | succ d ih =>
    simpa only [pow_succ, Function.comp_def] using unary_mul.comp (ih.prod id')

/-- `rootD d` is polynomial-time computable in unary. -/
theorem computableInPolyTime_rootD (d : ℕ) :
    ComputableInPolyTime (rootD d) encUnary encUnary := by
  unfold rootD
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ d)
      (encPair encUnary encUnary) encUnary :=
    (computableInPolyTime_unary_pow_const d).comp (snd encUnary encUnary)
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ^ d ≤ p.1))
      (encPair encUnary encUnary) encBool :=
    unary_le' hpow (fst encUnary encUnary)
  have hfilt := filterWithInput (test := fun n m => decide (m ^ d ≤ n))
    (unary_range' (unary_add.comp (id'.prod (const 1)))) hpred
  exact unary_sub' ((length_list encUnary).comp hfilt) (const 1)

/-- Composing a polynomial-time length-increasing reduction with a `P/poly` length-increasing
reduction yields a `P/poly` length-increasing reduction. -/
theorem PPolyLIReducible.comp_polyTimeLI {B C A : Set (List Bool)}
    {h : List Bool → List Bool}
    (hh_poly : ComputableInPolyTime h encBits encBits)
    (hh_li : LengthIncreasing h)
    (hh_red : ∀ x, x ∈ B ↔ h x ∈ C)
    (hCA : PPolyLIReducible C A) :
    PPolyLIReducible B A := by
  obtain ⟨f, ⟨adv, hadv, g, hg, hf_eq⟩, hf_li, hf_red⟩ := hCA
  obtain ⟨q, hq⟩ := hh_poly.polyBounded_length.exists_polynomial
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hadv
  let D := Decoder.list Decoder.bits
  let adv' : ℕ → List Bool := fun n => encList encBits ((List.range (q.eval n + 1)).map adv)
  let g' : List Bool × List Bool → List Bool :=
    fun p => g ((D.decode p.1).getD (h p.2).length [], h p.2)
  have hg' : ComputableInPolyTime g' (encPair encBits encBits) encBits := by
    have h1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => (D.decode p.1).getD (h p.2).length [])
        (encPair encBits encBits) encBits :=
      listGetDWithInput (D.computableInPolyTime.comp (fst encBits encBits))
        (length_bits.comp (hh_poly.comp (snd encBits encBits))) []
    exact hg.comp (h1.prod (hh_poly.comp (snd encBits encBits)))
  have hadv' : PolynomiallyBounded (fun n => (adv' n).length) := by
    refine PolynomiallyBounded.mono_of_le (g := fun n =>
        (q.eval n + 1) * (2 * (c * (q.eval n + 1) ^ d) + 1)) (by fun_prop) fun n => ?_
    simp only [adv', length_encList, List.map_map, Function.comp_def, encBits_apply]
    refine (List.sum_le_length_nsmul _ (2 * (c * (q.eval n + 1) ^ d) + 1) ?_).trans_eq
      (by simp)
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro m hm
    have hm_le : m + 1 ≤ q.eval n + 1 := by omega
    have hle := (hcd m).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hm_le d))
    omega
  refine ⟨fun x => f (h x), ⟨adv', hadv', g', hg', fun x => ?_⟩,
    fun x => (hh_li x).trans (hf_li (h x)), fun x => (hh_red x).trans (hf_red (h x))⟩
  have hlt : (h x).length < ((List.range (q.eval x.length + 1)).map adv).length := by
    simpa using Nat.lt_succ_of_le (hq x)
  simp only [g', adv', D.decode_enc, List.getD_eq_getElem _ _ hlt,
    List.getElem_map, List.getElem_range, hf_eq]

/-- Any language `A ∉ P` has arbitrarily long members and arbitrarily long nonmembers. -/
theorem exists_long_mem_and_not_mem_of_not_P {A : Set (List Bool)} (hnotP : A ∉ P encBits)
    (M : ℕ) : (∃ a₁ ∈ A, M < a₁.length) ∧ (∃ a₀ ∉ A, M < a₀.length) := by
  classical
  have hfin_in_P : ∀ (S : Set (List Bool)), (∀ w ∈ S, w.length ≤ M) → S ∈ P encBits := by
    intro S hS
    let pool : List (List Bool) := (List.range (M + 1)).flatMap BitString.enumList
    let members : List (List Bool) := pool.filter fun w => decide (w ∈ S)
    let dec : List Bool → Bool :=
      fun x => decide (0 < (members.filter fun w => decide (w = x)).length)
    have hdec_poly : ComputableInPolyTime dec encBits encBool := by
      have hfilt :
          ComputableInPolyTime (fun x : List Bool => members.filter fun w => decide (w = x))
            encBits (encList encBits) :=
        filterWithInput (test := fun x w => decide (w = x))
          (const (encIn := encBits) (encOut := encList encBits) members)
          (decide_eq' (snd encBits encBits) (fst encBits encBits))
      exact unary_lt' (const 0) ((length_list encBits).comp hfilt)
    refine ⟨dec, hdec_poly, fun x => ?_⟩
    simp only [dec, decide_eq_true_eq, List.length_pos_iff_exists_mem, List.mem_filter, members,
      pool, List.mem_flatMap, List.mem_range]
    constructor
    · intro hxS
      refine ⟨x, ⟨⟨x.length, by have := hS x hxS; omega, ?_⟩, hxS⟩, rfl⟩
      exact BitString.mem_enumList.2 rfl
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩
      exact hwS
  constructor
  · by_contra hno
    push Not at hno
    exact hnotP (hfin_in_P A hno)
  · by_contra hno
    push Not at hno
    have hcP : Aᶜ ∈ P encBits := hfin_in_P Aᶜ hno
    exact hnotP (by simpa using compl_mem_P hcP)

/-- Upgrade a `P/poly` reduction that is length-increasing on lengths `≥ m₀` (into a language
`A ∉ P`) to a `P/poly` reduction that is length-increasing on ALL lengths. -/
theorem pPolyLIReducible_of_eventually_honest {C A : Set (List Bool)}
    (hAnotP : A ∉ P encBits) {m₀ : ℕ}
    {advLarge : ℕ → List Bool} (hadv_poly : PolynomiallyBounded (fun n => (advLarge n).length))
    {gLarge : List Bool × List Bool → List Bool}
    (hgLarge : ComputableInPolyTime gLarge (encPair encBits encBits) encBits)
    (hLarge_red : ∀ x : List Bool, m₀ ≤ x.length → (x ∈ C ↔ gLarge (advLarge x.length, x) ∈ A))
    (hLarge_li : ∀ x : List Bool, m₀ ≤ x.length →
      x.length < (gLarge (advLarge x.length, x)).length) :
    PPolyLIReducible C A := by
  classical
  obtain ⟨⟨a₁, ha₁A, ha₁len⟩, ⟨a₀, ha₀A, ha₀len⟩⟩ := exists_long_mem_and_not_mem_of_not_P hAnotP m₀
  let Dadv := Decoder.pair (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits))
    (Decoder.list Decoder.bits)
  let smallMem (m : ℕ) : List (List Bool) :=
    (BitString.enumList m).filter fun w => decide (w ∈ C)
  let encAdv := encPair (encPair encBool (encPair encBits encBits)) (encList encBits)
  let adv (m : ℕ) : List Bool :=
    if m₀ ≤ m then encAdv ((true, (advLarge m, [])), [])
    else encAdv ((false, (a₁, a₀)), smallMem m)
  let g (p : List Bool × List Bool) : List Bool :=
    let d := Dadv.decode p.1
    if d.1.1 then gLarge (d.1.2.1, p.2)
    else if 0 < (d.2.filter fun w => decide (w = p.2)).length then d.1.2.1 else d.1.2.2
  have hg : ComputableInPolyTime g (encPair encBits encBits) encBits := by
    let encP := encPair encBits encBits
    let encD := encPair (encPair encBool (encPair encBits encBits)) (encList encBits)
    have hd : ComputableInPolyTime (fun p : List Bool × List Bool => Dadv.decode p.1)
        encP encD := Dadv.computableInPolyTime.comp (fst encBits encBits)
    have hflag : ComputableInPolyTime (fun p : List Bool × List Bool => (Dadv.decode p.1).1.1)
        encP encBool := (fst encBool _).comp ((fst _ (encList encBits)).comp hd)
    have hd1 : ComputableInPolyTime (fun p : List Bool × List Bool => (Dadv.decode p.1).1.2.1)
        encP encBits := (fst encBits encBits).comp ((snd encBool _).comp ((fst _ _).comp hd))
    have hd2 : ComputableInPolyTime (fun p : List Bool × List Bool => (Dadv.decode p.1).1.2.2)
        encP encBits := (snd encBits encBits).comp ((snd encBool _).comp ((fst _ _).comp hd))
    have hlist : ComputableInPolyTime (fun p : List Bool × List Bool => (Dadv.decode p.1).2)
        encP (encList encBits) := (snd _ (encList encBits)).comp hd
    have hbrT : ComputableInPolyTime
        (fun p : List Bool × List Bool => gLarge ((Dadv.decode p.1).1.2.1, p.2)) encP encBits :=
      hgLarge.comp (hd1.prod (snd encBits encBits))
    have hfilt : ComputableInPolyTime
        (fun p : List Bool × List Bool => (Dadv.decode p.1).2.filter fun w => decide (w = p.2))
        encP (encList encBits) :=
      filterWithInput (test := fun p w => decide (w = p.2)) hlist
        (decide_eq' (snd encP encBits) ((snd encBits encBits).comp (fst encP encBits)))
    have hmem : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          decide (0 < ((Dadv.decode p.1).2.filter fun w => decide (w = p.2)).length))
        encP encBool :=
      unary_lt' (const 0) ((length_list encBits).comp hfilt)
    have hbrF := ite_decide hmem hd1 hd2
    have hbr : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if (Dadv.decode p.1).1.1 then gLarge ((Dadv.decode p.1).1.2.1, p.2)
          else if 0 < ((Dadv.decode p.1).2.filter fun w => decide (w = p.2)).length
            then (Dadv.decode p.1).1.2.1 else (Dadv.decode p.1).1.2.2) encP encBits :=
      ite_decide hflag hbrT hbrF
    exact hbr.of_enc_eq fun _ => rfl
  have hadv : PolynomiallyBounded (fun n => (adv n).length) := by
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hadv_poly
    let Bsmall : ℕ :=
      ((List.range m₀).map fun m => (encAdv ((false, (a₁, a₀)), smallMem m)).length).foldl max 0
    have hBsmall : ∀ m < m₀, (encAdv ((false, (a₁, a₀)), smallMem m)).length ≤ Bsmall := by
      intro m hm
      have hmem : (encAdv ((false, (a₁, a₀)), smallMem m)).length ∈
          (List.range m₀).map fun m => (encAdv ((false, (a₁, a₀)), smallMem m)).length :=
        List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
      have hle : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := by
        intro l
        induction l with
        | nil => intro _ _ h; cases h
        | cons y ys ih =>
          intro acc x hx
          rw [List.foldl_cons]
          rcases List.mem_cons.1 hx with rfl | hx'
          · have hacc : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a := by
              intro l; induction l with
              | nil => intro a; exact le_rfl
              | cons u us ihu =>
                intro a; rw [List.foldl_cons]; exact (le_max_left a u).trans (ihu _)
            exact (le_max_right acc x).trans (hacc ys _)
          · exact ih _ _ hx'
      exact hle _ 0 _ hmem
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => 16 * (c * (n + 1) ^ d) + Bsmall + 32) (by fun_prop) fun n => ?_
    dsimp only [adv]
    by_cases hge : m₀ ≤ n
    · rw [ite_eq_left hge]
      have h1 := hcd n
      simp only [encAdv, length_encPair, encBool_apply, encBits_apply, length_encList,
        List.length_cons, List.length_nil, List.map_nil, List.sum_nil]
      omega
    · rw [ite_eq_right hge]
      exact (hBsmall n (by omega)).trans (by omega)
  refine ⟨fun x => g (adv x.length, x), ⟨adv, hadv, g, hg, fun _ => rfl⟩, fun x => ?_, fun x => ?_⟩
  · dsimp only
    by_cases hge : m₀ ≤ x.length
    · have hval : g (adv x.length, x) = gLarge (advLarge x.length, x) := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_left hge, Dadv.decode_enc]; rfl
      rw [hval]
      exact hLarge_li x hge
    · have hval : g (adv x.length, x) =
          if 0 < ((smallMem x.length).filter fun w => decide (w = x)).length then a₁ else a₀ := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_right hge, Dadv.decode_enc]; rfl
      rw [hval]
      split_ifs <;> omega
  · dsimp only
    by_cases hge : m₀ ≤ x.length
    · have hval : g (adv x.length, x) = gLarge (advLarge x.length, x) := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_left hge, Dadv.decode_enc]; rfl
      rw [hval]
      exact hLarge_red x hge
    · have hval : g (adv x.length, x) =
          if 0 < ((smallMem x.length).filter fun w => decide (w = x)).length then a₁ else a₀ := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_right hge, Dadv.decode_enc]; rfl
      rw [hval]
      have hiff : 0 < ((smallMem x.length).filter fun w => decide (w = x)).length ↔ x ∈ C := by
        simp only [List.length_pos_iff_exists_mem, List.mem_filter, smallMem, decide_eq_true_eq]
        constructor
        · rintro ⟨w, ⟨_, hwC⟩, rfl⟩; exact hwC
        · intro hxC; exact ⟨x, ⟨BitString.mem_enumList.2 rfl, hxC⟩, rfl⟩
      by_cases hxC : x ∈ C
      · simp only [hiff.2 hxC, ↓reduceIte]; exact ⟨fun _ => ha₁A, fun _ => hxC⟩
      · simp only [show ¬ 0 < ((smallMem x.length).filter fun w => decide (w = x)).length by
          exact mt hiff.1 hxC, ↓reduceIte]
        exact ⟨fun h => (hxC h).elim, fun h => (ha₀A h).elim⟩

/-! ### Intermediate majority language `S` and honest-pair set `T_n` (`li.tex:50-63`) -/

/-- The intermediate majority language `S` of Section 3.1 (`li.tex:50-51`): framed triples
`[x, y, z]` with `|x| = |z|`, `|y| = rootD d |x|`, and `MAJ[x ∈ L, y ∈ SATBits, z ∈ L] = 1`. -/
@[expose] def majThreeLang (d : ℕ) (L : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x y z : List Bool, w = encList encBits [x, y, z] ∧
    x.length = z.length ∧ y.length = rootD d x.length ∧
    ((x ∈ L ∧ y ∈ SATBits) ∨ (x ∈ L ∧ z ∈ L) ∨ (y ∈ SATBits ∧ z ∈ L))}

/-- `majThreeLang d L` belongs to `NP` whenever `L ∈ NP`. -/
theorem majThreeLang_mem_NP (d : ℕ) {L : Set (List Bool)} (hL : L ∈ NP encBits) :
    majThreeLang d L ∈ NP encBits := by
  let D := Decoder.list Decoder.bits
  let proj (i : ℕ) (w : List Bool) : List Bool := (D.decode w).getD i []
  have hproj (i : ℕ) : ComputableInPolyTime (proj i) encBits encBits :=
    listGetDWithInput D.computableInPolyTime (const i) []
  have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
      (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
  let valid (w : List Bool) : Bool :=
    decide ((D.decode w).length = 3) &&
    decide (encList encBits (D.decode w) = w) &&
    decide ((proj 0 w).length = (proj 2 w).length) &&
    decide ((proj 1 w).length = rootD d (proj 0 w).length)
  have hvalid : ComputableInPolyTime valid encBits encBool := by
    have h1 : ComputableInPolyTime (fun w : List Bool => decide ((D.decode w).length = 3))
        encBits encBool := decide_eq' ((length_list encBits).comp D.computableInPolyTime) (const 3)
    have h2 : ComputableInPolyTime
        (fun w : List Bool => decide (encList encBits (D.decode w) = w)) encBits encBool :=
      decide_eq' (henc.comp D.computableInPolyTime) id'
    have h3 : ComputableInPolyTime
        (fun w : List Bool => decide ((proj 0 w).length = (proj 2 w).length)) encBits encBool :=
      decide_eq' (length_bits.comp (hproj 0)) (length_bits.comp (hproj 2))
    have h4 : ComputableInPolyTime
        (fun w : List Bool => decide ((proj 1 w).length = rootD d (proj 0 w).length))
        encBits encBool :=
      decide_eq' (length_bits.comp (hproj 1))
        ((computableInPolyTime_rootD d).comp (length_bits.comp (hproj 0)))
    unfold valid; fun_prop
  have h0 : proj 0 ⁻¹' L ∈ NP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 0, hproj 0, fun _ => Iff.rfl⟩ hL
  have h1 : proj 1 ⁻¹' SATBits ∈ NP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 1, hproj 1, fun _ => Iff.rfl⟩ SATBits_npComplete.1
  have h2 : proj 2 ⁻¹' L ∈ NP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 2, hproj 2, fun _ => Iff.rfl⟩ hL
  have hmaj :
      ((proj 0 ⁻¹' L ∩ proj 1 ⁻¹' SATBits) ∪ (proj 0 ⁻¹' L ∩ proj 2 ⁻¹' L)) ∪
        (proj 1 ⁻¹' SATBits ∩ proj 2 ⁻¹' L) ∈ NP encBits :=
    union_mem_NP (union_mem_NP (inter_mem_NP h0 h1) (inter_mem_NP h0 h2)) (inter_mem_NP h1 h2)
  refine mem_NP_of_guard hvalid hmaj fun w => ?_
  simp only [majThreeLang, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
    valid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, z, rfl, hxz, hy, hdisj⟩
    have hdec : D.decode (encList encBits [x, y, z]) = [x, y, z] := D.decode_enc _
    have hp0 : proj 0 (encList encBits [x, y, z]) = x := by
      dsimp only [proj]; rw [hdec]; rfl
    have hp1 : proj 1 (encList encBits [x, y, z]) = y := by
      dsimp only [proj]; rw [hdec]; rfl
    have hp2 : proj 2 (encList encBits [x, y, z]) = z := by
      dsimp only [proj]; rw [hdec]; rfl
    refine ⟨⟨⟨⟨by rw [hdec]; rfl, by rw [hdec]⟩, by rw [hp0, hp2]; exact hxz⟩,
      by rw [hp0, hp1]; exact hy⟩, ?_⟩
    rw [hp0, hp1, hp2]
    rcases hdisj with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ⟨⟨⟨⟨hlen3, hencEq⟩, hxz⟩, hy⟩, hdisj⟩
    rcases hlist : D.decode w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      simp [hlist] at hlen3
    have hw : w = encList encBits [x, y, z] := by rw [← hencEq, hlist]
    have hp0 : proj 0 w = x := by simp [proj, hlist]
    have hp1 : proj 1 w = y := by simp [proj, hlist]
    have hp2 : proj 2 w = z := by simp [proj, hlist]
    refine ⟨x, y, z, hw, by rwa [hp0, hp2] at hxz, by rwa [hp0, hp1] at hy, ?_⟩
    rw [hp0, hp1, hp2] at hdisj
    rcases hdisj with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The honest-pair set `T_n` of Section 3.1 (`li.tex:58-60`): pairs `(x, z)` of length `n` with
`L(x) ≠ L(z)` such that `|f([x, y, z])| > rootD d n` for all `y` of length `rootD d n`. -/
@[expose] def honestPairs (d : ℕ) (L : Set (List Bool)) (f : List Bool → List Bool) (n : ℕ) :
    Set (List Bool × List Bool) :=
  {p | p.1.length = n ∧ p.2.length = n ∧ (p.1 ∈ L ↔ p.2 ∉ L) ∧
    ∀ y : List Bool, y.length = rootD d n → rootD d n < (f (encList encBits [p.1, y, p.2])).length}

/-! ### Arithmetic growth helpers for `lemma_NPlemma` and `theorem_NPthm` -/

/-- `n ↦ 2 ^ ((Nat.log 2 (n + 2)) ^ 2)` is superpolynomial. -/
private lemma isSuperpolynomial_two_pow_log_sq :
    IsSuperpolynomial (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ 2) := by
  intro d
  refine eventually_atTop.2 ⟨2 ^ (d + 2), fun n hn => ?_⟩
  have hlog : d + 2 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  have hn_lt : n < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    lt_of_lt_of_le (by omega : n < n + 2)
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)).le
  have hexp : d * (Nat.log 2 (n + 2) + 1) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
    have : d + 1 ≤ Nat.log 2 (n + 2) := by omega
    rw [sq]
    nlinarith
  calc n ^ d ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left hn_lt.le d
    _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * d) := by rw [← pow_mul]
    _ = 2 ^ (d * (Nat.log 2 (n + 2) + 1)) := by rw [mul_comm]
    _ ≤ 2 ^ (Nat.log 2 (n + 2)) ^ 2 := Nat.pow_le_pow_right (by norm_num) hexp

/-- For any `a > 0` and `C, D`, eventually `(C * (Nat.log 2 (n + 2)) ^ 2 + D : ℝ) < (n : ℝ) ^ a`. -/
private lemma eventually_log_sq_lt_rpow {a : ℝ} (ha : 0 < a) (C D : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.log 2 (n + 2) : ℝ) ^ 2 + D < (n : ℝ) ^ a := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < a / 2 by positivity)).bound
    (show (0 : ℝ) < 1 / (max (|C| + |D| + 1) 1) by positivity)
  have hnat : ∀ᶠ n : ℕ in atTop,
      ‖Real.log ((n : ℝ) + 2)‖ ≤
        (1 / max (|C| + |D| + 1) 1) * ‖((n : ℝ) + 2) ^ (a / 2)‖ := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ht.eventually hlog
  have hpow_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h2pow : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 2) ^ a ≤ (2 : ℝ) ^ a * (n : ℝ) ^ a := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hle : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc ((n : ℝ) + 2) ^ a ≤ (2 * (n : ℝ)) ^ a :=
          Real.rpow_le_rpow (by positivity) hle ha.le
      _ = (2 : ℝ) ^ a * (n : ℝ) ^ a := Real.mul_rpow (by norm_num) (by positivity)
  have hbig : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ a / (Real.log 2) ^ 2 < (n : ℝ) ^ (a / 2) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < a / 2)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_gt_atTop _)
  -- Simpler direct bound using `isLittleO_log_rpow_atTop (a / 3)`
  have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < a / 3 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hnat3 : ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ (a / 3) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [ht.eventually ho, eventually_ge_atTop 1] with n hn _
    have hlognn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrpnn : 0 ≤ ((n : ℝ) + 2) ^ (a / 3) := by positivity
    simpa [Real.norm_of_nonneg hlognn, Real.norm_of_nonneg hrpnn] using hn
  have hcoeff : ∀ᶠ n : ℕ in atTop,
      (|C| / (Real.log 2) ^ 2 * (2 : ℝ) ^ (2 * a / 3) + |D| + 1) < (n : ℝ) ^ (a / 3) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < a / 3)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [hnat3, hcoeff, eventually_ge_atTop 2] with n hlog3 hco hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * a / 3) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.log ((n : ℝ) + 2) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 (n + 2) : ℕ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hle := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hle
  have hsq1 : (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤
      (((n : ℝ) + 2) ^ (a / 3)) ^ 2 / (Real.log 2) ^ 2 := by
    have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ ((n : ℝ) + 2) ^ (a / 3) / Real.log 2 :=
      hnatlog.trans (div_le_div_of_nonneg_right hlog3 hlog2_pos.le)
    have h2 : (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ (((n : ℝ) + 2) ^ (a / 3) / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [div_pow] at h2
  have hsq2 : (((n : ℝ) + 2) ^ (a / 3)) ^ 2 ≤ (2 : ℝ) ^ (2 * a / 3) * (n : ℝ) ^ (2 * a / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hle : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hexp : a / 3 * (2 : ℕ) = 2 * a / 3 := by push_cast; ring
    rw [hexp]
    calc ((n : ℝ) + 2) ^ (2 * a / 3) ≤ (2 * (n : ℝ)) ^ (2 * a / 3) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = (2 : ℝ) ^ (2 * a / 3) * (n : ℝ) ^ (2 * a / 3) :=
          Real.mul_rpow (by norm_num) (by positivity)
  have hterm1 : C * (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤
      (|C| / (Real.log 2) ^ 2 * (2 : ℝ) ^ (2 * a / 3)) * (n : ℝ) ^ (2 * a / 3) := by
    calc C * (Nat.log 2 (n + 2) : ℝ) ^ 2
        ≤ |C| * (Nat.log 2 (n + 2) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((((n : ℝ) + 2) ^ (a / 3)) ^ 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq1 (abs_nonneg C)
      _ ≤ |C| * ((2 : ℝ) ^ (2 * a / 3) * (n : ℝ) ^ (2 * a / 3) / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq2 (by positivity)) (abs_nonneg C)
      _ = (|C| / (Real.log 2) ^ 2 * (2 : ℝ) ^ (2 * a / 3)) * (n : ℝ) ^ (2 * a / 3) := by ring
  have hterm2 : D ≤ (|D| + 1) * (n : ℝ) ^ (2 * a / 3) := by
    have : D ≤ |D| + 1 := by linarith [le_abs_self D]
    nlinarith [abs_nonneg D]
  have hsplit : (n : ℝ) ^ (a / 3) * (n : ℝ) ^ (2 * a / 3) = (n : ℝ) ^ a := by
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  calc C * (Nat.log 2 (n + 2) : ℝ) ^ 2 + D
      ≤ (|C| / (Real.log 2) ^ 2 * (2 : ℝ) ^ (2 * a / 3) + |D| + 1) * (n : ℝ) ^ (2 * a / 3) := by
        linarith
    _ < (n : ℝ) ^ (a / 3) * (n : ℝ) ^ (2 * a / 3) :=
        mul_lt_mul_of_pos_right hco (by positivity)
    _ = (n : ℝ) ^ a := hsplit

/-- Any language in `P` has circuit complexity eventually below `2 ^ (n ^ ε)`. -/
private lemma not_mem_P_of_circuit_hard {L : Language Bool} {ε : ℝ} (hε : 0 < ε)
    (hhard : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) < (circuitComplexity L n : ℝ)) :
    (L : Set (List Bool)) ∉ P encBits := by
  intro hLP
  obtain ⟨k, c₁, c₂, s, tm_k, State, hfin, tm, hdec0⟩ := mem_P_iff_exists_mem_DTIME.1 hLP
  let c : ℕ := c₁ + c₂
  have hdec : tm.ComputesFunInTimeAndSpace encBits
      { toFun := fun b => [b], inj' := fun _ _ h => List.cons.inj h |>.1 }
      (indicator (L : Set (List Bool)))
      (fun a => c * (a.length ^ k + 1)) (fun a => s a.length) :=
    hdec0.mono (fun a => by
      dsimp only [c, encBits_apply]
      calc c₁ * a.length ^ k + c₂
          ≤ c₁ * a.length ^ k + c₂ * a.length ^ k + c₁ + c₂ := by omega
        _ = (c₁ + c₂) * (a.length ^ k + 1) := by ring) (fun _ => le_rfl)
  classical
  obtain ⟨C, hC⟩ := complexity_slice_acceptedWithin_le_mul_log tm
  have hslice_eq (n : ℕ) :
      L.slice n = (MachineSimulation.acceptedWithin tm (fun m => c * (m ^ k + 1))).slice n := by
    funext x
    rw [Language.slice, MachineSimulation.acceptedWithin, Language.slice_ofSlices,
      MachineSimulation.featureFn, MachineSimulation.cfgAt, Bool.eq_iff_iff, decide_eq_true_eq,
      decide_eq_true_eq, Feature.holds_out, Turing.OutView.ofList_eq_one_iff]
    have hrun := hdec (List.ofFn x)
    dsimp only at hrun
    rw [List.length_ofFn] at hrun
    have hfinRun := hrun.runFrom_of_le (le_rfl : c * (n ^ k + 1) ≤ c * (n ^ k + 1))
    rw [encBits_apply] at hfinRun
    rw [hfinRun.2]
    change List.ofFn x ∈ (L : Set (List Bool)) ↔
      [indicator (L : Set (List Bool)) (List.ofFn x)] = [true]
    rw [List.cons.injEq]
    simp only [and_true]
    convert (indicator_eq_iff (A := (L : Set (List Bool)))).1 rfl (List.ofFn x)
  have hpoly_cc : ∀ n, circuitComplexity L n ≤
      C * (c * (n ^ k + 1) + 1) * (Nat.log 2 (n + c * (n ^ k + 1) + 2) + 1) := by
    intro n
    rw [circuitComplexity, hslice_eq n]
    exact hC (fun m => c * (m ^ k + 1)) n
  have hsmall : ∀ᶠ n : ℕ in atTop, (circuitComplexity L n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    have hlog := eventually_log_sq_lt_rpow hε (2 * k + 4 : ℝ) (2 * k + 4 : ℝ)
    filter_upwards [hlog, eventually_ge_atTop (max (2 * C + 2 * c + 4) 8)] with n hln hnge
    have hpow0 : n ^ k + 1 ≤ 2 * (n + 2) ^ k := by
      have h1 : n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
      omega
    have h1 : c * (n ^ k + 1) + 1 ≤ (n + 2) ^ (k + 1) := by
      have h2c : 2 * c + 1 ≤ n + 2 := by omega
      have hpos : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
      calc c * (n ^ k + 1) + 1 ≤ c * (2 * (n + 2) ^ k) + (n + 2) ^ k :=
            Nat.add_le_add (Nat.mul_le_mul_left c hpow0) hpos
        _ = (2 * c + 1) * (n + 2) ^ k := by ring
        _ ≤ (n + 2) * (n + 2) ^ k := Nat.mul_le_mul_right _ h2c
        _ = (n + 2) ^ (k + 1) := by rw [pow_succ']
    have h2 : C * (c * (n ^ k + 1) + 1) ≤ (n + 2) ^ (k + 2) := by
      calc C * (c * (n ^ k + 1) + 1) ≤ (n + 2) * (n + 2) ^ (k + 1) :=
            Nat.mul_le_mul (by omega) h1
        _ = (n + 2) ^ (k + 2) := by ring
    have h3 : Nat.log 2 (n + c * (n ^ k + 1) + 2) + 1 ≤ (n + 2) ^ (k + 2) := by
      have hlt : Nat.log 2 (n + c * (n ^ k + 1) + 2) < n + c * (n ^ k + 1) + 2 :=
        Nat.log_lt_self 2 (by omega)
      have hle_n : n + 2 ≤ (n + 2) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (n + 2)
      calc Nat.log 2 (n + c * (n ^ k + 1) + 2) + 1
          ≤ n + c * (n ^ k + 1) + 2 := hlt
        _ ≤ 2 * (n + 2) ^ (k + 1) := by omega
        _ ≤ (n + 2) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (k + 2) := by ring
    have hcc_pow : circuitComplexity L n ≤ (n + 2) ^ (2 * k + 4) := by
      calc circuitComplexity L n
          ≤ C * (c * (n ^ k + 1) + 1) * (Nat.log 2 (n + c * (n ^ k + 1) + 2) + 1) := hpoly_cc n
        _ ≤ (n + 2) ^ (k + 2) * (n + 2) ^ (k + 2) := Nat.mul_le_mul h2 h3
        _ = (n + 2) ^ (2 * k + 4) := by rw [← pow_add]; congr 1; omega
    have hcc_two : circuitComplexity L n ≤ 2 ^ ((2 * k + 4) * (Nat.log 2 (n + 2) + 1)) := by
      have hn2 : n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
        (Nat.lt_pow_succ_log_self (by norm_num) (n + 2)).le
      calc circuitComplexity L n ≤ (n + 2) ^ (2 * k + 4) := hcc_pow
        _ ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ (2 * k + 4) := Nat.pow_le_pow_left hn2 _
        _ = 2 ^ ((2 * k + 4) * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
    have hlog1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
      exact_mod_cast (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega : 2 ^ 1 ≤ n + 2)
    have hlog_le_sq : (Nat.log 2 (n + 2) : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ^ 2 := by nlinarith
    have hexp : (((2 * k + 4) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
      have hcast : (((2 * k + 4) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) =
          (2 * k + 4 : ℝ) * (Nat.log 2 (n + 2) : ℝ) + (2 * k + 4 : ℝ) := by push_cast; ring
      rw [hcast]
      have h1' : (2 * k + 4 : ℝ) * (Nat.log 2 (n + 2) : ℝ) ≤
          (2 * k + 4 : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      linarith
    calc (circuitComplexity L n : ℝ)
        ≤ ((2 ^ ((2 * k + 4) * (Nat.log 2 (n + 2) + 1)) : ℕ) : ℝ) := by exact_mod_cast hcc_two
      _ = (2 : ℝ) ^ ((((2 * k + 4) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have := (hhard.and hsmall).exists
  obtain ⟨n, h1, h2⟩ := this
  linarith

/-! ### Lemma `\label{NPlemma}` (`li.tex:61-63`) and Theorem `\label{NPthm}` (`li.tex:34-39`) -/

private def hyp3RCap (d k : ℕ) (inp : (List Bool × List Bool) × ℕ) : ℕ :=
  min (rootD d (max inp.1.1.length inp.1.2.length)) (rootD (max k 1) (Nat.log 2 inp.2))

private def hyp3ShortList (d k : ℕ) (f : List Bool → List Bool)
    (inp : (List Bool × List Bool) × ℕ) : List (List Bool) :=
  let rCap := hyp3RCap d k inp
  (BitString.enumList rCap).filter fun y =>
    decide ((f (encList encBits [inp.1.1, y, inp.1.2])).length ≤ rCap)

/-- Padded 2-approximator for `L` derived from a reduction `f : majThreeLang d L ≤_m^p A`
and an `EXP` decider `gA` for `A`. -/
@[expose] def hyp3TwoApproxPadded (d k : ℕ) (f : List Bool → List Bool) (gA : List Bool → Bool)
    (inp : (List Bool × List Bool) × ℕ) : Bool × Bool :=
  let x := inp.1.1
  let z := inp.1.2
  let P := inp.2
  let n := max x.length z.length
  let rCap := min (rootD d n) (rootD (max k 1) (Nat.log 2 P))
  let short := (BitString.enumList rCap).filter fun y =>
    decide ((f (encList encBits [x, y, z])).length ≤ rCap)
  match short with
  | [] => (true, false)
  | y₀ :: _ =>
    if gA ((f (encList encBits [x, y₀, z])).take rCap) then (false, false) else (true, true)

/-- Evaluation of `hyp3TwoApproxPadded` when the capped length bound equals `rCap`. -/
theorem hyp3TwoApproxPadded_eq_of_cap {d k : ℕ} {f : List Bool → List Bool}
    {gA : List Bool → Bool} {u v : List Bool} {P rCap : ℕ}
    (hcap : min (rootD d (max u.length v.length)) (rootD (max k 1) (Nat.log 2 P)) = rCap) :
    hyp3TwoApproxPadded d k f gA ((u, v), P) =
      match (BitString.enumList rCap).filter fun y =>
        decide ((f (encList encBits [u, y, v])).length ≤ rCap) with
      | [] => (true, false)
      | y₀ :: _ =>
        if gA ((f (encList encBits [u, y₀, v])).take rCap) then (false, false)
        else (true, true) := by
  subst hcap; rfl

private lemma computableInPolyTime_hyp3RCap (d k : ℕ) :
    ComputableInPolyTime (hyp3RCap d k)
      (encPair (encPair encBits encBits) encUnary) encUnary := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have hx : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.1) encIn encBits :=
    (fst encBits encBits).comp (fst _ _)
  have hz : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.2) encIn encBits :=
    (snd encBits encBits).comp (fst _ _)
  have hP : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.2) encIn encUnary :=
    snd _ _
  have hnx : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.1.length)
      encIn encUnary := length_bits.comp hx
  have hnz : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.2.length)
      encIn encUnary := length_bits.comp hz
  have hn : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ =>
      max inp.1.1.length inp.1.2.length) encIn encUnary := by
    simpa only [Nat.max_def] using ite_decide (unary_le' hnx hnz) hnz hnx
  have hr1 : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ =>
      rootD d (max inp.1.1.length inp.1.2.length)) encIn encUnary :=
    (computableInPolyTime_rootD d).comp hn
  have hr2 : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ =>
      rootD (max k 1) (Nat.log 2 inp.2)) encIn encUnary :=
    (computableInPolyTime_rootD (max k 1)).comp (unary_log_two.comp hP)
  change ComputableInPolyTime
    (fun inp : (List Bool × List Bool) × ℕ =>
      min (rootD d (max inp.1.1.length inp.1.2.length)) (rootD (max k 1) (Nat.log 2 inp.2)))
    encIn encUnary
  simpa only [Nat.min_def] using ite_decide (unary_le' hr1 hr2) hr1 hr2

private lemma hyp3RCap_le_log (d k : ℕ) (inp : (List Bool × List Bool) × ℕ) :
    hyp3RCap d k inp ≤ Nat.log 2 inp.2 := by
  have hle1 : hyp3RCap d k inp ≤ rootD (max k 1) (Nat.log 2 inp.2) := Nat.min_le_right _ _
  have hle2 := (rootD_spec (by omega : 1 ≤ max k 1) (Nat.log 2 inp.2)).1
  exact hle1.trans ((Nat.le_self_pow (by omega) _).trans hle2)

private lemma computableInPolyTime_hyp3ShortList (d k : ℕ)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (hyp3ShortList d k f)
      (encPair (encPair encBits encBits) encUnary) (encList encBits) := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have hx : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.1) encIn encBits :=
    (fst encBits encBits).comp (fst _ _)
  have hz : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.2) encIn encBits :=
    (snd encBits encBits).comp (fst _ _)
  have hP : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.2) encIn encUnary :=
    snd _ _
  have hrCap := computableInPolyTime_hyp3RCap d k
  have h2log (inp : (List Bool × List Bool) × ℕ) : 2 ^ Nat.log 2 inp.2 ≤ inp.2 + 1 := by
    rcases Nat.eq_zero_or_pos inp.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hlenP : PolyBounded (fun inp : (List Bool × List Bool) × ℕ => (encIn inp).length)
      (fun inp => 2 * (inp.2 + 1)) :=
    (PolyBounded.const 2).mul (hP.polyBounded.add (.const 1))
  have hpow1 : PolyBounded (fun inp : (List Bool × List Bool) × ℕ => (encIn inp).length)
      (fun inp => 2 ^ hyp3RCap d k inp) :=
    hlenP.mono fun inp =>
      ((Nat.pow_le_pow_right (by norm_num) (hyp3RCap_le_log d k inp)).trans
        (h2log inp)).trans (by omega)
  have henum : ComputableInPolyTime (fun inp => BitString.enumList (hyp3RCap d k inp))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hrCap hpow1
  have henc3 : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
      (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
  have hfTriple : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        f (encList encBits [p.1.1.1, p.2, p.1.1.2]))
      (encPair encIn encBits) encBits := by
    have htrip : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × ℕ) × List Bool => [p.1.1.1, p.2, p.1.1.2])
        (encPair encIn encBits) (encList encBits) :=
      cons' (hx.comp (fst encIn encBits))
        (cons' (snd encIn encBits)
          (cons' (hz.comp (fst encIn encBits)) (const [])))
    exact hf.comp (henc3.comp htrip)
  exact filterWithInput (test := fun inp y =>
      decide ((f (encList encBits [inp.1.1, y, inp.1.2])).length ≤ hyp3RCap d k inp))
    henum (unary_le' (length_bits.comp hfTriple) (hrCap.comp (fst encIn encBits)))

private lemma computableInPolyTime_hyp3FstShort (d k : ℕ)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime
      (fun inp : (List Bool × List Bool) × ℕ =>
        f (encList encBits [inp.1.1, (hyp3ShortList d k f inp).getD 0 [], inp.1.2]))
      (encPair (encPair encBits encBits) encUnary) encBits := by
  have hx : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.1)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (fst encBits encBits).comp (fst _ _)
  have hz : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.1.2)
      (encPair (encPair encBits encBits) encUnary) encBits :=
    (snd encBits encBits).comp (fst _ _)
  have hfilt := computableInPolyTime_hyp3ShortList d k hf
  have henc3 : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
      (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
  have hfTriple : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        f (encList encBits [p.1.1.1, p.2, p.1.1.2]))
      (encPair (encPair (encPair encBits encBits) encUnary) encBits) encBits := by
    have htrip : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × ℕ) × List Bool => [p.1.1.1, p.2, p.1.1.2])
        (encPair (encPair (encPair encBits encBits) encUnary) encBits) (encList encBits) :=
      cons' (hx.comp (fst _ _))
        (cons' (snd _ _)
          (cons' (hz.comp (fst _ _)) (const [])))
    exact hf.comp (henc3.comp htrip)
  have hy0 : ComputableInPolyTime (fun inp => (hyp3ShortList d k f inp).getD 0 [])
      (encPair (encPair encBits encBits) encUnary) encBits :=
    listGetDWithInput hfilt (const 0) []
  exact hfTriple.comp (id'.prod hy0)

private lemma computableInPolyTime_hyp3Take (d k : ℕ)
    {gA : List Bool → Bool}
    (hgA : ComputableInO gA encBits encBool
      (fun y => 2 ^ y.length ^ k) (fun y => 2 ^ y.length ^ k)) :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        gA (p.2.take (hyp3RCap d k p.1)))
      (encPair (encPair (encPair encBits encBits) encUnary) encBits) encBool := by
  have hP : ComputableInPolyTime (fun inp : (List Bool × List Bool) × ℕ => inp.2)
      (encPair (encPair encBits encBits) encUnary) encUnary :=
    snd _ _
  have hrCap := computableInPolyTime_hyp3RCap d k
  have h2log (inp : (List Bool × List Bool) × ℕ) : 2 ^ Nat.log 2 inp.2 ≤ inp.2 + 1 := by
    rcases Nat.eq_zero_or_pos inp.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hlenP : PolyBounded
      (fun inp : (List Bool × List Bool) × ℕ =>
        (encPair (encPair encBits encBits) encUnary inp).length)
      (fun inp => 2 * (inp.2 + 1)) :=
    (PolyBounded.const 2).mul (hP.polyBounded.add (.const 1))
  have hpowK : PolyBounded
      (fun inp : (List Bool × List Bool) × ℕ =>
        (encPair (encPair encBits encBits) encUnary inp).length)
      (fun inp => 2 ^ (hyp3RCap d k inp) ^ k) := by
    refine hlenP.mono fun inp => ?_
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero, pow_one]; omega
    · have hle0 : hyp3RCap d k inp ≤ rootD k (Nat.log 2 inp.2) := by
        dsimp only [hyp3RCap]
        rw [show max k 1 = k from max_eq_left hk_pos]
        exact Nat.min_le_right _ _
      have hle1 : (hyp3RCap d k inp) ^ k ≤ (rootD k (Nat.log 2 inp.2)) ^ k :=
        Nat.pow_le_pow_left hle0 k
      have hle2 : (rootD k (Nat.log 2 inp.2)) ^ k ≤ Nat.log 2 inp.2 := (rootD_spec hk_pos _).1
      exact ((Nat.pow_le_pow_right (by norm_num) (hle1.trans hle2)).trans
        (h2log inp)).trans (by omega)
  exact ComputableInO.computableInPolyTime_take (T := fun n => 2 ^ n ^ k)
    (fun _ _ h => Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pow_le_pow_left h k)) hgA hrCap hpowK

private lemma computableInPolyTime_hyp3Bit (d k : ℕ)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {gA : List Bool → Bool}
    (hgA : ComputableInO gA encBits encBool
      (fun y => 2 ^ y.length ^ k) (fun y => 2 ^ y.length ^ k)) :
    ComputableInPolyTime
      (fun inp : (List Bool × List Bool) × ℕ =>
        gA ((f (encList encBits [inp.1.1, (hyp3ShortList d k f inp).getD 0 [], inp.1.2])).take
          (hyp3RCap d k inp)))
      (encPair (encPair encBits encBits) encUnary) encBool := by
  have h1 := computableInPolyTime_hyp3FstShort d k hf
  have h2 := computableInPolyTime_hyp3Take d k hgA
  have hpair : ComputableInPolyTime
      (fun inp : (List Bool × List Bool) × ℕ =>
        (inp, f (encList encBits [inp.1.1, (hyp3ShortList d k f inp).getD 0 [], inp.1.2])))
      (encPair (encPair encBits encBits) encUnary)
      (encPair (encPair (encPair encBits encBits) encUnary) encBits) :=
    (id' (encIn := encPair (encPair encBits encBits) encUnary)).prod h1
  have hres := hpair.trans h2
  exact hres

/-- The padded 2-approximator `hyp3TwoApproxPadded` is polynomial-time computable in the unary
padding parameter `P`. -/
theorem computableInPolyTime_hyp3TwoApproxPadded (d k : ℕ)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {gA : List Bool → Bool}
    (hgA : ComputableInO gA encBits encBool
      (fun y => 2 ^ y.length ^ k) (fun y => 2 ^ y.length ^ k)) :
    ComputableInPolyTime (hyp3TwoApproxPadded d k f gA)
      (encPair (encPair encBits encBits) encUnary) (encPair encBool encBool) := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have hfilt := computableInPolyTime_hyp3ShortList d k hf
  have hempty : ComputableInPolyTime (fun inp => (hyp3ShortList d k f inp).isEmpty) encIn encBool :=
    (listIsEmpty' encBits).comp hfilt
  have hbit := computableInPolyTime_hyp3Bit d k hf hgA
  let combine : Bool × Bool → Bool × Bool :=
    fun b => if b.1 then (true, false) else if b.2 then (false, false) else (true, true)
  have hcomb : ComputableInPolyTime
      (fun inp => combine ((hyp3ShortList d k f inp).isEmpty,
        gA ((f (encList encBits [inp.1.1, (hyp3ShortList d k f inp).getD 0 [], inp.1.2])).take
          (hyp3RCap d k inp))))
      encIn (encPair encBool encBool) :=
    (of_finite combine).comp (hempty.prod hbit)
  refine hcomb.of_enc_eq fun inp => congrArg (encPair encBool encBool) ?_
  have heq : hyp3TwoApproxPadded d k f gA inp =
      match hyp3ShortList d k f inp with
      | [] => (true, false)
      | y₀ :: _ =>
        if gA ((f (encList encBits [inp.1.1, y₀, inp.1.2])).take (hyp3RCap d k inp)) then
          (false, false)
        else (true, true) := rfl
  rw [heq]
  cases hyp3ShortList d k f inp with
  | nil => rfl
  | cons y₀ rest =>
    simp only [combine, List.isEmpty_cons, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte]

/-- **Lemma `\label{NPlemma}`** (`li.tex:61-63`):
If `L ∈ NP` has `circuitComplexity L n > 2 ^ (n ^ ε)` eventually, `A ∈ DTIME(2 ^ n ^ k)`,
`d ≥ 1` satisfies `(max k 1 : ℝ) / d < ε`, and `f` is a polynomial-time many-one reduction from
`majThreeLang d L` to `A`, then `honestPairs d L f n` is nonempty for all sufficiently large `n`. -/
theorem lemma_NPlemma {L A : Set (List Bool)} {ε : ℝ} {k d : ℕ}
    (hε : 0 < ε) (hd : 1 ≤ d) (hdk : ((max k 1 : ℕ) : ℝ) / (d : ℝ) < ε)
    (hhard : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) < (circuitComplexity L n : ℝ))
    (hA_exp : A ∈ DTIME encBits fun m => 2 ^ m ^ k)
    {f : List Bool → List Bool} (hf_poly : ComputableInPolyTime f encBits encBits)
    (hf_red : ∀ w, w ∈ majThreeLang d L ↔ f w ∈ A) :
    ∀ᶠ n : ℕ in atTop, (honestPairs d L f n).Nonempty := by
  by_contra hnot
  have hio_empty : ∃ᶠ n : ℕ in atTop, honestPairs d L f n = ∅ := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun n hn => Set.not_nonempty_iff_eq_empty.1 hn
  obtain ⟨gA, hgA, hgAO⟩ := exists_computableInO_of_mem_DTIME hA_exp
  -- Build the padded 2-approximator with exponent `ν(x, z) = (rootD d (max |x| |z|))^(max k 1)`
  let K : ℕ := max k 1
  have hK1 : 1 ≤ K := le_max_right k 1
  let ν (p : List Bool × List Bool) : ℕ := (rootD d (max p.1.length p.2.length)) ^ K
  have hν : ComputableInPolyTime ν (encPair encBits encBits) encUnary := by
    have hnx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := length_bits.comp (fst encBits encBits)
    have hnz : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
        (encPair encBits encBits) encUnary := length_bits.comp (snd encBits encBits)
    have hmax : ComputableInPolyTime (fun p : List Bool × List Bool => max p.1.length p.2.length)
        (encPair encBits encBits) encUnary := by
      simpa only [Nat.max_def] using ite_decide (unary_le' hnx hnz) hnz hnx
    exact (computableInPolyTime_unary_pow_const K).comp ((computableInPolyTime_rootD d).comp hmax)
  have hpad := computableInPolyTime_hyp3TwoApproxPadded d k hf_poly hgAO
  obtain ⟨C, D, hO⟩ := hpad.exists_computableInO_pad hν
  obtain ⟨M, hcomp, _⟩ := hO
  let approxFn (p : List Bool × List Bool) : Bool × Bool :=
    hyp3TwoApproxPadded d k f gA (p, 2 ^ ν p)
  let t (n : ℕ) : ℕ :=
    2 ^ (D * (rootD d n) ^ K) * (3 * n + 2) ^ D + 2 ^ (Nat.log 2 (n + 2)) ^ 2
  have ht_super : IsSuperpolynomial t := fun deg =>
    (isSuperpolynomial_two_pow_log_sq deg).mono fun n hn => hn.trans (Nat.le_add_left _ _)
  have hcomp_t : ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      ComputableInTimeAndSpace approxFn (encPair encBits encBits) (encPair encBool encBool)
        (fun p => c₁ * t (max p.1.length p.2.length) + c₂)
        (fun p => s (max p.1.length p.2.length)) := by
    refine ⟨M * C, M, fun n => M * C * t n + M, hcomp.mono (fun p => ?_) (fun p => ?_)⟩
    · have hlen : (encPair encBits encBits p).length + 1 ≤ 3 * max p.1.length p.2.length + 2 := by
        simp only [length_encPair, encBits_apply]
        have := le_max_left p.1.length p.2.length
        have := le_max_right p.1.length p.2.length
        omega
      have hpow : ((encPair encBits encBits p).length + 1) ^ D ≤
          (3 * max p.1.length p.2.length + 2) ^ D := Nat.pow_le_pow_left hlen D
      have h1 : C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D ≤
          C * t (max p.1.length p.2.length) := by
        have hle : 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D ≤
            t (max p.1.length p.2.length) :=
          (Nat.mul_le_mul_left _ hpow).trans (Nat.le_add_right _ _)
        calc C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D
            = C * (2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D) := by ring
          _ ≤ C * t (max p.1.length p.2.length) := Nat.mul_le_mul_left C hle
      calc M * (C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D + 1)
          = M * (C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D) + M := by ring
        _ ≤ M * (C * t (max p.1.length p.2.length)) + M :=
            Nat.add_le_add_right (Nat.mul_le_mul_left M h1) M
        _ = M * C * t (max p.1.length p.2.length) + M := by ring
    · have hlen : (encPair encBits encBits p).length + 1 ≤ 3 * max p.1.length p.2.length + 2 := by
        simp only [length_encPair, encBits_apply]
        have := le_max_left p.1.length p.2.length
        have := le_max_right p.1.length p.2.length
        omega
      have hpow : ((encPair encBits encBits p).length + 1) ^ D ≤
          (3 * max p.1.length p.2.length + 2) ^ D := Nat.pow_le_pow_left hlen D
      have h1 : C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D ≤
          C * t (max p.1.length p.2.length) := by
        have hle : 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D ≤
            t (max p.1.length p.2.length) :=
          (Nat.mul_le_mul_left _ hpow).trans (Nat.le_add_right _ _)
        calc C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D
            = C * (2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D) := by ring
          _ ≤ C * t (max p.1.length p.2.length) := Nat.mul_le_mul_left C hle
      calc M * (C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D + 1)
          = M * (C * 2 ^ (D * ν p) * ((encPair encBits encBits p).length + 1) ^ D) + M := by ring
        _ ≤ M * (C * t (max p.1.length p.2.length)) + M :=
            Nat.add_le_add_right (Nat.mul_le_mul_left M h1) M
        _ = M * C * t (max p.1.length p.2.length) + M := by ring
  -- Verify `approxFn` 2-approximates `L` at every length `n` with `honestPairs d L f n = ∅`
  have hio_approx : IsIOLengthwiseTwoApproximable t L := by
    refine ⟨approxFn, hcomp_t, hio_empty.mono fun n hempty x z hx hz => ?_⟩
    have hmax : max x.length z.length = n := by rw [hx, hz, max_self]
    have hlogP : Nat.log 2 (2 ^ ν (x, z)) = (rootD d n) ^ K := by
      rw [Nat.log_pow one_lt_two]; simp [ν, hmax]
    have hrCap_eq :
        min (rootD d (max x.length z.length)) (rootD (max k 1) (Nat.log 2 (2 ^ ν (x, z)))) =
          rootD d n := by
      rw [hmax, hlogP, rootD_pow hK1, min_self]
    dsimp only [approxFn, hyp3TwoApproxPadded]
    rw [hrCap_eq]
    cases hsh : ((BitString.enumList (rootD d n)).filter fun y =>
        decide ((f (encList encBits [x, y, z])).length ≤ rootD d n)) with
    | nil =>
      rintro ⟨hxL, hzL⟩
      have hx_in : x ∈ L := hxL.1 rfl
      have hz_out : z ∉ L := fun hz' => Bool.false_ne_true (hzL.2 hz')
      have hpair : (x, z) ∈ honestPairs d L f n := by
        refine ⟨hx, hz, ⟨fun _ => hz_out, fun _ => hx_in⟩, fun y hy => ?_⟩
        dsimp only
        by_contra hle
        have hy_mem : y ∈ (BitString.enumList (rootD d n)).filter fun y =>
            decide ((f (encList encBits [x, y, z])).length ≤ rootD d n) :=
          List.mem_filter.2 ⟨BitString.mem_enumList.2 hy, decide_eq_true (by omega)⟩
        rw [hsh] at hy_mem
        cases hy_mem
      rw [hempty] at hpair
      exact hpair
    | cons y₀ rest =>
      have hy₀_mem : y₀ ∈ (BitString.enumList (rootD d n)).filter fun y =>
          decide ((f (encList encBits [x, y, z])).length ≤ rootD d n) := by
        rw [hsh]; exact List.mem_cons_self
      obtain ⟨hy₀_enum, hy₀_len⟩ := List.mem_filter.1 hy₀_mem
      have hy₀_r : y₀.length = rootD d n := BitString.mem_enumList.1 hy₀_enum
      have hfy₀_le : (f (encList encBits [x, y₀, z])).length ≤ rootD d n :=
        of_decide_eq_true hy₀_len
      have htake : (f (encList encBits [x, y₀, z])).take (rootD d n) =
          f (encList encBits [x, y₀, z]) := List.take_of_length_le hfy₀_le
      dsimp only
      rw [htake]
      cases hg : gA (f (encList encBits [x, y₀, z]))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rintro ⟨hxL, hzL⟩
        have hx_in : x ∈ L := hxL.1 trivial
        have hz_in : z ∈ L := hzL.1 trivial
        have hS : encList encBits [x, y₀, z] ∈ majThreeLang d L :=
          ⟨x, y₀, z, rfl, by omega, by rw [hx]; exact hy₀_r, Or.inr (Or.inl ⟨hx_in, hz_in⟩)⟩
        have hA : f (encList encBits [x, y₀, z]) ∈ A := (hf_red _).1 hS
        have := (hgA _).1 hA
        rw [hg] at this
        exact Bool.false_ne_true this
      · simp only [↓reduceIte]
        rintro ⟨hxL, hzL⟩
        have hx_out : x ∉ L := fun h => Bool.false_ne_true (hxL.2 h)
        have hz_out : z ∉ L := fun h => Bool.false_ne_true (hzL.2 h)
        have hA : f (encList encBits [x, y₀, z]) ∈ A := (hgA _).2 hg
        obtain ⟨x', y', z', heq, _, _, hdisj⟩ := (hf_red _).2 hA
        have hdec := congrArg (Decoder.list Decoder.bits).decode heq
        simp only [Decoder.decode_enc, List.cons.injEq] at hdec
        obtain ⟨rfl, rfl, rfl, _⟩ := hdec
        rcases hdisj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx_out h1
        · exact hx_out h1
        · exact hz_out h2
  -- By Theorem `\label{2mctheorem}`, `circuitComplexity L n ≤ t n ^ 2` for infinitely many `n`
  have hio_cc := theorem_2mctheorem ht_super hio_approx
  -- Show eventually `(t n ^ 2 : ℝ) ≤ 2 ^ (n ^ ε)`
  have hev_t2 : ∀ᶠ n : ℕ in atTop, ((t n ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    have hgap : 0 < ε - (K : ℝ) / (d : ℝ) := by linarith
    have hpow_dom : ∀ᶠ n : ℕ in atTop,
        (2 * D : ℝ) * (n : ℝ) ^ ((K : ℝ) / (d : ℝ)) < (1 / 2 : ℝ) * (n : ℝ) ^ ε := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - (K : ℝ) / (d : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_gt_atTop (4 * D + 1 : ℝ)),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsplit : (n : ℝ) ^ (ε - (K : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((K : ℝ) / (d : ℝ)) =
          (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hmul : (4 * D + 1 : ℝ) * (n : ℝ) ^ ((K : ℝ) / (d : ℝ)) < (n : ℝ) ^ ε := by
        rw [← hsplit]
        exact mul_lt_mul_of_pos_right hn (by positivity)
      have hnn : 0 ≤ (n : ℝ) ^ ((K : ℝ) / (d : ℝ)) := by positivity
      linarith
    have hlog_dom := eventually_log_sq_lt_rpow hε (4 * D + 4 : ℝ) (12 * D + 4 : ℝ)
    filter_upwards [hpow_dom, hlog_dom, eventually_ge_atTop 4] with n hpd hld hn4
    have hroot_r : ((rootD d n ^ K : ℕ) : ℝ) ≤ (n : ℝ) ^ ((K : ℝ) / (d : ℝ)) := by
      have h1 : ((rootD d n : ℝ)) ^ (d : ℝ) ≤ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (rootD_spec hd n).1
      have h2 : (rootD d n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 : ℝ) / d)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one] at this
        exact this
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      calc (rootD d n : ℝ) ^ (K : ℝ)
          ≤ ((n : ℝ) ^ ((1 : ℝ) / d)) ^ (K : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = (n : ℝ) ^ ((K : ℝ) / d) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    -- Bound `3 * n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 3)`
    have h3n : 3 * n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 3) := by
      have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
      calc 3 * n + 2 ≤ 4 * (n + 2) := by omega
        _ ≤ 4 * 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.mul_le_mul_left 4 hlt.le
        _ = 2 ^ (Nat.log 2 (n + 2) + 3) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    let E : ℕ := D * (rootD d n) ^ K + D * (Nat.log 2 (n + 2) + 3) + (Nat.log 2 (n + 2)) ^ 2 + 1
    have ht_le : t n ≤ 2 ^ E := by
      have h1 : 2 ^ (D * (rootD d n) ^ K) * (3 * n + 2) ^ D ≤
          2 ^ (D * (rootD d n) ^ K + D * (Nat.log 2 (n + 2) + 3)) := by
        calc 2 ^ (D * (rootD d n) ^ K) * (3 * n + 2) ^ D
            ≤ 2 ^ (D * (rootD d n) ^ K) * (2 ^ (Nat.log 2 (n + 2) + 3)) ^ D :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3n D)
          _ = 2 ^ (D * (rootD d n) ^ K + D * (Nat.log 2 (n + 2) + 3)) := by
              rw [← pow_mul, mul_comm (Nat.log 2 (n + 2) + 3) D, ← pow_add]
      have h2 : 2 ^ (D * (rootD d n) ^ K + D * (Nat.log 2 (n + 2) + 3)) ≤ 2 ^ (E - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega)
      have h3 : 2 ^ (Nat.log 2 (n + 2)) ^ 2 ≤ 2 ^ (E - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega)
      have hE : 2 ^ E = 2 ^ (E - 1) + 2 ^ (E - 1) := by
        dsimp [E]; rw [pow_succ, mul_two]
      dsimp [t]; omega
    have h2E_le : (2 * E : ℝ) ≤ (n : ℝ) ^ ε := by
      have hlog1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
        exact_mod_cast (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega : 2 ^ 1 ≤ n + 2)
      have hlog_le_sq : (Nat.log 2 (n + 2) : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ^ 2 := by nlinarith
      have hE_cast : (2 * E : ℝ) =
          (2 * D : ℝ) * ((rootD d n ^ K : ℕ) : ℝ) +
          (2 * D : ℝ) * (Nat.log 2 (n + 2) : ℝ) + 6 * D +
          2 * (Nat.log 2 (n + 2) : ℝ) ^ 2 + 2 := by
        dsimp [E]; push_cast; ring
      have h1 : (2 * D : ℝ) * ((rootD d n ^ K : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε :=
        (mul_le_mul_of_nonneg_left hroot_r (by positivity)).trans hpd.le
      have h2 : (2 * D : ℝ) * (Nat.log 2 (n + 2) : ℝ) + 6 * D +
          2 * (Nat.log 2 (n + 2) : ℝ) ^ 2 + 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε := by
        have : (2 * D : ℝ) * (Nat.log 2 (n + 2) : ℝ) + 6 * D +
            2 * (Nat.log 2 (n + 2) : ℝ) ^ 2 + 2 ≤
            (1 / 2 : ℝ) * ((4 * D + 4 : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 + (12 * D + 4 : ℝ)) := by
          have : (2 * D : ℝ) * (Nat.log 2 (n + 2) : ℝ) ≤
              (2 * D : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
          linarith
        linarith
      linarith
    have ht2_nat : t n ^ 2 ≤ 2 ^ (2 * E) := by
      calc t n ^ 2 ≤ (2 ^ E) ^ 2 := Nat.pow_le_pow_left ht_le 2
        _ = 2 ^ (2 * E) := by rw [← pow_mul, mul_comm]
    calc ((t n ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (2 * E) : ℕ) : ℝ) := by exact_mod_cast ht2_nat
      _ = (2 : ℝ) ^ ((2 * E : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h2E_le)
  have hcontra := (hio_cc.and_eventually (hhard.and hev_t2)).exists
  obtain ⟨n, hcc, hgt, hle⟩ := hcontra
  have hcc_r : (circuitComplexity L n : ℝ) ≤ ((t n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcc
  linarith

/-- **Theorem `\label{NPthm}`** (`li.tex:34-39`):
Under Hypothesis 3 (there exists `L ∈ NP` and `ε > 0` with `circuitComplexity L n > 2 ^ (n ^ ε)`
for all sufficiently large `n`), every `NP`-complete language `A` is complete for `NP` via
`P/poly`-computable, length-increasing many-one reductions. -/
theorem theorem_NPthm (h3 : Hypothesis3) :
    ∀ A : Set (List Bool), NPComplete encBits A → NPCompleteViaPPolyLI A := by
  classical
  obtain ⟨L, hL_NP, ε, hε, hhard⟩ := h3
  intro A hA_NPC
  refine ⟨hA_NPC.1, fun B hB_NP => ?_⟩
  -- Since `A ∈ NP ⊆ EXP`, `A ∈ DTIME(2 ^ n ^ k)` for some `k`
  obtain ⟨k, hA_exp⟩ := mem_EXP_iff.1 (NP_subset_EXP hA_NPC.1)
  -- Choose `d ≥ 1` with `(max k 1) / d < ε`
  let K : ℕ := max k 1
  obtain ⟨d, hd_gt⟩ := exists_nat_gt ((K : ℝ) / ε)
  have hd1 : 1 ≤ d := by
    have hpos : (0 : ℝ) < (K : ℝ) / ε := by
      have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    have : (0 : ℝ) < d := hpos.trans hd_gt
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < d)
  have hdk : (K : ℝ) / (d : ℝ) < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d)]
    have := (div_lt_iff₀ hε).1 hd_gt
    linarith
  -- Many-one reduction `f : majThreeLang d L ≤_m^p A`
  obtain ⟨f, hf_poly, hf_red⟩ := hA_NPC.2 encBits (majThreeLang d L) (majThreeLang_mem_NP d hL_NP)
  -- By Lemma `\label{NPlemma}`, `honestPairs d L f n` is nonempty for all `n ≥ n₀`
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (lemma_NPlemma hε hd1 hdk hhard hA_exp hf_poly hf_red)
  -- Note `A ∉ P` since `L ∉ P` and `L ≤_m^p A`
  have hA_notP : A ∉ P encBits := by
    intro hAP
    have hLP : (L : Set (List Bool)) ∈ P encBits := (hA_NPC.2 encBits L hL_NP).mem_P hAP
    exact not_mem_P_of_circuit_hard hε hhard hLP
  -- Build a `P/poly` LI reduction from `SATBits` to `A`
  let m₀ : ℕ := n₀ + 1
  let pairChoice (m : ℕ) : List Bool × List Bool :=
    if hm : m₀ ≤ m then
      (hn₀ (m ^ d) (by
        have h1 : m ≤ m ^ d := Nat.le_self_pow (by omega) m
        omega)).choose
    else ([], [])
  let advLarge (m : ℕ) : List Bool :=
    encPair encBits encBits (pairChoice m)
  have hadv_poly : PolynomiallyBounded (fun m => (advLarge m).length) := by
    refine PolynomiallyBounded.mono_of_le (g := fun m => 3 * m ^ d + 4) (by fun_prop) fun m => ?_
    dsimp only [advLarge, pairChoice]
    by_cases hm : m₀ ≤ m
    · rw [dite_eq_left hm]
      have hspec := (hn₀ (m ^ d) (by
        have h1 : m ≤ m ^ d := Nat.le_self_pow (by omega) m
        omega)).choose_spec
      simp only [length_encPair, encBits_apply, hspec.1, hspec.2.1]
      omega
    · rw [dite_eq_right hm]
      simp
  let Dpair := Decoder.pair Decoder.bits Decoder.bits
  let gLarge (p : List Bool × List Bool) : List Bool :=
    let xz := Dpair.decode p.1
    f (encList encBits [xz.1, p.2, xz.2])
  have hgLarge : ComputableInPolyTime gLarge (encPair encBits encBits) encBits := by
    have hxz := Dpair.computableInPolyTime.comp (fst encBits encBits)
    have htrip : ComputableInPolyTime
        (fun p : List Bool × List Bool => [(Dpair.decode p.1).1, p.2, (Dpair.decode p.1).2])
        (encPair encBits encBits) (encList encBits) :=
      cons' ((fst encBits encBits).comp hxz)
        (cons' (snd encBits encBits) (cons' ((snd encBits encBits).comp hxz) (const [])))
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    exact hf_poly.comp (henc.comp htrip)
  have hSAT_A : PPolyLIReducible SATBits A := by
    refine pPolyLIReducible_of_eventually_honest hA_notP hadv_poly hgLarge (m₀ := m₀) ?_ ?_
    · intro y hy
      have hle_d : n₀ ≤ y.length ^ d := by
        have h1 : y.length ≤ y.length ^ d := Nat.le_self_pow (by omega) y.length
        omega
      have hspec := (hn₀ (y.length ^ d) hle_d).choose_spec
      set xz := (hn₀ (y.length ^ d) hle_d).choose
      have hval : gLarge (advLarge y.length, y) = f (encList encBits [xz.1, y, xz.2]) := by
        dsimp only [gLarge, advLarge, pairChoice]
        rw [dite_eq_left hy, Dpair.decode_enc]
      rw [hval, ← hf_red]
      obtain ⟨hxlen, hzlen, hdiff, _⟩ := hspec
      constructor
      · intro hySAT
        refine ⟨xz.1, y, xz.2, rfl, by omega, by rw [hxlen, rootD_pow hd1], ?_⟩
        by_cases hxL : xz.1 ∈ L
        · exact Or.inl ⟨hxL, hySAT⟩
        · exact Or.inr (Or.inr ⟨hySAT, by tauto⟩)
      · rintro ⟨x', y', z', heq, _, _, hdisj⟩
        have hdec := congrArg (Decoder.list Decoder.bits).decode heq
        simp only [Decoder.decode_enc, List.cons.injEq] at hdec
        obtain ⟨rfl, rfl, rfl, _⟩ := hdec
        rcases hdisj with ⟨_, hyS⟩ | ⟨hxL, hzL⟩ | ⟨hyS, _⟩
        · exact hyS
        · exact absurd hzL (hdiff.1 hxL)
        · exact hyS
    · intro y hy
      have hle_d : n₀ ≤ y.length ^ d := by
        have h1 : y.length ≤ y.length ^ d := Nat.le_self_pow (by omega) y.length
        omega
      have hspec := (hn₀ (y.length ^ d) hle_d).choose_spec
      set xz := (hn₀ (y.length ^ d) hle_d).choose
      have hval : gLarge (advLarge y.length, y) = f (encList encBits [xz.1, y, xz.2]) := by
        dsimp only [gLarge, advLarge, pairChoice]
        rw [dite_eq_left hy, Dpair.decode_enc]
      rw [hval]
      have hlt := hspec.2.2.2 y (by rw [rootD_pow hd1])
      rwa [rootD_pow hd1] at hlt
  -- Compose with the polynomial-time length-increasing reduction `B ≤_{1,li}^p SATBits`
  have hB_SAT := SATBits_paddable.polyTimeInvertibleLengthIncreasingOneOneReducible Decoder.bits
    (SATBits_npComplete.2 encBits B hB_NP)
  obtain ⟨r, ⟨_, hr_poly, _, _, hr_li⟩, hr_red⟩ :=
    polyTimeInvertibleLengthIncreasingOneOneReducible_iff_manyOneReducibleBy.1 hB_SAT
  exact hSAT_A.comp_polyTimeLI hr_poly (fun x => by simpa using hr_li x) hr_red

end Papers.arxiv_1001_0117
