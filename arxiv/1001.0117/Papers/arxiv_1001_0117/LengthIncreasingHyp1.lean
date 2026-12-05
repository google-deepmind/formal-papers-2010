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
public import Papers.arxiv_1001_0117.LengthIncreasingHyp3
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Length-increasing `P/poly` reductions under Hypothesis 1 (Section 3.1)

Formalizes the Hypothesis 1 theorem of Section 3.1 (`li.tex:134-165`): if there exists `L ∈ NP`
and `ε > 0` such that `L ∉ io-DTIME(2 ^ ⌈n ^ ε⌉)` (`Hypothesis1`), then every `NP`-complete
language `A` is complete for `NP` via `P/poly`-computable, length-increasing many-one reductions.

Rather than encoding 3CNF formulas with variable substitution, the self-reducible disjunction
language `prefixDisjLang p V r` encodes fixed-length pairs of prefix-constrained witness queries
for a polynomial-time verifier `(p, V)` of `L`. Any 2-approximator at length `m ^ r` enables a
3-to-2 prefix-tree pruning loop that decides `L` on `{0,1}^m` in `O(p(m))` queries.

## Main definitions

* `matchesMask`: bitwise prefix-mask compatibility test.
* `prefixDisjLang`: fixed-length `NP` language of disjunctions of two witness-prefix queries.
* `encodePairNode`: fixed-length `m ^ r` encoding of a pair of witness prefixes for `x`.

## Main results

* `prefixDisjLang_mem_NP`: `prefixDisjLang p V r ∈ NP encBits`.
* `theorem_hyp1_length_increasing`: Hypothesis 1 implies every `NP`-complete language is complete
  via `P/poly`-computable, length-increasing reductions (`li.tex:134-138`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Filter

/-! ### Arithmetic helpers and polynomial evaluation -/

private lemma computableInPolyTime_poly_eval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n : ℕ => p.eval n) encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Polynomial.eval_add] using unary_add' ihp ihq
  | monomial d a =>
    simpa only [Polynomial.eval_monomial] using
      unary_mul' (const a) (computableInPolyTime_unary_pow_const d)

private lemma exists_pad_exp (p : Polynomial ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ m : ℕ, 2 ≤ m → m + 4 * p.eval m ≤ m ^ r := by
  let C : ℕ := 1 + 4 * p.eval 1
  refine ⟨p.natDegree + Nat.log 2 C + 2, by omega, fun m hm => ?_⟩
  have hp_le : p.eval m ≤ p.eval 1 * m ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hilt)
  have hC_le : C ≤ m ^ (Nat.log 2 C + 1) := by
    have h1 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
    exact h1.le.trans (Nat.pow_le_pow_left hm _)
  have hm_pow : m ≤ m ^ (p.natDegree + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero _) m
  have hdeg_le : m ^ p.natDegree ≤ m ^ (p.natDegree + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  calc m + 4 * p.eval m
      ≤ m ^ (p.natDegree + 1) + 4 * (p.eval 1 * m ^ (p.natDegree + 1)) :=
        Nat.add_le_add hm_pow
          (Nat.mul_le_mul_left 4 (hp_le.trans (Nat.mul_le_mul_left _ hdeg_le)))
    _ = C * m ^ (p.natDegree + 1) := by dsimp [C]; ring
    _ ≤ m ^ (Nat.log 2 C + 1) * m ^ (p.natDegree + 1) := Nat.mul_le_mul_right _ hC_le
    _ = m ^ (p.natDegree + Nat.log 2 C + 2) := by rw [← pow_add]; congr 1; omega

private lemma rootD_mul_pow {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (m : ℕ) :
    rootD (d * r) (m ^ r) = rootD d m := by
  set a := rootD d m
  obtain ⟨ha1, ha2⟩ := rootD_spec hd m
  have hlo : a ^ (d * r) ≤ m ^ r := by
    rw [pow_mul]; exact Nat.pow_le_pow_left ha1 r
  have hhi : m ^ r < (a + 1) ^ (d * r) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left ha2 (by omega)
  have hdr : 1 ≤ d * r := by nlinarith
  obtain ⟨hb1, hb2⟩ := rootD_spec hdr (m ^ r)
  set b := rootD (d * r) (m ^ r)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (b + 1) ^ (d * r) ≤ a ^ (d * r) := Nat.pow_le_pow_left (by omega) (d * r)
    omega
  · have : (a + 1) ^ (d * r) ≤ b ^ (d * r) := Nat.pow_le_pow_left (by omega) (d * r)
    omega

/-! ### Bitwise prefix mask and fixed-length disjunction language `prefixDisjLang` -/

/-- Test whether witness `u` matches `pref` at every coordinate `j < u.length` where
`mask[j] = true`. -/
@[expose] def matchesMask (u pref mask : List Bool) : Bool :=
  (List.range u.length).all fun j =>
    !(mask.getD j false) || (u.getD j false == pref.getD j false)

private lemma computableInPolyTime_matchesMask :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => matchesMask q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encBits) encBool := by
  let encQ := encPair (encPair encBits encBits) encBits
  have hu : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.1)
      encQ encBits := (fst encBits encBits).comp (fst _ _)
  have hpref : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2)
      encQ encBits := (snd encBits encBits).comp (fst _ _)
  have hmask : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.2)
      encQ encBits := snd _ _
  have htest : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × ℕ =>
        !(p.1.2.getD p.2 false) || (p.1.1.1.getD p.2 false == p.1.1.2.getD p.2 false))
      (encPair encQ encUnary) encBool := by
    have h1 := bool_not.comp (bitsGetDWithInput (hmask.comp (fst encQ encUnary))
      (snd encQ encUnary) false)
    have h2 := bitsGetDWithInput (hu.comp (fst encQ encUnary)) (snd encQ encUnary) false
    have h3 := bitsGetDWithInput (hpref.comp (fst encQ encUnary)) (snd encQ encUnary) false
    have h23 : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × List Bool) × ℕ =>
          p.1.1.1.getD p.2 false == p.1.1.2.getD p.2 false)
        (encPair encQ encUnary) encBool := by
      have heq := decide_eq' h2 h3
      exact heq.of_enc_eq fun p => congrArg encBool (by
        dsimp only [Function.comp_def]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq])
    exact bool_or.comp (h1.prod h23)
  exact allWith htest id' (unary_range' (length_bits.comp hu))

private lemma matchesMask_prefix_iff {W : ℕ} {u pref : List Bool}
    (hu : u.length = W) (hpref : pref.length ≤ W) :
    matchesMask u (pref ++ List.replicate (W - pref.length) false)
      (List.replicate pref.length true ++ List.replicate (W - pref.length) false) = true ↔
      u.take pref.length = pref := by
  simp only [matchesMask, List.all_eq_true, List.mem_range, hu, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro hall
    refine List.ext_getElem (by simp [hu, hpref]) fun j hj1 hj2 => ?_
    have hjW : j < W := lt_of_lt_of_le hj2 hpref
    have h := hall j hjW
    have hm : (List.replicate pref.length true ++ List.replicate (W - pref.length) false).getD
        j false = true := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hj2]),
        List.getElem?_eq_getElem (by simp [hj2]), Option.getD_some, List.getElem_replicate]
    rw [hm] at h
    rcases h with hfalse | heq
    · cases hfalse
    · have hu_j : u.getD j false = u[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hp_j : (pref ++ List.replicate (W - pref.length) false).getD j false = pref[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj2,
          List.getElem?_eq_getElem hj2, Option.getD_some]
      rw [List.getElem_take, ← hu_j, heq, hp_j]
  · intro htake j hjW
    by_cases hj : j < pref.length
    · right
      have hu_j : u.getD j false = u[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hp_j : (pref ++ List.replicate (W - pref.length) false).getD j false = pref[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
          List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hu_j, hp_j]
      have hget := congrArg (fun l : List Bool => l[j]?) htake
      rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hj] at hget
      exact Option.some.inj hget
    · left
      have hlen1 : (List.replicate pref.length true).length = pref.length := List.length_replicate
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_replicate]

/-- Fixed-length `NP` disjunction language for a polynomial-time verifier `(p, V)`: at length `N`
with `m = rootD r N` and `W = p.eval m`, unpacks `(x, p₁, mask₁, p₂, mask₂)` from the first
`m + 4 * W` bits and checks whether `x` has a length-`W` witness matching `(p₁, mask₁)` or
`(p₂, mask₂)`. -/
@[expose] def prefixDisjLang (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (r : ℕ) :
    Set (List Bool) :=
  {z |
    let m := rootD r z.length
    let W := p.eval m
    m + 4 * W ≤ z.length ∧
    ∃ u : List Bool, u.length = W ∧ V (z.take m, u) = true ∧
      (matchesMask u ((z.drop m).take W) ((z.drop (m + W)).take W) = true ∨
        matchesMask u ((z.drop (m + 2 * W)).take W) ((z.drop (m + 3 * W)).take W) = true)}

/-- `prefixDisjLang p V r` belongs to `NP encBits` whenever `V` is polynomial-time and `1 ≤ r`. -/
theorem prefixDisjLang_mem_NP (p : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {r : ℕ} (hr : 1 ≤ r) :
    prefixDisjLang p V r ∈ NP encBits := by
  let Vd (q : List Bool × List Bool) : Bool :=
    let z := q.1
    let m := rootD r z.length
    let W := p.eval m
    let u := q.2.take W
    decide (m + 4 * W ≤ z.length) &&
      V (z.take m, u) &&
      (matchesMask u ((z.drop m).take W) ((z.drop (m + W)).take W) ||
        matchesMask u ((z.drop (m + 2 * W)).take W) ((z.drop (m + 3 * W)).take W))
  have hVd_poly : ComputableInPolyTime Vd (encPair encBits encBits) encBool := by
    let encP := encPair encBits encBits
    have hz : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) encP encBits :=
      fst encBits encBits
    have hw : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) encP encBits :=
      snd encBits encBits
    have hlen : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) encP encUnary :=
      length_bits.comp hz
    have hm : ComputableInPolyTime (fun q : List Bool × List Bool => rootD r q.1.length)
        encP encUnary := (computableInPolyTime_rootD r).comp hlen
    have hW : ComputableInPolyTime (fun q : List Bool × List Bool => p.eval (rootD r q.1.length))
        encP encUnary := (computableInPolyTime_poly_eval p).comp hm
    have h4W : ComputableInPolyTime
        (fun q : List Bool × List Bool => 4 * p.eval (rootD r q.1.length)) encP encUnary :=
      unary_mul.comp ((const 4).prod hW)
    have hlen_ok : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          decide (rootD r q.1.length + 4 * p.eval (rootD r q.1.length) ≤ q.1.length))
        encP encBool := unary_le' (unary_add.comp (hm.prod h4W)) hlen
    have hu : ComputableInPolyTime
        (fun q : List Bool × List Bool => q.2.take (p.eval (rootD r q.1.length))) encP encBits :=
      bitsTakeWithInput hw hW
    have hx : ComputableInPolyTime
        (fun q : List Bool × List Bool => q.1.take (rootD r q.1.length)) encP encBits :=
      bitsTakeWithInput hz hm
    have hVcall : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          V (q.1.take (rootD r q.1.length), q.2.take (p.eval (rootD r q.1.length))))
        encP encBool := hV.comp (hx.prod hu)
    have hp1 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (q.1.drop (rootD r q.1.length)).take (p.eval (rootD r q.1.length))) encP encBits :=
      bitsTakeWithInput (bitsDropWithInput hz hm) hW
    have hm1 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (q.1.drop (rootD r q.1.length + p.eval (rootD r q.1.length))).take
            (p.eval (rootD r q.1.length))) encP encBits :=
      bitsTakeWithInput (bitsDropWithInput hz (unary_add.comp (hm.prod hW))) hW
    have h2W : ComputableInPolyTime
        (fun q : List Bool × List Bool => 2 * p.eval (rootD r q.1.length)) encP encUnary :=
      unary_mul.comp ((const 2).prod hW)
    have h3W : ComputableInPolyTime
        (fun q : List Bool × List Bool => 3 * p.eval (rootD r q.1.length)) encP encUnary :=
      unary_mul.comp ((const 3).prod hW)
    have hp2 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (q.1.drop (rootD r q.1.length + 2 * p.eval (rootD r q.1.length))).take
            (p.eval (rootD r q.1.length))) encP encBits :=
      bitsTakeWithInput (bitsDropWithInput hz (unary_add.comp (hm.prod h2W))) hW
    have hm2 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (q.1.drop (rootD r q.1.length + 3 * p.eval (rootD r q.1.length))).take
            (p.eval (rootD r q.1.length))) encP encBits :=
      bitsTakeWithInput (bitsDropWithInput hz (unary_add.comp (hm.prod h3W))) hW
    have hmatch1 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          matchesMask (q.2.take (p.eval (rootD r q.1.length)))
            ((q.1.drop (rootD r q.1.length)).take (p.eval (rootD r q.1.length)))
            ((q.1.drop (rootD r q.1.length + p.eval (rootD r q.1.length))).take
              (p.eval (rootD r q.1.length))))
        encP encBool :=
      computableInPolyTime_matchesMask.comp ((hu.prod hp1).prod hm1)
    have hmatch2 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          matchesMask (q.2.take (p.eval (rootD r q.1.length)))
            ((q.1.drop (rootD r q.1.length + 2 * p.eval (rootD r q.1.length))).take
              (p.eval (rootD r q.1.length)))
            ((q.1.drop (rootD r q.1.length + 3 * p.eval (rootD r q.1.length))).take
              (p.eval (rootD r q.1.length))))
        encP encBool :=
      computableInPolyTime_matchesMask.comp ((hu.prod hp2).prod hm2)
    exact bool_and.comp ((bool_and.comp (hlen_ok.prod hVcall)).prod
      (bool_or.comp (hmatch1.prod hmatch2)))
  refine mem_NP.2 ⟨p, Vd, hVd_poly, fun z => ?_⟩
  have hm_le : rootD r z.length ≤ z.length :=
    (Nat.le_self_pow (by omega) _).trans (rootD_spec hr z.length).1
  have hW_le : p.eval (rootD r z.length) ≤ p.eval z.length := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le i)
  simp only [prefixDisjLang, Set.mem_ofPred_eq, encBits_apply, Vd, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, u, hu_len, hVu, hmatch⟩
    refine ⟨u ++ List.replicate (p.eval z.length - u.length) false, by simp; omega, ?_⟩
    have htake : (u ++ List.replicate (p.eval z.length - u.length) false).take
        (p.eval (rootD r z.length)) = u := by
      rw [← hu_len, List.take_left]
    rw [htake]
    exact ⟨⟨hlen, hVu⟩, hmatch⟩
  · rintro ⟨w, hw_len, ⟨hlen, hVu⟩, hmatch⟩
    refine ⟨hlen, w.take (p.eval (rootD r z.length)), by simp [hw_len, hW_le], hVu, hmatch⟩

/-- Prefix-extension predicate: `x` admits a valid length-`p.eval |x|` witness extending `pref`. -/
private def hasExt (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (x pref : List Bool) : Prop :=
  ∃ u : List Bool, u.length = p.eval x.length ∧ V (x, u) = true ∧ u.take pref.length = pref

/-- Fixed-length `m ^ r` encoding of `(x, pref₁, pref₂)` into `prefixDisjLang`. -/
@[expose] def encodePairNode (r W : ℕ) (x pref₁ pref₂ : List Bool) : List Bool :=
  let m := x.length
  let p₁ := pref₁ ++ List.replicate (W - pref₁.length) false
  let m₁ := List.replicate pref₁.length true ++ List.replicate (W - pref₁.length) false
  let p₂ := pref₂ ++ List.replicate (W - pref₂.length) false
  let m₂ := List.replicate pref₂.length true ++ List.replicate (W - pref₂.length) false
  let body := x ++ p₁ ++ m₁ ++ p₂ ++ m₂
  body ++ List.replicate (m ^ r - body.length) false

private lemma length_encodePairNode {r W : ℕ} {x pref₁ pref₂ : List Bool}
    (hfit : x.length + 4 * W ≤ x.length ^ r) (h1 : pref₁.length ≤ W) (h2 : pref₂.length ≤ W) :
    (encodePairNode r W x pref₁ pref₂).length = x.length ^ r := by
  simp only [encodePairNode, List.length_append, List.length_replicate]
  omega

private lemma mem_prefixDisjLang_encodePairNode {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {r : ℕ} (hr : 1 ≤ r) {x pref₁ pref₂ : List Bool}
    (hfit : x.length + 4 * p.eval x.length ≤ x.length ^ r)
    (h1 : pref₁.length ≤ p.eval x.length) (h2 : pref₂.length ≤ p.eval x.length) :
    encodePairNode r (p.eval x.length) x pref₁ pref₂ ∈ prefixDisjLang p V r ↔
      hasExt p V x pref₁ ∨ hasExt p V x pref₂ := by
  set m := x.length
  set W := p.eval m
  set p₁ := pref₁ ++ List.replicate (W - pref₁.length) false
  set m₁ := List.replicate pref₁.length true ++ List.replicate (W - pref₁.length) false
  set p₂ := pref₂ ++ List.replicate (W - pref₂.length) false
  set m₂ := List.replicate pref₂.length true ++ List.replicate (W - pref₂.length) false
  set pad := List.replicate (m ^ r - (x ++ p₁ ++ m₁ ++ p₂ ++ m₂).length) false
  have hp1_len : p₁.length = W := by simp [p₁]; omega
  have hm1_len : m₁.length = W := by simp [m₁]; omega
  have hp2_len : p₂.length = W := by simp [p₂]; omega
  have hm2_len : m₂.length = W := by simp [m₂]; omega
  set z := encodePairNode r W x pref₁ pref₂
  have hz_eq : z = x ++ p₁ ++ m₁ ++ p₂ ++ m₂ ++ pad := rfl
  have hz_len : z.length = m ^ r := length_encodePairNode hfit h1 h2
  have hroot : rootD r z.length = m := by rw [hz_len, rootD_pow hr]
  have htake_x : z.take m = x := by
    rw [hz_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    simp [m]
  have hdrop_p1 : (z.drop m).take W = p₁ := by
    rw [hz_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      show m = x.length from rfl, List.drop_left, ← hp1_len, List.take_left]
  have hdrop_m1 : (z.drop (m + W)).take W = m₁ := by
    rw [hz_eq, List.append_assoc, List.append_assoc, List.append_assoc,
      show m + W = (x ++ p₁).length by simp [m, hp1_len], List.drop_left, ← hm1_len, List.take_left]
  have hdrop_p2 : (z.drop (m + 2 * W)).take W = p₂ := by
    rw [hz_eq, List.append_assoc, List.append_assoc,
      show m + 2 * W = (x ++ p₁ ++ m₁).length by simp [m, hp1_len, hm1_len]; omega,
      List.drop_left, ← hp2_len, List.take_left]
  have hdrop_m2 : (z.drop (m + 3 * W)).take W = m₂ := by
    rw [hz_eq, List.append_assoc,
      show m + 3 * W = (x ++ p₁ ++ m₁ ++ p₂).length by
        simp [m, hp1_len, hm1_len, hp2_len]; omega,
      List.drop_left, ← hm2_len, List.take_left]
  change (let m' := rootD r z.length; let W' := p.eval m';
    m' + 4 * W' ≤ z.length ∧
    ∃ u : List Bool, u.length = W' ∧ V (z.take m', u) = true ∧
      (matchesMask u ((z.drop m').take W') ((z.drop (m' + W')).take W') = true ∨
        matchesMask u ((z.drop (m' + 2 * W')).take W') ((z.drop (m' + 3 * W')).take W') = true)) ↔
    hasExt p V x pref₁ ∨ hasExt p V x pref₂
  dsimp only
  rw [hroot, hz_len, htake_x, hdrop_p1, hdrop_m1, hdrop_p2, hdrop_m2]
  have hfit' : m + 4 * p.eval m ≤ m ^ r := hfit
  simp only [hfit', true_and, hasExt]
  constructor
  · rintro ⟨u, hu_len, hVu, hm1 | hm2⟩
    · exact Or.inl ⟨u, hu_len, hVu, (matchesMask_prefix_iff hu_len h1).1 hm1⟩
    · exact Or.inr ⟨u, hu_len, hVu, (matchesMask_prefix_iff hu_len h2).1 hm2⟩
  · rintro (⟨u, hu_len, hVu, htake⟩ | ⟨u, hu_len, hVu, htake⟩)
    · exact ⟨u, hu_len, hVu, Or.inl ((matchesMask_prefix_iff hu_len h1).2 htake)⟩
    · exact ⟨u, hu_len, hVu, Or.inr ((matchesMask_prefix_iff hu_len h2).2 htake)⟩

private lemma computableInPolyTime_encodePairNode (r : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        encodePairNode r q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by
  let encQ := encPair (encPair encUnary encBits) (encPair encBits encBits)
  have hW : ComputableInPolyTime (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.1.1)
      encQ encUnary := (fst encUnary encBits).comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.1.2)
      encQ encBits := (snd encUnary encBits).comp (fst _ _)
  have hp1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.2.1)
      encQ encBits := (fst encBits encBits).comp (snd _ _)
  have hp2 : ComputableInPolyTime (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.2.2)
      encQ encBits := (snd encBits encBits).comp (snd _ _)
  have hrepF := bitsReplicate false
  have hrepT := bitsReplicate true
  have hpart1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        q.2.1 ++ List.replicate (q.1.1 - q.2.1.length) false) encQ encBits :=
    bitsAppend hp1 (hrepF.comp (unary_sub' hW (length_bits.comp hp1)))
  have hmask1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        List.replicate q.2.1.length true ++ List.replicate (q.1.1 - q.2.1.length) false)
      encQ encBits :=
    bitsAppend (hrepT.comp (length_bits.comp hp1))
      (hrepF.comp (unary_sub' hW (length_bits.comp hp1)))
  have hpart2 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        q.2.2 ++ List.replicate (q.1.1 - q.2.2.length) false) encQ encBits :=
    bitsAppend hp2 (hrepF.comp (unary_sub' hW (length_bits.comp hp2)))
  have hmask2 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        List.replicate q.2.2.length true ++ List.replicate (q.1.1 - q.2.2.length) false)
      encQ encBits :=
    bitsAppend (hrepT.comp (length_bits.comp hp2))
      (hrepF.comp (unary_sub' hW (length_bits.comp hp2)))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        q.1.2 ++
          (q.2.1 ++ List.replicate (q.1.1 - q.2.1.length) false) ++
          (List.replicate q.2.1.length true ++ List.replicate (q.1.1 - q.2.1.length) false) ++
          (q.2.2 ++ List.replicate (q.1.1 - q.2.2.length) false) ++
          (List.replicate q.2.2.length true ++ List.replicate (q.1.1 - q.2.2.length) false))
      encQ encBits :=
    bitsAppend (bitsAppend (bitsAppend (bitsAppend hx hpart1) hmask1) hpart2) hmask2
  have hpow : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.1.2.length ^ r) encQ encUnary :=
    (computableInPolyTime_unary_pow_const r).comp (length_bits.comp hx)
  have hpad : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
        List.replicate (q.1.2.length ^ r -
          (q.1.2 ++
            (q.2.1 ++ List.replicate (q.1.1 - q.2.1.length) false) ++
            (List.replicate q.2.1.length true ++
              List.replicate (q.1.1 - q.2.1.length) false) ++
            (q.2.2 ++ List.replicate (q.1.1 - q.2.2.length) false) ++
            (List.replicate q.2.2.length true ++
              List.replicate (q.1.1 - q.2.2.length) false)).length)
          false) encQ encBits :=
    hrepF.comp (unary_sub' hpow (length_bits.comp hbody))
  exact bitsAppend hbody hpad

/-! ### 3-to-2 prefix-tree pruning loop and padded decider -/

/-- One 3-to-2 pruning step using a 2-approximator oracle `g` on `(a ∨ b, b ∨ c)`. -/
private def pruneOnce (g : List Bool × List Bool → Bool × Bool) (r W : ℕ) (x : List Bool)
    (st : Bool × List (List Bool)) : Bool × List (List Bool) :=
  if st.2.length < 3 then st
  else
    let a := st.2.getD 0 []
    let b := st.2.getD 1 []
    let c := st.2.getD 2 []
    let rest := st.2.drop 3
    let q₁ := encodePairNode r W x a b
    let q₂ := encodePairNode r W x b c
    let ans := g (q₁, q₂)
    if ans.1 then
      if ans.2 then (st.1, a :: c :: rest)
      else (st.1, b :: c :: rest)
    else
      if ans.2 then (st.1, a :: b :: rest)
      else (true, a :: b :: rest)

/-- Expand a frontier of size `≤ 2` by one bit and prune twice back to size `≤ 2`. -/
private def expandAndPrune (g : List Bool × List Bool → Bool × Bool) (r W : ℕ) (x : List Bool)
    (st : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let cand : List (List Bool) :=
    if st.2.length = 0 then []
    else if st.2.length = 1 then
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true]]
    else
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true],
       st.2.getD 1 [] ++ [false], st.2.getD 1 [] ++ [true]]
  pruneOnce g r W x (pruneOnce g r W x (st.1, cand))

private lemma pruneOnce_structural (g : List Bool × List Bool → Bool × Bool) (r W t : ℕ)
    (x : List Bool) (st : Bool × List (List Bool))
    (hlen : ∀ u ∈ st.2, u.length = t) :
    (pruneOnce g r W x st).2.length = (if st.2.length < 3 then st.2.length else st.2.length - 1) ∧
      ∀ u ∈ (pruneOnce g r W x st).2, u.length = t := by
  unfold pruneOnce
  by_cases hlt : st.2.length < 3
  · simp only [hlt, ↓reduceIte]; exact ⟨trivial, hlen⟩
  · simp only [hlt, ↓reduceIte]
    have h0 : st.2.getD 0 [] ∈ st.2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h1m : st.2.getD 1 [] ∈ st.2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h2m : st.2.getD 2 [] ∈ st.2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    cases (g (encodePairNode r W x (st.2.getD 0 []) (st.2.getD 1 []),
        encodePairNode r W x (st.2.getD 1 []) (st.2.getD 2 []))).1 <;>
      cases (g (encodePairNode r W x (st.2.getD 0 []) (st.2.getD 1 []),
        encodePairNode r W x (st.2.getD 1 []) (st.2.getD 2 []))).2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ⟨by simp; omega, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu1
      · exact hlen _ h0
      · rcases List.mem_cons.1 hu1 with rfl | hu2
        · exact hlen _ h1m
        · exact hlen _ (List.mem_of_mem_drop hu2)
    · refine ⟨by simp; omega, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu1
      · exact hlen _ h0
      · rcases List.mem_cons.1 hu1 with rfl | hu2
        · exact hlen _ h1m
        · exact hlen _ (List.mem_of_mem_drop hu2)
    · refine ⟨by simp; omega, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu1
      · exact hlen _ h1m
      · rcases List.mem_cons.1 hu1 with rfl | hu2
        · exact hlen _ h2m
        · exact hlen _ (List.mem_of_mem_drop hu2)
    · refine ⟨by simp; omega, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu1
      · exact hlen _ h0
      · rcases List.mem_cons.1 hu1 with rfl | hu2
        · exact hlen _ h2m
        · exact hlen _ (List.mem_of_mem_drop hu2)

private lemma expandAndPrune_structural (g : List Bool × List Bool → Bool × Bool) (r W t : ℕ)
    (x : List Bool) (st : Bool × List (List Bool))
    (hlen : ∀ u ∈ st.2, u.length = t) :
    (expandAndPrune g r W x st).2.length ≤ 2 ∧
      ∀ u ∈ (expandAndPrune g r W x st).2, u.length = t + 1 := by
  dsimp only [expandAndPrune]
  set cand : List (List Bool) :=
    if st.2.length = 0 then []
    else if st.2.length = 1 then
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true]]
    else
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true],
       st.2.getD 1 [] ++ [false], st.2.getD 1 [] ++ [true]]
  have hcand_len : cand.length ≤ 4 := by
    dsimp only [cand]; split_ifs <;> simp
  have hcand_el : ∀ u ∈ cand, u.length = t + 1 := by
    dsimp only [cand]
    split_ifs with h0 h1
    · intro u hu; cases hu
    · have h0m : st.2.getD 0 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h0l : (st.2.getD 0 []).length = t := hlen _ h0m
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rw [List.length_append, List.length_singleton, h0l]
    · have h0m : st.2.getD 0 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h1m : st.2.getD 1 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h0l : (st.2.getD 0 []).length = t := hlen _ h0m
      have h1l : (st.2.getD 1 []).length = t := hlen _ h1m
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [List.length_append, List.length_singleton, h0l]
      · rw [List.length_append, List.length_singleton, h0l]
      · rw [List.length_append, List.length_singleton, h1l]
      · rw [List.length_append, List.length_singleton, h1l]
  have hp1 := pruneOnce_structural g r W (t + 1) x (st.1, cand) hcand_el
  have hp2 := pruneOnce_structural g r W (t + 1) x (pruneOnce g r W x (st.1, cand)) hp1.2
  refine ⟨?_, hp2.2⟩
  have h1 : (pruneOnce g r W x (st.1, cand)).2.length ≤ 3 := by
    rw [hp1.1]; dsimp only; split_ifs <;> omega
  rw [hp2.1]; split_ifs <;> omega

private lemma pruneOnce_semantic {p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (hver : IsVerifier encBits p V L)
    {r : ℕ} (hr : 1 ≤ r) {g : List Bool × List Bool → Bool × Bool} {x : List Bool}
    (hfit : x.length + 4 * p.eval x.length ≤ x.length ^ r)
    (happrox : TwoApproximatesAt (prefixDisjLang p V r) g (x.length ^ r))
    {st : Bool × List (List Bool)}
    (hsub : ∀ u ∈ st.2, u.length ≤ p.eval x.length)
    (hsound : st.1 = true → x ∈ L)
    (hcomp : x ∈ L → st.1 = true ∨ ∃ u ∈ st.2, hasExt p V x u) :
    ((pruneOnce g r (p.eval x.length) x st).1 = true → x ∈ L) ∧
      (x ∈ L → (pruneOnce g r (p.eval x.length) x st).1 = true ∨
        ∃ u ∈ (pruneOnce g r (p.eval x.length) x st).2, hasExt p V x u) := by
  unfold pruneOnce
  by_cases hlt : st.2.length < 3
  · simp only [hlt, ↓reduceIte]; exact ⟨hsound, hcomp⟩
  · simp only [hlt, ↓reduceIte]
    set a := st.2.getD 0 []
    set b := st.2.getD 1 []
    set c := st.2.getD 2 []
    set rest := st.2.drop 3
    have hsplit : st.2 = a :: b :: c :: rest := by
      rcases hst : st.2 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, xs⟩⟩⟩
      · simp [hst] at hlt
      · simp [hst] at hlt
      · simp [hst] at hlt
      · simp [a, b, c, rest, hst]
    have ha_le : a.length ≤ p.eval x.length := hsub a (by rw [hsplit]; simp)
    have hb_le : b.length ≤ p.eval x.length := hsub b (by rw [hsplit]; simp)
    have hc_le : c.length ≤ p.eval x.length := hsub c (by rw [hsplit]; simp)
    set q₁ := encodePairNode r (p.eval x.length) x a b
    set q₂ := encodePairNode r (p.eval x.length) x b c
    have hq1_len : q₁.length = x.length ^ r := length_encodePairNode hfit ha_le hb_le
    have hq2_len : q₂.length = x.length ^ r := length_encodePairNode hfit hb_le hc_le
    have hq1_mem : q₁ ∈ prefixDisjLang p V r ↔ hasExt p V x a ∨ hasExt p V x b :=
      mem_prefixDisjLang_encodePairNode hr hfit ha_le hb_le
    have hq2_mem : q₂ ∈ prefixDisjLang p V r ↔ hasExt p V x b ∨ hasExt p V x c :=
      mem_prefixDisjLang_encodePairNode hr hfit hb_le hc_le
    have hbad := happrox q₁ q₂ hq1_len hq2_len
    have hext_mem : ∀ pref, hasExt p V x pref → x ∈ L := by
      rintro pref ⟨u, hu, hVu, _⟩
      exact (hver x).2 ⟨u, hu, hVu⟩
    cases hg1 : (g (q₁, q₂)).1 <;> cases hg2 : (g (q₁, q₂)).2
    · -- `(false, false)`: cannot have `q₁ ∉ L_disj ∧ q₂ ∉ L_disj`, hence `x ∈ L`
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxL : x ∈ L := by
        by_contra hnot
        apply hbad
        rw [hg1, hg2]
        refine ⟨⟨fun h => (Bool.false_ne_true h).elim, fun hq1 => ?_⟩,
          ⟨fun h => (Bool.false_ne_true h).elim, fun hq2 => ?_⟩⟩
        · rcases hq1_mem.1 hq1 with h | h <;> exact (hnot (hext_mem _ h)).elim
        · rcases hq2_mem.1 hq2 with h | h <;> exact (hnot (hext_mem _ h)).elim
      exact ⟨fun _ => hxL, fun _ => Or.inl trivial⟩
    · -- `(false, true)`: `q₂ ∈ L_disj → q₁ ∈ L_disj`, so drop `c`
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hsound, fun hxL => ?_⟩
      rcases hcomp hxL with hf | ⟨u, hu, hux⟩
      · exact Or.inl hf
      · rw [hsplit] at hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | hrest
        · exact Or.inr ⟨a, by simp, hux⟩
        · exact Or.inr ⟨b, by simp, hux⟩
        · have hq2 : q₂ ∈ prefixDisjLang p V r := hq2_mem.2 (Or.inr hux)
          have hq1 : q₁ ∈ prefixDisjLang p V r := by
            by_contra hq1_not
            apply hbad
            rw [hg1, hg2]
            exact ⟨⟨fun h => (Bool.false_ne_true h).elim, fun h => (hq1_not h).elim⟩,
              ⟨fun _ => hq2, fun _ => rfl⟩⟩
          rcases hq1_mem.1 hq1 with ha | hb
          · exact Or.inr ⟨a, by simp, ha⟩
          · exact Or.inr ⟨b, by simp, hb⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hux⟩
    · -- `(true, false)`: `q₁ ∈ L_disj → q₂ ∈ L_disj`, so drop `a`
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hsound, fun hxL => ?_⟩
      rcases hcomp hxL with hf | ⟨u, hu, hux⟩
      · exact Or.inl hf
      · rw [hsplit] at hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | hrest
        · have hq1 : q₁ ∈ prefixDisjLang p V r := hq1_mem.2 (Or.inl hux)
          have hq2 : q₂ ∈ prefixDisjLang p V r := by
            by_contra hq2_not
            apply hbad
            rw [hg1, hg2]
            exact ⟨⟨fun _ => hq1, fun _ => rfl⟩,
              ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hq2_not h).elim⟩⟩
          rcases hq2_mem.1 hq2 with hb | hc
          · exact Or.inr ⟨b, by simp, hb⟩
          · exact Or.inr ⟨c, by simp, hc⟩
        · exact Or.inr ⟨b, by simp, hux⟩
        · exact Or.inr ⟨c, by simp, hux⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hux⟩
    · -- `(true, true)`: cannot have `q₁ ∈ L_disj ∧ q₂ ∈ L_disj`, so `¬ hasExt b`; drop `b`
      simp only [↓reduceIte]
      refine ⟨hsound, fun hxL => ?_⟩
      rcases hcomp hxL with hf | ⟨u, hu, hux⟩
      · exact Or.inl hf
      · rw [hsplit] at hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | hrest
        · exact Or.inr ⟨a, by simp, hux⟩
        · exfalso
          apply hbad
          rw [hg1, hg2]
          exact ⟨⟨fun _ => hq1_mem.2 (Or.inr hux), fun _ => rfl⟩,
            ⟨fun _ => hq2_mem.2 (Or.inl hux), fun _ => rfl⟩⟩
        · exact Or.inr ⟨c, by simp, hux⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hux⟩

private lemma expandAndPrune_semantic {p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (hver : IsVerifier encBits p V L)
    {r t : ℕ} (hr : 1 ≤ r) {g : List Bool × List Bool → Bool × Bool} {x : List Bool}
    (ht : t < p.eval x.length)
    (hfit : x.length + 4 * p.eval x.length ≤ x.length ^ r)
    (happrox : TwoApproximatesAt (prefixDisjLang p V r) g (x.length ^ r))
    {st : Bool × List (List Bool)}
    (hst_len : st.2.length ≤ 2)
    (hst_el : ∀ u ∈ st.2, u.length = t)
    (hsound : st.1 = true → x ∈ L)
    (hcomp : x ∈ L → st.1 = true ∨ ∃ u ∈ st.2, hasExt p V x u) :
    ((expandAndPrune g r (p.eval x.length) x st).1 = true → x ∈ L) ∧
      (x ∈ L → (expandAndPrune g r (p.eval x.length) x st).1 = true ∨
        ∃ u ∈ (expandAndPrune g r (p.eval x.length) x st).2, hasExt p V x u) := by
  dsimp only [expandAndPrune]
  set cand : List (List Bool) :=
    if st.2.length = 0 then []
    else if st.2.length = 1 then
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true]]
    else
      [st.2.getD 0 [] ++ [false], st.2.getD 0 [] ++ [true],
       st.2.getD 1 [] ++ [false], st.2.getD 1 [] ++ [true]]
  have hcand_el : ∀ u ∈ cand, u.length = t + 1 := by
    dsimp only [cand]
    split_ifs with h0 h1
    · intro u hu; cases hu
    · have h0m : st.2.getD 0 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h0l : (st.2.getD 0 []).length = t := hst_el _ h0m
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rw [List.length_append, List.length_singleton, h0l]
    · have h0m : st.2.getD 0 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h1m : st.2.getD 1 [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have h0l : (st.2.getD 0 []).length = t := hst_el _ h0m
      have h1l : (st.2.getD 1 []).length = t := hst_el _ h1m
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [List.length_append, List.length_singleton, h0l]
      · rw [List.length_append, List.length_singleton, h0l]
      · rw [List.length_append, List.length_singleton, h1l]
      · rw [List.length_append, List.length_singleton, h1l]
  have hcand_comp : x ∈ L → st.1 = true ∨ ∃ u ∈ cand, hasExt p V x u := by
    intro hxL
    rcases hcomp hxL with hf | ⟨pref, hpref_mem, u, hu_len, hVu, htake⟩
    · exact Or.inl hf
    · have hpref_len : pref.length = t := hst_el pref hpref_mem
      have hnext_ext : hasExt p V x (pref ++ [u[t]'(by omega)]) := by
        refine ⟨u, hu_len, hVu, ?_⟩
        rw [List.length_append, List.length_singleton, hpref_len,
          List.take_succ_eq_append_getElem (by omega)]
        congr 1
        rw [← hpref_len]
        exact htake
      have hmem_cand : pref ++ [u[t]'(by omega)] ∈ cand := by
        have hst_cases : st.2 = [pref] ∨
            (∃ a b, st.2 = [a, b] ∧ (pref = a ∨ pref = b)) := by
          rcases hlist : st.2 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
          · rw [hlist] at hpref_mem; cases hpref_mem
          · rw [hlist] at hpref_mem
            simp only [List.mem_singleton] at hpref_mem
            exact Or.inl (by rw [hpref_mem])
          · rw [hlist] at hpref_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpref_mem
            exact Or.inr ⟨a, b, rfl, hpref_mem⟩
          · rw [hlist] at hst_len; simp at hst_len
        rcases hst_cases with h1 | ⟨a, b, h2, rfl | rfl⟩
        · dsimp only [cand]
          rw [h1]
          cases u[t]'(by omega) <;> simp
        · dsimp only [cand]
          rw [h2]
          cases u[t]'(by omega) <;> simp
        · dsimp only [cand]
          rw [h2]
          cases u[t]'(by omega) <;> simp
      exact Or.inr ⟨_, hmem_cand, hnext_ext⟩
  have hp1_str := pruneOnce_structural g r (p.eval x.length) (t + 1) x (st.1, cand) hcand_el
  have hp1_sem := pruneOnce_semantic hver hr hfit happrox (st := (st.1, cand))
    (fun u hu => by have := hcand_el u hu; omega) hsound hcand_comp
  exact pruneOnce_semantic hver hr hfit happrox
    (st := pruneOnce g r (p.eval x.length) x (st.1, cand))
    (fun u hu => by have := hp1_str.2 u hu; omega) hp1_sem.1 hp1_sem.2

private lemma computableInPolyTime_pruneOnce (r : ℕ)
    {g : (List Bool × List Bool) × ℕ → Bool × Bool}
    (hg : ComputableInPolyTime g (encPair (encPair encBits encBits) encUnary)
      (encPair encBool encBool)) :
    ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
        pruneOnce (fun pq => g (pq, q.1.1.2)) r q.1.2 q.1.1.1 q.2)
      (encPair (encPair (encPair encBits encUnary) encUnary) (encPair encBool (encList encBits)))
      (encPair encBool (encList encBits)) := by
  let encPar := encPair (encPair encBits encUnary) encUnary
  let encSt := encPair encBool (encList encBits)
  let encQ := encPair encPar encSt
  have hx : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.1.1.1) encQ encBits :=
    (fst encBits encUnary).comp ((fst _ encUnary).comp (fst encPar encSt))
  have hP : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.1.1.2) encQ encUnary :=
    (snd encBits encUnary).comp ((fst _ encUnary).comp (fst encPar encSt))
  have hW : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.1.2) encQ encUnary := (snd _ encUnary).comp (fst encPar encSt)
  have hst : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2) encQ encSt := snd encPar encSt
  have hflag : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.1) encQ encBool := (fst encBool (encList encBits)).comp hst
  have hL : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2) encQ (encList encBits) := (snd encBool (encList encBits)).comp hst
  have ha : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.getD 0 []) encQ encBits := listGetDWithInput hL (const 0) []
  have hb : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.getD 1 []) encQ encBits := listGetDWithInput hL (const 1) []
  have hc : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.getD 2 []) encQ encBits := listGetDWithInput hL (const 2) []
  have hrest : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.drop 3) encQ (encList encBits) := listDropWithInput hL (const 3)
  have hq1 : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 0 []) (q.2.2.getD 1 [])) encQ encBits :=
    (computableInPolyTime_encodePairNode r).comp ((hW.prod hx).prod (ha.prod hb))
  have hq2 : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 1 []) (q.2.2.getD 2 [])) encQ encBits :=
    (computableInPolyTime_encodePairNode r).comp ((hW.prod hx).prod (hb.prod hc))
  have hans : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      g ((encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 0 []) (q.2.2.getD 1 []),
          encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 1 []) (q.2.2.getD 2 [])), q.1.1.2))
      encQ (encPair encBool encBool) :=
    hg.comp ((hq1.prod hq2).prod hP)
  have ha1 : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (g ((encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 0 []) (q.2.2.getD 1 []),
           encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 1 []) (q.2.2.getD 2 [])), q.1.1.2)).1)
      encQ encBool := (fst encBool encBool).comp hans
  have ha2 : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (g ((encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 0 []) (q.2.2.getD 1 []),
           encodePairNode r q.1.2 q.1.1.1 (q.2.2.getD 1 []) (q.2.2.getD 2 [])), q.1.1.2)).2)
      encQ encBool := (snd encBool encBool).comp hans
  have hbrTT : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (q.2.1, q.2.2.getD 0 [] :: q.2.2.getD 2 [] :: q.2.2.drop 3)) encQ encSt :=
    hflag.prod (cons' ha (cons' hc hrest))
  have hbrTF : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (q.2.1, q.2.2.getD 1 [] :: q.2.2.getD 2 [] :: q.2.2.drop 3)) encQ encSt :=
    hflag.prod (cons' hb (cons' hc hrest))
  have hbrFT : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (q.2.1, q.2.2.getD 0 [] :: q.2.2.getD 1 [] :: q.2.2.drop 3)) encQ encSt :=
    hflag.prod (cons' ha (cons' hb hrest))
  have hbrFF : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      (true, q.2.2.getD 0 [] :: q.2.2.getD 1 [] :: q.2.2.drop 3)) encQ encSt :=
    (const true).prod (cons' ha (cons' hb hrest))
  have hlt3 : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      decide (q.2.2.length < 3)) encQ encBool :=
    unary_lt' ((length_list encBits).comp hL) (const 3)
  have hite := ite_decide hlt3 hst
    (ComputableInPolyTime.ite ha1 (ComputableInPolyTime.ite ha2 hbrTT hbrTF)
      (ComputableInPolyTime.ite ha2 hbrFT hbrFF))
  exact hite.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_expandAndPrune (r : ℕ)
    {g : (List Bool × List Bool) × ℕ → Bool × Bool}
    (hg : ComputableInPolyTime g (encPair (encPair encBits encBits) encUnary)
      (encPair encBool encBool)) :
    ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
        expandAndPrune (fun pq => g (pq, q.1.1.2)) r q.1.2 q.1.1.1 q.2)
      (encPair (encPair (encPair encBits encUnary) encUnary) (encPair encBool (encList encBits)))
      (encPair encBool (encList encBits)) := by
  let encPar := encPair (encPair encBits encUnary) encUnary
  let encSt := encPair encBool (encList encBits)
  let encQ := encPair encPar encSt
  have hpar : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.1) encQ encPar := fst encPar encSt
  have hflag : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.1) encQ encBool := (fst encBool (encList encBits)).comp (snd encPar encSt)
  have hL : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2) encQ (encList encBits) := (snd encBool (encList encBits)).comp (snd encPar encSt)
  have hlen : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.length) encQ encUnary := (length_list encBits).comp hL
  have ha : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.getD 0 []) encQ encBits := listGetDWithInput hL (const 0) []
  have hb : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
      q.2.2.getD 1 []) encQ encBits := listGetDWithInput hL (const 1) []
  have ha0 := bitsAppend ha (const [false])
  have ha1 := bitsAppend ha (const [true])
  have hb0 := bitsAppend hb (const [false])
  have hb1 := bitsAppend hb (const [true])
  have hc1 := cons' ha0 (cons' ha1 (const []))
  have hc2 := cons' ha0 (cons' ha1 (cons' hb0 (cons' hb1 (const []))))
  have hcand : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × (Bool × List (List Bool)) =>
        if q.2.2.length = 0 then []
        else if q.2.2.length = 1 then [q.2.2.getD 0 [] ++ [false], q.2.2.getD 0 [] ++ [true]]
        else [q.2.2.getD 0 [] ++ [false], q.2.2.getD 0 [] ++ [true],
              q.2.2.getD 1 [] ++ [false], q.2.2.getD 1 [] ++ [true]])
      encQ (encList encBits) :=
    (ite_decide (decide_eq' hlen (const 0)) (const [])
      (ite_decide (decide_eq' hlen (const 1)) hc1 hc2)).of_enc_eq fun _ => rfl
  have hpr := computableInPolyTime_pruneOnce r hg
  have hstep1 := (hpar.prod (hflag.prod hcand)).trans hpr
  have hstep2 := (hpar.prod hstep1).trans hpr
  exact hstep2.of_enc_eq fun _ => rfl

/-- Padded tree-pruning decider for `L` using `hyp3TwoApproxPadded` as 2-approximator. -/
private def hyp1DeciderPadded (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (r d k : ℕ) (f : List Bool → List Bool) (gA : List Bool → Bool)
    (inp : List Bool × ℕ) : Bool :=
  let x := inp.1
  let P := inp.2
  let W := p.eval x.length
  let st := (expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, P)) r W x)^[W]
    (false, [[]])
  st.1 || st.2.any fun u => V (x, u)

private lemma computableInPolyTime_hyp1DeciderPadded (p : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (r d k : ℕ) {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {gA : List Bool → Bool}
    (hgA : ComputableInO gA encBits encBool
      (fun y => 2 ^ y.length ^ k) (fun y => 2 ^ y.length ^ k)) :
    ComputableInPolyTime (hyp1DeciderPadded p V r d k f gA) (encPair encBits encUnary) encBool := by
  let encIn := encPair encBits encUnary
  let encPar := encPair (encPair encBits encUnary) encUnary
  let encSt := encPair encBool (encList encBits)
  have hx : ComputableInPolyTime (fun inp : List Bool × ℕ => inp.1) encIn encBits :=
    fst encBits encUnary
  have hW : ComputableInPolyTime (fun inp : List Bool × ℕ => p.eval inp.1.length) encIn encUnary :=
    (computableInPolyTime_poly_eval p).comp (length_bits.comp hx)
  have hpar : ComputableInPolyTime (fun inp : List Bool × ℕ => (inp, p.eval inp.1.length))
      encIn encPar := id'.prod hW
  have hinit : ComputableInPolyTime (fun _ : List Bool × ℕ => (false, [[]])) encIn encSt :=
    const (false, [[]])
  have happrox := computableInPolyTime_hyp3TwoApproxPadded (d * r) k hf hgA
  have hstep := computableInPolyTime_expandAndPrune r happrox
  have hpb_x : PolyBounded (fun inp : List Bool × ℕ => (encIn inp).length)
      (fun inp => inp.1.length) :=
    (length_bits.comp hx).polyBounded
  have hpb_W : PolyBounded (fun inp : List Bool × ℕ => (encIn inp).length)
      (fun inp => p.eval inp.1.length) := hW.polyBounded
  have hsize : PolyBounded (fun inp : List Bool × ℕ => (encIn inp).length)
      (fun inp => 4 * p.eval inp.1.length + 12) :=
    ((PolyBounded.const 4).mul hpb_W).add (.const 12)
  have hloop := iterateWith_spec (encIn := encIn) (encPar := encPar) (encState := encSt)
    (par := fun inp : List Bool × ℕ => (inp, p.eval inp.1.length))
    (count := fun inp => p.eval inp.1.length)
    (init := fun _ => (false, [[]]))
    (step := fun par st =>
      expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, par.1.2))
        r par.2 par.1.1 st)
    hpar hW hinit hstep
    (fun _ i st => st.2.length ≤ 2 ∧ ∀ u ∈ st.2, u.length = i)
    (fun _ => ⟨by simp, by simp⟩)
    (fun inp i st _ hinv => expandAndPrune_structural _ r _ i inp.1 st hinv.2)
    hsize
    (fun inp i st hi hinv => by
      have hsum : (st.2.map fun u => 2 * u.length + 1).sum ≤ 2 * (2 * p.eval inp.1.length + 1) := by
        have h1 : (st.2.map fun u => 2 * u.length + 1).sum ≤
            st.2.length * (2 * p.eval inp.1.length + 1) := by
          refine (List.sum_le_length_nsmul _ (2 * p.eval inp.1.length + 1) ?_).trans_eq (by simp)
          intro k hk
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
          have := hinv.2 u hu
          omega
        exact h1.trans (Nat.mul_le_mul_right _ hinv.1)
      simp only [encSt, length_encPair, encBool_apply, List.length_singleton, length_encList,
        encBits_apply]
      omega)
  have hflag : ComputableInPolyTime
      (fun inp : List Bool × ℕ =>
        ((expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, inp.2))
          r (p.eval inp.1.length) inp.1)^[p.eval inp.1.length] (false, [[]])).1)
      encIn encBool := (fst encBool (encList encBits)).comp hloop.1
  have hfront : ComputableInPolyTime
      (fun inp : List Bool × ℕ =>
        ((expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, inp.2))
          r (p.eval inp.1.length) inp.1)^[p.eval inp.1.length] (false, [[]])).2)
      encIn (encList encBits) := (snd encBool (encList encBits)).comp hloop.1
  have hany : ComputableInPolyTime
      (fun inp : List Bool × ℕ =>
        ((expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, inp.2))
          r (p.eval inp.1.length) inp.1)^[p.eval inp.1.length] (false, [[]])).2.any
          fun u => V (inp.1, u))
      encIn encBool := anyWith hV hx hfront
  exact bool_or.comp (hflag.prod hany)

/-! ### Growth helper and main Theorem (`li.tex:134-165`) -/

private lemma eventually_mul_pow_le_two_pow_ceil {ε a : ℝ} (hε : 0 < ε) (ha : a < ε)
    (C D : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      C * 2 ^ (D * ⌊(m : ℝ) ^ a⌋₊) * (m + 1) ^ D ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := by
  have hgap : 0 < ε - a := by linarith
  have hpow : ∀ᶠ m : ℕ in atTop,
      (D : ℝ) * (m : ℝ) ^ a < (1 / 2 : ℝ) * (m : ℝ) ^ ε := by
    by_cases ha_nn : 0 ≤ a
    · have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε - a)) atTop atTop :=
        (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_gt_atTop (2 * D + 1 : ℝ)),
        eventually_ge_atTop 1] with m hm hm1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hsplit : (m : ℝ) ^ (ε - a) * (m : ℝ) ^ a = (m : ℝ) ^ ε := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have h1 : (2 * D + 1 : ℝ) * (m : ℝ) ^ a < (m : ℝ) ^ ε := by
        rw [← hsplit]; exact mul_lt_mul_of_pos_right hm (by positivity)
      have hnn : 0 ≤ (m : ℝ) ^ a := by positivity
      linarith
    · have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ ε) atTop atTop :=
        (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_gt_atTop (2 * D + 2 : ℝ)),
        eventually_ge_atTop 1] with m hm hm1
      have h1 : (m : ℝ) ^ a ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by linarith)
      have hDnn : (0 : ℝ) ≤ D := by positivity
      nlinarith
  have hlog_dom : ∀ᶠ m : ℕ in atTop,
      (Nat.log 2 (C + 1) + 1 : ℝ) + (D : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ ε := by
    have ho := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 by norm_num)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hnat : ∀ᶠ m : ℕ in atTop,
        Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ (ε / 2) := by
      have ho2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).bound
        (show (0 : ℝ) < 1 by norm_num)
      have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      filter_upwards [ht.eventually ho2, eventually_ge_atTop 1] with m hm _
      have hlnn : 0 ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hrnn : 0 ≤ ((m : ℝ) + 1) ^ (ε / 2) := by positivity
      simpa [Real.norm_of_nonneg hlnn, Real.norm_of_nonneg hrnn] using hm
    have hbig : ∀ᶠ m : ℕ in atTop,
        2 * ((Nat.log 2 (C + 1) + 1 + D : ℝ) +
          (D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) ≤ (m : ℝ) ^ (ε / 2) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    filter_upwards [hnat, hbig, eventually_ge_atTop 2] with m hlm hbm hm2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (ε / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
    have hnl : (Nat.log 2 (m + 1) : ℝ) ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hle : (2 : ℝ) ^ (Nat.log 2 (m + 1) : ℕ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at this
    have hm1_le : ((m : ℝ) + 1) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) := by
      have hle : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      calc ((m : ℝ) + 1) ^ (ε / 2) ≤ (2 * (m : ℝ)) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (2 : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hDlog : (D : ℝ) * (Nat.log 2 (m + 1) : ℝ) ≤
        ((D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) * (m : ℝ) ^ (ε / 2) := by
      have h1 : (Nat.log 2 (m + 1) : ℝ) ≤
          (2 : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) / Real.log 2 :=
        hnl.trans (div_le_div_of_nonneg_right (hlm.trans hm1_le) hlog2_pos.le)
      calc (D : ℝ) * (Nat.log 2 (m + 1) : ℝ)
          ≤ (D : ℝ) * ((2 : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) * (m : ℝ) ^ (ε / 2) := by ring
    have hsplit : (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) = (m : ℝ) ^ ε := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hconst : (Nat.log 2 (C + 1) + 1 + D : ℝ) ≤
        (Nat.log 2 (C + 1) + 1 + D : ℝ) * (m : ℝ) ^ (ε / 2) :=
      le_mul_of_one_le_right (by positivity) hm_ge1
    have hcomb : (Nat.log 2 (C + 1) + 1 : ℝ) + (D : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) ≤
        ((Nat.log 2 (C + 1) + 1 + D : ℝ) + (D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) *
          (m : ℝ) ^ (ε / 2) := by linarith
    have hmul : 2 * (((Nat.log 2 (C + 1) + 1 + D : ℝ) +
          (D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) * (m : ℝ) ^ (ε / 2)) ≤ (m : ℝ) ^ ε := by
      rw [← hsplit]
      have : 2 * ((Nat.log 2 (C + 1) + 1 + D : ℝ) +
          (D : ℝ) * (2 : ℝ) ^ (ε / 2) / Real.log 2) * (m : ℝ) ^ (ε / 2) ≤
          (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hbm (by positivity)
      linarith
    linarith
  filter_upwards [hpow, hlog_dom, eventually_ge_atTop 1] with m hpm hlm hm1
  have hC : C ≤ 2 ^ (Nat.log 2 (C + 1) + 1) :=
    (Nat.le_succ C).trans (Nat.lt_pow_succ_log_self (by norm_num) (C + 1)).le
  have hm_pow : m + 1 ≤ 2 ^ (Nat.log 2 (m + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) (m + 1)).le
  have hfloor : (⌊(m : ℝ) ^ a⌋₊ : ℝ) ≤ (m : ℝ) ^ a := Nat.floor_le (by positivity)
  have hexp_r : ((Nat.log 2 (C + 1) + 1 + D * ⌊(m : ℝ) ^ a⌋₊ +
      D * (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ ε := by
    have hcast : ((Nat.log 2 (C + 1) + 1 + D * ⌊(m : ℝ) ^ a⌋₊ +
        D * (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) =
        (Nat.log 2 (C + 1) + 1 : ℝ) + (D : ℝ) * (⌊(m : ℝ) ^ a⌋₊ : ℝ) +
        (D : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hDf : (D : ℝ) * (⌊(m : ℝ) ^ a⌋₊ : ℝ) ≤ (D : ℝ) * (m : ℝ) ^ a :=
      mul_le_mul_of_nonneg_left hfloor (by positivity)
    linarith
  have hexp_nat : Nat.log 2 (C + 1) + 1 + D * ⌊(m : ℝ) ^ a⌋₊ +
      D * (Nat.log 2 (m + 1) + 1) ≤ ⌈(m : ℝ) ^ ε⌉₊ :=
    Nat.cast_le.1 (hexp_r.trans (Nat.le_ceil _))
  calc C * 2 ^ (D * ⌊(m : ℝ) ^ a⌋₊) * (m + 1) ^ D
      ≤ 2 ^ (Nat.log 2 (C + 1) + 1) * 2 ^ (D * ⌊(m : ℝ) ^ a⌋₊) *
          (2 ^ (Nat.log 2 (m + 1) + 1)) ^ D :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_left hm_pow D)
    _ = 2 ^ (Nat.log 2 (C + 1) + 1 + D * ⌊(m : ℝ) ^ a⌋₊ + D * (Nat.log 2 (m + 1) + 1)) := by
        rw [← pow_mul, mul_comm (Nat.log 2 (m + 1) + 1) D, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := Nat.pow_le_pow_right (by norm_num) hexp_nat

/-- **Hypothesis 1 Theorem** (`li.tex:134-165`):
If there exist `L ∈ NP` and `ε > 0` with `L ∉ io-DTIME(2 ^ ⌈n ^ ε⌉)` (`Hypothesis1`), then every
`NP`-complete language `A` is complete for `NP` via `P/poly`-computable, length-increasing
many-one reductions. -/
theorem theorem_hyp1_length_increasing (h1 : Hypothesis1) :
    ∀ A : Set (List Bool), NPComplete encBits A → NPCompleteViaPPolyLI A := by
  classical
  obtain ⟨L, hL_NP, ε, hε, hnot_io⟩ := h1
  obtain ⟨p, V, hV_poly, hV_ver⟩ := mem_NP.1 hL_NP
  obtain ⟨r, hr1, hr_fit⟩ := exists_pad_exp p
  have hLdisj_NP : prefixDisjLang p V r ∈ NP encBits :=
    prefixDisjLang_mem_NP p hV_poly hr1
  intro A hA_NPC
  refine ⟨hA_NPC.1, fun B hB_NP => ?_⟩
  obtain ⟨k, hA_exp⟩ := mem_EXP_iff.1 (NP_subset_EXP hA_NPC.1)
  let gA : List Bool → Bool := indicator A
  have hgA : ∀ y, y ∈ A ↔ gA y = true := (indicator_eq_iff (A := A)).1 rfl
  have hgAO : ComputableInO gA encBits encBool
      (fun y => 2 ^ y.length ^ k) (fun y => 2 ^ y.length ^ k) :=
    computableInO_indicator_of_mem_DTIME hA_exp
  -- Choose `d ≥ 1` with `K / d < ε` where `K = max k 1`
  let K : ℕ := max k 1
  have hK1 : 1 ≤ K := le_max_right k 1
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
  have hdr1 : 1 ≤ d * r := by nlinarith
  -- Reduction `f : majThreeLang (d * r) (prefixDisjLang p V r) ≤_m^p A`
  obtain ⟨f, hf_poly, hf_red⟩ :=
    hA_NPC.2 encBits (majThreeLang (d * r) (prefixDisjLang p V r))
      (majThreeLang_mem_NP (d * r) hLdisj_NP)
  -- Show `honestPairs (d * r) (prefixDisjLang p V r) f (m ^ r)` is eventually nonempty
  have hev_honest : ∀ᶠ m : ℕ in atTop,
      (honestPairs (d * r) (prefixDisjLang p V r) f (m ^ r)).Nonempty := by
    by_contra hnot
    have hio_empty : ∃ᶠ m : ℕ in atTop,
        honestPairs (d * r) (prefixDisjLang p V r) f (m ^ r) = ∅ := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun m hm => Set.not_nonempty_iff_eq_empty.1 hm
    let ν (x : List Bool) : ℕ := (rootD d x.length) ^ K
    have hν : ComputableInPolyTime ν encBits encUnary :=
      (computableInPolyTime_unary_pow_const K).comp
        ((computableInPolyTime_rootD d).comp length_bits)
    have hdec_pad := computableInPolyTime_hyp1DeciderPadded p hV_poly r d k hf_poly hgAO
    obtain ⟨C, D, hO⟩ := hdec_pad.exists_computableInO_pad hν
    let decideFn (x : List Bool) : Bool := hyp1DeciderPadded p V r d k f gA (x, 2 ^ ν x)
    let Bdec : Set (List Bool) := {x | decideFn x = true}
    have hBdec_DTIME : Bdec ∈ DTIME encBits (fun m => 2 ^ ⌈(m : ℝ) ^ ε⌉₊) := by
      have hroot_le (m : ℕ) : (rootD d m) ^ K ≤ ⌊(m : ℝ) ^ ((K : ℝ) / (d : ℝ))⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (rootD d m : ℝ) ^ (d : ℝ) ≤ (m : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast (rootD_spec hd1 m).1
        have h2 : (rootD d m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / d) := by
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 : ℝ) / d)
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne',
            Real.rpow_one] at this
          exact this
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        calc (rootD d m : ℝ) ^ (K : ℝ)
            ≤ ((m : ℝ) ^ ((1 : ℝ) / d)) ^ (K : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = (m : ℝ) ^ ((K : ℝ) / d) := by
              rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      have hev_le : ∀ᶠ m : ℕ in atTop,
          C * 2 ^ (D * (rootD d m) ^ K) * (m + 1) ^ D ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := by
        filter_upwards [eventually_mul_pow_le_two_pow_ceil hε hdk C D] with m hm
        exact (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left C
            (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D (hroot_le m))))).trans hm
      have hmem1 : Bdec ∈ DTIME encBits (fun m => C * 2 ^ (D * (rootD d m) ^ K) * (m + 1) ^ D) :=
        setOf_mem_DTIME_of_computableInO hO fun x => le_rfl
      exact DTIME_mono_of_eventually_le hev_le hmem1
    -- Show `decideFn x = true ↔ x ∈ L` for every `m ≥ 2` where `honestPairs ... (m ^ r) = ∅`
    have hio_agree : ∃ᶠ m : ℕ in atTop, ∀ x : List Bool, x.length = m → (x ∈ L ↔ x ∈ Bdec) := by
      refine (hio_empty.and_eventually (eventually_ge_atTop 2)).mono fun m ⟨hempty, hm2⟩ x hx => ?_
      have happrox : TwoApproximatesAt (prefixDisjLang p V r)
          (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, 2 ^ ν x)) (m ^ r) := by
        intro u v hu hv
        have hmax : max u.length v.length = m ^ r := by rw [hu, hv, max_self]
        have hlogP : Nat.log 2 (2 ^ ν x) = (rootD d m) ^ K := by
          rw [Nat.log_pow one_lt_two]; simp [ν, hx]
        have hrCap_eq :
            min (rootD (d * r) (max u.length v.length))
              (rootD (max k 1) (Nat.log 2 (2 ^ ν x))) = rootD (d * r) (m ^ r) := by
          rw [hmax, hlogP, rootD_pow hK1, rootD_mul_pow hd1 hr1 m, min_self]
        dsimp only
        rw [hyp3TwoApproxPadded_eq_of_cap hrCap_eq]
        cases hsh : ((BitString.enumList (rootD (d * r) (m ^ r))).filter fun y =>
            decide ((f (encList encBits [u, y, v])).length ≤ rootD (d * r) (m ^ r))) with
        | nil =>
          rintro ⟨huL, hvL⟩
          have hu_in : u ∈ prefixDisjLang p V r := huL.1 rfl
          have hv_out : v ∉ prefixDisjLang p V r := fun hv' => Bool.false_ne_true (hvL.2 hv')
          have hpair : (u, v) ∈ honestPairs (d * r) (prefixDisjLang p V r) f (m ^ r) := by
            refine ⟨hu, hv, ⟨fun _ => hv_out, fun _ => hu_in⟩, fun y hy => ?_⟩
            dsimp only
            by_contra hle
            have hy_mem : y ∈ (BitString.enumList (rootD (d * r) (m ^ r))).filter fun y =>
                decide ((f (encList encBits [u, y, v])).length ≤ rootD (d * r) (m ^ r)) :=
              List.mem_filter.2 ⟨BitString.mem_enumList.2 hy, decide_eq_true (by omega)⟩
            rw [hsh] at hy_mem
            cases hy_mem
          rw [hempty] at hpair
          exact hpair
        | cons y₀ rest =>
          have hy₀_mem : y₀ ∈ (BitString.enumList (rootD (d * r) (m ^ r))).filter fun y =>
              decide ((f (encList encBits [u, y, v])).length ≤ rootD (d * r) (m ^ r)) := by
            rw [hsh]; exact List.mem_cons_self
          obtain ⟨hy₀_enum, hy₀_len⟩ := List.mem_filter.1 hy₀_mem
          have hy₀_r : y₀.length = rootD (d * r) (m ^ r) := BitString.mem_enumList.1 hy₀_enum
          have hfy₀_le : (f (encList encBits [u, y₀, v])).length ≤ rootD (d * r) (m ^ r) :=
            of_decide_eq_true hy₀_len
          dsimp only
          rw [List.take_of_length_le hfy₀_le]
          cases hg : gA (f (encList encBits [u, y₀, v]))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rintro ⟨huL, hvL⟩
            have hS : encList encBits [u, y₀, v] ∈ majThreeLang (d * r) (prefixDisjLang p V r) :=
              ⟨u, y₀, v, rfl, by omega, by rw [hu]; exact hy₀_r,
                Or.inr (Or.inl ⟨huL.1 trivial, hvL.1 trivial⟩)⟩
            have := (hgA _).1 ((hf_red _).1 hS)
            rw [hg] at this
            exact Bool.false_ne_true this
          · simp only [↓reduceIte]
            rintro ⟨huL, hvL⟩
            have hu_out : u ∉ prefixDisjLang p V r := fun h => Bool.false_ne_true (huL.2 h)
            have hv_out : v ∉ prefixDisjLang p V r := fun h => Bool.false_ne_true (hvL.2 h)
            obtain ⟨u', y', v', heq, _, _, hdisj⟩ := (hf_red _).2 ((hgA _).2 hg)
            have hdec := congrArg (Decoder.list Decoder.bits).decode heq
            simp only [Decoder.decode_enc, List.cons.injEq] at hdec
            obtain ⟨rfl, rfl, rfl, _⟩ := hdec
            rcases hdisj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu_out h1
            · exact hu_out h1
            · exact hv_out h2
      have hfit : x.length + 4 * p.eval x.length ≤ x.length ^ r := by
        rw [hx]; exact hr_fit m hm2
      have happrox_x : TwoApproximatesAt (prefixDisjLang p V r)
          (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, 2 ^ ν x)) (x.length ^ r) := by
        rw [hx]; exact happrox
      -- Prove structural + semantic loop invariant by induction up to `W = p.eval x.length`
      let step := expandAndPrune (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, 2 ^ ν x))
        r (p.eval x.length) x
      have hloop : ∀ i ≤ p.eval x.length,
          let st := step^[i] (false, [[]])
          st.2.length ≤ 2 ∧ (∀ u ∈ st.2, u.length = i) ∧
            (st.1 = true → x ∈ L) ∧ (x ∈ L → st.1 = true ∨ ∃ u ∈ st.2, hasExt p V x u) := by
        intro i hi
        induction i with
        | zero =>
          refine ⟨by simp, by simp, fun h => Bool.false_ne_true h |>.elim, fun hxL => ?_⟩
          obtain ⟨u, hu_len, hVu⟩ := (hV_ver x).1 hxL
          exact Or.inr ⟨[], by simp, ⟨u, hu_len, hVu, by simp⟩⟩
        | succ i ih =>
          obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
          rw [Function.iterate_succ_apply']
          have hstr := expandAndPrune_structural
            (fun pq => hyp3TwoApproxPadded (d * r) k f gA (pq, 2 ^ ν x))
            r (p.eval x.length) i x _ h2
          have hsem := expandAndPrune_semantic hV_ver hr1 (by omega) hfit happrox_x h1 h2 h3 h4
          exact ⟨hstr.1, hstr.2, hsem.1, hsem.2⟩
      obtain ⟨_, hlen_W, hsound_W, hcomp_W⟩ := hloop (p.eval x.length) le_rfl
      change x ∈ L ↔ hyp1DeciderPadded p V r d k f gA (x, 2 ^ ν x) = true
      dsimp only [hyp1DeciderPadded]
      rw [Bool.or_eq_true, List.any_eq_true]
      constructor
      · intro hxL
        rcases hcomp_W hxL with hf | ⟨pref, hpref_mem, u, hu_len, hVu, htake⟩
        · exact Or.inl hf
        · have hpref_len : pref.length = p.eval x.length := hlen_W pref hpref_mem
          have hu_eq : u = pref := by
            have := htake
            rw [hpref_len, ← hu_len, List.take_length] at this
            exact this
          exact Or.inr ⟨pref, hpref_mem, hu_eq ▸ hVu⟩
      · rintro (hf | ⟨pref, hpref_mem, hVpref⟩)
        · exact hsound_W hf
        · exact (hV_ver x).2 ⟨pref, hlen_W pref hpref_mem, hVpref⟩
    exact hnot_io ⟨Bdec, hBdec_DTIME, hio_agree⟩
  -- `A ∉ P`: otherwise `L ∈ P ⊆ DTIME(2 ^ ⌈n ^ ε⌉) ⊆ io-DTIME(2 ^ ⌈n ^ ε⌉)`
  have hA_notP : A ∉ P encBits := by
    intro hAP
    have hLP : L ∈ P encBits := (hA_NPC.2 encBits L hL_NP).mem_P hAP
    obtain ⟨deg, hL_dt⟩ := mem_P_iff_exists_mem_DTIME.1 hLP
    have hdom : ∀ᶠ m : ℕ in atTop, m ^ deg ≤ 2 ^ ⌈(m : ℝ) ^ ε⌉₊ := by
      have h0 := eventually_mul_pow_le_two_pow_ceil hε (show (0 : ℝ) < ε from hε) 1 deg
      filter_upwards [h0] with m hm
      have h1 : m ^ deg ≤ 1 * 2 ^ (deg * ⌊(m : ℝ) ^ (0 : ℝ)⌋₊) * (m + 1) ^ deg := by
        have h2 : 1 ≤ 2 ^ (deg * ⌊(m : ℝ) ^ (0 : ℝ)⌋₊) := Nat.one_le_two_pow
        have h3 : m ^ deg ≤ (m + 1) ^ deg := Nat.pow_le_pow_left (Nat.le_succ m) deg
        calc m ^ deg = 1 * 1 * m ^ deg := by ring
          _ ≤ 1 * 2 ^ (deg * ⌊(m : ℝ) ^ (0 : ℝ)⌋₊) * (m + 1) ^ deg :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 1 h2) h3
      exact h1.trans hm
    have hL_sub : L ∈ DTIME encBits (fun m => 2 ^ ⌈(m : ℝ) ^ ε⌉₊) :=
      DTIME_mono_of_eventually_le hdom hL_dt
    exact hnot_io ⟨L, hL_sub, Filter.Frequently.of_forall fun _ _ _ => Iff.rfl⟩
  -- Extract `m₀` so `honestPairs (d * r) (prefixDisjLang p V r) f (m ^ r)` is nonempty for `m ≥ m₀`
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev_honest
  let s₀ : ℕ := m₀ + 1
  let pairChoice (s : ℕ) : List Bool × List Bool :=
    if hs : s₀ ≤ s then
      (hm₀ (s ^ d) (by
        have h1 : s ≤ s ^ d := Nat.le_self_pow (by omega) s
        omega)).choose
    else ([], [])
  let advLarge (s : ℕ) : List Bool := encPair encBits encBits (pairChoice s)
  have hadv_poly : PolynomiallyBounded (fun s => (advLarge s).length) := by
    refine PolynomiallyBounded.mono_of_le (g := fun s => 3 * s ^ (d * r) + 4) (by fun_prop)
      fun s => ?_
    dsimp only [advLarge, pairChoice]
    by_cases hs : s₀ ≤ s
    · rw [dite_eq_left hs]
      have hle_sd : m₀ ≤ s ^ d := by
        have h1 : s ≤ s ^ d := Nat.le_self_pow (by omega) s
        omega
      have hspec := (hm₀ (s ^ d) hle_sd).choose_spec
      rw [length_encPair, encBits_apply, encBits_apply, hspec.1, hspec.2.1, ← pow_mul]
      omega
    · rw [dite_eq_right hs]
      simp
  let Dpair := Decoder.pair Decoder.bits Decoder.bits
  let gLarge (q : List Bool × List Bool) : List Bool :=
    let xz := Dpair.decode q.1
    f (encList encBits [xz.1, q.2, xz.2])
  have hgLarge : ComputableInPolyTime gLarge (encPair encBits encBits) encBits := by
    have hxz := Dpair.computableInPolyTime.comp (fst encBits encBits)
    have htrip : ComputableInPolyTime
        (fun q : List Bool × List Bool => [(Dpair.decode q.1).1, q.2, (Dpair.decode q.1).2])
        (encPair encBits encBits) (encList encBits) :=
      cons' ((fst encBits encBits).comp hxz)
        (cons' (snd encBits encBits) (cons' ((snd encBits encBits).comp hxz) (const [])))
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    exact hf_poly.comp (henc.comp htrip)
  have hSAT_A : PPolyLIReducible SATBits A := by
    refine pPolyLIReducible_of_eventually_honest hA_notP hadv_poly hgLarge (m₀ := s₀) ?_ ?_
    · intro y hy
      have hle_d : m₀ ≤ y.length ^ d := by
        have h1 : y.length ≤ y.length ^ d := Nat.le_self_pow (by omega) y.length
        omega
      have hspec := (hm₀ (y.length ^ d) hle_d).choose_spec
      set xz := (hm₀ (y.length ^ d) hle_d).choose
      have hval : gLarge (advLarge y.length, y) = f (encList encBits [xz.1, y, xz.2]) := by
        dsimp only [gLarge, advLarge, pairChoice]
        rw [dite_eq_left hy, Dpair.decode_enc]
      rw [hval, ← hf_red]
      obtain ⟨hxlen, hzlen, hdiff, _⟩ := hspec
      have hroot_y : rootD (d * r) ((y.length ^ d) ^ r) = y.length := by
        rw [← pow_mul, rootD_pow hdr1]
      constructor
      · intro hySAT
        refine ⟨xz.1, y, xz.2, rfl, by omega, by rw [hxlen]; exact hroot_y.symm, ?_⟩
        by_cases hxL : xz.1 ∈ prefixDisjLang p V r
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
      have hle_d : m₀ ≤ y.length ^ d := by
        have h1 : y.length ≤ y.length ^ d := Nat.le_self_pow (by omega) y.length
        omega
      have hspec := (hm₀ (y.length ^ d) hle_d).choose_spec
      set xz := (hm₀ (y.length ^ d) hle_d).choose
      have hval : gLarge (advLarge y.length, y) = f (encList encBits [xz.1, y, xz.2]) := by
        dsimp only [gLarge, advLarge, pairChoice]
        rw [dite_eq_left hy, Dpair.decode_enc]
      rw [hval]
      have hroot_y : rootD (d * r) ((y.length ^ d) ^ r) = y.length := by
        rw [← pow_mul, rootD_pow hdr1]
      have hlt := hspec.2.2.2 y hroot_y.symm
      rwa [hroot_y] at hlt
  have hB_SAT := SATBits_paddable.polyTimeInvertibleLengthIncreasingOneOneReducible Decoder.bits
    (SATBits_npComplete.2 encBits B hB_NP)
  obtain ⟨red, ⟨_, hred_poly, _, _, hred_li⟩, hred_iff⟩ :=
    polyTimeInvertibleLengthIncreasingOneOneReducible_iff_manyOneReducibleBy.1 hB_SAT
  exact hSAT_A.comp_polyTimeLI hred_poly (fun x => by simpa using hred_li x) hred_iff

end Papers.arxiv_1001_0117
