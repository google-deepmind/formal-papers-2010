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
import Papers.arxiv_1001_0117.InstanceCompression
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Length-increasing `P/poly` reductions under Hypothesis 2 (Section 3.2)

Formalizes Section 3.2 (`li.tex:167-307`): if there exists `H' ∈ coNP` with `H' ∉ io-NP/poly`
(`Hypothesis2`), then every `coNP`-complete (and hence every `NP`-complete) language is complete
via `P/poly`-computable, length-increasing many-one reductions.

## Main definitions

* `UNSATBits`: bit-string encoding of `UNSAT` (`SATBitsᶜ`).
* `hyp2Join`: marked disjoint union `S = 0 H' ∪ 1 UNSATBits` (`li.tex:192`).
* `hyp2MajLang`: intermediate majority language `L` (`li.tex:200`).

## Main results

* `lemma_hyp2_honest_pair`: Section 3.2, Lemma 1 (`li.tex:208-212`), proved via `theorem_fs_bh`.
* `lemma_hyp2_honest_on_S`: Section 3.2, Lemma 2 (`li.tex:260-263`).
* `observation_hyp2_nonmember`: Section 3.2, Observation (`li.tex:268-271`).
* `theorem_hyp2_coNP`, `theorem_hyp2_length_increasing`: Section 3.2, Theorem (`li.tex:173-177`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Filter

/-! ### `UNSATBits`, `andTupleLang ∈ coNP`, `hyp2Join`, and `hyp2MajLang` -/

/-- Bit-string encoding of `UNSAT` through `cnfDecoder` (`SATBitsᶜ`). -/
@[expose] def UNSATBits : Set (List Bool) :=
  cnfDecoder.decode ⁻¹' UNSAT

/-- `UNSATBits` is the complement of `SATBits`. -/
theorem UNSATBits_eq_compl : UNSATBits = SATBitsᶜ := rfl

/-- `UNSATBits` is `coNP`-complete under `encBits`. -/
theorem UNSATBits_coNPComplete : coNPComplete encBits UNSATBits := by
  refine ⟨by change SATBitsᶜᶜ ∈ NP encBits; rw [compl_compl]; exact SATBits_npComplete.1, ?_⟩
  intro α encA B hB
  have hBc : Bᶜ ∈ NP encA := hB
  obtain ⟨r, hr_poly, hr_red⟩ := SATBits_npComplete.2 encA Bᶜ hBc
  exact ⟨r, hr_poly, fun a => by
    change a ∈ B ↔ r a ∉ SATBits
    have := hr_red a
    simp only [Set.mem_compl_iff] at this
    tauto⟩

/-- `UNSATBits` is paddable under `encBits`. -/
theorem UNSATBits_paddable : Paddable encBits UNSATBits :=
  UNSAT_paddable.preimage_decode cnfDecoder

/-- The fixed-length AND-tuple language `andTupleLang H'` is in `coNP` whenever `H' ∈ coNP`. -/
theorem andTupleLang_mem_coNP {H' : Set (List Bool)} (hH' : H' ∈ coNP encBits) :
    andTupleLang H' ∈ coNP encBits := by
  change (andTupleLang H')ᶜ ∈ NP encBits
  obtain ⟨p, V, hV_poly, hV_ver⟩ := mem_NP.1 hH'
  have hp_poly : ComputableInPolyTime (fun k : ℕ => p.eval k) encUnary encUnary := by
    have hall : ∀ q : Polynomial ℕ,
        ComputableInPolyTime (fun k : ℕ => q.eval k) encUnary encUnary := fun q => by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        simpa only [Polynomial.eval_add] using unary_add' ih₁ ih₂
      | monomial d a =>
        simpa only [Polynomial.eval_monomial] using
          unary_mul' (const a) (computableInPolyTime_unary_pow_const d)
    exact hall p
  let D := Decoder.pair (Decoder.pair Decoder.unary Decoder.bits) Decoder.bits
  let V' (q : List Bool × List Bool) : Bool :=
    let w := q.1
    let n := rootD 2 w.length
    if w.length ≠ n * n then true
    else
      let ic := (D.decode q.2).1
      decide (ic.1 < n) && decide (ic.2.length = p.eval n) && V ((w.drop (ic.1 * n)).take n, ic.2)
  have hV'_poly : ComputableInPolyTime V' (encPair encBits encBits) encBool := by
    let encP := encPair encBits encBits
    have hw : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) encP encBits :=
      fst encBits encBits
    have hu : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) encP encBits :=
      snd encBits encBits
    have hlen : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) encP encUnary :=
      length_bits.comp hw
    have hn : ComputableInPolyTime (fun q : List Bool × List Bool => rootD 2 q.1.length)
        encP encUnary := (computableInPolyTime_rootD 2).comp hlen
    have hnn : ComputableInPolyTime
        (fun q : List Bool × List Bool => rootD 2 q.1.length * rootD 2 q.1.length)
        encP encUnary := unary_mul.comp (hn.prod hn)
    have hbad : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          decide (q.1.length ≠ rootD 2 q.1.length * rootD 2 q.1.length))
        encP encBool := by
      have heq := decide_eq' hlen hnn
      have hite : ComputableInPolyTime
          (fun q : List Bool × List Bool =>
            if q.1.length = rootD 2 q.1.length * rootD 2 q.1.length then false else true)
          encP encBool := ite_decide heq (const false) (const true)
      refine hite.of_enc_eq fun q => congrArg encBool (by
        by_cases h : q.1.length = rootD 2 q.1.length * rootD 2 q.1.length
        · rw [ite_eq_left h, decide_eq_false (not_not.2 h)]
        · rw [ite_eq_right h, decide_eq_true h])
    have hic := (fst (encPair encUnary encBits) encBits).comp (D.computableInPolyTime.comp hu)
    have hi : ComputableInPolyTime (fun q : List Bool × List Bool => (D.decode q.2).1.1)
        encP encUnary := (fst encUnary encBits).comp hic
    have hc : ComputableInPolyTime (fun q : List Bool × List Bool => (D.decode q.2).1.2)
        encP encBits := (snd encUnary encBits).comp hic
    have hblk : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          (q.1.drop ((D.decode q.2).1.1 * rootD 2 q.1.length)).take (rootD 2 q.1.length))
        encP encBits :=
      bitsTakeWithInput (bitsDropWithInput hw (unary_mul.comp (hi.prod hn))) hn
    have hgood : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          decide ((D.decode q.2).1.1 < rootD 2 q.1.length) &&
            decide ((D.decode q.2).1.2.length = p.eval (rootD 2 q.1.length)) &&
            V ((q.1.drop ((D.decode q.2).1.1 * rootD 2 q.1.length)).take (rootD 2 q.1.length),
              (D.decode q.2).1.2))
        encP encBool := by
      have hlt := unary_lt' hi hn
      have hcle := decide_eq' (length_bits.comp hc) (hp_poly.comp hn)
      have hv := hV_poly.comp (hblk.prod hc)
      fun_prop
    exact (ite_decide hbad (const true) hgood).of_enc_eq fun _ => rfl
  let Q : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 3
  refine mem_NP.2 ⟨Q, V', hV'_poly, fun w => ?_⟩
  simp only [Set.mem_compl_iff, mem_andTupleLang, encBits_apply]
  constructor
  · intro hw
    set n := rootD 2 w.length
    by_cases hsq : w.length = n * n
    · have hex : ∃ i < n, (w.drop (i * n)).take n ∈ H'ᶜ := by
        by_contra hall
        push Not at hall
        exact hw ⟨n, hsq, fun i hi => by have := hall i hi; simpa using this⟩
      obtain ⟨i, hi, hmem⟩ := hex
      obtain ⟨cert, hcert_len, hcert_V⟩ := (hV_ver ((w.drop (i * n)).take n)).1 hmem
      have hblk_len : ((w.drop (i * n)).take n).length = n := by
        simp only [List.length_take, List.length_drop, hsq]
        have hmul : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, one_mul] at hmul
        omega
      simp only [encBits_apply, hblk_len] at hcert_len
      have hnw : n ≤ w.length := by
        have := (rootD_spec (by omega : 1 ≤ 2) w.length).1
        nlinarith
      have hp_mono : p.eval n ≤ p.eval w.length := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnw k)
      let pad := List.replicate
        (Q.eval w.length - (2 * (encPair encUnary encBits (i, cert)).length + 1)) false
      refine ⟨encPair (encPair encUnary encBits) encBits ((i, cert), pad), ?_, ?_⟩
      · simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, pad, Q,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      · dsimp only [V']
        rw [ite_eq_right (not_not.2 hsq), D.decode_enc]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hi, hcert_len⟩, hcert_V⟩
    · refine ⟨List.replicate (Q.eval w.length) false, by simp, ?_⟩
      dsimp only [V']
      rw [ite_eq_left hsq]
  · rintro ⟨u, _, hVu⟩ ⟨m, hm, hall⟩
    have hm_eq : rootD 2 w.length = m := by
      rw [hm, show m * m = m ^ 2 by ring, rootD_pow (by omega)]
    dsimp only [V'] at hVu
    rw [hm_eq, ite_eq_right (not_not.2 hm)] at hVu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hVu
    obtain ⟨⟨hi, hcle⟩, hVc⟩ := hVu
    have hblk_len : ((w.drop ((D.decode u).1.1 * m)).take m).length = m := by
      simp only [List.length_take, List.length_drop, hm]
      have hmul : ((D.decode u).1.1 + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have hmem : (w.drop ((D.decode u).1.1 * m)).take m ∈ H'ᶜ :=
      (hV_ver _).2 ⟨(D.decode u).1.2, by rw [encBits_apply, hblk_len]; exact hcle, hVc⟩
    exact hmem (hall _ hi)

/-- Marked disjoint union `S = 0 H' ∪ 1 UNSATBits` (`li.tex:192`). -/
@[expose] def hyp2Join (H' : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x : List Bool, (w = false :: x ∧ x ∈ H') ∨ (w = true :: x ∧ x ∈ UNSATBits)}

/-- Membership in `hyp2Join H'` for `false`-prefixed strings. -/
theorem mem_hyp2Join_false {H' : Set (List Bool)} {x : List Bool} :
    (false :: x) ∈ hyp2Join H' ↔ x ∈ H' := by
  simp [hyp2Join]

/-- `hyp2Join H'` belongs to `coNP` whenever `H' ∈ coNP`. -/
theorem hyp2Join_mem_coNP {H' : Set (List Bool)} (hH' : H' ∈ coNP encBits) :
    hyp2Join H' ∈ coNP encBits := by
  have htail : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits :=
    bitsDropWithInput id' (const 1) |>.of_enc_eq fun w => by
      cases w <;> simp
  have h0 : (fun w : List Bool => w.tail) ⁻¹' H' ∈ coNP encBits :=
    PolyTimeReducible.mem_NP ⟨fun w => w.tail, htail, fun _ => Iff.rfl⟩ hH'
  have h1 : (fun w : List Bool => w.tail) ⁻¹' UNSATBits ∈ coNP encBits :=
    PolyTimeReducible.mem_NP ⟨fun w => w.tail, htail, fun _ => Iff.rfl⟩ UNSATBits_coNPComplete.1
  have hneP : {w : List Bool | w ≠ []} ∈ P encBits := by
    refine ⟨fun w => decide (0 < w.length), unary_lt' (const 0) length_bits, fun w => ?_⟩
    simp [List.length_pos_iff]
  have hheadP : {w : List Bool | w.headD false = false} ∈ P encBits := by
    refine ⟨fun w => decide (w.getD 0 false = false),
      decide_eq' (bitsGetDWithInput id' (const 0) false) (const false), fun w => ?_⟩
    cases w <;> simp
  have hP_coNP : ∀ {G : Set (List Bool)}, G ∈ P encBits → G ∈ coNP encBits := fun hG =>
    P_subset_NP (compl_mem_P hG)
  have hset : hyp2Join H' =
      {w : List Bool | w ≠ []} ∩
        ({w : List Bool | w.headD false = false}.ite
          ((fun w : List Bool => w.tail) ⁻¹' H')
          ((fun w : List Bool => w.tail) ⁻¹' UNSATBits)) := by
    ext w
    cases w with
    | nil => simp [hyp2Join]
    | cons b xs =>
      cases b <;> simp [hyp2Join, Set.ite]
  rw [hset]
  exact inter_mem_coNP (hP_coNP hneP) (ite_mem_coNP hheadP h0 h1)

/-- If `H' ∉ io-NP/poly`, then `hyp2Join H' ∉ io-NP/poly`. -/
theorem hyp2Join_not_io_NPPoly {H' : Set (List Bool)}
    (hnot : H' ∉ InfinitelyOften (NPPoly encBits)) :
    hyp2Join H' ∉ InfinitelyOften (NPPoly encBits) := by
  rintro ⟨B, hB_NP, hio⟩
  let B' : Set (List Bool) := {x | false :: x ∈ B}
  have hB'_NP : B' ∈ NPPoly encBits := by
    have hcons : ComputableInPolyTime (fun x : List Bool => false :: x) encBits encBits :=
      bitsAppend (const [false]) id'
    exact PolyTimeReducible.mem_NPPoly ⟨fun x => false :: x, hcons, fun _ => Iff.rfl⟩ hB_NP
  apply hnot
  refine ⟨B', hB'_NP, ?_⟩
  rw [Filter.frequently_atTop] at hio ⊢
  intro N
  obtain ⟨m, hm, hEq⟩ := hio (N + 1)
  refine ⟨m - 1, by omega, fun x hx => ?_⟩
  have hmx : (false :: x).length = m := by simp; omega
  have h1 := hEq (false :: x) hmx
  have h2 : false :: x ∈ hyp2Join H' ↔ x ∈ H' := by simp [hyp2Join]
  exact h2.symm.trans h1

/-- Every `B ∈ coNP` reduces to `hyp2Join H'` via a polynomial-time length-increasing reduction. -/
theorem hyp2Join_polyTimeLI_coNPHard (H' : Set (List Bool)) {B : Set (List Bool)}
    (hB : B ∈ coNP encBits) :
    ∃ r : List Bool → List Bool, ComputableInPolyTime r encBits encBits ∧ LengthIncreasing r ∧
      ∀ x, x ∈ B ↔ r x ∈ hyp2Join H' := by
  have hred := UNSATBits_paddable.polyTimeInvertibleLengthIncreasingOneOneReducible Decoder.bits
    (UNSATBits_coNPComplete.2 encBits B hB)
  obtain ⟨r, ⟨_, hr_poly, _, _, hr_li⟩, hr_red⟩ :=
    polyTimeInvertibleLengthIncreasingOneOneReducible_iff_manyOneReducibleBy.1 hred
  refine ⟨fun x => true :: r x, (bitsAppend (const [true]) id').comp hr_poly,
    fun x => by have := hr_li x; simp at this ⊢; omega,
    fun x => (hr_red x).trans (by simp [hyp2Join])⟩

/-- The intermediate majority language `L` of Section 3.2 (`li.tex:200`). -/
@[expose] def hyp2MajLang (H' : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x y z : List Bool, w = encList encBits [x, y, z] ∧
    x.length = y.length * y.length ∧ z.length = y.length * y.length ∧
    ((x ∈ andTupleLang H' ∧ y ∈ hyp2Join H') ∨
     (x ∈ andTupleLang H' ∧ z ∈ andTupleLang H') ∨
     (y ∈ hyp2Join H' ∧ z ∈ andTupleLang H'))}

/-- `hyp2MajLang H'` belongs to `coNP` whenever `H' ∈ coNP`. -/
theorem hyp2MajLang_mem_coNP {H' : Set (List Bool)} (hH' : H' ∈ coNP encBits) :
    hyp2MajLang H' ∈ coNP encBits := by
  let D := Decoder.list Decoder.bits
  let proj (i : ℕ) (w : List Bool) : List Bool := (D.decode w).getD i []
  have hproj (i : ℕ) : ComputableInPolyTime (proj i) encBits encBits :=
    listGetDWithInput D.computableInPolyTime (const i) []
  have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
      (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
  let valid (w : List Bool) : Bool :=
    decide ((D.decode w).length = 3) &&
    decide (encList encBits (D.decode w) = w) &&
    decide ((proj 0 w).length = (proj 1 w).length * (proj 1 w).length) &&
    decide ((proj 2 w).length = (proj 1 w).length * (proj 1 w).length)
  have hvalid : ComputableInPolyTime valid encBits encBool := by
    have h1 : ComputableInPolyTime (fun w : List Bool => decide ((D.decode w).length = 3))
        encBits encBool := decide_eq' ((length_list encBits).comp D.computableInPolyTime) (const 3)
    have h2 : ComputableInPolyTime
        (fun w : List Bool => decide (encList encBits (D.decode w) = w)) encBits encBool :=
      decide_eq' (henc.comp D.computableInPolyTime) id'
    have hy2 : ComputableInPolyTime (fun w : List Bool => (proj 1 w).length * (proj 1 w).length)
        encBits encUnary :=
      unary_mul.comp ((length_bits.comp (hproj 1)).prod (length_bits.comp (hproj 1)))
    have h3 : ComputableInPolyTime
        (fun w : List Bool => decide ((proj 0 w).length = (proj 1 w).length * (proj 1 w).length))
        encBits encBool := decide_eq' (length_bits.comp (hproj 0)) hy2
    have h4 : ComputableInPolyTime
        (fun w : List Bool => decide ((proj 2 w).length = (proj 1 w).length * (proj 1 w).length))
        encBits encBool := decide_eq' (length_bits.comp (hproj 2)) hy2
    unfold valid; fun_prop
  have hH := andTupleLang_mem_coNP hH'
  have hS := hyp2Join_mem_coNP hH'
  have h0 : proj 0 ⁻¹' andTupleLang H' ∈ coNP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 0, hproj 0, fun _ => Iff.rfl⟩ hH
  have h1 : proj 1 ⁻¹' hyp2Join H' ∈ coNP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 1, hproj 1, fun _ => Iff.rfl⟩ hS
  have h2 : proj 2 ⁻¹' andTupleLang H' ∈ coNP encBits :=
    PolyTimeReducible.mem_NP ⟨proj 2, hproj 2, fun _ => Iff.rfl⟩ hH
  have hmaj :
      ((proj 0 ⁻¹' andTupleLang H' ∩ proj 1 ⁻¹' hyp2Join H') ∪
        (proj 0 ⁻¹' andTupleLang H' ∩ proj 2 ⁻¹' andTupleLang H')) ∪
        (proj 1 ⁻¹' hyp2Join H' ∩ proj 2 ⁻¹' andTupleLang H') ∈ coNP encBits :=
    union_mem_coNP (union_mem_coNP (inter_mem_coNP h0 h1) (inter_mem_coNP h0 h2))
      (inter_mem_coNP h1 h2)
  have hval_coNP : {w | valid w = true} ∈ coNP encBits :=
    P_subset_NP (compl_mem_P ⟨valid, hvalid, fun _ => Iff.rfl⟩)
  have hset : hyp2MajLang H' = {w | valid w = true} ∩
      (((proj 0 ⁻¹' andTupleLang H' ∩ proj 1 ⁻¹' hyp2Join H') ∪
        (proj 0 ⁻¹' andTupleLang H' ∩ proj 2 ⁻¹' andTupleLang H')) ∪
        (proj 1 ⁻¹' hyp2Join H' ∩ proj 2 ⁻¹' andTupleLang H')) := by
    ext w
    simp only [hyp2MajLang, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
      valid, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, y, z, rfl, hxy, hzy, hdisj⟩
      have hdec : D.decode (encList encBits [x, y, z]) = [x, y, z] := D.decode_enc _
      have hp0 : proj 0 (encList encBits [x, y, z]) = x := by dsimp only [proj]; rw [hdec]; rfl
      have hp1 : proj 1 (encList encBits [x, y, z]) = y := by dsimp only [proj]; rw [hdec]; rfl
      have hp2 : proj 2 (encList encBits [x, y, z]) = z := by dsimp only [proj]; rw [hdec]; rfl
      refine ⟨⟨⟨⟨by rw [hdec]; rfl, by rw [hdec]⟩, by rw [hp0, hp1]; exact hxy⟩,
        by rw [hp1, hp2]; exact hzy⟩, ?_⟩
      rw [hp0, hp1, hp2]
      rcases hdisj with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ⟨⟨⟨⟨hlen3, hencEq⟩, hxy⟩, hzy⟩, hdisj⟩
      rcases hlist : D.decode w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
        simp [hlist] at hlen3
      have hw : w = encList encBits [x, y, z] := by rw [← hencEq, hlist]
      have hp0 : proj 0 w = x := by simp [proj, hlist]
      have hp1 : proj 1 w = y := by simp [proj, hlist]
      have hp2 : proj 2 w = z := by simp [proj, hlist]
      refine ⟨x, y, z, hw, by rwa [hp0, hp1] at hxy, by rwa [hp1, hp2] at hzy, ?_⟩
      rw [hp0, hp1, hp2] at hdisj
      rcases hdisj with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [hset]
  exact inter_mem_coNP hval_coNP hmaj

/-! ### Lemma 1 (`li.tex:208-212`), Lemma 2 (`li.tex:260-263`), Observation (`li.tex:268-271`) -/

/-- **Section 3.2, Lemma 1** (`li.tex:208-212`):
If `H' ∉ io-NP/poly` and `f` is a polynomial-time many-one reduction from `hyp2MajLang H'` to `A`,
then for all sufficiently large `n`, there exist `x, z ∈ {0,1}^{n^2}` with `H(x) ≠ H(z)` such
that `|f([x, y, z])| > n` for every `y ∈ hyp2Join H'` of length `n`. -/
theorem lemma_hyp2_honest_pair {H' A : Set (List Bool)}
    (hnot : H' ∉ InfinitelyOften (NPPoly encBits))
    {f : List Bool → List Bool} (hf_poly : ComputableInPolyTime f encBits encBits)
    (hf_red : ∀ w, w ∈ hyp2MajLang H' ↔ f w ∈ A) :
    ∀ᶠ n : ℕ in atTop,
      ∃ x z : List Bool, x.length = n * n ∧ z.length = n * n ∧
        (x ∈ andTupleLang H' ↔ z ∉ andTupleLang H') ∧
        ∀ y : List Bool, y.length = n → y ∈ hyp2Join H' →
          n < (f (encList encBits [x, y, z])).length := by
  classical
  by_contra hnotEv
  have hio_bad : ∃ᶠ n : ℕ in atTop,
      ∀ x z : List Bool, x.length = n * n → z.length = n * n →
        (x ∈ andTupleLang H' ↔ z ∉ andTupleLang H') →
        ∃ y : List Bool, y.length = n ∧ y ∈ hyp2Join H' ∧
          (f (encList encBits [x, y, z])).length ≤ n := by
    rw [Filter.not_eventually] at hnotEv
    exact hnotEv.mono fun n hn => by push Not at hn; exact hn
  -- Eventually there exists `z_n ∈ {0,1}^{n^2} \ H` (else `H'` agrees with `univ ∈ NP/poly` i.o.)
  have hev_nonmem : ∀ᶠ n : ℕ in atTop, ∃ z : List Bool, z.length = n * n ∧ z ∉ andTupleLang H' := by
    by_contra hno
    rw [Filter.not_eventually] at hno
    apply hnot
    refine ⟨Set.univ, NP_subset_NPPoly univ_mem_NP, ?_⟩
    exact (hno.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hall, hn1⟩ x hxlen => by
      push Not at hall
      have hrep_len : (List.replicate n x).flatten.length = n * n := by
        simp [List.length_flatten, hxlen]
      have hmem := hall (List.replicate n x).flatten hrep_len
      obtain ⟨m, hm, hblks⟩ := hmem
      have hm_eq : m = n := by nlinarith
      subst m
      have h0 := hblks 0 hn1
      have htake0 : ((List.replicate n x).flatten.drop (0 * n)).take n = x := by
        rcases n with _ | n'
        · omega
        · simp [List.replicate_succ, List.take_left' hxlen]
      rw [htake0] at h0
      simp [h0]
  -- Pick `zChoice n` of length `n * n` with `zChoice n ∉ H` for all `n ≥ n_z`
  obtain ⟨n_z, hnz⟩ := eventually_atTop.1 hev_nonmem
  let zChoice (n : ℕ) : List Bool :=
    if h : n_z ≤ n then (hnz n h).choose else List.replicate (n * n) false
  have hzChoice_len (n : ℕ) : (zChoice n).length = n * n := by
    dsimp only [zChoice]
    by_cases h : n_z ≤ n
    · rw [dite_eq_left h]; exact (hnz n h).choose_spec.1
    · rw [dite_eq_right h]; simp
  -- Single-bit polynomial-time function for the framed compressed output:
  -- input `p = (encPair encBits encUnary (z, i), x ++ y)`
  let Dz := Decoder.pair Decoder.bits Decoder.unary
  let compOut (z xy : List Bool) : List Bool :=
    let n := rootD 2 z.length
    let x := xy.take (n * n)
    let y := xy.drop (n * n)
    let out := f (encList encBits [x, y, z])
    if out.length ≤ n then frame out else frame (List.replicate (n + 1) false)
  let bitFn (p : List Bool × List Bool) : Bool :=
    let zi := Dz.decode p.1
    (compOut zi.1 p.2).getD zi.2 false
  have hbitFn : ComputableInPolyTime bitFn (encPair encBits encBits) encBool := by
    let encP := encPair encBits encBits
    have hzi := Dz.computableInPolyTime.comp (fst encBits encBits)
    have hz : ComputableInPolyTime (fun p : List Bool × List Bool => (Dz.decode p.1).1)
        encP encBits := (fst encBits encUnary).comp hzi
    have hi : ComputableInPolyTime (fun p : List Bool × List Bool => (Dz.decode p.1).2)
        encP encUnary := (snd encBits encUnary).comp hzi
    have hxy : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
      snd encBits encBits
    have hn : ComputableInPolyTime
        (fun p : List Bool × List Bool => rootD 2 (Dz.decode p.1).1.length)
        encP encUnary := (computableInPolyTime_rootD 2).comp (length_bits.comp hz)
    have hnn : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          rootD 2 (Dz.decode p.1).1.length * rootD 2 (Dz.decode p.1).1.length)
        encP encUnary := unary_mul.comp (hn.prod hn)
    have hx := bitsTakeWithInput hxy hnn
    have hy := bitsDropWithInput hxy hnn
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    have hout : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          f (encList encBits [p.2.take (rootD 2 (Dz.decode p.1).1.length *
              rootD 2 (Dz.decode p.1).1.length),
            p.2.drop (rootD 2 (Dz.decode p.1).1.length *
              rootD 2 (Dz.decode p.1).1.length),
            (Dz.decode p.1).1]))
        encP encBits :=
      hf_poly.comp (henc.comp (cons' hx (cons' hy (cons' hz (const [])))))
    have hfrOut := frame.comp hout
    have hrepF : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          List.replicate (rootD 2 (Dz.decode p.1).1.length + 1) false)
        encP encBits :=
      (bitsReplicate false).comp (unary_add.comp (hn.prod (const 1)))
    have hfrBad := frame.comp hrepF
    have hcomp : ComputableInPolyTime
        (fun p : List Bool × List Bool => compOut (Dz.decode p.1).1 p.2)
        encP encBits :=
      ite_decide (unary_le' (length_bits.comp hout) hn) hfrOut hfrBad
    exact bitsGetDWithInput hcomp hi false
  -- Obtain a `P/poly` language `L_bit` for `bitFn`
  obtain ⟨L_bit, hL_PPoly, hL_iff⟩ := PPoly.exists_of_polyTime hbitFn
  obtain ⟨cL, dL, hL_poly⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL_PPoly)
  -- For each `n`, synthesize a polynomial-size circuit
  -- `C n : Circuit signature (n * n + Polynomial.X.eval n) (2 * n + 3)`
  let outLen (n : ℕ) : ℕ := 2 * n + 3
  have houtLen_poly : PolynomiallyBounded outLen := by dsimp [outLen]; fun_prop
  have hexC (n : ℕ) :
      ∃ C : Circuit signature (n * n + Polynomial.X.eval n) (outLen n),
        C.size ≤ (2 * n + 3) * (cL * (5 * n * n + 7 * n + 10) ^ dL + 2) ∧
        ∀ (x : BitString (n * n)) (y : BitString (Polynomial.X.eval n)) (j : Fin (outLen n)),
          C.eval interpretation (Fin.append x y) j =
            (compOut (zChoice n) (List.ofFn (Fin.append x y))).getD j.val false := by
    let target (j : Fin (outLen n)) : BooleanFunction (n * n + Polynomial.X.eval n) :=
      fun v => (compOut (zChoice n) (List.ofFn v)).getD j.val false
    have hbit_comp (j : Fin (outLen n)) :
        complexity interpretation (single (target j)) ≤
          cL * (5 * n * n + 7 * n + 10) ^ dL + 2 := by
      let pref : List Bool := frame (encPair encBits encUnary (zChoice n, j.val))
      let prefVec : BitString pref.length := BitString.ofList pref.length pref
      have hpref_len : pref.length = 2 * (2 * (n * n) + 1 + j.val) + 1 := by
        simp [pref, length_frame, encBits_apply, encUnary_apply, hzChoice_len]
      have htot_le :
          pref.length + (n * n + Polynomial.X.eval n) + 1 ≤ 5 * n * n + 7 * n + 10 := by
        have := j.isLt; dsimp [outLen] at this; rw [Polynomial.eval_X]; nlinarith
      have hsub := complexity_substitute_le (prependInputs prefVec)
        (L_bit.slice (pref.length + (n * n + Polynomial.X.eval n)))
      have heq : (fun v : BitString (n * n + Polynomial.X.eval n) =>
          L_bit.slice (pref.length + (n * n + Polynomial.X.eval n))
            (substitute (prependInputs prefVec) v)) =
          target j := by
        funext v
        rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq]
        have hlist : List.ofFn (substitute (prependInputs prefVec) v) =
            encPair encBits encBits (encPair encBits encUnary (zChoice n, j.val), List.ofFn v) := by
          rw [substitute_prependInputs, List.ofFn_fin_append]
          have hof : List.ofFn prefVec = pref := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            rw [List.getElem_ofFn]
            dsimp only [prefVec, BitString.ofList]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
          rw [hof, encPair_apply, encBits_apply, encBits_apply]
        rw [hlist, ← hL_iff]
        dsimp only [bitFn, target]
        rw [Dz.decode_enc]
      rw [heq] at hsub
      have hslice := hL_poly (pref.length + (n * n + Polynomial.X.eval n))
      have hpow := Nat.pow_le_pow_left htot_le dL
      have := Nat.mul_le_mul_left cL hpow
      omega
    have hsyn : Synthesis interpretation (inputs (n * n + Polynomial.X.eval n)) (Set.range target)
        ((2 * n + 3) * (cL * (5 * n * n + 7 * n + 10) ^ dL + 2)) := by
      have hall := Synthesis.iUnion (I := interpretation)
        (s := inputs (n * n + Polynomial.X.eval n))
        (fun j : Fin (outLen n) => {target j})
        (fun _ => cL * (5 * n * n + 7 * n + 10) ^ dL + 2)
        fun j => by
          obtain ⟨c, hc, hsize⟩ := complexity_le_iff.1 (hbit_comp j)
          refine (Synthesis.circuit (s := inputs (n * n + Polynomial.X.eval n))
              c (fun i x => x i) fun i => ⟨i, rfl⟩).mono Set.Subset.rfl
            (Set.singleton_subset_iff.2 ⟨0, funext fun x => by
              exact congrFun (hc x) 0⟩) hsize
      refine hall.mono Set.Subset.rfl
        (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨j, rfl⟩) ?_
      simp [outLen]
    obtain ⟨C, hCcomp, hCsize⟩ := hsyn.exists_circuit_outputs
    exact ⟨C, hCsize, fun x y j => congrFun (hCcomp (Fin.append x y)) j⟩
  let C (n : ℕ) : Circuit signature (n * n + Polynomial.X.eval n) (outLen n) :=
    (hexC n).choose
  have hCsize : PolynomiallyBounded (fun n => (C n).size) :=
    PolynomiallyBounded.mono_of_le
      (g := fun n => (2 * n + 3) * (cL * (5 * n * n + 7 * n + 10) ^ dL + 2))
      (by fun_prop) fun n => (hexC n).choose_spec.1
  -- Apply Theorem `\label{fs-bh}` (`theorem_fs_bh`) to derive `H' ∈ io-NP/poly`, contradiction!
  apply hnot
  refine theorem_fs_bh H' A Polynomial.X outLen houtLen_poly C hCsize ?_
  refine (hio_bad.and_eventually (eventually_ge_atTop (max n_z 1))).mono fun n ⟨hbad, hnge⟩ x => ?_
  have hnz_le : n_z ≤ n := le_trans (le_max_left _ _) hnge
  have hz_notH : zChoice n ∉ andTupleLang H' := by
    dsimp only [zChoice]; rw [dite_eq_left hnz_le]; exact (hnz n hnz_le).choose_spec.2
  have hroot_z : rootD 2 (zChoice n).length = n := by
    rw [hzChoice_len, show n * n = n ^ 2 by ring, rootD_pow (by omega)]
  have hunframe (y : BitString (Polynomial.X.eval n)) :
      Turing.MultiTapeTM.unframe (List.ofFn ((C n).eval interpretation (Fin.append x y))) =
        if (f (encList encBits [List.ofFn x, List.ofFn y, zChoice n])).length ≤ n then
          f (encList encBits [List.ofFn x, List.ofFn y, zChoice n])
        else List.replicate (n + 1) false := by
    have hxy_app : List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y :=
      List.ofFn_fin_append x y
    have htake : (List.ofFn x ++ List.ofFn y).take (n * n) = List.ofFn x :=
      List.take_left' List.length_ofFn
    have hdrop : (List.ofFn x ++ List.ofFn y).drop (n * n) = List.ofFn y :=
      List.drop_left' List.length_ofFn
    have hcomp_eq : compOut (zChoice n) (List.ofFn (Fin.append x y)) =
        if (f (encList encBits [List.ofFn x, List.ofFn y, zChoice n])).length ≤ n then
          frame (f (encList encBits [List.ofFn x, List.ofFn y, zChoice n]))
        else frame (List.replicate (n + 1) false) := by
      simp only [compOut, hroot_z, hxy_app, htake, hdrop]
    have hlen_le : (compOut (zChoice n) (List.ofFn (Fin.append x y))).length ≤ outLen n := by
      rw [hcomp_eq]
      split_ifs with h
      · simp only [length_frame, outLen]; omega
      · simp only [length_frame, List.length_replicate, outLen]; omega
    have hpad_eq : List.ofFn ((C n).eval interpretation (Fin.append x y)) =
        compOut (zChoice n) (List.ofFn (Fin.append x y)) ++
          List.replicate (outLen n - (compOut (zChoice n) (List.ofFn (Fin.append x y))).length)
            false := by
      refine List.ext_getElem
        (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega)
        fun j hj1 hj2 => ?_
      rw [List.length_ofFn] at hj1
      rw [List.getElem_ofFn, (hexC n).choose_spec.2 x y ⟨j, hj1⟩]
      dsimp only
      by_cases hj : j < (compOut (zChoice n) (List.ofFn (Fin.append x y))).length
      · rw [List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]
      · rw [List.getD_eq_default _ _ (by omega), List.getElem_append_right (by omega),
          List.getElem_replicate]
    rw [hpad_eq, hcomp_eq]
    split_ifs <;> rw [unframe_frame_append]
  constructor
  · intro hxH
    have hdiff : List.ofFn x ∈ andTupleLang H' ↔ zChoice n ∉ andTupleLang H' :=
      ⟨fun _ => hz_notH, fun _ => hxH⟩
    obtain ⟨yL, hyL_len, hyL_S, hfy_le⟩ :=
      hbad (List.ofFn x) (zChoice n) List.length_ofFn (hzChoice_len n) hdiff
    let y : BitString (Polynomial.X.eval n) := BitString.ofList (Polynomial.X.eval n) yL
    have hy_ofFn : List.ofFn y = yL := by
      refine List.ext_getElem (by simp [hyL_len, Polynomial.eval_X]) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn]
      dsimp only [y, BitString.ofList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    refine ⟨y, ?_⟩
    rw [hunframe y, hy_ofFn, ite_eq_left hfy_le]
    refine ⟨hfy_le, (hf_red _).1 ?_⟩
    exact ⟨List.ofFn x, yL, zChoice n, rfl, by rw [List.length_ofFn, hyL_len],
      by rw [hzChoice_len, hyL_len], Or.inl ⟨hxH, hyL_S⟩⟩
  · rintro ⟨y, hw_len, hw_A⟩
    rw [hunframe y] at hw_len hw_A
    by_cases hle : (f (encList encBits [List.ofFn x, List.ofFn y, zChoice n])).length ≤ n
    · rw [ite_eq_left hle] at hw_A
      obtain ⟨x', y', z', heq, _, _, hdisj⟩ := (hf_red _).2 hw_A
      have hdec := congrArg (Decoder.list Decoder.bits).decode heq
      simp only [Decoder.decode_enc, List.cons.injEq] at hdec
      obtain ⟨rfl, rfl, rfl, _⟩ := hdec
      rcases hdisj with ⟨hxH, _⟩ | ⟨hxH, _⟩ | ⟨_, hzH⟩
      · exact hxH
      · exact hxH
      · exact (hz_notH hzH).elim
    · rw [ite_eq_right hle] at hw_len
      simp at hw_len

/-- **Section 3.2, Lemma 2** (`li.tex:260-263`):
Under the hypotheses of Lemma 1, there is a `P/poly` many-one reduction `h` from `hyp2Join H'` to
`A` that is length-increasing on every member `y ∈ hyp2Join H'`, given by
`h(y) = f([x_|y|, y, z_|y|])` on all sufficiently large lengths. -/
theorem lemma_hyp2_honest_on_S {H' A : Set (List Bool)}
    (hH'_not : H' ∉ InfinitelyOften (NPPoly encBits))
    (hA_notP : A ∉ P encBits)
    {f : List Bool → List Bool} (hf_poly : ComputableInPolyTime f encBits encBits)
    (hf_red : ∀ w, w ∈ hyp2MajLang H' ↔ f w ∈ A) :
    ∃ h : List Bool → List Bool, PPolyComputableFn h ∧
      (∀ y, y ∈ hyp2Join H' ↔ h y ∈ A) ∧
      (∀ y ∈ hyp2Join H', y.length < (h y).length) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (lemma_hyp2_honest_pair hH'_not hf_poly hf_red)
  obtain ⟨⟨a₁, ha₁A, ha₁len⟩, ⟨a₀, ha₀A, ha₀len⟩⟩ :=
    exists_long_mem_and_not_mem_of_not_P hA_notP n₀
  let Dadv := Decoder.pair (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits))
    (Decoder.list Decoder.bits)
  let encAdv := encPair (encPair encBool (encPair encBits encBits)) (encList encBits)
  let smallMem (m : ℕ) : List (List Bool) :=
    (BitString.enumList m).filter fun w => decide (w ∈ hyp2Join H')
  let xChoice (n : ℕ) : List Bool := if h : n₀ ≤ n then (hn₀ n h).choose else []
  let zChoice (n : ℕ) : List Bool := if h : n₀ ≤ n then (hn₀ n h).choose_spec.choose else []
  let adv (m : ℕ) : List Bool :=
    if n₀ ≤ m then encAdv ((true, (xChoice m, zChoice m)), [])
    else encAdv ((false, (a₁, a₀)), smallMem m)
  let g (p : List Bool × List Bool) : List Bool :=
    let d := Dadv.decode p.1
    if d.1.1 then f (encList encBits [d.1.2.1, p.2, d.1.2.2])
    else if 0 < (d.2.filter fun w => decide (w = p.2)).length then d.1.2.1 else d.1.2.2
  have hg : ComputableInPolyTime g (encPair encBits encBits) encBits := by
    let encP := encPair encBits encBits
    let encD := encPair (encPair encBool (encPair encBits encBits)) (encList encBits)
    have hd : ComputableInPolyTime (fun p : List Bool × List Bool => Dadv.decode p.1)
        encP encD := Dadv.computableInPolyTime.comp (fst encBits encBits)
    have hflag := (fst encBool _).comp ((fst _ (encList encBits)).comp hd)
    have hd1 := (fst encBits encBits).comp ((snd encBool _).comp ((fst _ _).comp hd))
    have hd2 := (snd encBits encBits).comp ((snd encBool _).comp ((fst _ _).comp hd))
    have hlist := (snd _ (encList encBits)).comp hd
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    have hbrT :=
      hf_poly.comp (henc.comp (cons' hd1 (cons' (snd encBits encBits) (cons' hd2 (const [])))))
    have hfilt := filterWithInput (test := fun p w => decide (w = p.2)) hlist
      (decide_eq' (snd encP encBits) ((snd encBits encBits).comp (fst encP encBits)))
    have hmem := unary_lt' (const 0) ((length_list encBits).comp hfilt)
    have hbr := ComputableInPolyTime.ite hflag hbrT (ite_decide hmem hd1 hd2)
    exact hbr.of_enc_eq fun _ => rfl
  have hadv : PolynomiallyBounded (fun n => (adv n).length) := by
    let Bsmall : ℕ :=
      ((List.range n₀).map fun m => (encAdv ((false, (a₁, a₀)), smallMem m)).length).foldl max 0
    have hBsmall : ∀ m < n₀, (encAdv ((false, (a₁, a₀)), smallMem m)).length ≤ Bsmall := by
      intro m hm
      have hmem : (encAdv ((false, (a₁, a₀)), smallMem m)).length ∈
          (List.range n₀).map fun m => (encAdv ((false, (a₁, a₀)), smallMem m)).length :=
        List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
      have hle : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := by
        intro l; induction l with
        | nil => intro _ _ h; cases h
        | cons y ys ih =>
          intro acc x hx; rw [List.foldl_cons]
          rcases List.mem_cons.1 hx with rfl | hx'
          · have hacc : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a := by
              intro l; induction l with
              | nil => intro a; exact le_rfl
              | cons u us ihu =>
                intro a; rw [List.foldl_cons]; exact (le_max_left a u).trans (ihu _)
            exact (le_max_right acc x).trans (hacc ys _)
          · exact ih _ _ hx'
      exact hle _ 0 _ hmem
    refine PolynomiallyBounded.mono_of_le (g := fun n => 16 * n * n + Bsmall + 32) (by fun_prop)
      fun n => ?_
    dsimp only [adv]
    by_cases hge : n₀ ≤ n
    · rw [ite_eq_left hge]
      have hxlen : (xChoice n).length = n * n := by
        dsimp only [xChoice]; rw [dite_eq_left hge]; exact (hn₀ n hge).choose_spec.choose_spec.1
      have hzlen : (zChoice n).length = n * n := by
        dsimp only [zChoice]; rw [dite_eq_left hge]; exact (hn₀ n hge).choose_spec.choose_spec.2.1
      simp only [encAdv, length_encPair, encBool_apply, encBits_apply, length_encList,
        List.length_cons, List.length_nil, List.map_nil, List.sum_nil, hxlen, hzlen]
      nlinarith
    · rw [ite_eq_right hge]
      exact (hBsmall n (by omega)).trans (by omega)
  refine ⟨fun y => g (adv y.length, y), ⟨adv, hadv, g, hg, fun _ => rfl⟩,
    fun y => ?_, fun y hyS => ?_⟩
  · dsimp only
    by_cases hge : n₀ ≤ y.length
    · have hspec := (hn₀ y.length hge).choose_spec.choose_spec
      have hval :
          g (adv y.length, y) = f (encList encBits [xChoice y.length, y, zChoice y.length]) := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_left hge, Dadv.decode_enc]; rfl
      rw [hval, ← hf_red]
      have hxlen : (xChoice y.length).length = y.length * y.length := by
        dsimp only [xChoice]; rw [dite_eq_left hge]; exact hspec.1
      have hzlen : (zChoice y.length).length = y.length * y.length := by
        dsimp only [zChoice]; rw [dite_eq_left hge]; exact hspec.2.1
      have hdiff : xChoice y.length ∈ andTupleLang H' ↔ zChoice y.length ∉ andTupleLang H' := by
        dsimp only [xChoice, zChoice]; rw [dite_eq_left hge, dite_eq_left hge]; exact hspec.2.2.1
      constructor
      · intro hyS
        refine ⟨xChoice y.length, y, zChoice y.length, rfl, hxlen, hzlen, ?_⟩
        by_cases hxH : xChoice y.length ∈ andTupleLang H'
        · exact Or.inl ⟨hxH, hyS⟩
        · exact Or.inr (Or.inr ⟨hyS, by tauto⟩)
      · rintro ⟨x', y', z', heq, _, _, hdisj⟩
        have hdec := congrArg (Decoder.list Decoder.bits).decode heq
        simp only [Decoder.decode_enc, List.cons.injEq] at hdec
        obtain ⟨rfl, rfl, rfl, _⟩ := hdec
        rcases hdisj with ⟨_, hyS⟩ | ⟨hxH, hzH⟩ | ⟨hyS, _⟩
        · exact hyS
        · exact absurd hzH (hdiff.1 hxH)
        · exact hyS
    · have hval : g (adv y.length, y) =
          if 0 < ((smallMem y.length).filter fun w => decide (w = y)).length then a₁ else a₀ := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_right hge, Dadv.decode_enc]; rfl
      rw [hval]
      have hiff : 0 < ((smallMem y.length).filter fun w => decide (w = y)).length ↔
          y ∈ hyp2Join H' := by
        simp only [List.length_pos_iff_exists_mem, List.mem_filter, smallMem, decide_eq_true_eq]
        constructor
        · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
        · intro hy; exact ⟨y, ⟨BitString.mem_enumList.2 rfl, hy⟩, rfl⟩
      by_cases hyS : y ∈ hyp2Join H'
      · simp only [hiff.2 hyS, ↓reduceIte]; exact ⟨fun _ => ha₁A, fun _ => hyS⟩
      · simp only [show ¬ 0 < ((smallMem y.length).filter fun w => decide (w = y)).length by
          exact mt hiff.1 hyS, ↓reduceIte]
        exact ⟨fun h => (hyS h).elim, fun h => (ha₀A h).elim⟩
  · dsimp only
    by_cases hge : n₀ ≤ y.length
    · have hspec := (hn₀ y.length hge).choose_spec.choose_spec
      have hval :
          g (adv y.length, y) = f (encList encBits [xChoice y.length, y, zChoice y.length]) := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_left hge, Dadv.decode_enc]; rfl
      rw [hval]
      dsimp only [xChoice, zChoice]
      rw [dite_eq_left hge, dite_eq_left hge]
      exact hspec.2.2.2 y rfl hyS
    · have hval : g (adv y.length, y) =
          if 0 < ((smallMem y.length).filter fun w => decide (w = y)).length then a₁ else a₀ := by
        dsimp only [g, adv, encAdv]; rw [ite_eq_right hge, Dadv.decode_enc]; rfl
      rw [hval]
      split_ifs <;> omega

/-- **Section 3.2, Observation** (`li.tex:268-271`):
Given honest pairs `(x_n, z_n)` of length `n^2` for all `n ≥ n₀`, for all sufficiently large `n`
there exists a nonmember `y_n ∉ hyp2Join H'` of length `n` with `|f([x_n, y_n, z_n])| > n`. -/
theorem observation_hyp2_nonmember {H' : Set (List Bool)}
    (hnot : H' ∉ InfinitelyOften (NPPoly encBits))
    {f : List Bool → List Bool} (hf_poly : ComputableInPolyTime f encBits encBits)
    {xFn zFn : ℕ → List Bool} {n₀ : ℕ}
    (hxlen : ∀ n ≥ n₀, (xFn n).length = n * n)
    (hzlen : ∀ n ≥ n₀, (zFn n).length = n * n)
    (hhonest : ∀ n ≥ n₀, ∀ y : List Bool, y.length = n → y ∈ hyp2Join H' →
      n < (f (encList encBits [xFn n, y, zFn n])).length) :
    ∀ᶠ n : ℕ in atTop,
      ∃ y : List Bool, y.length = n ∧ y ∉ hyp2Join H' ∧
        n < (f (encList encBits [xFn n, y, zFn n])).length := by
  by_contra hnotEv
  have hio_short : ∃ᶠ n : ℕ in atTop,
      ∀ y : List Bool, y.length = n → y ∉ hyp2Join H' →
        (f (encList encBits [xFn n, y, zFn n])).length ≤ n := by
    rw [Filter.not_eventually] at hnotEv
    exact hnotEv.mono fun n hn => by push Not at hn; exact hn
  -- Construct `B ∈ P/poly ⊆ NP/poly` agreeing with `hyp2Join H'` on infinitely many lengths
  let Dpair := Decoder.pair Decoder.bits Decoder.bits
  let adv (n : ℕ) : List Bool :=
    if n₀ ≤ n then encPair encBits encBits (xFn n, zFn n) else []
  have hadv_poly : PolynomiallyBounded (fun n => (adv n).length) := by
    refine PolynomiallyBounded.mono_of_le (g := fun n => 3 * n * n + 4) (by fun_prop) fun n => ?_
    dsimp only [adv]
    by_cases h : n₀ ≤ n
    · rw [ite_eq_left h]
      simp only [length_encPair, encBits_apply, hxlen n h, hzlen n h]; nlinarith
    · rw [ite_eq_right h]; simp
  let dec (p : List Bool × List Bool) : Bool :=
    let xz := Dpair.decode p.1
    decide (p.2.length < (f (encList encBits [xz.1, p.2, xz.2])).length)
  have hdec_poly : ComputableInPolyTime dec (encPair encBits encBits) encBool := by
    have hxz := Dpair.computableInPolyTime.comp (fst encBits encBits)
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    have htrip := cons' ((fst encBits encBits).comp hxz)
      (cons' (snd encBits encBits) (cons' ((snd encBits encBits).comp hxz) (const [])))
    exact unary_lt' (length_bits.comp (snd encBits encBits))
      (length_bits.comp (hf_poly.comp (henc.comp htrip)))
  let Bpair : Set (List Bool × List Bool) := {p | dec p = true}
  have hBpair_NP : Bpair ∈ NP (encPair encBits encBits) :=
    P_subset_NP ⟨dec, hdec_poly, fun _ => Iff.rfl⟩
  let B : Set (List Bool) := {y | (adv y.length, y) ∈ Bpair}
  have hB_NPPoly : B ∈ NPPoly encBits := ⟨adv, hadv_poly, Bpair, hBpair_NP, fun _ => Iff.rfl⟩
  apply hyp2Join_not_io_NPPoly hnot
  refine ⟨B, hB_NPPoly, (hio_short.and_eventually (eventually_ge_atTop n₀)).mono
    fun n ⟨hshort, hge⟩ y hy => ?_⟩
  change y ∈ hyp2Join H' ↔ dec (adv y.length, y) = true
  have hval : dec (adv y.length, y) =
      decide (n < (f (encList encBits [xFn n, y, zFn n])).length) := by
    subst hy; dsimp only [dec, adv]; rw [ite_eq_left hge, Dpair.decode_enc]
  rw [hval, decide_eq_true_eq]
  constructor
  · intro hyS; exact hhonest n hge y hy hyS
  · intro hlt
    by_contra hyNot
    have := hshort y hy hyNot
    omega

/-! ### Main theorems of Section 3.2 (`li.tex:173-177`) -/

/-- **Section 3.2, `coNP` version** (`li.tex:181-183, 304-305`):
Under Hypothesis 2 (`∃ H' ∈ coNP, H' ∉ io-NP/poly`), every `coNP`-complete language is complete
for `coNP` via `P/poly`-computable, length-increasing many-one reductions. -/
theorem theorem_hyp2_coNP (h2 : Hypothesis2) :
    ∀ A : Set (List Bool), coNPComplete encBits A → coNPCompleteViaPPolyLI A := by
  classical
  obtain ⟨H', hH'_coNP, hH'_not⟩ := h2
  intro A hA_coNPC
  refine ⟨hA_coNPC.1, fun B hB_coNP => ?_⟩
  -- `A ∉ P` (otherwise `H' ∈ coNP` reduces to `A`, so `H' ∈ P ⊆ NP/poly ⊆ io-NP/poly`)
  have hA_notP : A ∉ P encBits := by
    intro hAP
    have hH'P : H' ∈ P encBits := (hA_coNPC.2 encBits H' hH'_coNP).mem_P hAP
    exact hH'_not
      ⟨H', NP_subset_NPPoly (P_subset_NP hH'P), Frequently.of_forall fun _ _ _ => Iff.rfl⟩
  -- Reduction `f : hyp2MajLang H' ≤_m^p A`
  obtain ⟨f, hf_poly, hf_red⟩ :=
    hA_coNPC.2 encBits (hyp2MajLang H') (hyp2MajLang_mem_coNP hH'_coNP)
  -- Honest pairs `(x_n, z_n)` for all `n ≥ n₀`
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (lemma_hyp2_honest_pair hH'_not hf_poly hf_red)
  let xFn (n : ℕ) : List Bool := if h : n₀ ≤ n then (hn₀ n h).choose else []
  let zFn (n : ℕ) : List Bool := if h : n₀ ≤ n then (hn₀ n h).choose_spec.choose else []
  have hxlen : ∀ n ≥ n₀, (xFn n).length = n * n := fun n h => by
    dsimp only [xFn]; rw [dite_eq_left h]; exact (hn₀ n h).choose_spec.choose_spec.1
  have hzlen : ∀ n ≥ n₀, (zFn n).length = n * n := fun n h => by
    dsimp only [zFn]; rw [dite_eq_left h]; exact (hn₀ n h).choose_spec.choose_spec.2.1
  have hdiff : ∀ n ≥ n₀, (xFn n ∈ andTupleLang H' ↔ zFn n ∉ andTupleLang H') := fun n h => by
    dsimp only [xFn, zFn]; rw [dite_eq_left h, dite_eq_left h]
    exact (hn₀ n h).choose_spec.choose_spec.2.2.1
  have hhonest : ∀ n ≥ n₀, ∀ y : List Bool, y.length = n → y ∈ hyp2Join H' →
      n < (f (encList encBits [xFn n, y, zFn n])).length := fun n h => by
    dsimp only [xFn, zFn]; rw [dite_eq_left h, dite_eq_left h]
    exact (hn₀ n h).choose_spec.choose_spec.2.2.2
  -- By the Observation, for all `n ≥ n₁` there is `y_n ∉ S` with `|f([x_n, y_n, z_n])| > n`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (observation_hyp2_nonmember hH'_not hf_poly hxlen hzlen hhonest)
  let m₀ : ℕ := max n₀ n₁
  let yFn (n : ℕ) : List Bool :=
    if h : m₀ ≤ n then (hn₁ n (le_trans (le_max_right _ _) h)).choose else []
  -- Advice `(x_n, y_n, z_n)` for `n ≥ m₀`
  let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)
  let advLarge (n : ℕ) : List Bool :=
    if m₀ ≤ n then encPair encBits (encPair encBits encBits) (xFn n, (yFn n, zFn n)) else []
  have hadv_poly : PolynomiallyBounded (fun n => (advLarge n).length) := by
    refine PolynomiallyBounded.mono_of_le (g := fun n => 8 * n * n + 4 * n + 10) (by fun_prop)
      fun n => ?_
    dsimp only [advLarge]
    by_cases h : m₀ ≤ n
    · rw [ite_eq_left h]
      have h0 : n₀ ≤ n := le_trans (le_max_left _ _) h
      have h1 : n₁ ≤ n := le_trans (le_max_right _ _) h
      have hylen : (yFn n).length = n := by
        dsimp only [yFn]; rw [dite_eq_left h]; exact (hn₁ n h1).choose_spec.1
      simp only [length_encPair, encBits_apply, hxlen n h0, hzlen n h0, hylen]; nlinarith
    · rw [ite_eq_right h]; simp
  let gLarge (p : List Bool × List Bool) : List Bool :=
    let xyz := D3.decode p.1
    let w := f (encList encBits [xyz.1, p.2, xyz.2.2])
    if p.2.length < w.length then w else f (encList encBits [xyz.1, xyz.2.1, xyz.2.2])
  have hgLarge : ComputableInPolyTime gLarge (encPair encBits encBits) encBits := by
    let encP := encPair encBits encBits
    have hxyz := D3.computableInPolyTime.comp (fst encBits encBits)
    have hx := (fst encBits _).comp hxyz
    have hyz := (snd encBits _).comp hxyz
    have hy := (fst encBits encBits).comp hyz
    have hz := (snd encBits encBits).comp hyz
    have henc : ComputableInPolyTime (fun l : List (List Bool) => encList encBits l)
        (encList encBits) encBits := id'.of_enc_eq fun _ => rfl
    have hw :=
      hf_poly.comp (henc.comp (cons' hx (cons' (snd encBits encBits) (cons' hz (const [])))))
    have hfb := hf_poly.comp (henc.comp (cons' hx (cons' hy (cons' hz (const [])))))
    have hcond := unary_lt' (length_bits.comp (snd encBits encBits)) (length_bits.comp hw)
    exact (ite_decide hcond hw hfb).of_enc_eq fun _ => rfl
  -- Helper: `y ∈ S ↔ f([x_n, y, z_n]) ∈ A` for `|y| = n ≥ n₀`
  have hmaj_iff (n : ℕ) (hn : n₀ ≤ n) (y : List Bool) (hy : y.length = n) :
      y ∈ hyp2Join H' ↔ f (encList encBits [xFn n, y, zFn n]) ∈ A := by
    rw [← hf_red]
    constructor
    · intro hyS
      refine ⟨xFn n, y, zFn n, rfl, by rw [hy, hxlen n hn], by rw [hy, hzlen n hn], ?_⟩
      by_cases hxH : xFn n ∈ andTupleLang H'
      · exact Or.inl ⟨hxH, hyS⟩
      · exact Or.inr (Or.inr ⟨hyS, by have := hdiff n hn; tauto⟩)
    · rintro ⟨x', y', z', heq, _, _, hdisj⟩
      have hdec := congrArg (Decoder.list Decoder.bits).decode heq
      simp only [Decoder.decode_enc, List.cons.injEq] at hdec
      obtain ⟨rfl, rfl, rfl, _⟩ := hdec
      rcases hdisj with ⟨_, hyS⟩ | ⟨hxH, hzH⟩ | ⟨hyS, _⟩
      · exact hyS
      · exact absurd hzH ((hdiff n hn).1 hxH)
      · exact hyS
  -- Upgrade to a `P/poly` LI reduction from `hyp2Join H'` to `A`
  have hS_A : PPolyLIReducible (hyp2Join H') A := by
    refine pPolyLIReducible_of_eventually_honest hA_notP hadv_poly hgLarge (m₀ := m₀) ?_ ?_
    · intro y hy
      have h0 : n₀ ≤ y.length := le_trans (le_max_left _ _) hy
      have h1 : n₁ ≤ y.length := le_trans (le_max_right _ _) hy
      have hyspec := (hn₁ y.length h1).choose_spec
      have hyFn_eq : yFn y.length = (hn₁ y.length h1).choose := by
        dsimp only [yFn]; rw [dite_eq_left hy]
      have hval : gLarge (advLarge y.length, y) =
          if y.length < (f (encList encBits [xFn y.length, y, zFn y.length])).length then
            f (encList encBits [xFn y.length, y, zFn y.length])
          else f (encList encBits [xFn y.length, yFn y.length, zFn y.length]) := by
        dsimp only [gLarge, advLarge]; rw [ite_eq_left hy, D3.decode_enc]
      rw [hval]
      by_cases hlt : y.length < (f (encList encBits [xFn y.length, y, zFn y.length])).length
      · rw [ite_eq_left hlt]
        exact hmaj_iff y.length h0 y rfl
      · rw [ite_eq_right hlt]
        have hy_notS : y ∉ hyp2Join H' := fun hyS => hlt (hhonest y.length h0 y rfl hyS)
        have hyn_notS : yFn y.length ∉ hyp2Join H' := hyFn_eq ▸ hyspec.2.1
        have hyn_notA : f (encList encBits [xFn y.length, yFn y.length, zFn y.length]) ∉ A := by
          rw [← hmaj_iff y.length h0 (yFn y.length) (hyFn_eq ▸ hyspec.1)]
          exact hyn_notS
        exact ⟨fun h => (hy_notS h).elim, fun h => (hyn_notA h).elim⟩
    · intro y hy
      have h1 : n₁ ≤ y.length := le_trans (le_max_right _ _) hy
      have hyspec := (hn₁ y.length h1).choose_spec
      have hyFn_eq : yFn y.length = (hn₁ y.length h1).choose := by
        dsimp only [yFn]; rw [dite_eq_left hy]
      have hval : gLarge (advLarge y.length, y) =
          if y.length < (f (encList encBits [xFn y.length, y, zFn y.length])).length then
            f (encList encBits [xFn y.length, y, zFn y.length])
          else f (encList encBits [xFn y.length, yFn y.length, zFn y.length]) := by
        dsimp only [gLarge, advLarge]; rw [ite_eq_left hy, D3.decode_enc]
      rw [hval]
      by_cases hlt : y.length < (f (encList encBits [xFn y.length, y, zFn y.length])).length
      · rw [ite_eq_left hlt]; exact hlt
      · rw [ite_eq_right hlt, hyFn_eq]; exact hyspec.2.2
  -- Compose with the polynomial-time LI reduction `B ≤_m^p hyp2Join H'`
  obtain ⟨r, hr_poly, hr_li, hr_red⟩ := hyp2Join_polyTimeLI_coNPHard H' hB_coNP
  exact hS_A.comp_polyTimeLI hr_poly hr_li hr_red

/-- **Section 3.2, Theorem** (`li.tex:173-177`):
Under Hypothesis 2 (there exists `L ∈ coNP` with `L ∉ io-NP/poly`), every `NP`-complete language
is complete for `NP` via `P/poly`-computable, length-increasing many-one reductions. -/
theorem theorem_hyp2_length_increasing (h2 : Hypothesis2) :
    ∀ A : Set (List Bool), NPComplete encBits A → NPCompleteViaPPolyLI A := by
  intro A hA_NPC
  have hAc_coNPC : coNPComplete encBits Aᶜ := by
    refine ⟨by change Aᶜᶜ ∈ NP encBits; rw [compl_compl]; exact hA_NPC.1, ?_⟩
    intro α encB B hB
    obtain ⟨r, hr_poly, hr_red⟩ := hA_NPC.2 encB Bᶜ hB
    exact ⟨r, hr_poly, fun a => by
      have := hr_red a; simp only [Set.mem_compl_iff] at this ⊢; tauto⟩
  have hco := theorem_hyp2_coNP h2 Aᶜ hAc_coNPC
  refine ⟨hA_NPC.1, fun B hB_NP => ?_⟩
  have hBc_coNP : Bᶜ ∈ coNP encBits := by
    change Bᶜᶜ ∈ NP encBits; rw [compl_compl]; exact hB_NP
  obtain ⟨f, hf_ppoly, hf_li, hf_red⟩ := hco.2 Bᶜ hBc_coNP
  exact ⟨f, hf_ppoly, hf_li, fun x => by
    have := hf_red x; simp only [Set.mem_compl_iff] at this; tauto⟩

end Papers.arxiv_1001_0117
