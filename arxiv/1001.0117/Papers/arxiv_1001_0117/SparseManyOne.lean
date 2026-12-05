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
public import Papers.arxiv_1001_0117.TuringVsManyOne
import Papers.arxiv_1001_0117.BlumMicaliGL
import Papers.arxiv_1001_0117.BlumMicaliPRG
import Papers.arxiv_1001_0117.OWPHardLang
import Papers.arxiv_1001_0117.SubexpPRG
import Papers.arxiv_1001_0117.TripleExpAmpHelpers
import Papers.arxiv_1001_0117.TripleExpRSHadamard
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Agrawal's sparse many-one reductions, quasipolynomial LI reductions, and Turing separation

Formalizes the remaining results of Section 4 (`tm.tex:17-102`):

* `lemma_sparselemma` (Agrawal 2002): from a `2 ^ (n ^ ε)`-secure one-way permutation `π`
  (`0 < ε`), every `NP`-complete language `A` receives a polynomial-time `(ε / 2)`-sparsely
  many-one reduction from every `S ∈ NP`.
* `lemma_one_way_qp_li` (`\label{thm:one-way-qp-li}`, `tm.tex:26-31`): from a
  `2 ^ (n ^ ε)`-secure one-way permutation (`0 < ε`), every `NP`-complete language is complete for
  `NP` via quasipolynomial-time, polynomially bounded, length-increasing many-one reductions
  (`NPCompleteViaQPLI`).
* `theorem_TMthm` (`\label{TMthm}`, `tm.tex:17-21`): if a `2 ^ (n ^ ε)`-secure one-way permutation
  exists (`0 < ε`) and `(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, then there exists a language in `NP` that
  is polynomial-time Turing complete (in fact `2-tt`-complete) for `NP` but not polynomial-time
  many-one complete for `NP`.

## Main results

* `lemma_sparselemma`: Agrawal's sparse many-one reduction lemma.
* `lemma_one_way_qp_li`: Lemma `\label{thm:one-way-qp-li}` (`tm.tex:26-31`).
* `theorem_TMthm`: Theorem `\label{TMthm}` (`tm.tex:17-21`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Finite lookup tables, `owpHardLang ∈ NP`, and non-`P` witnesses -/

private lemma ofFn_ofList_eq_sm {n : ℕ} {l : List Bool} (hl : l.length = n) :
    List.ofFn (BitString.ofList n l) = l :=
  ofFn_ofList_eq_bm hl

private lemma computableInPolyTime_mem_constList (L : List (List Bool)) :
    ComputableInPolyTime (fun x : List Bool => L.any fun y => decide (y = x)) encBits encBool := by
  induction L with
  | nil => exact (const false).of_enc_eq fun _ => rfl
  | cons a t ih =>
    have heq : ComputableInPolyTime (fun x : List Bool => decide (a = x)) encBits encBool :=
      decide_eq' (const a) id'
    exact ((heq.prod ih).trans bool_or).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_patchList (tab : List (List Bool × List Bool))
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime
      (fun x : List Bool =>
        match tab.find? (fun p => decide (p.1 = x)) with
        | some p => p.2
        | none => f x) encBits encBits := by
  induction tab with
  | nil => exact hf.of_enc_eq fun _ => rfl
  | cons hd tl ih =>
    have hc : ComputableInPolyTime (fun x : List Bool => decide (hd.1 = x)) encBits encBool :=
      decide_eq' (const hd.1) id'
    refine (ite_decide hc (const hd.2) ih).of_enc_eq fun x => congrArg encBits ?_
    by_cases h : hd.1 = x
    · simp [h]
    · simp [h]

private lemma computableInPolyTime_polyEval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n : ℕ => p.eval n) encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simpa only [Polynomial.eval_add] using unary_add' ih₁ ih₂
  | monomial d a =>
    simpa only [Polynomial.eval_monomial] using unary_mul' (const a) (unary_pow d)

private lemma owpHardLang_mem_NP {π : List Bool → List Bool} {s : ℕ → ℝ}
    (hπ : IsSecureOneWayPermutation s π) :
    owpHardLang π ∈ NP encBits := by
  obtain ⟨hπ_poly, hbij, hlen, _⟩ := hπ
  let V (q : List Bool × List Bool) : Bool :=
    let k := q.1.length / 2
    let u := q.2.take k
    decide (0 < k) && decide (π u = q.1.take k) &&
      u.getD (min (lexVal (q.1.drop k) % k) u.length) false
  have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    let encP := encPair encBits encBits
    have hw : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) encP encBits :=
      fst encBits encBits
    have hu0 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) encP encBits :=
      snd encBits encBits
    have hk :
        ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length / 2) encP encUnary :=
      ((hw.trans length_bits).prod (const 2)).trans computableInPolyTime_unaryDiv
    have hu := bitsTakeWithInput hu0 hk
    have hpos := unary_lt' (const 0) hk
    have hpi := decide_eq' (hu.trans hπ_poly) (bitsTakeWithInput hw hk)
    have hdrop := bitsDropWithInput hw hk
    have hidx_bin : ComputableInPolyTime
        (fun q : List Bool × List Bool => lexVal (q.1.drop (q.1.length / 2)) % (q.1.length / 2))
        encP encNat :=
      ((hdrop.trans computableInPolyTime_lexVal_binary).prod (hk.trans unary_to_binary)).trans
        binary_mod
    have hmin := computableInPolyTime_min_binary_unary hidx_bin (hu.trans length_bits)
    have hbit := bitsGetDWithInput hu hmin false
    exact (((hpos.prod hpi).trans bool_and).prod hbit).trans bool_and
  refine mem_NP.2 ⟨Polynomial.X, V, hV_poly, fun w => ?_⟩
  simp only [mem_owpHardLang, encBits_apply, Polynomial.eval_X]
  set k := w.length / 2
  constructor
  · rintro ⟨hk_pos, hbit⟩
    set u0 := Function.invFun π (w.take k)
    have hu0_pi : π u0 = w.take k := Function.rightInverse_invFun hbij.2 _
    have hu0_len : u0.length = k := by
      have h1 := hlen u0
      rw [hu0_pi, List.length_take] at h1
      omega
    let pad := List.replicate (w.length - k) false
    refine ⟨u0 ++ pad, by simp [pad, hu0_len]; omega, ?_⟩
    have htake : (u0 ++ pad).take k = u0 := by rw [← hu0_len]; exact List.take_left
    have hidx_lt : lexVal (w.drop k) % k < u0.length := by rw [hu0_len]; exact Nat.mod_lt _ hk_pos
    change (decide (0 < k) && decide (π ((u0 ++ pad).take k) = w.take k) &&
      ((u0 ++ pad).take k).getD (min (lexVal (w.drop k) % k) ((u0 ++ pad).take k).length) false) =
      true
    rw [htake, hu0_pi, Nat.min_eq_left hidx_lt.le]
    simp only [hk_pos, decide_true, Bool.true_and, hbit]
  · rintro ⟨u, hulen, hV⟩
    change (decide (0 < k) && decide (π (u.take k) = w.take k) &&
      (u.take k).getD (min (lexVal (w.drop k) % k) (u.take k).length) false) = true at hV
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨hk_pos, hpi_eq⟩, hbit⟩ := hV
    have hu_eq : u.take k = Function.invFun π (w.take k) := by
      rw [← hpi_eq, Function.leftInverse_invFun hbij.1]
    have htake_len : (u.take k).length = k := List.length_take_of_le (by omega)
    have hidx_lt : lexVal (w.drop k) % k < (u.take k).length := by
      rw [htake_len]; exact Nat.mod_lt _ hk_pos
    rw [Nat.min_eq_left hidx_lt.le, hu_eq] at hbit
    exact ⟨hk_pos, hbit⟩

private lemma owp_implies_NPComplete_not_P {π : List Bool → List Bool} {ε : ℝ} {A : Set (List Bool)}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (hA : NPComplete encBits A) :
    A ∉ P encBits := by
  intro hAP
  have hhard_P : owpHardLang π ∈ P encBits :=
    PolyTimeReducible.mem_P (hA.2 encBits (owpHardLang π) (owpHardLang_mem_NP hπ)) hAP
  obtain ⟨L, hL_ppoly, hL_iff⟩ := P_subset_PPolyOn hhard_P
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL_ppoly)
  have hL_eq : (owpHardLang π : Language Bool) = L := by
    ext w; exact hL_iff w
  have hev_hard := owpHardLang_circuitComplexity hε hπ
  have hev_dom : ∀ᶠ m : ℕ in atTop,
      ((c * (m + 1) ^ d : ℕ) : ℝ) < (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := by
    have hpoly := eventually_poly_mul_two_pow_le (α := ε / 4) (β := ε / 2)
      (by positivity) (by linarith) (c : ℝ) 0 d (1 / 2) (by norm_num)
    filter_upwards [hpoly, eventually_ge_atTop 2] with m hm hm2
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (ε / 2) := by positivity
    have hlt : (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) ^ (ε / 2)) < (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hcast : ((c * (m + 1) ^ d : ℕ) : ℝ) =
        (c : ℝ) * ((m + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ ((0 : ℝ) * (m : ℝ) ^ (ε / 4)) := by
      simp
    rw [hcast]
    exact lt_of_le_of_lt hm hlt
  obtain ⟨m, hm_hard, hm_dom⟩ := (hev_hard.and hev_dom).exists
  have hm_cc : (circuitComplexity (owpHardLang π) m : ℝ) ≤ ((c * (m + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast circuitComplexity_le_of_eq hL_eq (hcd m)
  linarith

private lemma exists_long_mem_and_not_mem_of_not_P {A : Set (List Bool)} (hA : A ∉ P encBits)
    (M : ℕ) :
    (∃ a ∈ A, M < a.length) ∧ (∃ b ∉ A, M < b.length) := by
  classical
  constructor
  · by_contra hall
    push Not at hall
    let tab : List (List Bool) :=
      ((List.range (M + 1)).flatMap BitString.enumList).filter fun x => decide (x ∈ A)
    refine hA (mem_P.2 ⟨fun x => tab.any fun y => decide (y = x),
      computableInPolyTime_mem_constList tab, fun x => ?_⟩)
    simp only [List.any_eq_true, decide_eq_true_eq, tab, List.mem_filter, List.mem_flatMap,
      List.mem_range, BitString.mem_enumList]
    constructor
    · intro hxA
      exact ⟨x, ⟨⟨x.length, by have := hall x hxA; omega, rfl⟩, hxA⟩, rfl⟩
    · rintro ⟨y, ⟨_, hyA⟩, rfl⟩
      exact hyA
  · by_contra hall
    push Not at hall
    let tab : List (List Bool) :=
      ((List.range (M + 1)).flatMap BitString.enumList).filter fun x => decide (x ∉ A)
    refine hA (mem_P.2 ⟨fun x => !(tab.any fun y => decide (y = x)),
      (computableInPolyTime_mem_constList tab).trans (of_finite Bool.not), fun x => ?_⟩)
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, tab, List.mem_filter,
      List.mem_flatMap, List.mem_range, BitString.mem_enumList]
    constructor
    · intro hxA y hy
      rintro rfl
      exact hy.2 hxA
    · intro h
      by_contra hxnotA
      exact h x ⟨⟨x.length, by have := hall x hxnotA; omega, rfl⟩, hxnotA⟩ rfl

private lemma exists_distinct_table_of_not_P {A S : Set (List Bool)} (hA : A ∉ P encBits)
    (xs : List (List Bool)) (hnd : xs.Nodup) :
    ∃ tab : List (List Bool × List Bool),
      tab.map Prod.fst = xs ∧
      (∀ p ∈ tab, p.1 ∈ S ↔ p.2 ∈ A) ∧
      (tab.map Prod.snd).Nodup := by
  classical
  have hgen : ∀ (l : List (List Bool)) (M : ℕ), l.Nodup →
      ∃ tab : List (List Bool × List Bool),
        tab.map Prod.fst = l ∧
        (∀ p ∈ tab, (p.1 ∈ S ↔ p.2 ∈ A) ∧ M < p.2.length) ∧
        (tab.map Prod.snd).Nodup := by
    intro l
    induction l with
    | nil =>
      intro M _
      exact ⟨[], rfl, (fun _ h => by cases h), List.nodup_nil⟩
    | cons x tl ih =>
      intro M hnd'
      obtain ⟨hx_not_mem, htl_nd⟩ := List.nodup_cons.1 hnd'
      obtain ⟨⟨a, haA, haM⟩, ⟨b, hbA, hbM⟩⟩ := exists_long_mem_and_not_mem_of_not_P hA M
      let y := if x ∈ S then a else b
      have hy_iff : x ∈ S ↔ y ∈ A := by
        dsimp only [y]; split_ifs with h <;> simp [h, haA, hbA]
      have hy_len : M < y.length := by
        dsimp only [y]; split_ifs <;> omega
      obtain ⟨tab', hfst, hspec, hnd_snd⟩ := ih y.length htl_nd
      refine ⟨(x, y) :: tab', by simp [hfst], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨hy_iff, hy_len⟩
        · exact ⟨(hspec p hp').1, hy_len.trans (hspec p hp').2⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd_snd⟩
        intro hy_in
        obtain ⟨p, hp_in, hp_eq⟩ := List.mem_map.1 hy_in
        have hlt := (hspec p hp_in).2
        rw [hp_eq] at hlt
        dsimp only at hlt
        omega
  obtain ⟨tab, hfst, hspec, hnd_snd⟩ := hgen xs 0 hnd
  exact ⟨tab, hfst, fun p hp => (hspec p hp).1, hnd_snd⟩

/-! ### Agrawal's sparse many-one reduction lemma (Section 4.1) -/

/-- **Agrawal's sparse many-one reduction lemma** (Section 4.1; Agrawal 2002):
If a `2 ^ (n ^ ε)`-secure one-way permutation exists (`0 < ε`), then for every `NP`-complete
language `A` and every `S ∈ NP`, there is a polynomial-time `(ε / 2)`-sparsely many-one reduction
from `S` to `A`. -/
theorem lemma_sparselemma {π : List Bool → List Bool} {ε : ℝ} {A S : Set (List Bool)}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (hA : NPComplete encBits A) (hS : S ∈ NP encBits) :
    ∃ f : List Bool → List Bool,
      ComputableInPolyTime f encBits encBits ∧
      (∀ x : List Bool, x ∈ S ↔ f x ∈ A) ∧
      ∀ n : ℕ, IsSparselyManyOne (ε / 2) f n := by
  classical
  have hε1 : ε ≤ 1 := eps_le_one_of_owp hπ
  have hA_notP : A ∉ P encBits := owp_implies_NPComplete_not_P hε hπ hA
  have ⟨hπ_poly, hbij, hlen, _⟩ := hπ
  let S' : Set (List Bool) :=
    {y | (∃ r : List Bool, bmTag π (false, false) r = y) ∨
      (∃ x : List Bool, bmTag π (true, false) x = y ∧ x ∈ S)}
  have hS'_NP : S' ∈ NP encBits := by
    obtain ⟨pS, VS, hVS_poly, hVS_iff⟩ := mem_NP.1 hS
    let Q : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * pS + Polynomial.C 16
    have hpS_mono : ∀ a b, a ≤ b → pS.eval a ≤ pS.eval b := fun a b hab => by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab k)
    let D_ext := Decoder.pair (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits))
      Decoder.bits
    let V'' (q : List Bool × List Bool) : Bool :=
      let d := (D_ext.decode q.2).1
      let isMain := d.1
      let x := d.2.1
      let cert := d.2.2
      if !isMain then decide (bmTag π (false, false) x = q.1)
      else decide (bmTag π (true, false) x = q.1) &&
        decide (cert.length = pS.eval x.length) && VS (x, cert)
    have hV''_poly : ComputableInPolyTime V'' (encPair encBits encBits) encBool := by
      let encP := encPair encBits encBits
      have hy : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) encP encBits :=
        fst encBits encBits
      have hw : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) encP encBits :=
        snd encBits encBits
      have hd := (hw.trans D_ext.computableInPolyTime).trans
        (fst (encPair encBool (encPair encBits encBits)) encBits)
      have hflag := hd.trans (fst encBool (encPair encBits encBits))
      have hxc := hd.trans (snd encBool (encPair encBits encBits))
      have hx := hxc.trans (fst encBits encBits)
      have hcert := hxc.trans (snd encBits encBits)
      have hbm0 := decide_eq' (hx.trans (computableInPolyTime_bmTag hπ_poly (false, false))) hy
      have hbm1 := decide_eq' (hx.trans (computableInPolyTime_bmTag hπ_poly (true, false))) hy
      have hclen := decide_eq' (hcert.trans length_bits)
        ((hx.trans length_bits).trans (computableInPolyTime_polyEval pS))
      have hvs := (hx.prod hcert).trans hVS_poly
      have hmain := (((hbm1.prod hclen).trans bool_and).prod hvs).trans bool_and
      exact ite_decide (hflag.trans (of_finite Bool.not)) hbm0 hmain
    refine mem_NP.2 ⟨Q, V'', hV''_poly, fun y => ?_⟩
    simp only [S', Set.mem_ofPred_eq, encBits_apply]
    have hQ_eval : Q.eval y.length = 4 * y.length + 2 * pS.eval y.length + 16 := by
      simp [Q]
    constructor
    · intro hy_mem
      rcases hy_mem with ⟨r, hr⟩ | ⟨x, hx, hxS⟩
      · have hrlen : r.length ≤ y.length := by
          have := congrArg List.length hr; rw [length_bmTag hlen] at this; omega
        let payload := encPair encBool (encPair encBits encBits) (false, (r, []))
        have hplen : 2 * payload.length + 1 ≤ Q.eval y.length := by
          simp only [payload, length_encPair, encBool_apply, List.length_singleton, encBits_apply,
            List.length_nil, hQ_eval]
          omega
        let pad := List.replicate (Q.eval y.length - (2 * payload.length + 1)) false
        refine ⟨encPair (encPair encBool (encPair encBits encBits)) encBits
            ((false, (r, [])), pad), ?_, ?_⟩
        · have hlen_w :
              (encPair (encPair encBool (encPair encBits encBits)) encBits
                ((false, (r, [])), pad)).length = 2 * payload.length + 1 + pad.length := by
            rw [length_encPair]; rfl
          rw [hlen_w, List.length_replicate]
          omega
        · dsimp only [V'']
          rw [D_ext.decode_enc]
          simp [hr]
      · have hxlen : x.length ≤ y.length := by
          have := congrArg List.length hx; rw [length_bmTag hlen] at this; omega
        obtain ⟨cert, hcert_len, hcert_ok⟩ := (hVS_iff x).1 hxS
        simp only [encBits_apply] at hcert_len
        have hp_le : pS.eval x.length ≤ pS.eval y.length := hpS_mono _ _ hxlen
        let payload := encPair encBool (encPair encBits encBits) (true, (x, cert))
        have hplen : 2 * payload.length + 1 ≤ Q.eval y.length := by
          simp only [payload, length_encPair, encBool_apply, List.length_singleton, encBits_apply,
            hcert_len, hQ_eval]
          omega
        let pad := List.replicate (Q.eval y.length - (2 * payload.length + 1)) false
        refine ⟨encPair (encPair encBool (encPair encBits encBits)) encBits
            ((true, (x, cert)), pad), ?_, ?_⟩
        · have hlen_w :
              (encPair (encPair encBool (encPair encBits encBits)) encBits
                ((true, (x, cert)), pad)).length = 2 * payload.length + 1 + pad.length := by
            rw [length_encPair]; rfl
          rw [hlen_w, List.length_replicate]
          omega
        · dsimp only [V'']
          rw [D_ext.decode_enc]
          simp [hx, hcert_len, hcert_ok]
    · rintro ⟨w, _, hVok⟩
      dsimp only [V''] at hVok
      set d := (D_ext.decode w).1
      cases hfl : d.1
      · rw [hfl] at hVok
        simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hVok
        exact Or.inl ⟨d.2.1, hVok⟩
      · rw [hfl] at hVok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hVok
        exact Or.inr ⟨d.2.1, hVok.1.1, (hVS_iff d.2.1).2 ⟨d.2.2, hVok.1.2, hVok.2⟩⟩
  obtain ⟨h, hh_poly, hh_red⟩ := hA.2 encBits S' hS'_NP
  let f₀ (x : List Bool) : List Bool := h (bmTag π (true, false) x)
  have hf₀_poly : ComputableInPolyTime f₀ encBits encBits :=
    (computableInPolyTime_bmTag hπ_poly (true, false)).trans hh_poly
  have hf₀_red : ∀ x : List Bool, x ∈ S ↔ f₀ x ∈ A := fun x => by
    rw [← hh_red (bmTag π (true, false) x)]
    simp only [S', Set.mem_ofPred_eq]
    constructor
    · intro hxS; exact Or.inr ⟨x, rfl, hxS⟩
    · rintro (⟨r, hr⟩ | ⟨x', hx', hx'S⟩)
      · have := (bmTag_injective_with_tag hbij hlen hr).1
        simp at this
      · have := (bmTag_injective_with_tag hbij hlen hx').2
        subst this; exact hx'S
  -- Circuit family for `z ↦ decide (h z = w₀)`
  obtain ⟨ch, dh, hch⟩ := hh_poly.polyBounded_length.exists_le
  have hlen_h : ∀ z : List Bool, (h z).length ≤ ch * (z.length + 1) ^ dh := fun z => hch z
  obtain ⟨L_eq, hL_eq_ppoly, hL_eq_iff⟩ := PPoly.exists_of_polyTime
    (decide_eq' ((snd encBits encBits).trans hh_poly) (fst encBits encBits))
  obtain ⟨ceq, deq, hceq⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL_eq_ppoly)
  let cD : ℕ := ceq * (2 * ch * 3 ^ dh + 6) ^ deq + 4
  let dD : ℕ := dh * deq + deq
  have hcircuit_eq (n : ℕ) (w₀ : List Bool) (hw₀ : w₀.length ≤ ch * (n + 3) ^ dh) :
      ∃ D : Circuit signature (n + 2) 1, D.size ≤ cD * (n + 1) ^ dD ∧
        ∀ z : BitString (n + 2),
          D.eval interpretation z 0 = decide (h (List.ofFn z) = w₀) := by
    let pref : List Bool := frame w₀
    let prefVec : BitString pref.length := BitString.ofList pref.length pref
    have hpref_len : pref.length = 2 * w₀.length + 1 := by simp [pref, length_frame]
    have hsub := complexity_substitute_le (prependInputs prefVec)
      (L_eq.slice (pref.length + (n + 2)))
    have heq : (fun z : BitString (n + 2) =>
        L_eq.slice (pref.length + (n + 2)) (substitute (prependInputs prefVec) z)) =
        fun z => decide (h (List.ofFn z) = w₀) := by
      funext z
      rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        substitute_prependInputs, List.ofFn_fin_append, ofFn_ofList_eq_sm rfl]
      change encPair encBits encBits (w₀, List.ofFn z) ∈ L_eq ↔ _
      rw [← hL_eq_iff]
      simp
    rw [heq] at hsub
    have harg : pref.length + (n + 2) + 1 ≤ (2 * ch * 3 ^ dh + 6) * (n + 1) ^ (dh + 1) := by
      have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
      have hpow3 : (n + 3) ^ dh ≤ 3 ^ dh * (n + 1) ^ dh := by
        calc (n + 3) ^ dh ≤ (3 * (n + 1)) ^ dh := Nat.pow_le_pow_left hn3 dh
          _ = 3 ^ dh * (n + 1) ^ dh := mul_pow _ _ _
      have hpow_le : (n + 1) ^ dh ≤ (n + 1) ^ (dh + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ dh)
      have hn1_le : n + 1 ≤ (n + 1) ^ (dh + 1) := Nat.le_self_pow (Nat.succ_ne_zero dh) (n + 1)
      have h1 : 2 * w₀.length ≤ 2 * ch * 3 ^ dh * (n + 1) ^ (dh + 1) := by
        calc 2 * w₀.length ≤ 2 * (ch * (n + 3) ^ dh) := Nat.mul_le_mul_left 2 hw₀
          _ ≤ 2 * (ch * (3 ^ dh * (n + 1) ^ dh)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left ch hpow3)
          _ ≤ 2 * (ch * (3 ^ dh * (n + 1) ^ (dh + 1))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left ch (Nat.mul_le_mul_left _ hpow_le))
          _ = 2 * ch * 3 ^ dh * (n + 1) ^ (dh + 1) := by ring
      have h2 : n + 4 ≤ 6 * (n + 1) ^ (dh + 1) := by omega
      have hring : 2 * ch * 3 ^ dh * (n + 1) ^ (dh + 1) + 6 * (n + 1) ^ (dh + 1) =
          (2 * ch * 3 ^ dh + 6) * (n + 1) ^ (dh + 1) := by ring
      omega
    have hsz : ceq * (pref.length + (n + 2) + 1) ^ deq + 2 ≤ cD * (n + 1) ^ dD := by
      have hpow : (pref.length + (n + 2) + 1) ^ deq ≤
          (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD := by
        calc (pref.length + (n + 2) + 1) ^ deq
            ≤ ((2 * ch * 3 ^ dh + 6) * (n + 1) ^ (dh + 1)) ^ deq := Nat.pow_le_pow_left harg deq
          _ = (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ ((dh + 1) * deq) := by
              rw [mul_pow, ← pow_mul]
          _ = (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD := by
              congr 2; dsimp [dD]; ring
      have h1 : 1 ≤ (n + 1) ^ dD := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hmul : ceq * (pref.length + (n + 2) + 1) ^ deq ≤
          ceq * (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD := by
        calc ceq * (pref.length + (n + 2) + 1) ^ deq
            ≤ ceq * ((2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD) := Nat.mul_le_mul_left ceq hpow
          _ = ceq * (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD := (mul_assoc _ _ _).symm
      dsimp only [cD]
      have hring : (ceq * (2 * ch * 3 ^ dh + 6) ^ deq + 4) * (n + 1) ^ dD =
          ceq * (2 * ch * 3 ^ dh + 6) ^ deq * (n + 1) ^ dD + 4 * (n + 1) ^ dD := by ring
      omega
    have hcomp_le : complexity interpretation (single (L_eq.slice (pref.length + (n + 2)))) + 2 ≤
        cD * (n + 1) ^ dD := by
      have := hceq (pref.length + (n + 2))
      omega
    obtain ⟨D, hDcomp, hDsize⟩ := complexity_le_iff.1 (hsub.trans hcomp_le)
    exact ⟨D, hDsize, fun z => congrFun (hDcomp z) 0⟩
  -- Indistinguishability gives `n₀` above which every fiber of `f₀` is sparse
  have hind1 := bmTag_indistinguishable hε hπ cD dD (true, false) (false, true)
  have hind2 := bmTag_indistinguishable hε hπ cD dD (true, false) (false, false)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hind1.and hind2)
  have hsparse_ge (n : ℕ) (hn : n₀ ≤ n) : IsSparselyManyOne (ε / 2) f₀ n := by
    intro x₀ hx₀
    set w₀ := f₀ x₀
    have hw₀_len : w₀.length ≤ ch * (n + 3) ^ dh := by
      have h1 := hlen_h (bmTag π (true, false) x₀)
      rw [length_bmTag hlen, hx₀] at h1
      exact h1
    obtain ⟨D, hDsize, hDeval⟩ := hcircuit_eq n w₀ hw₀_len
    have hcard_main :
        #(univ.filter fun y : BitString n =>
          D.eval interpretation
            (BitString.ofList (n + 2) (bmTag π (true, false) (List.ofFn y))) 0 = true) =
        #(univ.filter fun y : BitString n => f₀ (List.ofFn y) = w₀) := by
      congr 1; ext y
      simp only [mem_filter, mem_univ, true_and]
      rw [hDeval, ofFn_ofList_eq_sm (by rw [length_bmTag hlen, List.length_ofFn]),
        decide_eq_true_eq]
    have hbound_div :
        (#(univ.filter fun y : BitString n => f₀ (List.ofFn y) = w₀) : ℝ) / (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2)) := by
      by_cases hwA : w₀ ∈ A
      · have hdist := (hn₀ n hn).1 D hDsize
        have hzero :
            #(univ.filter fun r : BitString n =>
              D.eval interpretation
                (BitString.ofList (n + 2) (bmTag π (false, true) (List.ofFn r))) 0 = true) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _
          rw [hDeval, ofFn_ofList_eq_sm (by rw [length_bmTag hlen, List.length_ofFn]),
            decide_eq_true_eq]
          intro heq
          have hmemA : h (bmTag π (false, true) (List.ofFn r)) ∈ A := heq.symm ▸ hwA
          have hmemS' : bmTag π (false, true) (List.ofFn r) ∈ S' := (hh_red _).2 hmemA
          rcases hmemS' with ⟨r', hr'⟩ | ⟨x', hx', _⟩
          · have := (bmTag_injective_with_tag hbij hlen hr').1; simp at this
          · have := (bmTag_injective_with_tag hbij hlen hx').1; simp at this
        rw [hcard_main, hzero, Nat.cast_zero, zero_div, sub_zero,
          abs_of_nonneg (by positivity)] at hdist
        exact hdist
      · have hdist := (hn₀ n hn).2 D hDsize
        have hzero :
            #(univ.filter fun r : BitString n =>
              D.eval interpretation
                (BitString.ofList (n + 2)
                  (bmTag π (false, false) (List.ofFn r))) 0 = true) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _
          rw [hDeval, ofFn_ofList_eq_sm (by rw [length_bmTag hlen, List.length_ofFn]),
            decide_eq_true_eq]
          intro heq
          have hmemS' : bmTag π (false, false) (List.ofFn r) ∈ S' := Or.inl ⟨List.ofFn r, rfl⟩
          have hmemA : h (bmTag π (false, false) (List.ofFn r)) ∈ A := (hh_red _).1 hmemS'
          rw [heq] at hmemA
          exact hwA hmemA
        rw [hcard_main, hzero, Nat.cast_zero, zero_div, sub_zero,
          abs_of_nonneg (by positivity)] at hdist
        exact hdist
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).1 hbound_div
    have hrew : (2 : ℝ) ^ (-(n : ℝ) ^ (ε / 2)) * (2 : ℝ) ^ n =
        (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) ^ (ε / 2)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_eq_div]
    linarith
  -- Patch small lengths `n < n₀` with an injective lookup table
  let smallXs : List (List Bool) := (List.range n₀).flatMap BitString.enumList
  have hsmallXs_nd : smallXs.Nodup := by
    have hpw : (List.range n₀).Pairwise fun a b =>
        ∀ x ∈ BitString.enumList a, x ∉ BitString.enumList b := by
      refine List.nodup_range.imp ?_
      intro a b hab x hxa hxb
      have ha := BitString.mem_enumList.1 hxa
      have hb := BitString.mem_enumList.1 hxb
      omega
    have hall_nd : ∀ m ∈ List.range n₀, (BitString.enumList m).Nodup := by
      intro m _
      have h1 : (BitString.enumList m).toFinset =
          univ.image (fun v : BitString m => List.ofFn v) := by
        ext x
        simp only [List.mem_toFinset, BitString.mem_enumList, Finset.mem_image, mem_univ, true_and]
        constructor
        · intro hx; exact ⟨BitString.ofList m x, ofFn_ofList_eq_sm hx⟩
        · rintro ⟨v, rfl⟩; exact List.length_ofFn
      have hdedup : (BitString.enumList m).dedup.length = (BitString.enumList m).length := by
        rw [← List.card_toFinset, h1, Finset.card_image_of_injective _ List.ofFn_injective,
          card_univ, BitString.card, BitString.length_enumList]
      exact (List.dedup_sublist _).eq_of_length hdedup ▸ List.nodup_dedup _
    exact List.nodup_flatMap.2 ⟨hall_nd, hpw.imp fun h x hxa hxb => h x hxa hxb⟩
  obtain ⟨tab, htab_fst, htab_spec, htab_snd_nd⟩ :=
    exists_distinct_table_of_not_P (S := S) hA_notP smallXs hsmallXs_nd
  let f (x : List Bool) : List Bool :=
    match tab.find? (fun p => decide (p.1 = x)) with
    | some p => p.2
    | none => f₀ x
  have hf_poly : ComputableInPolyTime f encBits encBits :=
    computableInPolyTime_patchList tab hf₀_poly
  have htab_mem (x : List Bool) (hx : x.length < n₀) :
      ∃ p ∈ tab, p.1 = x ∧ f x = p.2 := by
    have hxin : x ∈ tab.map Prod.fst := by
      rw [htab_fst]
      exact List.mem_flatMap.2 ⟨x.length, List.mem_range.2 hx, BitString.mem_enumList.2 rfl⟩
    obtain ⟨p0, hp0, hp0_eq⟩ := List.mem_map.1 hxin
    rcases hfind : tab.find? (fun p => decide (p.1 = x)) with _ | p
    · have hnone := List.find?_eq_none.1 hfind p0 hp0
      simp [hp0_eq] at hnone
    · have hmem := List.mem_of_find?_eq_some hfind
      have hpred : p.1 = x := by simpa using List.find?_some hfind
      exact ⟨p, hmem, hpred, by simp [f, hfind]⟩
  have htab_none (x : List Bool) (hx : n₀ ≤ x.length) : f x = f₀ x := by
    rcases hfind : tab.find? (fun p => decide (p.1 = x)) with _ | p
    · simp [f, hfind]
    · have hmem := List.mem_of_find?_eq_some hfind
      have hpred : p.1 = x := by simpa using List.find?_some hfind
      have hxin : x ∈ smallXs := by
        rw [← htab_fst, ← hpred]
        exact List.mem_map.2 ⟨p, hmem, rfl⟩
      obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.1 hxin
      have hmlt := List.mem_range.1 hm
      have hxl := BitString.mem_enumList.1 hxm
      omega
  refine ⟨f, hf_poly, fun x => ?_, fun n => ?_⟩
  · by_cases hx : x.length < n₀
    · obtain ⟨p, hp, hpx, hfx⟩ := htab_mem x hx
      rw [hfx, ← hpx]
      exact htab_spec p hp
    · rw [htab_none x (by omega)]
      exact hf₀_red x
  · by_cases hn : n₀ ≤ n
    · intro x₀ hx₀
      have hsp := hsparse_ge n hn x₀ hx₀
      refine le_trans ?_ hsp
      exact_mod_cast Finset.card_le_card fun y hy => by
        rw [mem_filter] at hy ⊢
        refine ⟨mem_univ _, ?_⟩
        have h1 := htab_none (List.ofFn y) (by rw [List.length_ofFn]; exact hn)
        have h2 := htab_none x₀ (by omega)
        rw [← h1, ← h2]
        exact hy.2
    · intro x₀ hx₀
      have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) ^ (ε / 2)) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have hexp_le : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp [show ε / 2 ≠ 0 by positivity]
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
            calc (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
              _ = (n : ℝ) := Real.rpow_one _
        rw [← Real.rpow_natCast (2 : ℝ) n]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      refine le_trans ?_ hone_le
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]
      refine Nat.cast_le.2 (Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ => ?_)
      simp only [mem_filter] at hy₁ hy₂
      have h1 : f (List.ofFn y₁) = f x₀ := hy₁.2
      have h2 : f (List.ofFn y₂) = f x₀ := hy₂.2
      obtain ⟨p₁, hp₁, hp₁_eq, hfy₁⟩ := htab_mem (List.ofFn y₁) (by rw [List.length_ofFn]; omega)
      obtain ⟨p₂, hp₂, hp₂_eq, hfy₂⟩ := htab_mem (List.ofFn y₂) (by rw [List.length_ofFn]; omega)
      have hp_snd : p₁.2 = p₂.2 := by rw [← hfy₁, ← hfy₂, h1, h2]
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.1 hp₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.1 hp₂
      have hi_eq : i₁ = i₂ := by
        have hfin : (⟨i₁, by simp [hi₁]⟩ : Fin (tab.map Prod.snd).length) =
            ⟨i₂, by simp [hi₂]⟩ :=
          (List.nodup_iff_injective_getElem.1 htab_snd_nd) (by simpa using hp_snd)
        exact congrArg Fin.val hfin
      subst hi_eq
      exact List.ofFn_injective (hp₁_eq.symm.trans hp₂_eq)

/-! ### Lemma `\label{thm:one-way-qp-li}` (`tm.tex:26-31`) and Theorem `\label{TMthm}` -/

private lemma length_encNat_add_two (N : ℕ) :
    (encNat (N + 2)).length = Nat.log 2 (N + 2) + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  have hne : N + 2 ≠ 0 := by omega
  have h1 : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ Nat.log 2 (N + 2) ≤ N + 2 := Nat.pow_log_le_self 2 hne
  have hle : (N + 2).size ≤ Nat.log 2 (N + 2) + 1 := Nat.size_le.2 h1
  have hge : Nat.log 2 (N + 2) + 1 ≤ (N + 2).size := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (N + 2).size ≤ Nat.log 2 (N + 2) := by omega
    have h3 : N + 2 < 2 ^ (N + 2).size := Nat.lt_size_self (N + 2)
    have h4 : 2 ^ (N + 2).size ≤ 2 ^ Nat.log 2 (N + 2) :=
      Nat.pow_le_pow_right (by norm_num) hlt2
    omega
  omega

/-- **Lemma `\label{thm:one-way-qp-li}`** (`tm.tex:26-31`):
If there exists a `2 ^ (n ^ ε)`-secure one-way permutation (`0 < ε`), then every `NP`-complete
language `A` is complete for `NP` under quasipolynomial-time, polynomially bounded,
length-increasing many-one reductions (`NPCompleteViaQPLI A`). -/
theorem lemma_one_way_qp_li {π : List Bool → List Bool} {ε : ℝ} {A : Set (List Bool)}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (hA : NPComplete encBits A) :
    NPCompleteViaQPLI A := by
  classical
  refine ⟨hA.1, fun B hB => ?_⟩
  have hA_notP : A ∉ P encBits := owp_implies_NPComplete_not_P hε hπ hA
  -- Step 1: Choose `q ≥ 2` with `q * (ε / 2) ≥ 2` and build padded language `S ∈ NP`
  let q : ℕ := ⌈(4 : ℝ) / ε⌉₊ + 2
  have hq_ge : 2 ≤ q := by omega
  have hqε : (2 : ℝ) ≤ (q : ℝ) * (ε / 2) := by
    have h1 : (4 : ℝ) / ε ≤ (⌈(4 : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (4 : ℝ) / ε ≤ (q : ℝ) := h1.trans (by exact_mod_cast (by omega : ⌈(4 : ℝ) / ε⌉₊ ≤ q))
    have h3 : 4 ≤ (q : ℝ) * ε := (div_le_iff₀ hε).1 h2
    linarith
  let S : Set (List Bool) :=
    {w | ∃ x y : List Bool, w = encPair encBits encBits (x, y) ∧ x ∈ B ∧ y.length = x.length ^ q}
  have hS_NP : S ∈ NP encBits := by
    obtain ⟨pB, VB, hVB_poly, hVB_iff⟩ := mem_NP.1 hB
    let D := Decoder.pair Decoder.bits Decoder.bits
    let V' (r : List Bool × List Bool) : Bool :=
      let xy := D.decode r.1
      decide (encPair encBits encBits xy = r.1) &&
        decide (xy.2.length = xy.1.length ^ q) &&
        VB (xy.1, r.2.take (pB.eval xy.1.length))
    have hV'_poly : ComputableInPolyTime V' (encPair encBits encBits) encBool := by
      let encP := encPair encBits encBits
      have hw : ComputableInPolyTime (fun r : List Bool × List Bool => r.1) encP encBits :=
        fst encBits encBits
      have hc : ComputableInPolyTime (fun r : List Bool × List Bool => r.2) encP encBits :=
        snd encBits encBits
      have hxy := hw.trans D.computableInPolyTime
      have hx := hxy.trans (fst encBits encBits)
      have hy := hxy.trans (snd encBits encBits)
      have hreenc : ComputableInPolyTime
          (fun r : List Bool × List Bool => encPair encBits encBits (D.decode r.1)) encP encBits :=
        hxy.trans (ComputableInPolyTime.of_eq fun _ => rfl)
      have hmatch := decide_eq' hreenc hw
      have hylen := decide_eq' (hy.trans length_bits) ((hx.trans length_bits).trans (unary_pow q))
      have hclen := (hx.trans length_bits).trans (computableInPolyTime_polyEval pB)
      have hctake := bitsTakeWithInput hc hclen
      have hvb := (hx.prod hctake).trans hVB_poly
      exact (((hmatch.prod hylen).trans bool_and).prod hvb).trans bool_and
    have hpB_mono : ∀ a b, a ≤ b → pB.eval a ≤ pB.eval b := fun a b hab => by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab k)
    refine mem_NP.2 ⟨pB, V', hV'_poly, fun w => ?_⟩
    simp only [S, Set.mem_ofPred_eq, encBits_apply]
    constructor
    · rintro ⟨x, y, rfl, hxB, hylen⟩
      obtain ⟨cert, hcert_len, hcert_ok⟩ := (hVB_iff x).1 hxB
      simp only [encBits_apply] at hcert_len
      have hx_le : x.length ≤ (encPair encBits encBits (x, y)).length := by
        simp only [length_encPair, encBits_apply]; omega
      have hple := hpB_mono _ _ hx_le
      let pad :=
        List.replicate (pB.eval (encPair encBits encBits (x, y)).length - cert.length) false
      refine ⟨cert ++ pad, ?_, ?_⟩
      · simp only [List.length_append, pad, List.length_replicate]
        omega
      dsimp only [V']
      rw [D.decode_enc, ← hcert_len, List.take_left]
      simp [hylen, hcert_ok]
    · rintro ⟨cert, hcert_len, hVok⟩
      dsimp only [V'] at hVok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hVok
      obtain ⟨⟨heq, hylen⟩, hvb⟩ := hVok
      set xy := D.decode w
      have hx_le : xy.1.length ≤ w.length := by
        rw [← heq]; simp only [length_encPair, encBits_apply]; omega
      have hple := hpB_mono _ _ hx_le
      have htake_len : (cert.take (pB.eval xy.1.length)).length = pB.eval xy.1.length :=
        List.length_take_of_le (hcert_len.symm ▸ hple)
      exact ⟨xy.1, xy.2, heq.symm, (hVB_iff xy.1).2 ⟨_, htake_len, hvb⟩, hylen⟩
  -- Step 2: Obtain `(ε / 2)`-sparse poly-time reduction `f : S ≤_m^p A`
  obtain ⟨f, hf_poly, hf_red, hf_sparse⟩ := lemma_sparselemma hε hπ hA hS_NP
  obtain ⟨cf, df, hcf⟩ := hf_poly.polyBounded_length.exists_le
  have hlen_f : ∀ w : List Bool, (f w).length ≤ cf * (w.length + 1) ^ df := fun w => hcf w
  -- Circuit complexity of `(x, y) ↦ decide (x.length < (f (encPair (x, y))).length)`
  have hlenPred_poly : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (p.1.length < (f (encPair encBits encBits p)).length))
      (encPair encBits encBits) encBool := by
    have hx := (fst encBits encBits).trans length_bits
    have hfy := (ComputableInPolyTime.of_eq (encIn := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).trans (hf_poly.trans length_bits)
    exact unary_lt' hx hfy
  obtain ⟨L_len, hL_len_ppoly, hL_len_iff⟩ := PPoly.exists_of_polyTime hlenPred_poly
  obtain ⟨cl, dl, hcl⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL_len_ppoly)
  -- Step 3: Obtain subexponential PRG `G` from `owpHardLang π ∈ E`
  obtain ⟨kG, hkG_pos, G, hG_len, ⟨cG, tFn, sFn, hG_ts, hG_bound⟩, hG_fool⟩ :=
    theorem_pseudorandom (owpHardLang_mem_E hπ) (by positivity : 0 < ε / 2)
      (owpHardLang_circuitComplexity hε hπ)
  let mG (N : ℕ) : ℕ := (Nat.log 2 (N + 2) + 1) ^ kG
  -- Target PRG output length `TFn n` large enough to bound both `n ^ q` and circuit size
  let TFn (n : ℕ) : ℕ := max (n ^ q) (cl * (2 * n + 1 + n ^ q + 1) ^ dl + 8)
  have hTFn_ge_q (n : ℕ) : n ^ q ≤ TFn n := le_max_left _ _
  have hTFn_ge_circ (n : ℕ) : cl * (2 * n + 1 + n ^ q + 1) ^ dl + 8 ≤ TFn n := le_max_right _ _
  -- Step 4: For `n ≥ 10`, PRG hits a seed `s` with `|f (⟨x, (G (TFn n) s).take (n^q)⟩)| > n`
  have hex_good_seed (x : List Bool) (hx10 : 10 ≤ x.length) :
      ∃ s : BitString (mG (TFn x.length)),
        x.length < (f (encPair encBits encBits
          (x, (G (TFn x.length) (List.ofFn s)).take (x.length ^ q)))).length := by
    set n := x.length
    set t := n ^ q
    set T := TFn n
    have ht_le_T : t ≤ T := hTFn_ge_q n
    have hT8 : 8 ≤ T := (by omega : 8 ≤ cl * (2 * n + 1 + t + 1) ^ dl + 8).trans (hTFn_ge_circ n)
    -- Build circuit `C : Circuit signature T 1` (`size ≤ T`) checking `n < |f(⟨x, z.take t⟩)|`
    let pref : List Bool := frame x
    let prefVec : BitString pref.length := BitString.ofList pref.length pref
    have hpref_len : pref.length = 2 * n + 1 := by simp [pref, length_frame, n]
    have hsub := complexity_substitute_le (prependInputs prefVec) (L_len.slice (pref.length + t))
    have hsub_eq : (fun y : BitString t =>
        L_len.slice (pref.length + t) (substitute (prependInputs prefVec) y)) =
        fun y => decide (n < (f (encPair encBits encBits (x, List.ofFn y))).length) := by
      funext y
      rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        substitute_prependInputs, List.ofFn_fin_append, ofFn_ofList_eq_sm rfl]
      change encPair encBits encBits (x, List.ofFn y) ∈ L_len ↔ _
      rw [← hL_len_iff, decide_eq_true_eq]
    rw [hsub_eq] at hsub
    have hcomp_le : complexity interpretation (single (L_len.slice (pref.length + t))) + 2 ≤
        cl * (2 * n + 1 + t + 1) ^ dl + 2 := by
      have := hcl (pref.length + t)
      rw [hpref_len] at this ⊢
      omega
    obtain ⟨c0, hc0_comp, hc0_sz⟩ := complexity_le_iff.1 (hsub.trans hcomp_le)
    have hsynT : Synthesis interpretation (inputs T)
        {fun z : BitString T =>
          decide (n < (f (encPair encBits encBits (x, (List.ofFn z).take t))).length)} T := by
      have h1 := Synthesis.circuit (I := interpretation) (s := inputs T) c0
        (fun i (z : BitString T) => z ⟨i.val, lt_of_lt_of_le i.isLt ht_le_T⟩)
        (fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt ht_le_T⟩, rfl⟩)
      refine h1.mono Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, ?_⟩)
        (hc0_sz.trans ((by omega : cl * (2 * n + 1 + t + 1) ^ dl + 2 ≤
          cl * (2 * n + 1 + t + 1) ^ dl + 8).trans (hTFn_ge_circ n)))
      funext z
      have htake_eq : List.ofFn (fun i : Fin t => z ⟨i.val, lt_of_lt_of_le i.isLt ht_le_T⟩) =
          (List.ofFn z).take t := by
        refine List.ext_getElem (by simp [ht_le_T]) fun i hi1 hi2 => ?_
        simp
      dsimp only
      rw [congrFun (hc0_comp _) 0]
      dsimp only [single]
      rw [htake_eq]
    obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.1 (Synthesis.complexity_le hsynT)
    have hC_eval (z : BitString T) :
        C.eval interpretation z 0 =
          decide (n < (f (encPair encBits encBits (x, (List.ofFn z).take t))).length) :=
      congrFun (hC_comp z) 0
    -- Fiber counting: at most `(1 / 4) * 2 ^ t` strings `y ∈ {0,1}^t` have `|f(⟨x, y⟩)| ≤ n`
    set m := 2 * n + 1 + t
    have hbad_t :
        (#(univ.filter fun y : BitString t =>
          (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) : ℝ) ≤
          (1 / 4 : ℝ) * (2 : ℝ) ^ t := by
      let shortW : Finset (List Bool) :=
        ((List.range (n + 1)).flatMap BitString.enumList).toFinset
      have hshort_card : (#shortW : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have hnat : #shortW ≤ 2 ^ (n + 1) := by
          have h1 : #shortW ≤ ((List.range (n + 1)).flatMap BitString.enumList).length :=
            List.toFinset_card_le _
          have h2 : ((List.range (n + 1)).flatMap BitString.enumList).length =
              ∑ j ∈ Finset.range (n + 1), 2 ^ j := by
            rw [List.length_flatMap]
            have hgen (k : ℕ) : ((List.range k).map (fun j => (BitString.enumList j).length)).sum =
                ∑ j ∈ Finset.range k, 2 ^ j := by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, ih, Finset.sum_range_succ, BitString.length_enumList]
            exact hgen (n + 1)
          have h3 : ∑ j ∈ Finset.range (n + 1), 2 ^ j < 2 ^ (n + 1) := by
            have hgeom (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := by
              induction k with
              | zero => simp
              | succ k ih => rw [Finset.sum_range_succ, pow_succ, mul_two]; omega
            have := hgeom (n + 1)
            omega
          omega
        exact_mod_cast hnat
      have hfiber (w : List Bool) :
          (#(univ.filter fun y : BitString t =>
            f (encPair encBits encBits (x, List.ofFn y)) = w) : ℝ) ≤
            (2 : ℝ) ^ m / (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := by
        by_cases hne : (univ.filter fun y : BitString t =>
            f (encPair encBits encBits (x, List.ofFn y)) = w).Nonempty
        · obtain ⟨y₀, hy₀⟩ := hne
          have hfw : f (encPair encBits encBits (x, List.ofFn y₀)) = w := (mem_filter.1 hy₀).2
          have hlen_pair (y : BitString t) :
              (encPair encBits encBits (x, List.ofFn y)).length = m := by
            simp only [length_encPair, encBits_apply, List.length_ofFn, m, n]
          have hcard_inj :
              #(univ.filter fun y : BitString t =>
                f (encPair encBits encBits (x, List.ofFn y)) = w) ≤
              #(univ.filter fun z : BitString m =>
                f (List.ofFn z) = f (encPair encBits encBits (x, List.ofFn y₀))) := by
            refine Finset.card_le_card_of_injOn
              (fun y => BitString.ofList m (encPair encBits encBits (x, List.ofFn y)))
              (fun y hy => by
                rw [Finset.mem_coe, mem_filter] at hy ⊢
                exact ⟨mem_univ _, by rw [ofFn_ofList_eq_sm (hlen_pair y), hy.2, hfw]⟩)
              (fun y₁ _ y₂ _ heq => by
                dsimp only at heq
                have h1 : encPair encBits encBits (x, List.ofFn y₁) =
                    encPair encBits encBits (x, List.ofFn y₂) := by
                  rw [← ofFn_ofList_eq_sm (hlen_pair y₁), ← ofFn_ofList_eq_sm (hlen_pair y₂), heq]
                have h2 := congrArg Prod.snd ((encPair encBits encBits).injective h1)
                exact List.ofFn_injective h2)
          have hsp := hf_sparse m (encPair encBits encBits (x, List.ofFn y₀)) (hlen_pair y₀)
          exact le_trans (by exact_mod_cast hcard_inj) hsp
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
          positivity
      have hcover : (univ.filter fun y : BitString t =>
            (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) ⊆
          shortW.biUnion fun w =>
            univ.filter fun y : BitString t =>
              f (encPair encBits encBits (x, List.ofFn y)) = w := by
        intro y hy
        have hle := (mem_filter.1 hy).2
        refine Finset.mem_biUnion.2 ⟨f (encPair encBits encBits (x, List.ofFn y)), ?_, ?_⟩
        · simp only [shortW, List.mem_toFinset, List.mem_flatMap, List.mem_range,
            BitString.mem_enumList]
          exact ⟨(f (encPair encBits encBits (x, List.ofFn y))).length, by omega, rfl⟩
        · exact mem_filter.2 ⟨mem_univ _, rfl⟩
      have hsum_card :
          (#(univ.filter fun y : BitString t =>
            (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) : ℝ) ≤
          (#shortW : ℝ) * ((2 : ℝ) ^ m / (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2))) := by
        have h1 : #(univ.filter fun y : BitString t =>
              (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) ≤
            ∑ w ∈ shortW, #(univ.filter fun y : BitString t =>
              f (encPair encBits encBits (x, List.ofFn y)) = w) :=
          (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        calc (#(univ.filter fun y : BitString t =>
              (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) : ℝ)
            ≤ ∑ w ∈ shortW, (#(univ.filter fun y : BitString t =>
                f (encPair encBits encBits (x, List.ofFn y)) = w) : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _w ∈ shortW, ((2 : ℝ) ^ m / (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2))) :=
              Finset.sum_le_sum fun w _ => hfiber w
          _ = (#shortW : ℝ) * ((2 : ℝ) ^ m / (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hm_exp : (3 * n + 4 : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
        have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : t ≤ m)
        have hn_r : (10 : ℝ) ≤ n := by exact_mod_cast hx10
        have hn1 : (1 : ℝ) ≤ n := by linarith
        have hstep1 : (n : ℝ) ^ (2 : ℝ) ≤ (t : ℝ) ^ (ε / 2) := by
          have ht_r : (t : ℝ) = (n : ℝ) ^ (q : ℝ) := by
            dsimp only [t]; rw [Nat.cast_pow, Real.rpow_natCast]
          rw [ht_r, ← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hqε
        have hstep2 : (t : ℝ) ^ (ε / 2) ≤ (m : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow (by positivity) ht_le_m (by positivity)
        have hsq : (3 * n + 4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        linarith
      have hratio : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m / (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2))) ≤
          (1 / 4 : ℝ) * (2 : ℝ) ^ t := by
        have hnum : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (3 * n + 2) * (2 : ℝ) ^ t := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [mul_div_assoc', hnum, div_le_iff₀ (by positivity)]
        have hpow_le : (2 : ℝ) ^ (3 * n + 4) ≤ (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (3 * n + 4)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        have h4 : (2 : ℝ) ^ (3 * n + 4) = 4 * (2 : ℝ) ^ (3 * n + 2) := by
          rw [show 3 * n + 4 = (3 * n + 2) + 2 by omega, pow_add]; norm_num; ring
        have hmul := mul_le_mul_of_nonneg_left hpow_le
          (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ t)
        rw [h4] at hmul
        linarith
      exact hsum_card.trans ((mul_le_mul_of_nonneg_right hshort_card (by positivity)).trans hratio)
    -- Uniform acceptance probability of `C` on `BitString T` is `≥ 3 / 4`
    have hunif_ge : (3 / 4 : ℝ) ≤
        (#(univ.filter fun z : BitString T => C.eval interpretation z 0 = true) : ℝ) /
          (2 : ℝ) ^ T := by
      have hpart_t :
          (#(univ.filter fun y : BitString t =>
            n < (f (encPair encBits encBits (x, List.ofFn y))).length) : ℝ) +
          (#(univ.filter fun y : BitString t =>
            (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) : ℝ) = (2 : ℝ) ^ t := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString t)))
          (p := fun y => n < (f (encPair encBits encBits (x, List.ofFn y))).length)
        have h2 : (univ.filter fun y : BitString t =>
            ¬ n < (f (encPair encBits encBits (x, List.ofFn y))).length) =
            (univ.filter fun y : BitString t =>
              (f (encPair encBits encBits (x, List.ofFn y))).length ≤ n) := by
          ext y; simp only [mem_filter, mem_univ, true_and, not_lt]
        rw [h2, card_univ, BitString.card] at h1
        exact_mod_cast h1
      have hgood_t : (3 / 4 : ℝ) * (2 : ℝ) ^ t ≤
          (#(univ.filter fun y : BitString t =>
            n < (f (encPair encBits encBits (x, List.ofFn y))).length) : ℝ) := by linarith
      have hT_split : t + (T - t) = T := Nat.add_sub_cancel' ht_le_T
      let eT : BitString t × BitString (T - t) ≃ BitString T :=
        { toFun := fun p i => Fin.append p.1 p.2 (Fin.cast hT_split.symm i)
          invFun := fun z =>
            (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt ht_le_T⟩,
              fun j => z ⟨t + j.val, by omega⟩)
          left_inv := fun p => by
            refine Prod.ext ?_ ?_ <;> funext j <;> dsimp only <;>
              rw [fin_append_val] <;> dsimp only [Fin.val_cast]
            · rw [dite_eq_left j.isLt]
            · rw [dite_eq_right (by omega : ¬ t + j.val < t)]
              exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left t j.val))
          right_inv := fun z => by
            funext i
            dsimp only
            rw [fin_append_val]
            dsimp only [Fin.val_cast]
            by_cases hi : i.val < t
            · rw [dite_eq_left hi]
            · rw [dite_eq_right hi]
              congr 1; exact Fin.ext (by dsimp only; omega) }
      have hcard_T :
          #(univ.filter fun z : BitString T => C.eval interpretation z 0 = true) =
          #(univ.filter fun y : BitString t =>
            n < (f (encPair encBits encBits (x, List.ofFn y))).length) * 2 ^ (T - t) := by
        have h1 : #(univ.filter fun z : BitString T => C.eval interpretation z 0 = true) =
            #(univ.filter fun p : BitString t × BitString (T - t) =>
              n < (f (encPair encBits encBits (x, List.ofFn p.1))).length) := by
          refine (Finset.card_equiv eT fun p => ?_).symm
          simp only [mem_filter, mem_univ, true_and, hC_eval, decide_eq_true_eq]
          have htake : (List.ofFn (eT p)).take t = List.ofFn p.1 := by
            have hof : List.ofFn (eT p) = List.ofFn p.1 ++ List.ofFn p.2 := by
              have h2 : List.ofFn (eT p) = List.ofFn (Fin.append p.1 p.2) := by
                refine List.ext_getElem (by simp [hT_split]) fun i _ _ => ?_
                rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
              rw [h2, List.ofFn_fin_append]
            rw [hof]; exact List.take_left' List.length_ofFn
          rw [htake]
        rw [h1]
        have hprod : (univ.filter fun p : BitString t × BitString (T - t) =>
              n < (f (encPair encBits encBits (x, List.ofFn p.1))).length) =
            (univ.filter fun y : BitString t =>
              n < (f (encPair encBits encBits (x, List.ofFn y))).length) ×ˢ
            (univ : Finset (BitString (T - t))) := by
          ext ⟨y, r⟩; simp only [mem_filter, mem_univ, true_and, Finset.mem_product, and_true]
        rw [hprod, Finset.card_product, card_univ, BitString.card]
      have hpowT : (2 : ℝ) ^ T = (2 : ℝ) ^ t * (2 : ℝ) ^ (T - t) := by
        rw [← pow_add, hT_split]
      rw [hcard_T, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpowT,
        mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (T - t) ≠ 0),
        le_div_iff₀ (by positivity)]
      exact hgood_t
    -- PRG fools `C` within `1 / T ≤ 1 / 8`, so acceptance probability on `G T` is `≥ 5 / 8 > 0`
    have hfool := hG_fool T C hC_sz
    have hinvT : 1 / (T : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT8)
    have hprg_pos : (0 : ℝ) <
        (#(univ.filter fun s : BitString (mG T) =>
          C.eval interpretation (BitString.ofList T (G T (List.ofFn s))) 0 = true) : ℝ) /
          (2 : ℝ) ^ (mG T) := by
      have habs := (abs_le.1 hfool).2
      linarith
    have hne : (univ.filter fun s : BitString (mG T) =>
        C.eval interpretation (BitString.ofList T (G T (List.ofFn s))) 0 = true).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hprg_pos
      exact lt_irrefl _ hprg_pos
    obtain ⟨s, hs⟩ := hne
    have htrue := (mem_filter.1 hs).2
    rw [hC_eval, ofFn_ofList_eq_sm (hG_len T (List.ofFn s) List.length_ofFn),
      decide_eq_true_eq] at htrue
    exact ⟨s, htrue⟩
  -- Step 5: Construct quasipolynomial-time reduction `g` via padded poly-time evaluator `gPad`
  obtain ⟨⟨a₁, ha₁A, ha₁len⟩, ⟨a₀, ha₀A, ha₀len⟩⟩ := exists_long_mem_and_not_mem_of_not_P hA_notP 10
  let smallB : List (List Bool) :=
    ((List.range 10).flatMap BitString.enumList).filter fun x => decide (x ∈ B)
  -- Padded poly-time PRG evaluator `evalGPad ((N, s), P)`
  let evalGPad (p : (ℕ × List Bool) × ℕ) : List Bool :=
    if decide (p.1.2.length = mG p.1.1) && decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2) then
      G p.1.1 p.1.2
    else []
  have hmG_poly : ComputableInPolyTime mG encNat encUnary := by
    have hadd2 : ComputableInPolyTime (fun N : ℕ => N + 2) encNat encNat :=
      (id'.prod (const 2)).trans binary_add
    have hlog1 : ComputableInPolyTime (fun N : ℕ => Nat.log 2 (N + 2) + 1) encNat encUnary :=
      (hadd2.trans ((ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits)
        fun _ => rfl).trans length_bits)).of_enc_eq fun N =>
          congrArg encUnary (length_encNat_add_two N).symm
    exact hlog1.trans (unary_pow kG)
  have hevalGPad_poly :
      ComputableInPolyTime evalGPad (encPair (encPair encNat encBits) encUnary) encBits := by
    let encQ := encPair (encPair encNat encBits) encUnary
    have hNs : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1) encQ
        (encPair encNat encBits) := fst (encPair encNat encBits) encUnary
    have hN : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.1) encQ encNat :=
      hNs.trans (fst encNat encBits)
    have hs : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2) encQ encBits :=
      hNs.trans (snd encNat encBits)
    have hP : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.2) encQ encUnary :=
      snd (encPair encNat encBits) encUnary
    have hm := hN.trans hmG_poly
    have hcond_poly : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ =>
          decide (p.1.2.length = mG p.1.1) && decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2))
        encQ encBool :=
      ((decide_eq' (hs.trans length_bits) hm).prod
        (unary_le' (unary_mul' (const cG) (unary_add' hm (const 1)))
          (hP.trans unary_log_two))).trans bool_and
    obtain ⟨Tc, Sc, hTc, hSc, hcondO⟩ := hcond_poly.exists_computableInO
    have hG_O_base : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
        (encPair encNat encBits) encBits tFn (fun p => tFn p + sFn p) := by
      have ⟨_, _, _, _, htm⟩ := hG_ts
      refine ⟨1, hG_ts.mono (fun _ => by omega) (fun _ => by dsimp only; omega), fun a => ?_⟩
      have := (htm a).length_output_le
      dsimp only at this ⊢
      omega
    have hG_O : ComputableInO (fun p : (ℕ × List Bool) × ℕ => G p.1.1 p.1.2) encQ encBits
        (fun p => (encQ p).length + tFn p.1)
        (fun p => (encQ p).length + (tFn p.1 + sFn p.1)) :=
      hG_O_base.comp (ComputableInO.fst (encPair encNat encBits) encUnary)
    have hiteO := ComputableInO.ite hcondO hG_O
      (ComputableInO.const (encIn := encQ) (encMid := encBits) [])
    have hP_le_enc (p : (ℕ × List Bool) × ℕ) : p.2 ≤ (encQ p).length := by
      simp only [encQ, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hId_pb : PolyBounded (fun p => (encQ p).length) (fun p => (encQ p).length) :=
      (ComputableInPolyTime.id' (encIn := encQ)).polyBounded_length
    have hpow_le (p : (ℕ × List Bool) × ℕ) (h : cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2) :
        2 ^ (cG * (mG p.1.1 + 1)) ≤ p.2 + 1 := by
      calc 2 ^ (cG * (mG p.1.1 + 1)) ≤ 2 ^ Nat.log 2 p.2 := Nat.pow_le_pow_right (by norm_num) h
        _ ≤ p.2 + 1 := by
            rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
            · simp [h0]
            · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
    have htime_pb : PolyBounded (fun p => (encQ p).length)
        (fun p => Tc p + if decide (p.1.2.length = mG p.1.1) &&
          decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2) then (encQ p).length + tFn p.1
          else (encQ p).length) := by
      refine (hTc.add (hId_pb.add (hId_pb.add (.const 1)))).mono fun p => ?_
      by_cases hc : (decide (p.1.2.length = mG p.1.1) &&
          decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have ht : tFn p.1 ≤ 2 ^ (cG * (mG p.1.1 + 1)) := (hG_bound p.1.1 p.1.2 hc.1).1
        have := hpow_le p hc.2; have := hP_le_enc p; omega
      · rw [ite_eq_right hc]; omega
    have hspace_pb : PolyBounded (fun p => (encQ p).length)
        (fun p => Sc p + if decide (p.1.2.length = mG p.1.1) &&
          decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2)
          then (encQ p).length + (tFn p.1 + sFn p.1)
          else (encQ p).length) := by
      refine (hSc.add (hId_pb.add (hId_pb.add (hId_pb.add (.const 2))))).mono fun p => ?_
      by_cases hc : (decide (p.1.2.length = mG p.1.1) &&
          decide (cG * (mG p.1.1 + 1) ≤ Nat.log 2 p.2)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have ht : tFn p.1 ≤ 2 ^ (cG * (mG p.1.1 + 1)) := (hG_bound p.1.1 p.1.2 hc.1).1
        have hs' : sFn p.1 ≤ 2 ^ (cG * (mG p.1.1 + 1)) := (hG_bound p.1.1 p.1.2 hc.1).2
        have := hpow_le p hc.2; have := hP_le_enc p; omega
      · rw [ite_eq_right hc]; omega
    exact hiteO.computableInPolyTime htime_pb hspace_pb
  -- Padded poly-time search `gPad (x, P)`
  let gPad (p : List Bool × ℕ) : List Bool :=
    if p.1.length < 10 then
      if smallB.any fun y => decide (y = p.1) then a₁ else a₀
    else
      let T := TFn p.1.length
      let m := min (mG T) (Nat.log 2 p.2)
      let cands := BitString.enumList m
      let good := cands.filter fun s =>
        decide (p.1.length < (f (encPair encBits encBits
          (p.1, (evalGPad ((T, s), p.2)).take (p.1.length ^ q)))).length)
      let s0 := good.getD 0 []
      f (encPair encBits encBits (p.1, (evalGPad ((T, s0), p.2)).take (p.1.length ^ q)))
  have hTFn_poly : ComputableInPolyTime TFn encUnary encUnary := by
    have hq_u : ComputableInPolyTime (fun n : ℕ => n ^ q) encUnary encUnary := unary_pow q
    have harg := unary_add' (unary_add' (unary_add' (unary_mul' (const 2) id') (const 1)) hq_u)
      (const 1)
    have hrhs := unary_add' (unary_mul' (const cl) (harg.trans (unary_pow dl))) (const 8)
    simpa only [TFn, Nat.max_def] using ite_decide (unary_le' hq_u hrhs) hrhs hq_u
  have hgPad_poly : ComputableInPolyTime gPad (encPair encBits encUnary) encBits := by
    let encP := encPair encBits encUnary
    have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encP encBits :=
      fst encBits encUnary
    have hP : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encP encUnary :=
      snd encBits encUnary
    have hxlen := hx.trans length_bits
    have hsmall_cond := unary_lt' hxlen (const 10)
    have hsmall_dec : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide ((smallB.any fun y => decide (y = p.1)) = true))
        encP encBool :=
      (hx.trans (computableInPolyTime_mem_constList smallB)).of_enc_eq fun p =>
        congrArg encBool (by cases smallB.any fun y => decide (y = p.1) <;> rfl)
    have hsmall_branch :=
      ite_decide hsmall_dec (const (encOut := encBits) a₁) (const (encOut := encBits) a₀)
    have hT_u := hxlen.trans hTFn_poly
    have hT_bin := hT_u.trans unary_to_binary
    have hmG_x := hT_bin.trans hmG_poly
    have hlogP := hP.trans unary_log_two
    have hm := (hmG_x.prod hlogP).trans unary_min
    have hpow_m : PolyBounded (fun p : List Bool × ℕ => (encP p).length)
        (fun p => 2 ^ min (mG (TFn p.1.length)) (Nat.log 2 p.2)) := by
      refine (hP.polyBounded.add (.const 1)).mono fun p => ?_
      calc 2 ^ min (mG (TFn p.1.length)) (Nat.log 2 p.2)
          ≤ 2 ^ Nat.log 2 p.2 := Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
        _ ≤ p.2 + 1 := by
            rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
            · simp [h0]
            · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
    have hcands := bitsEnumList_of_polyBounded hm hpow_m
    have hstep_f : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool =>
          f (encPair encBits encBits
            (r.1.1, (evalGPad ((TFn r.1.1.length, r.2), r.1.2)).take (r.1.1.length ^ q))))
        (encPair encP encBits) encBits := by
      let encR := encPair encP encBits
      have hr1 : ComputableInPolyTime (fun r : (List Bool × ℕ) × List Bool => r.1) encR encP :=
        fst encP encBits
      have hs : ComputableInPolyTime (fun r : (List Bool × ℕ) × List Bool => r.2) encR encBits :=
        snd encP encBits
      have hrx := hr1.trans hx
      have hrP := hr1.trans hP
      have hrT := hr1.trans hT_bin
      have hGval := (((hrT.prod hs).prod hrP).trans hevalGPad_poly)
      have htake := bitsTakeWithInput hGval ((hrx.trans length_bits).trans (unary_pow q))
      exact ((hrx.prod htake).trans
        (ComputableInPolyTime.of_eq (encIn := encPair encBits encBits) (encOut := encBits)
          fun _ => rfl)).trans hf_poly
    let testFn (p : List Bool × ℕ) (s : List Bool) : Bool :=
      decide (p.1.length < (f (encPair encBits encBits
        (p.1, (evalGPad ((TFn p.1.length, s), p.2)).take (p.1.length ^ q)))).length)
    have htest : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool => testFn r.1 r.2)
        (encPair encP encBits) encBool :=
      unary_lt' (((fst encP encBits).trans hx).trans length_bits) (hstep_f.trans length_bits)
    have hgood := filterWithInput (test := testFn) hcands htest
    have hs0 := listGetDWithInput hgood (const 0) []
    have hlarge := (id'.prod hs0).trans hstep_f
    exact (ite_decide hsmall_cond hsmall_branch hlarge).of_enc_eq fun _ => rfl
  -- Instantiate padding exponent `ν x = (cG + 2) * (mG (TFn x.length) + 1)`
  let ν (x : List Bool) : ℕ := (cG + 2) * (mG (TFn x.length) + 1)
  have hν_poly : ComputableInPolyTime ν encBits encUnary :=
    unary_mul' (const (cG + 2))
      (unary_add' (((length_bits.trans hTFn_poly).trans unary_to_binary).trans hmG_poly) (const 1))
  let g (x : List Bool) : List Bool := gPad (x, 2 ^ ν x)
  -- Step 6: Verify `QPComputableFn g`, `PolyBoundedFn g`, `LengthIncreasing g`, and reduction
  obtain ⟨Cp, Dp, hgO⟩ := hgPad_poly.exists_computableInO_pad hν_poly
  have hlogT_bound : ∃ A : ℕ, ∀ n : ℕ,
      Nat.log 2 (TFn n + 2) + 1 ≤ A * Nat.log 2 (n + 2) := by
    let CT : ℕ := cl * 4 ^ dl + 12
    let DT : ℕ := q * dl + q + 2
    have hTFn_le (n : ℕ) : TFn n + 2 ≤ CT * (n + 2) ^ DT := by
      have h1 : n ^ q ≤ (n + 2) ^ DT :=
        (Nat.pow_le_pow_left (by omega) q).trans
          (Nat.pow_le_pow_right (by omega) (by dsimp [DT]; omega))
      have h2 : 2 * n + 1 + n ^ q + 1 ≤ 4 * (n + 2) ^ q := by
        have hnq : n ^ q ≤ (n + 2) ^ q := Nat.pow_le_pow_left (by omega) q
        have hn2 : n + 2 ≤ (n + 2) ^ q := Nat.le_self_pow (by omega) (n + 2)
        omega
      have h3 : cl * (2 * n + 1 + n ^ q + 1) ^ dl + 8 ≤ (cl * 4 ^ dl + 8) * (n + 2) ^ DT := by
        have hp : (2 * n + 1 + n ^ q + 1) ^ dl ≤ 4 ^ dl * (n + 2) ^ (q * dl) := by
          calc (2 * n + 1 + n ^ q + 1) ^ dl ≤ (4 * (n + 2) ^ q) ^ dl := Nat.pow_le_pow_left h2 dl
            _ = 4 ^ dl * (n + 2) ^ (q * dl) := by rw [mul_pow, ← pow_mul]
        have hp2 : (n + 2) ^ (q * dl) ≤ (n + 2) ^ DT :=
          Nat.pow_le_pow_right (by omega) (by dsimp [DT]; omega)
        have h1_le : 1 ≤ (n + 2) ^ DT := Nat.one_le_pow _ _ (by omega)
        calc cl * (2 * n + 1 + n ^ q + 1) ^ dl + 8
            ≤ cl * (4 ^ dl * (n + 2) ^ DT) + 8 * (n + 2) ^ DT := by
              have := Nat.mul_le_mul_left cl (hp.trans (Nat.mul_le_mul_left _ hp2))
              omega
          _ = (cl * 4 ^ dl + 8) * (n + 2) ^ DT := by ring
      have h1_le : 1 ≤ (n + 2) ^ DT := Nat.one_le_pow _ _ (by omega)
      have hmax : TFn n ≤ (cl * 4 ^ dl + 8) * (n + 2) ^ DT :=
        max_le (h1.trans (Nat.le_mul_of_pos_left _ (by omega))) h3
      dsimp only [CT]
      have hring : (cl * 4 ^ dl + 12) * (n + 2) ^ DT =
          (cl * 4 ^ dl + 8) * (n + 2) ^ DT + 4 * (n + 2) ^ DT := by ring
      omega
    refine ⟨Nat.log 2 (CT + 2) + 2 * DT + 4, fun n => ?_⟩
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
    have hCT : CT ≤ 2 ^ (Nat.log 2 (CT + 2) + 1) :=
      (by omega : CT ≤ CT + 2).trans (Nat.lt_pow_succ_log_self one_lt_two _).le
    have hn2 : n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
    have hpow : TFn n + 2 ≤ 2 ^ (Nat.log 2 (CT + 2) + 1 + DT * (Nat.log 2 (n + 2) + 1)) := by
      calc TFn n + 2 ≤ CT * (n + 2) ^ DT := hTFn_le n
        _ ≤ 2 ^ (Nat.log 2 (CT + 2) + 1) * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ DT :=
            Nat.mul_le_mul hCT (Nat.pow_le_pow_left hn2 DT)
        _ = 2 ^ (Nat.log 2 (CT + 2) + 1 + DT * (Nat.log 2 (n + 2) + 1)) := by
            rw [← pow_mul, mul_comm (Nat.log 2 (n + 2) + 1), ← pow_add]
    have hlog_le : Nat.log 2 (TFn n + 2) ≤
        Nat.log 2 (CT + 2) + 1 + DT * (Nat.log 2 (n + 2) + 1) :=
      (Nat.log_mono_right hpow).trans_eq (Nat.log_pow one_lt_two _)
    nlinarith
  obtain ⟨A_log, hA_log⟩ := hlogT_bound
  have hg_qp : QPComputableFn g := by
    let E_exp : ℕ := Dp * (cG + 2) * (A_log ^ kG + 1) + 2 * Dp + 4
    let K₀ : ℕ := 2 ^ (E_exp * E_exp ^ kG)
    have hbound_all (x : List Bool) :
        Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp ≤
          (Cp * K₀ + 1) * 2 ^ (Nat.log 2 (x.length + 2)) ^ (kG + 1) := by
      set L := Nat.log 2 (x.length + 2)
      have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
      have hL_pow1 : 1 ≤ L ^ kG := Nat.one_le_pow _ _ hL1
      have hν_le : ν x ≤ (cG + 2) * (A_log ^ kG + 1) * L ^ kG := by
        have hm_le : mG (TFn x.length) ≤ A_log ^ kG * L ^ kG := by
          dsimp only [mG]
          calc (Nat.log 2 (TFn x.length + 2) + 1) ^ kG ≤ (A_log * L) ^ kG :=
                Nat.pow_le_pow_left (hA_log x.length) kG
            _ = A_log ^ kG * L ^ kG := mul_pow _ _ _
        dsimp only [ν]
        calc (cG + 2) * (mG (TFn x.length) + 1)
            ≤ (cG + 2) * (A_log ^ kG * L ^ kG + L ^ kG) := Nat.mul_le_mul_left _ (by omega)
          _ = (cG + 2) * (A_log ^ kG + 1) * L ^ kG := by ring
      have hx1 : (x.length + 1) ^ Dp ≤ 2 ^ (2 * Dp * L) := by
        have h1 : x.length + 1 ≤ 2 ^ (L + 1) :=
          (by omega : x.length + 1 ≤ x.length + 2).trans (Nat.lt_pow_succ_log_self one_lt_two _).le
        calc (x.length + 1) ^ Dp ≤ (2 ^ (L + 1)) ^ Dp := Nat.pow_le_pow_left h1 Dp
          _ = 2 ^ (Dp * (L + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (2 * Dp * L) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have hL_le_Lk : L ≤ L ^ kG := Nat.le_self_pow hkG_pos.ne' L
      have hexp_tot : Dp * ν x + 2 * Dp * L ≤ E_exp * L ^ kG := by
        have h1 : Dp * ν x ≤ Dp * ((cG + 2) * (A_log ^ kG + 1) * L ^ kG) :=
          Nat.mul_le_mul_left Dp hν_le
        have h2 : 2 * Dp * L ≤ 2 * Dp * L ^ kG := Nat.mul_le_mul_left _ hL_le_Lk
        dsimp only [E_exp]
        have hring : (Dp * (cG + 2) * (A_log ^ kG + 1) + 2 * Dp + 4) * L ^ kG =
            Dp * ((cG + 2) * (A_log ^ kG + 1) * L ^ kG) + 2 * Dp * L ^ kG + 4 * L ^ kG := by ring
        omega
      have hcomb : 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp ≤ 2 ^ (E_exp * L ^ kG) := by
        calc 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp
            ≤ 2 ^ (Dp * ν x) * 2 ^ (2 * Dp * L) := Nat.mul_le_mul_left _ hx1
          _ = 2 ^ (Dp * ν x + 2 * Dp * L) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (E_exp * L ^ kG) := Nat.pow_le_pow_right (by norm_num) hexp_tot
      by_cases hL : E_exp ≤ L
      · have hexp2 : E_exp * L ^ kG ≤ L ^ (kG + 1) := by
          rw [pow_succ, mul_comm E_exp]
          exact Nat.mul_le_mul_left (L ^ kG) hL
        have hK0_1 : 1 ≤ K₀ := Nat.one_le_two_pow
        have hCp : Cp ≤ Cp * K₀ + 1 := by
          have : Cp ≤ Cp * K₀ := Nat.le_mul_of_pos_right Cp hK0_1
          omega
        calc Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp
            = Cp * (2 ^ (Dp * ν x) * (x.length + 1) ^ Dp) := mul_assoc _ _ _
          _ ≤ Cp * 2 ^ (E_exp * L ^ kG) := Nat.mul_le_mul_left Cp hcomb
          _ ≤ Cp * 2 ^ L ^ (kG + 1) :=
              Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (by norm_num) hexp2)
          _ ≤ (Cp * K₀ + 1) * 2 ^ L ^ (kG + 1) := Nat.mul_le_mul_right _ hCp
      · have hle_K0 : 2 ^ (E_exp * L ^ kG) ≤ K₀ :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left E_exp (Nat.pow_le_pow_left (by omega) kG))
        have h1_pow : 1 ≤ 2 ^ L ^ (kG + 1) := Nat.one_le_two_pow
        calc Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp
            = Cp * (2 ^ (Dp * ν x) * (x.length + 1) ^ Dp) := mul_assoc _ _ _
          _ ≤ Cp * K₀ := Nat.mul_le_mul_left Cp (hcomb.trans hle_K0)
          _ ≤ (Cp * K₀ + 1) * 2 ^ L ^ (kG + 1) := by
              have : Cp * K₀ ≤ Cp * K₀ + 1 := Nat.le_succ _
              exact this.trans (Nat.le_mul_of_pos_right _ h1_pow)
    obtain ⟨Cg, hts_g, _⟩ := hgO
    have hts_qp : ComputableInTimeAndSpace g encBits encBits
        (fun x => (Cg * (Cp * K₀ + 1)) * 2 ^ (Nat.log 2 (x.length + 2)) ^ (kG + 1) + Cg)
        (fun x => Cg * (Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp + 1)) :=
      hts_g.mono (fun x => by
        have h1 := hbound_all x
        have hmul := Nat.mul_le_mul_left Cg h1
        have hring : Cg * ((Cp * K₀ + 1) * 2 ^ (Nat.log 2 (x.length + 2)) ^ (kG + 1)) =
            (Cg * (Cp * K₀ + 1)) * 2 ^ (Nat.log 2 (x.length + 2)) ^ (kG + 1) :=
          (mul_assoc _ _ _).symm
        have hdist : Cg * (Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp + 1) =
            Cg * (Cp * 2 ^ (Dp * ν x) * (x.length + 1) ^ Dp) + Cg := by ring
        simp only [encBits_apply]
        omega) (fun _ => le_rfl)
    obtain ⟨c_sp, hlin_g⟩ := hts_qp.exists_space_linear
    refine ⟨kG + 1, mem_FTIME.2 ⟨Cg * (Cp * K₀ + 1), Cg,
      fun n => c_sp * ((Cg * (Cp * K₀ + 1)) * 2 ^ (Nat.log 2 (n + 2)) ^ (kG + 1) + Cg) + c_sp,
      hlin_g⟩⟩
  -- Helper: evaluate `g x` cleanly for `10 ≤ x.length`
  have hg_large (x : List Bool) (hx10 : 10 ≤ x.length) :
      ∃ s0 : List Bool, s0.length = mG (TFn x.length) ∧
        g x = f (encPair encBits encBits (x, (G (TFn x.length) s0).take (x.length ^ q))) ∧
        x.length < (g x).length := by
    set T := TFn x.length
    set P := 2 ^ ν x
    have hlogP : Nat.log 2 P = ν x := Nat.log_pow one_lt_two _
    have hm_eq : min (mG T) (Nat.log 2 P) = mG T := by
      rw [hlogP]; exact Nat.min_eq_left (by dsimp [ν]; nlinarith)
    have hevalG_eq (s : List Bool) (hsl : s.length = mG T) :
        evalGPad ((T, s), P) = G T s := by
      dsimp only [evalGPad]
      have h1 : decide (s.length = mG T) = true := decide_eq_true hsl
      have h2 : decide (cG * (mG T + 1) ≤ Nat.log 2 P) = true := by
        rw [hlogP]; exact decide_eq_true (by dsimp [ν]; nlinarith)
      simp [h1, h2]
    let good := (BitString.enumList (mG T)).filter fun s =>
      decide (x.length < (f (encPair encBits encBits
        (x, (evalGPad ((T, s), P)).take (x.length ^ q)))).length)
    obtain ⟨sw, hsw⟩ := hex_good_seed x hx10
    have hsw_mem : List.ofFn sw ∈ good := by
      rw [List.mem_filter]
      refine ⟨BitString.mem_enumList.2 List.length_ofFn, ?_⟩
      rw [hevalG_eq (List.ofFn sw) List.length_ofFn]
      exact decide_eq_true hsw
    have hgood_ne : good ≠ [] := fun h => by rw [h] at hsw_mem; cases hsw_mem
    rcases hfl : good with _ | ⟨s0, tl⟩
    · exact (hgood_ne hfl).elim
    · have hs0_mem : s0 ∈ good := by rw [hfl]; simp
      have hs0_len : s0.length = mG T := BitString.mem_enumList.1 (List.mem_filter.1 hs0_mem).1
      have hs0_ok : x.length <
          (f (encPair encBits encBits (x, (evalGPad ((T, s0), P)).take (x.length ^ q)))).length :=
        of_decide_eq_true (List.mem_filter.1 hs0_mem).2
      rw [hevalG_eq s0 hs0_len] at hs0_ok
      have hg_eq : g x =
          f (encPair encBits encBits (x, (G T s0).take (x.length ^ q))) := by
        dsimp only [g, gPad]
        rw [ite_eq_right (by omega : ¬ x.length < 10)]
        change f (encPair encBits encBits
          (x, (evalGPad ((T, ((BitString.enumList (min (mG T) (Nat.log 2 P))).filter fun s =>
            decide (x.length < (f (encPair encBits encBits
              (x, (evalGPad ((T, s), P)).take (x.length ^ q)))).length)).getD 0 []), P)).take
            (x.length ^ q))) = _
        rw [hm_eq]
        change f (encPair encBits encBits
          (x, (evalGPad ((T, good.getD 0 []), P)).take (x.length ^ q))) = _
        rw [hfl, List.getD_cons_zero, hevalG_eq s0 hs0_len]
      exact ⟨s0, hs0_len, hg_eq, hg_eq ▸ hs0_ok⟩
  have hg_pb : PolyBoundedFn g := by
    let pOut : Polynomial ℕ :=
      Polynomial.C (max a₁.length a₀.length + cf * 4 ^ df) *
        (Polynomial.X + Polynomial.C 1) ^ (q * df) +
      Polynomial.C (max a₁.length a₀.length)
    refine ⟨pOut, fun x => ?_⟩
    simp only [pOut, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx10 : x.length < 10
    · have hsmall : g x = a₁ ∨ g x = a₀ := by
        dsimp only [g, gPad]
        rw [ite_eq_left hx10]
        split_ifs <;> simp
      rcases hsmall with h | h <;> rw [h] <;> omega
    · obtain ⟨s0, _, hg_eq, _⟩ := hg_large x (by omega)
      rw [hg_eq]
      have h1 := hlen_f (encPair encBits encBits (x, (G (TFn x.length) s0).take (x.length ^ q)))
      have harg : (encPair encBits encBits
          (x, (G (TFn x.length) s0).take (x.length ^ q))).length + 1 ≤
          4 * (x.length + 1) ^ q := by
        simp only [length_encPair, encBits_apply]
        have ht : ((G (TFn x.length) s0).take (x.length ^ q)).length ≤ x.length ^ q :=
          List.length_take_le _ _
        have hxq : x.length ^ q ≤ (x.length + 1) ^ q := Nat.pow_le_pow_left (by omega) q
        have hx1 : x.length + 1 ≤ (x.length + 1) ^ q := Nat.le_self_pow (by omega) (x.length + 1)
        omega
      have h2 : cf * ((encPair encBits encBits
            (x, (G (TFn x.length) s0).take (x.length ^ q))).length + 1) ^ df ≤
          cf * 4 ^ df * (x.length + 1) ^ (q * df) := by
        calc cf * ((encPair encBits encBits
              (x, (G (TFn x.length) s0).take (x.length ^ q))).length + 1) ^ df
            ≤ cf * (4 * (x.length + 1) ^ q) ^ df :=
          Nat.mul_le_mul_left cf (Nat.pow_le_pow_left harg df)
          _ = cf * 4 ^ df * (x.length + 1) ^ (q * df) := by rw [mul_pow, ← pow_mul, mul_assoc]
      have h3 : cf * 4 ^ df ≤ max a₁.length a₀.length + cf * 4 ^ df := Nat.le_add_left _ _
      exact h1.trans (h2.trans ((Nat.mul_le_mul_right _ h3).trans (Nat.le_add_right _ _)))
  have hg_li : LengthIncreasing g := by
    intro x
    by_cases hx10 : x.length < 10
    · dsimp only [g, gPad]
      rw [ite_eq_left hx10]
      split_ifs <;> omega
    · exact (hg_large x (by omega)).choose_spec.2.2
  have hg_red : ∀ x : List Bool, x ∈ B ↔ g x ∈ A := by
    intro x
    by_cases hx10 : x.length < 10
    · have hsmall_iff : (smallB.any fun y => decide (y = x)) = true ↔ x ∈ B := by
        simp only [smallB, List.any_eq_true, decide_eq_true_eq, List.mem_filter, List.mem_flatMap,
          List.mem_range, BitString.mem_enumList]
        constructor
        · rintro ⟨y, ⟨_, hyB⟩, rfl⟩; exact hyB
        · intro hxB; exact ⟨x, ⟨⟨x.length, hx10, rfl⟩, hxB⟩, rfl⟩
      dsimp only [g, gPad]
      rw [ite_eq_left hx10]
      by_cases hcond : (smallB.any fun y => decide (y = x)) = true
      · rw [ite_eq_left hcond]; simp [hsmall_iff.1 hcond, ha₁A]
      · rw [ite_eq_right hcond]
        have hxnotB : x ∉ B := fun h => hcond (hsmall_iff.2 h)
        simp [hxnotB, ha₀A]
    · obtain ⟨s0, hs0_len, hg_eq, _⟩ := hg_large x (by omega)
      rw [hg_eq, ← hf_red]
      have htake_len : ((G (TFn x.length) s0).take (x.length ^ q)).length = x.length ^ q :=
        List.length_take_of_le (by rw [hG_len _ _ hs0_len]; exact hTFn_ge_q x.length)
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · intro hxB
        exact ⟨x, (G (TFn x.length) s0).take (x.length ^ q), rfl, hxB, htake_len⟩
      · rintro ⟨x', y', heq, hx'B, _⟩
        have hxeq := congrArg Prod.fst ((encPair encBits encBits).injective heq)
        dsimp only at hxeq
        exact hxeq.symm ▸ hx'B
  exact ⟨g, hg_qp, hg_pb, hg_li, hg_red⟩

/-- **Theorem `\label{TMthm}`** (`tm.tex:17-21`):
If there exists a `2 ^ (n ^ ε)`-secure one-way permutation (`0 < ε`) and
`(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, then there exists a language in `NP` that is polynomial-time
Turing complete (in fact `2-tt`-complete) for `NP` but not polynomial-time many-one complete for
`NP`. -/
theorem theorem_TMthm {π : List Bool → List Bool} {ε : ℝ}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π)
    (hHyp : ∃ H ∈ NEEE ∩ coNEEE, H ∉ EEELog) :
    ∃ A : Set (List Bool),
      NPTuringComplete encBits A ∧
      PolyTimeKTruthTableReducible 2 encBits encBits satBits A ∧
      ¬ NPComplete encBits A := by
  obtain ⟨A, hA_turing, hA_2tt, hA_not_qpli⟩ := lemma_3_5 hHyp
  exact ⟨A, hA_turing, hA_2tt, fun hA_m => hA_not_qpli (lemma_one_way_qp_li hε hπ hA_m)⟩

end Papers.arxiv_1001_0117
