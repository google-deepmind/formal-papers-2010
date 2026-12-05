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

public import Papers.arxiv_1001_4987.APReduction
public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.Relations
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.SimEq
import Papers.arxiv_1001_4987.SimEqOrNand
import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.PropSix
import Papers.arxiv_1001_4987.Trichotomy
import Papers.arxiv_1001_4987.BISBlowup
import Papers.arxiv_1001_4987.UnboundedIM
import Papers.arxiv_1001_4987.UnboundedComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-degree complexity reductions (Propositions 13–14)

This module proves **Proposition 13** (`prop:im-bis`, `dyer.tex:932-937`) and **Proposition 14**
(`prop:HIS-to-ORconj`, `dyer.tex:941-944`), providing the `#BIS`-equivalence for non-affine
`IM-conj` languages and the `#w-HIS_d ≤_AP #CSP_d(Γ ∪ Γ_pin)` lower bound for `OR-conj` and
`NAND-conj` languages at degree bound `d ≥ 3`.

## Main results

* `Papers.arxiv_1001_4987.hasPolyBitLength_numWHISd`
* `Papers.arxiv_1001_4987.prop_im_bis` (Proposition 13)
* `Papers.arxiv_1001_4987.prop_HIS_to_ORconj_lang`, `prop_HIS_to_ORconj` (Proposition 14)
-/

public section

namespace Papers.arxiv_1001_4987


private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Bit-length bound and polynomial-time validity for `#w-HIS_d` -/

/-- `#w-HIS_d` has polynomial bit length (bounded by `H.numVars + 1`). -/
theorem hasPolyBitLength_numWHISd (w d : ℕ) :
    HasPolyBitLength encHypergraph (numWHISd w d) := by
  classical
  refine ⟨fun H => H.numVars + 1,
    ComputableInPolyTime.unary_add'
      (encHypergraph_numVars_polyTime (ComputableInPolyTime.id' (encIn := encHypergraph)))
      (.const 1),
    fun H => ?_⟩
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have hle : numWHISd w d H ≤ 2 ^ H.numVars := by
    by_cases hv : H.Valid w d
    · rw [numWHISd_of_valid hv]
      calc ((Finset.range H.numVars).powerset.filter fun S => H.IsIndep S).card
          ≤ (Finset.range H.numVars).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ H.numVars := by simp [Finset.card_powerset]
    · rw [numWHISd_of_not_valid hv]
      exact Nat.zero_le _
  have hlt : 2 ^ H.numVars < 2 ^ (H.numVars + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos H.numVars; omega
  exact lt_of_le_of_lt hle hlt

private def binaryEqBool (a b : ℕ) : Bool := decide (a ≤ b) && decide (b ≤ a)

private theorem binaryEqBool_eq_decide (a b : ℕ) : binaryEqBool a b = decide (a = b) := by
  unfold binaryEqBool
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem computableInPolyTime_binaryEq {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool :=
  ((ComputableInPolyTime.binary_le' hf hg).bool_and'
    (ComputableInPolyTime.binary_le' hg hf)).of_enc_eq fun x => by
      congr 1; exact (binaryEqBool_eq_decide (f x) (g x)).symm

private def sameSetBool (a b : List ℕ) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

private theorem sameSetBool_eq_true_iff (a b : List ℕ) :
    sameSetBool a b = true ↔ a.toFinset = b.toFinset := by
  simp only [sameSetBool, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Finset.ext_iff, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩ x; exact ⟨h1 x, h2 x⟩
  · intro h; exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem computableInPolyTime_sameSet {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ} (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => sameSetBool (f x) (g x)) enc encBool := by
  have h1 : ComputableInPolyTime (fun x => (f x).all fun u => (g x).contains u) enc encBool :=
    ComputableInPolyTime.allWithInput hf
      (ComputableInPolyTime.contains (hg.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat))
  have h2 : ComputableInPolyTime (fun x => (g x).all fun u => (f x).contains u) enc encBool :=
    ComputableInPolyTime.allWithInput hg
      (ComputableInPolyTime.contains (hf.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat))
  exact h1.bool_and' h2

private def listNodupBool (e : List ℕ) : Bool :=
  (List.range e.length).all fun i =>
    (List.range e.length).all fun j =>
      !decide (i < j) || !decide (e.getD i 0 = e.getD j 0)

private theorem listNodupBool_eq_true_iff (e : List ℕ) : listNodupBool e = true ↔ e.Nodup := by
  simp only [listNodupBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext; dsimp only
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rcases h i hi j hj with hnl | hne
      · exact absurd hlt hnl
      · rw [getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj] at hne
        exact absurd heq hne
    · rfl
    · rcases h j hj i hi with hnl | hne
      · exact absurd hgt hnl
      · rw [getD_eq_getElem' _ _ hj, getD_eq_getElem' _ _ hi] at hne
        exact absurd heq.symm hne
  · intro hinj i hi j hj
    by_cases hlt : i < j
    · right
      rw [getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj]
      intro heq
      have := congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      dsimp only at this
      omega
    · left; exact hlt

private theorem computableInPolyTime_listNodup :
    ComputableInPolyTime listNodupBool (encList encNat) encBool := by
  have hrng : ComputableInPolyTime (fun e : List ℕ => List.range e.length)
      (encList encNat) (encList encNat) :=
    computableInPolyTime_rangeNat.comp (ComputableInPolyTime.length encNat)
  have hinner : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).all fun j =>
        !decide (p.2 < j) || !decide (p.1.getD p.2 0 = p.1.getD j 0))
      (encPair (encList encNat) encNat) encBool := by
    have hrng1 := hrng.comp (ComputableInPolyTime.fst (encList encNat) encNat)
    have hpred : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ =>
          !decide (q.1.2 < q.2) || !decide (q.1.1.getD q.1.2 0 = q.1.1.getD q.2 0))
        (encPair (encPair (encList encNat) encNat) encNat) encBool := by
      have he := (ComputableInPolyTime.fst (encList encNat) encNat).comp
        (ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat)
      have hi := (ComputableInPolyTime.snd (encList encNat) encNat).comp
        (ComputableInPolyTime.fst (encPair (encList encNat) encNat) encNat)
      have hj := ComputableInPolyTime.snd (encPair (encList encNat) encNat) encNat
      have hlt := ComputableInPolyTime.binary_lt' hi hj
      have hgi := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat)
        0 he hi
      have hgj := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat)
        0 he hj
      have heq := computableInPolyTime_binaryEq hgi hgj
      exact (ComputableInPolyTime.bool_not.comp hlt).bool_or'
        (ComputableInPolyTime.bool_not.comp heq)
    exact ComputableInPolyTime.allWithInput hrng1 hpred
  exact ComputableInPolyTime.allWithInput hrng hinner

/-- Deciding `HypergraphInstance.Valid w d` is computable in polynomial time. -/
theorem computableInPolyTime_validHypergraph (w d : ℕ)
    [DecidablePred fun H : HypergraphInstance => H.Valid w d] :
    ComputableInPolyTime (fun H : HypergraphInstance => decide (H.Valid w d))
      encHypergraph encBool := by
  let validCheck (H : HypergraphInstance) : Bool :=
    H.edges.all (fun e =>
      decide (1 ≤ e.length) && decide (e.length ≤ w) && listNodupBool e &&
      e.all (fun v => decide (v < H.numVars))) &&
    ((List.range H.edges.length).all fun i =>
      (List.range H.edges.length).all fun j =>
        !decide (i < j) || !sameSetBool (H.edges.getD i []) (H.edges.getD j [])) &&
    ((List.range H.numVars).all fun v =>
      decide ((H.edges.filter fun e => e.contains v).length ≤ d))
  have hspec : ∀ H : HypergraphInstance, validCheck H = decide (H.Valid w d) := by
    intro H
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, iff_comm]
    simp only [validCheck, HypergraphInstance.valid_iff, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, listNodupBool_eq_true_iff, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun e he => ⟨⟨⟨(h1 e he).1, (h1 e he).2.1⟩, (h1 e he).2.2.1⟩, (h1 e he).2.2.2⟩,
        fun i hi j hj => ?_⟩, fun v hv => ?_⟩
      · by_cases hlt : i < j
        · right
          rw [getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj, Bool.eq_false_iff, ne_eq,
            sameSetBool_eq_true_iff]
          intro heq
          have hnd := (List.nodup_iff_injective_getElem.mp h2)
            (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
            (by simpa using heq)
          have := congrArg Fin.val hnd
          dsimp only at this
          omega
        · left; exact hlt
      · have hc : (H.edges.filter fun e => e.contains v).length =
            H.edges.countP (fun e => decide (v ∈ e)) := by
          rw [List.countP_eq_length_filter]
          exact congrArg List.length (List.filter_congr fun e _ => by simp)
        rw [hc]; exact h3 v
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun e he => ⟨(h1 e he).1.1.1, (h1 e he).1.1.2, (h1 e he).1.2, (h1 e he).2⟩, ?_, ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at heq
        apply Fin.ext; dsimp only
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rcases h2 i hi j hj with hnl | hne
          · exact absurd hlt hnl
          · rw [getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj, Bool.eq_false_iff, ne_eq,
              sameSetBool_eq_true_iff] at hne
            exact absurd heq hne
        · rfl
        · rcases h2 j hj i hi with hnl | hne
          · exact absurd hgt hnl
          · rw [getD_eq_getElem' _ _ hj, getD_eq_getElem' _ _ hi, Bool.eq_false_iff, ne_eq,
              sameSetBool_eq_true_iff] at hne
            exact absurd heq.symm hne
      · intro v
        by_cases hv : v < H.numVars
        · have hc : H.edges.countP (fun e => decide (v ∈ e)) =
              (H.edges.filter fun e => e.contains v).length := by
            rw [List.countP_eq_length_filter]
            exact congrArg List.length (List.filter_congr fun e _ => by simp)
          rw [hc]; exact h3 v hv
        · have h0 : H.edges.countP (fun e => decide (v ∈ e)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he; simp only [decide_eq_true_eq]
            intro hve; exact hv ((h1 e he).2 v hve)
          omega
  have hnV : ComputableInPolyTime (fun H : HypergraphInstance => H.numVars)
      encHypergraph encUnary :=
    encHypergraph_numVars_polyTime .id'
  have hE : ComputableInPolyTime (fun H : HypergraphInstance => H.edges)
      encHypergraph (encList (encList encNat)) := encHypergraph_edges_polyTime .id'
  have hp1 : ComputableInPolyTime
      (fun H : HypergraphInstance => H.edges.all fun e =>
        decide (1 ≤ e.length) && decide (e.length ≤ w) && listNodupBool e &&
        e.all fun v => decide (v < H.numVars)) encHypergraph encBool := by
    have hpred : ComputableInPolyTime
        (fun p : HypergraphInstance × List ℕ =>
          decide (1 ≤ p.2.length) && decide (p.2.length ≤ w) && listNodupBool p.2 &&
          p.2.all fun v => decide (v < p.1.numVars))
        (encPair encHypergraph (encList encNat)) encBool := by
      have he := ComputableInPolyTime.snd encHypergraph (encList encNat)
      have hlen := (ComputableInPolyTime.length encNat).comp he
      have h1 := ComputableInPolyTime.unary_le' (.const 1) hlen
      have h2 := ComputableInPolyTime.unary_le' hlen (.const w)
      have h3 := computableInPolyTime_listNodup.comp he
      have h4 : ComputableInPolyTime
          (fun p : HypergraphInstance × List ℕ => p.2.all fun v => decide (v < p.1.numVars))
          (encPair encHypergraph (encList encNat)) encBool :=
        ComputableInPolyTime.allWithInput he
          (ComputableInPolyTime.binary_lt'
            (ComputableInPolyTime.snd (encPair encHypergraph (encList encNat)) encNat)
            (ComputableInPolyTime.unary_to_binary.comp
              (hnV.comp ((ComputableInPolyTime.fst encHypergraph (encList encNat)).comp
                (ComputableInPolyTime.fst (encPair encHypergraph (encList encNat)) encNat)))))
      exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4
    exact ComputableInPolyTime.allWithInput hE hpred
  have hp2 : ComputableInPolyTime
      (fun H : HypergraphInstance =>
        (List.range H.edges.length).all fun i =>
          (List.range H.edges.length).all fun j =>
            !decide (i < j) || !sameSetBool (H.edges.getD i []) (H.edges.getD j []))
      encHypergraph encBool := by
    have hrE := computableInPolyTime_rangeNat.comp
      ((ComputableInPolyTime.length (encList encNat)).comp hE)
    have hinner : ComputableInPolyTime
        (fun p : HypergraphInstance × ℕ =>
          (List.range p.1.edges.length).all fun j =>
            !decide (p.2 < j) || !sameSetBool (p.1.edges.getD p.2 []) (p.1.edges.getD j []))
        (encPair encHypergraph encNat) encBool := by
      have hrE1 := hrE.comp (ComputableInPolyTime.fst encHypergraph encNat)
      have hpred : ComputableInPolyTime
          (fun q : (HypergraphInstance × ℕ) × ℕ =>
            !decide (q.1.2 < q.2) ||
              !sameSetBool (q.1.1.edges.getD q.1.2 []) (q.1.1.edges.getD q.2 []))
          (encPair (encPair encHypergraph encNat) encNat) encBool := by
        have hH := (ComputableInPolyTime.fst encHypergraph encNat).comp
          (ComputableInPolyTime.fst (encPair encHypergraph encNat) encNat)
        have hi := (ComputableInPolyTime.snd encHypergraph encNat).comp
          (ComputableInPolyTime.fst (encPair encHypergraph encNat) encNat)
        have hj := ComputableInPolyTime.snd (encPair encHypergraph encNat) encNat
        have hlt := ComputableInPolyTime.binary_lt' hi hj
        have hgi := ComputableInPolyTime.listGetD_binary
          (encA := encList encNat) (encL := encList (encList encNat)) [] (hE.comp hH) hi
        have hgj := ComputableInPolyTime.listGetD_binary
          (encA := encList encNat) (encL := encList (encList encNat)) [] (hE.comp hH) hj
        exact (ComputableInPolyTime.bool_not.comp hlt).bool_or'
          (ComputableInPolyTime.bool_not.comp (computableInPolyTime_sameSet hgi hgj))
      exact ComputableInPolyTime.allWithInput hrE1 hpred
    exact ComputableInPolyTime.allWithInput hrE hinner
  have hp3 : ComputableInPolyTime
      (fun H : HypergraphInstance =>
        (List.range H.numVars).all fun v =>
          decide ((H.edges.filter fun e => e.contains v).length ≤ d))
      encHypergraph encBool := by
    have hrV := computableInPolyTime_rangeNat.comp hnV
    have hpred : ComputableInPolyTime
        (fun p : HypergraphInstance × ℕ =>
          decide ((p.1.edges.filter fun e => e.contains p.2).length ≤ d))
        (encPair encHypergraph encNat) encBool := by
      have hE1 := hE.comp (ComputableInPolyTime.fst encHypergraph encNat)
      have hfilt : ComputableInPolyTime
          (fun p : HypergraphInstance × ℕ => p.1.edges.filter fun e => e.contains p.2)
          (encPair encHypergraph encNat) (encList (encList encNat)) :=
        ComputableInPolyTime.filterWithInput hE1
          (ComputableInPolyTime.contains
            (ComputableInPolyTime.snd (encPair encHypergraph encNat) (encList encNat))
            ((ComputableInPolyTime.snd encHypergraph encNat).comp
              (ComputableInPolyTime.fst (encPair encHypergraph encNat) (encList encNat))))
      exact ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.length (encList encNat)).comp hfilt) (.const d)
    exact ComputableInPolyTime.allWithInput hrV hpred
  exact ((hp1.bool_and' hp2).bool_and' hp3).of_enc_eq fun H => by
    congr 1; exact (hspec H).symm

/-! ### Helper reductions for Proposition 13 and Theorem 16 -/

/-- Extending an `IM-conj` language by constant pins `Γ_pin` stays inside `IM-conj`. -/
theorem withPins_isIMConj {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (hIM : ∀ r : Rel, IsIMConj (langRel arity sem r)) :
    ∀ r : WithPins Rel, IsIMConj (langRel (withPinsArity arity) (withPinsSem sem) r)
  | .base r => hIM r
  | .pinZero =>
    Or.inr ⟨{⟨0, by simp⟩}, ∅, ∅, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinZero_singleton, Finset.mem_singleton, forall_eq,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      cases a ⟨0, by simp⟩ <;> simp⟩
  | .pinOne =>
    Or.inr ⟨∅, {⟨0, by simp⟩}, ∅, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinOne_singleton, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
        false_implies, implies_true, true_and, and_true]⟩

/-- Bounded-degree `#CSP_d(Γ ∪ Γ_pin)` AP-reduces trivially to unbounded `#CSP(Γ ∪ Γ_pin)`. -/
theorem numCSPd_withPins_le_AP_numCSP {Rel : Type} (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (d : ℕ) :
    APReducible (encDeclaredCSP (encWithPins encRel)) (encDeclaredCSP (encWithPins encRel))
      (numCSPd d (withPinsArity arity) (withPinsSem sem))
      (numCSP (withPinsArity arity) (withPinsSem sem)) := by
  classical
  let badInst : DeclaredCSP (WithPins Rel) := ⟨0, [⟨.pinZero, []⟩]⟩
  have hbad : ¬ ValidCSP (withPinsArity arity) badInst := fun h => by
    have h0 := h.1 ⟨.pinZero, []⟩ List.mem_cons_self
    simp at h0
  let red (I : DeclaredCSP (WithPins Rel)) : DeclaredCSP (WithPins Rel) :=
    if HasMaxDegree d I.formula then I else badInst
  have hred_poly : ComputableInPolyTime red (encDeclaredCSP (encWithPins encRel))
      (encDeclaredCSP (encWithPins encRel)) := by
    have hdeg := (computableInPolyTime_hasMaxDegree (encWithPins encRel) d).comp
      (encDeclaredCSP_formula_polyTime (encWithPins encRel) .id')
    exact (hdeg.ite' .id' (.const badInst)).of_enc_eq fun I => by
      simp only [red, Function.comp_apply, decide_eq_true_eq]
  refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
    (fun I => ?_)
    (hasPolyBitLength_numCSPd (encWithPins encRel) d (withPinsArity arity) (withPinsSem sem))
  simp only [red, one_mul]
  by_cases hdeg : HasMaxDegree d I.formula
  · simp only [hdeg, ↓reduceIte]
    by_cases hv : ValidCSP (withPinsArity arity) I
    · rw [numCSP_of_valid hv, numCSPd_of_valid ⟨hv, hdeg⟩]
    · rw [numCSP_of_not_valid hv, numCSPd_of_not_valid fun h => hv h.1]
  · simp only [hdeg, ↓reduceIte, numCSP_of_not_valid hbad,
      numCSPd_of_not_valid fun h => hdeg h.2]

/-- Lift a single-relation `BinaryEqGadget` into a full language `(arity, sem)`. -/
private def liftSingle_binaryEqGadget {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (r : Rel)
    (G : BinaryEqGadget (fun _ : Unit => arity r) (singleSem (langRel arity sem r))) :
    BinaryEqGadget arity sem := by
  let liftPin : WithPins Unit → WithPins Rel
    | .base () => .base r
    | .pinZero => .pinZero
    | .pinOne => .pinOne
  let F' : CSP (WithPins Rel) ℕ := G.formula.map fun c => ⟨liftPin c.rel, c.scope⟩
  have hvars : F'.vars = G.formula.vars := by simp [F', CSP.vars, List.flatMap_map]
  have hsem_eq : ∀ xs : List Bool, xs.length = arity r →
      sem r xs = singleSem (langRel arity sem r) () xs := by
    intro xs hlen
    rw [singleSem_of_length _ () hlen]
    simp only [mem_langRel]
    have hof : List.ofFn (fun i : Fin (arity r) => xs[i.val]'(hlen.symm ▸ i.2)) = xs :=
      List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
    rw [hof]; cases sem r xs <;> simp
  have hall_eq : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (∀ x ∈ l, p x = q x) → l.all p = l.all q := by
    intro α l p q h
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  have heval : ∀ σ : ℕ → Bool,
      F'.eval (withPinsSem sem) σ =
        G.formula.eval (withPinsSem (singleSem (langRel arity sem r))) σ := by
    intro σ
    simp only [F', CSP.eval, List.all_map]
    refine hall_eq (α := Constraint (WithPins Unit) ℕ) G.formula _ _ fun c hc => ?_
    have hwf := G.wf c hc
    cases hrel : c.rel with
    | base u =>
      have hlen : (c.scope.map σ).length = arity r := by simpa [hrel] using hwf
      simp only [Function.comp_apply, Constraint.eval, liftPin, withPinsSem_base, hrel]
      exact hsem_eq _ hlen
    | pinZero =>
      simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
      cases c.scope.map σ with | nil => rfl | cons b bs => cases b <;> cases bs <;> rfl
    | pinOne =>
      simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
      cases c.scope.map σ with | nil => rfl | cons b bs => cases b <;> cases bs <;> rfl
  refine ⟨G.auxVars, F', G.mult, G.mult_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0 := G.wf c₀ hc₀
    cases hr : c₀.rel with
    | base u => simpa [liftPin, hr] using h0
    | pinZero => simpa [liftPin, hr] using h0
    | pinOne => simpa [liftPin, hr] using h0
  · rw [hvars]; exact G.vars_lt
  · rw [hvars]; exact G.port0_deg
  · rw [hvars]; exact G.port1_deg
  · rw [hvars]; exact G.aux_deg
  · simpa only [heval] using G.card_00
  · simpa only [heval] using G.card_11
  · intro τ; rw [heval]; exact G.no_10 τ

/-! ### Proposition 13 (`prop:im-bis`, `dyer.tex:932-937`) -/

/-- **Proposition 13** (`prop:im-bis`, `dyer.tex:932-937`): if `Γ ⊆ IM-conj` contains at least one
non-affine relation, then `#CSP_d(Γ ∪ Γ_pin) ≡_AP #BIS` for all `d ≥ 3`. -/
theorem prop_im_bis {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hIM : ∀ r : Rel, IsIMConj (langRel arity sem r))
    (hNotAff : ∃ r₀ : Rel, ¬ IsAffine (langRel arity sem r₀))
    {d : ℕ} (hd : 3 ≤ d) :
    APEquiv (encDeclaredCSP (encWithPins encRel)) encBipartite
      (numCSPd d (withPinsArity arity) (withPinsSem sem)) numBIS := by
  classical
  cases nonempty_fintype Rel
  obtain ⟨r₀, hr₀⟩ := hNotAff
  let _ : Nonempty Rel := ⟨r₀⟩
  have hdecWp : Decoder (encDeclaredCSP (encWithPins encRel)) :=
    declaredCSPDecoder (withPinsDecoder (decoderOfFintype encRel))
  have hdecBase : Decoder (encDeclaredCSP encRel) :=
    declaredCSPDecoder (decoderOfFintype encRel)
  constructor
  · exact APReducible.trans hdecWp (numCSPd_withPins_le_AP_numCSP encRel arity sem d)
      (numCSP_le_AP_numBIS (encWithPins encRel) (withPinsArity arity) (withPinsSem sem)
        (withPins_isIMConj hIM))
  · have himp : PPPReducible rImp (langRel arity sem r₀) :=
      lemma_IMconj_implies (hIM r₀) hr₀
    have hcore : HasPPPEqCore (langRel arity sem r₀) := Or.inr (Or.inr (Or.inl himp))
    obtain ⟨G₀⟩ := hcore.toBinaryEqGadget
    have hsim : DSimulatesEq d arity sem := (liftSingle_binaryEqGadget r₀ G₀).toDSimulatesEq hd
    exact APReducible.trans hdecBase (numBIS_le_AP_numCSP encRel arity sem r₀ (hIM r₀) hr₀)
      (prop_bound_unbound encRel arity sem hsim)

/-! ### Proposition 14 (`prop:HIS-to-ORconj`, `dyer.tex:939-944`) -/

/-- Emit the CSP constraints implementing a single hyper-edge `e` (length `≥ 2`) at index `idx`
using a fixed coordinate-assignment spec `spec : List (ℕ ⊕ Bool)` of length `arity r₀`. -/
private theorem sum_map_le_sum_map {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_map_ite_eq {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (c : ℕ) :
    (l.map fun x => if a = x then c else 0).sum = c := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · simp only [↓reduceIte]
      have h0 : ∀ x ∈ tl, (if a = x then c else 0) = 0 := fun x hx =>
        ite_eq_right_iff.mpr fun heq => absurd (heq ▸ hx) hnot
      rw [List.map_congr_left h0, List.map_const', List.sum_replicate, smul_zero, add_zero]
    · have hne : a ≠ hd := fun heq => hnot (heq ▸ htl)
      simp only [hne, ↓reduceIte, zero_add]
      exact ih hnd' htl

/-- Emit the CSP constraints for one hyperedge `e` at index `idx` using a fixed-length pin spec.
Every slot `numV + idx * ar + k` gets a pin constraint (`.pinZero` for unused `.inl` slots and
`.pinZero`/`.pinOne` for `.inr b` slots) so all auxiliary variables are uniquely fixed. -/
private def emitEdgeBySpec {Rel : Type} (r₀ : Rel) (ar : ℕ) (spec : List (ℕ ⊕ Bool))
    (numV idx : ℕ) (e : List ℕ) : CSP (WithPins Rel) ℕ :=
  let base := numV + idx * ar
  let scope : List ℕ := (spec.zipIdx 0).map fun p =>
    match p.1 with
    | .inl i => e.getD i 0
    | .inr _ => base + p.2
  let pins : CSP (WithPins Rel) ℕ := (spec.zipIdx 0).map fun p =>
    match p.1 with
    | .inl _ => ⟨.pinZero, [base + p.2]⟩
    | .inr b => ⟨if b then .pinOne else .pinZero, [base + p.2]⟩
  ⟨.base r₀, scope⟩ :: pins

private theorem computableInPolyTime_emitEdgeBySpec {Rel α : Type}
    {encRel : Rel ↪ List Bool} {encA : α ↪ List Bool}
    (r₀ : Rel) (ar : ℕ) (spec : List (ℕ ⊕ Bool))
    {fNumV fIdx : α → ℕ} {fEdge : α → List ℕ}
    (hNumV : ComputableInPolyTime fNumV encA encNat)
    (hIdx : ComputableInPolyTime fIdx encA encNat)
    (hEdge : ComputableInPolyTime fEdge encA (encList encNat)) :
    ComputableInPolyTime (fun x => emitEdgeBySpec r₀ ar spec (fNumV x) (fIdx x) (fEdge x))
      encA (encList (encConstraint (encWithPins encRel) encNat)) := by
  have hbase : ComputableInPolyTime (fun x => fNumV x + fIdx x * ar) encA encNat :=
    ComputableInPolyTime.binary_add' hNumV (ComputableInPolyTime.binary_mul' hIdx (.const ar))
  have hscope : ∀ l : List ((ℕ ⊕ Bool) × ℕ),
      ComputableInPolyTime
        (fun x => l.map fun p => match p.1 with
          | .inl i => (fEdge x).getD i 0
          | .inr _ => (fNumV x + fIdx x * ar) + p.2)
        encA (encList encNat) := by
    intro l
    induction l with
    | nil => exact .const []
    | cons p tl ih =>
      rcases p with ⟨entry, k⟩
      cases entry with
      | inl i =>
        exact ComputableInPolyTime.cons'
          (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hEdge (.const i)) ih
      | inr b =>
        exact ComputableInPolyTime.cons'
          (ComputableInPolyTime.binary_add' hbase (.const k)) ih
  have hpins : ∀ l : List ((ℕ ⊕ Bool) × ℕ),
      ComputableInPolyTime
        (fun x => l.map fun p => match p.1 with
          | .inl _ => (⟨.pinZero, [(fNumV x + fIdx x * ar) + p.2]⟩ :
            Constraint (WithPins Rel) ℕ)
          | .inr b => (⟨if b then .pinOne else .pinZero, [(fNumV x + fIdx x * ar) + p.2]⟩ :
            Constraint (WithPins Rel) ℕ))
        encA (encList (encConstraint (encWithPins encRel) encNat)) := by
    intro l
    induction l with
    | nil => exact .const []
    | cons p tl ih =>
      rcases p with ⟨entry, k⟩
      cases entry with
      | inl _ =>
        have hc : ComputableInPolyTime
            (fun x => (⟨.pinZero, [(fNumV x + fIdx x * ar) + k]⟩ :
              Constraint (WithPins Rel) ℕ))
            encA (encConstraint (encWithPins encRel) encNat) :=
          encConstraint_mk_polyTime (.const (WithPins.pinZero : WithPins Rel))
            (ComputableInPolyTime.cons' (ComputableInPolyTime.binary_add' hbase (.const k))
              (.const []))
        exact ComputableInPolyTime.cons' hc ih
      | inr b =>
        have hc : ComputableInPolyTime
            (fun x => (⟨if b then .pinOne else .pinZero, [(fNumV x + fIdx x * ar) + k]⟩ :
              Constraint (WithPins Rel) ℕ))
            encA (encConstraint (encWithPins encRel) encNat) :=
          encConstraint_mk_polyTime
            (.const (if b then (WithPins.pinOne : WithPins Rel) else WithPins.pinZero))
            (ComputableInPolyTime.cons' (ComputableInPolyTime.binary_add' hbase (.const k))
              (.const []))
        exact ComputableInPolyTime.cons' hc ih
  have hmain : ComputableInPolyTime
      (fun x => (⟨.base r₀, (spec.zipIdx 0).map fun p => match p.1 with
        | .inl i => (fEdge x).getD i 0
        | .inr _ => (fNumV x + fIdx x * ar) + p.2⟩ : Constraint (WithPins Rel) ℕ))
      encA (encConstraint (encWithPins encRel) encNat) :=
    encConstraint_mk_polyTime (.const (WithPins.base r₀)) (hscope (spec.zipIdx 0))
  exact ComputableInPolyTime.cons' hmain (hpins (spec.zipIdx 0))

/-- Choose the precomputed edge spec for `j = e.length` by linear scan over `2 ≤ j ≤ w`. -/
private def selectSpec (specs : ℕ → List (ℕ ⊕ Bool)) : ℕ → ℕ → List (ℕ ⊕ Bool)
  | 0, _ => []
  | k + 1, j => if j = k + 1 then specs (k + 1) else selectSpec specs k j

private theorem selectSpec_eq (specs : ℕ → List (ℕ ⊕ Bool)) {w j : ℕ} (hj1 : 1 ≤ j) (hjw : j ≤ w) :
    selectSpec specs w j = specs j := by
  induction w with
  | zero => omega
  | succ k ih =>
    unfold selectSpec
    by_cases h : j = k + 1
    · subst h; simp
    · simp only [h, ↓reduceIte]; exact ih (by omega)

private theorem hisPinningExists {r : ℕ} {R₀ : BoolRel r} (hne : R₀.Nonempty)
    (hON : IsORConj R₀ ∨ IsNANDConj R₀) (useOr : Bool) (huo_iff : useOr = true ↔ IsORConj R₀) :
    ∀ j : ℕ, 2 ≤ j → j ≤ relWidth R₀ →
      ∃ (f : Fin j ↪ Fin r) (Pin0 Pin1 : Finset (Fin r)),
        Disjoint (Finset.univ.image f) (Pin0 ∪ Pin1) ∧ Disjoint Pin0 Pin1 ∧
        (∀ k, k ∈ Finset.univ.image f ∨ k ∈ Pin0 ∨ k ∈ Pin1) ∧
        ∀ a : Fin j → Bool,
          (if useOr then (∃ i : Fin j, a i = true) else (∃ i : Fin j, a i = false)) ↔
            (fun k => if h : ∃ i, f i = k then a (Classical.choose h)
              else if k ∈ Pin1 then true else false) ∈ R₀ := by
  classical
  intro j hj2 hjw
  by_cases hOR : IsORConj R₀
  · have huo : useOr = true := huo_iff.mpr hOR
    obtain ⟨f, P0, P1, hd1, hd2, hcov, hsp⟩ := exists_orConj_orK_pinning hne hOR hj2 hjw
    refine ⟨f, P0, P1, hd1, hd2, hcov, fun a => ?_⟩
    simp only [huo, ↓reduceIte, ← hsp a, mem_rOrK]
    constructor
    · rintro ⟨i, hi⟩ h0; have := congrFun h0 i; simp [hi] at this
    · intro hne0; by_contra hall; push Not at hall
      exact hne0 (funext fun i => Bool.eq_false_iff.mpr (hall i))
  · have hNAND : IsNANDConj R₀ := hON.resolve_left hOR
    have huo : useOr = false := Bool.eq_false_iff.mpr fun h => hOR (huo_iff.mp h)
    have hne' : (bwComp R₀).Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨fun i => !a i, mem_bwComp.mpr (by simpa using ha)⟩
    have hOR' : IsORConj (bwComp R₀) := isORConj_bwComp_iff.mpr hNAND
    have hjw' : j ≤ relWidth (bwComp R₀) := by rwa [relWidth_bwComp (Or.inr hNAND)]
    obtain ⟨f, P0, P1, hd1, hd2, hcov, hsp⟩ := exists_orConj_orK_pinning hne' hOR' hj2 hjw'
    refine ⟨f, P1, P0, by rwa [Finset.union_comm], hd2.symm, fun k => by
      rcases hcov k with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h), fun a => ?_⟩
    simp only [huo, Bool.false_eq_true, ↓reduceIte]
    have hmem := hsp (fun i => !a i)
    rw [mem_bwComp] at hmem
    have heq_fn : (fun k => !(if h : ∃ i, f i = k then !a (Classical.choose h)
        else if k ∈ P1 then true else false)) =
        (fun k => if h : ∃ i, f i = k then a (Classical.choose h)
          else if k ∈ P0 then true else false) := by
      funext k
      by_cases hex : ∃ i, f i = k
      · simp [hex]
      · simp only [hex, ↓reduceDIte]
        rcases hcov k with hkimg | hk0 | hk1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkimg; exact absurd ⟨i, rfl⟩ hex
        · have hk1 : k ∉ P1 := Finset.disjoint_left.mp hd2 hk0; simp [hk0, hk1]
        · have hk0 : k ∉ P0 := Finset.disjoint_right.mp hd2 hk1; simp [hk0, hk1]
    rw [heq_fn] at hmem
    simp only [← hmem, mem_rOrK]
    constructor
    · rintro ⟨i, hi⟩ h0; have := congrFun h0 i; simp [hi] at this
    · intro hne0; by_contra hall; push Not at hall
      exact hne0 (funext fun i => by simp [Bool.eq_true_of_not_eq_false (hall i)])

private def hisEmitEdge {Rel : Type} (r₀ : Rel) (ar : ℕ) (useOr : Bool)
    (specOf : ℕ → List (ℕ ⊕ Bool)) (w numV idx : ℕ) (e : List ℕ) : CSP (WithPins Rel) ℕ :=
  if e.length = 1 then
    ⟨if useOr then .pinOne else .pinZero, [e.getD 0 0]⟩ ::
      (List.range ar).map fun k => ⟨.pinZero, [numV + idx * ar + k]⟩
  else emitEdgeBySpec r₀ ar (selectSpec specOf w e.length) numV idx e

private theorem computableInPolyTime_hisRed {Rel : Type} (encRel : Rel ↪ List Bool) (r₀ : Rel)
    (ar : ℕ) (useOr : Bool) (specOf : ℕ → List (ℕ ⊕ Bool)) (w d : ℕ)
    [DecidablePred (HypergraphInstance.Valid w d)]
    (badInst : DeclaredCSP (WithPins Rel)) :
    ComputableInPolyTime
      (fun H : HypergraphInstance =>
        if H.Valid w d then
          ⟨H.numVars + H.edges.length * ar,
            (List.range H.edges.length).flatMap fun idx =>
              hisEmitEdge r₀ ar useOr specOf w H.numVars idx (H.edges.getD idx [])⟩
        else badInst)
      encHypergraph (encDeclaredCSP (encWithPins encRel)) := by
  classical
  have hval := computableInPolyTime_validHypergraph w d
  have hnV : ComputableInPolyTime (fun H : HypergraphInstance => H.numVars)
      encHypergraph encUnary := encHypergraph_numVars_polyTime .id'
  have hE : ComputableInPolyTime (fun H : HypergraphInstance => H.edges)
      encHypergraph (encList (encList encNat)) := encHypergraph_edges_polyTime .id'
  have hElen := (ComputableInPolyTime.length (encList encNat)).comp hE
  have hnumVars : ComputableInPolyTime
      (fun H : HypergraphInstance => H.numVars + H.edges.length * ar)
      encHypergraph encUnary :=
    ComputableInPolyTime.unary_add' hnV (ComputableInPolyTime.unary_mul' hElen (.const ar))
  have hNVp := ComputableInPolyTime.unary_to_binary.comp
    (hnV.comp (ComputableInPolyTime.fst encHypergraph encNat))
  have hIdxp := ComputableInPolyTime.snd encHypergraph encNat
  have hEp := ComputableInPolyTime.listGetD_binary
    (encA := encList encNat) (encL := encList (encList encNat)) []
    (hE.comp (ComputableInPolyTime.fst encHypergraph encNat)) hIdxp
  have hLenp := (ComputableInPolyTime.length encNat).comp hEp
  have hemit_sel : ∀ m : ℕ, ComputableInPolyTime
      (fun p : HypergraphInstance × ℕ =>
        emitEdgeBySpec r₀ ar (selectSpec specOf m (p.1.edges.getD p.2 []).length)
          p.1.numVars p.2 (p.1.edges.getD p.2 []))
      (encPair encHypergraph encNat)
      (encList (encConstraint (encWithPins encRel) encNat)) := by
    intro m
    induction m with
    | zero => exact computableInPolyTime_emitEdgeBySpec r₀ ar [] hNVp hIdxp hEp
    | succ k ih =>
      have hcond := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp hLenp) (.const (k + 1))
      have hbranch := computableInPolyTime_emitEdgeBySpec (encRel := encRel) r₀ ar
        (specOf (k + 1)) hNVp hIdxp hEp
      exact (hcond.ite' hbranch ih).of_enc_eq fun p => by
        simp only [Function.comp_apply, selectSpec, decide_eq_true_eq]
        split_ifs <;> rfl
  have hEq1 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_to_binary.comp hLenp) (.const 1)
  have hbasep : ComputableInPolyTime
      (fun p : HypergraphInstance × ℕ => p.1.numVars + p.2 * ar)
      (encPair encHypergraph encNat) encNat :=
    ComputableInPolyTime.binary_add' hNVp (ComputableInPolyTime.binary_mul' hIdxp (.const ar))
  have hDummyPins : ∀ l : List ℕ, ComputableInPolyTime
      (fun p : HypergraphInstance × ℕ =>
        l.map fun k => (⟨.pinZero, [p.1.numVars + p.2 * ar + k]⟩ : Constraint (WithPins Rel) ℕ))
      (encPair encHypergraph encNat)
      (encList (encConstraint (encWithPins encRel) encNat)) := by
    intro l
    induction l with
    | nil => exact .const []
    | cons k tl ih =>
      exact ComputableInPolyTime.cons'
        (encConstraint_mk_polyTime (.const (WithPins.pinZero : WithPins Rel))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.binary_add' hbasep (.const k)) (.const []))) ih
  have hSingle : ComputableInPolyTime
      (fun p : HypergraphInstance × ℕ =>
        (⟨if useOr then .pinOne else .pinZero,
          [(p.1.edges.getD p.2 []).getD 0 0]⟩ : Constraint (WithPins Rel) ℕ) ::
        (List.range ar).map fun k =>
          (⟨.pinZero, [p.1.numVars + p.2 * ar + k]⟩ : Constraint (WithPins Rel) ℕ))
      (encPair encHypergraph encNat)
      (encList (encConstraint (encWithPins encRel) encNat)) :=
    ComputableInPolyTime.cons'
      (encConstraint_mk_polyTime
        (.const (if useOr then (WithPins.pinOne : WithPins Rel) else WithPins.pinZero))
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.listGetD_binary
            (encA := encNat) (encL := encList encNat) 0 hEp (.const 0)) (.const [])))
      (hDummyPins (List.range ar))
  have hemit_poly : ComputableInPolyTime
      (fun p : HypergraphInstance × ℕ =>
        hisEmitEdge r₀ ar useOr specOf w p.1.numVars p.2 (p.1.edges.getD p.2 []))
      (encPair encHypergraph encNat)
      (encList (encConstraint (encWithPins encRel) encNat)) :=
    (hEq1.ite' hSingle (hemit_sel w)).of_enc_eq fun p => by
      simp only [hisEmitEdge, Function.comp_apply, decide_eq_true_eq]
  have hcs : ComputableInPolyTime
      (fun H : HypergraphInstance =>
        (List.range H.edges.length).flatMap fun idx =>
          hisEmitEdge r₀ ar useOr specOf w H.numVars idx (H.edges.getD idx []))
      encHypergraph (encList (encConstraint (encWithPins encRel) encNat)) :=
    ComputableInPolyTime.flatMapWithInput (computableInPolyTime_rangeNat.comp hElen) hemit_poly
  exact (hval.ite' (encDeclaredCSP_mk_polyTime (encWithPins encRel) hnumVars hcs)
    (.const badInst)).of_enc_eq fun H => by simp only [decide_eq_true_eq]

private theorem hisRed_valid_and_count {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r₀ : Rel) (useOr : Bool)
    (specOf : ℕ → List (ℕ ⊕ Bool)) {w d : ℕ} (hd : 2 ≤ d)
    (H : HypergraphInstance) (hv : H.Valid w d)
    (hedge_props : ∀ idx (hidx : idx < H.edges.length),
      let ar := arity r₀
      let M := H.numVars + H.edges.length * ar
      let e := H.edges[idx]
      let F := hisEmitEdge r₀ ar useOr specOf w H.numVars idx e
      F.WellFormed (withPinsArity arity) ∧ (∀ v ∈ F.vars, v < M) ∧
      (∀ v < H.numVars, F.vars.count v ≤ if v ∈ e then 1 else 0) ∧
      (∀ idx' < H.edges.length, ∀ k < ar,
        F.vars.count (H.numVars + idx' * ar + k) ≤ if idx' = idx then 2 else 0) ∧
      (∀ σ : ℕ → Bool, F.eval (withPinsSem sem) σ = true ↔
        (∀ k < ar, σ (H.numVars + idx * ar + k) =
          match (if e.length = 1 then [] else specOf e.length).getD k (.inl 0) with
          | .inl _ => false | .inr b => b) ∧
        (if useOr then ∃ v ∈ e, σ v = true else ∃ v ∈ e, σ v = false))) :
    numCSPd d (withPinsArity arity) (withPinsSem sem)
      ⟨H.numVars + H.edges.length * arity r₀,
        (List.range H.edges.length).flatMap fun idx =>
          hisEmitEdge r₀ (arity r₀) useOr specOf w H.numVars idx (H.edges.getD idx [])⟩ =
      numWHISd w d H := by
  classical
  let ar := arity r₀
  set M := H.numVars + H.edges.length * ar
  let emitEdge := hisEmitEdge r₀ ar useOr specOf w
  set cs := (List.range H.edges.length).flatMap fun idx =>
    emitEdge H.numVars idx (H.edges.getD idx [])
  have hidxk_lt : ∀ {idx k}, idx < H.edges.length → k < ar → H.numVars + idx * ar + k < M :=
    fun {idx k} hidx hk => by
      have : idx * ar + k < H.edges.length * ar := by
        calc idx * ar + k < idx * ar + ar := by omega
          _ = (idx + 1) * ar := by ring
          _ ≤ H.edges.length * ar := Nat.mul_le_mul_right ar (by omega)
      omega
  have hvalid_csp : ValidCSPd (withPinsArity arity) d ⟨M, cs⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨idx, hidx, hce⟩ := List.mem_flatMap.mp hc
      have hidx' := List.mem_range.mp hidx
      rw [getD_eq_getElem' _ _ hidx'] at hce
      exact (hedge_props idx hidx').1 c hce
    · intro v hv'
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv'
      obtain ⟨idx, hidx, hce⟩ := List.mem_flatMap.mp hc
      have hidx' := List.mem_range.mp hidx
      rw [getD_eq_getElem' _ _ hidx'] at hce
      exact (hedge_props idx hidx').2.1 v (List.mem_flatMap.mpr ⟨c, hce, hvc⟩)
    · intro v
      have hcnt_flat : ∀ (l : List ℕ) (g : ℕ → CSP (WithPins Rel) ℕ),
          (CSP.vars (l.flatMap g)).count v = (l.map fun i => (g i).vars.count v).sum := by
        intro l g; induction l with
        | nil => simp [CSP.vars]
        | cons a tl ih =>
          rw [List.flatMap_cons, CSP.vars, List.flatMap_append, List.count_append,
            List.map_cons, List.sum_cons]
          change (g a).vars.count v + (CSP.vars (tl.flatMap g)).count v = _; rw [ih]
      rw [hcnt_flat]
      by_cases hvlt : v < H.numVars
      · calc ((List.range H.edges.length).map fun idx =>
              (emitEdge H.numVars idx (H.edges.getD idx [])).vars.count v).sum
            ≤ ((List.range H.edges.length).map fun idx =>
                if v ∈ H.edges.getD idx [] then 1 else 0).sum := by
              refine sum_map_le_sum_map fun idx hidx => ?_
              have hidx' := List.mem_range.mp hidx
              rw [getD_eq_getElem' _ _ hidx']
              exact (hedge_props idx hidx').2.2.1 v hvlt
          _ = H.edges.countP (fun e => decide (v ∈ e)) := by
              have hsum_eq : ∀ l : List (List ℕ), ((List.range l.length).map fun idx =>
                  if v ∈ l.getD idx [] then 1 else 0).sum = l.countP (fun e => decide (v ∈ e)) := by
                intro l; induction l with
                | nil => simp
                | cons e es ih =>
                  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
                    List.map_map, List.countP_cons]
                  simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, ih]
                  by_cases h : v ∈ e <;> simp [h, add_comm]
              exact hsum_eq H.edges
          _ ≤ d := hv.2.2 v
      · by_cases hvM : v < M
        · have har_pos : 0 < ar := by
            by_contra h0; have har0 : ar = 0 := by omega
            rw [show M = H.numVars by simp [M, har0]] at hvM; exact hvlt hvM
          set idx₀ := (v - H.numVars) / ar
          set k₀ := (v - H.numVars) % ar
          have hidx₀ : idx₀ < H.edges.length := (Nat.div_lt_iff_lt_mul har_pos).mpr (by omega)
          have hk₀ : k₀ < ar := Nat.mod_lt _ har_pos
          have hv_eq : v = H.numVars + idx₀ * ar + k₀ := by
            have hdm := Nat.div_add_mod (v - H.numVars) ar
            change ar * idx₀ + k₀ = v - H.numVars at hdm; rw [Nat.mul_comm] at hdm; omega
          calc ((List.range H.edges.length).map fun idx =>
                (emitEdge H.numVars idx (H.edges.getD idx [])).vars.count v).sum
              ≤ ((List.range H.edges.length).map fun idx => if idx₀ = idx then 2 else 0).sum := by
                refine sum_map_le_sum_map fun idx hidx => ?_
                have hidx' := List.mem_range.mp hidx
                rw [getD_eq_getElem' _ _ hidx', hv_eq]
                exact (hedge_props idx hidx').2.2.2.1 idx₀ hidx₀ k₀ hk₀
            _ = 2 := sum_map_ite_eq List.nodup_range (List.mem_range.mpr hidx₀) 2
            _ ≤ d := hd
        · have h0 : ∀ idx ∈ List.range H.edges.length,
              (emitEdge H.numVars idx (H.edges.getD idx [])).vars.count v = 0 := by
            intro idx hidx; have hidx' := List.mem_range.mp hidx
            rw [getD_eq_getElem' _ _ hidx', List.count_eq_zero]
            intro hmem; exact hvM ((hedge_props idx hidx').2.1 v hmem)
          rw [List.map_congr_left h0, List.map_const', List.sum_replicate, smul_zero]
          exact Nat.zero_le d
  rw [numCSPd_of_valid hvalid_csp, numWHISd_of_valid hv, modelCountOn_range_eq_fin_card]
  let dummyVal (idx k : ℕ) : Bool :=
    let e := H.edges.getD idx []
    match (if e.length = 1 then [] else specOf e.length).getD k (.inl 0) with
    | .inl _ => false | .inr b => b
  have hcs_eval_iff : ∀ σ : Fin M → Bool,
      CSP.eval (withPinsSem sem) (fun v => if h : v < M then σ ⟨v, h⟩ else false) cs = true ↔
      (∀ idx (hidx : idx < H.edges.length) k (hk : k < ar),
        σ ⟨H.numVars + idx * ar + k, hidxk_lt hidx hk⟩ = dummyVal idx k) ∧
      (∀ e ∈ H.edges,
        if useOr then ∃ v ∈ e, (if h : v < M then σ ⟨v, h⟩ else false) = true
        else ∃ v ∈ e, (if h : v < M then σ ⟨v, h⟩ else false) = false) := by
    intro σ
    let σ' : ℕ → Bool := fun v => if h : v < M then σ ⟨v, h⟩ else false
    have hflat : CSP.eval (withPinsSem sem) σ' cs = true ↔
        ∀ idx (hidx : idx < H.edges.length),
          (emitEdge H.numVars idx H.edges[idx]).eval (withPinsSem sem) σ' = true := by
      rw [CSP.eval, List.all_eq_true]
      constructor
      · intro hall idx hidx; rw [CSP.eval, List.all_eq_true]; intro c hc
        exact hall c (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx,
          by rwa [getD_eq_getElem' _ _ hidx]⟩)
      · intro hall c hc
        obtain ⟨idx, hidx, hce⟩ := List.mem_flatMap.mp hc
        have hidx' := List.mem_range.mp hidx; rw [getD_eq_getElem' _ _ hidx'] at hce
        exact (List.all_eq_true.mp (hall idx hidx')) c hce
    rw [hflat]
    constructor
    · intro hall
      refine ⟨fun idx hidx k hk => ?_, fun e he => ?_⟩
      · have h1 := ((hedge_props idx hidx).2.2.2.2 σ').mp (hall idx hidx)
        dsimp only [dummyVal]; rw [getD_eq_getElem' _ _ hidx]
        simpa [σ', ar, hidxk_lt hidx hk] using h1.1 k hk
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        exact (((hedge_props idx hidx).2.2.2.2 σ').mp (hall idx hidx)).2
    · rintro ⟨hdum, hedg⟩ idx hidx
      refine ((hedge_props idx hidx).2.2.2.2 σ').mpr ⟨fun k hk => ?_,
        hedg _ (List.getElem_mem hidx)⟩
      have hd' := hdum idx hidx k hk
      dsimp only [dummyVal] at hd'; rw [getD_eq_getElem' _ _ hidx] at hd'
      simpa [σ', ar, hidxk_lt hidx hk] using hd'
  let toSig (S : Finset ℕ) : Fin M → Bool := fun v =>
    if v.val < H.numVars then if useOr then !decide (v.val ∈ S) else decide (v.val ∈ S)
    else dummyVal ((v.val - H.numVars) / ar) ((v.val - H.numVars) % ar)
  refine (Finset.card_bij (fun S _ => toSig S) ?_ ?_ ?_).symm
  · intro S hS
    obtain ⟨hSsub, hSind⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hSsub; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hcs_eval_iff (toSig S)).mpr ⟨fun idx hidx k hk => ?_,
      fun e he => ?_⟩⟩
    · have hge : ¬ (H.numVars + idx * ar + k < H.numVars) := by omega
      have har_pos : 0 < ar := by omega
      have hdiv : (H.numVars + idx * ar + k - H.numVars) / ar = idx := by
        rw [show H.numVars + idx * ar + k - H.numVars = idx * ar + k by omega,
          Nat.mul_comm, Nat.mul_add_div har_pos, Nat.div_eq_of_lt hk, add_zero]
      have hmod : (H.numVars + idx * ar + k - H.numVars) % ar = k := by
        rw [show H.numVars + idx * ar + k - H.numVars = idx * ar + k by omega,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp [toSig, hge, hdiv, hmod]
    · obtain ⟨v, hv_mem, hvnotS⟩ := Finset.not_subset.mp (hSind.2 e he)
      have hve : v ∈ e := List.mem_toFinset.mp hv_mem
      have hvlt : v < H.numVars := (hv.1 e he).2.2.2 v hve
      have hvM : v < M := by omega
      cases hu : useOr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨v, hve, by simp [hvM, toSig, hvlt, hu, hvnotS]⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hsub2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext v
    by_cases hvlt : v < H.numVars
    · have h1 := congrFun heq ⟨v, by omega⟩
      simp only [toSig, hvlt, ↓reduceIte] at h1
      cases hu : useOr <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at h1
      · simpa using h1
      · simpa using congrArg Bool.not h1
    · have hn1 : v ∉ S₁ := fun h => hvlt (Finset.mem_range.mp (hsub1 h))
      have hn2 : v ∉ S₂ := fun h => hvlt (Finset.mem_range.mp (hsub2 h))
      simp [hn1, hn2]
  · intro σ hσ
    obtain ⟨hdum, hedg⟩ := (hcs_eval_iff σ).mp (Finset.mem_filter.mp hσ).2
    let S : Finset ℕ := (Finset.range H.numVars).filter fun v =>
      if h : v < M then (if useOr then !(σ ⟨v, h⟩) else σ ⟨v, h⟩) = true else false
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.filter_subset _ _, fun e he hsub => ?_⟩, ?_⟩
    · have he' := hedg e he
      cases hu : useOr <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at he'
      all_goals
        obtain ⟨v, hve, hσv⟩ := he'
        have hvlt : v < H.numVars := (hv.1 e he).2.2.2 v hve
        have hvM : v < M := by omega
        simp only [hvM, ↓reduceDIte] at hσv
        have hvS := hsub (List.mem_toFinset.mpr hve)
        simp [S, hvlt, hvM, hu, hσv] at hvS
    · funext v
      by_cases hvlt : v.val < H.numVars
      · simp only [toSig, hvlt, ↓reduceIte, S, Finset.mem_filter, Finset.mem_range, v.2,
          ↓reduceDIte, true_and]
        cases hu : useOr <;> cases hσv : σ v <;> simp
      · have har_pos : 0 < ar := by
          by_contra h0
          have har0 : ar = 0 := by omega
          have hv2 : v.val < M := v.2
          have hM_eq : M = H.numVars := by simp [M, har0]
          omega
        set idx₀ := (v.val - H.numVars) / ar
        set k₀ := (v.val - H.numVars) % ar
        have hidx₀ : idx₀ < H.edges.length := (Nat.div_lt_iff_lt_mul har_pos).mpr (by omega)
        have hk₀ : k₀ < ar := Nat.mod_lt _ har_pos
        have hv_eq : H.numVars + idx₀ * ar + k₀ = v.val := by
          have hdm := Nat.div_add_mod (v.val - H.numVars) ar
          change ar * idx₀ + k₀ = v.val - H.numVars at hdm; rw [Nat.mul_comm] at hdm; omega
        have hd' := hdum idx₀ hidx₀ k₀ hk₀
        simp only [toSig, hvlt, ↓reduceIte]
        rw [← hd']; congr 1; exact Fin.ext hv_eq

/-- **Proposition 14 (language form)** (`prop:HIS-to-ORconj`, `dyer.tex:939-944`): if `Γ` contains
an `OR-conj` or `NAND-conj` relation `r₀` of width `w`, then `#w-HIS_d ≤_AP #CSP_d(Γ ∪ Γ_pin)`
for all `d ≥ 2`. -/
theorem prop_HIS_to_ORconj_lang {Rel : Type}
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r₀ : Rel) (hON : IsORConj (langRel arity sem r₀) ∨ IsNANDConj (langRel arity sem r₀))
    {d : ℕ} (hd : 2 ≤ d) :
    APReducible encHypergraph (encDeclaredCSP (encWithPins encRel))
      (numWHISd (relWidth (langRel arity sem r₀)) d)
      (numCSPd d (withPinsArity arity) (withPinsSem sem)) := by
  classical
  set R₀ := langRel arity sem r₀
  set w := relWidth R₀
  by_cases hw0 : w = 0
  · -- Width `0`: every valid `0`-hypergraph has no edges, so `#0-HIS_d ∈ FP`.
    have hFP : numWHISd w d ∈ FP encHypergraph := by
      have hpoly : ComputableInPolyTime
          (fun H : HypergraphInstance => if H.Valid 0 d then 2 ^ H.numVars else 0)
          encHypergraph encNat :=
        ((computableInPolyTime_validHypergraph 0 d).ite'
          (computableInPolyTime_pow2.comp (encHypergraph_numVars_polyTime .id'))
          (.const 0)).of_enc_eq fun H => by simp
      refine hpoly.of_enc_eq fun H => ?_
      rw [hw0]
      by_cases hv : H.Valid 0 d
      · simp only [hv, ↓reduceIte, numWHISd_of_valid hv]
        have hemp : H.edges = [] := by
          cases he : H.edges with
          | nil => rfl
          | cons e es =>
            have h1 := hv.1 e (he ▸ List.mem_cons_self)
            omega
        have hfilt : ((Finset.range H.numVars).powerset.filter fun S => H.IsIndep S) =
            (Finset.range H.numVars).powerset := by
          ext S; simp [HypergraphInstance.isIndep_iff, hemp, Finset.mem_powerset]
        rw [hfilt, Finset.card_powerset, Finset.card_range]
      · simp only [hv, ↓reduceIte, numWHISd_of_not_valid hv]
    exact APReducible.of_mem_FP hFP
  · have hne : R₀.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hw0 (by simpa [w, hemp] using (relWidth_empty (r := arity r₀)))
    have hw2 : 2 ≤ w := (relWidth_eq_zero_or_two_le' hne hON).resolve_left hw0
    let useOr : Bool := decide (IsORConj R₀)
    have hspec_exists := hisPinningExists hne hON useOr (by simp [useOr])
    let specOf (j : ℕ) : List (ℕ ⊕ Bool) :=
      if h : 2 ≤ j ∧ j ≤ w then
        let hEx := hspec_exists j h.1 h.2
        let f := Classical.choose hEx
        let hEx1 := Classical.choose_spec hEx
        let _P0 := Classical.choose hEx1
        let hEx2 := Classical.choose_spec hEx1
        let P1 := Classical.choose hEx2
        List.ofFn fun k : Fin (arity r₀) =>
          if hex : ∃ i : Fin j, f i = k then Sum.inl (Classical.choose hex).val
          else Sum.inr (decide (k ∈ P1))
      else []
    have hspec_len : ∀ j, 2 ≤ j → j ≤ w → (specOf j).length = arity r₀ := by
      intro j hj2 hjw; simp [specOf, hj2, hjw]
    let badInst : DeclaredCSP (WithPins Rel) := ⟨0, [⟨.pinZero, []⟩]⟩
    have hbad : ¬ ValidCSPd (withPinsArity arity) d badInst := fun h => by
      have h0 := h.1.1 ⟨.pinZero, []⟩ List.mem_cons_self
      simp at h0
    let emitEdge := hisEmitEdge r₀ (arity r₀) useOr specOf w
    let red (H : HypergraphInstance) : DeclaredCSP (WithPins Rel) :=
      if H.Valid w d then
        ⟨H.numVars + H.edges.length * arity r₀,
          (List.range H.edges.length).flatMap fun idx =>
            emitEdge H.numVars idx (H.edges.getD idx [])⟩
      else badInst
    have hred_poly : ComputableInPolyTime red encHypergraph
        (encDeclaredCSP (encWithPins encRel)) :=
      computableInPolyTime_hisRed encRel r₀ (arity r₀) useOr specOf w d badInst
    refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
      (fun H => ?_) (hasPolyBitLength_numWHISd w d)
    simp only [red, one_mul]
    by_cases hv : H.Valid w d
    · simp only [hv, ↓reduceIte]
      let ar := arity r₀
      set M := H.numVars + H.edges.length * ar
      set cs := (List.range H.edges.length).flatMap fun idx =>
        emitEdge H.numVars idx (H.edges.getD idx [])
      -- Per-edge characterization: well-formedness, variable bounds, degree counts, and semantics.
      have hedge_props : ∀ idx (hidx : idx < H.edges.length),
          let e := H.edges[idx]
          let F := emitEdge H.numVars idx e
          F.WellFormed (withPinsArity arity) ∧
          (∀ v ∈ F.vars, v < M) ∧
          (∀ v < H.numVars, F.vars.count v ≤ if v ∈ e then 1 else 0) ∧
          (∀ idx' < H.edges.length, ∀ k < ar,
            F.vars.count (H.numVars + idx' * ar + k) ≤ if idx' = idx then 2 else 0) ∧
          (∀ σ : ℕ → Bool,
            F.eval (withPinsSem sem) σ = true ↔
              (∀ k < ar,
                σ (H.numVars + idx * ar + k) =
                  match (if e.length = 1 then [] else specOf e.length).getD k (.inl 0) with
                  | .inl _ => false
                  | .inr b => b) ∧
              (if useOr then ∃ v ∈ e, σ v = true else ∃ v ∈ e, σ v = false)) := by
        intro idx hidx e F
        have he_mem : e ∈ H.edges := List.getElem_mem hidx
        obtain ⟨he1, hew, he_nd, he_lt⟩ := hv.1 e he_mem
        set base := H.numVars + idx * ar
        have hbase_lt : ∀ k < ar, base + k < M := fun k hk => by
          have : idx * ar + k < H.edges.length * ar := by
            calc idx * ar + k < idx * ar + ar := by omega
              _ = (idx + 1) * ar := by ring
              _ ≤ H.edges.length * ar := Nat.mul_le_mul_right ar (by omega)
          omega
        by_cases hlen1 : e.length = 1
        · have hF_eq : F = ⟨if useOr then .pinOne else .pinZero, [e.getD 0 0]⟩ ::
              (List.range ar).map fun k => ⟨.pinZero, [base + k]⟩ := by
            simp [F, emitEdge, hisEmitEdge, hlen1, ar, base]
          have hv0_eq : e.getD 0 0 = e[0]'(by omega) := by
            rw [getD_eq_getElem' _ _ (by omega)]
          have hv0_mem : e[0]'(by omega) ∈ e := List.getElem_mem (by omega)
          have hv0_lt : e[0]'(by omega) < H.numVars := he_lt _ hv0_mem
          have hFvars : F.vars = e[0]'(by omega) :: (List.range ar).map fun k => base + k := by
            rw [hF_eq]
            simp only [CSP.vars, List.flatMap_cons, hv0_eq, List.singleton_append, List.flatMap_map]
            congr 1
            induction (List.range ar) with
            | nil => rfl
            | cons a tl ih => simp [ih]
          refine ⟨?_, ?_, ?_, ?_, fun σ => ?_⟩
          · intro c hc; rw [hF_eq, List.mem_cons] at hc
            rcases hc with rfl | hcm
            · cases useOr <;> simp
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcm; simp
          · intro v hv'; rw [hFvars, List.mem_cons] at hv'
            rcases hv' with rfl | hvm
            · omega
            · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hvm
              exact hbase_lt k (List.mem_range.mp hk)
          · intro v hvlt; rw [hFvars, List.count_cons]
            have hcnt_tl : ((List.range ar).map fun k => base + k).count v = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; omega
            rw [hcnt_tl, zero_add]
            by_cases hve : v = e[0]'(by omega)
            · rw [hve]; simp [hv0_mem]
            · simp only [beq_eq_false_iff_ne.mpr (Ne.symm hve), Bool.false_eq_true, ↓reduceIte]
              exact Nat.zero_le _
          · intro idx' hidx' k hk; rw [hFvars, List.count_cons]
            set target := H.numVars + idx' * ar + k
            have hne0 : e[0]'(by omega) ≠ target := by omega
            simp only [beq_eq_false_iff_ne.mpr hne0, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hnd_r : ((List.range ar).map fun k' => base + k').Nodup :=
              List.nodup_range.map fun a b h => by omega
            by_cases heq_idx : idx' = idx
            · subst heq_idx; simp only [↓reduceIte]
              exact (List.nodup_iff_count_le_one.mp hnd_r target).trans (by omega)
            · simp only [heq_idx, ↓reduceIte, Nat.le_zero]
              rw [List.count_eq_zero]; intro hm
              obtain ⟨k', hk', hk'eq⟩ := List.mem_map.mp hm
              have hk'lt := List.mem_range.mp hk'
              have hdiv1 : (idx * ar + k') / ar = idx := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk'lt, add_zero]
              have hdiv2 : (idx' * ar + k) / ar = idx' := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
              have heq_sub : idx * ar + k' = idx' * ar + k := by omega
              exact heq_idx (by rw [← hdiv2, ← heq_sub, hdiv1])
          · simp only [hF_eq, hlen1, ↓reduceIte, List.getD_nil, CSP.eval, List.all_cons,
              Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range, Constraint.eval,
              hv0_eq]
            have he_sing : ∀ v, v ∈ e ↔ v = e[0]'(by omega) := fun v => by
              rw [List.mem_iff_getElem]
              constructor
              · rintro ⟨i, hi, rfl⟩; obtain rfl : i = 0 := (by omega); rfl
              · rintro rfl; exact ⟨0, by omega, rfl⟩
            have hpins : (∀ x, (∃ k < ar,
                (⟨.pinZero, [base + k]⟩ : Constraint (WithPins Rel) ℕ) = x) →
                withPinsSem sem x.rel (List.map σ x.scope) = true) ↔
                ∀ k < ar, σ (base + k) = false := by
              constructor
              · intro h k hk
                have hc := h _ ⟨k, hk, rfl⟩
                simp only [List.map_cons, List.map_nil, withPinsSem_pinZero_singleton] at hc
                cases hσ : σ (base + k) <;> simp [hσ] at hc ⊢
              · rintro h _ ⟨k, hk, rfl⟩
                have hk' := h k hk
                simp [hk']
            rw [hpins, and_comm]
            cases useOr <;> cases hσ0 : σ (e[0]'(by omega)) <;>
              simp [he_sing, base, hσ0]
        · have hj2 : 2 ≤ e.length := by omega
          have hsel : selectSpec specOf w e.length = specOf e.length :=
            selectSpec_eq specOf (by omega) hew
          have hF_eq : F = emitEdgeBySpec r₀ ar (specOf e.length) H.numVars idx e := by
            simp [F, emitEdge, hisEmitEdge, hlen1, hsel, ar]
          set hEx := hspec_exists e.length hj2 hew
          set f : Fin e.length ↪ Fin ar := Classical.choose hEx
          set hEx1 := Classical.choose_spec hEx
          set P0 : Finset (Fin ar) := Classical.choose hEx1
          set hEx2 := Classical.choose_spec hEx1
          set P1 : Finset (Fin ar) := Classical.choose hEx2
          obtain ⟨hdisj_img, hdisj_P, hcov, hf_spec⟩ := Classical.choose_spec hEx2
          have hspec_def : specOf e.length = List.ofFn fun k : Fin ar =>
              if hex : ∃ i : Fin e.length, f i = k then Sum.inl (Classical.choose hex).val
              else Sum.inr (decide (k ∈ P1)) := by
            simp only [specOf, hj2, hew, and_self, ↓reduceDIte]
            rfl
          have hzip_eq : (specOf e.length).zipIdx 0 = List.ofFn fun k : Fin ar =>
              ((if hex : ∃ i : Fin e.length, f i = k then Sum.inl (Classical.choose hex).val
                else Sum.inr (decide (k ∈ P1))), k.val) := by
            refine List.ext_getElem (by simp [hspec_def]) fun k hk1 hk2 => ?_
            simp only [List.getElem_zipIdx, hspec_def, List.getElem_ofFn, Nat.zero_add]
          let entryOf (k : Fin ar) : ℕ ⊕ Bool :=
            if hex : ∃ i : Fin e.length, f i = k then Sum.inl (Classical.choose hex).val
            else Sum.inr (decide (k ∈ P1))
          let scopeFn (k : Fin ar) : ℕ :=
            match entryOf k with
            | .inl i => e.getD i 0
            | .inr _ => base + k.val
          have hscope_eq : ((specOf e.length).zipIdx 0).map (fun p =>
              match p.1 with | .inl i => e.getD i 0 | .inr _ => base + p.2) =
              List.ofFn scopeFn := by
            rw [hzip_eq, List.map_ofFn]; rfl
          have hscope_f : ∀ i : Fin e.length, scopeFn (f i) = e[i.val] := fun i => by
            have hex : ∃ i' : Fin e.length, f i' = f i := ⟨i, rfl⟩
            have hch : Classical.choose hex = i := f.injective (Classical.choose_spec hex)
            simp only [scopeFn, entryOf, hex, ↓reduceDIte, hch, getD_eq_getElem' _ _ i.2]
          have hscope_dummy : ∀ k : Fin ar, (¬ ∃ i, f i = k) → scopeFn k = base + k.val :=
            fun k hn => by simp [scopeFn, entryOf, hn]
          have hpins_vars : CSP.vars (((specOf e.length).zipIdx 0).map fun p =>
              match p.1 with
              | .inl _ => (⟨.pinZero, [base + p.2]⟩ : Constraint (WithPins Rel) ℕ)
              | .inr b => ⟨if b then .pinOne else .pinZero, [base + p.2]⟩) =
              (List.finRange ar).map fun k => base + k.val := by
            rw [hzip_eq, List.map_ofFn, CSP.vars, List.ofFn_eq_map, List.flatMap_map]
            have hstep : ∀ l : List (Fin ar),
                (l.flatMap fun k =>
                  (match entryOf k with
                    | .inl _ => (⟨.pinZero, [base + k.val]⟩ : Constraint (WithPins Rel) ℕ)
                    | .inr b => ⟨if b then .pinOne else .pinZero, [base + k.val]⟩).scope) =
                l.map fun k => base + k.val := by
              intro l
              induction l with
              | nil => simp
              | cons k tl ih =>
                simp only [List.flatMap_cons, List.map_cons, ih]
                cases entryOf k <;> simp
            simpa [entryOf, Function.comp_def] using hstep (List.finRange ar)
          have hFvars : F.vars = List.ofFn scopeFn ++
              (List.finRange ar).map fun k => base + k.val := by
            rw [hF_eq]; simp only [emitEdgeBySpec, CSP.vars, List.flatMap_cons]
            rw [hscope_eq]; exact congrArg (List.ofFn scopeFn ++ ·) hpins_vars
          refine ⟨?_, ?_, ?_, ?_, fun σ => ?_⟩
          · intro c hc
            rw [hF_eq, emitEdgeBySpec, List.mem_cons] at hc
            rcases hc with rfl | hcp
            · rw [hscope_eq]; simp [ar]
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcp
              cases p.1 with
              | inl _ => simp
              | inr b => cases b <;> simp
          · intro v hv'
            rw [hFvars, List.mem_append] at hv'
            rcases hv' with h1 | h2
            · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h1
              by_cases hex : ∃ i, f i = k
              · obtain ⟨i, rfl⟩ := hex
                rw [hscope_f i]; have := he_lt _ (List.getElem_mem i.2); omega
              · rw [hscope_dummy k hex]; exact hbase_lt k.val k.2
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
              exact hbase_lt k.val k.2
          · intro v hvlt
            rw [hFvars, List.count_append]
            have hcnt2 : ((List.finRange ar).map fun k => base + k.val).count v = 0 := by
              rw [List.count_eq_zero]
              intro hm; obtain ⟨k, _, hkv⟩ := List.mem_map.mp hm; omega
            rw [hcnt2, add_zero]
            have hcnt1 : (List.ofFn scopeFn).count v =
                (Finset.univ.filter fun k : Fin ar => scopeFn k = v).card := by
              rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
                List.countP_eq_length_filter,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange ar).filter _)]
              congr 1; ext k; simp
            rw [hcnt1]
            by_cases hve : v ∈ e
            · simp only [hve, ↓reduceIte]
              obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hve
              have hsub : (Finset.univ.filter fun k : Fin ar => scopeFn k = v) ⊆
                  {f ⟨i₀, hi₀_lt⟩} := by
                intro k hk
                have hsk : scopeFn k = v := (Finset.mem_filter.mp hk).2
                by_cases hex : ∃ i, f i = k
                · obtain ⟨i, rfl⟩ := hex
                  rw [hscope_f i] at hsk
                  have hi_eq : i.val = i₀ :=
                    (List.Nodup.getElem_inj_iff he_nd).mp (hsk.trans hi₀_eq.symm)
                  rw [Finset.mem_singleton]; exact congrArg f (Fin.ext hi_eq)
                · rw [hscope_dummy k hex] at hsk; omega
              exact (Finset.card_le_card hsub).trans (by simp)
            · simp only [hve, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
                Finset.filter_eq_empty_iff]
              intro k _ hsk
              by_cases hex : ∃ i, f i = k
              · obtain ⟨i, rfl⟩ := hex
                rw [hscope_f i] at hsk
                exact hve (hsk ▸ List.getElem_mem i.2)
              · rw [hscope_dummy k hex] at hsk; omega
          · intro idx' hidx' k hk
            rw [hFvars, List.count_append]
            set target := H.numVars + idx' * ar + k
            have hcnt_scope : (List.ofFn scopeFn).count target ≤ if idx' = idx then 1 else 0 := by
              have hcnt1 : (List.ofFn scopeFn).count target =
                  (Finset.univ.filter fun k' : Fin ar => scopeFn k' = target).card := by
                rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
                  List.countP_eq_length_filter,
                  ← List.toFinset_card_of_nodup ((List.nodup_finRange ar).filter _)]
                congr 1; ext k'; simp
              rw [hcnt1]
              by_cases heq_idx : idx' = idx
              · subst heq_idx; simp only [↓reduceIte]
                have hsub : (Finset.univ.filter fun k' : Fin ar => scopeFn k' = target) ⊆
                    {⟨k, hk⟩} := by
                  intro k' hk'
                  have hsk := (Finset.mem_filter.mp hk').2
                  by_cases hex : ∃ i, f i = k'
                  · obtain ⟨i, rfl⟩ := hex; rw [hscope_f i] at hsk
                    have := he_lt _ (List.getElem_mem i.2); omega
                  · rw [hscope_dummy k' hex] at hsk
                    have hsk' : k'.val = k := by simpa [target, base] using hsk
                    exact Finset.mem_singleton.mpr (Fin.ext hsk')
                exact (Finset.card_le_card hsub).trans (by simp)
              · simp only [heq_idx, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
                  Finset.filter_eq_empty_iff]
                intro k' _ hsk
                by_cases hex : ∃ i, f i = k'
                · obtain ⟨i, rfl⟩ := hex; rw [hscope_f i] at hsk
                  have := he_lt _ (List.getElem_mem i.2); omega
                · rw [hscope_dummy k' hex] at hsk
                  have hdiv1 : (idx * ar + k'.val) / ar = idx := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k'.2, add_zero]
                  have hdiv2 : (idx' * ar + k) / ar = idx' := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
                  have heq_sub : idx * ar + k'.val = idx' * ar + k := by omega
                  exact heq_idx (by rw [← hdiv2, ← heq_sub, hdiv1])
            have hcnt_pins : ((List.finRange ar).map fun k' => base + k'.val).count target ≤
                if idx' = idx then 1 else 0 := by
              have hnd_p : ((List.finRange ar).map fun k' => base + k'.val).Nodup :=
                (List.nodup_finRange ar).map fun a b h => Fin.ext (by omega)
              by_cases heq_idx : idx' = idx
              · subst heq_idx; simp only [↓reduceIte]
                exact List.nodup_iff_count_le_one.mp hnd_p target
              · simp only [heq_idx, ↓reduceIte, Nat.le_zero]
                rw [List.count_eq_zero]; intro hm
                obtain ⟨k', _, hk'eq⟩ := List.mem_map.mp hm
                have hdiv1 : (idx * ar + k'.val) / ar = idx := by
                  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k'.2, add_zero]
                have hdiv2 : (idx' * ar + k) / ar = idx' := by
                  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
                have heq_sub : idx * ar + k'.val = idx' * ar + k := by omega
                exact heq_idx (by rw [← hdiv2, ← heq_sub, hdiv1])
            split_ifs at hcnt_scope hcnt_pins ⊢ <;> omega
          · simp only [hF_eq, hlen1, ↓reduceIte, emitEdgeBySpec, CSP.eval, List.all_cons,
              Bool.and_eq_true, List.all_eq_true, List.mem_map]
            have hpins_iff : (∀ c, (∃ p ∈ (specOf e.length).zipIdx 0,
                (match p.1 with
                  | .inl _ => (⟨.pinZero, [H.numVars + idx * ar + p.2]⟩ :
                      Constraint (WithPins Rel) ℕ)
                  | .inr b => ⟨if b then .pinOne else .pinZero,
                      [H.numVars + idx * ar + p.2]⟩) = c) →
                c.eval (withPinsSem sem) σ = true) ↔
                ∀ k < ar, σ (base + k) =
                  match (specOf e.length).getD k (.inl 0) with
                  | .inl _ => false
                  | .inr b => b := by
              constructor
              · intro hall k hk
                have hget : (specOf e.length).getD k (.inl 0) = entryOf ⟨k, hk⟩ := by
                  rw [getD_eq_getElem' _ _ (by rw [hspec_len _ hj2 hew]; exact hk)]
                  simp [hspec_def, entryOf]
                rw [hget]
                have hmem : (entryOf ⟨k, hk⟩, k) ∈ (specOf e.length).zipIdx 0 := by
                  rw [hzip_eq, List.mem_ofFn]; exact ⟨⟨k, hk⟩, rfl⟩
                cases he : entryOf ⟨k, hk⟩ with
                | inl _ =>
                  have hc := hall ⟨.pinZero, [base + k]⟩
                    ⟨(entryOf ⟨k, hk⟩, k), hmem, by simp [he, base]⟩
                  simp only [Constraint.eval, List.map_cons, List.map_nil,
                    withPinsSem_pinZero_singleton] at hc
                  cases hσ : σ (base + k) <;> simp [hσ] at hc ⊢
                | inr b =>
                  have hc := hall ⟨if b then .pinOne else .pinZero, [base + k]⟩
                    ⟨(entryOf ⟨k, hk⟩, k), hmem, by simp [he, base]⟩
                  simp only [Constraint.eval, List.map_cons, List.map_nil] at hc
                  cases b <;> cases hσ : σ (base + k) <;> simp [hσ] at hc ⊢
              · rintro hall c ⟨p, hp, rfl⟩
                rw [hzip_eq, List.mem_ofFn] at hp
                obtain ⟨k, rfl⟩ := hp
                have hget : (specOf e.length).getD k.val (.inl 0) = entryOf k := by
                  rw [getD_eq_getElem' _ _ (by rw [hspec_len _ hj2 hew]; exact k.2)]
                  simp [hspec_def, entryOf]
                have hk_sp := hall k.val k.2
                rw [hget] at hk_sp
                cases he : entryOf k with
                | inl _ =>
                  rw [he] at hk_sp; simp only [entryOf, he]
                  simp [Constraint.eval, base, hk_sp]
                | inr b =>
                  rw [he] at hk_sp; simp only [entryOf, he]
                  cases b <;> simp [Constraint.eval, base, hk_sp]
            rw [hpins_iff]
            have hscope_eq' : List.map
                (fun p : (ℕ ⊕ Bool) × ℕ =>
                  match p.1 with
                  | Sum.inl i => e.getD i 0
                  | Sum.inr _ => H.numVars + idx * ar + p.2)
                ((specOf e.length).zipIdx 0) = List.ofFn scopeFn := hscope_eq
            have hcomp_of_pins : (∀ k < ar, σ (base + k) =
                match (specOf e.length).getD k (.inl 0) with
                | .inl _ => false | .inr b => b) →
                (fun k : Fin ar => σ (scopeFn k)) =
                  (fun k : Fin ar => if h : ∃ i, f i = k then σ e[(Classical.choose h).val]
                    else if k ∈ P1 then true else false) := by
              intro hpins; funext k
              by_cases hex : ∃ i, f i = k
              · simp only [hex, ↓reduceDIte]
                have hch : f (Classical.choose hex) = k := Classical.choose_spec hex
                conv_lhs => rw [← hch]
                rw [hscope_f]
              · rw [hscope_dummy k hex]
                have hk_sp := hpins k.val k.2
                have hget : (specOf e.length).getD k.val (.inl 0) = Sum.inr (decide (k ∈ P1)) := by
                  rw [getD_eq_getElem' _ _ (by rw [hspec_len _ hj2 hew]; exact k.2)]
                  simp [hspec_def, hex]
                rw [hget] at hk_sp; simp only [hex, ↓reduceDIte, hk_sp]
                by_cases h1 : k ∈ P1 <;> simp [h1]
            refine ⟨fun ⟨hmain, hpins⟩ => ⟨hpins, ?_⟩, fun ⟨hpins, hclause⟩ => ⟨?_, hpins⟩⟩
            · simp only [Constraint.eval, withPinsSem_base, hscope_eq'] at hmain
              have htup : (fun k : Fin ar => σ (scopeFn k)) ∈ R₀ := by
                rw [mem_langRel]; simpa [List.map_ofFn, Function.comp_def] using hmain
              rw [hcomp_of_pins hpins] at htup
              have hres := (hf_spec fun i : Fin e.length => σ e[i.val]).mpr htup
              cases hu : useOr <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hres ⊢
              · obtain ⟨i, hi⟩ := hres; exact ⟨e[i.val], List.getElem_mem i.2, hi⟩
              · obtain ⟨i, hi⟩ := hres; exact ⟨e[i.val], List.getElem_mem i.2, hi⟩
            · have hres : (if useOr then ∃ i : Fin e.length, σ e[i.val] = true
                  else ∃ i : Fin e.length, σ e[i.val] = false) := by
                cases hu : useOr <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hclause ⊢
                · obtain ⟨v, hv, hσv⟩ := hclause
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
                  exact ⟨⟨i, hi⟩, hσv⟩
                · obtain ⟨v, hv, hσv⟩ := hclause
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
                  exact ⟨⟨i, hi⟩, hσv⟩
              have htup := (hf_spec fun i : Fin e.length => σ e[i.val]).mp hres
              rw [← hcomp_of_pins hpins, mem_langRel] at htup
              simp only [Constraint.eval, withPinsSem_base, hscope_eq']
              simpa [List.map_ofFn, Function.comp_def] using htup
      exact hisRed_valid_and_count arity sem r₀ useOr specOf hd H hv hedge_props
    · simp only [hv, ↓reduceIte, numCSPd_of_not_valid hbad, numWHISd_of_not_valid hv]

/-- **Proposition 14** (`prop:HIS-to-ORconj`, `dyer.tex:939-944`): for any `OR-conj` or
`NAND-conj` relation `R` of width `w` and any `d ≥ 2`, `#w-HIS_d ≤_AP #CSP_d({R} ∪ Γ_pin)`. -/
theorem prop_HIS_to_ORconj {r : ℕ} (R : BoolRel r) (hON : IsORConj R ∨ IsNANDConj R)
    {d : ℕ} (hd : 2 ≤ d) :
    APReducible encHypergraph (encDeclaredCSP (encWithPins encUnit))
      (numWHISd (relWidth R) d)
      (numCSPd d (withPinsArity (fun _ : Unit => r))
        (withPinsSem (singleSem R))) := by
  have hlang : langRel (fun _ : Unit => r) (singleSem R) () = R := langRel_singleSem R ()
  simpa only [hlang] using
    prop_HIS_to_ORconj_lang encUnit (fun _ : Unit => r) (singleSem R) ()
      (by rwa [hlang]) hd

end Papers.arxiv_1001_4987
