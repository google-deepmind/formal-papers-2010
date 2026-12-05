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

public import Papers.arxiv_1001_4987.Defs
public import Papers.arxiv_1001_4987.APReduction
import Papers.arxiv_1001_4987.Relations
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.BISBlowup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-degree `#CSP`: `#IM-conj ≡_AP #BIS` and `#CSP(Γ) ≤_AP #SAT`

This module proves the `#IM-conj` and upper-bound halves of Theorem 12 (`thrm:unbounded`,
Dyer–Goldberg–Jerrum 2007 Theorem 3):

* `ApproxExp.of_add_err_div`: rounding lemma turning `K * c ≤ g ≤ K * c + E` (with
  `E * (16 * p) ≤ K`, `1 ≤ c`) and a `1 / (16 * p)` approximation of `g` into a `1 / p`
  approximation of `c`.
* `numCSP_le_AP_numBIS`: for every finite `IM-conj` language `Γ`, `#CSP(Γ) ≤_AP #BIS`.
* `numBIS_le_AP_numCSP`: for every finite `IM-conj` language `Γ` containing a non-affine relation,
  `#BIS ≤_AP #CSP(Γ)`.

## Main results

* `Papers.arxiv_1001_4987.numCSP_le_AP_numBIS`
* `Papers.arxiv_1001_4987.numBIS_le_AP_numCSP`
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM


private structure IMTab (Rel : Type) where
  arity : Rel → ℕ
  isEmp : Rel → Bool
  P0Tab : Rel → List ℕ
  P1Tab : Rel → List ℕ
  ETab : Rel → List (ℕ × ℕ)

private abbrev IMTab.instPins0 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List ℕ :=
  I.formula.flatMap fun c => (T.P0Tab c.rel).map fun k => c.scope.getD k 0
private abbrev IMTab.instPins1 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List ℕ :=
  I.formula.flatMap fun c => (T.P1Tab c.rel).map fun k => c.scope.getD k 0
private abbrev IMTab.instEdges {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List (ℕ × ℕ) :=
  I.formula.flatMap fun c => (T.ETab c.rel).map fun e => (c.scope.getD e.1 0, c.scope.getD e.2 0)
private abbrev IMTab.init0 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List Bool :=
  (List.range I.numVars).map fun v => (T.instPins0 I).contains v
private abbrev IMTab.init1 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List Bool :=
  (List.range I.numVars).map fun v => (T.instPins1 I).contains v
private abbrev IMTab.forced0 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List Bool :=
  (propStep0 (T.instEdges I))^[I.numVars] (T.init0 I)
private abbrev IMTab.forced1 {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List Bool :=
  (propStep1 (T.instEdges I))^[I.numVars] (T.init1 I)
private abbrev IMTab.hasEmpty {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : Bool :=
  I.formula.any fun c => T.isEmp c.rel
private abbrev IMTab.hasConflict {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : Bool :=
  (List.range I.numVars).any fun v => (T.forced0 I).getD v false && (T.forced1 I).getD v false
private abbrev IMTab.freeVars {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) : List ℕ :=
  (List.range I.numVars).filter fun v => !((T.forced0 I).getD v false || (T.forced1 I).getD v false)
private noncomputable abbrev IMTab.isUnsat {Rel : Type} (T : IMTab Rel) (I : DeclaredCSP Rel) :
    Bool :=
  !(by classical exact decide (ValidCSP T.arity I)) || T.hasEmpty I || T.hasConflict I
private noncomputable abbrev IMTab.directFn {Rel : Type} (T : IMTab Rel)
    (xp : DeclaredCSP Rel × ℕ) : Option ℕ :=
  if T.isUnsat xp.1 then some 0 else if (T.freeVars xp.1).isEmpty then some 1 else none

private theorem IMTab.polyTime_core {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (T : IMTab Rel) :
    ComputableInPolyTime T.instEdges (encDeclaredCSP encRel) (encList (encPair encNat encNat)) ∧
    ComputableInPolyTime T.freeVars (encDeclaredCSP encRel) (encList encNat) ∧
    ComputableInPolyTime T.directFn
      (encPair (encDeclaredCSP encRel) encUnary) (encOption encNat) := by
  cases nonempty_fintype Rel
  let encI := encDeclaredCSP encRel
  let encIn := encPair encI encUnary
  have hformula_poly : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula)
      encI (encCSP encRel encNat) := encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id'
  have hnumVars_poly : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.numVars)
      encI encUnary := encDeclaredCSP_numVars_polyTime encRel ComputableInPolyTime.id'
  have hP0_poly : ComputableInPolyTime T.instPins0 encI (encList encNat) := by
    have hc : ComputableInPolyTime
        (fun c : Constraint Rel ℕ => (T.P0Tab c.rel).map fun k => c.scope.getD k 0)
        (encConstraint encRel encNat) (encList encNat) := by
      have htab : ComputableInPolyTime (fun c : Constraint Rel ℕ => T.P0Tab c.rel)
          (encConstraint encRel encNat) (encList encNat) :=
        (ComputableInPolyTime.of_finite T.P0Tab).comp
          (encConstraint_rel_polyTime ComputableInPolyTime.id')
      have hget : ComputableInPolyTime
          (fun p : Constraint Rel ℕ × ℕ => p.1.scope.getD p.2 0)
          (encPair (encConstraint encRel encNat) encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.mapWithInput htab hget
    exact ComputableInPolyTime.flatMapWithInput hformula_poly
      (hc.comp (ComputableInPolyTime.snd encI _))
  have hP1_poly : ComputableInPolyTime T.instPins1 encI (encList encNat) := by
    have hc : ComputableInPolyTime
        (fun c : Constraint Rel ℕ => (T.P1Tab c.rel).map fun k => c.scope.getD k 0)
        (encConstraint encRel encNat) (encList encNat) := by
      have htab : ComputableInPolyTime (fun c : Constraint Rel ℕ => T.P1Tab c.rel)
          (encConstraint encRel encNat) (encList encNat) :=
        (ComputableInPolyTime.of_finite T.P1Tab).comp
          (encConstraint_rel_polyTime ComputableInPolyTime.id')
      have hget : ComputableInPolyTime
          (fun p : Constraint Rel ℕ × ℕ => p.1.scope.getD p.2 0)
          (encPair (encConstraint encRel encNat) encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.mapWithInput htab hget
    exact ComputableInPolyTime.flatMapWithInput hformula_poly
      (hc.comp (ComputableInPolyTime.snd encI _))
  have hE_poly : ComputableInPolyTime T.instEdges encI (encList (encPair encNat encNat)) := by
    have hc : ComputableInPolyTime
        (fun c : Constraint Rel ℕ => (T.ETab c.rel).map fun e =>
          (c.scope.getD e.1 0, c.scope.getD e.2 0))
        (encConstraint encRel encNat) (encList (encPair encNat encNat)) := by
      have htab : ComputableInPolyTime (fun c : Constraint Rel ℕ => T.ETab c.rel)
          (encConstraint encRel encNat) (encList (encPair encNat encNat)) :=
        (ComputableInPolyTime.of_finite T.ETab).comp
          (encConstraint_rel_polyTime ComputableInPolyTime.id')
      have hget1 : ComputableInPolyTime
          (fun p : Constraint Rel ℕ × (ℕ × ℕ) => p.1.scope.getD p.2.1 0)
          (encPair (encConstraint encRel encNat) (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      have hget2 : ComputableInPolyTime
          (fun p : Constraint Rel ℕ × (ℕ × ℕ) => p.1.scope.getD p.2.2 0)
          (encPair (encConstraint encRel encNat) (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (encConstraint_scope_polyTime (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.mapWithInput htab (hget1.prod hget2)
    exact ComputableInPolyTime.flatMapWithInput hformula_poly
      (hc.comp (ComputableInPolyTime.snd encI _))
  have hrng_poly : ComputableInPolyTime (fun I : DeclaredCSP Rel => List.range I.numVars)
      encI (encList encNat) := computableInPolyTime_rangeNat.comp hnumVars_poly
  have hinit0_poly : ComputableInPolyTime T.init0 encI encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrng_poly
      (ComputableInPolyTime.contains (hP0_poly.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hinit1_poly : ComputableInPolyTime T.init1 encI encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrng_poly
      (ComputableInPolyTime.contains (hP1_poly.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hforced0_poly : ComputableInPolyTime T.forced0 encI encBits :=
    ComputableInPolyTime.iterateWith_of_bounded_growth hE_poly hnumVars_poly hinit0_poly
      computableInPolyTime_propStep0 (growth := fun _ => 0) (.const 0)
      fun _ state => by simp [encBits_apply]
  have hforced1_poly : ComputableInPolyTime T.forced1 encI encBits :=
    ComputableInPolyTime.iterateWith_of_bounded_growth hE_poly hnumVars_poly hinit1_poly
      computableInPolyTime_propStep1 (growth := fun _ => 0) (.const 0)
      fun _ state => by simp [encBits_apply]
  have hhasEmpty_poly : ComputableInPolyTime T.hasEmpty encI encBool :=
    ComputableInPolyTime.anyWithInput hformula_poly
      ((ComputableInPolyTime.of_finite T.isEmp).comp
        (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)))
  have hhasConflict_poly : ComputableInPolyTime T.hasConflict encI encBool :=
    ComputableInPolyTime.anyWithInput hrng_poly
      ((ComputableInPolyTime.listGetD_binary false
          (ComputableInPolyTime.bitsToList.comp
            (hforced0_poly.comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)).bool_and'
        (ComputableInPolyTime.listGetD_binary false
          (ComputableInPolyTime.bitsToList.comp
            (hforced1_poly.comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)))
  have hfreeVars_poly : ComputableInPolyTime T.freeVars encI (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrng_poly
      (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listGetD_binary false
            (ComputableInPolyTime.bitsToList.comp
              (hforced0_poly.comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.snd _ _)).bool_or'
          (ComputableInPolyTime.listGetD_binary false
            (ComputableInPolyTime.bitsToList.comp
              (hforced1_poly.comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.snd _ _))))
  have hisUnsat_poly : ComputableInPolyTime T.isUnsat encI encBool :=
    (((ComputableInPolyTime.bool_not.comp (computableInPolyTime_validCSP encRel T.arity)).bool_or'
      hhasEmpty_poly).bool_or' hhasConflict_poly).of_enc_eq fun _ => rfl
  have hdirect_poly : ComputableInPolyTime T.directFn encIn (encOption encNat) := by
    have h1 := hisUnsat_poly.comp (ComputableInPolyTime.fst encI encUnary)
    have h2 := (ComputableInPolyTime.listIsEmpty' encNat).comp
      (hfreeVars_poly.comp (ComputableInPolyTime.fst encI encUnary))
    exact h1.ite' (.const (some 0)) (h2.ite' (.const (some 1)) (.const none))
  exact ⟨hE_poly, hfreeVars_poly, hdirect_poly⟩

private theorem imQueryInst_poly {Rel : Type} (encRel : Rel ↪ List Bool)
    (instEdges : DeclaredCSP Rel → List (ℕ × ℕ)) (freeVars : DeclaredCSP Rel → List ℕ)
    (hE_poly : ComputableInPolyTime instEdges (encDeclaredCSP encRel)
      (encList (encPair encNat encNat)))
    (hfreeVars_poly : ComputableInPolyTime freeVars (encDeclaredCSP encRel) (encList encNat)) :
    ComputableInPolyTime
      (fun xp : DeclaredCSP Rel × ℕ =>
        let fv := freeVars xp.1
        let n := fv.length
        let M := 2 * (freeVars xp.1).length + 2 * xp.2 + 10
        (⟨n * M, n * M,
          ((List.range n).flatMap fun a => blockEdges M a a) ++
            ((((instEdges xp.1).filter fun e => fv.contains e.1 && fv.contains e.2).map fun e =>
              (fv.idxOf e.1, fv.idxOf e.2)).flatMap fun e => blockEdges M e.1 e.2)⟩ :
          BipartiteGraph))
      (encPair (encDeclaredCSP encRel) encUnary) encBipartite := by
  let encI := encDeclaredCSP encRel
  let encIn := encPair encI encUnary
  have hfv_len : ComputableInPolyTime (fun xp : DeclaredCSP Rel × ℕ => (freeVars xp.1).length)
      encIn encUnary :=
    (ComputableInPolyTime.length encNat).comp
      (hfreeVars_poly.comp (ComputableInPolyTime.fst encI encUnary))
  have hblowM_poly : ComputableInPolyTime
      (fun xp : DeclaredCSP Rel × ℕ => 2 * (freeVars xp.1).length + 2 * xp.2 + 10)
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) hfv_len)
        (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.snd encI encUnary)))
      (.const 10)
  have hfreeEdges_poly : ComputableInPolyTime
      (fun I : DeclaredCSP Rel =>
        ((instEdges I).filter fun e => (freeVars I).contains e.1 &&
          (freeVars I).contains e.2).map fun e => ((freeVars I).idxOf e.1, (freeVars I).idxOf e.2))
      encI (encList (encPair encNat encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun I : DeclaredCSP Rel =>
          (instEdges I).filter fun e => (freeVars I).contains e.1 && (freeVars I).contains e.2)
        encI (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.filterWithInput hE_poly
        ((ComputableInPolyTime.contains (hfreeVars_poly.comp (ComputableInPolyTime.fst _ _))
            ((ComputableInPolyTime.fst encNat encNat).comp
              (ComputableInPolyTime.snd _ _))).bool_and'
          (ComputableInPolyTime.contains (hfreeVars_poly.comp (ComputableInPolyTime.fst _ _))
            ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))))
    have hmap_body : ComputableInPolyTime
        (fun p : DeclaredCSP Rel × (ℕ × ℕ) =>
          ((freeVars p.1).idxOf p.2.1, (freeVars p.1).idxOf p.2.2))
        (encPair encI (encPair encNat encNat)) (encPair encNat encNat) :=
      (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.idxOf encNat).comp
        ((hfreeVars_poly.comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))))).prod
      (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.idxOf encNat).comp
        ((hfreeVars_poly.comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)))))
    exact ComputableInPolyTime.mapWithInput hfilt hmap_body
  have hside : ComputableInPolyTime (fun xp : DeclaredCSP Rel × ℕ =>
      (freeVars xp.1).length * (2 * (freeVars xp.1).length + 2 * xp.2 + 10)) encIn encUnary :=
    ComputableInPolyTime.unary_mul' hfv_len hblowM_poly
  have hdiag : ComputableInPolyTime
      (fun xp : DeclaredCSP Rel × ℕ =>
        (List.range (freeVars xp.1).length).flatMap fun a =>
          blockEdges (2 * (freeVars xp.1).length + 2 * xp.2 + 10) a a)
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput (computableInPolyTime_rangeNat.comp hfv_len)
      (computableInPolyTime_blockEdges.comp
        (((hblowM_poly.comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.snd _ _)))
  have hcross : ComputableInPolyTime
      (fun xp : DeclaredCSP Rel × ℕ =>
        (((instEdges xp.1).filter fun e => (freeVars xp.1).contains e.1 &&
          (freeVars xp.1).contains e.2).map fun e =>
            ((freeVars xp.1).idxOf e.1, (freeVars xp.1).idxOf e.2)).flatMap fun e =>
          blockEdges (2 * (freeVars xp.1).length + 2 * xp.2 + 10) e.1 e.2)
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput
      (hfreeEdges_poly.comp (ComputableInPolyTime.fst encI encUnary))
      (computableInPolyTime_blockEdges.comp
        (((hblowM_poly.comp (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))).prod
          ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))))
  exact encBipartite_mk_polyTime hside hside (ComputableInPolyTime.listAppend' hdiag hcross)

private theorem imPostStep_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => (2 * p.2 + p.1) / (2 * p.1))
      (encPair encNat encNat) encNat :=
  ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 2) (ComputableInPolyTime.snd encNat encNat))
      (ComputableInPolyTime.fst encNat encNat))
    (ComputableInPolyTime.binary_mul' (.const 2) (ComputableInPolyTime.fst encNat encNat))

private theorem imBlowM_poly :
    ComputableInPolyTime (fun np : ℕ × ℕ => 2 * np.1 + 2 * np.2 + 10)
      (encPair encUnary encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.snd _ _)))
    (.const 10)

private theorem imReply_poly :
    ComputableInPolyTime (fun np : ℕ × ℕ => 2 * np.1 * (2 * np.1 + 2 * np.2 + 10) + 4)
      (encPair encUnary encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.fst _ _)) imBlowM_poly)
    (.const 4)

private theorem imMultK_poly :
    ComputableInPolyTime (fun np : ℕ × ℕ => (2 ^ (2 * np.1 + 2 * np.2 + 10) - 1) ^ np.1)
      (encPair encUnary encUnary) encNat :=
  (computableInPolyTime_pow2SubOne_pow.comp
    (imBlowM_poly.prod (ComputableInPolyTime.fst encUnary encUnary))).of_enc_eq fun ⟨_, _⟩ => rfl

private theorem imPost_poly :
    ComputableInPolyTime
      (fun z : (ℕ × ℕ) × ℕ =>
        (2 * z.2 + (2 ^ (2 * z.1.1 + 2 * z.1.2 + 10) - 1) ^ z.1.1) /
        (2 * (2 ^ (2 * z.1.1 + 2 * z.1.2 + 10) - 1) ^ z.1.1))
      (encPair (encPair encUnary encUnary) encNat) encNat :=
  (imPostStep_poly.comp
    ((imMultK_poly.comp (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat)).prod
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encNat))).of_enc_eq fun _ => rfl

/-- **Upper bound for `IM-conj` (DGJ07)**: for every finite Boolean constraint language
`Γ ⊆ IM-conj`, `#CSP(Γ) ≤_AP #BIS`. -/
theorem numCSP_le_AP_numBIS {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hIM : ∀ r : Rel, IsIMConj (langRel arity sem r)) :
    APReducible (encDeclaredCSP encRel) encBipartite (numCSP arity sem) numBIS := by
  classical
  cases nonempty_fintype Rel
  -- Extract explicit finite `(isEmpty, P₀, P₁, E)` data per relation symbol `r : Rel`.
  have hdata : ∀ r : Rel,
      ∃ (isEmp : Bool) (P0 P1 : List ℕ) (E : List (ℕ × ℕ)),
        (isEmp = true ↔ langRel arity sem r = ∅) ∧
        (∀ i ∈ P0, i < arity r) ∧ (∀ i ∈ P1, i < arity r) ∧
        (∀ e ∈ E, e.1 < arity r ∧ e.2 < arity r) ∧
        (isEmp = false → ∀ a : Fin (arity r) → Bool,
          a ∈ langRel arity sem r ↔
            (∀ i (hi : i < arity r), i ∈ P0 → a ⟨i, hi⟩ = false) ∧
            (∀ i (hi : i < arity r), i ∈ P1 → a ⟨i, hi⟩ = true) ∧
            (∀ e (h1 : e.1 < arity r) (h2 : e.2 < arity r), e ∈ E →
              a ⟨e.1, h1⟩ = true → a ⟨e.2, h2⟩ = true)) := by
    intro r
    rcases hIM r with hemp | ⟨P₀, P₁, E, hR⟩
    · exact ⟨true, [], [], [], by simp [hemp], by simp, by simp, by simp, by simp⟩
    · by_cases he : langRel arity sem r = ∅
      · exact ⟨true, [], [], [], by simp [he], by simp, by simp, by simp, by simp⟩
      · refine ⟨false, P₀.toList.map Fin.val, P₁.toList.map Fin.val,
          E.toList.map fun e => (e.1.val, e.2.val), by simp [he], ?_, ?_, ?_, fun _ a => ?_⟩
        · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
        · intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.2
        · intro e he'; obtain ⟨j, _, rfl⟩ := List.mem_map.mp he'; exact ⟨j.1.2, j.2.2⟩
        · rw [hR a]
          constructor
          · rintro ⟨h0, h1, hE⟩
            refine ⟨fun i _ hi => ?_, fun i _ hi => ?_, fun e _ _ he' => ?_⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
              exact h0 j (Finset.mem_toList.mp hj)
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
              exact h1 j (Finset.mem_toList.mp hj)
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he'
              exact hE j (Finset.mem_toList.mp hj)
          · rintro ⟨h0, h1, hE⟩
            refine ⟨fun j hj => h0 j.val j.2 (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
              fun j hj => h1 j.val j.2 (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩),
              fun j hj => hE (j.1.val, j.2.val) j.1.2 j.2.2
                (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)⟩
  choose isEmp P0Tab P1Tab ETab hisEmp hP0lt hP1lt hElt hIMspec using hdata
  let T : IMTab Rel := ⟨arity, isEmp, P0Tab, P1Tab, ETab⟩
  let instPins0 (I : DeclaredCSP Rel) : List ℕ :=
    I.formula.flatMap fun c => (P0Tab c.rel).map fun k => c.scope.getD k 0
  let instPins1 (I : DeclaredCSP Rel) : List ℕ :=
    I.formula.flatMap fun c => (P1Tab c.rel).map fun k => c.scope.getD k 0
  let instEdges (I : DeclaredCSP Rel) : List (ℕ × ℕ) :=
    I.formula.flatMap fun c => (ETab c.rel).map fun e => (c.scope.getD e.1 0, c.scope.getD e.2 0)
  let init0 (I : DeclaredCSP Rel) : List Bool :=
    (List.range I.numVars).map fun v => (instPins0 I).contains v
  let init1 (I : DeclaredCSP Rel) : List Bool :=
    (List.range I.numVars).map fun v => (instPins1 I).contains v
  let forced0 (I : DeclaredCSP Rel) : List Bool :=
    (propStep0 (instEdges I))^[I.numVars] (init0 I)
  let forced1 (I : DeclaredCSP Rel) : List Bool :=
    (propStep1 (instEdges I))^[I.numVars] (init1 I)
  let hasEmpty (I : DeclaredCSP Rel) : Bool := I.formula.any fun c => isEmp c.rel
  let hasConflict (I : DeclaredCSP Rel) : Bool :=
    (List.range I.numVars).any fun v => (forced0 I).getD v false && (forced1 I).getD v false
  let freeVars (I : DeclaredCSP Rel) : List ℕ :=
    (List.range I.numVars).filter fun v => !((forced0 I).getD v false || (forced1 I).getD v false)
  let isUnsat (I : DeclaredCSP Rel) : Bool :=
    !(decide (ValidCSP arity I)) || hasEmpty I || hasConflict I
  let directFn (xp : DeclaredCSP Rel × ℕ) : Option ℕ :=
    if isUnsat xp.1 then some 0 else if (freeVars xp.1).isEmpty then some 1 else none
  let blowM (xp : DeclaredCSP Rel × ℕ) : ℕ := 2 * (freeVars xp.1).length + 2 * xp.2 + 10
  let freeEdges (I : DeclaredCSP Rel) : List (ℕ × ℕ) :=
    ((instEdges I).filter fun e => (freeVars I).contains e.1 && (freeVars I).contains e.2).map
      fun e => ((freeVars I).idxOf e.1, (freeVars I).idxOf e.2)
  let queryInstFn (xp : DeclaredCSP Rel × ℕ) : BipartiteGraph :=
    ⟨(freeVars xp.1).length * blowM xp, (freeVars xp.1).length * blowM xp,
      ((List.range (freeVars xp.1).length).flatMap fun a => blockEdges (blowM xp) a a) ++
        ((freeEdges xp.1).flatMap fun e => blockEdges (blowM xp) e.1 e.2)⟩
  let multK (xp : DeclaredCSP Rel × ℕ) : ℕ := (2 ^ blowM xp - 1) ^ (freeVars xp.1).length
  let queryPrecFn (xp : DeclaredCSP Rel × ℕ) : ℕ := 16 * xp.2
  let replyBoundFn (xp : DeclaredCSP Rel × ℕ) : ℕ := 2 * (freeVars xp.1).length * blowM xp + 4
  let postFn (z : (DeclaredCSP Rel × ℕ) × ℕ) : ℕ := (2 * z.2 + multK z.1) / (2 * multK z.1)
  let encI := encDeclaredCSP encRel
  obtain ⟨hE_poly, hfreeVars_poly, hdirect_poly⟩ := T.polyTime_core encRel
  have hdirect_poly' : ComputableInPolyTime directFn (encPair encI encUnary) (encOption encNat) :=
    hdirect_poly.of_enc_eq fun _ => rfl
  have hqueryInst_poly : ComputableInPolyTime queryInstFn (encPair encI encUnary) encBipartite :=
    imQueryInst_poly encRel instEdges freeVars hE_poly hfreeVars_poly
  have hnp_poly := ((ComputableInPolyTime.length encNat).comp
      (hfreeVars_poly.comp (ComputableInPolyTime.fst encI encUnary))).prod
      (ComputableInPolyTime.snd encI encUnary)
  have hreplyBound_poly : ComputableInPolyTime replyBoundFn (encPair encI encUnary) encUnary :=
    (imReply_poly.comp hnp_poly).of_enc_eq fun _ => rfl
  have hpost_poly : ComputableInPolyTime postFn (encPair (encPair encI encUnary) encNat) encNat :=
    (imPost_poly.comp ((hnp_poly.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
  -- Core semantic characterization of `forced0`, `forced1`, `freeVars`, and `numCSP`.
  have hsem_core : ∀ (I : DeclaredCSP Rel) (hv : ValidCSP arity I) (hne : hasEmpty I = false),
      (forced0 I).length = I.numVars ∧ (forced1 I).length = I.numVars ∧
      (∀ v < I.numVars, v ∈ instPins0 I → (forced0 I).getD v false = true) ∧
      (∀ v < I.numVars, v ∈ instPins1 I → (forced1 I).getD v false = true) ∧
      (∀ e ∈ instEdges I, e.1 < I.numVars ∧ e.2 < I.numVars) ∧
      (∀ e ∈ instEdges I, (forced1 I).getD e.1 false = true →
        (forced1 I).getD e.2 false = true) ∧
      (∀ e ∈ instEdges I, (forced0 I).getD e.2 false = true →
        (forced0 I).getD e.1 false = true) ∧
      (∀ σ : ℕ → Bool, I.formula.eval sem σ = true ↔
        (∀ v ∈ instPins0 I, σ v = false) ∧ (∀ v ∈ instPins1 I, σ v = true) ∧
        (∀ e ∈ instEdges I, σ e.1 = true → σ e.2 = true)) := by
    intro I hv hne
    have hlen_it0 : ∀ k, ((propStep0 (instEdges I))^[k] (init0 I)).length = I.numVars := by
      intro k; induction k with
      | zero => simp [init0]
      | succ k ih => rw [Function.iterate_succ_apply', length_propStep0, ih]
    have hlen_it1 : ∀ k, ((propStep1 (instEdges I))^[k] (init1 I)).length = I.numVars := by
      intro k; induction k with
      | zero => simp [init1]
      | succ k ih => rw [Function.iterate_succ_apply', length_propStep1, ih]
    have hmono0 : ∀ k v, (init0 I).getD v false = true →
        ((propStep0 (instEdges I))^[k] (init0 I)).getD v false = true := by
      intro k; induction k with
      | zero => intro _ h; exact h
      | succ k ih =>
        intro v h; rw [Function.iterate_succ_apply']; exact propStep0_mono _ _ v (ih v h)
    have hmono1 : ∀ k v, (init1 I).getD v false = true →
        ((propStep1 (instEdges I))^[k] (init1 I)).getD v false = true := by
      intro k; induction k with
      | zero => intro _ h; exact h
      | succ k ih =>
        intro v h; rw [Function.iterate_succ_apply']; exact propStep1_mono _ _ v (ih v h)
    have hfix0 := iterate_fixedPoint_of_mono (propStep0 (instEdges I))
      (length_propStep0 _) (propStep0_mono _) (init0 I) (by simp [init0] : (init0 I).length =
        I.numVars)
    have hfix1 := iterate_fixedPoint_of_mono (propStep1 (instEdges I))
      (length_propStep1 _) (propStep1_mono _) (init1 I) (by simp [init1] : (init1 I).length =
        I.numVars)
    have he_lt : ∀ e ∈ instEdges I, e.1 < I.numVars ∧ e.2 < I.numVars := by
      intro e he
      obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hmap
      have hsc := hv.1 c hc
      obtain ⟨h1, h2⟩ := hElt c.rel e₀ he₀
      have h1' : e₀.1 < c.scope.length := by omega
      have h2' : e₀.2 < c.scope.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1', List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2']
      simp only [Option.getD_some]
      exact ⟨hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h1'⟩),
        hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h2'⟩)⟩
    refine ⟨hlen_it0 _, hlen_it1 _, ?_, ?_, he_lt, ?_, ?_, ?_⟩
    · intro v hvlt hvmem
      refine hmono0 I.numVars v ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [init0, hvlt])]
      simp [init0, hvmem]
    · intro v hvlt hvmem
      refine hmono1 I.numVars v ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [init1, hvlt])]
      simp [init1, hvmem]
    · intro e he h1
      have hlt := (he_lt e he).2
      have hstep : (propStep1 (instEdges I) (forced1 I)).getD e.2 false = true := by
        rw [getD_propStep1 _ _ (by rw [hlen_it1]; exact hlt)]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨e, he, rfl, h1⟩
      rwa [hfix1] at hstep
    · intro e he h2
      have hlt := (he_lt e he).1
      have hstep : (propStep0 (instEdges I) (forced0 I)).getD e.1 false = true := by
        rw [getD_propStep0 _ _ (by rw [hlen_it0]; exact hlt)]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨e, he, rfl, h2⟩
      rwa [hfix0] at hstep
    · intro σ
      have heval_c : ∀ c ∈ I.formula,
          c.eval sem σ = true ↔
            (∀ k ∈ P0Tab c.rel, σ (c.scope.getD k 0) = false) ∧
            (∀ k ∈ P1Tab c.rel, σ (c.scope.getD k 0) = true) ∧
            (∀ e ∈ ETab c.rel, σ (c.scope.getD e.1 0) = true →
              σ (c.scope.getD e.2 0) = true) := by
        intro c hc
        have hsc : c.scope.length = arity c.rel := hv.1 c hc
        have hne_c : isEmp c.rel = false := by
          rw [Bool.eq_false_iff]; intro ht
          have hemp : hasEmpty I = true := List.any_eq_true.mpr ⟨c, hc, ht⟩
          simp [hemp] at hne
        let a : Fin (arity c.rel) → Bool := fun i => σ (c.scope.getD i.val 0)
        have hof : c.scope.map σ = List.ofFn a := by
          refine List.ext_getElem (by simp [hsc]) fun i hi1 hi2 => ?_
          have hilt : i < c.scope.length := by simpa using hi1
          simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
        have hce : c.eval sem σ = true ↔ a ∈ langRel arity sem c.rel := by
          rw [mem_langRel, Constraint.eval, hof]
        rw [hce, hIMspec c.rel hne_c a]
        constructor
        · rintro ⟨h0, h1, hE⟩
          exact ⟨fun k hk => h0 k (hP0lt c.rel k hk) hk,
            fun k hk => h1 k (hP1lt c.rel k hk) hk,
            fun e he' => hE e (hElt c.rel e he').1 (hElt c.rel e he').2 he'⟩
        · rintro ⟨h0, h1, hE⟩
          exact ⟨fun k _ hk => h0 k hk, fun k _ hk => h1 k hk, fun e _ _ he' => hE e he'⟩
      simp only [CSP.eval, List.all_eq_true]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · intro v hv0
          obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp hv0
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmap
          exact ((heval_c c hc).mp (h c hc)).1 k hk
        · intro v hv1
          obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp hv1
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmap
          exact ((heval_c c hc).mp (h c hc)).2.1 k hk
        · intro e he'
          obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp he'
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hmap
          exact ((heval_c c hc).mp (h c hc)).2.2 e₀ he₀
      · rintro ⟨h0, h1, hE⟩ c hc
        refine (heval_c c hc).mpr ⟨fun k hk => h0 _ ?_, fun k hk => h1 _ ?_,
          fun e he' => hE (c.scope.getD e.1 0, c.scope.getD e.2 0) ?_⟩
        · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨e, he', rfl⟩⟩
  have hforced_sound : ∀ (I : DeclaredCSP Rel) (σ : ℕ → Bool),
      (∀ v ∈ instPins0 I, σ v = false) → (∀ v ∈ instPins1 I, σ v = true) →
      (∀ e ∈ instEdges I, σ e.1 = true → σ e.2 = true) →
      (∀ v < I.numVars, (forced0 I).getD v false = true → σ v = false) ∧
      (∀ v < I.numVars, (forced1 I).getD v false = true → σ v = true) := by
    intro I σ h0 h1 hE
    constructor
    · suffices ∀ k v, v < I.numVars →
          ((propStep0 (instEdges I))^[k] (init0 I)).getD v false = true → σ v = false from
        this I.numVars
      intro k; induction k with
      | zero =>
        intro v hv hget
        rw [Function.iterate_zero_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [init0, hv])] at hget
        simp only [Option.getD_some, init0, List.getElem_map, List.getElem_range,
          List.contains_iff_mem] at hget
        exact h0 v hget
      | succ k ih =>
        intro v hv hget
        have hlen_k : ((propStep0 (instEdges I))^[k] (init0 I)).length = I.numVars := by
          clear ih hget; induction k with
          | zero => simp [init0]
          | succ k ihk => rw [Function.iterate_succ_apply', length_propStep0, ihk]
        rw [Function.iterate_succ_apply', getD_propStep0 _ _ (by omega)] at hget
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hget
        rcases hget with hprev | ⟨e, he, rfl, h2⟩
        · exact ih v hv hprev
        · have he2_lt : e.2 < I.numVars := by
            by_contra hge
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h2; simp at h2
          have hσ2 := ih e.2 he2_lt h2
          by_contra hnot
          have := hE e he (Bool.eq_true_of_not_eq_false hnot)
          simp [hσ2] at this
    · suffices ∀ k v, v < I.numVars →
          ((propStep1 (instEdges I))^[k] (init1 I)).getD v false = true → σ v = true from
        this I.numVars
      intro k; induction k with
      | zero =>
        intro v hv hget
        rw [Function.iterate_zero_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [init1, hv])] at hget
        simp only [Option.getD_some, init1, List.getElem_map, List.getElem_range,
          List.contains_iff_mem] at hget
        exact h1 v hget
      | succ k ih =>
        intro v hv hget
        have hlen_k : ((propStep1 (instEdges I))^[k] (init1 I)).length = I.numVars := by
          clear ih hget; induction k with
          | zero => simp [init1]
          | succ k ihk => rw [Function.iterate_succ_apply', length_propStep1, ihk]
        rw [Function.iterate_succ_apply', getD_propStep1 _ _ (by omega)] at hget
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hget
        rcases hget with hprev | ⟨e, he, rfl, h1'⟩
        · exact ih v hv hprev
        · have he1_lt : e.1 < I.numVars := by
            by_contra hge
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h1'; simp at h1'
          exact hE e he (ih e.1 he1_lt h1')
  -- Bijection between satisfying assignments of `I` and valid assignments to `freeVars I`.
  have hcount_free : ∀ (I : DeclaredCSP Rel) (hv : ValidCSP arity I) (hne : hasEmpty I = false)
      (hnc : hasConflict I = false),
      let fv := freeVars I
      have hfe : ∀ e ∈ freeEdges I, e.1 < fv.length ∧ e.2 < fv.length := by
        intro e he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        obtain ⟨_, hm⟩ := List.mem_filter.mp he₀
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hm
        exact ⟨List.idxOf_lt_length_iff.mpr hm.1, List.idxOf_lt_length_iff.mpr hm.2⟩
      numCSP arity sem I =
        (Finset.univ.filter fun τ : Fin fv.length → Bool =>
          ∀ e (he : e ∈ freeEdges I),
            τ ⟨e.1, (hfe e he).1⟩ = true → τ ⟨e.2, (hfe e he).2⟩ = true).card ∧
      1 ≤ numCSP arity sem I := by
    intro I hv hne hnc fv hfe
    obtain ⟨hl0, hl1, hp0, hp1, helt, hcl1, hcl0, heval⟩ := hsem_core I hv hne
    have hdisj : ∀ v < I.numVars, ¬ ((forced0 I).getD v false = true ∧
        (forced1 I).getD v false = true) := by
      intro v hvlt ⟨h0, h1⟩
      have hconf : hasConflict I = true :=
        List.any_eq_true.mpr ⟨v, List.mem_range.mpr hvlt, by rw [h0, h1]; rfl⟩
      simp [hconf] at hnc
    have hfv_nd : fv.Nodup := List.Nodup.filter _ List.nodup_range
    have hfv_lt : ∀ v ∈ fv, v < I.numVars := fun v hv' =>
      List.mem_range.mp (List.mem_filter.mp hv').1
    have hcount_eq : numCSP arity sem I =
        (Finset.univ.filter fun τ : Fin fv.length → Bool =>
          ∀ e (he : e ∈ freeEdges I),
            τ ⟨e.1, (hfe e he).1⟩ = true → τ ⟨e.2, (hfe e he).2⟩ = true).card := by
      rw [numCSP_of_valid hv, CSP.modelCountOn]
      refine Finset.card_bij
        (fun (σ : Finset.range I.numVars → Bool) _ (i : Fin fv.length) =>
          σ ⟨fv[i.val], Finset.mem_range.mpr (hfv_lt _ (List.getElem_mem i.2))⟩)
        (fun σ hσ => ?_) (fun σ₁ h1 σ₂ h2 heq => ?_) (fun τ hτ => ?_)
      · rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun e he h1 => ?_⟩
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        obtain ⟨he₀_in, hm⟩ := List.mem_filter.mp he₀
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hm
        have hi1 : fv.idxOf e₀.1 < fv.length := List.idxOf_lt_length_iff.mpr hm.1
        have hi2 : fv.idxOf e₀.2 < fv.length := List.idxOf_lt_length_iff.mpr hm.2
        have hg1 : fv[fv.idxOf e₀.1]'hi1 = e₀.1 := List.getElem_idxOf hi1
        have hg2 : fv[fv.idxOf e₀.2]'hi2 = e₀.2 := List.getElem_idxOf hi2
        have hE := ((heval _).mp hσ.2).2.2 e₀ he₀_in
        have hl := helt e₀ he₀_in
        simp only [Finset.mem_range, hl.1, hl.2, ↓reduceDIte] at hE
        have h1' : σ ⟨e₀.1, Finset.mem_range.mpr hl.1⟩ = true := by
          convert h1 using 2; exact Subtype.ext hg1.symm
        have h2' := hE h1'
        convert h2' using 2; exact Subtype.ext hg2
      · rw [Finset.mem_filter] at h1 h2
        obtain ⟨h10, h11, h1E⟩ := (heval _).mp h1.2
        obtain ⟨h20, h21, h2E⟩ := (heval _).mp h2.2
        have hf1 := hforced_sound I _ h10 h11 h1E
        have hf2 := hforced_sound I _ h20 h21 h2E
        funext ⟨v, hv'⟩
        have hvlt := Finset.mem_range.mp hv'
        by_cases h0 : (forced0 I).getD v false = true
        · have s1 := hf1.1 v hvlt h0; have s2 := hf2.1 v hvlt h0
          simp only [Finset.mem_range, hvlt, ↓reduceDIte] at s1 s2; exact s1.trans s2.symm
        · by_cases h1' : (forced1 I).getD v false = true
          · have s1 := hf1.2 v hvlt h1'; have s2 := hf2.2 v hvlt h1'
            simp only [Finset.mem_range, hvlt, ↓reduceDIte] at s1 s2; exact s1.trans s2.symm
          · have hv_fv : v ∈ fv := List.mem_filter.mpr
              ⟨List.mem_range.mpr hvlt, by
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
                exact ⟨Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1'⟩⟩
            have hi : fv.idxOf v < fv.length := List.idxOf_lt_length_iff.mpr hv_fv
            have hg : fv[fv.idxOf v]'hi = v := List.getElem_idxOf hi
            have he := congrFun heq ⟨fv.idxOf v, hi⟩
            simpa [hg] using he
      · rw [Finset.mem_filter] at hτ
        let σ : Finset.range I.numVars → Bool := fun x =>
          if h : x.1 ∈ fv then τ ⟨fv.idxOf x.1, List.idxOf_lt_length_iff.mpr h⟩
          else (forced1 I).getD x.1 false
        refine ⟨σ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (heval _).mpr ⟨?_, ?_, ?_⟩⟩
          · intro v hv0
            have hvlt : v < I.numVars := by
              obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hv0
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
              have hkl : k < c.scope.length := by rw [hv.1 c hc]; exact hP0lt c.rel k hk
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
              simp only [Option.getD_some]
              exact hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hkl⟩)
            have hf0 := hp0 v hvlt hv0
            have hnot1 : (forced1 I).getD v false = false :=
              Bool.eq_false_iff.mpr fun h => hdisj v hvlt ⟨hf0, h⟩
            have hnotfv : v ∉ fv := fun h => by
              have hmem := (List.mem_filter.mp h).2
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hmem
              exact absurd hf0 (by rw [hmem.1]; decide)
            simp only [Finset.mem_range, hvlt, ↓reduceDIte, σ, hnotfv]
            exact hnot1
          · intro v hv1
            have hvlt : v < I.numVars := by
              obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hv1
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
              have hkl : k < c.scope.length := by rw [hv.1 c hc]; exact hP1lt c.rel k hk
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
              simp only [Option.getD_some]
              exact hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hkl⟩)
            have hf1 := hp1 v hvlt hv1
            have hnotfv : v ∉ fv := fun h => by
              have hmem := (List.mem_filter.mp h).2
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hmem
              exact absurd hf1 (by rw [hmem.2]; decide)
            simp only [Finset.mem_range, hvlt, ↓reduceDIte, σ, hnotfv]
            exact hf1
          · intro e he' h1'
            obtain ⟨hl1', hl2'⟩ := helt e he'
            simp only [Finset.mem_range, hl1', hl2', ↓reduceDIte, σ] at h1' ⊢
            by_cases hm1 : e.1 ∈ fv
            · by_cases hm2 : e.2 ∈ fv
              · simp only [hm1, hm2, ↓reduceDIte] at h1' ⊢
                have hfe_mem : (fv.idxOf e.1, fv.idxOf e.2) ∈ freeEdges I :=
                  List.mem_map.mpr ⟨e, List.mem_filter.mpr
                    ⟨he', by
                      simp only [Bool.and_eq_true, List.contains_iff_mem]; exact ⟨hm1, hm2⟩⟩,
                    rfl⟩
                exact hτ.2 (fv.idxOf e.1, fv.idxOf e.2) hfe_mem h1'
              · simp only [hm2, ↓reduceDIte]
                by_contra hnot1
                have hf0 : (forced0 I).getD e.2 false = true := by
                  by_contra h0
                  exact hm2 (List.mem_filter.mpr ⟨List.mem_range.mpr hl2', by
                    simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
                    exact ⟨Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr hnot1⟩⟩)
                have hf0_1 := hcl0 e he' hf0
                have hmem := (List.mem_filter.mp hm1).2
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hmem
                exact absurd hf0_1 (by rw [hmem.1]; decide)
            · simp only [hm1, ↓reduceDIte] at h1'
              have hf1_2 := hcl1 e he' h1'
              have hnotfv2 : e.2 ∉ fv := fun h => by
                have hmem := (List.mem_filter.mp h).2
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hmem
                exact absurd hf1_2 (by rw [hmem.2]; decide)
              simp only [hnotfv2, ↓reduceDIte]
              exact hf1_2
        · funext i
          have hmem : fv[i.val] ∈ fv := List.getElem_mem i.2
          have hidx : fv.idxOf fv[i.val] = i.val := List.Nodup.idxOf_getElem hfv_nd i.val i.2
          simp only [σ, hmem, ↓reduceDIte]
          congr 1; exact Fin.ext hidx
    refine ⟨hcount_eq, ?_⟩
    rw [hcount_eq]
    exact Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ _ h => by simp at h⟩⟩
  -- Assemble the AP-reduction via `APReducible.of_approx_polyTime`.
  refine APReducible.of_approx_polyTime
    (direct := directFn) (queryInst := queryInstFn) (queryPrec := queryPrecFn)
    (replyBound := replyBoundFn) (post := postFn)
    hdirect_poly' hqueryInst_poly
    (ComputableInPolyTime.unary_mul' (.const 16) (ComputableInPolyTime.snd encI encUnary))
    hreplyBound_poly hpost_poly
    (fun I p v hp hdir => ?_)
    (fun _ p hp _ => by dsimp only [queryPrecFn]; omega)
    (fun I p Y' hp hdir hY' => ?_)
    (fun I p Y' hp hdir hY' => ?_)
  · -- Direct cases (`some 0` or `some 1`).
    dsimp only [directFn] at hdir
    by_cases hu : isUnsat I = true
    · simp only [hu, ↓reduceIte, Option.some.injEq] at hdir
      subst hdir
      suffices h0 : numCSP arity sem I = 0 by rw [h0]; exact ApproxExp.of_eq rfl
      simp only [isUnsat, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hu
      have hempty_zero : ValidCSP arity I → hasEmpty I = true → numCSP arity sem I = 0 := by
        intro hv hemp
        obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hemp
        have he := (hisEmp c.rel).mp hce
        rw [numCSP_of_valid hv, CSP.modelCountOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ hsat
        have h1 := List.all_eq_true.mp hsat c hc
        have hsc : c.scope.length = arity c.rel := hv.1 c hc
        let a : Fin (arity c.rel) → Bool := fun i =>
          if h : c.scope.getD i.val 0 ∈ Finset.range I.numVars then σ ⟨_, h⟩ else default
        have hof : c.scope.map (fun v => if h : v ∈ Finset.range I.numVars then σ ⟨v, h⟩
            else default) = List.ofFn a := by
          refine List.ext_getElem (by simp [hsc]) fun i hi1 hi2 => ?_
          have hilt : i < c.scope.length := by simpa using hi1
          simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
        have hmem : a ∈ langRel arity sem c.rel := by rw [mem_langRel, ← hof]; exact h1
        rw [he] at hmem; simp at hmem
      rcases hu with (hnv | hemp) | hconf
      · exact numCSP_of_not_valid hnv
      · by_cases hv : ValidCSP arity I
        · exact hempty_zero hv hemp
        · exact numCSP_of_not_valid hv
      · by_cases hv : ValidCSP arity I
        · by_cases hemp : hasEmpty I = true
          · exact hempty_zero hv hemp
          · have hne : hasEmpty I = false := Bool.eq_false_iff.mpr hemp
            obtain ⟨_, _, _, _, _, _, _, heval⟩ := hsem_core I hv hne
            obtain ⟨v0, hv0r, hboth⟩ := List.any_eq_true.mp hconf
            obtain ⟨hf0, hf1⟩ := (Bool.and_eq_true _ _).mp hboth
            have hv0 := List.mem_range.mp hv0r
            rw [numCSP_of_valid hv, CSP.modelCountOn, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro σ _ hsat
            obtain ⟨h0, h1, hE⟩ := (heval _).mp hsat
            have hs := hforced_sound I _ h0 h1 hE
            have s0 := hs.1 v0 hv0 hf0
            have s1 := hs.2 v0 hv0 hf1
            rw [s0] at s1; exact absurd s1 (by decide)
        · exact numCSP_of_not_valid hv
    · have hu' : isUnsat I = false := Bool.eq_false_iff.mpr hu
      simp only [hu', Bool.false_eq_true, ↓reduceIte] at hdir
      by_cases hfve : (freeVars I).isEmpty = true
      · simp only [hfve, ↓reduceIte, Option.some.injEq] at hdir
        subst hdir
        simp only [isUnsat, Bool.or_eq_false_iff, Bool.not_eq_false',
          decide_eq_true_eq] at hu'
        obtain ⟨⟨hv, hne⟩, hnc⟩ := hu'
        have hlen0 : (freeVars I).length = 0 := List.isEmpty_iff_length_eq_zero.mp hfve
        have hcf := hcount_free I hv hne hnc
        have h1 : numCSP arity sem I = 1 := by
          have hfe0 : freeEdges I = [] := by
            by_contra hne'
            obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne'
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            have hm := (List.mem_filter.mp he₀).2
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hm
            have := List.idxOf_lt_length_iff.mpr hm.1; omega
          rw [hcf.1]
          trans (Finset.univ : Finset (Fin (freeVars I).length → Bool)).card
          · congr 1; ext τ; simp [hfe0]
          · simp [hlen0]
        rw [h1]; exact ApproxExp.of_eq rfl
      · simp [hfve] at hdir
  · -- Reply length bound.
    have hq := length_encNat_le_of_approxExp (by dsimp only [queryPrecFn]; omega) hY'
    have hlen_G : (encNat (numBIS (queryInstFn (I, p)))).length ≤
        2 * (freeVars I).length * blowM (I, p) + 1 := by
      have hcard : numBIS (queryInstFn (I, p)) ≤
          2 ^ (2 * (freeVars I).length * blowM (I, p)) := by
        by_cases hv : (queryInstFn (I, p)).Valid
        · rw [numBIS_of_valid hv]
          calc _ ≤ ((Finset.range ((freeVars I).length * blowM (I, p))).powerset ×ˢ
                (Finset.range ((freeVars I).length * blowM (I, p))).powerset).card :=
              Finset.card_filter_le _ _
            _ = 2 ^ ((freeVars I).length * blowM (I, p)) *
                2 ^ ((freeVars I).length * blowM (I, p)) := by
              rw [Finset.card_product, Finset.card_powerset, Finset.card_range]
            _ = 2 ^ (2 * (freeVars I).length * blowM (I, p)) := by
              rw [← pow_add]; congr 1; ring
        · rw [numBIS_of_not_valid hv]; exact Nat.zero_le _
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (lt_of_le_of_lt hcard (by
        have hpos : 0 < 2 ^ (2 * (freeVars I).length * blowM (I, p)) := by positivity
        rw [pow_succ]; omega))
    change (encNat Y').length ≤ 2 * (freeVars I).length * blowM (I, p) + 4
    omega
  · -- Correctness of the post-processed estimate.
    dsimp only [directFn] at hdir
    have hu' : isUnsat I = false := by
      by_contra h; have h1 := Bool.eq_true_of_not_eq_false h; simp [h1] at hdir
    have hfve : (freeVars I).isEmpty = false := by
      by_contra h; have h1 := Bool.eq_true_of_not_eq_false h; simp [hu', h1] at hdir
    simp only [isUnsat, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hu'
    obtain ⟨⟨hv, hne⟩, hnc⟩ := hu'
    have hn : 1 ≤ (freeVars I).length := by
      cases hfv : freeVars I with
      | nil => simp [hfv] at hfve
      | cons _ _ => simp
    have hfe : ∀ e ∈ freeEdges I, e.1 < (freeVars I).length ∧ e.2 < (freeVars I).length := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hm := (List.mem_filter.mp he₀).2
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hm
      exact ⟨List.idxOf_lt_length_iff.mpr hm.1, List.idxOf_lt_length_iff.mpr hm.2⟩
    have hcf := hcount_free I hv hne hnc
    have hbb := numBIS_blowup_bounds hn (M := blowM (I, p)) (by dsimp only [blowM]; omega)
      (freeEdges I) hfe
    have herr := blowup_err_bound hn hp
    have hK_pos : 1 ≤ multK (I, p) := by
      dsimp only [multK, blowM]
      exact Nat.one_le_pow _ _ (by
        have : 2 ≤ 2 ^ (2 * (freeVars I).length + 2 * p + 10) :=
          Nat.le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega)
    have hcard_match :
        (Finset.univ.filter fun τ : Fin (freeVars I).length → Bool =>
          ∀ e (he : e ∈ freeEdges I),
            τ ⟨e.1, (hfe e he).1⟩ = true → τ ⟨e.2, (hfe e he).2⟩ = true).card =
        (Finset.univ.filter fun σ : Fin (freeVars I).length → Bool =>
          ∀ e ∈ freeEdges I,
            (if h : e.1 < (freeVars I).length then σ ⟨e.1, h⟩ else false) = true →
            (if h : e.2 < (freeVars I).length then σ ⟨e.2, h⟩ else false) = true).card := by
      congr 1; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall₂_congr fun e he => by simp only [(hfe e he).1, (hfe e he).2, ↓reduceDIte]
    have hlo : multK (I, p) * numCSP arity sem I ≤ numBIS (queryInstFn (I, p)) := by
      rw [hcf.1, hcard_match]; exact hbb.2.1
    have hhi : numBIS (queryInstFn (I, p)) ≤ multK (I, p) * numCSP arity sem I +
        (freeVars I).length * 2 ^ ((freeVars I).length - 1) *
          2 ^ (blowM (I, p) * ((freeVars I).length - 1)) := by
      rw [hcf.1, hcard_match]; exact hbb.2.2
    exact ApproxExp.of_add_err_div hK_pos hcf.2 hp hlo hhi herr hY'


/-! ### `#BIS ≤_AP #CSP(Γ)` for any non-affine `R ∈ IM-conj` -/

/-- **Lower bound for non-affine `IM-conj` (DGJ07)**: if `Γ` contains a non-affine `IM-conj`
relation `r₀`, then `#BIS ≤_AP #CSP(Γ)`. -/
theorem numBIS_le_AP_numCSP {Rel : Type}
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r₀ : Rel) (hIM : IsIMConj (langRel arity sem r₀)) (hNA : ¬ IsAffine (langRel arity sem r₀)) :
    APReducible encBipartite (encDeclaredCSP encRel) numBIS (numCSP arity sem) := by
  classical
  obtain ⟨i₀, j₀, EqI, EqJ, Pin0, Pin1, hi₀, hj₀, hdisjIJ, hcover, hdisjPin, hdisj01,
    himp_dir, himp_conv⟩ := exists_imConj_imp_partition hIM hNA
  -- Prove unconditionally that `a i₀ = true → a j₀ = true` for ALL `a ∈ langRel arity sem r₀`.
  have huncond : ∀ a ∈ langRel arity sem r₀, a i₀ = true → a j₀ = true := by
    intro b hb hb0
    by_contra hb1
    have hb1f : b j₀ = false := Bool.eq_false_iff.mpr hb1
    have ha0 : (fun k => if k ∈ EqI then false else if k ∈ EqJ then false
        else if k ∈ Pin1 then true else false) ∈ langRel arity sem r₀ :=
      himp_conv false false (by simp)
    have ha1 : (fun k => if k ∈ EqI then true else if k ∈ EqJ then true
        else if k ∈ Pin1 then true else false) ∈ langRel arity sem r₀ :=
      himp_conv true true (fun _ => rfl)
    obtain ⟨hand, hor⟩ := (isIMConj_iff_and_or_closed ⟨_, ha0⟩).mp hIM
    let c : Fin (arity r₀) → Bool := fun k =>
      (b k && (if k ∈ EqI then true else if k ∈ EqJ then true
        else if k ∈ Pin1 then true else false)) ||
      (if k ∈ EqI then false else if k ∈ EqJ then false
        else if k ∈ Pin1 then true else false)
    have hc : c ∈ langRel arity sem r₀ := hor _ (hand b hb _ ha1) _ ha0
    have hcP0 : ∀ k ∈ Pin0, c k = false := fun k hk => by
      have hkI : k ∉ EqI := fun h => Finset.disjoint_left.mp hdisjPin
        (Finset.mem_union_left _ h) (Finset.mem_union_left _ hk)
      have hkJ : k ∉ EqJ := fun h => Finset.disjoint_left.mp hdisjPin
        (Finset.mem_union_right _ h) (Finset.mem_union_left _ hk)
      have hk1 : k ∉ Pin1 := fun h => Finset.disjoint_left.mp hdisj01 hk h
      simp [c, hkI, hkJ, hk1]
    have hcP1 : ∀ k ∈ Pin1, c k = true := fun k hk => by
      have hkI : k ∉ EqI := fun h => Finset.disjoint_left.mp hdisjPin
        (Finset.mem_union_left _ h) (Finset.mem_union_right _ hk)
      have hkJ : k ∉ EqJ := fun h => Finset.disjoint_left.mp hdisjPin
        (Finset.mem_union_right _ h) (Finset.mem_union_right _ hk)
      simp [c, hkI, hkJ, hk]
    have hci0 : c i₀ = true := by simp [c, hi₀, hb0]
    have hcj0 : c j₀ = false := by
      have hjI : j₀ ∉ EqI := fun h => Finset.disjoint_left.mp hdisjIJ h hj₀
      simp [c, hjI, hj₀, hb1f]
    have := (himp_dir c hc hcP0 hcP1).2.2 hci0
    simp [hcj0] at this
  -- Build a fixed scope template for `impC x y z₀ z₁` using `r₀` only.
  let colTag : List (Fin 4) :=
    List.ofFn fun k : Fin (arity r₀) =>
      if k ∈ EqI then (0 : Fin 4)
      else if k ∈ EqJ then (1 : Fin 4)
      else if k ∈ Pin1 then (3 : Fin 4)
      else (2 : Fin 4)
  let impC (x y z₀ z₁ : ℕ) : Constraint Rel ℕ :=
    ⟨r₀, colTag.map fun t =>
      if t = 0 then x else if t = 1 then y else if t = 2 then z₀ else z₁⟩
  have himpC_eval : ∀ (σ : ℕ → Bool) (x y z₀ z₁ : ℕ),
      (impC x y z₀ z₁).eval sem σ = true ↔
      (fun k : Fin (arity r₀) =>
        if k ∈ EqI then σ x else if k ∈ EqJ then σ y
        else if k ∈ Pin1 then σ z₁ else σ z₀) ∈ langRel arity sem r₀ := by
    intro σ x y z₀ z₁
    rw [mem_langRel, Constraint.eval]
    refine Eq.to_iff (congrArg (fun l => sem r₀ l = true) ?_)
    refine List.ext_getElem (by simp [impC, colTag]) fun k hk1 hk2 => ?_
    simp only [impC, colTag, List.getElem_map, List.getElem_ofFn]
    by_cases h1 : (⟨k, by simpa [impC, colTag] using hk1⟩ : Fin (arity r₀)) ∈ EqI
    · simp [h1]
    · by_cases h2 : (⟨k, by simpa [impC, colTag] using hk1⟩ : Fin (arity r₀)) ∈ EqJ
      · simp [h1, h2]
      · by_cases h3 : (⟨k, by simpa [impC, colTag] using hk1⟩ : Fin (arity r₀)) ∈ Pin1
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have himpC_01 : ∀ (σ : ℕ → Bool) (x y z₀ z₁ : ℕ),
      σ z₀ = false → σ z₁ = true →
      ((impC x y z₀ z₁).eval sem σ = true ↔ (σ x = true → σ y = true)) := by
    intro σ x y z₀ z₁ hz0 hz1
    rw [himpC_eval, hz0, hz1]
    constructor
    · intro h hx
      have hP0 : ∀ k ∈ Pin0, (if k ∈ EqI then σ x else if k ∈ EqJ then σ y
          else if k ∈ Pin1 then true else false) = false := fun k hk => by
        have hkI : k ∉ EqI := fun h' => Finset.disjoint_left.mp hdisjPin
          (Finset.mem_union_left _ h') (Finset.mem_union_left _ hk)
        have hkJ : k ∉ EqJ := fun h' => Finset.disjoint_left.mp hdisjPin
          (Finset.mem_union_right _ h') (Finset.mem_union_left _ hk)
        have hk1 : k ∉ Pin1 := fun h' => Finset.disjoint_left.mp hdisj01 hk h'
        simp [hkI, hkJ, hk1]
      have hP1 : ∀ k ∈ Pin1, (if k ∈ EqI then σ x else if k ∈ EqJ then σ y
          else if k ∈ Pin1 then true else false) = true := fun k hk => by
        have hkI : k ∉ EqI := fun h' => Finset.disjoint_left.mp hdisjPin
          (Finset.mem_union_left _ h') (Finset.mem_union_right _ hk)
        have hkJ : k ∉ EqJ := fun h' => Finset.disjoint_left.mp hdisjPin
          (Finset.mem_union_right _ h') (Finset.mem_union_right _ hk)
        simp [hkI, hkJ, hk]
      have hd := (himp_dir _ h hP0 hP1).2.2
      have hjI : j₀ ∉ EqI := fun h' => Finset.disjoint_left.mp hdisjIJ h' hj₀
      simpa [hi₀, hjI, hj₀, hx] using hd
    · intro himp; exact himp_conv (σ x) (σ y) himp
  have himpC_uncond : ∀ (σ : ℕ → Bool) (x y z₀ z₁ : ℕ),
      (impC x y z₀ z₁).eval sem σ = true → (σ x = true → σ y = true) := by
    intro σ x y z₀ z₁ h hx
    have hmem := (himpC_eval σ x y z₀ z₁).mp h
    have hjI : j₀ ∉ EqI := fun h' => Finset.disjoint_left.mp hdisjIJ h' hj₀
    have := huncond _ hmem (by simp [hi₀, hx])
    simpa [hjI, hj₀] using this
  -- Build reduction instance `(G, p) ↦ I`.
  let validBG (G : BipartiteGraph) : Bool :=
    G.edges.all fun e => decide (e.1 < G.leftVars) && decide (e.2 < G.rightVars)
  let directFn (Gp : BipartiteGraph × ℕ) : Option ℕ :=
    if validBG Gp.1 then none else some 0
  let ampT (Gp : BipartiteGraph × ℕ) : ℕ := Gp.1.leftVars + Gp.1.rightVars + 2 * Gp.2 + 10
  let queryInstFn (Gp : BipartiteGraph × ℕ) : DeclaredCSP Rel :=
    let L := Gp.1.leftVars
    let R := Gp.1.rightVars
    let z₀ := L + R
    let z₁ := L + R + 1
    let T := ampT Gp
    let edgeCs := Gp.1.edges.map fun e => impC e.1 (L + e.2) z₀ z₁
    let ampCs := (List.range T).flatMap fun t =>
      [impC z₀ (L + R + 2 + t) z₀ z₁, impC (L + R + 2 + t) z₁ z₀ z₁]
    ⟨L + R + 2 + T, edgeCs ++ ampCs⟩
  let queryPrecFn (Gp : BipartiteGraph × ℕ) : ℕ := 16 * Gp.2
  let replyBoundFn (Gp : BipartiteGraph × ℕ) : ℕ :=
    Gp.1.leftVars + Gp.1.rightVars + 2 + ampT Gp + 4
  let postFn (z : (BipartiteGraph × ℕ) × ℕ) : ℕ :=
    (2 * z.2 + 2 ^ ampT z.1) / (2 * 2 ^ ampT z.1)
  -- Poly-time computability.
  let encIn := encPair encBipartite encUnary
  have hL : ComputableInPolyTime (fun Gp : BipartiteGraph × ℕ => Gp.1.leftVars) encIn encUnary :=
    encBipartite_leftVars_polyTime (ComputableInPolyTime.fst encBipartite encUnary)
  have hR : ComputableInPolyTime (fun Gp : BipartiteGraph × ℕ => Gp.1.rightVars) encIn encUnary :=
    encBipartite_rightVars_polyTime (ComputableInPolyTime.fst encBipartite encUnary)
  have hE : ComputableInPolyTime (fun Gp : BipartiteGraph × ℕ => Gp.1.edges)
      encIn (encList (encPair encNat encNat)) :=
    encBipartite_edges_polyTime (ComputableInPolyTime.fst encBipartite encUnary)
  have hvalidBG_poly : ComputableInPolyTime (fun Gp : BipartiteGraph × ℕ => validBG Gp.1)
      encIn encBool := by
    have hbody : ComputableInPolyTime
        (fun q : (BipartiteGraph × ℕ) × (ℕ × ℕ) =>
          decide (q.2.1 < q.1.1.leftVars) && decide (q.2.2 < q.1.1.rightVars))
        (encPair encIn (encPair encNat encNat)) encBool :=
      (ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.unary_to_binary.comp
          (hL.comp (ComputableInPolyTime.fst _ _)))).bool_and'
      (ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.unary_to_binary.comp (hR.comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.allWithInput hE hbody
  have hdirect_poly : ComputableInPolyTime directFn encIn (encOption encNat) :=
    hvalidBG_poly.ite' (.const none) (.const (some 0))
  have hampT_poly : ComputableInPolyTime ampT encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hL hR)
        (ComputableInPolyTime.unary_mul' (.const 2)
          (ComputableInPolyTime.snd encBipartite encUnary)))
      (.const 10)
  have himpC_poly : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => impC q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) (encConstraint encRel encNat) := by
    have hscope : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          colTag.map fun t => if t = 0 then q.1.1 else if t = 1 then q.1.2
            else if t = 2 then q.2.1 else q.2.2)
        (encPair (encPair encNat encNat) (encPair encNat encNat)) (encList encNat) := by
      refine ComputableInPolyTime.mapConst colTag fun t _ => ?_
      fin_cases t
      · exact (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _)
      · exact (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _)
      · exact (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
      · exact (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    exact encConstraint_mk_polyTime (.const r₀) hscope
  have hqueryInst_poly : ComputableInPolyTime queryInstFn encIn (encDeclaredCSP encRel) := by
    have hLb := ComputableInPolyTime.unary_to_binary.comp hL
    have hRb := ComputableInPolyTime.unary_to_binary.comp hR
    have hz0 := ComputableInPolyTime.binary_add' hLb hRb
    have hz1 := ComputableInPolyTime.binary_add' hz0 (.const 1)
    have hbase := ComputableInPolyTime.binary_add' hz0 (.const 2)
    have hnumVars : ComputableInPolyTime
        (fun Gp : BipartiteGraph × ℕ => Gp.1.leftVars + Gp.1.rightVars + 2 + ampT Gp)
        encIn encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hL hR) (.const 2))
        hampT_poly
    have hedgeCs : ComputableInPolyTime
        (fun Gp : BipartiteGraph × ℕ =>
          Gp.1.edges.map fun e => impC e.1 (Gp.1.leftVars + e.2)
            (Gp.1.leftVars + Gp.1.rightVars) (Gp.1.leftVars + Gp.1.rightVars + 1))
        encIn (encCSP encRel encNat) :=
      ComputableInPolyTime.mapWithInput hE
        (himpC_poly.comp
          ((((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).prod
              (ComputableInPolyTime.binary_add'
                (hLb.comp (ComputableInPolyTime.fst _ _))
                ((ComputableInPolyTime.snd encNat encNat).comp
                  (ComputableInPolyTime.snd _ _)))).prod
            ((hz0.comp (ComputableInPolyTime.fst _ _)).prod
              (hz1.comp (ComputableInPolyTime.fst _ _)))))
    have hampCs : ComputableInPolyTime
        (fun Gp : BipartiteGraph × ℕ =>
          (List.range (ampT Gp)).flatMap fun t =>
            [impC (Gp.1.leftVars + Gp.1.rightVars) (Gp.1.leftVars + Gp.1.rightVars + 2 + t)
              (Gp.1.leftVars + Gp.1.rightVars) (Gp.1.leftVars + Gp.1.rightVars + 1),
             impC (Gp.1.leftVars + Gp.1.rightVars + 2 + t) (Gp.1.leftVars + Gp.1.rightVars + 1)
              (Gp.1.leftVars + Gp.1.rightVars) (Gp.1.leftVars + Gp.1.rightVars + 1)])
        encIn (encCSP encRel encNat) := by
      have hrng := computableInPolyTime_rangeNat.comp hampT_poly
      have hwt : ComputableInPolyTime
          (fun q : (BipartiteGraph × ℕ) × ℕ => q.1.1.leftVars + q.1.1.rightVars + 2 + q.2)
          (encPair encIn encNat) encNat :=
        ComputableInPolyTime.binary_add' (hbase.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      have hz0' := hz0.comp (ComputableInPolyTime.fst encIn encNat)
      have hz1' := hz1.comp (ComputableInPolyTime.fst encIn encNat)
      have hc1 := himpC_poly.comp ((hz0'.prod hwt).prod (hz0'.prod hz1'))
      have hc2 := himpC_poly.comp ((hwt.prod hz1').prod (hz0'.prod hz1'))
      have hpair_list := ComputableInPolyTime.cons' hc1 (ComputableInPolyTime.cons' hc2 (.const []))
      exact ComputableInPolyTime.flatMapWithInput hrng hpair_list
    exact encDeclaredCSP_mk_polyTime encRel hnumVars
      (ComputableInPolyTime.listAppend' hedgeCs hampCs)
  have hreplyBound_poly : ComputableInPolyTime replyBoundFn encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hL hR) (.const 2))
        hampT_poly)
      (.const 4)
  have hpost_poly : ComputableInPolyTime postFn (encPair encIn encNat) encNat := by
    have hK := (computableInPolyTime_pow2.comp hampT_poly).comp
      (ComputableInPolyTime.fst encIn encNat)
    have hY := ComputableInPolyTime.snd encIn encNat
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hY) hK)
      (ComputableInPolyTime.binary_mul' (.const 2) hK)
  -- Assemble AP-reduction.
  refine APReducible.of_approx_polyTime
    (direct := directFn) (queryInst := queryInstFn) (queryPrec := queryPrecFn)
    (replyBound := replyBoundFn) (post := postFn)
    hdirect_poly hqueryInst_poly
    (ComputableInPolyTime.unary_mul' (.const 16) (ComputableInPolyTime.snd encBipartite encUnary))
    hreplyBound_poly hpost_poly
    (fun G p v hp hdir => ?_)
    (fun _ p hp _ => by dsimp only [queryPrecFn]; omega)
    (fun G p Y' hp hdir hY' => ?_)
    (fun G p Y' hp hdir hY' => ?_)
  · dsimp only [directFn] at hdir
    by_cases hv : validBG G = true
    · simp [hv] at hdir
    · have hvf : validBG G = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdir
      subst hdir
      have hnv : ¬ G.Valid := fun h => hv (List.all_eq_true.mpr fun e he => by
        obtain ⟨h1, h2⟩ := h e he; simp [h1, h2])
      rw [numBIS_of_not_valid hnv]; exact ApproxExp.of_eq rfl
  · have h1 := length_encNat_le_of_approxExp (by dsimp only [queryPrecFn]; omega) hY'
    have h2 : (encNat (numCSP arity sem (queryInstFn (G, p)))).length ≤
        (queryInstFn (G, p)).numVars + 1 := by
      by_cases hv : ValidCSP arity (queryInstFn (G, p))
      · rw [numCSP_of_valid hv, CSP.modelCountOn, length_encNat_eq_size]
        have hle : (Finset.univ.filter fun σ : Finset.range (queryInstFn (G, p)).numVars → Bool =>
            (queryInstFn (G, p)).formula.eval sem
              (fun v => if h : v ∈ Finset.range (queryInstFn (G, p)).numVars then σ ⟨v, h⟩
                else default) = true).card ≤ 2 ^ (queryInstFn (G, p)).numVars := by
          calc _ ≤ (Finset.univ : Finset (Finset.range (queryInstFn (G, p)).numVars → Bool)).card :=
              Finset.card_filter_le _ _
            _ = 2 ^ (queryInstFn (G, p)).numVars := by
              simp [Finset.card_univ, Fintype.card_bool]
        exact Nat.size_le.mpr (lt_of_le_of_lt hle (by
          rw [pow_succ]; have := Nat.two_pow_pos (queryInstFn (G, p)).numVars; omega))
      · rw [numCSP_of_not_valid hv, length_encNat_eq_size]; simp
    dsimp only [queryInstFn, replyBoundFn] at h1 h2 ⊢; omega
  · -- Core counting bounds for `numCSP arity sem (queryInstFn (G, p))`.
    have hv_bool : validBG G = true := by
      dsimp only [directFn] at hdir; by_contra h
      have hf := Bool.eq_false_iff.mpr h; simp [hf] at hdir
    have hGvalid : G.Valid := fun e he => by
      have := List.all_eq_true.mp hv_bool e he; simpa using this
    set L := G.leftVars
    set R := G.rightVars
    set T := ampT (G, p)
    set N := L + R + 2 + T
    set I := queryInstFn (G, p)
    have hIvalid : ValidCSP arity I := by
      refine ⟨fun c hc => ?_, fun v hv => ?_⟩
      · simp only [I, queryInstFn, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ⟨e, _, rfl⟩ | ⟨t, _, rfl | rfl⟩ <;> simp [impC, colTag]
      · obtain ⟨c, hc, hv_sc⟩ := List.mem_flatMap.mp hv
        simp only [I, queryInstFn, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ⟨e, he, rfl⟩ | ⟨t, ht, rfl | rfl⟩
        · obtain ⟨h1, h2⟩ := hGvalid e he
          obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hv_sc
          dsimp only [I, queryInstFn]; split_ifs <;> omega
        · obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hv_sc
          dsimp only [I, queryInstFn]; split_ifs <;> omega
        · obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hv_sc
          dsimp only [I, queryInstFn]; split_ifs <;> omega
    -- Convert `numCSP arity sem I` to `Fin N → Bool`.
    have hmc : numCSP arity sem I =
        (Finset.univ.filter fun σ : Fin N → Bool =>
          I.formula.eval sem (fun v => if h : v < N then σ ⟨v, h⟩ else false) = true).card := by
      rw [numCSP_of_valid hIvalid, CSP.modelCountOn]
      let e : (Finset.range N → Bool) ≃ (Fin N → Bool) :=
        ⟨fun σ i => σ ⟨i.val, Finset.mem_range.mpr i.2⟩,
         fun τ x => τ ⟨x.1, Finset.mem_range.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      refine Finset.card_bij (fun σ _ => e σ) (fun σ hσ => ?_)
        (fun _ _ _ _ h => e.injective h) (fun σ hσ => ?_)
      · rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, (Eq.congr_left ?_).mp hσ.2⟩
        refine CSP.eval_congr fun v _ => ?_
        by_cases h : v < N
        · have hmem : v ∈ Finset.range I.numVars := Finset.mem_range.mpr h
          simp only [h, hmem, ↓reduceDIte]; rfl
        · have hnot : v ∉ Finset.range I.numVars := by
            intro hm; exact h (Finset.mem_range.mp hm)
          simp only [h, hnot, ↓reduceDIte]; rfl
      · refine ⟨e.symm σ, ?_, e.apply_symm_apply σ⟩
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, (Eq.congr_left ?_).mp hσ.2⟩
        refine CSP.eval_congr fun v _ => ?_
        by_cases h : v < N
        · have hmem : v ∈ Finset.range I.numVars := Finset.mem_range.mpr h
          simp only [h, hmem, ↓reduceDIte]; rfl
        · have hnot : v ∉ Finset.range I.numVars := by
            intro hm; exact h (Finset.mem_range.mp hm)
          simp only [h, hnot, ↓reduceDIte]; rfl
    set Sol : Finset (Fin N → Bool) := Finset.univ.filter fun σ : Fin N → Bool =>
      I.formula.eval sem (fun v => if h : v < N then σ ⟨v, h⟩ else false) = true
    let z0i : Fin N := ⟨L + R, by omega⟩
    let z1i : Fin N := ⟨L + R + 1, by omega⟩
    let S (b0 b1 : Bool) : Finset (Fin N → Bool) :=
      Sol.filter fun σ => σ z0i = b0 ∧ σ z1i = b1
    have hpart : Sol.card = (S false true).card + (S false false).card +
        (S true true).card + (S true false).card := by
      have h1 := (Finset.card_filter_add_card_filter_not (fun σ : Fin N → Bool => σ z0i = false)
        (s := Sol)).symm
      have h2 := (Finset.card_filter_add_card_filter_not (fun σ : Fin N → Bool => σ z1i = true)
        (s := Sol.filter fun σ => σ z0i = false)).symm
      have h3 := (Finset.card_filter_add_card_filter_not (fun σ : Fin N → Bool => σ z1i = true)
        (s := Sol.filter fun σ => ¬ σ z0i = false)).symm
      have heq01 : (Sol.filter fun σ => σ z0i = false).filter (fun σ => σ z1i = true) =
          S false true := by ext σ; simp [S, and_assoc]
      have heq00 : (Sol.filter fun σ => σ z0i = false).filter (fun σ => ¬ σ z1i = true) =
          S false false := by
        ext σ; simp only [S, Finset.mem_filter, Bool.not_eq_true, and_assoc]
      have heq11 : (Sol.filter fun σ => ¬ σ z0i = false).filter (fun σ => σ z1i = true) =
          S true true := by
        ext σ; simp only [S, Finset.mem_filter, Bool.not_eq_false, and_assoc]
      have heq10 : (Sol.filter fun σ => ¬ σ z0i = false).filter (fun σ => ¬ σ z1i = true) =
          S true false := by
        ext σ; simp only [S, Finset.mem_filter, Bool.not_eq_false, Bool.not_eq_true, and_assoc]
      rw [heq01, heq00] at h2; rw [heq11, heq10] at h3
      omega
    -- (1) `(S false true).card = 2^T * numBIS G`.
    have hS01 : (S false true).card = 2 ^ T * numBIS G := by
      rw [numBIS_of_valid hGvalid]
      set BIS := ((Finset.range L).powerset ×ˢ (Finset.range R).powerset).filter
        fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)
      have hprod : ((Finset.univ : Finset (Fin T → Bool)) ×ˢ BIS).card = 2 ^ T * BIS.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      rw [← hprod]
      refine Finset.card_bij
        (fun σ _ => (fun t : Fin T => σ ⟨L + R + 2 + t.val, by omega⟩,
          ((Finset.range L).filter fun u => if h : u < N then σ ⟨u, h⟩ = true else False,
           (Finset.range R).filter fun v => if h : L + v < N then σ ⟨L + v, h⟩ = false else False)))
        (fun σ hσ => ?_) (fun σ₁ h1 σ₂ h2 heq => ?_) (fun p hp => ?_)
      · simp only [S, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨hsat, hz0, hz1⟩ := hσ
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
           Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, fun e he ⟨h1, h2⟩ => ?_⟩⟩
        obtain ⟨he1, he2⟩ := hGvalid e he
        have h1' : σ ⟨e.1, by omega⟩ = true := by
          simpa [show e.1 < N by omega] using (Finset.mem_filter.mp h1).2
        have h2' : σ ⟨L + e.2, by omega⟩ = false := by
          simpa [show L + e.2 < N by omega] using (Finset.mem_filter.mp h2).2
        have hc : impC e.1 (L + e.2) (L + R) (L + R + 1) ∈ I.formula :=
          List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hev := List.all_eq_true.mp hsat _ hc
        have himp := (himpC_01 _ e.1 (L + e.2) (L + R) (L + R + 1)
          (by simpa [z0i, show L + R < N by omega] using hz0)
          (by simpa [z1i, show L + R + 1 < N by omega] using hz1)).mp hev
        have := himp (by simpa [show e.1 < N by omega] using h1')
        simp [show L + e.2 < N by omega, h2'] at this
      · simp only [S, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨hw, hlr⟩ := Prod.mk.inj heq
        obtain ⟨hl, hr⟩ := Prod.mk.inj hlr
        funext ⟨x, hx⟩
        by_cases hxL : x < L
        · have hm := Finset.ext_iff.mp hl x
          simp only [Finset.mem_filter, Finset.mem_range, hxL, true_and, hx, ↓reduceDIte] at hm
          exact Bool.eq_iff_iff.mpr hm
        · by_cases hxR : x < L + R
          · have hm := Finset.ext_iff.mp hr (x - L)
            have hsub : L + (x - L) = x := by omega
            simp only [Finset.mem_filter, Finset.mem_range, show x - L < R by omega, true_and,
              hsub, hx, ↓reduceDIte] at hm
            cases h1x : σ₁ ⟨x, hx⟩ <;> cases h2x : σ₂ ⟨x, hx⟩ <;> simp [h1x, h2x] at hm ⊢
          · by_cases hxz0 : x = L + R
            · have : (⟨x, hx⟩ : Fin N) = z0i := Fin.ext hxz0
              rw [this, h1.2.1, h2.2.1]
            · by_cases hxz1 : x = L + R + 1
              · have : (⟨x, hx⟩ : Fin N) = z1i := Fin.ext hxz1
                rw [this, h1.2.2, h2.2.2]
              · have ht : x - (L + R + 2) < T := by omega
                have := congrFun hw ⟨x - (L + R + 2), ht⟩
                have heq' : (⟨L + R + 2 + (x - (L + R + 2)), by omega⟩ : Fin N) = ⟨x, hx⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq'] at this
      · rcases p with ⟨w, ⟨A, B⟩⟩
        rw [Finset.mem_product] at hp
        have hB := Finset.mem_filter.mp hp.2
        have hAB := Finset.mem_product.mp hB.1
        have hAsub := Finset.mem_powerset.mp hAB.1
        have hBsub := Finset.mem_powerset.mp hAB.2
        let σ : Fin N → Bool := fun x =>
          if h1 : x.val < L then decide (x.val ∈ A)
          else if h2 : x.val < L + R then !decide (x.val - L ∈ B)
          else if h3 : x.val = L + R then false
          else if h4 : x.val = L + R + 1 then true
          else w ⟨x.val - (L + R + 2), by have := x.2; dsimp only [N] at this; omega⟩
        refine ⟨σ, ?_, ?_⟩
        · simp only [S, Sol, Finset.mem_filter, Finset.mem_univ, true_and]
          have hz0 : σ z0i = false := by
            simp only [σ, z0i, show ¬ (L + R < L) by omega, show ¬ (L + R < L + R) by omega,
              ↓reduceDIte]
          have hz1 : σ z1i = true := by
            simp only [σ, z1i, show ¬ (L + R + 1 < L) by omega,
              show ¬ (L + R + 1 < L + R) by omega, show L + R + 1 ≠ L + R by omega, ↓reduceDIte]
          refine ⟨List.all_eq_true.mpr fun c hc => ?_, hz0, hz1⟩
          simp only [I, queryInstFn, List.mem_append, List.mem_map, List.mem_flatMap,
            List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
          have hz0' : (if h : L + R < N then σ ⟨L + R, h⟩ else false) = false := by
            simp [show L + R < N by omega, show ⟨L + R, by omega⟩ = z0i from rfl, hz0]
          have hz1' : (if h : L + R + 1 < N then σ ⟨L + R + 1, h⟩ else false) = true := by
            simp [show L + R + 1 < N by omega, show ⟨L + R + 1, by omega⟩ = z1i from rfl, hz1]
          rcases hc with ⟨e, he, rfl⟩ | ⟨t, ht, rfl | rfl⟩
          · rw [himpC_01 _ _ _ _ _ hz0' hz1']
            obtain ⟨he1, he2⟩ := hGvalid e he
            change e.1 < L at he1
            change e.2 < R at he2
            intro h1
            have hA : e.1 ∈ A := by
              simp only [show e.1 < N by omega, ↓reduceDIte] at h1
              dsimp only [σ] at h1
              simp only [he1, ↓reduceDIte, decide_eq_true_eq] at h1
              exact h1
            have hnotB : e.2 ∉ B := fun hB' => hB.2 e he ⟨hA, hB'⟩
            change (if h : L + e.2 < N then σ ⟨L + e.2, h⟩ else false) = true
            simp only [show L + e.2 < N by omega, ↓reduceDIte]
            dsimp only [σ]
            simp only [show ¬ (L + e.2 < L) by omega, show L + e.2 < L + R by omega,
              ↓reduceDIte, show L + e.2 - L = e.2 by omega, hnotB, decide_false, Bool.not_false]
          · rw [himpC_01 _ _ _ _ _ hz0' hz1', hz0']; simp
          · rw [himpC_01 _ _ _ _ _ hz0' hz1', hz1']; simp
        · refine Prod.ext (funext fun t => ?_) (Prod.ext ?_ ?_)
          · simp only [σ, show ¬ (L + R + 2 + t.val < L) by omega,
              show ¬ (L + R + 2 + t.val < L + R) by omega,
              show L + R + 2 + t.val ≠ L + R by omega,
              show L + R + 2 + t.val ≠ L + R + 1 by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · ext u
            by_cases hu : u < L
            · simp [σ, hu, show u < N by omega]
            · have hnotA : u ∉ A := fun h => hu (Finset.mem_range.mp (hAsub h))
              simp [hu, hnotA]
          · ext v
            by_cases hv' : v < R
            · simp only [Finset.mem_filter, Finset.mem_range, hv', true_and,
                show L + v < N by omega, ↓reduceDIte, σ, show ¬ (L + v < L) by omega,
                show L + v < L + R by omega, show L + v - L = v by omega, Bool.not_eq_false',
                decide_eq_true_eq]
            · have hnotB : v ∉ B := fun h => hv' (Finset.mem_range.mp (hBsub h))
              simp [hv', hnotB]
    -- (2) `(S false false).card ≤ 2^(L + R)`, `(S true true).card ≤ 2^(L + R)`, `(S true
    -- false).card = 0`.
    have hamp_mem : ∀ t < T,
        impC (L + R) (L + R + 2 + t) (L + R) (L + R + 1) ∈ I.formula ∧
        impC (L + R + 2 + t) (L + R + 1) (L + R) (L + R + 1) ∈ I.formula := fun t ht =>
      ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
        List.mem_cons_self⟩),
       List.mem_append_right _ (List.mem_flatMap.mpr
         ⟨t, List.mem_range.mpr ht, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
    have hS_const_bound : ∀ b : Bool, (S b b).card ≤ 2 ^ (L + R) := by
      intro b
      let proj : (Fin N → Bool) → (Fin (L + R) → Bool) := fun σ k => σ ⟨k.val, by omega⟩
      have hinj : Set.InjOn proj (S b b) := by
        intro σ₁ h1 σ₂ h2 heq
        simp only [Finset.mem_coe, S, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hforce : ∀ σ : Fin N → Bool,
            I.formula.eval sem (fun v => if h : v < N then σ ⟨v, h⟩ else false) = true →
            σ z0i = b → σ z1i = b → ∀ t (ht : t < T), σ ⟨L + R + 2 + t, by omega⟩ = b := by
          intro σ hsat hz0 hz1 t ht
          cases b
          · by_contra hnt
            have ht1 : σ ⟨L + R + 2 + t, by omega⟩ = true := Bool.eq_true_of_not_eq_false hnt
            have hev := List.all_eq_true.mp hsat _ (hamp_mem t ht).2
            have hlt_t : L + R + 2 + t < N := by omega
            have := himpC_uncond _ _ _ _ _ hev (by simpa [hlt_t] using ht1)
            have hlt_z1 : L + R + 1 < N := by omega
            simp [hlt_z1, show (⟨L + R + 1, hlt_z1⟩ : Fin N) = z1i from rfl, hz1] at this
          · have hev := List.all_eq_true.mp hsat _ (hamp_mem t ht).1
            have := himpC_uncond _ _ _ _ _ hev (by
              simp [show L + R < N by omega, show ⟨L + R, by omega⟩ = z0i from rfl, hz0])
            simpa [show L + R + 2 + t < N by omega] using this
        funext ⟨x, hx⟩
        by_cases hxLR : x < L + R
        · exact congrFun heq ⟨x, hxLR⟩
        · by_cases hxz0 : x = L + R
          · have : (⟨x, hx⟩ : Fin N) = z0i := Fin.ext hxz0
            rw [this, h1.2.1, h2.2.1]
          · by_cases hxz1 : x = L + R + 1
            · have : (⟨x, hx⟩ : Fin N) = z1i := Fin.ext hxz1
              rw [this, h1.2.2, h2.2.2]
            · have ht : x - (L + R + 2) < T := by omega
              have h1t := hforce σ₁ h1.1 h1.2.1 h1.2.2 (x - (L + R + 2)) ht
              have h2t := hforce σ₂ h2.1 h2.2.1 h2.2.2 (x - (L + R + 2)) ht
              have hx_eq : (⟨x, hx⟩ : Fin N) = ⟨L + R + 2 + (x - (L + R + 2)), by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hx_eq, h1t, h2t]
      calc (S b b).card = ((S b b).image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (L + R) → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ (L + R) := by simp [Finset.card_univ, Fintype.card_bool]
    have hS10 : (S true false).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      simp only [S, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have h0T : 0 < T := by dsimp only [T, ampT]; omega
      have h1 := himpC_uncond _ _ _ _ _ (List.all_eq_true.mp hσ.1 _ (hamp_mem 0 h0T).1)
        (by simp [show L + R < N by omega, show ⟨L + R, by omega⟩ = z0i from rfl, hσ.2.1])
      have h2 := himpC_uncond _ _ _ _ _ (List.all_eq_true.mp hσ.1 _ (hamp_mem 0 h0T).2) h1
      simp [show L + R + 1 < N by omega, show ⟨L + R + 1, by omega⟩ = z1i from rfl, hσ.2.2] at h2
    have hBIS_pos : 1 ≤ numBIS G := by
      rw [numBIS_of_valid hGvalid]
      exact Finset.card_pos.mpr ⟨(∅, ∅), by simp⟩
    have hlo : 2 ^ T * numBIS G ≤ numCSP arity sem I := by
      rw [hmc, hpart, hS01]; omega
    have hhi : numCSP arity sem I ≤ 2 ^ T * numBIS G + 2 * 2 ^ (L + R) := by
      rw [hmc, hpart, hS01, hS10]
      have h00 := hS_const_bound false
      have h11 := hS_const_bound true
      omega
    have herr : 2 * 2 ^ (L + R) * (16 * p) ≤ 2 ^ T := by
      have hp2 : p ≤ 2 ^ p := Nat.le_of_lt Nat.lt_two_pow_self
      calc 2 * 2 ^ (L + R) * (16 * p)
          = 32 * p * 2 ^ (L + R) := by ring
        _ ≤ 2 ^ 5 * 2 ^ p * 2 ^ (L + R) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hp2)
        _ = 2 ^ (L + R + p + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (by dsimp only [T, ampT]; omega)
    exact ApproxExp.of_add_err_div Nat.one_le_two_pow hBIS_pos hp hlo hhi herr hY'

end Papers.arxiv_1001_4987
