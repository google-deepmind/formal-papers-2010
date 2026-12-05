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
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FunProp

/-!
# Degree-1 `#CSP` and affine `#CSP` in `FP`

This file establishes:
1. Polynomial-time finite-alphabet lookup, `ValidCSP`, and `HasMaxDegree` checkers.
2. **Theorem 1** (`thrm:degree-1`, `dyer.tex:486-507`): `#CSP_1(Γ) ∈ FP` for every finite Boolean
   constraint language `Γ`.
3. Exact polynomial-time solution counting for dense `GF(2)` linear systems (`XORSAT.Dense`),
   extending `Cslib.Complexity.XORSAT.Dense.decide`.
4. **Theorem 12 (affine case)** (`thrm:unbounded`, `dyer.tex:911-923`): if every relation in `Γ`
   is affine, then `#CSP(Γ) ∈ FP` and `#CSP_d(Γ) ∈ FP` for every `d`.

## Main results

* `Papers.arxiv_1001_4987.computableInPolyTime_of_fintype`: any function from a finite type into
  an inhabited type is computable in polynomial time.
* `Papers.arxiv_1001_4987.thrm_degree_one`: **Theorem 1** (`#CSP_1(Γ) ∈ FP`).
* `Papers.arxiv_1001_4987.computableInPolyTime_countDense`,
  `Papers.arxiv_1001_4987.countDense_eq_numDenseSols`: exact `FP` solution counting for dense
  XOR-SAT systems.
* `Papers.arxiv_1001_4987.affine_numCSP_mem_FP`,
  `Papers.arxiv_1001_4987.affine_numCSPd_mem_FP`: affine `#CSP(Γ)` and `#CSP_d(Γ)` belong to
  `FP`.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Finite-alphabet `ComputableInPolyTime` and `ValidCSP` / `HasMaxDegree` checkers -/

/-- Any function out of a finite type `Rel` into an inhabited type `β` is computable in polynomial
time for any input/output encodings. -/
theorem computableInPolyTime_of_fintype {Rel β : Type} [Finite Rel]
    [Inhabited β] {encRel : Rel ↪ List Bool} {encB : β ↪ List Bool} (f : Rel → β) :
    ComputableInPolyTime f encRel encB := by
  classical
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let fb : β := default
  have hlist : ∀ l : List Rel,
      ComputableInPolyTime
        (fun r : Rel => (l.find? fun a => decide (r = a)).map f |>.getD fb) encRel encB := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const fb
    | cons a tl ih =>
      have hcond : ComputableInPolyTime (fun r : Rel => decide (r = a)) encRel encBool :=
        ComputableInPolyTime.id'.decide_eq' (.const a)
      refine (hcond.ite' (.const (f a)) ih).of_enc_eq fun r => ?_
      by_cases hra : r = a
      · subst hra; simp
      · simp [hra]
  refine (hlist Finset.univ.toList).of_enc_eq fun r => ?_
  have hmem : r ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ r)
  cases hf : Finset.univ.toList.find? (fun a => decide (r = a)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf r hmem)
  | some a =>
    have ha := of_decide_eq_true (List.find?_some (p := fun a => decide (r = a)) hf)
    subst ha; simp

/-- Polynomial-time computability of `CSP.vars` (`F.flatMap (·.scope)`). -/
theorem computableInPolyTime_cspVars {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars) (encCSP encRel encNat) (encList encNat) := by
  have h := ComputableInPolyTime.flatMapWithInput (encIn := encCSP encRel encNat)
    (encA := encConstraint encRel encNat) (encB := encNat)
    (f := fun (_ : CSP Rel ℕ) (c : Constraint Rel ℕ) => c.scope)
    ComputableInPolyTime.id'
    (encConstraint_scope_polyTime
      (ComputableInPolyTime.snd (encCSP encRel encNat) (encConstraint encRel encNat)))
  exact h.of_enc_eq fun F => by simp [CSP.vars]

/-- Polynomial-time checker for `ValidCSP arity I`. -/
theorem computableInPolyTime_validCSP {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) :
    ComputableInPolyTime (fun I : DeclaredCSP Rel => by classical exact decide (ValidCSP arity I))
      (encDeclaredCSP encRel) encBool := by
  classical
  have harity : ComputableInPolyTime arity encRel encUnary :=
    computableInPolyTime_of_fintype arity
  have hwf : ComputableInPolyTime
      (fun I : DeclaredCSP Rel => I.formula.all fun c => decide (c.scope.length = arity c.rel))
      (encDeclaredCSP encRel) encBool := by
    refine ComputableInPolyTime.allWithInput
      (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id') ?_
    have hlen : ComputableInPolyTime
        (fun p : DeclaredCSP Rel × Constraint Rel ℕ => p.2.scope.length)
        (encPair (encDeclaredCSP encRel) (encConstraint encRel encNat)) encUnary :=
      (ComputableInPolyTime.length encNat).comp
        (encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _))
    have har : ComputableInPolyTime
        (fun p : DeclaredCSP Rel × Constraint Rel ℕ => arity p.2.rel)
        (encPair (encDeclaredCSP encRel) (encConstraint encRel encNat)) encUnary :=
      harity.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.unary_eq' hlen har
  have hvars : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula.vars)
      (encDeclaredCSP encRel) (encList encNat) :=
    (computableInPolyTime_cspVars encRel).comp
      (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id')
  have hlt : ComputableInPolyTime
      (fun I : DeclaredCSP Rel => I.formula.vars.all fun v => decide (v < I.numVars))
      (encDeclaredCSP encRel) encBool := by
    refine ComputableInPolyTime.allWithInput hvars ?_
    have hv := ComputableInPolyTime.snd (encDeclaredCSP encRel) encNat
    have hN : ComputableInPolyTime (fun p : DeclaredCSP Rel × ℕ => p.1.numVars)
        (encPair (encDeclaredCSP encRel) encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (encDeclaredCSP_numVars_polyTime encRel (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.binary_lt' hv hN
  refine (hwf.bool_and' hlt).of_enc_eq fun I => ?_
  have hiff :
      ((I.formula.all fun c => decide (c.scope.length = arity c.rel)) &&
        (I.formula.vars.all fun v => decide (v < I.numVars))) = true ↔ ValidCSP arity I := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, validCSP_iff, CSP.WellFormed]
  by_cases hv : ValidCSP arity I
  · simp [hv, hiff.mpr hv]
  · have hfalse : ((I.formula.all fun c => decide (c.scope.length = arity c.rel)) &&
        (I.formula.vars.all fun v => decide (v < I.numVars))) = false :=
      Bool.eq_false_iff.mpr fun h => hv (hiff.mp h)
    simp [hv, hfalse]

/-- Polynomial-time checker for `HasMaxDegree d F`. -/
theorem computableInPolyTime_hasMaxDegree {Rel : Type} (encRel : Rel ↪ List Bool) (d : ℕ) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => by classical exact decide (HasMaxDegree d F))
      (encCSP encRel encNat) encBool := by
  classical
  have hvars := computableInPolyTime_cspVars encRel
  have hall : ComputableInPolyTime
      (fun F : CSP Rel ℕ =>
        F.vars.all fun v => decide ((F.vars.filter fun u => decide (u = v)).length ≤ d))
      (encCSP encRel encNat) encBool := by
    refine ComputableInPolyTime.allWithInput hvars ?_
    have hfilt : ComputableInPolyTime
        (fun p : CSP Rel ℕ × ℕ => p.1.vars.filter fun u => decide (u = p.2))
        (encPair (encCSP encRel encNat) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hvars.comp (ComputableInPolyTime.fst _ _)) ?_
      exact (ComputableInPolyTime.snd _ _).decide_eq'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length encNat).comp hfilt)
      (.const d)
  refine hall.of_enc_eq fun F => ?_
  have hiff :
      (F.vars.all fun v => decide ((F.vars.filter fun u => decide (u = v)).length ≤ d)) = true ↔
      HasMaxDegree d F := by
    simp only [List.all_eq_true, decide_eq_true_eq, hasMaxDegree_iff]
    constructor
    · intro h v
      by_cases hv : v ∈ F.vars
      · have hcnt := h v hv
        have heq : F.vars.count v = (F.vars.filter fun u => decide (u = v)).length := by
          rw [List.count_eq_length_filter]
          congr 1
        omega
      · rw [List.count_eq_zero.mpr hv]; omega
    · intro h v _
      have heq : F.vars.count v = (F.vars.filter fun u => decide (u = v)).length := by
        rw [List.count_eq_length_filter]
        congr 1
      rw [← heq]; exact h v
  by_cases hd : HasMaxDegree d F
  · simp [hd, hiff.mpr hd]
  · have hfalse := Bool.eq_false_iff.mpr fun h => hd (hiff.mp h)
    simp [hd, hfalse]

/-- Polynomial-time checker for `ValidCSPd arity d I`. -/
theorem computableInPolyTime_validCSPd {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (d : ℕ) :
    ComputableInPolyTime
      (fun I : DeclaredCSP Rel => by classical exact decide (ValidCSPd arity d I))
      (encDeclaredCSP encRel) encBool := by
  classical
  have h1 := computableInPolyTime_validCSP encRel arity
  have h2 := (computableInPolyTime_hasMaxDegree encRel d).comp
    (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id')
  refine (h1.bool_and' h2).of_enc_eq fun I => ?_
  by_cases hv : ValidCSPd arity d I
  · simp [hv, hv.1, hv.2]
  · have : ¬ (ValidCSP arity I ∧ HasMaxDegree d I.formula) := hv
    by_cases h1' : ValidCSP arity I <;> simp_all

/-! ### Polynomial-time product of a list of binary natural numbers -/

private structure ProdState where
  rem : List ℕ
  acc : ℕ

private enc_structure encProdState : ProdState where
  rem : (encList encNat),
  acc : encNat

private def prodStep (st : ProdState) : ProdState :=
  match st.rem with
  | [] => st
  | a :: tl => ⟨tl, st.acc * a⟩

private theorem length_encProdState_step_le (st : ProdState) :
    (encProdState (prodStep st)).length ≤ (encProdState st).length := by
  rcases st with ⟨rem, acc⟩
  cases rem with
  | nil => exact le_rfl
  | cons a tl =>
    have hmul : (encNat (acc * a)).length ≤ (encNat acc).length + (encNat a).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le.mpr (by
        rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self acc) (Nat.lt_size_self a))
    simp only [prodStep, encProdState_apply, encProdStateFields, length_encPair, encList_cons,
      List.length_append, length_frame]
    omega

/-- Computing the product of a list of binary-encoded natural numbers is in polynomial time. -/
theorem computableInPolyTime_listProd :
    ComputableInPolyTime (fun l : List ℕ => l.prod) (encList encNat) encNat := by
  have hstep : ComputableInPolyTime prodStep encProdState encProdState := by
    have hrem : ComputableInPolyTime (fun st : ProdState => st.rem)
        encProdState (encList encNat) := encProdState_rem_polyTime ComputableInPolyTime.id'
    have hacc : ComputableInPolyTime (fun st : ProdState => st.acc) encProdState encNat :=
      encProdState_acc_polyTime ComputableInPolyTime.id'
    have hemp : ComputableInPolyTime (fun st : ProdState => st.rem.isEmpty) encProdState encBool :=
      (ComputableInPolyTime.listIsEmpty (encA := encNat) (encL := encList encNat)).comp hrem
    have hhd : ComputableInPolyTime (fun st : ProdState => st.rem.headD 1) encProdState encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 1).comp hrem
    have htl : ComputableInPolyTime (fun st : ProdState => st.rem.tail)
        encProdState (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp hrem
    have hbranch : ComputableInPolyTime
        (fun st : ProdState => (⟨st.rem.tail, st.acc * st.rem.headD 1⟩ : ProdState))
        encProdState encProdState :=
      encProdState_mk_polyTime htl (ComputableInPolyTime.binary_mul' hacc hhd)
    refine (hemp.ite' ComputableInPolyTime.id' hbranch).of_enc_eq fun ⟨rem, acc⟩ => ?_
    cases rem <;> rfl
  have hiter : ComputableInPolyTime
      (fun l : List ℕ => prodStep^[l.length] ⟨l, 1⟩) (encList encNat) encProdState :=
    ComputableInPolyTime.iterate_of_bounded_growth
      (ComputableInPolyTime.length encNat)
      (encProdState_mk_polyTime ComputableInPolyTime.id' (.const 1))
      hstep (growth := 0) (fun st => by simpa using length_encProdState_step_le st)
  have hres := encProdState_acc_polyTime hiter
  have hloop : ∀ (l : List ℕ) (acc : ℕ), (prodStep^[l.length] ⟨l, acc⟩).acc = acc * l.prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc
      rw [List.length_cons, Function.iterate_succ_apply, prodStep, ih, List.prod_cons, mul_assoc]
  refine hres.of_enc_eq fun l => ?_
  rw [hloop l 1, one_mul]

/-! ### Theorem 1 (`thrm:degree-1`): `#CSP_1(Γ) ∈ FP` -/

private theorem modelCountOn_of_nodup_vars {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) :
    ∀ (F : CSP Rel ℕ) (S : Finset ℕ),
      F.WellFormed arity → F.vars.toFinset ⊆ S → F.vars.Nodup →
      F.modelCountOn sem S =
        2 ^ (S.card - F.vars.length) * (F.map fun c => (langRel arity sem c.rel).card).prod := by
  intro F
  induction F with
  | nil =>
    intro S _ _ _
    simp only [CSP.modelCountOn, CSP.eval, List.all_nil, Finset.filter_true, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, CSP.vars, List.flatMap_nil,
      List.length_nil, Nat.sub_zero, List.map_nil, List.prod_nil, mul_one]
  | cons c rest ih =>
    intro S hwf hsub hnd
    have hvars_eq : CSP.vars (c :: rest) = c.scope ++ CSP.vars rest := rfl
    rw [hvars_eq] at hsub hnd
    have hnd_c : c.scope.Nodup := (List.nodup_append.mp hnd).1
    have hnd_r : (CSP.vars rest).Nodup := (List.nodup_append.mp hnd).2.1
    have hdisj_l : ∀ v ∈ c.scope, v ∉ CSP.vars rest :=
      fun v hv1 hv2 => (List.nodup_append.mp hnd).2.2 v hv1 v hv2 rfl
    have hwf_c : c.scope.length = arity c.rel := hwf c (List.mem_cons_self ..)
    have hwf_r : CSP.WellFormed arity rest := fun c' hc' => hwf c' (List.mem_cons_of_mem c hc')
    let S₁ : Finset ℕ := c.scope.toFinset
    let S₂ : Finset ℕ := S \ S₁
    have hS₁_sub : S₁ ⊆ S := fun v hv => hsub (by simp [List.mem_toFinset.mp hv])
    have hS₁_card : S₁.card = c.scope.length := List.toFinset_card_of_nodup hnd_c
    have hS₂_sub : (CSP.vars rest).toFinset ⊆ S₂ := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨hsub (by simp [List.mem_toFinset.mp hv]), fun hv1 => ?_⟩
      exact hdisj_l v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv)
    have hS₂_card : S₂.card = S.card - c.scope.length := by
      rw [← hS₁_card]; exact Finset.card_sdiff_of_subset hS₁_sub
    let hsplit : (S → Bool) ≃ (S₁ → Bool) × (S₂ → Bool) :=
      { toFun := fun σ => (fun x => σ ⟨x.1, hS₁_sub x.2⟩, fun y => σ ⟨y.1,
        (Finset.mem_sdiff.mp y.2).1⟩)
        invFun := fun p z =>
          if h : z.1 ∈ S₁ then p.1 ⟨z.1, h⟩ else p.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, h⟩⟩
        left_inv := fun σ => by
          funext z; by_cases h : z.1 ∈ S₁ <;> simp [h]
        right_inv := fun ⟨σ₁, σ₂⟩ => by
          ext x
          · simp [x.2]
          · have hx : x.1 ∉ S₁ := (Finset.mem_sdiff.mp x.2).2
            simp [hx] }
    have hcard_split : CSP.modelCountOn sem (c :: rest) S =
        (Finset.univ.filter fun σ₁ : S₁ → Bool =>
          c.eval sem (fun v => if h : v ∈ S₁ then σ₁ ⟨v, h⟩ else false) = true).card *
        CSP.modelCountOn sem rest S₂ := by
      rw [CSP.modelCountOn, CSP.modelCountOn, ← Finset.card_product]
      refine Finset.card_bij (fun σ _ => hsplit σ) (fun σ hσ => ?_)
        (fun _ _ _ _ h => hsplit.injective h) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, CSP.eval, List.all_cons,
          Bool.and_eq_true] at hσ
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
        · refine (Eq.congr_left ?_).mp hσ.1
          simp only [Constraint.eval]
          congr 1
          refine List.map_congr_left fun v hv => ?_
          have hv1 : v ∈ S₁ := List.mem_toFinset.mpr hv
          have hvS : v ∈ S := hS₁_sub hv1
          simp [hsplit, hv1, hvS]
        · refine (Eq.congr_left ?_).mp hσ.2
          refine CSP.eval_congr fun v hv => ?_
          have hv2 : v ∈ S₂ := hS₂_sub (List.mem_toFinset.mpr hv)
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hv2).1
          simp [hsplit, hv2, hvS]
      · refine ⟨hsplit.symm p, ?_, hsplit.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CSP.eval, List.all_cons,
          Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · refine (Eq.congr_left ?_).mp hp.1
          simp only [Constraint.eval]
          congr 1
          refine List.map_congr_left fun v hv => ?_
          have hv1 : v ∈ S₁ := List.mem_toFinset.mpr hv
          have hvS : v ∈ S := hS₁_sub hv1
          simp [hsplit, hv1, hvS]
        · refine (Eq.congr_left ?_).mp hp.2
          refine CSP.eval_congr fun v hv => ?_
          have hv2 : v ∈ S₂ := hS₂_sub (List.mem_toFinset.mpr hv)
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hv2).1
          have hv1 : v ∉ S₁ := (Finset.mem_sdiff.mp hv2).2
          simp [hsplit, hv1, hv2, hvS]
    -- Count satisfying assignments to `S₁`: bijection with `langRel arity sem c.rel`.
    let eScope : Fin (arity c.rel) ≃ S₁ :=
      Equiv.ofBijective
        (fun i : Fin (arity c.rel) =>
          ⟨c.scope[i.val]'(hwf_c.symm ▸ i.2), List.mem_toFinset.mpr (List.getElem_mem _)⟩)
        ⟨fun i j hij => by
          have hv : c.scope[i.val]'(hwf_c.symm ▸ i.2) = c.scope[j.val]'(hwf_c.symm ▸ j.2) :=
            congrArg Subtype.val hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_c).mp hv),
         fun y => by
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp y.2)
          exact ⟨⟨i, hwf_c ▸ hi⟩, Subtype.ext hget⟩⟩
    have heScope_apply : ∀ i : Fin (arity c.rel),
        eScope i = ⟨c.scope[i.val]'(hwf_c.symm ▸ i.2),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩ := fun _ => rfl
    have hc_card :
        (Finset.univ.filter fun σ₁ : S₁ → Bool =>
          c.eval sem (fun v => if h : v ∈ S₁ then σ₁ ⟨v, h⟩ else false) = true).card =
        (langRel arity sem c.rel).card := by
      let e := (eScope.arrowCongr (Equiv.refl Bool)).symm
      have hev : ∀ σ₁ : S₁ → Bool,
          c.eval sem (fun v => if h : v ∈ S₁ then σ₁ ⟨v, h⟩ else false) =
            sem c.rel (List.ofFn (e σ₁)) := fun σ₁ => by
        simp only [Constraint.eval]
        congr 1
        refine List.ext_getElem (by simp [hwf_c]) fun i hi1 hi2 => ?_
        have hi : i < c.scope.length := by simpa using hi1
        have hm : c.scope[i]'hi ∈ S₁ := List.mem_toFinset.mpr (List.getElem_mem hi)
        simp only [List.getElem_map, List.getElem_ofFn, hm, ↓reduceDIte, e, Equiv.arrowCongr_symm,
          Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
          Function.comp_apply, heScope_apply]
      refine Finset.card_bij (fun σ₁ _ => e σ₁) (fun σ₁ hσ₁ => ?_)
        (fun _ _ _ _ h => e.injective h) (fun a ha => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁
        rw [mem_langRel, ← hev σ₁]; exact hσ₁
      · refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hev, e.apply_symm_apply]
        exact mem_langRel.mp ha
    rw [hcard_split, hc_card, ih S₂ hwf_r hS₂_sub hnd_r, hS₂_card, List.map_cons, List.prod_cons,
      hvars_eq, List.length_append, Nat.sub_sub]
    ring

/-- **Theorem 1** (`thrm:degree-1`, `dyer.tex:486-507`): for every finite Boolean constraint
language `Γ`, `#CSP_1(Γ)` is in `FP`. -/
theorem thrm_degree_one {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    numCSPd 1 arity sem ∈ FP (encDeclaredCSP encRel) := by
  classical
  have hvalid := computableInPolyTime_validCSPd encRel arity 1
  have hcardRel : ComputableInPolyTime (fun r : Rel => (langRel arity sem r).card)
      encRel encNat :=
    computableInPolyTime_of_fintype _
  have hcards : ComputableInPolyTime
      (fun I : DeclaredCSP Rel => I.formula.map fun c => (langRel arity sem c.rel).card)
      (encDeclaredCSP encRel) (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id')
      (hcardRel.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)))
  have hprod := computableInPolyTime_listProd.comp hcards
  have hvlen : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.formula.vars.length)
      (encDeclaredCSP encRel) encUnary :=
    (ComputableInPolyTime.length encNat).comp
      ((computableInPolyTime_cspVars encRel).comp
        (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id'))
  have hfree : ComputableInPolyTime (fun I : DeclaredCSP Rel => I.numVars - I.formula.vars.length)
      (encDeclaredCSP encRel) encUnary :=
    ComputableInPolyTime.unary_sub'
      (encDeclaredCSP_numVars_polyTime encRel ComputableInPolyTime.id') hvlen
  have hpow : ComputableInPolyTime
      (fun I : DeclaredCSP Rel => 2 ^ (I.numVars - I.formula.vars.length))
      (encDeclaredCSP encRel) encNat :=
    ComputableInPolyTime.binary_pow' (.const 2) hfree
  have hval := ComputableInPolyTime.binary_mul' hpow hprod
  refine (hvalid.ite' hval (.const 0)).of_enc_eq fun I => ?_
  congr 1
  by_cases hv : ValidCSPd arity 1 I
  · rw [numCSPd_of_valid hv]
    simp only [hv, decide_true, ↓reduceIte]
    have hnd : I.formula.vars.Nodup := List.nodup_iff_count_le_one.mpr hv.2
    have hsub : I.formula.vars.toFinset ⊆ Finset.range I.numVars := fun v hmem =>
      Finset.mem_range.mpr (hv.1.2 v (List.mem_toFinset.mp hmem))
    have hmc := modelCountOn_of_nodup_vars arity sem I.formula (Finset.range I.numVars)
      hv.1.1 hsub hnd
    rw [Finset.card_range] at hmc
    rw [hmc]
    rfl
  · rw [numCSPd_of_not_valid hv]
    simp [hv]

/-! ### Exact `FP` solution counting for dense XOR-SAT (`XORSAT.Dense`) -/

/-- Number of length-`n` Boolean solutions to a dense XOR-SAT system `F`. -/
noncomputable def numDenseSols (n : ℕ) (F : XORSAT.Dense.System) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin n → Bool => XORSAT.Dense.Holds F (List.ofFn a)).card

private structure CountState where
  rows : XORSAT.Dense.System
  free : ℕ

private enc_structure encCountState : CountState where
  rows : XORSAT.Dense.encSystem,
  free : encUnary

/-- One elimination column tracking the number of free (unpivoted) variables. -/
private def countStep (st : CountState) : CountState :=
  ⟨XORSAT.Dense.step st.rows,
    if st.rows.any (fun e => e.coeffs.headD false) then st.free else st.free + 1⟩

/-- Exact solution counter for dense `GF(2)` linear systems (`0` on malformed row widths or
inconsistent systems, `2 ^ free` otherwise). -/
def countDense (q : XORSAT.Dense.Input) : ℕ :=
  if q.rows.all (fun e => decide (e.coeffs.length = q.width)) then
    let res := countStep^[q.width] ⟨q.rows, 0⟩
    if res.rows.all (fun e => !e.rhs) then 2 ^ res.free else 0
  else 0

private theorem dot_cons_dense (e : XORSAT.Dense.Row) (b : Bool) (a : List Bool) :
    XORSAT.Dense.dot e.coeffs (b :: a) =
      e.coeffs.headD false * b + XORSAT.Dense.dot e.coeffs.tail a := by
  cases e.coeffs <;> rfl

private theorem numDenseSols_step {n : ℕ} {F : XORSAT.Dense.System}
    (hF : XORSAT.Dense.Width (n + 1) F) :
    numDenseSols (n + 1) F =
      (if F.any (fun e => e.coeffs.headD false) then 1 else 2) *
        numDenseSols n (XORSAT.Dense.step F) := by
  classical
  cases hfind : F.find? (fun r => r.coeffs.headD false) with
  | none =>
    have hz : ∀ r ∈ F, r.coeffs.headD false = false := fun r hr =>
      Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)
    have hany : F.any (fun e => e.coeffs.headD false) = false := by
      rw [List.any_eq_false]; intro r hr; rw [hz r hr]; decide
    have hstep : XORSAT.Dense.step F = F.map (fun r => ⟨r.coeffs.tail, r.rhs⟩) := by
      simp only [XORSAT.Dense.step, hfind, Option.getD_none]
      refine List.map_congr_left fun r hr => ?_
      dsimp only [XORSAT.Dense.clear]
      rw [hz r hr]
      rfl
    rw [hany]; simp only [Bool.false_eq_true, ↓reduceIte, numDenseSols, hstep]
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun a => (a 0, fun i => a i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun a => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, a⟩ => by ext <;> simp }
    have hcard :
        (Finset.univ.filter fun a : Fin (n + 1) → Bool =>
          XORSAT.Dense.Holds F (List.ofFn a)).card =
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter fun a : Fin n → Bool =>
          XORSAT.Dense.Holds (F.map fun r => ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn a))).card := by
      refine Finset.card_bij (fun a _ => e a) (fun a ha => ?_)
        (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, e,
          Equiv.coe_fn_mk, XORSAT.Dense.Holds, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        have h1 := ha r hr
        rw [List.ofFn_succ, dot_cons_dense, hz r hr] at h1
        simpa [← Bool.zero_eq_false] using h1
      · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          XORSAT.Dense.Holds, List.mem_map] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun r hr => ?_⟩
        have h2 := hp ⟨r.coeffs.tail, r.rhs⟩ ⟨r, hr, rfl⟩
        rw [List.ofFn_succ, dot_cons_dense, hz r hr]
        simpa [e, ← Bool.zero_eq_false] using h2
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  | some p =>
    have hpmem : p ∈ F := List.mem_of_find?_eq_some hfind
    have hp : p.coeffs.headD false = true :=
      List.find?_some (p := fun r : XORSAT.Dense.Row => r.coeffs.headD false) hfind
    have hany : F.any (fun e => e.coeffs.headD false) = true :=
      List.any_eq_true.mpr ⟨p, hpmem, hp⟩
    have hstep : XORSAT.Dense.step F = F.map (XORSAT.Dense.clear p) := by
      simp only [XORSAT.Dense.step, hfind, Option.getD_some]
    rw [hany]; simp only [↓reduceIte, one_mul, numDenseSols, hstep]
    refine Finset.card_bij
      (fun (a : Fin (n + 1) → Bool) _ => fun i : Fin n => a i.succ)
      (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ heq => ?_) (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      have hpa := ha p hpmem
      have hra := ha r hr
      rw [List.ofFn_succ] at hpa hra
      exact (XORSAT.Dense.clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm)
        (a 0) (List.ofFn fun i => a i.succ) hp hpa).mpr hra
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      have htail : (List.ofFn fun i : Fin n => a₁ i.succ) =
        (List.ofFn fun i : Fin n => a₂ i.succ) :=
        congrArg List.ofFn heq
      have hp1 := ha₁ p hpmem
      have hp2 := ha₂ p hpmem
      rw [List.ofFn_succ, dot_cons_dense, hp, show (true : Bool) = 1 from rfl, one_mul] at hp1 hp2
      rw [htail] at hp1
      have h0 : a₁ 0 = a₂ 0 := by
        have halg : ∀ x y d : Bool, x + d = y + d → x = y := by decide
        exact halg _ _ _ (hp1.trans hp2.symm)
      funext i
      exact Fin.cases h0 (fun j => congrFun heq j) i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      let c : Bool := p.rhs + XORSAT.Dense.dot p.coeffs.tail (List.ofFn b)
      refine ⟨Fin.cons c b, ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpc : XORSAT.Dense.dot p.coeffs (c :: List.ofFn b) = p.rhs := by
        rw [dot_cons_dense, hp]
        change p.rhs + XORSAT.Dense.dot p.coeffs.tail (List.ofFn b) +
          XORSAT.Dense.dot p.coeffs.tail (List.ofFn b) = p.rhs
        rw [add_assoc, BooleanRing.add_self, add_zero]
      intro r hr
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      exact (XORSAT.Dense.clear_holds_iff p r ((hF r hr).trans (hF p hpmem).symm)
        c (List.ofFn b) hp hpc).mp (hb _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

/-- `countDense` computes the exact number of solutions of any well-formed dense XOR-SAT system. -/
theorem countDense_eq_numDenseSols (q : XORSAT.Dense.Input)
    (hw : XORSAT.Dense.Width q.width q.rows) :
    countDense q = numDenseSols q.width q.rows := by
  classical
  have hgen : ∀ (n k : ℕ) (F : XORSAT.Dense.System), XORSAT.Dense.Width n F →
      let res := countStep^[n] ⟨F, k⟩
      (if res.rows.all (fun e => !e.rhs) then 2 ^ res.free else 0) =
        2 ^ k * numDenseSols n F := by
    intro n
    induction n with
    | zero =>
      intro k F hF
      simp only [Function.iterate_zero_apply, numDenseSols]
      by_cases hall : F.all (fun e => !e.rhs) = true
      · simp only [hall, ↓reduceIte]
        have hholds : ∀ a : Fin 0 → Bool, XORSAT.Dense.Holds F (List.ofFn a) := fun a e he => by
          have hc : e.coeffs = [] := List.eq_nil_of_length_eq_zero (hF e he)
          have hr : e.rhs = false := by
            have := List.all_eq_true.mp hall e he
            simpa using this
          simp [XORSAT.Dense.dot, hc, hr]
        have hflt : (Finset.univ.filter fun a : Fin 0 → Bool =>
            XORSAT.Dense.Holds F (List.ofFn a)) = Finset.univ :=
          Finset.filter_true_of_mem fun a _ => hholds a
        rw [hflt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one]
      · have hfalse := Bool.eq_false_iff.mpr hall
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hex : ∃ e ∈ F, e.rhs = true := by
          have := hfalse
          rw [List.all_eq_false] at this
          obtain ⟨e, he, hne⟩ := this
          exact ⟨e, he, by cases hr : e.rhs <;> simp_all⟩
        obtain ⟨e, he, hr⟩ := hex
        have hemp : (Finset.univ.filter fun a : Fin 0 → Bool =>
            XORSAT.Dense.Holds F (List.ofFn a)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a _ h
          have h1 := h e he
          have hc : e.coeffs = [] := List.eq_nil_of_length_eq_zero (hF e he)
          simp [XORSAT.Dense.dot, hc, hr] at h1
        rw [hemp, Finset.card_empty, mul_zero]
    | succ n ih =>
      intro k F hF
      rw [Function.iterate_succ_apply]
      dsimp only [countStep]
      rw [ih _ _ (XORSAT.Dense.width_step hF), numDenseSols_step hF]
      cases F.any (fun e => e.coeffs.headD false)
      · simp only [Bool.false_eq_true, ↓reduceIte, pow_succ]; ring
      · simp only [↓reduceIte, one_mul]
  have hall : q.rows.all (fun e => decide (e.coeffs.length = q.width)) = true :=
    List.all_eq_true.mpr fun e he => decide_eq_true (hw e he)
  simp only [countDense, hall, ↓reduceIte]
  simpa only [pow_zero, one_mul] using hgen q.width 0 q.rows hw

private theorem clear_dense_polyTime : ComputableInPolyTime
    (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row => XORSAT.Dense.clear q.1 q.2)
    (encPair XORSAT.Dense.encRow XORSAT.Dense.encRow) XORSAT.Dense.encRow := by
  let encP := encPair XORSAT.Dense.encRow XORSAT.Dense.encRow
  have hc1 := XORSAT.Dense.encRow_coeffs_polyTime (ComputableInPolyTime.fst XORSAT.Dense.encRow
    XORSAT.Dense.encRow)
  have hc2 := XORSAT.Dense.encRow_coeffs_polyTime (ComputableInPolyTime.snd XORSAT.Dense.encRow
    XORSAT.Dense.encRow)
  have hr1 := XORSAT.Dense.encRow_rhs_polyTime (ComputableInPolyTime.fst XORSAT.Dense.encRow
    XORSAT.Dense.encRow)
  have hr2 := XORSAT.Dense.encRow_rhs_polyTime (ComputableInPolyTime.snd XORSAT.Dense.encRow
    XORSAT.Dense.encRow)
  have hcond : ComputableInPolyTime
      (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row => q.2.coeffs.headD false) encP encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hc2
  have ht1 : ComputableInPolyTime
      (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row => q.1.coeffs.tail) encP encBits :=
    (ComputableInPolyTime.bitsTail).comp hc1
  have ht2 : ComputableInPolyTime
      (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row => q.2.coeffs.tail) encP encBits :=
    (ComputableInPolyTime.bitsTail).comp hc2
  have hzip : ComputableInPolyTime
      (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row =>
        q.2.coeffs.tail.zipWith Bool.xor q.1.coeffs.tail) encP encBits :=
    ComputableInPolyTime.bitsZipWithInput Bool.xor ht2 ht1
  have hxor : ComputableInPolyTime
      (fun q : XORSAT.Dense.Row × XORSAT.Dense.Row => q.2.rhs ^^ q.1.rhs) encP encBool :=
    ComputableInPolyTime.bool_xor.comp (hr2.prod hr1)
  have hthen := XORSAT.Dense.encRow_mk_polyTime hzip hxor
  have helse := XORSAT.Dense.encRow_mk_polyTime ht2 hr2
  exact hcond.ite' hthen helse

private theorem step_dense_polyTime :
    ComputableInPolyTime XORSAT.Dense.step XORSAT.Dense.encSystem XORSAT.Dense.encSystem := by
  have hhead : ComputableInPolyTime
      (fun p : XORSAT.Dense.System × XORSAT.Dense.Row => p.2.coeffs.headD false)
      (encPair XORSAT.Dense.encSystem XORSAT.Dense.encRow) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (XORSAT.Dense.encRow_coeffs_polyTime
        (ComputableInPolyTime.snd XORSAT.Dense.encSystem XORSAT.Dense.encRow))
  have hfind : ComputableInPolyTime
      (fun F : XORSAT.Dense.System => F.find? fun e => e.coeffs.headD false)
      XORSAT.Dense.encSystem (encOption XORSAT.Dense.encRow) :=
    ComputableInPolyTime.findWithInput ComputableInPolyTime.id' hhead
  have hp : ComputableInPolyTime
      (fun F : XORSAT.Dense.System => (F.find? fun e => e.coeffs.headD false).getD ⟨[], false⟩)
      XORSAT.Dense.encSystem XORSAT.Dense.encRow :=
    ((ComputableInPolyTime.optionGetD XORSAT.Dense.encRow).comp
      (hfind.prod (.const (⟨[], false⟩ : XORSAT.Dense.Row)))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput .id'
    (clear_dense_polyTime.comp
      ((hp.comp (ComputableInPolyTime.fst XORSAT.Dense.encSystem XORSAT.Dense.encRow)).prod
        (ComputableInPolyTime.snd XORSAT.Dense.encSystem XORSAT.Dense.encRow)))

/-- Exact solution counting for dense XOR-SAT is in `FP`. -/
theorem computableInPolyTime_countDense :
    ComputableInPolyTime countDense XORSAT.Dense.encInput encNat := by
  have hstep : ComputableInPolyTime countStep encCountState encCountState := by
    have hrows : ComputableInPolyTime (fun st : CountState => st.rows)
        encCountState XORSAT.Dense.encSystem :=
      encCountState_rows_polyTime ComputableInPolyTime.id'
    have hfree : ComputableInPolyTime (fun st : CountState => st.free) encCountState encUnary :=
      encCountState_free_polyTime ComputableInPolyTime.id'
    have hany : ComputableInPolyTime
        (fun st : CountState => st.rows.any fun e => e.coeffs.headD false)
        encCountState encBool := by
      refine ComputableInPolyTime.anyWithInput hrows ?_
      have hc : ComputableInPolyTime (fun p : CountState × XORSAT.Dense.Row => p.2.coeffs)
          (encPair encCountState XORSAT.Dense.encRow) encBits :=
        XORSAT.Dense.encRow_coeffs_polyTime
          (ComputableInPolyTime.snd encCountState XORSAT.Dense.encRow)
      exact (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hc
    exact encCountState_mk_polyTime (step_dense_polyTime.comp hrows)
      (hany.ite' hfree (ComputableInPolyTime.unary_add' hfree (.const 1)))
  have hlen : ∀ st : CountState,
      (encCountState (countStep st)).length ≤ (encCountState st).length + 1 := by
    intro st
    have hs := XORSAT.Dense.length_step_le st.rows
    simp only [countStep, encCountState_apply, encCountStateFields, length_encPair, encUnary_apply]
    split_ifs <;> simp only [List.length_replicate] <;> omega
  have hwidth := XORSAT.Dense.encInput_width_polyTime
    (ComputableInPolyTime.id' (encIn := XORSAT.Dense.encInput))
  have hrowsIn := XORSAT.Dense.encInput_rows_polyTime
    (ComputableInPolyTime.id' (encIn := XORSAT.Dense.encInput))
  have hloop : ComputableInPolyTime
      (fun q : XORSAT.Dense.Input => countStep^[q.width] ⟨q.rows, 0⟩)
      XORSAT.Dense.encInput encCountState :=
    ComputableInPolyTime.iterate_of_bounded_growth
      hwidth (encCountState_mk_polyTime hrowsIn (.const 0)) hstep (growth := 1) hlen
  have hvalid : ComputableInPolyTime
      (fun q : XORSAT.Dense.Input => q.rows.all fun e => decide (e.coeffs.length = q.width))
      XORSAT.Dense.encInput encBool := by
    refine ComputableInPolyTime.allWithInput hrowsIn ?_
    have hclen := ComputableInPolyTime.length_bits.comp
      (XORSAT.Dense.encRow_coeffs_polyTime
        (ComputableInPolyTime.snd XORSAT.Dense.encInput XORSAT.Dense.encRow))
    have hw := hwidth.comp (ComputableInPolyTime.fst XORSAT.Dense.encInput XORSAT.Dense.encRow)
    exact ComputableInPolyTime.unary_eq' hclen hw
  have hconsSys : ComputableInPolyTime (fun F : XORSAT.Dense.System => F.all fun e => !e.rhs)
      XORSAT.Dense.encSystem encBool := by
    refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
    exact ComputableInPolyTime.bool_not.comp
      (XORSAT.Dense.encRow_rhs_polyTime
        (ComputableInPolyTime.snd XORSAT.Dense.encSystem XORSAT.Dense.encRow))
  have hcons : ComputableInPolyTime
      (fun q : XORSAT.Dense.Input =>
        (countStep^[q.width] ⟨q.rows, 0⟩).rows.all fun e => !e.rhs)
      XORSAT.Dense.encInput encBool :=
    hconsSys.comp (encCountState_rows_polyTime hloop)
  have hpow : ComputableInPolyTime
      (fun q : XORSAT.Dense.Input => 2 ^ (countStep^[q.width] ⟨q.rows, 0⟩).free)
      XORSAT.Dense.encInput encNat :=
    ComputableInPolyTime.binary_pow' (.const 2) (encCountState_free_polyTime hloop)
  exact hvalid.ite' (hcons.ite' hpow (.const 0)) (.const 0)

/-! ### Theorem 12 (Affine Case): Affine `#CSP(Γ)` and `#CSP_d(Γ)` in `FP` -/

/-- Dot product over `GF(2)` with an indicator-parity row equals the XOR sum along `idxs`. -/
private theorem dot_parity_row {n : ℕ} (idxs : List ℕ) (hidxs : ∀ v ∈ idxs, v < n)
    (a : Fin n → Bool) :
    XORSAT.Dense.dot
      ((List.range n).map fun j => decide ((idxs.filter fun v => decide (v = j)).length % 2 = 1))
      (List.ofFn a) =
    (idxs.map fun v => if hv : v < n then a ⟨v, hv⟩ else false).sum := by
  have hdot_fin : ∀ {m : ℕ} (f g : Fin m → Bool),
      XORSAT.Dense.dot (List.ofFn f) (List.ofFn g) = ∑ i : Fin m, f i * g i := by
    intro m
    induction m with
    | zero => intro f g; simp [XORSAT.Dense.dot, Bool.zero_eq_false]
    | succ m ih =>
      intro f g
      rw [List.ofFn_succ, List.ofFn_succ, XORSAT.Dense.dot, ih, Fin.sum_univ_succ]
  have hmap_eq : ∀ l : List ℕ,
      ((List.range n).map fun j =>
        decide ((l.filter fun v => decide (v = j)).length % 2 = 1)) =
      List.ofFn (fun j : Fin n =>
        decide ((l.filter fun v => decide (v = j.val)).length % 2 = 1)) := fun l =>
    List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [hmap_eq idxs, hdot_fin]
  induction idxs with
  | nil =>
    simp only [List.filter_nil, List.length_nil, Nat.zero_mod, zero_ne_one, decide_false,
      ← Bool.zero_eq_false, zero_mul, Finset.sum_const_zero, List.map_nil, List.sum_nil]
  | cons u tl ih =>
    have hu : u < n := hidxs u (List.mem_cons_self ..)
    have htl : ∀ v ∈ tl, v < n := fun v hv => hidxs v (List.mem_cons_of_mem u hv)
    have hdec : ∀ j : Fin n,
        decide (((u :: tl).filter fun v => decide (v = j.val)).length % 2 = 1) =
          decide (u = j.val) + decide ((tl.filter fun v => decide (v = j.val)).length % 2 = 1) := by
      intro j
      by_cases huj : u = j.val
      · simp only [List.filter_cons, huj, decide_true, ↓reduceIte, List.length_cons]
        have hmod : ((List.filter (fun v => decide (v = j.val)) tl).length % 2 = 0) ∨
            ((List.filter (fun v => decide (v = j.val)) tl).length % 2 = 1) := by omega
        rcases hmod with h0 | h1
        · have h1' : ((List.filter (fun v => decide (v = j.val)) tl).length + 1) % 2 = 1 := by omega
          simp [h0, h1', Bool.zero_eq_false]
        · have h0' : ((List.filter (fun v => decide (v = j.val)) tl).length + 1) % 2 = 0 := by omega
          simp [h0', h1, BooleanRing.add_self, Bool.zero_eq_false]
      · simp [huj, Bool.zero_eq_false]
    simp_rw [hdec, add_mul, Finset.sum_add_distrib]
    rw [ih htl, List.map_cons, List.sum_cons, dite_eq_left_of_eq_true (eq_true hu)]
    congr 1
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp [show (true : Bool) = 1 from rfl]
    · intro j _ hne
      have hne' : u ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [hne', ← Bool.zero_eq_false]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 12 (affine case)**: if every relation in a finite Boolean constraint language `Γ` is
affine, then `#CSP(Γ) ∈ FP`. -/
theorem affine_numCSP_mem_FP {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (haff : ∀ r : Rel, IsAffine (langRel arity sem r)) :
    numCSP arity sem ∈ FP (encDeclaredCSP encRel) := by
  classical
  choose sysOf hsysOf using haff
  let eqData : Rel → List (List ℕ × Bool) := fun r =>
    (sysOf r).map fun eq => (eq.vars.map Fin.val, eq.rhs)
  have heqData : ComputableInPolyTime eqData encRel
      (encList (encPair (encList encUnary) encBool)) :=
    computableInPolyTime_of_fintype eqData
  let compileRow : (ℕ × List ℕ) × (List ℕ × Bool) → XORSAT.Dense.Row := fun p =>
    let n := p.1.1
    let scope := p.1.2
    let idxs := p.2.1
    let rhs := p.2.2
    let vars := idxs.map fun k => scope.getD k 0
    let coeffs := (List.range n).map fun j =>
      decide ((vars.filter fun v => decide (v = j)).length % 2 = 1)
    ⟨coeffs, rhs⟩
  have hcompileRow : ComputableInPolyTime compileRow
      (encPair (encPair encUnary (encList encNat)) (encPair (encList encUnary) encBool))
      XORSAT.Dense.encRow := by
    let encIn := encPair (encPair encUnary (encList encNat)) (encPair (encList encUnary) encBool)
    have hn : ComputableInPolyTime (fun p : (ℕ × List ℕ) × (List ℕ × Bool) => p.1.1)
        encIn encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encNat)).comp (ComputableInPolyTime.fst _ _)
    have hscope : ComputableInPolyTime (fun p : (ℕ × List ℕ) × (List ℕ × Bool) => p.1.2)
        encIn (encList encNat) :=
      (ComputableInPolyTime.snd encUnary (encList encNat)).comp (ComputableInPolyTime.fst _ _)
    have hidxs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × (List ℕ × Bool) => p.2.1)
        encIn (encList encUnary) :=
      (ComputableInPolyTime.fst (encList encUnary) encBool).comp (ComputableInPolyTime.snd _ _)
    have hrhs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × (List ℕ × Bool) => p.2.2)
        encIn encBool :=
      (ComputableInPolyTime.snd (encList encUnary) encBool).comp (ComputableInPolyTime.snd _ _)
    have hvars : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × (List ℕ × Bool) => p.2.1.map fun k => p.1.2.getD k 0)
        encIn (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hidxs ?_
      exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        ((hscope.comp (ComputableInPolyTime.fst encIn encUnary)).prod
          (ComputableInPolyTime.snd encIn encUnary))
    have hcoeffsList : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × (List ℕ × Bool) =>
          (List.range p.1.1).map fun j =>
            decide (((p.2.1.map fun k => p.1.2.getD k 0).filter
              fun v => decide (v = j)).length % 2 = 1))
        encIn (encList encBool) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
      have hfilt : ComputableInPolyTime
          (fun q : ((ℕ × List ℕ) × (List ℕ × Bool)) × ℕ =>
            (q.1.2.1.map fun k => q.1.1.2.getD k 0).filter fun v => decide (v = q.2))
          (encPair encIn encUnary) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput
          (hvars.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
        exact (ComputableInPolyTime.snd _ _).decide_eq'
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst _ _)))
      have hlen := (ComputableInPolyTime.length encNat).comp hfilt
      have hmod := ComputableInPolyTime.unary_mod' hlen (.const 2)
      exact ComputableInPolyTime.unary_eq' hmod (.const 1)
    have hcoeffs : ComputableInPolyTime (fun p => (compileRow p).coeffs) encIn encBits :=
      ComputableInPolyTime.listToBits.comp hcoeffsList
    exact XORSAT.Dense.encRow_mk_polyTime hcoeffs hrhs
  let compileCSP : DeclaredCSP Rel → XORSAT.Dense.Input := fun I =>
    ⟨I.numVars, I.formula.flatMap fun c =>
      (eqData c.rel).map fun eq => compileRow ((I.numVars, c.scope), eq)⟩
  have hcompileCSP : ComputableInPolyTime compileCSP
      (encDeclaredCSP encRel) XORSAT.Dense.encInput := by
    have hN := encDeclaredCSP_numVars_polyTime encRel
      (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel))
    have hF := encDeclaredCSP_formula_polyTime encRel
      (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel))
    have hrows : ComputableInPolyTime (fun I : DeclaredCSP Rel => (compileCSP I).rows)
        (encDeclaredCSP encRel) XORSAT.Dense.encSystem := by
      refine ComputableInPolyTime.flatMapWithInput hF ?_
      have heqs : ComputableInPolyTime
          (fun p : DeclaredCSP Rel × Constraint Rel ℕ => eqData p.2.rel)
          (encPair (encDeclaredCSP encRel) (encConstraint encRel encNat))
          (encList (encPair (encList encUnary) encBool)) :=
        heqData.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _))
      refine ComputableInPolyTime.mapWithInput heqs ?_
      let encIC := encPair (encDeclaredCSP encRel) (encConstraint encRel encNat)
      let encEq := encPair (encList encUnary) encBool
      have hN' : ComputableInPolyTime
          (fun q : (DeclaredCSP Rel × Constraint Rel ℕ) × (List ℕ × Bool) => q.1.1.numVars)
          (encPair encIC encEq) encUnary :=
        hN.comp ((ComputableInPolyTime.fst (encDeclaredCSP encRel)
          (encConstraint encRel encNat)).comp
          (ComputableInPolyTime.fst encIC encEq))
      have hsc' : ComputableInPolyTime
          (fun q : (DeclaredCSP Rel × Constraint Rel ℕ) × (List ℕ × Bool) => q.1.2.scope)
          (encPair encIC encEq) (encList encNat) :=
        encConstraint_scope_polyTime
          ((ComputableInPolyTime.snd (encDeclaredCSP encRel) (encConstraint encRel encNat)).comp
            (ComputableInPolyTime.fst encIC encEq))
      exact hcompileRow.comp ((hN'.prod hsc').prod (ComputableInPolyTime.snd encIC encEq))
    exact XORSAT.Dense.encInput_mk_polyTime hN hrows
  have hvalid := computableInPolyTime_validCSP encRel arity
  refine (hvalid.ite' (computableInPolyTime_countDense.comp hcompileCSP) (.const 0)).of_enc_eq
    fun I => ?_
  congr 1
  by_cases hv : ValidCSP arity I
  · rw [numCSP_of_valid hv]
    simp only [hv, decide_true, ↓reduceIte, Function.comp_apply]
    have hw : XORSAT.Dense.Width (compileCSP I).width (compileCSP I).rows := by
      intro row hrow
      simp only [compileCSP, List.mem_flatMap, List.mem_map] at hrow
      obtain ⟨c, _, eq, _, rfl⟩ := hrow
      simp [compileRow, compileCSP]
    rw [countDense_eq_numDenseSols (compileCSP I) hw]
    let eDom : Fin I.numVars ≃ Finset.range I.numVars :=
      { toFun := fun i => ⟨i.val, Finset.mem_range.mpr i.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [numDenseSols, CSP.modelCountOn]
    have hiff_sol : ∀ a : Fin I.numVars → Bool,
        XORSAT.Dense.Holds (compileCSP I).rows (List.ofFn a) ↔
        I.formula.eval sem (fun v => if hv : v ∈ Finset.range I.numVars then
          a ⟨v, Finset.mem_range.mp hv⟩ else false) = true := by
      intro a
      simp only [XORSAT.Dense.Holds, compileCSP, List.mem_flatMap, List.mem_map, eqData,
        CSP.eval, List.all_eq_true]
      constructor
      · intro hholds c hc
        have hc_ar : c.scope.length = arity c.rel := hv.1 c hc
        let tup : Fin (arity c.rel) → Bool := fun k =>
          if hlt : c.scope.getD k.val 0 < I.numVars then a ⟨c.scope.getD k.val 0, hlt⟩ else false
        have htup_mem : tup ∈ langRel arity sem c.rel := by
          rw [hsysOf c.rel]
          intro eq heq
          have hrow := hholds (compileRow ((I.numVars, c.scope), (eq.vars.map Fin.val, eq.rhs)))
            ⟨c, hc, (eq.vars.map Fin.val, eq.rhs), ⟨eq, heq, rfl⟩, rfl⟩
          have hlt_all : ∀ v ∈ (eq.vars.map Fin.val).map (fun k => c.scope.getD k 0),
              v < I.numVars := by
            intro v hv_mem
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv_mem
            obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hk
            have hklt : idx.val < c.scope.length := hc_ar.symm ▸ idx.2
            rw [List.getD_eq_getElem _ _ hklt]
            exact hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hklt⟩)
          have hdot := dot_parity_row
            ((eq.vars.map Fin.val).map fun k => c.scope.getD k 0) hlt_all a
          change XORSAT.Dense.dot _ (List.ofFn a) = eq.rhs at hrow
          rw [hdot, List.map_map, List.map_map] at hrow
          simpa only [AffineEquation.Holds, Function.comp_def, tup] using hrow
        have hsem := (mem_langRel).mp htup_mem
        simp only [Constraint.eval]
        convert hsem using 2
        refine List.ext_getElem (by simp [hc_ar]) fun i hi1 hi2 => ?_
        have hi_lt : i < c.scope.length := by simpa using hi1
        have hvi : c.scope[i] < I.numVars :=
          hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
        simp only [List.getElem_map, List.getElem_ofFn, tup, List.getD_eq_getElem _ _ hi_lt,
          Finset.mem_range, hvi, ↓reduceDIte]
      · rintro heval _ ⟨c, hc, _, ⟨eq, heq, rfl⟩, rfl⟩
        have hc_ar : c.scope.length = arity c.rel := hv.1 c hc
        have hceval := heval c hc
        let tup : Fin (arity c.rel) → Bool := fun k =>
          if hlt : c.scope.getD k.val 0 < I.numVars then a ⟨c.scope.getD k.val 0, hlt⟩ else false
        have htup_mem : tup ∈ langRel arity sem c.rel := by
          rw [mem_langRel]
          simp only [Constraint.eval] at hceval
          convert hceval using 2
          refine List.ext_getElem (by simp [hc_ar]) fun i hi1 hi2 => ?_
          have hi_lt : i < c.scope.length := by simpa using hi2
          have hvi : c.scope[i] < I.numVars :=
            hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
          simp only [List.getElem_map, List.getElem_ofFn, tup, List.getD_eq_getElem _ _ hi_lt,
            Finset.mem_range, hvi, ↓reduceDIte]
        have heq_holds := (hsysOf c.rel tup).mp htup_mem eq heq
        have hlt_all : ∀ v ∈ (eq.vars.map Fin.val).map (fun k => c.scope.getD k 0),
            v < I.numVars := by
          intro v hv_mem
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv_mem
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hk
          have hklt : idx.val < c.scope.length := hc_ar.symm ▸ idx.2
          rw [List.getD_eq_getElem _ _ hklt]
          exact hv.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hklt⟩)
        have hdot := dot_parity_row ((eq.vars.map Fin.val).map fun k => c.scope.getD k 0) hlt_all a
        change XORSAT.Dense.dot _ (List.ofFn a) = eq.rhs
        rw [hdot, List.map_map, List.map_map]
        simpa only [AffineEquation.Holds, Function.comp_def, tup] using heq_holds
    let e := (eDom.arrowCongr (Equiv.refl Bool)).symm
    refine Finset.card_bij (fun σ _ => e σ) (fun σ hσ => ?_)
      (fun _ _ _ _ h => e.injective h) (fun a ha => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact (hiff_sol (e σ)).mpr (by simpa [e, eDom] using hσ)
    · refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa [e, eDom] using (hiff_sol a).mp ha
  · rw [numCSP_of_not_valid hv]
    simp [hv]

/-- If every relation in `Γ` is affine, then `#CSP_d(Γ) ∈ FP` for every degree bound `d`. -/
theorem affine_numCSPd_mem_FP {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (d : ℕ)
    (haff : ∀ r : Rel, IsAffine (langRel arity sem r)) :
    numCSPd d arity sem ∈ FP (encDeclaredCSP encRel) := by
  classical
  have hFP := affine_numCSP_mem_FP encRel arity sem haff
  have hdeg := (computableInPolyTime_hasMaxDegree encRel d).comp
    (encDeclaredCSP_formula_polyTime encRel
      (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel)))
  refine (hdeg.ite' hFP (.const 0)).of_enc_eq fun I => ?_
  congr 1
  by_cases h1 : ValidCSP arity I
  · by_cases h2 : HasMaxDegree d I.formula
    · rw [numCSPd_of_valid ⟨h1, h2⟩, numCSP_of_valid h1]
      simp [h2]
    · rw [numCSPd_of_not_valid (fun h => h2 h.2)]
      simp [h2]
  · rw [numCSPd_of_not_valid (fun h => h1 h.1), numCSP_of_not_valid h1]
    split_ifs <;> rfl

/-- Adding constant unary pins `Γ_pin` preserves affineness of a constraint language. -/
theorem withPins_isAffine {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (haff : ∀ r : Rel, IsAffine (langRel arity sem r)) :
    ∀ r : WithPins Rel, IsAffine (langRel (withPinsArity arity) (withPinsSem sem) r)
  | .base r => haff r
  | .pinZero =>
    ⟨[⟨[⟨0, by simp⟩], false⟩], fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinZero_singleton, AffineSystem.Holds, AffineEquation.Holds,
        List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      cases a ⟨0, by simp⟩ <;> simp⟩
  | .pinOne =>
    ⟨[⟨[⟨0, by simp⟩], true⟩], fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinOne_singleton, AffineSystem.Holds, AffineEquation.Holds,
        List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]⟩

end Papers.arxiv_1001_4987
