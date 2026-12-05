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
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
import Papers.arxiv_1001_4987.DegreeOneAndAffine
import Papers.arxiv_1001_4987.PropSixGadgets
import Papers.arxiv_1001_4987.StockmeyerAP
import Papers.arxiv_1001_4987.BISBlowup
import Papers.arxiv_1001_4987.UnboundedIM
import Papers.arxiv_1001_4987.UnboundedGadgets
import Papers.arxiv_1001_4987.PinAmpGadget
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-degree `#CSP` trichotomy (Theorem 12 of arXiv:1001.4987 / DGJ07 Theorem 3)

This module proves the `#SAT`-hardness direction (`SharpSAT_le_AP_numCSP`) and assembles the full
unbounded-degree trichotomy (**Theorem 12**, `thrm_unbounded`, Dyer–Goldberg–Jerrum 2007 Theorem 3):

* If every relation in `Γ` is affine, then `#CSP(Γ) ∈ FP`.
* Otherwise, if `Γ ⊆ IM-conj`, then `#CSP(Γ) ≡_AP #BIS`.
* Otherwise, `#CSP(Γ) ≡_AP #SAT`.

The `#SAT ≤_AP #CSP(Γ)` direction uses `APReducible.of_SAT_threshold_gap` (`StockmeyerAP.lean`) on
a `(n + 10)`-blowup of Karp's independent-set graph (`UnboundedGadgets.lean`) combined with a
unified pin-and-amplifier gadget classification covering all five `(0-valid, 1-valid,
complement-closed)` regimes.

## Main results

* `Papers.arxiv_1001_4987.SharpSAT_le_AP_numCSP`
* `Papers.arxiv_1001_4987.thrm_unbounded` (Theorem 12)
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Model count on `Finset.range n` vs `Fin n` -/

/-- Model count of a CSP formula on `Finset.range n` equals the number of satisfying Boolean
assignments on `Fin n`. -/
theorem modelCountOn_range_eq_fin_card {Rel : Type} (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) (n : ℕ) :
    F.modelCountOn sem (Finset.range n) =
      (Finset.univ.filter fun σ : Fin n → Bool =>
        F.eval sem (fun v => if h : v < n then σ ⟨v, h⟩ else false) = true).card := by
  classical
  rw [CSP.modelCountOn]
  let e : (Finset.range n → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr
      { toFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
        invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Fin.ext rfl }
      (Equiv.refl Bool)
  refine Finset.card_equiv e fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (fun v => if h : v ∈ Finset.range n then σ ⟨v, h⟩ else default) =
      (fun v => if h : v < n then (e σ) ⟨v, h⟩ else false) := by
    funext v
    by_cases hv : v < n
    · simp only [Finset.mem_range, hv, ↓reduceDIte, e, Equiv.arrowCongr_apply]
      rfl
    · simp only [Finset.mem_range, hv, ↓reduceDIte]
      rfl
  rw [heq]

/-! ### `#CSP(Γ) ≤_AP #SAT` for every finite Boolean constraint language `Γ` -/

/-- **General upper bound**: for every finite Boolean constraint language `Γ`,
`#CSP(Γ) ≤_AP #SAT`. -/
theorem numCSP_le_AP_SharpSAT {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    APReducible (encDeclaredCSP encRel) encCNF (numCSP arity sem) SharpSAT := by
  classical
  cases nonempty_fintype Rel
  let maxAr : ℕ := (Finset.univ : Finset Rel).sup arity
  have hmaxAr : ∀ r : Rel, arity r ≤ maxAr := fun r => Finset.le_sup (Finset.mem_univ r)
  let tauts (n : ℕ) : CNF ℕ := (List.range n).map fun v => [(v, true), (v, false)]
  let red (I : DeclaredCSP Rel) : CNF ℕ :=
    if decide (ValidCSP arity I) then I.formula.toCNFBounded maxAr sem ++ tauts I.numVars
    else [[]]
  have hred_poly : ComputableInPolyTime red (encDeclaredCSP encRel) encCNF := by
    let encI := encDeclaredCSP encRel
    have hval := computableInPolyTime_validCSP encRel arity
    have htoCNF : ComputableInPolyTime
        (fun I : DeclaredCSP Rel => I.formula.toCNFBounded maxAr sem) encI encCNF :=
      (CSP.computableInPolyTime_toCNFBounded_of_finite encRel encNat maxAr sem).comp
        (encDeclaredCSP_formula_polyTime encRel ComputableInPolyTime.id')
    have htauts : ComputableInPolyTime
        (fun I : DeclaredCSP Rel => tauts I.numVars) encI encCNF := by
      have hrng := computableInPolyTime_rangeNat.comp
        (encDeclaredCSP_numVars_polyTime encRel ComputableInPolyTime.id')
      have hcl : ComputableInPolyTime (fun v : ℕ => ([(v, true), (v, false)] : Clause ℕ))
          encNat (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.id'.prod (.const true))
          (ComputableInPolyTime.cons' (ComputableInPolyTime.id'.prod (.const false)) (.const []))
      exact ComputableInPolyTime.mapWithInput hrng (hcl.comp (ComputableInPolyTime.snd encI encNat))
    exact hval.ite' (ComputableInPolyTime.listAppend' htoCNF htauts) (.const [[]])
  refine APReducible.of_exact_mul red (fun _ => 1) hred_poly (.const 1) (fun _ => le_rfl)
    (fun I => ?_) (hasPolyBitLength_numCSP encRel arity sem)
  rw [one_mul]
  by_cases hv : ValidCSP arity I
  · simp only [red, hv, decide_true, ↓reduceIte]
    have hbd : ∀ c ∈ I.formula, c.scope.length ≤ maxAr := fun c hc =>
      (hv.1 c hc).le.trans (hmaxAr c.rel)
    rw [CSP.toCNFBounded_eq_toCNF hbd, numCSP_of_valid hv]
    have htauts_eval : ∀ σ : ℕ → Bool, (tauts I.numVars).eval σ = true := fun σ => by
      simp only [tauts, CNF.eval, List.all_map, List.all_eq_true, Function.comp_apply,
        Clause.eval, List.any_cons, List.any_nil, Literal.eval, Bool.or_false]
      intro v _; cases σ v <;> simp
    have hev : ∀ σ : ℕ → Bool, (I.formula.toCNF sem ++ tauts I.numVars).eval σ =
        I.formula.eval sem σ := fun σ => by
      have h1 : (I.formula.toCNF sem ++ tauts I.numVars).eval σ =
          ((I.formula.toCNF sem).eval σ && (tauts I.numVars).eval σ) := by
        simp [CNF.eval, List.all_append]
      rw [h1, htauts_eval σ, Bool.and_true, CSP.eval_toCNF]
    have hvars : (I.formula.toCNF sem ++ tauts I.numVars).vars.toFinset =
      Finset.range I.numVars := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_range]
      constructor
      · intro hv_mem
        simp only [CNF.vars, List.mem_map, List.mem_flatten, List.mem_append] at hv_mem
        obtain ⟨l, ⟨cl, hcl | hcl, hl⟩, rfl⟩ := hv_mem
        · exact hv.2 l.1 (CSP.mem_vars_toCNF (List.mem_map.mpr
            ⟨l, List.mem_flatten.mpr ⟨cl, hcl, hl⟩, rfl⟩))
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact List.mem_range.mp hu
      · intro hvlt
        refine List.mem_map.mpr ⟨(v, true), List.mem_flatten.mpr
          ⟨[(v, true), (v, false)], List.mem_append_right _ (List.mem_map.mpr
            ⟨v, List.mem_range.mpr hvlt, rfl⟩), List.mem_cons_self ..⟩, rfl⟩
    have hmc_on := CNF.modelCountOn_eq_mul_modelCount
      (I.formula.toCNF sem ++ tauts I.numVars) (Finset.range I.numVars) (le_of_eq hvars)
    have hnum_eq : (I.formula.toCNF sem ++ tauts I.numVars).numVars =
        (Finset.range I.numVars).card := by
      simp [CNF.numVars, hvars]
    rw [hnum_eq, Nat.sub_self, pow_zero, one_mul] at hmc_on
    rw [SharpSAT, ← hmc_on, CNF.modelCountOn, CSP.modelCountOn]
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev]
    rfl
  · simp only [red, hv, decide_false, Bool.false_eq_true, ↓reduceIte, numCSP_of_not_valid hv]
    simp [SharpSAT, CNF.modelCount, CNF.eval, Clause.eval]

/-! ### Polynomial-time remapping helper for a fixed gadget CSP -/

private theorem computableInPolyTime_remapConstCSP {Rel α : Type}
    {encRel : Rel ↪ List Bool} {encA : α ↪ List Bool}
    (F : CSP Rel ℕ) (f : α → ℕ → ℕ)
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encPair encA encNat) encNat) :
    ComputableInPolyTime
      (fun a : α => F.map fun c => (⟨c.rel, c.scope.map (f a)⟩ : Constraint Rel ℕ))
      encA (encList (encConstraint encRel encNat)) := by
  induction F with
  | nil => exact .const []
  | cons c cs ih =>
    have hscope : ComputableInPolyTime (fun a : α => c.scope.map (f a)) encA (encList encNat) :=
      ComputableInPolyTime.mapWithInput (.const c.scope) hf
    have hhead : ComputableInPolyTime
        (fun a : α => (⟨c.rel,
          c.scope.map (f a)⟩ : Constraint Rel ℕ)) encA (encConstraint encRel encNat) :=
      encConstraint_mk_polyTime (.const c.rel) hscope
    exact ComputableInPolyTime.cons' hhead ih

/-! ### `#SAT ≤_AP #CSP(Γ)` for non-affine `Γ ⊄ IM-conj` -/

private def mkBlowEdges (B : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun e => (List.range B).flatMap fun i =>
    (List.range B).map fun j => (e.1 * B + i, e.2 * B + j)

private def sharpEdgeMap (edgeAux nB idx u v_end x : ℕ) : ℕ :=
  if x < 2 then x else if x = 2 then 2 + u else if x = 3 then 2 + v_end
  else 2 + nB + idx * edgeAux + (x - 4)

private def sharpAmpMap (ampAux vCore k x : ℕ) : ℕ :=
  if x < 2 then x else 2 + vCore + k * ampAux + (x - 2)

private def sharpSATRed {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (G : PinAmpGadget arity sem) (φ : CNF ℕ) : DeclaredCSP Rel :=
  let res := karpGraph φ
  let n := res.1.1
  let E := res.2
  let B := n + 10
  let nB := n * B
  let E_blow := mkBlowEdges B E
  let vCore := nB + E_blow.length * G.edge.aux
  let T := if G.ampNeeded then vCore + 20 else 0
  let edgeCs := (List.range E_blow.length).flatMap fun idx =>
    let uv := E_blow.getD idx (0, 0)
    G.edge.formula.map fun c => ⟨c.rel, c.scope.map (sharpEdgeMap G.edge.aux nB idx uv.1 uv.2)⟩
  let ampCs := (List.range T).flatMap fun k =>
    G.ampForm.map fun c => ⟨c.rel, c.scope.map (sharpAmpMap G.ampAux vCore k)⟩
  ⟨2 + vCore + T * G.ampAux, G.pinForm ++ edgeCs ++ ampCs⟩

private def sharpSATThresh {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (G : PinAmpGadget arity sem) (goodCount : ℕ) (φ : CNF ℕ) : ℕ :=
  let res := karpGraph φ
  let n := res.1.1
  let m := res.1.2
  let E := res.2
  let B := n + 10
  let nB := n * B
  let E_blow := mkBlowEdges B E
  let vCore := nB + E_blow.length * G.edge.aux
  let T := if G.ampNeeded then vCore + 20 else 0
  goodCount * G.N₁ ^ T * 2 ^ (B * m - 5)

private theorem sharpSATRed_poly {Rel : Type} (encRel : Rel ↪ List Bool)
    {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (G : PinAmpGadget arity sem) (goodCount : ℕ) :
    ComputableInPolyTime (sharpSATRed G) encCNF (encDeclaredCSP encRel) ∧
    ComputableInPolyTime (sharpSATThresh G goodCount) encCNF encNat := by
  have hKG := computableInPolyTime_karpGraph
  have hn : ComputableInPolyTime (fun φ => (karpGraph φ).1.1) encCNF encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _ |>.comp hKG)
  have hm : ComputableInPolyTime (fun φ => (karpGraph φ).1.2) encCNF encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _ |>.comp hKG)
  have hE : ComputableInPolyTime (fun φ => (karpGraph φ).2) encCNF (encList (encPair encNat encNat))
    :=
    (ComputableInPolyTime.snd _ _).comp hKG
  have hB : ComputableInPolyTime (fun φ => (karpGraph φ).1.1 + 10) encCNF encUnary :=
    ComputableInPolyTime.unary_add' hn (.const 10)
  have hnB : ComputableInPolyTime (fun φ => (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10))
      encCNF encUnary := ComputableInPolyTime.unary_mul' hn hB
  have hE_blow : ComputableInPolyTime
      (fun φ => mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2)
      encCNF (encList (encPair encNat encNat)) := by
    let enc1 := encPair encCNF (encPair encNat encNat)
    let enc2 := encPair enc1 encNat
    have hinner1 : ComputableInPolyTime
        (fun p : CNF ℕ × (ℕ × ℕ) =>
          (List.range ((karpGraph p.1).1.1 + 10)).flatMap fun i =>
            (List.range ((karpGraph p.1).1.1 + 10)).map fun j =>
              (p.2.1 * ((karpGraph p.1).1.1 + 10) + i, p.2.2 * ((karpGraph p.1).1.1 + 10) + j))
        enc1 (encList (encPair encNat encNat)) := by
      have hB1 := hB.comp (ComputableInPolyTime.fst encCNF (encPair encNat encNat))
      have hrng1 := computableInPolyTime_rangeNat.comp hB1
      have hinner2 : ComputableInPolyTime
          (fun q : (CNF ℕ × (ℕ × ℕ)) × ℕ =>
            (List.range ((karpGraph q.1.1).1.1 + 10)).map fun j =>
              (q.1.2.1 * ((karpGraph q.1.1).1.1 + 10) + q.2,
                q.1.2.2 * ((karpGraph q.1.1).1.1 + 10) + j))
          enc2 (encList (encPair encNat encNat)) := by
        have hB2 := hB1.comp (ComputableInPolyTime.fst enc1 encNat)
        have hrng2 := computableInPolyTime_rangeNat.comp hB2
        have hpair : ComputableInPolyTime
            (fun z : ((CNF ℕ × (ℕ × ℕ)) × ℕ) × ℕ =>
              (z.1.1.2.1 * ((karpGraph z.1.1.1).1.1 + 10) + z.1.2,
                z.1.1.2.2 * ((karpGraph z.1.1.1).1.1 + 10) + z.2))
            (encPair enc2 encNat) (encPair encNat encNat) := by
          have hBb := ComputableInPolyTime.unary_to_binary.comp
            (hB2.comp (ComputableInPolyTime.fst enc2 encNat))
          have h1fst := (ComputableInPolyTime.fst enc1 encNat).comp
            (ComputableInPolyTime.fst enc2 encNat)
          have he1 := (ComputableInPolyTime.fst encNat encNat).comp
            ((ComputableInPolyTime.snd encCNF (encPair encNat encNat)).comp h1fst)
          have he2 := (ComputableInPolyTime.snd encNat encNat).comp
            ((ComputableInPolyTime.snd encCNF (encPair encNat encNat)).comp h1fst)
          have hi := (ComputableInPolyTime.snd enc1 encNat).comp
            (ComputableInPolyTime.fst enc2 encNat)
          have hj := ComputableInPolyTime.snd enc2 encNat
          exact (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul' he1 hBb) hi).prod
            (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' he2 hBb) hj)
        exact ComputableInPolyTime.mapWithInput hrng2 hpair
      exact ComputableInPolyTime.flatMapWithInput hrng1 hinner2
    exact ComputableInPolyTime.flatMapWithInput hE hinner1
  have hElen : ComputableInPolyTime
      (fun φ => (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length) encCNF encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hE_blow
  have hvCore : ComputableInPolyTime
      (fun φ => (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
        (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add' hnB (ComputableInPolyTime.unary_mul' hElen (.const G.edge.aux))
  have hT : ComputableInPolyTime
      (fun φ => if G.ampNeeded then
        (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
          (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux + 20 else 0)
      encCNF encUnary := by
    cases G.ampNeeded
    · exact .const 0
    · exact ComputableInPolyTime.unary_add' hvCore (.const 20)
  constructor
  · have hnumV : ComputableInPolyTime (fun φ => (sharpSATRed G φ).numVars) encCNF encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const 2) hvCore)
        (ComputableInPolyTime.unary_mul' hT (.const G.ampAux))
    have hedgeCs : ComputableInPolyTime
        (fun φ => (List.range (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length).flatMap
          fun idx =>
            let uv := (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).getD idx (0, 0)
            G.edge.formula.map fun c =>
              ⟨c.rel, c.scope.map
                (sharpEdgeMap G.edge.aux ((karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10))
                  idx uv.1 uv.2)⟩)
        encCNF (encList (encConstraint encRel encNat)) := by
      have hrng := computableInPolyTime_rangeNat.comp hElen
      have hmap : ComputableInPolyTime
          (fun z : (CNF ℕ × ℕ) × ℕ =>
            let uv := (mkBlowEdges ((karpGraph z.1.1).1.1 +
              10) (karpGraph z.1.1).2).getD z.1.2 (0, 0)
            sharpEdgeMap G.edge.aux ((karpGraph z.1.1).1.1 * ((karpGraph z.1.1).1.1 + 10))
              z.1.2 uv.1 uv.2 z.2)
          (encPair (encPair encCNF encNat) encNat) encNat := by
        have hφ := (ComputableInPolyTime.fst encCNF encNat).comp
          (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
        have hidx := (ComputableInPolyTime.snd encCNF encNat).comp
          (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
        have hx := ComputableInPolyTime.snd (encPair encCNF encNat) encNat
        have hE_blow_φ : ComputableInPolyTime
            (fun z : (CNF ℕ × ℕ) × ℕ =>
              mkBlowEdges ((karpGraph z.1.1).1.1 + 10) (karpGraph z.1.1).2)
            (encPair (encPair encCNF encNat) encNat) (encList (encPair encNat encNat)) :=
          hE_blow.comp hφ
        have huv := ComputableInPolyTime.listGetD_binary
          (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat))
          (0, 0) hE_blow_φ hidx
        have hu := (ComputableInPolyTime.fst encNat encNat).comp huv
        have hv := (ComputableInPolyTime.snd encNat encNat).comp huv
        have hnBb := ComputableInPolyTime.unary_to_binary.comp (hnB.comp hφ)
        have hlt2 := ComputableInPolyTime.binary_lt' hx (.const 2)
        have heq2 := (ComputableInPolyTime.binary_le' hx (.const 2)).bool_and'
          (ComputableInPolyTime.binary_le' (.const 2) hx)
        have heq3 := (ComputableInPolyTime.binary_le' hx (.const 3)).bool_and'
          (ComputableInPolyTime.binary_le' (.const 3) hx)
        have h2u := ComputableInPolyTime.binary_add' (.const 2) hu
        have h2v := ComputableInPolyTime.binary_add' (.const 2) hv
        have haux := ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add' (.const 2) hnBb)
            (ComputableInPolyTime.binary_mul' hidx (.const G.edge.aux)))
          (ComputableInPolyTime.binary_sub' hx (.const 4))
        refine (hlt2.ite' hx (heq2.ite' h2u (heq3.ite' h2v haux))).of_enc_eq fun z => ?_
        dsimp only [sharpEdgeMap]
        by_cases h1 : z.2 < 2
        · simp [h1]
        · by_cases h2 : z.2 = 2
          · simp [h2]
          · by_cases h3 : z.2 = 3
            · simp [h3]
            · simp [h1, h2, h3, show (decide (z.2 ≤ 2) && decide (2 ≤ z.2)) = false by
                cases h : decide (z.2 ≤ 2) <;> simp_all; omega,
                show (decide (z.2 ≤ 3) && decide (3 ≤ z.2)) = false by
                cases h : decide (z.2 ≤ 3) <;> simp_all; omega]
      exact ComputableInPolyTime.flatMapWithInput hrng
        (computableInPolyTime_remapConstCSP G.edge.formula _ hmap)
    have hampCs : ComputableInPolyTime
        (fun φ => (List.range (if G.ampNeeded then
          (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
            (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux + 20
          else 0)).flatMap fun k =>
            G.ampForm.map fun c =>
              ⟨c.rel, c.scope.map (sharpAmpMap G.ampAux
                ((karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
                  (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux) k)⟩)
        encCNF (encList (encConstraint encRel encNat)) := by
      have hrng := computableInPolyTime_rangeNat.comp hT
      have hmap : ComputableInPolyTime
          (fun z : (CNF ℕ × ℕ) × ℕ =>
            sharpAmpMap G.ampAux ((karpGraph z.1.1).1.1 * ((karpGraph z.1.1).1.1 + 10) +
              (mkBlowEdges ((karpGraph z.1.1).1.1 + 10) (karpGraph z.1.1).2).length * G.edge.aux)
              z.1.2 z.2)
          (encPair (encPair encCNF encNat) encNat) encNat := by
        have hφ := (ComputableInPolyTime.fst encCNF encNat).comp
          (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
        have hk := (ComputableInPolyTime.snd encCNF encNat).comp
          (ComputableInPolyTime.fst (encPair encCNF encNat) encNat)
        have hx := ComputableInPolyTime.snd (encPair encCNF encNat) encNat
        have hvCb := ComputableInPolyTime.unary_to_binary.comp (hvCore.comp hφ)
        have hlt2 := ComputableInPolyTime.binary_lt' hx (.const 2)
        have haux := ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add' (.const 2) hvCb)
            (ComputableInPolyTime.binary_mul' hk (.const G.ampAux)))
          (ComputableInPolyTime.binary_sub' hx (.const 2))
        exact (hlt2.ite' hx haux).of_enc_eq fun z => by
          dsimp only [sharpAmpMap]
          by_cases h : z.2 < 2 <;> simp [h]
      exact ComputableInPolyTime.flatMapWithInput hrng
        (computableInPolyTime_remapConstCSP G.ampForm _ hmap)
    have hform : ComputableInPolyTime (fun φ => (sharpSATRed G φ).formula) encCNF
        (encList (encConstraint encRel encNat)) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (.const G.pinForm) hedgeCs) hampCs
    exact encDeclaredCSP_mk_polyTime encRel hnumV hform
  · have hNpow : ComputableInPolyTime
        (fun φ => G.N₁ ^ (if G.ampNeeded then
          (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
            (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux + 20
          else 0)) encCNF encNat := by
      have hrep : ComputableInPolyTime
          (fun φ => List.replicate (if G.ampNeeded then
            (karpGraph φ).1.1 * ((karpGraph φ).1.1 + 10) +
              (mkBlowEdges ((karpGraph φ).1.1 + 10) (karpGraph φ).2).length * G.edge.aux + 20
            else 0) G.N₁) encCNF (encList encNat) :=
        ComputableInPolyTime.replicate hT (.const G.N₁)
      exact (computableInPolyTime_listProd.comp hrep).of_enc_eq fun φ => by
        simp [List.prod_replicate]
    have hBm5 : ComputableInPolyTime
        (fun φ => ((karpGraph φ).1.1 + 10) * (karpGraph φ).1.2 - 5) encCNF encUnary :=
      ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_mul' hB hm) (.const 5)
    have hpow2 := computableInPolyTime_pow2.comp hBm5
    exact ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (.const goodCount) hNpow) hpow2

private theorem sharpSATRed_valid_and_fiber {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (G : PinAmpGadget arity sem) (φ : CNF ℕ) :
    let res := karpGraph φ
    let n := res.1.1
    let E := res.2
    let B := n + 10
    let E_blow := mkBlowEdges B E
    let vCore := n * B + E_blow.length * G.edge.aux
    let T := if G.ampNeeded then vCore + 20 else 0
    let numV := 2 + vCore + T * G.ampAux
    ValidCSP arity (sharpSATRed G φ) ∧
    ∀ (hE_lt' : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (b₀ b₁ : Bool),
      let Fb := (Finset.univ.filter fun σ : Fin numV → Bool =>
        σ ⟨0, by omega⟩ = b₀ ∧ σ ⟨1, by omega⟩ = b₁ ∧
        (sharpSATRed G φ).formula.eval sem (fun v => if h : v < numV then σ ⟨v, h⟩ else false) =
          true).card
      (G.isGood (b₀, b₁) = true → Fb = G.N₁ ^ T * blowupISCount false n B E hE_lt') ∧
      (G.isGood (b₀, b₁) = false → Fb ≤ if G.ampNeeded then 2 ^ vCore else 0) := by
  classical
  set res := karpGraph φ
  set n := res.1.1
  set E := res.2
  obtain ⟨_, _, hE_lt, _, _⟩ := karpGraph_spec φ
  have hE_lt0 : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hE_lt e he).1, (hE_lt e he).2.1⟩
  set B := n + 10
  set nB := n * B
  set E_blow := mkBlowEdges B E
  set vCore := nB + E_blow.length * G.edge.aux
  set T := if G.ampNeeded then vCore + 20 else 0
  set numV := 2 + vCore + T * G.ampAux
  have hEblow_lt : ∀ uv ∈ E_blow, uv.1 < nB ∧ uv.2 < nB := by
    intro uv huv
    obtain ⟨e, he, h1⟩ := List.mem_flatMap.mp huv
    obtain ⟨i, hi, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
    have hiB := List.mem_range.mp hi
    have hjB := List.mem_range.mp hj
    obtain ⟨he1, he2⟩ := hE_lt0 e he
    constructor
    · calc e.1 * B + i < e.1 * B + B := by omega
        _ = (e.1 + 1) * B := by ring
        _ ≤ n * B := Nat.mul_le_mul_right B (by omega)
    · calc e.2 * B + j < e.2 * B + B := by omega
        _ = (e.2 + 1) * B := by ring
        _ ≤ n * B := Nat.mul_le_mul_right B (by omega)
  have hvalid : ValidCSP arity (sharpSATRed G φ) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [sharpSATRed, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hc
      rcases hc with (hc | ⟨idx, _, c', hc', rfl⟩) | ⟨k, _, c', hc', rfl⟩
      · exact G.pinForm_wf c hc
      · simpa using G.edge.wf c' hc'
      · simpa using G.ampForm_wf c' hc'
    · intro v hv
      change v < 2 + (nB + E_blow.length * G.edge.aux) + T * G.ampAux
      simp only [sharpSATRed, CSP.vars, List.flatMap_append, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map] at hv
      rcases hv with (hv | ⟨_, ⟨idx, hidx, c', hc', rfl⟩, hv'⟩) |
          ⟨_, ⟨k, hk, c', hc', rfl⟩, hv'⟩
      · have := G.pinForm_vars v (List.mem_flatMap.mpr hv); omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv'
        have hxlt := G.edge.vars_lt x (List.mem_flatMap.mpr ⟨c', hc', hx⟩)
        have hidx' : idx < E_blow.length := hidx
        have huv : E_blow.getD idx (0, 0) ∈ E_blow := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hidx']; exact List.getElem_mem hidx'
        obtain ⟨hu, hv''⟩ := hEblow_lt _ huv
        change sharpEdgeMap G.edge.aux nB idx (E_blow.getD idx (0, 0)).1
          (E_blow.getD idx (0, 0)).2 x < 2 + (nB + E_blow.length * G.edge.aux) + T * G.ampAux
        dsimp only [sharpEdgeMap]
        split_ifs
        · omega
        · omega
        · omega
        · have hidx_le : idx * G.edge.aux + (x - 4) < E_blow.length * G.edge.aux := by
            calc idx * G.edge.aux + (x - 4) < idx * G.edge.aux + G.edge.aux := by omega
              _ = (idx + 1) * G.edge.aux := by ring
              _ ≤ E_blow.length * G.edge.aux := Nat.mul_le_mul_right _ (by omega)
          omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv'
        have hxlt := G.ampForm_vars x (List.mem_flatMap.mpr ⟨c', hc', hx⟩)
        have hk' : k < T := hk
        change sharpAmpMap G.ampAux vCore k x <
          2 + (nB + E_blow.length * G.edge.aux) + T * G.ampAux
        dsimp only [sharpAmpMap]
        split_ifs
        · omega
        · have hk_le : k * G.ampAux + (x - 2) < T * G.ampAux := by
            calc k * G.ampAux + (x - 2) < k * G.ampAux + G.ampAux := by omega
              _ = (k + 1) * G.ampAux := by ring
              _ ≤ T * G.ampAux := Nat.mul_le_mul_right _ (by omega)
          have hvCore_eq : vCore = nB + E_blow.length * G.edge.aux := rfl
          omega
  refine ⟨hvalid, fun hE_lt' b₀ b₁ => ?_⟩
  dsimp only
  set Fb := (Finset.univ.filter fun σ : Fin numV → Bool =>
    σ ⟨0, by omega⟩ = b₀ ∧ σ ⟨1, by omega⟩ = b₁ ∧
    (sharpSATRed G φ).formula.eval sem (fun v => if h : v < numV then σ ⟨v, h⟩ else false) =
      true).card
  have heval_map : ∀ (F : CSP Rel ℕ) (f : ℕ → ℕ) (σ : ℕ → Bool),
      CSP.eval sem σ (F.map fun c => ⟨c.rel, c.scope.map f⟩) =
        CSP.eval sem (fun x => σ (f x)) F := by
    intro F f σ
    induction F with
    | nil => simp [CSP.eval]
    | cons c cs ih =>
      simp only [List.map_cons, CSP.eval, List.all_cons, Constraint.eval, List.map_map,
        Function.comp_def]
      change (sem c.rel (c.scope.map fun x => σ (f x)) &&
          CSP.eval sem σ (cs.map fun c => ⟨c.rel, c.scope.map f⟩)) =
        (sem c.rel (c.scope.map fun x => σ (f x)) && CSP.eval sem (fun x => σ (f x)) cs)
      rw [ih]
  let split : (Fin numV → Bool) →
      (Fin nB → Bool) × (Fin E_blow.length → Fin G.edge.aux → Bool) ×
        (Fin T → Fin G.ampAux → Bool) := fun σ =>
    (fun x => σ ⟨2 + x.val, by omega⟩,
     fun idx t => σ ⟨2 + nB + idx.val * G.edge.aux + t.val, by
       have : idx.val * G.edge.aux + t.val < E_blow.length * G.edge.aux := by
         calc idx.val * G.edge.aux + t.val < idx.val * G.edge.aux + G.edge.aux := by omega
           _ = (idx.val + 1) * G.edge.aux := by ring
           _ ≤ E_blow.length * G.edge.aux := Nat.mul_le_mul_right _ (by omega)
       omega⟩,
     fun k t => σ ⟨2 + vCore + k.val * G.ampAux + t.val, by
       have : k.val * G.ampAux + t.val < T * G.ampAux := by
         calc k.val * G.ampAux + t.val < k.val * G.ampAux + G.ampAux := by omega
           _ = (k.val + 1) * G.ampAux := by ring
           _ ≤ T * G.ampAux := Nat.mul_le_mul_right _ (by omega)
       omega⟩)
  let combine : (Fin nB → Bool) × (Fin E_blow.length → Fin G.edge.aux → Bool) ×
      (Fin T → Fin G.ampAux → Bool) → (Fin numV → Bool) := fun ⟨σV, σE, σA⟩ v =>
    if hv0 : v.val = 0 then b₀
    else if hv1 : v.val = 1 then b₁
    else if h1 : v.val - 2 < nB then σV ⟨v.val - 2, h1⟩
    else if h2 : v.val - (2 + nB) < E_blow.length * G.edge.aux then
      have haux_pos : 0 < G.edge.aux := by
        by_contra h0; have : G.edge.aux = 0 := by omega
        simp [this] at h2
      σE ⟨(v.val - (2 + nB)) / G.edge.aux, (Nat.div_lt_iff_lt_mul haux_pos).mpr h2⟩
         ⟨(v.val - (2 + nB)) % G.edge.aux, Nat.mod_lt _ haux_pos⟩
    else
      have hvlt : v.val < 2 + vCore + T * G.ampAux := v.2
      have hvCore_eq : vCore = nB + E_blow.length * G.edge.aux := rfl
      have hamp_pos : 0 < G.ampAux := by
        by_contra h0; have h0' : G.ampAux = 0 := by omega
        rw [h0', mul_zero, add_zero] at hvlt; omega
      σA ⟨(v.val - (2 + vCore)) / G.ampAux, (Nat.div_lt_iff_lt_mul hamp_pos).mpr (by omega)⟩
         ⟨(v.val - (2 + vCore)) % G.ampAux, Nat.mod_lt _ hamp_pos⟩
  have hsplit_combine : ∀ trip, split (combine trip) = trip := by
    rintro ⟨σV, σE, σA⟩
    refine Prod.ext (funext fun x => ?_)
      (Prod.ext (funext₂ fun idx t => ?_) (funext₂ fun k t => ?_))
    · dsimp only [split, combine]
      have hx : 2 + x.val - 2 < nB := by omega
      simp only [show 2 + x.val ≠ 0 by omega, show 2 + x.val ≠ 1 by omega, hx, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only [split, combine]
      have haux_pos : 0 < G.edge.aux :=
        Nat.pos_of_ne_zero (fun h => by rw [h] at t; exact Fin.elim0 t)
      have hlt : idx.val * G.edge.aux + t.val < E_blow.length * G.edge.aux := by
        calc idx.val * G.edge.aux + t.val < idx.val * G.edge.aux + G.edge.aux := by omega
          _ = (idx.val + 1) * G.edge.aux := by ring
          _ ≤ E_blow.length * G.edge.aux := Nat.mul_le_mul_right _ (by omega)
      have h1 : ¬ (2 + nB + idx.val * G.edge.aux + t.val - 2 < nB) := by omega
      have hsub : 2 + nB + idx.val * G.edge.aux + t.val - (2 + nB) =
          idx.val * G.edge.aux + t.val := by omega
      have hdiv : (idx.val * G.edge.aux + t.val) / G.edge.aux = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_div haux_pos, Nat.div_eq_of_lt t.2, add_zero]
      have hmod : (idx.val * G.edge.aux + t.val) % G.edge.aux = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      simp only [show 2 + nB + idx.val * G.edge.aux + t.val ≠ 0 by omega,
        show 2 + nB + idx.val * G.edge.aux + t.val ≠ 1 by omega, h1, ↓reduceDIte, hsub, hlt]
      have hidx_eq : (⟨(idx.val * G.edge.aux + t.val) / G.edge.aux,
          (Nat.div_lt_iff_lt_mul haux_pos).mpr hlt⟩ : Fin E_blow.length) = idx := Fin.ext hdiv
      have ht_eq : (⟨(idx.val * G.edge.aux + t.val) % G.edge.aux,
          Nat.mod_lt _ haux_pos⟩ : Fin G.edge.aux) = t := Fin.ext hmod
      rw [hidx_eq, ht_eq]
    · dsimp only [split, combine]
      have hamp_pos : 0 < G.ampAux :=
        Nat.pos_of_ne_zero (fun h => by rw [h] at t; exact Fin.elim0 t)
      have hlt : k.val * G.ampAux + t.val < T * G.ampAux := by
        calc k.val * G.ampAux + t.val < k.val * G.ampAux + G.ampAux := by omega
          _ = (k.val + 1) * G.ampAux := by ring
          _ ≤ T * G.ampAux := Nat.mul_le_mul_right _ (by omega)
      have h1 : ¬ (2 + vCore + k.val * G.ampAux + t.val - 2 < nB) := by omega
      have h2 : ¬ (2 + vCore + k.val * G.ampAux + t.val - (2 +
        nB) < E_blow.length * G.edge.aux) := by omega
      have hsub : 2 + vCore + k.val * G.ampAux + t.val - (2 + vCore) =
          k.val * G.ampAux + t.val := by omega
      have hdiv : (k.val * G.ampAux + t.val) / G.ampAux = k.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hamp_pos, Nat.div_eq_of_lt t.2, add_zero]
      have hmod : (k.val * G.ampAux + t.val) % G.ampAux = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      simp only [show 2 + vCore + k.val * G.ampAux + t.val ≠ 0 by omega,
        show 2 + vCore + k.val * G.ampAux + t.val ≠ 1 by omega, h1, h2, ↓reduceDIte, hsub]
      have hk_eq : (⟨(k.val * G.ampAux + t.val) / G.ampAux,
          (Nat.div_lt_iff_lt_mul hamp_pos).mpr hlt⟩ : Fin T) = k := Fin.ext hdiv
      have ht_eq : (⟨(k.val * G.ampAux + t.val) % G.ampAux,
          Nat.mod_lt _ hamp_pos⟩ : Fin G.ampAux) = t := Fin.ext hmod
      rw [hk_eq, ht_eq]
  have hcombine_split : ∀ σ : Fin numV → Bool,
      σ ⟨0, by omega⟩ = b₀ → σ ⟨1, by omega⟩ = b₁ → combine (split σ) = σ := by
    intro σ h0 h1
    funext v
    dsimp only [combine, split]
    by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      simp only [hv0, ↓reduceDIte]; rw [hv]; exact h0.symm
    · by_cases hv1 : v.val = 1
      · have hv : v = ⟨1, by omega⟩ := Fin.ext hv1
        simp only [hv1, ↓reduceDIte]; rw [hv]; exact h1.symm
      · by_cases hv2 : v.val - 2 < nB
        · simp only [hv0, hv1, hv2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · by_cases hv3 : v.val - (2 + nB) < E_blow.length * G.edge.aux
          · simp only [hv0, hv1, hv2, hv3, ↓reduceDIte]
            have haux_pos : 0 < G.edge.aux := by
              by_contra h; have h0' : G.edge.aux = 0 := by omega
              rw [h0', mul_zero] at hv3; omega
            have hdm := Nat.div_add_mod (v.val - (2 + nB)) G.edge.aux
            rw [mul_comm] at hdm
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [hv0, hv1, hv2, hv3, ↓reduceDIte]
            have hvlt : v.val < 2 + vCore + T * G.ampAux := v.2
            have hamp_pos : 0 < G.ampAux := by
              by_contra h; have h0' : G.ampAux = 0 := by omega
              rw [h0', mul_zero, add_zero] at hvlt; omega
            have hdm := Nat.div_add_mod (v.val - (2 + vCore)) G.ampAux
            rw [mul_comm] at hdm
            congr 1; apply Fin.ext; dsimp only; omega
  have heval_trip : ∀ σ : Fin numV → Bool, σ ⟨0, by omega⟩ = b₀ → σ ⟨1, by omega⟩ = b₁ →
      ((sharpSATRed G φ).formula.eval sem (fun v => if h : v < numV then σ ⟨v, h⟩ else false) =
        true ↔
        G.pinForm.eval sem (fun v => if v = 0 then b₀ else b₁) = true ∧
        (∀ idx : Fin E_blow.length,
          let uv := E_blow[idx.val]
          G.edge.formula.eval sem (fun x =>
            if x = 0 then b₀ else if x = 1 then b₁
            else if x = 2 then (split σ).1 ⟨uv.1, (hEblow_lt uv (List.getElem_mem idx.2)).1⟩
            else if x = 3 then (split σ).1 ⟨uv.2, (hEblow_lt uv (List.getElem_mem idx.2)).2⟩
            else if h : x - 4 < G.edge.aux then (split σ).2.1 idx ⟨x - 4, h⟩ else false) =
            true) ∧
        (∀ k : Fin T,
          G.ampForm.eval sem (fun x =>
            if x = 0 then b₀ else if x = 1 then b₁
            else if h : x - 2 < G.ampAux then (split σ).2.2 k ⟨x - 2, h⟩ else false) =
            true)) := by
    intro σ h0 h1
    set extσ : ℕ → Bool := fun v => if h : v < numV then σ ⟨v, h⟩ else false
    have hpin_ev : G.pinForm.eval sem extσ =
        G.pinForm.eval sem (fun v => if v = 0 then b₀ else b₁) := by
      refine csp_eval_eq_of_eq_on_vars _ _ _ fun v hv => ?_
      have hv2 := G.pinForm_vars v hv
      dsimp only [extσ]
      by_cases h : v = 0
      · subst h; simp only [show 0 < numV by omega, ↓reduceDIte, ↓reduceIte]; exact h0
      · have : v = 1 := by omega
        subst this
        simp only [show 1 < numV by omega, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte]; exact h1
    have hedge_ev : ∀ idx : Fin E_blow.length,
        CSP.eval sem extσ (G.edge.formula.map fun c =>
          ⟨c.rel, c.scope.map (sharpEdgeMap G.edge.aux nB idx.val
            (E_blow.getD idx.val (0, 0)).1 (E_blow.getD idx.val (0, 0)).2)⟩) =
        G.edge.formula.eval sem (fun x =>
          if x = 0 then b₀ else if x = 1 then b₁
          else if x = 2 then (split σ).1 ⟨E_blow[idx.val].1,
            (hEblow_lt _ (List.getElem_mem idx.2)).1⟩
          else if x = 3 then (split σ).1 ⟨E_blow[idx.val].2,
            (hEblow_lt _ (List.getElem_mem idx.2)).2⟩
          else if h : x - 4 < G.edge.aux then (split σ).2.1 idx ⟨x - 4, h⟩ else false) := by
      intro idx
      rw [heval_map]
      refine csp_eval_eq_of_eq_on_vars _ _ _ fun x hx => ?_
      have hxlt := G.edge.vars_lt x hx
      have hget : E_blow.getD idx.val (0, 0) = E_blow[idx.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]; rfl
      rw [hget]
      dsimp only [extσ, sharpEdgeMap, split]
      by_cases hx0 : x = 0
      · subst hx0; simp only [show 0 < 2 by omega, ↓reduceIte, show 0 < numV by omega, ↓reduceDIte]
        exact h0
      by_cases hx1 : x = 1
      · subst hx1
        simp only [show 1 < 2 by omega, ↓reduceIte, show 1 < numV by omega, ↓reduceDIte,
          Nat.one_ne_zero]
        exact h1
      by_cases hx2 : x = 2; · subst hx2; simp [show 2 + E_blow[idx.val].1 < numV by
        have := (hEblow_lt _ (List.getElem_mem idx.2)).1; omega]
      by_cases hx3 : x = 3; · subst hx3; simp [show 2 + E_blow[idx.val].2 < numV by
        have := (hEblow_lt _ (List.getElem_mem idx.2)).2; omega]
      have hx4 : x - 4 < G.edge.aux := by omega
      have hlt_numV : 2 + nB + idx.val * G.edge.aux + (x - 4) < numV := by
        have : idx.val * G.edge.aux + (x - 4) < E_blow.length * G.edge.aux := by
          calc idx.val * G.edge.aux + (x - 4) < idx.val * G.edge.aux + G.edge.aux := by omega
            _ = (idx.val + 1) * G.edge.aux := by ring
            _ ≤ E_blow.length * G.edge.aux := Nat.mul_le_mul_right _ (by omega)
        omega
      simp [hx0, hx1, hx2, hx3, show ¬ x < 2 by omega, hx4, hlt_numV]
    have hamp_ev : ∀ k : Fin T,
        CSP.eval sem extσ (G.ampForm.map fun c =>
          ⟨c.rel, c.scope.map (sharpAmpMap G.ampAux vCore k.val)⟩) =
        G.ampForm.eval sem (fun x =>
          if x = 0 then b₀ else if x = 1 then b₁
          else if h : x - 2 < G.ampAux then (split σ).2.2 k ⟨x - 2, h⟩ else false) := by
      intro k
      rw [heval_map]
      refine csp_eval_eq_of_eq_on_vars _ _ _ fun x hx => ?_
      have hxlt := G.ampForm_vars x hx
      dsimp only [extσ, sharpAmpMap, split]
      by_cases hx0 : x = 0
      · subst hx0; simp only [show 0 < 2 by omega, ↓reduceIte, show 0 < numV by omega, ↓reduceDIte]
        exact h0
      by_cases hx1 : x = 1
      · subst hx1
        simp only [show 1 < 2 by omega, ↓reduceIte, show 1 < numV by omega, ↓reduceDIte,
          Nat.one_ne_zero]
        exact h1
      have hx2 : x - 2 < G.ampAux := by omega
      have hlt_numV : 2 + vCore + k.val * G.ampAux + (x - 2) < numV := by
        have : k.val * G.ampAux + (x - 2) < T * G.ampAux := by
          calc k.val * G.ampAux + (x - 2) < k.val * G.ampAux + G.ampAux := by omega
            _ = (k.val + 1) * G.ampAux := by ring
            _ ≤ T * G.ampAux := Nat.mul_le_mul_right _ (by omega)
        omega
      simp [hx0, hx1, show ¬ x < 2 by omega, hx2, hlt_numV]
    have heval_app : ∀ F₁ F₂ : CSP Rel ℕ,
        CSP.eval sem extσ (F₁ ++ F₂) = (CSP.eval sem extσ F₁ && CSP.eval sem extσ F₂) :=
      fun _ _ => by simp [CSP.eval, List.all_append]
    have hall_flat : ∀ {α : Type} (l : List α) (f : α → CSP Rel ℕ),
        CSP.eval sem extσ (l.flatMap f) = true ↔ ∀ a ∈ l, CSP.eval sem extσ (f a) = true := by
      intro α l f
      induction l with
      | nil => simp [CSP.eval]
      | cons a tl ih =>
        simp only [List.flatMap_cons, heval_app, Bool.and_eq_true, ih, List.mem_cons,
          forall_eq_or_imp]
    simp only [sharpSATRed, heval_app, Bool.and_eq_true, hpin_ev, hall_flat, List.mem_range]
    constructor
    · rintro ⟨⟨hp, he⟩, ha⟩
      refine ⟨hp, fun idx => ?_, fun k => ?_⟩
      · rw [← hedge_ev idx]; exact he idx.val idx.2
      · rw [← hamp_ev k]; exact ha k.val k.2
    · rintro ⟨hp, he, ha⟩
      refine ⟨⟨hp, fun idx hidx => ?_⟩, fun k hk => ?_⟩
      · rw [hedge_ev ⟨idx, hidx⟩]; exact he ⟨idx, hidx⟩
      · rw [hamp_ev ⟨k, hk⟩]; exact ha ⟨k, hk⟩
  set Amp1 : Finset (Fin G.ampAux → Bool) := Finset.univ.filter fun τ =>
    G.ampForm.eval sem (fun x => if x = 0 then b₀ else if x = 1 then b₁
      else if h : x - 2 < G.ampAux then τ ⟨x - 2, h⟩ else false) = true
  set CoreSet : Finset ((Fin nB → Bool) × (Fin E_blow.length → Fin G.edge.aux → Bool)) :=
    Finset.univ.filter fun p =>
      ∀ idx : Fin E_blow.length,
        let uv := E_blow[idx.val]
        G.edge.formula.eval sem (fun x =>
          if x = 0 then b₀ else if x = 1 then b₁
          else if x = 2 then p.1 ⟨uv.1, (hEblow_lt uv (List.getElem_mem idx.2)).1⟩
          else if x = 3 then p.1 ⟨uv.2, (hEblow_lt uv (List.getElem_mem idx.2)).2⟩
          else if h : x - 4 < G.edge.aux then p.2 idx ⟨x - 4, h⟩ else false) = true
  have hFb_factor :
      Fb = if G.pinForm.eval sem (fun v => if v = 0 then b₀ else b₁) = true then
        Amp1.card ^ T * CoreSet.card else 0 := by
    by_cases hpin : G.pinForm.eval sem (fun v => if v = 0 then b₀ else b₁) = true
    · simp only [hpin, ↓reduceIte]
      have hprod : (CoreSet ×ˢ Fintype.piFinset fun _ : Fin T => Amp1).card =
          Amp1.card ^ T * CoreSet.card := by
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]
      rw [← hprod]
      refine Finset.card_bij (fun σ _ => (((split σ).1, (split σ).2.1), (split σ).2.2))
        (fun σ hσ => ?_) (fun σ₁ h1 σ₂ h2 heq => ?_) (fun p hp => ?_)
      · obtain ⟨h0, h1, hev⟩ := (Finset.mem_filter.mp hσ).2
        obtain ⟨_, he, ha⟩ := (heval_trip σ h0 h1).mp hev
        rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨⟨Finset.mem_univ _, he⟩, fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha k⟩⟩
      · obtain ⟨h01, h11, _⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨h02, h12, _⟩ := (Finset.mem_filter.mp h2).2
        have hs : split σ₁ = split σ₂ := by
          obtain ⟨h12', h3'⟩ := Prod.mk.inj heq
          obtain ⟨h1', h2'⟩ := Prod.mk.inj h12'
          exact Prod.ext h1' (Prod.ext h2' h3')
        rw [← hcombine_split σ₁ h01 h11, ← hcombine_split σ₂ h02 h12, hs]
      · rcases p with ⟨⟨σV, σE⟩, σA⟩
        rw [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hp
        obtain ⟨⟨_, he⟩, ha⟩ := hp
        refine ⟨combine (σV, σE, σA), ?_, by simp [hsplit_combine]⟩
        have h0 : combine (σV, σE, σA) ⟨0, by omega⟩ = b₀ := rfl
        have h1 : combine (σV, σE, σA) ⟨1, by omega⟩ = b₁ := rfl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, h0, h1, (heval_trip _ h0 h1).mpr ⟨hpin, ?_, ?_⟩⟩
        · intro idx; simpa [hsplit_combine] using he idx
        · intro k; simpa [hsplit_combine] using (Finset.mem_filter.mp (ha k)).2
    · rw [ite_eq_right_iff.mpr fun h => absurd h hpin]
      dsimp only [Fb]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _; rintro ⟨h0, h1, hev⟩
      exact hpin ((heval_trip σ h0 h1).mp hev).1
  have hspec := G.pin_amp_spec b₀ b₁
  dsimp only at hspec
  constructor
  · intro hgood
    simp only [hgood, ↓reduceIte] at hspec
    obtain ⟨hpin_ok, hamp_eq⟩ := hspec
    rw [hFb_factor]
    simp only [hpin_ok, ↓reduceIte]
    rw [hamp_eq]
    congr 1
    have hCore_eq : CoreSet.card = blowupISCount (G.goodUseOr (b₀, b₁)) n B E hE_lt' := by
      have hmaps : ∀ p ∈ CoreSet, p.1 ∈ (Finset.univ : Finset (Fin nB → Bool)) :=
        fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib_V : ∀ σV : Fin nB → Bool,
          (CoreSet.filter fun p => p.1 = σV).card =
            if ∀ idx : Fin E_blow.length,
              let uv := E_blow[idx.val]
              let x := σV ⟨uv.1, (hEblow_lt uv (List.getElem_mem idx.2)).1⟩
              let y := σV ⟨uv.2, (hEblow_lt uv (List.getElem_mem idx.2)).2⟩
              (if G.goodUseOr (b₀, b₁) then (x || y) else !(x && y)) = true
            then 1 else 0 := by
        intro σV
        let edgeFiber (idx : Fin E_blow.length) : Finset (Fin G.edge.aux → Bool) :=
          Finset.univ.filter fun τ =>
            let uv := E_blow[idx.val]
            G.edge.formula.eval sem (fun x =>
              if x = 0 then b₀ else if x = 1 then b₁
              else if x = 2 then σV ⟨uv.1, (hEblow_lt uv (List.getElem_mem idx.2)).1⟩
              else if x = 3 then σV ⟨uv.2, (hEblow_lt uv (List.getElem_mem idx.2)).2⟩
              else if h : x - 4 < G.edge.aux then τ ⟨x - 4, h⟩ else false) = true
        have hbij : (CoreSet.filter fun p => p.1 = σV).card =
            (Fintype.piFinset edgeFiber).card := by
          refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p₁ h1 p₂ h2 heq => ?_)
            (fun σE hσE => ?_)
          · obtain ⟨hC, hp1⟩ := Finset.mem_filter.mp hp
            rw [Fintype.mem_piFinset]
            intro idx
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have := (Finset.mem_filter.mp hC).2 idx
            rwa [hp1] at this
          · exact Prod.ext
              ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
          · rw [Fintype.mem_piFinset] at hσE
            refine ⟨(σV, σE), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx =>
                (Finset.mem_filter.mp (hσE idx)).2⟩, rfl⟩, rfl⟩
        rw [hbij, Fintype.card_piFinset]
        have hprod_eq : ∏ idx : Fin E_blow.length, (edgeFiber idx).card =
            ∏ idx : Fin E_blow.length,
              if (if G.goodUseOr (b₀, b₁) then
                (σV ⟨E_blow[idx.val].1, (hEblow_lt _ (List.getElem_mem idx.2)).1⟩ ||
                  σV ⟨E_blow[idx.val].2, (hEblow_lt _ (List.getElem_mem idx.2)).2⟩)
              else !(σV ⟨E_blow[idx.val].1, (hEblow_lt _ (List.getElem_mem idx.2)).1⟩ &&
                  σV ⟨E_blow[idx.val].2, (hEblow_lt _ (List.getElem_mem idx.2)).2⟩)) = true
              then 1 else 0 :=
          Finset.prod_congr rfl fun idx _ =>
            G.edge_spec_good b₀ b₁ hgood _ _
        rw [hprod_eq]
        by_cases hall : ∀ idx : Fin E_blow.length,
            (if G.goodUseOr (b₀, b₁) then
              (σV ⟨E_blow[idx.val].1, (hEblow_lt _ (List.getElem_mem idx.2)).1⟩ ||
                σV ⟨E_blow[idx.val].2, (hEblow_lt _ (List.getElem_mem idx.2)).2⟩)
            else !(σV ⟨E_blow[idx.val].1, (hEblow_lt _ (List.getElem_mem idx.2)).1⟩ &&
                σV ⟨E_blow[idx.val].2, (hEblow_lt _ (List.getElem_mem idx.2)).2⟩)) = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          exact Finset.prod_eq_one fun idx _ => ite_eq_left_iff.mpr fun h => absurd (hall idx) h
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
          push Not at hall
          obtain ⟨idx₀, hidx₀⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ idx₀)
            (ite_eq_right_iff.mpr fun h => absurd h hidx₀)
      rw [Finset.sum_congr rfl fun σV _ => hfib_V σV, Finset.sum_boole, Nat.cast_id]
      rw [blowupISCount_eq_card]
      congr 1; ext σV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hall e he i j
        have hmem : (e.1 * B + i.val, e.2 * B + j.val) ∈ E_blow :=
          List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2,
            List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.2, rfl⟩⟩⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        have h := hall ⟨idx, hidx_lt⟩
        have h1 : E_blow[idx].1 = e.1 * B + i.val := congrArg Prod.fst hidx_eq
        have h2 : E_blow[idx].2 = e.2 * B + j.val := congrArg Prod.snd hidx_eq
        have he1 : e.1 < n := (hE_lt0 e he).1
        have he2 : e.2 < n := (hE_lt0 e he).2
        have hiB : i.val < B := i.2
        have hjB : j.val < B := j.2
        have heq1 : (⟨E_blow[idx].1, (hEblow_lt _ (List.getElem_mem hidx_lt)).1⟩ : Fin nB) =
            ⟨e.1 * B + i.val, by
              calc e.1 * B + i.val < e.1 * B + B := by omega
                _ = (e.1 + 1) * B := by ring
                _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ := Fin.ext h1
        have heq2 : (⟨E_blow[idx].2, (hEblow_lt _ (List.getElem_mem hidx_lt)).2⟩ : Fin nB) =
            ⟨e.2 * B + j.val, by
              calc e.2 * B + j.val < e.2 * B + B := by omega
                _ = (e.2 + 1) * B := by ring
                _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ := Fin.ext h2
        rw [heq1, heq2] at h
        cases hu : G.goodUseOr (b₀, b₁)
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
            Bool.and_eq_false_iff] at h ⊢
          rintro ⟨ha, hb⟩; rw [ha, hb] at h; simp at h
        · simp only [hu, ↓reduceIte, Bool.or_eq_true] at h ⊢; exact h
      · intro hall idx
        have hmem : E_blow[idx.val] ∈ E_blow := List.getElem_mem idx.2
        obtain ⟨e, he, h1⟩ := List.mem_flatMap.mp hmem
        obtain ⟨i, hi, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨j, hj, hij⟩ := List.mem_map.mp h2
        have hiB : i < B := List.mem_range.mp hi
        have hjB : j < B := List.mem_range.mp hj
        have he1 : e.1 < n := (hE_lt0 e he).1
        have he2 : e.2 < n := (hE_lt0 e he).2
        have h := hall e he ⟨i, hiB⟩ ⟨j, hjB⟩
        have heq1 : (⟨E_blow[idx.val].1, (hEblow_lt _ hmem).1⟩ : Fin nB) =
            ⟨e.1 * B + i, by
              calc e.1 * B + i < e.1 * B + B := by omega
                _ = (e.1 + 1) * B := by ring
                _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ :=
                  Fin.ext (congrArg Prod.fst hij.symm)
        have heq2 : (⟨E_blow[idx.val].2, (hEblow_lt _ hmem).2⟩ : Fin nB) =
            ⟨e.2 * B + j, by
              calc e.2 * B + j < e.2 * B + B := by omega
                _ = (e.2 + 1) * B := by ring
                _ ≤ n * B := Nat.mul_le_mul_right B (by omega)⟩ :=
                  Fin.ext (congrArg Prod.snd hij.symm)
        rw [heq1, heq2]
        cases hu : G.goodUseOr (b₀, b₁)
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases ha : σV ⟨e.1 * B + i, _⟩ <;> cases hb : σV ⟨e.2 * B + j, _⟩
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨ha, hb⟩ h
        · simp only [hu, ↓reduceIte, Bool.or_eq_true] at h ⊢; exact h
    rw [hCore_eq]
    cases G.goodUseOr (b₀, b₁)
    · rfl
    · exact blowupISCount_or_eq_nand n B E hE_lt'
  · intro hbad
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hspec
    rcases hspec with hpin_f | ⟨hamp_t, hamp_le1⟩
    · rw [hFb_factor, hpin_f]; simp
    · rw [hFb_factor]; simp only [hamp_t, ↓reduceIte]
      split_ifs
      · calc Amp1.card ^ T * CoreSet.card
            ≤ 1 ^ T * CoreSet.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hamp_le1 T)
          _ = CoreSet.card := by simp
          _ ≤ (Finset.univ : Finset ((Fin nB → Bool) ×
                (Fin E_blow.length → Fin G.edge.aux → Bool))).card := Finset.card_filter_le _ _
          _ = 2 ^ nB * (2 ^ G.edge.aux) ^ E_blow.length := by
              simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
          _ = 2 ^ vCore := by rw [← pow_mul, mul_comm G.edge.aux, ← pow_add]
      · exact Nat.zero_le _

/-- **Unbounded `#SAT`-hardness (DGJ07)**: for every finite Boolean constraint language `Γ` that is
neither affine nor contained in `IM-conj`, `#SAT ≤_AP #CSP(Γ)`. -/
theorem SharpSAT_le_AP_numCSP {Rel : Type}
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hNotAff : ∃ r₁ : Rel, ¬ IsAffine (langRel arity sem r₁))
    (hNotIM : ∃ r₀ : Rel, ¬ IsIMConj (langRel arity sem r₀)) :
    APReducible encCNF (encDeclaredCSP encRel) SharpSAT (numCSP arity sem) := by
  classical
  obtain ⟨G⟩ := exists_pinAmpGadget hNotIM hNotAff
  let goodCount : ℕ := (Finset.univ.filter fun p : Bool × Bool => G.isGood p = true).card
  have hgood_pos : 1 ≤ goodCount :=
    Finset.card_pos.mpr ⟨(false, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.good_01⟩⟩
  obtain ⟨hred_poly, hthresh_poly⟩ := sharpSATRed_poly encRel G goodCount
  refine APReducible.of_SAT_threshold_gap (sharpSATRed G) (sharpSATThresh G goodCount)
    hred_poly hthresh_poly fun φ => ?_
  set res := karpGraph φ
  set n := res.1.1
  set m := res.1.2
  set E := res.2
  obtain ⟨hm1, hmn, hE_lt, hSAT_yes, hSAT_no⟩ := karpGraph_spec φ
  have hE_lt' : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e he => ⟨(hE_lt e he).1, (hE_lt e he).2.1⟩
  set B := n + 10
  set nB := n * B
  set E_blow := mkBlowEdges B E
  set vCore := nB + E_blow.length * G.edge.aux
  set T := if G.ampNeeded then vCore + 20 else 0
  set numV := 2 + vCore + T * G.ampAux
  obtain ⟨hvalid, hfiber0⟩ := sharpSATRed_valid_and_fiber G φ
  have hfiber := hfiber0 hE_lt'
  have hcount_eq :
      numCSP arity sem (sharpSATRed G φ) =
        ∑ p : Bool × Bool,
          (Finset.univ.filter fun σ : Fin numV → Bool =>
            σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, by omega⟩ = p.2 ∧
            (sharpSATRed G φ).formula.eval sem
              (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true).card := by
    rw [numCSP_of_valid hvalid]
    have hmc := modelCountOn_range_eq_fin_card sem (sharpSATRed G φ).formula numV
    rw [show (sharpSATRed G φ).numVars = numV from rfl, hmc]
    have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin numV → Bool =>
        (sharpSATRed G φ).formula.eval sem
          (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true),
        (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩) ∈ (Finset.univ : Finset (Bool × Bool)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨p1, p2⟩
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have hlo : goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt' ≤
      numCSP arity sem (sharpSATRed G φ) := by
    rw [hcount_eq]
    calc goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt'
        = ∑ _p ∈ Finset.univ.filter (fun p : Bool × Bool => G.isGood p = true),
            G.N₁ ^ T * blowupISCount false n B E hE_lt' := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ = ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => G.isGood p = true),
            (Finset.univ.filter fun σ : Fin numV → Bool =>
              σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, by omega⟩ = p.2 ∧
              (sharpSATRed G φ).formula.eval sem
                (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true).card :=
          Finset.sum_congr rfl fun p hp => ((hfiber p.1 p.2).1 (Finset.mem_filter.mp hp).2).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hhi : numCSP arity sem (sharpSATRed G φ) ≤
      goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt' +
        (if G.ampNeeded then 4 * 2 ^ vCore else 0) := by
    rw [hcount_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Bool × Bool))
      (fun p : Bool × Bool => G.isGood p = true)
      (fun p => (Finset.univ.filter fun σ : Fin numV → Bool =>
        σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, by omega⟩ = p.2 ∧
        (sharpSATRed G φ).formula.eval sem
          (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true).card)
    rw [← hpart]
    have hgood_sum : ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => G.isGood p = true),
        (Finset.univ.filter fun σ : Fin numV → Bool =>
          σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, by omega⟩ = p.2 ∧
          (sharpSATRed G φ).formula.eval sem
            (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true).card =
        goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt' := by
      rw [Finset.sum_congr rfl fun p hp => (hfiber p.1 p.2).1 (Finset.mem_filter.mp hp).2,
        Finset.sum_const, smul_eq_mul, mul_assoc]
    have hbad_sum : ∑ p ∈ Finset.univ.filter (fun p : Bool × Bool => ¬ G.isGood p = true),
        (Finset.univ.filter fun σ : Fin numV → Bool =>
          σ ⟨0, by omega⟩ = p.1 ∧ σ ⟨1, by omega⟩ = p.2 ∧
          (sharpSATRed G φ).formula.eval sem
            (fun v => if h : v < numV then σ ⟨v, h⟩ else false) = true).card ≤
        if G.ampNeeded then 4 * 2 ^ vCore else 0 := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Bool × Bool => ¬ G.isGood p = true),
            (if G.ampNeeded then 2 ^ vCore else 0) :=
          Finset.sum_le_sum fun p hp =>
            (hfiber p.1 p.2).2 (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hp).2)
        _ = (Finset.univ.filter (fun p : Bool × Bool => ¬ G.isGood p = true)).card *
            (if G.ampNeeded then 2 ^ vCore else 0) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * (if G.ampNeeded then 2 ^ vCore else 0) := by
          refine Nat.mul_le_mul_right _ ?_
          calc _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_filter_le _ _
            _ = 4 := by decide
        _ = if G.ampNeeded then 4 * 2 ^ vCore else 0 := by cases G.ampNeeded <;> simp
    omega
  obtain ⟨hgap_yes, hgap_no⟩ := blowupISCount_gap false hm1 hmn E hE_lt'
  have hBm_ge : 10 ≤ B * m := by
    calc 10 = 10 * 1 := by norm_num
      _ ≤ B * m := Nat.mul_le_mul (by omega) hm1
  have hthresh_pos : 1 ≤ sharpSATThresh G goodCount φ := by
    dsimp only [sharpSATThresh]
    exact Nat.mul_pos (Nat.mul_pos hgood_pos (Nat.pow_pos G.N₁_pos)) (by positivity)
  constructor
  · intro hsat
    have hbis := hgap_yes (hSAT_yes hsat)
    have h16 : 16 * 2 ^ (B * m - 5) = 2 ^ (B * m - 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    have hmul : 16 * sharpSATThresh G goodCount φ ≤
        goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt' := by
      calc 16 * sharpSATThresh G goodCount φ
          = goodCount * G.N₁ ^ T * (16 * 2 ^ (B * m - 5)) := by
              dsimp only [sharpSATThresh]; ring
        _ = goodCount * G.N₁ ^ T * 2 ^ (B * m - 1) := by rw [h16]
        _ ≤ goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt' := Nat.mul_le_mul_left _ hbis
    omega
  · intro hunsat
    have hbis := hgap_no (hSAT_no hunsat)
    have h32 : 32 * 2 ^ (B * m - 10) = 2 ^ (B * m - 5) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    have hmain : 32 * (goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt') ≤
        sharpSATThresh G goodCount φ := by
      calc 32 * (goodCount * G.N₁ ^ T * blowupISCount false n B E hE_lt')
          = goodCount * G.N₁ ^ T * (32 * blowupISCount false n B E hE_lt') := by ring
        _ ≤ goodCount * G.N₁ ^ T * (32 * 2 ^ (B * m - 10)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32 hbis)
        _ = sharpSATThresh G goodCount φ := by dsimp only [sharpSATThresh]; rw [h32]
    have herr : 8 * (if G.ampNeeded then 4 * 2 ^ vCore else 0) ≤
        sharpSATThresh G goodCount φ := by
      cases hneed : G.ampNeeded
      · simp
      · simp only [↓reduceIte]
        have hN2 : 2 ≤ G.N₁ := G.ampNeeded_le hneed
        have hTeq : T = vCore + 20 := by simp [T, hneed]
        have hpow : 32 * 2 ^ vCore ≤ G.N₁ ^ T := by
          calc 32 * 2 ^ vCore = 2 ^ (vCore + 5) := by
                rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, add_comm]
            _ ≤ 2 ^ (vCore + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 2 ^ T := by rw [hTeq]
            _ ≤ G.N₁ ^ T := Nat.pow_le_pow_left hN2 T
        have h2pos : 1 ≤ 2 ^ (B * m - 5) := Nat.one_le_two_pow
        have : 32 * 2 ^ vCore ≤ goodCount * G.N₁ ^ T * 2 ^ (B * m - 5) := by
          calc 32 * 2 ^ vCore ≤ G.N₁ ^ T := hpow
            _ ≤ goodCount * G.N₁ ^ T := Nat.le_mul_of_pos_left _ hgood_pos
            _ ≤ goodCount * G.N₁ ^ T * 2 ^ (B * m - 5) := Nat.le_mul_of_pos_right _ h2pos
        simpa [sharpSATThresh, T, hneed, ← mul_assoc] using this
    omega

/-! ### Theorem 12 (`thrm:unbounded`, Dyer–Goldberg–Jerrum 2007 Theorem 3) -/

/-- **Theorem 12** (`thrm:unbounded`, `dyer.tex:911-923`, Dyer–Goldberg–Jerrum 2007 Theorem 3):
complete trichotomy for the approximation complexity of unbounded-degree `#CSP(Γ)`:
1. If every `R ∈ Γ` is affine, then `#CSP(Γ) ∈ FP`.
2. Otherwise, if `Γ ⊆ IM-conj`, then `#CSP(Γ) ≡_AP #BIS`.
3. Otherwise, `#CSP(Γ) ≡_AP #SAT`. -/
theorem thrm_unbounded {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ((∀ r : Rel, IsAffine (langRel arity sem r)) →
      numCSP arity sem ∈ FP (encDeclaredCSP encRel)) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (∀ r : Rel, IsIMConj (langRel arity sem r)) →
      APEquiv (encDeclaredCSP encRel) encBipartite (numCSP arity sem) numBIS) ∧
    ((¬ ∀ r : Rel, IsAffine (langRel arity sem r)) →
      (¬ ∀ r : Rel, IsIMConj (langRel arity sem r)) →
      APEquiv (encDeclaredCSP encRel) encCNF (numCSP arity sem) SharpSAT) := by
  refine ⟨fun hAff => affine_numCSP_mem_FP encRel arity sem hAff,
    fun hNotAff hIM => ?_, fun hNotAff hNotIM => ?_⟩
  · push Not at hNotAff
    obtain ⟨r₀, hr₀⟩ := hNotAff
    exact ⟨numCSP_le_AP_numBIS encRel arity sem hIM,
      numBIS_le_AP_numCSP encRel arity sem r₀ (hIM r₀) hr₀⟩
  · push Not at hNotAff hNotIM
    exact ⟨numCSP_le_AP_SharpSAT encRel arity sem,
      SharpSAT_le_AP_numCSP encRel arity sem hNotAff hNotIM⟩

end Papers.arxiv_1001_4987
