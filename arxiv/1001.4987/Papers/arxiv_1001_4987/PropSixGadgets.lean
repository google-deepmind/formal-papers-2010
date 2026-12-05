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
public import Papers.arxiv_1001_4987.SimEq
public import Papers.arxiv_1001_4987.SimEqOrNand
public import Papers.arxiv_1001_4987.Trichotomy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Equality-simulation obstructions and ternary cycle gadgets (Section 4)

This module provides the structural prerequisites for **Proposition 6** (`prop:bound-unbound`,
`dyer.tex:663-667`): polynomial bit-length bounds for `#CSP`/`#CSP_d`, width characterizations
of affine relations inside `OR-conj`/`NAND-conj`, equality-simulation obstructions (`d ≥ 2`,
`Γ ⊄ OR-conj`, `Γ ⊄ NAND-conj`), and the uniform 3-port `TernaryCycleGadget`.

## Proof outline

1. `DSimulatesEq d arity sem` implies `2 ≤ d` (for `d ≤ 1`, ports occur `0` times in `F`, so
   flipping port `0` preserves satisfiability and breaks equality).
2. For `d = 2`, instantiating `DSimulatesEqK 2 arity sem 3` yields a single fixed 3-port gadget
   with all port degrees `≤ 1` and max degree `≤ 2`, forming a `TernaryCycleGadget 2`.
3. For `d ≥ 3`, `DSimulatesEq d arity sem` implies that `Γ` is neither contained in `OR-conj` nor
   in `NAND-conj` (since conjunctions of pseudo-monotone or pseudo-antitone constraints preserve
   pseudo-monotonicity / pseudo-antitonicity on the satisfying set, obstructing `R_{=,2}`).
   By **Theorem 11** (`thrm_trichotomy_core`), **Lemma 4**, and **Lemma 9**, `Γ` therefore admits
   a fixed `BinaryEqGadget`, whose two-copy chaining `(0 → 2) ∧ (2 → 1)` yields a
   `TernaryCycleGadget d`.
4. Given any `TernaryCycleGadget d` (`d ≥ 2`), splitting every variable occurrence in an unbounded
   instance `I` via cyclic links `nextOcc I.formula.vars` yields a degree-`d` instance `I'` with
   `numCSPd d (I') = G.mult ^ I.formula.vars.length * numCSP I`, and `APReducible.of_exact_mul`
   concludes `#CSP(Γ) ≤_AP #CSP_d(Γ ∪ Γ_pin)`.

## Main definitions

* `Papers.arxiv_1001_4987.TernaryCycleGadget`: uniform 3-port cycle gadget unifying `d = 2`
  and `d ≥ 3`.

## Main results

* `Papers.arxiv_1001_4987.hasPolyBitLength_numCSP`,
  `Papers.arxiv_1001_4987.hasPolyBitLength_numCSPd`: polynomial bit-length bounds.
* `Papers.arxiv_1001_4987.isAffine_iff_relWidth_eq_zero_of_isORConj`,
  `Papers.arxiv_1001_4987.isAffine_iff_relWidth_eq_zero_of_isNANDConj`: affine characterization
  inside `OR-conj` / `NAND-conj`.
* `Papers.arxiv_1001_4987.prop_bound_unbound`: **Proposition 6**.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Polynomial bit-length bounds for `#CSP` and `#CSP_d` -/

/-- `#CSP(Γ)` has polynomial bit length (bounded by `I.numVars + 1`). -/
theorem hasPolyBitLength_numCSP {Rel : Type} (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    HasPolyBitLength (encDeclaredCSP encRel) (numCSP arity sem) := by
  classical
  refine ⟨fun I => I.numVars + 1,
    ComputableInPolyTime.unary_add'
      (encDeclaredCSP_numVars_polyTime encRel
        (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel)))
      (.const 1),
    fun I => ?_⟩
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have hle : numCSP arity sem I ≤ 2 ^ I.numVars := by
    by_cases hv : ValidCSP arity I
    · rw [numCSP_of_valid hv]
      calc I.formula.modelCountOn sem (Finset.range I.numVars)
          ≤ (Finset.univ : Finset (Finset.range I.numVars → Bool)).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ I.numVars := by
            simp [Finset.card_univ, Fintype.card_bool, Finset.card_range]
    · rw [numCSP_of_not_valid hv]
      exact Nat.zero_le _
  have hlt : 2 ^ I.numVars < 2 ^ (I.numVars + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos I.numVars; omega
  exact lt_of_le_of_lt hle hlt

/-- `#CSP_d(Γ)` has polynomial bit length (bounded by `I.numVars + 1`). -/
theorem hasPolyBitLength_numCSPd {Rel : Type} (encRel : Rel ↪ List Bool)
    (d : ℕ) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    HasPolyBitLength (encDeclaredCSP encRel) (numCSPd d arity sem) := by
  classical
  refine ⟨fun I => I.numVars + 1,
    ComputableInPolyTime.unary_add'
      (encDeclaredCSP_numVars_polyTime encRel
        (ComputableInPolyTime.id' (encIn := encDeclaredCSP encRel)))
      (.const 1),
    fun I => ?_⟩
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have hle : numCSPd d arity sem I ≤ 2 ^ I.numVars := by
    by_cases hv : ValidCSPd arity d I
    · rw [numCSPd_of_valid hv]
      calc I.formula.modelCountOn sem (Finset.range I.numVars)
          ≤ (Finset.univ : Finset (Finset.range I.numVars → Bool)).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ I.numVars := by
            simp [Finset.card_univ, Fintype.card_bool, Finset.card_range]
    · rw [numCSPd_of_not_valid hv]
      exact Nat.zero_le _
  have hlt : 2 ^ I.numVars < 2 ^ (I.numVars + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos I.numVars; omega
  exact lt_of_le_of_lt hle hlt

/-! ### Width-0 vs. positive-width characterization inside `OR-conj` / `NAND-conj` -/

theorem rOrK_two_eq_rOr : rOrK 2 = rOr := rOrK_two

theorem rNandK_two_eq_rNand : rNandK 2 = rNand := rNandK_two

/-- An `OR-conj` relation is affine if and only if its normalized width is `0`. -/
theorem isAffine_iff_relWidth_eq_zero_of_isORConj {r : ℕ} {R : BoolRel r} (hOR : IsORConj R) :
    IsAffine R ↔ relWidth R = 0 := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hne
  · constructor
    · intro _; exact relWidth_empty
    · intro _
      refine ⟨[⟨[], true⟩], fun a => by simp [AffineSystem.Holds, AffineEquation.Holds]⟩
  · obtain ⟨φ, ⟨hφ_norm, hφ_def⟩, _⟩ := lemma_conj_norm_OR hne hOR
    have hw : relWidth R = φ.width := relWidth_eq_of_normalized_OR hne hφ_norm hφ_def
    constructor
    · intro haff
      by_contra hne0
      have hge2 : 2 ≤ relWidth R :=
        (relWidth_eq_zero_or_two_le' hne (Or.inl hOR)).resolve_left hne0
      obtain ⟨f, Pin0, Pin1, _, _, _, hspec⟩ :=
        exists_orConj_orK_pinning hne hOR le_rfl hge2
      let lift (a : Fin 2 → Bool) : Fin r → Bool := fun k =>
        if h : ∃ i, f i = k then a (Classical.choose h) else if k ∈ Pin1 then true else false
      have h01 : lift (fun i => decide (i = 1)) ∈ R :=
        (hspec (fun i => decide (i = 1))).mp (by rw [rOrK_two]; simp [mem_rOr])
      have h10 : lift (fun i => decide (i = 0)) ∈ R :=
        (hspec (fun i => decide (i = 0))).mp (by rw [rOrK_two]; simp [mem_rOr])
      have h11 : lift (fun _ => true) ∈ R :=
        (hspec (fun _ => true)).mp (by rw [rOrK_two]; simp [mem_rOr])
      have h00_not : lift (fun _ => false) ∉ R := fun h => by
        have := (hspec (fun _ => false)).mpr h
        rw [rOrK_two] at this
        simp [mem_rOr] at this
      let M : Fin 3 → Fin r → Bool := fun j =>
        match j with
        | 0 => lift (fun i => decide (i = 1))
        | 1 => lift (fun i => decide (i = 0))
        | 2 => lift (fun _ => true)
      have hM : ∀ j : Fin 3, M j ∈ (R : Set (Fin r → Bool)) := fun j => by
        fin_cases j <;> simpa [M] using (by assumption)
      have hpar3 : ∀ g : Fin 3 → Bool, Cslib.parity 3 g = (g 0 ^^ g 1 ^^ g 2) := fun g => by
        have hg : g = fun j : Fin 3 => match j with | 0 => g 0 | 1 => g 1 | 2 => g 2 := by
          funext j; fin_cases j <;> rfl
        rw [hg]; cases g 0 <;> cases g 1 <;> cases g 2 <;> decide
      have hpar := (isAffine_iff_parity R).mp haff M hM
      simp only [Finset.mem_coe] at hpar
      apply h00_not
      convert hpar using 1
      funext k
      rw [hpar3]
      simp only [M]
      by_cases hex : ∃ i : Fin 2, f i = k
      · simp only [lift, hex, ↓reduceDIte]
        generalize Classical.choose hex = idx
        fin_cases idx <;> decide
      · simp only [lift, hex, ↓reduceDIte]
        by_cases hk : k ∈ Pin1 <;> simp [hk]
    · intro hw0
      rw [hw] at hw0
      have hemp : φ.clauses = ∅ := by
        ext S; simp only [Finset.notMem_empty, iff_false]
        intro hS
        have h2 := hφ_norm.2.1 S hS
        have hle : S.card ≤ φ.width := Finset.le_sup (f := Finset.card) hS
        omega
      refine ⟨φ.pins0.toList.map (fun i => ⟨[i], false⟩) ++
        φ.pins1.toList.map (fun i => ⟨[i], true⟩), fun a => ?_⟩
      rw [hφ_def a]
      simp only [ORConjFormula.evalOR_iff, hemp, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true, AffineSystem.Holds, List.mem_append, List.mem_map,
        Finset.mem_toList]
      constructor
      · rintro ⟨h0, h1⟩ e (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · simp [AffineEquation.Holds, h0 i hi]
        · simp [AffineEquation.Holds, h1 i hi]
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · simpa [AffineEquation.Holds] using h ⟨[i], false⟩ (Or.inl ⟨i, hi, rfl⟩)
        · simpa [AffineEquation.Holds] using h ⟨[i], true⟩ (Or.inr ⟨i, hi, rfl⟩)

/-- A `NAND-conj` relation is affine if and only if its normalized width is `0`. -/
theorem isAffine_iff_relWidth_eq_zero_of_isNANDConj {r : ℕ} {R : BoolRel r} (hNAND : IsNANDConj R) :
    IsAffine R ↔ relWidth R = 0 := by
  have hOR : IsORConj (bwComp R) := isORConj_bwComp_iff.mpr hNAND
  have hw : relWidth (bwComp R) = relWidth R := relWidth_bwComp (Or.inr hNAND)
  rw [← hw, ← isAffine_iff_relWidth_eq_zero_of_isORConj hOR]
  rw [isAffine_iff_parity, isAffine_iff_parity]
  have hpar3 : ∀ g : Fin 3 → Bool, Cslib.parity 3 g = (g 0 ^^ g 1 ^^ g 2) := fun g => by
    have hg : g = fun j : Fin 3 => match j with | 0 => g 0 | 1 => g 1 | 2 => g 2 := by
      funext j; fin_cases j <;> rfl
    rw [hg]; cases g 0 <;> cases g 1 <;> cases g 2 <;> decide
  constructor
  · intro h M hM
    have hM' : ∀ j : Fin 3, (fun k => !M j k) ∈ (R : Set (Fin r → Bool)) := fun j => by
      have hj := hM j; simp only [Finset.mem_coe] at hj ⊢
      exact mem_bwComp.mp hj
    have h1 := h (fun j k => !M j k) hM'
    simp only [Finset.mem_coe, mem_bwComp] at h1 ⊢
    convert h1 using 1
    funext k
    rw [hpar3, hpar3]
    cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl
  · intro h M hM
    have hM' : ∀ j : Fin 3, (fun k => !M j k) ∈ (bwComp R : Set (Fin r → Bool)) := fun j => by
      have hj := hM j; simp only [Finset.mem_coe] at hj ⊢
      rw [mem_bwComp]; simpa using hj
    have h1 := h (fun j k => !M j k) hM'
    simp only [Finset.mem_coe, mem_bwComp] at h1 ⊢
    convert h1 using 1
    funext k
    rw [hpar3, hpar3]
    cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl

/-- An `OR-conj` relation that is not `NAND-conj` has width at least `2` (hence `R_OR ≤_ppp R`). -/
theorem two_le_relWidth_of_isORConj_not_isNANDConj {r : ℕ} {R : BoolRel r}
    (hOR : IsORConj R) (hnNAND : ¬ IsNANDConj R) : 2 ≤ relWidth R := by
  classical
  have hne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hnNAND ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalNAND_iff]⟩
  rcases relWidth_eq_zero_or_two_le' hne (Or.inl hOR) with hw0 | hw2
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
    rw [relWidth_eq_of_normalized_OR hne hnorm hdef] at hw0
    have hemp : φ.clauses = ∅ := by
      ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
      have h2 := hnorm.2.1 S hS
      have hle : S.card ≤ φ.width := Finset.le_sup (f := Finset.card) hS
      omega
    exact absurd ⟨⟨φ.pins0, φ.pins1, ∅⟩, fun a => by
      rw [hdef a]; simp [ORConjFormula.evalOR_iff, ORConjFormula.evalNAND_iff, hemp]⟩ hnNAND
  · exact hw2

/-- A `NAND-conj` relation that is not `OR-conj` has width at least `2`
(hence `R_NAND ≤_ppp R`). -/
theorem two_le_relWidth_of_isNANDConj_not_isORConj {r : ℕ} {R : BoolRel r}
    (hNAND : IsNANDConj R) (hnOR : ¬ IsORConj R) : 2 ≤ relWidth R := by
  have hOR' : IsORConj (bwComp R) := isORConj_bwComp_iff.mpr hNAND
  have hnNAND' : ¬ IsNANDConj (bwComp R) := fun h =>
    hnOR (by simpa [bwComp_bwComp] using isORConj_bwComp_iff.mpr h)
  have hw : relWidth (bwComp R) = relWidth R := relWidth_bwComp (Or.inr hNAND)
  rw [← hw]
  exact two_le_relWidth_of_isORConj_not_isNANDConj hOR' hnNAND'

/-! ### Obstructions from `DSimulatesEq` (`d ≥ 2`, `Γ ⊄ OR-conj`, `Γ ⊄ NAND-conj`) -/

/-- No language can `d`-simulate equality for `d ≤ 1`. -/
theorem two_le_of_dSimulatesEq {Rel : Type} {d : ℕ} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (hsim : DSimulatesEq d arity sem) : 2 ≤ d := by
  by_contra hlt; push Not at hlt
  obtain ⟨ℓ, hℓ, F, m, hm, _, _, _, hport_deg, hports_eq, hcard0, _⟩ := hsim 2 le_rfl
  have h0_deg : F.vars.count 0 = 0 := by have := hport_deg 0 (by omega); omega
  have h0_not : 0 ∉ F.vars := List.count_eq_zero.mp h0_deg
  have hne0 : (Finset.univ.filter fun σ : Fin ℓ → Bool =>
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
      ∀ i : Fin ℓ, i.val < 2 → σ i = false).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨σ, hσ⟩ := hne0
  obtain ⟨hsat, hσ0⟩ := (Finset.mem_filter.mp hσ).2
  let σ' : Fin ℓ → Bool := Function.update σ ⟨0, by omega⟩ true
  have hsat' : F.eval (withPinsSem sem)
      (fun v => if hv : v < ℓ then σ' ⟨v, hv⟩ else false) = true := by
    refine (CSP.eval_congr fun v hv => ?_).trans hsat
    have hv0 : v ≠ 0 := fun h => h0_not (h ▸ hv)
    by_cases hltv : v < ℓ
    · have hne : (⟨v, hltv⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := fun h => hv0 (congrArg Fin.val h)
      simp [hltv, σ', hne]
    · simp [hltv]
  rcases hports_eq σ' hsat' with hf | ht
  · have h0t : σ' ⟨0, by omega⟩ = true := by simp [σ']
    have h0f := hf ⟨0, by omega⟩ (show 0 < 2 by omega)
    exact Bool.false_ne_true (h0f.symm.trans h0t)
  · have h1f : σ' ⟨1, by omega⟩ = false := by
      have hne : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := by intro h; simp at h
      simpa [σ', hne] using hσ0 ⟨1, by omega⟩ (show 1 < 2 by omega)
    have h1t := ht ⟨1, by omega⟩ (show 1 < 2 by omega)
    exact Bool.false_ne_true (h1f.symm.trans h1t)

private theorem isORConj_withPins {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (h : ∀ r : Rel, IsORConj (langRel arity sem r)) :
    ∀ r : WithPins Rel, IsORConj (langRel (withPinsArity arity) (withPinsSem sem) r)
  | .base r => h r
  | .pinZero =>
    ⟨⟨{⟨0, by simp⟩}, ∅, ∅⟩, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinZero_singleton, ORConjFormula.evalOR_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      cases a ⟨0, by simp⟩ <;> simp⟩
  | .pinOne =>
    ⟨⟨∅, {⟨0, by simp⟩}, ∅⟩, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinOne_singleton, ORConjFormula.evalOR_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, true_and]⟩

private theorem isNANDConj_withPins {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (h : ∀ r : Rel, IsNANDConj (langRel arity sem r)) :
    ∀ r : WithPins Rel, IsNANDConj (langRel (withPinsArity arity) (withPinsSem sem) r)
  | .base r => h r
  | .pinZero =>
    ⟨⟨{⟨0, by simp⟩}, ∅, ∅⟩, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinZero_singleton, ORConjFormula.evalNAND_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      cases a ⟨0, by simp⟩ <;> simp⟩
  | .pinOne =>
    ⟨⟨∅, {⟨0, by simp⟩}, ∅⟩, fun a => by
      rw [mem_langRel]
      have hof : List.ofFn a = [a ⟨0, by simp⟩] := rfl
      rw [hof]
      simp only [withPinsSem_pinOne_singleton, ORConjFormula.evalNAND_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, true_and]⟩

/-- A language contained in `OR-conj` cannot `d`-simulate equality for any `d`. -/
theorem not_forall_isORConj_of_dSimulatesEq {Rel : Type} {d : ℕ} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (hsim : DSimulatesEq d arity sem) :
    ¬ (∀ r : Rel, IsORConj (langRel arity sem r)) := by
  classical
  intro hall
  have hwp := isORConj_withPins hall
  obtain ⟨ℓ, hℓ, F, m, hm, hwf, hvars_lt, _, _, hports_eq, hcard0, hcard1⟩ := hsim 2 le_rfl
  let S_F : BoolRel ℓ := Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true
  have hpm : IsPseudoMonotone S_F := by
    intro a ha b hconst hle
    simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and, CSP.eval, List.all_eq_true]
      at ha ⊢
    intro c hc
    have hcar : c.scope.length = withPinsArity arity c.rel := hwf c hc
    have hRpm : IsPseudoMonotone (langRel (withPinsArity arity) (withPinsSem sem) c.rel) :=
      (prop_OR_monotone _).mp (hwp c.rel)
    let tupA : Fin (withPinsArity arity c.rel) → Bool := fun j =>
      let v := c.scope[j.val]'(hcar.symm ▸ j.2)
      a ⟨v, hvars_lt v (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
    let tupB : Fin (withPinsArity arity c.rel) → Bool := fun j =>
      let v := c.scope[j.val]'(hcar.symm ▸ j.2)
      b ⟨v, hvars_lt v (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
    have ha_mem : tupA ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
      rw [mem_langRel]
      have hca := ha c hc
      simp only [Constraint.eval] at hca
      convert hca using 2
      refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
      have hi_lt : i < c.scope.length := by simpa using hi2
      have hv_lt : c.scope[i] < ℓ :=
        hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
      simp [tupA, hv_lt]
    have hconst_c : ∀ j, IsConstCol (langRel (withPinsArity arity) (withPinsSem sem) c.rel) j →
        tupB j = tupA j := by
      rintro j ⟨val, hval⟩
      let v : Fin ℓ := ⟨c.scope[j.val]'(hcar.symm ▸ j.2),
        hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
      have hv_const : IsConstCol S_F v := by
        refine ⟨val, fun σ hσ => ?_⟩
        have hσc := List.all_eq_true.mp (Finset.mem_filter.mp hσ).2 c hc
        let tupσ : Fin (withPinsArity arity c.rel) → Bool := fun k =>
          σ ⟨c.scope[k.val]'(hcar.symm ▸ k.2),
            hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
        have hσ_mem : tupσ ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
          rw [mem_langRel]
          simp only [Constraint.eval] at hσc
          convert hσc using 2
          refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
          have hi_lt : i < c.scope.length := by simpa using hi2
          have hv_lt : c.scope[i] < ℓ :=
            hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
          simp [tupσ, hv_lt]
        exact hval tupσ hσ_mem
      exact hconst v hv_const
    have hb_mem := hRpm tupA ha_mem tupB hconst_c fun j => hle _
    have hsem := mem_langRel.mp hb_mem
    simp only [Constraint.eval]
    convert hsem using 2
    refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
    have hi_lt : i < c.scope.length := by simpa using hi1
    have hv_lt : c.scope[i] < ℓ :=
      hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
    simp [tupB, hv_lt]
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
    ∀ i : Fin ℓ, i.val < 2 → σ i = false).card)
  obtain ⟨σ₁, hσ₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
    ∀ i : Fin ℓ, i.val < 2 → σ i = true).card)
  obtain ⟨h0_sat, h0_ports⟩ := (Finset.mem_filter.mp hσ₀).2
  obtain ⟨h1_sat, h1_ports⟩ := (Finset.mem_filter.mp hσ₁).2
  have hσ₀_S : σ₀ ∈ S_F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_sat⟩
  have hσ₁_S : σ₁ ∈ S_F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_sat⟩
  let τ : Fin ℓ → Bool := Function.update σ₀ ⟨0, by omega⟩ true
  have hτ_const : ∀ i : Fin ℓ, IsConstCol S_F i → τ i = σ₀ i := by
    rintro i ⟨val, hval⟩
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      have h0 := hval σ₀ hσ₀_S
      have h1 := hval σ₁ hσ₁_S
      rw [h0_ports ⟨0, by omega⟩ (show 0 < 2 by omega)] at h0
      rw [h1_ports ⟨0, by omega⟩ (show 0 < 2 by omega)] at h1
      exact absurd (h0.trans h1.symm) Bool.false_ne_true
    · simp [τ, hi0]
  have hτ_le : ∀ i : Fin ℓ, σ₀ i ≤ τ i := fun i => by
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [τ]
    · simp [τ, hi0]
  have hτ_sat : F.eval (withPinsSem sem)
      (fun v => if hv : v < ℓ then τ ⟨v, hv⟩ else false) = true :=
    (Finset.mem_filter.mp (hpm σ₀ hσ₀_S τ hτ_const hτ_le)).2
  rcases hports_eq τ hτ_sat with hf | ht
  · have h0f := hf ⟨0, by omega⟩ (show 0 < 2 by omega)
    simp [τ] at h0f
  · have h1t := ht ⟨1, by omega⟩ (show 1 < 2 by omega)
    have hne : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    have h1f := h0_ports ⟨1, by omega⟩ (show 1 < 2 by omega)
    simp [τ, hne, h1f] at h1t

/-- A language contained in `NAND-conj` cannot `d`-simulate equality for any `d`. -/
theorem not_forall_isNANDConj_of_dSimulatesEq {Rel : Type} {d : ℕ} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (hsim : DSimulatesEq d arity sem) :
    ¬ (∀ r : Rel, IsNANDConj (langRel arity sem r)) := by
  classical
  intro hall
  have hwp := isNANDConj_withPins hall
  obtain ⟨ℓ, hℓ, F, m, hm, hwf, hvars_lt, _, _, hports_eq, hcard0, hcard1⟩ := hsim 2 le_rfl
  let S_F : BoolRel ℓ := Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true
  have hpa : IsPseudoAntitone S_F := by
    intro a ha b hconst hle
    simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and, CSP.eval, List.all_eq_true]
      at ha ⊢
    intro c hc
    have hcar : c.scope.length = withPinsArity arity c.rel := hwf c hc
    have hRpa : IsPseudoAntitone (langRel (withPinsArity arity) (withPinsSem sem) c.rel) :=
      (prop_NAND_antitone _).mp (hwp c.rel)
    let tupA : Fin (withPinsArity arity c.rel) → Bool := fun j =>
      let v := c.scope[j.val]'(hcar.symm ▸ j.2)
      a ⟨v, hvars_lt v (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
    let tupB : Fin (withPinsArity arity c.rel) → Bool := fun j =>
      let v := c.scope[j.val]'(hcar.symm ▸ j.2)
      b ⟨v, hvars_lt v (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
    have ha_mem : tupA ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
      rw [mem_langRel]
      have hca := ha c hc
      simp only [Constraint.eval] at hca
      convert hca using 2
      refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
      have hi_lt : i < c.scope.length := by simpa using hi2
      have hv_lt : c.scope[i] < ℓ :=
        hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
      simp [tupA, hv_lt]
    have hconst_c : ∀ j, IsConstCol (langRel (withPinsArity arity) (withPinsSem sem) c.rel) j →
        tupB j = tupA j := by
      rintro j ⟨val, hval⟩
      let v : Fin ℓ := ⟨c.scope[j.val]'(hcar.symm ▸ j.2),
        hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
      have hv_const : IsConstCol S_F v := by
        refine ⟨val, fun σ hσ => ?_⟩
        have hσc := List.all_eq_true.mp (Finset.mem_filter.mp hσ).2 c hc
        let tupσ : Fin (withPinsArity arity c.rel) → Bool := fun k =>
          σ ⟨c.scope[k.val]'(hcar.symm ▸ k.2),
            hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
        have hσ_mem : tupσ ∈ langRel (withPinsArity arity) (withPinsSem sem) c.rel := by
          rw [mem_langRel]
          simp only [Constraint.eval] at hσc
          convert hσc using 2
          refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
          have hi_lt : i < c.scope.length := by simpa using hi2
          have hv_lt : c.scope[i] < ℓ :=
            hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
          simp [tupσ, hv_lt]
        exact hval tupσ hσ_mem
      exact hconst v hv_const
    have hb_mem := hRpa tupA ha_mem tupB hconst_c fun j => hle _
    have hsem := mem_langRel.mp hb_mem
    simp only [Constraint.eval]
    convert hsem using 2
    refine List.ext_getElem (by simp [hcar]) fun i hi1 hi2 => ?_
    have hi_lt : i < c.scope.length := by simpa using hi1
    have hv_lt : c.scope[i] < ℓ :=
      hvars_lt _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi_lt⟩)
    simp [tupB, hv_lt]
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
    ∀ i : Fin ℓ, i.val < 2 → σ i = false).card)
  obtain ⟨σ₁, hσ₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun σ : Fin ℓ → Bool =>
    F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
    ∀ i : Fin ℓ, i.val < 2 → σ i = true).card)
  obtain ⟨h0_sat, h0_ports⟩ := (Finset.mem_filter.mp hσ₀).2
  obtain ⟨h1_sat, h1_ports⟩ := (Finset.mem_filter.mp hσ₁).2
  have hσ₀_S : σ₀ ∈ S_F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_sat⟩
  have hσ₁_S : σ₁ ∈ S_F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_sat⟩
  let τ : Fin ℓ → Bool := Function.update σ₁ ⟨0, by omega⟩ false
  have hτ_const : ∀ i : Fin ℓ, IsConstCol S_F i → τ i = σ₁ i := by
    rintro i ⟨val, hval⟩
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      have h0 := hval σ₀ hσ₀_S
      have h1 := hval σ₁ hσ₁_S
      rw [h0_ports ⟨0, by omega⟩ (show 0 < 2 by omega)] at h0
      rw [h1_ports ⟨0, by omega⟩ (show 0 < 2 by omega)] at h1
      exact absurd (h0.trans h1.symm) Bool.false_ne_true
    · simp [τ, hi0]
  have hτ_le : ∀ i : Fin ℓ, τ i ≤ σ₁ i := fun i => by
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [τ]
    · simp [τ, hi0]
  have hτ_sat : F.eval (withPinsSem sem)
      (fun v => if hv : v < ℓ then τ ⟨v, hv⟩ else false) = true :=
    (Finset.mem_filter.mp (hpa σ₁ hσ₁_S τ hτ_const hτ_le)).2
  rcases hports_eq τ hτ_sat with hf | ht
  · have h1f := hf ⟨1, by omega⟩ (show 1 < 2 by omega)
    have hne : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    have h1t := h1_ports ⟨1, by omega⟩ (show 1 < 2 by omega)
    simp [τ, hne, h1t] at h1f
  · have h0t := ht ⟨0, by omega⟩ (show 0 < 2 by omega)
    simp [τ] at h0t

private theorem sem_eq_singleSem_of_length {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (r : Rel) (xs : List Bool) (h : xs.length = arity r) :
    sem r xs = singleSem (langRel arity sem r) () xs := by
  rw [singleSem_of_length _ () h]
  simp only [mem_langRel]
  have hof : List.ofFn (fun i : Fin (arity r) => xs[i.val]'(h.symm ▸ i.2)) = xs := by
    refine List.ext_getElem (by simp [h]) fun i hi1 hi2 => by simp
  rw [hof]
  cases sem r xs <;> simp

private theorem list_all_eq_of_forall {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Every language that is neither contained in `OR-conj` nor in `NAND-conj` admits a uniform
`BinaryEqGadget`. -/
theorem exists_binaryEqGadget_of_not_or_not_nand {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool}
    (hnOR : ¬ ∀ r : Rel, IsORConj (langRel arity sem r))
    (hnNAND : ¬ ∀ r : Rel, IsNANDConj (langRel arity sem r)) :
    Nonempty (BinaryEqGadget arity sem) := by
  classical
  push Not at hnOR hnNAND
  obtain ⟨r₁, hr₁⟩ := hnOR
  obtain ⟨r₂, hr₂⟩ := hnNAND
  have liftSingle : ∀ (r : Rel),
      BinaryEqGadget (fun _ : Unit => arity r) (singleSem (langRel arity sem r)) →
      BinaryEqGadget arity sem := fun r G => by
    -- Re-check `mapLang` on well-formed constraints: `sem r xs` and `singleSem (langRel r) () xs`
    -- agree on every list of length `arity r`, which holds for every constraint in `G.formula`.
    let liftPin : WithPins Unit → WithPins Rel
      | .base () => .base r
      | .pinZero => .pinZero
      | .pinOne => .pinOne
    let F' : CSP (WithPins Rel) ℕ := G.formula.map fun c => ⟨liftPin c.rel, c.scope⟩
    have hvars : F'.vars = G.formula.vars := by simp [F', CSP.vars, List.flatMap_map]
    have heval : ∀ σ : ℕ → Bool,
        F'.eval (withPinsSem sem) σ =
          G.formula.eval (withPinsSem (singleSem (langRel arity sem r))) σ := by
      intro σ
      simp only [F', CSP.eval, List.all_map]
      refine list_all_eq_of_forall G.formula _ _ fun c hc => ?_
      have hwf := G.wf c hc
      cases hrel : c.rel with
      | base u =>
        have hlen : (c.scope.map σ).length = arity r := by simpa [hrel] using hwf
        simp only [Function.comp_apply, Constraint.eval, liftPin, withPinsSem_base, hrel]
        exact sem_eq_singleSem_of_length r _ hlen
      | pinZero =>
        simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
        cases c.scope.map σ with
        | nil => rfl
        | cons b bs => cases b <;> cases bs <;> rfl
      | pinOne =>
        simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
        cases c.scope.map σ with
        | nil => rfl
        | cons b bs => cases b <;> cases bs <;> rfl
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
  rcases thrm_trichotomy_core (langRel arity sem r₁) with hOR₁ | hNAND₁ | hCore₁
  · exact absurd hOR₁ hr₁
  · rcases thrm_trichotomy_core (langRel arity sem r₂) with hOR₂ | hNAND₂ | hCore₂
    · have hw₁ : 2 ≤ relWidth (langRel arity sem r₁) :=
        two_le_relWidth_of_isNANDConj_not_isORConj hNAND₁ hr₁
      have hw₂ : 2 ≤ relWidth (langRel arity sem r₂) :=
        two_le_relWidth_of_isORConj_not_isNANDConj hOR₂ hr₂
      have hOR_ppp : PPPReducible rOr (langRel arity sem r₂) :=
        rOrK_two_eq_rOr ▸ lemma_ORconj_OR hOR₂ le_rfl hw₂
      have hNAND_ppp : PPPReducible rNand (langRel arity sem r₁) :=
        rNandK_two_eq_rNand ▸ lemma_NANDconj_NAND hNAND₁ le_rfl hw₁
      obtain ⟨G⟩ := lemma_OR_NAND_eq_gadget hOR_ppp hNAND_ppp
      let liftPin : WithPins Bool → WithPins Rel
        | .base false => .base r₂
        | .base true => .base r₁
        | .pinZero => .pinZero
        | .pinOne => .pinOne
      let F' : CSP (WithPins Rel) ℕ := G.formula.map fun c => ⟨liftPin c.rel, c.scope⟩
      have hvars : F'.vars = G.formula.vars := by simp [F', CSP.vars, List.flatMap_map]
      have heval : ∀ σ : ℕ → Bool,
          F'.eval (withPinsSem sem) σ =
            G.formula.eval (withPinsSem
              (pairSem (langRel arity sem r₂) (langRel arity sem r₁))) σ := by
        intro σ
        simp only [F', CSP.eval, List.all_map]
        refine list_all_eq_of_forall G.formula _ _ fun c hc => ?_
        have hwf := G.wf c hc
        cases hrel : c.rel with
        | base b =>
          cases b
          · have hlen : (c.scope.map σ).length = arity r₂ := by simpa [hrel] using hwf
            simp only [Function.comp_apply, Constraint.eval, liftPin, withPinsSem_base,
              pairSem_false, hrel]
            exact sem_eq_singleSem_of_length r₂ _ hlen
          · have hlen : (c.scope.map σ).length = arity r₁ := by simpa [hrel] using hwf
            simp only [Function.comp_apply, Constraint.eval, liftPin, withPinsSem_base,
              pairSem_true, hrel]
            exact sem_eq_singleSem_of_length r₁ _ hlen
        | pinZero =>
          simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
          cases c.scope.map σ with
          | nil => rfl
          | cons b bs => cases b <;> cases bs <;> rfl
        | pinOne =>
          simp only [Function.comp_apply, Constraint.eval, liftPin, hrel]
          cases c.scope.map σ with
          | nil => rfl
          | cons b bs => cases b <;> cases bs <;> rfl
      refine ⟨⟨G.auxVars, F', G.mult, G.mult_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have h0 := G.wf c₀ hc₀
        cases hr : c₀.rel with
        | base b => cases b <;> simpa [liftPin, hr] using h0
        | pinZero => simpa [liftPin, hr] using h0
        | pinOne => simpa [liftPin, hr] using h0
      · rw [hvars]; exact G.vars_lt
      · rw [hvars]; exact G.port0_deg
      · rw [hvars]; exact G.port1_deg
      · rw [hvars]; exact G.aux_deg
      · simpa only [heval] using G.card_00
      · simpa only [heval] using G.card_11
      · intro τ; rw [heval]; exact G.no_10 τ
    · exact absurd hNAND₂ hr₂
    · exact ⟨liftSingle r₂ hCore₂.toBinaryEqGadget.some⟩
  · exact ⟨liftSingle r₁ hCore₁.toBinaryEqGadget.some⟩

/-! ### Uniform 3-port cycle gadget unifying `d = 2` and `d ≥ 3` -/

/-- A fixed 3-port `(Γ ∪ Γ_pin)` cycle-link gadget on `3 + auxVars` variables:
port `0` (`link_in`, degree `≤ 1`), port `1` (`link_out`, degree `≤ 1`), port `2`
(`occ`, degree `≤ d - 1`), and auxiliary variables `3, ..., 3 + auxVars - 1` (degree `≤ d`),
enforcing `0 ≤ 2 ≤ 1` with equal multiplicity `mult ≥ 1` on `(0, 0, 0)` and `(1, 1, 1)`. -/
structure TernaryCycleGadget {Rel : Type} (d : ℕ) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) where
  /-- Number of auxiliary variables (`3, ..., 3 + auxVars - 1`). -/
  auxVars : ℕ
  /-- The gadget CSP formula. -/
  formula : CSP (WithPins Rel) ℕ
  /-- Exact multiplicity for `(0, 0, 0)` and `(1, 1, 1)` port settings. -/
  mult : ℕ
  /-- Multiplicity is positive. -/
  mult_pos : 1 ≤ mult
  /-- All constraints have exact arity. -/
  wf : formula.WellFormed (withPinsArity arity)
  /-- All variables lie in `< 3 + auxVars`. -/
  vars_lt : ∀ v ∈ formula.vars, v < 3 + auxVars
  /-- Port `0` (`link_in`) has degree `≤ 1`. -/
  port0_deg : formula.vars.count 0 ≤ 1
  /-- Port `1` (`link_out`) has degree `≤ 1`. -/
  port1_deg : formula.vars.count 1 ≤ 1
  /-- Port `2` (`occ`) has degree `≤ d - 1`. -/
  port2_deg : formula.vars.count 2 ≤ d - 1
  /-- Every auxiliary variable has degree `≤ d`. -/
  aux_deg : ∀ v, 3 ≤ v → formula.vars.count v ≤ d
  /-- Every satisfying assignment obeys `port0 ≤ port2 ≤ port1`. -/
  horder : ∀ σ : Fin (3 + auxVars) → Bool,
    formula.eval (withPinsSem sem)
      (fun v => if hv : v < 3 + auxVars then σ ⟨v, hv⟩ else false) = true →
    (σ ⟨0, by omega⟩ = true → σ ⟨2, by omega⟩ = true) ∧
    (σ ⟨2, by omega⟩ = true → σ ⟨1, by omega⟩ = true)
  /-- Number of auxiliary extensions for `(0, 0, 0)` equals `mult`. -/
  card_000 :
    (Finset.univ.filter fun τ : Fin auxVars → Bool =>
      formula.eval (withPinsSem sem)
        (fun v => if v < 3 then false
          else if h : v - 3 < auxVars then τ ⟨v - 3, h⟩ else false) = true).card = mult
  /-- Number of auxiliary extensions for `(1, 1, 1)` equals `mult`. -/
  card_111 :
    (Finset.univ.filter fun τ : Fin auxVars → Bool =>
      formula.eval (withPinsSem sem)
        (fun v => if v < 3 then true
          else if h : v - 3 < auxVars then τ ⟨v - 3, h⟩ else false) = true).card = mult

/-- Build a `TernaryCycleGadget 2` directly from `DSimulatesEqK 2 arity sem 3`. -/
private noncomputable def ternaryGadgetOfDegTwo {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (h3 : DSimulatesEqK 2 arity sem 3) :
    TernaryCycleGadget 2 arity sem := by
  classical
  let ℓ := Classical.choose h3
  have h3' := Classical.choose_spec h3
  let hℓ : 3 ≤ ℓ := Classical.choose h3'
  have h3'' := Classical.choose_spec h3'
  let F := Classical.choose h3''
  have h3''' := Classical.choose_spec h3''
  let m := Classical.choose h3'''
  obtain ⟨hm, hwf, hvars, hmax, hport, hports_eq, hcard0, hcard1⟩ := Classical.choose_spec h3'''
  have hℓeq : 3 + (ℓ - 3) = ℓ := by omega
  have hcard_c : ∀ c : Bool,
      (Finset.univ.filter fun τ : Fin (ℓ - 3) → Bool =>
        F.eval (withPinsSem sem)
          (fun v => if v < 3 then c
            else if h : v - 3 < ℓ - 3 then τ ⟨v - 3, h⟩ else false) = true).card =
      (Finset.univ.filter fun σ : Fin ℓ → Bool =>
        F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
        ∀ i : Fin ℓ, i.val < 3 → σ i = c).card := by
    intro c
    refine Finset.card_bij
      (fun τ _ (i : Fin ℓ) => if h : i.val < 3 then c else τ ⟨i.val - 3, by omega⟩)
      (fun τ hτ => ?_) (fun τ₁ _ τ₂ _ heq => ?_) (fun σ hσ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨(CSP.eval_congr fun v _ => ?_).trans hτ, fun i hi => by simp [hi]⟩
      by_cases hv3 : v < 3
      · simp [hv3, show v < ℓ by omega]
      · by_cases hvℓ : v < ℓ
        · simp [hv3, hvℓ, show v - 3 < ℓ - 3 by omega]
        · simp [hv3, hvℓ, show ¬ (v - 3 < ℓ - 3) by omega]
    · funext j
      have := congrFun heq ⟨j.val + 3, by omega⟩
      simp only [show ¬ (j.val + 3 < 3) by omega, ↓reduceDIte] at this
      simpa using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨fun j => σ ⟨j.val + 3, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine (CSP.eval_congr fun v _ => ?_).trans hσ.1
        by_cases hv3 : v < 3
        · simp [hv3, show v < ℓ by omega, hσ.2 ⟨v, by omega⟩ hv3]
        · by_cases hvℓ : v < ℓ
          · have hsub : v - 3 + 3 = v := by omega
            simp only [hv3, hvℓ, show v - 3 < ℓ - 3 by omega, ↓reduceIte, ↓reduceDIte]
            congr 1; exact Fin.ext hsub
          · simp [hv3, hvℓ, show ¬ (v - 3 < ℓ - 3) by omega]
      · funext i
        by_cases hi : i.val < 3
        · simp [hi, hσ.2 i hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
  refine ⟨ℓ - 3, F, m, hm, hwf, fun v hv => by have := hvars v hv; omega,
    hport 0 (by omega), hport 1 (by omega), hport 2 (by omega), fun v _ => hmax v, ?_, ?_, ?_⟩
  · intro σ hsat
    let σ' : Fin ℓ → Bool := fun i => σ ⟨i.val, by omega⟩
    have hsat' : F.eval (withPinsSem sem)
        (fun v => if hv : v < ℓ then σ' ⟨v, hv⟩ else false) = true := by
      refine (CSP.eval_congr fun v _ => ?_).trans hsat
      by_cases hv : v < ℓ
      · simp [hv, show v < 3 + (ℓ - 3) by omega, σ']
      · simp [hv, show ¬ (v < 3 + (ℓ - 3)) by omega]
    rcases hports_eq σ' hsat' with hf | ht
    · have h0 : σ ⟨0, by omega⟩ = false := hf ⟨0, by omega⟩ (show 0 < 3 by omega)
      have h2 : σ ⟨2, by omega⟩ = false := hf ⟨2, by omega⟩ (show 2 < 3 by omega)
      exact ⟨fun h => absurd (h0.symm.trans h) Bool.false_ne_true,
        fun h => absurd (h2.symm.trans h) Bool.false_ne_true⟩
    · exact ⟨fun _ => ht ⟨2, by omega⟩ (show 2 < 3 by omega),
        fun _ => ht ⟨1, by omega⟩ (show 1 < 3 by omega)⟩
  · rw [hcard_c false, hcard0]
  · rw [hcard_c true, hcard1]

/-- Chain two copies of a `BinaryEqGadget` (`0 → 2` and `2 → 1`) into a `TernaryCycleGadget d`
for every `d ≥ 3`. -/
private noncomputable def ternaryGadgetOfBinary {Rel : Type} {d : ℕ} (hd : 3 ≤ d)
    {arity : Rel → ℕ} {sem : Rel → List Bool → Bool} (G : BinaryEqGadget arity sem) :
    TernaryCycleGadget d arity sem := by
  classical
  let ρ₁ : ℕ → ℕ := fun v => if v = 0 then 0 else if v = 1 then 2 else 3 + (v - 2)
  let ρ₂ : ℕ → ℕ := fun v => if v = 0 then 2 else if v = 1 then 1 else 3 + G.auxVars + (v - 2)
  let F : CSP (WithPins Rel) ℕ := G.formula.relabel ρ₁ ++ G.formula.relabel ρ₂
  have hρ₁_inj : ∀ u < 2 + G.auxVars, ∀ v < 2 + G.auxVars, ρ₁ u = ρ₁ v → u = v := by
    intro u hu v hv heq; dsimp only [ρ₁] at heq; split_ifs at heq <;> omega
  have hρ₂_inj : ∀ u < 2 + G.auxVars, ∀ v < 2 + G.auxVars, ρ₂ u = ρ₂ v → u = v := by
    intro u hu v hv heq; dsimp only [ρ₂] at heq; split_ifs at heq <;> omega
  have hcnt_map : ∀ (ρ : ℕ → ℕ) (l : List ℕ) (w : ℕ),
      (∀ v ∈ l, v < 2 + G.auxVars) →
      (∀ u < 2 + G.auxVars, ∀ v < 2 + G.auxVars, ρ u = ρ v → u = v) →
      (l.map ρ).count w ≤
        if h : ∃ u < 2 + G.auxVars, ρ u = w then l.count (Classical.choose h) else 0 := by
    intro ρ l w hl hinj
    split_ifs with hex
    · obtain ⟨hu, hwu⟩ := Classical.choose_spec hex
      set u := Classical.choose hex
      rw [← hwu]
      have : ∀ xs : List ℕ, (∀ v ∈ xs, v < 2 + G.auxVars) →
        (xs.map ρ).count (ρ u) = xs.count u := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          have ha := hxs a (List.mem_cons_self ..)
          have htl : ∀ v ∈ tl, v < 2 + G.auxVars := fun v hv => hxs v (List.mem_cons_of_mem a hv)
          simp only [List.map_cons, List.count_cons, ih htl]
          by_cases h1 : a = u
          · subst h1; simp
          · have h2 : ρ a ≠ ρ u := fun h => h1 (hinj a ha u hu h)
            simp [h1, h2]
      exact le_of_eq (this l hl)
    · rw [List.count_eq_zero.mpr fun hm => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
        exact hex ⟨u, hl u hu, rfl⟩]
  have hF_vars : F.vars = G.formula.vars.map ρ₁ ++ G.formula.vars.map ρ₂ := by
    simp only [F, CSP.vars, List.flatMap_append]
    change (G.formula.relabel ρ₁).vars ++ (G.formula.relabel ρ₂).vars = _
    rw [CSP.vars_relabel, CSP.vars_relabel]; rfl
  have hdeg1 : ∀ w : ℕ, (G.formula.vars.map ρ₁).count w ≤
      (if w = 0 then 1 else 0) + (if w = 2 then 1 else 0) +
      (if 3 ≤ w ∧ w < 3 + G.auxVars then 2 else 0) := by
    intro w
    have h := hcnt_map ρ₁ G.formula.vars w G.vars_lt hρ₁_inj
    split_ifs at h with hex
    · obtain ⟨hu, hwu⟩ := Classical.choose_spec hex
      set u := Classical.choose hex
      rcases u with _ | _ | u'
      · have hw0 : w = 0 := by simpa [ρ₁] using hwu.symm
        have hp := G.port0_deg; rw [hw0] at h ⊢; simp; omega
      · have hw2 : w = 2 := by simpa [ρ₁] using hwu.symm
        have hp := G.port1_deg; have h1e : (0 + 1 : ℕ) = 1 := rfl
        rw [hw2, h1e] at h; rw [hw2]; simp; omega
      · have hwu' : w = 3 + u' := by simpa [ρ₁] using hwu.symm
        have ha := G.aux_deg (u' + 2) (by omega)
        have hcnt_eq : G.formula.vars.count (u' + 1 + 1) = G.formula.vars.count (u' + 2) := rfl
        have hlo : 3 ≤ w := by omega
        have hhi : w < 3 + G.auxVars := by omega
        simp only [hlo, hhi, and_self, ↓reduceIte]; omega
    · omega
  have hdeg2 : ∀ w : ℕ, (G.formula.vars.map ρ₂).count w ≤
      (if w = 2 then 1 else 0) + (if w = 1 then 1 else 0) +
      (if 3 + G.auxVars ≤ w ∧ w < 3 + 2 * G.auxVars then 2 else 0) := by
    intro w
    have h := hcnt_map ρ₂ G.formula.vars w G.vars_lt hρ₂_inj
    split_ifs at h with hex
    · obtain ⟨hu, hwu⟩ := Classical.choose_spec hex
      set u := Classical.choose hex
      rcases u with _ | _ | u'
      · have hw2 : w = 2 := by simpa [ρ₂] using hwu.symm
        have hp := G.port0_deg; rw [hw2] at h ⊢; simp; omega
      · have hw1 : w = 1 := by simpa [ρ₂] using hwu.symm
        have hp := G.port1_deg; have h1e : (0 + 1 : ℕ) = 1 := rfl
        rw [hw1, h1e] at h; rw [hw1]; simp; omega
      · have hwu' : w = 3 + G.auxVars + u' := by simpa [ρ₂] using hwu.symm
        have ha := G.aux_deg (u' + 2) (by omega)
        have hcnt_eq : G.formula.vars.count (u' + 1 + 1) = G.formula.vars.count (u' + 2) := rfl
        have hlo : 3 + G.auxVars ≤ w := by omega
        have hhi : w < 3 + 2 * G.auxVars := by omega
        simp only [hlo, hhi, and_self, ↓reduceIte]; omega
    · omega
  have heval : ∀ σ : ℕ → Bool,
      F.eval (withPinsSem sem) σ = true ↔
      G.formula.eval (withPinsSem sem) (σ ∘ ρ₁) = true ∧
      G.formula.eval (withPinsSem sem) (σ ∘ ρ₂) = true := by
    intro σ
    simp only [F, CSP.eval, List.all_append, Bool.and_eq_true]
    change ((G.formula.relabel ρ₁).eval (withPinsSem sem) σ = true ∧
      (G.formula.relabel ρ₂).eval (withPinsSem sem) σ = true) ↔ _
    rw [CSP.eval_relabel, CSP.eval_relabel]; rfl
  have hcard_c : ∀ c : Bool,
      (Finset.univ.filter fun τ : Fin (2 * G.auxVars) → Bool =>
        F.eval (withPinsSem sem)
          (fun v => if v < 3 then c
            else if h : v - 3 < 2 * G.auxVars then τ ⟨v - 3, h⟩ else false) = true).card =
      (Finset.univ.filter fun τ : Fin G.auxVars → Bool =>
        G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true).card *
      (Finset.univ.filter fun τ : Fin G.auxVars → Bool =>
        G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then c else if v = 1 then c
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true).card := by
    intro c
    rw [← Finset.card_product]
    let e : (Fin (2 * G.auxVars) → Bool) ≃ (Fin G.auxVars → Bool) × (Fin G.auxVars → Bool) :=
      { toFun := fun τ => (fun i => τ ⟨i.val, by omega⟩, fun i => τ ⟨G.auxVars + i.val, by omega⟩)
        invFun := fun p i =>
          if h : i.val < G.auxVars then p.1 ⟨i.val, h⟩
          else p.2 ⟨i.val - G.auxVars, by omega⟩
        left_inv := fun τ => by
          funext i; by_cases h : i.val < G.auxVars
          · simp [h]
          · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨τ₁, τ₂⟩ => by
          ext i
          · simp [i.2]
          · simp only [show ¬ (G.auxVars + i.val < G.auxVars) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    refine Finset.card_equiv e fun τ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, heval, e,
      Equiv.coe_fn_mk]
    refine and_congr (Eq.congr_left (CSP.eval_congr fun v hv => ?_))
      (Eq.congr_left (CSP.eval_congr fun v hv => ?_))
    · have hvlt := G.vars_lt v hv
      rcases v with _ | _ | v'
      · simp [ρ₁]
      · simp [ρ₁]
      · have hv' : v' < G.auxVars := by omega
        simp only [Function.comp_apply, ρ₁, show v' + 2 ≠ 0 by omega, show v' + 2 ≠ 1 by omega,
          show v' + 2 - 2 = v' by omega, show ¬ (3 + v' < 3) by omega,
          show 3 + v' - 3 < 2 * G.auxVars by omega, hv', ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
    · have hvlt := G.vars_lt v hv
      rcases v with _ | _ | v'
      · simp [ρ₂]
      · simp [ρ₂]
      · have hv' : v' < G.auxVars := by omega
        simp only [Function.comp_apply, ρ₂, show v' + 2 ≠ 0 by omega, show v' + 2 ≠ 1 by omega,
          show v' + 2 - 2 = v' by omega, show ¬ (3 + G.auxVars + v' < 3) by omega,
          show 3 + G.auxVars + v' - 3 < 2 * G.auxVars by omega, hv', ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  refine ⟨2 * G.auxVars, F, G.mult * G.mult, Nat.mul_pos G.mult_pos G.mult_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1; simpa [Constraint.relabel] using G.wf c₀ hc₀
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h2; simpa [Constraint.relabel] using G.wf c₀ hc₀
  · intro v hv
    rw [hF_vars, List.mem_append] at hv
    rcases hv with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      have := G.vars_lt u hu; dsimp only [ρ₁]; split_ifs <;> omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have := G.vars_lt u hu; dsimp only [ρ₂]; split_ifs <;> omega
  · rw [hF_vars, List.count_append]
    have h1 := hdeg1 0; have h2 := hdeg2 0; simp at h1 h2; omega
  · rw [hF_vars, List.count_append]
    have h1 := hdeg1 1; have h2 := hdeg2 1
    simp only [show ¬ (1 = 0) by omega, show ¬ (1 = 2) by omega,
      show ¬ (3 ≤ 1 ∧ 1 < 3 + G.auxVars) by omega,
      show ¬ (3 + G.auxVars ≤ 1 ∧ 1 < 3 + 2 * G.auxVars) by omega, ↓reduceIte] at h1 h2
    omega
  · rw [hF_vars, List.count_append]
    have h1 := hdeg1 2; have h2 := hdeg2 2
    simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega,
      show ¬ (3 ≤ 2 ∧ 2 < 3 + G.auxVars) by omega,
      show ¬ (3 + G.auxVars ≤ 2 ∧ 2 < 3 + 2 * G.auxVars) by omega, ↓reduceIte] at h1 h2
    omega
  · intro v hv
    rw [hF_vars, List.count_append]
    have h1 := hdeg1 v; have h2 := hdeg2 v
    have hne0 : v ≠ 0 := by omega
    have hne1 : v ≠ 1 := by omega
    have hne2 : v ≠ 2 := by omega
    simp only [hne0, hne1, hne2, ↓reduceIte, zero_add, add_zero] at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro σ hsat
    obtain ⟨h1, h2⟩ := (heval _).mp hsat
    constructor
    · intro h0
      by_contra h2f
      have h2f' := Bool.eq_false_iff.mpr h2f
      let τ : Fin G.auxVars → Bool := fun j => σ ⟨3 + j.val, by omega⟩
      have hno := G.no_10 τ
      have heq : G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then true else if v = 1 then false
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true := by
        refine (CSP.eval_congr fun v hv => ?_).trans h1
        have hvlt := G.vars_lt v hv
        rcases v with _ | _ | v'
        · simp only [↓reduceIte, Function.comp_apply, ρ₁,
            show 0 < 3 + 2 * G.auxVars by omega, ↓reduceDIte]
          exact h0.symm
        · simp [ρ₁, h2f', show 2 < 3 + 2 * G.auxVars by omega]
        · have hv' : v' < G.auxVars := by omega
          simp [ρ₁, τ, hv', show 3 + v' < 3 + 2 * G.auxVars by omega]
      rw [hno] at heq; exact Bool.false_ne_true heq
    · intro h2t
      by_contra h1f
      have h1f' := Bool.eq_false_iff.mpr h1f
      let τ : Fin G.auxVars → Bool := fun j => σ ⟨3 + G.auxVars + j.val, by omega⟩
      have hno := G.no_10 τ
      have heq : G.formula.eval (withPinsSem sem)
          (fun v => if v = 0 then true else if v = 1 then false
            else if h : v - 2 < G.auxVars then τ ⟨v - 2, h⟩ else false) = true := by
        refine (CSP.eval_congr fun v hv => ?_).trans h2
        have hvlt := G.vars_lt v hv
        rcases v with _ | _ | v'
        · simp [ρ₂, h2t, show 2 < 3 + 2 * G.auxVars by omega]
        · simp [ρ₂, h1f', show 1 < 3 + 2 * G.auxVars by omega]
        · have hv' : v' < G.auxVars := by omega
          simp [ρ₂, τ, hv', show 3 + G.auxVars + v' < 3 + 2 * G.auxVars by omega]
      rw [hno] at heq; exact Bool.false_ne_true heq
  · rw [hcard_c false, G.card_00]
  · rw [hcard_c true, G.card_11]

/-- Every language that `d`-simulates equality satisfies `2 ≤ d` and admits a
`TernaryCycleGadget d`. -/
theorem exists_ternaryCycleGadget_of_dSimulatesEq {Rel : Type} {d : ℕ} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} (hsim : DSimulatesEq d arity sem) :
    2 ≤ d ∧ Nonempty (TernaryCycleGadget d arity sem) := by
  have hd2 : 2 ≤ d := two_le_of_dSimulatesEq hsim
  refine ⟨hd2, ?_⟩
  rcases Nat.eq_or_lt_of_le hd2 with rfl | hd3
  · exact ⟨ternaryGadgetOfDegTwo (hsim 3 (by omega))⟩
  · have hnOR := not_forall_isORConj_of_dSimulatesEq hsim
    have hnNAND := not_forall_isNANDConj_of_dSimulatesEq hsim
    obtain ⟨G⟩ := exists_binaryEqGadget_of_not_or_not_nand hnOR hnNAND
    exact ⟨ternaryGadgetOfBinary (by omega) G⟩


end Papers.arxiv_1001_4987
