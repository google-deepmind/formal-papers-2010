module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hou Ping, Broes De Cat, Marc Denecker,
   "FO(FD): Extending classical logic with rule-based fixpoint definitions", arXiv:1007.3819,
   https://arxiv.org/abs/1007.3819, DOI: https://doi.org/10.1017/S1471068410000293. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_3819.PropositionalFD
public import Papers.arxiv_1007_3819.TheoryTranslation
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked Examples from Sections 2 and 3

This module formalizes the worked examples from Sections 2 and 3 of `arXiv:1007.3819`:

- **Examples 2.2 & 2.4 (`main.tex:165-170, 204-206`)**: nested GFD/LFD defining the set of states
  with an infinite `T`-path visiting `R` infinitely often (`example22FD`, `example22FD_wellFormed`,
  `example22FD_models_iff`, `example22_witness_fin3`).
- **Example 2.7 (`main.tex:228-237`)**: nested propositional LFD/GFD with exactly two models
  (`example27FD`, `example27FD_wellFormed`, `example27FD_models_iff`).
- **Examples 3.2 & 3.4 (`main.tex:259-265, 275-283`)**: non-monotone GID of `Even`/`Odd` over `ℕ`
  and its alternating FO(FD) translation via Definition 3.3 (`example32GID`,
  `example32GID_hasUniqueHeads`, `example32GID_wfModel_nat`, `example32GID_models_nat`,
  `example34_toFD_models_nat`).

The companion module `FairnessExamples` formalizes Examples 4.3, 4.6, and the Section 5 fairness
model-checking formula.

## Main definitions

- `Ex22Rel`, `Ex22Lang`, `example22FD`: vocabulary and nested GFD/LFD of Examples 2.2 & 2.4.
- `Ex27Atom`, `example27FD`: propositional definition of Example 2.7.
- `EvenOddFn`, `EvenOddRel`, `EvenOddLang`, `example32GID`, `natEvenOddStruct`: GID and standard
  `ℕ`-structure of Examples 3.2 & 3.4.

## Main results

- `example22FD_wellFormed`, `example22FD_models_iff`, `example22_witness_fin3`.
- `example27FD_wellFormed`, `example27FD_models_iff`.
- `example32GID_hasUniqueHeads`, `example32GID_wfModel_nat`, `example32GID_models_nat`,
  `example34_toFD_models_nat`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Examples 2.2 and 2.4: Infinite Transition Paths Visiting `R` Infinitely Often -/

/-- Arity-indexed predicate symbols `{P/1, Q/1, R/1, T/2}` of Example 2.2 (`main.tex:165-170`). -/
inductive Ex22Rel : ℕ → Type where
  | P : Ex22Rel 1
  | Q : Ex22Rel 1
  | R : Ex22Rel 1
  | T : Ex22Rel 2
  deriving DecidableEq

/-- First-order vocabulary `{P/1, Q/1, R/1, T/2}` of Example 2.2 (`main.tex:165-170`). -/
abbrev Ex22Lang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations := Ex22Rel

/-- Predicate symbol `P` in `Ex22Lang`. -/
abbrev ex22P : RelSym Ex22Lang := ⟨1, Ex22Rel.P⟩
/-- Predicate symbol `Q` in `Ex22Lang`. -/
abbrev ex22Q : RelSym Ex22Lang := ⟨1, Ex22Rel.Q⟩
/-- Predicate symbol `R` in `Ex22Lang`. -/
abbrev ex22R : RelSym Ex22Lang := ⟨1, Ex22Rel.R⟩
/-- Predicate symbol `T` in `Ex22Lang`. -/
abbrev ex22T : RelSym Ex22Lang := ⟨2, Ex22Rel.T⟩

/-- Inner LFD of Example 2.2 (`main.tex:168-169`, combining the two `Q`-rules via Section 2.1):
`⌊ ∀ x (Q(x) ← (R(x) ∧ ∃ y (T(x, y) ∧ P(y))) ∨ ∃ y (T(x, y) ∧ Q(y))) ⌋`. -/
abbrev example22InnerLFD : FixpointDef Ex22Lang :=
  let x0 : Ex22Lang.Term (Fin 1 ⊕ Fin 0) := .var (Sum.inl 0)
  let x1 : Ex22Lang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inl 0)
  let y1 : Ex22Lang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inr 0)
  let rRule : Rule Ex22Lang :=
    { arity := 1
      head := Ex22Rel.Q
      body :=
        (BoundedFormula.rel Ex22Rel.R ![x0] ⊓
          (BoundedFormula.rel Ex22Rel.T ![x1, y1] ⊓ BoundedFormula.rel Ex22Rel.P ![y1]).ex) ⊔
        (BoundedFormula.rel Ex22Rel.T ![x1, y1] ⊓ BoundedFormula.rel Ex22Rel.Q ![y1]).ex }
  .mk .lfp [rRule] []

/-- Example 2.2 (`main.tex:165-170`): nested GFD/LFD defining the set `P` of states with an
infinite `T`-path visiting `R` infinitely often. -/
abbrev example22FD : FixpointDef Ex22Lang :=
  let x0 : Ex22Lang.Term (Fin 1 ⊕ Fin 0) := .var (Sum.inl 0)
  let pRule : Rule Ex22Lang :=
    { arity := 1
      head := Ex22Rel.P
      body := BoundedFormula.rel Ex22Rel.Q ![x0] }
  .mk .gfp [pRule] [example22InnerLFD]

private theorem ex22Inner_definedPreds (p : RelSym Ex22Lang) :
    p ∈ example22InnerLFD.definedPreds ↔ p = ex22Q := by
  rw [FixpointDef.mem_definedPreds_mk]
  simp [Rule.headSym_mk, eq_comm]

private theorem ex22FD_definedPreds (p : RelSym Ex22Lang) :
    p ∈ example22FD.definedPreds ↔ p = ex22P ∨ p = ex22Q := by
  rw [FixpointDef.mem_definedPreds_mk]
  simp [Rule.headSym_mk, ex22Inner_definedPreds, eq_comm]

private theorem ex22Inner_localPreds (p : RelSym Ex22Lang) :
    p ∈ example22InnerLFD.localPreds ↔ p = ex22Q := by
  rw [FixpointDef.mem_localPreds_iff]
  simp [FixpointDef.rules_mk, Rule.headSym_mk, eq_comm]

private theorem ex22FD_localPreds (p : RelSym Ex22Lang) :
    p ∈ example22FD.localPreds ↔ p = ex22P := by
  rw [FixpointDef.mem_localPreds_iff]
  simp [FixpointDef.rules_mk, Rule.headSym_mk, eq_comm]

private theorem ex22Inner_wellFormed : example22InnerLFD.WellFormed := by
  rw [FixpointDef.wellFormed_mk]
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  intro p _ hocc
  rw [FixpointDef.occursWithPol_mk] at hocc
  rcases hocc with ⟨r, hr, hpol⟩ | ⟨_, hnil, _⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp at hpol
  · cases hnil

/-- Example 2.2's nested fixpoint definition `example22FD` is well-formed (Definition 2.1). -/
theorem example22FD_wellFormed : example22FD.WellFormed := by
  rw [FixpointDef.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact ex22Inner_wellFormed
  · intro p _ hocc
    rw [FixpointDef.occursWithPol_mk] at hocc
    rcases hocc with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [List.mem_singleton] at hr; subst hr; simp at hpol
    · simp only [List.mem_singleton] at hd; subst hd
      rw [FixpointDef.occursWithPol_mk] at hpol
      rcases hpol with ⟨r, hr, hp⟩ | ⟨_, hnil, _⟩
      · simp only [List.mem_singleton] at hr; subst hr; simp at hp
      · cases hnil
  · intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 : p = ex22P := (ex22FD_localPreds p).mp hp1
    have h2 : p = ex22Q := (ex22Inner_definedPreds p).mp hp2
    rw [h1] at h2; cases h2
  · intro d hd p hp
    simp only [List.mem_singleton] at hd; subst hd
    rw [FixpointDef.mem_openPreds_iff] at hp
    by_cases hP : p = ex22P
    · right; subst hP; exact (ex22FD_localPreds ex22P).mpr rfl
    · left
      rw [FixpointDef.mem_openPreds_iff]
      refine ⟨(FixpointDef.occursPred_mk ..).mpr
        (Or.inr ⟨example22InnerLFD, List.mem_singleton_self _, hp.1⟩), ?_⟩
      intro hdef
      rcases (ex22FD_definedPreds p).mp hdef with rfl | rfl
      · exact hP rfl
      · exact hp.2 ((ex22Inner_definedPreds ex22Q).mpr rfl)

/-- Helper: characterizing the inner LFD of Example 2.2 for a given predicate `Pset` for `P`. -/
private theorem ex22_inner_val_iff {M : Type*} (I : Ex22Lang.Structure M)
    (Pset : M → Prop) (x : M) :
    let Jloc : RelAssignment Ex22Lang M example22FD.localPreds :=
      fun p xs ↦ ∃ h : p.1.1 = 1, Pset (xs (Fin.cast h.symm 0))
    let J' : Ex22Lang.Structure M := overrideStructure I Jloc
    let qMem : ex22Q ∈ example22InnerLFD.definedPreds := (ex22Inner_definedPreds ex22Q).mpr rfl
    FixpointDef.fdVal example22InnerLFD J' ⟨ex22Q, qMem⟩ ![x] ↔
      ∃ (k : ℕ) (f : Fin (k + 2) → M),
        f 0 = x ∧
        (∀ (i : Fin (k + 1)), I.RelMap Ex22Rel.T ![f i.castSucc, f i.succ]) ∧
        I.RelMap Ex22Rel.R ![f ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩] ∧
        Pset (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := by
  intro Jloc J' qMem
  have hPmem : ex22P ∈ example22FD.localPreds := (ex22FD_localPreds ex22P).mpr rfl
  have hRnot : ex22R ∉ example22FD.localPreds := by
    rw [ex22FD_localPreds]; intro h; cases h
  have hTnot : ex22T ∉ example22FD.localPreds := by
    rw [ex22FD_localPreds]; intro h; cases h
  have hqLoc : ex22Q ∈ example22InnerLFD.localPreds := (ex22Inner_localPreds ex22Q).mpr rfl
  have hOpChar : ∀ (Y : RelAssignment Ex22Lang M example22InnerLFD.definedPreds) (u : M),
      FixpointDef.fdOpFun example22InnerLFD J' Y ⟨ex22Q, qMem⟩ ![u] ↔
        (I.RelMap Ex22Rel.R ![u] ∧ ∃ y, I.RelMap Ex22Rel.T ![u, y] ∧ Pset y) ∨
        (∃ y, I.RelMap Ex22Rel.T ![u, y] ∧ Y ⟨ex22Q, qMem⟩ ![y]) := by
    intro Y u
    rw [FixpointDef.fdOpFun_local J' Y ⟨ex22Q, qMem⟩ hqLoc ![u], FixpointDef.evalRuleList_iff]
    simp only [List.mem_singleton, exists_eq_left, exists_true_left, Formula.Realize,
      Fin.cast_refl, id_eq, true_and,
      BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_ex]
    simp only [BoundedFormula.Realize, withRelValuation_relMap]
    have hSubNil : ∀ p xs,
        FixpointDef.applySubdefsVal ([] : List (FixpointDef Ex22Lang)) (toRelValuation J')
          (overrideStructure J' (restrictAssign
            (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)) p xs =
        toRelValuation J' p xs :=
      fun p xs ↦ FixpointDef.applySubdefsVal_of_not_mem [] _ _ (by simp) xs
    have hNotIn : ∀ (q : RelSym Ex22Lang), q ≠ ex22Q → q ∉ example22InnerLFD.localPreds := by
      intro q hne hloc; exact hne ((ex22Inner_localPreds q).mp hloc)
    have hVec0 : ∀ (S : Ex22Lang.Structure M), (fun i : Fin 1 ↦
        @Term.realize Ex22Lang M S _ (Sum.elim (fun i ↦ ![u] i) (default : Fin 0 → M))
          ((![Term.var (Sum.inl 0)] : Fin 1 → _) i)) = ![u] := fun _ ↦ by
      funext i; fin_cases i; rfl
    have hVec1 : ∀ (S : Ex22Lang.Structure M) (y : M), (fun i : Fin 1 ↦
        @Term.realize Ex22Lang M S _ (Sum.elim (fun i ↦ ![u] i) (Fin.snoc (default : Fin 0 → M) y))
          ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![y] := fun _ _ ↦ by
      funext i; fin_cases i; rfl
    have hVec2 : ∀ (S : Ex22Lang.Structure M) (y : M), (fun i : Fin 2 ↦
        @Term.realize Ex22Lang M S _ (Sum.elim (fun i ↦ ![u] i) (Fin.snoc (default : Fin 0 → M) y))
          ((![Term.var (Sum.inl 0), Term.var (Sum.inr 0)] : Fin 2 → _) i)) = ![u, y] := fun _ _ ↦ by
      funext i; fin_cases i <;> rfl
    have hRne : ex22R ≠ ex22Q := fun h ↦ by cases h
    have hTne : ex22T ≠ ex22Q := fun h ↦ by cases h
    have hPne : ex22P ≠ ex22Q := fun h ↦ by cases h
    have hEvR : overrideRelValuation (FixpointDef.applySubdefsVal [] (toRelValuation J')
        (overrideStructure J' (restrictAssign
          (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)
        ex22R ![u] = I.RelMap Ex22Rel.R ![u] := by
      rw [overrideRelValuation_of_not_mem _ _ (hNotIn ex22R hRne), hSubNil]
      change J'.RelMap Ex22Rel.R ![u] = _
      exact overrideStructure_relMap_of_not_mem I Jloc hRnot ![u]
    have hEvT : ∀ y, overrideRelValuation (FixpointDef.applySubdefsVal [] (toRelValuation J')
        (overrideStructure J' (restrictAssign
          (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)
        ex22T ![u, y] = I.RelMap Ex22Rel.T ![u, y] := fun y ↦ by
      rw [overrideRelValuation_of_not_mem _ _ (hNotIn ex22T hTne), hSubNil]
      change J'.RelMap Ex22Rel.T ![u, y] = _
      exact overrideStructure_relMap_of_not_mem I Jloc hTnot ![u, y]
    have hEvP : ∀ y, overrideRelValuation (FixpointDef.applySubdefsVal [] (toRelValuation J')
        (overrideStructure J' (restrictAssign
          (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)
        ex22P ![y] = Pset y := fun y ↦ by
      rw [overrideRelValuation_of_not_mem _ _ (hNotIn ex22P hPne), hSubNil]
      change J'.RelMap Ex22Rel.P ![y] = _
      rw [overrideStructure_relMap_of_mem I Jloc hPmem ![y] ]
      exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
    have hEvQ : ∀ y, overrideRelValuation (FixpointDef.applySubdefsVal [] (toRelValuation J')
        (overrideStructure J' (restrictAssign
          (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds example22InnerLFD) Y)
        ex22Q ![y] = Y ⟨ex22Q, qMem⟩ ![y] := fun y ↦ by
      rw [overrideRelValuation_of_mem _ _ hqLoc]
      rfl
    simp only [hVec0, hVec1, hVec2]
    refine or_congr (and_congr (iff_of_eq hEvR) (exists_congr fun y ↦
      and_congr (iff_of_eq (hEvT y)) (iff_of_eq (hEvP y))))
      (exists_congr fun y ↦ and_congr (iff_of_eq (hEvT y)) (iff_of_eq (hEvQ y)))
  let Reach : RelAssignment Ex22Lang M example22InnerLFD.definedPreds :=
    fun p xs ↦
      ∃ (h : p.1 = ex22Q),
        let u : M := xs (Fin.cast (congrArg Sigma.fst h).symm 0)
        ∃ (k : ℕ) (f : Fin (k + 2) → M),
          f 0 = u ∧
          (∀ (i : Fin (k + 1)), I.RelMap Ex22Rel.T ![f i.castSucc, f i.succ]) ∧
          I.RelMap Ex22Rel.R ![f ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩] ∧
          Pset (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
  have hValLfp : FixpointDef.fdVal example22InnerLFD J' =
      (FixpointDef.fdOp example22InnerLFD ex22Inner_wellFormed J').lfp :=
    FixpointDef.fdVal_eq_lfp example22InnerLFD ex22Inner_wellFormed J' rfl
  constructor
  · intro hx
    have hPre : FixpointDef.fdOp example22InnerLFD ex22Inner_wellFormed J' Reach ≤ Reach := by
      intro p xs hstep
      have hpQ : p.1 = ex22Q := (ex22Inner_definedPreds p.1).mp p.2
      rcases p with ⟨⟨n, rel⟩, hp⟩
      dsimp only at hpQ
      have hn : n = 1 := congrArg Sigma.fst hpQ; subst hn
      have hRel : rel = Ex22Rel.Q := eq_of_heq (Sigma.mk.inj hpQ).2; subst hRel
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs, FixpointDef.fdOp_apply] at hstep
      rw [hxs]
      have hstep' := (hOpChar Reach (xs 0)).mp hstep
      refine ⟨rfl, ?_⟩
      rcases hstep' with ⟨hRx, y, hT, hPy⟩ | ⟨y, hT, _, k, f, hf0, hft, hfR, hfP⟩
      · refine ⟨0, ![xs 0, y], rfl, ?_, hRx, hPy⟩
        intro i; fin_cases i; exact hT
      · refine ⟨k + 1, Fin.cons (xs 0) f, rfl, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [hf0] using hT
          · intro j; simpa using hft j
        · exact hfR
        · exact hfP
    have hLe := OrderHom.lfp_le (FixpointDef.fdOp example22InnerLFD ex22Inner_wellFormed J') hPre
    rw [hValLfp] at hx
    rcases hLe ⟨ex22Q, qMem⟩ ![x] hx with ⟨_, k, f, hf0, hft, hfR, hfP⟩
    exact ⟨k, f, hf0, hft, hfR, hfP⟩
  · rintro ⟨k, f, hf0, hft, hfR, hfP⟩
    have hFix : FixpointDef.fdOpFun example22InnerLFD J' (FixpointDef.fdVal example22InnerLFD J') =
        FixpointDef.fdVal example22InnerLFD J' :=
      FixpointDef.fdOpFun_fdVal example22InnerLFD ex22Inner_wellFormed J'
    have hStep : ∀ (j : ℕ) (hj : j ≤ k),
        FixpointDef.fdVal example22InnerLFD J' ⟨ex22Q, qMem⟩
          ![f ⟨k - j, by omega⟩] := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [← hFix]
        refine (hOpChar _ _).mpr (Or.inl ⟨?_, f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩, ?_, hfP⟩)
        · simpa using hfR
        · have h1 := hft ⟨k, Nat.lt_succ_self k⟩
          simpa using h1
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        rw [← hFix]
        refine (hOpChar _ _).mpr (Or.inr ⟨f ⟨k - j, by omega⟩, ?_, hprev⟩)
        have h1 := hft ⟨k - (j + 1), by omega⟩
        have hEq : (⟨k - (j + 1), by omega⟩ : Fin (k + 1)).succ = ⟨k - j, by omega⟩ := by
          ext; dsimp; omega
        rw [hEq] at h1
        exact h1
    have h0 := hStep k (le_refl k)
    have hidx : (⟨k - k, by omega⟩ : Fin (k + 2)) = 0 := by ext; simp
    rw [hidx, hf0] at h0
    exact h0

/-- **Example 2.4 (`main.tex:204-206`)**: on any domain `M` and transition structure `I`,
`I` models `example22FD` iff `P` (and `Q`) consists exactly of those vertices `x` admitting an
infinite `T`-path starting at `x` that visits `R` infinitely often. -/
theorem example22FD_models_iff {M : Type*} (I : Ex22Lang.Structure M) :
    example22FD.Models I ↔
      (∀ x : M, I.RelMap Ex22Rel.P ![x] ↔
        ∃ f : ℕ → M, f 0 = x ∧ (∀ n, I.RelMap Ex22Rel.T ![f n, f (n + 1)]) ∧
          ∀ N, ∃ n ≥ N, I.RelMap Ex22Rel.R ![f n]) ∧
      (∀ x : M, I.RelMap Ex22Rel.Q ![x] ↔ I.RelMap Ex22Rel.P ![x]) := by
  let InfR : M → Prop := fun x ↦
    ∃ f : ℕ → M, f 0 = x ∧ (∀ n, I.RelMap Ex22Rel.T ![f n, f (n + 1)]) ∧
      ∀ N, ∃ n ≥ N, I.RelMap Ex22Rel.R ![f n]
  have hpMem : ex22P ∈ example22FD.definedPreds := (ex22FD_definedPreds ex22P).mpr (Or.inl rfl)
  have hqMem : ex22Q ∈ example22FD.definedPreds := (ex22FD_definedPreds ex22Q).mpr (Or.inr rfl)
  have hpLoc : ex22P ∈ example22FD.localPreds := (ex22FD_localPreds ex22P).mpr rfl
  have hqInner : ex22Q ∈ example22InnerLFD.definedPreds := (ex22Inner_definedPreds ex22Q).mpr rfl
  have hOpChar : ∀ (J : RelAssignment Ex22Lang M example22FD.definedPreds) (x : M),
      (FixpointDef.fdOpFun example22FD I J ⟨ex22Q, hqMem⟩ ![x] ↔
        ∃ (k : ℕ) (f : Fin (k + 2) → M),
          f 0 = x ∧
          (∀ (i : Fin (k + 1)), I.RelMap Ex22Rel.T ![f i.castSucc, f i.succ]) ∧
          I.RelMap Ex22Rel.R ![f ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩] ∧
          J ⟨ex22P, hpMem⟩ ![f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩]) ∧
      (FixpointDef.fdOpFun example22FD I J ⟨ex22P, hpMem⟩ ![x] ↔
        FixpointDef.fdOpFun example22FD I J ⟨ex22Q, hqMem⟩ ![x]) := by
    intro J x
    have hqStep : FixpointDef.fdOpFun example22FD I J ⟨ex22Q, hqMem⟩ ![x] ↔
        ∃ (k : ℕ) (f : Fin (k + 2) → M),
          f 0 = x ∧
          (∀ (i : Fin (k + 1)), I.RelMap Ex22Rel.T ![f i.castSucc, f i.succ]) ∧
          I.RelMap Ex22Rel.R ![f ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩] ∧
          J ⟨ex22P, hpMem⟩ ![f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩] := by
      have hSub : example22FD.fdOpFun I J ⟨ex22Q, hqMem⟩ ![x] =
          example22InnerLFD.fdVal
            (overrideStructure I (restrictAssign
              (FixpointDef.localPreds_subset_definedPreds example22FD) J))
            ⟨ex22Q, hqInner⟩ ![x] :=
        FixpointDef.fdOpFun_subdef example22FD_wellFormed I J
          (d := example22InnerLFD) (List.mem_singleton_self _) ⟨ex22Q, hqInner⟩ ![x]
      have hLocEq : restrictAssign (FixpointDef.localPreds_subset_definedPreds example22FD) J =
          (fun p xs ↦ ∃ h : p.1.1 = 1, J ⟨ex22P, hpMem⟩ ![xs (Fin.cast h.symm 0)]) := by
        funext ⟨p, hp⟩ xs
        have hpEq : p = ex22P := (ex22FD_localPreds p).mp hp
        rcases p with ⟨n, rel⟩
        have hn : n = 1 := congrArg Sigma.fst hpEq; subst hn
        have hRel : rel = Ex22Rel.P := eq_of_heq (Sigma.mk.inj hpEq).2; subst hRel
        have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
        rw [hxs]
        exact propext ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hSub, hLocEq]
      exact ex22_inner_val_iff I (fun y ↦ J ⟨ex22P, hpMem⟩ ![y]) x
    refine ⟨hqStep, ?_⟩
    rw [FixpointDef.fdOpFun_local I J ⟨ex22P, hpMem⟩ hpLoc ![x],
      FixpointDef.fdOpFun_subdef example22FD_wellFormed I J
        (d := example22InnerLFD) (List.mem_singleton_self _) ⟨ex22Q, hqInner⟩ ![x],
      FixpointDef.evalRuleList_iff]
    simp only [List.mem_singleton, exists_eq_left, exists_true_left, Formula.Realize,
      Fin.cast_refl, id_eq, true_and, BoundedFormula.Realize, withRelValuation_relMap]
    have hqNotLoc : ex22Q ∉ example22FD.localPreds := by
      rw [ex22FD_localPreds]; intro h; cases h
    have hpw := (FixpointDef.wellFormed_mk ..).mp example22FD_wellFormed |>.2.2.2.1
    have h1 : ∀ (S : Ex22Lang.Structure M), (fun i : Fin 1 ↦
        @Term.realize Ex22Lang M S _ (Sum.elim (fun i ↦ ![x] i) (default : Fin 0 → M))
          ((![Term.var (Sum.inl 0)] : Fin 1 → _) i)) = ![x] := fun _ ↦ by
      funext i; fin_cases i; rfl
    rw [h1, overrideRelValuation_of_not_mem _ _ hqNotLoc,
      FixpointDef.applySubdefsVal_of_mem hpw _ _ (List.mem_singleton_self _) hqInner]
  have hValChar : ∀ x : M,
      (FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] ↔ InfR x) ∧
      (FixpointDef.fdVal example22FD I ⟨ex22Q, hqMem⟩ ![x] ↔ InfR x) := by
    have hFix := FixpointDef.fdOpFun_fdVal example22FD example22FD_wellFormed I
    have hValGfp : FixpointDef.fdVal example22FD I =
        (FixpointDef.fdOp example22FD example22FD_wellFormed I).gfp :=
      FixpointDef.fdVal_eq_gfp example22FD example22FD_wellFormed I rfl
    have hPeqQ : ∀ x : M, FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] ↔
        FixpointDef.fdVal example22FD I ⟨ex22Q, hqMem⟩ ![x] := by
      intro x
      have h1 := (hOpChar (FixpointDef.fdVal example22FD I) x).2
      rw [hFix] at h1; exact h1
    have hSub : ∀ x : M, InfR x → FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] := by
      let S : RelAssignment Ex22Lang M example22FD.definedPreds :=
        fun p xs ↦ ∃ (h : p.1.1 = 1), InfR (xs (Fin.cast h.symm 0))
      have hPost : S ≤ FixpointDef.fdOp example22FD example22FD_wellFormed I S := by
        intro p xs hxs
        rcases p with ⟨⟨n, rel⟩, hp⟩
        rcases hxs with ⟨hn, hInf⟩; dsimp only at hn; subst hn
        have hxsEq : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
        rw [hxsEq]
        rcases hInf with ⟨f, hf0, hfT, hfR⟩
        rcases hfR 0 with ⟨k, _, hRk⟩
        have hQ : FixpointDef.fdOpFun example22FD I S ⟨ex22Q, hqMem⟩ ![xs 0] := by
          refine (hOpChar S (xs 0)).1.mpr ⟨k, fun i ↦ f i.val, hf0, ?_, hRk, ?_⟩
          · intro i; exact hfT i.val
          · refine ⟨rfl, fun n ↦ f (k + 1 + n), rfl, fun n ↦ ?_, fun N ↦ ?_⟩
            · simpa [Nat.add_assoc] using hfT (k + 1 + n)
            · rcases hfR (k + 1 + N) with ⟨m, hm, hRm⟩
              refine ⟨m - (k + 1), by omega, ?_⟩
              dsimp only
              rwa [show k + 1 + (m - (k + 1)) = m by omega]
        rcases (ex22FD_definedPreds ⟨1, rel⟩).mp hp with hEq | hEq
        · have hRel : rel = Ex22Rel.P := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
          rw [FixpointDef.fdOp_apply]
          exact (hOpChar S (xs 0)).2.mpr hQ
        · have hRel : rel = Ex22Rel.Q := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
          rw [FixpointDef.fdOp_apply]
          exact hQ
      intro x hx
      rw [hValGfp]
      exact OrderHom.le_gfp (FixpointDef.fdOp example22FD example22FD_wellFormed I) hPost
        ⟨ex22P, hpMem⟩ ![x] ⟨rfl, hx⟩
    have hSup : ∀ x : M, FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] → InfR x := by
      intro x hx
      have hSeg : ∀ y : M, FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![y] →
          ∃ (k : ℕ) (g : Fin (k + 2) → M),
            g 0 = y ∧
            (∀ i : Fin (k + 1), I.RelMap Ex22Rel.T ![g i.castSucc, g i.succ]) ∧
            I.RelMap Ex22Rel.R ![g ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩] ∧
            FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩
              ![g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩] := by
        intro y hy
        have hq : FixpointDef.fdVal example22FD I ⟨ex22Q, hqMem⟩ ![y] := (hPeqQ y).mp hy
        rw [← hFix] at hq
        exact (hOpChar (FixpointDef.fdVal example22FD I) y).1.mp hq
      let State := {y : M // FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![y]}
      let segLen : State → ℕ := fun s ↦ Classical.choose (hSeg s.1 s.2)
      let segFun : (s : State) → Fin (segLen s + 2) → M :=
        fun s ↦ Classical.choose (Classical.choose_spec (hSeg s.1 s.2))
      have hSegSpec : ∀ s : State,
          segFun s 0 = s.1 ∧
          (∀ i : Fin (segLen s + 1),
            I.RelMap Ex22Rel.T ![segFun s i.castSucc, segFun s i.succ]) ∧
          I.RelMap Ex22Rel.R ![segFun s ⟨segLen s, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩] ∧
          FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩
            ![segFun s ⟨segLen s + 1, Nat.lt_succ_self _⟩] :=
        fun s ↦ Classical.choose_spec (Classical.choose_spec (hSeg s.1 s.2))
      let step : (Σ s : State, Fin (segLen s + 1)) → (Σ s : State, Fin (segLen s + 1)) :=
        fun ⟨s, i⟩ ↦
          if hi : i.val + 1 < segLen s + 1 then
            ⟨s, ⟨i.val + 1, hi⟩⟩
          else
            ⟨⟨segFun s ⟨segLen s + 1, Nat.lt_succ_self _⟩, (hSegSpec s).2.2.2⟩,
              ⟨0, Nat.succ_pos _⟩⟩
      let seq : ℕ → (Σ s : State, Fin (segLen s + 1)) :=
        fun n ↦ step^[n] ⟨⟨x, hx⟩, ⟨0, Nat.succ_pos _⟩⟩
      let f : ℕ → M := fun n ↦ segFun (seq n).1 (seq n).2.castSucc
      have hf0 : f 0 = x := by
        change segFun ⟨x, hx⟩ 0 = x
        exact (hSegSpec ⟨x, hx⟩).1
      have hfT : ∀ n, I.RelMap Ex22Rel.T ![f n, f (n + 1)] := by
        intro n
        dsimp only [f]
        have hseqSucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
        rw [hseqSucc]
        rcases hq : seq n with ⟨s, i⟩
        by_cases hi : i.val + 1 < segLen s + 1
        · have hStepEq : step ⟨s, i⟩ = ⟨s, ⟨i.val + 1, hi⟩⟩ := by
            dsimp only [step]
            split
            · rfl
            · contradiction
          rw [hStepEq]
          exact (hSegSpec s).2.1 i
        · have hStepEq : step ⟨s, i⟩ =
              ⟨⟨segFun s ⟨segLen s + 1, Nat.lt_succ_self _⟩, (hSegSpec s).2.2.2⟩,
                ⟨0, Nat.succ_pos _⟩⟩ := by
            dsimp only [step]
            split
            · contradiction
            · rfl
          rw [hStepEq]
          have hiEq : i = ⟨segLen s, Nat.lt_succ_self _⟩ := by
            have := i.isLt; ext; dsimp; omega
          have hEdge := (hSegSpec s).2.1 i
          have hNext0 : segFun ⟨segFun s ⟨segLen s + 1, Nat.lt_succ_self _⟩,
              (hSegSpec s).2.2.2⟩ 0 = segFun s i.succ := by
            rw [(hSegSpec _).1]
            exact congrArg (segFun s) (by ext; simp [hiEq])
          simpa [hNext0] using hEdge
      have hfR : ∀ N, ∃ n ≥ N, I.RelMap Ex22Rel.R ![f n] := by
        intro N
        rcases hq : seq N with ⟨s, i⟩
        have hiLt := i.isLt
        have hAdv : ∀ (j : ℕ) (hj : j ≤ segLen s - i.val),
            seq (N + j) = ⟨s, ⟨i.val + j, by omega⟩⟩ := by
          intro j
          induction j with
          | zero => intro _; simpa using hq
          | succ j ih =>
            intro hj
            rw [show N + (j + 1) = (N + j) + 1 by omega]
            have hStepSeq : seq ((N + j) + 1) = step (seq (N + j)) :=
              Function.iterate_succ_apply' step (N + j) _
            rw [hStepSeq, ih (by omega)]
            have hlt : i.val + j + 1 < segLen s + 1 := by omega
            have hStepEq : step ⟨s, ⟨i.val + j, by omega⟩⟩ = ⟨s, ⟨i.val + j + 1, hlt⟩⟩ := by
              dsimp only [step]
              split
              · rfl
              · contradiction
            rw [hStepEq]
            congr 1
        refine ⟨N + (segLen s - i.val), Nat.le_add_right N _, ?_⟩
        dsimp only [f]
        rw [hAdv (segLen s - i.val) (le_refl _)]
        have hIdx : (⟨i.val + (segLen s - i.val), by omega⟩ : Fin (segLen s + 1)).castSucc =
            ⟨segLen s, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ := by
          ext; dsimp; omega
        rw [hIdx]
        exact (hSegSpec s).2.2.1
      exact ⟨f, hf0, hfT, hfR⟩
    intro x
    have hP : FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] ↔ InfR x :=
      ⟨hSup x, hSub x⟩
    exact ⟨hP, (hPeqQ x).symm.trans hP⟩
  rw [FixpointDef.models_iff]
  constructor
  · intro hEq
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 := congrFun (congrFun hEq ⟨ex22P, hpMem⟩) ![x]
      change I.RelMap Ex22Rel.P ![x] = FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] at h1
      rw [h1]; exact (hValChar x).1
    · have h1 := congrFun (congrFun hEq ⟨ex22P, hpMem⟩) ![x]
      have h2 := congrFun (congrFun hEq ⟨ex22Q, hqMem⟩) ![x]
      change I.RelMap Ex22Rel.P ![x] = FixpointDef.fdVal example22FD I ⟨ex22P, hpMem⟩ ![x] at h1
      change I.RelMap Ex22Rel.Q ![x] = FixpointDef.fdVal example22FD I ⟨ex22Q, hqMem⟩ ![x] at h2
      rw [h1, h2]; exact (hValChar x).2.trans (hValChar x).1.symm
  · rintro ⟨hP, hQ⟩
    funext ⟨⟨n, rel⟩, hp⟩ xs
    rcases (ex22FD_definedPreds ⟨n, rel⟩).mp hp with hEq | hEq
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hRel : rel = Ex22Rel.P := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]
      exact propext ((hP (xs 0)).trans (hValChar (xs 0)).1.symm)
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hRel : rel = Ex22Rel.Q := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]
      exact propext (((hQ (xs 0)).trans (hP (xs 0))).trans (hValChar (xs 0)).2.symm)

/-- Non-degenerate 3-vertex transition-graph witness for Examples 2.2 & 2.4 (`0 ↔ 1`, `0 → 2`,
`R = {0}`): `P` and `Q` hold strictly on `{0, 1}` and fail on the dead-end vertex `2`. -/
theorem example22_witness_fin3 :
    ∃ I : Ex22Lang.Structure (Fin 3),
      example22FD.Models I ∧
      I.RelMap Ex22Rel.P ![0] ∧ I.RelMap Ex22Rel.P ![1] ∧ ¬ I.RelMap Ex22Rel.P ![2] := by
  let I : Ex22Lang.Structure (Fin 3) :=
    { funMap := fun f _ ↦ PEmpty.elim f
      RelMap := fun {n} rel xs ↦
        match rel with
        | Ex22Rel.P => xs 0 = 0 ∨ xs 0 = 1
        | Ex22Rel.Q => xs 0 = 0 ∨ xs 0 = 1
        | Ex22Rel.R => xs 0 = 0
        | Ex22Rel.T => (xs 0 = 0 ∧ (xs 1 = 1 ∨ xs 1 = 2)) ∨ (xs 0 = 1 ∧ xs 1 = 0) }
  refine ⟨I, (example22FD_models_iff I).mpr ⟨?_, fun _ ↦ Iff.rfl⟩, Or.inl rfl, Or.inr rfl,
    by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide⟩
  intro x
  fin_cases x
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl rfl⟩
    refine ⟨fun n ↦ if n % 2 = 0 then 0 else 1, by simp, fun n ↦ ?_, fun N ↦ ?_⟩
    · change ((if n % 2 = 0 then (0 : Fin 3) else 1) = 0 ∧ _) ∨ _
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [h, h1]
    · refine ⟨2 * N, by omega, ?_⟩
      change (if (2 * N) % 2 = 0 then (0 : Fin 3) else 1) = 0
      simp
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inr rfl⟩
    refine ⟨fun n ↦ if n % 2 = 0 then 1 else 0, by simp, fun n ↦ ?_, fun N ↦ ?_⟩
    · change ((if n % 2 = 0 then (1 : Fin 3) else 0) = 0 ∧ _) ∨ _
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [h, h1]
    · refine ⟨2 * N + 1, by omega, ?_⟩
      change (if (2 * N + 1) % 2 = 0 then (1 : Fin 3) else 0) = 0
      simp
  · refine ⟨fun h ↦ absurd h (by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide),
      fun ⟨f, hf0, hfT, _⟩ ↦ ?_⟩
    have h0 : (f 0 = 0 ∧ (f 1 = 1 ∨ f 1 = 2)) ∨ (f 0 = 1 ∧ f 1 = 0) := hfT 0
    rw [hf0] at h0
    simp at h0

/-! ### Example 2.7: Propositional Nested Fixpoint Definition (`ex:propositionalfixpoint`) -/

/-- Propositional atoms `{a, p, q, r, s, t}` of Example 2.7 (`main.tex:228-237`). -/
inductive Ex27Atom where
  | a | p | q | r | s | t
  deriving DecidableEq

/-- Inner GFD `⌈ r ← p, s ← t ∨ a, t ← s ⌉` of Example 2.7 (`main.tex:233-235`). -/
abbrev example27Inner : PropFD Ex27Atom :=
  .mk .gfp
    [⟨.r, .atom .p⟩, ⟨.s, .or (.atom .t) (.atom .a)⟩, ⟨.t, .atom .s⟩]
    []

/-- Example 2.7 (`main.tex:228-237`): `⌊ p ← q ∨ r, q ← p, ⌈ r ← p, s ← t ∨ a, t ← s ⌉ ⌋`. -/
abbrev example27FD : PropFD Ex27Atom :=
  .mk .lfp
    [⟨.p, .or (.atom .q) (.atom .r)⟩, ⟨.q, .atom .p⟩]
    [example27Inner]

private theorem ex27Inner_defined (x : Ex27Atom) :
    x ∈ example27Inner.definedAtoms ↔ x = .r ∨ x = .s ∨ x = .t := by
  rw [PropFD.mem_definedAtoms_mk]; simp [eq_comm]

private theorem ex27FD_defined (x : Ex27Atom) :
    x ∈ example27FD.definedAtoms ↔ x ≠ .a := by
  rw [PropFD.mem_definedAtoms_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    ex27Inner_defined]
  cases x <;> decide

private theorem ex27Inner_wellFormed : example27Inner.WellFormed := by
  rw [PropFD.wellFormed_mk]
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  intro x _ hocc
  rw [PropFD.occursWithPol_mk] at hocc
  simp at hocc

/-- Example 2.7's propositional fixpoint definition `example27FD` is well-formed. -/
theorem example27FD_wellFormed : example27FD.WellFormed := by
  rw [PropFD.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact ex27Inner_wellFormed
  · intro x _ hocc
    rw [PropFD.occursWithPol_mk] at hocc
    rcases hocc with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp at hpol
    · simp only [List.mem_singleton] at hd; subst hd
      rw [PropFD.occursWithPol_mk] at hpol
      simp at hpol
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [PropFD.mem_localAtoms_mk] at hx1
    rw [ex27Inner_defined] at hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hx1
    rcases hx1 with rfl | rfl <;> simp at hx2
  · intro d hd x hx; simp only [List.mem_singleton] at hd; subst hd
    rw [PropFD.mem_openAtoms_iff] at hx
    rcases hx with ⟨hocc, hndef⟩
    rw [ex27Inner_defined] at hndef
    by_cases hloc : x ∈ example27FD.localAtoms
    · exact Or.inr hloc
    · left
      rw [PropFD.mem_openAtoms_iff]
      refine ⟨(PropFD.occursAtom_mk ..).mpr
        (Or.inr ⟨example27Inner, List.mem_singleton_self _, hocc⟩), ?_⟩
      rw [ex27FD_defined]
      cases x with
      | a => simp
      | p => exact False.elim (hloc ((PropFD.mem_localAtoms_mk ..).mpr (by simp)))
      | q => exact False.elim (hloc ((PropFD.mem_localAtoms_mk ..).mpr (by simp)))
      | r => exact False.elim (hndef (Or.inl rfl))
      | s => exact False.elim (hndef (Or.inr (Or.inl rfl)))
      | t => exact False.elim (hndef (Or.inr (Or.inr rfl)))

/-- **Example 2.7 (`main.tex:228-237`)**: an interpretation `I` satisfies `example27FD` iff
`p, q, r` are false and `s, t` are true (yielding the exact two models `I₁` with `a ↦ False` and
`I₂` with `a ↦ True`). -/
theorem example27FD_models_iff (I : Ex27Atom → Prop) :
    example27FD.Models I ↔ ¬ I .p ∧ ¬ I .q ∧ ¬ I .r ∧ I .s ∧ I .t := by
  have hInnerVal : ∀ (J : Ex27Atom → Prop) (x : example27Inner.definedAtoms),
      x ∈ example27Inner.val J ↔ (x.1 = .r ∧ J .p) ∨ x.1 = .s ∨ x.1 = .t := by
    intro J x
    let Tset : Set example27Inner.definedAtoms :=
      {y | (y.1 = .r ∧ J .p) ∨ y.1 = .s ∨ y.1 = .t}
    have hOpStep : ∀ (Y : Set example27Inner.definedAtoms) (y : example27Inner.definedAtoms),
        y ∈ example27Inner.opFun J Y ↔
          (y.1 = .r ∧ J .p) ∨
          (y.1 = .s ∧ ((∃ h : Ex27Atom.t ∈ example27Inner.definedAtoms, ⟨.t, h⟩ ∈ Y) ∨ J .a)) ∨
          (y.1 = .t ∧ (∃ h : Ex27Atom.s ∈ example27Inner.definedAtoms, ⟨.s, h⟩ ∈ Y)) := by
      intro Y ⟨y, hy⟩
      have hloc : y ∈ example27Inner.localAtoms := by
        rw [ex27Inner_defined] at hy; rw [PropFD.mem_localAtoms_mk]
        rcases hy with rfl | rfl | rfl <;> simp
      rw [PropFD.opFun_local J Y ⟨y, hy⟩ hloc]
      have hSubNil : PropFD.applySubdefsVal ([] : List (PropFD Ex27Atom)) J
          (PropFD.overrideVal J
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms example27Inner) Y)) = J := by
        funext z; exact propext (PropFD.applySubdefsVal_of_not_mem [] _ _ (by simp))
      have hpNot : Ex27Atom.p ∉ example27Inner.localAtoms := by
        rw [PropFD.mem_localAtoms_mk]; simp
      have haNot : Ex27Atom.a ∉ example27Inner.localAtoms := by
        rw [PropFD.mem_localAtoms_mk]; simp
      have hsLoc : Ex27Atom.s ∈ example27Inner.localAtoms := by
        rw [PropFD.mem_localAtoms_mk]; simp
      have htLoc : Ex27Atom.t ∈ example27Inner.localAtoms := by
        rw [PropFD.mem_localAtoms_mk]; simp
      have hsDef : Ex27Atom.s ∈ example27Inner.definedAtoms := (ex27Inner_defined .s).mpr (by simp)
      have htDef : Ex27Atom.t ∈ example27Inner.definedAtoms := (ex27Inner_defined .t).mpr (by simp)
      rw [hSubNil, PropFD.evalRuleList_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      cases y with
      | r =>
        simp [PropFD.overrideVal_of_not_mem _ _ hpNot]
      | s =>
        simp [PropFD.overrideVal_of_mem _ _ htLoc, PropFD.overrideVal_of_not_mem _ _ haNot,
          PropFD.mem_restrictSet, htDef]
      | t =>
        simp [PropFD.overrideVal_of_mem _ _ hsLoc, PropFD.mem_restrictSet, hsDef]
      | a | p | q =>
        rw [ex27Inner_defined] at hy; simp at hy
    have hValEq : example27Inner.val J = Tset := by
      rw [PropFD.val_eq_gfp example27Inner ex27Inner_wellFormed J (PropFD.kind_mk ..)]
      apply le_antisymm
      · intro y hy
        have hfix := (PropFD.op example27Inner ex27Inner_wellFormed J).map_gfp
        rw [← hfix, PropFD.op_apply] at hy
        rcases (hOpStep _ y).mp hy with ⟨hr, hp⟩ | ⟨hs, _⟩ | ⟨ht, _⟩
        · exact Or.inl ⟨hr, hp⟩
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr ht)
      · apply OrderHom.le_gfp
        intro y hy
        rw [PropFD.op_apply]
        refine (hOpStep Tset y).mpr ?_
        rcases hy with ⟨hr, hp⟩ | hs | ht
        · exact Or.inl ⟨hr, hp⟩
        · exact Or.inr (Or.inl ⟨hs,
            Or.inl ⟨(ex27Inner_defined .t).mpr (by simp), Or.inr (Or.inr rfl)⟩⟩)
        · exact Or.inr (Or.inr ⟨ht, (ex27Inner_defined .s).mpr (by simp), Or.inr (Or.inl rfl)⟩)
    rw [hValEq]; rfl
  let Expected : Set example27FD.definedAtoms := {x | x.1 = .s ∨ x.1 = .t}
  have hOpChar : ∀ (X : Set example27FD.definedAtoms) (x : example27FD.definedAtoms),
      x ∈ example27FD.opFun I X ↔
        (x.1 = .p ∧ ((∃ h : Ex27Atom.q ∈ example27FD.definedAtoms, ⟨.q, h⟩ ∈ X) ∨
          (∃ h : Ex27Atom.p ∈ example27FD.definedAtoms, ⟨.p, h⟩ ∈ X))) ∨
        (x.1 = .q ∧ (∃ h : Ex27Atom.p ∈ example27FD.definedAtoms, ⟨.p, h⟩ ∈ X)) ∨
        (x.1 = .r ∧ (∃ h : Ex27Atom.p ∈ example27FD.definedAtoms, ⟨.p, h⟩ ∈ X)) ∨
        x.1 = .s ∨ x.1 = .t := by
    intro X ⟨x, hx⟩
    have hpDef : Ex27Atom.p ∈ example27FD.definedAtoms := (ex27FD_defined .p).mpr (by decide)
    have hqDef : Ex27Atom.q ∈ example27FD.definedAtoms := (ex27FD_defined .q).mpr (by decide)
    have hpLoc : Ex27Atom.p ∈ example27FD.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
    have hqLoc : Ex27Atom.q ∈ example27FD.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
    have hrNotLoc : Ex27Atom.r ∉ example27FD.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
    have hrIn : Ex27Atom.r ∈ example27Inner.definedAtoms := (ex27Inner_defined .r).mpr (by simp)
    have hsIn : Ex27Atom.s ∈ example27Inner.definedAtoms := (ex27Inner_defined .s).mpr (by simp)
    have htIn : Ex27Atom.t ∈ example27Inner.definedAtoms := (ex27Inner_defined .t).mpr (by simp)
    have hpw := (PropFD.wellFormed_mk ..).mp example27FD_wellFormed |>.2.2.2.1
    cases x with
    | p =>
      rw [PropFD.opFun_local I X ⟨.p, hx⟩ hpLoc, PropFD.evalRuleList_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        true_and, reduceCtorEq, false_and, or_false,
        PropFormula.eval_or, PropFormula.eval_atom,
        PropFD.overrideVal_of_mem _ _ hqLoc, PropFD.mem_restrictSet,
        PropFD.overrideVal_of_not_mem _ _ hrNotLoc,
        PropFD.applySubdefsVal_of_mem hpw _ _ (List.mem_singleton_self _) hrIn,
        hInnerVal, PropFD.overrideVal_of_mem _ _ hpLoc]
      simp [hpDef, hqDef]
    | q =>
      rw [PropFD.opFun_local I X ⟨.q, hx⟩ hqLoc, PropFD.evalRuleList_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      simp [PropFD.overrideVal_of_mem _ _ hpLoc, PropFD.mem_restrictSet, hpDef]
    | r =>
      rw [PropFD.opFun_subdef example27FD_wellFormed I X (List.mem_singleton_self _) ⟨.r, hrIn⟩,
        hInnerVal]
      simp [PropFD.overrideVal_of_mem _ _ hpLoc, PropFD.mem_restrictSet, hpDef]
    | s =>
      rw [PropFD.opFun_subdef example27FD_wellFormed I X (List.mem_singleton_self _) ⟨.s, hsIn⟩,
        hInnerVal]
      simp
    | t =>
      rw [PropFD.opFun_subdef example27FD_wellFormed I X (List.mem_singleton_self _) ⟨.t, htIn⟩,
        hInnerVal]
      simp
    | a => exact False.elim ((ex27FD_defined .a).mp hx rfl)
  have hValEq : example27FD.val I = Expected := by
    rw [PropFD.val_eq_lfp example27FD example27FD_wellFormed I (PropFD.kind_mk ..)]
    apply le_antisymm
    · apply OrderHom.lfp_le
      intro x hx
      rw [PropFD.op_apply] at hx
      rcases (hOpChar Expected x).mp hx with
        ⟨_, ⟨_, hq⟩ | ⟨_, hp⟩⟩ | ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | hs | ht
      · simp [Expected] at hq
      · simp [Expected] at hp
      · simp [Expected] at hp
      · simp [Expected] at hp
      · exact Or.inl hs
      · exact Or.inr ht
    · intro x hx
      have hfix := (PropFD.op example27FD example27FD_wellFormed I).map_lfp
      rw [← hfix, PropFD.op_apply]
      refine (hOpChar _ x).mpr ?_
      rcases hx with hs | ht
      · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ht)))
  rw [PropFD.models_iff, hValEq]
  constructor
  · intro hAll
    have hAt : ∀ (y : Ex27Atom) (hy : y ∈ example27FD.definedAtoms),
        I y ↔ (y = .s ∨ y = .t) := fun y hy ↦ hAll ⟨y, hy⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact by simpa using (hAt .p ((ex27FD_defined .p).mpr (by decide))).mp h
    · intro h; exact by simpa using (hAt .q ((ex27FD_defined .q).mpr (by decide))).mp h
    · intro h; exact by simpa using (hAt .r ((ex27FD_defined .r).mpr (by decide))).mp h
    · exact (hAt .s ((ex27FD_defined .s).mpr (by decide))).mpr (Or.inl rfl)
    · exact (hAt .t ((ex27FD_defined .t).mpr (by decide))).mpr (Or.inr rfl)
  · rintro ⟨hnp, hnq, hnr, hs, ht⟩ ⟨x, hx⟩
    change I x ↔ x = .s ∨ x = .t
    cases x with
    | a => exact False.elim ((ex27FD_defined .a).mp hx rfl)
    | p => simp [hnp]
    | q => simp [hnq]
    | r => simp [hnr]
    | s => simp [hs]
    | t => simp [ht]

/-! ### Examples 3.2 and 3.4: Non-Monotone `Even`/`Odd` GID on `ℕ` and Its FO(FD) Translation -/

/-- Arity-indexed function symbols `{0/0, s/1}` of Examples 3.2 & 3.4 (`main.tex:259-265`). -/
inductive EvenOddFn : ℕ → Type where
  | zero : EvenOddFn 0
  | succ : EvenOddFn 1
  deriving DecidableEq

/-- Arity-indexed predicate symbols `{Even/1, Odd/1}` of Examples 3.2 & 3.4. -/
inductive EvenOddRel : ℕ → Type where
  | even : EvenOddRel 1
  | odd : EvenOddRel 1
  deriving DecidableEq

/-- First-order vocabulary `{0/0, s/1, Even/1, Odd/1}` of Examples 3.2 & 3.4. -/
abbrev EvenOddLang : Language.{0, 0} where
  Functions := EvenOddFn
  Relations := EvenOddRel

/-- Predicate symbol `Even` in `EvenOddLang`. -/
abbrev eoEven : RelSym EvenOddLang := ⟨1, EvenOddRel.even⟩
/-- Predicate symbol `Odd` in `EvenOddLang`. -/
abbrev eoOdd : RelSym EvenOddLang := ⟨1, EvenOddRel.odd⟩

/-- Example 3.2 (`main.tex:259-265`): non-monotone generalized inductive definition of `Even` and
`Odd` over `(ℕ, 0, s)`. -/
abbrev example32GID : GID EvenOddLang :=
  let x0 : EvenOddLang.Term (Fin 1 ⊕ Fin 0) := .var (Sum.inl 0)
  let x1 : EvenOddLang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inl 0)
  let y1 : EvenOddLang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inr 0)
  let tZero : EvenOddLang.Term (Fin 1 ⊕ Fin 0) := .func EvenOddFn.zero Fin.elim0
  let tSuccY : EvenOddLang.Term (Fin 1 ⊕ Fin 1) := .func EvenOddFn.succ ![y1]
  let rEven : Rule EvenOddLang :=
    { arity := 1
      head := EvenOddRel.even
      body := (x0 =' tZero) ⊔ ((x1 =' tSuccY) ⊓ ∼ (BoundedFormula.rel EvenOddRel.even ![y1])).ex }
  let rOdd : Rule EvenOddLang :=
    { arity := 1
      head := EvenOddRel.odd
      body := ((x1 =' tSuccY) ⊓ BoundedFormula.rel EvenOddRel.even ![y1]).ex }
  ⟨[rEven, rOdd]⟩

/-- Standard natural-number structure `(ℕ, 0, Nat.succ, Even, Odd)` for Examples 3.2 & 3.4. -/
@[instance_reducible]
def natEvenOddStruct : EvenOddLang.Structure ℕ where
  funMap f xs :=
    match f with
    | EvenOddFn.zero => 0
    | EvenOddFn.succ => xs 0 + 1
  RelMap R xs :=
    match R with
    | EvenOddRel.even => Even (xs 0)
    | EvenOddRel.odd => Odd (xs 0)

/-- Defined predicate symbols of `example32GID` are `{Even, Odd}`. -/
theorem example32GID_definedPreds (p : RelSym EvenOddLang) :
    p ∈ example32GID.definedPreds ↔ p = eoEven ∨ p = eoOdd := by
  rw [GID.mem_definedPreds_iff]
  simp [Rule.headSym_mk, eq_comm]

/-- `example32GID` satisfies the unique-head convention (`main.tex:140`). -/
theorem example32GID_hasUniqueHeads : example32GID.HasUniqueHeads := by
  rw [GID.hasUniqueHeads_iff]
  simp [Rule.headSym_mk]

private theorem evalTwo_not_iff {L : Language} {M α : Type*} (I : L.Structure M)
    {S : Set (RelSym L)} (X Y : RelAssignment L M S) {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (∼ φ) v xs ↔ ¬ evalTwo I Y X φ v xs := by
  rw [show (∼ φ) = φ.imp ⊥ from rfl, evalTwo_imp, evalTwo_bot]

private theorem evalTwo_bdEqual_iff {L : Language} {M α : Type*} (I : L.Structure M)
    {S : Set (RelSym L)} (X Y : RelAssignment L M S) {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (t₁ =' t₂) v xs ↔
      @Term.realize L M I _ (Sum.elim v xs) t₁ = @Term.realize L M I _ (Sum.elim v xs) t₂ :=
  evalTwo_equal I X Y t₁ t₂ v xs

private theorem evalTwo_inf_iff {L : Language} {M α : Type*} (I : L.Structure M)
    {S : Set (RelSym L)} (X Y : RelAssignment L M S) {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (φ ⊓ ψ) v xs ↔ evalTwo I X Y φ v xs ∧ evalTwo I X Y ψ v xs := by
  rw [show (φ ⊓ ψ) = ∼ (φ.imp (∼ ψ)) from rfl, evalTwo_not_iff, evalTwo_imp, evalTwo_not_iff]
  tauto

private theorem evalTwo_ex_iff {L : Language} {M α : Type*} (I : L.Structure M)
    {S : Set (RelSym L)} (X Y : RelAssignment L M S) {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y φ.ex v xs ↔ ∃ a, evalTwo I X Y φ v (Fin.snoc xs a) := by
  rw [show φ.ex = ∼ (∼ φ).all from rfl, evalTwo_not_iff, evalTwo_all]
  simp only [evalTwo_not_iff, Classical.not_forall, Classical.not_not]

/-- **Example 3.2 (`main.tex:259-265`)**: on `(ℕ, 0, s)`, the well-founded lower and upper bounds
of `example32GID` coincide with `Even` and `Odd`, so the well-founded model is total. -/
theorem example32GID_wfModel_nat :
    let hE : eoEven ∈ example32GID.definedPreds :=
      (example32GID_definedPreds eoEven).mpr (Or.inl rfl)
    let hO : eoOdd ∈ example32GID.definedPreds :=
      (example32GID_definedPreds eoOdd).mpr (Or.inr rfl)
    (∀ n : ℕ, wfLower example32GID natEvenOddStruct ⟨eoEven, hE⟩ ![n] ↔ Even n) ∧
    (∀ n : ℕ, wfUpper example32GID natEvenOddStruct ⟨eoEven, hE⟩ ![n] ↔ Even n) ∧
    (∀ n : ℕ, wfLower example32GID natEvenOddStruct ⟨eoOdd, hO⟩ ![n] ↔ Odd n) ∧
    (∀ n : ℕ, wfUpper example32GID natEvenOddStruct ⟨eoOdd, hO⟩ ![n] ↔ Odd n) := by
  intro hE hO
  have hPsiEven : ∀ (X Y : RelAssignment EvenOddLang ℕ example32GID.definedPreds) (n : ℕ),
      gidPsi example32GID natEvenOddStruct X Y ⟨eoEven, hE⟩ ![n] ↔
        n = 0 ∨ ∃ m : ℕ, n = m + 1 ∧ ¬ Y ⟨eoEven, hE⟩ ![m] := by
    intro X Y n
    rw [gidPsi_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨r, rfl | rfl, hlen, hhead, hbody⟩
      · have hCast : (fun i : Fin 1 ↦ ![n] (Fin.cast hlen i)) = ![n] := by
          funext i; fin_cases i; rfl
        rw [hCast, evalTwo_sup, evalTwo_ex_iff] at hbody
        rcases hbody with h0 | ⟨m, hm⟩
        · left; simpa [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct] using h0
        · right
          rw [evalTwo_inf_iff, evalTwo_not_iff] at hm
          refine ⟨m, ?_, ?_⟩
          · have hSnoc : Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 m 0 = m := rfl
            simpa [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct, hSnoc] using hm.1
          · intro hy
            apply hm.2
            have h1 : (fun i : Fin 1 ↦
                @Term.realize EvenOddLang ℕ natEvenOddStruct _
                  (Sum.elim ![n] (Fin.snoc Fin.elim0 m))
                  ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![m] := by
              funext i; fin_cases i; rfl
            rw [evalTwo_rel]
            dsimp only
            rw [h1, dite_eq_left_of_eq_true (eq_true hE)]
            exact hy
      · cases hhead
    · intro h
      refine ⟨_, Or.inl rfl, rfl, rfl, ?_⟩
      have hCast : (fun i : Fin 1 ↦ ![n] (Fin.cast rfl i)) = ![n] := by
        funext i; fin_cases i; rfl
      rw [hCast, evalTwo_sup, evalTwo_ex_iff]
      rcases h with rfl | ⟨m, rfl, hny⟩
      · left; simp [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct]
      · right
        refine ⟨m, ?_⟩
        rw [evalTwo_inf_iff, evalTwo_not_iff]
        refine ⟨by
          have hSnoc : Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 m 0 = m := rfl
          simp [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct, hSnoc], ?_⟩
        intro hy
        apply hny
        have h1 : (fun i : Fin 1 ↦
            @Term.realize EvenOddLang ℕ natEvenOddStruct _
              (Sum.elim ![m + 1] (Fin.snoc Fin.elim0 m))
              ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![m] := by
          funext i; fin_cases i; rfl
        rw [evalTwo_rel] at hy
        dsimp only at hy
        rw [h1, dite_eq_left_of_eq_true (eq_true hE)] at hy
        exact hy
  have hPsiOdd : ∀ (X Y : RelAssignment EvenOddLang ℕ example32GID.definedPreds) (n : ℕ),
      gidPsi example32GID natEvenOddStruct X Y ⟨eoOdd, hO⟩ ![n] ↔
        ∃ m : ℕ, n = m + 1 ∧ X ⟨eoEven, hE⟩ ![m] := by
    intro X Y n
    rw [gidPsi_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨r, rfl | rfl, hlen, hhead, hbody⟩
      · cases hhead
      · have hCast : (fun i : Fin 1 ↦ ![n] (Fin.cast hlen i)) = ![n] := by
          funext i; fin_cases i; rfl
        rw [hCast, evalTwo_ex_iff] at hbody
        rcases hbody with ⟨m, hm⟩
        rw [evalTwo_inf_iff] at hm
        refine ⟨m, by
          have hSnoc : Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 m 0 = m := rfl
          simpa [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct, hSnoc] using hm.1, ?_⟩
        have h1 : (fun i : Fin 1 ↦
            @Term.realize EvenOddLang ℕ natEvenOddStruct _
              (Sum.elim ![n] (Fin.snoc Fin.elim0 m))
              ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![m] := by
          funext i; fin_cases i; rfl
        have h2 := hm.2
        rw [evalTwo_rel] at h2
        dsimp only at h2
        rw [h1, dite_eq_left_of_eq_true (eq_true hE)] at h2
        exact h2
    · rintro ⟨m, rfl, hx⟩
      refine ⟨_, Or.inr rfl, rfl, rfl, ?_⟩
      have hCast : (fun i : Fin 1 ↦ ![m + 1] (Fin.cast rfl i)) = ![m + 1] := by
        funext i; fin_cases i; rfl
      rw [hCast, evalTwo_ex_iff]
      refine ⟨m, ?_⟩
      rw [evalTwo_inf_iff]
      refine ⟨by
        have hSnoc : Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 m 0 = m := rfl
        simp [evalTwo_bdEqual_iff, Term.realize, natEvenOddStruct, hSnoc], ?_⟩
      have h1 : (fun i : Fin 1 ↦
          @Term.realize EvenOddLang ℕ natEvenOddStruct _
            (Sum.elim ![m + 1] (Fin.snoc Fin.elim0 m))
            ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![m] := by
        funext i; fin_cases i; rfl
      rw [evalTwo_rel]
      dsimp only
      rw [h1, dite_eq_left_of_eq_true (eq_true hE)]
      exact hx
  let L := wfLower example32GID natEvenOddStruct
  let U := wfUpper example32GID natEvenOddStruct
  have hAlt : gidStable example32GID natEvenOddStruct U = L := by
    have h1 := (gidAltOp example32GID natEvenOddStruct).map_lfp
    rw [← wfLower_eq_lfp, gidAltOp_apply, ← wfUpper_eq_stable_wfLower] at h1
    exact h1
  have hFixL : gidPsi example32GID natEvenOddStruct L U = L := by
    rw [← gidPsiHom_apply, ← hAlt, gidStable_eq_lfp,
      (gidPsiHom example32GID natEvenOddStruct U).map_lfp]
  have hFixU : gidPsi example32GID natEvenOddStruct U L = U := by
    rw [← gidPsiHom_apply, show U = gidStable example32GID natEvenOddStruct L from
      wfUpper_eq_stable_wfLower example32GID natEvenOddStruct,
      gidStable_eq_lfp, (gidPsiHom example32GID natEvenOddStruct L).map_lfp]
  have hEven : ∀ n : ℕ, (L ⟨eoEven, hE⟩ ![n] ↔ Even n) ∧ (U ⟨eoEven, hE⟩ ![n] ↔ Even n) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [← hFixL, hPsiEven]; simp
      · rw [← hFixU, hPsiEven]; simp
    | succ m ih =>
      constructor
      · rw [← hFixL, hPsiEven]
        simp only [Nat.succ_ne_zero, false_or, Nat.succ.injEq, exists_eq_left', ih.2,
          Nat.even_add_one]
      · rw [← hFixU, hPsiEven]
        simp only [Nat.succ_ne_zero, false_or, Nat.succ.injEq, exists_eq_left', ih.1,
          Nat.even_add_one]
  have hOddSucc : ∀ m : ℕ, Odd (m + 1) ↔ Even m := fun m ↦ by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  refine ⟨fun n ↦ (hEven n).1, fun n ↦ (hEven n).2, fun n ↦ ?_, fun n ↦ ?_⟩
  · change L ⟨eoOdd, hO⟩ ![n] ↔ Odd n
    rw [← hFixL, hPsiOdd]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ.injEq, exists_eq_left', (hEven m).1, hOddSucc]
  · change U ⟨eoOdd, hO⟩ ![n] ↔ Odd n
    rw [← hFixU, hPsiOdd]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ.injEq, exists_eq_left', (hEven m).2, hOddSucc]

/-- `natEvenOddStruct` is a two-valued well-founded model of `example32GID` (Example 3.2). -/
theorem example32GID_models_nat : example32GID.Models natEvenOddStruct := by
  have hWF := example32GID_wfModel_nat
  rw [GID.models_iff]
  refine ⟨?_, ?_⟩
  · funext ⟨⟨n, R⟩, hp⟩ xs
    rcases (example32GID_definedPreds ⟨n, R⟩).mp hp with hEq | hEq
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hR : R = EvenOddRel.even := eq_of_heq (Sigma.mk.inj hEq).2; subst hR
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]; exact propext (hWF.1 (xs 0)).symm
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hR : R = EvenOddRel.odd := eq_of_heq (Sigma.mk.inj hEq).2; subst hR
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]; exact propext (hWF.2.2.1 (xs 0)).symm
  · funext ⟨⟨n, R⟩, hp⟩ xs
    rcases (example32GID_definedPreds ⟨n, R⟩).mp hp with hEq | hEq
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hR : R = EvenOddRel.even := eq_of_heq (Sigma.mk.inj hEq).2; subst hR
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]; exact propext ((hWF.1 (xs 0)).trans (hWF.2.1 (xs 0)).symm)
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hR : R = EvenOddRel.odd := eq_of_heq (Sigma.mk.inj hEq).2; subst hR
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]; exact propext ((hWF.2.2.1 (xs 0)).trans (hWF.2.2.2 (xs 0)).symm)

/-- **Example 3.4 (`main.tex:275-283`)**: the alternating FO(FD) translation `example32GID.toFD`
is well-formed and has the lifted structure (`Even`, `Odd`, `Even^¬ = ¬Even`, `Odd^¬ = ¬Odd`) as
its model on `ℕ`. -/
theorem example34_toFD_models_nat :
    example32GID.toFD.WellFormed ∧
      example32GID.toFD.Models (GID.liftStructure example32GID.definedPreds natEvenOddStruct) := by
  refine ⟨example32GID.toFD_wellFormed, ?_⟩
  let I' := GID.liftStructure example32GID.definedPreds natEvenOddStruct
  have hRed : reductStructure (extendNegEmb EvenOddLang example32GID.definedPreds) I' =
      natEvenOddStruct := by
    apply structure_ext
    · intro _ _ _; rw [reductStructure_funMap]; exact GID.liftStructure_funMap _ _ _ _
    · intro _ _ _; rw [reductStructure_relMap]
      exact iff_of_eq (GID.liftStructure_relMap_inl _ _ _ _)
  have hVal := GID.toFD_val_eq_wfModel example32GID example32GID_hasUniqueHeads
    natEvenOddStruct I' hRed
  have hWF := example32GID_wfModel_nat
  rw [FixpointDef.models_iff]
  funext ⟨⟨n, rel⟩, hR⟩ xs
  rcases (GID.toFD_definedPreds_iff example32GID _).mp hR with ⟨q, hq, hEq | hEq⟩
  · have hn : n = q.1 := congrArg Sigma.fst hEq; subst hn
    have hRel : rel = Sum.inl q.2 := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
    have h1 := hVal.1 ⟨q, hq⟩ xs
    change I'.RelMap (Sum.inl q.2) xs = _
    rw [GID.liftStructure_relMap_inl]
    rcases (example32GID_definedPreds q).mp hq with rfl | rfl
    · have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs] at h1 ⊢; exact propext ((hWF.1 (xs 0)).symm.trans h1.symm)
    · have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs] at h1 ⊢; exact propext ((hWF.2.2.1 (xs 0)).symm.trans h1.symm)
  · have hn : n = q.1 := congrArg Sigma.fst hEq; subst hn
    have hRel : rel = Sum.inr ⟨q.2, hq⟩ := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
    have h1 := hVal.2 ⟨q, hq⟩ xs
    change I'.RelMap (Sum.inr ⟨q.2, hq⟩) xs = _
    rw [GID.liftStructure_relMap_inr]
    rcases (example32GID_definedPreds q).mp hq with rfl | rfl
    · have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs] at h1 ⊢; exact propext ((not_congr (hWF.2.1 (xs 0)).symm).trans h1.symm)
    · have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs] at h1 ⊢; exact propext ((not_congr (hWF.2.2.2 (xs 0)).symm).trans h1.symm)

end Papers.arxiv_1007_3819
