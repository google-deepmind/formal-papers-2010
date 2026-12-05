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

public import Papers.arxiv_1007_3819.ExpressivenessBase
import Mathlib.Tactic.FinCases

/-!
# Universal Depth-2 FO(FD) Definition for Corollary 3.6

This module constructs the single well-formed depth-2 FO(FD) fixpoint definition
`univFD = ⌊ U_t, Sat_1, Diag; ⌈ U_f, Sat_2 ⌉ ⌋` over `univLang` expanding `diagLang`, proves
its well-formedness, and proves `diagRelation_fdDefinable`: in the unique model of `univFD`
expanding `diagStruct`, `Diag(e)` coincides with `diagRelation e`.

## Main definitions

- `UnivRel`, `univLang`, `univEmb`: expansion of `diagLang` with `U_t, Sat_1, Diag, U_f, Sat_2`.
- `univInnerGFD`, `univFD`: universal depth-2 FO(FD) fixpoint definition.

## Main results

- `univFD_wellFormed`: `univFD` is a well-formed FO(FD) fixpoint definition.
- `diagRelation_fdDefinable`: `diagRelation` is FD-definable on `(ℕ, diagStruct)`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Universal Depth-2 FO(FD) Syntax and Well-Formedness -/

/-- Relation symbols of `univLang`: base `diagLang` symbols plus 5 defined predicates. -/
inductive UnivRel : ℕ → Type
  | base {n : ℕ} : DiagRel n → UnivRel n
  | uT : UnivRel 2
  | sat1 : UnivRel 3
  | diag : UnivRel 1
  | uF : UnivRel 2
  | sat2 : UnivRel 3
  deriving DecidableEq

/-- Expanded language `univLang` adding `U_t, Sat_1, Diag, U_f, Sat_2` to `diagLang`. -/
abbrev univLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := UnivRel

/-- Canonical embedding `diagLang →ᴸ univLang`. -/
abbrev univEmb : diagLang →ᴸ univLang where
  onFunction _ f := nomatch f
  onRelation _ R := UnivRel.base R

private def bvar {α : Type} {n : ℕ} (i : Fin n) : univLang.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

private def fvar {α : Type} {n : ℕ} (a : α) : univLang.Term (α ⊕ Fin n) :=
  Term.var (Sum.inl a)

private def baseAtom {α : Type} {n : ℕ} (s : DiagSym)
    (t₁ t₂ t₃ : univLang.Term (α ⊕ Fin n)) : univLang.BoundedFormula α n :=
  BoundedFormula.rel (UnivRel.base (.sym s)) ![t₁, t₂, t₃]

private theorem realize_baseAtom {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) {α : Type} {n : ℕ}
    (s : DiagSym) (t₁ t₂ t₃ : univLang.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize univLang ℕ I α n (baseAtom s t₁ t₂ t₃) v xs ↔
      diagRel s (@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁)
        (@Term.realize univLang ℕ I _ (Sum.elim v xs) t₂)
        (@Term.realize univLang ℕ I _ (Sum.elim v xs) t₃) := by
  have hvec : (fun i : Fin 3 ↦ @Term.realize univLang ℕ I _ (Sum.elim v xs) (![t₁, t₂, t₃] i)) =
      ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₃] := by
    funext i; fin_cases i <;> rfl
  change I.RelMap (UnivRel.base (.sym s)) _ ↔ _
  rw [hvec]
  have hr := congrArg (fun S : diagLang.Structure ℕ ↦ S.RelMap (.sym s)
    ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
      @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂,
      @Term.realize univLang ℕ I _ (Sum.elim v xs) t₃]) hred
  rw [reductStructure_relMap, diagStruct_relMap] at hr
  exact iff_of_eq hr

private theorem realize_rel2 {I : univLang.Structure ℕ} {α : Type} {n : ℕ}
    (R : UnivRel 2) (t₁ t₂ : univLang.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize univLang ℕ I α n (BoundedFormula.rel R ![t₁, t₂]) v xs ↔
      I.RelMap R ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂] := by
  have hvec : (fun i : Fin 2 ↦ @Term.realize univLang ℕ I _ (Sum.elim v xs) (![t₁, t₂] i)) =
      ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂] := by
    funext i; fin_cases i <;> rfl
  change I.RelMap R _ ↔ _; rw [hvec]

private theorem realize_rel3 {I : univLang.Structure ℕ} {α : Type} {n : ℕ}
    (R : UnivRel 3) (t₁ t₂ t₃ : univLang.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize univLang ℕ I α n (BoundedFormula.rel R ![t₁, t₂, t₃]) v xs ↔
      I.RelMap R ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₃] := by
  have hvec : (fun i : Fin 3 ↦ @Term.realize univLang ℕ I _ (Sum.elim v xs) (![t₁, t₂, t₃] i)) =
      ![@Term.realize univLang ℕ I _ (Sum.elim v xs) t₁,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₂,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t₃] := by
    funext i; fin_cases i <;> rfl
  change I.RelMap R _ ↔ _; rw [hvec]

/-- Formula expressing `t = k` for a concrete numeral `k : ℕ` using `zero` and `succ`. -/
private def isNum {α : Type} : ∀ {n : ℕ}, ℕ → univLang.Term (α ⊕ Fin n) →
    univLang.BoundedFormula α n
  | _, 0, t => baseAtom .zero t t t
  | _, k + 1, t =>
    (isNum k (bvar (Fin.last _)) ⊓
      baseAtom .succ (bvar (Fin.last _)) (t.relabel (Sum.map id Fin.castSucc))
        (bvar (Fin.last _))).ex

private theorem occursWithPol_isNum {α : Type} :
    ∀ {n : ℕ} (k : ℕ) (t : univLang.Term (α ⊕ Fin n)) (pol : Bool) (p : RelSym univLang),
      OccursWithPol (isNum k t) pol p → ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩
  | _, 0, _, _, _, h => by
    simp only [isNum, baseAtom, occursWithPol_rel] at h; exact ⟨.zero, h.2⟩
  | _, k + 1, _, pol, p, h => by
    simp only [isNum, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel] at h
    rcases h with h1 | h2
    · exact occursWithPol_isNum k _ pol p h1
    · exact ⟨.succ, h2.2⟩

private theorem realize_isNum {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) {α : Type} :
    ∀ {n : ℕ} (k : ℕ) (t : univLang.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ),
      @BoundedFormula.Realize univLang ℕ I α n (isNum k t) v xs ↔
        @Term.realize univLang ℕ I _ (Sum.elim v xs) t = k
  | _, 0, t, v, xs => by
    simp only [isNum, realize_baseAtom hred, diagRel_zero]
  | _, k + 1, t, v, xs => by
    simp only [isNum, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_isNum hred k, realize_baseAtom hred, diagRel_succ, bvar, Term.realize,
      Sum.elim_inr, Fin.snoc_last, Term.realize_relabel]
    have hcomp : ∀ a, Sum.elim v (Fin.snoc xs a) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
      intro a; ext x; cases x <;> simp [Fin.snoc_castSucc]
    simp only [hcomp]
    exact ⟨fun ⟨a, ha, hs⟩ ↦ ha ▸ hs, fun h ↦ ⟨k, rfl, h⟩⟩

/-- Tag-guarded `Sat` clause: `∃ tag payload, tag = k ∧ cons(tag, payload, c) ∧ body`. -/
private def hasTag (k : ℕ) (body : univLang.BoundedFormula (Fin 3) 2) :
    univLang.Formula (Fin 3) :=
  ((isNum k (bvar 0) ⊓ baseAtom .cons (bvar 0) (bvar 1) (fvar 1)) ⊓ body).ex.ex

private theorem realize_hasTag {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct)
    (k : ℕ) (body : univLang.BoundedFormula (Fin 3) 2) (e c env : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 3) (hasTag k body) ![e, c, env] ↔
      ∃ p : ℕ, c = encNode k p ∧
        @BoundedFormula.Realize univLang ℕ I (Fin 3) 2 body ![e, c, env] ![k, p] := by
  change @BoundedFormula.Realize univLang ℕ I (Fin 3) 0 (hasTag k body) ![e, c, env] Fin.elim0 ↔ _
  simp only [hasTag, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isNum hred, realize_baseAtom hred, diagRel_cons, bvar, fvar, Term.realize,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨t, p, ⟨ht, hc⟩, hb⟩
    change t = k at ht
    subst ht
    change c = Nat.pair t p + 1 at hc
    rw [← encNode_eq] at hc
    have hvec : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) t) p = ![t, p] := by
      funext i; fin_cases i <;> rfl
    rw [hvec] at hb
    exact ⟨p, hc, hb⟩
  · rintro ⟨p, hceq, hb⟩
    rw [encNode_eq] at hceq
    refine ⟨k, p, ⟨rfl, hceq⟩, ?_⟩
    have hvec : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) k) p = ![k, p] := by
      funext i; fin_cases i <;> rfl
    rw [hvec]; exact hb

/-- Dispatch formula over the 6 `DiagSym` symbols: `⋁_{s} (r = s.toNat ∧ (±) s(a, b, c))`. -/
private def symDispatch (pos : Bool) {n : ℕ}
    (r a b c : univLang.Term (Fin 3 ⊕ Fin n)) : univLang.BoundedFormula (Fin 3) n :=
  let mk (s : DiagSym) : univLang.BoundedFormula (Fin 3) n :=
    isNum s.toNat r ⊓ (if pos then baseAtom s a b c else ∼ (baseAtom s a b c))
  mk .pair ⊔ mk .cons ⊔ mk .lookup ⊔ mk .zero ⊔ mk .succ ⊔ mk .negBody

private theorem occursWithPol_symDispatch (pos : Bool) {n : ℕ}
    (r a b c : univLang.Term (Fin 3 ⊕ Fin n)) (pol : Bool) (p : RelSym univLang) :
    OccursWithPol (symDispatch pos r a b c) pol p →
      ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩ := by
  intro h
  simp only [symDispatch, occursWithPol_sup, occursWithPol_inf] at h
  have hmk : ∀ s : DiagSym,
      OccursWithPol (isNum s.toNat r) pol p ∨
        OccursWithPol (if pos then baseAtom s a b c else ∼ (baseAtom s a b c)) pol p →
      ∃ s' : DiagSym, p = ⟨3, UnivRel.base (.sym s')⟩ := by
    intro s hs
    rcases hs with h1 | h2
    · exact occursWithPol_isNum _ _ _ _ h1
    · cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, baseAtom, occursWithPol_not,
          occursWithPol_rel] at h2
        exact ⟨s, h2.2⟩
      · simp only [↓reduceIte, baseAtom, occursWithPol_rel] at h2
        exact ⟨s, h2.2⟩
  rcases h with ((((h | h) | h) | h) | h) | h
  all_goals exact hmk _ h

/-- Shared inner body for `relPos` (`pos = true`) and `relNeg` (`pos = false`). -/
private def mkRelClause (pos : Bool) : univLang.BoundedFormula (Fin 3) 2 :=
  (((((((baseAtom .pair (bvar 2) (bvar 3) (bvar 1) ⊓
    baseAtom .pair (bvar 4) (bvar 5) (bvar 3)) ⊓
    baseAtom .pair (bvar 6) (bvar 7) (bvar 5)) ⊓
    baseAtom .lookup (bvar 4) (fvar 2) (bvar 8)) ⊓
    baseAtom .lookup (bvar 6) (fvar 2) (bvar 9)) ⊓
    baseAtom .lookup (bvar 7) (fvar 2) (bvar 10)) ⊓
    symDispatch pos (bvar 2) (bvar 8) (bvar 9) (bvar 10))).ex.ex.ex.ex.ex.ex.ex.ex.ex

/-- Inner body for each of the 10 `NNF` constructor tags (`0..9`). -/
private def satClause (satRel : UnivRel 3) : Fin 10 → univLang.BoundedFormula (Fin 3) 2
  | ⟨0, _⟩ =>
    ((baseAtom .pair (bvar 2) (bvar 3) (bvar 1) ⊓
      baseAtom .lookup (bvar 2) (fvar 2) (bvar 4)) ⊓
      baseAtom .lookup (bvar 3) (fvar 2) (bvar 4)).ex.ex.ex
  | ⟨1, _⟩ =>
    (((baseAtom .pair (bvar 2) (bvar 3) (bvar 1) ⊓
      baseAtom .lookup (bvar 2) (fvar 2) (bvar 4)) ⊓
      baseAtom .lookup (bvar 3) (fvar 2) (bvar 5)) ⊓
      ∼ (bvar 4 =' bvar 5)).ex.ex.ex.ex
  | ⟨2, _⟩ =>
    (baseAtom .lookup (bvar 1) (fvar 2) (bvar 2) ⊓
      BoundedFormula.rel UnivRel.uT ![fvar 0, bvar 2]).ex
  | ⟨3, _⟩ =>
    (baseAtom .lookup (bvar 1) (fvar 2) (bvar 2) ⊓
      BoundedFormula.rel UnivRel.uF ![fvar 0, bvar 2]).ex
  | ⟨4, _⟩ =>
    ((baseAtom .pair (bvar 2) (bvar 3) (bvar 1) ⊓
      BoundedFormula.rel satRel ![fvar 0, bvar 2, fvar 2]) ⊓
      BoundedFormula.rel satRel ![fvar 0, bvar 3, fvar 2]).ex.ex
  | ⟨5, _⟩ =>
    (baseAtom .pair (bvar 2) (bvar 3) (bvar 1) ⊓
      (BoundedFormula.rel satRel ![fvar 0, bvar 2, fvar 2] ⊔
       BoundedFormula.rel satRel ![fvar 0, bvar 3, fvar 2])).ex.ex
  | ⟨6, _⟩ =>
    (baseAtom .cons (bvar 2) (fvar 2) (bvar 3) ⊓
      BoundedFormula.rel satRel ![fvar 0, bvar 1, bvar 3]).ex.all
  | ⟨7, _⟩ =>
    (baseAtom .cons (bvar 2) (fvar 2) (bvar 3) ⊓
      BoundedFormula.rel satRel ![fvar 0, bvar 1, bvar 3]).ex.ex
  | ⟨8, _⟩ => mkRelClause true
  | ⟨9, _⟩ => mkRelClause false

/-- Shared rule body `satBody satRel` for both `Sat_1` and `Sat_2`. -/
private def satBody (satRel : UnivRel 3) : univLang.Formula (Fin 3) :=
  hasTag (0 : Fin 10).1 (satClause satRel 0) ⊔ hasTag (1 : Fin 10).1 (satClause satRel 1) ⊔
  hasTag (2 : Fin 10).1 (satClause satRel 2) ⊔ hasTag (3 : Fin 10).1 (satClause satRel 3) ⊔
  hasTag (4 : Fin 10).1 (satClause satRel 4) ⊔ hasTag (5 : Fin 10).1 (satClause satRel 5) ⊔
  hasTag (6 : Fin 10).1 (satClause satRel 6) ⊔ hasTag (7 : Fin 10).1 (satClause satRel 7) ⊔
  hasTag (8 : Fin 10).1 (satClause satRel 8) ⊔ hasTag (9 : Fin 10).1 (satClause satRel 9)

/-- Rule body for `U_t(e, x)`: `∃ z env, zero(z) ∧ cons(x, z, env) ∧ Sat_1(e, e, env)`. -/
private def uTBody : univLang.Formula (Fin 2) :=
  ((baseAtom .zero (bvar 0) (bvar 0) (bvar 0) ⊓
    baseAtom .cons (fvar 1) (bvar 0) (bvar 1)) ⊓
    BoundedFormula.rel UnivRel.sat1 ![fvar 0, fvar 0, bvar 1]).ex.ex

/-- Rule body for `U_f(e, x)`:
`∃ z env e', zero(z) ∧ cons(x, z, env) ∧ negBody(e, e') ∧ Sat_2(e, e', env)`. -/
private def uFBody : univLang.Formula (Fin 2) :=
  (((baseAtom .zero (bvar 0) (bvar 0) (bvar 0) ⊓
    baseAtom .cons (fvar 1) (bvar 0) (bvar 1)) ⊓
    baseAtom .negBody (fvar 0) (bvar 2) (bvar 0)) ⊓
    BoundedFormula.rel UnivRel.sat2 ![fvar 0, bvar 2, bvar 1]).ex.ex.ex

/-- Rule body for `Diag(e)`:
`∃ z t x, zero(z) ∧ cons(e, z, t) ∧ pair(z, t, x) ∧ U_f(e, x)`. -/
private def diagBody : univLang.Formula (Fin 1) :=
  (((baseAtom .zero (bvar 0) (bvar 0) (bvar 0) ⊓
    baseAtom .cons (fvar 0) (bvar 0) (bvar 1)) ⊓
    baseAtom .pair (bvar 0) (bvar 1) (bvar 2)) ⊓
    BoundedFormula.rel UnivRel.uF ![fvar 0, bvar 2]).ex.ex.ex

/-- Inner GFD `⌈ U_f, Sat_2 ⌉` of `univFD`. -/
private abbrev univInnerGFD : FixpointDef univLang :=
  .mk .gfp [⟨2, UnivRel.uF, uFBody⟩, ⟨3, UnivRel.sat2, satBody .sat2⟩] []

/-- Universal depth-2 FO(FD) fixpoint definition
`univFD = ⌊ U_t, Sat_1, Diag; ⌈ U_f, Sat_2 ⌉ ⌋`. -/
private abbrev univFD : FixpointDef univLang :=
  .mk .lfp
    [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
    [univInnerGFD]

private theorem univInnerGFD_definedPreds_iff (p : RelSym univLang) :
    p ∈ univInnerGFD.definedPreds ↔ p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, UnivRel.sat2⟩ := by
  unfold univInnerGFD
  rw [FixpointDef.mem_definedPreds_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    false_and, exists_false, or_false, Rule.headSym_mk]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private theorem univInnerGFD_localPreds_iff (p : RelSym univLang) :
    p ∈ univInnerGFD.localPreds ↔ p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, UnivRel.sat2⟩ := by
  rw [FixpointDef.mem_localPreds_iff]
  unfold univInnerGFD
  simp only [FixpointDef.rules_mk, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Rule.headSym_mk]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private theorem univFD_localPreds_iff (p : RelSym univLang) :
    p ∈ univFD.localPreds ↔
      p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨3, UnivRel.sat1⟩ ∨ p = ⟨1, UnivRel.diag⟩ := by
  rw [FixpointDef.mem_localPreds_iff]
  unfold univFD
  simp only [FixpointDef.rules_mk, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Rule.headSym_mk]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl) <;> simp

private theorem univFD_definedPreds_iff (p : RelSym univLang) :
    p ∈ univFD.definedPreds ↔
      p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨3, UnivRel.sat1⟩ ∨ p = ⟨1, UnivRel.diag⟩ ∨
      p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, UnivRel.sat2⟩ := by
  unfold univFD
  rw [FixpointDef.mem_definedPreds_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    univInnerGFD_definedPreds_iff, Rule.headSym_mk]
  constructor
  · rintro ((h | h | h) | (h | h)) <;> simp [h]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

private theorem occursWithPol_satClause_false (satRel : UnivRel 3) (t : Fin 10)
    (p : RelSym univLang) :
    OccursWithPol (satClause satRel t) false p → ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩ := by
  intro h
  fin_cases t <;>
    simp only [satClause, mkRelClause, baseAtom, occursWithPol_ex, occursWithPol_all,
      occursWithPol_inf, occursWithPol_sup, occursWithPol_not, occursWithPol_bdEqual,
      occursWithPol_rel, Bool.false_eq_true, false_and, or_false, false_or] at h
  · exact occursWithPol_symDispatch true _ _ _ _ false p h
  · exact occursWithPol_symDispatch false _ _ _ _ false p h

private theorem occursWithPol_satClause_any (satRel : UnivRel 3) (t : Fin 10)
    (pol : Bool) (p : RelSym univLang) :
    OccursWithPol (satClause satRel t) pol p →
      (∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩) ∨
      p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, satRel⟩ := by
  intro h
  fin_cases t <;>
    simp only [satClause, mkRelClause, baseAtom, occursWithPol_ex, occursWithPol_all,
      occursWithPol_inf, occursWithPol_sup, occursWithPol_not, occursWithPol_bdEqual,
      occursWithPol_rel, or_false] at h
  · rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> exact Or.inl ⟨_, rfl⟩
  · rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> exact Or.inl ⟨_, rfl⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inl ⟨.lookup, rfl⟩; exact Or.inr (Or.inl rfl)]
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      [exact Or.inl ⟨.lookup, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))]
  · rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
      first | exact Or.inl ⟨.pair, rfl⟩ | exact Or.inr (Or.inr (Or.inr rfl))
  · rcases h with ⟨_, rfl⟩ | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;>
      first | exact Or.inl ⟨.pair, rfl⟩ | exact Or.inr (Or.inr (Or.inr rfl))
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      [exact Or.inl ⟨.cons, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))]
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      [exact Or.inl ⟨.cons, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))]
  · rcases h with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
      ⟨_, rfl⟩) | hb
    all_goals first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inl (occursWithPol_symDispatch true _ _ _ _ pol p hb)
  · rcases h with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
      ⟨_, rfl⟩) | hb
    all_goals first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inl (occursWithPol_symDispatch false _ _ _ _ pol p hb)

private theorem occursWithPol_satBody_false (satRel : UnivRel 3) (p : RelSym univLang) :
    OccursWithPol (satBody satRel) false p → ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩ := by
  have htag : ∀ (t : Fin 10), OccursWithPol (hasTag t.1 (satClause satRel t)) false p →
      ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩ := by
    intro t ht
    simp only [hasTag, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
      Bool.false_eq_true, false_and, or_false] at ht
    exact ht.elim (occursWithPol_isNum t.1 _ false p) (occursWithPol_satClause_false satRel t p)
  intro h
  simp only [satBody, occursWithPol_sup] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals exact htag _ h

private theorem occursWithPol_satBody_any (satRel : UnivRel 3) (pol : Bool) (p : RelSym univLang) :
    OccursWithPol (satBody satRel) pol p →
      (∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩) ∨
      p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, satRel⟩ := by
  have htag : ∀ (t : Fin 10), OccursWithPol (hasTag t.1 (satClause satRel t)) pol p →
      (∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩) ∨
      p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, satRel⟩ := by
    intro t ht
    simp only [hasTag, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel] at ht
    rcases ht with (h1 | ⟨_, rfl⟩) | h2
    · exact Or.inl (occursWithPol_isNum t.1 _ pol p h1)
    · exact Or.inl ⟨.cons, rfl⟩
    · exact occursWithPol_satClause_any satRel t pol p h2
  intro h
  simp only [satBody, occursWithPol_sup] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals exact htag _ h

/-- `univFD` is a well-formed FO(FD) fixpoint definition (Definition 2.1). -/
private theorem univFD_wellFormed : univFD.WellFormed := by
  have hnotBase : ∀ {p : RelSym univLang},
      (p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨3, UnivRel.sat1⟩ ∨ p = ⟨1, UnivRel.diag⟩ ∨
       p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, UnivRel.sat2⟩) →
      ∀ s : DiagSym, p ≠ ⟨3, UnivRel.base (.sym s)⟩ := by
    rintro p (rfl | rfl | rfl | rfl | rfl) s he <;> cases he
  have hinnerWF : univInnerGFD.WellFormed := by
    unfold univInnerGFD
    rw [FixpointDef.wellFormed_mk]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro p hp hocc
    rw [FixpointDef.occursWithPol_mk] at hocc
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      false_and, exists_false, or_false] at hocc
    have hp' : p = ⟨2, UnivRel.uT⟩ ∨ p = ⟨3, UnivRel.sat1⟩ ∨ p = ⟨1, UnivRel.diag⟩ ∨
        p = ⟨2, UnivRel.uF⟩ ∨ p = ⟨3, UnivRel.sat2⟩ := by
      rcases (univInnerGFD_definedPreds_iff p).mp hp with h | h <;> simp [h]
    rcases hocc with h1 | h2
    · simp only [uFBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
        Bool.false_eq_true, false_and, or_self] at h1
    · rcases occursWithPol_satBody_false .sat2 p h2 with ⟨s, rfl⟩
      exact hnotBase hp' s rfl
  unfold univFD
  rw [FixpointDef.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hinnerWF
  · intro p hp hocc
    have hp' := (univFD_definedPreds_iff p).mp hp
    rw [FixpointDef.occursWithPol_mk] at hocc
    rcases hocc with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [uTBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
          Bool.false_eq_true, false_and, or_self] at hpol
      · rcases occursWithPol_satBody_false .sat1 p hpol with ⟨s, rfl⟩
        exact hnotBase hp' s rfl
      · simp only [diagBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
          Bool.false_eq_true, false_and, or_self] at hpol
    · simp only [List.mem_singleton] at hd; subst hd
      unfold univInnerGFD at hpol
      rw [FixpointDef.occursWithPol_mk] at hpol
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        false_and, exists_false, or_false] at hpol
      rcases hpol with h1 | h2
      · simp only [uFBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
          Bool.false_eq_true, false_and, or_self] at h1
      · rcases occursWithPol_satBody_false .sat2 p h2 with ⟨s, rfl⟩
        exact hnotBase hp' s rfl
  · intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]
    intro p h1 h2
    have h1' := (univFD_localPreds_iff p).mp h1
    have h2' := (univInnerGFD_definedPreds_iff p).mp h2
    rcases h1' with rfl | rfl | rfl <;> rcases h2' with h | h <;> cases h
  · intro d hd p hp
    simp only [List.mem_singleton] at hd; subst hd
    rw [FixpointDef.mem_openPreds_iff] at hp
    rcases hp with ⟨hocc, hnotdef⟩
    by_cases hloc : p ∈ univFD.localPreds
    · exact Or.inr hloc
    · left
      rw [FixpointDef.mem_openPreds_iff]
      refine ⟨(FixpointDef.occursPred_mk ..).mpr
        (Or.inr ⟨univInnerGFD, List.mem_singleton_self _, hocc⟩), ?_⟩
      rw [FixpointDef.mem_definedPreds_mk]
      rintro (h1 | ⟨d', hd', h2⟩)
      · exact hloc ((FixpointDef.mem_localPreds_iff ..).mpr h1)
      · simp only [List.mem_singleton] at hd'; subst hd'; exact hnotdef h2

private theorem univFD_openPreds_subset (p : RelSym univLang) (hp : p ∈ univFD.openPreds) :
    ∃ q : RelSym diagLang, (⟨q.1, univEmb.onRelation q.2⟩ : RelSym univLang) = p := by
  rw [FixpointDef.mem_openPreds_iff] at hp
  rcases hp with ⟨hocc, hnotdef⟩
  have hnotDef' : p ≠ ⟨2, UnivRel.uT⟩ ∧ p ≠ ⟨3, UnivRel.sat1⟩ ∧ p ≠ ⟨1, UnivRel.diag⟩ ∧
      p ≠ ⟨2, UnivRel.uF⟩ ∧ p ≠ ⟨3, UnivRel.sat2⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact hnotdef ((univFD_definedPreds_iff p).mpr (by simp [h]))
  have hFromSat : ∀ (satRel : UnivRel 3), p ≠ ⟨3, satRel⟩ → OccursRel (satBody satRel) p →
      ∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩ := by
    intro satRel hne hrel
    rw [occursRel_iff] at hrel
    rcases hrel with h1 | h2
    · rcases occursWithPol_satBody_any satRel true p h1 with ⟨s, hs⟩ | h | h | h
      · exact ⟨s, hs⟩
      · exact False.elim (hnotDef'.1 h)
      · exact False.elim (hnotDef'.2.2.2.1 h)
      · exact False.elim (hne h)
    · exact occursWithPol_satBody_false satRel p h2
  unfold univFD at hocc
  rw [FixpointDef.occursPred_mk] at hocc
  rcases hocc with ⟨r, hr, rfl | hrel⟩ | ⟨d, hd, hocc⟩
  · exact False.elim (hnotdef ((FixpointDef.mem_definedPreds_mk ..).mpr (Or.inl ⟨r, hr, rfl⟩)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [occursRel_iff] at hrel
      simp only [uTBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
        Bool.false_eq_true, false_and, or_false, true_and] at hrel
      rcases hrel with (rfl | rfl) | rfl
      · exact ⟨⟨3, .sym .zero⟩, rfl⟩
      · exact ⟨⟨3, .sym .cons⟩, rfl⟩
      · exact False.elim (hnotDef'.2.1 rfl)
    · rcases hFromSat .sat1 hnotDef'.2.1 hrel with ⟨s, rfl⟩
      exact ⟨⟨3, .sym s⟩, rfl⟩
    · rw [occursRel_iff] at hrel
      simp only [diagBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
        Bool.false_eq_true, false_and, or_false, true_and] at hrel
      rcases hrel with ((rfl | rfl) | rfl) | rfl
      · exact ⟨⟨3, .sym .zero⟩, rfl⟩
      · exact ⟨⟨3, .sym .cons⟩, rfl⟩
      · exact ⟨⟨3, .sym .pair⟩, rfl⟩
      · exact False.elim (hnotDef'.2.2.2.1 rfl)
  · simp only [List.mem_singleton] at hd; subst hd
    unfold univInnerGFD at hocc
    rw [FixpointDef.occursPred_mk] at hocc
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hocc
    rcases hocc with ⟨r, hr, rfl | hrel⟩
    · exact False.elim (hnotdef (FixpointDef.subdef_definedPreds_subset
        (List.mem_singleton_self _)
        ((FixpointDef.mem_definedPreds_mk ..).mpr (Or.inl ⟨r, hr, rfl⟩))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [occursRel_iff] at hrel
        simp only [uFBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
          Bool.false_eq_true, false_and, or_false, true_and] at hrel
        rcases hrel with ((rfl | rfl) | rfl) | rfl
        · exact ⟨⟨3, .sym .zero⟩, rfl⟩
        · exact ⟨⟨3, .sym .cons⟩, rfl⟩
        · exact ⟨⟨3, .sym .negBody⟩, rfl⟩
        · exact False.elim (hnotDef'.2.2.2.2 rfl)
      · rcases hFromSat .sat2 hnotDef'.2.2.2.2 hrel with ⟨s, rfl⟩
        exact ⟨⟨3, .sym s⟩, rfl⟩

/-! ### Exact Semantics of `satBody`, `univInnerGFD`, and `univFD` -/

private theorem realize_symDispatch {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (pos : Bool) {n : ℕ}
    (r a b c : univLang.Term (Fin 3 ⊕ Fin n)) (v : Fin 3 → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize univLang ℕ I (Fin 3) n (symDispatch pos r a b c) v xs ↔
      ∃ s : DiagSym,
        @Term.realize univLang ℕ I _ (Sum.elim v xs) r = s.toNat ∧
        (if pos then
          diagRel s (@Term.realize univLang ℕ I _ (Sum.elim v xs) a)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) b)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) c)
         else
          ¬ diagRel s (@Term.realize univLang ℕ I _ (Sum.elim v xs) a)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) b)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) c)) := by
  have hmk : ∀ s : DiagSym,
      @BoundedFormula.Realize univLang ℕ I (Fin 3) n
        (isNum s.toNat r ⊓ (if pos then baseAtom s a b c else ∼ (baseAtom s a b c))) v xs ↔
      @Term.realize univLang ℕ I _ (Sum.elim v xs) r = s.toNat ∧
        (if pos then
          diagRel s (@Term.realize univLang ℕ I _ (Sum.elim v xs) a)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) b)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) c)
         else
          ¬ diagRel s (@Term.realize univLang ℕ I _ (Sum.elim v xs) a)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) b)
            (@Term.realize univLang ℕ I _ (Sum.elim v xs) c)) := by
    intro s
    rw [BoundedFormula.realize_inf, realize_isNum hred]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not, realize_baseAtom hred]
    · simp only [↓reduceIte, realize_baseAtom hred]
  simp only [symDispatch, BoundedFormula.realize_sup, hmk]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    all_goals exact ⟨_, h⟩
  · rintro ⟨s, hs⟩
    cases s
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
    · exact Or.inl (Or.inl (Or.inr hs))
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs

/-- On any node `encNode k p` with `hk : k < 10`, `satBody satRel` dispatches uniquely to
`satClause satRel ⟨k, hk⟩`. -/
private theorem realize_satBody_encNode {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (satRel : UnivRel 3)
    (e k : ℕ) (hk : k < 10) (p env : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 3) (satBody satRel) ![e, encNode k p, env] ↔
      @BoundedFormula.Realize univLang ℕ I (Fin 3) 2 (satClause satRel ⟨k, hk⟩)
        ![e, encNode k p, env] ![k, p] := by
  have hfin : ∀ (t : Fin 10),
      @Formula.Realize univLang ℕ I (Fin 3) (satBody satRel) ![e, encNode t.1 p, env] ↔
        @BoundedFormula.Realize univLang ℕ I (Fin 3) 2 (satClause satRel t)
          ![e, encNode t.1 p, env] ![t.1, p] := by
    intro t
    have htag : ∀ (j : Fin 10),
        @BoundedFormula.Realize univLang ℕ I (Fin 3) 0 (hasTag j.1 (satClause satRel j))
          ![e, encNode t.1 p, env] Fin.elim0 ↔
        (j = t ∧ @BoundedFormula.Realize univLang ℕ I (Fin 3) 2 (satClause satRel j)
          ![e, encNode t.1 p, env] ![j.1, p]) := by
      intro j
      change @Formula.Realize univLang ℕ I (Fin 3) (hasTag j.1 (satClause satRel j))
        ![e, encNode t.1 p, env] ↔ _
      rw [realize_hasTag hred]
      constructor
      · rintro ⟨p', heq, hb⟩
        rcases encNode_inj heq with ⟨htj, hpp⟩
        subst hpp
        exact ⟨Fin.ext htj.symm, hb⟩
      · rintro ⟨rfl, hb⟩
        exact ⟨p, rfl, hb⟩
    change @BoundedFormula.Realize univLang ℕ I (Fin 3) 0 (satBody satRel)
      ![e, encNode t.1 p, env] Fin.elim0 ↔ _
    simp only [satBody, BoundedFormula.realize_sup, htag]
    fin_cases t <;> simp
  exact hfin ⟨k, hk⟩

private theorem realize_relClause {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (pos : Bool)
    (e t env : ℕ) (s : DiagSym) (i j k : ℕ) :
    @BoundedFormula.Realize univLang ℕ I (Fin 3) 2 (mkRelClause pos)
      ![e, encNode t (Nat.pair s.toNat (Nat.pair i (Nat.pair j k))), env]
      ![t, Nat.pair s.toNat (Nat.pair i (Nat.pair j k))] ↔
    (if pos then diagRel s (envGet i env) (envGet j env) (envGet k env)
     else ¬ diagRel s (envGet i env) (envGet j env) (envGet k env)) := by
  simp only [mkRelClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_symDispatch hred pos, realize_baseAtom hred, diagRel_pair, diagRel_lookup,
    bvar, fvar, Term.realize, Sum.elim_inr, Sum.elim_inl]
  change (∃ r' q1 i' q2 j' k' a b c,
    ((((((Nat.pair s.toNat (Nat.pair i (Nat.pair j k)) = Nat.pair r' q1 ∧
      q1 = Nat.pair i' q2) ∧ q2 = Nat.pair j' k') ∧
      a = envGet i' env) ∧ b = envGet j' env) ∧ c = envGet k' env) ∧
      ∃ s', r' = s'.toNat ∧ (if pos then diagRel s' a b c else ¬ diagRel s' a b c))) ↔ _
  constructor
  · rintro ⟨r', q1, i', q2, j', k', a, b, c,
      ⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hl1⟩, hl2⟩, hl3⟩, ⟨s', hs', hrel⟩⟩
    rcases pair_inj hp1 with ⟨hr', hq1⟩
    rw [← hq1] at hp2; rcases pair_inj hp2 with ⟨rfl, hq2⟩
    rw [← hq2] at hp3; rcases pair_inj hp3 with ⟨rfl, rfl⟩
    have hs'' : s = s' := DiagSym.toNat_injective (hr'.trans hs')
    subst hs''
    rw [hl1, hl2, hl3] at hrel
    exact hrel
  · intro hrel
    exact ⟨s.toNat, Nat.pair i (Nat.pair j k), i, Nat.pair j k, j, k,
      envGet i env, envGet j env, envGet k env, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      ⟨s, rfl, hrel⟩⟩

/-- Exact one-step semantics of `satBody satRel` on any valid `NNF` code `encodeNNF φ`. -/
private theorem realize_satBody_encodeNNF {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (satRel : UnivRel 3)
    (e : ℕ) (φ : NNF) (env : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 3) (satBody satRel) ![e, encodeNNF φ, env] ↔
      match φ with
      | .eqVar i j => envGet i env = envGet j env
      | .neqVar i j => envGet i env ≠ envGet j env
      | .posP i => I.RelMap UnivRel.uT ![e, envGet i env]
      | .negP i => I.RelMap UnivRel.uF ![e, envGet i env]
      | .conj φ₁ φ₂ =>
        I.RelMap satRel ![e, encodeNNF φ₁, env] ∧ I.RelMap satRel ![e, encodeNNF φ₂, env]
      | .disj φ₁ φ₂ =>
        I.RelMap satRel ![e, encodeNNF φ₁, env] ∨ I.RelMap satRel ![e, encodeNNF φ₂, env]
      | .all φ₁ => ∀ a, I.RelMap satRel ![e, encodeNNF φ₁, Nat.pair a env + 1]
      | .ex φ₁ => ∃ a, I.RelMap satRel ![e, encodeNNF φ₁, Nat.pair a env + 1]
      | .relPos s i j k => diagRel s (envGet i env) (envGet j env) (envGet k env)
      | .relNeg s i j k => ¬ diagRel s (envGet i env) (envGet j env) (envGet k env) := by
  cases φ with
  | eqVar i j =>
    rw [encodeNNF_eqVar, realize_satBody_encNode hred satRel e 0 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_baseAtom hred, diagRel_pair, diagRel_lookup, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ i' j' a, (Nat.pair i j = Nat.pair i' j' ∧ a = envGet i' env) ∧ a = envGet j' env) ↔ _
    constructor
    · rintro ⟨i', j', a, ⟨hp', hl1⟩, hl2⟩
      rcases pair_inj hp' with ⟨rfl, rfl⟩; exact hl1.symm.trans hl2
    · intro heq; exact ⟨i, j, envGet i env, ⟨rfl, rfl⟩, heq⟩
  | neqVar i j =>
    rw [encodeNNF_neqVar, realize_satBody_encNode hred satRel e 1 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_baseAtom hred, diagRel_pair, diagRel_lookup, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ i' j' a b, ((Nat.pair i j = Nat.pair i' j' ∧ a = envGet i' env) ∧
      b = envGet j' env) ∧ a ≠ b) ↔ _
    constructor
    · rintro ⟨i', j', a, b, ⟨⟨hp', hl1⟩, hl2⟩, hne⟩
      rcases pair_inj hp' with ⟨rfl, rfl⟩; rw [← hl1, ← hl2]; exact hne
    · intro hne; exact ⟨i, j, envGet i env, envGet j env, ⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
  | posP i =>
    rw [encodeNNF_posP, realize_satBody_encNode hred satRel e 2 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_baseAtom hred, realize_rel2, diagRel_lookup, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ a, a = envGet i env ∧ I.RelMap UnivRel.uT ![e, a]) ↔ _
    exact ⟨fun ⟨a, hl, hu⟩ ↦ hl ▸ hu, fun hu ↦ ⟨envGet i env, rfl, hu⟩⟩
  | negP i =>
    rw [encodeNNF_negP, realize_satBody_encNode hred satRel e 3 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_baseAtom hred, realize_rel2, diagRel_lookup, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ a, a = envGet i env ∧ I.RelMap UnivRel.uF ![e, a]) ↔ _
    exact ⟨fun ⟨a, hl, hu⟩ ↦ hl ▸ hu, fun hu ↦ ⟨envGet i env, rfl, hu⟩⟩
  | conj φ₁ φ₂ =>
    rw [encodeNNF_conj, realize_satBody_encNode hred satRel e 4 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_baseAtom hred, realize_rel3, diagRel_pair, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ c₁ c₂, (Nat.pair (encodeNNF φ₁) (encodeNNF φ₂) = Nat.pair c₁ c₂ ∧
      I.RelMap satRel ![e, c₁, env]) ∧ I.RelMap satRel ![e, c₂, env]) ↔ _
    constructor
    · rintro ⟨c₁, c₂, ⟨hp', hs1⟩, hs2⟩
      rcases pair_inj hp' with ⟨rfl, rfl⟩; exact ⟨hs1, hs2⟩
    · rintro ⟨hs1, hs2⟩; exact ⟨encodeNNF φ₁, encodeNNF φ₂, ⟨rfl, hs1⟩, hs2⟩
  | disj φ₁ φ₂ =>
    rw [encodeNNF_disj, realize_satBody_encNode hred satRel e 5 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, realize_baseAtom hred, realize_rel3, diagRel_pair,
      bvar, fvar, Term.realize, Sum.elim_inr, Sum.elim_inl]
    change (∃ c₁ c₂, Nat.pair (encodeNNF φ₁) (encodeNNF φ₂) = Nat.pair c₁ c₂ ∧
      (I.RelMap satRel ![e, c₁, env] ∨ I.RelMap satRel ![e, c₂, env])) ↔ _
    constructor
    · rintro ⟨c₁, c₂, hp', hs⟩
      rcases pair_inj hp' with ⟨rfl, rfl⟩; exact hs
    · intro hdisj; exact ⟨encodeNNF φ₁, encodeNNF φ₂, rfl, hdisj⟩
  | all φ₁ =>
    rw [encodeNNF_all, realize_satBody_encNode hred satRel e 6 (by decide)]
    simp only [satClause, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_baseAtom hred, realize_rel3, diagRel_cons,
      bvar, fvar, Term.realize, Sum.elim_inr, Sum.elim_inl]
    change (∀ a, ∃ env', env' = Nat.pair a env + 1 ∧ I.RelMap satRel ![e, encodeNNF φ₁, env']) ↔ _
    exact ⟨fun h a ↦ by rcases h a with ⟨env', he, hs⟩; exact he ▸ hs,
           fun h a ↦ ⟨Nat.pair a env + 1, rfl, h a⟩⟩
  | ex φ₁ =>
    rw [encodeNNF_ex, realize_satBody_encNode hred satRel e 7 (by decide)]
    simp only [satClause, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_baseAtom hred, realize_rel3, diagRel_cons, bvar, fvar, Term.realize,
      Sum.elim_inr, Sum.elim_inl]
    change (∃ a env', env' = Nat.pair a env + 1 ∧ I.RelMap satRel ![e, encodeNNF φ₁, env']) ↔ _
    exact ⟨fun ⟨a, env', he, hs⟩ ↦ ⟨a, he ▸ hs⟩,
           fun ⟨a, hs⟩ ↦ ⟨a, Nat.pair a env + 1, rfl, hs⟩⟩
  | relPos s i j k =>
    rw [encodeNNF_relPos, realize_satBody_encNode hred satRel e 8 (by decide)]
    simpa [satClause] using realize_relClause hred true e 8 env s i j k
  | relNeg s i j k =>
    rw [encodeNNF_relNeg, realize_satBody_encNode hred satRel e 9 (by decide)]
    simpa [satClause] using realize_relClause hred false e 9 env s i j k

/-- Any structure `I` where `satRel` is a fixpoint of `satBody satRel` satisfies
`I.RelMap satRel ![e, encodeNNF φ, env] ↔ evalNNF (uT e) (uF e) φ env` for all `φ : NNF`. -/
private theorem sat_fixpoint_eq_evalNNF {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (satRel : UnivRel 3)
    (hfix : ∀ (e c env : ℕ), I.RelMap satRel ![e, c, env] ↔
      @Formula.Realize univLang ℕ I (Fin 3) (satBody satRel) ![e, c, env])
    (e : ℕ) :
    ∀ (φ : NNF) (env : ℕ),
      I.RelMap satRel ![e, encodeNNF φ, env] ↔
        evalNNF (fun x ↦ I.RelMap UnivRel.uT ![e, x])
          (fun x ↦ I.RelMap UnivRel.uF ![e, x]) φ env := by
  intro φ
  induction φ with
  | eqVar i j => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_eqVar]
  | neqVar i j => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_neqVar]
  | posP i => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_posP]
  | negP i => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_negP]
  | conj φ₁ φ₂ ih₁ ih₂ =>
    intro env; rw [hfix, realize_satBody_encodeNNF hred]; dsimp only; rw [ih₁, ih₂, evalNNF_conj]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    intro env; rw [hfix, realize_satBody_encodeNNF hred]; dsimp only; rw [ih₁, ih₂, evalNNF_disj]
  | all φ₁ ih =>
    intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_all]
    exact forall_congr' (fun a ↦ ih _)
  | ex φ₁ ih =>
    intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_ex]
    exact exists_congr (fun a ↦ ih _)
  | relPos s i j k => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_relPos]
  | relNeg s i j k => intro env; rw [hfix, realize_satBody_encodeNNF hred, evalNNF_relNeg]

private theorem realize_uTBody {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (e x : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 2) uTBody ![e, x] ↔
      I.RelMap UnivRel.sat1 ![e, e, Nat.pair x 0 + 1] := by
  change @BoundedFormula.Realize univLang ℕ I (Fin 2) 0 uTBody ![e, x] Fin.elim0 ↔ _
  simp only [uTBody, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_baseAtom hred, realize_rel3, diagRel_zero, diagRel_cons, bvar, fvar, Term.realize,
    Sum.elim_inr, Sum.elim_inl]
  change (∃ z env, (z = 0 ∧ env = Nat.pair x z + 1) ∧ I.RelMap UnivRel.sat1 ![e, e, env]) ↔ _
  exact ⟨fun ⟨z, env, ⟨hz, hc⟩, hs⟩ ↦ by subst hz; subst hc; exact hs,
         fun hs ↦ ⟨0, Nat.pair x 0 + 1, ⟨rfl, rfl⟩, hs⟩⟩

private theorem realize_uFBody {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (e x : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 2) uFBody ![e, x] ↔
      I.RelMap UnivRel.sat2 ![e, negCode e, Nat.pair x 0 + 1] := by
  change @BoundedFormula.Realize univLang ℕ I (Fin 2) 0 uFBody ![e, x] Fin.elim0 ↔ _
  simp only [uFBody, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_baseAtom hred, realize_rel3, diagRel_zero, diagRel_cons, diagRel_negBody,
    bvar, fvar, Term.realize, Sum.elim_inr, Sum.elim_inl]
  change (∃ z env e', ((z = 0 ∧ env = Nat.pair x z + 1) ∧ e' = negCode e) ∧
    I.RelMap UnivRel.sat2 ![e, e', env]) ↔ _
  exact ⟨fun ⟨z, env, e', ⟨⟨hz, hc⟩, hn⟩, hs⟩ ↦ by subst hz; subst hc; subst hn; exact hs,
         fun hs ↦ ⟨0, Nat.pair x 0 + 1, negCode e, ⟨⟨rfl, rfl⟩, rfl⟩, hs⟩⟩

private theorem realize_diagBody {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (e : ℕ) :
    @Formula.Realize univLang ℕ I (Fin 1) diagBody ![e] ↔
      I.RelMap UnivRel.uF ![e, Nat.pair 0 (Nat.pair e 0 + 1)] := by
  change @BoundedFormula.Realize univLang ℕ I (Fin 1) 0 diagBody ![e] Fin.elim0 ↔ _
  simp only [diagBody, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_baseAtom hred, realize_rel2, diagRel_zero, diagRel_cons, diagRel_pair,
    bvar, fvar, Term.realize, Sum.elim_inr, Sum.elim_inl]
  change (∃ z t x, ((z = 0 ∧ t = Nat.pair e z + 1) ∧ x = Nat.pair z t) ∧
    I.RelMap UnivRel.uF ![e, x]) ↔ _
  exact ⟨fun ⟨z, t, x, ⟨⟨hz, hc⟩, hp⟩, hu⟩ ↦ by subst hz; subst hc; subst hp; exact hu,
         fun hu ↦ ⟨0, Nat.pair e 0 + 1, Nat.pair 0 (Nat.pair e 0 + 1), ⟨⟨rfl, rfl⟩, rfl⟩, hu⟩⟩

/-- Exact semantics of `univInnerGFD`: given any `univLang`-structure `I` expanding `diagStruct`,
`fdVal univInnerGFD I` evaluates `uF (encodeNNF ψ) x ↔ ¬ nnfStable ψ (uT^I (encodeNNF ψ)) x`. -/
private theorem univInnerGFD_val_uF {I : univLang.Structure ℕ}
    (hred : reductStructure univEmb I = diagStruct) (ψ : NNF) (x : ℕ) :
    FixpointDef.fdVal univInnerGFD I
      ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![encodeNNF ψ, x] ↔
      ¬ nnfStable ψ (fun a ↦ I.RelMap UnivRel.uT ![encodeNNF ψ, a]) x := by
  classical
  have hWF : univInnerGFD.WellFormed :=
    ((FixpointDef.wellFormed_mk ..).mp univFD_wellFormed).1 univInnerGFD (List.mem_singleton_self _)
  let puF : univInnerGFD.definedPreds :=
    ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩
  let psat2 : univInnerGFD.definedPreds :=
    ⟨⟨3, UnivRel.sat2⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inr rfl)⟩
  let Kstar := FixpointDef.fdVal univInnerGFD I
  let Istar := overrideStructure I Kstar
  have hredStar : reductStructure univEmb Istar = diagStruct := by
    rw [← hred]
    apply structure_ext
    · intro _ f _; exact nomatch f
    · intro n R xs
      rw [reductStructure_relMap, reductStructure_relMap]
      have hnot : (⟨n, UnivRel.base R⟩ : RelSym univLang) ∉ univInnerGFD.definedPreds := by
        rw [univInnerGFD_definedPreds_iff]; rintro (h | h) <;> cases h
      exact iff_of_eq (overrideStructure_relMap_of_not_mem I Kstar hnot xs)
  have huTEq : ∀ e a, Istar.RelMap UnivRel.uT ![e, a] ↔ I.RelMap UnivRel.uT ![e, a] := by
    intro e a
    have hnot : (⟨2, UnivRel.uT⟩ : RelSym univLang) ∉ univInnerGFD.definedPreds := by
      rw [univInnerGFD_definedPreds_iff]; rintro (h | h) <;> cases h
    exact iff_of_eq (overrideStructure_relMap_of_not_mem I Kstar hnot _)
  have hModStar : univInnerGFD.Models Istar :=
    FixpointDef.models_override_fdVal univInnerGFD hWF I
  have hCompSat : ∀ e c env, Istar.RelMap UnivRel.sat2 ![e, c, env] ↔
      @Formula.Realize univLang ℕ Istar (Fin 3) (satBody .sat2) ![e, c, env] := by
    intro e c env
    have hc := FixpointDef.models_imp_local_completion (k := .gfp) hWF hModStar
      (p := ⟨3, UnivRel.sat2⟩) ((univInnerGFD_localPreds_iff _).mpr (Or.inr rfl)) ![e, c, env]
    rw [hc, FixpointDef.evalRuleList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl, hlen, _, hbd⟩
      · cases hlen
      · exact hbd
    · intro hbd; exact ⟨_, Or.inr rfl, rfl, rfl, hbd⟩
  have hCompUF : ∀ e a, Istar.RelMap UnivRel.uF ![e, a] ↔
      Istar.RelMap UnivRel.sat2 ![e, negCode e, Nat.pair a 0 + 1] := by
    intro e a
    have hc := FixpointDef.models_imp_local_completion (k := .gfp) hWF hModStar
      (p := ⟨2, UnivRel.uF⟩) ((univInnerGFD_localPreds_iff _).mpr (Or.inl rfl)) ![e, a]
    rw [hc, FixpointDef.evalRuleList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl, hlen, _, hbd⟩
      · exact (realize_uFBody hredStar e a).mp hbd
      · cases hlen
    · intro hs; exact ⟨_, Or.inl rfl, rfl, rfl, (realize_uFBody hredStar e a).mpr hs⟩
  have hKstarUF : ∀ e a, Kstar puF ![e, a] ↔ Istar.RelMap UnivRel.uF ![e, a] := fun e a ↦
    (iff_of_eq (overrideStructure_relMap_of_mem I Kstar puF.2 ![e, a])).symm
  constructor
  · intro hK hStab
    have hle : nnfStable ψ (fun a ↦ I.RelMap UnivRel.uT ![encodeNNF ψ, a]) ≤
        fun a ↦ ¬ Istar.RelMap UnivRel.uF ![encodeNNF ψ, a] := by
      rw [nnfStable_eq_lfp]
      apply OrderHom.lfp_le
      intro a ha hUF
      rw [nnfPsiHom_apply] at ha
      have h1 := (hCompUF (encodeNNF ψ) a).mp hUF
      rw [negCode_encodeNNF, sat_fixpoint_eq_evalNNF hredStar .sat2 hCompSat] at h1
      have h2 : evalNNF (fun b ↦ I.RelMap UnivRel.uT ![encodeNNF ψ, b])
          (fun b ↦ Istar.RelMap UnivRel.uF ![encodeNNF ψ, b]) ψ.neg (Nat.pair a 0 + 1) :=
        evalNNF_mono (fun b hb ↦ (huTEq _ b).mp hb) (le_refl _) ψ.neg _ h1
      have h3 := (not_evalNNF_iff (fun b ↦ ¬ Istar.RelMap UnivRel.uF ![encodeNNF ψ, b])
        (fun b ↦ ¬ I.RelMap UnivRel.uT ![encodeNNF ψ, b]) ψ (Nat.pair a 0 + 1)).mpr
        (by simpa only [Classical.not_not] using h2)
      exact h3 ha
    exact hle x hStab ((hKstarUF (encodeNNF ψ) x).mp hK)
  · intro hNotStab
    let Kcand : RelAssignment univLang ℕ univInnerGFD.definedPreds := fun q xs ↦
      match q with
      | ⟨⟨2, UnivRel.uF⟩, _⟩ =>
        ∃ ψ₀ : NNF, encodeNNF ψ₀ = xs 0 ∧
          ¬ nnfStable ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a]) (xs 1)
      | ⟨⟨3, UnivRel.sat2⟩, _⟩ =>
        ∃ φ₀ : NNF, encodeNNF φ₀ = xs 1 ∧
          evalNNF (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a])
            (fun a ↦ ∃ ψ₀ : NNF, encodeNNF ψ₀ = xs 0 ∧
              ¬ nnfStable ψ₀ (fun b ↦ I.RelMap UnivRel.uT ![xs 0, b]) a)
            φ₀ (xs 2)
      | ⟨⟨_, _⟩, _⟩ => False
    have hKle : Kcand ≤ Kstar := by
      change Kcand ≤ FixpointDef.fdVal univInnerGFD I
      rw [FixpointDef.fdVal_eq_gfp univInnerGFD hWF I rfl]
      apply OrderHom.le_gfp
      intro q xs hq
      rw [FixpointDef.fdOp_apply]
      have hloc : q.1 ∈ univInnerGFD.localPreds :=
        (univInnerGFD_localPreds_iff _).mpr ((univInnerGFD_definedPreds_iff _).mp q.2)
      have hloc' : q.1 ∈ (FixpointDef.mk .gfp
          [⟨2, UnivRel.uF, uFBody⟩, ⟨3, UnivRel.sat2, satBody .sat2⟩] []).localPreds := hloc
      change FixpointDef.fdOpFun (FixpointDef.mk .gfp
        [⟨2, UnivRel.uF, uFBody⟩, ⟨3, UnivRel.sat2, satBody .sat2⟩] []) I Kcand q xs
      rw [FixpointDef.fdOpFun_local I Kcand q hloc' xs, FixpointDef.evalRuleList_iff]
      let Jstr : univLang.Structure ℕ :=
        withRelValuation I
          (overrideRelValuation
            (FixpointDef.applySubdefsVal [] (toRelValuation I)
              (overrideStructure I
                (restrictAssign (FixpointDef.localPreds_subset_definedPreds univInnerGFD) Kcand)))
            (restrictAssign (FixpointDef.localPreds_subset_definedPreds univInnerGFD) Kcand))
      have hJred : reductStructure univEmb Jstr = diagStruct := by
        rw [← hred]
        apply structure_ext
        · intro _ f _; exact nomatch f
        · intro n R ys
          rw [reductStructure_relMap, reductStructure_relMap, withRelValuation_relMap]
          have hnot : (⟨n, UnivRel.base R⟩ : RelSym univLang) ∉ univInnerGFD.localPreds := by
            rw [univInnerGFD_localPreds_iff]; rintro (h | h) <;> cases h
          rw [overrideRelValuation_of_not_mem _ _ hnot, FixpointDef.applySubdefsVal_nil]; rfl
      have hJuT : ∀ e a, Jstr.RelMap UnivRel.uT ![e, a] ↔ I.RelMap UnivRel.uT ![e, a] := by
        intro e a
        have hnot : (⟨2, UnivRel.uT⟩ : RelSym univLang) ∉ univInnerGFD.localPreds := by
          rw [univInnerGFD_localPreds_iff]; rintro (h | h) <;> cases h
        rw [withRelValuation_relMap, overrideRelValuation_of_not_mem _ _ hnot,
          FixpointDef.applySubdefsVal_nil]; rfl
      have hJuF : ∀ e a, Jstr.RelMap UnivRel.uF ![e, a] ↔ Kcand puF ![e, a] := by
        intro e a
        rw [withRelValuation_relMap,
          overrideRelValuation_of_mem _ _ ((univInnerGFD_localPreds_iff _).mpr (Or.inl rfl))]; rfl
      have hJsat : ∀ e c env, Jstr.RelMap UnivRel.sat2 ![e, c, env] ↔ Kcand psat2 ![e, c, env] := by
        intro e c env
        rw [withRelValuation_relMap,
          overrideRelValuation_of_mem _ _ ((univInnerGFD_localPreds_iff _).mpr (Or.inr rfl))]; rfl
      rcases q with ⟨⟨n, R⟩, hRq⟩
      rcases (univInnerGFD_definedPreds_iff _).mp hRq with hEq | hEq
      · cases hEq
        refine ⟨⟨2, UnivRel.uF, uFBody⟩, by simp, rfl, rfl, ?_⟩
        have hvec : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
        rw [hvec]
        change @Formula.Realize univLang ℕ Jstr (Fin 2) uFBody ![xs 0, xs 1]
        rw [realize_uFBody hJred, hJsat]
        rcases hq with ⟨ψ₀, hψ₀, hns⟩
        refine ⟨ψ₀.neg, by rw [← hψ₀, negCode_encodeNNF]; rfl, ?_⟩
        have hfix : nnfPsiHom ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a])
            (nnfStable ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a])) =
            nnfStable ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a]) := by
          rw [nnfStable_eq_lfp]; exact (nnfPsiHom ψ₀ _).map_lfp
        have hnotPsi : ¬ evalNNF (nnfStable ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a]))
            (fun a ↦ ¬ I.RelMap UnivRel.uT ![xs 0, a]) ψ₀ (Nat.pair (xs 1) 0 + 1) := by
          intro hp; exact hns (hfix ▸ (nnfPsiHom_apply ..).mpr hp)
        have hdual := (not_evalNNF_iff (nnfStable ψ₀ (fun a ↦ I.RelMap UnivRel.uT ![xs 0, a]))
          (fun a ↦ ¬ I.RelMap UnivRel.uT ![xs 0, a]) ψ₀ (Nat.pair (xs 1) 0 + 1)).mp hnotPsi
        exact evalNNF_mono (fun a ha ↦ Classical.not_not.mp ha) (fun a ha ↦ ⟨ψ₀, hψ₀, ha⟩)
          ψ₀.neg _ hdual
      · cases hEq
        refine ⟨⟨3, UnivRel.sat2, satBody .sat2⟩, by simp, rfl, rfl, ?_⟩
        have hvec : xs = ![xs 0, xs 1, xs 2] := by funext i; fin_cases i <;> rfl
        rw [hvec]
        rcases hq with ⟨φ₀, hφ₀, hev⟩
        rw [← hφ₀]
        change @Formula.Realize univLang ℕ Jstr (Fin 3) (satBody .sat2)
          ![xs 0, encodeNNF φ₀, xs 2]
        rw [realize_satBody_encodeNNF hJred]
        cases φ₀ with
        | eqVar i j => exact (evalNNF_eqVar ..).mp hev
        | neqVar i j => exact (evalNNF_neqVar ..).mp hev
        | posP i => dsimp only; rw [hJuT]; exact (evalNNF_posP ..).mp hev
        | negP i => dsimp only; rw [hJuF]; exact (evalNNF_negP ..).mp hev
        | conj φ₁ φ₂ =>
          dsimp only; rw [hJsat, hJsat]
          rcases (evalNNF_conj ..).mp hev with ⟨h1, h2⟩
          exact ⟨⟨φ₁, rfl, h1⟩, ⟨φ₂, rfl, h2⟩⟩
        | disj φ₁ φ₂ =>
          dsimp only; rw [hJsat, hJsat]
          exact ((evalNNF_disj ..).mp hev).imp (fun h ↦ ⟨φ₁, rfl, h⟩) (fun h ↦ ⟨φ₂, rfl, h⟩)
        | all φ₁ =>
          dsimp only; intro a; rw [hJsat]; exact ⟨φ₁, rfl, (evalNNF_all ..).mp hev a⟩
        | ex φ₁ =>
          dsimp only; rcases (evalNNF_ex ..).mp hev with ⟨a, ha⟩
          exact ⟨a, by rw [hJsat]; exact ⟨φ₁, rfl, ha⟩⟩
        | relPos s i j k => exact (evalNNF_relPos ..).mp hev
        | relNeg s i j k => exact (evalNNF_relNeg ..).mp hev
    exact hKle puF ![encodeNNF ψ, x] ⟨ψ, rfl, hNotStab⟩

/-- First half of the Corollary 3.6 separation: `diagRelation` is FD-definable on
`(ℕ, diagStruct)` via the single depth-2 fixpoint definition `univFD`. -/
theorem diagRelation_fdDefinable : FDDefinable diagStruct diagRelation := by
  classical
  let I0 : univLang.Structure ℕ :=
    { funMap := fun f _ ↦ nomatch f
      RelMap := fun R xs ↦
        match R with
        | .base R₀ => diagStruct.RelMap R₀ xs
        | _ => False }
  let Jstar := FixpointDef.fdVal univFD I0
  let Istar := overrideStructure I0 Jstar
  have hMod : univFD.Models Istar := FixpointDef.models_override_fdVal univFD univFD_wellFormed I0
  have hred : reductStructure univEmb Istar = diagStruct := by
    apply structure_ext
    · intro _ f _; exact nomatch f
    · intro n R xs
      rw [reductStructure_relMap]
      have hnot : (⟨n, UnivRel.base R⟩ : RelSym univLang) ∉ univFD.definedPreds := by
        rw [univFD_definedPreds_iff]; rintro (h | h | h | h | h) <;> cases h
      rw [overrideStructure_relMap_of_not_mem I0 Jstar hnot]; rfl
  have hCompSat1 : ∀ e c env, Istar.RelMap UnivRel.sat1 ![e, c, env] ↔
      @Formula.Realize univLang ℕ Istar (Fin 3) (satBody .sat1) ![e, c, env] := by
    intro e c env
    have hc := FixpointDef.models_imp_local_completion (k := .lfp) univFD_wellFormed hMod
      (p := ⟨3, UnivRel.sat1⟩) ((univFD_localPreds_iff _).mpr (Or.inr (Or.inl rfl))) ![e, c, env]
    rw [hc, FixpointDef.evalRuleList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
      · cases hlen
      · exact hbd
      · cases hlen
    · intro hbd; exact ⟨_, Or.inr (Or.inl rfl), rfl, rfl, hbd⟩
  have hCompUT : ∀ e x, Istar.RelMap UnivRel.uT ![e, x] ↔
      Istar.RelMap UnivRel.sat1 ![e, e, Nat.pair x 0 + 1] := by
    intro e x
    have hc := FixpointDef.models_imp_local_completion (k := .lfp) univFD_wellFormed hMod
      (p := ⟨2, UnivRel.uT⟩) ((univFD_localPreds_iff _).mpr (Or.inl rfl)) ![e, x]
    rw [hc, FixpointDef.evalRuleList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
      · exact (realize_uTBody hred e x).mp hbd
      · cases hlen
      · cases hlen
    · intro hs; exact ⟨_, Or.inl rfl, rfl, rfl, (realize_uTBody hred e x).mpr hs⟩
  have hCompDiag : ∀ e, Istar.RelMap UnivRel.diag ![e] ↔
      Istar.RelMap UnivRel.uF ![e, Nat.pair 0 (Nat.pair e 0 + 1)] := by
    intro e
    have hc := FixpointDef.models_imp_local_completion (k := .lfp) univFD_wellFormed hMod
      (p := ⟨1, UnivRel.diag⟩) ((univFD_localPreds_iff _).mpr (Or.inr (Or.inr rfl))) ![e]
    rw [hc, FixpointDef.evalRuleList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
      · cases hlen
      · cases hlen
      · exact (realize_diagBody hred e).mp hbd
    · intro hu; exact ⟨_, Or.inr (Or.inr rfl), rfl, rfl, (realize_diagBody hred e).mpr hu⟩
  have hWFinner : univInnerGFD.WellFormed :=
    ((FixpointDef.wellFormed_mk ..).mp univFD_wellFormed).1 univInnerGFD (List.mem_singleton_self _)
  have hInnerMod : univInnerGFD.Models Istar :=
    FixpointDef.models_imp_subdef_models univFD_wellFormed hMod (List.mem_singleton_self _)
  have hUF_eq : ∀ (ψ : NNF) (x : ℕ),
      Istar.RelMap UnivRel.uF ![encodeNNF ψ, x] ↔
        ¬ nnfStable ψ (fun a ↦ Istar.RelMap UnivRel.uT ![encodeNNF ψ, a]) x := by
    intro ψ x
    have h1 := congrFun (congrFun ((FixpointDef.models_iff ..).mp hInnerMod)
      ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩) ![encodeNNF ψ, x]
    exact (iff_of_eq h1).trans (univInnerGFD_val_uF hred ψ x)
  have hUF_noncode : ∀ (e x : ℕ), (¬ ∃ ψ : NNF, encodeNNF ψ = e) →
      ¬ Istar.RelMap UnivRel.uF ![e, x] := by
    intro e x hno hUF
    have h1 := FixpointDef.models_imp_local_completion (k := .gfp) hWFinner hInnerMod
      (p := ⟨2, UnivRel.uF⟩) ((univInnerGFD_localPreds_iff _).mpr (Or.inl rfl)) ![e, x]
    rw [h1, FixpointDef.evalRuleList_iff] at hUF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hUF
    rcases hUF with ⟨_, rfl | rfl, hlen, _, hbd⟩
    · have hs := (realize_uFBody hred e x).mp hbd
      rw [negCode_of_not_code hno] at hs
      have h2 := FixpointDef.models_imp_local_completion (k := .gfp) hWFinner hInnerMod
        (p := ⟨3, UnivRel.sat2⟩) ((univInnerGFD_localPreds_iff _).mpr (Or.inr rfl))
        ![e, 0, Nat.pair x 0 + 1]
      rw [h2, FixpointDef.evalRuleList_iff] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨_, rfl | rfl, hlen', _, hsb⟩
      · cases hlen'
      · have hzero : ∀ k b, ¬ @Formula.Realize univLang ℕ Istar (Fin 3) (hasTag k b)
            ![e, 0, Nat.pair x 0 + 1] := by
          intro k b h; rw [realize_hasTag hred] at h
          rcases h with ⟨_, he, _⟩; exact encNode_ne_zero _ _ he.symm
        change @BoundedFormula.Realize univLang ℕ Istar (Fin 3) 0 (satBody .sat2)
          ![e, 0, Nat.pair x 0 + 1] Fin.elim0 at hsb
        simp only [satBody, BoundedFormula.realize_sup] at hsb
        rcases hsb with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
        all_goals exact hzero _ _ h
    · cases hlen
  have hUT_eq : ∀ (ψ : NNF) (x : ℕ),
      Istar.RelMap UnivRel.uT ![encodeNNF ψ, x] ↔ nnfWfLower ψ x := by
    intro ψ
    have hge : nnfWfLower ψ ≤ fun a ↦ Istar.RelMap UnivRel.uT ![encodeNNF ψ, a] := by
      rw [nnfWfLower_eq_lfp_nested ψ]
      apply OrderHom.lfp_le
      intro a ha
      rw [nnfNestedOp_apply] at ha
      rw [hCompUT, sat_fixpoint_eq_evalNNF hred .sat1 hCompSat1]
      exact evalNNF_mono (le_refl _) (fun b hb ↦ (hUF_eq ψ b).mpr hb) ψ _ ha
    let Ucand : ℕ → ℕ → Prop := fun e a ↦
      if h : ∃ ψ₀ : NNF, encodeNNF ψ₀ = e then nnfWfLower (Classical.choose h) a else True
    let Icand : univLang.Structure ℕ :=
      { funMap := fun f _ ↦ nomatch f
        RelMap := fun R xs ↦
          match R with
          | .base R₀ => diagStruct.RelMap R₀ xs
          | .uT => Ucand (xs 0) (xs 1)
          | _ => False }
    have hIcandRed : reductStructure univEmb Icand = diagStruct := by
      apply structure_ext
      · intro _ f _; exact nomatch f
      · intro _ _ _; rw [reductStructure_relMap]; rfl
    have hUcand_enc : ∀ (ψ₀ : NNF) a, Ucand (encodeNNF ψ₀) a ↔ nnfWfLower ψ₀ a := by
      intro ψ₀ a
      unfold Ucand
      have hex : ∃ φ : NNF, encodeNNF φ = encodeNNF ψ₀ := ⟨ψ₀, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), encodeNNF_injective (Classical.choose_spec hex)]
    let innerVal := FixpointDef.fdVal univInnerGFD Icand
    let Jcand : RelAssignment univLang ℕ univFD.definedPreds := fun q xs ↦
      match q with
      | ⟨⟨2, UnivRel.uT⟩, _⟩ => Ucand (xs 0) (xs 1)
      | ⟨⟨3, UnivRel.sat1⟩, _⟩ =>
        if h : ∃ φ₀ : NNF, encodeNNF φ₀ = xs 1 then
          evalNNF (Ucand (xs 0))
            (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
              (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![xs 0, a])
            (Classical.choose h) (xs 2)
        else True
      | ⟨⟨1, UnivRel.diag⟩, _⟩ =>
        innerVal ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩
          ![xs 0, Nat.pair 0 (Nat.pair (xs 0) 0 + 1)]
      | ⟨⟨2, UnivRel.uF⟩, _⟩ =>
        innerVal ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ xs
      | ⟨⟨3, UnivRel.sat2⟩, _⟩ =>
        innerVal ⟨⟨3, UnivRel.sat2⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inr rfl)⟩ xs
      | ⟨⟨_, _⟩, _⟩ => True
    have hInnerEq :
        FixpointDef.fdVal univInnerGFD
          (overrideStructure I0
            (restrictAssign (FixpointDef.localPreds_subset_definedPreds univFD) Jcand)) =
        innerVal := by
      apply FixpointDef.fdVal_congr_open univInnerGFD hWFinner
      · intro _ f _; exact nomatch f
      · intro p hp ys
        rw [FixpointDef.mem_openPreds_iff] at hp
        have hOpenInner : (∃ s : DiagSym, p = ⟨3, UnivRel.base (.sym s)⟩) ∨
            p = ⟨2, UnivRel.uT⟩ := by
          rcases hp with ⟨hocc, hnotdef⟩
          unfold univInnerGFD at hocc
          rw [FixpointDef.occursPred_mk] at hocc
          simp only [List.not_mem_nil, false_and, exists_false, or_false] at hocc
          rcases hocc with ⟨r, hr, rfl | hrel⟩
          · exact False.elim (hnotdef ((FixpointDef.mem_definedPreds_mk ..).mpr
              (Or.inl ⟨r, hr, rfl⟩)))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [occursRel_iff] at hrel
              simp only [uFBody, baseAtom, occursWithPol_ex, occursWithPol_inf, occursWithPol_rel,
                Bool.false_eq_true, false_and, or_false, true_and] at hrel
              rcases hrel with ((rfl | rfl) | rfl) | rfl
              · exact Or.inl ⟨.zero, rfl⟩
              · exact Or.inl ⟨.cons, rfl⟩
              · exact Or.inl ⟨.negBody, rfl⟩
              · exact False.elim (hnotdef ((univInnerGFD_definedPreds_iff _).mpr (Or.inr rfl)))
            · rw [occursRel_iff] at hrel
              rcases hrel with h1 | h2
              · rcases occursWithPol_satBody_any .sat2 true p h1 with ⟨s, hs⟩ | h | h | h
                · exact Or.inl ⟨s, hs⟩
                · exact Or.inr h
                · exact False.elim (hnotdef ((univInnerGFD_definedPreds_iff _).mpr (Or.inl h)))
                · exact False.elim (hnotdef ((univInnerGFD_definedPreds_iff _).mpr (Or.inr h)))
              · exact Or.inl (occursWithPol_satBody_false .sat2 p h2)
        rcases hOpenInner with ⟨s, rfl⟩ | rfl
        · have hnot : (⟨3, UnivRel.base (.sym s)⟩ : RelSym univLang) ∉ univFD.localPreds := by
            rw [univFD_localPreds_iff]; rintro (h | h | h) <;> cases h
          rw [overrideStructure_relMap_of_not_mem I0 _ hnot]; rfl
        · have hm : (⟨2, UnivRel.uT⟩ : RelSym univLang) ∈ univFD.localPreds :=
            (univFD_localPreds_iff _).mpr (Or.inl rfl)
          rw [overrideStructure_relMap_of_mem I0 _ hm]; rfl
    have hJle : Jstar ≤ Jcand := by
      change FixpointDef.fdVal univFD I0 ≤ Jcand
      rw [FixpointDef.fdVal_eq_lfp univFD univFD_wellFormed I0 rfl]
      apply OrderHom.lfp_le
      intro q xs hq
      rw [FixpointDef.fdOp_apply] at hq
      let Kstr : univLang.Structure ℕ :=
        withRelValuation I0
          (overrideRelValuation
            (FixpointDef.applySubdefsVal [univInnerGFD] (toRelValuation I0)
              (overrideStructure I0
                (restrictAssign (FixpointDef.localPreds_subset_definedPreds univFD) Jcand)))
            (restrictAssign (FixpointDef.localPreds_subset_definedPreds univFD) Jcand))
      have hKred : reductStructure univEmb Kstr = diagStruct := by
        apply structure_ext
        · intro _ f _; exact nomatch f
        · intro n R ys
          rw [reductStructure_relMap, withRelValuation_relMap]
          have hnotL : (⟨n, UnivRel.base R⟩ : RelSym univLang) ∉ univFD.localPreds := by
            rw [univFD_localPreds_iff]; rintro (h | h | h) <;> cases h
          have hnotI : (⟨n, UnivRel.base R⟩ : RelSym univLang) ∉ univInnerGFD.definedPreds := by
            rw [univInnerGFD_definedPreds_iff]; rintro (h | h) <;> cases h
          rw [overrideRelValuation_of_not_mem _ _ hnotL, FixpointDef.applySubdefsVal_cons,
            overrideRelValuation_of_not_mem _ _ hnotI, FixpointDef.applySubdefsVal_nil]; rfl
      have hKuT : ∀ e a, Kstr.RelMap UnivRel.uT ![e, a] ↔ Ucand e a := by
        intro e a
        rw [withRelValuation_relMap,
          overrideRelValuation_of_mem _ _ ((univFD_localPreds_iff _).mpr (Or.inl rfl))]; rfl
      have hKsat1 : ∀ e c env, Kstr.RelMap UnivRel.sat1 ![e, c, env] ↔
          Jcand ⟨⟨3, UnivRel.sat1⟩, (univFD_definedPreds_iff _).mpr (Or.inr (Or.inl rfl))⟩
            ![e, c, env] := by
        intro e c env
        rw [withRelValuation_relMap,
          overrideRelValuation_of_mem _ _ ((univFD_localPreds_iff _).mpr (Or.inr (Or.inl rfl)))]
        rfl
      have hKuF : ∀ e a, Kstr.RelMap UnivRel.uF ![e, a] ↔
          innerVal ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩
            ![e, a] := by
        intro e a
        have hnotL : (⟨2, UnivRel.uF⟩ : RelSym univLang) ∉ univFD.localPreds := by
          rw [univFD_localPreds_iff]; rintro (h | h | h) <;> cases h
        have hmI : (⟨2, UnivRel.uF⟩ : RelSym univLang) ∈ univInnerGFD.definedPreds :=
          (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)
        rw [withRelValuation_relMap, overrideRelValuation_of_not_mem _ _ hnotL,
          FixpointDef.applySubdefsVal_cons, overrideRelValuation_of_mem _ _ hmI, hInnerEq]
      have hWF' : (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]).WellFormed := univFD_wellFormed
      rcases q with ⟨⟨n, R⟩, hRq⟩
      rcases (univFD_definedPreds_iff _).mp hRq with hEq | hEq | hEq | hEq | hEq
      · cases hEq
        have hl : (⟨2, UnivRel.uT⟩ : RelSym univLang) ∈ (FixpointDef.mk .lfp
            [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
            [univInnerGFD]).localPreds := (univFD_localPreds_iff _).mpr (Or.inl rfl)
        change FixpointDef.fdOpFun (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]) I0 Jcand ⟨⟨2, UnivRel.uT⟩, hRq⟩ xs at hq
        rw [FixpointDef.fdOpFun_local I0 Jcand ⟨⟨2, UnivRel.uT⟩, hRq⟩ hl xs,
          FixpointDef.evalRuleList_iff] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
        · have hvec : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
          rw [hvec] at hbd ⊢
          have hs1 := (realize_uTBody hKred (xs 0) (xs 1)).mp hbd
          rw [hKsat1] at hs1
          change Ucand (xs 0) (xs 1)
          by_cases hex : ∃ ψ₀ : NNF, encodeNNF ψ₀ = xs 0
          · rcases hex with ⟨ψ₀, hψ₀⟩
            rw [← hψ₀, hUcand_enc]
            have hhs : evalNNF (Ucand (encodeNNF ψ₀))
                (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
                  (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![encodeNNF ψ₀, a])
                ψ₀ (Nat.pair (xs 1) 0 + 1) := by
              rw [← hψ₀] at hs1
              change (if h : ∃ φ₀ : NNF, encodeNNF φ₀ = encodeNNF ψ₀ then
                evalNNF (Ucand (encodeNNF ψ₀))
                  (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
                    (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![encodeNNF ψ₀, a])
                  (Classical.choose h) (Nat.pair (xs 1) 0 + 1)
                else True) at hs1
              have hex' : ∃ φ₀ : NNF, encodeNNF φ₀ = encodeNNF ψ₀ := ⟨ψ₀, rfl⟩
              rw [dite_eq_left_of_eq_true (eq_true hex'),
                encodeNNF_injective (Classical.choose_spec hex')] at hs1
              exact hs1
            have huf_icand : ∀ a, innerVal ⟨⟨2, UnivRel.uF⟩,
                (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![encodeNNF ψ₀, a] ↔
                ¬ nnfStable ψ₀ (nnfWfLower ψ₀) a := by
              intro a
              have h1 := univInnerGFD_val_uF hIcandRed ψ₀ a
              have h2 : (fun b ↦ Icand.RelMap UnivRel.uT ![encodeNNF ψ₀, b]) = nnfWfLower ψ₀ := by
                funext b; exact propext (hUcand_enc ψ₀ b)
              rw [h2] at h1; exact h1
            have hstep : nnfPsiHom ψ₀ (nnfStable ψ₀ (nnfWfLower ψ₀)) (nnfWfLower ψ₀) (xs 1) := by
              rw [nnfPsiHom_apply]
              exact evalNNF_mono (fun a ha ↦ (hUcand_enc ψ₀ a).mp ha)
                (fun a ha ↦ (huf_icand a).mp ha) ψ₀ _ hhs
            have hfix : nnfStable ψ₀ (nnfStable ψ₀ (nnfWfLower ψ₀)) = nnfWfLower ψ₀ := by
              rw [← nnfAltOp_apply, nnfWfLower_eq_lfp]; exact (nnfAltOp ψ₀).map_lfp
            have hpsi : nnfPsiHom ψ₀ (nnfStable ψ₀ (nnfWfLower ψ₀)) (nnfWfLower ψ₀) =
                nnfWfLower ψ₀ := by
              have hp := (nnfPsiHom ψ₀ (nnfStable ψ₀ (nnfWfLower ψ₀))).map_lfp
              rw [← nnfStable_eq_lfp, hfix] at hp
              exact hp
            exact hpsi ▸ hstep
          · unfold Ucand; rw [dite_eq_right_of_eq_false (eq_false hex)]; trivial
        · cases hlen
        · cases hlen
      · cases hEq
        have hl : (⟨3, UnivRel.sat1⟩ : RelSym univLang) ∈ (FixpointDef.mk .lfp
            [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
            [univInnerGFD]).localPreds := (univFD_localPreds_iff _).mpr (Or.inr (Or.inl rfl))
        change FixpointDef.fdOpFun (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]) I0 Jcand ⟨⟨3, UnivRel.sat1⟩, hRq⟩ xs at hq
        rw [FixpointDef.fdOpFun_local I0 Jcand ⟨⟨3, UnivRel.sat1⟩, hRq⟩ hl xs,
          FixpointDef.evalRuleList_iff] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
        · cases hlen
        · have hvec : xs = ![xs 0, xs 1, xs 2] := by funext i; fin_cases i <;> rfl
          rw [hvec] at hbd ⊢
          change if h : ∃ φ₀ : NNF, encodeNNF φ₀ = xs 1 then
            evalNNF (Ucand (xs 0))
              (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
                (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![xs 0, a])
              (Classical.choose h) (xs 2)
            else True
          by_cases hex : ∃ φ₀ : NNF, encodeNNF φ₀ = xs 1
          · rw [dite_eq_left_of_eq_true (eq_true hex)]
            generalize hφ₀_def : Classical.choose hex = φ₀
            have hφ₀ : encodeNNF φ₀ = xs 1 := hφ₀_def ▸ Classical.choose_spec hex
            rw [← hφ₀] at hbd
            change @Formula.Realize univLang ℕ Kstr (Fin 3) (satBody .sat1)
              ![xs 0, encodeNNF φ₀, xs 2] at hbd
            rw [realize_satBody_encodeNNF hKred] at hbd
            have hSatVal : ∀ (φ' : NNF) (env' : ℕ),
                Kstr.RelMap UnivRel.sat1 ![xs 0, encodeNNF φ', env'] →
                evalNNF (Ucand (xs 0))
                  (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
                    (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![xs 0, a]) φ' env' := by
              intro φ' env' hs'
              rw [hKsat1] at hs'
              change (if h : ∃ ψ' : NNF, encodeNNF ψ' = encodeNNF φ' then
                evalNNF (Ucand (xs 0))
                  (fun a ↦ innerVal ⟨⟨2, UnivRel.uF⟩,
                    (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ ![xs 0, a])
                  (Classical.choose h) env'
                else True) at hs'
              have hx' : ∃ ψ' : NNF, encodeNNF ψ' = encodeNNF φ' := ⟨φ', rfl⟩
              rw [dite_eq_left_of_eq_true (eq_true hx'),
                encodeNNF_injective (Classical.choose_spec hx')] at hs'
              exact hs'
            cases φ₀ with
            | eqVar i j => dsimp only at hbd; exact (evalNNF_eqVar ..).mpr hbd
            | neqVar i j => dsimp only at hbd; exact (evalNNF_neqVar ..).mpr hbd
            | posP i => dsimp only at hbd; exact (evalNNF_posP ..).mpr ((hKuT _ _).mp hbd)
            | negP i => dsimp only at hbd; exact (evalNNF_negP ..).mpr ((hKuF _ _).mp hbd)
            | conj φ₁ φ₂ =>
              dsimp only at hbd
              exact (evalNNF_conj ..).mpr ⟨hSatVal φ₁ _ hbd.1, hSatVal φ₂ _ hbd.2⟩
            | disj φ₁ φ₂ =>
              dsimp only at hbd
              exact (evalNNF_disj ..).mpr (hbd.imp (hSatVal φ₁ _) (hSatVal φ₂ _))
            | all φ₁ => dsimp only at hbd; exact (evalNNF_all ..).mpr (fun a ↦ hSatVal φ₁ _ (hbd a))
            | ex φ₁ =>
              dsimp only at hbd; rcases hbd with ⟨a, ha⟩
              exact (evalNNF_ex ..).mpr ⟨a, hSatVal φ₁ _ ha⟩
            | relPos s i j k => dsimp only at hbd; exact (evalNNF_relPos ..).mpr hbd
            | relNeg s i j k => dsimp only at hbd; exact (evalNNF_relNeg ..).mpr hbd
          · rw [dite_eq_right_of_eq_false (eq_false hex)]; trivial
        · cases hlen
      · cases hEq
        have hl : (⟨1, UnivRel.diag⟩ : RelSym univLang) ∈ (FixpointDef.mk .lfp
            [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
            [univInnerGFD]).localPreds := (univFD_localPreds_iff _).mpr (Or.inr (Or.inr rfl))
        change FixpointDef.fdOpFun (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]) I0 Jcand ⟨⟨1, UnivRel.diag⟩, hRq⟩ xs at hq
        rw [FixpointDef.fdOpFun_local I0 Jcand ⟨⟨1, UnivRel.diag⟩, hRq⟩ hl xs,
          FixpointDef.evalRuleList_iff] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with ⟨_, rfl | rfl | rfl, hlen, _, hbd⟩
        · cases hlen
        · cases hlen
        · have hvec : xs = ![xs 0] := by funext i; fin_cases i; rfl
          rw [hvec] at hbd ⊢
          exact (hKuF _ _).mp ((realize_diagBody hKred (xs 0)).mp hbd)
      · cases hEq
        have hsub := FixpointDef.fdOpFun_subdef hWF' I0 Jcand (List.mem_singleton_self _)
          ⟨⟨2, UnivRel.uF⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inl rfl)⟩ xs
        change FixpointDef.fdOpFun (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]) I0 Jcand ⟨⟨2, UnivRel.uF⟩, _⟩ xs at hq
        rw [hsub, hInnerEq] at hq
        exact hq
      · cases hEq
        have hsub := FixpointDef.fdOpFun_subdef hWF' I0 Jcand (List.mem_singleton_self _)
          ⟨⟨3, UnivRel.sat2⟩, (univInnerGFD_definedPreds_iff _).mpr (Or.inr rfl)⟩ xs
        change FixpointDef.fdOpFun (FixpointDef.mk .lfp
          [⟨2, UnivRel.uT, uTBody⟩, ⟨3, UnivRel.sat1, satBody .sat1⟩, ⟨1, UnivRel.diag, diagBody⟩]
          [univInnerGFD]) I0 Jcand ⟨⟨3, UnivRel.sat2⟩, _⟩ xs at hq
        rw [hsub, hInnerEq] at hq
        exact hq
    intro x
    constructor
    · intro hUT
      have h1 : Jstar ⟨⟨2, UnivRel.uT⟩, (univFD_definedPreds_iff _).mpr (Or.inl rfl)⟩
          ![encodeNNF ψ, x] := by
        have hrel := overrideStructure_relMap_of_mem I0 Jstar
          ((univFD_definedPreds_iff _).mpr (Or.inl rfl)) ![encodeNNF ψ, x]
        exact hrel ▸ hUT
      have h2 := hJle ⟨⟨2, UnivRel.uT⟩, (univFD_definedPreds_iff _).mpr (Or.inl rfl)⟩
        ![encodeNNF ψ, x] h1
      exact (hUcand_enc ψ x).mp h2
    · exact hge x
  rw [fdDefinable_iff]
  refine ⟨univLang, univEmb, fun _ ↦ Equiv.refl _, fun h ↦ by cases h; rfl, univFD, UnivRel.diag,
    univFD_wellFormed, ?_, univFD_openPreds_subset,
    (univFD_definedPreds_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), Istar, hred, hMod, ?_⟩
  · rintro ⟨n, R⟩ hm
    rw [univFD_definedPreds_iff] at hm
    rcases hm with h | h | h | h | h <;> cases h
  · intro e
    rw [hCompDiag e, diagRelation_iff]
    by_cases hex : ∃ ψ : NNF, encodeNNF ψ = e
    · rcases hex with ⟨ψ, rfl⟩
      rw [hUF_eq ψ]
      have hUTfun : (fun a ↦ Istar.RelMap UnivRel.uT ![encodeNNF ψ, a]) = nnfWfLower ψ := by
        funext a; exact propext (hUT_eq ψ a)
      rw [hUTfun, ← nnfWfUpper_eq]
      constructor
      · intro h; exact ⟨ψ, rfl, h⟩
      · rintro ⟨ψ', hψ', h⟩
        rw [encodeNNF_injective hψ'] at h; exact h
    · constructor
      · intro h; exact False.elim (hUF_noncode e _ hex h)
      · rintro ⟨ψ, hψ, _⟩; exact False.elim (hex ⟨ψ, hψ⟩)

end Papers.arxiv_1007_3819
