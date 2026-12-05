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

public import Papers.arxiv_1007_3819.DefNF
public import Mathlib.Data.Finset.Max

/-!
# Difference Logic PC(DL), Aggregate Reduction, and Fixpoint Duality

This module formalizes Propositional Calculus extended with Difference Logic (`PC(DL)`, Section 4,
`main.tex:305`), Definition 4.4 level mappings (`main.tex:368-370`), Section 4.2.4 aggregate
reduction (`main.tex:444-459`), and the exact fixpoint duality `DefNFFD.dual` swapping least and
greatest fixpoints.

## Main definitions

- `DLFormula`, `DLInterp`, `DLTheory`: syntax and semantics of `PC(DL)` with primitive linear
  difference constraints `x + c < y`.
- `LevelMap`: Definition 4.4 level mapping `def(D) → ℕ`.
- `dlGtMaxPos`, `dlGtMinPos`, `dlGtMaxNeg`, `dlGtMinNeg` (and `Ge` variants): Section 4.2.4 pure
  `PC(DL)` aggregate translations.
- `flipOn`, `DefNFRule.dual`, `DefNFFD.dual`: duality involution swapping `.lfp ↔ .gfp` and
  `.conj ↔ .disj` while preserving well-formedness.

## Main results

- `dlGtMaxPos_eval`, `dlGtMinPos_eval`, `dlGtMaxNeg_eval`, `dlGtMinNeg_eval`,
  `dlGtMaxPos_iff_finset_max'`, `dlGtMinPos_iff_finset_min'`: soundness and completeness of the
  Section 4.2.4 aggregate reduction.
- `DefNFFD.dual_wellFormed`, `DefNFFD.dual_val`, `DefNFFD.dual_models_iff`: exact complement
  duality between least and greatest fixpoint definitions.
-/

public section

namespace Papers.arxiv_1007_3819

/-! ### Difference Logic PC(DL) Syntax and Semantics (`main.tex:305`) -/

/-- Formulas of Propositional Calculus extended with Difference Logic `PC(DL)` (`main.tex:305`),
over propositional atoms `α` and integer variables `ν`. The primitive difference constraint
`diff x y c` denotes `x + c < y`. -/
inductive DLFormula (α ν : Type*) where
  | bot : DLFormula α ν
  | top : DLFormula α ν
  | atom (a : α) : DLFormula α ν
  | diff (x y : ν) (c : ℤ) : DLFormula α ν
  | not (φ : DLFormula α ν) : DLFormula α ν
  | and (φ ψ : DLFormula α ν) : DLFormula α ν
  | or (φ ψ : DLFormula α ν) : DLFormula α ν

/-- Interpretation of a `PC(DL)` vocabulary: a Boolean valuation of atoms `α` together with an
integer assignment of difference-logic variables `ν`. -/
structure DLInterp (α ν : Type*) where
  /-- Propositional truth assignment. -/
  prop : α → Prop
  /-- Integer assignment to difference-logic variables. -/
  intVal : ν → ℤ

namespace DLFormula

/-- Semantics of `PC(DL)` formulas under a `DLInterp` (`main.tex:305`). -/
def eval {α ν : Type*} (M : DLInterp α ν) : DLFormula α ν → Prop
  | .bot => False
  | .top => True
  | .atom a => M.prop a
  | .diff x y c => M.intVal x + c < M.intVal y
  | .not φ => ¬ φ.eval M
  | .and φ ψ => φ.eval M ∧ ψ.eval M
  | .or φ ψ => φ.eval M ∨ ψ.eval M

/-- Implication `φ → ψ`. -/
def imp {α ν : Type*} (φ ψ : DLFormula α ν) : DLFormula α ν := .or (.not φ) ψ

/-- Bi-implication `φ ↔ ψ`. -/
def iff {α ν : Type*} (φ ψ : DLFormula α ν) : DLFormula α ν := .and (imp φ ψ) (imp ψ φ)

/-- Finite conjunction over a list of `PC(DL)` formulas. -/
def bigAnd {α ν : Type*} : List (DLFormula α ν) → DLFormula α ν
  | [] => .top
  | φ :: φs => .and φ (bigAnd φs)

/-- Finite disjunction over a list of `PC(DL)` formulas. -/
def bigOr {α ν : Type*} : List (DLFormula α ν) → DLFormula α ν
  | [] => .bot
  | φ :: φs => .or φ (bigOr φs)

/-- Strict inequality `x < y` encoded as `x + 0 < y`. -/
def dlLt {α ν : Type*} (x y : ν) : DLFormula α ν := .diff x y 0

/-- Non-strict inequality `x ≤ y` encoded as `x + (-1) < y`. -/
def dlLe {α ν : Type*} (x y : ν) : DLFormula α ν := .diff x y (-1)

/-- Equality `x = y` encoded as `(x ≤ y) ∧ (y ≤ x)`. -/
def dlEq {α ν : Type*} (x y : ν) : DLFormula α ν := .and (dlLe x y) (dlLe y x)

/-- Shifted equality `y = x + c` encoded as `x + (c - 1) < y ∧ y + (-c - 1) < x`. -/
def dlEqAdd {α ν : Type*} (y x : ν) (c : ℤ) : DLFormula α ν :=
  .and (.diff x y (c - 1)) (.diff y x (-c - 1))

/-- Embed a propositional literal into `PC(DL)`. -/
def ofLit {α ν : Type*} : Lit α → DLFormula α ν
  | .pos a => .atom a
  | .neg a => .not (.atom a)

/-- Embed an arbitrary propositional formula into `PC(DL)`. -/
def ofPropFormula {α ν : Type*} : PropFormula α → DLFormula α ν
  | .bot => .bot
  | .top => .top
  | .atom a => .atom a
  | .not φ => .not (ofPropFormula φ)
  | .and φ ψ => .and (ofPropFormula φ) (ofPropFormula ψ)
  | .or φ ψ => .or (ofPropFormula φ) (ofPropFormula ψ)

@[simp]
theorem eval_bot {α ν : Type*} (M : DLInterp α ν) : (bot : DLFormula α ν).eval M ↔ False :=
  Iff.rfl

@[simp]
theorem eval_top {α ν : Type*} (M : DLInterp α ν) : (top : DLFormula α ν).eval M ↔ True :=
  Iff.rfl

@[simp]
theorem eval_atom {α ν : Type*} (M : DLInterp α ν) (a : α) :
    (atom a : DLFormula α ν).eval M ↔ M.prop a := Iff.rfl

@[simp]
theorem eval_diff {α ν : Type*} (M : DLInterp α ν) (x y : ν) (c : ℤ) :
    (diff x y c : DLFormula α ν).eval M ↔ M.intVal x + c < M.intVal y := Iff.rfl

@[simp]
theorem eval_not {α ν : Type*} (M : DLInterp α ν) (φ : DLFormula α ν) :
    (not φ).eval M ↔ ¬ φ.eval M := Iff.rfl

@[simp]
theorem eval_and {α ν : Type*} (M : DLInterp α ν) (φ ψ : DLFormula α ν) :
    (and φ ψ).eval M ↔ φ.eval M ∧ ψ.eval M := Iff.rfl

@[simp]
theorem eval_or {α ν : Type*} (M : DLInterp α ν) (φ ψ : DLFormula α ν) :
    (or φ ψ).eval M ↔ φ.eval M ∨ ψ.eval M := Iff.rfl

@[simp]
theorem eval_imp {α ν : Type*} (M : DLInterp α ν) (φ ψ : DLFormula α ν) :
    (imp φ ψ).eval M ↔ (φ.eval M → ψ.eval M) := by
  simp only [imp, eval_or, eval_not]; tauto

@[simp]
theorem eval_iff {α ν : Type*} (M : DLInterp α ν) (φ ψ : DLFormula α ν) :
    (iff φ ψ).eval M ↔ (φ.eval M ↔ ψ.eval M) := by
  simp only [iff, eval_and, eval_imp]; tauto

@[simp]
theorem eval_bigAnd {α ν : Type*} (M : DLInterp α ν) (φs : List (DLFormula α ν)) :
    (bigAnd φs).eval M ↔ ∀ φ ∈ φs, φ.eval M := by
  induction φs with
  | nil => simp [bigAnd]
  | cons φ φs ih => simp [bigAnd, ih]

@[simp]
theorem eval_bigOr {α ν : Type*} (M : DLInterp α ν) (φs : List (DLFormula α ν)) :
    (bigOr φs).eval M ↔ ∃ φ ∈ φs, φ.eval M := by
  induction φs with
  | nil => simp [bigOr]
  | cons φ φs ih => simp [bigOr, ih]

@[simp]
theorem eval_dlLt {α ν : Type*} (M : DLInterp α ν) (x y : ν) :
    (dlLt x y : DLFormula α ν).eval M ↔ M.intVal x < M.intVal y := by
  simp [dlLt]

@[simp]
theorem eval_dlLe {α ν : Type*} (M : DLInterp α ν) (x y : ν) :
    (dlLe x y : DLFormula α ν).eval M ↔ M.intVal x ≤ M.intVal y := by
  simp only [dlLe, eval_diff]; omega

@[simp]
theorem eval_dlEq {α ν : Type*} (M : DLInterp α ν) (x y : ν) :
    (dlEq x y : DLFormula α ν).eval M ↔ M.intVal x = M.intVal y := by
  simp only [dlEq, eval_and, eval_dlLe]; omega

@[simp]
theorem eval_dlEqAdd {α ν : Type*} (M : DLInterp α ν) (y x : ν) (c : ℤ) :
    (dlEqAdd y x c : DLFormula α ν).eval M ↔ M.intVal y = M.intVal x + c := by
  simp only [dlEqAdd, eval_and, eval_diff]; omega

@[simp]
theorem eval_ofLit {α ν : Type*} (M : DLInterp α ν) (l : Lit α) :
    (ofLit l : DLFormula α ν).eval M ↔ l.eval M.prop := by
  cases l with
  | pos a => simp [ofLit, Lit.eval_pos]
  | neg a => simp [ofLit, Lit.eval_neg]

@[simp]
theorem eval_ofPropFormula {α ν : Type*} (M : DLInterp α ν) (φ : PropFormula α) :
    (ofPropFormula φ : DLFormula α ν).eval M ↔ φ.eval M.prop := by
  induction φ with
  | bot => simp [ofPropFormula]
  | top => simp [ofPropFormula]
  | atom a => simp [ofPropFormula]
  | not φ ih => simp [ofPropFormula, ih]
  | and φ ψ ih₁ ih₂ => simp [ofPropFormula, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ofPropFormula, ih₁, ih₂]

/-- Translation invariance of `PC(DL)` (`main.tex:472`): shifting all integer variables by a
constant `k` preserves truth of every `PC(DL)` formula. -/
theorem eval_shift {α ν : Type*} (M : DLInterp α ν) (k : ℤ) (φ : DLFormula α ν) :
    φ.eval ⟨M.prop, fun x ↦ M.intVal x + k⟩ ↔ φ.eval M := by
  induction φ with
  | bot => rfl
  | top => rfl
  | atom a => rfl
  | diff x y c => simp only [eval_diff]; omega
  | not φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

end DLFormula

/-- A finite `PC(DL)` theory (list of `PC(DL)` formulas). -/
abbrev DLTheory (α ν : Type*) := List (DLFormula α ν)

/-- An interpretation `M` models a `PC(DL)` theory `T` iff it satisfies every formula in `T`. -/
def DLTheory.Models {α ν : Type*} (M : DLInterp α ν) (T : DLTheory α ν) : Prop :=
  ∀ φ ∈ T, φ.eval M

/-- A `PC(DL)` theory `T` is satisfiable iff it admits a model `M : DLInterp α ν`. -/
def DLTheory.Satisfiable {α ν : Type*} (T : DLTheory α ν) : Prop :=
  ∃ M : DLInterp α ν, T.Models M

theorem DLTheory.models_iff {α ν : Type*} (M : DLInterp α ν) (T : DLTheory α ν) :
    T.Models M ↔ ∀ φ ∈ T, φ.eval M := Iff.rfl

theorem DLTheory.satisfiable_iff {α ν : Type*} (T : DLTheory α ν) :
    T.Satisfiable ↔ ∃ M : DLInterp α ν, T.Models M := Iff.rfl

theorem DLTheory.models_append {α ν : Type*} (M : DLInterp α ν) (T₁ T₂ : DLTheory α ν) :
    DLTheory.Models M (T₁ ++ T₂) ↔ DLTheory.Models M T₁ ∧ DLTheory.Models M T₂ := by
  simp only [DLTheory.Models, List.mem_append]
  constructor
  · intro h; exact ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩
  · rintro ⟨h₁, h₂⟩ φ (hφ | hφ)
    · exact h₁ φ hφ
    · exact h₂ φ hφ

/-- `PC(DL)` encoding of the Clark completion `Comp(D)` of a `DefNFFD`. -/
def DefNFFD.completionDL {α ν : Type*} (D : DefNFFD α) : DLTheory α ν :=
  D.toPropFD.completion.map DLFormula.ofPropFormula

theorem DefNFFD.completionDL_models_iff {α ν : Type*} (D : DefNFFD α) (M : DLInterp α ν) :
    DLTheory.Models M (D.completionDL : DLTheory α ν) ↔
      ∀ φ ∈ D.toPropFD.completion, φ.eval M.prop := by
  simp only [DLTheory.Models, DefNFFD.completionDL, List.mem_map]
  constructor
  · intro h φ hφ
    exact (DLFormula.eval_ofPropFormula M φ).mp (h _ ⟨φ, hφ, rfl⟩)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (DLFormula.eval_ofPropFormula M φ).mpr (h φ hφ)

/-- For any `DefNFFD`, `Comp(D)` holds iff every rule `r ∈ D.allRules` satisfies
`I r.head ↔ r.eval I`. -/
theorem DefNFFD.completion_iff_rules {α : Type*} (D : DefNFFD α) (I : α → Prop) :
    (∀ φ ∈ D.toPropFD.completion, φ.eval I) ↔
      ∀ r ∈ D.allRules, (I r.head ↔ r.eval I) := by
  rw [PropFD.completion_iff, DefNFFD.toPropFD_allRules]
  constructor
  · intro h r hr
    have h1 := h r.toPropRule (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [DefNFRule.toPropRule_head, DefNFRule.toPropRule_eval] at h1
    exact h1
  · intro h pr hpr
    rcases List.mem_map.mp hpr with ⟨r, hr, rfl⟩
    rw [DefNFRule.toPropRule_head, DefNFRule.toPropRule_eval]
    exact h r hr

/-! ### Definition 4.4 Level Mappings and Section 4.2.4 Aggregate Reduction -/

/-- Definition 4.4 (`main.tex:368-370`): a level mapping for a fixpoint definition `D` assigns a
natural-number level `l_D(p) : ℕ` to every defined atom `p ∈ def(D)`. -/
abbrev LevelMap {α : Type*} (D : PropFD α) := D.definedAtoms → ℕ

/-- Section 4.2.4 (`main.tex:450-451`): pure `PC(DL)` translation of
`l(h) > max { l(d) | d ∈ ds ∧ I(d) = True }`. -/
def dlGtMaxPos {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigAnd (ds.map fun d ↦ .or (.dlLt (var d.atom) (var h)) (.not (.ofLit d)))

/-- Section 4.2.4 (`main.tex:453-454`): pure `PC(DL)` translation of
`l(h) > min { l(d) | d ∈ ds ∧ I(d) = True }`. -/
def dlGtMinPos {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigOr (ds.map fun d ↦ .and (.dlLt (var d.atom) (var h)) (.ofLit d))

/-- Section 4.2.4 (`main.tex:458`): pure `PC(DL)` translation of
`l(h) > max { l(d) | d ∈ ds ∧ I(d) = False }`. -/
def dlGtMaxNeg {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigAnd (ds.map fun d ↦ .or (.dlLt (var d.atom) (var h)) (.ofLit d))

/-- Section 4.2.4 (`main.tex:458`): pure `PC(DL)` translation of
`l(h) > min { l(d) | d ∈ ds ∧ I(d) = False }`. -/
def dlGtMinNeg {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigOr (ds.map fun d ↦ .and (.dlLt (var d.atom) (var h)) (.not (.ofLit d)))

/-- Non-strict (`≥`) variant of `dlGtMaxPos` for subdefinition rules (`main.tex:422`). -/
def dlGeMaxPos {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigAnd (ds.map fun d ↦ .or (.dlLe (var d.atom) (var h)) (.not (.ofLit d)))

/-- Non-strict (`≥`) variant of `dlGtMinPos` for subdefinition rules (`main.tex:422`). -/
def dlGeMinPos {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigOr (ds.map fun d ↦ .and (.dlLe (var d.atom) (var h)) (.ofLit d))

/-- Non-strict (`≥`) variant of `dlGtMaxNeg` for subdefinition rules (`main.tex:422`). -/
def dlGeMaxNeg {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigAnd (ds.map fun d ↦ .or (.dlLe (var d.atom) (var h)) (.ofLit d))

/-- Non-strict (`≥`) variant of `dlGtMinNeg` for subdefinition rules (`main.tex:422`). -/
def dlGeMinNeg {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α)) : DLFormula α ν :=
  DLFormula.bigOr (ds.map fun d ↦ .and (.dlLe (var d.atom) (var h)) (.not (.ofLit d)))

theorem dlGtMaxPos_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGtMaxPos var h ds).eval M ↔
      ∀ d ∈ ds, d.eval M.prop → M.intVal (var d.atom) < M.intVal (var h) := by
  simp only [dlGtMaxPos, DLFormula.eval_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DLFormula.eval_or, DLFormula.eval_dlLt, DLFormula.eval_not,
    DLFormula.eval_ofLit]
  exact forall₂_congr fun _ _ ↦ by tauto

theorem dlGtMinPos_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGtMinPos var h ds).eval M ↔
      ∃ d ∈ ds, d.eval M.prop ∧ M.intVal (var d.atom) < M.intVal (var h) := by
  simp only [dlGtMinPos, DLFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
    DLFormula.eval_and, DLFormula.eval_dlLt, DLFormula.eval_ofLit]
  exact exists_congr fun _ ↦ by tauto

theorem dlGtMaxNeg_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGtMaxNeg var h ds).eval M ↔
      ∀ d ∈ ds, ¬ d.eval M.prop → M.intVal (var d.atom) < M.intVal (var h) := by
  simp only [dlGtMaxNeg, DLFormula.eval_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DLFormula.eval_or, DLFormula.eval_dlLt, DLFormula.eval_ofLit]
  exact forall₂_congr fun _ _ ↦ by tauto

theorem dlGtMinNeg_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGtMinNeg var h ds).eval M ↔
      ∃ d ∈ ds, ¬ d.eval M.prop ∧ M.intVal (var d.atom) < M.intVal (var h) := by
  simp only [dlGtMinNeg, DLFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
    DLFormula.eval_and, DLFormula.eval_dlLt, DLFormula.eval_not, DLFormula.eval_ofLit]
  exact exists_congr fun _ ↦ by tauto

theorem dlGeMaxPos_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGeMaxPos var h ds).eval M ↔
      ∀ d ∈ ds, d.eval M.prop → M.intVal (var d.atom) ≤ M.intVal (var h) := by
  simp only [dlGeMaxPos, DLFormula.eval_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DLFormula.eval_or, DLFormula.eval_dlLe, DLFormula.eval_not,
    DLFormula.eval_ofLit]
  exact forall₂_congr fun _ _ ↦ by tauto

theorem dlGeMinPos_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGeMinPos var h ds).eval M ↔
      ∃ d ∈ ds, d.eval M.prop ∧ M.intVal (var d.atom) ≤ M.intVal (var h) := by
  simp only [dlGeMinPos, DLFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
    DLFormula.eval_and, DLFormula.eval_dlLe, DLFormula.eval_ofLit]
  exact exists_congr fun _ ↦ by tauto

theorem dlGeMaxNeg_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGeMaxNeg var h ds).eval M ↔
      ∀ d ∈ ds, ¬ d.eval M.prop → M.intVal (var d.atom) ≤ M.intVal (var h) := by
  simp only [dlGeMaxNeg, DLFormula.eval_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DLFormula.eval_or, DLFormula.eval_dlLe, DLFormula.eval_ofLit]
  exact forall₂_congr fun _ _ ↦ by tauto

theorem dlGeMinNeg_eval {α ν : Type*} (var : α → ν) (h : α) (ds : List (Lit α))
    (M : DLInterp α ν) :
    (dlGeMinNeg var h ds).eval M ↔
      ∃ d ∈ ds, ¬ d.eval M.prop ∧ M.intVal (var d.atom) ≤ M.intVal (var h) := by
  simp only [dlGeMinNeg, DLFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
    DLFormula.eval_and, DLFormula.eval_dlLe, DLFormula.eval_not, DLFormula.eval_ofLit]
  exact exists_congr fun _ ↦ by tauto

/-- Exact `Finset.max'` correspondence for `dlGtMaxPos` (`main.tex:450-451`) on nonempty sets of
true body literals. -/
theorem dlGtMaxPos_iff_finset_max' {α ν : Type*} [DecidableEq α] (var : α → ν) (h : α)
    (ds : List (Lit α)) (M : DLInterp α ν) [DecidablePred (Lit.eval M.prop)]
    (hne : (ds.toFinset.filter (Lit.eval M.prop)).Nonempty) :
    (dlGtMaxPos var h ds).eval M ↔
      ((ds.toFinset.filter (Lit.eval M.prop)).image (fun d ↦ M.intVal (var d.atom))).max'
        (hne.image _) < M.intVal (var h) := by
  rw [dlGtMaxPos_eval, Finset.max'_lt_iff]
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, forall_exists_index, and_imp]
  constructor
  · rintro hlt _ d hd hde rfl; exact hlt d hd hde
  · intro hlt d hd hde; exact hlt _ d hd hde rfl

/-- Exact `Finset.min'` correspondence for `dlGtMinPos` (`main.tex:453-454`) on nonempty sets of
true body literals. -/
theorem dlGtMinPos_iff_finset_min' {α ν : Type*} [DecidableEq α] (var : α → ν) (h : α)
    (ds : List (Lit α)) (M : DLInterp α ν) [DecidablePred (Lit.eval M.prop)]
    (hne : (ds.toFinset.filter (Lit.eval M.prop)).Nonempty) :
    (dlGtMinPos var h ds).eval M ↔
      ((ds.toFinset.filter (Lit.eval M.prop)).image (fun d ↦ M.intVal (var d.atom))).min'
        (hne.image _) < M.intVal (var h) := by
  rw [dlGtMinPos_eval]
  set S := (ds.toFinset.filter (Lit.eval M.prop)).image (fun d ↦ M.intVal (var d.atom))
  constructor
  · rintro ⟨d, hd, hde, hlt⟩
    have hmem : M.intVal (var d.atom) ∈ S :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hde⟩, rfl⟩
    exact lt_of_le_of_lt (Finset.min'_le S _ hmem) hlt
  · intro hlt
    have hmem := Finset.min'_mem S (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨d, hdF, heq⟩
    rcases Finset.mem_filter.mp hdF with ⟨hd, hde⟩
    exact ⟨d, List.mem_toFinset.mp hd, hde, heq ▸ hlt⟩

/-! ### Exact Fixpoint Duality `DefNFFD.dual` -/

/-- Flip a valuation `I` on atoms belonging to `S` while leaving atoms outside `S` unchanged. -/
def flipOn {α : Type*} (S : Set α) (I : α → Prop) (a : α) : Prop :=
  by classical exact if a ∈ S then ¬ I a else I a

theorem flipOn_of_mem {α : Type*} {S : Set α} {I : α → Prop} {a : α} (ha : a ∈ S) :
    flipOn S I a ↔ ¬ I a := by
  classical simp [flipOn, ha]

theorem flipOn_of_not_mem {α : Type*} {S : Set α} {I : α → Prop} {a : α} (ha : a ∉ S) :
    flipOn S I a ↔ I a := by
  classical simp [flipOn, ha]

theorem flipOn_involutive {α : Type*} (S : Set α) (I : α → Prop) :
    flipOn S (flipOn S I) = I := by
  funext a
  apply propext
  by_cases ha : a ∈ S
  · rw [flipOn_of_mem ha, flipOn_of_mem ha, not_not]
  · rw [flipOn_of_not_mem ha, flipOn_of_not_mem ha]

/-- Swap `.lfp ↔ .gfp`. -/
def FixpointKind.swap : FixpointKind → FixpointKind
  | .lfp => .gfp
  | .gfp => .lfp

@[simp]
theorem FixpointKind.swap_lfp : FixpointKind.lfp.swap = .gfp := by rfl

@[simp]
theorem FixpointKind.swap_gfp : FixpointKind.gfp.swap = .lfp := by rfl

/-- Swap `.conj ↔ .disj`. -/
def DefNFKind.swap : DefNFKind → DefNFKind
  | .conj => .disj
  | .disj => .conj

@[simp]
theorem DefNFKind.swap_conj : DefNFKind.conj.swap = .disj := by rfl

@[simp]
theorem DefNFKind.swap_disj : DefNFKind.disj.swap = .conj := by rfl

/-- Flip polarity of a literal. -/
def Lit.flip {α : Type*} : Lit α → Lit α
  | .pos a => .neg a
  | .neg a => .pos a

@[simp]
theorem Lit.flip_atom {α : Type*} (l : Lit α) : l.flip.atom = l.atom := by
  cases l with
  | pos a => simp [Lit.flip, Lit.atom_pos, Lit.atom_neg]
  | neg a => simp [Lit.flip, Lit.atom_pos, Lit.atom_neg]

@[simp]
theorem Lit.flip_eval {α : Type*} (I : α → Prop) (l : Lit α) :
    l.flip.eval I ↔ ¬ l.eval I := by
  cases l with
  | pos a => simp [Lit.flip, Lit.eval_pos, Lit.eval_neg]
  | neg a => simp [Lit.flip, Lit.eval_pos, Lit.eval_neg]

/-- Dualize a `DefNFRule` relative to a set `S` of defined atoms: swap `.conj ↔ .disj`, keep
literals with atoms in `S` unchanged, and negate literals with atoms outside `S`. -/
noncomputable def DefNFRule.dual {α : Type*} (S : Set α) (r : DefNFRule α) : DefNFRule α :=
  by
    classical
    exact ⟨r.head, r.kind.swap, r.lits.map fun l ↦ if l.atom ∈ S then l else l.flip⟩

/-- Dualize a `DefNFFD` relative to a set `S` of enclosing defined atoms: swap `.lfp ↔ .gfp` and
dualize every rule recursively. -/
noncomputable def DefNFFD.dual {α : Type*} (S : Set α) : DefNFFD α → DefNFFD α
  | .mk k rs ds => .mk k.swap (rs.map (DefNFRule.dual S)) (ds.map (DefNFFD.dual S))

theorem DefNFRule.dual_head {α : Type*} (S : Set α) (r : DefNFRule α) :
    (r.dual S).head = r.head := by
  unfold DefNFRule.dual; rfl

theorem DefNFRule.dual_kind {α : Type*} (S : Set α) (r : DefNFRule α) :
    (r.dual S).kind = r.kind.swap := by
  unfold DefNFRule.dual; rfl

theorem DefNFRule.mem_dual_lits {α : Type*} (S : Set α) (r : DefNFRule α) (l' : Lit α) :
    l' ∈ (r.dual S).lits ↔
      ∃ l ∈ r.lits, (by classical exact if l.atom ∈ S then l else l.flip) = l' := by
  classical
  simp [DefNFRule.dual]

theorem DefNFFD.dual_mk {α : Type*} (S : Set α) (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).dual S =
      .mk k.swap (rs.map (DefNFRule.dual S)) (ds.map (DefNFFD.dual S)) := by
  rw [dual]

theorem DefNFRule.dual_eval {α : Type*} {S : Set α} {r : DefNFRule α}
    (hpos : ∀ l ∈ r.lits, l.atom ∈ S → l.isPos = true) (I : α → Prop) :
    (r.dual S).eval (flipOn S I) ↔ ¬ r.eval I := by
  classical
  have hlit : ∀ l ∈ r.lits,
      (if l.atom ∈ S then l else l.flip).eval (flipOn S I) ↔ ¬ l.eval I := by
    intro l hl
    by_cases hm : l.atom ∈ S
    · simp only [hm, ↓reduceIte]
      cases l with
      | pos a =>
        rw [Lit.atom_pos] at hm
        rw [Lit.eval_pos, Lit.eval_pos, flipOn_of_mem hm]
      | neg a =>
        have hp := hpos (.neg a) hl hm
        rw [Lit.isPos_neg] at hp
        exact Bool.false_ne_true hp |>.elim
    · simp only [hm, ↓reduceIte, Lit.flip_eval]
      cases l with
      | pos a =>
        rw [Lit.atom_pos] at hm
        rw [Lit.eval_pos, Lit.eval_pos, flipOn_of_not_mem hm]
      | neg a =>
        rw [Lit.atom_neg] at hm
        rw [Lit.eval_neg, Lit.eval_neg, flipOn_of_not_mem hm]
  cases r with
  | mk h k ls =>
    cases k
    · rw [DefNFRule.eval_of_kind_conj I rfl,
        DefNFRule.eval_of_kind_disj (flipOn S I) (by rw [DefNFRule.dual_kind]; rfl)]
      push Not
      constructor
      · rintro ⟨l', hl', hev⟩
        rcases (DefNFRule.mem_dual_lits S _ l').mp hl' with ⟨l, hl, rfl⟩
        exact ⟨l, hl, (hlit l hl).mp hev⟩
      · rintro ⟨l, hl, hnev⟩
        exact ⟨_, (DefNFRule.mem_dual_lits S _ _).mpr ⟨l, hl, rfl⟩, (hlit l hl).mpr hnev⟩
    · rw [DefNFRule.eval_of_kind_disj I rfl,
        DefNFRule.eval_of_kind_conj (flipOn S I) (by rw [DefNFRule.dual_kind]; rfl)]
      push Not
      constructor
      · intro hall l hl
        exact (hlit l hl).mp (hall _ ((DefNFRule.mem_dual_lits S _ _).mpr ⟨l, hl, rfl⟩))
      · intro hall l' hl'
        rcases (DefNFRule.mem_dual_lits S _ l').mp hl' with ⟨l, hl, rfl⟩
        exact (hlit l hl).mpr (hall l hl)

theorem DefNFFD.dual_allRules {α : Type*} (S : Set α) (D : DefNFFD α) :
    (D.dual S).allRules = D.allRules.map (DefNFRule.dual S) := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    rw [dual_mk, DefNFFD.allRules_mk, DefNFFD.allRules_mk, List.map_append, List.map_flatten,
      List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left (fun d hd ↦ ih d hd)

theorem DefNFFD.dual_localAtoms {α : Type*} (S : Set α) (D : DefNFFD α) :
    (D.dual S).toPropFD.localAtoms = D.toPropFD.localAtoms := by
  cases D with
  | mk k rs ds =>
    ext a
    rw [dual_mk, DefNFFD.toPropFD_mk, DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk,
      PropFD.mem_localAtoms_mk]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hhd⟩
      rw [DefNFRule.toPropRule_head, DefNFRule.dual_head] at hhd
      exact ⟨r.toPropRule, ⟨r, hr, rfl⟩, (DefNFRule.toPropRule_head r).trans hhd⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hhd⟩
      rw [DefNFRule.toPropRule_head] at hhd
      exact ⟨(r.dual S).toPropRule, ⟨r.dual S, ⟨r, hr, rfl⟩, rfl⟩,
        (DefNFRule.toPropRule_head _).trans ((DefNFRule.dual_head S r).trans hhd)⟩

theorem DefNFFD.dual_definedAtoms {α : Type*} (S : Set α) (D : DefNFFD α) :
    (D.dual S).toPropFD.definedAtoms = D.toPropFD.definedAtoms := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    ext a
    rw [dual_mk, DefNFFD.toPropFD_mk, DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk,
      PropFD.mem_definedAtoms_mk]
    simp only [List.mem_map]
    constructor
    · rintro (⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hhd⟩ | ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, hmem⟩)
      · rw [DefNFRule.toPropRule_head, DefNFRule.dual_head] at hhd
        exact Or.inl ⟨r.toPropRule, ⟨r, hr, rfl⟩, (DefNFRule.toPropRule_head r).trans hhd⟩
      · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, (ih d hd ▸ hmem)⟩
    · rintro (⟨_, ⟨r, hr, rfl⟩, hhd⟩ | ⟨_, ⟨d, hd, rfl⟩, hmem⟩)
      · rw [DefNFRule.toPropRule_head] at hhd
        exact Or.inl ⟨(r.dual S).toPropRule, ⟨r.dual S, ⟨r, hr, rfl⟩, rfl⟩,
          (DefNFRule.toPropRule_head _).trans ((DefNFRule.dual_head S r).trans hhd)⟩
      · exact Or.inr ⟨(d.dual S).toPropFD, ⟨d.dual S, ⟨d, hd, rfl⟩, rfl⟩,
          (ih d hd).symm ▸ hmem⟩

theorem DefNFFD.dual_occursAtom {α : Type*} (S : Set α) (D : DefNFFD α) (a : α) :
    (D.dual S).toPropFD.OccursAtom a ↔ D.toPropFD.OccursAtom a := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    classical
    rw [dual_mk, DefNFFD.toPropFD_mk, DefNFFD.toPropFD_mk, PropFD.occursAtom_mk,
      PropFD.occursAtom_mk]
    simp only [List.mem_map]
    constructor
    · rintro (⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hhd | hocc⟩ | ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, hocc⟩)
      · left
        refine ⟨r.toPropRule, ⟨r, hr, rfl⟩, Or.inl ?_⟩
        rw [DefNFRule.toPropRule_head, DefNFRule.dual_head] at hhd
        exact (DefNFRule.toPropRule_head r).trans hhd
      · left
        refine ⟨r.toPropRule, ⟨r, hr, rfl⟩, Or.inr ?_⟩
        rw [PropFormula.occurs_iff, DefNFRule.toPropRule_occursWithPol,
          DefNFRule.toPropRule_occursWithPol] at hocc ⊢
        have hEx : ∃ l' ∈ (r.dual S).lits, l'.atom = a := by
          cases hocc with
          | inl h1 => rcases h1 with ⟨l', hl', _, hAt⟩; exact ⟨l', hl', hAt⟩
          | inr h2 => rcases h2 with ⟨l', hl', _, hAt⟩; exact ⟨l', hl', hAt⟩
        rcases hEx with ⟨l', hl', hAt⟩
        rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
        have haEq : (if l.atom ∈ S then l else l.flip).atom = l.atom := by split_ifs <;> simp
        rw [haEq] at hAt
        cases l with
        | pos b =>
          rw [Lit.atom_pos] at hAt
          exact Or.inl ⟨.pos b, hl, (Lit.isPos_pos b).symm, (Lit.atom_pos b).trans hAt⟩
        | neg b =>
          rw [Lit.atom_neg] at hAt
          exact Or.inr ⟨.neg b, hl, (Lit.isPos_neg b).symm, (Lit.atom_neg b).trans hAt⟩
      · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, (ih d hd).mp hocc⟩
    · rintro (⟨_, ⟨r, hr, rfl⟩, hhd | hocc⟩ | ⟨_, ⟨d, hd, rfl⟩, hocc⟩)
      · left
        refine ⟨(r.dual S).toPropRule, ⟨r.dual S, ⟨r, hr, rfl⟩, rfl⟩, Or.inl ?_⟩
        rw [DefNFRule.toPropRule_head] at hhd
        exact (DefNFRule.toPropRule_head _).trans ((DefNFRule.dual_head S r).trans hhd)
      · left
        refine ⟨(r.dual S).toPropRule, ⟨r.dual S, ⟨r, hr, rfl⟩, rfl⟩, Or.inr ?_⟩
        rw [PropFormula.occurs_iff, DefNFRule.toPropRule_occursWithPol,
          DefNFRule.toPropRule_occursWithPol] at hocc ⊢
        have hEx : ∃ l ∈ r.lits, l.atom = a := by
          cases hocc with
          | inl h1 => rcases h1 with ⟨l, hl, _, hAt⟩; exact ⟨l, hl, hAt⟩
          | inr h2 => rcases h2 with ⟨l, hl, _, hAt⟩; exact ⟨l, hl, hAt⟩
        rcases hEx with ⟨l, hl, hAt⟩
        let l' := if l.atom ∈ S then l else l.flip
        have hl' : l' ∈ (r.dual S).lits := (DefNFRule.mem_dual_lits S r l').mpr ⟨l, hl, rfl⟩
        have haEq : l'.atom = a := by dsimp only [l']; split_ifs <;> simp [hAt]
        cases hl'eq : l' with
        | pos b =>
          rw [hl'eq] at hl' haEq
          rw [Lit.atom_pos] at haEq
          exact Or.inl ⟨.pos b, hl', (Lit.isPos_pos b).symm, (Lit.atom_pos b).trans haEq⟩
        | neg b =>
          rw [hl'eq] at hl' haEq
          rw [Lit.atom_neg] at haEq
          exact Or.inr ⟨.neg b, hl', (Lit.isPos_neg b).symm, (Lit.atom_neg b).trans haEq⟩
      · exact Or.inr ⟨(d.dual S).toPropFD, ⟨d.dual S, ⟨d, hd, rfl⟩, rfl⟩, (ih d hd).mpr hocc⟩

theorem DefNFFD.dual_openAtoms {α : Type*} (S : Set α) (D : DefNFFD α) :
    (D.dual S).toPropFD.openAtoms = D.toPropFD.openAtoms := by
  ext a
  simp only [PropFD.mem_openAtoms_iff, dual_occursAtom, dual_definedAtoms]

theorem DefNFFD.dual_occursWithPol_of_mem {α : Type*} {S : Set α} (D : DefNFFD α) (pol : Bool)
    {a : α} (ha : a ∈ S) :
    (D.dual S).toPropFD.OccursWithPol pol a ↔ D.toPropFD.OccursWithPol pol a := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    classical
    rw [dual_mk, DefNFFD.toPropFD_mk, DefNFFD.toPropFD_mk, PropFD.occursWithPol_mk,
      PropFD.occursWithPol_mk]
    simp only [List.mem_map]
    constructor
    · rintro (⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hpol⟩ | ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, hpol⟩)
      · left
        refine ⟨r.toPropRule, ⟨r, hr, rfl⟩, ?_⟩
        rw [DefNFRule.toPropRule_occursWithPol] at hpol ⊢
        rcases hpol with ⟨l', hl', hEq, hAt⟩
        rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
        have hAt' : l.atom = a := by
          by_cases hm : l.atom ∈ S
          · simpa [hm] using hAt
          · simp only [hm, ↓reduceIte, Lit.flip_atom] at hAt
            exact hAt
        rw [hAt'] at hEq
        simp only [ha, ↓reduceIte] at hEq
        exact ⟨l, hl, hEq, hAt'⟩
      · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, (ih d hd).mp hpol⟩
    · rintro (⟨_, ⟨r, hr, rfl⟩, hpol⟩ | ⟨_, ⟨d, hd, rfl⟩, hpol⟩)
      · left
        refine ⟨(r.dual S).toPropRule, ⟨r.dual S, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
        rw [DefNFRule.toPropRule_occursWithPol] at hpol ⊢
        rcases hpol with ⟨l, hl, hEq, hAt⟩
        refine ⟨if l.atom ∈ S then l else l.flip,
          (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩, ?_, ?_⟩
        · simp [hAt, ha, hEq]
        · simp [hAt, ha]
      · exact Or.inr ⟨(d.dual S).toPropFD, ⟨d.dual S, ⟨d, hd, rfl⟩, rfl⟩, (ih d hd).mpr hpol⟩

/-- `DefNFFD.dual S` preserves well-formedness whenever `D.definedAtoms ⊆ S`. -/
theorem DefNFFD.dual_wellFormed {α : Type*} {S : Set α} {D : DefNFFD α}
    (hWF : D.WellFormed) (hSub : D.toPropFD.definedAtoms ⊆ S) :
    (D.dual S).WellFormed := by
  have h1 : (D.dual S).toPropFD.WellFormed := by
    induction D using DefNFFD.ind with
    | hmk k rs ds ih =>
      have hWFD := (PropFD.wellFormed_mk ..).mp
        (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hWF)
      rw [dual_mk, DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro d' hd'
        rcases List.mem_map.mp hd' with ⟨_, hd'', rfl⟩
        rcases List.mem_map.mp hd'' with ⟨d, hd, rfl⟩
        have hdSub : d.toPropFD.definedAtoms ⊆ S := by
          intro x hx
          exact hSub (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
            (Or.inr ⟨d.toPropFD, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩))
        exact ih d hd (DefNFFD.wellFormed_subdef hWF hd) hdSub
      · intro a ha
        rw [← DefNFFD.toPropFD_mk, ← dual_mk] at ha ⊢
        have haOrig : a ∈ (DefNFFD.mk k rs ds).toPropFD.definedAtoms :=
          (dual_definedAtoms S (.mk k rs ds)) ▸ ha
        rw [dual_occursWithPol_of_mem (.mk k rs ds) false (hSub haOrig), DefNFFD.toPropFD_mk]
        exact hWFD.2.1 a (DefNFFD.toPropFD_mk .. ▸ haOrig)
      · intro d' hd'
        rcases List.mem_map.mp hd' with ⟨_, hd'', rfl⟩
        rcases List.mem_map.mp hd'' with ⟨d, hd, rfl⟩
        rw [← DefNFFD.toPropFD_mk, ← dual_mk, dual_localAtoms, dual_definedAtoms,
          DefNFFD.toPropFD_mk]
        exact hWFD.2.2.1 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩)
      · rw [List.pairwise_map, List.pairwise_map]
        have hPw := hWFD.2.2.2.1
        rw [List.pairwise_map] at hPw
        exact hPw.imp fun {d₁ d₂} h ↦ by
          rw [dual_definedAtoms, dual_definedAtoms]; exact h
      · intro d' hd'
        rcases List.mem_map.mp hd' with ⟨_, hd'', rfl⟩
        rcases List.mem_map.mp hd'' with ⟨d, hd, rfl⟩
        rw [← DefNFFD.toPropFD_mk, ← dual_mk, dual_openAtoms, dual_openAtoms, dual_localAtoms,
          DefNFFD.toPropFD_mk]
        exact hWFD.2.2.2.2 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩)
  rw [DefNFFD.wellFormed_iff]
  refine ⟨h1, ?_⟩
  rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, dual_allRules, List.map_map,
    List.map_map]
  have hU := DefNFFD.wellFormed_uniqueHeads hWF
  rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, List.map_map] at hU
  simpa only [Function.comp_def, DefNFRule.toPropRule_head, DefNFRule.dual_head] using hU

/-- In any `DefNFFD` without negative occurrences of `S`, every literal in every rule of `D` whose
atom lies in `S` is positive. -/
theorem DefNFFD.rule_lits_pos_of_noNeg {α : Type*} {S : Set α} {D : DefNFFD α}
    (hNoNeg : ∀ a ∈ S, ¬ D.toPropFD.OccursWithPol false a)
    {r : DefNFRule α} (hr : r ∈ D.allRules) {l : Lit α} (hl : l ∈ r.lits) (hS : l.atom ∈ S) :
    l.isPos = true := by
  by_contra hneg
  have hfalse : l.isPos = false := Bool.eq_false_iff.mpr hneg
  apply hNoNeg l.atom hS
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    rw [DefNFFD.allRules_mk, List.mem_append] at hr
    rw [DefNFFD.toPropFD_mk, PropFD.occursWithPol_mk]
    rcases hr with hrL | hrSub
    · left
      exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hrL, rfl⟩,
        (DefNFRule.toPropRule_occursWithPol r false l.atom).mpr ⟨l, hl, hfalse.symm, rfl⟩⟩
    · rcases List.mem_flatten.mp hrSub with ⟨_, hdMem, hrd⟩
      rcases List.mem_map.mp hdMem with ⟨d, hd, rfl⟩
      right
      refine ⟨d.toPropFD, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
      have hNoNegD : ∀ a ∈ S, ¬ d.toPropFD.OccursWithPol false a := by
        intro a ha hocc
        exact hNoNeg a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
          (Or.inr ⟨d.toPropFD, List.mem_map.mpr ⟨d, hd, rfl⟩, hocc⟩))
      exact ih d hd hNoNegD hrd

/-- Exact fixpoint complement duality: `(D.dual S).val (flipOn S I)` is the complement of
`D.val I` whenever `D.definedAtoms ⊆ S` and no atom of `S` occurs negatively in `D`. -/
theorem DefNFFD.dual_val {α : Type*} {S : Set α} {D : DefNFFD α} (hWF : D.WellFormed)
    (hSub : D.toPropFD.definedAtoms ⊆ S)
    (hNoNeg : ∀ a ∈ S, ¬ D.toPropFD.OccursWithPol false a) (I : α → Prop)
    (a : D.toPropFD.definedAtoms) :
    (⟨a.1, (dual_definedAtoms S D).symm ▸ a.2⟩ : (D.dual S).toPropFD.definedAtoms) ∈
        (D.dual S).toPropFD.val (flipOn S I) ↔
      a ∉ D.toPropFD.val I := by
  have hmain : ∀ (D : DefNFFD α), D.WellFormed → D.toPropFD.definedAtoms ⊆ S →
      (∀ a ∈ S, ¬ D.toPropFD.OccursWithPol false a) → ∀ (I : α → Prop)
      (a : D.toPropFD.definedAtoms),
      (⟨a.1, (dual_definedAtoms S D).symm ▸ a.2⟩ : (D.dual S).toPropFD.definedAtoms) ∈
          (D.dual S).toPropFD.val (flipOn S I) ↔
        a ∉ D.toPropFD.val I := by
    intro D
    induction D using DefNFFD.ind with
    | hmk k rs ds ih =>
      intro hWF' hSub' hNoNeg' I
      have hWFd : ((DefNFFD.mk k rs ds).dual S).WellFormed := dual_wellFormed hWF' hSub'
      have hWF'p := DefNFFD.wellFormed_toPropFD hWF'
      have hWFdp := DefNFFD.wellFormed_toPropFD hWFd
      have hWF'1 := (PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWF'p)
      have hWFd1 := (PropFD.wellFormed_mk ..).mp
        (DefNFFD.toPropFD_mk .. ▸ DefNFFD.dual_mk .. ▸ hWFdp)
      have hNoNegD : ∀ d ∈ ds, ∀ a ∈ S, ¬ d.toPropFD.OccursWithPol false a := by
        intro d hd a ha hocc
        exact hNoNeg' a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
          (Or.inr ⟨d.toPropFD, List.mem_map.mpr ⟨d, hd, rfl⟩, hocc⟩))
      have hSubD : ∀ d ∈ ds, d.toPropFD.definedAtoms ⊆ S := by
        intro d hd x hx
        exact hSub' (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
          (Or.inr ⟨d.toPropFD, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩))
      let complMap : Set (DefNFFD.mk k rs ds).toPropFD.definedAtoms →
          Set ((DefNFFD.mk k rs ds).dual S).toPropFD.definedAtoms :=
        fun X ↦ { b | (⟨b.1, (dual_definedAtoms S (.mk k rs ds)) ▸ b.2⟩ :
          (DefNFFD.mk k rs ds).toPropFD.definedAtoms) ∉ X }
      have hop : ∀ X (a : (DefNFFD.mk k rs ds).toPropFD.definedAtoms),
          (⟨a.1, (dual_definedAtoms S (.mk k rs ds)).symm ▸ a.2⟩ :
              ((DefNFFD.mk k rs ds).dual S).toPropFD.definedAtoms) ∈
            ((DefNFFD.mk k rs ds).dual S).toPropFD.op hWFdp
              (flipOn S I) (complMap X) ↔
          a ∉ (DefNFFD.mk k rs ds).toPropFD.op hWF'p I X := by
        intro X a
        rw [PropFD.op_apply, PropFD.op_apply]
        let Xloc := PropFD.restrictSet
          (PropFD.localAtoms_subset_definedAtoms (DefNFFD.mk k rs ds).toPropFD) X
        let XlocD := PropFD.restrictSet
          (PropFD.localAtoms_subset_definedAtoms ((DefNFFD.mk k rs ds).dual S).toPropFD)
          (complMap X)
        have hOverEq : PropFD.overrideVal (flipOn S I) XlocD =
            flipOn S (PropFD.overrideVal I Xloc) := by
          funext x
          apply propext
          by_cases hxL : x ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms
          · have hxLD : x ∈ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms :=
              (dual_localAtoms S _).symm ▸ hxL
            have hxS : x ∈ S := hSub' (PropFD.localAtoms_subset_definedAtoms _ hxL)
            rw [PropFD.overrideVal_of_mem _ _ hxLD, flipOn_of_mem hxS,
              PropFD.overrideVal_of_mem _ _ hxL]
            dsimp only [XlocD, Xloc]
            rw [PropFD.mem_restrictSet, PropFD.mem_restrictSet]
            rfl
          · have hxLD : x ∉ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms := by
              rwa [dual_localAtoms]
            rw [PropFD.overrideVal_of_not_mem _ _ hxLD]
            by_cases hxS : x ∈ S
            · rw [flipOn_of_mem hxS, flipOn_of_mem hxS, PropFD.overrideVal_of_not_mem _ _ hxL]
            · rw [flipOn_of_not_mem hxS, flipOn_of_not_mem hxS,
                PropFD.overrideVal_of_not_mem _ _ hxL]
        have hOpLocOrig : ∀ (b : (DefNFFD.mk k rs ds).toPropFD.definedAtoms),
            b.1 ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms →
            (b ∈ (DefNFFD.mk k rs ds).toPropFD.opFun I X ↔
              PropFD.evalRuleList (rs.map DefNFRule.toPropRule)
                (PropFD.overrideVal (PropFD.applySubdefsVal (ds.map toPropFD) I
                  (PropFD.overrideVal I Xloc)) Xloc) b.1) := by
          have hgen : ∀ (P : PropFD α) (heq : P = .mk k (rs.map DefNFRule.toPropRule)
              (ds.map toPropFD)) (Y : Set P.definedAtoms) (b : P.definedAtoms),
              b.1 ∈ P.localAtoms →
              (b ∈ P.opFun I Y ↔ PropFD.evalRuleList (rs.map DefNFRule.toPropRule)
                (PropFD.overrideVal (PropFD.applySubdefsVal (ds.map toPropFD) I
                  (PropFD.overrideVal I
                    (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)))
                  (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) b.1) := by
            rintro _ rfl Y b hbL; exact PropFD.opFun_local I Y b hbL
          exact hgen _ (DefNFFD.toPropFD_mk ..) X
        have hOpLocDual : ∀ (b : ((DefNFFD.mk k rs ds).dual S).toPropFD.definedAtoms),
            b.1 ∈ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms →
            (b ∈ ((DefNFFD.mk k rs ds).dual S).toPropFD.opFun (flipOn S I) (complMap X) ↔
              PropFD.evalRuleList ((rs.map (DefNFRule.dual S)).map DefNFRule.toPropRule)
                (PropFD.overrideVal (PropFD.applySubdefsVal ((ds.map (dual S)).map toPropFD)
                  (flipOn S I) (PropFD.overrideVal (flipOn S I) XlocD)) XlocD) b.1) := by
          have hgen : ∀ (P : PropFD α)
              (heq : P = .mk k.swap ((rs.map (DefNFRule.dual S)).map DefNFRule.toPropRule)
                ((ds.map (dual S)).map toPropFD))
              (Y : Set P.definedAtoms) (b : P.definedAtoms),
              b.1 ∈ P.localAtoms →
              (b ∈ P.opFun (flipOn S I) Y ↔
                PropFD.evalRuleList ((rs.map (DefNFRule.dual S)).map DefNFRule.toPropRule)
                  (PropFD.overrideVal (PropFD.applySubdefsVal ((ds.map (dual S)).map toPropFD)
                    (flipOn S I) (PropFD.overrideVal (flipOn S I)
                      (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)))
                    (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) b.1) := by
            rintro _ rfl Y b hbL; exact PropFD.opFun_local (flipOn S I) Y b hbL
          exact hgen _ (by rw [dual_mk, DefNFFD.toPropFD_mk]) (complMap X)
        by_cases haL : a.1 ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms
        · have haLD : a.1 ∈ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms :=
            (dual_localAtoms S _).symm ▸ haL
          rw [hOpLocOrig a haL, hOpLocDual ⟨a.1, (dual_definedAtoms S _).symm ▸ a.2⟩ haLD]
          have hStepEq :
              PropFD.overrideVal
                (PropFD.applySubdefsVal ((ds.map (dual S)).map toPropFD)
                  (flipOn S I) (PropFD.overrideVal (flipOn S I) XlocD)) XlocD =
              flipOn S (PropFD.overrideVal
                (PropFD.applySubdefsVal (ds.map toPropFD) I
                  (PropFD.overrideVal I Xloc)) Xloc) := by
            funext x
            apply propext
            by_cases hxL : x ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms
            · have hxLD : x ∈ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms :=
                (dual_localAtoms S _).symm ▸ hxL
              have hxS : x ∈ S := hSub' (PropFD.localAtoms_subset_definedAtoms _ hxL)
              rw [PropFD.overrideVal_of_mem _ _ hxLD, flipOn_of_mem hxS,
                PropFD.overrideVal_of_mem _ _ hxL]
              dsimp only [XlocD, Xloc]
              rw [PropFD.mem_restrictSet, PropFD.mem_restrictSet]; rfl
            · have hxLD : x ∉ ((DefNFFD.mk k rs ds).dual S).toPropFD.localAtoms := by
                rwa [dual_localAtoms]
              rw [PropFD.overrideVal_of_not_mem _ _ hxLD]
              by_cases hxSub : ∃ d ∈ ds, x ∈ d.toPropFD.definedAtoms
              · rcases hxSub with ⟨d, hd, hxd⟩
                have hxdD : x ∈ (d.dual S).toPropFD.definedAtoms :=
                  (dual_definedAtoms S d).symm ▸ hxd
                have hxS : x ∈ S := hSubD d hd hxd
                rw [flipOn_of_mem hxS, PropFD.overrideVal_of_not_mem _ _ hxL,
                  PropFD.applySubdefsVal_of_mem hWFd1.2.2.2.1 _ _
                    (List.mem_map.mpr ⟨d.dual S, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩) hxdD,
                  PropFD.applySubdefsVal_of_mem hWF'1.2.2.2.1 _ _
                    (List.mem_map.mpr ⟨d, hd, rfl⟩) hxd, hOverEq]
                exact ih d hd (DefNFFD.wellFormed_subdef hWF' hd) (hSubD d hd) (hNoNegD d hd)
                  (PropFD.overrideVal I Xloc) ⟨x, hxd⟩
              · push Not at hxSub
                have hxSubP : ∀ d' ∈ ds.map toPropFD, x ∉ d'.definedAtoms := by
                  rintro _ hd' hm
                  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
                  exact hxSub d hd hm
                have hxSubD : ∀ d' ∈ (ds.map (dual S)).map toPropFD, x ∉ d'.definedAtoms := by
                  rintro _ hd' hm
                  rcases List.mem_map.mp hd' with ⟨_, hd'', rfl⟩
                  rcases List.mem_map.mp hd'' with ⟨d, hd, rfl⟩
                  exact hxSub d hd ((dual_definedAtoms S d) ▸ hm)
                rw [PropFD.applySubdefsVal_of_not_mem _ _ _ hxSubD]
                by_cases hxS : x ∈ S
                · rw [flipOn_of_mem hxS, flipOn_of_mem hxS, PropFD.overrideVal_of_not_mem _ _ hxL,
                    PropFD.applySubdefsVal_of_not_mem _ _ _ hxSubP]
                · rw [flipOn_of_not_mem hxS, flipOn_of_not_mem hxS,
                    PropFD.overrideVal_of_not_mem _ _ hxL,
                    PropFD.applySubdefsVal_of_not_mem _ _ _ hxSubP]
          have haL' : a.1 ∈ (PropFD.mk k (rs.map DefNFRule.toPropRule)
              (ds.map toPropFD)).localAtoms := DefNFFD.toPropFD_mk .. ▸ haL
          rcases (PropFD.mem_localAtoms_mk ..).mp haL' with ⟨_, hrMem, hrHead⟩
          rcases List.mem_map.mp hrMem with ⟨r, hr, rfl⟩
          rw [DefNFRule.toPropRule_head] at hrHead
          have hEvalOrig : ∀ V, PropFD.evalRuleList (rs.map DefNFRule.toPropRule) V a.1 ↔
              r.eval V := by
            intro V
            rw [PropFD.evalRuleList_iff]
            constructor
            · rintro ⟨_, hr', hhd', hbd'⟩
              rcases List.mem_map.mp hr' with ⟨r', hr'm, rfl⟩
              rw [DefNFRule.toPropRule_head] at hhd'
              have heq := DefNFFD.rule_eq_of_head_eq hWF'
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr'm)
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
                (hhd'.trans hrHead.symm)
              subst heq
              exact (DefNFRule.toPropRule_eval _ r').mp hbd'
            · intro hev
              exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hr, rfl⟩,
                (DefNFRule.toPropRule_head r).trans hrHead, (DefNFRule.toPropRule_eval _ r).mpr hev⟩
          have hEvalDual : ∀ V,
              PropFD.evalRuleList ((rs.map (DefNFRule.dual S)).map DefNFRule.toPropRule) V a.1 ↔
                (r.dual S).eval V := by
            intro V
            rw [PropFD.evalRuleList_iff]
            constructor
            · rintro ⟨_, hr', hhd', hbd'⟩
              rcases List.mem_map.mp hr' with ⟨r', hr'm, rfl⟩
              rw [DefNFRule.toPropRule_head] at hhd'
              have heq := DefNFFD.rule_eq_of_head_eq hWFd
                (by rw [dual_mk, DefNFFD.allRules_mk]; exact List.mem_append_left _ hr'm)
                (by
                  rw [dual_mk, DefNFFD.allRules_mk]
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
                ((hhd'.trans hrHead.symm).trans (DefNFRule.dual_head S r).symm)
              rw [heq] at hbd'
              exact (DefNFRule.toPropRule_eval _ _).mp hbd'
            · intro hev
              exact ⟨(r.dual S).toPropRule,
                List.mem_map.mpr ⟨r.dual S, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩,
                (DefNFRule.toPropRule_head _).trans ((DefNFRule.dual_head S r).trans hrHead),
                (DefNFRule.toPropRule_eval _ _).mpr hev⟩
          rw [hEvalDual, hEvalOrig, hStepEq]
          exact DefNFRule.dual_eval (fun l hl hS ↦
            DefNFFD.rule_lits_pos_of_noNeg hNoNeg'
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hS) _
        · have haD' : a.1 ∈ (PropFD.mk k (rs.map DefNFRule.toPropRule)
              (ds.map toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ a.2
          rcases (PropFD.mem_definedAtoms_mk ..).mp haD' with h1 | ⟨_, hdMem, had⟩
          · have hmemL : a.1 ∈ (PropFD.mk k (rs.map DefNFRule.toPropRule)
                (ds.map toPropFD)).localAtoms := (PropFD.mem_localAtoms_mk ..).mpr h1
            exact False.elim (haL ((congrArg PropFD.localAtoms
              (DefNFFD.toPropFD_mk k rs ds)).symm ▸ hmemL))
          · rcases List.mem_map.mp hdMem with ⟨d, hd, rfl⟩
            have hadD : a.1 ∈ (d.dual S).toPropFD.definedAtoms :=
              (dual_definedAtoms S d).symm ▸ had
            have hOpSubOrig :
                a ∈ (DefNFFD.mk k rs ds).toPropFD.opFun I X ↔
                  ⟨a.1, had⟩ ∈ d.toPropFD.val (PropFD.overrideVal I Xloc) := by
              have hgen : ∀ (P : PropFD α)
                  (heq : P = .mk k (rs.map DefNFRule.toPropRule) (ds.map toPropFD))
                  (hWFP : P.WellFormed) (Y : Set P.definedAtoms) (hb : a.1 ∈ P.definedAtoms),
                  (⟨a.1, hb⟩ : P.definedAtoms) ∈ P.opFun I Y ↔
                    ⟨a.1, had⟩ ∈ d.toPropFD.val (PropFD.overrideVal I
                      (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) := by
                rintro _ rfl hWFP Y hb
                exact PropFD.opFun_subdef hWFP I Y (List.mem_map.mpr ⟨d, hd, rfl⟩) ⟨a.1, had⟩
              exact hgen _ (DefNFFD.toPropFD_mk ..) hWF'p X a.2
            have hOpSubDual :
                (⟨a.1, (dual_definedAtoms S _).symm ▸ a.2⟩ :
                    ((DefNFFD.mk k rs ds).dual S).toPropFD.definedAtoms) ∈
                  ((DefNFFD.mk k rs ds).dual S).toPropFD.opFun (flipOn S I) (complMap X) ↔
                ⟨a.1, hadD⟩ ∈ (d.dual S).toPropFD.val (PropFD.overrideVal (flipOn S I) XlocD) := by
              have hgen : ∀ (P : PropFD α)
                  (heq : P = .mk k.swap ((rs.map (DefNFRule.dual S)).map DefNFRule.toPropRule)
                    ((ds.map (dual S)).map toPropFD))
                  (hWFP : P.WellFormed) (Y : Set P.definedAtoms) (hb : a.1 ∈ P.definedAtoms),
                  (⟨a.1, hb⟩ : P.definedAtoms) ∈ P.opFun (flipOn S I) Y ↔
                    ⟨a.1, hadD⟩ ∈ (d.dual S).toPropFD.val (PropFD.overrideVal (flipOn S I)
                      (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) := by
                rintro _ rfl hWFP Y hb
                exact PropFD.opFun_subdef hWFP (flipOn S I) Y
                  (List.mem_map.mpr ⟨d.dual S, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩) ⟨a.1, hadD⟩
              exact hgen _ (by rw [dual_mk, DefNFFD.toPropFD_mk]) hWFdp
                (complMap X) ((dual_definedAtoms S _).symm ▸ a.2)
            rw [hOpSubOrig, hOpSubDual, hOverEq]
            exact ih d hd (DefNFFD.wellFormed_subdef hWF' hd) (hSubD d hd) (hNoNegD d hd)
              (PropFD.overrideVal I Xloc) ⟨a.1, had⟩
      have hopEq : ∀ X,
          ((DefNFFD.mk k rs ds).dual S).toPropFD.op hWFdp
              (flipOn S I) (complMap X) =
            complMap ((DefNFFD.mk k rs ds).toPropFD.op hWF'p I X) := by
        intro X
        ext ⟨x, hx⟩
        exact hop X ⟨x, (dual_definedAtoms S (.mk k rs ds)) ▸ hx⟩
      have hValEq : ((DefNFFD.mk k rs ds).dual S).toPropFD.val (flipOn S I) =
          complMap ((DefNFFD.mk k rs ds).toPropFD.val I) := by
        cases k with
        | lfp =>
          have hkOrig : (DefNFFD.mk .lfp rs ds).toPropFD.kind = .lfp := by
            rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
          have hkDual : ((DefNFFD.mk .lfp rs ds).dual S).toPropFD.kind = .gfp := by
            rw [dual_mk, DefNFFD.toPropFD_mk, PropFD.kind_mk, FixpointKind.swap_lfp]
          rw [PropFD.val_eq_gfp _ hWFdp _ hkDual,
            PropFD.val_eq_lfp _ hWF'p _ hkOrig]
          apply le_antisymm
          · intro ⟨x, hx⟩ hmem
            change (⟨x, (dual_definedAtoms S (.mk .lfp rs ds)) ▸ hx⟩ :
              (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) ∉
                OrderHom.lfp ((DefNFFD.mk .lfp rs ds).toPropFD.op hWF'p I)
            let U : Set (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
              { b | (⟨b.1, (dual_definedAtoms S (.mk .lfp rs ds)).symm ▸ b.2⟩ :
                  ((DefNFFD.mk .lfp rs ds).dual S).toPropFD.definedAtoms) ∉
                OrderHom.gfp (((DefNFFD.mk .lfp rs ds).dual S).toPropFD.op
                  hWFdp (flipOn S I)) }
            have hCU : complMap U =
                OrderHom.gfp (((DefNFFD.mk .lfp rs ds).dual S).toPropFD.op
                  hWFdp (flipOn S I)) := by
              ext ⟨y, hy⟩; simp [complMap, U]
            have hle : OrderHom.lfp
                ((DefNFFD.mk .lfp rs ds).toPropFD.op hWF'p I) ≤ U := by
              apply OrderHom.lfp_le
              intro y hy hyNot
              have hFix := (((DefNFFD.mk .lfp rs ds).dual S).toPropFD.op
                hWFdp (flipOn S I)).map_gfp
              rw [← hCU, hopEq U] at hFix
              have hyMem : (⟨y.1, (dual_definedAtoms S _).symm ▸ y.2⟩ :
                  ((DefNFFD.mk .lfp rs ds).dual S).toPropFD.definedAtoms) ∈
                complMap ((DefNFFD.mk .lfp rs ds).toPropFD.op hWF'p I U) := by
                rw [hFix, hCU]; exact hyNot
              exact hyMem hy
            exact fun hIn ↦ hle hIn hmem
          · apply OrderHom.le_gfp
            rw [hopEq, ((DefNFFD.mk .lfp rs ds).toPropFD.op hWF'p I).map_lfp]
        | gfp =>
          have hkOrig : (DefNFFD.mk .gfp rs ds).toPropFD.kind = .gfp := by
            rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
          have hkDual : ((DefNFFD.mk .gfp rs ds).dual S).toPropFD.kind = .lfp := by
            rw [dual_mk, DefNFFD.toPropFD_mk, PropFD.kind_mk, FixpointKind.swap_gfp]
          rw [PropFD.val_eq_lfp _ hWFdp _ hkDual,
            PropFD.val_eq_gfp _ hWF'p _ hkOrig]
          apply le_antisymm
          · apply OrderHom.lfp_le
            rw [hopEq, ((DefNFFD.mk .gfp rs ds).toPropFD.op hWF'p I).map_gfp]
          · intro ⟨x, hx⟩ hNotMem
            by_contra hNotLfp
            let U : Set (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms :=
              { b | (⟨b.1, (dual_definedAtoms S (.mk .gfp rs ds)).symm ▸ b.2⟩ :
                  ((DefNFFD.mk .gfp rs ds).dual S).toPropFD.definedAtoms) ∉
                OrderHom.lfp (((DefNFFD.mk .gfp rs ds).dual S).toPropFD.op
                  hWFdp (flipOn S I)) }
            have hCU : complMap U =
                OrderHom.lfp (((DefNFFD.mk .gfp rs ds).dual S).toPropFD.op
                  hWFdp (flipOn S I)) := by
              ext ⟨y, hy⟩; simp [complMap, U]
            have hle : U ≤ OrderHom.gfp
                ((DefNFFD.mk .gfp rs ds).toPropFD.op hWF'p I) := by
              apply OrderHom.le_gfp
              intro y hy
              by_contra hyNot
              have hFix := (((DefNFFD.mk .gfp rs ds).dual S).toPropFD.op
                hWFdp (flipOn S I)).map_lfp
              rw [← hCU, hopEq U] at hFix
              have : (⟨y.1, (dual_definedAtoms S _).symm ▸ y.2⟩ :
                  ((DefNFFD.mk .gfp rs ds).dual S).toPropFD.definedAtoms) ∈ complMap U := by
                rw [← hFix]; exact hyNot
              exact hy (by simpa [complMap, U] using this)
            exact hNotMem (hle hNotLfp)
      intro a
      rw [hValEq]
      rfl
  exact hmain D hWF hSub hNoNeg I a

/-- Model duality: `D.Models I` iff `(D.dual D.definedAtoms).Models (flipOn D.definedAtoms I)`. -/
theorem DefNFFD.dual_models_iff {α : Type*} {D : DefNFFD α} (hWF : D.WellFormed) (I : α → Prop) :
    (D.dual D.toPropFD.definedAtoms).Models (flipOn D.toPropFD.definedAtoms I) ↔ D.Models I := by
  have hNoNeg : ∀ a ∈ D.toPropFD.definedAtoms, ¬ D.toPropFD.OccursWithPol false a := by
    cases D with
    | mk k rs ds =>
      intro a ha
      rw [DefNFFD.toPropFD_mk]
      exact ((PropFD.wellFormed_mk ..).mp
        (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hWF)).2.1
        a (DefNFFD.toPropFD_mk .. ▸ ha)
  rw [DefNFFD.models_iff, DefNFFD.models_iff, PropFD.models_iff, PropFD.models_iff]
  constructor
  · intro hM a
    have h1 := hM ⟨a.1, (dual_definedAtoms _ D).symm ▸ a.2⟩
    rw [flipOn_of_mem a.2, dual_val hWF Set.Subset.rfl hNoNeg I a] at h1
    exact not_iff_not.mp h1
  · intro hM ⟨x, hx⟩
    have hx' : x ∈ D.toPropFD.definedAtoms := (dual_definedAtoms _ D) ▸ hx
    rw [flipOn_of_mem hx', dual_val hWF Set.Subset.rfl hNoNeg I ⟨x, hx'⟩]
    exact not_congr (hM ⟨x, hx'⟩)

/-- List of all defined atoms of a `DefNFFD` (computable membership under `[DecidableEq α]`). -/
def DefNFFD.definedAtomsList {α : Type*} (D : DefNFFD α) : List α :=
  D.allRules.map DefNFRule.head

theorem DefNFFD.mem_definedAtomsList {α : Type*} (D : DefNFFD α) (a : α) :
    a ∈ D.definedAtomsList ↔ a ∈ D.toPropFD.definedAtoms := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    rw [definedAtomsList, DefNFFD.allRules_mk, DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
    simp only [List.map_append, List.mem_append, List.map_flatten, List.mem_flatten, List.map_map,
      List.mem_map]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, ha⟩)
      · exact Or.inl ⟨r.toPropRule, ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r⟩
      · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, (ih d hd).mp ha⟩
    · rintro (⟨_, ⟨r, hr, rfl⟩, hhd⟩ | ⟨_, ⟨d, hd, rfl⟩, ha⟩)
      · rw [DefNFRule.toPropRule_head] at hhd
        exact Or.inl ⟨r, hr, hhd⟩
      · exact Or.inr ⟨d.allRules.map DefNFRule.head, ⟨d, hd, rfl⟩, (ih d hd).mpr ha⟩

/-- Literal evaluation depends only on the truth value of `l.atom`. -/
theorem Lit.eval_congr {α : Type*} {I₁ I₂ : α → Prop} {l : Lit α} (h : I₁ l.atom ↔ I₂ l.atom) :
    l.eval I₁ ↔ l.eval I₂ := by
  cases l with
  | pos a => rw [Lit.atom_pos] at h; rw [Lit.eval_pos, Lit.eval_pos]; exact h
  | neg a => rw [Lit.atom_neg] at h; rw [Lit.eval_neg, Lit.eval_neg]; exact not_congr h

/-- A positive literal evaluates to `I l.atom`. -/
theorem Lit.eval_of_isPos_true {α : Type*} {I : α → Prop} {l : Lit α} (h : l.isPos = true) :
    l.eval I ↔ I l.atom := by
  cases l with
  | pos a => rw [Lit.eval_pos, Lit.atom_pos]
  | neg a => rw [Lit.isPos_neg] at h; exact Bool.false_ne_true h |>.elim

/-- The head of any rule in `D.allRules` belongs to `D.toPropFD.definedAtoms`. -/
theorem DefNFFD.head_mem_definedAtoms {α : Type*} {D : DefNFFD α} {r : DefNFRule α}
    (hr : r ∈ D.allRules) : r.head ∈ D.toPropFD.definedAtoms := by
  rw [← DefNFFD.mem_definedAtomsList, DefNFFD.definedAtomsList]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- Local rule evaluation of `DefNFFD.toPropFD.opFun`. -/
theorem DefNFFD.opFun_local {α : Type*} {k : FixpointKind} {rs : List (DefNFRule α)}
    {ds : List (DefNFFD α)} (I : α → Prop) (X : Set (DefNFFD.mk k rs ds).toPropFD.definedAtoms)
    (a : (DefNFFD.mk k rs ds).toPropFD.definedAtoms)
    (haL : a.1 ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms) :
    a ∈ (DefNFFD.mk k rs ds).toPropFD.opFun I X ↔
      PropFD.evalRuleList (rs.map DefNFRule.toPropRule)
        (PropFD.overrideVal
          (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) I
            (PropFD.overrideVal I
              (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X)))
          (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X)) a.1 := by
  have hgen : ∀ (P : PropFD α)
      (heq : P = .mk k (rs.map DefNFRule.toPropRule) (ds.map DefNFFD.toPropFD))
      (Y : Set P.definedAtoms) (b : P.definedAtoms), b.1 ∈ P.localAtoms →
      (b ∈ P.opFun I Y ↔ PropFD.evalRuleList (rs.map DefNFRule.toPropRule)
        (PropFD.overrideVal (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) I
          (PropFD.overrideVal I
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)))
          (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) b.1) := by
    rintro _ rfl Y b hbL; exact PropFD.opFun_local I Y b hbL
  exact hgen _ (DefNFFD.toPropFD_mk ..) X a haL

/-- Subdefinition evaluation of `DefNFFD.toPropFD.opFun`. -/
theorem DefNFFD.opFun_subdef {α : Type*} {k : FixpointKind} {rs : List (DefNFRule α)}
    {ds : List (DefNFFD α)} (hWF : (DefNFFD.mk k rs ds).WellFormed) (I : α → Prop)
    (X : Set (DefNFFD.mk k rs ds).toPropFD.definedAtoms) {d : DefNFFD α} (hd : d ∈ ds)
    (b : d.toPropFD.definedAtoms)
    (hbAll : b.1 ∈ (DefNFFD.mk k rs ds).toPropFD.definedAtoms) :
    (⟨b.1, hbAll⟩ : (DefNFFD.mk k rs ds).toPropFD.definedAtoms) ∈
        (DefNFFD.mk k rs ds).toPropFD.opFun I X ↔
      b ∈ d.toPropFD.val (PropFD.overrideVal I
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X)) := by
  have hgen : ∀ (P : PropFD α)
      (heq : P = .mk k (rs.map DefNFRule.toPropRule) (ds.map DefNFFD.toPropFD))
      (hWFP : P.WellFormed) (Y : Set P.definedAtoms) (hb : b.1 ∈ P.definedAtoms),
      (⟨b.1, hb⟩ : P.definedAtoms) ∈ P.opFun I Y ↔
        b ∈ d.toPropFD.val (PropFD.overrideVal I
          (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms P) Y)) := by
    rintro _ rfl hWFP Y hb
    exact PropFD.opFun_subdef hWFP I Y (List.mem_map.mpr ⟨d, hd, rfl⟩) b
  exact hgen _ (DefNFFD.toPropFD_mk ..) (DefNFFD.wellFormed_toPropFD hWF) X hbAll

/-- Unique-head local rule evaluation for a well-formed `DefNFFD`. -/
theorem DefNFFD.evalRuleList_unique {α : Type*} {k : FixpointKind} {rs : List (DefNFRule α)}
    {ds : List (DefNFFD α)} (hWF : (DefNFFD.mk k rs ds).WellFormed) (V : α → Prop)
    {r : DefNFRule α} (hr : r ∈ rs) :
    PropFD.evalRuleList (rs.map DefNFRule.toPropRule) V r.head ↔ r.eval V := by
  rw [PropFD.evalRuleList_iff]
  constructor
  · rintro ⟨_, hr', hhd, hbd⟩
    rcases List.mem_map.mp hr' with ⟨r', hr'm, rfl⟩
    rw [DefNFRule.toPropRule_head] at hhd
    have heq := DefNFFD.rule_eq_of_head_eq hWF
      (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr'm)
      (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hhd
    subst heq
    exact (DefNFRule.toPropRule_eval V r').mp hbd
  · intro hev
    exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r,
      (DefNFRule.toPropRule_eval V r).mpr hev⟩

/-- Every atom in the least fixpoint `D.toPropFD.val I` enters at some finite Kleene iterate
`(D.toPropFD.op hWF I)^[k + 1] ⊥`. -/
theorem DefNFFD.exists_iterate_bot_rank {α : Type*} (D : DefNFFD α) (hWF : D.WellFormed)
    (I : α → Prop) (hk : D.toPropFD.kind = .lfp) {a : D.toPropFD.definedAtoms}
    (ha : a ∈ D.toPropFD.val I) :
    ∃ k : ℕ, a ∈ (D.toPropFD.op (DefNFFD.wellFormed_toPropFD hWF) I)^[k + 1] ⊥ := by
  classical
  let _ : Fintype D.toPropFD.definedAtoms := PropFD.definedAtomsFintype D.toPropFD
  rw [PropFD.val_eq_iterate_bot D.toPropFD (DefNFFD.wellFormed_toPropFD hWF) I hk] at ha
  cases hN : Fintype.card D.toPropFD.definedAtoms with
  | zero =>
    exfalso
    have hpos : 0 < Fintype.card D.toPropFD.definedAtoms := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  | succ k =>
    rw [hN] at ha
    exact ⟨k, ha⟩

/-- Every atom outside the greatest fixpoint `D.toPropFD.val I` exits at some finite top-down
Kleene iterate `(D.toPropFD.op hWF I)^[k + 1] ⊤`. -/
theorem DefNFFD.exists_iterate_top_rank {α : Type*} (D : DefNFFD α) (hWF : D.WellFormed)
    (I : α → Prop) (hk : D.toPropFD.kind = .gfp) {a : D.toPropFD.definedAtoms}
    (ha : a ∉ D.toPropFD.val I) :
    ∃ k : ℕ, a ∉ (D.toPropFD.op (DefNFFD.wellFormed_toPropFD hWF) I)^[k + 1] ⊤ := by
  classical
  let _ : Fintype D.toPropFD.definedAtoms := PropFD.definedAtomsFintype D.toPropFD
  rw [PropFD.val_eq_iterate_top D.toPropFD (DefNFFD.wellFormed_toPropFD hWF) I hk] at ha
  cases hN : Fintype.card D.toPropFD.definedAtoms with
  | zero =>
    exfalso
    have hpos : 0 < Fintype.card D.toPropFD.definedAtoms := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  | succ k =>
    rw [hN] at ha
    exact ⟨k, ha⟩

end Papers.arxiv_1007_3819
