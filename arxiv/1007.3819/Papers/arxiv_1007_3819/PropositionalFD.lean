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

public import Papers.arxiv_1007_3819.SyntaxSemantics
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup

/-!
# Propositional Fixpoint Definitions (`PC(FD)`) and Clark's Completion

This module formalizes Section 2.3 (Propositional Fixpoint Definitions `PC(FD)`) and Section 4.2.1
(Clark's Completion) of Hou, De Cat, and Denecker (`arXiv:1007.3819`), and connects propositional
fixpoint operators to finite Kleene iteration via
`CslibFrontier.Foundations.Order.FiniteFixedPoint`.

## Main definitions

- `Lit`, `PropFormula`: propositional literals and formulas with evaluation and polarity tracking.
- `PropRule`, `PropFD`, `PCFDTheory`: propositional fixpoint definitions and `PC(FD)` theories.
- `PropFD.WellFormed`, `PropFD.op`, `PropFD.val`, `PropFD.Models`: well-formedness and semantics.
- `PropFD.completion`: Clark's completion of a propositional fixpoint definition (§4.2.1).

## Main results

- `PropFD.val_eq_iterate_bot`, `PropFD.val_eq_iterate_top`: finite Kleene convergence of `PropFD`
  fixpoint operators via `OrderHom.iterate_card_bot_eq_lfp`.
- `PropFD.models_imp_completion`: every model of a unique-head well-formed `PropFD` satisfies its
  Clark completion (`main.tex:348`).
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Propositional Literals and Formulas -/

/-- A propositional literal over atom type `α`: either positive (`pos a`) or negative (`neg a`). -/
inductive Lit (α : Type*) where
  | pos (a : α) : Lit α
  | neg (a : α) : Lit α
  deriving DecidableEq

/-- Underlying atom of a literal. -/
def Lit.atom {α : Type*} : Lit α → α
  | .pos a => a
  | .neg a => a

/-- Polarity flag of a literal (`true` for positive, `false` for negative). -/
def Lit.isPos {α : Type*} : Lit α → Bool
  | .pos _ => true
  | .neg _ => false

/-- Negate a literal. -/
def Lit.negate {α : Type*} : Lit α → Lit α
  | .pos a => .neg a
  | .neg a => .pos a

/-- Map a function over the atom of a literal. -/
def Lit.map {α β : Type*} (f : α → β) : Lit α → Lit β
  | .pos a => .pos (f a)
  | .neg a => .neg (f a)

/-- Evaluate a literal under propositional valuation `I : α → Prop`. -/
def Lit.eval {α : Type*} (I : α → Prop) : Lit α → Prop
  | .pos a => I a
  | .neg a => ¬ I a

@[simp]
theorem Lit.atom_pos {α : Type*} (a : α) : (Lit.pos a).atom = a := by rfl

@[simp]
theorem Lit.atom_neg {α : Type*} (a : α) : (Lit.neg a).atom = a := by rfl

@[simp]
theorem Lit.isPos_pos {α : Type*} (a : α) : (Lit.pos a).isPos = true := by rfl

@[simp]
theorem Lit.isPos_neg {α : Type*} (a : α) : (Lit.neg a).isPos = false := by rfl

@[simp]
theorem Lit.map_pos {α β : Type*} (f : α → β) (a : α) : (Lit.pos a).map f = .pos (f a) := by rfl

@[simp]
theorem Lit.map_neg {α β : Type*} (f : α → β) (a : α) : (Lit.neg a).map f = .neg (f a) := by rfl

@[simp]
theorem Lit.eval_pos {α : Type*} (I : α → Prop) (a : α) : (Lit.pos a).eval I ↔ I a := by rfl

@[simp]
theorem Lit.eval_neg {α : Type*} (I : α → Prop) (a : α) : (Lit.neg a).eval I ↔ ¬ I a := by rfl

@[simp]
theorem Lit.eval_negate {α : Type*} (I : α → Prop) (l : Lit α) :
    l.negate.eval I ↔ ¬ l.eval I := by
  cases l <;> simp [Lit.negate]

@[simp]
theorem Lit.eval_map {α β : Type*} (f : α → β) (I : β → Prop) (l : Lit α) :
    (l.map f).eval I ↔ l.eval (I ∘ f) := by
  cases l <;> rfl

/-- Propositional formulas over atom type `α`. -/
inductive PropFormula (α : Type*) where
  | bot : PropFormula α
  | top : PropFormula α
  | atom (a : α) : PropFormula α
  | not (φ : PropFormula α) : PropFormula α
  | and (φ ψ : PropFormula α) : PropFormula α
  | or (φ ψ : PropFormula α) : PropFormula α

namespace PropFormula

/-- Material implication `φ ⊃ ψ` encoded as `¬φ ∨ ψ`. -/
def imp {α : Type*} (φ ψ : PropFormula α) : PropFormula α :=
  .or (.not φ) ψ

/-- Material biconditional `φ ≡ ψ`. -/
def iff {α : Type*} (φ ψ : PropFormula α) : PropFormula α :=
  .and (imp φ ψ) (imp ψ φ)

/-- Convert a literal to a propositional formula. -/
def ofLit {α : Type*} : Lit α → PropFormula α
  | .pos a => .atom a
  | .neg a => .not (.atom a)

/-- Finite conjunction of a list of propositional formulas. -/
def bigAnd {α : Type*} : List (PropFormula α) → PropFormula α
  | [] => .top
  | φ :: φs => .and φ (bigAnd φs)

/-- Finite disjunction of a list of propositional formulas. -/
def bigOr {α : Type*} : List (PropFormula α) → PropFormula α
  | [] => .bot
  | φ :: φs => .or φ (bigOr φs)

/-- Map an atom renaming over a propositional formula. -/
def map {α β : Type*} (f : α → β) : PropFormula α → PropFormula β
  | .bot => .bot
  | .top => .top
  | .atom a => .atom (f a)
  | .not φ => .not (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)

/-- Classical two-valued evaluation of a propositional formula under valuation `I : α → Prop`. -/
def eval {α : Type*} (I : α → Prop) : PropFormula α → Prop
  | .bot => False
  | .top => True
  | .atom a => I a
  | .not φ => ¬ φ.eval I
  | .and φ ψ => φ.eval I ∧ ψ.eval I
  | .or φ ψ => φ.eval I ∨ ψ.eval I

@[simp] theorem eval_bot {α : Type*} (I : α → Prop) : (bot : PropFormula α).eval I ↔ False := by
  rfl
@[simp] theorem eval_top {α : Type*} (I : α → Prop) : (top : PropFormula α).eval I ↔ True := by
  rfl
@[simp] theorem eval_atom {α : Type*} (I : α → Prop) (a : α) : (atom a).eval I ↔ I a := by rfl
@[simp] theorem eval_not {α : Type*} (I : α → Prop) (φ : PropFormula α) :
    (not φ).eval I ↔ ¬ φ.eval I := by rfl
@[simp] theorem eval_and {α : Type*} (I : α → Prop) (φ ψ : PropFormula α) :
    (and φ ψ).eval I ↔ φ.eval I ∧ ψ.eval I := by rfl
@[simp] theorem eval_or {α : Type*} (I : α → Prop) (φ ψ : PropFormula α) :
    (or φ ψ).eval I ↔ φ.eval I ∨ ψ.eval I := by rfl

@[simp]
theorem eval_imp {α : Type*} (I : α → Prop) (φ ψ : PropFormula α) :
    (imp φ ψ).eval I ↔ (φ.eval I → ψ.eval I) := by
  rw [imp, eval_or, eval_not]; tauto

@[simp]
theorem eval_iff {α : Type*} (I : α → Prop) (φ ψ : PropFormula α) :
    (iff φ ψ).eval I ↔ (φ.eval I ↔ ψ.eval I) := by
  rw [iff, eval_and, eval_imp, eval_imp]; tauto

@[simp]
theorem eval_ofLit {α : Type*} (I : α → Prop) (l : Lit α) :
    (ofLit l).eval I ↔ l.eval I := by
  cases l <;> rfl

@[simp]
theorem eval_bigAnd {α : Type*} (I : α → Prop) (φs : List (PropFormula α)) :
    (bigAnd φs).eval I ↔ ∀ φ ∈ φs, φ.eval I := by
  induction φs with
  | nil => simp [bigAnd]
  | cons φ φs ih => simp [bigAnd, ih]

@[simp]
theorem eval_bigOr {α : Type*} (I : α → Prop) (φs : List (PropFormula α)) :
    (bigOr φs).eval I ↔ ∃ φ ∈ φs, φ.eval I := by
  induction φs with
  | nil => simp [bigOr]
  | cons φ φs ih => simp [bigOr, ih]

@[simp]
theorem eval_map {α β : Type*} (f : α → β) (I : β → Prop) (φ : PropFormula α) :
    (φ.map f).eval I ↔ φ.eval (I ∘ f) := by
  induction φ with
  | bot => rfl
  | top => rfl
  | atom a => rfl
  | not φ ih => simp [map, ih]
  | and φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [map, ih₁, ih₂]

/-- Polarity-tracked occurrence of atom `a` inside a propositional formula `φ`. -/
def OccursWithPol {α : Type*} : PropFormula α → Bool → α → Prop
  | .bot, _, _ => False
  | .top, _, _ => False
  | .atom b, pol, a => pol = true ∧ b = a
  | .not φ, pol, a => OccursWithPol φ (!pol) a
  | .and φ ψ, pol, a => OccursWithPol φ pol a ∨ OccursWithPol ψ pol a
  | .or φ ψ, pol, a => OccursWithPol φ pol a ∨ OccursWithPol ψ pol a

/-- Any occurrence (positive or negative) of atom `a` in `φ`. -/
def Occurs {α : Type*} (φ : PropFormula α) (a : α) : Prop :=
  OccursWithPol φ true a ∨ OccursWithPol φ false a

@[simp] theorem occursWithPol_bot {α : Type*} (pol : Bool) (a : α) :
    OccursWithPol (bot : PropFormula α) pol a ↔ False := by rfl
@[simp] theorem occursWithPol_top {α : Type*} (pol : Bool) (a : α) :
    OccursWithPol (top : PropFormula α) pol a ↔ False := by rfl
@[simp] theorem occursWithPol_atom {α : Type*} (b : α) (pol : Bool) (a : α) :
    OccursWithPol (atom b) pol a ↔ pol = true ∧ b = a := by rfl
@[simp] theorem occursWithPol_not {α : Type*} (φ : PropFormula α) (pol : Bool) (a : α) :
    OccursWithPol (not φ) pol a ↔ OccursWithPol φ (!pol) a := by rfl
@[simp] theorem occursWithPol_and {α : Type*} (φ ψ : PropFormula α) (pol : Bool) (a : α) :
    OccursWithPol (and φ ψ) pol a ↔ OccursWithPol φ pol a ∨ OccursWithPol ψ pol a := by rfl
@[simp] theorem occursWithPol_or {α : Type*} (φ ψ : PropFormula α) (pol : Bool) (a : α) :
    OccursWithPol (or φ ψ) pol a ↔ OccursWithPol φ pol a ∨ OccursWithPol ψ pol a := by rfl

@[simp] theorem occursWithPol_imp {α : Type*} (φ ψ : PropFormula α) (pol : Bool) (a : α) :
    OccursWithPol (imp φ ψ) pol a ↔ OccursWithPol φ (!pol) a ∨ OccursWithPol ψ pol a := by rfl

theorem occurs_iff {α : Type*} (φ : PropFormula α) (a : α) :
    Occurs φ a ↔ OccursWithPol φ true a ∨ OccursWithPol φ false a := Iff.rfl

theorem occursWithPol_bigAnd {α : Type*} (φs : List (PropFormula α)) (pol : Bool) (a : α) :
    OccursWithPol (bigAnd φs) pol a ↔ ∃ φ ∈ φs, OccursWithPol φ pol a := by
  induction φs with
  | nil => simp [bigAnd]
  | cons φ φs ih => simp [bigAnd, ih]

theorem occursWithPol_bigOr {α : Type*} (φs : List (PropFormula α)) (pol : Bool) (a : α) :
    OccursWithPol (bigOr φs) pol a ↔ ∃ φ ∈ φs, OccursWithPol φ pol a := by
  induction φs with
  | nil => simp [bigOr]
  | cons φ φs ih => simp [bigOr, ih]

theorem occursWithPol_ofLit {α : Type*} (l : Lit α) (pol : Bool) (a : α) :
    OccursWithPol (ofLit l) pol a ↔ pol = l.isPos ∧ l.atom = a := by
  cases l <;> cases pol <;> simp [ofLit, Lit.isPos]

/-- Polarity monotonicity for propositional formulas. -/
theorem eval_mono_of_pol {α : Type*} {I₁ I₂ : α → Prop} (φ : PropFormula α)
    (hpos : ∀ a, OccursWithPol φ true a → I₁ a → I₂ a)
    (hneg : ∀ a, OccursWithPol φ false a → I₂ a → I₁ a) :
    φ.eval I₁ → φ.eval I₂ := by
  induction φ generalizing I₁ I₂ with
  | bot => exact id
  | top => exact id
  | atom b => exact hpos b ⟨rfl, rfl⟩
  | not φ ih =>
    intro h1 h2
    exact h1 (ih (fun a ha ↦ hneg a ha) (fun a ha ↦ hpos a ha) h2)
  | and φ ψ ih₁ ih₂ =>
    rintro ⟨h1, h2⟩
    exact ⟨ih₁ (fun a ha ↦ hpos a (Or.inl ha)) (fun a ha ↦ hneg a (Or.inl ha)) h1,
           ih₂ (fun a ha ↦ hpos a (Or.inr ha)) (fun a ha ↦ hneg a (Or.inr ha)) h2⟩
  | or φ ψ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact Or.inl (ih₁ (fun a ha ↦ hpos a (Or.inl ha)) (fun a ha ↦ hneg a (Or.inl ha)) h1)
    · exact Or.inr (ih₂ (fun a ha ↦ hpos a (Or.inr ha)) (fun a ha ↦ hneg a (Or.inr ha)) h2)

/-- Congruence of `PropFormula.eval` when two valuations agree on all occurring atoms. -/
theorem eval_congr_of_occurs {α : Type*} {I₁ I₂ : α → Prop} (φ : PropFormula α)
    (h : ∀ a, Occurs φ a → (I₁ a ↔ I₂ a)) :
    φ.eval I₁ ↔ φ.eval I₂ :=
  ⟨eval_mono_of_pol φ (fun a ha ↦ (h a (Or.inl ha)).mp) (fun a ha ↦ (h a (Or.inr ha)).mpr),
   eval_mono_of_pol φ (fun a ha ↦ (h a (Or.inl ha)).mpr) (fun a ha ↦ (h a (Or.inr ha)).mp)⟩

end PropFormula

/-! ### Propositional Fixpoint Definitions (`PC(FD)`, Section 2.3) -/

/-- A propositional rule `head ← body`. -/
structure PropRule (α : Type*) where
  /-- Head atom of the rule. -/
  head : α
  /-- Body propositional formula of the rule. -/
  body : PropFormula α

/-- A propositional fixpoint definition (Section 2.3): a nested tree of `.lfp` / `.gfp` blocks
containing propositional rules and subdefinitions. -/
inductive PropFD (α : Type*) where
  | mk (kind : FixpointKind) (rules : List (PropRule α)) (subdefs : List (PropFD α)) : PropFD α

namespace PropFD

/-- Structural induction principle for `PropFD`. -/
theorem ind {α : Type*} {motive : PropFD α → Prop}
    (hmk : ∀ k rs ds, (∀ d ∈ ds, motive d) → motive (.mk k rs ds)) :
    ∀ D : PropFD α, motive D
  | .mk k rs ds =>
    hmk k rs ds (fun d hd ↦
      have : sizeOf d < sizeOf (PropFD.mk k rs ds) := by
        have h1 := List.sizeOf_lt_of_mem hd
        simp only [mk.sizeOf_spec]; omega
      ind hmk d)
termination_by D => sizeOf D

/-- Fixpoint kind (`.lfp` or `.gfp`). -/
def kind {α : Type*} : PropFD α → FixpointKind
  | .mk k _ _ => k

/-- Top-level rules of a `PropFD`. -/
def rules {α : Type*} : PropFD α → List (PropRule α)
  | .mk _ rs _ => rs

/-- Immediate subdefinitions of a `PropFD`. -/
def subdefs {α : Type*} : PropFD α → List (PropFD α)
  | .mk _ _ ds => ds

/-- Flat list of all rules occurring in `D` (top-level and recursively in subdefinitions). -/
def allRules {α : Type*} : PropFD α → List (PropRule α)
  | .mk _ rs ds => rs ++ (ds.map allRules).flatten

@[simp] theorem kind_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) : (PropFD.mk k rs ds).kind = k := by rfl

@[simp] theorem rules_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) : (PropFD.mk k rs ds).rules = rs := by rfl

@[simp] theorem subdefs_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) : (PropFD.mk k rs ds).subdefs = ds := by rfl

theorem allRules_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) :
    (PropFD.mk k rs ds).allRules = rs ++ (ds.map allRules).flatten := by rw [allRules]

/-- List of locally defined head atoms of `D`. -/
def localAtomList {α : Type*} : PropFD α → List α
  | .mk _ rs _ => rs.map PropRule.head

/-- Set of locally defined atoms `def_loc(D)`. -/
def localAtoms {α : Type*} (D : PropFD α) : Set α :=
  { a | a ∈ D.localAtomList }

/-- List of all defined atoms of `D` (local and in subdefinitions). -/
def definedAtomList {α : Type*} : PropFD α → List α
  | .mk _ rs ds => rs.map PropRule.head ++ (ds.map definedAtomList).flatten

/-- Set of all defined atoms `def(D)`. -/
def definedAtoms {α : Type*} (D : PropFD α) : Set α :=
  { a | a ∈ D.definedAtomList }

mutual

/-- Polarity-tracked occurrence of atom `a` in any rule body of `D`. -/
def OccursWithPol {α : Type*} : PropFD α → Bool → α → Prop
  | .mk _ rs ds, pol, a =>
    (∃ r ∈ rs, PropFormula.OccursWithPol r.body pol a) ∨ OccursWithPolList ds pol a

/-- Disjunction of `OccursWithPol` over a list of subdefinitions. -/
def OccursWithPolList {α : Type*} : List (PropFD α) → Bool → α → Prop
  | [], _, _ => False
  | d :: ds, pol, a => OccursWithPol d pol a ∨ OccursWithPolList ds pol a

end

mutual

/-- Atom `a` occurs anywhere in `D` (as a head or in a rule body). -/
def OccursAtom {α : Type*} : PropFD α → α → Prop
  | .mk _ rs ds, a =>
    (∃ r ∈ rs, r.head = a ∨ PropFormula.Occurs r.body a) ∨ OccursAtomList ds a

/-- Disjunction of `OccursAtom` over a list of subdefinitions. -/
def OccursAtomList {α : Type*} : List (PropFD α) → α → Prop
  | [], _ => False
  | d :: ds, a => OccursAtom d a ∨ OccursAtomList ds a

end

/-- Open atoms `open(D) = { a | OccursAtom D a ∧ a ∉ definedAtoms D }`. -/
def openAtoms {α : Type*} (D : PropFD α) : Set α :=
  { a | OccursAtom D a ∧ a ∉ D.definedAtoms }

/-- Every defined atom in `D` has at most one defining rule across `D` and its subdefinitions. -/
def HasUniqueHeads {α : Type*} (D : PropFD α) : Prop :=
  (D.allRules.map PropRule.head).Nodup

theorem hasUniqueHeads_iff {α : Type*} (D : PropFD α) :
    D.HasUniqueHeads ↔ (D.allRules.map PropRule.head).Nodup := Iff.rfl

theorem mem_localAtoms_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) (a : α) :
    a ∈ (PropFD.mk k rs ds).localAtoms ↔ ∃ r ∈ rs, r.head = a := by
  simp [localAtoms, localAtomList]

theorem mem_definedAtoms_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) (a : α) :
    a ∈ (PropFD.mk k rs ds).definedAtoms ↔
      (∃ r ∈ rs, r.head = a) ∨ (∃ d ∈ ds, a ∈ d.definedAtoms) := by
  simp [definedAtoms, definedAtomList]

theorem localAtoms_subset_definedAtoms {α : Type*} (D : PropFD α) :
    D.localAtoms ⊆ D.definedAtoms := by
  cases D with
  | mk k rs ds =>
    intro a ha
    exact (mem_definedAtoms_mk k rs ds a).mpr (Or.inl ((mem_localAtoms_mk k rs ds a).mp ha))

theorem subdef_definedAtoms_subset {α : Type*} {k : FixpointKind} {rs : List (PropRule α)}
    {ds : List (PropFD α)} {d : PropFD α} (hd : d ∈ ds) :
    d.definedAtoms ⊆ (PropFD.mk k rs ds).definedAtoms := by
  intro a ha
  exact (mem_definedAtoms_mk k rs ds a).mpr (Or.inr ⟨d, hd, ha⟩)

theorem mem_allRules_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) (r : PropRule α) :
    r ∈ (PropFD.mk k rs ds).allRules ↔ r ∈ rs ∨ ∃ d ∈ ds, r ∈ d.allRules := by
  simp [allRules]

theorem definedAtoms_eq_allRules {α : Type*} (D : PropFD α) (a : α) :
    a ∈ D.definedAtoms ↔ ∃ r ∈ D.allRules, r.head = a := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    rw [mem_definedAtoms_mk]
    simp only [mem_allRules_mk]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨d, hd, ha⟩)
      · exact ⟨r, Or.inl hr, rfl⟩
      · rcases (ih d hd).mp ha with ⟨r, hr, rfl⟩
        exact ⟨r, Or.inr ⟨d, hd, hr⟩, rfl⟩
    · rintro ⟨r, hr | ⟨d, hd, hr⟩, rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨d, hd, (ih d hd).mpr ⟨r, hr, rfl⟩⟩

theorem occursWithPolList_iff {α : Type*} (ds : List (PropFD α)) (pol : Bool) (a : α) :
    OccursWithPolList ds pol a ↔ ∃ d ∈ ds, OccursWithPol d pol a := by
  induction ds with
  | nil => simp [OccursWithPolList]
  | cons d ds ih => simp [OccursWithPolList, ih]

theorem occursWithPol_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) (pol : Bool) (a : α) :
    OccursWithPol (.mk k rs ds) pol a ↔
      (∃ r ∈ rs, PropFormula.OccursWithPol r.body pol a) ∨
      (∃ d ∈ ds, OccursWithPol d pol a) := by
  change (∃ r ∈ rs, PropFormula.OccursWithPol r.body pol a) ∨ OccursWithPolList ds pol a ↔ _
  rw [occursWithPolList_iff]

theorem occursAtomList_iff {α : Type*} (ds : List (PropFD α)) (a : α) :
    OccursAtomList ds a ↔ ∃ d ∈ ds, OccursAtom d a := by
  induction ds with
  | nil => simp [OccursAtomList]
  | cons d ds ih => simp [OccursAtomList, ih]

theorem occursAtom_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) (a : α) :
    OccursAtom (.mk k rs ds) a ↔
      (∃ r ∈ rs, r.head = a ∨ PropFormula.Occurs r.body a) ∨
      (∃ d ∈ ds, OccursAtom d a) := by
  change (∃ r ∈ rs, r.head = a ∨ PropFormula.Occurs r.body a) ∨ OccursAtomList ds a ↔ _
  rw [occursAtomList_iff]

theorem mem_openAtoms_iff {α : Type*} (D : PropFD α) (a : α) :
    a ∈ D.openAtoms ↔ OccursAtom D a ∧ a ∉ D.definedAtoms := Iff.rfl

theorem occursAtom_of_occursWithPol {α : Type*} (D : PropFD α) (pol : Bool) (a : α) :
    OccursWithPol D pol a → OccursAtom D a := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    rw [occursWithPol_mk, occursAtom_mk]
    rintro (⟨r, hr, h⟩ | ⟨d, hd, h⟩)
    · refine Or.inl ⟨r, hr, Or.inr ?_⟩
      cases pol
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inr ⟨d, hd, ih d hd h⟩

mutual

/-- Well-formedness of a propositional fixpoint definition (Definition 2.1 specialized to
`PC(FD)`): every subdefinition is well-formed, every defined atom occurs only positively, local
and subdefinition defined-atom sets are pairwise disjoint, and open atoms of each subdefinition
are either open or locally defined in the parent. -/
def WellFormed {α : Type*} : PropFD α → Prop
  | .mk k rs ds =>
    WellFormedList ds ∧
    (∀ a ∈ (PropFD.mk k rs ds).definedAtoms, ¬ OccursWithPol (.mk k rs ds) false a) ∧
    (∀ d ∈ ds, Disjoint (PropFD.mk k rs ds).localAtoms d.definedAtoms) ∧
    (ds.Pairwise fun d₁ d₂ ↦ Disjoint d₁.definedAtoms d₂.definedAtoms) ∧
    (∀ d ∈ ds, d.openAtoms ⊆ (PropFD.mk k rs ds).openAtoms ∪ (PropFD.mk k rs ds).localAtoms)

/-- Conjunction of `WellFormed` over a list of subdefinitions. -/
def WellFormedList {α : Type*} : List (PropFD α) → Prop
  | [] => True
  | d :: ds => WellFormed d ∧ WellFormedList ds

end

theorem wellFormedList_iff {α : Type*} (ds : List (PropFD α)) :
    WellFormedList ds ↔ ∀ d ∈ ds, d.WellFormed := by
  induction ds with
  | nil => simp [WellFormedList]
  | cons d ds ih => simp [WellFormedList, ih]

theorem wellFormed_mk {α : Type*} (k : FixpointKind) (rs : List (PropRule α))
    (ds : List (PropFD α)) :
    (PropFD.mk k rs ds).WellFormed ↔
      (∀ d ∈ ds, d.WellFormed) ∧
      (∀ a ∈ (PropFD.mk k rs ds).definedAtoms, ¬ OccursWithPol (.mk k rs ds) false a) ∧
      (∀ d ∈ ds, Disjoint (PropFD.mk k rs ds).localAtoms d.definedAtoms) ∧
      (ds.Pairwise fun d₁ d₂ ↦ Disjoint d₁.definedAtoms d₂.definedAtoms) ∧
      (∀ d ∈ ds, d.openAtoms ⊆ (PropFD.mk k rs ds).openAtoms ∪ (PropFD.mk k rs ds).localAtoms) := by
  change WellFormedList ds ∧ _ ↔ _
  rw [wellFormedList_iff]

/-- Override propositional valuation `I` on subset `S` using assignment `X : Set S`. -/
noncomputable def overrideVal {α : Type*} {S : Set α} (I : α → Prop) (X : Set S) : α → Prop :=
  fun a ↦ by classical exact if h : a ∈ S then (⟨a, h⟩ : S) ∈ X else I a

theorem overrideVal_of_mem {α : Type*} {S : Set α} (I : α → Prop) (X : Set S) {a : α}
    (ha : a ∈ S) :
    overrideVal I X a ↔ (⟨a, ha⟩ : S) ∈ X := by
  classical
  simp [overrideVal, ha]

theorem overrideVal_of_not_mem {α : Type*} {S : Set α} (I : α → Prop) (X : Set S) {a : α}
    (ha : a ∉ S) :
    overrideVal I X a ↔ I a := by
  classical
  simp [overrideVal, ha]

theorem overrideVal_mono {α : Type*} {S : Set α} {I₁ I₂ : α → Prop} {X₁ X₂ : Set S}
    (hI : ∀ a, a ∉ S → I₁ a → I₂ a) (hX : X₁ ≤ X₂) (a : α) :
    overrideVal I₁ X₁ a → overrideVal I₂ X₂ a := by
  by_cases ha : a ∈ S
  · rw [overrideVal_of_mem I₁ X₁ ha, overrideVal_of_mem I₂ X₂ ha]
    exact fun h ↦ hX h
  · rw [overrideVal_of_not_mem I₁ X₁ ha, overrideVal_of_not_mem I₂ X₂ ha]
    exact hI a ha

/-- Restrict a propositional valuation `I` to `Set S`. -/
def restrictVal {α : Type*} (I : α → Prop) (S : Set α) : Set S :=
  { a : S | I a.1 }

/-- Restrict an assignment on `S` to a subset `T ⊆ S`. -/
def restrictSet {α : Type*} {S T : Set α} (h : T ⊆ S) (X : Set S) : Set T :=
  { a : T | (⟨a.1, h a.2⟩ : S) ∈ X }

@[simp]
theorem mem_restrictVal {α : Type*} (I : α → Prop) (S : Set α) (a : S) :
    a ∈ restrictVal I S ↔ I a.1 := Iff.rfl

@[simp]
theorem mem_restrictSet {α : Type*} {S T : Set α} (h : T ⊆ S) (X : Set S) (a : T) :
    a ∈ restrictSet h X ↔ (⟨a.1, h a.2⟩ : S) ∈ X := Iff.rfl

theorem overrideVal_restrictVal {α : Type*} (I : α → Prop) (S : Set α) :
    overrideVal I (restrictVal I S) = I := by
  funext a
  apply propext
  by_cases ha : a ∈ S
  · exact overrideVal_of_mem I (restrictVal I S) ha
  · exact overrideVal_of_not_mem I (restrictVal I S) ha

/-- Evaluate a list of propositional rules for head atom `a` under valuation `I`. -/
def evalRuleList {α : Type*} (rs : List (PropRule α)) (I : α → Prop) (a : α) : Prop :=
  ∃ r ∈ rs, r.head = a ∧ r.body.eval I

theorem evalRuleList_iff {α : Type*} (rs : List (PropRule α)) (I : α → Prop) (a : α) :
    evalRuleList rs I a ↔ ∃ r ∈ rs, r.head = a ∧ r.body.eval I := Iff.rfl

mutual

/-- Apply a list of subdefinitions to update valuation `I_base` using `I_ctx`. -/
noncomputable def applySubdefsVal {α : Type*} :
    List (PropFD α) → (α → Prop) → (α → Prop) → (α → Prop)
  | [], I_base, _ => I_base
  | d :: ds, I_base, I_ctx =>
    overrideVal (applySubdefsVal ds I_base I_ctx) (val d I_ctx)

/-- Raw fixpoint operator `opFun D I : Set D.definedAtoms → Set D.definedAtoms`. -/
noncomputable def opFun {α : Type*} :
    (D : PropFD α) → (α → Prop) → Set D.definedAtoms → Set D.definedAtoms
  | .mk k rs ds, I, X =>
    let Xloc : Set (PropFD.mk k rs ds).localAtoms :=
      restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X
    let Iloc : α → Prop := overrideVal I Xloc
    let Isub : α → Prop := applySubdefsVal ds I Iloc
    let Istep : α → Prop := overrideVal Isub Xloc
    { a | by
      classical
      exact if a.1 ∈ (PropFD.mk k rs ds).localAtoms then
        evalRuleList rs Istep a.1
      else
        Isub a.1 }

/-- Semantics `val D I : Set D.definedAtoms` computed as the least or greatest fixpoint of `op`. -/
noncomputable def val {α : Type*} : (D : PropFD α) → (α → Prop) → Set D.definedAtoms
  | .mk .lfp rs ds, I =>
    let op_raw := opFun (.mk .lfp rs ds) I
    by classical exact if h : Monotone op_raw then OrderHom.lfp ⟨op_raw, h⟩ else ⊥
  | .mk .gfp rs ds, I =>
    let op_raw := opFun (.mk .gfp rs ds) I
    by classical exact if h : Monotone op_raw then OrderHom.gfp ⟨op_raw, h⟩ else ⊥

end

theorem applySubdefsVal_nil {α : Type*} (I_base I_ctx : α → Prop) :
    applySubdefsVal [] I_base I_ctx = I_base := by rw [applySubdefsVal]

theorem applySubdefsVal_cons {α : Type*} (d : PropFD α) (ds : List (PropFD α))
    (I_base I_ctx : α → Prop) :
    applySubdefsVal (d :: ds) I_base I_ctx =
      overrideVal (applySubdefsVal ds I_base I_ctx) (val d I_ctx) := by rw [applySubdefsVal]

theorem applySubdefsVal_of_not_mem {α : Type*} (ds : List (PropFD α)) (I_base I_ctx : α → Prop)
    {a : α} (h : ∀ d ∈ ds, a ∉ d.definedAtoms) :
    applySubdefsVal ds I_base I_ctx a ↔ I_base a := by
  induction ds with
  | nil => rw [applySubdefsVal_nil]
  | cons d ds ih =>
    rw [applySubdefsVal_cons, overrideVal_of_not_mem _ _ (h d List.mem_cons_self)]
    exact ih (fun d' hd' ↦ h d' (List.mem_cons_of_mem d hd'))

theorem applySubdefsVal_of_mem {α : Type*} {ds : List (PropFD α)}
    (hpw : ds.Pairwise fun d₁ d₂ ↦ Disjoint d₁.definedAtoms d₂.definedAtoms)
    (I_base I_ctx : α → Prop) {d : PropFD α} (hd : d ∈ ds) {a : α} (ha : a ∈ d.definedAtoms) :
    applySubdefsVal ds I_base I_ctx a ↔ (⟨a, ha⟩ : d.definedAtoms) ∈ val d I_ctx := by
  induction ds with
  | nil => cases hd
  | cons d₀ ds ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.mem_cons] at hd
    rcases hd with rfl | hmem
    · rw [applySubdefsVal_cons, overrideVal_of_mem _ _ ha]
    · have hnot : a ∉ d₀.definedAtoms := fun h0 ↦
        Set.disjoint_left.mp (hpw.1 d hmem) h0 ha
      rw [applySubdefsVal_cons, overrideVal_of_not_mem _ _ hnot]
      exact ih hpw.2 hmem

theorem opFun_local {α : Type*} {k : FixpointKind} {rs : List (PropRule α)}
    {ds : List (PropFD α)} (I : α → Prop) (X : Set (PropFD.mk k rs ds).definedAtoms)
    (a : (PropFD.mk k rs ds).definedAtoms) (ha : a.1 ∈ (PropFD.mk k rs ds).localAtoms) :
    a ∈ opFun (.mk k rs ds) I X ↔
      evalRuleList rs
        (overrideVal
          (applySubdefsVal ds I
            (overrideVal I (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X)))
          (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X))
        a.1 := by
  classical
  rw [opFun]
  change (if a.1 ∈ (PropFD.mk k rs ds).localAtoms then _ else _) ↔ _
  simp only [ha, ↓reduceIte]

theorem opFun_subdef {α : Type*} {k : FixpointKind} {rs : List (PropRule α)}
    {ds : List (PropFD α)} (hWF : (PropFD.mk k rs ds).WellFormed)
    (I : α → Prop) (X : Set (PropFD.mk k rs ds).definedAtoms)
    {d : PropFD α} (hd : d ∈ ds) (a : d.definedAtoms) :
    (⟨a.1, subdef_definedAtoms_subset hd a.2⟩ : (PropFD.mk k rs ds).definedAtoms) ∈
        opFun (.mk k rs ds) I X ↔
      a ∈ val d
        (overrideVal I (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X)) := by
  classical
  have hdisj := (wellFormed_mk k rs ds).mp hWF |>.2.2.1 d hd
  have hpw := (wellFormed_mk k rs ds).mp hWF |>.2.2.2.1
  have hnot : a.1 ∉ (PropFD.mk k rs ds).localAtoms := fun hloc ↦
    Set.disjoint_left.mp hdisj hloc a.2
  rw [opFun]
  change (if a.1 ∈ (PropFD.mk k rs ds).localAtoms then _ else _) ↔ _
  simp only [hnot, ↓reduceIte]
  exact applySubdefsVal_of_mem hpw I _ hd a.2

/-- Joint proof of monotonicity of `opFun` and polarity-respecting monotonicity of `val` for
every well-formed propositional fixpoint definition. -/
theorem opFun_mono_and_val_mono {α : Type*} (D : PropFD α) (hWF : D.WellFormed) :
    (∀ I : α → Prop, Monotone (opFun D I)) ∧
    (∀ {I₁ I₂ : α → Prop},
      (∀ a ∈ D.openAtoms, OccursWithPol D true a → I₁ a → I₂ a) →
      (∀ a ∈ D.openAtoms, OccursWithPol D false a → I₂ a → I₁ a) →
      val D I₁ ≤ val D I₂) := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    have hWF' := (wellFormed_mk k rs ds).mp hWF
    rcases hWF' with ⟨hdsWF, hPos, hLocDisj, hPw, hOpenSub⟩
    have hsub : ∀ d ∈ ds, ∀ {J₁ J₂ : α → Prop},
        (∀ a ∈ d.openAtoms, OccursWithPol d true a → J₁ a → J₂ a) →
        (∀ a ∈ d.openAtoms, OccursWithPol d false a → J₂ a → J₁ a) →
        val d J₁ ≤ val d J₂ := fun d hd ↦ (ih d hd (hdsWF d hd)).2
    have hstep_mono : ∀ {I₁ I₂ : α → Prop} {X₁ X₂ : Set (PropFD.mk k rs ds).definedAtoms},
        (∀ a ∈ (PropFD.mk k rs ds).openAtoms, OccursWithPol (.mk k rs ds) true a → I₁ a → I₂ a) →
        (∀ a ∈ (PropFD.mk k rs ds).openAtoms, OccursWithPol (.mk k rs ds) false a → I₂ a → I₁ a) →
        X₁ ≤ X₂ →
        opFun (.mk k rs ds) I₁ X₁ ≤ opFun (.mk k rs ds) I₂ X₂ := by
      intro I₁ I₂ X₁ X₂ hIpos hIneg hX
      let Xloc₁ := restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X₁
      let Xloc₂ := restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) X₂
      let Iloc₁ := overrideVal I₁ Xloc₁
      let Iloc₂ := overrideVal I₂ Xloc₂
      have hSubLe : ∀ d ∈ ds, val d Iloc₁ ≤ val d Iloc₂ := by
        intro d hd
        apply hsub d hd
        · intro a ha hocc h1
          dsimp only [Iloc₁, Iloc₂] at h1 ⊢
          rcases hOpenSub d hd ha with hop | hloc
          · have hnotL : a ∉ (PropFD.mk k rs ds).localAtoms :=
              fun hl ↦ hop.2 (localAtoms_subset_definedAtoms _ hl)
            rw [overrideVal_of_not_mem I₁ Xloc₁ hnotL] at h1
            rw [overrideVal_of_not_mem I₂ Xloc₂ hnotL]
            exact hIpos a hop ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hocc⟩)) h1
          · rw [overrideVal_of_mem I₁ Xloc₁ hloc] at h1
            rw [overrideVal_of_mem I₂ Xloc₂ hloc]
            exact hX h1
        · intro a ha hocc h2
          dsimp only [Iloc₁, Iloc₂] at h2 ⊢
          rcases hOpenSub d hd ha with hop | hloc
          · have hnotL : a ∉ (PropFD.mk k rs ds).localAtoms :=
              fun hl ↦ hop.2 (localAtoms_subset_definedAtoms _ hl)
            rw [overrideVal_of_not_mem I₂ Xloc₂ hnotL] at h2
            rw [overrideVal_of_not_mem I₁ Xloc₁ hnotL]
            exact hIneg a hop ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hocc⟩)) h2
          · exact False.elim (hPos a (localAtoms_subset_definedAtoms _ hloc)
              ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hocc⟩)))
      intro a ha
      by_cases hloc : a.1 ∈ (PropFD.mk k rs ds).localAtoms
      · rw [opFun_local I₁ X₁ a hloc] at ha
        rw [opFun_local I₂ X₂ a hloc]
        rcases ha with ⟨r, hr, hhead, hbody⟩
        refine ⟨r, hr, hhead, PropFormula.eval_mono_of_pol r.body ?_ ?_ hbody⟩
        · intro b hb h1
          by_cases hbL : b ∈ (PropFD.mk k rs ds).localAtoms
          · rw [overrideVal_of_mem _ _ hbL] at h1 ⊢; exact hX h1
          · rw [overrideVal_of_not_mem _ _ hbL] at h1 ⊢
            by_cases hbSub : ∃ d ∈ ds, b ∈ d.definedAtoms
            · rcases hbSub with ⟨d, hd, hbd⟩
              rw [applySubdefsVal_of_mem hPw _ _ hd hbd] at h1 ⊢
              exact hSubLe d hd h1
            · push Not at hbSub
              rw [applySubdefsVal_of_not_mem ds _ _ hbSub] at h1 ⊢
              have hbNotDef : b ∉ (PropFD.mk k rs ds).definedAtoms := by
                rw [mem_definedAtoms_mk]
                rintro (h1' | ⟨d, hd, h2'⟩)
                · exact hbL ((mem_localAtoms_mk ..).mpr h1')
                · exact hbSub d hd h2'
              exact hIpos b
                ⟨(occursAtom_mk ..).mpr (Or.inl ⟨r, hr, Or.inr (Or.inl hb)⟩), hbNotDef⟩
                ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hb⟩)) h1
        · intro b hb h2
          have hbNotDef : b ∉ (PropFD.mk k rs ds).definedAtoms := fun hdef ↦
            hPos b hdef ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hb⟩))
          have hbL : b ∉ (PropFD.mk k rs ds).localAtoms := fun h ↦
            hbNotDef (localAtoms_subset_definedAtoms _ h)
          have hbSub : ∀ d ∈ ds, b ∉ d.definedAtoms := fun d hd h ↦
            hbNotDef (subdef_definedAtoms_subset hd h)
          rw [overrideVal_of_not_mem _ _ hbL, applySubdefsVal_of_not_mem ds _ _ hbSub] at h2 ⊢
          exact hIneg b
            ⟨(occursAtom_mk ..).mpr (Or.inl ⟨r, hr, Or.inr (Or.inr hb)⟩), hbNotDef⟩
            ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hb⟩)) h2
      · rcases (mem_definedAtoms_mk k rs ds a.1).mp a.2 with h1 | ⟨d, hd, hda⟩
        · exact False.elim (hloc ((mem_localAtoms_mk k rs ds a.1).mpr h1))
        · have hsub1 := opFun_subdef hWF I₁ X₁ hd ⟨a.1, hda⟩
          have hsub2 := opFun_subdef hWF I₂ X₂ hd ⟨a.1, hda⟩
          exact hsub2.mpr (hSubLe d hd (hsub1.mp ha))
    have hOpMono : ∀ I : α → Prop, Monotone (opFun (.mk k rs ds) I) := fun I X₁ X₂ hX ↦
      hstep_mono (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h) hX
    refine ⟨hOpMono, ?_⟩
    intro I₁ I₂ hIpos hIneg
    classical
    have hle : (⟨opFun (.mk k rs ds) I₁, hOpMono I₁⟩ : Set _ →o Set _) ≤
        ⟨opFun (.mk k rs ds) I₂, hOpMono I₂⟩ := fun X ↦ hstep_mono hIpos hIneg le_rfl
    cases k with
    | lfp =>
      unfold val
      simp only [hOpMono I₁, hOpMono I₂, ↓reduceDIte]
      exact OrderHom.lfp_le _ ((hle _).trans_eq (OrderHom.map_lfp _))
    | gfp =>
      unfold val
      simp only [hOpMono I₁, hOpMono I₂, ↓reduceDIte]
      exact OrderHom.le_gfp _ ((OrderHom.map_gfp _).symm.trans_le (hle _))

/-- Monotone fixpoint operator `op D hWF I : Set D.definedAtoms →o Set D.definedAtoms`. -/
noncomputable def op {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop) :
    Set D.definedAtoms →o Set D.definedAtoms :=
  ⟨opFun D I, (opFun_mono_and_val_mono D hWF).1 I⟩

@[simp]
theorem op_apply {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop)
    (X : Set D.definedAtoms) :
    op D hWF I X = opFun D I X := by rfl

theorem val_eq_lfp {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop)
    (hk : D.kind = .lfp) :
    val D I = (op D hWF I).lfp := by
  classical
  cases D with
  | mk k rs ds =>
    cases hk
    unfold val
    simp only [(opFun_mono_and_val_mono (.mk .lfp rs ds) hWF).1 I, ↓reduceDIte]
    rfl

theorem val_eq_gfp {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop)
    (hk : D.kind = .gfp) :
    val D I = (op D hWF I).gfp := by
  classical
  cases D with
  | mk k rs ds =>
    cases hk
    unfold val
    simp only [(opFun_mono_and_val_mono (.mk .gfp rs ds) hWF).1 I, ↓reduceDIte]
    rfl

theorem op_val {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop) :
    op D hWF I (val D I) = val D I := by
  cases hk : D.kind with
  | lfp => rw [val_eq_lfp D hWF I hk]; exact (op D hWF I).map_lfp
  | gfp => rw [val_eq_gfp D hWF I hk]; exact (op D hWF I).map_gfp

theorem val_congr_open {α : Type*} (D : PropFD α) (hWF : D.WellFormed) {I₁ I₂ : α → Prop}
    (h : ∀ a ∈ D.openAtoms, I₁ a ↔ I₂ a) :
    val D I₁ = val D I₂ :=
  le_antisymm
    ((opFun_mono_and_val_mono D hWF).2 (fun a ha _ ↦ (h a ha).mp) (fun a ha _ ↦ (h a ha).mpr))
    ((opFun_mono_and_val_mono D hWF).2 (fun a ha _ ↦ (h a ha).mpr) (fun a ha _ ↦ (h a ha).mp))

/-! ### Finite Kleene Iteration via `CslibFrontier.Foundations.Order.FiniteFixedPoint` -/

/-- Every `PropFD` has finitely many defined atoms. -/
@[instance_reducible]
noncomputable def definedAtomsFintype {α : Type*} (D : PropFD α) : Fintype D.definedAtoms := by
  classical
  exact Fintype.ofFinset D.definedAtomList.toFinset (fun a ↦ by simp [definedAtoms])

/-- Complement-dual order homomorphism `S ↦ (f (Sᶜ))ᶜ` for finite greatest fixed points. -/
private def dualComplHom {β : Type*} (f : Set β →o Set β) : Set β →o Set β where
  toFun S := (f Sᶜ)ᶜ
  monotone' _ _ h := Set.compl_subset_compl.mpr (f.monotone (Set.compl_subset_compl.mpr h))

private theorem iterate_dualComplHom_bot {β : Type*} (f : Set β →o Set β) (n : ℕ) :
    ((dualComplHom f)^[n]) ⊥ = ((f^[n]) ⊤)ᶜ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change (f (((f^[n]) ⊤)ᶜᶜ))ᶜ = _
    rw [compl_compl]

private theorem lfp_dualComplHom {β : Type*} (f : Set β →o Set β) :
    (dualComplHom f).lfp = f.gfpᶜ := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    change (f f.gfpᶜᶜ)ᶜ ≤ f.gfpᶜ
    rw [compl_compl, f.map_gfp]
  · change f.gfpᶜ ⊆ (dualComplHom f).lfp
    rw [Set.compl_subset_comm]
    have hfix : (f (dualComplHom f).lfpᶜ)ᶜ = (dualComplHom f).lfp := (dualComplHom f).map_lfp
    apply OrderHom.le_gfp
    change (dualComplHom f).lfpᶜ ≤ f (dualComplHom f).lfpᶜ
    rw [← compl_compl (f _), hfix]

/-- Finite Kleene convergence for propositional LFDs: `val D I` is reached in at most
`Fintype.card D.definedAtoms` iterations from `⊥` (reusing
`CslibFrontier.Foundations.Order.FiniteFixedPoint.OrderHom.iterate_card_bot_eq_lfp`). -/
theorem val_eq_iterate_bot {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop)
    (hk : D.kind = .lfp) :
    let _ : Fintype D.definedAtoms := definedAtomsFintype D
    val D I = ((op D hWF I)^[Fintype.card D.definedAtoms]) ⊥ := by
  let _ : Fintype D.definedAtoms := definedAtomsFintype D
  rw [val_eq_lfp D hWF I hk]
  exact (OrderHom.iterate_card_bot_eq_lfp (op D hWF I)).symm

/-- Finite Kleene convergence for propositional GFDs: `val D I` is reached in at most
`Fintype.card D.definedAtoms` iterations from `⊤`. -/
theorem val_eq_iterate_top {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop)
    (hk : D.kind = .gfp) :
    let _ : Fintype D.definedAtoms := definedAtomsFintype D
    val D I = ((op D hWF I)^[Fintype.card D.definedAtoms]) ⊤ := by
  let _ : Fintype D.definedAtoms := definedAtomsFintype D
  rw [val_eq_gfp D hWF I hk]
  have h1 := OrderHom.iterate_card_bot_eq_lfp (dualComplHom (op D hWF I))
  rw [iterate_dualComplHom_bot, lfp_dualComplHom] at h1
  exact (compl_inj_iff.mp h1).symm

/-! ### Models and Clark's Completion (Section 4.2.1) -/

/-- A valuation `I` models a propositional fixpoint definition `D` iff `I` agrees with `val D I`
on all defined atoms of `D`. -/
def Models {α : Type*} (I : α → Prop) (D : PropFD α) : Prop :=
  restrictVal I D.definedAtoms = val D I

theorem models_iff {α : Type*} (I : α → Prop) (D : PropFD α) :
    D.Models I ↔ ∀ a : D.definedAtoms, I a.1 ↔ a ∈ val D I := by
  constructor
  · intro h a; exact Set.ext_iff.mp h a
  · intro h; exact Set.ext h

theorem models_override_val {α : Type*} (D : PropFD α) (hWF : D.WellFormed) (I : α → Prop) :
    D.Models (overrideVal I (val D I)) := by
  rw [models_iff]
  intro a
  rw [overrideVal_of_mem I (val D I) a.2]
  have hEq : val D (overrideVal I (val D I)) = val D I :=
    val_congr_open D hWF (fun b hb ↦ overrideVal_of_not_mem I (val D I) hb.2)
  rw [hEq]

theorem models_imp_subdef_models {α : Type*} {k : FixpointKind} {rs : List (PropRule α)}
    {ds : List (PropFD α)} (hWF : (PropFD.mk k rs ds).WellFormed)
    {I : α → Prop} (hM : (PropFD.mk k rs ds).Models I) {d : PropFD α} (hd : d ∈ ds) :
    d.Models I := by
  rw [models_iff]
  intro a
  have hfix : op (.mk k rs ds) hWF I (restrictVal I (PropFD.mk k rs ds).definedAtoms) =
      restrictVal I (PropFD.mk k rs ds).definedAtoms := by
    rw [hM]; exact op_val (.mk k rs ds) hWF I
  have h1 := Set.ext_iff.mp hfix ⟨a.1, subdef_definedAtoms_subset hd a.2⟩
  rw [op_apply] at h1
  have h2 := opFun_subdef hWF I (restrictVal I (PropFD.mk k rs ds).definedAtoms) hd a
  have hloc : overrideVal I
      (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds))
        (restrictVal I (PropFD.mk k rs ds).definedAtoms)) = I :=
    overrideVal_restrictVal I (PropFD.mk k rs ds).localAtoms
  rw [hloc] at h2
  exact h1.symm.trans h2

theorem models_imp_local_completion {α : Type*} {k : FixpointKind} {rs : List (PropRule α)}
    {ds : List (PropFD α)} (hWF : (PropFD.mk k rs ds).WellFormed)
    {I : α → Prop} (hM : (PropFD.mk k rs ds).Models I)
    {a : α} (ha : a ∈ (PropFD.mk k rs ds).localAtoms) :
    I a ↔ evalRuleList rs I a := by
  have hfix : op (.mk k rs ds) hWF I (restrictVal I (PropFD.mk k rs ds).definedAtoms) =
      restrictVal I (PropFD.mk k rs ds).definedAtoms := by
    rw [hM]; exact op_val (.mk k rs ds) hWF I
  have h1 := Set.ext_iff.mp hfix ⟨a, localAtoms_subset_definedAtoms _ ha⟩
  rw [op_apply] at h1
  have h2 := opFun_local I (restrictVal I (PropFD.mk k rs ds).definedAtoms)
    ⟨a, localAtoms_subset_definedAtoms _ ha⟩ ha
  have hloc : overrideVal I
      (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds))
        (restrictVal I (PropFD.mk k rs ds).definedAtoms)) = I :=
    overrideVal_restrictVal I (PropFD.mk k rs ds).localAtoms
  rw [hloc] at h2
  have hpw := (wellFormed_mk k rs ds).mp hWF |>.2.2.2.1
  have hsub : applySubdefsVal ds I I = I := by
    funext b
    apply propext
    by_cases hmem : ∃ d ∈ ds, b ∈ d.definedAtoms
    · rcases hmem with ⟨d, hd, hbd⟩
      rw [applySubdefsVal_of_mem hpw I I hd hbd]
      exact ((models_iff I d).mp (models_imp_subdef_models hWF hM hd) ⟨b, hbd⟩).symm
    · push Not at hmem
      exact applySubdefsVal_of_not_mem ds I I hmem
  rw [hsub, hloc] at h2
  exact h1.symm.trans h2

/-- Clark's completion formula `p ≡ φ_p` of a single propositional rule `p ← φ_p` (§4.2.1). -/
def ruleCompletion {α : Type*} (r : PropRule α) : PropFormula α :=
  (PropFormula.atom r.head).iff r.body

/-- Clark's completion `Comp(Δ) = { p ≡ φ_p | (p ← φ_p) ∈ Δ }` of a propositional fixpoint
definition `Δ` (`main.tex:346`). -/
def completion {α : Type*} (D : PropFD α) : List (PropFormula α) :=
  D.allRules.map ruleCompletion

theorem completion_iff {α : Type*} (D : PropFD α) (I : α → Prop) :
    (∀ φ ∈ D.completion, φ.eval I) ↔ ∀ r ∈ D.allRules, (I r.head ↔ r.body.eval I) := by
  simp only [completion, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ruleCompletion, PropFormula.eval_iff, PropFormula.eval_atom]

/-- Section 4.2.1 (`main.tex:348`): every model of a well-formed unique-head propositional fixpoint
definition `D` satisfies its Clark completion `Comp(D)`. -/
theorem models_imp_completion {α : Type*} (D : PropFD α) (hWF : D.WellFormed)
    (hU : D.HasUniqueHeads) {I : α → Prop} (hM : D.Models I) :
    ∀ φ ∈ D.completion, φ.eval I := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    intro φ hφ
    simp only [completion, List.mem_map, mem_allRules_mk] at hφ
    rcases hφ with ⟨r, hr | ⟨d, hd, hr⟩, rfl⟩
    · rw [ruleCompletion, PropFormula.eval_iff, PropFormula.eval_atom]
      have hloc := models_imp_local_completion hWF hM
        ((mem_localAtoms_mk k rs ds r.head).mpr ⟨r, hr, rfl⟩)
      rw [hloc]
      constructor
      · rintro ⟨r', hr', hhead, hbody⟩
        have hNodupRs : (rs.map PropRule.head).Nodup := by
          unfold HasUniqueHeads allRules at hU
          rw [List.map_append, List.nodup_append] at hU
          exact hU.1
        have heq : r' = r := by
          rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
          rcases List.getElem_of_mem hr' with ⟨j, hj, rfl⟩
          have hij : i = j := by
            have h1 := hNodupRs.getElem_inj_iff
              (i := i) (j := j) (hi := by simp [hi]) (hj := by simp [hj])
            simp only [List.getElem_map] at h1
            exact h1.mp hhead.symm
          subst hij; rfl
        exact heq ▸ hbody
      · intro hbody; exact ⟨r, hr, rfl, hbody⟩
    · have hUd : d.HasUniqueHeads := by
        unfold HasUniqueHeads allRules at hU
        unfold HasUniqueHeads
        rw [List.map_append, List.nodup_append] at hU
        have hflat := hU.2.1
        rw [List.map_flatten, List.map_map, List.nodup_flatten] at hflat
        exact hflat.1 (d.allRules.map PropRule.head)
          (List.mem_map.mpr ⟨d, hd, rfl⟩)
      exact ih d hd ((wellFormed_mk k rs ds).mp hWF |>.1 d hd) hUd
        (models_imp_subdef_models hWF hM hd) (ruleCompletion r)
        (List.mem_map.mpr ⟨r, hr, rfl⟩)

end PropFD

/-- A `PC(FD)` theory consists of propositional formulas and propositional fixpoint definitions
(Section 2.3, `main.tex:241`). -/
structure PCFDTheory (α : Type*) where
  /-- Propositional formulas of the theory. -/
  formulas : Set (PropFormula α)
  /-- Propositional fixpoint definitions of the theory. -/
  defs : Set (PropFD α)

/-- A valuation `I : α → Prop` models a `PC(FD)` theory `T` iff it satisfies every formula and
every fixpoint definition in `T` (`main.tex:241`). -/
def PCFDTheory.Models {α : Type*} (I : α → Prop) (T : PCFDTheory α) : Prop :=
  (∀ φ ∈ T.formulas, φ.eval I) ∧ (∀ D ∈ T.defs, D.Models I)

theorem PCFDTheory.models_iff {α : Type*} (I : α → Prop) (T : PCFDTheory α) :
    T.Models I ↔ (∀ φ ∈ T.formulas, φ.eval I) ∧ (∀ D ∈ T.defs, D.Models I) := Iff.rfl

/-- A `PC(FD)` theory `T` is satisfiable if it admits a model `I : α → Prop`. -/
def PCFDTheory.Satisfiable {α : Type*} (T : PCFDTheory α) : Prop :=
  ∃ I : α → Prop, T.Models I

theorem PCFDTheory.satisfiable_iff {α : Type*} (T : PCFDTheory α) :
    T.Satisfiable ↔ ∃ I : α → Prop, T.Models I := Iff.rfl


end Papers.arxiv_1007_3819
