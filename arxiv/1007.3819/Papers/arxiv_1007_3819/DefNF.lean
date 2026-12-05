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
import Mathlib.Data.List.Dedup

/-!
# Definitional Normal Form (DefNF) and Tseitin Transformation

This module formalizes Definitional Normal Form (`DefNF`, Section 2.3, `main.tex:239`) for
propositional fixpoint definitions and proves that every well-formed `PropFD` can be transformed
in linear time into an equivalent well-formed unique-head `DefNFFD` via the Tseitin transformation,
preserving nesting depth and fixpoint alternation structure.

## Main definitions

- `DefNFKind`, `DefNFRule`, `DefNFFD`: syntax and semantics of DefNF propositional fixpoint
  definitions.
- `DefNFFD.toPropFD`, `DefNFFD.WellFormed`, `DefNFFD.Models`, `DefNFFD.IsAltDepthLeTwo`:
  embedding into `PropFD`, well-formedness (with unique heads), models, and alternation depth.
- `TseitinAtom`, `NNFProp`, `PropFD.toDefNF`: structural-path Tseitin transformation from arbitrary
  `PropFD α` to `DefNFFD (TseitinAtom α)`.

## Main results

- `PropFD.toDefNF_wellFormed`: `toDefNF` produces a well-formed unique-head `DefNFFD`.
- `PropFD.toDefNF_val_orig`: on every original defined atom, `val (toDefNF D)` agrees with `val D`.
- `PropFD.toDefNF_models_iff`: conservative model equivalence between `D` and `D.toDefNF`.
-/

public section

namespace Papers.arxiv_1007_3819

/-! ### Definitional Normal Form (Section 2.3, `main.tex:239`) -/

/-- Body connective of a DefNF rule: either a conjunction `⋀ B_p` or a disjunction `⋁ B_p`. -/
inductive DefNFKind where
  | conj
  | disj
  deriving DecidableEq, Repr

/-- A propositional rule in Definitional Normal Form: `head ← ⋀ lits` or `head ← ⋁ lits`. -/
structure DefNFRule (α : Type*) where
  /-- Head atom of the rule. -/
  head : α
  /-- Body connective (`.conj` or `.disj`). -/
  kind : DefNFKind
  /-- Body literals `B_p`. -/
  lits : List (Lit α)

/-- Direct evaluation of a DefNF rule body under valuation `I`. -/
def DefNFRule.eval {α : Type*} (I : α → Prop) (r : DefNFRule α) : Prop :=
  match r.kind with
  | .conj => ∀ l ∈ r.lits, l.eval I
  | .disj => ∃ l ∈ r.lits, l.eval I

theorem DefNFRule.eval_conj {α : Type*} (I : α → Prop) (h : α) (ls : List (Lit α)) :
    (DefNFRule.mk h .conj ls).eval I ↔ ∀ l ∈ ls, l.eval I := by rfl

theorem DefNFRule.eval_disj {α : Type*} (I : α → Prop) (h : α) (ls : List (Lit α)) :
    (DefNFRule.mk h .disj ls).eval I ↔ ∃ l ∈ ls, l.eval I := by rfl

theorem DefNFRule.eval_of_kind_conj {α : Type*} (I : α → Prop) {r : DefNFRule α}
    (hk : r.kind = .conj) : r.eval I ↔ ∀ l ∈ r.lits, l.eval I := by
  cases r; cases hk; rfl

theorem DefNFRule.eval_of_kind_disj {α : Type*} (I : α → Prop) {r : DefNFRule α}
    (hk : r.kind = .disj) : r.eval I ↔ ∃ l ∈ r.lits, l.eval I := by
  cases r; cases hk; rfl

/-- Convert a DefNF rule to a `PropRule`. -/
def DefNFRule.toPropRule {α : Type*} (r : DefNFRule α) : PropRule α :=
  match r.kind with
  | .conj => ⟨r.head, PropFormula.bigAnd (r.lits.map PropFormula.ofLit)⟩
  | .disj => ⟨r.head, PropFormula.bigOr (r.lits.map PropFormula.ofLit)⟩

theorem DefNFRule.toPropRule_conj {α : Type*} (h : α) (ls : List (Lit α)) :
    (DefNFRule.mk h .conj ls).toPropRule = ⟨h, PropFormula.bigAnd (ls.map PropFormula.ofLit)⟩ := by
  rfl

theorem DefNFRule.toPropRule_disj {α : Type*} (h : α) (ls : List (Lit α)) :
    (DefNFRule.mk h .disj ls).toPropRule = ⟨h, PropFormula.bigOr (ls.map PropFormula.ofLit)⟩ := by
  rfl

@[simp]
theorem DefNFRule.toPropRule_head {α : Type*} (r : DefNFRule α) :
    r.toPropRule.head = r.head := by
  cases r with
  | mk h k ls => cases k <;> rfl

theorem DefNFRule.toPropRule_eval {α : Type*} (I : α → Prop) (r : DefNFRule α) :
    r.toPropRule.body.eval I ↔ r.eval I := by
  cases r with
  | mk h k ls =>
    cases k <;> simp [toPropRule, eval]

theorem DefNFRule.toPropRule_occursWithPol {α : Type*} (r : DefNFRule α) (pol : Bool) (a : α) :
    PropFormula.OccursWithPol r.toPropRule.body pol a ↔
      ∃ l ∈ r.lits, pol = l.isPos ∧ l.atom = a := by
  cases r with
  | mk h k ls =>
    cases k
    · simp [toPropRule, PropFormula.occursWithPol_bigAnd, PropFormula.occursWithPol_ofLit]
    · simp [toPropRule, PropFormula.occursWithPol_bigOr, PropFormula.occursWithPol_ofLit]

/-- A propositional fixpoint definition in Definitional Normal Form (`DefNF`). -/
inductive DefNFFD (α : Type*) where
  | mk (kind : FixpointKind) (rules : List (DefNFRule α)) (subdefs : List (DefNFFD α)) :
      DefNFFD α

namespace DefNFFD

/-- Structural induction principle for `DefNFFD`. -/
theorem ind {α : Type*} {motive : DefNFFD α → Prop}
    (hmk : ∀ k rs ds, (∀ d ∈ ds, motive d) → motive (.mk k rs ds)) :
    ∀ D : DefNFFD α, motive D
  | .mk k rs ds =>
    hmk k rs ds (fun d hd ↦
      have : sizeOf d < sizeOf (DefNFFD.mk k rs ds) := by
        have h1 := List.sizeOf_lt_of_mem hd
        simp only [mk.sizeOf_spec]; omega
      ind hmk d)
termination_by D => sizeOf D

/-- Fixpoint kind of a `DefNFFD`. -/
def kind {α : Type*} : DefNFFD α → FixpointKind
  | .mk k _ _ => k

/-- Top-level DefNF rules of a `DefNFFD`. -/
def rules {α : Type*} : DefNFFD α → List (DefNFRule α)
  | .mk _ rs _ => rs

/-- Immediate subdefinitions of a `DefNFFD`. -/
def subdefs {α : Type*} : DefNFFD α → List (DefNFFD α)
  | .mk _ _ ds => ds

/-- Flat list of all DefNF rules in `D`. -/
def allRules {α : Type*} : DefNFFD α → List (DefNFRule α)
  | .mk _ rs ds => rs ++ (ds.map allRules).flatten

/-- Embed a `DefNFFD` into `PropFD`. -/
def toPropFD {α : Type*} : DefNFFD α → PropFD α
  | .mk k rs ds => .mk k (rs.map DefNFRule.toPropRule) (ds.map toPropFD)

@[simp]
theorem kind_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).kind = k := by rfl

@[simp]
theorem rules_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) : (DefNFFD.mk k rs ds).rules = rs := by rfl

@[simp]
theorem subdefs_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) : (DefNFFD.mk k rs ds).subdefs = ds := by rfl

theorem allRules_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).allRules = rs ++ (ds.map allRules).flatten := by
  rw [allRules]

theorem toPropFD_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).toPropFD = .mk k (rs.map DefNFRule.toPropRule) (ds.map toPropFD) := by
  rw [toPropFD]

theorem toPropFD_allRules {α : Type*} (D : DefNFFD α) :
    D.toPropFD.allRules = D.allRules.map DefNFRule.toPropRule := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    rw [toPropFD, PropFD.allRules_mk, allRules, List.map_append, List.map_flatten, List.map_map,
      List.map_map]
    congr 2
    exact List.map_congr_left (fun d hd ↦ ih d hd)

/-- A `DefNFFD` is well-formed iff its underlying `PropFD` is well-formed and has unique heads
(at most one rule per defined atom, `main.tex:239`). -/
def WellFormed {α : Type*} (D : DefNFFD α) : Prop :=
  D.toPropFD.WellFormed ∧ D.toPropFD.HasUniqueHeads

theorem wellFormed_iff {α : Type*} (D : DefNFFD α) :
    D.WellFormed ↔ D.toPropFD.WellFormed ∧ D.toPropFD.HasUniqueHeads := by rfl

/-- Models of a `DefNFFD` are models of its underlying `PropFD`. -/
def Models {α : Type*} (I : α → Prop) (D : DefNFFD α) : Prop :=
  D.toPropFD.Models I

theorem models_iff {α : Type*} (I : α → Prop) (D : DefNFFD α) :
    D.Models I ↔ D.toPropFD.Models I := by rfl

theorem wellFormed_toPropFD {α : Type*} {D : DefNFFD α} (h : D.WellFormed) :
    D.toPropFD.WellFormed := h.1

theorem wellFormed_uniqueHeads {α : Type*} {D : DefNFFD α} (h : D.WellFormed) :
    D.toPropFD.HasUniqueHeads := h.2

/-- A `DefNFFD` has alternating nesting depth at most 2 if every immediate subdefinition has the
opposite fixpoint kind and contains no further nested subdefinitions. -/
def IsAltDepthLeTwo {α : Type*} : DefNFFD α → Prop
  | .mk k _ ds => ∀ d ∈ ds, d.kind ≠ k ∧ d.subdefs = []

theorem isAltDepthLeTwo_mk {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) :
    (DefNFFD.mk k rs ds).IsAltDepthLeTwo ↔ ∀ d ∈ ds, d.kind ≠ k ∧ d.subdefs = [] := by rfl

/-- Every immediate subdefinition of a well-formed `DefNFFD` is well-formed. -/
theorem wellFormed_subdef {α : Type*} {k : FixpointKind} {rs : List (DefNFRule α)}
    {ds : List (DefNFFD α)} (hWF : (DefNFFD.mk k rs ds).WellFormed)
    {d : DefNFFD α} (hd : d ∈ ds) :
    d.WellFormed := by
  refine ⟨?_, ?_⟩
  · have h1 := hWF.1
    rw [toPropFD, PropFD.wellFormed_mk] at h1
    exact h1.1 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · have hU := (PropFD.hasUniqueHeads_iff _).mp hWF.2
    rw [PropFD.hasUniqueHeads_iff]
    rw [toPropFD, PropFD.allRules_mk, List.map_append, List.nodup_append] at hU
    have hflat := hU.2.1
    rw [List.map_flatten, List.map_map, List.map_map, List.nodup_flatten] at hflat
    exact hflat.1 (d.toPropFD.allRules.map PropRule.head)
      (List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- Unique-head lookup: if `D` is well-formed and `r ∈ D.allRules` has head `h`, any other rule
`r' ∈ D.allRules` with head `h` equals `r`. -/
theorem rule_eq_of_head_eq {α : Type*} {D : DefNFFD α} (hWF : D.WellFormed)
    {r₁ r₂ : DefNFRule α} (h₁ : r₁ ∈ D.allRules) (h₂ : r₂ ∈ D.allRules)
    (heq : r₁.head = r₂.head) : r₁ = r₂ := by
  have hNodup : (D.allRules.map DefNFRule.head).Nodup := by
    have hU := (PropFD.hasUniqueHeads_iff _).mp hWF.2
    rw [toPropFD_allRules, List.map_map] at hU
    have hfun : (PropRule.head ∘ DefNFRule.toPropRule : DefNFRule α → α) = DefNFRule.head := by
      funext r; exact DefNFRule.toPropRule_head r
    rwa [hfun] at hU
  rcases List.getElem_of_mem h₁ with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem h₂ with ⟨j, hj, rfl⟩
  have hij : i = j := by
    have h1 := hNodup.getElem_inj_iff
      (i := i) (j := j) (hi := by simp [hi]) (hj := by simp [hj])
    simp only [List.getElem_map] at h1
    exact h1.mp heq
  subst hij; rfl

end DefNFFD

/-! ### Negation Normal Form and Structural-Path Tseitin Transformation -/

/-- Propositional negation normal form (NNF) formulas. -/
inductive NNFProp (α : Type*) where
  | bot : NNFProp α
  | top : NNFProp α
  | lit (l : Lit α) : NNFProp α
  | and (φ ψ : NNFProp α) : NNFProp α
  | or (φ ψ : NNFProp α) : NNFProp α

namespace NNFProp

/-- Convert an arbitrary `PropFormula α` at polarity `pol` to negation normal form. -/
def ofFormula {α : Type*} : Bool → PropFormula α → NNFProp α
  | true, .bot => .bot
  | false, .bot => .top
  | true, .top => .top
  | false, .top => .bot
  | true, .atom a => .lit (.pos a)
  | false, .atom a => .lit (.neg a)
  | pol, .not φ => ofFormula (!pol) φ
  | true, .and φ ψ => .and (ofFormula true φ) (ofFormula true ψ)
  | false, .and φ ψ => .or (ofFormula false φ) (ofFormula false ψ)
  | true, .or φ ψ => .or (ofFormula true φ) (ofFormula true ψ)
  | false, .or φ ψ => .and (ofFormula false φ) (ofFormula false ψ)

/-- Evaluate an `NNFProp` formula under valuation `I`. -/
def eval {α : Type*} (I : α → Prop) : NNFProp α → Prop
  | .bot => False
  | .top => True
  | .lit l => l.eval I
  | .and φ ψ => φ.eval I ∧ ψ.eval I
  | .or φ ψ => φ.eval I ∨ ψ.eval I

/-- Polarity-tracked occurrence in an `NNFProp` formula. -/
def OccursWithPol {α : Type*} : NNFProp α → Bool → α → Prop
  | .bot, _, _ => False
  | .top, _, _ => False
  | .lit l, pol, a => pol = l.isPos ∧ l.atom = a
  | .and φ ψ, pol, a => OccursWithPol φ pol a ∨ OccursWithPol ψ pol a
  | .or φ ψ, pol, a => OccursWithPol φ pol a ∨ OccursWithPol ψ pol a

/-- Subformula indexed by a top-down binary path (`false` = left, `true` = right). -/
def subAt {α : Type*} : List Bool → NNFProp α → NNFProp α
  | [], φ => φ
  | false :: p, .and φ _ => subAt p φ
  | true :: p, .and _ ψ => subAt p ψ
  | false :: p, .or φ _ => subAt p φ
  | true :: p, .or _ ψ => subAt p ψ
  | _ :: _, φ => φ

theorem ofFormula_eval {α : Type*} (I : α → Prop) (φ : PropFormula α) :
    ∀ pol : Bool, (ofFormula pol φ).eval I ↔ if pol then φ.eval I else ¬ φ.eval I := by
  induction φ with
  | bot => intro pol; cases pol <;> simp [ofFormula, eval]
  | top => intro pol; cases pol <;> simp [ofFormula, eval]
  | atom a => intro pol; cases pol <;> simp [ofFormula, eval]
  | not φ ih =>
    intro pol; cases pol <;> simp [ofFormula, ih]
  | and φ ψ ih₁ ih₂ =>
    intro pol; cases pol
    · simp only [ofFormula, eval, Bool.false_eq_true, ↓reduceIte, PropFormula.eval_and,
        ih₁ false, ih₂ false, not_and_or]
    · simp only [ofFormula, eval, ↓reduceIte, PropFormula.eval_and, ih₁ true, ih₂ true]
  | or φ ψ ih₁ ih₂ =>
    intro pol; cases pol
    · simp only [ofFormula, eval, Bool.false_eq_true, ↓reduceIte, PropFormula.eval_or,
        ih₁ false, ih₂ false, not_or]
    · simp only [ofFormula, eval, ↓reduceIte, PropFormula.eval_or, ih₁ true, ih₂ true]

theorem ofFormula_occursWithPol {α : Type*} (φ : PropFormula α) :
    ∀ (pol q : Bool) (a : α),
      OccursWithPol (ofFormula pol φ) q a ↔
        PropFormula.OccursWithPol φ (if pol then q else !q) a := by
  induction φ with
  | bot => intro pol q a; cases pol <;> simp [ofFormula, OccursWithPol]
  | top => intro pol q a; cases pol <;> simp [ofFormula, OccursWithPol]
  | atom b =>
    intro pol q a; cases pol <;> cases q <;> simp [ofFormula, OccursWithPol]
  | not φ ih =>
    intro pol q a; cases pol <;> simp [ofFormula, ih]
  | and φ ψ ih₁ ih₂ =>
    intro pol q a; cases pol <;> simp [ofFormula, OccursWithPol, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    intro pol q a; cases pol <;> simp [ofFormula, OccursWithPol, ih₁, ih₂]

theorem subAt_append {α : Type*} (s₁ s₂ : List Bool) (φ : NNFProp α) :
    ∀ ψ : NNFProp α, subAt s₁ φ = ψ →
      subAt (s₁ ++ s₂) φ = subAt s₂ ψ := by
  induction s₁ generalizing φ with
  | nil => intro ψ h; subst h; rfl
  | cons b s₁ ih =>
    intro ψ h
    cases φ with
    | and φ₁ φ₂ =>
      cases b
      · exact ih φ₁ ψ h
      · exact ih φ₂ ψ h
    | or φ₁ φ₂ =>
      cases b
      · exact ih φ₁ ψ h
      · exact ih φ₂ ψ h
    | bot =>
      simp only [subAt, List.cons_append] at h ⊢
      subst h; cases s₂ with | nil => rfl | cons b' _ => cases b' <;> rfl
    | top =>
      simp only [subAt, List.cons_append] at h ⊢
      subst h; cases s₂ with | nil => rfl | cons b' _ => cases b' <;> rfl
    | lit l =>
      simp only [subAt, List.cons_append] at h ⊢
      subst h; cases s₂ with | nil => rfl | cons b' _ => cases b' <;> rfl

end NNFProp

/-- Extended atom type for the Tseitin DefNF transformation: original atoms `.orig a` plus
structurally addressed auxiliary atoms `.aux head path`. -/
inductive TseitinAtom (α : Type*) where
  | orig (a : α) : TseitinAtom α
  | aux (head : α) (path : List Bool) : TseitinAtom α
  deriving DecidableEq

/-- Rule head assigned to subformula path `s` under original head `h`: `.orig h` at root `[]`,
and `.aux h s` at non-empty paths. -/
def tseitinHead {α : Type*} (h : α) : List Bool → TseitinAtom α
  | [] => .orig h
  | b :: s => .aux h (b :: s)

/-- Emit linear-size DefNF Tseitin rules for NNF subformula `φ` at path `s` under head `h`. -/
def tseitinRules {α : Type*} (h : α) (s : List Bool) :
    NNFProp α → List (DefNFRule (TseitinAtom α))
  | .bot => [⟨tseitinHead h s, .disj, []⟩]
  | .top => [⟨tseitinHead h s, .conj, []⟩]
  | .lit l => [⟨tseitinHead h s, .conj, [l.map .orig]⟩]
  | .and φ₁ φ₂ =>
    ⟨tseitinHead h s, .conj,
      [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩ ::
    (tseitinRules h (s ++ [false]) φ₁ ++ tseitinRules h (s ++ [true]) φ₂)
  | .or φ₁ φ₂ =>
    ⟨tseitinHead h s, .disj,
      [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩ ::
    (tseitinRules h (s ++ [false]) φ₁ ++ tseitinRules h (s ++ [true]) φ₂)

private theorem tseitinHead_ne_of_append_ne {α : Type*} (h : α) {s₁ s₂ : List Bool}
    (hne : s₁ ≠ s₂) : tseitinHead h s₁ ≠ tseitinHead h s₂ := by
  cases s₁ with
  | nil =>
    cases s₂ with
    | nil => exact False.elim (hne rfl)
    | cons b₂ t₂ => intro heq; cases heq
  | cons b₁ t₁ =>
    cases s₂ with
    | nil => intro heq; cases heq
    | cons b₂ t₂ =>
      intro heq; cases heq; exact hne rfl

private theorem tseitinRules_head_prefix {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α) :
    ∀ r ∈ tseitinRules h s φ, ∃ s', r.head = tseitinHead h s' ∧ s <+: s' := by
  induction φ generalizing s with
  | bot =>
    intro r hr; simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    exact ⟨s, rfl, List.prefix_refl s⟩
  | top =>
    intro r hr; simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    exact ⟨s, rfl, List.prefix_refl s⟩
  | lit l =>
    intro r hr; simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    exact ⟨s, rfl, List.prefix_refl s⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro r hr
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · exact ⟨s, rfl, List.prefix_refl s⟩
    · rcases ih₁ (s ++ [false]) r h1 with ⟨s', heq, hp⟩
      exact ⟨s', heq, (List.prefix_append s [false]).trans hp⟩
    · rcases ih₂ (s ++ [true]) r h2 with ⟨s', heq, hp⟩
      exact ⟨s', heq, (List.prefix_append s [true]).trans hp⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro r hr
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · exact ⟨s, rfl, List.prefix_refl s⟩
    · rcases ih₁ (s ++ [false]) r h1 with ⟨s', heq, hp⟩
      exact ⟨s', heq, (List.prefix_append s [false]).trans hp⟩
    · rcases ih₂ (s ++ [true]) r h2 with ⟨s', heq, hp⟩
      exact ⟨s', heq, (List.prefix_append s [true]).trans hp⟩

private theorem tseitinRules_root_mem {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α) :
    ∃ r ∈ tseitinRules h s φ, r.head = tseitinHead h s := by
  cases φ <;> simp [tseitinRules]

private theorem tseitinRules_nodup {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α) :
    ((tseitinRules h s φ).map DefNFRule.head).Nodup := by
  have hdisj_ft : ∀ {s₀ s₁ s₂ : List Bool},
      (s₀ ++ [false]) <+: s₁ → (s₀ ++ [true]) <+: s₂ → s₁ ≠ s₂ := by
    rintro s₀ s₁ s₂ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩ hEq
    rw [List.append_assoc, List.append_assoc] at hEq
    have h2 := List.append_cancel_left hEq
    cases h2
  have hne_self : ∀ {s₀ : List Bool} {b : Bool} {s₁ : List Bool}, (s₀ ++ [b]) <+: s₁ → s₀ ≠ s₁ := by
    rintro s₀ b s₁ ⟨t, rfl⟩ hEq
    have hlen := congrArg List.length hEq
    simp at hlen
  induction φ generalizing s with
  | bot => simp [tseitinRules]
  | top => simp [tseitinRules]
  | lit l => simp [tseitinRules]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [tseitinRules, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append,
      List.mem_append, List.mem_map]
    refine ⟨?_, ih₁ (s ++ [false]), ih₂ (s ++ [true]), ?_⟩
    · rintro (⟨r, hr, heq⟩ | ⟨r, hr, heq⟩)
      · rcases tseitinRules_head_prefix h (s ++ [false]) φ₁ r hr with ⟨s', hs', hp⟩
        exact tseitinHead_ne_of_append_ne h (hne_self hp) (hs'.symm.trans heq).symm
      · rcases tseitinRules_head_prefix h (s ++ [true]) φ₂ r hr with ⟨s', hs', hp⟩
        exact tseitinHead_ne_of_append_ne h (hne_self hp) (hs'.symm.trans heq).symm
    · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hEq
      rcases tseitinRules_head_prefix h (s ++ [false]) φ₁ r₁ hr₁ with ⟨s₁, hs₁, hp₁⟩
      rcases tseitinRules_head_prefix h (s ++ [true]) φ₂ r₂ hr₂ with ⟨s₂, hs₂, hp₂⟩
      exact tseitinHead_ne_of_append_ne h (hdisj_ft hp₁ hp₂) (hs₁.symm.trans (hEq.trans hs₂))
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [tseitinRules, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append,
      List.mem_append, List.mem_map]
    refine ⟨?_, ih₁ (s ++ [false]), ih₂ (s ++ [true]), ?_⟩
    · rintro (⟨r, hr, heq⟩ | ⟨r, hr, heq⟩)
      · rcases tseitinRules_head_prefix h (s ++ [false]) φ₁ r hr with ⟨s', hs', hp⟩
        exact tseitinHead_ne_of_append_ne h (hne_self hp) (hs'.symm.trans heq).symm
      · rcases tseitinRules_head_prefix h (s ++ [true]) φ₂ r hr with ⟨s', hs', hp⟩
        exact tseitinHead_ne_of_append_ne h (hne_self hp) (hs'.symm.trans heq).symm
    · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hEq
      rcases tseitinRules_head_prefix h (s ++ [false]) φ₁ r₁ hr₁ with ⟨s₁, hs₁, hp₁⟩
      rcases tseitinRules_head_prefix h (s ++ [true]) φ₂ r₂ hr₂ with ⟨s₂, hs₂, hp₂⟩
      exact tseitinHead_ne_of_append_ne h (hdisj_ft hp₁ hp₂) (hs₁.symm.trans (hEq.trans hs₂))

private theorem tseitinRules_lit_spec {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α) :
    ∀ r ∈ tseitinRules h s φ, ∀ l ∈ r.lits,
      (∃ a, l.atom = .orig a ∧ NNFProp.OccursWithPol φ l.isPos a) ∨
      (l.isPos = true ∧ ∃ r' ∈ tseitinRules h s φ, r'.head = l.atom) := by
  induction φ generalizing s with
  | bot => intro r hr l hl; simp only [tseitinRules, List.mem_singleton] at hr; subst hr; cases hl
  | top => intro r hr l hl; simp only [tseitinRules, List.mem_singleton] at hr; subst hr; cases hl
  | lit l₀ =>
    intro r hr l hl
    simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    simp only [List.mem_singleton] at hl; subst hl
    left
    cases l₀ with
    | pos a => exact ⟨a, by simp, ⟨by simp, by simp⟩⟩
    | neg a => exact ⟨a, by simp, ⟨by simp, by simp⟩⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro r hr l hl
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · right; refine ⟨by simp, ?_⟩
        rcases tseitinRules_root_mem h (s ++ [false]) φ₁ with ⟨r', hr', heq⟩
        exact ⟨r', by simp [tseitinRules, hr'], by rw [Lit.atom_pos]; exact heq⟩
      · right; refine ⟨by simp, ?_⟩
        rcases tseitinRules_root_mem h (s ++ [true]) φ₂ with ⟨r', hr', heq⟩
        exact ⟨r', by simp [tseitinRules, hr'], by rw [Lit.atom_pos]; exact heq⟩
    · rcases ih₁ _ r h1 l hl with ⟨a, ha, hocc⟩ | ⟨hp, r', hr', heq⟩
      · exact Or.inl ⟨a, ha, Or.inl hocc⟩
      · exact Or.inr ⟨hp, r', by simp [tseitinRules, hr'], heq⟩
    · rcases ih₂ _ r h2 l hl with ⟨a, ha, hocc⟩ | ⟨hp, r', hr', heq⟩
      · exact Or.inl ⟨a, ha, Or.inr hocc⟩
      · exact Or.inr ⟨hp, r', by simp [tseitinRules, hr'], heq⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro r hr l hl
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · right; refine ⟨by simp, ?_⟩
        rcases tseitinRules_root_mem h (s ++ [false]) φ₁ with ⟨r', hr', heq⟩
        exact ⟨r', by simp [tseitinRules, hr'], by rw [Lit.atom_pos]; exact heq⟩
      · right; refine ⟨by simp, ?_⟩
        rcases tseitinRules_root_mem h (s ++ [true]) φ₂ with ⟨r', hr', heq⟩
        exact ⟨r', by simp [tseitinRules, hr'], by rw [Lit.atom_pos]; exact heq⟩
    · rcases ih₁ _ r h1 l hl with ⟨a, ha, hocc⟩ | ⟨hp, r', hr', heq⟩
      · exact Or.inl ⟨a, ha, Or.inl hocc⟩
      · exact Or.inr ⟨hp, r', by simp [tseitinRules, hr'], heq⟩
    · rcases ih₂ _ r h2 l hl with ⟨a, ha, hocc⟩ | ⟨hp, r', hr', heq⟩
      · exact Or.inl ⟨a, ha, Or.inr hocc⟩
      · exact Or.inr ⟨hp, r', by simp [tseitinRules, hr'], heq⟩

/-- If valuation `V` satisfies the rule equations for all `r ∈ tseitinRules h s φ` (in either
direction `→` or `←`), then `V (tseitinHead h s)` tracks `φ.eval (V ∘ .orig)`. -/
private theorem tseitinRules_eval_imp {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α)
    (V : TseitinAtom α → Prop)
    (hstep : ∀ r ∈ tseitinRules h s φ, r.eval V → V r.head) :
    φ.eval (V ∘ .orig) → V (tseitinHead h s) := by
  induction φ generalizing s with
  | bot => intro hf; exact False.elim hf
  | top =>
    intro _
    exact hstep ⟨tseitinHead h s, .conj, []⟩ (by simp [tseitinRules]) (fun _ hl ↦ by cases hl)
  | lit l =>
    intro hl
    change l.eval (V ∘ .orig) at hl
    refine hstep ⟨tseitinHead h s, .conj, [l.map .orig]⟩ (by simp [tseitinRules]) (fun l' hl' ↦ ?_)
    simp only [List.mem_singleton] at hl'; subst hl'
    exact (Lit.eval_map .orig V l).mpr hl
  | and φ₁ φ₂ ih₁ ih₂ =>
    rintro ⟨h1, h2⟩
    have hv1 := ih₁ (s ++ [false]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr])) h1
    have hv2 := ih₂ (s ++ [true]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr])) h2
    refine hstep ⟨tseitinHead h s, .conj,
      [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩
      (by simp [tseitinRules]) (fun l hl ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (Lit.eval_pos V _).mpr hv1
    · exact (Lit.eval_pos V _).mpr hv2
  | or φ₁ φ₂ ih₁ ih₂ =>
    rintro (h1 | h2)
    · have hv1 := ih₁ (s ++ [false]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr])) h1
      exact hstep ⟨tseitinHead h s, .disj,
        [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩
        (by simp [tseitinRules]) ⟨_, by simp, (Lit.eval_pos V _).mpr hv1⟩
    · have hv2 := ih₂ (s ++ [true]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr])) h2
      exact hstep ⟨tseitinHead h s, .disj,
        [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩
        (by simp [tseitinRules]) ⟨_, by simp, (Lit.eval_pos V _).mpr hv2⟩

private theorem tseitinRules_imp_eval {α : Type*} (h : α) (s : List Bool) (φ : NNFProp α)
    (V : TseitinAtom α → Prop)
    (hstep : ∀ r ∈ tseitinRules h s φ, V r.head → r.eval V) :
    V (tseitinHead h s) → φ.eval (V ∘ .orig) := by
  induction φ generalizing s with
  | bot =>
    intro hv
    rcases hstep ⟨tseitinHead h s, .disj, []⟩ (by simp [tseitinRules]) hv with ⟨_, hl, _⟩
    cases hl
  | top => intro _; trivial
  | lit l =>
    intro hv
    exact (Lit.eval_map .orig V l).mp
      (hstep ⟨tseitinHead h s, .conj, [l.map .orig]⟩ (by simp [tseitinRules]) hv _ (by simp))
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hv
    have hall := hstep ⟨tseitinHead h s, .conj,
      [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩
      (by simp [tseitinRules]) hv
    exact ⟨ih₁ (s ++ [false]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr]))
             ((Lit.eval_pos V _).mp (hall _ (by simp))),
           ih₂ (s ++ [true]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr]))
             ((Lit.eval_pos V _).mp (hall _ (by simp)))⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hv
    rcases hstep ⟨tseitinHead h s, .disj,
      [.pos (tseitinHead h (s ++ [false])), .pos (tseitinHead h (s ++ [true]))]⟩
      (by simp [tseitinRules]) hv with ⟨l, hl, hlv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl (ih₁ (s ++ [false]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr]))
        ((Lit.eval_pos V _).mp hlv))
    · exact Or.inr (ih₂ (s ++ [true]) (fun r hr ↦ hstep r (by simp [tseitinRules, hr]))
        ((Lit.eval_pos V _).mp hlv))

/-- Canonical valuation of Tseitin rules from a valuation `W : α → Prop` on original atoms:
each node `tseitinHead h s'` evaluates to `(subAt s' φ_root).eval W`. -/
private theorem tseitinRules_eval_subAt {α : Type*} (h : α) (φ₀ : NNFProp α) (W : α → Prop)
    (V : TseitinAtom α → Prop)
    (hOrig : ∀ a, V (.orig a) ↔ W a)
    (hAux : ∀ s', s' ≠ [] → (∃ r ∈ tseitinRules h [] φ₀, r.head = .aux h s') →
      (V (.aux h s') ↔ (NNFProp.subAt s' φ₀).eval W)) :
    ∀ (s : List Bool) (φ : NNFProp α), NNFProp.subAt s φ₀ = φ →
      (∀ r ∈ tseitinRules h s φ, r ∈ tseitinRules h [] φ₀) →
      ∀ r ∈ tseitinRules h s φ, ∀ s', r.head = tseitinHead h s' →
        (r.eval V ↔ (NNFProp.subAt s' φ₀).eval W) := by
  intro s φ
  induction φ generalizing s with
  | bot =>
    intro hsub _ r hr s' hs'
    simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    have hss : s = s' := by
      by_contra hne; exact tseitinHead_ne_of_append_ne h hne hs'
    subst hss; rw [hsub]; simp [DefNFRule.eval, NNFProp.eval]
  | top =>
    intro hsub _ r hr s' hs'
    simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    have hss : s = s' := by
      by_contra hne; exact tseitinHead_ne_of_append_ne h hne hs'
    subst hss; rw [hsub]; simp [DefNFRule.eval, NNFProp.eval]
  | lit l =>
    intro hsub _ r hr s' hs'
    simp only [tseitinRules, List.mem_singleton] at hr; subst hr
    have hss : s = s' := by
      by_contra hne; exact tseitinHead_ne_of_append_ne h hne hs'
    subst hss; rw [hsub]; simp only [DefNFRule.eval, NNFProp.eval, List.mem_singleton, forall_eq]
    rw [Lit.eval_map]
    cases l with
    | pos a => rw [Lit.eval_pos, Lit.eval_pos]; exact hOrig a
    | neg a => rw [Lit.eval_neg, Lit.eval_neg]; exact not_congr (hOrig a)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hsub hmem0 r hr s' hs'
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · have hss : s = s' := by
        by_contra hne; exact tseitinHead_ne_of_append_ne h hne hs'
      subst hss
      have hsf : NNFProp.subAt (s ++ [false]) φ₀ = φ₁ := by
        rw [NNFProp.subAt_append s [false] φ₀ _ hsub]; rfl
      have hst : NNFProp.subAt (s ++ [true]) φ₀ = φ₂ := by
        rw [NNFProp.subAt_append s [true] φ₀ _ hsub]; rfl
      have hfne : s ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil s (by simp)
      have htne : s ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil s (by simp)
      have hauxHead : ∀ p, p ≠ [] → tseitinHead h p = .aux h p := fun p hp ↦ by
        cases p with | nil => exact False.elim (hp rfl) | cons b p => rfl
      have hrm1 : ∃ r' ∈ tseitinRules h [] φ₀, r'.head = .aux h (s ++ [false]) := by
        rcases tseitinRules_root_mem h (s ++ [false]) φ₁ with ⟨r', hr', heq⟩
        exact ⟨r', hmem0 r' (by simp [tseitinRules, hr']), heq.trans (hauxHead _ hfne)⟩
      have hrm2 : ∃ r' ∈ tseitinRules h [] φ₀, r'.head = .aux h (s ++ [true]) := by
        rcases tseitinRules_root_mem h (s ++ [true]) φ₂ with ⟨r', hr', heq⟩
        exact ⟨r', hmem0 r' (by simp [tseitinRules, hr']), heq.trans (hauxHead _ htne)⟩
      have hv1 : V (tseitinHead h (s ++ [false])) ↔ φ₁.eval W := by
        rw [hauxHead _ hfne, hAux _ hfne hrm1, hsf]
      have hv2 : V (tseitinHead h (s ++ [true])) ↔ φ₂.eval W := by
        rw [hauxHead _ htne, hAux _ htne hrm2, hst]
      rw [hsub]
      simp [DefNFRule.eval, NNFProp.eval, hv1, hv2]
    · exact ih₁ (s ++ [false])
        (by rw [NNFProp.subAt_append s [false] φ₀ _ hsub]; rfl)
        (fun r' hr' ↦ hmem0 r' (by simp [tseitinRules, hr'])) r h1 s' hs'
    · exact ih₂ (s ++ [true])
        (by rw [NNFProp.subAt_append s [true] φ₀ _ hsub]; rfl)
        (fun r' hr' ↦ hmem0 r' (by simp [tseitinRules, hr'])) r h2 s' hs'
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hsub hmem0 r hr s' hs'
    simp only [tseitinRules, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | h1 | h2
    · have hss : s = s' := by
        by_contra hne; exact tseitinHead_ne_of_append_ne h hne hs'
      subst hss
      have hsf : NNFProp.subAt (s ++ [false]) φ₀ = φ₁ := by
        rw [NNFProp.subAt_append s [false] φ₀ _ hsub]; rfl
      have hst : NNFProp.subAt (s ++ [true]) φ₀ = φ₂ := by
        rw [NNFProp.subAt_append s [true] φ₀ _ hsub]; rfl
      have hfne : s ++ [false] ≠ [] := List.append_ne_nil_of_right_ne_nil s (by simp)
      have htne : s ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil s (by simp)
      have hauxHead : ∀ p, p ≠ [] → tseitinHead h p = .aux h p := fun p hp ↦ by
        cases p with | nil => exact False.elim (hp rfl) | cons b p => rfl
      have hrm1 : ∃ r' ∈ tseitinRules h [] φ₀, r'.head = .aux h (s ++ [false]) := by
        rcases tseitinRules_root_mem h (s ++ [false]) φ₁ with ⟨r', hr', heq⟩
        exact ⟨r', hmem0 r' (by simp [tseitinRules, hr']), heq.trans (hauxHead _ hfne)⟩
      have hrm2 : ∃ r' ∈ tseitinRules h [] φ₀, r'.head = .aux h (s ++ [true]) := by
        rcases tseitinRules_root_mem h (s ++ [true]) φ₂ with ⟨r', hr', heq⟩
        exact ⟨r', hmem0 r' (by simp [tseitinRules, hr']), heq.trans (hauxHead _ htne)⟩
      have hv1 : V (tseitinHead h (s ++ [false])) ↔ φ₁.eval W := by
        rw [hauxHead _ hfne, hAux _ hfne hrm1, hsf]
      have hv2 : V (tseitinHead h (s ++ [true])) ↔ φ₂.eval W := by
        rw [hauxHead _ htne, hAux _ htne hrm2, hst]
      rw [hsub]
      simp [DefNFRule.eval, NNFProp.eval, hv1, hv2]
    · exact ih₁ (s ++ [false])
        (by rw [NNFProp.subAt_append s [false] φ₀ _ hsub]; rfl)
        (fun r' hr' ↦ hmem0 r' (by simp [tseitinRules, hr'])) r h1 s' hs'
    · exact ih₂ (s ++ [true])
        (by rw [NNFProp.subAt_append s [true] φ₀ _ hsub]; rfl)
        (fun r' hr' ↦ hmem0 r' (by simp [tseitinRules, hr'])) r h2 s' hs'

namespace PropFD

/-- Combined NNF rule body for local head `h` in rule list `rs`. -/
def combinedNNFBody {α : Type*} [DecidableEq α] (rs : List (PropRule α)) (h : α) : NNFProp α :=
  NNFProp.ofFormula true
    (PropFormula.bigOr ((rs.filter (fun r ↦ decide (r.head = h))).map PropRule.body))

theorem combinedNNFBody_eval {α : Type*} [DecidableEq α] (rs : List (PropRule α)) (h : α)
    (I : α → Prop) :
    (combinedNNFBody rs h).eval I ↔ evalRuleList rs I h := by
  rw [combinedNNFBody, NNFProp.ofFormula_eval, evalRuleList_iff]
  simp only [↓reduceIte, PropFormula.eval_bigOr, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, heq⟩, rfl⟩, hbd⟩; exact ⟨r, hr, heq, hbd⟩
  · rintro ⟨r, hr, heq, hbd⟩; exact ⟨r.body, ⟨r, ⟨hr, heq⟩, rfl⟩, hbd⟩

theorem combinedNNFBody_occursWithPol {α : Type*} [DecidableEq α] (rs : List (PropRule α)) (h : α)
    (pol : Bool) (a : α) :
    NNFProp.OccursWithPol (combinedNNFBody rs h) pol a ↔
      ∃ r ∈ rs, r.head = h ∧ PropFormula.OccursWithPol r.body pol a := by
  rw [combinedNNFBody, NNFProp.ofFormula_occursWithPol]
  simp only [↓reduceIte, PropFormula.occursWithPol_bigOr, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, heq⟩, rfl⟩, hocc⟩; exact ⟨r, hr, heq, hocc⟩
  · rintro ⟨r, hr, heq, hocc⟩; exact ⟨r.body, ⟨r, ⟨hr, heq⟩, rfl⟩, hocc⟩

/-- Tseitin transformation (`main.tex:239`): converts any propositional fixpoint definition `D`
into a Definitional Normal Form fixpoint definition `D.toDefNF` over `TseitinAtom α`, preserving
fixpoint kinds, nesting depth, well-formedness, and model semantics on all original atoms. -/
def toDefNF {α : Type*} [DecidableEq α] : PropFD α → DefNFFD (TseitinAtom α)
  | .mk k rs ds =>
    let heads := (rs.map PropRule.head).dedup
    .mk k ((heads.map fun h ↦ tseitinRules h [] (combinedNNFBody rs h)).flatten)
      (ds.map toDefNF)

private def atomOwner {α : Type*} : TseitinAtom α → α
  | .orig a => a
  | .aux h _ => h

private theorem toDefNF_localAtoms_owner {α : Type*} [DecidableEq α] (D : PropFD α)
    (t : TseitinAtom α) (ht : t ∈ D.toDefNF.toPropFD.localAtoms) :
    atomOwner t ∈ D.localAtoms := by
  cases D with
  | mk k rs ds =>
    rw [toDefNF, DefNFFD.toPropFD, mem_localAtoms_mk] at ht
    simp only [List.mem_map, List.mem_flatten] at ht
    rcases ht with ⟨_, ⟨r, ⟨_, ⟨h, hh, rfl⟩, hr⟩, rfl⟩, hhead⟩
    rw [DefNFRule.toPropRule_head] at hhead
    rcases tseitinRules_head_prefix h [] (combinedNNFBody rs h) r hr with ⟨s', hs', _⟩
    rw [← hhead, hs']
    have hown : atomOwner (tseitinHead h s') = h := by cases s' <;> rfl
    rw [hown]
    rw [List.mem_dedup, List.mem_map] at hh
    rcases hh with ⟨r₀, hr₀, rfl⟩
    exact (mem_localAtoms_mk ..).mpr ⟨r₀, hr₀, rfl⟩

theorem toDefNF_orig_mem_localAtoms {α : Type*} [DecidableEq α] (D : PropFD α) (a : α) :
    .orig a ∈ D.toDefNF.toPropFD.localAtoms ↔ a ∈ D.localAtoms := by
  constructor
  · intro h; exact toDefNF_localAtoms_owner D (.orig a) h
  · intro ha
    cases D with
    | mk k rs ds =>
      rw [mem_localAtoms_mk] at ha
      rcases ha with ⟨r₀, hr₀, rfl⟩
      have hmem : r₀.head ∈ (rs.map PropRule.head).dedup :=
        List.mem_dedup.mpr (List.mem_map.mpr ⟨r₀, hr₀, rfl⟩)
      rcases tseitinRules_root_mem r₀.head [] (combinedNNFBody rs r₀.head) with ⟨r, hr, hhead⟩
      rw [toDefNF, DefNFFD.toPropFD, mem_localAtoms_mk]
      refine ⟨r.toPropRule, List.mem_map.mpr ⟨r, List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨r₀.head, hmem, rfl⟩, hr⟩, rfl⟩, ?_⟩
      rw [DefNFRule.toPropRule_head, hhead]; rfl

private theorem toDefNF_definedAtoms_owner {α : Type*} [DecidableEq α] (D : PropFD α)
    (t : TseitinAtom α) (ht : t ∈ D.toDefNF.toPropFD.definedAtoms) :
    atomOwner t ∈ D.definedAtoms := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    rw [toDefNF, DefNFFD.toPropFD, mem_definedAtoms_mk] at ht
    rw [mem_definedAtoms_mk]
    rcases ht with hloc | ⟨d', hd', htd⟩
    · left
      have h1 : t ∈ (PropFD.mk k rs ds).toDefNF.toPropFD.localAtoms := by
        rw [toDefNF, DefNFFD.toPropFD]
        exact (mem_localAtoms_mk ..).mpr hloc
      exact (mem_localAtoms_mk ..).mp (toDefNF_localAtoms_owner _ t h1)
    · simp only [List.mem_map] at hd'
      rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact Or.inr ⟨d, hd, ih d hd htd⟩

theorem toDefNF_orig_mem_definedAtoms {α : Type*} [DecidableEq α] (D : PropFD α) (a : α) :
    .orig a ∈ D.toDefNF.toPropFD.definedAtoms ↔ a ∈ D.definedAtoms := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    constructor
    · intro h; exact toDefNF_definedAtoms_owner _ (.orig a) h
    · intro h
      rw [mem_definedAtoms_mk] at h
      rw [toDefNF, DefNFFD.toPropFD, mem_definedAtoms_mk]
      rcases h with h1 | ⟨d, hd, h2⟩
      · left
        have hloc := (toDefNF_orig_mem_localAtoms (.mk k rs ds) a).mpr
          ((mem_localAtoms_mk ..).mpr h1)
        rw [toDefNF, DefNFFD.toPropFD] at hloc
        exact (mem_localAtoms_mk ..).mp hloc
      · right
        exact ⟨d.toDefNF.toPropFD,
          List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩,
          (ih d hd).mpr h2⟩

private theorem toDefNF_occursWithPol_spec {α : Type*} [DecidableEq α] (D : PropFD α)
    (pol : Bool) (t : TseitinAtom α) (hocc : OccursWithPol D.toDefNF.toPropFD pol t) :
    (∃ a, t = .orig a ∧ OccursWithPol D pol a) ∨
    (pol = true ∧ t ∈ D.toDefNF.toPropFD.definedAtoms) := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    rw [toDefNF, DefNFFD.toPropFD, occursWithPol_mk] at hocc
    rcases hocc with ⟨pr, hpr, hp⟩ | ⟨d', hd', hocc'⟩
    · simp only [List.mem_map, List.mem_flatten] at hpr
      rcases hpr with ⟨r, ⟨_, ⟨h, hh, rfl⟩, hr⟩, rfl⟩
      rw [DefNFRule.toPropRule_occursWithPol] at hp
      rcases hp with ⟨l, hl, rfl, rfl⟩
      rcases tseitinRules_lit_spec h [] (combinedNNFBody rs h) r hr l hl with
        ⟨a, ha, hnnf⟩ | ⟨hpos, r', hr', hhead⟩
      · left
        refine ⟨a, ha, (occursWithPol_mk ..).mpr (Or.inl ?_)⟩
        rcases (combinedNNFBody_occursWithPol rs h l.isPos a).mp hnnf with ⟨r₀, hr₀, _, hbd⟩
        exact ⟨r₀, hr₀, hbd⟩
      · right
        refine ⟨hpos, ?_⟩
        rw [toDefNF, DefNFFD.toPropFD, mem_definedAtoms_mk]
        refine Or.inl ⟨r'.toPropRule, List.mem_map.mpr ⟨r', List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨h, hh, rfl⟩, hr'⟩, rfl⟩, ?_⟩
        rw [DefNFRule.toPropRule_head, hhead]
    · simp only [List.mem_map] at hd'
      rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      rcases ih d hd hocc' with ⟨a, rfl, h1⟩ | ⟨hpos, hdef⟩
      · exact Or.inl ⟨a, rfl, (occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, h1⟩)⟩
      · right
        refine ⟨hpos, ?_⟩
        rw [toDefNF, DefNFFD.toPropFD]
        exact subdef_definedAtoms_subset
          (List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩) hdef

private theorem toDefNF_openAtoms_orig {α : Type*} [DecidableEq α] (D : PropFD α)
    (t : TseitinAtom α) (ht : t ∈ D.toDefNF.toPropFD.openAtoms) :
    ∃ a, t = .orig a ∧ a ∈ D.openAtoms := by
  rw [mem_openAtoms_iff] at ht
  rcases ht with ⟨hocc, hnotdef⟩
  have haux : ∀ (D' : PropFD α), OccursAtom D'.toDefNF.toPropFD t →
      t ∉ D'.toDefNF.toPropFD.definedAtoms → ∃ a, t = .orig a ∧ OccursAtom D' a := by
    intro D'
    induction D' using PropFD.ind with
    | hmk k rs ds ih =>
      intro ho hnd
      rw [toDefNF, DefNFFD.toPropFD, occursAtom_mk] at ho
      rcases ho with ⟨pr, hpr, rfl | hbody⟩ | ⟨d', hd', ho'⟩
      · exact False.elim (hnd (by
          rw [toDefNF, DefNFFD.toPropFD, mem_definedAtoms_mk]
          exact Or.inl ⟨pr, hpr, rfl⟩))
      · rw [PropFormula.occurs_iff] at hbody
        rcases hbody with hpos | hneg
        · rcases toDefNF_occursWithPol_spec (.mk k rs ds) true t (by
              rw [toDefNF, DefNFFD.toPropFD, occursWithPol_mk]; exact Or.inl ⟨pr, hpr, hpos⟩) with
            ⟨a, rfl, ha⟩ | ⟨_, hdef⟩
          · exact ⟨a, rfl, occursAtom_of_occursWithPol _ true a ha⟩
          · exact False.elim (hnd hdef)
        · rcases toDefNF_occursWithPol_spec (.mk k rs ds) false t (by
              rw [toDefNF, DefNFFD.toPropFD, occursWithPol_mk]; exact Or.inl ⟨pr, hpr, hneg⟩) with
            ⟨a, rfl, ha⟩ | ⟨hff, _⟩
          · exact ⟨a, rfl, occursAtom_of_occursWithPol _ false a ha⟩
          · cases hff
      · simp only [List.mem_map] at hd'
        rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        have hnd' : t ∉ d.toDefNF.toPropFD.definedAtoms := fun hdef ↦
          hnd (by
            rw [toDefNF, DefNFFD.toPropFD]
            exact subdef_definedAtoms_subset
              (List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩) hdef)
        rcases ih d hd ho' hnd' with ⟨a, rfl, ha⟩
        exact ⟨a, rfl, (occursAtom_mk ..).mpr (Or.inr ⟨d, hd, ha⟩)⟩
  rcases haux D hocc hnotdef with ⟨a, rfl, ha⟩
  exact ⟨a, rfl, (mem_openAtoms_iff ..).mpr
    ⟨ha, fun hdef ↦ hnotdef ((toDefNF_orig_mem_definedAtoms D a).mpr hdef)⟩⟩

/-- `PropFD.toDefNF` preserves well-formedness and guarantees unique heads
(`DefNFFD.WellFormed`). -/
theorem toDefNF_wellFormed {α : Type*} [DecidableEq α] (D : PropFD α) (hWF : D.WellFormed) :
    D.toDefNF.WellFormed := by
  induction D using PropFD.ind with
  | hmk k rs ds ih =>
    rcases (wellFormed_mk k rs ds).mp hWF with ⟨hdsWF, hPos, hLocDisj, hPw, hOpenSub⟩
    have hWFsub : ∀ d ∈ ds, d.toDefNF.WellFormed := fun d hd ↦ ih d hd (hdsWF d hd)
    refine ⟨?_, ?_⟩
    · rw [toDefNF, DefNFFD.toPropFD, wellFormed_mk]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro d' hd'
        simp only [List.mem_map] at hd'
        rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact (hWFsub d hd).1
      · intro t ht hocc
        rw [← DefNFFD.toPropFD, ← toDefNF] at ht hocc
        rcases toDefNF_occursWithPol_spec (.mk k rs ds) false t hocc with ⟨a, rfl, ha⟩ | ⟨hff, _⟩
        · exact hPos a ((toDefNF_orig_mem_definedAtoms _ a).mp ht) ha
        · cases hff
      · intro d' hd'
        simp only [List.mem_map] at hd'
        rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        rw [Set.disjoint_left]
        intro t htl htd
        rw [← DefNFFD.toPropFD, ← toDefNF] at htl
        exact Set.disjoint_left.mp (hLocDisj d hd)
          (toDefNF_localAtoms_owner (.mk k rs ds) t htl)
          (toDefNF_definedAtoms_owner d t htd)
      · rw [List.pairwise_map, List.pairwise_map]
        refine hPw.imp (fun {d₁ d₂} hdisj ↦ ?_)
        rw [Set.disjoint_left]
        intro t h1 h2
        exact Set.disjoint_left.mp hdisj
          (toDefNF_definedAtoms_owner d₁ t h1)
          (toDefNF_definedAtoms_owner d₂ t h2)
      · intro d' hd' t ht
        simp only [List.mem_map] at hd'
        rcases hd' with ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        rcases toDefNF_openAtoms_orig d t ht with ⟨a, rfl, ha⟩
        rcases hOpenSub d hd ha with hop | hloc
        · left
          rw [mem_openAtoms_iff] at ht hop ⊢
          refine ⟨(occursAtom_mk ..).mpr (Or.inr
              ⟨d.toDefNF.toPropFD,
               List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩, ht.1⟩), ?_⟩
          intro hdef
          rw [← DefNFFD.toPropFD, ← toDefNF] at hdef
          exact hop.2 ((toDefNF_orig_mem_definedAtoms _ a).mp hdef)
        · right
          rw [← DefNFFD.toPropFD, ← toDefNF]
          exact (toDefNF_orig_mem_localAtoms (.mk k rs ds) a).mpr hloc
    · rw [hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, List.map_map]
      have hfun : (PropRule.head ∘ DefNFRule.toPropRule :
          DefNFRule (TseitinAtom α) → TseitinAtom α) = DefNFRule.head := by
        funext r; exact DefNFRule.toPropRule_head r
      rw [hfun, toDefNF, DefNFFD.allRules, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_flatten, List.map_map, List.nodup_flatten]
        refine ⟨?_, ?_⟩
        · intro l hl
          rcases List.mem_map.mp hl with ⟨h, _, rfl⟩
          exact tseitinRules_nodup h [] (combinedNNFBody rs h)
        · rw [List.pairwise_map]
          refine (List.nodup_dedup (rs.map PropRule.head)).imp (fun {h₁ h₂} hne ↦ ?_)
          intro t ht₁ ht₂
          rcases List.mem_map.mp ht₁ with ⟨r₁, hr₁, rfl⟩
          rcases List.mem_map.mp ht₂ with ⟨r₂, hr₂, hEq⟩
          rcases tseitinRules_head_prefix h₁ [] _ r₁ hr₁ with ⟨s₁, hs₁, _⟩
          rcases tseitinRules_head_prefix h₂ [] _ r₂ hr₂ with ⟨s₂, hs₂, _⟩
          have h1 : atomOwner r₁.head = h₁ := by rw [hs₁]; cases s₁ <;> rfl
          have h2 : atomOwner r₂.head = h₂ := by rw [hs₂]; cases s₂ <;> rfl
          exact hne (h1.symm.trans ((congrArg atomOwner hEq).symm.trans h2))
      · rw [List.map_flatten, List.map_map, List.map_map, List.nodup_flatten]
        refine ⟨?_, ?_⟩
        · intro l hl
          rcases List.mem_map.mp hl with ⟨d, hd, rfl⟩
          have hUd := (hasUniqueHeads_iff _).mp (hWFsub d hd).2
          rwa [DefNFFD.toPropFD_allRules, List.map_map, hfun] at hUd
        · rw [List.pairwise_map]
          refine hPw.imp (fun {d₁ d₂} hdisj ↦ ?_)
          intro t ht₁ ht₂
          rcases List.mem_map.mp ht₁ with ⟨r₁, hr₁, rfl⟩
          rcases List.mem_map.mp ht₂ with ⟨r₂, hr₂, hEq⟩
          have hm₁ : r₁.head ∈ d₁.toDefNF.toPropFD.definedAtoms := by
            rw [definedAtoms_eq_allRules, DefNFFD.toPropFD_allRules]
            exact ⟨r₁.toPropRule, List.mem_map.mpr ⟨r₁, hr₁, rfl⟩, DefNFRule.toPropRule_head r₁⟩
          have hm₂ : r₁.head ∈ d₂.toDefNF.toPropFD.definedAtoms := by
            rw [definedAtoms_eq_allRules, DefNFFD.toPropFD_allRules]
            exact ⟨r₂.toPropRule, List.mem_map.mpr ⟨r₂, hr₂, rfl⟩,
              (DefNFRule.toPropRule_head r₂).trans hEq⟩
          exact Set.disjoint_left.mp hdisj
            (toDefNF_definedAtoms_owner d₁ _ hm₁) (toDefNF_definedAtoms_owner d₂ _ hm₂)
      · rintro t₁ ht₁ t₂ ht₂ hEq
        rcases List.mem_map.mp ht₁ with ⟨r₁, hr₁, rfl⟩
        rcases List.mem_map.mp ht₂ with ⟨r₂, hr₂, rfl⟩
        rcases List.mem_flatten.mp hr₂ with ⟨_, hmem, hr₂'⟩
        rcases List.mem_map.mp hmem with ⟨_, hmem', rfl⟩
        rcases List.mem_map.mp hmem' with ⟨d, hd, rfl⟩
        have hloc : r₁.head ∈ (PropFD.mk k rs ds).toDefNF.toPropFD.localAtoms := by
          rw [toDefNF, DefNFFD.toPropFD, mem_localAtoms_mk]
          exact ⟨r₁.toPropRule, List.mem_map.mpr ⟨r₁, hr₁, rfl⟩, DefNFRule.toPropRule_head r₁⟩
        have hdef : r₁.head ∈ d.toDefNF.toPropFD.definedAtoms := by
          rw [definedAtoms_eq_allRules, DefNFFD.toPropFD_allRules]
          exact ⟨r₂.toPropRule, List.mem_map.mpr ⟨r₂, hr₂', rfl⟩,
            (DefNFRule.toPropRule_head r₂).trans hEq.symm⟩
        exact Set.disjoint_left.mp (hLocDisj d hd)
          (toDefNF_localAtoms_owner _ _ hloc) (toDefNF_definedAtoms_owner d _ hdef)

/-- Exact semantic agreement of `PropFD.toDefNF` on all original defined atoms. -/
theorem toDefNF_val_orig {α : Type*} [DecidableEq α] (D : PropFD α) (hWF : D.WellFormed)
    (I' : TseitinAtom α → Prop) (a : D.definedAtoms) :
    (⟨.orig a.1, (toDefNF_orig_mem_definedAtoms D a.1).mpr a.2⟩ :
        D.toDefNF.toPropFD.definedAtoms) ∈ val D.toDefNF.toPropFD I' ↔
      a ∈ val D (I' ∘ .orig) := by
  induction D using PropFD.ind generalizing I' with
  | hmk k rs ds ih =>
    have hWF' := (wellFormed_mk k rs ds).mp hWF
    let rs_t : List (PropRule (TseitinAtom α)) :=
      (((rs.map PropRule.head).dedup.map
        fun h ↦ tseitinRules h [] (combinedNNFBody rs h)).flatten).map DefNFRule.toPropRule
    let ds_t : List (PropFD (TseitinAtom α)) := (ds.map toDefNF).map DefNFFD.toPropFD
    have hDtEq : (PropFD.mk k rs ds).toDefNF.toPropFD = PropFD.mk k rs_t ds_t := by
      rw [toDefNF, DefNFFD.toPropFD]
    have hWFt : (PropFD.mk k rs_t ds_t).WellFormed :=
      hDtEq ▸ (toDefNF_wellFormed (.mk k rs ds) hWF).1
    have hWFt' := (wellFormed_mk k rs_t ds_t).mp hWFt
    have hLocOrig : ∀ x : α, .orig x ∈ (PropFD.mk k rs_t ds_t).localAtoms ↔
        x ∈ (PropFD.mk k rs ds).localAtoms := fun x ↦ by
      rw [← hDtEq]; exact toDefNF_orig_mem_localAtoms (.mk k rs ds) x
    have hDefOrig : ∀ x : α, .orig x ∈ (PropFD.mk k rs_t ds_t).definedAtoms ↔
        x ∈ (PropFD.mk k rs ds).definedAtoms := fun x ↦ by
      rw [← hDtEq]; exact toDefNF_orig_mem_definedAtoms (.mk k rs ds) x
    let I := I' ∘ .orig
    let L' : Set (PropFD.mk k rs_t ds_t).definedAtoms := val (.mk k rs_t ds_t) I'
    let L : Set (PropFD.mk k rs ds).definedAtoms := val (.mk k rs ds) I
    let L'_orig : Set (PropFD.mk k rs ds).definedAtoms :=
      { b | (⟨.orig b.1, (hDefOrig b.1).mpr b.2⟩ : (PropFD.mk k rs_t ds_t).definedAtoms) ∈ L' }
    have hStepL' : op (.mk k rs ds) hWF I L'_orig = L'_orig := by
      have hfix' : op (.mk k rs_t ds_t) hWFt I' L' = L' := op_val (.mk k rs_t ds_t) hWFt I'
      let Xloc' := restrictSet (localAtoms_subset_definedAtoms (.mk k rs_t ds_t)) L'
      let Xloc := restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) L'_orig
      have hIlocOrig : overrideVal I' Xloc' ∘ .orig = overrideVal I Xloc := by
        funext x; apply propext
        change overrideVal I' Xloc' (.orig x) ↔ overrideVal I Xloc x
        by_cases hx : x ∈ (PropFD.mk k rs ds).localAtoms
        · rw [overrideVal_of_mem I' Xloc' ((hLocOrig x).mpr hx), overrideVal_of_mem I Xloc hx]
          dsimp only [Xloc', Xloc]; rw [mem_restrictSet, mem_restrictSet]; rfl
        · rw [overrideVal_of_not_mem I' Xloc' (fun h ↦ hx ((hLocOrig x).mp h)),
            overrideVal_of_not_mem I Xloc hx]; rfl
      apply Set.ext
      intro b
      rw [op_apply]
      by_cases hbL : b.1 ∈ (PropFD.mk k rs ds).localAtoms
      · have hbLt : .orig b.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms := (hLocOrig b.1).mpr hbL
        rw [opFun_local I L'_orig b hbL]
        let Istep' := overrideVal (applySubdefsVal ds_t I' (overrideVal I' Xloc')) Xloc'
        let Istep := overrideVal (applySubdefsVal ds I (overrideVal I Xloc)) Xloc
        have hIstepOrig : Istep' ∘ .orig = Istep := by
          funext x; apply propext
          change Istep' (.orig x) ↔ Istep x
          dsimp only [Istep', Istep]
          by_cases hxL : x ∈ (PropFD.mk k rs ds).localAtoms
          · rw [overrideVal_of_mem _ Xloc' ((hLocOrig x).mpr hxL), overrideVal_of_mem _ Xloc hxL]
            dsimp only [Xloc', Xloc]; rw [mem_restrictSet, mem_restrictSet]; rfl
          · rw [overrideVal_of_not_mem _ Xloc' (fun h ↦ hxL ((hLocOrig x).mp h)),
              overrideVal_of_not_mem _ Xloc hxL]
            by_cases hxSub : ∃ d ∈ ds, x ∈ d.definedAtoms
            · rcases hxSub with ⟨d, hd, hxd⟩
              have hxdt : .orig x ∈ d.toDefNF.toPropFD.definedAtoms :=
                (toDefNF_orig_mem_definedAtoms d x).mpr hxd
              have hd_mem : d.toDefNF.toPropFD ∈ ds_t :=
                List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
              rw [applySubdefsVal_of_mem hWFt'.2.2.2.1 _ _ hd_mem hxdt,
                applySubdefsVal_of_mem hWF'.2.2.2.1 _ _ hd hxd,
                ih d hd (hWF'.1 d hd) (overrideVal I' Xloc') ⟨x, hxd⟩, hIlocOrig]
            · push Not at hxSub
              have hxSubt : ∀ d' ∈ ds_t, .orig x ∉ d'.definedAtoms := by
                intro d' hd' hmem
                rcases List.mem_map.mp hd' with ⟨_, hmem', rfl⟩
                rcases List.mem_map.mp hmem' with ⟨d, hd, rfl⟩
                exact hxSub d hd ((toDefNF_orig_mem_definedAtoms d x).mp hmem)
              rw [applySubdefsVal_of_not_mem _ _ _ hxSubt, applySubdefsVal_of_not_mem ds _ _ hxSub]
              rfl
        have hLocalRuleEq : ∀ r ∈ tseitinRules b.1 [] (combinedNNFBody rs b.1),
            Istep' r.head ↔ r.eval Istep' := by
          intro r hr
          have hmemB : b.1 ∈ (rs.map PropRule.head).dedup := by
            rcases (mem_localAtoms_mk ..).mp hbL with ⟨r₀, hr₀, hhead0⟩
            exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r₀, hr₀, hhead0⟩)
          have hrMem : r.toPropRule ∈ rs_t :=
            List.mem_map.mpr ⟨r, List.mem_flatten.mpr
              ⟨_, List.mem_map.mpr ⟨b.1, hmemB, rfl⟩, hr⟩, rfl⟩
          have hrLoc : r.head ∈ (PropFD.mk k rs_t ds_t).localAtoms :=
            (mem_localAtoms_mk ..).mpr ⟨r.toPropRule, hrMem, DefNFRule.toPropRule_head r⟩
          have hlocFix := Set.ext_iff.mp hfix'
            ⟨r.head, localAtoms_subset_definedAtoms (.mk k rs_t ds_t) hrLoc⟩
          rw [op_apply, opFun_local I' L' _ hrLoc] at hlocFix
          have hIstepHead : Istep' r.head ↔
              (⟨r.head, localAtoms_subset_definedAtoms (.mk k rs_t ds_t) hrLoc⟩ :
                (PropFD.mk k rs_t ds_t).definedAtoms) ∈ L' := by
            dsimp only [Istep']
            rw [overrideVal_of_mem _ Xloc' hrLoc]
            dsimp only [Xloc']; rw [mem_restrictSet]
          rw [hIstepHead, ← hlocFix, evalRuleList_iff]
          constructor
          · rintro ⟨pr, hpr, hhead, hbody⟩
            rcases List.mem_map.mp hpr with ⟨r', hr', rfl⟩
            rw [DefNFRule.toPropRule_head] at hhead
            have hrAll : r ∈ (PropFD.mk k rs ds).toDefNF.allRules := by
              rw [toDefNF, DefNFFD.allRules]
              exact List.mem_append_left _ (List.mem_flatten.mpr
                ⟨_, List.mem_map.mpr ⟨b.1, hmemB, rfl⟩, hr⟩)
            have hr'All : r' ∈ (PropFD.mk k rs ds).toDefNF.allRules := by
              rw [toDefNF, DefNFFD.allRules]; exact List.mem_append_left _ hr'
            have heq := DefNFFD.rule_eq_of_head_eq (toDefNF_wellFormed _ hWF) hr'All hrAll hhead
            rcases heq with rfl
            exact (DefNFRule.toPropRule_eval Istep' r').mp hbody
          · intro hev
            exact ⟨r.toPropRule, hrMem, DefNFRule.toPropRule_head r,
              (DefNFRule.toPropRule_eval Istep' r).mpr hev⟩
        have hRootEq : Istep' (.orig b.1) ↔ (combinedNNFBody rs b.1).eval (Istep' ∘ .orig) :=
          ⟨tseitinRules_imp_eval b.1 [] _ Istep' (fun r hr ↦ (hLocalRuleEq r hr).mp),
           tseitinRules_eval_imp b.1 [] _ Istep' (fun r hr ↦ (hLocalRuleEq r hr).mpr)⟩
        rw [hIstepOrig, combinedNNFBody_eval] at hRootEq
        have hIstepB : Istep' (.orig b.1) ↔ b ∈ L'_orig := by
          dsimp only [Istep']
          rw [overrideVal_of_mem _ Xloc' hbLt]
          dsimp only [Xloc']; rw [mem_restrictSet]; rfl
        exact (hIstepB.symm.trans hRootEq).symm
      · rcases (mem_definedAtoms_mk k rs ds b.1).mp b.2 with h1 | ⟨d, hd, hbd⟩
        · exact False.elim (hbL ((mem_localAtoms_mk ..).mpr h1))
        · have hsub1 := opFun_subdef hWF I L'_orig hd ⟨b.1, hbd⟩
          have hd_mem : d.toDefNF.toPropFD ∈ ds_t :=
            List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
          have hsub2 := opFun_subdef hWFt I' L' hd_mem
            ⟨.orig b.1, (toDefNF_orig_mem_definedAtoms d b.1).mpr hbd⟩
          have hfixb := Set.ext_iff.mp hfix' ⟨.orig b.1, (hDefOrig b.1).mpr b.2⟩
          rw [op_apply] at hfixb
          rw [hsub1, ← hIlocOrig, ← ih d hd (hWF'.1 d hd), ← hsub2]
          exact hfixb
    -- Construct canonical candidate `Jcand : Set (PropFD.mk k rs_t ds_t).definedAtoms` lifting `L`.
    let V : α → Prop := overrideVal I L
    let JcandLoc : Set (PropFD.mk k rs_t ds_t).localAtoms :=
      { t | match t.1 with
            | .orig x => V x
            | .aux h s => (NNFProp.subAt s (combinedNNFBody rs h)).eval V }
    let Jcand : Set (PropFD.mk k rs_t ds_t).definedAtoms :=
      { t | by
            classical
            exact if htL : t.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then
              (⟨t.1, htL⟩ : (PropFD.mk k rs_t ds_t).localAtoms) ∈ JcandLoc
            else
              applySubdefsVal ds_t I' (overrideVal I' JcandLoc) t.1 }
    have hJcand_orig : ∀ b : (PropFD.mk k rs ds).definedAtoms,
        (⟨.orig b.1, (hDefOrig b.1).mpr b.2⟩ : (PropFD.mk k rs_t ds_t).definedAtoms) ∈ Jcand ↔
          b ∈ L := by
      intro b
      classical
      have hfixL : op (.mk k rs ds) hWF I L = L := op_val (.mk k rs ds) hWF I
      by_cases hbL : b.1 ∈ (PropFD.mk k rs ds).localAtoms
      · have hbLt : .orig b.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms := (hLocOrig b.1).mpr hbL
        change (if htL : .orig b.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then _ else _) ↔ _
        simp only [hbLt, ↓reduceDIte]
        exact overrideVal_of_mem I L b.2
      · have hbLt : .orig b.1 ∉ (PropFD.mk k rs_t ds_t).localAtoms :=
          fun h ↦ hbL ((hLocOrig b.1).mp h)
        change (if htL : .orig b.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then _ else _) ↔ _
        simp only [hbLt, ↓reduceDIte]
        rcases (mem_definedAtoms_mk k rs ds b.1).mp b.2 with h1 | ⟨d, hd, hbd⟩
        · exact False.elim (hbL ((mem_localAtoms_mk ..).mpr h1))
        · have hbdt : .orig b.1 ∈ d.toDefNF.toPropFD.definedAtoms :=
            (toDefNF_orig_mem_definedAtoms d b.1).mpr hbd
          have hd_mem : d.toDefNF.toPropFD ∈ ds_t :=
            List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
          rw [applySubdefsVal_of_mem hWFt'.2.2.2.1 _ _ hd_mem hbdt,
            ih d hd (hWF'.1 d hd) (overrideVal I' JcandLoc) ⟨b.1, hbd⟩]
          have hJlocOrig : overrideVal I' JcandLoc ∘ .orig =
              overrideVal I (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) L) := by
            funext x; apply propext
            change overrideVal I' JcandLoc (.orig x) ↔ _
            by_cases hxL : x ∈ (PropFD.mk k rs ds).localAtoms
            · rw [overrideVal_of_mem _ _ ((hLocOrig x).mpr hxL), overrideVal_of_mem _ _ hxL,
                mem_restrictSet]
              exact overrideVal_of_mem I L (localAtoms_subset_definedAtoms _ hxL)
            · rw [overrideVal_of_not_mem _ _ (fun h ↦ hxL ((hLocOrig x).mp h)),
                overrideVal_of_not_mem _ _ hxL]; rfl
          rw [hJlocOrig]
          have hsub := opFun_subdef hWF I L hd ⟨b.1, hbd⟩
          have hf := Set.ext_iff.mp hfixL b
          rw [op_apply] at hf
          exact hsub.symm.trans hf
    have hStepJcand : op (.mk k rs_t ds_t) hWFt I' Jcand = Jcand := by
      have hfixL : op (.mk k rs ds) hWF I L = L := op_val (.mk k rs ds) hWF I
      have hResEq : restrictSet (localAtoms_subset_definedAtoms (.mk k rs_t ds_t)) Jcand =
          JcandLoc := by
        apply Set.ext; intro t
        classical
        rw [mem_restrictSet]
        change (if htL : t.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then _ else _) ↔ _
        simp only [t.2, ↓reduceDIte]
      have hJlocOrig : overrideVal I' JcandLoc ∘ .orig =
          overrideVal I (restrictSet (localAtoms_subset_definedAtoms (.mk k rs ds)) L) := by
        funext x; apply propext
        change overrideVal I' JcandLoc (.orig x) ↔ _
        by_cases hxL : x ∈ (PropFD.mk k rs ds).localAtoms
        · rw [overrideVal_of_mem _ _ ((hLocOrig x).mpr hxL), overrideVal_of_mem _ _ hxL,
            mem_restrictSet]
          exact overrideVal_of_mem I L (localAtoms_subset_definedAtoms _ hxL)
        · rw [overrideVal_of_not_mem _ _ (fun h ↦ hxL ((hLocOrig x).mp h)),
            overrideVal_of_not_mem _ _ hxL]; rfl
      apply Set.ext; intro t
      rw [op_apply]
      by_cases htL : t.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms
      · rw [opFun_local I' Jcand t htL, hResEq]
        let IstepJ := overrideVal (applySubdefsVal ds_t I' (overrideVal I' JcandLoc)) JcandLoc
        have hIstepJ_orig : ∀ x, IstepJ (.orig x) ↔ V x := by
          intro x
          dsimp only [IstepJ]
          by_cases hxL : x ∈ (PropFD.mk k rs ds).localAtoms
          · rw [overrideVal_of_mem _ JcandLoc ((hLocOrig x).mpr hxL)]; rfl
          · rw [overrideVal_of_not_mem _ JcandLoc (fun h ↦ hxL ((hLocOrig x).mp h))]
            by_cases hxSub : ∃ d ∈ ds, x ∈ d.definedAtoms
            · rcases hxSub with ⟨d, hd, hxd⟩
              have hxdt : .orig x ∈ d.toDefNF.toPropFD.definedAtoms :=
                (toDefNF_orig_mem_definedAtoms d x).mpr hxd
              have hd_mem : d.toDefNF.toPropFD ∈ ds_t :=
                List.mem_map.mpr ⟨d.toDefNF, List.mem_map.mpr ⟨d, hd, rfl⟩, rfl⟩
              rw [applySubdefsVal_of_mem hWFt'.2.2.2.1 _ _ hd_mem hxdt,
                ih d hd (hWF'.1 d hd) (overrideVal I' JcandLoc) ⟨x, hxd⟩, hJlocOrig]
              have hsub := opFun_subdef hWF I L hd ⟨x, hxd⟩
              have hf := Set.ext_iff.mp hfixL ⟨x, subdef_definedAtoms_subset hd hxd⟩
              rw [op_apply] at hf
              dsimp only [V]
              rw [overrideVal_of_mem I L (subdef_definedAtoms_subset hd hxd)]
              exact hsub.symm.trans hf
            · push Not at hxSub
              have hxNotDef : x ∉ (PropFD.mk k rs ds).definedAtoms := by
                rw [mem_definedAtoms_mk]
                rintro (h1 | ⟨d, hd, h2⟩)
                · exact hxL ((mem_localAtoms_mk ..).mpr h1)
                · exact hxSub d hd h2
              have hxSubt : ∀ d' ∈ ds_t, .orig x ∉ d'.definedAtoms := by
                intro d' hd' hmem
                rcases List.mem_map.mp hd' with ⟨_, hmem', rfl⟩
                rcases List.mem_map.mp hmem' with ⟨d, hd, rfl⟩
                exact hxSub d hd ((toDefNF_orig_mem_definedAtoms d x).mp hmem)
              dsimp only [V]
              rw [applySubdefsVal_of_not_mem _ _ _ hxSubt, overrideVal_of_not_mem I L hxNotDef]
              rfl
        have hJstepT :
            t ∈ Jcand ↔ (⟨t.1, htL⟩ : (PropFD.mk k rs_t ds_t).localAtoms) ∈ JcandLoc := by
          classical
          change (if h : t.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then _ else _) ↔ _
          simp only [htL, ↓reduceDIte]
        rw [hJstepT]
        rcases (mem_localAtoms_mk ..).mp htL with ⟨pr₀, hpr₀, hhead₀⟩
        rcases List.mem_map.mp hpr₀ with ⟨r₀, hr₀, rfl⟩
        rw [DefNFRule.toPropRule_head] at hhead₀
        rcases List.mem_flatten.mp hr₀ with ⟨_, hmemH, hr₀'⟩
        rcases List.mem_map.mp hmemH with ⟨h, hh, rfl⟩
        rcases tseitinRules_head_prefix h [] (combinedNNFBody rs h) r₀ hr₀' with ⟨s', hs', _⟩
        have hEqEval : evalRuleList rs_t IstepJ t.1 ↔ r₀.eval IstepJ := by
          rw [evalRuleList_iff]
          constructor
          · rintro ⟨pr, hpr, hhead, hbody⟩
            rcases List.mem_map.mp hpr with ⟨r', hr', rfl⟩
            rw [DefNFRule.toPropRule_head] at hhead
            have hr₀All : r₀ ∈ (PropFD.mk k rs ds).toDefNF.allRules := by
              rw [toDefNF, DefNFFD.allRules]; exact List.mem_append_left _ hr₀
            have hr'All : r' ∈ (PropFD.mk k rs ds).toDefNF.allRules := by
              rw [toDefNF, DefNFFD.allRules]; exact List.mem_append_left _ hr'
            have heq := DefNFFD.rule_eq_of_head_eq (toDefNF_wellFormed _ hWF) hr'All hr₀All
              (hhead.trans hhead₀.symm)
            rcases heq with rfl
            exact (DefNFRule.toPropRule_eval IstepJ r').mp hbody
          · intro hev
            exact ⟨r₀.toPropRule, hpr₀, (DefNFRule.toPropRule_head r₀).trans hhead₀,
              (DefNFRule.toPropRule_eval IstepJ r₀).mpr hev⟩
        rw [hEqEval]
        have hAuxIstep : ∀ s'', s'' ≠ [] →
            (∃ r' ∈ tseitinRules h [] (combinedNNFBody rs h), r'.head = .aux h s'') →
            (IstepJ (.aux h s'') ↔ (NNFProp.subAt s'' (combinedNNFBody rs h)).eval V) := by
          intro s'' _ ⟨r', hr', heq⟩
          have hmemL : TseitinAtom.aux h s'' ∈ (PropFD.mk k rs_t ds_t).localAtoms :=
            (mem_localAtoms_mk ..).mpr ⟨r'.toPropRule, List.mem_map.mpr ⟨r', List.mem_flatten.mpr
              ⟨_, List.mem_map.mpr ⟨h, hh, rfl⟩, hr'⟩, rfl⟩,
              (DefNFRule.toPropRule_head r').trans heq⟩
          dsimp only [IstepJ]
          rw [overrideVal_of_mem _ JcandLoc hmemL]; rfl
        have hev := tseitinRules_eval_subAt h (combinedNNFBody rs h) V IstepJ hIstepJ_orig
          hAuxIstep [] (combinedNNFBody rs h) rfl (fun _ h ↦ h) r₀ hr₀' s' hs'
        rw [hev]
        cases s' with
        | nil =>
          have htEq : t.1 = .orig h := hhead₀.symm.trans hs'
          have hJorig : (⟨t.1, htL⟩ : (PropFD.mk k rs_t ds_t).localAtoms) ∈ JcandLoc ↔ V h := by
            change (match t.1 with | .orig x => V x | .aux _ _ => _) ↔ V h
            rw [htEq]
          rw [hJorig, NNFProp.subAt, combinedNNFBody_eval]
          have hhL : h ∈ (PropFD.mk k rs ds).localAtoms := by
            rw [List.mem_dedup, List.mem_map] at hh
            rcases hh with ⟨r', hr', rfl⟩
            exact (mem_localAtoms_mk ..).mpr ⟨r', hr', rfl⟩
          have hVf : V h ↔ evalRuleList rs V h := by
            dsimp only [V]
            rw [overrideVal_of_mem I L (localAtoms_subset_definedAtoms _ hhL)]
            have hModV : (PropFD.mk k rs ds).Models V := models_override_val (.mk k rs ds) hWF I
            have h1 := models_imp_local_completion hWF hModV hhL
            dsimp only [V] at h1
            rw [overrideVal_of_mem I L (localAtoms_subset_definedAtoms _ hhL)] at h1
            exact h1
          exact hVf.symm
        | cons b s' =>
          have htEq : t.1 = .aux h (b :: s') := hhead₀.symm.trans hs'
          change _ ↔
            (match t.1 with
             | .orig x => V x
             | .aux h₀ s₀ => (NNFProp.subAt s₀ (combinedNNFBody rs h₀)).eval V)
          rw [htEq]
      · classical
        have hJnotL : t ∈ Jcand ↔ applySubdefsVal ds_t I' (overrideVal I' JcandLoc) t.1 := by
          change (if h : t.1 ∈ (PropFD.mk k rs_t ds_t).localAtoms then _ else _) ↔ _
          simp only [htL, ↓reduceDIte]
        rw [hJnotL]
        rcases (mem_definedAtoms_mk k rs_t ds_t t.1).mp t.2 with h1 | ⟨d', hd', htd⟩
        · exact False.elim (htL ((mem_localAtoms_mk ..).mpr h1))
        · have hsub := opFun_subdef hWFt I' Jcand hd' ⟨t.1, htd⟩
          rw [hsub, hResEq, applySubdefsVal_of_mem hWFt'.2.2.2.1 _ _ hd' htd]
    have hValCast :
        (⟨.orig a.1, (toDefNF_orig_mem_definedAtoms (.mk k rs ds) a.1).mpr a.2⟩ :
            (PropFD.mk k rs ds).toDefNF.toPropFD.definedAtoms) ∈
          val (PropFD.mk k rs ds).toDefNF.toPropFD I' ↔
        (⟨.orig a.1, (hDefOrig a.1).mpr a.2⟩ : (PropFD.mk k rs_t ds_t).definedAtoms) ∈ L' := by
      have hgen : ∀ (D' : PropFD (TseitinAtom α)) (heq : D' = .mk k rs_t ds_t)
          (h1 : .orig a.1 ∈ D'.definedAtoms)
          (h2 : .orig a.1 ∈ (PropFD.mk k rs_t ds_t).definedAtoms),
          (⟨.orig a.1, h1⟩ : D'.definedAtoms) ∈ val D' I' ↔
            (⟨.orig a.1, h2⟩ : (PropFD.mk k rs_t ds_t).definedAtoms) ∈ L' := by
        rintro _ rfl h1 h2; rfl
      exact hgen _ hDtEq _ _
    rw [hValCast]
    cases k with
    | lfp =>
      constructor
      · intro h1
        have hle : L' ≤ Jcand := by
          change val (.mk .lfp rs_t ds_t) I' ≤ Jcand
          rw [val_eq_lfp (.mk .lfp rs_t ds_t) hWFt I' (kind_mk ..)]
          exact OrderHom.lfp_le _ (le_of_eq hStepJcand)
        exact (hJcand_orig a).mp (hle h1)
      · intro h1
        have hle : L ≤ L'_orig := by
          change val (.mk .lfp rs ds) I ≤ L'_orig
          rw [val_eq_lfp (.mk .lfp rs ds) hWF I (kind_mk ..)]
          exact OrderHom.lfp_le _ (le_of_eq hStepL')
        exact hle h1
    | gfp =>
      constructor
      · intro h1
        have hle : L'_orig ≤ L := by
          change L'_orig ≤ val (.mk .gfp rs ds) I
          rw [val_eq_gfp (.mk .gfp rs ds) hWF I (kind_mk ..)]
          exact OrderHom.le_gfp _ (le_of_eq hStepL'.symm)
        exact hle h1
      · intro h1
        have hle : Jcand ≤ L' := by
          change Jcand ≤ val (.mk .gfp rs_t ds_t) I'
          rw [val_eq_gfp (.mk .gfp rs_t ds_t) hWFt I' (kind_mk ..)]
          exact OrderHom.le_gfp _ (le_of_eq hStepJcand.symm)
        exact hle ((hJcand_orig a).mpr h1)

/-- Soundness and completeness of Tseitin DefNF transformation (`main.tex:239`):
`I` models `D` iff `I` extends to a model `I'` of `D.toDefNF` agreeing with `I` on original
atoms. -/
theorem toDefNF_models_iff {α : Type*} [DecidableEq α] (D : PropFD α) (hWF : D.WellFormed)
    (I : α → Prop) :
    D.Models I ↔
      ∃ I' : TseitinAtom α → Prop, (∀ a, I' (.orig a) ↔ I a) ∧ D.toDefNF.Models I' := by
  constructor
  · intro hM
    let I₀ : TseitinAtom α → Prop := fun t ↦ match t with | .orig a => I a | .aux _ _ => False
    let I' := overrideVal I₀ (val D.toDefNF.toPropFD I₀)
    refine ⟨I', ?_, models_override_val D.toDefNF.toPropFD (toDefNF_wellFormed D hWF).1 I₀⟩
    intro a
    dsimp only [I']
    by_cases ha : a ∈ D.definedAtoms
    · rw [overrideVal_of_mem I₀ _ ((toDefNF_orig_mem_definedAtoms D a).mpr ha),
        toDefNF_val_orig D hWF I₀ ⟨a, ha⟩]
      exact ((models_iff I D).mp hM ⟨a, ha⟩).symm
    · exact overrideVal_of_not_mem I₀ _
        (fun h ↦ ha ((toDefNF_orig_mem_definedAtoms D a).mp h))
  · rintro ⟨I', hEq, hM'⟩
    rw [models_iff]
    intro a
    have h1 := (models_iff I' D.toDefNF.toPropFD).mp hM'
      ⟨.orig a.1, (toDefNF_orig_mem_definedAtoms D a.1).mpr a.2⟩
    rw [toDefNF_val_orig D hWF I' a] at h1
    have hEq' : I' ∘ .orig = I := funext fun x ↦ propext (hEq x)
    rw [hEq'] at h1
    exact (hEq a.1).symm.trans h1

/-- Any model of `D.toDefNF` projects directly to a model of `D` on original atoms. -/
theorem models_of_toDefNF_models {α : Type*} [DecidableEq α] (D : PropFD α) (hWF : D.WellFormed)
    {I' : TseitinAtom α → Prop} (hM' : D.toDefNF.Models I') :
    D.Models (I' ∘ .orig) :=
  (toDefNF_models_iff D hWF (I' ∘ .orig)).mpr ⟨I', fun _ ↦ Iff.rfl, hM'⟩

end PropFD

end Papers.arxiv_1007_3819
