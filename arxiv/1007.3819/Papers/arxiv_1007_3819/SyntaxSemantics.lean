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

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.FixedPoints
import Mathlib.Data.List.Pairwise
import Mathlib.Order.CompleteLattice.Basic

/-!
# FO(FD): Syntax and Semantics of First-Order Logic with Fixpoint Definitions

This module formalizes Section 2 of Hou, De Cat, and Denecker, *"FO(FD): Extending Classical
Logic with Rule-Based Fixpoint Definitions"* (`arXiv:1007.3819`, Section 2, `main.tex:122-215`),
building directly on Mathlib's `FirstOrder.Language` and `OrderHom.lfp`/`OrderHom.gfp`.

## Main definitions

- `RelSym`, `RelValuation`, `RelAssignment`, `overrideStructure`, `restrictRel`: relation
  symbols, total and partial relation interpretations (carrying a canonical `CompleteLattice`
  order), and interpretation combination `I + J` and restriction `I|_Σ'`.
- `OccursWithPol`, `OccursRel`, `PositiveIn`: positive and negative relation occurrences in
  `FirstOrder.Language.BoundedFormula`.
- `Rule`, `FixpointKind`, `FixpointDef`, `FixpointDef.WellFormed`: rule-based least and
  greatest fixpoint definitions (Definition 2.1, `def:fixpointdefinition`).
- `fdOp`, `fdVal`, `FixpointDef.Models`: the monotone fixpoint operator `Γ_I^D` and model
  relation `I ⊨ D` (Definition 2.3).
- `FOFDTheory`, `FOFDTheory.Models`, `TheoriesEquivalent`: FO(FD) theories, their models
  (Definition 2.5, `def:modelfofdtheory`), and theory equivalence (Definition 2.6).

## Main results

- `realize_mono_of_pol`: monotonicity of first-order formula satisfaction with respect to
  positive and negative relation occurrences.
- `fdOpFun_mono`, `fdOpFun_mono_joint`: monotonicity of `Γ_I^D` and its least/greatest
  fixpoints in both defined predicates and positive open predicates.
- `models_imp_subdef_models`, `models_imp_local_completion`: any model of a fixpoint
  definition satisfies every nested subdefinition and Clark's completion of local rules.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

universe u v w u₁ v₁ u₂ v₂

/-! ### Relation Symbols and Partial Interpretations -/

/-- A predicate (relation) symbol of a first-order language `L`, paired with its arity. -/
abbrev RelSym (L : Language.{u, v}) : Type v :=
  Σ n : ℕ, L.Relations n

/-- A two-valued interpretation of all predicate symbols of `L` on domain `M`. -/
abbrev RelValuation (L : Language.{u, v}) (M : Type w) : Type (max v w) :=
  (p : RelSym L) → (Fin p.1 → M) → Prop

/-- A two-valued interpretation of a set `S` of predicate symbols on domain `M`.
Equipped with the pointwise `CompleteLattice` order on `Prop`. -/
abbrev RelAssignment (L : Language.{u, v}) (M : Type w) (S : Set (RelSym L)) :
    Type (max v w) :=
  (p : S) → (Fin p.1.1 → M) → Prop

/-- Extract the total relation valuation of an `L`-structure `I`. -/
@[expose] def toRelValuation {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) : RelValuation L M :=
  fun p xs ↦ I.RelMap p.2 xs

/-- Replace all relation interpretations of `I` by a total valuation `V`, preserving `funMap`. -/
@[instance_reducible]
def withRelValuation {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (V : RelValuation L M) : L.Structure M where
  funMap f xs := I.funMap f xs
  RelMap {n} R xs := V ⟨n, R⟩ xs

/-- Restriction of an `L`-structure's relation interpretations to a subset `S` of predicates. -/
@[expose] def restrictRel {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (S : Set (RelSym L)) : RelAssignment L M S :=
  fun p xs ↦ I.RelMap p.1.2 xs

/-- Restriction of a `RelAssignment` on `S` to a subset `T ⊆ S`. -/
@[expose] def restrictAssign {L : Language.{u, v}} {M : Type w} {S T : Set (RelSym L)}
    (hTS : T ⊆ S) (J : RelAssignment L M S) : RelAssignment L M T :=
  fun p xs ↦ J ⟨p.1, hTS p.2⟩ xs

/-- Override a total relation valuation `V` on predicates in `S` with `J`. -/
noncomputable def overrideRelValuation {L : Language.{u, v}} {M : Type w}
    (V : RelValuation L M) {S : Set (RelSym L)} (J : RelAssignment L M S) :
    RelValuation L M :=
  fun p xs ↦
    @dite _ (p ∈ S) (Classical.propDecidable _)
      (fun h ↦ J ⟨p, h⟩ xs)
      (fun _ ↦ V p xs)

/-- Combination `I + J` of an `L`-structure `I` with a partial interpretation `J` on `S`:
predicates in `S` are interpreted by `J`, while all function symbols and remaining predicates
are inherited from `I`. -/
@[instance_reducible]
noncomputable def overrideStructure {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) {S : Set (RelSym L)} (J : RelAssignment L M S) : L.Structure M :=
  withRelValuation I (overrideRelValuation (toRelValuation I) J)

/-- Two `L`-structures on `M` are equal iff their function and relation interpretations agree. -/
theorem structure_ext {L : Language.{u, v}} {M : Type w} {I₁ I₂ : L.Structure M}
    (hf : ∀ {n} (f : L.Functions n) (xs : Fin n → M), I₁.funMap f xs = I₂.funMap f xs)
    (hr : ∀ {n} (R : L.Relations n) (xs : Fin n → M), I₁.RelMap R xs ↔ I₂.RelMap R xs) :
    I₁ = I₂ := by
  cases I₁ with | mk f₁ r₁ =>
  cases I₂ with | mk f₂ r₂ =>
  congr
  · funext n f xs; exact hf f xs
  · funext n R xs; exact propext (hr R xs)

@[simp]
theorem withRelValuation_funMap {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (V : RelValuation L M) {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (withRelValuation I V).funMap f xs = I.funMap f xs := by
  rfl

@[simp]
theorem withRelValuation_relMap {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (V : RelValuation L M) {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (withRelValuation I V).RelMap R xs = V ⟨n, R⟩ xs := by
  rfl

theorem overrideStructure_funMap {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) {S : Set (RelSym L)} (J : RelAssignment L M S)
    {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (overrideStructure I J).funMap f xs = I.funMap f xs := by
  rfl

theorem overrideRelValuation_of_mem {L : Language.{u, v}} {M : Type w}
    (V : RelValuation L M) {S : Set (RelSym L)} (J : RelAssignment L M S)
    {p : RelSym L} (h : p ∈ S) (xs : Fin p.1 → M) :
    overrideRelValuation V J p xs = J ⟨p, h⟩ xs := by
  unfold overrideRelValuation
  exact dite_eq_left_of_eq_true (eq_true h)

theorem overrideRelValuation_of_not_mem {L : Language.{u, v}} {M : Type w}
    (V : RelValuation L M) {S : Set (RelSym L)} (J : RelAssignment L M S)
    {p : RelSym L} (h : p ∉ S) (xs : Fin p.1 → M) :
    overrideRelValuation V J p xs = V p xs := by
  unfold overrideRelValuation
  exact dite_eq_right_of_eq_false (eq_false h)

theorem overrideStructure_relMap_of_mem {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) {S : Set (RelSym L)} (J : RelAssignment L M S)
    {n : ℕ} {R : L.Relations n} (h : (⟨n, R⟩ : RelSym L) ∈ S) (xs : Fin n → M) :
    (overrideStructure I J).RelMap R xs = J ⟨⟨n, R⟩, h⟩ xs :=
  overrideRelValuation_of_mem (toRelValuation I) J h xs

theorem overrideStructure_relMap_of_not_mem {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) {S : Set (RelSym L)} (J : RelAssignment L M S)
    {n : ℕ} {R : L.Relations n} (h : (⟨n, R⟩ : RelSym L) ∉ S) (xs : Fin n → M) :
    (overrideStructure I J).RelMap R xs = I.RelMap R xs :=
  overrideRelValuation_of_not_mem (toRelValuation I) J h xs

theorem overrideStructure_restrictRel {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (S : Set (RelSym L)) :
    overrideStructure I (restrictRel I S) = I := by
  apply structure_ext
  · intro _ _ _; rfl
  · intro n R xs
    by_cases h : (⟨n, R⟩ : RelSym L) ∈ S
    · rw [overrideStructure_relMap_of_mem I _ h]; rfl
    · rw [overrideStructure_relMap_of_not_mem I _ h]

theorem restrictRel_overrideStructure {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) {S : Set (RelSym L)} (J : RelAssignment L M S) :
    restrictRel (overrideStructure I J) S = J := by
  funext ⟨⟨n, R⟩, h⟩ xs
  exact overrideStructure_relMap_of_mem I J h xs

/-! ### Polarity and Monotonicity for First-Order Formulas -/

/-- `OccursWithPol φ pol p` holds when predicate symbol `p` occurs in `φ` with polarity `pol`
(`true` for positive / even number of negations, `false` for negative / odd number of
negations). -/
def OccursWithPol {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Bool → RelSym L → Prop
  | _, .falsum, _, _ => False
  | _, .equal _ _, _, _ => False
  | _, .rel R _, pol, p => pol = true ∧ p = ⟨_, R⟩
  | _, .imp φ ψ, pol, p => OccursWithPol φ (!pol) p ∨ OccursWithPol ψ pol p
  | _, .all φ, pol, p => OccursWithPol φ pol p

/-- `OccursRel φ p` holds when predicate symbol `p` occurs (positively or negatively) in `φ`. -/
def OccursRel {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (p : RelSym L) : Prop :=
  OccursWithPol φ true p ∨ OccursWithPol φ false p

/-- `PositiveIn φ p` holds when predicate symbol `p` has only positive occurrences in `φ`. -/
def PositiveIn {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (p : RelSym L) : Prop :=
  ¬ OccursWithPol φ false p

theorem occursRel_iff {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (p : RelSym L) :
    OccursRel φ p ↔ OccursWithPol φ true p ∨ OccursWithPol φ false p :=
  Iff.rfl

@[simp]
theorem occursWithPol_falsum {L : Language.{u, v}} {α : Type*} {n : ℕ} (pol : Bool)
    (p : RelSym L) :
    OccursWithPol (BoundedFormula.falsum : L.BoundedFormula α n) pol p ↔ False :=
  Iff.rfl

@[simp]
theorem occursWithPol_bot {L : Language.{u, v}} {α : Type*} {n : ℕ} (pol : Bool)
    (p : RelSym L) :
    OccursWithPol (⊥ : L.BoundedFormula α n) pol p ↔ False :=
  Iff.rfl

@[simp]
theorem occursWithPol_equal {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (pol : Bool) (p : RelSym L) :
    OccursWithPol (BoundedFormula.equal t₁ t₂) pol p ↔ False :=
  Iff.rfl

@[simp]
theorem occursWithPol_bdEqual {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (pol : Bool) (p : RelSym L) :
    OccursWithPol (t₁ =' t₂) pol p ↔ False :=
  Iff.rfl

@[simp]
theorem occursWithPol_rel {L : Language.{u, v}} {α : Type*} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) (pol : Bool) (p : RelSym L) :
    OccursWithPol (BoundedFormula.rel R ts) pol p ↔ pol = true ∧ p = ⟨l, R⟩ :=
  Iff.rfl

@[simp]
theorem occursWithPol_imp {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (pol : Bool) (p : RelSym L) :
    OccursWithPol (φ.imp ψ) pol p ↔ OccursWithPol φ (!pol) p ∨ OccursWithPol ψ pol p :=
  Iff.rfl

@[simp]
theorem occursWithPol_all {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (pol : Bool) (p : RelSym L) :
    OccursWithPol φ.all pol p ↔ OccursWithPol φ pol p :=
  Iff.rfl

@[simp]
theorem occursWithPol_not {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) (pol : Bool) (p : RelSym L) :
    OccursWithPol (∼ φ) pol p ↔ OccursWithPol φ (!pol) p := by
  change OccursWithPol (φ.imp .falsum) pol p ↔ _
  simp [OccursWithPol]

@[simp]
theorem occursWithPol_inf {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (pol : Bool) (p : RelSym L) :
    OccursWithPol (φ ⊓ ψ) pol p ↔ OccursWithPol φ pol p ∨ OccursWithPol ψ pol p := by
  change OccursWithPol (∼ (φ.imp (∼ ψ))) pol p ↔ _
  simp [OccursWithPol]

@[simp]
theorem occursWithPol_sup {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) (pol : Bool) (p : RelSym L) :
    OccursWithPol (φ ⊔ ψ) pol p ↔ OccursWithPol φ pol p ∨ OccursWithPol ψ pol p := by
  change OccursWithPol ((∼ φ).imp ψ) pol p ↔ _
  simp [OccursWithPol]

@[simp]
theorem occursWithPol_ex {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (pol : Bool) (p : RelSym L) :
    OccursWithPol φ.ex pol p ↔ OccursWithPol φ pol p := by
  change OccursWithPol (∼ (∼ φ).all) pol p ↔ _
  simp [OccursWithPol]

/-- Term evaluation depends only on `funMap`. -/
theorem term_realize_congr_funMap {L : Language.{u, v}} {M : Type w} {α : Type*}
    {I₁ I₂ : L.Structure M}
    (hf : ∀ {n} (f : L.Functions n) (xs : Fin n → M), I₁.funMap f xs = I₂.funMap f xs)
    (v : α → M) (t : L.Term α) :
    @Term.realize L M I₁ α v t = @Term.realize L M I₂ α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.realize]
    rw [hf]
    congr 1
    funext i
    exact ih i

/-- Monotonicity of `BoundedFormula.Realize` under predicate changes respecting polarity. -/
theorem realize_mono_of_pol {L : Language.{u, v}} {M : Type w} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∀ {I₁ I₂ : L.Structure M},
      (∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs) →
      (∀ (p : RelSym L), OccursWithPol φ true p →
        ∀ xs, I₁.RelMap p.2 xs → I₂.RelMap p.2 xs) →
      (∀ (p : RelSym L), OccursWithPol φ false p →
        ∀ xs, I₂.RelMap p.2 xs → I₁.RelMap p.2 xs) →
      ∀ (v : α → M) (xs : Fin n → M),
        @BoundedFormula.Realize L M I₁ α n φ v xs →
        @BoundedFormula.Realize L M I₂ α n φ v xs := by
  induction φ with
  | falsum =>
    intro _ _ _ _ _ _ _ h; exact h
  | equal t₁ t₂ =>
    intro I₁ I₂ hf _ _ v xs h
    simp only [BoundedFormula.Realize] at h ⊢
    rwa [← term_realize_congr_funMap hf, ← term_realize_congr_funMap hf]
  | rel R ts =>
    intro I₁ I₂ hf hpos _ v xs h
    simp only [BoundedFormula.Realize] at h ⊢
    have hR := hpos ⟨_, R⟩ ⟨rfl, rfl⟩
    have hts : (fun i ↦ @Term.realize L M I₁ _ (Sum.elim v xs) (ts i)) =
        (fun i ↦ @Term.realize L M I₂ _ (Sum.elim v xs) (ts i)) := by
      funext i; exact term_realize_congr_funMap hf _ (ts i)
    rw [← hts]
    exact hR _ h
  | imp φ ψ ihφ ihψ =>
    intro I₁ I₂ hf hpos hneg v xs h
    simp only [BoundedFormula.Realize] at h ⊢
    intro hφ₂
    have hφ₁ : @BoundedFormula.Realize L M I₁ _ _ φ v xs :=
      ihφ (fun f ys ↦ (hf f ys).symm)
        (fun p hp ↦ hneg p (Or.inl hp))
        (fun p hp ↦ hpos p (Or.inl hp)) v xs hφ₂
    exact ihψ hf
      (fun p hp ↦ hpos p (Or.inr hp))
      (fun p hp ↦ hneg p (Or.inr hp)) v xs (h hφ₁)
  | all φ ih =>
    intro I₁ I₂ hf hpos hneg v xs h
    simp only [BoundedFormula.Realize] at h ⊢
    intro a
    exact ih hf hpos hneg v (Fin.snoc xs a) (h a)

/-- Coincidence lemma: satisfaction of a formula depends only on `funMap` and the
predicates occurring in the formula. -/
theorem realize_congr_of_occursRel {L : Language.{u, v}} {M : Type w} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) {I₁ I₂ : L.Structure M}
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs)
    (hr : ∀ (p : RelSym L), OccursRel φ p → ∀ xs, I₁.RelMap p.2 xs ↔ I₂.RelMap p.2 xs)
    (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize L M I₁ α n φ v xs ↔
    @BoundedFormula.Realize L M I₂ α n φ v xs := by
  constructor
  · exact realize_mono_of_pol φ hf
      (fun p hp ys ↦ (hr p (Or.inl hp) ys).mp)
      (fun p hp ys ↦ (hr p (Or.inr hp) ys).mpr) v xs
  · exact realize_mono_of_pol φ (fun f ys ↦ (hf f ys).symm)
      (fun p hp ys ↦ (hr p (Or.inl hp) ys).mpr)
      (fun p hp ys ↦ (hr p (Or.inr hp) ys).mp) v xs

/-! ### Rules and Fixpoint Definitions (Definition 2.1) -/

/-- A first-order definitional rule `∀ x̄, P(x̄) ← φ[x̄]` over vocabulary `L`. -/
@[ext]
structure Rule (L : Language.{u, v}) : Type (max u v) where
  /-- Arity of the head predicate. -/
  arity : ℕ
  /-- Head predicate symbol `P` of the rule. -/
  head : L.Relations arity
  /-- First-order body formula `φ[x̄]` with free variables indexed by `Fin arity`. -/
  body : L.Formula (Fin arity)

/-- The head predicate symbol of a rule as a `RelSym L`. -/
@[expose] def Rule.headSym {L : Language.{u, v}} (r : Rule L) : RelSym L :=
  ⟨r.arity, r.head⟩

theorem Rule.headSym_mk {L : Language.{u, v}} (n : ℕ) (head : L.Relations n)
    (body : L.Formula (Fin n)) :
    (Rule.mk n head body).headSym = ⟨n, head⟩ := rfl

/-- Whether a fixpoint definition is a least (LFD) or greatest (GFD) fixpoint definition. -/
inductive FixpointKind where
  /-- Least fixpoint definition (`⌊ ... ⌋`). -/
  | lfp
  /-- Greatest fixpoint definition (`⌈ ... ⌉`). -/
  | gfp
  deriving DecidableEq, Repr

/-- Syntax of a fixpoint definition (Definition 2.1, `def:fixpointdefinition`): either an LFD
or a GFD containing a finite list of local rules and finitely many nested subdefinitions. -/
inductive FixpointDef (L : Language.{u, v}) : Type (max u v) where
  | mk (kind : FixpointKind) (rules : List (Rule L)) (subdefs : List (FixpointDef L))

namespace FixpointDef

/-- The fixpoint kind (LFD or GFD) of a fixpoint definition. -/
@[expose] def kind {L : Language.{u, v}} : FixpointDef L → FixpointKind
  | .mk k _ _ => k

/-- The local rules `R` of a fixpoint definition. -/
@[expose] def rules {L : Language.{u, v}} : FixpointDef L → List (Rule L)
  | .mk _ rs _ => rs

theorem rules_mk {L : Language.{u, v}} (k : FixpointKind) (rs : List (Rule L))
    (ds : List (FixpointDef L)) :
    (FixpointDef.mk k rs ds).rules = rs := rfl

/-- The immediate nested subdefinitions of a fixpoint definition. -/
@[expose] def subdefs {L : Language.{u, v}} : FixpointDef L → List (FixpointDef L)
  | .mk _ _ ds => ds

/-- Locally defined predicates `def(R)` of a fixpoint definition. -/
def localPreds {L : Language.{u, v}} (D : FixpointDef L) : Set (RelSym L) :=
  {p | ∃ r ∈ D.rules, r.headSym = p}

theorem mem_localPreds_iff {L : Language.{u, v}} (D : FixpointDef L) (p : RelSym L) :
    p ∈ D.localPreds ↔ ∃ r ∈ D.rules, r.headSym = p :=
  Iff.rfl

mutual

/-- Defined predicates `def(D)` of a fixpoint definition (locally or in any subdefinition). -/
def definedPreds {L : Language.{u, v}} : FixpointDef L → Set (RelSym L)
  | .mk _ rs ds => {p | (∃ r ∈ rs, r.headSym = p) ∨ p ∈ definedPredsList ds}

/-- Union of `definedPreds` over a list of subdefinitions. -/
def definedPredsList {L : Language.{u, v}} : List (FixpointDef L) → Set (RelSym L)
  | [] => ∅
  | d :: ds => definedPreds d ∪ definedPredsList ds

end

theorem mem_definedPredsList_iff {L : Language.{u, v}} (ds : List (FixpointDef L)) (p : RelSym L) :
    p ∈ definedPredsList ds ↔ ∃ d ∈ ds, p ∈ d.definedPreds := by
  induction ds with
  | nil => simp [definedPredsList]
  | cons d ds ih =>
    simp only [definedPredsList, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_definedPreds_mk {L : Language.{u, v}} (k : FixpointKind) (rs : List (Rule L))
    (ds : List (FixpointDef L)) (p : RelSym L) :
    p ∈ (FixpointDef.mk k rs ds).definedPreds ↔
      (∃ r ∈ rs, r.headSym = p) ∨ ∃ d ∈ ds, p ∈ d.definedPreds := by
  change (∃ r ∈ rs, r.headSym = p) ∨ p ∈ definedPredsList ds ↔ _
  rw [mem_definedPredsList_iff]

mutual

/-- `occursWithPol D pol p` holds when predicate `p` occurs with polarity `pol` in the body
of some rule in `D` (local or nested). -/
def occursWithPol {L : Language.{u, v}} : FixpointDef L → Bool → RelSym L → Prop
  | .mk _ rs ds, pol, p =>
    (∃ r ∈ rs, OccursWithPol r.body pol p) ∨ occursWithPolList ds pol p

/-- Disjunction of `occursWithPol` over a list of subdefinitions. -/
def occursWithPolList {L : Language.{u, v}} : List (FixpointDef L) → Bool → RelSym L → Prop
  | [], _, _ => False
  | d :: ds, pol, p => occursWithPol d pol p ∨ occursWithPolList ds pol p

end

theorem occursWithPolList_iff {L : Language.{u, v}} (ds : List (FixpointDef L)) (pol : Bool)
    (p : RelSym L) :
    occursWithPolList ds pol p ↔ ∃ d ∈ ds, d.occursWithPol pol p := by
  induction ds with
  | nil => simp [occursWithPolList]
  | cons d ds ih =>
    simp only [occursWithPolList, ih, List.mem_cons, exists_eq_or_imp]

theorem occursWithPol_mk {L : Language.{u, v}} (k : FixpointKind) (rs : List (Rule L))
    (ds : List (FixpointDef L)) (pol : Bool) (p : RelSym L) :
    (FixpointDef.mk k rs ds).occursWithPol pol p ↔
      (∃ r ∈ rs, OccursWithPol r.body pol p) ∨ ∃ d ∈ ds, d.occursWithPol pol p := by
  change (∃ r ∈ rs, OccursWithPol r.body pol p) ∨ occursWithPolList ds pol p ↔ _
  rw [occursWithPolList_iff]

mutual

/-- Predicate `p` occurs in `D` (either as a head or in a rule body, locally or nested). -/
def occursPred {L : Language.{u, v}} : FixpointDef L → RelSym L → Prop
  | .mk _ rs ds, p =>
    (∃ r ∈ rs, r.headSym = p ∨ OccursRel r.body p) ∨ occursPredList ds p

/-- Disjunction of `occursPred` over a list of subdefinitions. -/
def occursPredList {L : Language.{u, v}} : List (FixpointDef L) → RelSym L → Prop
  | [], _ => False
  | d :: ds, p => occursPred d p ∨ occursPredList ds p

end

theorem occursPredList_iff {L : Language.{u, v}} (ds : List (FixpointDef L)) (p : RelSym L) :
    occursPredList ds p ↔ ∃ d ∈ ds, d.occursPred p := by
  induction ds with
  | nil => simp [occursPredList]
  | cons d ds ih =>
    simp only [occursPredList, ih, List.mem_cons, exists_eq_or_imp]

theorem occursPred_mk {L : Language.{u, v}} (k : FixpointKind) (rs : List (Rule L))
    (ds : List (FixpointDef L)) (p : RelSym L) :
    (FixpointDef.mk k rs ds).occursPred p ↔
      (∃ r ∈ rs, r.headSym = p ∨ OccursRel r.body p) ∨ ∃ d ∈ ds, d.occursPred p := by
  change (∃ r ∈ rs, r.headSym = p ∨ OccursRel r.body p) ∨ occursPredList ds p ↔ _
  rw [occursPredList_iff]

/-- Open predicate symbols `open(D)` of a fixpoint definition: symbols occurring in `D`
that are not defined in `D`. -/
def openPreds {L : Language.{u, v}} (D : FixpointDef L) : Set (RelSym L) :=
  {p | D.occursPred p ∧ p ∉ D.definedPreds}

theorem mem_openPreds_iff {L : Language.{u, v}} (D : FixpointDef L) (p : RelSym L) :
    p ∈ D.openPreds ↔ D.occursPred p ∧ p ∉ D.definedPreds :=
  Iff.rfl

/-- Every locally defined predicate of `D` is in `D.definedPreds`. -/
theorem localPreds_subset_definedPreds {L : Language.{u, v}} (D : FixpointDef L) :
    D.localPreds ⊆ D.definedPreds := by
  cases D with | mk k rs ds =>
  intro p hp
  exact (mem_definedPreds_mk k rs ds p).mpr (Or.inl hp)

/-- Every predicate defined in a subdefinition of `D` is in `D.definedPreds`. -/
theorem subdef_definedPreds_subset {L : Language.{u, v}} {k : FixpointKind}
    {rs : List (Rule L)} {ds : List (FixpointDef L)} {d : FixpointDef L} (hd : d ∈ ds) :
    d.definedPreds ⊆ (FixpointDef.mk k rs ds).definedPreds := by
  intro p hp
  exact (mem_definedPreds_mk k rs ds p).mpr (Or.inr ⟨d, hd, hp⟩)

/-- Structural induction principle for `FixpointDef`. -/
theorem ind {L : Language.{u, v}} {motive : FixpointDef L → Prop}
    (hmk : ∀ k rs ds, (∀ d ∈ ds, motive d) → motive (.mk k rs ds)) :
    ∀ D, motive D := by
  intro D
  exact FixpointDef.rec
    (motive_1 := motive)
    (motive_2 := fun ds ↦ ∀ d ∈ ds, motive d)
    (fun k rs ds ih ↦ hmk k rs ds ih)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun d ds ihd ihds x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ihd) (ihds x))
    D

theorem definedPreds_subset_occursPred {L : Language.{u, v}} (D : FixpointDef L) :
    D.definedPreds ⊆ {p | D.occursPred p} := by
  induction D using ind with
  | hmk k rs ds ih =>
    intro p hp
    rw [mem_definedPreds_mk] at hp
    rw [Set.mem_ofPred_eq, occursPred_mk]
    rcases hp with ⟨r, hr, rfl⟩ | ⟨d, hd, hp⟩
    · exact Or.inl ⟨r, hr, Or.inl rfl⟩
    · exact Or.inr ⟨d, hd, ih d hd hp⟩

theorem occursWithPol_imp_occursPred {L : Language.{u, v}} (D : FixpointDef L) :
    ∀ (pol : Bool) (p : RelSym L), D.occursWithPol pol p → D.occursPred p := by
  induction D using ind with
  | hmk k rs ds ih =>
    intro pol p h
    rw [occursWithPol_mk] at h
    rw [occursPred_mk]
    rcases h with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · refine Or.inl ⟨r, hr, Or.inr ?_⟩
      cases pol
      · exact Or.inr hpol
      · exact Or.inl hpol
    · exact Or.inr ⟨d, hd, ih d hd pol p hpol⟩

mutual

/-- Well-formedness of a fixpoint definition (conditions 3, 4, and 5 of Definition 2.1):
- Every subdefinition is well-formed.
- Every defined symbol of `D` occurs only positively in all rule bodies of `D`.
- `{def(R), def(D_1), ..., def(D_k)}` are pairwise disjoint (each defined predicate has a
  unique local definition in `D`).
- Every subdefinition `d` satisfies `open(d) ⊆ open(D) ∪ def(R)` (no sibling-defined
  predicate occurs in `d`). -/
def WellFormed {L : Language.{u, v}} : FixpointDef L → Prop
  | .mk k rs ds =>
    WellFormedList ds ∧
    (∀ p ∈ (FixpointDef.mk k rs ds).definedPreds,
      ¬ (FixpointDef.mk k rs ds).occursWithPol false p) ∧
    (∀ d ∈ ds, Disjoint (FixpointDef.mk k rs ds).localPreds d.definedPreds) ∧
    ds.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.definedPreds d₂.definedPreds) ∧
    (∀ d ∈ ds, d.openPreds ⊆
      (FixpointDef.mk k rs ds).openPreds ∪ (FixpointDef.mk k rs ds).localPreds)

/-- Pointwise well-formedness over a list of subdefinitions. -/
def WellFormedList {L : Language.{u, v}} : List (FixpointDef L) → Prop
  | [] => True
  | d :: ds => WellFormed d ∧ WellFormedList ds

end

theorem wellFormedList_iff {L : Language.{u, v}} (ds : List (FixpointDef L)) :
    WellFormedList ds ↔ ∀ d ∈ ds, WellFormed d := by
  induction ds with
  | nil => simp [WellFormedList]
  | cons d ds ih =>
    simp only [WellFormedList, ih, List.mem_cons, forall_eq_or_imp]

theorem wellFormed_mk {L : Language.{u, v}} (k : FixpointKind) (rs : List (Rule L))
    (ds : List (FixpointDef L)) :
    (FixpointDef.mk k rs ds).WellFormed ↔
      (∀ d ∈ ds, d.WellFormed) ∧
      (∀ p ∈ (FixpointDef.mk k rs ds).definedPreds,
        ¬ (FixpointDef.mk k rs ds).occursWithPol false p) ∧
      (∀ d ∈ ds, Disjoint (FixpointDef.mk k rs ds).localPreds d.definedPreds) ∧
      ds.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.definedPreds d₂.definedPreds) ∧
      (∀ d ∈ ds, d.openPreds ⊆
        (FixpointDef.mk k rs ds).openPreds ∪ (FixpointDef.mk k rs ds).localPreds) := by
  change WellFormedList ds ∧ _ ↔ _
  rw [wellFormedList_iff]

/-- Whether a rule list contains at most one rule per head predicate symbol. -/
def HasUniqueHeads {L : Language.{u, v}} (rs : List (Rule L)) : Prop :=
  (rs.map Rule.headSym).Nodup

theorem hasUniqueHeads_iff {L : Language.{u, v}} (rs : List (Rule L)) :
    HasUniqueHeads rs ↔ (rs.map Rule.headSym).Nodup :=
  Iff.rfl

/-! ### Semantics: Monotone Fixpoint Operator `Γ_I^D` and Models (Definitions 2.3, 2.5, 2.6) -/

/-- Unbundled Knaster–Tarski least pre-fixed point in a `CompleteLattice`, equal definitionally
to `OrderHom.lfp` once monotonicity is established. -/
noncomputable def rawLfp {α : Type*} [CompleteLattice α] (f : α → α) : α :=
  sInf {a | f a ≤ a}

/-- Unbundled Knaster–Tarski greatest post-fixed point in a `CompleteLattice`, equal
definitionally to `OrderHom.gfp` once monotonicity is established. -/
noncomputable def rawGfp {α : Type*} [CompleteLattice α] (f : α → α) : α :=
  sSup {a | a ≤ f a}

/-- `rawLfp` commutes with order isomorphisms. -/
theorem rawLfp_map_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (iso : α ≃o β) (f : α → α) (g : β → β) (hfg : ∀ x, g (iso x) = iso (f x)) :
    rawLfp g = iso (rawLfp f) := by
  unfold rawLfp
  apply le_antisymm
  · rw [← iso.apply_symm_apply (sInf {a | g a ≤ a}), iso.le_iff_le]
    refine le_sInf (fun a ha ↦ ?_)
    rw [← iso.le_iff_le, iso.apply_symm_apply]
    refine sInf_le ?_
    rw [Set.mem_ofPred_eq, hfg a]
    exact iso.monotone ha
  · refine le_sInf (fun b hb ↦ ?_)
    rw [← iso.apply_symm_apply b, iso.le_iff_le]
    refine sInf_le ?_
    rw [Set.mem_ofPred_eq, ← iso.le_iff_le, ← hfg, iso.apply_symm_apply]
    exact hb

/-- `rawGfp` commutes with order isomorphisms. -/
theorem rawGfp_map_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (iso : α ≃o β) (f : α → α) (g : β → β) (hfg : ∀ x, g (iso x) = iso (f x)) :
    rawGfp g = iso (rawGfp f) := by
  unfold rawGfp
  apply le_antisymm
  · refine sSup_le (fun b hb ↦ ?_)
    rw [← iso.apply_symm_apply b, iso.le_iff_le]
    refine le_sSup ?_
    rw [Set.mem_ofPred_eq, ← iso.le_iff_le, ← hfg, iso.apply_symm_apply]
    exact hb
  · rw [← iso.apply_symm_apply (sSup {a | a ≤ g a}), iso.le_iff_le]
    refine sSup_le (fun a ha ↦ ?_)
    rw [← iso.le_iff_le, iso.apply_symm_apply]
    refine le_sSup ?_
    rw [Set.mem_ofPred_eq, hfg a]
    exact iso.monotone ha

/-- Immediate consequence evaluation of a rule list `rs` at structure `I` for predicate `p`:
a tuple `xs` satisfies `p` iff some rule for `p` in `rs` has its body satisfied at `xs`. -/
def evalRuleList {L : Language.{u, v}} {M : Type w}
    (rs : List (Rule L)) (I : L.Structure M) (p : RelSym L) (xs : Fin p.1 → M) : Prop :=
  ∃ r ∈ rs, ∃ (h : r.arity = p.1), h ▸ r.head = p.2 ∧
    @Formula.Realize L M I (Fin r.arity) r.body (fun i ↦ xs (Fin.cast h i))

theorem evalRuleList_iff {L : Language.{u, v}} {M : Type w}
    (rs : List (Rule L)) (I : L.Structure M) (p : RelSym L) (xs : Fin p.1 → M) :
    evalRuleList rs I p xs ↔
      ∃ r ∈ rs, ∃ (h : r.arity = p.1), h ▸ r.head = p.2 ∧
        @Formula.Realize L M I (Fin r.arity) r.body (fun i ↦ xs (Fin.cast h i)) :=
  Iff.rfl

/-- Immediate consequence operator `Γ_I^R` of a rule set `R` on `def(R)`-interpretations. -/
noncomputable def ruleOpFun {L : Language.{u, v}} {M : Type w}
    (rs : List (Rule L)) (I : L.Structure M)
    (J : RelAssignment L M {p | ∃ r ∈ rs, r.headSym = p}) :
    RelAssignment L M {p | ∃ r ∈ rs, r.headSym = p} :=
  fun p xs ↦ evalRuleList rs (overrideStructure I J) p.1 xs

mutual

/-- Inductive fixpoint operator `Γ_I^D` on `def(D)`-interpretations, defined by structural
recursion on `D` (Section 2.2, `main.tex:184-196`). -/
noncomputable def fdOpFun {L : Language.{u, v}} {M : Type w} :
    (D : FixpointDef L) → L.Structure M →
      RelAssignment L M D.definedPreds → RelAssignment L M D.definedPreds
  | .mk k rs ds, I, J =>
    let Jloc : RelAssignment L M (FixpointDef.mk k rs ds).localPreds :=
      restrictAssign (localPreds_subset_definedPreds (.mk k rs ds)) J
    let J' : L.Structure M := overrideStructure I Jloc
    let VK : RelValuation L M := applySubdefsVal ds (toRelValuation I) J'
    let IKJ : L.Structure M := withRelValuation I (overrideRelValuation VK Jloc)
    fun p xs ↦
      @dite _ (p.1 ∈ (FixpointDef.mk k rs ds).localPreds) (Classical.propDecidable _)
        (fun _ ↦ evalRuleList rs IKJ p.1 xs)
        (fun _ ↦ VK p.1 xs)

/-- The fixpoint interpretation `lfp(Γ_I^D)` (if `D` is an LFD) or `gfp(Γ_I^D)` (if `D` is
a GFD) of `def(D)` induced by `I`. -/
noncomputable def fdVal {L : Language.{u, v}} {M : Type w} :
    (D : FixpointDef L) → L.Structure M → RelAssignment L M D.definedPreds
  | .mk .lfp rs ds, I => rawLfp (fdOpFun (.mk .lfp rs ds) I)
  | .mk .gfp rs ds, I => rawGfp (fdOpFun (.mk .gfp rs ds) I)

/-- Apply subdefinition fixpoint values over base relation valuation `V` using `J'` as the
interpretation for open and parent-local symbols. -/
noncomputable def applySubdefsVal {L : Language.{u, v}} {M : Type w} :
    List (FixpointDef L) → RelValuation L M → L.Structure M → RelValuation L M
  | [], V, _ => V
  | d :: ds, V, J' => overrideRelValuation (applySubdefsVal ds V J') (fdVal d J')

end

theorem fdVal_eq_rawLfp {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (I : L.Structure M) (hk : D.kind = .lfp) :
    fdVal D I = rawLfp (fdOpFun D I) := by
  cases D with | mk k rs ds =>
  cases hk
  rw [fdVal]

theorem fdVal_eq_rawGfp {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (I : L.Structure M) (hk : D.kind = .gfp) :
    fdVal D I = rawGfp (fdOpFun D I) := by
  cases D with | mk k rs ds =>
  cases hk
  rw [fdVal]

theorem applySubdefsVal_nil {L : Language.{u, v}} {M : Type w}
    (V : RelValuation L M) (J' : L.Structure M) :
    applySubdefsVal [] V J' = V := by
  rw [applySubdefsVal]

theorem applySubdefsVal_cons {L : Language.{u, v}} {M : Type w}
    (d : FixpointDef L) (ds : List (FixpointDef L)) (V : RelValuation L M) (J' : L.Structure M) :
    applySubdefsVal (d :: ds) V J' =
      overrideRelValuation (applySubdefsVal ds V J') (fdVal d J') := by
  rw [applySubdefsVal]

theorem fdOpFun_not_local {L : Language.{u, v}} {M : Type w}
    {k : FixpointKind} {rs : List (Rule L)} {ds : List (FixpointDef L)}
    (I : L.Structure M) (J : RelAssignment L M (FixpointDef.mk k rs ds).definedPreds)
    (p : (FixpointDef.mk k rs ds).definedPreds)
    (hp : p.1 ∉ (FixpointDef.mk k rs ds).localPreds) (xs : Fin p.1.1 → M) :
    fdOpFun (.mk k rs ds) I J p xs =
      applySubdefsVal ds (toRelValuation I)
        (overrideStructure I (restrictAssign (localPreds_subset_definedPreds _) J)) p.1 xs := by
  unfold fdOpFun
  dsimp only
  exact dite_eq_right_of_eq_false (eq_false hp)

theorem applySubdefsVal_of_not_mem {L : Language.{u, v}} {M : Type w}
    (ds : List (FixpointDef L)) (V : RelValuation L M) (J' : L.Structure M)
    {p : RelSym L} (h : ∀ d ∈ ds, p ∉ d.definedPreds) (xs : Fin p.1 → M) :
    applySubdefsVal ds V J' p xs = V p xs := by
  induction ds with
  | nil => rw [applySubdefsVal]
  | cons d ds ih =>
    rw [applySubdefsVal, overrideRelValuation_of_not_mem _ _ (h d (List.mem_cons_self ..))]
    exact ih (fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd'))

theorem applySubdefsVal_of_mem {L : Language.{u, v}} {M : Type w}
    {ds : List (FixpointDef L)}
    (hpw : ds.Pairwise (fun d₁ d₂ ↦ Disjoint d₁.definedPreds d₂.definedPreds))
    (V : RelValuation L M) (J' : L.Structure M) {d : FixpointDef L} (hd : d ∈ ds)
    {p : RelSym L} (hp : p ∈ d.definedPreds) (xs : Fin p.1 → M) :
    applySubdefsVal ds V J' p xs = fdVal d J' ⟨p, hp⟩ xs := by
  induction ds with
  | nil => cases hd
  | cons d₀ ds ih =>
    simp only [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hd with rfl | hd'
    · rw [applySubdefsVal]
      exact overrideRelValuation_of_mem _ _ hp xs
    · rw [applySubdefsVal]
      have hnot : p ∉ d₀.definedPreds := Set.disjoint_right.mp (hpw.1 d hd') hp
      rw [overrideRelValuation_of_not_mem _ _ hnot]
      exact ih hpw.2 hd'

/-- Explicit formula for `fdOpFun` on a locally defined predicate. -/
theorem fdOpFun_local {L : Language.{u, v}} {M : Type w}
    {k : FixpointKind} {rs : List (Rule L)} {ds : List (FixpointDef L)}
    (I : L.Structure M) (J : RelAssignment L M (FixpointDef.mk k rs ds).definedPreds)
    (p : (FixpointDef.mk k rs ds).definedPreds)
    (hp : p.1 ∈ (FixpointDef.mk k rs ds).localPreds) (xs : Fin p.1.1 → M) :
    fdOpFun (.mk k rs ds) I J p xs =
      evalRuleList rs
        (withRelValuation I
          (overrideRelValuation
            (applySubdefsVal ds (toRelValuation I)
              (overrideStructure I (restrictAssign (localPreds_subset_definedPreds _) J)))
            (restrictAssign (localPreds_subset_definedPreds _) J)))
        p.1 xs := by
  unfold fdOpFun
  dsimp only
  exact dite_eq_left_of_eq_true (eq_true hp)

/-- Explicit formula for `fdOpFun` on a predicate defined in a subdefinition. -/
theorem fdOpFun_subdef {L : Language.{u, v}} {M : Type w}
    {k : FixpointKind} {rs : List (Rule L)} {ds : List (FixpointDef L)}
    (hWF : (FixpointDef.mk k rs ds).WellFormed)
    (I : L.Structure M) (J : RelAssignment L M (FixpointDef.mk k rs ds).definedPreds)
    {d : FixpointDef L} (hd : d ∈ ds)
    (p : d.definedPreds) (xs : Fin p.1.1 → M) :
    fdOpFun (.mk k rs ds) I J ⟨p.1, subdef_definedPreds_subset hd p.2⟩ xs =
      fdVal d (overrideStructure I (restrictAssign (localPreds_subset_definedPreds _) J)) p xs := by
  rw [wellFormed_mk] at hWF
  rcases hWF with ⟨_, _, hdisjLoc, hpw, _⟩
  have hnotloc : p.1 ∉ (FixpointDef.mk k rs ds).localPreds :=
    Set.disjoint_right.mp (hdisjLoc d hd) p.2
  unfold fdOpFun
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnotloc)]
  exact applySubdefsVal_of_mem hpw (toRelValuation I) _ hd p.2 xs

/-- `fdOpFun D I J` depends on `J` solely through its restriction to `D.localPreds`. -/
theorem fdOpFun_eq_of_local_eq {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (I : L.Structure M) {J₁ J₂ : RelAssignment L M D.definedPreds}
    (h : restrictAssign (localPreds_subset_definedPreds D) J₁ =
         restrictAssign (localPreds_subset_definedPreds D) J₂) :
    fdOpFun D I J₁ = fdOpFun D I J₂ := by
  cases D with | mk k rs ds =>
  funext p xs
  unfold fdOpFun
  simp only [h]

private theorem rawLfp_mono {α : Type*} [CompleteLattice α] {f g : α → α}
    (hfg : ∀ x, f x ≤ g x) : rawLfp f ≤ rawLfp g := by
  unfold rawLfp
  refine le_sInf ?_
  intro b hb
  exact sInf_le ((hfg b).trans hb)

private theorem rawGfp_mono {α : Type*} [CompleteLattice α] {f g : α → α}
    (hfg : ∀ x, f x ≤ g x) : rawGfp f ≤ rawGfp g := by
  unfold rawGfp
  refine sSup_le ?_
  intro a ha
  exact le_sSup (ha.trans (hfg a))

private theorem evalRuleList_mono {L : Language.{u, v}} {M : Type w}
    (rs : List (Rule L)) {I₁ I₂ : L.Structure M}
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs)
    (hpos : ∀ r ∈ rs, ∀ p, OccursWithPol r.body true p →
      ∀ xs, I₁.RelMap p.2 xs → I₂.RelMap p.2 xs)
    (hneg : ∀ r ∈ rs, ∀ p, OccursWithPol r.body false p →
      ∀ xs, I₂.RelMap p.2 xs → I₁.RelMap p.2 xs)
    (p : RelSym L) (xs : Fin p.1 → M) :
    evalRuleList rs I₁ p xs → evalRuleList rs I₂ p xs := by
  rintro ⟨r, hr, hlen, hhead, hbody⟩
  exact ⟨r, hr, hlen, hhead,
    realize_mono_of_pol r.body hf (hpos r hr) (hneg r hr) _ _ hbody⟩

/-- Joint monotonicity of `fdOpFun D I J` and `fdVal D I` with respect to both `J` and the
underlying structure `I` (Section 2.2, `main.tex:182-196`). -/
theorem fdOpFun_mono_joint {L : Language.{u, v}} {M : Type w} (D : FixpointDef L) :
    D.WellFormed →
      ∀ {I₁ I₂ : L.Structure M},
        (∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs) →
        (∀ p ∈ D.openPreds, D.occursWithPol true p →
          ∀ xs, I₁.RelMap p.2 xs → I₂.RelMap p.2 xs) →
        (∀ p ∈ D.openPreds, D.occursWithPol false p →
          ∀ xs, I₂.RelMap p.2 xs → I₁.RelMap p.2 xs) →
        (∀ {J₁ J₂ : RelAssignment L M D.definedPreds}, J₁ ≤ J₂ →
          fdOpFun D I₁ J₁ ≤ fdOpFun D I₂ J₂) ∧
        (fdVal D I₁ ≤ fdVal D I₂) := by
  induction D using ind with
  | hmk k rs ds ih =>
  intro hWF I₁ I₂ hf hposOpen hnegOpen
  have hWF' := hWF
  rw [wellFormed_mk] at hWF
  rcases hWF with ⟨hsubWF, hposDef, hdisjLoc, hpw, hscope⟩
  have hOp : ∀ {J₁ J₂ : RelAssignment L M (FixpointDef.mk k rs ds).definedPreds},
      J₁ ≤ J₂ → fdOpFun (.mk k rs ds) I₁ J₁ ≤ fdOpFun (.mk k rs ds) I₂ J₂ := by
    intro J₁ J₂ hJ
    set Jloc₁ := restrictAssign (localPreds_subset_definedPreds (.mk k rs ds)) J₁
    set Jloc₂ := restrictAssign (localPreds_subset_definedPreds (.mk k rs ds)) J₂
    set J'₁ := overrideStructure I₁ Jloc₁
    set J'₂ := overrideStructure I₂ Jloc₂
    have hJ'f : ∀ {n} (f : L.Functions n) (xs : Fin n → M),
        J'₁.funMap f xs = J'₂.funMap f xs := fun f xs ↦ hf f xs
    have hsubVal : ∀ d ∈ ds, fdVal d J'₁ ≤ fdVal d J'₂ := by
      intro d hd
      refine (ih d hd (hsubWF d hd) hJ'f ?_ ?_).2
      · intro p hp hpol xs hx
        have hmem : p ∈ (FixpointDef.mk k rs ds).openPreds ∪
            (FixpointDef.mk k rs ds).localPreds := hscope d hd hp
        by_cases hloc : p ∈ (FixpointDef.mk k rs ds).localPreds
        · rw [overrideStructure_relMap_of_mem I₁ Jloc₁ hloc] at hx
          rw [overrideStructure_relMap_of_mem I₂ Jloc₂ hloc]
          exact hJ ⟨p, localPreds_subset_definedPreds _ hloc⟩ xs hx
        · have hopen : p ∈ (FixpointDef.mk k rs ds).openPreds :=
            hmem.resolve_right hloc
          rw [overrideStructure_relMap_of_not_mem I₁ Jloc₁ hloc] at hx
          rw [overrideStructure_relMap_of_not_mem I₂ Jloc₂ hloc]
          exact hposOpen p hopen ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hpol⟩)) xs hx
      · intro p hp hpol xs hx
        have hmem : p ∈ (FixpointDef.mk k rs ds).openPreds ∪
            (FixpointDef.mk k rs ds).localPreds := hscope d hd hp
        by_cases hloc : p ∈ (FixpointDef.mk k rs ds).localPreds
        · exact False.elim (hposDef p (localPreds_subset_definedPreds _ hloc)
            ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hpol⟩)))
        · have hopen : p ∈ (FixpointDef.mk k rs ds).openPreds :=
            hmem.resolve_right hloc
          rw [overrideStructure_relMap_of_not_mem I₂ Jloc₂ hloc] at hx
          rw [overrideStructure_relMap_of_not_mem I₁ Jloc₁ hloc]
          exact hnegOpen p hopen ((occursWithPol_mk ..).mpr (Or.inr ⟨d, hd, hpol⟩)) xs hx
    intro p xs hx
    by_cases hloc : p.1 ∈ (FixpointDef.mk k rs ds).localPreds
    · rw [fdOpFun_local I₁ J₁ p hloc] at hx
      rw [fdOpFun_local I₂ J₂ p hloc]
      refine evalRuleList_mono rs ?_ ?_ ?_ p.1 xs hx
      · intro n f ys; exact hf f ys
      · intro r hr q hq ys hy
        simp only [withRelValuation_relMap] at hy ⊢
        by_cases hqloc : q ∈ (FixpointDef.mk k rs ds).localPreds
        · rw [overrideRelValuation_of_mem _ Jloc₁ hqloc] at hy
          rw [overrideRelValuation_of_mem _ Jloc₂ hqloc]
          exact hJ ⟨q, localPreds_subset_definedPreds _ hqloc⟩ ys hy
        · rw [overrideRelValuation_of_not_mem _ Jloc₁ hqloc] at hy
          rw [overrideRelValuation_of_not_mem _ Jloc₂ hqloc]
          by_cases hqsub : ∃ d ∈ ds, q ∈ d.definedPreds
          · rcases hqsub with ⟨d, hd, hqd⟩
            rw [applySubdefsVal_of_mem hpw (toRelValuation I₁) J'₁ hd hqd] at hy
            rw [applySubdefsVal_of_mem hpw (toRelValuation I₂) J'₂ hd hqd]
            exact hsubVal d hd ⟨q, hqd⟩ ys hy
          · push Not at hqsub
            rw [applySubdefsVal_of_not_mem ds (toRelValuation I₁) J'₁ hqsub] at hy
            rw [applySubdefsVal_of_not_mem ds (toRelValuation I₂) J'₂ hqsub]
            have hqopen : q ∈ (FixpointDef.mk k rs ds).openPreds := by
              refine ⟨(occursPred_mk ..).mpr (Or.inl ⟨r, hr, Or.inr (Or.inl hq)⟩), ?_⟩
              rw [mem_definedPreds_mk]
              rintro (h1 | ⟨d, hd, h2⟩)
              · exact hqloc h1
              · exact hqsub d hd h2
            exact hposOpen q hqopen ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hq⟩)) ys hy
      · intro r hr q hq ys hy
        simp only [withRelValuation_relMap] at hy ⊢
        have hqnotdef : q ∉ (FixpointDef.mk k rs ds).definedPreds := fun hdef ↦
          hposDef q hdef ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hq⟩))
        have hqloc : q ∉ (FixpointDef.mk k rs ds).localPreds := fun hl ↦
          hqnotdef (localPreds_subset_definedPreds _ hl)
        have hqsub : ∀ d ∈ ds, q ∉ d.definedPreds := fun d hd hqd ↦
          hqnotdef (subdef_definedPreds_subset hd hqd)
        rw [overrideRelValuation_of_not_mem _ Jloc₂ hqloc] at hy
        rw [overrideRelValuation_of_not_mem _ Jloc₁ hqloc]
        rw [applySubdefsVal_of_not_mem ds (toRelValuation I₂) J'₂ hqsub] at hy
        rw [applySubdefsVal_of_not_mem ds (toRelValuation I₁) J'₁ hqsub]
        have hqopen : q ∈ (FixpointDef.mk k rs ds).openPreds :=
          ⟨(occursPred_mk ..).mpr (Or.inl ⟨r, hr, Or.inr (Or.inr hq)⟩), hqnotdef⟩
        exact hnegOpen q hqopen ((occursWithPol_mk ..).mpr (Or.inl ⟨r, hr, hq⟩)) ys hy
    · rcases p with ⟨p, hp⟩
      have hsub : ∃ d ∈ ds, p ∈ d.definedPreds := by
        have hp2 := (mem_definedPreds_mk k rs ds p).mp hp
        exact hp2.resolve_left hloc
      rcases hsub with ⟨d, hd, hpd⟩
      rw [fdOpFun_subdef hWF' I₁ J₁ hd ⟨p, hpd⟩] at hx
      rw [fdOpFun_subdef hWF' I₂ J₂ hd ⟨p, hpd⟩]
      exact hsubVal d hd ⟨p, hpd⟩ xs hx
  refine ⟨hOp, ?_⟩
  cases k
  · rw [fdVal_eq_rawLfp _ I₁ rfl, fdVal_eq_rawLfp _ I₂ rfl]
    exact rawLfp_mono (fun J ↦ hOp (le_refl J))
  · rw [fdVal_eq_rawGfp _ I₁ rfl, fdVal_eq_rawGfp _ I₂ rfl]
    exact rawGfp_mono (fun J ↦ hOp (le_refl J))

/-- Monotonicity of `fdOpFun D I` on `def(D)`-interpretations for any well-formed `D`. -/
theorem fdOpFun_mono {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) :
    Monotone (fdOpFun D I) :=
  fun _ _ hJ ↦ (fdOpFun_mono_joint D hWF (fun _ _ ↦ rfl)
    (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h)).1 hJ

/-- The bundled monotone fixpoint operator `Γ_I^D : RelAssignment →o RelAssignment`. -/
noncomputable def fdOp {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) :
    RelAssignment L M D.definedPreds →o RelAssignment L M D.definedPreds :=
  ⟨fdOpFun D I, fdOpFun_mono D hWF I⟩

@[simp]
theorem fdOp_apply {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M)
    (J : RelAssignment L M D.definedPreds) :
    fdOp D hWF I J = fdOpFun D I J := by
  rfl

/-- For an LFD, `fdVal D I` equals `OrderHom.lfp (fdOp D hWF I)`. -/
theorem fdVal_eq_lfp {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) (hk : D.kind = .lfp) :
    fdVal D I = (fdOp D hWF I).lfp := by
  rw [fdVal_eq_rawLfp D I hk]
  rfl

/-- For a GFD, `fdVal D I` equals `OrderHom.gfp (fdOp D hWF I)`. -/
theorem fdVal_eq_gfp {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) (hk : D.kind = .gfp) :
    fdVal D I = (fdOp D hWF I).gfp := by
  rw [fdVal_eq_rawGfp D I hk]
  rfl

/-- `fdVal D I` is always a fixed point of `fdOpFun D I`. -/
theorem fdOpFun_fdVal {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) :
    fdOpFun D I (fdVal D I) = fdVal D I := by
  cases hk : D.kind
  · rw [fdVal_eq_lfp D hWF I hk]
    exact (fdOp D hWF I).map_lfp
  · rw [fdVal_eq_gfp D hWF I hk]
    exact (fdOp D hWF I).map_gfp

/-- Coincidence: `fdOpFun D I` depends on `I` only through `funMap` and `D.openPreds`. -/
theorem fdOpFun_congr_open {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) {I₁ I₂ : L.Structure M}
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs)
    (hr : ∀ p ∈ D.openPreds, ∀ xs, I₁.RelMap p.2 xs ↔ I₂.RelMap p.2 xs) :
    fdOpFun D I₁ = fdOpFun D I₂ := by
  funext J
  exact le_antisymm
    ((fdOpFun_mono_joint D hWF hf (fun p hp _ xs ↦ (hr p hp xs).mp)
      (fun p hp _ xs ↦ (hr p hp xs).mpr)).1 (le_refl J))
    ((fdOpFun_mono_joint D hWF (fun f xs ↦ (hf f xs).symm)
      (fun p hp _ xs ↦ (hr p hp xs).mpr)
      (fun p hp _ xs ↦ (hr p hp xs).mp)).1 (le_refl J))

/-- Coincidence: `fdVal D I` depends on `I` only through `funMap` and `D.openPreds`. -/
theorem fdVal_congr_open {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) {I₁ I₂ : L.Structure M}
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I₁.funMap f xs = I₂.funMap f xs)
    (hr : ∀ p ∈ D.openPreds, ∀ xs, I₁.RelMap p.2 xs ↔ I₂.RelMap p.2 xs) :
    fdVal D I₁ = fdVal D I₂ := by
  cases hk : D.kind
  · rw [fdVal_eq_rawLfp D I₁ hk, fdVal_eq_rawLfp D I₂ hk, fdOpFun_congr_open D hWF hf hr]
  · rw [fdVal_eq_rawGfp D I₁ hk, fdVal_eq_rawGfp D I₂ hk, fdOpFun_congr_open D hWF hf hr]

/-- Definition 2.3 (Model of `D`, `main.tex:198-202`): a two-valued `L`-interpretation `I`
satisfies a fixpoint definition `D` iff `I|_{def(D)} = lfp(Γ_{I|_{open(D)}}^D)` (for an LFD)
or `gfp(Γ_{I|_{open(D)}}^D)` (for a GFD). -/
def Models {L : Language.{u, v}} {M : Type w} (I : L.Structure M) (D : FixpointDef L) : Prop :=
  restrictRel I D.definedPreds = fdVal D I

theorem models_iff {L : Language.{u, v}} {M : Type w} (I : L.Structure M) (D : FixpointDef L) :
    D.Models I ↔ restrictRel I D.definedPreds = fdVal D I :=
  Iff.rfl

/-- Updating `I` on `D.definedPreds` with `fdVal D I` yields a model of `D`. -/
theorem models_override_fdVal {L : Language.{u, v}} {M : Type w}
    (D : FixpointDef L) (hWF : D.WellFormed) (I : L.Structure M) :
    Models (overrideStructure I (fdVal D I)) D := by
  unfold Models
  rw [restrictRel_overrideStructure]
  refine fdVal_congr_open D hWF (fun _ _ ↦ rfl) ?_
  intro p hp xs
  rw [overrideStructure_relMap_of_not_mem I _ hp.2]

/-- Any model of `D` is a fixed point of `fdOpFun D I`. -/
theorem models_imp_isFixedPt {L : Language.{u, v}} {M : Type w}
    {I : L.Structure M} {D : FixpointDef L} (hWF : D.WellFormed) (hM : Models I D) :
    fdOpFun D I (restrictRel I D.definedPreds) = restrictRel I D.definedPreds := by
  rw [hM]
  exact fdOpFun_fdVal D hWF I

/-- Any model of a well-formed fixpoint definition `D` satisfies every immediate
subdefinition `d` of `D`. -/
theorem models_imp_subdef_models {L : Language.{u, v}} {M : Type w}
    {I : L.Structure M} {k : FixpointKind} {rs : List (Rule L)} {ds : List (FixpointDef L)}
    (hWF : (FixpointDef.mk k rs ds).WellFormed) (hM : Models I (.mk k rs ds))
    {d : FixpointDef L} (hd : d ∈ ds) :
    Models I d := by
  have hfix := models_imp_isFixedPt hWF hM
  unfold Models
  funext p xs
  have h1 := congrFun (congrFun hfix ⟨p.1, subdef_definedPreds_subset hd p.2⟩) xs
  rw [fdOpFun_subdef hWF I _ hd p xs] at h1
  have hlocEq :
      overrideStructure I
        (restrictAssign (localPreds_subset_definedPreds (.mk k rs ds))
          (restrictRel I (FixpointDef.mk k rs ds).definedPreds)) = I :=
    overrideStructure_restrictRel I (FixpointDef.mk k rs ds).localPreds
  rw [hlocEq] at h1
  exact h1.symm

/-- Any model of a well-formed fixpoint definition `D` satisfies the completion
`P(x̄) ↔ ⋁_{r ∈ R, head r = P} body(r)[x̄]` of every local rule set in `D`. -/
theorem models_imp_local_completion {L : Language.{u, v}} {M : Type w}
    {I : L.Structure M} {k : FixpointKind} {rs : List (Rule L)} {ds : List (FixpointDef L)}
    (hWF : (FixpointDef.mk k rs ds).WellFormed) (hM : Models I (.mk k rs ds))
    {p : RelSym L} (hp : p ∈ (FixpointDef.mk k rs ds).localPreds) (xs : Fin p.1 → M) :
    I.RelMap p.2 xs ↔ evalRuleList rs I p xs := by
  have hfix := models_imp_isFixedPt hWF hM
  have h1 := congrFun (congrFun hfix ⟨p, localPreds_subset_definedPreds _ hp⟩) xs
  rw [fdOpFun_local I _ ⟨p, localPreds_subset_definedPreds _ hp⟩ hp xs] at h1
  have hlocEq :
      overrideStructure I
        (restrictAssign (localPreds_subset_definedPreds (.mk k rs ds))
          (restrictRel I (FixpointDef.mk k rs ds).definedPreds)) = I :=
    overrideStructure_restrictRel I (FixpointDef.mk k rs ds).localPreds
  rw [hlocEq] at h1
  have hpw := (wellFormed_mk k rs ds).mp hWF |>.2.2.2.1
  have hIK : applySubdefsVal ds (toRelValuation I) I = toRelValuation I := by
    funext q ys
    by_cases hsub : ∃ d ∈ ds, q ∈ d.definedPreds
    · rcases hsub with ⟨d, hd, hqd⟩
      rw [applySubdefsVal_of_mem hpw (toRelValuation I) I hd hqd ys]
      have hMd := models_imp_subdef_models hWF hM hd
      exact congrFun (congrFun hMd.symm ⟨q, hqd⟩) ys
    · push Not at hsub
      exact applySubdefsVal_of_not_mem ds (toRelValuation I) I hsub ys
  rw [hIK] at h1
  have hstructEq :
      withRelValuation I
        (overrideRelValuation (toRelValuation I)
          (restrictAssign (localPreds_subset_definedPreds (.mk k rs ds))
            (restrictRel I (FixpointDef.mk k rs ds).definedPreds))) = I :=
    overrideStructure_restrictRel I (FixpointDef.mk k rs ds).localPreds
  rw [hstructEq] at h1
  exact iff_of_eq h1.symm

end FixpointDef

/-! ### FO(FD) Theories and Equivalence (Definitions 2.5 and 2.6) -/

/-- An FO(FD) theory over vocabulary `L` consists of a set of first-order sentences and a set
of fixpoint definitions (Definition 2.5, `def:modelfofdtheory`). -/
structure FOFDTheory (L : Language.{u, v}) : Type (max u v) where
  /-- First-order sentences of the theory. -/
  sentences : Set L.Sentence
  /-- Fixpoint definitions of the theory. -/
  defs : Set (FixpointDef L)

/-- Definition 2.5 (`def:modelfofdtheory`, `main.tex:208-210`): an `L`-structure `I` on `M`
is a model of an FO(FD) theory `T` iff `I` satisfies every FO sentence and every fixpoint
definition in `T`. -/
def FOFDTheory.Models {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (T : FOFDTheory L) : Prop :=
  (∀ φ ∈ T.sentences, @Sentence.Realize L M I φ) ∧
  (∀ D ∈ T.defs, D.Models I)

theorem FOFDTheory.models_iff {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (T : FOFDTheory L) :
    T.Models I ↔
      (∀ φ ∈ T.sentences, @Sentence.Realize L M I φ) ∧ (∀ D ∈ T.defs, D.Models I) :=
  Iff.rfl

/-- An FO(FD) theory `T` is satisfiable on domain `M` if there exists an `L`-structure on `M`
modeling `T`. -/
def FOFDTheory.SatisfiableOn {L : Language.{u, v}} (T : FOFDTheory L) (M : Type w) : Prop :=
  ∃ I : L.Structure M, T.Models I

theorem FOFDTheory.satisfiableOn_iff {L : Language.{u, v}} (T : FOFDTheory L) (M : Type w) :
    T.SatisfiableOn M ↔ ∃ I : L.Structure M, T.Models I :=
  Iff.rfl

/-- A language embedding `L₀ →ᴸ L` induces a reduct structure `I|_{L₀}` on the same domain. -/
@[instance_reducible]
def reductStructure {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}} {M : Type w}
    (φ : L₀ →ᴸ L) (I : L.Structure M) : L₀.Structure M :=
  @LHom.reduct L₀ L φ M I

@[simp]
theorem reductStructure_funMap {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}} {M : Type w}
    (φ : L₀ →ᴸ L) (I : L.Structure M) {n : ℕ} (f : L₀.Functions n) (xs : Fin n → M) :
    (reductStructure φ I).funMap f xs = I.funMap (φ.onFunction f) xs := by
  rfl

@[simp]
theorem reductStructure_relMap {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}} {M : Type w}
    (φ : L₀ →ᴸ L) (I : L.Structure M) {n : ℕ} (R : L₀.Relations n) (xs : Fin n → M) :
    (reductStructure φ I).RelMap R xs = I.RelMap (φ.onRelation R) xs := by
  rfl

theorem reductStructure_realize_onFormula {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}}
    {M : Type w} {α : Type*} (φ : L₀ →ᴸ L) (I : L.Structure M)
    (ψ : L₀.Formula α) (v : α → M) :
    @Formula.Realize L M I α (φ.onFormula ψ) v ↔
      @Formula.Realize L₀ M (reductStructure φ I) α ψ v := by
  let _ : L.Structure M := I
  let _ : L₀.Structure M := reductStructure φ I
  have _ : φ.IsExpansionOn M := LHom.isExpansionOn_reduct φ M
  exact φ.realize_onFormula ψ

theorem reductStructure_realize_onSentence {L₀ : Language.{u, v}} {L : Language.{u₁, v₁}}
    {M : Type w} (φ : L₀ →ᴸ L) (I : L.Structure M) (ψ : L₀.Sentence) :
    @Sentence.Realize L M I (φ.onSentence ψ) ↔
      @Sentence.Realize L₀ M (reductStructure φ I) ψ := by
  let _ : L.Structure M := I
  let _ : L₀.Structure M := reductStructure φ I
  have _ : φ.IsExpansionOn M := LHom.isExpansionOn_reduct φ M
  exact φ.realize_onSentence M ψ

/-- Definition 2.6 (Equivalence, `main.tex:212-214`): given shared base vocabulary `L₀`
embedding into `L₁` and `L₂` via `ι₁, ι₂`, two FO(FD) theories `T₁` over `L₁` and `T₂` over
`L₂` are equivalent (at universe `w`) iff on every domain `M : Type w`, every `L₁`-model of
`T₁` restricted to `L₀` extends to an `L₂`-model of `T₂` and vice versa. -/
def TheoriesEquivalent {L₀ : Language.{u, v}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂)
    (T₁ : FOFDTheory L₁) (T₂ : FOFDTheory L₂) : Prop :=
  ∀ (M : Type w),
    (∀ I₁ : L₁.Structure M, T₁.Models I₁ →
      ∃ I₂ : L₂.Structure M, T₂.Models I₂ ∧ reductStructure ι₁ I₁ = reductStructure ι₂ I₂) ∧
    (∀ I₂ : L₂.Structure M, T₂.Models I₂ →
      ∃ I₁ : L₁.Structure M, T₁.Models I₁ ∧ reductStructure ι₁ I₁ = reductStructure ι₂ I₂)

end Papers.arxiv_1007_3819
