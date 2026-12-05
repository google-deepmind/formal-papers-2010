module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Grigorieff, Pierre Valarcher,
   "Evolving MultiAlgebras unify all usual sequential computation models", arXiv:1001.2160,
   https://arxiv.org/abs/1001.2160. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic

/-!
# Evolving MultiAlgebras (EMAs): Core Framework

This module formalizes Section 2 (deterministic Evolving MultiAlgebras, multisorted signatures,
multialgebras, the partial-function override operation `⊕`, semialgebraic functionals, and runs),
Section 6 (uniformly bounded nondeterministic EMAs), and Section 7 (external nondeterministic EMAs)
of Serge Grigorieff and Pierre Valarcher, *"Evolving MultiAlgebras unify all usual sequential
computation models"* (`arXiv:1001.2160`).

## Main definitions

* `Papers.arxiv_1001_2160.Status`: the three-valued EMA status domain `{go, acc, rej}`.
* `Papers.arxiv_1001_2160.SortType`, `TypedSignature`, `DType`, `GroundTerm`, `MultiAlgebra`:
  multisorted types, signatures, typed ground terms, and partial-function multialgebras
  (Section 2.2, `def:types`, Multialgebras).
* `Papers.arxiv_1001_2160.pfunOverride`: the partial-function override `F ⊕_Z G`
  (Section 2.2, The `⊕` operation).
* `Papers.arxiv_1001_2160.SemialgebraicPresentation`, `IsSemialgebraicComponent`,
  `IsSemialgebraicOn`: semialgebraic partial functionals (`def:semialgebraic`).
* `Papers.arxiv_1001_2160.DetEMA`, `DetEMA.IsRun`: deterministic EMAs and their runs
  (`def:detEMA`, Runs of deterministic EMAs).
* `Papers.arxiv_1001_2160.BoundedNondetEMA`: uniformly bounded nondeterministic EMAs (Section 6).
* `Papers.arxiv_1001_2160.ExtNondetEMA`: external nondeterministic EMAs (Section 7).

## Main results

* `pfunOverride_dom`, `pfunOverride_apply_of_mem`, `pfunOverride_apply_of_notMem`:
  exact specification of `F ⊕_Z G`.
* `literal_condC_forces_empty`: demonstrates why condition `(c)` of `def:semialgebraic`
  implicitly quantifies over distinct pairs `(u, v) ≠ (w, z)` in `β(...)`.
* `DetEMA.run_unique`: determinism of EMA runs from a fixed initial state.
-/

public section

namespace Papers.arxiv_1001_2160

universe u u₁ u₂ v

/-- The three-valued EMA status sort `𝔖 = {go, acc, rej}` (Section 2.1 and `def:detEMA`). -/
inductive Status : Type
  | go
  | acc
  | rej
  deriving DecidableEq, Repr

instance : Inhabited Status := ⟨.go⟩

instance : Fintype Status where
  elems := {.go, .acc, .rej}
  complete x := by cases x <;> simp

/-- An `n`-sort type `(k, α, ℓ)` specifying arity `k`, argument sorts `α : Fin k → Fin n`,
and range sort `ℓ : Fin n` (Section 2.2, `def:types`). -/
@[ext]
structure SortType (n : ℕ) : Type where
  /-- Number of arguments `k ∈ ℕ`. -/
  arity : ℕ
  /-- Argument sorts `α : Fin k → Fin n`. -/
  argSort : Fin arity → Fin n
  /-- Range sort `ℓ : Fin n`. -/
  retSort : Fin n

/-- A constant (0-ary) `n`-sort type of sort `ℓ`. -/
abbrev SortType.const {n : ℕ} (ℓ : Fin n) : SortType n :=
  ⟨0, Fin.elim0, ℓ⟩

/-- A unary (1-ary) `n`-sort type `s₁ → s₂`. -/
abbrev SortType.unary {n : ℕ} (s₁ s₂ : Fin n) : SortType n :=
  ⟨1, fun _ ↦ s₁, s₂⟩

/-- A binary (2-ary) `n`-sort type `s₁ × s₂ → s₃`. -/
abbrev SortType.binary {n : ℕ} (s₁ s₂ s₃ : Fin n) : SortType n :=
  ⟨2, fun j ↦ if j.val = 0 then s₁ else s₂, s₃⟩

/-- A `D`-type is functional when its arity is at least `1` (`def:types`). -/
@[expose] def SortType.IsFunctional {n : ℕ} (τ : SortType n) : Prop :=
  1 ≤ τ.arity

/-- An `n`-sort typed signature assigning an `n`-sort type to each function symbol. -/
structure TypedSignature (n : ℕ) : Type (u + 1) where
  /-- The type of function symbols in the signature. -/
  Sym : Type u
  /-- The `n`-sort type of each symbol. -/
  typeOf : Sym → SortType n

/-- Empty `n`-sort typed signature. -/
abbrev TypedSignature.empty (n : ℕ) : TypedSignature.{0} n where
  Sym := PEmpty
  typeOf := PEmpty.elim

/-- Disjoint union of two `n`-sort typed signatures. -/
abbrev TypedSignature.sum {n : ℕ}
    (S₁ : TypedSignature.{u₁} n) (S₂ : TypedSignature.{u₂} n) :
    TypedSignature.{max u₁ u₂} n where
  Sym := ULift.{u₂} S₁.Sym ⊕ ULift.{u₁} S₂.Sym
  typeOf
    | .inl φ => S₁.typeOf φ.down
    | .inr φ => S₂.typeOf φ.down

/-- Disjoint union of two universe-homogeneous `n`-sort typed signatures. -/
abbrev TypedSignature.disjUnion {n : ℕ}
    (S₁ S₂ : TypedSignature.{u} n) : TypedSignature.{u} n where
  Sym := S₁.Sym ⊕ S₂.Sym
  typeOf
    | .inl φ => S₁.typeOf φ
    | .inr φ => S₂.typeOf φ

/-- Argument tuple type `D_{α(1)} × ⋯ × D_{α(k)}` for a sort type `τ`. -/
abbrev ArgTuple {n : ℕ} (D : Fin n → Type v) (τ : SortType n) : Type v :=
  ∀ j : Fin τ.arity, D (τ.argSort j)

/-- The canonical empty argument tuple for a 0-ary constant type. -/
@[expose] def nilArg {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} :
    ArgTuple D (SortType.const ℓ) :=
  fun j ↦ Fin.elim0 j

/-- The semantic `D`-type `(k, α, ℓ)_D` of partial functions `D_{α(1)} × ⋯ × D_{α(k)} →. D_ℓ`
(`def:types`). For `k = 0`, this is partial elements of `D_ℓ`. -/
abbrev DType {n : ℕ} (D : Fin n → Type v) (τ : SortType n) : Type v :=
  ArgTuple D τ →. D τ.retSort

/-- A family of partial functions interpreting every symbol of a typed signature `S` over `D`. -/
abbrev Assignment {n : ℕ} (D : Fin n → Type v) (S : TypedSignature.{u} n) :
    Type (max u v) :=
  ∀ φ : S.Sym, DType D (S.typeOf φ)

/-- Lift a total value of `D ℓ` to a 0-ary `DType` (partial element). -/
@[expose] def constDType {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} (x : D ℓ) :
    DType D (SortType.const ℓ) :=
  fun _ ↦ Part.some x

/-- Pointwise evaluation of a 0-ary constant `DType`. -/
theorem constDType_apply {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} (x : D ℓ)
    (a : ArgTuple D (SortType.const ℓ)) : constDType x a = Part.some x := rfl

/-- Lift a `Part (D ℓ)` to a 0-ary `DType`. -/
@[expose] def partDType {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} (x : Part (D ℓ)) :
    DType D (SortType.const ℓ) :=
  fun _ ↦ x

/-- Extract the underlying partial element of a 0-ary `DType`. -/
@[expose] def evalConstDType {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n}
    (f : DType D (SortType.const ℓ)) : Part (D ℓ) :=
  f nilArg

@[simp]
theorem evalConstDType_constDType {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} (x : D ℓ) :
    evalConstDType (constDType (D := D) x) = Part.some x := rfl

@[simp]
theorem evalConstDType_partDType {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n} (x : Part (D ℓ)) :
    evalConstDType (partDType (D := D) x) = x := rfl

theorem constDType_eq_iff {n : ℕ} {D : Fin n → Type v} {ℓ : Fin n}
    {f g : DType D (SortType.const ℓ)} :
    f = g ↔ f nilArg = g nilArg := by
  constructor
  · intro h; rw [h]
  · intro h
    funext a
    have ha : a = nilArg := funext fun j ↦ Fin.elim0 j
    rw [ha, h]

/-- Typed ground `S`-terms indexed by their range sort (`def:types`). -/
inductive GroundTerm {n : ℕ} (S : TypedSignature.{u} n) : Fin n → Type u
  | app (φ : S.Sym) (args : ∀ j : Fin (S.typeOf φ).arity, GroundTerm S ((S.typeOf φ).argSort j)) :
      GroundTerm S (S.typeOf φ).retSort

/-- An `S`-multialgebra over an `n`-multiset `D` (Section 2.2, Multialgebras). -/
@[ext]
structure MultiAlgebra {n : ℕ} (D : Fin n → Type v) (S : TypedSignature.{u} n) :
    Type (max u v) where
  /-- Interpretation of each function symbol as a partial function of matching `D`-type. -/
  interp : Assignment D S

/-- Expand a base multialgebra `A` over `S₁` by an assignment `F` over `S₂`
to a multialgebra `A(F)` over `S₁.disjUnion S₂` (`def:semialgebraic`). -/
@[expose] def MultiAlgebra.expand {n : ℕ} {D : Fin n → Type v} {S₁ S₂ : TypedSignature.{u} n}
    (A : MultiAlgebra D S₁) (F : Assignment D S₂) : MultiAlgebra D (S₁.disjUnion S₂) where
  interp
    | .inl φ => A.interp φ
    | .inr φ => F φ

theorem MultiAlgebra.expand_interp_inl {n : ℕ} {D : Fin n → Type v} {S₁ S₂ : TypedSignature.{u} n}
    (A : MultiAlgebra D S₁) (F : Assignment D S₂) (φ : S₁.Sym)
    (x : ArgTuple D ((S₁.disjUnion S₂).typeOf (Sum.inl φ))) :
    (A.expand F).interp (Sum.inl φ) x = A.interp φ x := rfl

theorem MultiAlgebra.expand_interp_inr {n : ℕ} {D : Fin n → Type v} {S₁ S₂ : TypedSignature.{u} n}
    (A : MultiAlgebra D S₁) (F : Assignment D S₂) (φ : S₂.Sym)
    (x : ArgTuple D ((S₁.disjUnion S₂).typeOf (Sum.inr φ))) :
    (A.expand F).interp (Sum.inr φ) x = F φ x := rfl

/-- Semantics `⟦t⟧_A` of a typed ground `S`-term `t` in a multialgebra `A`
(Section 2.2, Multialgebras). -/
@[expose] def GroundTerm.eval {n : ℕ} {D : Fin n → Type v} {S : TypedSignature.{u} n}
    (A : MultiAlgebra D S) : ∀ {ℓ : Fin n}, GroundTerm S ℓ → Part (D ℓ)
  | _, .app φ args =>
      ⟨∃ h : ∀ j, (GroundTerm.eval A (args j)).Dom,
          (A.interp φ (fun j ↦ (GroundTerm.eval A (args j)).get (h j))).Dom,
       fun h ↦
         (A.interp φ (fun j ↦ (GroundTerm.eval A (args j)).get ((h.elim fun hp _ ↦ hp) j))).get
           (h.elim fun _ hq ↦ hq)⟩

/-- Membership characterization for `GroundTerm.eval` on an application term. -/
theorem GroundTerm.mem_eval_app {n : ℕ} {D : Fin n → Type v} {S : TypedSignature.{u} n}
    (A : MultiAlgebra D S) (φ : S.Sym)
    (args : ∀ j : Fin (S.typeOf φ).arity, GroundTerm S ((S.typeOf φ).argSort j))
    (y : D (S.typeOf φ).retSort) :
    y ∈ GroundTerm.eval A (.app φ args) ↔
      ∃ x : ArgTuple D (S.typeOf φ),
        (∀ j, x j ∈ GroundTerm.eval A (args j)) ∧ y ∈ A.interp φ x := by
  constructor
  · rintro ⟨⟨hargs, happ⟩, rfl⟩
    refine ⟨fun j ↦ (GroundTerm.eval A (args j)).get (hargs j), ?_, ?_⟩
    · intro j; exact ⟨hargs j, rfl⟩
    · exact ⟨happ, rfl⟩
  · rintro ⟨x, hx, hy⟩
    have hargs : ∀ j, (GroundTerm.eval A (args j)).Dom := fun j ↦ (hx j).1
    have hxeq : (fun j ↦ (GroundTerm.eval A (args j)).get (hargs j)) = x := by
      funext j; exact (hx j).2
    have happ : (A.interp φ (fun j ↦ (GroundTerm.eval A (args j)).get (hargs j))).Dom := by
      rw [hxeq]; exact hy.1
    refine ⟨⟨hargs, happ⟩, ?_⟩
    change (A.interp φ (fun j ↦ (GroundTerm.eval A (args j)).get (hargs j))).get happ = y
    simpa [hxeq] using hy.2

/-- Exact value characterization when all arguments evaluate to defined values. -/
theorem GroundTerm.eval_app_of_eq_some {n : ℕ} {D : Fin n → Type v} {S : TypedSignature.{u} n}
    (A : MultiAlgebra D S) (φ : S.Sym)
    (args : ∀ j : Fin (S.typeOf φ).arity, GroundTerm S ((S.typeOf φ).argSort j))
    (x : ArgTuple D (S.typeOf φ))
    (hx : ∀ j, GroundTerm.eval A (args j) = Part.some (x j)) :
    GroundTerm.eval A (.app φ args) = A.interp φ x := by
  ext y
  rw [GroundTerm.mem_eval_app]
  constructor
  · rintro ⟨x', hx', hy⟩
    have hxeq : x' = x := by
      funext j
      have hj := hx' j
      rw [hx j, Part.mem_some_iff] at hj
      exact hj
    rwa [← hxeq]
  · intro hy
    refine ⟨x, fun j ↦ ?_, hy⟩
    rw [hx j]
    exact Part.mem_some (x j)

/-- Evaluation of a 0-ary constant application equals its interpretation. -/
theorem GroundTerm.eval_const {n : ℕ} {D : Fin n → Type v} {S : TypedSignature.{u} n}
    (A : MultiAlgebra D S) (φ : S.Sym)
    (args : ∀ j : Fin (S.typeOf φ).arity, GroundTerm S ((S.typeOf φ).argSort j))
    (h0 : (S.typeOf φ).arity = 0) :
    GroundTerm.eval A (.app φ args) =
      A.interp φ (fun j ↦ (Fin.elim0 (h0 ▸ j))) := by
  apply GroundTerm.eval_app_of_eq_some
  intro j
  exact Fin.elim0 (h0 ▸ j)

/-- Evaluation of a static symbol application in an expanded multialgebra `A.expand F`. -/
theorem GroundTerm.eval_expand_inl_of_eq_some {n : ℕ} {D : Fin n → Type v}
    {S₁ S₂ : TypedSignature.{u} n} (A : MultiAlgebra D S₁) (F : Assignment D S₂)
    (φ : S₁.Sym)
    (args : ∀ j : Fin ((S₁.disjUnion S₂).typeOf (Sum.inl φ)).arity,
      GroundTerm (S₁.disjUnion S₂) (((S₁.disjUnion S₂).typeOf (Sum.inl φ)).argSort j))
    (x : ArgTuple D (S₁.typeOf φ))
    (hx : ∀ j, GroundTerm.eval (A.expand F) (args j) = Part.some (x j)) :
    GroundTerm.eval (A.expand F) (.app (Sum.inl φ) args) = A.interp φ x :=
  GroundTerm.eval_app_of_eq_some (A.expand F) (Sum.inl φ) args x hx

/-- Evaluation of a dynamic/variable symbol application in an expanded multialgebra `A.expand F`. -/
theorem GroundTerm.eval_expand_inr_of_eq_some {n : ℕ} {D : Fin n → Type v}
    {S₁ S₂ : TypedSignature.{u} n} (A : MultiAlgebra D S₁) (F : Assignment D S₂)
    (φ : S₂.Sym)
    (args : ∀ j : Fin ((S₁.disjUnion S₂).typeOf (Sum.inr φ)).arity,
      GroundTerm (S₁.disjUnion S₂) (((S₁.disjUnion S₂).typeOf (Sum.inr φ)).argSort j))
    (x : ArgTuple D (S₂.typeOf φ))
    (hx : ∀ j, GroundTerm.eval (A.expand F) (args j) = Part.some (x j)) :
    GroundTerm.eval (A.expand F) (.app (Sum.inr φ) args) = F φ x :=
  GroundTerm.eval_app_of_eq_some (A.expand F) (Sum.inr φ) args x hx

/-- Membership characterization for a static symbol application in `A.expand F`. -/
theorem GroundTerm.mem_eval_expand_inl {n : ℕ} {D : Fin n → Type v}
    {S₁ S₂ : TypedSignature.{u} n} (A : MultiAlgebra D S₁) (F : Assignment D S₂)
    (φ : S₁.Sym)
    (args : ∀ j : Fin ((S₁.disjUnion S₂).typeOf (Sum.inl φ)).arity,
      GroundTerm (S₁.disjUnion S₂) (((S₁.disjUnion S₂).typeOf (Sum.inl φ)).argSort j))
    (y : D ((S₁.disjUnion S₂).typeOf (Sum.inl φ)).retSort) :
    y ∈ GroundTerm.eval (A.expand F) (.app (Sum.inl φ) args) ↔
      ∃ x : ArgTuple D (S₁.typeOf φ),
        (∀ j, x j ∈ GroundTerm.eval (A.expand F) (args j)) ∧ y ∈ A.interp φ x :=
  GroundTerm.mem_eval_app (A.expand F) (Sum.inl φ) args y

/-- The override operation `F ⊕_Z G` on partial functions `X →. Y`
(Section 2.2, The `⊕` operation). -/
@[expose] noncomputable def pfunOverride {X Y : Type*} (F G : X →. Y) (Z : Set X) : X →. Y :=
  fun x ↦ by classical exact if x ∈ Z then G x else F x

/-- Domain formula `Dom(F ⊕_Z G) = (Dom(F) \ Z) ∪ (Dom(G) ∩ Z)` (Section 2.2). -/
theorem pfunOverride_dom {X Y : Type*} (F G : X →. Y) (Z : Set X) :
    (pfunOverride F G Z).Dom = (F.Dom \ Z) ∪ (G.Dom ∩ Z) := by
  ext x
  classical
  by_cases hx : x ∈ Z <;> simp [pfunOverride, PFun.Dom, hx]

/-- On `x ∈ Z`, `(F ⊕_Z G)(x) = G(x)`. -/
@[simp]
theorem pfunOverride_apply_of_mem {X Y : Type*} (F G : X →. Y) {Z : Set X} {x : X}
    (hx : x ∈ Z) : pfunOverride F G Z x = G x := by
  classical
  simp [pfunOverride, hx]

/-- On `x ∉ Z`, `(F ⊕_Z G)(x) = F(x)`. -/
@[simp]
theorem pfunOverride_apply_of_notMem {X Y : Type*} (F G : X →. Y) {Z : Set X} {x : X}
    (hx : x ∉ Z) : pfunOverride F G Z x = F x := by
  classical
  simp [pfunOverride, hx]

/-- When `Z = ∅`, `F ⊕_∅ G = F` (Section 2.2, `k = 0` case). -/
@[simp]
theorem pfunOverride_empty {X Y : Type*} (F G : X →. Y) :
    pfunOverride F G ∅ = F := by
  funext x
  exact pfunOverride_apply_of_notMem F G (Set.notMem_empty x)

/-- When `Z = Set.univ`, `F ⊕_univ G = G` (Section 2.2, `k = 0` case). -/
@[simp]
theorem pfunOverride_univ {X Y : Type*} (F G : X →. Y) :
    pfunOverride F G Set.univ = G := by
  funext x
  exact pfunOverride_apply_of_mem F G (Set.mem_univ x)

/-- A well-typed equality test pair `(t, t')` of ground `S`-terms sharing the same sort. -/
structure TestPair {n : ℕ} (S : TypedSignature.{u} n) : Type u where
  /-- Common sort of the two terms. -/
  sort : Fin n
  /-- Left-hand ground term `t_i`. -/
  lhs : GroundTerm S sort
  /-- Right-hand ground term `t'_i`. -/
  rhs : GroundTerm S sort

/-- An update tuple `(u₁, ..., u_k, v)` of ground `S`-terms for a symbol of type `τ`. -/
structure UpdateEntry {n : ℕ} (S : TypedSignature.{u} n) (τ : SortType n) : Type u where
  /-- Argument ground terms `u_1, ..., u_k`. -/
  args : ∀ j : Fin τ.arity, GroundTerm S (τ.argSort j)
  /-- Value ground term `v`. -/
  val : GroundTerm S τ.retSort

/-- A presentation `(β, t_1, ..., t_q, t'_1, ..., t'_q)` of a component of an
`(S, A)`-semialgebraic functional for symbol `m` (`def:semialgebraic`). -/
structure SemialgebraicPresentation {n : ℕ} (Ssta Svar : TypedSignature.{u} n)
    (m : Svar.Sym) : Type u where
  /-- Number `q` of ground-term equality tests. -/
  numTests : ℕ
  /-- Equality test pairs `(t_i, t'_i)` for `i ∈ Fin q`. -/
  tests : Fin numTests → TestPair (Ssta.disjUnion Svar)
  /-- Finite update table `β : Bool^q → 𝔓_fin(T_{α(1)} × ⋯ × T_{α(k)} × T_ℓ)`. -/
  updates : (Fin numTests → Bool) → Finset (UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m))

section SemialgebraicSemantics

variable {n : ℕ} {D : Fin n → Type v} {Ssta Svar : TypedSignature.{u} n} {m : Svar.Sym}

/-- Condition (a) of `def:semialgebraic`: all test terms `t_i, t'_i` are defined in `A(F)`. -/
@[expose] def SemialgebraicPresentation.TestsDefined
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar) : Prop :=
  ∀ i : Fin P.numTests,
    (GroundTerm.eval (A.expand F) (P.tests i).lhs).Dom ∧
    (GroundTerm.eval (A.expand F) (P.tests i).rhs).Dom

/-- Boolean vector `(⟦t_i⟧ = ⟦t'_i⟧)_{i=1..q}` evaluated under Condition (a). -/
@[expose] noncomputable def SemialgebraicPresentation.testVec
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) : Fin P.numTests → Bool :=
  fun i ↦ by
    classical
    exact decide
      ((GroundTerm.eval (A.expand F) (P.tests i).lhs).get (h i).1 =
       (GroundTerm.eval (A.expand F) (P.tests i).rhs).get (h i).2)

/-- Componentwise value of the Boolean test vector `P.testVec A F h`. -/
theorem SemialgebraicPresentation.testVec_apply
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) (i : Fin P.numTests) :
    P.testVec A F h i =
      let _ := Classical.propDecidable
      decide ((GroundTerm.eval (A.expand F) (P.tests i).lhs).get (h i).1 =
        (GroundTerm.eval (A.expand F) (P.tests i).rhs).get (h i).2) := rfl

/-- The active finite set of update entries `β(⟦t_1⟧ = ⟦t'_1⟧, ..., ⟦t_q⟧ = ⟦t'_q⟧)`. -/
@[expose] noncomputable def SemialgebraicPresentation.activeUpdates
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) :
    Finset (UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m)) :=
  P.updates (P.testVec A F h)

/-- Active updates equal the table lookup `P.updates (P.testVec A F h)`. -/
theorem SemialgebraicPresentation.activeUpdates_eq_updates
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) :
    P.activeUpdates A F h = P.updates (P.testVec A F h) := rfl

/-- Membership in `P.activeUpdates A F h` is membership in `P.updates (P.testVec A F h)`. -/
theorem SemialgebraicPresentation.mem_activeUpdates_iff
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F)
    (e : UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m)) :
    e ∈ P.activeUpdates A F h ↔ e ∈ P.updates (P.testVec A F h) := Iff.rfl

/-- Condition (b) of `def:semialgebraic`: all argument terms `u_j` in `β(...)` are defined. -/
@[expose] def SemialgebraicPresentation.ArgsDefined
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) : Prop :=
  ∀ e ∈ P.activeUpdates A F h, ∀ j : Fin (Svar.typeOf m).arity,
    (GroundTerm.eval (A.expand F) (e.args j)).Dom

/-- Condition (c) of `def:semialgebraic` (with implicit distinctness `e₁ ≠ e₂` of pairs in `β`):
distinct update entries evaluate to distinct argument tuples. -/
@[expose] def SemialgebraicPresentation.ArgsInjective
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) (hb : P.ArgsDefined A F h) : Prop :=
  ∀ e₁ (he₁ : e₁ ∈ P.activeUpdates A F h) e₂ (he₂ : e₂ ∈ P.activeUpdates A F h),
    e₁ ≠ e₂ →
      ∃ j : Fin (Svar.typeOf m).arity,
        (GroundTerm.eval (A.expand F) (e₁.args j)).get (hb e₁ he₁ j) ≠
        (GroundTerm.eval (A.expand F) (e₂.args j)).get (hb e₂ he₂ j)

/-- Notice that omitting `e₁ ≠ e₂` in Condition (c) forces `β(...) = ∅` on every input.
This records why the paper's Condition (c) (main.tex:571-574) implicitly quantifies over
distinct entries `e₁ ≠ e₂`. -/
theorem literal_condC_forces_empty
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (h : P.TestsDefined A F) (hb : P.ArgsDefined A F h)
    (hLit : ∀ e₁ (he₁ : e₁ ∈ P.activeUpdates A F h) e₂ (he₂ : e₂ ∈ P.activeUpdates A F h),
      ∃ j : Fin (Svar.typeOf m).arity,
        (GroundTerm.eval (A.expand F) (e₁.args j)).get (hb e₁ he₁ j) ≠
        (GroundTerm.eval (A.expand F) (e₂.args j)).get (hb e₂ he₂ j)) :
    P.activeUpdates A F h = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨j, hj⟩ := hLit e he e he
  exact hj rfl

/-- Joint domain condition `(a) ∧ (b) ∧ (c)` of `def:semialgebraic`. -/
@[expose] def SemialgebraicPresentation.Defined
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar) : Prop :=
  ∃ (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha),
    P.ArgsInjective A F ha hb

/-- The evaluated argument tuple `⟦u⟧_{A(F)}` for an entry `e ∈ β(...)`. -/
@[expose] def SemialgebraicPresentation.evalArgs
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha)
    (e : UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m))
    (he : e ∈ P.activeUpdates A F ha) : ArgTuple D (Svar.typeOf m) :=
  fun j ↦ (GroundTerm.eval (A.expand F) (e.args j)).get (hb e he j)

/-- Coordinatewise projection of `P.evalArgs`. -/
theorem SemialgebraicPresentation.evalArgs_apply
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha)
    (e : UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m))
    (he : e ∈ P.activeUpdates A F ha) (j : Fin (Svar.typeOf m).arity) :
    P.evalArgs A F ha hb e he j = (GroundTerm.eval (A.expand F) (e.args j)).get (hb e he j) := rfl

/-- The finite override locus `Z` of `def:semialgebraic`. -/
@[expose] def SemialgebraicPresentation.overrideSet
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha) :
    Set (ArgTuple D (Svar.typeOf m)) :=
  { x | ∃ e, ∃ he : e ∈ P.activeUpdates A F ha, P.evalArgs A F ha hb e he = x }

/-- The partial graph function `G` of `def:semialgebraic` (well-defined by Condition (c);
note that `⟦v⟧_{A(F)}` may be undefined, in which case `x ∈ Z \ Dom(G)`). -/
@[expose] noncomputable def SemialgebraicPresentation.overrideGraph
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha) :
    DType D (Svar.typeOf m) :=
  fun x ↦ by
    classical
    exact if hx : ∃ e, ∃ he : e ∈ P.activeUpdates A F ha, P.evalArgs A F ha hb e he = x
      then GroundTerm.eval (A.expand F) hx.choose.val
      else Part.none

/-- Under Condition (c), `overrideGraph` evaluated at `evalArgs e` equals `eval (e.val)`. -/
theorem SemialgebraicPresentation.overrideGraph_evalArgs
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha)
    (hc : P.ArgsInjective A F ha hb)
    (e : UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m))
    (he : e ∈ P.activeUpdates A F ha) :
    P.overrideGraph A F ha hb (P.evalArgs A F ha hb e he) =
      GroundTerm.eval (A.expand F) e.val := by
  classical
  have hx : ∃ e', ∃ he' : e' ∈ P.activeUpdates A F ha,
      P.evalArgs A F ha hb e' he' = P.evalArgs A F ha hb e he := ⟨e, he, rfl⟩
  simp only [overrideGraph, hx, ↓reduceDIte]
  have hspec := hx.choose_spec
  have heq : hx.choose = e := by
    by_contra hne
    obtain ⟨j, hj⟩ := hc hx.choose hspec.1 e he hne
    exact hj (congrFun hspec.2 j)
  rw [heq]

/-- The partial functional presented by `P` (`def:semialgebraic`). -/
@[expose] noncomputable def SemialgebraicPresentation.eval
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) : Assignment D Svar →. DType D (Svar.typeOf m) :=
  fun F ↦
    ⟨P.Defined A F, fun h ↦
      let ha : P.TestsDefined A F := h.elim fun ha _ ↦ ha
      let hb : P.ArgsDefined A F ha := h.elim fun _ h' ↦ h'.elim fun hb _ ↦ hb
      pfunOverride (F m) (P.overrideGraph A F ha hb) (P.overrideSet A F ha hb)⟩

/-- Helper to evaluate `P.eval A F` given explicit witnesses of `(a), (b), (c)`. -/
theorem SemialgebraicPresentation.eval_eq_some
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha)
    (hc : P.ArgsInjective A F ha hb) :
    P.eval A F =
      Part.some (pfunOverride (F m) (P.overrideGraph A F ha hb) (P.overrideSet A F ha hb)) := by
  apply Part.ext'
  · simp only [Part.some_dom, iff_true]
    exact ⟨ha, hb, hc⟩
  · intro _ _
    rfl

/-- A single-component partial functional is `(S, A)`-semialgebraic on predicate `DomPred`. -/
@[expose] def IsSemialgebraicComponentOn
    (Ssta Svar : TypedSignature.{u} n) (D : Fin n → Type v) (A : MultiAlgebra D Ssta)
    (m : Svar.Sym) (DomPred : Assignment D Svar → Prop)
    (Φ : Assignment D Svar →. DType D (Svar.typeOf m)) : Prop :=
  ∃ P : SemialgebraicPresentation Ssta Svar m,
    ∀ F, DomPred F → Φ F = P.eval A F

/-- A family of presentations for all symbols in `SdynAll` embedded via `emb` into `Svar`. -/
abbrev PresentationFamily {n : ℕ}
    (Ssta Svar SdynAll : TypedSignature.{u} n)
    (emb : SdynAll.Sym → Svar.Sym)
    (_htype : ∀ m, Svar.typeOf (emb m) = SdynAll.typeOf m) : Type u :=
  ∀ m : SdynAll.Sym, SemialgebraicPresentation Ssta Svar (emb m)

/-- Evaluate a presentation family into a joint partial functional on `SdynAll`
(`def:semialgebraic`, multi-component clause lines 599-602). -/
@[expose] noncomputable def evalPresentationFamily {n : ℕ} {D : Fin n → Type v}
    {Ssta Svar SdynAll : TypedSignature.{u} n}
    (A : MultiAlgebra D Ssta)
    (emb : SdynAll.Sym → Svar.Sym)
    (htype : ∀ m, Svar.typeOf (emb m) = SdynAll.typeOf m)
    (pres : PresentationFamily Ssta Svar SdynAll emb htype) :
    Assignment D Svar →. Assignment D SdynAll :=
  fun F ↦
    ⟨∀ m : SdynAll.Sym, ((pres m).eval A F).Dom,
     fun h m ↦ htype m ▸ ((pres m).eval A F).get (h m)⟩

/-- For a 0-ary constant symbol, Condition (c) holds iff the active update set has at most one
element (every two entries are equal). -/
theorem SemialgebraicPresentation.argsInjective_of_arity_zero
    (P : SemialgebraicPresentation Ssta Svar m)
    (h0 : (Svar.typeOf m).arity = 0)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hb : P.ArgsDefined A F ha) :
    P.ArgsInjective A F ha hb ↔
      ∀ e₁ ∈ P.activeUpdates A F ha, ∀ e₂ ∈ P.activeUpdates A F ha, e₁ = e₂ := by
  constructor
  · intro hc e₁ he₁ e₂ he₂
    by_contra hne
    obtain ⟨j, _⟩ := hc e₁ he₁ e₂ he₂ hne
    exact Fin.elim0 (h0 ▸ j)
  · intro hsub e₁ he₁ e₂ he₂ hne
    exact False.elim (hne (hsub e₁ he₁ e₂ he₂))

/-- When `P.activeUpdates A F ha = ∅`, the presentation leaves `F m` unchanged. -/
theorem SemialgebraicPresentation.eval_eq_self_of_activeUpdates_empty
    (P : SemialgebraicPresentation Ssta Svar m)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F) (hempty : P.activeUpdates A F ha = ∅) :
    P.eval A F = Part.some (F m) := by
  have hb : P.ArgsDefined A F ha := by
    intro e he; simp [hempty] at he
  have hc : P.ArgsInjective A F ha hb := by
    intro e₁ he₁; simp [hempty] at he₁
  rw [P.eval_eq_some A F ha hb hc]
  have hZ : P.overrideSet A F ha hb = ∅ := by
    ext x; simp [SemialgebraicPresentation.overrideSet, hempty]
  rw [hZ, pfunOverride_empty]

/-- For a 0-ary constant `m`, when `P.activeUpdates A F ha = {e}`, `P.eval A F` updates `m` to
the constant partial element `⟦e.val⟧_{A(F)}`. -/
theorem SemialgebraicPresentation.eval_eq_const_of_activeUpdates_singleton
    (P : SemialgebraicPresentation Ssta Svar m)
    (h0 : (Svar.typeOf m).arity = 0)
    (A : MultiAlgebra D Ssta) (F : Assignment D Svar)
    (ha : P.TestsDefined A F)
    (e : UpdateEntry (Ssta.disjUnion Svar) (Svar.typeOf m))
    (hsing : P.activeUpdates A F ha = {e}) :
    P.eval A F = Part.some (fun _ ↦ GroundTerm.eval (A.expand F) e.val) := by
  have hb : P.ArgsDefined A F ha := fun _ _ j ↦ Fin.elim0 (h0 ▸ j)
  have hc : P.ArgsInjective A F ha hb := by
    rw [P.argsInjective_of_arity_zero h0 A F ha hb]
    intro e₁ he₁ e₂ he₂
    simp only [hsing, Finset.mem_singleton] at he₁ he₂
    rw [he₁, he₂]
  rw [P.eval_eq_some A F ha hb hc]
  congr 1
  funext x
  have he : e ∈ P.activeUpdates A F ha := by simp [hsing]
  have hx_eq : P.evalArgs A F ha hb e he = x := funext fun j ↦ Fin.elim0 (h0 ▸ j)
  have hxZ : x ∈ P.overrideSet A F ha hb := ⟨e, he, hx_eq⟩
  rw [pfunOverride_apply_of_mem _ _ hxZ, ← hx_eq,
    P.overrideGraph_evalArgs A F ha hb hc e he]

/-- Membership characterization for `evalPresentationFamily` with trivial type transport. -/
theorem mem_evalPresentationFamily_iff {n : ℕ} {D : Fin n → Type v}
    {Ssta Svar SdynAll : TypedSignature.{u} n}
    (A : MultiAlgebra D Ssta)
    (emb : SdynAll.Sym → Svar.Sym)
    (htype : ∀ m, Svar.typeOf (emb m) = SdynAll.typeOf m)
    (pres : PresentationFamily Ssta Svar SdynAll emb htype)
    (F : Assignment D Svar) (G : Assignment D SdynAll) :
    G ∈ evalPresentationFamily A emb htype pres F ↔
      ∀ m : SdynAll.Sym,
        ∃ h : ((pres m).eval A F).Dom,
          htype m ▸ ((pres m).eval A F).get h = G m := by
  constructor
  · rintro ⟨hdom, rfl⟩ m
    exact ⟨hdom m, rfl⟩
  · intro h
    refine ⟨fun m ↦ (h m).choose, ?_⟩
    funext m
    exact (h m).choose_spec

/-- A multi-component partial functional is `(S, A)`-semialgebraic on `DomPred`
(`def:semialgebraic`). -/
@[expose] def IsSemialgebraicOn {n : ℕ} {D : Fin n → Type v}
    {Ssta Svar SdynAll : TypedSignature.{u} n}
    (A : MultiAlgebra D Ssta)
    (emb : SdynAll.Sym → Svar.Sym)
    (htype : ∀ m, Svar.typeOf (emb m) = SdynAll.typeOf m)
    (DomPred : Assignment D Svar → Prop)
    (Φ : Assignment D Svar →. Assignment D SdynAll) : Prop :=
  ∃ pres : PresentationFamily Ssta Svar SdynAll emb htype,
    ∀ F, DomPred F → Φ F = evalPresentationFamily A emb htype pres F

end SemialgebraicSemantics

/-- Transport a partial element of the last EMA sort (`Fin.snoc dataDom (ULift Status)`)
to `Part (ULift Status)`. -/
@[expose] def castStatusPart {n : ℕ} {dataDom : Fin n → Type v}
    (x : Part (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status) (Fin.last n))) :
    Part (ULift.{v} Status) :=
  (Fin.snoc_last (α := fun _ ↦ Type v) (ULift.{v} Status) dataDom) ▸ x

/-- Transporting a `Part.some` wrapped via `Equiv.cast` recovers `Part.some`. -/
theorem eqRec_part_some_equivCast_symm {α β : Type v} (h : α = β) (x : β) :
    (h ▸ Part.some ((Equiv.cast h).symm x)) = Part.some x := by
  cases h
  rfl

/-- Extract the status value from an assignment given a distinguished status symbol. -/
@[expose] def getStatusVal {n : ℕ} {dataDom : Fin n → Type v}
    {SstaIn SdynAll : TypedSignature.{u} (n + 1)}
    (statusSym : SdynAll.Sym)
    (statusSym_type : SdynAll.typeOf statusSym = SortType.const (Fin.last n))
    (F : Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
      (SstaIn.disjUnion SdynAll)) : Part (ULift.{v} Status) :=
  castStatusPart ((statusSym_type ▸ F (Sum.inr statusSym)) nilArg)

/-- A deterministic Evolving MultiAlgebra (EMA) (Section 2.2, `def:detEMA`).
We index the `numDataSorts + 1` sorts by `Fin (numDataSorts + 1)`, with the last sort
`Fin.last numDataSorts` fixed to `Status = {go, acc, rej}`. -/
structure DetEMA : Type (max (u + 1) (v + 1)) where
  /-- Number of data sorts (total sorts `n = numDataSorts + 1 ≥ 1`). -/
  numDataSorts : ℕ
  /-- Data domain sets `D_1, ..., D_{n-1}`. -/
  dataDom : Fin numDataSorts → Type v
  /-- Nonemptiness of every data domain (`def:types`). -/
  dataNonempty : ∀ i, Nonempty (dataDom i)
  /-- Static framework signature `S_sta`. -/
  Ssta : TypedSignature.{u} (numDataSorts + 1)
  /-- Static input signature `S_sta^input`. -/
  SstaIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic input signature `S_dyn^input`. -/
  SdynIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic non-input signature `S_dyn`. -/
  Sdyn : TypedSignature.{u} (numDataSorts + 1)
  /-- Finiteness of `S_sta`. -/
  finSsta : Fintype Ssta.Sym
  /-- Finiteness of `S_sta^input`. -/
  finSstaIn : Fintype SstaIn.Sym
  /-- Finiteness of `S_dyn^input`. -/
  finSdynIn : Fintype SdynIn.Sym
  /-- Finiteness of `S_dyn`. -/
  finSdyn : Fintype Sdyn.Sym
  /-- The distinguished status constant `𝔰` in `S_dyn^input ∪ S_dyn`. -/
  statusSym : (SdynIn.disjUnion Sdyn).Sym
  /-- `𝔰` is a constant of sort `Status = D_n`. -/
  statusSym_type :
    (SdynIn.disjUnion Sdyn).typeOf statusSym = SortType.const (Fin.last numDataSorts)
  /-- Static framework multialgebra `M_sta`. -/
  Msta : MultiAlgebra
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Ssta
  /-- Initial dynamic environment `M_ini` on `S_dyn`. -/
  Mini : Assignment
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Sdyn
  /-- Transition partial functional `Φ` operating on dynamic+input assignments with `𝔰 = go`. -/
  stepFun :
    Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
      (SstaIn.disjUnion (SdynIn.disjUnion Sdyn)) →.
    Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
      (SdynIn.disjUnion Sdyn)
  /-- `Φ` is only defined when `𝔰 = go` (`def:detEMA`). -/
  stepFun_dom_status : ∀ F, (stepFun F).Dom →
    getStatusVal statusSym statusSym_type F = Part.some (ULift.up Status.go)
  /-- `Φ` is `(S, M_sta)`-semialgebraic on states with `𝔰 = go`. -/
  stepFun_semialgebraic :
    IsSemialgebraicOn Msta Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal statusSym statusSym_type F = Part.some (ULift.up Status.go))
      stepFun

/-- Full multidomain `D = (D_1, ..., D_{n-1}, Status)` of a deterministic EMA. -/
abbrev DetEMA.dom (A : DetEMA.{u, v}) : Fin (A.numDataSorts + 1) → Type v :=
  Fin.snoc (α := fun _ ↦ Type v) A.dataDom (ULift.{v} Status)

/-- Combined dynamic signature `S_dyn^input ∪ S_dyn`. -/
abbrev DetEMA.SdynAll (A : DetEMA.{u, v}) : TypedSignature.{u} (A.numDataSorts + 1) :=
  A.SdynIn.disjUnion A.Sdyn

/-- Combined non-static signature `S_sta^input ∪ S_dyn^input ∪ S_dyn`. -/
abbrev DetEMA.Svar (A : DetEMA.{u, v}) : TypedSignature.{u} (A.numDataSorts + 1) :=
  A.SstaIn.disjUnion A.SdynAll

/-- A state of a deterministic EMA `A` is an assignment to all non-static symbols
(equivalently, an expansion of `M_sta` to `S`). -/
abbrev DetEMA.State (A : DetEMA.{u, v}) : Type (max u v) :=
  Assignment A.dom A.Svar

/-- Current status value `⟦𝔰⟧_M` of an EMA state. -/
@[expose] def DetEMA.stateStatus (A : DetEMA.{u, v}) (M : A.State) : Part (ULift.{v} Status) :=
  getStatusVal A.statusSym A.statusSym_type M

/-- Combine static-input assignment and dynamic assignment into an EMA state. -/
@[expose] def DetEMA.mkState (A : DetEMA.{u, v})
    (FstaIn : Assignment A.dom A.SstaIn) (Fdyn : Assignment A.dom A.SdynAll) : A.State
  | .inl φ => FstaIn φ
  | .inr φ => Fdyn φ

/-- One deterministic transition step of an EMA `A`, preserving `S_sta^input`. -/
@[expose] def DetEMA.step (A : DetEMA.{u, v}) (M : A.State) : Part A.State :=
  (A.stepFun M).map fun Fdyn' ↦ A.mkState (fun φ ↦ M (Sum.inl φ)) Fdyn'

/-- Domain of `A.step M` equals the domain of `A.stepFun M`. -/
@[simp]
theorem DetEMA.step_dom_iff (A : DetEMA.{u, v}) (M : A.State) :
    (A.step M).Dom ↔ (A.stepFun M).Dom := Iff.rfl

/-- Characterization of `A.step M` as `Part.map` of `A.stepFun M`. -/
theorem DetEMA.step_eq_map (A : DetEMA.{u, v}) (M : A.State) :
    A.step M = (A.stepFun M).map fun Fdyn' ↦ A.mkState (fun φ ↦ M (Sum.inl φ)) Fdyn' := rfl

/-- A run `(M_t)_{t ∈ I}` of a deterministic EMA `A` (Section 2.2, Runs of deterministic EMAs). -/
structure DetEMA.IsRun (A : DetEMA.{u, v}) (I : Set ℕ)
    (M : ∀ t : ℕ, t ∈ I → A.State) : Prop where
  /-- `0 ∈ I` (`I` is a nonempty initial segment of `ℕ`). -/
  zero_mem : 0 ∈ I
  /-- Downward closure of `I`. -/
  down_closed : ∀ t, t + 1 ∈ I → t ∈ I
  /-- Initial dynamic environment matches `M_ini` on `S_dyn`. -/
  init_dyn : ∀ θ : A.Sdyn.Sym, M 0 zero_mem (Sum.inr (Sum.inr θ)) = A.Mini θ
  /-- Static input symbols remain constant throughout the run. -/
  const_staIn : ∀ t (ht : t ∈ I) (θ : A.SstaIn.Sym),
    M t ht (Sum.inl θ) = M 0 zero_mem (Sum.inl θ)
  /-- Continuation criterion: `t + 1 ∈ I ↔ ⟦𝔰⟧_{M_t} = go ∧ Φ(M_t)` is defined. -/
  step_mem_iff : ∀ t (ht : t ∈ I),
    t + 1 ∈ I ↔ A.stateStatus (M t ht) = Part.some (ULift.up Status.go) ∧ (A.stepFun (M t ht)).Dom
  /-- Transition equation on dynamic symbols for every `t + 1 ∈ I`. -/
  step_eq : ∀ t (ht1 : t + 1 ∈ I),
    (fun θ : A.SdynAll.Sym ↦ M (t + 1) ht1 (Sum.inr θ)) =
      (A.stepFun (M t (down_closed t ht1))).get
        ((step_mem_iff t (down_closed t ht1)).mp ht1).2

/-- If `⟦𝔰⟧_{M_0} ≠ go`, then the run domain is `{0}` (Section 2.2, Runs remark). -/
theorem DetEMA.IsRun.dom_eq_singleton_of_status_ne_go {A : DetEMA.{u, v}} {I : Set ℕ}
    {M : ∀ t, t ∈ I → A.State} (h : A.IsRun I M)
    (h0 : A.stateStatus (M 0 h.zero_mem) ≠ Part.some (ULift.up Status.go)) :
    I = {0} := by
  ext t
  constructor
  · intro ht
    cases t with
    | zero => rfl
    | succ k =>
      have h1 : 1 ∈ I := by
        induction k with
        | zero => exact ht
        | succ k ih => exact ih (h.down_closed (k + 1) ht)
      exact False.elim (h0 ((h.step_mem_iff 0 h.zero_mem).mp h1).1)
  · rintro rfl
    exact h.zero_mem

/-- Determinism of EMA runs: two runs with the same initial state have the exact same
domain `I` and identical states at every `t ∈ I`. -/
theorem DetEMA.run_unique {A : DetEMA.{u, v}} {I₁ I₂ : Set ℕ}
    {M₁ : ∀ t, t ∈ I₁ → A.State} {M₂ : ∀ t, t ∈ I₂ → A.State}
    (h₁ : A.IsRun I₁ M₁) (h₂ : A.IsRun I₂ M₂)
    (hinit : M₁ 0 h₁.zero_mem = M₂ 0 h₂.zero_mem) :
    I₁ = I₂ ∧ ∀ t (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂), M₁ t ht₁ = M₂ t ht₂ := by
  have hmain : ∀ t, (t ∈ I₁ ↔ t ∈ I₂) ∧ (∀ (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂), M₁ t ht₁ = M₂ t ht₂) := by
    intro t
    induction t with
    | zero =>
      exact ⟨⟨fun _ ↦ h₂.zero_mem, fun _ ↦ h₁.zero_mem⟩, fun _ _ ↦ hinit⟩
    | succ k ih =>
      have hiff : k + 1 ∈ I₁ ↔ k + 1 ∈ I₂ := by
        constructor
        · intro hk1
          have hk₁ : k ∈ I₁ := h₁.down_closed k hk1
          have hk₂ : k ∈ I₂ := ih.1.mp hk₁
          have hst := (h₁.step_mem_iff k hk₁).mp hk1
          rw [ih.2 hk₁ hk₂] at hst
          exact (h₂.step_mem_iff k hk₂).mpr hst
        · intro hk1
          have hk₂ : k ∈ I₂ := h₂.down_closed k hk1
          have hk₁ : k ∈ I₁ := ih.1.mpr hk₂
          have hst := (h₂.step_mem_iff k hk₂).mp hk1
          rw [← ih.2 hk₁ hk₂] at hst
          exact (h₁.step_mem_iff k hk₁).mpr hst
      refine ⟨hiff, fun ht₁ ht₂ ↦ ?_⟩
      funext φ
      cases φ with
      | inl ψ =>
        rw [h₁.const_staIn (k + 1) ht₁ ψ, h₂.const_staIn (k + 1) ht₂ ψ, hinit]
      | inr ψ =>
        have hk₁ := h₁.down_closed k ht₁
        have hk₂ := h₂.down_closed k ht₂
        have heq1 := congrFun (h₁.step_eq k ht₁) ψ
        have heq2 := congrFun (h₂.step_eq k ht₂) ψ
        rw [heq1, heq2]
        have hMk : M₁ k hk₁ = M₂ k hk₂ := ih.2 hk₁ hk₂
        have hstepEq :
            (A.stepFun (M₁ k hk₁)).get ((h₁.step_mem_iff k hk₁).mp ht₁).2 =
            (A.stepFun (M₂ k hk₂)).get ((h₂.step_mem_iff k hk₂).mp ht₂).2 := by
          have hmem1 := Part.get_mem ((h₁.step_mem_iff k hk₁).mp ht₁).2
          have hmem2 := Part.get_mem ((h₂.step_mem_iff k hk₂).mp ht₂).2
          have hpart : A.stepFun (M₁ k hk₁) = A.stepFun (M₂ k hk₂) := congrArg A.stepFun hMk
          exact Part.mem_unique (hpart ▸ hmem1) hmem2
        exact congrFun hstepEq ψ
  refine ⟨Set.ext fun t ↦ (hmain t).1, fun t ht₁ ht₂ ↦ (hmain t).2 ht₁ ht₂⟩

/-- A uniformly bounded nondeterministic EMA (Section 6): same structure as a deterministic EMA,
except the single semialgebraic functional `Φ` is replaced by finitely many semialgebraic
functionals `Φ_1, ..., Φ_m`. -/
structure BoundedNondetEMA : Type (max (u + 1) (v + 1)) where
  /-- Number of data sorts. -/
  numDataSorts : ℕ
  /-- Data domain sets `D_1, ..., D_{n-1}`. -/
  dataDom : Fin numDataSorts → Type v
  /-- Nonemptiness of every data domain. -/
  dataNonempty : ∀ i, Nonempty (dataDom i)
  /-- Static framework signature `S_sta`. -/
  Ssta : TypedSignature.{u} (numDataSorts + 1)
  /-- Static input signature `S_sta^input`. -/
  SstaIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic input signature `S_dyn^input`. -/
  SdynIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic non-input signature `S_dyn`. -/
  Sdyn : TypedSignature.{u} (numDataSorts + 1)
  /-- Finiteness of `S_sta`. -/
  finSsta : Fintype Ssta.Sym
  /-- Finiteness of `S_sta^input`. -/
  finSstaIn : Fintype SstaIn.Sym
  /-- Finiteness of `S_dyn^input`. -/
  finSdynIn : Fintype SdynIn.Sym
  /-- Finiteness of `S_dyn`. -/
  finSdyn : Fintype Sdyn.Sym
  /-- The distinguished status constant `𝔰`. -/
  statusSym : (SdynIn.disjUnion Sdyn).Sym
  /-- `𝔰` is a constant of sort `Status`. -/
  statusSym_type :
    (SdynIn.disjUnion Sdyn).typeOf statusSym = SortType.const (Fin.last numDataSorts)
  /-- Static framework multialgebra `M_sta`. -/
  Msta : MultiAlgebra
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Ssta
  /-- Initial dynamic environment `M_ini` on `S_dyn`. -/
  Mini : Assignment
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Sdyn
  /-- Finite list of transition functionals `Φ_1, ..., Φ_m` (uniformly bounded branching). -/
  stepFuns :
    List (Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
            (SstaIn.disjUnion (SdynIn.disjUnion Sdyn)) →.
          Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
            (SdynIn.disjUnion Sdyn))
  /-- Each functional is only defined when `𝔰 = go`. -/
  stepFuns_dom_status : ∀ Φ ∈ stepFuns, ∀ F, (Φ F).Dom →
    getStatusVal statusSym statusSym_type F = Part.some (ULift.up Status.go)
  /-- Each functional is `(S, M_sta)`-semialgebraic on states with `𝔰 = go`. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn Msta Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal statusSym statusSym_type F = Part.some (ULift.up Status.go))
      Φ

/-- Full multidomain of a bounded nondeterministic EMA. -/
@[expose] def BoundedNondetEMA.dom (A : BoundedNondetEMA.{u, v}) :
    Fin (A.numDataSorts + 1) → Type v :=
  Fin.snoc (α := fun _ ↦ Type v) A.dataDom (ULift.{v} Status)

/-- State type of a bounded nondeterministic EMA. -/
abbrev BoundedNondetEMA.State (A : BoundedNondetEMA.{u, v}) : Type (max u v) :=
  Assignment A.dom (A.SstaIn.disjUnion (A.SdynIn.disjUnion A.Sdyn))

/-- One-step nondeterministic transition relation of a bounded nondeterministic EMA. -/
@[expose] def BoundedNondetEMA.Step (A : BoundedNondetEMA.{u, v})
    (M M' : A.State) : Prop :=
  (∀ φ, M' (Sum.inl φ) = M (Sum.inl φ)) ∧
  ∃ Φ ∈ A.stepFuns, (fun φ ↦ M' (Sum.inr φ)) ∈ Φ M

/-- Characterization of one-step transitions in a bounded nondeterministic EMA. -/
theorem BoundedNondetEMA.step_iff (A : BoundedNondetEMA.{u, v}) (M M' : A.State) :
    A.Step M M' ↔
      (∀ φ, M' (Sum.inl φ) = M (Sum.inl φ)) ∧
      ∃ Φ ∈ A.stepFuns, (fun φ ↦ M' (Sum.inr φ)) ∈ Φ M := Iff.rfl

/-- An external nondeterministic EMA (Section 7): enriched with a fifth external dynamic
signature `S_ext` whose interpretation is supplied externally at every step, together with
finitely many semialgebraic functionals `Φ_1, ..., Φ_m`. -/
structure ExtNondetEMA : Type (max (u + 1) (v + 1)) where
  /-- Number of data sorts (total sorts `numDataSorts + 1`). -/
  numDataSorts : ℕ
  /-- Data domain sets. -/
  dataDom : Fin numDataSorts → Type v
  /-- Nonemptiness of every data domain. -/
  dataNonempty : ∀ i, Nonempty (dataDom i)
  /-- Static framework signature `S_sta`. -/
  Ssta : TypedSignature.{u} (numDataSorts + 1)
  /-- Static input signature `S_sta^input`. -/
  SstaIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic input signature `S_dyn^input`. -/
  SdynIn : TypedSignature.{u} (numDataSorts + 1)
  /-- Dynamic non-input signature `S_dyn`. -/
  Sdyn : TypedSignature.{u} (numDataSorts + 1)
  /-- External dynamic signature `S_ext` (e.g. `Choose : ℕ`). -/
  Sext : TypedSignature.{u} (numDataSorts + 1)
  /-- Finiteness of `S_sta`. -/
  finSsta : Fintype Ssta.Sym
  /-- Finiteness of `S_sta^input`. -/
  finSstaIn : Fintype SstaIn.Sym
  /-- Finiteness of `S_dyn^input`. -/
  finSdynIn : Fintype SdynIn.Sym
  /-- Finiteness of `S_dyn`. -/
  finSdyn : Fintype Sdyn.Sym
  /-- Finiteness of `S_ext`. -/
  finSext : Fintype Sext.Sym
  /-- Static framework multialgebra `M_sta`. -/
  Msta : MultiAlgebra
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Ssta
  /-- Initial dynamic environment `M_ini` on `S_dyn`. -/
  Mini : Assignment
    (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status)) Sdyn
  /-- Finite family of semialgebraic functionals on
  `(S_sta^input, S_dyn^input ∪ S_dyn, S_ext)`. -/
  stepFuns :
    List (Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
            (SstaIn.disjUnion ((SdynIn.disjUnion Sdyn).disjUnion Sext)) →.
          Assignment (Fin.snoc (α := fun _ ↦ Type v) dataDom (ULift.{v} Status))
            (SdynIn.disjUnion Sdyn))
  /-- Every functional in `stepFuns` is `(S, M_sta)`-semialgebraic. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn Msta (fun φ ↦ Sum.inr (Sum.inl φ)) (fun _ ↦ rfl) (fun _ ↦ True) Φ

/-- Full multidomain of an external nondeterministic EMA. -/
@[expose] def ExtNondetEMA.dom (A : ExtNondetEMA.{u, v}) :
    Fin (A.numDataSorts + 1) → Type v :=
  Fin.snoc (α := fun _ ↦ Type v) A.dataDom (ULift.{v} Status)

/-- Combined dynamic signature `S_dyn^input ∪ S_dyn` of an external nondeterministic EMA. -/
abbrev ExtNondetEMA.SdynAll (A : ExtNondetEMA.{u, v}) :
    TypedSignature.{u} (A.numDataSorts + 1) :=
  A.SdynIn.disjUnion A.Sdyn

/-- Combined non-static signature including external symbols `S_ext`. -/
abbrev ExtNondetEMA.Svar (A : ExtNondetEMA.{u, v}) :
    TypedSignature.{u} (A.numDataSorts + 1) :=
  A.SstaIn.disjUnion (A.SdynAll.disjUnion A.Sext)

/-- Internal state (static input + dynamic symbols) of an external nondeterministic EMA. -/
abbrev ExtNondetEMA.IntState (A : ExtNondetEMA.{u, v}) : Type (max u v) :=
  Assignment A.dom (A.SstaIn.disjUnion A.SdynAll)

/-- Combine an internal state with an external assignment `E : Assignment A.dom A.Sext`. -/
@[expose] def ExtNondetEMA.withExt (A : ExtNondetEMA.{u, v})
    (M : A.IntState) (E : Assignment A.dom A.Sext) : Assignment A.dom A.Svar
  | .inl φ => M (Sum.inl φ)
  | .inr (.inl φ) => M (Sum.inr φ)
  | .inr (.inr φ) => E φ

/-- One-step transition relation of an external nondeterministic EMA: choose an external
assignment `E` and one of the functionals `Φ ∈ A.stepFuns`. -/
@[expose] def ExtNondetEMA.Step (A : ExtNondetEMA.{u, v}) (M M' : A.IntState) : Prop :=
  (∀ φ, M' (Sum.inl φ) = M (Sum.inl φ)) ∧
  ∃ E : Assignment A.dom A.Sext, ∃ Φ ∈ A.stepFuns,
    (fun φ ↦ M' (Sum.inr φ)) ∈ Φ (A.withExt M E)

/-- Characterization of one-step transitions in an external nondeterministic EMA. -/
theorem ExtNondetEMA.step_iff (A : ExtNondetEMA.{u, v}) (M M' : A.IntState) :
    A.Step M M' ↔
      (∀ φ, M' (Sum.inl φ) = M (Sum.inl φ)) ∧
      ∃ E : Assignment A.dom A.Sext, ∃ Φ ∈ A.stepFuns,
        (fun φ ↦ M' (Sum.inr φ)) ∈ Φ (A.withExt M E) := Iff.rfl

end Papers.arxiv_1001_2160
