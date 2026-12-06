module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaustuv Chaudhuri, "Classical and
   Intuitionistic Subexponential Logics are Equally Expressive", arXiv:1006.3134v1,
   https://arxiv.org/abs/1006.3134. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Logic.Equiv.Basic

/-!
# Proof-Relevant Context Combinators for Focused Subexponential Calculi

This module provides proof-relevant list permutations (`PermT`), occurrence membership (`MemT`),
occurrence extraction (`Select`), unrestricted context predicates (`AllUnr`), and
restricted-context splittings (`CtxSplit`) for the formalization of Kaustuv Chaudhuri,
*"Classical and Intuitionistic Subexponential Logics are Equally Expressive"* (`arXiv:1006.3134v1`).

Tracking explicit formula occurrences (rather than unindexed multisets) is essential for exact
derivation-level bijections (`Equiv`) in focal adequacy, because distinct classical formulas
(such as `⊥` on the left and `1` on the right) map to identical intuitionistic formulas (`1 ⊸ k`)
on the left of encoded sequents.

## Main definitions

- `PermT`: explicit sequence of adjacent transpositions witnessing a list permutation.
- `MemT`: proof-relevant membership identifying a specific occurrence in a context list.
- `Select`: proof-relevant extraction of a specific occurrence and the remaining context list.
- `AllUnr`: predicate asserting that all zoned formulas lie in unrestricted zones (`main.tex:473`).
- `CtxSplit`: proof-relevant splitting duplicating unrestricted entries and routing restricted
  entries to either branch (`main.tex:487-493`, `807-813`).
-/

public section

namespace Papers.arxiv_1006_3134

universe u v u' v'

/-! ### Tracked list permutations (`PermT`) -/

/-- Proof-relevant list permutation witnessing an explicit sequence of adjacent swaps. -/
public inductive PermT {α : Type u} : List α → List α → Type u
  | nil : PermT [] []
  | cons (x : α) {l₁ l₂ : List α} : PermT l₁ l₂ → PermT (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : PermT (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : PermT l₁ l₂ → PermT l₂ l₃ → PermT l₁ l₃

namespace PermT

variable {α : Type u} {β : Type v}

/-- Reflexive tracked permutation. -/
@[expose] public def refl : (l : List α) → PermT l l
  | [] => .nil
  | x :: l => .cons x (refl l)

/-- Inverse of a tracked permutation. -/
@[expose] public def symm {l₁ l₂ : List α} : PermT l₁ l₂ → PermT l₂ l₁
  | .nil => .nil
  | .cons x p => .cons x p.symm
  | .swap x y l => .swap y x l
  | .trans p₁ p₂ => .trans p₂.symm p₁.symm

@[simp]
public theorem symm_symm {l₁ l₂ : List α} (p : PermT l₁ l₂) : p.symm.symm = p := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [symm, ih]
  | swap x y l => rfl
  | trans _ _ ih₁ ih₂ => simp only [symm, ih₁, ih₂]

@[simp]
public theorem symm_refl (l : List α) : (refl l).symm = refl l := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp only [refl, symm, ih]

/-- Forget the explicit witness to obtain a Mathlib `List.Perm`. -/
public theorem toPerm {l₁ l₂ : List α} (p : PermT l₁ l₂) : l₁.Perm l₂ := by
  induction p with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.cons x
  | swap x y l => exact List.Perm.swap x y l
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Membership is invariant under `PermT`. -/
public theorem mem_iff {l₁ l₂ : List α} (p : PermT l₁ l₂) {x : α} : x ∈ l₁ ↔ x ∈ l₂ :=
  p.toPerm.mem_iff

/-- Length is invariant under `PermT`. -/
public theorem length_eq {l₁ l₂ : List α} (p : PermT l₁ l₂) : l₁.length = l₂.length :=
  p.toPerm.length_eq

/-- Prepend a fixed prefix `l` to a tracked permutation. -/
@[expose] public def appendLeft : (l : List α) → {l₁ l₂ : List α} → PermT l₁ l₂ →
    PermT (l ++ l₁) (l ++ l₂)
  | [], _, _, p => p
  | x :: l, _, _, p => .cons x (appendLeft l p)

/-- Append a fixed suffix `r` to a tracked permutation. -/
@[expose] public def appendRight {l₁ l₂ : List α} : PermT l₁ l₂ → (r : List α) →
    PermT (l₁ ++ r) (l₂ ++ r)
  | .nil, r => refl r
  | .cons x p, r => .cons x (p.appendRight r)
  | .swap x y l, r => .swap x y (l ++ r)
  | .trans p₁ p₂, r => .trans (p₁.appendRight r) (p₂.appendRight r)

/-- Combine two tracked permutations on concatenated lists. -/
@[expose] public def append {l₁ l₂ r₁ r₂ : List α} (p : PermT l₁ l₂) (q : PermT r₁ r₂) :
    PermT (l₁ ++ r₁) (l₂ ++ r₂) :=
  .trans (p.appendRight r₁) (appendLeft l₂ q)

/-- Move an element `x` from `l₁ ++ x :: l₂` to the head `x :: (l₁ ++ l₂)`. -/
@[expose] public def consMiddle (x : α) :
    (l₁ l₂ : List α) → PermT (l₁ ++ x :: l₂) (x :: (l₁ ++ l₂))
  | [], l₂ => refl (x :: l₂)
  | y :: l₁, l₂ => .trans (.cons y (consMiddle x l₁ l₂)) (.swap x y (l₁ ++ l₂))

/-- Move a singleton `[x]` from the end `l ++ [x]` to the head `x :: l`. -/
@[expose] public def appendSingleton (x : α) (l : List α) : PermT (l ++ [x]) (x :: l) :=
  by simpa only [List.append_nil] using consMiddle x l []

/-- Move an element `x` from `l₁ ++ x :: l₂` to the end `(l₁ ++ l₂) ++ [x]`. -/
@[expose] public def middleToEnd (x : α) (l₁ l₂ : List α) :
    PermT (l₁ ++ x :: l₂) ((l₁ ++ l₂) ++ [x]) :=
  .trans (consMiddle x l₁ l₂) (appendSingleton x (l₁ ++ l₂)).symm

/-- Move `l₁ ++ [x] ++ l₂` to `(l₁ ++ l₂) ++ [x]`. -/
@[expose] public def middleSingletonToEnd (x : α) (l₁ l₂ : List α) :
    PermT (l₁ ++ [x] ++ l₂) ((l₁ ++ l₂) ++ [x]) := by
  simpa only [List.append_assoc, List.singleton_append] using middleToEnd x l₁ l₂

/-- Commute two appended lists. -/
@[expose] public def appendComm : (l₁ l₂ : List α) → PermT (l₁ ++ l₂) (l₂ ++ l₁)
  | [], l₂ => by simpa only [List.nil_append, List.append_nil] using refl l₂
  | x :: l₁, l₂ =>
      .trans (.cons x (appendComm l₁ l₂)) (consMiddle x l₂ l₁).symm

/-- Map a function over a tracked permutation. -/
@[expose] public def map (f : α → β) {l₁ l₂ : List α} : PermT l₁ l₂ → PermT (l₁.map f) (l₂.map f)
  | .nil => .nil
  | .cons x p => .cons (f x) (p.map f)
  | .swap x y l => .swap (f x) (f y) (l.map f)
  | .trans p₁ p₂ => .trans (p₁.map f) (p₂.map f)

end PermT

/-! ### Proof-relevant membership (`MemT`) -/

/-- Proof-relevant list membership identifying a specific occurrence of `x` in `l`. -/
public inductive MemT {α : Type u} (x : α) : List α → Type u
  | here (l : List α) : MemT x (x :: l)
  | there (y : α) {l : List α} : MemT x l → MemT x (y :: l)

namespace MemT

variable {α : Type u} {β : Type v}

/-- Forget the occurrence index to obtain `x ∈ l`. -/
public theorem mem {x : α} {l : List α} (m : MemT x l) : x ∈ l := by
  induction m with
  | here _ => exact List.mem_cons_self
  | there y _ ih => exact List.mem_cons_of_mem y ih

/-- Transport an occurrence forward along a tracked permutation. -/
@[expose] public def permFwd {x : α} {l₁ l₂ : List α} : PermT l₁ l₂ → MemT x l₁ → MemT x l₂
  | .nil, m => nomatch m
  | .cons _ _, .here _ => .here _
  | .cons y p, .there _ m => .there y (permFwd p m)
  | .swap a _ l, .here _ => .there a (.here l)
  | .swap _ b l, .there _ (.here _) => .here (b :: l)
  | .swap a b _, .there _ (.there _ m) => .there a (.there b m)
  | .trans p₁ p₂, m => permFwd p₂ (permFwd p₁ m)

@[simp]
public theorem permFwd_symm {x : α} {l₁ l₂ : List α} (p : PermT l₁ l₂) (m : MemT x l₁) :
    permFwd p.symm (permFwd p m) = m := by
  induction p with
  | nil => exact nomatch m
  | cons y p ih =>
      cases m with
      | here => rfl
      | there _ m' => simp only [PermT.symm, permFwd, ih]
  | swap a b l =>
      cases m with
      | here => rfl
      | there _ m' =>
          cases m' with
          | here => rfl
          | there _ _ => rfl
  | trans p₁ p₂ ih₁ ih₂ =>
      simp only [PermT.symm, permFwd, ih₂, ih₁]

/-- Equivalence of occurrences across a tracked permutation. -/
@[expose] public def permEquiv {x : α} {l₁ l₂ : List α} (p : PermT l₁ l₂) :
    MemT x l₁ ≃ MemT x l₂ where
  toFun := permFwd p
  invFun := permFwd p.symm
  left_inv := permFwd_symm p
  right_inv m := by simpa only [PermT.symm_symm] using permFwd_symm p.symm m

/-- Split an occurrence in `l₁ ++ l₂` into an occurrence in `l₁` or in `l₂`. -/
@[expose] public def appendFwd {x : α} :
    (l₁ l₂ : List α) → MemT x (l₁ ++ l₂) → MemT x l₁ ⊕ MemT x l₂
  | [], _, m => Sum.inr m
  | _ :: _, _, .here _ => Sum.inl (.here _)
  | y :: l₁, l₂, .there _ m =>
      match appendFwd l₁ l₂ m with
      | Sum.inl m₁ => Sum.inl (.there y m₁)
      | Sum.inr m₂ => Sum.inr m₂

/-- Reassemble an occurrence in `l₁ ++ l₂` from an occurrence in `l₁` or `l₂`. -/
@[expose] public def appendBwd {x : α} :
    (l₁ l₂ : List α) → MemT x l₁ ⊕ MemT x l₂ → MemT x (l₁ ++ l₂)
  | [], _, Sum.inl m => nomatch m
  | [], _, Sum.inr m => m
  | _ :: l₁, l₂, Sum.inl (.here _) => .here (l₁ ++ l₂)
  | y :: l₁, l₂, Sum.inl (.there _ m₁) => .there y (appendBwd l₁ l₂ (Sum.inl m₁))
  | y :: l₁, l₂, Sum.inr m₂ => .there y (appendBwd l₁ l₂ (Sum.inr m₂))

/-- Left inverse for `MemT.appendFwd`. -/
public theorem appendBwd_appendFwd {x : α} :
    ∀ (l₁ l₂ : List α) (m : MemT x (l₁ ++ l₂)), appendBwd l₁ l₂ (appendFwd l₁ l₂ m) = m
  | [], _, _ => rfl
  | _ :: _, _, .here _ => rfl
  | y :: l₁, l₂, .there _ m => by
      simp only [appendFwd]
      have ih := appendBwd_appendFwd l₁ l₂ m
      cases hq : appendFwd l₁ l₂ m with
      | inl m₁ => rw [hq] at ih; exact congrArg (MemT.there y) ih
      | inr m₂ => rw [hq] at ih; exact congrArg (MemT.there y) ih

/-- Right inverse for `MemT.appendFwd`. -/
public theorem appendFwd_appendBwd {x : α} :
    ∀ (l₁ l₂ : List α) (s : MemT x l₁ ⊕ MemT x l₂), appendFwd l₁ l₂ (appendBwd l₁ l₂ s) = s
  | [], _, Sum.inl m => nomatch m
  | [], _, Sum.inr _ => rfl
  | _ :: _, _, Sum.inl (.here _) => rfl
  | y :: l₁, l₂, Sum.inl (.there _ m₁) => by
      simp only [appendBwd, appendFwd, appendFwd_appendBwd l₁ l₂ (Sum.inl m₁)]
  | y :: l₁, l₂, Sum.inr m₂ => by
      simp only [appendBwd, appendFwd, appendFwd_appendBwd l₁ l₂ (Sum.inr m₂)]

/-- Step equation for `MemT.appendBwd` on `Sum.inl (.there ...)`. -/
public theorem appendBwd_cons_inl_there {x : α} (y : α) (l₁ l₂ : List α) (m : MemT x l₁) :
    appendBwd (y :: l₁) l₂ (Sum.inl (.there y m)) = .there y (appendBwd l₁ l₂ (Sum.inl m)) := rfl

/-- Step equation for `MemT.appendBwd` on `Sum.inr`. -/
public theorem appendBwd_cons_inr {x : α} (y : α) (l₁ l₂ : List α) (m : MemT x l₂) :
    appendBwd (y :: l₁) l₂ (Sum.inr m) = .there y (appendBwd l₁ l₂ (Sum.inr m)) := rfl

/-- Occurrence in `l₁ ++ l₂` splits bijectively into an occurrence in `l₁` or `l₂`. -/
@[expose] public def appendEquiv (x : α) (l₁ l₂ : List α) :
    MemT x (l₁ ++ l₂) ≃ MemT x l₁ ⊕ MemT x l₂ where
  toFun := appendFwd l₁ l₂
  invFun := appendBwd l₁ l₂
  left_inv := appendBwd_appendFwd l₁ l₂
  right_inv := appendFwd_appendBwd l₁ l₂

/-- Map an occurrence along `f`. -/
@[expose] public def map (f : α → β) {x : α} {l : List α} : MemT x l → MemT (f x) (l.map f)
  | .here l => .here (l.map f)
  | .there y m => .there (f y) (m.map f)

/-- Pull back an occurrence from `l.map f` to a sigma-bundled occurrence in `l`. -/
@[expose] public def mapSigmaFwd (f : α → β) :
    (l : List α) → {y : β} → MemT y (l.map f) → (Σ x : α, MemT x l)
  | [], _, m => nomatch m
  | a :: l, _, .here _ => ⟨a, .here l⟩
  | a :: l, _, .there _ m =>
      let r := mapSigmaFwd f l m
      ⟨r.1, .there a r.2⟩

/-- Push forward a sigma-bundled occurrence from `l` to `l.map f`. -/
@[expose] public def mapSigmaBwd (f : α → β) (l : List α) (p : Σ x : α, MemT x l) :
    Σ y : β, MemT y (l.map f) :=
  ⟨f p.1, p.2.map f⟩

/-- Left inverse for `MemT.mapSigmaFwd`. -/
public theorem mapSigmaBwd_fwd (f : α → β) :
    ∀ (l : List α) {y : β} (m : MemT y (l.map f)),
      mapSigmaBwd f l (mapSigmaFwd f l m) = ⟨y, m⟩
  | [], _, m => nomatch m
  | _ :: _, _, .here _ => rfl
  | a :: l, y, .there _ m => by
      have ih := mapSigmaBwd_fwd f l m
      rw [mapSigmaFwd]
      dsimp only [mapSigmaBwd, map] at ih ⊢
      rcases hq : mapSigmaFwd f l m with ⟨x, mx⟩
      rw [hq] at ih
      cases ih
      rfl

/-- Right inverse for `MemT.mapSigmaFwd`. -/
public theorem mapSigmaFwd_bwd (f : α → β) :
    ∀ (l : List α) {x : α} (m : MemT x l),
      mapSigmaFwd f l (m.map f) = ⟨x, m⟩
  | [], _, m => nomatch m
  | _ :: _, _, .here _ => rfl
  | a :: l, x, .there _ m => by
      have ih := mapSigmaFwd_bwd f l m
      rw [map, mapSigmaFwd, ih]

/-- Every occurrence in `l.map f` corresponds bijectively to an occurrence in `l` (without
requiring `f` to be injective). -/
@[expose] public def mapSigmaEquiv (f : α → β) (l : List α) :
    (Σ y : β, MemT y (l.map f)) ≃ (Σ x : α, MemT x l) where
  toFun p := mapSigmaFwd f l p.2
  invFun := mapSigmaBwd f l
  left_inv p := mapSigmaBwd_fwd f l p.2
  right_inv p := mapSigmaFwd_bwd f l p.2

/-- The source element matched by `mapSigmaEquiv` maps to the target element under `f`. -/
public theorem mapSigmaEquiv_fst (f : α → β) :
    ∀ (l : List α) (p : Σ y : β, MemT y (l.map f)), f (mapSigmaEquiv f l p).1 = p.1
  | [], ⟨_, m⟩ => nomatch m
  | _ :: _, ⟨_, .here _⟩ => rfl
  | _ :: l, ⟨y, .there _ m⟩ => mapSigmaEquiv_fst f l ⟨y, m⟩

end MemT

/-! ### Proof-relevant element extraction (`Select`) -/

/-- Proof-relevant extraction of a single occurrence `x` from `l`, leaving `l'`. -/
public inductive Select {α : Type u} (x : α) : List α → List α → Type u
  | here (l : List α) : Select x (x :: l) l
  | there (y : α) {l l' : List α} : Select x l l' → Select x (y :: l) (y :: l')

namespace Select

variable {α : Type u} {β : Type v}

/-- Extracting `x` yields a `List.Perm` witness `l.Perm (x :: l')`. -/
public theorem toPerm {x : α} {l l' : List α} (s : Select x l l') : l.Perm (x :: l') := by
  induction s with
  | here _ => exact List.Perm.refl _
  | there y _ ih => exact (ih.cons y).trans (List.Perm.swap x y _)

/-- Extracted element belongs to `l`. -/
public theorem mem {x : α} {l l' : List α} (s : Select x l l') : x ∈ l :=
  s.toPerm.mem_iff.mpr List.mem_cons_self

/-- Remaining elements belong to `l`. -/
public theorem mem_of_rest {x y : α} {l l' : List α} (s : Select x l l') (hy : y ∈ l') : y ∈ l :=
  s.toPerm.mem_iff.mpr (List.mem_cons_of_mem x hy)

/-- Forward result of transporting `Select x l₁ l₁'` across `PermT l₁ l₂`, carrying the induced
tracked permutation on the remainder lists. -/
public structure PermRes {α : Type u} (x : α) (l₁' l₂ : List α) : Type u where
  /-- The remainder list after selection from `l₂`. -/
  rest : List α
  /-- The transported selection from `l₂`. -/
  sel : Select x l₂ rest
  /-- The tracked permutation between old and new remainder lists. -/
  perm : PermT l₁' rest

/-- Transport a selection forward along a tracked permutation. -/
@[expose] public def permFwd {x : α} {l₁ l₂ l₁' : List α} :
    PermT l₁ l₂ → Select x l₁ l₁' → PermRes x l₁' l₂
  | .nil, s => nomatch s
  | .cons _ p, .here _ => ⟨_, .here _, p⟩
  | .cons y p, .there _ s' =>
      let r := permFwd p s'
      ⟨y :: r.rest, .there y r.sel, .cons y r.perm⟩
  | .swap a _ l, .here _ => ⟨a :: l, .there a (.here l), PermT.refl (a :: l)⟩
  | .swap _ b l, .there _ (.here _) => ⟨b :: l, .here (b :: l), PermT.refl (b :: l)⟩
  | .swap a b _, .there _ (.there _ s') =>
      ⟨a :: b :: _, .there a (.there b s'), .swap a b _⟩
  | .trans p₁ p₂, s =>
      let r₁ := permFwd p₁ s
      let r₂ := permFwd p₂ r₁.sel
      ⟨r₂.rest, r₂.sel, .trans r₁.perm r₂.perm⟩

/-- Sigma-level round-trip identity for `permFwd` along `p` then `p.symm`. -/
public theorem permFwd_symm_sigma {x : α} {l₁ l₂ l₁' : List α} (p : PermT l₁ l₂)
    (s : Select x l₁ l₁') :
    let r₁ := permFwd p s
    let r₂ := permFwd p.symm r₁.sel
    (⟨r₂.rest, r₂.sel⟩ : Σ l', Select x l₁ l') = ⟨l₁', s⟩ := by
  induction p generalizing l₁' with
  | nil => exact nomatch s
  | cons y p ih =>
      cases s with
      | here _ => rfl
      | there _ s' =>
          have h := ih s'
          dsimp only [PermT.symm] at h ⊢
          rw [permFwd]
          dsimp only
          rw [permFwd]
          dsimp only
          rcases hq : permFwd p.symm (permFwd p s').sel with ⟨rest, sel, perm⟩
          rw [hq] at h
          dsimp only at h ⊢
          cases h
          rfl
  | swap a b l =>
      cases s with
      | here => rfl
      | there _ s' =>
          cases s' with
          | here => rfl
          | there _ _ => rfl
  | trans p₁ p₂ ih₁ ih₂ =>
      have h₂ := ih₂ (permFwd p₁ s).sel
      have h₁ := ih₁ s
      dsimp only [PermT.symm, permFwd] at h₂ h₁ ⊢
      rcases hq₁ : permFwd p₁ s with ⟨r1, s1, pr1⟩
      rw [hq₁] at h₂ h₁
      dsimp only at h₂ h₁ ⊢
      rcases hq₂ : permFwd p₂.symm (permFwd p₂ s1).sel with ⟨r2, s2, pr2⟩
      rw [hq₂] at h₂
      dsimp only at h₂ ⊢
      cases h₂
      exact h₁

/-- Bundled round-trip identity for `Select.permFwd` along `p` then `p.symm`, including the
induced remainder permutation. -/
public theorem permFwd_symm_bundle {x : α} {l₁ l₂ l₁' : List α} (p : PermT l₁ l₂)
    (s : Select x l₁ l₁') :
    let r₁ := permFwd p s
    let r₂ := permFwd p.symm r₁.sel
    (⟨r₂.rest, r₂.sel, r₂.perm⟩ : Σ r, Select x l₁ r × PermT r₁.rest r) =
      ⟨l₁', s, r₁.perm.symm⟩ := by
  induction p generalizing l₁' with
  | nil => exact nomatch s
  | cons y p ih =>
      cases s with
      | here _ => rfl
      | there _ s' =>
          have h := ih s'
          dsimp only [PermT.symm] at h ⊢
          rw [permFwd]; dsimp only; rw [permFwd]; dsimp only
          rcases hq : permFwd p.symm (permFwd p s').sel with ⟨rest, sel, perm⟩
          rw [hq] at h; dsimp only at h ⊢; cases h; rfl
  | swap a b l =>
      have mkEq : ∀ {l₀ r' r₀ : List α} {s₀ : Select x l₀ r₀} {q₁ q₂ : PermT r' r₀},
          q₁ = q₂ → (⟨r₀, s₀, q₁⟩ : Σ r, Select x l₀ r × PermT r' r) = ⟨r₀, s₀, q₂⟩ := by
        intro _ _ _ _ _ _ hq; subst hq; rfl
      cases s with
      | here => exact mkEq (PermT.symm_refl _).symm
      | there _ s' =>
          cases s' with
          | here => exact mkEq (PermT.symm_refl _).symm
          | there _ _ => rfl
  | trans p₁ p₂ ih₁ ih₂ =>
      have h₂ := ih₂ (permFwd p₁ s).sel
      have h₁ := ih₁ s
      dsimp only [PermT.symm, permFwd] at h₂ h₁ ⊢
      rcases hq₁ : permFwd p₁ s with ⟨r1, s1, pr1⟩
      rw [hq₁] at h₂ h₁; dsimp only at h₂ h₁ ⊢
      rcases hq₂ : permFwd p₂ s1 with ⟨r2, s2, pr2⟩
      rw [hq₂] at h₂; dsimp only at h₂ ⊢
      rcases hq₃ : permFwd p₂.symm s2 with ⟨r1', s1', pr2'⟩
      rw [hq₃] at h₂; dsimp only at h₂ ⊢
      cases h₂
      rcases hq₄ : permFwd p₁.symm s1 with ⟨r0, s0, pr1'⟩
      rw [hq₄] at h₁; dsimp only at h₁ ⊢
      cases h₁
      rfl

/-- Equivalence on `Σ l', Select x l l'` induced by a tracked permutation. -/
@[expose] public def permEquiv {x : α} {l₁ l₂ : List α} (p : PermT l₁ l₂) :
    (Σ l₁', Select x l₁ l₁') ≃ (Σ l₂', Select x l₂ l₂') where
  toFun s := ⟨(permFwd p s.2).rest, (permFwd p s.2).sel⟩
  invFun s := ⟨(permFwd p.symm s.2).rest, (permFwd p.symm s.2).sel⟩
  left_inv s := by
    cases s with | mk l' s' => exact permFwd_symm_sigma p s'
  right_inv s := by
    cases s with | mk l' s' =>
    have h := permFwd_symm_sigma p.symm s'
    rw [PermT.symm_symm] at h
    exact h

/-- Split a selection from `l₁ ++ l₂` into a selection from `l₁` or `l₂`. -/
@[expose] public def appendFwd {x : α} :
    (l₁ l₂ : List α) → (Σ l', Select x (l₁ ++ l₂) l') →
      (Σ l₁', Select x l₁ l₁') ⊕ (Σ l₂', Select x l₂ l₂')
  | [], _, s => Sum.inr s
  | _ :: l₁, _, ⟨_, .here _⟩ => Sum.inl ⟨l₁, .here l₁⟩
  | y :: l₁, l₂, ⟨_, .there _ s⟩ =>
      match appendFwd l₁ l₂ ⟨_, s⟩ with
      | Sum.inl ⟨l₁', s₁⟩ => Sum.inl ⟨y :: l₁', .there y s₁⟩
      | Sum.inr p₂ => Sum.inr p₂

/-- Reassemble a selection from `l₁ ++ l₂` from a selection from `l₁` or `l₂`. -/
@[expose] public def appendBwd {x : α} :
    (l₁ l₂ : List α) → (Σ l₁', Select x l₁ l₁') ⊕ (Σ l₂', Select x l₂ l₂') →
      (Σ l', Select x (l₁ ++ l₂) l')
  | [], _, Sum.inl ⟨_, s⟩ => nomatch s
  | [], _, Sum.inr p₂ => p₂
  | _ :: l₁, l₂, Sum.inl ⟨_, .here _⟩ => ⟨l₁ ++ l₂, .here (l₁ ++ l₂)⟩
  | y :: l₁, l₂, Sum.inl ⟨_, .there _ s₁⟩ =>
      let r := appendBwd l₁ l₂ (Sum.inl ⟨_, s₁⟩)
      ⟨y :: r.1, .there y r.2⟩
  | y :: l₁, l₂, Sum.inr p₂ =>
      let r := appendBwd l₁ l₂ (Sum.inr p₂)
      ⟨y :: r.1, .there y r.2⟩

/-- Left inverse for `Select.appendFwd`. -/
public theorem appendBwd_appendFwd {x : α} :
    ∀ (l₁ l₂ : List α) (s : Σ l', Select x (l₁ ++ l₂) l'),
      appendBwd l₁ l₂ (appendFwd l₁ l₂ s) = s
  | [], _, _ => rfl
  | _ :: _, _, ⟨_, .here _⟩ => rfl
  | y :: l₁, l₂, ⟨_, .there _ s⟩ => by
      have ih := appendBwd_appendFwd l₁ l₂ ⟨_, s⟩
      simp only [appendFwd]
      cases hq : appendFwd l₁ l₂ ⟨_, s⟩ with
      | inl p₁ =>
          rcases p₁ with ⟨l₁', s₁⟩
          rw [hq] at ih
          simp only [appendBwd]
          rcases hr : appendBwd l₁ l₂ (Sum.inl ⟨l₁', s₁⟩) with ⟨r, sr⟩
          rw [hr] at ih
          cases ih
          rfl
      | inr p₂ =>
          rw [hq] at ih
          simp only [appendBwd]
          rcases hr : appendBwd l₁ l₂ (Sum.inr p₂) with ⟨r, sr⟩
          rw [hr] at ih
          cases ih
          rfl

/-- Right inverse for `Select.appendFwd`. -/
public theorem appendFwd_appendBwd {x : α} :
    ∀ (l₁ l₂ : List α) (s : (Σ l₁', Select x l₁ l₁') ⊕ (Σ l₂', Select x l₂ l₂')),
      appendFwd l₁ l₂ (appendBwd l₁ l₂ s) = s
  | [], _, Sum.inl ⟨_, s⟩ => nomatch s
  | [], _, Sum.inr _ => rfl
  | _ :: _, _, Sum.inl ⟨_, .here _⟩ => rfl
  | y :: l₁, l₂, Sum.inl ⟨_, .there _ s₁⟩ => by
      have ih := appendFwd_appendBwd l₁ l₂ (Sum.inl ⟨_, s₁⟩)
      simp only [appendBwd, appendFwd]
      rcases hr : appendBwd l₁ l₂ (Sum.inl ⟨_, s₁⟩) with ⟨r, sr⟩
      rw [hr] at ih
      simp only [ih]
  | y :: l₁, l₂, Sum.inr p₂ => by
      have ih := appendFwd_appendBwd l₁ l₂ (Sum.inr p₂)
      simp only [appendBwd, appendFwd]
      rcases hr : appendBwd l₁ l₂ (Sum.inr p₂) with ⟨r, sr⟩
      rw [hr] at ih
      simp only [ih]

/-- Step equation for `Select.appendBwd` on `Sum.inl (.there ...)`. -/
public theorem appendBwd_cons_inl_there {x : α} (y : α) {l₁ l₁' : List α} (l₂ : List α)
    (s₁ : Select x l₁ l₁') :
    appendBwd (y :: l₁) l₂ (Sum.inl ⟨y :: l₁', .there y s₁⟩) =
      let r := appendBwd l₁ l₂ (Sum.inl ⟨l₁', s₁⟩)
      ⟨y :: r.1, .there y r.2⟩ := rfl

/-- Step equation for `Select.appendBwd` on `Sum.inr`. -/
public theorem appendBwd_cons_inr {x : α} (y : α) (l₁ l₂ : List α) (p₂ : Σ l₂', Select x l₂ l₂') :
    appendBwd (y :: l₁) l₂ (Sum.inr p₂) =
      let r := appendBwd l₁ l₂ (Sum.inr p₂)
      ⟨y :: r.1, .there y r.2⟩ := rfl

/-- Selection from `l₁ ++ l₂` splits bijectively into selection from `l₁` or `l₂`. -/
@[expose] public def appendEquiv (x : α) (l₁ l₂ : List α) :
    (Σ l', Select x (l₁ ++ l₂) l') ≃ (Σ l₁', Select x l₁ l₁') ⊕ (Σ l₂', Select x l₂ l₂') where
  toFun := appendFwd l₁ l₂
  invFun := appendBwd l₁ l₂
  left_inv := appendBwd_appendFwd l₁ l₂
  right_inv := appendFwd_appendBwd l₁ l₂

/-- Remainder characterization for `appendEquiv` on the left branch. -/
public theorem appendEquiv_left_rest {x : α} :
    ∀ (l₁ l₂ : List α) (s : Σ l', Select x (l₁ ++ l₂) l') (p₁ : Σ l₁', Select x l₁ l₁'),
      appendEquiv x l₁ l₂ s = Sum.inl p₁ → s.1 = p₁.1 ++ l₂
  | [], _, _, ⟨_, m⟩, _ => nomatch m
  | _ :: _, _, ⟨_, .here _⟩, _, h => by cases h; rfl
  | y :: l₁, l₂, ⟨_, .there _ s'⟩, p₁, h => by
      simp only [appendEquiv, Equiv.coe_fn_mk, appendFwd] at h
      cases hq : appendFwd l₁ l₂ ⟨_, s'⟩ with
      | inl q₁ =>
          rw [hq] at h; cases h
          exact congrArg (y :: ·) (appendEquiv_left_rest l₁ l₂ ⟨_, s'⟩ q₁ hq)
      | inr q₂ => rw [hq] at h; cases h

/-- Remainder characterization for `appendEquiv` on the right branch. -/
public theorem appendEquiv_right_rest {x : α} :
    ∀ (l₁ l₂ : List α) (s : Σ l', Select x (l₁ ++ l₂) l') (p₂ : Σ l₂', Select x l₂ l₂'),
      appendEquiv x l₁ l₂ s = Sum.inr p₂ → s.1 = l₁ ++ p₂.1
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, ⟨_, .here _⟩, _, h => by cases h
  | y :: l₁, l₂, ⟨_, .there _ s'⟩, p₂, h => by
      simp only [appendEquiv, Equiv.coe_fn_mk, appendFwd] at h
      cases hq : appendFwd l₁ l₂ ⟨_, s'⟩ with
      | inl q₁ => rw [hq] at h; cases h
      | inr q₂ =>
          rw [hq] at h; cases h
          exact congrArg (y :: ·) (appendEquiv_right_rest l₁ l₂ ⟨_, s'⟩ p₂ hq)

/-- Map a selection along `f`. -/
@[expose] public def map (f : α → β) {x : α} {l l' : List α} :
    Select x l l' → Select (f x) (l.map f) (l'.map f)
  | .here l => .here (l.map f)
  | .there y s => .there (f y) (s.map f)

/-- Pull back a selection from `l.map f` to a sigma-bundled selection from `l`. -/
@[expose] public def mapSigmaFwd (f : α → β) :
    (l : List α) → {y : β} → {r' : List β} → Select y (l.map f) r' →
      (Σ (x : α) (r : List α), Select x l r)
  | [], _, _, s => nomatch s
  | a :: l, _, _, .here _ => ⟨a, l, .here l⟩
  | a :: l, _, _, .there _ s =>
      let r := mapSigmaFwd f l s
      ⟨r.1, a :: r.2.1, .there a r.2.2⟩

/-- Push forward a sigma-bundled selection from `l` to `l.map f`. -/
@[expose] public def mapSigmaBwd (f : α → β) (l : List α)
    (p : Σ (x : α) (r : List α), Select x l r) :
    Σ (y : β) (r' : List β), Select y (l.map f) r' :=
  ⟨f p.1, p.2.1.map f, p.2.2.map f⟩

/-- Left inverse for `Select.mapSigmaFwd`. -/
public theorem mapSigmaBwd_fwd (f : α → β) :
    ∀ (l : List α) {y : β} {r' : List β} (s : Select y (l.map f) r'),
      mapSigmaBwd f l (mapSigmaFwd f l s) = ⟨y, r', s⟩
  | [], _, _, s => nomatch s
  | _ :: _, _, _, .here _ => rfl
  | a :: l, y, _, .there _ s => by
      have ih := mapSigmaBwd_fwd f l s
      rw [mapSigmaFwd]
      dsimp only [mapSigmaBwd, map] at ih ⊢
      rcases hq : mapSigmaFwd f l s with ⟨x, r, sx⟩
      rw [hq] at ih
      cases ih
      rfl

/-- Right inverse for `Select.mapSigmaFwd`. -/
public theorem mapSigmaFwd_bwd (f : α → β) :
    ∀ (l : List α) {x : α} {r : List α} (s : Select x l r),
      mapSigmaFwd f l (s.map f) = ⟨x, r, s⟩
  | [], _, _, s => nomatch s
  | _ :: _, _, _, .here _ => rfl
  | a :: l, x, _, .there _ s => by
      have ih := mapSigmaFwd_bwd f l s
      rw [map, mapSigmaFwd, ih]

/-- Every selection from `l.map f` corresponds bijectively to a selection from `l` (without
requiring `f` to be injective). -/
@[expose] public def mapSigmaEquiv (f : α → β) (l : List α) :
    (Σ (y : β) (r' : List β), Select y (l.map f) r') ≃
      (Σ (x : α) (r : List α), Select x l r) where
  toFun p := mapSigmaFwd f l p.2.2
  invFun := mapSigmaBwd f l
  left_inv p := mapSigmaBwd_fwd f l p.2.2
  right_inv p := mapSigmaFwd_bwd f l p.2.2

/-- Value and remainder characterization for `mapSigmaEquiv`. -/
public theorem mapSigmaEquiv_spec (f : α → β) :
    ∀ (l : List α) (p : Σ (y : β) (r' : List β), Select y (l.map f) r'),
      f (mapSigmaEquiv f l p).1 = p.1 ∧ (mapSigmaEquiv f l p).2.1.map f = p.2.1
  | [], ⟨_, _, s⟩ => nomatch s
  | _ :: _, ⟨_, _, .here _⟩ => ⟨rfl, rfl⟩
  | a :: l, ⟨y, _, .there _ s'⟩ => by
      have ih := mapSigmaEquiv_spec f l ⟨y, _, s'⟩
      exact ⟨ih.1, congrArg (f a :: ·) ih.2⟩

end Select

/-! ### Unrestricted contexts (`AllUnr`) and restricted splittings (`CtxSplit`) -/

/-- Predicate asserting that every zoned formula in `l` lies in an unrestricted zone `u ∈ U`
(`main.tex:473-478`). -/
@[expose] public def AllUnr {Z : Type u} {α : Type v} (U : Set Z) (l : List (Z × α)) : Prop :=
  ∀ x ∈ l, x.1 ∈ U

namespace AllUnr

variable {Z : Type u} {Z' : Type u'} {α : Type v} {β : Type v'} {U : Set Z} {U' : Set Z'}

@[simp]
public theorem nil : AllUnr U ([] : List (Z × α)) := fun _ h ↦ nomatch h

public theorem cons {z : Z} {a : α} {l : List (Z × α)} (hz : z ∈ U) (hl : AllUnr U l) :
    AllUnr U ((z, a) :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hz
  · exact hl x hx

public theorem append_iff {l₁ l₂ : List (Z × α)} :
    AllUnr U (l₁ ++ l₂) ↔ AllUnr U l₁ ∧ AllUnr U l₂ := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x (List.mem_append_left l₂ hx),
      fun x hx ↦ h x (List.mem_append_right l₁ hx)⟩
  · rintro ⟨h₁, h₂⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h₁ x hx
    · exact h₂ x hx

public theorem of_perm {l₁ l₂ : List (Z × α)} (p : l₁.Perm l₂) (h : AllUnr U l₁) :
    AllUnr U l₂ :=
  fun x hx ↦ h x (p.mem_iff.mpr hx)

public theorem map_iff {g : Z → Z'} {f : α → β} (hg : ∀ z, g z ∈ U' ↔ z ∈ U)
    {l : List (Z × α)} : AllUnr U' (l.map (Prod.map g f)) ↔ AllUnr U l := by
  constructor
  · intro h x hx
    exact (hg x.1).mp (h (Prod.map g f x) (List.mem_map_of_mem hx))
  · intro h y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (hg x.1).mpr (h x hx)

end AllUnr

/-- Proof-relevant splitting of a zoned context into two branches: unrestricted entries (`z ∈ U`)
are duplicated into both branches, while restricted entries (`z ∉ U`) are routed to either the
left or the right branch (`main.tex:487-493`, `807-813`). -/
public inductive CtxSplit {Z : Type u} {α : Type v} (U : Set Z) :
    List (Z × α) → List (Z × α) → List (Z × α) → Type (max u v)
  | nil : CtxSplit U [] [] []
  | unr {z : Z} (a : α) {l l₁ l₂ : List (Z × α)} (hz : z ∈ U) :
      CtxSplit U l l₁ l₂ → CtxSplit U ((z, a) :: l) ((z, a) :: l₁) ((z, a) :: l₂)
  | left {z : Z} (a : α) {l l₁ l₂ : List (Z × α)} (hz : z ∉ U) :
      CtxSplit U l l₁ l₂ → CtxSplit U ((z, a) :: l) ((z, a) :: l₁) l₂
  | right {z : Z} (a : α) {l l₁ l₂ : List (Z × α)} (hz : z ∉ U) :
      CtxSplit U l l₁ l₂ → CtxSplit U ((z, a) :: l) l₁ ((z, a) :: l₂)

namespace CtxSplit

variable {Z : Type u} {Z' : Type u'} {α : Type v} {β : Type v'} {U : Set Z} {U' : Set Z'}

/-- Every element in the left branch comes from the parent context. -/
public theorem mem_of_left {l l₁ l₂ : List (Z × α)} (sp : CtxSplit U l l₁ l₂) {x : Z × α}
    (hx : x ∈ l₁) : x ∈ l := by
  induction sp with
  | nil => exact nomatch hx
  | unr _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  | left _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  | right _ _ _ ih => exact List.mem_cons_of_mem _ (ih hx)

/-- Every element in the right branch comes from the parent context. -/
public theorem mem_of_right {l l₁ l₂ : List (Z × α)} (sp : CtxSplit U l l₁ l₂) {x : Z × α}
    (hx : x ∈ l₂) : x ∈ l := by
  induction sp with
  | nil => exact nomatch hx
  | unr _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  | left _ _ _ ih => exact List.mem_cons_of_mem _ (ih hx)
  | right _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)

/-- Every element of the parent context enters at least one branch. -/
public theorem mem_left_or_right {l l₁ l₂ : List (Z × α)} (sp : CtxSplit U l l₁ l₂) {x : Z × α}
    (hx : x ∈ l) : x ∈ l₁ ∨ x ∈ l₂ := by
  induction sp with
  | nil => exact nomatch hx
  | unr _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact (ih hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | left _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact (ih hx).imp (List.mem_cons_of_mem _) id
  | right _ _ _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr List.mem_cons_self
      · exact (ih hx).imp id (List.mem_cons_of_mem _)

/-- Construct a splitting sending every restricted element to the left branch. -/
@[expose] public noncomputable def allLeft :
    (l : List (Z × α)) → Σ l₂, CtxSplit U l l l₂
  | [] => ⟨[], .nil⟩
  | (z, a) :: l =>
      let ⟨l₂, sp⟩ := allLeft l
      @dite _ (z ∈ U) (Classical.propDecidable _)
        (fun hz ↦ ⟨(z, a) :: l₂, .unr a hz sp⟩)
        (fun hz ↦ ⟨l₂, .left a hz sp⟩)

/-- Construct a splitting sending every restricted element to the right branch. -/
@[expose] public noncomputable def allRight :
    (l : List (Z × α)) → Σ l₁, CtxSplit U l l₁ l
  | [] => ⟨[], .nil⟩
  | (z, a) :: l =>
      let ⟨l₁, sp⟩ := allRight l
      @dite _ (z ∈ U) (Classical.propDecidable _)
        (fun hz ↦ ⟨(z, a) :: l₁, .unr a hz sp⟩)
        (fun hz ↦ ⟨l₁, .right a hz sp⟩)

/-- Step equation for `allLeft` on an unrestricted head. -/
public theorem allLeft_cons_unr {z : Z} (a : α) (l : List (Z × α)) (hz : z ∈ U) :
    allLeft (U := U) ((z, a) :: l) =
      ⟨(z, a) :: (allLeft (U := U) l).1, .unr a hz (allLeft (U := U) l).2⟩ := by
  dsimp only [allLeft]
  rcases allLeft (U := U) l with ⟨r₂, sp₂⟩
  simp only [hz, ↓reduceDIte]

/-- Step equation for `allLeft` on a restricted head. -/
public theorem allLeft_cons_lin {z : Z} (a : α) (l : List (Z × α)) (hz : z ∉ U) :
    allLeft (U := U) ((z, a) :: l) =
      ⟨(allLeft (U := U) l).1, .left a hz (allLeft (U := U) l).2⟩ := by
  dsimp only [allLeft]
  rcases allLeft (U := U) l with ⟨r₂, sp₂⟩
  simp only [hz, ↓reduceDIte]

/-- The residual branch of `allLeft` contains only unrestricted elements. -/
public theorem allLeft_allUnr : ∀ l : List (Z × α), AllUnr U (allLeft (U := U) l).1
  | [] => AllUnr.nil
  | (z, a) :: l => by
      dsimp only [allLeft]
      by_cases hz : z ∈ U
      · simp only [hz, ↓reduceDIte]
        exact AllUnr.cons hz (allLeft_allUnr l)
      · simp only [hz, ↓reduceDIte]
        exact allLeft_allUnr l

/-- The residual branch of `allRight` contains only unrestricted elements. -/
public theorem allRight_allUnr : ∀ l : List (Z × α), AllUnr U (allRight (U := U) l).1
  | [] => AllUnr.nil
  | (z, a) :: l => by
      dsimp only [allRight]
      by_cases hz : z ∈ U
      · simp only [hz, ↓reduceDIte]
        exact AllUnr.cons hz (allRight_allUnr l)
      · simp only [hz, ↓reduceDIte]
        exact allRight_allUnr l

/-- Construct the unique splitting of an unrestricted context. -/
@[expose] public def ofAllUnr : {l : List (Z × α)} → AllUnr U l → CtxSplit U l l l
  | [], _ => .nil
  | (_, a) :: _, h =>
      .unr a (h _ List.mem_cons_self)
        (ofAllUnr (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

/-- Append two splittings. -/
@[expose] public def append {l l₁ l₂ r r₁ r₂ : List (Z × α)} :
    CtxSplit U l l₁ l₂ → CtxSplit U r r₁ r₂ → CtxSplit U (l ++ r) (l₁ ++ r₁) (l₂ ++ r₂)
  | .nil, sp₂ => sp₂
  | .unr a hz sp₁, sp₂ => .unr a hz (sp₁.append sp₂)
  | .left a hz sp₁, sp₂ => .left a hz (sp₁.append sp₂)
  | .right a hz sp₁, sp₂ => .right a hz (sp₁.append sp₂)

/-- Splittings of `[]` are trivial. -/
@[expose] public def nilEquiv : (Σ a b, CtxSplit U ([] : List (Z × α)) a b) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨[], [], .nil⟩
  left_inv := fun ⟨_, _, sp⟩ ↦ by cases sp; rfl
  right_inv := fun _ ↦ rfl

/-- Splittings of a singleton restricted context `[(z, x)]` (`z ∉ U`) correspond to `Bool`. -/
@[expose] public def singletonRestrictedEquiv {z : Z} (x : α) (hz : z ∉ U) :
    (Σ a b, CtxSplit U [(z, x)] a b) ≃ Bool where
  toFun := fun ⟨_, _, sp⟩ ↦
    match sp with
    | .unr _ h _ => absurd h hz
    | .left _ _ .nil => true
    | .right _ _ .nil => false
  invFun
    | true => ⟨[(z, x)], [], .left x hz .nil⟩
    | false => ⟨[], [(z, x)], .right x hz .nil⟩
  left_inv := fun ⟨_, _, sp⟩ ↦ by
    cases sp with
    | unr _ h _ => exact absurd h hz
    | left _ _ sp' => cases sp'; rfl
    | right _ _ sp' => cases sp'; rfl
  right_inv := fun b ↦ by cases b <;> rfl

/-- Split a `CtxSplit` of `l ++ r` into splittings of `l` and `r`. -/
@[expose] public def appendFwd :
    (l r : List (Z × α)) → {a b : List (Z × α)} → CtxSplit U (l ++ r) a b →
      (Σ a₁ b₁, CtxSplit U l a₁ b₁) × (Σ a₂ b₂, CtxSplit U r a₂ b₂)
  | [], _, _, _, sp => (⟨[], [], .nil⟩, ⟨_, _, sp⟩)
  | (z, x) :: l, r, _, _, .unr _ hz sp =>
      let (⟨a₁, b₁, sp₁⟩, p₂) := appendFwd l r sp
      (⟨(z, x) :: a₁, (z, x) :: b₁, .unr x hz sp₁⟩, p₂)
  | (z, x) :: l, r, _, _, .left _ hz sp =>
      let (⟨a₁, b₁, sp₁⟩, p₂) := appendFwd l r sp
      (⟨(z, x) :: a₁, b₁, .left x hz sp₁⟩, p₂)
  | (z, x) :: l, r, _, _, .right _ hz sp =>
      let (⟨a₁, b₁, sp₁⟩, p₂) := appendFwd l r sp
      (⟨a₁, (z, x) :: b₁, .right x hz sp₁⟩, p₂)

/-- Reassemble a `CtxSplit` of `l ++ r` from splittings of `l` and `r`. -/
@[expose] public def appendBwd (l r : List (Z × α))
    (p : (Σ a₁ b₁, CtxSplit U l a₁ b₁) × (Σ a₂ b₂, CtxSplit U r a₂ b₂)) :
    Σ a b, CtxSplit U (l ++ r) a b :=
  ⟨p.1.1 ++ p.2.1, p.1.2.1 ++ p.2.2.1, p.1.2.2.append p.2.2.2⟩

/-- Left inverse for `CtxSplit.appendFwd`. -/
public theorem appendBwd_fwd :
    ∀ (l r : List (Z × α)) {a b : List (Z × α)} (sp : CtxSplit U (l ++ r) a b),
      appendBwd l r (appendFwd l r sp) = ⟨a, b, sp⟩
  | [], _, _, _, _ => rfl
  | (z, x) :: l, r, _, _, .unr _ hz sp => by
      have ih := appendBwd_fwd l r sp
      rw [appendFwd]
      dsimp only [appendBwd] at ih ⊢
      rcases hq : appendFwd l r sp with ⟨⟨a₁, b₁, sp₁⟩, ⟨a₂, b₂, sp₂⟩⟩
      rw [hq] at ih; cases ih; rfl
  | (z, x) :: l, r, _, _, .left _ hz sp => by
      have ih := appendBwd_fwd l r sp
      rw [appendFwd]
      dsimp only [appendBwd] at ih ⊢
      rcases hq : appendFwd l r sp with ⟨⟨a₁, b₁, sp₁⟩, ⟨a₂, b₂, sp₂⟩⟩
      rw [hq] at ih; cases ih; rfl
  | (z, x) :: l, r, _, _, .right _ hz sp => by
      have ih := appendBwd_fwd l r sp
      rw [appendFwd]
      dsimp only [appendBwd] at ih ⊢
      rcases hq : appendFwd l r sp with ⟨⟨a₁, b₁, sp₁⟩, ⟨a₂, b₂, sp₂⟩⟩
      rw [hq] at ih; cases ih; rfl

/-- Right inverse for `CtxSplit.appendFwd`. -/
public theorem appendFwd_bwd :
    ∀ (l r : List (Z × α)) {a₁ b₁ a₂ b₂ : List (Z × α)}
      (sp₁ : CtxSplit U l a₁ b₁) (sp₂ : CtxSplit U r a₂ b₂),
      appendFwd l r (sp₁.append sp₂) = (⟨a₁, b₁, sp₁⟩, ⟨a₂, b₂, sp₂⟩)
  | [], _, _, _, _, _, .nil, _ => rfl
  | (z, x) :: l, r, _, _, _, _, .unr _ hz sp₁, sp₂ => by
      have ih := appendFwd_bwd l r sp₁ sp₂
      rw [append, appendFwd, ih]
  | (z, x) :: l, r, _, _, _, _, .left _ hz sp₁, sp₂ => by
      have ih := appendFwd_bwd l r sp₁ sp₂
      rw [append, appendFwd, ih]
  | (z, x) :: l, r, _, _, _, _, .right _ hz sp₁, sp₂ => by
      have ih := appendFwd_bwd l r sp₁ sp₂
      rw [append, appendFwd, ih]

/-- Splittings of `l ++ r` decompose bijectively into splittings of `l` and `r`. -/
@[expose] public def appendEquiv (l r : List (Z × α)) :
    (Σ a b, CtxSplit U (l ++ r) a b) ≃
      (Σ a₁ b₁, CtxSplit U l a₁ b₁) × (Σ a₂ b₂, CtxSplit U r a₂ b₂) where
  toFun p := appendFwd l r p.2.2
  invFun := appendBwd l r
  left_inv p := appendBwd_fwd l r p.2.2
  right_inv p := appendFwd_bwd l r p.1.2.2 p.2.2.2

/-- Output branches of `appendEquiv` concatenate the component branches. -/
public theorem appendEquiv_spec :
    ∀ (l r : List (Z × α)) (sp : Σ a b, CtxSplit U (l ++ r) a b),
      sp.1 = (appendEquiv (U := U) l r sp).1.1 ++ (appendEquiv (U := U) l r sp).2.1 ∧
      sp.2.1 = (appendEquiv (U := U) l r sp).1.2.1 ++ (appendEquiv (U := U) l r sp).2.2.1
  | [], _, _ => ⟨rfl, rfl⟩
  | (z, x) :: l, r, ⟨_, _, .unr _ _ sp⟩ => by
      have ih := appendEquiv_spec l r ⟨_, _, sp⟩
      exact ⟨congrArg ((z, x) :: ·) ih.1, congrArg ((z, x) :: ·) ih.2⟩
  | (z, x) :: l, r, ⟨_, _, .left _ _ sp⟩ => by
      have ih := appendEquiv_spec l r ⟨_, _, sp⟩
      exact ⟨congrArg ((z, x) :: ·) ih.1, ih.2⟩
  | (z, x) :: l, r, ⟨_, _, .right _ _ sp⟩ => by
      have ih := appendEquiv_spec l r ⟨_, _, sp⟩
      exact ⟨ih.1, congrArg ((z, x) :: ·) ih.2⟩

/-- Map a splitting along a zone-and-formula transformation preserving unrestricted membership. -/
@[expose] public def map (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U)
    {l l₁ l₂ : List (Z × α)} :
    CtxSplit U l l₁ l₂ →
    CtxSplit U' (l.map (Prod.map g f)) (l₁.map (Prod.map g f)) (l₂.map (Prod.map g f))
  | .nil => .nil
  | .unr a hz sp => .unr (f a) ((hg _).mpr hz) (sp.map g f hg)
  | .left a hz sp => .left (f a) (fun h ↦ hz ((hg _).mp h)) (sp.map g f hg)
  | .right a hz sp => .right (f a) (fun h ↦ hz ((hg _).mp h)) (sp.map g f hg)

/-- Pull back a splitting of `l.map (Prod.map g f)` to a splitting of `l`. -/
@[expose] public def mapFwd (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U) :
    (l : List (Z × α)) → {a' b' : List (Z' × β)} →
      CtxSplit U' (l.map (Prod.map g f)) a' b' → (Σ a b, CtxSplit U l a b)
  | [], _, _, .nil => ⟨[], [], .nil⟩
  | (z, x) :: l, _, _, .unr _ hz sp =>
      let ⟨a, b, sp₀⟩ := mapFwd g f hg l sp
      ⟨(z, x) :: a, (z, x) :: b, .unr x ((hg z).mp hz) sp₀⟩
  | (z, x) :: l, _, _, .left _ hz sp =>
      let ⟨a, b, sp₀⟩ := mapFwd g f hg l sp
      ⟨(z, x) :: a, b, .left x (fun h ↦ hz ((hg z).mpr h)) sp₀⟩
  | (z, x) :: l, _, _, .right _ hz sp =>
      let ⟨a, b, sp₀⟩ := mapFwd g f hg l sp
      ⟨a, (z, x) :: b, .right x (fun h ↦ hz ((hg z).mpr h)) sp₀⟩

/-- Push forward a splitting of `l` to a splitting of `l.map (Prod.map g f)`. -/
@[expose] public def mapBwd (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U)
    (l : List (Z × α)) (p : Σ a b, CtxSplit U l a b) :
    Σ a' b', CtxSplit U' (l.map (Prod.map g f)) a' b' :=
  ⟨p.1.map (Prod.map g f), p.2.1.map (Prod.map g f), p.2.2.map g f hg⟩

/-- Left inverse for `CtxSplit.mapFwd`. -/
public theorem mapBwd_fwd (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U) :
    ∀ (l : List (Z × α)) {a' b' : List (Z' × β)}
      (sp : CtxSplit U' (l.map (Prod.map g f)) a' b'),
      mapBwd g f hg l (mapFwd g f hg l sp) = ⟨a', b', sp⟩
  | [], _, _, .nil => rfl
  | (z, x) :: l, _, _, .unr _ hz sp => by
      have ih := mapBwd_fwd g f hg l sp
      rw [mapFwd]
      dsimp only [mapBwd, map] at ih ⊢
      rcases hq : mapFwd g f hg l sp with ⟨a, b, sp₀⟩
      rw [hq] at ih; cases ih; rfl
  | (z, x) :: l, _, _, .left _ hz sp => by
      have ih := mapBwd_fwd g f hg l sp
      rw [mapFwd]
      dsimp only [mapBwd, map] at ih ⊢
      rcases hq : mapFwd g f hg l sp with ⟨a, b, sp₀⟩
      rw [hq] at ih; cases ih; rfl
  | (z, x) :: l, _, _, .right _ hz sp => by
      have ih := mapBwd_fwd g f hg l sp
      rw [mapFwd]
      dsimp only [mapBwd, map] at ih ⊢
      rcases hq : mapFwd g f hg l sp with ⟨a, b, sp₀⟩
      rw [hq] at ih; cases ih; rfl

/-- Right inverse for `CtxSplit.mapFwd`. -/
public theorem mapFwd_bwd (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U) :
    ∀ (l : List (Z × α)) {a b : List (Z × α)} (sp : CtxSplit U l a b),
      mapFwd g f hg l (sp.map g f hg) = ⟨a, b, sp⟩
  | [], _, _, .nil => rfl
  | (z, x) :: l, _, _, .unr _ hz sp => by
      have ih := mapFwd_bwd g f hg l sp
      rw [map, mapFwd, ih]
  | (z, x) :: l, _, _, .left _ hz sp => by
      have ih := mapFwd_bwd g f hg l sp
      rw [map, mapFwd, ih]
  | (z, x) :: l, _, _, .right _ hz sp => by
      have ih := mapFwd_bwd g f hg l sp
      rw [map, mapFwd, ih]

/-- Splittings of `l.map (Prod.map g f)` correspond bijectively to splittings of `l`. -/
@[expose] public def mapEquiv (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U)
    (l : List (Z × α)) :
    (Σ a' b', CtxSplit U' (l.map (Prod.map g f)) a' b') ≃ (Σ a b, CtxSplit U l a b) where
  toFun p := mapFwd g f hg l p.2.2
  invFun := mapBwd g f hg l
  left_inv p := mapBwd_fwd g f hg l p.2.2
  right_inv p := mapFwd_bwd g f hg l p.2.2

/-- Branch characterization for `mapEquiv`. -/
public theorem mapEquiv_spec (g : Z → Z') (f : α → β) (hg : ∀ z, g z ∈ U' ↔ z ∈ U) :
    ∀ (l : List (Z × α)) (sp : Σ a' b', CtxSplit U' (l.map (Prod.map g f)) a' b'),
      (mapEquiv g f hg l sp).1.map (Prod.map g f) = sp.1 ∧
      (mapEquiv g f hg l sp).2.1.map (Prod.map g f) = sp.2.1
  | [], ⟨_, _, .nil⟩ => ⟨rfl, rfl⟩
  | (z, x) :: l, ⟨_, _, .unr _ _ sp⟩ => by
      have ih := mapEquiv_spec g f hg l ⟨_, _, sp⟩
      exact ⟨congrArg ((g z, f x) :: ·) ih.1, congrArg ((g z, f x) :: ·) ih.2⟩
  | (z, x) :: l, ⟨_, _, .left _ _ sp⟩ => by
      have ih := mapEquiv_spec g f hg l ⟨_, _, sp⟩
      exact ⟨congrArg ((g z, f x) :: ·) ih.1, ih.2⟩
  | (z, x) :: l, ⟨_, _, .right _ _ sp⟩ => by
      have ih := mapEquiv_spec g f hg l ⟨_, _, sp⟩
      exact ⟨ih.1, congrArg ((g z, f x) :: ·) ih.2⟩

/-- Result of transporting a `CtxSplit` forward along a tracked permutation. -/
public structure PermRes {Z : Type u} {α : Type v} (U : Set Z)
    (a₁ b₁ l₂ : List (Z × α)) : Type (max u v) where
  /-- Transported left branch. -/
  left : List (Z × α)
  /-- Transported right branch. -/
  right : List (Z × α)
  /-- Transported splitting witness. -/
  split : CtxSplit U l₂ left right
  /-- Tracked permutation between old and new left branches. -/
  permLeft : PermT a₁ left
  /-- Tracked permutation between old and new right branches. -/
  permRight : PermT b₁ right

/-- Swap helper when the outer element is unrestricted. -/
@[expose] public def swapTopUnr {zx zy : Z} {ax ay : α} {l l₁ l₂ : List (Z × α)} (hy : zy ∈ U) :
    CtxSplit U ((zx, ax) :: l) l₁ l₂ →
      PermRes U ((zy, ay) :: l₁) ((zy, ay) :: l₂) ((zx, ax) :: (zy, ay) :: l)
  | .unr _ hx sp => ⟨_, _, .unr ax hx (.unr ay hy sp), .swap _ _ _, .swap _ _ _⟩
  | .left _ hx sp => ⟨_, _, .left ax hx (.unr ay hy sp), .swap _ _ _, PermT.refl _⟩
  | .right _ hx sp => ⟨_, _, .right ax hx (.unr ay hy sp), PermT.refl _, .swap _ _ _⟩

/-- Swap helper when the outer restricted element is routed left. -/
@[expose] public def swapTopLeft {zx zy : Z} {ax ay : α} {l l₁ l₂ : List (Z × α)} (hy : zy ∉ U) :
    CtxSplit U ((zx, ax) :: l) l₁ l₂ →
      PermRes U ((zy, ay) :: l₁) l₂ ((zx, ax) :: (zy, ay) :: l)
  | .unr _ hx sp => ⟨_, _, .unr ax hx (.left ay hy sp), .swap _ _ _, PermT.refl _⟩
  | .left _ hx sp => ⟨_, _, .left ax hx (.left ay hy sp), .swap _ _ _, PermT.refl _⟩
  | .right _ hx sp => ⟨_, _, .right ax hx (.left ay hy sp), PermT.refl _, PermT.refl _⟩

/-- Swap helper when the outer restricted element is routed right. -/
@[expose] public def swapTopRight {zx zy : Z} {ax ay : α} {l l₁ l₂ : List (Z × α)} (hy : zy ∉ U) :
    CtxSplit U ((zx, ax) :: l) l₁ l₂ →
      PermRes U l₁ ((zy, ay) :: l₂) ((zx, ax) :: (zy, ay) :: l)
  | .unr _ hx sp => ⟨_, _, .unr ax hx (.right ay hy sp), PermT.refl _, .swap _ _ _⟩
  | .left _ hx sp => ⟨_, _, .left ax hx (.right ay hy sp), PermT.refl _, PermT.refl _⟩
  | .right _ hx sp => ⟨_, _, .right ax hx (.right ay hy sp), PermT.refl _, .swap _ _ _⟩

/-- Swap the top two routing decisions in a `CtxSplit`. -/
@[expose] public def swapTop {zx zy : Z} {ax ay : α} {l a₁ b₁ : List (Z × α)} :
    CtxSplit U ((zy, ay) :: (zx, ax) :: l) a₁ b₁ →
      PermRes U a₁ b₁ ((zx, ax) :: (zy, ay) :: l)
  | .unr _ hy sp => swapTopUnr hy sp
  | .left _ hy sp => swapTopLeft hy sp
  | .right _ hy sp => swapTopRight hy sp

/-- Transport a `CtxSplit` forward along a tracked permutation. -/
@[expose] public def permFwd {l₁ l₂ a₁ b₁ : List (Z × α)} :
    PermT l₁ l₂ → CtxSplit U l₁ a₁ b₁ → PermRes U a₁ b₁ l₂
  | .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | .cons (z, _) p, .unr a hz sp' =>
      let r := permFwd p sp'
      ⟨(z, a) :: r.left, (z, a) :: r.right, .unr a hz r.split,
        .cons _ r.permLeft, .cons _ r.permRight⟩
  | .cons (z, _) p, .left a hz sp' =>
      let r := permFwd p sp'
      ⟨(z, a) :: r.left, r.right, .left a hz r.split, .cons _ r.permLeft, r.permRight⟩
  | .cons (z, _) p, .right a hz sp' =>
      let r := permFwd p sp'
      ⟨r.left, (z, a) :: r.right, .right a hz r.split, r.permLeft, .cons _ r.permRight⟩
  | .swap (_, _) (_, _) _, sp => swapTop sp
  | .trans p₁ p₂, sp =>
      let r₁ := permFwd p₁ sp
      let r₂ := permFwd p₂ r₁.split
      ⟨r₂.left, r₂.right, r₂.split, .trans r₁.permLeft r₂.permLeft,
        .trans r₁.permRight r₂.permRight⟩

private theorem mk_permBundle_eq {l a' b' a b : List (Z × α)} {sp : CtxSplit U l a b}
    {pl₁ pl₂ : PermT a' a} {pr₁ pr₂ : PermT b' b} (hl : pl₁ = pl₂) (hr : pr₁ = pr₂) :
    (⟨a, b, sp, pl₁, pr₁⟩ : Σ a b, CtxSplit U l a b × PermT a' a × PermT b' b) =
    ⟨a, b, sp, pl₂, pr₂⟩ := by
  subst hl; subst hr; rfl

private theorem swapTop_symm_bundle {zx zy : Z} {ax ay : α} {l a₁ b₁ : List (Z × α)}
    (sp : CtxSplit U ((zy, ay) :: (zx, ax) :: l) a₁ b₁) :
    (⟨(swapTop (swapTop sp).split).left, (swapTop (swapTop sp).split).right,
      (swapTop (swapTop sp).split).split, (swapTop (swapTop sp).split).permLeft,
      (swapTop (swapTop sp).split).permRight⟩ :
      Σ a b, CtxSplit U ((zy, ay) :: (zx, ax) :: l) a b ×
        PermT (swapTop sp).left a × PermT (swapTop sp).right b) =
    ⟨a₁, b₁, sp, (swapTop sp).permLeft.symm, (swapTop sp).permRight.symm⟩ := by
  cases sp with
  | unr _ _ sp' =>
      cases sp' with
      | unr _ _ _ => rfl
      | left _ _ _ => exact mk_permBundle_eq rfl (PermT.symm_refl _).symm
      | right _ _ _ => exact mk_permBundle_eq (PermT.symm_refl _).symm rfl
  | left _ _ sp' =>
      cases sp' with
      | unr _ _ _ => exact mk_permBundle_eq rfl (PermT.symm_refl _).symm
      | left _ _ _ => exact mk_permBundle_eq rfl (PermT.symm_refl _).symm
      | right _ _ _ => exact mk_permBundle_eq (PermT.symm_refl _).symm (PermT.symm_refl _).symm
  | right _ _ sp' =>
      cases sp' with
      | unr _ _ _ => exact mk_permBundle_eq (PermT.symm_refl _).symm rfl
      | left _ _ _ => exact mk_permBundle_eq (PermT.symm_refl _).symm (PermT.symm_refl _).symm
      | right _ _ _ => exact mk_permBundle_eq (PermT.symm_refl _).symm rfl

/-- Bundled round-trip identity for `CtxSplit.permFwd` along `p` then `p.symm`: restores the
exact splitting and yields the exact inverse left and right branch permutations. -/
public theorem permFwd_symm_bundle {l₁ l₂ a₁ b₁ : List (Z × α)} (p : PermT l₁ l₂)
    (sp : CtxSplit U l₁ a₁ b₁) :
    let r₁ := permFwd p sp
    let r₂ := permFwd p.symm r₁.split
    (⟨r₂.left, r₂.right, r₂.split, r₂.permLeft, r₂.permRight⟩ :
      Σ a b, CtxSplit U l₁ a b × PermT r₁.left a × PermT r₁.right b) =
    ⟨a₁, b₁, sp, r₁.permLeft.symm, r₁.permRight.symm⟩ := by
  induction p generalizing a₁ b₁ with
  | nil => cases sp; rfl
  | cons y p ih =>
      rcases y with ⟨z, a⟩
      cases sp with
      | unr _ hz sp' =>
          have h := ih sp'
          dsimp only [PermT.symm] at h ⊢
          rw [permFwd]; dsimp only; rw [permFwd]; dsimp only
          rcases hq : permFwd p.symm (permFwd p sp').split with ⟨l, r, s, pl, pr⟩
          rw [hq] at h; dsimp only at h ⊢; cases h; rfl
      | left _ hz sp' =>
          have h := ih sp'
          dsimp only [PermT.symm] at h ⊢
          rw [permFwd]; dsimp only; rw [permFwd]; dsimp only
          rcases hq : permFwd p.symm (permFwd p sp').split with ⟨l, r, s, pl, pr⟩
          rw [hq] at h; dsimp only at h ⊢; cases h; rfl
      | right _ hz sp' =>
          have h := ih sp'
          dsimp only [PermT.symm] at h ⊢
          rw [permFwd]; dsimp only; rw [permFwd]; dsimp only
          rcases hq : permFwd p.symm (permFwd p sp').split with ⟨l, r, s, pl, pr⟩
          rw [hq] at h; dsimp only at h ⊢; cases h; rfl
  | swap x y l =>
      rcases x with ⟨zx, ax⟩
      rcases y with ⟨zy, ay⟩
      exact swapTop_symm_bundle sp
  | trans p₁ p₂ ih₁ ih₂ =>
      have h₂ := ih₂ (permFwd p₁ sp).split
      have h₁ := ih₁ sp
      dsimp only [PermT.symm, permFwd] at h₂ h₁ ⊢
      rcases hq₁ : permFwd p₁ sp with ⟨a₂, b₂, sp₂, pl₁, pr₁⟩
      rw [hq₁] at h₂ h₁; dsimp only at h₂ h₁ ⊢
      rcases hq₂ : permFwd p₂ sp₂ with ⟨a₃, b₃, sp₃, pl₂, pr₂⟩
      rw [hq₂] at h₂; dsimp only at h₂ ⊢
      rcases hq₃ : permFwd p₂.symm sp₃ with ⟨a₂', b₂', sp₂', pl₂', pr₂'⟩
      rw [hq₃] at h₂; dsimp only at h₂ ⊢
      cases h₂
      rcases hq₄ : permFwd p₁.symm sp₂ with ⟨a₁', b₁', sp₁', pl₁', pr₁'⟩
      rw [hq₄] at h₁; dsimp only at h₁ ⊢
      cases h₁
      rfl

end CtxSplit

end Papers.arxiv_1006_3134

end
