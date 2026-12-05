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

public import Cslib.Logics.Kleene.Basic
public import Papers.arxiv_1007_3819.SyntaxSemantics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Comparison of FO(FD) and FO(ID): Well-Founded Semantics and Theorem 3.5

This module formalizes Section 3 (Definitions 3.1 and 3.3, and Theorem 3.5) of Hou, De Cat,
and Denecker, *"FO(FD): Extending Classical Logic with Rule-Based Fixpoint Definitions"*
(`arXiv:1007.3819`, `main.tex:244-288`), reusing `Cslib.Logic.Kleene.Value` for three-valued
Kleene formula evaluation and Mathlib's `OrderHom.lfp`/`OrderHom.gfp` for the alternating
fixpoint / well-founded semantics of generalized inductive definitions (GIDs).

## Main definitions

- `GID`, `FOIDTheory`, `FOIDTheory.Models`: generalized inductive definitions (Definition 3.1)
  and FO(ID) theories with two-valued well-founded model semantics.
- `kleeneRealize`, `evalTwo`, `gidPsi`, `gidStable`, `wfLower`, `wfUpper`: three-valued
  Kleene evaluation (`Cslib.Logic.Kleene.Value`), approximating operator `Ψ_I^D`, stable
  operator `S_I^D`, and well-founded lower/upper bounds `(W_t, W_p)`.
- `extendNeg`, `substPol`, `substNeg`, `GID.toFD`: Definition 3.3 (`Δ_D = ⌊ R_D, ⌈ R_D^¬ ⌉ ⌋`).

## Main results

- `kleeneRealize_of_pair`: exact equivalence between three-valued Kleene satisfaction
  (`Cslib.Logic.Kleene.Value`) and the two-component approximating semantics `evalTwo`.
- `GID.toFD_val_eq_wfModel`: for every GID `D` with unique heads, `Δ_D` computes the exact
  three-valued well-founded model `(W_t, W_p^c)`.
- `GID.theorem_3_5_literal_counterexample`: refutation of the literal statement of Theorem 3.5
  (`main.tex:285-287`) on the non-total GID `{ p ← ¬ p }`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

universe u v w

/-! ### Generalized Inductive Definitions and Three-Valued Kleene / Well-Founded Semantics -/

/-- Definition 3.1 (`main.tex:248-251`): a generalized inductive definition (GID) over `L`
is a finite set (list) of rules over `L`, without requiring positivity of defined predicates. -/
@[ext]
structure GID (L : Language.{u, v}) : Type (max u v) where
  /-- The rules of the generalized inductive definition. -/
  rules : List (Rule L)

namespace GID

/-- Defined predicates `def(D)` of a GID `D`. -/
def definedPreds {L : Language.{u, v}} (D : GID L) : Set (RelSym L) :=
  {p | ∃ r ∈ D.rules, r.headSym = p}

theorem mem_definedPreds_iff {L : Language.{u, v}} (D : GID L) (p : RelSym L) :
    p ∈ D.definedPreds ↔ ∃ r ∈ D.rules, r.headSym = p :=
  Iff.rfl

/-- Predicates occurring anywhere in `D`. -/
def occursPred {L : Language.{u, v}} (D : GID L) (p : RelSym L) : Prop :=
  ∃ r ∈ D.rules, r.headSym = p ∨ OccursRel r.body p

theorem occursPred_iff {L : Language.{u, v}} (D : GID L) (p : RelSym L) :
    D.occursPred p ↔ ∃ r ∈ D.rules, r.headSym = p ∨ OccursRel r.body p :=
  Iff.rfl

/-- Open predicates `open(D)` of a GID `D`. -/
def openPreds {L : Language.{u, v}} (D : GID L) : Set (RelSym L) :=
  {p | D.occursPred p ∧ p ∉ D.definedPreds}

theorem mem_openPreds_iff {L : Language.{u, v}} (D : GID L) (p : RelSym L) :
    p ∈ D.openPreds ↔ D.occursPred p ∧ p ∉ D.definedPreds :=
  Iff.rfl

end GID

/-- A three-valued Kleene assignment to predicate symbols in `S` on domain `M`, reusing
`Cslib.Logic.Kleene.Value`. -/
abbrev KleeneAssignment (L : Language.{u, v}) (M : Type w) (S : Set (RelSym L)) :
    Type (max v w) :=
  (p : S) → (Fin p.1.1 → M) → Cslib.Logic.Kleene.Value

/-- Kleene strong three-valued universal quantification over `M`. -/
noncomputable def kleeneAll {M : Type w} (f : M → Cslib.Logic.Kleene.Value) :
    Cslib.Logic.Kleene.Value :=
  @dite _ (∀ a, f a = .true) (Classical.propDecidable _)
    (fun _ ↦ .true)
    (fun _ ↦
      @dite _ (∃ a, f a = .false) (Classical.propDecidable _)
        (fun _ ↦ .false)
        (fun _ ↦ .unknown))

/-- Kleene strong three-valued satisfaction of a first-order formula under base two-valued
structure `I` (for open symbols and functions) and three-valued assignment `K` on `S`. -/
noncomputable def kleeneRealize {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (K : KleeneAssignment L M S) :
    ∀ {n : ℕ}, L.BoundedFormula α n → (α → M) → (Fin n → M) → Cslib.Logic.Kleene.Value
  | _, .falsum, _, _ => .false
  | _, .equal t₁ t₂, v, xs =>
    @dite _ (@Term.realize L M I _ (Sum.elim v xs) t₁ = @Term.realize L M I _ (Sum.elim v xs) t₂)
      (Classical.propDecidable _) (fun _ ↦ .true) (fun _ ↦ .false)
  | _, .rel R ts, v, xs =>
    let args := fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)
    @dite _ ((⟨_, R⟩ : RelSym L) ∈ S) (Classical.propDecidable _)
      (fun h ↦ K ⟨⟨_, R⟩, h⟩ args)
      (fun _ ↦ @dite _ (I.RelMap R args) (Classical.propDecidable _)
        (fun _ ↦ .true) (fun _ ↦ .false))
  | _, .imp φ ψ, v, xs => (kleeneRealize I K φ v xs)ᶜ ⊔ kleeneRealize I K ψ v xs
  | _, .all φ, v, xs => kleeneAll (fun a ↦ kleeneRealize I K φ v (Fin.snoc xs a))

/-- Construct a three-valued Kleene assignment from a lower/upper pair `(X, Y)` with `X ≤ Y`. -/
noncomputable def kleeneOfPair {L : Language.{u, v}} {M : Type w} {S : Set (RelSym L)}
    (X Y : RelAssignment L M S) : KleeneAssignment L M S :=
  fun p xs ↦
    @dite _ (X p xs) (Classical.propDecidable _)
      (fun _ ↦ .true)
      (fun _ ↦ @dite _ (Y p xs) (Classical.propDecidable _)
        (fun _ ↦ .unknown)
        (fun _ ↦ .false))

/-- Two-argument (approximating) evaluation of a first-order formula: positive occurrences of
predicates in `S` use `X`, while negative occurrences use `Y`. -/
def evalTwo {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} :
    ∀ {n : ℕ}, RelAssignment L M S → RelAssignment L M S →
      L.BoundedFormula α n → (α → M) → (Fin n → M) → Prop
  | _, _, _, .falsum, _, _ => False
  | _, _, _, .equal t₁ t₂, v, xs =>
    @Term.realize L M I _ (Sum.elim v xs) t₁ = @Term.realize L M I _ (Sum.elim v xs) t₂
  | _, X, _, .rel R ts, v, xs =>
    let args := fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)
    @dite _ ((⟨_, R⟩ : RelSym L) ∈ S) (Classical.propDecidable _)
      (fun h ↦ X ⟨⟨_, R⟩, h⟩ args)
      (fun _ ↦ I.RelMap R args)
  | _, X, Y, .imp φ ψ, v, xs => evalTwo I Y X φ v xs → evalTwo I X Y ψ v xs
  | _, X, Y, .all φ, v, xs => ∀ a, evalTwo I X Y φ v (Fin.snoc xs a)

theorem evalTwo_bot {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n : ℕ} (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (⊥ : L.BoundedFormula α n) v xs ↔ False := by rfl

theorem evalTwo_equal {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (BoundedFormula.equal t₁ t₂) v xs ↔
      @Term.realize L M I _ (Sum.elim v xs) t₁ = @Term.realize L M I _ (Sum.elim v xs) t₂ := by
  rfl

theorem evalTwo_rel {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (BoundedFormula.rel R ts) v xs ↔
      let args := fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)
      @dite _ ((⟨l, R⟩ : RelSym L) ∈ S) (Classical.propDecidable _)
        (fun h ↦ X ⟨⟨l, R⟩, h⟩ args) (fun _ ↦ I.RelMap R args) := by
  rfl

theorem evalTwo_imp {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n : ℕ} (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (φ.imp ψ) v xs ↔ (evalTwo I Y X φ v xs → evalTwo I X Y ψ v xs) := by
  rfl

theorem evalTwo_all {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y φ.all v xs ↔ ∀ a, evalTwo I X Y φ v (Fin.snoc xs a) := by
  rfl

theorem evalTwo_sup {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    {n : ℕ} (φ ψ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    evalTwo I X Y (φ ⊔ ψ) v xs ↔ evalTwo I X Y φ v xs ∨ evalTwo I X Y ψ v xs := by
  change ((evalTwo I X Y φ v xs → False) → evalTwo I X Y ψ v xs) ↔ _
  tauto

/-- When `X = Y`, `evalTwo I X X` coincides with classical `BoundedFormula.Realize` on
`overrideStructure I X`. -/
theorem evalTwo_diag {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X : RelAssignment L M S) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      evalTwo I X X φ v xs ↔ @BoundedFormula.Realize L M (overrideStructure I X) α n φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [evalTwo, BoundedFormula.Realize]
    have h1 := term_realize_congr_funMap (overrideStructure_funMap I X) (Sum.elim v xs) t₁
    have h2 := term_realize_congr_funMap (overrideStructure_funMap I X) (Sum.elim v xs) t₂
    rw [h1, h2]
  | _, .rel R ts, v, xs => by
    simp only [evalTwo, BoundedFormula.Realize]
    have hts : (fun i ↦ @Term.realize L M (overrideStructure I X) _ (Sum.elim v xs) (ts i)) =
        (fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)) := by
      funext i; exact term_realize_congr_funMap (overrideStructure_funMap I X) _ (ts i)
    rw [hts]
    by_cases h : (⟨_, R⟩ : RelSym L) ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true h), overrideStructure_relMap_of_mem I X h]
    · rw [dite_eq_right_of_eq_false (eq_false h), overrideStructure_relMap_of_not_mem I X h]
  | _, .imp φ ψ, v, xs => by
    simp only [evalTwo, BoundedFormula.Realize]
    rw [evalTwo_diag I X φ v xs, evalTwo_diag I X ψ v xs]
  | _, .all φ, v, xs => by
    simp only [evalTwo, BoundedFormula.Realize]
    exact forall_congr' (fun a ↦ evalTwo_diag I X φ v (Fin.snoc xs a))

/-- `evalTwo I X Y φ` is monotone in `X` and antitone in `Y`. -/
theorem evalTwo_mono_anti {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) {X₁ X₂ Y₁ Y₂ : RelAssignment L M S},
      X₁ ≤ X₂ → Y₂ ≤ Y₁ →
      ∀ (v : α → M) (xs : Fin n → M),
        evalTwo I X₁ Y₁ φ v xs → evalTwo I X₂ Y₂ φ v xs
  | _, .falsum, _, _, _, _, _, _, _, _, h => h
  | _, .equal _ _, _, _, _, _, _, _, _, _, h => h
  | _, .rel R ts, X₁, X₂, _, _, hX, _, v, xs, h => by
    simp only [evalTwo] at h ⊢
    by_cases hm : (⟨_, R⟩ : RelSym L) ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true hm)] at h ⊢
      exact hX ⟨⟨_, R⟩, hm⟩ _ h
    · rw [dite_eq_right_of_eq_false (eq_false hm)] at h ⊢
      exact h
  | _, .imp φ ψ, X₁, X₂, Y₁, Y₂, hX, hY, v, xs, h => fun hφ₂ ↦
    evalTwo_mono_anti I ψ hX hY v xs (h (evalTwo_mono_anti I φ hY hX v xs hφ₂))
  | _, .all φ, X₁, X₂, Y₁, Y₂, hX, hY, v, xs, h => fun a ↦
    evalTwo_mono_anti I φ hX hY v (Fin.snoc xs a) (h a)

/-- Exact correspondence between three-valued Kleene evaluation (`Cslib.Logic.Kleene.Value`)
and the two-component approximating evaluation `(evalTwo I X Y, evalTwo I Y X)` when `X ≤ Y`. -/
theorem kleeneRealize_of_pair {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} {X Y : RelAssignment L M S} (hXY : X ≤ Y) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (kleeneRealize I (kleeneOfPair X Y) φ v xs = .true ↔ evalTwo I X Y φ v xs) ∧
      (kleeneRealize I (kleeneOfPair X Y) φ v xs ≠ .false ↔ evalTwo I Y X φ v xs)
  | _, .falsum, _, _ => by simp [kleeneRealize, evalTwo]
  | _, .equal t₁ t₂, v, xs => by
    simp only [kleeneRealize, evalTwo]
    by_cases h : @Term.realize L M I _ (Sum.elim v xs) t₁ =
        @Term.realize L M I _ (Sum.elim v xs) t₂ <;> simp [h]
  | _, .rel R ts, v, xs => by
    simp only [kleeneRealize, evalTwo]
    by_cases hm : (⟨_, R⟩ : RelSym L) ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true hm),
        dite_eq_left_of_eq_true (eq_true hm)]
      unfold kleeneOfPair
      by_cases hX : X ⟨⟨_, R⟩, hm⟩ (fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i))
      · have hY := hXY ⟨⟨_, R⟩, hm⟩ _ hX
        simp [hX, hY]
      · by_cases hY : Y ⟨⟨_, R⟩, hm⟩ (fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)) <;>
          simp [hX, hY]
    · rw [dite_eq_right_of_eq_false (eq_false hm), dite_eq_right_of_eq_false (eq_false hm),
        dite_eq_right_of_eq_false (eq_false hm)]
      by_cases hI : I.RelMap R (fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)) <;>
        simp [hI]
  | _, .imp φ ψ, v, xs => by
    have ihφ := kleeneRealize_of_pair I hXY φ v xs
    have ihψ := kleeneRealize_of_pair I hXY ψ v xs
    simp only [kleeneRealize, evalTwo]
    constructor
    · rw [Cslib.Logic.Kleene.Value.sup_eq_true_iff]
      cases h1 : kleeneRealize I (kleeneOfPair X Y) φ v xs <;>
        cases h2 : kleeneRealize I (kleeneOfPair X Y) ψ v xs <;>
        simp [h1, h2] at ihφ ihψ ⊢ <;> tauto
    · rw [ne_eq, Cslib.Logic.Kleene.Value.sup_eq_false_iff]
      cases h1 : kleeneRealize I (kleeneOfPair X Y) φ v xs <;>
        cases h2 : kleeneRealize I (kleeneOfPair X Y) ψ v xs <;>
        simp [h1, h2] at ihφ ihψ ⊢ <;> tauto
  | _, .all φ, v, xs => by
    have ih := fun a ↦ kleeneRealize_of_pair I hXY φ v (Fin.snoc xs a)
    simp only [kleeneRealize, evalTwo, kleeneAll]
    constructor
    · by_cases hall : ∀ a, kleeneRealize I (kleeneOfPair X Y) φ v (Fin.snoc xs a) = .true
      · rw [dite_eq_left_of_eq_true (eq_true hall)]
        exact ⟨fun _ a ↦ (ih a).1.mp (hall a), fun _ ↦ rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hall)]
        by_cases hex : ∃ a, kleeneRealize I (kleeneOfPair X Y) φ v (Fin.snoc xs a) = .false
        · rw [dite_eq_left_of_eq_true (eq_true hex)]
          simp only [reduceCtorEq, false_iff]
          exact fun h ↦ hall (fun a ↦ (ih a).1.mpr (h a))
        · rw [dite_eq_right_of_eq_false (eq_false hex)]
          simp only [reduceCtorEq, false_iff]
          exact fun h ↦ hall (fun a ↦ (ih a).1.mpr (h a))
    · by_cases hall : ∀ a, kleeneRealize I (kleeneOfPair X Y) φ v (Fin.snoc xs a) = .true
      · rw [dite_eq_left_of_eq_true (eq_true hall)]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        exact fun a ↦ (ih a).2.mp (by rw [hall a]; decide)
      · rw [dite_eq_right_of_eq_false (eq_false hall)]
        by_cases hex : ∃ a, kleeneRealize I (kleeneOfPair X Y) φ v (Fin.snoc xs a) = .false
        · rw [dite_eq_left_of_eq_true (eq_true hex)]
          simp only [ne_eq, not_true_eq_false, false_iff, not_forall]
          rcases hex with ⟨a, ha⟩
          exact ⟨a, fun h ↦ ((ih a).2.mpr h) ha⟩
        · rw [dite_eq_right_of_eq_false (eq_false hex)]
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
          exact fun a ↦ (ih a).2.mp (fun ha ↦ hex ⟨a, ha⟩)

/-- Approximating immediate consequence operator `Ψ_I^D(X, Y)` of a GID `D`:
positive occurrences of defined predicates use `X`, negative occurrences use `Y`. -/
def gidPsi {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M)
    (X Y : RelAssignment L M D.definedPreds) : RelAssignment L M D.definedPreds :=
  fun p xs ↦
    ∃ r ∈ D.rules, ∃ (h : r.arity = p.1.1), h ▸ r.head = p.1.2 ∧
      evalTwo I X Y r.body (fun i ↦ xs (Fin.cast h i)) Fin.elim0

/-- `gidPsi D I X Y` is monotone in `X` and antitone in `Y`. -/
theorem gidPsi_mono_anti {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) {X₁ X₂ Y₁ Y₂ : RelAssignment L M D.definedPreds}
    (hX : X₁ ≤ X₂) (hY : Y₂ ≤ Y₁) :
    gidPsi D I X₁ Y₁ ≤ gidPsi D I X₂ Y₂ := by
  intro p xs ⟨r, hr, hlen, hhead, hbody⟩
  exact ⟨r, hr, hlen, hhead, evalTwo_mono_anti I r.body hX hY _ _ hbody⟩

/-- Bundled monotone operator `X ↦ Ψ_I^D(X, Y)` for fixed `Y`. -/
def gidPsiHom {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (Y : RelAssignment L M D.definedPreds) :
    RelAssignment L M D.definedPreds →o RelAssignment L M D.definedPreds :=
  ⟨fun X ↦ gidPsi D I X Y, fun _ _ hX ↦ gidPsi_mono_anti D I hX (le_refl Y)⟩

/-- Stable (Gelfond–Lifschitz / Van Gelder) operator `S_I^D(Y) = lfp(X ↦ Ψ_I^D(X, Y))`. -/
noncomputable def gidStable {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (Y : RelAssignment L M D.definedPreds) :
    RelAssignment L M D.definedPreds :=
  (gidPsiHom D I Y).lfp

/-- The stable operator `S_I^D` is antitone. -/
theorem gidStable_anti {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    Antitone (gidStable D I) := by
  intro Y₁ Y₂ hY
  apply OrderHom.lfp_le
  calc
    gidPsiHom D I Y₂ (gidStable D I Y₁)
        ≤ gidPsiHom D I Y₁ (gidStable D I Y₁) := gidPsi_mono_anti D I (le_refl _) hY
    _ = gidStable D I Y₁ := (gidPsiHom D I Y₁).map_lfp

/-- Alternating monotone operator `X ↦ S_I^D(S_I^D(X))`. -/
noncomputable def gidAltOp {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    RelAssignment L M D.definedPreds →o RelAssignment L M D.definedPreds :=
  ⟨fun X ↦ gidStable D I (gidStable D I X),
    fun _ _ hX ↦ gidStable_anti D I (gidStable_anti D I hX)⟩

/-- Well-founded lower bound `W_t = lfp(S_I^D ∘ S_I^D)` (certainly true atoms). -/
noncomputable def wfLower {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) : RelAssignment L M D.definedPreds :=
  (gidAltOp D I).lfp

/-- Well-founded upper bound `W_p = S_I^D(W_t)` (possibly true / not certainly false atoms). -/
noncomputable def wfUpper {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) : RelAssignment L M D.definedPreds :=
  gidStable D I (wfLower D I)

theorem gidPsi_iff {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (X Y : RelAssignment L M D.definedPreds)
    (p : D.definedPreds) (xs : Fin p.1.1 → M) :
    gidPsi D I X Y p xs ↔
      ∃ r ∈ D.rules, ∃ (h : r.arity = p.1.1), h ▸ r.head = p.1.2 ∧
        evalTwo I X Y r.body (fun i ↦ xs (Fin.cast h i)) Fin.elim0 := by
  rfl

theorem gidPsiHom_apply {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (X Y : RelAssignment L M D.definedPreds) :
    gidPsiHom D I Y X = gidPsi D I X Y := by
  rfl

theorem gidStable_eq_lfp {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (Y : RelAssignment L M D.definedPreds) :
    gidStable D I Y = (gidPsiHom D I Y).lfp := by
  rfl

theorem gidAltOp_apply {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) (X : RelAssignment L M D.definedPreds) :
    gidAltOp D I X = gidStable D I (gidStable D I X) := by
  rfl

theorem wfLower_eq_lfp {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    wfLower D I = (gidAltOp D I).lfp := by
  rfl

theorem wfUpper_eq_stable_wfLower {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    wfUpper D I = gidStable D I (wfLower D I) := by
  rfl

/-- `W_t ≤ W_p` always holds for any GID `D` and structure `I`. -/
theorem wfLower_le_wfUpper {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    wfLower D I ≤ wfUpper D I := by
  apply OrderHom.lfp_le
  change gidStable D I (gidStable D I (gidStable D I (wfLower D I))) ≤ gidStable D I (wfLower D I)
  have hfix : gidStable D I (gidStable D I (wfLower D I)) = wfLower D I :=
    (gidAltOp D I).map_lfp
  rw [hfix]

/-- `W_p = gfp(S_I^D ∘ S_I^D)`. -/
theorem wfUpper_eq_gfp {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    wfUpper D I = (gidAltOp D I).gfp := by
  apply le_antisymm
  · apply OrderHom.le_gfp
    change gidStable D I (wfLower D I) ≤
      gidStable D I (gidStable D I (gidStable D I (wfLower D I)))
    have hfix : gidStable D I (gidStable D I (wfLower D I)) = wfLower D I :=
      (gidAltOp D I).map_lfp
    rw [hfix]
  · have hfixG : gidStable D I (gidStable D I (gidAltOp D I).gfp) = (gidAltOp D I).gfp :=
      (gidAltOp D I).map_gfp
    have hle : wfLower D I ≤ gidStable D I (gidAltOp D I).gfp := by
      apply OrderHom.lfp_le
      change gidStable D I (gidStable D I (gidStable D I (gidAltOp D I).gfp)) ≤
        gidStable D I (gidAltOp D I).gfp
      rw [hfixG]
    calc
      (gidAltOp D I).gfp = gidStable D I (gidStable D I (gidAltOp D I).gfp) := hfixG.symm
      _ ≤ gidStable D I (wfLower D I) := gidStable_anti D I hle

/-- Key fixpoint identity: the alternating fixpoint lower bound `W_t = lfp(S ∘ S)` equals
the least fixpoint of the single-step nested operator `X ↦ Ψ_I^D(X, S_I^D(X))`. -/
theorem wfLower_eq_lfp_psi_stable {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    wfLower D I =
      OrderHom.lfp
        ⟨fun X ↦ gidPsi D I X (gidStable D I X),
          fun _ _ hX ↦ gidPsi_mono_anti D I hX (gidStable_anti D I hX)⟩ := by
  set F : RelAssignment L M D.definedPreds →o RelAssignment L M D.definedPreds :=
    ⟨fun X ↦ gidPsi D I X (gidStable D I X),
      fun _ _ hX ↦ gidPsi_mono_anti D I hX (gidStable_anti D I hX)⟩
  apply le_antisymm
  · apply OrderHom.lfp_le
    change gidStable D I (gidStable D I F.lfp) ≤ F.lfp
    apply OrderHom.lfp_le
    exact F.map_lfp.le
  · apply OrderHom.lfp_le
    change gidPsi D I (wfLower D I) (gidStable D I (wfLower D I)) ≤ wfLower D I
    have hfix : wfLower D I = gidStable D I (gidStable D I (wfLower D I)) :=
      (gidAltOp D I).map_lfp.symm
    have hpsi := (gidPsiHom D I (gidStable D I (wfLower D I))).map_lfp
    change gidPsi D I (gidStable D I (gidStable D I (wfLower D I)))
      (gidStable D I (wfLower D I)) = gidStable D I (gidStable D I (wfLower D I)) at hpsi
    rw [← hfix] at hpsi
    exact hpsi.le

/-- A GID `D` is total on structure `I` if its well-founded model is two-valued (`W_t = W_p`). -/
def GID.IsTotalOn {L : Language.{u, v}} {M : Type w} (D : GID L) (I : L.Structure M) : Prop :=
  wfLower D I = wfUpper D I

theorem GID.isTotalOn_iff {L : Language.{u, v}} {M : Type w} (D : GID L) (I : L.Structure M) :
    D.IsTotalOn I ↔ wfLower D I = wfUpper D I :=
  Iff.rfl

/-- Model of a GID `D` (`main.tex:257`): `I` is a two-valued well-founded model of `D`, i.e.,
`I|_{def(D)} = W_t = W_p`. -/
def GID.Models {L : Language.{u, v}} {M : Type w} (I : L.Structure M) (D : GID L) : Prop :=
  restrictRel I D.definedPreds = wfLower D I ∧ wfLower D I = wfUpper D I

theorem GID.models_iff {L : Language.{u, v}} {M : Type w} (I : L.Structure M) (D : GID L) :
    D.Models I ↔ restrictRel I D.definedPreds = wfLower D I ∧ wfLower D I = wfUpper D I :=
  Iff.rfl

/-- An FO(ID) theory consists of a set of FO sentences and a set of GIDs (`main.tex:256`). -/
structure FOIDTheory (L : Language.{u, v}) : Type (max u v) where
  /-- First-order sentences of the theory. -/
  sentences : Set L.Sentence
  /-- Generalized inductive definitions of the theory. -/
  defs : Set (GID L)

/-- Model of an FO(ID) theory (`main.tex:257`): `I` satisfies every FO sentence and every GID. -/
def FOIDTheory.Models {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (T : FOIDTheory L) : Prop :=
  (∀ φ ∈ T.sentences, @Sentence.Realize L M I φ) ∧
  (∀ D ∈ T.defs, D.Models I)

theorem FOIDTheory.models_iff {L : Language.{u, v}} {M : Type w}
    (I : L.Structure M) (T : FOIDTheory L) :
    T.Models I ↔ (∀ φ ∈ T.sentences, @Sentence.Realize L M I φ) ∧ (∀ D ∈ T.defs, D.Models I) :=
  Iff.rfl

/-! ### Definition 3.3: Extended Vocabulary `Σ'` and Translation `Δ_D` -/

/-- Extended vocabulary `Σ' = Σ ∪ { P^¬ | P ∈ S }` introducing a fresh negated-copy predicate
symbol `P^¬` of the same arity for every predicate `P ∈ S` (Definition 3.3, `main.tex:270`). -/
abbrev extendNeg (L : Language.{u, v}) (S : Set (RelSym L)) : Language.{u, v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ {R : L.Relations n // (⟨n, R⟩ : RelSym L) ∈ S}

/-- Canonical vocabulary embedding `Σ ↪ Σ'`. -/
abbrev extendNegEmb (L : Language.{u, v}) (S : Set (RelSym L)) :
    L →ᴸ extendNeg L S where
  onFunction _ f := f
  onRelation _ R := Sum.inl R

theorem extendNegEmb_onRelation {L : Language.{u, v}} (S : Set (RelSym L))
    {n : ℕ} (R : L.Relations n) :
    (extendNegEmb L S).onRelation R = Sum.inl R := rfl

/-- Polarity-aware substitution for Definition 3.3 (`main.tex:270`):
when `pol = true` (top-level `φ̄`), replaces each negative occurrence `P(t̄)` of `P ∈ S` by
`¬ P^¬(t̄)`. -/
noncomputable def substPol {L : Language.{u, v}} {α : Type*} (S : Set (RelSym L)) :
    ∀ {n : ℕ}, Bool → L.BoundedFormula α n → (extendNeg L S).BoundedFormula α n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ =>
    .equal ((extendNegEmb L S).onTerm t₁) ((extendNegEmb L S).onTerm t₂)
  | _, pol, .rel R ts =>
    let ts' := fun i ↦ (extendNegEmb L S).onTerm (ts i)
    @dite _ (pol = false ∧ (⟨_, R⟩ : RelSym L) ∈ S) (Classical.propDecidable _)
      (fun h ↦ ∼ (BoundedFormula.rel (Sum.inr ⟨R, h.2⟩ : (extendNeg L S).Relations _) ts'))
      (fun _ ↦ BoundedFormula.rel (Sum.inl R : (extendNeg L S).Relations _) ts')
  | _, pol, .imp φ ψ => (substPol S (!pol) φ).imp (substPol S pol ψ)
  | _, pol, .all φ => (substPol S pol φ).all

/-- Definition 3.3 (`main.tex:270`): `φ̄`, obtained from `φ` by substituting each negative
occurrence `P(t̄)` of `P ∈ S` by `¬ P^¬(t̄)`. -/
noncomputable def substNeg {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (S : Set (RelSym L)) (φ : L.BoundedFormula α n) : (extendNeg L S).BoundedFormula α n :=
  substPol S true φ

private theorem sigma_inl_ne_inr {L : Language.{u, v}} {S : Set (RelSym L)}
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂} {h₂ : (⟨n₂, R₂⟩ : RelSym L) ∈ S} :
    (⟨n₁, (Sum.inl R₁ : (extendNeg L S).Relations n₁)⟩ : RelSym (extendNeg L S)) ≠
      ⟨n₂, (Sum.inr ⟨R₂, h₂⟩ : (extendNeg L S).Relations n₂)⟩ := by
  intro he
  cases he

private theorem sigma_inl_inj {L : Language.{u, v}} {S : Set (RelSym L)}
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂}
    (he : (⟨n₁, (Sum.inl R₁ : (extendNeg L S).Relations n₁)⟩ : RelSym (extendNeg L S)) =
      ⟨n₂, (Sum.inl R₂ : (extendNeg L S).Relations n₂)⟩) :
    (⟨n₁, R₁⟩ : RelSym L) = ⟨n₂, R₂⟩ := by
  cases he
  rfl

/-- Every predicate `P` and `P^¬` (`P ∈ S`) occurs only with polarity `pol` in
`substPol S pol φ`. -/
theorem occursWithPol_substPol_not_flip {L : Language.{u, v}} {α : Type*} (S : Set (RelSym L))
    {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (pol : Bool) (p : RelSym (extendNeg L S)),
      (∃ (q : RelSym L) (hq : q ∈ S),
        p = ⟨q.1, Sum.inl q.2⟩ ∨ p = ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩) →
      ¬ OccursWithPol (substPol S pol φ) (!pol) p := by
  induction φ with
  | falsum =>
    intro _ _ _ h
    rw [substPol, occursWithPol_falsum] at h
    exact h
  | equal _ _ =>
    intro _ _ _ h
    rw [substPol, occursWithPol_equal] at h
    exact h
  | rel R ts =>
    intro pol p hp hocc
    simp only [substPol] at hocc
    by_cases hc : pol = false ∧ (⟨_, R⟩ : RelSym L) ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at hocc
      rw [occursWithPol_not, Bool.not_not, occursWithPol_rel] at hocc
      exact Bool.false_ne_true (hc.1.symm.trans hocc.1)
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at hocc
      rw [occursWithPol_rel] at hocc
      rcases hocc with ⟨hpol, hpEq⟩
      cases pol
      · rcases hp with ⟨q, hq, h1 | h2⟩
        · have hRq : (⟨_, R⟩ : RelSym L) = q := sigma_inl_inj (hpEq.symm.trans h1)
          exact hc ⟨rfl, hRq ▸ hq⟩
        · exact sigma_inl_ne_inr (hpEq.symm.trans h2)
      · cases hpol
  | imp φ ψ ihφ ihψ =>
    intro pol p hp hocc
    simp only [substPol, occursWithPol_imp] at hocc
    rcases hocc with h1 | h2
    · exact ihφ (!pol) p hp h1
    · exact ihψ pol p hp h2
  | all φ ih =>
    intro pol p hp hocc
    rw [substPol, occursWithPol_all] at hocc
    exact ih pol p hp hocc

/-- Every predicate symbol occurring in `substPol S pol φ` outside `S ∪ S^¬` comes from `Sum.inl q`
where `q` occurs in `φ`. -/
theorem occursRel_substPol_of_not_mem {L : Language.{u, v}} {α : Type*} (S : Set (RelSym L))
    {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (pol : Bool) (r : RelSym (extendNeg L S)),
      (∀ (q : RelSym L) (hq : q ∈ S),
        r ≠ ⟨q.1, Sum.inl q.2⟩ ∧ r ≠ ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩) →
      OccursRel (substPol S pol φ) r →
      ∃ q : RelSym L, OccursRel φ q ∧ (⟨q.1, Sum.inl q.2⟩ : RelSym (extendNeg L S)) = r := by
  induction φ with
  | falsum =>
    intro _ _ _ h
    rw [occursRel_iff] at h
    rcases h with h | h <;> rw [substPol, occursWithPol_falsum] at h <;> exact False.elim h
  | equal _ _ =>
    intro _ _ _ h
    rw [occursRel_iff] at h
    rcases h with h | h <;> rw [substPol, occursWithPol_equal] at h <;> exact False.elim h
  | rel R ts =>
    intro pol r hr h
    rw [occursRel_iff] at h
    by_cases hc : pol = false ∧ (⟨_, R⟩ : RelSym L) ∈ S
    · rcases h with h | h <;>
        simp only [substPol, dite_eq_left_of_eq_true (eq_true hc),
          occursWithPol_not, occursWithPol_rel] at h
      · exact False.elim ((hr ⟨_, R⟩ hc.2).2 h.2)
      · exact False.elim ((hr ⟨_, R⟩ hc.2).2 h.2)
    · rcases h with h | h <;>
        simp only [substPol, dite_eq_right_of_eq_false (eq_false hc), occursWithPol_rel] at h
      · exact ⟨⟨_, R⟩,
          (occursRel_iff ..).mpr (Or.inl ((occursWithPol_rel ..).mpr ⟨rfl, rfl⟩)), h.2.symm⟩
      · exact False.elim (Bool.false_ne_true h.1)
  | imp φ ψ ihφ ihψ =>
    intro pol r hr h
    rw [occursRel_iff] at h
    have hLift : ∀ {q : RelSym L}, OccursRel φ q ∨ OccursRel ψ q → OccursRel (φ ⟹ ψ) q := by
      intro q hq
      rw [occursRel_iff, occursWithPol_imp, occursWithPol_imp]
      rcases hq with hq | hq
      · rcases (occursRel_iff ..).mp hq with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl (Or.inl h2)
      · rcases (occursRel_iff ..).mp hq with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)
    rcases h with h | h <;> rw [substPol, occursWithPol_imp] at h
    · rcases h with h1 | h2
      · rcases ihφ (!pol) r hr ((occursRel_iff ..).mpr (Or.inr h1)) with ⟨q, hq, rfl⟩
        exact ⟨q, hLift (Or.inl hq), rfl⟩
      · rcases ihψ pol r hr ((occursRel_iff ..).mpr (Or.inl h2)) with ⟨q, hq, rfl⟩
        exact ⟨q, hLift (Or.inr hq), rfl⟩
    · rcases h with h1 | h2
      · rcases ihφ (!pol) r hr ((occursRel_iff ..).mpr (Or.inl h1)) with ⟨q, hq, rfl⟩
        exact ⟨q, hLift (Or.inl hq), rfl⟩
      · rcases ihψ pol r hr ((occursRel_iff ..).mpr (Or.inr h2)) with ⟨q, hq, rfl⟩
        exact ⟨q, hLift (Or.inr hq), rfl⟩
  | all φ ih =>
    intro pol r hr h
    rw [occursRel_iff] at h
    have hLift : ∀ {q : RelSym L}, OccursRel φ q → OccursRel (∀' φ) q := by
      intro q hq
      rw [occursRel_iff, occursWithPol_all, occursWithPol_all]
      exact (occursRel_iff ..).mp hq
    rcases h with h | h <;> rw [substPol, occursWithPol_all] at h
    · rcases ih pol r hr ((occursRel_iff ..).mpr (Or.inl h)) with ⟨q, hq, rfl⟩
      exact ⟨q, hLift hq, rfl⟩
    · rcases ih pol r hr ((occursRel_iff ..).mpr (Or.inr h)) with ⟨q, hq, rfl⟩
      exact ⟨q, hLift hq, rfl⟩

private theorem substPol_onTerm_realize {L : Language.{u, v}} {M : Type w} {α : Type*}
    {S : Set (RelSym L)} (I : L.Structure M) (I' : (extendNeg L S).Structure M)
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I'.funMap f xs = I.funMap f xs)
    (v : α → M) (t : L.Term α) :
    @Term.realize (extendNeg L S) M I' α v ((extendNegEmb L S).onTerm t) =
      @Term.realize L M I α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.realize, extendNegEmb]
    rw [hf]
    congr 1
    funext i
    exact ih i

/-- Key semantic bridge for Definition 3.3: if `I'` extends `I` on `Σ \ S`, interprets
`P ∈ S` as `X`, and interprets `P^¬` as `¬ Y`, then `substPol S true φ` evaluates to
`evalTwo I X Y φ` and `substPol S false φ` evaluates to `evalTwo I Y X φ`. -/
theorem realize_substPol {L : Language.{u, v}} {M : Type w} {α : Type*}
    {S : Set (RelSym L)} (I : L.Structure M) (I' : (extendNeg L S).Structure M)
    (X Y : RelAssignment L M S)
    (hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I'.funMap f xs = I.funMap f xs)
    (hopen : ∀ {k} (R : L.Relations k), (⟨k, R⟩ : RelSym L) ∉ S →
      ∀ xs, I'.RelMap (Sum.inl R) xs ↔ I.RelMap R xs)
    (hpos : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ S),
      ∀ xs, I'.RelMap (Sum.inl R) xs ↔ X ⟨⟨k, R⟩, h⟩ xs)
    (hneg : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ S),
      ∀ xs, I'.RelMap (Sum.inr ⟨R, h⟩) xs ↔ ¬ Y ⟨⟨k, R⟩, h⟩ xs)
    {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (pol : Bool) (v : α → M) (xs : Fin n → M),
      @BoundedFormula.Realize (extendNeg L S) M I' α n (substPol S pol φ) v xs ↔
        (if pol then evalTwo I X Y φ v xs else evalTwo I Y X φ v xs) := by
  induction φ with
  | falsum => intro pol _ _; cases pol <;> simp [substPol, evalTwo, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro pol v xs
    simp only [substPol, BoundedFormula.Realize, evalTwo,
      substPol_onTerm_realize I I' hf]
    cases pol <;> rfl
  | rel R ts =>
    intro pol v xs
    simp only [substPol]
    have hts : (fun i ↦ @Term.realize (extendNeg L S) M I' _ (Sum.elim v xs)
        ((extendNegEmb L S).onTerm (ts i))) =
        (fun i ↦ @Term.realize L M I _ (Sum.elim v xs) (ts i)) := by
      funext i; exact substPol_onTerm_realize I I' hf _ (ts i)
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, evalTwo]
      by_cases hm : (⟨_, R⟩ : RelSym L) ∈ S
      · rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hm⟩),
          dite_eq_left_of_eq_true (eq_true hm),
          BoundedFormula.realize_not]
        simp only [BoundedFormula.Realize, hts, hneg R hm, Classical.not_not]
      · rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hm h.2)),
          dite_eq_right_of_eq_false (eq_false hm)]
        simp only [BoundedFormula.Realize, hts, hopen R hm]
    · simp only [↓reduceIte, evalTwo]
      rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ Bool.noConfusion h.1))]
      simp only [BoundedFormula.Realize, hts]
      by_cases hm : (⟨_, R⟩ : RelSym L) ∈ S
      · rw [dite_eq_left_of_eq_true (eq_true hm), hpos R hm]
      · rw [dite_eq_right_of_eq_false (eq_false hm), hopen R hm]
  | imp φ ψ ihφ ihψ =>
    intro pol v xs
    simp only [substPol, BoundedFormula.Realize, evalTwo]
    rw [ihφ (!pol) v xs, ihψ pol v xs]
    cases pol <;> rfl
  | all φ ih =>
    intro pol v xs
    simp only [substPol, BoundedFormula.Realize, evalTwo]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact forall_congr' (fun a ↦ by simpa using ih false v (Fin.snoc xs a))
    · simp only [↓reduceIte]
      exact forall_congr' (fun a ↦ by simpa using ih true v (Fin.snoc xs a))

namespace GID

/-- Rule set `R_D = { ∀ x̄ (P(x̄) ← φ_P̄[x̄]) | P ∈ def(D) }` of Definition 3.3. -/
noncomputable def posRules {L : Language.{u, v}} (D : GID L) :
    List (Rule (extendNeg L D.definedPreds)) :=
  D.rules.map (fun r ↦ ⟨r.arity, Sum.inl r.head, substNeg D.definedPreds r.body⟩)

/-- Rule set `R_D^¬ = { ∀ x̄ (P^¬(x̄) ← (¬ φ_P)̄[x̄]) | P ∈ def(D) }` of Definition 3.3. -/
noncomputable def negRules {L : Language.{u, v}} (D : GID L) :
    List (Rule (extendNeg L D.definedPreds)) :=
  D.rules.attach.map (fun ⟨r, hr⟩ ↦
    ⟨r.arity, Sum.inr ⟨r.head, ⟨r, hr, rfl⟩⟩, substNeg D.definedPreds (∼ r.body)⟩)

/-- Inner GFD `⌈ R_D^¬ ⌉` of Definition 3.3 (`main.tex:270`). -/
noncomputable def negGFD {L : Language.{u, v}} (D : GID L) :
    FixpointDef (extendNeg L D.definedPreds) :=
  .mk .gfp D.negRules []

/-- Definition 3.3 (`main.tex:270`): the alternating least fixpoint definition
`Δ_D = ⌊ R_D, ⌈ R_D^¬ ⌉ ⌋` over `Σ' = extendNeg L D.definedPreds`. -/
noncomputable def toFD {L : Language.{u, v}} (D : GID L) :
    FixpointDef (extendNeg L D.definedPreds) :=
  .mk .lfp D.posRules [D.negGFD]

theorem toFD_localPreds_iff {L : Language.{u, v}} (D : GID L)
    (p : RelSym (extendNeg L D.definedPreds)) :
    p ∈ D.toFD.localPreds ↔ ∃ (q : RelSym L), q ∈ D.definedPreds ∧ p = ⟨q.1, Sum.inl q.2⟩ := by
  rw [FixpointDef.mem_localPreds_iff]
  constructor
  · rintro ⟨r', hr', rfl⟩
    simp only [toFD, FixpointDef.rules_mk, posRules, List.mem_map] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    exact ⟨r.headSym, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨⟨r.arity, Sum.inl r.head, substNeg D.definedPreds r.body⟩,
      List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩

theorem negGFD_definedPreds_iff {L : Language.{u, v}} (D : GID L)
    (p : RelSym (extendNeg L D.definedPreds)) :
    p ∈ D.negGFD.definedPreds ↔
      ∃ (q : RelSym L) (hq : q ∈ D.definedPreds), p = ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩ := by
  unfold negGFD
  rw [FixpointDef.mem_definedPreds_mk]
  simp only [List.not_mem_nil, false_and, exists_false, or_false, negRules, List.mem_map,
    List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r.headSym, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨r, hr, hreq⟩
    cases hreq
    exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩

theorem toFD_definedPreds_iff {L : Language.{u, v}} (D : GID L)
    (p : RelSym (extendNeg L D.definedPreds)) :
    p ∈ D.toFD.definedPreds ↔
      ∃ (q : RelSym L) (hq : q ∈ D.definedPreds),
        p = ⟨q.1, Sum.inl q.2⟩ ∨ p = ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩ := by
  unfold toFD
  rw [FixpointDef.mem_definedPreds_mk]
  simp only [List.mem_singleton, exists_eq_left]
  rw [negGFD_definedPreds_iff]
  constructor
  · rintro (h1 | ⟨q, hq, hp⟩)
    · have hloc : p ∈ D.toFD.localPreds := (FixpointDef.mem_localPreds_iff ..).mpr h1
      rcases (toFD_localPreds_iff D p).mp hloc with ⟨q, hq, hp⟩
      exact ⟨q, hq, Or.inl hp⟩
    · exact ⟨q, hq, Or.inr hp⟩
  · rintro ⟨q, hq, h1 | h2⟩
    · left
      exact (FixpointDef.mem_localPreds_iff ..).mp ((toFD_localPreds_iff D p).mpr ⟨q, hq, h1⟩)
    · right; exact ⟨q, hq, h2⟩

/-- `Δ_D` is a well-formed fixpoint definition (Definition 2.1). -/
theorem toFD_wellFormed {L : Language.{u, v}} (D : GID L) : D.toFD.WellFormed := by
  have hnegWF : D.negGFD.WellFormed := by
    unfold negGFD
    rw [FixpointDef.wellFormed_mk]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro p hp hocc
    rw [FixpointDef.occursWithPol_mk] at hocc
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hocc
    rcases hocc with ⟨r', hr', hpol⟩
    simp only [negRules, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    have hp' : ∃ (q : RelSym L) (hq : q ∈ D.definedPreds),
        p = ⟨q.1, Sum.inl q.2⟩ ∨ p = ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩ := by
      rcases (negGFD_definedPreds_iff D p).mp hp with ⟨q, hq, hpeq⟩
      exact ⟨q, hq, Or.inr hpeq⟩
    exact occursWithPol_substPol_not_flip D.definedPreds (∼ r.body) true p hp' hpol
  unfold toFD
  rw [FixpointDef.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact hnegWF
  · intro p hp hocc
    have hp' := (toFD_definedPreds_iff D p).mp hp
    rw [FixpointDef.occursWithPol_mk] at hocc
    rcases hocc with ⟨r', hr', hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [posRules, List.mem_map] at hr'
      rcases hr' with ⟨r, _, rfl⟩
      exact occursWithPol_substPol_not_flip D.definedPreds r.body true p hp' hpol
    · simp only [List.mem_singleton] at hd; subst hd
      unfold negGFD at hpol
      rw [FixpointDef.occursWithPol_mk] at hpol
      rcases hpol with ⟨r', hr', hpol⟩ | ⟨d', hd', _⟩
      · simp only [negRules, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr'
        rcases hr' with ⟨r, _, rfl⟩
        exact occursWithPol_substPol_not_flip D.definedPreds (∼ r.body) true p hp' hpol
      · cases hd'
  · intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]
    intro p h1 h2
    rcases (toFD_localPreds_iff D p).mp h1 with ⟨_, _, hp1⟩
    rcases (negGFD_definedPreds_iff D p).mp h2 with ⟨_, _, hp2⟩
    exact sigma_inl_ne_inr (hp1.symm.trans hp2)
  · intro d hd p hp
    simp only [List.mem_singleton] at hd; subst hd
    rw [FixpointDef.mem_openPreds_iff] at hp
    rcases hp with ⟨hocc, hnotdef⟩
    by_cases hloc : p ∈ D.toFD.localPreds
    · exact Or.inr hloc
    · left
      rw [FixpointDef.mem_openPreds_iff]
      refine ⟨(FixpointDef.occursPred_mk ..).mpr
        (Or.inr ⟨D.negGFD, List.mem_singleton_self _, hocc⟩), ?_⟩
      rw [FixpointDef.mem_definedPreds_mk]
      rintro (h1 | ⟨d', hd', h2⟩)
      · exact hloc ((FixpointDef.mem_localPreds_iff ..).mpr h1)
      · simp only [List.mem_singleton] at hd'; subst hd'; exact hnotdef h2

/-- Helper constructing an extended `(extendNeg L S)`-structure from `I` by interpreting
each `P^¬` as the complement of `P^I`. -/
@[instance_reducible]
def liftStructure {L : Language.{u, v}} {M : Type w} (S : Set (RelSym L))
    (I : L.Structure M) : (extendNeg L S).Structure M where
  funMap f xs := I.funMap f xs
  RelMap R xs :=
    match R with
    | Sum.inl R₀ => I.RelMap R₀ xs
    | Sum.inr ⟨R₀, _⟩ => ¬ I.RelMap R₀ xs

@[simp]
theorem liftStructure_funMap {L : Language.{u, v}} {M : Type w} (S : Set (RelSym L))
    (I : L.Structure M) {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (liftStructure S I).funMap f xs = I.funMap f xs := by rfl

@[simp]
theorem liftStructure_relMap_inl {L : Language.{u, v}} {M : Type w} (S : Set (RelSym L))
    (I : L.Structure M) {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (liftStructure S I).RelMap (Sum.inl R) xs = I.RelMap R xs := by rfl

@[simp]
theorem liftStructure_relMap_inr {L : Language.{u, v}} {M : Type w} (S : Set (RelSym L))
    (I : L.Structure M) {n : ℕ} (R : L.Relations n) (hR : (⟨n, R⟩ : RelSym L) ∈ S)
    (xs : Fin n → M) :
    (liftStructure S I).RelMap (Sum.inr ⟨R, hR⟩) xs = ¬ I.RelMap R xs := by rfl

/-- A GID `D` has unique heads if every defined predicate has at most one rule in `D`
(the WLOG convention of Section 2.1, `main.tex:140`). -/
def HasUniqueHeads {L : Language.{u, v}} (D : GID L) : Prop :=
  FixpointDef.HasUniqueHeads D.rules

theorem hasUniqueHeads_iff {L : Language.{u, v}} (D : GID L) :
    D.HasUniqueHeads ↔ (D.rules.map Rule.headSym).Nodup :=
  FixpointDef.hasUniqueHeads_iff D.rules

/-- Every open predicate of `D.toFD` is of the form `Sum.inl q` for some `q ∈ D.openPreds`. -/
theorem toFD_openPreds_subset {L : Language.{u, v}} (D : GID L)
    (p : RelSym (extendNeg L D.definedPreds)) (hp : p ∈ D.toFD.openPreds) :
    ∃ q : RelSym L, q ∈ D.openPreds ∧ (⟨q.1, Sum.inl q.2⟩ : RelSym _) = p := by
  rw [FixpointDef.mem_openPreds_iff] at hp
  rcases hp with ⟨hocc, hnotdef⟩
  have hnotL : ∀ (q : RelSym L) (hq : q ∈ D.definedPreds),
      p ≠ ⟨q.1, Sum.inl q.2⟩ ∧ p ≠ ⟨q.1, Sum.inr ⟨q.2, hq⟩⟩ := fun q hq ↦
    ⟨fun h ↦ hnotdef ((toFD_definedPreds_iff D p).mpr ⟨q, hq, Or.inl h⟩),
     fun h ↦ hnotdef ((toFD_definedPreds_iff D p).mpr ⟨q, hq, Or.inr h⟩)⟩
  unfold toFD at hocc
  rw [FixpointDef.occursPred_mk] at hocc
  rcases hocc with ⟨r', hr', rfl | hrel⟩ | ⟨d, hd, hocc⟩
  · exact False.elim (hnotdef ((FixpointDef.mem_definedPreds_mk ..).mpr (Or.inl ⟨r', hr', rfl⟩)))
  · simp only [posRules, List.mem_map] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    rcases occursRel_substPol_of_not_mem D.definedPreds r.body true p hnotL hrel with ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨r, hr, Or.inr hq⟩, fun hqd ↦ (hnotL q hqd).1 rfl⟩, rfl⟩
  · simp only [List.mem_singleton] at hd; subst hd
    unfold negGFD at hocc
    rw [FixpointDef.occursPred_mk] at hocc
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hocc
    rcases hocc with ⟨r', hr', rfl | hrel⟩
    · exact False.elim (hnotdef (FixpointDef.subdef_definedPreds_subset
        (List.mem_singleton_self _)
        ((FixpointDef.mem_definedPreds_mk ..).mpr (Or.inl ⟨r', hr', rfl⟩))))
    · simp only [negRules, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩
      rcases occursRel_substPol_of_not_mem D.definedPreds (∼ r.body) true p hnotL hrel with
        ⟨q, hq, rfl⟩
      have hq' : OccursRel r.body q := by
        rw [occursRel_iff] at hq ⊢
        rcases hq with h1 | h2
        · exact Or.inr ((occursWithPol_not r.body true q).mp h1)
        · exact Or.inl ((occursWithPol_not r.body false q).mp h2)
      exact ⟨q, ⟨⟨r, hr, Or.inr hq'⟩, fun hqd ↦ (hnotL q hqd).1 rfl⟩, rfl⟩

/-- For a GID `D` with unique heads, `Δ_D = ⌊ R_D, ⌈ R_D^¬ ⌉ ⌋` computes the exact
three-valued well-founded model `(W_t, W_p^c)`:
- `(fdVal D.toFD I') (inl P) = wfLower D I P`, and
- `(fdVal D.toFD I') (inr P) = ¬ wfUpper D I P`. -/
theorem toFD_val_eq_wfModel {L : Language.{u, v}} {M : Type w}
    (D : GID L) (huniq : D.HasUniqueHeads) (I : L.Structure M)
    (I' : (extendNeg L D.definedPreds).Structure M)
    (hreduct : reductStructure (extendNegEmb L D.definedPreds) I' = I) :
    (∀ (p : D.definedPreds) (xs : Fin p.1.1 → M),
      FixpointDef.fdVal D.toFD I'
        ⟨⟨p.1.1, Sum.inl p.1.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩ xs ↔
      wfLower D I p xs) ∧
    (∀ (p : D.definedPreds) (xs : Fin p.1.1 → M),
      FixpointDef.fdVal D.toFD I'
        ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩ xs ↔
      ¬ wfUpper D I p xs) := by
  have hf : ∀ {k} (f : L.Functions k) (xs : Fin k → M), I'.funMap f xs = I.funMap f xs := by
    intro k f xs
    rw [← hreduct]
    exact (reductStructure_funMap (extendNegEmb L D.definedPreds) I' f xs).symm
  have hrelInl : ∀ {k} (R : L.Relations k) (xs : Fin k → M),
      I'.RelMap (Sum.inl R) xs ↔ I.RelMap R xs := by
    intro k R xs
    rw [← hreduct]
    exact iff_of_eq (reductStructure_relMap (extendNegEmb L D.definedPreds) I' R xs).symm
  have hWF := D.toFD_wellFormed
  have hnegWF : D.negGFD.WellFormed :=
    ((FixpointDef.wellFormed_mk ..).mp hWF).1 D.negGFD (List.mem_singleton_self _)
  let toNeg : RelAssignment L M D.definedPreds →
      RelAssignment (extendNeg L D.definedPreds) M D.negGFD.definedPreds :=
    fun Y q xs ↦
      match q with
      | ⟨⟨n, Sum.inr ⟨R, hR⟩⟩, _⟩ => ¬ Y ⟨⟨n, R⟩, hR⟩ xs
      | ⟨⟨_, Sum.inl _⟩, hq⟩ =>
        False.elim (by
          rcases (negGFD_definedPreds_iff D _).mp hq with ⟨_, _, he⟩
          exact sigma_inl_ne_inr he)
  let fromNeg : RelAssignment (extendNeg L D.definedPreds) M D.negGFD.definedPreds →
      RelAssignment L M D.definedPreds :=
    fun K p xs ↦
      ¬ K ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩,
        (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ xs
  have hfromTo : ∀ Y, fromNeg (toNeg Y) = Y := by
    intro Y; funext ⟨⟨n, R⟩, hR⟩ xs; exact propext Classical.not_not
  have htoFrom : ∀ K, toNeg (fromNeg K) = K := by
    intro K; funext ⟨⟨n, R⟩, hR⟩ xs
    cases R with
    | inl R₀ =>
      exfalso
      rcases (negGFD_definedPreds_iff D _).mp hR with ⟨_, _, he⟩
      exact sigma_inl_ne_inr he
    | inr R₀ => exact propext Classical.not_not
  have hruleEq : ∀ {r₁ r₂ : Rule L}, r₁ ∈ D.rules → r₂ ∈ D.rules →
      r₁.headSym = r₂.headSym → r₁ = r₂ := by
    have hnodup : (D.rules.map Rule.headSym).Nodup :=
      (FixpointDef.hasUniqueHeads_iff D.rules).mp huniq
    generalize D.rules = rs at hnodup
    intro r₁ r₂ hr₁ hr₂ heq
    induction rs with
    | nil => cases hr₁
    | cons r rs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;>
        rcases List.mem_cons.mp hr₂ with rfl | hr₂'
      · rfl
      · exfalso; exact hnodup.1 ⟨r₂, hr₂', heq.symm⟩
      · exfalso; exact hnodup.1 ⟨r₁, hr₁', heq⟩
      · exact ih hnodup.2 hr₁' hr₂'
  let extLoc : RelAssignment L M D.definedPreds →
      RelAssignment (extendNeg L D.definedPreds) M D.toFD.localPreds :=
    fun X q xs ↦
      match q with
      | ⟨⟨n, Sum.inl R⟩, hq⟩ =>
        X ⟨⟨n, R⟩, by
          rcases (toFD_localPreds_iff D _).mp hq with ⟨_, hq', he⟩
          exact sigma_inl_inj he ▸ hq'⟩ xs
      | ⟨⟨_, Sum.inr _⟩, hq⟩ =>
        False.elim (by
          rcases (toFD_localPreds_iff D _).mp hq with ⟨_, _, he⟩
          exact sigma_inl_ne_inr he.symm)
  have hInnerStep : ∀ (X : RelAssignment L M D.definedPreds)
      (K : RelAssignment (extendNeg L D.definedPreds) M D.negGFD.definedPreds)
      (p : D.definedPreds) (xs : Fin p.1.1 → M),
      FixpointDef.fdOpFun D.negGFD (overrideStructure I' (extLoc X)) K
        ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ xs ↔
      ¬ gidPsi D I (fromNeg K) X p xs := by
    intro X K p xs
    have hloc : (⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩ : RelSym (extendNeg L D.definedPreds)) ∈
        D.negGFD.localPreds := by
      rw [FixpointDef.mem_localPreds_iff]
      rcases p with ⟨⟨n, P⟩, ⟨r, hr, hreq⟩⟩
      cases hreq
      exact ⟨⟨r.arity, Sum.inr ⟨r.head, ⟨r, hr, rfl⟩⟩, substNeg D.definedPreds (∼ r.body)⟩,
        List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl⟩
    have h1 := FixpointDef.fdOpFun_local (k := .gfp) (rs := D.negRules) (ds := [])
      (overrideStructure I' (extLoc X)) K
      ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ hloc xs
    change FixpointDef.fdOpFun (.mk .gfp D.negRules []) (overrideStructure I' (extLoc X)) K
      ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ xs ↔ _
    rw [h1]
    set S_eval := withRelValuation (overrideStructure I' (extLoc X))
      (overrideRelValuation
        (FixpointDef.applySubdefsVal [] (toRelValuation (overrideStructure I' (extLoc X)))
          (overrideStructure (overrideStructure I' (extLoc X))
            (restrictAssign (FixpointDef.localPreds_subset_definedPreds _) K)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds _) K))
    have hSfun : ∀ {k} (f : L.Functions k) (ys : Fin k → M),
        S_eval.funMap f ys = I.funMap f ys := by
      intro k f ys
      simp only [S_eval, withRelValuation_funMap, overrideStructure_funMap]
      exact hf f ys
    have hSopen : ∀ {k} (R : L.Relations k), (⟨k, R⟩ : RelSym L) ∉ D.definedPreds →
        ∀ ys, S_eval.RelMap (Sum.inl R) ys ↔ I.RelMap R ys := by
      intro k R hR ys
      have hnotNeg : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∉
          D.negGFD.localPreds := by
        rw [FixpointDef.mem_localPreds_iff]
        rintro ⟨r', hr', he⟩
        simp only [negGFD, FixpointDef.rules_mk, negRules, List.mem_map, List.mem_attach,
          true_and, Subtype.exists] at hr'
        rcases hr' with ⟨r, _, rfl⟩
        exact sigma_inl_ne_inr he.symm
      have hnotLoc : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∉
          D.toFD.localPreds := by
        intro hl
        rcases (toFD_localPreds_iff D _).mp hl with ⟨_, hq, he⟩
        exact hR (sigma_inl_inj he ▸ hq)
      simp only [S_eval, withRelValuation_relMap]
      rw [overrideRelValuation_of_not_mem _ _ hnotNeg, FixpointDef.applySubdefsVal_nil]
      change (overrideStructure I' (extLoc X)).RelMap (Sum.inl R) ys ↔ _
      rw [overrideStructure_relMap_of_not_mem I' (extLoc X) hnotLoc]
      exact hrelInl R ys
    have hSpos : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ D.definedPreds),
        ∀ ys, S_eval.RelMap (Sum.inl R) ys ↔ X ⟨⟨k, R⟩, h⟩ ys := by
      intro k R hR ys
      have hnotNeg : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∉
          D.negGFD.localPreds := by
        rw [FixpointDef.mem_localPreds_iff]
        rintro ⟨r', hr', he⟩
        simp only [negGFD, FixpointDef.rules_mk, negRules, List.mem_map, List.mem_attach,
          true_and, Subtype.exists] at hr'
        rcases hr' with ⟨r, _, rfl⟩
        exact sigma_inl_ne_inr he.symm
      have hLoc : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∈
          D.toFD.localPreds := (toFD_localPreds_iff D _).mpr ⟨⟨k, R⟩, hR, rfl⟩
      simp only [S_eval, withRelValuation_relMap]
      rw [overrideRelValuation_of_not_mem _ _ hnotNeg, FixpointDef.applySubdefsVal_nil]
      change (overrideStructure I' (extLoc X)).RelMap (Sum.inl R) ys ↔ _
      rw [overrideStructure_relMap_of_mem I' (extLoc X) hLoc]
    have hSneg : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ D.definedPreds),
        ∀ ys, S_eval.RelMap (Sum.inr ⟨R, h⟩) ys ↔ ¬ fromNeg K ⟨⟨k, R⟩, h⟩ ys := by
      intro k R hR ys
      have hNeg : (⟨k, Sum.inr ⟨R, hR⟩⟩ : RelSym (extendNeg L D.definedPreds)) ∈
          D.negGFD.localPreds := by
        rw [FixpointDef.mem_localPreds_iff]
        rcases hR with ⟨r, hr, hreq⟩
        cases hreq
        exact ⟨⟨r.arity, Sum.inr ⟨r.head, ⟨r, hr, rfl⟩⟩, substNeg D.definedPreds (∼ r.body)⟩,
          List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl⟩
      simp only [S_eval, withRelValuation_relMap]
      rw [overrideRelValuation_of_mem _ _ hNeg]
      exact Classical.not_not.symm
    rcases p with ⟨⟨n, P⟩, hP⟩
    rcases hP with ⟨r₀, hr₀, hreq₀⟩
    cases hreq₀
    rw [FixpointDef.evalRuleList_iff]
    simp only [gidPsi, negRules, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨⟨ar, hd, bd⟩, hr, rfl⟩, hlen, hhead, hbody⟩
      dsimp only at hlen hhead hbody
      cases hlen
      simp only [Sum.inr.injEq] at hhead
      have hhd : hd = r₀.head := congrArg Subtype.val hhead
      have hbody' := (realize_substPol I S_eval X (fromNeg K) hSfun hSopen hSpos hSneg
        (∼ bd) true xs Fin.elim0).mp hbody
      simp only [↓reduceIte, evalTwo] at hbody'
      rintro ⟨⟨ar', hd', bd'⟩, hr', hlen', hhead', hbody2⟩
      dsimp only at hlen' hhead' hbody2
      cases hlen'
      have hsym' : (Rule.mk r₀.arity hd' bd').headSym = (Rule.mk r₀.arity hd bd).headSym :=
        Sigma.ext rfl (heq_of_eq (hhead'.trans hhd.symm))
      have hrr' : Rule.mk r₀.arity hd' bd' = Rule.mk r₀.arity hd bd := hruleEq hr' hr hsym'
      cases hrr'
      exact hbody' hbody2
    · intro hnot
      refine ⟨_, ⟨r₀, hr₀, rfl⟩, rfl, rfl, ?_⟩
      change @BoundedFormula.Realize (extendNeg L D.definedPreds) M S_eval _ 0
        (substPol D.definedPreds true (∼ r₀.body)) xs Fin.elim0
      rw [realize_substPol I S_eval X (fromNeg K) hSfun hSopen hSpos hSneg
        (∼ r₀.body) true xs Fin.elim0]
      simp only [↓reduceIte, evalTwo]
      intro hbody2
      exact hnot ⟨r₀, hr₀, rfl, rfl, hbody2⟩
  have hInnerVal : ∀ (X : RelAssignment L M D.definedPreds),
      FixpointDef.fdVal D.negGFD (overrideStructure I' (extLoc X)) =
        toNeg (gidStable D I X) := by
    intro X
    rw [FixpointDef.fdVal_eq_gfp D.negGFD hnegWF _ rfl]
    apply le_antisymm
    · rw [← htoFrom ((FixpointDef.fdOp D.negGFD hnegWF (overrideStructure I' (extLoc X))).gfp)]
      intro q xs hq
      rcases q with ⟨⟨n, R⟩, hR⟩
      cases R with
      | inl R₀ =>
        exfalso
        rcases (negGFD_definedPreds_iff D _).mp hR with ⟨_, _, he⟩
        exact sigma_inl_ne_inr he
      | inr R₀ =>
        rcases R₀ with ⟨R₀, hR₀⟩
        intro hst
        have hle : gidStable D I X ≤
            fromNeg ((FixpointDef.fdOp D.negGFD hnegWF (overrideStructure I' (extLoc X))).gfp) := by
          apply OrderHom.lfp_le
          intro p ys hp hgfp
          have hfix := (FixpointDef.fdOp D.negGFD hnegWF (overrideStructure I' (extLoc X))).map_gfp
          rw [FixpointDef.fdOp_apply] at hfix
          have hgfp' : FixpointDef.fdOpFun D.negGFD (overrideStructure I' (extLoc X))
              (FixpointDef.fdOp D.negGFD hnegWF (overrideStructure I' (extLoc X))).gfp
              ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩,
                (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ ys := by
            rw [hfix]; exact hgfp
          exact (hInnerStep X _ p ys).mp hgfp' hp
        exact hq (hle ⟨⟨n, R₀⟩, hR₀⟩ xs hst)
    · apply OrderHom.le_gfp
      intro q xs hq
      rcases q with ⟨⟨n, R⟩, hR⟩
      cases R with
      | inl R₀ =>
        exfalso
        rcases (negGFD_definedPreds_iff D _).mp hR with ⟨_, _, he⟩
        exact sigma_inl_ne_inr he
      | inr R₀ =>
        rcases R₀ with ⟨R₀, hR₀⟩
        rw [FixpointDef.fdOp_apply]
        have hsub := hInnerStep X (toNeg (gidStable D I X)) ⟨⟨n, R₀⟩, hR₀⟩ xs
        rw [hfromTo] at hsub
        refine hsub.mpr (fun hpsi ↦ hq ?_)
        have hfix : gidPsi D I (gidStable D I X) X = gidStable D I X := (gidPsiHom D I X).map_lfp
        rw [← hfix]
        exact hpsi
  let projLoc : RelAssignment (extendNeg L D.definedPreds) M D.toFD.definedPreds →
      RelAssignment L M D.definedPreds :=
    fun J p xs ↦ J ⟨⟨p.1.1, Sum.inl p.1.2⟩,
      (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩ xs
  let buildAssign : RelAssignment L M D.definedPreds →
      RelAssignment (extendNeg L D.definedPreds) M D.toFD.definedPreds :=
    fun X q xs ↦
      match q with
      | ⟨⟨n, Sum.inl R⟩, hq⟩ =>
        X ⟨⟨n, R⟩, by
          rcases (toFD_definedPreds_iff D _).mp hq with ⟨_, hq', he | he⟩
          · exact sigma_inl_inj he ▸ hq'
          · exact False.elim (sigma_inl_ne_inr he)⟩ xs
      | ⟨⟨n, Sum.inr ⟨R, hR⟩⟩, _⟩ => ¬ gidStable D I X ⟨⟨n, R⟩, hR⟩ xs
  have hJlocEq : ∀ (J : RelAssignment (extendNeg L D.definedPreds) M D.toFD.definedPreds),
      restrictAssign (FixpointDef.localPreds_subset_definedPreds D.toFD) J =
        extLoc (projLoc J) := by
    intro J
    funext ⟨⟨n, R⟩, hR⟩ ys
    cases R with
    | inl R₀ => rfl
    | inr R₀ =>
      exfalso
      rcases (toFD_localPreds_iff D _).mp hR with ⟨_, _, he⟩
      exact sigma_inl_ne_inr he.symm
  have hOuterLocal : ∀ (J : RelAssignment (extendNeg L D.definedPreds) M D.toFD.definedPreds)
      (p : D.definedPreds) (xs : Fin p.1.1 → M),
      FixpointDef.fdOpFun D.toFD I' J
        ⟨⟨p.1.1, Sum.inl p.1.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩ xs ↔
      gidPsi D I (projLoc J) (gidStable D I (projLoc J)) p xs := by
    intro J p xs
    have hloc : (⟨p.1.1, Sum.inl p.1.2⟩ : RelSym (extendNeg L D.definedPreds)) ∈
        D.toFD.localPreds := (toFD_localPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩
    have h1 := FixpointDef.fdOpFun_local (k := .lfp) (rs := D.posRules) (ds := [D.negGFD])
      I' J ⟨⟨p.1.1, Sum.inl p.1.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩
      hloc xs
    change FixpointDef.fdOpFun (.mk .lfp D.posRules [D.negGFD]) I' J
      ⟨⟨p.1.1, Sum.inl p.1.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩ xs ↔ _
    rw [h1]
    set S_out := withRelValuation I'
      (overrideRelValuation
        (FixpointDef.applySubdefsVal [D.negGFD] (toRelValuation I')
          (overrideStructure I'
            (restrictAssign (FixpointDef.localPreds_subset_definedPreds D.toFD) J)))
        (restrictAssign (FixpointDef.localPreds_subset_definedPreds D.toFD) J))
    have hSfun : ∀ {k} (f : L.Functions k) (ys : Fin k → M),
        S_out.funMap f ys = I.funMap f ys := by
      intro k f ys
      simp only [S_out, withRelValuation_funMap]
      exact hf f ys
    have hSopen : ∀ {k} (R : L.Relations k), (⟨k, R⟩ : RelSym L) ∉ D.definedPreds →
        ∀ ys, S_out.RelMap (Sum.inl R) ys ↔ I.RelMap R ys := by
      intro k R hR ys
      have hnotLoc : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∉
          D.toFD.localPreds := by
        intro hl
        rcases (toFD_localPreds_iff D _).mp hl with ⟨_, hq, he⟩
        exact hR (sigma_inl_inj he ▸ hq)
      have hnotSub : ∀ d ∈ [D.negGFD],
          (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∉ d.definedPreds := by
        intro d hd hmem
        simp only [List.mem_singleton] at hd; subst hd
        rcases (negGFD_definedPreds_iff D _).mp hmem with ⟨_, _, he⟩
        exact sigma_inl_ne_inr he
      simp only [S_out, withRelValuation_relMap]
      rw [overrideRelValuation_of_not_mem _ _ hnotLoc,
        FixpointDef.applySubdefsVal_of_not_mem [D.negGFD] _ _ hnotSub]
      exact hrelInl R ys
    have hSpos : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ D.definedPreds),
        ∀ ys, S_out.RelMap (Sum.inl R) ys ↔ projLoc J ⟨⟨k, R⟩, h⟩ ys := by
      intro k R hR ys
      have hLoc : (⟨k, Sum.inl R⟩ : RelSym (extendNeg L D.definedPreds)) ∈
          D.toFD.localPreds := (toFD_localPreds_iff D _).mpr ⟨⟨k, R⟩, hR, rfl⟩
      simp only [S_out, withRelValuation_relMap]
      rw [overrideRelValuation_of_mem _ _ hLoc]
      rfl
    have hSneg : ∀ {k} (R : L.Relations k) (h : (⟨k, R⟩ : RelSym L) ∈ D.definedPreds),
        ∀ ys, S_out.RelMap (Sum.inr ⟨R, h⟩) ys ↔ ¬ gidStable D I (projLoc J) ⟨⟨k, R⟩, h⟩ ys := by
      intro k R hR ys
      have hnotLoc : (⟨k, Sum.inr ⟨R, hR⟩⟩ : RelSym (extendNeg L D.definedPreds)) ∉
          D.toFD.localPreds := by
        intro hl
        rcases (toFD_localPreds_iff D _).mp hl with ⟨_, _, he⟩
        exact sigma_inl_ne_inr he.symm
      have hpw : [D.negGFD].Pairwise
          (fun d₁ d₂ ↦ Disjoint d₁.definedPreds d₂.definedPreds) := by simp
      have hmem : (⟨k, Sum.inr ⟨R, hR⟩⟩ : RelSym (extendNeg L D.definedPreds)) ∈
          D.negGFD.definedPreds := (negGFD_definedPreds_iff D _).mpr ⟨⟨k, R⟩, hR, rfl⟩
      simp only [S_out, withRelValuation_relMap]
      rw [overrideRelValuation_of_not_mem _ _ hnotLoc,
        FixpointDef.applySubdefsVal_of_mem hpw _ _ (List.mem_singleton_self _) hmem,
        hJlocEq J, hInnerVal (projLoc J)]
    rw [FixpointDef.evalRuleList_iff]
    simp only [gidPsi, posRules, List.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨ar, hd, bd⟩, hr, rfl⟩, hlen, hhead, hbody⟩
      dsimp only at hlen hhead hbody
      cases hlen
      simp only [Sum.inl.injEq] at hhead
      refine ⟨⟨_, hd, bd⟩, hr, rfl, hhead, ?_⟩
      exact (realize_substPol I S_out (projLoc J) (gidStable D I (projLoc J))
        hSfun hSopen hSpos hSneg bd true _ Fin.elim0).mp hbody
    · rintro ⟨⟨ar, hd, bd⟩, hr, hlen, hhead, hbody⟩
      dsimp only at hlen hhead hbody
      cases hlen
      refine ⟨_, ⟨⟨_, hd, bd⟩, hr, rfl⟩, rfl, congrArg Sum.inl hhead, ?_⟩
      exact (realize_substPol I S_out (projLoc J) (gidStable D I (projLoc J))
        hSfun hSopen hSpos hSneg bd true _ Fin.elim0).mpr hbody
  have hOuterSub : ∀ (J : RelAssignment (extendNeg L D.definedPreds) M D.toFD.definedPreds)
      (p : D.definedPreds) (xs : Fin p.1.1 → M),
      FixpointDef.fdOpFun D.toFD I' J
        ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩ xs ↔
      ¬ gidStable D I (projLoc J) p xs := by
    intro J p xs
    have hsub := FixpointDef.fdOpFun_subdef (k := .lfp) (rs := D.posRules) (ds := [D.negGFD])
      hWF I' J (List.mem_singleton_self _)
      ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ xs
    change FixpointDef.fdOpFun (.mk .lfp D.posRules [D.negGFD]) I' J
      ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩,
        (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩ xs ↔ _
    have hJloc' : restrictAssign
        (FixpointDef.localPreds_subset_definedPreds (.mk .lfp D.posRules [D.negGFD])) J =
        extLoc (projLoc J) := hJlocEq J
    rw [hsub, hJloc']
    change D.negGFD.fdVal (overrideStructure I' (extLoc (projLoc J)))
      ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩, (negGFD_definedPreds_iff D _).mpr ⟨p.1, p.2, rfl⟩⟩ xs ↔ _
    rw [hInnerVal (projLoc J)]
  have hMain : FixpointDef.fdVal D.toFD I' = buildAssign (wfLower D I) := by
    rw [FixpointDef.fdVal_eq_lfp D.toFD hWF I' rfl]
    apply le_antisymm
    · apply OrderHom.lfp_le
      intro q xs hq
      rw [FixpointDef.fdOp_apply] at hq
      rcases q with ⟨⟨n, R⟩, hR⟩
      cases R with
      | inl R₀ =>
        have hmem : (⟨n, R₀⟩ : RelSym L) ∈ D.definedPreds := by
          rcases (toFD_definedPreds_iff D _).mp hR with ⟨_, hq', he | he⟩
          · exact sigma_inl_inj he ▸ hq'
          · exact False.elim (sigma_inl_ne_inr he)
        have hstep := (hOuterLocal (buildAssign (wfLower D I)) ⟨⟨n, R₀⟩, hmem⟩ xs).mp hq
        have hproj : projLoc (buildAssign (wfLower D I)) = wfLower D I := rfl
        rw [hproj] at hstep
        have hfix := (gidAltOp D I).map_lfp
        have hpsi := (gidPsiHom D I (gidStable D I (wfLower D I))).map_lfp
        change gidPsi D I (gidStable D I (gidStable D I (wfLower D I)))
          (gidStable D I (wfLower D I)) = gidStable D I (gidStable D I (wfLower D I)) at hpsi
        change gidStable D I (gidStable D I (wfLower D I)) = wfLower D I at hfix
        rw [hfix] at hpsi
        exact hpsi ▸ hstep
      | inr R₀ =>
        rcases R₀ with ⟨R₀, hR₀⟩
        exact (hOuterSub (buildAssign (wfLower D I)) ⟨⟨n, R₀⟩, hR₀⟩ xs).mp hq
    · set Jstar := (FixpointDef.fdOp D.toFD hWF I').lfp
      have hfixJ : FixpointDef.fdOpFun D.toFD I' Jstar = Jstar := by
        have h := (FixpointDef.fdOp D.toFD hWF I').map_lfp
        rwa [FixpointDef.fdOp_apply] at h
      have hle_wt : wfLower D I ≤ projLoc Jstar := by
        rw [wfLower_eq_lfp_psi_stable D I]
        apply OrderHom.lfp_le
        intro p xs hp
        have hstep := (hOuterLocal Jstar p xs).mpr hp
        change Jstar ⟨⟨p.1.1, Sum.inl p.1.2⟩,
          (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩ xs
        rw [← hfixJ]
        exact hstep
      intro q xs hq
      rcases q with ⟨⟨n, R⟩, hR⟩
      cases R with
      | inl R₀ =>
        have hmem : (⟨n, R₀⟩ : RelSym L) ∈ D.definedPreds := by
          rcases (toFD_definedPreds_iff D _).mp hR with ⟨_, hq', he | he⟩
          · exact sigma_inl_inj he ▸ hq'
          · exact False.elim (sigma_inl_ne_inr he)
        exact hle_wt ⟨⟨n, R₀⟩, hmem⟩ xs hq
      | inr R₀ =>
        rcases R₀ with ⟨R₀, hR₀⟩
        have hsub' : ¬ gidStable D I (projLoc Jstar) ⟨⟨n, R₀⟩, hR₀⟩ xs :=
          fun hst ↦ hq (gidStable_anti D I hle_wt ⟨⟨n, R₀⟩, hR₀⟩ xs hst)
        have hstep := (hOuterSub Jstar ⟨⟨n, R₀⟩, hR₀⟩ xs).mpr hsub'
        exact (congrFun (congrFun hfixJ ⟨⟨n, Sum.inr ⟨R₀, hR₀⟩⟩,
          (toFD_definedPreds_iff D _).mpr ⟨⟨n, R₀⟩, hR₀, Or.inr rfl⟩⟩) xs) ▸ hstep
  constructor
  · intro p xs; rw [hMain]
  · intro p xs; rw [hMain]; rfl

/-! ### Theorem 3.5: Literal Counterexample and Sharp Repairs -/

/-- Minimal single-proposition vocabulary `{ p }` for the Theorem 3.5 counterexample. -/
inductive LiarRel : ℕ → Type
  | propP : LiarRel 0
  deriving DecidableEq

/-- Vocabulary with a single 0-ary predicate `p`. -/
abbrev liarLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := LiarRel

/-- The one-rule non-total GID `D = { p ← ¬ p }`. -/
def liarGID : GID liarLang :=
  ⟨[⟨0, LiarRel.propP, ∼ (BoundedFormula.rel LiarRel.propP Fin.elim0)⟩]⟩

theorem liarGID_hasUniqueHeads : liarGID.HasUniqueHeads := by
  rw [GID.HasUniqueHeads, FixpointDef.hasUniqueHeads_iff]
  simp [liarGID]

/-- Counterexample to the literal statement of Theorem 3.5 (`main.tex:285-287`):
for the non-total GID `D = { p ← ¬ p }` (satisfying all hypotheses of Definition 3.1 and the
unique-head convention), on every domain `M`:
1. `D` has no two-valued well-founded `Σ`-model (`∀ I, ¬ liarGID.Models I`), whereas
2. `Δ_D = liarGID.toFD` has a `Σ'`-model (`∃ I', liarGID.toFD.Models I'`),
so no bijection can exist between `Σ`-models of `D` and all `Σ'`-models of `Δ_D`. -/
theorem theorem_3_5_literal_counterexample (M : Type w) :
    (∀ I : liarLang.Structure M, ¬ liarGID.Models I) ∧
    (∃ I' : (extendNeg liarLang liarGID.definedPreds).Structure M, liarGID.toFD.Models I') ∧
    IsEmpty ({I : liarLang.Structure M // liarGID.Models I} ≃
      {I' : (extendNeg liarLang liarGID.definedPreds).Structure M // liarGID.toFD.Models I'}) := by
  have hpmem : (⟨0, LiarRel.propP⟩ : RelSym liarLang) ∈ liarGID.definedPreds :=
    ⟨_, List.mem_singleton_self _, rfl⟩
  have hnoModel : ∀ I : liarLang.Structure M, ¬ liarGID.Models I := by
    intro I ⟨_, htot⟩
    have hpsi : ∀ (X Y : RelAssignment liarLang M liarGID.definedPreds),
        gidPsi liarGID I X Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 ↔
          ¬ Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 := by
      intro X Y
      simp only [gidPsi, liarGID, List.mem_singleton]
      constructor
      · rintro ⟨_, rfl, _, _, hbody⟩
        change evalTwo I X Y (∼ (BoundedFormula.rel LiarRel.propP Fin.elim0)) _ _ at hbody
        simp only [evalTwo, dite_eq_left_of_eq_true (eq_true hpmem)] at hbody
        intro hy
        exact hbody (Eq.mp (congrArg (Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩) (Subsingleton.elim _ _)) hy)
      · intro hnot
        refine ⟨_, rfl, rfl, rfl, ?_⟩
        change evalTwo I X Y (∼ (BoundedFormula.rel LiarRel.propP Fin.elim0)) _ _
        simp only [evalTwo, dite_eq_left_of_eq_true (eq_true hpmem)]
        intro hy
        exact hnot (Eq.mp (congrArg (Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩) (Subsingleton.elim _ _)) hy)
    have hstab : ∀ Y, gidStable liarGID I Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 ↔
        ¬ Y ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 := by
      intro Y
      have hfix := (gidPsiHom liarGID I Y).map_lfp
      have h1 := congrFun (congrFun hfix ⟨⟨0, LiarRel.propP⟩, hpmem⟩) Fin.elim0
      exact (iff_of_eq h1.symm).trans (hpsi (gidStable liarGID I Y) Y)
    have hbot_lt : ¬ wfLower liarGID I ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 := by
      have hle : wfLower liarGID I ≤ ⊥ := by
        apply OrderHom.lfp_le
        intro p xs hp
        rcases p with ⟨⟨n, sym⟩, hp'⟩
        rcases hp' with ⟨r, hr, hreq⟩
        simp only [liarGID, List.mem_singleton] at hr; subst hr
        cases hreq
        have hxs : xs = Fin.elim0 := Subsingleton.elim _ _
        rw [hxs] at hp
        have h1 := (hstab (gidStable liarGID I ⊥)).mp hp
        have h2 := (hstab ⊥).mpr (fun h ↦ h)
        exact h1 h2
      exact hle ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0
    have htop_up : wfUpper liarGID I ⟨⟨0, LiarRel.propP⟩, hpmem⟩ Fin.elim0 :=
      (hstab (wfLower liarGID I)).mpr hbot_lt
    exact hbot_lt ((congrFun (congrFun htot ⟨⟨0, LiarRel.propP⟩, hpmem⟩) Fin.elim0).mpr htop_up)
  have hexModel : ∃ I' : (extendNeg liarLang liarGID.definedPreds).Structure M,
      liarGID.toFD.Models I' := by
    let I0 : (extendNeg liarLang liarGID.definedPreds).Structure M :=
      { funMap := fun f _ ↦ nomatch f
        RelMap := fun _ _ ↦ False }
    exact ⟨overrideStructure I0 (FixpointDef.fdVal liarGID.toFD I0),
      FixpointDef.models_override_fdVal liarGID.toFD liarGID.toFD_wellFormed I0⟩
  refine ⟨hnoModel, hexModel, ⟨fun e ↦ ?_⟩⟩
  rcases hexModel with ⟨I', hI'⟩
  exact hnoModel (e.symm ⟨I', hI'⟩).1 (e.symm ⟨I', hI'⟩).2

end GID

end Papers.arxiv_1007_3819
