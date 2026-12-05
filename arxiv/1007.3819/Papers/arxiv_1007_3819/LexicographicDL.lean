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

public import Papers.arxiv_1007_3819.DifferenceLogicBase
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Arbitrary-Depth Lexicographic PC(DL) Reduction: Definitions, Duality, and Soundness

As witnessed by `SingleLevelCounterexamples`, the single-level `≥`-relaxation of Section 4.2.3
(`main.tex:422-441`) is sound and complete precisely up to alternating nesting depth 2
(`singleLevelDL_equiv_of_altDepthLeTwo`), but fails at same-kind depth 2 and strictly alternating
depth 3.

This module defines the **polynomial-size arbitrary-depth lexicographic `PC(DL)` reduction**
(`lexDLReduction`) using `O(depth(D) · |def(D)|)` integer variables (`LexDLVar α := Bool × ℕ × α`),
establishes exact duality between positive and negative lexicographic constraints under
`DefNFFD.dual` (`lexNeg_iff_dual_lexPos`), proves soundness of positive lexicographic constraints
(`lexPos_sound_aux`), and provides the semantic tree-satisfaction machinery used in `Theorem47` to
complete the equivalence and deduce **Theorem 4.7**.

## Main definitions

- `DLFormula.rename`, `DLTheory.rename`: atom and variable renaming on `PC(DL)` formulas/theories.
- `LexDLVar`: signed coordinate-indexed integer variables `Bool × ℕ × α`.
- `dlLexLt`, `dlLexLe`, `lexLtList`, `lexLeList`, `lexVec`: pure `PC(DL)` lexicographic comparison
  formulas and their semantics on integer vectors.
- `lexPosRuleFormula`, `lexNegRuleFormula`, `lexPosConstraintsAt`, `lexNegConstraintsAt`,
  `lexDLReduction`: arbitrary-depth lexicographic `PC(DL)` reduction of a `DefNFFD`.
- `lexPosRuleSat`, `lexPosTreeSat`: semantic satisfaction predicates for completeness induction.

## Main results

- `lexNeg_iff_dual_lexPos`: exact duality between positive and negative lexicographic constraints.
- `lexPos_sound_aux`: generalized soundness of positive lexicographic constraints at any depth.
- `lexPosTreeSat_imp_models`, `lexPosTreeSat_congr`, `lexPosTreeSat_splice`: semantic transfer
  lemmas for completeness across subdefinition splicing.
-/

public section

namespace Papers.arxiv_1007_3819

/-! ### Formula Renaming Helpers -/

/-- Rename propositional atoms and integer variables in a `DLFormula`. -/
def DLFormula.rename {α β ν μ : Type*} (f : α → β) (g : ν → μ) :
    DLFormula α ν → DLFormula β μ
  | .bot => .bot
  | .top => .top
  | .atom a => .atom (f a)
  | .diff x y c => .diff (g x) (g y) c
  | .not φ => .not (φ.rename f g)
  | .and φ ψ => .and (φ.rename f g) (ψ.rename f g)
  | .or φ ψ => .or (φ.rename f g) (ψ.rename f g)

theorem DLFormula.eval_rename {α β ν μ : Type*} (f : α → β) (g : ν → μ)
    (M : DLInterp β μ) (φ : DLFormula α ν) :
    (φ.rename f g).eval M ↔ φ.eval ⟨M.prop ∘ f, M.intVal ∘ g⟩ := by
  induction φ with
  | bot => simp [rename, eval_bot]
  | top => simp [rename, eval_top]
  | atom a => simp [rename, eval_atom]
  | diff x y c => simp [rename, eval_diff]
  | not φ ih => rw [rename, eval_not, eval_not]; exact not_congr ih
  | and φ ψ ih₁ ih₂ => rw [rename, eval_and, eval_and]; exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => rw [rename, eval_or, eval_or]; exact or_congr ih₁ ih₂

/-- Rename propositional atoms and integer variables across a `DLTheory`. -/
def DLTheory.rename {α β ν μ : Type*} (f : α → β) (g : ν → μ) (T : DLTheory α ν) :
    DLTheory β μ :=
  T.map (DLFormula.rename f g)

theorem DLTheory.models_rename {α β ν μ : Type*} (f : α → β) (g : ν → μ)
    (M : DLInterp β μ) (T : DLTheory α ν) :
    DLTheory.Models M (T.rename f g) ↔ DLTheory.Models ⟨M.prop ∘ f, M.intVal ∘ g⟩ T := by
  rw [DLTheory.models_iff, DLTheory.models_iff, DLTheory.rename]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    DLFormula.eval_rename]

/-! ### Lexicographic Order on Integer Vectors and Pure `PC(DL)` Formulas -/

/-- Integer variables for the arbitrary-depth lexicographic `PC(DL)` reduction:
`true` indexes positive level coordinates `l⁺(c, a)` and `false` indexes negative coordinates
`l⁻(c, a)`. -/
abbrev LexDLVar (α : Type*) := Bool × ℕ × α

/-- Pure `PC(DL)` formula asserting that `(var c b)_{c ∈ coords}` is strictly lexicographically
smaller than `(var c h)_{c ∈ coords}`. -/
def dlLexLt {α ν : Type*} (var : ℕ → α → ν) (b h : α) : List ℕ → DLFormula α ν
  | [] => .bot
  | c :: cs =>
    .or (.dlLt (var c b) (var c h))
      (.and (.dlEq (var c b) (var c h)) (dlLexLt var b h cs))

/-- Pure `PC(DL)` formula asserting that `(var c b)_{c ∈ coords}` is lexicographically `≤`
`(var c h)_{c ∈ coords}`. -/
def dlLexLe {α ν : Type*} (var : ℕ → α → ν) (b h : α) : List ℕ → DLFormula α ν
  | [] => .top
  | c :: cs =>
    .or (.dlLt (var c b) (var c h))
      (.and (.dlEq (var c b) (var c h)) (dlLexLe var b h cs))

/-- Semantic strict lexicographic comparison on integer lists. -/
def lexLtList : List ℤ → List ℤ → Prop
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLtList xs ys)
  | _, _ => False

/-- Semantic non-strict lexicographic comparison on integer lists. -/
def lexLeList : List ℤ → List ℤ → Prop
  | [], [] => True
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLeList xs ys)
  | _, _ => False

theorem lexLtList_nil_left (v : List ℤ) : lexLtList [] v ↔ False := by rfl
theorem lexLtList_nil_right (u : List ℤ) : lexLtList u [] ↔ False := by cases u <;> rfl
theorem lexLtList_cons_cons (x y : ℤ) (xs ys : List ℤ) :
    lexLtList (x :: xs) (y :: ys) ↔ x < y ∨ (x = y ∧ lexLtList xs ys) := by rfl

theorem lexLeList_nil_nil : lexLeList [] [] ↔ True := by rfl
theorem lexLeList_nil_cons (y : ℤ) (ys : List ℤ) : lexLeList [] (y :: ys) ↔ False := by rfl
theorem lexLeList_cons_nil (x : ℤ) (xs : List ℤ) : lexLeList (x :: xs) [] ↔ False := by rfl
theorem lexLeList_cons_cons (x y : ℤ) (xs ys : List ℤ) :
    lexLeList (x :: xs) (y :: ys) ↔ x < y ∨ (x = y ∧ lexLeList xs ys) := by rfl

theorem dlLexLt_eval {α ν : Type*} (var : ℕ → α → ν) (b h : α) (cs : List ℕ)
    (M : DLInterp α ν) :
    (dlLexLt var b h cs).eval M ↔
      lexLtList (cs.map fun c ↦ M.intVal (var c b)) (cs.map fun c ↦ M.intVal (var c h)) := by
  induction cs with
  | nil => simp [dlLexLt, DLFormula.eval_bot, lexLtList]
  | cons c cs ih =>
    simp only [dlLexLt, DLFormula.eval_or, DLFormula.eval_dlLt, DLFormula.eval_and,
      DLFormula.eval_dlEq, List.map_cons, lexLtList, ih]

theorem dlLexLe_eval {α ν : Type*} (var : ℕ → α → ν) (b h : α) (cs : List ℕ)
    (M : DLInterp α ν) :
    (dlLexLe var b h cs).eval M ↔
      lexLeList (cs.map fun c ↦ M.intVal (var c b)) (cs.map fun c ↦ M.intVal (var c h)) := by
  induction cs with
  | nil => simp [dlLexLe, DLFormula.eval_top, lexLeList]
  | cons c cs ih =>
    simp only [dlLexLe, DLFormula.eval_or, DLFormula.eval_dlLt, DLFormula.eval_and,
      DLFormula.eval_dlEq, List.map_cons, lexLeList, ih]

/-- Strict lexicographic comparison is irreflexive. -/
theorem lexLtList_irrefl : ∀ u : List ℤ, ¬ lexLtList u u
  | [], h => h
  | x :: _, Or.inl hlt => lt_irrefl x hlt
  | _ :: xs, Or.inr ⟨_, h⟩ => lexLtList_irrefl xs h

/-- Strict lexicographic comparison is transitive. -/
theorem lexLtList_trans :
    ∀ {u v w : List ℤ}, lexLtList u v → lexLtList v w → lexLtList u w
  | [], _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    rcases h1 with hxy | ⟨rfl, h1⟩
    · rcases h2 with hyz | ⟨rfl, _⟩
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl hxy
    · rcases h2 with hyz | ⟨rfl, h2⟩
      · exact Or.inl hyz
      · exact Or.inr ⟨rfl, lexLtList_trans h1 h2⟩

/-- Non-strict lexicographic comparison is reflexive. -/
theorem lexLeList_refl : ∀ u : List ℤ, lexLeList u u
  | [] => trivial
  | _ :: xs => Or.inr ⟨rfl, lexLeList_refl xs⟩

/-- Non-strict lexicographic comparison is transitive. -/
theorem lexLeList_trans :
    ∀ {u v w : List ℤ}, lexLeList u v → lexLeList v w → lexLeList u w
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => False.elim h
  | [], _ :: _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    rcases h1 with hxy | ⟨rfl, h1⟩
    · rcases h2 with hyz | ⟨rfl, _⟩
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl hxy
    · rcases h2 with hyz | ⟨rfl, h2⟩
      · exact Or.inl hyz
      · exact Or.inr ⟨rfl, lexLeList_trans h1 h2⟩

/-- Strict lexicographic order implies non-strict lexicographic order. -/
theorem lexLeList_of_lt : ∀ {u v : List ℤ}, lexLtList u v → lexLeList u v
  | [], _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, Or.inl hlt => Or.inl hlt
  | _ :: _, _ :: _, Or.inr ⟨heq, h⟩ => Or.inr ⟨heq, lexLeList_of_lt h⟩

/-- Non-strict lexicographic order splits into strict inequality or equality. -/
theorem lexLeList_iff_lt_or_eq :
    ∀ {u v : List ℤ}, lexLeList u v → lexLtList u v ∨ u = v
  | [], [], _ => Or.inr rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, Or.inl hlt => Or.inl (Or.inl hlt)
  | _ :: _, _ :: _, Or.inr ⟨heq, h⟩ => by
    subst heq
    rcases lexLeList_iff_lt_or_eq h with hlt | rfl
    · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
    · exact Or.inr rfl

/-- Strict lexicographic order on prefixes lifts to arbitrary suffixes. -/
theorem lexLtList_append_left :
    ∀ {u v : List ℤ} (w₁ w₂ : List ℤ), lexLtList u v → lexLtList (u ++ w₁) (v ++ w₂)
  | [], _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h
  | _ :: _, _ :: _, _, _, Or.inl hlt => Or.inl hlt
  | _ :: _, _ :: _, w₁, w₂, Or.inr ⟨heq, h⟩ => Or.inr ⟨heq, lexLtList_append_left w₁ w₂ h⟩

/-- Strict inequality at an appended final coordinate yields strict lexicographic order. -/
theorem lexLtList_append_right :
    ∀ {u : List ℤ} {x y : ℤ}, x < y → lexLtList (u ++ [x]) (u ++ [y])
  | [], _, _, hxy => Or.inl hxy
  | _ :: _, _, _, hxy => Or.inr ⟨rfl, lexLtList_append_right hxy⟩

/-- Non-strict prefix inequality combined with strict final inequality yields strict order. -/
theorem lexLtList_of_le_and_lt :
    ∀ {u v : List ℤ} {x y : ℤ}, lexLeList u v → x < y → lexLtList (u ++ [x]) (v ++ [y])
  | _, _, _, _, hle, hxy => by
    rcases lexLeList_iff_lt_or_eq hle with hlt | rfl
    · exact lexLtList_append_left _ _ hlt
    · exact lexLtList_append_right hxy

/-- Strict lexicographic order on length-matched extended vectors implies non-strict order on
prefixes. -/
theorem lexLeList_of_append_lt :
    ∀ {u v : List ℤ} {x y : ℤ}, u.length = v.length →
      lexLtList (u ++ [x]) (v ++ [y]) → lexLeList u v
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, _, Or.inl hlt => Or.inl hlt
  | _ :: _, _ :: _, _, _, hlen, Or.inr ⟨heq, h⟩ =>
    Or.inr ⟨heq, lexLeList_of_append_lt (Nat.succ.inj hlen) h⟩

/-- Non-strict lexicographic order on length-matched extended vectors implies non-strict order on
prefixes. -/
theorem lexLeList_of_append_le :
    ∀ {u v : List ℤ} {x y : ℤ}, u.length = v.length →
      lexLeList (u ++ [x]) (v ++ [y]) → lexLeList u v
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, _, Or.inl hlt => Or.inl hlt
  | _ :: _, _ :: _, _, _, hlen, Or.inr ⟨heq, h⟩ =>
    Or.inr ⟨heq, lexLeList_of_append_le (Nat.succ.inj hlen) h⟩

/-- Prefix vector `(l 0 a, ..., l (d - 1) a)` of length `d`. -/
def lexVec {α : Type*} (l : ℕ → α → ℤ) (d : ℕ) (a : α) : List ℤ :=
  (List.range d).map fun c ↦ l c a

theorem lexVec_eq {α : Type*} (l : ℕ → α → ℤ) (d : ℕ) (a : α) :
    lexVec l d a = (List.range d).map fun c ↦ l c a := by rfl

theorem lexVec_length {α : Type*} (l : ℕ → α → ℤ) (d : ℕ) (a : α) :
    (lexVec l d a).length = d := by
  simp [lexVec]

theorem lexVec_succ {α : Type*} (l : ℕ → α → ℤ) (d : ℕ) (a : α) :
    lexVec l (d + 1) a = lexVec l d a ++ [l d a] := by
  simp [lexVec, List.range_succ]

theorem lexVec_append_drop {α : Type*} (l : ℕ → α → ℤ) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (a : α) :
    ∃ tail : List ℤ, lexVec l d₂ a = lexVec l d₁ a ++ tail := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    rcases ih (Nat.le_add_right d₁ k) with ⟨tail, htail⟩
    refine ⟨tail ++ [l (d₁ + k) a], ?_⟩
    rw [← Nat.add_assoc, lexVec_succ, htail, List.append_assoc]

/-! ### Lexicographic `PC(DL)` Constraints -/

/-- Positive lexicographic level constraint for a single DefNF rule `r` at coordinate depth `d`
(`strict = true` at LFD nodes, `strict = false` at GFD nodes). -/
def lexPosRuleFormula {α ν : Type*} (var : ℕ → α → ν) (isDef : α → Bool)
    (d : ℕ) (strict : Bool) (r : DefNFRule α) : DLFormula α ν :=
  let coords := List.range d
  let ds := r.lits.filter fun l ↦ isDef l.atom
  let os := r.lits.filter fun l ↦ !isDef l.atom
  let cmp (b h : α) := if strict then dlLexLt var b h coords else dlLexLe var b h coords
  match r.kind with
  | .conj =>
    .imp (.atom r.head)
      (DLFormula.bigAnd (ds.map fun lit ↦ .or (cmp lit.atom r.head) (.not (.ofLit lit))))
  | .disj =>
    .imp (.atom r.head)
      (.or (DLFormula.bigOr (ds.map fun lit ↦ .and (cmp lit.atom r.head) (.ofLit lit)))
        (DLFormula.bigOr (os.map DLFormula.ofLit)))

/-- Negative lexicographic level constraint for a single DefNF rule `r` at coordinate depth `d`
(`strict = true` at GFD nodes, `strict = false` at LFD nodes). -/
def lexNegRuleFormula {α ν : Type*} (var : ℕ → α → ν) (isDef : α → Bool)
    (d : ℕ) (strict : Bool) (r : DefNFRule α) : DLFormula α ν :=
  let coords := List.range d
  let ds := r.lits.filter fun l ↦ isDef l.atom
  let os := r.lits.filter fun l ↦ !isDef l.atom
  let cmp (b h : α) := if strict then dlLexLt var b h coords else dlLexLe var b h coords
  match r.kind with
  | .disj =>
    .imp (.not (.atom r.head))
      (DLFormula.bigAnd (ds.map fun lit ↦ .or (cmp lit.atom r.head) (.ofLit lit)))
  | .conj =>
    .imp (.not (.atom r.head))
      (.or (DLFormula.bigOr (ds.map fun lit ↦ .and (cmp lit.atom r.head) (.not (.ofLit lit))))
        (DLFormula.bigOr (os.map fun o ↦ .not (.ofLit o))))

/-- Recursive positive lexicographic `PC(DL)` constraints for a `DefNFFD` at LFD-nesting depth `d`,
relative to the enclosing definition's defined-atom list `topDef`. -/
def lexPosConstraintsAt {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ) :
    DefNFFD α → DLTheory α (LexDLVar α)
  | .mk .lfp rs ds =>
    let localC := rs.map (lexPosRuleFormula (fun c a ↦ (true, c, a))
      (fun a ↦ decide (a ∈ topDef)) (d + 1) true)
    let subC := (ds.map (lexPosConstraintsAt topDef (d + 1))).flatten
    localC ++ subC
  | .mk .gfp rs ds =>
    let localC := rs.map (lexPosRuleFormula (fun c a ↦ (true, c, a))
      (fun a ↦ decide (a ∈ topDef)) d false)
    let subC := (ds.map (lexPosConstraintsAt topDef d)).flatten
    localC ++ subC

/-- Recursive negative lexicographic `PC(DL)` constraints for a `DefNFFD` at GFD-nesting depth `d`,
relative to the enclosing definition's defined-atom list `topDef`. -/
def lexNegConstraintsAt {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ) :
    DefNFFD α → DLTheory α (LexDLVar α)
  | .mk .gfp rs ds =>
    let localC := rs.map (lexNegRuleFormula (fun c a ↦ (false, c, a))
      (fun a ↦ decide (a ∈ topDef)) (d + 1) true)
    let subC := (ds.map (lexNegConstraintsAt topDef (d + 1))).flatten
    localC ++ subC
  | .mk .lfp rs ds =>
    let localC := rs.map (lexNegRuleFormula (fun c a ↦ (false, c, a))
      (fun a ↦ decide (a ∈ topDef)) d false)
    let subC := (ds.map (lexNegConstraintsAt topDef d)).flatten
    localC ++ subC

/-- Complete polynomial-size arbitrary-depth lexicographic `PC(DL)` reduction of a `DefNFFD`:
`Comp(D)` together with positive and negative lexicographic level constraints. -/
def lexDLReduction {α : Type*} [DecidableEq α] (D : DefNFFD α) : DLTheory α (LexDLVar α) :=
  D.completionDL ++
    lexPosConstraintsAt D.definedAtomsList 0 D ++
    lexNegConstraintsAt D.definedAtomsList 0 D

theorem lexDLReduction_models_iff {α : Type*} [DecidableEq α] (D : DefNFFD α)
    (M : DLInterp α (LexDLVar α)) :
    DLTheory.Models M (lexDLReduction D) ↔
      (∀ φ ∈ D.toPropFD.completion, φ.eval M.prop) ∧
      DLTheory.Models M (lexPosConstraintsAt D.definedAtomsList 0 D) ∧
      DLTheory.Models M (lexNegConstraintsAt D.definedAtomsList 0 D) := by
  rw [lexDLReduction, DLTheory.models_append, DLTheory.models_append,
    DefNFFD.completionDL_models_iff, and_assoc]

theorem lexPosConstraintsAt_mk_lfp {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ)
    (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexPosConstraintsAt topDef d (.mk .lfp rs ds) =
      rs.map (lexPosRuleFormula (fun c a ↦ (true, c, a))
        (fun a ↦ decide (a ∈ topDef)) (d + 1) true) ++
      (ds.map (lexPosConstraintsAt topDef (d + 1))).flatten := by
  rw [lexPosConstraintsAt]

theorem lexPosConstraintsAt_mk_gfp {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ)
    (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexPosConstraintsAt topDef d (.mk .gfp rs ds) =
      rs.map (lexPosRuleFormula (fun c a ↦ (true, c, a))
        (fun a ↦ decide (a ∈ topDef)) d false) ++
      (ds.map (lexPosConstraintsAt topDef d)).flatten := by
  rw [lexPosConstraintsAt]

theorem lexNegConstraintsAt_mk_gfp {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ)
    (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexNegConstraintsAt topDef d (.mk .gfp rs ds) =
      rs.map (lexNegRuleFormula (fun c a ↦ (false, c, a))
        (fun a ↦ decide (a ∈ topDef)) (d + 1) true) ++
      (ds.map (lexNegConstraintsAt topDef (d + 1))).flatten := by
  rw [lexNegConstraintsAt]

theorem lexNegConstraintsAt_mk_lfp {α : Type*} [DecidableEq α] (topDef : List α) (d : ℕ)
    (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexNegConstraintsAt topDef d (.mk .lfp rs ds) =
      rs.map (lexNegRuleFormula (fun c a ↦ (false, c, a))
        (fun a ↦ decide (a ∈ topDef)) d false) ++
      (ds.map (lexNegConstraintsAt topDef d)).flatten := by
  rw [lexNegConstraintsAt]

theorem lexPosRuleFormula_eval {α ν : Type*} (var : ℕ → α → ν) (isDef : α → Bool)
    (d : ℕ) (strict : Bool) (r : DefNFRule α) (M : DLInterp α ν) :
    (lexPosRuleFormula var isDef d strict r).eval M ↔
      (M.prop r.head →
        match r.kind with
        | .conj =>
          ∀ lit ∈ r.lits, isDef lit.atom = true → lit.eval M.prop →
            if strict then
              lexLtList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
            else
              lexLeList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
        | .disj =>
          (∃ lit ∈ r.lits, isDef lit.atom = true ∧ lit.eval M.prop ∧
            if strict then
              lexLtList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
            else
              lexLeList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)) ∨
          (∃ lit ∈ r.lits, isDef lit.atom = false ∧ lit.eval M.prop)) := by
  cases hk : r.kind with
  | conj =>
    simp only [lexPosRuleFormula, hk, DLFormula.eval_imp, DLFormula.eval_atom,
      DLFormula.eval_bigAnd]
    refine imp_congr_right fun _ ↦ ?_
    constructor
    · intro h lit hlit hdef hev
      have h1 := h _ (List.mem_map.mpr ⟨lit, List.mem_filter.mpr ⟨hlit, hdef⟩, rfl⟩)
      rw [DLFormula.eval_or, DLFormula.eval_not, DLFormula.eval_ofLit] at h1
      rcases h1 with hcmp | hnev
      · cases strict with
        | true => simpa [dlLexLt_eval, lexVec] using hcmp
        | false => simpa [dlLexLe_eval, lexVec] using hcmp
      · exact False.elim (hnev hev)
    · intro h φ hφ
      rcases List.mem_map.mp hφ with ⟨lit, hmem, rfl⟩
      rcases List.mem_filter.mp hmem with ⟨hlit, hdef⟩
      rw [DLFormula.eval_or, DLFormula.eval_not, DLFormula.eval_ofLit]
      by_cases hev : lit.eval M.prop
      · left
        have h1 := h lit hlit hdef hev
        cases strict with
        | true => simpa [dlLexLt_eval, lexVec] using h1
        | false => simpa [dlLexLe_eval, lexVec] using h1
      · exact Or.inr hev
  | disj =>
    simp only [lexPosRuleFormula, hk, DLFormula.eval_imp, DLFormula.eval_atom, DLFormula.eval_or,
      DLFormula.eval_bigOr, List.mem_map, List.mem_filter, exists_exists_and_eq_and,
      DLFormula.eval_and, DLFormula.eval_ofLit, Bool.not_eq_true']
    refine imp_congr_right fun _ ↦ or_congr ?_ (exists_congr fun _ ↦ by tauto)
    refine exists_congr fun lit ↦ ?_
    cases strict with
    | true => simp only [ite_true, dlLexLt_eval, lexVec]; tauto
    | false => simp only [Bool.false_eq_true, ite_false, dlLexLe_eval, lexVec]; tauto

theorem lexNegRuleFormula_eval {α ν : Type*} (var : ℕ → α → ν) (isDef : α → Bool)
    (d : ℕ) (strict : Bool) (r : DefNFRule α) (M : DLInterp α ν) :
    (lexNegRuleFormula var isDef d strict r).eval M ↔
      (¬ M.prop r.head →
        match r.kind with
        | .disj =>
          ∀ lit ∈ r.lits, isDef lit.atom = true → ¬ lit.eval M.prop →
            if strict then
              lexLtList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
            else
              lexLeList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
        | .conj =>
          (∃ lit ∈ r.lits, isDef lit.atom = true ∧ ¬ lit.eval M.prop ∧
            if strict then
              lexLtList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)
            else
              lexLeList (lexVec (fun c a ↦ M.intVal (var c a)) d lit.atom)
                (lexVec (fun c a ↦ M.intVal (var c a)) d r.head)) ∨
          (∃ lit ∈ r.lits, isDef lit.atom = false ∧ ¬ lit.eval M.prop)) := by
  cases hk : r.kind with
  | disj =>
    simp only [lexNegRuleFormula, hk, DLFormula.eval_imp, DLFormula.eval_not, DLFormula.eval_atom,
      DLFormula.eval_bigAnd]
    refine imp_congr_right fun _ ↦ ?_
    constructor
    · intro h lit hlit hdef hnev
      have h1 := h _ (List.mem_map.mpr ⟨lit, List.mem_filter.mpr ⟨hlit, hdef⟩, rfl⟩)
      rw [DLFormula.eval_or, DLFormula.eval_ofLit] at h1
      rcases h1 with hcmp | hev
      · cases strict with
        | true => simpa [dlLexLt_eval, lexVec] using hcmp
        | false => simpa [dlLexLe_eval, lexVec] using hcmp
      · exact False.elim (hnev hev)
    · intro h φ hφ
      rcases List.mem_map.mp hφ with ⟨lit, hmem, rfl⟩
      rcases List.mem_filter.mp hmem with ⟨hlit, hdef⟩
      rw [DLFormula.eval_or, DLFormula.eval_ofLit]
      by_cases hev : lit.eval M.prop
      · exact Or.inr hev
      · left
        have h1 := h lit hlit hdef hev
        cases strict with
        | true => simpa [dlLexLt_eval, lexVec] using h1
        | false => simpa [dlLexLe_eval, lexVec] using h1
  | conj =>
    simp only [lexNegRuleFormula, hk, DLFormula.eval_imp, DLFormula.eval_not, DLFormula.eval_atom,
      DLFormula.eval_or, DLFormula.eval_bigOr, List.mem_map, List.mem_filter,
      exists_exists_and_eq_and, DLFormula.eval_and, DLFormula.eval_ofLit, Bool.not_eq_true']
    refine imp_congr_right fun _ ↦ or_congr ?_ (exists_congr fun _ ↦ by tauto)
    refine exists_congr fun lit ↦ ?_
    cases strict with
    | true => simp only [ite_true, dlLexLt_eval, lexVec]; tauto
    | false => simp only [Bool.false_eq_true, ite_false, dlLexLe_eval, lexVec]; tauto

/-! ### Exact Duality Between Positive and Negative Lexicographic Constraints -/

private theorem lexPosRuleFormula_dual_iff {α : Type*} [DecidableEq α]
    (topDef : List α) {r : DefNFRule α} (hhead : r.head ∈ topDef)
    (hpos : ∀ lit ∈ r.lits, lit.atom ∈ topDef → lit.isPos = true)
    (d : ℕ) (strict : Bool) (I : α → Prop) (v : LexDLVar α → ℤ) :
    (lexPosRuleFormula (fun c a ↦ (true, c, a)) (fun a ↦ decide (a ∈ topDef)) d strict
      (r.dual { a | a ∈ topDef })).eval
        ⟨flipOn { a | a ∈ topDef } I, fun (b, c, a) ↦ v (!b, c, a)⟩ ↔
      (lexNegRuleFormula (fun c a ↦ (false, c, a)) (fun a ↦ decide (a ∈ topDef)) d strict r).eval
        ⟨I, v⟩ := by
  classical
  let S : Set α := { a | a ∈ topDef }
  have hlit_eval : ∀ lit ∈ r.lits,
      (if lit.atom ∈ S then lit else lit.flip).eval (flipOn S I) ↔ ¬ lit.eval I := by
    intro lit hlit
    by_cases hm : lit.atom ∈ S
    · simp only [hm, ↓reduceIte]
      have hp := hpos lit hlit hm
      rw [Lit.eval_of_isPos_true hp, Lit.eval_of_isPos_true hp, flipOn_of_mem hm]
    · simp only [hm, ↓reduceIte, Lit.flip_eval]
      exact not_congr (Lit.eval_congr (flipOn_of_not_mem hm))
  have hlit_atom : ∀ lit : Lit α,
      (if lit.atom ∈ S then lit else lit.flip).atom = lit.atom := by
    intro lit; split_ifs <;> simp
  rw [lexPosRuleFormula_eval, lexNegRuleFormula_eval, DefNFRule.dual_head, DefNFRule.dual_kind]
  dsimp only
  rw [flipOn_of_mem hhead]
  cases hk : r.kind with
  | conj =>
    simp only [DefNFKind.swap_conj, Bool.not_true]
    refine imp_congr_right fun _ ↦ or_congr ?_ ?_
    · constructor
      · rintro ⟨lit', hlit', hdef, hev, hcmp⟩
        rcases (DefNFRule.mem_dual_lits S r lit').mp hlit' with ⟨lit, hlit, heq⟩
        have hEqLit : lit' = if lit.atom ∈ S then lit else lit.flip := heq.symm.trans (by congr!)
        subst hEqLit
        rw [hlit_atom] at hdef hcmp
        exact ⟨lit, hlit, hdef, (hlit_eval lit hlit).mp hev, hcmp⟩
      · rintro ⟨lit, hlit, hdef, hnev, hcmp⟩
        refine ⟨if lit.atom ∈ S then lit else lit.flip,
          (DefNFRule.mem_dual_lits S r _).mpr ⟨lit, hlit, by convert rfl⟩,
          by rwa [hlit_atom], (hlit_eval lit hlit).mpr hnev, by rwa [hlit_atom]⟩
    · constructor
      · rintro ⟨lit', hlit', hndef, hev⟩
        rcases (DefNFRule.mem_dual_lits S r lit').mp hlit' with ⟨lit, hlit, heq⟩
        have hEqLit : lit' = if lit.atom ∈ S then lit else lit.flip := heq.symm.trans (by congr!)
        subst hEqLit
        rw [hlit_atom] at hndef
        exact ⟨lit, hlit, hndef, (hlit_eval lit hlit).mp hev⟩
      · rintro ⟨lit, hlit, hndef, hnev⟩
        exact ⟨if lit.atom ∈ S then lit else lit.flip,
          (DefNFRule.mem_dual_lits S r _).mpr ⟨lit, hlit, by convert rfl⟩,
          by rwa [hlit_atom], (hlit_eval lit hlit).mpr hnev⟩
  | disj =>
    simp only [DefNFKind.swap_disj, Bool.not_true]
    refine imp_congr_right fun _ ↦ ?_
    constructor
    · intro h lit hlit hdef hnev
      have h1 := h (if lit.atom ∈ S then lit else lit.flip)
        ((DefNFRule.mem_dual_lits S r _).mpr ⟨lit, hlit, by convert rfl⟩)
        (by rwa [hlit_atom]) ((hlit_eval lit hlit).mpr hnev)
      rwa [hlit_atom] at h1
    · intro h lit' hlit' hdef hev
      rcases (DefNFRule.mem_dual_lits S r lit').mp hlit' with ⟨lit, hlit, heq⟩
      have hEqLit : lit' = if lit.atom ∈ S then lit else lit.flip := heq.symm.trans (by congr!)
      subst hEqLit
      rw [hlit_atom] at hdef ⊢
      exact h lit hlit hdef ((hlit_eval lit hlit).mp hev)

/-- Exact duality: negative lexicographic constraints on `D` under `⟨I, v⟩` are equivalent to
positive lexicographic constraints on `D.dual S` under `⟨flipOn S I, swapSign v⟩`. -/
theorem lexNeg_iff_dual_lexPos {α : Type*} [DecidableEq α] (topDef : List α)
    (D : DefNFFD α) (hSub : D.toPropFD.definedAtoms ⊆ { a | a ∈ topDef })
    (hNoNeg : ∀ a ∈ topDef, ¬ D.toPropFD.OccursWithPol false a)
    (d : ℕ) (I : α → Prop) (v : LexDLVar α → ℤ) :
    DLTheory.Models ⟨I, v⟩ (lexNegConstraintsAt topDef d D) ↔
      DLTheory.Models ⟨flipOn { a | a ∈ topDef } I, fun (b, c, a) ↦ v (!b, c, a)⟩
        (lexPosConstraintsAt topDef d (D.dual { a | a ∈ topDef })) := by
  let S : Set α := { a | a ∈ topDef }
  induction D using DefNFFD.ind generalizing d with
  | hmk k rs ds ih =>
    have hSubD : ∀ sub ∈ ds, sub.toPropFD.definedAtoms ⊆ S := by
      intro sub hsub x hx
      exact hSub (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
    have hNoNegD : ∀ sub ∈ ds, ∀ a ∈ topDef, ¬ sub.toPropFD.OccursWithPol false a := by
      intro sub hsub a ha hocc
      exact hNoNeg a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hocc⟩))
    have hRuleIff : ∀ (r : DefNFRule α), r ∈ rs → ∀ (d' : ℕ) (strict : Bool),
        (lexNegRuleFormula (fun c a ↦ (false, c, a)) (fun a ↦ decide (a ∈ topDef)) d' strict
          r).eval ⟨I, v⟩ ↔
        (lexPosRuleFormula (fun c a ↦ (true, c, a)) (fun a ↦ decide (a ∈ topDef)) d' strict
          (r.dual S)).eval ⟨flipOn S I, fun (b, c, a) ↦ v (!b, c, a)⟩ := by
      intro r hr d' strict
      have hrAll : r ∈ (DefNFFD.mk k rs ds).allRules := by
        rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr
      have hhead : r.head ∈ topDef := hSub (DefNFFD.head_mem_definedAtoms hrAll)
      have hpos : ∀ lit ∈ r.lits, lit.atom ∈ topDef → lit.isPos = true := fun lit hlit hm ↦
        DefNFFD.rule_lits_pos_of_noNeg (S := S) (D := .mk k rs ds) hNoNeg hrAll hlit hm
      exact (lexPosRuleFormula_dual_iff topDef hhead hpos d' strict I v).symm
    cases k with
    | lfp =>
      rw [DefNFFD.dual_mk, FixpointKind.swap_lfp]
      simp only [lexNegConstraintsAt, lexPosConstraintsAt, DLTheory.models_append]
      refine and_congr ?_ ?_
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact forall₂_congr fun r hr ↦ hRuleIff r hr d false
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_flatten, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · rintro h φ sub hsub hφ
          exact (DLTheory.models_iff ..).mp
            ((ih sub hsub (hSubD sub hsub) (hNoNegD sub hsub) d).mp
              ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ sub hsub hψ)) φ hφ
        · rintro h φ sub hsub hφ
          exact (DLTheory.models_iff ..).mp
            ((ih sub hsub (hSubD sub hsub) (hNoNegD sub hsub) d).mpr
              ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ sub hsub hψ)) φ hφ
    | gfp =>
      rw [DefNFFD.dual_mk, FixpointKind.swap_gfp]
      simp only [lexNegConstraintsAt, lexPosConstraintsAt, DLTheory.models_append]
      refine and_congr ?_ ?_
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact forall₂_congr fun r hr ↦ hRuleIff r hr (d + 1) true
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_flatten, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · rintro h φ sub hsub hφ
          exact (DLTheory.models_iff ..).mp
            ((ih sub hsub (hSubD sub hsub) (hNoNegD sub hsub) (d + 1)).mp
              ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ sub hsub hψ)) φ hφ
        · rintro h φ sub hsub hφ
          exact (DLTheory.models_iff ..).mp
            ((ih sub hsub (hSubD sub hsub) (hNoNegD sub hsub) (d + 1)).mpr
              ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ sub hsub hψ)) φ hφ

/-! ### Soundness of Positive Lexicographic Constraints -/

/-- Any atom occurring in a rule of `D` is either defined in `D` or open in `D`. -/
theorem lit_atom_mem_def_or_open {α : Type*} {D : DefNFFD α} {r : DefNFRule α}
    (hr : r ∈ D.allRules) {lit : Lit α} (hlit : lit ∈ r.lits) :
    lit.atom ∈ D.toPropFD.definedAtoms ∨ lit.atom ∈ D.toPropFD.openAtoms := by
  by_cases hd : lit.atom ∈ D.toPropFD.definedAtoms
  · exact Or.inl hd
  · right
    rw [PropFD.mem_openAtoms_iff]
    refine ⟨?_, hd⟩
    clear hd
    induction D using DefNFFD.ind with
    | hmk k rs ds ih =>
      rw [DefNFFD.allRules_mk, List.mem_append] at hr
      rw [DefNFFD.toPropFD_mk, PropFD.occursAtom_mk]
      rcases hr with hrL | hrSub
      · left
        refine ⟨r.toPropRule, List.mem_map.mpr ⟨r, hrL, rfl⟩, Or.inr ?_⟩
        rw [PropFormula.occurs_iff]
        cases hp : lit.isPos with
        | true =>
          left
          exact (DefNFRule.toPropRule_occursWithPol r true lit.atom).mpr ⟨lit, hlit, hp.symm, rfl⟩
        | false =>
          right
          exact (DefNFRule.toPropRule_occursWithPol r false lit.atom).mpr ⟨lit, hlit, hp.symm, rfl⟩
      · rcases List.mem_flatten.mp hrSub with ⟨_, hdMem, hr'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, ih sub hsub hr'⟩

/-- Generalized soundness of positive lexicographic constraints at arbitrary nesting depth:
every defined atom true under `I` with prefix vector `≤ t` belongs to `D.val J`. -/
theorem lexPos_sound_aux {α : Type*} [DecidableEq α] (topDef : List α)
    (I : α → Prop) (v : LexDLVar α → ℤ) (D : DefNFFD α) :
    ∀ (d : ℕ) (t : List ℤ) (J : α → Prop),
      D.WellFormed →
      D.toPropFD.definedAtoms ⊆ { a | a ∈ topDef } →
      (∀ a ∈ topDef, ¬ D.toPropFD.OccursWithPol false a) →
      (∀ r ∈ D.allRules, I r.head → r.eval I) →
      t.length = d →
      DLTheory.Models ⟨I, v⟩ (lexPosConstraintsAt topDef d D) →
      (∀ b ∈ D.toPropFD.openAtoms, b ∉ topDef → (J b ↔ I b)) →
      (∀ b ∈ D.toPropFD.openAtoms, b ∈ topDef → I b →
        lexLeList (lexVec (fun c a ↦ v (true, c, a)) d b) t → J b) →
      ∀ (a : D.toPropFD.definedAtoms), I a.1 →
        lexLeList (lexVec (fun c x ↦ v (true, c, x)) d a.1) t → a ∈ D.toPropFD.val J := by
  let S : Set α := { a | a ∈ topDef }
  let lv : ℕ → α → ℤ := fun c a ↦ v (true, c, a)
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    intro d t J hWF hSub hNoNeg hCompImp hLen hPosSat hExt hLe
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    have hWFD := (PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)
    have hSubD : ∀ sub ∈ ds, sub.toPropFD.definedAtoms ⊆ S := by
      intro sub hsub x hx
      exact hSub (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
    have hNoNegD : ∀ sub ∈ ds, ∀ a ∈ topDef, ¬ sub.toPropFD.OccursWithPol false a := by
      intro sub hsub a ha hocc
      exact hNoNeg a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
        (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hocc⟩))
    have hCompSub : ∀ sub ∈ ds, ∀ r ∈ sub.allRules, I r.head → r.eval I := by
      intro sub hsub r hr
      exact hCompImp r (by
        rw [DefNFFD.allRules_mk]
        exact List.mem_append_right _
          (List.mem_flatten.mpr ⟨sub.allRules, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hr⟩))
    have hLitOpen : ∀ {r : DefNFRule α}, r ∈ rs → ∀ {lit : Lit α}, lit ∈ r.lits →
        lit.atom ∉ (DefNFFD.mk k rs ds).toPropFD.definedAtoms →
        lit.atom ∈ (DefNFFD.mk k rs ds).toPropFD.openAtoms := by
      intro r hr lit hlit hnd
      exact (lit_atom_mem_def_or_open (D := .mk k rs ds)
        (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit).resolve_left hnd
    have hSubOpen : ∀ {sub : DefNFFD α}, sub ∈ ds → ∀ {b : α}, b ∈ sub.toPropFD.openAtoms →
        b ∈ (DefNFFD.mk k rs ds).toPropFD.openAtoms ∨
          b ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms := by
      intro sub hsub b hb
      have h1 := hWFD.2.2.2.2 sub.toPropFD (List.mem_map.mpr ⟨sub, hsub, rfl⟩) hb
      rw [Set.mem_union] at h1
      simpa only [DefNFFD.toPropFD_mk] using h1
    cases k with
    | gfp =>
      rw [lexPosConstraintsAt, DLTheory.models_append] at hPosSat
      rcases hPosSat with ⟨hLocSat, hSubSat⟩
      have hSubSat' : ∀ sub ∈ ds,
          DLTheory.Models ⟨I, v⟩ (lexPosConstraintsAt topDef d sub) := by
        intro sub hsub
        rw [DLTheory.models_iff]
        intro φ hφ
        exact (DLTheory.models_iff ..).mp hSubSat φ
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hφ⟩)
      let X : Set (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms :=
        { a | I a.1 ∧ lexLeList (lexVec lv d a.1) t }
      have hXle : X ≤ (DefNFFD.mk .gfp rs ds).toPropFD.val J := by
        rw [PropFD.val_eq_gfp _ hWFp J (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])]
        apply OrderHom.le_gfp
        let Xloc := PropFD.restrictSet
          (PropFD.localAtoms_subset_definedAtoms (DefNFFD.mk .gfp rs ds).toPropFD) X
        let Jloc := PropFD.overrideVal J Xloc
        have hSubVal : ∀ sub ∈ ds, ∀ (c : sub.toPropFD.definedAtoms),
            I c.1 → lexLeList (lexVec lv d c.1) t → c ∈ sub.toPropFD.val Jloc := by
          intro sub hsub c hIc hLec
          refine ih sub hsub d t Jloc (DefNFFD.wellFormed_subdef hWF hsub) (hSubD sub hsub)
            (hNoNegD sub hsub) (hCompSub sub hsub) hLen (hSubSat' sub hsub) ?_ ?_ c hIc hLec
          · intro b hb hbNotS
            have hbNotL : b ∉ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms :=
              fun h ↦ hbNotS (hSub (PropFD.localAtoms_subset_definedAtoms _ h))
            rcases hSubOpen hsub hb with hbO | hbL
            · dsimp only [Jloc]
              rw [PropFD.overrideVal_of_not_mem _ _ hbNotL]
              exact hExt b hbO hbNotS
            · exact False.elim (hbNotL hbL)
          · intro b hb hbS hIb hLeb
            by_cases hbL : b ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
            · dsimp only [Jloc, Xloc]
              rw [PropFD.overrideVal_of_mem _ _ hbL, PropFD.mem_restrictSet]
              exact ⟨hIb, hLeb⟩
            · rcases hSubOpen hsub hb with hbO | hbL'
              · dsimp only [Jloc]
                rw [PropFD.overrideVal_of_not_mem _ _ hbL]
                exact hLe b hbO hbS hIb hLeb
              · exact False.elim (hbL hbL')
        rintro a ⟨hIa, hLea⟩
        rw [PropFD.op_apply]
        by_cases haL : a.1 ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
        · rw [DefNFFD.opFun_local J X a haL]
          have haL' : a.1 ∈ (PropFD.mk .gfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).localAtoms := DefNFFD.toPropFD_mk .. ▸ haL
          rcases (PropFD.mem_localAtoms_mk ..).mp haL' with ⟨_, hrMem, hrHead⟩
          rcases List.mem_map.mp hrMem with ⟨r, hr, rfl⟩
          rw [DefNFRule.toPropRule_head] at hrHead
          have hStepAtom : ∀ {lit : Lit α}, lit ∈ r.lits →
              (lit.atom ∉ topDef → (lit.eval (PropFD.overrideVal
                (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J Jloc) Xloc) ↔ lit.eval I)) ∧
              (lit.atom ∈ topDef → lit.eval I →
                lexLeList (lexVec lv d lit.atom) (lexVec lv d r.head) →
                lit.eval (PropFD.overrideVal
                  (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J Jloc) Xloc)) := by
            intro lit hlit
            constructor
            · intro hnotS
              have hnd : lit.atom ∉ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms :=
                fun h ↦ hnotS (hSub h)
              have hnl : lit.atom ∉ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms :=
                fun h ↦ hnd (PropFD.localAtoms_subset_definedAtoms _ h)
              have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                intro d' hd' hm
                exact hnd (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨d', hd', hm⟩))
              refine Lit.eval_congr ?_
              rw [PropFD.overrideVal_of_not_mem _ _ hnl,
                PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub]
              exact hExt lit.atom (hLitOpen hr hlit hnd) hnotS
            · intro hS hlitI hleLit
              have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
                (D := .mk .gfp rs ds) hNoNeg
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
              rw [Lit.eval_of_isPos_true hpos] at hlitI ⊢
              have hlet : lexLeList (lexVec lv d lit.atom) t :=
                lexLeList_trans hleLit (hrHead.symm ▸ hLea)
              by_cases hlL : lit.atom ∈ (DefNFFD.mk .gfp rs ds).toPropFD.localAtoms
              · rw [PropFD.overrideVal_of_mem _ _ hlL, PropFD.mem_restrictSet]
                exact ⟨hlitI, hlet⟩
              · rw [PropFD.overrideVal_of_not_mem _ _ hlL]
                by_cases hlSub : ∃ sub ∈ ds, lit.atom ∈ sub.toPropFD.definedAtoms
                · rcases hlSub with ⟨sub, hsub, hlsub⟩
                  rw [PropFD.applySubdefsVal_of_mem hWFD.2.2.2.1 _ _
                    (List.mem_map.mpr ⟨sub, hsub, rfl⟩) hlsub]
                  exact hSubVal sub hsub ⟨lit.atom, hlsub⟩ hlitI hlet
                · push Not at hlSub
                  have hnd : lit.atom ∉ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms := by
                    rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
                    rintro (h1 | ⟨_, hd', hm⟩)
                    · exact hlL (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_localAtoms_mk ..).mpr h1)
                    · rcases List.mem_map.mp hd' with ⟨sub, hsub, rfl⟩
                      exact hlSub sub hsub hm
                  have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                    intro d' hd' hm
                    rcases List.mem_map.mp hd' with ⟨sub, hsub, rfl⟩
                    exact hlSub sub hsub hm
                  rw [PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub]
                  exact hLe lit.atom (hLitOpen hr hlit hnd) hS hlitI hlet
          rw [← hrHead, DefNFFD.evalRuleList_unique hWF _ hr]
          have hRuleSat := (lexPosRuleFormula_eval (fun c a ↦ (true, c, a))
            (fun a ↦ decide (a ∈ topDef)) d false r ⟨I, v⟩).mp
            ((DLTheory.models_iff ..).mp hLocSat _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) (hrHead ▸ hIa)
          have hCompR := hCompImp r
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) (hrHead ▸ hIa)
          cases hk' : r.kind with
          | conj =>
            rw [DefNFRule.eval_of_kind_conj _ hk'] at hCompR ⊢
            rw [hk'] at hRuleSat
            intro lit hlit
            by_cases hS : lit.atom ∈ topDef
            · exact (hStepAtom hlit).2 hS (hCompR lit hlit)
                (hRuleSat lit hlit (decide_eq_true hS) (hCompR lit hlit))
            · exact ((hStepAtom hlit).1 hS).mpr (hCompR lit hlit)
          | disj =>
            rw [DefNFRule.eval_of_kind_disj _ hk']
            rw [hk'] at hRuleSat
            rcases hRuleSat with ⟨lit, hlit, hdef, hlitI, hleLit⟩ | ⟨lit, hlit, hndef, hlitI⟩
            · exact ⟨lit, hlit, (hStepAtom hlit).2 (of_decide_eq_true hdef) hlitI hleLit⟩
            · exact ⟨lit, hlit, ((hStepAtom hlit).1 (of_decide_eq_false hndef)).mpr hlitI⟩
        · have haD' : a.1 ∈ (PropFD.mk .gfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ a.2
          rcases (PropFD.mem_definedAtoms_mk ..).mp haD' with h1 | ⟨_, hdMem, had⟩
          · exact False.elim (haL (by
              rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..), PropFD.mem_localAtoms_mk]
              exact h1))
          · rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            rw [DefNFFD.opFun_subdef hWF J X hsub ⟨a.1, had⟩ a.2]
            exact hSubVal sub hsub ⟨a.1, had⟩ hIa hLea
      intro a hIa hLea
      exact hXle ⟨hIa, hLea⟩
    | lfp =>
      rw [lexPosConstraintsAt, DLTheory.models_append] at hPosSat
      rcases hPosSat with ⟨hLocSat, hSubSat⟩
      have hSubSat' : ∀ sub ∈ ds,
          DLTheory.Models ⟨I, v⟩ (lexPosConstraintsAt topDef (d + 1) sub) := by
        intro sub hsub
        rw [DLTheory.models_iff]
        intro φ hφ
        exact (DLTheory.models_iff ..).mp hSubSat φ
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hφ⟩)
      let T_fin : Finset (List ℤ) :=
        (DefNFFD.mk .lfp rs ds).definedAtomsList.toFinset.image (lexVec lv (d + 1))
      let R : { u : List ℤ // u ∈ T_fin } → { u : List ℤ // u ∈ T_fin } → Prop :=
        fun u₁ u₂ ↦ lexLtList u₁.1 u₂.1
      have _ : IsTrans { u : List ℤ // u ∈ T_fin } R :=
        ⟨fun _ _ _ h₁ h₂ ↦ lexLtList_trans h₁ h₂⟩
      have _ : Std.Irrefl R :=
        ⟨fun u h ↦ lexLtList_irrefl u.1 h⟩
      have hWF_R : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
      let L := (DefNFFD.mk .lfp rs ds).toPropFD.val J
      let Lloc := PropFD.restrictSet
        (PropFD.localAtoms_subset_definedAtoms (DefNFFD.mk .lfp rs ds).toPropFD) L
      let Jloc := PropFD.overrideVal J Lloc
      have hmain : ∀ (u : { u : List ℤ // u ∈ T_fin })
          (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms),
          I a.1 → lexVec lv (d + 1) a.1 = u.1 → lexLeList (lexVec lv d a.1) t → a ∈ L := by
        intro u
        refine hWF_R.induction (C := fun u ↦ ∀ (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms),
          I a.1 → lexVec lv (d + 1) a.1 = u.1 → lexLeList (lexVec lv d a.1) t → a ∈ L) u ?_
        intro u ihU
        have hStep1 : ∀ (a : (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms),
            a.1 ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms →
            I a.1 → lexVec lv (d + 1) a.1 = u.1 → lexLeList (lexVec lv d a.1) t → a ∈ L := by
          intro a haL hIa hVecA hLea
          dsimp only [L]
          rw [← PropFD.op_val _ hWFp J, PropFD.op_apply, DefNFFD.opFun_local J L a haL]
          have haL' : a.1 ∈ (PropFD.mk .lfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).localAtoms := DefNFFD.toPropFD_mk .. ▸ haL
          rcases (PropFD.mem_localAtoms_mk ..).mp haL' with ⟨_, hrMem, hrHead⟩
          rcases List.mem_map.mp hrMem with ⟨r, hr, rfl⟩
          rw [DefNFRule.toPropRule_head] at hrHead
          have hStepAtom : ∀ {lit : Lit α}, lit ∈ r.lits →
              (lit.atom ∉ topDef → (lit.eval (PropFD.overrideVal
                (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J Jloc) Lloc) ↔ lit.eval I)) ∧
              (lit.atom ∈ topDef → lit.eval I →
                lexLtList (lexVec lv (d + 1) lit.atom) (lexVec lv (d + 1) r.head) →
                lit.eval (PropFD.overrideVal
                  (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) J Jloc) Lloc)) := by
            intro lit hlit
            constructor
            · intro hnotS
              have hnd : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms :=
                fun h ↦ hnotS (hSub h)
              have hnl : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
                fun h ↦ hnd (PropFD.localAtoms_subset_definedAtoms _ h)
              have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                intro d' hd' hm
                exact hnd (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                  (Or.inr ⟨d', hd', hm⟩))
              refine Lit.eval_congr ?_
              rw [PropFD.overrideVal_of_not_mem _ _ hnl,
                PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub]
              exact hExt lit.atom (hLitOpen hr hlit hnd) hnotS
            · intro hS hlitI hltLit
              have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg (S := S)
                (D := .mk .lfp rs ds) hNoNeg
                (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hS
              rw [Lit.eval_of_isPos_true hpos] at hlitI ⊢
              have hlePref : lexLeList (lexVec lv d lit.atom) (lexVec lv d r.head) := by
                rw [lexVec_succ, lexVec_succ] at hltLit
                exact lexLeList_of_append_lt
                  ((lexVec_length lv d _).trans (lexVec_length lv d _).symm) hltLit
              have hlet : lexLeList (lexVec lv d lit.atom) t :=
                lexLeList_trans hlePref (hrHead.symm ▸ hLea)
              by_cases hlDef : lit.atom ∈ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms
              · have hu'Mem : lexVec lv (d + 1) lit.atom ∈ T_fin :=
                  Finset.mem_image.mpr ⟨lit.atom,
                    List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList _ _).mpr hlDef), rfl⟩
                have hlInL : (⟨lit.atom, hlDef⟩ :
                    (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms) ∈ L :=
                  ihU ⟨lexVec lv (d + 1) lit.atom, hu'Mem⟩
                    (by change lexLtList _ u.1; rw [← hVecA, ← hrHead]; exact hltLit)
                    ⟨lit.atom, hlDef⟩ hlitI rfl hlet
                by_cases hlL : lit.atom ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
                · rw [PropFD.overrideVal_of_mem _ _ hlL, PropFD.mem_restrictSet]
                  exact hlInL
                · rw [PropFD.overrideVal_of_not_mem _ _ hlL]
                  have hlD' : lit.atom ∈ (PropFD.mk .lfp (rs.map DefNFRule.toPropRule)
                      (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ hlDef
                  rcases (PropFD.mem_definedAtoms_mk ..).mp hlD' with h1 | ⟨_, hd', hlsub⟩
                  · exact False.elim (hlL (DefNFFD.toPropFD_mk .. ▸
                      (PropFD.mem_localAtoms_mk ..).mpr h1))
                  · rcases List.mem_map.mp hd' with ⟨sub, hsub, rfl⟩
                    rw [PropFD.applySubdefsVal_of_mem hWFD.2.2.2.1 _ _
                      (List.mem_map.mpr ⟨sub, hsub, rfl⟩) hlsub]
                    dsimp only [L] at hlInL
                    rw [← PropFD.op_val _ hWFp J, PropFD.op_apply,
                      DefNFFD.opFun_subdef hWF J L hsub ⟨lit.atom, hlsub⟩ hlDef] at hlInL
                    exact hlInL
              · have hlL : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
                  fun h ↦ hlDef (PropFD.localAtoms_subset_definedAtoms _ h)
                have hnsub : ∀ d' ∈ ds.map DefNFFD.toPropFD, lit.atom ∉ d'.definedAtoms := by
                  intro d' hd' hm
                  exact hlDef (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
                    (Or.inr ⟨d', hd', hm⟩))
                rw [PropFD.overrideVal_of_not_mem _ _ hlL,
                  PropFD.applySubdefsVal_of_not_mem _ _ _ hnsub]
                exact hLe lit.atom (hLitOpen hr hlit hlDef) hS hlitI hlet
          rw [← hrHead, DefNFFD.evalRuleList_unique hWF _ hr]
          have hRuleSat := (lexPosRuleFormula_eval (fun c a ↦ (true, c, a))
            (fun a ↦ decide (a ∈ topDef)) (d + 1) true r ⟨I, v⟩).mp
            ((DLTheory.models_iff ..).mp hLocSat _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) (hrHead ▸ hIa)
          have hCompR := hCompImp r
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) (hrHead ▸ hIa)
          cases hk' : r.kind with
          | conj =>
            rw [DefNFRule.eval_of_kind_conj _ hk'] at hCompR ⊢
            rw [hk'] at hRuleSat
            intro lit hlit
            by_cases hS : lit.atom ∈ topDef
            · exact (hStepAtom hlit).2 hS (hCompR lit hlit)
                (hRuleSat lit hlit (decide_eq_true hS) (hCompR lit hlit))
            · exact ((hStepAtom hlit).1 hS).mpr (hCompR lit hlit)
          | disj =>
            rw [DefNFRule.eval_of_kind_disj _ hk']
            rw [hk'] at hRuleSat
            rcases hRuleSat with ⟨lit, hlit, hdef, hlitI, hltLit⟩ | ⟨lit, hlit, hndef, hlitI⟩
            · exact ⟨lit, hlit, (hStepAtom hlit).2 (of_decide_eq_true hdef) hlitI hltLit⟩
            · exact ⟨lit, hlit, ((hStepAtom hlit).1 (of_decide_eq_false hndef)).mpr hlitI⟩
        intro a hIa hVecA hLea
        by_cases haL : a.1 ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
        · exact hStep1 a haL hIa hVecA hLea
        · have haD' : a.1 ∈ (PropFD.mk .lfp (rs.map DefNFRule.toPropRule)
              (ds.map DefNFFD.toPropFD)).definedAtoms := DefNFFD.toPropFD_mk .. ▸ a.2
          rcases (PropFD.mem_definedAtoms_mk ..).mp haD' with h1 | ⟨_, hdMem, had⟩
          · exact False.elim (haL (by
              rw [congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..), PropFD.mem_localAtoms_mk]
              exact h1))
          · rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
            dsimp only [L]
            rw [← PropFD.op_val _ hWFp J, PropFD.op_apply,
              DefNFFD.opFun_subdef hWF J L hsub ⟨a.1, had⟩ a.2]
            refine ih sub hsub (d + 1) u.1 Jloc (DefNFFD.wellFormed_subdef hWF hsub)
              (hSubD sub hsub) (hNoNegD sub hsub) (hCompSub sub hsub)
              (by rw [← hVecA, lexVec_length]) (hSubSat' sub hsub) ?_ ?_
              ⟨a.1, had⟩ hIa (hVecA ▸ lexLeList_refl _)
            · intro b hb hbNotS
              have hbNotL : b ∉ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms :=
                fun h ↦ hbNotS (hSub (PropFD.localAtoms_subset_definedAtoms _ h))
              rcases hSubOpen hsub hb with hbO | hbL
              · dsimp only [Jloc]
                rw [PropFD.overrideVal_of_not_mem _ _ hbNotL]
                exact hExt b hbO hbNotS
              · exact False.elim (hbNotL hbL)
            · intro b hb hbS hIb hLeb
              have hLebPref : lexLeList (lexVec lv d b) t := by
                rw [← hVecA, lexVec_succ, lexVec_succ] at hLeb
                exact lexLeList_trans
                  (lexLeList_of_append_le
                    ((lexVec_length lv d _).trans (lexVec_length lv d _).symm) hLeb) hLea
              by_cases hbL : b ∈ (DefNFFD.mk .lfp rs ds).toPropFD.localAtoms
              · dsimp only [Jloc, Lloc]
                rw [PropFD.overrideVal_of_mem _ _ hbL, PropFD.mem_restrictSet]
                have hbDef := PropFD.localAtoms_subset_definedAtoms _ hbL
                rcases lexLeList_iff_lt_or_eq hLeb with hlt | heq
                · have hu'Mem : lexVec lv (d + 1) b ∈ T_fin :=
                    Finset.mem_image.mpr ⟨b,
                      List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList _ _).mpr hbDef), rfl⟩
                  exact ihU ⟨lexVec lv (d + 1) b, hu'Mem⟩ hlt ⟨b, hbDef⟩ hIb rfl hLebPref
                · exact hStep1 ⟨b, hbDef⟩ hbL hIb heq hLebPref
              · rcases hSubOpen hsub hb with hbO | hbL'
                · dsimp only [Jloc]
                  rw [PropFD.overrideVal_of_not_mem _ _ hbL]
                  exact hLe b hbO hbS hIb hLebPref
                · exact False.elim (hbL hbL')
      intro a hIa hLea
      have huMem : lexVec lv (d + 1) a.1 ∈ T_fin :=
        Finset.mem_image.mpr ⟨a.1,
          List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList _ _).mpr a.2), rfl⟩
      exact hmain ⟨lexVec lv (d + 1) a.1, huMem⟩ a hIa rfl hLea

/-! ### Semantic Positive Tree-Satisfaction Machinery (for Completeness) -/

/-- Semantic positive lexicographic satisfaction for a single rule `r` under valuation `J_ext` and
level map `l : ℕ → α → ℤ`. -/
def lexPosRuleSat {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (d : ℕ) (strict : Bool) (r : DefNFRule α) : Prop :=
  let cmp (b h : α) : Prop :=
    if strict then lexLtList (lexVec l d b) (lexVec l d h)
    else lexLeList (lexVec l d b) (lexVec l d h)
  match r.kind with
  | .conj => ∀ lit ∈ r.lits, lit.atom ∈ S → cmp lit.atom r.head
  | .disj =>
    (∃ lit ∈ r.lits, lit.atom ∈ S ∧ lit.eval J_ext ∧ cmp lit.atom r.head) ∨
    (∃ lit ∈ r.lits, lit.atom ∉ S ∧ lit.eval J_ext)

/-- Recursive semantic positive lexicographic satisfaction over a `DefNFFD` tree for heads in
`active`. -/
def lexPosTreeSat {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (active : Set α) (d : ℕ) : DefNFFD α → Prop
  | .mk .lfp rs ds =>
    (∀ r ∈ rs, r.head ∈ active → lexPosRuleSat S l J_ext (d + 1) true r) ∧
    (∀ sub ∈ ds, lexPosTreeSat S l J_ext active (d + 1) sub)
  | .mk .gfp rs ds =>
    (∀ r ∈ rs, r.head ∈ active → lexPosRuleSat S l J_ext d false r) ∧
    (∀ sub ∈ ds, lexPosTreeSat S l J_ext active d sub)

theorem lexPosRuleSat_of_kind_conj {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (d : ℕ) (strict : Bool) {r : DefNFRule α} (hk : r.kind = .conj) :
    lexPosRuleSat S l J_ext d strict r ↔
      ∀ lit ∈ r.lits, lit.atom ∈ S →
        if strict then lexLtList (lexVec l d lit.atom) (lexVec l d r.head)
        else lexLeList (lexVec l d lit.atom) (lexVec l d r.head) := by
  simp [lexPosRuleSat, hk]

theorem lexPosRuleSat_of_kind_disj {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (d : ℕ) (strict : Bool) {r : DefNFRule α} (hk : r.kind = .disj) :
    lexPosRuleSat S l J_ext d strict r ↔
      (∃ lit ∈ r.lits, lit.atom ∈ S ∧ lit.eval J_ext ∧
        if strict then lexLtList (lexVec l d lit.atom) (lexVec l d r.head)
        else lexLeList (lexVec l d lit.atom) (lexVec l d r.head)) ∨
      (∃ lit ∈ r.lits, lit.atom ∉ S ∧ lit.eval J_ext) := by
  simp [lexPosRuleSat, hk]

theorem lexPosTreeSat_mk_lfp {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (active : Set α) (d : ℕ) (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexPosTreeSat S l J_ext active d (.mk .lfp rs ds) ↔
      (∀ r ∈ rs, r.head ∈ active → lexPosRuleSat S l J_ext (d + 1) true r) ∧
      (∀ sub ∈ ds, lexPosTreeSat S l J_ext active (d + 1) sub) := by
  rw [lexPosTreeSat]

theorem lexPosTreeSat_mk_gfp {α : Type*} (S : Set α) (l : ℕ → α → ℤ) (J_ext : α → Prop)
    (active : Set α) (d : ℕ) (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    lexPosTreeSat S l J_ext active d (.mk .gfp rs ds) ↔
      (∀ r ∈ rs, r.head ∈ active → lexPosRuleSat S l J_ext d false r) ∧
      (∀ sub ∈ ds, lexPosTreeSat S l J_ext active d sub) := by
  rw [lexPosTreeSat]

/-- Semantic tree satisfaction on `{ a | I a }` implies syntactic satisfaction of
`lexPosConstraintsAt`. -/
theorem lexPosTreeSat_imp_models {α : Type*} [DecidableEq α] (topDef : List α)
    (l : ℕ → α → ℤ) (I : α → Prop) (v : LexDLVar α → ℤ)
    (hv : ∀ c a, v (true, c, a) = l c a) (D : DefNFFD α) (d : ℕ)
    (hSat : lexPosTreeSat { a | a ∈ topDef } l I { a | I a } d D) :
    DLTheory.Models ⟨I, v⟩ (lexPosConstraintsAt topDef d D) := by
  have hRule : ∀ (r : DefNFRule α) (d' : ℕ) (strict : Bool),
      (I r.head → lexPosRuleSat { a | a ∈ topDef } l I d' strict r) →
      (lexPosRuleFormula (fun c a ↦ (true, c, a)) (fun a ↦ decide (a ∈ topDef)) d' strict
        r).eval ⟨I, v⟩ := by
    intro r d' strict hR
    rw [lexPosRuleFormula_eval]
    intro hIh
    have h1 := hR hIh
    have hvec : ∀ a, lexVec (fun c x ↦ v (true, c, x)) d' a = lexVec l d' a := by
      intro a; simp only [lexVec, hv]
    cases hk : r.kind with
    | conj =>
      rw [lexPosRuleSat_of_kind_conj _ _ _ _ _ hk] at h1
      intro lit hlit hdef _
      rw [hvec, hvec]
      exact h1 lit hlit (of_decide_eq_true hdef)
    | disj =>
      rw [lexPosRuleSat_of_kind_disj _ _ _ _ _ hk] at h1
      rcases h1 with ⟨lit, hlit, hS, hev, hcmp⟩ | ⟨lit, hlit, hnS, hev⟩
      · left; refine ⟨lit, hlit, decide_eq_true hS, hev, ?_⟩; rwa [hvec, hvec]
      · right; exact ⟨lit, hlit, decide_eq_false hnS, hev⟩
  induction D using DefNFFD.ind generalizing d with
  | hmk k rs ds ih =>
    cases k with
    | lfp =>
      rcases (lexPosTreeSat_mk_lfp ..).mp hSat with ⟨hLoc, hSub⟩
      rw [lexPosConstraintsAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        exact hRule r (d + 1) true (hLoc r hr)
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp (ih sub hsub (d + 1) (hSub sub hsub)) φ hφ'
    | gfp =>
      rcases (lexPosTreeSat_mk_gfp ..).mp hSat with ⟨hLoc, hSub⟩
      rw [lexPosConstraintsAt, DLTheory.models_append]
      refine ⟨?_, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        exact hRule r d false (hLoc r hr)
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨sub, hsub, rfl⟩
        exact (DLTheory.models_iff ..).mp (ih sub hsub d (hSub sub hsub)) φ hφ'

/-- Congruence of `lexPosTreeSat` under agreement on `D.definedAtoms ∪ D.openAtoms`. -/
theorem lexPosTreeSat_congr {α : Type*} {S : Set α} {l₁ l₂ : ℕ → α → ℤ}
    {J₁ J₂ : α → Prop} {active₁ active₂ : Set α} {D : DefNFFD α} {d : ℕ}
    (hL : ∀ x, (x ∈ D.toPropFD.definedAtoms ∨ x ∈ D.toPropFD.openAtoms) → ∀ j, l₁ j x = l₂ j x)
    (hJ : ∀ x, (x ∈ D.toPropFD.definedAtoms ∨ x ∈ D.toPropFD.openAtoms) → (J₁ x ↔ J₂ x))
    (hAct : ∀ x ∈ D.toPropFD.definedAtoms, x ∈ active₂ → x ∈ active₁)
    (hSat : lexPosTreeSat S l₁ J₁ active₁ d D) :
    lexPosTreeSat S l₂ J₂ active₂ d D := by
  have hRule : ∀ {r : DefNFRule α}, r ∈ D.allRules → ∀ (d' : ℕ) (strict : Bool),
      lexPosRuleSat S l₁ J₁ d' strict r → lexPosRuleSat S l₂ J₂ d' strict r := by
    intro r hr d' strict hR
    have hHeadEq : ∀ j, l₁ j r.head = l₂ j r.head :=
      hL r.head (Or.inl (DefNFFD.head_mem_definedAtoms hr))
    have hVecHead : lexVec l₁ d' r.head = lexVec l₂ d' r.head := by
      simp only [lexVec, hHeadEq]
    cases hk : r.kind with
    | conj =>
      rw [lexPosRuleSat_of_kind_conj _ _ _ _ _ hk] at hR ⊢
      intro lit hlit hS
      have hVecLit : lexVec l₁ d' lit.atom = lexVec l₂ d' lit.atom := by
        simp only [lexVec, hL lit.atom (lit_atom_mem_def_or_open hr hlit)]
      have h1 := hR lit hlit hS
      rwa [hVecLit, hVecHead] at h1
    | disj =>
      rw [lexPosRuleSat_of_kind_disj _ _ _ _ _ hk] at hR ⊢
      rcases hR with ⟨lit, hlit, hS, hev, hcmp⟩ | ⟨lit, hlit, hnS, hev⟩
      · left
        have hVecLit : lexVec l₁ d' lit.atom = lexVec l₂ d' lit.atom := by
          simp only [lexVec, hL lit.atom (lit_atom_mem_def_or_open hr hlit)]
        refine ⟨lit, hlit, hS, (Lit.eval_congr (hJ lit.atom (lit_atom_mem_def_or_open hr hlit))).mp
          hev, ?_⟩
        rwa [hVecLit, hVecHead] at hcmp
      · right
        exact ⟨lit, hlit, hnS,
          (Lit.eval_congr (hJ lit.atom (lit_atom_mem_def_or_open hr hlit))).mp hev⟩
  have hmain : ∀ (D' : DefNFFD α) (d' : ℕ),
      (∀ r ∈ D'.allRules, r ∈ D.allRules) →
      (∀ x ∈ D'.toPropFD.definedAtoms, x ∈ D.toPropFD.definedAtoms) →
      lexPosTreeSat S l₁ J₁ active₁ d' D' → lexPosTreeSat S l₂ J₂ active₂ d' D' := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k' rs' ds' ih =>
      intro d' hRules hDefs hSat'
      have hSubRules : ∀ sub ∈ ds', ∀ r ∈ sub.allRules, r ∈ D.allRules := by
        intro sub hsub r hr
        exact hRules r (by
          rw [DefNFFD.allRules_mk]
          exact List.mem_append_right _
            (List.mem_flatten.mpr ⟨sub.allRules, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hr⟩))
      have hSubDefs : ∀ sub ∈ ds',
          ∀ x ∈ sub.toPropFD.definedAtoms, x ∈ D.toPropFD.definedAtoms := by
        intro sub hsub x hx
        exact hDefs x (DefNFFD.toPropFD_mk .. ▸ (PropFD.mem_definedAtoms_mk ..).mpr
          (Or.inr ⟨sub.toPropFD, List.mem_map.mpr ⟨sub, hsub, rfl⟩, hx⟩))
      cases k' with
      | lfp =>
        rcases (lexPosTreeSat_mk_lfp ..).mp hSat' with ⟨hLoc, hSub⟩
        rw [lexPosTreeSat_mk_lfp]
        refine ⟨fun r hr hact ↦ ?_, fun sub hsub ↦
          ih sub hsub (d' + 1) (hSubRules sub hsub) (hSubDefs sub hsub) (hSub sub hsub)⟩
        have hrD : r ∈ D.allRules :=
          hRules r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        exact hRule hrD (d' + 1) true
          (hLoc r hr (hAct r.head (DefNFFD.head_mem_definedAtoms hrD) hact))
      | gfp =>
        rcases (lexPosTreeSat_mk_gfp ..).mp hSat' with ⟨hLoc, hSub⟩
        rw [lexPosTreeSat_mk_gfp]
        refine ⟨fun r hr hact ↦ ?_, fun sub hsub ↦
          ih sub hsub d' (hSubRules sub hsub) (hSubDefs sub hsub) (hSub sub hsub)⟩
        have hrD : r ∈ D.allRules :=
          hRules r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        exact hRule hrD d' false
          (hLoc r hr (hAct r.head (DefNFFD.head_mem_definedAtoms hrD) hact))
  exact hmain D d (fun _ h ↦ h) (fun _ h ↦ h) hSat

/-- Splicing lemma for LFD completeness: combining stage-indexed subdefinition level maps `l_fam m`
according to `rank_fn` preserves `lexPosTreeSat` across arbitrary nested depths inside `sub`. -/
theorem lexPosTreeSat_splice {α : Type*} {S : Set α}
    {l_fam : ℕ → ℕ → α → ℤ} {l_spliced : ℕ → α → ℤ}
    {J_fam : ℕ → α → Prop} {J_full : α → Prop}
    {act_fam : ℕ → Set α} {act_full : Set α}
    {rank_fn : α → ℕ} {d_base : ℕ} {sub : DefNFFD α}
    (hNoNeg : ∀ a ∈ S, ¬ sub.toPropFD.OccursWithPol false a)
    (hSatFam : ∀ m, lexPosTreeSat S (l_fam m) (J_fam m) (act_fam m) (d_base + 1) sub)
    (hActHead : ∀ r ∈ sub.allRules, r.head ∈ act_full →
      r.head ∈ act_fam (rank_fn r.head) ∧
        ∀ j, l_spliced j r.head = l_fam (rank_fn r.head) j r.head)
    (hConjMem : ∀ m, ∀ r ∈ sub.allRules, r.kind = .conj → r.head ∈ act_fam m →
      ∀ lit ∈ r.lits, lit.atom ∈ S → J_fam m lit.atom)
    (hLitS : ∀ r ∈ sub.allRules, r.head ∈ act_full → ∀ lit ∈ r.lits, lit.atom ∈ S →
      J_fam (rank_fn r.head) lit.atom →
      J_full lit.atom ∧
        ((∀ j, l_spliced j lit.atom = l_fam (rank_fn r.head) j lit.atom) ∨
          lexLtList (lexVec l_spliced (d_base + 1) lit.atom)
            (lexVec l_spliced (d_base + 1) r.head)))
    (hLitNotS : ∀ m, ∀ r ∈ sub.allRules, ∀ lit ∈ r.lits, lit.atom ∉ S →
      (J_fam m lit.atom ↔ J_full lit.atom)) :
    lexPosTreeSat S l_spliced J_full act_full (d_base + 1) sub := by
  have hRule : ∀ {r : DefNFRule α}, r ∈ sub.allRules → r.head ∈ act_full →
      ∀ {d' : ℕ}, d_base + 1 ≤ d' → ∀ (strict : Bool),
      lexPosRuleSat S (l_fam (rank_fn r.head)) (J_fam (rank_fn r.head)) d' strict r →
      lexPosRuleSat S l_spliced J_full d' strict r := by
    intro r hr hact d' hd' strict hR
    set m := rank_fn r.head
    rcases hActHead r hr hact with ⟨hactm, hHeadEq⟩
    have hVecHead : lexVec l_spliced d' r.head = lexVec (l_fam m) d' r.head := by
      simp only [lexVec, hHeadEq, m]
    have hCmpTransfer : ∀ {lit : Lit α}, lit ∈ r.lits → lit.atom ∈ S →
        J_fam m lit.atom →
        (if strict then lexLtList (lexVec (l_fam m) d' lit.atom) (lexVec (l_fam m) d' r.head)
         else lexLeList (lexVec (l_fam m) d' lit.atom) (lexVec (l_fam m) d' r.head)) →
        (if strict then lexLtList (lexVec l_spliced d' lit.atom) (lexVec l_spliced d' r.head)
         else lexLeList (lexVec l_spliced d' lit.atom) (lexVec l_spliced d' r.head)) := by
      intro lit hlit hS hJm hcmp
      rcases (hLitS r hr hact lit hlit hS hJm).2 with hEq | hLtBase
      · have hVecLit : lexVec l_spliced d' lit.atom = lexVec (l_fam m) d' lit.atom := by
          simp only [lexVec, hEq, m]
        rwa [hVecLit, hVecHead]
      · rcases lexVec_append_drop l_spliced hd' lit.atom with ⟨t₁, ht₁⟩
        rcases lexVec_append_drop l_spliced hd' r.head with ⟨t₂, ht₂⟩
        have hLtFull : lexLtList (lexVec l_spliced d' lit.atom) (lexVec l_spliced d' r.head) := by
          rw [ht₁, ht₂]; exact lexLtList_append_left t₁ t₂ hLtBase
        cases strict
        · exact lexLeList_of_lt hLtFull
        · exact hLtFull
    cases hk : r.kind with
    | conj =>
      rw [lexPosRuleSat_of_kind_conj _ _ _ _ _ hk] at hR ⊢
      intro lit hlit hS
      exact hCmpTransfer hlit hS (hConjMem m r hr hk hactm lit hlit hS) (hR lit hlit hS)
    | disj =>
      rw [lexPosRuleSat_of_kind_disj _ _ _ _ _ hk] at hR ⊢
      rcases hR with ⟨lit, hlit, hS, hev, hcmp⟩ | ⟨lit, hlit, hnS, hev⟩
      · left
        have hpos : lit.isPos = true := DefNFFD.rule_lits_pos_of_noNeg hNoNeg hr hlit hS
        have hJm : J_fam m lit.atom := (Lit.eval_of_isPos_true hpos).mp hev
        refine ⟨lit, hlit, hS, (Lit.eval_of_isPos_true hpos).mpr
          (hLitS r hr hact lit hlit hS hJm).1, hCmpTransfer hlit hS hJm hcmp⟩
      · right
        exact ⟨lit, hlit, hnS, (Lit.eval_congr (hLitNotS m r hr lit hlit hnS)).mp hev⟩
  have hmain : ∀ (D' : DefNFFD α) (d' : ℕ), d_base + 1 ≤ d' →
      (∀ r ∈ D'.allRules, r ∈ sub.allRules) →
      (∀ m, lexPosTreeSat S (l_fam m) (J_fam m) (act_fam m) d' D') →
      lexPosTreeSat S l_spliced J_full act_full d' D' := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k' rs' ds' ih =>
      intro d' hd' hRules hSat'
      have hSubRules : ∀ sub' ∈ ds', ∀ r ∈ sub'.allRules, r ∈ sub.allRules := by
        intro sub' hsub' r hr
        exact hRules r (by
          rw [DefNFFD.allRules_mk]
          exact List.mem_append_right _
            (List.mem_flatten.mpr ⟨sub'.allRules, List.mem_map.mpr ⟨sub', hsub', rfl⟩, hr⟩))
      cases k' with
      | lfp =>
        rw [lexPosTreeSat_mk_lfp]
        refine ⟨fun r hr hact ↦ ?_, fun sub' hsub' ↦
          ih sub' hsub' (d' + 1) (Nat.le_succ_of_le hd') (hSubRules sub' hsub')
            (fun m ↦ ((lexPosTreeSat_mk_lfp ..).mp (hSat' m)).2 sub' hsub')⟩
        have hrS : r ∈ sub.allRules :=
          hRules r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        exact hRule hrS hact (Nat.le_succ_of_le hd') true
          (((lexPosTreeSat_mk_lfp ..).mp (hSat' (rank_fn r.head))).1 r hr
            (hActHead r hrS hact).1)
      | gfp =>
        rw [lexPosTreeSat_mk_gfp]
        refine ⟨fun r hr hact ↦ ?_, fun sub' hsub' ↦
          ih sub' hsub' d' hd' (hSubRules sub' hsub')
            (fun m ↦ ((lexPosTreeSat_mk_gfp ..).mp (hSat' m)).2 sub' hsub')⟩
        have hrS : r ∈ sub.allRules :=
          hRules r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        exact hRule hrS hact hd' false
          (((lexPosTreeSat_mk_gfp ..).mp (hSat' (rank_fn r.head))).1 r hr
            (hActHead r hrS hact).1)
  exact hmain sub (d_base + 1) le_rfl (fun _ h ↦ h) hSatFam

end Papers.arxiv_1007_3819
