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

public import Papers.arxiv_1007_3819.TheoryTranslation
import Mathlib.Data.Nat.Pairing

/-!
# Base Diagonalization Structure and NNF Encoding for Corollary 3.6

This module provides the finite relational structure `(ℕ, diagStruct)` and the negation-normal-form
syntax, Gödel numbering, De Morgan duality, and single-predicate well-founded semantics used to
prove Corollary 3.6 (`main.tex:292-294`) unconditionally under standard Lean axioms.

## Main definitions

- `DiagSym`, `DiagRel`, `diagLang`, `diagStruct`: finite purely relational vocabulary (6 ternary
  predicates) interpreted on `ℕ` via Cantor pairing `Nat.pair`.
- `encodeEnv`, `encodeTuple`, `envGet`, `slotVal`: environment and tuple coding on `ℕ`.
- `NNF`, `NNF.neg`, `encodeNNF`, `negCode`, `evalNNF`: NNF formulas over `diagLang` plus unary
  `P`, injective Gödel coding, and two-component approximating semantics.
- `nnfPsiHom`, `nnfStable`, `nnfAltOp`, `nnfWfLower`, `nnfWfUpper`, `diagRelation`: well-founded
  semantics of single-predicate NNF GIDs and the diagonal relation `diagRelation`.

## Main results

- `encodeNNF_injective`, `encodeTuple_injective`: injectivity of formula and tuple encodings.
- `not_evalNNF_iff`: De Morgan duality for `evalNNF`.
- `nnfWfLower_eq_lfp_nested`: single-step nested fixpoint characterization of `nnfWfLower`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Finite Relational Vocabulary and Environment/Tuple Coding on `ℕ` -/

/-- The 6 base relation tags of `diagLang` (all interpreted as ternary relations on `ℕ`). -/
inductive DiagSym : Type
  | pair : DiagSym
  | cons : DiagSym
  | lookup : DiagSym
  | zero : DiagSym
  | succ : DiagSym
  | negBody : DiagSym
  deriving DecidableEq

/-- Numeric tag of a `DiagSym` symbol (`0..5`). -/
def DiagSym.toNat : DiagSym → ℕ
  | .pair => 0
  | .cons => 1
  | .lookup => 2
  | .zero => 3
  | .succ => 4
  | .negBody => 5

theorem DiagSym.toNat_injective : Function.Injective DiagSym.toNat := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Relation symbols of `diagLang`: exclusively the 6 ternary symbols of `DiagSym`. -/
inductive DiagRel : ℕ → Type
  | sym : DiagSym → DiagRel 3
  deriving DecidableEq

/-- Finite purely relational vocabulary `diagLang` for the diagonalization structure. -/
abbrev diagLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := DiagRel

/-- Encode a list of natural numbers as a single natural number (`[] ↦ 0`,
`a :: xs ↦ Nat.pair a (encodeEnv xs) + 1`). -/
def encodeEnv : List ℕ → ℕ
  | [] => 0
  | a :: xs => Nat.pair a (encodeEnv xs) + 1

@[simp]
theorem encodeEnv_nil : encodeEnv [] = 0 := by rfl

@[simp]
theorem encodeEnv_cons (a : ℕ) (xs : List ℕ) :
    encodeEnv (a :: xs) = Nat.pair a (encodeEnv xs) + 1 := by rfl

/-- Encode a fixed-arity tuple `Fin n → ℕ` using `cons` pairing. -/
def encodeTuple : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, xs => Nat.pair (xs 0) (encodeTuple (xs ∘ Fin.succ)) + 1

@[simp]
theorem encodeTuple_zero (xs : Fin 0 → ℕ) : encodeTuple xs = 0 := by rfl

@[simp]
theorem encodeTuple_succ {n : ℕ} (xs : Fin (n + 1) → ℕ) :
    encodeTuple xs = Nat.pair (xs 0) (encodeTuple (xs ∘ Fin.succ)) + 1 := by rfl

/-- Look up the `i`-th entry of a `cons`-encoded environment (`0` if out of bounds). -/
def envGet : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, n + 1 => (Nat.unpair n).1
  | i + 1, n + 1 => envGet i (Nat.unpair n).2

@[simp]
theorem envGet_zero_cons (a env : ℕ) : envGet 0 (Nat.pair a env + 1) = a := by
  simp [envGet, Nat.unpair_pair]

@[simp]
theorem envGet_succ_cons (i a env : ℕ) :
    envGet (i + 1) (Nat.pair a env + 1) = envGet i env := by
  simp [envGet, Nat.unpair_pair]

/-- Bottom-indexed stack lookup: slot `s < st.length` sits at de Bruijn index
`st.length - 1 - s`. -/
def slotVal (st : List ℕ) (s : ℕ) : ℕ :=
  envGet (st.length - 1 - s) (encodeEnv st)

theorem slotVal_eq (st : List ℕ) (s : ℕ) :
    slotVal st s = envGet (st.length - 1 - s) (encodeEnv st) := by
  rfl

theorem slotVal_cons_top (a : ℕ) (st : List ℕ) :
    slotVal (a :: st) st.length = a := by
  rw [slotVal_eq, encodeEnv_cons]
  simp

theorem slotVal_cons_old (a : ℕ) (st : List ℕ) {s : ℕ} (hs : s < st.length) :
    slotVal (a :: st) s = slotVal st s := by
  rw [slotVal_eq, slotVal_eq, encodeEnv_cons]
  have hsub : (a :: st).length - 1 - s = (st.length - 1 - s) + 1 := by
    simp only [List.length_cons]
    omega
  rw [hsub, envGet_succ_cons]

/-! ### Negation-Normal-Form Syntax, Gödel Coding, and Semantics -/

/-- Negation-normal-form formulas over `diagLang` plus a single unary defined predicate `P`,
using de Bruijn indices into an environment stack. -/
inductive NNF : Type
  | eqVar (i j : ℕ) : NNF
  | neqVar (i j : ℕ) : NNF
  | posP (i : ℕ) : NNF
  | negP (i : ℕ) : NNF
  | conj (φ ψ : NNF) : NNF
  | disj (φ ψ : NNF) : NNF
  | all (φ : NNF) : NNF
  | ex (φ : NNF) : NNF
  | relPos (s : DiagSym) (i j k : ℕ) : NNF
  | relNeg (s : DiagSym) (i j k : ℕ) : NNF

/-- Syntactic De Morgan negation on `NNF`. -/
def NNF.neg : NNF → NNF
  | .eqVar i j => .neqVar i j
  | .neqVar i j => .eqVar i j
  | .posP i => .negP i
  | .negP i => .posP i
  | .conj φ ψ => .disj φ.neg ψ.neg
  | .disj φ ψ => .conj φ.neg ψ.neg
  | .all φ => .ex φ.neg
  | .ex φ => .all φ.neg
  | .relPos s i j k => .relNeg s i j k
  | .relNeg s i j k => .relPos s i j k

/-- Node encoding `encNode tag payload = Nat.pair tag payload + 1`. -/
def encNode (tag payload : ℕ) : ℕ := Nat.pair tag payload + 1

theorem encNode_eq (tag payload : ℕ) : encNode tag payload = Nat.pair tag payload + 1 := by
  rfl

theorem pair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : Nat.pair a₁ b₁ = Nat.pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h2 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
  exact h2

theorem encNode_inj {t₁ p₁ t₂ p₂ : ℕ} (h : encNode t₁ p₁ = encNode t₂ p₂) :
    t₁ = t₂ ∧ p₁ = p₂ :=
  pair_inj (Nat.succ.inj h)

theorem encNode_ne_zero (tag payload : ℕ) : encNode tag payload ≠ 0 := by
  rw [encNode_eq]; exact Nat.succ_ne_zero _

theorem encodeTuple_injective {n : ℕ} : Function.Injective (@encodeTuple n) := by
  induction n with
  | zero => intro xs ys _; exact Subsingleton.elim xs ys
  | succ n ih =>
    intro xs ys h
    rcases pair_inj (Nat.succ.inj h) with ⟨h0, htail⟩
    have hrest := ih htail
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun hrest j) i

/-- Injective Gödel numbering `encodeNNF : NNF → ℕ`. -/
def encodeNNF : NNF → ℕ
  | .eqVar i j => encNode 0 (Nat.pair i j)
  | .neqVar i j => encNode 1 (Nat.pair i j)
  | .posP i => encNode 2 i
  | .negP i => encNode 3 i
  | .conj φ ψ => encNode 4 (Nat.pair (encodeNNF φ) (encodeNNF ψ))
  | .disj φ ψ => encNode 5 (Nat.pair (encodeNNF φ) (encodeNNF ψ))
  | .all φ => encNode 6 (encodeNNF φ)
  | .ex φ => encNode 7 (encodeNNF φ)
  | .relPos s i j k => encNode 8 (Nat.pair s.toNat (Nat.pair i (Nat.pair j k)))
  | .relNeg s i j k => encNode 9 (Nat.pair s.toNat (Nat.pair i (Nat.pair j k)))

theorem encodeNNF_eqVar (i j : ℕ) : encodeNNF (.eqVar i j) = encNode 0 (Nat.pair i j) := by rfl
theorem encodeNNF_neqVar (i j : ℕ) : encodeNNF (.neqVar i j) = encNode 1 (Nat.pair i j) := by rfl
theorem encodeNNF_posP (i : ℕ) : encodeNNF (.posP i) = encNode 2 i := by rfl
theorem encodeNNF_negP (i : ℕ) : encodeNNF (.negP i) = encNode 3 i := by rfl
theorem encodeNNF_conj (φ ψ : NNF) :
    encodeNNF (.conj φ ψ) = encNode 4 (Nat.pair (encodeNNF φ) (encodeNNF ψ)) := by rfl
theorem encodeNNF_disj (φ ψ : NNF) :
    encodeNNF (.disj φ ψ) = encNode 5 (Nat.pair (encodeNNF φ) (encodeNNF ψ)) := by rfl
theorem encodeNNF_all (φ : NNF) : encodeNNF (.all φ) = encNode 6 (encodeNNF φ) := by rfl
theorem encodeNNF_ex (φ : NNF) : encodeNNF (.ex φ) = encNode 7 (encodeNNF φ) := by rfl
theorem encodeNNF_relPos (s : DiagSym) (i j k : ℕ) :
    encodeNNF (.relPos s i j k) = encNode 8 (Nat.pair s.toNat (Nat.pair i (Nat.pair j k))) := by
  rfl
theorem encodeNNF_relNeg (s : DiagSym) (i j k : ℕ) :
    encodeNNF (.relNeg s i j k) = encNode 9 (Nat.pair s.toNat (Nat.pair i (Nat.pair j k))) := by
  rfl

theorem encodeNNF_injective : Function.Injective encodeNNF := by
  intro φ ψ h
  induction φ generalizing ψ with
  | eqVar i j =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    · rcases pair_inj hp with ⟨rfl, rfl⟩; rfl
    all_goals cases ht
  | neqVar i j =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case neqVar => rcases pair_inj hp with ⟨rfl, rfl⟩; rfl
    all_goals cases ht
  | posP i =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case posP => subst hp; rfl
    all_goals cases ht
  | negP i =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case negP => subst hp; rfl
    all_goals cases ht
  | conj φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case conj => rcases pair_inj hp with ⟨h1, h2⟩; rw [ih₁ h1, ih₂ h2]
    all_goals cases ht
  | disj φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case disj => rcases pair_inj hp with ⟨h1, h2⟩; rw [ih₁ h1, ih₂ h2]
    all_goals cases ht
  | all φ ih =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case all => rw [ih hp]
    all_goals cases ht
  | ex φ ih =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case ex => rw [ih hp]
    all_goals cases ht
  | relPos s i j k =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case relPos =>
      rcases pair_inj hp with ⟨hs, hp1⟩
      rcases pair_inj hp1 with ⟨rfl, hp2⟩
      rcases pair_inj hp2 with ⟨rfl, rfl⟩
      rw [DiagSym.toNat_injective hs]
    all_goals cases ht
  | relNeg s i j k =>
    cases ψ <;> simp only [encodeNNF] at h <;> rcases encNode_inj h with ⟨ht, hp⟩
    case relNeg =>
      rcases pair_inj hp with ⟨hs, hp1⟩
      rcases pair_inj hp1 with ⟨rfl, hp2⟩
      rcases pair_inj hp2 with ⟨rfl, rfl⟩
      rw [DiagSym.toNat_injective hs]
    all_goals cases ht

/-- Code-level negation function mapping `encodeNNF φ ↦ encodeNNF φ.neg` (and `0` on non-codes). -/
noncomputable def negCode (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ φ : NNF, encodeNNF φ = n then encodeNNF (Classical.choose h).neg else 0

theorem negCode_encodeNNF (φ : NNF) : negCode (encodeNNF φ) = encodeNNF φ.neg := by
  classical
  unfold negCode
  have hex : ∃ ψ : NNF, encodeNNF ψ = encodeNNF φ := ⟨φ, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [encodeNNF_injective (Classical.choose_spec hex)]

theorem negCode_of_not_code {n : ℕ} (h : ¬ ∃ φ : NNF, encodeNNF φ = n) : negCode n = 0 := by
  classical
  unfold negCode
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Interpretation of the 6 `DiagSym` predicates on `ℕ`. -/
noncomputable def diagRel : DiagSym → ℕ → ℕ → ℕ → Prop
  | .pair, x, y, z => z = Nat.pair x y
  | .cons, x, y, z => z = Nat.pair x y + 1
  | .lookup, i, env, a => a = envGet i env
  | .zero, x, _, _ => x = 0
  | .succ, x, y, _ => y = x + 1
  | .negBody, e, e', _ => e' = negCode e

@[simp] theorem diagRel_pair (x y z : ℕ) : diagRel .pair x y z ↔ z = Nat.pair x y := by rfl
@[simp] theorem diagRel_cons (x y z : ℕ) : diagRel .cons x y z ↔ z = Nat.pair x y + 1 := by rfl
@[simp] theorem diagRel_lookup (i env a : ℕ) : diagRel .lookup i env a ↔ a = envGet i env := by rfl
@[simp] theorem diagRel_zero (x y z : ℕ) : diagRel .zero x y z ↔ x = 0 := by rfl
@[simp] theorem diagRel_succ (x y z : ℕ) : diagRel .succ x y z ↔ y = x + 1 := by rfl
@[simp] theorem diagRel_negBody (e e' z : ℕ) : diagRel .negBody e e' z ↔ e' = negCode e := by rfl

/-- The infinite `diagLang`-structure on `ℕ`. -/
@[instance_reducible]
noncomputable def diagStruct : diagLang.Structure ℕ where
  funMap f _ := nomatch f
  RelMap R xs :=
    match R with
    | .sym s => diagRel s (xs 0) (xs 1) (xs 2)

@[simp]
theorem diagStruct_relMap (s : DiagSym) (xs : Fin 3 → ℕ) :
    diagStruct.RelMap (.sym s) xs = diagRel s (xs 0) (xs 1) (xs 2) := by
  rfl

/-- Two-component evaluation of an `NNF` formula on `diagStruct`, interpreting positive `P` via
`Pos` and negative `¬ P` via `Neg`. -/
def evalNNF (Pos Neg : ℕ → Prop) : NNF → ℕ → Prop
  | .eqVar i j, env => envGet i env = envGet j env
  | .neqVar i j, env => envGet i env ≠ envGet j env
  | .posP i, env => Pos (envGet i env)
  | .negP i, env => Neg (envGet i env)
  | .conj φ ψ, env => evalNNF Pos Neg φ env ∧ evalNNF Pos Neg ψ env
  | .disj φ ψ, env => evalNNF Pos Neg φ env ∨ evalNNF Pos Neg ψ env
  | .all φ, env => ∀ a : ℕ, evalNNF Pos Neg φ (Nat.pair a env + 1)
  | .ex φ, env => ∃ a : ℕ, evalNNF Pos Neg φ (Nat.pair a env + 1)
  | .relPos s i j k, env => diagRel s (envGet i env) (envGet j env) (envGet k env)
  | .relNeg s i j k, env => ¬ diagRel s (envGet i env) (envGet j env) (envGet k env)

theorem evalNNF_eqVar (Pos Neg : ℕ → Prop) (i j env : ℕ) :
    evalNNF Pos Neg (.eqVar i j) env ↔ envGet i env = envGet j env := by rfl
theorem evalNNF_neqVar (Pos Neg : ℕ → Prop) (i j env : ℕ) :
    evalNNF Pos Neg (.neqVar i j) env ↔ envGet i env ≠ envGet j env := by rfl
theorem evalNNF_posP (Pos Neg : ℕ → Prop) (i env : ℕ) :
    evalNNF Pos Neg (.posP i) env ↔ Pos (envGet i env) := by rfl
theorem evalNNF_negP (Pos Neg : ℕ → Prop) (i env : ℕ) :
    evalNNF Pos Neg (.negP i) env ↔ Neg (envGet i env) := by rfl
theorem evalNNF_conj (Pos Neg : ℕ → Prop) (φ ψ : NNF) (env : ℕ) :
    evalNNF Pos Neg (.conj φ ψ) env ↔ evalNNF Pos Neg φ env ∧ evalNNF Pos Neg ψ env := by rfl
theorem evalNNF_disj (Pos Neg : ℕ → Prop) (φ ψ : NNF) (env : ℕ) :
    evalNNF Pos Neg (.disj φ ψ) env ↔ evalNNF Pos Neg φ env ∨ evalNNF Pos Neg ψ env := by rfl
theorem evalNNF_all (Pos Neg : ℕ → Prop) (φ : NNF) (env : ℕ) :
    evalNNF Pos Neg (.all φ) env ↔ ∀ a : ℕ, evalNNF Pos Neg φ (Nat.pair a env + 1) := by rfl
theorem evalNNF_ex (Pos Neg : ℕ → Prop) (φ : NNF) (env : ℕ) :
    evalNNF Pos Neg (.ex φ) env ↔ ∃ a : ℕ, evalNNF Pos Neg φ (Nat.pair a env + 1) := by rfl
theorem evalNNF_relPos (Pos Neg : ℕ → Prop) (s : DiagSym) (i j k env : ℕ) :
    evalNNF Pos Neg (.relPos s i j k) env ↔
      diagRel s (envGet i env) (envGet j env) (envGet k env) := by rfl
theorem evalNNF_relNeg (Pos Neg : ℕ → Prop) (s : DiagSym) (i j k env : ℕ) :
    evalNNF Pos Neg (.relNeg s i j k) env ↔
      ¬ diagRel s (envGet i env) (envGet j env) (envGet k env) := by rfl

theorem evalNNF_mono {Pos₁ Pos₂ Neg₁ Neg₂ : ℕ → Prop}
    (hP : Pos₁ ≤ Pos₂) (hN : Neg₁ ≤ Neg₂) :
    ∀ (φ : NNF) (env : ℕ), evalNNF Pos₁ Neg₁ φ env → evalNNF Pos₂ Neg₂ φ env
  | .eqVar _ _, _, h => h
  | .neqVar _ _, _, h => h
  | .posP _, _, h => hP _ h
  | .negP _, _, h => hN _ h
  | .conj φ ψ, _, ⟨h1, h2⟩ => ⟨evalNNF_mono hP hN φ _ h1, evalNNF_mono hP hN ψ _ h2⟩
  | .disj φ ψ, _, h => h.imp (evalNNF_mono hP hN φ _) (evalNNF_mono hP hN ψ _)
  | .all φ, _, h => fun a ↦ evalNNF_mono hP hN φ _ (h a)
  | .ex φ, _, ⟨a, ha⟩ => ⟨a, evalNNF_mono hP hN φ _ ha⟩
  | .relPos _ _ _ _, _, h => h
  | .relNeg _ _ _ _, _, h => h

/-- De Morgan duality for `evalNNF`. -/
theorem not_evalNNF_iff (Pos Neg : ℕ → Prop) :
    ∀ (φ : NNF) (env : ℕ),
      ¬ evalNNF Pos Neg φ env ↔
        evalNNF (fun x ↦ ¬ Neg x) (fun x ↦ ¬ Pos x) φ.neg env
  | .eqVar _ _, _ => Iff.rfl
  | .neqVar _ _, _ => Classical.not_not
  | .posP _, _ => Iff.rfl
  | .negP _, _ => Iff.rfl
  | .conj φ ψ, env => by
    simp only [evalNNF, NNF.neg, not_and_or, not_evalNNF_iff Pos Neg φ, not_evalNNF_iff Pos Neg ψ]
  | .disj φ ψ, env => by
    simp only [evalNNF, NNF.neg, not_or, not_evalNNF_iff Pos Neg φ, not_evalNNF_iff Pos Neg ψ]
  | .all φ, env => by
    simp only [evalNNF, NNF.neg, not_forall, not_evalNNF_iff Pos Neg φ]
  | .ex φ, env => by
    simp only [evalNNF, NNF.neg, not_exists, not_evalNNF_iff Pos Neg φ]
  | .relPos _ _ _ _, _ => Iff.rfl
  | .relNeg _ _ _ _, _ => Classical.not_not

/-! ### Abstract Well-Founded Semantics of Single-Predicate NNF GIDs -/

/-- Immediate consequence operator `Ψ_ψ(X, Y) = (x ↦ evalNNF X (¬ Y) ψ [x])`. -/
def nnfPsiHom (ψ : NNF) (Y : ℕ → Prop) : (ℕ → Prop) →o (ℕ → Prop) :=
  ⟨fun X x ↦ evalNNF X (fun a ↦ ¬ Y a) ψ (Nat.pair x 0 + 1),
   fun _ _ hX _ hx ↦ evalNNF_mono hX (le_refl _) ψ _ hx⟩

theorem nnfPsiHom_apply (ψ : NNF) (Y X : ℕ → Prop) (x : ℕ) :
    nnfPsiHom ψ Y X x = evalNNF X (fun a ↦ ¬ Y a) ψ (Nat.pair x 0 + 1) := by
  rfl

/-- Stable operator `S_ψ(Y) = lfp(X ↦ Ψ_ψ(X, Y))`. -/
noncomputable def nnfStable (ψ : NNF) (Y : ℕ → Prop) : ℕ → Prop :=
  (nnfPsiHom ψ Y).lfp

theorem nnfStable_eq_lfp (ψ : NNF) (Y : ℕ → Prop) :
    nnfStable ψ Y = (nnfPsiHom ψ Y).lfp := by
  rfl

theorem nnfStable_anti (ψ : NNF) : Antitone (nnfStable ψ) := by
  intro Y₁ Y₂ hY
  apply OrderHom.lfp_le
  intro x hx
  have hle : nnfPsiHom ψ Y₂ (nnfStable ψ Y₁) x → nnfPsiHom ψ Y₁ (nnfStable ψ Y₁) x :=
    evalNNF_mono (le_refl _) (fun a ha h1 ↦ ha (hY a h1)) ψ _
  have hfix : nnfPsiHom ψ Y₁ (nnfStable ψ Y₁) = nnfStable ψ Y₁ := (nnfPsiHom ψ Y₁).map_lfp
  exact hfix ▸ hle hx

/-- Alternating monotone operator `X ↦ S_ψ(S_ψ(X))`. -/
noncomputable def nnfAltOp (ψ : NNF) : (ℕ → Prop) →o (ℕ → Prop) :=
  ⟨fun X ↦ nnfStable ψ (nnfStable ψ X),
   fun _ _ hX ↦ nnfStable_anti ψ (nnfStable_anti ψ hX)⟩

theorem nnfAltOp_apply (ψ : NNF) (X : ℕ → Prop) :
    nnfAltOp ψ X = nnfStable ψ (nnfStable ψ X) := by
  rfl

/-- Well-founded lower bound `W_t(ψ) = lfp(S_ψ ∘ S_ψ)`. -/
noncomputable def nnfWfLower (ψ : NNF) : ℕ → Prop :=
  (nnfAltOp ψ).lfp

theorem nnfWfLower_eq_lfp (ψ : NNF) :
    nnfWfLower ψ = (nnfAltOp ψ).lfp := by
  rfl

/-- Well-founded upper bound `W_p(ψ) = S_ψ(W_t(ψ))`. -/
noncomputable def nnfWfUpper (ψ : NNF) : ℕ → Prop :=
  nnfStable ψ (nnfWfLower ψ)

theorem nnfWfUpper_eq (ψ : NNF) :
    nnfWfUpper ψ = nnfStable ψ (nnfWfLower ψ) := by
  rfl

/-- Single-step nested monotone operator `X ↦ Ψ_ψ(X, S_ψ(X))`. -/
noncomputable def nnfNestedOp (ψ : NNF) : (ℕ → Prop) →o (ℕ → Prop) :=
  ⟨fun X ↦ nnfPsiHom ψ (nnfStable ψ X) X, fun X₁ X₂ hX x hx ↦ by
    dsimp only at hx ⊢
    rw [nnfPsiHom_apply] at hx ⊢
    exact evalNNF_mono hX (fun a ha h1 ↦ ha (nnfStable_anti ψ hX a h1)) ψ (Nat.pair x 0 + 1) hx⟩

theorem nnfNestedOp_apply (ψ : NNF) (X : ℕ → Prop) (x : ℕ) :
    nnfNestedOp ψ X x = evalNNF X (fun a ↦ ¬ nnfStable ψ X a) ψ (Nat.pair x 0 + 1) := by
  rfl

/-- Single-step nested fixpoint characterization `W_t(ψ) = lfp(X ↦ Ψ_ψ(X, S_ψ(X)))`. -/
theorem nnfWfLower_eq_lfp_nested (ψ : NNF) :
    nnfWfLower ψ = (nnfNestedOp ψ).lfp := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    change nnfStable ψ (nnfStable ψ (nnfNestedOp ψ).lfp) ≤ (nnfNestedOp ψ).lfp
    apply OrderHom.lfp_le
    exact (nnfNestedOp ψ).map_lfp.le
  · apply OrderHom.lfp_le
    change nnfPsiHom ψ (nnfStable ψ (nnfWfLower ψ)) (nnfWfLower ψ) ≤ nnfWfLower ψ
    have hfix : nnfStable ψ (nnfStable ψ (nnfWfLower ψ)) = nnfWfLower ψ := (nnfAltOp ψ).map_lfp
    have hpsi : nnfPsiHom ψ (nnfStable ψ (nnfWfLower ψ))
        (nnfStable ψ (nnfStable ψ (nnfWfLower ψ))) =
        nnfStable ψ (nnfStable ψ (nnfWfLower ψ)) :=
      (nnfPsiHom ψ (nnfStable ψ (nnfWfLower ψ))).map_lfp
    rw [hfix] at hpsi
    exact hpsi.le

/-- The diagonal relation `diagRelation e` holds iff `e = encodeNNF ψ` for some `ψ` and
`Nat.pair 0 (Nat.pair e 0 + 1) ∉ nnfWfUpper ψ`. -/
def diagRelation (e : ℕ) : Prop :=
  ∃ ψ : NNF, encodeNNF ψ = e ∧ ¬ nnfWfUpper ψ (Nat.pair 0 (Nat.pair e 0 + 1))

theorem diagRelation_iff (e : ℕ) :
    diagRelation e ↔ ∃ ψ : NNF, encodeNNF ψ = e ∧ ¬ nnfWfUpper ψ (Nat.pair 0 (Nat.pair e 0 + 1)) :=
  Iff.rfl

end Papers.arxiv_1007_3819
