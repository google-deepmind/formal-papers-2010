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

public import Papers.arxiv_1001_2160.EMA
public import Mathlib.Logic.Relation
public import CslibFrontier.Computability.PostCorrespondence.Rewrite

/-!
# Grammars, External Nondeterminism, and the Literal `𝒞_gra` Disproofs

This module formalizes Section 7 (`Grammars` and the external nondeterministic EMA class `𝒞_gra`,
`main.tex:1245-1322`) of Serge Grigorieff and Pierre Valarcher, *"Evolving MultiAlgebras unify
all usual sequential computation models"* (`arXiv:1001.2160`), bridging semi-Thue string rewriting
with `Cslib.PostCorrespondence.Rewrites` from `CslibFrontier`.

## Formalization findings

Section 7 interprets the static substitution operations `subst_i : ℕ × Σ* → Σ*` as **total**
functions (`main.tex:1285-1287`), and claims on line 1314 that *"iteration of substitutions is
also a substitution"*. We prove:

1. **Forward direction (literal total `subst_i`) holds**: every grammar `G` compiles to a
   `TotalGrammarEMA` whose reachability relation `WordReaches` equals `G.Reaches`
   (`grammar_to_totalGrammarEMA`).
2. **Line 1314 and the converse fail under literal total `subst_i`**: with `Σ = Bool` and
   single rule `([true, false], [true])`, iterating total `subst_0` twice is not representable as
   any single total substitution (`totalSubst_comp_not_single_subst`), and the resulting
   `TotalGrammarEMA` (0 tests, 1 functional) has a reachability relation matched by no grammar
   (`grammar_converse_counterexample_total_subst`).
3. **Sharp repair (partial `subst_i`)**: the normal-form algebra (`PartialTermNF`,
   `eval_composePartialNF`, `partialTermNF_eq_const`, `common_matchesAt_dichotomy`) established
   here drives the exact bidirectional representation theorem for `PartialGrammarEMA` in
   `GrammarRep.lean`.

## Main definitions

* `Papers.arxiv_1001_2160.GrammarRule`, `Grammar`: finite semi-Thue rewriting systems.
* `Papers.arxiv_1001_2160.MatchesAt`, `totalSubst`, `partialSubst`: literal total and repaired
  partial substitution operations.
* `Papers.arxiv_1001_2160.TotalGrammarEMA`, `PartialGrammarEMA`: literal and repaired `𝒞_gra`.

## Main results

* `grammar_step_iff_cslib_rewrites`, `grammar_reaches_iff_cslib_rewrites`: equivalence with
  `Cslib.PostCorrespondence.Rewrites` (`CslibFrontier`).
* `grammar_to_totalGrammarEMA`: forward representation theorem for literal total `subst_i`.
* `totalSubst_comp_not_single_subst`, `grammar_converse_counterexample_total_subst`: public
  `0`-sorry disproofs of `main.tex:1314` and the converse under literal total `subst_i`.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

private theorem part_get_of_eq {α : Type*} {p : Part α} {a : α}
    (hd : p.Dom) (h : p = Part.some a) : p.get hd = a := by
  subst h; rfl

/-! ### Finite grammars and bridge with `Cslib.PostCorrespondence.Rewrites` -/

/-- A grammar rewriting rule `(u, v) ∈ Σ* × Σ*` (`main.tex:1246-1247`). -/
@[ext]
structure GrammarRule (Γ : Type u) : Type u where
  /-- Left-hand factor `u`. -/
  lhs : List Γ
  /-- Right-hand replacement `v`. -/
  rhs : List Γ

/-- A grammar: a finite list of rewriting rules over an alphabet `Γ` (`main.tex:1245-1255`). -/
structure Grammar (Γ : Type u) : Type u where
  /-- Finite list of production rules `(u_i, v_i)`. -/
  rules : List (GrammarRule Γ)

/-- One rewriting step of a grammar: `U = P ++ u ++ S ↦ V = P ++ v ++ S` (`main.tex:1253-1254`). -/
@[expose] def Grammar.Step {Γ : Type u} (G : Grammar Γ) (U V : List Γ) : Prop :=
  ∃ r ∈ G.rules, ∃ P S : List Γ, U = P ++ r.lhs ++ S ∧ V = P ++ r.rhs ++ S

theorem Grammar.step_iff {Γ : Type u} (G : Grammar Γ) (U V : List Γ) :
    G.Step U V ↔ ∃ r ∈ G.rules, ∃ P S : List Γ, U = P ++ r.lhs ++ S ∧ V = P ++ r.rhs ++ S :=
  Iff.rfl

/-- The reachability relation `R ⊆ Σ* × Σ*` of a grammar (`main.tex:1248-1255`). -/
@[expose] def Grammar.Reaches {Γ : Type u} (G : Grammar Γ) : List Γ → List Γ → Prop :=
  Relation.ReflTransGen G.Step

theorem Grammar.reaches_eq {Γ : Type u} (G : Grammar Γ) :
    G.Reaches = Relation.ReflTransGen G.Step := rfl

/-- View the rules of a grammar as a predicate on `Cslib.PostCorrespondence.Domino Γ`. -/
@[expose] def Grammar.toDominoPred {Γ : Type u} (G : Grammar Γ) :
    Cslib.PostCorrespondence.Domino Γ → Prop :=
  fun d ↦ ∃ r ∈ G.rules, d = ⟨r.lhs, r.rhs⟩

theorem grammar_step_iff_cslib_rewrites {Γ : Type u} (G : Grammar Γ) (U V : List Γ) :
    G.Step U V ↔ Cslib.PostCorrespondence.Rewrites G.toDominoPred U V := by
  constructor
  · rintro ⟨r, hr, P, S, hU, hV⟩
    exact ⟨P, ⟨r.lhs, r.rhs⟩, S, ⟨r, hr, rfl⟩, hU, hV⟩
  · rintro ⟨P, d, S, ⟨r, hr, rfl⟩, hU, hV⟩
    exact ⟨r, hr, P, S, hU, hV⟩

theorem grammar_reaches_iff_cslib_rewrites {Γ : Type u} (G : Grammar Γ) (U V : List Γ) :
    G.Reaches U V ↔
      Relation.ReflTransGen (Cslib.PostCorrespondence.Rewrites G.toDominoPred) U V := by
  have hrel : G.Step = Cslib.PostCorrespondence.Rewrites G.toDominoPred := by
    funext U V
    exact propext (grammar_step_iff_cslib_rewrites G U V)
  rw [Grammar.Reaches, hrel]

theorem grammar_reaches_append_left {Γ : Type u} (G : Grammar Γ) {U V : List Γ}
    (h : G.Reaches U V) (W : List Γ) : G.Reaches (W ++ U) (W ++ V) := by
  rw [grammar_reaches_iff_cslib_rewrites] at h ⊢
  exact Cslib.PostCorrespondence.reflTransGen_rewrites_append_left h W

theorem grammar_reaches_append_right {Γ : Type u} (G : Grammar Γ) {U V : List Γ}
    (h : G.Reaches U V) (W : List Γ) : G.Reaches (U ++ W) (V ++ W) := by
  rw [grammar_reaches_iff_cslib_rewrites] at h ⊢
  exact Cslib.PostCorrespondence.reflTransGen_rewrites_append_right h W

/-! ### Factor matching, total substitution, and partial substitution -/

/-- `U` contains factor `u` at position `p`: `U = P ++ u ++ S` with `P.length = p`. -/
@[expose] def MatchesAt {Γ : Type u} (u : List Γ) (p : ℕ) (U : List Γ) : Prop :=
  ∃ P S : List Γ, P.length = p ∧ U = P ++ u ++ S

/-- Literal total substitution (`main.tex:1285-1287`): if `U` contains `u` at position `p`,
replace that occurrence by `v`; otherwise leave `U` unchanged. -/
@[expose] noncomputable def totalSubst {Γ : Type u}
    (u v : List Γ) (p : ℕ) (U : List Γ) : List Γ := by
  classical
  exact if MatchesAt u p U then U.take p ++ v ++ U.drop (p + u.length) else U

/-- Repaired partial substitution: if `U` contains `u` at position `p`, replace that occurrence
by `v`; otherwise undefined (`Part.none`). -/
@[expose] def partialSubst {Γ : Type u}
    (u v : List Γ) (p : ℕ) (U : List Γ) : Part (List Γ) :=
  ⟨MatchesAt u p U, fun _ ↦ U.take p ++ v ++ U.drop (p + u.length)⟩

private theorem take_drop_of_decomp {Γ : Type u} {P u S U : List Γ} {p : ℕ}
    (hP : P.length = p) (hU : U = P ++ u ++ S) :
    U.take p = P ∧ U.drop (p + u.length) = S := by
  subst hU
  subst hP
  constructor
  · rw [List.append_assoc, List.take_left]
  · rw [← List.length_append, List.drop_left]

theorem totalSubst_of_decomp {Γ : Type u} {u v P S U : List Γ} {p : ℕ}
    (hP : P.length = p) (hU : U = P ++ u ++ S) :
    totalSubst u v p U = P ++ v ++ S := by
  classical
  have hm : MatchesAt u p U := ⟨P, S, hP, hU⟩
  have ⟨ht, hd⟩ := take_drop_of_decomp hP hU
  unfold totalSubst
  simp only [hm, ↓reduceIte, ht, hd]

theorem totalSubst_of_not_matchesAt {Γ : Type u} {u v U : List Γ} {p : ℕ}
    (h : ¬ MatchesAt u p U) : totalSubst u v p U = U := by
  classical
  unfold totalSubst
  simp [h]

theorem partialSubst_of_decomp {Γ : Type u} {u v P S U : List Γ} {p : ℕ}
    (hP : P.length = p) (hU : U = P ++ u ++ S) :
    partialSubst u v p U = Part.some (P ++ v ++ S) := by
  have hm : MatchesAt u p U := ⟨P, S, hP, hU⟩
  have ⟨ht, hd⟩ := take_drop_of_decomp hP hU
  apply Part.ext'
  · simp [partialSubst, hm]
  · intro _ _
    simp [partialSubst, ht, hd]

theorem mem_partialSubst_iff {Γ : Type u} (u v : List Γ) (p : ℕ) (U V : List Γ) :
    V ∈ partialSubst u v p U ↔
      ∃ P S : List Γ, P.length = p ∧ U = P ++ u ++ S ∧ V = P ++ v ++ S := by
  constructor
  · rintro ⟨⟨P, S, hP, hU⟩, hget⟩
    have ⟨ht, hd⟩ := take_drop_of_decomp hP hU
    refine ⟨P, S, hP, hU, ?_⟩
    simpa [partialSubst, ht, hd] using hget.symm
  · rintro ⟨P, S, hP, hU, rfl⟩
    rw [partialSubst_of_decomp hP hU]
    exact Part.mem_some _

theorem matchesAt_of_prefix {Γ : Type u} {u₁ u₂ U : List Γ} {p : ℕ}
    (hpre : u₁ <+: u₂) (hm : MatchesAt u₂ p U) : MatchesAt u₁ p U := by
  obtain ⟨r, rfl⟩ := hpre
  obtain ⟨P, S, hP, hU⟩ := hm
  exact ⟨P, r ++ S, hP, by simpa [List.append_assoc] using hU⟩

theorem matchesAt_prefix_comparable {Γ : Type u} {u₁ u₂ U : List Γ} {p : ℕ}
    (h₁ : MatchesAt u₁ p U) (h₂ : MatchesAt u₂ p U) : u₁ <+: u₂ ∨ u₂ <+: u₁ := by
  obtain ⟨P₁, S₁, hP₁, hU₁⟩ := h₁
  obtain ⟨P₂, S₂, hP₂, hU₂⟩ := h₂
  have heq : P₁ ++ (u₁ ++ S₁) = P₂ ++ (u₂ ++ S₂) := by
    simpa [List.append_assoc] using hU₁.symm.trans hU₂
  obtain ⟨_, htail⟩ := List.append_inj heq (hP₁.trans hP₂.symm)
  rcases List.append_eq_append_iff.mp htail with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
  · exact Or.inl ⟨r, hr.symm⟩
  · exact Or.inr ⟨r, hr.symm⟩

/-! ### Normal forms and composition closure for partial substitutions -/

/-- Exact normal form of a sort-`List Γ` ground term in `PartialGrammarEMA`. -/
inductive PartialTermNF (Γ : Type u) : Type u
  | idWord
  | subst (u v : List Γ)
  | undef

/-- Evaluate a `PartialTermNF` at position `p` and word `U`. -/
@[expose] def PartialTermNF.eval {Γ : Type u} (p : ℕ) (U : List Γ) :
    PartialTermNF Γ → Part (List Γ)
  | .idWord => Part.some U
  | .subst u v => partialSubst u v p U
  | .undef => Part.none

@[simp] theorem PartialTermNF.eval_idWord {Γ : Type u} (p : ℕ) (U : List Γ) :
    PartialTermNF.eval p U .idWord = Part.some U := rfl

@[simp] theorem PartialTermNF.eval_subst {Γ : Type u} (p : ℕ) (U u v : List Γ) :
    PartialTermNF.eval p U (.subst u v) = partialSubst u v p U := rfl

@[simp] theorem PartialTermNF.eval_undef {Γ : Type u} (p : ℕ) (U : List Γ) :
    PartialTermNF.eval p U .undef = Part.none := rfl

/-- Compose `partialSubst u₂ v₂ p` after a `PartialTermNF`. -/
@[expose] noncomputable def composePartialNF {Γ : Type u}
    (u₂ v₂ : List Γ) : PartialTermNF Γ → PartialTermNF Γ
  | .idWord => .subst u₂ v₂
  | .undef => .undef
  | .subst u₁ v₁ => by
      classical
      exact if h₁ : ∃ r : List Γ, v₁ = u₂ ++ r then
        .subst u₁ (v₂ ++ h₁.choose)
      else if h₂ : ∃ r : List Γ, u₂ = v₁ ++ r then
        .subst (u₁ ++ h₂.choose) v₂
      else
        .undef

/-- Exact composition closure of partial substitutions (`composePartialNF`). -/
theorem eval_composePartialNF {Γ : Type u} (u₂ v₂ : List Γ) (nf : PartialTermNF Γ)
    (p : ℕ) (U : List Γ) :
    (nf.eval p U).bind (partialSubst u₂ v₂ p) = (composePartialNF u₂ v₂ nf).eval p U := by
  classical
  cases nf with
  | idWord => simp [composePartialNF]
  | undef => simp [composePartialNF]
  | subst u₁ v₁ =>
    ext V
    rw [Part.mem_bind_iff]
    unfold composePartialNF
    by_cases h₁ : ∃ r : List Γ, v₁ = u₂ ++ r
    · simp only [h₁, ↓reduceDIte, PartialTermNF.eval_subst, mem_partialSubst_iff]
      set r := h₁.choose
      have hr : v₁ = u₂ ++ r := h₁.choose_spec
      constructor
      · rintro ⟨W, ⟨P₁, S₁, hP₁, hU, hW₁⟩, ⟨P₂, S₂, hP₂, hW₂, hV⟩⟩
        have hW : P₁ ++ (v₁ ++ S₁) = P₂ ++ (u₂ ++ S₂) := by
          simpa [List.append_assoc] using hW₁.symm.trans hW₂
        obtain ⟨rfl, htail⟩ := List.append_inj hW (hP₁.trans hP₂.symm)
        rw [hr, List.append_assoc] at htail
        have hS₂ : r ++ S₁ = S₂ := List.append_cancel_left htail
        refine ⟨P₁, S₁, hP₁, hU, ?_⟩
        simpa [hS₂, List.append_assoc] using hV
      · rintro ⟨P, S, hP, hU, hV⟩
        refine ⟨P ++ v₁ ++ S, ⟨P, S, hP, hU, rfl⟩, ⟨P, r ++ S, hP, ?_, ?_⟩⟩
        · simp [hr, List.append_assoc]
        · simpa [List.append_assoc] using hV
    · by_cases h₂ : ∃ r : List Γ, u₂ = v₁ ++ r
      · simp only [h₁, h₂, ↓reduceDIte, PartialTermNF.eval_subst, mem_partialSubst_iff]
        set r := h₂.choose
        have hr : u₂ = v₁ ++ r := h₂.choose_spec
        constructor
        · rintro ⟨W, ⟨P₁, S₁, hP₁, hU, hW₁⟩, ⟨P₂, S₂, hP₂, hW₂, hV⟩⟩
          have hW : P₁ ++ (v₁ ++ S₁) = P₂ ++ (u₂ ++ S₂) := by
            simpa [List.append_assoc] using hW₁.symm.trans hW₂
          obtain ⟨rfl, htail⟩ := List.append_inj hW (hP₁.trans hP₂.symm)
          rw [hr, List.append_assoc] at htail
          have hS₁ : S₁ = r ++ S₂ := List.append_cancel_left htail
          refine ⟨P₁, S₂, hP₁, ?_, hV⟩
          simpa [hS₁, List.append_assoc] using hU
        · rintro ⟨P, S, hP, hU, hV⟩
          refine ⟨P ++ v₁ ++ (r ++ S), ⟨P, r ++ S, hP, ?_, rfl⟩, ⟨P, S, hP, ?_, hV⟩⟩
          · simpa [List.append_assoc] using hU
          · simp [hr, List.append_assoc]
      · simp only [h₁, h₂, ↓reduceDIte, PartialTermNF.eval_undef, PartialTermNF.eval_subst,
          Part.notMem_none, iff_false]
        rintro ⟨W, hW₁, hW₂⟩
        rw [mem_partialSubst_iff] at hW₁ hW₂
        obtain ⟨P₁, S₁, hP₁, _, hW1⟩ := hW₁
        obtain ⟨P₂, S₂, hP₂, hW2, _⟩ := hW₂
        have hW : P₁ ++ (v₁ ++ S₁) = P₂ ++ (u₂ ++ S₂) := by
          simpa [List.append_assoc] using hW1.symm.trans hW2
        obtain ⟨_, htail⟩ := List.append_inj hW (hP₁.trans hP₂.symm)
        rcases List.append_eq_append_iff.mp htail with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
        · exact h₂ ⟨r, hr⟩
        · exact h₁ ⟨r, hr⟩

/-- Constant truth value of equality between two `PartialTermNF` values whenever both are defined
at the same `(p, U)`. -/
@[expose] noncomputable def partialTermNFEqConst {Γ : Type u} :
    PartialTermNF Γ → PartialTermNF Γ → Bool
  | .idWord, .idWord => true
  | .idWord, .subst u v => @decide (u = v) (Classical.propDecidable _)
  | .subst u v, .idWord => @decide (u = v) (Classical.propDecidable _)
  | .subst u₁ v₁, .subst u₂ v₂ => by
      classical
      exact if h₁ : ∃ r : List Γ, u₁ = u₂ ++ r then
        decide (v₁ = v₂ ++ h₁.choose)
      else if h₂ : ∃ r : List Γ, u₂ = u₁ ++ r then
        decide (v₁ ++ h₂.choose = v₂)
      else
        false
  | _, _ => false

theorem partialTermNF_eq_const {Γ : Type u} (nf₁ nf₂ : PartialTermNF Γ)
    {p : ℕ} {U : List Γ}
    (hd₁ : (nf₁.eval p U).Dom) (hd₂ : (nf₂.eval p U).Dom) :
    ((nf₁.eval p U).get hd₁ = (nf₂.eval p U).get hd₂) ↔
      partialTermNFEqConst nf₁ nf₂ = true := by
  cases nf₁ with
  | undef => exact False.elim hd₁
  | idWord =>
    cases nf₂ with
    | undef => exact False.elim hd₂
    | idWord => simp [PartialTermNF.eval, partialTermNFEqConst]
    | subst u v =>
      have ⟨P, S, hP, hU⟩ := hd₂
      have hget : (partialSubst u v p U).get hd₂ = P ++ v ++ S :=
        part_get_of_eq hd₂ (partialSubst_of_decomp hP hU)
      change U = (partialSubst u v p U).get hd₂ ↔ partialTermNFEqConst .idWord (.subst u v) = true
      rw [hget, hU]
      simp only [partialTermNFEqConst, decide_eq_true_eq]
      constructor
      · intro h; exact List.append_cancel_left (List.append_cancel_right h)
      · intro h; rw [h]
  | subst u₁ v₁ =>
    cases nf₂ with
    | undef => exact False.elim hd₂
    | idWord =>
      have ⟨P, S, hP, hU⟩ := hd₁
      have hget : (partialSubst u₁ v₁ p U).get hd₁ = P ++ v₁ ++ S :=
        part_get_of_eq hd₁ (partialSubst_of_decomp hP hU)
      change (partialSubst u₁ v₁ p U).get hd₁ = U ↔
        partialTermNFEqConst (.subst u₁ v₁) .idWord = true
      rw [hget, hU]
      simp only [partialTermNFEqConst, decide_eq_true_eq]
      constructor
      · intro h; exact (List.append_cancel_left (List.append_cancel_right h)).symm
      · intro h; rw [h]
    | subst u₂ v₂ =>
      have ⟨P₁, S₁, hP₁, hU₁⟩ := hd₁
      have ⟨P₂, S₂, hP₂, hU₂⟩ := hd₂
      have hU : P₁ ++ (u₁ ++ S₁) = P₂ ++ (u₂ ++ S₂) := by
        simpa [List.append_assoc] using hU₁.symm.trans hU₂
      obtain ⟨hPeq, htail⟩ := List.append_inj hU (hP₁.trans hP₂.symm)
      have hget₁ : (partialSubst u₁ v₁ p U).get hd₁ = P₁ ++ v₁ ++ S₁ :=
        part_get_of_eq hd₁ (partialSubst_of_decomp hP₁ hU₁)
      have hget₂ : (partialSubst u₂ v₂ p U).get hd₂ = P₁ ++ v₂ ++ S₂ := by
        rw [hPeq]
        exact part_get_of_eq hd₂ (partialSubst_of_decomp hP₂ hU₂)
      change (partialSubst u₁ v₁ p U).get hd₁ = (partialSubst u₂ v₂ p U).get hd₂ ↔
        partialTermNFEqConst (.subst u₁ v₁) (.subst u₂ v₂) = true
      rw [hget₁, hget₂]
      unfold partialTermNFEqConst
      by_cases h₁ : ∃ r : List Γ, u₁ = u₂ ++ r
      · simp only [h₁, ↓reduceDIte, decide_eq_true_eq]
        set r := h₁.choose
        have hr : u₁ = u₂ ++ r := h₁.choose_spec
        rw [hr, List.append_assoc] at htail
        have hS₂ : r ++ S₁ = S₂ := List.append_cancel_left htail
        rw [← hS₂]
        constructor
        · intro h
          have h' : P₁ ++ v₁ ++ S₁ = P₁ ++ (v₂ ++ r) ++ S₁ := by
            simpa [List.append_assoc] using h
          exact List.append_cancel_left (List.append_cancel_right h')
        · intro h; rw [h]; simp [List.append_assoc]
      · by_cases h₂ : ∃ r : List Γ, u₂ = u₁ ++ r
        · simp only [h₁, h₂, ↓reduceDIte, decide_eq_true_eq]
          set r := h₂.choose
          have hr : u₂ = u₁ ++ r := h₂.choose_spec
          rw [hr, List.append_assoc] at htail
          have hS₁ : S₁ = r ++ S₂ := List.append_cancel_left htail
          rw [hS₁]
          constructor
          · intro h
            have h' : P₁ ++ (v₁ ++ r) ++ S₂ = P₁ ++ v₂ ++ S₂ := by
              simpa [List.append_assoc] using h
            exact List.append_cancel_left (List.append_cancel_right h')
          · intro h; rw [← h]; simp [List.append_assoc]
        · exfalso
          rcases List.append_eq_append_iff.mp htail with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
          · exact h₂ ⟨r, hr⟩
          · exact h₁ ⟨r, hr⟩

/-- Common domain of a finite list of required prefixes at position `p`: either empty (if two
prefixes are incomparable) or `MatchesAt u_max p U` for a single longest prefix `u_max`. -/
theorem common_matchesAt_dichotomy {Γ : Type u} :
    ∀ us : List (List Γ),
      (us = []) ∨
      (∀ p U, ¬ ∀ u ∈ us, MatchesAt u p U) ∨
      (∃ umax : List Γ, ∀ p U, (∀ u ∈ us, MatchesAt u p U) ↔ MatchesAt umax p U)
  | [] => Or.inl rfl
  | u :: rest => by
      rcases common_matchesAt_dichotomy rest with rfl | hnone | ⟨umax, hmax⟩
      · exact Or.inr (Or.inr ⟨u, fun p U ↦ by simp⟩)
      · refine Or.inr (Or.inl fun p U hall ↦
          hnone p U (fun w hw ↦ hall w (List.mem_cons_of_mem u hw)))
      · classical
        by_cases h₁ : u <+: umax
        · refine Or.inr (Or.inr ⟨umax, fun p U ↦ ?_⟩)
          constructor
          · intro hall; exact (hmax p U).mp (fun w hw ↦ hall w (List.mem_cons_of_mem u hw))
          · intro hm w hw
            rcases List.mem_cons.mp hw with rfl | hwr
            · exact matchesAt_of_prefix h₁ hm
            · exact (hmax p U).mpr hm w hwr
        · by_cases h₂ : umax <+: u
          · refine Or.inr (Or.inr ⟨u, fun p U ↦ ?_⟩)
            constructor
            · intro hall; exact hall u List.mem_cons_self
            · intro hm w hw
              rcases List.mem_cons.mp hw with rfl | hwr
              · exact hm
              · exact (hmax p U).mpr (matchesAt_of_prefix h₂ hm) w hwr
          · refine Or.inr (Or.inl fun p U hall ↦ ?_)
            have hm₁ : MatchesAt u p U := hall u List.mem_cons_self
            have hm₂ : MatchesAt umax p U :=
              (hmax p U).mp (fun w hw ↦ hall w (List.mem_cons_of_mem u hw))
            rcases matchesAt_prefix_comparable hm₁ hm₂ with hc | hc
            · exact h₁ hc
            · exact h₂ hc

/-! ### The EMA signature and multidomain of `𝒞_gra` (Section 7) -/

/-- Sort index `0`: `ℕ` (substitution positions). -/
abbrev gramNatSort : Fin 3 := 0

/-- Sort index `1`: `Σ*` (`List Γ`, words). -/
abbrev gramWordSort : Fin 3 := 1

/-- Sort index `2`: `𝔖` (status). -/
abbrev gramStatusSort : Fin 3 := Fin.last 2

/-- Data multidomain `(ℕ, List Γ)` of `𝒞_gra` (`main.tex:1270-1274`). -/
@[expose] def gramDataDom (Γ : Type u) (i : Fin 2) : Type u :=
  match i with
  | ⟨0, _⟩ => ULift.{u} ℕ
  | ⟨1, _⟩ => List Γ

/-- Full 3-sort multidomain `(ℕ, List Γ, 𝔖)` of `𝒞_gra`. -/
abbrev gramDom (Γ : Type u) : Fin 3 → Type u :=
  Fin.snoc (α := fun _ ↦ Type u) (gramDataDom Γ) (ULift.{u} Status)

theorem gramDom_nat (Γ : Type u) : gramDom Γ gramNatSort = ULift.{u} ℕ := by
  change Fin.snoc (α := fun _ ↦ Type u) (gramDataDom Γ) (ULift.{u} Status) (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc]; rfl

theorem gramDom_word (Γ : Type u) : gramDom Γ gramWordSort = List Γ := by
  change Fin.snoc (α := fun _ ↦ Type u) (gramDataDom Γ) (ULift.{u} Status) (Fin.castSucc 1) = _
  rw [Fin.snoc_castSucc]; rfl

theorem gramDom_status (Γ : Type u) : gramDom Γ gramStatusSort = ULift.{u} Status := by
  rw [gramDom, gramStatusSort, Fin.snoc_last]

/-- Equivalence identifying sort `ℕ` of `gramDom` with `ℕ`. -/
@[expose] def gramNatEquiv (Γ : Type u) : gramDom Γ gramNatSort ≃ ℕ :=
  (Equiv.cast (gramDom_nat Γ)).trans Equiv.ulift

/-- Equivalence identifying sort `Σ*` of `gramDom` with `List Γ`. -/
@[expose] def gramWordEquiv (Γ : Type u) : gramDom Γ gramWordSort ≃ List Γ :=
  Equiv.cast (gramDom_word Γ)

/-- Static framework symbols `S_sta`: `subst_i : ℕ × Σ* → Σ*` (`i : Fin n`). -/
inductive GramStaSym (n : ℕ) : Type u
  | subst (i : Fin n)
  deriving DecidableEq

/-- `Fintype` instance for `GramStaSym`. -/
instance instFintypeGramStaSym {n : ℕ} : Fintype (GramStaSym.{u} n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := GramStaSym.subst
      invFun := fun | .subst i => i
      left_inv := fun _ ↦ rfl
      right_inv := fun | .subst _ => rfl }

/-- Static signature `S_sta` of `𝒞_gra` (`main.tex:1278-1280`). -/
abbrev gramSsta (n : ℕ) : TypedSignature.{u} 3 where
  Sym := GramStaSym.{u} n
  typeOf
    | .subst _ => SortType.binary gramNatSort gramWordSort gramWordSort

/-- Empty `S_sta^input` and `S_dyn` signatures of `𝒞_gra` (`main.tex:1291`). -/
abbrev gramEmptySig : TypedSignature.{u} 3 where
  Sym := PEmpty
  typeOf := PEmpty.elim

/-- Dynamic input symbol `S_dyn^input`: single constant `w : Σ*` (`main.tex:1295-1296`). -/
inductive GramDynInSym : Type u
  | word
  deriving DecidableEq

/-- `Fintype` instance for `GramDynInSym`. -/
instance instFintypeGramDynInSym : Fintype GramDynInSym.{u} :=
  Fintype.ofEquiv Unit
    { toFun := fun () ↦ .word
      invFun := fun .word ↦ ()
      left_inv := fun () ↦ rfl
      right_inv := fun .word ↦ rfl }

/-- Dynamic input signature `S_dyn^input` of `𝒞_gra`. -/
abbrev gramSdynIn : TypedSignature.{u} 3 where
  Sym := GramDynInSym.{u}
  typeOf
    | .word => SortType.const gramWordSort

/-- External symbol `S_ext`: single constant `Choose : ℕ` (`main.tex:1300-1301`). -/
inductive GramExtSym : Type u
  | choose
  deriving DecidableEq

/-- `Fintype` instance for `GramExtSym`. -/
instance instFintypeGramExtSym : Fintype GramExtSym.{u} :=
  Fintype.ofEquiv Unit
    { toFun := fun () ↦ .choose
      invFun := fun .choose ↦ ()
      left_inv := fun () ↦ rfl
      right_inv := fun .choose ↦ rfl }

/-- External signature `S_ext` of `𝒞_gra`. -/
abbrev gramSext : TypedSignature.{u} 3 where
  Sym := GramExtSym.{u}
  typeOf
    | .choose => SortType.const gramNatSort

/-- Combined dynamic signature `S_dyn^input ∪ S_dyn` of `𝒞_gra`. -/
abbrev gramSdynAll : TypedSignature.{u} 3 :=
  gramSdynIn.{u}.disjUnion gramEmptySig.{u}

/-- Combined variable signature `S_sta^input ∪ ((S_dyn^input ∪ S_dyn) ∪ S_ext)`. -/
abbrev gramSvar : TypedSignature.{u} 3 :=
  gramEmptySig.{u}.disjUnion (gramSdynAll.{u}.disjUnion gramSext.{u})

/-- Full signature `S` of `𝒞_gra`. -/
abbrev gramFullSig (n : ℕ) : TypedSignature.{u} 3 :=
  (gramSsta.{u} n).disjUnion gramSvar.{u}

/-- Static multialgebra `M_sta` under literal **total** `subst_i` (`main.tex:1281-1287`). -/
@[expose] noncomputable def gramMstaTotal {Γ : Type u} {n : ℕ}
    (rules : Fin n → GrammarRule Γ) : MultiAlgebra (gramDom Γ) (gramSsta.{u} n) where
  interp
    | .subst i => fun x ↦
        Part.some ((gramWordEquiv Γ).symm
          (totalSubst (rules i).lhs (rules i).rhs (gramNatEquiv Γ (x 0)) (gramWordEquiv Γ (x 1))))

/-- Static multialgebra `M_sta` under repaired **partial** `subst_i`. -/
@[expose] def gramMstaPartial {Γ : Type u} {n : ℕ}
    (rules : Fin n → GrammarRule Γ) : MultiAlgebra (gramDom Γ) (gramSsta.{u} n) where
  interp
    | .subst i => fun x ↦
        (partialSubst (rules i).lhs (rules i).rhs (gramNatEquiv Γ (x 0))
          (gramWordEquiv Γ (x 1))).map (gramWordEquiv Γ).symm

/-- Encode a word `U : List Γ` as an internal state (`S_sta^input ∪ S_dynAll`) of `𝒞_gra`. -/
@[expose] def wordToIntState {Γ : Type u} (U : List Γ) :
    Assignment (gramDom Γ) (gramEmptySig.{u}.disjUnion gramSdynAll.{u})
  | .inl e => PEmpty.elim e
  | .inr (.inl .word) => constDType ((gramWordEquiv Γ).symm U)
  | .inr (.inr e) => PEmpty.elim e

/-- Encode a word `U : List Γ` as a dynamic assignment (`S_dynAll`) of `𝒞_gra`. -/
@[expose] def wordToDyn {Γ : Type u} (U : List Γ) : Assignment (gramDom Γ) gramSdynAll.{u} :=
  fun φ ↦ wordToIntState U (Sum.inr φ)

/-- Encode an external choice `p : ℕ` as an assignment on `S_ext`. -/
@[expose] def extChoose {Γ : Type u} (p : ℕ) : Assignment (gramDom Γ) gramSext.{u}
  | .choose => constDType ((gramNatEquiv Γ).symm p)

/-- Combine word `U : List Γ` and an arbitrary external assignment `E` into `gramSvar`. -/
@[expose] def combineWordExt {Γ : Type u} (U : List Γ) (E : Assignment (gramDom Γ) gramSext.{u}) :
    Assignment (gramDom Γ) gramSvar.{u}
  | .inl e => PEmpty.elim e
  | .inr (.inl φ) => wordToDyn U φ
  | .inr (.inr φ) => E φ

/-- Combine word `U : List Γ` and external choice `p : ℕ` into an assignment on `gramSvar`. -/
@[expose] def wordChooseState {Γ : Type u} (U : List Γ) (p : ℕ) :
    Assignment (gramDom Γ) gramSvar.{u} :=
  combineWordExt U (extChoose p)

/-- An EMA in the literal class `𝒞_gra` with **total** `subst_i` (`main.tex:1258-1312`). -/
structure TotalGrammarEMA (Γ : Type u) [Fintype Γ] : Type (u + 1) where
  /-- Number `n` of static substitution symbols `subst_1, ..., subst_n`. -/
  numRules : ℕ
  /-- Underlying rule pairs `(u_i, v_i)` defining the static interpretations `subst_i`. -/
  rules : Fin numRules → GrammarRule Γ
  /-- Finite family of semialgebraic transition functionals. -/
  stepFuns : List (Assignment (gramDom Γ) gramSvar.{u} →. Assignment (gramDom Γ) gramSdynAll.{u})
  /-- Every functional is `(S, M_sta)`-semialgebraic. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn (gramMstaTotal rules) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (fun _ ↦ True) Φ

/-- Realize a `TotalGrammarEMA` as an `ExtNondetEMA`. -/
@[expose] noncomputable def TotalGrammarEMA.toEMA {Γ : Type u} [Fintype Γ]
    (A : TotalGrammarEMA Γ) : ExtNondetEMA.{u, u} where
  numDataSorts := 2
  dataDom := gramDataDom Γ
  dataNonempty := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨ULift.up 0⟩
    | ⟨1, _⟩ => ⟨[]⟩
  Ssta := gramSsta A.numRules
  SstaIn := gramEmptySig
  SdynIn := gramSdynIn
  Sdyn := gramEmptySig
  Sext := gramSext
  finSsta := inferInstance
  finSstaIn := inferInstanceAs (Fintype PEmpty)
  finSdynIn := inferInstance
  finSdyn := inferInstanceAs (Fintype PEmpty)
  finSext := inferInstance
  Msta := gramMstaTotal A.rules
  Mini := fun e ↦ PEmpty.elim e
  stepFuns := A.stepFuns
  stepFuns_semialgebraic := A.stepFuns_semialgebraic

/-- One-step word transition relation induced by a `TotalGrammarEMA`. -/
@[expose] def TotalGrammarEMA.WordStep {Γ : Type u} [Fintype Γ]
    (A : TotalGrammarEMA Γ) (U V : List Γ) : Prop :=
  A.toEMA.Step (wordToIntState U) (wordToIntState V)

/-- Word reachability relation induced by a `TotalGrammarEMA`. -/
@[expose] def TotalGrammarEMA.WordReaches {Γ : Type u} [Fintype Γ]
    (A : TotalGrammarEMA Γ) : List Γ → List Γ → Prop :=
  Relation.ReflTransGen A.WordStep

/-- An EMA in the repaired class `𝒞_gra^part` with **partial** `subst_i`. -/
structure PartialGrammarEMA (Γ : Type u) [Fintype Γ] : Type (u + 1) where
  /-- Number `n` of static substitution symbols `subst_1, ..., subst_n`. -/
  numRules : ℕ
  /-- Underlying rule pairs `(u_i, v_i)` defining the partial static interpretations `subst_i`. -/
  rules : Fin numRules → GrammarRule Γ
  /-- Finite family of semialgebraic transition functionals. -/
  stepFuns : List (Assignment (gramDom Γ) gramSvar.{u} →. Assignment (gramDom Γ) gramSdynAll.{u})
  /-- Every functional is `(S, M_sta)`-semialgebraic. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn (gramMstaPartial rules) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (fun _ ↦ True) Φ

/-- Realize a `PartialGrammarEMA` as an `ExtNondetEMA`. -/
@[expose] def PartialGrammarEMA.toEMA {Γ : Type u} [Fintype Γ]
    (A : PartialGrammarEMA Γ) : ExtNondetEMA.{u, u} where
  numDataSorts := 2
  dataDom := gramDataDom Γ
  dataNonempty := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨ULift.up 0⟩
    | ⟨1, _⟩ => ⟨[]⟩
  Ssta := gramSsta A.numRules
  SstaIn := gramEmptySig
  SdynIn := gramSdynIn
  Sdyn := gramEmptySig
  Sext := gramSext
  finSsta := inferInstance
  finSstaIn := inferInstanceAs (Fintype PEmpty)
  finSdynIn := inferInstance
  finSdyn := inferInstanceAs (Fintype PEmpty)
  finSext := inferInstance
  Msta := gramMstaPartial A.rules
  Mini := fun e ↦ PEmpty.elim e
  stepFuns := A.stepFuns
  stepFuns_semialgebraic := A.stepFuns_semialgebraic

/-- One-step word transition relation induced by a `PartialGrammarEMA`. -/
@[expose] def PartialGrammarEMA.WordStep {Γ : Type u} [Fintype Γ]
    (A : PartialGrammarEMA Γ) (U V : List Γ) : Prop :=
  A.toEMA.Step (wordToIntState U) (wordToIntState V)

theorem PartialGrammarEMA.wordStep_iff {Γ : Type u} [Fintype Γ]
    (A : PartialGrammarEMA Γ) (U V : List Γ) :
    A.WordStep U V ↔ ∃ E, ∃ Φ ∈ A.stepFuns, wordToDyn V ∈ Φ (combineWordExt U E) := by
  change ((∀ e : PEmpty, wordToIntState V (.inl e) = wordToIntState U (.inl e)) ∧
    ∃ E, ∃ Φ ∈ A.stepFuns, wordToDyn V ∈ Φ (A.toEMA.withExt (wordToIntState U) E)) ↔ _
  constructor
  · rintro ⟨_, E, Φ, hΦ, hmem⟩
    have hwith : A.toEMA.withExt (wordToIntState U) E = combineWordExt U E := by
      funext φ; cases φ with | inl e => exact PEmpty.elim e | inr d => cases d <;> rfl
    exact ⟨E, Φ, hΦ, hwith ▸ hmem⟩
  · rintro ⟨E, Φ, hΦ, hmem⟩
    have hwith : A.toEMA.withExt (wordToIntState U) E = combineWordExt U E := by
      funext φ; cases φ with | inl e => exact PEmpty.elim e | inr d => cases d <;> rfl
    exact ⟨fun e ↦ PEmpty.elim e, E, Φ, hΦ, hwith.symm ▸ hmem⟩

/-- Word reachability relation induced by a `PartialGrammarEMA`. -/
@[expose] def PartialGrammarEMA.WordReaches {Γ : Type u} [Fintype Γ]
    (A : PartialGrammarEMA Γ) : List Γ → List Γ → Prop :=
  Relation.ReflTransGen A.WordStep

theorem PartialGrammarEMA.wordReaches_eq {Γ : Type u} [Fintype Γ] (A : PartialGrammarEMA Γ) :
    A.WordReaches = Relation.ReflTransGen A.WordStep := rfl

/-! ### Ground-term syntax and evaluation in `𝒞_gra` -/

/-- Ground term `w : Σ*`. -/
@[expose] def gramWordTerm {n : ℕ} : GroundTerm (gramFullSig.{u} n) gramWordSort :=
  GroundTerm.app (S := gramFullSig.{u} n)
    (Sum.inr (Sum.inr (Sum.inl (Sum.inl GramDynInSym.word)))) (fun j ↦ Fin.elim0 j)

/-- Ground term `Choose : ℕ`. -/
@[expose] def gramChooseTerm {n : ℕ} : GroundTerm (gramFullSig.{u} n) gramNatSort :=
  GroundTerm.app (S := gramFullSig.{u} n)
    (Sum.inr (Sum.inr (Sum.inr GramExtSym.choose))) (fun j ↦ Fin.elim0 j)

/-- Ground term `subst_i(p, w)`. -/
@[expose] def gramSubstTerm {n : ℕ} (i : Fin n)
    (pTerm : GroundTerm (gramFullSig.{u} n) gramNatSort)
    (wTerm : GroundTerm (gramFullSig.{u} n) gramWordSort) :
    GroundTerm (gramFullSig.{u} n) gramWordSort :=
  GroundTerm.app (S := gramFullSig.{u} n) (Sum.inl (GramStaSym.subst i))
    (fun j ↦ match j with | ⟨0, _⟩ => pTerm | ⟨1, _⟩ => wTerm)

/-- Sort-indexed normal form of any ground term in `gramFullSig n`:
* sort `ℕ`: `PUnit` (unique term `Choose`),
* sort `Σ*`: `PartialTermNF Γ`,
* sort `𝔖`: `PEmpty` (no ground terms exist). -/
@[expose] def GramTermNF (Γ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => PartialTermNF Γ
  | ⟨2, _⟩ => PEmpty

/-- Compute the exact `GramTermNF` of any ground term in `gramFullSig n` for `rules`. -/
@[expose] noncomputable def gramTermNF {Γ : Type u} {n : ℕ} (rules : Fin n → GrammarRule Γ) :
    ∀ {ℓ : Fin 3}, GroundTerm (gramFullSig.{u} n) ℓ → GramTermNF Γ ℓ
  | _, .app φ args =>
    match φ with
    | Sum.inl (GramStaSym.subst i) =>
        composePartialNF (rules i).lhs (rules i).rhs (gramTermNF rules (args ⟨1, Nat.one_lt_two⟩))
    | Sum.inr (Sum.inl e) => PEmpty.elim e
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl GramDynInSym.word))) => .idWord
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr e))) => PEmpty.elim e
    | Sum.inr (Sum.inr (Sum.inr GramExtSym.choose)) => PUnit.unit

/-- Evaluate a `GramTermNF` at `(p, U)` in `gramDom Γ`. -/
@[expose] def evalGramTermNF {Γ : Type u} (p : ℕ) (U : List Γ) :
    ∀ {ℓ : Fin 3}, GramTermNF Γ ℓ → Part (gramDom Γ ℓ)
  | ⟨0, _⟩, _ => Part.some ((gramNatEquiv Γ).symm p)
  | ⟨1, _⟩, nf => (nf.eval p U).map (gramWordEquiv Γ).symm
  | ⟨2, _⟩, e => PEmpty.elim e

@[simp] theorem evalGramTermNF_nat {Γ : Type u} (p : ℕ) (U : List Γ) (u : PUnit) :
    evalGramTermNF p U (ℓ := ⟨0, by decide⟩) u = Part.some ((gramNatEquiv Γ).symm p) := rfl

@[simp] theorem evalGramTermNF_word {Γ : Type u} (p : ℕ) (U : List Γ) (nf : PartialTermNF Γ) :
    evalGramTermNF p U (ℓ := ⟨1, by decide⟩) nf = (nf.eval p U).map (gramWordEquiv Γ).symm := rfl

theorem eval_gramTermNF_partial {Γ : Type u} {n : ℕ} (rules : Fin n → GrammarRule Γ)
    (U : List Γ) (p : ℕ) {ℓ : Fin 3} (t : GroundTerm (gramFullSig.{u} n) ℓ) :
    GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p)) t =
      evalGramTermNF p U (gramTermNF rules t) := by
  induction t with
  | app φ args ih =>
    cases φ with
    | inl s =>
      cases s with
      | subst i =>
        let nf1 : PartialTermNF Γ := gramTermNF rules (args ⟨1, Nat.one_lt_two⟩)
        have ih0 : GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p))
            (args ⟨0, Nat.zero_lt_two⟩) = Part.some ((gramNatEquiv Γ).symm p) :=
          ih ⟨0, Nat.zero_lt_two⟩
        have ih1 : GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p))
            (args ⟨1, Nat.one_lt_two⟩) = (nf1.eval p U).map (gramWordEquiv Γ).symm :=
          ih ⟨1, Nat.one_lt_two⟩
        change GroundTerm.eval _ _ =
          Part.map (gramWordEquiv Γ).symm
            (PartialTermNF.eval p U (composePartialNF (rules i).lhs (rules i).rhs nf1))
        rw [← eval_composePartialNF]
        ext y
        rw [GroundTerm.mem_eval_app, Part.mem_map_iff (gramWordEquiv Γ).symm]
        constructor
        · rintro ⟨x, hx, hy⟩
          have hx0 : x ⟨0, Nat.zero_lt_two⟩ = (gramNatEquiv Γ).symm p := by
            have h0 : x ⟨0, Nat.zero_lt_two⟩ ∈ Part.some ((gramNatEquiv Γ).symm p) := by
              rw [← ih0]; exact hx ⟨0, Nat.zero_lt_two⟩
            exact Part.mem_some_iff.mp h0
          have hx1 : x ⟨1, Nat.one_lt_two⟩ ∈ (nf1.eval p U).map (gramWordEquiv Γ).symm := by
            rw [← ih1]; exact hx ⟨1, Nat.one_lt_two⟩
          obtain ⟨W, hW, hWx⟩ := (Part.mem_map_iff (gramWordEquiv Γ).symm).mp hx1
          change y ∈ (gramMstaPartial rules).interp (.subst i) x at hy
          simp only [gramMstaPartial, Part.mem_map_iff (gramWordEquiv Γ).symm] at hy
          obtain ⟨V, hV, hVy⟩ := hy
          have hV' : V ∈ partialSubst (rules i).lhs (rules i).rhs p W := by
            have hx0' : gramNatEquiv Γ (x 0) = p := by
              change gramNatEquiv Γ (x ⟨0, Nat.zero_lt_two⟩) = p
              rw [hx0, Equiv.apply_symm_apply]
            have hx1' : gramWordEquiv Γ (x 1) = W := by
              change gramWordEquiv Γ (x ⟨1, Nat.one_lt_two⟩) = W
              rw [← hWx, Equiv.apply_symm_apply]
            rwa [hx0', hx1'] at hV
          exact ⟨V, Part.mem_bind_iff.mpr ⟨W, hW, hV'⟩, hVy⟩
        · rintro ⟨V, hV, rfl⟩
          obtain ⟨W, hW, hVW⟩ := Part.mem_bind_iff.mp hV
          let x : ArgTuple (gramDom Γ) ((gramFullSig.{u} n).typeOf
              (Sum.inl (GramStaSym.subst i))) :=
            fun j ↦ match j with
              | ⟨0, _⟩ => (gramNatEquiv Γ).symm p
              | ⟨1, _⟩ => (gramWordEquiv Γ).symm W
          refine ⟨x, ?_, ?_⟩
          · intro j
            match j with
            | ⟨0, _⟩ => rw [ih0]; exact Part.mem_some _
            | ⟨1, _⟩ => rw [ih1]; exact Part.mem_map (gramWordEquiv Γ).symm hW
          · change (gramWordEquiv Γ).symm V ∈ (gramMstaPartial rules).interp (.subst i) x
            simp only [gramMstaPartial, x]
            exact Part.mem_map (gramWordEquiv Γ).symm hVW
    | inr v =>
      cases v with
      | inl e => exact PEmpty.elim e
      | inr d =>
        cases d with
        | inl d' =>
          cases d' with
          | inl wi =>
            cases wi with
            | word =>
              rw [GroundTerm.eval_const _ _ _ rfl]
              change Part.some ((gramWordEquiv Γ).symm U) =
                (Part.some U).map (gramWordEquiv Γ).symm
              rw [Part.map_some]
          | inr e => exact PEmpty.elim e
        | inr ext =>
          cases ext with
          | choose =>
            rw [GroundTerm.eval_const _ _ _ rfl]
            rfl

theorem eval_gramSubstTerm_word {Γ : Type u} {n : ℕ} (rules : Fin n → GrammarRule Γ)
    (i : Fin n) (U : List Γ) (p : ℕ) :
    GroundTerm.eval ((gramMstaPartial rules).expand (wordChooseState U p))
        (gramSubstTerm i gramChooseTerm gramWordTerm) =
      (partialSubst (rules i).lhs (rules i).rhs p U).map (gramWordEquiv Γ).symm := by
  simpa [gramSubstTerm, gramWordTerm, gramTermNF, composePartialNF] using
    eval_gramTermNF_partial rules U p (gramSubstTerm i gramChooseTerm gramWordTerm)

/-- Helper: when the external assignment `E` leaves `Choose` undefined (`Part.none`), the only
defined ground term in `gramFullSig n` is `gramWordTerm`. -/
private theorem eval_gramTerm_of_choose_none {Γ : Type u} {n : ℕ}
    (Msta : MultiAlgebra (gramDom Γ) (gramSsta.{u} n))
    (U : List Γ) (E : Assignment (gramDom Γ) gramSext.{u})
    (hnone : E GramExtSym.choose nilArg = Part.none) {ℓ : Fin 3}
    (t : GroundTerm (gramFullSig.{u} n) ℓ) :
    (GroundTerm.eval (Msta.expand (combineWordExt U E)) t).Dom →
      ℓ = gramWordSort ∧
      GroundTerm.eval (Msta.expand (combineWordExt U E)) t =
      GroundTerm.eval (Msta.expand (wordChooseState U 0)) t := by
  induction t with
  | app φ args ih =>
    intro hdom
    cases φ with
    | inl s =>
      cases s with
      | subst i =>
        have h0dom : (GroundTerm.eval (Msta.expand (combineWordExt U E))
            (args ⟨0, Nat.zero_lt_two⟩)).Dom := hdom.1 ⟨0, Nat.zero_lt_two⟩
        have h0 := (ih ⟨0, Nat.zero_lt_two⟩ h0dom).1
        exact absurd h0 (by simp [gramNatSort, gramWordSort])
    | inr v =>
      cases v with
      | inl e => exact PEmpty.elim e
      | inr d =>
        cases d with
        | inl d' =>
          cases d' with
          | inl wi =>
            cases wi with
            | word =>
              refine ⟨rfl, ?_⟩
              rw [GroundTerm.eval_const _ _ _ rfl, GroundTerm.eval_const _ _ _ rfl]
              rfl
          | inr e => exact PEmpty.elim e
        | inr ext =>
          cases ext with
          | choose =>
            exfalso
            rw [GroundTerm.eval_const _ _ _ rfl] at hdom
            have hfalse : ∀ x : ArgTuple (gramDom Γ) (SortType.const gramNatSort),
                ¬ (E GramExtSym.choose x).Dom := by
              intro x
              have hx : x = nilArg := funext fun j ↦ Fin.elim0 j
              rw [hx, hnone]
              exact id
            exact hfalse _ hdom

/-- For any semialgebraic functional over `gramFullSig n`, a word step `U ↦ V` under an arbitrary
partial external assignment `E` already occurs under some total natural number choice `p : ℕ`. -/
theorem exists_nat_choice_of_ext_step {Γ : Type u} {n : ℕ}
    (Msta : MultiAlgebra (gramDom Γ) (gramSsta.{u} n))
    (Φ : Assignment (gramDom Γ) gramSvar.{u} →. Assignment (gramDom Γ) gramSdynAll.{u})
    (hsa : IsSemialgebraicOn Msta (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (fun _ ↦ True) Φ)
    (U V : List Γ) (E : Assignment (gramDom Γ) gramSext.{u})
    (hmem : wordToDyn V ∈ Φ (combineWordExt U E)) :
    ∃ p : ℕ, wordToDyn V ∈ Φ (wordChooseState U p) := by
  by_cases hdomE : (E GramExtSym.choose nilArg).Dom
  · let p : ℕ := gramNatEquiv Γ ((E GramExtSym.choose nilArg).get hdomE)
    refine ⟨p, ?_⟩
    have hFeq : combineWordExt U E = wordChooseState U p := by
      funext φ x
      cases φ with
      | inl e => exact PEmpty.elim e
      | inr d =>
        cases d with
        | inl d' =>
          cases d' with
          | inl wi => cases wi; rfl
          | inr e => exact PEmpty.elim e
        | inr ext =>
          cases ext with
          | choose =>
            have hx : x = nilArg := funext fun j ↦ Fin.elim0 j
            subst hx
            change E GramExtSym.choose nilArg = Part.some ((gramNatEquiv Γ).symm p)
            simp only [p, Equiv.symm_apply_apply]
            exact Part.eq_some_iff.mpr (Part.get_mem hdomE)
    rwa [← hFeq]
  · refine ⟨0, ?_⟩
    have hnone : E GramExtSym.choose nilArg = Part.none := Part.eq_none_iff'.mpr hdomE
    obtain ⟨pres, hpres⟩ := hsa
    have hF := hpres (combineWordExt U E) trivial
    have h0 := hpres (wordChooseState U 0) trivial
    rw [hF] at hmem
    rw [h0, mem_evalPresentationFamily_iff]
    have hmW := (mem_evalPresentationFamily_iff Msta (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) pres (combineWordExt U E) (wordToDyn V)).mp hmem (Sum.inl GramDynInSym.word)
    obtain ⟨hdW, hvalW⟩ := hmW
    intro m
    cases m with
    | inr e => exact PEmpty.elim e
    | inl wi =>
      cases wi with
      | word =>
        let P := pres (Sum.inl GramDynInSym.word)
        obtain ⟨haF, hbF, hcF⟩ := hdW
        have hteq : ∀ i : Fin P.numTests,
            GroundTerm.eval (Msta.expand (combineWordExt U E)) (P.tests i).lhs =
              GroundTerm.eval (Msta.expand (wordChooseState U 0)) (P.tests i).lhs ∧
            GroundTerm.eval (Msta.expand (combineWordExt U E)) (P.tests i).rhs =
              GroundTerm.eval (Msta.expand (wordChooseState U 0)) (P.tests i).rhs := fun i ↦
          ⟨(eval_gramTerm_of_choose_none Msta U E hnone _ (haF i).1).2,
           (eval_gramTerm_of_choose_none Msta U E hnone _ (haF i).2).2⟩
        have ha0 : P.TestsDefined Msta (wordChooseState U 0) := fun i ↦
          ⟨by rw [← (hteq i).1]; exact (haF i).1, by rw [← (hteq i).2]; exact (haF i).2⟩
        have htv : P.testVec Msta (wordChooseState U 0) ha0 =
            P.testVec Msta (combineWordExt U E) haF := by
          funext i
          classical
          rw [SemialgebraicPresentation.testVec_apply, SemialgebraicPresentation.testVec_apply]
          simp only [decide_eq_decide]
          have hge : ∀ {α : Type u} {a b : Part α} (ha : a.Dom) (hb : b.Dom),
              a = b → a.get ha = b.get hb := fun _ _ h ↦ by subst h; rfl
          rw [hge (ha0 i).1 (haF i).1 (hteq i).1.symm, hge (ha0 i).2 (haF i).2 (hteq i).2.symm]
        have hact : P.activeUpdates Msta (wordChooseState U 0) ha0 =
            P.activeUpdates Msta (combineWordExt U E) haF := by
          simp only [SemialgebraicPresentation.activeUpdates_eq_updates, htv]
        have hsub := (P.argsInjective_of_arity_zero rfl Msta (combineWordExt U E) haF hbF).mp hcF
        by_cases hemp : P.activeUpdates Msta (combineWordExt U E) haF = ∅
        · have heF := P.eval_eq_self_of_activeUpdates_empty Msta (combineWordExt U E) haF hemp
          have he0 := P.eval_eq_self_of_activeUpdates_empty Msta (wordChooseState U 0) ha0
            (by rw [hact, hemp])
          refine ⟨by rw [he0]; trivial, ?_⟩
          rw [part_get_of_eq _ he0]
          have hgF := part_get_of_eq (show (P.eval Msta (combineWordExt U E)).Dom
            from ⟨haF, hbF, hcF⟩) heF
          rw [hgF] at hvalW
          simpa [combineWordExt, wordChooseState, wordToDyn] using hvalW
        · obtain ⟨entry, hentry⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hsing : P.activeUpdates Msta (combineWordExt U E) haF = {entry} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx ↦ hsub x hx entry hentry, fun hx ↦ hx ▸ hentry⟩
          have heF := P.eval_eq_const_of_activeUpdates_singleton rfl Msta
            (combineWordExt U E) haF entry hsing
          have he0 := P.eval_eq_const_of_activeUpdates_singleton rfl Msta
            (wordChooseState U 0) ha0 entry (by rw [hact, hsing])
          have hgF := part_get_of_eq (show (P.eval Msta (combineWordExt U E)).Dom
            from ⟨haF, hbF, hcF⟩) heF
          rw [hgF] at hvalW
          dsimp only at hvalW
          have hvalV := congrFun hvalW nilArg
          have hvDom : (GroundTerm.eval (Msta.expand (combineWordExt U E)) entry.val).Dom := by
            rw [hvalV]; trivial
          have hvEq := (eval_gramTerm_of_choose_none Msta U E hnone entry.val hvDom).2
          refine ⟨by rw [he0]; trivial, ?_⟩
          rw [part_get_of_eq _ he0]
          dsimp only
          funext x
          rw [← hvEq]
          exact congrFun hvalW x

/-- Presentation family applying a single static rule `subst_i(Choose, w)` with zero tests. -/
@[expose] def singleRulePres {n : ℕ} (i : Fin n) :
    PresentationFamily (gramSsta.{u} n) gramSvar.{u} gramSdynAll.{u}
      (fun φ ↦ Sum.inr (Sum.inl φ)) (fun _ ↦ rfl)
  | .inl .word =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦
          {⟨fun j ↦ Fin.elim0 j, gramSubstTerm i gramChooseTerm gramWordTerm⟩} }
  | .inr e => PEmpty.elim e

/-! ### Forward representation theorem under literal total `subst_i` -/

/-- Forward representation theorem for literal total `subst_i` (`main.tex:1285-1287,1318-1319`):
every grammar `G` compiles to a `TotalGrammarEMA` whose reachability relation equals `G.Reaches`
(and when `G.rules ≠ []`, whose one-step transition relation is `Relation.ReflGen G.Step`). -/
theorem grammar_to_totalGrammarEMA {Γ : Type u} [Fintype Γ] (G : Grammar Γ) :
    ∃ A : TotalGrammarEMA Γ,
      (G.rules ≠ [] → ∀ U V : List Γ, A.WordStep U V ↔ Relation.ReflGen G.Step U V) ∧
      ∀ U V : List Γ, A.WordReaches U V ↔ G.Reaches U V := by
  let n := G.rules.length
  let rulesFn : Fin n → GrammarRule Γ := fun i ↦ G.rules[i.val]
  let ΦOf : Fin n → Assignment (gramDom Γ) gramSvar.{u} →.
      Assignment (gramDom Γ) gramSdynAll.{u} :=
    fun i ↦ evalPresentationFamily (gramMstaTotal rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) (singleRulePres i)
  let A : TotalGrammarEMA Γ :=
    { numRules := n
      rules := rulesFn
      stepFuns := (List.finRange n).map ΦOf
      stepFuns_semialgebraic := by
        intro Φ hΦ
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hΦ
        exact ⟨singleRulePres i, fun _ _ ↦ rfl⟩ }
  have hΦ_eval : ∀ (i : Fin n) (U V : List Γ) (p : ℕ),
      wordToDyn V ∈ ΦOf i (wordChooseState U p) ↔
        V = totalSubst (rulesFn i).lhs (rulesFn i).rhs p U := by
    intro i U V p
    rw [mem_evalPresentationFamily_iff]
    let P := singleRulePres.{u} i (Sum.inl GramDynInSym.word)
    have ha : P.TestsDefined (gramMstaTotal rulesFn) (wordChooseState U p) := fun j ↦ Fin.elim0 j
    let e0 : UpdateEntry (gramFullSig.{u} n)
        (gramSvar.{u}.typeOf (Sum.inr (Sum.inl (Sum.inl GramDynInSym.word)))) :=
      ⟨fun j ↦ Fin.elim0 j, gramSubstTerm i gramChooseTerm gramWordTerm⟩
    have heq := P.eval_eq_const_of_activeUpdates_singleton rfl (gramMstaTotal rulesFn)
      (wordChooseState U p) ha e0 rfl
    have hevalSubst : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
        (gramSubstTerm i gramChooseTerm gramWordTerm) =
        Part.some ((gramWordEquiv Γ).symm
          (totalSubst (rulesFn i).lhs (rulesFn i).rhs p U)) := by
      have h0 : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
          gramChooseTerm = Part.some ((gramNatEquiv Γ).symm p) := by
        rw [gramChooseTerm, GroundTerm.eval_const _ _ _ rfl]; rfl
      have h1 : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
          gramWordTerm = Part.some ((gramWordEquiv Γ).symm U) := by
        rw [gramWordTerm, GroundTerm.eval_const _ _ _ rfl]; rfl
      let x : ArgTuple (gramDom Γ) (SortType.binary gramNatSort gramWordSort gramWordSort) :=
        fun j ↦ match j with
          | ⟨0, _⟩ => (gramNatEquiv Γ).symm p
          | ⟨1, _⟩ => (gramWordEquiv Γ).symm U
      rw [gramSubstTerm, GroundTerm.eval_app_of_eq_some _ _ _ x
        (fun j ↦ match j with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)]
      change Part.some ((gramWordEquiv Γ).symm
        (totalSubst (rulesFn i).lhs (rulesFn i).rhs
          (gramNatEquiv Γ (x ⟨0, Nat.zero_lt_two⟩))
          (gramWordEquiv Γ (x ⟨1, Nat.one_lt_two⟩)))) = _
      simp only [x, Equiv.apply_symm_apply]
    constructor
    · intro h
      obtain ⟨hd, hval⟩ := h (Sum.inl GramDynInSym.word)
      rw [part_get_of_eq hd heq] at hval
      dsimp only at hval
      have hv := congrFun hval nilArg
      rw [hevalSubst] at hv
      change Part.some ((gramWordEquiv Γ).symm
        (totalSubst (rulesFn i).lhs (rulesFn i).rhs p U)) =
        Part.some ((gramWordEquiv Γ).symm V) at hv
      exact ((gramWordEquiv Γ).symm.injective (Part.some_injective hv)).symm
    · rintro rfl m
      cases m with
      | inr e => exact PEmpty.elim e
      | inl wi =>
        cases wi with
        | word =>
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq _ heq]
          dsimp only
          funext _
          exact hevalSubst
  have hStepChar : ∀ U V : List Γ,
      A.WordStep U V ↔
        ∃ (i : Fin n) (p : ℕ), V = totalSubst (rulesFn i).lhs (rulesFn i).rhs p U := by
    intro U V
    change ((∀ e : PEmpty, wordToIntState V (.inl e) = wordToIntState U (.inl e)) ∧
      ∃ E, ∃ Φ ∈ (List.finRange n).map ΦOf,
        wordToDyn V ∈ Φ (A.toEMA.withExt (wordToIntState U) E)) ↔ _
    constructor
    · rintro ⟨_, E, Φ, hΦ, hmem⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hΦ
      have hsa : IsSemialgebraicOn (gramMstaTotal rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
          (fun _ ↦ rfl) (fun _ ↦ True) (ΦOf i) := ⟨singleRulePres i, fun _ _ ↦ rfl⟩
      have hwith : A.toEMA.withExt (wordToIntState U) E = combineWordExt U E := by
        funext φ
        cases φ with
        | inl e => exact PEmpty.elim e
        | inr d => cases d <;> rfl
      have hmem' : wordToDyn V ∈ ΦOf i (combineWordExt U E) := by
        rw [← hwith]; exact hmem
      obtain ⟨p, hp⟩ :=
        exists_nat_choice_of_ext_step (gramMstaTotal rulesFn) (ΦOf i) hsa U V E hmem'
      exact ⟨i, p, (hΦ_eval i U V p).mp hp⟩
    · rintro ⟨i, p, hV⟩
      refine ⟨fun e ↦ PEmpty.elim e, extChoose p, ΦOf i,
        List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
      have hwith : A.toEMA.withExt (wordToIntState U) (extChoose p) = wordChooseState U p := by
        funext φ
        cases φ with
        | inl e => exact PEmpty.elim e
        | inr d => cases d <;> rfl
      change wordToDyn V ∈ ΦOf i (A.toEMA.withExt (wordToIntState U) (extChoose p))
      rw [hwith]
      exact (hΦ_eval i U V p).mpr hV
  have hStepImp : ∀ U V : List Γ, A.WordStep U V → Relation.ReflGen G.Step U V := by
    intro U V h
    obtain ⟨i, p, rfl⟩ := (hStepChar U V).mp h
    by_cases hm : MatchesAt (rulesFn i).lhs p U
    · obtain ⟨P, S, hP, hU⟩ := hm
      rw [totalSubst_of_decomp hP hU]
      exact Relation.ReflGen.single ⟨rulesFn i, List.getElem_mem i.isLt, P, S, hU, rfl⟩
    · rw [totalSubst_of_not_matchesAt hm]
  have hGStepImp : ∀ U V : List Γ, G.Step U V → A.WordStep U V := by
    rintro U V ⟨r, hr, P, S, hU, hV⟩
    obtain ⟨idx, hidx, hrEq⟩ := List.mem_iff_getElem.mp hr
    rw [hStepChar]
    refine ⟨⟨idx, hidx⟩, P.length, ?_⟩
    change V = totalSubst G.rules[idx].lhs G.rules[idx].rhs P.length U
    rw [hrEq, totalSubst_of_decomp rfl hU, hV]
  refine ⟨A, fun hne U V ↦ ?_, fun U V ↦ ?_⟩
  · constructor
    · exact hStepImp U V
    · intro h
      cases h with
      | refl =>
        have hpos : 0 < n := List.length_pos_iff.mpr hne
        rw [hStepChar]
        refine ⟨⟨0, hpos⟩, U.length + 1, ?_⟩
        symm
        apply totalSubst_of_not_matchesAt
        rintro ⟨P, S, hP, hU⟩
        have hlen := congrArg List.length hU
        simp only [List.length_append, hP] at hlen
        omega
      | single hs => exact hGStepImp U V hs
  · constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        cases hStepImp _ _ hstep with
        | refl => exact ih
        | single hs => exact Relation.ReflTransGen.tail ih hs
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hGStepImp _ _ hstep)

/-! ### Public counterexamples under literal total `subst_i` (`main.tex:1314,1317-1322`) -/

/-- **Counterexample to `main.tex:1314`** (*"iteration of substitutions is also a substitution"*):
Under literal total `subst_i`, iterating `totalSubst [true, false] [true] p` twice is not equal
to `totalSubst u' v' p` for any pair `(u', v')`. -/
theorem totalSubst_comp_not_single_subst :
    ¬ ∃ u' v' : List Bool, ∀ (p : ℕ) (U : List Bool),
      totalSubst [true, false] [true] p (totalSubst [true, false] [true] p U) =
        totalSubst u' v' p U := by
  rintro ⟨u', v', hEq⟩
  have h1 : totalSubst u' v' 0 [true, false] = [true] := by
    rw [← hEq 0 [true, false]]
    have ha : totalSubst [true, false] [true] 0 [true, false] = [true] :=
      totalSubst_of_decomp (P := []) (S := []) rfl rfl
    rw [ha]
    apply totalSubst_of_not_matchesAt
    rintro ⟨P, S, hP, hU⟩
    have := congrArg List.length hU
    simp [hP] at this
  have h2 : totalSubst u' v' 0 [true, false, false] = [true] := by
    rw [← hEq 0 [true, false, false]]
    have ha : totalSubst [true, false] [true] 0 [true, false, false] = [true, false] :=
      totalSubst_of_decomp (P := []) (S := [false]) rfl rfl
    rw [ha]
    exact totalSubst_of_decomp (P := []) (S := []) rfl rfl
  have hm : MatchesAt u' 0 [true, false] := by
    by_contra hno
    rw [totalSubst_of_not_matchesAt hno] at h1
    have := congrArg List.length h1
    simp at this
  obtain ⟨P, r, hP, hdecomp⟩ := hm
  have hPnil : P = [] := List.eq_nil_of_length_eq_zero hP
  subst hPnil
  simp only [List.nil_append] at hdecomp
  have h1' : totalSubst u' v' 0 [true, false] = v' ++ r := by
    simpa using totalSubst_of_decomp (u := u') (v := v') (P := []) (S := r) rfl
      (by simpa using hdecomp)
  have h2' : totalSubst u' v' 0 [true, false, false] = v' ++ r ++ [false] := by
    have hdec2 : ([true, false, false] : List Bool) = [] ++ u' ++ (r ++ [false]) := by
      have : ([true, false, false] : List Bool) = [true, false] ++ [false] := rfl
      rw [this, hdecomp, List.nil_append, List.append_assoc]
    simpa [List.append_assoc] using
      totalSubst_of_decomp (u := u') (v := v') (P := []) (S := r ++ [false]) rfl hdec2
  rw [h1'] at h1
  rw [h2', h1] at h2
  have := congrArg List.length h2
  simp at this

/-- Presentation family applying `subst_0(Choose, subst_0(Choose, w))` with zero tests. -/
private def doubleSubstPres :
    PresentationFamily (gramSsta.{0} 1) gramSvar.{0} gramSdynAll.{0}
      (fun φ ↦ Sum.inr (Sum.inl φ)) (fun _ ↦ rfl)
  | .inl .word =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦
          {⟨fun j ↦ Fin.elim0 j,
            gramSubstTerm 0 gramChooseTerm (gramSubstTerm 0 gramChooseTerm gramWordTerm)⟩} }
  | .inr e => PEmpty.elim e

/-- **Counterexample to the converse of Section 7 Theorem under literal total `subst_i`**:
There exists a `TotalGrammarEMA Bool` (with 1 static substitution rule `([true, false], [true])`,
1 deterministic functional, and 0 equality tests) whose reachability relation `WordReaches` does
not equal `G.Reaches` for ANY finite grammar `G : Grammar Bool`. -/
theorem grammar_converse_counterexample_total_subst :
    ∃ A : TotalGrammarEMA Bool,
      ∀ G : Grammar Bool, ¬ (∀ U V : List Bool, A.WordReaches U V ↔ G.Reaches U V) := by
  let rulesFn : Fin 1 → GrammarRule Bool := fun _ ↦ ⟨[true, false], [true]⟩
  let Φ : Assignment (gramDom Bool) gramSvar.{0} →. Assignment (gramDom Bool) gramSdynAll.{0} :=
    evalPresentationFamily (gramMstaTotal rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
      (fun _ ↦ rfl) doubleSubstPres
  let A : TotalGrammarEMA Bool :=
    { numRules := 1
      rules := rulesFn
      stepFuns := [Φ]
      stepFuns_semialgebraic := by
        intro Ψ hΨ
        simp only [List.mem_singleton] at hΨ
        subst hΨ
        exact ⟨doubleSubstPres, fun _ _ ↦ rfl⟩ }
  have hΦ_eval : ∀ (U V : List Bool) (p : ℕ),
      wordToDyn V ∈ Φ (wordChooseState U p) ↔
        V = totalSubst [true, false] [true] p (totalSubst [true, false] [true] p U) := by
    intro U V p
    rw [mem_evalPresentationFamily_iff]
    let P := doubleSubstPres (Sum.inl GramDynInSym.word)
    have ha : P.TestsDefined (gramMstaTotal rulesFn) (wordChooseState U p) := fun j ↦ Fin.elim0 j
    let e0 : UpdateEntry (gramFullSig.{0} 1)
        (gramSvar.{0}.typeOf (Sum.inr (Sum.inl (Sum.inl GramDynInSym.word)))) :=
      ⟨fun j ↦ Fin.elim0 j,
        gramSubstTerm 0 gramChooseTerm (gramSubstTerm 0 gramChooseTerm gramWordTerm)⟩
    have heq := P.eval_eq_const_of_activeUpdates_singleton rfl (gramMstaTotal rulesFn)
      (wordChooseState U p) ha e0 rfl
    have h0 : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
        gramChooseTerm = Part.some ((gramNatEquiv Bool).symm p) := by
      rw [gramChooseTerm, GroundTerm.eval_const _ _ _ rfl]; rfl
    have h1 : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
        gramWordTerm = Part.some ((gramWordEquiv Bool).symm U) := by
      rw [gramWordTerm, GroundTerm.eval_const _ _ _ rfl]; rfl
    have hinner : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
        (gramSubstTerm 0 gramChooseTerm gramWordTerm) =
        Part.some ((gramWordEquiv Bool).symm (totalSubst [true, false] [true] p U)) := by
      rw [gramSubstTerm, GroundTerm.eval_expand_inl_of_eq_some (gramMstaTotal rulesFn)
        (wordChooseState U p) (GramStaSym.subst 0) _
        (fun j ↦ match j with
          | ⟨0, _⟩ => (gramNatEquiv Bool).symm p
          | ⟨1, _⟩ => (gramWordEquiv Bool).symm U)
        (fun j ↦ match j with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)]
      dsimp only [gramMstaTotal, rulesFn]
      simp only [Equiv.apply_symm_apply]
    have houter : GroundTerm.eval ((gramMstaTotal rulesFn).expand (wordChooseState U p))
        (gramSubstTerm 0 gramChooseTerm (gramSubstTerm 0 gramChooseTerm gramWordTerm)) =
        Part.some ((gramWordEquiv Bool).symm
          (totalSubst [true, false] [true] p (totalSubst [true, false] [true] p U))) := by
      rw [gramSubstTerm, GroundTerm.eval_expand_inl_of_eq_some (gramMstaTotal rulesFn)
        (wordChooseState U p) (GramStaSym.subst 0) _
        (fun j ↦ match j with
          | ⟨0, _⟩ => (gramNatEquiv Bool).symm p
          | ⟨1, _⟩ => (gramWordEquiv Bool).symm (totalSubst [true, false] [true] p U))
        (fun j ↦ match j with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => hinner)]
      dsimp only [gramMstaTotal, rulesFn]
      simp only [Equiv.apply_symm_apply]
    constructor
    · intro h
      obtain ⟨hd, hval⟩ := h (Sum.inl GramDynInSym.word)
      rw [part_get_of_eq hd heq] at hval
      dsimp only at hval
      have hv := congrFun hval nilArg
      rw [houter] at hv
      change Part.some ((gramWordEquiv Bool).symm
        (totalSubst [true, false] [true] p (totalSubst [true, false] [true] p U))) =
        Part.some ((gramWordEquiv Bool).symm V) at hv
      exact ((gramWordEquiv Bool).symm.injective (Part.some_injective hv)).symm
    · rintro rfl m
      cases m with
      | inr e => exact PEmpty.elim e
      | inl wi =>
        cases wi with
        | word =>
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq _ heq]
          dsimp only
          funext _
          exact houter
  have hStep : ∀ U V : List Bool,
      A.WordStep U V ↔
        ∃ p : ℕ, V = totalSubst [true, false] [true] p (totalSubst [true, false] [true] p U) := by
    intro U V
    change ((∀ e : PEmpty, wordToIntState V (.inl e) = wordToIntState U (.inl e)) ∧
      ∃ E, ∃ Ψ ∈ [Φ], wordToDyn V ∈ Ψ (A.toEMA.withExt (wordToIntState U) E)) ↔ _
    constructor
    · rintro ⟨_, E, Ψ, hΨ, hmem⟩
      obtain rfl : Ψ = Φ := List.mem_singleton.mp hΨ
      have hsa : IsSemialgebraicOn (gramMstaTotal rulesFn) (fun φ ↦ Sum.inr (Sum.inl φ))
          (fun _ ↦ rfl) (fun _ ↦ True) Φ := ⟨doubleSubstPres, fun _ _ ↦ rfl⟩
      have hwith : A.toEMA.withExt (wordToIntState U) E = combineWordExt U E := by
        funext φ
        cases φ with
        | inl e => exact PEmpty.elim e
        | inr d => cases d <;> rfl
      have hmem' : wordToDyn V ∈ Φ (combineWordExt U E) := by rw [← hwith]; exact hmem
      obtain ⟨p, hp⟩ := exists_nat_choice_of_ext_step (gramMstaTotal rulesFn) Φ hsa U V E hmem'
      exact ⟨p, (hΦ_eval U V p).mp hp⟩
    · rintro ⟨p, hV⟩
      refine ⟨fun e ↦ PEmpty.elim e, extChoose p, Φ, List.mem_singleton.mpr rfl, ?_⟩
      have hwith : A.toEMA.withExt (wordToIntState U) (extChoose p) = wordChooseState U p := by
        funext φ
        cases φ with
        | inl e => exact PEmpty.elim e
        | inr d => cases d <;> rfl
      change wordToDyn V ∈ Φ (A.toEMA.withExt (wordToIntState U) (extChoose p))
      rw [hwith]
      exact (hΦ_eval U V p).mpr hV
  have hReach1 : A.WordReaches [true, false] [true] := by
    apply Relation.ReflTransGen.single
    rw [hStep]
    refine ⟨0, ?_⟩
    have ha : totalSubst [true, false] [true] 0 [true, false] = [true] :=
      totalSubst_of_decomp (P := []) (S := []) rfl rfl
    rw [ha]
    symm
    apply totalSubst_of_not_matchesAt
    rintro ⟨P, S, hP, hU⟩
    have := congrArg List.length hU
    simp [hP] at this
  have hClosed : ∀ U V : List Bool,
      (U = [true, false, false] ∨ U = [true]) → A.WordStep U V →
      (V = [true, false, false] ∨ V = [true]) := by
    intro U V hU hst
    obtain ⟨p, rfl⟩ := (hStep U V).mp hst
    rcases hU with rfl | rfl
    · cases p with
      | zero =>
        right
        have ha : totalSubst [true, false] [true] 0 [true, false, false] = [true, false] :=
          totalSubst_of_decomp (P := []) (S := [false]) rfl rfl
        rw [ha]
        exact totalSubst_of_decomp (P := []) (S := []) rfl rfl
      | succ m =>
        left
        have hno : ¬ MatchesAt [true, false] (m + 1) [true, false, false] := by
          rintro ⟨P, S, hP, hU⟩
          cases m with
          | zero =>
            cases P with
            | nil => simp at hP
            | cons a P' =>
              cases P' with
              | nil => simp at hU
              | cons _ _ => simp at hP
          | succ m' =>
            have := congrArg List.length hU
            simp [hP] at this
            omega
        rw [totalSubst_of_not_matchesAt hno, totalSubst_of_not_matchesAt hno]
    · right
      have hno : ¬ MatchesAt [true, false] p [true] := by
        rintro ⟨P, S, hP, hU⟩
        have := congrArg List.length hU
        simp [hP] at this
        omega
      rw [totalSubst_of_not_matchesAt hno, totalSubst_of_not_matchesAt hno]
  have hNotReach : ¬ A.WordReaches [true, false, false] [true, false] := by
    intro h
    have hinv : ∀ V, A.WordReaches [true, false, false] V →
        V = [true, false, false] ∨ V = [true] := by
      intro V hR
      induction hR with
      | refl => exact Or.inl rfl
      | tail _ hst ih => exact hClosed _ _ ih hst
    rcases hinv [true, false] h with h1 | h2
    · have := congrArg List.length h1; simp at this
    · have := congrArg List.length h2; simp at this
  refine ⟨A, fun G hEq ↦ ?_⟩
  have hG1 : G.Reaches [true, false] [true] := (hEq [true, false] [true]).mp hReach1
  have hG2 : G.Reaches [true, false, false] [true, false] :=
    grammar_reaches_append_right G hG1 [false]
  exact hNotReach ((hEq [true, false, false] [true, false]).mpr hG2)

end Papers.arxiv_1001_2160
