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

public import Papers.arxiv_1007_3819.StrongConstraints
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Worked Examples from Section 4 and Section 5 Fairness Model Checking

This module formalizes the worked examples from Section 4 and the Section 5 fairness
model-checking formula of `arXiv:1007.3819`, together with unconditional non-degenerate finite
witnesses through the full FO(FD) → PC(FD) → PC(DL) pipeline:

- **Example 4.3 (`main.tex:350-361`)**: `⌊ p ← p ∨ a, ⌈ q ← q ∧ p ⌉ ⌋` having exactly 2 fixpoint
  models versus 5 Clark completion models (`example43FD`, `example43FD_wellFormed`,
  `example43FD_models_iff`, `example43FD_completion_iff`, `example43FD_model_counts`).
- **Example 4.6 (`main.tex:428-437`)**: `⌊ a ← c, ⌈ c ← d, d ← c ⌉ ⌋` demonstrating necessity of
  the non-strict `≥` relaxation on subdefinition rules (`example46DefNF`,
  `example46DefNF_wellFormed`, `example46_models_iff`, `example46_singleLevelDL_sat`,
  `example46_strict_subdef_unsat`).
- **Section 5 Fairness Formula (`main.tex:484-493`)**: `⌈ P(x) ← Q(x), ⌊ Q(x) ← ∀ y (Edge(x, y) ⊃
  (L(y, a) ∧ P(y)) ∨ Q(y)) ⌋ ⌉` characterized on arbitrary transition graphs as universal Büchi
  fairness (`section5FairnessFD`, `section5FairnessFD_wellFormed`,
  `section5FairnessFD_models_iff`, `section5Fairness_witness_fin3`,
  `section5Fairness_fofdToDL_witness_fin3`).

## Main definitions

- `Ex43Atom`, `example43FD`: propositional fixpoint definition of Example 4.3.
- `Ex46Atom`, `example46DefNF`: DefNF fixpoint definition of Example 4.6.
- `FairnessRel`, `FairnessLang`, `section5FairnessFD`, `section5WitnessStruct`: vocabulary,
  FO(FD) fairness formula, and 3-state transition-graph witness of Section 5.

## Main results

- `example43FD_wellFormed`, `example43FD_models_iff`, `example43FD_completion_iff`,
  `example43FD_model_counts`.
- `example46DefNF_wellFormed`, `example46_models_iff`, `example46_singleLevelDL_sat`,
  `example46_strict_subdef_unsat`.
- `section5FairnessFD_wellFormed`, `section5FairnessFD_models_iff`,
  `section5Fairness_witness_fin3`, `section5Fairness_fofdToDL_witness_fin3`.
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Example 4.3: Fixpoint Models vs. Clark Completion Models (`ex:completionvsmodel`) -/

/-- Propositional atoms `{a, p, q}` of Example 4.3 (`main.tex:350-361`). -/
inductive Ex43Atom where
  | a | p | q
  deriving DecidableEq

instance instFintypeEx43Atom : Fintype Ex43Atom where
  elems := {.a, .p, .q}
  complete x := by cases x <;> simp

/-- Inner GFD `⌈ q ← q ∧ p ⌉` of Example 4.3 (`main.tex:353`). -/
abbrev example43Inner : PropFD Ex43Atom :=
  .mk .gfp [⟨.q, .and (.atom .q) (.atom .p)⟩] []

/-- Example 4.3 (`main.tex:350-361`): `⌊ p ← p ∨ a, ⌈ q ← q ∧ p ⌉ ⌋`. -/
abbrev example43FD : PropFD Ex43Atom :=
  .mk .lfp [⟨.p, .or (.atom .p) (.atom .a)⟩] [example43Inner]

private theorem ex43Inner_defined (x : Ex43Atom) :
    x ∈ example43Inner.definedAtoms ↔ x = .q := by
  rw [PropFD.mem_definedAtoms_mk]; simp [eq_comm]

private theorem ex43FD_defined (x : Ex43Atom) :
    x ∈ example43FD.definedAtoms ↔ x = .p ∨ x = .q := by
  rw [PropFD.mem_definedAtoms_mk]
  simp only [List.mem_singleton, exists_eq_left, ex43Inner_defined]
  cases x <;> decide

/-- Example 4.3's propositional fixpoint definition `example43FD` is well-formed. -/
theorem example43FD_wellFormed : example43FD.WellFormed := by
  rw [PropFD.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    rw [PropFD.wellFormed_mk]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro x _ hocc; rw [PropFD.occursWithPol_mk] at hocc; simp at hocc
  · intro x _ hocc
    rw [PropFD.occursWithPol_mk] at hocc
    rcases hocc with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [List.mem_singleton] at hr; subst hr; simp at hpol
    · simp only [List.mem_singleton] at hd; subst hd
      rw [PropFD.occursWithPol_mk] at hpol; simp at hpol
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [PropFD.mem_localAtoms_mk] at hx1; rw [ex43Inner_defined] at hx2
    simp only [List.mem_singleton, exists_eq_left] at hx1
    rw [← hx1] at hx2; exact Ex43Atom.noConfusion hx2
  · intro d hd x hx; simp only [List.mem_singleton] at hd; subst hd
    rw [PropFD.mem_openAtoms_iff] at hx
    rcases hx with ⟨hocc, hndef⟩
    rw [ex43Inner_defined] at hndef
    cases x with
    | p => exact Or.inr ((PropFD.mem_localAtoms_mk ..).mpr (by simp))
    | q => exact False.elim (hndef rfl)
    | a =>
      left; rw [PropFD.mem_openAtoms_iff]
      refine ⟨(PropFD.occursAtom_mk ..).mpr
        (Or.inr ⟨example43Inner, List.mem_singleton_self _, hocc⟩), ?_⟩
      rw [ex43FD_defined]; simp

/-- **Example 4.3 (`main.tex:350-361`)**: `example43FD` has exactly the two models where
`p ↔ a` and `q ↔ a`. -/
theorem example43FD_models_iff (I : Ex43Atom → Prop) :
    example43FD.Models I ↔ (I .p ↔ I .a) ∧ (I .q ↔ I .a) := by
  have hDqWF : example43Inner.WellFormed :=
    ((PropFD.wellFormed_mk ..).mp example43FD_wellFormed).1 example43Inner
      (List.mem_singleton_self _)
  have hDqVal : ∀ (J : Ex43Atom → Prop) (x : example43Inner.definedAtoms),
      x ∈ example43Inner.val J ↔ J .p := by
    intro J ⟨x, hx⟩
    have hxq : x = .q := (ex43Inner_defined x).mp hx
    subst hxq
    have hqLoc : Ex43Atom.q ∈ example43Inner.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
    have hpNotLoc : Ex43Atom.p ∉ example43Inner.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
    have hOpQ : ∀ (Y : Set example43Inner.definedAtoms),
        ⟨.q, hx⟩ ∈ example43Inner.opFun J Y ↔ ⟨.q, hx⟩ ∈ Y ∧ J .p := by
      intro Y
      rw [PropFD.opFun_local J Y ⟨.q, hx⟩ hqLoc, PropFD.evalRuleList_iff]
      have hSubNil : PropFD.applySubdefsVal ([] : List (PropFD Ex43Atom)) J
          (PropFD.overrideVal J
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms example43Inner) Y)) = J := by
        funext z; exact propext (PropFD.applySubdefsVal_of_not_mem [] _ _ (by simp))
      rw [hSubNil]
      simp [PropFD.overrideVal_of_mem _ _ hqLoc, PropFD.mem_restrictSet,
        PropFD.overrideVal_of_not_mem _ _ hpNotLoc]
    rw [PropFD.val_eq_gfp example43Inner hDqWF J (PropFD.kind_mk ..)]
    constructor
    · intro h
      have hfix := (PropFD.op example43Inner hDqWF J).map_gfp
      rw [← hfix, PropFD.op_apply] at h
      exact ((hOpQ _).mp h).2
    · intro hp
      let S : Set example43Inner.definedAtoms := Set.univ
      have hPost : S ≤ PropFD.op example43Inner hDqWF J S := by
        intro ⟨y, hy⟩ _
        have hyq : y = .q := (ex43Inner_defined y).mp hy
        subst hyq
        rw [PropFD.op_apply]
        exact (hOpQ S).mpr ⟨trivial, hp⟩
      exact OrderHom.le_gfp (PropFD.op example43Inner hDqWF J) hPost trivial
  have hpDef : Ex43Atom.p ∈ example43FD.definedAtoms := (ex43FD_defined .p).mpr (Or.inl rfl)
  have hqDef : Ex43Atom.q ∈ example43FD.definedAtoms := (ex43FD_defined .q).mpr (Or.inr rfl)
  have hpLoc : Ex43Atom.p ∈ example43FD.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
  have haNotLoc : Ex43Atom.a ∉ example43FD.localAtoms := by rw [PropFD.mem_localAtoms_mk]; simp
  have hqIn : Ex43Atom.q ∈ example43Inner.definedAtoms := (ex43Inner_defined .q).mpr rfl
  have hOpChar : ∀ (X : Set example43FD.definedAtoms),
      (⟨.p, hpDef⟩ ∈ example43FD.opFun I X ↔ ⟨.p, hpDef⟩ ∈ X ∨ I .a) ∧
      (⟨.q, hqDef⟩ ∈ example43FD.opFun I X ↔ ⟨.p, hpDef⟩ ∈ X) := by
    intro X
    constructor
    · rw [PropFD.opFun_local I X ⟨.p, hpDef⟩ hpLoc, PropFD.evalRuleList_iff]
      have haNotSub : ∀ d ∈ [example43Inner], Ex43Atom.a ∉ d.definedAtoms := by
        intro d hd; simp only [List.mem_singleton] at hd; subst hd
        rw [ex43Inner_defined]; decide
      simp [PropFD.overrideVal_of_mem _ _ hpLoc, PropFD.mem_restrictSet,
        PropFD.overrideVal_of_not_mem _ _ haNotLoc,
        PropFD.applySubdefsVal_of_not_mem [example43Inner] _ _ haNotSub]
    · rw [PropFD.opFun_subdef example43FD_wellFormed I X (List.mem_singleton_self _) ⟨.q, hqIn⟩,
        hDqVal, PropFD.overrideVal_of_mem _ _ hpLoc, PropFD.mem_restrictSet]
  have hVal : example43FD.val I = {x | I .a} := by
    rw [PropFD.val_eq_lfp example43FD example43FD_wellFormed I (PropFD.kind_mk ..)]
    apply le_antisymm
    · apply OrderHom.lfp_le
      intro ⟨x, hx⟩ hstep
      rw [PropFD.op_apply] at hstep
      rcases (ex43FD_defined x).mp hx with rfl | rfl
      · rcases (hOpChar _).1.mp hstep with h1 | h2
        · exact h1
        · exact h2
      · exact (hOpChar _).2.mp hstep
    · intro ⟨x, hx⟩ ha
      have hfix := (PropFD.op example43FD example43FD_wellFormed I).map_lfp
      have hpMem : ⟨.p, hpDef⟩ ∈ (PropFD.op example43FD example43FD_wellFormed I).lfp := by
        rw [← hfix, PropFD.op_apply]; exact (hOpChar _).1.mpr (Or.inr ha)
      rcases (ex43FD_defined x).mp hx with rfl | rfl
      · exact hpMem
      · rw [← hfix, PropFD.op_apply]; exact (hOpChar _).2.mpr hpMem
  rw [PropFD.models_iff, hVal]
  constructor
  · intro hAll
    exact ⟨hAll ⟨.p, hpDef⟩, hAll ⟨.q, hqDef⟩⟩
  · rintro ⟨hp, hq⟩ ⟨x, hx⟩
    change I x ↔ I .a
    rcases (ex43FD_defined x).mp hx with rfl | rfl
    · exact hp
    · exact hq

/-- **Example 4.3 (`main.tex:354-360`)**: `I` satisfies the Clark completion `Comp(D)` of
`example43FD` iff `(a → p) ∧ (q → p)`. -/
theorem example43FD_completion_iff (I : Ex43Atom → Prop) :
    (∀ φ ∈ example43FD.completion, φ.eval I) ↔ (I .a → I .p) ∧ (I .q → I .p) := by
  rw [PropFD.completion_iff]
  simp only [PropFD.allRules_mk, List.mem_append, List.mem_singleton, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, forall_eq_or_imp, forall_eq,
    PropFormula.eval_or, PropFormula.eval_and, PropFormula.eval_atom]
  tauto

private theorem card_ex43_fd_models :
    (Finset.univ.filter fun I : Ex43Atom → Bool ↦
      (I .p == I .a) && (I .q == I .a)).card = 2 := by
  decide

private theorem card_ex43_comp_models :
    (Finset.univ.filter fun I : Ex43Atom → Bool ↦
      (!I .a || I .p) && (!I .q || I .p)).card = 5 := by
  decide

/-- **Example 4.3 model count (`main.tex:355-360`)**: out of the 8 Boolean interpretations of
`{a, p, q}`, `example43FD` has exactly **2** fixpoint models whereas its Clark completion
`Comp(example43FD)` has exactly **5** models. -/
theorem example43FD_model_counts :
    let _ := Classical.propDecidable
    (Finset.univ.filter fun I : Ex43Atom → Bool ↦
      example43FD.Models (fun x ↦ I x = true)).card = 2 ∧
    (Finset.univ.filter fun I : Ex43Atom → Bool ↦
      ∀ φ ∈ example43FD.completion, φ.eval (fun x ↦ I x = true)).card = 5 := by
  intro _
  constructor
  · rw [← card_ex43_fd_models]
    congr 1; ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, example43FD_models_iff]
    cases I .a <;> cases I .p <;> cases I .q <;> simp
  · rw [← card_ex43_comp_models]
    congr 1; ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, example43FD_completion_iff]
    cases I .a <;> cases I .p <;> cases I .q <;> simp

/-! ### Example 4.6: Necessity of Non-Strict `≥` on Subdefinition Rules (`main.tex:428-437`) -/

/-- Propositional atoms `{a, c, d}` of Example 4.6 (`main.tex:428-437`). -/
inductive Ex46Atom where
  | a | c | d
  deriving DecidableEq

/-- Inner GFD `⌈ c ← d, d ← c ⌉` of Example 4.6 (`main.tex:432-435`). -/
abbrev example46Inner : DefNFFD Ex46Atom :=
  .mk .gfp [⟨.c, .conj, [.pos .d]⟩, ⟨.d, .conj, [.pos .c]⟩] []

/-- Example 4.6 (`main.tex:428-437`): `⌊ a ← c, ⌈ c ← d, d ← c ⌉ ⌋` in DefNF. -/
abbrev example46DefNF : DefNFFD Ex46Atom :=
  .mk .lfp [⟨.a, .conj, [.pos .c]⟩] [example46Inner]

private theorem ex46Inner_wellFormed : example46Inner.WellFormed := by
  rw [DefNFFD.wellFormed_iff]
  constructor
  · rw [DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro x _ hocc
    rw [PropFD.occursWithPol_mk] at hocc
    rcases hocc with ⟨_, hr', hp⟩ | ⟨_, hnil, _⟩
    · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with ⟨r, rfl | rfl, rfl⟩ <;>
        (rw [DefNFRule.toPropRule_occursWithPol] at hp; simp at hp)
    · simp at hnil
  · rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, DefNFFD.allRules_mk]
    simp [DefNFRule.toPropRule_head]

/-- `example46DefNF` is well-formed and has alternating nesting depth at most 2. -/
theorem example46DefNF_wellFormed :
    example46DefNF.WellFormed ∧ example46DefNF.IsAltDepthLeTwo := by
  constructor
  · rw [DefNFFD.wellFormed_iff]
    refine ⟨?_, ?_⟩
    · rw [DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
      refine ⟨?_, ?_, ?_, by simp, ?_⟩
      · intro d hd
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        simp only [List.mem_singleton] at hd'; subst hd'
        exact DefNFFD.wellFormed_toPropFD ex46Inner_wellFormed
      · intro x _ hocc
        rw [PropFD.occursWithPol_mk] at hocc
        rcases hocc with ⟨_, hr', hpol⟩ | ⟨_, hd', hpol⟩
        · rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
          simp only [List.mem_singleton] at hr; subst hr
          rw [DefNFRule.toPropRule_occursWithPol] at hpol; simp at hpol
        · rcases List.mem_map.mp hd' with ⟨d', hd'', rfl⟩
          simp only [List.mem_singleton] at hd''; subst hd''
          rw [DefNFFD.toPropFD_mk, PropFD.occursWithPol_mk] at hpol
          rcases hpol with ⟨_, hr', hp⟩ | ⟨_, hnil, _⟩
          · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with ⟨r, rfl | rfl, rfl⟩ <;>
              (rw [DefNFRule.toPropRule_occursWithPol] at hp; simp at hp)
          · simp at hnil
      · intro d hd
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        simp only [List.mem_singleton] at hd'; subst hd'
        rw [Set.disjoint_left]; intro x hx1 hx2
        rw [PropFD.mem_localAtoms_mk] at hx1
        rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx2
        rcases hx1 with ⟨r1, hr1, rfl⟩
        rcases List.mem_map.mp hr1 with ⟨r1', hr1', rfl⟩
        simp only [List.mem_singleton] at hr1'; subst hr1'
        rcases hx2 with ⟨r2, hr2, h2⟩ | ⟨d2, hd2, _⟩
        · rcases List.mem_map.mp hr2 with ⟨r2', hr2', rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2'
          rcases hr2' with rfl | rfl <;>
            (simp only [DefNFRule.toPropRule_head] at h2; cases h2)
        · simp only [List.map_nil, List.not_mem_nil] at hd2
      · intro d hd x hx
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        simp only [List.mem_singleton] at hd'; subst hd'
        rw [PropFD.mem_openAtoms_iff] at hx
        rw [DefNFFD.toPropFD_mk, PropFD.occursAtom_mk, PropFD.mem_definedAtoms_mk] at hx
        rcases hx with ⟨hocc, hndef⟩
        rcases hocc with ⟨_, hr', hor⟩ | ⟨_, hnil, _⟩
        · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with ⟨r, rfl | rfl, rfl⟩
          · simp only [DefNFRule.toPropRule_head, PropFormula.occurs_iff,
              DefNFRule.toPropRule_occursWithPol, List.mem_singleton] at hor
            rcases hor with rfl | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.c, .conj, [.pos .d]⟩, by simp, rfl⟩, DefNFRule.toPropRule_head _⟩))
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.d, .conj, [.pos .c]⟩, by simp, rfl⟩, by simp [DefNFRule.toPropRule_head]⟩))
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.d, .conj, [.pos .c]⟩, by simp, rfl⟩, by simp [DefNFRule.toPropRule_head]⟩))
          · simp only [DefNFRule.toPropRule_head, PropFormula.occurs_iff,
              DefNFRule.toPropRule_occursWithPol, List.mem_singleton] at hor
            rcases hor with rfl | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.d, .conj, [.pos .c]⟩, by simp, rfl⟩, DefNFRule.toPropRule_head _⟩))
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.c, .conj, [.pos .d]⟩, by simp, rfl⟩, by simp [DefNFRule.toPropRule_head]⟩))
            · exact False.elim (hndef (Or.inl ⟨_, List.mem_map.mpr
                ⟨⟨.c, .conj, [.pos .d]⟩, by simp, rfl⟩, by simp [DefNFRule.toPropRule_head]⟩))
        · simp at hnil
    · rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, DefNFFD.allRules_mk,
        List.map_cons, List.map_nil, DefNFFD.allRules_mk]
      simp [DefNFRule.toPropRule_head]
  · rw [DefNFFD.isAltDepthLeTwo_mk]
    intro d hd; simp only [List.mem_singleton] at hd; subst hd
    rw [DefNFFD.kind_mk, DefNFFD.subdefs_mk]
    exact ⟨by decide, rfl⟩

/-- **Example 4.6 (`main.tex:428-437`)**: the unique model of `⌊ a ← c, ⌈ c ← d, d ← c ⌉ ⌋` sets
all three atoms `a, c, d` to `True` (the inner GFD cycle `c ↔ d` evaluates to `True`, deriving
`a = True`). -/
theorem example46_models_iff (I : Ex46Atom → Prop) :
    example46DefNF.Models I ↔ I .a ∧ I .c ∧ I .d := by
  have hEq := singleLevelDL_equiv_of_altDepthLeTwo example46DefNF
    example46DefNF_wellFormed.1 example46DefNF_wellFormed.2 I
  rw [hEq]
  have hInnerDef : ∀ x : Ex46Atom,
      x ∈ example46Inner.definedAtomsList ↔ x = .c ∨ x = .d := fun x ↦ by
    rw [DefNFFD.mem_definedAtomsList, DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
    simp [DefNFRule.toPropRule_head, eq_comm]
  constructor
  · rintro ⟨v, hv⟩
    rcases (singleLevelDL_models_iff example46DefNF ⟨I, v⟩).mp hv with ⟨hComp, hC⟩
    have hR := (DefNFFD.completion_iff_rules example46DefNF I).mp hComp
    have hAc : I .a ↔ I .c := by
      have h1 := hR ⟨.a, .conj, [.pos .c]⟩ (by simp [DefNFFD.allRules_mk])
      simpa [DefNFRule.eval_conj] using h1
    have hCd : I .c ↔ I .d := by
      have h1 := hR ⟨.c, .conj, [.pos .d]⟩ (by simp [DefNFFD.allRules_mk])
      simpa [DefNFRule.eval_conj] using h1
    rw [singleLevelConstraintsAt_mk, DLTheory.models_append,
      DLTheory.models_append, DLTheory.models_append] at hC
    have hInnerC : DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsAt [0] example46Inner) := by
      have h1 := hC.2
      rw [DLTheory.models_iff] at h1 ⊢
      intro φ hφ
      exact h1 φ
        (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨⟨example46Inner, 0⟩, by simp, rfl⟩, hφ⟩)
    rw [singleLevelConstraintsAt_mk, DLTheory.models_append,
      DLTheory.models_append, DLTheory.models_append] at hInnerC
    have hLoc := hInnerC.1.1.2
    rw [DLTheory.models_iff] at hLoc
    have hcTrue : I .c := by
      by_contra hnc
      have hnd : ¬ I .d := fun hd ↦ hnc (hCd.mpr hd)
      have hcRule := hLoc _ (List.mem_map.mpr ⟨⟨.c, .conj, [.pos .d]⟩, by simp, rfl⟩)
      have hdRule := hLoc _ (List.mem_map.mpr ⟨⟨.d, .conj, [.pos .c]⟩, by simp, rfl⟩)
      rw [singleLevelRuleFormula_gfp_eval] at hcRule hdRule
      have h1 := hcRule hnc
      have h2 := hdRule hnd
      have hdMem : Ex46Atom.d ∈ example46Inner.definedAtomsList := (hInnerDef .d).mpr (Or.inr rfl)
      have hcMem : Ex46Atom.c ∈ example46Inner.definedAtomsList := (hInnerDef .c).mpr (Or.inl rfl)
      rcases h1 with ⟨l, hl, hndef, _⟩ | ⟨l, hl, _, _, hlt⟩
      · simp only [List.mem_singleton] at hl; subst hl
        simp only [Lit.atom_pos] at hndef
        exact absurd hdMem (of_decide_eq_false hndef)
      · rcases h2 with ⟨l', hl', hndef', _⟩ | ⟨l', hl', _, _, hlt'⟩
        · simp only [List.mem_singleton] at hl'; subst hl'
          simp only [Lit.atom_pos] at hndef'
          exact absurd hcMem (of_decide_eq_false hndef')
        · simp only [List.mem_singleton] at hl hl'; subst hl; subst hl'
          simp only [↓reduceIte, Lit.atom_pos] at hlt hlt'
          omega
    exact ⟨hAc.mpr hcTrue, hcTrue, hCd.mp hcTrue⟩
  · rintro ⟨ha, hc, hd⟩
    let v : SingleDLVar Ex46Atom → ℤ
      | some ([], .a) => 1
      | _ => 0
    refine ⟨v, (singleLevelDL_models_iff example46DefNF ⟨I, v⟩).mpr ⟨?_, ?_⟩⟩
    · rw [DefNFFD.completion_iff_rules]
      intro r hr
      rw [DefNFFD.allRules_mk] at hr
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, DefNFFD.allRules_mk, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [DefNFRule.eval_conj, ha, hc, hd]
    · rw [singleLevelConstraintsAt_mk, DLTheory.models_append,
        DLTheory.models_append, DLTheory.models_append]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [singleLevelZeroConstraints_models_iff]
        intro h _; rw [DefNFFD.kind_mk]; intro hnh
        cases h <;> simp [ha, hc, hd] at hnh
      · rw [DLTheory.models_iff]; intro φ hφ
        simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hφ; subst hφ
        rw [singleLevelRuleFormula_lfp_eval]; intro _ lit hlit _ _
        simp only [List.mem_singleton] at hlit; subst hlit; simp [v]
      · rw [DLTheory.models_iff]; intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        rcases List.mem_flatten.mp hr with ⟨_, hl, hr'⟩
        rcases List.mem_map.mp hl with ⟨d, hd', rfl⟩
        simp only [List.mem_singleton] at hd'; subst hd'
        rw [DefNFFD.allRules_mk] at hr'
        simp only [List.map_nil, List.flatten_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl <;>
          (rw [singleLevelRuleFormula_lfp_eval]; intro _ lit hlit _ _;
           simp only [List.mem_singleton] at hlit; subst hlit; simp [v])
      · rw [DLTheory.models_iff]; intro φ hφ
        simp only [List.mem_flatten, List.mem_map, List.zipIdx_cons, List.zipIdx_nil,
          List.mem_singleton] at hφ
        rcases hφ with ⟨_, ⟨⟨sub, i⟩, hpair, rfl⟩, hφ⟩
        cases hpair
        have hIn : DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsAt [0] example46Inner) := by
          rw [singleLevelConstraintsAt_mk, DLTheory.models_append,
            DLTheory.models_append, DLTheory.models_append]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [singleLevelZeroConstraints_models_iff]
            intro h _; rw [DefNFFD.kind_mk]; intro _; cases h <;> rfl
          · rw [DLTheory.models_iff]; intro ψ hψ
            simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with ⟨r, rfl | rfl, rfl⟩ <;>
              (rw [singleLevelRuleFormula_gfp_eval]; intro h; simp [hc, hd] at h)
          · rw [DLTheory.models_iff]; intro _ h; simp at h
          · rw [DLTheory.models_iff]; intro _ h; simp at h
        exact (DLTheory.models_iff ..).mp hIn φ hφ

/-- **Example 4.6 satisfiability (`main.tex:429-436`)**: `singleLevelDL example46DefNF` is
satisfied on the unique model `I = fun _ ↦ True`. -/
theorem example46_singleLevelDL_sat :
    ∃ v : SingleDLVar Ex46Atom → ℤ,
      DLTheory.Models ⟨fun _ ↦ True, v⟩ (singleLevelDL example46DefNF) :=
  (singleLevelDL_equiv_of_altDepthLeTwo example46DefNF
    example46DefNF_wellFormed.1 example46DefNF_wellFormed.2 (fun _ ↦ True)).mp
    ((example46_models_iff (fun _ ↦ True)).mpr ⟨trivial, trivial, trivial⟩)

/-- **Example 4.6 strict-ordering contradiction (`main.tex:429`)**: if the subdefinition rules
`c ← d` and `d ← c` were instead given strict `>` level constraints in the outer LFD, no integer
level mapping `v` could satisfy them on the model `I = fun _ ↦ True`. -/
theorem example46_strict_subdef_unsat :
    ¬ ∃ v : SingleDLVar Ex46Atom → ℤ,
      (singleLevelRuleFormula [] .lfp true (fun x ↦ decide (x ∈ example46DefNF.definedAtomsList))
        ⟨.c, .conj, [.pos .d]⟩).eval ⟨fun _ ↦ True, v⟩ ∧
      (singleLevelRuleFormula [] .lfp true (fun x ↦ decide (x ∈ example46DefNF.definedAtomsList))
        ⟨.d, .conj, [.pos .c]⟩).eval ⟨fun _ ↦ True, v⟩ := by
  have hDefAll : ∀ x : Ex46Atom, x ∈ example46DefNF.definedAtomsList := fun x ↦ by
    rw [DefNFFD.mem_definedAtomsList, DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
    cases x <;> simp [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk, DefNFRule.toPropRule_head]
  rintro ⟨v, h1, h2⟩
  rw [singleLevelRuleFormula_lfp_eval] at h1 h2
  have hc := h1 trivial (.pos .d) (List.mem_singleton_self _)
    (by simp [hDefAll .d]) ((Lit.eval_pos ..).mpr trivial)
  have hd := h2 trivial (.pos .c) (List.mem_singleton_self _)
    (by simp [hDefAll .c]) ((Lit.eval_pos ..).mpr trivial)
  simp only [↓reduceIte, Lit.atom_pos] at hc hd
  omega

/-! ### Section 5: Fairness Model-Checking Formula (`main.tex:484-493`) -/

/-- Arity-indexed predicate symbols `{P/1, Q/1, La/1, Edge/2}` of the Section 5 fairness formula
(`main.tex:488-494`), where `La(y)` represents `L(y, a)` for the fixed target label `a`. -/
inductive FairnessRel : ℕ → Type where
  | P : FairnessRel 1
  | Q : FairnessRel 1
  | La : FairnessRel 1
  | Edge : FairnessRel 2
  deriving DecidableEq

/-- First-order vocabulary `{P/1, Q/1, La/1, Edge/2}` of Section 5 (`main.tex:488-494`). -/
abbrev FairnessLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations := FairnessRel

/-- Predicate symbol `P` in `FairnessLang`. -/
abbrev fairP : RelSym FairnessLang := ⟨1, FairnessRel.P⟩
/-- Predicate symbol `Q` in `FairnessLang`. -/
abbrev fairQ : RelSym FairnessLang := ⟨1, FairnessRel.Q⟩
/-- Predicate symbol `La` (`L(·, a)`) in `FairnessLang`. -/
abbrev fairLa : RelSym FairnessLang := ⟨1, FairnessRel.La⟩
/-- Predicate symbol `Edge` in `FairnessLang`. -/
abbrev fairEdge : RelSym FairnessLang := ⟨2, FairnessRel.Edge⟩

/-- Inner LFD of the Section 5 fairness formula (`main.tex:490`):
`⌊ ∀ x (Q(x) ← ∀ y (Edge(x, y) ⊃ (La(y) ∧ P(y)) ∨ Q(y))) ⌋`. -/
abbrev section5InnerLFD : FixpointDef FairnessLang :=
  let x1 : FairnessLang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inl 0)
  let y1 : FairnessLang.Term (Fin 1 ⊕ Fin 1) := .var (Sum.inr 0)
  let qRule : Rule FairnessLang :=
    { arity := 1
      head := FairnessRel.Q
      body :=
        ((BoundedFormula.rel FairnessRel.Edge ![x1, y1]).imp
          ((BoundedFormula.rel FairnessRel.La ![y1] ⊓ BoundedFormula.rel FairnessRel.P ![y1]) ⊔
            BoundedFormula.rel FairnessRel.Q ![y1])).all }
  .mk .lfp [qRule] []

/-- **Section 5 Fairness Formula (`main.tex:488-493`)**:
`⌈ ∀ x (P(x) ← Q(x)), ⌊ ∀ x (Q(x) ← ∀ y (Edge(x, y) ⊃ (La(y) ∧ P(y)) ∨ Q(y))) ⌋ ⌉`. -/
abbrev section5FairnessFD : FixpointDef FairnessLang :=
  let x0 : FairnessLang.Term (Fin 1 ⊕ Fin 0) := .var (Sum.inl 0)
  let pRule : Rule FairnessLang :=
    { arity := 1
      head := FairnessRel.P
      body := BoundedFormula.rel FairnessRel.Q ![x0] }
  .mk .gfp [pRule] [section5InnerLFD]

private theorem fairInner_defined (p : RelSym FairnessLang) :
    p ∈ section5InnerLFD.definedPreds ↔ p = fairQ := by
  rw [FixpointDef.mem_definedPreds_mk]
  simp [Rule.headSym_mk, eq_comm]

private theorem fairFD_defined (p : RelSym FairnessLang) :
    p ∈ section5FairnessFD.definedPreds ↔ p = fairP ∨ p = fairQ := by
  rw [FixpointDef.mem_definedPreds_mk]
  simp [Rule.headSym_mk, fairInner_defined, eq_comm]

private theorem fairInner_local (p : RelSym FairnessLang) :
    p ∈ section5InnerLFD.localPreds ↔ p = fairQ := by
  rw [FixpointDef.mem_localPreds_iff]
  simp [FixpointDef.rules_mk, Rule.headSym_mk, eq_comm]

private theorem fairFD_local (p : RelSym FairnessLang) :
    p ∈ section5FairnessFD.localPreds ↔ p = fairP := by
  rw [FixpointDef.mem_localPreds_iff]
  simp [FixpointDef.rules_mk, Rule.headSym_mk, eq_comm]

private theorem fairInner_wellFormed : section5InnerLFD.WellFormed := by
  rw [FixpointDef.wellFormed_mk]
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  intro p hp hocc
  have hpQ : p = fairQ := (fairInner_defined p).mp hp
  subst hpQ
  rw [FixpointDef.occursWithPol_mk] at hocc
  rcases hocc with ⟨r, hr, hpol⟩ | ⟨_, hnil, _⟩
  · simp only [List.mem_singleton] at hr; subst hr
    simp at hpol
  · cases hnil

/-- The Section 5 FO(FD) fairness formula `section5FairnessFD` is well-formed (Definition 2.1). -/
theorem section5FairnessFD_wellFormed : section5FairnessFD.WellFormed := by
  rw [FixpointDef.wellFormed_mk]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact fairInner_wellFormed
  · intro p hp hocc
    rw [FixpointDef.occursWithPol_mk] at hocc
    rcases hocc with ⟨r, hr, hpol⟩ | ⟨d, hd, hpol⟩
    · simp only [List.mem_singleton] at hr; subst hr; simp at hpol
    · simp only [List.mem_singleton] at hd; subst hd
      rw [FixpointDef.occursWithPol_mk] at hpol
      rcases hpol with ⟨r, hr, hp'⟩ | ⟨_, hnil, _⟩
      · simp only [List.mem_singleton] at hr; subst hr
        simp only [occursWithPol_all, occursWithPol_imp, occursWithPol_sup, occursWithPol_inf,
          occursWithPol_rel, Bool.not_false, Bool.false_eq_true, false_and, or_false,
          true_and] at hp'
        rcases (fairFD_defined p).mp hp with rfl | rfl <;> cases hp'
      · cases hnil
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd
    rw [Set.disjoint_left]; intro p hp1 hp2
    have h1 : p = fairP := (fairFD_local p).mp hp1
    have h2 : p = fairQ := (fairInner_defined p).mp hp2
    rw [h1] at h2; cases h2
  · intro d hd p hp; simp only [List.mem_singleton] at hd; subst hd
    rw [FixpointDef.mem_openPreds_iff] at hp
    by_cases hP : p = fairP
    · right; subst hP; exact (fairFD_local fairP).mpr rfl
    · left
      rw [FixpointDef.mem_openPreds_iff]
      refine ⟨(FixpointDef.occursPred_mk ..).mpr
        (Or.inr ⟨section5InnerLFD, List.mem_singleton_self _, hp.1⟩), ?_⟩
      intro hdef
      rcases (fairFD_defined p).mp hdef with rfl | rfl
      · exact hP rfl
      · exact hp.2 ((fairInner_defined fairQ).mpr rfl)

private theorem fair_inner_val_iff {M : Type*} (I : FairnessLang.Structure M)
    (Pset : M → Prop) (x : M) :
    let Jloc : RelAssignment FairnessLang M section5FairnessFD.localPreds :=
      fun p xs ↦ ∃ h : p.1.1 = 1, Pset (xs (Fin.cast h.symm 0))
    let J' : FairnessLang.Structure M := overrideStructure I Jloc
    let qMem : fairQ ∈ section5InnerLFD.definedPreds := (fairInner_defined fairQ).mpr rfl
    FixpointDef.fdVal section5InnerLFD J' ⟨fairQ, qMem⟩ ![x] ↔
      ¬ ∃ f : ℕ → M, f 0 = x ∧
        (∀ n, I.RelMap FairnessRel.Edge ![f n, f (n + 1)]) ∧
        (∀ n, ¬ (I.RelMap FairnessRel.La ![f (n + 1)] ∧ Pset (f (n + 1)))) := by
  intro Jloc J' qMem
  have hPmem : fairP ∈ section5FairnessFD.localPreds := (fairFD_local fairP).mpr rfl
  have hLaNot : fairLa ∉ section5FairnessFD.localPreds := by rw [fairFD_local]; intro h; cases h
  have hEdgeNot : fairEdge ∉ section5FairnessFD.localPreds := by
    rw [fairFD_local]; intro h; cases h
  have hqLoc : fairQ ∈ section5InnerLFD.localPreds := (fairInner_local fairQ).mpr rfl
  have hOpChar : ∀ (Y : RelAssignment FairnessLang M section5InnerLFD.definedPreds) (u : M),
      FixpointDef.fdOpFun section5InnerLFD J' Y ⟨fairQ, qMem⟩ ![u] ↔
        ∀ y, I.RelMap FairnessRel.Edge ![u, y] →
          (I.RelMap FairnessRel.La ![y] ∧ Pset y) ∨ Y ⟨fairQ, qMem⟩ ![y] := by
    intro Y u
    rw [FixpointDef.fdOpFun_local J' Y ⟨fairQ, qMem⟩ hqLoc ![u], FixpointDef.evalRuleList_iff]
    simp only [List.mem_singleton, exists_eq_left, exists_true_left, Formula.Realize,
      Fin.cast_refl, id_eq, true_and, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.Realize, withRelValuation_relMap]
    have hSubNil : ∀ p xs,
        FixpointDef.applySubdefsVal ([] : List (FixpointDef FairnessLang)) (toRelValuation J')
          (overrideStructure J' (restrictAssign
            (FixpointDef.localPreds_subset_definedPreds section5InnerLFD) Y)) p xs =
        toRelValuation J' p xs :=
      fun p xs ↦ FixpointDef.applySubdefsVal_of_not_mem [] _ _ (by simp) xs
    have hNotIn : ∀ (q : RelSym FairnessLang), q ≠ fairQ → q ∉ section5InnerLFD.localPreds :=
      fun q hne hloc ↦ hne ((fairInner_local q).mp hloc)
    have hEne : fairEdge ≠ fairQ := fun h ↦ by cases h
    have hLne : fairLa ≠ fairQ := fun h ↦ by cases h
    have hPne : fairP ≠ fairQ := fun h ↦ by cases h
    refine forall_congr' fun y ↦ ?_
    have hVec1 : ∀ (S : FairnessLang.Structure M), (fun i : Fin 1 ↦
        @Term.realize FairnessLang M S _
          (Sum.elim (fun i ↦ ![u] i) (Fin.snoc (default : Fin 0 → M) y))
          ((![Term.var (Sum.inr 0)] : Fin 1 → _) i)) = ![y] := fun _ ↦ by
      funext i; fin_cases i; rfl
    have hVec2 : ∀ (S : FairnessLang.Structure M), (fun i : Fin 2 ↦
        @Term.realize FairnessLang M S _
          (Sum.elim (fun i ↦ ![u] i) (Fin.snoc (default : Fin 0 → M) y))
          ((![Term.var (Sum.inl 0), Term.var (Sum.inr 0)] : Fin 2 → _) i)) = ![u, y] := fun _ ↦ by
      funext i; fin_cases i <;> rfl
    rw [hVec1, hVec2,
      overrideRelValuation_of_not_mem _ _ (hNotIn fairEdge hEne),
      overrideRelValuation_of_not_mem _ _ (hNotIn fairLa hLne),
      overrideRelValuation_of_not_mem _ _ (hNotIn fairP hPne),
      overrideRelValuation_of_mem _ _ hqLoc,
      hSubNil, hSubNil, hSubNil]
    change (J'.RelMap FairnessRel.Edge ![u, y] →
      (J'.RelMap FairnessRel.La ![y] ∧ J'.RelMap FairnessRel.P ![y]) ∨ Y ⟨fairQ, qMem⟩ ![y]) ↔ _
    rw [overrideStructure_relMap_of_not_mem I Jloc hEdgeNot,
      overrideStructure_relMap_of_not_mem I Jloc hLaNot,
      overrideStructure_relMap_of_mem I Jloc hPmem]
    refine imp_congr_right fun _ ↦ or_congr_left (and_congr_right fun _ ↦ ?_)
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
  have hValLfp : FixpointDef.fdVal section5InnerLFD J' =
      (FixpointDef.fdOp section5InnerLFD fairInner_wellFormed J').lfp :=
    FixpointDef.fdVal_eq_lfp section5InnerLFD fairInner_wellFormed J' rfl
  constructor
  · intro hx ⟨f, hf0, hfE, hfAv⟩
    let Z : RelAssignment FairnessLang M section5InnerLFD.definedPreds :=
      fun p xs ↦ ∀ h : p.1.1 = 1, ∀ n, xs (Fin.cast h.symm 0) ≠ f n
    have hPre : FixpointDef.fdOp section5InnerLFD fairInner_wellFormed J' Z ≤ Z := by
      intro p xs hstep hn n heq
      rcases p with ⟨⟨m, R⟩, hp⟩
      dsimp only at hn; subst hn
      have hpEq : (⟨1, R⟩ : RelSym FairnessLang) = fairQ := (fairInner_defined _).mp hp
      have hR : R = FairnessRel.Q := eq_of_heq (Sigma.mk.inj hpEq).2; subst hR
      have hxs : xs = ![f n] := funext fun i ↦ by fin_cases i; exact heq
      rw [hxs, FixpointDef.fdOp_apply] at hstep
      have h1 := (hOpChar Z (f n)).mp hstep (f (n + 1)) (hfE n)
      rcases h1 with hLaP | hZ
      · exact hfAv n hLaP
      · exact hZ rfl (n + 1) rfl
    have hLe := OrderHom.lfp_le (FixpointDef.fdOp section5InnerLFD fairInner_wellFormed J') hPre
    rw [hValLfp] at hx
    exact hLe ⟨fairQ, qMem⟩ ![x] hx rfl 0 hf0.symm
  · intro hNoPath
    by_contra hNotIn
    have hFix := FixpointDef.fdOpFun_fdVal section5InnerLFD fairInner_wellFormed J'
    have hStep : ∀ u : M, ¬ FixpointDef.fdVal section5InnerLFD J' ⟨fairQ, qMem⟩ ![u] →
        ∃ y : M, I.RelMap FairnessRel.Edge ![u, y] ∧
          ¬ (I.RelMap FairnessRel.La ![y] ∧ Pset y) ∧
          ¬ FixpointDef.fdVal section5InnerLFD J' ⟨fairQ, qMem⟩ ![y] := by
      intro u hnu
      rw [← hFix, hOpChar] at hnu
      push Not at hnu
      rcases hnu with ⟨y, hE, hNP, hNQ⟩
      exact ⟨y, hE, fun ⟨hL, hP⟩ ↦ hNP hL hP, hNQ⟩
    let Bad := {u : M // ¬ FixpointDef.fdVal section5InnerLFD J' ⟨fairQ, qMem⟩ ![u]}
    let nextBad : Bad → Bad := fun s ↦
      ⟨Classical.choose (hStep s.1 s.2), (Classical.choose_spec (hStep s.1 s.2)).2.2⟩
    let f : ℕ → M := fun n ↦ (nextBad^[n] ⟨x, hNotIn⟩).1
    refine hNoPath ⟨f, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
    · have hspec := Classical.choose_spec
        (hStep (nextBad^[n] ⟨x, hNotIn⟩).1 (nextBad^[n] ⟨x, hNotIn⟩).2)
      have hsucc : f (n + 1) = (nextBad (nextBad^[n] ⟨x, hNotIn⟩)).1 := by
        dsimp only [f]; rw [Function.iterate_succ_apply']
      rw [hsucc]
      exact hspec.1
    · have hspec := Classical.choose_spec
        (hStep (nextBad^[n] ⟨x, hNotIn⟩).1 (nextBad^[n] ⟨x, hNotIn⟩).2)
      have hsucc : f (n + 1) = (nextBad (nextBad^[n] ⟨x, hNotIn⟩)).1 := by
        dsimp only [f]; rw [Function.iterate_succ_apply']
      rw [hsucc]
      exact hspec.2.1

/-- **Section 5 Fairness Formula (`main.tex:484-493`)**: on any transition graph `(M, Edge, La)`,
`I` satisfies `section5FairnessFD` iff `P` (and `Q`) consists exactly of those states `x` such
that every infinite `Edge`-path starting at `x` visits `La` infinitely often. -/
theorem section5FairnessFD_models_iff {M : Type*} (I : FairnessLang.Structure M) :
    section5FairnessFD.Models I ↔
      (∀ x : M, I.RelMap FairnessRel.P ![x] ↔
        ∀ f : ℕ → M, f 0 = x → (∀ n, I.RelMap FairnessRel.Edge ![f n, f (n + 1)]) →
          ∀ N, ∃ n ≥ N, I.RelMap FairnessRel.La ![f n]) ∧
      (∀ x : M, I.RelMap FairnessRel.Q ![x] ↔ I.RelMap FairnessRel.P ![x]) := by
  let Fair : M → Prop := fun x ↦
    ∀ f : ℕ → M, f 0 = x → (∀ n, I.RelMap FairnessRel.Edge ![f n, f (n + 1)]) →
      ∀ N, ∃ n ≥ N, I.RelMap FairnessRel.La ![f n]
  have hpMem : fairP ∈ section5FairnessFD.definedPreds := (fairFD_defined fairP).mpr (Or.inl rfl)
  have hqMem : fairQ ∈ section5FairnessFD.definedPreds := (fairFD_defined fairQ).mpr (Or.inr rfl)
  have hpLoc : fairP ∈ section5FairnessFD.localPreds := (fairFD_local fairP).mpr rfl
  have hqInner : fairQ ∈ section5InnerLFD.definedPreds := (fairInner_defined fairQ).mpr rfl
  have hOpChar : ∀ (J : RelAssignment FairnessLang M section5FairnessFD.definedPreds) (x : M),
      (FixpointDef.fdOpFun section5FairnessFD I J ⟨fairQ, hqMem⟩ ![x] ↔
        ¬ ∃ f : ℕ → M, f 0 = x ∧
          (∀ n, I.RelMap FairnessRel.Edge ![f n, f (n + 1)]) ∧
          (∀ n, ¬ (I.RelMap FairnessRel.La ![f (n + 1)] ∧ J ⟨fairP, hpMem⟩ ![f (n + 1)]))) ∧
      (FixpointDef.fdOpFun section5FairnessFD I J ⟨fairP, hpMem⟩ ![x] ↔
        FixpointDef.fdOpFun section5FairnessFD I J ⟨fairQ, hqMem⟩ ![x]) := by
    intro J x
    have hqStep : FixpointDef.fdOpFun section5FairnessFD I J ⟨fairQ, hqMem⟩ ![x] ↔
        ¬ ∃ f : ℕ → M, f 0 = x ∧
          (∀ n, I.RelMap FairnessRel.Edge ![f n, f (n + 1)]) ∧
          (∀ n, ¬ (I.RelMap FairnessRel.La ![f (n + 1)] ∧ J ⟨fairP, hpMem⟩ ![f (n + 1)])) := by
      have hSub : section5FairnessFD.fdOpFun I J ⟨fairQ, hqMem⟩ ![x] =
          section5InnerLFD.fdVal
            (overrideStructure I (restrictAssign
              (FixpointDef.localPreds_subset_definedPreds section5FairnessFD) J))
            ⟨fairQ, hqInner⟩ ![x] :=
        FixpointDef.fdOpFun_subdef section5FairnessFD_wellFormed I J
          (d := section5InnerLFD) (List.mem_singleton_self _) ⟨fairQ, hqInner⟩ ![x]
      have hLocEq :
          restrictAssign (FixpointDef.localPreds_subset_definedPreds section5FairnessFD) J =
          (fun p xs ↦ ∃ h : p.1.1 = 1, J ⟨fairP, hpMem⟩ ![xs (Fin.cast h.symm 0)]) := by
        funext ⟨p, hp⟩ xs
        have hpEq : p = fairP := (fairFD_local p).mp hp
        rcases p with ⟨n, rel⟩
        have hn : n = 1 := congrArg Sigma.fst hpEq; subst hn
        have hRel : rel = FairnessRel.P := eq_of_heq (Sigma.mk.inj hpEq).2; subst hRel
        have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
        rw [hxs]; exact propext ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [hSub, hLocEq]
      exact fair_inner_val_iff I (fun y ↦ J ⟨fairP, hpMem⟩ ![y]) x
    refine ⟨hqStep, ?_⟩
    rw [FixpointDef.fdOpFun_local I J ⟨fairP, hpMem⟩ hpLoc ![x],
      FixpointDef.fdOpFun_subdef section5FairnessFD_wellFormed I J
        (d := section5InnerLFD) (List.mem_singleton_self _) ⟨fairQ, hqInner⟩ ![x],
      FixpointDef.evalRuleList_iff]
    simp only [List.mem_singleton, exists_eq_left, exists_true_left, Formula.Realize,
      Fin.cast_refl, id_eq, true_and, BoundedFormula.Realize, withRelValuation_relMap]
    have hqNotLoc : fairQ ∉ section5FairnessFD.localPreds := by
      rw [fairFD_local]; intro h; cases h
    have hpw := (FixpointDef.wellFormed_mk ..).mp section5FairnessFD_wellFormed |>.2.2.2.1
    have h1 : ∀ (S : FairnessLang.Structure M), (fun i : Fin 1 ↦
        @Term.realize FairnessLang M S _ (Sum.elim (fun i ↦ ![x] i) (default : Fin 0 → M))
          ((![Term.var (Sum.inl 0)] : Fin 1 → _) i)) = ![x] := fun _ ↦ by
      funext i; fin_cases i; rfl
    rw [h1, overrideRelValuation_of_not_mem _ _ hqNotLoc,
      FixpointDef.applySubdefsVal_of_mem hpw _ _ (List.mem_singleton_self _) hqInner]
  have hValChar : ∀ x : M,
      (FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] ↔ Fair x) ∧
      (FixpointDef.fdVal section5FairnessFD I ⟨fairQ, hqMem⟩ ![x] ↔ Fair x) := by
    have hFix := FixpointDef.fdOpFun_fdVal section5FairnessFD section5FairnessFD_wellFormed I
    have hValGfp : FixpointDef.fdVal section5FairnessFD I =
        (FixpointDef.fdOp section5FairnessFD section5FairnessFD_wellFormed I).gfp :=
      FixpointDef.fdVal_eq_gfp section5FairnessFD section5FairnessFD_wellFormed I rfl
    have hPeqQ : ∀ x : M, FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] ↔
        FixpointDef.fdVal section5FairnessFD I ⟨fairQ, hqMem⟩ ![x] := by
      intro x
      have h1 := (hOpChar (FixpointDef.fdVal section5FairnessFD I) x).2
      rw [hFix] at h1; exact h1
    have hSub : ∀ x : M, Fair x → FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] := by
      let S : RelAssignment FairnessLang M section5FairnessFD.definedPreds :=
        fun p xs ↦ ∃ (h : p.1.1 = 1), Fair (xs (Fin.cast h.symm 0))
      have hFairEdge : ∀ u v, Fair u → I.RelMap FairnessRel.Edge ![u, v] → Fair v := by
        intro u v hu hE g hg0 hgE N
        let g' : ℕ → M := fun n ↦ match n with | 0 => u | k + 1 => g k
        have hg'E : ∀ n, I.RelMap FairnessRel.Edge ![g' n, g' (n + 1)] := fun n ↦ by
          cases n with
          | zero => simpa [g', hg0] using hE
          | succ k => exact hgE k
        rcases hu g' rfl hg'E (N + 1) with ⟨m, hm, hLm⟩
        cases m with
        | zero => omega
        | succ k => exact ⟨k, by omega, hLm⟩
      have hPost : S ≤ FixpointDef.fdOp section5FairnessFD section5FairnessFD_wellFormed I S := by
        intro p xs hxs
        rcases p with ⟨⟨n, rel⟩, hp⟩
        rcases hxs with ⟨hn, hFair⟩; dsimp only at hn; subst hn
        have hxsEq : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
        rw [hxsEq]
        have hQ : FixpointDef.fdOpFun section5FairnessFD I S ⟨fairQ, hqMem⟩ ![xs 0] := by
          refine (hOpChar S (xs 0)).1.mpr ?_
          rintro ⟨f, hf0, hfE, hfAv⟩
          have hAllFair : ∀ k, Fair (f k) := by
            intro k; induction k with
            | zero => rwa [hf0]
            | succ k ih => exact hFairEdge _ _ ih (hfE k)
          rcases hFair f hf0 hfE 1 with ⟨m, hm, hLm⟩
          cases m with
          | zero => omega
          | succ k => exact hfAv k ⟨hLm, rfl, hAllFair (k + 1)⟩
        rcases (fairFD_defined ⟨1, rel⟩).mp hp with hEq | hEq
        · have hRel : rel = FairnessRel.P := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
          rw [FixpointDef.fdOp_apply]
          exact (hOpChar S (xs 0)).2.mpr hQ
        · have hRel : rel = FairnessRel.Q := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
          rw [FixpointDef.fdOp_apply]
          exact hQ
      intro x hx
      rw [hValGfp]
      exact OrderHom.le_gfp (FixpointDef.fdOp section5FairnessFD section5FairnessFD_wellFormed I)
        hPost ⟨fairP, hpMem⟩ ![x] ⟨rfl, hx⟩
    have hSup : ∀ x : M, FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] → Fair x := by
      have hValEdge : ∀ u v, FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![u] →
          I.RelMap FairnessRel.Edge ![u, v] →
          FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![v] := by
        intro u v hu hE
        by_contra hnv
        have hq := (hPeqQ u).mp hu
        rw [← hFix, (hOpChar _ u).1] at hq
        have hqV : ¬ FixpointDef.fdVal section5FairnessFD I ⟨fairQ, hqMem⟩ ![v] :=
          fun h ↦ hnv ((hPeqQ v).mpr h)
        rw [← hFix, (hOpChar _ v).1] at hqV
        push Not at hqV
        rcases hqV with ⟨g, hg0, hgE, hgAv⟩
        apply hq
        let g' : ℕ → M := fun n ↦ match n with | 0 => u | k + 1 => g k
        refine ⟨g', rfl, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n with
          | zero => simpa [g', hg0] using hE
          | succ k => exact hgE k
        · cases n with
          | zero => intro ⟨_, hpV⟩; exact hnv (hg0 ▸ hpV)
          | succ k => intro ⟨hL, hP⟩; exact hgAv k hL hP
      intro x hx f hf0 hfE N
      have hAllP : ∀ k, FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![f k] := by
        intro k; induction k with
        | zero => rwa [hf0]
        | succ k ih => exact hValEdge _ _ ih (hfE k)
      have hqN := (hPeqQ (f N)).mp (hAllP N)
      rw [← hFix, (hOpChar _ (f N)).1] at hqN
      by_contra hNone
      push Not at hNone
      apply hqN
      refine ⟨fun k ↦ f (N + k), rfl, fun k ↦ by simpa [Nat.add_assoc] using hfE (N + k),
        fun k ⟨hLa, _⟩ ↦ hNone (N + (k + 1)) (by omega) hLa⟩
    intro x
    have hP : FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] ↔ Fair x :=
      ⟨hSup x, hSub x⟩
    exact ⟨hP, (hPeqQ x).symm.trans hP⟩
  rw [FixpointDef.models_iff]
  constructor
  · intro hEq
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 := congrFun (congrFun hEq ⟨fairP, hpMem⟩) ![x]
      change I.RelMap FairnessRel.P ![x] =
        FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] at h1
      rw [h1]; exact (hValChar x).1
    · have h1 := congrFun (congrFun hEq ⟨fairP, hpMem⟩) ![x]
      have h2 := congrFun (congrFun hEq ⟨fairQ, hqMem⟩) ![x]
      change I.RelMap FairnessRel.P ![x] =
        FixpointDef.fdVal section5FairnessFD I ⟨fairP, hpMem⟩ ![x] at h1
      change I.RelMap FairnessRel.Q ![x] =
        FixpointDef.fdVal section5FairnessFD I ⟨fairQ, hqMem⟩ ![x] at h2
      rw [h1, h2]; exact (hValChar x).2.trans (hValChar x).1.symm
  · rintro ⟨hP, hQ⟩
    funext ⟨⟨n, rel⟩, hp⟩ xs
    rcases (fairFD_defined ⟨n, rel⟩).mp hp with hEq | hEq
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hRel : rel = FairnessRel.P := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]
      exact propext ((hP (xs 0)).trans (hValChar (xs 0)).1.symm)
    · have hn : n = 1 := congrArg Sigma.fst hEq; subst hn
      have hRel : rel = FairnessRel.Q := eq_of_heq (Sigma.mk.inj hEq).2; subst hRel
      have hxs : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs]
      exact propext (((hQ (xs 0)).trans (hP (xs 0))).trans (hValChar (xs 0)).2.symm)

/-- Non-degenerate 3-state transition-graph witness for Section 5 fairness (`0 ↔ 1`, `2 → 2`,
`La = {0}`): states `0` and `1` are fair (`P` and `Q` hold), while state `2` has an unfair
self-loop (`P 2` fails). -/
@[instance_reducible]
def section5WitnessStruct : FairnessLang.Structure (Fin 3) where
  funMap f _ := PEmpty.elim f
  RelMap R xs :=
    match R with
    | FairnessRel.P => xs 0 = 0 ∨ xs 0 = 1
    | FairnessRel.Q => xs 0 = 0 ∨ xs 0 = 1
    | FairnessRel.La => xs 0 = 0
    | FairnessRel.Edge =>
      (xs 0 = 0 ∧ xs 1 = 1) ∨ (xs 0 = 1 ∧ xs 1 = 0) ∨ (xs 0 = 2 ∧ xs 1 = 2)

/-- `section5WitnessStruct` models `section5FairnessFD` with strict nontriviality (`P 0`, `P 1`,
and `¬ P 2`). -/
theorem section5Fairness_witness_fin3 :
    section5FairnessFD.Models section5WitnessStruct ∧
    section5WitnessStruct.RelMap FairnessRel.P ![0] ∧
    section5WitnessStruct.RelMap FairnessRel.P ![1] ∧
    ¬ section5WitnessStruct.RelMap FairnessRel.P ![2] := by
  refine ⟨(section5FairnessFD_models_iff section5WitnessStruct).mpr ⟨?_, fun _ ↦ Iff.rfl⟩,
    Or.inl rfl, Or.inr rfl, by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide⟩
  intro x
  have hAlt : ∀ f : ℕ → Fin 3,
      (∀ n, section5WitnessStruct.RelMap FairnessRel.Edge ![f n, f (n + 1)]) →
      (f 0 = 0 → ∀ n, f n = if n % 2 = 0 then 0 else 1) ∧
      (f 0 = 1 → ∀ n, f n = if n % 2 = 0 then 1 else 0) := by
    intro f hfE
    constructor
    · intro h0 n
      induction n with
      | zero => simpa using h0
      | succ k ih =>
        have h1 : (f k = 0 ∧ f (k + 1) = 1) ∨ (f k = 1 ∧ f (k + 1) = 0) ∨
            (f k = 2 ∧ f (k + 1) = 2) := hfE k
        rw [ih] at h1
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, hk1, ↓reduceIte] at h1 ⊢
          rcases h1 with ⟨_, hEq⟩ | ⟨hNe, _⟩ | ⟨hNe, _⟩
          · exact hEq
          · exact absurd hNe (by decide)
          · exact absurd hNe (by decide)
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, hk1, ↓reduceIte] at h1 ⊢
          rcases h1 with ⟨hNe, _⟩ | ⟨_, hEq⟩ | ⟨hNe, _⟩
          · exact absurd hNe (by decide)
          · exact hEq
          · exact absurd hNe (by decide)
    · intro h0 n
      induction n with
      | zero => simpa using h0
      | succ k ih =>
        have h1 : (f k = 0 ∧ f (k + 1) = 1) ∨ (f k = 1 ∧ f (k + 1) = 0) ∨
            (f k = 2 ∧ f (k + 1) = 2) := hfE k
        rw [ih] at h1
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, hk1, ↓reduceIte] at h1 ⊢
          rcases h1 with ⟨hNe, _⟩ | ⟨_, hEq⟩ | ⟨hNe, _⟩
          · exact absurd hNe (by decide)
          · exact hEq
          · exact absurd hNe (by decide)
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, hk1, ↓reduceIte] at h1 ⊢
          rcases h1 with ⟨_, hEq⟩ | ⟨hNe, _⟩ | ⟨hNe, _⟩
          · exact hEq
          · exact absurd hNe (by decide)
          · exact absurd hNe (by decide)
  fin_cases x
  · refine ⟨fun _ f hf0 hfE N ↦ ?_, fun _ ↦ Or.inl rfl⟩
    have hForm := (hAlt f hfE).1 hf0
    refine ⟨2 * N, by omega, ?_⟩
    change f (2 * N) = 0
    simp [hForm]
  · refine ⟨fun _ f hf0 hfE N ↦ ?_, fun _ ↦ Or.inr rfl⟩
    have hForm := (hAlt f hfE).2 hf0
    refine ⟨2 * N + 1, by omega, ?_⟩
    change f (2 * N + 1) = 0
    simp [hForm]
  · refine ⟨fun h ↦ absurd h (by change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide),
      fun hFair ↦ ?_⟩
    rcases hFair (fun _ ↦ 2) rfl (fun _ ↦ Or.inr (Or.inr ⟨rfl, rfl⟩)) 0 with ⟨n, _, hLa⟩
    exact absurd hLa (by change ¬ ((2 : Fin 3) = 0); decide)

/-- End-to-end joint witness through **Theorem 4.7** (`theorem_4_7_fofd_to_dl_models_iff`):
the Section 5 FO(FD) fairness theory on `Fin 3` translates to a satisfiable `PC(DL)` theory whose
projection recovers `section5WitnessStruct`. -/
theorem section5Fairness_fofdToDL_witness_fin3 :
    let hfun : ∀ n, IsEmpty (FairnessLang.Functions n) := fun _ ↦ inferInstance
    let T : FOFDTheory FairnessLang := { sentences := ∅, defs := {section5FairnessFD} }
    ∃ Mdl : DLInterp (TheoryAtom (GroundAtom FairnessLang (Fin 3)))
        (TheoryDLVar (GroundAtom FairnessLang (Fin 3))),
      DLTheorySet.Models Mdl (fofdToDL (Fin 3) hfun T) ∧
      modelOfDL (Fin 3) hfun Mdl = section5WitnessStruct := by
  intro hfun T
  have hWF : ∀ D ∈ T.defs, D.WellFormed := by
    intro D hD; simp only [T, Set.mem_singleton_iff] at hD; subst hD
    exact section5FairnessFD_wellFormed
  have hMod : T.Models section5WitnessStruct := by
    rw [FOFDTheory.models_iff]
    refine ⟨by simp [T], ?_⟩
    intro D hD; simp only [T, Set.mem_singleton_iff] at hD; subst hD
    exact section5Fairness_witness_fin3.1
  exact (theorem_4_7_fofd_to_dl_models_iff (Fin 3) hfun T hWF section5WitnessStruct).mp hMod

end Papers.arxiv_1007_3819
