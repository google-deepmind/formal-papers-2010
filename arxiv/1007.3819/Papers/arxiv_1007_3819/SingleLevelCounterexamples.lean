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

public import Papers.arxiv_1007_3819.SingleLevelDL
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Section 4.2 Literal Equations and Depth > 2 Single-Level Reduction

This module provides machine-checked counterexamples witnessing two verified source discrepancies in
Section 4.2 of `arXiv:1007.3819`:

1. **Equations (6) and (8) (`main.tex:407, 417`)**: the literal published formulas include spurious
   middle disjuncts `⋁_{d ∈ BL_def(D, r)} d` and `⋁_{d ∈ BL_def(D, r)} ¬d`, allowing non-models of
   Example 4.3 (`⌊ p ← p ∨ a, ⌈ q ← q ∧ p ⌉ ⌋`) to satisfy the constraints trivially.
2. **Single-level `≥`-relaxation beyond alternating depth 2 (`main.tex:422-441`)**: even after
   repairing Equations (6) and (8), `singleLevelDL` is unsound for both **same-kind depth 2**
   (`⌊ a ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌋`) and **strictly alternating depth 3**
   (`⌊ a ← b, ⌈ b ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌉ ⌋`).

## Main definitions

- `literalEq6`, `literalEq8`: literal formulas of Equations (6) and (8) from `main.tex:407, 417`.

## Main results

- `eq6_eq8_literal_counterexample`: non-model of Example 4.3 satisfying `Comp(D)` and literal
  Equations (6) and (8).
- `singleLevelDL_counterexample_depth2_sameKind`: same-kind depth-2 counterexample to
  `singleLevelDL`.
- `singleLevelDL_counterexample_depth3_alternating`: strictly alternating depth-3 counterexample to
  `singleLevelDL`.
-/

public section

namespace Papers.arxiv_1007_3819

/-- Literal Equation (6) of `main.tex:407` for a disjunctive rule `r` in an LFD (including the
spurious middle disjunct `⋁_{d ∈ BL_def(D, r)} d`). -/
def literalEq6 {α ν : Type*} (var : α → ν) (isDef : α → Bool) (r : DefNFRule α) :
    DLFormula α ν :=
  let ds := r.lits.filter fun l ↦ isDef l.atom
  let os := r.lits.filter fun l ↦ !isDef l.atom
  .imp (.atom r.head)
    (.or (dlGtMinPos var r.head ds)
      (.or (DLFormula.bigOr (ds.map DLFormula.ofLit))
        (DLFormula.bigOr (os.map DLFormula.ofLit))))

/-- Literal Equation (8) of `main.tex:417` for a conjunctive rule `r` in a GFD (including the
spurious middle disjunct `⋁_{d ∈ BL_def(D, r)} ¬d`). -/
def literalEq8 {α ν : Type*} (var : α → ν) (isDef : α → Bool) (r : DefNFRule α) :
    DLFormula α ν :=
  let ds := r.lits.filter fun l ↦ isDef l.atom
  let os := r.lits.filter fun l ↦ !isDef l.atom
  .imp (.not (.atom r.head))
    (.or (dlGtMinNeg var r.head ds)
      (.or (DLFormula.bigOr (ds.map fun d ↦ .not (.ofLit d)))
        (DLFormula.bigOr (os.map fun o ↦ .not (.ofLit o)))))

/-! ### Compact Helpers for Positive Finite Examples -/

private theorem mem_definedAtoms_iff_allRules {α : Type*} (D : DefNFFD α) (a : α) :
    a ∈ D.toPropFD.definedAtoms ↔ ∃ r ∈ D.allRules, r.head = a := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk, DefNFFD.allRules_mk]
    simp only [List.mem_map, List.mem_append, List.mem_flatten]
    constructor
    · rintro (⟨_, ⟨r, hr, rfl⟩, hhd⟩ | ⟨_, ⟨d, hd, rfl⟩, hmem⟩)
      · exact ⟨r, Or.inl hr, (DefNFRule.toPropRule_head r).symm.trans hhd⟩
      · rcases (ih d hd).mp hmem with ⟨r, hr, rfl⟩
        exact ⟨r, Or.inr ⟨d.allRules, ⟨d, hd, rfl⟩, hr⟩, rfl⟩
    · rintro ⟨r, hr | ⟨_, ⟨d, hd, rfl⟩, hr⟩, rfl⟩
      · exact Or.inl ⟨r.toPropRule, ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r⟩
      · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, (ih d hd).mpr ⟨r, hr, rfl⟩⟩

private theorem noNeg_of_all_pos {α : Type*} (D : DefNFFD α)
    (hPos : ∀ r ∈ D.allRules, ∀ l ∈ r.lits, l.isPos = true) (a : α) :
    ¬ D.toPropFD.OccursWithPol false a := by
  induction D using DefNFFD.ind with
  | hmk k rs ds ih =>
    intro hocc
    rw [DefNFFD.toPropFD_mk, PropFD.occursWithPol_mk] at hocc
    rcases hocc with ⟨_, hr', hpol⟩ | ⟨_, hd', hocc'⟩
    · rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rw [DefNFRule.toPropRule_occursWithPol] at hpol
      rcases hpol with ⟨l, hl, hp, _⟩
      have h1 := hPos r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) l hl
      rw [h1] at hp; exact Bool.false_ne_true hp
    · rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      refine ih d hd (fun r hr l hl ↦ hPos r ?_ l hl) hocc'
      rw [DefNFFD.allRules_mk]
      exact List.mem_append_right _
        (List.mem_flatten.mpr ⟨d.allRules, List.mem_map.mpr ⟨d, hd, rfl⟩, hr⟩)

private theorem flat_wellFormed_of_pos {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (hPos : ∀ r ∈ rs, ∀ l ∈ r.lits, l.isPos = true)
    (hNodup : (rs.map DefNFRule.head).Nodup) :
    (DefNFFD.mk k rs []).WellFormed := by
  rw [DefNFFD.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · rw [DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro a _ hocc
    rw [← DefNFFD.toPropFD_mk] at hocc
    exact noNeg_of_all_pos (.mk k rs []) (by
      intro r hr l hl
      rw [DefNFFD.allRules_mk, List.map_nil, List.flatten_nil, List.append_nil] at hr
      exact hPos r hr l hl) a hocc
  · rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, DefNFFD.allRules_mk, List.map_nil,
      List.flatten_nil, List.append_nil, List.map_map]
    simpa only [Function.comp_def, DefNFRule.toPropRule_head] using hNodup

private theorem single_sub_wellFormed_of_pos {α : Type*} (k : FixpointKind)
    (rs : List (DefNFRule α)) (d : DefNFFD α) (hdWF : d.WellFormed)
    (hPos : ∀ r ∈ (DefNFFD.mk k rs [d]).allRules, ∀ l ∈ r.lits, l.isPos = true)
    (hNodup : ((DefNFFD.mk k rs [d]).allRules.map DefNFRule.head).Nodup)
    (hDisj : ∀ r ∈ rs, r.head ∉ d.toPropFD.definedAtoms)
    (hOpen : ∀ x, x ∈ d.toPropFD.openAtoms →
      x ∉ (DefNFFD.mk k rs [d]).toPropFD.definedAtoms ∨ ∃ r ∈ rs, r.head = x) :
    (DefNFFD.mk k rs [d]).WellFormed := by
  rw [DefNFFD.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · rw [DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
    refine ⟨?_, ?_, ?_, by simp, ?_⟩
    · intro d' hd'
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hd'
      subst hd'; exact DefNFFD.wellFormed_toPropFD hdWF
    · intro a _ hocc
      rw [← DefNFFD.toPropFD_mk] at hocc
      exact noNeg_of_all_pos (.mk k rs [d]) hPos a hocc
    · intro d' hd'
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hd'
      subst hd'
      rw [Set.disjoint_left]
      intro x hxL hxD
      rw [PropFD.mem_localAtoms_mk] at hxL
      rcases hxL with ⟨_, hr', hhd⟩
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rw [DefNFRule.toPropRule_head] at hhd
      subst hhd
      exact hDisj r hr hxD
    · intro d' hd'
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hd'
      subst hd'
      intro x hx
      rcases hOpen x hx with hnd | ⟨r, hr, rfl⟩
      · left
        rw [PropFD.mem_openAtoms_iff, PropFD.occursAtom_mk]
        exact ⟨Or.inr ⟨d.toPropFD, by simp, ((PropFD.mem_openAtoms_iff ..).mp hx).1⟩,
          fun h ↦ hnd ((congrArg PropFD.definedAtoms (DefNFFD.toPropFD_mk ..)).symm ▸ h)⟩
      · right
        rw [PropFD.mem_localAtoms_mk]
        exact ⟨r.toPropRule, List.mem_map.mpr ⟨r, hr, rfl⟩, DefNFRule.toPropRule_head r⟩
  · rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, List.map_map]
    simpa only [Function.comp_def, DefNFRule.toPropRule_head] using hNodup

/-! ### Counterexample 1: Literal Equations (6) & (8) (`main.tex:407, 417`) -/

/-- Counterexample witnessing the typographical bug in Equations (6) and (8) (`main.tex:407, 417`):
on Example 4.3 (`⌊ p ← p ∨ a, ⌈ q ← q ∧ p ⌉ ⌋`), the non-model `I = {a ↦ False, p ↦ True,
q ↦ False}` satisfies `Comp(D)` and both literal Equations (6) and (8) with all levels `0`, yet
does NOT model `D`. -/
theorem eq6_eq8_literal_counterexample :
    ∃ (D : DefNFFD (Fin 3)) (I : Fin 3 → Prop) (v : (Bool × Fin 3) → ℤ),
      D.WellFormed ∧
      D.IsAltDepthLeTwo ∧
      (∀ φ ∈ D.toPropFD.completion, φ.eval I) ∧
      (literalEq6 (fun a ↦ (false, a)) (fun a ↦ a != 0)
        ⟨1, .disj, [.pos 1, .pos 0]⟩).eval ⟨I, v⟩ ∧
      (literalEq8 (fun a ↦ (true, a)) (fun a ↦ a == 2)
        ⟨2, .conj, [.pos 2, .pos 1]⟩).eval ⟨I, v⟩ ∧
      ¬ D.Models I := by
  let r_p : DefNFRule (Fin 3) := ⟨1, .disj, [.pos 1, .pos 0]⟩
  let r_q : DefNFRule (Fin 3) := ⟨2, .conj, [.pos 2, .pos 1]⟩
  let dq : DefNFFD (Fin 3) := .mk .gfp [r_q] []
  let D : DefNFFD (Fin 3) := .mk .lfp [r_p] [dq]
  let I : Fin 3 → Prop := fun x ↦ x = 1
  let v : (Bool × Fin 3) → ℤ := fun _ ↦ 0
  have hdqDef : ∀ x, x ∈ dq.toPropFD.definedAtoms ↔ x = 2 := by
    intro x
    rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [r_q, eq_comm]
  have hDDef : ∀ x, x ∈ D.toPropFD.definedAtoms ↔ x = 1 ∨ x = 2 := by
    intro x
    rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [dq, DefNFFD.allRules_mk, r_p, r_q, eq_comm]
  have hWFq : dq.WellFormed := flat_wellFormed_of_pos .gfp [r_q]
    (by
      intro r hr l hl
      simp only [List.mem_singleton] at hr; subst hr
      simp only [r_q, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact Lit.isPos_pos _)
    (by simp [r_q])
  have hWF : D.WellFormed := single_sub_wellFormed_of_pos .lfp [r_p] dq hWFq
    (by
      intro r hr l hl
      rw [DefNFFD.allRules_mk] at hr
      simp only [dq, DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · simp only [r_p, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_q, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _)
    (by simp [DefNFFD.allRules_mk, dq, r_p, r_q])
    (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      rw [hdqDef]; decide)
    (by
      intro x hx
      have hxnd := ((PropFD.mem_openAtoms_iff ..).mp hx).2
      rw [hdqDef] at hxnd
      fin_cases x
      · left; rw [hDDef]; decide
      · right; exact ⟨r_p, by simp, rfl⟩
      · exact False.elim (hxnd rfl))
  have hAlt : D.IsAltDepthLeTwo := by
    rw [DefNFFD.isAltDepthLeTwo_mk]
    intro d hd; simp only [List.mem_singleton] at hd; subst hd
    exact ⟨by rw [DefNFFD.kind_mk]; decide, by rw [DefNFFD.subdefs_mk]⟩
  refine ⟨D, I, v, hWF, hAlt, ?_, ?_, ?_, ?_⟩
  · rw [DefNFFD.completion_iff_rules D I]
    intro r hr
    rw [DefNFFD.allRules_mk] at hr
    simp only [dq, DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [DefNFRule.eval_disj]; simp [r_p, I, Lit.eval_pos]
    · rw [DefNFRule.eval_conj]; simp [r_q, I, Lit.eval_pos]
  · simp [literalEq6, dlGtMinPos_eval, I, Lit.eval_pos, Lit.atom_pos]
  · simp [literalEq8, dlGtMinNeg_eval, I, Lit.eval_pos, Lit.atom_pos]
  · intro hM
    have h1Def : (1 : Fin 3) ∈ D.toPropFD.definedAtoms := (hDDef 1).mpr (Or.inl rfl)
    have h1 : (⟨1, h1Def⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
      ((PropFD.models_iff I D.toPropFD).mp ((DefNFFD.models_iff I D).mp hM) ⟨1, h1Def⟩).mp rfl
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    rw [PropFD.val_eq_lfp _ hWFp I (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])] at h1
    let S0 : Set D.toPropFD.definedAtoms := ∅
    have hle : OrderHom.lfp (D.toPropFD.op hWFp I) ≤ S0 := by
      apply OrderHom.lfp_le
      rintro ⟨x, hx⟩ hmem
      rw [PropFD.op_apply] at hmem
      rcases (hDDef x).mp hx with rfl | rfl
      · have hxL : (1 : Fin 3) ∈ D.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          exact ⟨r_p.toPropRule, by simp, DefNFRule.toPropRule_head r_p⟩
        rw [DefNFFD.opFun_local I S0 ⟨1, hx⟩ hxL] at hmem
        change PropFD.evalRuleList _ _ r_p.head at hmem
        rw [DefNFFD.evalRuleList_unique hWF _ (by simp), DefNFRule.eval_disj] at hmem
        rcases hmem with ⟨l, hl, hlEv⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rw [Lit.eval_pos, PropFD.overrideVal_of_mem _ _ hxL, PropFD.mem_restrictSet] at hlEv
          exact hlEv
        · have h0L : (0 : Fin 3) ∉ D.toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            simp [DefNFRule.toPropRule_head, r_p]
          have h0Sub : ∀ d' ∈ [dq.toPropFD], (0 : Fin 3) ∉ d'.definedAtoms := by
            intro d' hd'; simp only [List.mem_singleton] at hd'; subst hd'
            rw [hdqDef]; decide
          rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h0L, List.map_cons, List.map_nil,
            PropFD.applySubdefsVal_of_not_mem _ _ _ h0Sub] at hlEv
          exact (by decide : (0 : Fin 3) ≠ 1) hlEv
      · have h2d : (2 : Fin 3) ∈ dq.toPropFD.definedAtoms := (hdqDef 2).mpr rfl
        rw [DefNFFD.opFun_subdef hWF I S0 (by simp) ⟨2, h2d⟩ hx] at hmem
        rw [← PropFD.op_val dq.toPropFD (DefNFFD.wellFormed_toPropFD hWFq),
          PropFD.op_apply] at hmem
        have h2L : (2 : Fin 3) ∈ dq.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          exact ⟨r_q.toPropRule, by simp, DefNFRule.toPropRule_head r_q⟩
        rw [DefNFFD.opFun_local _ _ ⟨2, h2d⟩ h2L] at hmem
        change PropFD.evalRuleList _ _ r_q.head at hmem
        rw [DefNFFD.evalRuleList_unique hWFq _ (by simp), DefNFRule.eval_conj] at hmem
        have h1ev := hmem (.pos 1) (by simp)
        have h1L : (1 : Fin 3) ∉ dq.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          simp [DefNFRule.toPropRule_head, r_q]
        have h1LD : (1 : Fin 3) ∈ D.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          exact ⟨r_p.toPropRule, by simp, DefNFRule.toPropRule_head r_p⟩
        rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h1L, List.map_nil,
          PropFD.applySubdefsVal_of_not_mem _ _ _ (by simp),
          PropFD.overrideVal_of_mem _ _ h1LD, PropFD.mem_restrictSet] at h1ev
        exact h1ev
    exact hle h1

/-! ### Counterexample 2: Same-Kind Depth 2 (`main.tex:422-441`) -/

/-- Counterexample witnessing unsoundness of the single-level `≥`-relaxation at **same-kind
depth 2** (`⌊ a ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌋`, `main.tex:422-441`): `I = {a, c, d ↦ True}`
satisfies the repaired `singleLevelDL D` via `l_D(a) = 1, l_D(c) = l_D(d) = 0, l_{Δ'}(c) = 0,
l_{Δ'}(d) = 1`, yet `¬ D.Models I` (since the unique model is `∅`). -/
theorem singleLevelDL_counterexample_depth2_sameKind :
    ∃ (D : DefNFFD (Fin 3)) (I : Fin 3 → Prop) (v : SingleDLVar (Fin 3) → ℤ),
      D.WellFormed ∧
      DLTheory.Models ⟨I, v⟩ (singleLevelDL D) ∧
      ¬ D.Models I := by
  let r_a : DefNFRule (Fin 3) := ⟨0, .conj, [.pos 1]⟩
  let r_c : DefNFRule (Fin 3) := ⟨1, .disj, [.pos 2, .pos 0]⟩
  let r_d : DefNFRule (Fin 3) := ⟨2, .conj, [.pos 1]⟩
  let Δ' : DefNFFD (Fin 3) := .mk .lfp [r_c, r_d] []
  let D : DefNFFD (Fin 3) := .mk .lfp [r_a] [Δ']
  let I : Fin 3 → Prop := fun _ ↦ True
  let v : SingleDLVar (Fin 3) → ℤ := fun x ↦
    match x with
    | none => 0
    | some ([], 0) => 1
    | some ([], 1) => 0
    | some ([], 2) => 0
    | some ([0], 1) => 0
    | some ([0], 2) => 1
    | some _ => 0
  have hΔ'Def : ∀ x, x ∈ Δ'.toPropFD.definedAtoms ↔ x = 1 ∨ x = 2 := by
    intro x
    rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [r_c, r_d, eq_comm]
  have hDDef : ∀ x, x ∈ D.toPropFD.definedAtoms ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x
    rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [Δ', DefNFFD.allRules_mk, r_a, r_c, r_d, eq_comm]
  have hWF' : Δ'.WellFormed := flat_wellFormed_of_pos .lfp [r_c, r_d]
    (by
      intro r hr l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [r_c, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_d, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _)
    (by simp [r_c, r_d])
  have hWF : D.WellFormed := single_sub_wellFormed_of_pos .lfp [r_a] Δ' hWF'
    (by
      intro r hr l hl
      rw [DefNFFD.allRules_mk] at hr
      simp only [Δ', DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [r_a, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _
      · simp only [r_c, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_d, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _)
    (by simp [DefNFFD.allRules_mk, Δ', r_a, r_c, r_d])
    (by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      rw [hΔ'Def]; decide)
    (by
      intro x hx
      have hxnd := ((PropFD.mem_openAtoms_iff ..).mp hx).2
      rw [hΔ'Def] at hxnd
      fin_cases x
      · right; exact ⟨r_a, by simp, rfl⟩
      · exact False.elim (hxnd (Or.inl rfl))
      · exact False.elim (hxnd (Or.inr rfl)))
  refine ⟨D, I, v, hWF, ?_, ?_⟩
  · rw [singleLevelDL_models_iff]
    refine ⟨?_, ?_⟩
    · rw [DefNFFD.completion_iff_rules D I]
      intro r hr
      rw [DefNFFD.allRules_mk] at hr
      simp only [Δ', DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [DefNFRule.eval_conj]; simp [I, Lit.eval_pos]
      · rw [DefNFRule.eval_disj]; simp [I, Lit.eval_pos]
      · rw [DefNFRule.eval_conj]; simp [I, Lit.eval_pos]
    · rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
        intro h _ hnh; exact False.elim (hnh trivial)
      · rw [DLTheory.models_iff]
        intro φ hφ
        simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hφ
        subst hφ
        rw [singleLevelRuleFormula_lfp_eval [] true _ r_a ⟨I, v⟩]
        intro _ l hl _ _
        simp only [r_a, List.mem_singleton] at hl
        subst hl; simp [r_a, Lit.atom_pos, v]
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, Δ', DefNFFD.allRules_mk, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl
        · rw [singleLevelRuleFormula_lfp_eval [] false _ r_c ⟨I, v⟩]
          intro _
          right
          refine ⟨.pos 2, by simp [r_c], ?_, by simp [Lit.eval_pos, I],
            by simp [r_c, Lit.atom_pos, v]⟩
          rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList, Lit.atom_pos]
          exact (hDDef 2).mpr (Or.inr (Or.inr rfl))
        · rw [singleLevelRuleFormula_lfp_eval [] false _ r_d ⟨I, v⟩]
          intro _ l hl _ _
          simp only [r_d, List.mem_singleton] at hl
          subst hl; simp [r_d, Lit.atom_pos, v]
      · simp only [List.zipIdx, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.nil_append]
        rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
          DLTheory.models_append]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
          intro h _ hnh; exact False.elim (hnh trivial)
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [singleLevelRuleFormula_lfp_eval [0] true _ r_c ⟨I, v⟩]
            intro _
            left
            refine ⟨.pos 0, by simp [r_c], ?_, by simp [Lit.eval_pos, I]⟩
            rw [decide_eq_false_iff_not, DefNFFD.mem_definedAtomsList, Lit.atom_pos, hΔ'Def]
            decide
          · rw [singleLevelRuleFormula_lfp_eval [0] true _ r_d ⟨I, v⟩]
            intro _ l hl _ _
            simp only [r_d, List.mem_singleton] at hl
            subst hl; simp [r_d, Lit.atom_pos, v]
        · rw [DLTheory.models_iff]; simp
        · rw [DLTheory.models_iff]; simp
  · intro hM
    have h0Def : (0 : Fin 3) ∈ D.toPropFD.definedAtoms := (hDDef 0).mpr (Or.inl rfl)
    have h0 : (⟨0, h0Def⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
      ((PropFD.models_iff I D.toPropFD).mp ((DefNFFD.models_iff I D).mp hM) ⟨0, h0Def⟩).mp trivial
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    rw [PropFD.val_eq_lfp _ hWFp I (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])] at h0
    let S0 : Set D.toPropFD.definedAtoms := ∅
    have hle : OrderHom.lfp (D.toPropFD.op hWFp I) ≤ S0 := by
      apply OrderHom.lfp_le
      have hSubEmpty : Δ'.toPropFD.val (PropFD.overrideVal I
          (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) S0)) = ∅ := by
        rw [PropFD.val_eq_lfp _ (DefNFFD.wellFormed_toPropFD hWF') _
          (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])]
        apply le_antisymm _ bot_le
        apply OrderHom.lfp_le
        rintro ⟨x, hx⟩ hmem
        rw [PropFD.op_apply] at hmem
        have hxL : x ∈ Δ'.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          simpa using hx
        rw [DefNFFD.opFun_local _ _ ⟨x, hx⟩ hxL, PropFD.evalRuleList_iff] at hmem
        rcases hmem with ⟨_, hr', _, hbd⟩
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with ⟨_, rfl | rfl, rfl⟩
        · rw [DefNFRule.toPropRule_eval, DefNFRule.eval_disj] at hbd
          rcases hbd with ⟨l, hl, hlEv⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · have h2L : (2 : Fin 3) ∈ Δ'.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              exact ⟨r_d.toPropRule, by simp, DefNFRule.toPropRule_head r_d⟩
            rw [Lit.eval_pos, PropFD.overrideVal_of_mem _ _ h2L, PropFD.mem_restrictSet] at hlEv
            exact hlEv
          · have h0NotL' : (0 : Fin 3) ∉ Δ'.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              simp [DefNFRule.toPropRule_head, r_c, r_d]
            have h0LD : (0 : Fin 3) ∈ D.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              exact ⟨r_a.toPropRule, by simp, DefNFRule.toPropRule_head r_a⟩
            rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h0NotL', List.map_nil,
              PropFD.applySubdefsVal_of_not_mem _ _ _ (by simp),
              PropFD.overrideVal_of_mem _ _ h0LD, PropFD.mem_restrictSet] at hlEv
            exact hlEv
        · rw [DefNFRule.toPropRule_eval, DefNFRule.eval_conj] at hbd
          have h1ev := hbd (.pos 1) (by simp)
          have h1L : (1 : Fin 3) ∈ Δ'.toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            exact ⟨r_c.toPropRule, by simp, DefNFRule.toPropRule_head r_c⟩
          rw [Lit.eval_pos, PropFD.overrideVal_of_mem _ _ h1L, PropFD.mem_restrictSet] at h1ev
          exact h1ev
      rintro ⟨x, hx⟩ hmem
      rw [PropFD.op_apply] at hmem
      by_cases hxL : x ∈ D.toPropFD.localAtoms
      · have hx0 : x = 0 := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk] at hxL
          simp only [List.mem_map, List.mem_singleton, exists_eq_left, r_a] at hxL
          rcases hxL with ⟨_, rfl, hx0⟩
          rw [DefNFRule.toPropRule_head] at hx0
          exact hx0.symm
        subst hx0
        rw [DefNFFD.opFun_local I S0 ⟨0, hx⟩ hxL] at hmem
        change PropFD.evalRuleList _ _ r_a.head at hmem
        rw [DefNFFD.evalRuleList_unique hWF _ (by simp), DefNFRule.eval_conj] at hmem
        have h1ev := hmem (.pos 1) (by simp)
        have h1NotL : (1 : Fin 3) ∉ D.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          simp [DefNFRule.toPropRule_head, r_a]
        have h1Sub : (1 : Fin 3) ∈ Δ'.toPropFD.definedAtoms := (hΔ'Def 1).mpr (Or.inl rfl)
        rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h1NotL, List.map_cons, List.map_nil,
          PropFD.applySubdefsVal_of_mem (by simp) _ _ (by simp) h1Sub, hSubEmpty] at h1ev
        exact h1ev
      · have hxd : x ∈ Δ'.toPropFD.definedAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx
          rcases hx with h1 | ⟨_, hdM, hxd⟩
          · exact False.elim (hxL (by rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]; exact h1))
          · simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hdM
            subst hdM; exact hxd
        rw [DefNFFD.opFun_subdef hWF I S0 (by simp) ⟨x, hxd⟩ hx, hSubEmpty] at hmem
        exact hmem
    exact hle h0

/-! ### Counterexample 3: Strictly Alternating Depth 3 (`main.tex:422-441`) -/

/-- Counterexample witnessing unsoundness of the single-level `≥`-relaxation at **strictly
alternating depth 3** (`⌊ a ← b, ⌈ b ← c, ⌊ c ← d ∨ a, d ← c ⌋ ⌉ ⌋`, `main.tex:422-441`):
`I = {a, b, c, d ↦ True}` satisfies the repaired `singleLevelDL D` via
`l_D(a) = 1, l_D(b) = l_D(c) = l_D(d) = 0, l_{G₁} ≡ 0, l_{Δ₂}(c) = 0, l_{Δ₂}(d) = 1`, yet
`¬ D.Models I` (since the unique model is `∅`). -/
theorem singleLevelDL_counterexample_depth3_alternating :
    ∃ (D : DefNFFD (Fin 4)) (I : Fin 4 → Prop) (v : SingleDLVar (Fin 4) → ℤ),
      D.WellFormed ∧
      DLTheory.Models ⟨I, v⟩ (singleLevelDL D) ∧
      ¬ D.Models I := by
  let r_a : DefNFRule (Fin 4) := ⟨0, .conj, [.pos 1]⟩
  let r_b : DefNFRule (Fin 4) := ⟨1, .conj, [.pos 2]⟩
  let r_c : DefNFRule (Fin 4) := ⟨2, .disj, [.pos 3, .pos 0]⟩
  let r_d : DefNFRule (Fin 4) := ⟨3, .conj, [.pos 2]⟩
  let Δ₂ : DefNFFD (Fin 4) := .mk .lfp [r_c, r_d] []
  let G₁ : DefNFFD (Fin 4) := .mk .gfp [r_b] [Δ₂]
  let D : DefNFFD (Fin 4) := .mk .lfp [r_a] [G₁]
  let I : Fin 4 → Prop := fun _ ↦ True
  let v : SingleDLVar (Fin 4) → ℤ := fun x ↦
    match x with
    | none => 0
    | some ([], 0) => 1
    | some ([], _) => 0
    | some ([0], _) => 0
    | some ([0, 0], 2) => 0
    | some ([0, 0], 3) => 1
    | some _ => 0
  have hΔ₂Def : ∀ x, x ∈ Δ₂.toPropFD.definedAtoms ↔ x = 2 ∨ x = 3 := by
    intro x; rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]; simp [r_c, r_d, eq_comm]
  have hG₁Def : ∀ x, x ∈ G₁.toPropFD.definedAtoms ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x; rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [Δ₂, DefNFFD.allRules_mk, r_b, r_c, r_d, eq_comm]
  have hDDef : ∀ x, x ∈ D.toPropFD.definedAtoms ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x; rw [mem_definedAtoms_iff_allRules, DefNFFD.allRules_mk]
    simp [G₁, Δ₂, DefNFFD.allRules_mk, r_a, r_b, r_c, r_d, eq_comm]
  have hWF2 : Δ₂.WellFormed := flat_wellFormed_of_pos .lfp [r_c, r_d]
    (by
      intro r hr l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [r_c, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_d, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _)
    (by simp [r_c, r_d])
  have hWF1 : G₁.WellFormed := single_sub_wellFormed_of_pos .gfp [r_b] Δ₂ hWF2
    (by
      intro r hr l hl
      rw [DefNFFD.allRules_mk] at hr
      simp only [Δ₂, DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [r_b, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _
      · simp only [r_c, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_d, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _)
    (by simp [DefNFFD.allRules_mk, Δ₂, r_b, r_c, r_d])
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [hΔ₂Def]; decide)
    (by
      intro x hx
      have hxnd := ((PropFD.mem_openAtoms_iff ..).mp hx).2
      rw [hΔ₂Def] at hxnd
      fin_cases x
      · left; rw [hG₁Def]; decide
      · right; exact ⟨r_b, by simp, rfl⟩
      · exact False.elim (hxnd (Or.inl rfl))
      · exact False.elim (hxnd (Or.inr rfl)))
  have hWF : D.WellFormed := single_sub_wellFormed_of_pos .lfp [r_a] G₁ hWF1
    (by
      intro r hr l hl
      rw [DefNFFD.allRules_mk] at hr
      simp only [G₁, Δ₂, DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [r_a, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _
      · simp only [r_b, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _
      · simp only [r_c, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact Lit.isPos_pos _
      · simp only [r_d, List.mem_singleton] at hl; subst hl; exact Lit.isPos_pos _)
    (by simp [DefNFFD.allRules_mk, G₁, Δ₂, r_a, r_b, r_c, r_d])
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [hG₁Def]; decide)
    (by
      intro x hx
      have hxnd := ((PropFD.mem_openAtoms_iff ..).mp hx).2
      rw [hG₁Def] at hxnd
      fin_cases x
      · right; exact ⟨r_a, by simp, rfl⟩
      · exact False.elim (hxnd (Or.inl rfl))
      · exact False.elim (hxnd (Or.inr (Or.inl rfl)))
      · exact False.elim (hxnd (Or.inr (Or.inr rfl))))
  refine ⟨D, I, v, hWF, ?_, ?_⟩
  · rw [singleLevelDL_models_iff]
    refine ⟨?_, ?_⟩
    · rw [DefNFFD.completion_iff_rules D I]
      intro r hr
      rw [DefNFFD.allRules_mk] at hr
      simp only [G₁, Δ₂, DefNFFD.allRules_mk, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [DefNFRule.eval_conj]; simp [I, Lit.eval_pos]
      · rw [DefNFRule.eval_conj]; simp [I, Lit.eval_pos]
      · rw [DefNFRule.eval_disj]; simp [I, Lit.eval_pos]
      · rw [DefNFRule.eval_conj]; simp [I, Lit.eval_pos]
    · rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
        intro h _ hnh; exact False.elim (hnh trivial)
      · rw [DLTheory.models_iff]
        intro φ hφ
        simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hφ
        subst hφ
        rw [singleLevelRuleFormula_lfp_eval [] true _ r_a ⟨I, v⟩]
        intro _ l hl _ _
        simp only [r_a, List.mem_singleton] at hl
        subst hl; simp [r_a, Lit.atom_pos, v]
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, G₁, Δ₂, DefNFFD.allRules_mk, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [singleLevelRuleFormula_lfp_eval [] false _ r_b ⟨I, v⟩]
          intro _ l hl _ _
          simp only [r_b, List.mem_singleton] at hl
          subst hl; simp [r_b, Lit.atom_pos, v]
        · rw [singleLevelRuleFormula_lfp_eval [] false _ r_c ⟨I, v⟩]
          intro _
          right
          refine ⟨.pos 3, by simp [r_c], ?_, by simp [Lit.eval_pos, I],
            by simp [r_c, Lit.atom_pos, v]⟩
          rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList, Lit.atom_pos]
          exact (hDDef 3).mpr (Or.inr (Or.inr (Or.inr rfl)))
        · rw [singleLevelRuleFormula_lfp_eval [] false _ r_d ⟨I, v⟩]
          intro _ l hl _ _
          simp only [r_d, List.mem_singleton] at hl
          subst hl; simp [r_d, Lit.atom_pos, v]
      · simp only [List.zipIdx, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.nil_append]
        rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
          DLTheory.models_append]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
          intro h _ _; simp [v]
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
          simp only [List.mem_singleton] at hr; subst hr
          rw [singleLevelRuleFormula_gfp_eval [0] true _ r_b ⟨I, v⟩]
          intro hnf; exact False.elim (hnf trivial)
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, Δ₂, DefNFFD.allRules_mk, List.mem_cons, List.not_mem_nil,
            or_false] at hr
          rcases hr with rfl | rfl
          · rw [singleLevelRuleFormula_gfp_eval [0] false _ r_c ⟨I, v⟩]
            intro hnf; exact False.elim (hnf trivial)
          · rw [singleLevelRuleFormula_gfp_eval [0] false _ r_d ⟨I, v⟩]
            intro hnf; exact False.elim (hnf trivial)
        · simp only [List.zipIdx, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.cons_append, List.nil_append]
          rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
            DLTheory.models_append]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
            intro h _ hnh; exact False.elim (hnh trivial)
          · rw [DLTheory.models_iff]
            intro φ hφ
            rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [singleLevelRuleFormula_lfp_eval [0, 0] true _ r_c ⟨I, v⟩]
              intro _
              left
              refine ⟨.pos 0, by simp [r_c], ?_, by simp [Lit.eval_pos, I]⟩
              rw [decide_eq_false_iff_not, DefNFFD.mem_definedAtomsList, Lit.atom_pos, hΔ₂Def]
              decide
            · rw [singleLevelRuleFormula_lfp_eval [0, 0] true _ r_d ⟨I, v⟩]
              intro _ l hl _ _
              simp only [r_d, List.mem_singleton] at hl
              subst hl; simp [r_d, Lit.atom_pos, v]
          · rw [DLTheory.models_iff]; simp
          · rw [DLTheory.models_iff]; simp
  · intro hM
    have h0Def : (0 : Fin 4) ∈ D.toPropFD.definedAtoms := (hDDef 0).mpr (Or.inl rfl)
    have h0 : (⟨0, h0Def⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
      ((PropFD.models_iff I D.toPropFD).mp ((DefNFFD.models_iff I D).mp hM) ⟨0, h0Def⟩).mp trivial
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    have hWF1p := DefNFFD.wellFormed_toPropFD hWF1
    have hWF2p := DefNFFD.wellFormed_toPropFD hWF2
    rw [PropFD.val_eq_lfp _ hWFp I (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])] at h0
    let S0 : Set D.toPropFD.definedAtoms := ∅
    have hle : OrderHom.lfp (D.toPropFD.op hWFp I) ≤ S0 := by
      apply OrderHom.lfp_le
      let J0 := PropFD.overrideVal I
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) S0)
      have hSub2Empty : ∀ (X : Set G₁.toPropFD.definedAtoms),
          Δ₂.toPropFD.val (PropFD.overrideVal J0
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X)) = ∅ := by
        intro X
        rw [PropFD.val_eq_lfp _ hWF2p _ (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk])]
        apply le_antisymm _ bot_le
        apply OrderHom.lfp_le
        rintro ⟨x, hx⟩ hmem
        rw [PropFD.op_apply] at hmem
        have hxL : x ∈ Δ₂.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          simpa using hx
        rw [DefNFFD.opFun_local _ _ ⟨x, hx⟩ hxL, PropFD.evalRuleList_iff] at hmem
        rcases hmem with ⟨_, hr', _, hbd⟩
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with ⟨_, rfl | rfl, rfl⟩
        · rw [DefNFRule.toPropRule_eval, DefNFRule.eval_disj] at hbd
          rcases hbd with ⟨l, hl, hlEv⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · have h3L : (3 : Fin 4) ∈ Δ₂.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              exact ⟨r_d.toPropRule, by simp, DefNFRule.toPropRule_head r_d⟩
            rw [Lit.eval_pos, PropFD.overrideVal_of_mem _ _ h3L, PropFD.mem_restrictSet] at hlEv
            exact hlEv
          · have h0NotL2 : (0 : Fin 4) ∉ Δ₂.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              simp [DefNFRule.toPropRule_head, r_c, r_d]
            have h0NotL1 : (0 : Fin 4) ∉ G₁.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              simp [DefNFRule.toPropRule_head, r_b]
            have h0LD : (0 : Fin 4) ∈ D.toPropFD.localAtoms := by
              rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
              exact ⟨r_a.toPropRule, by simp, DefNFRule.toPropRule_head r_a⟩
            rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h0NotL2, List.map_nil,
              PropFD.applySubdefsVal_of_not_mem _ _ _ (by simp),
              PropFD.overrideVal_of_not_mem _ _ h0NotL1] at hlEv
            dsimp only [J0] at hlEv
            rw [PropFD.overrideVal_of_mem _ _ h0LD, PropFD.mem_restrictSet] at hlEv
            exact hlEv
        · rw [DefNFRule.toPropRule_eval, DefNFRule.eval_conj] at hbd
          have h2ev := hbd (.pos 2) (by simp)
          have h2L : (2 : Fin 4) ∈ Δ₂.toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            exact ⟨r_c.toPropRule, by simp, DefNFRule.toPropRule_head r_c⟩
          rw [Lit.eval_pos, PropFD.overrideVal_of_mem _ _ h2L, PropFD.mem_restrictSet] at h2ev
          exact h2ev
      have hSub1Empty : G₁.toPropFD.val J0 = ∅ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        rw [← PropFD.op_val G₁.toPropFD hWF1p, PropFD.op_apply] at hmem
        by_cases hxL : x ∈ G₁.toPropFD.localAtoms
        · have hx1 : x = 1 := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk] at hxL
            simp only [List.mem_map, List.mem_singleton, exists_eq_left, r_b] at hxL
            rcases hxL with ⟨_, rfl, hx1⟩
            rw [DefNFRule.toPropRule_head] at hx1
            exact hx1.symm
          subst hx1
          rw [DefNFFD.opFun_local J0 _ ⟨1, hx⟩ hxL] at hmem
          change PropFD.evalRuleList _ _ r_b.head at hmem
          rw [DefNFFD.evalRuleList_unique hWF1 _ (by simp), DefNFRule.eval_conj] at hmem
          have h2ev := hmem (.pos 2) (by simp)
          have h2NotL1 : (2 : Fin 4) ∉ G₁.toPropFD.localAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
            simp [DefNFRule.toPropRule_head, r_b]
          have h2Sub2 : (2 : Fin 4) ∈ Δ₂.toPropFD.definedAtoms := (hΔ₂Def 2).mpr (Or.inl rfl)
          rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h2NotL1, List.map_cons, List.map_nil,
            PropFD.applySubdefsVal_of_mem (by simp) _ _ (by simp) h2Sub2, hSub2Empty] at h2ev
          exact h2ev
        · have hx2 : x ∈ Δ₂.toPropFD.definedAtoms := by
            rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx
            rcases hx with h1 | ⟨_, hdM, hxd⟩
            · exact False.elim (hxL (by
                rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]; exact h1))
            · simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hdM
              subst hdM; exact hxd
          rw [DefNFFD.opFun_subdef hWF1 J0 _ (by simp) ⟨x, hx2⟩ hx, hSub2Empty] at hmem
          exact hmem
      rintro ⟨x, hx⟩ hmem
      rw [PropFD.op_apply] at hmem
      by_cases hxL : x ∈ D.toPropFD.localAtoms
      · have hx0 : x = 0 := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk] at hxL
          simp only [List.mem_map, List.mem_singleton, exists_eq_left, r_a] at hxL
          rcases hxL with ⟨_, rfl, hx0⟩
          rw [DefNFRule.toPropRule_head] at hx0
          exact hx0.symm
        subst hx0
        rw [DefNFFD.opFun_local I S0 ⟨0, hx⟩ hxL] at hmem
        change PropFD.evalRuleList _ _ r_a.head at hmem
        rw [DefNFFD.evalRuleList_unique hWF _ (by simp), DefNFRule.eval_conj] at hmem
        have h1ev := hmem (.pos 1) (by simp)
        have h1NotL : (1 : Fin 4) ∉ D.toPropFD.localAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
          simp [DefNFRule.toPropRule_head, r_a]
        have h1Sub : (1 : Fin 4) ∈ G₁.toPropFD.definedAtoms := (hG₁Def 1).mpr (Or.inl rfl)
        rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h1NotL, List.map_cons, List.map_nil,
          PropFD.applySubdefsVal_of_mem (by simp) _ _ (by simp) h1Sub, hSub1Empty] at h1ev
        exact h1ev
      · have hx1 : x ∈ G₁.toPropFD.definedAtoms := by
          rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk] at hx
          rcases hx with h1 | ⟨_, hdM, hxd⟩
          · exact False.elim (hxL (by rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]; exact h1))
          · simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hdM
            subst hdM; exact hxd
        rw [DefNFFD.opFun_subdef hWF I S0 (by simp) ⟨x, hx1⟩ hx, hSub1Empty] at hmem
        exact hmem
    exact hle h0

end Papers.arxiv_1007_3819
