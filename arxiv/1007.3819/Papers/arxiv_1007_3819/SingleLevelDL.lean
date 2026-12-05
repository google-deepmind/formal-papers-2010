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
# Repaired Single-Level PC(DL) Reduction (Proposition 4.5)

This module formalizes the repaired single-level `PC(DL)` reduction of Section 4.2.2–4.2.3
(`main.tex:377-441`), using a floating ground variable `none` for Equations (3)–(4)
(`main.tex:390-391, 472`) and repaired Equations (5)–(8) (omitting the spurious middle disjuncts in
Equations (6) and (8)). It proves **Proposition 4.5** (`singleLevelDL_equiv_of_altDepthLeTwo`):
exact soundness and completeness of `singleLevelDL` for all well-formed `DefNFFD`s of alternating
nesting depth at most 2.

## Main definitions

- `SubdefPath`, `SingleDLVar`: structural subdefinition addresses and integer variables (with
  floating ground `none`).
- `singleLevelRuleFormula`, `singleLevelZeroConstraints`, `singleLevelConstraintsAt`,
  `singleLevelDL`: repaired single-level `PC(DL)` constraints and full reduction.

## Main results

- `singleLevelDL_equiv_of_altDepthLeTwo`: exact soundness and completeness of `singleLevelDL` for
  every well-formed `DefNFFD` satisfying `IsAltDepthLeTwo`.
-/

public section

namespace Papers.arxiv_1007_3819

/-- Structural path addressing subdefinitions of a `DefNFFD`. -/
abbrev SubdefPath := List ℕ

/-- Integer variables for the single-level `PC(DL)` reduction: `none` is the floating ground
variable representing `0` (`main.tex:472`), and `some (path, a)` is `l_{D_path}(a)`. -/
abbrev SingleDLVar (α : Type*) := Option (SubdefPath × α)

/-- Repaired Equations (5)–(8) (`main.tex:400-423`) for a single rule `r` relative to an enclosing
fixpoint definition of kind `k` at address `path`, using strict `<` (`strict = true`) for local
rules and non-strict `≤` (`strict = false`) for rules in subdefinitions. -/
def singleLevelRuleFormula {α : Type*} (path : SubdefPath) (k : FixpointKind) (strict : Bool)
    (isDef : α → Bool) (r : DefNFRule α) : DLFormula α (SingleDLVar α) :=
  let var : α → SingleDLVar α := fun a ↦ some (path, a)
  let ds := r.lits.filter fun l ↦ isDef l.atom
  let os := r.lits.filter fun l ↦ !isDef l.atom
  match k, r.kind, strict with
  | .lfp, .conj, true => .imp (.atom r.head) (dlGtMaxPos var r.head ds)
  | .lfp, .conj, false => .imp (.atom r.head) (dlGeMaxPos var r.head ds)
  | .lfp, .disj, true =>
      .imp (.atom r.head)
        (.or (dlGtMinPos var r.head ds) (DLFormula.bigOr (os.map DLFormula.ofLit)))
  | .lfp, .disj, false =>
      .imp (.atom r.head)
        (.or (dlGeMinPos var r.head ds) (DLFormula.bigOr (os.map DLFormula.ofLit)))
  | .gfp, .disj, true => .imp (.not (.atom r.head)) (dlGtMaxNeg var r.head ds)
  | .gfp, .disj, false => .imp (.not (.atom r.head)) (dlGeMaxNeg var r.head ds)
  | .gfp, .conj, true =>
      .imp (.not (.atom r.head))
        (.or (dlGtMinNeg var r.head ds) (DLFormula.bigOr (os.map fun o ↦ .not (.ofLit o))))
  | .gfp, .conj, false =>
      .imp (.not (.atom r.head))
        (.or (dlGeMinNeg var r.head ds) (DLFormula.bigOr (os.map fun o ↦ .not (.ofLit o))))

/-- Equations (3)–(4) (`main.tex:390-391`) with floating ground `none` (`main.tex:472`):
`h → l_D(h) = g` for a GFD, `¬h → l_D(h) = g` for an LFD. -/
def singleLevelZeroConstraints {α : Type*} (path : SubdefPath) (D : DefNFFD α) :
    DLTheory α (SingleDLVar α) :=
  D.definedAtomsList.map fun h ↦
    match D.kind with
    | .gfp => .imp (.atom h) (.dlEq (some (path, h)) none)
    | .lfp => .imp (.not (.atom h)) (.dlEq (some (path, h)) none)

/-- Repaired single-level constraints for a node `D` at address `path` (repaired Equations (3)–(8),
plus recursive constraints for every nested subdefinition). -/
def singleLevelConstraintsAt {α : Type*} [DecidableEq α] (path : SubdefPath) :
    DefNFFD α → DLTheory α (SingleDLVar α)
  | .mk k rs ds =>
    let D : DefNFFD α := .mk k rs ds
    let isDef : α → Bool := fun a ↦ decide (a ∈ D.definedAtomsList)
    let subRules : List (DefNFRule α) := (ds.map DefNFFD.allRules).flatten
    singleLevelZeroConstraints path D ++
      rs.map (singleLevelRuleFormula path k true isDef) ++
      subRules.map (singleLevelRuleFormula path k false isDef) ++
      (ds.zipIdx.attach.map fun ⟨⟨d, i⟩, _⟩ ↦ singleLevelConstraintsAt (path ++ [i]) d).flatten
termination_by D => sizeOf D
decreasing_by
  have hmem : d ∈ ds := by
    have hget : ds[i]? = some d := by simpa using (List.mem_zipIdx_iff_getElem?).mp ‹_›
    exact List.mem_of_getElem? hget
  have h1 := List.sizeOf_lt_of_mem hmem
  simp only [DefNFFD.mk.sizeOf_spec]; omega

theorem singleLevelConstraintsAt_mk {α : Type*} [DecidableEq α] (path : SubdefPath)
    (k : FixpointKind) (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    singleLevelConstraintsAt path (.mk k rs ds) =
      singleLevelZeroConstraints path (.mk k rs ds) ++
        rs.map (singleLevelRuleFormula path k true
          (fun a ↦ decide (a ∈ (DefNFFD.mk k rs ds).definedAtomsList))) ++
        (ds.map DefNFFD.allRules).flatten.map (singleLevelRuleFormula path k false
          (fun a ↦ decide (a ∈ (DefNFFD.mk k rs ds).definedAtomsList))) ++
        (ds.zipIdx.map fun ⟨d, i⟩ ↦ singleLevelConstraintsAt (path ++ [i]) d).flatten := by
  rw [singleLevelConstraintsAt]
  congr 2
  have h : ∀ l : List (DefNFFD α × ℕ),
      (l.attach.map fun ⟨⟨d, i⟩, _⟩ ↦ singleLevelConstraintsAt (path ++ [i]) d) =
        l.map fun ⟨d, i⟩ ↦ singleLevelConstraintsAt (path ++ [i]) d := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg (List.cons _) ih
  exact h ds.zipIdx

/-- Complete repaired single-level `PC(DL)` reduction `DL(D) = Comp(D) ∪ levelConstraints(D)` of a
`DefNFFD` (`main.tex:377-423`). -/
def singleLevelDL {α : Type*} [DecidableEq α] (D : DefNFFD α) : DLTheory α (SingleDLVar α) :=
  D.completionDL ++ singleLevelConstraintsAt [] D

theorem singleLevelDL_models_iff {α : Type*} [DecidableEq α] (D : DefNFFD α)
    (M : DLInterp α (SingleDLVar α)) :
    DLTheory.Models M (singleLevelDL D) ↔
      (∀ φ ∈ D.toPropFD.completion, φ.eval M.prop) ∧
        DLTheory.Models M (singleLevelConstraintsAt [] D) := by
  rw [singleLevelDL, DLTheory.models_append, DefNFFD.completionDL_models_iff]

theorem singleLevelZeroConstraints_models_iff {α : Type*} (path : SubdefPath) (D : DefNFFD α)
    (M : DLInterp α (SingleDLVar α)) :
    DLTheory.Models M (singleLevelZeroConstraints path D) ↔
      ∀ h ∈ D.toPropFD.definedAtoms,
        match D.kind with
        | .gfp => M.prop h → M.intVal (some (path, h)) = M.intVal none
        | .lfp => ¬ M.prop h → M.intVal (some (path, h)) = M.intVal none := by
  rw [DLTheory.models_iff]
  simp only [singleLevelZeroConstraints, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, DefNFFD.mem_definedAtomsList]
  cases D.kind <;>
    simp only [DLFormula.eval_imp, DLFormula.eval_not, DLFormula.eval_atom, DLFormula.eval_dlEq]

/-- Semantic characterization of `singleLevelRuleFormula` for LFD nodes. -/
theorem singleLevelRuleFormula_lfp_eval {α : Type*} (path : SubdefPath) (strict : Bool)
    (isDef : α → Bool) (r : DefNFRule α) (M : DLInterp α (SingleDLVar α)) :
    (singleLevelRuleFormula path .lfp strict isDef r).eval M ↔
      (M.prop r.head →
        match r.kind with
        | .conj => ∀ l ∈ r.lits, isDef l.atom = true → l.eval M.prop →
            if strict then M.intVal (some (path, l.atom)) < M.intVal (some (path, r.head))
            else M.intVal (some (path, l.atom)) ≤ M.intVal (some (path, r.head))
        | .disj =>
            (∃ l ∈ r.lits, isDef l.atom = false ∧ l.eval M.prop) ∨
            (∃ l ∈ r.lits, isDef l.atom = true ∧ l.eval M.prop ∧
              if strict then M.intVal (some (path, l.atom)) < M.intVal (some (path, r.head))
              else M.intVal (some (path, l.atom)) ≤ M.intVal (some (path, r.head)))) := by
  cases rk : r.kind <;> cases strict <;>
    simp only [singleLevelRuleFormula, rk, DLFormula.eval_imp, DLFormula.eval_atom,
      DLFormula.eval_or, DLFormula.eval_bigOr, dlGtMaxPos_eval, dlGeMaxPos_eval,
      dlGtMinPos_eval, dlGeMinPos_eval, List.mem_filter, List.mem_map, Bool.not_eq_true',
      exists_exists_and_eq_and, DLFormula.eval_ofLit, Bool.false_eq_true, ↓reduceIte]
  · exact imp_congr_right fun _ ↦
      ⟨fun h l hl hd hev ↦ h l ⟨hl, hd⟩ hev, fun h l ⟨hl, hd⟩ hev ↦ h l hl hd hev⟩
  · exact imp_congr_right fun _ ↦
      ⟨fun h l hl hd hev ↦ h l ⟨hl, hd⟩ hev, fun h l ⟨hl, hd⟩ hev ↦ h l hl hd hev⟩
  · refine imp_congr_right fun _ ↦ ?_
    rw [or_comm]
    exact or_congr ⟨fun ⟨l, ⟨hl, hnd⟩, hev⟩ ↦ ⟨l, hl, hnd, hev⟩,
        fun ⟨l, hl, hnd, hev⟩ ↦ ⟨l, ⟨hl, hnd⟩, hev⟩⟩
      ⟨fun ⟨l, ⟨hl, hd⟩, hev, hle⟩ ↦ ⟨l, hl, hd, hev, hle⟩,
        fun ⟨l, hl, hd, hev, hle⟩ ↦ ⟨l, ⟨hl, hd⟩, hev, hle⟩⟩
  · refine imp_congr_right fun _ ↦ ?_
    rw [or_comm]
    exact or_congr ⟨fun ⟨l, ⟨hl, hnd⟩, hev⟩ ↦ ⟨l, hl, hnd, hev⟩,
        fun ⟨l, hl, hnd, hev⟩ ↦ ⟨l, ⟨hl, hnd⟩, hev⟩⟩
      ⟨fun ⟨l, ⟨hl, hd⟩, hev, hlt⟩ ↦ ⟨l, hl, hd, hev, hlt⟩,
        fun ⟨l, hl, hd, hev, hlt⟩ ↦ ⟨l, ⟨hl, hd⟩, hev, hlt⟩⟩

/-- Semantic characterization of `singleLevelRuleFormula` for GFD nodes. -/
theorem singleLevelRuleFormula_gfp_eval {α : Type*} (path : SubdefPath) (strict : Bool)
    (isDef : α → Bool) (r : DefNFRule α) (M : DLInterp α (SingleDLVar α)) :
    (singleLevelRuleFormula path .gfp strict isDef r).eval M ↔
      (¬ M.prop r.head →
        match r.kind with
        | .disj => ∀ l ∈ r.lits, isDef l.atom = true → ¬ l.eval M.prop →
            if strict then M.intVal (some (path, l.atom)) < M.intVal (some (path, r.head))
            else M.intVal (some (path, l.atom)) ≤ M.intVal (some (path, r.head))
        | .conj =>
            (∃ l ∈ r.lits, isDef l.atom = false ∧ ¬ l.eval M.prop) ∨
            (∃ l ∈ r.lits, isDef l.atom = true ∧ ¬ l.eval M.prop ∧
              if strict then M.intVal (some (path, l.atom)) < M.intVal (some (path, r.head))
              else M.intVal (some (path, l.atom)) ≤ M.intVal (some (path, r.head)))) := by
  cases rk : r.kind <;> cases strict <;>
    simp only [singleLevelRuleFormula, rk, DLFormula.eval_imp, DLFormula.eval_not,
      DLFormula.eval_atom, DLFormula.eval_or, DLFormula.eval_bigOr, dlGtMaxNeg_eval,
      dlGeMaxNeg_eval, dlGtMinNeg_eval, dlGeMinNeg_eval, List.mem_filter, List.mem_map,
      Bool.not_eq_true', exists_exists_and_eq_and, DLFormula.eval_ofLit, Bool.false_eq_true,
      ↓reduceIte]
  · refine imp_congr_right fun _ ↦ ?_
    rw [or_comm]
    exact or_congr ⟨fun ⟨l, ⟨hl, hnd⟩, hnev⟩ ↦ ⟨l, hl, hnd, hnev⟩,
        fun ⟨l, hl, hnd, hnev⟩ ↦ ⟨l, ⟨hl, hnd⟩, hnev⟩⟩
      ⟨fun ⟨l, ⟨hl, hd⟩, hnev, hle⟩ ↦ ⟨l, hl, hd, hnev, hle⟩,
        fun ⟨l, hl, hd, hnev, hle⟩ ↦ ⟨l, ⟨hl, hd⟩, hnev, hle⟩⟩
  · refine imp_congr_right fun _ ↦ ?_
    rw [or_comm]
    exact or_congr ⟨fun ⟨l, ⟨hl, hnd⟩, hnev⟩ ↦ ⟨l, hl, hnd, hnev⟩,
        fun ⟨l, hl, hnd, hnev⟩ ↦ ⟨l, ⟨hl, hnd⟩, hnev⟩⟩
      ⟨fun ⟨l, ⟨hl, hd⟩, hnev, hlt⟩ ↦ ⟨l, hl, hd, hnev, hlt⟩,
        fun ⟨l, hl, hd, hnev, hlt⟩ ↦ ⟨l, ⟨hl, hd⟩, hnev, hlt⟩⟩
  · exact imp_congr_right fun _ ↦
      ⟨fun h l hl hd hnev ↦ h l ⟨hl, hd⟩ hnev, fun h l ⟨hl, hd⟩ hnev ↦ h l hl hd hnev⟩
  · exact imp_congr_right fun _ ↦
      ⟨fun h l hl hd hnev ↦ h l ⟨hl, hd⟩ hnev, fun h l ⟨hl, hd⟩ hnev ↦ h l hl hd hnev⟩

/-! ### Soundness and Completeness of `singleLevelDL` at Alternating Depth ≤ 2 -/

private theorem mem_localAtoms_defNF_iff {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) (a : α) :
    a ∈ (DefNFFD.mk k rs ds).toPropFD.localAtoms ↔ ∃ r ∈ rs, r.head = a := by
  rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hhd⟩
    exact ⟨r, hr, (DefNFRule.toPropRule_head r).symm.trans hhd⟩
  · rintro ⟨r, hr, hhd⟩
    exact ⟨r.toPropRule, ⟨r, hr, rfl⟩, (DefNFRule.toPropRule_head r).trans hhd⟩

private theorem mem_definedAtoms_defNF_iff {α : Type*} (k : FixpointKind) (rs : List (DefNFRule α))
    (ds : List (DefNFFD α)) (a : α) :
    a ∈ (DefNFFD.mk k rs ds).toPropFD.definedAtoms ↔
      (∃ r ∈ rs, r.head = a) ∨ ∃ d ∈ ds, a ∈ d.toPropFD.definedAtoms := by
  rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
  simp only [List.mem_map]
  constructor
  · rintro (⟨_, ⟨r, hr, rfl⟩, hhd⟩ | ⟨_, ⟨d, hd, rfl⟩, hmem⟩)
    · exact Or.inl ⟨r, hr, (DefNFRule.toPropRule_head r).symm.trans hhd⟩
    · exact Or.inr ⟨d, hd, hmem⟩
  · rintro (⟨r, hr, hhd⟩ | ⟨d, hd, hmem⟩)
    · exact Or.inl ⟨r.toPropRule, ⟨r, hr, rfl⟩, (DefNFRule.toPropRule_head r).trans hhd⟩
    · exact Or.inr ⟨d.toPropFD, ⟨d, hd, rfl⟩, hmem⟩

/-- Soundness of `singleLevelDL` for a flat (depth-1) LFD. -/
private theorem singleLevel_sound_depth1_lfp {α : Type*}
    {rs : List (DefNFRule α)} (hWF : (DefNFFD.mk .lfp rs []).WellFormed)
    (I : α → Prop) (lvl : α → ℤ)
    (hComp : ∀ r ∈ rs, (I r.head ↔ r.eval I))
    (hLvl : ∀ r ∈ rs, I r.head →
      match r.kind with
      | .conj => ∀ l ∈ r.lits, l.atom ∈ (DefNFFD.mk .lfp rs []).toPropFD.definedAtoms →
          l.eval I → lvl l.atom < lvl r.head
      | .disj =>
          (∃ l ∈ r.lits, l.atom ∉ (DefNFFD.mk .lfp rs []).toPropFD.definedAtoms ∧ l.eval I) ∨
          (∃ l ∈ r.lits, l.atom ∈ (DefNFFD.mk .lfp rs []).toPropFD.definedAtoms ∧
            l.eval I ∧ lvl l.atom < lvl r.head)) :
    (DefNFFD.mk .lfp rs []).Models I := by
  classical
  let D : DefNFFD α := .mk .lfp rs []
  have hWFp := DefNFFD.wellFormed_toPropFD hWF
  have hNoNeg : ∀ a ∈ D.toPropFD.definedAtoms, ¬ D.toPropFD.OccursWithPol false a := by
    intro a ha
    rw [DefNFFD.toPropFD_mk]
    exact ((PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)).2.1
      a (DefNFFD.toPropFD_mk .. ▸ ha)
  have hLocEq : D.toPropFD.localAtoms = D.toPropFD.definedAtoms := by
    ext x; simp [D, mem_localAtoms_defNF_iff, mem_definedAtoms_defNF_iff]
  have hOpFlat : ∀ (X : Set D.toPropFD.definedAtoms) (r : DefNFRule α) (hr : r ∈ rs)
      (ha : r.head ∈ D.toPropFD.definedAtoms),
      (⟨r.head, ha⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.op hWFp I X ↔
        r.eval (PropFD.overrideVal I X) := by
    intro X r hr ha
    have haL : r.head ∈ D.toPropFD.localAtoms := hLocEq ▸ ha
    rw [PropFD.op_apply, DefNFFD.opFun_local I X ⟨r.head, ha⟩ haL]
    have hOvr : PropFD.overrideVal (PropFD.applySubdefsVal ([] : List (PropFD α)) I
        (PropFD.overrideVal I (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X)))
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X) =
        PropFD.overrideVal I X := by
      funext x; apply propext
      by_cases hx : x ∈ D.toPropFD.definedAtoms
      · rw [PropFD.overrideVal_of_mem _ _ (hLocEq ▸ hx), PropFD.overrideVal_of_mem _ _ hx,
          PropFD.mem_restrictSet]
      · have hxL : x ∉ D.toPropFD.localAtoms := by rwa [hLocEq]
        rw [PropFD.overrideVal_of_not_mem _ _ hxL, PropFD.overrideVal_of_not_mem _ _ hx]
        exact PropFD.applySubdefsVal_of_not_mem [] _ _ (by simp)
    rw [List.map_nil, hOvr]
    exact DefNFFD.evalRuleList_unique hWF _ hr
  have hkLfp : D.toPropFD.kind = .lfp := by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
  rw [DefNFFD.models_iff, PropFD.models_iff]
  have hValLeI : D.toPropFD.val I ≤ { a | I a.1 } := by
    rw [PropFD.val_eq_lfp _ hWFp I hkLfp]
    apply OrderHom.lfp_le
    rintro ⟨x, hx⟩ hmem
    rcases (mem_localAtoms_defNF_iff .lfp rs [] x).mp (hLocEq ▸ hx) with ⟨r, hr, rfl⟩
    rw [hOpFlat _ r hr hx] at hmem
    have hOvrI : PropFD.overrideVal I ({ a : D.toPropFD.definedAtoms | I a.1 }) = I := by
      funext y; apply propext
      by_cases hy : y ∈ D.toPropFD.definedAtoms
      · rw [PropFD.overrideVal_of_mem _ _ hy]; rfl
      · rw [PropFD.overrideVal_of_not_mem _ _ hy]
    rw [hOvrI] at hmem
    exact (hComp r hr).mpr hmem
  have hILeVal : { a : D.toPropFD.definedAtoms | I a.1 } ≤ D.toPropFD.val I := by
    let S : Finset ℤ := D.definedAtomsList.toFinset.image lvl
    have hWFlt : WellFounded (fun x y : S ↦ x.1 < y.1) :=
      Finite.wellFounded_of_trans_of_irrefl _
    have hind : ∀ (m : S) (a : D.toPropFD.definedAtoms), I a.1 → lvl a.1 = m.1 →
        a ∈ D.toPropFD.val I := by
      intro m
      induction m using hWFlt.induction with
      | h m ih =>
        rintro ⟨x, hx⟩ hIa hm
        rcases (mem_localAtoms_defNF_iff .lfp rs [] x).mp (hLocEq ▸ hx) with ⟨r, hr, rfl⟩
        rw [← PropFD.op_val D.toPropFD hWFp I, hOpFlat _ r hr hx]
        have hRule := hLvl r hr hIa
        have hposLit : ∀ l ∈ r.lits, l.atom ∈ D.toPropFD.definedAtoms → l.isPos = true :=
          fun l hl hdef ↦ DefNFFD.rule_lits_pos_of_noNeg hNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hdef
        have hLitVal : ∀ l ∈ r.lits, l.eval I →
            (l.atom ∈ D.toPropFD.definedAtoms → lvl l.atom < m.1) →
            l.eval (PropFD.overrideVal I (D.toPropFD.val I)) := by
          intro l hl hIl hlt
          by_cases hdef : l.atom ∈ D.toPropFD.definedAtoms
          · have hp := hposLit l hl hdef
            rw [Lit.eval_of_isPos_true hp] at hIl ⊢
            rw [PropFD.overrideVal_of_mem _ _ hdef]
            have hm' : lvl l.atom ∈ S := Finset.mem_image.mpr
              ⟨l.atom, List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D _).mpr hdef), rfl⟩
            exact ih ⟨lvl l.atom, hm'⟩ (hlt hdef) ⟨l.atom, hdef⟩ hIl rfl
          · exact (Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ hdef)).mpr hIl
        cases rk : r.kind
        · rw [rk] at hRule
          rw [DefNFRule.eval_of_kind_conj _ rk]
          intro l hl
          have hIl : l.eval I := by
            have := (hComp r hr).mp hIa
            rw [DefNFRule.eval_of_kind_conj _ rk] at this; exact this l hl
          exact hLitVal l hl hIl fun hdef ↦ hm ▸ hRule l hl hdef hIl
        · rw [rk] at hRule
          rw [DefNFRule.eval_of_kind_disj _ rk]
          rcases hRule with ⟨l, hl, hnd, hIl⟩ | ⟨l, hl, hdef, hIl, hlt⟩
          · exact ⟨l, hl, hLitVal l hl hIl fun h ↦ False.elim (hnd h)⟩
          · exact ⟨l, hl, hLitVal l hl hIl fun _ ↦ hm ▸ hlt⟩
    intro a hIa
    have hm : lvl a.1 ∈ S := Finset.mem_image.mpr
      ⟨a.1, List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D _).mpr a.2), rfl⟩
    exact hind ⟨lvl a.1, hm⟩ a hIa rfl
  intro a
  exact ⟨fun h ↦ hILeVal h, fun h ↦ hValLeI h⟩

/-- Soundness of `singleLevelDL` for an outer LFD with depth-1 GFD subdefinitions. -/
private theorem singleLevel_sound_altLeTwo_lfp {α : Type*} [DecidableEq α]
    {rs : List (DefNFRule α)} {ds : List (DefNFFD α)}
    (hWF : (DefNFFD.mk .lfp rs ds).WellFormed)
    (hAlt : ∀ d ∈ ds, d.kind = .gfp ∧ d.subdefs = [])
    (I : α → Prop) (v : SingleDLVar α → ℤ)
    (hMod : DLTheory.Models ⟨I, v⟩ (singleLevelDL (.mk .lfp rs ds))) :
    (DefNFFD.mk .lfp rs ds).Models I := by
  let D : DefNFFD α := .mk .lfp rs ds
  have hWFp := DefNFFD.wellFormed_toPropFD hWF
  rw [singleLevelDL_models_iff] at hMod
  rcases hMod with ⟨hCompDL, hConstr⟩
  have hComp : ∀ r ∈ D.allRules, (I r.head ↔ r.eval I) :=
    (DefNFFD.completion_iff_rules D I).mp hCompDL
  rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
    DLTheory.models_append] at hConstr
  rcases hConstr with ⟨⟨⟨_, hLocC⟩, hSubC⟩, hChildC⟩
  rw [DLTheory.models_iff] at hLocC hSubC hChildC
  have hWFD1 := (PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)
  have hNoNeg : ∀ a ∈ D.toPropFD.definedAtoms, ¬ D.toPropFD.OccursWithPol false a := by
    intro a ha; rw [DefNFFD.toPropFD_mk]; exact hWFD1.2.1 a (DefNFFD.toPropFD_mk .. ▸ ha)
  have hkLfp : D.toPropFD.kind = .lfp := by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
  -- Step 1: every depth-1 GFD subdefinition `d ∈ ds` is modeled by `I` (via `DefNFFD.dual`)
  have hSubModels : ∀ d ∈ ds, d.Models I := by
    intro d hd
    rcases hAlt d hd with ⟨hdk, hdsub⟩
    rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
    have hdWF : ds[i].WellFormed := DefNFFD.wellFormed_subdef hWF hd
    have hChildI : DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsAt [i] ds[i]) := by
      rw [DLTheory.models_iff]
      intro φ hφ
      apply hChildC φ
      rw [List.mem_flatten]
      refine ⟨singleLevelConstraintsAt [i] ds[i], List.mem_map.mpr ⟨(ds[i], i), ?_, rfl⟩, hφ⟩
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    cases hdi : ds[i] with
    | mk kd rsd dsd =>
      rw [hdi, DefNFFD.kind_mk] at hdk
      rw [hdi, DefNFFD.subdefs_mk] at hdsub
      rw [hdi] at hdWF hChildI
      subst hdk; subst hdsub
      let S := (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms
      have hSubNoNeg : ∀ a ∈ S, ¬ (DefNFFD.mk .gfp rsd []).toPropFD.OccursWithPol false a := by
        intro a ha; rw [DefNFFD.toPropFD_mk]
        exact ((PropFD.wellFormed_mk ..).mp
          (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hdWF)).2.1
          a (DefNFFD.toPropFD_mk .. ▸ ha)
      rw [← DefNFFD.dual_models_iff hdWF I, DefNFFD.dual_mk, FixpointKind.swap_gfp, List.map_nil]
      have hDualWF : (DefNFFD.mk .lfp (rsd.map (DefNFRule.dual S)) []).WellFormed := by
        simpa only [DefNFFD.dual_mk, FixpointKind.swap_gfp, List.map_nil] using
          DefNFFD.dual_wellFormed hdWF Set.Subset.rfl
      rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append] at hChildI
      have hLocChild := (DLTheory.models_iff ..).mp hChildI.1.1.2
      apply singleLevel_sound_depth1_lfp hDualWF (flipOn S I) (fun a ↦ v (some ([i], a)))
      · intro r' hr'
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        have hrAll : r ∈ D.allRules := by
          rw [DefNFFD.allRules_mk]
          apply List.mem_append_right
          rw [List.mem_flatten]
          refine ⟨(DefNFFD.mk .gfp rsd []).allRules, List.mem_map.mpr ⟨ds[i], hd, by rw [hdi]⟩, ?_⟩
          rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr
        have hrDef : r.head ∈ S := DefNFFD.head_mem_definedAtoms
          (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        rw [DefNFRule.dual_head, flipOn_of_mem hrDef,
          DefNFRule.dual_eval (fun l hl hS ↦ DefNFFD.rule_lits_pos_of_noNeg hSubNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hS)]
        exact not_congr (hComp r hrAll)
      · intro r' hr' hHead
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        have hrDef : r.head ∈ S := DefNFFD.head_mem_definedAtoms
          (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        rw [DefNFRule.dual_head, flipOn_of_mem hrDef] at hHead
        have hC := hLocChild _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
        rw [singleLevelRuleFormula_gfp_eval [i] true _ r ⟨I, v⟩] at hC
        have hC' := hC hHead
        have hDefEq :
            (DefNFFD.mk .lfp (rsd.map (DefNFRule.dual S)) []).toPropFD.definedAtoms = S := by
          simpa only [DefNFFD.dual_mk, FixpointKind.swap_gfp, List.map_nil] using
            DefNFFD.dual_definedAtoms S (.mk .gfp rsd [])
        have hPosSub : ∀ l ∈ r.lits, l.atom ∈ S → l.isPos = true := fun l hl hS ↦
          DefNFFD.rule_lits_pos_of_noNeg hSubNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hS
        classical
        have hLitDual : ∀ l ∈ r.lits,
            ((if l.atom ∈ S then l else l.flip).atom = l.atom) ∧
            ((if l.atom ∈ S then l else l.flip).eval (flipOn S I) ↔ ¬ l.eval I) := by
          intro l hl
          refine ⟨by split_ifs <;> simp, ?_⟩
          by_cases hm : l.atom ∈ S
          · simp only [hm, ↓reduceIte]
            rw [Lit.eval_of_isPos_true (hPosSub l hl hm), Lit.eval_of_isPos_true (hPosSub l hl hm),
              flipOn_of_mem hm]
          · simp only [hm, ↓reduceIte, Lit.flip_eval]
            exact not_congr (Lit.eval_congr (flipOn_of_not_mem hm))
        cases rk : r.kind
        · rw [rk] at hC'
          rw [DefNFRule.dual_kind, rk, DefNFKind.swap_conj]
          rcases hC' with ⟨l, hl, hnd, hnev⟩ | ⟨l, hl, hdS, hnev, hlt⟩
          · rw [decide_eq_false_iff_not, DefNFFD.mem_definedAtomsList] at hnd
            rcases hLitDual l hl with ⟨haEq, hevEq⟩
            exact Or.inl ⟨if l.atom ∈ S then l else l.flip,
              (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
              by rwa [hDefEq, haEq], hevEq.mpr hnev⟩
          · rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hdS
            rcases hLitDual l hl with ⟨haEq, hevEq⟩
            exact Or.inr ⟨if l.atom ∈ S then l else l.flip,
              (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
              by rwa [hDefEq, haEq], hevEq.mpr hnev,
              by simpa [haEq, DefNFRule.dual_head] using hlt⟩
        · rw [rk] at hC'
          rw [DefNFRule.dual_kind, rk, DefNFKind.swap_disj]
          intro l' hl' hdef' hev'
          rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
          rcases hLitDual l hl with ⟨haEq, hevEq⟩
          rw [hDefEq, haEq] at hdef'
          have h1 := hC' l hl (decide_eq_true ((DefNFFD.mem_definedAtomsList _ _).mpr hdef'))
            (hevEq.mp hev')
          simpa [haEq, DefNFRule.dual_head] using h1
  -- Step 2: `val D I ≤ I|_{def D}` by `OrderHom.lfp_le`
  rw [DefNFFD.models_iff, PropFD.models_iff]
  have hValLeI : D.toPropFD.val I ≤ { a | I a.1 } := by
    rw [PropFD.val_eq_lfp _ hWFp I hkLfp]
    apply OrderHom.lfp_le
    rintro ⟨x, hx⟩ hmem
    rw [PropFD.op_apply] at hmem
    have hOvrI : PropFD.overrideVal I
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _)
          ({ a : D.toPropFD.definedAtoms | I a.1 })) = I := by
      funext y; apply propext
      by_cases hy : y ∈ D.toPropFD.localAtoms
      · rw [PropFD.overrideVal_of_mem _ _ hy, PropFD.mem_restrictSet]; rfl
      · rw [PropFD.overrideVal_of_not_mem _ _ hy]
    by_cases hxL : x ∈ D.toPropFD.localAtoms
    · rw [DefNFFD.opFun_local I _ ⟨x, hx⟩ hxL, hOvrI] at hmem
      have hApplyI : PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) I I = I := by
        funext y; apply propext
        by_cases hySub : ∃ d ∈ ds, y ∈ d.toPropFD.definedAtoms
        · rcases hySub with ⟨d, hd, hyd⟩
          rw [PropFD.applySubdefsVal_of_mem hWFD1.2.2.2.1 _ _ (List.mem_map.mpr ⟨d, hd, rfl⟩) hyd]
          exact ((PropFD.models_iff I d.toPropFD).mp
            ((DefNFFD.models_iff I d).mp (hSubModels d hd)) ⟨y, hyd⟩).symm
        · push Not at hySub
          rw [PropFD.applySubdefsVal_of_not_mem _ _ _ (by
            rintro _ hd' hm; rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩; exact hySub d hd hm)]
      rw [hApplyI, hOvrI, PropFD.evalRuleList_iff] at hmem
      rcases hmem with ⟨_, hr', hhd, hbd⟩
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rw [DefNFRule.toPropRule_head] at hhd
      rw [DefNFRule.toPropRule_eval] at hbd
      subst hhd
      exact (hComp r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)).mpr hbd
    · rcases (mem_definedAtoms_defNF_iff .lfp rs ds x).mp hx with h1 | ⟨d, hd, hxd⟩
      · exact False.elim (hxL ((mem_localAtoms_defNF_iff .lfp rs ds x).mpr h1))
      · rw [DefNFFD.opFun_subdef hWF I _ hd ⟨x, hxd⟩ hx, hOvrI] at hmem
        exact ((PropFD.models_iff I d.toPropFD).mp
          ((DefNFFD.models_iff I d).mp (hSubModels d hd)) ⟨x, hxd⟩).mpr hmem
  -- Step 3: `I|_{def D} ≤ val D I` by well-founded induction on `lvl(x) = v (some ([], x))`
  have hILeVal : { a : D.toPropFD.definedAtoms | I a.1 } ≤ D.toPropFD.val I := by
    let lvl : α → ℤ := fun a ↦ v (some ([], a))
    let S : Finset ℤ := D.definedAtomsList.toFinset.image lvl
    have hWFlt : WellFounded (fun x y : S ↦ x.1 < y.1) :=
      Finite.wellFounded_of_trans_of_irrefl _
    have hFix : D.toPropFD.op hWFp I (D.toPropFD.val I) = D.toPropFD.val I :=
      PropFD.op_val D.toPropFD hWFp I
    have hIstepVal : PropFD.overrideVal
        (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) I
          (PropFD.overrideVal I (PropFD.restrictSet
            (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (D.toPropFD.val I))))
        (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (D.toPropFD.val I)) =
        PropFD.overrideVal I (D.toPropFD.val I) := by
      funext y; apply propext
      by_cases hyL : y ∈ D.toPropFD.localAtoms
      · rw [PropFD.overrideVal_of_mem _ _ hyL,
          PropFD.overrideVal_of_mem _ _ (PropFD.localAtoms_subset_definedAtoms _ hyL),
          PropFD.mem_restrictSet]
      · rw [PropFD.overrideVal_of_not_mem _ _ hyL]
        by_cases hySub : ∃ d ∈ ds, y ∈ d.toPropFD.definedAtoms
        · rcases hySub with ⟨d, hd, hyd⟩
          have hyD : y ∈ D.toPropFD.definedAtoms :=
            (mem_definedAtoms_defNF_iff .lfp rs ds y).mpr (Or.inr ⟨d, hd, hyd⟩)
          rw [PropFD.applySubdefsVal_of_mem hWFD1.2.2.2.1 _ _ (List.mem_map.mpr ⟨d, hd, rfl⟩) hyd,
            PropFD.overrideVal_of_mem _ _ hyD,
            ← DefNFFD.opFun_subdef hWF I (D.toPropFD.val I) hd ⟨y, hyd⟩ hyD,
            ← PropFD.op_apply D.toPropFD hWFp, hFix]
        · push Not at hySub
          have hyNotD : y ∉ D.toPropFD.definedAtoms := by
            intro hyD
            rcases (mem_definedAtoms_defNF_iff .lfp rs ds y).mp hyD with h1 | ⟨d, hd, hyd⟩
            · exact hyL ((mem_localAtoms_defNF_iff .lfp rs ds y).mpr h1)
            · exact hySub d hd hyd
          rw [PropFD.applySubdefsVal_of_not_mem _ _ _ (by
            rintro _ hd' hm; rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩; exact hySub d hd hm),
            PropFD.overrideVal_of_not_mem _ _ hyNotD]
    have hind : ∀ (m : S) (a : D.toPropFD.definedAtoms), I a.1 → lvl a.1 ≤ m.1 →
        a ∈ D.toPropFD.val I := by
      intro m
      induction m using hWFlt.induction with
      | h m ih =>
        have hLt : ∀ (b : D.toPropFD.definedAtoms), I b.1 → lvl b.1 < m.1 →
            b ∈ D.toPropFD.val I := by
          intro b hIb hlt
          have hmb : lvl b.1 ∈ S := Finset.mem_image.mpr
            ⟨b.1, List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D _).mpr b.2), rfl⟩
          exact ih ⟨lvl b.1, hmb⟩ hlt b hIb le_rfl
        have hLocLe : ∀ (a : D.toPropFD.definedAtoms), a.1 ∈ D.toPropFD.localAtoms →
            I a.1 → lvl a.1 ≤ m.1 → a ∈ D.toPropFD.val I := by
          rintro ⟨x, hx⟩ haL hIa hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hLt ⟨x, hx⟩ hIa hlt
          · rcases (mem_localAtoms_defNF_iff .lfp rs ds x).mp haL with ⟨r, hr, rfl⟩
            rw [← hFix, PropFD.op_apply, DefNFFD.opFun_local I (D.toPropFD.val I) ⟨r.head, hx⟩ haL,
              hIstepVal, DefNFFD.evalRuleList_unique hWF _ hr]
            have hC := hLocC _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
            rw [singleLevelRuleFormula_lfp_eval [] true _ r ⟨I, v⟩] at hC
            have hC' := hC hIa
            have hLitVal : ∀ l ∈ r.lits, l.eval I →
                (l.atom ∈ D.toPropFD.definedAtoms → lvl l.atom < m.1) →
                l.eval (PropFD.overrideVal I (D.toPropFD.val I)) := by
              intro l hl hIl hlt
              by_cases hdef : l.atom ∈ D.toPropFD.definedAtoms
              · have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
                  (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hdef
                rw [Lit.eval_of_isPos_true hp] at hIl ⊢
                rw [PropFD.overrideVal_of_mem _ _ hdef]
                exact hLt ⟨l.atom, hdef⟩ hIl (hlt hdef)
              · exact (Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ hdef)).mpr hIl
            cases rk : r.kind
            · rw [rk] at hC'
              rw [DefNFRule.eval_of_kind_conj _ rk]
              intro l hl
              have hIl : l.eval I := by
                have := (hComp r (by
                  rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)).mp hIa
                rw [DefNFRule.eval_of_kind_conj _ rk] at this; exact this l hl
              exact hLitVal l hl hIl fun hdef ↦ by
                have h1 := hC' l hl
                  (decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdef)) hIl
                simpa [lvl, heq] using h1
            · rw [rk] at hC'
              rw [DefNFRule.eval_of_kind_disj _ rk]
              rcases hC' with ⟨l, hl, hnd, hIl⟩ | ⟨l, hl, hdef, hIl, hlt⟩
              · rw [decide_eq_false_iff_not, DefNFFD.mem_definedAtomsList] at hnd
                exact ⟨l, hl, hLitVal l hl hIl fun h ↦ False.elim (hnd h)⟩
              · rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hdef
                exact ⟨l, hl, hLitVal l hl hIl fun _ ↦ by simpa [lvl, heq] using hlt⟩
        intro a hIa hle
        by_cases haL : a.1 ∈ D.toPropFD.localAtoms
        · exact hLocLe a haL hIa hle
        · rcases (mem_definedAtoms_defNF_iff .lfp rs ds a.1).mp a.2 with h1 | ⟨d, hd, had⟩
          · exact False.elim (haL ((mem_localAtoms_defNF_iff .lfp rs ds a.1).mpr h1))
          · rcases hAlt d hd with ⟨hdk, hdsub⟩
            have hdWF := DefNFFD.wellFormed_subdef hWF hd
            rw [← hFix, PropFD.op_apply, DefNFFD.opFun_subdef hWF I (D.toPropFD.val I) hd
              ⟨a.1, had⟩ a.2]
            let Jloc := PropFD.overrideVal I (PropFD.restrictSet
              (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (D.toPropFD.val I))
            have hSdLe : ∀ (d' : DefNFFD α) (_ : d' = d),
                { c : d'.toPropFD.definedAtoms | I c.1 ∧ lvl c.1 ≤ m.1 } ≤
                  d'.toPropFD.val Jloc := by
              rintro ⟨kd, rsd, dsd⟩ rfl
              rw [DefNFFD.kind_mk] at hdk; rw [DefNFFD.subdefs_mk] at hdsub
              subst hdk; subst hdsub
              have hdWFp := DefNFFD.wellFormed_toPropFD hdWF
              have hkGfp : (DefNFFD.mk .gfp rsd []).toPropFD.kind = .gfp := by
                rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
              have hLocEqD : (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms =
                  (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms := by
                ext x; simp [mem_localAtoms_defNF_iff, mem_definedAtoms_defNF_iff]
              let Sd : Set (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms :=
                { c | I c.1 ∧ lvl c.1 ≤ m.1 }
              rw [PropFD.val_eq_gfp _ hdWFp Jloc hkGfp]
              apply OrderHom.le_gfp
              rintro ⟨c, hc⟩ ⟨hIc, hcle⟩
              have hcL : c ∈ (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms := hLocEqD ▸ hc
              rw [PropFD.op_apply, DefNFFD.opFun_local Jloc _ ⟨c, hc⟩ hcL]
              have hOvrSd : PropFD.overrideVal (PropFD.applySubdefsVal ([] : List (PropFD α)) Jloc
                  (PropFD.overrideVal Jloc (PropFD.restrictSet
                    (PropFD.localAtoms_subset_definedAtoms _) Sd)))
                  (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) Sd) =
                  PropFD.overrideVal Jloc Sd := by
                funext y; apply propext
                by_cases hy : y ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms
                · rw [PropFD.overrideVal_of_mem _ _ (hLocEqD ▸ hy),
                    PropFD.overrideVal_of_mem _ _ hy, PropFD.mem_restrictSet]
                · have hyL : y ∉ (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms := by rwa [hLocEqD]
                  rw [PropFD.overrideVal_of_not_mem _ _ hyL, PropFD.overrideVal_of_not_mem _ _ hy]
                  exact PropFD.applySubdefsVal_of_not_mem [] _ _ (by simp)
              rw [List.map_nil, hOvrSd]
              rcases (mem_localAtoms_defNF_iff .gfp rsd [] c).mp (hLocEqD ▸ hc) with ⟨r, hr, rfl⟩
              rw [DefNFFD.evalRuleList_unique hdWF _ hr]
              have hrSub : r ∈ (ds.map DefNFFD.allRules).flatten := by
                rw [List.mem_flatten]
                refine ⟨(DefNFFD.mk .gfp rsd []).allRules, List.mem_map.mpr ⟨_, hd, rfl⟩, ?_⟩
                rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr
              have hrAll : r ∈ D.allRules := by
                rw [DefNFFD.allRules_mk]; exact List.mem_append_right _ hrSub
              have hC := hSubC _ (List.mem_map.mpr ⟨r, hrSub, rfl⟩)
              rw [singleLevelRuleFormula_lfp_eval [] false _ r ⟨I, v⟩] at hC
              have hC' := hC hIc
              have hLitSat : ∀ l ∈ r.lits, l.eval I →
                  (l.atom ∈ D.toPropFD.definedAtoms → lvl l.atom ≤ m.1) →
                  l.eval (PropFD.overrideVal Jloc Sd) := by
                intro l hl hIl hbd
                by_cases hld : l.atom ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms
                · have hlD : l.atom ∈ D.toPropFD.definedAtoms :=
                    (mem_definedAtoms_defNF_iff .lfp rs ds l.atom).mpr (Or.inr ⟨_, hd, hld⟩)
                  have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNeg hrAll hl hlD
                  rw [Lit.eval_of_isPos_true hp] at hIl ⊢
                  rw [PropFD.overrideVal_of_mem _ _ hld]
                  exact ⟨hIl, hbd hlD⟩
                · by_cases hlLoc : l.atom ∈ D.toPropFD.localAtoms
                  · have hlD : l.atom ∈ D.toPropFD.definedAtoms :=
                      PropFD.localAtoms_subset_definedAtoms _ hlLoc
                    have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNeg hrAll hl hlD
                    rw [Lit.eval_of_isPos_true hp] at hIl ⊢
                    rw [PropFD.overrideVal_of_not_mem _ _ hld]
                    dsimp only [Jloc]
                    rw [PropFD.overrideVal_of_mem _ _ hlLoc, PropFD.mem_restrictSet]
                    exact hLocLe ⟨l.atom, hlD⟩ hlLoc hIl (hbd hlD)
                  · refine (Lit.eval_congr ?_).mpr hIl
                    rw [PropFD.overrideVal_of_not_mem _ _ hld]
                    dsimp only [Jloc]
                    rw [PropFD.overrideVal_of_not_mem _ _ hlLoc]
              cases rk : r.kind
              · rw [rk] at hC'
                rw [DefNFRule.eval_of_kind_conj _ rk]
                intro l hl
                have hIl : l.eval I := by
                  have := (hComp r hrAll).mp hIc; rw [DefNFRule.eval_of_kind_conj _ rk] at this
                  exact this l hl
                exact hLitSat l hl hIl fun hlD ↦ le_trans (by
                  have h1 := hC' l hl
                    (decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hlD)) hIl
                  simpa [lvl] using h1) hcle
              · rw [rk] at hC'
                rw [DefNFRule.eval_of_kind_disj _ rk]
                rcases hC' with ⟨l, hl, hnd, hIl⟩ | ⟨l, hl, hlD, hIl, hlel⟩
                · rw [decide_eq_false_iff_not, DefNFFD.mem_definedAtomsList] at hnd
                  exact ⟨l, hl, hLitSat l hl hIl fun h ↦ False.elim (hnd h)⟩
                · rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hlD
                  exact ⟨l, hl, hLitSat l hl hIl fun _ ↦ le_trans (by simpa [lvl] using hlel) hcle⟩
            exact hSdLe d rfl ⟨hIa, hle⟩
    intro a hIa
    have hm : lvl a.1 ∈ S := Finset.mem_image.mpr
      ⟨a.1, List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList D _).mpr a.2), rfl⟩
    exact hind ⟨lvl a.1, hm⟩ a hIa le_rfl
  intro a
  exact ⟨fun h ↦ hILeVal h, fun h ↦ hValLeI h⟩

/-- Completeness of `singleLevelDL` for an outer LFD with depth-1 GFD subdefinitions, using finite
Kleene convergence `DefNFFD.exists_iterate_bot_rank` / `DefNFFD.exists_iterate_top_rank`. -/
private theorem singleLevel_complete_altLeTwo_lfp {α : Type*} [DecidableEq α]
    {rs : List (DefNFRule α)} {ds : List (DefNFFD α)}
    (hWF : (DefNFFD.mk .lfp rs ds).WellFormed)
    (hAlt : ∀ d ∈ ds, d.kind = .gfp ∧ d.subdefs = [])
    (I : α → Prop) (hMod : (DefNFFD.mk .lfp rs ds).Models I) :
    ∃ v : SingleDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (singleLevelDL (.mk .lfp rs ds)) := by
  classical
  let D : DefNFFD α := .mk .lfp rs ds
  have hWFp := DefNFFD.wellFormed_toPropFD hWF
  have hWFD1 := (PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)
  have hNoNeg : ∀ a ∈ D.toPropFD.definedAtoms, ¬ D.toPropFD.OccursWithPol false a := by
    intro a ha; rw [DefNFFD.toPropFD_mk]; exact hWFD1.2.1 a (DefNFFD.toPropFD_mk .. ▸ ha)
  have hkLfp : D.toPropFD.kind = .lfp := by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]
  have hModP : D.toPropFD.Models I := (DefNFFD.models_iff I D).mp hMod
  let f := D.toPropFD.op hWFp I
  have hExRank : ∀ a : D.toPropFD.definedAtoms, I a.1 → ∃ k : ℕ, a ∈ f^[k + 1] ⊥ := fun a hIa ↦
    DefNFFD.exists_iterate_bot_rank D hWF I hkLfp
      (((PropFD.models_iff I D.toPropFD).mp hModP a).mp hIa)
  let rankD : α → ℕ := fun a ↦
    if h : a ∈ D.toPropFD.definedAtoms then
      if hI : I a then Nat.find (hExRank ⟨a, h⟩ hI) else 0
    else 0
  have hSubRank : ∀ (i : ℕ) (hi : i < ds.length) (a : ds[i].toPropFD.definedAtoms), ¬ I a.1 →
      ∃ k : ℕ, a ∉ (ds[i].toPropFD.op
        (DefNFFD.wellFormed_toPropFD (DefNFFD.wellFormed_subdef hWF (List.getElem_mem hi)))
        I)^[k + 1] ⊤ := by
    intro i hi a hNIa
    have hSubMod : ds[i].toPropFD.Models I :=
      PropFD.models_imp_subdef_models (DefNFFD.toPropFD_mk .. ▸ hWFp)
        (DefNFFD.toPropFD_mk .. ▸ hModP) (List.mem_map.mpr ⟨ds[i], List.getElem_mem hi, rfl⟩)
    have hdk : ds[i].toPropFD.kind = .gfp := by
      have hk := (hAlt ds[i] (List.getElem_mem hi)).1
      cases hdeq : ds[i] with
      | mk k _ _ =>
        rw [hdeq, DefNFFD.kind_mk] at hk
        rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]; exact hk
    exact DefNFFD.exists_iterate_top_rank ds[i]
      (DefNFFD.wellFormed_subdef hWF (List.getElem_mem hi)) I hdk
      (fun h ↦ hNIa (((PropFD.models_iff I ds[i].toPropFD).mp hSubMod a).mpr h))
  let v : SingleDLVar α → ℤ := fun x ↦
    match x with
    | none => 0
    | some ([], a) =>
      if I a then
        if a ∈ D.toPropFD.localAtoms then (2 * rankD a + 2 : ℤ)
        else (2 * rankD a + 1 : ℤ)
      else 0
    | some ([i], a) =>
      if hi : i < ds.length then
        if ha : a ∈ ds[i].toPropFD.definedAtoms then
          if hI : I a then 0
          else (Nat.find (hSubRank i hi ⟨a, ha⟩ hI) + 1 : ℤ)
        else 0
      else 0
    | some _ => 0
  refine ⟨v, ?_⟩
  rw [singleLevelDL_models_iff]
  refine ⟨PropFD.models_imp_completion D.toPropFD hWFp
    (DefNFFD.wellFormed_uniqueHeads hWF) hModP, ?_⟩
  rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
    DLTheory.models_append]
  have hRankSpec : ∀ (a : D.toPropFD.definedAtoms) (hIa : I a.1), a ∈ f^[rankD a.1 + 1] ⊥ := by
    intro a hIa
    have : rankD a.1 = Nat.find (hExRank a hIa) := by simp [rankD, a.2, hIa]
    rw [this]; exact Nat.find_spec (hExRank a hIa)
  have hRankMin : ∀ (a : D.toPropFD.definedAtoms) (hIa : I a.1) (k : ℕ),
      a ∈ f^[k + 1] ⊥ → rankD a.1 ≤ k := by
    intro a hIa k hk
    have : rankD a.1 = Nat.find (hExRank a hIa) := by simp [rankD, a.2, hIa]
    rw [this]; exact Nat.find_min' (hExRank a hIa) hk
  have hIterSubVal : ∀ k : ℕ, f^[k] ⊥ ≤ D.toPropFD.val I := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply', PropFD.val_eq_lfp _ hWFp I hkLfp, ← f.map_lfp]
      exact f.monotone ((PropFD.val_eq_lfp _ hWFp I hkLfp) ▸ ih)
  have hIterImpI : ∀ (k : ℕ) (a : D.toPropFD.definedAtoms), a ∈ f^[k] ⊥ → I a.1 := fun k a ha ↦
    ((PropFD.models_iff I D.toPropFD).mp hModP a).mpr (hIterSubVal k ha)
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- Zero constraints for outer LFD
    rw [singleLevelZeroConstraints_models_iff, DefNFFD.kind_mk]
    intro h _ hnh
    change ¬ I h at hnh
    simp [v, hnh]
  · -- Local rules of outer LFD (strict `<`)
    rw [DLTheory.models_iff]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    rw [singleLevelRuleFormula_lfp_eval [] true _ r ⟨I, v⟩]
    intro hIh
    change I r.head at hIh
    have hhL : r.head ∈ D.toPropFD.localAtoms :=
      (mem_localAtoms_defNF_iff .lfp rs ds r.head).mpr ⟨r, hr, rfl⟩
    have hhD : r.head ∈ D.toPropFD.definedAtoms := PropFD.localAtoms_subset_definedAtoms _ hhL
    let m := rankD r.head
    have hMemStep : (⟨r.head, hhD⟩ : D.toPropFD.definedAtoms) ∈ f (f^[m] ⊥) := by
      have h1 := hRankSpec ⟨r.head, hhD⟩ hIh
      rwa [Function.iterate_succ_apply'] at h1
    rw [PropFD.op_apply, DefNFFD.opFun_local I (f^[m] ⊥) ⟨r.head, hhD⟩ hhL,
      DefNFFD.evalRuleList_unique hWF _ hr] at hMemStep
    let Istep := PropFD.overrideVal
      (PropFD.applySubdefsVal (ds.map DefNFFD.toPropFD) I
        (PropFD.overrideVal I (PropFD.restrictSet
          (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (f^[m] ⊥))))
      (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (f^[m] ⊥))
    have hLitLt : ∀ l ∈ r.lits, l.eval Istep → l.atom ∈ D.toPropFD.definedAtoms →
        l.eval I ∧ v (some ([], l.atom)) < v (some ([], r.head)) := by
      intro l hl hlStep hlD
      have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
        (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hlD
      rw [Lit.eval_of_isPos_true hp] at hlStep ⊢
      by_cases hbL : l.atom ∈ D.toPropFD.localAtoms
      · dsimp only [Istep] at hlStep
        rw [PropFD.overrideVal_of_mem _ _ hbL, PropFD.mem_restrictSet] at hlStep
        have hIb : I l.atom := hIterImpI m ⟨l.atom, hlD⟩ hlStep
        have hrm : rankD l.atom < m := by
          cases hm0 : m with
          | zero => rw [hm0] at hlStep; exact False.elim hlStep
          | succ k =>
            rw [hm0] at hlStep
            exact Nat.lt_succ_of_le (hRankMin ⟨l.atom, hlD⟩ hIb k hlStep)
        refine ⟨hIb, ?_⟩
        simp only [v, hIb, hbL, hIh, hhL, ↓reduceIte]
        change (2 * (rankD l.atom : ℤ) + 2) < (2 * (m : ℤ) + 2)
        omega
      · rcases (mem_definedAtoms_defNF_iff .lfp rs ds l.atom).mp hlD with h1 | ⟨d, hd, hbd'⟩
        · exact False.elim (hbL ((mem_localAtoms_defNF_iff .lfp rs ds l.atom).mpr h1))
        · dsimp only [Istep] at hlStep
          rw [PropFD.overrideVal_of_not_mem _ _ hbL,
            PropFD.applySubdefsVal_of_mem hWFD1.2.2.2.1 _ _
              (List.mem_map.mpr ⟨d, hd, rfl⟩) hbd'] at hlStep
          have hInSucc : (⟨l.atom, hlD⟩ : D.toPropFD.definedAtoms) ∈ f^[m + 1] ⊥ := by
            rw [Function.iterate_succ_apply', PropFD.op_apply]
            exact (DefNFFD.opFun_subdef hWF I (f^[m] ⊥) hd ⟨l.atom, hbd'⟩ hlD).mpr hlStep
          have hIb : I l.atom := hIterImpI (m + 1) ⟨l.atom, hlD⟩ hInSucc
          have hrm : rankD l.atom ≤ m := hRankMin ⟨l.atom, hlD⟩ hIb m hInSucc
          refine ⟨hIb, ?_⟩
          simp only [v, hIb, hbL, hIh, hhL, ↓reduceIte]
          change (2 * (rankD l.atom : ℤ) + 1) < (2 * (m : ℤ) + 2)
          omega
    have hLitOpen : ∀ l : Lit α, l.atom ∉ D.toPropFD.definedAtoms → (l.eval Istep ↔ l.eval I) := by
      intro l hnd
      apply Lit.eval_congr
      have hNotL : l.atom ∉ D.toPropFD.localAtoms :=
        fun h ↦ hnd (PropFD.localAtoms_subset_definedAtoms _ h)
      dsimp only [Istep]
      rw [PropFD.overrideVal_of_not_mem _ _ hNotL, PropFD.applySubdefsVal_of_not_mem _ _ _ (by
        rintro _ hd' hm; rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        exact hnd ((mem_definedAtoms_defNF_iff .lfp rs ds l.atom).mpr (Or.inr ⟨d, hd, hm⟩)))]
    cases rk : r.kind
    · rw [DefNFRule.eval_of_kind_conj _ rk] at hMemStep
      intro l hl hlD _
      rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hlD
      simpa using (hLitLt l hl (hMemStep l hl) hlD).2
    · rw [DefNFRule.eval_of_kind_disj _ rk] at hMemStep
      rcases hMemStep with ⟨l, hl, hlStep⟩
      by_cases hlD : l.atom ∈ D.toPropFD.definedAtoms
      · rcases hLitLt l hl hlStep hlD with ⟨hIl, hlt⟩
        exact Or.inr ⟨l, hl, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hlD),
          hIl, by simpa using hlt⟩
      · exact Or.inl ⟨l, hl,
          decide_eq_false (fun h ↦ hlD ((DefNFFD.mem_definedAtomsList D _).mp h)),
          (hLitOpen l hlD).mp hlStep⟩
  · -- Subdef rules for outer LFD (non-strict `≤`)
    rw [DLTheory.models_iff]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨r, hrSub, rfl⟩
    rw [singleLevelRuleFormula_lfp_eval [] false _ r ⟨I, v⟩]
    intro hIh
    change I r.head at hIh
    rcases List.mem_flatten.mp hrSub with ⟨_, hdMem, hrd⟩
    rcases List.mem_map.mp hdMem with ⟨d, hd, rfl⟩
    rcases hAlt d hd with ⟨_, hdsub⟩
    have hdWF := DefNFFD.wellFormed_subdef hWF hd
    have hdWFp := DefNFFD.wellFormed_toPropFD hdWF
    have hhSubD : r.head ∈ d.toPropFD.definedAtoms := DefNFFD.head_mem_definedAtoms hrd
    have hhD : r.head ∈ D.toPropFD.definedAtoms :=
      (mem_definedAtoms_defNF_iff .lfp rs ds r.head).mpr (Or.inr ⟨d, hd, hhSubD⟩)
    have hhNotL : r.head ∉ D.toPropFD.localAtoms := by
      have hdisj := Set.disjoint_right.mp
        (hWFD1.2.2.1 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩)) hhSubD
      intro hL; exact hdisj ((congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..)) ▸ hL)
    let m := rankD r.head
    have hMemStep : (⟨r.head, hhD⟩ : D.toPropFD.definedAtoms) ∈ f (f^[m] ⊥) := by
      have h1 := hRankSpec ⟨r.head, hhD⟩ hIh
      rwa [Function.iterate_succ_apply'] at h1
    rw [PropFD.op_apply, DefNFFD.opFun_subdef hWF I (f^[m] ⊥) hd ⟨r.head, hhSubD⟩ hhD] at hMemStep
    let Jm := PropFD.overrideVal I (PropFD.restrictSet
      (PropFD.localAtoms_subset_definedAtoms D.toPropFD) (f^[m] ⊥))
    have hModD : d.toPropFD.Models (PropFD.overrideVal Jm (d.toPropFD.val Jm)) :=
      PropFD.models_override_val d.toPropFD hdWFp Jm
    have hCompD := (DefNFFD.completion_iff_rules d _).mp
      (PropFD.models_imp_completion d.toPropFD hdWFp (DefNFFD.wellFormed_uniqueHeads hdWF) hModD)
      r hrd
    have hrEval : r.eval (PropFD.overrideVal Jm (d.toPropFD.val Jm)) := by
      rw [← hCompD, PropFD.overrideVal_of_mem _ _ hhSubD]; exact hMemStep
    have hLitLe : ∀ l ∈ r.lits, l.eval (PropFD.overrideVal Jm (d.toPropFD.val Jm)) →
        l.atom ∈ D.toPropFD.definedAtoms →
        l.eval I ∧ v (some ([], l.atom)) ≤ v (some ([], r.head)) := by
      intro l hl hlEv hlD
      have hrAll : r ∈ D.allRules := by
        rw [DefNFFD.allRules_mk]; exact List.mem_append_right _ hrSub
      have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNeg hrAll hl hlD
      rw [Lit.eval_of_isPos_true hp] at hlEv ⊢
      by_cases hbd' : l.atom ∈ d.toPropFD.definedAtoms
      · rw [PropFD.overrideVal_of_mem _ _ hbd'] at hlEv
        have hInSucc : (⟨l.atom, hlD⟩ : D.toPropFD.definedAtoms) ∈ f^[m + 1] ⊥ := by
          rw [Function.iterate_succ_apply', PropFD.op_apply]
          exact (DefNFFD.opFun_subdef hWF I (f^[m] ⊥) hd ⟨l.atom, hbd'⟩ hlD).mpr hlEv
        have hIb : I l.atom := hIterImpI (m + 1) ⟨l.atom, hlD⟩ hInSucc
        have hrm : rankD l.atom ≤ m := hRankMin ⟨l.atom, hlD⟩ hIb m hInSucc
        have hbNotL : l.atom ∉ D.toPropFD.localAtoms := by
          have hdisj := Set.disjoint_right.mp
            (hWFD1.2.2.1 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩)) hbd'
          intro hL; exact hdisj ((congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..)) ▸ hL)
        refine ⟨hIb, ?_⟩
        simp only [v, hIb, hbNotL, hIh, hhNotL, ↓reduceIte]
        change (2 * (rankD l.atom : ℤ) + 1) ≤ (2 * (m : ℤ) + 1)
        omega
      · rw [PropFD.overrideVal_of_not_mem _ _ hbd'] at hlEv
        have hbOccD : d.toPropFD.OccursAtom l.atom := by
          cases hdeq : d with
          | mk kd rsd dsd =>
            rw [hdeq, DefNFFD.subdefs_mk] at hdsub
            subst hdsub
            rw [hdeq, DefNFFD.allRules_mk, List.map_nil, List.flatten_nil, List.append_nil] at hrd
            rw [DefNFFD.toPropFD_mk, PropFD.occursAtom_mk]
            left
            refine ⟨r.toPropRule, List.mem_map.mpr ⟨r, hrd, rfl⟩, Or.inr ?_⟩
            rw [PropFormula.occurs_iff, DefNFRule.toPropRule_occursWithPol]
            exact Or.inl ⟨l, hl, hp.symm, rfl⟩
        have hbOpenD : l.atom ∈ d.toPropFD.openAtoms :=
          (PropFD.mem_openAtoms_iff ..).mpr ⟨hbOccD, hbd'⟩
        have hbLoc : l.atom ∈ D.toPropFD.localAtoms := by
          rcases hWFD1.2.2.2.2 d.toPropFD (List.mem_map.mpr ⟨d, hd, rfl⟩) hbOpenD with hOp | hL
          · exact False.elim (((PropFD.mem_openAtoms_iff ..).mp hOp).2
              (DefNFFD.toPropFD_mk .. ▸ hlD))
          · exact (congrArg PropFD.localAtoms (DefNFFD.toPropFD_mk ..)).symm ▸ hL
        dsimp only [Jm] at hlEv
        rw [PropFD.overrideVal_of_mem _ _ hbLoc, PropFD.mem_restrictSet] at hlEv
        have hIb : I l.atom := hIterImpI m ⟨l.atom, hlD⟩ hlEv
        have hrm : rankD l.atom < m := by
          cases hm0 : m with
          | zero => rw [hm0] at hlEv; exact False.elim hlEv
          | succ k =>
            rw [hm0] at hlEv
            exact Nat.lt_succ_of_le (hRankMin ⟨l.atom, hlD⟩ hIb k hlEv)
        refine ⟨hIb, ?_⟩
        simp only [v, hIb, hbLoc, hIh, hhNotL, ↓reduceIte]
        change (2 * (rankD l.atom : ℤ) + 2) ≤ (2 * (m : ℤ) + 1)
        omega
    have hLitOpen : ∀ l : Lit α, l.atom ∉ D.toPropFD.definedAtoms →
        (l.eval (PropFD.overrideVal Jm (d.toPropFD.val Jm)) ↔ l.eval I) := by
      intro l hnd
      apply Lit.eval_congr
      have hNotSub : l.atom ∉ d.toPropFD.definedAtoms := fun h ↦
        hnd ((mem_definedAtoms_defNF_iff .lfp rs ds l.atom).mpr (Or.inr ⟨d, hd, h⟩))
      have hNotL : l.atom ∉ D.toPropFD.localAtoms := fun h ↦
        hnd (PropFD.localAtoms_subset_definedAtoms _ h)
      rw [PropFD.overrideVal_of_not_mem _ _ hNotSub]
      dsimp only [Jm]
      rw [PropFD.overrideVal_of_not_mem _ _ hNotL]
    cases rk : r.kind
    · rw [DefNFRule.eval_of_kind_conj _ rk] at hrEval
      intro l hl hlD _
      rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hlD
      simpa using (hLitLe l hl (hrEval l hl) hlD).2
    · rw [DefNFRule.eval_of_kind_disj _ rk] at hrEval
      rcases hrEval with ⟨l, hl, hlEv⟩
      by_cases hlD : l.atom ∈ D.toPropFD.definedAtoms
      · rcases hLitLe l hl hlEv hlD with ⟨hIl, hle⟩
        exact Or.inr ⟨l, hl, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hlD),
          hIl, by simpa using hle⟩
      · exact Or.inl ⟨l, hl,
          decide_eq_false (fun h ↦ hlD ((DefNFFD.mem_definedAtomsList D _).mp h)),
          (hLitOpen l hlD).mp hlEv⟩
  · -- Child constraints for each depth-1 GFD `ds[i]`
    rw [DLTheory.models_iff]
    intro φ hφ
    rcases List.mem_flatten.mp hφ with ⟨_, hci, hφi⟩
    rcases List.mem_map.mp hci with ⟨⟨d, i⟩, hmemZip, rfl⟩
    have hget : ds[i]? = some d := by simpa using (List.mem_zipIdx_iff_getElem?).mp hmemZip
    have hi : i < ds.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    have hdEq : ds[i] = d := by
      rw [List.getElem?_eq_getElem hi] at hget; exact Option.some.inj hget
    subst hdEq
    have hdMem : ds[i] ∈ ds := List.getElem_mem hi
    rcases hAlt ds[i] hdMem with ⟨hdk, hdsub⟩
    have hdWF := DefNFFD.wellFormed_subdef hWF hdMem
    have hdWFp := DefNFFD.wellFormed_toPropFD hdWF
    have hSubMod : ds[i].toPropFD.Models I :=
      PropFD.models_imp_subdef_models (DefNFFD.toPropFD_mk .. ▸ hWFp)
        (DefNFFD.toPropFD_mk .. ▸ hModP) (List.mem_map.mpr ⟨ds[i], hdMem, rfl⟩)
    cases hdeq : ds[i] with
    | mk kd rsd dsd =>
      rw [hdeq, DefNFFD.kind_mk] at hdk
      rw [hdeq, DefNFFD.subdefs_mk] at hdsub
      subst hdk; subst hdsub
      dsimp only at hφi
      rw [hdeq, singleLevelConstraintsAt_mk] at hφi
      simp only [List.map_nil, List.flatten_nil, List.zipIdx_nil, List.append_nil,
        List.mem_append, List.nil_append] at hφi
      have hNoNegSub : ∀ a ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms,
          ¬ (DefNFFD.mk .gfp rsd []).toPropFD.OccursWithPol false a := by
        intro a ha; rw [DefNFFD.toPropFD_mk]
        exact ((PropFD.wellFormed_mk ..).mp
          (DefNFFD.toPropFD_mk .. ▸ (hdeq ▸ hdWFp))).2.1 a (DefNFFD.toPropFD_mk .. ▸ ha)
      rcases hφi with hZero | hRule
      · rcases List.mem_map.mp hZero with ⟨h, hh, rfl⟩
        simp only [DefNFFD.kind_mk, DLFormula.eval_imp, DLFormula.eval_atom, DLFormula.eval_dlEq]
        intro hIh
        have hhD : h ∈ ds[i].toPropFD.definedAtoms := by
          rw [hdeq]; exact (DefNFFD.mem_definedAtomsList _ h).mp hh
        change I h at hIh
        simp [v, hi, hhD, hIh]
      · rcases List.mem_map.mp hRule with ⟨r, hr, rfl⟩
        rw [singleLevelRuleFormula_gfp_eval [i] true _ r ⟨I, v⟩]
        intro hNIh
        change ¬ I r.head at hNIh
        have hhD : r.head ∈ ds[i].toPropFD.definedAtoms := by
          rw [hdeq]; exact (mem_definedAtoms_defNF_iff .gfp rsd [] r.head).mpr (Or.inl ⟨r, hr, rfl⟩)
        let g := ds[i].toPropFD.op hdWFp I
        let k := Nat.find (hSubRank i hi ⟨r.head, hhD⟩ hNIh)
        have hNotMem : (⟨r.head, hhD⟩ : ds[i].toPropFD.definedAtoms) ∉ g (g^[k] ⊤) := by
          have h1 := Nat.find_spec (hSubRank i hi ⟨r.head, hhD⟩ hNIh)
          rwa [Function.iterate_succ_apply'] at h1
        have hdkGfp : ds[i].toPropFD.kind = .gfp := by
          rw [hdeq, DefNFFD.toPropFD_mk, PropFD.kind_mk]
        have hIterSup : ∀ n : ℕ, ds[i].toPropFD.val I ≤ g^[n] ⊤ := by
          intro n
          induction n with
          | zero => exact le_top
          | succ n ih =>
            rw [Function.iterate_succ_apply', PropFD.val_eq_gfp _ hdWFp I hdkGfp, ← g.map_gfp]
            exact g.monotone ((PropFD.val_eq_gfp _ hdWFp I hdkGfp) ▸ ih)
        have hNotIterImpNI : ∀ (n : ℕ) (a : ds[i].toPropFD.definedAtoms),
            a ∉ g^[n] ⊤ → ¬ I a.1 := fun n a hna hIa ↦
          hna (hIterSup n (((PropFD.models_iff I ds[i].toPropFD).mp hSubMod a).mp hIa))
        have hLocEqD : (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms =
            (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms := by
          ext x; simp [mem_localAtoms_defNF_iff, mem_definedAtoms_defNF_iff]
        have hNotEval : ¬ r.eval (PropFD.overrideVal I (g^[k] ⊤)) := by
          intro hev
          apply hNotMem
          rw [PropFD.op_apply]
          have hStepCast : ∀ (E : DefNFFD α) (he : E = .mk .gfp rsd [])
              (X : Set E.toPropFD.definedAtoms) (hb : r.head ∈ E.toPropFD.definedAtoms),
              (⟨r.head, hb⟩ : E.toPropFD.definedAtoms) ∈ E.toPropFD.opFun I X ↔
                r.eval (PropFD.overrideVal I X) := by
            rintro _ rfl X hb
            have hbL : r.head ∈ (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms := hLocEqD ▸ hb
            rw [DefNFFD.opFun_local I X ⟨r.head, hb⟩ hbL]
            have hOvrEq : PropFD.overrideVal (PropFD.applySubdefsVal ([] : List (PropFD α)) I
                (PropFD.overrideVal I (PropFD.restrictSet
                  (PropFD.localAtoms_subset_definedAtoms _) X)))
                (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) X) =
                PropFD.overrideVal I X := by
              funext x; apply propext
              by_cases hx : x ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms
              · rw [PropFD.overrideVal_of_mem _ _ (hLocEqD ▸ hx), PropFD.overrideVal_of_mem _ _ hx,
                  PropFD.mem_restrictSet]
              · have hxL : x ∉ (DefNFFD.mk .gfp rsd []).toPropFD.localAtoms := by rwa [hLocEqD]
                rw [PropFD.overrideVal_of_not_mem _ _ hxL, PropFD.overrideVal_of_not_mem _ _ hx]
                exact PropFD.applySubdefsVal_of_not_mem [] _ _ (by simp)
            rw [List.map_nil, hOvrEq]
            exact DefNFFD.evalRuleList_unique (hdeq ▸ hdWF) _ hr
          exact (hStepCast ds[i] hdeq (g^[k] ⊤) hhD).mpr hev
        have hLitNotEval : ∀ l ∈ r.lits, ¬ l.eval (PropFD.overrideVal I (g^[k] ⊤)) →
            l.atom ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms →
            ¬ l.eval I ∧ v (some ([i], l.atom)) < v (some ([i], r.head)) := by
          intro l hl hnl hlD
          have hp := DefNFFD.rule_lits_pos_of_noNeg hNoNegSub
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hl hlD
          rw [Lit.eval_of_isPos_true hp] at hnl ⊢
          have hbD : l.atom ∈ ds[i].toPropFD.definedAtoms := hdeq ▸ hlD
          rw [PropFD.overrideVal_of_mem _ _ hbD] at hnl
          have hNIb : ¬ I l.atom := hNotIterImpNI k ⟨l.atom, hbD⟩ hnl
          have hklt : Nat.find (hSubRank i hi ⟨l.atom, hbD⟩ hNIb) < k := by
            cases hk0 : k with
            | zero => rw [hk0] at hnl; exact False.elim (hnl trivial)
            | succ k' =>
              rw [hk0] at hnl
              exact Nat.lt_succ_of_le (Nat.find_min' (hSubRank i hi ⟨l.atom, hbD⟩ hNIb) hnl)
          refine ⟨hNIb, ?_⟩
          simp only [v, hi, hbD, hhD, hNIb, hNIh, ↓reduceDIte]
          change (Nat.find (hSubRank i hi ⟨l.atom, hbD⟩ hNIb) + 1 : ℤ) < (k + 1 : ℤ)
          omega
        have hLitOpen : ∀ l : Lit α, l.atom ∉ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms →
            (l.eval (PropFD.overrideVal I (g^[k] ⊤)) ↔ l.eval I) := fun l hnd ↦
          Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ (hdeq ▸ hnd))
        cases rk : r.kind
        · rw [DefNFRule.eval_of_kind_conj _ rk] at hNotEval
          push Not at hNotEval
          rcases hNotEval with ⟨l, hl, hnl⟩
          by_cases hlD : l.atom ∈ (DefNFFD.mk .gfp rsd []).toPropFD.definedAtoms
          · rcases hLitNotEval l hl hnl hlD with ⟨hnlI, hlt⟩
            exact Or.inr ⟨l, hl, decide_eq_true ((DefNFFD.mem_definedAtomsList _ _).mpr hlD),
              hnlI, by simpa using hlt⟩
          · exact Or.inl ⟨l, hl,
              decide_eq_false (fun h ↦ hlD ((DefNFFD.mem_definedAtomsList _ _).mp h)),
              fun h ↦ hnl ((hLitOpen l hlD).mpr h)⟩
        · rw [DefNFRule.eval_of_kind_disj _ rk] at hNotEval
          push Not at hNotEval
          intro l hl hlD _
          rw [decide_eq_true_eq, DefNFFD.mem_definedAtomsList] at hlD
          simpa using (hLitNotEval l hl (hNotEval l hl) hlD).2

/-- Duality equivalence for `singleLevelDL`: `⟨I, v⟩` models `singleLevelDL D` iff
`⟨flipOn D.definedAtoms I, v⟩` models `singleLevelDL (D.dual D.definedAtoms)`. -/
private theorem singleLevel_dual_equiv {α : Type*} [DecidableEq α] (D : DefNFFD α)
    (hWF : D.WellFormed) (I : α → Prop) (v : SingleDLVar α → ℤ) :
    DLTheory.Models ⟨I, v⟩ (singleLevelDL D) ↔
      DLTheory.Models ⟨flipOn D.toPropFD.definedAtoms I, v⟩
        (singleLevelDL (D.dual D.toPropFD.definedAtoms)) := by
  let S := D.toPropFD.definedAtoms
  have hNoNeg : ∀ a ∈ S, ¬ D.toPropFD.OccursWithPol false a := by
    cases D with
    | mk k rs ds =>
      intro a ha; rw [DefNFFD.toPropFD_mk]
      exact ((PropFD.wellFormed_mk ..).mp
        (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hWF)).2.1
        a (DefNFFD.toPropFD_mk .. ▸ ha)
  have hSub : ∀ (E : DefNFFD α) (path : SubdefPath), E.WellFormed → E.toPropFD.definedAtoms ⊆ S →
      (∀ a ∈ S, ¬ E.toPropFD.OccursWithPol false a) →
      (DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsAt path E) ↔
        DLTheory.Models ⟨flipOn S I, v⟩ (singleLevelConstraintsAt path (E.dual S))) := by
    intro E
    induction E using DefNFFD.ind with
    | hmk k rs ds ih =>
      intro path hWFE hSubE hNoNegE
      have hEdef : ((DefNFFD.mk k rs ds).dual S).toPropFD.definedAtoms =
          (DefNFFD.mk k rs ds).toPropFD.definedAtoms := DefNFFD.dual_definedAtoms S _
      have hIsDefEq : (fun a ↦ decide (a ∈ ((DefNFFD.mk k rs ds).dual S).definedAtomsList)) =
          (fun a ↦ decide (a ∈ (DefNFFD.mk k rs ds).definedAtomsList)) := by
        funext a
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, DefNFFD.mem_definedAtomsList, hEdef]
      have hRuleEq : ∀ (strict : Bool) (r : DefNFRule α) (hr : r ∈ (DefNFFD.mk k rs ds).allRules),
          (singleLevelRuleFormula path k strict
              (fun a ↦ decide (a ∈ (DefNFFD.mk k rs ds).definedAtomsList)) r).eval ⟨I, v⟩ ↔
            (singleLevelRuleFormula path k.swap strict
              (fun a ↦ decide (a ∈ ((DefNFFD.mk k rs ds).dual S).definedAtomsList))
              (r.dual S)).eval ⟨flipOn S I, v⟩ := by
        intro strict r hr
        rw [hIsDefEq]
        have hhS : r.head ∈ S := hSubE (DefNFFD.head_mem_definedAtoms hr)
        have hposR : ∀ l ∈ r.lits, l.atom ∈ S → l.isPos = true := fun l hl hS ↦
          DefNFFD.rule_lits_pos_of_noNeg hNoNegE hr hl hS
        classical
        have hLitDual : ∀ l ∈ r.lits,
            ((if l.atom ∈ S then l else l.flip).atom = l.atom) ∧
            ((if l.atom ∈ S then l else l.flip).eval (flipOn S I) ↔ ¬ l.eval I) := by
          intro l hl
          refine ⟨by split_ifs <;> simp, ?_⟩
          by_cases hm : l.atom ∈ S
          · simp only [hm, ↓reduceIte]
            rw [Lit.eval_of_isPos_true (hposR l hl hm), Lit.eval_of_isPos_true (hposR l hl hm),
              flipOn_of_mem hm]
          · simp only [hm, ↓reduceIte, Lit.flip_eval]
            exact not_congr (Lit.eval_congr (flipOn_of_not_mem hm))
        cases k with
        | lfp =>
          rw [FixpointKind.swap_lfp, singleLevelRuleFormula_lfp_eval,
            singleLevelRuleFormula_gfp_eval, DefNFRule.dual_head]
          dsimp only
          rw [flipOn_of_mem hhS, not_not]
          refine imp_congr_right fun _ ↦ ?_
          cases rk : r.kind
          · rw [DefNFRule.dual_kind, rk, DefNFKind.swap_conj]
            constructor
            · intro h l' hl' hdef hnev
              rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
              rcases hLitDual l hl with ⟨haEq, hevEq⟩
              rw [haEq] at hdef ⊢; rw [hevEq, not_not] at hnev
              simpa [DefNFRule.dual_head] using h l hl hdef hnev
            · intro h l hl hdef hev
              rcases hLitDual l hl with ⟨haEq, hevEq⟩
              have h1 := h (if l.atom ∈ S then l else l.flip)
                ((DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩)
                (by rwa [haEq]) (by rwa [hevEq, not_not])
              simpa [haEq, DefNFRule.dual_head] using h1
          · rw [DefNFRule.dual_kind, rk, DefNFKind.swap_disj]
            refine or_congr ?_ ?_
            · constructor
              · rintro ⟨l, hl, hnd, hev⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨if l.atom ∈ S then l else l.flip,
                  (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
                  by rwa [haEq], by rwa [hevEq, not_not]⟩
              · rintro ⟨l', hl', hnd, hnev⟩
                rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨l, hl, by rwa [haEq] at hnd, by rwa [hevEq, not_not] at hnev⟩
            · constructor
              · rintro ⟨l, hl, hd, hev, hcmp⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨if l.atom ∈ S then l else l.flip,
                  (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
                  by rwa [haEq], by rwa [hevEq, not_not],
                  by simpa [haEq, DefNFRule.dual_head] using hcmp⟩
              · rintro ⟨l', hl', hd, hnev, hcmp⟩
                rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨l, hl, by rwa [haEq] at hd, by rwa [hevEq, not_not] at hnev,
                  by simpa [haEq, DefNFRule.dual_head] using hcmp⟩
        | gfp =>
          rw [FixpointKind.swap_gfp, singleLevelRuleFormula_gfp_eval,
            singleLevelRuleFormula_lfp_eval, DefNFRule.dual_head]
          dsimp only
          rw [flipOn_of_mem hhS]
          refine imp_congr_right fun _ ↦ ?_
          cases rk : r.kind
          · rw [DefNFRule.dual_kind, rk, DefNFKind.swap_conj]
            refine or_congr ?_ ?_
            · constructor
              · rintro ⟨l, hl, hnd, hnev⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨if l.atom ∈ S then l else l.flip,
                  (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
                  by rwa [haEq], hevEq.mpr hnev⟩
              · rintro ⟨l', hl', hnd, hev⟩
                rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨l, hl, by rwa [haEq] at hnd, hevEq.mp hev⟩
            · constructor
              · rintro ⟨l, hl, hd, hnev, hcmp⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨if l.atom ∈ S then l else l.flip,
                  (DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩,
                  by rwa [haEq], hevEq.mpr hnev,
                  by simpa [haEq, DefNFRule.dual_head] using hcmp⟩
              · rintro ⟨l', hl', hd, hev, hcmp⟩
                rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
                rcases hLitDual l hl with ⟨haEq, hevEq⟩
                exact ⟨l, hl, by rwa [haEq] at hd, hevEq.mp hev,
                  by simpa [haEq, DefNFRule.dual_head] using hcmp⟩
          · rw [DefNFRule.dual_kind, rk, DefNFKind.swap_disj]
            constructor
            · intro h l' hl' hdef hev
              rcases (DefNFRule.mem_dual_lits S r l').mp hl' with ⟨l, hl, rfl⟩
              rcases hLitDual l hl with ⟨haEq, hevEq⟩
              rw [haEq] at hdef ⊢
              simpa [DefNFRule.dual_head] using h l hl hdef (hevEq.mp hev)
            · intro h l hl hdef hnev
              rcases hLitDual l hl with ⟨haEq, hevEq⟩
              have h1 := h (if l.atom ∈ S then l else l.flip)
                ((DefNFRule.mem_dual_lits S r _).mpr ⟨l, hl, rfl⟩)
                (by rwa [haEq]) (hevEq.mpr hnev)
              simpa [haEq, DefNFRule.dual_head] using h1
      rw [DefNFFD.dual_mk, singleLevelConstraintsAt_mk, singleLevelConstraintsAt_mk,
        DLTheory.models_append, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append, DLTheory.models_append, DLTheory.models_append]
      refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
      · rw [singleLevelZeroConstraints_models_iff, singleLevelZeroConstraints_models_iff,
          ← DefNFFD.dual_mk, hEdef]
        refine forall₂_congr fun h hh ↦ ?_
        have hhS : h ∈ S := hSubE hh
        cases k <;> simp [DefNFFD.dual_mk, DefNFFD.kind_mk, FixpointKind.swap_lfp,
          FixpointKind.swap_gfp, flipOn_of_mem hhS]
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun r hr ↦ ?_
        have h1 := hRuleEq true r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        simpa only [DefNFFD.dual_mk] using h1
      · have hFlat : ((ds.map (DefNFFD.dual S)).map DefNFFD.allRules).flatten =
            (ds.map DefNFFD.allRules).flatten.map (DefNFRule.dual S) := by
          rw [List.map_flatten, List.map_map, List.map_map]
          congr 1; exact List.map_congr_left fun d _ ↦ DefNFFD.dual_allRules S d
        rw [hFlat, DLTheory.models_iff, DLTheory.models_iff]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun r hr ↦ ?_
        have h1 := hRuleEq false r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_right _ hr)
        simpa only [DefNFFD.dual_mk] using h1
      · rw [DLTheory.models_iff, DLTheory.models_iff]
        constructor
        · intro h φ hφ'
          rcases List.mem_flatten.mp hφ' with ⟨_, hci, hφ⟩
          rcases List.mem_map.mp hci with ⟨⟨d', i⟩, hmemZip, rfl⟩
          have hget : (ds.map (DefNFFD.dual S))[i]? = some d' := by
            simpa using (List.mem_zipIdx_iff_getElem?).mp hmemZip
          have hi : i < ds.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hget
          have hd'Eq : ds[i].dual S = d' := Option.some.inj hget
          subst hd'Eq
          have hdMem : ds[i] ∈ ds := List.getElem_mem hi
          have hSubDi : ds[i].toPropFD.definedAtoms ⊆ S := fun x hx ↦
            hSubE ((mem_definedAtoms_defNF_iff k rs ds x).mpr (Or.inr ⟨ds[i], hdMem, hx⟩))
          have hNoNegDi : ∀ a ∈ S, ¬ ds[i].toPropFD.OccursWithPol false a := fun a ha hocc ↦
            hNoNegE a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
              (Or.inr ⟨ds[i].toPropFD, List.mem_map.mpr ⟨ds[i], hdMem, rfl⟩, hocc⟩))
          refine (DLTheory.models_iff ..).mp
            ((ih ds[i] hdMem (path ++ [i]) (DefNFFD.wellFormed_subdef hWFE hdMem) hSubDi
              hNoNegDi).mp ?_) φ hφ
          rw [DLTheory.models_iff]
          intro ψ hψ
          refine h ψ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(ds[i], i), ?_, rfl⟩, hψ⟩)
          rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
        · intro h φ hφ'
          rcases List.mem_flatten.mp hφ' with ⟨_, hci, hφ⟩
          rcases List.mem_map.mp hci with ⟨⟨d, i⟩, hmemZip, rfl⟩
          have hget : ds[i]? = some d := by
            simpa using (List.mem_zipIdx_iff_getElem?).mp hmemZip
          have hi : i < ds.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          rw [List.getElem?_eq_getElem hi] at hget
          have hdEq : ds[i] = d := Option.some.inj hget
          subst hdEq
          have hdMem : ds[i] ∈ ds := List.getElem_mem hi
          have hSubDi : ds[i].toPropFD.definedAtoms ⊆ S := fun x hx ↦
            hSubE ((mem_definedAtoms_defNF_iff k rs ds x).mpr (Or.inr ⟨ds[i], hdMem, hx⟩))
          have hNoNegDi : ∀ a ∈ S, ¬ ds[i].toPropFD.OccursWithPol false a := fun a ha hocc ↦
            hNoNegE a ha (DefNFFD.toPropFD_mk .. ▸ (PropFD.occursWithPol_mk ..).mpr
              (Or.inr ⟨ds[i].toPropFD, List.mem_map.mpr ⟨ds[i], hdMem, rfl⟩, hocc⟩))
          refine (DLTheory.models_iff ..).mp
            ((ih ds[i] hdMem (path ++ [i]) (DefNFFD.wellFormed_subdef hWFE hdMem) hSubDi
              hNoNegDi).mpr ?_) φ hφ
          rw [DLTheory.models_iff]
          intro ψ hψ
          refine h ψ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(ds[i].dual S, i), ?_, rfl⟩, hψ⟩)
          rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
  rw [singleLevelDL_models_iff, singleLevelDL_models_iff]
  refine and_congr ?_ (hSub D [] hWF Set.Subset.rfl hNoNeg)
  rw [DefNFFD.completion_iff_rules D I, DefNFFD.completion_iff_rules (D.dual S) (flipOn S I),
    DefNFFD.dual_allRules]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r hr ↦ ?_
  have hhS : r.head ∈ S := DefNFFD.head_mem_definedAtoms hr
  rw [DefNFRule.dual_head, flipOn_of_mem hhS,
    DefNFRule.dual_eval (fun l hl hS ↦ DefNFFD.rule_lits_pos_of_noNeg hNoNeg hr hl hS)]
  exact not_iff_not.symm

/-- **Proposition 4.5 (sharp repaired form, `main.tex:424-426`)**: for every well-formed `DefNFFD`
of alternating nesting depth at most 2 (`D.IsAltDepthLeTwo`), `I` models `D` iff `I` extends to a
model of the repaired single-level `PC(DL)` reduction `singleLevelDL D`. -/
theorem singleLevelDL_equiv_of_altDepthLeTwo {α : Type*} [DecidableEq α] (D : DefNFFD α)
    (hWF : D.WellFormed) (hAlt : D.IsAltDepthLeTwo) (I : α → Prop) :
    D.Models I ↔ ∃ v : SingleDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (singleLevelDL D) := by
  cases D with
  | mk k rs ds =>
    rw [DefNFFD.isAltDepthLeTwo_mk] at hAlt
    cases k with
    | lfp =>
      have hAlt' : ∀ d ∈ ds, d.kind = .gfp ∧ d.subdefs = [] := by
        intro d hd
        rcases hAlt d hd with ⟨hdk, hdsub⟩
        refine ⟨?_, hdsub⟩
        cases hk : d.kind with
        | lfp => exact False.elim (hdk hk)
        | gfp => rfl
      exact ⟨singleLevel_complete_altLeTwo_lfp hWF hAlt' I,
        fun ⟨v, hv⟩ ↦ singleLevel_sound_altLeTwo_lfp hWF hAlt' I v hv⟩
    | gfp =>
      let S := (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms
      have hWFd : ((DefNFFD.mk .gfp rs ds).dual S).WellFormed :=
        DefNFFD.dual_wellFormed hWF Set.Subset.rfl
      have hAltD : ∀ d' ∈ ds.map (DefNFFD.dual S), d'.kind = .gfp ∧ d'.subdefs = [] := by
        rintro _ hd'
        rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        rcases hAlt d hd with ⟨hdk, hdsub⟩
        cases hdeq : d with
        | mk kd rsd dsd =>
          rw [hdeq, DefNFFD.kind_mk] at hdk
          rw [hdeq, DefNFFD.subdefs_mk] at hdsub
          cases kd with
          | gfp => exact False.elim (hdk rfl)
          | lfp =>
            subst hdsub
            rw [DefNFFD.dual_mk, FixpointKind.swap_lfp, List.map_nil, DefNFFD.kind_mk,
              DefNFFD.subdefs_mk]
            exact ⟨rfl, rfl⟩
      rw [← DefNFFD.dual_models_iff hWF I, DefNFFD.dual_mk, FixpointKind.swap_gfp]
      constructor
      · intro hM
        rcases singleLevel_complete_altLeTwo_lfp (by simpa only [DefNFFD.dual_mk,
            FixpointKind.swap_gfp] using hWFd) hAltD (flipOn S I) hM with ⟨v, hv⟩
        exact ⟨v, (singleLevel_dual_equiv (.mk .gfp rs ds) hWF I v).mpr
          (by simpa only [DefNFFD.dual_mk, FixpointKind.swap_gfp] using hv)⟩
      · rintro ⟨v, hv⟩
        exact singleLevel_sound_altLeTwo_lfp (by simpa only [DefNFFD.dual_mk,
            FixpointKind.swap_gfp] using hWFd) hAltD (flipOn S I) v
          (by simpa only [DefNFFD.dual_mk, FixpointKind.swap_gfp] using
            (singleLevel_dual_equiv (.mk .gfp rs ds) hWF I v).mp hv)

end Papers.arxiv_1007_3819
