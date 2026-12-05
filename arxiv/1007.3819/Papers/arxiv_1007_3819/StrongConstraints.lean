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

public import Papers.arxiv_1007_3819.SCCOptimization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Single-Level SCC Optimization (Proposition 4.8) and Stronger Tightness Constraints (Equation (9))

This module completes Section 4.2.5–4.2.6 (`main.tex:465-477`):

1. **Proposition 4.8 for the repaired single-level reduction (`singleLevelDLSCC`)**:
   Restricting single-level constraints (repaired Equations (3)–(8)) to nontrivial SCCs and treating
   cross-SCC body literals as open is equivalent to `singleLevelDL`
   (`proposition_4_8_singleLevel_scc_equiv`) and hence to `D.Models I` for every well-formed
   `DefNFFD` of alternating depth at most 2 (`proposition_4_8_singleLevel_scc_models_iff`).

2. **Section 4.2.6 Equation (9) stronger tightness constraints (`main.tex:471-477`)**:
   We formalize literal Equation (9) (`literalEq9`), exhibit the base-rule boundary counterexample
   (`eq9_empty_body_counterexample`) when `BL_def(D, r) = ∅`, and prove exact soundness and
   completeness (`strongConjLFD_equiv_of_flat_lfp`) of the boundary-safe stronger conjunctive
   constraint (`strongConjLFDConstraint`, reducing identically to literal Eq. (9) whenever
   `BL_def(D, r) ≠ ∅`) on arbitrary well-formed flat LFDs.

## Main definitions

- `singleLevelZeroConstraintsSCC`, `singleLevelConstraintsSCCAt`, `singleLevelDLSCC`:
  SCC-optimized single-level `PC(DL)` reduction.
- `literalEq9`, `strongConjLFDConstraint`, `singleLevelDLStrongConj`: Section 4.2.6 Equation (9)
  stronger tightness constraints for conjunctive LFD rules.

## Main results

- `proposition_4_8_singleLevel_scc_equiv`, `proposition_4_8_singleLevel_scc_models_iff`:
  **Proposition 4.8** (`main.tex:465-470`) for `singleLevelDLSCC`.
- `eq9_empty_body_counterexample`, `strongConjLFD_equiv_of_flat_lfp`: boundary counterexample and
  exact equivalence for Section 4.2.6 Equation (9).
-/

public section

namespace Papers.arxiv_1007_3819

/-! ### Proposition 4.8 for the Repaired Single-Level Reduction (`singleLevelDLSCC`) -/

/-- SCC-restricted zero constraints (Equations (3)–(4)) only for atoms in nontrivial SCCs of `D`. -/
noncomputable def singleLevelZeroConstraintsSCC {α : Type*} (path : SubdefPath) (D : DefNFFD α) :
    DLTheory α (SingleDLVar α) := by
  classical
  exact (D.definedAtomsList.filter fun h ↦ decide (D.InNontrivialSCC h)).map fun h ↦
    match D.kind with
    | .gfp => .imp (.atom h) (.dlEq (some (path, h)) none)
    | .lfp => .imp (.not (.atom h)) (.dlEq (some (path, h)) none)

/-- SCC-optimized single-level constraints for a node `D` at address `path` (`main.tex:465-470`). -/
noncomputable def singleLevelConstraintsSCCAt {α : Type*} (path : SubdefPath) :
    DefNFFD α → DLTheory α (SingleDLVar α)
  | .mk k rs ds => by
    classical
    let D : DefNFFD α := .mk k rs ds
    let isDef (h : α) : α → Bool := fun b ↦ decide (b ∈ D.toPropFD.definedAtoms ∧ D.SameSCC h b)
    let subRules : List (DefNFRule α) := (ds.map DefNFFD.allRules).flatten
    exact singleLevelZeroConstraintsSCC path D ++
      (rs.filter fun r ↦ decide (D.InNontrivialSCC r.head)).map
        (fun r ↦ singleLevelRuleFormula path k true (isDef r.head) r) ++
      (subRules.filter fun r ↦ decide (D.InNontrivialSCC r.head)).map
        (fun r ↦ singleLevelRuleFormula path k false (isDef r.head) r) ++
      (ds.zipIdx.attach.map fun ⟨⟨d, i⟩, _⟩ ↦
        singleLevelConstraintsSCCAt (path ++ [i]) d).flatten
termination_by D => sizeOf D
decreasing_by
  have hmem : d ∈ ds := by
    have hget : ds[i]? = some d := by simpa using (List.mem_zipIdx_iff_getElem?).mp ‹_›
    exact List.mem_of_getElem? hget
  have h1 := List.sizeOf_lt_of_mem hmem
  simp only [DefNFFD.mk.sizeOf_spec]; omega

private theorem singleLevelConstraintsSCCAt_mk {α : Type*} (path : SubdefPath)
    (k : FixpointKind) (rs : List (DefNFRule α)) (ds : List (DefNFFD α)) :
    singleLevelConstraintsSCCAt path (.mk k rs ds) = by
      classical
      let D : DefNFFD α := .mk k rs ds
      let isDef (h : α) : α → Bool := fun b ↦ decide (b ∈ D.toPropFD.definedAtoms ∧ D.SameSCC h b)
      exact singleLevelZeroConstraintsSCC path D ++
        (rs.filter fun r ↦ decide (D.InNontrivialSCC r.head)).map
          (fun r ↦ singleLevelRuleFormula path k true (isDef r.head) r) ++
        ((ds.map DefNFFD.allRules).flatten.filter fun r ↦ decide (D.InNontrivialSCC r.head)).map
          (fun r ↦ singleLevelRuleFormula path k false (isDef r.head) r) ++
        (ds.zipIdx.map fun ⟨d, i⟩ ↦ singleLevelConstraintsSCCAt (path ++ [i]) d).flatten := by
  rw [singleLevelConstraintsSCCAt]
  congr 2
  have h : ∀ l : List (DefNFFD α × ℕ),
      (l.attach.map fun ⟨⟨d, i⟩, _⟩ ↦ singleLevelConstraintsSCCAt (path ++ [i]) d) =
        l.map fun ⟨d, i⟩ ↦ singleLevelConstraintsSCCAt (path ++ [i]) d := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg (List.cons _) ih
  exact h ds.zipIdx

/-- Complete SCC-optimized single-level `PC(DL)` reduction of a `DefNFFD`. -/
noncomputable def singleLevelDLSCC {α : Type*} (D : DefNFFD α) : DLTheory α (SingleDLVar α) :=
  D.completionDL ++ singleLevelConstraintsSCCAt [] D

theorem singleLevelDLSCC_models_iff {α : Type*} (D : DefNFFD α)
    (M : DLInterp α (SingleDLVar α)) :
    DLTheory.Models M (singleLevelDLSCC D) ↔
      (∀ φ ∈ D.toPropFD.completion, φ.eval M.prop) ∧
        DLTheory.Models M (singleLevelConstraintsSCCAt [] D) := by
  rw [singleLevelDLSCC, DLTheory.models_append, DefNFFD.completionDL_models_iff]

/-- **Proposition 4.8 (single-level form, `main.tex:465-470`)**: for any well-formed `DefNFFD`,
`I` extends to a model of `singleLevelDLSCC D` iff `I` extends to a model of `singleLevelDL D`. -/
theorem proposition_4_8_singleLevel_scc_equiv {α : Type*} [DecidableEq α] (D : DefNFFD α)
    (hWF : D.WellFormed) (I : α → Prop) :
    (∃ v : SingleDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (singleLevelDLSCC D)) ↔
      (∃ v : SingleDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (singleLevelDL D)) := by
  classical
  have hFwd : ∀ (D' : DefNFFD α) (path : SubdefPath) (v : SingleDLVar α → ℤ),
      DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsAt path D') →
      DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsSCCAt path D') := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k rs ds ih =>
      intro path v hFull
      rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append] at hFull
      rcases hFull with ⟨⟨⟨hZ, hLoc⟩, hSubR⟩, hRec⟩
      rw [singleLevelConstraintsSCCAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append]
      have hRule : ∀ (r : DefNFRule α) (strict : Bool),
          (singleLevelRuleFormula path k strict
            (fun a ↦ decide (a ∈ (DefNFFD.mk k rs ds).definedAtomsList)) r).eval ⟨I, v⟩ →
          (singleLevelRuleFormula path k strict
            (fun b ↦ decide (b ∈ (DefNFFD.mk k rs ds).toPropFD.definedAtoms ∧
              (DefNFFD.mk k rs ds).SameSCC r.head b)) r).eval ⟨I, v⟩ := by
        intro r strict hR
        cases k with
        | lfp =>
          rw [singleLevelRuleFormula_lfp_eval] at hR ⊢
          intro hIh; have h1 := hR hIh
          cases hk : r.kind with
          | conj =>
            rw [hk] at h1
            intro lit hlit hdef hev
            exact h1 lit hlit
              (decide_eq_true ((DefNFFD.mem_definedAtomsList _ _).mpr (of_decide_eq_true hdef).1))
              hev
          | disj =>
            rw [hk] at h1
            rcases h1 with ⟨lit, hlit, hndef, hev⟩ | ⟨lit, hlit, hdef, hev, hcmp⟩
            · left
              have hnm : lit.atom ∉ (DefNFFD.mk .lfp rs ds).toPropFD.definedAtoms := fun h ↦
                of_decide_eq_false hndef ((DefNFFD.mem_definedAtomsList _ _).mpr h)
              exact ⟨lit, hlit, decide_eq_false (fun h ↦ hnm h.1), hev⟩
            · by_cases hSame : (DefNFFD.mk .lfp rs ds).SameSCC r.head lit.atom
              · right
                exact ⟨lit, hlit, decide_eq_true
                  ⟨(DefNFFD.mem_definedAtomsList _ _).mp (of_decide_eq_true hdef), hSame⟩,
                  hev, hcmp⟩
              · exact Or.inl ⟨lit, hlit, decide_eq_false (fun h ↦ hSame h.2), hev⟩
        | gfp =>
          rw [singleLevelRuleFormula_gfp_eval] at hR ⊢
          intro hNIh; have h1 := hR hNIh
          cases hk : r.kind with
          | disj =>
            rw [hk] at h1
            intro lit hlit hdef hnev
            exact h1 lit hlit
              (decide_eq_true ((DefNFFD.mem_definedAtomsList _ _).mpr (of_decide_eq_true hdef).1))
              hnev
          | conj =>
            rw [hk] at h1
            rcases h1 with ⟨lit, hlit, hndef, hnev⟩ | ⟨lit, hlit, hdef, hnev, hcmp⟩
            · left
              have hnm : lit.atom ∉ (DefNFFD.mk .gfp rs ds).toPropFD.definedAtoms := fun h ↦
                of_decide_eq_false hndef ((DefNFFD.mem_definedAtomsList _ _).mpr h)
              exact ⟨lit, hlit, decide_eq_false (fun h ↦ hnm h.1), hnev⟩
            · by_cases hSame : (DefNFFD.mk .gfp rs ds).SameSCC r.head lit.atom
              · right
                exact ⟨lit, hlit, decide_eq_true
                  ⟨(DefNFFD.mem_definedAtomsList _ _).mp (of_decide_eq_true hdef), hSame⟩,
                  hnev, hcmp⟩
              · exact Or.inl ⟨lit, hlit, decide_eq_false (fun h ↦ hSame h.2), hnev⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [DLTheory.models_iff]
        intro φ hφ
        unfold singleLevelZeroConstraintsSCC at hφ
        rcases List.mem_map.mp hφ with ⟨h, hhF, rfl⟩
        have hh := (List.mem_filter.mp hhF).1
        have hZ' := (singleLevelZeroConstraints_models_iff path (.mk k rs ds) ⟨I, v⟩).mp hZ h
          ((DefNFFD.mem_definedAtomsList _ _).mp hh)
        cases k <;>
          simpa [DefNFFD.kind_mk, DLFormula.eval_imp, DLFormula.eval_not, DLFormula.eval_atom,
            DLFormula.eval_dlEq] using hZ'
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        exact hRule r true
          ((DLTheory.models_iff ..).mp hLoc _
            (List.mem_map.mpr ⟨r, (List.mem_filter.mp hrF).1, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
        exact hRule r false
          ((DLTheory.models_iff ..).mp hSubR _
            (List.mem_map.mpr ⟨r, (List.mem_filter.mp hrF).1, rfl⟩))
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
        rcases List.mem_map.mp hdMem with ⟨⟨sub, i⟩, hzip, rfl⟩
        have hsub : sub ∈ ds := by
          have hget : ds[i]? = some sub := by simpa using (List.mem_zipIdx_iff_getElem?).mp hzip
          exact List.mem_of_getElem? hget
        exact (DLTheory.models_iff ..).mp (ih sub hsub (path ++ [i]) v
          ((DLTheory.models_iff ..).mpr fun ψ hψ ↦
            (DLTheory.models_iff ..).mp hRec ψ
              (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(sub, i), hzip, rfl⟩, hψ⟩))) φ hφ'
  have hBwd : ∀ (D' : DefNFFD α) (path : SubdefPath),
      D'.WellFormed →
      (∀ r ∈ D'.allRules, I r.head ↔ r.eval I) →
      ∀ (v : SingleDLVar α → ℤ),
      DLTheory.Models ⟨I, v⟩ (singleLevelConstraintsSCCAt path D') →
      ∃ w : SingleDLVar α → ℤ,
        w none = v none ∧
        (∀ p a, ¬ (path <+: p) → w (some (p, a)) = v (some (p, a))) ∧
        DLTheory.Models ⟨I, w⟩ (singleLevelConstraintsAt path D') := by
    intro D'
    induction D' using DefNFFD.ind with
    | hmk k rs ds ih =>
      intro path hWF' hRules' v hSCC
      have hNoNeg' : ∀ a ∈ (DefNFFD.mk k rs ds).toPropFD.definedAtoms,
          ¬ (DefNFFD.mk k rs ds).toPropFD.OccursWithPol false a := by
        intro a ha
        rw [DefNFFD.toPropFD_mk]
        exact ((PropFD.wellFormed_mk ..).mp
          (DefNFFD.toPropFD_mk .. ▸ DefNFFD.wellFormed_toPropFD hWF')).2.1
          a (DefNFFD.toPropFD_mk .. ▸ ha)
      rw [singleLevelConstraintsSCCAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append] at hSCC
      rcases hSCC with ⟨⟨⟨_, hLoc⟩, hSubR⟩, hRec⟩
      let Dnode : DefNFFD α := .mk k rs ds
      let B : ℤ := 1 + ∑ x ∈ Dnode.definedAtomsList.toFinset, |v (some (path, x))|
      have hB : ∀ x ∈ Dnode.toPropFD.definedAtoms, |v (some (path, x))| < B := by
        intro x hx
        have h1 : |v (some (path, x))| ≤
            ∑ y ∈ Dnode.definedAtomsList.toFinset, |v (some (path, y))| :=
          Finset.single_le_sum (f := fun y ↦ |v (some (path, y))|) (fun y _ ↦ abs_nonneg _)
            (List.mem_toFinset.mpr ((DefNFFD.mem_definedAtomsList Dnode x).mpr hx))
        dsimp only [B]; linarith
      have hSubEx : ∀ (i : ℕ) (hi : i < ds.length),
          ∃ w_i : SingleDLVar α → ℤ,
            w_i none = v none ∧
            (∀ p a, ¬ ((path ++ [i]) <+: p) → w_i (some (p, a)) = v (some (p, a))) ∧
            DLTheory.Models ⟨I, w_i⟩ (singleLevelConstraintsAt (path ++ [i]) ds[i]) := by
        intro i hi
        have hsub : ds[i] ∈ ds := List.getElem_mem hi
        have hzip : (ds[i], i) ∈ ds.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
        refine ih ds[i] hsub (path ++ [i]) (DefNFFD.wellFormed_subdef hWF' hsub)
          (fun r hr ↦ hRules' r (by
            rw [DefNFFD.allRules_mk]
            exact List.mem_append_right _
              (List.mem_flatten.mpr ⟨ds[i].allRules, List.mem_map.mpr ⟨ds[i], hsub, rfl⟩, hr⟩)))
          v ?_
        rw [DLTheory.models_iff]
        intro φ hφ
        exact (DLTheory.models_iff ..).mp hRec φ
          (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨(ds[i], i), hzip, rfl⟩, hφ⟩)
      let wSub (i : ℕ) : SingleDLVar α → ℤ :=
        if hi : i < ds.length then Classical.choose (hSubEx i hi) else v
      have hwSubSpec : ∀ (i : ℕ) (hi : i < ds.length),
          wSub i none = v none ∧
          (∀ p a, ¬ ((path ++ [i]) <+: p) → wSub i (some (p, a)) = v (some (p, a))) ∧
          DLTheory.Models ⟨I, wSub i⟩ (singleLevelConstraintsAt (path ++ [i]) ds[i]) := by
        intro i hi
        simpa only [wSub, hi, ↓reduceDIte] using Classical.choose_spec (hSubEx i hi)
      let w : SingleDLVar α → ℤ
        | none => v none
        | some (p, a) =>
          if p = path then
            match k with
            | .lfp =>
              if I a then 2 * B * (Dnode.topoRank a : ℤ) + v (some (path, a)) else v none
            | .gfp =>
              if I a then v none else 2 * B * (Dnode.topoRank a : ℤ) + v (some (path, a))
          else if hp : ∃ i < ds.length, (path ++ [i]) <+: p then
            wSub (Classical.choose hp) (some (p, a))
          else v (some (p, a))
      have hw_pref_sub : ∀ (i : ℕ) (hi : i < ds.length) (p : SubdefPath) (a : α),
          (path ++ [i]) <+: p → w (some (p, a)) = wSub i (some (p, a)) := by
        intro i hi p a hpref
        have hne : p ≠ path := by
          intro heq; subst heq
          rcases hpref with ⟨t, ht⟩
          have := congrArg List.length ht; simp at this
        have hex : ∃ j < ds.length, (path ++ [j]) <+: p := ⟨i, hi, hpref⟩
        have hch : Classical.choose hex = i := by
          rcases (Classical.choose_spec hex).2 with ⟨t₁, ht₁⟩
          rcases hpref with ⟨t₂, ht₂⟩
          have h1 : path ++ (Classical.choose hex :: t₁) = path ++ (i :: t₂) := by
            simpa [List.append_assoc] using ht₁.trans ht₂.symm
          exact List.cons.inj (List.append_cancel_left h1) |>.1
        simp only [w, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
      have hw_only_prefix : ∀ (D'' : DefNFFD α) (p₀ : SubdefPath) (w₁ w₂ : SingleDLVar α → ℤ),
          w₁ none = w₂ none →
          (∀ p a, p₀ <+: p → w₁ (some (p, a)) = w₂ (some (p, a))) →
          (DLTheory.Models ⟨I, w₁⟩ (singleLevelConstraintsAt p₀ D'') ↔
            DLTheory.Models ⟨I, w₂⟩ (singleLevelConstraintsAt p₀ D'')) := by
        intro D''
        induction D'' using DefNFFD.ind with
        | hmk k'' rs'' ds'' ih'' =>
          intro p₀ w₁ w₂ hN hP
          have hEqAt : ∀ a, w₁ (some (p₀, a)) = w₂ (some (p₀, a)) :=
            fun a ↦ hP p₀ a ⟨[], List.append_nil _⟩
          have hRuleEq : ∀ (r : DefNFRule α) (strict : Bool) (isD : α → Bool),
              (singleLevelRuleFormula p₀ k'' strict isD r).eval ⟨I, w₁⟩ ↔
                (singleLevelRuleFormula p₀ k'' strict isD r).eval ⟨I, w₂⟩ := by
            intro r strict isD
            cases k'' with
            | lfp =>
              rw [singleLevelRuleFormula_lfp_eval, singleLevelRuleFormula_lfp_eval]
              cases r.kind <;> simp [hEqAt]
            | gfp =>
              rw [singleLevelRuleFormula_gfp_eval, singleLevelRuleFormula_gfp_eval]
              cases r.kind <;> simp [hEqAt]
          rw [singleLevelConstraintsAt_mk,
            DLTheory.models_append, DLTheory.models_append, DLTheory.models_append,
            DLTheory.models_append, DLTheory.models_append, DLTheory.models_append]
          refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
          · rw [singleLevelZeroConstraints_models_iff, singleLevelZeroConstraints_models_iff]
            cases (DefNFFD.mk k'' rs'' ds'').kind <;> simp [hEqAt, hN]
          · rw [DLTheory.models_iff, DLTheory.models_iff]
            simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            exact forall₂_congr fun r _ ↦ hRuleEq r true _
          · rw [DLTheory.models_iff, DLTheory.models_iff]
            simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            exact forall₂_congr fun r _ ↦ hRuleEq r false _
          · rw [DLTheory.models_iff, DLTheory.models_iff]
            simp only [List.mem_flatten, List.mem_map, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂]
            constructor
            · rintro h φ ⟨sub, i⟩ hzip hφ
              have hsub : sub ∈ ds'' := by
                have hget : ds''[i]? = some sub := by
                  simpa using (List.mem_zipIdx_iff_getElem?).mp hzip
                exact List.mem_of_getElem? hget
              exact (DLTheory.models_iff ..).mp
                ((ih'' sub hsub (p₀ ++ [i]) w₁ w₂ hN (fun p a hp ↦
                  hP p a (List.IsPrefix.trans ⟨[i], rfl⟩ hp))).mp
                  ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ (sub, i) hzip hψ)) φ hφ
            · rintro h φ ⟨sub, i⟩ hzip hφ
              have hsub : sub ∈ ds'' := by
                have hget : ds''[i]? = some sub := by
                  simpa using (List.mem_zipIdx_iff_getElem?).mp hzip
                exact List.mem_of_getElem? hget
              exact (DLTheory.models_iff ..).mp
                ((ih'' sub hsub (p₀ ++ [i]) w₁ w₂ hN (fun p a hp ↦
                  hP p a (List.IsPrefix.trans ⟨[i], rfl⟩ hp))).mpr
                  ((DLTheory.models_iff ..).mpr fun ψ hψ ↦ h ψ (sub, i) hzip hψ)) φ hφ
      have hRuleLift : ∀ (r : DefNFRule α) (hrD : r ∈ Dnode.allRules) (strict : Bool),
          (Dnode.InNontrivialSCC r.head →
            (singleLevelRuleFormula path k strict
              (fun b ↦ decide (b ∈ Dnode.toPropFD.definedAtoms ∧ Dnode.SameSCC r.head b))
              r).eval ⟨I, v⟩) →
          (singleLevelRuleFormula path k strict
            (fun a ↦ decide (a ∈ Dnode.definedAtomsList)) r).eval ⟨I, w⟩ := by
        intro r hrD strict hSccR
        have hhDef : r.head ∈ Dnode.toPropFD.definedAtoms := DefNFFD.head_mem_definedAtoms hrD
        have hCrossLt : ∀ {lit : Lit α} (hlit : lit ∈ r.lits)
            (hdef : lit.atom ∈ Dnode.toPropFD.definedAtoms)
            (hnSame : ¬ Dnode.SameSCC r.head lit.atom),
            2 * B * (Dnode.topoRank lit.atom : ℤ) + v (some (path, lit.atom)) <
              2 * B * (Dnode.topoRank r.head : ℤ) + v (some (path, r.head)) := by
          intro lit hlit hdef hnSame
          have hrankLt := DefNFFD.topoRank_lt_of_depEdge_not_sameSCC
            ((DefNFFD.depEdge_iff ..).mpr ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdef⟩) hnSame
          have h1 := hB lit.atom hdef
          have h2 := hB r.head hhDef
          have hBpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) h1
          have hrl : (Dnode.topoRank lit.atom : ℤ) + 1 ≤ (Dnode.topoRank r.head : ℤ) := by omega
          have hmul : 2 * B * ((Dnode.topoRank lit.atom : ℤ) + 1) ≤
              2 * B * (Dnode.topoRank r.head : ℤ) := mul_le_mul_of_nonneg_left hrl (by linarith)
          have ha1 := (abs_lt.mp h1).2
          have ha2 := (abs_lt.mp h2).1
          linarith
        cases k with
        | lfp =>
          rw [singleLevelRuleFormula_lfp_eval]
          intro hIh
          dsimp only at hIh
          have hEvalR : r.eval I := (hRules' r hrD).mp hIh
          have hCmpAct : ∀ {lit : Lit α} (hlit : lit ∈ r.lits)
              (hdef : lit.atom ∈ Dnode.toPropFD.definedAtoms) (hev : lit.eval I),
              (Dnode.SameSCC r.head lit.atom →
                (if strict then v (some (path, lit.atom)) < v (some (path, r.head))
                 else v (some (path, lit.atom)) ≤ v (some (path, r.head))) →
                (if strict then w (some (path, lit.atom)) < w (some (path, r.head))
                 else w (some (path, lit.atom)) ≤ w (some (path, r.head)))) ∧
              (¬ Dnode.SameSCC r.head lit.atom →
                if strict then w (some (path, lit.atom)) < w (some (path, r.head))
                else w (some (path, lit.atom)) ≤ w (some (path, r.head))) := by
            intro lit hlit hdef hev
            have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg' hrD hlit hdef
            have hIlit : I lit.atom := (Lit.eval_of_isPos_true hpos).mp hev
            have hwl : w (some (path, lit.atom)) =
                2 * B * (Dnode.topoRank lit.atom : ℤ) + v (some (path, lit.atom)) := by
              simp [w, hIlit]
            have hwh : w (some (path, r.head)) =
                2 * B * (Dnode.topoRank r.head : ℤ) + v (some (path, r.head)) := by
              simp [w, hIh]
            rw [hwl, hwh]
            constructor
            · intro hSame hcmp
              have hreq := DefNFFD.topoRank_eq_of_sameSCC hSame
              rw [← hreq]
              cases strict <;> simp at hcmp ⊢ <;> linarith
            · intro hnSame
              have hlt := hCrossLt hlit hdef hnSame
              cases strict <;> simp <;> linarith
          by_cases hNT : Dnode.InNontrivialSCC r.head
          · have h1 := (singleLevelRuleFormula_lfp_eval ..).mp (hSccR hNT) hIh
            cases hk : r.kind with
            | conj =>
              rw [hk] at h1
              intro lit hlit hdef hev
              have hdefS := (DefNFFD.mem_definedAtomsList Dnode _).mp (of_decide_eq_true hdef)
              by_cases hSame : Dnode.SameSCC r.head lit.atom
              · exact (hCmpAct hlit hdefS hev).1 hSame
                  (h1 lit hlit (decide_eq_true ⟨hdefS, hSame⟩) hev)
              · exact (hCmpAct hlit hdefS hev).2 hSame
            | disj =>
              rw [hk] at h1
              rcases h1 with ⟨lit, hlit, hndef, hev⟩ | ⟨lit, hlit, hdef, hev, hcmp⟩
              · by_cases hdefS : lit.atom ∈ Dnode.toPropFD.definedAtoms
                · right
                  have hnSame : ¬ Dnode.SameSCC r.head lit.atom :=
                    fun hs ↦ of_decide_eq_false hndef ⟨hdefS, hs⟩
                  exact ⟨lit, hlit,
                    decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                    hev, (hCmpAct hlit hdefS hev).2 hnSame⟩
                · left
                  exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                    hdefS ((DefNFFD.mem_definedAtomsList Dnode _).mp hm)), hev⟩
              · right
                rcases of_decide_eq_true hdef with ⟨hdefS, hSame⟩
                exact ⟨lit, hlit,
                  decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                  hev, (hCmpAct hlit hdefS hev).1 hSame hcmp⟩
          · cases hk : r.kind with
            | conj =>
              intro lit hlit hdef hev
              have hdefS := (DefNFFD.mem_definedAtomsList Dnode _).mp (of_decide_eq_true hdef)
              have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                ((DefNFFD.depEdge_iff ..).mpr ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩)
              exact (hCmpAct hlit hdefS hev).2 hnSame
            | disj =>
              rw [DefNFRule.eval_of_kind_disj _ hk] at hEvalR
              rcases hEvalR with ⟨lit, hlit, hev⟩
              by_cases hdefS : lit.atom ∈ Dnode.toPropFD.definedAtoms
              · right
                have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                  ((DefNFFD.depEdge_iff ..).mpr ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩)
                exact ⟨lit, hlit,
                  decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                  hev, (hCmpAct hlit hdefS hev).2 hnSame⟩
              · left
                exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                  hdefS ((DefNFFD.mem_definedAtomsList Dnode _).mp hm)), hev⟩
        | gfp =>
          rw [singleLevelRuleFormula_gfp_eval]
          intro hNIh
          dsimp only at hNIh
          have hNEvalR : ¬ r.eval I := fun hev ↦ hNIh ((hRules' r hrD).mpr hev)
          have hCmpAct : ∀ {lit : Lit α} (hlit : lit ∈ r.lits)
              (hdef : lit.atom ∈ Dnode.toPropFD.definedAtoms) (hnev : ¬ lit.eval I),
              (Dnode.SameSCC r.head lit.atom →
                (if strict then v (some (path, lit.atom)) < v (some (path, r.head))
                 else v (some (path, lit.atom)) ≤ v (some (path, r.head))) →
                (if strict then w (some (path, lit.atom)) < w (some (path, r.head))
                 else w (some (path, lit.atom)) ≤ w (some (path, r.head)))) ∧
              (¬ Dnode.SameSCC r.head lit.atom →
                if strict then w (some (path, lit.atom)) < w (some (path, r.head))
                else w (some (path, lit.atom)) ≤ w (some (path, r.head))) := by
            intro lit hlit hdef hnev
            have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg' hrD hlit hdef
            have hNIlit : ¬ I lit.atom := fun h ↦ hnev ((Lit.eval_of_isPos_true hpos).mpr h)
            have hwl : w (some (path, lit.atom)) =
                2 * B * (Dnode.topoRank lit.atom : ℤ) + v (some (path, lit.atom)) := by
              simp [w, hNIlit]
            have hwh : w (some (path, r.head)) =
                2 * B * (Dnode.topoRank r.head : ℤ) + v (some (path, r.head)) := by
              simp [w, hNIh]
            rw [hwl, hwh]
            constructor
            · intro hSame hcmp
              have hreq := DefNFFD.topoRank_eq_of_sameSCC hSame
              rw [← hreq]
              cases strict <;> simp at hcmp ⊢ <;> linarith
            · intro hnSame
              have hlt := hCrossLt hlit hdef hnSame
              cases strict <;> simp <;> linarith
          by_cases hNT : Dnode.InNontrivialSCC r.head
          · have h1 := (singleLevelRuleFormula_gfp_eval ..).mp (hSccR hNT) hNIh
            cases hk : r.kind with
            | disj =>
              rw [hk] at h1
              intro lit hlit hdef hnev
              have hdefS := (DefNFFD.mem_definedAtomsList Dnode _).mp (of_decide_eq_true hdef)
              by_cases hSame : Dnode.SameSCC r.head lit.atom
              · exact (hCmpAct hlit hdefS hnev).1 hSame
                  (h1 lit hlit (decide_eq_true ⟨hdefS, hSame⟩) hnev)
              · exact (hCmpAct hlit hdefS hnev).2 hSame
            | conj =>
              rw [hk] at h1
              rcases h1 with ⟨lit, hlit, hndef, hnev⟩ | ⟨lit, hlit, hdef, hnev, hcmp⟩
              · by_cases hdefS : lit.atom ∈ Dnode.toPropFD.definedAtoms
                · right
                  have hnSame : ¬ Dnode.SameSCC r.head lit.atom :=
                    fun hs ↦ of_decide_eq_false hndef ⟨hdefS, hs⟩
                  exact ⟨lit, hlit,
                    decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                    hnev, (hCmpAct hlit hdefS hnev).2 hnSame⟩
                · left
                  exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                    hdefS ((DefNFFD.mem_definedAtomsList Dnode _).mp hm)), hnev⟩
              · right
                rcases of_decide_eq_true hdef with ⟨hdefS, hSame⟩
                exact ⟨lit, hlit,
                  decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                  hnev, (hCmpAct hlit hdefS hnev).1 hSame hcmp⟩
          · cases hk : r.kind with
            | disj =>
              intro lit hlit hdef hnev
              have hdefS := (DefNFFD.mem_definedAtomsList Dnode _).mp (of_decide_eq_true hdef)
              have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                ((DefNFFD.depEdge_iff ..).mpr ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩)
              exact (hCmpAct hlit hdefS hnev).2 hnSame
            | conj =>
              rw [DefNFRule.eval_of_kind_conj _ hk] at hNEvalR
              push Not at hNEvalR
              rcases hNEvalR with ⟨lit, hlit, hnev⟩
              by_cases hdefS : lit.atom ∈ Dnode.toPropFD.definedAtoms
              · right
                have hnSame := DefNFFD.not_sameSCC_of_not_inNontrivialSCC hNT
                  ((DefNFFD.depEdge_iff ..).mpr ⟨r, hrD, rfl, ⟨lit, hlit, rfl⟩, hdefS⟩)
                exact ⟨lit, hlit,
                  decide_eq_true ((DefNFFD.mem_definedAtomsList Dnode _).mpr hdefS),
                  hnev, (hCmpAct hlit hdefS hnev).2 hnSame⟩
              · left
                exact ⟨lit, hlit, decide_eq_false (fun hm ↦
                  hdefS ((DefNFFD.mem_definedAtomsList Dnode _).mp hm)), hnev⟩
      refine ⟨w, rfl, ?_, ?_⟩
      · intro p a hnp
        have hne : p ≠ path := fun h ↦ hnp (h ▸ ⟨[], List.append_nil _⟩)
        have hnex : ¬ ∃ i < ds.length, (path ++ [i]) <+: p := by
          rintro ⟨i, _, hp⟩
          exact hnp (List.IsPrefix.trans ⟨[i], rfl⟩ hp)
        simp [w, hne, hnex]
      · rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
          DLTheory.models_append]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [singleLevelZeroConstraints_models_iff]
          intro h _
          cases k with
          | lfp =>
            rw [DefNFFD.kind_mk]
            intro hnh; dsimp only at hnh; simp [w, hnh]
          | gfp =>
            rw [DefNFFD.kind_mk]
            intro hh; dsimp only at hh; simp [w, hh]
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
          refine hRuleLift r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
            true fun hNT ↦ ?_
          exact (DLTheory.models_iff ..).mp hLoc _
            (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
          refine hRuleLift r (by rw [DefNFFD.allRules_mk]; exact List.mem_append_right _ hr)
            false fun hNT ↦ ?_
          exact (DLTheory.models_iff ..).mp hSubR _
            (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hNT⟩, rfl⟩)
        · rw [DLTheory.models_iff]
          intro φ hφ
          rcases List.mem_flatten.mp hφ with ⟨_, hdMem, hφ'⟩
          rcases List.mem_map.mp hdMem with ⟨⟨sub, i⟩, hzip, rfl⟩
          have hget : ds[i]? = some sub := by
            simpa using (List.mem_zipIdx_iff_getElem?).mp hzip
          have hi : i < ds.length := by
            cases hlen : ds[i]? with
            | none => rw [hlen] at hget; cases hget
            | some _ => exact (List.getElem?_eq_some_iff.mp hlen).1
          have hsubEq : ds[i] = sub :=
            Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hget)
          subst hsubEq
          exact (DLTheory.models_iff ..).mp
            ((hw_only_prefix ds[i] (path ++ [i]) (wSub i) w (hwSubSpec i hi).1
              (fun p a hp ↦ (hw_pref_sub i hi p a hp).symm)).mp (hwSubSpec i hi).2.2) φ hφ'
  constructor
  · rintro ⟨v, hv⟩
    rcases (singleLevelDLSCC_models_iff D ⟨I, v⟩).mp hv with ⟨hComp, hSCC⟩
    rcases hBwd D [] hWF ((DefNFFD.completion_iff_rules D I).mp hComp) v hSCC with
      ⟨w, _, _, hw⟩
    exact ⟨w, (singleLevelDL_models_iff D ⟨I, w⟩).mpr ⟨hComp, hw⟩⟩
  · rintro ⟨v, hv⟩
    rcases (singleLevelDL_models_iff D ⟨I, v⟩).mp hv with ⟨hComp, hFull⟩
    exact ⟨v, (singleLevelDLSCC_models_iff D ⟨I, v⟩).mpr ⟨hComp, hFwd D [] v hFull⟩⟩

/-- **Proposition 4.8 (single-level alternating-depth-`≤ 2` model equivalence)**: for every
well-formed `DefNFFD` with alternating nesting depth at most 2, `D.Models I` iff `I` extends to a
model of the SCC-optimized single-level reduction `singleLevelDLSCC D`. -/
theorem proposition_4_8_singleLevel_scc_models_iff {α : Type*} (D : DefNFFD α)
    (hWF : D.WellFormed) (hAlt : D.IsAltDepthLeTwo) (I : α → Prop) :
    D.Models I ↔ ∃ v : SingleDLVar α → ℤ, DLTheory.Models ⟨I, v⟩ (singleLevelDLSCC D) := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  exact (singleLevelDL_equiv_of_altDepthLeTwo D hWF hAlt I).trans
    (proposition_4_8_singleLevel_scc_equiv D hWF I).symm

/-! ### Section 4.2.6 Equation (9): Stronger Tightness Constraints for Conjunctive LFD Rules -/

/-- Literal Equation (9) (`main.tex:476`) for a conjunctive LFD rule `r`:
`h ⊃ ⋁_{d ∈ BL_def(D, r)} (l_D(h) = l_D(d) + 1 ∧ d)`. -/
def literalEq9 {α : Type*} (path : SubdefPath) (isDef : α → Bool) (r : DefNFRule α) :
    DLFormula α (SingleDLVar α) :=
  let ds := r.lits.filter fun l ↦ isDef l.atom
  .imp (.atom r.head)
    (DLFormula.bigOr (ds.map fun d ↦
      .and (.dlEqAdd (some (path, r.head)) (some (path, d.atom)) 1) (.ofLit d)))

/-- Boundary counterexample to literal Equation (9) (`main.tex:476`) on a base rule with no defined
body literals (`⌊ p ← a ⌋`): `I = {a, p ↦ True}` models `D`, yet literal Equation (9) reduces to
`p ⊃ ⊥` and is unsatisfiable for every integer assignment `v`. -/
theorem eq9_empty_body_counterexample :
    ∃ (D : DefNFFD (Fin 2)) (I : Fin 2 → Prop),
      D.WellFormed ∧ D.Models I ∧
      ∃ r ∈ D.rules, r.kind = .conj ∧
        ∀ v : SingleDLVar (Fin 2) → ℤ,
          ¬ (literalEq9 [] (fun a ↦ decide (a ∈ D.definedAtomsList)) r).eval ⟨I, v⟩ := by
  let r_p : DefNFRule (Fin 2) := ⟨1, .conj, [.pos 0]⟩
  let D : DefNFFD (Fin 2) := .mk .lfp [r_p] []
  let I : Fin 2 → Prop := fun _ ↦ True
  have hDDef : ∀ x : Fin 2, x ∈ D.toPropFD.definedAtoms ↔ x = 1 := by
    intro x
    rw [DefNFFD.toPropFD_mk, PropFD.mem_definedAtoms_mk]
    simp [DefNFRule.toPropRule_head, r_p, eq_comm]
  have hWF : D.WellFormed := by
    rw [DefNFFD.wellFormed_iff]
    refine ⟨?_, ?_⟩
    · rw [DefNFFD.toPropFD_mk, PropFD.wellFormed_mk]
      refine ⟨by simp, ?_, by simp, by simp, by simp⟩
      intro a _ hocc
      rw [PropFD.occursWithPol_mk] at hocc
      rcases hocc with ⟨_, hr', hpol⟩ | ⟨_, hd', _⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr'
        subst hr'
        rw [DefNFRule.toPropRule_occursWithPol] at hpol
        rcases hpol with ⟨l, hl, hp, _⟩
        simp only [r_p, List.mem_singleton] at hl
        subst hl; rw [Lit.isPos_pos] at hp; exact Bool.false_ne_true hp
      · simp at hd'
    · rw [PropFD.hasUniqueHeads_iff, DefNFFD.toPropFD_allRules, DefNFFD.allRules_mk]
      simp [DefNFRule.toPropRule_head]
  have hM : D.Models I := by
    rw [DefNFFD.models_iff, PropFD.models_iff]
    rintro ⟨x, hx⟩
    have hx1 : x = 1 := (hDDef x).mp hx
    subst hx1
    have h1L : (1 : Fin 2) ∈ D.toPropFD.localAtoms := by
      rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
      exact ⟨r_p.toPropRule, by simp, DefNFRule.toPropRule_head r_p⟩
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    rw [← PropFD.op_val _ (DefNFFD.wellFormed_toPropFD hWF), PropFD.op_apply,
      DefNFFD.opFun_local I _ ⟨1, hx⟩ h1L]
    change PropFD.evalRuleList _ _ r_p.head
    rw [DefNFFD.evalRuleList_unique hWF _ (by simp), DefNFRule.eval_conj]
    intro lit hlit
    simp only [List.mem_singleton] at hlit
    subst hlit
    have h0L : (0 : Fin 2) ∉ D.toPropFD.localAtoms := by
      rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk]
      simp [DefNFRule.toPropRule_head, r_p]
    rw [Lit.eval_pos, PropFD.overrideVal_of_not_mem _ _ h0L, List.map_nil,
      PropFD.applySubdefsVal_of_not_mem _ _ _ (by simp)]
    trivial
  refine ⟨D, I, hWF, hM, r_p, by rw [DefNFFD.rules_mk]; simp, rfl, ?_⟩
  intro v hev
  have h0Not : (0 : Fin 2) ∉ D.definedAtomsList := by
    rw [DefNFFD.mem_definedAtomsList, hDDef]; decide
  simp [literalEq9, r_p, I, Lit.atom_pos, h0Not, DLFormula.eval_imp, DLFormula.eval_atom,
    DLFormula.eval_bigOr] at hev

/-- Boundary-safe Section 4.2.6 Equation (9) stronger tightness constraint for a conjunctive rule
`r` in an LFD: equals literal `literalEq9` whenever `BL_def(D, r) ≠ ∅`, and pins `l_D(h) = g + 1`
(relative to floating ground `none`) for base rules with `BL_def(D, r) = ∅`. -/
def strongConjLFDConstraint {α : Type*} (path : SubdefPath) (isDef : α → Bool) (r : DefNFRule α) :
    DLFormula α (SingleDLVar α) :=
  let ds := r.lits.filter fun l ↦ isDef l.atom
  if ds.isEmpty then
    .imp (.atom r.head) (.dlEqAdd (some (path, r.head)) none 1)
  else
    literalEq9 path isDef r

/-- Stronger `PC(DL)` encoding for a flat LFD `D = .mk .lfp rs []`: `singleLevelDL D` augmented
with `strongConjLFDConstraint` for every conjunctive rule `r ∈ rs` (`main.tex:474-477`). -/
def singleLevelDLStrongConj {α : Type*} [DecidableEq α] (D : DefNFFD α) :
    DLTheory α (SingleDLVar α) :=
  let isDef : α → Bool := fun a ↦ decide (a ∈ D.definedAtomsList)
  singleLevelDL D ++
    (D.rules.filter fun r ↦ decide (r.kind = .conj)).map (strongConjLFDConstraint [] isDef)

/-- **Section 4.2.6 Equation (9) exactness on flat LFDs**: for every well-formed flat LFD
`D = .mk .lfp rs []`, augmenting `singleLevelDL D` with the stronger tightness constraints
`strongConjLFDConstraint` on all conjunctive rules preserves models identically (and equals literal
Equation (9) on every conjunctive rule with nonempty defined body literals). -/
theorem strongConjLFD_equiv_of_flat_lfp {α : Type*} [DecidableEq α] {rs : List (DefNFRule α)}
    (hWF : (DefNFFD.mk .lfp rs []).WellFormed) (I : α → Prop) :
    (DefNFFD.mk .lfp rs []).Models I ↔
      ∃ v : SingleDLVar α → ℤ,
        DLTheory.Models ⟨I, v⟩ (singleLevelDLStrongConj (.mk .lfp rs [])) := by
  classical
  let D : DefNFFD α := .mk .lfp rs []
  have hAlt : D.IsAltDepthLeTwo := by
    rw [DefNFFD.isAltDepthLeTwo_mk]; intro _ hd; cases hd
  constructor
  · intro hM
    have hWFp := DefNFFD.wellFormed_toPropFD hWF
    have hNoNeg : ∀ a ∈ D.toPropFD.definedAtoms, ¬ D.toPropFD.OccursWithPol false a := by
      intro a ha
      rw [DefNFFD.toPropFD_mk]
      exact ((PropFD.wellFormed_mk ..).mp (DefNFFD.toPropFD_mk .. ▸ hWFp)).2.1
        a (DefNFFD.toPropFD_mk .. ▸ ha)
    have hComp : ∀ φ ∈ D.toPropFD.completion, φ.eval I :=
      PropFD.models_imp_completion D.toPropFD hWFp (DefNFFD.wellFormed_uniqueHeads hWF)
        ((DefNFFD.models_iff I D).mp hM)
    have hValEq : ∀ a : D.toPropFD.definedAtoms, I a.1 ↔ a ∈ D.toPropFD.val I :=
      (PropFD.models_iff I D.toPropFD).mp ((DefNFFD.models_iff I D).mp hM)
    have hLocEqDef : D.toPropFD.localAtoms = D.toPropFD.definedAtoms := by
      ext x
      rw [DefNFFD.toPropFD_mk, PropFD.mem_localAtoms_mk, PropFD.mem_definedAtoms_mk]
      simp
    let rank (a : D.toPropFD.definedAtoms) : ℕ :=
      if ha : a ∈ D.toPropFD.val I then
        Nat.find (DefNFFD.exists_iterate_bot_rank D hWF I
          (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) ha)
      else 0
    let Xm (m : ℕ) := (D.toPropFD.op hWFp I)^[m] ⊥
    have hRankSpec : ∀ (a : D.toPropFD.definedAtoms), a ∈ D.toPropFD.val I →
        a ∈ Xm (rank a + 1) := by
      intro a ha
      simpa only [rank, ha, ↓reduceDIte] using
        Nat.find_spec (DefNFFD.exists_iterate_bot_rank D hWF I
          (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) ha)
    have hRankMin : ∀ (a : D.toPropFD.definedAtoms) (m : ℕ), a ∈ Xm (m + 1) →
        a ∈ D.toPropFD.val I → rank a ≤ m := by
      intro a m hm ha
      simpa only [rank, ha, ↓reduceDIte] using
        Nat.find_min' (DefNFFD.exists_iterate_bot_rank D hWF I
          (by rw [DefNFFD.toPropFD_mk, PropFD.kind_mk]) ha) hm
    have hRankNotPrev : ∀ (a : D.toPropFD.definedAtoms), a ∈ D.toPropFD.val I →
        a ∉ Xm (rank a) := by
      intro a ha hmem
      cases hrk : rank a with
      | zero => rw [hrk] at hmem; exact hmem
      | succ k =>
        rw [hrk] at hmem
        have hle := hRankMin a k hmem ha
        omega
    have hEvalStep : ∀ (m : ℕ) (r : DefNFRule α) (hr : r ∈ rs)
        (hrDef : r.head ∈ D.toPropFD.definedAtoms),
        (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ Xm (m + 1) ↔
          r.eval (PropFD.overrideVal I
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) (Xm m))) := by
      intro m r hr hrDef
      have hrL : r.head ∈ D.toPropFD.localAtoms := hLocEqDef.symm ▸ hrDef
      dsimp only [Xm]
      rw [Function.iterate_succ_apply', PropFD.op_apply,
        DefNFFD.opFun_local I (Xm m) ⟨r.head, hrDef⟩ hrL]
      have hSubNil : PropFD.applySubdefsVal ([] : List (PropFD α)) I
          (PropFD.overrideVal I
            (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms _) (Xm m))) = I := by
        funext x; apply propext; exact PropFD.applySubdefsVal_of_not_mem _ _ _ (by simp)
      rw [List.map_nil, hSubNil, DefNFFD.evalRuleList_unique hWF _ hr]
    let v : SingleDLVar α → ℤ
      | none => 0
      | some ([], a) =>
        if ha : a ∈ D.toPropFD.definedAtoms then
          if I a then (rank ⟨a, ha⟩ : ℤ) + 1 else 0
        else 0
      | some (_ :: _, _) => 0
    refine ⟨v, ?_⟩
    rw [singleLevelDLStrongConj, DLTheory.models_append, singleLevelDL_models_iff]
    refine ⟨⟨hComp, ?_⟩, ?_⟩
    · rw [singleLevelConstraintsAt_mk, DLTheory.models_append, DLTheory.models_append,
        DLTheory.models_append]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [singleLevelZeroConstraints_models_iff]
        intro h _
        rw [DefNFFD.kind_mk]
        intro hnh
        dsimp only at hnh
        simp [v, hnh]
      · rw [DLTheory.models_iff]
        intro φ hφ
        rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
        rw [singleLevelRuleFormula_lfp_eval]
        intro hIh
        dsimp only at hIh
        have hrDef : r.head ∈ D.toPropFD.definedAtoms :=
          DefNFFD.head_mem_definedAtoms
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
        have hrVal : (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
          (hValEq ⟨r.head, hrDef⟩).mp hIh
        have hStep := (hEvalStep (rank ⟨r.head, hrDef⟩) r hr hrDef).mp
          (hRankSpec ⟨r.head, hrDef⟩ hrVal)
        have hvh : v (some ([], r.head)) = (rank ⟨r.head, hrDef⟩ : ℤ) + 1 := by
          simp [v, hrDef, hIh]
        cases hk : r.kind with
        | conj =>
          rw [DefNFRule.eval_of_kind_conj _ hk] at hStep
          intro lit hlit hdef hev
          have hdefS := (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
          have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hdefS
          have hIlit : I lit.atom := (Lit.eval_of_isPos_true hpos).mp hev
          have hLitStep := hStep lit hlit
          rw [Lit.eval_of_isPos_true hpos, PropFD.overrideVal_of_mem _ _ (hLocEqDef.symm ▸ hdefS),
            PropFD.mem_restrictSet] at hLitStep
          have hlt : rank ⟨lit.atom, hdefS⟩ < rank ⟨r.head, hrDef⟩ := by
            cases hrk : rank ⟨r.head, hrDef⟩ with
            | zero => rw [hrk] at hLitStep; exact False.elim hLitStep
            | succ k =>
              rw [hrk] at hLitStep
              exact Nat.lt_succ_of_le (hRankMin ⟨lit.atom, hdefS⟩ k hLitStep
                ((hValEq ⟨lit.atom, hdefS⟩).mp hIlit))
          have hvl : v (some ([], lit.atom)) = (rank ⟨lit.atom, hdefS⟩ : ℤ) + 1 := by
            simp [v, hdefS, hIlit]
          simp only [↓reduceIte, hvl, hvh]; omega
        | disj =>
          rw [DefNFRule.eval_of_kind_disj _ hk] at hStep
          rcases hStep with ⟨lit, hlit, hevStep⟩
          by_cases hdefS : lit.atom ∈ D.toPropFD.definedAtoms
          · right
            have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hdefS
            rw [Lit.eval_of_isPos_true hpos, PropFD.overrideVal_of_mem _ _ (hLocEqDef.symm ▸ hdefS),
              PropFD.mem_restrictSet] at hevStep
            have hIterLe : ∀ n, Xm n ≤ D.toPropFD.val I := by
              intro n; induction n with
              | zero => exact bot_le
              | succ n ihn =>
                dsimp only [Xm]; rw [Function.iterate_succ_apply']
                exact le_trans ((D.toPropFD.op hWFp I).monotone ihn) (PropFD.op_val _ hWFp I).le
            have hlt : rank ⟨lit.atom, hdefS⟩ < rank ⟨r.head, hrDef⟩ := by
              cases hrk : rank ⟨r.head, hrDef⟩ with
              | zero => rw [hrk] at hevStep; exact False.elim hevStep
              | succ k =>
                rw [hrk] at hevStep
                exact Nat.lt_succ_of_le (hRankMin ⟨lit.atom, hdefS⟩ k hevStep (hIterLe _ hevStep))
            have hIlit : I lit.atom := (hValEq ⟨lit.atom, hdefS⟩).mpr (hIterLe _ hevStep)
            have hvl : v (some ([], lit.atom)) = (rank ⟨lit.atom, hdefS⟩ : ℤ) + 1 := by
              simp [v, hdefS, hIlit]
            refine ⟨lit, hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS),
              (Lit.eval_of_isPos_true hpos).mpr hIlit, ?_⟩
            simp only [↓reduceIte, hvl, hvh]; omega
          · left
            have hnl : lit.atom ∉ D.toPropFD.localAtoms := fun h ↦ hdefS (hLocEqDef ▸ h)
            have hevI : lit.eval I :=
              (Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ hnl)).mp hevStep
            exact ⟨lit, hlit, decide_eq_false (fun hm ↦
              hdefS ((DefNFFD.mem_definedAtomsList D _).mp hm)), hevI⟩
      · rw [DLTheory.models_iff]; intro _ h; simp at h
      · rw [DLTheory.models_iff]; intro _ h; simp at h
    · rw [DLTheory.models_iff]
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨r, hrF, rfl⟩
      rcases List.mem_filter.mp hrF with ⟨hr, hkDec⟩
      rw [DefNFFD.rules_mk] at hr
      have hk : r.kind = .conj := of_decide_eq_true hkDec
      have hrDef : r.head ∈ D.toPropFD.definedAtoms :=
        DefNFFD.head_mem_definedAtoms (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)
      unfold strongConjLFDConstraint
      set ds := r.lits.filter fun l ↦ decide (l.atom ∈ D.definedAtomsList)
      cases hEmpty : ds.isEmpty with
      | true =>
        simp only [hEmpty, ↓reduceIte, DLFormula.eval_imp, DLFormula.eval_atom,
          DLFormula.eval_dlEqAdd]
        intro hIh
        have hrVal : (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
          (hValEq ⟨r.head, hrDef⟩).mp hIh
        have hCompR : r.eval I :=
          ((DefNFFD.completion_iff_rules D I).mp hComp r
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)).mp hIh
        rw [DefNFRule.eval_of_kind_conj _ hk] at hCompR
        have hInX1 : (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ Xm 1 := by
          rw [hEvalStep 0 r hr hrDef, DefNFRule.eval_of_kind_conj _ hk]
          intro lit hlit
          have hnd : lit.atom ∉ D.toPropFD.definedAtoms := by
            intro hm
            have hmemDs : lit ∈ ds :=
              List.mem_filter.mpr
                ⟨hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hm)⟩
            have hnil : ds = [] := List.isEmpty_iff.mp hEmpty
            rw [hnil] at hmemDs; cases hmemDs
          have hnl : lit.atom ∉ D.toPropFD.localAtoms := fun h ↦ hnd (hLocEqDef ▸ h)
          exact (Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ hnl)).mpr (hCompR lit hlit)
        have hrk0 : rank ⟨r.head, hrDef⟩ = 0 :=
          Nat.eq_zero_of_le_zero (hRankMin ⟨r.head, hrDef⟩ 0 hInX1 hrVal)
        simp [v, hrDef, hIh, hrk0]
      | false =>
        simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, literalEq9, DLFormula.eval_imp,
          DLFormula.eval_atom, DLFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
          DLFormula.eval_and, DLFormula.eval_dlEqAdd, DLFormula.eval_ofLit]
        intro hIh
        have hrVal : (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ D.toPropFD.val I :=
          (hValEq ⟨r.head, hrDef⟩).mp hIh
        have hStep := (hEvalStep (rank ⟨r.head, hrDef⟩) r hr hrDef).mp
          (hRankSpec ⟨r.head, hrDef⟩ hrVal)
        rw [DefNFRule.eval_of_kind_conj _ hk] at hStep
        have hNeNil : ds ≠ [] :=
          fun h ↦ Bool.false_ne_true (hEmpty.symm.trans (List.isEmpty_iff.mpr h))
        cases hrk : rank ⟨r.head, hrDef⟩ with
        | zero =>
          rcases List.exists_mem_of_ne_nil ds hNeNil with ⟨lit, hlitDs⟩
          rcases List.mem_filter.mp hlitDs with ⟨hlit, hdef⟩
          have hdefS := (DefNFFD.mem_definedAtomsList D _).mp (of_decide_eq_true hdef)
          have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hdefS
          have hLit0 := hStep lit hlit
          rw [hrk, Lit.eval_of_isPos_true hpos,
            PropFD.overrideVal_of_mem _ _ (hLocEqDef.symm ▸ hdefS),
            PropFD.mem_restrictSet] at hLit0
          exact False.elim hLit0
        | succ m =>
          have hNotPrev : ¬ (⟨r.head, hrDef⟩ : D.toPropFD.definedAtoms) ∈ Xm (m + 1) := by
            rw [← hrk]; exact hRankNotPrev ⟨r.head, hrDef⟩ hrVal
          rw [hEvalStep m r hr hrDef, DefNFRule.eval_of_kind_conj _ hk] at hNotPrev
          push Not at hNotPrev
          rcases hNotPrev with ⟨lit, hlit, hnotEvM⟩
          have hCompR : r.eval I :=
            ((DefNFFD.completion_iff_rules D I).mp hComp r
              (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr)).mp hIh
          rw [DefNFRule.eval_of_kind_conj _ hk] at hCompR
          have hdefS : lit.atom ∈ D.toPropFD.definedAtoms := by
            by_contra hnd
            have hnl : lit.atom ∉ D.toPropFD.localAtoms := fun h ↦ hnd (hLocEqDef ▸ h)
            exact hnotEvM ((Lit.eval_congr (PropFD.overrideVal_of_not_mem _ _ hnl)).mpr
              (hCompR lit hlit))
          have hpos := DefNFFD.rule_lits_pos_of_noNeg hNoNeg
            (by rw [DefNFFD.allRules_mk]; exact List.mem_append_left _ hr) hlit hdefS
          have hIlit : I lit.atom := (Lit.eval_of_isPos_true hpos).mp (hCompR lit hlit)
          have hInXm1 : (⟨lit.atom, hdefS⟩ : D.toPropFD.definedAtoms) ∈ Xm (m + 1) := by
            have h1 := hStep lit hlit
            rw [hrk, Lit.eval_of_isPos_true hpos,
              PropFD.overrideVal_of_mem _ _ (hLocEqDef.symm ▸ hdefS),
              PropFD.mem_restrictSet] at h1
            exact h1
          have hNotInXm : (⟨lit.atom, hdefS⟩ : D.toPropFD.definedAtoms) ∉ Xm m := by
            intro hm
            apply hnotEvM
            rw [Lit.eval_of_isPos_true hpos,
              PropFD.overrideVal_of_mem _ _ (hLocEqDef.symm ▸ hdefS), PropFD.mem_restrictSet]
            exact hm
          have hRankLitEq : rank ⟨lit.atom, hdefS⟩ = m := by
            have hle : rank ⟨lit.atom, hdefS⟩ ≤ m :=
              hRankMin ⟨lit.atom, hdefS⟩ m hInXm1 ((hValEq ⟨lit.atom, hdefS⟩).mp hIlit)
            have hlt : ¬ rank ⟨lit.atom, hdefS⟩ < m := by
              intro hlt
              have hOpMono : ∀ a b, a ≤ b → Xm a ≤ Xm b := by
                intro a b hab
                obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
                induction c with
                | zero => exact le_rfl
                | succ c ihc =>
                  refine le_trans (ihc (Nat.le_add_right a c)) ?_
                  have hst : ∀ n, Xm n ≤ Xm (n + 1) := by
                    intro n; induction n with
                    | zero => exact bot_le
                    | succ n ihn =>
                      dsimp only [Xm]
                      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                      exact (D.toPropFD.op hWFp I).monotone ihn
                  exact hst (a + c)
              exact hNotInXm (hOpMono (rank ⟨lit.atom, hdefS⟩ + 1) m (by omega)
                (hRankSpec ⟨lit.atom, hdefS⟩ ((hValEq ⟨lit.atom, hdefS⟩).mp hIlit)))
            omega
          refine ⟨lit, List.mem_filter.mpr
              ⟨hlit, decide_eq_true ((DefNFFD.mem_definedAtomsList D _).mpr hdefS)⟩, ?_,
            hCompR lit hlit⟩
          simp only [v, hrDef, hIh, hdefS, hIlit, ↓reduceDIte, ↓reduceIte, hrk, hRankLitEq]
          omega
  · rintro ⟨v, hv⟩
    rw [singleLevelDLStrongConj, DLTheory.models_append] at hv
    exact (singleLevelDL_equiv_of_altDepthLeTwo D hWF hAlt I).mpr ⟨v, hv.1⟩

end Papers.arxiv_1007_3819
